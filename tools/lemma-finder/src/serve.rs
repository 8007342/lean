//! `lemma-finder serve`: one long-lived process that keeps the index and Lean warm. See PROTOCOL.md.
//!
//! One JSON request per line in, one JSON reply per line out, on 127.0.0.1 only. Each connection gets a thread.
//! Lean runs as lean-lsp-mcp children (a pool); each child keeps Mathlib loaded and, after the warm-up, the
//! table that `exact?` builds on its first call. A child is restarted after `--recycle` checks or when it hangs.

use crate::index::{self, Index};
use crate::own::{Own, State as OwnState};
use crate::second::{self, take_turns, Second};
use crate::{embed, mathlib_revision, Res};
use serde_json::{json, Value};
use std::collections::HashMap;
use std::io::{BufRead, BufReader, Write};
use std::net::{TcpListener, TcpStream};
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::mpsc::{channel, Receiver, RecvTimeoutError};
use std::sync::{Arc, Mutex, RwLock};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

pub const VERSION: u64 = 1;
const WARM_CODE: &str = "import Mathlib\nexample (a b : ℕ) (h : a ∣ b) (hb : 0 < b) : a ≤ b := by exact?\n";

// ---------------------------------------------------------------------------------------------------------
// Telemetry: OpenTelemetry spans as OTLP JSON, one `resourceSpans` object per line. Counts and times only:
// never a question, code or a proof (the operator's rule: forge logs keep no prompts).

static SPAN_SEQ: AtomicU64 = AtomicU64::new(1);

fn now_ns() -> u128 {
    SystemTime::now().duration_since(UNIX_EPOCH).map_or(0, |d| d.as_nanos())
}

fn hex_id(bytes: usize) -> String {
    let seed = now_ns() ^ (std::process::id() as u128) << 64 ^ SPAN_SEQ.fetch_add(1, Ordering::Relaxed) as u128 * 0x9E37_79B9_7F4A_7C15;
    let mut x = seed as u64 ^ (seed >> 64) as u64;
    (0..bytes)
        .map(|_| {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            format!("{:02x}", x as u8)
        })
        .collect()
}

pub struct Span {
    name: String,
    trace: String,
    id: String,
    parent: Option<String>,
    start: u128,
    attrs: Vec<(String, Value)>,
}

impl Span {
    pub fn new(name: &str, trace: Option<&str>, parent: Option<&str>) -> Span {
        let ok = |s: &&str, n: usize| s.len() == n && s.chars().all(|c| c.is_ascii_hexdigit());
        Span {
            name: name.into(),
            trace: trace.filter(|t| ok(t, 32)).map_or_else(|| hex_id(16), str::to_string),
            id: hex_id(8),
            parent: parent.filter(|p| ok(p, 16)).map(str::to_string),
            start: now_ns(),
            attrs: vec![],
        }
    }
    pub fn set(&mut self, key: &str, v: impl Into<Value>) {
        self.attrs.push((key.into(), v.into()));
    }
    fn end(self) {
        let value = |v: &Value| match v {
            Value::Bool(b) => json!({ "boolValue": b }),
            Value::Number(n) if n.is_i64() || n.is_u64() => json!({ "intValue": n.to_string() }),
            Value::Number(n) => json!({ "doubleValue": n }),
            other => json!({ "stringValue": other.as_str().map_or_else(|| other.to_string(), str::to_string) }),
        };
        let attrs: Vec<Value> = self.attrs.iter().map(|(k, v)| json!({ "key": k, "value": value(v) })).collect();
        let mut span = json!({
            "traceId": self.trace, "spanId": self.id, "name": self.name, "kind": 2,
            "startTimeUnixNano": self.start.to_string(), "endTimeUnixNano": now_ns().to_string(), "attributes": attrs,
        });
        if let Some(p) = self.parent {
            span["parentSpanId"] = p.into();
        }
        let line = json!({ "resourceSpans": [{
            "resource": { "attributes": [{ "key": "service.name", "value": { "stringValue": "lemma-finder" } }] },
            "scopeSpans": [{ "scope": { "name": "lemma-finder" }, "spans": [span] }],
        }]});
        let dir = crate::data_dir().parent().map(|d| d.join("telemetry")).unwrap_or_default();
        let day = (now_ns() / 86_400_000_000_000) as u64;
        let _ = std::fs::create_dir_all(&dir);
        if let Ok(mut f) = std::fs::OpenOptions::new().create(true).append(true).open(dir.join(format!("spans-{day}.jsonl"))) {
            // One write per line: `writeln!` makes many small ones, and spans of other threads land in between.
            let _ = f.write_all(format!("{line}\n").as_bytes());
        }
    }
}

// ---------------------------------------------------------------------------------------------------------
// The quick index: names cut into parts, kept in memory.

struct Names {
    exact: HashMap<String, u32>,
    /// A name's last components (`card_le_card`, `Finset.card_le_card`) to every record that ends that way.
    tail: HashMap<String, Vec<u32>>,
    /// Each lower-case part of a name (`card`, `le`, `finset`) to the records whose name has it.
    parts: HashMap<String, Vec<u32>>,
    nparts: Vec<u8>,
}

fn name_parts(s: &str) -> Vec<String> {
    s.split(|c: char| c == '.' || c == '_' || c.is_whitespace())
        .filter(|p| !p.is_empty())
        .map(str::to_lowercase)
        .collect()
}

impl Names {
    fn build(index: &Index) -> Names {
        let (mut exact, mut tail, mut parts) = (HashMap::new(), HashMap::<String, Vec<u32>>::new(), HashMap::<String, Vec<u32>>::new());
        let mut nparts = Vec::with_capacity(index.len());
        for (i, name) in index.names().enumerate() {
            let i = i as u32;
            exact.insert(name.to_string(), i);
            let comps: Vec<&str> = name.split('.').collect();
            for k in 1..comps.len() {
                tail.entry(comps[k..].join(".")).or_default().push(i);
            }
            let mut ps = name_parts(name);
            nparts.push(ps.len().min(255) as u8);
            ps.sort();
            ps.dedup();
            for p in ps {
                parts.entry(p).or_default().push(i);
            }
        }
        Names { exact, tail, parts, nparts }
    }

    /// Best first, with a score in 0..1: 1 for the exact name, 0.95 for a matching tail, else the share of
    /// the name's parts that the question names (all of the question's parts must be in the name).
    fn search(&self, query: &str, k: usize) -> Vec<(f32, usize)> {
        let q = query.trim();
        if let Some(&i) = self.exact.get(q) {
            let mut out = vec![(1.0, i as usize)];
            out.extend(self.tail.get(q).into_iter().flatten().filter(|&&j| j != i).take(k - 1).map(|&j| (0.95, j as usize)));
            return out;
        }
        if let Some(t) = self.tail.get(q) {
            let mut out: Vec<(f32, usize)> = t.iter().map(|&j| (0.95, j as usize)).collect();
            out.sort_by_key(|&(_, j)| self.nparts[j]);
            out.truncate(k);
            return out;
        }
        let mut qs = name_parts(q);
        qs.sort();
        qs.dedup();
        let mut lists: Vec<&Vec<u32>> = match qs.iter().map(|p| self.parts.get(p)).collect::<Option<Vec<_>>>() {
            Some(l) if !l.is_empty() => l,
            _ => return vec![],
        };
        lists.sort_by_key(|l| l.len());
        let mut hits: Vec<u32> = lists[0].clone();
        for l in &lists[1..] {
            hits.retain(|x| l.binary_search(x).is_ok());
        }
        let mut out: Vec<(f32, usize)> =
            hits.into_iter().map(|i| (qs.len() as f32 / self.nparts[i as usize].max(1) as f32, i as usize)).collect();
        out.sort_by(|a, b| b.0.total_cmp(&a.0).then(a.1.cmp(&b.1)));
        out.truncate(k);
        out
    }
}

// ---------------------------------------------------------------------------------------------------------
// Warm Lean: a lean-lsp-mcp child spoken to over MCP (JSON-RPC, one message per line).

struct Lean {
    child: Child,
    stdin: ChildStdin,
    replies: Receiver<Value>,
    next: u64,
    checks: u64,
    /// The text of the last check. Lean elaborates again only what comes after the part that is the same.
    last: String,
}

fn lean_command() -> Command {
    let installed = "/opt/lean-lsp-mcp/bin/lean-lsp-mcp";
    let mut c = Command::new(if std::path::Path::new(installed).exists() { installed } else { "lean-mcp" });
    c.current_dir(crate::repo().join("lean")).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::null());
    c
}

/// Lean's own words when Lake thinks that compiled files are missing or old. That is a fault of the setup and says
/// nothing about the code, so it must never be reported as an error in a proof.
fn stale_imports(v: &Value) -> Option<String> {
    v["diagnostics"].as_array()?.iter().find(|d| {
        d["severity"] == "error" && d["line"] == 1 && d["message"].as_str().is_some_and(|m| m.starts_with("Imports are out of date"))
    })?;
    Some("stale-imports: Lake finds no compiled Mathlib. Is lean/.lake still the link to the cache? See tools/lemma-finder/README.md".into())
}

impl Lean {
    fn start() -> Res<Lean> {
        let mut child = lean_command().spawn().map_err(|e| format!("not-ready: lean-lsp-mcp: {e}"))?;
        let stdin = child.stdin.take().ok_or("no stdin")?;
        let stdout = child.stdout.take().ok_or("no stdout")?;
        let (tx, replies) = channel();
        std::thread::spawn(move || {
            for line in BufReader::new(stdout).lines().map_while(Result::ok) {
                if let Ok(v) = serde_json::from_str::<Value>(&line) {
                    if v.get("id").is_some() && tx.send(v).is_err() {
                        break;
                    }
                }
            }
        });
        let mut lean = Lean { child, stdin, replies, next: 0, checks: 0, last: String::new() };
        lean.rpc("initialize", json!({ "protocolVersion": "2025-06-18", "capabilities": {}, "clientInfo": { "name": "lemma-finder", "version": "1" } }), 120)?;
        writeln!(lean.stdin, r#"{{"jsonrpc":"2.0","method":"notifications/initialized"}}"#).map_err(|e| e.to_string())?;
        // Any project file tells lean-lsp-mcp where the Lake project is.
        let file = crate::repo().join("lean/LeanBoard/Statements/ExistsPrimeGe.lean");
        lean.tool("lean_file_outline", json!({ "file_path": file }), 300)?;
        let v = lean.tool("lean_run_code", json!({ "code": WARM_CODE }), 300)?;
        // A Lean that cannot prove this is not ready, whatever the reason: it would call every proof wrong.
        if let Some(why) = stale_imports(&v) {
            return Err(why);
        }
        if v["timed_out"] == true {
            return Err("timeout: the warm-up proof did not finish".into());
        }
        if let Some(e) = v["diagnostics"].as_array().into_iter().flatten().find(|d| d["severity"] == "error") {
            return Err(format!("the warm-up proof failed: {}", e["message"].as_str().unwrap_or("?")));
        }
        Ok(lean)
    }

    fn rpc(&mut self, method: &str, params: Value, limit_s: u64) -> Res<Value> {
        self.next += 1;
        let id = self.next;
        writeln!(self.stdin, "{}", json!({ "jsonrpc": "2.0", "id": id, "method": method, "params": params }))
            .map_err(|e| format!("lean child: {e}"))?;
        let deadline = Instant::now() + Duration::from_secs(limit_s);
        loop {
            let left = deadline.saturating_duration_since(Instant::now());
            match self.replies.recv_timeout(left) {
                Ok(v) if v["id"] == id => return Ok(v),
                Ok(_) => continue,
                Err(RecvTimeoutError::Timeout) => return Err(format!("timeout: Lean did not answer in {limit_s} s")),
                Err(RecvTimeoutError::Disconnected) => return Err("lean child exited".into()),
            }
        }
    }

    /// The tool's own JSON reply (lean-lsp-mcp puts it as text in the first content item).
    fn tool(&mut self, name: &str, args: Value, limit_s: u64) -> Res<Value> {
        let r = self.rpc("tools/call", json!({ "name": name, "arguments": args }), limit_s)?;
        let text = r["result"]["content"][0]["text"].as_str().unwrap_or("");
        if r["result"]["isError"] == true || r.get("error").is_some() {
            let msg = if text.is_empty() { r["error"].to_string() } else { text.to_string() };
            return Err(format!("lean-lsp-mcp: {}", msg.chars().take(500).collect::<String>()));
        }
        Ok(serde_json::from_str(text).unwrap_or_else(|_| json!({ "text": text })))
    }
}

impl Drop for Lean {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

enum Slot {
    Warming,
    Ready(Lean),
    Failed(String, Instant),
}

/// A Lean that failed to start is tried again when someone asks for it, but not more often than this.
const RETRY_FAILED: Duration = Duration::from_secs(30);

// ---------------------------------------------------------------------------------------------------------

struct State {
    /// Our own lemmas, read again when a file changes.
    own: RwLock<Option<Arc<(Own, Names)>>>,
    index: Result<(Index, Names), String>,
    text: Res<crate::text::Text>,
    commit: String,
    leans: Vec<Mutex<Slot>>,
    recycle: u64,
    started: Instant,
    served: AtomicU64,
    cache: RwLock<HashMap<String, Vec<i8>>>,
    second: Res<Second>,
}

fn warm(state: &Arc<State>, i: usize) {
    *state.leans[i].lock().unwrap() = Slot::Warming;
    let mut span = Span::new("lean.warm", None, None);
    span.set("lean.child", i as u64);
    let slot = match Lean::start() {
        Ok(l) => Slot::Ready(l),
        Err(e) => {
            span.set("error", e.chars().take(200).collect::<String>());
            eprintln!("lean {i}: {e}");
            Slot::Failed(e, Instant::now())
        }
    };
    span.set("ok", matches!(slot, Slot::Ready(_)));
    span.end();
    *state.leans[i].lock().unwrap() = slot;
}

fn refuse(reason: &str, detail: &str, retry: Option<u64>) -> Value {
    let mut v = json!({ "v": VERSION, "refused": reason, "detail": detail });
    if let Some(s) = retry {
        v["retry_after_s"] = s.into();
    }
    v
}

fn hit(index: &Index, (score, i): (f32, usize), source: &str) -> Value {
    let r = index.record(i);
    // Records hold `name.{u} (x : X) : T`; the name is already a field.
    let sig = r.signature.strip_prefix(r.name).unwrap_or(r.signature);
    let sig = sig.strip_prefix(".{").map_or(sig, |s| s.split_once('}').map_or(s, |(_, s)| s));
    json!({ "name": r.name, "kind": r.kind, "signature": index::without_types(sig.trim()), "module": r.module,
            "line": r.line.parse::<u64>().unwrap_or(0), "score": (score as f64 * 1000.0).round() / 1000.0, "source": source })
}

pub fn own_hit(own: &Own, h: (f32, usize), source: &str) -> Value {
    let mut v = hit(&own.index, h, source);
    own.label(h.1, &mut v);
    v
}

/// At most `k` entries that can be used and `k` that are only leads (open, refuted...), all at or above the floor.
pub fn own_vector_hits(own: &Own, query: &[i8], k: usize, floor: f32) -> (Vec<(f32, usize)>, Vec<(f32, usize)>) {
    let all = own.index.top(query, own.index.len()).into_iter().take_while(|h| h.0 >= floor).filter(|h| !own.archived(h.1));
    let (mut good, mut leads): (Vec<_>, Vec<_>) = all.partition(|h| own.states[h.1].usable());
    good.truncate(k);
    leads.truncate(k);
    (good, leads)
}

fn own_now(state: &State) -> Option<Arc<(Own, Names)>> {
    if let Some(o) = state.own.read().unwrap().as_ref().filter(|o| !o.0.stale()) {
        return Some(o.clone());
    }
    let new = Own::open().ok().map(|o| {
        let names = Names::build(&o.index);
        Arc::new((o, names))
    });
    *state.own.write().unwrap() = new.clone();
    new
}

/// Our own entries for a question, in lists of their own: `own` can be used, `own_leads` cannot. `hits` stays what
/// Mathlib gives, so a caller that knows only protocol v1 as it was sees no difference.
fn add_own(state: &State, reply: &mut Value, req: &Value, query: &str, vector: Option<&[i8]>, by_name: bool, span: &mut Span) {
    let t = Instant::now();
    let Some(both) = own_now(state) else { return };
    let (own, names) = (&both.0, &both.1);
    let k = req["own_k"].as_u64().unwrap_or(5).clamp(1, 50) as usize;
    let mut found: Vec<((f32, usize), &str)> = vec![];
    if by_name {
        found.extend(names.search(query, 2 * k).into_iter().filter(|h| !own.archived(h.1)).map(|h| (h, "name")));
    }
    if let Some(v) = vector {
        let (good, leads) = own_vector_hits(own, v, k, embed::profile().floor);
        for h in good.into_iter().chain(leads) {
            if !found.iter().any(|f| f.0 .1 == h.1) {
                found.push((h, "vector"));
            }
        }
    }
    let (mut good, mut leads): (Vec<_>, Vec<_>) = found.into_iter().partition(|(h, _)| own.states[h.1].usable());
    good.truncate(k);
    leads.truncate(k);
    let shown: Vec<usize> = good.iter().chain(&leads).map(|(h, _)| h.1).collect();
    let count = |s: OwnState| shown.iter().filter(|i| own.states[**i] == s).count() as u64;
    span.set("own.hits", good.len() as u64);
    span.set("own.leads", leads.len() as u64);
    for s in [OwnState::KernelChecked, OwnState::Compiled, OwnState::Open, OwnState::Refuted, OwnState::ExtraAxioms, OwnState::Changed] {
        if count(s) > 0 {
            span.set(&format!("own.state.{}", s.name()), count(s));
        }
    }
    if !shown.is_empty() {
        span.set("own.age_days", shown.iter().map(|i| own.age_days(*i).to_string()).collect::<Vec<_>>().join(","));
        span.set("own.ids", shown.iter().map(|i| own.id(*i)).collect::<Vec<_>>().join(","));
    }
    reply["own"] = good.into_iter().map(|(h, s)| own_hit(own, h, s)).collect::<Vec<_>>().into();
    reply["own_leads"] = leads.into_iter().map(|(h, s)| own_hit(own, h, s)).collect::<Vec<_>>().into();
    span.set("own.us", t.elapsed().as_micros() as u64);
}

fn search(state: &Arc<State>, req: &Value, span: &mut Span) -> Value {
    let (index, names) = match &state.index {
        Ok(x) => (&x.0, &x.1),
        Err(e) => return refuse("not-ready", e, None),
    };
    let goal = req["goal"].as_str().map(str::trim).filter(|g| !g.is_empty());
    let query = req["query"].as_str().map(str::trim).filter(|q| !q.is_empty()).or(goal).unwrap_or("");
    if query.is_empty() {
        return refuse("bad-request", "query is empty", None);
    }
    let k = req["k"].as_u64().unwrap_or(10).clamp(1, 100) as usize;
    let looks_like_name = !query.contains(' ') && query.chars().any(|c| c == '.' || c == '_' || c.is_uppercase());
    let mode = req["mode"].as_str().unwrap_or("hybrid");
    span.set("search.mode", mode);
    span.set("search.k", k as u64);
    span.set("search.query_chars", query.chars().count() as u64);
    let mut hits: Vec<Value> = vec![];
    let mut seen = std::collections::HashSet::new();
    if mode == "name" || (mode == "hybrid" && looks_like_name) {
        let t = Instant::now();
        for h in names.search(query, k) {
            if seen.insert(h.1) {
                hits.push(hit(index, h, "name"));
            }
        }
        span.set("search.name_us", t.elapsed().as_micros() as u64);
    }
    let bm25 = |n: usize, span: &mut Span| -> Res<Vec<(f32, usize)>> {
        let text = state.text.as_ref().map_err(|e| e.clone())?;
        let t = Instant::now();
        let r = text.search(query, n);
        span.set("search.bm25_us", t.elapsed().as_micros() as u64);
        Ok(r)
    };
    if mode == "text" {
        match bm25(k, span) {
            Ok(r) => r.into_iter().filter(|h| seen.insert(h.1)).for_each(|h| hits.push(hit(index, h, "bm25"))),
            Err(e) => return refuse("not-ready", &e, None),
        }
    }
    let mut best = 0.0f32;
    let mut asked: Option<Vec<i8>> = None;
    let mut nearest: Vec<(f32, usize)> = vec![];
    // The second layer starts now and runs beside the first. A name needs no meaning, so it is not asked for one.
    let two = mode == "hybrid" && !looks_like_name && req["second"] != false;
    let beside = two.then(|| {
        let (state, query, n) = (state.clone(), query.to_string(), (3 * k).max(200));
        std::thread::spawn(move || state.second.as_ref().map_err(|e| e.clone())?.ask(&query, n))
    });
    let mut other: Vec<(f32, usize)> = vec![];
    let mut lane = Value::Null;
    if mode == "vector" || (mode == "hybrid" && hits.len() < k) {
        let t = Instant::now();
        let cached = state.cache.read().unwrap().get(query).cloned();
        let vector = match cached {
            Some(v) => v,
            None => match embed::queries(&[query]) {
                Ok(mut v) => {
                    let v = v.remove(0);
                    let mut c = state.cache.write().unwrap();
                    if c.len() > 10_000 {
                        c.clear();
                    }
                    c.insert(query.to_string(), v.clone());
                    v
                }
                Err(e) if hits.is_empty() => return refuse("not-ready", &e, Some(30)),
                Err(_) => vec![],
            },
        };
        span.set("search.embed_us", t.elapsed().as_micros() as u64);
        if !vector.is_empty() {
            let t = Instant::now();
            asked = Some(vector.clone());
            let floor = embed::profile().floor;
            let wide = if mode == "hybrid" { (3 * k).max(30) } else { k };
            let top = index.top(&vector, wide);
            span.set("search.vector_us", t.elapsed().as_micros() as u64);
            best = top.first().map_or(0.0, |h| h.0);
            if let Some(b) = beside {
                let t = Instant::now();
                match b.join().unwrap_or_else(|_| Err("it crashed".into())) {
                    Ok(a) => {
                        span.set("second.embed_us", a.embed_us);
                        span.set("second.vector_us", a.vector_us);
                        span.set("second.cached", a.cached);
                        lane = json!({ "best": (a.top.first().map_or(0.0, |h| h.0) as f64 * 1000.0).round() / 1000.0, "floor": (second::FLOOR as f64 * 1000.0).round() / 1000.0 });
                        other = a.top;
                    }
                    Err(e) => {
                        span.set("second.failed", true);
                        lane = json!({ "skipped": e });
                    }
                }
                // How long the first layer had to wait for the second.
                span.set("second.wait_us", t.elapsed().as_micros() as u64);
            }
            nearest = take_turns(&top, &other, 5);
            let sure = best >= floor || other.first().is_some_and(|h| h.0 >= second::FLOOR);
            if mode == "vector" {
                for h in top.into_iter().filter(|h| h.0 >= floor) {
                    if seen.insert(h.1) && hits.len() < k {
                        hits.push(hit(index, h, "vector"));
                    }
                }
            } else if sure {
                // Reciprocal rank fusion of the two vector lists and BM25. Only when one vector side is confident:
                // BM25 always finds some words, so on its own it cannot say that Mathlib lacks something.
                let mut fused: HashMap<usize, (f64, Option<f32>, Option<f32>, Option<f32>)> = HashMap::new();
                // With two layers, one being sure is enough for the whole of both lists: measured, trial 5.
                for (r, h) in other.iter().take(wide).enumerate() {
                    let e = fused.entry(h.1).or_default();
                    e.0 += 1.0 / (60.0 + r as f64);
                    e.3 = Some(h.0);
                }
                for (r, h) in top.iter().enumerate().filter(|(_, h)| h.0 >= floor || !other.is_empty()) {
                    let e = fused.entry(h.1).or_default();
                    e.0 += 1.0 / (60.0 + r as f64);
                    e.1 = Some(h.0);
                }
                // Experimental knobs, to be fixed once measured: the weight of BM25, and whether it may add names.
                let w = req["bm25_weight"].as_f64().unwrap_or(0.0);
                let add = req["bm25_adds"].as_bool().unwrap_or(true);
                let words = if w > 0.0 { bm25(wide, span).unwrap_or_default() } else { vec![] };
                for (r, h) in words.iter().enumerate() {
                    if !add && !fused.contains_key(&h.1) {
                        continue;
                    }
                    let e = fused.entry(h.1).or_default();
                    e.0 += w / (60.0 + r as f64);
                    e.2 = Some(h.0);
                }
                let mut order: Vec<_> = fused.into_iter().collect();
                order.sort_by(|a, b| b.1 .0.total_cmp(&a.1 .0).then(a.0.cmp(&b.0)));
                for (i, (_, cos, bm, lf)) in order {
                    if hits.len() >= k {
                        break;
                    }
                    if seen.insert(i) {
                        let Some(score) = cos.or(lf).or(bm) else { continue };
                        let from = [(bm, "bm25"), (cos, "vector"), (lf, "lean-finder")];
                        let source = from.iter().filter(|f| f.0.is_some()).map(|f| f.1).collect::<Vec<_>>().join("+");
                        hits.push(hit(index, (score, i), &source));
                    }
                }
            }
        }
    }
    span.set("search.hits", hits.len() as u64);
    let judge = |v: &mut Value, span: &mut Span| {
        if let (Some(goal), Some(vector)) = (goal, &asked) {
            let n = req["goal_k"].as_u64().unwrap_or(50).clamp(1, 200) as usize;
            try_goal(state, v, goal, req, &take_turns(&index.top(vector, n), &other, n), span);
        }
    };
    // The full-text mode searches words only, and our own index has none of that.
    let by_name = mode == "name" || (mode == "hybrid" && looks_like_name);
    let own = |v: &mut Value, span: &mut Span| {
        if req["own"] != false && mode != "text" {
            add_own(state, v, req, query, asked.as_deref(), by_name, span);
        }
    };
    if hits.is_empty() {
        let mut v = refuse("no-confident-hit", "nothing above the floor", None);
        v["best_score"] = ((best as f64 * 1000.0).round() / 1000.0).into();
        v["floor"] = ((embed::profile().floor as f64 * 1000.0).round() / 1000.0).into();
        v["mathlib_commit"] = state.commit.clone().into();
        v["nearest"] = nearest.into_iter().map(|h| hit(index, h, "below-floor")).collect::<Vec<_>>().into();
        if !lane.is_null() {
            v["second"] = lane;
        }
        own(&mut v, span);
        judge(&mut v, span);
        return v;
    }
    let mut v = json!({ "v": VERSION, "mathlib_commit": state.commit, "hits": hits });
    if !lane.is_null() {
        v["second"] = lane;
    }
    own(&mut v, span);
    judge(&mut v, span);
    v
}

/// The names that can go into Lean text as they are, without quotes.
fn plain_name(n: &str) -> bool {
    n.split('.').all(|c| {
        c.chars().next().is_some_and(|f| f.is_alphabetic() || f == '_') && c.chars().all(|x| x.is_alphanumeric() || "_'!?".contains(x) || ('₀'..='₉').contains(&x))
    })
}

/// One `example` per name, all about the same goal, and the line on which each starts. The first, without a name, tells
/// whether Lean understands the goal at all. An example without a message: the lemma closes the goal. With `sorry`: it
/// applies and leaves something to prove. With an error: it does not fit.
fn goal_file(prelude: &str, goal: &str, names: &[&str]) -> (String, Vec<u64>) {
    let mut code = format!("{}\nset_option autoImplicit false\nset_option maxHeartbeats 20000\n", prelude.trim_end());
    let mut starts = vec![];
    let mut add = |tactic: String| {
        starts.push(code.lines().count() as u64 + 1);
        code += &format!("example {}\n  := by {tactic}\n", goal.trim());
    };
    add("sorry".into());
    for n in names {
        let n = format!("_root_.{n}");
        add(format!(
            "first | exact {n} | (apply {n} <;> assumption) | (intros; apply {n} <;> assumption) | (symm; apply {n} <;> assumption) | (rw [{n}]; done) | (rw [← {n}]; done) | (apply {n} <;> sorry) | (rw [{n}]; sorry) | (rw [← {n}]; sorry)"
        ));
    }
    (code, starts)
}

#[test]
fn a_goal_file_knows_where_each_example_starts() {
    let (code, starts) = goal_file("import Mathlib\n", "(a : ℕ) :\n    a = a", &["rfl", "Eq.symm"]);
    let lines: Vec<&str> = code.lines().collect();
    assert_eq!(starts.len(), 3);
    assert!(starts.iter().all(|s| lines[*s as usize - 1].starts_with("example (a : ℕ)")));
    assert!(plain_name("Finset.card_le_card'") && plain_name("Nat.foo₀") && !plain_name("Foo.«term_+_»") && !plain_name("a b"));
}

/// Tries the best candidates on the caller's goal: Lean judges, so the floor of the vectors does not apply here. It uses
/// only a Lean that is idle now, so it never holds up a check, and puts what it finds in lists of its own.
fn try_goal(state: &Arc<State>, reply: &mut Value, goal: &str, req: &Value, ranked: &[(f32, usize)], span: &mut Span) {
    let Ok((index, _)) = &state.index else { return };
    let prelude = req["prelude"].as_str().unwrap_or("import Mathlib");
    let limit = req["timeout_s"].as_u64().unwrap_or(20).clamp(5, 120);
    let tried: Vec<(f32, usize)> = ranked.iter().filter(|h| plain_name(index.record(h.1).name)).copied().collect();
    let names: Vec<&str> = tried.iter().map(|h| index.record(h.1).name).collect();
    let (code, starts) = goal_file(prelude, goal, &names);
    let t = Instant::now();
    let r = with_lean(state, &code, true, span, |lean| {
        let v = lean.tool("lean_run_code", json!({ "code": code }), limit)?;
        stale_imports(&v).map_or(Ok(v), Err)
    });
    span.set("goal.us", t.elapsed().as_micros() as u64);
    span.set("goal.tried", names.len() as u64);
    let skipped = match r {
        None => "no warm Lean is idle".to_string(),
        Some((_, Err(e))) => e.chars().take(200).collect(),
        Some((_, Ok(v))) if v["timed_out"] == true => format!("Lean did not finish in {limit} s"),
        Some((_, Ok(v))) => {
            let (mut errors, mut open) = (vec![false; starts.len()], vec![false; starts.len()]);
            for d in v["diagnostics"].as_array().into_iter().flatten() {
                let line = d["line"].as_u64().unwrap_or(0);
                // A message before the first example is about the prelude, so about the goal.
                let i = starts.partition_point(|s| *s <= line).saturating_sub(1);
                if d["severity"] == "error" {
                    errors[i] = true;
                    if i == 0 && reply.get("goal_error").is_none() {
                        reply["goal_error"] = d["message"].as_str().unwrap_or("?").chars().take(500).collect::<String>().into();
                    }
                } else if d["message"].as_str().is_some_and(|m| m.contains("declaration uses") && m.contains("sorry")) {
                    open[i] = true;
                }
            }
            if errors[0] {
                span.set("goal.understood", false);
                return;
            }
            let list = |want_open: bool| -> Vec<Value> {
                (0..tried.len()).filter(|i| !errors[i + 1] && open[i + 1] == want_open).map(|i| hit(index, tried[i], "vector+lean")).collect()
            };
            let (closes, applies) = (list(false), list(true));
            span.set("goal.closes", closes.len() as u64);
            span.set("goal.applies", applies.len() as u64);
            reply["closes"] = closes.into();
            reply["applies"] = applies.into();
            return;
        }
    };
    span.set("goal.skipped", true);
    reply["goal_skipped"] = skipped.into();
}

/// How many bytes the two texts share at their start.
fn shared_start(a: &str, b: &str) -> usize {
    a.bytes().zip(b.bytes()).take_while(|(x, y)| x == y).count()
}

/// Takes a ready Lean, preferring one that is free, and of those the one whose last text starts most like `code`:
/// it has that part in memory. None when none is ready. With `idle`, only a Lean that is free now, and the one whose last
/// text is the shortest: the least is lost when a writer comes back to it.
fn with_lean<T>(state: &Arc<State>, code: &str, idle: bool, span: &mut Span, f: impl FnOnce(&mut Lean) -> Res<T>) -> Option<(usize, Res<T>)> {
    let t = Instant::now();
    let mut guard = None;
    let mut shared = 0;
    for (i, m) in state.leans.iter().enumerate() {
        if let Ok(g) = m.try_lock() {
            if let Slot::Ready(lean) = &*g {
                let n = shared_start(&lean.last, code);
                // `>=` on ties would move every new text to the last Lean; an unused Lean wins over a used one.
                let better = match (&guard, idle) {
                    (None, _) => true,
                    (Some((_, _, len)), true) => lean.last.len() < *len,
                    (Some(_), false) => n > shared || (n == shared && lean.last.is_empty()),
                };
                if better {
                    shared = n;
                    let len = lean.last.len();
                    guard = Some((i, g, len));
                }
            }
        }
    }
    if guard.is_none() && !idle {
        for (i, m) in state.leans.iter().enumerate() {
            let g = m.lock().unwrap();
            if let Slot::Ready(lean) = &*g {
                shared = shared_start(&lean.last, code);
                guard = Some((i, g, 0));
                break;
            }
        }
    }
    let (i, mut g, _) = guard?;
    span.set("lean.wait_us", t.elapsed().as_micros() as u64);
    span.set("lean.child", i as u64);
    let Slot::Ready(lean) = &mut *g else { unreachable!() };
    let t = Instant::now();
    span.set("lean.shared_pct", (shared * 100 / code.len().max(1)) as u64);
    let r = f(lean);
    lean.last = code.to_string();
    span.set("lean.us", t.elapsed().as_micros() as u64);
    lean.checks += 1;
    let restart = r.as_ref().err().is_some_and(|e| e.starts_with("timeout") || e.starts_with("stale-imports") || e.contains("exited")) || lean.checks >= state.recycle;
    if restart {
        span.set("lean.recycled", true);
        *g = Slot::Warming;
        drop(g);
        let s = state.clone();
        std::thread::spawn(move || warm(&s, i));
    }
    Some((i, r))
}

fn lean_status(state: &State) -> Value {
    let all: Vec<&str> = state
        .leans
        .iter()
        .map(|m| match m.try_lock() {
            Err(_) => "busy",
            Ok(g) => match &*g {
                Slot::Warming => "warming",
                Slot::Ready(_) => "ready",
                Slot::Failed(e, _) if e.contains("timeout") => "failed: timeout",
                Slot::Failed(e, _) if e.starts_with("stale-imports") => "failed: stale-imports",
                Slot::Failed(..) => "failed",
            },
        })
        .collect();
    json!(all)
}

/// Starts the failed Leans again, one at a time, and returns why the last one failed.
fn retry_failed(state: &Arc<State>) -> Option<String> {
    let mut why = None;
    let mut started = false;
    for (i, m) in state.leans.iter().enumerate() {
        let Ok(mut g) = m.try_lock() else { continue };
        let Slot::Failed(e, at) = &*g else { continue };
        why = Some(e.clone());
        if !started && at.elapsed() >= RETRY_FAILED {
            started = true;
            *g = Slot::Warming;
            let s = state.clone();
            std::thread::spawn(move || warm(&s, i));
        }
    }
    why
}

fn check(state: &Arc<State>, req: &Value, span: &mut Span) -> Value {
    let Some(code) = req["code"].as_str() else { return refuse("bad-request", "code is missing", None) };
    let limit = req["timeout_s"].as_u64().unwrap_or(120).clamp(5, 600);
    span.set("check.code_lines", code.lines().count() as u64);
    if let Some(label) = req["label"].as_str().filter(|l| l.len() <= 80 && l.bytes().all(|b| b.is_ascii_alphanumeric() || b"/-_.".contains(&b))) {
        span.set("check.label", label);
    }
    let r = with_lean(state, code, false, span, |lean| {
        let v = lean.tool("lean_run_code", json!({ "code": code }), limit)?;
        stale_imports(&v).map_or(Ok(v), Err)
    });
    let failed = retry_failed(state);
    match r {
        None => {
            let why = failed.map_or(String::new(), |e| format!(" ({e})"));
            refuse("not-ready", &format!("no warm Lean yet: {}{why}", lean_status(state)), Some(20))
        }
        Some((_, Err(e))) => {
            span.set("error", e.chars().take(120).collect::<String>());
            refuse(if e.starts_with("timeout") { "timeout" } else { "not-ready" }, &e, Some(20))
        }
        Some((_, Ok(v))) => {
            let ds = v["diagnostics"].as_array().cloned().unwrap_or_default();
            let errors = ds.iter().filter(|d| d["severity"] == "error").count();
            let sorry = ds.iter().any(|d| d["message"].as_str().is_some_and(|m| m.contains("declaration uses") && m.contains("sorry")));
            span.set("check.errors", errors as u64);
            span.set("check.sorry", sorry);
            json!({ "v": VERSION, "ok": errors == 0 && !sorry && v["timed_out"] != true, "errors": errors, "sorry": sorry,
                    "timed_out": v["timed_out"] == true, "diagnostics": ds })
        }
    }
}

fn health(state: &State) -> Value {
    json!({ "v": VERSION, "mathlib_commit": state.commit, "index": state.index.as_ref().map(|(i, _)| i.len()).map_err(|e| e.clone()),
            "text": state.text.as_ref().map(|_| "ready").map_err(|e| e.clone()), "own": own_now(state).map(|o| o.0.index.len()), "leans": lean_status(state), "uptime_s": state.started.elapsed().as_secs(), "served": state.served.load(Ordering::Relaxed) })
}

fn answer(state: &Arc<State>, line: &str) -> Value {
    let req: Value = match serde_json::from_str(line) {
        Ok(v) => v,
        Err(e) => return refuse("bad-request", &format!("not JSON: {e}"), None),
    };
    if req["v"].as_u64().is_some_and(|v| v != VERSION) {
        return refuse("bad-version", &format!("this service speaks v{VERSION}"), None);
    }
    let kind = req["kind"].as_str().unwrap_or("");
    let mut span = Span::new(&format!("lemma-finder.{kind}"), req["trace"].as_str(), req["parent"].as_str());
    span.set("request.kind", kind);
    let mut reply = match kind {
        "health" => health(state),
        "search" => search(state, &req, &mut span),
        "check" => check(state, &req, &mut span),
        _ => refuse("bad-request", "kind is health, search or check", None),
    };
    if let Some(r) = reply.get("refused").and_then(Value::as_str) {
        span.set("refused", r);
    }
    reply["span"] = json!({ "trace": span.trace, "id": span.id });
    state.served.fetch_add(1, Ordering::Relaxed);
    span.end();
    reply
}

fn client(state: Arc<State>, stream: TcpStream) {
    let Ok(read) = stream.try_clone() else { return };
    let mut write = stream;
    let _ = write.set_nodelay(true);
    for line in BufReader::new(read).lines() {
        let Ok(line) = line else { break };
        if line.trim().is_empty() {
            continue;
        }
        let reply = answer(&state, &line);
        if writeln!(write, "{reply}").is_err() {
            break;
        }
    }
}

pub fn run(port: u16, leans: usize, recycle: u64) -> Res<()> {
    let listener = TcpListener::bind(("127.0.0.1", port)).map_err(|e| format!("port {port}: {e}"))?;
    eprintln!("lemma-finder serve: listening on 127.0.0.1:{port}, loading the index");
    let t = Instant::now();
    let index = Index::open().map(|i| {
        let n = Names::build(&i);
        (i, n)
    });
    let commit = match (&index, mathlib_revision()) {
        (_, Ok(c)) => c,
        (_, Err(e)) => format!("unknown ({e})"),
    };
    eprintln!("index: {} in {:.1} s", index.as_ref().map_or_else(|e| e.clone(), |(i, _)| format!("{} records", i.len())), t.elapsed().as_secs_f32());
    let state = Arc::new(State {
        own: RwLock::new(None),
        text: crate::text::Text::open(&commit),
        index,
        commit,
        leans: (0..leans).map(|_| Mutex::new(Slot::Warming)).collect(),
        recycle,
        started: Instant::now(),
        served: AtomicU64::new(0),
        cache: RwLock::new(HashMap::new()),
        second: Second::open(),
    });
    for i in 0..leans {
        let s = state.clone();
        // One after the other: two Leans loading Mathlib at once peak together.
        std::thread::spawn(move || {
            std::thread::sleep(Duration::from_secs(40 * i as u64));
            warm(&s, i)
        });
    }
    for stream in listener.incoming().flatten() {
        let s = state.clone();
        std::thread::spawn(move || client(s, stream));
    }
    Ok(())
}

/// `lemma-finder ask`: one request from stdin to the running service, its reply on stdout. For callers
/// without sockets, such as Lua. When nothing listens, it prints `{"v":1,"refused":"absent",...}` and exits 1.
pub fn ask(port: u16) -> Res<()> {
    let mut input = String::new();
    std::io::Read::read_to_string(&mut std::io::stdin(), &mut input).map_err(|e| e.to_string())?;
    let req: Value = serde_json::from_str(&input).map_err(|e| format!("not JSON: {e}"))?;
    fn absent<T>(port: u16) -> impl Fn(std::io::Error) -> T {
        move |e| {
            println!("{}", json!({ "v": VERSION, "refused": "absent", "detail": format!("nothing answers on 127.0.0.1:{port}: {e}") }));
            std::process::exit(1)
        }
    }
    let addr = std::net::SocketAddr::from(([127, 0, 0, 1], port));
    let mut s = TcpStream::connect_timeout(&addr, Duration::from_secs(1)).unwrap_or_else(absent(port));
    let _ = s.set_nodelay(true);
    let _ = s.set_read_timeout(Some(Duration::from_secs(900)));
    writeln!(s, "{req}").unwrap_or_else(absent(port));
    let mut line = String::new();
    BufReader::new(s).read_line(&mut line).unwrap_or_else(absent(port));
    print!("{line}");
    Ok(())
}

/// `lemma-finder check FILE [TIMEOUT_S]`: checks FILE on a warm Lean and prints the messages the way `lean FILE`
/// does (`FILE:line:column: severity: message`, column from 0). Exit 0 without errors, 1 with errors, and 75
/// (EX_TEMPFAIL) with the reason on stderr when no warm Lean could check it: the caller then runs Lean itself.
pub fn check_file(file: &str, limit: u64, port: u16) -> Res<()> {
    let code = std::fs::read_to_string(file).map_err(|e| format!("{file}: {e}"))?;
    let tempfail = |why: String| -> ! {
        eprintln!("warm Lean unavailable: {why}");
        std::process::exit(75)
    };
    let addr = std::net::SocketAddr::from(([127, 0, 0, 1], port));
    let mut s = TcpStream::connect_timeout(&addr, Duration::from_secs(1)).unwrap_or_else(|e| tempfail(e.to_string()));
    let _ = s.set_nodelay(true);
    let _ = s.set_read_timeout(Some(Duration::from_secs(limit + 60)));
    let mut req = json!({ "v": VERSION, "kind": "check", "code": code, "timeout_s": limit });
    for (key, var) in [("trace", "TRACEPARENT_TRACE"), ("parent", "TRACEPARENT_SPAN")] {
        if let Ok(v) = std::env::var(var) {
            req[key] = v.into();
        }
    }
    writeln!(s, "{req}").unwrap_or_else(|e| tempfail(e.to_string()));
    let mut line = String::new();
    BufReader::new(s).read_line(&mut line).unwrap_or_else(|e| tempfail(e.to_string()));
    let reply: Value = serde_json::from_str(&line).unwrap_or_else(|e| tempfail(format!("bad reply: {e}")));
    if let Some(r) = reply["refused"].as_str() {
        tempfail(format!("{r}: {}", reply["detail"].as_str().unwrap_or("")));
    }
    for d in reply["diagnostics"].as_array().into_iter().flatten() {
        let col = d["column"].as_u64().unwrap_or(1).saturating_sub(1);
        println!("{file}:{}:{col}: {}: {}", d["line"].as_u64().unwrap_or(0), d["severity"].as_str().unwrap_or("error"), d["message"].as_str().unwrap_or(""));
    }
    std::process::exit(if reply["errors"].as_u64().unwrap_or(1) == 0 { 0 } else { 1 })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn stale_imports_are_not_a_proof_error() {
        let d = |line: u64, m: &str| json!({ "diagnostics": [{ "severity": "error", "line": line, "message": m }] });
        assert!(stale_imports(&d(1, "Imports are out of date and must be rebuilt; use the \"Restart File\" command in your editor.")).is_some());
        assert!(stale_imports(&d(1, "unknown module prefix 'Foo'")).is_none());
        assert!(stale_imports(&d(7, "Imports are out of date")).is_none());
        assert!(stale_imports(&json!({ "diagnostics": [] })).is_none());
    }
}
