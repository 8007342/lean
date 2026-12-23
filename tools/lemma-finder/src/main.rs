//! Finds Mathlib lemmas from a question in plain words. See README.md.

mod embed;
mod eval;
mod index;
mod own;
mod second;
mod serve;
mod text;

use std::path::PathBuf;
use std::fs::OpenOptions;
use std::io::Write;
use std::process::{exit, Command};

pub type Res<T> = Result<T, String>;

const USAGE: &str = "usage: lemma-finder extract
       lemma-finder build [--minutes 25]
       lemma-finder import-second <folder>
       lemma-finder search \"<question>\" [-k 10] [--no-check]
       lemma-finder eval [dev|held|all | file <questions.tsv> | own [<questions.tsv>]]
       lemma-finder own [list | ids]
       lemma-finder text
       lemma-finder ask < request.json
       lemma-finder check FILE [TIMEOUT_S]
       lemma-finder serve [--port 7701] [--leans 1] [--recycle 300]";

pub fn repo() -> PathBuf {
    PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
}

/// All data lives here, never in the repository.
pub fn data_dir() -> PathBuf {
    match std::env::var_os("LEMMA_INDEX") {
        Some(d) => d.into(),
        None => PathBuf::from(std::env::var_os("HOME").expect("HOME is not set"))
            .join(".cache/tillandsias-project")
            .join(embed::profile().folder),
    }
}

/// The Mathlib commit that lake-manifest.json pins.
pub fn mathlib_revision() -> Res<String> {
    let path = repo().join("lean/lake-manifest.json");
    let text = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let field = |s: &str, key: &str| -> Option<String> {
        let rest = &s[s.find(&format!("\"{key}\":"))? + key.len() + 3..];
        Some(rest.split('"').nth(1)?.to_string())
    };
    text.split('{')
        .find(|p| field(p, "name").as_deref() == Some("mathlib"))
        .and_then(|p| field(p, "rev"))
        .ok_or("no mathlib entry in lake-manifest.json".into())
}

fn extract() -> Res<()> {
    let dir = data_dir();
    std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let revision = mathlib_revision()?;
    let new = dir.join("records.new");
    let status = Command::new("lake")
        .current_dir(repo().join("lean"))
        .args(["env", "lean", "--run", "../tools/lemma-finder/Extract.lean"])
        .arg(&new)
        .args(["", "6"])
        .status()
        .map_err(|e| format!("lake: {e}"))?;
    if !status.success() {
        return Err(format!("extraction failed: {status}"));
    }
    if mathlib_revision()? != revision {
        return Err("lake-manifest.json changed during extraction".into());
    }
    let records = std::fs::read_to_string(&new).map_err(|e| e.to_string())?;
    // First line: the revision, so records can never be taken for another Mathlib's.
    std::fs::write(&new, format!("{revision}\n{records}")).map_err(|e| e.to_string())?;
    std::fs::rename(&new, dir.join("records.tsv")).map_err(|e| e.to_string())
}

/// Reads a JSON string up to its closing quote, with each run of white space as one space.
fn one_line(json: &str) -> String {
    let (mut s, mut chars) = (String::new(), json.chars());
    while let Some(c) = chars.next() {
        match c {
            '"' => break,
            '\\' => match chars.next() {
                Some('n' | 't' | 'r') => s.push(' '),
                Some('u') => {
                    let code: String = chars.by_ref().take(4).collect();
                    s.push(u32::from_str_radix(&code, 16).ok().and_then(char::from_u32).unwrap_or('?'));
                }
                Some(c) => s.push(c),
                None => break,
            },
            c => s.push(c),
        }
    }
    s.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// The signature Lean prints for each name, or None where Lean rejects the name.
fn check(names: &[&str]) -> Res<Vec<Option<String>>> {
    let mut source = String::from("import Mathlib\n");
    for n in names {
        source += &format!("#check {n}\n");
    }
    let io = |e: std::io::Error| format!("not-ready: {e}");
    // The lane's `lake` does not forward stdin, so Lean needs a file. Eight files are reused
    // under a lock, so searches can run side by side and nothing piles up.
    let (path, mut file) = (0..8)
        .find_map(|i| {
            let path = data_dir().join(format!("check-{i}.lean"));
            let file = OpenOptions::new().write(true).create(true).truncate(false).open(&path).ok()?;
            file.try_lock().ok().map(|_| (path, file))
        })
        .ok_or("not-ready: eight other checks are running, try again")?;
    file.set_len(0).map_err(io)?;
    file.write_all(source.as_bytes()).map_err(io)?;
    let out = Command::new("lake")
        .current_dir(repo().join("lean"))
        .args(["env", "lean", "--json"])
        .arg(&path)
        .output()
        .map_err(io)?;
    let text = String::from_utf8_lossy(&out.stdout);
    // None: Lean said nothing about this name; Some(None): an error; Some(Some(s)): confirmed.
    let mut found: Vec<Option<Option<String>>> = vec![None; names.len()];
    for message in text.lines() {
        let line = message
            .split_once("\"pos\":{")
            .and_then(|(_, p)| p.split_once("\"line\":"))
            .and_then(|(_, n)| n.split(|c: char| !c.is_ascii_digit()).next()?.parse::<usize>().ok());
        let Some(i) = line.and_then(|l| l.checked_sub(2)).filter(|i| *i < names.len()) else { continue };
        if message.contains("\"severity\":\"error\"") {
            found[i] = Some(None);
        } else if message.contains("\"severity\":\"information\"") && found[i].is_none() {
            let data = message.split_once("\"data\":\"").map_or("", |(_, d)| d);
            found[i] = Some(Some(one_line(data)));
        }
    }
    if found.iter().any(|f| f.is_none()) {
        let err = String::from_utf8_lossy(&out.stderr);
        let first = err.lines().chain(text.lines()).next().unwrap_or("no output").to_string();
        return Err(format!("not-ready: Lean could not check the names ({first}); --no-check skips this"));
    }
    Ok(found.into_iter().map(|f| f.unwrap()).collect())
}

fn clip(s: &str, max: usize) -> String {
    match s.char_indices().nth(max) {
        Some((i, _)) => format!("{} ...", &s[..i]),
        None => s.to_string(),
    }
}

/// Our own entries above the floor, as the service gives them. Empty when there is no index of them.
fn own_hits(query: &[i8], k: usize, floor: f32) -> Vec<serde_json::Value> {
    let Ok(own) = own::Own::open() else { return vec![] };
    let (good, leads) = serve::own_vector_hits(&own, query, k, floor);
    good.into_iter().chain(leads).map(|h| serve::own_hit(&own, h, "vector")).collect()
}

fn print_own(hits: &[serde_json::Value]) {
    if !hits.is_empty() {
        println!("\nFrom this project (not in Mathlib):");
    }
    for h in hits {
        let s = |k: &str| h[k].as_str().unwrap_or("").to_string();
        println!("{}  {}:{}  {:.3}  {}", s("name"), s("file"), h["line"], h["score"].as_f64().unwrap_or(0.0), s("state"));
        if h["warning"].is_string() {
            println!("    {}", s("warning"));
        }
        println!("    {}", clip(&s("signature"), 400));
    }
}

fn search(question: &str, k: usize, checked: bool) -> Res<()> {
    let index = index::Index::open()?;
    let query = embed::queries(&[question])?.remove(0);
    let hits = index.top(&query, k);
    let floor = embed::profile().floor;
    let best = hits.first().map_or(0.0, |h| h.0);
    let own = own_hits(&query, k.min(5), floor);
    if best < floor {
        if own.is_empty() {
            return Err(format!("unsupported: nothing close enough (best score {best:.3}, floor {floor})"));
        }
        println!("Mathlib: nothing close enough (best score {best:.3}, floor {floor})");
        print_own(&own);
        return Ok(());
    }
    let records: Vec<_> = hits.iter().map(|h| index.record(h.1)).collect();
    let signatures = if checked {
        check(&records.iter().map(|r| r.name).collect::<Vec<_>>())?
    } else {
        records.iter().map(|r| Some(r.signature.to_string())).collect()
    };
    let mut dropped = 0;
    for ((score, _), (r, sig)) in hits.iter().zip(records.iter().zip(signatures)) {
        let Some(sig) = sig else {
            dropped += 1;
            continue;
        };
        // Lean prints `name.{u} (x : X) : T`; the name is already on the line above.
        let sig = sig.strip_prefix(r.name).unwrap_or(&sig);
        let sig = match sig.strip_prefix(".{") {
            Some(s) => s.split_once('}').map_or(s, |(_, s)| s),
            None => sig,
        };
        let sig = index::without_types(sig.trim());
        println!("{}  {}:{}  {score:.3}\n    {}", r.name, r.module, r.line, clip(&sig, 400));
    }
    if dropped > 0 {
        println!("dropped {dropped} names that Lean rejects");
    }
    if !checked {
        println!("unchecked: Lean has not confirmed these names");
    }
    print_own(&own);
    Ok(())
}

fn run(args: &[String]) -> Res<()> {
    let usage = || USAGE.to_string();
    let rest = args.get(1..).unwrap_or(&[]);
    match args.first().map(String::as_str) {
        Some("extract") if rest.is_empty() => extract(),
        Some("build") => {
            let minutes = match rest {
                [] => 25,
                [f, n] if f == "--minutes" => n.parse().map_err(|_| usage())?,
                _ => return Err(usage()),
            };
            index::build(minutes)
        }
        Some("search") => {
            let (mut question, mut k, mut checked) = (None, 10, true);
            let mut it = rest.iter();
            while let Some(a) = it.next() {
                match a.as_str() {
                    "-k" => {
                        k = it.next().and_then(|n| n.parse().ok()).ok_or_else(usage)?;
                    }
                    "--no-check" => checked = false,
                    _ if question.is_none() && !a.trim().is_empty() => question = Some(a),
                    _ => return Err(usage()),
                }
            }
            if k == 0 || k > 100 {
                return Err("-k must be from 1 to 100".into());
            }
            search(question.ok_or_else(usage)?, k, checked)
        }
        Some("check") if !rest.is_empty() && rest.len() <= 2 => {
            let port = std::env::var("LEMMA_PORT").ok().and_then(|p| p.parse().ok()).unwrap_or(7701);
            let limit = rest.get(1).map_or(Ok(120), |n| n.parse()).map_err(|_| usage())?;
            serve::check_file(&rest[0], limit, port)
        }
        Some("ask") => {
            let port = std::env::var("LEMMA_PORT").ok().and_then(|p| p.parse().ok()).unwrap_or(7701);
            serve::ask(port)
        }
        Some("import-second") if rest.len() == 1 => second::import(std::path::Path::new(&rest[0])),
        Some("own") if rest.is_empty() => own::update(),
        Some("own") if rest == ["list"] => own::list(),
        Some("own") if rest == ["ids"] => own::ids(),
        Some("eval") if rest.len() < 3 && rest.first().is_some_and(|a| a == "own") => eval::run_own(rest.get(1).map(String::as_str)),
        Some("text") if rest.is_empty() => {
            let index = index::Index::open()?;
            let t = std::time::Instant::now();
            text::build(&index, &mathlib_revision()?)?;
            println!("full-text index: {} records in {:.0} s", index.len(), t.elapsed().as_secs_f32());
            Ok(())
        }
        Some("serve") => {
            let (mut port, mut leans, mut recycle) = (7701u16, 1usize, 300u64);
            let mut it = rest.iter();
            while let Some(a) = it.next() {
                let n = it.next().ok_or_else(usage)?;
                match a.as_str() {
                    "--port" => port = n.parse().map_err(|_| usage())?,
                    "--leans" => leans = n.parse().map_err(|_| usage())?,
                    "--recycle" => recycle = n.parse().map_err(|_| usage())?,
                    _ => return Err(usage()),
                }
            }
            serve::run(port, leans.clamp(0, 4), recycle.max(1))
        }
        Some("eval") if rest.len() == 2 && rest[0] == "file" => eval::run_file(&rest[1]),
        Some("eval") => eval::run(rest.first().map_or("dev", String::as_str)),
        _ => Err(usage()),
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if let Err(e) = run(&args) {
        // Refusals are answers: they go to stdout, so an agent always sees them.
        println!("{e}");
        exit(if e.starts_with("unsupported:") { 3 } else { 1 });
    }
}
