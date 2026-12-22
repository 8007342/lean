//! The index of our own theorems and definitions: `LeanBoard/Proofs`, `LeanBoard/Defs` and the long tail in `Tail/`.
//! Small, one per checkout, and apart from the Mathlib index, so that it can change after every lemma.
//!
//! On disk: files.tsv (one line per Lean file: module, key, sha256, quick hash, own imports, first commit), records.tsv
//! (as in the Mathlib index, with two more fields) and vectors.i8. A file is looked at again only when its key changes:
//! a hash of its text, the text of what it imports, the toolchain, the manifest and the extractor.
//!
//! What may be said about a lemma is decided when it is read, never stored: see `state`.

use crate::embed::{profile, Vector};
use crate::index::{document, Index};
use crate::{data_dir, repo, Res};
use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

const FORMAT: &str = "own-1";
const PINNED: [&str; 2] = ["lean-toolchain", "lake-manifest.json"];

fn fnv(parts: &[&str]) -> String {
    let mut h = 0xcbf29ce484222325u64;
    for p in parts {
        // The zero byte keeps ("ab", "c") apart from ("a", "bc").
        h = p.bytes().chain([0]).fold(h, |h, b| (h ^ b as u64).wrapping_mul(0x100000001b3));
    }
    format!("{h:016x}")
}

fn lean() -> PathBuf {
    repo().join("lean")
}

/// One folder per checkout: two branches do not have the same lemmas.
pub fn dir() -> PathBuf {
    match std::env::var_os("LEMMA_OWN") {
        Some(d) => d.into(),
        None => {
            let here = repo().canonicalize().unwrap_or_else(|_| repo());
            data_dir().with_file_name(format!("{}-own-{}", profile().folder, &fnv(&[&here.to_string_lossy()])[..8]))
        }
    }
}

fn path_of(module: &str) -> String {
    module.replace('.', "/") + ".lean"
}

/// Our Lean files by module. `Statements/` stays out: every statement there ends in `sorry` by design.
fn sources() -> Res<HashMap<String, String>> {
    fn walk(dir: &Path, prefix: &str, out: &mut HashMap<String, String>) -> std::io::Result<()> {
        for e in fs::read_dir(dir)? {
            let e = e?;
            let name = e.file_name().to_string_lossy().to_string();
            if e.file_type()?.is_dir() {
                walk(&e.path(), &format!("{prefix}.{name}"), out)?;
            } else if let Some(stem) = name.strip_suffix(".lean") {
                out.insert(format!("{prefix}.{stem}"), fs::read_to_string(e.path())?);
            }
        }
        Ok(())
    }
    let mut out = HashMap::new();
    for (folder, prefix) in [("LeanBoard/Proofs", "LeanBoard.Proofs"), ("LeanBoard/Defs", "LeanBoard.Defs"), ("Tail", "Tail")] {
        let d = lean().join(folder);
        if d.exists() {
            walk(&d, prefix, &mut out).map_err(|e| format!("{}: {e}", d.display()))?;
        }
    }
    Ok(out)
}

fn imports(text: &str) -> Vec<String> {
    text.lines()
        .filter_map(|l| l.trim_start().strip_prefix("import "))
        .flat_map(str::split_whitespace)
        .filter(|m| m.starts_with("LeanBoard.") || m.starts_with("Tail."))
        .map(str::to_string)
        .collect()
}

/// `module` and everything of ours that it imports. None when a file is missing.
fn closure(module: &str, imports: &HashMap<String, Vec<String>>) -> Option<HashSet<String>> {
    let (mut seen, mut todo) = (HashSet::new(), vec![module.to_string()]);
    while let Some(m) = todo.pop() {
        if seen.contains(&m) {
            continue;
        }
        todo.extend(imports.get(&m)?.iter().cloned());
        seen.insert(m);
    }
    Some(seen)
}

#[derive(Clone)]
struct File {
    key: String,
    sha: String,
    quick: String,
    imports: Vec<String>,
    born: u64,
}

fn read_files() -> HashMap<String, File> {
    let text = fs::read_to_string(dir().join("files.tsv")).unwrap_or_default();
    text.lines()
        .filter_map(|l| {
            let f: Vec<&str> = l.split('\t').collect();
            let [m, key, sha, quick, imports, born] = f[..] else { return None };
            let imports = imports.split(',').filter(|s| !s.is_empty()).map(str::to_string).collect();
            Some((m.into(), File { key: key.into(), sha: sha.into(), quick: quick.into(), imports, born: born.parse().ok()? }))
        })
        .collect()
}

fn now() -> u64 {
    SystemTime::now().duration_since(UNIX_EPOCH).map_or(0, |d| d.as_secs())
}

/// When the file first came into the repository; now, when it is not committed yet.
fn born(module: &str) -> u64 {
    let out = Command::new("git").current_dir(lean()).args(["log", "--format=%ct", "--", &path_of(module)]).output();
    out.ok().and_then(|o| String::from_utf8_lossy(&o.stdout).lines().last()?.trim().parse().ok()).unwrap_or_else(now)
}

fn sha256(paths: &[String]) -> Res<HashMap<String, String>> {
    let out = Command::new("sha256sum").current_dir(lean()).arg("--").args(paths).output().map_err(|e| format!("sha256sum: {e}"))?;
    if !out.status.success() {
        return Err("sha256sum failed".into());
    }
    Ok(String::from_utf8_lossy(&out.stdout).lines().filter_map(|l| l.split_once("  ").map(|(a, b)| (b.into(), a.into()))).collect())
}

fn lake(args: &[&str]) -> Res<()> {
    let out = Command::new("lake").current_dir(lean()).args(args).output().map_err(|e| format!("lake: {e}"))?;
    if out.status.success() {
        return Ok(());
    }
    let text = String::from_utf8_lossy(&out.stdout).to_string() + &String::from_utf8_lossy(&out.stderr);
    Err(text.lines().find(|l| l.contains("error") || l.contains("refused")).unwrap_or("lake failed").chars().take(300).collect())
}

/// Lean or Lake did not run at all. That says nothing about the file, so the index must stay as it is.
fn setup_fault(e: &str) -> bool {
    e.starts_with("refused:") || e.starts_with("lake: ")
}

/// The records of modules that are compiled.
fn read_records(modules: &[String], tail: &str) -> Res<Vec<String>> {
    let out = dir().join(format!("new-{}.tsv", fnv(&[&modules[0]])));
    let out_arg = out.to_string_lossy().to_string();
    let script = "../tools/lemma-finder/ExtractOwn.lean";
    let args: Vec<&str> = ["env", "lean", "--run", script, &out_arg, tail].into_iter().chain(modules.iter().map(String::as_str)).collect();
    lake(&args)?;
    let text = fs::read_to_string(&out).map_err(|e| e.to_string())?;
    let _ = fs::remove_file(&out);
    Ok(text.lines().map(str::to_string).collect())
}

/// Compiles and reads the files that changed. A file that does not compile is reported and stays out.
fn extract(changed: &[String], all: &HashMap<String, Vec<String>>) -> Res<(Vec<String>, HashSet<String>)> {
    let tail = dir().join("tail");
    let tail_arg = tail.to_string_lossy().to_string();
    let (tails, mut board): (Vec<String>, Vec<String>) = changed.iter().cloned().partition(|m| m.starts_with("Tail."));
    let mut failed = HashSet::new();
    // One call of Lake for everything: starting it costs more than what it finds to do.
    let mut needed: Vec<&str> =
        board.iter().chain(tails.iter().flat_map(|m| &all[m])).map(String::as_str).filter(|m| m.starts_with("LeanBoard.")).collect();
    needed.sort();
    needed.dedup();
    if !needed.is_empty() && lake(&["build"].into_iter().chain(needed.iter().copied()).collect::<Vec<_>>()).is_err() {
        for m in &needed {
            if let Err(e) = lake(&["build", m]) {
                if setup_fault(&e) {
                    return Err(format!("not-ready: {e}"));
                }
                println!("does not compile, left out: {m}: {e}");
                failed.insert(m.to_string());
            }
        }
    }
    board.retain(|m| !failed.contains(m));
    let mut lines = if board.is_empty() { vec![] } else { read_records(&board, &tail_arg)? };
    // Lake does not know the tail, and a file there may declare a name that another one has: one process each, four at a time.
    let one = |m: &String| -> Res<Vec<String>> {
        if let Some(i) = all[m].iter().find(|i| failed.contains(*i)) {
            return Err(format!("needs {i}"));
        }
        let olean = tail.join(m.replace('.', "/") + ".olean");
        fs::create_dir_all(olean.parent().unwrap()).map_err(|e| e.to_string())?;
        lake(&["env", "lean", "-o", &olean.to_string_lossy(), &path_of(m)])?;
        read_records(std::slice::from_ref(m), &tail_arg)
    };
    let mut bad = vec![];
    for part in tails.chunks(4) {
        let results: Vec<_> = std::thread::scope(|s| {
            let jobs: Vec<_> = part.iter().map(|m| s.spawn(|| one(m))).collect();
            jobs.into_iter().map(|j| j.join().unwrap()).collect()
        });
        for (m, r) in part.iter().zip(results) {
            match r {
                Ok(l) => lines.extend(l),
                Err(e) if setup_fault(&e) => return Err(format!("not-ready: {e}")),
                Err(e) => {
                    println!("does not compile, left out: {m}: {e}");
                    bad.push(m.clone());
                }
            }
        }
    }
    failed.extend(bad);
    Ok((lines, failed))
}

/// `lemma-finder own`: brings the index up to date with the files. Cheap when little changed.
pub fn update() -> Res<()> {
    let io = |e: std::io::Error| e.to_string();
    let t = std::time::Instant::now();
    fs::create_dir_all(dir()).map_err(io)?;
    let lock = fs::File::create(dir().join("lock")).map_err(io)?;
    lock.lock().map_err(io)?;
    let texts = sources()?;
    let all: HashMap<String, Vec<String>> = texts.iter().map(|(m, t)| (m.clone(), imports(t))).collect();
    let mut base = vec![FORMAT.to_string(), include_str!("../ExtractOwn.lean").to_string()];
    for p in PINNED {
        base.push(fs::read_to_string(lean().join(p)).map_err(|e| format!("{p}: {e}"))?);
    }
    let base = fnv(&base.iter().map(String::as_str).collect::<Vec<_>>());
    let paths: Vec<String> = texts.keys().map(|m| path_of(m)).chain(PINNED.map(String::from)).collect();
    let shas = sha256(&paths)?;
    let old = read_files();
    let mut files: HashMap<String, File> = HashMap::new();
    for (m, text) in &texts {
        let Some(mut uses) = closure(m, &all).map(|c| c.into_iter().collect::<Vec<_>>()) else {
            println!("imports a file that is missing, left out: {m}");
            continue;
        };
        uses.sort();
        let parts: Vec<&str> = [base.as_str()].into_iter().chain(uses.iter().flat_map(|u| [u.as_str(), texts[u].as_str()])).collect();
        files.insert(m.clone(), File {
            key: fnv(&parts),
            sha: shas.get(&path_of(m)).cloned().unwrap_or_default(),
            quick: fnv(&[text]),
            imports: all[m].clone(),
            born: old.get(m).map_or(0, |f| f.born),
        });
    }
    let changed: Vec<String> = files.iter().filter(|(m, f)| old.get(*m).is_none_or(|o| o.key != f.key)).map(|(m, _)| m.clone()).collect();
    let gone = old.keys().filter(|m| !files.contains_key(*m) && !PINNED.contains(&m.as_str())).count();
    let old_index = Index::read(&dir()).ok();
    // The vector of a text that we have embedded before, whatever file it was in.
    let mut known: HashMap<String, Vector> = HashMap::new();
    let mut lines = vec![];
    if let Some(ix) = &old_index {
        for (i, l) in ix.lines().enumerate() {
            known.insert(document(&ix.record(i)), ix.vector(i));
            let m = ix.record(i).module.to_string();
            if files.contains_key(&m) && !changed.contains(&m) {
                lines.push(l.to_string());
            }
        }
    }
    let n_changed = changed.len();
    if n_changed > 0 {
        let (new, failed) = extract(&changed, &all)?;
        for m in &failed {
            files.remove(m);
        }
        lines.extend(new);
        for m in &changed {
            if let Some(f) = files.get_mut(m).filter(|f| f.born == 0) {
                f.born = born(m);
            }
        }
        // The text must still be the one that Lean read.
        let after = sources()?;
        if after.iter().any(|(m, t)| files.get(m).is_some_and(|f| f.quick != fnv(&[t]))) {
            return Err("not-ready: a file changed while it was read, run `lemma-finder own` again".into());
        }
    } else if gone == 0 && old_index.is_some() {
        println!("up to date: {} entries from {} files, {:.2} s", lines.len(), files.len(), t.elapsed().as_secs_f32());
        return Ok(());
    }
    lines.sort();
    let records = lines.join("\n");
    let docs: Vec<String> = lines.iter().map(|l| document(&crate::index::parse(l))).collect();
    let mut missing: Vec<String> = docs.iter().filter(|d| !known.contains_key(*d)).cloned().collect();
    missing.sort();
    missing.dedup();
    let mut cut = 0;
    for part in missing.chunks(profile().batch) {
        for (d, v) in part.iter().zip(crate::index::embed_all(part, &mut cut)?) {
            known.insert(d.clone(), v);
        }
    }
    let bytes: Vec<u8> = docs.iter().flat_map(|d| known[d].iter().map(|x| *x as u8)).collect();
    let mut table: Vec<String> = files
        .iter()
        .map(|(m, f)| [m.as_str(), &f.key, &f.sha, &f.quick, &f.imports.join(","), &f.born.to_string()].join("\t"))
        .chain(PINNED.map(|p| [p, "-", &shas[p], &fnv(&[&fs::read_to_string(lean().join(p)).unwrap_or_default()]), "", "0"].join("\t")))
        .collect();
    table.sort();
    // meta goes first and comes back last: nobody reads a half-replaced index.
    let _ = fs::remove_file(dir().join("meta"));
    for (name, data) in [("records.tsv", records.as_bytes()), ("vectors.i8", &bytes), ("files.tsv", table.join("\n").as_bytes())] {
        fs::write(dir().join(format!("{name}.part")), data).map_err(io)?;
        fs::rename(dir().join(format!("{name}.part")), dir().join(name)).map_err(io)?;
    }
    fs::write(dir().join("meta"), Index::own_identity(&records)).map_err(io)?;
    println!(
        "complete: {} entries from {} files; {n_changed} files read again, {gone} gone, {} texts embedded, {:.1} s",
        lines.len(), files.len(), missing.len(), t.elapsed().as_secs_f32()
    );
    Ok(())
}

/// What may be said about an entry today.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum State {
    /// In a proof that lean/check-report.json calls kernel-checked, and no file of that proof has changed since.
    KernelChecked,
    /// Lean accepted it without `sorry`; the checker has not confirmed it, or it belongs to no finished problem.
    Compiled,
    /// It, or something it uses, ends in `sorry`.
    Open,
    /// Lean proved that the statement is false.
    Refuted,
    /// It rests on an axiom beyond the standard three.
    ExtraAxioms,
    /// The file, or one that it imports, changed after it was read.
    Changed,
}

impl State {
    pub fn name(self) -> &'static str {
        match self {
            State::KernelChecked => "kernel-checked",
            State::Compiled => "compiled",
            State::Open => "open",
            State::Refuted => "refuted",
            State::ExtraAxioms => "extra-axioms",
            State::Changed => "changed",
        }
    }
    pub fn usable(self) -> bool {
        matches!(self, State::KernelChecked | State::Compiled)
    }
    fn warning(self) -> &'static str {
        match self {
            State::Open => "NOT PROVED: a statement with a gap (`sorry`), here or in something it uses",
            State::Refuted => "FALSE STATEMENT: what stands after the `¬` is false; Lean proved the negation",
            State::ExtraAxioms => "NOT ACCEPTED: rests on an axiom beyond the standard three",
            State::Changed => "UNKNOWN: the file changed since it was read; run `lemma-finder own`",
            _ => "",
        }
    }
}

/// The modules that check-report.json vouches for: all files behind a kernel-checked proof, when each of them, the
/// toolchain and the manifest still have the hash that the checker recorded. `Defs` are trusted, not checked.
fn vouched(report: &str, live: &HashMap<String, String>, imports: &HashMap<String, Vec<String>>) -> HashSet<String> {
    let mut out = HashSet::new();
    let Ok(r) = serde_json::from_str::<serde_json::Value>(report) else { return out };
    let same = |path: &str| live.get(path).is_some_and(|sha| r["inputs"][path].as_str() == Some(sha));
    if !PINNED.iter().all(|p| same(p)) {
        return out;
    }
    for p in r["results"].as_object().into_iter().flat_map(|m| m.values()) {
        let (Some("kernel-checked"), Some(m)) = (p["level"].as_str(), p["module"].as_str()) else { continue };
        let Some(c) = closure(&format!("LeanBoard.Proofs.{m}"), imports) else { continue };
        if c.iter().all(|m| same(&path_of(m))) {
            out.extend(c.into_iter().filter(|m| m.starts_with("LeanBoard.Proofs.")));
        }
    }
    out
}

fn state(verdict: &str, refutes: bool, live: bool, vouched: bool) -> State {
    match verdict {
        _ if !live => State::Changed,
        "ok" if refutes => State::Refuted,
        "ok" if vouched => State::KernelChecked,
        "ok" => State::Compiled,
        "sorry" => State::Open,
        _ => State::ExtraAxioms,
    }
}

pub struct Own {
    pub index: Index,
    pub states: Vec<State>,
    archived: Vec<bool>,
    born: Vec<u64>,
    /// Changes when any file changes that `open` reads.
    stamp: u64,
}

fn stamp() -> u64 {
    fn add(p: &Path, h: &mut u64) {
        let Ok(m) = fs::metadata(p) else { return };
        if m.is_dir() {
            let mut entries: Vec<_> = fs::read_dir(p).into_iter().flatten().flatten().map(|e| e.path()).collect();
            entries.sort();
            entries.iter().for_each(|e| add(e, h));
        } else {
            let t = m.modified().ok().and_then(|t| t.duration_since(UNIX_EPOCH).ok()).map_or(0, |d| d.as_nanos() as u64);
            for x in [t, m.len()] {
                *h = (*h ^ x).wrapping_mul(0x100000001b3).rotate_left(17);
            }
        }
    }
    let mut h = 1;
    for p in ["LeanBoard/Proofs", "LeanBoard/Defs", "Tail", "check-report.json", PINNED[0], PINNED[1]] {
        add(&lean().join(p), &mut h);
    }
    add(&dir().join("meta"), &mut h);
    h
}

impl Own {
    pub fn open() -> Res<Own> {
        let stamp = stamp();
        let index = Index::read(&dir()).map_err(|_| "not-ready: no index of our own lemmas, run `lemma-finder own`")?;
        let files = read_files();
        let mut live = HashMap::new();
        let mut ok = HashSet::new();
        for (m, f) in &files {
            let path = if PINNED.contains(&m.as_str()) { m.clone() } else { path_of(m) };
            if fs::read_to_string(lean().join(&path)).is_ok_and(|t| fnv(&[&t]) == f.quick) {
                live.insert(path, f.sha.clone());
                ok.insert(m.clone());
            }
        }
        let imports: HashMap<String, Vec<String>> = files.iter().map(|(m, f)| (m.clone(), f.imports.clone())).collect();
        let report = fs::read_to_string(lean().join("check-report.json")).unwrap_or_default();
        let vouched = vouched(&report, &live, &imports);
        let fresh: HashSet<&String> = files.keys().filter(|m| closure(m, &imports).is_some_and(|c| c.iter().all(|x| ok.contains(x)))).collect();
        let list = fs::read_to_string(lean().join("Tail/archived.txt")).unwrap_or_default();
        let list: HashSet<&str> = list.lines().map(str::trim).filter(|l| !l.is_empty() && !l.starts_with('#')).collect();
        let (mut states, mut archived, mut born) = (vec![], vec![], vec![]);
        for (i, l) in index.lines().enumerate() {
            let r = index.record(i);
            let f: Vec<&str> = l.split('\t').collect();
            let m = r.module.to_string();
            let get = |i: usize| f.get(i).copied().unwrap_or("");
            states.push(state(get(7), get(8) == "refutes", fresh.contains(&m), vouched.contains(&m)));
            archived.push(list.contains(r.name));
            born.push(files.get(&m).map_or(0, |f| f.born));
        }
        Ok(Own { index, states, archived, born, stamp })
    }

    pub fn stale(&self) -> bool {
        self.stamp != stamp()
    }

    pub fn archived(&self, i: usize) -> bool {
        self.archived[i]
    }

    pub fn age_days(&self, i: usize) -> u64 {
        now().saturating_sub(self.born[i]) / 86_400
    }

    /// A short number for an entry, for the telemetry: which entries are found, without their text.
    pub fn id(&self, i: usize) -> String {
        let r = self.index.record(i);
        fnv(&[r.module, r.name])[..8].to_string()
    }

    /// Adds to a hit what a reader has to know before using it.
    pub fn label(&self, i: usize, hit: &mut serde_json::Value) {
        let r = self.index.record(i);
        let s = self.states[i];
        let private = self.index.lines().nth(i).is_some_and(|l| l.split('\t').nth(6) == Some("private"));
        hit["origin"] = "project".into();
        hit["state"] = s.name().into();
        hit["usable"] = s.usable().into();
        hit["file"] = format!("lean/{}", path_of(r.module)).into();
        hit["private"] = private.into();
        // A private lemma, and everything in the tail, has to be copied: no import brings it.
        hit["importable"] = (!private && r.module.starts_with("LeanBoard.")).into();
        hit["age_days"] = self.age_days(i).into();
        if !s.usable() {
            hit["warning"] = s.warning().into();
        } else if r.kind != "theorem" && r.signature.trim_end().ends_with(": Prop") {
            hit["warning"] = "a definition: it names a statement and does not say that it holds".into();
        }
    }
}

/// `lemma-finder own list`: how many entries in each state, and those that are archived.
pub fn list() -> Res<()> {
    let own = Own::open()?;
    let mut count: HashMap<(&str, &str), usize> = HashMap::new();
    for i in 0..own.index.len() {
        let kind = if own.index.record(i).kind == "theorem" { "theorems" } else { "definitions" };
        *count.entry((own.states[i].name(), kind)).or_default() += 1;
    }
    let mut rows: Vec<_> = count.into_iter().collect();
    rows.sort();
    rows.iter().for_each(|((s, k), n)| println!("{n:>5}  {s} {k}"));
    println!("{:>5}  archived", own.archived.iter().filter(|a| **a).count());
    for i in (0..own.index.len()).filter(|i| own.archived[*i]) {
        println!("       {} {}", own.id(i), own.index.record(i).name);
    }
    Ok(())
}

/// `lemma-finder own ids`: which entry stands behind an id in the telemetry. `scripts/tail_report.lua` reads it.
pub fn ids() -> Res<()> {
    let own = Own::open()?;
    for i in 0..own.index.len() {
        let (r, archived) = (own.index.record(i), if own.archived(i) { "archived" } else { "-" });
        println!("{}\t{}\t{}\t{archived}\t{}\t{}", own.id(i), own.age_days(i), own.states[i].name(), r.module, r.name);
    }
    Ok(())
}

#[cfg(test)]

mod tests {
    use super::*;

    #[test]
    fn a_setup_fault_is_not_a_broken_file() {
        assert!(setup_fault("refused:lean:host-toolchain-unavailable remedy=retry"));
        assert!(!setup_fault("Tail/Unused/X.lean:3:47: error: unknown tactic"));
    }

    #[test]
    fn states() {
        assert_eq!(state("ok", false, true, true), State::KernelChecked);
        assert_eq!(state("ok", false, true, false), State::Compiled);
        assert_eq!(state("ok", true, true, false), State::Refuted);
        // `sorry` wins over a report that vouches for the file: a helper that the proof does not use can have a gap.
        assert_eq!(state("sorry", false, true, true), State::Open);
        assert_eq!(state("axioms", false, true, true), State::ExtraAxioms);
        assert_eq!(state("ok", false, false, true), State::Changed);
        for s in [State::Open, State::Refuted, State::ExtraAxioms, State::Changed] {
            assert!(!s.usable() && !s.warning().is_empty());
        }
    }

    #[test]
    fn report_vouches_only_for_unchanged_files() {
        let imports: HashMap<String, Vec<String>> = [
            ("LeanBoard.Proofs.A", vec!["LeanBoard.Proofs.A.B", "LeanBoard.Defs.D"]),
            ("LeanBoard.Proofs.A.B", vec![]),
            ("LeanBoard.Proofs.A.Unused", vec![]),
            ("LeanBoard.Defs.D", vec![]),
        ].into_iter().map(|(a, b)| (a.to_string(), b.into_iter().map(String::from).collect())).collect();
        let live = |b: &str, tool: &str| -> HashMap<String, String> {
            [("lean-toolchain", tool), ("lake-manifest.json", "m"), ("LeanBoard/Proofs/A.lean", "a"), ("LeanBoard/Proofs/A/B.lean", b),
             ("LeanBoard/Proofs/A/Unused.lean", "u"), ("LeanBoard/Defs/D.lean", "d")]
                .map(|(a, b)| (a.to_string(), b.to_string())).into()
        };
        let report = |level: &str| format!(r#"{{"inputs":{{"lean-toolchain":"t","lake-manifest.json":"m","LeanBoard/Proofs/A.lean":"a",
            "LeanBoard/Proofs/A/B.lean":"b","LeanBoard/Proofs/A/Unused.lean":"u","LeanBoard/Defs/D.lean":"d"}},
            "results":{{"x":{{"level":"{level}","module":"A"}}}}}}"#);
        let got = vouched(&report("kernel-checked"), &live("b", "t"), &imports);
        assert_eq!(got, ["LeanBoard.Proofs.A", "LeanBoard.Proofs.A.B"].map(String::from).into());
        assert!(vouched(&report("replayed"), &live("b", "t"), &imports).is_empty());
        assert!(vouched(&report("kernel-checked"), &live("edited", "t"), &imports).is_empty());
        assert!(vouched(&report("kernel-checked"), &live("b", "other"), &imports).is_empty());
        assert!(vouched("", &live("b", "t"), &imports).is_empty());
    }
}
