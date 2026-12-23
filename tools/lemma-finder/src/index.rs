//! The index on disk: records.tsv (first line: Mathlib revision), vectors.i8 (one byte per dimension a
//! record, same order) and meta, which is written last and says what the vectors belong to.

use crate::embed::{self, cosine, profile, Vector};
use crate::{data_dir, mathlib_revision, Res};
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::Path;
use std::time::{Duration, Instant};

/// Raise this when `document` changes: old vectors then no longer count.
const TEXT_FORMAT: u32 = 2;

pub struct Record<'a> {
    pub name: &'a str,
    pub kind: &'a str,
    pub module: &'a str,
    pub line: &'a str,
    pub signature: &'a str,
    pub doc: &'a str,
}

pub fn parse(line: &str) -> Record<'_> {
    let mut f = line.split('\t');
    let mut next = || f.next().unwrap_or("");
    let (name, _kind, module, line) = (next(), next(), next(), next());
    Record { name, kind: _kind, module, line, signature: next(), doc: next() }
}

/// Leaves out binders such as `{α β : Type u_1}`: long, and they say nothing.
pub fn without_types(signature: &str) -> String {
    let (mut out, mut rest) = (String::new(), signature);
    while let Some(i) = rest.find('{') {
        out.push_str(&rest[..i]);
        rest = &rest[i..];
        let end = rest.find('}').map_or(rest.len(), |e| e + 1);
        let is_type = rest[..end].trim_end_matches('}').split_once(" : ").is_some_and(|(_, t)| {
            t == "Type" || t.strip_prefix("Type ").is_some_and(|u| !u.contains(' '))
        });
        if is_type {
            rest = rest[end..].trim_start();
        } else {
            out.push('{');
            rest = &rest[1..];
        }
    }
    out + rest
}

/// What gets embedded: the signature, which starts with the name, and the docstring.
pub fn document(r: &Record) -> String {
    let signature = without_types(r.signature);
    if r.doc.is_empty() { signature } else { format!("{signature}\n{}", r.doc) }
}

#[test]
fn type_binders_are_left_out() {
    let s = "f {α : Type u_1} {β : α → Type u_2} {s : Finset α} (t : {x // p x}) : Type";
    assert_eq!(without_types(s), "f {β : α → Type u_2} {s : Finset α} (t : {x // p x}) : Type");
}

fn read_records() -> Res<(String, String)> {
    let text = fs::read_to_string(data_dir().join("records.tsv"))
        .map_err(|_| "not-ready: no records, run `lemma-finder extract`".to_string())?;
    let (revision, records) = text.split_once('\n').ok_or("records.tsv is empty")?;
    Ok((revision.to_string(), records.to_string()))
}

fn identity(revision: &str, records: &str) -> String {
    identity_for(profile().model, profile().dim, revision, records)
}

/// What the vectors of another model belong to, for the records as they are now.
pub fn identity_of(model: &str, dim: usize) -> Res<String> {
    let (revision, records) = read_records()?;
    Ok(identity_for(model, dim, &revision, &records))
}

pub fn record_names() -> Res<Vec<String>> {
    Ok(read_records()?.1.lines().map(|l| parse(l).name.to_string()).collect())
}

fn identity_for(model: &str, dim: usize, revision: &str, records: &str) -> String {
    let hash = records.bytes().fold(0xcbf29ce484222325u64, |h, b| (h ^ b as u64).wrapping_mul(0x100000001b3));
    format!("mathlib {revision}\nmodel {model}\ndimensions {dim}\ntext-format {TEXT_FORMAT}\nrecords {hash:016x}\n")
}

/// Embeds a batch. Too long a text fails the whole batch, so a failed batch is halved, and a
/// single failing text is cut short.
pub fn embed_all(texts: &[String], cut: &mut usize) -> Res<Vec<Vector>> {
    match embed::embed(texts) {
        Ok(v) => Ok(v),
        Err(e) if !e.contains("said 4") && !e.contains("said 5") => Err(e),
        Err(_) if texts.len() > 1 => {
            let (a, b) = texts.split_at(texts.len() / 2);
            let mut v = embed_all(a, cut)?;
            v.extend(embed_all(b, cut)?);
            Ok(v)
        }
        Err(e) => {
            let n = texts[0].chars().count();
            if n < 100 {
                return Err(e);
            }
            *cut += 1;
            embed_all(&[texts[0].chars().take(n / 2).collect()], cut)
        }
    }
}

/// Embeds what is still missing, for at most `minutes`. Run it again to go on.
pub fn build(minutes: u64) -> Res<()> {
    let io = |e: std::io::Error| e.to_string();
    let dir = data_dir();
    let dim = profile().dim;
    let (revision, records) = read_records()?;
    if revision != mathlib_revision()? {
        return Err("not-ready: stale-records, run `lemma-finder extract`".into());
    }
    let lock = fs::File::create(dir.join("lock")).map_err(io)?;
    lock.try_lock().map_err(|_| "another build is running")?;

    let identity = identity(&revision, &records);
    let lines: Vec<&str> = records.lines().collect();
    if fs::read_to_string(dir.join("meta")).is_ok_and(|m| m == identity) {
        println!("up to date: {} records", lines.len());
        return Ok(());
    }
    let (part, part_meta) = (dir.join("vectors.part"), dir.join("vectors.part.meta"));
    if !fs::read_to_string(&part_meta).is_ok_and(|m| m == identity) {
        fs::write(&part, "").map_err(io)?;
        fs::write(&part_meta, &identity).map_err(io)?;
    }
    let mut out = OpenOptions::new().append(true).create(true).open(&part).map_err(io)?;
    let mut done = out.metadata().map_err(io)?.len() as usize / dim;
    out.set_len((done * dim) as u64).map_err(io)?;

    let (start, first, mut cut) = (Instant::now(), done, 0);
    for batch in lines[done.min(lines.len())..].chunks(profile().batch) {
        if start.elapsed() > Duration::from_secs(minutes * 60) {
            println!("partial: {done} of {} records, run `build` again", lines.len());
            return Ok(());
        }
        let texts: Vec<String> = batch.iter().map(|l| document(&parse(l))).collect();
        // A busy service may refuse for a moment; the queue restarts the job if this fails.
        let vectors = embed_all(&texts, &mut cut)?;
        let bytes: Vec<u8> = vectors.iter().flatten().map(|x| *x as u8).collect();
        out.write_all(&bytes).map_err(io)?;
        done += batch.len();
    }
    out.sync_all().map_err(io)?;
    // Between the renames there is no meta, so nobody searches a half-replaced index.
    let _ = fs::rename(dir.join("meta"), dir.join("meta.old"));
    fs::rename(&part, dir.join("vectors.i8")).map_err(io)?;
    fs::rename(&part_meta, dir.join("meta")).map_err(io)?;
    println!(
        "complete: {done} records, {} of them now in {:.0} s, {cut} texts cut short",
        done - first,
        start.elapsed().as_secs_f32()
    );
    Ok(())
}

pub struct Index {
    records: String,
    vectors: Vec<u8>,
    /// Where each record's line starts, so a record is found at once.
    starts: Vec<usize>,
}

impl Index {
    pub fn open() -> Res<Index> {
        let dir = data_dir();
        let meta = fs::read_to_string(dir.join("meta"))
            .map_err(|_| "not-ready: no index, run `lemma-finder extract` and `build`")?;
        let current = mathlib_revision()?;
        if meta.lines().next() != Some(&format!("mathlib {current}")) {
            return Err("not-ready: stale-index, Mathlib changed: run `lemma-finder extract` and `build`".into());
        }
        let (revision, records) = read_records()?;
        if meta != identity(&revision, &records) {
            return Err("not-ready: stale-index, records or settings changed: run `lemma-finder build`".into());
        }
        let vectors = fs::read(dir.join("vectors.i8")).map_err(|e| e.to_string())?;
        if vectors.len() != records.lines().count() * profile().dim {
            return Err("not-ready: damaged index, rename `meta` and run `lemma-finder build`".into());
        }
        let mut starts = vec![0];
        starts.extend(records.match_indices('\n').map(|(i, _)| i + 1).filter(|&i| i < records.len()));
        Ok(Index { records, vectors, starts })
    }

    /// What the vectors of our own index belong to. No Mathlib revision: its entries carry that in their keys.
    pub fn own_identity(records: &str) -> String {
        identity("-", records)
    }

    /// Our own index (own.rs), from its folder.
    pub fn read(dir: &Path) -> Res<Index> {
        let e = |e: std::io::Error| e.to_string();
        let records = fs::read_to_string(dir.join("records.tsv")).map_err(e)?;
        let vectors = fs::read(dir.join("vectors.i8")).map_err(e)?;
        if fs::read_to_string(dir.join("meta")).map_err(e)? != Index::own_identity(&records)
            || vectors.len() != records.lines().count() * profile().dim
        {
            return Err("not-ready: damaged index".into());
        }
        let mut starts = vec![0];
        starts.extend(records.match_indices('\n').map(|(i, _)| i + 1));
        Ok(Index { records, vectors, starts })
    }

    pub fn lines(&self) -> impl Iterator<Item = &str> {
        self.records.lines()
    }

    pub fn vector(&self, i: usize) -> Vector {
        let dim = profile().dim;
        self.vectors[i * dim..(i + 1) * dim].iter().map(|x| *x as i8).collect()
    }

    pub fn len(&self) -> usize {
        self.starts.len()
    }

    pub fn names(&self) -> impl Iterator<Item = &str> {
        self.records.lines().map(|l| parse(l).name)
    }

    pub fn record(&self, i: usize) -> Record<'_> {
        let Some(&a) = self.starts.get(i) else { return parse("") };
        let b = self.starts.get(i + 1).map_or(self.records.len(), |&b| b - 1);
        parse(self.records[a..b].trim_end_matches('\n'))
    }

    /// The k best (score, record number), best first.
    pub fn top(&self, query: &[i8], k: usize) -> Vec<(f32, usize)> {
        top_of(&self.vectors, profile().dim, query, k)
    }
}

/// The k best (score, record number), best first.
pub fn top_of(vectors: &[u8], dim: usize, query: &[i8], k: usize) -> Vec<(f32, usize)> {
    // Safety: u8 and i8 have the same size and alignment, and every bit pattern is valid.
    let vectors = unsafe { std::slice::from_raw_parts(vectors.as_ptr() as *const i8, vectors.len()) };
    let threads = std::thread::available_parallelism().map_or(4, |n| n.get().min(8));
    let size = (vectors.len() / dim).div_ceil(threads).max(1);
    let mut best: Vec<(f32, usize)> = std::thread::scope(|s| {
        let jobs: Vec<_> = vectors
            .chunks(size * dim)
            .enumerate()
            .map(|(t, part)| {
                s.spawn(move || {
                    let mut scores: Vec<(f32, usize)> = part
                        .chunks(dim)
                        .enumerate()
                        .map(|(i, v)| (cosine(query, v), t * size + i))
                        .collect();
                    scores.sort_unstable_by(|a, b| b.0.total_cmp(&a.0));
                    scores.truncate(k);
                    scores
                })
            })
            .collect();
        jobs.into_iter().flat_map(|j| j.join().unwrap()).collect()
    });
    best.sort_unstable_by(|a, b| b.0.total_cmp(&a.0).then(a.1.cmp(&b.1)));
    best.truncate(k);
    best
}
