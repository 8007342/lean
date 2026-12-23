//! The second layer of the search: Lean Finder, another embedder with its own vectors of the same records. It runs
//! beside the first one, never instead of it: when its service or its vectors are missing, search goes on without it.
//! Why, and what it gains: plan/mathlib-access.md, trial 5.

use crate::index::{self, top_of};
use crate::{data_dir, embed, Res};
use serde_json::Value;
use std::collections::HashMap;
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::sync::RwLock;
use std::time::{Duration, Instant};

const MODEL: &str = "lean-finder a9e312299c4d68f020662a68d70c4e3979781f91";
/// The first numbers of 4096. They lose nothing against all of them.
pub const DIM: usize = 1024;
/// Same meaning as the first layer's floor. The highest score of our ten questions about absent topics is 0.750.
pub const FLOOR: f32 = 0.755;
/// The service `lean-finder` in .tillandsias/config.toml: llama-server on the processor.
const HOST: &str = "127.0.0.1:7702";
const PREFIX: &str = "You are an expert in Lean, now please find a lean statement corresponding to this description: ";

fn folder() -> PathBuf {
    data_dir().parent().map(|d| d.join("lemma-index-lean-finder")).unwrap_or_default()
}

pub struct Second {
    vectors: Vec<u8>,
    cache: RwLock<HashMap<String, Vec<i8>>>,
}

/// What one question got from this layer.
pub struct Answer {
    pub top: Vec<(f32, usize)>,
    pub embed_us: u64,
    pub vector_us: u64,
    pub cached: bool,
}

impl Second {
    pub fn open() -> Res<Second> {
        let meta = fs::read_to_string(folder().join("meta")).map_err(|_| "no vectors, run `lemma-finder import-second`")?;
        if meta != index::identity_of(MODEL, DIM)? {
            return Err("its vectors belong to other records".into());
        }
        let vectors = fs::read(folder().join("vectors.i8")).map_err(|e| e.to_string())?;
        if vectors.len() != index::record_names()?.len() * DIM {
            return Err("damaged vectors".into());
        }
        Ok(Second { vectors, cache: RwLock::new(HashMap::new()) })
    }

    pub fn ask(&self, question: &str, k: usize) -> Res<Answer> {
        let t = Instant::now();
        let known = self.cache.read().unwrap().get(question).cloned();
        let cached = known.is_some();
        let v = match known {
            Some(v) => v,
            None => {
                let v = embed::embed_at(HOST, "/v1/embeddings", "lean-finder", DIM, Duration::from_secs(20), &[format!("{PREFIX}{question}")])?.remove(0);
                let mut c = self.cache.write().unwrap();
                if c.len() > 10_000 {
                    c.clear();
                }
                c.insert(question.to_string(), v.clone());
                v
            }
        };
        let embed_us = t.elapsed().as_micros() as u64;
        let t = Instant::now();
        let top = top_of(&self.vectors, DIM, &v, k);
        Ok(Answer { top, embed_us, vector_us: t.elapsed().as_micros() as u64, cached })
    }
}

/// Takes turns between two ranked lists until there are `n` different records.
pub fn take_turns(a: &[(f32, usize)], b: &[(f32, usize)], n: usize) -> Vec<(f32, usize)> {
    let mut seen = std::collections::HashSet::new();
    let mut out = vec![];
    for i in 0..a.len().max(b.len()) {
        for h in [a.get(i), b.get(i)].into_iter().flatten() {
            if out.len() < n && seen.insert(h.1) {
                out.push(*h);
            }
        }
    }
    out
}

fn half(b: [u8; 2]) -> f32 {
    let h = u16::from_le_bytes(b) as u32;
    let (sign, exp, frac) = ((h >> 15) << 31, (h >> 10) & 31, h & 1023);
    match exp {
        0 => f32::from_bits(sign | 0x3f80_0000) * frac as f32 / 16_777_216.0,
        31 => f32::NAN,
        _ => f32::from_bits(sign | (exp + 112) << 23 | frac << 13),
    }
}

/// `lemma-finder import-second DIR`: takes `vectors-1024.f16` (half floats) from DIR, whose rows follow `corpus.jsonl` there.
/// The corpus must name exactly our records, in our order.
pub fn import(dir: &Path) -> Res<()> {
    let io = |e: std::io::Error| e.to_string();
    let names = index::record_names()?;
    let mut n = 0;
    for line in BufReader::new(fs::File::open(dir.join("corpus.jsonl")).map_err(io)?).lines() {
        let v: Value = serde_json::from_str(&line.map_err(io)?).map_err(|e| e.to_string())?;
        if names.get(n).map(String::as_str) != v["name"].as_str() {
            return Err(format!("line {} of the corpus is not our record {}", n + 1, names.get(n).map_or("(none)", |s| s)));
        }
        n += 1;
    }
    let source = dir.join("vectors-1024.f16");
    if n != names.len() || fs::metadata(&source).map_err(io)?.len() != (n * DIM * 2) as u64 {
        return Err(format!("{n} rows in the corpus, {} records: sizes differ", names.len()));
    }
    fs::create_dir_all(folder()).map_err(io)?;
    let part = folder().join("vectors.part");
    let mut input = BufReader::with_capacity(1 << 20, fs::File::open(source).map_err(io)?);
    let mut out = std::io::BufWriter::with_capacity(1 << 20, fs::File::create(&part).map_err(io)?);
    let mut row = vec![0u8; DIM * 2];
    for _ in 0..n {
        input.read_exact(&mut row).map_err(io)?;
        let v: Vec<f32> = row.chunks(2).map(|b| half([b[0], b[1]])).collect();
        let bytes: Vec<u8> = embed::quantise(&v, DIM)?.iter().map(|x| *x as u8).collect();
        out.write_all(&bytes).map_err(io)?;
    }
    out.flush().map_err(io)?;
    // Without meta nobody reads a half-replaced index.
    let _ = fs::rename(folder().join("meta"), folder().join("meta.old"));
    fs::rename(&part, folder().join("vectors.i8")).map_err(io)?;
    fs::write(folder().join("meta"), index::identity_of(MODEL, DIM)?).map_err(io)?;
    println!("complete: {n} records");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn half_floats() {
        assert_eq!(half(0x3c00u16.to_le_bytes()), 1.0);
        assert_eq!(half(0xc000u16.to_le_bytes()), -2.0);
        assert_eq!(half(0x3555u16.to_le_bytes()), 0.333_251_95);
        assert_eq!(half(0x0001u16.to_le_bytes()), 2f32.powi(-24));
        assert_eq!(half(0x8001u16.to_le_bytes()), -(2f32.powi(-24)));
        assert_eq!(half([0, 0]), 0.0);
    }
    #[test]
    fn turns() {
        let (a, b) = ([(0.9, 1), (0.8, 2), (0.7, 3)], [(0.6, 2), (0.5, 9)]);
        let names: Vec<usize> = take_turns(&a, &b, 4).iter().map(|h| h.1).collect();
        assert_eq!(names, [1, 2, 9, 3]);
        assert_eq!(take_turns(&a, &[], 2).len(), 2);
    }
}
