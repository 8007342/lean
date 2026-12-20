//! Embeddings over plain HTTP from the inference service on the local network.

use crate::Res;
use std::io::{Read, Write};
use std::net::TcpStream;
use std::time::Duration;

const HOST: &str = "inference:13305";
pub const MODEL: &str = "Qwen3-Embedding-4B-GGUF";
/// The model is trained so that the first dimensions of a vector are a usable shorter vector.
pub const DIM: usize = 512;
const INSTRUCTION: &str =
    "Instruct: Given a question about mathematics, retrieve the Lean theorem that states it\nQuery: ";

pub type Vector = [i8; DIM];

fn escape(s: &str, out: &mut String) {
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
}

/// HTTP/1.0: the reply is never chunked and ends when the connection closes.
fn post(body: &str) -> Res<String> {
    let io = |e: std::io::Error| format!("not-ready: embedding service {HOST}: {e}");
    let mut s = TcpStream::connect(HOST).map_err(io)?;
    s.set_read_timeout(Some(Duration::from_secs(300))).map_err(io)?;
    write!(
        s,
        "POST /api/v1/embeddings HTTP/1.0\r\nHost: {HOST}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
        body.len()
    )
    .map_err(io)?;
    let mut reply = String::new();
    s.read_to_string(&mut reply).map_err(io)?;
    let (head, body) = reply.split_once("\r\n\r\n").ok_or("not-ready: empty reply from the embedding service")?;
    let status = head.split(' ').nth(1).unwrap_or("?");
    if status != "200" {
        let start: String = body.chars().take(200).collect();
        return Err(format!("not-ready: embedding service said {status}: {start}"));
    }
    Ok(body.to_string())
}

/// Shorten to DIM and scale so that the largest entry is 127. Lengths differ, so `cosine`
/// divides by them: that is the "normalise again" that shortened vectors need.
fn quantise(v: &[f32]) -> Res<Vector> {
    let v = v.get(..DIM).ok_or("embedding is too short")?;
    let max = v.iter().fold(0f32, |m, x| m.max(x.abs()));
    if !(max > 0.0 && max.is_finite()) {
        return Err("embedding is zero or not a number".into());
    }
    let mut out = [0i8; DIM];
    for (o, x) in out.iter_mut().zip(v) {
        *o = (x / max * 127.0).round() as i8;
    }
    Ok(out)
}

pub fn embed(texts: &[String]) -> Res<Vec<Vector>> {
    let mut body = format!("{{\"model\":\"{MODEL}\",\"input\":[");
    for (i, t) in texts.iter().enumerate() {
        if i > 0 {
            body.push(',');
        }
        escape(t, &mut body);
    }
    body.push_str("]}");
    let reply = post(&body)?;
    let mut out: Vec<Option<Vector>> = vec![None; texts.len()];
    let bad = || "unexpected reply from the embedding service".to_string();
    // Each item is {"embedding":[...],"index":n,...}; the keys hold no nested objects.
    for item in reply.split('{').filter(|p| p.contains("\"embedding\":")) {
        let after = |key: &str| item.find(key).map(|i| item[i + key.len()..].trim_start());
        let list = after("\"embedding\":").and_then(|s| s.strip_prefix('[')).ok_or_else(bad)?;
        let list = &list[..list.find(']').ok_or_else(bad)?];
        let v: Vec<f32> = list
            .split(',')
            .take(DIM)
            .map(|x| x.trim().parse().map_err(|_| bad()))
            .collect::<Res<_>>()?;
        let digits = after("\"index\":").ok_or_else(bad)?;
        let end = digits.find(|c: char| !c.is_ascii_digit()).unwrap_or(digits.len());
        let i: usize = digits[..end].parse().map_err(|_| bad())?;
        *out.get_mut(i).ok_or_else(bad)? = Some(quantise(&v)?);
    }
    out.into_iter().map(|v| v.ok_or_else(bad)).collect()
}

pub fn queries(questions: &[&str]) -> Res<Vec<Vector>> {
    embed(&questions.iter().map(|q| format!("{INSTRUCTION}{q}")).collect::<Vec<_>>())
}

pub fn cosine(a: &[i8], b: &[i8]) -> f32 {
    let (mut ab, mut aa, mut bb) = (0i32, 0i32, 0i32);
    for (x, y) in a.iter().zip(b) {
        let (x, y) = (*x as i32, *y as i32);
        ab += x * y;
        aa += x * x;
        bb += y * y;
    }
    ab as f32 / ((aa as f32).sqrt() * (bb as f32).sqrt())
}
