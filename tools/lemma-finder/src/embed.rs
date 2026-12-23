//! Embeddings over plain HTTP from the inference service on the local network.

use crate::Res;
use std::io::{Read, Write};
use std::net::TcpStream;
use std::time::Duration;

/// `host:port` of the inference service. The host gives a service its address as a URL with an IP address
/// (TILLANDSIAS_INFERENCE_URL), because a static program cannot resolve names there.
fn host() -> String {
    std::env::var("TILLANDSIAS_INFERENCE_URL").ok().and_then(|u| host_of(&u)).unwrap_or_else(|| "inference:13305".into())
}

fn host_of(url: &str) -> Option<String> {
    let h = url.strip_prefix("http://")?.split('/').next()?;
    if h.is_empty() { None } else if h.contains(':') { Some(h.into()) } else { Some(format!("{h}:13305")) }
}

/// An embedder and how its index is kept. LEMMA_MODEL picks one: `4b` (default) or `8b`.
pub struct Profile {
    pub model: &'static str,
    /// The model is trained so that the first dimensions of a vector are a usable shorter vector.
    pub dim: usize,
    pub batch: usize,
    /// The best hit must score at least this, or the answer is a refusal. Chosen on the
    /// development questions of eval.tsv only; README.md says how well it works.
    pub floor: f32,
    pub folder: &'static str,
}

const SMALL: Profile =
    Profile { model: "Qwen3-Embedding-4B-GGUF", dim: 512, batch: 128, floor: 0.755, folder: "lemma-index" };
/// Kept at full length, so that a shorter vector can be cut from it without embedding again.
const LARGE: Profile =
    Profile { model: "Qwen3-Embedding-8B-GGUF", dim: 4096, batch: 32, floor: 0.71, folder: "lemma-index-8b" };

pub fn profile() -> &'static Profile {
    match std::env::var("LEMMA_MODEL").as_deref() {
        Err(_) | Ok("4b") => &SMALL,
        Ok("8b") => &LARGE,
        Ok(other) => {
            println!("LEMMA_MODEL is 4b or 8b, not {other}");
            std::process::exit(1)
        }
    }
}

const INSTRUCTION: &str =
    "Instruct: Given a question about mathematics, retrieve the Lean theorem that states it\nQuery: ";

pub type Vector = Vec<i8>;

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
fn post(host: &str, path: &str, limit: Duration, body: &str) -> Res<String> {
    let io = |e: std::io::Error| format!("not-ready: embedding service {host}: {e}");
    let mut s = TcpStream::connect(host).map_err(io)?;
    s.set_read_timeout(Some(limit)).map_err(io)?;
    write!(
        s,
        "POST {path} HTTP/1.0\r\nHost: {host}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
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

/// Shorten to `dim` and scale so that the largest entry is 127. Lengths differ, so `cosine`
/// divides by them: that is the "normalise again" that shortened vectors need.
pub fn quantise(v: &[f32], dim: usize) -> Res<Vector> {
    let v = v.get(..dim).ok_or("embedding is too short")?;
    let max = v.iter().fold(0f32, |m, x| m.max(x.abs()));
    if !(max > 0.0 && max.is_finite()) {
        return Err("embedding is zero or not a number".into());
    }
    Ok(v.iter().map(|x| (x / max * 127.0).round() as i8).collect())
}

pub fn embed(texts: &[String]) -> Res<Vec<Vector>> {
    embed_at(&host(), "/api/v1/embeddings", profile().model, profile().dim, Duration::from_secs(300), texts)
}

pub fn embed_at(host: &str, path: &str, model: &str, dim: usize, limit: Duration, texts: &[String]) -> Res<Vec<Vector>> {
    let mut body = format!("{{\"model\":\"{model}\",\"input\":[");
    for (i, t) in texts.iter().enumerate() {
        if i > 0 {
            body.push(',');
        }
        escape(t, &mut body);
    }
    body.push_str("]}");
    let reply = post(host, path, limit, &body)?;
    let mut out: Vec<Option<Vector>> = vec![None; texts.len()];
    let bad = || "unexpected reply from the embedding service".to_string();
    // Each item is {"embedding":[...],"index":n,...}; the keys hold no nested objects.
    for item in reply.split('{').filter(|p| p.contains("\"embedding\":")) {
        let after = |key: &str| item.find(key).map(|i| item[i + key.len()..].trim_start());
        let list = after("\"embedding\":").and_then(|s| s.strip_prefix('[')).ok_or_else(bad)?;
        let list = &list[..list.find(']').ok_or_else(bad)?];
        let v: Vec<f32> = list
            .split(',')
            .take(dim)
            .map(|x| x.trim().parse().map_err(|_| bad()))
            .collect::<Res<_>>()?;
        let digits = after("\"index\":").ok_or_else(bad)?;
        let end = digits.find(|c: char| !c.is_ascii_digit()).unwrap_or(digits.len());
        let i: usize = digits[..end].parse().map_err(|_| bad())?;
        *out.get_mut(i).ok_or_else(bad)? = Some(quantise(&v, dim)?);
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

#[cfg(test)]
mod tests {
    #[test]
    fn host_from_url() {
        assert_eq!(super::host_of("http://10.0.42.10:13305/api/v1").as_deref(), Some("10.0.42.10:13305"));
        assert_eq!(super::host_of("http://10.0.42.10").as_deref(), Some("10.0.42.10:13305"));
        assert_eq!(super::host_of("https://x"), None);
        assert_eq!(super::host_of("http://"), None);
    }
}
