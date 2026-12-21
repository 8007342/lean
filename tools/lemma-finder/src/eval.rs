//! Scores the index on eval.tsv, next to grep on a guessed name.

use crate::{embed, index::Index, Res};

/// What `grep -i` finds for a pattern whose only special part is `.*`.
fn matches(name: &str, pattern: &str) -> bool {
    let name = name.to_lowercase();
    let mut rest = name.as_str();
    pattern.to_lowercase().split(".*").all(|p| match rest.find(p) {
        Some(i) => {
            rest = &rest[i + p.len()..];
            true
        }
        None => false,
    })
}

pub fn run(split: &str) -> Res<()> {
    if !["dev", "held", "all"].contains(&split) {
        return Err("eval takes dev, held or all".into());
    }
    let floor = embed::profile().floor;
    let index = Index::open()?;
    let names: Vec<&str> = index.names().collect();
    let (mut present, mut absent) = (0, 0);
    let mut rows = Vec::new();
    for l in include_str!("../eval.tsv").lines().filter(|l| !l.starts_with('#')) {
        let [question, accepted, guess] = l.split('\t').collect::<Vec<_>>()[..] else {
            return Err(format!("bad line in eval.tsv: {l}"));
        };
        let count = if accepted == "-" { &mut absent } else { &mut present };
        *count += 1;
        let held = *count % 3 == 0;
        if split == "all" || held == (split == "held") {
            rows.push((question, accepted, guess));
        }
    }
    let vectors = embed::queries(&rows.iter().map(|r| r.0).collect::<Vec<_>>())?;

    let (mut n, mut in_ten, mut first, mut refused_wrongly) = (0, 0, 0, 0);
    let (mut none, mut refused) = (0, 0);
    let (mut grep_ten, mut grep_any, mut grep_silent) = (0, 0, 0);
    println!("rank  best   grep(place/matches)  question");
    for ((question, accepted, guess), v) in rows.iter().zip(&vectors) {
        let hits = index.top(v, 100);
        let best = hits[0].0;
        let found: Vec<&str> = names.iter().copied().filter(|x| matches(x, guess)).collect();
        if *accepted == "-" {
            none += 1;
            refused += (best < floor) as usize;
            grep_silent += found.is_empty() as usize;
            println!("   -  {best:.3}  -/{}  {question}  [{}]", found.len(), names[hits[0].1]);
            continue;
        }
        let good: Vec<&str> = accepted.split('|').collect();
        if !names.iter().any(|x| good.contains(x)) {
            println!("NOT IN INDEX: {accepted}");
        }
        let rank = hits.iter().position(|h| good.contains(&names[h.1])).map(|p| p + 1);
        let place = found.iter().position(|x| good.contains(x)).map(|p| p + 1);
        n += 1;
        first += (rank == Some(1)) as usize;
        refused_wrongly += (best < floor) as usize;
        in_ten += (best >= floor && rank.is_some_and(|r| r <= 10)) as usize;
        grep_ten += place.is_some_and(|p| p <= 10) as usize;
        grep_any += place.is_some() as usize;
        let show = |x: Option<usize>| x.map_or("-".into(), |r| r.to_string());
        println!("{:>4}  {best:.3}  {}/{}  {question}", show(rank), show(place), found.len());
    }
    println!("\n{split}: expected lemma in top 10: {in_ten}/{n} (first: {first}); wrongly refused: {refused_wrongly}/{n}");
    println!("absent topics refused: {refused}/{none} (floor {floor})");
    println!("grep: in first 10 matches {grep_ten}/{n}, anywhere {grep_any}/{n}; silent on absent topics {grep_silent}/{none}");
    Ok(())
}

/// Scores a file of `label<TAB>declaration<TAB>question` lines. Prints the rank of the declaration among the first
/// 50 hits, 0 if it is not there, then the 50 names: input for a reranker. Names missing from the index are skipped.
pub fn run_file(path: &str) -> Res<()> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
    let index = Index::open()?;
    let names: Vec<&str> = index.names().collect();
    let known: std::collections::HashSet<&str> = names.iter().copied().collect();
    let mut rows = Vec::new();
    for l in text.lines() {
        let [label, name, question] = l.split('\t').collect::<Vec<_>>()[..] else {
            return Err(format!("bad line in {path}: {l}"));
        };
        if known.contains(name) {
            rows.push((label, name, question));
        }
    }
    for part in rows.chunks(embed::profile().batch) {
        let vectors = embed::queries(&part.iter().map(|r| r.2).collect::<Vec<_>>())?;
        for ((label, name, _), v) in part.iter().zip(&vectors) {
            let hits: Vec<&str> = index.top(v, 50).iter().map(|h| names[h.1]).collect();
            let rank = hits.iter().position(|h| h == name).map_or(0, |p| p + 1);
            println!("{label}\t{name}\t{rank}\t{}", hits.join(" "));
        }
    }
    Ok(())
}
