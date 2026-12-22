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

/// What our own entries add and what they cost. `file` holds more Mathlib questions, as for `run_file`.
///
/// Own questions (own.tsv): is the right entry shown, in its list or if both sources were one list? Mathlib questions:
/// what one shared list would lose, how often an own entry shows up beside the answer, and the time.
pub fn run_own(file: Option<&str>) -> Res<()> {
    let floor = embed::profile().floor;
    let (index, own) = (Index::open()?, crate::own::Own::open()?);
    let all = own.index.len();
    let rows: Vec<(&str, Vec<&str>)> = include_str!("../own.tsv")
        .lines()
        .filter(|l| !l.starts_with('#'))
        .filter_map(|l| l.split_once('\t'))
        .map(|(q, a)| (q, a.split('|').filter(|a| *a != "-").collect()))
        .collect();
    let vectors = embed::queries(&rows.iter().map(|r| r.0).collect::<Vec<_>>())?;
    let (mut n, mut first, mut five, mut one_list, mut absent, mut quiet) = (0, 0, 0, 0, 0, 0);
    println!("own  shared  score  Mathlib  state  question");
    for ((q, good), v) in rows.iter().zip(&vectors) {
        let (usable, leads) = crate::serve::own_vector_hits(&own, v, all, floor);
        let top = index.top(v, 10);
        if good.is_empty() {
            absent += 1;
            quiet += (usable.is_empty() && leads.is_empty()) as usize;
            let best = own.index.top(v, 1)[0];
            println!("  -       -  {:.3}    {:.3}  -  {q}  [{}]", best.0, top[0].0, own.index.record(best.1).name);
            continue;
        }
        n += 1;
        let is = |h: &(f32, usize)| good.contains(&own.index.record(h.1).name);
        let place = usable.iter().position(is).or(leads.iter().position(is)).map(|p| p + 1);
        let hit = usable.iter().chain(&leads).find(|h| is(h));
        let shared = hit.map(|h| 1 + top.iter().filter(|t| t.0 >= h.0).count() + usable.iter().chain(&leads).filter(|o| o.0 > h.0).count());
        first += (place == Some(1)) as usize;
        five += place.is_some_and(|p| p <= 5) as usize;
        one_list += shared.is_some_and(|p| p <= 10) as usize;
        let show = |x: Option<usize>| x.map_or("-".into(), |r| r.to_string());
        println!("{:>3}  {:>6}  {:.3}    {:.3}  {}  {q}", show(place), show(shared), hit.map_or(0.0, |h| h.0), top[0].0,
            hit.map_or("-", |h| own.states[h.1].name()));
    }
    println!("\nown questions: shown {five}/{n} (first in its list {first}), in the top 10 of one shared list {one_list}/{n}; absent topics without own hit {quiet}/{absent}");

    let mut sets: Vec<(&str, Vec<(String, Vec<String>)>)> = vec![];
    let split = |a: &str| a.split('|').filter(|a| *a != "-").map(str::to_string).collect::<Vec<_>>();
    sets.push(("eval.tsv", include_str!("../eval.tsv").lines().filter(|l| !l.starts_with('#')).filter_map(|l| {
        let f: Vec<&str> = l.split('\t').collect();
        Some((f.first()?.to_string(), split(f.get(1)?)))
    }).collect()));
    if let Some(p) = file {
        let text = std::fs::read_to_string(p).map_err(|e| format!("{p}: {e}"))?;
        let known: std::collections::HashSet<&str> = index.names().collect();
        sets.push(("file", text.lines().filter_map(|l| {
            let f: Vec<&str> = l.split('\t').collect();
            known.contains(f.get(1)?).then(|| (f[2].to_string(), split(f[1])))
        }).collect()));
    }
    for (label, rows) in sets {
        let (mut n, mut none, mut refused, mut refused_with) = (0, 0, 0, 0);
        let (mut one, mut ten, mut one_with, mut ten_with, mut showed, mut entries) = (0, 0, 0, 0, 0, 0);
        let (mut t_lib, mut t_own) = (vec![], vec![]);
        for part in rows.chunks(embed::profile().batch) {
            let vectors = embed::queries(&part.iter().map(|r| r.0.as_str()).collect::<Vec<_>>())?;
            for ((_, good), v) in part.iter().zip(&vectors) {
                let t = std::time::Instant::now();
                let top: Vec<(f32, usize)> = index.top(v, 10).into_iter().filter(|h| h.0 >= floor).collect();
                t_lib.push(t.elapsed().as_micros() as u64);
                let t = std::time::Instant::now();
                let (usable, leads) = crate::serve::own_vector_hits(&own, v, 10, floor);
                t_own.push(t.elapsed().as_micros() as u64);
                let shown = usable.len().min(5) + leads.len().min(5);
                showed += (shown > 0) as usize;
                entries += shown;
                if good.is_empty() {
                    none += 1;
                    refused += top.is_empty() as usize;
                    refused_with += (top.is_empty() && shown == 0) as usize;
                    continue;
                }
                n += 1;
                let Some(p) = top.iter().position(|h| good.iter().any(|g| g == index.record(h.1).name)) else { continue };
                let pushed = p + usable.iter().chain(&leads).filter(|o| o.0 > top[p].0).count();
                one += (p == 0) as usize;
                ten += 1;
                one_with += (pushed == 0) as usize;
                ten_with += (pushed < 10) as usize;
            }
        }
        t_lib.sort();
        t_own.sort();
        let mid = |t: &[u64]| t[t.len() / 2];
        println!("\n{label}: {n} questions Mathlib answers, {none} it does not");
        println!("  Mathlib alone, or own entries in lists of their own: first {one}, top 10 {ten}, refused {refused}/{none}");
        println!("  one shared list:                                     first {one_with}, top 10 {ten_with}, refused {refused_with}/{none}");
        println!("  questions with an own entry above the floor: {showed}/{}, {entries} entries in all", n + none);
        println!("  median scan: Mathlib {} us, own ({all} entries) {} us", mid(&t_lib), mid(&t_own));
    }
    Ok(())
}
