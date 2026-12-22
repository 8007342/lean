//! Full-text search (BM25) over names, signatures, docstrings and modules, with tantivy.
//! Built from records.tsv by `lemma-finder text`; the folder `text/` beside it holds the index and the
//! Mathlib revision it was built from.

use crate::index::Index;
use crate::{data_dir, Res};
use tantivy::collector::TopDocs;
use tantivy::query::QueryParser;
use tantivy::schema::{Field, Schema, Value, FAST, INDEXED, STORED, TEXT};
use tantivy::{doc, IndexReader, TantivyDocument};

fn dir() -> std::path::PathBuf {
    data_dir().join("text")
}

fn schema() -> (Schema, [Field; 5]) {
    let mut s = Schema::builder();
    let id = s.add_u64_field("id", INDEXED | STORED | FAST);
    let name = s.add_text_field("name", TEXT);
    let signature = s.add_text_field("signature", TEXT);
    let doc = s.add_text_field("doc", TEXT);
    let module = s.add_text_field("module", TEXT);
    (s.build(), [id, name, signature, doc, module])
}

/// `Finset.card_le_card` → `Finset card le card`, and `IsPrime` → `Is Prime`, so the default tokenizer finds the words.
fn words(name: &str) -> String {
    let mut out = String::with_capacity(name.len() + 8);
    let mut prev_lower = false;
    for c in name.chars() {
        if c == '.' || c == '_' {
            out.push(' ');
            prev_lower = false;
            continue;
        }
        if c.is_uppercase() && prev_lower {
            out.push(' ');
        }
        prev_lower = c.is_lowercase() || c.is_ascii_digit();
        out.push(c);
    }
    out
}

pub fn build(index: &Index, revision: &str) -> Res<()> {
    let e = |e: tantivy::TantivyError| e.to_string();
    let new = data_dir().join("text.new");
    let _ = std::fs::remove_dir_all(&new);
    std::fs::create_dir_all(&new).map_err(|e| e.to_string())?;
    let (schema, [id, name, signature, docs, module]) = schema();
    let t = tantivy::Index::create_in_dir(&new, schema).map_err(e)?;
    let mut w = t.writer_with_num_threads(2, 200_000_000).map_err(e)?;
    for i in 0..index.len() {
        let r = index.record(i);
        w.add_document(doc!(id => i as u64, name => words(r.name), signature => r.signature,
                            docs => r.doc, module => words(r.module)))
            .map_err(e)?;
    }
    w.commit().map_err(e)?;
    w.wait_merging_threads().map_err(e)?;
    std::fs::write(new.join("revision"), revision).map_err(|e| e.to_string())?;
    let _ = std::fs::remove_dir_all(dir());
    std::fs::rename(&new, dir()).map_err(|e| e.to_string())
}

pub struct Text {
    reader: IndexReader,
    parser: QueryParser,
    id: Field,
}

impl Text {
    pub fn open(revision: &str) -> Res<Text> {
        let built = std::fs::read_to_string(dir().join("revision"))
            .map_err(|_| "not-ready: no full-text index, run `lemma-finder text`".to_string())?;
        if built.trim() != revision {
            return Err("not-ready: stale full-text index, run `lemma-finder text`".into());
        }
        let t = tantivy::Index::open_in_dir(dir()).map_err(|e| e.to_string())?;
        let (_, [id, name, signature, doc, module]) = schema();
        let mut parser = QueryParser::for_index(&t, vec![name, signature, doc, module]);
        parser.set_field_boost(name, 3.0);
        parser.set_field_boost(doc, 1.5);
        parser.set_field_boost(module, 0.5);
        let reader = t.reader().map_err(|e| e.to_string())?;
        Ok(Text { reader, parser, id })
    }

    /// The k best (BM25 score, record number), best first. Query syntax errors are forgiven.
    pub fn search(&self, query: &str, k: usize) -> Vec<(f32, usize)> {
        let (q, _) = self.parser.parse_query_lenient(&words(query));
        let searcher = self.reader.searcher();
        let Ok(top) = searcher.search(&q, &TopDocs::with_limit(k).order_by_score()) else { return vec![] };
        top.into_iter()
            .filter_map(|(score, a)| {
                let d: TantivyDocument = searcher.doc(a).ok()?;
                Some((score, d.get_first(self.id)?.as_u64()? as usize))
            })
            .collect()
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn words_split_names() {
        assert_eq!(super::words("Finset.card_le_card"), "Finset card le card");
        assert_eq!(super::words("Nat.IsPrime.two_le"), "Nat Is Prime two le");
    }
}
