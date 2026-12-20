# Retrieval benchmark: does a stronger embedder find the Mathlib lemma a model meant?

`questions.tsv` holds every real case found by 2026-12-20, 23:00 UTC, where a local model used a Mathlib name that does
not exist and the lemma it meant is clear: 14 cases. That is few, and the scores are noisy. Each query is the invented
name and its intent; each pool has 300 declarations: the true one, the lemma finder's hits, and random fill. The pools
come from the lemma finder's neighbours, which favours it.

`lua scripts/embbench/run.lua [--model M] [--endpoint URL] [--rerank-endpoint URL --rerank-model M]`

| Variant | hit@1 | hit@5 | MRR |
|---|---|---|---|
| lemma finder (baseline) | 0.571 | 0.786 | 0.682 |
| Qwen3-Embedding-4B (GPU) | 0.500 | 0.857 | 0.681 |
