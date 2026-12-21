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
| Qwen3-Embedding-8B (CPU, Q8_0) | 0.786 | 1.000 | 0.871 |

The 8B found the meant lemma first in 11 of 14 cases and in the top 5 in all 14. On the CPU it took 105 minutes
for 244 batched requests: far too slow to embed a corpus at run time, but a query is one short request. Before it is
used: more questions, the Mathlib corpus embedded once ahead of time, and a GPU slot or a pooled host for it.
