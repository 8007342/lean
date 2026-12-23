# lemma-finder serve: protocol v1

`lemma-finder serve --port 7701 [--leans 1] [--recycle 300]` keeps the Mathlib index and Lean warm in one
long-lived process. In the project's service slot (`.tillandsias/config.toml`, `[[services]]` named
`lean-search`) it listens on **127.0.0.1:7701 of the forge's own network namespace**: only this forge reaches it.**The fixed port is safe only because the slot shares the forge's network namespace and one forge serves exactly
one project.** Whoever changes either of these must give each project its own socket or port first.

## Wire

TCP, one JSON object per line each way; a connection may carry many requests, answered in order. Every request
and reply has `"v": 1`. A request with another `v` gets `refused: "bad-version"`.

Optional on every request: `trace` (32 hex digits) and `parent` (16 hex digits), so the server's span joins the
caller's OpenTelemetry trace. Every reply carries `span: {trace, id}`, except `bad-version` and a line that is not JSON.

## Requests

| `kind` | Fields | Reply |
|---|---|---|
| `health` | none | `{v, mathlib_commit, index: {Ok: records} or {Err: reason}, leans: ["ready"\|"warming"\|"busy"\|"failed"…], uptime_s, served}` |
| `search` | `query` (text), `k` (1 to 100, default 10), `mode` (`hybrid` default, `name`, `vector`, `text`) | `{v, mathlib_commit, hits: [hit…]}` |
| `check` | `code` (a whole Lean file, usually starting `import Mathlib`), `timeout_s` (5 to 600, default 120), `label` (optional: `run/lemma`, letters, digits and `/-_.`, for the telemetry only) | `{v, ok, errors, sorry, timed_out, diagnostics: [{severity, message, …}]}` |

A **hit** is `{name, kind, signature, module, line, score, source}`. `kind` is Lean's (`theorem`, `def`, `abbrev`…),
`signature` is without type binders such as `{α : Type u}`, `source` is `name`, `vector` (later also `bm25`).

## Our own entries (an addition to v1)

A `search` reply, or a `no-confident-hit` refusal, also carries two lists when `lemma-finder own` has been run:

- **`own`**: theorems and definitions of this project that can be used (`kernel-checked`, `compiled`).
- **`own_leads`**: those that cannot: `open`, `refuted`, `extra-axioms`, `changed`. Each has `usable: false` and a
  `warning` to show the reader. **Never put one in a proof as a fact.**

`hits`, `refused` and `nearest` stay exactly what they are without the project's entries. A refusal is about Mathlib
only: read `own` too. An entry is a hit with these fields more: `origin` (`project`), `state`, `usable`, `file`,
`private`, `importable` (false for a private lemma and for `lean/Tail`: copy those), `age_days` (since the file's
first commit) and `warning`. Vector hits have the same floor; name hits have none, and with a name query they come
first. Request fields: `own: false` leaves both lists out, `own_k` (1 to 50, default 5) limits each. `mode: "text"`
has no own entries. `health` gives `own`: the number of entries, or null. The service sees a new index or an
edited file by itself.

## The second layer (an addition to v1)

A `hybrid` search in words also asks **Lean Finder**, another embedder, beside the first (service `lean-finder`, port 7702, on the processor). The two
lists are fused by rank. One layer above its floor (0.755 for both) is enough for an answer, and then `hits` may hold entries whose own score is below it.

- `source` names every layer that found the hit: `vector`, `lean-finder` or `vector+lean-finder`. `score` is the first layer's, or Lean Finder's when only that
  one found it, so scores do not fall evenly down the list. **The order counts, not the score.**
- **`second`** in the reply: `{best, floor}`, or `{skipped: reason}` when the service or its vectors are missing. Search then answers as before.
- `second: false` in the request leaves it out: 0.03 s instead of 0.8 s for a new question. Queries that look like a name never ask it.
- Telemetry: `second.embed_us`, `second.vector_us`, `second.wait_us` (how long the first layer waited), `second.cached`, `second.failed`.

## Lean as a judge (an addition to v1)

A `search` with **`goal`** also tries the 50 nearest theorems of both layers, taken in turns, (`goal_k`, 1 to 200) on that goal. `goal` is what follows `example`: binders,
a colon and the statement, such as `(a b : ℕ) (h : a ∣ b) (hb : 0 < b) : a ≤ b`. Write `Type*`, not `Type u`. The reply, a refusal too, has more fields:

- **`closes`**: with this lemma alone, and the hypotheses of the goal, Lean proves the goal.
- **`applies`**: the lemma fits, but something is left to prove. General lemmas such as `absurd` fit almost everything.
- **`goal_error`**: Lean does not understand the goal, so nothing was tried. **`goal_skipped`**: no warm Lean was idle, or time ran out
  (`timeout_s`, default 20). Both say nothing about the lemmas.

`hits` stays as it is. The floor does not apply here, since Lean judges. The trial uses only an idle Lean, so it never holds up a check. A lemma in
neither list may still be useful: it was tried with `exact`, `apply`, `rw` and `symm` only. `prelude` replaces `import Mathlib`. Without
`query`, the goal is the question, which finds less.

Measured on 60 MathlibQR theorems, with each theorem's own statement as the goal, so **a best case**: Lean understood 32 as they were printed. Among these the
right lemma was first in 21 by meaning alone and first of `closes` in 26; `closes` had it in 28 and usually held one lemma. Median 0.6 s, 9 of 10 under
2.1 s, on a busy computer.
Telemetry: `goal.us`, `goal.tried`, `goal.closes`, `goal.applies`, `goal.understood`, `goal.skipped`.

## Refusals

Any reply may instead be `{v, refused, detail, retry_after_s?}`:

| `refused` | Meaning |
|---|---|
| `not-ready` | the index is missing or stale, the embedding service or Lean is not answering, or Lean is still warming. Also when Lake finds no compiled Mathlib (`detail` has `stale-imports`): that is a fault of the setup, so it is never reported as an error in the code. A failed Lean is tried again on a later `check`, at most every 30 s. `retry_after_s` is advice only. |
| `no-confident-hit` | nothing above the floor; also gives `best_score`, `floor`, `mathlib_commit` and `nearest`: up to five hits below the floor, `source: "below-floor"`. They are leads for a reader who can judge them, not answers |
| `timeout` | Lean did not answer in `timeout_s`; the Lean child is restarted |
| `bad-request`, `bad-version` | the request is wrong |

## Rules a caller can rely on

- **The Mathlib commit is in every search reply** (`mathlib_commit`): the revision in `lean/lake-manifest.json`
  when the service started, and the index refuses to load unless it was built from it. A caller compares it with
  its own manifest.
- **The floor is the service's.** A `vector` hit is returned only at or above the floor of the embedding
  profile, today 0.755 for Qwen3-Embedding-4B at 512 dimensions. Callers do not re-threshold.
- **Name scores:** 1 for the exact name, 0.95 for a name that ends with the query (`card_le_card` matches
  `Finset.card_le_card`), else the share of the name's parts that the query names, where every part of the
  query must be in the name. A name hit is never a guess, so it has no floor.
- **`hybrid`:** name hits first when the query looks like a name (no space and a `.`, `_` or capital letter),
  then vector hits above the floor until `k`. **`text`** is BM25 over names (cut into words), signatures,
  docstrings and modules (tantivy, built by `lemma-finder text`); it has no floor, because it matches words,
  not meaning, and it cannot say that Mathlib lacks something.
- Experimental, for measurement only: `bm25_weight` (default 0) mixes BM25 into `hybrid` by reciprocal rank
  fusion, and `bm25_adds: false` lets it only reorder the vector hits. A BM25-only hit has `source: "bm25"`
  and a BM25 score, not a cosine.
- **`check` is not the final verdict.** It says what one warm Lean reports. `proved` comes only from
  `scripts/check_proofs.lua` (trusted statement, the three axioms, a kernel replay).
- **Put what changes last.** A Lean elaborates again only from the first changed line, and a check goes to the free Lean whose
  last text starts most like the new one. An 844-line text with a new last lemma took 0.09 s, against 4.5 s the first time.
- Lean stays warm per import line. A request with other imports costs about 4 s while Lean loads them.
- Nothing is sent anywhere except the question to the local embedding service. Telemetry (below) holds
  counts and times only, never a question, code or a proof.

## Telemetry

One OpenTelemetry span per request, as OTLP JSON (one `resourceSpans` object per line), appended to
`~/.cache/tillandsias-project/telemetry/spans-<days since 1970>.jsonl`. Attributes: `request.kind`,
`search.mode`, `search.k`, `search.query_chars`, `search.name_us`, `search.embed_us`, `search.vector_us`,
`search.hits`, `lean.wait_us`, `lean.us`, `lean.shared_pct` (how much of the text that Lean already had), `check.label`, `lean.child`, `lean.recycled`, `check.code_lines`, `check.errors`,
`check.sorry`, `refused`, and for own entries `own.hits`, `own.leads`, `own.state.<state>` (how many), `own.age_days` and `own.ids` (one per
entry shown; `lemma-finder own ids` says which entry an id is), `own.us`. Spans named `lean.warm` record each Lean start.

## Measured on the coordinator forge (2026-12-22, one warm Lean)

| | Cold (a fresh process each time) | Warm |
|---|---|---|
| Start, index of 350,136 records | | 0.7 s; Lean ready after about 20 s |
| `check` of a small proof | 3.1 s (trial 1 median) | 28 to 61 ms |
| `exact?` | about 10 s | 28 to 77 ms |
| `search` by name | | under 1 ms |
| `search` by meaning | | 80 ms with the embedding, 10 ms for a question asked before |

## Fixtures

`stub/fixtures.jsonl`: one `{request, reply}` pair per line, taken from the real service, for callers' tests that
must not depend on a live service. The line marked `"when": "constructed …"` was written by hand from the real message, since the embedding
service could not be stopped for it. A caller should also test a closed port (no service) and a `mathlib_commit` that
differs from its own manifest.

## Which search, measured (2026-12-22)

Right name in the top 10, through the service, with the floor applied. MathlibQR: the 891 questions from trial 2
whose declaration is in our index. "Own": `eval.tsv`, 40 questions with an answer and 10 without.

| Mode | MathlibQR top 10 | top 1 | Own top 10 | Own: absent refused | Median time |
|---|---|---|---|---|---|
| `vector` | 546 (61.3 %) | 288 | 36 of 40 | 10 of 10 | 43 ms (embedding included) |
| `hybrid`, BM25 weight 1 | 522 (58.6 %) | 200 | 32 of 40 | 10 of 10 | 21 ms |
| `hybrid`, BM25 weight 0.3 | 553 (62.1 %) | 251 | | | |
| `hybrid`, weight 0.3, reorder only | 545 (61.2 %) | 251 | | | |
| `text` (BM25 alone) | 196 (22.0 %) | 64 | 10 of 40 | 0 of 10 | 4 ms |
| **`hybrid` with Lean Finder** (the default) | **643 (72.2 %)** | **370** | 38 of 40 | 10 of 10 | 794 ms, 9 of 10 under 1.1 s |

So BM25 does not help plain-language questions, and mixing it in costs first places. It stays a separate mode, for
queries made of Lean words. Without the floor, the vector search finds 622 (69.8 %, trial 2): the floor refuses 69
questions that have an answer, the price of refusing all 10 absent ones.
