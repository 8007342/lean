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
| `check` | `code` (a whole Lean file, usually starting `import Mathlib`), `timeout_s` (5 to 600, default 120) | `{v, ok, errors, sorry, timed_out, diagnostics: [{severity, message, …}]}` |

A **hit** is `{name, kind, signature, module, line, score, source}`. `kind` is Lean's (`theorem`, `def`, `abbrev`…),
`signature` is without type binders such as `{α : Type u}`, `source` is `name`, `vector` (later also `bm25`).

## Refusals

Any reply may instead be `{v, refused, detail, retry_after_s?}`:

| `refused` | Meaning |
|---|---|
| `not-ready` | the index is missing or stale, the embedding service or Lean is not answering, or Lean is still warming. `retry_after_s` is advice only. |
| `no-confident-hit` | nothing above the floor; also gives `best_score`, `floor` and `mathlib_commit` |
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
  then vector hits above the floor until `k`. `text` is name parts only until the full-text index (tantivy) lands.
- **`check` is not the final verdict.** It says what one warm Lean reports. `proved` comes only from
  `scripts/check_proofs.lua` (trusted statement, the three axioms, a kernel replay).
- Lean stays warm per import line. A request with other imports costs about 4 s while Lean loads them.
- Nothing is sent anywhere except the question to the local embedding service. Telemetry (below) holds
  counts and times only, never a question, code or a proof.

## Telemetry

One OpenTelemetry span per request, as OTLP JSON (one `resourceSpans` object per line), appended to
`~/.cache/tillandsias-project/telemetry/spans-<days since 1970>.jsonl`. Attributes: `request.kind`,
`search.mode`, `search.k`, `search.query_chars`, `search.name_us`, `search.embed_us`, `search.vector_us`,
`search.hits`, `lean.wait_us`, `lean.us`, `lean.child`, `lean.recycled`, `check.code_lines`, `check.errors`,
`check.sorry`, `refused`. Spans named `lean.warm` record each Lean start.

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
