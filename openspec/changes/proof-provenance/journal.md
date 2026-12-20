# Design: the proof journal

Status: proposal, 2026-12-20. Nothing here is built. It extends
`openspec/changes/lean-local-experts-runtime/design.md` (called "the runtime design" below):
D6 (the proof loop), section 15.3 (hand-offs) and section 15.5 (telemetry).

The operator's goal: keep not only the proof but the way it came to happen, so that a person can
walk backwards from a finished proof to every step, resume from any intermediate state, and
reproduce or fairly compare a run.

## 0. Summary of decisions

| # | Decision |
|---|---|
| J1 | A **snapshot** is a pushed git commit in which the problem's proof file compiles with only `sorry` warnings and still states the trusted theorem, plus one journal line that describes it. Nothing else is stored. |
| J2 | Goal states, the lemma tree and Lean environments are **recomputed** from a snapshot. The goal at each open `sorry` is also kept as text, as a cache, because it is small and lets a session resume without the Lean MCP server. |
| J3 | The **journal** is append-only JSON lines of spans under `lean/journal/<problem>/`, in the flat form the Erdős 1084 run already writes. One run is one trace. A script converts it 1:1 to OTLP/JSON when a collector exists. |
| J4 | Commits and spans point at each other: the span holds the git blob ids of the proof files, the commit holds `Lean-Trace` and `Lean-Span` trailers. |
| J5 | Two tiers of content. **Telemetry** (what a collector receives) keeps the runtime design's never-recorded list unchanged. The **public journal** may also hold text under `pub.*` keys: Lean goals and proof steps of public problems, and summaries written for publication. The exporter drops every `pub.*` key. |
| J6 | A model interaction is made visible as: a committed role prompt, the snapshot it was given, the snapshot it produced, its token counts, and a summary. Raw transcripts are never committed. |
| J7 | `lua scripts/journal.lua lint` must pass before any journal file is staged. It fails closed. |
| J8 | Three levels of reproduction with different claims: re-check, replay, re-run. Only re-check is exact. |
| J9 | A run's conditions are written to a manifest and pushed **before** the run starts. Every started run is reported. |

## 1. What a snapshot is

With source code a snapshot is the source files. For a proof in progress there are four
candidates:

| Candidate | Resumable from it alone | Size | Stable across Lean versions | Verdict |
|---|---|---|---|---|
| Git commit of a proof file that compiles with `sorry` | Yes: Lean rebuilds everything else in about 18 s | Small text | Yes, with the pinned `lean-toolchain` and `lake-manifest.json` in the same commit | **Store. This is the snapshot.** |
| Goal state after each tactic | No: a goal without the file cannot be continued | Large; one Mathlib goal can be several KB, and there is one per tactic | No | Recompute. Keep only the goals at open `sorry`s and at failed attempts |
| Tree of lemmas with their status | No: it has no proof text | Small | Yes | Recompute from the file: Lean says which declarations depend on `sorryAx` |
| Serialised Lean environment (`.olean`, pickled REPL state) | Yes, but only with the exact same toolchain build | Hundreds of MB to GB | No | Never store. Rebuildable |

So the stored snapshot is the first row, and the frontier (the list of open `sorry`s with their
goals) is a small cache of the second and third.

### 1.1 The parts of a snapshot

1. **The commit.** It contains the proof file under `lean/LeanBoard/Proofs/`, and already contains
   the pins: `lean/lean-toolchain`, `lean/lake-manifest.json`, `lean/statements.lock`.
2. **The snapshot span**, one journal line (section 2.4), written into the same commit. It holds
   the git blob id of each proof file, the measure (number of open `sorry`s), and the frontier.

A commit cannot contain its own hash, so the span names the files by **git blob id**
(`git hash-object`), which is known before committing. The commit message carries the span id.
Either side finds the other: `git log --find-object=<blob>` or `git log --grep 'Lean-Span: <id>'`.

### 1.2 When a snapshot is taken

At events, never on a timer:

| | Event |
|---|---|
| S1 | The run starts. This records the starting state, usually the statement with one `sorry`. |
| S2 | The planner's skeleton compiles for the first time. |
| S3 | The measure goes down: a lemma was closed. |
| S4 | Before a decision that deletes or rewrites proof text (a dropped approach, a new skeleton). This keeps the dead end recoverable. |
| S5 | A stop, a hand-off, or the end of a sub-agent's job. |

Each snapshot is pushed at once. The checkout is a RAM disk, so an unpushed snapshot does not count.

If S4 or S5 arrives while the file does not compile, the failing block is replaced by `sorry`, the
failed text goes into the attempt span (`pub.tried`), and then the snapshot is taken. A state that
does not compile is never a snapshot.

### 1.3 What makes a snapshot valid

All of these, checked by `journal.lua snapshot` before it writes the line:

| | Rule | How |
|---|---|---|
| V1 | The trusted files match `lean/statements.lock` | As in `scripts/check_proofs.lua` |
| V2 | The proof module builds with exit code 0 | `lake build LeanBoard.Proofs.<Module>` |
| V3 | `lean/CheckProof.lean` reports `ok` or `has-sorry`, and the axioms it lists are within `propext`, `Classical.choice`, `Quot.sound`, `sorryAx` | `has-sorry` already means the statement equals the trusted one. The axiom list is checked separately because `CheckProof` reports `has-sorry` before it reports extra axioms |
| V4 | The blob ids in the span equal `git hash-object` of the files | Computed by the script |
| V5 | The commit holding those blobs is reachable from a pushed ref | Checked after the push; a snapshot that fails V5 is "local" and is ignored by readers |

A snapshot that is `ok` under V3 is a candidate proof. Only `scripts/check_proofs.lua` (kernel
replay included) can call it proved.

### 1.4 Rules this puts on the proof file

- Every open `sorry` sits in its own named top-level lemma, or a named `have`. The name is the
  lemma's id for the whole run (`<decl>` or `<decl>.<have>`), so attempts link to it across snapshots.
- The measure is the number of frontier entries. How the script counts them is recorded as
  `lean.measure.method`. Top-level lemmas are preferred because Lean's own "declaration uses
  `sorry`" warning then does the counting. *Not checked: whether the installed Lean reports one
  warning per `sorry` or one per declaration.*
- Run branches are merged with a merge commit. A squash or rebase destroys the snapshots. This
  agrees with CLAUDE.md section 1 (merge, never rebase a pushed branch).

## 2. The journal

### 2.1 Files

```
lean/journal/<problem-id>/
  <run-id>.run.json        the run manifest: conditions, written and pushed before the run
  <run-id>[-<writer>].jsonl  span lines, append-only, one writer per file
  text/<sha256-prefix>.md  optional: a published text too long for an attribute (over 2 KB)
lean/roles/<role>.md       the role prompts, committed, named by hash in the manifest
```

- `<problem-id>` is an id from `lean/problems.json`. `<run-id>` is `<UTC date>-<4 hex>`, for
  example `2026-12-20-a3f1`.
- Readers load **every** `*.jsonl` in the directory and group lines by `trace_id`. File names carry
  no meaning, so the lines the Erdős 1084 run is writing now are already valid input.
- One writer per file: parallel workers on separate branches never edit the same file, so merges
  do not conflict.
- This replaces `lean/attempts/<problem>.jsonl` from D6 of the runtime design. An attempt record
  is a `lean.prove` span.

### 2.2 The span line

The stored form is the flat line the interim run uses. It maps 1:1 to an OTLP span.

| Field | Rule | OTLP/JSON |
|---|---|---|
| `trace_id` | 32 lower-case hex. One per run | `traceId` |
| `span_id` | 16 lower-case hex | `spanId` |
| `parent_span_id` | 16 hex, or absent on the root | `parentSpanId` |
| `name` | From section 2.3 | `name` |
| `start`, `end` | RFC 3339 UTC. Readers also accept a Unix integer (10, 13 or 19 digits) | `startTimeUnixNano`, `endTimeUnixNano` |
| `attributes` | Flat object. Values: string, integer, boolean, or a list of strings | `attributes[]` as typed key-values |
| `links` | Optional list of `{trace_id, span_id, rel}` | `links[]`, `rel` as a link attribute |
| `status` | Optional: `ok` or `error` | `status.code` |

- A line without `end` is a span in progress. A later line with the same `span_id` replaces it
  (last line wins). So a crash loses at most the end time, and files are only ever appended to.
- `journal.lua otlp` writes OTLP File Exporter output (one `ExportTraceServiceRequest` JSON object
  per line) with the manifest as resource attributes and `service.name = lean-board`. That file can
  be posted to a collector's `/v1/traces` unchanged. It is generated, never committed.
- The local model router's trace ids (`t-` and 12 hex) are not W3C ids. A `router.decision` line is
  imported as a model-call span through the router's own `OTEL_MAP`, with the router's id kept as
  `tillandsias.router.trace`.

### 2.3 Span names

Names from section 15.5 of the runtime design are kept. Three are added (marked *new*).

| Span | PROV | One per | Main attributes |
|---|---|---|---|
| `lean.run` *new* | Activity (root) | Run | `lean.problem.id`, `lean.run.id`, `lean.run.outcome`, `lean.run.resumed_from` |
| `lean.snapshot` *new* | Entity | Snapshot | `lean.snapshot.blobs`, `lean.snapshot.parent`, `lean.measure`, `lean.check.level`, `pub.frontier` |
| `lean.plan` | Activity | Skeleton written | `lean.lemmas`, `lean.outcome` |
| `lean.prove` | Activity | Attempt at one lemma | `lean.lemma.id`, `lean.rounds`, `lean.outcome`, `lean.blocker.class`, `pub.tried`, `pub.goal` |
| `lean.decision` *new* | Activity | Choice between approaches | `lean.decision.kind`, `lean.decision.subject`, `lean.decision.reason_class`, `pub.reason`, `pub.alternatives` |
| `lean.lookup` | Activity | Lemma or expert query | `lean.lookup.tool`, `lean.lookup.hits`, `lean.lookup.confirmed`, `lean.lookup.refused`, `pub.query`, `pub.hits` |
| `lean.check` | Activity | Run of the checker | `lean.check.level`, `lean.check.failed_step`, `lean.check.modules`, `lean.check.inputs_sha256` |
| `lean.review.request` | Activity | Critic's doubt | `lean.review.doubt` |
| `agent.handoff` | Activity | Message sent or received | `tillandsias.router.role` (from), `agent.handoff.to`, `agent.handoff.kind` |
| `invoke_agent <role>` | Activity by an Agent | Sub-agent job, or a session's own work | The `gen_ai.*` attributes below |
| `human.input` | Activity by a person | Operator message that changed the course | `human.input.class` only (hint, correction, approval, budget). The text only if the operator publishes it |

Model attributes reuse the names Tillandsias already emits (`OTEL_MAP` in the router):
`gen_ai.provider.name`, `gen_ai.request.model`, `gen_ai.agent.name`, `gen_ai.operation.name`,
`gen_ai.usage.input_tokens`, `gen_ai.usage.output_tokens`, `gen_ai.usage.reasoning_tokens`,
`gen_ai.usage.cache_read.input_tokens`, `tillandsias.model.version`,
`tillandsias.request.thinking`, `tillandsias.request.reasoning_budget_tokens`,
`tillandsias.router.role`, `tillandsias.task.id`, `error.type`. One more is needed:
`tillandsias.usage.source` = `reported`, `estimated` or `unknown`.

What is honestly available: a sub-agent's tokens and duration are reported once, when it ends. So
there is one span per sub-agent job, not one per model call. Single calls inside a cloud session
are not visible to this project and are not invented.

### 2.4 Examples

A snapshot:

```json
{"trace_id":"5b8efff798038103d269b633813fc60c","span_id":"eee19b7ec3c1b174",
 "parent_span_id":"a1b2c3d4e5f60718","name":"lean.snapshot",
 "start":"2026-12-20T14:03:11Z","end":"2026-12-20T14:03:31Z",
 "attributes":{"lean.problem.id":"erdos-1084-easy-upper-d2",
  "lean.snapshot.blobs":["LeanBoard.Proofs.Erdos1084=3f2a9c1e..."],
  "lean.snapshot.parent":"9c0d1e2f3a4b5c6d","lean.snapshot.event":"S3",
  "lean.measure":3,"lean.measure.method":"toplevel-sorry-warnings","lean.check.level":"has-sorry",
  "pub.frontier":["count_le: sha256:7be1... ⊢ (s.filter p).card ≤ 3 * n"]}}
```

Its commit message ends with:

```
Lean-Trace: 5b8efff798038103d269b633813fc60c
Lean-Span: eee19b7ec3c1b174
```

A dead end:

```json
{"trace_id":"5b8e...","span_id":"0f1e2d3c4b5a6978","parent_span_id":"<lean.run>","name":"lean.decision",
 "start":"...","end":"...",
 "attributes":{"lean.decision.kind":"drop","lean.decision.subject":"count_le",
  "lean.decision.reason_class":"missing-library","lean.snapshot.before":"eee19b7ec3c1b174",
  "pub.reason":"Induction on n needs a packing bound Mathlib lacks; switching to a double count.",
  "pub.alternatives":["double count over pairs","induction on n (dropped)"]},
 "links":[{"trace_id":"5b8e...","span_id":"<the failed lean.prove>","rel":"evidence"}]}
```

`lean.decision.kind` is one of `choose`, `drop`, `split`, `stop`, `statement-suspect`.
`lean.snapshot.before` names the S4 snapshot, so the dropped text can be checked out again.

### 2.5 How things link (PROV)

| PROV relation | Recorded as |
|---|---|
| Activity **used** an entity | `lean.snapshot.input` on the activity: the snapshot it started from |
| Entity **wasGeneratedBy** an activity | The snapshot span's `parent_span_id` |
| Entity **wasDerivedFrom** an entity | `lean.snapshot.parent` |
| Activity **wasAssociatedWith** an agent | `gen_ai.agent.name` + `gen_ai.request.model` + `tillandsias.model.version`; a person is role `reviewer` or `operator`, never a name |
| Activity **wasInformedBy** an activity | `parent_span_id`, and `links` with `rel` = `evidence`, `resumes` or `retries` |
| Across sessions | The `trace:` line of a hand-off (W3C `traceparent`); the receiver's first span has the hand-off span as parent |

**Walking backwards.** Proof declaration → `git log` of its file → the commits' `Lean-Span`
trailers → each snapshot span → its parent (the attempt or plan that made it) → that span's links
(lookups, decisions, the sub-agent job) → `lean.snapshot.parent` → and so on to S1 → `lean.run` →
the manifest. `journal.lua trace <problem>` prints this chain.

## 3. Levels of reproduction

| Level | What is done | Needs | What it can claim | What it cannot claim |
|---|---|---|---|---|
| **R1 Re-check** | `lua scripts/check_proofs.lua` at the final commit | The repository, the pinned toolchain, the Mathlib cache | The trusted statement is kernel-checked with the standard axioms. Exact, and anyone gets the same answer | Anything about how the proof was found |
| **R2 Replay** | `journal.lua verify`: every snapshot's blobs exist in a pushed commit, each builds, each passes V1 to V4, measures match, the parent chain reaches S1, times do not run backwards | R1, plus the journal; about 18 s per snapshot | These states existed in this order, each compiled, and the recorded steps lead from the statement to the proof | That the journal is complete, that the models would do it again, or that self-reported times and token counts are true. Push times on the remote are the only outside witness |
| **R3 Re-run** | Start N new runs from the same snapshot under the same manifest; compare outcomes | R2, plus the same models still being served, the same budget, N runs per arm | A rate with an interval: "k of N runs closed it, median cost c" | That any single run repeats. One success in one run is an anecdote and is labelled so |

R3 may start from any snapshot, not only S1. Starting from the planner's skeleton compares provers
alone. If a cloud model is retired, R3 is no longer possible for that manifest; R1 and R2 stay.

## 4. Privacy

The conflict: the runtime design forbids prompts, goal text and paths in telemetry; the operator
wants model interactions to be visible. Both hold, because they apply to different tiers.

### 4.1 Two tiers

| Tier | Where | Contains |
|---|---|---|
| **Telemetry** | The collector, later | Ids, counts, enums, hashes, model names, times. The never-recorded list of section 15.5 is unchanged. Lemmas are numbered on export. `journal.lua otlp` drops every `pub.*` key |
| **Public journal** | This repository | The telemetry tier, plus `pub.*` text as listed below |
| **Private** | The forge only | Everything else |

### 4.2 What `pub.*` may hold

Only for problems listed in `lean/problems.json` with a source URL and licence:

- Lean goals, lemma statements, tactic text that was tried, and Lean's error class with its first
  message line. All of this is mathematics about a public problem, and most of it can be derived
  from the public commits anyway.
- Mathlib and project declaration names, as queried and as returned.
- Lean module names (`LeanBoard.Proofs.X`). These are not file paths.
- Reasons and summaries **written for publication**: what was asked, what came back, what was
  used, why an approach was dropped. Written by the agent as a new text, never cut from a transcript.
- Public URLs that were fetched, with the time and a hash of the page.

### 4.3 How a model interaction becomes visible

| Part | Public form |
|---|---|
| Instructions | The role prompt in `lean/roles/<role>.md`, named by hash in the manifest |
| Input | The snapshot the job started from, and the lemma id and goal |
| Output | The next snapshot (the diff between the two commits), or the attempt span with `pub.tried` |
| Cost | Tokens, duration, model and version |
| Reasoning | A summary in `pub.summary`, at most 2 KB |

Anyone can rebuild what the model was given from the first three rows. What is missing is the
model's own wording and hidden reasoning; the journal says so instead of pretending otherwise.

### 4.4 What stays private, always

- Raw transcripts, raw prompts and raw model answers. The span may hold
  `tillandsias.transcript.sha256`, so a transcript kept privately can later be shown to be the one.
- Absolute paths, host names, user names, e-mail addresses, IP addresses, environment values,
  keys and tokens, session links.
- Text from Local Experts corpora that are not public: only citation ids and scores.
- Operator messages. Only their class is recorded, unless the operator publishes the text.
- Anything about other projects in the forge.

### 4.5 The check before commit

`lua scripts/journal.lua lint` runs over every file under `lean/journal/` and `lean/roles/` before
they are staged. It refuses the whole commit on the first failure and prints the file, line and
key, never the value.

1. Each line is valid JSON with the fields of section 2.2. Ids have the right length.
2. Each attribute key is on an allowlist kept in the script. An unknown key is refused, as the
   router refuses unknown fields.
3. Each value outside `pub.*` is a number, a boolean, or a token of at most 128 characters from
   `[A-Za-z0-9._:/+=-]`. So free text cannot appear outside `pub.*`.
4. Each `pub.*` value is at most 2 KB and matches none of: `/home/`, `/Users/`, `/tmp/`, `/usr/`,
   `/root/`; an e-mail address; an IPv4 address; `localhost` or a bare `host:port`; `claude.ai`;
   key shapes (`sk-`, `ghp_`, `Bearer `, `-----BEGIN`); and the values of `$USER`, `$HOSTNAME`
   and `git config user.name` and `user.email`, read when the check runs.
5. `lean.problem.id` exists in `lean/problems.json` and has a source and a licence.
6. Only `.jsonl`, `.json` and `.md` files exist under `lean/journal/`, each under 1 MB.

Limits, stated plainly: a pattern check cannot recognise a private fact written in ordinary words.
The defence there is the rule that `pub.*` text is written for publication, and a person reading
the diff. The repository is public and is never force-pushed, so a pushed mistake cannot be taken
back. The check should become a gate in CLAUDE.md section 2.

## 5. Fair comparison of runs

A claimed gain ("the roles prove more than one agent") is believable only if these were equal in
both arms and are written in each manifest:

| Held equal | Recorded as |
|---|---|
| The exact statement and the starting snapshot | Lock hash, S1 blob ids |
| Lean and Mathlib | `lean-toolchain`, Mathlib revision |
| Total budget | Tokens (input, output and reasoning, per model), Lean checks, wall clock, parallel workers |
| Models | Provider, model, version, thinking budget |
| Tools | Which were on: Lean MCP, Local Experts and corpus version, web access, `exact?` |
| Instructions | Hash of each role prompt |
| Stopping rule | The D6 values in force |
| Human help | Count of `human.input` spans by class. A run with a hint is not compared with one without |
| What the run could already see | `start_knowledge`: `cold` (earlier journals and attempts for this problem hidden) or `warm` (lists the earlier run ids) |

Rules:

- **Register first.** The manifest is committed and pushed before the run. Every registered run
  is reported, including failures and crashes. This prevents choosing the best of several.
- **Enough runs.** Use the 20-theorem set of section 7 of the runtime design, paired: both arms on
  the same problems. Report k of n per arm with an interval, and median cost. A single problem
  supports no claim about a method.
- **Compare cost at equal budget**, as section 15.5 of the runtime design already says.

### 5.1 Proofs the model may already know

A run that finds a proof the model read in training, or fetched from the web, says little about
the method. Recorded per problem and per run:

| Field | Meaning |
|---|---|
| `prior.formal` | A formal proof is public: `none-found`, or where and since when. "None found" means searched, with the date |
| `prior.informal` | A written proof is public: same form |
| `prior.in_library` | Mathlib at the pinned revision already contains it (the top goal closes with `exact?`) |
| `model.cutoff_vs_prior` | Whether each model's training cutoff is after those dates |
| `probe.recall` | Before the run, each model is asked with no tools to give the proof idea. Recorded as `recalls`, `partial` or `none`. Cheap and imperfect |
| `web` | On or off. When on, each fetched URL is a `lean.lookup` span |

Results are reported by group: "no known proof", "informal proof known", "formal proof known". A
gain counts when both arms had the same exposure. A proof of a problem with a public formal proof
is reported as a formalisation or a retrieval, not as a discovery.

### 5.2 The manifest

```json
{"run_id":"2026-12-20-a3f1","trace_id":"5b8efff7...","problem":"erdos-1084-easy-upper-d2",
 "arm":"roles","registered_at":"2026-12-20T13:50:00Z","resumed_from":null,
 "start":{"blobs":["LeanBoard.Proofs.Erdos1084=..."],"lock_sha256":"...","start_knowledge":"cold"},
 "lean":{"toolchain":"leanprover/lean4:v4.37.1","mathlib_rev":"..."},
 "budget":{"tokens":2000000,"lean_checks":200,"wall_minutes":30,"workers":4},
 "roles":{"planner":{"model":"...","version":"...","thinking":true,"prompt_sha256":"..."}},
 "tools":{"lean_mcp":true,"experts":"unavailable","web":false},
 "prior":{"formal":"none-found 2026-12-20","informal":"...","in_library":false,"probe":"none"}}
```

## 6. Resuming with only the repository

1. Clone. In `lean/`: `lake exe cache get`, then `lake build`. The pins come from the commit.
2. `lua scripts/check_proofs.lua` to confirm the lock and the current level of each problem.
3. `lua scripts/journal.lua resume <problem>`. It prints the newest valid snapshot (or the one
   named with `--snapshot <span id>`), its commit, and for each open lemma: the goal, the attempts
   so far with their blocker classes, the names tried and failed, and the dropped approaches with
   their reasons. It also prints the budget already spent.
4. To continue from the newest snapshot, stay on its branch. To continue from an older one, make a
   new branch at that commit: `git switch -c run/<problem>/<new run id> <commit>`. Never reset or
   rewrite an existing branch.
5. Write and push a new manifest with `resumed_from` set to that snapshot's span id. The new
   run has a new `trace_id`; its `lean.run` span links to the old snapshot with `rel: resumes`.
6. Take snapshot S1. This rebuilds the file and recomputes the goals. If a recomputed goal hash
   differs from the stored one, stop: the toolchain differs or the journal is wrong.
7. Read `lean/roles/`, then continue the D6 loop on the open lemmas.

Without the Lean MCP server, step 6 can check only that the file builds; the stored goal text is
then what the session works from.

## 7. What to build first

All in Lua, in one file `scripts/journal.lua`, using `jq` and `sha256sum` as
`scripts/check_proofs.lua` does. Each step is useful alone.

| # | Step | Why this order |
|---|---|---|
| 1 | `lint` (section 4.5), with the key allowlist | The Erdős 1084 run is writing lines now. Nothing under `lean/journal/` should be pushed before this exists |
| 2 | Bring the Erdős 1084 lines in: check them against section 2.2, rename keys that are off the allowlist, move free text under `pub.*`. Add a manifest after the fact, marked `"registered":"late"` | So the first real run is kept, and is honestly labelled as not pre-registered |
| 3 | `snapshot <problem>`: checks V1 to V4, appends the span, prints the two commit trailers | From here on every state is resumable |
| 4 | Emit `lean.check` from `scripts/check_proofs.lua` when `LEAN_TRACEPARENT` is set | Already the first step named in section 15.6 of the runtime design |
| 5 | `resume` and `trace` (read only) | Makes the journal useful to the next session and to a reader |
| 6 | `verify` (R2) | Lets a stranger test the journal against git |
| 7 | `lean/roles/planner.md`, `prover.md`, and the manifest written before a run | Needed before any comparison |
| 8 | `otlp` export | Only when a collector endpoint exists |
| 9 | `compare <run> <run>` over manifests and root spans | Only when there are two arms to compare |

## 8. Left out

- Goal states after every tactic, and any dump of Lean's info trees.
- Serialised environments, `.olean` files and Lake caches.
- A database, an index, or a view of the journal on the board. Files and `jq` are enough for now.
- Signatures and attestations (in-toto, Sigstore). Push order on the remote is the only witness.
- A PROV-O or JSON-LD export. The terms are used as a vocabulary, not as a format.
- Metrics. Those of section 15.5 can be computed from the spans.
- Automatic redaction of transcripts. Transcripts are not published at all.
- Spans for single cloud model calls, which this project cannot see.
- Git hooks. The check is a gate that the agent runs; hooks are managed by the forge.

## 9. Changes this needs elsewhere (not made here)

- Runtime design D6: the attempt record moves from `lean/attempts/` to `lean/journal/`.
- Runtime design section 15.5: add the three new spans, and the two-tier rule of section 4.1.
- CLAUDE.md section 2: add `lua scripts/journal.lua lint` as a gate.

## 10. Assumptions I could not check

- The interim Erdős 1084 files did not exist yet when this was written, so their exact time format
  and attribute keys are assumed from the description.
- The Lean MCP server did not connect in the session that wrote this (30 s timeout, as in
  FORGE_DIAGNOSTICS.md problem 1), so nothing here was tried against `lean_goal`.
- Whether Lean 4.37 warns once per `sorry` or once per declaration (section 1.4).
- Whether the forge's private cache directory outlives the forge. If it does not, transcripts are
  lost with it, and only their hashes remain.

## 11. Questions for the operator

1. **Public goal text.** May Lean goals, tried tactics and published summaries for problems in
   `lean/problems.json` go into the public repository, as section 4.2 proposes?
2. **Transcripts.** Should raw transcripts be kept anywhere outside the forge (private storage),
   or is losing them with the forge acceptable?
3. **Your own messages.** Record only their class, or may hints be published as text?
4. **A reader before the first push** of a new problem's journal: a person, or the check alone?
5. **Merge policy.** Run branches must never be squashed. Is squash-merge off for this
   repository, and should runs commit to `main` (level 0) or to `run/<problem>/<id>` branches?
6. **Erdős 1084.** Is a proof already public, formal or informal? And is this run a method
   experiment (then it needs a baseline arm and more problems) or simply an attempt to get the proof?
7. **Budget for R3.** How many repeated runs per arm are affordable? This fixes what can be claimed.
8. **Collector.** When it exists: is it private to this computer, and does it enforce the
   attribute allowlist itself?
