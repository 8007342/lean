# Design: Lean + Local Experts runtime

Status: draft for the operator, 2026-12-20. Phase 0 is built, except `lake
comparator`, which waits for `bwrap`; section 14 says where it differs. The rest is design only.

## How to read this

- **Measured** = observed in this forge on 2026-12-20 (by the operator's brief, or by me where
  I say "I read" or "I called").
- **Reported** = a research file in this repo says so; the file is cited. I did not re-open
  its external sources.
- **Assumption** = I could not check it. Every assumption is repeated in section 12.
- **Proposal** = a number or name I chose. It is a starting value, not a finding.

Research files cited:

- `[R-models]` = `research/lean/local-models-and-retrieval.md`
- `[R-mill]` = `research/lean/millennium-formalisation-status.md`
- `[R-render]` = `research/web/math-rendering.md`
- `[CS-lean]` = `/opt/cheatsheets/build/lean4.md` (forge cheatsheet, not in this repo)

## 1. Context

The repo holds a Flutter board (`lib/`), a Lean 4.37.1 + Mathlib project (`lean/`) and an
export script (`scripts/export_problems.dart`) that turns `lean/problems.json` into
`assets/problems.json`. Today one declaration exists (`LeanBoard.exists_prime_ge`); the five
roadmap problems are comments pointing upstream.

What works and what does not (measured, from the brief unless marked):

| Piece | State |
|---|---|
| `lean`, `lake` in the sibling image | Work. `lake build` 17 s first, 8 s warm. One Mathlib-importing file checks in 18 s |
| `.lake` | Symlink to the project cache, about 8 GB per Mathlib project, nothing shared between projects |
| lean-lsp-mcp | Works when started by hand (18 local tools). The session's `lean` MCP server timed out at 30 s, so the session has no `lean_*` tools. Cause confirmed from the server log: the first-use image build outlasts the 30 s limit |
| `spec_answer` | Retrieves correct project spans through Lemonade (`inference:13305`, Qwen3-Embedding-4B-GGUF). No synthesis |
| `experts_retrieve` | Always fails: sends the Lemonade model name to Ollama (`inference:11434`), which knows the model as `qwen3-embedding:4b` and answers 404 |
| `methodology_ask` | No corpus in this project |
| Mathlib lemma questions | Refused as out of corpus (score 0.40, floor 0.52). Mathlib is not indexed |
| `expert_capability` | I called it: `experts state: degraded(no-plan-crate)`, `spec_index=present`, `embed_endpoint=reachable`, `skew=unknown-currency` |
| GPU | RTX A5000, 24 GB, shared through a host queue. Ollama has 9 models resident, among them `qwen3-embedding:4b` and `qwen2.5:14b` (startup context) |
| `lake check` | Tested: refuses, because the Lean image has no `bwrap`. By its help text `lake comparator` needs it too |
| `leanchecker` | Tested: `lake env leanchecker <module>` exits 0 on a new lemma in 7 s |

Three holes in today's status rule. I found them by reading `scripts/export_problems.dart`;
I did not run it.

1. **User axioms pass.** The rule is "no `sorryAx`". `axiom cheat : 1 = 2` followed by
   `theorem bogus : 1 = 2 := cheat` reports `[cheat]` and would be exported as `proved`
   (measured axiom output, from the brief). `Lean.ofReduceBool` from `native_decide` passes the
   same way.
2. **Hand-written `proved` passes.** With `--no-lean`, or for an entry without `decl`, the script
   copies `status` from `lean/problems.json` unchanged. A hand-typed `"status": "proved"` reaches
   the board. The rule against it is only prose in `CLAUDE.md`.
3. **The statement is not pinned.** Nothing stops a proof attempt from weakening the theorem it
   is proving. The export checks a name, not a statement.

## 2. Goals and non-goals

**Goals**

- G1. The board says `proved` only for what a Lean kernel checked here, against a statement that
  a proof attempt cannot change, with only the three standard axioms.
- G2. The board keeps four things apart: checked here, formally proved elsewhere, claimed,
  accepted. A fifth, separate thing is whether a person has agreed that the Lean statement says
  what the source says. These are the three questions of `[R-mill]` section 1.
- G3. An agent in this forge can find Mathlib lemmas, see goals and try tactics without sending
  goals to a search or hammer service outside this computer.
- G4. Every answer from a local expert is either checked by Lean or by the file system, or it is
  a typed refusal.
- G5. Each phase is useful alone, so a blocked upstream request never stops the phases before it.

**Non-goals**

- Proving an open Millennium statement. `[R-mill]` section 3.2 concludes this project cannot be
  first on Navier-Stokes (C) or (D); the direction is "understand and formalise the road".
- Any outward action (Palomar, formal-conjectures, Mathlib). `CLAUDE.md` section 4 stands.
- Changing the maths renderer. `[R-render]` recommends keeping `flutter_math_fork` behind one
  wrapper; this change adds status data and badges only.

## 3. Shape of the runtime

Five parts. Only the first is required for an honest board.

```
                 trusted (hash-locked)                 untrusted
              +------------------------+        +-------------------+
 source text  | Defs/  Statements/     |        | Proofs/           |
 (URL+commit) | Tests/ (vacuity)       |        | (agent or prover) |
      |       +-----------+------------+        +---------+---------+
      | person approves   |                               |
      v                   v                               v
 statements.lock     [1] checker: axioms allow-list + same statement + kernel replay
                          |              (lake comparator on promotion, when it works)
                          v
                    check-report.json --> export (Dart) --> assets/problems.json --> board

 [2] Lean itself (lean-lsp-mcp)      goals, diagnostics, try tactics
 [3] lemma finder                    symbolic first, semantic later; every hit #check-ed
 [4] project and research expert     spec_answer / experts_retrieve over this repo
 [5] critic and prover models        hints and candidate proofs; never a verdict
```

The rule that makes the rest safe: **models propose, Lean disposes.** No model output changes a
board field. Only the checker's report and a person's approval do.

## 4. Decisions

### D1. Acceptance rule for "kernel-checked here"

A declaration is kernel-checked when all five hold. A script decides this; no model does.

1. **Axioms.** Its transitive axioms are a subset of `propext`, `Classical.choice`,
   `Quot.sound`. This is the rule of `[CS-lean]` and `[R-models]` section 4, and the allow-list
   OpenAI's Navier-Stokes repository uses (`[R-mill]` section 3.2, reported). `sorryAx`, user
   axioms and `Lean.ofReduceBool` all fail it.
2. **Same statement.** Its type equals the type of the same-named theorem in the trusted
   statement file (D2), and every constant that type mentions comes from a trusted module
   (Lean core, Std, Mathlib and its dependencies, `LeanBoard.Defs`).
3. **Kernel replay.** `leanchecker` re-checks the proof's compiled module, so a declaration added
   around the kernel does not count. (`[R-models]` section 4 reports `leanchecker` ships from
   v4.28.0. Measured: it runs in the Lean image through `lake env`.)
4. **Pinned inputs.** The report names the git commit, `lean-toolchain`, the Mathlib revision
   from `lake-manifest.json` and the SHA-256 of each trusted file it read.
5. **Fresh.** The export rejects a report whose commit, toolchain, Mathlib revision or statement
   hash differ from the working tree.

Two tiers, so the design holds whichever way the `lake comparator` test comes out:

| Tier | When it runs | What it is | Recorded as |
|---|---|---|---|
| A. In-tree check | Every export and every gate. Seconds to minutes | Points 1 to 5 above, by a small Lean program plus a runner | `method: "allowlist+statement"` |
| B. `lake comparator` | On promotion: the first time a problem becomes checked, and after every toolchain or Mathlib bump | Lean's own challenge-versus-solution checker in a sandbox (`[R-models]` section 4, reported) | `method: "comparator"` |

- **If comparator works in the Lean image:** tier A stays the fast gate, tier B is required
  before the board shows "Checked here". B needs a clean build with no `.lake`
  (`[R-models]`, reported), so it costs about one fresh Mathlib unpack: `lake new x math` took
  153 s (measured) and about 8 GB of project cache. That is why it runs on promotion, not on
  every export. `--paranoid` (extra kernels) is for milestones such as a ladder item, not routine.
- **If it does not work:** tier A alone decides, the board says which method was used, and
  bubblewrap in the Lean image becomes an upstream request (section 6). Tier A is the same idea
  as SafeVerify, which compares two `.olean` files and allows the three axioms
  (`[R-models]` section 4, reported; its toolchain is 4.27.0, so it is a model, not a dependency).

**What tier A does not give.** Elaborating an untrusted proof file runs its metaprograms
unsandboxed. Tier A defends against a careless or over-eager agent or prover model, which is
the realistic threat here. It does not defend against a file written to attack the checker.
Tier B's sandbox is the answer to that.

**Trusted base, stated once.** The Lean binary from the forge image, the kernel, and Mathlib's
prebuilt `.olean` files as downloaded by `lake exe cache get` (trusted by name, `[CS-lean]`).
Re-checking all of Mathlib is left to `--paranoid` runs.

**Why a Lean program.** Comparing kernel terms and collecting axioms transitively can only be
done reliably inside Lean. The runner around it is Lua (project tooling order). The export stays
Dart because it exists and the app's tests cover it; it stops parsing `#print axioms` messages
with a regular expression and reads the checker's JSON report instead.

### D2. Trusted statement files

One problem, three files, plus tests:

| Path under `lean/LeanBoard/` | Trusted? | Holds |
|---|---|---|
| `Defs/<Problem>.lean` | Yes | Definitions the statement needs that Mathlib lacks |
| `Statements/<Problem>.lean` | Yes | The theorem with `sorry` as its proof, the source URL, upstream commit and licence in the docstring (existing Provenance requirement) |
| `Tests/<Problem>.lean` | Yes | Vacuity tests (D3) |
| `Proofs/<Problem>.lean` | **No** | The same theorem name and statement, with the proof. Agents and prover models write only here |

- `Statements/` and `Proofs/` define the same names, so they are never imported together.
  `LeanBoard.lean` imports `Proofs`; `Statements`, `Tests` and the cheat suite (section 7) are
  separate library targets in the same Lake package, so no second 8 GB Mathlib copy is needed.
- This is the challenge and solution layout comparator expects. **Assumption:** the exact
  module and configuration shape `lake comparator` wants in 4.37.1. The first task of phase 0
  is a spike on one problem that fixes the layout before more files follow it.
- `lean/statements.lock.json` lists every trusted file with its SHA-256. The checker refuses to
  run when a trusted file's hash is not in the lock.
- A proof attempt that needs a different statement stops and reports "statement suspect"
  (D6). It never edits a trusted file.

This changes the rule in `CLAUDE.md` section 3 ("one problem per Lean file") to "one problem,
one file per role". That edit, and the spec deltas in section 9, belong to this change's later
artifacts.

### D3. Vacuity tests

`[R-mill]` reports real statements that looked right and were trivially true: a Hodge statement
(shown vacuous by a compiled test), an NP encoding that put every language in NP, a
Navier-Stokes domain loophole, and the tautology "(A) or (B) or (C) or (D)". So every statement
carries compiled tests before anyone tries to prove it:

| Test | Catches | How |
|---|---|---|
| Hypotheses are satisfiable | Contradictory hypotheses | A proved `example` giving a witness for the hypotheses |
| Definitions are not degenerate | Junk values, empty classes | A sanity lemma per new definition. For Navier-Stokes: zero data has the zero solution; divergence is linear (`[R-mill]` ladder item 1) |
| Cheap automation fails | Trivial truth | `decide`, `simp`, `grind`, `aesop`, `omega`, `exact?` each get a short time limit on the statement. A statement of an open or hard problem that falls to them is flagged |
| The negation is not cheap either | Trivially false | The same automation on the negation |
| No aggregate goals | Classical tautologies | Review rule: alternatives such as (A) to (D) are separate theorems, never one disjunction (`[R-mill]` section 3.3) |
| Derivatives come with smoothness | `fderiv` being 0 where a function is not differentiable | Review rule from `[R-mill]` section 3.3, checked by the person approving |

The first two are compiled Lean and run in the gate. The middle two are run by the runner and
written to the report as `vacuity: {passed, total}`. The last two are checklist lines the
approver ticks. Passing all of them does not show a statement is right; it removes known ways of
being wrong.

### D4. Human approval of statement faithfulness

Lean's own checker help says it cannot tell whether a statement means what its author intended
(`[R-models]` section 3, reported), and the same file reports expert error rates up to 38.5 % on
this task. So faithfulness is a person's signed opinion, shown as such.

- An approval is an entry in `lean/statements.lock.json`: file hash, who, date, what it was
  compared with (URL plus commit or page), and the ticked checklist from D3.
- It is bound to the hash. Any edit to the file voids it; the board falls back to "statement not
  reviewed" by itself.
- Agents never write an approval. Today that is a rule, not a mechanism: agents in this forge
  commit as the operator's git user, so the repo cannot tell them apart.
- **Proposal, operator decides (section 13):** approvals carry a detached SSH signature made on
  the host with a key the forge does not hold; the export verifies it against an allowed-signers
  file. Start without it for the Erdős items; require it before any Millennium statement shows
  "reviewed".

### D5. Status fields for the board

Three independent fields per problem. The export writes the first, copies the others.

```json
{
  "check": {
    "level": "none | has-sorry | extra-axioms | kernel-checked | stale",
    "method": "allowlist+statement | comparator | comparator-paranoid",
    "axioms": ["propext", "Classical.choice", "Quot.sound"],
    "proofOrigin": "here | imported:<repo>@<commit>",
    "toolchain": "leanprover/lean4:v4.37.1",
    "mathlibRev": "<rev>", "commit": "<sha>", "statementSha256": "<sha>", "checkedAt": "<utc>"
  },
  "statement": {
    "fidelity": "unreviewed | flagged | approved",
    "approvedBy": "<name>", "approvedAt": "<date>", "comparedWith": "<url>@<commit>",
    "vacuity": {"passed": 4, "total": 4},
    "critic": {"model": "<name>", "verdict": "match | mismatch | no-opinion"}
  },
  "external": [
    {"kind": "formal-proof | claim | acceptance", "by": "<who>", "date": "<date>",
     "system": "Lean 4 | HOL Light | paper", "url": "<url>",
     "evidence": "opened | summary-only", "note": "<one line>"}
  ]
}
```

What the board shows:

| Badge | Rule | Wording |
|---|---|---|
| Checked here | `check.level == kernel-checked` | "Kernel-checked here", with method, toolchain and date in the detail view |
| Proved elsewhere | an `external` entry of kind `formal-proof` with `evidence: opened` | "Formal proof elsewhere, not rebuilt here" |
| Claimed | kind `claim` | "Claimed", with who and when |
| Accepted | kind `acceptance` | "Accepted by <body>". Never implied by the other three |
| Statement | `statement.fidelity` | "Statement reviewed by <name>" or "Statement not reviewed" |

- **Entries with `evidence: summary-only` never become a badge.** They show as leads in the
  notes. This carries the `[O]` / `[S]` marking of `[R-mill]` through to the board.
- A proof imported from another repository and passed through D1 against **our** trusted
  statement counts as checked here, with `proofOrigin` saying where it came from.
- `extra-axioms` lists the axioms. It is how a `native_decide` or certificate-based result (the
  Erdős 835 note in `lean/problems.json` expects one) is shown honestly without being called
  proved.
- The critic's verdict appears only in the detail view, labelled as a model's hint.

Worked example, all from `[R-mill]` (reported, not rebuilt): Navier-Stokes (C) would show no
"Checked here"; "Formal proof elsewhere" twice (OpenAI's Lean repository, a HOL Light
development); no "Accepted" (Clay awarded no prize). The unforced blowup would show "Claimed"
only, because its certificate is not released.

**The old `status` field stays, derived.** `proved` only if `kernel-checked`; `partial` if a
proof file exists and still has `sorry`; `statement` if a statement file compiles here; else
`open`. `lean/problems.json` may no longer contain `proved` at all: the export fails on it, with
or without `--no-lean`. This closes hole 2.

**`--no-lean` and builds without Lean.** `lean/check-report.json` is committed. `--no-lean`
reuses it for entries whose hashes still match and writes `stale` for the rest. A deploy build
that has no Lean therefore shows the last real check and nothing newer. An agent could
hand-edit the report; the gate regenerates it whenever Lean is present, and a diff there is the
alarm. That is a convention-level defence, listed as a risk.

### D6. Prover loop and stopping rule

The loop is the same whoever drives it (the session agent, or later a local prover model).

1. **Preconditions.** The statement is in the lock and its vacuity tests pass. The driver may
   write only under `Proofs/`.
2. **Cheap first.** `exact?`, `simp`, `grind`, `aesop`, `omega`, `decide` through
   `lean_multi_attempt`. Many small goals end here.
3. **Sketch.** Write the proof as `have` steps ending in `sorry`. The file must compile with
   only `sorry` warnings. Each `sorry` is a subgoal.
4. **Per subgoal.** Read the goal (`lean_goal`), ask the lemma finder (D7), try candidates
   (`lean_multi_attempt`), feed diagnostics back, repair.
5. **Verdict.** D1, run by the checker. The driver's own opinion that it is done counts for
   nothing.

Progress measure: the number of `sorry` plus open goals in a compiling file.

Stop when any of these is true (numbers are proposals):

| Rule | Value |
|---|---|
| Subgoal repair rounds | 8, or 3 with the same first error message |
| No progress | 3 sketch revisions in a row without the measure going down |
| Lean checks per problem per session | 200 (at 18 s per cold file check, measured, that is an hour at worst; warm MCP calls are faster) |
| Wall clock | 30 minutes interactive; one queue bundle of about 30 minutes for a local prover, the forge's bundle size |
| Hard stops, immediately | The proof needs a changed statement; needs a new axiom or `native_decide`; needs a theory Mathlib lacks |

On stop, the file is left compiling with its `sorry`s and an attempt record is appended to
`lean/attempts/<problem>.jsonl`: budget used, the measure over time, the blocker, and lemma
names that were tried and failed. The next session reads it first, so it does not repeat the
same search. A hard stop of the first kind files "statement suspect" for the person who
approved the statement.

Forbidden moves need no policing in the loop: axioms, `native_decide` and skipped kernel checks
fail D1 points 1 and 3; a changed statement fails point 2.

### D7. Targeted experts

Each expert answers one kind of question. "Tool" names what exists today or what is asked for.

| Expert | Answers | Corpus | Tool | Refuses with | Citation check |
|---|---|---|---|---|---|
| E1 Lean itself | "What is the goal here? Does this compile? Which axioms?" | The live project environment | lean-lsp-mcp local tools: `lean_goal`, `lean_diagnostic_messages`, `lean_multi_attempt`, `lean_verify` (`[CS-lean]`) | A Lean error | None needed: the answer is Lean's |
| E2 Lemma finder, symbolic | "Which declaration closes or rewrites this goal? Where is `Foo.bar`?" | Mathlib at the pinned revision, in `.lake/packages` | In core: `exact?`, `apply?`, `grind +suggestions` (`[R-models]` section 1). `lean_local_search` (ripgrep) | No match | `#check` of each name |
| E3 Lemma finder, semantic | "Which Mathlib lemma says <plain words>?" | One record per Mathlib declaration at the pinned revision: name, module, signature, docstring | A Mathlib corpus behind `experts_retrieve` (upstream), or a small tool in this repo (D8) | `unsupported: out-of-corpus` with the best score when nothing clears the floor; `not-ready: stale-index` when the index revision differs from `lake-manifest.json` | `#check` of each name in the pinned project. The reply carries the signature Lean printed, not the indexed text. Names that fail are dropped and counted |
| E4 Project and research | "What does this spec, rule or research record say? What is the status of problem X?" | `openspec/specs`, `CLAUDE.md`, `AGENTS.md`, `plan/`, `research/`, `Defs/`, `Statements/`, `lean/problems.json` | `spec_answer` today; `experts_retrieve` and `methodology_ask` once fixed | The existing typed `unsupported:` below the floor | The cited path and line span must exist at HEAD with the same text. A span marked `[S]` or "unverified" in a research file is returned as a lead, with the marker |
| E5 Statement critic | "Does this Lean statement match this informal text? What differs?" | The pair in front of it, plus the definitions it unfolds | A local model call (D9) | `no-opinion` when the statement uses definitions that do not fit in context | Any named discrepancy must point at a hypothesis or binder that exists in the statement. Its verdict is never a gate |

Notes:

- **E1 and E2 need no model and no upstream index.** They are the whole of the retrieval story
  until phase 3.
- **E2 is also the reranker.** Trying the top candidates in the actual goal with
  `lean_multi_attempt` orders them by what matters: whether they apply. A model reranker (D9) has
  to beat this to earn its VRAM.
- **Renamed lemmas** need no expert: `#check` on a deprecated name prints the new one.
- **Remote tools stay off** (`lean_leansearch`, `lean_loogle`, `lean_leanfinder`,
  `lean_hammer_premise`). `[CS-lean]` says they are disabled in the forge; `[R-models]` reports
  the hosts are unreachable from here anyway.
- **E4's status answers do not feed the board.** The `external` entries are hand-kept data with
  URLs, reviewed like any other change.
- **Sub-agents** are handed a question for an expert, not the parent's context, per the forge
  rule.

### D8. The Mathlib corpus for E3

- **Source: our own pinned Mathlib,** dumped by a Lean program (name, module, signature,
  docstring). It matches the toolchain exactly, needs no download and is Apache-2.0 like Mathlib.
- **Not the LeanSearch v2 JSONL at first.** It has informal descriptions, which help recall, but
  it is for Mathlib v4.28.0-rc1, nine minor versions back (`[R-models]` section 1, reported), and
  it is a download. Reconsider only if the held-out recall (section 7) is too low.
- **Index:** flat vectors with brute-force search. A few hundred thousand records
  (**assumption**: I did not count Mathlib's declarations) is small enough that a vector database
  adds nothing.
- **Embedder and endpoint are part of the index's identity.** The index records the model name,
  quantisation and endpoint. **Assumption:** Lemonade's and Ollama's copies of Qwen3-Embedding-4B
  give interchangeable vectors. Until 20 strings embedded through both are compared, one index
  uses one endpoint for both documents and queries.
- **Who hosts it.** Preferred: Tillandsias lets a project declare extra corpora for
  `experts_retrieve`, each with its own calibrated floor and a validator command (section 6).
  Fallback, only if upstream declines: one Rust binary in this repo that embeds over HTTP and
  searches a flat file. Rust rather than Lua because brute force over that many vectors per
  query is too slow in an interpreter.
- **Rebuild trigger:** a change of the Mathlib revision in `lake-manifest.json`. The build is a
  queued, idempotent job in shards, so a stopped job resumes.

### D9. Models and VRAM

| Role | Model | Present? | Needs | Source |
|---|---|---|---|---|
| Embedder (E3, E4) | Qwen3-Embedding-4B | Yes, on both endpoints (measured) | Nothing new | brief; `[R-models]` |
| Reranker | None at first: E2 reranks in the goal. Candidate later: Qwen3-Reranker-4B | No | Operator consent; licence to confirm (`[R-models]` recommends it without stating one) | `[R-models]` |
| Critic (E5) | First: `qwen2.5:14b`, already resident, used for back-translation and comparison. Candidate later: CriticLeanGPT-Qwen3-14B-RL (reported 84.8 % on 500 balanced pairs) | First: yes. Later: no | Later one: consent, and its licence is unclear (`[R-models]` section 5) | `[R-models]` section 3 |
| Prover | Goedel-Prover-V3 Q4_K_M, 16.8 GB file, Apache-2.0, third-party GGUF | No | Operator consent; a host download | `[R-models]` section 2 |
| Symbolic premise selection | PremiseSelection (MIT; `mathlib.db` 925 MB; no GPU) or LeanHammer | No | Consent for the data download; tagged for v4.37.0, unverified on 4.37.1 | `[R-models]` section 1 |

The forge never downloads or loads a model. Each "No" above is a request to the operator, and
nothing in phases 0 to 2 depends on one.

**Scheduling.** The card is shared and cold loads are slow (startup context: 23 s for a 7B
model, 10 s for a 14B model, measured on this card). So:

| Regime | Resident | Who proves | Retrieval |
|---|---|---|---|
| Interactive (default) | Embedder, and the 14B critic when a statement is under review | The session agent | E1, E2, E3 |
| Prover batch | The prover alone. `[R-models]` infers Q4_K_M plus a 64k context nearly fills 24 GB (not measured) | The local prover, as one queued job of about 30 minutes per problem | E1 and E2 only. The prover searches the installed Mathlib itself (`[R-models]`, reported), so no embedder is needed while it holds the card |
| Index build | Embedder alone | Nobody | None |

Rules: one large model at a time; no model swap inside a proof attempt; prover batches and index
builds go through `queue.submit` as idempotent bundles and never start from a session directly.
The host tools `gpu_status`, `gpu_forecast` and `gpu_load_advice` exist by name in this session;
**assumption:** they are the right way to ask before a batch. I did not call them.

### D10. What "local" means

The brief says retrieval and proof state stay local. I read that as: no goal, statement under
work or proof text is sent to a search, hammer or premise service outside this computer.

A session agent that is itself a cloud model reads goals when it calls `lean_goal`. This design
assumes that is allowed, because it is the agent the operator chose. If it is not, phases 2 and
3 must be driven by a local model and phase 4 moves to the front. **Operator decision**
(section 13).

## 5. What is deliberately left out

| Left out | Why |
|---|---|
| A vector database | A flat file is enough at this size |
| LeanSearch v2 and Lean Finder (8B embedders) | Reported to need 2 GPUs, or at least 16 GB VRAM, and indices for older Mathlib (`[R-models]`) |
| Local Loogle | Reported 13 GiB peak RAM for the first index against a 16 GiB session limit (`[R-models]`, `[CS-lean]`). `exact?` and ripgrep cover the need first |
| Tree-search drivers, Pantograph, Kimina server, the Lean REPL | lean-lsp-mcp already gives goals and multi-attempt. Their 4.37.1 support is unverified (`[R-models]` section 4) |
| Autoformaliser models | Statements are ported from formal-conjectures with their commit, not generated |
| Fine-tuning anything | No data, no need |
| A new MCP server in this repo | Experts live in Tillandsias; this repo supplies corpora, validators and tests |
| Verso Blueprint as the board | It overlaps (`[R-render]`), but its licence is unverified and the board exists |
| Synthesis in expert answers | Cited spans plus a Lean check are enough, and easier to trust than prose |
| A second Lake project for tests | Each costs about 8 GB (measured) |
| GitHub Actions, Python | Project and forge rules |

## 6. This repo and upstream

| This repo can do | Must be requested from Tillandsias |
|---|---|
| File layout, lock file, checker, cheat suite, vacuity tests | U1. Make the session's `lean` MCP server start reliably (pre-built image, lazy start or a longer limit). Cause confirmed: the first-use image build |
| Export changes and the new JSON fields; board badges | U2. `experts_retrieve` must resolve the endpoint and model as a pair every time, as `spec_answer` does. Today it skips that when `TILLANDSIAS_EMBED_ENDPOINT` is already set (`FORGE_DIAGNOSTICS.md`, problem 2) |
| Attempt records and the loop's rules in `CLAUDE.md` | U3. Project-declared corpora for Local Experts, each with its own floor and a validator command run on every hit |
| The Mathlib declaration dump and its rebuild trigger | U4. A methodology corpus for this project, or the way to declare one |
| All evaluation sets and their results | U5. Bubblewrap usable inside the Lean image (confirmed missing), and a way to give comparator a clean build without a second permanent 8 GB |
| Delta specs | U6. Hosting for consented models; whether the prover's tool-call format and returned thinking survive Ollama or Lemonade (`[R-models]`: unverified) |
| Fallback lemma index tool, only if U3 is declined | Nothing: `lake` jobs do run under `queue.submit` (measured), so the former U7 is closed |

Requests go to the operator, who decides whether and how to raise them. None is sent from here.

## 7. Evaluation before trust

Nothing is relied on until it passes its test. Sets live under `eval/`; results are dated files
beside them. Thresholds are proposals.

| Component | Test set | Pass |
|---|---|---|
| **Checker** | A cheat suite in the Lake package. Must reject: `sorry`; a user axiom (the `cheat` example); `native_decide`; a weakened hypothesis; a changed conclusion; a redefined definition or notation that the statement uses; an axiom hidden in an imported helper; a declaration added around the kernel; a trusted file whose hash is not in the lock. Must accept: `exists_prime_ge` and two more honest proofs | All rejected, all accepted. One false accept blocks the phase. Runs in the gate from then on |
| **Export** | Fixture reports: stale, missing, hand-edited `proved` in the source | Fails closed on each |
| **Vacuity tests** | Our own small analogues of the reported traps: an aggregate disjunction, a predicate that is trivially true, contradictory hypotheses | Each flagged. (Written here rather than copied: the licence of the upstream tests is not recorded in `[R-mill]`) |
| **E3 lemma finder** | 60 queries with known answers: 20 from lemmas this repo's proofs use, 30 written for the ladder's areas (names listed in `[R-mill]` section 3.4), 10 for things reported absent from Mathlib (Leray projection, Aubin-Lions, divergence of a vector field), which must be refused | Recall@10 at least 0.6 after `#check`; at most 1 of the 10 absent topics answered; zero nonexistent names; and better than E2 alone on the same queries, or it is not shipped |
| **Reranker** | The same set | Adds at least 10 points of recall@5 over reranking by E2, or it is not requested |
| **E4** | 20 questions with a known cited span, 5 with no answer in the repo | Correct span in the top 3 for at least 16; all 5 refused |
| **E5 critic** | 40 pairs: 20 faithful (ported statements with their upstream docstrings), 20 broken by one change each (dropped hypothesis, `<` for `≤`, swapped quantifiers, shifted range, wrong domain, aggregate goal) | Flags at least 16 of the 20 broken with at most 6 false alarms. Below that it is not shown on the board |
| **Prover loop** | 20 theorems with known proofs: the example, 10 restated Mathlib lemmas, ladder items 2 and 3 in small pieces | Reported, not gated: solved within budget as judged by the checker, per driver (automation only, session agent, local prover), with GPU minutes. The checker makes a bad prover harmless; this measures whether it is worth its VRAM |

**Held-out rule.** Each set is split once, one third for tuning floors and prompts, two thirds
held out. The split and a hash of the held-out file are committed before any tuning. Held-out
numbers are produced once per component version and reported with the date. A component that is
retuned after seeing held-out results needs fresh held-out items. The sets are small, so the
numbers are coarse: with 40 items one item is 2.5 points. They decide "useful or not", not a
ranking of close candidates.

## 8. Rollout

Each phase leaves the repo better if the next never happens.

| Phase | Delivers | Needs | Exit criteria |
|---|---|---|---|
| **0. Honest status** | Spike on the comparator layout; `Defs/Statements/Proofs/Tests` for the example; checker tier A; cheat suite; lock file; committed report; export reads the report and rejects hand-set `proved`; new JSON fields; board badges | Nothing new | Cheat suite: all rejected, all accepted. `exists_prime_ge` shows "Kernel-checked here". A stale report fails the export. `flutter analyze` and `flutter test` pass. Tier B wired if the comparator test passed, else recorded as U5 |
| **1. Statements you can trust** | Port the roadmap's statements into `Statements/` with upstream commit and licence; vacuity tests; approval entries; `external` entries for each problem with evidence marks; Navier-Stokes (A) to (D) as four statements with sanity lemmas (ladder item 1) | Phase 0. The operator's time to review statements | Every problem on the board has a compiled statement or says "stated upstream only". Vacuity fixtures all flagged. At least one statement approved by the operator. No `summary-only` entry shows as a badge |
| **2. Proving with Lean's own tools** | The loop of D6 with E1 and E2, driven by the session agent; attempt records; rules in `CLAUDE.md` | Phase 0. U1, or the workaround in `[CS-lean]` (run `lean --version` once, restart the agent) | `lean_*` tools present in 5 of 5 fresh sessions. One roadmap problem kernel-checked, or stopped by rule with an attempt record that names the blocker. No trusted file changed by an attempt |
| **3. Semantic lemma finder** | Mathlib dump, index, E3 with `#check` validation and refusal; E4 through `experts_retrieve` | U2, and U3 or the fallback tool. No new model | E3 and E4 pass section 7 on held-out items. Index rebuild after a Mathlib bump completes as a queued job |
| **4. Local models** | Critic hint on the board's detail view; local prover in queued batches | Operator consent per model; U6 | Critic passes section 7. The prover solves, within one bundle, at least one evaluation theorem that automation alone does not, on this card at Q4. Otherwise it is dropped and the finding recorded in `research/` |
| **5. The ladder** | Ladder items 2, 4 and 5 of `[R-mill]`, then a decision on depending on PDEAtlas | Phases 0 to 2 | Each item kernel-checked here with an approved statement, or stopped with a named missing theory |

Phases 1 and 2 can run in either order. Phase 3 can wait on upstream without stopping 1, 2 or 5.

## 9. Changes to existing specs and rules (for the later artifacts)

- `lean-project` spec, "Status from axioms": replace "omits `sorryAx`" with D1; add the
  scenario "a user axiom remains" and "the statement was changed".
- `lean-project` spec: new requirements for trusted statement files, the lock, and the
  committed check report.
- `lean-progress-board` spec, "Problem list with status": keep the four statuses as derived;
  add the badges of D5 and the rule about `summary-only` evidence.
- `CLAUDE.md` section 2 (gates): add the checker and the cheat suite. Section 3: the status
  rule and the file layout. `AGENTS.md`: the same short form.
- `plan/roadmap.md` item 1 is done upstream (Lean runs here); item 2 becomes phase 1.

## 10. Risks

| Risk | Effect | Mitigation |
|---|---|---|
| Tier A has no sandbox | A hostile proof file could tamper with the check | Tier B on promotion; U5 if it does not run. The board shows the method |
| Approvals and the report are ordinary files | An agent could write them | Hash binding; the gate regenerates the report; optional host-side signature (D4) |
| A statement is wrong although every test passes | The board says "proved" for the wrong theorem | Fidelity is a separate, visible field; approval names what was compared; "statement suspect" route in D6 |
| Small evaluation sets | Noisy numbers, overfitting to 60 queries | Held-out rule; thresholds decide only keep or drop |
| Mathlib index goes stale | Suggestions that no longer exist | `#check` on every hit; `stale-index` refusal |
| The prover fills the card | Other projects wait | Queued bundles only; drop criterion in phase 4 |
| Version drift in prover models | Old syntax and lemma names (`[R-models]` section 2) | The loop repairs from Lean's errors; deprecation messages name the new lemma |
| Disk | Each clean comparator build needs about 8 GB for a while | Promotion-time only; check free space first, as `lake` already refuses below 8 GiB (`[CS-lean]`) |
| The field moves fast | `external` entries age within weeks (`[R-mill]` says so) | Each entry is dated; the board shows the date; re-check before a deploy |
| Upstream requests are not taken | Phases 3 and 4 slip | Phases 0 to 2 and 5 need none; fallback tool for E3 |

## 11. Open questions

1. What project shape does `lake comparator` need, and does its sandbox work in the Lean image
   once `bwrap` is added? Until then tier A alone decides.
2. Answered: the `lean` MCP server timed out because of the first-use image build.
3. Can a project declare a corpus for Local Experts today? I could not find out from inside
   this project; `experts state` reads `degraded(no-plan-crate)`.
4. How many declarations does Mathlib v4.37.1 have, and how long does embedding them take on
   this card? Decides index size and whether the build fits a few 30-minute bundles.
5. Does PDEAtlas (Lean v4.37.0) build against v4.37.1, and what does adding it cost in disk and
   build time? `[R-mill]` marks this untested.
6. Do PremiseSelection and LeanHammer build on 4.37.1? `[R-models]` marks this unverified.
7. Is embedding a short query with the 4B embedder on CPU fast enough to keep E3 during prover
   batches? Not needed by this design; worth one measurement.

## 12. Assumptions I could not check

- The challenge and solution layout in D2 is what `lake comparator` in 4.37.1 accepts.
- A clean comparator build costs about what `lake new x math` cost (153 s, about 8 GB).
- Mathlib has a few hundred thousand declarations; a flat index is small enough.
- Lemonade and Ollama give interchangeable vectors for Qwen3-Embedding-4B.
- Qwen3-Reranker-4B has a permissive licence. The research file does not state it.
- All VRAM figures for models not yet on the card. `[R-models]` says none was measured.
- The host `gpu_*` tools and `queue.submit` can schedule a prover batch.
- Tillandsias can add project corpora with a validator hook (U3). This is a request, not a
  known feature.
- The three holes in section 1 follow from reading the export script and the measured axiom
  output. I did not run the export against a cheating file.
- Every "reported" fact from the research files, including all statuses in `[R-mill]`, which
  itself lists what it could not verify.

## 13. Decisions for the operator

1. **Scope of "local"** (D10): may a cloud session agent read goals, or must proving be driven
   only by a local model?
2. **Headline rule** (D5): is "proved" on the board kernel-checked alone, with statement review
   shown beside it (proposed), or does the headline need both?
3. **Approval mechanism** (D4): entries by convention, or host-signed approvals; and from which
   problems on.
4. **Existing entries:** four roadmap problems say `statement` although the Lean statement
   exists only upstream. Under D5 they become `open` with "stated upstream" until ported. Accept?
5. **Model consent,** each separately and none needed before phase 4: Goedel-Prover-V3 Q4_K_M
   (16.8 GB); a reranker; CriticLeanGPT (licence unclear); PremiseSelection's 925 MB database.
6. **Upstream requests U1 to U6:** which to raise with Tillandsias, and in what order. U1 and
   U2 are defects with measured symptoms; U3 is a feature request.
7. **Committing `lean/check-report.json`** so deploy builds without Lean show the last real
   check (proposed), or building the board only where Lean runs.
8. **PDEAtlas as a dependency** for the ladder, after question 5 of section 11 is answered.

## 14. Phase 0 as built

| Design | Built | Why |
|---|---|---|
| JSON lock that also holds approvals | `lean/statements.lock` in `sha256sum` format; approvals in `lean/reviews.json` | Simpler, and agents can refresh hashes without touching reviews |
| Report tied to a git commit | Report tied to the hash of every input file | A committed report cannot contain its own commit |
| Problems without Lean here become `open` | They keep their hand-written status until phase 1 ports them | Only `proved` was unsafe |
| Labels for outside results | Moved to phase 1 | There is no such data yet |

The check takes about 16 s for one problem, and the cheat suite about a minute (one run each).

## 15. Many small agents working together

The operator's direction (2026-12-20): many small, focused agents, in the cloud and on this
computer, working at the same time towards one goal, with telemetry throughout. This section says
how the Lean work divides.

### 15.1 Why Lean suits this

- **The judge is cheap and strict.** Workers need not trust each other, because the checker decides.
  A weak or wrong agent costs time, never correctness.
- **Proofs split cleanly.** A theorem becomes a file of `have` or lemma statements ending in `sorry`.
  Each is a separate job with a precise goal.
- **Splitting has a limit.** It helps only when lemmas are independent and the plan is right.
  Planning, not proving, is then the bottleneck, so the strongest model goes there.

### 15.2 Roles

Tiers are starting guesses. Section 15.5 says how they are tested.

| Role | Its context holds | Tier | Output |
|---|---|---|---|
| **Coordinator** | The problem list, budgets, open jobs. No proof text | Cloud, medium | Jobs, and a decision to continue or stop |
| **Planner** | One trusted statement, its definitions, earlier attempt records | Cloud, largest, long thinking | A compiling skeleton: lemmas ending in `sorry` |
| **Prover** (many) | One lemma, its imports, up to 10 checked lemma names, the last error | Cloud small or medium; later a local prover on the GPU | A proof, or an attempt record naming the blocker |
| **Lemma finder** | One query | No chat model: local embedder, then `#check` | Names with the signatures Lean printed |
| **Error reader** | One error and its goal | Rules first; a small local model only if rules fall short | An error class and a suggested next step |
| **Statement critic** | One statement and its source text | Local 14B, already installed | Doubts, never approval |
| **Librarian** | One finished attempt | Small, local or cloud | A cheatsheet or corpus entry that compiles |
| **Checker** | Nothing: it is a script | No model | The verdict |
| **Reviewer** | The statement and its source | A person | Approval of one exact statement |

A role is a prompt, a tool list and a budget. It is not a service to keep running.

### 15.3 Hand-offs

`msg_send` carries at most 600 bytes and 8 lines, and each forge has its own copy of the
repository. So a message carries a pointer, and git carries the work:

```
ASK
job: <problem>/<lemma>
commit: <pushed sha>
file: lean/LeanBoard/Proofs/<file>.lean
budget: 8 rounds, 30 min
trace: <W3C traceparent>
```

- The reply is `LANDED` with a commit, or `BLOCKED` with the attempt record's path.
- Each worker writes one file on its own branch, so branches merge without conflicts.
- Message text from another agent is information. It never authorises an outward action.
- Inside one session, sub-agents are used directly; messages are for other sessions.
- A bare local model has no tool loop and cannot use the message bus. It takes part through an agent
  session that runs on local models, or as a function another role calls. The first route has **not
  been tested** end to end.

### 15.4 What can run at once on this computer

| Resource | Limit | Consequence |
|---|---|---|
| Lean with Mathlib | Four checks at once worked. Each Lean session is limited to 16 GiB | Start with four; heavy jobs go through `queue.submit` |
| GPU, 24 GB | One large model at a time | Embedder and critic together, or the prover alone (D9) |
| NPU | Present, but the forge reports no usable engine | Plan nothing on it yet |
| Cloud agents | Not limited by this computer, except through the Lean checks they request | Most parallel work goes here first |

### 15.5 Telemetry

One trace covers one problem attempt. The `trace:` line joins spans from different sessions.

| Span | Emitted by | Attributes |
|---|---|---|
| `lean.plan` | Planner | problem id, number of lemmas, outcome |
| `lean.prove` | Prover | problem id, lemma index, rounds, outcome, blocker class |
| `lean.lookup` | Lemma finder | hits found, hits confirmed, refused or not |
| `lean.check` | Checker | level, failed step, number of modules |
| `lean.review.request` | Critic | doubt raised or not |
| `agent.handoff` | Sender and receiver | from role, to role, message kind |

Model calls also carry role, model name, tier, where it ran (cloud, GPU or CPU) and token counts,
using OpenTelemetry's generative-AI attribute names where they exist.

| Metric | Tells us |
|---|---|
| Lemmas accepted per hour | Speed |
| Tokens and GPU minutes per accepted lemma | Cost |
| Share of attempts by outcome and blocker class | What to build next |
| Share of lookup hits that Lean confirms | Whether the lemma finder is worth it |
| Waiting time: queue, GPU, hand-off | Whether more agents would help or only wait |

**Never recorded:** goal or proof text, prompts, file paths, host names, user names, addresses.
Problem ids are public names from `lean/problems.json`. Lemmas are numbered, not named.

**Does it work?** Run the 20-theorem set of section 7 twice with the same total token budget: once
with a single agent, once with these roles. Keep the split only if it proves more, or proves the same
faster. Then remove one role at a time to see which ones matter.

### 15.6 What Tillandsias would provide

- A telemetry collector agents can reach, with the attribute list above enforced at the collector.
- `traceparent` carried by `msg_*` as its own field, so it does not use up the 600 bytes.
- A tested agent session on local models that can use `msg_*`.
- Role definitions (prompt, tools, budget, tier) a project can declare.

First steps in this repository, in order: emit `lean.check` from `scripts/check_proofs.lua`, define
the planner and prover roles, then run one roadmap problem with them.
