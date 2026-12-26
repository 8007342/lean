# Lean forge diagnostics, 2026-12-20

Lean works in this forge: a Mathlib project builds, a new lemma is checked by the kernel, and
the Lean MCP server answers. Three things need a fix in Tillandsias (the Lean MCP start, the
`experts_retrieve` endpoint and a missing `bwrap`), and one needs a fix in this repository
(the `proved` rule).

Host tier: 20 cores, 62 GB RAM, RTX A5000 (24 GB). Lean image: `tillandsias-lean:v56.12.20.1`.

## Results

| Check | Result | Time |
|---|---|---|
| `lean --version` | 4.37.1 | 1.1 s |
| `lake --version` | 5.0.0-src+6be762c | 0.9 s |
| `elan --version` | 4.5.0 | 0.8 s |
| `lake exe cache get` in `lean/` (first fetch) | passed | not recorded: the job's output was not kept |
| `lake build` in `lean/`, first | passed, 18453 jobs | 17 s |
| `lake build` in `lean/`, again | passed | 8 s |
| `lake new shakedown math` (fetches the cache too) | passed | 153 s |
| `lake exe cache get` in the new project | passed, nothing to download | 66 s |
| `lake build` in the new project | passed | 14 s |
| `lake env lean` on the new lemma | passed, three standard axioms | 18 s |
| `lake build` of the new lemma | passed | 8 s |
| `lake env leanchecker` on the new lemma | exit 0 | 7 s |
| `lake check` | **failed**: no `bwrap` in the Lean image | 1 s |
| `dart run scripts/export_problems.dart` | passed; the example is now `proved` | 13 s |
| `flutter analyze`, `flutter test` | both passed | not recorded separately |

Each timing is one run. Two research agents were using the network while the Lean steps ran.

## Storage

- Nothing Lean is shared with other projects. Everything is under
  `~/.cache/tillandsias-project/lean/`: `elan/` (a link to the image's toolchain), `mathlib/`
  (479 MB of downloads) and `lake/` (about 8 GB per Lake project; 16 GB with two).
- Inside this project, `lean/` and the test project share `mathlib/`, so the second fetch
  downloaded nothing.
- `lean/.lake` is a link to that cache, so the 1.5 GB RAM disk holding the checkout is enough.
- No memory or disk pressure was seen: 174 GB of cache space was free.

## The test lemma

Among more than `n` distinct integers, two differ by a multiple of `n`.

```lean
import Mathlib

theorem exists_ne_dvd_sub {n : ℕ} (hn : 0 < n) (s : Finset ℤ) (hs : n < s.card) :
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ (n : ℤ) ∣ a - b := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  obtain ⟨a, ha, b, hb, hab, h⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := s) (t := Finset.Ico (0 : ℤ) n) (f := fun x => x % (n : ℤ))
      (by simpa using hs)
      (by
        intro x _
        simpa using ⟨Int.emod_nonneg x hn'.ne', Int.emod_lt_of_pos x hn'⟩)
  exact ⟨a, ha, b, hb, hab, Int.ModEq.dvd (Eq.symm h)⟩

-- 'exists_ne_dvd_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Through the MCP server, `lean_goal`, `lean_diagnostic_messages`, `lean_verify` and
`lean_local_search` all gave correct answers on this file.

## Problems

### 1. The Lean MCP server misses the first session (Tillandsias)

```
Server stderr: Preparing Lean (one time, a few minutes), 0 s
MCP server "lean" connection timed out after 30000ms
```

- **Cause:** the first call builds the Lean image, which takes longer than the agent's
  30-second connection limit. Mathlib is not involved: the server answered in about 1 s once
  the image existed, before Mathlib had been fetched.
- **Effect:** the agent has no `lean_*` tools for that whole session.
- **Workaround:** restart the agent session. I drove `lean-mcp` over stdio from a script.
- **Suggested fix:** answer `initialize` at once and report "preparing" from the tools, or
  prepare the image before the agent starts when the project has a `lean-toolchain`.

### 2. `experts_retrieve` always fails (Tillandsias)

```
unsupported: the embedding endpoint http://inference:11434/v1 did not answer for model Qwen3-Embedding-4B-GGUF
```

- **Cause:** in `forge-plan.sh`, `experts_retrieve` resolves a matching endpoint and model only
  when `TILLANDSIAS_EMBED_ENDPOINT` is empty. This forge starts with it set to Ollama, while
  the index model is served by Lemonade (`inference:13305`). Ollama calls its copy
  `qwen3-embedding:4b` and returns 404. `spec_answer` always resolves the pair, so it works.
- **Workaround** (returns the right spec section, score 0.76):

  ```sh
  TILLANDSIAS_EMBED_ENDPOINT=http://inference:13305/api/v1 \
  TILLANDSIAS_EMBED_MODEL=Qwen3-Embedding-4B-GGUF \
  tillandsias-plan experts-retrieve -- "<question>"
  ```

- **Suggested fix:** call `mcp_embed_pair` every time, as `spec_answer` does.
- `expert_capability` reports this endpoint pair as healthy, so it hides the failure.

### 3. `lake check` cannot run (Tillandsias)

```
error: `lake check` needs `bwrap` to sandbox the code it checks, and it was not found.
```

- The forge has `bwrap`; the Lean image does not. By its help text, `lake comparator` needs it
  too. Whether the sandbox would work inside that container is untested.
- **Workaround:** `lake env leanchecker <module>` replays a module through the kernel. It does
  not compare the statement with a trusted one.

### 4. A custom axiom could be exported as `proved` (this repository, fixed)

`scripts/export_problems.dart` marked a theorem `proved` when its axioms omitted `sorryAx`. This
file compiles, and its axioms are `[cheat]`:

```lean
axiom cheat : (1 : Nat) = 2
theorem bogus : (1 : Nat) = 2 := cheat
```

Found by reading the script; I did not export the false theorem. Fixed the same day by
`scripts/check_proofs.lua`. Its cheat suite (`lean/Cheats/`) holds this case and eight others,
among them a "proof" of 1 = 2 that skips the kernel and shows no axioms at all. Only the kernel
replay catches that one.

One Lean process that loaded Mathlib 22 times crashed, probably out of memory. The checker now
uses one process per proof, four at a time.

### Smaller points

- **Local Experts answers:** `spec_answer` returns citations but no written answer
  (`synthesis_unavailable`). `methodology_ask` has no corpus outside the Tillandsias checkout.
  Questions about Mathlib are refused because Mathlib is not indexed.
- **`dart` in queued jobs:** not found, though it is on the PATH of the agent's shell. Use the
  full path, or run the export from the shell.
- **`lean/.lake` in git status:** the ignore rule ended in a slash, which does not match a link.
  Fixed here.
- **`lean/lake-manifest.json`:** was never committed, so dependencies were not pinned. Added here.
- **Build warnings:** Mathlib now suggests adding `module` to files that import it. Harmless.
- **Blocked hosts** (connection reset): `arxiv.org`, `lean-lang.org`, `loogle.lean-lang.org`,
  `leansearch.net`, `claymath.org`. These are the reading sources a Lean user needs most. The
  research files list the others.
- **Reachable hosts:** `github.com`, `huggingface.co`, `reservoir.lean-lang.org`,
  `releases.lean-lang.org`, `cache.mathlib.org`.

## The session prompt

The operator expected this session to start with a seeded prompt. None arrived. The macuahuitl
coordinator says nothing was seeded at launch, and sent the brief as a message instead.

---

## 2026-12-26 update (Antigravity forge `macuahuitl/lean-5`, `dev@0b94bae`)

### Resolved since 2026-12-20

- **#2 `experts_retrieve` now works:** returns `confidence: "retrieved"` using `Qwen3-Embedding-4B-GGUF` on `http://inference:13305/api/v1` with `commits_behind: 0`.
- **#1 `lean` MCP server works once the image is cached:** `lean_diagnostic_messages` returns cleanly on `lean/CentiLean/Core.lean`; `lean_local_search` works after any file-based tool sets the project path.
- **`lean/.lake` auto-symlink holds:** points to `~/.cache/tillandsias-project/lean/lake/lean__lean` on fresh launch.

### Still open (Tillandsias)

- **#3 `bwrap` still absent from the Lean image:** `/usr/sbin/bwrap` exists in the forge, but `cd lean && lake env which bwrap` exits 1, keeping `lake check` and `lake comparator` blocked.

### New issues found (Tillandsias)

1. **`expert_capability` falsely reports `CURRENCY UNKNOWN` (`skew=unknown-currency`):**
   - `/usr/local/lib/tillandsias/lua/expert-capability.lua:87` calls `tillandsias-plan build-id`, which exits `1` with `error: read plan/index.yaml: No such file or directory` in repos without a Tillandsias ledger, producing empty stdout and a spurious warning ("predates 823e3ac0d").
   - (`degraded(no-plan-crate)` and `coord`/`plan_ready`/`plan_next` refusing are expected here because this repo uses `plan/*.md` and `openspec/`.)
2. **`spec_answer` citation verifier false-positives on JSON dot-path chunk keys:**
   - The indexer labels JSON chunks with dot-paths (`centilean.origin`, `centilean.lead` in `lean/measures.json`), which the verifier rejects as `FABRICATED citation` because those literal dot-paths do not appear verbatim in the JSON slice.
3. **`forge-expert-corpus.sh` indexes generated `site/` HTML:**
   - 293 generated HTML files (1,174 chunks) slow `project-embed` and pollute `experts_retrieve` with raw inline SVG (`site/p/mathlib-sperner/index.html` ranked #4 at score `0.6978`). Needs an ignore/exclude list for generated directories.
4. **Antigravity MCP lacks `services.ensure`, `queue.submit`, and `watch.wait`:**
   - Binaries and models for `lean-search` (port 7701) and `lean-finder` (port 7702) exist in `~/.cache/tillandsias-project/`, but neither service is listening in `lean-5` (`mathlib.status: "not-running"` in `experts_retrieve`) and Antigravity has no `services.ensure` tool to start them.
5. **`msg_send` secret detector false-positives on long CamelCase repo paths:**
   - `refused:msg:secret-shaped:base64-run` rejected a message containing `lean/LeanBoard/Statements/ClayDefinitionsSane.lean`.
6. **Host cache disk `/dev/md127` at 94% full (869 GB used / 63 GB free of 931 GB):**
   - `spec-index/` retains 11 timestamped directories (~2 GB) alongside accumulated `lemma-index-*` / `tmp` / `blind` / `wt` caches. Needs periodic pruning before disk exhaustion hits all five forges.

### New issues found (Repo / Antigravity)

- **`.claude/agents/lean-prover.md`** is Claude-Code-only; Antigravity uses `define_subagent` / `invoke_subagent`.
- **Fresh checkouts lack `node_modules`:** `node scripts/build-pages.mjs --check` and 4 of 7 `scripts/*.test.mjs` fail (`shiki`/`temml` missing) until `npm ci` runs.
- **`lua scripts/swarm.lua self-test` fails on `dev`:** expects `sorry` in `swarm-1` lemmas that are now proved (`openspec/changes/swarm-live-work/` task 3.4).
