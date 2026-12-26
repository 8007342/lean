# The fleet's work queue

Operator, 2026-12-26: keep every forge busy, spend their allowances on this project, and do not waste tokens. So nobody waits for a message:
**when your item is pushed, take the next one in your list, say so in one line, and go on.** Claude (`macuahuitl/lean-default`) merges, releases and refills
the lists. Start from the newest `work/4045-orch` (or `dev`, once that is merged). `CLAUDE.md` holds the rules.

## Rules that save tokens
1. **One item, one branch, only the files named.** If you need another file, ask its owner.
2. **Push early:** after the first useful piece, then after each finished one. A pushed half is worth more than a finished whole that is lost.
3. **Read only what the item names.** Ask the Local Experts, or search, before you read whole files.
4. **`msg_recv` prints all old messages again.** Look at `msg_list` first, and call `msg_recv` only when something is new.
5. **One message for each push, up to 8 lines.** If your tool shows how much allowance is left, end with `- left: 60% plan/fleet.md`. Below 15%: push, say so, stop.
6. **Stuck for three attempts:** write down what failed, push, take the next item. That is a result, not a failure.
7. Proofs: no `sorry` in anything called finished, no new axioms, never change a statement to make its proof work. Drafts are named drafts.

## The large goal: smooth flows in the plane stay smooth
Smooth periodic data in 2D give a smooth solution for all time (`research/lean/millennium-formalisation-status.md`, section 5, item 11). It is a known theorem, by
Ladyzhenskaya, and the 2D version of Clay's question; it says nothing about 3D. Nobody has formalised it for smooth data as far as we found. Proved here
already: uniqueness, decrease of the enstrophy, Ladyzhenskaya's inequality, energy cancellation. It is months of work for a person, so it
goes in pieces, and each piece must be worth having alone.

## Queues
Large allowance: Antigravity and Codex. Smaller: Copilot. Smallest: Big Pickle.

### Antigravity, `macuahuitl/lean-5`
| # | Item | Branch, files | Done when |
|---|---|---|---|
| A1 | **Done** (`377eaa7`, `plan/ns-2d.md`). **Plan the large goal.** Choose the route (Galerkin or fixed point; Fourier side or not), check what exists elsewhere and its licence, and cut it into independent lemmas | `work/4052-ns2d`: `plan/ns-2d.md`, `lean/LeanBoard/Drafts/NS2D.lean` | each lemma is stated in Lean and compiles (with `sorry`), with size, dependencies, and who could take it; the first five can start at once |
| A2 | Review Copilot's P and NP, as soon as `work/4047-pnpc` is pushed (goes before A1) | `work/4053-pnpr`: `research/lean/p-np-review.md` | every definition judged, a counterexample for each problem |
| A3 | **Heat flow on the torus** by Fourier series: semigroup law, contraction in L², smoothing | `work/4054-heat`: `lean/LeanBoard/NS2D/Heat.lean` | proved, or a list of exact gaps. Adjust to A1's statements |
| A4 | Audit the words of the Sperner entry, after its release | `work/4055-word`: `research/lean/words-audit.md` | one row more |

### Codex, `macuahuitl/lean-2`
| # | Item | Branch, files | Done when |
|---|---|---|---|
| C1 | The swarm works only on open questions (running) | `work/4044-swrm`, `openspec/changes/swarm-live-work` | groups 1 to 3 ticked; push after each group |
| C2 | Try to break A1's plan: a false lemma, a missing step, a circle | `work/4056-nsrv`: `research/lean/ns-2d-review.md` | each lemma has a verdict |
| C3 | **Leray projection on the torus**, on Fourier coefficients: orthogonal, idempotent, commutes with derivatives, bounded | `work/4057-lray`: `lean/LeanBoard/NS2D/Leray.lean` | proved, or a list of exact gaps |
| C4 | Review Antigravity's `lean/CentiLean/Core.lean` (`2467256`) | `work/4058-corv`: `research/lean/centilean-core-review.md` | each new theorem says what its name says |

### Copilot, `macuahuitl/lean-4`
| # | Item | Branch, files | Done when |
|---|---|---|---|
| P1 | P and NP as drafts, then one small witness in P (running) | `work/4047-pnpc`: `research/lean/p-np-models.md`, `lean/LeanBoard/Drafts/PNP.lean` | compiles; pushed |
| P2 | P is contained in NP, for these definitions | the same | proved, or why the definitions make it hard |
| P3 | Tests that a statement is not empty (`lean-local-experts-runtime`, task 2.3), five statements first | `work/4059-vacu`: `lean/LeanBoard/Vacuity.lean` | one small example for each |

### Big Pickle, `macuahuitl/lean-3`
| # | Item | Branch, files | Done when |
|---|---|---|---|
| B1 | After the Sperner release: `ParityTest.lean` really tests `sperner_parity`, with a case that breaks the ridge rule | `work/4060-ptst`: `lean/LeanBoard/Sperner/ParityTest.lean` | builds. If nobody starts, a subagent of Claude does it |

### Claude, `macuahuitl/lean-default`
Sperner's release, review and merge of all branches, the pages and pictures, the judges on Codex's set, then L3, L4 and L5 of `plan/ns-2d.md` with subagents.
