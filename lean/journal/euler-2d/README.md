# Flows without friction: how the proofs came about

Written after the run, on 2026-12-27, from `plan/euler-2d.md` and the git history. The times are those of the commits (UTC). They say when a part
was recorded, not how long it took. The theorems are on the board as `ns-plane-frictionless` and `ns-space-frictionless-short`.

- **Known before starting:** both. The plane: Witold Wolibner, 1933 (Mathematische Zeitschrift 37, 698 to 726). A short time in space: Leon
  Lichtenstein 1925 and Nikolai Günther 1926, as arXiv 2611.26772 says. We read none of these three old papers.
- **Not Clay's problem:** that one asks for viscosity above 0. We use its definition of a solution and put in 0. The definition asks nothing of the viscosity.
- **The models may have seen proofs** in training. This was no test of finding new mathematics.

## What is known without friction in space

Looked up on 2026-12-27. We read abstracts, main theorems and Lean statements. We checked no proof.

| Result | Kind of start | Source |
|---|---|---|
| Tarek Elgindi, 2021: a flow breaks down | all of space; once differentiable and a little more, not smooth | Annals of Mathematics 194, 647 to 727 |
| Jiajie Chen and Thomas Hou: a flow breaks down | smooth, in a cylinder with a wall; parts are computed | arXiv 2210.07191 and 2305.05660 |
| OpenAI, September 2026: a flow breaks down | smooth, 0 far away, all of space, no force | `Euler.euler_breakdown_R3` in NavierStokesAndEuler `f9e8bc5` |
| Levent Alpöge, Tristan Buckmaster, Matei Coiculescu, November 2026: a flow breaks down | **smooth and periodic, no force: the starts of our theorem** | arXiv 2611.26772; Lean: EulerBlowupPublic `fd3a158`, `TorusEuler.theorem11` |

The last one would show that "some T" in our short-time theorem cannot be replaced by "all times" for every start. Its Lean proof is public in full, by the
authors' account without `sorry` and with the three standard axioms. We found `sorry` in none of its files in BlowupZoo, and built nothing. The paper is a
preprint; its arXiv page of 27 December names no journal. This is not the claim of 20 November 2026 about flows **with** friction, which rests on a certificate
that is not public.

## Formal proofs elsewhere

Searched on 2026-12-27, after the proofs were written. We read definitions and statements, and built none of this code.

| Project | What it proves in Lean | What it does not |
|---|---|---|
| [NonUniqueEuler](https://github.com/mcoiculescu/NonUniqueEuler) `b0deb9f`, Matei Coiculescu, Apache-2.0 | `exists_isSmoothSolAll`, `smooth_existsUnique`: in the **whole plane**, vorticity smooth and 0 outside a circle: smooth for all times, and only one. In the first Lean commit, `bbfacf6`, 22 October 2026 | Periodic flows |
| [log-euler-dini](https://github.com/x-jn/log-euler-dini) `cd5d257` and log-euler-growth, Jianuo Xu, CC BY 4.0 | `global_euler`: in the **whole plane**, vorticity smooth with fast decay: smooth for all times. Published on 26 December 2026 | Periodic flows |
| [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `017645e` | `exists_forall_isYudovichSolution` (8 December 2026): weak solutions in the whole plane for all times. `exists_isEulerHsSolution` (23 December): a short time in all of space, every dimension, finite energy | Smooth flows in the plane for all times, as far as we saw; periodic flows |
| [periodic-ns-classical-continuation](https://github.com/BenFrohman/periodic-ns-classical-continuation) `af36bd2`, Benjamin Frohman, Apache-2.0 | `periodicGalerkinUniformTime_of_gt'` and `periodicGalerkinLimit_of_nonneg`, both for ν ≥ 0, 31 October 2026. **Applied one after the other with ν = 0 they give our short-time theorem in space** | Frohman does not state that. There, `periodicLocalExistence_of_nonneg` begins with `0 < ν`, and the text says that for ν = 0 it says nothing |
| [Euler_Nonuniqueness](https://github.com/choi-hj1/Euler_Nonuniqueness) `f745562` | Weak solutions in the whole plane for bounded vorticity; two different ones from an unbounded one | Smooth flows |
| [NavierStokesAndEuler](https://github.com/openai/NavierStokesAndEuler) `f9e8bc5`, OpenAI | In all of space: the breakdown above, a logarithmic bound | The plane |
| [admissible-euler-lean](https://github.com/demmeljosef9/admissible-euler-lean) `e670685` | Weak solutions on the torus in every dimension above 1 | Smooth flows |

Looked at by words only: BlowupZoo `4b2cf4d`, PDEAtlas `214af29` (definitions for Euler, no theorem of ours found), theorem-b `36102a6`, euler-nonuniqueness-lean
`65c644c`, euler2d-finite-lp-nonuniqueness-palomar `66b7b37`, pc9263 `622ccb0`, lean-dojo/Euler `d1003dc`, euler-2d-palais-smale-failure-lean4 `03ec150`.
We searched repository names on GitHub in 14 ways, and the web. We did not search Isabelle, Rocq and HOL Light again.
**For periodic flows in the plane we found no other Lean proof.** That does not show that there is none.

## Who did what

All of them are AI agents. The names of the steps are those of the plan.

| Step | Says | File in `lean/LeanBoard/Euler2D/` | Who |
|---|---|---|---|
| Plan | the statement, eight steps, and the end proof from them | `plan/euler-2d.md`, `Drafts/Euler2D.lean` | a subagent of Claude |
| E1 to E3 | bounds without friction, and a short time in space | `Local.lean` | a subagent of Claude |
| E4 | a short time in the plane | `Plane.lean` | a subagent of Claude |
| E5, E7 | the barrier; the flow carries its vorticity | `Carried.lean` | Claude or a subagent; the commit does not say which |
| E6 | the logarithmic bound | `LogBound.lean` | Claude and its subagents |
| E8 | a bound on every stretch of time | `Apriori.lean` | Claude or a subagent; the commit does not say which |
| End | the theorem on the plane, the theorem in space, the test in the plane | `Global.lean`, `SpaceShort.lean`, `Test.lean` | Claude or a subagent; the commits do not say which |
| Board | the two statements, the test in space, texts and cards | `Statements/`, `SpaceTest.lean` | a subagent of Claude |

The way from a flow to waves, the limit, and the way back were Antigravity's work for flows with friction. They were made general, for viscosity 0 or more.

| Commit | Recorded | What |
|---|---|---|
| `56d8e9b`, `9292674` | 2026-12-27, 02:08 | the plan with the statement; E1 to E3 |
| `1b113b3`, `453135d`, `ffbbcca` | 2026-12-27, 02:19 | E6; E5 and E7; E8 |
| `e5ce7fd`, `d676cea`, `887faaa`, `78e2a4d` | 2026-12-27, 02:28 | E4; both theorems; the test |

Several commits have the same minute, so these times do not show the order of the work.

## Not recorded

- The tokens and the working time of the agents.
- The drafts that Lean refused, and what Lean said about them.
- No person has read the statements yet.
