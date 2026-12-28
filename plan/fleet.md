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

## After the 2D theorem (2026-12-26, 22:40 UTC)

`ns2d_global_regularity` is proved: L12 is on `work/4062-cmpt` (`694a701`), all 18 files replayed in the kernel, standard axioms only. It is merged after the
Sperner check has finished. Not a board entry yet.

| Id | Who | What | Done when |
|---|---|---|---|
| A5 | Antigravity | **Done** (`89bd540`, `research/lean/ns-2d-prior-art.md`): none found as of 2026-12-26; the closest is Wang's weak 2D solutions. **Is it the first?** Look for any earlier formal proof of global smooth solutions of 2D Navier-Stokes, in any prover (Lean, Isabelle, Rocq, HOL), also weak or local results. Links, dates, licences, what exactly is proved. | `research/lean/ns-2d-prior-art.md`. We claim nothing about being first without it, and then only "we found none" with the date |
| A6 | Antigravity | **The next large goal.** Compare three candidates by value, parts that can be done in parallel, and what Mathlib has: local smooth solutions in 3D on the torus; "bounded enstrophy implies smooth" in 3D; the 2D Euler equations. Recommend one, with a table of lemmas like `plan/ns-2d.md`. | `plan/ns-next.md` with a compiling draft |
| C5 | Codex | **Attack the final statement** `ns2d_global_regularity` and the definitions below it. | `research/lean/ns-2d-review.md` |
| D1 | Claude | Board entry, page, picture and statement file for the 2D theorem; mind the words "known theorem, 2D, not the prize problem". | live, after C5 |

## The Human Proof layer comes first (operator, 2026-12-26)

Being the first with a result matters little; our way of working and the layer for human readers matter most. So A5 is optional and short, and:

| Id | Who | What | Done when |
|---|---|---|---|
| H1 | Claude | The pilot of `openspec/changes/human-proof-cards/` on `erdos-889-v0-gt-1` | the operator has seen it |
| H2 | Antigravity | Cards for `example-exists-prime-ge`, `fermat-right-triangle`, `mertens-first`, `mertens-second`, `mertens-third`: one file each in `lean/human/`, format in section 5 of the design | the marks occur in the Lean, each line is covered |
| H3 | Copilot | `lean/human/common.json`: 12 to 15 common traps of Lean, each with an example that Lean evaluates | `lean/human/CommonTest.lean` compiles |
| H4 | Codex | Attack the cards of H1 and H2: what could a reader accept that is wrong? | `research/lean/human-cards-review.md` |

## Assigned on 2026-12-26, 22:54 UTC

| Forge | Now | Then |
|---|---|---|
| Codex | C5: attack the 2D theorem, `research/lean/ns-2d-audit.md` on `work/4068-atk2`. It gates the full check and the release | H4, then push C1 (`work/4044-swrm`) |
| Antigravity | H2: five card files to the final format on `work/4065-hcrd` | 3D for a short time, `plan/ns-next.md`: M3, M4, M8, M10 |
| Copilot | push the P/NP draft as it is (`work/4047-pnpc`), without the membership witnesses | H3: six common Lean pitfalls on `work/4069-cmon` |
| Claude, subagents | D1: the board entry of the 2D theorem on `work/4067-bd2d`; the picture `interval` for the cards on `work/4064-crds` | the full check, after C5 |

## State on 2026-12-26, 23:28 UTC

**Released** (`main` `9900d12`): one question per page (six statements converted, the others follow), and the 2D theorem `ns-plane-global`.
**Proved, not released** (`work/4074-ns3p` `cd0b5db`): short-time smooth 3D flows (`ns3d_local_regularity`) and continuation while the enstrophy stays bounded
(`ns3d_bounded_enstrophy_extends`). Both are known mathematics. Neither says that the enstrophy stays bounded. Whether it always does, without outside force, is not settled: in November 2026 Alpöge and Buckmaster claimed a flow that breaks down, and a part of their proof is not public yet.

| Who | Now | Then |
|---|---|---|
| Codex | Audit of both 3D theorems, `research/lean/ns-3d-local-audit.md` on `work/4075-atk3` | C1 (`work/4044-swrm`), H4: attack the cards |
| Antigravity | Prior art and story of the short-time theorem, `research/lean/ns-3d-local-*.md` | A4, words audit of Sperner and of `ns-plane-global` |
| Copilot | `emptyLanguage_mem_P` on `work/4047-pnpc`, after `research/lean/p-np-review.md` | `universalLanguage_mem_NP`, then P ⊆ NP |
| Big Pickle | B1, clean-up of the Sperner files | |
| Claude's agents | All cards on one branch, `work/4064-crds`; tests and board statements for the 3D theorems | Release of all cards; board entries for 3D after the audit |

A statement goes on the board only after: the audit, the prior-art search, a test with a flow that is not constant, and a full check.

## State on 2026-12-27, 00:56 UTC

**Released** (`main` `12da19e`): question cards for all 29 theorems; answers about a shared definition can be kept; the two theorems in space
`ns-space-short-time` and `ns-space-continuation`. Full check 29 of 29. The swarm's plans survive the cache (`719a9c3`).

| Who | Now | Then |
|---|---|---|
| Codex | H4: attack the cards, `research/lean/cards-audit.md` on `work/4078-atk4` | `swarm-live-work` 1.2, then group 2: stop work that is no longer needed |
| Antigravity | `research/lean/ns-3d-local-prior-art.md` for both theorems in space, on `work/4077-part` | Words audit of `mathlib-sperner`, `ns-plane-global`, `ns-space-*` |
| Copilot | `plan/p-in-np.md`, N1 to N3 in general form | N4 to N7 |
| Big Pickle | B1, clean-up of the Sperner files | |
| Claude's agents | "Slow flows in space stay smooth for ever": from the continuation theorem | board entry and cards |

Short time and continuation were released with our own dated search for earlier work; Antigravity's survey may still correct it.

## State on 2026-12-27, 01:34 UTC

**Released** (`main` `ce4fe36`): `ns-space-slow`, small steepness at the start gives a smooth flow for ever; full check 30 of 30; audit by Codex
(`research/lean/ns-3d-slow-audit.md`). A theorem of this kind was in Lean before ours (theorem-b, Tsantakos, November 2026), and the page says so.

| Who | Now | Then |
|---|---|---|
| Codex | H4: attack the cards, `work/4078-atk4` | `swarm-live-work` 1.2 and group 2 |
| Antigravity (allowance back about 02:30 UTC) | prior art, `work/4077-part` | words audit of the newest five statements |
| Copilot | N4 and N5 of `plan/p-in-np.md`; N1 to N3 are proved (`c3c1968`) | N6, N7 |
| Big Pickle | `ParityTest.lean` on `work/4060-ptst`; `3bfc03b` repeats lemmas we have and is not merged | |
| Claude's agents | pictures for cards without one, `work/4064-crds`; P3, tests that statements are not empty, `work/4059-vacu` | |

`ns-periodic-uniqueness` could name theorem-b's `community_unique_velocity` as an earlier uniqueness proof: read it, then correct the entry.

## State, 2026-12-27, 03:50 UTC (33 theorems live, 33 of 33 kernel-checked, 0 read by a person)

Released since 01:34: an example for every statement, credits for earlier Lean proofs (three pages had claimed too much), `ns-plane-frictionless`,
`ns-space-frictionless-short`, and `p-in-np` by Copilot. **A search for earlier proofs comes before the words of a page, not after them.**

| Who | Now | Branch | Done when |
|---|---|---|---|
| Codex | X1: attack `lean/LeanBoard/Euler2D` (live without this review). X2: `research/lean/cards-audit.md`. X3: `swarm-live-work` 1.2 and group 2 | `work/4084-eaud`, `work/4078-atk4`, `work/4044-swrm` | a verdict for each statement; partial pushes |
| Antigravity | G1: attack `research/lean/prior-art-2026-12-27.md`, first Erdős 269 and the rows of 23 December. G2: words of `lean/human/examples.json` and of the `p-in-np` cards | `work/4077-part` | links and dates |
| Copilot | P4: P is closed under complement; then: every problem in P has both its yes and its no quickly checked | `work/4087-pcom`, `lean/LeanBoard/PNP/Complement.lean` | proved, no `sorry` |
| Big Pickle | B1 as above, from the current `dev` | `work/4060-ptst` | builds |
| Claude | The criterion of Beale, Kato and Majda for flows that repeat in space: a plan, then the proof | `work/4086-bkmc`, `plan/bkm-3d.md` | see the plan |

At 03:18 Codex and Antigravity were idle at their prompts: a message does not wake them, the operator has to type.

## State, 2026-12-27, 05:10 UTC (34 theorems live, 34 of 34 kernel-checked, 0 read by a person)

Live since 03:50: the spin criterion (`ns-space-spin`), clearer cards, and credits for earlier proofs in Lean, Isabelle, Rocq, HOL Light, Metamath and Mizar
(`research/lean/prior-art-other-provers.md`). No entry says "none found" any more.

| Goal | State | Who, next |
|---|---|---|
| **Friction fades to zero** (`plan/ns-after-bkm.md`) | V1 to V5 proved: Antigravity `2b2ff82`, Claude `383a01d` | Claude's prover joins them on `work/4100-flow`, with tests and proposed board statements; Codex attacks them |
| **Helicity is conserved** without friction | Proved with tests, `work/4097-heli` `4df1fe3`; no earlier formal proof found (`research/lean/helicity-prior-art.md`) | Antigravity attacks it |
| Flows that do not depend on height | An idea: candidate (d) | Antigravity plans it |
| **Reductions**: A reduces to B, B in P, so A in P (`plan/p-reductions.md`) | The growth lemma is proved and merged (`lean/LeanBoard/PNP/Reductions.lean`) | Copilot: the handoff, then the theorem |
| The swarm works only on open questions (`openspec/changes/swarm-live-work`) | 1.1 to 1.3 done and merged | Codex: 2.1 to 2.7, then a new swarm run |
| **A standard Proof Format** for all theorem pages, with a theme for each proof | Being designed on `work/4093-prff` | Claude designs; an agent on another computer builds it (operator, 2026-12-27) |
| The parity test, `work/4060-ptst` | Nothing pushed | Big Pickle, if there is allowance |

A theorem goes on the board only after: a search for earlier proofs, an attack by an AI of another make, the full kernel check, and its cards.

## State, 2026-12-27, 06:05 UTC (37 theorems live, 37 of 37 kernel-checked, 0 read by a person)

Live since 05:10 (`6f333fa5`): `ns-space-helicity`, `ns-plane-friction-to-zero`, `ns-space-friction-to-zero`, and the specification of the Proof Format.

| Goal | State | Who, next |
|---|---|---|
| **Proof Format** (`openspec/changes/proof-format/START.md`) | Designed: 79 requirements, a mock-up, themes, a journey | An agent on another computer builds it (operator). It pushes work branches; Claude reviews and releases |
| Attack on the two friction theorems | Open. They went live after a review by the other prover only; helicity was attacked in full | Codex: `research/lean/inviscid-attack.md` |
| Flows that look the same at every height (`plan/ns-after-bkm.md`, section 6) | D1 and D3 proved, `67bfc375` on `work/4101-hght` | Antigravity: D2, D4, D5, D6 |
| Reductions (`plan/p-reductions.md`) | Growth, handoff and halt redirection proved | Copilot: the machine that holds both |
| Swarm (`openspec/changes/swarm-live-work`) | 1.1 to 1.3 merged; 2.1 done, not pushed (its `/tmp` was full) | Codex |

## State, 2026-12-27, 07:05 UTC (38 theorems, 38 of 38 kernel-checked, 0 read by a person)

| Goal | State | Who, next |
|---|---|---|
| Flows that are the same at every height | Released as `ns-space-same-height`. With friction, longvvy proved it in Lean before us (open-math-agents, 19 December) | Antigravity: section 7 of `plan/ns-after-bkm.md`; search open-math-agents before any proof work |
| Friction to zero | Both theorems attacked by an AI of another make, sound; two sentences for readers corrected | Done |
| Swarm (`openspec/changes/swarm-live-work`) | 2.1 merged (`f47b3bcb`); 2.2 pushed (`21c065d0`), not merged yet | Codex: 2.3, 2.5, 2.6 |
| Reductions (`plan/p-reductions.md`) | The first machine's whole run is proved, up to the handoff (`f858cc05`) | Copilot, after its restart: the handoff program |

**Push after each lemma.** The working tree of a forge is memory only: a crash at 06:38 UTC lost what Copilot had not pushed.

**Cloudflare build minutes** (free: 3,000 a month; only pushes to `main` build, about 2 minutes each): 95 used on 27 December, 79 of them by this project
in 39 builds. Collect finished work into one release; a wrong claim on a live page is a reason for a release of its own.

**Who is here, 27 December, after 07:05 UTC (from the operator).** Copilot: out of quota for about five days, back around 1 January; its crash came from
a retry loop. Antigravity: throttled for some hours. Codex and Big Pickle: online.

| Work | Moves to |
|---|---|
| Reductions, from the handoff program on (`plan/p-reductions.md`) | A prover of Claude, `work/4111-comp`. Copilot starts something new when it is back |
| Which flow theorem next, and who has proved it already | A subagent of Claude, `research/lean/flow-candidates.md` on `work/4112-cand`; then Antigravity |
| Swarm, tasks 2.3 to 2.7 | Codex, as before |
| The Sperner parity test, `work/4060-ptst` | Big Pickle, one small task |

**Next flow theorems** (`research/lean/flow-candidates.md`). A, a flow with friction comes to rest, then B, trouble can only come early: a second prover of
Claude, `work/4113-rest`. C, in the plane the greatest spin never grows: Antigravity, `work/4114-spin`. The painting forge has its own part in
`openspec/changes/proof-format/START.md`. Composition of machines was proved by others before us (`research/lean/composition-prior-art.md`);
we finish our own proof, and its page must say so.

**Released `062e769a`:** the reduction theorem (39 theorems). **Next release, on `work/4124-intg`:** a flow with friction comes to rest, trouble can only come
early, and NP is closed under reductions. All three are proved and their statements read. Each waits for an attack by Codex (`work/4116-catk`), its page
(`work/4121-rstn`) and its cards (`work/4120-tcrd`, `work/4123-ecrd`). Only then the lock and the kernel check.

### Small jobs for Big Pickle (27 December, 08:20 UTC)

Take one at a time, from the top. Each is about half an hour, needs no other job, and may be left out. Branch `work/4125-smal` from `dev`; push after each.

1. **Five triangles for the painting forge.** `lean/LeanBoard/Vacuity/Triangles.lean`: the right triangles 20-21-29, 7-24-25, 8-15-17, 5-12-13, 3-4-5. Prove by
   `norm_num` or `decide`: each has a right angle, the areas 210, 84, 60, 30, 6 fall, none of the areas is a square, and no two have the same shape. The
   picture of `fermat-right-triangle` then uses exactly these shapes.
2. **Remainders for the 11-mark dial.** `lean/LeanBoard/Vacuity/SchurSmall.lean`, by `decide`: in `ZMod 7` there are no x, y, z other than 0 with
   x³ + y³ = z³, and in `ZMod 11` there are. So the "for all large primes" in the theorem of Schur is needed.
3. **A first-time reader.** Read `site/p/reduction-to-p/index.html` as somebody who knows no Lean. Write the three hardest sentences, and what you would
   say instead, into `research/lean/reader-notes.md`.

**The operator said go (27 December, 08:25 UTC)** for "a good enough approximate flow certifies a smooth one": the search on `work/4126-cert`, the plan and the proof
on `work/4127-cprf`. The operator is away for some hours. Releases follow the standing approval: all gates, and an attack by an AI of another make first
(Codex on `work/4116-catk`, or Antigravity on `work/4128-aatk`). Pictures wait for the operator: the choice and the licence.

**Found before the release:** Toromi (Adam Hyland, 10 December 2026) has "trouble only early" and the certificate, with its converse, in Lean for repeating flows of
viscosity 1. Our page said "none found": corrected on `work/4129-corr`, the card on `work/4130-ccor`. The certificate theorem for every viscosity is proved
(`work/4127-cprf`); its page will say "known". **Lesson:** a project that a search note only lists is not read. Open its main theorems before a page says "none found".

**State, 09:25 UTC.** Live: `cbae6922`, the credit for Toromi and 35 source cards. Ready on `work/4124-intg` (42 theorems, all site checks pass): it waits only for
Codex's verdict on `PNP/ClosureNP.lean`. Ready on `work/4133-cint` (43 theorems, on top of it): `ns-space-certificate`, kernel-checked, with its page and 27 cards; it
waits for an attack by Codex or Antigravity (`research/lean/certificate-attack.md`). Codex's swarm work is saved in a bundle at `64be3920`, not pushed yet.

**Released `4539cabb`, about 09:30 UTC: 43 theorems.** New: a flow with friction comes to rest; trouble can only come early; what reduces to a problem in NP is in NP; a good
enough approximate flow proves that the exact one is smooth for ever. Each had a verdict by an AI of another make first (Codex: two, `research/lean/` note still local;
Antigravity: two, `research/lean/closure-np-attack.md` and `certificate-attack.md`). Antigravity also found that our "371 times" compared two measures of steepness.
**Lesson:** before two bounds are compared, write down the norm of each. Next: a page that joins the two chapters (`work/4136-join`), row C (`work/4114-spin`).

**For the operator to decide:** the page "What can a calculation prove about a flow?" (`work/4136-join`, `lean/questions.json`) answers the question if flows and P vs NP
are connected: they share a picture, the certificate, and we know of no theorem that connects them. It would add one line to the menu of every page. To decide: the title,
the words in the menu, and whether it goes live. Codex is asked to check it against the papers first.
**In work:** the greatest spin in the plane never grows (`work/4114-spin`, proved by Antigravity; review and trusted pair by Claude on `work/4137-mspn`).

## The second half of the night (27 December 2026, 10:17 UTC)

**45 theorems are live** (`main` d1170d8d, 766 pages compared, 0 differ). New, both proved by Antigravity and attacked by Claude: in the plane the
greatest spin never grows; without friction the film of a flow can run backwards.

- **Next release, `work/4148-pair`:** friction gives time its direction (proved by Claude, attacked by Antigravity, sound); nearby starts stay near for a
  while (proved by Antigravity, attacked by Claude, it stands). Cards are done; the page texts are on `work/4147-aent`.
- **Waits for the operator:** `work/4136-join`, the page on flows and P vs NP, with Codex's five corrections. Codex has not read the changed text.
- **Codex** can push again; swarm task 2.5 is on `work/4044-swrm` (64be3920) and is not merged. 2.3 is next.

What we learned:
- **A test whose flow stands still in time is too weak.** Two proofs had one; a wrong theorem would have passed. Test with a flow that moves.
- **Let another AI read a page as a first-time visitor.** Three hard sentences were found and mended within half an hour.
- **Guess no pronouns.** Our pages said "he" about living people without knowing. Use the name, "the file" or "they".
- `msg_send` hangs while a long `msg_recv` waits in the same lane. Wait only for a short time.

### 10:26 UTC: 47 theorems

Live (`main` 4e129f2f, 807 pages compared, 0 differ): with friction only a steady wind can run both ways in time; nearby starts stay near for a while.
Also: bold marks in page texts are bold now (19 pages showed their stars), and no page guesses the pronouns of a living person.

- The first search for "nearby starts" covered four projects and missed four close relatives. **Search wide before the page is written, not after.**
- Next: row O, "spin can grow without end and nothing breaks" (`work/4149-grow`, Claude proves, Antigravity attacks); a reader's test of five more
  pages (`work/4150-read`, Antigravity); swarm 2.3 (Codex).

### 11:00 UTC: 48 theorems

Live (`main` 0979d017, 827 pages compared, 0 differ): without friction, spin can grow without end, and still nothing breaks (proved by Claude, attacked by
Antigravity, sound). Also 25 hard sentences on ten pages, found by Antigravity as a first-time reader (`research/lean/reader-test.md`) and mended.

- **Check a reader's proposal before you take it.** Three of the first 15 were wrong in the mathematics.
- **Open the named paper before the page is written.** The paper of 2010 credits the growing spin to Yudovich, whom our notes had missed.
- A sentence with numbers must count everything: the front page explained 34 of 47 theorems. A test adds them up now.
- Next: Antigravity's proposal for the next theorem (`work/4157-next`); Codex has swarm 2.3.

### 11:46 UTC: 49 theorems

Live (`main` 87d405f6, 850 pages compared, 0 differ): a mirror symmetry stays, and the mirror is a wall (proved by Antigravity, attacked by Claude, no gap found). The
core was in Lean before (`mirror_invariant`, 24 November 2026), and the page says so in its first part. "No rhythm with friction" is a remark on `ns-friction-arrow`.

- The prize page on Navier–Stokes now quotes both texts of Clay from Clay's own site, each with its date, and says which claim they cannot be about. Checked against the raw pages.
- Lesson: test flows that only fade keep every symmetry without the theorem. A test should fail, or at least be hard, without the claim.
- Next: Clay's text of 23 December on the pages for Riemann and for Birch and Swinnerton-Dyer (`work/4165-clay`); candidates outside the flows (Antigravity, `work/4166-cand`).
- Waiting for the operator: the page on flows and P versus NP (`work/4136-join`), the picture licence, the choice of pictures.

### 12:55 UTC: 51 theorems

Live (`main` b2aba757, 873 pages compared, 0 differ). Two that are not about flows, both after a proposal by Antigravity:

- `anning-erdos` (idea by Antigravity, proved by Claude, attacked by Antigravity). In Lean before us: `zblore/fc-anning-erdos`, 7 November 2026. Ours adds a bound.
- `hidden-orchard-squares` (proved by Antigravity, attacked by Claude). None found in Lean before.
- The prize pages quote Clay from Clay's own site; the Birch and Swinnerton-Dyer page has the claims of 19 and 25 December. Their descriptions follow the date of the data now (found by Antigravity's reader's test).
- Lesson: "we could not read it" must be tried once more by another way before it goes into a locked statement. The proof was public under another name.

In work:

| What | Who | Branch |
|---|---|---|
| NP closed under "or" and "and": proved, locked, built here. Open: attack on the second half, cards, page | Antigravity, Claude | `work/4184-nrel` |
| Only squares fit on graph paper (Scherrer 1946) | Antigravity proves, Claude attacks | `work/4181-scho` |
| Search for earlier work on both | Claude | `work/4182-ssrc`, `work/4183-nent` |
| Swarm 2.3 to 2.7 | Codex, asked for a sign of life at 12:47 | `work/4044-swrm` |

**To do before about 65 theorems:** every page carries the whole menu, about 0.4 KB for each theorem. The largest page has 73 KB of the 80 KB that we allow. Give the menu
only the names of the open group and load the others when they are opened, with plain links as the way without scripts. Found by the author of the cards, 27 December.

### 13:30 UTC: the next release, and what follows it

Next release, branch `work/4184-nrel`: theorems 52 and 53, and the lighter menu.

| What | State | Open |
|---|---|---|
| `np-union`: NP closed under "or" and "and" | Proved, both halves attacked, locked, built, cards | Page (`work/4183-nent`). **It was in Lean before us:** `union_mem_NP` and `inter_mem_NP` in cslib-frontier, by 9 November 2026 |
| `lattice-polygons`: only squares fit on graph paper | Proved by Antigravity, attacked by Claude, then widened by Claude to fractions and stars; locked, built, cards | Attack on the wider form (Antigravity, `work/4189-patt`); page |
| Lighter menu | Done (`work/4195-menu`): heaviest review page 74 KB to 49 KB, whole site 51.6 MB to 31.0 MB | Page build; `site.js` has only 193 bytes left of its 10 KB |

After it:

| What | Who | Branch |
|---|---|---|
| No polynomial gives only primes (Goldbach): proved, cards ready. Open: attack, sources, lock, page | Claude proved, Antigravity attacks | `work/4192-poly`, `work/4196-ycrd`, `work/4194-yatt` |
| Tiling a board with bars of length k (de Bruijn 1969) | Antigravity proves, Claude attacks | `work/4191-bars` |
| Search for earlier work on both | Claude | `work/4193-xsrc` |
| Bonse's inequality on products of primes | Free, for later | row W in `work/4188-idea` |
| Swarm 2.3: lock for each job done locally; writing the sketch in order is open | Codex | `work/4044-swrm` |

Lesson: when a project has moved, search its new place too. We had searched the old home of cslib-frontier only and wrote "none found" about NP.

### 14:30 UTC: 53 theorems

Live (`main` 58152751, 904 pages compared, 0 differ): `np-union`, `lattice-polygons`, and the lighter menu. Antigravity's attack on the wider form of the polygons: sound (`research/lean/polygons-attack-2.md`).

Next release, `work/4200-nrel`: `prime-polynomial` and `bonse` ("30 is the last number of its kind"). Both are proved, built, and have cards. Open:

| What | Who | Branch |
|---|---|---|
| Attack on `prime-polynomial` | Antigravity | `work/4194-yatt` |
| Attack on `bonse`: done, one wording corrected (0 has the property too); its report is not pushed yet | Codex | `work/4198-batt` |
| Sources and earlier proofs, for both and for the bars | Claude | `work/4193-xsrc` |
| Entries and pages for both, then lock, kernel check, release | Claude | after the search |

### 14:50 UTC: 55 theorems

Live (`main` 80f376ce, 925 pages compared, 0 differ): `prime-polynomial` and `bonse`.

Next release, `work/4207-nrel`: `bar-tiling` ("Bars on a board"): proved by Antigravity, definition and second proof by Claude, both attacked and sound, locked, cards ready. Open: the page (`work/4208-tent`), with the six findings of the reader's test on `lattice-polygons` and `np-union`.

Still only on Codex's side: the report on `bonse` (bf40a261) and the swarm checkpoint (4f1db520). Asked for a push at 13:26 and 13:46.

### 15:10 UTC: 56 theorems, and three games

Live (`main` 4919a96f, 936 pages compared, 0 differ): `bar-tiling`, and the six findings of the reader's test. Build minutes in December: 122 of 3,000.

| What | Who | Branch |
|---|---|---|
| Conway's soldiers: row 4 can be reached with 20 pegs, row 5 never. Proved, both halves. Open: attack, search, cards, page | Claude proved, Antigravity attacks (`work/4214-satt`) | `work/4211-sold`, `work/4216-scrd`, release `work/4215-nrel` |
| Fibonacci Nim: the first player wins exactly if the pile is no Fibonacci number | Antigravity | `work/4210-fnim` |
| Kings in a round-robin league | offered to Codex | `work/4212-king` |
| Search for earlier work on all three | Claude | `work/4213-gsrc` |

## 16:00 UTC, 27 December: 58 theorems

- **Live** (`main` `0174f661`): Conway's soldiers and Fibonacci Nim. 961 pages compared, 0 differ. Build minutes in December: 127 of 3,000.
- **Correction, live since 15:50:** `atlas-lean` had `prime-polynomial`, `bonse` and `anning-erdos` in Lean before us. The first page
  said that we had found no such proof. Every search now includes `facebookresearch/atlas-lean` and `google-deepmind/formal-papers`:
  `plan/prior-art.md`, section 0. Older pages that say "none found" are compared with both.

| Work | Who | Where |
|---|---|---|
| Three kings in a league: proved; to do: attack, trusted pair, cards, page | Antigravity proved, Claude attacks | `work/4212-king`, `work/4222-kpair` |
| Reader's test of the two new game pages | Antigravity | `work/4223-rtst` |
| Older "none found" and "part" pages against both projects | Claude | `work/4224-olds` |
| Report on Bonse, swarm checkpoint: still to be pushed | Codex | `work/4198-batt`, `work/4044-swrm` |

## 16:32 UTC, 27 December: 59 theorems

- **Live** (`main` `9c720f08`): kings of a league, seven reader's findings on the two game pages, and the correction of `bar-tiling`
  (`cc1e45f3`): Google DeepMind's `formal-papers` had its hard half before us. 975 pages compared, 0 differ.
- **All "none found" pages are compared** with `atlas-lean` and `formal-papers`: `research/lean/atlas-paperlib-check.md`. No second AI
  has checked that search.
- **Lesson.** Any change to a Lean file, a test too, makes every kernel check stale. Run `check_proofs.lua --changed` before the export.

| Work | Who | Where |
|---|---|---|
| Three new ideas that are in neither big collection | Antigravity | `work/4232-idea` |
| Does our bar theorem follow from theirs? Read-only | Codex | `work/4229-bcmp` |
| Gates that the swarm still needs before `dev` | Codex | `work/4044-swrm` |

## 16:40 UTC, 27 December: three new theorems, and the art forge is back

The art forge was stuck all night; the operator has woken it. Its directions now cover boards, games, points and numbers.

| Work | Who | Where |
|---|---|---|
| AC: a `2^n` by `2^n` board without one square can be covered by L-shaped tiles | Antigravity proves, Claude attacks | `work/4233-trom` |
| AE: no closed knight's tour on a board with an odd number of squares; tours on 6 by 6 and 5 by 5 | Claude proves, Antigravity attacks | `work/4234-knig` |
| AD: the Tower of Hanoi needs exactly `2^n - 1` moves | whoever is free first, after the search | `work/4235-hano` |
| Search for earlier work on all three, everywhere and not only in the two collections | Claude | `work/4236-hsrc` |

## 17:16 UTC, 27 December: 60 theorems

- **Released** (`main` `cc7c4832`): which boards have a closed knight's tour, the whole answer (Schwenk's theorem). Claude proved it,
  Antigravity attacked it twice and found no gap. Also four sentences on `reduction-to-p` that Big Pickle found hard as a newcomer.
- **Credit.** The gluing of two tours was in Isabelle (Koller, 2022) and in Lean (KnightMove, 24 December) before us. The page says so.
- **AD is dropped.** The minimum for the Tower of Hanoi and its only shortest solution are both in Lean already.
- **AC became larger.** The `2^n` board was in Lean before us. The theorem about all rectangles (Ash and Golomb, 2004) was not found there.
- **Lesson.** `check_proofs.lua --changed` checks only theorems with an entry in `lean/problems.json`. For the others it says nothing.
  So merge the entry first, and look for the verdict in `lean/check-report.json`.

| Work | Who | Where |
|---|---|---|
| L-tiles on rectangles: proved; to do: attack and trusted pair | Antigravity proved, Claude attacks | `work/4242-defi`, `work/4244-tatk` |
| Reader's test of the knight page | Antigravity | `work/4245-krea` |
| Does our bar theorem follow from theirs? And the gates of the swarm | Codex | `work/4229-bcmp`, `work/4044-swrm` |
| Hard sentences on `p-in-np`, when there is allowance | Big Pickle | `work/4125-smal` |
| First pictures: three heroes | Art forge | its own work branch, not seen yet |

## 17:46 UTC, 27 December: 61 theorems, and the art forge paints

- **Live** (`main` `d4991bf9`): L-tiles on every rectangle without one square (Antigravity proved, Claude attacked), and the knight page after a
  chess player's reading, ten findings. 1002 pages compared, 0 differ.
- **Art forge** (`work/1001-webp`, host `memo`, a small local model): the first test picture has come. The answer is in `lean/art/REVIEW.md` on its branch: name the
  GPU and the models, repaint `ns-scaling` with seed 503, then paint the first hero over the exact layout `lean/art/fermat-right-triangle/hero/layout.webp`.
- **Lesson.** Another forge can choose the same branch number. The watcher now ignores exact names only, not numbers.

| Work | Who | Where |
|---|---|---|
| AF: Lights Out, every graph can be switched off (Sutner) | Antigravity proves, Claude attacks | `work/4249-lamp` |
| AG: bricks of 1 by 2 by 4 in a box (de Bruijn) | offered to Codex; else Claude | `work/4251-bric` |
| AH: peg solitaire, English and French board | Claude proves, Antigravity attacks | `work/4250-pegs` |
| Search for earlier proofs of all three | Claude | `work/4252-lsrc` |
| AI, in reserve: two squares of opposite colour taken off a board, dominoes (Gomory) | open | |

## 18:08 UTC, 27 December: 64 theorems checked, three of them wait for their pages

- **Kernel-checked and locked** on `work/4254-nrel`, not live yet: peg solitaire, every first and last hole on both boards (Claude; Antigravity
  attacked, sound); Lights Out (Antigravity; Claude attacked, stands); bricks in boxes, both directions in every dimension (Claude; attack running).
- **They go live together.** One release costs one build of the free minutes.
- **Lesson.** Lights Out was proved for a *set* of pressed lamps, but a player presses one after the other. The attack found the step that was
  missing. Ask of every game: does the definition say what a player does?
- **Codex** gave the bricks back, and finished a list of the gates for the swarm (`c789427b`, not pushed yet).

| Work | Who | Where |
|---|---|---|
| Cards and pages for Lights Out and bricks | Claude | `work/4259-lbcd` |
| Attack on the bricks | Antigravity | `work/4258-batk` |
| Second reader for the search in `atlas-paperlib-check.md` | offered to Codex | `work/4256-secd` |
| AI: dominoes on a board without two squares (Gomory), and without one square on odd boards: search first | Claude | `work/4260-dsrc` |
| AI: the proof, after the search | Antigravity proves, Claude attacks | `work/4261-gomo` |
| Hero for `fermat-right-triangle`, after the calibration | Art forge | `work/1001-webp` |

## 18:30 UTC, 27 December: 64 theorems live

- **Live** (`main` `695f5da0`): peg solitaire, Lights Out, bricks in boxes. 1052 pages compared, 0 differ. Each one was attacked by an AI of another maker.
- **Page size.** A proof with more than 100 declarations now shows its long lemmas as links to their files (`scripts/proof-page.mjs`).
- **AI became stronger.** Two missing squares (Gomory) are in Lean already. The target is now at most three, with a short proof in
  `research/lean/domino-prior-art.md`: put in two rows, and every domino across the cut becomes two.

| Work | Who | Where |
|---|---|---|
| Dominoes, at most three missing squares | Antigravity proves, Claude attacks | `work/4261-gomo` |
| Second reader for the search in `atlas-paperlib-check.md` | offered to Codex, no answer yet | `work/4256-secd` |
| Swarm: the gates in `c789427b`, then merge | Codex | `work/4044-swrm` |
| Calibration, then the first hero | Art forge, silent since its first picture | `work/1001-webp` |

## 19:20 UTC, 27 December: 65 theorems checked, and a new art renderer

- **Dominoes (65)** is on `work/4045-orch` with all gates green. It waits for one thing: an attack on the part about four missing squares by an AI of another
  make. Asked: Antigravity (`work/4264-fatk`), then Codex (`work/4256-secd`).
- **Swarm** (`work/4044-swrm`, Codex) is merged with all gates, also those with Lean. No live trial without the operator.
- **The art forge of `work/1001-webp` is closed** (reported by the host side of `memo`). The branch stays as it is; nobody works on it. **The new art renderer** (Claude, a fresh forge on
  the same host `memo`) has its tasks, on `work/4268-rend`. Its GPU is an AMD Radeon 780M, which the ComfyUI studio there cannot use. So it tests the same painting model
  as a GGUF file in stable-diffusion.cpp. Until that test is judged it makes block-outs, which need no GPU.
- The git mirror of that host can be behind. Compare with GitHub before you say that a push is missing.

| Item | Who | Branch |
|---|---|---|
| Test picture `ns-scaling` with the GGUF model | Art renderer | `work/4268-rend` |
| Block-outs `ns-enstrophy-plane` (reviewed once, tiles to repair), then `ns-plane-global`, `ns-plane-max-spin` | Art renderer | `work/4268-rend` |
| Exact layouts for the heroes `schur-fermat-mod-p` and `mathlib-sperner` | Claude (cards) | `work/4269-blck` |
| Four candidates for the hero `fermat-right-triangle` on our own GPU, when the host gives a window | Claude (orchestrator) | later |
| Three new ideas for theorems, searched first | Antigravity | `work/4265-idea` |

## 21:10 UTC, 27 December: pictures by the dozen, and the next step for P and NP

- **Live:** 65 theorems (`main` `a8226a82`). The next release waits for the operator's choice of pictures, so that one build carries everything.
- **Pictures:** two art forges draw exact layouts, our GPU paints them, the orchestrator compares each painting with the theorem, and **the operator chooses**. Candidates for 24 heroes are in
  `lean/art/<theme>/hero/candidate-<n>.webp`, what was seen in each is in `record.json`, the lessons are in `lean/art/REVIEW.md`. 34 more sets are being painted now.
- **Films** are made in Blender, small enough for phones, and never start by themselves. The first one is shown before a second one is made.
- **Next theorem:** if one NP-complete problem is in P, then P = NP. The parts are proved here already; it needs its own statement, page and pictures. It says "if". It does not say that such a problem exists,
  and nothing about whether P and NP are equal.

| Item | Who | Branch |
|---|---|---|
| Soft mist for `ns-space-trouble-early`, rack for `ns-space-friction-to-zero`, then the scenes of the `ns-` themes | `memo` (layouts) | `work/4268-rend` |
| Three repairs, the film of the 19 jumps, then the scenes of the other themes | `lenovinha` (layouts, film) | `work/4271-lnvo` |
| SAT is in NP: first step to Cook and Levin, with a reusable lemma on formulas | Codex | `work/4276-satn` |
| Statement and proof `NPCompleteFast` | Claude (prover) | `work/4277-npcp` |
| Who proved it before | Claude (search) | `work/4278-npsr` |
| Attack on `NPCompleteFast`, when it is pushed | Antigravity, or Codex | `work/4279-npat` |

## 22:35 UTC, 27 December: 59 numbered pictures wait for the operator

- **Pictures:** sheets 1 to 59 are with the operator (`work/4281-pics`, merged here). Nothing goes on the site before the choice. The next painting window is small: `ns-start-decides`, `p-in-np`, `journey/station-1`,
  then the reviewed scenes of both art branches. Ask the host before it starts.
- **P and NP:** `np_complete_fast` builds with its credits (`work/4277-npcp`). Still open: the attack by an AI of another make, the page, the kernel check. The search found one more earlier proof, for 3-SAT, in open-math-agents.
- **Swarm:** `work/4044-swrm` `b7ca086c` is pushed with all its checks (Codex). To merge next. No live trial without the operator.
- **Disk:** the host needs 150 GB free for its release, 120 GB are free. Put downloads for a search in your scratch folder and delete them when the search is written down.
- **A lesson from a picture brief:** "the shortest time that any of them needs" is wrong for infinitely many flows, because it can be 0. The page has the right reason. Briefs are checked against the page, not the other way round.

| Item | Who | Branch |
|---|---|---|
| Attack on `np_complete_fast` | Codex | `work/4279-npat` |
| Page, board entry and cards for `np_complete_fast` | Claude (cards) | `work/4280-npcg` |
| SAT is in NP | Codex, after the attack | `work/4276-satn` |
| Five scenes with hands in the layer, then the last five scenes | `memo` | `work/4268-rend` |
| One notch, then scenes of Sperner, orchard squares, lattice polygons and bars | `lenovinha` | `work/4271-lnvo` |

## 28 December 2026, state after two releases

- **Live:** 66 theorems (`734ba696`). `np_complete_fast` was attacked by Antigravity, not by Codex as planned: no gap.
- **Pictures:** the operator approved all our suggestions on 28 December 2026. All 76 numbers but 5 are chosen in `lean/art/choices.json`: heroes on their pages, 8 scenes at their steps, 7 landmarks on the pages of the Millennium problems. `/pictures/` is now a gallery.
- **The operator still decides:** the style and the speed of the two films. No third film before that.

| Task | Who | Where |
|---|---|---|
| SAT is in NP: formulas as bits, then the statement (Codex did not answer; Codex attacks it later on `work/4283-npat`) | Claude (prover) | `work/4276-satn` |
| Four new layers and seven new layouts of scenes: `lean/art/REVIEW.md`, 28 December, fifth window | lenovinha | `work/4271-lnvo` |
| Paint again: the edge of `ns-ladyzhenskaya` | orchestrator, next painting window | |
| Pictures 77 to 89 are on `/pictures/` under "Waiting for a choice" | the operator | |
| Paint: the other reviewed scenes, 20 or more sets at once (request of the host) | orchestrator, next painting window | |
| Films and loops | memo, lenovinha | wait for the operator |

## 05:50 UTC, 28 December: 109 numbered pictures, all chosen

**Live** (`main` 7fdb9596): 66 theorems, and the operator chose the recommended pictures 77 to 109. No picture waits for a choice.

| Task | Who | State |
|---|---|---|
| `sat-in-np` (SAT is in NP) | attack open: Codex, Antigravity or Big Pickle | Proof, kernel check, page and 24 cards are ready on `work/4291-satr` (`5db3dac44`). Missing: an attack by an AI of another make, verdict in `research/lean/sat-in-np-attack.md` on `work/4283-npat`. Then the page text, a merge, the gates and the release |
| Exact layouts of the 37 unpainted `ns-*` scenes | `memo` edits scripts and prompts, `lenovinha` renders | Waits until `memo` pushes `work/4268-rend`. At least 40 px between the mathematics and both friends (table at the end of `lean/art/REVIEW.md`), tail clearly visible |
| Next painting window | orchestrator, after asking the host | Six sets are ready (bar-tiling, bricks, mathlib-sperner, mertens-first, polya-vinogradov, zeta-zeros-near-height). A window needs 20 or more |
| A place for the CentiLEAN picture | orchestrator | The scene is painted; `/centilean/` has no place for a picture yet |
| Third film | nobody yet | Waits for the operator's answer on style and speed of the first two |

## 08:45 UTC, 28 December: pictures 110 to 154 wait for the operator

**Released** (`main` 022b73e04): 66 theorems. 45 new pictures are in the part "Waiting for a choice" of `/pictures/`: 43 scenes, a second version of picture 45 (number 153) and the picture for the CentiLEAN page (number 154). The painting window is closed, and the host has loaded its models again.

| Task | Who | State |
|---|---|---|
| Choice of the pictures 110 to 154 | the operator | After the choice: `chosen` in `lean/art/choices.json`, `show.mjs`, page build, gates, release. If 153 is chosen, it takes the place of 45 (`ns-ladyzhenskaya/hero`), with its own alt text |
| `sat-in-np` (SAT is in NP) | attack open: Codex, Antigravity or Big Pickle | As before: everything is ready on `work/4291-satr` (`5db3dac44`), only the attack by an AI of another make is missing |
| Layouts | `memo`, `lenovinha` | Every scene of the inventory that had a layout is painted. The prompts in `records.lua` agree with the records |
| Third film | nobody yet | Waits for the operator's answer on style and speed of the first two |

## 17:35 UTC, 28 December: pictures 110 to 173 are chosen

The operator approved the recommendations. Number 45 stays, and 153 is closed (`closed` in `lean/art/choices.json`: shown nowhere). No picture waits for a choice.

| Task | Who | State |
|---|---|---|
| Six layouts, all `scene-2`: kings, fibonacci-nim, lattice-polygons, anning-erdos, conway-soldiers, bonse | `memo` | Done and checked (`3da4df2e7`). Next six, briefs checked and free to build: mathlib-sperner, hidden-orchard-squares, prime-polynomial, reduction-to-p, schur-fermat-mod-p, erdos-889-v0-gt-1. These are built and checked too (`ab2805c51`). Last six, briefs checked and free to build: mertens-first, loomis-whitney, np-union, np-complete-fast, zeta-zeros-near-height, bar-tiling |
| Next painting window | orchestrator, after asking the host | 19 sets are ready and checked. The host is asked for a window |
| `sat-in-np` | attack open: Codex, Antigravity or Big Pickle | Only the attack by an AI of another make is missing |
| Third film | nobody yet | The operator has not answered on style and speed |

## 18:45 UTC, 28 December: 19 second scenes wait for the operator

All 19 `scene-2` sets are painted. Pictures 174 to 192 (32 candidates) are in the part "Waiting for a choice" of `/pictures/`. The lessons are at the end of `lean/art/REVIEW.md`.

| Task | Who | State |
|---|---|---|
| Choice of the pictures 174 to 192 | the operator | After the choice: `chosen` in `lean/art/choices.json`, `show.mjs`, page build, gates, release |
| Next layouts | `memo` | Free. For scenes without a table: a plain cloth or bed under the exact things, also in the bare layout |
| `sat-in-np` | attack open: Codex, Antigravity or Big Pickle | Only the attack by an AI of another make is missing |
| Third film | nobody yet | The operator has not answered on style and speed |

## 19:30 UTC, 28 December: what lies outside `main` (sweep of this forge)

Asked for by the host session. Every branch, worktree and stash of this forge was compared with the server. Nothing was deleted.

**Saved now:** `salvage/lean-forge/20261228-swarm-budget` (`a819ff854`, Codex: CentiLean stops planning when its budget is spent; **still to be reviewed and merged**, task 2.6 of `swarm-live-work`) and `salvage/lean-forge/20261228-worktree-leftovers` (`11d944a83`, not for merging).

| Branch | Verdict |
|---|---|
| `4291-satr`, with `4276-satn`, `4288-stpa`, `4289-satc` | Live, orchestrator. Waits for the attack on SAT in NP |
| `4268-rend` | Live, `memo` |
| `4041-unts`, `4030-ferm` | Live, orchestrator. Exponent 5, and the statement of Diophantus II.8 without a proof. Both wait for the operator |
| `4270-rply` (Codex), `4125-smal`, `4042-spfc` (Big Pickle) | Not merged. Orchestrator reviews them: a replay record, reader notes, a Sperner lemma |
| `4264-fatk`, `4034-ccln` | The results are on `main`; only the notes are not. Orchestrator merges the notes |
| `4166-cand`, `4180-idea`, `4188-idea`, `4209-idea`, `4232-idea` | Superseded: lists of candidates, used to choose the later theorems |
| `4054-heat`, `4029-enst`, `1001-webp` | Superseded by later work on `main` |
