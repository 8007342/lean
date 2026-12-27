# Plan: one page on flows and P vs NP

- **Date:** 27 December 2026, by an AI agent (Claude). **Branch:** `work/4136-join`. Asked by the operator: are the two questions connected?
- **Page:** "What can a calculation prove about a flow?", for a reader who sees this site for the first time.
- No new theorem, no claim of a first, nothing that hints at an answer to either prize problem.

## 1. The answer

We know of no theorem that connects the two prize questions. There is an analogy between two kinds of certificate. The page shows how far it goes.

| Point | What we can say | Where it stands |
|---|---|---|
| The bridge | Finding a good approximate flow may be hard. Testing one inequality for it is a finite calculation, once the four numbers are bounded | `ns-space-certificate`, `Certificate/Example.lean` |
| Limit 1 | Nothing bounds the length of a certificate by the length of the start | by hand: at strength 10 the inequality of our statement needs a squared distance below about 10^(-33 900) |
| Limit 2 | Nothing shows that the test is fast. We have no general program for it | — |
| Limit 3 | Ours has no converse: some flow may last with no certificate of our kind. Toromi's has one, and a search that finds it, without a limit on the time that we saw | `research/lean/certificate-prior-art.md` |
| Limit 4 | A problem in NP is about finite strings. A start of a flow must first be written as one | `p-in-np` |
| Limit 5 | If every start lasts, the answer is yes for every allowed start. To test if an input is an allowed start can still cost time. This implies nothing for P = NP. Hardness of finding certificates says nothing about P and NP by itself either | an argument, not a theorem |

The number in limit 1: with G = 2πa, H = 4π²a, T = 3a²/4 and ν = 1, the exponent is (8πa + 8π²a + 1) · 3a²/4, about 78 140 for a = 10. The finer form of
`plan/certificate.md` needs far less, about 7 · 10⁻¹¹ for the same strength.

## 2. Flows that carry a computation: a correction to the brief

The brief said that none of these flows is on our repeating box with friction. **That is not right.** We read the theorems in the TeX sources on 27 December 2026.

| Paper | Space | Friction | What computes |
|---|---|---|---|
| Cardona, Miranda, Peralta-Salas, Presas, [arXiv 2012.12828](https://arxiv.org/abs/2012.12828), PNAS 2021 | the 3-sphere, with distances made for it | none | a steady flow; any computation |
| Cardona, Miranda, Peralta-Salas, [arXiv 2104.04356](https://arxiv.org/abs/2104.04356), IMRN 2021 | a closed space of very high dimension (up to about 10³⁵) | none | the flow itself, as it changes in time; any computation |
| the same three, [arXiv 2111.03559](https://arxiv.org/abs/2111.03559), J. Math. Pures Appl. 2023 | ordinary space, with infinite energy | none | a steady flow; any computation |
| the same paper, Theorem on the flat torus | **the repeating box** | none | a steady flow; machines with a fixed amount of memory |
| the same paper, last remark of that section | **the repeating box** | **yes** | a flow that keeps its shape and fades; machines with a fixed amount of memory. In this construction, more memory comes with a stronger start; it is not shown that this is needed in general |
| Dyhr, González-Prieto, Miranda, Peralta-Salas, [arXiv 2507.07696](https://arxiv.org/abs/2507.07696), PNAS Nexus 2026 | certain closed curved spaces, with distances changed for it | yes | a steady flow; any computation |

- **"Computes" means:** the start of a particle, or of the flow, encodes an input. Whether a certain region is ever reached encodes whether the computation gives a certain
  result. Nothing is said about speed, neither fast nor slow.
- In all but the second, the path of one small particle does the computing, and not the velocity field.
- What we found nowhere is a flow that does **any** computation on the flat repeating box with friction.
- The fading flows of the fifth row are exact and smooth for ever. So a flow can carry a computation, and its question of lasting is still easy. This is the best argument on
  the page against a quick link.
- We read statements and that remark, and not the proofs.

**Search for a theorem that links the two problems:** web and arXiv, 27 December 2026, three searches. None found. One preprint (arXiv 1902.07265) claims to solve
both problems, in separate parts; we did not read it and do not name it on the page. Not searched: MathSciNet, zbMATH, books.

## 3. Where the page lives

Not in `lean/programme.json`: the pages from there are menu items of the Millennium group, with the fixed parts "claimed", "accepted" and "plan". A page that
answers a question would look like an eighth prize problem.

- **Words:** `lean/questions.json`, one entry for each page: `id`, `title`, `menu`, `lead`, `sections` (title, paragraphs, list, table) and `sources`.
- **Address:** `/questions/<id>/`, here `/questions/flows-and-calculation/`.
- **Generator:** a new file `scripts/site-questions.mjs`, about 30 lines, for all pages of this kind. It makes links from `[words](address)`.
- **In the old files:** `scripts/build-pages.mjs` needs the import, the addresses in `pages` and `questions`, one line that writes the pages, and `site/questions` in `GENERATED`.
  `scripts/site-lib.mjs` needs one line for the menu. `scripts/claims.test.mjs` gets the new file in its list.
- **Cost:** the menu stands on every page, so all pages change by one line at the next build. Without the menu line only the new page appears.

This is a small change: nothing that exists is drawn in another way.

## 4. Before it goes live

1. Done on 27 December 2026: Codex (OpenAI) read the page against the papers. All six rows are right, five changes in the words. See `research/lean/join-attack.md`.
2. The operator decides on the title, the menu words and whether the page goes live.
3. Later: a picture, and a link from `ns-space-certificate` and `p-in-np` to the page.
