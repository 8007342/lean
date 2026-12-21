# Pictures for the finished proofs: a brief for the art helpers

Status: 2026-12-21, by the coordinator, on the operator's request: the small SVG drawings are not good enough for the
finished proofs. We want rendered pictures in the style of macron.dev. Helpers make candidates; **the operator chooses.**

## 1. Read first

1. The canon: `assets/Tlatoāni + Mācron cannon guidelines.md` in <https://github.com/8007342/macron.dev>. All of it. Its
   checklists (sections 45 to 47) are the test for every picture.
2. The style to match: `Quote Anchors Hold.png`, `Ranitas Quiet Pond.png` and `Understand Movement.png` in the same `assets/`.
   The site's catalogue (`public/art/catalog.json`) lists no fault for these three. For most of the others it does: do not copy
   purple skin, big headdresses, regalia, or realistic skin.
3. Its tools and workflows, if you have the studio: `art/tools/` and `art/workflows/` (a block-out, then an image edit).

**Look:** warm modern cartoon, rounded forms, clean lines, soft shadows, greenhouse or workshop light, wood, paper,
terracotta, Tillandsias. Tlatoāni is a pink axolotl with one tail and a cream and teal tunic, without a crown. Mācron is a
toy-sized cream robot with a dark screen face, cyan eyes and one antenna orb.

## 2. The pictures

"Must be true" is mathematics. A beautiful picture that breaks it is refused, so count before you hand it in.

| Problem | Scene | Must be true | Helper |
|---|---|---|---|
| `erdos-1084-easy-upper-d2` | Seven equal round terracotta pots pushed together on a workbench, seen from a little above. Mācron tries to squeeze in one more beside the middle pot. Tlatoāni already sees that it cannot fit | Exactly **six** pots round the middle one, all the same size, each touching the middle one; Mācron's extra pot has no room | yoga |
| `erdos-835` | Mācrons tie coloured ribbons to seed trays. Trays that are nearly the same must get different colours. One Mācron holds the last tray, and no ribbon colour is left for it. Tlatoāni counts, puzzled | Every tray holds the **same number** of seeds; exactly one tray has no ribbon | yoga |
| `centilean` (page) | Both friends sit on the **same** side of a chessboard. On the other side there is only soft fog, no player | Nobody in the fog: we play against what we do not know, not against someone | yoga |
| `erdos-889-v0-gt-1` | Mācron walks along stepping stones with a basket and picks up seeds of new kinds. One stone holds two new kinds at once, to its delight | Exactly **one** stone with **two** different seeds; the other stones have one or none | yolanda |
| `erdos-269-infinite` | A row of open crates into the distance, each big enough to hold all the crates before it. Beside each crate a drop of light. Tlatoāni watches the drops gather in a glass jar | Crates only grow; drops only shrink; the row does not end | yolanda |
| `example-exists-prime-ge` | A path of stones towards the horizon at dusk. A few stones glow. However far Mācron runs, one more glows ahead | The path does not end, and at least one glowing stone is ahead of Mācron | yolanda |

You may improve a scene if "must be true" still holds. Say what you changed.

## 3. Rules for every picture

- **No text, digits, formulas or logos** in the picture. The page adds the words.
- At most five Mācrons. No other characters, no real people, no characters from games or films.
- Main subject in the middle 60 %, because the page crops it to a square on small cards. Readable at 320 px wide.
- It must work on a white and on a dark page: a full scene with its own background, no transparency.
- Local models only, with a licence that allows publishing. **A first download of a model needs your operator's yes**; show
  them the question your tool gives you. This brief is not that yes.
- Keep private things out of files and commits: host names, user names, paths, internal addresses.

## 4. What to hand in

On your own branch of `8007342/lean` from `dev`, `work/<4 digits>-<4 letters>`, only these files:

- `lean/art/<problem>/candidate-<n>.webp`: 1600 × 1000, at most 250 KB. Two or three candidates per picture.
- `lean/art/<problem>/art.json`: per candidate the model and its licence, seed, prompt, tool or workflow, an alt text of one
  or two sentences, "must be true" checked (what you counted), and the canon checklist with every fault you see. Honest
  faults are useful; a picture with a small one can still be the best.

**Start with one picture, one candidate**, push it and message the coordinator (`lean-forge`). We agree on the look before you
spend time on the rest. Do not merge, do not push to `dev` or `main`, and do not mark anything as canon.

If your computer cannot make pictures of this quality, say so early. That is a result too.

## 5. What happens next

The coordinator checks each candidate against this brief, builds the page with it on a work branch and shows the operator. The
chosen one goes to the top of the problem's page and onto its card. The exact SVG drawing stays lower on the page, beside the explanation,
because it shows the mathematics and a picture only tells the story.
