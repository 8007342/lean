# Pictures of the site

The brief is `plan/art-brief.md`. **The operator chooses; no picture here is canon.** Licence of the pictures: CC BY-SA 4.0, see `LICENCE.md`.

- `<problem>/candidate-<n>.webp`: the candidates. `candidates.json` has for each the alt text, what was counted, and every step
  back to the layout: workflow, inputs, seed, prompt. `models.json` names the models: Apache-2.0, and RealESRGAN (BSD-3-Clause) for the upscale.
- `pictures.json`: the chosen ones, in use on the site (`site/art/`). Set with `node lean/art/tools/choose.mjs <problem>=<n>`,
  then `node scripts/build-pages.mjs`.
- `choices.json`: the pictures that were painted in sets, with the one we suggest (`recommended`) and the one that the operator chose (`chosen`, `chosenBy`).
  Only a chosen one goes on the site. `node lean/art/tools/show.mjs` puts it at its place: a hero at the top of its page, a scene at its step, a landmark on
  the page of its Millennium problem. The gallery `/pictures/` lists them all, with the films. New sets: add the entry without `chosen`. It is then in the part
  "Waiting for a choice" of the gallery only, until the operator decides.
- `workflows/`: from macron.dev, with our size. Picture 1 is the characters (a canon picture of macron.dev), picture 2 the layout.
- `tools/finish.mjs` crops and exports the renders, and draws the crates and drops of light of `erdos-269-infinite`, whose sizes must be exact:
  the image model kept drawing them the wrong way round.
- Layouts: flat ones (`blockout.py`, `<problem>/layout.png`) and 3D ones (`tools/`, `<problem>/recipe/`), by two other computers of
  the fleet. The posable 3D figures are working models, not canon.
