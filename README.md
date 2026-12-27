# lean

**See the proofs, pictures and explanations at [lean.tlatoani.net](https://lean.tlatoani.net).**
This repository holds their Lean sources and the code that builds the site.

**Human Needed:** nobody has yet checked that the Lean statements say what they should. You can help, without knowing
Lean: [lean.tlatoani.net/human-needed](https://lean.tlatoani.net/human-needed/).

A mobile-first progress board for Lean 4 formalizations of open (and solved but
unformalized) problems, served at https://lean.tlatoani.net, and a test bed for
running Lean projects and their containers.

- `lib/`: Flutter web app with a small Flame scene (dependency graph). Statements
  render as LaTeX with [flutter_math_fork](https://pub.dev/packages/flutter_math_fork)
  (Apache-2.0); Flame is MIT.
- `lean/`: Lean 4 + Mathlib lake project (`lean-toolchain` pinned to v4.37.1,
  Mathlib tag `v4.37.1`). `lean/problems.json` is the hand-kept problem list.
- `scripts/export_problems.dart`: writes `assets/problems.json` (what the app
  reads) from `lean/problems.json` and the last proof check.
- `scripts/check_proofs.lua`: decides what is `proved`: the proof has the trusted
  statement, uses only the three standard axioms, and passes a kernel replay.
  `--cheats` runs it against false proofs that it must reject.
- `site/`: the static site served at `/` (landing page, problem pages, Millennium pages, CentiLEAN),
  written by `scripts/build-pages.mjs` from `assets/problems.json`, `lean/themes.json`
  (group, motif and colours per problem) and `lean/programme.json`. The board in `lib/` is served at `/board/`.
- `openspec/`: specs. `plan/`: roadmap and next steps. `research/`: sources.

## Lean

```sh
cd lean
lake exe cache get   # download prebuilt Mathlib oleans (do this first)
lake build
cd ..
lua scripts/check_proofs.lua --cheats            # the checker rejects false proofs
dart run scripts/export_problems.dart            # checks every proof, then exports
dart run scripts/export_problems.dart --no-lean  # metadata only
```

In a Tillandsias forge, `lake` and `lean` work out of the box. Known problems are in
`FORGE_DIAGNOSTICS.md`.

## App

Flutter version is pinned in `.flutter-version` (3.47.7).

```sh
flutter pub get
flutter analyze
flutter test
npm run build        # scripts/build-web.sh -> build/site: site/ at /, the board at /board/
```

## Deploy

Every push to `main` builds and deploys https://lean.tlatoani.net through Cloudflare Workers
Builds (`npm run build`, then `npx wrangler deploy`; `wrangler.jsonc` has no build command of its own, so the app is built once). Work happens on `work/<id>` branches,
which are merged into `dev`; merging `dev` into `main` is a release. There are no GitHub Actions.

The problem pages are generated in the forge and committed, because the deploy build has no Lean:

```sh
npm ci
node scripts/build-pages.mjs      # writes site/index.html, site/p, site/millennium, site/centilean, site/problems, site/blob
lua scripts/journal.lua lint      # refuses private data
```

`npm run deploy:check` (`wrangler deploy --dry-run`) validates the config without deploying.

## Licence

GPL-3.0, see `LICENSE`. The painted pictures are CC BY-SA 4.0, see `lean/art/LICENCE.md`. Problem statements quoted from
google-deepmind/formal-conjectures and Mathlib are Apache-2.0 and keep their
source and licence on each entry.
