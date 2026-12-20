# lean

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
npm run build        # scripts/build-web.sh -> build/web
```

## Deploy (operator or forge step; not automated)

Cloudflare Worker with static assets (`wrangler.jsonc`), custom domain
`lean.tlatoani.net`. There is no CI. With Cloudflare credentials available:

```sh
npm ci
npm run build
npx wrangler deploy
```

`npm run deploy:check` (`wrangler deploy --dry-run`) validates the config
without deploying.

## Licence

GPL-3.0, see `LICENSE`. Problem statements quoted from
google-deepmind/formal-conjectures and Mathlib are Apache-2.0 and keep their
source and licence on each entry.
