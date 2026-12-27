# Start here, if you are the agent that builds the Proof Format

You have this repository and nothing else: no chat, no memory of how this was designed. That is intended. Everything you need is in
this folder. Where something is not, say so in your report. Do not guess.

## What this is

lean.tlatoani.net shows theorems proved in Lean 4, each with an explanation for people. This change, `openspec/changes/proof-format/`,
is the plan for one format for all theorem pages: steps with a small graph and an example with numbers, mathematics beside its Lean,
popup definitions, one or two columns, a guided path for newcomers (`/learn/`), a quiet link to report a problem, and a theme of
pictures for each theorem. It is documents, data and one mock-up. **You build it.** The designer built nothing on the site.

Read in this order: `proposal.md`, then open `mockup/index.html` in a browser, then `design.md` (its table gives the rest), then
`specs/`, then `tasks.md`. The requirements in `specs/` are what your work is tested against. `tasks.md` is the order of work.

## The first hour

1. Read `CLAUDE.md` and `AGENTS.md` at the top of the repository. They outrank this file wherever they disagree.
2. Fetch, and look at the branches `main`, `dev` and the work branch that holds this folder. If this folder is not yet on `dev`, ask the
   coordinator to merge it there first. Then make your own branch from `dev`: `work/<4 digits>-<4 letters>`.
3. Tools: `node` and `npm`, `lua` (5.4), and for the gates also `dart` and `flutter`; Lean only for the proof checks. Run `npm ci`.
4. Run the gates of `CLAUDE.md`, section 2, once, before you change anything, and note what passes. If a gate fails on a clean
   checkout, report it and do not repair it on the side. In a forge, start heavy runs (Flutter, Lean, large test runs) through the
   job queue, not directly.
5. Build the pages: `node scripts/build-pages.mjs` writes the generated pages under `site/`; with `--check` it only compares.
   `scripts/build-web.sh` builds the Flutter board and joins everything in `build/site`, the folder that `wrangler.jsonc` serves.
   Note: this join deletes and rewrites `build/site`.
6. See the site: in a Tillandsias forge the host tools publish a local preview of `build/site` (preview status, publish, reload) and
   open a browser on the host for it. Open windows with developer mode on and headless, and close them when you are done. The mock-up
   is one file with no dependencies; to see it, serve it beside the built site for a moment and remove it again. Look at 320, 844
   (on its side) and 1280 wide, light and dark.
7. Do `tasks.md`, phase 0. It changes nothing that a reader can see.

## What you may do alone, and what waits

Decisions D1 to D12 are in `design.md`, section 5.

| You go on with the recommendation | You wait for the operator |
|---|---|
| D1 order of the landmarks (the path's order) | D3 the contact address for readers without GitHub. Until then: the text to copy, no address |
| D2 repaint only the two remakes | D4 the licence of the pictures: publish no new picture before it |
| D5 no link to a Lean web editor | D7 copying animation workflows from the macron.dev repository |
| D6 block-outs with `lean/art/tools/figures.py` | D8 the video encoder. Phase 5 does not start without D7 and D8 |
| D9 no Content-Security-Policy before the pilot is released | D12 the reading test with five people: the operator finds them |
| D10 one family of pictures for each GPU window | Every choice between candidate pictures and loops (the operator chooses, never an agent) |
| D11 Human Needed keeps one column | The word "go" after the pilot (phase 2), before the families |

Also only the operator, or a person: adding to `lean/reviews.json` and `lean/reports.json`; counting "must be true" on a picture; the
sorting test of themes; reading with a screen reader. An agent's reading never counts as a reader.

GPU work (painting, video) runs only in a GPU window, through the queue, one ticket at a time. Everything else can run at any time.

## Branch rules (from `CLAUDE.md`, section 1)

- Commit on your `work/…` branch. Stage paths one by one. Never `--no-verify`, never force-push, never rebase a pushed branch.
- **You push work branches. You do not merge into `dev` or `main`, and you never deploy.** The coordinator (Claude, in the forge
  `lean-default`) reviews each work branch, merges it into `dev`, and releases by merging `dev` into `main`. Every push to `main`
  deploys the public site.
- One phase of `tasks.md`, or one family inside a phase, is one work branch. Keep generated files and the hand-written change that
  caused them in the same commit, so that `node scripts/build-pages.mjs --check` passes at every commit.
- No pull requests to other projects, no messages to people, no outward action without the operator.
- Keep private things out of files and commit messages: host names, user names, paths of a machine, internal addresses.

## What to report after each phase

To the coordinator, in at most 300 words, in simple English:

1. The phase and the branch, with its last commit.
2. Which tasks are done, and which requirements (P, J, A, R numbers) now have a test.
3. The gates: each one, passed or failed, with the line that says so.
4. What you looked at in the browser: pages, widths, light and dark, with and without scripts.
5. Numbers that changed: theorems at level 0, 1, 2, 3; pictures that exist, to remake, missing.
6. Where you left the design, and why. Change the design files in the same branch, so that the plan stays true.
7. What you need from the operator now.
8. What worries you.

Say "not done" and "not checked" in plain words. A phase that is half done and honestly reported is welcome.

## What you must not touch

- `lean/LeanBoard/`: no statement, no proof, no definition. The format reads Lean and never writes it. Never change a statement to make something fit.
- `lean/statements.lock`, `lean/check-report.json`, `assets/problems.json`: made by their scripts only.
- `lean/reviews.json`: only a person adds to it. The hashes that tie a review to a statement must come out exactly as before.
- Human Needed: its pages, cards, questions, form and `site/human.js`, until `tasks.md` 6.1 is asked for. You reuse its data (`lean/human/`), you do not change what it means.
- `site/site.js` stays under 10,240 bytes. New script goes into `site/proof.js`.
- Generated pages are never edited by hand.
- Any address that works today (`tasks.md` 0.1 takes the snapshot before your first change).
- The words about the Millennium problems: only those of `lean/programme.json`. Nothing on the site may say or hint that this project
  settles one of them. `scripts/claims.test.mjs` and `plan/prior-art.md` are the rules.
- The art already chosen in `lean/art/pictures.json`, except the two remakes.

## If you are stuck

Three coming theorems and one that is being proved are in the data as `coming`. By the time you start, some will be on the board:
`tasks.md` 0.4 says what to do. If the data here and the repository disagree, the repository is right about what exists, and this
change is right about what is wanted. Tell the coordinator about every such difference.
