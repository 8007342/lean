# The long tail: what it is, what it costs, when it is trimmed

2026-12-22. Everything this project proves stays searchable, also what no finished proof uses. `lemma-finder` finds it
beside Mathlib, with its state. How to use it: `tools/lemma-finder/README.md`; what goes in the tail: `lean/Tail/README.md`.

## What is in it today

311 entries from 96 files: 168 kernel-checked theorems, 47 compiled ones (27 of them fields of the structures in
`Defs`), 55 definitions, 36 refuted statements and 5 open ones. 61 entries come from `lean/Tail`: a review's 36 false
variants of our lemmas with 19 true controls and helpers, one outline with gaps (5 open), and one step of it that a
local model proved. No refuted research gap exists yet; the refuted statements are one-edit variants.

Looked at in the old work folders and left out: outlines that only restate their goal, drafts of lemmas that are
finished under another name, test copies with planted errors, and files whose text is already in `openspec/`.

## What it costs, measured

Lists apart are what we built. "One shared list" ranks own and Mathlib entries together, for comparison.

| Mathlib questions | Mathlib alone | Own entries in lists apart | One shared list |
|---|---|---|---|
| MathlibQR, 891: first / top 10 | 284 / 549 | 284 / 549 | 284 / 549 |
| `eval.tsv`, 40: first / top 10 | 17 / 36 | 17 / 36 | 17 / 36 |
| `eval.tsv`, 10 absent topics refused | 10 | 10 | 9 |
| Questions with an own entry shown | | 5 of 891 and 5 of 50 | |

- **Compatibility:** 1,162 searches in four modes, sent to the running service and to the new one: `hits`, refusals
  and leads were the same in all of them.
- **Time through the service:** median 10.7 ms with own entries, 9.8 ms without, with the embedding cached. Own part:
  0.7 ms, mostly to see whether a file changed.
- **A larger tail:** scanning own entries takes about 0.23 ms for 311, 0.5 ms for 3,110 and 1.7 ms for 31,100 (copies
  of today's), against 8.9 ms for Mathlib. Copies say nothing about precision at that size.
- **An update:** 0.01 s when nothing changed; 8 to 12 s for one file; 19 to 24 s for all files. Starting Lean and
  Lake is most of it.

## What it gives

`tools/lemma-finder/own.tsv`: 30 questions about our lemmas and 6 topics that we do not have, written and committed
before the index existed (one accepted name was corrected afterwards: a wrong namespace, seen without a result).

- **27 of 30** find the right entry among the first five of its list, 23 as the first. The 6 absent topics show nothing.
- Three are refused by the floor: the lacunary sum, the sixty-degree sector and the variant with "from m equal to three".
- For 12 of the 27, Mathlib alone would have refused.
- Both refuted statements that were found are in `own_leads` with their warning, not among the usable entries.

The first run also showed Lean's generated `casesOn` definitions, one of them for an absent topic. They are left out
now, as in the Mathlib index; the figures above are from after that.

## When an entry is archived

Archiving takes an entry out of the search (`lean/Tail/archived.txt`). The file stays, and removing the line brings the
entry back. **Today nothing is archived: the tail costs no precision and under 1 ms.**

`lua scripts/tail_report.lua` reads the telemetry and applies this rule:

1. Only when a limit is passed, over at least 1,000 searches in the last 180 days: an own entry shown beside more than
   **10 %** of the answers from Mathlib, or a median of more than **5 ms** for the own part. Today 1.9 % and 0.7 ms (from the
   test above, which includes names of our own lemmas).
2. Then the candidates are the entries of `lean/Tail` that are at least **180 days** old and that no search showed in
   that time, the oldest first. Archive until both limits hold again.
3. Never an entry of `LeanBoard`, whatever its age. A finished proof is trimmed only in its own final text.
4. If `eval own` ever shows fewer Mathlib answers with own entries than without, that is a fault to repair, not a
   reason to archive: the lists are apart so that this cannot happen.

The limits are choices, not measurements: at 5 of 891 for 311 entries, 10 % would be reached near 5,500 entries if new
ones were as far from Mathlib's questions as today's.

## Known limits

- "Shown" is not "used": the telemetry does not know whether a reader copied the lemma.
- Nothing runs `lemma-finder own` by itself yet. Whatever accepts a lemma has to call it.
- Two entries may have the same name (an open gap and its later proof). The file and the state tell them apart.
- The age counts from the file's first commit, so a new lemma in an old file looks old.
- When Lean itself does not start, `lemma-finder own` stops with `not-ready` and leaves the index as it was. Run it again.
