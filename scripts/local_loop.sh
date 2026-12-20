#!/usr/bin/env bash
# Runs the registered local-model comparison in short bundles and pushes the results after each one.
# Uses no cloud model. Safe to stop and start again.
cd "$(dirname "${BASH_SOURCE[0]}")/.." || exit 1
branch=work/0889-runs
for i in $(seq 1 "${BUNDLES:-40}"); do
  [ "$(git branch --show-current)" = "$branch" ] || { echo "not on $branch, stopping"; exit 0; }
  before=$(cat lean/journal/local-models-1/*.jsonl 2>/dev/null | wc -l)
  lua scripts/local_compare.lua run 20 || exit 0
  lua scripts/local_compare.lua report > lean/journal/local-models-1/report.txt
  after=$(cat lean/journal/local-models-1/*.jsonl 2>/dev/null | wc -l)
  [ "$after" -gt "$before" ] || { echo "nothing left to run"; exit 0; }
  lua scripts/journal.lua lint >/dev/null || { echo "privacy check failed, stopping"; exit 0; }
  git add lean/journal/local-models-1 && git commit -q -m "Local models: $after attempts recorded" -- lean/journal/local-models-1 && git push -q origin "$branch"
done
