#!/usr/bin/env bash
# Runs the local swarm (scripts/swarm.lua) in short bundles and pushes proofs and counts. Uses no cloud model.
# Safe to stop and start again. Ends when every lemma is proved or nobody has tries left.
#   scripts/swarm_loop.sh [end time, e.g. 2026-12-21T18:00:00Z]
cd "$(dirname "${BASH_SOURCE[0]}")/.." || exit 1
branch=work/0889-runs; dir=lean/journal/swarm-1
end=$(date -d "${1:-+24 hours}" +%s) || exit 1
export LEMMA_FINDER=${LEMMA_FINDER:-${CARGO_TARGET_DIR:-target}/release/lemma-finder}
idle=0
while [ "$(date +%s)" -lt "$end" ]; do
  [ "$(git branch --show-current)" = "$branch" ] || { echo "not on $branch, stopping"; exit 0; }
  before=$(cat $dir/attempts.jsonl 2>/dev/null | wc -l)
  lua scripts/swarm.lua start 20
  lua scripts/swarm.lua report > $dir/report.txt
  after=$(cat $dir/attempts.jsonl 2>/dev/null | wc -l)
  if [ "$after" -gt "$before" ]; then
    idle=0
    lua scripts/journal.lua lint >/dev/null || { echo "privacy check failed, stopping"; exit 0; }
    git add $dir && git commit -q -m "Local swarm: $after attempts recorded" -- $dir && git push -q origin "$branch"
  else idle=$((idle + 1)); [ "$idle" -ge 3 ] && { echo "an hour without a new attempt, stopping"; exit 0; }; sleep 60; fi
done
