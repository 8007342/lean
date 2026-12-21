# Second forge: where to pick up (2026-12-21, after the restart)

For a new session on the second forge (host memo). `~/src` is a 1.5 GB in-memory disk and is lost on restart: push often.

**Role:** lend this computer's compute to the coordinator forge (`lean-forge` on macuahuitl), which reviews and merges.
`memo-windows`, a session on the computer itself, manages memory, the tray, the proxy and local models. The operator
approved restarts of this computer "as needed" on 2026-12-21.

**Checked after the restart**
- **The clock runs 8 hours fast**, because the Windows clock does. The operator is asked to correct it. Commits made here before
  `5218254` carry times 8 hours ahead and stay as they are. Until it is fixed, take the time from a public server's Date header.
- 23 GiB of memory, 16 cores. Queue ceilings: light 3 GiB, build and heavy 11.7 GiB.
- A push to a `work/` branch reaches GitHub, although the tray says signed-out.
- The health endpoint of the local model relay answers.
- Lean v4.37.1 runs through the queue on a file without Mathlib (0.15 s, 339 MiB).

**Blocked: no Mathlib here.** The proxy refuses `cache.mathlib.org` and the lean-lang.org hosts. The installed Tillandsias
is older than their entry in the allowlist, and has no Lean image either. The operator decides on a newer build. Until
then: no mirror of the blocked files, and no build of Mathlib from source.

**Lean, installed by hand** from the official GitHub release (SHA-256 matches GitHub's), outside the checkout:

    P=~/.cache/tillandsias-project/lean-tools
    export ELAN_HOME=$P/elan PATH=$P/elan/bin:$PATH
    ln -sfn $P/lake lean/.lake      # packages stay off the small disk

If a newer build brings its own `lean` and `lake`, prefer those, and tell the coordinator which setup gave a result.

**Next, once `cache.mathlib.org` answers**
1. In `lean/`: `lake exe cache get`.
2. Check all proofs of the `origin/dev` of that moment, and report its commit: `lua scripts/check_proofs.lua` from the root, as one heavy job,
   idempotent. All five should be "kernel-checked". "unfinished" means the replay was stopped, often for lack of memory;
   it is not a wrong proof. 11.7 GiB is untested for Erdős 269 and 835.
3. Send the coordinator the verdicts, the time and the peak memory as a message. Do not commit `check-report.json`.
4. Then trial 3 by `plan/trial3-goals.md` (branch `work/4004-hamr`): goals and rules are agreed. LeanHammer v4.37.0 is built in
   `lean-tools/hammer`, the test files are in `lean-tools/hammer-sel`.

**Do not:** start arm A, B or C of the experiment, or touch `work/3005-embd`. No prover models here.
Sperner is done: reviewed and merged into `work/3005-embd`.
