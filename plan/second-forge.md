# Second forge: where to pick up (2026-12-22)

For a new session on the second forge. Local files do not survive a relaunch: only what is pushed does.

**Role:** lend this computer's compute to the coordinator forge, which reviews and merges. The operator approved
restarts of this computer "as needed" on 2026-12-22. A Claude session on the computer itself manages the memory of the
virtual machine, the tray and local models.

**Done:** Sperner research, `plan/sperner.md` on `work/4001-sprn` (`ffc92c6`), waiting for the coordinator's review.

**Before the restart:** the virtual machine had 2 GB. Requested: 24 GB, and the relay to local models turned on.

**Next, in order:**
1. Check `free -h` (about 24 GB expected), the memory ceiling per class in the description of `queue.submit` (it was
   0.9 GiB; a Lean process with Mathlib peaks at 4.2 GB by the coordinator's measurement), and that the relay answers.
2. Install the toolchain in `lean/lean-toolchain` and the Mathlib cache. Allow about 8 GB of disk for the packages, and
   keep them out of the checkout if it is still a small in-memory disk (it was 713 MB).
3. Run `lua scripts/check_proofs.lua`, then tell the coordinator that this forge can take proof checking.

**Do not:** start arm A, B or C of the experiment (the operator has not chosen the tools), or touch `work/3005-embd`.
No local prover models for now: the coordinator prefers Lean checking here.
