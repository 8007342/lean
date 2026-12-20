# Attempts that do not count

Four attempts by Goedel-Prover-V2-8B on 2026-12-20. None was a proof. They are kept for the record, and the
model starts again from zero.

- **The first three** ran mostly on the CPU, at about 6 tokens a second, because another large model held the
  GPU. The rules allow nothing else there except the embedder.
- **The fourth** ran at 110 tokens a second, but the harness was at fault. It asked for bare tactics, while this
  model was trained to write a plan and then a whole Lean file. It also read a heading in the plan as forbidden
  code, and cut answers off at 8,000 tokens.

The runner now checks what is loaded and measures the speed before each model. The harness was tested by
replaying the ten proofs we already have: it accepts all ten.
