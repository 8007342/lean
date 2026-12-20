# Proposal

## Why

A checked proof convinces Lean, but it does not help a person see why the result is true. The operator
wants each proof told beautifully, with pictures, colour and motion, beside the full technical record.

## What Changes

- Every finished problem gets two views of the same proof:
  - **The story:** pictures, colour, short animations and plain words, with no code.
  - **The record:** LaTeX, Lean code, metrics, the way back and how far to trust it.
- On a desktop the two stand side by side, and each step of the story lights up the matching step of the
  record. On a phone a switch changes between them.
- Pictures that carry mathematics are drawn from the mathematics, as SVG or rendered geometry, so that
  they are exact. Image models are used for atmosphere only, never for a diagram someone might rely on.
- Sound is optional, off until asked for, and used where it means something, such as hearing primes
  arrive in Erdős 889.
- Tlatoāni and Mācron guide the reader, drawn by the operator's canon (`characters.md`).
- The trust sentences appear in both views. Every animation can be paused and has a still version.

## Capabilities

### New Capabilities
- `proof-stories`: the illustrated telling of a checked proof and how it is tied to the record.

### Modified Capabilities

## Impact

- **New:** one story per problem, a shared player for the steps, and checked-in pictures and sounds.
- **Tools already in the forge:** ComfyUI studio, Blender, local image and audio models.
- **First:** Erdős 1084, because its proof is already a picture: arrows, three slices and a top point.
