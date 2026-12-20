# Rendering the characters properly

The seven scenes on the site today (`scripts/characters.mjs`) are hand-written SVG. They are small, sharp and
animated, but far simpler than the operator's reference art. The operator asked on 2026-12-20 for a proper
render with the local models and ComfyUI.

## Tools, all on this computer already (Apache-2.0 unless noted)

| Step | Model |
|---|---|
| Paint from the reference pictures | Qwen-Image-Edit 2511, with its 4-step Lightning LoRA for drafts and full steps for finals |
| Cut out a character for use on any background | BiRefNet (MIT) |
| Enlarge | RealESRGAN x4 (BSD-3-Clause) |
| Later: short loops | Wan 2.2 VACE |

## Method

1. Use the operator's pictures as references on every render: `Chess Tlatoāni vs Mācron.png` for both
   characters and the garden light, and one more that fits the scene.
2. Keep today's SVG scenes as the sketch: the same idea, pose and joke.
3. Draft four seeds for each scene, reject any that breaks the canon's checklists (sections 45 to 47), and show
   the operator the best two. Only an approved picture replaces an SVG.
4. Write each final as WebP at 1x and 2x, at most 250 KB each, with the workflow, seed and prompt committed.
5. Keep the SVG versions for tiny uses, for the menu, and as the still fallback.

## First batch

| Scene | Change from the sketch |
|---|---|
| Landing page | The greenhouse, a wobbly tower of books, flowerpots and blocks |
| CentiLEAN | The chess picture again, with a bank of fog in the opponent's chair |
| Erdős 1084 | Mācrons on stepping stones holding arrows; the top one empty-handed |
| Page not found | Mācron upside down from a hanging tillandsia |

## When

After the Mathlib index is built and before the local-model comparison, because all three need the GPU. Tell
macuahuitl-fedora first: the render unloads the chat models and the embedder, which must be loaded again
before the comparison starts.
