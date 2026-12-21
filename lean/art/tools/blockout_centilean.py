"""Block-out for the CentiLEAN page: both friends on the same side of a chessboard, only fog beyond.

    python lean/art/tools/blockout_centilean.py OUT_DIR      # OUT_DIR/clay.png, OUT_DIR/depth.png (1600x1000)

Must be true (asserted): an 8 x 8 board; Tlatoāni and Mācron both on the near side; nobody and nothing
on the far side, which is left open for fog (the paint step adds it). Only their pieces are on the board,
on the two near ranks. The board is inside the middle 60 % of the width.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import scene  # noqa: E402
import figures  # noqa: E402

args = sys.argv[sys.argv.index("--") + 1:] if "--" in sys.argv else sys.argv[1:]
OUT = args[0]

LIGHT, DARK, PIECE = (0.93, 0.86, 0.72), (0.45, 0.3, 0.18), (0.97, 0.95, 0.9)
FOG = (0.95, 0.96, 0.97)

scene.reset()
scene.box("floor", (0, 1.5, -0.01), (16, 12, 0.02), scene.FLOOR, bevel=0)
# the far side: a pale fog bank, deliberately empty
scene.box("fog", (0, 3.5, 1.5), (16, 0.05, 4.0), FOG, bevel=0)
TOP = 0.6
scene.box("table", (0, 0.35, TOP - 0.03), (1.1, 1.1, 0.06), scene.WOOD)
for dx in (-0.45, 0.45):
    for dy in (-0.1, 0.8):
        scene.box(f"tleg{dx}{dy}", (dx, dy, (TOP - 0.06) / 2), (0.07, 0.07, TOP - 0.06), scene.WOOD_D)

S = 0.1                                       # square size; board centred at (0, 0.35)
BX, BY = -4 * S, 0.35 - 4 * S
squares = 0
for r in range(8):
    for c in range(8):
        scene.box(f"sq{r}{c}", (BX + (c + 0.5) * S, BY + (r + 0.5) * S, TOP + 0.005), (S, S, 0.01),
                  LIGHT if (r + c) % 2 else DARK, bevel=0)
        squares += 1
assert squares == 64
for r in (0, 1):                              # their pieces, near ranks only
    for c in range(8):
        x, y = BX + (c + 0.5) * S, BY + (r + 0.5) * S
        h = 0.05 if r == 1 else 0.08
        scene.cyl(f"pc{r}{c}", (x, y, TOP + 0.01 + h / 2), 0.03, h, PIECE, verts=24)
        scene.sphere(f"pch{r}{c}", (x, y, TOP + 0.01 + h + 0.015), (0.022,) * 3, PIECE)

# both friends on the near side, half turned from us, looking over the board into the fog
NEAR_Y = BY - 0.25
tla = figures.tlatoani(loc=(-0.78, NEAR_Y - 0.1, 0.0), height=1.2, facing=215, pose={"head_tilt": 6, "tail": -20})
mac = figures.macron(prefix="mac", loc=(0.3, BY - 0.12, TOP), height=0.4, facing=170, pose={"arm_r": "offer"}, mood="curious")
import bpy  # noqa: E402
bpy.context.view_layer.update()
for root in (tla, mac):
    assert root.matrix_world.translation.y < BY, root.name                        # both on the near side
far_things = [o.name for o in bpy.context.scene.objects
              if o.type == "MESH" and o.matrix_world.translation.y > BY + 8 * S + 0.05 and o.name not in ("fog", "floor") and not o.name.startswith(("tleg", "table"))]
assert not far_things, far_things                                                  # nobody in the fog

scene.camera((0.45, -2.25, 2.05), (-0.05, 0.5, 0.65), lens=32)
scene.check_inside([(BX, BY, TOP), (BX + 8 * S, BY, TOP), (BX, BY + 8 * S, TOP), (BX + 8 * S, BY + 8 * S, TOP)], what="board corners")
scene.render(OUT, near=1.0, far=5.0)
print("ok:blockout:centilean", OUT)
