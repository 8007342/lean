"""Block-out for erdos-1084-easy-upper-d2: seven equal pots, six round the middle one.

    python lean/art/tools/blockout_erdos_1084.py OUT_DIR      # OUT_DIR/clay.png, OUT_DIR/depth.png (1600x1000)

Must be true (asserted): exactly six pots round the middle one, all the same size, each touching the
middle one; Mācron's extra pot, the same size, has no room: he holds it up, clear of the ring.
Every counted pot is inside the middle 60 % of the width.
"""
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import scene  # noqa: E402
import figures  # noqa: E402

args = sys.argv[sys.argv.index("--") + 1:] if "--" in sys.argv else sys.argv[1:]
OUT = args[0]

scene.reset()
scene.greenhouse()
TOP = scene.bench(top=0.75, size=(2.2, 1.1))

R, PH = 0.12, 0.15                       # rim radius and height (seedling pots; Mācron stands 64 cm)
CX, CY = -0.08, -0.05
centres = [(CX, CY)] + [(CX + 2 * R * math.cos(math.radians(30 + 60 * k)), CY + 2 * R * math.sin(math.radians(30 + 60 * k)))
                        for k in range(6)]
for i, (x, y) in enumerate(centres):
    scene.pot(f"pot{i}", x, y, TOP, R, PH)
assert len(centres) == 7
for i in range(1, 7):
    assert abs(math.dist(centres[0], centres[i]) - 2 * R) < 1e-9          # each touches the middle pot
    j = 1 + i % 6
    assert abs(math.dist(centres[i], centres[j]) - 2 * R) < 1e-9          # and its neighbours: no gap for an eighth

# Mācron on the bench, right of the ring, lifting the eighth pot over his head.
MX, MY = CX + 0.78, -0.12
figures.macron(loc=(MX, MY, TOP), height=0.64, facing=-30, pose={"arms": "lift", "head_tilt": 10}, mood="puzzled")
EX, EY, EZ = MX, MY, TOP + 0.64 + 0.05
scene.pot("pot-extra", EX, EY, EZ, R, PH)
assert EZ > TOP + PH + 0.2 and math.dist((EX, EY), (CX, CY)) > 3 * R + 0.1    # clear of the ring

# Tlatoāni behind the bench, left, both gill fans in frame; his hand rests on the bench, off the pots.
figures.tlatoani(loc=(CX - 0.85, 0.5, 0.0), height=1.55, facing=15, pose={"arm_l": "reach", "head_tilt": -6, "tail": 25})

cam_loc, target = (0.0, -2.45, 2.45), (-0.05, 0.25, 0.98)
scene.camera(cam_loc, target, lens=30)
scene.check_inside([(x + dx, y + dy, TOP + PH) for x, y in centres for dx, dy in ((R, 0), (-R, 0))] + [(EX, EY, EZ + PH)])
scene.render(OUT, near=1.4, far=5.5)
print("ok:blockout:erdos-1084-easy-upper-d2", OUT)
