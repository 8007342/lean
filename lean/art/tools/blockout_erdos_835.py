"""Block-out for erdos-835: Mācrons tie coloured ribbons to seed trays; the last tray gets none.

    python lean/art/tools/blockout_erdos_835.py OUT_DIR      # OUT_DIR/clay.png, OUT_DIR/depth.png (1600x1000)

Must be true (asserted): six trays, every tray holds the same number of seeds; five trays on the bench
carry five different ribbon colours (every colour is used, none is left); exactly one tray, the one a
Mācron holds, has no ribbon. Three Mācrons (at most five). Tlatoāni counts, puzzled.
Every tray is inside the middle 60 % of the width.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import scene  # noqa: E402
import figures  # noqa: E402

args = sys.argv[sys.argv.index("--") + 1:] if "--" in sys.argv else sys.argv[1:]
OUT = args[0]

RIBBONS = [(0.85, 0.2, 0.25), (0.95, 0.7, 0.15), (0.2, 0.55, 0.85), (0.55, 0.3, 0.75), (0.95, 0.5, 0.65)]
TRAY = (0.62, 0.42, 0.24)
SEED = (0.95, 0.88, 0.55)
ROWS, COLS = 2, 3                           # six seeds a tray, set in its soil
TW, TD, TH = 0.3, 0.2, 0.06                 # tray size

scene.reset()
scene.greenhouse()
TOP = scene.bench(top=0.75, size=(2.4, 1.1))


def tray(name, x, y, z, ribbon):
    scene.box(name, (x, y, z + TH / 2), (TW, TD, TH), TRAY, bevel=0.01)
    scene.box(name + "-soil", (x, y, z + TH - 0.004), (TW - 0.03, TD - 0.03, 0.012), scene.SOIL, bevel=0)
    seeds = []
    for r in range(ROWS):
        for c in range(COLS):
            sx, sy = x - TW / 3 + c * TW / 3, y - TD / 4 + r * TD / 2
            scene.sphere(f"{name}-seed{r}{c}", (sx, sy, z + TH + 0.012), (0.022, 0.016, 0.016), SEED)
            seeds.append((sx, sy))
    if ribbon:
        scene.box(name + "-band", (x, y - TD / 2 - 0.004, z + TH / 2), (TW + 0.01, 0.012, 0.03), ribbon, bevel=0.004)
        for side in (-1, 1):                      # the bow
            scene.sphere(f"{name}-bow{side}", (x + side * 0.03, y - TD / 2 - 0.02, z + TH / 2 + 0.01), (0.03, 0.012, 0.02), ribbon)
        scene.capsule(name + "-tail", (x, y - TD / 2 - 0.02, z + TH / 2), (x + 0.02, y - TD / 2 - 0.03, z - 0.04), 0.008, ribbon)
    return seeds


# five trays on the bench, 3 behind and 2 in front, each with its own ribbon colour
spots = [(-0.42, -0.2), (-0.06, -0.2), (0.3, -0.2), (-0.24, 0.1), (0.12, 0.1)]
trays = {}
for i, ((x, y), c) in enumerate(zip(spots, RIBBONS)):
    trays[f"tray{i}"] = (tray(f"tray{i}", x, y, TOP, c), c, (x, y, TOP))

# two Mācrons behind the trays tying ribbons, one holding the last tray up: no ribbon left; nobody hides a tray
figures.macron(prefix="mac1", loc=(-0.55, 0.4, TOP), height=0.5, facing=10, pose={"arm_l": "offer"}, mood="happy")
figures.macron(prefix="mac2", loc=(0.36, 0.4, TOP), height=0.5, facing=-10, pose={"arm_r": "offer"}, mood="curious")
HX, HY = 0.66, 0.36
figures.macron(prefix="mac3", loc=(HX, HY, TOP), height=0.5, facing=-25, pose={"arms": "lift", "head_tilt": 12}, mood="puzzled")
HZ = TOP + 0.5 + 0.03
trays["held"] = (tray("tray-held", HX, HY, HZ, None), None, (HX, HY, HZ))

# Tlatoāni behind the bench, left of centre, counting with one hand raised (off the trays)
figures.tlatoani(loc=(-1.1, 0.75, 0.0), height=1.5, facing=15, pose={"arm_l": "up", "head_tilt": 8, "tail": 20})

counts = {k: len(v[0]) for k, v in trays.items()}
assert len(trays) == 6 and len(set(counts.values())) == 1, counts                 # every tray the same number of seeds
assert sum(1 for v in trays.values() if v[1] is None) == 1                         # exactly one tray without a ribbon
assert len({v[1] for v in trays.values() if v[1]}) == len(RIBBONS)                  # every colour used once: none left
assert trays["held"][1] is None

scene.camera((0.0, -2.5, 2.35), (0.0, 0.2, 0.95), lens=30)
scene.check_inside([(x + dx, y, z + TH) for _, _, (x, y, z) in trays.values() for dx in (-TW / 2, TW / 2)], what="trays")
scene.render(OUT, near=1.4, far=5.5)
print("ok:blockout:erdos-835", OUT, counts)
