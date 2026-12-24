"""Block-outs for the workbench "Fermat's margin" (site/fermat-margin/): one function a scene, every count asserted.

    blender-python lean/art/tools/blockout_fermat.py OUT_DIR [scene ...]      # OUT_DIR/<scene>.png (1600x1000)

The figures and the greenhouse are those of every other picture (figures.py through blockout_classics.py), so the
characters look the same everywhere. These layouts carry more set dressing than the earlier ones: the painting step
(lean/art/workflows/qwen-edit-layout-hq.json) copies what it sees, and a rich layout makes a rich picture.
The words of each scene, the prompt and the faults seen are in lean/art/fermat-margin/candidates.json.
"""
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402,F401
import blockout_classics as C  # noqa: E402
import scene as S  # noqa: E402

args = C.args
OUT = C.OUT
PAPER, PAPER_D, INK, LEATHER, LEATHER_R, LEATHER_G = (0.95, 0.9, 0.78), (0.86, 0.78, 0.62), (0.16, 0.12, 0.1), (0.48, 0.28, 0.16), (0.55, 0.18, 0.14), (0.22, 0.35, 0.24)
BRASS, BRONZE, CHIP, CANDLE, FLAME = (0.85, 0.68, 0.3), (0.62, 0.42, 0.22), (0.3, 0.75, 0.95), (0.96, 0.92, 0.8), (1.0, 0.75, 0.3)
CORK, PIN, SLATE = (0.74, 0.56, 0.36), (0.82, 0.3, 0.28), (0.36, 0.4, 0.42)


def book(name, loc, size=(0.2, 0.28, 0.05), color=LEATHER, rot=(0, 0, 0)):
    """A closed old book: a leather cover with a paper block and two raised bands on the spine."""
    sx, sy, sz = size
    S.box(name, loc, size, color, rot=rot, bevel=0.008)
    S.box(name + "-pages", (loc[0] + 0.006, loc[1], loc[2]), (sx * 0.96, sy * 0.94, sz * 0.8), PAPER_D, rot=rot, bevel=0.002)
    return name


def standing_book(name, x, y, z, w=0.05, h=0.3, d=0.22, color=LEATHER):
    S.box(name, (x, y, z + h / 2), (w, d, h), color, bevel=0.006)
    for k, dz in enumerate((0.25, 0.75)):
        S.box(f"{name}-band{k}", (x, y - d / 2 - 0.003, z + h * dz), (w * 1.02, 0.006, 0.012), BRASS, bevel=0.001)


def open_book(name, x, y, z, w=0.9, d=0.6):
    """An open folio: two pages on a slight V, a wide margin on each outer edge, ink lines only in the margins."""
    S.box(name + "-cover", (x, y, z + 0.01), (w + 0.04, d + 0.04, 0.02), LEATHER, bevel=0.006)
    for side in (-1, 1):
        cx = x + side * w / 4
        p = S.box(f"{name}-page{side}", (cx, y, z + 0.035), (w / 2 - 0.01, d, 0.03), PAPER, rot=(0, side * 4, 0), bevel=0.003)
        for i in range(7):                                         # the printed text: a block of grey lines
            S.box(f"{name}-txt{side}{i}", (cx - side * 0.04, y - d / 2 + 0.1 + i * 0.065, z + 0.052), (w / 2 - 0.2, 0.012, 0.002), PAPER_D, rot=(0, side * 4, 0), bevel=0)
        for i in range(9):                                         # Fermat's notes: dark ink, in the outer margin only
            S.box(f"{name}-note{side}{i}", (cx + side * (w / 4 - 0.06), y - d / 2 + 0.07 + i * 0.052, z + 0.053), (0.07, 0.008, 0.002), INK, rot=(0, side * 4, 12 * ((i % 3) - 1)), bevel=0)
    return name


def candle(name, x, y, z):
    S.cyl(name + "-dish", (x, y, z + 0.01), 0.07, 0.02, BRASS)
    S.cyl(name, (x, y, z + 0.1), 0.025, 0.18, CANDLE)
    S.sphere(name + "-flame", (x, y, z + 0.215), (0.015, 0.015, 0.03), FLAME)


def coin(name, x, y, z, color=BRONZE):
    S.cyl(name, (x, y, z + 0.008), 0.05, 0.016, color)


def plants(n=4, y=1.7):
    """Air plants and pots along the back: the greenhouse of macron.dev, a little fuller."""
    for i in range(n):
        x = -2.2 + i * 4.4 / max(1, n - 1)
        S.pot(f"backpot{i}", x, y, 0, 0.22, 0.34)
        S.sphere(f"backleaf{i}", (x, y, 0.5), (0.3, 0.3, 0.28), S.LEAF)


# ---------------------------------------------------------------- scenes
def fermat_margin():
    """The overview: the margin of the Arithmetica. Notes only in the outer margins; a quill, an inkwell, a candle."""
    C.start()
    plants()
    TOP = S.bench(0.72, (2.6, 1.1))
    open_book("arith", -0.05, -0.05, TOP)
    S.cyl("inkwell", (0.55, -0.25, TOP + 0.05), 0.06, 0.1, INK)
    candle("candle", -0.7, 0.3, TOP)
    for k, (dz, col) in enumerate(((0, LEATHER_R), (0.06, LEATHER), (0.12, LEATHER_G))):
        book(f"stack{k}", (-0.95, -0.2, TOP + 0.03 + dz), (0.32, 0.24, 0.055), col, rot=(0, 0, 8 * k - 6))
    assert len(bpy.data.objects) > 40, "a rich desk, not an empty bench"
    m = C.mac((0.7, -0.38, TOP), 0.42, facing=-25, aim_r=(70, 5, 10), aim_l=(30, 15, 0))
    quill = S.capsule("quill", (0, 0, 0), (0.04, -0.02, 0.22), 0.008, (0.98, 0.98, 0.95))
    C.hold(quill, "mac-hand_r")
    C.tla((-0.55, 0.62, 0.0), 1.3, facing=12, aim_r=(70, 0, -15), aim_l=(55, 0, -10), tail=-35)
    C.shot("fermat-margin", (0.0, -3.3, 1.75), (0.0, 0.05, 0.85), 40)


def fermat_margin_library():
    """The books Fermat had: six books in all, five on the shelf and one carried in; a modern tablet left outside."""
    C.start()
    plants(3, 2.2)
    sx, top = 1.6, 1.15
    S.box("shelf-back", (0.1, 0.55, top / 2), (sx, 0.04, top), S.WOOD_D, bevel=0.01)
    for z in (0.02, 0.58, top):
        S.box(f"shelf{z}", (0.1, 0.42, z), (sx, 0.3, 0.04), S.WOOD, bevel=0.01)
    for side in (-1, 1):
        S.box(f"shelf-side{side}", (0.1 + side * sx / 2, 0.42, top / 2), (0.05, 0.3, top), S.WOOD, bevel=0.01)
    on_shelf = [(-0.45, LEATHER_R, 0.34), (-0.33, LEATHER, 0.3), (-0.2, LEATHER_G, 0.36), (-0.07, LEATHER, 0.32), (0.07, LEATHER_R, 0.28)]
    for i, (x, col, h) in enumerate(on_shelf):
        standing_book(f"src{i}", x, 0.42, 0.6, 0.11, h, 0.24, col)
    for i in range(3):                                             # scrolls and a globe on the lower shelf
        S.capsule(f"scroll{i}", (-0.55 + 0.22 * i, 0.4, 0.12), (-0.55 + 0.22 * i, 0.4, 0.12 + 0.001), 0.06, PAPER)
    S.sphere("globe", (0.55, 0.42, 0.22), (0.16, 0.16, 0.16), (0.55, 0.72, 0.62))
    carried = 1
    assert len(on_shelf) + carried == 6, "the six books of the library: Diophantus 1621 and 1670, Euclid, Heath, Viète, Œuvres"
    C.mac((-1.05, -0.35, 0), 0.42, facing=35, aim_r=(80, 0, 15), aim_l=(80, 0, -15))
    C.hold(S.box("carried", (0, 0, 0), (0.18, 0.06, 0.24), LEATHER, bevel=0.006), "mac-hand_r", (0.06, -0.05, 0.02))
    C.tla((1.15, 0.35, 0.0), 1.25, facing=-30, aim_r=(70, 10, 10), aim_l=(70, 10, -10), tail=30)
    scroll = S.box("checklist", (0, 0, 0), (0.32, 0.01, 0.42), PAPER, bevel=0.004)
    C.hold(scroll, "tla-arm_r", (-0.1, -0.3, -0.18))
    S.box("crate", (-1.5, 0.15, 0.12), (0.4, 0.3, 0.24), S.WOOD, bevel=0.01)
    S.box("tablet", (-1.5, 0.15, 0.25), (0.24, 0.16, 0.012), SLATE, rot=(0, 0, 14), bevel=0.004)
    S.box("tablet-glow", (-1.5, 0.15, 0.257), (0.21, 0.13, 0.002), CHIP, rot=(0, 0, 14), bevel=0)
    C.shot("fermat-margin-library", (0.0, -4.0, 1.5), (0.0, 0.25, 0.7), 36)


def fermat_margin_checker():
    """The checker: a little gate. Five old bronze coins have passed, five wait in a basket, one modern chip is set aside."""
    C.start()
    plants(4)
    TOP = S.bench(0.62, (2.8, 1.0))
    S.box("gate-l", (0.0, -0.05, TOP + 0.18), (0.05, 0.05, 0.36), S.WOOD_D, bevel=0.008)
    S.box("gate-r", (0.0, 0.25, TOP + 0.18), (0.05, 0.05, 0.36), S.WOOD_D, bevel=0.008)
    S.box("gate-top", (0.0, 0.1, TOP + 0.37), (0.06, 0.4, 0.05), S.WOOD, bevel=0.008)
    for k in range(4):
        S.box(f"gate-slat{k}", (0.0, -0.0 + k * 0.08, TOP + 0.12), (0.02, 0.02, 0.2), S.WOOD, bevel=0.004)
    passed = [(0.35 + 0.12 * (i % 3), 0.0 + 0.12 * (i // 3), TOP) for i in range(5)]
    waiting = [(-0.6 + 0.05 * (i % 3), 0.05 + 0.04 * (i // 3), TOP + 0.05 + 0.02 * i) for i in range(5)]
    for i, p in enumerate(passed):
        coin(f"passed{i}", *p)
    S.cyl("basket", (-0.55, 0.08, TOP + 0.07), 0.17, 0.14, C.WICKER)
    for i, p in enumerate(waiting):
        coin(f"wait{i}", *p)
    S.box("tray", (0.95, -0.25, TOP + 0.01), (0.3, 0.22, 0.02), SLATE, bevel=0.004)
    S.box("chip", (0.95, -0.25, TOP + 0.03), (0.09, 0.09, 0.02), CHIP, bevel=0.004)
    assert len(passed) == 5 and len(waiting) == 5, "five passed, five waiting, one set aside"
    C.mac((-0.2, -0.3, TOP), 0.42, facing=-10, aim_r=(75, 5, 25), aim_l=(30, 15, 0))
    C.tla((1.05, 0.85, 0.0), 1.25, facing=-32, aim_r=(60, 0, 10), tail=35)
    C.shot("fermat-margin-checker", (0.05, -3.8, 1.65), (0.1, 0.2, 0.85), 38)


def fermat_margin_descent():
    """Infinite descent: a staircase whose every step is two thirds of the one above, down to the floor, which it reaches."""
    C.start()
    plants(4)
    h, x, steps = 0.3, -1.3, []
    LIM = 0.045
    while h > LIM:
        steps.append(h)
        h *= 2 / 3
    assert all(b < a for a, b in zip(steps, steps[1:])) and len(steps) == 5, "five steps, each smaller than the one above"
    z = sum(steps)
    for i, s in enumerate(steps):
        w = 0.55 * (2 / 3) ** (i / 2)
        z -= s
        S.box(f"step{i}", (x + w / 2, 0.1, z + s / 2), (w, 0.9, s), S.WOOD if i % 2 else S.WOOD_D, bevel=0.01)
        x += w
    S.box("floor-mat", (x + 0.4, 0.1, 0.005), (0.8, 0.9, 0.01), (0.62, 0.38, 0.3), bevel=0.002)
    C.tla((-1.08, 0.1, sum(steps)), 1.0, facing=-55, aim_r=(30, 15, 0), aim_l=(30, 15, 0), tail=40)
    C.mac((x + 0.35, -0.2, 0.0), 0.42, facing=-40, aim_r=(70, 0, 40), aim_l=(20, 15, 0))
    C.shot("fermat-margin-descent", (0.1, -4.3, 1.75), (-0.2, 0.1, 0.85), 38)


def fermat_margin_judges():
    """The judges: three Mācrons on a bench hold up blank cards, two teal and one coral; Tlatoāni stands by the easel."""
    C.start()
    plants(4)
    S.box("judge-bench", (-0.45, 0.25, 0.3), (1.5, 0.4, 0.06), S.WOOD, bevel=0.01)
    for dx in (-1.1, 0.2):
        S.box(f"jb-leg{dx}", (dx, 0.25, 0.14), (0.06, 0.34, 0.28), S.WOOD_D, bevel=0.006)
    cards = [(-0.95, C.TEAL), (-0.45, (0.94, 0.5, 0.42)), (0.05, C.TEAL)]
    for i, (x, col) in enumerate(cards):
        C.mac((x, 0.25, 0.33), 0.42, prefix=f"j{i}", facing=-15 + 15 * i, aim_r=(160, 0, 5), aim_l=(160, 0, -5), mood="curious")
        S.box(f"card{i}", (x, 0.2, 1.02), (0.3, 0.015, 0.22), col, bevel=0.006)
    assert len(cards) == 3, "three judges on the bench"
    S.box("easel-a", (0.75, 0.65, 0.75), (0.05, 0.05, 1.5), S.WOOD_D, rot=(8, 0, 0), bevel=0.006)
    S.box("easel-b", (1.35, 0.65, 0.75), (0.05, 0.05, 1.5), S.WOOD_D, rot=(8, 0, 0), bevel=0.006)
    S.box("easel-board", (1.05, 0.58, 1.05), (0.72, 0.03, 0.56), PAPER, rot=(8, 0, 0), bevel=0.006)
    for i in range(5):
        S.box(f"easel-line{i}", (1.05, 0.555, 0.88 + 0.07 * i), (0.5, 0.004, 0.012), PAPER_D, rot=(8, 0, 0), bevel=0)
    C.tla((1.3, 0.15, 0.0), 1.2, facing=-40, aim_l=(65, 25, 10), tail=35)
    C.shot("fermat-margin-judges", (0.15, -4.0, 1.6), (0.2, 0.3, 0.85), 36)


def fermat_margin_observations():
    """The 48 observations: a cork board with 48 small notes in 6 rows of 8; Tlatoāni reads one, Mācron pins another."""
    C.start()
    plants(3, 2.3)
    W_, H_ = 2.0, 1.2
    S.box("cork", (0.0, 0.8, 1.25), (W_, 0.04, H_), CORK, bevel=0.012)
    S.box("frame", (0.0, 0.83, 1.25), (W_ + 0.08, 0.03, H_ + 0.08), S.WOOD_D, bevel=0.01)
    notes = [(-0.82 + 0.235 * c, 0.775, 0.8 + 0.18 * r) for r in range(6) for c in range(8)]
    assert len(notes) == 48, "forty-eight observations"
    for i, (x, y, z) in enumerate(notes):
        S.box(f"note{i}", (x, y, z), (0.17, 0.006, 0.12), PAPER if i % 5 else PAPER_D, rot=(0, 3 * ((i % 3) - 1), 0), bevel=0.002)
        S.sphere(f"pin{i}", (x, y - 0.01, z + 0.045), (0.012,) * 3, PIN)
    S.box("stool", (-1.25, 0.45, 0.25), (0.35, 0.35, 0.5), S.WOOD, bevel=0.01)
    C.mac((-1.25, 0.45, 0.5), 0.42, facing=-20, aim_r=(120, 0, -20), aim_l=(30, 15, 0))
    C.tla((1.25, 0.3, 0.0), 1.25, facing=-25, aim_r=(70, 10, 20), tail=30)
    lens = S.cyl("magnifier", (0, 0, 0), 0.07, 0.01, (0.8, 0.92, 0.94))
    C.hold(lens, "tla-arm_r", (0, -0.3, -0.12))
    C.shot("fermat-margin-observations", (0.1, -4.0, 1.5), (0.1, 0.4, 1.05), 36)


SCENES = {k.replace("_", "-"): v for k, v in list(globals().items()) if k.startswith("fermat_margin") and callable(v)}
if __name__ == "__main__":
    os.makedirs(OUT, exist_ok=True)
    for name in args[1:] or list(SCENES):
        SCENES[name]()
        print("ok:blockout", name)
