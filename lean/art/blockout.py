"""Flat block-outs for the lean.tlatoani.net pictures (plan/art-brief.md).

One flat colour per object, simple shapes, exact counts and contacts, so an
image-edit model can start from a layout that is already true.

    python3 lean/art/blockout.py OUT_DIR [scene ...]

Perspective: a view from slightly above is an affine squash of the bench
plane (y * TILT). An affine map keeps tangency, so circles that touch on
the bench still touch as ellipses in the picture; the checks below run on
the bench-plane geometry before it is drawn.
"""
import math
import os
import sys

from PIL import Image, ImageDraw

W, H = 1600, 1000
TILT = 0.45  # cos of the view angle: ~63 degrees from straight down

BG, WALL = (236, 226, 208), (214, 196, 170)
BENCH, BENCH_EDGE = (166, 112, 66), (120, 78, 44)
POT, POT_RIM, SOIL = (196, 104, 62), (222, 134, 88), (92, 62, 40)
EXTRA_POT, EXTRA_RIM = (176, 92, 54), (210, 122, 78)
PINK, TUNIC, TEAL = (240, 150, 152), (238, 226, 200), (40, 110, 104)
CREAM, SCREEN, CYAN, ORB = (240, 232, 214), (24, 28, 36), (70, 230, 222), (90, 220, 230)


def ellipse(d, cx, cy, rx, ry, fill):
    d.ellipse([cx - rx, cy - ry, cx + rx, cy + ry], fill=fill)


def pot(d, sx, sy, r, height, body, rim):
    """A round pot standing at screen (sx, sy) = centre of its rim."""
    ry = r * TILT
    taper = 0.8
    # body: trapezoid from the rim down to a narrower base, closed by ellipses
    d.polygon([(sx - r, sy), (sx + r, sy), (sx + r * taper, sy + height), (sx - r * taper, sy + height)], fill=body)
    ellipse(d, sx, sy + height, r * taper, ry * taper, body)
    ellipse(d, sx, sy, r, ry, rim)
    ellipse(d, sx, sy, r * 0.86, ry * 0.86, SOIL)


def seven_pots():
    img = Image.new("RGB", (W, H), BG)
    d = ImageDraw.Draw(img)
    d.rectangle([0, 0, W, 330], fill=WALL)
    # Tlatoāni behind the bench (drawn first, the bench hides the rest)
    tlatoani(d, 260, 300, 1.0, arm_to=(470, 330))
    # bench top, seen from above, and its front edge
    d.polygon([(140, 330), (1460, 330), (1560, 900), (40, 900)], fill=BENCH)
    d.rectangle([40, 900, 1560, 960], fill=BENCH_EDGE)

    r = 110  # pot radius on the bench plane
    cx, cy = 760, 0  # middle pot, bench-plane coordinates
    centres = [(cx, cy)] + [(cx + 2 * r * math.cos(k * math.pi / 3), cy + 2 * r * math.sin(k * math.pi / 3)) for k in range(6)]

    # "Must be true", checked on the bench plane before drawing
    assert len(centres) == 7
    for (x, y) in centres[1:]:
        assert abs(math.hypot(x - cx, y - cy) - 2 * r) < 1e-9, "each outer pot touches the middle one"
    for i in range(1, 7):
        for j in range(i + 1, 7):
            dist = math.hypot(centres[i][0] - centres[j][0], centres[i][1] - centres[j][1])
            assert dist >= 2 * r - 1e-9, "no two pots overlap"
    # the gap: every direction from the middle pot is blocked, so an eighth
    # equal pot touching the middle one would overlap one of the six
    for deg in range(360):
        a = math.radians(deg)
        ex, ey = cx + 2 * r * math.cos(a), cy + 2 * r * math.sin(a)
        assert min(math.hypot(ex - x, ey - y) for (x, y) in centres[1:]) < 2 * r - 1e-6

    def screen(x, y):
        return x, 610 + y * TILT

    # back to front, so nearer pots overlap farther ones
    for (x, y) in sorted(centres, key=lambda p: p[1]):
        sx, sy = screen(x, y)
        pot(d, sx, sy, r, 120, POT, POT_RIM)

    # the extra pot, the same size, lifted clear of the ring: it hides no pot
    ex, ey = 1290, 400
    assert ex - r > screen(cx + 3 * r, 0)[0] + 20, "the extra pot is clear of the ring"
    pot(d, ex, ey, r, 120, EXTRA_POT, EXTRA_RIM)
    macron(d, 1440, 760, 1.0, arms_to=(ex + 60, ey + 80))
    return img


def tlatoani(d, x, y, s=1.0, arm_to=None, tail_side=-1):
    """Tlatoāni from (x, y) = the centre of the tunic's top; one tail."""
    def S(v):
        return v * s
    d.polygon([(x + tail_side * S(30), y + S(220)), (x + tail_side * S(210), y + S(330)),
               (x + tail_side * S(150), y + S(345)), (x - tail_side * S(10), y + S(260))], fill=PINK)
    d.rounded_rectangle([x - S(105), y - S(60), x + S(105), y + S(260)], radius=int(S(70)), fill=TUNIC)
    d.rectangle([x - S(105), y + S(60), x + S(105), y + S(90)], fill=TEAL)
    ellipse(d, x, y - S(150), S(120), S(105), PINK)
    for side in (-1, 1):
        for k in range(3):
            ellipse(d, x + side * S(115 + 15 * k), y - S(210 - 45 * k), S(32), S(14), GILL)
    ellipse(d, x - S(40), y - S(165), S(12), S(14), SCREEN)
    ellipse(d, x + S(45), y - S(165), S(12), S(14), SCREEN)
    if arm_to:
        d.line([x + S(95), y, *arm_to], fill=PINK, width=int(S(26)))


def macron(d, x, y, s=1.0, arms_to=None):
    """Mācron from (x, y) = the centre of his body; toy-sized, one antenna orb."""
    def S(v):
        return v * s
    d.rounded_rectangle([x - S(45), y - S(70), x + S(45), y + S(40)], radius=int(S(18)), fill=CREAM)
    d.rounded_rectangle([x - S(50), y - S(160), x + S(50), y - S(76)], radius=int(S(20)), fill=CREAM)
    d.rounded_rectangle([x - S(38), y - S(148), x + S(38), y - S(90)], radius=int(S(14)), fill=SCREEN)
    ellipse(d, x - S(15), y - S(120), S(7), S(9), CYAN)
    ellipse(d, x + S(15), y - S(120), S(7), S(9), CYAN)
    d.line([x, y - S(160), x, y - S(195)], fill=CREAM, width=int(S(6)))
    ellipse(d, x, y - S(200), S(11), S(11), ORB)
    d.rectangle([x - S(34), y + S(40), x - S(14), y + S(80)], fill=CREAM)
    d.rectangle([x + S(14), y + S(40), x + S(34), y + S(80)], fill=CREAM)
    if arms_to:
        d.line([x - S(45), y - S(40), *arms_to], fill=CREAM, width=int(S(16)))
        d.line([x - S(45), y - S(10), arms_to[0], arms_to[1] + S(30)], fill=CREAM, width=int(S(16)))


GILL = (226, 110, 130)
RIBBONS = [(214, 64, 70), (240, 180, 40), (60, 140, 210), (120, 180, 80), (160, 90, 190)]
SEED, TRAY, TRAY_IN = (250, 236, 180), (150, 104, 64), (110, 76, 46)


def seed_trays():
    img = Image.new("RGB", (W, H), BG)
    d = ImageDraw.Draw(img)
    d.rectangle([0, 0, W, 360], fill=WALL)
    tlatoani(d, 260, 330, 1.0, arm_to=(420, 300))  # behind the bench, counting
    d.polygon([(120, 420), (1480, 420), (1560, 900), (40, 900)], fill=BENCH)
    d.rectangle([40, 900, 1560, 960], fill=BENCH_EDGE)
    rows, cols = 2, 3
    trays = []  # (x, y, ribbon or None)
    for i, c in enumerate(RIBBONS):
        trays.append((380 + (i % 3) * 250, 500 + (i // 3) * 200, c))
    held = (1300, 520, None)  # the last tray, in a Mācron's hands
    trays.append(held)
    seeds = {t: rows * cols for t in trays}
    assert len(set(seeds.values())) == 1, "every tray holds the same number of seeds"
    assert sum(1 for t in trays if t[2] is None) == 1, "exactly one tray has no ribbon"
    assert len({t[2] for t in trays if t[2]}) == len(RIBBONS), "every colour is used once: none left"
    for (x, y, c) in trays:
        d.rounded_rectangle([x - 100, y - 60, x + 100, y + 60], radius=10, fill=TRAY)
        d.rectangle([x - 86, y - 46, x + 86, y + 46], fill=TRAY_IN)
        for rr in range(rows):
            for cc in range(cols):
                ellipse(d, x - 50 + cc * 50, y - 20 + rr * 40, 12, 10, SEED)
        if c:
            d.rectangle([x - 100, y - 10, x + 100, y + 10], fill=c)
            d.polygon([(x + 100, y), (x + 140, y - 25), (x + 140, y + 25)], fill=c)  # the bow tail
    # three Mācrons (at most five): two tying ribbons, one holding the last tray
    macron(d, 1000, 780, 0.9)
    macron(d, 860, 880, 0.9)
    macron(d, 1470, 720, 1.0, arms_to=(1400, 540))
    return img


def chessboard():
    img = Image.new("RGB", (W, H), BG)
    d = ImageDraw.Draw(img)
    # the far side: only fog, nobody in it
    d.rectangle([0, 0, W, 560], fill=(214, 220, 226))
    for (x, y, rx, ry) in [(300, 300, 380, 160), (800, 260, 460, 180), (1300, 320, 400, 170), (800, 450, 620, 130)]:
        ellipse(d, x, y, rx, ry, (232, 236, 240))
    d.rectangle([0, 560, W, H], fill=BENCH_EDGE)  # the near floor
    d.polygon([(420, 500), (1180, 500), (1300, 760), (300, 760)], fill=BENCH)  # table
    # the board: 8 x 8 squares in perspective, front edge nearest the friends
    n, squares = 8, 0
    x0t, x1t, yt, x0b, x1b, yb = 500, 1100, 520, 440, 1160, 720
    for i in range(n):
        for j in range(n):
            def p(u, v):
                y = yt + (yb - yt) * v
                return (x0t + (x0b - x0t) * v) + ((x1t + (x1b - x1t) * v) - (x0t + (x0b - x0t) * v)) * u, y
            col = (238, 222, 190) if (i + j) % 2 == 0 else (110, 74, 48)
            d.polygon([p(i / n, j / n), p((i + 1) / n, j / n), p((i + 1) / n, (j + 1) / n), p(i / n, (j + 1) / n)], fill=col)
            squares += 1
    assert squares == 64
    # both friends on the SAME (near) side, backs half to us, facing the fog
    tlatoani(d, 300, 780, 0.9, arm_to=(440, 700))  # beside the board, it stays whole
    macron(d, 1050, 860, 1.0, arms_to=(960, 740))
    return img


KINDS = [(214, 64, 70), (240, 180, 40), (60, 140, 210), (120, 180, 80)]
STONE, WATER = (150, 150, 140), (150, 200, 210)


def stepping_stones():
    img = Image.new("RGB", (W, H), WATER)
    d = ImageDraw.Draw(img)
    d.rectangle([0, 0, W, 260], fill=(200, 226, 214))  # far bank
    # stones along a curve; seed kinds per stone: one stone has two new kinds
    stones = [(220, 760, [0]), (470, 690, []), (720, 640, [1, 2]), (970, 610, [3]), (1220, 590, []), (1440, 570, [0])]
    two = [s for s in stones if len(s[2]) == 2]
    assert len(two) == 1 and len(set(two[0][2])) == 2, "exactly one stone with two different seeds"
    assert all(len(s[2]) <= 1 for s in stones if s not in two), "the others hold one or none"
    for (x, y, kinds) in stones:
        ellipse(d, x, y, 105, 42, STONE)
        for k, kind in enumerate(kinds):
            ellipse(d, x - 30 * (len(kinds) - 1) + 60 * k, y - 6, 22, 16, KINDS[kind])
    # Mācron on the two-seed stone, with a basket, delighted
    macron(d, 470, 610, 1.0, arms_to=(560, 600))  # on the stone before it, looking at it
    d.rounded_rectangle([340, 560, 410, 620], radius=12, fill=(190, 150, 90))  # basket
    return img


CRATE, CRATE_IN, DROP, JAR = (180, 132, 80), (130, 92, 54), (255, 232, 140), (200, 230, 236)


def crates():
    img = Image.new("RGB", (W, H), BG)
    d = ImageDraw.Draw(img)
    d.rectangle([0, 0, W, 420], fill=WALL)
    d.rectangle([0, 420, W, H], fill=(196, 170, 130))  # floor
    # a row into the distance to the right; each crate bigger than all before
    # it together, each drop smaller; the row runs off the frame into haze
    sizes, drops, x = [], [], 460
    side, drop = 40.0, 60.0
    while x < W + 200:
        sizes.append(side)
        drops.append(drop)
        d.rectangle([x, 760 - side, x + side, 760], fill=CRATE)
        d.rectangle([x + side * 0.12, 760 - side * 0.88, x + side * 0.88, 760 - side * 0.2], fill=CRATE_IN)
        ellipse(d, x + side + 24, 760 - drop / 2, drop * 0.35, drop / 2, DROP)
        x += side + 70
        side *= 1.6
        drop *= 0.6
    assert all(b > a for a, b in zip(sizes, sizes[1:])), "crates only grow"
    assert all(b < a for a, b in zip(drops, drops[1:])), "drops only shrink"
    assert x > W, "the row runs off the frame: it does not end"
    d.rectangle([W - 160, 0, W, H], fill=(226, 218, 204))  # haze where the row continues
    # Tlatoāni at the near end, watching the drops gather in a glass jar
    tlatoani(d, 230, 560, 0.85, arm_to=(370, 640))
    d.rounded_rectangle([320, 640, 420, 780], radius=16, fill=JAR)
    ellipse(d, 370, 740, 30, 26, DROP)
    return img


DUSK, GLOW = (90, 80, 120), (255, 214, 110)


def glowing_path():
    img = Image.new("RGB", (W, H), DUSK)
    d = ImageDraw.Draw(img)
    d.rectangle([0, 0, W, 380], fill=(232, 150, 120))  # dusk sky
    d.rectangle([0, 380, W, H], fill=(70, 90, 70))
    # stones from the near edge to the vanishing point: the path does not end
    vx, vy, k = 800, 380, 0
    glowing = {2, 6, 11}
    t, macron_at = 1.0, 3
    stones = []
    while t > 0.02:
        y = vy + (H - 40 - vy) * t
        stones.append((vx, y, t, k in glowing))
        t *= 0.78
        k += 1
    assert any(g for i, (_, _, _, g) in enumerate(stones) if i > macron_at), "a glowing stone is ahead of Mācron"
    for (x, y, t, g) in stones:
        ellipse(d, x, y, 150 * t, 50 * t, GLOW if g else (150, 150, 140))
    mx, my, mt = stones[macron_at][0], stones[macron_at][1], stones[macron_at][2]
    macron(d, mx + 260 * mt, my - 40 * mt, 0.9 * max(mt, 0.5))  # beside the path, not on it
    return img


SCENES = {
    "erdos-1084-easy-upper-d2": seven_pots,
    "erdos-835": seed_trays,
    "centilean": chessboard,
    "erdos-889-v0-gt-1": stepping_stones,
    "erdos-269-infinite": crates,
    "example-exists-prime-ge": glowing_path,
}

if __name__ == "__main__":
    out = sys.argv[1]
    for name in sys.argv[2:] or list(SCENES):
        os.makedirs(os.path.join(out, name), exist_ok=True)
        path = os.path.join(out, name, "layout.png")
        SCENES[name]().save(path, optimize=True)
        print(path, os.path.getsize(path))
