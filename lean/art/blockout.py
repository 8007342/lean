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

    # Mācron (toy-sized, right of the ring) holding an eighth pot up to the
    # ring's right-hand outer pots, where there is no room
    mx, my = 1330, 720
    d.rounded_rectangle([mx - 45, my - 70, mx + 45, my + 40], radius=18, fill=CREAM)  # body
    d.rounded_rectangle([mx - 50, my - 160, mx + 50, my - 76], radius=20, fill=CREAM)  # head
    d.rounded_rectangle([mx - 38, my - 148, mx + 38, my - 90], radius=14, fill=SCREEN)  # screen face
    ellipse(d, mx - 15, my - 120, 7, 9, CYAN)
    ellipse(d, mx + 15, my - 120, 7, 9, CYAN)
    d.line([mx, my - 160, mx, my - 195], fill=CREAM, width=6)  # antenna
    ellipse(d, mx, my - 200, 11, 11, ORB)
    d.rectangle([mx - 34, my + 40, mx - 14, my + 80], fill=CREAM)  # legs
    d.rectangle([mx + 14, my + 40, mx + 34, my + 80], fill=CREAM)
    # the extra pot, held up and pressed against the ring from the right
    ex, ey = 1130, 470  # lifted over the gap between the two right-hand pots
    d.line([mx - 45, my - 40, ex + 40, ey + 60], fill=CREAM, width=16)  # arms
    d.line([mx - 45, my - 10, ex + 50, ey + 90], fill=CREAM, width=16)
    pot(d, ex, ey, r, 120, EXTRA_POT, EXTRA_RIM)  # the same size as the seven

    # Tlatoāni, much bigger, left of the bench, looking at the ring: one tail
    tx, ty = 300, 560
    d.polygon([(tx - 30, ty + 200), (tx - 200, ty + 330), (tx - 140, ty + 340), (tx + 10, ty + 240)], fill=PINK)  # the one tail
    d.rounded_rectangle([tx - 105, ty - 60, tx + 105, ty + 260], radius=70, fill=TUNIC)  # tunic body
    d.rectangle([tx - 105, ty + 60, tx + 105, ty + 90], fill=TEAL)  # teal band
    ellipse(d, tx, ty - 150, 120, 105, PINK)  # head
    for side in (-1, 1):  # three gill fronds a side
        for k in range(3):
            gx = tx + side * (115 + 15 * k)
            gy = ty - 210 + 45 * k
            ellipse(d, gx, gy, 32, 14, (226, 110, 130))
    ellipse(d, tx - 40, ty - 165, 12, 14, SCREEN)  # eyes, turned toward the ring
    ellipse(d, tx + 45, ty - 165, 12, 14, SCREEN)
    d.line([tx + 95, ty + 0, tx + 230, ty - 30], fill=PINK, width=26)  # arm, pointing at the ring
    return img


SCENES = {"erdos-1084-easy-upper-d2": seven_pots}

if __name__ == "__main__":
    out = sys.argv[1]
    for name in sys.argv[2:] or list(SCENES):
        os.makedirs(os.path.join(out, name), exist_ok=True)
        path = os.path.join(out, name, "layout.png")
        SCENES[name]().save(path, optimize=True)
        print(path, os.path.getsize(path))
