"""The lookout at the edge of the garden, for the seven pictures of `millennium`: terrace, wall, telescope, both friends, and the wide land far below.

    lookout.run(NAME, build)              # build() calls ground() and friends(), draws the far thing and returns the dict of hero.run

Hills, water, haze and paths belong to the painter: they are in the bare layout and not in the layer. `run` checks that the layer keeps GAP pixels from both friends, the
telescope and the spyglass, for a painter never draws them exactly where the layout has them.
The camera is the same in all seven. The far things are 30 to 80 units away, the friends 6. Both friends are on the garden side of the wall (checked).
"""
import json
import math
import os

import bpy  # noqa: F401  (before mathutils)
import numpy as np
from mathutils import Vector

import blockout_classics as C
import courtyard as Y
import exact
import figures as F
import hero
import scene as S

WALL, LAND, BRASS, STONE = 0.55, -12.0, (0.84, 0.64, 0.28), ((0.82, 0.78, 0.69), (0.78, 0.74, 0.65))
CAM = ((0.0, -6.5, 2.6), (0.0, 0.0, 1.42), 41)              # ten degrees down
LIGHT = (-0.45, -0.45, 0.8)
DAY = (0.86, 0.90, 0.92)
GAP = 40                                                    # pixels


def ground(color=(0.66, 0.76, 0.68), sky=DAY, gate=None):
    C.start(False)
    C.SKY = sky
    S.box("terrace", (0, -2.0, -0.1), (16, 5.4, 0.2), (0.86, 0.78, 0.62), bevel=0)
    parts = [(-8, 8)] if gate is None else [(-8, gate - 0.36), (gate + 0.36, 8)]
    for n, (a, b) in enumerate(parts):
        S.box(f"wall{n}", ((a + b) / 2, WALL, 0.27), (b - a, 0.34, 0.54), (0.74, 0.70, 0.62), bevel=0.02)
        k = round((b - a) / 0.84)
        for i in range(k):
            w = (b - a) / k
            S.box(f"cap{n}-{i}", (a + (i + 0.5) * w, WALL, 0.57), (w - 0.02, 0.42, 0.08), STONE[i % 2], bevel=0.02)
    S.box("land", (0, 70, LAND - 0.05), (400, 138, 0.1), color, bevel=0)


def friends(aim, spy=True, tla=-1.75, mac=1.95):
    """Tlatoāni at the telescope on the left, Mācron on the wall at the right. Both look at `aim`."""
    x, y = tla + 0.47, -0.20
    top = Vector((x, y, 0.84))
    for a in (90, 210, 330):
        S.capsule(f"stand{a}", (x + 0.26 * math.cos(math.radians(a)), y + 0.26 * math.sin(math.radians(a)), 0), top, 0.018, (0.46, 0.32, 0.20))
    d, up = (Vector(aim) - top).normalized(), Vector((0, 0, 0.05))
    S.capsule("scope-a", top - 0.36 * d + up, top + 0.10 * d + up, 0.042, BRASS)
    S.capsule("scope-b", top + 0.08 * d + up, top + 0.52 * d + up, 0.058, BRASS)
    S.capsule("scope-c", top + 0.50 * d + up, top + 0.55 * d + up, 0.068, (0.70, 0.50, 0.20))
    C.tla((tla, -0.42, 0), 1.25, facing=118, aim_r=(20, 14, 0), tail=-30)
    bpy.data.objects["tla-head"].rotation_euler.z += math.radians(-64)
    body = bpy.data.objects["tla-body"]
    print("hands left", Y.reach(-1, tuple(top - 0.30 * d + Vector((0, 0, 0.07)))))
    F.rod("strap", body, (0.10, -0.13, 0.70), (-0.20, -0.17, 0.42), 0.014, 0.014, (0.50, 0.38, 0.24))
    F.rbox("satchel", body, (-0.24, -0.08, 0.36), (0.07, 0.05, 0.075), 0.02, (0.74, 0.62, 0.42))
    C.mac((mac, WALL - 0.04, 0.61), 0.52, facing=-128, aim_r=(20, 14, 0), aim_l=(100, -10, 0), mood="curious")
    if spy:
        h = Y.world("mac-hand_l")
        e = (Vector(aim) - h).normalized()
        S.capsule("spy-a", h - 0.07 * e, h + 0.05 * e, 0.020, BRASS)
        S.capsule("spy-b", h + 0.04 * e, h + 0.16 * e, 0.028, BRASS)
    assert Y.world("tla-body").y < WALL and Y.world("mac-body").y <= WALL, "both on the garden side"


def mist(name, y0, y1, h0, h1, first, last, n=6):
    """Sheets of mist, one behind the other, each higher than the one before it. The tones go from `first` to `last`."""
    names = []
    for i in range(n):
        t = i / (n - 1)
        y, h = y0 + (y1 - y0) * t, h0 + (h1 - h0) * t
        top = [(75 - 1.5 * k, LAND + h * (1 + 0.10 * math.sin(0.11 * k * (1 + 0.3 * i) + 2.3 * i) + 0.05 * math.sin(0.31 * k + i))) for k in range(101)]
        names.append(Y.front(f"{name}{i}", [(-75, LAND), (75, LAND)] + top, y, y + 0.05, tuple(a + (b - a) * t for a, b in zip(first, last))).name)
    return names


def flat(name, pts, color, z=0.0):
    """A flat shape on the land, from its outline."""
    return Y.mesh(name, [(x, y, LAND + z) for x, y in pts], [tuple(range(len(pts)))], color).name


class Slope:
    """A hillside that leans towards us. (u, v) are lengths on it, h is a height above it."""

    def __init__(self, x, y, z, deg):
        self.o, w = Vector((x, y, z)), math.radians(deg)
        self.v, self.n = Vector((0, math.cos(w), math.sin(w))), Vector((0, -math.sin(w), math.cos(w)))

    def at(self, u, v, h=0.0):
        return self.o + Vector((u, 0, 0)) + v * self.v + h * self.n

    def hill(self, a, b, color):
        """The hill itself: a rounded plate on the slope, with its foot on the land."""
        ring = []
        for i in range(64):
            w = 2 * math.pi * i / 64
            c, s = math.cos(w), math.sin(w)
            ring.append((a * math.copysign(abs(c) ** 0.42, c), b * math.copysign(abs(s) ** 0.42, s)))
        top = [self.at(u, v, -0.02) for u, v in ring]
        foot = [Vector((self.o.x + 1.35 * u, self.at(0, v).y + 0.35 * v, LAND)) for u, v in ring]
        f = [tuple(range(64))] + [(i, 64 + i, 64 + (i + 1) % 64, (i + 1) % 64) for i in range(64)]
        return Y.mesh("hill", top + foot, f, color).name

    def beam(self, name, p, q, w, h, color):
        """A straight block on the slope from p to q, w wide and h high."""
        p, q = Vector(p), Vector(q)
        d = (q - p).normalized()
        s = Vector((-d.y, d.x)) * w / 2
        e = d * w / 2
        c = [p - e + s, p - e - s, q + e - s, q + e + s]
        v = [self.at(k.x, k.y, 0) for k in c] + [self.at(k.x, k.y, h) for k in c]
        return Y.mesh(name, v, [(3, 2, 1, 0), (4, 5, 6, 7)] + [(i, (i + 1) % 4, 4 + (i + 1) % 4, 4 + i) for i in range(4)], color).name


def _blur(a, r):
    """A soft blur: three box blurs, each r pixels to every side."""
    for _ in range(3):
        for ax in (0, 1):
            p = np.pad(a, [(r + 1, r) if k == ax else (0, 0) for k in (0, 1)])
            c = np.cumsum(p, axis=ax, dtype=np.float64)
            n = a.shape[ax]
            a = (np.take(c, range(2 * r + 1, 2 * r + 1 + n), ax) - np.take(c, range(n), ax)) / (2 * r + 1)
    return a


def _rim(m):
    """The pixels of m that have a neighbour outside it, as (row, column)."""
    p = np.pad(m, 1)
    return np.argwhere(m & ~(p[:-2, 1:-1] & p[2:, 1:-1] & p[1:-1, :-2] & p[1:-1, 2:])).astype(np.float32)


def run(name, build, after=None, fade=(), glow=None, on=None):
    """hero.run, and then the soft parts of the layer.

    `fade` is a list of (row0, row1): the layer is gone at row0 and whole at row1. `glow` is (colour, radius in pixels, strength): a soft light round everything in the layer.
    `on` names the hill on which everything of the layer stands: at least GAP pixels of it must be seen round the layer, for a painter moves the edge of a hill a little.
    The layout is then made again from the bare layout and the layer, so that the two always agree.
    """
    hero.run(name, build, CAM, LIGHT, after)
    f = {k: os.path.join(C.OUT, f"{name}{k}.png") for k in ("", "-bare", "-overlay", "-mask", "-who")}
    over, bare = exact._pixels(f["-overlay"]), exact._pixels(f["-bare"])
    rgb, a = over[..., :3], over[..., 3].copy()
    if glow:
        colour, r, strength = glow
        b = _blur(a, r)
        soft = np.clip(b / b.max() * strength, 0, 1) * (1 - a)
        t = a + soft
        rgb = np.where(t[..., None] > 0, (rgb * a[..., None] + np.array(colour) * soft[..., None]) / np.maximum(t, 1e-6)[..., None], rgb)
        a = np.where(t < 0.01, 0, t)
    y = np.arange(S.H)[:, None]
    for y0, y1 in fade:
        k = np.clip((y - y0) / (y1 - y0), 0, 1)
        a = a * k * k * (3 - 2 * k)
    one = np.ones_like(a)
    exact._save(f["-overlay"], np.dstack([rgb, a]))
    exact._save(f["-mask"], np.dstack([a, a, a, one]))
    exact._save(f[""], np.dstack([rgb * a[..., None] + bare[..., :3] * (1 - a[..., None]), one]))
    who = {o.name: (1, 1, 1) for o in bpy.context.scene.objects if o.name.startswith(("tla", "mac", "stand", "scope", "spy", "strap", "satchel"))}
    seen = exact._flat(f["-who"], who, "OFF")[..., 0] > 0.5
    os.remove(f["-who"])
    P = _rim(a > 0.02)
    near = lambda Q: min(float(np.sqrt(((P[i:i + 500, None] - Q[None]) ** 2).sum(2).min())) for i in range(0, len(P), 500))
    gap, more = near(_rim(seen)), {}
    if on:
        for o in bpy.context.scene.objects:
            o.hide_render = o.name != on
        hill = exact._flat(f["-who"], {on: (1, 1, 1)}, "OFF")[..., 0] > 0.5
        os.remove(f["-who"])
        assert not (~hill & (a > 0.02)).any(), "all of the layer is in front of the hill"
        more["hillRoundTheLayer_px"] = round(near(_rim(~hill)))
        print("hill round the layer:", more["hillRoundTheLayer_px"], "px")
        assert more["hillRoundTheLayer_px"] >= GAP, "too little of the hill round the layer"
    ys, xs = np.nonzero(a > 0.02)
    print(f"gap {gap:.0f} px; the layer is at x {xs.min()} to {xs.max()}, y {ys.min()} to {ys.max()}")
    assert gap >= GAP, "the layer is too near to a friend, the telescope or the spyglass"
    p = os.path.join(C.OUT, "counts.json")
    with open(p) as g:
        out = json.load(g)
    out.update(**more, gapToTheFriends_px=round(gap), layerBox_px=[int(v) for v in (xs.min(), ys.min(), xs.max(), ys.max())])
    with open(p, "w") as g:
        json.dump(out, g, indent=1)
