"""Block-out for scene 2 of `ns-space-frictionless-short`: one cloth over both globes, and a sealed letter beside them.

    blender-python lean/art/tools/blockout_ns_space_frictionless_short_scene_2.py OUT_DIR

After the time T the theorem is silent. The cloth is one surface that lies at least a finger above both globes everywhere (asserted). The
letter is closed: one whole seal and no writing.
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import blockout_ns_space_frictionless_short as H  # noqa: E402  (the hero: its room and globes)
import courtyard as Y  # noqa: E402
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-space-frictionless-short-scene-2"
BALLS = [(Vector((-0.55, -0.1, 0)), 0.235), (Vector((0.14, -0.1, 0)), 0.165)]      # the two globes under the cloth: foot, radius
MID, HALF = Vector((-0.24, -0.1, 0)), (0.76, 0.35)                                 # the cloth on the table
CLOTH, PAPER, PAPER_D, WAX, WAX_D = (0.2, 0.5, 0.52), (0.97, 0.94, 0.86), (0.8, 0.74, 0.62), (0.7, 0.13, 0.15), (0.55, 0.08, 0.1)


def drape(x, y):
    """Height of the cloth above the table."""
    z = 0.006
    for foot, r in BALLS:
        dx, dy = x - foot.x, y - foot.y
        a, R, mid = math.atan2(dy, dx), r + 0.014, 0.09 + r * 0.95
        d = math.hypot(dx, dy) / (1 + (0.045 * math.sin(9 * a + r * 40)) * min(1.0, (math.hypot(dx, dy) / R) ** 4))
        if d < 0.94 * R:
            h = mid + math.sqrt(R * R - d * d)
        else:                                                # below the widest place the cloth falls and spreads a little
            t = (d - 0.94 * R) / 0.1
            h = (mid + 0.341 * R) * (1 - t) ** 1.6 if t < 1 else 0
        z = max(z, h)
    (a, ra), (b, rb) = BALLS                                 # between the globes the same cloth hangs across
    s = (x - a.x) / (b.x - a.x)
    if 0 < s < 1:
        top = (0.09 + 1.6 * ra) * (1 - s) + (0.09 + 1.6 * rb) * s - 0.75 * s * (1 - s)
        z = max(z, top * max(0.0, 1 - (abs(y - a.y) / 0.24) ** 2))
    return z


def cloth():
    n, m = 90, 260
    vs = [(MID.x, MID.y, H.TOP + drape(MID.x, MID.y))]
    for i in range(1, n + 1):
        for k in range(m):
            a = 2 * math.pi * k / m
            q = i / n * (1 + 0.035 * math.sin(11 * a) * (i / n) ** 3)
            c, s = math.cos(a), math.sin(a)
            x, y = MID.x + HALF[0] * q * math.copysign(abs(c) ** 0.75, c), MID.y + HALF[1] * q * math.copysign(abs(s) ** 0.75, s)
            vs.append((x, y, H.TOP + drape(x, y)))
    fs = [(0, 1 + k, 1 + (k + 1) % m) for k in range(m)]
    fs += [(1 + (i - 1) * m + k, 1 + i * m + k, 1 + i * m + (k + 1) % m, 1 + (i - 1) * m + (k + 1) % m) for i in range(1, n) for k in range(m)]
    me = bpy.data.meshes.new("cloth")
    me.from_pydata(vs, [], fs)
    o = bpy.data.objects.new("cloth", me)
    bpy.context.scene.collection.objects.link(o)
    S._finish(o, "cloth", CLOTH)
    for p in me.polygons:
        p.use_smooth = True
    mod = o.modifiers.new("smooth", "SMOOTH")
    mod.factor, mod.iterations = 0.5, 3
    for foot, r in BALLS:                                    # nothing of a globe looks out
        for i in range(12):
            for k in range(48):
                a, q = 2 * math.pi * k / 48, r * i / 11.5
                x, y = foot.x + q * math.cos(a), foot.y + q * math.sin(a)
                assert drape(x, y) > 0.09 + r * 0.95 + math.sqrt(r * r - q * q) + 0.001, "the globe is covered"


def letter():
    """A folded letter that leans on a small stand, with a whole seal."""
    c, tilt = Vector((0.74, -0.27, H.TOP + 0.1)), math.radians(52)
    turn = math.radians(-6)
    ex = Vector((math.cos(turn), math.sin(turn), 0))
    ey = Vector((-math.sin(turn) * math.cos(tilt), math.cos(turn) * math.cos(tilt), math.sin(tilt)))
    nn = ex.cross(ey)
    q = lambda u, v, h=0.0: c + ex * u + ey * v + nn * h
    W, V = 0.17, 0.115
    C.poly("letter", [q(-W, -V), q(W, -V), q(W, V), q(-W, V)], PAPER, 0.01)
    for k, (a, b) in enumerate((((-W, V), (0, -0.02)), ((W, V), (0, -0.02)), ((-W, -V), (-0.035, 0.012)), ((W, -V), (0.035, 0.012)))):
        S.capsule(f"letter-fold{k}", q(*a, 0.006), q(*b, 0.006), 0.0022, PAPER_D)
    rot = nn.to_track_quat("Z", "Y").to_euler()
    o = S.cyl("letter-seal", q(0, -0.015, 0.012), 0.036, 0.014, WAX, verts=48)
    o.rotation_euler = rot
    C.torus("letter-seal-rim", q(0, -0.015, 0.019), 0.024, 0.0035, WAX_D, rot=tuple(math.degrees(v) for v in rot))
    back = q(0, -V, 0)
    S.box("letter-stand", (c.x + 0.012, c.y + 0.075, H.TOP + 0.045), (0.2, 0.05, 0.09), H.OAK, rot=(0, 0, -6), bevel=0.006)
    assert back.z > H.TOP
    return [o.name for o in bpy.data.objects if o.name.startswith("letter")]


def build():
    C.start(False)
    H.room()
    cloth()
    over = letter()
    S.box("step", (-0.95, 1.0, 0.2), (1.4, 0.46, 0.4), H.OAK, bevel=0.012)
    C.tla((-1.17, 0.98, 0.4), 1.0, facing=6, aim_r=(20, 10, 0), aim_l=(20, 10, 0), tail=58)
    Y.tail_out(-1, 1.4)
    body = bpy.data.objects["tla-body"]
    for k in range(2):
        o = C.torus(f"tla-scarf{k}", (0, -0.03, 0.735 - 0.055 * k), 0.155 + 0.012 * k, 0.042, H.SCARF if k else H.CREAM, rot=(8, 0, 0))
        o.parent = body
    C.mac((1.32, 0.06, H.TOP), 0.5, facing=-30, aim_r=(20, 16, 0), aim_l=(20, 16, 0), mood="curious")
    for o in bpy.data.objects:
        if o.name.startswith(("letter", "cloth", "frost", "bar", "window", "plank", "lamp")):
            o.display.show_shadows = False
    return over


if __name__ == "__main__":
    S.W, S.H = 1200, 750
    os.makedirs(C.OUT, exist_ok=True)
    over = build()
    C.SKY = H.DUSK
    bpy.context.scene.display.light_direction = Vector((0.35, 0.2, 0.9)).normalized()
    C.shot(NAME, (0.08, -3.1, 1.7), (0.08, 0.1, 0.82), 39)
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, ["letter-seal", "letter-seal-rim"], over, bare=over).items()}
    print(seen)
    assert seen["letter-seal"] + 0.3 > 1 and seen["letter-seal-rim"] > 0.95, "the whole seal is seen (the rim lies on it)"
    gap = exact.apart(C.OUT, NAME)
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({"cloths": 1, "coveredGlobes": 2, "letters": 1, "wholeSeals": 1, "partSeen": seen, "gapToTheFriends_px": gap, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
