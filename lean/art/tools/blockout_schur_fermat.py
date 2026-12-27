"""Block-out for the hero of `schur-fermat-mod-p`: a dial with 11 even marks, three pegs, one red thread round them.

    blender-python lean/art/tools/blockout_schur_fermat.py OUT_DIR
        # OUT_DIR/schur-fermat-mod-p.png (1600x1000), -bare.png, -mask.png, -overlay.png (exact.py) and counts.json

The pegs come from the proof (lean/LeanBoard/Proofs/SchurFermat/Cosets.lean): a number d that is not 0 modulo p is g^e, and its colour is e % n.
Here p = 11, n = 3 and g = 2. The script colours all steps, takes the pegs 0, 2 and 7, and checks that the steps 2, 5 and 2 + 5 = 7
have one colour, and that they give 1^3 + 2^3 = 4^3 modulo 11. Marks, places of the pegs and the thread are asserted on the meshes.
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from bpy_extras.object_utils import world_to_camera_view  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import exact  # noqa: E402
import figures as F  # noqa: E402
import scene as S  # noqa: E402

NAME = "schur-fermat-mod-p"
P, N, G = 11, 3, 2                                          # the prime, the exponent, a generator
PEGS, SOLUTION = (0, 2, 7), (1, 2, 4)                       # marks, counted clockwise from the one called 0; x, y, z
TOP, R = 0.5, 0.57                                          # the bench, the face
CX, CY = 0.06, -0.12
FACE = TOP + 0.05
R_PEG, R_IN, R_OUT = 0.405, 0.44, 0.525                     # where the pegs stand, and the two ends of a mark
PEG_R, PEG_H, THREAD, THREAD_Z = 0.026, 0.11, 0.0085, 0.06
TURN = 6.5                                                  # where mark 0 lies, in steps clockwise from the far side: so turned, no peg hides a mark

OAK, OAK_D, FLOOR, PLANK, PLANK_D = (0.42, 0.26, 0.15), (0.3, 0.18, 0.1), (0.5, 0.36, 0.24), (0.56, 0.43, 0.32), (0.5, 0.38, 0.28)
IVORY, MARK, BRASS, BRASS_D, WALNUT = (0.96, 0.92, 0.8), (0.17, 0.12, 0.1), (0.85, 0.66, 0.28), (0.66, 0.48, 0.18), (0.33, 0.2, 0.13)
RED, BLUE, GREEN, LAMP = (0.86, 0.12, 0.13), (0.16, 0.36, 0.78), (0.2, 0.6, 0.27), (1.0, 0.9, 0.6)


def check_numbers():
    log = {pow(G, e, P): e for e in range(P - 1)}
    assert len(log) == P - 1, "g is a generator"
    colour = {d: log[d] % N for d in log}
    i, j, k = PEGS
    a, b = j - i, k - j
    assert 0 <= i < j < k < P and a + b == k - i
    assert colour[a] == colour[b] == colour[a + b], "the three steps have one colour"
    r = colour[a]
    x, y, z = SOLUTION
    for d, u in ((a, x), (b, y), (a + b, z)):
        assert u % P and (pow(G, r, P) * pow(u, N, P)) % P == d, "a step is g^r times a cube"
    assert (x ** N + y ** N - z ** N) % P == 0
    return {"p": P, "n": N, "g": G, "colourOfStep": {str(d): colour[d] for d in sorted(colour)}, "pegs": list(PEGS), "steps": [a, b, a + b], "colour": r, "solution": f"{x}^{N} + {y}^{N} = {z}^{N} (mod {P}): {x**N} + {y**N} = {x**N + y**N}, and {z**N} = {z**N // P} * {P} + {z**N % P}"}


def place(k, r, z=FACE):
    """The point at mark k, clockwise as seen from above."""
    a = 2 * math.pi * (k + TURN) / P
    return Vector((CX + r * math.sin(a), CY + r * math.cos(a), z))


def dial():
    S.cyl("dial-body", (CX, CY, TOP + 0.022), R + 0.045, 0.044, BRASS_D, 96)
    C.torus("dial-rim", (CX, CY, FACE - 0.002), R + 0.028, 0.026, BRASS)
    S.cyl("dial-face", (CX, CY, FACE - 0.02), R + 0.01, 0.04, IVORY, 128)
    for k in range(P):
        m = (R_IN + R_OUT) / 2
        S.box(f"mark{k}", place(k, m, FACE + 0.002), (0.024, R_OUT - R_IN, 0.006), MARK, rot=(0, 0, -360 * (k + TURN) / P), bevel=0)
    S.cyl("arbor", (CX, CY, FACE + 0.004), 0.03, 0.012, BRASS)        # the empty hole for the hands
    S.cyl("arbor-hole", (CX, CY, FACE + 0.011), 0.013, 0.004, MARK)
    for i, k in enumerate(PEGS):
        S.cyl(f"peg{i}", place(k, R_PEG, FACE + PEG_H / 2), PEG_R, PEG_H, WALNUT)


def thread():
    """One closed thread, tight round the three pegs: straight pieces and an arc at each peg."""
    r, z, c = PEG_R + THREAD, FACE + THREAD_Z, [place(k, R_PEG) for k in PEGS]
    pts = []
    for i in range(3):                                      # the pegs are in clockwise order
        p, q, s = c[i - 1], c[i], c[(i + 1) % 3]
        n0, n1 = [Vector((-(v - u).y, (v - u).x, 0)).normalized() for u, v in ((p, q), (q, s))]
        a0, a1 = [math.atan2(n.y, n.x) for n in (n0, n1)]
        while a1 > a0:
            a1 -= 2 * math.pi
        assert 0 < a0 - a1 < math.pi
        pts += [(q.x + r * math.cos(a0 + (a1 - a0) * t / 12), q.y + r * math.sin(a0 + (a1 - a0) * t / 12), z) for t in range(13)]
    cu = bpy.data.curves.new("thread", "CURVE")
    cu.dimensions, cu.bevel_depth, cu.bevel_resolution = "3D", THREAD, 6
    sp = cu.splines.new("POLY")
    sp.points.add(len(pts) - 1)
    for a, b in zip(sp.points, pts):
        a.co = (*b, 1)
    sp.use_cyclic_u = True
    cu.materials.append(S.mat(RED))
    o = bpy.data.objects.new("thread", cu)
    bpy.context.scene.collection.objects.link(o)
    for q in c:                                             # tight: it touches each peg, and enters none
        d = min((Vector((x, y, 0)) - Vector((q.x, q.y, 0))).length for x, y, _ in pts)
        assert abs(d - r) < 1e-6
    assert min(math.hypot(x - CX, y - CY) for x, y, _ in pts) > 0.1


def check_meshes():
    names = [o.name for o in bpy.data.objects]
    assert sum(n.startswith("mark") for n in names) == 11 and sum(n.startswith("peg") for n in names) == 3 and names.count("thread") == 1
    ang = []
    for k in range(P):
        c = sum(((bpy.data.objects[f"mark{k}"].matrix_world @ v.co) for v in bpy.data.objects[f"mark{k}"].data.vertices), Vector()) / 8
        ang.append(math.degrees(math.atan2(c.x - CX, c.y - CY)) % 360)
    assert all(abs((b - a) % 360 - 360 / P) < 1e-3 for a, b in zip(ang, ang[1:] + ang[:1])), "even marks"
    for i, k in enumerate(PEGS):
        c = bpy.data.objects[f"peg{i}"].matrix_world.translation
        assert abs(math.degrees(math.atan2(c.x - CX, c.y - CY)) % 360 - ang[k]) < 1e-3, "a peg stands at a mark"


# ---------------------------------------------------------------- the room: no other dial, no wooden triangle, no digits
def gear(name, x, y, z, r, teeth, color, flat=False):
    rot = (0, 0, 0) if flat else (90, 0, 0)
    C.torus(name + "-ring", (x, y, z), r * 0.8, r * 0.15, color, rot=rot)
    c = S.cyl(name + "-hub", (x, y, z), r * 0.2, r * 0.3, color)
    c.rotation_euler = [math.radians(a) for a in rot]
    for k in range(teeth):
        a = 2 * math.pi * k / teeth
        u, v = math.cos(a), math.sin(a)
        p = (x + r * u, y + (r * v if flat else 0), z + (0 if flat else r * v))
        S.box(f"{name}-t{k}", p, (r * 0.22, r * 0.2, r * 0.2), color, rot=(0, 0, math.degrees(a)) if flat else (0, -math.degrees(a), 0), bevel=0.004)
    for k in range(4):
        a = math.pi * k / 2 + 0.3
        q = (x + 0.75 * r * math.cos(a), y + (0.75 * r * math.sin(a) if flat else 0), z + (0 if flat else 0.75 * r * math.sin(a)))
        S.capsule(f"{name}-s{k}", (x, y, z), q, r * 0.07, color)


def room():
    S.box("floor", (0, 1.0, -0.02), (9, 7, 0.02), FLOOR, bevel=0)
    wy = 1.45
    for k in range(-9, 10):
        S.box(f"plank{k}", (k * 0.31, wy, 1.4), (0.3, 0.05, 2.8), PLANK if k % 2 else PLANK_D, bevel=0.008)
    S.box("bench-top", (0.03, 0.02, TOP - 0.045), (2.9, 1.5, 0.09), OAK)
    for x in (-1.3, 1.36):
        for y in (-0.6, 0.62):
            S.box(f"leg{x}{y}", (x, y, (TOP - 0.09) / 2), (0.12, 0.12, TOP - 0.09), OAK_D)
    # a cabinet along the wall with wheels, a pendulum and a jar; gear wheels hang above it
    S.box("shelf", (0.95, wy - 0.16, 0.62), (1.6, 0.3, 0.06), C.BLOCK_D)
    S.box("cabinet", (0.95, wy - 0.14, 0.3), (1.5, 0.26, 0.6), OAK_D)
    for k in range(3):
        S.box(f"drawer{k}", (0.45 + 0.5 * k, wy - 0.28, 0.38), (0.44, 0.03, 0.3), OAK)
        S.sphere(f"knob{k}", (0.45 + 0.5 * k, wy - 0.31, 0.38), (0.024,) * 3, BRASS)
    gear("g1", -0.03, wy - 0.07, 0.72, 0.13, 12, BRASS)
    gear("g2", 0.52, wy - 0.07, 0.8, 0.09, 10, BRASS_D)
    S.cyl("jar", (1.02, wy - 0.18, 0.75), 0.075, 0.2, C.GLASS)
    for k in range(4):
        S.capsule(f"file{k}", (1.0 + 0.015 * k, wy - 0.18, 0.7), (0.93 + 0.06 * k, wy - 0.19, 0.98), 0.012, C.ORANGE if k % 2 else BRASS)
    S.pot("fern", 1.42, wy - 0.18, 0.65, 0.1, 0.14)
    for k in range(9):
        a = math.radians(-72 + 18 * k)
        C.tube(f"leaf{k}", [(1.42, wy - 0.18, 0.78), (1.42 + 0.09 * math.sin(a), wy - 0.2, 0.78 + 0.13 * math.cos(a)), (1.42 + 0.2 * math.sin(a), wy - 0.23, 0.78 + 0.18 * math.cos(a))], 0.02, C.GREEN if k % 2 else C.GREEN_D, [0.6, 1, 0.3])
    # the brass work lamp on an arm, at the right end of the bench
    S.cyl("lamp-foot", (1.24, 0.56, TOP + 0.02), 0.1, 0.04, BRASS_D)
    S.capsule("lamp-arm1", (1.24, 0.56, TOP + 0.03), (1.31, 0.5, TOP + 0.5), 0.015, BRASS)
    S.capsule("lamp-arm2", (1.31, 0.5, TOP + 0.5), (1.0, 0.42, TOP + 0.7), 0.015, BRASS)
    S.sphere("lamp-joint", (1.31, 0.5, TOP + 0.5), (0.028,) * 3, BRASS_D)
    bpy.ops.mesh.primitive_cone_add(vertices=48, radius1=0.13, radius2=0.04, depth=0.14, location=(0.98, 0.4, TOP + 0.66), rotation=(math.radians(-14), math.radians(24), 0))
    S._finish(bpy.context.active_object, "lamp-shade", BRASS)
    S.sphere("lamp-bulb", (0.955, 0.385, TOP + 0.6), (0.055, 0.055, 0.045), LAMP)
    # loose wheels and a small screwdriver, all outside the dial
    gear("w1", 0.93, 0.13, TOP + 0.014, 0.075, 10, BRASS, True)
    gear("w2", 1.09, 0.03, TOP + 0.012, 0.05, 8, BRASS_D, True)
    S.capsule("driver", (-1.0, -0.52, TOP + 0.02), (-0.86, -0.44, TOP + 0.02), 0.02, C.ORANGE)
    S.capsule("driver-blade", (-0.86, -0.44, TOP + 0.02), (-0.76, -0.383, TOP + 0.02), 0.007, (0.7, 0.74, 0.78))


def spool(name, joint, color, off):
    """A spool with thread, held in a hand: two wooden rims, and the thread between them."""
    o = []
    for z, r, h, c in ((-0.062, 0.056, 0.018, C.BLOCK), (0.0, 0.047, 0.108, color), (0.062, 0.056, 0.018, C.BLOCK)):
        o.append(C.hold(S.cyl(f"{name}{z}", (0, 0, 0), r, h, c), joint, (off[0], off[1], off[2] + z)))
    return o


def loupe():
    """The watchmaker's loupe, pushed up on the forehead."""
    head = bpy.data.objects["tla-head"]
    F.ring("loupe-band", head, (0, -0.0, 0.17), 0.31, 0.012, OAK_D).scale = (1.03, 0.79, 1)
    b = F.rod("loupe", head, (0.0, -0.22, 0.17), (0.0, -0.33, 0.215), 0.052, 0.062, MARK, caps=False)
    b.name = "loupe"
    F.blob("loupe-glass", head, (0.0, -0.333, 0.216), (0.052, 0.012, 0.05), C.GLASS, rot=(-22, 0, 0))


def world(name):
    bpy.context.view_layer.update()
    return bpy.data.objects[name].matrix_world.translation.copy()


def build():
    fact = check_numbers()
    C.start(False)
    room()
    dial()
    thread()
    check_meshes()
    C.tla((-0.8, 0.98, 0.0), 1.12, facing=20, aim_r=(82, 4, 0), aim_l=(82, 2, 0), tail=-40, head_tilt=-4)
    loupe()
    spool("blue", "tla-hand-1", BLUE, (0.0, -0.05, 0.05))
    spool("green", "tla-hand1", GREEN, (0.0, -0.05, 0.05))
    # Mācron beside the dial, with the key on the last peg, at mark 7
    peg = bpy.data.objects["peg2"].matrix_world.translation
    top = FACE + PEG_H
    S.cyl("key-shaft", (peg.x, peg.y, top + 0.05), 0.014, 0.1, BRASS)
    end = Vector((peg.x + 0.15, peg.y - 0.02, top + 0.1))      # a crank key: the bar reaches out over the rim to his hand
    S.capsule("key-bar", (peg.x, peg.y, top + 0.1), end, 0.013, BRASS)
    S.cyl("key-grip", (end.x, end.y, end.z + 0.025), 0.017, 0.06, OAK_D)
    m = C.mac((0.94, peg.y - 0.1, TOP), 0.44, facing=-62, aim_r=(118, 4, 0), aim_l=(20, 16, 0), mood="curious")
    h = world("mac-hand_r")
    m.location += end + Vector((0.012, 0, 0.03)) - h
    assert -0.002 < m.location.z - TOP < 0.08, ("he stands on the bench, or on a low block", m.location.z - TOP)
    lift = m.location.z - TOP
    if lift > 0.002:
        S.box("stand", (m.location.x, m.location.y, TOP + lift / 2), (0.2, 0.2, lift), C.BLOCK_D, bevel=0.006)
    assert math.hypot(m.location.x - CX, m.location.y - CY) > R + 0.045 + 0.02, "he stands beside the dial"
    return fact


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    fact = build()
    bpy.context.scene.display.light_direction = Vector((0.35, 0.3, 0.9)).normalized()
    C.shot(NAME, (0.05, -3.2, 3.0), (0.05, 0.19, 0.635), 55)
    cam = bpy.context.scene.camera

    def px(p):
        v = world_to_camera_view(bpy.context.scene, cam, p)
        return [round(v.x * S.W, 1), round((1 - v.y) * S.H, 1)]

    marks, pegs = [f"mark{k}" for k in range(P)], [f"peg{i}" for i in range(3)]
    got = exact.layers(C.OUT, NAME, marks + pegs + ["thread"], marks + pegs + ["thread"], marks + ["thread"])
    out = {"solution": fact, "size_px": [S.W, S.H], "face": {"centre_px": px(Vector((CX, CY, FACE))), "rim_px": [px(place(k, R + 0.01)) for k in range(P)]},
           "marks": [{"mark": k, "inner_px": px(place(k, R_IN)), "outer_px": px(place(k, R_OUT)), **got[f"mark{k}"]} for k in range(P)],
           "pegs": [{"mark": k, "foot_px": px(place(k, R_PEG)), "top_px": px(place(k, R_PEG, FACE + PEG_H)), **got[f"peg{i}"]} for i, k in enumerate(PEGS)], "thread": got["thread"]}
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump(out, f, indent=1)
    print(json.dumps(got))
    assert sum(got[m]["part_seen"] > 0.5 for m in marks) == 11 and sum(got[p]["part_seen"] > 0.5 for p in pegs) == 3, "all marks and pegs are seen"
    print("ok:blockout", NAME)
