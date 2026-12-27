"""Block-out for the hero of `ns-space-frictionless-short`: two snow globes; in the small one the snow flies much faster.

    blender-python lean/art/tools/blockout_ns_space_frictionless_short.py OUT_DIR
        # OUT_DIR/ns-space-frictionless-short.png (1600x1000), the exact layer of the globes, and OUT_DIR/counts.json

Every flake goes round one axis, at a speed that depends only on its distance from the axis: a flow without divergence that stays in the globe.
Its trail is the way it made in one and the same short time. Asserted: two globes; every flake inside its globe and off the floor of it; the
trails in the small globe are at least three times as long.
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from mathutils import Matrix, Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import blockout_ns_space_slow as L  # noqa: E402  (its lathe)
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-space-frictionless-short"
TOP, FLAKES, TIME = 0.36, 30, 0.1                             # table; flakes in each globe; seconds that a trail shows
GLOBES = {"big": (Vector((-0.42, -0.1, 0)), 0.235, 1.6), "small": (Vector((0.62, -0.22, 0)), 0.165, 11.0)}      # foot, radius, turning speed (1/s) at the axis
SCARF, CREAM, RUST, RUST_D, OAK, OAK_D, WALL, WALL_D, FLOOR = (0.15, 0.5, 0.48), (0.96, 0.92, 0.82), (0.66, 0.27, 0.16), (0.52, 0.2, 0.12), (0.55, 0.38, 0.25), (0.4, 0.27, 0.18), (0.5, 0.4, 0.36), (0.45, 0.36, 0.32), (0.42, 0.31, 0.24)
INSIDE, INSIDE_D, RIM, SNOW, TRAIL, DUSK, FROST, LAMP = (0.2, 0.31, 0.47), (0.16, 0.25, 0.39), (0.74, 0.86, 0.94), (1, 1, 1), (0.62, 0.74, 0.86), (0.3, 0.42, 0.62), (0.8, 0.88, 0.95), (0.99, 0.82, 0.45)
AXIS = Vector((0.12, -0.5, 0.86)).normalized()               # leans to the viewer, so that the way round is seen


def globe(name):
    foot, r, spin = GLOBES[name]
    c = foot + Vector((0, 0, TOP + 0.09 + r * 0.95))
    S.cyl(f"{name}-foot", foot + Vector((0, 0, TOP + 0.03)), r * 0.78, 0.06, RUST_D)
    S.cyl(f"{name}-collar", foot + Vector((0, 0, TOP + 0.08)), r * 0.62, 0.05, RUST)
    # the wall behind, seen from inside; the viewer looks in through the open front
    to = Vector((0.0, -1, 0.22)).normalized()
    turn = to.to_track_quat("Z", "Y").to_matrix().to_4x4()
    prof = [(r * math.sin(math.radians(a)), -r * math.cos(math.radians(a))) for a in [0.5 + 89.5 * i / 24 for i in range(25)]]
    n = 72
    vs = [(p * math.cos(2 * math.pi * k / n), p * math.sin(2 * math.pi * k / n), z) for p, z in prof for k in range(n)]
    fs = [(i * n + k, i * n + (k + 1) % n, (i + 1) * n + (k + 1) % n, (i + 1) * n + k) for i in range(24) for k in range(n)]
    me = bpy.data.meshes.new(f"{name}-wall")
    me.from_pydata(vs, [], fs)
    me.materials.append(S.mat(INSIDE))
    o = bpy.data.objects.new(f"{name}-wall", me)
    bpy.context.scene.collection.objects.link(o)
    o.matrix_world = Matrix.Translation(c) @ turn
    e = to.to_track_quat("Z", "Y").to_euler()
    C.torus(f"{name}-rim", c, r, 0.009, RIM, rot=tuple(math.degrees(v) for v in e))
    parts, ways = [f"{name}-foot", f"{name}-collar", f"{name}-wall", f"{name}-rim"], []
    e1 = AXIS.orthogonal().normalized()
    e2 = AXIS.cross(e1)
    chosen, j = [], 0
    while len(chosen) < FLAKES:                              # spread evenly; a flake that the viewer would see on top of another is left out
        j += 1
        assert j < 4000
        h = -0.62 + 1.24 * ((0.7549 * j) % 1)                # height along the axis, distance from it, angle
        rho = math.sqrt(0.74 - h * h) * math.sqrt(((0.5698 * j) % 1) * 0.9 + 0.1)
        a = 2 * math.pi * ((0.3247 * j) % 1)
        p = r * (h * AXIS + rho * (math.cos(a) * e1 + math.sin(a) * e2))
        flat = p - to * p.dot(to)
        if all((flat - q[3]).length > 0.028 for q in chosen):
            chosen.append((h, rho, a, flat))
    for k, (h, rho, a, _) in enumerate(chosen):
        w = spin * (1 - 0.55 * rho * rho)                    # turning speed depends on the distance from the axis only
        at = lambda t: c + r * (h * AXIS + rho * (math.cos(a + w * t) * e1 + math.sin(a + w * t) * e2))
        pts = [at(-TIME * i / 10) for i in range(11)]
        length = r * rho * w * TIME
        ways.append(length)
        assert all((p - c).length < 0.9 * r for p in pts), "the flake stays in the globe"
        C.tube(f"{name}-trail{k}", pts, 0.0045, TRAIL, [1 - 0.085 * i for i in range(11)])
        S.sphere(f"{name}-flake{k}", at(0), (0.0095,) * 3, SNOW)
        parts += [f"{name}-trail{k}", f"{name}-flake{k}"]
    return parts, sum(ways) / FLAKES


def room():
    S.box("floor", (0, 1, -0.02), (12, 9, 0.04), FLOOR, bevel=0)
    wy = 1.9
    S.box("wall-under", (0, wy + 0.06, 1.5), (12, 0.04, 3.4), WALL_D, bevel=0)
    for k in range(-9, 10):
        S.box(f"plank{k}", (0.5 * k, wy, 1.5), (0.49, 0.06, 3.4), WALL if k % 2 else WALL_D, bevel=0.004)
    S.box("window", (0.62, wy - 0.05, 1.5), (1.5, 0.03, 0.95), DUSK, bevel=0)
    for x in (-0.13, 0.62, 1.37):
        S.box(f"bar-v{x}", (x, wy - 0.09, 1.5), (0.06, 0.06, 1.0), OAK_D, bevel=0.006)
    for z in (1.02, 1.5, 1.98):
        S.box(f"bar-h{z}", (0.62, wy - 0.09, z), (1.56, 0.06, 0.06), OAK_D, bevel=0.006)
    for sx, x in ((1, -0.1), (-1, 0.59), (1, 0.65), (-1, 1.34)):       # frost in the lower corners of the panes
        for z in (1.05, 1.53):
            C.poly(f"frost{x}{z}", [(x, wy - 0.07, z)] + [(x + sx * 0.26 * math.cos(t) * (0.8 + 0.2 * math.cos(9 * t)), wy - 0.07, z + 0.2 * math.sin(t) * (0.8 + 0.2 * math.cos(9 * t))) for t in [math.pi / 2 * i / 24 for i in range(25)]], FROST)
    S.capsule("lamp-cord", (-1.35, 0.9, 3.2), (-1.35, 0.9, 1.95), 0.008, OAK_D)
    bpy.ops.mesh.primitive_cone_add(vertices=40, radius1=0.2, radius2=0.05, depth=0.17, location=(-1.35, 0.9, 1.87))
    S._finish(bpy.context.active_object, "lamp-shade", RUST)
    S.sphere("lamp-bulb", (-1.35, 0.9, 1.77), (0.075, 0.075, 0.075), LAMP)
    S.bench(TOP, (2.8, 0.95), y=0.0)


def world(name):
    bpy.context.view_layer.update()
    return bpy.data.objects[name].matrix_world.translation.copy()


def build():
    C.start(False)
    room()
    big, slow = globe("big")
    small, fast = globe("small")
    assert fast > 3 * slow, "the snow in the small globe is at least three times as fast"
    # Tlatoāni has just set the large globe down; both hands still at its sides
    C.tla((-0.42, 0.52, 0), 1.42, facing=0, aim_r=(70, -20, 0), aim_l=(70, -20, 0), tail=58)
    body = bpy.data.objects["tla-body"]
    for k in range(2):
        o = C.torus(f"tla-scarf{k}", (0, -0.03, 0.735 - 0.055 * k), 0.155 + 0.012 * k, 0.042, SCARF if k else CREAM, rot=(8, 0, 0))
        o.parent = body
    print("hands", [round(v, 2) for v in world("tla-hand-1")], [round(v, 2) for v in world("tla-hand1")])
    # Mācron with the padded mitten beside the small globe
    C.mac((1.13, -0.1, TOP), 0.5, facing=-26, aim_r=(76, 4, 0), aim_l=(20, 20, 0), mood="happy")
    m = world("mac-hand_r")
    S.sphere("mitten", m + Vector((-0.02, -0.01, 0.0)), (0.056, 0.05, 0.062), SCARF)
    S.sphere("mitten-thumb", m + Vector((-0.02, -0.035, 0.05)), (0.02, 0.02, 0.03), SCARF)
    for o in bpy.data.objects:
        if o.name.startswith(("big-", "small-", "mitten", "frost", "bar", "window", "plank", "lamp")):
            o.display.show_shadows = False
    return big + small, slow, fast


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    over, slow, fast = build()
    C.SKY = DUSK
    bpy.context.scene.display.light_direction = Vector((0.2, 0.2, 0.95)).normalized()
    C.shot(NAME, (0.05, -3.2, 1.5), (0.05, 0.1, 0.84), 39)
    flakes = [f"{g}-flake{k}" for g in GLOBES for k in range(FLAKES)]
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, flakes + ["big-wall", "small-wall"], over, bare=over).items()}
    print("way of a flake", round(slow, 4), round(fast, 4), "least seen", min(seen.values()), {k: seen[k] for k in ("big-wall", "small-wall")})
    assert min(seen[f] for f in flakes) > 0.5, "every flake is seen"
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({"globes": 2, "flakesInEach": FLAKES, "trailShowsSeconds": TIME, "meanTrailBigM": round(slow, 4), "meanTrailSmallM": round(fast, 4), "leastFlakeSeen": min(seen[f] for f in flakes), "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
