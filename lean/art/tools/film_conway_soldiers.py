"""The film of `conway-soldiers`: the 19 jumps that bring one peg to row 4. The list of the jumps is read from the Lean source.

    blender-python lean/art/tools/film_conway_soldiers.py OUT_DIR --check | --proof | --frames A B

One jump takes 30 frames. A light ring shows the peg that will jump, the peg goes over its neighbour, and only when it has landed does the neighbour leave for the
tray. After every five jumps there is a short rest. While a peg moves, nothing else moves: the two friends look round and blink only in the rests. The last picture is the position of the hero.
"""
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import blockout_conway_soldiers as B  # noqa: E402
import courtyard as Y  # noqa: E402
import film  # noqa: E402

NAME, Z = "conway-soldiers", 0.05
OPEN, STEP, REST, CLOSE, GROUP = 30, 30, 22, 60, 5
READY, AIR, OFF = 6, 10, 13                                 # frames: getting ready, in the air, the way to the tray


def build():
    end, rest, moves = B.position()
    B.build()
    for o in list(bpy.data.objects):
        if o.name.startswith("peg") or o.name.startswith("lost"):
            bpy.data.objects.remove(o, do_unlink=True)
    film.hang(["plan"], "tla-hand1")
    film.hang(["grip-1", "grip1"], "mac-hand_r")
    t = bpy.data.objects["tla-root"]                        # a little smaller than in the hero, so that the board can be larger
    t.scale = [0.84 * v for v in t.scale]
    t.location = t.location + Vector((0.10, -0.10, 0))
    tray = bpy.data.objects["tray"].location
    slot = [Vector((tray.x - 0.25 + 0.125 * (i % 5), tray.y + 0.19 - 0.127 * (i // 5), 0.04)) for i in range(len(moves))]
    start = set(end) - {(0, 4)}
    for x, y, a, b in reversed(moves):                      # back from the end to the beginning
        s, o, t = (x, y), (x + a, y + b), (x + 2 * a, y + 2 * b)
        start = (start | {(0, 4)} if (x, y, a, b) == moves[-1] else start) - {t} | {s, o}
    assert len(start) == len(rest) + 20 and all(y <= 0 for _, y in start), "at the beginning all pegs are behind the rope"
    peg = {}
    for i, c in enumerate(sorted(start)):
        o = Y.lathe(f"peg{i}", (0, 0, 0), B.PEG, B.OAK)
        o.location = B.at(*c, Z)
        peg[c] = o
    ring = C.torus("ring", (0, 0, -1), 0.100, 0.017, (1.0, 0.82, 0.22))
    film.key(ring, "location", 0, Vector((0, 0, -1)))
    heads = [bpy.data.objects["tla-head"], bpy.data.objects["mac-head"]]
    eyes = [n for n in ("tla-eye-1", "tla-eye1", "tla-glint-1", "tla-glint1", "mac-eye-1", "mac-eye1")]
    f, states, times = OPEN, [(0, set(peg), 0)], []
    face, down = heads[0], bpy.data.objects["tla-head"].rotation_euler.x
    film.key(face, "rotation_euler", 0, math.radians(-30), 0)                   # first he looks at us, then at the board
    film.blink(eyes, 6)
    film.turn(face, 0, 14, 10, math.degrees(down))
    for k, (x, y, a, b) in enumerate(moves):
        s, over, t = (x, y), (x + a, y + b), (x + 2 * a, y + 2 * b)
        assert s in peg and over in peg and t not in peg
        o, gone = peg.pop(s), peg.pop(over)
        p, q, r = B.at(*s, Z), B.at(*t, Z), B.at(*over, Z)
        film.key(ring, "location", f - 1, ring.location.copy())
        film.key(ring, "location", f, p + Vector((0, 0, 0.012)))
        film.key(ring, "location", f + READY, p + Vector((0, 0, 0.012)))
        film.key(ring, "location", f + READY + 1, Vector((0, 0, -1)))
        film.squash(o, f, 1.0)
        film.squash(o, f + 4, 0.80)
        film.squash(o, f + READY, 1.10)
        film.jump(o, p, q, f + READY, AIR, 0.27)
        land = f + READY + AIR
        film.squash(o, land - 1, 1.06)
        film.squash(o, land + 1, 0.84)
        film.squash(o, land + 4, 1.04)
        film.squash(o, land + 6, 1.0)
        film.key(gone, "scale", land, (1, 1, 1))
        film.key(gone, "scale", land + OFF, (0.85, 0.85, 0.85))
        film.jump(gone, r, slot[k], land, OFF, 0.42)
        peg[t] = o
        times.append((f, land, land + OFF))
        f += STEP
        states.append((f - 1, set(peg), k + 1))
        if (k + 1) % GROUP == 0 and k + 1 < len(moves):
            for h in heads:                                 # in the rest they look at the middle of the next jumps
                nxt = [B.at(x + 2 * a, y + 2 * b, Z) for x, y, a, b in moves[k + 1:k + 1 + GROUP]]
                film.turn(h, 2, f + 3, 8, film.yaw_to(h, sum(nxt, Vector()) / len(nxt)))
            film.blink(eyes, f + 5)
            f += REST
    assert set(peg) == set(end), "the end is the position of the hero"
    joy = f + 8                                             # the peg is on row 4: both are glad, and then everything rests
    for n, i, up in (("tla-arm_l", 0, -150), ("mac-arm_l", 0, -150), ("mac-arm_r", 0, -150)):
        film.turn(bpy.data.objects[n], i, joy, 9, up)
    for n, h in (("mac-root", 0.10), ("tla-root", 0.06)):
        o = bpy.data.objects[n]
        g = o.location.copy()
        film.jump(o, g, g, joy + 4, 9, h)
        film.jump(o, g, g, joy + 15, 8, 0.5 * h)
    film.turn(face, 0, joy - 4, 10, -30)
    film.blink(eyes, joy + 30)
    last = f + CLOSE
    for h in heads:
        film.turn(h, 2, f + 2, 8, 0)
    objs = [o for o in bpy.data.objects if o.name.startswith("peg")]
    cell = {c: B.at(*c, Z) for c in {(i, j) for i in range(B.X0, B.X1 + 1) for j in range(B.Y0, B.Y1 + 1)}}

    before = {}

    def check(fr):
        """Counts the pegs from the scene: on tiles, in the tray and in the air. In a rest the position must be that of the list of jumps."""
        on, inside, air = set(), 0, 0
        for o in objs:
            p = o.matrix_world.translation
            c = next((c for c, q in cell.items() if (p - q).length < 1e-4), None)
            if c:
                if c in on:
                    return f"two pegs on {c}"
                on.add(c)
            elif any((p - q).length < 1e-4 for q in slot):
                inside += 1
            else:
                air += 1
        if len(on) + inside + air != len(start):
            return "a peg is lost"
        now = [tuple(round(v, 5) for row in o.matrix_world for v in row) for o in bpy.data.objects if o.name.startswith(("tla-", "mac-"))]
        moved, before["now"] = before.get("now", now) != now, now
        if air and moved:
            return "a figure moves while a peg moves"
        if air > 1:
            return f"{air} pegs move at once"
        for (fa, la, oa) in times:
            if la < fr < oa and fr < last and air != 1:
                return "the peg that was jumped over should be on its way"
        for fe, state, n in states:
            if fr == fe and (on != state or inside != n):
                return f"after jump {n} the position is wrong"
        return None
    return last, check, {"title": "Nineteen jumps to row 4",
                         "text": f"{len(start)} pegs stand behind a rope. In {len(moves)} jumps, each over a neighbour that is then taken away, one peg comes to row 4. "
                                 "The dark blue tile behind it, in row 5, stays empty: no army reaches it. "
                                 "Twenty of the pegs would be enough; the others only stand there.",
                         "names": "A place is (column, row). Row 0 is the first one behind the rope, and rows 1 to 5 are on the other side.",
                         "jumps": len(moves), "pegs": len(start), "source": "lean/LeanBoard/Soldiers/Moves.lean", "jumpsFromOverTo": [[(x, y), (x + a, y + b), (x + 2 * a, y + 2 * b)] for x, y, a, b in moves],
                         "framesOfTheJumps": times, "stops": [0] + [fe for fe, _, n in states if n][:-1] + [last - 1], "chapters": [0] + [t[0] for t in times[GROUP::GROUP]], "positionsChecked": len(states)}


if __name__ == "__main__":
    film.run(NAME, build, ((0.07, -2.75, 5.05), (0.07, 0.36, 0.05), 45.5), (-0.5, 0.1, 0.8))
