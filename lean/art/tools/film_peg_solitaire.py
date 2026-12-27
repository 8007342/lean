"""The film of `peg-solitaire`: the whole game of the page, 31 jumps, from 32 marbles to the last one in the middle.

    blender-python lean/art/tools/film_peg_solitaire.py OUT_DIR --check | --proof | --frames A B

The game is read from lean/LeanBoard/Solitaire/Games.lean, played by the rules, and compared with the published figure. One jump takes 30 frames, as in the first
film. The marble that was jumped over goes to an open tray, where one can count it; in the hero it goes to a pouch. Glass does not bend, so nothing is pressed flat.
While a marble moves, nothing else moves.
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import blockout_peg_solitaire as P  # noqa: E402
import film  # noqa: E402
import scene as S  # noqa: E402

NAME, Z, MID = "peg-solitaire", 0.062, (3, 3)
OPEN, STEP, REST, CLOSE, GROUP = 30, 30, 22, 60, 5
READY, AIR, OFF = 6, 10, 13                                 # frames: the ring, in the air, the way to the tray


def game(H):
    """The 31 jumps (from, over, to) of the game that begins and ends in the middle."""
    text = open(os.path.join(HERE, "../../LeanBoard/Solitaire/Games.lean")).read()
    text = text[text.index("def englishGames :"):].split("\n\n")[0]
    found = [g for g in re.findall(r"\(\((\d), (\d)\), \((\d), (\d)\),\s*\[([\d,\s]*)\]\)", text) if g[:4] == ("3", "3", "3", "3")]
    assert len(found) == 1
    on, out = set(H) - {MID}, []
    for a, b, c, d in re.findall(r"(\d)(\d)(\d)(\d)", found[0][4]):
        s, t = (int(a), int(b)), (int(c), int(d))
        assert sorted((abs(s[0] - t[0]), abs(s[1] - t[1]))) == [0, 2], "in a line, two hollows on"
        o = ((s[0] + t[0]) // 2, (s[1] + t[1]) // 2)
        assert s in on and o in on and t in H and t not in on, "the rules"
        on = on - {s, o} | {t}
        out.append((s, o, t))
    assert len(out) == 31 and on == {MID}
    page = open(os.path.join(HERE, "../../figures/peg-solitaire-game.html")).read()
    said = dict()
    for k, *n in re.findall(r"Jump (\d+) of 31: from \((\d), (\d)\) over \((\d), (\d)\) to \((\d), (\d)\)", page):
        n = [int(i) for i in n]
        said[int(k)] = ((n[0], n[1]), (n[2], n[3]), (n[4], n[5]))
    assert [said[k + 1] for k in range(31)] == out, "the same game as on the page"
    return out


def build():
    H, _, _, _ = P.build()
    moves = game(H)
    for o in list(bpy.data.objects):
        if o.name.startswith(("marble", "glint", "flying", "sucker", "pouch", "lantern")):
            bpy.data.objects.remove(o, do_unlink=True)
    for n in ("tla-arm_r", "tla-arm_l", "mac-arm_r"):
        bpy.data.objects[n].rotation_euler = (0, 0, 0)
    t = bpy.data.objects["tla-root"]                        # a little smaller than in the hero, so that all of him is in the picture
    t.scale = [0.82 * v for v in t.scale]
    tx, ty, d = 1.29, -0.12, 0.172                          # the tray: 8 rows of 4 places
    w, h = 4 * d + 0.05, 8 * d + 0.05
    S.box("tray", (tx, ty, 0.01), (w, h, 0.02), (0.45, 0.32, 0.24), bevel=0)
    for i, (x, y, a, b) in enumerate(((-w / 2, 0, 0.05, h + 0.05), (w / 2, 0, 0.05, h + 0.05), (0, h / 2, w, 0.05), (0, -h / 2, w, 0.05))):
        S.box(f"tray-rim{i}", (tx + x, ty + y, 0.045), (a, b, 0.09), (0.62, 0.45, 0.32), bevel=0.008)
    slot = [Vector((tx + (i % 4 - 1.5) * d, ty + (3.5 - i // 4) * d, 0.02 + P.MR)) for i in range(31)]
    marble = {}
    for c in H:
        if c != MID:
            o = S.sphere(f"marble{c[0]}{c[1]}", (0, 0, 0), (P.MR,) * 3, P.GLASS)
            g = S.sphere(f"glint{c[0]}{c[1]}", (0.026, -0.030, 0.066), (0.017, 0.013, 0.010), (1.0, 0.93, 0.70))
            bpy.context.view_layer.update()
            g.parent, g.matrix_parent_inverse = o, o.matrix_world.inverted()
            o.location = P.at(c, Z)
            marble[c] = o
    objs = list(marble.values())
    ring = C.torus("ring", (0, 0, -3), 0.113, 0.017, (1.0, 0.82, 0.22))
    film.key(ring, "location", 0, Vector((0, 0, -3)))
    heads = [bpy.data.objects["tla-head"], bpy.data.objects["mac-head"]]
    eyes = ["tla-eye-1", "tla-eye1", "tla-glint-1", "tla-glint1", "mac-eye-1", "mac-eye1"]
    face, down = heads[0], film.math.degrees(heads[0].rotation_euler.x)

    def look(k, frame):
        nxt = [P.at(t, Z) for _, _, t in moves[k:k + GROUP]]
        for o in heads:
            film.turn(o, 2, frame, 8, film.yaw_to(o, sum(nxt, Vector()) / len(nxt)))

    film.key(face, "rotation_euler", 0, film.math.radians(-24), 0)              # first he looks at us, then at the board
    film.blink(eyes, 6)
    film.turn(face, 0, 14, 10, down)
    look(0, 14)
    f, states, times = OPEN, [(0, set(marble), 0)], []
    for k, (s, over, t) in enumerate(moves):
        o, gone = marble.pop(s), marble.pop(over)
        assert t not in marble
        p, q = P.at(s, Z), P.at(t, Z)
        film.key(ring, "location", f - 1, Vector((0, 0, -3)))
        film.key(ring, "location", f, p - Vector((0, 0, Z - 0.012)))
        film.key(ring, "location", f + READY, p - Vector((0, 0, Z - 0.012)))
        film.key(ring, "location", f + READY + 1, Vector((0, 0, -3)))
        land = f + READY + AIR
        film.jump(o, p, q, f + READY, AIR, 0.30)
        film.key(gone, "location", land, P.at(over, Z))
        film.jump(gone, P.at(over, Z), slot[k], land, OFF, 0.42)
        marble[t] = o
        times.append((f, land, land + OFF))
        f += STEP
        states.append((f - 1, set(marble), k + 1))
        if (k + 1) % GROUP == 0 and k + 1 < len(moves) - 1:                     # no rest just before the last jump
            look(k + 1, f + 3)
            film.blink(eyes, f + 5)
            f += REST
    assert set(marble) == {MID}
    joy = f + 8
    film.turn(face, 0, joy - 4, 10, -24)
    for n in ("tla-arm_l", "tla-arm_r", "mac-arm_l", "mac-arm_r"):
        film.turn(bpy.data.objects[n], 0, joy, 9, -150)
    for n, up in (("mac-root", 0.10), ("tla-root", 0.06)):
        o = bpy.data.objects[n]
        g = o.location.copy()
        film.jump(o, g, g, joy + 4, 9, up)
        film.jump(o, g, g, joy + 15, 8, 0.5 * up)
    film.blink(eyes, joy + 30)
    for o in heads:
        film.turn(o, 2, f + 2, 8, 0)
    last = f + CLOSE
    cell = {c: P.at(c, Z) for c in H}
    before = {}

    def check(fr):
        """Counts the marbles from the scene: in the hollows, in the tray and in the air."""
        on, inside, air = set(), 0, 0
        for o in objs:
            p = o.matrix_world.translation
            c = next((c for c, q in cell.items() if (p - q).length < 1e-4), None)
            if c:
                if c in on:
                    return f"two marbles in {c}"
                on.add(c)
            elif any((p - q).length < 1e-4 for q in slot):
                inside += 1
            else:
                air += 1
        if len(on) + inside + air != 32:
            return "a marble is lost"
        now = [tuple(round(v, 5) for row in o.matrix_world for v in row) for o in bpy.data.objects if o.name.startswith(("tla-", "mac-"))]
        moved, before["now"] = before.get("now", now) != now, now
        if air and moved:
            return "a figure moves while a marble moves"
        if air > 1:
            return f"{air} marbles move at once"
        for _, la, oa in times:
            if la < fr < oa and air != 1:
                return "the marble that was jumped over should be on its way"
        for fe, state, n in states:
            if fr == fe and (on != state or inside != n):
                return f"after jump {n} the position is wrong"
        if fr == last - 1 and (on != {MID} or inside != 31):
            return "at the end one marble is in the middle, and 31 in the tray"
        return None
    return last, check, {"title": "A whole game of peg solitaire",
                         "text": "32 marbles lie in 33 hollows, and only the middle is empty. In 31 jumps, each over a neighbour that is then taken away, 31 marbles go to the tray. The last one lies in the middle.",
                         "names": "A hollow is (row, column), counted from 0; row 0 is the far one.",
                         "jumps": len(moves), "marbles": 32, "source": "lean/LeanBoard/Solitaire/Games.lean", "jumpsFromOverTo": moves,
                         "framesOfTheJumps": times, "stops": [0] + [fe for fe, _, n in states if n][:-1] + [last - 1], "chapters": [0] + [t[0] for t in times[GROUP:30:GROUP]], "positionsChecked": len(states)}


if __name__ == "__main__":
    C.SKY = (0.26, 0.28, 0.46)
    film.run(NAME, build, ((0.33, -2.41, 4.75), (0.33, 0.37, 0.0), 44.5), (0.5, -0.2, 0.85))
