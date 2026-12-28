"""Block-out for scene-2 of `mertens-first`: the logarithm of a factorial, counted by columns and by rows.

The columns are n = 1 to 12, the rows are the prime powers d up to 12. A pebble lies where d divides n. Row d has 12 // d pebbles, and in column n the primes
of the pebbles multiply to n (sum_log_eq in Proofs/MertensFirst/LogSum.lean).

    blender-python lean/art/tools/blockout_mertens_first_scene_2.py OUT_DIR [--draft]
"""
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import bpy  # noqa: E402,F401  (before mathutils)
import blockout_classics as C  # noqa: E402
import courtyard as Y  # noqa: E402
import hero  # noqa: E402
import scene as S  # noqa: E402

NAME, N, U, V, FRONT = "mertens-first-scene-2", 12, 0.212, 0.166, -1.02
WOOD, HOLLOW, GOLD = (0.62, 0.44, 0.28), (0.47, 0.32, 0.20), (0.99, 0.78, 0.26)


def prime_of(d):
    """The prime p if d is a power of p, and 1 otherwise."""
    p = next((p for p in range(2, d + 1) if d % p == 0), 1)
    while p > 1 and d % p == 0:
        d //= p
    return p if d == 1 else 1


def table():
    D = [d for d in range(1, N + 1) if prime_of(d) > 1]
    assert D == [2, 3, 4, 5, 7, 8, 9, 11]
    rows = [[n for n in range(1, N + 1) if n % d == 0] for d in D]
    assert [len(r) for r in rows] == [N // d for d in D] == [6, 4, 3, 2, 1, 1, 1, 1]
    for n in range(1, N + 1):
        assert math.prod(prime_of(d) for d, r in zip(D, rows) if n in r) == n, "the primes of a column multiply to its number"
    return D, rows


def build():
    D, rows = table()
    C.start(False)
    Y.ground((0.50, 0.66, 0.38))
    w, h = N * U + 0.10, len(D) * V + 0.10
    at = lambda n, k: ((n - (N + 1) / 2) * U, FRONT + (k + 0.5) * V)
    base = [S.box("board", (0, FRONT + len(D) * V / 2, 0.025), (w, h, 0.05), WOOD, bevel=0.012).name]
    for k in range(len(D)):
        for n in range(1, N + 1):
            base.append(S.cyl(f"hollow{k}-{n}", (*at(n, k), 0.0505), 0.058, 0.002, HOLLOW, verts=28).name)
    pebbles = [S.sphere(f"pebble{D[k]}-{n}", (*at(n, k), 0.072), (0.060, 0.056, 0.036), GOLD).name for k, r in enumerate(rows) for n in r]
    assert len(pebbles) == 19
    C.mac((-1.30, 1.12, 0), 0.60, facing=22, aim_r=(20, 14, 0), aim_l=(20, 14, 0), mood="curious")
    C.tla((1.40, 1.06, 0), 0.92, facing=-24)
    Y.tail_out(1)
    Y.look_down(-6)
    return {"every": pebbles, "over": pebbles + base, "bare": pebbles + base, "gap": 40, "least": {p: 0.9 for p in pebbles},
            "out": {"columns": N, "rowsFromTheFront": D, "pebbles": rows}}

if __name__ == "__main__":
    hero.run(NAME, build, ((0.0, -2.75, 3.60), (0.0, 0.28, 0.05), 38, False), (-0.4, -0.4, 0.85), size=hero.SCENE)
