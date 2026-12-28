import sys; sys.path.insert(0,'/tmp/claude-1000/s/615438550849/scratchpad'); from ed import ed
ed('plane-frictionless-scene-1',('C.tla((-1.38, 0.98, 0.03), 1.15','C.tla((-1.25, 1.2, 0.03), 1.12'),('C.mac((1.02, 0.24, 0), 0.48, facing=-34','C.mac((1.0, 2.15, 0.05), 0.5, facing=-24'),tail='-1, 1.3')
ed('plane-frictionless-scene-2',('C.tla((-1.28, 1.5, 0.05), 1.15','C.tla((-1.1, 1.62, 0.05), 1.12'),
 ('C.mac(end + Vector((0, 0.0, 0)), 0.44, facing=-20, aim_r=(30, 60, 0), aim_l=(30, 60, 0), mood="happy")','C.mac((1.62, 0.2, 0), 0.46, facing=-30, aim_r=(20, 30, 0), aim_l=(20, 30, 0), mood="happy")   # beside its trace, so that no figure hides a turn'),tail='-1, 1.3')
ed('plane-friction-to-zero-scene-1',('C.tla((-0.5, 1.08, 0), 1.3','C.tla((-0.5, 1.85, 0), 1.35'),('C.mac((0.62, 0.58, H.TOP)','C.mac((0.66, 0.69, H.TOP)'),tail='-1, 1.4')
ed('plane-global-scene-1',('S.bench(TOP, (2.9, 1.05), y=-0.1)','S.bench(TOP, (3.2, 1.05), y=-0.1)'),
 ('C.tla((-0.12, 0.74, 0), 1.45, facing=0, aim_r=(86, -26, 0), aim_l=(86, -26, 0), tail=58)','C.tla((0.62, 1.7, 0), 1.42, facing=-6, aim_r=(24, 12, 0), aim_l=(24, 12, 0), tail=58)'),
 ('    a, b = world("tla-hand-1"), world("tla-hand1")\n    over += comb((a + b) / 2 + Vector((0, -0.06, 0.02)))\n','    over += comb_on_its_stand(Vector((-0.55, 0.31, TOP + 0.33)))\n'),
 ('    print("hands", [round(v, 2) for v in a], [round(v, 2) for v in b])\n',''),
 ('C.mac((1.2, 0.3, TOP), 0.52','C.mac((1.4, 0.3, TOP), 0.5'),
 ('def world(name):','''def comb_on_its_stand(mid):
    """The comb lies on two forked posts at the back of the table, so that no hand is needed."""
    names = comb(mid)
    for s in (-1, 1):
        x = mid.x + s * 0.42
        S.cyl(f"c-foot{s}", (x, mid.y, TOP + 0.01), 0.05, 0.02, WOOD_D)
        S.capsule(f"c-post{s}", (x, mid.y, TOP + 0.02), (x, mid.y, mid.z + 0.06), 0.014, WOOD_D)
        S.capsule(f"c-peg{s}", (x, mid.y, mid.z), (x - s * 0.05, mid.y, mid.z), 0.014, WOOD_D)
        names += [f"c-foot{s}", f"c-post{s}", f"c-peg{s}"]
    return names


def world(name):'''),tail='1, 1.4')
ed('plane-global-scene-2',('C.tla((-0.42, 0.74, 0), 1.4','C.tla((-0.5, 1.85, 0), 1.42'),('C.mac((1.2, 0.02, G.TOP), 0.54','C.mac((1.42, 0.05, G.TOP), 0.5'),tail='1, 1.4')
ed('space-certificate-scene-1',tail='-1, 1.4')
