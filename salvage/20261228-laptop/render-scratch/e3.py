import sys; sys.path.insert(0,'/tmp/claude-1000/s/615438550849/scratchpad'); from ed import ed
ed('scaling-scene-1',('C.tla((-0.3, 0.68, 0), 1.3, facing=6, aim_r=(24, 10, 0), aim_l=(78, 8, 0)','C.tla((-0.42, 2.2, 0), 1.24, facing=8, aim_r=(24, 10, 0), aim_l=(24, 14, 0)'),
 ('    tip = Vector((0.06 - 0.17, Y + 0.17, TOP + 0.24))\n','    tip = h + Vector((0.05, -0.05, -0.26))                    # the brush hangs in its hand\n'),
 ('# Tlatoāni behind the table with the brush at the mark of the bowl','# Tlatoāni on the floor behind the table, with the brush in its hand'),tail='-1, 1.4')
B='S.box("step", (%s, %s, %s), (%s, 0.46, %s), %s, bevel=0.012)\n    '
def step(x,y,h,w,c): return B%(x,y,round(h/2,3),w,h,c)
ed('sobolev-six-scene-1',('C.tla((-0.42, 0.62, 0), 1.36',step(-0.85,1.2,0.6,1.5,'OAK_D')+'C.tla((-0.85, 1.18, 0.6), 0.98'),tail='-1, 1.4')
ed('space-continuation-scene-1',('C.mac((H.HALF + 0.17, 0.12, 0.04), 0.56, facing=-52, aim_r=(64, 0, 0)','C.mac((H.HALF + 0.56, 0.35, 0.02), 0.56, facing=-40, aim_r=(30, 16, 0)'),
 ('    tip = Vector((BOAT.x + 0.17, BOAT.y - 0.1, H.WATER + 0.16))\n    S.capsule("hook-rod", h + (h - tip).normalized() * 0.08, tip, 0.01, H.OAK)','    S.capsule("hook-rod", h + Vector((0, 0, -0.16)), h + Vector((-0.02, 0, 0.36)), 0.01, H.OAK)'),
 ('has just let the boat go, with a small wooden hook','has let the boat go and holds its wooden rod upright'),tail='-1, 1.3')
ed('space-frictionless-short-scene-2',('C.tla((-0.42, 0.56, 0), 1.42',step(-0.95,1.0,0.4,1.4,'H.OAK')+'C.tla((-0.95, 0.98, 0.4), 1.12'),('C.mac((1.1, -0.02, H.TOP)','C.mac((1.32, 0.06, H.TOP)'),tail='-1, 1.4')
ed('space-friction-to-zero-scene-1',('C.tla((-1.0, 0.5, 0), 1.42',step(-1.4,1.0,0.44,1.3,'H.OAK_D')+'C.tla((-1.36, 0.98, 0.44), 1.04'),('C.mac((mid + 0.93, -0.12, low)','C.mac((mid + 1.1, -0.12, low)'),tail='-1, 1.4')
ed('space-helicity-scene-1',('C.tla((0.12, 0.62, 0), 1.36',step(0.05,1.0,0.9,1.5,'H.OAK')+'C.tla((0.05, 0.98, 0.9), 0.8'),tail='-1, 1.4')
ed('space-same-height-scene-1',('C.tla((-1.0, 0.18, 0), 1.24','C.tla((-1.34, 0.85, 0), 1.06'),('C.mac((1.08, -0.1, BENCH)','C.mac((1.19, -0.1, BENCH)'),tail='-1, 1.4')
