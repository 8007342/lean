import re
def ed(f,*ps,gap=True):
    p=f'blockout_{f}.py'; s=open(p).read()
    for a,b in ps:
        if a.endswith('…'):
            ls=[l for l in s.split('\n') if l.strip().startswith(a[:-1])]; assert len(ls)==1,(f,a,len(ls)); s=s.replace(ls[0]+'\n',b)
        else:
            assert s.count(a)==1,(f,a,s.count(a)); s=s.replace(a,b)
    if gap: s=re.sub(r'(\n    )return \{(?="every")',r'\1return {"gap": 40, ',s); assert '"gap": 40' in s,f
    open(p,'w').write(s)
ed('centilean_scene_1',('C.mac((-0.80,','C.mac((-0.86,'))
ed('liouville_space_scene_2',('C.mac((0.42, -1.05, 0.016), 0.46, facing=40, aim_r=(20, 14, 0), aim_l=(70, 8, 0)','C.mac((0.40, -1.15, 0.016), 0.36, facing=40, aim_r=(20, 14, 0), aim_l=(20, 14, 0)'))
ed('loomis_whitney_scene_1',('C.mac((-1.36, 0.02, 0), 0.60, facing=30, aim_r=(20, 14, 0),','C.mac((-1.52, 0.26, 0), 0.60, facing=30, aim_r=(20, 14, 0), aim_l=(20, 14, 0),'),('print("mac hand"…',''),)
ed('mathlib_sperner_scene_1',('C.mac((0.66, 0.72, 0)','C.mac((0.66, 0.80, 0)'))
ed('mertens_second_scene_1',('C.tla((-0.62, 0.86, 0)','C.tla((-0.62, 1.04, 0)'),('bpy.data.objects["tla-body"].rotation_euler.x…',''),('print("hand left"…',''),('C.mac((1.06, 0.10, TOP), 0.48, facing=-34, aim_r=(64, 8, 0),','C.mac((1.15, 0.16, TOP), 0.44, facing=-34, aim_r=(20, 14, 0),'))
ed('mertens_third_scene_1',('Vector((-0.42, -0.06, 0)), Vector((0.52, -0.10, 0))','Vector((0.00, -0.08, 0)), Vector((0.67, -0.10, 0))'),('C.mac((0.93, 0.08, TOP), 0.50, facing=-38, aim_r=(64, 4, 0), aim_l=(24, 18, 0)','C.mac((1.18, 0.10, TOP), 0.46, facing=-38, aim_r=(20, 14, 0), aim_l=(20, 14, 0)'),('print("guard"…',''),('C.tla((-0.40, 0.80, 0), 1.20, facing=0, tail=92)','C.tla((-1.00, 0.80, 0), 1.16, facing=12, tail=-80)'),('print("hand left"…',''),('q = Y.world("tla-hand1")…',''),('S.capsule("scoop-handle"…',''),('o = Y.lathe("scoop"…',''),('o.location = q + Vector…',''))
p='garden_wall.py'; s=open(p).read()
s=s.replace('def wall(keep_free=(), seed=5, top=4.6, count=26):','''def behind(cam, p, r):
    """The circle on the wall that a ball at p with radius r hides from the camera, as (x, z, r)."""
    k = (FRONT - 0.035 - cam[1]) / (p[1] - cam[1])
    return cam[0] + k * (p[0] - cam[0]), cam[2] + k * (p[2] - cam[2]), k * r


def wall(keep_free=(), seed=5, top=4.6, count=26, friends=()):''').replace('without flowers. Returns the','without flowers.\n    `friends` is the same for the places behind the friends: leaves grow there, but no flower may touch a friend. Returns the')
a='and free(x, z, 0.10) and all('; assert s.count(a)==1
s=s.replace(a,'and free(x, z, 0.10) and all((x - a) ** 2 + (z - b) ** 2 > (r + 0.10) ** 2 for a, b, r in friends) and all('); open(p,'w').write(s)
fr=lambda t,h,m,mh:f'[G.behind(CAM, p, r) for p, r in ((({t[0]}, {t[1]}, {round(.80*h,2)}), {round(.56*h+.15,2)}), (({t[0]}, {t[1]}, {round(.30*h,2)}), {round(.30*h+.17,2)}), (({m[0]}, {m[1]}, {round(.5*mh,2)}), {round(.6*mh+.17,2)}))]'
ed('zeta_classical_zero_free_scene_1',('count=24)','count=24, friends='+fr((-1.20,-.30),1.10,(.80,-.30),.50)+')'),('(0.10, 1.28, 0.50)\n','(0.10, 1.28, 0.50)\nCAM = (0.12, -4.6, 1.75)\n'),('((0.12, -4.6, 1.75), (','(CAM, ('),('sx, sy, sz = 0.22, -0.42, 0.46','sx, sy, sz = -0.04, -0.42, 0.46'),('(1.05, 0.34, 0.05)','(0.98, 0.34, 0.05)'),('for a in (-0.44, 0.44)','for a in (-0.41, 0.41)'),('C.tla((-1.18, -0.30, 0), 1.16','C.tla((-1.20, -0.30, 0), 1.10'),('print("hand left"…',''),('h = Y.world…',''),('tip = …',''),('S.capsule("cane"…',''),('C.mac((1.08, -0.30, 0), 0.66, facing=-34, aim_r=(62, 8, 0), aim_l=(24, 16, 0)','C.mac((0.80, -0.30, 0), 0.50, facing=-28, aim_r=(20, 14, 0), aim_l=(20, 14, 0)'))
ed('zeta_classical_zero_free_scene_2',('count=20, seed=9)','count=20, seed=9, friends='+fr((-1.20,-.20),1.02,(.40,-.30),.54)+')'),('(3, 4, 1)\n','(3, 4, 1)\nCAM = (0.10, -4.6, 1.55)\n'),('((0.10, -4.6, 1.55), (','(CAM, ('),('C.tla((-1.18, -0.20, 0), 1.08','C.tla((-1.20, -0.20, 0), 1.02'),('print("hand left"…',''),('h = Y.world…',''),('tip = …',''),('S.capsule("cane"…',''),('C.mac((0.86, 0.02, 0), 0.68','C.mac((0.40, -0.30, 0), 0.54'),('print("mac hand"…',''))
