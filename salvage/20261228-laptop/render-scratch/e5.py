import sys; sys.path.insert(0,'/tmp/claude-1000/s/615438550849/scratchpad'); from ed import ed
B=lambda x,y,h,w,c:f'S.box("step", ({x}, {y}, {round(h/2,3)}), ({w}, 0.46, {h}), {c}, bevel=0.012)\n    '
OD='(0.27, 0.18, 0.12)'; O='(0.55, 0.38, 0.24)'
ed('space-short-time-scene-1',('C.tla((-0.02, 0.86, 0), 1.55',B(0.02,1.2,0.9,1.4,O)+'C.tla((0.02, 1.18, 0.9), 0.8'),('C.mac((1.3, -0.05, TOP), 0.52','C.mac((1.42, -0.05, TOP), 0.47'),tail='-1, 1.4')
ed('space-short-time-scene-2',('C.tla((-0.96, 0.62, 0), 1.3',B(-1.55,1.0,0.42,1.2,OD)+'C.tla((-1.54, 0.98, 0.42), 1.0'),('C.mac((1.16, -0.05','C.mac((1.24, -0.05'),tail='-1, 1.4')
ed('space-slow-scene-1',('C.tla((-0.86, 0.66, 0.2), 1.25',B(-1.55,1.5,0.36,1.2,'H.OAK_D')+'C.tla((-1.53, 1.48, 0.36), 1.0'),tail='-1, 1.3')
ed('space-trouble-early-scene-1',('H.LEN / 2 - 0.3, H.BOAT.y,','H.LEN / 2 - 0.19, H.BOAT.y,'),('H.WATER - 0.02), 1.16','H.WATER + 0.03), 1.12'),tail='-1, 1.4')
ed('spin-grows-smooth-scene-1',('C.tla((-0.5, 1.12, 0), 1.35','C.tla((-0.5, 1.85, 0), 1.18'),('C.mac((1.2, 0.56, TOP)','C.mac((1.42, 0.66, TOP)'),tail='-1, 1.4')
ed('square-blowup-scene-1',('C.tla((-0.12, 0.25, 0), 1.06','C.tla((-0.12, 0.25, 0), 0.8'),tail='1, 1.3')
ed('start-decides-scene-1',('C.tla((-0.52, 0.72, 0), 1.62',B(-0.5,1.2,1.0,1.4,'H.OAK')+'C.tla((-0.5, 1.18, 1.0), 0.78'),tail='-1, 1.4')
