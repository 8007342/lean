import sys; sys.path.insert(0,'/tmp/claude-1000/s/615438550849/scratchpad'); from ed import ed
ed('plane-frictionless-scene-1',('C.mac((1.0, 2.15, 0.05), 0.5','C.mac((1.62, 2.2, 0.05), 0.52'))
ed('plane-frictionless-scene-2',('C.mac((1.62, 0.2, 0), 0.46','C.mac((1.8, 0.12, 0), 0.46'))
ed('plane-friction-to-zero-scene-1',('C.tla((-0.5, 1.85, 0), 1.35','C.tla((-0.5, 1.98, 0), 1.14'))
ed('plane-global-scene-1',('C.tla((0.62, 1.7, 0), 1.42','C.tla((0.6, 1.8, 0), 1.2'),('C.mac((1.4, 0.3, TOP), 0.5','C.mac((1.46, 0.3, TOP), 0.44'))
ed('plane-global-scene-2',('C.tla((-0.5, 1.85, 0), 1.42','C.tla((-0.5, 2.05, 0), 1.24'),
 ('    C.mac((1.42, 0.05, G.TOP), 0.5, facing=-64,','    S.box("crate", (0.98, 1.35, 0.17), (0.5, 0.42, 0.34), G.WOOD, bevel=0.012)\n    C.mac((0.98, 1.33, 0.34), 0.5, facing=-28,'))
