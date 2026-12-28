import sys; sys.path.insert(0,'/tmp/claude-1000/s/615438550849/scratchpad'); from rl import rl
R='" .. TAIL.right'; L='" .. TAIL.left'
rl('scaling-scene-1',('Behind the table stands "','On the floor behind the table on the left stands "'),('it holds one small brush with a blue tip.','it holds one small brush with a blue tip, which hangs down from its hand.'),(R,L))
rl('sobolev-six-scene-1',('Behind the table left of the middle stands "','Behind the table on the left stands one plain low bench of dark wood, and on the bench stands "'))
rl('space-continuation-scene-1',('it holds both hands forward.','it looks down at the channel.'),('In front of the gate on the right on the stone edge stands " .. MAC .. "; it holds one long thin wooden stick that points down over the channel.','In front of the gate on the right on the grass beside the channel stands " .. MAC .. "; it holds one thin wooden stick upright in its hand.'),(R,L))
rl('space-frictionless-short-scene-2',('Behind the cloth stands "','Behind the table on the left stands one plain low wooden bench, and on the bench stands "'))
rl('space-friction-to-zero-scene-1',('Behind the table on the left stands "','Behind the table on the left stands one plain low bench of dark wood, and on the bench stands "'),(R,L))
rl('space-helicity-scene-1',('Behind the table in the middle stands "','Behind the table in the middle, at the wall, stands one plain wooden chest, and on the chest stands "'))
rl('space-same-height-scene-1',('soft grey rain light','soft grey light'),('a blue-grey rain cape','a blue-grey cape'),('On the left beside the bench stands "','On the left on the stone flags, a little behind the bench, stands "'),(R,L))
