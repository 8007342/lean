import json
p='openspec/changes/proof-format/data/art-inventory.json'; q='openspec/changes/proof-format/design/07-themes.md'
s=open(p).read(); m=open(q).read(); d=json.loads(s)
N={
('bricks','scene-1'):"An open cube of 6 by 6 by 6 cells, full of long bricks up to one hole that no brick fits into. One more brick lies beside it. The ruler leans along an edge of the cube. Tlatoāni and Mācron look on.",
('dominoes','scene-1'):"The whole tray from above, at a slant, with four holes. The corner has a hole on both sides of it. One domino lies on the step beside the tray, and Mācron does not know where to put it. Two bowls hold as many dark as light pebbles.",
('hidden-orchard-squares','scene-1'):"Four small trees in pots stand in a square on the courtyard floor. A tag of another shape hangs on each. Tlatoāni looks along the front row, and Mācron stands at the other side.",
('fermat-right-triangle','scene-1'):"A large wooden triangle lies on the bench, with lines that divide it into strips of equal width and one light corner. A small triangle of the same shape as that corner lies beside it, and the plane lies between them and the friends.",
('knight-tour','scene-1'):"Two fields of slabs side by side, each with its own closed cord. Two pegs in the gap between the fields hold up one piece of each cord. Tlatoāni and Mācron look on. The pieces are not cut yet.",
('lights-out','scene-1'):"The same wall with one single lamp lit, beside the corner. The niches of the first set have a coloured rim. The drum stands on the floor in a small wooden foot and shows its odd side.",
('mertens-first','scene-1'):"Blank tiles lie on the grass at the foot of the stair, sorted into four small piles by the size of the pile. The same tiles lie as one heap in the pan of a hanging scale. Mācron has its chalk, and Tlatoāni stands between the piles and the scale.",
('np-union','scene-1'):"The empty box from above. The notes of both compartments are cut into small pieces and lie in one row in front of it. Each piece has its mark. Tlatoāni and Mācron look at the row.",
('polya-vinogradov','scene-1'):"Seven arrows lie in a full turn on the ground: a closed ring, back where it began. The board with the seven directions lies in the middle of the ring. Tlatoāni and Mācron look on.",
('schur-fermat-mod-p','scene-1'):"Six pegs on a small face, every pair joined by a thread in red or blue. One triangle is pulled tight: all three of its threads are red. Tlatoāni and Mācron look on.",
('smooth-extension','scene-1'):"A row of gravel patches lies along the chalk line, each smaller than the one before, with a board between them. The roller stands on the first patch. Mācron stands at the large end of the row, Tlatoāni at the small end.",
('zeta-zeros-near-height','scene-1'):"Two hoops, a small one inside a large one, stand on a rod around a row of lamps near their left edge, as in the drawing of the page. One glass bead is in the middle and one on the large hoop, to compare the light there. Tlatoāni and Mācron look on.",
('liouville-space','scene-1'):"Two hoops lie flat on the water around one post, one exactly twice as wide as the other. Mācron stands on a lily pad outside them, and Tlatoāni on the pier.",
('loomis-whitney','scene-1'):"The block body stands at the left. Beside it, its upright columns stand apart, one for each square of the floor. Tlatoāni holds the lantern to one column, and its two thin shadows are on the walls. Mācron looks on.",
('mertens-second','scene-1'):"On a bench the ribbons from the staff lie in a row, longest first. The flags lie the other way, and the two rows fit together like a zip. Tlatoāni stands behind the bench, and Mācron on it.",
('mertens-third','scene-1'):"One heap of seeds is split into two smaller heaps on the bench: a large one and a very small one. The very small one is under an upturned glass, and Mācron stands beside it. Tlatoāni stands behind the bench.",
('zeta-classical-zero-free','scene-1'):"Four white flowers from a round patch of the wall lie in a row on the stool. The patch is now smooth leaves. Tlatoāni and Mācron stand on the two sides of the stool.",
}
for (t,i),new in N.items():
    it=d['themes'][t]['items']; o=(it[i] if isinstance(it,dict) else next(x for x in it if x['id']==i))['scene']
    e=lambda x:json.dumps(x,ensure_ascii=False)
    assert s.count(e(o))==1,(t,s.count(e(o))); s=s.replace(e(o),e(new)); print(t,'in themes.md:',m.count(o)); m=m.replace(o,new)
json.loads(s); open(p,'w').write(s); open(q,'w').write(m)
