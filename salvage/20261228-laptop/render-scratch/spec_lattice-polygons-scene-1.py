says='Step 3 of the page: with eight sides the polygon would shrink for ever, and whole numbers do not allow that.'
stands={'a frame': 'a regular polygon with eight sides', 'the next smaller frame': 'the arrows of its sides, moved to one point', 'the net': 'the graph paper, with a gap of length 1'}
source=['lean/explain/lattice-polygons.md', 'lean/figures/lattice-polygons-smaller.html']
counts={'frames': 6, 'sidesOfAFrame': 8, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting. A seventh frame rejects the candidate.'
over='the six frames and the net'
limits='The frames lie beside the net and not on it: no regular octagon has all corners on crossings, and a caption must not say so of these. A side shorter than one gap cannot join two crossings, so the descent has to stop, and that is the contradiction.'
prompt='Setting: a sunny courtyard at noon with a plain warm grey stone floor without any pattern, and behind it a cream wall with a terracotta foot. In the middle of the floor lies one large, flat, round slab of pale stone, empty. Behind it stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, exactly one tail, and a loose cream tunic with teal stepped trim. At its right stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna and bends forward to look at the slab. The floor at the left is empty. No frames, no rings, no octagons, no net, no lines on the floor, no tiles, no writing, no candle, no book, no crown.'
neg='frames, rings, octagons, net, lines on the floor, tiles'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("All frames have eight equal sides","yes, "+str(C["frames"])+" frames, computed"),("Each side is about three quarters of the side of the next larger frame","yes: the factor is "+str(C["factor"])),("The smallest is as small as one gap of the net","yes: its side is one gap")]
