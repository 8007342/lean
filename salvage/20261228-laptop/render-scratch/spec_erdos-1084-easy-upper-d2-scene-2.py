says='Step 3 of the page: two arrows in one slice end too close together.'
stands={'the seedlings': "the points p, q and q'", 'the red stick': 'the length 1, which goes past the second seedling'}
source=['lean/explain/erdos-1084-easy-upper-d2.md', 'lean/art/tools/pot_bench.py']
counts={'pots': 3, 'potsInTheSlice': 2, 'unitSticks': 1, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting. A fourth pot rejects the candidate.'
over='the three pots with their seedlings, the red stick, the slice and its two sticks'
limits='The distance is measured seen from above. The second pot stands higher, and also along the slanting stick the two seedlings are closer than 1.'
prompt='Setting: a bright greenhouse in the morning with a pale green glass wall and white posts, a plain floor, and one low, wide, empty wooden workbench seen from above. Behind the bench at the left stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, exactly one tail, and a loose cream tunic under a green gardening apron. On the bench at the right stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna and holds one arm out to the left. The top of the bench is empty. No pots, no plants, no paper, no sticks, no trays, no writing, no candle, no book, no crown.'
neg='pots, plants, paper, sticks, trays'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("Two pots in one slice, both beside the tip pot","yes: both centres are one unit from the tip pot, at 110 and 70 degrees"),("They collide","yes: their centres are only "+str(C["distanceOfTheirCentresInUnits"])+" units from each other, so the second pot stands on the edges of the others")]
