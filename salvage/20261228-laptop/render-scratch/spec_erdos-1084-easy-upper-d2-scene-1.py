says='Step 2 of the page: cut "upwards" into three slices of 60 degrees.'
stands={'the seedling in the pot': 'the point p', 'the three coloured sheets': 'the three slices', 'a stick at the edge of a slice': 'this direction belongs to the slice', 'the short red stick': 'the length 1: exactly one pot wide'}
source=['lean/explain/erdos-1084-easy-upper-d2.md', 'lean/art/tools/pot_bench.py']
counts={'slices': 3, 'sticksAtTheSlices': 3, 'pots': 1, 'unitSticks': 1, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting. A fourth slice rejects the candidate.'
over='the three slices, the three sticks, the pot and the red unit stick'
limits='A slice has its first direction and not its last. So there is no stick at the left end of the level line: 180 degrees is not upwards.'
prompt='Setting: a bright greenhouse in the morning with a pale green glass wall and white posts, a plain floor, and one low, wide, empty wooden workbench seen from above. Behind the bench at the left stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, exactly one tail, and a loose cream tunic under a green gardening apron. On the bench at the right stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna and bends forward to look. The top of the bench is empty. No pots, no plants, no paper, no sticks, no trays, no writing, no candle, no book, no crown.'
neg='pots, plants, paper, sticks, trays'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("Exactly three slices, equal","yes: "+str(C["slices"])+" slices of "+str(C["degreesEach"])+" degrees"),("All on the upper side of the pot","yes: from 0 to 180 degrees, and upwards is away from the viewer")]
