says='Step 5 of the page: the tail of the sum is cut into three zones, and each is small for its own reason.'
stands={'a crate': 'the least common multiple at 7, 8, 9, ... for the set of all primes', 'the first ribbon': "the next prime p' = 11", 'the second ribbon': 'C p = 14, with p = 7 and C = 2'}
source=['lean/explain/erdos-269-infinite.md', 'lean/art/tools/packing_table.py']
counts={'ribbons': 2, 'cratesBeforeTheFirstRibbon': 4, 'cratesBetweenTheRibbons': 4, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting. A third ribbon rejects the candidate.'
over='all crates and the two ribbons'
limits='In the proof C and p are much larger. The width of a crate goes with the logarithm of the least common multiple, so two neighbours can be equally large: it grows only when a new factor comes in.'
prompt='Setting: a very bright greenhouse in the late morning with pale glass and white posts, a plain light floor, and one very long, empty wooden table that runs out of the picture on the right. Behind the table at the left stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, exactly one tail, and a loose cream tunic with teal stepped trim under a light brown packing apron. On the table, a little left of the middle and at the back, stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna. The rest of the table is empty. No crates, no boxes, no ribbons, no jars, no seeds, no writing, no candle, no book, no crown.'
neg='crates, boxes, ribbons, jars, seeds'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("Exactly two ribbons and three parts","yes: "+str(C["ribbons"])+" ribbons; "+str(C["cratesInTheZones"][0])+" crates before the first, "+str(C["cratesInTheZones"][1])+" between them, and the others run out of the picture")]
