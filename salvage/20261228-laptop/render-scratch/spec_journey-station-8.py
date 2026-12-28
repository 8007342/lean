says='Chapter 8, Machines. This picture has no theorem.'
stands={'the bead frame': 'a machine', 'the pigeonholes': 'the post room of the pages about P and NP'}
source=['openspec/changes/proof-format/data/art-inventory.json', 'lean/art/tools/stations.py']
counts={'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting, and compare the rest with the points under mustBeTrue. One tail, three gills on each side.'
over='the bead frame'
limits='layout-bare does not show these things.'
prompt='Setting: a dark violet house wall in the evening, seen from the garden, with dark green bushes at its foot. In the wall is one large window with a wooden frame and warm golden light inside; behind it one sees a shelf of pigeonholes with cream paper. The window sill is empty. In front at the left stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, exactly one tail, and a loose cream tunic with teal stepped trim; at the right stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna. No abacus, no lamp, no stars, no second window, no writing, no candle, no book, no crown.'
neg='abacus, lamp, stars, second window'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("One bead frame","yes, on the sill, with 18 beads"),("No writing on the pigeonholes","yes")]
