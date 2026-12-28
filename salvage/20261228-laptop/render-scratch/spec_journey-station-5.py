says='Chapter 5, The zeta function. This picture has no theorem.'
stands={'the tall wall': 'the critical strip', 'the lamps on the pole': 'zeros at different heights'}
source=['openspec/changes/proof-format/data/art-inventory.json', 'lean/art/tools/stations.py']
counts={'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting, and compare the rest with the points under mustBeTrue. One tail, three gills on each side.'
over='the lamp pole with its lamps'
limits='layout-bare does not show these things.'
prompt='Setting: the far end of a garden at blue hour. A very tall wall of violet grey stone with a little ivy at its foot stands at the left and runs out of the picture at the top. In front of it stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, exactly one tail, and a loose cream tunic with teal stepped trim; right of it stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna. At the right is empty blue evening sky over a dark lawn with a pale path. No lamp pole, no lamps, no moon, no stars, no tower, no writing, no candle, no book, no crown.'
neg='lamp pole, lamps, moon, stars, tower'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("The pole and the wall run out of the top of the picture","yes, both")]
