says='Chapter 6, Tools of analysis. This picture has no theorem.'
stands={'the raked sand': 'order in small steps', 'the still lake': 'a smooth function'}
source=['openspec/changes/proof-format/data/art-inventory.json', 'lean/art/tools/stations.py']
counts={'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting, and compare the rest with the points under mustBeTrue. One tail, three gills on each side.'
over='the lines of the rake'
limits='layout-bare does not show these things.'
prompt='Setting: a quiet garden with soft light. In front lies one large flat field of smooth pale sand with a dark wooden edge. Behind it are a strip of grass and a wide, still, flat blue lake with a few reeds, and low hills far away. On the grass stand the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, exactly one tail, and a loose cream tunic with teal stepped trim, and to the right the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna, which holds a small wooden rake. The sand is smooth. No waves, no stones, no boats, no bridge, no writing, no candle, no book, no crown.'
neg='waves, stones, boats, bridge, footprints'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("The lake is flat","yes: one plain level surface without a wave"),("The sand is raked","yes: straight lines at equal distances")]
