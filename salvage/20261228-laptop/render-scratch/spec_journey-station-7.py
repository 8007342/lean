says='Chapter 7, Flows. This picture has no theorem.'
stands={'the stream': 'the flows of the chapter', 'the roof terrace': 'where the rain pictures happen'}
source=['openspec/changes/proof-format/data/art-inventory.json', 'lean/art/tools/stations.py']
counts={'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting, and compare the rest with the points under mustBeTrue. One tail, three gills on each side.'
over='the stream'
limits='layout-bare is the same picture as layout: the painter sees these things and has to keep them.'
prompt='Setting: a small cream coloured water workshop on a bright day, with a blue door, two windows and a flat roof with a wooden railing and three round green bushes in pots. A calm, narrow, light blue stream runs past in front, with a small wooden plank bridge. On the bridge stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna; in front at the right stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, exactly one tail, and a loose cream tunic with teal stepped trim. No waterfall, no waves, no flood, no water wheel, no writing, no candle, no book, no crown.'
neg='waterfall, waves, flood, water wheel'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("The water is calm","yes"),("Nothing is broken or flooded","yes: the stream stays in its bed, and the door is dry")]
