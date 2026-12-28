says='Chapter 3, Counting and colouring. This picture has no theorem.'
stands={'pots, trays and crates': 'the things that are counted in this chapter'}
source=['openspec/changes/proof-format/data/art-inventory.json', 'lean/art/tools/stations.py']
counts={'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting, and compare the rest with the points under mustBeTrue. One tail, three gills on each side.'
over='the open door'
limits='layout-bare is the same picture as layout: the painter sees these things and has to keep them.'
prompt='Setting: a white wooden greenhouse with a gable roof, seen from the garden on a bright day. Its teal door stands wide open to the right. Inside are two wooden benches: three potted plants on the left one, a tray with seedlings and three crates on the right one; behind the house a paved courtyard with a cream wall. In the doorway stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna; in front at the left stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, exactly one tail, and a loose cream tunic with teal stepped trim. No signs, no second door, no writing, no candle, no book, no crown.'
neg='signs, second door, closed door'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("The door is open","yes, wide open towards us"),("No arrangement of another picture is copied exactly","yes: three pots, one tray and three crates, in no pattern")]
