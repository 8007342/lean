says='Chapter 1, First steps. This picture has no theorem.'
stands={'the glowing stone': 'the first step', 'the shoulder bag on the gatepost': 'what the walk begins with'}
source=['openspec/changes/proof-format/data/art-inventory.json', 'lean/art/tools/stations.py']
counts={'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting, and compare the rest with the points under mustBeTrue. One tail, three gills on each side.'
over='the seven stones and the shoulder bag'
limits='layout-bare is the same picture as layout: the painter sees these things and has to keep them.'
prompt='Setting: outside a garden at dusk, violet sky, dark hills. A closed green wooden gate between two wooden posts stands at the left in a dark hedge; a canvas shoulder bag with a large brown leather flap and one brass buckle hangs by a long thin strap from a peg on the right post. Seven flat stepping stones lead from the gate over the lawn to the lower right; the first one glows golden. Right of the gate, behind the stones, stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, exactly one tail, and a loose cream tunic with teal stepped trim. At the right, on the grass and clear of all stones, stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna. No padlock, no halo, no lamps, no second glowing stone, no signs, no writing, no candle, no book, no crown.'
neg='lamps, second glowing stone, signs'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("At least one stone glows","yes, exactly one: the first"),("The path leads away from the gate","yes: each of the seven stones is further away from the gate than the one before")]
