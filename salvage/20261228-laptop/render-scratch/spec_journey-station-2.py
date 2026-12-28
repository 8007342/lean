says="Chapter 2, Fermat's whole numbers. This picture has no theorem."
stands={'the set squares': 'right triangles', 'the clocks without digits': 'counting round a circle, modulo a number'}
source=['openspec/changes/proof-format/data/art-inventory.json', 'lean/art/tools/stations.py']
counts={'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting, and compare the rest with the points under mustBeTrue. One tail, three gills on each side.'
over='the five set squares and the four clocks'
limits='layout-bare does not show these things.'
prompt='Setting: the corner of an old workshop in morning light, two plain sand coloured walls and a wooden floor. In the middle stands a wooden workbench with two planks. On the bench stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna; right of the bench stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, exactly one tail, and a loose cream tunic with teal stepped trim. The walls are empty. No clocks, no tools on the wall, no pictures, no window, no writing, no candle, no book, no crown.'
neg='clocks, tools on the wall, pictures, window, numerals'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("No digits","yes: the four clock faces have two hands and nothing else"),("No book and no candle: those belong to Fermat\u2019s margin","yes")]
