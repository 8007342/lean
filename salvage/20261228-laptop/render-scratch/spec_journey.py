says='This page has no theorem. It shows the way through the site: every station is a theorem, and the reader walks.'
stands={'the garden': 'the site', 'the model on the table': 'the path with its stations', 'the red marker': 'the place of the reader, kept in the browser of the reader'}
source=['openspec/changes/proof-format/data/art-inventory.json']
counts={'gates': 1, 'markers': 1, 'modelStones': 11, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting. A second marker, a finish line or other visitors reject the candidate. One tail, three gills on each side.'
over='the marker, the model path and its stones'
limits='The number of stones on the model is not the number of stations. If it shall be, tell me the number: it is one constant in the program.'
prompt='Setting: the entrance of a garden in the first clear light of an early morning, dew on the grass. In the middle is one open wooden garden gate with a round arch; its green leaf stands wide open to the left, and a sandy way leads through it into the garden between green bushes. Dark green hedges stand on both sides. Left of the gate stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, exactly one tail, and a loose cream tunic with teal stepped trim and a canvas satchel; it holds the open gate leaf with one hand and looks at us. At the right stands one low wooden table with a small green model garden with a few tiny round trees. On the table stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna; it points down with a small teal flag on a stick. No other visitors, no trophy, no finish line, no signs, no chess pieces, no toys, no writing, no candle, no book, no crown.'
neg='visitors, people, trophy, medal, finish line, signs, chess piece, closed gate'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("The gate is open","yes: the leaf stands wide open, and the way through the gate is free"),("Exactly one marker is on the map table, at the start of the path",f"yes: one red marker, on the first of the {C['modelStones']} stones of the model")]
