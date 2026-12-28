says='Step 8 of the page: two tours become one by the exchange of two steps.'
stands={'a field': 'a board of 6 rows and 5 columns with a closed tour', 'a lifted piece': 'the step that is taken out of the tour', 'the two pegs': 'they hold the lifted pieces', 'the gap between the fields': 'the border of the two boards'}
source=['lean/explain/knight-tour.md', 'lean/figures/knight-tour-glue.html']
counts={'fields': 2, 'slabs': 60, 'piecesOfEachCord': 30, 'liftedPieces': 2, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting: all slabs and both cords are in it. The painted snow must be empty.'
over='the 60 slabs, both cords, and the two pegs that hold the lifted pieces'
limits='The picture shows the moment before the exchange: the two pieces are lifted and the new ones are not laid yet. The fields stand a little apart, so that one sees two boards.'
prompt='Setting: a courtyard in the morning after the first snow, with a wide plain empty field of smooth white snow and a violet grey wall with snow on top behind it. Soft white light. At the left behind the field stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, exactly one tail, and a plum violet coat. At the right behind the field stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna; both arms hang down. The snow in front of them is empty and smooth. No slabs, no paving, no cord, no rope, no hook, no pegs, no posts, no footprints, no chess pieces, no chessboard, no letters, no digits, no writing, no candle, no book, no crown.'
neg='slabs, paving, cord, rope, hook, footprints, chess pieces, chessboard'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("Two fields of 6 by 5 slabs, each with its own closed cord","yes: both tours are read from lean/figures/knight-tour-glue.html and walked again; each touches its 30 slabs once and closes"),("Exactly one piece of each cord is lifted","yes: the two dashed pieces of the figure, in a lighter violet"),("The loose ends can be joined over the border by two moves of a knight","yes, tried with the right field moved on by 5 columns")]
