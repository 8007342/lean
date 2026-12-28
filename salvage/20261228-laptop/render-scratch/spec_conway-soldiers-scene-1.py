says='Step 5 of the page: all squares below the line together weigh as much as the goal alone.'
stands={'the wholly lit tile': 'the goal on row 5, with weight 1', 'the size of a small lit square': 'the weight of that tile, as a part of the area of a tile', 'the rope': 'the line'}
source=['lean/explain/conway-soldiers.md', 'lean/figures/conway-soldiers-halfplane.html']
counts={'columns': 11, 'rowsBehindTheRope': 5, 'rowsBeyondTheRope': 5, 'goals': 1, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting: all tiles, all lights and the rope are in it. No other light may shine on the bed.'
over='all 110 tiles, the lit squares and the rope'
limits='All light is equally bright, and the area is the weight. The rows without end are cut: the picture has only a part of the sum. The caption must say that the tiles behind the rope go on without end. The rows 1 to 4 have weights too, but they are not in this sum and are dark. No peg is in the picture.'
prompt='Setting: a courtyard at dusk with a plain dark blue grey floor without pattern and a plain violet wall behind it. On the floor lies one large flat empty dark bed with a thin frame. Behind it, to the right of the middle, stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, exactly one tail, and a short blue jacket with wooden buttons. At the left stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna; both arms hang down. The bed is empty. No tiles, no lamps, no lights on the bed, no rope, no pegs, no soldiers, no chessboard, no letters, no digits, no writing, no candle, no book, no crown.'
neg='tiles, lamps, lights on the bed, rope, pegs, soldiers, chessboard'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("The goal is on row 5","yes: the fifth row on the far side of the rope, and no other tile on that side is lit"),("The lit squares behind the rope together are as large as the lit goal","computed for all tiles without end: the sum is 1. The "+str(C["litTilesBehindTheRope"])+" lit squares in the picture have "+str(C["theirAreaInTiles"])+" of it together"),("Behind the rope the light falls off evenly to both sides and to the back","yes: each step multiplies the lit area by g = "+str(C["g"]))]
