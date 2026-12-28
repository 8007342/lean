says='Step 8 of the page: with four missing squares the numbers can be equal, and still no domino can cover the corner.'
stands={'the black squares': 'the four missing squares', 'the square with the golden frame': 'the corner without a neighbour', 'the pebbles': '10 dark and 10 light squares', 'the domino on the step': 'it covers two squares, and here only one is free'}
source=['lean/explain/dominoes.md', 'lean/figures/dominoes-four.html']
counts={'squares': 24, 'holes': 4, 'dominoes': 1, 'bowls': 2, 'pebbles': 20, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting: the tray, the domino and the bowls are in it. The painted step must be empty.'
over='the tray with all squares, the domino, which lies on the step, and both bowls with 10 pebbles each'
limits='The caption must not say that no four squares may be missing: often there is a covering.'
prompt='Setting: a broad plain empty doorstep of pale stone in the first low morning sun, with a cream wall and a pine green door behind it. Behind the step, to the right, stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, exactly one tail, and a cream tunic with a pine green cardigan; both hands are free. At the left stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna; both arms hang down. The step is empty. No tray, no board, no chessboard, no dominoes, no bowls, no pebbles, no spatula, no letters, no digits, no writing, no candle, no book, no crown.'
neg='tray, board, chessboard, dominoes, bowls, pebbles, spatula'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("The tray has 4 by 6 squares, with holes at (0, 1), (1, 0), (1, 1) and (0, 2)","yes, read from lean/figures/dominoes-four.html"),("The corner (0, 0) is dark and free, and both its neighbours are missing","yes: it has a thin golden frame, as on the page"),("As many dark as light squares are left","yes: "+str(C["darkLeft"])+" and "+str(C["lightLeft"])+", and as many pebbles in the two bowls")]
