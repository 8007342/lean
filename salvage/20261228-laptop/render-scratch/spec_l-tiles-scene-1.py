says='Step 6 of the page: one tile in the middle covers one square of each of the three whole quarters.'
stands={'the pot': 'the missing square (2, 5)', 'the two cords': 'the cuts into four quarters of 4 by 4', 'the slab': 'the one tile in the middle'}
source=['lean/explain/l-tiles.md', 'lean/figures/l-tiles-quarters.html']
counts={'squares': 64, 'slabs': 1, 'cords': 2, 'pots': 1, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting: the lines, the slab, the cords with their four pegs and the pot are in it. The painted sand in the frame must be empty.'
over='the lines of the squares, the slab, both cords with their pegs, and the pot with its plant'
limits='The pot is higher than its square and hides a part of the square behind it; its foot stands inside its own square.'
prompt='Setting: a courtyard in fresh clear light with plain pale sand and a cream wall with a terracotta foot behind it. In the middle lies one large square flat bed of plain dark damp sand in a low frame of pale stone. The bed is empty. At the right behind it stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, exactly one tail, and a cream tunic with a sand coloured apron with a terracotta hem; both hands are free. At the left stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna; both arms hang down. No slabs, no tiles, no lines in the sand, no cords, no pegs, no pots, no plants, no letters, no digits, no writing, no candle, no book, no crown.'
neg='slabs, tiles, lines in the sand, cords, pegs, pots, plants'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("One slab only, and it covers one square of each of three quarters","yes, computed: it lies on "+str(C["slabOn"]).replace("[","(").replace("]",")")),("The pot is in the fourth quarter","yes: on (2, 5), in the upper right quarter"),("The terrace has 8 by 8 squares and the cords cut it in the middle","yes: four by four squares in each quarter")]
