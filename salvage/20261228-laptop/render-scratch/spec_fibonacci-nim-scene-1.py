says='Step 4 of the page: after your move, the next part is more than twice as large, so the other player cannot take it.'
stands={'the ring': 'the 1 coin that was taken first', 'the rake': 'the limit: at most 2 coins', 'the three coins': 'the smallest part of the 11 coins that are left', 'the eight coins': 'the other part'}
source=['lean/explain/fibonacci-nim.md', 'lean/figures/fibonacci-nim-gap.html']
counts={'coins': 11, 'groups': 2, 'rakes': 1, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting and count the coins: 3 and 8. The painted table must be empty.'
over='the eleven coins, the ring, the rake with its handle, and the arm of Mācron that holds it'
limits='The page has the example of 3 and 8 coins after 3 were taken; here 1 was taken from 12, as in the hero. The rake shows the largest allowed move, not that it must be made.'
prompt='Setting: a courtyard garden on a soft day, with plain moss green grass, one walnut trunk at the left and a cream wall behind. In the middle stands one large round pale stone table with a plain empty top. Behind the table, to the right, stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, exactly one tail, and a white shirt with a brown waistcoat with a watch pocket. On the table at the left stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna; of its two arms only the one at the left of the picture is painted, and it hangs down; the other arm is left out. The table is empty. No coins, no rake, no stick, no ring, no purse, no cards, no dice, no shells, no letters, no digits, no writing, no candle, no book, no crown.'
neg='coins, rake, stick, ring, purse, cards, dice, shells'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("Three coins in the near group, eight in the group behind it, and no other coin","yes: "+str(C["coins"])+" coins, 12 without the one that was taken"),("The rake is as wide as two coins of the group","yes: from the left edge of the first coin to the right edge of the second, computed"),("The place of the single coin is empty","yes: a thin ring shows it")]
