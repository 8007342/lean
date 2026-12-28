says='Step 1 of the page for k = 4: in one colour class every three seeds lie in exactly one tray.'
stands={'a tray with four of eight seeds': 'a set of k points out of 2k', 'the violet ribbon': 'one colour', 'the pale card with three seeds': 'a set T of k - 1 points'}
source=['lean/explain/erdos-835.md', 'lean/art/tools/seed_trays.py']
counts={'violetTrays': 14, 'violetTraysOnTheShelf': 13, 'seedsInEachTray': 4, 'seedsOnTheCard': 3, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting: every seed is counted. One seed more or less rejects the candidate.'
over='all trays with their seeds and ribbons, and the pale card, and the arms that hold the card and the tray'
limits='Such a class exists for k = 4. The proof shows that there are no five of them that share out all trays. A caption must not say that the class itself is impossible.'
prompt='Setting: a calm greenhouse in warm afternoon light with a pale green glass wall and a plain sand-coloured floor. At the left stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, exactly one tail, and a loose cream tunic with teal stepped trim; of its two arms only the one at the left of the picture is painted, and it hangs down; the other arm is left out. In the middle stands one empty wooden shelf with three boards. At the right stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna; its arms are not in the picture. No trays, no seeds, no ribbons, no jars, no pots, no books on the shelf, no writing, no candle, no book, no crown.'
neg='trays, seeds, ribbons, jars, pots'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("Exactly one tray is picked out","yes: of all "+str(C["traysOfTheClass"])+" trays only one holds the three seeds, and the program checks this for every three seeds"),("All trays on the shelf have the same ribbon colour","yes, violet: "+str(C["traysOnTheShelf"])+" on the shelf, and one in Mācron's hands")]
