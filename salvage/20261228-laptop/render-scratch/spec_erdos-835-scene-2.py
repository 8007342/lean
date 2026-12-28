says='Step 6 of the page: each standard case is refuted by a finite search. It is long, and it ends.'
stands={'a tray': 'one step of the search', 'the low stack': 'what is still to do'}
source=['lean/explain/erdos-835.md', 'lean/art/tools/seed_trays.py']
counts={'traysToDo': 2, 'traysDone': 13, 'traysInHisHands': 1, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting and count the trays of both stacks.'
over='all sixteen trays, and both arms of Mācron'
limits='The numbers of the trays are invented; the real searches are much longer. The trays have no ribbon, because each case has two classes and not one.'
prompt='Setting: a calm greenhouse in warm afternoon light with a pale green glass wall and a plain sand-coloured floor. At the left stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, exactly one tail, and a loose cream tunic with teal stepped trim; it holds a small dark tray with one white cup of tea. In the middle stands one low wooden table with an empty top, and on it, a little behind, the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna; its arms are not in the picture. No stacks, no boxes, no seeds, no ribbons, no pots, no jars, no writing, no candle, no book, no crown.'
neg='stacks, boxes, seeds, ribbons, pots, jars'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("Two stacks","yes: "+str(C["traysToDo"])+" trays to do and "+str(C["traysDone"])+" done, and one in Mācron's hands"),("The stack still to do is small and clearly finite","yes")]
