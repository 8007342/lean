says='Step 9 of the page: a single lit lamp in one of the sets can never be switched off.'
stands={'the turquoise rims': 'the first quiet set of the board with 5 rows', 'the lit lamp': 'the position', 'the red side of the drum': 'odd'}
source=['lean/explain/lights-out.md', 'lean/LeanBoard/Defs/LightsOut.lean']
counts={'niches': 25, 'litLamps': 1, 'rims': 16, 'drums': 1, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting: all niches, lamps and rims are in it. The painted wall must be bare, and no other light may be in the picture.'
over='25 niches with their lamps, 16 rims, and the drum in its small wooden foot'
limits='The second set is not shown. The lamp (0, 1) is not in it. The caption must say that the rims mark one set, and that a press changes an even number of its lamps.'
prompt='Setting: a courtyard in the dark evening with one plain bare night blue plaster wall and a plain floor. At the left stands one green plant in a terracotta pot. At the right stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, exactly one tail, and a white shirt with a night blue poncho with one yellow button; both arms hang down. Near the middle stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna; both arms hang down. The wall is empty. No niches, no lamps, no windows, no lights, no drum, no sign, no moon, no letters, no digits, no writing, no candle, no book, no crown.'
neg='niches, lamps, windows, lights, drum, sign, moon'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("Only the lamp (0, 1) is lit","yes: row 0 is the upper row, and it is the second lamp from the left"),("The rims are on the 16 niches of the first set in patterns5","yes: "+str(C["rims"])+" rims, read from the Lean file. The program presses the whole set, and nothing changes"),("The lit lamp is one of them","yes, so the count of the set is "+str(C["litInTheSet"])+", an odd number")]
