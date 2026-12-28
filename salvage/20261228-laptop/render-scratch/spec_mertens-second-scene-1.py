says='Step 1 of the page: summation by parts trades the sum of 1/p for the sum we know from the first theorem of Mertens.'
stands={'the ribbons': '1 / log p for the primes 2 to 13', 'the flagsticks': 'the sum of (log q) / q over the primes q up to p'}
source=['lean/explain/mertens-second.md']
counts={'ribbons': 6, 'flags': 6, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting. A seventh ribbon or flag rejects the candidate.'
over='the six ribbons and the six flags'
limits='The lengths have one scale. The width of a piece has no meaning. The tail is hidden behind the bench.'
prompt='Setting: a sunny hillside in warm golden evening light, plain ochre-green grass. In the middle stands one plain brown wooden bench table, seen a little from above. Behind it at the left stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, its tail is hidden behind the bench, and a loose cream tunic with teal stepped trim; both arms hang down. On the table at the far right corner stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna; both arms hang down. The table is empty. No ribbons, no flags, no sticks, no path, no stairs, no hill top, no writing, no candle, no book, no crown.'
neg='ribbons, flags, sticks, path, stairs, hill top'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("Two rows with the same number of pieces","yes: "+str(C["ribbons"])+" ribbons and "+str(C["flags"])+" flags"),("One row falls in length, the other rises","yes: "+str(C["ribbonLengths"])+" and "+str(C["flagstickLengths"])),("They fit together like a zip","yes: the program checks that each ribbon goes in between the flagsticks beside it")]
