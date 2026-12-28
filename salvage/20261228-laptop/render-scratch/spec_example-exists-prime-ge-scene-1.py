says='The claim of the page: for every n there is a prime at n or after it. Somebody else chooses the stone.'
stands={'the stones from the left': '1, 2, 3 and so on', 'the glowing stones': 'the primes, computed', 'the white pebble': 'the number that the reader picks, here 8'}
source=['lean/explain/example-exists-prime-ge.md']
counts={'pebbles': 1, 'stonesMeasured': 13, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting. A second pebble, or a stone that glows besides those of the overlay, rejects the candidate.'
over='the first 13 stones, the shine round the primes, and the pebble, and the arm of Tlatoāni that lays it down'
limits='The hand of Tlatoāni stands in front of stone 8 and is cut out of the overlay. The stones after 13 are not in the overlay.'
prompt='Setting: a dark meadow at dusk with a few tufts of grass, a deep teal sky and a band of orange light on the horizon. A row of flat round stones runs from the lower left past the middle and far away to the horizon; some of them glow soft gold, the others are dull grey, exactly as in picture 2. Behind the row in the middle the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, exactly one tail, and a loose cream tunic with teal stepped trim, bends down a little. Of its two arms only the one at the right of the picture is painted, and it hangs down; the other arm is left out. Behind the row at the left stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna, with a small cyan lamp in one hand. No pebble, no other lights, no moon, no stars, no gate, no writing, no candle, no book, no crown.'
neg='pebble, moon, stars, gate, extra lights'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("Exactly one pebble","yes, on stone 8"),("The stone under it does not glow","yes: 8 is not a prime"),("A glowing stone further along, and none between is hidden","yes: 9, 10 and 11 are seen, and 11 is the next one that glows")]
