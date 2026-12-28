says='Step 4 of the page: more pots than pebbles, so some pots stay empty.'
stands={'pot k': 'the number 210 k - 1', 'the six pebbles': 'the primes 11, 13, 17, 19, 23 and 29', 'a pebble in a pot': 'its prime divides the number of the pot', 'the pebble beside the row': '29, which divides none of the ten'}
source=['lean/LeanBoard/Statements/Bonse.lean', 'lean/explain/bonse.md']
counts={'pots': 10, 'pebbles': 6, 'emptyPots': 6, 'tlatoani': 0, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting. An eleventh pot or a seventh golden pebble rejects the candidate.'
over='the ten pots and the six pebbles'
limits='Only Mācron is there, because the brief is a close view of the pots.'
prompt='Setting: a green hilltop after rain with pale light, soft green hills far behind and a pale sky. In front lies one long flat smooth slab of blue-grey stone, wet and shining a little. On its back edge in the middle stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna; it bends its head and looks down. The slab is empty. No pots, no bowls, no pebbles, no coins, no axolotl, no flowers on the slab, no writing, no candle, no book, no crown.'
neg='pots, bowls, pebbles, coins, axolotl'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("Ten pots, six golden pebbles","yes"),("The first pot holds two pebbles, three others hold one each, one lies beside the row","yes: "+str(C["inThePots"])+", and "+str(C["beside"])+" beside. The program divides the ten numbers by the six primes"),("Six pots are empty","yes: "+str(C["emptyPots"]))]
