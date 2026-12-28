says='Step 1 of the page: -log(1 - 1/p) is 1/p and a small rest. The main part is known from the second theorem of Mertens, and the rests add up to a finite number.'
stands={'the large heap': 'the sum of 1/p over the primes up to 100000: 2.70527', 'the small heap': 'the sum of the rests: 0.31572. On the page r_p has the other sign'}
source=['lean/explain/mertens-third.md']
counts={'heaps': 2, 'glasses': 1, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting. A third heap rejects the candidate.'
over='the two heaps and the edges of the glass'
limits='The volumes are exact, not the number of seeds. The large sum grows for ever with x, the small one does not. The tail is hidden behind the bench.'
prompt='Setting: an open garden shed at noon with two wooden posts, a wooden floor, green round bushes behind. In the middle stands one long dark wooden workbench. Behind it at the left stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, its tail is hidden behind the bench, and a loose cream tunic with teal stepped trim under a canvas apron; both arms hang down. On the bench at the far right end stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna; both arms hang down. The rest of the bench is empty. No seeds, no grain, no heap, no glass, no jars, no sieves, no bowls, no writing, no candle, no book, no crown.'
neg='seeds, grain, heap, jars, sieves, bowls'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("Exactly two heaps","yes"),("One is clearly much smaller, and it is the one under the glass","yes: the volumes are as "+str(C["volumeRatio"])+" to 1")]
