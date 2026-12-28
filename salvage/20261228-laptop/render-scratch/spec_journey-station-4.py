says='Chapter 4, The primes. This picture has no theorem.'
stands={'the steps': 'the primes one after the other', 'the sieves': 'the sieve of the third theorem of Mertens'}
source=['openspec/changes/proof-format/data/art-inventory.json', 'lean/art/tools/stations.py']
counts={'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting, and compare the rest with the points under mustBeTrue. One tail, three gills on each side.'
over='the first step only'
limits='layout-bare is the same picture as layout: the painter sees these things and has to keep them.'
prompt='Setting: the foot of a very high green hill that fills the whole background up to the upper edge, no sky. Grey stone steps lead up the hill to a round stone terrace. At the left stands a small wooden shed with a red roof and three round sieves on its wall. On the steps stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna; at the right stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, exactly one tail, and a loose cream tunic with teal stepped trim. No summit, no sky, no handrail, no flags, no writing, no candle, no book, no crown.'
neg='summit, sky, handrail, flags'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("The hill has no visible top","yes: its slope leaves the picture at the top")]
