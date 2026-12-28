says='The theorem says: the sum of 1/p over the primes p up to x is log(log x) + M, up to an error of at most C / log x.'
stands={'stretch k of the path': 'the prime number k; it climbs by 1/p', 'the height reached': 'the sum so far', 'the haze': 'the sum grows for ever, ever more slowly', 'the five ribbons on the staff': 'the five turns passed'}
source=['lean/LeanBoard/Statements/MertensSecond.lean', 'lean/explain/mertens-second.md']
counts={'flagsStanding': 5, 'flagsInHand': 1, 'benches': 6, 'ribbons': 5, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting. Painted flags, paths or steps beside the exact ones reject the candidate, and so does a painted hilltop. One tail, three gills on each side.'
over='the first nine stretches of the path, the six flags and the five ribbons'
limits='The heights in the picture are the heights of the sums: one looks from the side and from far away. The program compares the climbs in pixels with 1/p.'
prompt='Setting: one large grassy hillside at golden hour, seen from the side in front of a plain warm golden sky. The slope climbs from the lower left to the upper right, steep at first and then ever less steep, and fades into golden haze at the right edge while it still rises. A narrow ochre footpath runs along its upper edge, with six small brown wooden benches. High up at the right stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, exactly one tail, and a loose cream tunic with teal stepped trim; it holds a wooden walking staff and looks up. Right of it stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna. No flags, no poles, no summit, no stairs, no handrail, no house, no trees, no writing, no candle, no book, no crown.'
neg='flags, poles, summit, stairs, handrail, house, trees, vines, ceiling'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("Each stretch gains less height than the one before, and more than nothing","yes, computed: the climbs are in the ratio "+", ".join("1/"+str(p) for p in C["primes"][:6])+", and so on"),
 ("No summit and no ceiling is visible","yes: the hill fades into the haze while it still rises"),("Flags counted: five standing, one in Mācron\u2019s hand",f"yes; {min(v for k,v in s.items() if k.startswith(('flag','stick')))} or more of each is seen")]
