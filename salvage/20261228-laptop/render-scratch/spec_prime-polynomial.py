says='The theorem says: a polynomial with whole numbers in front that is not constant has, from every place on, a value that is a product of two whole numbers above 1 in size. So it cannot give only primes.'
stands={'the stones': 'the places n = 0, 1, 2, ... of the polynomial n*n + 1', 'a golden stone': 'the value there is a prime', 'the teal stripe': 'the value has the factor v = 2, which is the value at n = 1; the stripe is on every fourth stone from there', 'the rope with five knots': 'one step of v*v = 4 gaps'}
source=['lean/LeanBoard/Statements/PrimePolynomial.lean', 'lean/explain/prime-polynomial.md', 'tools/figures/prime-polynomial-steps.lua']
counts={'stonesInThePicture': 15, 'golden': 6, 'striped': 4, 'knots': 5, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting. The painted lane must be empty: painted stones, posts or ropes beside the exact ones reject the candidate. One tail, three gills on each side.'
over='all stones, the stripes, the rope and its knots'
limits='The stripe marks the steps, not all even values: the stones 3, 7 and 11 are even too. A caption must not say that the stones without a stripe are free of the factor 2.'
prompt='Setting: a straight sandy lane between two low green hedges that climbs from the lower left to the upper right over the back of a green hill, on a windy forenoon with quick clouds and patches of sun. The lane is smooth and empty. At the lower left stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, exactly one tail, and a loose cream tunic with teal stepped trim, with a pale blue scarf that blows to the right; one hand reaches down to the right. Further up behind the lane stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna; in one raised hand it holds a wide flat paint brush with teal paint. No stones, no milestones, no posts, no gravestones, no fence, no rope, no string on the lane, no writing, no candle, no book, no crown.'
neg='stones, milestones, posts, gravestones, fence, rope, string, stairs, flags'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("All stones stand at equal distances","yes, measured along the ground"),("The striped stones are four gaps apart",f"yes: the stones {', '.join(map(str,C['striped']))}, counted from 0"),
 ("Of the striped ones only the first glows","yes: the polynomial is n*n + 1, and the values at the striped stones are "+", ".join(str(C["values"][n]) for n in C["striped"])+". All are even, and only 2 is a prime"),
 ("Not all stones without a stripe glow",f"yes: golden are the stones {', '.join(map(str,C['golden']))}; all others up to {len(C['values'])-1} are white. The last two stones are out of the picture")]
