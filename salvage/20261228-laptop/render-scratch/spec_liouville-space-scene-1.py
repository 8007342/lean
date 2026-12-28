says='Step 3 of the page, the cut-off: inside the small hoop we keep everything, outside the wide one nothing, and in between it fades.'
stands={'the post': 'the centre', 'the small hoop': 'the ball with radius R, where the cut-off is 1', 'the wide hoop': 'the ball with radius 2R; outside it the cut-off is 0'}
source=['lean/explain/liouville-space.md', 'lean/figures/liouville-space-cutoff.html']
counts={'hoops': 2, 'posts': 4, 'ringsOnThePosts': 4, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting. A third hoop or a wave in the water rejects the candidate.'
over='the two hoops, which lie on the water, and the four posts with their rings'
limits='The hoops are circles and stand for balls in space. The page integrates by parts and uses no averages over balls: a caption must not speak of averages.'
prompt='Setting: a wide, perfectly still, flat grey-blue lake at dawn, smooth like a mirror of grey glass, without a single wave. Four brown wooden posts stand in the water in a row to the left behind, each with one white ring at the same height. At the lower left on a round green lily pad stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna; both arms hang down. At the right on the end of a brown wooden pier stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, exactly one tail, and a loose cream tunic with teal stepped trim; both arms hang down. No hoops, no rings on the water, no ripples, no waves, no boat, no lamps, no writing, no candle, no book, no crown.'
neg='hoops, rings on the water, ripples, waves, boat, lamps'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("Two hoops with the same centre, one exactly twice as wide","yes: the radii are "+str(C["radii"][0])+" and "+str(C["radii"][1])+", and the post is the centre of both"),("The water is flat","yes: one level surface")]
