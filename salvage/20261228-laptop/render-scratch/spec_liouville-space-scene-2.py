says='Step 4 of the page: take the ball as large as you like, and the slope at the centre is squeezed to zero. So the function is the same everywhere.'
stands={'the rings': 'the values of the function', 'the spirit level': 'no difference is found'}
source=['lean/explain/liouville-space.md']
counts={'posts': 70, 'spiritLevels': 1, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting. A ring that is not on the line rejects the candidate.'
over='all posts and rings'
limits='The row is long, but it ends; far away the last posts are smaller than one pixel.'
prompt='Setting: a wide, perfectly still, flat grey-blue lake at dawn, smooth like a mirror of grey glass, without a single wave, with low blue-grey hills far away and a pale peach sky. At the left on the end of a brown wooden pier stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, exactly one tail, and a loose cream tunic with teal stepped trim; it holds a wooden spirit level with a small green glass level in both hands. Right of the pier on a round green lily pad in the water stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna. The water at the right is empty. No posts, no poles, no ripples, no waves, no boat, no lamps, no writing, no candle, no book, no crown.'
neg='posts, poles, ripples, waves, boat, lamps'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("The posts go on to the horizon","yes: "+str(C["posts"])+" posts, one behind the other"),("Their rings lie on one straight level line","yes, in the picture too: the camera is as high as the rings, and all "+str(C["posts"])+" are measured on one level line")]
