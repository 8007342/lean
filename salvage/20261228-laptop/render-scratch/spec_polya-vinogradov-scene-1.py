says='Step 2 of the page: steps that turn evenly through a full circle add up to nothing.'
stands={'the seven arrows': 'the values of one wave, e(a n / 7) for n = 0 to 6', 'the orange ball': 'the start, and the end', 'the board with seven lines': 'the seven directions'}
source=['lean/explain/polya-vinogradov.md']
counts={'arrows': 7, 'linesOnTheDial': 7, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting. An eighth arrow rejects the candidate.'
over='the seven arrows, the ball, and the board, which lies in the middle of the ring'
limits='The board has seven sides, so that it does not look like a clock.'
prompt='Setting: a round threshing floor of pale packed earth with a rim of thick twisted rope, on a green terrace in clear afternoon light. There is exactly one pink axolotl, at the top of the picture: behind the middle it stands, large, exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, one tail, and a loose cream tunic with teal stepped trim and an orange neck scarf; both arms hang down. At the left stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna. The earth is smooth and empty. The axolotl has exactly one tail: it lies on the right side of the picture, right of the body, and its tip points up; on the other side of the body there is no tail. No second axolotl, no handle, no pole, no board, no arrows, no ball, no lines on the ground, no clock, no stones, no water, no writing, no candle, no book, no crown.'
neg='arrows, ball, lines on the ground, clock, stones, water'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("Seven arrows, equal lengths, equal turns","yes: each turns by "+str(C["turnDegrees"])+" degrees"),("The last ends exactly where the first begins","yes: the program walks along them and comes back to the start")]
