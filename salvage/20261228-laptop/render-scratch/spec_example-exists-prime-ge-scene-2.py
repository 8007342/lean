says="Euclid's trick, step 2 of the page: n! + 1 leaves the remainder 1 for every number from 2 to n. Here n = 4."
stands={'the 24 tied sticks': '4! = 24', 'the stick beside them': 'the 1 that stays over', 'the three rods': '2, 3 and 4: each is exactly so many sticks wide'}
source=['lean/explain/example-exists-prime-ge.md']
counts={'sticksInTheBundle': 24, 'extraSticks': 1, 'rods': 3, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting. A second loose stick rejects the candidate.'
over='the 25 sticks with their marks, the two cords and the three rods, and both arms of Tlatoāni'
limits='The sticks lie side by side, not as a round bundle, so that one can count them. The tail is hidden behind the bench.'
prompt='Setting: a long brown wooden bench on a dark green meadow at dusk. On the bench lies one row of short round wooden sticks side by side, tied with two blue-grey cords, and in front of it a small red wooden rod and a small green wooden rod. Behind the bench stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, its tail is hidden behind the bench, and a loose cream tunic with teal stepped trim; its arms are not in the picture. On the bench at the right stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna. Between the sticks and the robot the bench is empty. No hands on the bench, no loose stick, no other tools, no lamp, no writing, no candle, no book, no crown.'
neg='loose stick, tools, lamp'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("Exactly one stick lies apart from the bundle","yes: at the right end, after a gap and outside the cords, of the same wood and shape"),("Every measuring rod is shorter than the bundle","yes: 2, 3 and 4 sticks wide, and the bundle has "+str(C["sticksInTheBundle"])),("Each rod leaves the one stick over","yes: the program divides 25 by 2, 3 and 4, and the rests are "+str(C["eachRodLeaves"]))]
