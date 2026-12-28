says='Step 1 of the page: with enough points, some three of them are joined by lines of one colour.'
stands={'the six pegs': 'the points', 'the colour of a thread': 'the colour of the line between two points', 'the tight red triangle': 'a triangle of one colour'}
source=['lean/explain/schur-fermat-mod-p.md']
counts={'pegs': 6, 'threads': 15, 'colours': 2, 'tightTriangles': 1, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting: the face, all pegs and all threads are in it.'
over='the face with its rim, six pegs and fifteen threads'
limits='There is a second triangle of one colour, a blue one between the two pegs at the left and the front (pegs 3, 4 and 5). Two is the least that is possible with six points. So the caption must say "a triangle of one colour" and not "the only one". The colours here are free, and are not those of the remainders in step 2; the face has no marks, so that nobody reads it as a clock.'
prompt='Setting: the clock corner of an old workshop with a plain warm brown wooden wall and the light of a lamp from the left. In front stands one long plain dark wooden bench, seen from above, with one round plain empty ivory disc with a brass rim on it. Behind the bench at the left stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, exactly one tail, which is mostly hidden behind the bench, and a loose cream tunic with teal stepped trim. On the bench at the right of the disc stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna; both arms hang down. The disc is empty. No pegs, no threads, no strings, no lines, no star, no clock hands, no marks on the disc, no gear wheels on the bench, no letters, no digits, no writing, no candle, no book, no crown.'
neg='pegs, threads, strings, lines, star, clock hands, marks on the disc'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("Six pegs and fifteen threads in two colours","yes: "+str(C["red"])+" red and "+str(C["blue"])+" blue, one thread between every two pegs"),("The marked triangle has three threads of one colour","yes: three red threads, thicker than the others and higher up"),("With six points there is always a triangle of one colour","yes, tried for all 32768 ways to choose the colours")]
