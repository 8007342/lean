says='Step 6 of the page: the easy inclusion tests the definitions. Whether P and NP are equal is open, and the page does not help to settle it.'
stands={'the fenced pigeonholes': 'P', 'the closed curtain': 'nobody knows whether NP has more'}
source=['lean/LeanBoard/Statements/PInNP.lean', 'lean/explain/p-in-np.md']
counts={'pigeonholesInTheCord': 30, 'pigeonholesOutside': 0, 'curtains': 1, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting. A pigeonhole outside the cord, a gap in the curtain, or a bulge, a light or a shadow behind it rejects the candidate: that would answer the open question.'
over='the teal cord with its four pins'
limits='The pigeonholes themselves are not in the overlay. Count them: 6 columns and 5 rows, all inside the cord.'
prompt='Setting: the back wall of a greenhouse post room on a lamp-lit evening. On the plain olive green wall hangs one small wooden shelf with six columns and five rows of pigeonholes with some cream paper. Right of it hangs one heavy, plain, dark wine red curtain in deep folds from the ceiling to the floor; it is fully closed, and nothing can be seen behind it. At the left stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, exactly one tail, which shows at the right, and a loose cream tunic with teal stepped trim. In front of the curtain stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna. No second shelf, no rope, no light behind the curtain, no gap in the curtain, no question mark, no writing, no candle, no book, no crown.'
neg='second shelf, rope, light behind the curtain, gap in the curtain, open curtain, question mark, door'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("The fenced group can be seen completely",f"yes: {C['holesInTheFence']} pigeonholes, with the cord all round. {min(v for k,v in s.items() if k[:4]=='cord' and k[4].isdigit())} or more of each side of the cord is seen"),("The curtain is closed","yes, at the front and at the side"),
 ("Nothing shows whether there are more pigeonholes behind it","yes: every pigeonhole in the picture is inside the cord. Outside the cord there is only bare wall, and then the curtain"),("No text and no question mark","yes")]
