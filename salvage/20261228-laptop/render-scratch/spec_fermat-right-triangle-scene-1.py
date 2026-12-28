says='Step 1 of the page: divide out what x and y share. The triangle gets smaller, and its shape stays.'
stands={'the large triangle': 'the sides y², z and x² before the division', 'the small triangle': 'the sides after it', 'the light corner': 'the same small triangle, still in the large one'}
source=['lean/explain/fermat-right-triangle.md']
counts={'triangles': 2, 'strips': 3, 'planes': 1, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting: both triangles, the lines and the plane are in it.'
over='both triangles, the three lines, and the plane, which lies on the bench'
limits='If x and y share d, all sides of the triangle share d². In the picture d is 2, so the sides are divided by 4. The triangle 3, 4, 5 is a model for the shape only: its sides 4 and 5 are not both squares, and by the theorem no triangle with the sides y², z and x² exists.'
prompt="Setting: an old workshop in dusty morning light with a plain warm brown wooden wall. In front stands one long plain dark wooden bench, seen from above, with a clean empty top. Behind the bench at the left stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, exactly one tail, which is mostly hidden behind the bench, and a cream tunic with a leather carpenter's apron. On the bench at the right stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna; both arms hang down. The rest of the bench is empty. No wood shavings, no curls, no triangles, no boards, no set squares, no plane, no tools, no ruler, no tiles, no staircase, no letters, no digits, no writing, no candle, no book, no crown."
neg='triangles, boards, set squares, plane, tools, ruler, tiles, staircase'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("Two triangles of the same shape, one smaller","yes: sides "+str(C["large"])[1:-1]+" and "+str(C["small"])[1:-1]+", in one scale; both have a right angle"),("The strips have equal width","yes: "+str(C["strips"])+" strips between parallel lines at equal distances, and what stays in the corner is the small triangle")]
