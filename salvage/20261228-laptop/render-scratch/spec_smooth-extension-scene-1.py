says='Steps 1 and 2 of the page: one term for each derivative, and the terms get small so fast that their sum is smooth.'
stands={'a patch': 'one term', 'half the area each time': 'the bound 2^-n of the page', 'the chalk line': 'the point a', 'the grey walk': 'the function before a'}
source=['lean/explain/smooth-extension.md']
counts={'patches': 6, 'boards': 5, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting. A seventh patch rejects the candidate.'
over='the six patches, the five boards, the chalk line, and the roller, which stands on the first patch'
limits='The real sum has a term for every derivative, without end; the picture shows six. In the proof all terms begin at the same point and are added; here they lie side by side so that they can be compared.'
prompt='Setting: a mild afternoon in a garden: a wide flat grey gravel walk fills the lower part of the picture up to one straight horizontal edge, exactly as in picture 2; behind it green lawn and a clipped green hedge. At the left on the lawn stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna; both arms hang down. At the right on the lawn stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, exactly one tail, and a loose cream tunic with teal stepped trim; both arms hang down. The lawn between them is empty. No roller, no yellow gravel, no boards, no stepping stones, no second path, no gate, no flower bed, no writing, no candle, no book, no crown.'
neg='yellow gravel, boards, stepping stones, second path, gate, flower bed'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("At least five patches, each clearly smaller than the last","yes: "+str(C["patches"])+" patches, and each has half the area of the one before"),("A board between them","yes: "+str(C["boards"])+" boards")]
