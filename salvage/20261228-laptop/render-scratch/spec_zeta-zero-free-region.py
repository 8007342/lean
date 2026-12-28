says='The theorem says: there is a c > 0 such that zeta has no zero s with |Im s| at least 3 and Re s at least 1 - c / (log |Im s|)^9.'
stands={'the bed': 'the critical strip, laid flat. The height goes into the picture, and the right edge is the line with real part 1', 'the bare strip': 'the region without zeros', 'a white flower': 'a zero. The places are invented', 'the cord': 'the border of the region'}
source=['lean/LeanBoard/Statements/ZeroFreeRegion.lean', 'lean/explain/zeta-zero-free-region.md']
counts={'flowersInTheBareStrip': 0, 'cords': 1, 'pegs': 2, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting. No painted flower, leaf or stone may stand in the bare strip or in its place at the left edge. The far end must still show the strip. One tail, three gills on each side.'
over='the strip, the cord and its two pegs. The flowers are not in the overlay: their places have no meaning, but they must stay out of the strip'
limits='The picture is not to scale: the strip of the theorem gets thinner much faster. The flowers mirror each other in the middle line, as the zeros do, and so the left edge has a bare part too. The picture says nothing about the Riemann hypothesis: some flowers are on the middle line and some are not.'
prompt='Setting: a very long straight flower bed with dark earth between two low wooden boards that runs away from us to the horizon, on a wide grey-green lawn in early mist with pale pink light. Many small white flowers with golden hearts stand in the middle of the bed. Along the right board lies a strip of bare, raked, light brown earth without any flower; it is wide near us and thin far away. In front at the left stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, exactly one tail, and a loose cream tunic with teal stepped trim and rubber garden boots; one hand reaches to the right. In the bare strip stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna with a small trowel. No path, no stones, no wall, no lamp, no trees, no flowers in the bare strip, no writing, no candle, no book, no crown.'
neg='flowers in the bare strip, path, stones, wall, lamp, trees, weeds'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("No flower stands in the bare strip",f"yes: the program checks all {C['flowers']} flowers"),
 ("The strip gets thinner with distance and does not close inside the picture","yes: its width goes from "+str(C["widths"][0][1])+" to "+str(C["widths"][-1][1])+" of its units at the end of the bed, computed, and it is never 0")]
