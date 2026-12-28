says='Step 7 of the page: the third king has beaten the second, and the first has lost to the second. So the third is not the first.'
stands={'the post at the left': 'x, the first king (A of the page)', 'the post in front': 'y, the second king (D)', 'the post at the right': 'z, the third king (B)', 'the post behind': 'C, which is no king', 'a pennant': 'it points to the loser', 'the two broad red ribbons': 'the two games of this step', 'the four narrow pale ribbons': 'the other games'}
source=['lean/explain/kings.md', 'lean/figures/kings-three.html', 'lean/figures/kings-league.html']
counts={'posts': 4, 'ribbons': 6, 'pennants': 6, 'wreaths': 3, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting: posts, ribbons, pennants and wreaths are all in it. The painted lawn must be empty.'
over='four posts, six ribbons, six pennants and three wreaths'
limits='The posts do not stand as in the hero, but the league is the same. The caption must say that a pennant points to the loser.'
prompt='Setting: a courtyard on a windy bright afternoon, with a plain empty green lawn and a low cream wall with a brick red foot behind it. At the right stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, exactly one tail, and a white shirt with a brick red sash. At the lower right stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna; both arms hang down. The left and the middle of the lawn are empty. No posts, no poles, no ribbons, no ropes, no flags, no pennants, no wreaths, no trees, no cup, no medals, no throne, no letters, no digits, no writing, no candle, no book, no crown.'
neg='posts, poles, ribbons, ropes, flags, pennants, wreaths, trees, cup, medals, throne'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("Three wreaths on three different posts","yes: "+", ".join(C["kings"])+". The fourth post, "+C["noKing"]+", stands behind and has none"),("The second beat the first, and the third beat the second","yes: "+C["kings"][1]+" beat "+C["kings"][0]+", and "+C["kings"][2]+" beat "+C["kings"][1]+", read from the league of the page. A pennant points to the loser"),("Every two posts have one ribbon","yes: 4 posts and "+str(C["ribbons"])+" ribbons, each with one pennant")]
