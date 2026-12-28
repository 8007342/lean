says='Step 3 of the page: if one goes on from a place with the value v in steps of v*v, all prime factors of v stay, and a new one comes.'
stands={'the three stones': 'the places 1, 5 and 681 of n*n + 1, with the values 2, 26 = 2 * 13 and 463762 = 2 * 13 * 17837', 'a stripe': 'one prime factor; the oldest is the highest', 'the height of a stone': 'it grows with the logarithm of the value'}
source=['lean/explain/prime-polynomial.md']
counts={'stones': 3, 'stripes': [1, 2, 3], 'macron': 1, 'tlatoani': 0, 'digits': 0}
check='Lay the overlay over the painting. A painted fourth stone, or a stripe beside the exact ones, rejects the candidate.'
over='the three stones and their six stripes'
limits='The stones are not at their true distances: the third place is 681.'
prompt='Setting: a sandy lane in front of a low green hedge, soft green hills and a pale blue sky with quick clouds on a windy forenoon. The lane is smooth and empty. At the right stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna; it holds up a long wooden paint brush with violet paint. No other figure, no stones, no milestones, no posts, no gravestones, no fence, no writing, no candle, no book, no crown.'
neg='axolotl, stones, milestones, posts, gravestones, fence'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("One, two and three stripes",f"yes: {C['stripes']}"),("The colours of the earlier stripes come back on the later stones, in the same order","yes: teal, then teal and orange, then teal, orange and violet, from above"),
 ("No digits","yes")]
