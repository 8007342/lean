says='Step 4 of the page: every bit gets a mark in front, so two hints fit into one.'
stands={'the flat mark': '0, the bit is for A', 'the round mark': '1, the bit is for B', 'brown paper': 'the bit 1', 'white paper': 'the bit 0', 'the empty box': 'the two hints were in it before they were cut'}
source=['lean/explain/np-union.md', 'lean/art/tools/blockout_np_union.py']
counts={'pieces': 3, 'marks': 3, 'compartments': 2, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting: the box, the three pieces and their marks are in it. The painted desk must be empty.'
over='the empty box, the three pieces with their marks, all on the desk'
limits='The caption must say what brown and white mean, or say nothing about the tone. It must say that the theorem says nothing about P versus NP.'
prompt='Setting: a post room at night with a plain night blue wall and warm lamp light. In front stands one long plain dark wooden desk, seen from above, with an empty top. Behind the desk at the left stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, exactly one tail, which is mostly hidden behind the desk, and a white shirt with a long night blue apron. On the desk at the right stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna; both arms hang down. The desk is empty. No paper, no notes, no box, no envelopes, no seal, no doors, no scissors, no ribbon, no stamps, no letters, no digits, no writing, no candle, no book, no crown.'
neg='paper, notes, box, envelopes, seal, doors, scissors, ribbon, stamps'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("Each piece has exactly one mark","yes: "+str(C["pieces"])+" pieces with the marks "+", ".join(C["marks"])),("All pieces with a flat mark come first","yes, tried by the program"),("The row is the example of the page","yes: "+" ".join(C["pairs"])+". Each checker finds its own hint again")]
