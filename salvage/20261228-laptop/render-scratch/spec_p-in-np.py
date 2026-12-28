says='The theorem says: P is contained in NP. What a machine answers in polynomial time can be checked in polynomial time, and the empty certificate is enough.'
stands={'the bead frame': 'a machine that answers in polynomial time', 'the green token': 'the answer yes', 'the sealed envelope': 'a certificate. Nobody opens it'}
source=['lean/LeanBoard/Statements/PInNP.lean', 'lean/explain/p-in-np.md']
counts={'desks': 1, 'envelopes': 1, 'tokens': 1, 'beads': 21, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting. A second token, a second envelope on the desk, or an opened one rejects the candidate. Nothing may suggest that P versus NP is settled.'
over='the envelope with its seal, the token and the 21 beads, and the arm of Mācron that holds the token'
limits='The beads show no number that the page names. The wooden frame round the beads is painted, not in the overlay.'
prompt='Setting: the post room of a greenhouse on a lamp-lit evening. On the green back wall hangs a large shelf of small wooden pigeonholes with bundles of cream paper. In front stands one olive green desk with a small green-shaded brass lamp at the right. Behind the desk at the left stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, its tail is hidden behind the table, and it wears a loose cream tunic with teal stepped trim and sleeve guards; it looks amused. On the desk stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna; of its two arms only the one at the left of the picture is painted, and it hangs down; the other arm is left out. In front of it stands one small wooden frame with three thin wires. The rest of the desk is empty. No envelope on the desk, no medal, no coin, no trophy, no beads, no writing, no candle, no book, no crown.'
neg='envelope on the desk, medal, coin, trophy, beads, open letter, maze, tree of choices'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("The envelope is sealed","yes: the flap is down, and one red wax seal is on it"),("Exactly one token is held up","yes, one green token"),
 ("The picture shows one small desk: nothing in it suggests that P versus NP is settled","yes: one desk, one question, one answer. There is no trophy, no open door and no second token")]
