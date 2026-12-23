"""Exact lead and sum of W for one neighbour interchange ((0,1),(2,3)) -> ((0,2),(1,3)) with a common block in every slot.

W_y = #(T decided, S undecided) - #(T undecided, S decided) at leaf y, over colourings of the other leaves; its level is
the number of changes in T - y.  Polynomials in z are packed into integers, w bits per coefficient.
Equal subtrees are the same Python object and are visited once, so balanced blocks with thousands of leaves are cheap."""
import itertools, sys, time
from fractions import Fraction
sys.setrecursionlimit(100000)
COMB = {(a, b): ((a & b, 0) if a & b else (3, 1)) for a in (1, 2, 3) for b in (1, 2, 3)}   # Fitch: message, cost
T0, S0 = ((0, 1), (2, 3)), ((0, 2), (1, 3))

def doubling(m, D):              # base tree m, doubled D times
    for _ in range(D): m = (m, m)
    return m

class Block:
    def __init__(s, w): s.w = w; s.c = {}; s.keep = []
    def up(s, t):                # weight of "decided for one fixed colour", of "undecided", number of leaves
        if t == 'o': return 1, 0, 1
        k = id(t)
        if k not in s.c:
            s.keep.append(t); x1, y1, n1 = s.up(t[0]); x2, y2, n2 = (x1, y1, n1) if t[1] is t[0] else s.up(t[1])
            s.c[k] = (x1*x2 + x1*y2 + y1*x2, y1*y2 + ((x1*x2) << (s.w+1)), n1 + n2)
        return s.c[k]
    def vec(s, t): x, y, _ = s.up(t); return {1: x, 2: x, 3: y}
    def down(s, t, O):           # O[(a,b)]: messages a (T) and b (S) from outside, a != b; sum over leaves of U_S - U_T
        if not O: return 0
        if t == 'o': return sum(p*((b == 3) - (a == 3)) for (a, b), p in O.items())
        r = 0
        for ch, sib, m in (((t[0], t[1], 2),) if t[0] is t[1] else ((t[0], t[1], 1), (t[1], t[0], 1))):
            N = {}; v = s.vec(sib)
            for (a, b), p in O.items():
                for q, g in v.items():
                    c, k = COMB[a, q]; e = COMB[b, q][0]
                    if g and c != e: N[c, e] = N.get((c, e), 0) + ((p*g) << (s.w*k))
            r += m*s.down(ch, N)
        return r

def fold(t, m):                  # message and cost of a small tree with messages m at its slots
    if isinstance(t, int): return m[t], 0
    a, c = fold(t[0], m); b, d = fold(t[1], m); e, k = COMB[a, b]; return e, c + d + k
def outside(t, s, above=None):   # the tree seen from slot s
    if t == s: return above
    if isinstance(t, int): return None
    for c, o in (t, t[::-1]):
        x = outside(c, s, o if above is None else (above, o))
        if x is not None: return x
def coefs(P, ks, w):             # signed coefficients
    K = max(ks); B = (1 << (w-1))*(((1 << (w*(K+1))) - 1)//((1 << w) - 1)); P = (P & ((1 << (w*(K+1))) - 1)) + B
    return [((P >> (w*k)) & ((1 << w) - 1)) - (1 << (w-1)) for k in ks]

def start(d, blocks, i):         # joint outside messages at block i, only where they differ
    V = [d.vec(b) for b in blocks]; RT, RS = outside(T0, i), outside(S0, i); O = {}; oth = [j for j in range(4) if j != i]
    for ms in itertools.product((1, 2, 3), repeat=3):
        m = dict(zip(oth, ms)); a, c = fold(RT, m); b, _ = fold(RS, m)
        p = V[oth[0]][ms[0]]*V[oth[1]][ms[1]]*V[oth[2]][ms[2]]
        if a != b and p: O[a, b] = O.get((a, b), 0) + (p << (d.w*c))
    return O
def polys(blocks, w):            # n, Delta(z), sum over y of W_y(z), over all colourings
    d = Block(w); V = [d.vec(b) for b in blocks]; L = 0
    for ms in itertools.product((1, 2, 3), repeat=4):
        t, s = fold(T0, ms)[1], fold(S0, ms)[1]
        if s != t: L += ((s-t)*V[0][ms[0]]*V[1][ms[1]]*V[2][ms[2]]*V[3][ms[3]]) << (w*t)
    return sum(d.up(b)[2] for b in blocks), L, sum(d.down(blocks[i], start(d, blocks, i)) for i in range(4))
def quotient(blocks, n, ks):     # pairs (lead on level k, sum of W on level k - 1)
    n1, L, W = polys(blocks, n+16); assert n1 == n
    return list(zip(coefs(L, ks, n+16), coefs(W, [k-1 for k in ks], n+16)))

if __name__ == "__main__":
    c2 = ('o', 'o'); c3 = (c2, 'o'); prev = None
    print("blocks 2, 2, 3*2^D (balanced), 2; k = (n-3)/3; quotient, growth per doubling; quotient near k/n = .15 .20 .25 .28 .30 .32")
    for D in range(11):
        n = 3*2**D + 6; ks = [(n-3)//3] + ([int(n*c) for c in (.15, .2, .25, .28, .3, .32)] if n > 100 else [])
        q = [float(Fraction(b, a)) for a, b in quotient([c2, c2, doubling(c3, D), c2], n, ks)]
        print(n, ks[0], "%.4f" % q[0], "%.4f" % (q[0]/prev) if prev else "", " ".join("%.2f" % x for x in q[1:]), flush=True); prev = q[0]
