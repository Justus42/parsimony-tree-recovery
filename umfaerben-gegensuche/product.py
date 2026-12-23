"""Exact check of the product formula (BERICHT, theorem 1) and of the growth at fixed z.
All polynomials in s = sqrt(z) are evaluated at s = 2^64, which determines them."""
import itertools
from interchange import *
H = 64; S = 1 << H; Z = 2*H                       # one coefficient of z is 128 bits
def by_formula(blocks):
    d = Block(Z); total = 0
    for i, b in enumerate(blocks):
        O = start(d, blocks, i); g = lambda *k: sum(O.get(x, 0) for x in k)
        p, q, c = g((1, 3), (2, 3)), g((3, 1), (3, 2)), g((1, 2), (2, 1))
        def go(t, gp, gm):
            if t == 'o':
                n = (1-S)*gp + (1+S)*gm; assert n % (2*S) == 0; return n//(2*S)
            r = 0
            for ch, sib in ((t[0], t[1]), (t[1], t[0])):
                x, y, _ = d.up(sib); r += go(ch, gp*(y+S*x), gm*(y-S*x))
            return r
        total += go(b, S*p + q + (1+S)*c, S*p - q - (1-S)*c)
    return total
if __name__ == "__main__":
    c2 = ('o', 'o'); c3 = (c2, 'o'); cat5 = (((c2, 'o'), 'o'), 'o'); n = 0
    pool = ['o', c2, c3, (c2, c2), cat5, (c3, c3)]
    for bl in itertools.product(pool, repeat=4):
        assert by_formula(bl) == polys(bl, Z)[2]; n += 1
    print("product formula equals the direct sum for", n, "choices of blocks")
    for z in (.3, .5, .7, .9, .95):
        rho = (1 + (1+8*z)**.5)/2; lam = (rho-1+z**.5)/(2*rho-1); row = []
        for D in range(9):
            N, L, W = polys([c2, c2, doubling(c3, D), c2], 3*2**D + 22); ks = list(range(N//2+1)); w = N+16
            ev = lambda P: sum(float(c)*2.0**-N*z**k for k, c in enumerate(coefs(P, ks, w)))
            row.append(ev(W)/ev(L))
        print("z = %.2f  sum W(z)/Delta(z) for D = 0..8:" % z, " ".join("%.2f" % x for x in row), " growth of the increments %.4f, 2*lambda = %.4f" % ((row[-1]-row[-2])/(row[-2]-row[-3]), 2*lam))
