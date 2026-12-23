"""Exact check of the link 'J* at a common cherry = M* for the pair without one cherry leaf' on one pair.
usage: python3 verknuepfung.py   (pair from jede-kirsche-gegensuche/BERICHT.md, section 3, n = 15, cherry {0,1})"""
from lib import delta_poly, remove, compact, relabel, a_coef

T = (14, ((7, 8), (3, ((5, (13, 11)), ((2, (((12, (4, (0, 1))), 9), 10)), 6)))))
S = (14, (((4, (8, 7)), (0, 1)), (3, (((13, 11), 5), (6, (2, (10, (9, 12))))))))
n = 15

def sub(T, S, X):
    A, mp = compact(remove(T, X)); B = relabel(remove(S, X), mp)
    return A, B, mp

D = delta_poly(T, S, n)
A1, B1, mp1 = sub(T, S, {1}); D1 = delta_poly(A1, B1, n - 1)          # pair without leaf 1 (n = 14)
A2, B2, _ = sub(T, S, {0, 1}); D2 = delta_poly(A2, B2, n - 2)         # pair without the cherry (n = 13)
# leaf 0 removed from (T-1, S-1): label mp1[0]
A3, B3, _ = sub(A1, B1, {mp1[0]}); D3 = delta_poly(A3, B3, n - 2)
assert list(D3) == list(D2)
def pad(d, m): return [int(x) for x in d] + [0] * (m - len(d))
m = n + 1
Dp, D1p, D2p = pad(D, m), pad(D1, m), pad(D2, m)
# identity Delta = Delta(T-1,S-1) + 2z Delta(T-01,S-01)
ident = all(Dp[k] == D1p[k] + 2 * (D2p[k - 1] if k >= 1 else 0) for k in range(m))
print('identity Delta(T,S) = Delta(T-1,S-1) + 2z Delta(T-01,S-01):', ident)
# J* gain at cherry {0,1}: [z^k](1+2z)^a (Delta - (1+2z) Delta2);  M* gain for (T-1,S-1), leaf 0: [z^k](1+2z)^a (Delta1 - Delta2)
GJ = [Dp[k] - D2p[k] - 2 * (D2p[k - 1] if k else 0) for k in range(m)]
GM = [D1p[k] - D2p[k] for k in range(m)]
print('gain polynomials equal:', GJ == GM)
print(' k  a | gain | A(T,S) | A(T-1,S-1) | ratio J* | ratio M*')
for k in range(1, 12):
    a = max(0, -(-(3 * k + 3 - n) // 2))          # smallest a with n + 2a >= 3k + 3
    g = a_coef(GJ, k, a); f = a_coef(Dp, k, a); f1 = a_coef(D1p, k, a)
    print(f'{k:2d} {a:2d} | {g} | {f} | {f1} | {g / f:.4f} | {g / f1:.4f}')
print('k=4, a=0:', a_coef(GJ, 4, 0), a_coef(Dp, 4, 0), a_coef(D1p, 4, 0))

# Is leaf 0 of (T-1, S-1) inside a common block (the case the searches skip)?
from lib import splits, cherries
nn = n - 1; full = (1 << nn) - 1; l0 = mp1[0]
sa, sb = splits(A1, nn), splits(B1, nn)
common = [c for c in sa if c in sb]
blocks = [m for c in common for m in (c, full ^ c) if m >> l0 & 1]
print('pair without leaf 1:', A1, B1)
print('leaf', l0, 'cherries T-1:', [c for c in cherries(A1, nn) if l0 in c], 'S-1:', [c for c in cherries(B1, nn) if l0 in c])
print('smallest common cluster containing leaf', l0, ':', min((bin(m).count('1') for m in blocks), default=None), 'of', nn)
