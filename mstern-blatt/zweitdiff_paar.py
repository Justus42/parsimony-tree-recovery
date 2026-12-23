"""Second-difference step for M* on given pairs: which cherries {j,l} (i not in it) satisfy
   [z^k](1+2z)^a (G(T,S,i) - (1+2z) G(T-jl,S-jl,i)) >= 0 for all k >= 1, n + 2a >= 3k + 2 ?
usage: python3 zweitdiff_paar.py   (pairs listed below: tight M* cases from the searches, leaf i)"""
from zweitdiff import sub, gain
from htest import A, dpoly
from lib import splits, cherries

CASES = [  # (T, S, i, source)
 ((13, ((6, 7), (2, ((4, (12, 10)), ((1, (((11, (3, 0)), 8), 9)), 5))))),
  (13, (((3, (7, 6)), 0), (2, (((12, 10), 4), (5, (1, (9, (8, 11)))))))), 0, 'n=14, k=4, 72/296 (from the n=15 J* pair)'),
 ((11, ((2, (4, (9, ((1, (((0, 5), 6), 3)), 10)))), (8, 7))), (11, ((((7, 8), 0), 5), (((9, (10, ((3, 6), 1))), 4), 2))), 0, 'n=12, k=4, ann 0.25'),
 ((14, ((9, (13, ((11, 5), (4, (2, 3))))), (7, ((6, (((10, 0), 1), 12)), 8)))),
  (14, (((8, (6, (12, 1))), 7), (9, (13, ((11, 5), (4, (0, (10, (3, 2))))))))), 0, 'n=15, k=5, ann 0.253'),
 ((15, (((8, 14), ((10, (6, (11, 1))), 13)), (7, ((2, ((4, (12, (5, 0))), 9)), 3)))),
  (15, ((7, (3, (2, ((12, 4), 9)))), ((8, 14), ((10, (6, (5, ((1, 11), 0)))), 13)))), 0, 'n=16, k=6, ann 0.258'),
 ((0, (((((1, ((3, 8), 12)), 2), 7), 5), (4, (((6, 9), 11), 10)))),
  (0, (((((1, ((3, (8, (6, 9))), 12)), 2), 7), 5), (4, (11, 10)))), 3, 'n=13 pair where H fails, leaf 3'),
]

def lab(t):
    m = 0
    def r(v):
        nonlocal m
        if isinstance(v, int): m = max(m, v)
        else: r(v[0]); r(v[1])
    r(t); return m + 1

for T, S, i, src in CASES:
    n = lab(T); L = n + 2
    cT, cS = set(cherries(T, n)), set(cherries(S, n))
    G = gain(T, S, n, i, L)
    out = []
    for ch in sorted(cT | cS):
        if i in ch: continue
        a, b, mp = sub(T, S, set(ch))
        G2 = [0] * L if splits(a, n - 2) == splits(b, n - 2) else gain(a, b, n - 2, mp[i], L)
        H = [G[k] - G2[k] - 2 * (G2[k - 1] if k else 0) for k in range(L)]
        bad = [(k, a_) for k in range(1, n + 1) for a_ in range(max(0, -(-(3 * k + 2 - n) // 2)), max(0, -(-(3 * k + 2 - n) // 2)) + 3) if A(H, k, a_) < 0]
        kind = 'common' if ch in cT and ch in cS else ('T' if ch in cT else 'S')
        out.append(f'{ch}({kind}):{"ok" if not bad else "fails k=%d" % bad[0][0]}')
    print(src, '| leaf', i, '|', ', '.join(out))
