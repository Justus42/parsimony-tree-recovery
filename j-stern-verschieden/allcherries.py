"""J★ = W1 + Pos at EVERY cherry of T (also cherries that S has), exact.  For pairs without a cherry that only T has.
Usage: python3 allcherries.py FILE kmax"""
import sys
import numpy as np
from lib import fitch_all, remove, cherries, splits, leaves
from xcheck import poly, val, rng
kmax = int(sys.argv[2])
for line in open(sys.argv[1]):
    if not line.strip() or line.startswith('#'): continue
    T, S = map(eval, line.split()[:2]); n = len(leaves(T)); K = n + 2; R = list(rng(n, kmax))
    t = fitch_all(T, n); s = fitch_all(S, n); D = poly(t, s - t, K)
    print(f"n={n}")
    for (i, j) in cherries(T, n):
        T0, S0 = remove(T, {i, j}), remove(S, {i, j})
        t0, s0 = fitch_all(T0, n), fitch_all(S0, n); D0 = poly(t0, s0 - t0, K) / 4
        G = D - D0 - 2 * np.concatenate([[0], D0[:-1]])
        cm = (1 << i) | (1 << j); x = np.arange(1 << n); y0 = x & ~cm
        tw = np.where(t[y0] == t[y0 | cm], t0, t0 + 1)
        W1 = poly(tw, s0 - t0, K) / 4; Pos = G - W1
        kind = "common" if (i, j) in cherries(S, n) else "T only"
        same = splits(T0, n) == splits(S0, n)
        f = lambda P: [ka for ka in R if val(P, *ka) < 0][:3]
        mr = min((val(G, *ka) / val(D, *ka), ka) for ka in R if val(D, *ka) > 0)
        print(f"  cherry {(i,j)} {kind}{' (S°=T°)' if same else ''}: J★<0 {f(G)}, W1<0 {f(W1)}, Pos<0 {f(Pos)}, min gain/A {round(mr[0],4)} at {mr[1]}")
