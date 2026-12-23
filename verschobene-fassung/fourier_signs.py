"""S = T: D_k(T,T,v) = const - 2^-n sum_w c(w) (-1)^(w.v).  If all c(w) >= 0 for w != 0, v = 0 would trivially be the minimum.  Counts wrong signs, all shapes."""
import os, sys; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'neuer-zugang'))
import numpy as np
from certify import shapes, lengths
def wht(a):
    a = a.astype(np.int64).copy(); h = 1; N = len(a)
    while h < N: a = a.reshape(-1, 2, h); a = np.stack([a[:, 0] + a[:, 1], a[:, 0] - a[:, 1]], 1).reshape(-1); h *= 2
    return a
for n in (6, 9, 10, 12):
    k = (n - 3) // 3; bad = []
    for tr in shapes(n): t = lengths(n, tr); c = -wht(t == k) * wht(t); bad.append(int((c[1:] < 0).sum()))
    print('n', n, 'k', k, 'shapes', len(bad), 'frequencies with the wrong sign per shape: min', min(bad), 'max', max(bad), 'of', 2**(n-1) - 1, 'even ones')
