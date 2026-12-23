"""The tightest word for P found by beam.py, exactly."""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'pr-088'))
from own import *
v = compose(((0, 1), 2), ((0, 2), 1), [blk(1)] * 3)
v = act('gap', (2,), v); v = act('N', (1, 1, 1), v)
for g in (1, 2, 3):
    c = coords(act('gap', (g,), v)); n = 8 + g; p = c[0] - c[2] - c[3]
    print('n', n, 'P(z) =', p, '| [w^k] P u^(2-n), k < 12:', [int(sum(int(a) * coef(3 * j + 2 - n, k - j) * math.perm(k, j) for j, a in enumerate(p.coeffs()[:k + 1])) // math.factorial(k)) for k in range(12)], nonneg(lau(p, 2 - n)))
