"""Checks of core.py: number of letters, formula (2) of the text, and the positivity test against 400 coefficients."""
import random
from core import *
names, reps = ['1', '2'] + EXCH, []
for n in names:
    if not any(L[n].d == L[m].d and L[n].M == L[m].M and L[n].C == L[m].C for m in reps):
        reps.append(n)
print(len(names), 'letters,', len(reps), 'different:', *reps)
PLAIN = lambda c: [int(p[0]) if len(p) else 0 for p in c]
for n in EXCH:
    a, b = map(PLAIN, L[n].C)
    assert all(len(p) < 2 for r in L[n].C for p in r)
    assert (a, b) == (([1, 0, -1, -1, 0], [0] * 5) if n[0] != 'N' else ([1, 1, -1, 0, -1], [1, 0, -1, -1, 0])), n
print('formula (2) from the definition: ok')


def coef(e, k):
    """[w^k] u^e by the product formula (Lagrange)"""
    p = e if k else 1
    for i in range(1, k):
        p *= 3 * k + e - 2 * i
    return fmpq(p, factorial(k))


T = {(e, k): coef(e, k) for e in range(-31, 19) for k in range(30)}
r, cnt = random.Random(1), {}
for i in range(4000):
    F = mk({r.randint(-30, 5) + j: r.randint(-9, 9) for j in range(r.randint(1, 12))})
    if i % 2:
        F = mu(F, mk({0: -1, 1: 1}))
    if i % 4 > 1 and F[0]:                      # add the multiple of u that makes the first 30 coefficients just >= 0
        c = [sum((x * T[F[1] + j, k] for j, x in enumerate(F[0].coeffs())), fmpq(0)) for k in range(30)]
        F = ad(F, mk({1: 1}), max(0, *[int((-c[k] / T[1, k]).ceil()) for k in range(30)]))
    a, b = nonneg(F), (min(series(F, 400)[0]) >= 0 if F[0] else True)
    if a is False and b:                        # first negative coefficient beyond 400
        b = min(series(F, 1600)[0]) >= 0
    assert a is None or a == b, (F, a, b)
    cnt[a, b] = cnt.get((a, b), 0) + 1
for i in range(300):
    F = mk({r.randint(-30, 5) + j: r.randint(-9, 9) for j in range(r.randint(1, 12))})
    if F[0]:
        assert all(x * 2 ** k == sum((int(y) * T[F[1] + j, k] for j, y in enumerate(F[0].coeffs())), fmpq(0)) for k, x in enumerate(wcoef(F, 30)))
print('coefficients against the product formula: ok')
print('positivity test (own result, first 400 coefficients all >= 0): number', cnt)
