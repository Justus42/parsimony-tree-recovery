"""Re-check a sample of one-variable claims written by batch.cpp with integers only: all rows of weights.py unrounded, and the
coefficients themselves (no polynomial argument) for all k <= 60 and the ten smallest admissible t.   usage: check_sample.py sample.txt first step"""
import sys
from functools import lru_cache

import weights as w

rows = lru_cache(None)(w.exact_rows)
lines = open(sys.argv[1]).read().splitlines()[int(sys.argv[2])::int(sys.argv[3])]
good = refused = direct = 0
least = 1.0
for line in lines:
    N, L, ok, *v = line.split()
    N, L = int(N), int(L)
    v = [eval(x) if "*" in x else int(x) for x in (y.replace("-", "-(", 1) + ")" if y[0] == "-" else y for y in v)]
    f0, f1 = v[:L], v[L:]
    exact = f0[0] >= 0 and f1[0] >= 0 and sum(v) >= 0
    for r in rows(N, L):
        s = sum(x * y for x, y in zip(r, v))
        if s <= 0:
            exact = False
            break
        least = min(least, s / sum(abs(x * y) for x, y in zip(r, v)))
    assert exact == (ok == "1"), (N, L, ok)
    good += exact
    refused += not exact
    if exact:
        for k in range(1, 61):
            t0 = max(0, 3 * k + 3 - N)
            for t in range(t0, t0 + 10):
                assert sum(a * b for a, b in zip(w.row(k, t, L), v)) > 0
                direct += 1
print(f"{len(lines)} sampled claims: {good} confirmed, {refused} refused by both, {direct} coefficients > 0, smallest ratio {least:.1e}")
