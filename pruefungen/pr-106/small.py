"""Cross-check of mincut.cpp: A(T), B(S) for random tables at small n, by a linear program built straight from the definition
(scipy/HiGHS; every sigma(x) > l is a variable in 0..1, the program is integral).  usage: small.py MINCUT SHAPES K [PAIRS]"""
import random, re, subprocess, sys, tempfile, itertools
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from direct import edges, scores
binary, shapes, k = sys.argv[1], sys.argv[2], int(sys.argv[3]); lines = [l.strip() for l in open(shapes)]; rng = random.Random(7)
n = lines[0].count(',') + 1; L = n // 2; H = 1 << (n - 1); full = 2 * H - 1
wt = [min(bin(x).count('1'), n - bin(x).count('1')) for x in range(H)]; red = lambda y: full ^ y if y >= H else y
def minimum(cost):
    var = {}; c = []; base = 0
    for x in range(1, H):
        base += cost(x, 1)
        for l in range(1, wt[x]): var[x, l] = len(c); c.append(cost(x, l + 1) - cost(x, l))
    r, co, v, m = [], [], [], 0
    for (x, l), i in var.items():
        for y in {x} | {red(x ^ 1 << b) for b in range(n)}:
            if y and l > 1: r += [m, m]; co += [i, var[y, l - 1]]; v += [1, -1]; m += 1
    A = coo_matrix((v, (r, co)), shape=(m, len(c))) if m else None
    z = linprog(c, A_ub=A, b_ub=np.zeros(m) if m else None, bounds=(0, 1), method="highs"); return base + round(z.fun)
bad = 0
for trial in range(int(sys.argv[4]) if len(sys.argv) > 4 else 4):
    Q, eps = 1000, 50; R = lambda m: rng.randint(-m, m)
    g = [0] + [R(3000) for _ in range(L)]; p = {a: R(3000) for a in itertools.product(range(1, L + 1), repeat=3)}
    q = {(a, b, w, d): R(600) for a, b, w in itertools.product(range(1, L + 1), repeat=3) for d in (-1, 0, 1)}
    r = {(a, b, w, d): R(200) for a, b, w in itertools.product(range(1, L + 1), repeat=3) for d in range(-2, 3)} if trial % 2 else {}
    i = rng.randrange(len(lines)); t = scores(edges(eval(lines[i])), n).tolist()
    nb1 = [[red(x ^ 1 << b) for b in range(n)] for x in range(H)]; nb2 = [[red(x ^ 1 << a ^ 1 << b) for a in range(n) for b in range(a)] for x in range(H)]
    def cT(x, v): return p[t[x], v, wt[x]] + sum(q[t[y], v, wt[y], wt[x] - wt[y]] for y in nb1[x] if y) + (sum(r[t[y], v, wt[y], wt[x] - wt[y]] for y in nb2[x] if y) if r else 0)
    def cS(x, v): s = t[x]; return ((s - k) * Q if v == k else 0) + g[v] - g[s] - (eps if v < k <= s else 0) - p[v, s, wt[x]] - sum(q[v, t[y], wt[x], wt[y] - wt[x]] for y in nb1[x] if y) - (sum(r[v, t[y], wt[x], wt[y] - wt[x]] for y in nb2[x] if y) if r else 0)
    a, b = minimum(cT), minimum(cS)
    with tempfile.NamedTemporaryFile("w", suffix=".txt") as f:
        f.write(f"{n} {k} {Q} {eps}\ng {' '.join(map(str, g[1:]))}\n"); [f.write(z + " " + " ".join(map(str, key)) + f" {v}\n") for z, D in (("p", p), ("q", q), ("r", r)) for key, v in D.items()]; f.write(f"T {i}\nS {i}\n"); f.flush()
        o1 = subprocess.run([binary, shapes, "1", f.name], capture_output=True, text=True).stdout; o2 = subprocess.run([binary, shapes, "1", "-nosym", f.name], capture_output=True, text=True).stdout
    m = [tuple(map(int, re.search(r"min A = (-?\d+), min B = (-?\d+)", o).groups())) for o in (o1, o2)]; ok = m[0] == m[1] == (a, b); bad += not ok
    print(f"n = {n}, shape {i}, two-flip terms {bool(r)}: LP {(a, b)}, mincut {m[0]}, without symmetries {m[1]}", "ok" if ok else "DIFFERENT")
sys.exit(bad > 0)
