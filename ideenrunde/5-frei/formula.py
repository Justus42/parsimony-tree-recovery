"""Exact check of the rule-C formula for a cherry {i,j} of T made of two single leaves, plain Python, independent of the C++ code.
D(T,S) - D(T,S_j->i) = A_j + B2 - B0  with  A_j = #{t=k, x_i=x_j, s = l(x,S-j)+1},  B0/B2 = #{t=k, x_i!=x_j, s - l(x,S-i-j) = 0/2}."""
import random, itertools
def rtree(n, r):
    t = (0, 1)
    def ins(t, l, p):  # list all insertions
        yield (t, l)
        if isinstance(t, tuple):
            for a in ins(t[0], l, p): yield (a, t[1])
            for b in ins(t[1], l, p): yield (t[0], b)
    t = 1
    for l in range(2, n): t = r.choice(list(ins(t, l, 0)))
    return (0, t)
def drop(t, S):
    if not isinstance(t, tuple): return None if t in S else t
    a, b = drop(t[0], S), drop(t[1], S)
    return b if a is None else a if b is None else (a, b)
def graft(t, i, j):
    if not isinstance(t, tuple): return (i, j) if t == i else t
    return (graft(t[0], i, j), graft(t[1], i, j))
def ln(t, x):
    def f(t):
        if not isinstance(t, tuple): return 1 << x[t], 0
        (a, c), (b, d) = f(t[0]), f(t[1])
        return (a & b, c + d) if a & b else (a | b, c + d + 1)
    return f(t)[1]
def cherries(t):
    if not isinstance(t, tuple): return []
    if not isinstance(t[0], tuple) and not isinstance(t[1], tuple): return [t]
    return cherries(t[0]) + cherries(t[1])
r = random.Random(5); bad = tests = 0
for n, k, N in ((9, 2, 40), (12, 3, 6), (13, 3, 2)):
    for _ in range(N):
        T = rtree(n, r); S = rtree(n, r); ch = [c for c in cherries(T) if 0 not in c]
        if not ch: continue
        i, j = r.choice(ch); S1 = graft(drop(S, {j}), i, j); Sj = drop(S, {j}); Sij = drop(S, {i, j})
        D = D1 = A = B0 = B2 = nu = 0
        for x in itertools.product((0, 1), repeat=n):
            if ln(T, x) != k: continue
            s = ln(S, x); D += s - k; D1 += ln(S1, x) - k; nu += 1
            if x[i] == x[j]: A += s - ln(Sj, x)
            else:
                e = s - ln(Sij, x); B0 += e == 0; B2 += e == 2
        tests += 1; bad += D - D1 != A + B2 - B0
        if _ < 2: print(f"n={n} k={k} #A_k={nu} D={D} D'={D1} A_j={A} B0={B0} B2={B2}")
print("tests", tests, "mismatches", bad)
