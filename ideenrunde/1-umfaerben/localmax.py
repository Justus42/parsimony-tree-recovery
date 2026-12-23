"""Smallest t(x) = l(x,T) over all trees T with n leaves and colourings x such that no change of <= r leaves raises t.
Exact dynamic programme over rooted pieces. Profile: for j = 0..r flips the best gain and the set of Fitch states reaching it
(states 1={0}, 2={1}, 3={0,1}); a state with a smaller gain is dominated because the rest of the tree reacts by at most 1."""
import sys


def join_state(a, b):
    i = a & b
    return (i, 0) if i else (3, 1)


def combine(p, q, r):
    base = join_state(p[0], q[0])[1]
    out = [join_state(p[0], q[0])[0]]
    P = [(0, (p[0],))] + list(p[1:]); Q = [(0, (q[0],))] + list(q[1:])
    for j in range(1, r + 1):
        best = {}
        for a in range(j + 1):
            ga, sa = P[a]; gb, sb = Q[j - a]
            for x in sa:
                for y in sb:
                    s, c = join_state(x, y)
                    g = ga + gb + c - base
                    if best.get(s, -9) < g: best[s] = g
        m = max(best.values())
        if m >= 2: return None, 0
        out.append((m, tuple(sorted(s for s in best if best[s] == m))))
    return tuple(out), base


def close(p, q, r):
    """t-increment of the final edge if no <= r flips raise t, else None."""
    c, base = combine(p, q, r)
    if c is None or any(g > 0 for g, _ in c[1:]): return None
    return base


def run(r, nmax):
    leaf = lambda c: (c,) + tuple((0, (1, 2)) for _ in range(r))
    best = [None, {leaf(1): (0, '0'), leaf(2): (0, '1')}]
    cache = {}
    res = {}
    for n in range(2, nmax + 1):
        cur, fin = {}, None
        for a in range(1, n // 2 + 1):
            for p, (tp, wp) in best[a].items():
                for q, (tq, wq) in best[n - a].items():
                    if (p, q) not in cache: cache[p, q] = (*combine(p, q, r), close(p, q, r))
                    c, b, f = cache[p, q]
                    if c is None: continue
                    t = tp + tq + b
                    if c not in cur or t < cur[c][0]: cur[c] = (t, '(' + wp + wq + ')')
                    if f is not None and (fin is None or t < fin[0]): fin = (t, '(' + wp + wq + ')')
        best.append(cur); res[n] = fin
    return res, max(map(len, best[1:]))


if __name__ == '__main__':
    for r, nm in ((1, 40), (2, 40), (3, 40), (4, 36)):
        res, sz = run(r, nm)
        print('r', r, 'profiles', sz, 'min t by n:', {n: v[0] for n, v in res.items() if v and n >= 4})
        hit = [(n, v) for n, v in res.items() if v and n >= 6 and v[0] < n // 3 - 0 and 3 * (v[0] + 1) + 3 <= n]
        print('   first n with t+1 <= (n-3)/3:', hit[0] if hit else None, flush=True)
