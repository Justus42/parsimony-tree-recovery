"""Independent recount of the states written by zust.cpp (pure Python, scalar Fitch, own quartet code).
For every distinct state in the file it takes the stored example (T, S, cherry) and recomputes
  D, E0, E1 from their definitions, the coupling L from the formula for lambda(y) in lageanalyse/BERICHT.md section 1,
  and P_Q (and its part from 4-sets containing i or j) by brute force over all 4-sets of leaves.
usage: python3 verify.py state.bin [max_records]"""
import sys, random, itertools
from fractions import Fraction
import lesen


def parse(s):
    pos = [0]
    adj = {}
    cnt = [1000]

    def edge(a, b):
        adj.setdefault(a, []).append(b)
        adj.setdefault(b, []).append(a)

    def rd():
        if s[pos[0]] == '(':
            pos[0] += 1
            ch = []
            while True:
                ch.append(rd())
                c = s[pos[0]]
                pos[0] += 1
                if c == ')':
                    break
            v = cnt[0]
            cnt[0] += 1
            for c in ch:
                edge(v, c)
            return v
        x = 0
        while s[pos[0]].isdigit():
            x = 10 * x + int(s[pos[0]])
            pos[0] += 1
        return x

    r = rd()
    if len(adj[r]) == 2:
        a, b = adj[r]
        adj[a] = [b if w == r else w for w in adj[a]]
        adj[b] = [a if w == r else w for w in adj[b]]
        del adj[r]
    return adj


def remove(adj, leaves):
    adj = {v: list(w) for v, w in adj.items()}
    for l in leaves:
        c = adj[l][0]
        o = [w for w in adj[c] if w != l]
        adj[o[0]] = [o[1] if w == c else w for w in adj[o[0]]]
        adj[o[1]] = [o[0] if w == c else w for w in adj[o[1]]]
        del adj[c], adj[l]
    return adj


def fitch(adj, col):
    """parsimony score of the colouring col (dict leaf -> 0/1)"""
    leaves = [v for v in col]
    root = leaves[0]
    cost = 0

    def rec(v, p):
        nonlocal cost
        if v in col and v != root:
            return {col[v]}
        sets = [rec(w, v) for w in adj[v] if w != p]
        a, b = sets
        if a & b:
            return a & b
        cost += 1
        return a | b

    top = adj[root][0]
    s = rec(top, root)
    if col[root] not in s:
        cost += 1
    return cost


def lead_parts(T, S, i, j, n):
    L = list(range(n))
    D = [0] * (n + 4)
    for bits in range(1 << n):
        col = {v: (bits >> v) & 1 for v in L}
        t, s = fitch(T, col), fitch(S, col)
        D[t] += s - t
    To, So = remove(T, [i, j]), remove(S, [i, j])
    rest = [v for v in L if v not in (i, j)]
    E0 = [0] * (n + 4)
    E1 = [0] * (n + 4)
    Lam = [Fraction(0)] * (n + 4)
    for bits in range(1 << len(rest)):
        y = {v: (bits >> k) & 1 for k, v in enumerate(rest)}
        to, so = fitch(To, y), fitch(So, y)
        tcc = {}
        scd = {}
        for c in (0, 1):
            for d in (0, 1):
                x = dict(y)
                x[i], x[j] = c, d
                scd[c, d] = fitch(S, x)
                if c == d:
                    tcc[c] = fitch(T, x) - to
        dec = 1 if tcc[0] != tcc[1] else 0
        (E1 if dec else E0)[to] += so - to
        # lambda(y) = z[s(+,-)+s(-,+)-2so-2] + sum_c z^delta_c [s(c,c)-so-delta_c]
        Lam[to + 1] += scd[0, 1] + scd[1, 0] - 2 * so - 2
        for c in (0, 1):
            Lam[to + tcc[c]] += scd[c, c] - so - tcc[c]
    return D, E0, E1, Lam


def H2(d):
    X = [[0], [1], [1]]
    for e in range(3, d + 2):
        a, b = X[-1], [0] + [2 * x for x in X[-2]]
        X.append([(a[k] if k < len(a) else 0) + (b[k] if k < len(b) else 0) for k in range(max(len(a), len(b)))])
    if d == 1:
        return [Fraction(1, 2)]
    a, b = X[d], [0] + [2 * x for x in X[d - 1]]
    return [Fraction((a[k] if k < len(a) else 0), 2) + (b[k] if k < len(b) else 0) for k in range(max(len(a), len(b)))]


def path(adj, a, b):
    st = [(a, None, [a])]
    while st:
        v, p, q = st.pop()
        if v == b:
            return q
        for w in adj[v]:
            if w != p:
                st.append((w, v, q + [w]))


def size(adj, v, p, leaves):
    if v in leaves:
        return 1
    return sum(size(adj, w, v, leaves) for w in adj[v] if w != p)


def PQ(T, S, leaves, must=None):
    tot = [Fraction(0)] * 30
    for q in itertools.combinations(sorted(leaves), 4):
        if must and not set(q) & must:
            continue
        for a, b, c, d in ((q[0], q[1], q[2], q[3]), (q[0], q[2], q[1], q[3]), (q[0], q[3], q[1], q[2])):
            pab, pcd = path(T, a, b), path(T, c, d)
            if set(pab) & set(pcd):
                continue
            V = set(pab) | set(pcd)
            mid = [x for x in path(T, a, c) if x not in V]
            if mid:
                continue
            sab, scd = path(S, a, b), path(S, c, d)
            if not set(sab) & set(scd):
                continue  # S agrees
            p = [Fraction(1)]
            for v in V:
                for w in T[v]:
                    if w not in V:
                        h = H2(size(T, w, v, leaves))
                        p = [sum(p[k] * h[m - k] for k in range(len(p)) if 0 <= m - k < len(h)) for m in range(len(p) + len(h) - 1)]
            for k, x in enumerate(p):
                tot[k] += x
    return tot


def main():
    d = lesen.read(sys.argv[1])
    n = d['n']
    mx = int(sys.argv[2]) if len(sys.argv) > 2 else 40
    idx = list(range(len(d['mult'])))
    random.seed(1)
    random.shuffle(idx)
    bad = 0
    F = lesen.features(d)
    for r in idx[:mx]:
        line = d['ex'][d['eid'][r]].split()
        T, S = parse(line[0]), parse(line[1])
        i, j = map(int, line[2].split(','))
        D, E0, E1, Lam = lead_parts(T, S, i, j, n)
        ok = list(d['D'][r]) == D[:n + 1] and list(d['E0'][r]) == E0[:n - 1] and list(d['E1'][r]) == E1[:n - 1]
        ok &= all(F['L'][r][k] == Lam[k] for k in range(n + 4))
        leaves = set(range(n))
        pq = PQ(T, S, leaves)
        ok &= all(Fraction(int(d['Q'][r][k]), 2 ** (n - 4)) == pq[k] for k in range(n + 1))
        pqn = PQ(T, S, leaves, must={i, j})
        ok &= all(Fraction(int(d['Qn'][r][k]), 2 ** (n - 4)) == pqn[k] for k in range(n + 1))
        pqo = PQ(remove(T, [i, j]), remove(S, [i, j]), leaves - {i, j})
        ok &= all(Fraction(int(d['Qo'][r][k]), 2 ** (n - 6)) == pqo[k] for k in range(n + 1))
        if not ok:
            bad += 1
            print('MISMATCH', line)
    print(f'n={n}: {min(mx, len(idx))} states recounted, {bad} mismatches')


if __name__ == "__main__":
    main()
