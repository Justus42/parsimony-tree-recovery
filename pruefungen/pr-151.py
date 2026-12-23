"""Reviewer's program for pull request 151. Own code, nothing is taken from the repository.

Every definition is evaluated literally as in the Lean files:
  score       minimum of the number of changed edges over ALL states of the inner vertices (no Fitch, no Sankoff)
  IsWithout   T' is the tree whose scores are those of T, minimised over the states of i and j; found by comparing score tables
              with all trees on the other leaves, and compared with cutting off i, j and smoothing vertices of degree 2
  CherryStep  coefficient of z^k in (1+2z)^a (Delta(T,S) - (1+2z) Delta(T',S')) >= 0, k >= 1, n + 2a >= 3k + shift  (shift = 3)
  ComposedOf  partition of the leaves into common rooted subtrees, by dynamic programming over all sets of leaves
All k: k < 80 one by one, larger k with polynomials in k. All a: smallest a (cherryStep_of_smallest), and a few more as a test.
Usage: python3 -I pr-151.py 8        (n = 4 .. 8, all pairs; 9 needs about 3 GB)
"""
import sys, itertools, time
from math import comb
from functools import lru_cache
import numpy as np


def all_trees(n):
    """Edge lists; leaves 0..n-1, inner vertices n..2n-3. Leaf m is inserted into every edge."""
    trees = [[(0, 1)]]
    inner = n
    for m in range(2, n):
        new = []
        for t in trees:
            for e in range(len(t)):
                a, b = t[e]
                new.append(t[:e] + t[e + 1:] + [(a, inner), (inner, b), (inner, m)])
        trees = new
        inner += 1
    return trees


def score_tables(n, trees):
    N = max(2 * n - 2, 2)
    g = np.arange(1 << N, dtype=np.uint32)
    bit = [((g >> v) & 1).astype(np.uint8) for v in range(N)]
    xor = {(a, b): bit[a] ^ bit[b] for a in range(N) for b in range(N) if a != b}
    out = np.empty((len(trees), 1 << n), dtype=np.uint8)
    for r, t in enumerate(trees):
        c = np.zeros(1 << N, dtype=np.uint8)
        for e in t:
            c += xor[e]
        out[r] = c.reshape(-1, 1 << n).min(axis=0)
    return out


def sides(n, t):
    """All leaf sets that an edge cuts off, both sides."""
    adj = {}
    for a, b in t:
        adj.setdefault(a, []).append(b)
        adj.setdefault(b, []).append(a)
    def down(u, v):
        s, st = 0, [(u, v)]
        while st:
            x, p = st.pop()
            if x < n:
                s |= 1 << x
            st += [(y, x) for y in adj[x] if y != p]
        return s
    return frozenset(down(a, b) for a, b in t) | frozenset(down(b, a) for a, b in t)


def cherries(n, t):
    nb = {}
    for a, b in t:
        for x, y in ((a, b), (b, a)):
            if x < n:
                nb[x] = y
    return [(i, j) for i in range(n) for j in range(i + 1, n) if nb[i] == nb[j]]


def cut(n, t, i, j):
    """Remove the leaves i, j, smooth vertices of degree 2; the splits of the result, leaves renamed in order."""
    adj = {}
    for a, b in t:
        adj.setdefault(a, set()).add(b)
        adj.setdefault(b, set()).add(a)
    for x in (i, j):
        (p,) = adj.pop(x)
        adj[p].discard(x)
        while p >= n and len(adj[p]) <= 2:
            q = adj.pop(p)
            for y in q:
                adj[y].discard(p)
            if len(q) == 2:
                a, b = q
                adj[a].add(b); adj[b].add(a)
                break
            if len(q) == 0:
                break
            (p,) = q
    names = {x: r for r, x in enumerate(x for x in range(n) if x not in (i, j))}
    r = n - 2
    for v in adj:
        if v >= n:
            names[v] = r
            r += 1
    return sides(n - 2, [(names[a], names[b]) for a in adj for b in adj[a] if a < b])


def shape_reps(n, trees, side):
    """One tree of every shape (orbit of the renamings of the leaves), by a canonical form."""
    seen, reps = set(), []
    for r, t in enumerate(trees):
        adj = {}
        for a, b in t:
            adj.setdefault(a, []).append(b); adj.setdefault(b, []).append(a)
        def canon(v, p):
            return "(" + "".join(sorted(canon(w, v) for w in adj[v] if w != p)) + ")"
        c = min(canon(v, None) for v in adj)
        if c not in seen:
            seen.add(c); reps.append(r)
    return reps


def blocks(n, A, B):
    """Smallest m with ComposedOf T S m. A set is a common rooted subtree if both trees cut it off and have the same
    smaller sides inside it."""
    common = [s for s in A & B if s != (1 << n) - 1 and
              {x for x in A if x & ~s == 0} == {x for x in B if x & ~s == 0}]
    by = {}
    for s in common:
        by.setdefault(s & -s, []).append(s)
    @lru_cache(None)
    def f(rest):
        if not rest:
            return 0
        return 1 + min(f(rest & ~s) for s in by[rest & -rest] if s & ~rest == 0)
    return f((1 << n) - 1)


def pmul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            r[i + j] += x * y
    return r


def amin(k, n, shift):
    return max(0, -((n - 3 * k - shift) // 2))


def value(c, k, a):
    return sum(c[m] * comb(a, k - m) * 2 ** (k - m) for m in range(min(len(c), k + 1)))


K0 = 80


def tail(c, n, shift, strict):
    """All k >= K0 with the smallest a: for k = k0 + 2x the value is a positive number times a polynomial in x."""
    M = len(c) - 1
    for k0 in (K0, K0 + 1):
        a0 = amin(k0, n, shift)
        assert all(amin(k0 + 2 * x, n, shift) == a0 + 3 * x for x in range(50))
        tot = [0]
        for m in range(M + 1):
            p = [c[m] * 2 ** (M - m)]
            for i in range(m):
                p = pmul(p, [k0 - i, 2])
            for i in range(m + 1, M + 1):
                p = pmul(p, [a0 - k0 + i, 1])
            tot = [(tot[i] if i < len(tot) else 0) + (p[i] if i < len(p) else 0) for i in range(max(len(tot), len(p)))]
        if any(x < 0 for x in tot) or (strict and tot[0] <= 0):
            return False
    return True


def violations(c, n, shift):
    """Control outside the range: for how many k <= 30 the inequality fails for the smallest a with n + 2a >= 3k + shift."""
    return sum(value(c, k, amin(k, n, shift)) < 0 for k in range(1, 31))


def holds(c, n, strict=False):
    """The inequality for all k >= 1 and all a with n + 2a >= 3k + 3."""
    shift = 3
    c = [int(x) for x in c]
    low = 1 if strict else 0
    for k in range(1, K0):
        a = amin(k, n, shift)
        for b in ((a, a + 1, a + 2, a + 5) if k < 12 else (a,)):
            if value(c, k, b) < low:
                return False
    if not tail(c, n, shift, strict):
        assert any(value(c, k, amin(k, n, shift)) < low for k in range(K0, 3000)), ("undecided", c)
        return False
    return True


def main(top):
    data = {}
    for n in range(2, top + 1):
        t0 = time.time()
        trees = all_trees(n)
        tab = score_tables(n, trees)
        side = [sides(n, t) for t in trees] if n <= 8 else None
        index = {row.tobytes(): r for r, row in enumerate(tab)}
        assert len(index) == len(trees)                     # different trees have different scores
        data[n] = (trees, tab, side, index)
        if n < 4:
            continue
        reps = shape_reps(n, trees, side)
        f = np.arange(1 << n)
        K = n // 2 + 2
        ptab, pside, pindex = data[n - 2][1], data[n - 2][2], data[n - 2][3]
        # IsWithout: for every pair i, j and every tree the number of the smaller tree
        without, wrong = {}, 0
        need = sorted({c for r in reps for c in cherries(n, trees[r])})
        for i, j in need:
            rest = [x for x in range(n) if x not in (i, j)]
            base = np.zeros(1 << (n - 2), dtype=np.int64)
            for r, x in enumerate(rest):
                base |= ((np.arange(1 << (n - 2)) >> r) & 1) << x
            m = np.minimum(np.minimum(tab[:, base], tab[:, base | 1 << i]),
                           np.minimum(tab[:, base | 1 << j], tab[:, base | 1 << i | 1 << j]))
            m = np.ascontiguousarray(m)
            without[i, j] = np.array([pindex[row.tobytes()] for row in m])      # exists, and is unique (index)
            test = range(len(trees)) if n <= 7 else range(0, len(trees), 1 + len(trees) // 3000)
            wrong += sum(cut(n, trees[r], i, j) != pside[without[i, j][r]] for r in test)
        memo, memoP, memo2, memo1 = {}, {}, {}, {}
        cnt = dict(pairs=0, cherries=0, fail=0, out2=0, out1=0, pfail=0, pfour=0, big=0, bigcherries=0, suitable=0, nosuit=0,
                   somefail=0, mixed=0, allfail=0)
        for r in reps:
            t = tab[r]
            ind = np.stack([(t == k) for k in range(K)], axis=1).astype(np.int32)
            D = (tab.astype(np.int32) - t.astype(np.int32)) @ ind                # D[S, k]
            other = np.arange(len(trees)) != r
            ch = cherries(n, trees[r])
            step, out, same, four = [], [], [], []
            def lookup(R, memo, f, *args):
                u, inv = np.unique(R, axis=0, return_inverse=True)
                res = []
                for row in u:
                    key = tuple(row.tolist())
                    if key not in memo:
                        memo[key] = f(key, n, *args)
                    res.append(memo[key])
                return np.array(res)[inv.ravel()]
            for i, j in ch:
                w = without[i, j]
                pt = ptab[w[r]]
                pind = np.stack([(pt == k) for k in range(K)], axis=1).astype(np.int32)
                Dp = (ptab.astype(np.int32) - pt.astype(np.int32)) @ pind
                Dp = Dp[w]
                R = D.copy()
                R -= Dp
                R[:, 1:] -= 2 * Dp[:, :-1]
                assert not Dp[:, -1].any()
                step.append(lookup(R, memo, holds))
                if n <= 8:
                    cnt["out2"] += int(lookup(R, memo2, violations, 2)[other].sum())
                    out.append(lookup(R, memo1, violations, 1))
                same.append(w == w[r])
            pst = lookup(D, memoP, holds, True)
            cnt["pairs"] += int(other.sum())
            cnt["cherries"] += len(ch) * int(other.sum())
            cnt["fail"] += sum(int((~s & other).sum()) for s in step)
            if n <= 8:
                cnt["out1"] += sum(int(s[other].sum()) for s in out)
            cc = {c for c in ch}
            if n <= 8:
                for s in np.nonzero(other)[0]:
                    fourp = n == 8 and len(cc & set(cherries(n, trees[s]))) == 4
                    cnt["pfour"] += fourp
                    cnt["pfail"] += not pst[s]
                    assert pst[s] or fourp
                    assert not (fourp and pst[s])
                    if n >= 7 and blocks(n, side[r], side[s]) > 6:
                        cnt["big"] += 1
                        cnt["bigcherries"] += len(ch)
                        ok = [not same[q][s] for q in range(len(ch))]            # n - 2 < 8: no exceptional pair
                        cnt["suitable"] += sum(ok)
                        cnt["nosuit"] += not any(ok)
                        cnt["somefail"] += not any(ok[q] and step[q][s] for q in range(len(ch)))
                        o = [out[q][s] == 0 for q in range(len(ch)) if ok[q]]
                        cnt["mixed"] += any(o) and not all(o)
                        cnt["allfail"] += not any(o)
            else:
                cnt["pfail"] += int((~pst & other).sum())
        print(f"n={n}: {len(trees)} trees, {len(reps)} shapes, {cnt['pairs']} pairs, {cnt['cherries']} cherries; "
              f"T' differs from cutting: {wrong}")
        print(f"   J* violated: {cnt['fail']}" + (f"; control outside the range, k <= 30, cases (pair, cherry, k): {cnt['out2']} with 3k+2, "
                                                  f"{cnt['out1']} with 3k+1" if n <= 8 else ""))
        print(f"   P* violated: {cnt['pfail']}" + (f", pairs (2,2,2,2): {cnt['pfour']}" if n <= 8 else ""))
        if n in (7, 8):
            print(f"   more than six blocks: {cnt['big']} pairs with {cnt['bigcherries']} cherries, {cnt['suitable']} suitable; "
                  f"pairs without suitable cherry: {cnt['nosuit']}; weaker hypothesis violated: {cnt['somefail']}")
            print(f"   the same pairs with 3k+1: some suitable cherry fails and another holds: {cnt['mixed']}, all fail: {cnt['allfail']}")
        print(f"   {time.time() - t0:.0f} s", flush=True)


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 8)
