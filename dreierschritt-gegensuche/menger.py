"""Second, independent count for the counterexamples to the three-leaf step.  Method: Menger.  l(x,T) = largest number of edge-disjoint paths in T joining
leaves of different colour, computed by a packing recursion (what can be sent up through an edge: nothing, a path end of colour 0, or of colour 1).
All colourings are enumerated, integers only, no Fitch sets.  Shares no code with the C++ programs or exact.py.
usage: menger.py K < pairs      (one pair "T S" of nested tuples per line)"""
import sys, numpy as np
from math import comb
NO = -99
def without(t, X):
    if type(t) is int: return None if t in X else t
    kids = [u for u in (without(s, X) for s in t) if u is not None]
    return None if not kids else kids[0] if len(kids) == 1 else tuple(kids)
def names(t): return [t] if type(t) is int else sum((names(s) for s in t), [])
def packing(t, col, N):
    """returns arrays (none, up0, up1)"""
    if type(t) is int:
        c = col[t]; z = np.zeros(N, np.int16); return z, np.where(c == 0, 0, NO).astype(np.int16), np.where(c == 1, 0, NO).astype(np.int16)
    (n1, a1, b1), (n2, a2, b2) = packing(t[0], col, N), packing(t[1], col, N)
    return np.maximum(n1 + n2, np.maximum(a1 + b2, b1 + a2) + 1), np.maximum(a1 + n2, n1 + a2), np.maximum(b1 + n2, n1 + b2)
def lengths(t, L):
    N = 1 << len(L); x = np.arange(N); col = {l: (x >> i) & 1 for i, l in enumerate(L)}; l, r = packing(t[0], col, N), packing(t[1], col, N)
    return np.maximum(l[0] + r[0], np.maximum(l[1] + r[2], l[2] + r[1]) + 1)
def adv(T, S, X):
    """D_k for the trees without the leaves in X, as dict"""
    T, S = without(T, X), without(S, X); L = names(T)
    if len(L) < 4: return {}
    t, s = lengths(T, L), lengths(S, L); return {k: int((s[t == k].astype(np.int64) - k).sum()) for k in range(int(t.max()) + 1)}
def cherries(T):
    """pairs of leaves whose removal of everything else is adjacent: two leaves with a common neighbour in the unrooted tree"""
    r = []
    def f(t):
        if type(t) is int: return
        if type(t[0]) is int and type(t[1]) is int: r.append(t)
        f(t[0]); f(t[1])
    f(T[0]); f(T[1])
    for p, q in (T, T[::-1]):   # the root is only a point on an edge
        if type(p) is int and type(q) is tuple:
            for w in q:
                if type(w) is int: r.append((p, w))
    return r
def A(D, k, a): return sum(comb(a, q) * 2 ** q * D.get(k - q, 0) for q in range(0, k + 1))
def main():
    K = int(sys.argv[1])
    for line in sys.stdin:
        if not line.strip(): continue
        T, S = [eval(x) for x in line.split()[:2]]; n = len(names(T)); D = adv(T, S, ()); print('n =', n, 'T =', str(T).replace(' ', ''), 'S =', str(S).replace(' ', '')); print('  D_k:', [D.get(k, 0) for k in range(n // 2 + 1)])
        ks = [(k, max(0, (3 * k + 4 - n) // 2)) for k in range(1, K + 1)]; base = [A(D, k, a) for k, a in ks]; tab = {}
        for ch in cherries(T):
            D2 = adv(T, S, ch)
            for l in names(T):
                if l in ch: continue
                D3 = adv(T, S, ch + (l,)); tab[ch, l] = [b - A(D2, k, a + 1) - 2 * A(D3, k - 1, a) for (k, a), b in zip(ks, base)]
        allbad = all(min(v) < 0 for v in tab.values()); rows = [ks[i] for i in range(K) if all(v[i] < 0 for v in tab.values())]
        print('  cherries', cherries(T), '| choices (cherry, l):', len(tab), '| all fail somewhere in the range:', allbad); print('  (k,a) at which EVERY choice fails:', rows[:12], '...' if len(rows) > 12 else '')
        if rows: i = ks.index(rows[0]); b = max(tab, key=lambda q: tab[q][i]); print('  at (k,a) =', rows[0], ': A(T,S) =', base[i], ', best choice', b, 'misses by', tab[b][i], ', worst', min(v[i] for v in tab.values()), '| smallest A(T,S) in range:', min(base))
if __name__ == "__main__": main()
