"""Find a table for check_flows with a linear program (scipy).  Nothing here has to be trusted.
usage: make_flow_table.py n k OUT  v:up:same:down ...      caps in units of 1/1000 of what a sender sends"""
import sys
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

def solve(n, k, opt, eps=None, slack=1e-4, busy=None):
    """opt: (v, up, same, down).  eps None: maximise eps, else keep it and prefer small numbers.
    busy: classes that may use flows; they get some slack for rounding, all others are exactly balanced without flows"""
    L, inf = n // 2, np.inf
    var, lo, hi, I, J, W, R = {}, [], [], [], [], [], []
    def V(name, a, b): var[name] = len(lo); lo.append(a); hi.append(b)
    def ge(ex, c):
        for q, w in ex: I.append(len(R)); J.append(var[q]); W.append(-w)
        R.append(-c)
    C = [(t, s) for t in range(1, L + 1) for s in range(1, L + 1)]
    B = {c: [] for c in C}
    for v in range(1, L + 1): V(('g', v), -inf, inf)
    V('eps', -50 if eps is None else eps, 1 if eps is None else eps)
    for side in (0, 1):
        for j, (v, *cap) in enumerate(opt):
            cl = lambda own, o: (own, o) if side == 0 else (o, own)
            for o in range(1, L + 1): V(('f', side, j, o), 0, inf); V(('F', side, j, o), 0, inf)
            for o in range(1, L + 1):
                B[cl(v, o)].append((('f', side, j, o), 1))
                for e in (0, 1, 2):
                    if cap[e] and 1 <= v + 1 - e <= L: B[cl(v + 1 - e, o)].append((('F', side, j, o), -cap[e]))
                for e in (-1, 0, 1):
                    if 1 <= o + e <= L: ge([(('F', side, j, o), 1), (('f', side, j, o + e), -1)], 0)
    for t, s in C:
        ex = B[t, s] + [(('g', t), 1), (('g', s), -1)] + ([('eps', -1)] if t < k <= s else [])
        if busy is not None and (t, s) not in busy:
            for q, w in B[t, s]: hi[var[q]] = 0
        ge(ex, (slack if busy is not None and (t, s) in busy else 0) - (s - k if t == k else 0))
    A = coo_matrix((W, (I, J)), shape=(len(R), len(lo))).tocsr()
    c = np.zeros(len(lo))
    if eps is None: c[var['eps']] = -1
    else:
        for q, i in var.items():
            if q[0] in 'fF': c[i] = 1
    r = linprog(c, A_ub=A, b_ub=R, bounds=np.c_[lo, hi], method='highs')
    if r.status: return None, var, None
    use = {c for c in C if any(r.x[var[q]] > 1e-7 for q, w in B[c]) or c[0] < k <= c[1] or c[1] < k <= c[0] or k in c and c != (k, k)}
    return r.x, var, use

if __name__ == '__main__':
    n, k, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    opt = [tuple(int(z) / 1000 * (i > 0) or int(z) for i, z in enumerate(a.split(':'))) for a in sys.argv[4:]]
    x, var, _ = solve(n, k, opt)
    e = x[var['eps']]; print('n', n, 'k', k, 'eps', e)
    if e < 1e-3: sys.exit('no table')
    x, var, use = solve(n, k, opt, e / 2)
    x, var, _ = solve(n, k, opt, e / 2, busy=use)
    if x is None: sys.exit('no slack for rounding')
    Q = 10 ** 6
    with open(out, 'w') as h:
        h.write('%d %d %d %d %d\n' % (n, k, 1000 * 100, Q, int(e / 2 * Q * .9)))
        h.write('g ' + ' '.join(str(round(x[var['g', v]] * Q)) for v in range(1, n // 2 + 1)) + '\n')
        for j, o in enumerate(opt): h.write('o %d %d %d %d %d\n' % (j, o[0], *(round(z * 100000) for z in o[1:])))
        for q, i in var.items():
            if q[0] == 'f' and x[i] > 1e-9: h.write('f %d %d %d %d\n' % (*q[1:], round(x[i] * Q)))
