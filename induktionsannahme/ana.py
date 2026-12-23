"""Evaluate candidate inequalities on all states written by zust.cpp.

A polynomial R (in the frame of the big pair) is "in range" (R ⪰ 0) iff [z^k](1+2z)^a R >= 0 for all k >= 1, a >= 0 with
n + 2a >= 3k + 3.  Since c(k,a+1) = c(k,a) + 2 c(k-1,a) and c(0,a) = 0 for our R, it suffices to check the boundary
a = amin(k).  We check k = 1..3n, k = 40, 60, 100, 200 and the two limits k -> oo (lesen.range_matrix).
Values in long double, |value| <= 1e-14 * (sum of |terms|) counts as 0.

usage: python3 ana.py n [n2 ...]      prints the JQ table, signs of E and L, and writes nothing
"""
import sys
import numpy as np
from math import comb
import lesen

TOL = 1e-14


def functionals(n, deg):
    rows, names = lesen.range_matrix(n, deg, 3 * n)
    B = np.array([[float(x) for x in r] for r in rows], dtype=np.longdouble)
    sc = np.array([max(abs(x) for x in r) or 1 for r in rows], dtype=object)
    B = np.array([[np.longdouble(x) / np.longdouble(int(s)) for x in r] for r, s in zip(rows, sc)], dtype=np.longdouble)
    return B, names


def vals(R, B):
    """R: object/int array (rows = polynomials). returns (values, scale) in long double"""
    Rl = np.array(R, dtype=np.longdouble)
    v = Rl @ B.T
    s = np.abs(Rl) @ np.abs(B).T
    v[np.abs(v) <= TOL * s] = 0
    return v, s


def load(n, path='/tmp/st%d.bin'):
    d = lesen.read(path % n)
    F = lesen.features(d)
    B, names = functionals(n, F['D'].shape[1])
    F['J'] = F['D'] - F['PD']
    F['JQ'] = F['DQ'] - F['PQ']
    V = {k: vals(F[k], B)[0] for k in ('D', 'E', 'L', 'PD', 'ZD', 'DQ', 'PQ', 'ZQ', 'J', 'JQ', 'QN', 'QA')}
    scale = np.longdouble(2) ** (n - 4)  # Q-type features carry 2^(n-4)
    for k in ('DQ', 'PQ', 'ZQ', 'JQ', 'QN', 'QA'):
        V[k] = V[k] / scale
    return d, V, names


def gamma_interval(dF, dQ):
    """largest gamma with dF - gamma dQ >= 0 for all functionals (per row); lower bound from rows with dQ < 0."""
    with np.errstate(divide='ignore', invalid='ignore'):
        r = np.where(dQ > 0, dF / dQ, np.inf)
        hi = r.min(axis=1)
        lo = np.where(dQ < 0, dF / dQ, -np.inf).max(axis=1)
        bad0 = ((dQ == 0) & (dF < 0)).any(axis=1)
    return lo, hi, bad0


def read_pairs(n, path='/tmp/st%d.bin.pairs', eid=None):
    """pairs as (multiplicity, state ids).  The ids are example indices (eid); pass eid (per record) to get record rows."""
    raw = np.fromfile(path % n if '%d' in path else path, dtype=np.int64)
    cnt = raw[0]
    out = []
    p = 1
    row = None
    if eid is not None:
        row = np.empty(len(eid), dtype=np.int64)
        row[np.asarray(eid)] = np.arange(len(eid))
    for _ in range(cnt):
        m, ln = raw[p], raw[p + 1]
        ids = raw[p + 2:p + 2 + ln]
        out.append((m, row[ids] if row is not None else ids))
        p += 2 + ln
    return out


def main():
    for n in map(int, sys.argv[1:]):
        d, V, names = load(n)
        nz = ~(np.all(d['D'] == 0, axis=1) & np.all(d['E0'] == 0, axis=1) & np.all(d['E1'] == 0, axis=1) & np.all(d['Q'] == 0, axis=1))
        dF = V['J']                              # J* step  D - (1+2z) D°
        dQ = V['JQ']
        lo, hi, bad0 = gamma_interval(dF, dQ)
        feas = (lo <= hi) & ~bad0
        print(f'n={n}: states {len(nz)}, nonzero {nz.sum()}')
        print(f'  J* step < 0 somewhere: {((dF < 0).any(axis=1) & nz).sum()} states')
        print(f'  E < 0 somewhere: {((V["E"] < 0).any(axis=1) & nz).sum()},  L < 0 somewhere: {((V["L"] < 0).any(axis=1) & nz).sum()}')
        print(f'  D < 0 somewhere (FV with >=): {((V["D"] < 0).any(axis=1)).sum()}')
        ok = hi[nz & (hi < np.inf)]
        i = np.argmin(np.where(nz, hi, np.inf))
        print(f'  JQ every cherry: max admissible gamma = {hi[i]:.4f} at {d["ex"][d["eid"][i]]};  lower bounds > 0: {(lo > 1e-12).sum()}; infeasible: {(~feas & nz).sum()}')
        # best cherry
        try:
            P = read_pairs(n, eid=d['eid'])
        except FileNotFoundError:
            P = []
        if P:
            best = []
            for m, ids in P:
                g = max(hi[j] if (lo[j] <= hi[j] and not bad0[j]) else -np.inf for j in ids)
                if all(not nz[j] for j in ids):
                    continue
                best.append((g, ids))
            g, ids = min(best, key=lambda x: x[0])
            print(f'  JQ best cherry: min over pairs of max gamma = {g:.4f}  ({len(best)} distinct pair types)  e.g. {d["ex"][d["eid"][ids[0]]]}')


if __name__ == '__main__':
    main()
