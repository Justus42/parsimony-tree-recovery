"""Which linear inequalities between the state features hold for ALL pairs of size n, and do they stabilise in n?

For every state (pair, cherry) and every range functional c (see ana.py) the vector v = (c(F_1), ..., c(F_m)) is one data
point.  An inequality sum_r alpha_r F_r ⪰ 0 is valid for size n iff alpha . v >= 0 for all data points of size n, i.e.
alpha lies in the dual cone of the data cone.  The facets of the data cone are exactly the extreme valid inequalities
("the finite system").  We compute them with qhull (hull of 0 and the normalised points; facets through 0).

usage: python3 kegel.py FEATURES n1 n2 ...       e.g.  python3 kegel.py E,L,PD 7 8 9 10
prints for every n the extreme valid inequalities of size n, and how many data points of size n violate the
inequalities that were extreme for the sizes before.
"""
import sys
import numpy as np
from scipy.spatial import ConvexHull
import ana


def data(n, feats, V=None):
    if V is None:
        _, V, _ = ana.load(n)
    X = np.stack([V[f].astype(np.float64) for f in feats], axis=-1).reshape(-1, len(feats))
    nr = np.linalg.norm(X, axis=1)
    X = X[nr > 0] / nr[nr > 0, None]
    X = np.unique(np.round(X, 9), axis=0)
    return X


def facets(X):
    P = np.vstack([np.zeros(X.shape[1]), X])
    h = ConvexHull(P, qhull_options='Qt Q12')
    out = []
    for eq in h.equations:
        nrm, off = eq[:-1], eq[-1]
        if abs(off) < 1e-9:
            a = -nrm  # qhull normals point outward; valid inequality: a.v >= 0
            a = a / np.abs(a).max()
            out.append(np.round(a, 6))
    out = np.unique(np.array(out), axis=0) if out else np.zeros((0, X.shape[1]))
    return out


def main():
    feats = sys.argv[1].split(',')
    prev = None
    for n in map(int, sys.argv[2:]):
        X = data(n, feats)
        if prev is not None:
            viol = X @ prev.T < -1e-9
            print(f'n={n}: {X.shape[0]} directions; violate an inequality extreme at the previous sizes: {viol.any(axis=1).sum()}')
            for r in range(prev.shape[0]):
                if viol[:, r].any():
                    print('   broken:', dict(zip(feats, prev[r])), 'worst', float((X @ prev[r]).min()))
            X_all = np.vstack([Xacc, X])
        else:
            X_all = X
        try:
            Fc = facets(X_all)
        except Exception as e:
            print('  qhull failed:', e)
            Fc = np.zeros((0, len(feats)))
        print(f'n<={n}: {Fc.shape[0]} extreme valid inequalities ({", ".join(feats)} >= 0 combinations):')
        for a in Fc:
            print('   ', ' '.join(f'{x:+.4f}' for x in a))
        prev = Fc
        Xacc = X_all


if __name__ == '__main__':
    main()
