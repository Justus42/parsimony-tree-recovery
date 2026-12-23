"""Streaming analysis of one state file (any n, written for n = 10), plus the cone test against smaller n.

usage: python3 gross.py n FEATS base_n1,base_n2,...     e.g.  python3 gross.py 10 E,L,PD 6,7,8,9
prints: signs of the J* step, of E, L, D;  JQ (every cherry, best cherry, case S° = T°);
        cone test: data points of size n outside the cone of the base sizes, and the extreme valid inequalities after
        adding them.
"""
import sys
import numpy as np
from scipy.spatial import ConvexHull
import strom, ana

np.seterr(divide='ignore', invalid='ignore')


def hull(X):
    P = np.vstack([np.zeros(X.shape[1]), X])
    h = ConvexHull(P, qhull_options='Qt Q12')
    fac = []
    for eq in h.equations:
        if abs(eq[-1]) < 1e-9:
            a = -eq[:-1]
            fac.append(np.round(a / np.abs(a).max(), 6))
    fac = np.unique(np.array(fac), axis=0)
    verts = P[[i for i in h.vertices if i > 0]]
    return fac, verts


def dirs(Vs, feats):
    X = np.stack([np.asarray(Vs[f], dtype=np.float64) for f in feats], axis=-1).reshape(-1, len(feats))
    nr = np.linalg.norm(X, axis=1)
    X = X[nr > 0] / nr[nr > 0, None]
    return np.unique(np.round(X, 9), axis=0)


def main():
    n = int(sys.argv[1])
    feats = sys.argv[2].split(',')
    base = [int(x) for x in sys.argv[3].split(',')] if len(sys.argv) > 3 else []
    # cone of the base sizes
    fac = verts = None
    if base:
        Xb = np.vstack([dirs(ana.load(b)[1], feats) for b in base])
        fac, verts = hull(Xb)
        print(f'base sizes {base}: {len(fac)} extreme valid inequalities over ({",".join(feats)}):')
        for a in fac:
            print('   ', ' '.join(f'{x:+.4f}' for x in a))
    mats, names = strom.feature_mats(n)
    allf = list(strom.FEAT)
    tot = 0
    cnt = dict(step=0, E=0, L=0, D=0)
    HI, LO, BAD, SAME, NZ, EID = [], [], [], [], [], []
    worst = (np.inf, None)
    outside = []
    nout = 0
    fworst = None
    for _, off, mult, eid, v in strom.chunks(f'/tmp/st{n}.bin'):
        W = strom.values(v, mats, n, allf)
        nz = ~np.all(v == 0, axis=1)
        step = W['J']
        cnt['step'] += int(((step < 0).any(axis=1) & nz).sum())
        cnt['E'] += int(((W['E'] < 0).any(axis=1) & nz).sum())
        cnt['L'] += int(((W['L'] < 0).any(axis=1) & nz).sum())
        cnt['D'] += int(((W['D'] < 0).any(axis=1) & nz).sum())
        lo, hi, bad = ana.gamma_interval(step, W['JQ'])
        b = strom.blocks_of(n)
        same = np.all(v[:, b['E0'][0]:b['E1'][1]] == 0, axis=1) & np.all(v[:, b['Qo'][0]:b['Qo'][1]] == 0, axis=1) & nz
        HI.append(np.asarray(hi, dtype=float)); LO.append(np.asarray(lo, dtype=float)); BAD.append(bad); SAME.append(same); NZ.append(nz); EID.append(eid.copy())
        i = np.argmin(np.where(nz, hi, np.inf))
        if hi[i] < worst[0]:
            worst = (float(hi[i]), off + i, names[int(np.argmin(np.where((W['JQ'])[i] > 0, step[i] / (W['JQ'])[i], np.inf)))])
        tot += len(v)
        if fac is not None:
            X = np.stack([np.asarray(W[f], dtype=np.float64) for f in feats], axis=-1).reshape(-1, len(feats))
            nr = np.linalg.norm(X, axis=1)
            X = X[nr > 0] / nr[nr > 0, None]
            o = (X @ fac.T < -1e-9).any(axis=1)
            nout += int(o.sum())
            Xf = np.stack([np.asarray(W[f], dtype=np.float64) for f in feats], axis=-1)
            nf = np.linalg.norm(Xf, axis=-1)
            vv = np.einsum('sfm,rm->rsf', Xf, fac) / np.where(nf > 0, nf, 1)[None]
            if fworst is None:
                fworst = [(np.inf, None, None, None)] * len(fac)
            for r in range(len(fac)):
                a = np.unravel_index(np.argmin(vv[r]), vv[r].shape)
                if vv[r][a] < fworst[r][0]:
                    fworst[r] = (float(vv[r][a]), int(eid[a[0]]), names[a[1]], [float(Xf[a][q]) for q in range(len(feats))])
            if o.any():
                outside.append(np.unique(np.round(X[o], 9), axis=0))
    HI, LO, BAD, SAME, NZ, EID = map(np.concatenate, (HI, LO, BAD, SAME, NZ, EID))
    ex = open(f'/tmp/st{n}.bin.ex').read().splitlines()
    print(f'n={n}: {tot} states')
    print(f'  J* step < 0 somewhere: {cnt["step"]};  E < 0: {cnt["E"]};  L < 0: {cnt["L"]};  D < 0: {cnt["D"]}')
    print(f'  JQ every cherry: max admissible gamma {worst[0]:.4f} at {ex[EID[worst[1]]]} (functional {worst[2]}); infeasible {int(((LO > HI) | BAD)[NZ].sum())}')
    s = np.where(SAME, HI, np.inf)
    print(f'  JQ for S° = T°: {int(SAME.sum())} states, min max-gamma {s.min():.4f} at {ex[EID[int(s.argmin())]]}')
    np.save(f'/tmp/hi{n}.npy', HI)
    np.save(f'/tmp/same{n}.npy', SAME)
    # best cherry
    P = ana.read_pairs(n, eid=EID)
    g_best = np.inf
    arg = None
    feas = (LO <= HI) & ~BAD
    for m, ids in P:
        if not NZ[ids].any():
            continue
        g = np.max(np.where(feas[ids], HI[ids], -np.inf))
        if g < g_best:
            g_best, arg = g, ids
    print(f'  JQ best cherry: min over pairs of max gamma {g_best:.4f} e.g. {[ex[EID[j]] for j in arg]}')
    if fac is not None:
        print(f'  cone test: {nout} data points of size {n} outside the cone of sizes {base}')
        if outside:
            Xo = np.unique(np.vstack(outside), axis=0)
            fac2, _ = hull(np.vstack([verts, Xo]))
            print(f'  after adding size {n}: {len(fac2)} extreme valid inequalities:')
            for a in fac2:
                print('   ', ' '.join(f'{x:+.4f}' for x in a))
            for r, a in enumerate(fac):
                if fworst[r][0] < -1e-9:
                    w = fworst[r]
                    print(f'   broken: {a} min {w[0]:.4f} at {ex[w[1]]} functional {w[2]} values {dict(zip(feats, np.round(w[3], 6)))}')


if __name__ == '__main__':
    main()
