"""Runs the author's search (gruppen/) and stores its proposals, one JSON line per certificate.  Untrusted input for
check_certs.py.  usage: dump_certs.py FILE;  GR = folder gruppen under review."""
import json, math, os, sys
from multiprocessing import Pool
GR = os.environ.get('GR', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'gruppen'))
sys.path.insert(0, GR)
import group                                                              # sets the path to viele-tausche
import certify as ce
LAST, _v = [None], ce.verify


def verify(row, d, hyps, target, n0, m):
    r = _v(row, d, hyps, target, n0, m)
    LAST[0] = [[sorted(F[0].items()), F[1]] for F in m] if r[0] else None
    return r


ce.verify = verify
import prove_decay as PD, prove_dense as DE


def line(row, d, hyps, t, n0):
    ok = ce.certify(row, d, hyps, t, n0)[0]
    return ok, json.dumps(dict(row=row, d=d, hyps=hyps, target=t, n0=n0, m=LAST[0] if ok else None))


def decay(a):
    w, t, hyps, n0 = a
    return line(PD.word(w)[ce.LETTER[t[0]]], sum(w), hyps, t, n0)


def dense(a):
    (_, row, d, t), hyps = a
    return line(row, d, hyps, DE.TARGETS[t], DE.N0)


if __name__ == '__main__':
    with Pool() as p, open(sys.argv[1], 'w') as f:
        jobs = []
        for rules, src in ((PD.FIRST, PD.ONE), (PD.LOWER, PD.SHAPE)):
            for W, L, r in rules:
                jobs += [(w, t, PD.box(W, src), 3 if src is PD.ONE else 5) for w in PD.multisets((1, 2, 3), L) for t in PD.box(W - 1, PD.SHAPE, r)]
        L, r = PD.LAST
        jobs += [(w, h[:4] + (math.floor(h[4] * r),), PD.box(3, PD.SHAPE), 5) for w in PD.multisets((1, 2, 3), L) for h in PD.BALL]
        out = p.map(decay, jobs, chunksize=2)
        print('decay', len(out), sum(o[0] for o in out), flush=True)
        f.write(''.join(o[1] + '\n' for o in out if o[0]))
        todo = [((i,), DE.before(DE.row_of(h), M), d, t) for t, h in enumerate(DE.TARGETS) for i, (_, M, d) in enumerate(DE.LETTERS)]
        while todo:
            out = p.map(dense, [(x, DE.BALL1) for x in todo], chunksize=4)
            bad = [x for x, o in zip(todo, out) if not o[0]]
            sm = p.map(dense, [(x, DE.SMALL) for x in bad], chunksize=2)
            f.write(''.join(o[1] + '\n' for o in out + sm if o[0]))
            print('dense', len(out), len(bad), sum(o[0] for o in sm), flush=True)
            todo = [(x[0] + (i,), DE.before(x[1], M), x[2] + d, x[3]) for x in bad for i, (_, M, d) in enumerate(DE.LETTERS)]
