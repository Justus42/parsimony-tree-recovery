"""Runs the author's search (ohne-abstand/) and stores its proposals, one JSON line per certificate, each with a label
that says what it is meant to show.  Untrusted input for check_certs.py.
usage: dump_certs.py FILE [K]  (K: only section 6);  OA = folder ohne-abstand under review."""
import json, os, sys, time
from itertools import combinations_with_replacement
from multiprocessing import Pool
OA = os.environ.get('OA', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'ohne-abstand'))
sys.path.insert(0, OA)
import functional as fu
from bounds import INNER, K, K_SMALL, MIDDLE, OUTER
import prove_sum as PS
from model import join_block

LAST, _v = [None], fu.verify


def verify(t, B, hyps, m, n0=fu.N0):
    ok = _v(t, B, hyps, m, n0)
    if ok:
        LAST[0] = [[h[0], s, str(c)] for h, s, c in hyps], [sorted((e, str(v)) for e, v in x.items()) for x in m]
    return ok


fu.verify = verify
SETS = {'O': OUTER, 'M': MIDDLE, 'I': INNER, 'OM': OUTER + MIDDLE, 'MI': MIDDLE + INNER, 'S': K_SMALL, 'K': K}


def work(a):
    label, V, H, sets, tries, n0 = a
    for deltas, exts, hy in tries:
        if fu.certify(V, H[:hy], SETS[sets], deltas=deltas, exts=exts, n0=n0)[0]:
            return json.dumps(dict(label=label, sets=sets, n0=n0, hyps=LAST[0][0], m=LAST[0][1]))
    return None


STD = [((1e-4, 1e-6), (3,), 0)]
GAP = [((1e-4, 1e-6), (3, 6), 0)]


def near(V):
    return sorted((h for h in PS.CONDITIONS if h[1] <= V[1] + 2), key=lambda h: (h[1] > V[1], -h[1]))


def main():
    t0 = time.time()
    with Pool() as pool, open(sys.argv[1], 'w') as f:
        def run(jobs):
            r = pool.map(work, jobs, chunksize=2)
            f.write(''.join(x + '\n' for x in r if x))
            print(jobs[0][0][0], len(jobs), sum(x is not None for x in r), '%.0f s' % (time.time() - t0), flush=True)
            return r
        for name, tg, hy in () if len(sys.argv) > 2 else (('O', OUTER, 'O'), ('M', MIDDLE, 'OM'), ('I', INNER, 'MI')):
            todo = [((), i, h) for i, h in enumerate(tg)]
            run([(['gap', name, i, w], V, [], 'S', GAP, 5) for w, i, V in todo])
            while todo:
                todo = [((l[0],) + w, i, fu.pull(V, l)) for w, i, V in todo for l in fu.LETTERS]
                r = run([(['ball', name, i, w], V, [], hy, STD, 3) for w, i, V in todo])
                todo = [x for x, y in zip(todo, r) if y is None]
                if todo:
                    run([(['gap', name, i, w], V, [], 'S', GAP, 5) for w, i, V in todo])
        run([(['gapcond', h[0]], (h[0], None, h[2]), [], 'S', GAP, 5) for h in PS.CONDITIONS])
        block = {d: (str(d), [[fu.laurent(p, -d) for p in row] for row in join_block(d)], d, None) for d in (1, 2, 3)}
        jobs = []
        for i, k in enumerate(K):
            for sizes in combinations_with_replacement((1, 2, 3), 6):
                V = k
                for d in sizes:
                    V = fu.pull(V, block[d])
                jobs.append((['six', i, sizes], V, [], 'I', GAP, 3))
        run(jobs)
        jobs = []                                   # not in ohne-abstand/: the two facts about K quoted from viele-tausche/
        with open(os.path.join(OA, '..', 'viele-tausche', 'ergebnisse', 'constants.json')) as g:
            consts = json.load(g)
        for num, den, lengths in ((1, 1, (2, 3)), (9, 25, (8, 9))):
            for i, (s, sg, _, W, c) in enumerate(consts):
                for sizes in (x for l in lengths for x in combinations_with_replacement((1, 2, 3), l)):
                    V = fu.bound(s, sg, W, {0: c * num * 1024 // den}, 20)
                    for d in sizes:
                        V = fu.pull(V, block[d])
                    jobs.append((['shrink', num, den, i, sizes], V, [], 'K', GAP + [((0., 1e-6, 1e-5, 1e-8), (4, 6, 8), 0)], 5))
        run(jobs)
        if len(sys.argv) > 2:
            return
        jobs = []
        for h, lab in [(h, ['step', h[0]]) for h in fu.F + PS.CONDITIONS] + [(PS.strict(e), ['strict', e]) for e in (1, 2)]:
            for l in fu.LETTERS:
                V = fu.pull(h, l)
                if fu.trivial(V) or fu.key(V) in PS.MEMBERS or (lab[0] == 'strict' and not l[3]):
                    continue
                tries = [(d, e, n) for d, e in (((1e-4, 1e-6), (3, 5)), ((1e-3, 1e-5, 1e-7), (2, 3, 4))) for n in (30, 999, 15, 50)]
                jobs.append((lab + [l[0]], V, near(V), 'I', tries, 3))
        run(jobs)


if __name__ == '__main__':
    main()
