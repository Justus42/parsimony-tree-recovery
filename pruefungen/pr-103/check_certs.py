"""Own check of all certificates behind ohne-abstand/BEWEIS.md, sections 4 to 6: own maps, own contributions, own list of
the cases that are needed, own positivity test (core.py).  Only data are read from the folder under review: the constants
in bounds.py, the ball K in viele-tausche/, the names in conditions.json.
usage: check_certs.py FILE [control]     FILE from dump_certs.py;  OA = folder ohne-abstand under review"""
import ast, json, math, os, random, sys, time
from fractions import Fraction
from itertools import combinations_with_replacement
from multiprocessing import Pool
from core import *

HERE = os.path.dirname(os.path.abspath(__file__))
OA = os.environ.get('OA', os.path.join(HERE, '..', '..', 'ohne-abstand'))
LET15 = ['1', '2', 'A11', 'A12', 'A22', 'B11', 'B12', 'B22', 'C11', 'C12', 'C22', 'N111', 'N112', 'N122', 'N222']


def bound(f, sg, W, C, s):
    """(C(u) Y_n - sg f) u^W, still to be multiplied by u^-n"""
    K = [NIL] * 5
    K[1] = mu(mk(C, s), up(W)); K['xyqab'.index(f)] = up(W, -sg)
    return None, K


DATA = {}
for node in ast.parse(open(os.path.join(OA, 'bounds.py')).read()).body:
    if isinstance(node, ast.Assign) and getattr(node.targets[0], 'id', '') in ('OUTER', 'MIDDLE', 'INNER'):
        DATA.setdefault(node.targets[0].id[0], ast.literal_eval(node.value))
SET = {k: [bound(*b) for b in v] for k, v in DATA.items()}
BALL = json.load(open(os.path.join(OA, '..', 'viele-tausche', 'ergebnisse', 'constants.json')))
assert all(b[2] == 'Y' for b in BALL)
SET['K'] = [bound(f, g, W, {0: c}, 10) for f, g, _, W, c in BALL]
SMALL = [(f, g, W, math.ceil(Fraction(c * 1024, 169))) for f, g, _, W, c in BALL]      # contains K/169
SET['S'] = [bound(f, g, W, {0: c}, 20) for f, g, W, c in SMALL]
SET['OM'], SET['MI'] = SET['O'] + SET['M'], SET['M'] + SET['I']


def parse(name):
    tok = name.replace('[', ' [ ').replace(']', ' ] ').split()

    def rd():
        t = tok.pop(0)
        if t == '[':
            D, K = rd(); assert tok.pop(0) == ']'
            return D, K[:2] + [(p * 5, lo, s + 2) if p else NIL for p, lo, s in K[2:]]
        if t[0] == 'F':
            return int(t[1]), [NIL] * 5
        return after(rd(), t)
    V = rd(); assert not tok
    return V


NAMES = json.load(open(os.path.join(OA, 'ergebnisse', 'conditions.json')))
COND = {n: parse(n) for n in ['F0', 'F1', 'F2'] + NAMES}
STRICT = {e: (e, [up(2, -1, 10)] + [NIL] * 4) for e in (1, 2)}       # F(e) - 2^-10 X_n u^(2-n)


def words(V, w):
    for l in reversed(w):
        V = after(V, l)
    return V


def statement(label):
    k = label[0]
    if k in ('ball', 'gap'):
        return words(SET[label[1]][label[2]], label[3])
    if k == 'gapcond':
        return None, COND[label[1]][1]
    if k == 'six':
        return words(SET['K'][label[1]], map_(label[2]))
    if k == 'shrink':
        f, g, _, W, c = BALL[label[3]]
        return words(bound(f, g, W, {0: c * label[1] * 1024 // label[2]}, 20), map_(label[4]))
    return after(COND[label[1]] if k == 'step' else STRICT[label[1]], label[2])


map_ = lambda sizes: [str(d) for d in sizes]


@lru_cache(None)
def wpow(s):
    return inz(Zz ** s, -3 * s)


def proves(V, c):
    """does the certificate c prove V >= 0 for every state with >= n0 leaves that satisfies its hypotheses?"""
    D, B, n0 = V[0], SET[c['sets']], c['n0']
    hy = [(COND[n], s, int(x)) for n, s, x in c['hyps']]
    if any(x < 0 or s < 0 for _, s, x in hy) or (D is None and hy):
        return False
    if D is not None:
        for e in range(3):                                          # F-part, polynomial in w
            r = split(D)[e] * 2 ** 40
            for h, s, x in hy:
                r -= split(h[0])[e] * mono(s) * x
            if any(y < 0 for y in r.coeffs()):
                return False
    fac = [mu(wpow(s), up(0, x, 40)) for _, s, x in hy]
    m = [mk({e: int(v) for e, v in it}, 40) for it in c['m']]
    assert len(m) == len(B)
    for j in (2, 3, 4):                                             # q, a, b must cancel: solve for one multiplier
        ids = [i for i, b in enumerate(B) if b[1][j][0]]
        r = V[1][j]
        for (h, _, _), f in zip(hy, fac):
            r = ad(r, mu(f, h[1][j]), -1)
        for i in ids[1:]:
            r = ad(r, mu(m[i], B[i][1][j]), -1)
        p, W, s = B[ids[0]][1][j]
        assert s == 0 and p in (Z1, -Z1)
        m[ids[0]] = (r[0] * p, r[1] - W, r[2])
    rest = list(V[1])
    for h, f in [(h, f) for (h, _, _), f in zip(hy, fac)] + list(zip(B, m)):
        if f[0]:
            rest = [ad(r, mu(f, k), -1) if k[0] else r for r, k in zip(rest, h[1])]
    if any(r[0] for r in rest[2:]):
        return False
    return all(nonneg(f) is True for f in m) and all(nonneg(main_part((None, rest), n)) is True for n in (n0, n0 + 1, n0 + 2))


def check(line):
    c = json.loads(line)
    return json.dumps(c['label']), proves(statement(c['label']), c), c['sets'], c['n0'], [h[0] for h in c['hyps']]


def starts_ok(V):
    return all(on_start(V, s) is True for s in STARTS)


def start_job(label):
    return starts_ok(statement(label))


def control(a):
    """scale the main term of a statement down until it is false on a start state: the certificate must fail"""
    line, seed = a
    c = json.loads(line); V = statement(c['label'])
    for k in range(1, 24):
        f = 2 ** 24 - 2 ** (24 - k) if k < 12 else 2 ** 23 >> (k - 12)      # factors 1/2, 3/4, ..., then 1/2, 1/4, ...
        W = V[0], [mu(p, up(0, f, 24)) if i < 2 and p[0] else p for i, p in enumerate(V[1])]
        if any(on_start(W, s) is False for s in STARTS):
            return True, proves(W, c)
    return False, None


def main():
    t0 = time.time(); lines = open(sys.argv[1]).read().split('\n')[:-1]
    with Pool(4) as pool:
        if len(sys.argv) > 2:
            pick = random.Random(3).sample([l for l in lines if json.loads(l)['label'][0] in ('ball', 'step')], 500)
            r = pool.map(control, [(l, 0) for l in pick], chunksize=4)
            print('control: %d false statements, %d "proved" by the certificate' % (sum(x[0] for x in r), sum(bool(x[1]) for x in r)))
            return
        ok, bad = {}, 0
        for lab, good, sets, n0, hy in pool.imap_unordered(check, lines, chunksize=16):
            if good:
                ok[lab] = sets, n0, hy
            else:
                bad += 1; print('REJECTED', lab)
        print('%d certificates, %d rejected  (%.0f s)' % (len(lines), bad, time.time() - t0), flush=True)
        has = lambda *lab, sets, n0: (lambda x: x is not None and x[0] == sets and x[1] <= n0)(ok.get(json.dumps(list(lab))))
        allgood = not bad

        def say(text, g):
            nonlocal allgood
            allgood &= g; print('  %s: %s' % (text, 'ok' if g else 'FAILED'), flush=True)
        print('section 4')
        for nm, hyp in (('O', 'O'), ('M', 'OM'), ('I', 'MI')):
            todo = [((), i) for i in range(12)]
            say('%s: 12 bounds on the 8 start states' % nm, all(pool.map(start_job, [['ball', nm, i, w] for w, i in todo])))
            say('%s: 12 bounds in K/169' % nm, all(has('gap', nm, i, [], sets='S', n0=5) for w, i in todo))
            depth = 0
            while todo:
                need = [((l,) + w, i) for w, i in todo for l in LET15]; depth += 1
                todo = [(w, i) for w, i in need if not has('ball', nm, i, list(w), sets=hyp, n0=3)]
                g = all(has('gap', nm, i, list(w), sets='S', n0=5) for w, i in todo)
                s = all(pool.map(start_job, [['ball', nm, i, w] for w, i in todo]))
                say('%s: words of %d letters: %d needed, %d without certificate, those behind a gap and on the start states' % (nm, depth, len(need), len(todo)), g and s)
                if depth > 12:
                    say('ends', False); break
        print('section 5')
        say('%d conditions on the start states' % len(COND), all(starts_ok(V) for V in COND.values()))
        n = dict(trivial=0, member=0, certificate=0, open=0)
        for name, V in COND.items():
            for l in LET15:
                W = after(V, l)
                k = ('trivial' if not any(p[0] for p in W[1]) else 'member' if any(same(W, U) for U in COND.values())
                     else 'certificate' if has('step', name, l, sets='I', n0=3) else 'open')
                n[k] += 1
        say('conditions after one letter %s' % n, n['open'] == 0)
        say('strict form', all(has('strict', e, l, sets='I', n0=3) for e in (1, 2) for l in LET15[2:]))
        print('section 6')
        say('conditions with empty sum in K/169', all(has('gapcond', x, sets='S', n0=5) for x in NAMES))
        say('six blocks from I into K', all(has('six', i, list(s), sets='I', n0=3) for i in range(12) for s in combinations_with_replacement((1, 2, 3), 6)))
        for a, b, ls in ((1, 1, (2, 3)), (9, 25, (8, 9))):
            say('%d or %d blocks lead K into %d/%d K' % (ls + (a, b)), all(has('shrink', a, b, i, list(s), sets='K', n0=5)
                for i in range(12) for n in ls for s in combinations_with_replacement((1, 2, 3), n)))
        q = Fraction(9, 25)
        say('95 = 79 + 2*8: q^2/22 <= 1/169;  after a chain 54 = 6 + 6*8: q^6 <= 1/169 < q^5', q ** 2 / 22 <= Fraction(1, 169) and q ** 6 <= Fraction(1, 169) < q ** 5)
        mm = lambda A, B: [[sum((A[i][k] * B[k][j] for k in range(5)), Z0) for j in range(5)] for i in range(5)]
        say('blocks commute', all(mm(L[a].M, L[b].M) == mm(L[b].M, L[a].M) for a in BLOCKS for b in BLOCKS))
        used = {h for x in ok.values() for h in x[2]}
        print('  conditions used as hypothesis: %d of 72' % len(used))
    print('ALL CONFIRMED' if allgood else 'NOT CONFIRMED', '(%.0f s)' % (time.time() - t0))


if __name__ == '__main__':
    main()
