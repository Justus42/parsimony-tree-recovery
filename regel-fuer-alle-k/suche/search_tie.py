"""Search for the certificates that check_cert.cpp verifies.  Floating point; nothing here has to be trusted.

usage: search_cert.py N K SHAPES OUT PROCS MAXSEC [key=value ...]
  build first:  g++ -O3 -march=native -shared -fPIC -o libmincut.so mincut.cpp      (next to this file)
  SHAPES  one tree per line (nachrechnung/shapes.py N 1, without the leading weight)
  OUT     directory: todo.json (open tasks, rewritten after every task), NAME.txt (certificates), hard.txt, logs, cuts/
  keys    eta=1   use the statistics over pairs of leaves as well
          start=8 training shapes per side     warm=DIR[,DIR]  start from the average of the solutions in DIR
          eps=.01 box=4 mg=.004 mgmin=.0002    seconds of MAXSEC are not exceeded by much; run again to resume

A task is (T-shapes, S-shapes), equal or disjoint.  It is solved by cutting planes: the table must give every admissible
labelling a nonnegative cost; the minimum cut finds the worst labelling; the next table is the analytic centre of what is
left.  A few shapes are used for training, then all shapes of the task are tested and violators are added.  If there is no
table the task is halved."""
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
import ctypes, hashlib, json, multiprocessing as mp, pickle, sys, time
import numpy as np
from numpy.ctypeslib import ndpointer

HERE = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../kleine-k/suche')   # libmincut.so, see there
SC = 10 ** 8        # finer than eps / 2^(n-1), else the exact check rejects borderline tables


# ---------- characters of a shape modulo its symmetries ----------
def score(tree, n):
    x = np.arange(1 << (n - 1), dtype=np.int64)
    def rec(u):
        if isinstance(u, int): return np.where(x >> u & 1, 2, 1), 0
        (a, c), (b, d) = rec(u[0]), rec(u[1]); m = a & b
        return np.where(m == 0, 3, m), c + d + (m == 0)
    return rec(tree)[1].astype(int)

def symmetries(tree):
    """swaps of equal branches, as lists of leaf pairs"""
    def sh(u): return 'x' if isinstance(u, int) else '(' + ''.join(sorted(map(sh, u))) + ')'
    def lv(u): return [u] if isinstance(u, int) else [i for v in sorted(u, key=sh) for i in lv(v)]
    out = []
    def rec(u):
        if isinstance(u, int): return
        rec(u[0]); rec(u[1])
        if sh(u[0]) == sh(u[1]): out.append(list(zip(lv(u[0]), lv(u[1]))))
    rec(tree); return out

class Quot:
    """t, w, size per orbit; edges a, b; nb[r][dt, dw] = number of characters at distance r"""
    def __init__(q, tree, n, pairs):
        t, H = score(tree, n), 1 << (n - 1); x = np.arange(H, dtype=np.int64); al = 2 * H - 1
        half = lambda y: np.where(y & H, al ^ y, y)
        pc = np.array([bin(v).count('1') for v in x]); w = np.minimum(pc, n - pc)
        rep, gens = x.copy(), []
        for g in symmetries(tree):
            y = x.copy()
            for a, b in g: d = (x >> a ^ x >> b) & 1; y ^= d << a | d << b
            gens.append(half(y))
        while True:
            old = rep
            for g in gens: rep = np.minimum(rep, rep[g])
            rep = rep[rep]
            if (rep == old).all(): break
        u, inv, cnt = np.unique(rep, return_inverse=True, return_counts=True); inv = inv - 1       # orbit 0 = constant
        u, cnt = u[1:], cnt[1:]; q.t, q.w, q.size, q.n = t[u], w[u], cnt, len(u); q.nb = {1: {}, 2: {}}; E = []
        def count(r, y):
            dt, dw = t[y] - q.t, w[y] - q.w
            for a in range(-r, r + 1):
                for b in range(-r, r + 1):
                    m = (dt == a) & (dw == b) & (y != 0)
                    if m.any(): q.nb[r].setdefault((a, b), np.zeros(q.n, int)); q.nb[r][a, b] += m
        for i in range(n):
            y = half(u ^ 1 << i); count(1, y); ok = (y != 0) & (inv[y] != np.arange(q.n)); a, b = np.arange(q.n)[ok], inv[y][ok]
            E.append(np.minimum(a, b) << 20 | np.maximum(a, b))
            if pairs:
                for j in range(i): count(2, half(u ^ 1 << i ^ 1 << j))
        E = np.unique(np.concatenate(E)); q.a, q.b = (E >> 20).astype(np.int32), (E & (1 << 20) - 1).astype(np.int32)

_lib = None
def mincut(q, L, cost):
    global _lib
    if _lib is None:
        _lib = ctypes.CDLL(os.path.join(HERE, 'libmincut.so')); _lib.mincut.restype = ctypes.c_longlong; I = ndpointer(np.int32)
        _lib.mincut.argtypes = [ctypes.c_int, ctypes.c_int, ndpointer(np.int64), ctypes.c_longlong, I, I, I]
    out = np.zeros(q.n, np.int32)
    return _lib.mincut(q.n, L, np.ascontiguousarray(cost, dtype=np.int64), len(q.a), q.a, q.b, out), out.astype(int)


# ---------- the unknown table and its constraints ----------
class Table:
    """x = (phi, theta, [eta / 8], g); eps is fixed"""
    def __init__(s, n, k, eps, pairs):
        s.n, s.k, s.eps = n, k, eps; L = s.L = n // 2; R = range(1, L + 1)
        s.C = [(t, u, w) for w in R for t in range(1, w + 1) for u in range(1, w + 1)]; s.m = len(s.C); pos = s.m; s.ix = {}
        for r in (1, 2) if pairs else (1,):
            st = set()
            for w in R:
                for v in (w, n - w):
                    for e in range(-r, r + 1, 2):
                        if 0 <= v + e <= n and min(v + e, n - v - e) >= 1: st.add((w, min(v + e, n - v - e) - w))
            s.ix[r] = {c: pos + i for i, c in enumerate((a, b, w, d) for w, d in sorted(st) for a in range(1, w + 1) for b in range(1, w + d + 1))}
            pos += len(s.ix[r])
        s.g = pos; s.d = pos + L
        s.obj = np.array([u - k if t == k else 0. for t, u, w in s.C]); s.off = np.array([float(t < k <= u) for t, u, w in s.C])
        s.G = np.zeros((s.m, L))
        for i, (t, u, w) in enumerate(s.C): s.G[i, t - 1] += 1; s.G[i, u - 1] -= 1
    def cost(s, x, q, side):
        L = s.L; phi = np.full((L + 2,) * 3, 1e9); p = x[:s.m]
        if side: p = s.obj + s.G @ x[s.g:] - s.eps * s.off - p
        for (t, u, w), v in zip(s.C, p): phi[(u, t, w) if side else (t, u, w)] = v
        c = phi[q.t, :, q.w].copy()
        for r, ix in s.ix.items():
            th = np.zeros((L + 2,) * 3 + (2 * r + 1,))
            for (a, b, w, d), j in ix.items(): th[a, b, w, d + r] = x[j] / (8 if r == 2 else 1)
            for (dt, dw), cnt in q.nb[r].items():
                I = np.nonzero(cnt)[0]; own = (q.t + dt)[I]
                if side: c[I] -= th[:, own, q.w[I], dw + r].T * cnt[I][:, None]
                else: c[I] += th[own, :, (q.w + dw)[I], r - dw] * cnt[I][:, None]
        return np.where(np.arange(L + 2)[None, :] > q.w[:, None], 1e9, c)[:, 1:L + 1]
    def row(s, q, lab, side):
        """cost of a labelling = r . x + b"""
        L = s.L; r, b, M = np.zeros(s.d), 0., np.zeros((L + 2,) * 3); sg = -1 if side else 1
        np.add.at(M, (lab, q.t, q.w) if side else (q.t, lab, q.w), q.size); m = np.array([M[c] for c in s.C]); r[:s.m] = sg * m
        if side: r[s.g:] = m @ s.G; b = m @ s.obj - s.eps * (m @ s.off)
        for e, ix in s.ix.items():
            Z = np.zeros((L + 2,) * 3 + (2 * e + 1,))
            for (dt, dw), cnt in q.nb[e].items():
                I = np.nonzero(cnt)[0]; own = (q.t + dt)[I]
                np.add.at(Z, (lab[I], own, q.w[I], dw + e) if side else (own, lab[I], (q.w + dw)[I], e - dw), sg * q.size[I] * cnt[I])
            for c, j in ix.items(): r[j] = Z[c[0], c[1], c[2], c[3] + e] / (8 if e == 2 else 1)
        return r, b
    def write(s, fn, x, T, S):
        Q = 10 ** 9 if 2 in s.ix else 10 ** 7; z = lambda v: int(round(v * Q))
        with open(fn, 'w') as h:
            h.write('%d %d %d %d\ng %s\n' % (s.n, s.k, Q, z(s.eps), ' '.join(str(z(v)) for v in x[s.g:])))
            for c, v in zip(s.C, x):
                if z(v): h.write('p %d %d %d %d\n' % (*c, z(v)))
            for r, name in ((1, 'q'), (2, 'r')):
                for c, j in s.ix.get(r, {}).items():
                    v = z(x[j] / (8 if r == 2 else 1))
                    if v: h.write('%s %d %d %d %d %d\n' % (name, *c, v))
            h.write('T %s\nS %s\n' % (' '.join(map(str, sorted(T))), ' '.join(map(str, sorted(S)))))
        np.save(fn[:-4] + '.npy', x)

class Centre:
    """analytic centre of {y : P y + b >= z, |N y| <= box}, x = x0 + N y, N spans the solutions of the equations"""
    def __init__(s, d, eq, x0, box, bas=None):
        s.N = np.eye(d) if bas is None else bas
        if len(eq):
            E = np.array(eq) @ s.N; E /= np.maximum(np.abs(E).max(1), 1e-300)[:, None]; U, S, V = np.linalg.svd(E); s.N = s.N @ V[(S > 1e-9 * S[0]).sum():].T
        s.x0 = s.N @ (s.N.T @ x0); s.box = box; s.y = np.zeros(s.N.shape[1]); s.z = -1.; s.P = np.zeros((0, len(s.y))); s.b = np.zeros(0); s.new = []
    def add(s, r, b): s.new.append((r, b))
    def solve(s, newton):
        if s.new:
            R = np.array([a for a, _ in s.new]); s.b = np.append(s.b, np.array([c for _, c in s.new]) + R @ s.x0); s.P = np.vstack([s.P, R @ s.N]); s.new = []
        P, b, N, y = s.P, s.b, s.N, s.y; m = len(b); s.ok = False
        if not m: return s.x0 + N @ y, 1.
        sl = P @ y + b; z = min(s.z, sl.min() - .02 * max(1e-3, abs(sl.min()) + .01))
        for _ in range(newton):
            wt = m / max(abs(z), .02); sl = P @ y + b - z; x = N @ y; u, v = s.box - x, s.box + x; g = 1 / sl
            grad = np.append(P.T @ g + N.T @ (1 / v - 1 / u), wt - g.sum()); W = P * g[:, None]; K = np.zeros((len(y) + 1,) * 2)
            K[:-1, :-1] = W.T @ W + (N * (1 / u ** 2 + 1 / v ** 2)[:, None]).T @ N; K[:-1, -1] = K[-1, :-1] = -(W.T @ g); K[-1, -1] = (g ** 2).sum()
            d = np.linalg.solve(K, grad); dec = np.sqrt(max(0, d @ grad)); ds, dx = P @ d[:-1] - d[-1], N @ d[:-1]; a = 1.
            for num, den in ((sl, -ds), (u, dx), (v, -dx)):
                c = den > 0
                if c.any(): a = min(a, .9 * (num[c] / den[c]).min())
            y = y + a * d[:-1]; z = z + a * d[-1]
            if a > .8 and dec < .5: s.ok = True; break
        s.y, s.z = y, z; return s.x0 + N @ y, z


def basis(tab, spec):
    """columns = free parameters of a reduced family, spec = PHI/THETA/ETA, each part from the tables below; g is always free"""
    if not spec: return None
    ph, th, et = spec.split('/'); k = tab.k; par = {}; I = []; J = []; X = []
    def put(j, key, v=1.):
        if v: I.append(j); J.append(par.setdefault(key, len(par))); X.append(v)
    def cl(a, lo, hi): return max(-lo, min(hi, a - k))
    def part(code, r, a, b, w, d):
        """list of (key, coefficient)"""
        c, opt = code[0], code[1:]; lo, hi = (int(opt[0]), int(opt[1])) if len(opt) >= 2 and opt[:2].isdigit() else (99, 99); o = opt[2:] if lo < 99 else opt
        A, B = cl(a, lo, hi), cl(b, lo, hi)
        if 'n' in o: B = A + max(-2, min(2, b - a))                    # only the clipped difference
        if c == '0': return []
        if c == 'w': return [((r, A, B, w, d), 1.)]
        if c == 'd': return [((r, A, B, d), 1.)]                        # any dependence on dw
        if c == 'l': return [((r, A, B, 'c'), 1.), ((r, A, B, 'd'), float(d))]     # linear in dw
        if c == 'c': return [((r, A, B), 1.)]                           # no w at all
        if c == 'v': return [((r, A, B, 'c'), 1.), ((r, A, B, 'w'), float(w))]     # linear in w
        if c == 's': return [((r, A - B, d), 1.)]
    for j, (t, u, w) in enumerate(tab.C):
        for key, v in part(ph, 0, t, u, w, 0): put(j, key, v)
    for r, ix in tab.ix.items():
        for (a, b, w, d), j in ix.items():
            for key, v in part(th if r == 1 else et, r, a, b, w, d): put(j, key, v)
    for i in range(tab.L): put(tab.g + i, ('g', i))
    global LASTPAR; LASTPAR = par
    B = np.zeros((tab.d, len(par))); np.add.at(B, (I, J), X); (__name__ == '__main__') and print('free', len(par), 'of', tab.d, flush=True)
    U, S, V = np.linalg.svd(B, full_matrices=False); return U[:, S > 1e-9 * S[0]]


# ---------- one task ----------
def name(A, B): return hashlib.md5(json.dumps([A, B]).encode()).hexdigest()[:10]

def solve(task):
    A, B = task; t0 = time.time(); same = A == B; nm = name(A, B); left = lambda: MAX - (time.time() - START); Qs = {}
    if left() < 60: return task, None, 0., 0
    def Q(i, keep=True):
        if i in Qs: return Qs[i]
        q = Quot(ROWS[i], NN, PAIRS)
        if keep or len(Qs) < 200: Qs[i] = q
        return q
    def say(*a):
        with open('%s/%s.log' % (OUT, nm), 'a') as f: print(*a, file=f)
    tab = Table(NN, KK, KW['eps'], PAIRS); pick = lambda L: [L[int(i)] for i in sorted(set(np.linspace(0, len(L) - 1, min(int(KW['start']), len(L))).round()))]
    ta, tb = pick(A), pick(B); eq = ([tab.row(Q(a, False), Q(a, False).t, sd)[0] for a in A for sd in (0, 1)] if same else [])
    ck = '%s/cuts/%s' % (OUT, nm); x0 = np.zeros(tab.d)
    old = [f for d in str(KW['warm']).split(',') if os.path.isdir(d) for f in [os.path.join(d, g) for g in os.listdir(d)] if f.endswith('.npy')]
    old = [x for x in map(np.load, old) if len(x) == tab.d]
    if old: x0 = np.mean(old, 0)
    M = Centre(tab.d, eq, x0, KW['box'], basis(tab, KW['tie'])); log = []; x, z, it, val, mg = M.x0, 0., 0, 0, KW['mg']
    def cut(sd, a, lab):
        q = Q(a); o = (np.abs(lab - q.t) * q.size).sum() + (0 if same else 1e-3 * q.size.sum())
        if o == 0: return
        r, b = tab.row(q, lab, sd); M.add(r / o, b / o); log.append((sd, a, lab.astype(np.int8)))
    def save(): pickle.dump((log, ta, tb), open(ck + '.tmp', 'wb')); os.replace(ck + '.tmp', ck + '.pkl')
    if os.path.exists(ck + '.pkl'):
        lg, ta, tb = pickle.load(open(ck + '.pkl', 'rb'))
        for sd, a, lab in lg: cut(sd, a, lab.astype(int))
        x, z = M.solve(100)
    say('task', len(A), len(B), 'same' if same else 'disjoint', 'dim', tab.d, 'cuts', len(log))
    def worst(sd, a, mg):
        q = Q(a, False); C = tab.cost(x, q, sd) - mg * np.abs(np.arange(1, tab.L + 1)[None, :] - q.t[:, None])
        v, lab = mincut(q, tab.L, np.round(np.minimum(C, 1e6) * SC).astype(np.int64) * q.size[:, None]); return v / SC / q.size.sum(), lab
    while True:
        if left() < 0: save(); return task, None, z, it
        bad = 0
        for sd, L in ((0, ta), (1, tb)):
            for a in L:
                v, lab = worst(sd, a, mg)
                if v < -1e-8 and (not same or (lab != Q(a).t).any()):
                    cut(sd, a, lab); bad += 1
                    if len(ta) + len(tb) <= 6:
                        for m2 in (.01, .03, .1): cut(sd, a, worst(sd, a, mg + m2)[1])
        if not bad:
            val += 1; V = []; rest = [(0, a) for a in A if a not in ta] + [(1, b) for b in B if b not in tb]; cnt = 0
            for i in np.random.default_rng(val).permutation(len(rest)):
                sd, a = rest[i]; v, lab = worst(sd, a, 0); cnt += 1
                if v < -1e-8: V.append((v, sd, a)); cut(sd, a, lab)
                if len(V) >= 12 or left() < 0: break
            say('  test', val, 'round', it, 'z %.4f' % z, 'violated', len(V), 'of', cnt, '(%d)' % len(rest), '%.0fs' % (time.time() - t0))
            if not V and cnt == len(rest): save(); tab.write('%s/%s.txt' % (OUT, nm), x, A, B); return task, True, z, it
            V.sort(); new = [[a for _, s2, a in V if s2 == sd][:5] for sd in (0, 1)]
            if same: ta = tb = sorted(set(ta) | set(new[0]) | set(new[1]))
            else: ta, tb = ta + new[0], tb + new[1]
        x, z = M.solve(25 if it < 60 else 100); it += 1
        if not np.isfinite(x).all() or not np.isfinite(z): M.y = np.zeros(len(M.y)); M.z = -1.; x, z = M.solve(200)
        if not np.isfinite(x).all() or not np.isfinite(z): return task, False, -9., it
        if it % 8 == 0: save()
        if it % 25 == 0: say('  round', it, 'z %.4f margin %.4f bad %d' % (z, mg, bad), '%.0fs' % (time.time() - t0))
        while mg >= KW['mgmin'] and -.5 < z < 1.5 * mg and M.ok: mg /= 2
        if mg < KW['mgmin'] and it > 3: save(); return task, False, z, it

def splits(tree, n):
    """number of splits by size of the smaller side; the first entry counts cherries"""
    c = set()
    def rec(u):
        if isinstance(u, int): return frozenset([u])
        s = rec(u[0]) | rec(u[1]); c.add(min(s, frozenset(range(n)) - s, key=lambda z: (len(z), sorted(z)))); return s
    rec(tree); return tuple(sum(len(z) == i for z in c) for i in range(2, n // 2 + 1))

if __name__ == '__main__':
    NN, KK, OUT, PROCS, MAX = int(sys.argv[1]), int(sys.argv[2]), sys.argv[4], int(sys.argv[5]), float(sys.argv[6]); START = time.time()
    KW = dict(eps=.01, box=4, mg=.004, mgmin=.0002, start=8, eta=0, warm='', tie=''); KW.update((a.split('=')[0], a.split('=')[1]) for a in sys.argv[7:])
    KW = {a: v if a in ('warm', 'tie') else float(v) for a, v in KW.items()}; PAIRS = KW['eta'] > 0; ROWS = [eval(l) for l in open(sys.argv[3])]
    os.makedirs(OUT + '/cuts', exist_ok=True); tf = OUT + '/todo.json'
    if not os.path.exists(tf):                  # diagonal and rest, per number of cherries (2 to 4 together)
        F = [splits(r, NN) for r in ROWS]; al = sorted(range(len(ROWS)), key=lambda i: F[i]); todo = []
        for c in sorted({max(4, f[0]) for f in F}):
            g = [i for i in al if max(4, F[i][0]) == c]; r = [i for i in al if i not in set(g)]; todo += [[g, g]] + ([[g, r]] if r else [])
    else: todo = json.load(open(tf))
    half = lambda L: (L[:len(L) // 2], L[len(L) // 2:]); run = {}; stop = False
    with mp.Pool(PROCS) as pool:
        while todo or run:
            todo.sort(key=lambda t: len(t[0]) * len(t[1]))
            while todo and len(run) < PROCS and not stop: t = todo.pop(); run[name(*t)] = (t, pool.apply_async(solve, (t,)))
            if not run: break
            time.sleep(.2)
            for nm in [a for a, (_, r) in run.items() if r.ready()]:
                t, r = run.pop(nm); _, ok, z, it = r.get(); A, B = t
                print(time.strftime('%H:%M:%S'), 'same' if A == B else 'disjoint', len(A), 'x', len(B), nm, 'time over' if ok is None else 'OK' if ok else 'no table', 'z %.4f rounds %d' % (z, it), 'open', len(todo) + len(run), flush=True)
                if ok is None: todo.append(t); stop = True
                elif not ok:
                    if len(A) == len(B) == 1: open(OUT + '/hard.txt', 'a').write('%d %d\n' % (A[0], B[0])); print('  no table for the single pair', A, B, flush=True)
                    elif A == B: a, b = half(A); todo += [[a, a], [b, b], [a, b], [b, a]]
                    elif len(A) >= len(B): a, b = half(A); todo += [[a, B], [b, B]]
                    else: a, b = half(B); todo += [[A, a], [A, b]]
                json.dump(todo + [v[0] for v in run.values()], open(tf + '.new', 'w')); os.replace(tf + '.new', tf)
    print('open tasks', len(todo))
