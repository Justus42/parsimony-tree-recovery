"""JQ in the case S° = T° for larger trees: random R with N leaves, random places p (cherry {N,N+1} of T), q1 (leaf N in S),
q2 (leaf N+1 in S).  Exact states from zust (file mode), reserve = largest gamma with J - gamma*JQ ⪰ 0 at the checked places.
usage: python3 reserve.py N count seed"""
import sys, random, subprocess, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "induktionsannahme"))
import numpy as np
import lesen, ana

np.seterr(all='ignore')
N, cnt, seed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
kind = 'random'
rng = random.Random(seed)
n = N + 2


def rand_tree():
    t = {0: [100], 1: [100], 2: [100], 100: [0, 1, 2]}
    nxt = 101
    for l in range(3, N):
        E = [(u, v) for u in t for v in t[u] if u < v]
        u, v = rng.choice(E)
        t[u] = [nxt if x == v else x for x in t[u]]
        t[v] = [nxt if x == u else x for x in t[v]]
        t[nxt] = [u, v, l]
        t[l] = [nxt]
        nxt += 1
    return t


def newick(t, v, p):
    if isinstance(v, int) and v < 100 and len(t[v]) == 1 and p is not None:
        return str(v)
    ch = [newick(t, w, v) for w in t[v] if w != p]
    return '(' + ','.join(ch) + ')'


def nw(t):
    r = t[0][0]
    ch = [newick(t, w, r) for w in t[r] if w != 0]
    return '(0,(' + ','.join(ch) + '))'


lines = []
for _ in range(cnt):
    R = rand_tree()
    E = [(u, v) for u in R for v in R[u] if u < v]
    p, q1, q2 = rng.choice(E), rng.choice(E), rng.choice(E)
    if p == q1 == q2:
        continue
    T = {v: list(w) for v, w in R.items()}
    u, v = p
    T[u] = [900 if x == v else x for x in T[u]]; T[v] = [900 if x == u else x for x in T[v]]
    T[900] = [u, v, 901]; T[901] = [900, N, N + 1]; T[N] = [901]; T[N + 1] = [901]
    S = {v: list(w) for v, w in R.items()}
    def ins(t, e, leaf, name):
        a, b = e
        t[a] = [name if x == b else x for x in t[a]]; t[b] = [name if x == a else x for x in t[b]]
        t[name] = [a, b, leaf]; t[leaf] = [name]
    ins(S, q1, N, 902)
    ins(S, q2 if q2 != q1 else (902, q1[1]), N + 1, 903)
    lines.append(nw(T) + ' ' + nw(S))
fn = f'/tmp/sgg{os.getpid()}.bin'
subprocess.run(['/tmp/zust', 'file', str(n), fn], input='\n'.join(lines) + '\n', text=True, capture_output=True)
d = lesen.read(fn)
F = lesen.features(d)
F['J'] = F['D'] - F['PD']; F['JQ'] = F['DQ'] - F['PQ']
B, names = ana.functionals(n, F['D'].shape[1])
J = ana.vals(F['J'], B)[0]; JQ = ana.vals(F['JQ'], B)[0] / np.longdouble(2) ** (n - 4)
same = np.all(d['E0'] == 0, axis=1) & np.all(d['E1'] == 0, axis=1) & np.all(d['Qo'] == 0, axis=1) & ~np.all(d['D'] == 0, axis=1)
lo, hi, bad = ana.gamma_interval(J, JQ)
idx = np.where(same)[0]
i = idx[np.argmin(hi[idx])]
print(f'N={N} n={n} {kind}: {len(idx)} states with S°=T°, J* step < 0: {int((J[idx] < 0).any(axis=1).sum())}, min reserve {float(hi[i]):.4f} at {d["ex"][d["eid"][i]]}')
