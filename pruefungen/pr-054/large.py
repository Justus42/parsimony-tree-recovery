"""Checks in the real range of the theorem (reviewer's program, floating point unless stated: evidence, not proof).

Usage: python3 large.py path/to/certificates.json [parts, default ABCD] [seed for D]
 A  inequality (E) for single pairs (k, n), every k from 1 on: which cell covers it, value of (E) with the exact |A_{k-5}|
 B  search for trees that break the counting lemma (caterpillar, balanced, cherries, random, beam search for the worst tree)
 C  exact number of exceptions for caterpillars at the edge of the range against the bound
 D  exact integers: tree pairs T != S at the edge of the range that share large blocks, gap > 0 and size of c_{k-1}
"""
import json, sys, random, itertools, math
from fractions import Fraction as Fr
from math import comb, lgamma, log, exp, ceil, floor
import numpy as np
data = json.load(open(sys.argv[1])); PART = sys.argv[2] if len(sys.argv) > 2 else "ABCD"; rng = random.Random(5)
MSG = "ab*"; join = lambda p, r: r if p == "*" else p if r == "*" or p == r else "*"
IDX = {"aa":0,"bb":0,"ab":1,"ba":1,"a*":2,"b*":2,"*a":3,"*b":3,"**":4}
TERMS = [[(IDX[join(m, r2) + r1], IDX[join(m, r1) + r2], {r1, r2} == {"a", "b"}) for r1 in MSG for r2 in MSG if join(r1, r2) == r]
         for m, r in ("aa", "ab", "a*", "*a", "**")]
gr = []
for C in data["growth"]:
    z, w = float(Fr(C["z"])), float(Fr(C["w"])); wu, wd = (w, 1.) if C["kind"] == "u" else (1., w)
    gr.append(dict(kind=C["kind"], z=z, w=w, wu=wu, wd=wd, G=C["G"][0] / C["G"][1],
                   K=2 * max(wu * p[0] + z * wd * p[1] + p[2] for p in C["points"]) / C["den"]))
tb = []
for T in data["tables"]:
    tb.append(dict(q=float(Fr(T["q"])), R=T["R"], eps=T["eps"] / T["Q"], M0=max(max(c[2:4]) for c in T["cells"]) / T["Q"],
                   M1=max(max(c[4:6]) for c in T["cells"] if len(c) == 6) / T["Q"]))
cl = [(Fr(c["from"]), Fr(c["to"]), tb[c["table"]], float(Fr(c["A"])), gr[c["u"]], gr[c["d"]]) for c in data["cells"]]
cf = [(float(a), float(b), *r) for a, b, *r in cl]

# ---------- A ----------
def lines_ok(k, n): return 4 * n >= 15 * k + 520 or 2 * n >= 7 * k + 400 or 4 * n >= 13 * k + 2080
def lcomb(a, b): return lgamma(a + 1) - lgamma(b + 1) - lgamma(a - b + 1)
def lnA(n, v):
    a = lcomb(n - v, v); return v * log(2) + a + log(1 + (n - 2 * v) / (n - v))
def value(k, n):
    v = k - 5
    c = [c for c in cl if c[0] * n <= v <= c[1] * n]
    if not c: return None
    out = []
    for lo, hi, T, A, gu, gd in c:
        q, R = T["q"], T["R"]
        eu = log(gu["K"]) + (n - 1) * log(gu["G"]) - (k + R - 1) * log(gu["z"]) - A * n * log(gu["w"])
        ed = log(gd["K"]) + (n - 1) * log(gd["G"]) - (k + R) * log(gd["z"]) - q * A * n * log(gd["w"])
        la = lnA(n, v); lam = exp(max(eu - la, -700)) + exp(max(ed - la, -700)) / A
        out.append(12288 * (1 + q ** (R + 1)) ** 12 * (12 + 2 * (T["M0"] + T["M1"] * k) / T["eps"]) * lam)
    return max(out)
cnt = 0; worst = (0,); first = {}
def nmin_all(k): return min(ceil(Fr(15 * k + 520, 4)), ceil(Fr(7 * k + 400, 2)), ceil(Fr(13 * k + 2080, 4)))
KS = list(range(1, 1500)) + sorted({int(1500 * 1.02 ** i) for i in range(500)})
for k in KS if "A" in PART else ():
    n0, n1 = nmin_all(k), ceil(Fr(17 * k + 48, 4))
    ns = range(n0, n1) if k < 1500 else sorted({n0 + (n1 - 1 - n0) * i // 40 for i in range(41)} | {n0 + i for i in range(5)})
    if k < 1500:
        for name, m in (("1", ceil(Fr(15*k+520,4))), ("2", ceil(Fr(7*k+400,2))), ("3", ceil(Fr(13*k+2080,4)))):
            if m < n1: first.setdefault(name + " better than 4.25k+12", k)
        if ceil(Fr(13*k+2080,4)) < ceil(Fr(7*k+400,2)): first.setdefault("3 better than 2", k)
    for n in ns:
        assert lines_ok(k, n)
        r = value(k, n); assert r is not None, ("not covered", k, n)
        assert r < 1, (k, n, r); cnt += 1; worst = max(worst, (r, k, n))
if "A" in PART: print(f"A: {cnt} pairs (k,n), all n for k < 1500, samples up to k = {KS[-1]}: every pair covered, largest (E) = {worst[0]:.4f} at k={worst[1]}, n={worst[2]}")
if "A" in PART: print("   smallest k (whole n):", first)

# ---------- B ----------
def phi(a, b, z):
    return np.stack([sum((z if c else 1.) * a[..., x] * b[..., y] for x, y, c in t) for t in TERMS], -1)
worstB = (0,)
for gi, g in enumerate(gr if "B" in PART else ()):
    leaf = np.array([g["wu"], g["wd"], 0, 1, 0]) / g["G"]                    # normalised: W / G^size
    fin = np.array([g["wu"], g["z"] * g["wd"], 1, 0, 0]) * 2 / g["K"]        # quotient of the lemma for n = size + 1
    r = float(leaf @ fin); arg = "n=2"
    def note(v, name):
        global worstB
        s = float((v @ fin).max())
        assert s <= 1 + 1e-9, ("COUNTEREXAMPLE to counting lemma", gi, name, s)
        worstB = max(worstB, (s, gi, name))
        return s
    v = leaf; ends = {}
    for m in range(2, 3001): v = phi(v, leaf, g["z"]); note(v, "caterpillar")
    ends["caterpillar"] = note(v, "caterpillar")
    for bname, b in (("2", 1), ("4", 2), ("8", 3), ("16", 4)):
        h = leaf
        for _ in range(b): h = phi(h, h, g["z"])
        v = h
        for m in range(1500): v = phi(v, h, g["z"]); note(v, "caterpillar of blocks " + bname)
    v = leaf
    for m in range(12): v = phi(v, v, g["z"]); note(v, "balanced")
    for _ in range(60):                                                      # random shapes, 400 leaves
        L = [leaf] * 400
        while len(L) > 1:
            a = L.pop(rng.randrange(len(L))); b = L.pop(rng.randrange(len(L)) if rng.random() < .7 else -1); L.append(phi(a, b, g["z"]))
        note(L[0], "random")
    # beam: for each size keep the vectors that are extreme in many directions
    dirs = np.random.default_rng(1).random((60, 5)) ** 3; dirs = np.vstack([dirs, np.eye(5), fin])
    pool = {1: leaf[None]}
    for m in range(2, 81):
        P = np.vstack([phi(pool[a][:, None], pool[m - a][None], g["z"]).reshape(-1, 5) for a in range(1, m // 2 + 1)])
        note(P, f"beam n={m+1}"); pool[m] = P[np.unique((P @ dirs.T).argmax(0))]
    g["beam"] = float((pool[80] @ fin).max())
if "B" in PART: print("B: no tree violates the counting lemma; largest quotient %.4f (certificate %d, %s)" % worstB)
if "B" in PART: print("   worst tree found with 81 leaves, quotient per certificate:", [round(g["beam"], 2) for g in gr])

# ---------- C ----------
def cat_joint(n, kind, tmax, z, w):
    """joint generating table: number of characters by (changes, #status) for the caterpillar, scaled by floats"""
    # W components as arrays [changes, count]; leaf attached at the root each time
    S = n + 1; Z = lambda: np.zeros((tmax + 1, S))
    lf = [(1 if kind == "u" else 0), (1 if kind == "d" else 0), None, 0, None]
    W = [Z() for _ in range(5)]; W[0][0, lf[0]] = 1; W[1][0, lf[1]] = 1; W[3][0, 0] = 1; ln = 0.
    for m in range(2, n):
        N = []
        for t in TERMS:
            o = Z()
            for x, y, c in t:
                if lf[y] is None: continue
                A = W[x]
                if lf[y]: A = np.concatenate([np.zeros((tmax + 1, 1)), A[:, :-1]], 1)
                if c: A = np.concatenate([np.zeros((1, S)), A[:-1]], 0)
                o += A
            N.append(o)
        s = max(o.max() for o in N); ln += log(s); W = [o / s for o in N]
    sh = lambda A, k: np.concatenate([np.zeros((tmax + 1, k)), A[:, :S - k]], 1) if k else A
    J = sh(W[0], int(kind == "u")) + np.concatenate([np.zeros((1, S)), sh(W[1], int(kind == "d"))[:-1]], 0) + W[2]
    return 2 * J, ln
for k, n in ((237, 1019), (252, 1082)) if "C" in PART else ():
    v = k - 5; c = [c for c in cf if c[0] <= v / n <= c[1]][0]; T, A, gu, gd = c[2:]
    U = ceil(A * n); D = floor(T["q"] * U); la = lnA(n, v)
    J, ln = cat_joint(n, "u", k + T["R"], 0, 0); tot = log(J[v].sum()) + ln
    assert abs(tot - la) < 1e-6
    eu = log(J[:k + T["R"], :U].sum()) + ln - la; meanu = (J[k] * np.arange(n + 1)).sum() / J[k].sum()
    J, ln = cat_joint(n, "d", k + T["R"], 0, 0); ed = log(J[:k + T["R"] + 1, D + 1:].sum()) + ln - la; meand = (J[k] * np.arange(n + 1)).sum() / J[k].sum()
    bu = log(gu["K"]) + (n - 1) * log(gu["G"]) - (k + T["R"] - 1) * log(gu["z"]) - A * n * log(gu["w"]) - la
    bd = log(gd["K"]) + (n - 1) * log(gd["G"]) - (k + T["R"]) * log(gd["z"]) - T["q"] * A * n * log(gd["w"]) - la
    assert eu <= bu and ed <= bd
    print(f"C: caterpillar k={k} n={n} U={U} D={D}: ln(#(u<U)/|A_k-5|) = {eu:.1f} <= {bu:.1f};  ln(#(d>D)/|A_k-5|) = {ed:.1f} <= {bd:.1f};  mean u, d at t=k: {meanu:.1f}, {meand:.1f}")

# ---------- D ----------
if len(sys.argv) > 3: rng.seed(int(sys.argv[3]))
def XY(m):
    X = [comb(m - 1 - c, c) * 2 ** c for c in range((m - 1) // 2 + 1)]
    if m == 1: return [1], []
    P = [comb(m - 2 - c, c) * 2 ** c for c in range((m - 2) // 2 + 1)]
    return X, [0] + [2 * a for a in P]
def mul(a, b):                                             # exact product of polynomials, coefficients < 2^(8 SB)
    if not a or not b: return []
    pack = lambda p: int.from_bytes(b"".join(x.to_bytes(SB, "little") for x in p), "little")
    C = pack(a) * pack(b); L = len(a) + len(b) - 1; r = C.to_bytes(L * SB, "little")
    return [int.from_bytes(r[i * SB:(i + 1) * SB], "little") for i in range(L)]
def rand_shape(N):
    E = [(0, -1), (1, -1), (2, -1)]
    for n in range(3, N):
        a, b = E.pop(rng.randrange(len(E))); v = -(n - 1); E += [(a, v), (v, b), (v, n)]
    return E
def spl(E, N):
    out = set()
    for e in E:
        seen = {e[0]}; st = [e[0]]
        while st:
            v = st.pop()
            for a, b in E:
                if (a, b) == e: continue
                for p, q in ((a, b), (b, a)):
                    if p == v and q not in seen: seen.add(q); st.append(q)
        L = frozenset(x for x in seen if x >= 0); out.add(L if 0 in L else frozenset(range(N)) - L)
    return out
def sc(E, N, m):                                           # minimum changes, block with message * costs nothing either way
    adj = {}
    for a, b in E: adj.setdefault(a, []).append(b); adj.setdefault(b, []).append(a)
    def go(v, p):
        if v >= 0: return {"a": (0, 1), "b": (1, 0), "*": (0, 0)}[m[v]]        # one more change against the message
        r = [go(w, v) for w in adj[v] if w != p]
        return tuple(sum(min(x[c], x[1 - c] + 1) for x in r) for c in (0, 1))
    x = go(-1, None); return min(x)
low = (9e9,); lowg = (9e9,); np_ = 0
def pair(T, S, sizes, ks):
    global low, lowg, np_
    N = len(sizes); n = sum(sizes); gp = {}; res = {}
    for m in itertools.product("ab*", repeat=N):
        if any(c == "*" and s == 1 for c, s in zip(m, sizes)): continue
        key = tuple(c == "*" for c in m)
        if key not in gp:
            p = [1]
            for st, s in zip(key, sizes): p = mul(p, XY(s)[st])
            gp[key] = p
        a, b = sc(T, N, m), sc(S, N, m); d = res.setdefault((a, b), {}); d[key] = d.get(key, 0) + 1
    for k in ks:
        gap = tot = ck = 0
        for (a, b), d in res.items():
            for key, mu in d.items():
                p = gp[key]; at = lambda c: p[c] if 0 <= c < len(p) else 0
                tot += mu * at(k - a); gap += mu * at(k - a) * (b - a)
                if a < b: ck += mu * sum(at(c) for c in range(k - b, k - a))
        want = 2 ** k * (comb(n - 1 - k, k) + comb(n - k, k)); assert tot == want
        if k < 5: return gap                                   # positive control only
        ref = 2 ** (k - 5) * (comb(n + 4 - k, k - 5) + comb(n + 5 - k, k - 5))
        assert gap > 0, ("COUNTEREXAMPLE to the theorem", T, S, sizes, k)
        r = float(Fr(ck, ref)); low = min(low, (r, k, n, tuple(sizes))); lowg = min(lowg, (float(Fr(gap, ck)), k, n, tuple(sizes))); np_ += 1
        q, R = cf[0][2]["q"], cf[0][2]["R"]; assert ck * 12288 * 2 > ref
if "D" in PART:                                          # positive control: outside the range T can lose, known for n = 8, k = 2
    SB = 4                                               # pair found by lemmas.py, part 5
    T = [(-2, -1), (1, -3), (-3, -1), (-3, 4), (2, -4), (-4, -1), (-4, 5), (0, -5), (-5, -2), (-5, 6), (-2, -6), (-6, 3), (-6, 7)]
    S = [(-2, -1), (1, -3), (-3, -2), (-3, 4), (2, -4), (-4, -1), (-4, 5), (0, -5), (-5, -1), (-5, 6), (-2, -6), (-6, 3), (-6, 7)]
    assert pair(T, S, [1] * 8, [2]) == -2; print("D: positive control n=8, k=2: gap -2, as known")
for k, n in ((237, 1019), (252, 1082), (400, 1600), (800, 3000)) if "D" in PART else ():
    SB = n // 8 + 2
    for N in (4, 4, 4, 4, 5, 5, 6, 7) if n < 2000 else (4, 5):
        for _ in range(4):
            T, S = rand_shape(N), rand_shape(N)
            while spl(T, N) == spl(S, N): S = rand_shape(N)
            kind = rng.randrange(3); w = [1] * N
            if kind == 0:   cuts = sorted(rng.sample(range(1, n), N - 1)); w = [b - a for a, b in zip([0] + cuts, cuts + [n])]
            elif kind == 1: i = rng.randrange(N); w[i] = n - N + 1
            else:           w = [n // N] * N; w[0] += n - sum(w)
            pair(T, S, w, [k])
if "D" in PART: print(f"D: {np_} tree pairs with 4 to 7 common blocks at the edge of the range, exact: gap > 0 always; smallest c_(k-1)/|A_(k-5)| = {low}; smallest gap/c_(k-1) = {lowg}")
if "D" in PART: print("   Lemma 2 needs only c_(k-1)/|A_(k-5)| >= about 1/12288/Gamma =", 1 / 12288)
