"""Exact check of all certificates of schranke-3-5k, written from BEWEIS.md (reviewer's program).

Usage: python3 -I certs.py path/to/certificates.json
Standard library only. Tables and growth certificates: integers/Fractions.
Cells: rational interval arithmetic with outward rounding, no floating point in any decision.
"""
import json, sys
from fractions import Fraction as Fr
from itertools import product

data = json.load(open(sys.argv[1]))
fails = 0
def need(ok, *msg):
    global fails
    if not ok:
        fails += 1
        print("FAIL", *msg)

# ---------- 1. balance tables, section 4 ----------
sgn = lambda x: (x > 0) - (x < 0)
tabs = []
for ti, T in enumerate(data["tables"]):
    q, L, R, Q = Fr(T["q"]), T["L"], T["R"], T["Q"]
    qa, qb = q.numerator, q.denominator
    base = {}
    for c in T["cells"]:
        i, j = c[0], c[1]
        need((i, j) not in base, "duplicate", ti, i, j)
        need(-L <= i <= R and -L <= j <= R, "range", ti, c)
        need(len(c) == 4 or (len(c) == 6 and j == -L), "shape", ti, c)
        need(all(v >= 0 for v in c[2:]), "sign", ti, c)
        base[i, j] = tuple(c[2:]) + (0,) * (6 - len(c))      # f, h, slope f, slope h
    def val(i, j):                                           # value of (f, h) at any integers i, j
        ii, jj = min(max(i, -L), R), min(max(j, -L), R)
        f, h, sf, sh = base.get((ii, jj), (0, 0, 0, 0))
        m = max(0, -L - j)
        return f + m * sf, h + m * sh
    for x in range(-L - 5, R + 6):
        need(val(R, x)[0] == 0, "f at i=R", ti, x)
        need(val(x, R)[1] == 0, "h at j=R", ti, x)
    g = {-1: T["g"][0], 0: T["g"][1], 1: T["g"][2]}
    need(g[-1] == 0 and T["eps"] > 0 and 0 < q < 1, "header", ti)
    def slack(i, j, e1, e2):                                 # (B) for one choice of senders, times qb*Q
        f, h = val(i, j)
        F, H = val(i - 1, j + e1)[0], val(i + e2, j - 1)[1]
        lhs = f + h + g[sgn(i)] - g[sgn(j)]
        rhs = (T["eps"] if i < 0 <= j else 0) - (j * Q if i == 0 else 0)
        return qb * (lhs - rhs) - qa * (F + H)
    lo, tight, cnt = None, 0, 0
    J0 = -L - 2
    for i in range(-L - 4, R + 5):
        for e1, e2 in product((-1, 0, 1), repeat=2):
            for j in range(J0, R + 5):
                s = slack(i, j, e1, e2); cnt += 1
                need(s >= 0, "(B)", ti, i, j, e1, e2, s)
                lo = s if lo is None else min(lo, s); tight += s == 0
            v = [slack(i, J0 - m, e1, e2) for m in range(4)]
            d = v[1] - v[0]
            need(v[2] - v[1] == d and v[3] - v[2] == d, "linear", ti, i)
            need(d >= 0, "slope", ti, i, e1, e2, d)
    # direct brute force far down as a second look at the lower end
    for i in range(-L - 60, R + 60):
        for j in list(range(-400, R + 60)):
            f, h = val(i, j)
            if abs(i) > L + 4 and i < R + 4 and j % 7: continue
            s = min(slack(i, j, a, b) for a in (-1, 0, 1) for b in (-1, 0, 1))
            need(s >= 0, "(B) far", ti, i, j)
    B = max(max(c[2], c[3]) for c in T["cells"])
    S = max(max(c[4], c[5]) for c in T["cells"] if len(c) == 6)
    # M >= every occurring value for s >= 0
    tabs.append(dict(q=q, R=R, eps=Fr(T["eps"], Q), M0=Fr(B, Q), M1=Fr(S, Q)))
    print(f"table {ti}: q={q} R={R} classes*senders={cnt} min slack={lo} tight={tight} "
          f"eps={T['eps']/Q:.4f} M<={B/Q:.3f}+{S/Q:.4f}k")

# ---------- 2. growth certificates, section 3 ----------
MSG = "ab*"
def join(p, r):
    if p == "*": return r
    if r == "*" or p == r: return p
    return "*"
IDX = {("a","a"):0, ("b","b"):0, ("a","b"):1, ("b","a"):1, ("a","*"):2, ("b","*"):2,
       ("*","a"):3, ("*","b"):3, ("*","*"):4}
# Phi: component (m, r) = sum over r1, r2 with join = r
TERMS = []
for m, r in (("a","a"),("a","b"),("a","*"),("*","a"),("*","*")):
    TERMS.append([(IDX[join(m, r2), r1], IDX[join(m, r1), r2], {r1, r2} == {"a","b"})
                  for r1 in MSG for r2 in MSG if join(r1, r2) == r])
growth = []
for gi, C in enumerate(data["growth"]):
    z, w, den = Fr(C["z"]), Fr(C["w"]), C["den"]
    G = Fr(*C["G"])
    P = C["points"]; N = len(P); W = C["weights"]
    need(0 < z < 1 and G > 0, "z", gi)
    need(C["kind"] in "ud" and (w < 1) == (C["kind"] == "u") and w != 1 and w > 0, "w", gi)
    wu, wd = (w, Fr(1)) if C["kind"] == "u" else (Fr(1), w)
    need(all(len(p) == 5 and min(p) >= 0 for p in P), "points", gi)
    need(any(all(l <= G * Fr(x, den) for l, x in zip((wu, wd, 0, 1, 0), p)) for p in P), "leaf", gi)
    WD = 10**9
    zn, zd = z.numerator, z.denominator
    need(len(W) == N * (N + 1) // 2, "number of weights", gi)
    pos, smax = 0, 0
    # order of pairs is not in the text: accept (i<=j) in one of the two lexicographic orders
    orders = {"j<=i, i outer": [(i, j) for i in range(N) for j in range(i + 1)],
              "i<=j, i outer": [(i, j) for i in range(N) for j in range(i, N)]}
    def okpair(ij, lam):
        a, b = P[ij[0]], P[ij[1]]
        if any(l < 0 or not 0 <= k < N for k, l in lam): return False
        if sum(l for _, l in lam) > WD: return False
        for c in range(5):
            v = sum(a[x] * b[y] * (zn if cost else zd) for x, y, cost in TERMS[c])   # * den^2 * zd
            if v * WD > zd * den * sum(l * P[k][c] for k, l in lam): return False
        return True
    good = [nm for nm, o in orders.items() if all(okpair(ij, lam) for ij, lam in zip(o, W))]
    need(good, "(G) fails", gi)
    K = 2 * max(wu * Fr(p[0], den) + z * wd * Fr(p[1], den) + Fr(p[2], den) for p in P)
    growth.append(dict(z=z, w=w, kind=C["kind"], G=G, K=K))
    print(f"growth {gi}: {C['kind']} z={z} w={w} G={float(G):.6f} K={float(K):.4f} points={N} pairs={len(W)} order={good}")

# ---------- 3. cells, section 6 ----------
# rational intervals: (lo, hi) as integers over 2^PREC, outward rounded
PREC = 220; ONE = 1 << PREC
fl = lambda x: (x.numerator << PREC) // x.denominator
ce = lambda x: -((-x.numerator << PREC) // x.denominator)
def ln_iv(x):
    """enclosure of ln x for rational x > 0, as Fractions"""
    x = Fr(x); e = 0
    while x > Fr(4, 3): x /= 2; e += 1
    while x < Fr(2, 3): x *= 2; e -= 1
    def core(x):                                            # 2 atanh(t), |t| <= 1/3... with remainder
        t = (x - 1) / (x + 1); neg = t < 0; t = abs(t)
        tl, th = fl(t), ce(t); lo = hi = 0; pl, ph = tl, th; k = 1
        t2l, t2h = tl * tl >> PREC, -(-th * th >> PREC)
        while ph > 1 and k < 400:
            lo += pl // k; hi += -(-ph // k)
            pl = pl * t2l >> PREC; ph = -(-ph * t2h >> PREC); k += 2
        hi += 2 * ph + 2                                     # tail <= ph/(k(1-t^2)) <= 2 ph
        lo, hi = 2 * lo, 2 * hi
        return (-hi, -lo) if neg else (lo, hi)
    a = core(x); b = core(Fr(4, 3)); c = core(Fr(3, 2))      # ln 2 = ln 4/3 + ln 3/2
    l2 = (b[0] + c[0], b[1] + c[1])
    s = (a[0] + (e * l2[0] if e >= 0 else e * l2[1]), a[1] + (e * l2[1] if e >= 0 else e * l2[0]))
    return Fr(s[0], ONE), Fr(s[1], ONE)
def lin(*terms):
    lo = hi = Fr(0)
    for c, (a, b) in terms:
        lo += c * (a if c >= 0 else b); hi += c * (b if c >= 0 else a)
    return lo, hi
def exp_hi(x):
    """upper bound of e^x, rational x"""
    x = Fr(x); k = 0
    while abs(x) > Fr(1, 2): x /= 2; k += 1
    x = Fr(ce(x), ONE)
    s = t = Fr(1)
    for n in range(1, 40):
        t = t * x / n; s += t
    s += abs(t)
    s = Fr(ce(s), ONE)
    for _ in range(k): s = Fr(ce(s * s), ONE)
    return s
def e_iv(kap):                                              # e(kappa), enclosure
    p = kap / (1 - kap); a = 1 - kap
    return lin((kap, ln_iv(2)), (-a * p, ln_iv(p)), (-a * (1 - p), ln_iv(1 - p)))

cells = [dict(c, lo=Fr(c["from"]), hi=Fr(c["to"]), A=Fr(c["A"])) for c in data["cells"]]
for a, b in zip(cells, cells[1:]): need(a["hi"] == b["lo"], "gap between cells", a["hi"])
for c in cells: need(c["lo"] < c["hi"] and c["hi"] < Fr(1, 2) and 0 < c["A"] < 1, "cell", c)
need([[Fr(a), b] for a, b in data["lines"]] == [[Fr(15,4),130],[Fr(7,2),200],[Fr(13,4),520]], "lines differ from theorem")
print("cells", len(cells), "cover", cells[0]["lo"], "to", cells[-1]["hi"])
worst = Fr(0)
for C, c0 in ((Fr(15,4),130),(Fr(7,2),200),(Fr(13,4),520)):
    kmin = (c0 - 12) / (Fr(17,4) - C)
    klo, khi = (kmin - 5) / (Fr(17,4) * kmin + 12), 1 / C
    need(cells[0]["lo"] <= klo and cells[-1]["hi"] >= khi, "coverage", C)
    lw = Fr(0); used = 0
    for ci, c in enumerate(cells):
        a, b = max(c["lo"], klo), min(c["hi"], khi)
        if a >= b: continue
        used += 1
        T = tabs[c["table"]]; q, R, A = T["q"], T["R"], c["A"]
        nmin = (5 * C + c0) / (1 - C * a)                   # rational, smallest n
        Gam = (1 + q ** (R + 1)) ** 12
        tot = Fr(0)
        for which, kind in (("u", "u"), ("d", "d")):
            g = growth[c[which]]; need(g["kind"] == kind, "kind", ci)
            aa, zexp = (A, R + 4) if kind == "u" else (q * A, R + 5)
            rho = min(lin((kap, ln_iv(g["z"])), (aa, ln_iv(g["w"])), (Fr(1), e_iv(kap)), (Fr(-1), ln_iv(g["G"])))[0]
                      for kap in (a, b))
            need(rho * nmin >= 2, "rho n >= 2", C, ci, float(rho * nmin))
            pref = g["K"] / g["G"] / g["z"] ** zexp
            tot += (nmin + 1) * pref * exp_hi(-rho * nmin) * (1 if kind == "u" else 1 / A)
            c["rho_" + kind] = float(rho)
        M = T["M0"] + T["M1"] * (b * nmin + 5)
        val = 12288 * Gam * (12 + 2 * M / T["eps"]) * tot
        need(val < 1, "(E)", C, ci, float(val))
        lw = max(lw, val)
        if "-v" in sys.argv: print(f"  C={float(C)} cell {ci} [{float(a):.4f},{float(b):.4f}] n>={float(nmin):.1f} rho_u={c['rho_u']:.5f} rho_d={c['rho_d']:.5f} (E)={float(val):.4g}")
    print(f"line {C}k+{c0}: kmin={float(kmin):.2f} kappa in ({float(klo):.5f},{float(khi):.5f}) cells used={used} largest value of (E) = {float(lw):.6f}")
print("FAILURES:", fails)
sys.exit(fails > 0)
