"""Exact check of certificates.json (Python standard library only, no code shared with make_certificates.py).

Three parts, named as in BEWEIS.md:
  tables   inequality (B) for every class (i, j), including both infinite ends        exact integers
  growth   condition (G) of the counting lemma                                         exact integers
  cells    final inequality (E) for all k and n on or above the line                   logarithms with 60 digits, margin 1e-9
"""
import json
import os
import sys
from decimal import Decimal, getcontext
from fractions import Fraction

getcontext().prec = 60
HERE = os.path.dirname(os.path.abspath(__file__))
MARGIN = Decimal("1e-9")


def sign(a):
    return (a > 0) - (a < 0)


class Table:
    """f and h as functions on all of Z x Z. Rows i <= -L and i >= R are constant in i, columns j >= R constant in j,
    columns j <= -L are affine: value(-L - m) = base + m * slope."""

    def __init__(self, t):
        self.q, self.L, self.R, self.Q, self.eps = Fraction(t["q"]), t["L"], t["R"], t["Q"], t["eps"]
        self.g = dict(zip((-1, 0, 1), t["g"]))
        self.c = {(e[0], e[1]): (e[2:4], e[4:6] if len(e) > 4 else [0, 0]) for e in t["cells"]}
        for (i, j), (base, slope) in self.c.items():
            assert -self.L <= i <= self.R and -self.L <= j <= self.R and i != j and i * j <= 0
            assert min(base) >= 0 and min(slope) >= 0 and (j == -self.L or slope == [0, 0])
            # no T-flow from level k+R upwards, no S-flow from level k+R upwards
            assert i < self.R or base[0] == slope[0] == 0
            assert j < self.R or base[1] == slope[1] == 0
        self.top = Fraction(max(max(b) for b, _ in self.c.values()), self.Q)
        self.slope = Fraction(max(max(s) for _, s in self.c.values()), self.Q)

    def value(self, which, i, j):
        """(constant, coefficient of m) of f (which=0) or h (which=1) at column j - m, m >= 0; for j > -L only m = 0 is meant."""
        a, b = min(max(i, -self.L), self.R), min(max(j, -self.L), self.R)
        base, slope = self.c.get((a, b), ([0, 0], [0, 0]))
        if j > -self.L:
            return base[which], 0
        return base[which] + (-self.L - j) * slope[which], slope[which]

    def check(self):
        assert 0 < self.q < 1 and self.eps > 0 and self.g[-1] == 0
        num, den = self.q.numerator, self.q.denominator
        count = 0
        for i in range(-self.L - 2, self.R + 3):
            for j in range(-self.L - 2, self.R + 3):
                # j = -L-2 stands for all columns -L-2-m (m >= 0): then all sources lie in the affine part
                tail = j == -self.L - 2
                f, h = self.value(0, i, j), self.value(1, i, j)
                rhs = (-j if i == 0 else 0) * self.Q + (self.eps if i < 0 <= j else 0)
                left = [f[0] + h[0] + self.g[sign(i)] - self.g[sign(j)] - rhs,
                        f[1] + h[1] - (self.Q if i == 0 else 0)]
                for d in (-1, 0, 1):
                    F = self.value(0, i - 1, j + d)
                    for e in (-1, 0, 1):
                        H = self.value(1, i + e, j - 1)
                        assert den * left[0] >= num * (F[0] + H[0]), (i, j, d, e)
                        if tail:
                            assert den * left[1] >= num * (F[1] + H[1]), (i, j, d, e)
                        count += 1
        return count


def join(p, q):
    """Message of a vertex whose two other neighbours send p and q ('' is the message *)."""
    return p or q if not (p and q) or p == q else ""


STATES = [("a", "a"), ("a", "b"), ("a", ""), ("", "a"), ("", "")]       # (incoming, outgoing) up to swapping the colours


def index(m, r):
    if m == "b" or (m == "" and r == "b"):
        m, r = [{"a": "b", "b": "a", "": ""}[x] for x in (m, r)]
    return STATES.index((m, r))


def recursion():
    """For each state the list (extra change, state of child 1, state of child 2)."""
    out = []
    for m, r in STATES:
        rows = []
        for r1 in ("a", "b", ""):
            for r2 in ("a", "b", ""):
                if join(r1, r2) == r:
                    rows.append((int({r1, r2} == {"a", "b"}), index(join(m, r2), r1), index(join(m, r1), r2)))
        out.append(rows)
    return out


REC = recursion()


def check_growth(c):
    """leaf <= G p_1 and comb(p_i, p_j) <= sum of weights * p with weights summing to at most 1."""
    z, w, G = Fraction(c["z"]), Fraction(c["w"]), Fraction(*c["G"])
    P, den, W = c["points"], c["den"], 10 ** 9
    assert 0 < z < 1 and (0 < w < 1 if c["kind"] == "u" else w > 1) and G > 0
    assert all(len(p) == 5 and min(p) >= 0 for p in P)
    wu, wd = (w, 1) if c["kind"] == "u" else (1, w)
    leaf = [wu, wd, 0, 1, 0]
    assert any(all(leaf[s] * den <= G * p[s] for s in range(5)) for p in P)
    it = iter(c["weights"])
    zn, zd = z.numerator, z.denominator
    for i in range(len(P)):
        for j in range(i, len(P)):
            lam = next(it)
            assert all(x >= 0 for _, x in lam) and sum(x for _, x in lam) <= W
            for x, y in {(i, j), (j, i)}:
                for s in range(5):
                    left = sum((zn if ch else zd) * P[x][s1] * P[y][s2] for ch, s1, s2 in REC[s])
                    assert left * W <= sum(l * P[a][s] for a, l in lam) * den * zd, (i, j, s)
    assert next(it, None) is None
    # root leaf coloured a: outgoing message a (status u), b (one change, status d), * (status z); twice for the other colour
    const = 2 * max(wu * p[0] + z * wd * p[1] + p[2] for p in P) / den
    return z, w, G, const


def dec(x):
    x = Fraction(x)
    return Decimal(x.numerator) / Decimal(x.denominator)


def entropy(kappa):
    """kappa ln 2 + (1-kappa) H(kappa/(1-kappa))"""
    a, b = dec(kappa), dec(1 - kappa)
    c = dec(1 - 2 * kappa)
    return a * Decimal(2).ln() + b * b.ln() - a * a.ln() - c * c.ln()


def check_cells(data, tables, growth, slope, offset):
    # known: n >= (17k+48)/4. Open part of the claim: slope*k + offset <= n < (17k+48)/4, so k > kmin
    kmin = (Fraction(offset) - 12) / (Fraction(17, 4) - slope)
    # v = k-5, kappa = v/n. The lower end of kappa on the open part:
    # n < 17k/4+12 gives kappa > (k-5)/(17k/4+12), which grows with k
    low = (kmin - 5) / (Fraction(17, 4) * kmin + 12)
    cells = data["cells"]
    assert Fraction(cells[0]["from"]) <= low
    assert all(a["to"] == b["from"] for a, b in zip(cells, cells[1:]))
    assert Fraction(cells[-1]["to"]) >= 1 / slope       # kappa < k/n <= 1/slope
    worst = None
    for c in cells:
        lo, hi = Fraction(c["from"]), min(Fraction(c["to"]), 1 / slope)
        if lo >= hi:
            continue
        T, A = tables[c["table"]], Fraction(c["A"])
        assert 0 < A < 1 and hi < Fraction(1, 3) and kmin > 40
        # n >= slope*(kappa n + 5) + offset
        nmin = max((5 * slope + offset) / (1 - slope * lo), slope * kmin + offset)
        n = dec(nmin)
        X, rho = Decimal(0), []
        for kind, thr, levels, factor in (("u", A, T.R + 4, Fraction(1)), ("d", T.q * A, T.R + 5, 1 / A)):
            assert data["growth"][c[kind]]["kind"] == kind
            z, w, G, const = growth[c[kind]]
            r = min(dec(k) * dec(z).ln() + dec(thr) * dec(w).ln() + entropy(k) - dec(G).ln() for k in (lo, hi)) - MARGIN
            rho.append(r)
            X += dec(factor * const / G / z ** levels) * (-r * n).exp()
        # (E): (n+1) * 12288 * Gamma * (12 + 2M/eps) * X < 1 with M = top + slope*(kappa n + 5)
        gamma = (1 + T.q ** (T.R + 1)) ** 12
        M = T.top + T.slope * (hi * nmin + 5)
        value = (n + 1) * 12288 * dec(gamma * (12 + 2 * M * T.Q / T.eps)) * X
        assert min(rho) > 0 and n * min(rho) >= 2       # then the left side of (E) falls in n
        assert value < 1 - MARGIN
        worst = max(worst or 0, value)
        print("  kappa %.4f to %.4f: n >= %5.0f, rates %.5f %.5f, left side of (E) %.2e" % (lo, hi, nmin, *rho, value))
    return kmin, worst


def main():
    with open(sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "certificates.json")) as f:
        data = json.load(f)
    tables = [Table(t) for t in data["tables"]]
    for t in tables:
        print("table q=%s L=%d R=%d eps=%.4f top=%.2f slope=%.2f: %d inequalities" % (
            t.q, t.L, t.R, t.eps / t.Q, t.top, t.slope, t.check()))
    growth = [check_growth(c) for c in data["growth"]]
    for c, (z, w, G, const) in zip(data["growth"], growth):
        print("growth %s z=%s w=%s G=%.6f: %d points" % (c["kind"], z, w, G, len(c["points"])))
    for slope, offset in data["lines"]:
        print("line n >= %s k + %d" % (slope, offset))
        kmin, worst = check_cells(data, tables, growth, Fraction(slope), offset)
        print("OK: n >= %s k + %d for every k > %.2f; for smaller k the known bound (17k+48)/4 is at least as good" % (slope, offset, kmin))


if __name__ == "__main__":
    main()
