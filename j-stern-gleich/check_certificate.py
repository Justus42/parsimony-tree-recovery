"""Exact check (Fractions only, standard library only) of the certificate for J* in the case S° = T°.

Notation as in BERICHT.md.  R = T° = S°, N = n-2 leaves, three arms of hanging blocks.  h = 1/2 Sum_E z^{t°}.
Substitution: u^2 = 1+2z, z = w u^3.  Claim: F = h * u^(6-N) / z has only positive coefficients as a power series in w.

"f is nonnegative at level p" means: u^(p-A) f(D) has nonnegative w-coefficients for every arm D, A = total size of D.
A functional is a dict {basis name: polynomial in z}; polynomials are lists of coefficients.

Checked here:  1 multipliers   2 automaton -> linear forms   3 tensor of h   4 merging of arms
               5 levels of the functionals for all arms (1)^a (2)^b   6 decomposition of h   7 strictness
"""
import json, os, sys, time
from fractions import Fraction as Fr
from itertools import product
from math import lcm

# ---------------------------------------------------------------- polynomials
def trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p

def padd(a, b, c=1):
    r = [Fr(0)] * max(len(a), len(b))
    for i, x in enumerate(a):
        r[i] += x
    for i, x in enumerate(b):
        r[i] += c * x
    return trim(r)

def pmul(a, b):
    r = [Fr(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    r[i + j] += x * y
    return trim(r)

def clean(f):
    return {k: trim(p) for k, p in f.items() if any(p)}

def lin(*terms):
    """sum of poly * functional"""
    r = {}
    for q, f in terms:
        for k, p in f.items():
            r[k] = padd(r.get(k, [Fr(0)]), pmul(q, p))
    return clean(r)

ONE, Z = [Fr(1)], [Fr(0), Fr(1)]

# ---------------------------------------------------------------- blocks and the substitution
def block(d):
    """X_d, Y_d: number of colourings of a block by length, for a fixed forced sign / for an undecided root"""
    X = [[Fr(0)], ONE]
    while len(X) <= d:
        X.append(padd(X[-1], pmul([0, 2], X[-2])))
    return X[d], pmul([0, 2], X[d - 1])

def ucoef(r, m):
    """[w^m] u^r = r/m! * prod_{i=1}^{m-1} (3m+r-2i)"""
    if m == 0:
        return Fr(1)
    v = Fr(r)
    for i in range(1, m):
        v *= 3 * m + r - 2 * i
    for i in range(1, m + 1):
        v /= i
    return v

def series(q, E, K):
    """w-coefficients 0..K of q(z) u^E, since z^i u^E = w^i u^(E+3i)"""
    return [sum((c * ucoef(E + 3 * i, k - i) for i, c in enumerate(q[:k + 1]) if c), Fr(0)) for k in range(K + 1)]

def tail_poly(q, E):
    """R (integer coefficients, up to a positive factor) with [w^k] q(z)u^E = P_k R(k) for all k > g = deg q,
    where P_k = prod_{l=1}^{k-1-g}(3k+E-2l) / k!"""
    g = len(q) - 1
    den = lcm(*[Fr(c).denominator for c in q])
    e = Fr(E).denominator                            # E = E0/e; multiply every factor containing E by e
    E0 = Fr(E).numerator
    R = [0] * (g + 1)
    for i, c in enumerate(q):
        if c:
            t = [int(c * den) * (E0 + 3 * i * e)]
            fac = [(-j, 1) for j in range(i)]        # k!/(k-i)!
            fac += [(E0 + (2 * g - 2 * j) * e, e) for j in range(g - i)]     # l = k-g+j, factor 3k+E-2l = k+E+2g-2j
            for u, v in fac:
                t = [u * x + v * y for x, y in zip(t + [0], [0] + t)]
            m = e ** i                               # so that every i carries the same power of e
            for j, x in enumerate(t):
                R[j] += m * x
    return R

def shift(R, s):
    """coefficients of R(s+t) in t"""
    out = list(R)
    for i in range(len(out)):
        for j in range(len(out) - 2, i - 1, -1):
            out[j] += s * out[j + 1]
    return out

def all_coefficients(q, E, strict=False):
    """True iff every w-coefficient of q(z)u^E is >= 0 (> 0 if strict).  Exact, for all orders k."""
    q = trim(q)
    if not any(q):
        return not strict
    g, E = len(q) - 1, Fr(E)
    ok = (lambda x: x > 0) if strict else (lambda x: x >= 0)
    k1 = max(g + 1, int(-E) - 1 - 2 * g)             # P_k > 0 for k >= k1, since its smallest factor is k+E+2+2g > 0
    while k1 + E + 2 + 2 * g <= 0:
        k1 += 1
    if not all(ok(x) for x in series(q, E, k1 - 1)):
        return False
    R = tail_poly(q, E)
    val = lambda k: sum(c * k ** i for i, c in enumerate(R))
    k0 = k1
    while True:                                      # k0 is good if R(k0+t) has only nonnegative coefficients in t
        S = shift(R, k0)
        if all(c >= 0 for c in S) and ok(S[0]):
            return True
        step = max(1, k0 // 4)
        if not all(ok(val(k)) for k in range(k0, k0 + step)):
            return False
        k0 += step
        if k0 > 10 ** 5:                             # undecided: treat as a failure
            return False

def multiplier(m):
    """returns (polynomial, cost).  u^(-cost) * polynomial has nonnegative w-coefficients (section 1)."""
    if isinstance(m, int):
        p = [Fr(1), Fr(1)] if m % 2 else ONE
        for _ in range(m // 2):
            p = pmul(p, [Fr(1), Fr(2)])
        return p, Fr(m)
    if isinstance(m, list):                          # product of a factor 1-cz and a factor of the first kind
        (p, x), (q, y) = multiplier(m[0]), multiplier(m[1])
        return pmul(p, q), x + y
    c = Fr(m)
    assert 0 < c < 1
    return [Fr(1), -c], -3 * c / (1 - c)

def check_multipliers():
    # Written proofs are in BERICHT.md; here only a sanity check of the first 60 coefficients.
    assert min(series([Fr(1), Fr(1)], -1, 60)) >= 0
    assert series([Fr(1), Fr(2)], -2, 60) == [1] + [0] * 60
    for c in ('1/2', '3/5', '7/10'):
        p, cost = multiplier(c)
        assert min(series(p, -cost, 60)) >= 0
    # the general test must agree with plain series on examples, including negative ones
    for q, E in (([1], -1), ([1, 1], -1), ([1, 3], -2), ([1, 1], -3), ([0, 1], -4), ([2, -1], 6), ([3, -2], 6), ([3, -4], 5)):
        q = [Fr(x) for x in q]
        assert all_coefficients(q, E) == (min(series(q, E, 80)) >= 0), (q, E)

# ---------------------------------------------------------------- arms as automata
def join(a, b):
    """Fitch step for messages -1, 0 (undecided), 1: new message and cost"""
    return (0, 1) if a and a == -b else (a or b, 0)

def cost3(*l):
    return min(l.count(1), l.count(-1))

def q_step(k, b):
    m, q, e = k                                      # message; message with an extra '+' leaf at the end; extra cost
    (m2, c), (q2, c2) = join(m, b), join(q, b)
    return (m2, q2, e + c2 - c), c

def p_step(k, b):
    m, f = k                                         # message; root state at p as a function of the message from the centre
    m2, c = join(m, b)
    return (m2, tuple(f[join(g, b)[0] + 1] for g in (-1, 0, 1))), c

Q0, P0 = (0, 1, 0), (0, (-1, 0, 1))
one = lambda **k: {n: [Fr(x) for x in p] for n, p in k.items()}
QFORM = {(-1, -1, 0): one(d=[1], k=[1]), (-1, -1, 1): one(b=[1]), (-1, 0, 1): one(g=[1]), (0, 0, 0): one(b=[0, 1], k=[0, 1]),
         (0, 0, 1): one(d=[1]), (0, 1, 0): one(o=[1], m=[1]), (1, 1, 0): one(b=[1], d=[1], g=[1]), (1, 1, 1): one(k=[1])}
PFORM = {(-1, (-1, -1, -1)): one(b=[1]), (-1, (-1, -1, 0)): one(g=[1]), (-1, (0, 0, 0)): one(d=[1]), (-1, (1, 1, 1)): one(k=[1]),
         (0, (-1, -1, -1)): one(d=[1]), (0, (-1, 0, 0)): one(m=[1]), (0, (-1, 0, 1)): one(o=[1]),
         (0, (0, 0, 0)): one(b=[0, 1], k=[0, 1], d=[-1], m=[-1])}
flip = lambda s: (-s[0], tuple(-x for x in s[1][::-1]))
PFORM.update({flip(s): f for s, f in list(PFORM.items())})
SIX = 'omgbdk'
SIXSTATE = {'g': ((-1, 0, 1), Q0, q_step, QFORM), 'b': ((-1, -1, 1), Q0, q_step, QFORM), 'd': ((0, 0, 1), Q0, q_step, QFORM),
            'k': ((1, 1, 1), Q0, q_step, QFORM), 'o': (P0, P0, p_step, PFORM), 'm': ((0, (-1, 0, 0)), P0, p_step, PFORM)}
EMPTY6 = {'o': ONE}

def pushed(form, step, d):
    """state -> polynomial of the longer arm, as a linear form in the six basis polynomials of the shorter arm"""
    X, Y = block(d)
    new = {}
    for s, f in form.items():
        for b, wgt in ((1, X), (-1, X), (0, Y)):
            t, c = step(s, b)
            assert t in form, 'state set not closed'
            new[t] = lin((ONE, new.get(t, {})), (pmul([0] * c + [1], wgt), f))
    return new

def compose(f, A):
    return lin(*[(p, A[k]) for k, p in f.items()])

def check_automaton():
    """The table of linear forms is right for every arm: true for the empty arm and preserved by blocks of size 1, 2."""
    ops = {}
    for d in (1, 2):
        pq, pp = pushed(QFORM, q_step, d), pushed(PFORM, p_step, d)
        A = {n: (pq if st[3] is QFORM else pp)[st[0]] for n, st in SIXSTATE.items()}
        for new, form in ((pq, QFORM), (pp, PFORM)):
            for s, f in form.items():
                assert new.get(s, {}) == compose(f, A), (d, s)
        ops[d] = A
    for form, init in ((QFORM, Q0), (PFORM, P0)):
        for s, f in form.items():
            v = [Fr(0)]
            for n, p in f.items():
                v = padd(v, pmul(p, EMPTY6.get(n, [Fr(0)])))
            assert v == ([1] if s == init else [0]), s
    return ops

FIVE = 'Dgbdk'

def tensor():
    """h as a trilinear form: h = sum T[x,y,w] x(arm q1) y(arm q2) w(arm p), basis D=o+m, g, b, d, k"""
    T = {}
    for (s1, f1), (s2, f2), (s3, f3) in product(QFORM.items(), QFORM.items(), PFORM.items()):
        (m1, q1, e1), (m2, q2, e2), (m3, f) = s1, s2, s3
        ts = []
        t = cost3(m1, m2, m3)                        # i and j both '+'
        beta = cost3(q1, q2, m3) + e1 + e2 - t
        alpha0 = f[join(m1, m2)[0] + 1] != -1        # cherry (+,+) at p costs nothing
        if (beta == 2 and alpha0) or (beta == 0 and not alpha0):
            ts.append(t)
        t = cost3(m1, -m2, m3)                       # i '+', j '-': the cherry always costs 1
        if cost3(q1, -q2, m3) + e1 + e2 - t == 0:
            ts.append(t)
        for t in ts:
            for (x, p), (y, q), (v, r) in product(f1.items(), f2.items(), f3.items()):
                T[x, y, v] = padd(T.get((x, y, v), [Fr(0)]), [Fr(0)] * t + pmul(pmul(p, q), r))
    T = clean(T)
    out = {}
    for x, y, v in product(FIVE, repeat=3):          # o and m only occur through D = o+m
        ex = [('om' if c == 'D' else c) for c in (x, y, v)]
        vals = [T.get(key, [Fr(0)]) for key in product(*ex)]
        assert all(p == vals[0] for p in vals)
        if any(vals[0]):
            out[x, y, v] = vals[0]
    return out

def five_ops(ops6):
    ops = {}
    for d, A in ops6.items():
        B = {}
        for n in FIVE:
            f = lin((ONE, A['o']), (ONE, A['m'])) if n == 'D' else A[n]
            assert f.get('o', [0]) == f.get('m', [0])
            B[n] = clean({('D' if k == 'o' else k): p for k, p in f.items() if k != 'm'})
        ops[d] = B
    for n in FIVE:
        assert compose(ops[1][n], ops[2]) == compose(ops[2][n], ops[1])
    return ops

# basis used for the levels: b = (V+W)/2, k = (V-W)/2, d = z e
H = Fr(1, 2)
TOLEV = {'D': one(D=[1]), 'g': one(g=[1]), 'b': {'V': [H], 'W': [H]}, 'k': {'V': [H], 'W': [-H]}, 'd': one(e=[0, 1])}
A1 = {'D': one(g=[0, 1]), 'g': one(D=[1]), 'W': one(W=[1], g=[1]), 'V': one(V=[1], e=[0, 2], g=[1]), 'e': one(V=[1])}
A2 = {'D': one(D=[0, 2], g=[0, 1]), 'g': one(D=[1], g=[0, 2]), 'W': one(W=[1, 2], g=[1]), 'V': one(V=[1, 2], e=[0, 2], g=[1]),
      'e': one(V=[1], e=[0, 2])}
A11 = {n: compose(f, A1) for n, f in A1.items()}

def check_level_basis(ops):
    for d, A in ((1, A1), (2, A2)):
        for n in FIVE:
            assert compose(TOLEV[n], A) == compose(ops[d][n], TOLEV), (d, n)

def arm_vectors(amax, bmax):
    vec = {}
    for a in range(amax + 1):
        for b in range(bmax + 1):
            if a == b == 0:
                vec[0, 0] = {'D': ONE}
                continue
            prev, A = (vec[a, b - 1], A2) if b else (vec[a - 1, 0], A1)
            vec[a, b] = {n: value(f, prev) for n, f in A.items()}
    return vec

def value(f, vec):
    v = [Fr(0)]
    for n, p in f.items():
        if n in vec:
            v = padd(v, pmul(p, vec[n]))
    return v

# ---------------------------------------------------------------- cone certificates
def check_cone(target, budget, terms, gens):
    """target = sum c * z^j * mult * gen, every term nonnegative at level `budget`: p(gen) <= budget + 3j + cost(mult)"""
    lo = min([0] + [t[1] for t in terms])
    tot = {}
    for c, j, m, i in terms:
        c = Fr(c)
        q, cost = multiplier(m)
        f, p = gens[i]
        assert c > 0 and p <= budget + 3 * j + cost, 'level exceeded'
        tot = lin((ONE, tot), ([Fr(0)] * (j - lo) + [c * x for x in q], f))
    assert tot == lin(([Fr(0)] * (-lo) + ONE, target)), 'identity fails'

def rd(f):
    return clean({k: [Fr(x) for x in p] for k, p in f.items()})

def check_levels(cert, log):
    """Section 4 of BERICHT.md.  Returns {name: (functional, level)} valid for all arms (1)^a(2)^b."""
    S = [(rd(x['f']), Fr(x['p'])) for x in cert['closed']]
    b0 = cert['b0']
    amax = len(b0) - 1
    astar = cert['astar']
    assert amax == astar + 1
    vec = arm_vectors(amax, max(b0))
    nbase = 0
    def base(f, p, arms):
        nonlocal nbase
        for a, b in arms:
            assert all_coefficients(value(f, vec[a, b]), p - a - 2 * b), ('base', a, b)
            nbase += 1
    # (i) the family S is closed under a further block of size 2, and holds at b = b0[a]
    for x, (f, p) in zip(cert['closed'], S):
        check_cone(compose(f, A2), p - 2, x['step2'], S)
        base(f, p, [(a, b0[a]) for a in range(amax + 1)])
    log(f'family of {len(S)} functionals closed under blocks of size 2; bases b0 = {b0}')
    # (ii) further functionals for fixed a and all b: small b directly, large b by induction together with S
    def for_fixed_a(x, alist):
        f, p = rd(x['f']), Fr(x['p'])
        base(f, p, [(a, b) for a in alist for b in range(b0[a])])
        if 'direct' in x:
            check_cone(f, p, x['direct'], S)
        else:
            orb = [(f, p)]
            while len(orb) < len(x['orbit']):
                orb.append((compose(orb[-1][0], A2), orb[-1][1] - 2))
            for (g, q), terms in zip(orb, x['orbit']):
                check_cone(compose(g, A2), q - 2, terms, S + orb)
                base(g, q, [(a, b0[a]) for a in alist])
        return f, p
    chain = [for_fixed_a(x, (astar, astar + 1)) for x in cert['chain']]
    log(f'{len(chain)} chain functionals hold for a = {astar}, {astar + 1} and all b')
    # (iii) the chain is closed under two blocks of size 1: it holds for all a >= astar and all b
    for x, (f, p) in zip(cert['chain'], chain):
        check_cone(compose(f, A11), p - 2, x['step11'], chain)
    out = {}
    for x in cert['targets']:
        f, p = for_fixed_a(x, range(astar))
        check_cone(f, p, x['large_a'], chain)
        out[x['name']] = (parse(x['name']), p)
        assert compose(out[x['name']][0], TOLEV) == f
    log(f'{len(out)} target functionals hold for all a, b; {nbase} exact base checks (each for all orders k)')
    return out

def parse(name):
    """'2d+zb' -> functional in the basis D,g,b,d,k"""
    terms = []
    for t in name.split('+'):
        c = t.rstrip('Dgbdk').rstrip('z')
        terms.append(([Fr(0)] * t.count('z') + [Fr(c or 1)], {t[-1]: ONE}))
    return lin(*terms)

# ---------------------------------------------------------------- several arms
def tens(f, g):
    r = {}
    for a, p in f.items():
        for b, q in g.items():
            key = (a if isinstance(a, tuple) else (a,)) + (b if isinstance(b, tuple) else (b,))
            r[key] = padd(r.get(key, [Fr(0)]), pmul(p, q))
    return clean(r)

def merging(cop):
    """cop[n]: value of n on the union of two arms as a bilinear form.  Checked: union with the empty arm, and adding a block."""
    cop = {n: clean({tuple(k): [Fr(x) for x in p] for k, p in f.items()}) for n, f in cop.items()}
    def check(ops):
        for n in FIVE:
            assert clean({k[1]: p for k, p in cop[n].items() if k[0] == 'D'}) == {n: ONE}
            for d in (1, 2):
                left = lin(*[(p, tens(ops[d][k[0]], {k[1]: ONE})) for k, p in cop[n].items()])
                assert left == lin(*[(p, cop[m]) for m, p in ops[d][n].items()]), (n, d)
    return cop, check

def perm(f, o):
    return {tuple(k[i] for i in o): p for k, p in f.items()}

def check_decomposition(cert, T, cop, fun):
    """h - (1/4) z (XXX + DXX + XDX + XXD) = sum of terms c z^(j+1) mult * (functionals), each nonnegative at level 6 after division by z"""
    X = one(b=[1], d=[1], g=[1], k=[1])
    D = one(D=[1])
    eps = Fr(cert['eps'])
    un = lambda f: lin(*[(p, cop[n]) for n, p in f.items()])
    un3 = lambda f: lin(*[(p, tens(cop[k[0]], {k[1]: ONE})) for k, p in un(f).items()])
    main = lin(*[([Fr(0), eps], tens(tens(a, b), c)) for a, b, c in ((X, X, X), (D, X, X), (X, D, X), (X, X, D))])
    tot = main
    for c, j, m, kind, names in cert['main']:
        q, cost = multiplier(m)
        fs = [fun[n] for n in names]
        assert Fr(c) > 0 and j >= -1 and sum(p for _, p in fs) <= 6 + 3 * j + cost, 'level exceeded'
        if kind == '123':
            f = un3(fs[0][0])
        elif kind == '12|3':
            f = tens(un(fs[0][0]), fs[1][0])
        elif kind == '13|2':
            f = perm(tens(un(fs[0][0]), fs[1][0]), (0, 2, 1))
        else:
            f = tens(tens(fs[0][0], fs[1][0]), fs[2][0])
        f = lin((ONE, f), (ONE, perm(f, (1, 0, 2))))
        tot = lin((ONE, tot), ([Fr(0)] * (j + 1) + [Fr(c) * x for x in q], f))
    assert tot == T, 'decomposition of h fails'
    # X on an arm of total size A is X_A (so it only depends on A), and D is 1 on the empty arm
    return main

def check_X(ops):
    X = one(b=[1], d=[1], g=[1], k=[1])
    Y = one(D=[1], d=[1], b=[0, 1], k=[0, 1])
    assert compose(X, ops[1]) == lin((ONE, X), (ONE, Y)) and compose(Y, ops[1]) == lin(([Fr(0), Fr(2)], X))
    assert compose(X, ops[2]) == compose(compose(X, ops[1]), ops[1]) and compose(Y, ops[2]) == compose(compose(Y, ops[1]), ops[1])
    for A in range(1, 5):                            # u^(2-A) X_A: all coefficients positive except for A = 2, where it is 1
        assert all_coefficients(block(A)[0], 2 - A, strict=A != 2)

def check_size_two(T, ops):
    """strictness when all three arms have total size 2 (the only case not covered by the main term)"""
    vals = []
    for blocks in ((2,), (1, 1)):
        v = {'D': ONE}
        for d in blocks:
            v = {n: value(f, v) for n, f in ops[d].items()}
        vals.append(v)
    for v1, v2, v3 in product(vals, repeat=3):
        h = [Fr(0)]
        for (x, y, w), p in T.items():
            h = padd(h, pmul(pmul(p, v1[x]), pmul(v2[y], v3[w])))
        assert h[0] == 0 and all_coefficients(h[1:], 0, strict=True)

def main():
    t0 = time.time()
    log = lambda s: print(f'[{time.time() - t0:5.1f}s] {s}', flush=True)
    path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), 'certificate.json')
    cert = json.load(open(path))
    check_multipliers()
    log('multipliers ok')
    ops = five_ops(check_automaton())
    check_level_basis(ops)
    T = tensor()
    log(f'arm automaton reduced to 5 functionals; h is trilinear with {len(T)} coefficient polynomials')
    cop, chk = merging({n: {tuple(k.split(',')): p for k, p in f.items()} for n, f in cert['merge'].items()})
    chk(ops)
    log('formulas for merged arms ok')
    fun = check_levels(cert, log)
    check_decomposition(cert, T, cop, fun)
    log(f"h = (1/4) z (main term) + {len(cert['main'])} nonnegative terms, exact identity")
    check_X(ops)
    check_size_two(T, ops)
    log('strictness ok')
    print('ALL CHECKS PASSED')

if __name__ == '__main__':
    main()
