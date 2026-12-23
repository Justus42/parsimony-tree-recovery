"""Exact proof that a Laurent polynomial in u has only non-negative coefficients as a power series in w.

Here u = 1 + w + ... is the power series with u^2 = 1 + 2 w u^3.  Lagrange inversion gives, for every integer e,
    [w^0] u^e = 1,   [w^k] u^e = U(e,k) / k!,   U(e,k) = e * prod_{i=1}^{k-1} (3k + e - 2i)   (k >= 1).

A Laurent polynomial F is a dict {exponent: integer}.  prove(F) checks k < k0 directly and k >= k0 by
polynomial inequalities in k:

  even exponents:  U(e+2,k)/U(e,k) = (e+2)/e * (3k+e)/(k+e+2), so the even part is a positive factor g times
  E(k)/D_E(k) with polynomials E, D_E; likewise the odd part with O(k)/D_O(k) and a second factor rho * g, where
      rho = h(x)/h(y),  h(s) = Gamma(s+1/2)/Gamma(s),  x = (3k+e0)/2,  y = (k+e0)/2 + 1,
      s - 1/4 < h(s)^2 < s^2/(s + 1/4)      for s > 1/4.
  Thus rho^2 lies strictly between (4x-1)(4y+1)/(4y)^2 and (4x)^2/((4x+1)(4y-1)).

A polynomial is shown to be >= 0 for all k >= k0 by expanding it in k - k0: all coefficients must be >= 0.
"""

_U = {}


def U(e, k):
    key = (e, k)
    if key not in _U:
        if k == 0:
            r = 1
        else:
            r = e
            for i in range(1, k):
                r *= 3 * k + e - 2 * i
                if r == 0:
                    break
        _U[key] = r
    return _U[key]


def _mul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, v in enumerate(p):
        if v:
            for j, w in enumerate(q):
                r[i + j] += v * w
    return r


def _part(F, e0, count, k0):
    """sum_m F[e0+2m] * U(e0+2m,k) = g(e0,k) * E/D; returns E, D as polynomials in t = k - k0.

    g(e,k) = prod_{i=1}^{k-1}(3k+e-2i) = 2^(k-1) Gamma((3k+e)/2)/Gamma((k+e)/2+1) > 0 for k > -e.
    """
    num, den, E = [1], [1], [F.get(e0, 0) * e0]
    for m in range(1, count):
        e = e0 + 2 * (m - 1)
        num = _mul(num, [3 * k0 + e, 3])
        d = [k0 + e + 2, 1]
        E = _mul(E, d)
        den = _mul(den, d)
        c = F.get(e0 + 2 * m, 0) * (e0 + 2 * m)
        if c:
            for i, v in enumerate(num):
                E[i] += c * v
    return E, den


def _ge0(p):
    return all(c >= 0 for c in p)


def _tail(F, k0, strict):
    lo, hi = min(F), max(F)
    e0 = lo - lo % 2
    if k0 + e0 <= 2:
        return False
    count = (hi - e0) // 2 + 1
    E, DE = _part(F, e0, count, k0)
    O, DO = _part(F, e0 + 1, count, k0)
    if not any(O):
        return _ge0(E) and E[0] >= strict
    A, B = _mul(E, DO), _mul(O, DE)
    if _ge0(A) and _ge0(B):
        return A[0] + B[0] >= strict
    x4 = [2 * (3 * k0 + e0), 6]
    y4 = [2 * (k0 + e0) + 4, 2]
    plus = lambda p, c: [p[0] + c, p[1]]
    if _ge0(A) and _ge0([-c for c in B]):
        left = _mul(_mul(A, A), _mul(plus(x4, 1), plus(y4, -1)))
        right = _mul(_mul(B, B), _mul(x4, x4))
    elif _ge0([-c for c in A]) and _ge0(B):
        left = _mul(_mul(B, B), _mul(plus(x4, -1), plus(y4, 1)))
        right = _mul(_mul(A, A), _mul(y4, y4))
    else:
        return False
    n = max(len(left), len(right))
    left += [0] * (n - len(left))
    right += [0] * (n - len(right))
    diff = [a - b for a, b in zip(left, right)]
    return _ge0(diff)        # the bounds for rho are strict, and A or B is non-zero at t = 0


def prove(F, kmax=400, strict=False):
    """Returns k0 if F is proved non-negative, else None (a negative coefficient or no proof up to kmax).
    With strict=True: all coefficients are proved to be > 0."""
    F = {e: c for e, c in F.items() if c}
    if not F:
        return None if strict else 0
    checked, k0 = 0, max(16, 6 - min(F))
    while True:
        for k in range(checked, k0):
            if sum(c * U(e, k) for e, c in F.items()) < strict:
                return None
        checked = k0
        if _tail(F, k0, strict):
            return k0
        if k0 >= kmax:
            return None
        k0 = min(kmax, 2 * k0)
