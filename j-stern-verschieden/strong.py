"""Strong positivity: c_k = [z^k] Q(z) (1+2z)^((3k+3-n)/2) >= 0 for all k = 0..K (generalised binomials, exact fractions).
c_k is the w-coefficient of Q u^(5-n)/(1-z) under u^2 = 1+2z, z = w u^3 (Lagrange).  If all c_k >= 0, then
[z^k](1+2z)^a Q >= 0 for every (k,a) with n + 2a >= 3k + 3 (multiply by u^e, e >= 0, which has nonnegative coefficients)."""
from fractions import Fraction as Fr
def gbinom(al, i):
    r = Fr(1)
    for t in range(i): r = r * (al - t) / (t + 1)
    return r
def coeffs(Q, n, K):
    out = []
    for k in range(K + 1):
        al = Fr(3 * k + 3 - n, 2)
        out.append(sum(int(Q[k - i]) * gbinom(al, i) * 2 ** i for i in range(k + 1) if k - i < len(Q)))
    return out
def strong(Q, n, K=40):
    c = coeffs(Q, n, K)
    bad = [(k, float(v)) for k, v in enumerate(c) if v < 0]
    return bad
