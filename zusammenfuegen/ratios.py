"""Numbers for section 6 (floating point where marked): how much of the two single excesses survives in the joint one?

ratio = F(U o V) / (F(U o block) + F(block o V)), for the coefficients of F in w and for F0 at u = sqrt 3.
Usage: python3 ratios.py all MAX_HALF     every pair of halves with 3..MAX_HALF leaves (floating point)
       python3 ratios.py reversed MAX     reversed caterpillars, exact
"""
import sys
from fractions import Fraction as Fr
import numpy as np
from model import (TABLE, block, colourings, combine, evaluate, F_coefficient, F_functional, at_sqrt3, shape, state,
                   state_from, trees)

ORDERS = (0, 1, 2, 3, 4, 5, 6, 8, 10, 15, 20, 30, 40)


def forms(n, m):
    """Matrices of F0 and of the coefficients of F, scaled."""
    K1, K2 = n // 2 + 1, m // 2 + 1
    N = n + m
    top = K1 + K2
    k = np.arange(top + 1)
    funcs = [(k * (k - 1) * -.5 + (N - 5) / 3 * k) / 2.0 ** N]          # F0 as a functional of Delta
    for o in ORDERS:
        funcs.append(np.array([float(Fr(x) / 27 ** (o // 2)) for x in F_functional(N, o, top)]))
    out = []
    for f in funcs:
        G = np.zeros((7 * K1, 7 * K2))
        for i in range(K1):
            for j in range(K2):
                for e in (0, 1):
                    G[i::K1, j::K2] += TABLE["D"][e] * f[i + j + e]
        out.append(G)
    return out


def run_all(top):
    S = {}
    for n in range(3, top + 1):
        c = colourings(n)
        ev = {t: evaluate(t, c) for t in trees(tuple(range(n)))}
        reps, seen = {}, {}
        for T in ev:
            reps.setdefault(shape(T), T)
        for T in reps.values():
            for s in ev:
                st = state_from(ev[T], ev[s], n)
                if st[2:].any():
                    seen.setdefault(st.tobytes(), (st.reshape(-1).astype(float), T, s))
        S[n] = list(seen.values())
    print("columns: F0 at u = sqrt 3 | coefficients of w^k, k =", *ORDERS)
    for n in range(3, top + 1):
        for m in range(n, top + 1):
            A, B = np.array([x[0] for x in S[n]]), np.array([x[0] for x in S[m]])
            bn, bm = block(n).reshape(-1).astype(float), block(m).reshape(-1).astype(float)
            row, high, first = [], 0, None
            for G in forms(n, m):
                fa, fb = A @ G @ bm, bn @ G @ B.T
                best = (9, 0, 0)
                for lo in range(0, len(A), 2000):
                    s = fa[lo:lo + 2000, None] + fb[None]
                    assert (s > 0).all()
                    r = A[lo:lo + 2000] @ G @ B.T / s
                    k = int(r.argmin())
                    best = min(best, (r.flat[k], lo + k // r.shape[1], k % r.shape[1]))
                    high = max(high, r.max())
                row.append(best[0])
                first = first or best
            print(f"halves {n}+{m}, {len(A) * len(B)} pairs, smallest ratio: {row[0]:.3f} |",
                  " ".join(f"{x:.3f}" for x in row[1:]), f"| largest {high:.2f}", flush=True)
            print("      smallest F0 ratio at", *(str(x).replace(" ", "") for x in S[n][first[1]][1:]), "with",
                  *(str(x).replace(" ", "") for x in S[m][first[2]][1:]))


def caterpillar(order):
    t = order[0]
    for x in order[1:]:
        t = (t, x)
    return t


def run_reversed(top):
    print("both halves: caterpillar against the caterpillar with reversed leaf order (exact)")
    print("leaves per half | ratio F0 | ratio w^1 | ratio w^2 | ratio w^3 | w^1 of the joint pair / its w^0")
    for n in range(4, top + 1):
        U, B = state(caterpillar(range(n)), caterpillar(range(n - 1, -1, -1)), n), block(n)
        joint, single = combine("D", U, U), combine("D", U, B)
        r = [at_sqrt3(joint, 2 * n)[1] / (2 * at_sqrt3(single, 2 * n)[1])]
        r += [F_coefficient(joint, 2 * n, k) / (2 * F_coefficient(single, 2 * n, k)) for k in (1, 2, 3)]
        q = F_coefficient(joint, 2 * n, 1) / F_coefficient(joint, 2 * n, 0)
        print(f"{n:15d} |", " | ".join(f"{float(x):.4f}" for x in r), "|", q, flush=True)


if __name__ == "__main__":
    (run_all if sys.argv[1] == "all" else run_reversed)(int(sys.argv[2]))
