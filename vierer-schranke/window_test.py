import sys
from window_basis import *
import numpy as np


def test(n, Rs, W):
    e, d, I = basis(n, W)
    M = np.array([[float(int(I[r, c].p)) / int(I[r, c].q) for c in range(d)] for r in range(d)])
    bad = []
    for q, R in enumerate(Rs):
        v = np.zeros(d)
        R = R[:]
        while R[-1] == 0:
            R.pop()
        if len(R) > d:
            return None
        v[: len(R)] = R
        c = M @ v
        if c.min() < -1e-7 * max(1, abs(c).max()):
            bad.append((float(c.min() / max(1, abs(c).max())), q))
    return bad


if __name__ == "__main__":
    for n in map(int, sys.argv[2:]):
        L = [l.split("|") for l in open(f"{sys.argv[1]}{n}.txt")]
        Rs = [list(map(int, a.split())) for a, b in L]
        for W in range(4, 13):
            b = test(n, Rs, W)
            if b is None:
                print(n, W, "window too small")
                continue
            print(
                n,
                "W",
                W,
                "bad",
                len(b),
                "of",
                len(Rs),
                (min(b)[0], Rs[min(b)[1]], L[min(b)[1]][1].strip()) if b else "",
                flush=True,
            )
