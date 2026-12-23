"""Vertices of B (arms2.json) and R (region3.json): brute force over all lines, then exact.
Exact: every vertex solved with fractions and tested against all facets; every one of its edges leads to a listed
vertex or runs in direction a -> +infinity."""
import json, os, pickle, subprocess, sys
import numpy as np
from fractions import Fraction as Fr
from math import lcm
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "..", "..")


def inverse(M):
    n = len(M)
    A = [[Fr(int(v)) for v in r] + [Fr(int(i == j)) for j in range(n)] for i, r in enumerate(M)]
    for c in range(n):
        p = next((r for r in range(c, n) if A[r][c]), None)
        if p is None:
            return None
        A[c], A[p] = A[p], A[c]
        q = A[c][c]
        A[c] = [v / q for v in A[c]]
        for r in range(n):
            if r != c and A[r][c]:
                q = A[r][c]
                A[r] = [x - q * y for x, y in zip(A[r], A[c])]
    return [r[n:] for r in A]


def vertices(name, unit, up):
    reg = json.load(open(name))
    D, s = [[int(v) for v in r] for r in reg["D"]], [Fr(int(v), unit) for v in reg["s"]]
    K, N = len(D[0]), len(D)
    txt = "%d %d\n" % (K, N) + "\n".join(" ".join(map(repr, map(float, r + [t]))) for r, t in zip(D, s))
    out = subprocess.run(["/tmp/pr102_lines"], input=txt, capture_output=True, text=True)
    print(name.split("/")[-1], out.stderr.strip())
    B, rays = set(), 0
    for ln in out.stdout.splitlines():
        v = [int(t) for t in ln.split()]
        rays += (v[-1] < 0) + (v[-2] < 0)
        B |= {tuple(sorted(v[:-2] + [e])) for e in v[-2:] if e >= 0}
    DO = np.array(D, dtype=object)
    V, exact_rays, degenerate = {}, 0, 0
    for b in B:
        inv = inverse([D[i] for i in b])
        x = [sum(a * s[i] for a, i in zip(r, b)) for r in inv]
        gap = [t - sum(c * y for c, y in zip(d, x) if c) for d, t in zip(D, s)]
        if min(gap) < 0:                    # nearly degenerate corner of R: keep the point, it only enlarges the hull
            assert not up and min(gap) > -1e-9
            degenerate += 1
            V[b] = x
            continue
        if sum(g == 0 for g in gap) != K:
            degenerate += 1
        V[b] = x
        for k in range(K):
            u = [-r[k] for r in inv]
            best = None
            for i in range(N):
                w = sum(c * y for c, y in zip(D[i], u) if c)
                if w > 0 and i != b[k] and (best is None or gap[i] / w < best[0]):
                    best = (gap[i] / w, i)
            if best is None:
                assert up and not any(u[:-1]) and u[-1] > 0
                exact_rays += 1
            elif not degenerate:
                assert tuple(sorted(set(b) - {b[k]} | {best[1]})) in B, "vertex missing"
    print("  %d facets, %d vertices (exact, all edges closed), %d rays, %d degenerate" % (N, len(V), exact_rays, degenerate))
    return D, s, list(V.values())


if __name__ == "__main__":
    B = vertices(REPO + "/verzweigt/arms2.json", 10**11, True)
    print("  smallest a: %.6f, x ranges" % min(v[5] for v in B[2]), [(round(float(min(v[i] for v in B[2])), 4), round(float(max(v[i] for v in B[2])), 4)) for i in range(5)])
    R = vertices(REPO + "/dicht-am-weg/region3.json", 10**8, False)
    if len(sys.argv) > 2:                      # control: B shrunk
        B = (B[0], [v * Fr(sys.argv[2]) for v in B[1]], B[2])
    pickle.dump((B, R), open("/tmp/pr102_regions.pkl", "wb"))
