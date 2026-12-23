"""Shared exact pieces for BEWEIS.md. Everything is integer unless stated otherwise.

A path arm is a rooted pair of trees built along a path from links (see ../dicht-am-weg). Its state is
  x = (p(1,-1), p(1,0), 3A(1,-1), 3A(1,0), 3A(0,1))      (stored as x * 2^n, n = leaves of the arm)
  a_D = F_delta(arm, common block with D leaves)          (stored as phi_D = a_D * Q * 2^(n + D)), Q = 1800 * 36
a = min over D >= 3 of a_D = min(a_3, a_4, a_5), because phi_D = 3 phi_(D-2) + 2 phi_(D-3)."""
import os
import sys
import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "dicht-am-weg"))
from forms import DELTA_NUM, LIFT, PICK, SCALE, lift, ymat          # noqa: E402
from links import links                                            # noqa: E402
from model import start                                            # noqa: E402

Q = 1800 * SCALE


def paired(wmax):
    """dict n -> integer rows [m, 64]: map (5 x 8, x_new = row.y / (36 * 2^n)) and phi for right blocks
    d = 3, 4, 5 (3 x 8, f_d = row.y / (Q * 2^(n + d))), n = leaves added by the link, w = 1..wmax blocks"""
    LI, out = LIFT.astype(np.int64), {}
    for w in range(1, wmax + 1):
        for sizes, a, M, mom in links(w):
            m = (M[:, PICK] @ LI).reshape(len(M), -1)
            g = -(100 * mom[:, :, 1] + DELTA_NUM * mom[:, :, 0]) @ LI          # d = 1, 2, 3
            f3, f4, f5 = g[:, 2], 3 * g[:, 1] + 2 * g[:, 0], 3 * g[:, 2] + 2 * g[:, 1]
            out.setdefault(sum(sizes), []).append(np.unique(np.c_[m, f3, f4, f5], axis=0))
    return {n: np.unique(np.vstack(v), axis=0) for n, v in sorted(out.items())}


def extend(phi, m):
    """phi_(3+m), phi_(4+m), phi_(5+m) from phi_3, phi_4, phi_5"""
    c = [phi[:, 0], phi[:, 1], phi[:, 2]]
    while len(c) < m + 3:
        c.append(3 * c[-2] + 2 * c[-3])
    return np.stack(c[m:m + 3], 1)


def step(rows, S, n, m):
    """all links with m leaves applied to states S = [x 2^n, phi_3, phi_4, phi_5] with n leaves"""
    Y = ymat(S[:, :5], n)
    X = np.einsum("mij,sj->msi", rows[:, :40].reshape(-1, 5, 8), Y)
    assert not (X % SCALE).any()
    f = np.einsum("mdj,sj->msd", rows[:, 40:].reshape(-1, 3, 8), Y) + extend(S[:, 5:], m)[None]
    return np.concatenate([X // SCALE, f], 2).reshape(-1, 8)


def small_states(P, nmax, start_size=0, keep=None):
    """built and unbuilt states with n <= nmax leaves, dict n -> rows [x 2^n, phi_3, phi_4, phi_5]"""
    S = {}
    for n in range(1, nmax + 1):
        L = [np.array([[int(start(n)[i]) for i in PICK] + [0, 0, 0]])] if n <= 3 else []
        for m, rows in P.items():
            if n - m in S:
                L.append(step(rows, S[n - m], n - m, m))
        S[n] = np.unique(np.vstack(L), axis=0)
    return S


def built(S):
    return S[(S[:, 5:] != 0).any(1)]


def xa(S, n):
    """float (x, a) of small states"""
    return np.c_[S[:, :5] / 2.0**n, (S[:, 5:] / (Q * 2.0 ** (n + np.array([3, 4, 5])))).min(1)]
