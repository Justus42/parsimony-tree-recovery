"""verify.py k T S ...   independent recount: Sankoff's dynamic programme (cost of root state 0 / 1) on all
characters, integers, no Fitch sets and no bit planes. Prints |A_k(T)| and the excess of S.
verify.py -f K FILE COUNT   recounts nni, spr and far of COUNT lines of an output file of full."""
import re
import sys
import numpy as np


def leaves(t):
    return [t] if isinstance(t, int) else leaves(t[0]) + leaves(t[1])


def length(t, x):
    def go(u):
        if isinstance(u, int):
            c = np.zeros((2, x.shape[0]), np.int8)
            c[0] = np.where(x >> u & 1, 50, 0)
            c[1] = np.where(x >> u & 1, 0, 50)
            return c
        a, b = go(u[0]), go(u[1])
        return np.stack([np.minimum(a[i], a[1 - i] + 1) + np.minimum(b[i], b[1 - i] + 1) for i in (0, 1)]).clip(0, 50).astype(np.int8)
    return go(t).min(axis=0)


def excess(k, t, s):
    n = len(leaves(t))
    assert sorted(leaves(t)) == sorted(leaves(s)) == list(range(n))
    x = np.arange(1 << n, dtype=np.int64)
    a = length(t, x) == k
    return int(a.sum()), int(length(s, x[a]).astype(np.int64).sum()) - k * int(a.sum())


if __name__ == "__main__":
    if sys.argv[1] == "-f":
        k, rows = int(sys.argv[2]), open(sys.argv[3]).read().splitlines()
        step = max(1, len(rows) // int(sys.argv[4]))
        done = 0
        for l in rows[::step][:int(sys.argv[4])]:
            t = eval(re.search(r"T=(\S+)", l)[1])
            for key in ("nni", "spr", "far"):
                want, s = int(re.search(key + r"=(-?\d+)", l)[1]), re.search(key + r":(\S+)", l)[1]
                if want != -1:
                    A, e = excess(k, t, eval(s))
                    assert (A, e) == (2 * int(re.search(r"half=(\d+)", l)[1]), want), (l, A, e)
                    done += 1
        print(f"{sys.argv[3]}: {done} pairs recounted, all agree")
    else:
        for i in range(2, len(sys.argv), 2):
            print(*excess(int(sys.argv[1]), eval(sys.argv[i]), eval(sys.argv[i + 1])))
