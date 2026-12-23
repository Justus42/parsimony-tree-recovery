"""Table of linear forms for merge_fast.cpp, computed with exact integers and rounded to double at the end.

usage: weights.py n0_max out.bin
For every n0 and every length I (multiples of 4) the rows are linear forms in (f0, f1), each scaled to largest entry 1.
All rows positive (the last one is handled exactly in the C++ program) proves the one-variable claim, see BEWEIS.md, section 4.
"""
import struct
import sys
from fractions import Fraction
from multiprocessing import Pool

import merge_check as mc

STEP, IMAX = 4, 44


def table(arg):
    n0, I = arg
    rows = []
    for t in (0, 1):
        for k in range(1, (n0 + t - 3) // 3 + 1):
            rows.append([mc.Y(t, k - i) for i in range(I)] + [mc.X(t, k - i) for i in range(I)])
    k0 = max(1, n0)
    for k in range(1, k0):
        t = 3 * k + 3 - n0
        if t >= 2:
            rows.append([mc.Y(t, k - i) for i in range(I)] + [mc.X(t, k - i) for i in range(I)])
    rows += mc.newton(n0, I, k0)[:-1]
    out = []
    for r in rows:
        top = max(map(abs, r))
        out.append([float(Fraction(x, top)) if top else 0.0 for x in r])
    return struct.pack("iii", n0, I, len(out)) + b"".join(struct.pack(f"{2 * I}d", *r) for r in out)


if __name__ == "__main__":
    jobs = [(n, I) for n in range(4, int(sys.argv[1]) + 1) for I in range(STEP, IMAX + 1, STEP)]
    with Pool() as pool, open(sys.argv[2], "wb") as f:
        for b in pool.imap(table, jobs, chunksize=1):
            f.write(b)
