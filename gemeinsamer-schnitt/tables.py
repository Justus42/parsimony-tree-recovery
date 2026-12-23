"""Tables for merge_w.cpp, larger than those of ../verschmelzen/weights.py.  usage: tables.py n0_max I_max out.bin"""
import os
import sys
from multiprocessing import Pool

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "verschmelzen"))
from weights import table  # noqa: E402

if __name__ == "__main__":
    top, imax = int(sys.argv[1]), int(sys.argv[2])
    jobs = [(n, I) for n in range(top, 3, -1) for I in range(4, min(imax, 12 + n // 2) + 1, 4)]
    with Pool() as pool, open(sys.argv[3], "wb") as f:
        for b in pool.imap(table, jobs, chunksize=1):
            f.write(b)
