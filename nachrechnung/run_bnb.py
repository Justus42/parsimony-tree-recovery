"""Run bnb on every shape with n leaves, 4 at a time. run_bnb.py BNB n k [seconds per tree]

Prints one summary line, plus the full line for every shape that is not
"complete with no other tree at least as good".
"""
import re
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from trees import all_shapes

exe, n, k = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
limit = sys.argv[4] if len(sys.argv) > 4 else "1000"


def one(t):
    return subprocess.run([exe, limit], input=f"{k} {t}".replace(",  ", ",").replace(", ", ","),
                          text=True, capture_output=True, check=True).stdout.strip()


start = time.time()
with ThreadPoolExecutor(4) as pool:
    lines = list(pool.map(one, all_shapes(n)))
done = [x for x in lines if " complete " in x]
clean = [x for x in done if " better=0 equal=0 " in x]
nodes = sum(int(re.search(r"nodes=(\d+)", x)[1]) for x in lines)
print(f"n={n} k={k} in_range={'yes' if 3 * k <= n - 3 else 'no'} shapes={len(lines)} complete={len(done)} "
      f"T_unique_best={len(clean)} partial_trees={nodes} wall={time.time() - start:.0f}s", flush=True)
for x in lines:
    if x not in clean:
        print("   ", x[:400])
