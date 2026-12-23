"""Plain log-concavity of r on random large pairs (common frame, random swaps). Usage: python3 large.py seed seconds"""
import random
import sys
import time

sys.path.insert(0, "../ideen-andere-gebiete")
from large_pairs import r_from_table, random_table  # noqa: E402

rng, end = random.Random(int(sys.argv[1])), time.time() + float(sys.argv[2])
pairs = bad = largest = 0
while time.time() < end:
    table, m = random_table(rng.randrange(2, 7), rng, rng.choice([0.05, 0.1, 0.2, 0.4, 0.7]))
    if not 9 <= m + 1 <= 120:
        continue
    r = r_from_table(table)
    pairs, largest = pairs + 1, max(largest, m + 1)
    bad += any(r[j - 1] * r[j + 1] > r[j] ** 2 for j in range(1, len(r) - 1))
print(f"seed {sys.argv[1]}: {pairs} pairs, n <= {largest}, log-concavity violated {bad}")
