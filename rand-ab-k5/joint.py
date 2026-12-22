"""Joint stepwise search at n = 3k+3+OFFSET with m blocks: hill climbing over T (tree on the blocks AND block
sizes); for every T the program far_search (../gegensuche) descends over S, with T and its NNI
neighbours forbidden. Objective: excess(S) / e_min(k). Evidence, not proof.

joint.py FAR_SEARCH_BINARY M K SECONDS SEED [OFFSET [SECONDS_PER_T]]   prints one line per climb and the best pair."""
import random
import subprocess
import sys
import time
from math import comb

exe, m, k, seconds, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]), int(sys.argv[5])
off = int(sys.argv[6]) if len(sys.argv) > 6 else 0
n = 3 * k + 3 + off
rng = random.Random(seed)
unit = 2 ** (k - 1) * comb(2 * k - 2, k - 1) // k / ((2 * n - 3 * k) * 2 ** k * comb(n - k - 1, k - 1) // k)
p = subprocess.Popen([exe, sys.argv[7] if len(sys.argv) > 7 else "0.12", str(seed)], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)


def text(t):
    return str(t).replace(" ", "")


def score(state):
    t, z = state
    p.stdin.write(f"{k} {','.join(map(str, z))} {text(t)}\n")
    p.stdin.flush()
    d = dict(x.split("=", 1) for x in p.stdout.readline().split())
    return float(d["far"]) / unit, float(d["nni"]) / unit, d["t'"]


def subtrees(t):
    return [t] + (subtrees(t[0]) + subtrees(t[1]) if isinstance(t, tuple) else [])


def drop(t, s):
    if t == s:
        return None
    if not isinstance(t, tuple):
        return t
    a, b = drop(t[0], s), drop(t[1], s)
    return b if a is None else a if b is None else (a, b)


def put(t, at, s):
    if t == at:
        return (t, s)
    return (put(t[0], at, s), put(t[1], at, s)) if isinstance(t, tuple) else t


def move(state):
    t, z = state
    z = list(z)
    if rng.random() < 0.5:
        i, j = rng.sample(range(m), 2)
        x = rng.choice([1, 1, z[i] - 1, rng.randint(1, max(1, z[i] - 1))])
        if 1 <= x < z[i]:
            z[i] -= x
            z[j] += x
    else:
        s = rng.choice(subtrees(t)[1:])
        r = drop(t, s)
        if isinstance(r, tuple):
            t = put(r, rng.choice(subtrees(r)), s)
    return t, tuple(z)


def start(i):
    kind = ("caterpillar", "balanced", "random", "caterpillar of cherries")[i % 4]
    q = list(range(m))
    if i % 4 == 0:
        while len(q) > 1:
            q = [(q[0], q[1])] + q[2:]
    elif i % 4 == 3:
        q = [(q[j], q[j + 1]) if j + 1 < m else q[j] for j in range(0, m, 2)]
        while len(q) > 1:
            q = [(q[0], q[1])] + q[2:]
    else:
        while len(q) > 1:
            if i % 4 == 2:
                rng.shuffle(q)
            q = q[2:] + [(q[0], q[1])]
    z = [1] * m
    if i % 3 == 0:                                       # one large block
        z = [2] * m
        z[rng.randrange(m)] += n - 2 * m
    else:
        for _ in range(n - m):
            z[rng.randrange(m if i % 3 == 1 else 3)] += 1
    return kind, (q[0], tuple(z))


end, best, climbs, seen, low = time.time() + seconds, (1e9,), 0, 0, 1e9
while time.time() < end:
    kind, cur = start(climbs)
    v = score(cur)
    first, fail = v[0], 0
    while fail < 60 and time.time() < end:
        new = move(cur)
        if new == cur:
            continue
        w = score(new)
        seen += 1
        low = min(low, w[1])
        if w[0] < v[0] - 1e-9:
            cur, v, fail = new, w, 0
        else:
            fail += 1
    climbs += 1
    print(f"  k={k} n={n} m={m} {kind}: {first:.4f} -> {v[0]:.6f} e_min  sizes={','.join(map(str, cur[1]))} T={text(cur[0])} S={v[2]}")
    best = min(best, (v[0], cur, v[2]), key=lambda x: x[0])
print(f"k={k} n={n} m={m} climbs={climbs} T tried={seen} smallest NNI seen={low:.6f} best non-neighbour={best[0]:.6f} e_min sizes={','.join(map(str, best[1][1]))} T={text(best[1][0])} S={best[2]}", flush=True)
