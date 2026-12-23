"""Is the margin for slack 0 decreasing in a and always above its limit e? Exact fractions. Answer: almost, not always.

Usage: python3 monotone.py random SEED COUNT        random pairs with 8 to 13 leaves (independent trees and near neighbours)
       python3 monotone.py pairs FILE               lines 'PAIR n a k (T) (S)' of edge_beam.cpp
       python3 monotone.py undershoot               a pair with 12 leaves whose margin drops slightly below e for large a
       python3 monotone.py climb FILE        lines '... T tree ... S tree' of climb.cpp
"""
import random
import re
import sys
from exact import excess, leaves
from glue_exact import delta_glued, margin, random_tree


def series(d, n, steps=25):
    a = next(a for a in range(3) if (n + 2 * a) % 3 == 0)
    out = []
    for b in range(steps):
        aa = a + 3 * b
        k = (n + 2 * aa - 3) // 3
        if aa == 0 and k < 1:
            continue
        out.append(margin(d, n, aa, k) if any(d[1:k]) else None)
    return [x for x in out if x is not None]


def swap_leaves(t, x, y):
    if isinstance(t, int):
        return y if t == x else x if t == y else t
    return (swap_leaves(t[0], x, y), swap_leaves(t[1], x, y))


def pairs():
    if sys.argv[1] == "undershoot":
        yield (0, (((((((((1, 2), 9), (3, 8)), 10), 11), 4), 5), 6), 7)), (0, ((((1, 2), (((4, (10, 11)), 5), 6)), 9), ((3, 8), 7)))
        return
    kind, arg = sys.argv[1], sys.argv[2]
    if kind == "random":
        rng = random.Random(int(arg))
        for i in range(int(sys.argv[3])):
            n = rng.randint(8, 13)
            T = random_tree(range(n), rng)
            if i % 3 == 0:
                S = random_tree(range(n), rng)
            else:
                S = T
                for _ in range(1 + i % 3):
                    S = swap_leaves(S, rng.randrange(n), rng.randrange(n))
            yield T, S
    elif kind == "pairs":
        for line in open(arg):
            if line.startswith("PAIR"):
                w = line.split()
                yield eval(w[4]), eval(w[5])
    else:
        T = None
        for line in open(arg):
            m = re.match(r"T \d+ (\S+)", line)
            if m:
                T = eval(m.group(1))
            m = re.search(r"blocks \d+ S (\S+)", line)
            if m and T is not None and not line.startswith("SUMMARY"):
                yield T, eval(m.group(1))


if __name__ == "__main__":
    count = same = notdec = below = 0
    small = None
    for T, S in pairs():
        n = len(leaves(T))
        d = delta_glued(T, S)
        if not any(d):
            same += 1
            continue
        e, s = excess(d, n), series(d, n, 60 if sys.argv[1] == "undershoot" else 25)
        count += 1
        if any(y >= x for x, y in zip(s, s[1:])):
            notdec += 1
        if min(s) <= e:
            below += 1
            print("below e:", n, float(e), [round(float(x), 5) for x in s[::8]], d, T, S)
        q = min(s) - e
        small = min(small, q) if small is not None else q
    print(f"pairs {count} (equal trees skipped: {same}), margin not decreasing in a: {notdec}, margin <= e somewhere: {below}, smallest difference {float(small):.5f}")
