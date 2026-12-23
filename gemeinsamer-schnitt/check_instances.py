"""Completeness of instances.py: every pair of ../sieben-bloecke/pairs.py with a common split, cut at each common split, occurs in the list, and nothing else.

usage: check_instances.py m (6, 7 or 8; needs numpy)
"""
import itertools
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "sieben-bloecke"))
from check import instances, leafset  # noqa: E402
from pairs import pairs, splits  # noqa: E402


def root_at(t, part):
    """the subtree of the unrooted tree t with leaf set `part`, as a rooted tree"""
    def walk(d, up):
        if set(leafset(d)) == part:
            return d
        if set(leafset(up)) == part:
            return up
        if isinstance(d, int):
            return None
        return walk(d[0], (d[1], up)) or walk(d[1], (d[0], up))
    return walk(t[0], t[1]) or (None if isinstance(t[1], int) else walk(t[1][0], (t[1][1], t[0])) or walk(t[1][1], (t[1][0], t[0])))


def clusters(t, name):
    out = set()

    def f(u):
        s = 1 << name[u] if isinstance(u, int) else f(u[0]) | f(u[1])
        out.add(s)
        return s
    f(t)
    return tuple(sorted(out))


def canonical(t, s):
    L = leafset(t)
    return min((clusters(t, dict(zip(L, p))), clusters(s, dict(zip(L, p)))) for p in itertools.permutations(range(len(L))))


def strip(t, s):
    """remove blocks that hang at the root in both trees; returns the reduced side and their number"""
    c = 0
    while True:
        for i, j in itertools.product((0, 1), repeat=2):
            if isinstance(t[i], int) and t[i] == s[j]:
                t, s, c = t[1 - i], s[1 - j], c + 1
                break
        else:
            return t, s, c


def key(t1, s1, t2, s2):
    """blocks hanging in the middle can be given to either side, so only their number matters"""
    a, b = strip(t1, s1), strip(t2, s2)
    return tuple(sorted((canonical(*a[:2]), canonical(*b[:2])))) + (a[2] + b[2],)


if __name__ == "__main__":
    m = int(sys.argv[1])
    have = [key(*x) for x in instances(m)]
    need, count = set(), 0
    for t, s in pairs(m):
        common = splits(t, m) & splits(s, m)
        count += bool(common)
        for c in common:
            A = {i for i in range(m) if c >> i & 1}
            B = set(range(m)) - A
            need.add(key(root_at(t, A), root_at(s, A), root_at(t, B), root_at(s, B)))
    assert set(have) == need
    print(f"m = {m}: {count} pairs with a common split, {len(need)} instances of W, all in instances.py ({len(have)} entries, {len(have) - len(need)} listed twice)")
