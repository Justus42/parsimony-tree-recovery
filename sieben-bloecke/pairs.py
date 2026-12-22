"""All pairs (T, S) of unrooted binary trees on m labelled blocks without a common cherry, up to relabelling.

usage: pairs.py m > pairs_m.txt      one pair per line, "T | S", each tree in postfix form: block numbers, -1 joins the two
topmost entries (the last join is the edge that carries the root).  Uses nachbarweg/blocklib.py.
"""
import itertools
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "nachbarweg"))
from blocklib import all_trees, shapes, splits  # noqa: E402


def postfix(t):
    return [t] if isinstance(t, int) else postfix(t[0]) + postfix(t[1]) + [-1]


def relabel(sp, p, m):
    full, out = (1 << m) - 1, []
    for s in sp:
        r = sum(1 << p[i] for i in range(m) if s >> i & 1)
        out.append(full & ~r if r & 1 else r)
    return frozenset(out)


def cherries(sp, m):
    return {s for s in sp if bin(s).count("1") in (2, m - 2)}


def pairs(m):
    trees = all_trees(m)
    sp = [splits(t, m) for t in trees]
    index = {s: i for i, s in enumerate(sp)}
    for t in shapes(m):
        st = splits(t, m)
        aut = [p for p in itertools.permutations(range(m)) if relabel(st, p, m) == st]
        seen = set()
        for i, s in enumerate(trees):
            if i in seen or cherries(sp[i], m) & cherries(st, m):
                continue
            seen |= {index[relabel(sp[i], p, m)] for p in aut}
            yield t, s


if __name__ == "__main__":
    for t, s in pairs(int(sys.argv[1])):
        print(*postfix(t), "|", *postfix(s))
