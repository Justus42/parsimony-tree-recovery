"""Print the lists `pairs…` and `moves…` of Parsimony/SmallBlocks.lean.

usage: make_pairs.py M      M = number of common subtrees

`pairs M` in Lean lists all pairs of different trees with M leaves that have no common cherry.  This script picks one pair
of each orbit under renumbering the leaves, and for every pair a numbering that leads to the chosen one.  Nothing here has
to be trusted: the kernel tests the lists (`coverOk`).
"""
import itertools
import sys


# ---------- the pairs of trees, in the order of the Lean list `pairs` ----------
def ordered(s, n):
    if n == 1:
        return [s]
    return [(a, b) for x in range(n // 2) for a in ordered(s, x + 1) for b in ordered(s + x + 1, n - x - 1)]


def splits(leaves):
    if not leaves:
        return [((), ())]
    head = leaves[:1]
    return [q for p in splits(leaves[1:]) for q in ((head + p[0], p[1]), (p[0], head + p[1]))]


def all_trees(leaves):
    if len(leaves) == 1:
        return [leaves[0]]
    return [(a, b) for p in splits(leaves[1:]) if p[1]
            for a in all_trees(leaves[:1] + p[0]) for b in all_trees(p[1])]


def cost(e, msg):
    """Score of the tree with leaf 0 at the root of `e`, by Fitch's rule; message 0 means no state."""
    def rec(u):
        if isinstance(u, int):
            return msg[u], 0
        (a, x), (b, y) = rec(u[0]), rec(u[1])
        return (0, x + y + 1) if a and b and a != b else (a or b, x + y)
    a, x = rec(e)
    return x + (1 if a and msg[0] and a != msg[0] else 0)


def common_cherry(pair, m):
    for i, j in itertools.combinations(range(m), 2):
        msg = [2 if x in (i, j) else 1 for x in range(m)]
        if all(cost(e, msg) <= 1 for e in pair):
            return True
    return False


def pairs(m):
    ps = [((1, a), b) for a in ordered(2, m - 2) for b in all_trees(tuple(range(1, m)))]
    return [p for p in ps if canon(p[0]) != canon(p[1]) and not common_cherry(p, m)]


# ---------- renumbering ----------
def canon(e):
    return e if isinstance(e, int) else tuple(sorted((canon(e[0]), canon(e[1])), key=str))


def has(x, e):
    return e == x if isinstance(e, int) else has(x, e[0]) or has(x, e[1])


def hang(x, acc, e):
    """Hang the tree up at the leaf x."""
    if isinstance(e, int):
        return acc
    a, b = e
    return hang(x, (b, acc), a) if has(x, a) else hang(x, (a, acc), b)


def renumber(e, p):
    def rename(u):
        return p[u] if isinstance(u, int) else (rename(u[0]), rename(u[1]))
    a, b = rename((0, e))
    return hang(0, b, a) if has(0, a) else hang(0, a, b)


def orbits(m):
    """One pair of each orbit, and for every pair (numbering, index of the chosen pair)."""
    chosen, index, moves, shapes = [], {}, [], {}
    for a, b in pairs(m):
        shape = canon(a)
        if shape not in shapes:
            images = [(p, canon(renumber(a, p))) for p in itertools.permutations(range(m))]
            target = next((s for s in shapes if any(q == s for _, q in images)), shape)
            shapes[shape] = target, [p for p, q in images if q == target]
        target, ps = shapes[shape]
        for p in ps:
            key = target, canon(renumber(b, p))
            if key in index:
                moves.append((p, index[key]))
                break
        else:
            index[target, canon(b)] = len(chosen)
            moves.append((tuple(range(m)), len(chosen)))
            chosen.append((a, b))
    return chosen, moves


def show(e):
    return f".leaf {e}" if isinstance(e, int) else f".node ({show(e[0])}) ({show(e[1])})"


if __name__ == "__main__":
    chosen, moves = orbits(int(sys.argv[1]))
    print(f"-- {len(chosen)} pairs")
    print(",\n".join(f"  ({show(a)},\n    {show(b)})" for a, b in chosen) + "]\n")
    print(f"-- {len(moves)} moves")
    items, line = [f"({list(p)}, {i})" for p, i in moves], " "
    for i, item in enumerate(items):
        item += "]" if i + 1 == len(items) else ","
        if len(line) + 1 + len(item) > 110:
            print(line)
            line = " "
        line += " " + item
    print(line)
