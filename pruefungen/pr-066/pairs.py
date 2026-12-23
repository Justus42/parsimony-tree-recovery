"""Own list of all pairs (T, S) of unrooted binary trees on m labelled leaves without a common cherry, one per class under relabelling.

usage: pairs.py m own_m.txt [list to compare with]
Trees are built by inserting leaves into edges and kept as nested pairs hanging at leaf 0.  Classes of S for fixed T are orbits of Aut(T).
Output: "T | S" in prefix form without leaf 0, "*" joins the next two subtrees; the whole tree is leaf 0 joined to what is written.
"""
import itertools
import sys
from math import factorial


def trees(m):
    """rooted version: tree on leaves 1..m-1 hanging at leaf 0, sorted nested tuples; leaves inserted one by one"""
    level = [1]
    for x in range(2, m):
        level = [t for u in level for t in insert(u, x)]
    return level


def norm(a, b):
    return (a, b) if low(a) < low(b) else (b, a)


def low(u):
    return u if isinstance(u, int) else low(u[0])       # smallest leaf stands first


def insert(u, x):
    yield norm(u, x)
    if not isinstance(u, int):
        for a in insert(u[0], x):
            yield norm(a, u[1])
        for b in insert(u[1], x):
            yield norm(u[0], b)


def rename(u, p, m):
    """image of the tree (0, u) under the relabelling p, again rooted at leaf 0"""
    nb, count = {}, [m]

    def link(a, b):
        nb.setdefault(a, []).append(b)
        nb.setdefault(b, []).append(a)

    def build(v):
        if isinstance(v, int):
            return p[v]
        me = count[0]
        count[0] += 1
        for w in v:
            link(me, build(w))
        return me
    link(p[0], build(u))

    def hang(v, parent):
        if v < m:
            return v
        a, b = (hang(w, v) for w in nb[v] if w != parent)
        return norm(a, b)
    return hang(nb[0][0], 0)


def cherries(u, m):
    out = set()

    def rec(v):
        if isinstance(v, int):
            return
        a, b = v
        if isinstance(a, int) and isinstance(b, int):
            out.add(frozenset((a, b)))
        rec(a)
        rec(b)
    rec(u)
    for a, b in (u, u[::-1]):
        if isinstance(a, int):
            out.add(frozenset((0, a)))
    return out


def prefix(u):
    return str(u) if isinstance(u, int) else f"* {prefix(u[0])} {prefix(u[1])}"


def classes(m):
    """list of (T, orbits); every orbit is a set of trees S; also the class sizes of T"""
    todo = set(trees(m))
    assert len(todo) == factorial(2 * m - 4) // (2 ** (m - 2) * factorial(m - 2))
    perms = list(itertools.permutations(range(m)))
    out = []
    while todo:
        t = min(todo, key=prefix)
        orbit, aut = set(), []
        for p in perms:
            u = rename(t, p, m)
            orbit.add(u)
            if u == t:
                aut.append(p)
        assert len(orbit) * len(aut) == len(perms) and orbit <= todo
        todo -= orbit
        ct = cherries(t, m)
        rest = {s for s in trees(m) if not cherries(s, m) & ct}
        orbits = []
        while rest:
            s = min(rest, key=prefix)
            o = {rename(s, p, m) for p in aut}
            assert o <= rest
            rest -= o
            orbits.append(o)
        out.append((t, aut, orbits))
    return out


def read_postfix(text):
    st = []
    for x in map(int, text.split()):
        if x < 0:
            b, a = st.pop(), st.pop()
            st.append((a, b))
        else:
            st.append(x)
    return st[0]


def reroot(t, m):
    """tree with an edge as root -> rooted at leaf 0"""
    nb, count = {}, [m]

    def build(v):
        if isinstance(v, int):
            return v
        me = count[0]
        count[0] += 1
        for w in v:
            b = build(w)
            nb.setdefault(me, []).append(b)
            nb.setdefault(b, []).append(me)
        return me
    a, b = build(t[0]), build(t[1])
    nb.setdefault(a, []).append(b)
    nb.setdefault(b, []).append(a)

    def hang(v, parent):
        if v < m:
            return v
        x, y = (hang(w, v) for w in nb[v] if w != parent)
        return norm(x, y)
    return hang(nb[0][0], 0)


def main():
    m = int(sys.argv[1])
    cl = classes(m)
    with open(sys.argv[2], "w") as f:
        for t, aut, orbits in cl:
            for o in orbits:
                print(prefix(t), "|", prefix(min(o, key=prefix)), file=f)
    total = sum(len(orbits) for _, _, orbits in cl)
    print(f"m={m}: {len(trees(m))} trees, {len(cl)} shapes, {total} classes of pairs without a common cherry")
    if len(sys.argv) > 3:
        hits, bad = {}, 0
        perms = list(itertools.permutations(range(m)))
        to_rep = {}
        for i, (t, aut, orbits) in enumerate(cl):
            for p in perms:
                to_rep.setdefault(rename(t, p, m), (i, p))
        for line in open(sys.argv[3]):
            a, b = (reroot(read_postfix(x), m) for x in line.split("|"))
            i, p = to_rep[a]
            q = [0] * m
            for x, y in enumerate(p):
                q[y] = x                                  # q takes a back to the representative
            assert rename(a, q, m) == cl[i][0]
            s = rename(b, q, m)
            where = [j for j, o in enumerate(cl[i][2]) if s in o]
            if len(where) != 1:
                bad += 1
            else:
                hits[i, where[0]] = hits.get((i, where[0]), 0) + 1
        print(f"  compared with the list under review: {len(hits)} classes hit, {sum(hits.values()) - len(hits)} hit twice, "
              f"{total - len(hits)} missing, {bad} lines outside")


if __name__ == "__main__":
    main()
