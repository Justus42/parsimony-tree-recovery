"""The model against direct counting of all 2^n characters (Sankoff on the assembled trees)."""
import itertools, random
from fractions import Fraction as Fr
import numpy as np
from model import Link, block, evaluate, start, trees


def chars(n):
    return itertools.product((1, -1), repeat=n)


def assemble(d0, links, dr):
    """nested trees (T, S) on leaves 0..n-1"""
    cnt = itertools.count()

    def blk(d):
        t = next(cnt)
        for _ in range(d - 1):
            t = (t, next(cnt))
        return t

    def plug(tree, parts):
        return parts[tree] if isinstance(tree, int) else (plug(tree[0], parts), plug(tree[1], parts))

    b = blk(d0)
    T, S = b, b
    for ln in links:
        bs = [blk(d) for d in ln.sizes]
        T, S = plug(ln.tree_t, [T] + bs), plug(ln.tree_s, [S] + bs)
    r = blk(dr)
    return next(cnt), (T, r), (S, r)


def by_model(d0, links, dr):
    """(sum theta W, sum theta^2 W) as the sum over the rebuilt links"""
    x = start(d0).astype(object)
    s1 = s2 = 0
    total = sum(l.n for l in links)
    done = 0
    for ln in links:
        done += ln.n
        d = total - done + dr
        r = ln.moments(d)
        s1 += int(r[1].astype(object) @ x)
        s2 += int(r[2].astype(object) @ x)
        x = ln.matrix().astype(object) @ x
    return s1, s2


if __name__ == "__main__":
    rng = random.Random(3)
    pairs = 0
    while pairs < 60:
        links, n = [], 0
        d0, dr = rng.choice((1, 2, 3)), rng.choice((1, 2, 3))
        for _ in range(rng.randint(1, 4)):
            w = rng.choice((1, 2, 2, 3))
            tr = trees(list(range(w + 1)))
            a, b = rng.choice(tr), rng.choice(tr)
            links.append(Link(a, b, [rng.choice((1, 1, 2, 3)) for _ in range(w)]))
        n = d0 + dr + sum(l.n for l in links)
        if n > 12 or all(l.tree_t == l.tree_s for l in links):
            continue
        N, T, S = assemble(d0, links, dr)
        assert N == n
        s1 = s2 = ww = h1 = 0
        for x in chars(n):
            t, s = evaluate(T, x)[1], evaluate(S, x)[1]
            th, w = 3 * t - n, s - t
            s1, s2, ww, h1 = s1 + th * w, s2 + th * th * w, ww + w * w, h1 - t * (t - 1) * w
        assert (s1, s2) == by_model(d0, links, dr)
        if ww == 0:
            continue
        # excess: definition H'(1)/H(1) - (n-5)/3 with H(1) = -sum t W, H'(1) = -sum t(t-1) W / 2
        H1 = Fr(-s1, 3)
        assert H1 == Fr(ww, 2)
        e = Fr(h1, 2) / H1 - Fr(n - 5, 3)
        assert e * H1 == -Fr(s2, 18) - Fr(7 * s1, 18)
        pairs += 1
    print("60 pairs with up to 12 leaves: sum over links = direct count, formula (2) ok")
    # recursion in the size of the right block
    tr = trees([0, 1, 2, 3])
    for _ in range(200):
        a, b = rng.sample(tr, 2)
        ln = Link(a, b, [rng.choice((1, 2, 3)) for _ in range(3)])
        for d in (4, 5, 6, 7):
            f = lambda r: 100 * ln.moments(r)[2] + 694 * ln.moments(r)[1]
            assert (f(d) == 3 * f(d - 2) + 2 * f(d - 3)).all()
    print("200 links: f(d) = 3 f(d-2) + 2 f(d-3) for the right block, d = 4..7: ok")
    # links.py against model.py
    import links
    for w in (1, 2, 3, 4):
        tr = trees(list(range(w + 1)))
        done = 0
        for sizes, a, M, mom in links.links(w):
            if rng.random() > 0.1 and w == 4:
                continue
            for b in rng.sample(range(len(tr)), min(3, len(tr))):
                ln = Link(tr[a], tr[b], sizes)
                assert (ln.matrix() == M[b]).all()
                for d in (1, 2, 3):
                    assert (ln.moments(d)[1:] == mom[b, d - 1]).all()
                done += 1
        print("links.py = model.py, w = %d: %d random links ok" % (w, done))
