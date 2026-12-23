"""Independent checks of the formulas in BEWEIS.md by direct counting, and controls.  About a minute."""
import itertools
import math
import random
from fractions import Fraction

from group import functionals, pairs
from model import X, Y, add, apply, block, evaluate, join_block, mul, op, word
from nonneg import U
from prove_decay import TARGET, G_TABLE
from prove_groups import BALL

rng = random.Random(5)


# ---------- trees as nested tuples and as graphs ----------
def random_rooted(items):
    nodes = list(items)
    while len(nodes) > 1:
        a = nodes.pop(rng.randrange(len(nodes)))
        nodes.append((a, nodes.pop(rng.randrange(len(nodes)))))
    return nodes[0]


def leaves(t):
    return [t] if not isinstance(t, tuple) else leaves(t[0]) + leaves(t[1])


def reroot(t, x):
    """the unrooted tree t (root of degree 2 suppressed) seen from leaf x, without x"""
    def down(t, up):
        if not isinstance(t, tuple):
            return up if t == x else None
        for a, b in (t, t[::-1]):
            r = down(a, b if up is None else (b, up))
            if r is not None:
                return r
        return None
    return down(t, None)


def splits(t):
    n = frozenset(leaves(t))
    out = set()

    def go(t):
        s = frozenset([t]) if not isinstance(t, tuple) else go(t[0]) | go(t[1])
        out.add(min(s, n - s, key=lambda q: (len(q), sorted(q))))
        return s
    go(t)
    return out


def subst(t, d):
    return (subst(t[0], d), subst(t[1], d)) if isinstance(t, tuple) else d[t]


def R_direct(T, S, n):
    """R from Delta = 2z(1-z)R, all 2^n characters counted (rooted trees read as unrooted ones)"""
    D = [0] * (n + 2)
    for m in range(1 << (n - 1)):
        f = [1 if m >> i & 1 else -1 for i in range(n)]
        t = evaluate(T, f)[1]
        D[t] += 2 * (evaluate(S, f)[1] - t)
    H = list(itertools.accumulate(D))
    assert H[-1] == 0 and H[0] == 0 and all(h % 2 == 0 for h in H)
    r = [h // 2 for h in H[1:]]
    while r and r[-1] == 0:
        r.pop()
    return r


def state_direct(T, S, n):
    v = [[0] * (n + 1) for _ in range(5)]
    for m in range(1 << n):
        f = [1 if m >> i & 1 else -1 for i in range(n)]
        (g, c), h = evaluate(T, f), evaluate(S, f)[0]
        for i, hit in enumerate((g == 1, g == 0, (g, h) == (1, -1), (g, h) == (1, 0), (g, h) == (0, 1))):
            v[i][c] += hit
    return v


def L_value(L, state):
    r = []
    for l, s in zip(L, state):
        r = add(r, mul([int(c) for c in l], s))
    return r


def functional(T, S, m, arm, sizes):
    """L for sizes[i] in {1, 2} of the other arms in increasing order"""
    for a, L in functionals(T, S, m):
        if a == arm:
            return L[sum(1 << i for i, d in enumerate(sizes) if d == 2)]


def test_formula(rounds=60):
    """R(T,S) = sum_j L_j(U_j) for random trees with several random groups (total up to 13 leaves)"""
    seen = {}
    done = 0
    while done < rounds:
        # root group first; every later group hangs at an arm of an earlier one, other arms are blocks of size 1, 2
        k = rng.randint(1, 3)
        groups = []
        slots = []                       # open arms: (group, arm)
        total_ok = True
        for j in range(k):
            m = rng.randint(4, 6)
            T, S = random_rooted(range(m)), random_rooted(range(m))
            if splits(T) == splits(S):
                total_ok = False
                break
            parent = None
            if j:
                parent = slots.pop(rng.randrange(len(slots)))
            groups.append((T, S, m, parent))
            slots += [(j, a) for a in range(0 if j == 0 else 1, m) if not (j == 0 and a == 0)]
        if not total_ok:
            continue
        size = {s: rng.choice((1, 1, 2)) for s in slots}
        n = 1 + sum(size.values())       # arm 0 of group 0 is the root leaf
        if n > 13:
            continue
        done += 1
        seen[k] = seen.get(k, 0) + 1
        # labels of leaves
        nxt = itertools.count(1)
        blocks = {s: (next(nxt) if d == 1 else (next(nxt), next(nxt))) for s, d in size.items()}
        child = {g[3]: j for j, g in enumerate(groups) if g[3] is not None}

        def below(j, a, replaced):
            """tree hanging at arm a of group j, away from the root"""
            if (j, a) in blocks:
                return blocks[j, a]
            i = child[j, a]
            t = groups[i][i in replaced]
            return subst(reroot(t, 0), {b: below(i, b, replaced) for b in range(1, groups[i][2])})

        def whole(replaced):
            t = groups[0][0 in replaced]
            return (0, subst(reroot(t, 0), {b: below(0, b, replaced) for b in range(1, groups[0][2])}))
        T = whole(())
        total = []
        for j, (Tj, Sj, m, parent) in enumerate(groups):
            before = set(range(j))
            others = [below(j, a, ()) for a in range(1, m)]
            here = set(x for o in others for x in leaves(o))
            if parent is None:
                st, nu = block(1), 1
            else:
                mark = 99                # U_j: both trees with everything below group j replaced by one mark
                def cut(t):
                    if set(leaves(t)) == here:
                        return mark
                    return (cut(t[0]), cut(t[1])) if isinstance(t, tuple) else t
                UT, US = reroot(cut(T), mark), reroot(cut(whole(before)), mark)
                ren = {x: i for i, x in enumerate(sorted(leaves(UT)))}
                nu = len(ren)
                st = state_direct(subst(UT, ren), subst(US, ren), nu)
            # sizes of the other arms are arbitrary: use the general functional built from messages
            total = add(total, L_general(Tj, Sj, m, 0, [len(leaves(o)) for o in others], st))
        assert total == R_direct(T, whole(set(range(k))), n), (groups, size)
    print('formula R = sum L_j(U_j): ok for %d pairs, by number of groups %s' % (rounds, sorted(seen.items())))


def L_general(T, S, m, arm, sizes, state):
    """L(U) straight from the definition, any block sizes"""
    x, y, q, a, b = state
    cell = {(1, 1): add(add(x, q, -1), a, -1), (1, -1): q, (1, 0): a, (0, 1): b, (0, 0): add(y, b, -2)}
    others = [i for i in range(m) if i != arm]
    coef = {}                            # by arms that send '*' and by (g, h) up to a common sign
    for f in itertools.product((1, -1, 0), repeat=m - 1):
        for g, h in itertools.product((1, -1, 0), repeat=2):
            msg, msh = [0] * m, [0] * m
            for i, v in zip(others, f):
                msg[i] = msh[i] = v
            msg[arm], msh[arm] = g, h
            t, d = evaluate(T, msg)[1], evaluate(S, msh)[1] - evaluate(T, msh)[1]
            if d:
                key = tuple(v == 0 for v in f), (g, h) if (g, h) in cell else (-g, -h)
                coef[key] = add(coef.get(key, []), [0] * t + [d])
    D = []
    for (stars, c), p in coef.items():
        for star, s in zip(stars, sizes):
            p = mul(p, Y(s) if star else X(s))
        D = add(D, mul(p, cell[c]))
    H = list(itertools.accumulate(D))
    assert not H or H[-1] == 0
    r = [h // 2 for h in H[1:]]
    while r and r[-1] == 0:
        r.pop()
    return r


def random_state():
    """a rooted pair with its state"""
    n = rng.randint(1, 6)
    return state_direct(random_rooted(range(n)), random_rooted(range(n)), n)


def test_functionals(rounds=80):
    for _ in range(rounds):
        m = rng.randint(4, 6)
        T, S = random_rooted(range(m)), random_rooted(range(m))
        arm, sizes, st = rng.randrange(m), [rng.choice((1, 2)) for _ in range(m - 1)], random_state()
        assert L_value(functional(T, S, m, arm, sizes), st) == L_general(T, S, m, arm, sizes, st)
    print('functionals from group.py agree with the definition: ok (%d)' % rounds)


def test_pairs():
    """the list of pairs contains every ordered pair T != S without common cherry up to relabelling"""
    def trees(m):
        out = [(0, 1)]
        for x in range(2, m):
            new = []
            for t in out:
                def ins(t, x):
                    yield (t, x)
                    if isinstance(t, tuple):
                        for a in ins(t[0], x):
                            yield (a, t[1])
                        for a in ins(t[1], x):
                            yield (t[0], a)
                new += list(ins(t, x))
            out = new
        return out                       # rooted trees

    def canon(sT, sS, m):
        return min((sorted(sorted(min([p[i] for i in s], [p[i] for i in range(m) if i not in s], key=lambda q: (
            len(q), sorted(q)))) for s in sT), sorted(sorted(min([p[i] for i in s], [
                p[i] for i in range(m) if i not in s], key=lambda q: (len(q), sorted(q)))) for s in sS))
            for p in itertools.permutations(range(m)))
    for m in (4, 5):
        inner = {frozenset(s for s in splits(t) if len(s) > 1) for t in trees(m)}
        cherry = lambda s: {x for x in s if len(x) == 2} | ({frozenset(range(4)) - x for x in s} if m == 4 else set())
        want = {str(canon(a, b, m)) for a in inner for b in inner if a != b and not cherry(a) & cherry(b)}
        have = {str(canon({s for s in splits(T) if len(s) > 1}, {s for s in splits(S) if len(s) > 1}, m)) for T, S in pairs(m)}
        assert want == have, (m, len(want), len(have))
    # m = 6: number of orbits by Burnside
    m, count = 6, 0
    inner = {frozenset(s for s in splits(t) if len(s) > 1) for t in trees(m)}
    norm = lambda s: min(s, frozenset(range(m)) - s, key=lambda q: (len(q), sorted(q)))
    for p in itertools.permutations(range(m)):
        fix = [t for t in inner if frozenset(norm(frozenset(p[i] for i in s)) for s in t) == t]
        count += sum(1 for a in fix for b in fix if a != b and not {s for s in a & b if len(s) == 2})
    assert count == 720 * len(pairs(6)), (count, len(pairs(6)))
    print('list of pairs: complete for m = 4, 5 (direct) and m = 6 (number of orbits)')


def coefficients(p, e, ks=(1, 2, 3, 5, 8, 13, 21, 34)):
    """k! [w^k] p(z) u^e, exact integers"""
    return [sum(c * U(3 * j + e, k - j) * math.perm(k, j) for j, c in enumerate(p[:k + 1])) for k in ks]


def test_decay(rounds=12):
    """behind a random group whose arms are disturbed, G(m) blocks lead into BALL * TARGET (some coefficients)"""
    worst = 0
    for _ in range(rounds):
        m = rng.randint(3, 6)
        T, S = random_rooted(range(m - 1)), random_rooted(range(m - 1))
        arms = []
        for _ in range(m - 1):                              # an exchange and 0-3 blocks, or a common block
            if rng.random() < .5:
                w = [rng.choice((1, 2)) for _ in range(rng.randint(1, 3))]
                arms.append((apply(word(w), state_direct(((0, 1), 2), ((0, 2), 1), 3)), 3 + sum(w)))
            else:
                d = rng.choice((1, 2))
                arms.append((block(d), d))
        v = apply(op(T, S, 0, [None] + [a for a, _ in arms[1:]]), arms[0][0])
        n = sum(k for _, k in arms)
        for _ in range(G_TABLE[m]):
            d = rng.choice((1, 2, 2, 3))
            v, n = [p[:35] for p in apply(join_block(d), v)], n + d
        for f, g, mj, W, c in BALL:
            big = coefficients(X(n) if mj == 'X' else Y(n), W - n)
            small = coefficients(v['xyqab'.index(f)], W - n)
            worst = max([worst] + [Fraction(g * s, b) * 1024 / c for s, b in zip(small, big)])
    assert worst < TARGET
    print('decay: %d random groups, G(m) blocks later the state lies in BALL * %.1e (claimed: 1/%d)' % (
        rounds, worst, 1 / TARGET))


def test_positive(rounds=60):
    """[z^k] Delta > 0 for n >= 3k+3 for chains of 2 to 5 random groups with small gaps (not covered by the theorem)"""
    cases = 0
    for _ in range(rounds):
        st, n, F = block(1), 1, []
        for _ in range(rng.randint(2, 5)):
            m = rng.randint(4, 6)
            T, S = random_rooted(range(m)), random_rooted(range(m))
            i, o = rng.sample(range(m), 2)
            sizes = [rng.choice((1, 2)) for _ in range(m - 2)]
            parts = [None if a == i else block(sizes.pop()) for a in range(m) if a != o]
            relabel = {a: j for j, a in enumerate(a for a in range(m) if a != o)}
            slot = relabel[i]
            d = sum(len_of(p) for p in parts if p)
            F.append((T, S, m, i, o, parts, st, n, d))
            M = op(subst(reroot(T, o), relabel), subst(reroot(S, o), relabel), slot, parts)
            st, n = apply(M, st), n + d
            for _ in range(rng.randint(0, 3)):
                b = rng.choice((1, 2))
                st, n = apply(join_block(b), st), n + b
        R, N = [], n + 1
        for T, S, m, i, o, parts, s, nu, d in F:
            sz = [len_of(p) for p in parts if p]
            others = [a for a in range(m) if a != i]
            it = iter(sz)
            sizes = [N - nu - d if a == o else next(it) for a in others]
            R = add(R, L_general(T, S, m, i, sizes, s))
        if not R:
            continue
        D = add([0] + [2 * c for c in R], [0, 0] + [2 * c for c in R], -1)
        for k in range(1, (N - 3) // 3 + 1):
            assert k < len(D) and D[k] > 0
            cases += 1
    print('chains of groups with small gaps: [z^k] Delta > 0 in all %d cases with n >= 3k+3' % cases)


def len_of(b):
    return next(d for d in (1, 2) if b == block(d))


def test_controls():
    """a wrong claim must fail: LAMBDA = 1 instead of 1/11"""
    import prove_groups as p
    old, p.LAMBDA = p.LAMBDA, Fraction(1)
    p.TAB.clear()
    bad = p.job(pairs(4)[0] + (4,))[1]
    p.LAMBDA = old
    p.TAB.clear()
    assert bad and not p.job(pairs(4)[0] + (4,))[1]
    print('control: LAMBDA = 1 is rejected (%d of 96 inequalities fail)' % len(bad))


if __name__ == '__main__':
    test_functionals()
    test_pairs()
    test_formula()
    test_controls()
    test_positive()
    test_decay()
