"""Independent checks of merge_check.py: the function F against direct counting of all characters, and a negative control."""
import itertools
import random

import merge_check as mc


def attach(tree, sizes, shape):
    """replace block i by a rooted tree with sizes[i] leaves; leaves are numbered consecutively"""
    first = [sum(sizes[:i]) for i in range(len(sizes))]

    def block(i):
        ls = list(range(first[i], first[i] + sizes[i]))
        rng = random.Random(shape * 100 + i)
        while len(ls) > 1:
            a = ls.pop(rng.randrange(len(ls)))
            b = ls.pop(rng.randrange(len(ls)))
            ls.append((a, b))
        return ls[0]

    def rec(u):
        return block(u) if isinstance(u, int) else (rec(u[0]), rec(u[1]))
    return rec(tree)


def value(F, f, t):
    for i in range(f):
        F = mc.fix(mc.shifted(F, f - i, 0, t[i]), f - i, 0)
    return F[0]


def main():
    random.seed(1)
    lines = [l for m in (4, 5, 6) for l in open("pairs_4.txt" if m == 4 else f"../sieben-bloecke/pairs_{m}.txt").read().splitlines()]
    done = 0
    for trial in range(60):
        line = random.choice(lines)
        T, S = mc.parse(line)
        m = max(map(int, line.replace("|", " ").split())) + 1
        t = [0] * m
        for _ in range(random.randint(0, 10 - m)):
            t[random.randrange(m)] += 1
        sizes = [x + 1 for x in t]
        TT, SS = attach(T, sizes, trial), attach(S, sizes, trial)
        direct = ()
        for x in itertools.product((1, 2), repeat=sum(sizes)):
            a, b = mc.cost(TT, x), mc.cost(SS, x)
            direct = mc.add(direct, (b - a,), 1, a)
        F = mc.start(T, S, m)
        assert value(F, m, t) == direct
        done += 1
        # merging identity at random places
        r = random.randint(1, 2)
        u = [random.randint(0, 5) for _ in range(m)]
        G = mc.merge(F, m, r)
        left = value(F, m, [u[0] + 2 * r, u[1] + 2 * r] + u[2:])
        right = mc.add(value(G, m - 1, u[2:] + [u[0] + u[1]]), value(F, m, u), 4 ** r, 2 * r)
        assert left == right
    print(done, "random pairs: F agrees with direct counting (n <= 10), merging identity holds")
    # one-variable test against plain evaluation
    ok = bad = 0
    for _ in range(300):
        I, n0 = random.randint(1, 5), random.randint(3, 14)
        f0, f1 = (tuple(random.randint(-3, 12) for _ in range(I)) for _ in range(2))
        res = mc.one(f0, f1, n0)
        plain = all(mc.coefficient(f0, f1, t, k) > 0 for k in range(1, 60) for t in range(max(0, 3 * k + 3 - n0), max(0, 3 * k + 3 - n0) + 12)
                    if n0 + t >= 3 * k + 3) and min(f0[0], f1[0]) >= 0
        assert plain or not res
        ok += res
        bad += plain and not res
    print(f"one-variable test: {ok} of 300 random functions proved, none of them wrong for k < 60, {bad} undecided")
    # below the range the claim is false (last column: a value <= 0 found by direct evaluation), so it must not be proved
    for m, name, off in ((4, "pairs_4.txt", 2), (5, "../sieben-bloecke/pairs_5.txt", 1)):
        for line in open(name).read().splitlines():
            T, S = mc.parse(line)
            F = mc.start(T, S, m)
            low = min(least(F, m, 3 * k + off - m, k) for k in range(1, 7) if 3 * k + off >= m)
            proved = mc.claim(F, m, m + 3 - off)
            assert low <= 0 and not proved
            print(f"negative control n >= 3k + {off}, m = {m}: not proved, as it must be; least value found {low}")


def least(F, m, N, k):
    """smallest [z^k] over all sizes with sum(t) = N"""
    out = []
    for c in itertools.combinations(range(N + m - 1), m - 1):
        t = [b - a - 1 for a, b in zip((-1,) + c, c + (N + m - 1,))]
        p = value(F, m, t)
        out.append(p[k] if k < len(p) else 0)
    return min(out)

if __name__ == "__main__":
    main()
