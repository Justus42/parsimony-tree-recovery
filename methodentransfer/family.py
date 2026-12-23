"""One leaf moved from one end of a caterpillar to the other: exact r by a recursion, any n. Usage: python3 family.py"""


def join(a, b):
    s = a + b
    return (s > 0) - (s < 0), int(a * b == -1)


def add(a, b):
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(max(len(a), len(b)))]


def r_moved_leaf(n):
    # state: colour of the moved leaf, message in T, message in S -> counts by t, sum of s - t by t
    state = {}

    def put(d, key, cost, count, diff):
        old = d.get(key, ([], []))
        d[key] = add(old[0], [0] * cost + count), add(old[1], [0] * cost + diff)

    for b in (1, -1):
        for m in (1, -1):
            t, c = join(b, m)
            put(state, (b, t, m), c, [1], [-c])
    for _ in range(n - 2):
        new = {}
        for (b, t, s), (count, diff) in state.items():
            for m in (1, -1):
                t2, ct = join(t, m)
                s2, cs = join(s, m)
                put(new, (b, t2, s2), ct, count, add(diff, [(cs - ct) * v for v in count]))
        state = new
    total = []
    for (b, t, s), (count, diff) in state.items():
        total = add(total, add(diff, [join(s, b)[1] * v for v in count]))
    r, acc = [], 0
    for v in total[1:]:
        acc += v
        r.append(acc // 2)
    assert acc == 0
    return r


if __name__ == "__main__":
    for n in range(9, 81):  # the three closed formulas and the conjecture inside n >= 3k + 3
        r = r_moved_leaf(n)
        assert r[0] == n - 3 and r[1] == (n - 3) * (n - 5) and 3 * r[2] == 2 * n**3 - 33 * n**2 + 178 * n - 315
    print("n, r_1/r_0, 2 r_0 r_2 / r_1^2 (above 1: no binomial order works), largest r_(j-1) r_(j+1) / r_j^2")
    for n in (9, 12, 15, 17, 18, 20, 30, 60, 120, 240):
        r = r_moved_leaf(n)
        assert r[0] == n - 3 and r[1] == (n - 3) * (n - 5) and 3 * r[2] == 2 * n**3 - 33 * n**2 + 178 * n - 315
        lc = max(r[j - 1] * r[j + 1] / r[j] ** 2 for j in range(1, len(r) - 1) if r[j])
        J = (n - 6) // 3
        assert all(a < b for a, b in zip([0] + r, r[: J + 1]))
        print(n, r[1] / r[0], round(2 * r[0] * r[2] / r[1] ** 2, 4), round(lc, 4))
