"""Pairs with the same small rearrangement at every end of a common balanced tree (versuche/m-stern.md, section 1), n = 3k+3."""


def ends(kind, count):
    T, S, m = [], [], 0
    for _ in range(count):
        if kind == 1:
            a, b, c = range(m, m + 3)
            T.append(((a, b), c))
            S.append(((a, c), b))
            m += 3
        else:
            a, b, c, d = range(m, m + 4)
            T.append((a, (b, (c, d))))
            S.append((a, ((b, c), d)))
            m += 4
    return T, S, m


def balanced(q):
    while len(q) > 2:
        q = [(q[i], q[i + 1]) if i + 1 < len(q) else q[i] for i in range(0, len(q), 2)]
    return tuple(q)


for kind, count in ((1, 2), (1, 4), (1, 8), (1, 16), (2, 3), (2, 6), (2, 12)):
    T, S, m = ends(kind, count)
    k = (2 * m - 3) // 3
    if 3 * k + 3 != 2 * m or m > 60:
        continue
    print(k, ",".join(["2"] * m), str(balanced(T)).replace(" ", ""), str(balanced(S)).replace(" ", ""))
