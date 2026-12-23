"""Finite certificate for all n: v(p) = min of a*t - b*n over rooted pieces with profile p (Bellman iteration on a finite set).
Only 'alive' profiles are kept, i.e. pieces that still fit into some tree without a raising change of <= r leaves.
If the iteration converges, every tree and colouring without such a change has a*t - b*n >= the printed value."""
from localmax import combine, close


def profiles(r):
    P = {(c,) + tuple((0, (1, 2)) for _ in range(r)) for c in (1, 2)}
    T = {}
    while True:
        new = set()
        for p in P:
            for q in P:
                if (p, q) not in T:
                    T[p, q] = combine(p, q, r)
                    if T[p, q][0] is not None: new.add(T[p, q][0])
        if new <= P: break
        P |= new
    alive = {p for p in P if any(close(p, q, r) is not None for q in P)}
    while True:
        more = {p for p in P - alive if any(T[p, q][0] in alive for q in P)}
        if not more: break
        alive |= more
    # a partner must itself be usable; iterate until stable
    while True:
        keep = {p for p in alive if any(close(p, q, r) is not None or T[p, q][0] in alive for q in alive)}
        if keep == alive: return P, alive, T
        alive = keep


def certify(r, a, b, data):
    P, L, T = data
    v = {(c,) + tuple((0, (1, 2)) for _ in range(r)): -b for c in (1, 2)}
    for it in range(400):
        new, items = dict(v), list(v.items())
        for p, x in items:
            for q, y in items:
                c, d = T[p, q]
                if c in L and new.get(c, 10**9) > x + y + a * d: new[c] = x + y + a * d
        if new == v:
            assert all(v[T[p, q][0]] <= v[p] + v[q] + a * T[p, q][1] for p in v for q in v if T[p, q][0] in L)
            fin = [x + y + a * close(p, q, r) for p, x in v.items() for q, y in v.items() if close(p, q, r) is not None]
            return f'converged after {it} rounds: {a}t - {b}n >= {min(fin)} for all n >= 2'
        if min(new.values()) < -100 * b: return 'diverges'
        v = new
    return 'undecided'


if __name__ == '__main__':
    for r, tests in ((1, ((4, 1), (39, 10))), (2, ((3, 1), (29, 10))), (3, ((8, 3), (13, 5))), (4, ((5, 2), (12, 5), (7, 3)))):
        data = profiles(r)
        print(f'r={r}: {len(data[0])} profiles, {len(data[1])} alive')
        for a, b in tests:
            print(f'   {a}t - {b}n:', certify(r, a, b, data), flush=True)
