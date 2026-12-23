"""Exact check of a cut against the pair flow at level k (sources: weight w_{k-1}, places: weight w_k, steps of at most two leaves).
If W_k(all cells within distance 2 of X) < W_{k-1}(X) for a set X of value cells (t,s), the pair flow does not exist:
one recoloured leaf changes t and s by at most one each, so everything reachable from X in two leaves lies in those cells.
Usage: verify.py T S copies cut|simple [second] [radius=q] [sym]     cut: file with the cells, simple: all cells t <= k-1 < s
radius=q: steps of at most q leaves instead of two; second: use program 2 (compiled to /tmp/second)"""
import subprocess, sys, time
from joint import table, parse, leaves


def wt(kind, t, s, h):                                    # twice the weight
    return 0 if (t <= h) == (s <= h) else abs(2 * s - 2 * h - 1) if kind == 's' else abs(s - t)


def numbers(N, k, X, kind, q):
    m = len(N); Y = {(i + a, j + b) for i, j in X for a in range(-q, q + 1) for b in range(-q, q + 1) if 0 <= i + a < m and 0 <= j + b < m}
    al = [(i, j) for i in range(m) for j in range(m)]
    f = lambda h, Z: sum(N[i][j] * wt(kind, i, j, h) for i, j in Z)
    return f(k - 1, X), f(k, Y), f(k - 1, al), f(k, al), sum((j - k) * N[k][j] for j in range(m)), sum(map(sum, N))


def children(t):
    b = len(leaves(t)); out = []
    def go(t):
        if isinstance(t, int): return t
        p = go(t[0]), go(t[1]); out.append(p); return b + len(out) - 1
    go(t); return ' '.join(f'{x} {y}' for x, y in out)


if __name__ == '__main__':
    T, S, r, cut = parse(sys.argv[1]), parse(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    kind = 'sym' if 'sym' in sys.argv else 's'; rad = next((int(z[7:]) for z in sys.argv if z.startswith('radius=')), 2); b = len(leaves(T)); n = b * r; k = (n - 3) // 3; m = n // 2 + 1; t0 = time.time()
    X = [(i, j) for i in range(k) for j in range(k, m)] if cut == 'simple' else [tuple(map(int, z.split())) for z in open(cut).read().split('\n')[1:] if z]
    name = f'/tmp/cut_{b}_{n}_{kind}_{rad}_{"simple" if cut == "simple" else "set"}.txt'
    open(name, 'w').write(f'{n} {k} {kind}\n' + '\n'.join(f'{i} {j}' for i, j in X) + '\n')
    if 'second' in sys.argv:
        out = subprocess.run(['/tmp/second', str(r), name, str(n // 30 + 2), str(rad)], input=f'{b} {children(T)} {children(S)}', capture_output=True, text=True, check=True).stdout
        M, v = 1, [0] * 6
        for line in out.split('\n'):
            if line:
                p, *z = map(int, line.split()); q = pow(M, -1, p); v = [x + M * ((y - x) * q % p) for x, y in zip(v, z)]; M *= p
        assert M > 4 * n * 2 ** n
        if v[4] > M // 2: v[4] -= M
    else: v = numbers(table(T, S, r)[1], k, X, kind, rad)
    WX, WY, R0, R1, D, tot = v; assert tot == 2 ** n and R1 - R0 == 2 * D
    print(f'{"program 2" if "second" in sys.argv else "program 1"} n={n} k={k} n-3k={n - 3 * k} steps of <= {rad} leaves, weight {kind} cells in X {len(X)}\n  W_(k-1)(X) = {WX}\n  W_k(N(X))  = {WY}\n  ratio {WY * 10**9 // max(WX, 1) / 1e9:.9f} -> {"PAIR FLOW IMPOSSIBLE" if WY < WX else "no violation from this set"}; R_k/R_(k-1) = {R1 * 10**9 // R0 / 1e9:.6f}; D_k = {D} ({time.time() - t0:.0f} s)')
