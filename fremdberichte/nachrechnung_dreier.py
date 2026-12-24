"""Rechnet das Gegenbeispiel zu Ungleichung (5) aus Dots Bericht "Dreierumbauten ohne Abstand" nach.

Traeger: gleichmaessig verzweigt, 2^L geaenderte Dreier, N = 3 * 2^L. Exakt in ganzen Zahlen, ohne Code von Dot.
(5): p_j * X_{N-2,j-1} >= p_{j-1} * X_{N-2,j}.   Offen: p_j >= p_{j-1} fuer 1 <= j <= (N-3)/3.
Nur die beiden ausgegebenen Abstaende sind gerundet (auf 12 Stellen).
"""
from math import comb


def verdoppeln(s, W):
    """Verknuepft zwei gleiche Teilbaeume. Zustand = (Rand T, Rand S), 1 = {0}, 2 = {1}, 3 = {0,1}."""
    p, q, a, b, c = s
    m = {(1, 1): p, (2, 2): p, (1, 2): q, (2, 1): q, (1, 3): a, (2, 3): a, (3, 1): b, (3, 2): b, (3, 3): c}
    o = {(1, 1): 0, (1, 2): 0, (1, 3): 0, (3, 1): 0, (3, 3): 0}
    K = list(m)
    for i, k in enumerate(K):
        for l in K[i:]:
            t = k[0] & l[0]
            e = 0 if t else 1
            t = t or 3
            u = (k[1] & l[1]) or 3
            if (t, u) in o and m[k] and m[l]:
                o[t, u] += (m[k] * m[l] * (1 if k == l else 2)) << (W * e)
    return o[1, 1], o[1, 2], o[1, 3], o[3, 1], o[3, 3]


def X(n, j):
    return 0 if j < 0 or n - 1 - j < j else comb(n - 1 - j, j) << j


def koeffizienten(v, w, n):
    B = v.to_bytes(w * (n // 2 + 2), "little")
    return [int.from_bytes(B[i * w:(i + 1) * w], "little") for i in range(n // 2 + 1)]


def pruefe(L):
    n = 3 * 2 ** L
    w = (n + 15) // 8          # Bytes je Koeffizient, also kein Uebertrag
    W = 8 * w
    z = 1 << W
    s = (1 + z, 0, z, z, 0)
    for _ in range(L):
        s = verdoppeln(s, W)
    summen = [sum(koeffizienten(v, w, n)) for v in s]
    assert 2 * sum(summen[:4]) + summen[4] == 2 ** n
    P = koeffizienten(s[0], w, n)
    xs = [X(n - 2, j) for j in range(n // 2 + 1)]
    bad = [j for j in range(1, n // 2 + 1) if P[j] * xs[j - 1] < P[j - 1] * xs[j]]
    J = (n - 3) // 3
    a5 = min(P[j] * xs[j - 1] * 10 ** 12 // (P[j - 1] * xs[j]) for j in range(1, J + 1)) / 1e12 - 1
    am = min(P[j] * 10 ** 12 // P[j - 1] for j in range(1, J + 1)) / 1e12 - 1
    mono = all(P[j] >= P[j - 1] for j in range(1, J + 1))
    verstoss = f"{len(bad)} Verstoesse, j = {bad[0]} bis {bad[-1]}" if bad else "kein Verstoss"
    print(f"Dreier {2**L}, N = {n}: (5) {verstoss}; kleinster Abstand zu (5) {a5:.3e}; "
          f"p_j >= p_(j-1): {mono}, kleinster Abstand {am:.3e}, mal N = {am*n:.2f}", flush=True)


for L in range(2, 11):
    pruefe(L)
