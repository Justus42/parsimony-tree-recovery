#!/usr/bin/env python3
"""
Exakte Ganzzahl- und Rationalzahl-Gegenkontrolle zu Schritt 3:
1. Selbsttest der Fitch-Parsimony-Berechnung gegen Vollenumeration aller
   internen Knotenfärbungen (n = 4, 6).
2. Nachrechnung der Schärfe von J★ bei n = 8, k = 2, a = 0 (n + 2a = 3k + 2).
3. Unabhängige exakte Nachrechnung der Widerlegung von Idee 1
   ([w^k](u^{5-n} Q_diff(z(w))) >= 0  <=>  J(i,j): F(T,S) - F(T-ij,S-ij) >=_w 0)
   am n = 15-Paar aus gemeinsame-kirsche/BERICHT.md (Kirsche {10, 11}),
   inklusive exakter Kontrolle der Cauchy-/Jacobi-Identität und der J★-Werte.
"""

from fractions import Fraction
import re


def parse_tree(s: str):
    """Parst einen geklammerten Binärbaum wie '((0,1),(2,3))' in verschachtelte Tupel."""
    tokens = re.findall(r"\(|\)|,|\d+", s)
    pos = 0

    def parse_node():
        nonlocal pos
        if tokens[pos] == "(":
            pos += 1
            left = parse_node()
            assert tokens[pos] == ","
            pos += 1
            right = parse_node()
            assert tokens[pos] == ")"
            pos += 1
            return (left, right)
        else:
            val = int(tokens[pos])
            pos += 1
            return val

    tree = parse_node()
    assert pos == len(tokens)
    return tree


def collect_leaves(node):
    if isinstance(node, int):
        return [node]
    return collect_leaves(node[0]) + collect_leaves(node[1])


def delete_leaves(node, drop_set):
    """Entfernt Blätter aus drop_set und unterdrückt Grad-2-Knoten."""
    if isinstance(node, int):
        return None if node in drop_set else node
    L = delete_leaves(node[0], drop_set)
    R = delete_leaves(node[1], drop_set)
    if L is None:
        return R
    if R is None:
        return L
    return (L, R)


def compile_tree(node, leaf_to_idx):
    """Kompiliert den Baum in eine Postorder-Liste von (left_id, right_id) für schnelles Fitch."""
    n_leaves = len(leaf_to_idx)
    ops = []

    def rec(u):
        if isinstance(u, int):
            return leaf_to_idx[u]
        l_id = rec(u[0])
        r_id = rec(u[1])
        my_id = n_leaves + len(ops)
        ops.append((l_id, r_id))
        return my_id

    root_id = rec(node)
    return ops, root_id


def fitch_score(ops, leaf_bits, n_leaves):
    """
    Exakter Fitch-Algorithmus auf einem gewurzelten Binärbaum (= ungewurzelte Parsimony-Länge).
    Bitmasken: 1 = {0}, 2 = {1}, 3 = {0, 1}.
    """
    states = [0] * (n_leaves + len(ops))
    for idx in range(n_leaves):
        states[idx] = 2 if ((leaf_bits >> idx) & 1) else 1
    score = 0
    for k, (l_id, r_id) in enumerate(ops):
        inter = states[l_id] & states[r_id]
        if inter:
            states[n_leaves + k] = inter
        else:
            states[n_leaves + k] = states[l_id] | states[r_id]
            score += 1
    return score


def brute_force_parsimony(tree, leaf_to_idx, leaf_bits):
    """Unabhängige Referenz: Minimum über alle Färbungen der inneren Knoten."""
    edges = []
    n_leaves = len(leaf_to_idx)
    next_id = n_leaves

    def build(u):
        nonlocal next_id
        if isinstance(u, int):
            return leaf_to_idx[u]
        my_id = next_id
        next_id += 1
        l_id = build(u[0])
        r_id = build(u[1])
        edges.append((my_id, l_id))
        edges.append((my_id, r_id))
        return my_id

    build(tree)
    n_internal = next_id - n_leaves
    best = len(edges) + 1
    for mask in range(1 << n_internal):
        colors = [((leaf_bits >> i) & 1) for i in range(n_leaves)] + [
            ((mask >> j) & 1) for j in range(n_internal)
        ]
        cost = sum(1 for a, b in edges if colors[a] != colors[b])
        if cost < best:
            best = cost
    return best


def compute_delta(tree_T, tree_S):
    """
    Berechnet Δ(T, S) = Σ_x z^{l(x, T)} (l(x, S) - l(x, T)) exakt als Liste von Ganzzahlen
    [D_0, D_1, ...]. Nutzt globale Farbsymmetrie x <-> 1-x (x_0 = 0, Faktor 2).
    """
    leaves_T = sorted(collect_leaves(tree_T))
    leaves_S = sorted(collect_leaves(tree_S))
    assert leaves_T == leaves_S
    n = len(leaves_T)
    leaf_to_idx = {leaf: i for i, leaf in enumerate(leaves_T)}
    ops_T, _ = compile_tree(tree_T, leaf_to_idx)
    ops_S, _ = compile_tree(tree_S, leaf_to_idx)

    max_k = n // 2 + 1
    D = [0] * (max_k + 1)
    # Fixiere Bit 0 auf 0 und verdopple (exakte globale Farbsymmetrie)
    for half_bits in range(1 << (n - 1)):
        bits = half_bits << 1
        lt = fitch_score(ops_T, bits, n)
        ls = fitch_score(ops_S, bits, n)
        D[lt] += 2 * (ls - lt)
    while len(D) > 1 and D[-1] == 0:
        D.pop()
    return D


def poly_mul(p, q):
    res = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                if b:
                    res[i + j] += a * b
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def poly_sub(p, q):
    m = max(len(p), len(q))
    res = [(p[i] if i < len(p) else 0) - (q[i] if i < len(q) else 0) for i in range(m)]
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def divide_by_1_minus_z(p):
    """Exakte Polynomdivision p(z) / (1 - z) mit Restprüfung."""
    q = []
    acc = 0
    for c in p[:-1]:
        acc += c
        q.append(acc)
    assert acc + p[-1] == 0, f"Nicht durch (1-z) teilbar! Summe = {acc + p[-1]}"
    while len(q) > 1 and q[-1] == 0:
        q.pop()
    return q


def lagrange_u_power_in_w(r: int, max_m: int):
    """
    Exakte Koeffizienten [w^m] u^r für 0 <= m <= max_m mit u^2 = 1 + 2z, z = w u^3.
    Nach Lagrange-Bürmann:
      [w^0] u^r = 1
      [w^m] u^r = (r / m) * 2^{m-1} * binom((3m + r)/2 - 1, m - 1)  für m >= 1.
    """
    coeffs = [Fraction(1)]
    for m in range(1, max_m + 1):
        # binom(alpha, m - 1) exakt in Fraction
        alpha = Fraction(3 * m + r, 2) - 1
        binom_val = Fraction(1)
        for j in range(m - 1):
            binom_val *= (alpha - j) / (j + 1)
        coeffs.append(Fraction(r, m) * (2 ** (m - 1)) * binom_val)
    return coeffs


def series_mul(a, b, max_deg):
    res = [Fraction(0)] * (max_deg + 1)
    for i in range(min(len(a), max_deg + 1)):
        if a[i]:
            for j in range(min(len(b), max_deg + 1 - i)):
                if b[j]:
                    res[i + j] += a[i] * b[j]
    return res


def expand_u_pow_times_poly_in_w(poly_z, u_exp: int, max_w: int):
    """
    Berechnet exakt die w-Reihe von u^{u_exp} * poly_z(z(w)) bis Grad max_w,
    wobei z = w u^3, also z^j * u^{u_exp} = w^j * u^{u_exp + 3j}.
    """
    res = [Fraction(0)] * (max_w + 1)
    for j, c in enumerate(poly_z):
        if c == 0 or j > max_w:
            continue
        u_ser = lagrange_u_power_in_w(u_exp + 3 * j, max_w - j)
        for m, val in enumerate(u_ser):
            res[j + m] += c * val
    return res


def main():
    print("=== 1. Selbsttest Fitch vs. Vollenumeration (n = 4, 6) ===")
    for name, s in [
        ("n=4", "((0,1),(2,3))"),
        ("n=6", "(((0,1),2),(3,(4,5)))"),
    ]:
        t = parse_tree(s)
        leaves = sorted(collect_leaves(t))
        idx = {lf: i for i, lf in enumerate(leaves)}
        ops, _ = compile_tree(t, idx)
        for bits in range(1 << len(leaves)):
            f = fitch_score(ops, bits, len(leaves))
            b = brute_force_parsimony(t, idx, bits)
            assert f == b, f"Mismatch on {name}, bits={bits}: {f} != {b}"
        print(f"  {name}: alle {1 << len(leaves)} Färbungen exakt übereinstimmend.")

    print("\n=== 2. Schärfe von J★ bei n = 8, k = 2, a = 0 (n + 2a = 3k + 2) ===")
    T8 = parse_tree("(((0,1),(2,3)),((4,5),(6,7)))")
    S8 = parse_tree("(((0,1),(4,5)),((2,3),(6,7)))")
    T8o = delete_leaves(T8, {0, 1})
    S8o = delete_leaves(S8, {0, 1})
    D8 = compute_delta(T8, S8)
    D8o = compute_delta(T8o, S8o)
    diff8 = poly_sub(D8, poly_mul([1, 2], D8o))
    Q8_diff = divide_by_1_minus_z(diff8)
    w_ser8 = expand_u_pow_times_poly_in_w(Q8_diff, 5 - 8, 6)
    print(f"  Delta(T8, S8)    = {D8}")
    print(f"  Delta(T8°, S8°)  = {D8o}")
    print(f"  Delta_diff(z)    = {diff8}")
    print(f"  Q_diff(z)        = {Q8_diff}")
    print(f"  [z^2] Delta_diff = {diff8[2]}  (< 0 => J★ bei n+2a=3k+2 widerlegt!)")
    print(f"  u^(5-8) Q_diff in w (Grad 0..5): {[str(x) for x in w_ser8[:6]]}")
    # Kontrolle Cauchy-Identität bei k=2, a=0: u^{-1} * (u^{-3} Q_diff)
    u_m1 = lagrange_u_power_in_w(-1, 6)
    check8 = series_mul(u_m1, w_ser8, 6)[2]
    assert check8 == diff8[2]
    print(f"  Cauchy-Kontrolle [w^2](u^-1 * u^-3 Q_diff) = {check8} == {diff8[2]}")

    print("\n=== 3. Exakte Nachrechnung des n = 15-Gegenbeispiels zu Idee 1 (J(i,j)) ===")
    T15_str = "(0,(3,((5,13),(((6,(9,(((((11,10),7),12),8),4))),1),(14,2)))))"
    S15_str = "(0,(3,(((2,14),(12,(8,((9,(6,1)),4)))),(7,((11,10),(5,13))))))"
    T15 = parse_tree(T15_str)
    S15 = parse_tree(S15_str)
    cherry = {10, 11}
    T15o = delete_leaves(T15, cherry)
    S15o = delete_leaves(S15, cherry)

    D15 = compute_delta(T15, S15)
    D15o = compute_delta(T15o, S15o)
    Q15 = divide_by_1_minus_z(D15)
    Q15o = divide_by_1_minus_z(D15o)
    diff15 = poly_sub(D15, poly_mul([1, 2], D15o))
    Q15_diff = divide_by_1_minus_z(diff15)

    assert all(c >= 0 for c in Q15), "Q(T15, S15) nicht nichtnegativ!"
    assert all(c >= 0 for c in Q15o), "Q(T15°, S15°) nicht nichtnegativ!"

    print(f"  Delta(T15, S15)   = {D15}")
    print(f"  Delta(T15°, S15°) = {D15o}")
    print(f"  Q(T15, S15)       = {Q15}")
    print(f"  Q(T15°, S15°)     = {Q15o}")
    print(f"  Q_diff(z)         = {Q15_diff}")

    # w-Reihe von u^{5-15} Q_diff(z(w)) = 2w (F(T,S) - F(T°,S°))
    max_w = 8
    w_ser15 = expand_u_pow_times_poly_in_w(Q15_diff, 5 - 15, max_w)
    F_diff_w = [w_ser15[m] / 2 for m in range(1, max_w + 1)]
    print(f"  u^(5-15) Q_diff(z(w)) [w^0..w^6] = {[str(x) for x in w_ser15[:7]]}")
    print(f"  F(T,S) - F(T°,S°)     [w^0..w^5] = {[str(x) for x in F_diff_w[:6]]}")
    assert F_diff_w[0] == Fraction(7)
    assert F_diff_w[1] == Fraction(-1)
    assert F_diff_w[2] == Fraction(147, 2)
    assert F_diff_w[3] == Fraction(172)
    print("  => BESTÄTIGT: [w^2](u^{-10} Q_diff) = -2 < 0 (entspricht [w^1](F - F°) = -1).")
    print("     Damit ist Idee 1 (w-Nichtnegativität von u^{5-n} Q_diff für jede Kirsche) exakt widerlegt.")

    print("\n=== 4. Exakte Kontrolle der Cauchy-Identität und von J★ am selben n = 15-Paar ===")
    # Prüfe [z^k](1+2z)^a Delta_diff == [w^k](u^{15+2a-3k-3} * u^{-10} Q_diff)
    for k in range(1, 7):
        # kleinstes a >= 0 mit 15 + 2a >= 3k + 3
        a_min = max(0, (3 * k + 3 - 15 + 1) // 2)
        p_a = [1]
        for _ in range(a_min):
            p_a = poly_mul(p_a, [1, 2])
        lhs_poly = poly_mul(p_a, diff15)
        lhs = lhs_poly[k] if k < len(lhs_poly) else 0

        e = 15 + 2 * a_min - 3 * k - 3
        u_e = lagrange_u_power_in_w(e, k)
        rhs = series_mul(u_e, w_ser15, k)[k]
        assert rhs == Fraction(lhs), f"Cauchy-Identität verletzt bei k={k}, a={a_min}: {rhs} != {lhs}"
        print(f"  k={k}, a={a_min} (e=15+2a-3k-3={e}): [z^k](1+2z)^a Delta_diff = {lhs} == Cauchy-RHS {rhs} (>= 0)")


if __name__ == "__main__":
    main()
