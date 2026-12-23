"""H on the n = 13 pair of ../jede-kirsche/BERICHT.md, section 5, item 1: for every leaf i, the leaves x with
   [z^k](1+2z)^a (Delta(T,S) - Delta(T-i,S-i) - 2z Delta(T-ix,S-ix)) >= 0 for all k >= 1, n + 2a >= 3k + 2 (three a each).
usage: python3 nachbar_paar.py"""
from htest import A, dpoly, sub

T = (0, (((((1, ((3, 8), 12)), 2), 7), 5), (4, (((6, 9), 11), 10))))
S = (0, (((((1, ((3, (8, (6, 9))), 12)), 2), 7), 5), (4, (11, 10))))
n = 13; L = n + 2
D = dpoly(T, S, n, L)
for i in range(n):
    D1 = dpoly(*sub(T, S, {i}), n - 1, L); ok = []; first = None
    for x in range(n):
        if x == i: continue
        D2 = dpoly(*sub(T, S, {i, x}), n - 2, L)
        H = [D[k] - D1[k] - 2 * (D2[k - 1] if k else 0) for k in range(L)]
        bad = [(k, a, A(H, k, a)) for k in range(1, n + 1) for a in range(max(0, -(-(3 * k + 2 - n) // 2)), max(0, -(-(3 * k + 2 - n) // 2)) + 3) if A(H, k, a) < 0]
        if not bad: ok.append(x)
        elif (i, x) in ((3, 8), (8, 3)): first = bad[0]
    print('leaf', i, 'good x:', ok, '' if first is None else f'(x = {8 if i == 3 else 3}: first negative k, a, value = {first})')
