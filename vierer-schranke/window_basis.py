from flint import fmpq_mat, fmpq, fmpz_poly, fmpz_mat
from functools import lru_cache


@lru_cache(None)
def basis(n, W=4):
    m = n - 8
    inwin = lambda j, i: j >= 0 and i >= 0 and m <= 3 * j + 2 * i <= m + W
    g = [(j, i) for j in range(0, n) for i in range(0, n) if inwin(j, i)]
    # (j,i)=(j,i-1)+2(j+1,i-1): decomposable if both in window
    e = [(j, i) for j, i in g if not (inwin(j, i - 1) and inwin(j + 1, i - 1))]
    d = max(i + j for j, i in e) + 1
    z = fmpz_poly([0, 1])
    y = fmpz_poly([1, 2])
    rows = [[int(c) for c in (z**j * y**i).coeffs()] for j, i in e]
    M = fmpq_mat(d, len(e), [rows[c][r] if r < len(rows[c]) else 0 for r in range(d) for c in range(len(e))])
    return e, d, (M.inv() if d == len(e) else None)


def coords(n, R, W=4):
    e, d, I = basis(n, W)
    R = list(R)
    while R and R[-1] == 0:
        R.pop()
    if len(R) > d:
        return None
    b = fmpq_mat(d, 1, [R[i] if i < len(R) else 0 for i in range(d)])
    c = I * b
    return {e[i]: c[i, 0] for i in range(d)}


if __name__ == "__main__":
    for n in range(4, 40):
        e, d, I = basis(n)
        print(n, len(e), d, sorted(set(3 * j + 2 * i - n + 8 for j, i in e)), e if n < 13 else "")
