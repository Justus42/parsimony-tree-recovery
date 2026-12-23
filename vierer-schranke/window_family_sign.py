from blocks import *
from flint import fmpq_series, ctx, fmpq_poly


def Dk(n, r, k, a=0):  # A(T,S;k,a)=[z^k](1+2z)^a 2z(1-z)R
    p = fmpz_poly(r) * 2 * z * (1 - z) * fmpz_poly([1, 2]) ** a
    c = p.coeffs()
    return int(c[k]) if k < len(c) else 0


def F(
    n, r, N
):  # series coefficients in w: [w^j] F = A-type: F=sum R_i w^i u^{3i+8-n}; [w^m]u^e = 2^m * e/(e+3m) * C((e+3m)/2, m)
    def cu(m, e):
        if m == 0:
            return fmpq(1)
        # u=(1+2w u^3)^{1/2}: Lagrange: [w^m]u^e = e/(e+3m) * binom((e+3m)/2,m)*2^m
        x = fmpq(e + 3 * m, 2)
        if e + 3 * m == 0:
            # limit e/(2) * prod_{i=1}^{m-1}(x-i)/m! *2^m
            p = fmpq(e, 2)
        else:
            p = fmpq(e, 2)
        for i in range(1, m):
            p = p * (x - i)
        for i in range(1, m + 1):
            p = p / i
        return p * 2**m

    return [sum((r[i] * cu(m - i, 3 * i + 8 - n) for i in range(min(m, len(r) - 1) + 1)), fmpq(0)) for m in range(N)]


if __name__ == "__main__":
    c = J(leaf(), leaf())
    b = combine([c] * 4, (0, (1, (2, 3))), (0, ((1, 2), 3)))
    while b[0] <= 128:
        b = J(b, b)
        n = b[0]
        r = R(b)
        f = F(n, r, n)
        neg = [i for i, v in enumerate(f) if v < 0]
        d = [
            (k, a)
            for k in range(1, 2 * n // 3)
            for a in range(max(0, -(-(3 * k + 3 - n) // 2)), max(0, -(-(3 * k + 3 - n) // 2)) + 3)
            if Dk(n, r, k, a) <= 0
        ]
        print(
            n,
            "F neg at",
            neg[:10],
            "A<=0 at",
            d[:10],
            "deg",
            len(r),
            "ratio D/count",
            [float(Dk(n, r, k)) / float(r[k - 1]) for k in (n // 3 - 2, n // 3 - 1)],
        )
