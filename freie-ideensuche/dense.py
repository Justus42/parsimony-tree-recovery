"""Fastest test against BV+ (BERICHT.md, section 6): pairs with several sites that look like four cherries, n = 3k + 2.

A site is (((K1,K2),K3),K4) in T and (((K1,K3),K2),K4) in S with four cherries K1..K4.
Run: python3 dense.py [26]      (n = 26 needs about 6 GB and half a minute)"""
import sys

from ptools import bv_quotients, leaves, profile


def site(o, swap):
    K = [(o + 2 * i, o + 2 * i + 1) for i in range(4)]
    return (((K[0], K[2]), K[1]), K[3]) if swap else (((K[0], K[1]), K[2]), K[3])


def run(name, T, S):
    n = max(leaves(T)) + 1
    assert sorted(leaves(T)) == sorted(leaves(S)) == list(range(n))
    h = profile(T, S, n)
    q = bv_quotients(h, n)
    assert all(v >= 1 for _, v in q), "BV+ VIOLATED"
    print("%-28s n=%d  quotients %s" % (name, n, [(j, round(float(v), 4)) for j, v in q]))


if __name__ == "__main__":
    # positive control: one site alone is four cherries, n = 8, and must violate the extended step
    h = profile(site(0, 0), site(0, 1), 8)
    assert h[:3] == [0, 2, 0] and bv_quotients(h, 8)[0][1] == 0
    print("positive control passed: one bare site (n = 8) violates the extended step")
    run("two sites, one leaf", ((site(0, 0), 16), site(8, 0)), ((site(0, 1), 16), site(8, 1)))
    run("two sites, two cherries", ((site(0, 0), (16, 17)), (site(8, 0), (18, 19))), ((site(0, 1), (16, 17)), (site(8, 1), (18, 19))))
    run("two sites, chain of four", ((((site(0, 0), 16), 17), site(8, 0)), (18, 19)), ((((site(0, 1), 16), 17), site(8, 1)), (18, 19)))
    run("two sites, seven leaves", ((site(0, 0), ((16, 17), (18, 19))), (site(8, 0), ((20, 21), 22))),
        ((site(0, 1), ((16, 17), (18, 19))), (site(8, 1), ((20, 21), 22))))
    if "26" in sys.argv:
        run("three sites, one cherry", ((site(0, 0), (24, 25)), (site(8, 0), site(16, 0))), ((site(0, 1), (24, 25)), (site(8, 1), site(16, 1))))
