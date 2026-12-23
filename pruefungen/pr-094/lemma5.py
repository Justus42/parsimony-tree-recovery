"""Lemma 5 (section 4) on extreme states: arms in BALL/22 whose q, a, b are +- the largest multiple of Y_n allowed (or
blocks), random T_v, S_v with 3 to 7 arms.  Bound kappa^(m-1) at weight 2(m-1), exact.  usage: lemma5.py cases"""
import os, random, sys
from multiprocessing import Pool
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'pr-088'))
from own import *
Q = 22 * 1024
CAP = {'q': (63, 37), 'a': (430, 234), 'b': (472, 262)}        # +, - : at weight 2 (smaller than at weight 1)
KAP = Fraction(157, 128)


def rt(m, rnd):
    x = list(range(m))
    while len(x) > 1:
        a = x.pop(rnd.randrange(len(x))); b = x.pop(rnd.randrange(len(x))); x.append((a, b))
    return x[0]


def job(seed):
    rnd = random.Random(seed); m = rnd.choice((3, 3, 4, 4, 5, 5, 6)); arms = []; N = 0; scale = 1; ch = 0
    for i in range(m - 1):
        if ch < 3 and rnd.random() < .7:
            n = rnd.choice((5, 6, 7, 8, 11)); x, y = XY(n); s = {l: rnd.choice((CAP[l][0], -CAP[l][1], 0)) for l in 'qab'}
            q, a, b = [y * s[l] for l in 'qab']; x, y = x * Q, y * Q
            arms.append({(1, 1): x - q - a, (-1, -1): x - q - a, (1, -1): q, (-1, 1): q, (1, 0): a, (-1, 0): a, (0, 1): b, (0, -1): b, (0, 0): y - b * 2})
            scale *= Q; ch += 1
        else:
            n = rnd.choice((1, 2, 3)); arms.append(blk(n))
        N += n
    T, S = rt(m - 1, rnd), rt(m - 1, rnd)
    v = coords(compose(T, S, arms)); X, Y = XY(N); assert v[0] == X * scale and v[1] == Y * scale
    k, W = frac(KAP ** (m - 1)) * scale, 2 * (m - 1)
    return m, all(nn(ladd(lau(M * 1, W - N), lau(f, W - N), g * frac(Fraction(1)) / k)) for f, M in ((v[2], X), (v[3], X), (v[4], Y)) for g in (1, -1))


if __name__ == '__main__':
    with Pool(4) as p: r = p.map(job, range(int(sys.argv[1])), chunksize=4)
    print('lemma 5, by number of arms', {m: sum(x[0] == m for x in r) for m in (3, 4, 5, 6)}, 'violated', sum(not x[1] for x in r))
