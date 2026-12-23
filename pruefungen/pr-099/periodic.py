"""Very long pairs: the same link, or the same two or three links in turn, repeated without end. e tends to the ratio
(E per period) / (H per period) in the stationary state. Also e for finite repetitions. Own model, floating point."""
import itertools
import numpy as np
from hunt import all_links
from links import Table, start

Z, info, q, reb = all_links(4)
M, E, H = Z[:, :100].reshape(-1, 10, 10), Z[:, 100:130].reshape(-1, 3, 10), Z[:, 130:].reshape(-1, 3, 10)
trees = {w: Table(w).trees for w in range(1, 5)}
# weight of the message of a very large right block: f(inf) from f(d) = 3/4 f(d-2) + 1/4 f(d-3),
# invariant 4 f(d) + 4 f(d-1) + f(d-2) = const, so f(inf) = (4 f(3) + 4 f(2) + f(1)) / 9
wt = np.array([1, 4, 4]) / 9
Ei, Hi = np.einsum("d,ldi->li", wt, E), np.einsum("d,ldi->li", wt, H)


def limit(seqs, rounds=60):
    seqs = np.array(seqs)
    x = np.tile(start(1) / 2.0, (len(seqs), 1))
    for _ in range(rounds):
        e = h = 0
        for c in seqs.T:
            e, h = e + (Ei[c] * x).sum(1), h + (Hi[c] * x).sum(1)
            x = np.einsum("lab,lb->la", M[c], x)
    return np.where(h > 1e-12, e / np.maximum(h, 1e-300), np.inf), e, h


one, e, h = limit(np.arange(len(Z))[:, None])
o = np.argsort(one)
print("period 1, all %d links: smallest limits of e: %s" % (len(Z), one[o[:5]].round(4)))
print("   smallest contribution to E per link in the limit: %.6f" % e[reb == 1].min())
for k in o[:2]:
    w, a, b, sizes, _ = info[k]
    print("   limit %.6f: T %s, S %s, sizes %s" % (one[k], trees[w][a], trees[w][b], sizes))
top = list(o[:120]) + list(np.flatnonzero(reb == 0))
rng = np.random.default_rng(1)
other = rng.choice(len(Z), 400, replace=False)
S2 = list(itertools.product(top, top)) + list(itertools.product(top, other))
two, _, _ = limit(S2, 30)
k = int(two.argmin())
print("period 2, %d pairs: smallest limit %.6f" % (len(S2), two[k]), [info[j] for j in S2[k]])
best = [S2[i] for i in np.argsort(two)[:150]]
S3 = [p + (c,) for p in best for c in list(top) + list(other)]
thr, _, _ = limit(S3, 25)
k = int(thr.argmin())
print("period 3, %d triples: smallest limit %.6f" % (len(S3), thr[k]), [info[j] for j in S3[k]])
