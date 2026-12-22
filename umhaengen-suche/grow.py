"""grow.py ANNEAL BEAM FROM.. : beam search from tight pairs (T, S) to larger ones.

Each round inserts one block of size 2 (or 1) at every edge of T and every edge of S and keeps the BEAM pairs with
the smallest gain (see anneal.cpp).  usage: grow.py BINARY BEAM "k:size,k:size,..." < start pairs ("sizes T S")
Every "k:size" is one round: new block size, k (or inf:<x>) used for scoring."""
import subprocess
import sys

if __name__ == "__main__":
    BIN, BEAM, PLAN = sys.argv[1], int(sys.argv[2]), [(x.rsplit(":", 1)[0], int(x.rsplit(":", 1)[1])) for x in sys.argv[3].split(",")]
else:
    BIN = sys.argv[1]


def inserts(t, x):
    """All trees with leaf x added at an edge; t = (0-containing part, rest), its root is no node."""
    a, b = t

    def go(u):
        yield (u, x)
        if not isinstance(u, int):
            for v in go(u[0]):
                yield (v, u[1])
            for v in go(u[1]):
                yield (u[0], v)
    yield ((a, x), b)
    if not isinstance(a, int):
        for v in go(a[0]):
            yield ((v, a[1]), b)
        for v in go(a[1]):
            yield ((a[0], v), b)
    if not isinstance(b, int):
        for v in go(b[0]):
            yield (a, (v, b[1]))
        for v in go(b[1]):
            yield (a, (b[0], v))


def leaves(t):
    return [t] if isinstance(t, int) else leaves(t[0]) + leaves(t[1])


def canon(z, t, s):
    """Invariant of the pair under relabelling (sizes, colour refinement by distances in both trees)."""
    def dist(t):
        d = {}

        def go(u):
            if isinstance(u, int):
                return {u: 0}
            p, q = go(u[0]), go(u[1])
            for a in p:
                for b in q:
                    d[a, b] = d[b, a] = p[a] + q[b] + 2
            return {a: h + 1 for a, h in {**p, **q}.items()}
        p, q = go(t[0]), go(t[1])
        for a in p:
            for b in q:
                d[a, b] = d[b, a] = p[a] + q[b] + 1
        return d
    m = len(z)
    dt, ds = dist(t), dist(s)
    c = [hash((v,)) for v in z]
    for _ in range(4):
        c = [hash((c[i], tuple(sorted((dt[i, j], ds[i, j], c[j]) for j in range(m) if j != i)))) for i in range(m)]
    return tuple(sorted(c))


def score(lines):
    lines = sorted(lines)
    parts = [[] for _ in range(4)]
    prev, w = None, -1
    for l in lines:
        key = l.rsplit(" ", 1)[0]
        if key != prev:
            prev, w = key, (w + 1) % 4
        parts[w].append(l)
    ps = [subprocess.Popen([BIN, "eval"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True) for _ in parts]
    import threading
    out = [None] * 4

    def run(i):
        out[i] = ps[i].communicate("\n".join(parts[i]) + "\n")[0]
    th = [threading.Thread(target=run, args=(i,)) for i in range(4)]
    [x.start() for x in th]
    [x.join() for x in th]
    return sorted((float(l.split()[0]), l) for o in out for l in o.splitlines())


if __name__ == "__main__":
    beam = []
    for l in sys.stdin:
        z, t, s = l.split()[-3:]
        beam.append((tuple(map(int, z.split(","))), eval(t), eval(s)))
    for k, add in PLAN:
        cand = {}
        for z, t, s in beam:
            z2, x = z + (add,), len(z)
            ts, ss = list(inserts(t, x)), list(inserts(s, x))
            for a in ts:
                for b in ss:
                    cand.setdefault(canon(z2, a, b), (z2, a, b))
        lines = [f"{k} {','.join(map(str, z))} {str(a).replace(' ', '')} {str(b).replace(' ', '')}" for z, a, b in cand.values()]
        res = [r for r in score(lines) if r[1].split()[2] == "0"]
        print(f"== k={k} n={sum(z2)} blocks={len(z2)} candidates={len(lines)}", flush=True)
        for g, l in res[:max(5, BEAM)]:
            print(l, flush=True)
        beam = [(tuple(map(int, l.split()[5].split(","))), eval(l.split()[6]), eval(l.split()[7])) for g, l in res[:BEAM]]
