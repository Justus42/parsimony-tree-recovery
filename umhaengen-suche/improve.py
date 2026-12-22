"""improve.py BINARY SECONDS SEED < pairs ("k sizes T S")   local search over pairs (T, S) and sizes

One step tries all regraftings of S, all regraftings of T and all size changes (n fixed; in the limit sizes
1..6 are free and exactly one block stays infinite) and keeps the BEAM smallest gains; stops when nothing improves."""
import sys
import time
from grow import canon, score
from improve_adj import adj, nested

BEAM = 6


def regraft(t):
    e = adj(t)
    for p in [v for v in e if not isinstance(v, int)]:
        for v in list(e[p]):
            a, b = e[p] - {v}
            f = {x: set(y) for x, y in e.items()}
            f[p] = {v}
            f[a].discard(p); f[b].discard(p); f[a].add(b); f[b].add(a)
            seen, todo = set(), [a]
            while todo:
                x = todo.pop()
                if x in seen:
                    continue
                seen.add(x)
                todo += f[x]
            for x in seen:
                for y in f[x]:
                    if str(x) < str(y) and {x, y} != {a, b}:
                        g = {q: set(r) for q, r in f.items()}
                        g[x].discard(y); g[y].discard(x); g[x].add(p); g[y].add(p); g[p] |= {x, y}
                        yield nested(g)


def resized(z, lim):
    m = len(z)
    if lim:
        for i in range(m):
            if z[i]:
                for x in (z[i] - 1, z[i] + 1, z[i] + 2):
                    if 1 <= x <= 6 and x != z[i]:
                        yield z[:i] + (x,) + z[i + 1:]
        for i in range(m):
            for j in range(m):
                if z[i] == 0 and z[j]:
                    w = list(z); w[i], w[j] = w[j], w[i]
                    yield tuple(w)
    else:
        for i in range(m):
            for j in range(m):
                if i != j and z[i] > 1:
                    w = list(z); w[i] -= 1; w[j] += 1
                    yield tuple(w)


if __name__ == "__main__":
    end = time.time() + float(sys.argv[2])
    import grow
    for line in sys.stdin:
        k, z, t, s = line.split()
        z, t, s = tuple(map(int, z.split(","))), eval(t), eval(s)
        beam, best, seen = [(9.0, z, t, s)], 9.0, set()
        text = lambda z, t, s: f"{k} {','.join(map(str, z))} {str(t).replace(' ', '')} {str(s).replace(' ', '')}"
        while time.time() < end:
            cand = {}
            for _, z, t, s in beam:
                for c in [(z, t, s)] + [(z, x, s) for x in regraft(t)] + [(z, t, x) for x in regraft(s)] + [(y, t, s) for y in resized(z, k[0] == "i")]:
                    key = canon(*c)
                    if key not in seen:
                        seen.add(key)
                        cand[key] = c
            if not cand:
                break
            res = [r for r in score([text(*c) for c in cand.values()]) if r[1].split()[2] == "0"]
            if not res or res[0][0] >= best - 1e-7 and best < 9:
                break
            beam = [(g, tuple(map(int, l.split()[5].split(","))), eval(l.split()[6]), eval(l.split()[7])) for g, l in res[:BEAM]]
            best = min(best, res[0][0]); top = res[0][1]
            print("  step", len(cand), top[:60], flush=True)
        print("BEST", top, flush=True)
