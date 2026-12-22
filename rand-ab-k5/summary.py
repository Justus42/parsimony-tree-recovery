"""summary.py FILE..   condense outputs of full"""
import re
import sys

for f in sys.argv[1:]:
    R = []
    for l in open(f):
        d = {a: int(b) for a, b in re.findall(r"(\w+)=(-?\d+)(?=[ +])", l.split("|")[0])}
        m = re.search(r"descents=(\d+)\+(\d+)", l)
        d["d0"], d["d1"], d["l"] = int(m[1]), int(m[2]), l.strip()
        R.append(d)
    k, n = R[0]["k"], R[0]["n"]
    print(f"{f}: k={k} n={n} trees T={len(R)} descents={sum(r['d0'] for r in R)}+{sum(r['d1'] for r in R)}")
    unit = n / (2 * R[0]["half"])
    for key in ("nni", "spr", "far"):
        v = sorted((r[key], i) for i, r in enumerate(R) if r[key] != -1)
        print(f"  {key}: smallest {v[0][0]} (normalised {v[0][0] * unit:.5f}), next {[x for x, _ in v[1:4]]}; T with value <= 0: {sum(x <= 0 for x, _ in v)}; {R[v[0][1]]['l'].split('|')[1].strip()}")
    r = min((min(x['spr'], x['far']) / x['nni'], i) for i, x in enumerate(R) if x['nni'] > 0 and x['far'] != -1)
    print(f"  smallest ratio non-neighbour / best neighbour of the same T: {r[0]:.4f}   traps (claim D): {sum(x['traps'] for x in R)}")
