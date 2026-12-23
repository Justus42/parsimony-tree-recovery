"""Closest pairs (per number of missing splits) -> 'n k T S' lines for menger/report. python3 recount.py n [max]"""
import glob, re, sys
n = int(sys.argv[1]); k = (n-2)//3 if n % 3 == 2 else (n-3)//3; best = {}
for f in glob.glob('ergebnisse/anneal*_%d_*.txt' % n):
    for l in open(f):
        m = re.match(r'  missing splits (\d+): min (\w) (\S+) E=(-?\d+) (\S+) (\S+)', l)
        if m:
            key = (m[2], int(m[1])); v = (float(m[3]), m[4], m[5], m[6]); best[key] = min(best.get(key, v), v)
seen = set()
for key in sorted(best):
    if len(sys.argv) > 2 and key[1] > int(sys.argv[2]): continue
    p = best[key][2:]
    if p not in seen: seen.add(p); print(n, k, *p)
