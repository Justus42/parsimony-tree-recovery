"""Merge the four shards of each run: python3 collect.py ergebnisse"""
import glob, re, sys
from collections import defaultdict
d = sys.argv[1]; fam = defaultdict(lambda: [0, 0, 9, ''])
for f in sorted(glob.glob(d+'/fam_*.txt')):
    for l in open(f):
        m = re.match(r'(\S+) n=(\d+) k=(\d+) pairs=(\d+) E<=0: (\d+) min r=(\S+) (.*)', l)
        x = fam[int(m[2]), m[1]]; x[0] += int(m[4]); x[1] += int(m[5])
        if float(m[6]) < x[2]: x[2:] = [float(m[6]), m[7]]
for (n, nm), x in sorted(fam.items()): print(f'fam n={n} {nm}: pairs {x[0]}, E<=0 {x[1]}, min r {x[2]:.5f}  {x[3][:150]}')
prof = defaultdict(lambda: (9, ''))
for f in sorted(glob.glob(d+'/anneal_*.txt')):
    for l in open(f):
        if l.startswith('RESULT'): print(l[:150].rstrip()); n = int(re.search(r'n=(\d+)', l)[1])
        m = re.match(r'  missing splits (\d+): min (\w) (\S+) (.*)', l)
        if m: key = (n, m[2], int(m[1])); prof[key] = min(prof[key], (float(m[3]), m[4]))
for (n, o, m), (v, w) in sorted(prof.items()): print(f'profile n={n} {o} missing={m}: {v:.5f} {w}')
