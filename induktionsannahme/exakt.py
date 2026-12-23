"""Exact (integer) values of the features at chosen functionals for one pair and cherry.
usage: python3 exakt.py "T" "S" i,j FEATS k[,k...]   (k = number, or inf3 / inf4 for the limits)"""
import sys, subprocess, os
from math import comb
import lesen

T, S, ch, feats, ks = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4].split(','), sys.argv[5].split(',')
n = T.count(',') + 1
fn = f'/tmp/exakt{os.getpid()}.bin'
subprocess.run(['/tmp/zust', 'file', str(n), fn], input=f'{T} {S}\n', text=True, capture_output=True)
d = lesen.read(fn)
F = lesen.features(d)
F['J'] = F['D'] - F['PD']
F['JQ'] = F['DQ'] - F['PQ']
for r in range(len(d['mult'])):
    ex = d['ex'][d['eid'][r]].split()
    if ex[2] != ch or lesen.read(fn)['ex'][d['eid'][r]].split()[0] != ex[0]:
        continue
    # only the order T,S as given: compare T newick with first token after normalisation is not needed; print all
    print(ex)
    for k in ks:
        if k.startswith('inf'):
            c = 7 if k == 'inf3' else 9
            row = [(2 * n - c) * i - 3 * i * i for i in range(F['D'].shape[1])]
            lab = f'k->oo (n+2a=3k+{3 if c == 7 else 4})'
        else:
            k = int(k)
            a = lesen.amin(n, k)
            row = [comb(a, k - i) * 2 ** (k - i) if k >= i else 0 for i in range(F['D'].shape[1])]
            lab = f'k={k}, a={a}'
        vals = {f: sum(int(x) * y for x, y in zip(F[f][r], row)) for f in feats}
        sc = {f: (2 ** (n - 4) if f in ('DQ', 'PQ', 'ZQ', 'JQ', 'QN', 'QA') else 1) for f in feats}
        print('  ', lab, {f: (vals[f] if sc[f] == 1 else f'{vals[f]}/2^{n-4}') for f in feats})
