"""Per pair (both orders) from a state file of zust's file mode: J* step and JQ for every cherry and the best cherry.
usage: python3 paare.py state.bin"""
import sys
import numpy as np
import ana, lesen

np.seterr(divide='ignore', invalid='ignore')
fn = sys.argv[1]
d = lesen.read(fn)
n = d['n']
F = lesen.features(d)
F['J'] = F['D'] - F['PD']
F['JQ'] = F['DQ'] - F['PQ']
B, names = ana.functionals(n, F['D'].shape[1])
V = {k: ana.vals(F[k], B)[0] for k in ('J', 'JQ', 'E', 'L')}
V['JQ'] = V['JQ'] / np.longdouble(2) ** (n - 4)
lo, hi, bad = ana.gamma_interval(V['J'], V['JQ'])
P = ana.read_pairs(n, path=fn + '.pairs', eid=d['eid'])
for m, ids in P:
    T = d['ex'][d['eid'][ids[0]]].split()
    jmin = [float(V['J'][j].min() / max(1e-300, np.abs(V['J'][j]).max())) for j in ids]
    g = [float(hi[j]) if lo[j] <= hi[j] and not bad[j] else -1.0 for j in ids]
    e_neg = sum(bool((V['E'][j] < 0).any()) for j in ids)
    l_neg = sum(bool((V['L'][j] < 0).any()) for j in ids)
    print(f'  T={T[0][:60]}...  cherries {len(ids)}: J* step ok at {sum(x >= 0 for x in jmin)}; '
          f'JQ gamma every {min(g):.4f}, best {max(g):.4f}; E<0 at {e_neg}, L<0 at {l_neg}')
