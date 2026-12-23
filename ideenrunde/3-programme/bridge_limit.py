"""Same swap at every end, n up to 576: does q/NNI keep falling? Also other clusters containing the swap (2,2,2)."""
import sys
from multiprocessing import Pool
from bridge_many import job
A,B=(((0,1),(2,3)),(4,5)),(((0,1),(4,5)),(2,3))
sh=lambda t,s:(sh(t[0],s),sh(t[1],s)) if isinstance(t,tuple) else t+s
jobs=[(A,B,n//6,0,'bal') for n in (24,48,96,144,192,288,384,576)]
ex=[('swap + 1 leaf',(A,6),(B,6)),('swap + cherry',(A,(6,7)),(B,(6,7))),('two swaps, joined',(A,sh(A,6)),(B,sh(B,6))),
    ('caterpillar end turned',((((0,1),(2,3)),(4,5)),(6,7)),((((6,7),(4,5)),(2,3)),(0,1))),('cherries moved',((((0,1),(2,3)),(4,5)),(6,7)),(((4,5),(2,3)),((0,1),(6,7))))]
from bridge_many import nl
for _,a,b in ex:
    for n in (48,144,288): jobs.append((a,b,n//nl(a),n%nl(a),'bal'))
with Pool(4) as p: R=p.map(job,jobs,chunksize=1)
for r in R[:8]: print('swap at every end n=%d k=%d q/NNI %.5f'%(r[1],r[2],r[0]))
i=8
for name,_,_ in ex: print(name,' '.join('n=%d: %.4f'%(r[1],r[0]) for r in R[i:i+3])); i+=3
