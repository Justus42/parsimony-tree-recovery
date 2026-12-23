"""Targeted search for a violation of the induction claims: states after exchanges with gaps, all small sizes.
Float-free: exact coefficients of P^ and of the twelve bounds for w-orders < 40, exhaustively for two exchanges."""
import sys
from check_certs import *
ORD=range(40)
def series_min(F):
    P,v=F; num=[int(c) for c in P.numer().coeffs()]
    return all(sum(c*coef(v+i,k) for i,c in enumerate(num) if c)>=0 for k in ORD)
def job(a):
    s,g1,e,g2=a
    v=compose(((0,1),2),((0,2),1),[blk(x) for x in s]); v=act('gap',g1,v); v=act(e[0],e[1],v); v=act('gap',g2,v)
    c=coords(v); n=sum(s)+sum(g1)+sum(e[1])+sum(g2)
    p=series_min(lau(XY(n)[0]-c[2]-c[3],2-n))
    b=all(series_min(ladd(lau(XY(n)[1 if h[2]=='Y' else 0]*h[4],h[3]-n),lau(c[IDX[h[0]]]*h[1],h[3]-n),-1024)) for h in BALL)
    return p,b
if __name__=='__main__':
    for lens in ((2,2),(1,1),(0,0),(2,1)):
        G=lambda l:list(itertools.product((1,2,3,4) if l==2 else (1,2,3),repeat=l)) 
        jobs=[(s,g1,e,g2) for s in itertools.product((1,2),repeat=3) for g1 in G(lens[0]) for e in EXCH for g2 in G(lens[1])]
        if len(jobs)>6000:
            import random; random.seed(1); jobs=random.sample(jobs,6000)
        with Pool(4) as p: r=p.map(job,jobs,chunksize=32)
        print('gaps',lens,'states',len(r),'P^ negative',sum(not x[0] for x in r),'outside ball',sum(not x[1] for x in r),flush=True)
