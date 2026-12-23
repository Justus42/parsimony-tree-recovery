"""Exact certificate (integer weak duality, method `mean` of ../neuer-zugang/certify.py) for the caterpillar: strict.py N K [SECONDS]"""
from cone import *
if __name__=='__main__':
    n,k=int(sys.argv[1]),int(sys.argv[2]);t0=time.time();S=Shape(cat(n));q=S.squares();v,b=lp_mean(S,k,q).solve(float(sys.argv[3]) if len(sys.argv)>3 else 1500)
    print(f'caterpillar n={n} k={k} orbits {S.m} squares {len(q)}: LP {v:.4f} exact bound {b} {"proved" if b is not None and b>0 else "OPEN"} {time.time()-t0:.0f} s',flush=True)
