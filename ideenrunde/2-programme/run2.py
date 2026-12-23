"""cherry step for all shapes with B single leaves, class with joint two-dimensional faces.  usage: run2.py B kmin kmax [facesonly] [maxcost]
maxcost: skip shapes with fewer symmetries than 1/maxcost (only for large B)"""
import sys,time
from multiprocessing import Pool
from holes_lp import forms,cherries,automorphisms
from holes2 import run
B=int(sys.argv[1]);k0,k1=int(sys.argv[2]),int(sys.argv[3])
def reps(T):
    g=automorphisms(T,[1]*B,()); done=set(); out=[]
    for c in cherries(T):
        if c in done: continue
        out.append(c); st=[c]; done.add(c)
        while st:
            x=st.pop()
            for p in g:
                y=tuple(sorted(p[i] for i in x))
                if y not in done: done.add(y); st.append(y)
    return out
def job(x):
    T,c,k=x; a=max(0,(3*k+4-B)//2); t0=time.time()
    e=(None,None) if 'facesonly' in sys.argv else run(T,[1]*B,k,a,False,False,c); v=run(T,[1]*B,k,a,False,True,c) if e[1] is None or e[1]<-1e-3 else e
    f=lambda x:'none' if x[0] is None else f'{x[0]:.4g} (exact bound {x[1]:.2g})'
    return f'{B} {T} {c} k {k} a {a} edges {f(e)} faces {f(v)} {time.time()-t0:.0f}s'
if __name__=='__main__':
    jobs=[(T,c,k) for k in range(k0,k1+1) for T in forms(B) for c in reps(T)]
    with Pool(3) as p:
        for s in p.imap(job,jobs): print(s,flush=True)
