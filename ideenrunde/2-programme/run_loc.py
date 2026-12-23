"""all shapes, B single leaves: minimum of J* gain over hole systems with local tree marginals of order r.
usage: run_loc.py B kmin kmax r1,r2,... [mode]
mode J: one cherry, S: sum over all cherries of T, P: the lead itself"""
import sys,time
from multiprocessing import Pool
from holes_lp import *
B=int(sys.argv[1]);k0,k1=int(sys.argv[2]),int(sys.argv[3]);rs=[int(x) for x in sys.argv[4].split(',')]; mode=sys.argv[5] if len(sys.argv)>5 else 'J'
def job(x):
    T,ch,k=x; a=max(0,(3*k+3-B+1)//2); t0=time.time(); out=[]
    for r in rs:
        v=solve(T,[1]*B,ch,k,a,mode,loc=r); out.append(None if v is None else round(v,4)+0.0)
        if v is not None and v>-1e-6: break
    return f'{B} {T} {ch if mode=='J' else mode} k {k} a {a} min {out} {time.time()-t0:.0f}s'
if __name__=='__main__':
    def orbch(T):
        d={}
        for c in cherries(T): 
            # one cherry per symmetry class
            g=automorphisms(T,[1]*B,()); seen={c}; st=[c]
            while st:
                x=st.pop()
                for p in g:
                    y=tuple(sorted(p[i] for i in x))
                    if y not in seen: seen.add(y); st.append(y)
            d.setdefault(min(seen),c)
        return list(d)
    jobs=[(T,c,k) for k in range(k0,k1+1) for T in forms(B) for c in (orbch(T) if mode=='J' else [cherries(T)[0]])]
    with Pool(4) as p:
        for s in p.imap(job,jobs): print(s,flush=True)
