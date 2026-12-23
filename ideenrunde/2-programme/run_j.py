"""all shapes with B single leaves: minimum of the J* gain over hole systems.  usage: run_j.py B kmax [mmi]"""
import sys,time
from holes_lp import *
B=int(sys.argv[1]);km=int(sys.argv[2]);mmi=len(sys.argv)>3
for T in forms(B):
    done=set()
    for ch in cherries(T):
        g=None
        for k in range(1,km+1):
            a=max(0,-((B-3*k-3)//2)) if B<3*k+3 else 0
            t0=time.time(); v=solve(T,[1]*B,ch,k,a,'J',mmi)
            print(B,T,ch,'k',k,'a',a,'min',None if v is None else round(v,5),f'{time.time()-t0:.1f}s',flush=True)
