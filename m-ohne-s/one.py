"""python3 one.py n depth "options" all|i,j,...  : lp2 for chosen shapes, most cherries first"""
import sys,time
from lp import shapes
from lp2 import run
n=int(sys.argv[1]);d=int(sys.argv[2]);kw=eval('dict('+sys.argv[3]+')');pick=sys.argv[4]
S=shapes(n);ks=sorted(S,key=lambda k:-k.count('(..)'))
if pick=='all': sel=ks
else: sel=[ks[int(p)] for p in pick.split(',')]
for k in sel:
    t0=time.time();r=run(S[k],n,d,**kw);print(n,d,sys.argv[3],k,k.count('(..)')+0,round(r[0],5),r[1],r[2],r[3],round(time.time()-t0,1),flush=True)
