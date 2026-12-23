"""smallest rule sets for the cherry step, all shapes.  usage: local2.py B k1,k2,.. option;option;...
faces: touch = one of the two blocks belongs to the cherry.  dist: codimD = subsets missing at most D blocks,
cherry4 = only X, X-i, X-j, X-ij;  plus1 = those four and each of them minus one further leaf"""
import sys,time
from multiprocessing import Pool
from holes_lp import forms
from holes2 import run
def opts(c,B,opt):
    kw={}; m=sum(1<<i for i in c)
    for z in opt.split():
        if z=='touch': kw['facesel']=lambda p,q: p in c or q in c
        if z.startswith('codim'): kw['codim']=int(z[5:])
        if z=='cherry4': kw['distsel']=lambda R: (R|m)==(1<<B)-1
        if z=='plus1': kw['distsel']=lambda R: bin(R|m).count('1')>=B-1
    return kw
def f(x):
    B,T,c,k,opt=x; a=max(0,(3*k+4-B)//2); t0=time.time(); v=run(T,[1]*B,k,a,False,True,c,**opts(c,B,opt))
    return x,a,v,time.time()-t0
if __name__=='__main__':
    B=int(sys.argv[1]); ks=[int(x) for x in sys.argv[2].split(',')]; OP=sys.argv[3].split(';'); part=sys.argv[4] if len(sys.argv)>4 else None
    sys.argv=['x',str(B),'1','1']; from run2 import reps
    J=[(B,T,c,k,o) for T in sorted(forms(B),key=lambda T:-len(__import__('holes_lp').automorphisms(T,[1]*B,()))) for c in reps(T) for k in ks for o in OP]
    if part: i,m=map(int,part.split('/')); J=J[i::m]
    with Pool(2) as p:
        for x,a,v,t in p.imap(f,J): print(B,x[1],x[2],'k',x[3],'a',a,'['+x[4]+']','min %.4g exact bound %.3g'%v,f'{t:.0f}s',flush=True)
