"""random attack on the cherry step in the class with faces: B blocks, n = 10 .. 33.  usage: attack.py B seconds seed procs"""
import sys,time,random
from multiprocessing import Pool
from holes_lp import forms,cherries
from holes2 import run
B,sec,seed,pr=map(int,sys.argv[1:5]); F=forms(B)
def job(s):
    r=random.Random(s); T=r.choice(F); c=r.choice(cherries(T)); mx=r.choice((2,3,5))
    sz=[r.randint(1,mx) for _ in range(B)]
    st=c
    if r.random()<.5: sz[c[0]]=sz[c[1]]=1
    else:
        b=r.randrange(B); sz[b]=max(2,sz[b]); st=(b,)
    n=sum(sz)
    if n>33 or n<10: return None
    a=r.choice((0,0,0,1,2,5,9)); k=(n+2*a-3)//3
    if r.random()<.2: k=max(1,k-1)
    t0=time.time(); v=run(T,sz,k,a,False,True,st,tl=300)
    return T,sz,st,n,k,a,v,time.time()-t0
if __name__=='__main__':
    t0=time.time(); cnt=0; worst=0
    with Pool(pr) as p:
        for r in p.imap_unordered(job,range(seed*100000,seed*100000+100000)):
            if r is None: continue
            T,sz,st,n,k,a,v,t=r; cnt+=1
            flag='' if v[1] is not None and v[1]>-1 else ' <<<<<'
            print('n',n,'k',k,'a',a,'step',st,'sizes',sz,T,'min',v[0] if v[0] is None else f'{v[0]:.4g}','exact bound',v[1] if v[1] is None else f'{v[1]:.3g}',f'{t:.0f}s'+flag,flush=True)
            if time.time()-t0>sec: break
        p.terminate()
    print('cases',cnt)
