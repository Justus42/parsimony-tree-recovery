"""D_k(T,S,v) for ALL shifts v at once (Walsh-Hadamard), S random or a few regrafts away from T.
usage: all_shifts.py N SECONDS SEED      random pairs
       all_shifts.py                     S = T, all shapes, 6..13 leaves: least value over branches and over all other v, for every k"""
import os, sys; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'neuer-zugang'))
import random,time
import numpy as np
from mean import edit
from certify import shapes,lengths,sizes
def wht(a):
    a=a.astype(np.int64).copy();h=1;N=len(a)
    while h<N:
        a=a.reshape(-1,2,h);a=np.stack([a[:,0]+a[:,1],a[:,0]-a[:,1]],1).reshape(-1);h*=2
    return a
def XX(n):
    return [__import__('math').comb(n-1-j,j)*2**j for j in range((n-1)//2+1)]
def cl(n,c,k):
    p=np.convolve(XX(c),XX(n-c));g=lambda j:int(p[j]) if 0<=j<len(p) else 0
    return 2*(g(k)-g(k-1))
def clades(tree,n):
    out=set()
    def f(t):
        m=1<<t if isinstance(t,int) else f(t[0])|f(t[1]);out.add(m);out.add(m^((1<<n)-1));return m
    f(tree);return out
if len(sys.argv)==1:
    for n in range(6,14):
        N=1<<n;pc=np.array([bin(i).count('1') for i in range(N)]);res={};okform=True
        for tr in shapes(n):
            t=lengths(n,tr);T=wht(t);C=clades(tr,n)-{0,N-1};nc=np.ones(N,bool);nc[list(C)]=False;nc[[0,N-1]]=False
            for k in range(1,n//2+1):
                f=wht(wht(t==k)*T)//N-k*int((t==k).sum())
                for c in C: okform&=int(f[c])==cl(n,int(pc[c]),k)
                a=res.setdefault(k,[10**18,10**18,None]);m=int(f[list(C)].min());a[0]=min(a[0],m);g=np.where(nc,f,10**17);i=int(g.argmin());
                if g[i]<a[1]: a[1]=int(g[i]);a[2]=(bin(i),tr)
        print(n,'clade formula ok',okform,{k:(v[0],v[1]) for k,v in res.items()},'k*',(n-3)//3,flush=True)
    sys.exit()
def rel(t,p): return p[t] if isinstance(t,int) else (rel(t[0],p),rel(t[1],p))
n=int(sys.argv[1]);secs=float(sys.argv[2]);seed=int(sys.argv[3]);g=random.Random(seed);k=(n-3)//3;N=1<<n;t0=time.time();c=2*sizes(n-2)[k]-sizes(n-1)[k];SH=shapes(n);best=(10**18,);b0=10**18;cnt=0;less=0;eq=0
while time.time()-t0<secs:
    tr=g.choice(SH);t=lengths(n,tr);A=wht(t==k);nk=int((t==k).sum())
    for _ in range(20):
        r=g.random()
        if r<.3: p=list(range(n));g.shuffle(p);s=rel(g.choice(SH),p)
        else:
            s=tr
            for _ in range(g.choice((1,1,2,3,5))): s=edit(s,g)
        f=wht(A*wht(lengths(n,s)))//N-k*nk;m=int(f[1:-1].min());cnt+=1;b0=min(b0,int(f[0]) or 10**18);less+=m<f[0];eq+=m==c
        if m<best[0]: best=(m,bin(int(f[1:-1].argmin())+1),tr,s,int(f[0]))
print('n',n,'k',k,'pairs',cnt,'all v; min over v!=0:',best[0],'cherry value',c,'(attained in',eq,'pairs) min at v=0:',b0,'pairs with some v below v=0:',less,best[1:])
