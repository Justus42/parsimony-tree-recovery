"""Centre of gravity of Q_v = Phi_v/(1-z) for S = T: anneals mean(Q_v) - n/3 over T and v.  -5/3 is the critical value for large k.
usage: mean.py N SECONDS SEED"""
import sys,random,time
import numpy as np
# transfer with truncated Taylor at z=1 (orders 0..2): each state: poly count jets, diff-sum jets
def jm(a,b): return (a[0]*b[0],a[0]*b[1]+a[1]*b[0],a[0]*b[2]+a[1]*b[1]+a[2]*b[0])
def ja(a,b): return (a[0]+b[0],a[1]+b[1],a[2]+b[2])
def jz(a): return (a[0],a[1]+a[0],a[2]+a[1])
def comb(X,Y):
    o={}
    for (a,a2),(p,p1) in X.items():
        for (b,b2),(q,q1) in Y.items():
            c=a&b;e=c==0;c=a|b if e else c;c2=a2&b2;e2=c2==0;c2=a2|b2 if e2 else c2
            n=jm(p,q);m=ja(jm(p1,q),jm(p,q1));d=int(e2)-int(e)
            if d: m=ja(m,tuple(d*x for x in n))
            if e:n=jz(n);m=jz(m)
            k=(c,c2)
            if k in o: u=o[k];o[k]=(ja(u[0],n),ja(u[1],m))
            else:o[k]=(n,m)
    # normalise by 1/2 per leaf handled by floats
    return o
def leaf(v): return {(1<<c,1<<(c^v)):((.5,0,0),(0,0,0)) for c in(0,1)}
def mean(t,v):
    def f(t): return leaf(v[t]) if isinstance(t,int) else comb(f(t[0]),f(t[1]))
    F=(0,0,0)
    for n,m in f(t).values(): F=ja(F,m)
    # Phi=(1-z)Q -> Phi jets: 0, -Q(1), -Q'(1)
    return (F[2]/F[1] if F[1] else 9e9),-F[1]
def edit(t,g):
    # NNI-like random regraft
    def leaves(t): return 1 if isinstance(t,int) else leaves(t[0])+leaves(t[1])
    def nodes(t,p=()):
        yield p
        if not isinstance(t,int): yield from nodes(t[0],p+(0,));yield from nodes(t[1],p+(1,))
    def get(t,p):
        for i in p:t=t[i]
        return t
    def sub(t,p,u): 
        if not p:return u
        return (sub(t[0],p[1:],u),t[1]) if p[0]==0 else (t[0],sub(t[1],p[1:],u))
    P=[p for p in nodes(t) if p];p=g.choice(P);s=get(t,p);sib=get(t,p[:-1]+(1-p[-1],));t=sub(t,p[:-1],sib)
    q=g.choice(list(nodes(t)));return sub(t,q,(get(t,q),s))
from shift import rnd
if __name__=='__main__':
    n=int(sys.argv[1]);secs=float(sys.argv[2]);g=random.Random(int(sys.argv[3]));t0=time.time();best=(9e9,)
    while time.time()-t0<secs:
        t=rnd(n,g,g.random());v=[g.randrange(2) for _ in range(n)];cur=mean(t,v)[0];T=.05
        for st in range(3000):
            if time.time()-t0>secs:break
            t2,v2=t,v
            if g.random()<.5:v2=v[:];v2[g.randrange(n)]^=1
            else:t2=edit(t,g)
            m,q=mean(t2,v2)
            if m>1e9:continue
            if m<cur or g.random()<np.exp((cur-m)/T):t,v,cur=t2,v2,m
            if m<best[0]:best=(m,sum(v2),v2,t2,q)
            T*=.998
    print(n,'min mean-n/3 %.4f'%(best[0]-n/3),'|v|',best[1],'cherry %.4f'%(mean((tuple([0,1]),__import__('functools').reduce(lambda a,b:(a,b),range(2,n))),[1,1]+[0]*(n-2))[0]-n/3),best[2],best[3],flush=True)
