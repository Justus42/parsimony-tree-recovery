"""D_k(T,T,v) = sum over l(x,T)=k of (l(x+v,T)-k), exact, by a transfer over rooted subtrees.
State: Fitch sets of x and x+v at the root; per state two polynomials in z (z marks l(x,T)): count and sum of l(x+v).
usage: shift.py N SECONDS   (random search for small D_k(T,T,v), k = (N-3)//3, after a brute force check at n = 9)"""
import os, sys; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'neuer-zugang'))
import random
def add(d,k,p,q):
    if k in d:
        a,b=d[k]
        if len(a)<len(p): a.extend([0]*(len(p)-len(a)));b.extend([0]*(len(p)-len(b)))
        for i,c in enumerate(p): a[i]+=c
        for i,c in enumerate(q): b[i]+=c
    else: d[k]=[list(p),list(q)]
def mul(a,b,K):
    r=[0]*min(len(a)+len(b)-1,K+1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if i+j>K: break
                r[i+j]+=x*y
    return r
def join(A,B): return (A&B,0) if A&B else (A|B,1)
def leaf(v): return {(1<<c,1<<(c^v)):[[1],[0]] for c in (0,1)}
def comb(X,Y,K):
    out={}
    for (a,a2),(p,p1) in X.items():
        for (b,b2),(q,q1) in Y.items():
            c,e=join(a,b);c2,e2=join(a2,b2);n=mul(p,q,K);m=[x+y+e2*z for x,y,z in zip(mul(p1,q,K),mul(p,q1,K),n)]
            if e: n=[0]+n;m=[0]+m
            add(out,(c,c2),n[:K+1],m[:K+1])
    return out
def D(tree,v,K):
    def f(t): return leaf(v[t]) if isinstance(t,int) else comb(f(t[0]),f(t[1]),K)
    N=[0]*(K+1);M=[0]*(K+1)
    for p,q in f(tree).values():
        for i,c in enumerate(p): N[i]+=c
        for i,c in enumerate(q): M[i]+=c
    return [m-k*a for k,(a,m) in enumerate(zip(N,M))]
def rnd(n,g,caterp=.3):
    l=list(range(n));g.shuffle(l)
    while len(l)>1:
        i=g.randrange(len(l)) if g.random()>caterp else len(l)-1
        a=l.pop(i);j=g.randrange(len(l));l[j]=(l[j],a)
    return l[0]
if __name__=='__main__':
    # check against brute force
    from certify import lengths
    import numpy as np
    g=random.Random(3)
    for _ in range(20):
        n=9;t=rnd(n,g);v=[g.randrange(2) for _ in range(n)];l=lengths(n,t).astype(int);m=sum(b<<i for i,b in enumerate(v));X=np.arange(1<<n)
        assert D(t,v,4)==[int((l[X^m][l==k]-k).sum()) for k in range(5)]
    print('check ok')
    secs=float(sys.argv[2]);n=int(sys.argv[1]);k=(n-3)//3;import time;t0=time.time();best=None;cnt=0
    while time.time()-t0<secs:
        t=rnd(n,g,g.random());w=g.choice((1,1,2,3,n//2));v=[0]*n
        for i in g.sample(range(n),w): v[i]=1
        d=D(t,v,k)[k];cnt+=1
        if d==0 and w in(0,n): continue
        if best is None or d<best[0]: best=(d,w,v,t)
    print('n',n,'k',k,'tests',cnt,'min D',best[0],'weight v',best[1]);print(best[3],best[2])
