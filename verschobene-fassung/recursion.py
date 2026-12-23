# exact check of the common-cherry recursion for random T,S,v
import os, sys; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'neuer-zugang'))
import random
import numpy as np
from certify import lengths
from shift import rnd
g=random.Random(5)
def ins(t,p,q): return q if t==p else t if isinstance(t,int) else (ins(t[0],p,q),ins(t[1],p,q))
def phi(n,T,S,v):
    a=lengths(n,T).astype(int);b=lengths(n,S).astype(int)[np.arange(1<<n)^v];return np.array([int((b-a)[a==j].sum()) for j in range(9)])
def star(n,T):  # state at leaf n-1 seen from the rest: free colours, on characters of n-1 leaves
    L=lengths(n,T).astype(int);h=1<<(n-1);return np.minimum(L[:h],L[h:]),(L[:h]==L[h:]).astype(int)
sh=lambda p:np.concatenate([[0],p[:-1]])
for _ in range(300):
    m=g.randrange(4,8);T1,S1=rnd(m,g),rnd(m,g)            # T',S' on leaves 0..m-1, cherry replaces leaf m-1
    T,S=(ins(X,m-1,(m-1,m)) for X in (T1,S1));w=g.randrange(1<<(m-1));h=1<<(m-1)
    lt,at=star(m,T1);ls,as_=star(m,S1);X=np.arange(h);d=ls[X^w]-lt;P2=np.array([int(d[lt==j].sum()) for j in range(9)])   # Phi for T'',S''
    A=phi(m,T1,S1,w);B=phi(m,T1,S1,w|h)
    assert (phi(m+1,T,S,w)==A+2*sh(P2)).all() and (phi(m+1,T,S,w|h|2*h)==B+2*sh(P2)).all()
    R=(1+at)*(1+as_[X^w]);r=np.array([int(R[lt==j].sum()) for j in range(9)])
    assert (2*phi(m+1,T,S,w|h)==A+B+4*sh(P2)+r-sh(r)).all()
print('recursion ok, 300 random triples')
