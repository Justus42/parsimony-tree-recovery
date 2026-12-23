"""Check at a cherry {i,j} of T, for C_k = D_{k,k+1}(T,S):
C_k(T,S) >= C_k(T-j,S-j) + C_{k-1}(T-i,S-i) + C_{k-1}(T-j,S-j) - C_{k-2}(T-ij,S-ij), equality if {i,j} is a cherry of S."""
import numpy as np
from treelib import trees, rgs, fitch
n=8; rng=np.random.default_rng(7); TT=trees(n)
def drop(t,A):
    if not isinstance(t,tuple): return None if t in A else t
    a,b=drop(t[0],A),drop(t[1],A); return b if a is None else a if b is None else (a,b)
def ch(t):
    if not isinstance(t,tuple): return []
    return ([t] if not isinstance(t[0],tuple) and not isinstance(t[1],tuple) else [])+ch(t[0])+ch(t[1])
Z={m:rgs(m) for m in (n,n-1,n-2)}
def C(T,S,A=()):
    keep=[i for i in range(n) if i not in A]; X=Z[len(keep)]; lf=[None]*n
    for c,i in enumerate(keep): lf[i]=(1<<X[:,c]).astype(np.int16)
    t=fitch(drop(T,A),lf)[1]; s=fitch(drop(S,A),lf)[1]; ok=t==X.max(1); d=np.zeros(n+3,dtype=int); np.add.at(d,t[ok],(s-t)[ok]); return d
bad=eq=cnt=0; lo=9
for _ in range(500):
    T,S=TT[rng.integers(len(TT))],TT[rng.integers(len(TT))]; full=C(T,S)
    if T!=S: lo=min(lo,full[1:n-2].min()) if full.any() else lo
    for i,j in ch(T[0]):
        a,b,c=C(T,S,(j,)),C(T,S,(i,)),C(T,S,(i,j)); common=any(set(x)=={i,j} for x in ch(S[0]))
        for k in range(1,n):
            g=full[k]-(a[k]+(b[k-1]+a[k-1])-(c[k-2] if k>1 else 0)); cnt+=1; bad+=g<0; eq+=common and g!=0
print('cases',cnt,'violations',bad,'common cherry but not equal',eq,'min C_k (1<=k<=n-3)',lo)
