# tangent directions at t for the caterpillar, exact: raise/lower one edge (polynomials in z, z marks t)
import sys
from math import comb
from fractions import Fraction as F
def pm(a,b,K):
    r=[0]*min(len(a)+len(b)-1,K+1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if i+j>K: break
                r[i+j]+=x*y
    return r
def ad(a,b):
    r=[0]*max(len(a),len(b))
    for i,x in enumerate(a): r[i]+=x
    for i,x in enumerate(b): r[i]+=x
    return r
sh=lambda a:[0]+a
def halves(n):
    """L[m][d], d in 0..2 : gf of first m leaves at their top vertex, cost difference d (sign + by symmetry; d=0 counted fully)"""
    L={2:[[0,2],[0],[1]]}   # leaves equal: d=2 cost 0 ; different: d=0 cost 1 (2 words)
    for m in range(3,n):
        d0,d1,d2=L[m-1];s=ad(d1,d2)         # clamp to 1: s for each sign
        # new leaf same sign: d=2 ; opposite: d=0 cost+1 ; clamp 0 & leaf: d=1
        L[m]=[[2*c for c in sh(s)],d0[:],s[:]]
    return L
def data(n):
    L=halves(n);out={}
    d0,d1,d2=L[n-1];s=ad(d1,d2);W=ad([2*c for c in ad(s,sh(s))],[2*c for c in d0])
    out['W']=W;K=len(W);S={m:ad(L[m][1],L[m][2]) for m in L};S[1]=[1]
    Z={m:L[m][0] for m in L};Z[1]=[0]
    out['must']={i:[2*c for c in sh(pm(L[i+1][2],L[n-i-1][2],K))] for i in range(1,n-2)}
    out['can']={i:[2*c for c in sh(pm(S[i+1],S[n-i-1],K))] for i in range(1,n-2)}
    # pendant leaf p, 1<=p<=n-2 : sides have p and n-1-p leaves ; rest d>=1, leaf opposite
    out['pend']={p:[2*c for c in sh(ad(ad(pm(S[p],S[n-1-p],K),pm(S[p],Z[n-1-p],K)),pm(Z[p],S[n-1-p],K)))] for p in range(1,n-1)}
    return out
def rat(g,k,W,n): return F(g[k] if k<len(g) else 0,W[k])/F(sum(g),2**n)
if __name__=='__main__':
    for n in map(int,sys.argv[1:]):
        o=data(n);W=o['W'];assert sum(W)==2**n
        if n<=12:
            assert W==[2]+[2**j*(2*n-3*j)*comb(n-j-1,j-1)//j for j in range(1,n//2+1)]
        mu=F(sum(j*c for j,c in enumerate(W)),2**n)
        for k in sorted({(n-1)//3,(n-2)//3,(n-3)//3}):
            f=lambda g:rat(g,k,W,n)
            lo=max((f(g),nm,i) for nm in ('can','pend') for i,g in o[nm].items());hi=min((f(g),i) for i,g in o['must'].items())
            print(f'n={n} k={k} n-3k={n-3*k} leicht max {float(lo[0]):.6f} {lo[1:]}  k/mu {float(F(k)/mu):.6f}  schwer min {float(hi[0]):.6f} {hi[1:]}  Luecke {float(hi[0]-max(lo[0],F(k)/mu)):+.6f}',flush=True)
