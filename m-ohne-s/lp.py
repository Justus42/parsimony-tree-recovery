"""tree shapes (one per unrooted form); the first small linear program without leaf deletions"""
import sys, itertools, time, random
import numpy as np, scipy.sparse as sp
from scipy.optimize import linprog
def shapes(n):
    # unrooted shapes as rooted-at-leaf nested tuples w/ canonical forms
    from functools import lru_cache
    @lru_cache(None)
    def rooted(m):
        if m==1: return [()]
        out=[]
        for a in range(1,m//2+1):
            for i,A in enumerate(rooted(a)):
                for j,B in enumerate(rooted(m-a)):
                    if a*2==m and j<i: continue
                    out.append((A,B))
        return out
    def size(t): return 1 if t==() else size(t[0])+size(t[1])
    def canon(t):
        if t==(): return '.'
        return '('+''.join(sorted((canon(t[0]),canon(t[1]))))+')'
    seen={}
    for r in rooted(n-1):
        # unrooted: adjacency
        adj={0:[]};lab=[0]
        def build(t,p):
            v=len(adj);adj[v]=[p];adj[p].append(v)
            if t!=():
                build(t[0],v);build(t[1],v)
        build(r,0)
        leaves=[v for v in adj if len(adj[v])==1]
        def c(v,p):
            k=[c(w,v) for w in adj[v] if w!=p]
            return '.' if not k else '('+''.join(sorted(k))+')'
        key=min(c(adj[l][0],l) for l in leaves)
        if key not in seen: seen[key]=r
    return seen
def lengths(r,n):
    """t(x) for x in 0..2^(n-1): leaf 0 = colour 0, leaves 1..n-1 bits"""
    X=np.arange(1<<(n-1));cnt=[0]
    def rec(t):
        if t==():
            b=(X>>cnt[0])&1;cnt[0]+=1
            return 1-2*b.astype(np.int8),np.zeros(len(X),np.int16)
        u,a=rec(t[0]);v,b=rec(t[1])
        w=u*v
        return np.where(w==1,u,u+v),a+b+(w==-1)
    u,c=rec(r)
    return (c+(u==-1)).astype(int)
def squares(n):
    N=1<<(n-1);X=np.arange(N);out=[]
    full=N-1
    for i in range(n):
        for j in range(i+1,n):
            mi=(1<<(i-1)) if i else 0; mj=1<<(j-1)
            if i==0:
                # leaf 0 fixed to 0; flipping leaf0 = complement others
                f=lambda x,a,b:(np.where(a==1,full^x,x))
                b0=X[(X&mj)==0]
                p00=b0;p01=b0|mj;p11=full^p01;p10=full^b0   # state (x0=1,xj=0)-> complement: others flipped
                # square on y=(rest): (0,0)=b0,(0,1)=b0|mj,(1,0): x0=1, rest b0 -> normalized complement of b0
                out.append((p00,p01,p10,p11))
            else:
                b0=X[((X&mi)==0)&((X&mj)==0)]
                out.append((b0,b0|mj,b0|mi,b0|mi|mj))
    return [np.concatenate([o[k] for o in out]) for k in range(4)]
def beta(t,n,sq,mono=True,submod=True):
    N=len(t);p=sq
    tight=t[p[1]]+t[p[2]]==t[p[0]]+t[p[3]]
    q=[a[tight] for a in p];m=len(q[0])
    rows=np.concatenate([q[1],q[2],q[0],q[3]]);cols=np.tile(np.arange(m),4)
    val=np.concatenate([np.ones(2*m),-np.ones(2*m)])
    A=sp.csr_matrix((val,(rows,cols)),shape=(N,m))
    T=t.max()
    # -3t^2+beta t = c + A lam + d(t), d decreasing: d=-sum g_j [t>=j], g>=0
    D=np.array([-(t>=j).astype(float) for j in range(1,T+1)]).T
    if not mono: D=-(t[:,None].astype(float))
    M=sp.hstack([A,sp.csr_matrix(D),sp.csr_matrix(np.ones((N,1))),sp.csr_matrix(-t[:,None].astype(float))]).tocsc()
    e1=np.flatnonzero(t==1);E1=sp.csc_matrix((np.ones(len(e1)),(e1,np.arange(len(e1)))),shape=(N,len(e1)))
    M=sp.hstack([E1,M]).tocsr()[1:]
    c=np.zeros(M.shape[1]);c[-1]=-1
    b=[(0,None)]*(M.shape[1]-2)+[(None,None)]*2
    r=linprog(c,A_eq=M,b_eq=(3.0*t*t)[1:]*-1,bounds=b,method='highs-ipm')
    return (r.x[-1] if r.status==0 else None),r
if __name__=='__main__':
    n=int(sys.argv[1]);sq=squares(n)
    for k,r in shapes(n).items():
        t=lengths(r,n);t0=time.time();b,res=beta(t,n,sq)
        print(n,k,'beta-(2n-7)=',None if b is None else round(b-(2*n-7),4),res.status,round(time.time()-t0,1),flush=True)
