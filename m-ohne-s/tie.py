"""leaf distances in T; attempt to use multipliers that depend only on local states (does not work)"""
import sys,time,itertools
import numpy as np, scipy.sparse as sp
from scipy.optimize import linprog
from lp import shapes
from lp2 import tree_len,tlen
def dist(tr,n):
    # leaf-to-leaf number of inner vertices on path; leaf 0 at root
    paths={0:()}
    c=[0]
    def rec(t,p):
        if isinstance(t,int): paths[t]=p;return
        c[0]+=1;v=c[0]
        rec(t[0],p+(v,));rec(t[1],p+(v,))
    rec(tr,())
    D=np.zeros((n,n),int)
    for i in range(n):
        for j in range(n):
            if i!=j:
                a,b=set(paths[i]),set(paths[j]); D[i,j]=len(a^b)+(1 if i and j else 0)
    return D
def rows(r,n,feat):
    """returns dict feature->vector over x (x0=0), and t"""
    tr=tree_len(r,n);full=(1<<n)-1;t=tlen(tr,full,n);X=np.arange(1<<n);D=dist(tr,n)
    s=1-2*((X[:,None]>>np.arange(n))&1)
    cols={}
    def add(k,v):
        cols[k]=cols.get(k,0)+v
    dt=np.array([t[X^(1<<i)]-t for i in range(n)])   # +1 if m_i=x_i
    for i in range(n): add(('c',)+feat['c'](i,D),dt[i].astype(float))
    for i in range(n):
        for j in range(i+1,n):
            a,b=1<<i,1<<j
            tight=(t+t[X^a^b]==t[X^a]+t[X^b])
            # local state of pair: messages m_i,m_j (well defined when tight)
            mi=dt[i]*s[:,i];mj=dt[j]*s[:,j];t0=np.minimum(np.minimum(t,t[X^a^b]),np.minimum(t[X^a],t[X^b]))
            ty=np.where((mi==0)&(mj==0),0,np.where((mi==0)|(mj==0),1,np.where(mi==mj,2,3)))
            xx=-(s[:,i]*s[:,j]).astype(float)
            for q in range(4):
                for tt in np.unique(t0[tight&(ty==q)]):
                    g=tight&(ty==q)&(t0==tt)
                    if g.any(): add(('l',q)+feat['l'](q,tt,i,j,D),xx*g*feat.get('w',lambda *a:1.)(q,tt,D[i,j]))
    base=X[(X&1)==0]
    return {k:v[base] for k,v in cols.items()},t[base]
def solve(shs,n,feat,verbose=False):
    allc=[];ts=[]
    for r in shs:
        c,t=rows(r,n,feat);allc.append(c);ts.append(t)
    keys=sorted(set(k for c in allc for k in c))
    A=[];b=[]
    m=len(shs)
    for q,(c,t) in enumerate(zip(allc,ts)):
        M=np.column_stack([c.get(k,np.zeros(len(t))) for k in keys]+[np.ones(len(t))*(p==q) for p in range(m)]+[-t.astype(float)*(p==q) for p in range(m)])
        U=np.unique(np.column_stack([M,-3.*t*t]),axis=0);A.append(U[:,:-1]);b.append(U[:,-1])
    A=np.vstack(A);b=np.concatenate(b)
    # minimise sum abs residual
    k=A.shape[1];N=len(b)
    AA=sp.hstack([sp.csr_matrix(A),sp.identity(N),-sp.identity(N)]).tocsr()
    cst=np.concatenate([np.zeros(k),np.ones(2*N)]);bd=[(0,None)]*len(keys)+[(None,None)]*(2*m)+[(0,None)]*(2*N)
    r=linprog(cst,A_eq=AA,b_eq=b,bounds=bd,method='highs')
    return r.fun,N,keys,r.x[:k],A,b
if __name__=='__main__':
    n=int(sys.argv[1]);S=shapes(n)
    F={'none':{'c':lambda i,D:(),'l':lambda q,t,i,j,D:(int(t),)},
       'dist':{'c':lambda i,D:(),'l':lambda q,t,i,j,D:(int(t),int(D[i,j]))}}
    for name,f in F.items():
        for k,r in S.items():
            v,N,keys,x,A,b=solve([r],n,f);print(n,name,k,'resid',round(v,3),'eqs',N,'beta-',round(x[-1]-(2*n-7),3))
