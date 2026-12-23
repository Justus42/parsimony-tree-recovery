"""linear program for M without looking at S: python3 lp2.py n depth ["options"]

Unknown W = l(.,S) - l(.,T). Only linear facts valid for every tree S are used, near W = 0:
sum W = 0, sum t W <= 0, W >= 0 where t = 1, submodular squares that are tight for T, and the same for S with up to
`depth` leaves deleted (its lengths are minima over the deleted leaves and have the same mean for all trees).
Output: e = min(-3 sum t^2 W) - (2n-7) for sum -tW = 1. Then (3R'(1) - (n-8)R(1))/R(1) >= e/2 for every S. Double precision."""
import sys, itertools, time
import numpy as np, scipy.sparse as sp, highspy
from lp import shapes
# characters on subset A: tuple over sorted A normalised so that smallest leaf=0. Use base arrays.
def tree_len(r,n):
    leaves=[0]
    def rec(t):
        if t==():
            leaves.append(leaves[-1]+1); return leaves[-1]
        return (rec(t[0]),rec(t[1]))
    return rec(r)   # rooted on leaves 1..n-1, leaf 0 at root
def tlen(tr,A,n):
    """dict-like array over all masks x of n bits restricted to A (bits outside A zero): t_A"""
    N=1<<n; X=np.arange(N)
    def rec(t):
        if isinstance(t,int):
            if not (A>>t)&1: return None
            return 1-2*((X>>t)&1).astype(np.int8),np.zeros(N,np.int16)
        a=rec(t[0]);b=rec(t[1])
        if a is None: return b
        if b is None: return a
        w=a[0]*b[0]
        return np.where(w==1,a[0],a[0]+b[0]),a[1]+b[1]+(w==-1)
    a=rec(tr)
    if A&1:
        v=1-2*(X&1).astype(np.int8)
        if a is None: return np.zeros(N,int)
        return (a[1]+(a[0]*v==-1)).astype(int)
    return a[1].astype(int)
def run(r,n,depth,subm=2,quiet=True,dist=2,link2=True,kap=True,mean=True):
    tr=tree_len(r,n);full=(1<<n)-1
    sets=[A for A in range(1,1<<n) if n-bin(A).count('1')<=depth and bin(A).count('1')>=4]
    idx={};off=0;T={}
    maps={}
    for A in sets:
        t=tlen(tr,A,n);T[A]=t
        X=np.arange(1<<n);low=A&-A
        ok=((X&~A)==0)&((X&low)==0)&(X!=0)
        m=-np.ones(1<<n,int);m[ok]=off+np.arange(ok.sum());off+=ok.sum()
        y=X&A; y=np.where(y&low,A^y,y)
        maps[A]=m[y]      # -1 for constants (W=0)
    nv=off
    R=[];C=[];V=[];lo=[];nr=0
    def add(cols,vals):  # rows sum vals*W[cols]>=0 ; arrays per term
        nonlocal nr
        k=len(cols[0]);
        for c,v in zip(cols,vals):
            g=c>=0;R.append(nr+np.flatnonzero(g));C.append(c[g]);V.append(np.full(g.sum(),float(v)))
        nr+=k
    X=np.arange(1<<n)
    eq=[]
    lb=np.full(nv,-np.inf)
    for A in sets:
        t=T[A];m=maps[A];low=A&-A
        base=X[((X&~A)==0)&((X&low)==0)]
        lb[m[base[t[base]==1]]]=0
        # distribution
        ts=t[base]
        if dist==1:
            add([m[base[:1]]*0-1],[1.]);nr-=1
            sel=base[ts>0]
            if kap or A==full: R.append(np.full(len(sel),nr));C.append(m[sel]);V.append(-t[sel].astype(float));nr+=1
            if A==full or mean: R.append(np.full(len(sel),nr));C.append(m[sel]);V.append(np.ones(len(sel)));nr+=1;eq.append(nr-1)
        else:
          for j in range(1,ts.max()+1):
            sel=base[(ts<=j)&(ts>0)]
            R.append(np.full(len(sel),nr));C.append(m[sel]);V.append(np.ones(len(sel)));nr+=1
            if j==ts.max(): eq.append(nr-1)
        L=[i for i in range(n) if A>>i&1]
        if subm==2 or (subm==1 and A==full) or (subm==3 and A!=full):
          for a in range(len(L)):
            for b in range(a+1,len(L)):
                i,j=1<<L[a],1<<L[b]
                o=[l for l in L if l not in (L[a],L[b])]
                bs=X[((X&~A)==0)&((X&(i|j))==0)&((X&(1<<o[0]))==0)]
                tt=t[bs|i]+t[bs|j]==t[bs]+t[bs|i|j];bs=bs[tt]
                add([m[bs|i],m[bs|j],m[bs],m[bs|i|j]],[1,1,-1,-1])
        for l in L:
            B=A&~(1<<l)
            if B in maps:
                i=1<<l;lb0=B&-B
                bs=X[((X&~B)==0)&((X&lb0)==0)]
                tb=T[B][bs];
                for e in (0,i):
                    te=t[bs|e];q=bs[te==tb];add([m[q|e],maps[B][q]],[1,-1])
                q=bs[t[bs]+t[bs|i]==2*tb+1]
                if link2: add([maps[B][q],m[q],m[q|i]],[2,-1,-1])
    A0=full;t=T[A0];base=X[(X&1)==0]; base=base[base>0]
    tt=t[base].astype(float)
    # normalisation
    R.append(np.full(len(base),nr));C.append(maps[A0][base]);V.append(-tt);nr+=1
    M=sp.csr_matrix((np.concatenate(V),(np.concatenate(R),np.concatenate(C))),shape=(nr,nv))
    lo=np.zeros(nr);up=np.full(nr,np.inf);up[eq]=0;lo[-1]=up[-1]=1
    c=np.zeros(nv);c[maps[A0][base]]=-3*tt*tt
    h=highspy.Highs();h.setOptionValue('output_flag',not quiet)
    lp=highspy.HighsLp();lp.num_col_=nv;lp.num_row_=nr;lp.col_cost_=c;lp.col_lower_=lb;lp.col_upper_=np.full(nv,np.inf);lp.row_lower_=lo;lp.row_upper_=up
    lp.a_matrix_.format_=highspy.MatrixFormat.kRowwise;lp.a_matrix_.start_=M.indptr;lp.a_matrix_.index_=M.indices;lp.a_matrix_.value_=M.data
    h.passModel(lp);h.setOptionValue('solver','ipm');h.setOptionValue('run_crossover','off');h.setOptionValue('threads',1);h.run()
    return h.getInfo().objective_function_value-(2*n-7),nv,nr,h.modelStatusToString(h.getModelStatus())
if __name__=='__main__':
    n=int(sys.argv[1]);d=int(sys.argv[2]);kw=eval('dict('+(sys.argv[3] if len(sys.argv)>3 else '')+')')
    for k,r in shapes(n).items():
        t0=time.time();print(n,k,run(r,n,d,**kw),round(time.time()-t0,1),flush=True)
