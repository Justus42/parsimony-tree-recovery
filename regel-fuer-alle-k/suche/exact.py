"""exact pseudo solutions for the balance with distances 0 and 1: exact.py NAME K OUT ; T = S = shape"""
import sys,time,numpy as np,scipy.sparse as sp
from fractions import Fraction as F
from flint import fmpq_mat,fmpq,fmpz_mat
import full
from tan import tsolve
from families import shp
from full import hsolve
def run(nm,out,R=(0,1),tl=250):
    s,k=shp(nm);t0=time.time();import tan
    old=tan.hsolve;tan.hsolve=lambda *a,**kw:old(*a,**{**kw,'cross':'on'})
    z,V,Aeq,u,mx=tsolve(s,s,k,list(R),ret=True,tl=tl);tan.hsolve=old
    if z.status: print(nm,z.message);return
    x=z.x;A=(sp.diags(mx)@Aeq).tocsr();A.data=np.round(A.data).astype(np.int64).astype(float);nv=len(x);tol=1e-7*max(1,abs(x).max())
    # merge variables that are equal along tight edges, drop the zero ones
    par=np.arange(nv+1)
    def fd(i):
        while par[i]!=i: par[i]=par[par[i]];i=par[i]
        return i
    E=[e for v in V for e in v[2:] if len(e)];E=np.vstack(E)
    for a,b in E:
        if abs(x[a]-x[b])<tol: par[fd(a)]=fd(b)
    zero={fd(i) for i in range(nv) if x[i]<tol}
    cl={};lab=np.full(nv,-1)
    for i in range(nv):
        f=fd(i)
        if f not in zero: lab[i]=cl.setdefault(f,len(cl))
    m=len(cl);on=lab>=0;P=sp.csr_matrix((np.ones(on.sum()),(np.nonzero(on)[0],lab[on])),shape=(nv,m));C=(A@P).tocsr();C.data=np.round(C.data);C.eliminate_zeros();D=np.unique(np.round(C.toarray()).astype(np.int64),axis=0)
    print(nm,'k',k,'E/c',z.fun,'classes',m,'rows',D.shape,'%.0fs'%(time.time()-t0),flush=True)
    N,r=fmpz_mat([[int(v) for v in row] for row in D]).nullspace() if m else (None,0);print('kernel dimension',r)
    if r<1: return
    B=[[N[i,j] for i in range(m)] for j in range(r)]
    if r==1: y=[F(int(v)) for v in B[0]]
    else:
        X=np.array([[float(v) for v in b] for b in B]).T;xf=np.array([x[lab==j].mean() for j in range(m)]);co=np.linalg.lstsq(X/abs(X).max(0),xf,rcond=None)[0]/abs(X).max(0);y=[sum(F(c).limit_denominator(10**9)*int(b[i]) for c,b in zip(co,B)) for i in range(m)]
    if sum(y)<0: y=[-v for v in y]
    ok=all(v>=0 for v in y);val=[F(0)]*nv
    for i in range(nv):
        if lab[i]>=0: val[i]=y[lab[i]]
    ok&=all(val[a]<=val[b] for a,b in E);Em=c=F(0);iu,id_=V[0][:2]
    for i in range(s.N):
        if s.T[i]==k and iu[i]>=0: Em+=val[iu[i]]*int(s.size[i])
        if s.T[i]==k and id_[i]>=0: Em-=val[id_[i]]*int(s.size[i])
        if s.T[i]==k-1 and iu[i]>=0: c+=val[iu[i]]*int(s.size[i])
    M=0
    for iu,id_ in (V[0][:2],V[1][:2]):
        M=max(M,max([val[i] for i in iu if i>=0]+[0])+max([val[i] for i in id_ if i>=0]+[0]))
    print('signs and order exact:',ok,'E/c =',Em/c,'c at full size =',float(c/M))
    if not ok: return
    den=1;from math import lcm
    for v in y: den=lcm(den,(v/M).denominator)
    with open(out,'w') as h:
        print(s.n,k,den,file=h);print(repr(s.tree).replace(' ',''),file=h)
        for wd in (0,1):
            for nm2,ix in zip('ud',V[wd][:2]):
                for i in np.nonzero(ix>=0)[0]:
                    v=val[ix[i]]/M*den
                    if v: print('ST'[1-wd]if 0 else 'st'[wd],nm2,int(s.u[i]),int(v),file=h)
    print('written',out,'denominator digits',len(str(den)),'%.0fs'%(time.time()-t0),flush=True)
if __name__=='__main__': run(sys.argv[1],sys.argv[2])
