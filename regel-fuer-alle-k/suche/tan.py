"""tangent LP: pseudo solutions that differ from the identity by at most 1 (mixtures).  u_x = weight of s=t+1, d_x = weight of s=t-1.
u_x<=u_y for neighbours y with t(y)=t(x)-1, d_x<=d_y for t(y)=t(x)+1; u=0 where t=w, d=0 where t=1."""
import numpy as np,scipy.sparse as sp,sys,time,os
from full import hsolve,Shape
import sym
def tsolve(A,B,k,R,agg=None,ret=False,tl=900,hs=None,gam=0.,solver=None,verbose=False,obj='c'):
    n=A.n;L=n//2+1;same=A is B
    # variable index: active u, d
    V=[];nv=0
    for s in (A,B):
        a=s.E[:,0];b=s.E[:,1];dn=s.T[b]==s.T[a]-1
        u=(s.T<s.W);d=(s.T>1)
        while True:                      # propagate zeros
            u2=u.copy();u2[a[dn&~u[b]]]=False
            d2=d.copy();d2[b[dn&~d[a]]]=False      # b lower, a upper: d_b<=d_a
            if (u2==u).all() and (d2==d).all(): break
            u,d=u2,d2
        iu=np.full(s.N,-1);iu[u]=nv+np.arange(u.sum());nv+=u.sum();id_=np.full(s.N,-1);id_[d]=nv+np.arange(d.sum());nv+=d.sum()
        e1=dn&u[a]&(iu[b]>=0);e2=dn&d[b]
        V.append((iu,id_,np.column_stack([iu[a[e1]],iu[b[e1]]]),np.column_stack([id_[b[e2]],id_[a[e2]]])))
    I=[];J=[];X=[]
    hs=hs or {}
    for wi,s in enumerate((A,B)):
        iu,id_=V[wi][:2]
        for D in R:
            h=hs.get((wi if not same else 0,D))
            if h is None: h=sp.csr_matrix(s.hist(D));hs[(wi if not same else 0,D)]=h
            h=h.tocoo();ri,ci,cn=h.row,h.col,h.data;a,wx=ci//L,ci%L;wy=s.W[ri];t=s.T[ri];cn=cn*s.size[ri]
            for sg,ix in ((1,iu),(-1,id_)):
                m=ix[ri]>=0
                for b,q in ((t+sg,1),(t,-1)):
                    f=(q if wi==0 else -q)
                    key=(agg or ident)(D,a[m],b[m],wx[m],wy[m],k,L) if wi==0 else (agg or ident)(D,b[m],a[m],wy[m],wx[m],k,L)
                    I.append(key);J.append(ix[ri][m]);X.append(f*cn[m])
    I=np.concatenate(I);u,I=np.unique(I,return_inverse=True);Aeq=sp.coo_matrix((np.concatenate(X).astype(float),(I,np.concatenate(J))),shape=(len(u),nv)).tocsr();Aeq.eliminate_zeros()
    keep=np.diff(Aeq.indptr)>0;Aeq=Aeq[keep];u=u[keep]
    # column scaling by orbit size: var -> size-weighted; row scaling
    iu,id_=V[0][:2];ob=np.zeros(nv);c=np.zeros(nv);r=(A.T==k)&(iu>=0);ob[iu[r]]=A.size[r];r=(A.T==k)&(id_>=0);ob[id_[r]]=-A.size[r].astype(float);r=(A.T==k-1)&(iu>=0);c[iu[r]]=A.size[r]
    ii=[];jj=[];vv=[];q=0
    for v in V:
        for e in v[2:]:
            if len(e): e=np.unique(e,axis=0);m=len(e);ii+=[np.arange(q,q+m)]*2;jj+=[e[:,0],e[:,1]];vv+=[np.ones(m),-np.ones(m)];q+=m
    Aub=sp.coo_matrix((np.concatenate(vv),(np.concatenate(ii),np.concatenate(jj))),shape=(q,nv)).tocsr()
    mx=np.maximum(abs(Aeq).max(axis=1).toarray().ravel(),1);Aeq=sp.diags(1/mx)@Aeq;sc=A.size.max()
    M=sp.vstack([Aeq,sp.csr_matrix(c[None]/sc)]).tocsr();be=np.zeros(M.shape[0]);be[-1]=1
    if verbose: print('vars',nv,'eq',M.shape[0],'ub',q,flush=True)
    z=hsolve(ob/sc,Aub,M,be,tl=tl)
    if ret: return z,V,Aeq,u,mx
    return z.fun if z.status==0 else z.message
def ident(D,a,b,x,y,k,L): return D*L**4+a*L**3+b*L**2+x*L+y
if __name__=='__main__':
    nm,k=sys.argv[1],int(sys.argv[2]);t=time.time();s=sym.Sym(sym.SH[nm])
    for r in eval(sys.argv[3]): print(nm,'n',s.n,'k',k,'orbits',s.N,'R',r,'tangent E/c =',tsolve(s,s,k,r,verbose=True),'%.0fs'%(time.time()-t),flush=True)
