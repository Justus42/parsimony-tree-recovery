"""one table for several k: keys use a-k, b-k (clipped), dw; stats divided by n (D=1), C(n,2) (D=2)"""
import sys;from sparse import *
import itertools
def key(kind):
    """kind = lo_hi_m0_m12 : window a-k in [-lo,hi], D=0 uses min(L-w,m0), D>0 uses min(L-w_x,m12) (x = where t is read)"""
    lo,hi,m0,m1=map(int,kind.split('_'))
    def f(D,a,b,x,y,k,L):
        c=lambda v:np.clip(v-k,-lo,hi)+lo;H=L-1
        m=np.minimum(H-x,m0) if D==0 else np.minimum(H-x,m1)
        return ((D*20+c(a))*20+c(b))*200+(y-x+3)*20+m
    return f
def idstat(s,k,R,kf):
    """statistics of the identity (sigma = t)"""
    L=s.n//2+1;I=[];X=[]
    for D in R:
        h=sp.csr_matrix(s.hist(D)).tocoo();a,wx=h.col//L,h.col%L;I.append(kf(D,a,s.T[h.row],wx,s.W[h.row],k,L));X.append(h.data*s.size[h.row])
    I=np.concatenate(I);u,i=np.unique(I,return_inverse=True);return u,np.bincount(i,np.concatenate(X).astype(float))
BASE=20*20*200;BLK=[None]
def norm_(u,n):
    D=u//BASE;return np.where(D==1,1/n,np.where(D==2,2/(n*(n-1)),1.))
def assemble(sh,R,kf):
    par=[]
    for s,k in sh:
        S,u,E,c,U,L=build([s],k,R,kf);z=s.size.max();iu,iv=idstat(s,k,R,kf);par.append((sp.diags(norm_(u,s.n))@S/z,u,E/z,c/z,U,iu,iv*norm_(iu,s.n)/z))
    BLK[0]=[p[0].shape[1] for p in par]
    allu=np.unique(np.concatenate([p[1] for p in par]+[p[5] for p in par]));bl=[]
    for S,u,E,c,U,iu,iv in par:
        P=sp.coo_matrix((np.ones(len(u)),(np.searchsorted(allu,u),np.arange(len(u)))),shape=(len(allu),len(u)));bl.append(P@S)
    ids=np.zeros((len(allu),len(par)))
    for j,p in enumerate(par): ids[np.searchsorted(allu,p[5]),j]=p[6]
    S=sp.hstack(bl).tocsr();E=np.concatenate([p[2] for p in par]);c=np.concatenate([p[3] for p in par]);U=sp.block_diag([p[4] for p in par]).tocsr()
    return allu,S,E,c,U,ids
def cross(sh,R,kf,tl=300,deg=0):
    """deg: table entries are polynomials of this degree in 1/k (times the normalisation)"""
    allu,S,E,c,U,ids=assemble(sh,R,kf)
    if deg:
        # column scale per shape: sizes of blocks from assemble are recovered from the sparsity of U
        blk=BLK[0];f=np.concatenate([np.full(b,1/k) for b,(_,k) in zip(blk,sh)]);g=np.array([1/k for _,k in sh])
        S=sp.vstack([S@sp.diags((4*f-1)**d) for d in range(deg+1)]).tocsr();ids=np.vstack([ids*(4*g-1)**d for d in range(deg+1)])
    m=ids.shape[1];S=sp.hstack([S,sp.csr_matrix(ids),sp.csr_matrix(-ids)]).tocsr();E=np.r_[E,np.zeros(2*m)];c=np.r_[c,np.zeros(2*m)];U=sp.hstack([U,sp.csr_matrix((U.shape[0],2*m))]).tocsr()
    mx=np.maximum(abs(S).max(axis=1).toarray().ravel(),1e-9);M=sp.vstack([sp.diags(1/mx)@S,sp.csr_matrix(c[None])]).tocsr();be=np.zeros(M.shape[0]);be[-1]=1
    z=hsolve(E,U,M,be,tl=tl);return (round(z.fun,5) if z.status==0 else z.message),len(allu),z,allu,mx
if __name__=='__main__':
    sh=[shp(a) for a in sys.argv[1].split(',')]
    for kind in sys.argv[2].split(','):
        for R in eval(sys.argv[3]): print(kind,R,cross(sh,R,key(kind),deg=int(sys.argv[4]) if len(sys.argv)>4 else 0,tl=float(sys.argv[5]) if len(sys.argv)>5 else 500)[:2],flush=True)
