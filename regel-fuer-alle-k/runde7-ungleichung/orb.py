"""cluster.py for symmetric clusters: characters of B up to the symmetries of B.  Shapes: 'x' or pairs."""
import sys,itertools,time,numpy as np,scipy.sparse as sp
sys.path.insert(0,'/tmp/w/regel')
from cluster import RM,rest,hsolve
import sym
class OC:
    def __init__(s,shape):
        z=object.__new__(sym.Sym);z.shape=sym.norm(shape);z.n=m=sym.nl(z.shape);z.cntr=0;z.tree=z.lab(z.shape);_,rep,siz=z.enum(z.shape,z.tree);s.z=z;s.m=m;s.rep=rep;s.size=siz.astype(np.int64);s.N=N=len(rep);s.tree=z.tree
        assert s.size.sum()==1<<m
        def costs(t,x):
            if isinstance(t,int): b=(x>>np.uint64(t)&np.uint64(1)).astype(np.int16);return b*99,(1-b)*99
            a,b=costs(t[0],x),costs(t[1],x);f=lambda c,i:np.minimum(c[i],c[1-i]+1);return f(a,0)+f(b,0),f(a,1)+f(b,1)
        c=costs(z.tree,rep);e=lambda j:np.minimum(c[j],c[1-j]+1);t=np.zeros((4,N),np.int64);t[1],t[2]=e(0),e(1);t[3]=np.minimum(e(0),e(1));s.t=t
        p=np.zeros(N,np.int64)
        for i in range(m): p+=(rep>>np.uint64(i)&np.uint64(1)).astype(np.int64)
        s.p=p;q=m-p;s.hi=np.stack([p*0,np.minimum(p,q+1),np.minimum(p+1,q),np.minimum(p,q)]);s.lo=np.stack([p*0,1*(p>0),1*(q>0),1*((p>0)&(q>0))])
    def nb(s,r):
        """(orbit y, orbit x, count) over all x at distance r from the representative of y"""
        if r==0: return np.arange(s.N),np.arange(s.N),np.ones(s.N,np.int64)
        K=[]
        for c in itertools.combinations(range(s.m),r):
            x=s.z.id(s.rep^np.uint64(sum(1<<i for i in c)));K.append(np.arange(s.N)*s.N+x)
        u,c=np.unique(np.concatenate(K),return_counts=True);return u//s.N,u%s.N,c
def lp(A,k,n,rad=2,tl=100,ret=False,wdep=True,cross='off'):
    N=A.N;m=A.m;idx=lambda sgn,wd,st,x:(sgn*3+st-1)*N+x;nv=6*N;I=[];J=[];X=[]
    f=np.array([0,2,1,3]);w=lambda p:p if wdep else 0*p
    def canon(D,s1,s2,a,b,p1,p2):
        def g(s1,s2,p1,p2): return ((((D*4+s1)*4+s2)*30+a+2)*30+b+2)*40**2+p1*40+p2
        return np.minimum(g(s1,s2,w(p1),w(p2)),g(f[s1],f[s2],w(m-p1),w(m-p2)))
    NB={r:A.nb(r) for r in range(max(rad,1)+1)}
    for D in range(rad+1):
        y,x,cn=NB[D];cn=cn*A.size[y]
        for s1 in (1,2,3):
            for s2 in ((1,2,3) if D<2 and rad>D else (s1,)):
                a,b=A.t[s1][x],A.t[s2][y]
                for sgn,e in ((0,1),(1,-1)):
                    for bb,q in ((b+e,1),(b,-1)):
                        k1=canon(D,s1,s2,a,bb,A.p[x],A.p[y]);k2=canon(D,s2,s1,bb,a,A.p[y],A.p[x]);g=k1!=k2   # sigma and tau have the same law
                        I.append(np.minimum(k1,k2)[g]);J.append(idx(sgn,0,s2,y)[g]);X.append((q*cn*np.sign(k2-k1))[g])
    I=np.concatenate(I);u,I=np.unique(I,return_inverse=True);S=sp.coo_matrix((np.concatenate(X).astype(float),(I,np.concatenate(J))),shape=(len(u),nv)).tocsr();S.eliminate_zeros()
    zero=np.zeros(nv,bool);E=[];x0=np.arange(N);yy,xx,_=NB[1]
    for wd in (0,):
        for st in (1,2,3):
            zero[idx(0,wd,st,x0)]|=A.t[st]+1>A.hi[st];zero[idx(1,wd,st,x0)]|=A.t[st]-1<A.lo[st]
            for s2,x,y,dl in [(st,yy,xx,0)]+[(s2,x0,x0,dl) for s1,s2,dl in RM if s1==st]:
                df=dl+A.t[s2][y]-A.t[st][x];assert (abs(df)<=1).all()
                q=df==-1;E.append(np.column_stack([idx(0,wd,st,x)[q],idx(0,wd,s2,y)[q]]));q=df==1;E.append(np.column_stack([idx(1,wd,st,x)[q],idx(1,wd,s2,y)[q]]))
    E=np.unique(np.vstack(E),axis=0);E=E[E[:,0]!=E[:,1]]
    while True:
        z=zero.copy();z[E[zero[E[:,1]],0]]=True
        if (z==zero).all(): break
        zero=z
    R=rest(n-m);sc=float(max(R[1]))*float(A.size.max());co=lambda st,j:np.array([float(R[st][v])/sc if 0<=v<len(R[st]) else 0. for v in j])*A.size
    ob=np.zeros(nv);c=np.zeros(nv)
    for st in (1,2,3): ob[idx(0,0,st,x0)]=co(st,k-A.t[st]);ob[idx(1,0,st,x0)]=-co(st,k-A.t[st]);c[idx(0,0,st,x0)]=co(st,k-1-A.t[st])
    keep=np.nonzero(~zero)[0];pos=np.full(nv,-1);pos[keep]=np.arange(len(keep));E=E[(pos[E[:,0]]>=0)];q=len(E);U=sp.coo_matrix((np.r_[np.ones(q),-np.ones(q)],(np.r_[np.arange(q),np.arange(q)],np.r_[pos[E[:,0]],pos[E[:,1]]])),shape=(q,len(keep))).tocsr()
    S=S[:,keep];S=S[np.diff(S.indptr)>0];mx=abs(S).max(axis=1).toarray().ravel();S=sp.diags(1/mx)@S;M=sp.vstack([S,sp.csr_matrix(c[keep][None])]).tocsr();be=np.zeros(M.shape[0]);be[-1]=1
    z=hsolve(ob[keep],U,M,be,tl=tl,cross=cross);z.shape=(M.shape,q)
    if ret: return z,keep,ob,c,S,mx,E
    return (z.fun if z.status==0 else z.message),z.shape
b=lambda j:'x' if j==1 else (b(j//2),b(j//2))
c=b(2);U6=(b(4),c)
P={'u6':U6,'b8':b(8),'b16':b(16),'u12':(U6,U6),'u6b4':(U6,b(4)),'u12b4':((U6,U6),b(4)),'u12u6':((U6,U6),U6),'b8b8b4':((b(8),b(8)),b(4)),'u12b8':((U6,U6),b(8)),'b16b8':(b(16),b(8)),'u24':((U6,U6),(U6,U6)),'t9':((b(8),'x')),'b8b4':(b(8),b(4)),'v10':((U6,c),c),'v20':(((U6,c),c),((U6,c),c)),'w20':((U6,b(4)),(U6,b(4))),'b32':b(32)}
if __name__=='__main__':
    for nm in sys.argv[1].split(','):
        A=OC(P[nm])
        for rad in eval(sys.argv[2]):
            for k in eval(sys.argv[3]):
                t=time.time();v,sh=lp(A,k,3*k+3,rad,tl=float(sys.argv[4]));print(nm,'m',A.m,'orbits',A.N,sh,'rad',rad,'k',k,'(k-1)E/c',v if isinstance(v,str) else round(v*(k-1),4),'%.0fs'%(time.time()-t),flush=True)
