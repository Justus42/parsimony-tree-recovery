"""S-free LP for symmetric trees with many leaves: works on orbit representatives only, never on all 2^n characters.
Same unknowns and facts as ../neuer-zugang/nebenrechnungen/cutting.py without (m): levels = (a),(b),(c),(e); deck = levels + (d); pairs = deck + (d2).
usage: sfree_orbits.py n12|bal18|schnee18|n24 K levels|deck|pairs SECONDS"""
import os, sys; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'neuer-zugang'))
import time
import numpy as np
from certify import LP,mix,SEED,U64,sizes
def size(t): return 1 if isinstance(t,int) else sum(map(size,t))
def lab(t,c=None):
    c=c if c is not None else [0]
    if isinstance(t,int): c[0]+=1;return c[0]-1
    return tuple(lab(u,c) for u in t)
c2=(0,0);c4=(c2,c2);c6=(c4,c2);c8=(c4,c4);c3=(c2,0)
TREES={'n12':(c4,c4,c4),'schnee18':(c6,c6,c6),'bal18':(c8,c8,c2),'n24':(c8,c8,c8),'n21':((c4,c3),)*3,'n24b':((c6,c6),c6,c6),'n30':((c8,c2),)*3,'n36':((c6,c6),)*3}
class Orb:
    def __init__(s,tree):
        s.tree=lab(tree);s.n=n=size(tree);reps,w=s.gen(s.tree);z=np.zeros((len(reps),n),np.uint8);z[:]=reps
        k=s.key(z);u,first,inv=np.unique(k,return_index=True,return_inverse=True);s.k=u;s.rep=z[first];s.w=np.bincount(inv,weights=w).astype(np.int64);s.m=len(u)
        assert s.w.sum()==1<<n
        L,_=s.fitch(s.tree,s.rep);s.t=L;assert [int(s.w[L==j].sum()) for j in range(n//2+1)]==sizes(n)
        pc=s.rep.sum(1);s.cap=np.minimum(np.minimum(pc,n-pc),n//2).astype(int)
    def fitch(s,t,x):
        if isinstance(t,int): return np.zeros(len(x),int),1+x[:,t].astype(int)
        L,a=s.fitch(t[0],x)
        for u in t[1:]:
            M,b=s.fitch(u,x);i=a&b;L=L+M+(i==0);a=np.where(i==0,3,i)     # trivalent root handled as binary: same length
        return L,a
    def h(s,t,x,perm):
        if isinstance(t,int): return mix(SEED[perm[x[:,t]]])
        z=U64(0)
        for u in t: z=z+mix(s.h(u,x,perm)+U64(12345))
        return mix(z)
    def key(s,x): return np.minimum(s.h(s.tree,x,np.array([0,1,2])),s.h(s.tree,x,np.array([1,0,2])))
    def gen(s,t):
        if isinstance(t,int): e=np.zeros((2,s.n),np.uint8);e[1,t]=1;return e,np.ones(2)
        r,w=s.gen(t[0])
        for q,u in enumerate(t[1:],2):
            a,v=s.gen(u);r=(r[:,None]+a[None]).reshape(-1,s.n);w=(w[:,None]*v[None]).ravel()
            k=s.h(t[:q],r,np.array([0,1,2]));_,f,i=np.unique(k,return_index=True,return_inverse=True);r=r[f];w=np.bincount(i,weights=w)
        return r,w
    def o(s,x):
        k=s.key(x);i=np.searchsorted(s.k,k);assert (s.k[i]==k).all();return i
    def flip(s,x,*I):
        x=x.copy()
        for i in I: x[np.arange(len(x)),i]^=1
        return x
    def build(s):
        n,m=s.n,s.m;R=s.rep;s.nb=np.stack([s.o(s.flip(R,i)) for i in range(n)],1);P=[];FK=[];FW=[];FE=[];FC=[]
        ek=[]
        for i in range(n): y=R.copy();y[:,i]=2;ek.append(s.key(y))
        ek=np.stack(ek,1);u,f,inv=np.unique(ek.ravel(),return_index=True,return_inverse=True);inv=inv.reshape(m,n);s.ne=len(u);s.eix=inv
        s.ea=f//n;s.eb=s.nb[s.ea,f%n];s.ew=np.bincount(inv.ravel(),weights=np.repeat(s.w,n)).astype(np.int64)//2
        lc=np.unique(s.key(np.where(np.eye(n,dtype=int)==1,1,2).astype(np.uint8)),return_inverse=True)[1];s.lc=lc;s.ec=lc[f%n]
        pk=np.full((n*n,n),2,np.uint8)
        for i in range(n):
            for l in range(n): pk[i*n+l,[i,l]]=1
        pcl=s.key(pk).reshape(n,n)
        for i in range(n):
            for l in range(i):
                y=R.copy();y[:,[i,l]]=2;FK.append(s.key(y));FW.append(s.w)
                e1=s.eix[:,i];e2=s.eix[:,l];x2=s.nb[:,l]
                # other two edges of the square: rep with l flipped, delete i  /  i flipped, delete l
                y=s.flip(R,l);y[:,i]=2;e3=np.searchsorted(u,s.key(y));y=s.flip(R,i);y[:,l]=2;e4=np.searchsorted(u,s.key(y))
                FE.append(np.stack([e1,e3,e2,e4],1));FC.append(np.full(m,pcl[i,l]))
                q=R[:,i]==R[:,l];z=np.nonzero(q)[0];P.append(np.stack([z,s.o(s.flip(R[z],i,l)),s.nb[z,i],s.nb[z,l]],1))
        q=np.concatenate(P);q=np.concatenate([np.sort(q[:,:2],1),np.sort(q[:,2:],1)],1);q=np.unique(q,axis=0);s.q=q[(q[:,0]!=q[:,2])|(q[:,1]!=q[:,3])]
        fk=np.concatenate(FK);_,f,inv=np.unique(fk,return_index=True,return_inverse=True);s.nf=len(f);s.fw=np.bincount(inv,weights=np.concatenate(FW)).astype(np.int64)//4
        s.fe=np.concatenate(FE)[f];pc=np.concatenate(FC)[f];pu,s.fc=np.unique(pc,return_inverse=True);iu=np.tril_indices(n,-1);s.pn=np.array([(pcl[iu]==p).sum() for p in pu])
def lp(S,k,deck,pairs,cuts=None):
    n,m,K=S.n,S.m,S.n//2;w,t,q=S.w,S.t,S.q;ne,nf=S.ne,S.nf;a=np.arange(m);J=range(1,K+1);z=len(q)
    P=LP(m*K+(ne*K if deck else 0)+(nf*K if pairs else 0));X=lambda o,j:o*K+j-1;M=lambda e,j:m*K+e*K+j-1;N=lambda f,j:(m+ne)*K+f*K+j-1
    P.u[:m*K]=np.stack([(S.cap>=j).astype(np.int64) for j in J],1).ravel()
    for j in range(1,K): P.rows(m,np.tile(a,2),np.concatenate([X(a,j+1),X(a,j)]),np.repeat([1,-1],m),0,False)
    b=np.nonzero(S.cap>0)[0];P.rows(len(b),np.arange(len(b)),X(b,1),1,1,True)
    f=np.arange(z);P.rows(z,np.tile(f,4*K),np.concatenate([X(q[:,c],j) for c in range(4) for j in J]),np.repeat([1]*(2*K)+[-1]*(2*K),z),0,False)
    e=np.unique(np.stack([np.repeat(a,n),S.nb.ravel()],1),axis=0);g=np.arange(len(e))
    for j in range(1,K): P.rows(len(e),np.tile(g,2),np.concatenate([X(e[:,0],j+1),X(e[:,1],j)]),np.repeat([1,-1],len(e)),0,False)
    for j in J: P.rows(1,0*a,X(a,j),w,int(w[t>=j].sum()),True)
    P.rows(1,np.zeros(m*K,int),np.arange(m*K),np.repeat(w*t,K),int((w*t*t).sum())-2,False)
    if deck:
        N1=sizes(n-1);e=np.arange(ne)
        for j in J:
            for v in (S.ea,S.eb):
                P.rows(ne,np.tile(e,2),np.concatenate([M(e,j),X(v,j)]),np.repeat([1,-1],ne),0,False)
                if j<K: P.rows(ne,np.tile(e,2),np.concatenate([M(e,j),X(v,j+1)]),np.repeat([-1,1],ne),0,False)
            P.rows(ne,np.tile(e,3),np.concatenate([X(S.ea,j),X(S.eb,j),M(e,j)]),np.repeat([1,1,-1],ne),1,False)
            for c in range(S.lc.max()+1): y=np.nonzero(S.ec==c)[0];P.rows(1,0*y,M(y,j),S.ew[y],int((S.lc==c).sum())*sum(N1[j:]),True)
    if pairs:
        N2=sizes(n-2);f=np.arange(nf)
        for j in J:
            for c in range(4):
                P.rows(nf,np.tile(f,2),np.concatenate([N(f,j),M(S.fe[:,c],j)]),np.repeat([1,-1],nf),0,False)
                if j<K: P.rows(nf,np.tile(f,2),np.concatenate([N(f,j),M(S.fe[:,c],j+1)]),np.repeat([-1,1],nf),0,False)
            for c in (0,2): P.rows(nf,np.tile(f,3),np.concatenate([M(S.fe[:,c],j),M(S.fe[:,c+1],j),N(f,j)]),np.repeat([1,1,-1],nf),1,False)
            for c in range(len(S.pn)): y=np.nonzero(S.fc==c)[0];P.rows(1,0*y,N(y,j),S.fw[y],int(S.pn[c])*sum(N2[j:]),True)
    if cuts is not None and len(cuts):
        r=np.arange(len(cuts));P.rows(len(cuts),np.tile(r,7*K),np.concatenate([X(cuts[:,c],j) for c in range(7) for j in J]),np.repeat([1]*(4*K)+[-1]*(3*K),len(cuts)),0,False)
    P.c[:m*K]=np.repeat(np.where(t==k,w,0),K);P.c0=-k*int(w[t==k].sum());return P
if __name__=='__main__':
    nm,k=sys.argv[1],int(sys.argv[2]);mode=sys.argv[3];lim=float(sys.argv[4]);t0=time.time();S=Orb(TREES[nm]);print(nm,'n',S.n,'orbits',S.m,flush=True);S.build()
    print('squares',len(S.q),'edges',S.ne,'faces',S.nf,'%.0fs'%(time.time()-t0),flush=True)
    P=lp(S,k,mode in('deck','pairs'),mode=='pairs')
    val,b=P.solve(lim);Nk=sizes(S.n)[k];print(nm,k,mode,'LP',val,'exact bound',b,'LP/N_k',val/Nk,'%.0fs'%(time.time()-t0),flush=True)
