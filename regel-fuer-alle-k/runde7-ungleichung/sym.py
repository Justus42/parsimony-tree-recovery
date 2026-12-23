"""symmetric shapes given as nested tuples of leaf counts; characters are enumerated by orbits, not one by one"""
import numpy as np, itertools, sys, os
def norm(u):
    """abstract shape: 'x' or tuple of shapes (2 children, or 3 at the top)"""
    if u=='x': return 'x'
    return tuple(sorted((norm(v) for v in u),key=str))
def nl(u): return 1 if u=='x' else sum(map(nl,u))
def c2(): return ('x','x')
def B(m): return 'x' if m==1 else (B(m//2),B(m//2))
class Sym:
    def __init__(s,shape):
        s.shape=norm(shape);s.n=n=nl(s.shape);s.cntr=0;s.tree=s.lab(s.shape)
        ids,rep,siz=s.enum(s.shape,s.tree);s.M=len(rep)
        full=np.uint64((1<<n)-1);s.full=full
        idc=s.id(rep^full);me=np.arange(len(rep));keep=me<=idc;zero=s.id(np.zeros(1,np.uint64))[0];keep[min(zero,idc[zero])]=False
        s.map=np.full(len(rep),-1,np.int64);s.map[me[keep]]=np.arange(keep.sum());s.map[idc[keep]]=np.arange(keep.sum())
        s.u=rep[keep];s.size=np.where(idc[keep]==me[keep],siz[keep]//2,siz[keep]);s.N=len(s.u)
        assert s.size.sum()==(1<<(n-1))-1,(s.size.sum(),n)
        s.T=s.score(s.u);s.W=s.wt(s.u);E=[]
        for i in range(n):
            j=s.map[s.id(s.u^np.uint64(1<<i))];ok=j>=0;E.append(np.column_stack([np.nonzero(ok)[0],j[ok]]))
        E=np.vstack(E);E=E[E[:,0]!=E[:,1]];s.E=np.unique(E,axis=0)
    def lab(s,sh):
        if sh=='x': s.cntr+=1;return s.cntr-1
        return tuple(s.lab(v) for v in sh)
    def cnt(s,sh):
        if sh=='x': return 2
        if len(sh)==2: a,b=map(s.cnt,sh);return a*(a+1)//2 if sh[0]==sh[1] else a*b
        a,b,c=map(s.cnt,sh)
        if sh[0]==sh[1]==sh[2]: return a*(a+1)*(a+2)//6
        if sh[0]==sh[1]: return a*(a+1)//2*c
        if sh[1]==sh[2]: return a*(b*(b+1)//2)
        return a*b*c
    def id(s,x): return s._id(s.shape,s.tree,x)
    def _id(s,sh,tr,x):
        if sh=='x': return (x>>np.uint64(tr)&np.uint64(1)).astype(np.int64)
        I=[s._id(a,b,x) for a,b in zip(sh,tr)]
        pr=lambda a,b:(np.maximum(a,b)*(np.maximum(a,b)+1)//2+np.minimum(a,b))
        if len(sh)==2: return pr(*I) if sh[0]==sh[1] else I[0]*s.cnt(sh[1])+I[1]
        if sh[0]==sh[1]==sh[2]:
            a,b,c=np.sort(np.array(I),axis=0);return c*(c+1)*(c+2)//6+b*(b+1)//2+a
        if sh[0]==sh[1]: return pr(I[0],I[1])*s.cnt(sh[2])+I[2]
        if sh[1]==sh[2]: return I[0]*(s.cnt(sh[1])*(s.cnt(sh[1])+1)//2)+pr(I[1],I[2])
        return (I[0]*s.cnt(sh[1])+I[1])*s.cnt(sh[2])+I[2]
    def enum(s,sh,tr):
        if sh=='x': return None,np.array([0,1<<tr],np.uint64),np.array([1,1])
        K=[s.enum(a,b) for a,b in zip(sh,tr)];r=[k[1] for k in K];z=[k[2] for k in K]
        def pair(r1,z1,r2,z2):
            b,a=np.tril_indices(len(r1));return r1[a]|r2[b],z1[a]*z2[b]*np.where(a==b,1,2)
        def prod(r1,z1,r2,z2): return (r1[:,None]|r2[None,:]).ravel(),(z1[:,None]*z2[None,:]).ravel()
        if len(sh)==2: R=pair(r[0],z[0],r[1],z[1]) if sh[0]==sh[1] else prod(r[0],z[0],r[1],z[1])
        elif sh[0]==sh[1]==sh[2]:
            m=len(r[0]);t=[(a,b,c) for c in range(m) for b in range(c+1) for a in range(b+1)];a,b,c=np.array(t).T
            R=(r[0][a]|r[1][b]|r[2][c],z[0][a]*z[1][b]*z[2][c]*np.where((a==b)&(b==c),1,np.where((a==b)|(b==c),3,6)))
        elif sh[0]==sh[1]: R=prod(*pair(r[0],z[0],r[1],z[1]),r[2],z[2])
        elif sh[1]==sh[2]: R=prod(r[0],z[0],*pair(r[1],z[1],r[2],z[2]))
        else: R=prod(*prod(r[0],z[0],r[1],z[1]),r[2],z[2])
        o=s._id(sh,tr,R[0]);assert (o==np.arange(len(o))).all();return None,R[0],R[1]
    def score(s,x):
        def rec(u):
            if isinstance(u,int): return ((x>>np.uint64(u)&np.uint64(1))+np.uint64(1)).astype(np.int8),0
            a,c=rec(u[0])
            for v in u[1:]:
                b,d=rec(v);m=a&b;z=m==0;m[z]=(a|b)[z];a=m;c=c+d+z.astype(int)
            return a,c
        t=s.tree
        if len(t)==3: t=((t[0],t[1]),t[2])
        return rec(t)[1]
    def wt(s,x):
        p=np.zeros(len(x),int)
        for i in range(s.n): p+=(x>>np.uint64(i)&np.uint64(1)).astype(int)
        return np.minimum(p,s.n-p)
    def hist(s,D):
        n=s.n;L=n//2+1;out=np.zeros((s.N,L*L),np.int64)
        for c in itertools.combinations(range(n),D):
            y=s.u^np.uint64(sum(1<<i for i in c));ok=np.nonzero((y!=0)&(y!=s.full))[0];np.add.at(out,(ok,s.score(y[ok])*L+s.wt(y[ok])),1)
        return out
SH={'c8x3':(B(8),B(8),B(8)),'c9x3':((B(8),'x'),)*3,'c10x3':((B(8),c2()),)*3,'U4':((((c2(),c2()),c2()),)*2,)*2,'U3':(((c2(),c2()),c2()),)*3,'b16':B(16),'b32':B(32),
 'U4_3':((((c2(),c2()),c2()),)*2,(((c2(),c2()),c2()),)*2,(c2(),'x')),'t9x3':((((c2(),'x'),(c2(),'x')),(c2(),'x')),)*3,'c12x2':(((B(4),B(4)),B(4)),)*2,'c5x3':((B(4),'x'),)*3,'c7x3':(((B(4),c2()),'x'),)*3}
if __name__=='__main__':
    from full import solve
    import time
    nm,k=sys.argv[1],int(sys.argv[2]);R=eval(sys.argv[3]);t=time.time();s=Sym(SH[nm]);print(nm,'n',s.n,'k',k,'orbits',s.N,flush=True)
    for r in R: print(nm,'n',s.n,'k',k,'R',r,'band',os.environ.get('BAND'),'min E/c =',solve(s,s,k,r,verbose=True),'%.0fs'%(time.time()-t),flush=True)
