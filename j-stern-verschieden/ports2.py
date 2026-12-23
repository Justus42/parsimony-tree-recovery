import sys,time
from ports import *
from lpj import cher,rm,relab,leaves
from lp import canon
def hascherry(f,ch):
    return any(q is not None and not isinstance(q,int) and ch in cher(q) for q in f)
def build2(m,resp,n0,Kmax,Zt,hyJ=True,exa=1,same=True,eq=True,part=True,ks=None):
    L=LPm(m,resp);R=L.R
    X,Y=XY(n0);dz=n0//2+1;pad=lambda p:(p+[0]*dz)[:dz];X=pad(X);Y=pad(Y);KM=Kmax+1
    KF=dz+2*m+2
    off={'rx':0,'ry':dz}
    for g in range(R): off[('p',g)]=dz*(2+g);off[('o',g)]=dz*(2+R+g)
    NV=dz*(2+2*R);fac=lambda k:2.0 if (k=='rx' or k[0]=='p') else 1.0
    def mat(F):
        r=[];c=[];v=[]
        for k,p in F.items():
            for e,cc in p.items():
                for d in range(dz): r.append(e+d);c.append(off[k]+d);v.append(cc*fac(k))
        return sp.csr_matrix((v,(r,c)),shape=(KF,NV))
    def wt(a,k): return np.array([comb(a,k-j)*2.0**(k-j) if 0<=k-j<=a else 0. for j in range(KF)])
    def rows(A,A2,mm,klist,exa):
        n=n0+mm
        for k in klist:
            a0=max(0,-(-(3*k+3-n)//2))
            for a in range(a0,a0+1+exa):
                r=A.T@wt(a,k)
                if A2 is not None: r=r-A2.T@wt(a+1,k)
                q=np.abs(r).max()
                if q>0: yield r/q,k,a,q
    H=[];EQ=[];cache={}
    def getm(Z,f,mm):
        if (Z,f) not in cache: cache[(Z,f)]=mat(L.functional(Z,f,mm))
        return cache[(Z,f)]
    def sub(Z,f,c):
        Z2=rm(Z,c);f2=tuple(None if q is None else rm(q,c) for q in f)
        lv=[] if Z2 is None else sorted(leaves(Z2));mp={l:i for i,l in enumerate(lv)}
        return (None if Z2 is None else relab(Z2,mp)),tuple(None if q is None else relab(q,mp) for q in f2),len(lv)
    tf=tuple(range(m))
    for mm in range(0,m+1):
        Zs=[None] if mm==0 else trees(list(range(mm)));seen=set()
        for Z in Zs:
            c=canon(Z) if Z is not None else 0
            if c in seen: continue
            seen.add(c)
            if mm==m: Z=Zt; 
            for f in ([(None,)*m] if mm==0 else rooted_forests(list(range(mm)),m)):
                A=getm(Z,f,mm)
                if part:
                    cs=np.cumsum(A.toarray(),axis=0)
                    for r in cs:
                        q=np.abs(r).max()
                        if q>0: H.append(r/q)
                if eq:
                    r=np.asarray(A.sum(axis=0)).ravel();q=np.abs(r).max()
                    if q>0: EQ.append(r/q)
                if mm<m or (same and any(hascherry(f,ch) for ch in cher(Zt))):
                    for r,k,a,q in rows(A,None,mm,range(1,Kmax+1),exa): H.append(r)
                    if hyJ and Z is not None:
                        for ch in cher(Z):
                            Z2,f2,m2=sub(Z,f,ch)
                            for r,k,a,q in rows(A,getm(Z2,f2,m2),mm,range(1,Kmax+1),exa): H.append(r)
            if mm==m: break
    H=np.unique(np.round(np.array(H),12),axis=0)
    E=np.zeros((2*dz,NV));be=np.zeros(2*dz)
    for d in range(dz):
        for g in range(R): E[d,off[('p',g)]+d]=1;E[dz+d,off[('o',g)]+d]=1
        be[d]=X[d];be[dz+d]=Y[d]
    if EQ: EQ=np.unique(np.round(np.array(EQ),12),axis=0);E=np.vstack([E,EQ]);be=np.r_[be,np.zeros(len(EQ))]
    bnd=[(None,None)]*(2*dz)+[(0,None)]*(NV-2*dz)
    Hs=sp.csr_matrix(-H);Es=sp.csr_matrix(E);res=[]
    AT=getm(Zt,tf,m)
    def go(r,q,tag):
        o=linprog(r,A_ub=Hs,b_ub=np.zeros(H.shape[0]),A_eq=Es,b_eq=be,bounds=bnd,method="highs")
        res.append((tag,o.status,None if o.status else round(o.fun*q,2)))
    for r,k,a,q in rows(AT,None,m,ks or range(1,Kmax+1),0): go(r,q,("P",k,a,n0+m+2*a-3*k-3))
    for ch in cher(Zt):
        Z2,f2,m2=sub(Zt,tf,ch)
        for r,k,a,q in rows(AT,getm(Z2,f2,m2),m,ks or range(1,Kmax+1),0): go(r,q,("J",k,a,n0+m+2*a-3*k-3))
    return res,H.shape
if __name__=="__main__":
    m=int(sys.argv[1]);n0s=list(map(int,sys.argv[2].split(",")));Km=int(sys.argv[3]);ks=list(map(int,sys.argv[4].split(","))) if len(sys.argv)>4 else None
    resp=responses(m,7,60000 if m<4 else 300000);print("m",m,"response functions",len(resp),flush=True)
    for Zt in {2:[(0,1)],3:[((0,1),2)],4:[((0,1),(2,3)),(((0,1),2),3)]}[m]:
        for n0 in n0s:
            t=time.time();r,sh=build2(m,resp,n0,Km,Zt,ks=ks)
            print(Zt,"n",n0+m,sh,*r,round(time.time()-t,1),"s",flush=True)
