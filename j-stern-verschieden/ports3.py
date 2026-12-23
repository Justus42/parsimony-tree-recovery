import sys,time,itertools
from ports import responses,XY,trees,fit,J,linprog,sp,comb,np
from lpj import cher,rm,relab,leaves
from lp import canon
def forests(lv,ports):
    for asg in itertools.product(range(ports),repeat=len(lv)):
        g=[[l for l,a in zip(lv,asg) if a==p] for p in range(ports)]
        for ch in itertools.product(*[[None] if not x else trees(x) for x in g]): yield ch
def build3(m,resp,n0,Kmax,Zt,ks=None,hyJ=True,exa=1,low=True,want=("P","J"),keep=False,maxsame=None):
    t0=time.time();R=len(resp);X_=list(itertools.product((1,-1),repeat=m));G=np.array(resp,dtype=np.int64) # R x 2^m
    ys=list(itertools.product((1,-1,0),repeat=m));iy={y:i for i,y in enumerate(ys)}
    GM=np.stack([G[:,[i for i,x in enumerate(X_) if all(b==0 or a==b for a,b in zip(x,y))]].min(1) for y in ys],1) # R x 3^m
    X,Y=XY(n0);dz=n0//2+1;pad=lambda p:(p+[0]*dz)[:dz];X=pad(X);Y=pad(Y);KF=dz+2*m+2
    NV=dz*(2+2*R)
    # functional: arrays rx[e], ry[e], P[e,g], O[e,g]
    fc={}
    def fits(Z,mm):
        if (Z,mm) not in fc: fc[(Z,mm)]=[fit(Z,x) for x in itertools.product((1,-1),repeat=mm)]
        return fc[(Z,mm)]
    def func(Z,f,mm):
        E=m+2+m;rx=np.zeros(E);ry=np.zeros(E);P=np.zeros((E,R));O=np.zeros((E,R))
        ZT=fits(Z,mm) if Z is not None else [(0,0)]
        FT=[fits(q,mm) if q is not None else None for q in f]
        for i in range(2**mm):
            u,t=ZT[i];ms=tuple(0 if q is None else q[i][0] for q in FT);sc=sum(0 if q is None else q[i][1] for q in FT)
            gv=GM[:,iy[ms]]+sc
            c=t+J(u,1);rx[c]+=2;P[c]+=2*(gv-c)
            c=t;ry[c]+=1;O[c]+=gv-c
        return rx,ry,P,O
    def comb_rows(F,W):  # W: rows x KF weight over total exponent -> rows x NV
        rx,ry,P,O=F;E=len(rx);n=W.shape[0];out=np.zeros((n,NV))
        for e in range(E):
            w=W[:,e:e+dz]  # weight for z^{e+d}
            if w.shape[1]<dz: w=np.pad(w,((0,0),(0,dz-w.shape[1])))
            if rx[e]: out[:,:dz]+=w*rx[e]
            if ry[e]: out[:,dz:2*dz]+=w*ry[e]
            if P[e].any(): out[:,2*dz:2*dz+R*dz]+=(P[e][None,:,None]*w[:,None,:]).reshape(n,-1)
            if O[e].any(): out[:,2*dz+R*dz:]+=(O[e][None,:,None]*w[:,None,:]).reshape(n,-1)
        return out
    def wt(a,k): return np.array([comb(a,k-j)*2.0**(k-j) if 0<=k-j<=a else 0. for j in range(KF)])
    def ka(mm,klist,exa):
        n=n0+mm
        return [(k,a) for k in klist for a in range(max(0,-(-(3*k+3-n)//2)),max(0,-(-(3*k+3-n)//2))+1+exa)]
    def sub(Z,f,c):
        Z2=rm(Z,c);f2=tuple(None if q is None else rm(q,c) for q in f)
        lv=[] if Z2 is None else sorted(leaves(Z2));mp={l:i for i,l in enumerate(lv)}
        return (None if Z2 is None else relab(Z2,mp)),tuple(None if q is None else relab(q,mp) for q in f2),len(lv)
    H=[];EQ=[];tf=tuple(range(m));cum=np.tril(np.ones((KF,KF)));one=np.ones((1,KF))
    def addH(rows):
        q=np.abs(rows).max(1);ok=q>0;H.append(sp.csr_matrix(rows[ok]/q[ok][:,None]))
    for mm in range(0,m+1):
        Zs=[None] if mm==0 else ([Zt] if mm==m else trees(list(range(mm))));seen=set();fl=[(None,)*m] if mm==0 else list(forests(list(range(mm)),m))
        for Z in Zs:
            c=canon(Z) if Z is not None else 0
            if c in seen: continue
            seen.add(c)
            for f in fl:
                same=mm<m or any(q is not None and not isinstance(q,int) and set(cher(q))&set(cher(Zt)) for q in f)
                if mm==m and not same and f!=tf: continue
                F=func(Z,f,mm)
                addH(comb_rows(F,cum));r=comb_rows(F,one);q=np.abs(r).max()
                if q>0: EQ.append(r[0]/q)
                if same:
                    L=ka(mm,range(1,Kmax+1),exa);A=comb_rows(F,np.array([wt(a,k) for k,a in L]));addH(A)
                    if hyJ and Z is not None:
                        for ch in cher(Z):
                            B=comb_rows(func(*sub(Z,f,ch)),np.array([wt(a+1,k) for k,a in L]));addH(A-B)
    H=sp.vstack(H).tocsr()
    # dedupe
    h=np.round(H@np.random.default_rng(0).random(NV),9);_,ix=np.unique(h,return_index=True);H=H[ix]
    EQ=np.array(EQ);h=np.round(EQ@np.random.default_rng(0).random(NV),9);_,ix=np.unique(h,return_index=True);EQ=EQ[ix]
    r=[];c=[]
    for d in range(dz):
        for g in range(R): r+= [d,dz+d];c+=[dz*(2+g)+d,dz*(2+R+g)+d]
    E=sp.vstack([sp.csr_matrix((np.ones(len(r)),(r,c)),shape=(2*dz,NV)),sp.csr_matrix(EQ)]).tocsr();be=np.r_[X,Y,np.zeros(len(EQ))].astype(float)
    ub=np.full(NV,np.inf);lb=np.zeros(NV);lb[:2*dz]=-np.inf
    if low:
        lb[0]=lb[dz]=0;ub[0]=ub[dz]=0
        for g,v in enumerate(resp):
            ok=v[0]==0 and all(v[X_.index(tuple(-1 if j==i else 1 for j in range(m)))]==1 for i in range(m))
            if not ok: ub[dz*(2+g)]=0
    res=[];FT=func(Zt,tf,m)
    if keep: return H,E,be,lb,ub,FT,comb_rows,wt,ka
    print("   setup",H.shape,E.shape,round(time.time()-t0,1),"s",flush=True)
    for tg in want:
        for ch in ([None] if tg=="P" else cher(Zt)):
            for k,a in ka(m,ks or range(1,Kmax+1),0):
                v=comb_rows(FT,wt(a,k)[None])[0]
                if ch: v=v-comb_rows(func(*sub(Zt,tf,ch)),wt(a+1,k)[None])[0]
                q=np.abs(v).max();t=time.time()
                o=linprog(v/q,A_ub=-H,b_ub=np.zeros(H.shape[0]),A_eq=E,b_eq=be,bounds=np.c_[lb,ub],method="highs",options=dict(time_limit=250))
                res.append((tg,k,a,n0+m+2*a-3*k-3,o.status,None if o.x is None else round(o.fun*q,2)))
    return res
if __name__=="__main__":
    m=int(sys.argv[1]);Km=int(sys.argv[3]);ks=list(map(int,sys.argv[4].split(","))) if len(sys.argv)>4 else None
    resp=responses(m,7,60000 if m<4 else 400000);print("m",m,"responses",len(resp),flush=True)
    for Zt in {2:[(0,1)],3:[((0,1),2)],4:[((0,1),(2,3)),(((0,1),2),3)]}[m]:
        for n0 in map(int,sys.argv[2].split(",")):
            t=time.time();r=build3(m,resp,n0,Km,Zt,ks,want=sys.argv[5] if len(sys.argv)>5 else "PJ")
            print(Zt,"n",n0+m,*r,round(time.time()-t,1),"s",flush=True)
