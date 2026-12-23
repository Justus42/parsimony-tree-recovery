# couplings with D1,D2 single intervals; columns by orbits. fixed families, theta/A range
from cone import *
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
import sys
class Cat:
    def __init__(s,n):
        s.n=n;s.t=lengths(n,cat(n)).astype(np.int16);s.S=Shape(cat(n));s.o=s.S.o;s.full=(1<<n)-1
def ivals(x,n,lo,hi):
    """intervals [u,v) inside [lo,hi) on which x is constant"""
    out=[]
    for u in range(lo,hi):
        c=(x>>u)&1;v=u
        while v<hi and ((x>>v)&1)==c: v+=1;out.append((u,v,c))
    return out
def columns(C,j,fam):
    """fam(kind,x,(u1,v1),(u2,v2)) -> bool filter"""
    n,t,o=C.n,C.t,C.o;cols=set();mask=lambda u,v:(1<<v)-(1<<u)
    for x in C.S.rep:
        x=int(x);tx=t[x]
        if tx not in (j-1,j,j+1): continue
        if tx==j+1:
            for i in range(n):
                if t[x^(1<<i)]==j and fam('S',x,(i,i+1),None): cols.add(('S',o[x],-1,o[x^(1<<i)],-1))
        iv=[(u,v,c,mask(u,v)) for u,v,c in ivals(x,n,0,n)]
        for a,(u1,v1,c1,m1) in enumerate(iv):
            for u2,v2,c2,m2 in iv[a+1:]:
                if u2<v1 or c1!=c2: continue
                W=x^m1^m2;y1=x^m1;y2=x^m2;l=(tx,t[W],t[y1],t[y2])
                if l[0]+l[1]!=l[2]+l[3]: continue
                if l==(j+1,j-1,j,j): k='I'
                elif l==(j,j,j,j): k='N'
                elif sorted(l[:2])==[j,j+1]==sorted(l[2:]): k='M'
                elif l==(j+1,)*4: k='P'
                elif l==(j-1,)*4: k='Q'
                elif sorted(l[:2])==[j-1,j]==sorted(l[2:]): k='L'
                else: continue
                if fam(k,x,(u1,v1),(u2,v2)):
                    l,r=sorted((o[x],o[W])),sorted((o[y1],o[y2]))
                    if l!=r: cols.add((k,*l,*r))
    return sorted(cols)
def solve(C,j,cols,label='',B=None,A=None,theta=False,get=False):
    S=C.S;R=[];K=[];V=[]
    for c,(ty,x,ww,y1,y2) in enumerate(cols):
        for z,v in ((x,1),(ww,1),(y1,-1),(y2,-1)):
            if z>=0: R.append(z);K.append(c);V.append(v)
    u=lambda a:np.where(S.t==a,S.w,0)/S.w[S.t==a].sum()*1.;nc=len(cols)
    for vec,c in ((-u(j-1),nc),(u(j),nc+1)):
        nz=np.nonzero(vec)[0];R+=list(nz);K+=[c]*len(nz);V+=list(vec[nz])
    keep=np.isin(S.t,(j-1,j,j+1))&(S.t>0);M=coo_matrix((V,(R,K)),shape=(S.m,nc+2)).tocsr()[keep];b=u(j+1)[keep];bd=[(0,None)]*(nc+2);res=[];E=None
    if theta: # A=1+B
        from scipy.sparse import vstack,csr_matrix
        e=np.zeros(nc+2);e[nc]=-1;e[nc+1]=1;M=vstack([M,csr_matrix(e)]).tocsr();b=np.append(b,1.)
    if B is not None: bd[nc]=(B,B)
    for i,sg in ((nc,1),(nc,-1),(nc+1,1),(nc+1,-1)):
        c=np.zeros(nc+2);c[i]=sg;r=linprog(c,A_eq=M,b_eq=b,bounds=bd,method='highs')
        res.append(round(float(r.x[i]),4) if r.x is not None else None)
        if theta and i==nc and sg==-1:
            if get: return r.x
            break
    print(C.n,j,label,'cols',nc,'B',res[:2],'A',res[2:],flush=True);return res
if __name__=='__main__':
    for n,j in ((8,1),(9,1),(8,2),(9,2),(10,2),(10,3),(11,3)):
        C=Cat(n);allc=columns(C,j,lambda *a:True)
        for kd in ('IS','ISN','ISNMPQL'): solve(C,j,[c for c in allc if c[0] in kd],kd,theta=True)
