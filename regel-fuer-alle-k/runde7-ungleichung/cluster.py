"""Local perturbations of l(.,T) on a cluster B (rooted tree, m leaves) of a big tree; the rest R enters only through its Fitch state
st in {1,2,3} (sets {0},{1},{0,1}) and its length.  Tangent LP: u = weight of +1, d = weight of -1 on (x_B, st).
Pair statistics are required to agree for every pair of rest states separately, so a solution works for EVERY rest."""
import sys,itertools,numpy as np,scipy.sparse as sp,time
sys.path.insert(0,'/tmp/w/regel')
from full import hsolve
INF=99
def costs(tree,x):
    """(cost with root colour 0, with root colour 1)"""
    if isinstance(tree,int): b=x>>tree&1;return np.where(b==0,0,INF),np.where(b==1,0,INF)
    a,b=costs(tree[0],x),costs(tree[1],x)
    f=lambda c,i:np.minimum(c[i],c[1-i]+1)
    return f(a,0)+f(b,0),f(a,1)+f(b,1)
def lv(t): return [t] if isinstance(t,int) else lv(t[0])+lv(t[1])
def restmoves():
    out=set()
    for t in [((0,1),2),(((0,1),2),3),((0,1),(2,3)),((((0,1),2),3),4),(((0,1),(2,3)),4),((((0,1),(2,3)),4),5)]:
        n=len(lv(t));x=np.arange(1<<n);c0,c1=costs(t,x);l=np.minimum(c0,c1);st=(c0==l)*1+(c1==l)*2
        for i in range(n):
            y=x^(1<<i);out|=set(zip(st,st[y],l[y]-l))
    return {tuple(map(int,z)) for z in out}
RM=restmoves()
class Cl:
    def __init__(s,tree):
        s.m=m=len(lv(tree));x=np.arange(1<<m);c=costs(tree,x);N=1<<m;s.N=N
        # t for the edge root - rest: rest colour set st, cost 1 if colours differ
        t=np.zeros((4,N),int)
        e=lambda j:np.minimum(c[j],c[1-j]+1)
        t[1],t[2]=e(0),e(1);t[3]=np.minimum(e(0),e(1));s.t=t;p=sum(x>>i&1 for i in range(m));s.p=p;q=m-p
        s.hi=np.stack([p*0,np.minimum(p,q+1),np.minimum(p+1,q),np.minimum(p,q)]);s.lo=np.stack([p*0,1*(p>0),1*(q>0),1*((p>0)&(q>0))])
def rest(r):
    """coefficients of the rest with r leaves by state, any shape (caterpillar used): dict st -> list of ints"""
    # g1 = state {0}, g3 = both
    g1=[1];g3=[0]
    def mul(a,b):
        o=[0]*(len(a)+len(b)-1)
        for i,u in enumerate(a):
            for j,v in enumerate(b): o[i+j]+=u*v
        return o
    def add(*L):
        o=[0]*max(map(len,L))
        for a in L:
            for i,v in enumerate(a): o[i]+=v
        return o
    for _ in range(r-1):  # add a leaf: {0}x{0}->0 ; {0}x3->0 ; {0}x{1}->3 cost 1
        n1=add(g1,g3);n3=[0]+[2*v for v in g1];g1,g3=n1,n3
    return {1:g1,2:g1,3:g3}
def lp(A,k,n,rad=2,sub=False,B=None,tl=100,ret=False):
    B=B or A;N=A.N;L=60;idx=lambda sgn,wd,st,x:((wd*2+sgn)*3+st-1)*N+x;nv=12*N;I=[];J=[];X=[];x=np.arange(N);m=A.m
    masks={0:[0],1:[1<<i for i in range(m)],2:[1<<i|1<<j for i in range(m) for j in range(i)]}
    off=5
    def canon(D,s1,s2,a,b,p1,p2):
        f={1:2,2:1,3:3};k1=((((D*4+s1)*4+s2)*30+a+off)*30+b+off)*20+p1;k1=k1*20+p2;k2=((((D*4+f[s1])*4+f[s2])*30+a+off)*30+b+off)*20+(m-p1);k2=k2*20+m-p2;return np.minimum(k1,k2)
    for wd,s in ((0,A),(1,B)):
        for D in range(rad+1):
            for mk in masks[D]:
                y=x^mk              # x: unchanged value, y: changed value
                for s1 in (1,2,3):
                    for s2 in ((1,2,3) if D<2 and rad>D else (s1,)):
                        for sgn,e in ((0,1),(1,-1)):
                            a,b=s.t[s1][x],s.t[s2][y]
                            for bb,q in ((b+e,1),(b,-1)):
                                key=canon(D,s1,s2,a,bb,s.p[x],s.p[y]) if wd==0 else canon(D,s2,s1,bb,a,s.p[y],s.p[x])
                                I.append(key);J.append(idx(sgn,wd,s2,y));X.append(np.full(N,q if wd==0 else -q))
    I=np.concatenate(I);u,I=np.unique(I,return_inverse=True);S=sp.coo_matrix((np.concatenate(X).astype(float),(I,np.concatenate(J))),shape=(len(u),nv)).tocsr();S.eliminate_zeros();S=S[np.diff(S.indptr)>0]
    zero=np.zeros(nv,bool);E=[]
    for wd,s in ((0,A),(1,B)):
        for st in (1,2,3):
            zero[idx(0,wd,st,x)]|=s.t[st]+1>s.hi[st];zero[idx(1,wd,st,x)]|=s.t[st]-1<s.lo[st]
            nb=[(st,x^(1<<i),0) for i in range(m)]+[(s2,x,dl) for s1,s2,dl in RM if s1==st]
            for s2,y,dl in nb:
                df=dl+s.t[s2][y]-s.t[st][x];assert (abs(df)<=1).all()
                q=df==-1;E.append(np.column_stack([idx(0,wd,st,x)[q],idx(0,wd,s2,y)[q]]));q=df==1;E.append(np.column_stack([idx(1,wd,st,x)[q],idx(1,wd,s2,y)[q]]))
    E=np.unique(np.vstack(E),axis=0);E=E[E[:,0]!=E[:,1]]
    while True:
        z=zero.copy();z[E[zero[E[:,1]],0]]=True
        if (z==zero).all(): break
        zero=z
    R=rest(n-m);sc=float(max(R[1]));co=lambda st,j:np.array([R[st][v]/sc if 0<=v<len(R[st]) else 0. for v in j])
    ob=np.zeros(nv);c=np.zeros(nv)
    for st in (1,2,3): ob[idx(0,0,st,x)]=co(st,k-A.t[st]);ob[idx(1,0,st,x)]=-co(st,k-A.t[st]);c[idx(0,0,st,x)]=co(st,k-1-A.t[st])
    keep=np.nonzero(~zero)[0];pos=np.full(nv,-1);pos[keep]=np.arange(len(keep));E=E[(pos[E[:,0]]>=0)];q=len(E);U=sp.coo_matrix((np.r_[np.ones(q),-np.ones(q)],(np.r_[np.arange(q),np.arange(q)],np.r_[pos[E[:,0]],pos[E[:,1]]])),shape=(q,len(keep))).tocsr()
    S=S[:,keep];S=S[np.diff(S.indptr)>0];M=sp.vstack([S,sp.csr_matrix(c[keep][None])]).tocsr();be=np.zeros(M.shape[0]);be[-1]=1
    z=hsolve(ob[keep],U,M,be,tl=tl)
    if ret: return z,keep,ob,c
    return z.fun if z.status==0 else z.message
if __name__=='__main__':
    T={'c2':(0,1),'l3':((0,1),2),'l4':(((0,1),2),3),'b4':((0,1),(2,3)),'b41':(((0,1),(2,3)),4),'c321':(((0,1),2),(3,4)),'l5':((((0,1),2),3),4),'u6':(((0,1),(2,3)),(4,5)),'c33':(((0,1),2),((3,4),5)),'b61':((((0,1),(2,3)),(4,5)),6),'x7':(((0,1),(2,3)),((4,5),6)),'u62':((((0,1),(2,3)),(4,5)),(6,7)),'l62':((((0,1),(2,3)),(4,5)),6,)and(((((0,1),(2,3)),(4,5)),6),7),'b42':((((0,1),(2,3)),4),((5,6),7)),'u63':((((0,1),(2,3)),(4,5)),((6,7),8)),'u64':((((0,1),(2,3)),(4,5)),((6,7),(8,9))),'l8':(((((((0,1),2),3),4),5),6),7),'k10':((((((0,1),(2,3)),(4,5)),(6,7)),(8,9))),'333':((((0,1),2),((3,4),5)),((6,7),8)),'b8':(((0,1),(2,3)),((4,5),(6,7)))}
    for nm in sys.argv[1].split(','):
        for rad in eval(sys.argv[2]):
            for k in eval(sys.argv[3]):
                t=time.time();v=lp(Cl(T[nm]),k,3*k+3,rad);print(nm,'rad',rad,'k',k,'E/c',v,'k*E/c',None if isinstance(v,str) else round(v*(k-1),4),'%.0fs'%(time.time()-t),flush=True)
