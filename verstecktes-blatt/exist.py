# For each pair (T,S) on n leaves:
#  M*-split for leaf p:  G = W1 + P   (range n+2a>=3k+2)
#  J*-split for T-cherry {i,j}: J = W1(e) + Pos  (range n+2a>=3k+3)
# Report: per-term failures, and pairs where NO leaf (no cherry) has both parts >=0.
import sys
from base import *
from math import comb
n=int(sys.argv[1]); Tlim=int(sys.argv[2]) if len(sys.argv)>2 else 99
N=1<<n; K=n+2
trees=all_trees(n)
L=np.array([fitch_all(t,n) for t in trees],dtype=np.int64)
def onehot(v,mask=None,shift=0):
    H=np.zeros((len(v),K),dtype=np.int64)
    m=np.ones(len(v),bool) if mask is None else mask
    H[np.arange(len(v))[m],v[m]+shift]=1; return H
def rng_bad(G,c):
    # G: (rows,K) ; returns bool per row: any violation of [z^k](1+2z)^a G>=0 for n+2a>=3k+c, k>=1, two smallest a
    bad=np.zeros(G.shape[0],bool)
    for k in range(1,K):
        a0=max(0,-(-(3*k+c-n)//2))
        for a in (a0,a0+1):
            v=sum(comb(a,i)*2**i*G[:,k-i] for i in range(0,k+1) if a>=i)
            bad|=v<0
    return bad
def split_leaf(t,Ls,p,full_t,full_S):
    # t: T lengths (N,), Ls: (M,N) S lengths ; leaf p
    xs=np.arange(N)
    ids0=xs[((xs>>p)&1)==0]; ids1=ids0|(1<<p)
    a,b=t[ids0],t[ids1]; t0=np.minimum(a,b); tstar=a==b; tch=(b<a).astype(np.int8)
    A,B=Ls[:,ids0],Ls[:,ids1]; s0=np.minimum(A,B); sstar=A==B; sch=(B<A).astype(np.int8)
    d=s0-t0[None,:]
    H0=onehot(t0,tstar); H1=onehot(t0,~tstar,1)
    W1=d@(H0+H1)
    E0=onehot(t0); E1=onehot(t0,None,1)
    P=((~sstar)&tstar[None,:]).astype(np.int64)@E0 - (sstar&(~tstar)[None,:]).astype(np.int64)@E1 \
      + ((~sstar)&(~tstar)[None,:]&(sch!=tch[None,:])).astype(np.int64)@(E0-E1)
    return W1,P,t0,s0
def delta(t,Ls):
    H=onehot(t); return (Ls-t[None,:])@H
res=dict(pairs=0,M_G=0,M_W1=0,M_P=0,M_noleaf=0,J_G=0,J_W1=0,J_Pos=0,J_nocherry=0,J_nocherry_G=0)
ex={}
for T in shapes(n)[:Tlim]:
    t=fitch_all(T,n)
    same=np.array([splits(S,n)==splits(T,n) for S in trees])
    D=delta(t,L)
    okleaf=np.zeros(len(trees),bool)
    for p in range(n):
        W1,P,t0,s0=split_leaf(t,L,p,t,L)
        D0=(s0-t0[None,:])@onehot(t0)
        G=D-D0
        assert (G==W1+P).all()
        bg,bw,bp=rng_bad(G,2),rng_bad(W1,2),rng_bad(P,2)
        res['M_G']+=bg[~same].sum(); res['M_W1']+=bw[~same].sum(); res['M_P']+=bp[~same].sum()
        okleaf|=(~bw)&(~bp)
    res['M_noleaf']+=(~okleaf&~same).sum()
    if (~okleaf&~same).any() and 'M' not in ex: ex['M']=(T,trees[int(np.where(~okleaf&~same)[0][0])])
    okch=np.zeros(len(trees),bool); okchG=np.zeros(len(trees),bool)
    for (i,j) in cherries(T,n):
        # remove j first (T-j: leaf i plays p), then i
        xs=np.arange(N)
        idsj0=xs[((xs>>j)&1)==0]; idsj1=idsj0|(1<<j)
        t1=np.minimum(t[idsj0],t[idsj1]); S1=np.minimum(L[:,idsj0],L[:,idsj1])  # lengths on X-j, indexed by y' (bit j = 0)
        # now leaf i in the (n-1)-leaf world, but keep n-bit indexing with bit j zero: build compressed index
        m=n-1; keep=[q for q in range(n) if q!=j]
        comp=np.zeros(N>>1,dtype=np.int64)
        for newq,old in enumerate(keep): comp|=((idsj0>>old)&1)<<newq
        order=np.argsort(comp)
        t1c=t1[order]; S1c=S1[:,order]
        inew=keep.index(i)
        # W1 for e = position of i in T-j, computed in the (n-1)-leaf world
        NN=1<<m; xs2=np.arange(NN)
        ids0=xs2[((xs2>>inew)&1)==0]; ids1=ids0|(1<<inew)
        a,b=t1c[ids0],t1c[ids1]; t0=np.minimum(a,b); tstar=a==b
        s0=np.minimum(S1c[:,ids0],S1c[:,ids1]); d=s0-t0[None,:]
        H=np.zeros((len(t0),K),dtype=np.int64)
        H[np.arange(len(t0))[tstar],t0[tstar]]=1; H[np.arange(len(t0))[~tstar],t0[~tstar]+1]=1
        W1=d@H
        D0=d@onehot(t0)
        J=D-(D0+2*np.concatenate([np.zeros((D0.shape[0],1),dtype=np.int64),D0[:,:-1]],1))
        Pos=J-W1
        sub_same=(D0==0).all(1)  # crude: T-ij == S-ij  (advantage zero)
        bj,bw,bp=rng_bad(J,3),rng_bad(W1,3),rng_bad(Pos,3)
        msk=~same
        res['J_G']+=bj[msk].sum(); res['J_W1']+=bw[msk].sum(); res['J_Pos']+=bp[msk].sum()
        okch|=(~bw)&(~bp); okchG|=~bj
    res['J_nocherry']+=(~okch&~same).sum(); res['J_nocherry_G']+=(~okchG&~same).sum()
    if (~okch&~same).any() and 'J' not in ex: ex['J']=(T,trees[int(np.where(~okch&~same)[0][0])])
    res['pairs']+=(~same).sum()
print(n,res); print(ex)
