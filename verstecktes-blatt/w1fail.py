# W1(T,S,e) = sum_y z^{t(y)} (1 if e ambiguous else z) (s(y)-t(y)); hypothesis H1: >=0 for m+2a>=3k+1 (m leaves)
# list failures with number of maximal common blocks
import sys
from base import *
from math import comb
m=int(sys.argv[1]); N=1<<m; K=m+3
trees=all_trees(m)
L=np.array([fitch_all(t,m) for t in trees],dtype=np.int16)
def insert_all(T,lab):
    acc=[]
    def coll(v,path):
        acc.append(path)
        if not isinstance(v,int): coll(v[0],path+(0,)); coll(v[1],path+(1,))
    coll(T,())
    out=[]
    for p in acc:
        if p==(): continue
        def rep(v,path):
            if not path: return (v,lab)
            return (rep(v[0],path[1:]),v[1]) if path[0]==0 else (v[0],rep(v[1],path[1:]))
        out.append(rep(T,p))
    return out
def sides(t,n):
    full=(1<<n)-1; out=set()
    for c in splits(t,n): out.add(c); out.add(full^c)
    return out
def nblocks(T,S,n):
    # number of maximal common pendant subtrees (a single leaf counts as one)
    sT,sS=sides(T,n),sides(S,n)
    cand=[1<<i for i in range(n)]
    for A in sT&sS:
        inT=[B for B in sT if (B|A)==A]; inS=[B for B in sS if (B|A)==A]
        if set(inT)==set(inS): cand.append(A)
    maxi=[A for A in cand if not any((A|B)==B and A!=B for B in cand)]
    return len(maxi)
from collections import Counter
fails=Counter(); tot=0; ex=[]
for T in shapes(m):
    t0=fitch_all(T,m)
    for ei,T1 in enumerate(insert_all(T,m)):
        l=fitch_all(T1,m+1); star=(l[:N]==t0)&(l[N:]==t0)
        H=np.zeros((N,K),dtype=np.int64)
        H[np.arange(N)[star],t0[star]]=1; H[np.arange(N)[~star],t0[~star]+1]=1
        W=L.astype(np.int64)@H - (t0[:,None]*H).sum(0)[None,:]
        bad=np.zeros(len(trees),bool)
        for k in range(1,K):
            a0=max(0,-(-(3*k+1-m)//2))
            for a in (a0,a0+1):
                v=sum(comb(a,i)*2**i*W[:,k-i] for i in range(0,k+1) if a>=i)
                bad|=v<0
        tot+=len(trees)
        for si in np.where(bad)[0]:
            b=nblocks(T,trees[si],m); fails[b]+=1
            if len(ex)<6: ex.append((T,ei,T1,trees[si],b,list(W[si][:6])))
print("m",m,"tested (T,e,S)",tot,"fails by #blocks",dict(fails))
for e in ex: print(e)
