# H1: restricted advantage over characters where edge e of T is ambiguous (adding a leaf there is free for both colours)
import sys
from base import *
n=int(sys.argv[1]); c=int(sys.argv[2])
trees=all_trees(n)
L=lengths_all(trees,n)          # (#S, 2^n)
N=1<<n
def edges_insert(T):
    # all ways to insert new leaf n: returns list of trees on n+1 leaves (one per edge)
    out=[]
    def coll(v,path,acc):
        acc.append(path)
        if not isinstance(v,int): coll(v[0],path+(0,),acc); coll(v[1],path+(1,),acc)
    acc=[]; coll(T,(),acc)
    for p in acc:
        if p==(): continue
        def rep(v,path):
            if not path: return (v,n)
            return (rep(v[0],path[1:]),v[1]) if path[0]==0 else (v[0],rep(v[1],path[1:]))
        out.append(rep(T,p))
    return out
tot=0;viol=0;worst=None;bymode={"amb":0,"forced":0}
for T in shapes(n):
    t=fitch_all(T,n)
    for T1 in edges_insert(T):
        l1=fitch_all(T1,n+1)
        a0=l1[:N]; a1=l1[N:]
        amb=(a0==t)&(a1==t)
        for mode in ("amb","forced"):
            m = amb if mode=="amb" else ~amb
            M=np.zeros((N,n+1),dtype=np.int64)
            M[np.arange(N)[m],t[m]]=1
            D=(L.astype(np.int64)@M) - (t[:,None]*M).sum(0)[None,:]
            # D[S,k] = sum_{x in m, t=k} (s-t)
            for si in range(len(trees)):
                G=[int(v) for v in D[si]]
                if not any(G): continue
                tot+=1
                b=range_ok(G,n,kmax=n,c=c)
                if b:
                    viol+=1; bymode[mode]+=1
                    if worst is None or b[0][2]<worst[0][0][2]: worst=(b,mode,T,T1,trees[si])
print("n",n,"c",c,"tested",tot,"violations",viol,"by mode",bymode)
print(worst)
