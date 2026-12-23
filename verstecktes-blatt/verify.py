# Independent exact check of the identities in BERICHT.md (random pairs, n = 7..10), plain Python ints.
import random
from base import *
rng=random.Random(5)
def poly(vals,w,K):
    P=[0]*K
    for v,ww in zip(vals.tolist(),w.tolist()): P[v]+=ww
    return P
ok1=ok2=ok3=0
for trial in range(60):
    n=rng.choice([7,8,9,10]); K=n+3
    T=random_tree(n,rng); S=random_tree(n,rng)
    if rng.random()<0.4:   # make a common cherry likely: copy one T-cherry into S
        i,j=rng.choice(cherries(T,n)); S=remove(S,{j}); 
        def put(v):
            if v==i: return (i,j)
            if isinstance(v,int): return v
            return (put(v[0]),put(v[1]))
        S=put(S)
    t=fitch_all(T,n); s=fitch_all(S,n)
    D=poly(t,s-t,K)
    for (i,j) in cherries(T,n):
        Xo=[q for q in range(n) if q not in (i,j)]
        To,_=compact(remove(T,{i,j})); So,_=compact(remove(S,{i,j}))
        m=n-2; t0=fitch_all(To,m); s0=fitch_all(So,m)
        xs=np.arange(1<<n); y=np.zeros(1<<n,dtype=np.int64)
        for q,old in enumerate(Xo): y|=((xs>>old)&1)<<q
        D0=poly(t0,s0-t0,K)
        J=[D[k]-D0[k]-2*(D0[k-1] if k else 0) for k in range(K)]
        # sigma_e via T-j (leaf i hangs at e)
        Ti=remove(T,{j}); Ti,mp=compact(Ti); ii=mp[i]
        tI=fitch_all(Ti,m+1)
        Xi=[q for q in range(n) if q!=j]
        yI=np.zeros(1<<(m+1),dtype=np.int64); xs2=np.arange(1<<(m+1))
        # map indices of Ti (labels compacted, order of sorted Xi) -> y over Xo and colour of i
        star=np.zeros(1<<m,bool)
        lab=sorted(Xi)
        for yy in range(1<<m):
            base_=0
            for q,old in enumerate(Xo): 
                if yy>>q&1: base_|=1<<lab.index(old)
            a=tI[base_]; b=tI[base_|(1<<ii)]
            star[yy]=(a==t0[yy]) and (b==t0[yy])
        W1=[0]*K
        for yy in range(1<<m): W1[t0[yy]+(0 if star[yy] else 1)]+=int(s0[yy]-t0[yy])
        # Pos directly: sum_x z^t(x) [(s(x)-s0(y)) - (t(x)-t0(y))]
        Pos=poly(t,(s-s0[y])-(t-t0[y]),K)
        if all(J[k]==W1[k]+Pos[k] for k in range(K)): ok1+=1
        else: print("FAIL (1)",T,S,(i,j)); 
        # (2) common cherry: Pos = P(e,f)
        if (min(i,j),max(i,j)) in [tuple(sorted(c)) for c in cherries(S,n)]:
            Si=remove(S,{j}); Si,mpS=compact(Si); sI=fitch_all(Si,m+1)
            P=[0]*K
            for yy in range(1<<m):
                base_=0
                for q,old in enumerate(Xo):
                    if yy>>q&1: base_|=1<<lab.index(old)
                def st(arr,ref):
                    a=arr[base_]; b=arr[base_|(1<<ii)]
                    if a==ref and b==ref: return '*'
                    return 0 if a==ref else 1
                sg=st(tI,t0[yy]); rh=st(sI,s0[yy]); tt=int(t0[yy])
                if sg=='*' and rh!='*': P[tt]+=1
                elif sg!='*' and rh=='*': P[tt+1]-=1
                elif sg!='*' and rh!='*' and sg!=rh: P[tt]+=1; P[tt+1]-=1
            if all(P[k]==Pos[k] for k in range(K)): ok2+=1
            else: print("FAIL (2)",T,S,(i,j))
print("identity (1) J = W1 + Pos: ok",ok1,"  identity (2) Pos = P(e,f) at common cherries: ok",ok2)
