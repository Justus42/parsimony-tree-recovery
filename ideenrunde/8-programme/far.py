"""Dieselbe Luft (D - min(D_i,D_j)/2)/B0 bei zufaelligen, stark verschiedenen Baeumen (alle Blaetter einzeln, alle 2^n Faerbungen)."""
import numpy as np, random
from cut import bits, L, rnd, ins, nodes, D
from slack import drop, graft
r=random.Random(1)
for n,N in ((12,40),(15,40),(18,12)):
    k=(n-3)//3; lf=bits(n); i,j=n-2,n-1; q=[]
    for _ in range(N):
        T=rnd(n-2,r); T=ins(T,r.choice(nodes(T)),(i,j)); S=rnd(n,r); t,s=L(T,lf),L(S,lf); m=t==k; d=int((s[m]-k).sum())
        diff=(((np.arange(1<<n)>>i)^(np.arange(1<<n)>>j))&1)==1; o=[]
        for a,b in ((i,j),(j,i)):
            s1=L(graft(drop(S,b),a,b),lf); w=(s-s1)[m]; o.append((int((s1[m]-k).sum()),int((w[diff[m]]==-1).sum())))
        D1,B0=min(o)
        if B0: q.append((d-D1/2)/B0)
    q.sort(); print(f'n {n} k {k} Paare {len(q)} kleinste Luft {q[0]:.3f}, Median {q[len(q)//2]:.3f}',flush=True)
