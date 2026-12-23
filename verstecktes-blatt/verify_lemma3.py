# Independent check of Lemma 3 for r = |H| = 1 and 2 on random trees (plain recursive Fitch, Python ints).
import itertools, random
from lib import random_tree, cherries, remove
def length(tree,col):
    def rec(v):
        if isinstance(v,int):
            c=col.get(v); return (None,0) if c is None else ({c},0)
        a,ca=rec(v[0]); b,cb=rec(v[1])
        if a is None: return b,ca+cb
        if b is None: return a,ca+cb
        i=a&b; return (i,ca+cb) if i else (a|b,ca+cb+1)
    return rec(tree)[1]
def A(Tp,S,X,Z,K):
    # A_Z(T',S) as coefficient list; X visible labels, Z hidden labels kept
    P=[0]*K
    for xv in itertools.product([0,1],repeat=len(X)):
        cv=dict(zip(X,xv)); d=length(S,cv)-length(Tp,cv)
        if d==0: continue
        for xz in itertools.product([0,1],repeat=len(Z)):
            c=dict(cv); c.update(zip(Z,xz)); P[length(Tp,c)]+=d
    return P
def W(Tp,S,X,H,K):
    P=[0]*K
    for r in range(len(H)+1):
        for Z in itertools.combinations(H,r):
            sg=(-1)**(len(H)-r)
            for k,v in enumerate(A(Tp,S,X,list(Z),K)): P[k]+=sg*v
    return P
def PosH(Tp,S,X,H,i,j,K):
    P=[0]*K; Xo=[q for q in X if q not in (i,j)]
    Tpo=remove(Tp,{i,j}); So=remove(S,{i,j})
    for r in range(len(H)+1):
        for Z in itertools.combinations(H,r):
            sg=(-1)**(len(H)-r)
            for xv in itertools.product([0,1],repeat=len(X)):
                cv=dict(zip(X,xv)); co={q:cv[q] for q in Xo}
                eS=length(S,cv)-length(So,co); eT=length(Tp,cv)-length(Tpo,co)
                if eS==eT: continue
                for xz in itertools.product([0,1],repeat=len(Z)):
                    c=dict(cv); c.update(zip(Z,xz)); P[length(Tp,c)]+=sg*(eS-eT)
    return P
rng=random.Random(11); ok=0; bad=0
for trial in range(40):
    r=rng.choice([1,2]); n=rng.choice([7,8]); K=n+3
    Tp=random_tree(n,rng); H=rng.sample(range(n),r); X=[q for q in range(n) if q not in H]
    S=random_tree(len(X),rng); mp=dict(zip(range(len(X)),X))
    def rl(v): return mp[v] if isinstance(v,int) else (rl(v[0]),rl(v[1]))
    S=rl(S)
    ch=[c for c in cherries(Tp,n) if c[0] in X and c[1] in X]
    if not ch: continue
    i,j=rng.choice(ch)
    lhs=W(Tp,S,X,H,K)
    Tm=remove(Tp,{i,j}); Sm=remove(S,{i,j}); Xm=[q for q in X if q not in (i,j)]
    w2=W(Tm,Sm,Xm,H,K)
    Tpp=remove(Tp,{j})
    w3=W(Tpp,Sm,Xm,H+[i],K)
    pos=PosH(Tp,S,X,H,i,j,K)
    rhs=[w2[k]+2*(w2[k-1] if k else 0)+w3[k]+pos[k] for k in range(K)]
    if lhs==rhs: ok+=1
    else: bad+=1; print("FAIL",Tp,S,H,(i,j),lhs,rhs)
print("Lemma 3 identity: ok",ok,"fail",bad)
