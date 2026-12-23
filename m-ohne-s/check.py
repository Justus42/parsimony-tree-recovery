"""exact check of the identity in versuche/m-allgemein.md, section 1, and of the facts used by the linear program (random pairs)"""
import random
from fractions import Fraction as Fr
def tree(leaves):
    L=list(leaves)
    while len(L)>1:
        a=L.pop(random.randrange(len(L)));b=L.pop(random.randrange(len(L)));L.append((a,b))
    return L[0]
def length(t,x):
    def f(v):
        if isinstance(v,int): return {x>>v&1},0
        (A,a),(B,b)=f(v[0]),f(v[1]);return (A&B,a+b) if A&B else (A|B,a+b+1)
    return f(t)[1]
random.seed(1);done=0
while done<40:
    n=random.randint(6,9);T,S=tree(range(n)),tree(range(n));N=1<<n
    t=[length(T,x) for x in range(N)];s=[length(S,x) for x in range(N)]
    if s==t: continue
    done+=1;W=[a-b for a,b in zip(s,t)]
    assert sum(W)==0 and 2*sum(a*w for a,w in zip(t,W))==-sum(w*w for w in W)
    d=[sum(w for a,w in zip(t,W) if a==k) for k in range(n)]           # Delta = 2z(1-z)R
    r=[Fr(sum(d[:k+2]),2) for k in range(n-1)]
    R1=sum(r);Rp=sum(k*c for k,c in enumerate(r))
    q=sum(w*w for w in W)
    assert 4*R1==q and 4*(3*Rp-(n-8)*R1)==sum((2*a+b)*w*w for a,b,w in zip(t,s,W))-(n-Fr(7,2))*q
    assert 4*(3*Rp-(n-8)*R1)==sum((-3*a*a+(2*n-7)*a)*w for a,w in zip(t,W))
    for i in range(n):
        assert sum(min(s[x],s[x^1<<i]) for x in range(N))==sum(min(t[x],t[x^1<<i]) for x in range(N))
        assert all(abs(s[x]-s[x^1<<i])<=1 for x in range(N))
        for j in range(i):
            for x in range(N):
                if not x>>i&1 and not x>>j&1: assert s[x|1<<i]+s[x|1<<j]>=s[x]+s[x|1<<i|1<<j]
print("ok,",done,"pairs")
