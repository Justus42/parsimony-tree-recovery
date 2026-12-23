"""Section 5 of versuche/behauptung-d-mittel.md: sum over A_k(T) of x_i x_j for two leaves of T, n = 3k + 3.
Last lines: (l, sign for l - 1 single leaves and one large subtree, sign for l equal subtrees)."""
import itertools
import random


def X(d):
    a,b=[1],[1]
    if d<=2:return [1]
    for _ in range(d-2):
        c=[0]*max(len(b),len(a)+1)
        for i,v in enumerate(b):c[i]+=v
        for i,v in enumerate(a):c[i+1]+=2*v
        a,b=b,c
    return b
def mul(a,b,K):
    r=[0]*(K+1)
    for i,v in enumerate(a):
        if v:
            for j,w in enumerate(b):
                if i+j<=K:r[i+j]+=v*w
    return r
def ev(t,s):
    if isinstance(t,int): return s[t],0
    (a,x),(b,y)=ev(t[0],s),ev(t[1],s); 
    if a and b and a!=b: return 0,x+y+1
    return (a or b),x+y
def P(ds):
    p=[1]
    for d in ds:
        q=X(d+1);r=[0]*(len(p)+len(q)-1)
        for i,a in enumerate(p):
            for j,b in enumerate(q): r[i+j]+=a*b
        p=r
    return p
def val(ds,k):
    p=P(ds);g=lambda i:p[i] if 0<=i<len(p) else 0
    return g(k)-g(k-1)
def parts(n,l,m=1):
    if l==1: yield (n,);return
    for a in range(m,n//l+1):
        for r in parts(n-a,l-1,a): yield (a,)+r
# smallest path length with negative correlation, over all size patterns
for k in range(2,13):
    n=3*k+3; out=[]
    for l in range(1,min(n-2,14)+1):
        neg=0;tot=0
        for ds in parts(n-2,l):
            tot+=1; v=val(ds,k); neg+=v<0
        out.append((l,neg,tot))
        if neg==tot and l>8:break
    print(k,"first l with a negative pattern",next((a for a in out if a[1]),None),"first l all negative",next((a for a in out if a[1]==a[2]),None))
for k in (30,100,300):
    n=3*k+3
    print(k,[(l,(lambda v:(v>0)-(v<0))(val([1]*(l-1)+[n-2-(l-1)],k)),(lambda v:(v>0)-(v<0))(val([(n-2)//l+(i<(n-2)%l) for i in range(l)],k))) for l in range(1,14)])
random.seed(1)
def rt(L):
    if len(L)==1:return L[0]
    k=random.randint(1,len(L)-1);return (rt(L[:k]),rt(L[k:]))
for _ in range(40):
    l=random.randint(1,4);ds=[random.randint(1,3) for _ in range(l)];n=2+sum(ds);c=1;t=0
    for d in ds: t=(t,rt(list(range(c,c+d))));c+=d
    t=(t,c);h=[0]*n
    for s in itertools.product((1,-1),repeat=n): h[ev(t,s)[1]]+=s[0]*s[c]
    p=[2]
    for d in ds:p=mul(p,X(d+1),n)
    q=[p[i]-(p[i-1] if i else 0) if i<len(p) else 0 for i in range(n)]
    assert q==h,(ds,q,h)
print("formula checked on 40 random caterpillars")
