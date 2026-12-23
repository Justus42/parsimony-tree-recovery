"""Independent recheck of the three counterexamples in 2026-12-23-dot-drei-angriffe.md.

Written without using dot-pruefer/. Joint score tables are plain dictionaries (no packed integers), all arithmetic is exact.
Standard library only, about two to four minutes, almost all of it for n = 192. Output: nachrechnung_dot.txt"""
from collections import Counter
from fractions import Fraction as F
from math import comb
import itertools
def cat(l):
    t=l[0]
    for x in l[1:]: t=(t,x)
    return t
def lv(t): return [t] if isinstance(t,int) else lv(t[0])+lv(t[1])
def leafcount(T,S,L):
    c=Counter()
    def f(t,x):
        if isinstance(t,int): return 1<<x[t],0
        a,i=f(t[0],x);b,j=f(t[1],x); return (a&b,i+j) if a&b else (3,i+j+1)
    for w in itertools.product((0,1),repeat=len(L)):
        x=dict(zip(L,w)); (a,i),(b,j)=f(T,x),f(S,x); c[a,b,i,j]+=1
    return c
def merge(A,B):
    r=Counter()
    for (a,b,i,j),u in A.items():
        for (c,d,k,l),v in B.items():
            p,q=a&c,b&d; r[p or 3,q or 3,i+k+(p==0),j+l+(q==0)]+=u*v
    return r
def score(c):
    N=Counter()
    for (a,b,i,j),v in c.items(): N[i,j]+=v
    return N
def D(N,k): return sum((j-i)*v for (i,j),v in N.items() if i==k)
def cn(N,k): return sum(v for (i,j),v in N.items() if i==k)
def Fl(N,k): return (sum((2*j-2*k-1)*v for (i,j),v in N.items() if i<=k<j),sum((2*k+1-2*j)*v for (i,j),v in N.items() if j<=k<i))
def raw(sz):  # root state and cost of a block with sz leaves
    c=Counter({(1,0):1,(2,0):1}); b=c
    for _ in range(sz-1):
        r=Counter()
        for (a,i),u in c.items():
            for (d,_z),v in b.items(): p=a&d; r[p or 3,i+(p==0)]+=u*v
        c=r
    return c
def nni(sz):
    N=Counter(); G=lambda t,q: (q[t],0) if isinstance(t,int) else (lambda x,y:((x[0]&y[0]) or 3,x[1]+y[1]+(x[0]&y[0]==0)))(G(t[0],q),G(t[1],q))
    for st in itertools.product(*[raw(s).items() for s in sz]):
        q=[x[0][0] for x in st]; c=sum(x[0][1] for x in st); w=1
        for x in st: w*=x[1]
        N[c+G(((0,1),(2,3)),q)[1],c+G(((0,2),(1,3)),q)[1]]+=w
    return N
# idea 1: cone, sizes (4,2,1,3)
N=nni((4,2,1,3)); H=[0];
for k in range(6): H.append(H[-1]+D(N,k))
H=H[1:]; off=0;L=[]
for s in (4,2,1,3): L.append(list(range(off,off+s)));off+=s
b=[cat(x) for x in L]; Nd=score(leafcount(((b[0],b[1]),(b[2],b[3])),((b[0],b[2]),(b[1],b[3])),list(range(10))))
print('1: H',H,'equals direct count over 2^10 colourings:',Nd==N)
a=[]
for j in range(4): a.append(H[j+1]-sum(a[i]*comb(3-i,j-i)*2**(j-i) for i in range(j)))
print('   a',a)
# idea 2: slack normalisation, sizes (4,2,2,17)
N=nni((4,2,2,17)); assert sum(N.values())==2**25
g=[F(D(N,k),cn(N,k)*(25-3*k-2)) for k in range(1,8)]; print('2: D6,D7',D(N,6),D(N,7),'c',cn(N,6),cn(N,7),'g6,g7',g[5],g[6],'drops:',g[6]<g[5])
# idea 3: separate threshold fluxes, 24 copies of an 8-leaf block
base=leafcount(cat(list(range(8))),cat([1,7,2,5,3,0,4,6]),list(range(8))); memo={1:base}
def tab(r):
    if r not in memo: memo[r]=merge(tab(r//2),tab(r-r//2))
    return memo[r]
for r in (2, 12, 24):
    N = score(tab(r)); n = 8 * r; assert sum(N.values()) == 2 ** n
    k = (n - 3) // 3; A1, B1 = Fl(N, k); A0, B0 = Fl(N, k - 1); assert A1 - A0 + B1 - B0 == 2 * D(N, k)
    print('3: n', n, 'k', k, 'dA/D', float(F(A1 - A0, D(N, k))), 'dB/D', float(F(B1 - B0, D(N, k))), 'D > 0:', D(N, k) > 0, flush=True)
print('   dA', A1 - A0); print('   dB', B1 - B0); print('   D ', D(N, k))
