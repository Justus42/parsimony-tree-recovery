"""Bridge ratio with Python integers for one pair of 8-block trees (the pair that broke QS_{1/2}), large n = 3k+3.
q = D_{k,2}/D_{k,k+1}, divided by the same ratio of the neighbour pair with blocks (2,2,2,n-6)."""
from fractions import Fraction as F
from itertools import product
from math import comb
from multiprocessing import Pool
import random, sys
def run(t,m):
    if not isinstance(t,tuple): return m[t],0
    (a,p),(b,q)=run(t[0],m),run(t[1],m); return (a&b,p+q) if a&b else (a|b,p+q+1)
def prep(T,S,b):
    two={}; conv={}
    for m in product((1,2,3),repeat=b):
        t,s=run(T,m)[1],run(S,m)[1]
        if s!=t: st=tuple(x==3 for x in m); two[st,t]=two.get((st,t),0)+s-t
    def g(c,q):
        if len(c)==b:
            m=[1<<x for x in c]
            if run(T,m)[1]!=q-1: return
            s=run(S,m)[1]-(q-1)
            if s: k=(tuple(c.count(x)>1 for x in c),b-q); conv[k]=conv.get(k,0)+s
            return
        for x in range(q+1): g(c+[x],max(q,x+1))
    g([],0); return {k:v for k,v in two.items() if v},conv
def mul(a,b,l):
    c=[0]*min(l+1,len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b[:l+1-i]): c[i+j]+=x*y
    return c
def big(x): return x
pq={1:([1],[0])}
def PQ(m):
    for i in range(max(pq)+1,m+1):
        p,q=pq[i-1]; n=max(len(p),len(q)); pq[i]=([(p[j] if j<len(p) else 0)+(q[j] if j<len(q) else 0) for j in range(n)],[0]+[2*x for x in p])
    return pq[m]
def cc(m,j): return comb(2*m-j-1,j-1) if 1<=j<=m else 0
def ratio(pr,sz,k):
    two,conv=pr; memo={}
    def prod(tag,f,st,l):
        key=(tag,tuple(sorted(zip(sz,st))),l)
        if key not in memo:
            w=[1]
            for m,s in key[1]: w=mul(w,f(m,s),l)
            memo[key]=w+[0]*(l+1-len(w))
        return memo[key]
    d=sum(v*prod(0,lambda m,s:PQ(m)[1 if s else 0],st,k)[k-t] for (st,t),v in two.items() if t<=k)
    f=lambda m,s:[cc(m+1,j)-cc(m,j-1) if s else cc(m,j) for j in range(m+1)]
    c=sum(v*prod(1,f,sh,k+1+sv)[k+1+sv] for (sh,sv),v in conv.items())
    return F(d,2*c)
N=prep(((0,1),(2,3)),((0,2),(1,3)),4)
T=((((((((0,1),2),3),4),5),6),7)); S=((((0,(((4,5),6),7)),1),2),3)
K=prep(T,S,8)
def job(a):
    n,sz=a; k=n//3-1; return n,sz,float(ratio(K,sz,k)/ratio(N,(2,2,2,n-6),k))
if __name__=='__main__':
    print('control',ratio(N,(2,2,2,3),2),ratio(N,(2,2,2,6),3))
    jobs=[]
    for n in (18,24,33,48,72,96,144):
        e=n//8; r=n-8*e; jobs.append((n,tuple(e+(i<r) for i in range(8))))
        for i in range(8 if n<=72 else 0): jobs.append((n,tuple(n-14 if j==i else 2 for j in range(8))))
        if n>72: jobs+= [(n,(n-14,2,2,2,2,2,2,2)),(n,(2,2,2,n-14,2,2,2,2))]
    with Pool(4) as p: R=p.map(job,jobs,chunksize=1)
    for n in sorted({r[0] for r in R}):
        a=[r for r in R if r[0]==n]; m=min(a,key=lambda r:r[2]); print(n,'even blocks %.4f'%a[0][2],' smallest %.4f'%m[2],m[1])
