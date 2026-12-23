#!/usr/bin/env python3
"""Exakte Gegenproben; nur Python-Standardbibliothek."""
from collections import defaultdict
from functools import lru_cache
from math import comb
from fractions import Fraction
from itertools import product

def cater(xs):
    xs=iter(xs); t=next(xs)
    for x in xs: t=(t,x)
    return t

def fitch(t,x):
    if isinstance(t,int): return 1+x[t],0
    a,i=fitch(t[0],x); b,j=fitch(t[1],x)
    return ((a&b) or (a|b),i+j+int(not (a&b)))

def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return c

@lru_cache(None)
def root(n):
    if n==1: return {(1,0):1,(2,0):1}
    out=defaultdict(int)
    for (a,i),v in root(n-1).items():
        for b in (1,2):
            out[(a&b or a|b,i+int(not(a&b)))]+=v
    return dict(out)

def quartet(sizes):
    n=sum(sizes)
    H=[0,2]
    for m in sizes:
        p=[root(m).get((1,i),0) for i in range(m//2+1)]
        H=mul(H,p)
    H=(H+[0]*n)[:n//2+1]
    D=[H[0]]+[H[j]-H[j-1] for j in range(1,len(H))]
    # Independently sum Fitch messages and internal scores.
    N=defaultdict(int)
    for states in product(*(root(m).items() for m in sizes)):
        colors=[a-1 for (a,i),v in states]
        # a=3 is an ambiguous Fitch state rather than a binary leaf.
        def sk(t):
            if isinstance(t,int): return colors[t]+1,0
            a,i=sk(t[0]);b,j=sk(t[1])
            return (a&b or a|b,i+j+int(not(a&b)))
        i=sum(x[0][1] for x in states)
        v=1
        for state,w in states:v*=w
        N[i+sk(((0,1),(2,3)))[1],i+sk(((0,2),(1,3)))[1]]+=v
    DD=[sum((j-i)*v for (u,j),v in N.items() if u==i)
        for i in range(n//2+1)]
    C=[sum(v for (u,j),v in N.items() if u==i) for i in range(n//2+1)]
    assert sum(C)==2**n and D==DD
    return H,D,C

def pack_pair(T,S,b,r,alternate=False):
    n=b*r; stride=(n+1 if alternate else n//2+1); unit=n+1
    base=defaultdict(int)
    for x in product((0,1),repeat=b):
        a,i=fitch(T,x);d,j=fitch(S,x)
        if alternate:a,d,i,j=d,a,j,i
        base[a,d]+=1<<(unit*(i+stride*j))
    @lru_cache(None)
    def table(r):
        if r==1:return dict(base)
        A=table(r//2);B=table(r-r//2);out=defaultdict(int)
        for (a,b),P in A.items():
            for (c,d),Q in B.items():
                I=a&c;J=b&d
                out[I or a|c,J or b|d]+=(P*Q)<<(unit*(int(not I)+stride*int(not J)))
        return dict(out)
    v=sum(table(r).values()); mask=(1<<unit)-1; m=n//2+1
    M=[[0]*m for _ in range(m)]
    for j in range(m):
        for i in range(stride):
            c=v&mask;v>>=unit
            if i>=m:assert c==0
            elif alternate:M[j][i]=c
            else:M[i][j]=c
    assert v==0
    assert sum(map(sum,M))==1<<n
    assert list(map(sum,M))==[sum(row[j] for row in M) for j in range(m)]
    return M

def flux(M,k):
    m=len(M)
    A=lambda h:sum(M[i][j]*(2*j-2*h-1) for i in range(h+1) for j in range(h+1,m))
    B=lambda h:sum(M[i][j]*(2*h+1-2*j) for i in range(h+1,m) for j in range(h+1))
    D=sum((j-k)*M[k][j] for j in range(m))
    a=A(k)-A(k-1);b=B(k)-B(k-1)
    assert a+b==2*D
    return a,b,D

if __name__=="__main__":
    H,D,C=quartet((4,2,1,3))
    assert H==[0,2,12,16,0,0]
    b=3; aa=[]
    for j in range(b+1):
        aa.append(H[j+1]-sum(aa[i]*comb(b-i,j-i)*2**(j-i) for i in range(j)))
    assert aa==[2,0,-8,0]
    print("Kegel:", H, aa)
    H,D,C=quartet((4,2,2,17));n=25;k=7
    g=lambda j:Fraction(D[j],C[j]*(n-3*j-2))
    assert g(k)<g(k-1)
    print("Quote:", D[6],D[7],C[6],C[7],g(6),g(7))
    T=cater(range(8));S=cater([1,7,2,5,3,0,4,6])
    # Kontrollfall r=2: brute force on explicitly expanded trees.
    def shift(t,d):
        return t+d if isinstance(t,int) else tuple(shift(a,d) for a in t)
    U=(T,shift(T,8));V=(S,shift(S,8));Q=[[0]*9 for _ in range(9)]
    for x in product((0,1),repeat=16):
        i=fitch(U,x)[1];j=fitch(V,x)[1];Q[i][j]+=1
    assert Q==pack_pair(T,S,8,2)==pack_pair(T,S,8,2,True)
    # 24 disjoint 8-leaf blocks on the same recursively halved skeleton.
    M=pack_pair(T,S,8,24)
    assert M==pack_pair(T,S,8,24,True)
    a,b,d=flux(M,63)
    assert a<0<b and d>0
    print("Fluss n=192, k=63:")
    print("A-Differenz =",a)
    print("B-Differenz =",b)
    print("D_63 =",d)
    print("Verhältnis =",float(Fraction(a,d)))
    print("Kontrollzählung und zwei exakte Packungen identisch.")
