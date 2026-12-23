"""Screen of stronger statements suggested by other fields. Fitch's algorithm, integers.

Usage: python3 screen.py n S    (S = 0: all trees S; otherwise that many random S per shape of T)
For every shape of T (one labelling each) it counts the S for which the named statement fails.
"""
import random
import sys

import numpy as np


def rand_tree(n,rng):
    # rooted at leaf n-1: nested tuple on leaves 0..n-2, uniform by random insertion
    t=0
    for i in range(1,n-1):
        # collect positions
        t=insert(t,i,rng.randrange(2*i-1))
    return t
def size(t): return 1 if isinstance(t,int) else 1+size(t[0])+size(t[1])
def insert(t,i,p):
    if p==0: return (t,i)
    p-=1
    a,b=t; sa=size(a)
    if p<sa: return (insert(a,i,p),b)
    return (a,insert(b,i,p-sa))
def lengths(t,n):
    """l(x,T) for x in 0..2^(n-1)-1, leaf n-1 has colour 0"""
    x=np.arange(1<<(n-1))
    def rec(t):
        if isinstance(t,int):
            return (1+((x>>t)&1)).astype(np.int8), np.zeros(len(x),np.int8)
        a,ca=rec(t[0]); b,cb=rec(t[1])
        i=a&b; e=(i==0)
        return np.where(e,a|b,i).astype(np.int8),(ca+cb+e).astype(np.int8)
    m,c=rec(t)
    return c+((m&1)==0)
def all_trees(n):
    ts=[0]
    for i in range(1,n-1):
        ts=[insert(t,i,p) for t in ts for p in range(2*i-1)]
    return ts


n=int(sys.argv[1]); M=int(sys.argv[2])
rng=random.Random(5)
def shape(t):
    # unrooted canonical shape through adjacency & centroid: use sorted multiset of split sizes + recursion rooted at every leaf min
    adj={}; c=[n]
    def rec(t):
        if isinstance(t,int): return t
        a=rec(t[0]);b=rec(t[1]);v=c[0];c[0]+=1
        for u in(a,b): adj.setdefault(u,[]).append(v);adj.setdefault(v,[]).append(u)
        return v
    r=rec(t);adj.setdefault(r,[]).append(n-1);adj.setdefault(n-1,[]).append(r)
    def can(v,p):
        ch=sorted(can(u,v) for u in adj[v] if u!=p)
        return "("+"".join(ch)+")"
    return min(can(l,-1) for l in range(n))
Ts={}
while len(Ts)<{6:2,7:2,8:4,9:6,10:11,11:18,12:37}[n]:
    t=rand_tree(n,rng); Ts.setdefault(shape(t),t)
Ts=list(Ts.values())
S=all_trees(n) if M==0 else [rand_tree(n,rng) for _ in range(M)]
Ls=np.array([lengths(s,n) for s in S],dtype=np.int8)
N=1<<(n-1); x=np.arange(N); pc=np.array([bin(i).count("1") for i in x]); m=np.minimum(pc,n-pc)
K=n//2
bad={}
def hit(name,mask,T):
    c=int(mask.sum()); b=bad.setdefault(name,[0,0,None]); b[0]+=c; b[1]+=len(mask)
    if c and b[2] is None: b[2]=(T,S[int(np.argmax(mask))])
for T in Ts:
    t=lengths(T,n)
    c=np.zeros((len(S),K+1,K+1),int)  # c[S,t,s]
    for k in range(K+1):
        for j in range(K+1): c[:,k,j]=(Ls[:,t==k]==j).sum(1)
    Nk=np.array([(t==k).sum() for k in range(K+1)])
    e=(c*np.arange(K+1)).sum(2)/Nk
    D=(c*np.arange(K+1)).sum(2)-Nk*np.arange(K+1)
    neq=(D!=0).any(1)
    kr=(n-3)//3
    hit("conj D_k>0 in range",neq&(D[:,1:kr+1]<=0).any(1),T)
    # TP2
    tp=np.zeros(len(S),bool); st=np.zeros(len(S),bool); C=c.cumsum(2)/Nk[None,:,None]
    for k in range(1,K):
        st|=(C[:,k,:]<C[:,k+1,:]-1e-12).any(1)
        for j in range(1,K): tp|=(c[:,k,j]*c[:,k+1,j+1]<c[:,k,j+1]*c[:,k+1,j])
    hit("joint law TP2",tp,T); hit("s stoch. increasing in t",st,T)
    hit("E[s|t] increasing",(np.diff(e,axis=1)<-1e-12).any(1),T)
    hit("E[s|t]/t decreasing",(np.diff(e[:,1:]/np.arange(1,K+1),axis=1)>1e-12).any(1),T)
    r=np.cumsum(D[:,1:],axis=1)  # r[j], j=0..K-1 (x mod complement)
    d=np.diff(np.concatenate([np.zeros((len(S),1),int),r],1),axis=1)
    sc=np.zeros(len(S),bool)
    neg=np.zeros(len(S),bool)
    for k in range(K): sc|=neg&(d[:,k]>0); neg|=d[:,k]<0
    hit("single crossing",sc,T)
    u=np.zeros(len(S),bool); q=n-5
    for j in range(1,min(K-1,q)): u|= r[:,j]**2*j*(q-j)< (j+1)*(q-j+1)*r[:,j-1]*r[:,j+1]
    hit("r ultra-log-concave order n-5",u,T)
    u=np.zeros(len(S),bool)
    for j in range(1,K-1): u|= r[:,j]**2< r[:,j-1]*r[:,j+1]
    hit("r log-concave",u,T)
    b=np.zeros(len(S),bool)
    for k in range(1,kr+1):
        for mm in range(1,n//2+1):
            I=(t==k)&(m==mm); b|= Ls[:,I].sum(1)<k*I.sum()
    hit("D_k>=0 for each number of a-leaves",b,T)
for a,b in bad.items(): print(n,a,b[0],"of",b[1],b[2] or "",flush=True)
