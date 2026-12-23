import numpy as np, itertools, sys
from math import comb
from lib import *

def canon(t):
    # unlabeled rooted canonical string
    if isinstance(t,int): return "L"
    a,b=canon(t[0]),canon(t[1]); return "("+min(a,b)+max(a,b)+")"
def unrooted_shape(t,n):
    # reroot at every leaf, take min canonical
    best=None
    for l in range(n):
        r=reroot(t,l,n)
        c=canon(r)
        if best is None or c<best: best=c
    return best
def to_adj(t,n):
    adj={}; cnt=[n]
    def rec(v):
        if isinstance(v,int): return v
        me=cnt[0]; cnt[0]+=1
        for ch in v:
            c=rec(ch); adj.setdefault(me,[]).append(c); adj.setdefault(c,[]).append(me)
        return me
    r=rec(t)
    # root of degree 2: suppress
    if len(adj[r])==2:
        a,b=adj[r]; adj[a].remove(r); adj[b].remove(r); adj[a].append(b); adj[b].append(a); del adj[r]
    return adj
def from_adj(adj,root,par=None):
    ch=[c for c in adj[root] if c!=par]
    if not ch: return root
    if len(ch)==1: return from_adj(adj,ch[0],root)
    return (from_adj(adj,ch[0],root),from_adj(adj,ch[1],root))
def reroot(t,l,n):
    adj=to_adj(t,n)
    nb=adj[l][0]
    return (l,from_adj(adj,nb,l))
def shapes(n):
    seen={}
    for T in all_trees(n):
        seen.setdefault(unrooted_shape(T,n),T)
    return list(seen.values())

def lengths_all(trees,n):
    return np.array([fitch_all(t,n) for t in trees],dtype=np.int16)

def range_ok(G,n,kmax=None,c=3,amax=None):
    """check [z^k](1+2z)^a G >=0 for all k>=1,a>=0 with n+2a>=3k+c ; G coefficient list (python ints). returns list of violations"""
    bad=[]
    K=kmax or len(G)+5
    for k in range(1,K+1):
        a0=max(0,-(-(3*k+c-n)//2))
        for a in range(a0,a0+(amax if amax is not None else 2)):
            v=a_coef(G,k,a)
            if v<0: bad.append((k,a,v))
    return bad
