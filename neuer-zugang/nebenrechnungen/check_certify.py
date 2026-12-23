#!/usr/bin/env python3
"""Soundness test of the rows built by ../certify.py: orbit averages of real trees S must satisfy lp_mean and lp_levels, objective = D_k.
usage: check_certify.py N K SHAPES TREES [seed]"""
import os,sys,random
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'))
import numpy as np
from scipy.sparse import coo_matrix
from certify import *
n,k,ns,nt=map(int,sys.argv[1:5]);g=random.Random(int(sys.argv[5]) if len(sys.argv)>5 else 1);sh=shapes(n);cnt=0
for i in g.sample(range(len(sh)),min(ns,len(sh))):
    S=Shape(sh[i]);q=S.squares();t=lengths(n,sh[i]);assert (S.t[S.o]==t).all();sz=np.bincount(S.o,minlength=S.m);assert (sz==S.w).all();LPs=[]
    for f in (lp_mean,lp_levels):
        P=f(S,k,q);LPs.append((P,coo_matrix((np.concatenate(P.V),(np.concatenate(P.R),np.concatenate(P.C))),shape=(P.r,P.nv)).tocsr(),np.array(P.b),np.array(P.eq)))
    for _ in range(nt):
        s=lengths(n,rand_tree(n,g))
        if (s==t).all(): continue
        D=(s[t==k]-k).sum();xs=(np.bincount(S.o,weights=s)/sz-S.low,np.stack([np.bincount(S.o,weights=s>=j)/sz for j in range(1,n//2+1)],1).ravel())
        for x,(P,A,b,eq) in zip(xs,LPs):
            r=A@x-b;assert abs(r[eq]).max()<1e-6 and r[~eq].max()<1e-6 and (x>-1e-9).all() and (x<=P.u+1e-9).all() and abs(P.c@x+P.c0-D)<1e-6
        cnt+=1
print(f'n={n} k={k}: {cnt} pairs (T,S), all rows of lp_mean and lp_levels satisfied, objective equals D_k')
