#!/usr/bin/env python3
"""Soundness test of cutting.py: averages of real trees S over the orbits of T must satisfy every row, and give the right D_k."""
import os,sys,runpy,random
here=os.path.dirname(os.path.abspath(__file__));sys.path.insert(0,os.path.join(here,'..'))
import numpy as np
from scipy.sparse import coo_matrix
from certify import rand_tree,lengths
g=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 5);nm,k=(sys.argv[2],int(sys.argv[3])) if len(sys.argv)>3 else ('zwoelf',3)
sys.argv=['cutting.py',nm,str(k),'0'];G=runpy.run_path(os.path.join(here,'cutting.py'))
S,K,n,o,eix,ne,nf=(G[a] for a in ('S','K','n','o','eix','ne','nf'));ins=G['ins'];P=G['pairs'](G['deck'](G['lp_levels'](S,k,G['q'])))
A=coo_matrix((np.concatenate(P.V),(np.concatenate(P.R),np.concatenate(P.C))),shape=(P.r,P.nv)).tocsr();b=np.array(P.b);eq=np.array(P.eq);t=lengths(n,G['T'][nm]);H=np.arange(1<<(n-1));Q=np.arange(1<<(n-2))
avg=lambda idx,val,m:np.stack([np.bincount(idx,weights=(val>=j),minlength=m)/np.bincount(idx,minlength=m) for j in range(1,K+1)],1)
for _ in range(20):
    s=lengths(n,rand_tree(n,g));xs=[avg(o,s,S.m).ravel()]
    mn=np.concatenate([np.minimum(s[ins(H,i)],s[ins(H,i)|1<<i]) for i in range(n)]);xs.append(avg(eix.ravel(),mn,ne).ravel())
    fm=[]
    for l,i in G['prs']:
        x=ins(ins(Q,l),i);fm.append(np.minimum(np.minimum(s[x],s[x|1<<l]),np.minimum(s[x|1<<i],s[x|1<<i|1<<l])))
    fid=[]
    for (l,i),a in zip(G['prs'],G['Fk']):
        x=ins(ins(Q,l),i);fid.append(np.searchsorted(G['uf'],S.key(lambda v:np.full(len(Q),2) if v in (i,l) else (x>>v)&1)))
    xs.append(avg(np.concatenate(fid),np.concatenate(fm),nf).ravel());x=np.concatenate(xs);r=A@x-b
    assert abs(r[eq]).max()<1e-9 and r[~eq].max()<1e-9,(abs(r[eq]).max(),r[~eq].max())
    q=G['sub'];me=x[S.m*K:(S.m+ne)*K].reshape(ne,K).sum(1);assert (me[q[:,0]]+me[q[:,1]]<=me[q[:,2]]+me[q[:,3]]+1e-9).all()
    assert abs(P.c@x+P.c0-(s[t==k]-k).sum())<1e-3*1
print('20 random trees S: all rows satisfied, objective equals D_k')
