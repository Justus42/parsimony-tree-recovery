import itertools,sys,numpy as np
from fractions import Fraction
from scipy.optimize import linprog
# rooted trees nested tuples; states: classes (u,v)-> [sum z^t, sum z^t W]
def trees(L):
    if len(L)==1: return [L[0]]
    out=[];f=L[0];r=L[1:]
    for m in range(len(r)):  # subset with f
        for c in itertools.combinations(r,m):
            A=[f]+list(c);B=[x for x in r if x not in c]
            if not B: continue
            for a in trees(A):
                for b in trees(B): out.append((a,b))
    return out
def fit(t,x):
    if isinstance(t,int): return (x[t],0)
    a,ca=fit(t[0],x);b,cb=fit(t[1],x)
    if a*b==-1: return (0,ca+cb+1)
    return (a if a else b,ca+cb)
def vec(T,m): return [fit(T,x) for x in itertools.product((1,-1),repeat=m)]
def canon(t):
    if isinstance(t,int): return 1
    a,b=sorted((canon(t[0]),canon(t[1])),key=str);return (a,b)
J=lambda a,b:1 if a*b==-1 else 0
# functional of (Y,Y') on B-state (x,y,q,a,b,rx,ry): Delta polynomial coefs dict
# B classes: (1,1):x-q-a,(1,-1):q,(1,0):a,(0,1):b,(0,0):y-2b  and W sums rx (u=1), ry(u=0)
def functional(VT,VS):
    # returns 7 dicts poly coefs
    P=[{} for _ in range(7)]
    def add(i,e,c): P[i][e]=P[i].get(e,0)+c
    for (u,t),(v,s) in zip(VT,VS):
        for g in (1,-1,0):
            c=t+J(u,g)
            # W_B part : weight z^c * r_g
            add(5 if g else 6,c,1)
            for h in (1,-1,0):
                w=(s-t)+J(v,h)-J(u,g)
                if w==0: continue
                if g:
                    if h==g: add(0,c,w);add(2,c,-w);add(3,c,-w)
                    elif h==0: add(3,c,w)
                    else: add(2,c,w)
                else:
                    if h: add(4,c,w)
                    else: add(1,c,w);add(4,c,-2*w)
    return P
def ev(P,z): return np.array([sum(c*z**e for e,c in p.items()) for p in P])
def gadgets(m):
    res={}
    ts=trees(list(range(m)));vs=[vec(t,m) for t in ts]
    seen=set()
    for i,t in enumerate(ts):
        c=canon(t)
        if c in seen: continue
        seen.add(c)
        for j in range(len(ts)):
            P=functional(vs[i],vs[j])
            key=tuple(tuple(sorted((e,c) for e,c in p.items() if c)) for p in P)
            if key not in res: res[key]=(P,t,ts[j])
    return list(res.values())
if __name__=="__main__":
    M=int(sys.argv[1])
    G={m:gadgets(m) for m in range(1,M+1)}
    print({m:len(G[m]) for m in G})
    for u2 in (1.2,1.5,2.0,2.5,2.8,2.95):
        z=(u2-1)/2;u=u2**.5
        # normalise state by u^{-nB}: x,y ratio for large nB : lambda growth; keep x,y as constrained by true values for large n
        # X_n,Y_n: number of colourings weight; ratio y/x large n
        X=[0,1];Y=[1,0]
        lam=[1.0];
        x=1.0;y=0.0
        for _ in range(200):
            # add leaf: (x,y)-> u=1: from (1)&leaf+ : x ; from 0&leaf+: y ; -> x'=x+y ; y'= 2*z*x
            x,y=x+y,2*z*x
            s=x+y;x/=s;y/=s
        rows=[]
        for m in range(1,M):
            for P,t,s in G[m]: rows.append(ev(P,z)*u**(-m))
        rows=np.array(rows)
        nn=np.array([[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,-1,-1,0,0,0],[0,1,0,0,-2,0,0]],float)
        A=np.vstack([rows,nn]);
        worst=0;cnt=0;ex=None
        for P,t,s in G[M]:
            c=ev(P,z)*u**(-M)
            r=linprog(c,A_ub=-A,b_ub=np.zeros(len(A)),A_eq=[[1,0,0,0,0,0,0],[0,1,0,0,0,0,0]],b_eq=[x,y],bounds=[(None,None)]*7,method="highs")
            if r.status!=0: cnt+=1;ex=(r.status,t,s);worst=-9;continue
            if r.fun<-1e-9:
                cnt+=1
                if r.fun<worst: worst=r.fun;ex=(t,s,r.x)
        print("u2",u2,"y/x",round(y/x,4),"violating",cnt,"of",len(G[M]),"worst",worst,ex)
