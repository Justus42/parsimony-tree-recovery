"""Bridge ratio when the same local change is made in many places: r copies of a rooted cluster pair (A in T, B in S) under a
common top tree. Exact integers. First-order numbers (w0,w1): w1 carries the sum of l(x,S)-l(x,T).
Two colours: joint messages of T and S. Characters without homoplasy: state N (no colour leaves the cluster), I / O (one colour
leaves it in T, and S offers it / does not offer it)."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from multiprocessing import Pool
import sys, random
from bridge_big import run, prep, ratio
from treelib import rgs
def nl(t): return nl(t[0])+nl(t[1]) if isinstance(t,tuple) else 1
def addto(d,k,w0,w1):
    a=d[k]
    for i,v in w0.items(): a[0][i]=a[0].get(i,0)+v
    for i,v in w1.items():
        if v: a[1][i]=a[1].get(i,0)+v
new=lambda: defaultdict(lambda:({},{}))
def two(A,B,m):
    d=new()
    for x in product((1,2),repeat=m):
        (a,t),(b,s)=run(A,x),run(B,x); addto(d,(a,b),{t:1},{t:s-t})
    return d
def conv(A,B,m):
    d=new()
    for c in rgs(m).tolist():
        x=[1<<q for q in c]; j=max(c)+1; (a,t),(b,s)=run(A,x),run(B,x)
        if t!=j-1: continue
        addto(d,'N',{j:1},{j:s-t})
        for q in range(j):
            if a>>q&1: addto(d,'I' if b>>q&1 else 'O',{j:1},{j:s-t})
    return d
def mul(u,v,sh,g,lim):
    w0,w1={},{}
    for i,x in u[0].items():
        for j,y in v[0].items():
            if i+j+sh<=lim: w0[i+j+sh]=w0.get(i+j+sh,0)+x*y
            if g and i+j+sh<=lim: w1[i+j+sh]=w1.get(i+j+sh,0)+g*x*y
        for j,y in v[1].items():
            if i+j+sh<=lim: w1[i+j+sh]=w1.get(i+j+sh,0)+x*y
    for i,x in u[1].items():
        for j,y in v[0].items():
            if i+j+sh<=lim: w1[i+j+sh]=w1.get(i+j+sh,0)+x*y
    return w0,w1
def join2(X,Y,lim):
    d=new()
    for (a,b),u in X.items():
        for (c,e),v in Y.items():
            p,q=a&c,b&e; t,s=int(not p),int(not q); addto(d,(p or a|c,q or b|e),*mul(u,v,t,s-t,lim))
    return d
def joinc(X,Y,lim):
    d=new()
    for a,u in X.items():
        for c,v in Y.items():
            if a=='N' and c=='N': addto(d,'N',*mul(u,v,0,0,lim))
            elif 'N' in (a,c): addto(d,a if c=='N' else c,*mul(u,v,0,0,lim))
            else:
                w=mul(u,v,-1,0 if a==c=='I' else 1,lim)
                addto(d,'N',*w); addto(d,'O' if a==c=='O' else 'I',*w)
    return d
def top(parts,join,lim,kind):
    parts=list(parts)
    if kind=='cat':
        x=parts[0]
        for p in parts[1:]: x=join(x,p,lim)
        return x
    while len(parts)>1: parts=[join(parts[i],parts[i+1],lim) if i+1<len(parts) else parts[i] for i in range(0,len(parts),2)]
    return parts[0]
def q(A,B,r,extra,k,kind):
    """extra single leaves are spread over the top tree after the clusters"""
    m=nl(A); l2=two(0,0,1); lc=conv(0,0,1)
    X=top([two(A,B,m)]*r+[l2]*extra,join2,k,kind); Y=top([conv(A,B,m)]*r+[lc]*extra,joinc,k+1,kind)
    return F(sum(v[1].get(k,0) for v in X.values()),2), Y['N'][1].get(k+1,0)
NN=prep(((0,1),(2,3)),((0,2),(1,3)),4)
def rooted(m):
    def ins(t,i):
        yield (t,i)
        if isinstance(t,tuple):
            for a in ins(t[0],i): yield (a,t[1])
            for b in ins(t[1],i): yield (t[0],b)
    L=[0]
    for i in range(1,m): L=[u for t in L for u in ins(t,i)]
    return L
def job(a):
    A,B,r,e,kind=a; n=r*nl(A)+e; k=n//3-1; d,c=q(A,B,r,e,k,kind)
    return (float(F(d)/c/ratio(NN,(2,2,2,n-6),k)) if c else 9e9,n,k,a,str(d),str(c))
if __name__=='__main__':
    # control against plain enumeration (n = 9 and 10, two clusters)
    from treelib import fitch
    import numpy as np
    random.seed(3)
    for m,r,e in ((4,2,1),(3,3,0),(5,2,0)):
        R=rooted(m); sh=lambda t,s:(sh(t[0],s),sh(t[1],s)) if isinstance(t,tuple) else t+s
        for kind in ('cat','bal'):
            A,B=random.sample(R,2); n=m*r+e; k=2
            def full(C):
                p=[sh(C,m*i) for i in range(r)]+[m*r+i for i in range(e)]
                if kind=='cat':
                    x=p[0]
                    for y in p[1:]: x=(x,y)
                    return x
                while len(p)>1: p=[(p[i],p[i+1]) if i+1<len(p) else p[i] for i in range(0,len(p),2)]
                return p[0]
            X=rgs(n); c=X.max(1)+1; X=X[c<=3]; c=c[c<=3]; lf=[(1<<X[:,i]).astype(np.int16) for i in range(n)]
            t=fitch(full(A),lf)[1]; s=fitch(full(B),lf)[1]
            ok=((s-t)[(c==2)&(t==k)].sum(),(s-t)[(c==3)&(t==k)].sum()); print('control',n,kind,ok==q(A,B,r,e,k,kind),*ok)
    jobs=[]
    ch=lambda i:(i,i+1)
    pairs=[]
    for m in (3,4,5):
        R=rooted(m)
        for A in R:
            if m==5 and random.random()<.8: continue
            for B in R:
                if A!=B and (m<5 or random.random()<.12): pairs.append((A,B))
    a,b,c=ch(0),ch(2),ch(4); pairs+=[(((a,b),c),((a,c),b)),(((a,b),c),(a,(b,c)))]
    d=ch(6); pairs+=[(((a,b),(c,d)),((a,c),(b,d))),((((a,b),c),d),(((a,d),c),b)),((((a,b),c),d),(((d,c),b),a))]
    cat=lambda o:(lambda f:f(f,o))(lambda f,o:o[0] if len(o)==1 else (f(f,o[:-1]),o[-1]))
    pairs+=[(cat(range(8)),cat([0,5,4,3,2,1,6,7])),(cat(range(8)),((((0,(((4,5),6),7)),1),2),3))]
    print(len(pairs),'cluster pairs')
    for A,B in pairs:
        m=nl(A)
        for n in (24,48):
            for e in ((0,) if n%m==0 else (n%m,)):
                for kind in ('cat','bal'): jobs.append((A,B,(n-e)//m,e,kind))
    with Pool(4) as p: R=p.map(job,jobs,chunksize=4)
    for n in (24,48):
        S=sorted((r for r in R if r[1]==n and r[0]<1e9),key=lambda r:r[0])[:3]
        for r in S: print(n,'q/NNI %.4f'%r[0],r[3])
    best=sorted((r for r in R if r[1]==48 and r[0]<1e9),key=lambda r:r[0])[:4]
    with Pool(4) as p:
        for r in p.map(job,[(b[3][0],b[3][1],(n-n%nl(b[3][0]))//nl(b[3][0]),n%nl(b[3][0]),b[3][4]) for b in best for n in (96,144)]): print('larger n=%d q/NNI %.4f'%(r[1],r[0]))
