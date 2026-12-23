"""Exact check of the certificate in versuche/behauptung-d-mittel.md, section 2.

Move: "attach block i next to block j in S".  Its type: distance of i, j in T (2, 3, 4, >= 5), distance in S
(3, ..., 7, >= 8), size classes of i and j (1, 2, >= 3).  If fixed weights >= 0 per type gave a positive weighted sum of gains
for every pair (T, S), they would do so for every positive mixture of pairs.  The mixture printed here has a
negative sum of gains for every type, so no such weights exist.  Usage: python3 check_certificate.py certificate.txt
and, for the second kind of types (see feats_place), python3 check_certificate.py certificate_place.txt place
"""
import ast,sys
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog
import itertools
# blocks with polynomial weights; trees as nested tuples of ints; exact level sums
def X(d):
    a,b=[1],[1]
    if d<=2:return [1]
    for _ in range(d-2):
        c=[0]*max(len(b),len(a)+1)
        for i,v in enumerate(b):c[i]+=v
        for i,v in enumerate(a):c[i+1]+=2*v
        a,b=b,c
    return b
def Y(d): return [0] if d==1 else [0]+[2*v for v in X(d-1)]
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
def leaves(t): return [t] if isinstance(t,int) else leaves(t[0])+leaves(t[1])
def setup(T,sz,k):
    m=len(sz); W=[]
    tot=0
    for s in itertools.product((1,-1,0),repeat=m-1):
        s=(1,)+s if True else s
        for s0,f in ((1,2),(0,1)):
            ss=(s0,)+s[1:]
            c=ev(T,ss)[1]
            if c>k: continue
            p=[1]
            for i in range(m): p=mul(p,(X if ss[i] else Y)(sz[i]),k-c)
            w=p[k-c] if len(p)>k-c else 0
            if w: W.append((ss,f*w))
    return W
def G(W,S,k): return sum(w*(ev(S,s)[1]) for s,w in W)-0
def rem(t,l):
    if t==l:return None
    if isinstance(t,int):return t
    a,b=rem(t[0],l),rem(t[1],l)
    if a is None:return b
    if b is None:return a
    return (a,b)
def ins(t,l):
    yield (t,l)
    if not isinstance(t,int):
        for a in ins(t[0],l): yield (a,t[1])
        for b in ins(t[1],l): yield (t[0],b)
def adj(t):
    A={};c=[1000]
    def go(t):
        if isinstance(t,int):A.setdefault(t,[]);return t
        v=c[0];c[0]+=1;A[v]=[]
        for q in t:
            w=go(q);A[v].append(w);A[w].append(v)
        return v
    a,b=go(t[0]),go(t[1]);A[a].append(b);A[b].append(a);return A
def dist(t):
    A=adj(t);D={}
    for i in leaves(t):
        st=[(i,-1,0)]
        while st:
            v,p,d=st.pop()
            if v<1000:D[i,v]=d
            st+=[(q,v,d+1) for q in A[v] if q!=p]
    return D
def nextto(S,i,j):
    def f(t):
        if t==j:return (j,i)
        return t if isinstance(t,int) else (f(t[0]),f(t[1]))
    return f(rem(S,i))
sc=lambda s:min(s,3)
def feats(T,S,sz,k):
    W=setup(T,sz,k);g=G(W,S,k);A,B=dist(T),dist(S);F={}
    for i in range(len(sz)):
        for j in range(len(sz)):
            if i!=j and B[i,j]>2:
                ty=(min(A[i,j],5),min(B[i,j],8),sc(sz[i]),sc(sz[j]))
                F[ty]=F.get(ty,0)+g-G(W,nextto(S,i,j),k)
    return F,sum(w for _,w in W)
def splits(t, i):
    """splits of t without block i -> (distance from the place of i, edge as (leaf set))"""
    A = adj(t); full = frozenset(leaves(t)) - {i}; D = {}
    def side(v, p): return frozenset([v]) if v < 1000 else frozenset().union(*(side(q, v) for q in A[v] if q != p))
    p = A[i][0]; o = [q for q in A[p] if q != i]
    def walk(v, u, d):
        s = side(v, u); D[frozenset([s, full - s])] = d
        if v >= 1000:
            for q in A[v]:
                if q != u: walk(q, v, d + 1)
    for q in o: walk(q, p, 0)
    return D


def feats_place(T, S, sz, k):
    """second kind of types: block i goes to a split common to S - i and T - i.
    Type: distance from the true place in T (0, 1; others get weight 0), distance moved in S (1, 2, >= 3)."""
    W = setup(T, sz, k); g = G(W, S, k); F = {}
    for i in range(len(sz)):
        DT, DS = splits(T, i), splits(S, i); R = rem(S, i); seen = set(); rest = frozenset(leaves(R))
        def places(t):
            yield (t, i), frozenset(leaves(t))
            if not isinstance(t, int):
                for u, s in places(t[0]): yield (u, t[1]), s
                for u, s in places(t[1]): yield (t[0], u), s
        for Q, s in places(R):
            key = frozenset([s, rest - s])
            if s == rest or key in seen: continue
            seen.add(key)
            if DS[key] > 0 and DT.get(key, 9) <= 1:
                ty = (DT[key], min(DS[key], 3)); F[ty] = F.get(ty, 0) + g - G(W, Q, k)
    return F, sum(w for _, w in W)


if __name__=="__main__":
    I=[l.split() for l in open(sys.argv[1]) if l.strip()]
    R=[]
    for k,T,S,z in I:
        F,tot=(feats_place if len(sys.argv)>2 else feats)(ast.literal_eval(T),ast.literal_eval(S),ast.literal_eval(z),int(k));R.append({t:Fr(v,tot) for t,v in F.items()})
    ty=sorted(set().union(*R));A=np.array([[float(r.get(t,0)) for r in R] for t in ty])
    m=len(R);r=linprog([0]*m+[-1],A_ub=np.hstack([A,np.ones((len(ty),1))]),b_ub=np.zeros(len(ty)),A_eq=[[1]*m+[0]],b_eq=[1],bounds=[(0,None)]*m+[(None,None)])
    print("slack",-r.fun); y=[Fr(int(round(v*10**6)),10**6) for v in r.x[:m]]
    s=[sum(a*q.get(t,0) for a,q in zip(y,R)) for t in ty]
    print("weights",[str(v) for v in y],"types",len(ty),"exact max over types",float(max(s)),"certificate valid:",max(s)<0)
