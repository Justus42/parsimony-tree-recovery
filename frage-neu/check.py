"""Independent recount with exact numbers (Python, Fitch sets over all colourings, fractions; shares no code with the C++ files).
Q (version B) is computed from its closed form: sum over quartets q of leaves whose middle path in T is a single edge and with S|q != T|q
of prod over the blocks hanging off T|q of H_size, where X_d, H_d: lambda^d = H_d + X_d*sqrt(1/4+2z), lambda = 1/2 + sqrt(1/4+2z).
u^2 = 1 + 2 w u^3, z = w u^3; all series up to w^K."""
import sys,itertools,random
from fractions import Fraction as Q_
import lib, numpy as np
K=8
def pmul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return r
def smul(a,b): return [sum(a[i]*b[k-i] for i in range(k+1)) for k in range(K+1)]
# u by fixed point iteration
u=[Q_(1)]+[Q_(0)]*K
for _ in range(K+1):
    u3=smul(u,smul(u,u)); s=[Q_(1)]+[2*x for x in u3[:-1]]; v=[Q_(1)]+[Q_(0)]*K   # v = sqrt(s)
    for k in range(1,K+1): v[k]=(s[k]-sum(v[i]*v[k-i] for i in range(1,k)))/2
    u=v
inv=[Q_(1)]+[Q_(0)]*K
for k in range(1,K+1): inv[k]=-sum(u[i]*inv[k-i] for i in range(1,k+1))
def upow(e):
    r=[Q_(1)]+[Q_(0)]*K
    for _ in range(abs(e)): r=smul(r,u if e>0 else inv)
    return r
Z=[Q_(0)]+smul(u,smul(u,u))[:-1]
def ser(p,e):  # polynomial p(z) times u^e as series in w
    r=[Q_(0)]*(K+1); zz=[Q_(1)]+[Q_(0)]*K
    for c in p[:K+1]: r=[a+c*b for a,b in zip(r,zz)]; zz=smul(zz,Z)
    return smul(r,upow(e))
H=[[Q_(1)],[Q_(1,2)]]
for d in range(2,40): a=H[-1]; b=[0]+[2*x for x in H[-2]]; m=max(len(a),len(b)); H.append([(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(m)])
def F(T,S,n):
    c=lib.colour(n); t=lib.fitch(T,c); s=lib.fitch(S,c); D=[int((s-t)[t==k].sum())*2 for k in range(n//2+1)]
    r=[];acc=Q_(0)
    for k in range(1,len(D)): acc+=Q_(D[k],2); r.append(acc)
    return ser(r,8-n)
def adj(T,n):
    ad={}; cnt=[n]
    def e(a,b): ad.setdefault(a,[]).append(b); ad.setdefault(b,[]).append(a)
    def g(v):
        if not isinstance(v,tuple): return v
        k=cnt[0]; cnt[0]+=1; e(k,g(v[0])); e(k,g(v[1])); return k
    e(0,g(T)); return ad
def paths(ad,n):
    P={}
    for a in range(n):
        st=[(a,None,(a,))]
        while st:
            v,p,q=st.pop(); P[a,v]=q
            for w in ad[v]:
                if w!=p: st.append((w,v,q+(w,)))
    return P
def Qd(T,S,n):
    aT,aS=adj(T,n),adj(S,n); pT,pS=paths(aT,n),paths(aS,n); tot=[Q_(0)]*(K+1)
    def size(v,p): return 1 if v<n else sum(size(w,v) for w in aT[v] if w!=p)
    for q in itertools.combinations(range(n),4):
        for a,b,c,d in ((q[0],q[1],q[2],q[3]),(q[0],q[2],q[1],q[3]),(q[0],q[3],q[1],q[2])):
            if set(pT[a,b])&set(pT[c,d]): continue       # ab|cd is the topology in T
            V=set(pT[a,b])|set(pT[c,d]); W=[x for x in pT[a,c] if x not in V]
            if W: continue                                # middle path longer than one edge
            if not set(pS[a,b])&set(pS[c,d]): continue    # S agrees
            p=[Q_(1)]
            for v in V:
                for w in aT[v]:
                    if w not in V: p=pmul(p,H[size(w,v)])
            tot=[x+y for x,y in zip(tot,ser(p,8-n))]
    return tot
def drop(t,X):
    if not isinstance(t,tuple): return None if t in X else t
    a,b=drop(t[0],X),drop(t[1],X); return b if a is None else a if b is None else (a,b)
def remove(T,n,X):
    r=drop((0,T),X); L=[x for x in range(n) if x not in X]; mp={x:i for i,x in enumerate(L)}
    # reroot at the smallest leaf
    ad={}; cnt=[n]
    def e(a,b): ad.setdefault(a,[]).append(b); ad.setdefault(b,[]).append(a)
    def g(v):
        if not isinstance(v,tuple): return v
        k=cnt[0]; cnt[0]+=1; e(k,g(v[0])); e(k,g(v[1])); return k
    e(g(r[0]),g(r[1]))
    def f(v,p): 
        w=[f(x,v) for x in ad[v] if x!=p]; return mp[v] if not w else tuple(w)
    return f(ad[L[0]][0],L[0]),len(L)
def pair(T,S,n): return (F(T,S,n),Qd(T,S,n)) if n>=4 else ([Q_(0)]*(K+1),[Q_(0)]*(K+1))
def cher(T,n):
    ad=adj(T,n); r=[]
    for v in ad:
        l=[w for w in ad[v] if w<n]
        if v>=n and len(l)==2: r.append(tuple(sorted(l)))
    return r
def exps(n,j): e=n-3*j-6; return [e] if e>0 else [0,1]
def step(T,S,n,g=Q_(1,4)):
    """min over cherries and orders of gain/dQ where dQ>0; number of violations of gain >= g*dQ"""
    f,q=pair(T,S,n); bad=0; mn=None
    for c in cher(T,n):
        T2,m=remove(T,n,c); S2,_=remove(S,n,c); f2,q2=pair(T2,S2,m)
        for j in range(K+1):
            for e in exps(n,j):
                U=upow(e); a=sum(U[j-i]*(f[i]-f2[i]) for i in range(j+1)); b=sum(U[j-i]*(q[i]-q2[i]) for i in range(j+1)); bad+=a<g*b
                if b>0 and (mn is None or a/b<mn): mn=a/b
    return f,q,bad,mn
def triple(T,S,n,c,l):
    """A_F(T,S) - A_F(-ij) - 2*A_F(-ijl) for k=1,2,.. with the smallest a of the range, including the factor 2 of A_F"""
    f=F(T,S,n); r=[]
    a,m=remove(T,n,c); b,_=remove(S,n,c); f2=F(a,b,m); a,m=remove(T,n,c+(l,)); b,_=remove(S,n,c+(l,)); f3=F(a,b,m) if m>=4 else [Q_(0)]*(K+1)
    for j in range(K+1):
        for e in [n-3*j-6 if n-3*j-6>=0 else (n-3*j)%2]:      # smallest exponent of the range n+2a >= 3k+3, k=j+1
            U=upow(e); r.append(2*sum(U[j-i]*(f[i]-f2[i]-(2*f3[i-1] if i else 0)) for i in range(j+1)))
    return r
def reroot(t,n):
    """nested tuple with leaf 0 anywhere -> tree below leaf 0"""
    ad={}; cnt=[n]
    def e(a,b): ad.setdefault(a,[]).append(b); ad.setdefault(b,[]).append(a)
    def g(v):
        if not isinstance(v,tuple): return v
        k=cnt[0]; cnt[0]+=1; e(k,g(v[0])); e(k,g(v[1])); return k
    e(g(t[0]),g(t[1]))
    def f(v,p):
        w=[f(x,v) for x in ad[v] if x!=p]; return v if not w else tuple(w)
    return f(ad[0][0],0)
if __name__=='__main__':
    rng=random.Random(5); n=6; bad=neg=0; mn=9; c=0
    for T in lib.shapes(6):
        for S in lib.all_trees(6):
            f,q,b,m=step(T,S,6)
            if not any(f): continue
            c+=1; bad+=b; neg+=any(x<0 for x in q); mn=min(mn,m or 9); assert all(x>=y*Q_(1,4) for x,y in zip(f,q))
    print('n=6 all pairs',c,'violations',bad,'negative Q',neg,'min gain/dQ up to order',K,':',float(mn))
    c=bad=neg=0; mn=9; mr=9
    for n in (7,7,7,8,8,8,9,9)*3:
        T,S=lib.randtree(n,rng),lib.randtree(n,rng); f,q,b,m=step(T,S,n); c+=1; bad+=b; neg+=any(x<0 for x in q)
        if m: mn=min(mn,m)
        if q[0]: mr=min(mr,min(x/y for x,y in zip(f,q)))
    print('random pairs n=7..9:',c,'violations',bad,'negative Q',neg,'min gain/dQ %.4f min F/Q %.4f'%(mn,mr))
    # extreme caterpillar family, n=10: C++ gives .444 .375 .359 ... for j=1,2,3
    T=reroot(eval('(0,(1,(2,(3,(4,(5,(6,(7,(8,9)))))))))'),10); S=reroot(eval('(0,((1,(2,(3,(4,(5,6))))),((7,8),9)))'),10)
    print('caterpillar family n=10: min gain/dQ up to order %d: %.4f'%(K,step(T,S,10)[3]))
    # single swap: F = Q
    T=reroot(eval('(0,((1,2),((3,4),(5,6))))'),7); S=reroot(eval('((0,(3,4)),((1,2),(5,6)))'),7); f,q=pair(T,S,7); print('single swap F==Q:',f==q)
    # three-leaf step: the double cherry block, n=9
    T=reroot(eval('(0,((((((1,2),(3,4)),5),6),8),7))'),9); S=reroot(eval('(0,(((1,2),((5,(7,8)),6)),(3,4)))'),9)
    for l in (3,5): print('three-leaf step n=9 cherry 1,2 third leaf',l,[str(x) for x in triple(T,S,9,(1,2),l)])
    # two copies of the block, n=17: every cherry with both leaves of the neighbour cherry fails inside the range
    B1,B2='((((((1,2),(3,4)),5),6),8),7)','(((1,2),((5,(7,8)),6)),(3,4))'
    sh=lambda t: t+8 if isinstance(t,int) else (sh(t[0]),sh(t[1]))
    T=reroot((0,(eval(B1),sh(eval(B1)))),17); S=reroot((0,(eval(B2),sh(eval(B2)))),17)
    for c in cher(T,17):
        for l in range(17):
            if l in c: continue
            r=triple(T,S,17,c,l); near=l in [x+8*(c[0]>8) for x in (1,2,3,4,5)]
            if near: print('n=17 cherry',c,'third leaf',l,'min',float(min(r)),'first negative at k =',next((j+1 for j,x in enumerate(r) if x<0),None))
    # Q statement: the pair (2,2,2,2) has F = Q = 1, so A_Q = 2[w^(k-1)] u^(n+2a-3k-3) is 0 at some places with a > 0
    T=reroot(eval('((0,1),((2,3),((4,5),(6,7))))'),8); S=reroot(eval('((0,1),((4,5),((2,3),(6,7))))'),8); f,q=pair(T,S,8)
    AQ=lambda k,a: 2*sum(q[i]*upow(8+2*a-3*k-3)[k-1-i] for i in range(k))
    print('(2,2,2,2): F==Q==1:',f==q==[1]+[0]*K,' A_Q(k,a):',{ka:int(AQ(*ka)) for ka in ((1,0),(2,1),(3,2),(4,4),(5,5))})
