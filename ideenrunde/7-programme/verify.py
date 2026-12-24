"""Second, independently written program (exact integers).  Differences to repeat.cpp: explicit labelled trees, the edge-cost
recursion (cheapest cost for each root colour, not Fitch sets), full joint generating functions packed into big integers, and for
the bridge plain enumeration of set partitions.   verify.py brute   compares repeat.cpp with enumeration of all colourings.
verify.py big "A" "B" kind r [r ...]   exact BV, C1/2 and J* values for r copies (single leaves)."""
import sys, ast, subprocess, random
from fractions import Fraction as F
from itertools import product
from math import comb
import gmpy2
from gmpy2 import mpz
def shift(t,m): return m[t] if isinstance(t,int) else tuple(shift(u,m) for u in t)
def leaves(t): return [t] if isinstance(t,int) else leaves(t[0])+leaves(t[1])
def skeleton(p,kind):
    if len(p)==1: return p[0]
    if kind: return (skeleton(p[:-1],1),p[-1])
    h=len(p)//2; return (skeleton(p[:h],0),skeleton(p[h:],0))
def without(t,R):
    if isinstance(t,int): return None if t in R else t
    a,b=without(t[0],R),without(t[1],R)
    return b if a is None else a if b is None else (a,b)
def hang(t,j,i):
    def g(t): return ((i,j) if t==i else t) if isinstance(t,int) else (g(t[0]),g(t[1]))
    return g(without(t,{j}))
def cost(t,x,q):          # vector of cheapest costs, one per root colour
    if isinstance(t,int): return [0 if c==x[t] else 99 for c in range(q)]
    a,b=cost(t[0],x,q),cost(t[1],x,q); ma,mb=min(a)+1,min(b)+1
    return [min(a[c],ma)+min(b[c],mb) for c in range(q)]
def lead_brute(T,S):
    L=sorted(leaves(T)); n=len(L); D=[0]*(n+2)
    for c in product((0,1),repeat=n-1):
        x=dict(zip(L,(0,)+c)); t=min(cost(T,x,2)); D[t]+=2*(min(cost(S,x,2))-t)
    return D
def packed(A,B,n):
    """messages of a cluster pair: key (cost offset of colour 1 minus colour 0 in T, same in S), value = packed sum z^t y^s"""
    U=n+2; W=n//2+2; L=sorted(leaves(A)); out={}
    for c in product((0,1),repeat=len(L)):
        x=dict(zip(L,c)); a,b=cost(A,x,2),cost(B,x,2); m0,m1=min(a),min(b)
        k=tuple(max(-1,min(1,v[1]-v[0])) for v in (a,b)); out[k]=out.get(k,mpz(0))+(mpz(1)<<(U*(m0+W*m1)))
    return out
def merge(P,Q,n):
    U=n+2; W=n//2+2; out={}
    def up(d,e): # d,e in {-1,0,1}: advantage of colour 0/1; returns extra cost and new advantage
        a=[max(0,-d)+max(0,-e),max(0,d)+max(0,e)]; m=min(a); r=a[1]-a[0]; return m,max(-1,min(1,r))
    for (a,b),u in P.items():
        for (c,d),v in Q.items():
            t,x=up(a,c); s,y=up(b,d); out[x,y]=out.get((x,y),mpz(0))+((u*v)<<(U*(t+W*s)))
    return out
def lead_big(msgs,kind,n):
    memo={}
    def g(p):
        key=tuple(id(q) for q in p)
        if key not in memo:
            if len(p)==1: memo[key]=p[0]
            elif kind: memo[key]=merge(g(p[:-1]),p[-1],n)
            else: h=len(p)//2; memo[key]=merge(g(p[:h]),g(p[h:]),n)
        return memo[key]
    v=sum(g(tuple(msgs)).values()); U=n+2; W=n//2+2; D=[0]*(n+2); mask=(mpz(1)<<U)-1; row=[0]*W; col=[0]*W; tot=0
    b=v.to_bytes((v.bit_length()+7)//8,'little') if hasattr(v,'to_bytes') else int(v).to_bytes((v.bit_length()+7)//8,'little')
    for s in range(W):
        o=U*W*s; lo=o//8; chunk=int.from_bytes(b[lo:(o+U*W)//8+1],'little')>>(o%8)
        for t in range(W):
            c=(chunk>>(U*t))&int(mask)
            if c: D[t]+=(s-t)*c; row[t]+=c; col[s]+=c; tot+=c
    assert tot==1<<n and row==col
    return D
def bv(D,n):
    h=[0]
    for d in D[1:]: h.append(h[-1]+d)
    top=[(F((j+1)*h[j+1],(n-5-2*j)*h[j]),j) for j in range(1,(n-6)//3+1)]
    return min(top), (F((n-2)//3*h[(n-2)//3],(n-5-2*((n-5)//3))*h[(n-5)//3]) if n%3==2 else None)
def rho(D,Di,Dj,n): return max((F(min(Di[k],Dj[k]),D[k]),k) for k in range(1,(n-3)//3+1))
def poly(a,p,k): return sum(comb(a,i)*2**i*p[k-i] for i in range(0,min(a,k)+1) if k-i<len(p))
def jstar(D,D0,n,K):
    P=[(D[i] if i<len(D) else 0)-(D0[i] if i<len(D0) else 0)-2*(D0[i-1] if 0<i<=len(D0) else 0) for i in range(len(D)+1)]
    r=[]
    for k in range(1,K+1):
        a=max(0,-(-(3*k+3-n)//2)); d=poly(a,D,k); r.append((F(poly(a,P,k),d),k,a))
    return min(r)
def cherries(t): return [] if isinstance(t,int) else ([tuple(sorted(t))] if isinstance(t[0],int) and isinstance(t[1],int) else cherries(t[0])+cherries(t[1]))
def copies(A,b,r): return [shift(A,{i:i+b*c for i in range(b)}) for c in range(r)]
def positions(r,kind): return sorted({0}|({r//2} if kind and r>2 else set())|({r-1} if r>1 and (kind or r&(r-1)) else set()))
def all_values(A,B,kind,r,lead):
    """lead(list of (A_c,B_c) with possibly changed copies) -> D"""
    b=len(leaves(A)); n=b*r; D=lead([(A,B)]*r); res={'bv':bv(D,n),'fv':min(D[1:(n-3)//3+1])>0}; cb=set(cherries(B)); best=(F(-1),0); js=(F(10**9),0,0)
    for (i,j) in cherries(A):
        for p in positions(r,kind):
            ch=lambda X:[X if c==p else (A,B) for c in range(r)]
            if (i,j) not in cb and r>1: best=max(best,rho(D,lead(ch((A,hang(B,j,i)))),lead(ch((A,hang(B,i,j)))),n))
            if b>2: js=min(js,jstar(D,lead(ch((without(A,{i,j}),without(B,{i,j})))),n,n+n//2))
    res['rho']=best; res['jstar']=js; return res
def build(pairs,kind):
    T=[];S=[];o=0
    for A,B in pairs:
        L=sorted(leaves(A)); m={v:o+i for i,v in enumerate(L)}; o+=len(L); T.append(shift(A,m)); S.append(shift(B,m))
    return skeleton(T,kind),skeleton(S,kind)
def partitions(n):
    def g(c,q):
        if len(c)==n: yield c,q; return
        for x in range(q+1): yield from g(c+[x],max(q,x+1))
    yield from g([],0)
def convex(T,S,n):
    C=[0]*(n+2)
    for c,q in partitions(n):
        if min(cost(T,c,q))==q-1: C[q-1]+=min(cost(S,c,q))-(q-1)
    return C
def cpp(A,B,kind,r,exact):
    o=subprocess.run(['/tmp/repeat','one']+(['x'] if exact else [])+[str(A).replace(' ',''),str(B).replace(' ',''),'1',str(kind),str(r)],capture_output=True,text=True).stdout
    import re; f=lambda p:float(re.search(p,o).group(1)); return dict(bv=f(r'BV ([\d.e+-]+)'),bvp=f(r'BV\+ ([\d.e+-]+)'),rho=f(r'rho ([\d.e+-]+)'),jstar=f(r'J\* ([\d.e+-]+)'),bridge=f(r'at K ([\d.e+-]+)'),om=f(r'omega ([\d.e+-]+)'))
def rnd(b,g):
    v=list(range(b))
    while len(v)>1: x=v.pop(g.randrange(len(v))); j=g.randrange(len(v)); v[j]=(v[j],x)
    return v[0]
def compare(A,B,kind,r,lead,exact):
    R=all_values(A,B,kind,r,lead); C=cpp(A,B,kind,r,exact); n=len(leaves(A))*r
    ok=abs(float(R['bv'][0][0])-C['bv'])<2e-5 and abs(float(R['rho'][0])-C['rho'])<2e-5 and abs(float(R['jstar'][0])-C['jstar'])<2e-5
    if R['bv'][1] is not None: ok&=abs(float(R['bv'][1])-C['bvp'])<2e-5
    return ok and R['fv'],R,C
def nni_min(n,K):
    best=None
    for s in [(a,x,y,n-a-x-y) for a in range(1,n) for x in range(a,n) for y in range(x,n) if n-a-x-y>=y]:
        cl=[]; o=0
        for m in s: cl.append(skeleton(list(range(o,o+m)),1)); o+=m
        T,S=((cl[0],cl[1]),(cl[2],cl[3])),((cl[0],cl[2]),(cl[1],cl[3])); q=F(lead_brute(T,S)[K],2*convex(T,S,n)[K]); best=q if best is None else min(best,q)
    return best
def brute_case(j):
    b,r,kind,seed=j; g=random.Random(seed); n=b*r
    while True:
        A,B=rnd(b,g),rnd(b,g)
        if any(lead_brute(*build([(A,B)]*2,0))): break      # rooted clusters differ
    lb=lambda pr:lead_brute(*build(pr,kind))
    msg=lambda pr:(lambda N:lead_big([packed(X,Y,N) for X,Y in pr],kind,N))(sum(len(leaves(X)) for X,_ in pr))
    ok,R,C=compare(A,B,kind,r,lb,True); D=lb([(A,B)]*r); ok2=D==msg([(A,B)]*r)
    line=f'n={n} kind={kind} {A} | {B}: two-colour values agree {ok}, packed count agrees {ok2}'
    if n<=9:
        T,S=build([(A,B)]*r,kind); K=(n-3)//3; v=float(F(D[K],2*convex(T,S,n)[K])/nni_min(n,K)); okb=abs(v-C['bridge'])<2e-4; line+=f', bridge agrees {okb} ({v:.4f})'; ok&=okb
    elif n<=10:   # bridge without the neighbour normalisation: ratio of two pairs with the same n
        T,S=build([(A,B)]*r,kind); A2=B; B2=A; T2,S2=build([(A2,B2)]*r,kind); K=(n-3)//3
        v=float(F(D[K],convex(T,S,n)[K])/F(lead_brute(T2,S2)[K],convex(T2,S2,n)[K])); c=C['bridge']/cpp(A2,B2,kind,r,True)['bridge']; okb=abs(v-c)<1e-3; line+=f', bridge ratio agrees {okb} ({v:.4f})'; ok&=okb
    return ok and ok2,line
if __name__=='__main__':
    if sys.argv[1]=='brute':
        from multiprocessing import Pool
        jobs=[(b,r,kind,17*b+r+100*kind) for b,r in ((3,3),(5,2),(3,4),(4,3),(6,2),(7,2),(2,5),(4,2)) if b*r>=9 and b>2 for kind in (0,1)]
        with Pool(4) as p: R=[x for x in p.imap(brute_case,jobs,chunksize=1) if not print(x[1],flush=True)]
        print(len(R),'cases,',sum(not x[0] for x in R),'differences')
    else:
        A,B=ast.literal_eval(sys.argv[2]),ast.literal_eval(sys.argv[3]); kind=int(sys.argv[4])
        for r in map(int,sys.argv[5:]):
            memo={}
            def lead(pr):
                N=sum(len(leaves(X)) for X,_ in pr); return lead_big([memo.setdefault((str(X),str(Y),N),None) or memo.__setitem__((str(X),str(Y),N),packed(X,Y,N)) or memo[str(X),str(Y),N] for X,Y in pr],kind,N)
            ok,R,C=compare(A,B,kind,r,lead,False)
            print(f"r={r} n={r*len(leaves(A))}: all in range positive {R['fv']}; BV min {float(R['bv'][0][0]):.6f} at j={R['bv'][0][1]}, BV+ {R['bv'][1] and round(float(R['bv'][1]),6)}; rho {float(R['rho'][0]):.6f}; J* {float(R['jstar'][0]):.6f} at k,a={R['jstar'][1:]}; agrees with repeat.cpp {ok}",flush=True)
