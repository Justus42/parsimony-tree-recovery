"""A block x moves from one end of a common chain to the other: T = ((x,u1),u2,...,um), S = (u1,...,um,x).  Exact lead and sum of W."""
from nested import *
def vec(j,t): return {a:v[0] for (a,_),v in j.up(t)[0].items()}
def move(x,units,ks=None):
    n=leaves(x)+sum(map(leaves,units)); j=Joint(n+20); w=j.w; m=len(units); VX=vec(j,x); V=[vec(j,u) for u in units]; C=COMB
    def put(d,k,p): 
        if p: d[k]=d.get(k,0)+p
    Dtot=0; W=0
    for mu,px in VX.items():
        # left tables: messages from units < i (T with x, S without), weight cost T, with E = sum cost S - cost T
        L=[None]*(m+1); a={}
        L[0]={(mu,0):(px,0)}                      # 0: nothing yet
        for i in range(m):
            N={}
            for (lt,ls),(p,e) in L[i].items():
                for u,q in V[i].items():
                    if not q: continue
                    c,k=C[lt,u]; d,h=(u,0) if ls==0 else C[ls,u]
                    y=N.get((c,d),(0,0)); N[c,d]=(y[0]+((p*q)<<(w*k)), y[1]+((e*q+(h-k)*p*q)<<(w*k)))
            L[i+1]=N
        for (lt,ls),(p,e) in L[m].items(): Dtot+=e+C[ls,mu][1]*p
        R=[None]*(m+1); R[m]={(0,mu):1}           # messages from units >= i (T without, S with x)
        for i in range(m-1,0,-1):
            N={}
            for (rt,rs),p in R[i+1].items():
                for u,q in V[i].items():
                    if not q: continue
                    c,k=(u,0) if rt==0 else C[rt,u]; put(N,(c,C[rs,u][0]),(p*q)<<(w*k))
            R[i]=N
        for i in range(m):
            O={}
            for (lt,ls),(p,_) in L[i].items():
                for (rt,rs),q in R[i+1].items():
                    a,k=(lt,0) if rt==0 else C[lt,rt]; b=rs if ls==0 else C[ls,rs][0]
                    put(O,(a,b),(p*q)<<(w*k))
            W+=j.down(units[i],O)
    # leaves of x: outside message of T at the left end, of S at the right end
    st={}
    for u,q in V[0].items(): put(st,(u,tuple(C[r,u] for r in (1,2,3))),q)
    for i in range(1,m-1):
        N={}
        for (ml,f),p in st.items():
            for u,q in V[i].items():
                if not q: continue
                g=[]
                for r in (1,2,3): c,k=C[r,u]; o,h=f[c-1]; g.append((o,h+k))
                put(N,(C[ml,u][0],tuple(g)),p*q)
        # costs would grow without bound inside the state: move the common part into the weight
        M={}
        for (ml,g),p in N.items():
            k=min(h for _,h in g); put(M,(ml,tuple((o,h-k) for o,h in g)),p<<(w*k))
        st=M
    O={}
    for (ml,f),p in st.items():
        for u,q in V[m-1].items():
            o,h=f[u-1]; put(O,(o,C[ml,u][0]),(p*q)<<(w*h))
    W+=j.down(x,O)
    ks=ks or [(n-3)//3]; l=coefs(Dtot,ks,w); d=coefs(W,[k-1 for k in ks],w); return n,[(k,a,b) for k,a,b in zip(ks,l,d)]
def trees(x,units):              # the same pair as nested tuples with numbered leaves
    c=itertools.count(); num=lambda t: next(c) if t=='o' else (num(t[0]),num(t[1])); x=num(x); U=[num(u) for u in units]
    T=x
    for u in U[:-1]: T=(T,u)
    S=U[0]
    for u in U[1:]: S=(S,u)
    return (T,U[-1]),(S,x)
