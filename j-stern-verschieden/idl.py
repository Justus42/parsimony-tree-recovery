import sys,numpy as np, scipy.sparse as sp
from lp import *
from lpj import fun,cher,rm
def pm(p,q):
    r={}
    for a,x in p.items():
        for b,y in q.items(): r[a+b]=r.get(a+b,0)+x*y
    return r
def mult(i,h):
    p={i:1}
    for _ in range(h): p=pm(p,{0:1,1:2})
    return p
CN=[[(0,1),(2,-1),(3,-1)],[(2,1)],[(3,1)],[(4,1)],[(1,1),(4,-2)]] # P,q,a,b,D
def setup(M,deg,hyJ,G):
    gens=[];names=[]
    def addg(P,name,short):
        base=max((e for p in P for e,c in p.items() if c),default=0)
        for i in range(deg+1):
            for h in range(deg+1-i):
                if i+h+base>deg: continue
                if 2*h+3*i<short: continue
                # only minimal ones needed plus extra
                m=mult(i,h);gens.append([pm(p,m) for p in P]);names.append((name,i,h))
    for m in range(1,M):
        for P,t,s in G[m]:
            addg(P,("P",t,s),M-m)
            if hyJ:
                for c in cher(t):
                    a,b=rm(t,c),rm(s,c)
                    if a is None: continue
                    Q=fun(a,b);R=[dict(p) for p in P]
                    for x,y in zip(R,Q):
                        for e,cc in pm(y,{0:1,1:2}).items(): x[e]=x.get(e,0)-cc
                    if any(v for p in R for v in p.values()): addg(R,("J",t,s,c),M-m)
    for m in range(1,M+1):
        for P,t,s in G[m]:
            Q=[dict(P[0]),dict(P[1]),{},{},{},{},{}]
            if any(v for p in Q for v in p.values()): addg(Q,("K",t,s),M-m)
    for j,cn in enumerate(CN):
        P=[{} for _ in range(7)]
        for k,v in cn: P[k]={0:v}
        for i in range(deg+1):
            for h in range(deg+1-i):
                m=mult(i,h);gens.append([pm(p,m) for p in P]);names.append((("C","PqabD"[j]),i,h))
    r=[];c=[];v=[]
    for g,P in enumerate(gens):
        for k,p in enumerate(P):
            for e,x in p.items():
                if x: r.append(k*(deg+1)+e);c.append(g);v.append(float(x))
    return sp.csc_matrix((v,(r,c)),shape=(7*(deg+1),len(gens))),names
def solve(A,P,deg):
    b=np.zeros(7*(deg+1))
    for k,p in enumerate(P):
        for e,x in p.items(): b[k*(deg+1)+e]+=x
    r=linprog(np.ones(A.shape[1]),A_eq=A,b_eq=b,bounds=(0,None),method="highs")
    return r
if __name__=="__main__":
    M=int(sys.argv[1]);deg=int(sys.argv[2]);hy=sys.argv[3]=="1"
    G={m:gadgets(m) for m in range(1,M+1)}
    A,names=setup(M,deg,hy,G);print("gens",A.shape)
    bad=[]
    for P,t,s in G[M]:
        r=solve(A,P,deg)
        if r.status!=0: bad.append((t,s,r.status))
        elif len(sys.argv)>4: print(t,s,[(names[i],round(x,4)) for i,x in enumerate(r.x) if x>1e-9])
    print(f"M={M} deg={deg} hyJ={hy}: no identity for {len(bad)} of {len(G[M])}")
    for b in bad[:25]: print("  ",*b)
