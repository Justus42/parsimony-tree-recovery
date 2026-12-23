"""usage: instances.py m   ->  T1 | S1 | T2 | S2 (postfix, blocks 0..a-1 and a..m-1), all instances of W with m blocks up to relabelling"""
import itertools
import sys


def ins(t,l):
    yield (t,l)
    if not isinstance(t,int):
        for a in ins(t[0],l): yield (a,t[1])
        for b in ins(t[1],l): yield (t[0],b)


def rooted(m):
    R=[0]
    for i in range(1,m): R=[u for t in R for u in ins(t,i)]
    return R


def clusters(t):
    out=set()
    def f(u):
        if isinstance(u,int): return 1<<u
        s=f(u[0])|f(u[1]); out.add(s); return s
    f(t); return frozenset(out)


def shape(t): return "." if isinstance(t,int) else "("+"".join(sorted((shape(t[0]),shape(t[1]))))+")"


def sides(a):
    R=rooted(a); C=[clusters(t) for t in R]; shp={}
    for t in R: shp.setdefault(shape(t),t)
    full=(1<<a)-1; red=[]; non=[]
    perms=list(itertools.permutations(range(a)))
    def rel(c,p): return frozenset(sum(1<<p[i] for i in range(a) if s>>i&1) for s in c)
    for t in shp.values():
        ct=clusters(t); aut=[p for p in perms if rel(ct,p)==ct]; seen=set()
        for s,cs in zip(R,C):
            if cs in seen or cs==ct: continue
            common=ct&cs
            if any(bin(x).count("1")==2 for x in common): continue
            seen|={rel(cs,p) for p in aut}
            (non if any(bin(x).count("1")==a-1 for x in common) else red).append((t,s))
    return red,non


def post(t,o): return [t+o] if isinstance(t,int) else post(t[0],o)+post(t[1],o)+[-1]


if __name__=="__main__":
    m=int(sys.argv[1]); memo={a:sides(a) for a in range(3,m-2)}
    for a in range(3,m//2+1):
        b=m-a
        A=memo[a][0]; Bs=memo[b][0]+memo[b][1]
        for i,(t1,s1) in enumerate(A):
            for j,(t2,s2) in enumerate(Bs):
                if a==b and j<i: continue
                print(*post(t1,0),"|",*post(s1,0),"|",*post(t2,a),"|",*post(s2,a))
