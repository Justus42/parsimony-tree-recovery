import numpy as np, itertools, random
def leaves(t): return [t] if isinstance(t,int) else leaves(t[0])+leaves(t[1])
def cols(n):
    x=np.arange(2**n)
    return [(1-2*((x>>i)&1)).astype(np.int8) for i in range(n)]
def fitch(t,X):
    if isinstance(t,int): return X[t],np.zeros(X[0].shape,np.int8)
    a,p=fitch(t[0],X); b,q=fitch(t[1],X)
    return np.sign(a+b).astype(np.int8), p+q+(a*b==-1)
def insert(t,l):
    yield (t,l)
    if not isinstance(t,int):
        for a in insert(t[0],l): yield (a,t[1])
        for b in insert(t[1],l): yield (t[0],b)
def alltrees(n):
    "unrooted trees on 0..n-1, rooted at leaf 0: (0,sub)"
    ts=[1]
    for l in range(2,n): ts=[u for t in ts for u in insert(t,l)]
    return [(0,t) for t in ts]
def canon(t):
    # unrooted shape canonical form
    adj={}; c=[0]
    def go(t):
        me=c[0]; c[0]+=1; adj[me]=[]
        if not isinstance(t,int):
            for ch in t:
                k=go(ch); adj[me].append(k); adj[k].append(me)
        return me
    a=go(t[0]); b=go(t[1]); adj[a].append(b); adj[b].append(a)
    lv=[v for v in adj if len(adj[v])==1]
    def cf(v,p): 
        r=sorted(cf(w,v) for w in adj[v] if w!=p); return '('+''.join(r)+')'
    return min(cf(v,None) for v in lv)
def shapes(n):
    d={}
    if n<=8:
        for t in alltrees(n): d.setdefault(canon(t),t)
    else:
        for t in shapes(n-1):
            for u in insert(t[1],n-1): d.setdefault(canon((0,u)),(0,u))
    return list(d.values())
def clusters(t):
    "clusters of the unrooted tree: both sides of each edge, as rooted subtrees"
    out=[]
    def go(t,up):
        # up = rooted tree on the other side
        out.append(t)
        if up is not None: out.append(up)
        if not isinstance(t,int):
            a,b=t
            go(a,b if up is None else (b,up)); go(b,a if up is None else (a,up))
    go(t[0],t[1]); go(t[1],t[0])
    d={}
    for c in out: d.setdefault(frozenset(leaves(c)),c)
    return d
def project(f,C,n):
    "E[f|x_C] as array over all x"
    g=f.astype(float)
    for i in range(n):
        if i not in C:
            sh=g.reshape(-1,2,2**i); m=sh.mean(1,keepdims=True); g=np.broadcast_to(m,sh.shape).reshape(-1)
    return g
def rnd_tree(n,rng=random):
    t=1
    for l in range(2,n): t=rng.choice(list(insert(t,l)))
    p=list(range(1,n)); rng.shuffle(p)
    def m(t): return p[t-1] if isinstance(t,int) else (m(t[0]),m(t[1]))
    return (0,m(t))
