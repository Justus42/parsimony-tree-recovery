"""Trees as nested tuples, Fitch count on arrays of leaf sets."""
import numpy as np

def trees(n):
    """all binary trees on leaves 0..n-1 as nested tuples rooted at leaf n-1"""
    def ins(t,i):
        yield (t,i)
        if isinstance(t,tuple):
            for a in ins(t[0],i): yield (a,t[1])
            for b in ins(t[1],i): yield (t[0],b)
    L=[0]
    for i in range(1,n-1): L=[u for t in L for u in ins(t,i)]
    return [(t,n-1) for t in L]
def rgs(n):
    out=[]
    def g(x,m):
        if len(x)==n: out.append(x); return
        for q in range(m+1): g(x+[q],max(m,q+1))
    g([],0); return np.array(out)
def fitch(t,leaf):
    if not isinstance(t,tuple): return leaf[t],0
    a,la=fitch(t[0],leaf); b,lb=fitch(t[1],leaf); c=a&b; e=c==0
    return np.where(e,a|b,c),la+lb+e.astype(np.int16)
def shape(t):
    adj={}
    def walk(u):
        if isinstance(u,tuple):
            me=object(); adj[me]=[]
            for w in u:
                k=walk(w); adj[me].append(k); adj[k].append(me)
            return me
        me=object(); adj[me]=[]; return me
    a=walk(t[0]); b=walk(t[1]); adj[a].append(b); adj[b].append(a)
    f=lambda v,p:'('+''.join(sorted(f(w,v) for w in adj[v] if w is not p))+')'
    return min(f(v,None) for v in adj if len(adj[v])==1)

