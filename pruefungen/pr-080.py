"""Reviewer's count for pull request 80, independent of the Lean code and of the programs in the repo.
Run: python3 -I pr-080.py 12 (needs numpy, about 5 seconds)
Trees = frozensets of splits; SPR by literally cutting an edge, smoothing, subdividing, rejoining."""
import sys
import numpy as np
from collections import defaultdict
sys.setrecursionlimit(10000)
def splits(adj,n):
    out=set()
    def side(p,v):
        m=1<<v if v<n else 0
        for w in adj[v]:
            if w!=p: m|=side(v,w)
        if v>=n: out.add(m)
        return m
    side(None,0) if n<3 else [side(0,w) for w in adj[0]]
    return frozenset(out)      # clusters not containing leaf 0
def copy(a): return {v:set(s) for v,s in a.items()}
def add_leaf(adj,l,u,v):
    a=copy(adj); c=max(max(a),99)+1
    a[u].remove(v);a[v].remove(u); a[c]={u,v,l}; a[u].add(c);a[v].add(c);a[l]={c}; return a
def edges(a): return [(u,v) for u in a for v in a[u] if u<v]
def all_trees(n):
    ts=[{0:{1},1:{0}}]
    for l in range(2,n): ts=[add_leaf(t,l,u,v) for t in ts for u,v in edges(t)]
    return ts
def spr(adj):
    """every directed edge (c -> r): r's side is the subtree, c is smoothed"""
    for c in adj:
        for r in adj[c]:
            if len(adj[c])!=3: continue      # c a leaf: the rest is one vertex, no edge to join to
            a=copy(adj); a[c].remove(r); a[r].remove(c)
            u,v=a.pop(c); a[u].remove(c);a[v].remove(c);a[u].add(v);a[v].add(u)
            comp={u};st=[u]
            while st:
                for w in a[st.pop()]:
                    if w not in comp: comp.add(w);st.append(w)
            for x,y in edges(a):
                if x in comp:
                    b=copy(a); b[x].remove(y);b[y].remove(x);b[c]={x,y,r};b[x].add(c);b[y].add(c);b[r].add(c)
                    yield b
def scores(adj,n):
    """min-plus over all states, not Fitch: cost table per vertex, for all characters at once"""
    F=np.arange(1<<n)
    def cost(p,v):
        if v<n:
            one=(F>>v&1).astype(np.int8); t=[99*one,99*(1-one)]
        else: t=[np.zeros(1<<n,np.int8)]*2
        for w in adj[v]:
            if w!=p:
                s=cost(v,w); t=[t[0]+np.minimum(s[0],s[1]+1),t[1]+np.minimum(s[1],s[0]+1)]
        return t
    return np.minimum(*cost(None,max(adj))).astype(np.int64)
def shape(adj,n):
    def can(p,v): return '('+''.join(sorted(can(v,w) for w in adj[v] if w!=p))+')'
    return min(can(None,v) for v in adj)
for n in range(4,int(sys.argv[1])+1):
    # one labelled tree per shape is enough, since relabelling is a symmetry
    reps=[{0:{1},1:{0}}]
    for l in range(2,n):
        d={}
        for t in reps:
            for u,v in edges(t): x=add_leaf(t,l,u,v); d.setdefault(shape(x,n),x)
        reps=list(d.values())
    worst=defaultdict(lambda:10**9); cnt=set()
    for t in reps:
        me=splits(t,n); nb={}
        for b in spr(t): nb.setdefault(splits(b,n),b)
        nb.pop(me); cnt.add(len(nb)); s=scores(t,n)
        for b in nb.values():
            q=scores(b,n); d=np.bincount(s,weights=q-s,minlength=n)
            for k in range(1,n//2+1): worst[k]=min(worst[k],int(d[k]))
    print(f"n={n} shapes={len(reps)} neighbours={cnt} formula 2(n-3)(2n-7)={2*(n-3)*(2*n-7)}",
      "min diff:",{k:(w,'in range' if n>=3*k+3 else 'outside') for k,w in worst.items()},flush=True)
    assert all(w>0 for k,w in worst.items() if n>=3*k+3)
# Claim D on all labelled trees with 6 leaves, k=1
n=6; ts={splits(t,n):t for t in all_trees(n)}; sc={s:scores(t,n) for s,t in ts.items()}; ok=True
nb={s:{splits(b,n) for b in spr(t)} for s,t in ts.items()}
for T in ts:
    A=[f for f in range(1<<n) if sc[T][f]==1]; tot={s:sum(sc[s][f] for f in A) for s in ts}
    ok&=all(s==T or min(tot[x] for x in nb[s])<tot[s] for s in ts)
print("n=6,k=1:",len(ts),"trees, claim D holds:",ok)
