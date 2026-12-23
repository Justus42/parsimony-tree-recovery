"""All unrooted binary tree shapes with n leaves. Every such tree, cut at a leaf, is a rooted binary tree with n-1 leaves hung on that leaf;
so list all rooted shapes (Wedderburn-Etherington) and identify them by the smallest string over all n leaf rootings."""
import sys
from functools import lru_cache
@lru_cache(None)
def rooted(m):
    if m==1: return ('l',)
    out=set()
    for a in range(1,m//2+1):
        for x in rooted(a):
            for y in rooted(m-a): out.add('('+min(x,y)+max(x,y)+')')
    return tuple(sorted(out))
def parse(s):
    """adjacency of leaf + rooted shape"""
    adj=[[]];pos=0
    def rec(p):
        nonlocal pos
        v=len(adj);adj.append([p]);adj[p].append(v);ch=s[pos];pos+=1
        if ch=='(':
            rec(v);rec(v);assert s[pos]==')';pos+=1
        return v
    rec(0);return adj
def key(s):
    adj=parse(s);memo={}
    def f(v,p):
        if (v,p) not in memo:
            c=sorted(f(u,v) for u in adj[v] if u!=p);memo[v,p]='l' if not c else '('+''.join(c)+')'
        return memo[v,p]
    return min(f(adj[v][0],v) for v in range(len(adj)) if len(adj[v])==1)
def shapes(n):
    return sorted({key(r) for r in rooted(n-1)})
def postfix(s):
    """whole tree (leaf + s) in postfix, leaves numbered in reading order"""
    return 'l'+s.replace('(','').replace(')','+')+'+'
if __name__=='__main__':
    n=int(sys.argv[1]);L=shapes(n);open(f'shapes{n}.txt','w').write('\n'.join(postfix(s) for s in L)+'\n');print(n,len(L))
