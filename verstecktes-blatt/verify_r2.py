# Independent check of the r=2 counterexample: T' on 7 leaves, hidden H={0,1}, visible 2..6 -> relabelled 0..4 ; S on visible
import itertools
from base import *
Tp=((((((0,3),4),5),6),(1,2))); n=7; H=[0,1]; vis=[2,3,4,5,6]
S=(0,(1,((2,3),4)))   # on visible labels 0..4 = original 2..6
def length(tree,col):   # plain recursive Fitch, col: dict leaf->colour or None (absent)
    def rec(v):
        if isinstance(v,int):
            c=col.get(v)
            return (None,0) if c is None else ({c},0)
        a,ca=rec(v[0]); b,cb=rec(v[1])
        if a is None: return b,ca+cb
        if b is None: return a,ca+cb
        i=a&b
        return (i,ca+cb) if i else (a|b,ca+cb+1)
    return rec(tree)[1]
W=[0]*10
for y in itertools.product([0,1],repeat=5):
    colv={vis[q]:y[q] for q in range(5)}
    tX=length(Tp,colv); sX=length(S,{q:y[q] for q in range(5)})
    d=sX-tX
    for r in range(3):
        for Z in itertools.combinations(H,r):
            sign=(-1)**(2-r)
            for cz in itertools.product([0,1],repeat=r):
                col=dict(colv); col.update({Z[q]:cz[q] for q in range(r)})
                W[length(Tp,col)]+=sign*d
print("W =",W)
