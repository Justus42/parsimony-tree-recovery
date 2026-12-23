"""python3 elim_depth.py n D : value e if the first 0..D steps use the cherry scheme and the rest the full program"""
import sys
import elim
from lp import shapes
from lp2 import tree_len
n=int(sys.argv[1])
for k,r in shapes(n).items():
    o=[]
    for d in range(0,int(sys.argv[2])+1):
        elim.DEPTH[0]=d;q=elim.solve(tree_len(r,n),n);o.append(q[1] and q[1][:2])
    print(n,k,[float(a[0]) if a else None for a in o],flush=True)
