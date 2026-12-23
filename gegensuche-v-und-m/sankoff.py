"""Independent recount of the counterexample to V: Sankoff's algorithm over all 2^(n-1) colourings (no Fitch messages).
Usage: python3 sankoff.py 20.  The third count, by edge disjoint paths, is in menger.py."""
import numpy as np, sys
from fractions import Fraction as Q
def sankoff(t,n):
    N=1<<(n-1)
    def go(t):
        if isinstance(t,int):
            c=((np.arange(N,dtype=np.int64)>>t)&1).astype(np.int8); return c*60,(1-c)*60
        a=go(t[0]); b=go(t[1]); return np.minimum(a[0],a[1]+1)+np.minimum(b[0],b[1]+1), np.minimum(a[1],a[0]+1)+np.minimum(b[1],b[0]+1)
    a,b=go(t); return np.minimum(a,b)
def D_sankoff(T,S,n):            # leaf n-1 always has colour 0; doubled
    t,s=sankoff(T,n).astype(int),sankoff(S,n).astype(int); w=s-t; return [2*int(w[t==k].sum()) for k in range(t.max()+1)]
if __name__=="__main__":
    from vlib import cherry
    n=int(sys.argv[1]); T,S,_=cherry(n); print(T); print(S); D=D_sankoff(T,S,n); r=[]; s=0
    for d in D[1:]: s+=d; r.append(s//2)
    # F_0,F_1,F_2 by hand: u^a = 1 + a w + a(a+4)/2 w^2 + ...
    a0,a1=8-n,11-n; F=[r[0], r[1]+a0*r[0], r[2]+a1*r[1]+Q(a0*(a0+4),2)*r[0]]; e=n-2; G=[Q(F[0]),Q(F[1],e),F[2]/Q(e*(e+4),2)]
    print("n",n,"D",D[:5],"r",r[:4],"F",[str(x) for x in F],"G",[str(x) for x in G],[float(x) for x in G],"V fails" if G[2]>G[1] else "V ok at K=1")
