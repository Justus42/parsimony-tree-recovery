# optimistic E g of the three-level chain, only from lowering the inner edge next to an end cherry
import sys
from fractions import Fraction as F
from tangents import halves,pm,ad,sh
def run(n,off):
    L=halves(n);d0,d1,d2=L[n-1];s=ad(d1,d2);W=ad([2*c for c in ad(s,sh(s))],[2*c for c in d0]);K=len(W)-1
    G=[2*c for c in sh(pm(ad(L[2][1],L[2][2]),ad(L[n-2][1],L[n-2][2]),K))];G+=[0]*(K+1-len(G))
    d=[-F(a,b) for a,b in zip(G,W)];k=(n-off)//3;th=[None]
    for j in range(1,K):
        e,e1=d[j]-d[j-1],d[j+1]-d[j];th.append(float(e1/e) if e<0 else 0.)
    g=[0.]*(K+1);p=1.
    for j in range(k+1,K+1): p*=max(th[j-1],0) if j-1>=1 else 1;g[j]=g[j-1]+p
    p=1.
    for j in range(k-1,-1,-1): g[j]=g[j+1]-p;p=p/th[j] if j>0 and th[j]>0 else 1e300
    # normal weights as floats
    return k,sum(float(F(a,2**n))*b for a,b in zip(W,g) if a*10**12>2**n),[round(x,3) for x in th[k:k+5]]
for off in (3,2):
    for n in map(int,sys.argv[1:]):
        m=n-(n-off)%3;print('n',m,'n-3k',off,run(m,off),flush=True)
