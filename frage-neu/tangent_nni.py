"""SG for a single nearest-neighbour swap with block sizes d (exact, R = product of X_d)"""
from fractions import Fraction as Fr
from functools import reduce
def mul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return r
def add(a,b): return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))]
X=[[0],[1],[1]]
for d in range(3,200): X.append(add(X[-1],[0]+[2*c for c in X[-2]]))
def lengths(n):
    a,b=[2,2],[2,6]   # n=2, 3 leaves: 2+2z, 2+6z ; N_n = N_{n-1}+2z N_{n-2}
    for _ in range(n-3): a,b=b,add(b,[0]+[2*c for c in a])
    return b
def slack(ds,K):
    n=sum(ds); R=reduce(mul,[X[d] for d in ds]); D=mul([0,2,-2],R); N=lengths(n); D+= [0]*(len(N)-len(D)); d=[Fr(D[j],N[j]) for j in range(len(N)) if N[j]]
    return min((d[K]-d[i])/(K-i) for i in range(K))-max((d[j]-d[K])/(j-K) for j in range(K+1,len(d))), d[K]
if __name__=='__main__':
    for ds in ([2,2,2,3],[2,2,2,6],[2,2,2,9],[2,2,2,12],[2,2,2,15],[2,2,2,21],[2,2,2,30],[2,2,14,15],[8,8,8,9]):
        n=sum(ds); K=(n-3)//3; s,v=slack(ds,K); print(ds,'n',n,'K',K,'slack*n^2 %.4f'%float(s*n*n),'delta_K*n %.4f'%float(v*n))
