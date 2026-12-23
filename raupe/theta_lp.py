"""largest theta with d_{j+1}-d_j <= theta (d_j-d_{j-1}) on the whole class, and the resulting margin E g; floating point. theta_lp.py N"""
from cone import *
import sys
def thmax(C,j):
    n=C.n;m=C.S.m;e=lambda i:np.eye(1,m,i)[0];sg=[(e(i),1.) for i in C.single]
    f=lambda th:C.mini((1+th)*C.level(j)-th*C.level(j-1)-C.level(j+1),[],sg,ub=n)-((1+th)*j-th*(j-1)-j-1)
    lo=None
    for x in np.linspace(1,0,26):
        if f(x)>-1e-6: lo=x;break
    if lo is None: return None
    hi=lo+.04
    for _ in range(10): c=(lo+hi)/2; lo,hi=(c,hi) if f(c)>-1e-6 else (lo,c)
    return lo
n=int(sys.argv[1]);C=Cone(n);K=n//2;th=[None]+[thmax(C,j) for j in range(1,K)];N=C.N
out=[]
for k in range(1,K):
    g=[0]*(K+1);p=1
    for j in range(k+1,K+1):
        if th[j-1] is None: g[j]=g[j-1]   # placeholder d_j<=d_{j-1}
        else: p*=th[j-1];g[j]=g[j-1]+p
    p=1
    for j in range(k-1,-1,-1):
        g[j]=g[j+1]-p
        if j>0: p=p/th[j] if th[j] else 1e9
    out.append((k,round(float(sum(a*b for a,b in zip(N,g))/2**n),3)))
print(n,'theta',[None if x is None else round(float(x),4) for x in th[1:]],'Eg',out,flush=True)
