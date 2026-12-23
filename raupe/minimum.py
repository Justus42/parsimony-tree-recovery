"""min of D_k over symmetric submodular s with mean of t, with four choices of the normalisation; floating point"""
from cone import *
for n in range(6,14):
    C=Cone(n);K=n//2;mu=sum(j*C.N[j] for j in range(K+1))/2**n;tot=C.w/2**n;m=C.S.m;e=lambda i:np.eye(1,m,i)[0]
    sg=[(e(i),1.) for i in C.single];les_s1=[(-e(i),-1.) for i in np.nonzero(C.t>0)[0]]
    ks=[k for k in range(1,K) if n>=3*k+1][-2:]
    for k in ks:
        r=[]
        for name,eqs,les in (('single=1',sg,[]),('single<=1',[],sg),('s>=1',[],les_s1),('single<=1,s>=1',[],sg+les_s1)):
            r.append((name,round(float((C.mini(C.level(k),[(tot,mu)]+eqs,les,ub=n//2)-k)*C.N[k]),3)))
        print(n,k,'rand' if n>=3*k+3 else 'drunter',r,flush=True)
