"""Small exact checks for ideenrunde/3-verallgemeinern.md (all trees, all partitions of the leaves).
Usage: python3 small.py n"""
import sys, itertools, numpy as np
from fractions import Fraction
n=int(sys.argv[1])

from treelib import trees, rgs, fitch, shape

X=rgs(n); X=X[X.max(1)>0]; cls=X.max(1)+1; leaf=[(1<<X[:,i]).astype(np.int16) for i in range(n)]
TT=trees(n); L=np.array([fitch(t,leaf)[1] for t in TT],dtype=np.int16); print(len(TT),'trees',X.shape[0],'partitions')
reps={}
for i,t in enumerate(TT): reps.setdefault(shape(t),i)
keys=sorted({(int(m),int(k)) for i in reps.values() for m,k in zip(cls,L[i])})
rows=[]
for i in reps.values():
    M=np.array([((cls==m)&(L[i]==k)) for m,k in keys]).astype(np.int64)
    D=L.astype(np.int64)@M.T - (M.sum(1)*np.array([k for m,k in keys]))
    rows.append(np.delete(D,i,0))
D=np.vstack(rows); np.save(f'/tmp/D{n}.npy',D)
P=2**31-1
def rank(A):
    A=np.unique(A,axis=0)[:].astype(object)%P; r=0; A=A.tolist()
    for c in range(len(A[0])):
        p=next((i for i in range(r,len(A)) if A[i][c]),None)
        if p is None: continue
        A[r],A[p]=A[p],A[r]; inv=pow(A[r][c],P-2,P); A[r]=[v*inv%P for v in A[r]]
        for i in range(len(A)):
            if i!=r and A[i][c]:
                f=A[i][c]; A[i]=[(v-f*w)%P for v,w in zip(A[i],A[r])]
        r+=1
    return r
U=np.unique(D,axis=0); U=U[np.random.default_rng(1).permutation(len(U))[:300]]
hi=[j for j,(m,k) in enumerate(keys) if m>=3]
print('rank m>=3:',rank(U[:,hi]))
for j,(m,k) in enumerate(keys):
    if m==2: print('  with (2,%d):'%k, rank(U[:,hi+[j]]))
# kernel idea V3 : Phi(T,S)=sum_{l_T=k}(mu-l_S), two colours
two=cls==2; n2=L[:,two].astype(float)
if n<=7:
    for k in range(1,(n-3)//3+1):
        mu=(3*n-2-(-2.0)**(1-n))/9  # mean over all 2^n colourings
        Phi=(n2==k).astype(float)@(mu-n2.T); Phi=(Phi+Phi.T)/2
        w=np.linalg.eigvalsh(Phi); print('V3 k=%d diag %.3f min eig %.4f max %.3f'%(k,Phi[0,0],w[0],w[-1]))
# LP: is D_{k,2} >= sum c D_{k',m} (m>=3), c>=0, with a substantial share?
try:
    from scipy.optimize import linprog
    V=np.unique(D,axis=0)
    for j,(m,k) in enumerate(keys):
        if m==2 and n>=3*k+3:
            good=[h for h in hi if D[:,h].min()>=0 and D[:,h].max()>0]
            A=V[:,good].astype(float); b=V[:,j].astype(float); s=A.mean(0)
            r=linprog(-s/b.mean(),A_ub=A,b_ub=b,bounds=(0,None),method='highs')
            print('LP k=%d best share of the mean of D_{k,2} covered: %.3f'%(k,-r.fun),{keys[g]:round(float(v),4) for g,v in zip(good,r.x) if v>1e-7})
except ImportError: print('no scipy')
