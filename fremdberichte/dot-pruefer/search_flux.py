from test import *
from fractions import Fraction
import sys
def measures(M,n):
    m=len(M); r=np.arange(m);d=M@r-r*M.sum(axis=1)
    A=np.array([sum(int(M[i,j])*(2*j-2*k-1) for i in range(k+1) for j in range(k+1,m)) for k in range(m)])
    B=np.array([sum(int(M[i,j])*(2*k+1-2*j) for j in range(k+1) for i in range(k+1,m)) for k in range(m)])
    l=[]
    for k in range(1,(n-3)//3+1):
        a,b=int(A[k]-A[k-1]),int(B[k]-B[k-1]); assert a+b==2*d[k]
        if d[k]<=0: raise ValueError((n,k,d[k]))
        l.append((Fraction(min(a,b),int(d[k])),k,a,b,int(d[k])))
    return min(l)
def swap(t,i,j):
    return (j if t==i else i if t==j else t) if isinstance(t,int) else tuple(swap(v,i,j) for v in t)
def alter(t):
    # a random leaf swap or rotation at a random rooted internal edge
    def paths(t,p=()):
        if isinstance(t,int):return []
        return [p]+paths(t[0],p+(0,))+paths(t[1],p+(1,))
    def get(t,p):
        for i in p:t=t[i]
        return t
    def put(t,p,r):
        if not p:return r
        q=list(t);q[p[0]]=put(q[p[0]],p[1:],r);return tuple(q)
    if R.random()<0.5:
        l=list(leaves(t));a,b=R.sample(l,2);return swap(t,a,b)
    p=R.choice(paths(t));a,b=get(t,p)
    if isinstance(a,int):a,b=b,a
    if isinstance(a,int):return t
    if R.random()<0.5:c,d=a
    else:d,c=a
    return put(t,p,((c,b),d))
def leaves(t):
    if isinstance(t,int):yield t
    else:
        yield from leaves(t[0]);yield from leaves(t[1])
def record(n,T,S,B,M,best):
    rec=measures(M,n)
    if rec[0]<best[0]:
        best=rec
        print("BEST",n,str(rec[0]),rec[1:],json.dumps([T,S,B]),flush=True)
        if rec[0]<0:
            print("COUNTEREXAMPLE",M.tolist(),flush=True)
            json.dump([n,T,S,B,M.tolist(),list(map(str,rec))],open("flux-counter.json","w"));sys.exit(0)
    return rec,best
if __name__=="__main__":
    n=int(sys.argv[1]);its=int(sys.argv[2]);R.seed(34112+n);b=n if n<=15 else min(10,n)
    best=(Fraction(2),);nc=0
    for phase in range(its//50):
        if phase%5==0:
            # find dense common cherry patterns, exact scores
            b0=min(b,(n+1)//2)
            sizes=[2]*b0
            if sum(sizes)>n:sizes[0]-=sum(sizes)-n
            while sum(sizes)<n:sizes[R.randrange(b0)]+=1
            B=[];offset=0
            for sz in sizes:B.append(tree(range(offset,offset+sz)));offset+=sz
            B=tuple(B)
        elif n<=15:
            b0=b;B=tuple(range(b0))
        else:
            b0=b;B=makeblocks(n,b0)
        T=tree(range(b0));S=alter(T);local=(Fraction(2),)
        for j in range(50):
            if j:
                if R.random()<.5:T1,S1=alter(T),S
                else:T1,S1=T,alter(S)
            else:T1,S1=T,S
            M=joint(T1,S1,B)
            if np.count_nonzero(M-np.diag(np.diag(M)))==0:continue
            nc+=1
            rec,best=record(n,T1,S1,B,M,best)
            if rec[0]<local[0] or R.random()<.03:
                T,S,local=T1,S1,rec
    print("END",n,nc,best,flush=True)
