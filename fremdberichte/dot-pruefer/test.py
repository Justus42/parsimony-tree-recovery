import numpy as np, itertools, random, math, json, os
from functools import lru_cache
R=random.Random(231223)
def tree(labels):
    pool=list(labels)
    while len(pool)>1:
        a=pool.pop(R.randrange(len(pool))); b=pool.pop(R.randrange(len(pool)))
        pool.append((a,b))
    return pool[0]
def cater(labels):
    l=list(labels); t=(l[0],l[1])
    for a in l[2:]: t=(t,a)
    return t
def expand(t,blocks):
    if isinstance(t,int): return blocks[t]
    return (expand(t[0],blocks),expand(t[1],blocks))
def poladd(a,b):
    c=np.zeros(max(len(a),len(b)),dtype=np.int64)
    c[:len(a)]+=a;c[:len(b)]+=b;return c
def conv(a,b):return np.convolve(a,b)
def combine(a,b):
    z=a&b;return z if z else a|b
@lru_cache(None)
def block(t):
    if isinstance(t,int):return {1:np.array([1],dtype=np.int64),2:np.array([1],dtype=np.int64),3:np.array([0],dtype=np.int64)}
    a,b=map(block,t); out={i:np.array([0],dtype=np.int64) for i in (1,2,3)}
    for i,j in itertools.product((1,2,3),repeat=2):
        p=conv(a[i],b[j]);w=combine(i,j)
        if not i&j:p=np.r_[0,p]
        out[w]=poladd(out[w],p)
    return out
def size(t):return 1 if isinstance(t,int) else size(t[0])+size(t[1])
def score(t,states):
    if isinstance(t,int):return states[t], np.zeros(states.shape[1],np.int16)
    a,x=score(t[0],states);b,y=score(t[1],states);v=a&b
    return np.where(v,v,a|b),x+y+(v==0)
@lru_cache(None)
def states(b):
    q=np.arange(3**b,dtype=np.int64)
    a=np.array([(q//(3**i))%3+1 for i in range(b)],dtype=np.uint8)
    amb=np.sum((a==3)*(1<<np.arange(b,dtype=np.int64))[:,None],axis=0)
    return a,amb
def joint(T,S,blocks):
    n=sum(map(size,blocks));b=len(blocks);m=n//2+1
    # directly enumerate only the feasible message states
    vals=[tuple(j for j,p in block(t).items() if p.any()) for t in blocks]
    if all(len(x)==2 for x in vals):
        q=np.arange(2**b,dtype=np.int64);a=np.array([(q>>i&1)+1 for i in range(b)],dtype=np.uint8);amb=np.zeros(len(q),dtype=np.int64)
    elif all(len(x)==3 for x in vals):a,amb=states(b)
    else:
        a=np.array(list(itertools.product(*vals)),dtype=np.uint8).T
        amb=np.sum((a==3)*(1<<np.arange(b,dtype=np.int64))[:,None],axis=0)
    _,x=score(T,a);_,y=score(S,a)
    # group on ambiguous mask and pair scores with bincount
    counts=np.bincount((amb*m+x)*m+y,minlength=(1<<b)*m*m).reshape(-1,m,m)
    out=np.zeros((m,m),dtype=np.int64)
    for mask in np.unique(amb):
        p=np.array([1],dtype=np.int64)
        for i,t in enumerate(blocks): p=conv(p,block(t)[3 if mask>>i&1 else 1])
        rr,cc=np.nonzero(counts[mask]);v=counts[mask,rr,cc]
        for j,c in enumerate(p):
            if c:
                assert rr.max()+j<m and cc.max()+j<m
                out[rr+j,cc+j]+=v*c
    assert out.sum()==2**n and np.array_equal(out.sum(axis=0),out.sum(axis=1))
    return out
def direct(T,S,n):
    q=np.arange(2**n,dtype=np.int64);a=np.array([(q>>i&1)+1 for i in range(n)],dtype=np.uint8)
    _,x=score(T,a);_,y=score(S,a);m=n//2+1
    return np.bincount(x*m+y,minlength=m*m).reshape(m,m)
def tests(M,n):
    m=len(M);r=np.arange(m);d=M@(r)-r*M.sum(axis=1);c=M.sum(axis=1)
    H=np.cumsum(d)
    A=np.array([sum(int(M[i,j])*(2*j-2*k-1) for i in range(k+1) for j in range(k+1,m)) for k in range(m)])
    B=np.array([sum(int(M[i,j])*(2*k+1-2*j) for j in range(k+1) for i in range(k+1,m)) for k in range(m)])
    assert np.array_equal(A+B,2*H) and np.all(H>=0)
    for k in range(1,(n-3)//3+1):
        assert d[k]>0
        if A[k]<A[k-1] or B[k]<B[k-1]:
            yield ("flux",k,[int(A[k-1]),int(A[k]),int(B[k-1]),int(B[k]),int(d[k])])
        if k>=2:
            l=int(d[k])*int(c[k-1])*(n-3*k+1)
            h=int(d[k-1])*int(c[k])*(n-3*k-2)
            if l<h:yield ("ratio",k,[l,h,int(d[k-1]),int(d[k]),int(c[k-1]),int(c[k])])
    # basis coefficients of H/z with binomial padding, n>=10
    b=n//2-2
    coeff=[]
    for j in range(b+1):
        a=int(H[j+1])-sum(coeff[i]*math.comb(b-i,j-i)*2**(j-i) for i in range(j))
        coeff.append(a)
    if min(coeff)<0:yield ("cone",0,coeff)
def makeblocks(n,b):
    sizes=[1]*b
    for _ in range(n-b):sizes[R.randrange(b)]+=1
    B=[];offset=0
    for sz in sizes:B.append(tree(range(offset,offset+sz)));offset+=sz
    return tuple(B)
def pairs(n,reps):
    b=n if n<=15 else min(10,n)
    for j in range(reps):
        if j==0 and n>=10:
            b0=4;B=makeblocks(n,b0);T=((0,1),(2,3));S=((0,2),(1,3))
        else:
            b0=b;B=tuple(range(b0)) if n<=15 else makeblocks(n,b0)
            labels=list(range(b0))
            T=cater(labels) if j%4==0 else tree(labels)
            R.shuffle(labels)
            if j%4==0:S=cater(labels)
            elif j%4==1:
                a,c=R.sample(labels,2)
                def swap(t):return (c if t==a else a if t==c else t) if isinstance(t,int) else tuple(map(swap,t))
                S=swap(T)
            else:S=tree(labels)
        yield T,S,B
if __name__=="__main__":
    found={}; total=0; byn={}
    for n in range(10,34):
        byn[n]=[0,0]
        for T,S,B in pairs(n,30):
            M=joint(T,S,B)
            if not np.any(M-np.diag(np.diag(M))):continue
            if n<=14 and byn[n][0]<2:assert np.array_equal(M,direct(expand(T,B),expand(S,B),n))
            byn[n][0]+=1
            for key,k,result in tests(M,n):
                if key not in found:
                    found[key]=(n,k,result,T,S,B,M.tolist())
                    print("COUNTEREXAMPLE",key,json.dumps(found[key]),flush=True)
                byn[n][1]+=1
        total+=byn[n][0]
        print("n",n,byn[n],flush=True)
    print("total",total,"found",list(found),flush=True)
    json.dump(found,open("counter.json","w"))
