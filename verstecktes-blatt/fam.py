# Family H_r: T' on visible X (m leaves) + r hidden leaves, S on X.
# W(T',S) = sum_y omega(y) (l(y,S) - l(y,T'|X)),  omega(y) = sum_{Z subset H} (-1)^{|H-Z|} sum_{c_Z} z^{l(y c_Z, T'|X+Z)}
# claim: [z^k](1+2z)^a W >= 0 for m+2a >= 3k+3-2r
import sys, itertools
from base import *
from math import comb
m=int(sys.argv[1]); r=int(sys.argv[2]); c0=int(sys.argv[3]) if len(sys.argv)>3 else 3
n=m+r; K=n+3
trees=all_trees(m); L=np.array([fitch_all(t,m) for t in trees],dtype=np.int64)
def omega(Tp,H):
    # Tp on n leaves; H hidden labels; returns visible list, Omega (2^m x K), tX
    vis=[i for i in range(n) if i not in H]
    full=fitch_all(Tp,n)              # index over n bits
    Om=np.zeros((1<<m,K),dtype=np.int64)
    xs=np.arange(1<<n)
    yidx=np.zeros(1<<n,dtype=np.int64)
    for newi,old in enumerate(vis): yidx|=((xs>>old)&1)<<newi
    arr=full.reshape([2]*n[::-1] if False else [2]*n)  # axes: bit n-1 ... bit 0 (C order => first axis is highest bit)
    for zs in range(r+1):
        for Z in itertools.combinations(H,zs):
            out=[h for h in H if h not in Z]
            A=arr
            for h in out: A=A.min(axis=n-1-h,keepdims=True)
            A=np.broadcast_to(A,arr.shape).reshape(-1)
            # each y,c_Z counted 2^{|out|} times in broadcast -> select entries with hidden-out bits = 0
            sel=np.ones(1<<n,bool)
            for h in out: sel&=((xs>>h)&1)==0
            sign=(-1)**(r-zs)
            np.add.at(Om,(yidx[sel],A[sel]),sign)
    tX=full.reshape([2]*n)
    for h in H: tX=tX.min(axis=n-1-h,keepdims=True)
    tX=tX.reshape(-1)  # now indexed over visible bits in original positions... rebuild by yidx
    tv=np.zeros(1<<m,dtype=np.int64)
    sel=np.ones(1<<n,bool)
    for h in H: sel&=((xs>>h)&1)==0
    tv[yidx[sel]]=np.broadcast_to(full.reshape([2]*n).min(axis=tuple(n-1-h for h in H),keepdims=True),[2]*n).reshape(-1)[sel]
    return vis,Om,tv
def bad_rows(W,cc):
    bad=np.zeros(W.shape[0],bool); where=[None]*W.shape[0]
    for k in range(1,K):
        a0=max(0,-(-(3*k+cc-m)//2))
        for a in (a0,a0+1):
            v=sum(comb(a,i)*2**i*W[:,k-i] for i in range(0,k+1) if a>=i)
            bad|=v<0
    return bad
tot=0;nb=0;ex=[]
seenTX=set()
for Tp in shapes(n):
    for H in itertools.combinations(range(n),r):
        vis,Om,tv=omega(Tp,list(H))
        # map S trees: S on labels 0..m-1 corresponds to visible order
        W=(L-tv[None,:])@Om
        cc=c0-2*r
        b=bad_rows(W,cc)
        nz=(W!=0).any(1)
        tot+=nz.sum(); nb+=(b&nz).sum()
        for si in np.where(b&nz)[0][:2]:
            if len(ex)<8: ex.append((Tp,H,trees[si],list(W[si][:7])))
print("m",m,"r",r,"tested",tot,"viol",nb)
for e in ex: print(e)
