# A_Z(T,S') = sum_x z^{t(x)} ( l(x|X-Z, S') - l(x|X-Z, T-Z) ),  S' any tree on X-Z.  Check sign in range n+2a>=3k+c, n=|X|.
import sys, itertools
from base import *
n=int(sys.argv[1]); c=int(sys.argv[2]); zmax=int(sys.argv[3])
N=1<<n
cache={}
def trees_on(m):
    if m not in cache:
        tr=all_trees(m); cache[m]=(tr,np.array([fitch_all(t,m) for t in tr],dtype=np.int64))
    return cache[m]
stats={}
for T in shapes(n):
    t=fitch_all(T,n)
    for zs in range(1,zmax+1):
        for Z in itertools.combinations(range(n),zs):
            keep=[i for i in range(n) if i not in Z]; m=len(keep)
            if m<4: continue
            TZ,mp=compact(remove(T,set(Z)))
            # index of y on X-Z for each x
            idx=np.zeros(N,dtype=np.int64)
            xs=np.arange(N)
            for newi,old in enumerate(keep): idx|=((xs>>old)&1)<<newi
            # weights: M[y,k] = sum_{x: y(x)=y, t(x)=k} 1
            M=np.zeros((1<<m,n+1),dtype=np.int64); np.add.at(M,(idx,t),1)
            tr,L=trees_on(m)
            tz=fitch_all(TZ,m)
            ref=(tz[:,None]*M).sum(0)
            D=L@M-ref[None,:]
            key=(zs,)
            st=stats.setdefault(key,[0,0,None])
            for si in range(len(tr)):
                G=[int(v) for v in D[si]]
                if not any(G): continue
                st[0]+=1
                b=range_ok(G,n,kmax=n,c=c)
                if b:
                    st[1]+=1
                    if st[2] is None: st[2]=(b[:2],T,Z,tr[si])
for k,v in sorted(stats.items()): print("n",n,"c",c,"|Z|",k,"tested",v[0],"viol",v[1],v[2])
