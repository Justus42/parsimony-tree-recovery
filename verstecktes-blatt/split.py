# M* gain G = W1 + P,  W1 = sum_y z^t0 (z + (1-z)[sig=*]) d(y),  P = sum_y z^t0 pi(sig_e, rho_f)
# pi(*,*)=0, pi(*,r)=1, pi(r,*)=-z, pi(r,r)=0, pi(r,-r)=1-z
import sys
from base import *
m=int(sys.argv[1])          # leaves of T0,S0 ; M* lives on n=m+1 leaves, range n+2a>=3k+2
n=m+1; N=1<<m
trees=all_trees(m)
def insert_all(T,lab):
    out=[]
    def coll(v,path,acc):
        acc.append(path)
        if not isinstance(v,int): coll(v[0],path+(0,),acc); coll(v[1],path+(1,),acc)
    acc=[]; coll(T,(),acc)
    for p in acc:
        if p==(): continue
        def rep(v,path):
            if not path: return (v,lab)
            return (rep(v[0],path[1:]),v[1]) if path[0]==0 else (v[0],rep(v[1],path[1:]))
        out.append(rep(T,p))
    return out
def sig(T,t0):
    res=[]
    for T1 in insert_all(T,m):
        l=fitch_all(T1,m+1); a=l[:N]-t0; b=l[N:]-t0
        s=np.where((a==0)&(b==0),2,np.where(a==0,0,1))   # 2 = *, 0 = colour0 cheap, 1 = colour1 cheap
        res.append(s.astype(np.int8))
    return res
L=[fitch_all(S,m) for S in trees]
SIG=[sig(S,L[i]) for i,S in enumerate(trees)]
def poly_add(acc,t,coef):  # coef: list of (power offset, value arrays)
    pass
cnt=dict(G=0,W1=0,P=0,tot=0); ex={}
for T in shapes(m):
    t0=fitch_all(T,m)
    sT=sig(T,t0)
    for e,se in enumerate(sT):
        for si,S in enumerate(trees):
            d=L[si]-t0
            star=(se==2)
            # W1 coefficients: z^t0 * d  for star ; z^{t0+1} d for not star... (z + (1-z)[*]) = 1 if star else z
            W1=np.zeros(m+3,dtype=np.int64)
            np.add.at(W1,t0[star],d[star]); np.add.at(W1,t0[~star]+1,d[~star])
            for f,rf in enumerate(SIG[si]):
                P=np.zeros(m+3,dtype=np.int64)
                ms=star&(rf!=2); np.add.at(P,t0[ms],1)
                mr=(~star)&(rf==2); np.add.at(P,t0[mr]+1,-1)
                mo=(~star)&(rf!=2)&(rf!=se); np.add.at(P,t0[mo],1); np.add.at(P,t0[mo]+1,-1)
                G=W1+P
                if not G.any(): continue
                cnt['tot']+=1
                for name,X in (('G',G),('W1',W1),('P',P)):
                    b=range_ok([int(v) for v in X],n,kmax=n,c=2)
                    if b:
                        cnt[name]+=1
                        if name not in ex: ex[name]=(b[:2],T,e,S,f)
print(m,cnt); 
for k,v in ex.items(): print(k,v)
