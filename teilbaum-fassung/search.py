from lib import *
import sys,time
from math import comb
n=int(sys.argv[1]); seed=int(sys.argv[2]); T0=time.time(); lim=float(sys.argv[3])
rng=random.Random(seed); X=cols(n); half=2**(n-1); Xh=[c[:half] for c in X]
sub_all=None
def nodes(t,path=()):
    yield path
    if not isinstance(t,int):
        yield from nodes(t[0],path+(0,)); yield from nodes(t[1],path+(1,))
def get(t,p):
    for i in p: t=t[i]
    return t
def rep(t,p,s):
    if not p: return s
    return (rep(t[0],p[1:],s),t[1]) if p[0]==0 else (t[0],rep(t[1],p[1:],s))
def spr(S):
    "random prune/regraft on S=(0,sub)"
    t=S[1]
    ps=[p for p in nodes(t) if p]
    p=rng.choice(ps); a=get(t,p); sib=get(t,p[:-1]+(1-p[-1],)); t2=rep(t,p[:-1],sib)
    q=rng.choice(list(nodes(t2))); 
    return (0,rep(t2,q,(get(t2,q),a)))
def swap(S):
    i,j=rng.sample(range(1,n),2)
    def m(t): return ({i:j,j:i}.get(t,t)) if isinstance(t,int) else (m(t[0]),m(t[1]))
    return (0,m(S[1]))
worst={}
cnt=0
while time.time()-T0<lim:
    # random T: mix of random, balanced-ish
    T=rnd_tree(n,rng)
    t=fitch(T,X)[1].astype(float)
    fs={'E':-t,'M':-3*t*t+(2*n-7)*t}
    for k in range(1,min(n//2,(n-3)//3+3)+1):
        a=max(0,-(-(3*k+3-n)//2)); fs['k%da%d'%(k,a)]=sum(comb(a,j)*2**j*(t==k-j) for j in range(a+1)).astype(float)
    cl=[C for C in clusters(T) if len(C)>=3]
    P=[];names=[]
    for nm,w in fs.items():
        for C in cl:
            p=project(w,C,n)[:half]; p=p-p.mean(); P.append(p/ p.std()); names.append((nm,C))
    P=np.array(P,np.float32); base=P@t[:half].astype(np.float32)
    def ev(S):
        return (P@fitch(S,Xh)[1].astype(np.float32)-base)/half
    for rep_ in range(3):
        # choose target functional
        tgt=rng.choice(sorted(fs))
        idx=np.array([i for i,(nm,C) in enumerate(names) if nm==tgt])
        S=T
        for _ in range(rng.randint(1,n)): S=rng.choice([spr,swap])(S)
        v=ev(S); cnt+=1
        cur=v[idx]; 
        stall=0
        val=lambda v: min(x for x in v[idx] if True) 
        c=val(v); 
        while stall<60 and time.time()-T0<lim:
            S2=rng.choice([spr,spr,swap])(S); v2=ev(S2); cnt+=1
            # ignore clusters with exactly zero; if all zero (S=T) skip
            if np.abs(v2[idx]).max()<1e-5: stall+=1; continue
            c2=val(v2)
            for i,(nm,C) in enumerate(names):
                if v2[i]<worst.get(nm,(1e-5,))[0]: worst[nm]=(float(v2[i]),len(C),T,S2,sorted(C))
            if c2<c or (c2==c and rng.random()<.5): S,c=S2,c2; stall=0
            else: stall+=1
print(n,seed,'evals',cnt); 
for nm in sorted(worst): print('  ',nm,worst[nm])
if not worst: print('   no negative cluster value')
