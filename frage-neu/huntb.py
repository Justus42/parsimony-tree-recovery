"""Large glued pairs, version (B) (values are scaled by 2^-n, so u^2=3 becomes 3/4 for two leaves less): search for small F/Q (which 0 = energy at z=1, 1 = K=infinity) and small gain/dQ of the
strengthened cherry step (which 2 = energy, 3 = j=infinity).  usage: huntb.py seed secs which nmax maxslots"""
import hunt; from hunt import *; from compb import glueB,xl,hl
from functools import lru_cache
def red(t,sub):
    if isinstance(t,int): return sub.get(t)
    a,b=red(t[0],sub),red(t[1],sub); return b if a is None else a if b is None else (a,b)
@lru_cache(20000)
def ev(e):
    if e=='L': return leaf()
    if e[0]=='J': return glueB(J,[ev(e[1]),ev(e[2])])
    return glueB(gad(*e[0]),[ev(x) for x in e[1:]])
@lru_cache(20000)
def evp(e):
    """e=('C',(T,S,m),blocks for slots 2..) core;  ('J',core,x) or (g,core,x..) contexts with the core in slot 0"""
    if e[0]=='C':
        T,S,m=e[1]; bl=[ev(x) for x in e[2:]]; a=glueB(gad(T,S,m),[leaf(),leaf()]+bl); s={i:i-2 for i in range(2,m)}
        return a, bl[0] if m==3 else glueB(gad(red(T,s),red(S,s),m-2),bl)
    a,b=evp(e[1]); o=[ev(x) for x in e[2:]]; g=J if e[0]=='J' else gad(*e[0]); return glueB(g,[a]+o),glueB(g,[b]+o)
@lru_cache(None)
def XL(d): return xl(d)
@lru_cache(None)
def HL(d): return hl(d)
def raw(b):
    a,B,n,q=glueB(J,[b,leaf()]); d=B.sum(0); R=-d[1]/2; R1=(-d[2]-4*R)/4; e0=e1=0
    for X,H,m in q:
        v=float(m); l=0
        for s,c in X: p,t=XL(n-s if c else s); v*=p; l+=t
        for s,c in H: p,t=HL(n-s if c else s); v*=p; l+=t
        e0+=v; e1+=v*(3*l-(n-8))
    return R,3*R1-(n-8)*R,e0,e1,n
def sz(e): return 1 if e=='L' else 2+sum(size(x) for x in e[2:]) if e[0]=='C' else sz(e[1])+sum(size(x) for x in e[2:])
def rcore(rng,M):
    m=rng.choice(range(3,M+1)); p=list(range(2,m)); rng.shuffle(p); T=(0,1)
    if rng.random()<.6: T=cat([T]+p)
    else: T=rnd_tree([T]+p,rng)
    q=list(range(m)); rng.shuffle(q); S=cat(q) if rng.random()<.6 else rnd_tree(q,rng); return (T,S,m)
def rp(rng,d,M):
    if d==0: 
        g=rcore(rng,M); return ('C',g)+tuple(rexp(rng,rng.choice([0,0,1]),M) for _ in range(g[2]-2))
    c=rp(rng,d-1,M)
    if rng.random()<.5: return ('J',c,rexp(rng,rng.choice([0,0,1]),M))
    g=rgad(rng,M); return (g,c)+tuple(rexp(rng,rng.choice([0,0,1]),M) for _ in range(g[2]-1))
def mutp(e,rng,M):
    if rng.random()<.1: return rp(rng,rng.choice([0,1,2]),M)
    e=list(e); r=rng.random()
    if e[0]=='C':
        if r<.3:
            g=rcore(rng,M); e=['C',g]+(e[2:]+['L']*9)[:g[2]-2]
        elif r<.5: return ('J',tuple(e),rexp(rng,0,M))
        else: i=rng.randrange(2,len(e)); e[i]=mut(e[i],rng,M)
        return tuple(e)
    if r<.15: return e[1]
    if r<.3: return ('J',tuple(e),rexp(rng,rng.choice([0,1]),M))
    if r<.6: e[1]=mutp(e[1],rng,M); return tuple(e)
    if r<.7 and e[0]!='J': 
        g=rgad(rng,M)
        while g[2]!=e[0][2]: g=rgad(rng,M)
        e[0]=g; return tuple(e)
    i=rng.randrange(2,len(e)); e[i]=mut(e[i],rng,M); return tuple(e)
def val(e,w):
    if w<2:
        if size(e)>NM: return 9,None
        R,N,e0,e1,n=raw(ev(e)); return ((R/e0,N/e1)[w],n) if n>=9 and e0>1e-12 else (9,None)
    if sz(e)>NM: return 9,None
    a,b=evp(e); A=raw(a)
    if A[4]<8: return 9,None
    B=raw(b) if b[2]>=3 else (0,0,0,0,0); g=A[w-2]-.75*B[w-2]; q=A[w]-.75*B[w]; m=1e-9*abs(A[w])
    if q>m: return g/q,A[4]
    if q<-m and g<q/4-m: return -5+0*g,A[4]     # violation of gamma=1/4 with dQ<0
    return 9,None
if __name__=='__main__':
    seed=int(sys.argv[1]); secs=float(sys.argv[2]); w=int(sys.argv[3]); NM=int(sys.argv[4]); M=int(sys.argv[5]); rng=random.Random(seed); t0=time.time(); best=(9,None,None); nr=max(1,int(secs/15)); cnt=0
    new=(lambda: rexp(rng,2,M)) if w<2 else (lambda: rp(rng,rng.choice([0,1,2]),M)); mu=mut if w<2 else mutp
    for r in range(nr):
        e=new(); v,_=val(e,w); t1=time.time(); t2=t0+secs*(r+1)/nr
        while time.time()<t2:
            f=new() if v>=9 else mu(e,rng,M); x,q=val(f,w); cnt+=1; te=.03*max(0,(t2-time.time())/(t2-t1))**2+1e-5
            if x<9 and (x<v or rng.random()<np.exp((v-x)/te)): v,e=x,f
            if x<best[0]: best=(x,q,f)
    print('seed',seed,'which',w,'nmax',NM,'evals',cnt,'min %.4f'%best[0],'n',best[1]); print('   ',best[2])
