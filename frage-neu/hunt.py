"""Local search for small ratio (K=infinity) over glued expressions."""
from comp import *
import signal
def rnd_tree(ls,rng):
    ls=list(ls)
    while len(ls)>1:
        a=ls.pop(rng.randrange(len(ls))); b=ls.pop(rng.randrange(len(ls))); ls.append((a,b))
    return ls[0]
@functools.lru_cache(None)
def gad(T,S,m): return Gad(T,S,m)
def cat(p):
    t=p[0]
    for x in p[1:]: t=(t,x)
    return t
def rgad(rng,M):
    m=rng.choice(range(3,M+1)); 
    T=cat(range(m)) if rng.random()<.6 else rnd_tree(range(m),rng); r=rng.random(); p=list(range(m)); rng.shuffle(p)
    S=cat(p) if r<.4 else cat(range(m)[::-1]) if r<.6 else rnd_tree(range(m),rng)
    return (T,S,m)
def rexp(rng,d,M):
    if d==0 or rng.random()<.15: return 'L'
    if rng.random()<.35: return ('J',rexp(rng,d-1,M),rexp(rng,d-1,M))
    g=rgad(rng,M); s=rexp(rng,d-1,M); return (g,)+tuple(s if rng.random()<.6 else rexp(rng,d-1,M) for _ in range(g[2]))
@functools.lru_cache(20000)
def ev(e):
    if e=='L': return leaf()
    if e[0]=='J': return glue(J,[ev(e[1]),ev(e[2])])
    return glue(gad(*e[0]),[ev(x) for x in e[1:]])
def size(e): return 1 if e=='L' else sum(size(x) for x in e[1:])
def mut(e,rng,M):
    if e=='L' or rng.random()<.25: return rexp(rng,rng.choice([0,1,1,2]),M)
    e=list(e); r=rng.random()
    if r<.2 and e[0]!='J':
        g=rgad(rng,M)
        while g[2]!=e[0][2]: g=rgad(rng,M)
        e[0]=g
    elif r<.45: 
        i,j=rng.randrange(1,len(e)),rng.randrange(1,len(e)); e[i]=e[j]
    elif r<.55: x=rng.choice(e[1:]); e=[e[0]]+[x]*(len(e)-1)
    else: i=rng.randrange(1,len(e)); e[i]=mut(e[i],rng,M)
    return tuple(e)
def val(e,which):
    if size(e)>NM: return 9,None
    r=ratios(ev(e)); return (r[which],r) if r and r[3]>=9 else (9,None)
if __name__=='__main__':
    seed=int(sys.argv[1]); secs=float(sys.argv[2]); which=int(sys.argv[3]); NM=int(sys.argv[4]); M=int(sys.argv[5]); rng=random.Random(seed); t0=time.time(); best=(9,None,None); nr=max(1,int(secs/20)); cnt=0
    for r in range(nr):
        e=rexp(rng,2,M); v,_=val(e,which); t1=time.time(); t2=t0+secs*(r+1)/nr
        while time.time()<t2:
            f=rexp(rng,2,M) if v>=9 else mut(e,rng,M); w,q=val(f,which); cnt+=1; te=.05*max(0,(t2-time.time())/(t2-t1))**2+1e-5
            if w<9 and (w<v or rng.random()<np.exp((v-w)/te)): v,e=w,f
            if w<best[0]: best=(w,q,f)
    print('seed',seed,'evals',cnt,'min %.4f'%best[0],'(energy, K=inf, M excess, n)',tuple(round(float(x),4) for x in best[1])); print('   ',best[2])
