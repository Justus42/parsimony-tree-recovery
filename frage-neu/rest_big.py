"""Remainder step for very large trees: the same small rebuilt block (T_B,S_B) sits at every one of 2^h places of a balanced tree.
For every end ((i,j),l) of T_B (all copies are equivalent) compute the K=infinity value  (N - 3/4 N'' - 1/4 N''')/N  (values scaled by 2^-n).
If every end is negative, "some end is good" fails for large n.  usage: rest_big.py m seed secs h [any]  (random blocks with m leaves; m<=5: all blocks)"""
import sys,random,time,itertools,numpy as np
from comp import MS,J,glue,rooted,leaf
def msg(t,x,k):
    if isinstance(t,int): return x[t],k
    a,k=msg(t[0],x,k); b,k=msg(t[1],x,k)
    return (0,k+1) if a*b==-1 else (a or b,k)
def block(T,S,lv):
    A=np.zeros((9,3)); B=np.zeros((9,3)); w=.5**len(lv)
    for c in itertools.product((1,-1),repeat=len(lv)):
        x=dict(zip(lv,c)); a,t=msg(T,x,0); b,s=msg(S,x,0); o=MS.index((a,b)); v=w*np.array([1,t,t*(t-1)]); A[o]+=v; B[o]+=(s-t)*v
    return A,B,len(lv),()
def drop(t,X):
    if isinstance(t,int): return None if t in X else t
    a,b=drop(t[0],X),drop(t[1],X); return b if a is None else a if b is None else (a,b)
def lvs(t): return [t] if isinstance(t,int) else lvs(t[0])+lvs(t[1])
ANY=False   # True: l may be any other leaf of the block
def ends(T):
    """(i,j,l) with l nearest leaves next to the cherry inside the block"""
    r=[]
    def rec(t,sib):
        if isinstance(t,int): return
        if isinstance(t[0],int) and isinstance(t[1],int):
            if sib is not None:
                d=lambda u: [(u,0)] if isinstance(u,int) else [(x,k+1) for v in u for x,k in d(v)]
                q=d(sib); m=min(k for _,k in q); 
                r.append((t[0],t[1],[x for x,k in q if k==m] if not ANY else [x for x in lvs(T) if x not in t]))
            return
        rec(t[0],t[1]); rec(t[1],t[0])
    rec(T,None); return r
def N(b):
    a,B,n,q=glue(J,[b,leaf()]); d=B.sum(0); R=-d[1]/2; R1=(-d[2]-4*R)/4; return 3*R1-(n-8)*R
def total(v,ctx):
    for c in ctx: v=glue(J,[v,c])
    return v
def test(T,S,h):
    lv=sorted(lvs(T)); b=block(T,S,lv); ctx=[b]
    for _ in range(h-1): ctx.append(glue(J,[ctx[-1],ctx[-1]]))
    n0=N(total(b,ctx)); out=[]
    for i,j,ls in ends(T):
        L2=[x for x in lv if x not in (i,j)]; n2=N(total(block(drop(T,(i,j)),drop(S,(i,j)),L2),ctx)); best=-9e9
        for l in ls:
            L3=[x for x in L2 if x!=l]
            if not L3: n3=N(total2(ctx))
            else: n3=N(total(block(drop(T,(i,j,l)),drop(S,(i,j,l)),L3),ctx))
            best=max(best,(n0-.75*n2-.25*n3)/n0)
        out.append((best,(i,j)))
    return out
def total2(ctx): # the whole block has gone
    v=ctx[0]
    for c in ctx[1:]: v=glue(J,[v,c])
    return v
if __name__=='__main__':
    ANY=len(sys.argv)>5; m,seed,secs,h=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4]); rng=random.Random(seed); t0=time.time(); worst=(9,); cnt=bad=0; done=True
    def shape(t): return '' if isinstance(t,int) else '('+''.join(sorted((shape(t[0]),shape(t[1]))))+')'
    allT={}; 
    if m<=6:
        al=rooted(range(m)); 
        for t in al: allT.setdefault(shape(t),t)
        pairs=[(T,S) for T in allT.values() for S in al]; rng2=random.Random(0); rng2.shuffle(pairs); pairs=pairs[seed%4::4]
    else:
        def rt(ls):
            if len(ls)==1: return ls[0]
            k=rng.randrange(1,len(ls)); rng.shuffle(ls); return (rt(ls[:k]),rt(ls[k:]))
        pairs=((rt(list(range(m))),rt(list(range(m)))) for _ in iter(int,1))
    if m>6:  # local search over blocks
        def mv(t):
            lv=lvs(t); subs=[]
            def rec(u):
                subs.append(u)
                if not isinstance(u,int): rec(u[0]); rec(u[1])
            rec(t); s=rng.choice(subs[1:]); X=set(lvs(s)); r=drop(t,X); sub=[]
            def rec2(u):
                sub.append(u)
                if not isinstance(u,int): rec2(u[0]); rec2(u[1])
            rec2(r); y=rng.choice(sub)
            f=lambda u: (u,s) if u is y or u==y else u if isinstance(u,int) else (f(u[0]),f(u[1]))
            return f(r)
        def sc(T,S):
            if N(total(block(T,S,list(range(m))),[]))<1e-12: return 9,None
            r=test(T,S,h)
            return (max(r)[0]+.1*sum(min(x[0],.05) for x in r)/len(r),r) if len(r)>=2 else (9,None)   # at least two ends, else trivial
        while time.time()-t0<secs:
            T,S=next(pairs); v,_=sc(T,S); st=0
            while st<60 and time.time()-t0<secs:
                T2,S2=(mv(T),S) if rng.random()<.3 else (T,mv(S)); w,r=sc(T2,S2); cnt+=1
                if w<9 and max(r)[0]<worst[0]: worst=(max(r)[0],T2,S2,r)
                bad+=w<9 and max(r)[0]<-1e-9; st=0 if w<v-1e-12 else st+1
                if w<=v: v,T,S=w,T2,S2
        done=False; pairs=[]
    for T,S in pairs:
        if time.time()-t0>secs: done=False; break
        if N(total(block(T,S,sorted(lvs(T))),[]))<1e-12: continue
        r=test(T,S,h)
        if not r: continue
        cnt+=1; v=max(r)[0]; bad+=v<-1e-9
        if v<worst[0]: worst=(v,T,S,r)
    print('m',m,'h',h,'blocks',cnt,'complete part' if done else 'partial','no good end:',bad,'worst',worst)
