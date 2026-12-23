"""Version (B) of Q for glued pairs: rebuilt gadgets with exact rep weights. Jets at z=1 (float) and full polynomials (exact)."""
import comp; from comp import *
from fractions import Fraction as Fr
def quartB(s):
    """list of (Xsets, Hsets): block weights; a set is (frozenset of slots, complement?)"""
    res={}
    def ls(t): return frozenset([t]) if isinstance(t,int) else ls(t[0])|ls(t[1])
    def reps(t,h=()):
        if isinstance(t,int): return [(t,h)]
        return reps(t[0],h+((ls(t[1]),0),))+reps(t[1],h+((ls(t[0]),0),))
    adj={}; cnt=[100]
    def bld(t):
        if isinstance(t,int): return t
        k=cnt[0]; cnt[0]+=1
        for u in t: c=bld(u); adj.setdefault(k,[]).append(c); adj.setdefault(c,[]).append(k)
        return k
    r=bld(s.S); adj[r].append(None); adj[None]=[r]
    def dist(a):
        d={a:0}; q=[a]
        while q:
            v=q.pop()
            for w in adj[v]:
                if w not in d: d[w]=d[v]+1; q.append(w)
        return d
    D={a:dist(a) for a in list(range(s.m))+[None]}
    def dis(a,b,c,d): return not D[a][b]+D[c][d]<D[a][c]+D[b][d]
    def up(above,inside,h=()):
        # block 'everything above' seen from a vertex whose lower part has slot set `inside`; above = siblings going up
        if not above: return [(None,h)]
        sib=above[0]; U=inside|ls(sib)
        return [(k,h+((U,1),)+x) for k,x in reps(sib)]+up(above[1:],U,h+((ls(sib),0),))
    def rec(t,above):
        if isinstance(t,int): return
        for v,w in ((t[0],t[1]),(t[1],t[0])):
            if not isinstance(v,int):
                for a,ha in reps(v[0]):
                    for b,hb in reps(v[1]):
                        for c,hc in reps(w):
                            for d,hd in up(above,ls(t)):
                                if dis(a,b,c,d):
                                    X=tuple((frozenset([k]),0) if k is not None else (frozenset(range(s.m)),1) for k in (a,b,c,d)); key=(X,ha+hb+hc+hd); res[key]=res.get(key,0)+1
            rec(v,[w]+above)
    rec(s.T,[]); return [(x,h,c) for (x,h),c in res.items()]
def glueB(g,bl):
    a,b,n,_=glue(g,[x[:3]+((),) for x in bl])
    if not hasattr(g,'qb'): g.qb=quartB(g)
    N=[x[2] for x in bl]; own=tuple((tuple((sum(N[i] for i in S),c) for S,c in X),tuple((sum(N[i] for i in S),c) for S,c in H),m) for X,H,m in g.qb)
    return a,b,n,sum((x[3] for x in bl),())+own
# X_d, H_d=X_d/2+Y_d at z=1: value scaled by 2^-d, and logarithmic derivative
def xl(d):
    if d==0: return 0.,0.
    return x1(d),(cc(d)+d-2)/3
def hl(d):
    if d==0: return 1.,0.
    y=0. if d==1 else 2*x1(d-1)/2; yl=1+(xl(d-1)[1] if d>1 else 0); x,l=xl(d); v=x/2+y; return v,(x/2*l+y*yl)/v
def ratiosB(b):
    a,B,n,q=glueB(J,[b,leaf()]); d=B.sum(0); R=-d[1]/2; R1=(-d[2]-4*R)/4; num=3*R1-(n-8)*R; e0=e1=0
    for X,H,m in q:
        v=float(m); l=0
        for s,c in X: p,t=xl(n-s if c else s); v*=p; l+=t
        for s,c in H: p,t=hl(n-s if c else s); v*=p; l+=t
        e0+=v; e1+=v*(3*l-(n-8))
    return (R/e0,num/e1,num/R,n) if e0>0 else None
if __name__=='__main__':
    L=leaf(); c2=glueB(J,[L,L]); c4=glueB(J,[c2,c2]); g3=[g for g in G if g.m==3][0]
    for bl in ([c2,c2,c2],[L,c2,c4]): print('single swap',ratiosB(glueB(g3,bl)))
    for name,s in (('cherries',c2),('leaves',L)):
        for g in G[1:]:
            b=glueB(g,[s]*g.m); best=[]
            for it in range(7): best.append(ratiosB(b)); b=glueB(J,[b,b])
            print(name,g.T,g.S,' '.join('%d:%.3f/%.3f'%(r[3],r[0],r[1]) for r in best[::2]))
