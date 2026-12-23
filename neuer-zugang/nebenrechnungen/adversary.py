# integer adversaries on m blocks: s:{+,-}^m -> N symmetric, submodular, all deletion minors equidistributed. MILP minimising D_k for block sizes d
import os,sys,time,itertools,numpy as np
from math import comb
from scipy.sparse import coo_matrix
from scipy.optimize import milp,LinearConstraint,Bounds
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'))
from certify import lengths,shapes,sizes
def pmul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return r
def XY(d):
    X=[[0],[1],[1]]
    for i in range(3,d+1): X.append([ (X[-1][j] if j<len(X[-1]) else 0)+(2*X[-2][j-1] if 0<j<=len(X[-2]) else 0) for j in range(max(len(X[-1]),len(X[-2])+1))])
    Y=[0]+[2*c for c in X[d-1]] if d>1 else [0]
    return X[d],Y
def build(tree,m,deck=True,mmi=False):
    t=lengths(m,tree);K=m//2;pars=list(itertools.product((0,1,2),repeat=m));id_={p:i for i,p in enumerate(pars)}
    # value of t on partial (2 = deleted): min
    return t,K,pars,id_
def run(tree,m,d,k,deck=True,mmi=True,tl=60,obj='D',hmin=1,verbose=True):
    t,K,pars,id_=build(tree,m);P=len(pars);tv=np.zeros(P,int)
    for p,i in id_.items():
        fr=[q for q in range(m) if p[q]==2];base=sum(1<<q for q in range(m) if p[q]==1)
        tv[i]=min(t[base+sum(1<<q for q,b in zip(fr,bs) if b)] for bs in itertools.product((0,1),repeat=len(fr)))
    idx=lambda i,j:i*K+j-1;R=[];C=[];V=[];lo=[];hi=[];r=0
    def add(ts,l,h):
        nonlocal r
        for i,a in ts: R.append(r);C.append(i);V.append(a)
        lo.append(l);hi.append(h);r+=1
    inf=np.inf;S=lambda i,a:[(idx(i,j),a) for j in range(1,K+1)]
    comp={0:1,1:0,2:2}
    for p,i in id_.items():
        for j in range(1,K): add([(idx(i,j+1),1),(idx(i,j),-1)],-inf,0)
        c=id_[tuple(comp[a] for a in p)]
        if c>i:
            for j in range(1,K+1): add([(idx(i,j),1),(idx(c,j),-1)],0,0)
        if 2 in p:
            for q in range(m):
                if p[q]==2:
                    a=id_[p[:q]+(0,)+p[q+1:]];b=id_[p[:q]+(1,)+p[q+1:]]
                    for j in range(1,K+1):
                        add([(idx(i,j),1),(idx(a,j),-1)],-inf,0);add([(idx(i,j),1),(idx(b,j),-1)],-inf,0);add([(idx(a,j),1),(idx(b,j),1),(idx(i,j),-1)],-inf,1)
                        if j<K: add([(idx(a,j+1),1),(idx(b,j),-1)],-inf,0);add([(idx(b,j+1),1),(idx(a,j),-1)],-inf,0)
        for q in range(m):
            for u in range(q):
                if p[q]==0 and p[u]==0:
                    f=lambda a,b:id_[tuple(a if z==q else b if z==u else p[z] for z in range(m))]
                    add(S(f(0,0),1)+S(f(1,1),1)+S(f(0,1),-1)+S(f(1,0),-1),-inf,0)
    const=[id_[p] for p in pars if len({a for a in p if a<2})<=1]
    # laws
    for A in itertools.product((0,1),repeat=m):
        if not deck and sum(A)>0: continue
        ii=[i for p,i in id_.items() if all((p[q]==2)==bool(A[q]) for q in range(m))]
        for j in range(1,K+1): add([(idx(i,j),1) for i in ii],int((tv[ii]>=j).sum()),int((tv[ii]>=j).sum()))
    if mmi:
        for c in itertools.product(range(4),repeat=m-1):
            c=(0,)+c
            if len(set(c))<4: continue
            f=lambda s:id_[tuple(int(a in s) for a in c)]
            add(sum((S(f({q}),1) for q in range(4)),[])+sum((S(f({0,q}),-1) for q in (1,2,3)),[]),-inf,0)
    # weights
    W=np.zeros(P);H=np.zeros(P);n=sum(d);g=[XY(x) for x in d]
    for p,i in id_.items():
        a=[1]
        for q in range(m): a=pmul(a,g[q][1] if p[q]==2 else g[q][0])
        W[i]=a[k-tv[i]] if 0<=k-tv[i]<len(a) else 0
        full=0
        H[i]=sum(c*(e+tv[i]) for e,c in enumerate(a)) # sum of l_T over class
    scale=max(1,W.max())
    # nontriviality: sum over full assignments t(t-s) >= hmin
    ful=[i for p,i in id_.items() if 2 not in p];add(sum(([(idx(i,j),int(tv[i])) for j in range(1,K+1)] for i in ful),[]),-inf,int((tv[ful]**2).sum())-hmin)
    ub=np.ones(P*K)
    for i in const: ub[i*K:i*K+K]=0
    A=coo_matrix((V,(R,C)),shape=(r,P*K)).tocsr();t0=time.time()
    res=milp(np.repeat(W/scale,K),constraints=LinearConstraint(A,lo,hi),bounds=Bounds(0,ub),integrality=np.ones(P*K),options=dict(time_limit=tl))
    if res.x is None: print(m,d,k,res.message,flush=True);return None
    s=np.round(res.x.reshape(P,K).sum(1)).astype(int);D=int(round(float((W*(s-tv)).sum())))
    if verbose: print(f'm={m} sizes {d} n={n} k={k} deck {deck} mmi {mmi}: min D_k = {D}  bound {(res.mip_dual_bound-(W*tv).sum()/scale)*scale:.2f} {"" if res.status==0 else "time limit"} {time.time()-t0:.0f}s',flush=True)
    return D,s,tv,pars
if __name__=='__main__':
    # usage: adversary.py K SECONDS SIZE1,SIZE2,...   all shapes of the block tree, sizes = leaves per block
    k,tl,d=int(sys.argv[1]),float(sys.argv[2]),tuple(int(a) for a in sys.argv[3].split(','))
    for tr in shapes(len(d)): print(tr);run(tr,len(d),d,k,True,False,tl=tl)
