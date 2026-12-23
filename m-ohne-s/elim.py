"""certificate that removes one cherry of T after the other (contraction and deletion), without tying multipliers"""
# untied elimination scheme; order given as nested tree (rooted at a leaf); arrays of LP variables
import sys,time
import numpy as np, scipy.sparse as sp, highspy
from lp import shapes
from lp2 import tree_len,tlen
class B:
    def __init__(s): s.nv=0;s.lb=[];s.ub=[];s.R=[];s.C=[];s.V=[];s.lo=[];s.up=[];s.nr=0
    def var(s,k,lb=-np.inf,ub=np.inf):
        a=np.arange(s.nv,s.nv+k);s.nv+=k;s.lb.append(np.full(k,float(lb)));s.ub.append(np.full(k,float(ub)));return a
    def con(s,terms,lo,up,k=None):
        """terms: list of (coef,array of var ids or scalar id)"""
        k=k or max(len(a) for _,a in terms if np.ndim(a))
        for co,a in terms:
            a=np.broadcast_to(a,(k,));s.R.append(np.arange(s.nr,s.nr+k));s.C.append(a);s.V.append(np.broadcast_to(np.asarray(co,float),(k,)))
        s.lo.append(np.broadcast_to(np.asarray(lo,float),(k,)));s.up.append(np.broadcast_to(np.asarray(up,float),(k,)));s.nr+=k
    def summ(s,terms,lo,up):
        for co,a in terms:
            s.R.append(np.full(len(a),s.nr));s.C.append(a);s.V.append(np.full(len(a),float(co)))
        s.lo.append(np.array([lo]));s.up.append(np.array([up]));s.nr+=1
def cherry(tr):
    """find a cherry in nested tree of leaf ids (root leaf separate); returns pair or None"""
    if isinstance(tr,int): return None
    a,b=tr
    return cherry(a) or cherry(b) or ((a,b) if isinstance(a,int) and isinstance(b,int) else None)
def remove(tr,l):
    if tr==l: return None
    if isinstance(tr,int): return tr
    a,b=remove(tr[0],l),remove(tr[1],l)
    return b if a is None else a if b is None else (a,b)
BOUND=[]
def fullnode(lp,lv,Phi,caps,lbv,comp):
    l=len(lv);N=1<<l;X=np.arange(N)
    # residual = Phi - div <=0 for x not const
    rows=[(X,Phi,np.ones(N))]
    for k,v in enumerate(lv):
        ys=X[(X>>k)&1==0];th=lp.var(len(ys));nu=lp.var(len(ys),0,0 if v in comp else np.inf);BOUND.append((1.,nu));lp.con([(1,th),(-1,caps[v][ys]),(-1,nu)],-np.inf,0);lp.con([(-1,th),(-1,caps[v][ys]),(-1,nu)],-np.inf,0)
        rows+= [(ys,th,np.ones(len(ys))),(ys|(1<<k),th,-np.ones(len(ys)))]
    for a in range(l):
        for b in range(a+1,l):
            A,B_=1<<a,1<<b;ys=X[(X&(A|B_))==0];la=lp.var(len(ys),0);o=np.ones(len(ys))
            rows+=[(ys|A,la,o),(ys|B_,la,o),(ys,la,-o),(ys|A|B_,la,-o)]
    for r,c,v in rows: lp.R.append(lp.nr+r);lp.C.append(c);lp.V.append(v)
    res=lp.var(N,-np.inf,0);lp.ub[-1]=lp.ub[-1].copy();lp.ub[-1][[0,-1]]=np.inf;lp.lb[-1]=lp.lb[-1].copy()
    lp.R.append(lp.nr+X);lp.C.append(res);lp.V.append(-np.ones(N))
    lp.lo.append(np.zeros(N));lp.up.append(np.zeros(N));lp.nr+=N
    if lbv: BOUND.append((1.,res[1:-1]))
DEPTH=[99,99]
def node(lp,root,tr,lv,Phi,caps,d1=None,lbv=1,comp=frozenset()):
    d1=DEPTH[0] if d1 is None else d1
    if d1==0 and len(lv)>=2: return fullnode(lp,lv,Phi,caps,lbv,comp)
    """lv leaf list (bit position = index); caps[leaf]: array over full x index (same value for x and x^bit), var ids"""
    l=len(lv);X=np.arange(1<<l)
    if isinstance(tr,int):
        # two leaves root,tr
        lp.summ([(1,Phi[[1,2]]),(-1,np.concatenate([caps[v][:] for v in lv])*1)],-np.inf,0) if False else None
        # x=01,10 have value v; edges: every leaf, every y: |diff|=v
        ids=np.concatenate([caps[v][X[(X>>k)&1==0]] for k,v in enumerate(lv)])
        q=lp.var(1,-np.inf,0 if all(v in comp for v in lv) else np.inf);lp.summ([(1,Phi[[1,2]]),(-1,ids),(-1,q)],0,0)
        if not lbv:
            qp=lp.var(1,0);lp.con([(1,q),(-1,qp)],-np.inf,0);BOUND.append((1.,qp))
        if lbv: BOUND.append((1.,q))
        return
    i,j=cherry(tr);pi,pj=lv.index(i),lv.index(j)
    I,J=1<<pi,1<<pj;ys=X[(X&(I|J))==0]
    n=len(ys)
    ci,cj=caps[i],caps[j]
    Gp,Gm,Fp,Fm=ys|I|J,ys,ys|I,ys|J     # Fp: i=1,j=0
    r1=lp.var(n,0);r2=lp.var(n,0);la=lp.var(n,0)
    th=[lp.var(n) for _ in range(4)]
    # edges: G+ -(i)- Fm ; G+ -(j)- Fp ; G- -(j)- Fm ; G- -(i)- Fp ; path r1: G+ Fm G- ; r2: G+ Fp G-
    for h,cp,r,v in((th[0],ci[Gp],r1,i),(th[1],cj[Gp],r2,j),(th[2],cj[Gm],r1,j),(th[3],ci[Gm],r2,i)):
        nu=lp.var(n,0,0 if v in comp else np.inf);BOUND.append((1.,nu))
        lp.con([(1,h),(1,r),(-1,cp),(-1,nu)],-np.inf,0);lp.con([(-1,h),(1,r),(-1,cp),(-1,nu)],-np.inf,0)
    lp.con([(1,Phi[Fm]),(1,th[0]),(1,th[2]),(-1,Phi[Fp]),(-1,th[1]),(-1,th[3])],0,0)
    P2=lp.var(n);lp.con([(1,P2),(-2,Phi[Fm]),(-2,th[0]),(-2,th[2]),(-2,la)],0,0)
    Gpv=lp.var(n);Gmv=lp.var(n)
    lp.con([(1,Gpv),(-1,Phi[Gp]),(1,th[0]),(1,th[1]),(1,la)],0,0)
    lp.con([(1,Gmv),(-1,Phi[Gm]),(1,th[2]),(1,th[3]),(1,la)],0,0)
    capz=lp.var(n);lp.con([(1,capz),(-1,r1),(-1,r2)],0,0)
    # T': drop j, i carries both
    lv1=[v for v in lv if v!=j];pos=[lv.index(v) for v in lv1]
    def embed(l1,pos,extra):
        Z=np.arange(1<<l1);o=np.zeros(1<<l1,int)
        for k,p in enumerate(pos): o|=((Z>>k)&1)<<p
        return o
    Z=embed(l-1,pos,None);hi=(Z&I)!=0;inv=-np.ones(1<<l,int);inv[ys]=np.arange(n)
    yi=inv[Z&~I]
    P1=np.where(hi,Gpv[yi],Gmv[yi]);c1={}
    full=np.where(hi,Z|J,Z)
    for v in lv1: c1[v]=capz[yi] if v==i else caps[v][full]
    node(lp,root,remove(tr,j),lv1,P1,c1,d1-1,lbv,comp|{i})
    q=lp.var(1,-np.inf,0);lp.summ([(1,P2),(-1,q)],0,0)
    if lbv: BOUND.append((1.,q))
    if l-2>=2:
        lv2=[v for v in lv1 if v!=i];Z=embed(l-2,[lv.index(v) for v in lv2],None);yi=inv[Z];c2={}
        for k,v in enumerate(lv2):
            a=caps[v][Z|I];b=caps[v][Z|J]
            if (a==b).all(): 
                # cap''=2*cap : new var tied for both x of an edge
                pass
            q=lp.var(1<<(l-2));e=1<<k;q=q[np.arange(1<<(l-2))&~e]
            lp.con([(1,q),(-2,a)],-np.inf,0);lp.con([(1,q),(-2,b)],-np.inf,0);c2[v]=q
        t2=remove(remove(tr,j),i)
        if t2 is None: return
        node(lp,root,t2,lv2,P2[yi],c2,d1-1,0,comp-{i,j})
def solve(tr,n,e=None,obj='maxe',order=None):
    lp=B();c=lp.var(1,0)[0];C=lp.var(1)[0];E=lp.var(1)[0];one=lp.var(1,1,1)[0]
    t=tlen(tr,(1<<n)-1,n).astype(float);N=1<<n;X=np.arange(N)
    Phi=lp.var(N);lp.con([(1,Phi),(-1,C),(-(3*t*t-(2*n-7)*t),one),(t,E)],0,0,N)
    cs=lp.var(n,0)
    caps={v:np.full(N,cs[v]) for v in range(n)}
    tv=np.array([np.abs(t[X^(1<<i)]-t).sum()/2 for i in range(n)])
    # sum Phi*t = c/2*tv
    k=np.arange(N);lp.R.append(np.full(N,lp.nr));lp.C.append(Phi);lp.V.append(t);lp.R.append(np.full(n,lp.nr));lp.C.append(cs);lp.V.append(-tv);kap=lp.var(1);lp.R.append(np.array([lp.nr]));lp.C.append(kap);lp.V.append(np.array([-1.]));lp.lo.append(np.zeros(1));lp.up.append(np.zeros(1));lp.nr+=1;BOUND.clear()
    if e is not None: lp.con([(1,np.array([E]))],e,e)
    node(lp,0,order if order is not None else tr,list(range(n)),Phi,caps)
    lp.summ(BOUND+[(-1,kap)],-np.inf,0)
    M=sp.csr_matrix((np.concatenate(lp.V),(np.concatenate(lp.R),np.concatenate(lp.C))),shape=(lp.nr,lp.nv));h=highspy.Highs();h.setOptionValue('output_flag',False)
    q=highspy.HighsLp();q.num_col_=lp.nv;q.num_row_=lp.nr;cost=np.zeros(lp.nv)
    if obj=='maxe':cost[E]=-1
    q.col_cost_=cost;q.col_lower_=np.concatenate(lp.lb);q.col_upper_=np.concatenate(lp.ub);q.row_lower_=np.concatenate(lp.lo);q.row_upper_=np.concatenate(lp.up)
    q.a_matrix_.format_=highspy.MatrixFormat.kRowwise;q.a_matrix_.start_=M.indptr;q.a_matrix_.index_=M.indices;q.a_matrix_.value_=M.data
    h.passModel(q);h.setOptionValue('threads',1);h.setOptionValue('solver','ipm');h.setOptionValue('run_crossover','off');h.run()
    st=h.modelStatusToString(h.getModelStatus());x=np.array(h.getSolution().col_value)
    return st,(round(x[E],4),[round(float(2*q),3) for q in x[cs]],round(x[C],4)) if st=='Optimal' else None,lp.nv,lp.nr
if __name__=='__main__':
    for n in range(4,int(sys.argv[1])+1):
        for k,r in shapes(n).items(): print(n,k,solve(tree_len(r,n),n),flush=True)
