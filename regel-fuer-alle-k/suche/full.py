"""full LP: smallest E/c over all pseudo solutions of shape T against shape S; statistics (t(x),s(y),w(x),w(y),dist) for dist in a list"""
import sys, itertools, time, numpy as np, scipy.sparse as sp
import os
HERE=os.path.dirname(os.path.abspath(__file__));KK=os.path.join(HERE,'../../kleine-k');sys.path.insert(0,os.path.join(KK,'suche'))
def shapes(n):
    """all shapes with n leaves, one nested pair per line"""
    return [eval(l) for l in open(os.path.join(KK,'formen/shapes_15.txt') if n==15 else os.path.join(HERE,'../formen/shapes_%d.txt'%n))]
from scipy.optimize import linprog
from search_cert import symmetries
P12=np.array([bin(v).count('1') for v in range(1<<13)],dtype=np.int8)
def score(tree,n):
    x=np.arange(1<<(n-1),dtype=np.int32)
    def rec(u):
        if isinstance(u,int): return ((x>>u&1)+1).astype(np.int8),0
        (a,c),(b,d)=rec(u[0]),rec(u[1]);m=a&b;z=(m==0)
        m[z]=3;return m,c+d+z.astype(np.int8)
    return rec(tree)[1]
import os
SOLVER=os.environ.get('LPS','ipm');BAND=int(os.environ.get('BAND','0'))
class Z: pass
def hsolve(c,Aub,Aeq,beq,tl=600,cross='off'):
    import highspy
    M=sp.vstack([Aub,Aeq]).tocsc();h=highspy.Highs();h.setOptionValue('output_flag',False);h.setOptionValue('solver',SOLVER);h.setOptionValue('run_crossover',cross);h.setOptionValue('threads',1);h.setOptionValue('time_limit',float(tl))
    lp=highspy.HighsLp();lp.num_col_=M.shape[1];lp.num_row_=M.shape[0];lp.col_cost_=c;lp.col_lower_=np.zeros(M.shape[1]);lp.col_upper_=np.full(M.shape[1],highspy.kHighsInf)
    lp.row_lower_=np.concatenate([np.full(Aub.shape[0],-highspy.kHighsInf),beq]);lp.row_upper_=np.concatenate([np.zeros(Aub.shape[0]),beq])
    lp.a_matrix_.format_=highspy.MatrixFormat.kColwise;lp.a_matrix_.start_=M.indptr;lp.a_matrix_.index_=M.indices;lp.a_matrix_.value_=M.data
    h.passModel(lp);h.run();z=Z();st=h.getModelStatus();z.message=h.modelStatusToString(st);z.status=0 if st==highspy.HighsModelStatus.kOptimal else 2 if st==highspy.HighsModelStatus.kInfeasible else 9
    q=h.getSolution();z.x=np.array(q.col_value);z.dual=np.array(q.row_dual);z.fun=h.getInfo().objective_function_value;return z
class Shape:
    def __init__(s,tree,n):
        s.tree=tree;s.n=n;s.H=H=1<<(n-1);s.all=al=2*H-1;s.t=score(tree,n)
        x=np.arange(H,dtype=np.int32);p=P12[x&8191]+P12[x>>13];s.w=np.minimum(p,n-p).astype(np.int8)
        rep=x.copy();gens=symmetries(tree)
        def ap(g,x):
            y=x.copy()
            for a,b in g: d=(x>>a^x>>b)&1;y^=d<<a|d<<b
            return np.where(y&H,al^y,y)
        s.ap=ap;s.gens=gens
        while True:
            old=rep
            for g in gens: rep=np.minimum(rep,rep[ap(g,x)])
            rep=rep[rep]
            if (rep==old).all(): break
        s.rep=rep;u,cnt=np.unique(rep,return_counts=True);s.u=u[1:].astype(np.int64);s.size=cnt[1:];s.N=len(s.u)
        s.T=s.t[s.u].astype(int);s.W=s.w[s.u].astype(int);s.ix=np.zeros(H,np.int32)-1;s.ix[s.u]=np.arange(s.N)
        E=[]
        for i in range(n):
            y=s.half(s.u^(1<<i));ok=y>0;b=s.ix[rep[y[ok]]];a=np.nonzero(ok)[0];E.append(np.column_stack([a,b]))
        E=np.vstack(E);E=E[E[:,0]!=E[:,1]];s.E=np.unique(E,axis=0)
    def half(s,y): return np.where(y&s.H,s.all^y,y)
    def hist(s,D):
        """sparse rows (orbit, key a*100+w(x)) -> count of x at quotient distance D (0,1,2,... or 'all')"""
        n=s.n;out=np.zeros((s.N,(n//2+1)**2),np.int64);L=n//2+1
        if D==0: out[np.arange(s.N),s.T*L+s.W]=1;return out
        for c in itertools.combinations(range(n),D):
            y=s.half(s.u^sum(1<<i for i in c));ok=np.nonzero(y>0)[0];np.add.at(out,(ok,s.t[y[ok]].astype(int)*L+s.w[y[ok]]),1)
            if 2*D==n: pass
        return out
def solve(A,B,k,R,wstat=True,ret=False,cw=None,verbose=False,agg=None):
    """R: list of distances.  returns min E/c"""
    n=A.n;L=n//2+1;rows={};rr=[];cc=[];vv=[];off=[];col=1      # col 0: mass M
    for s in (A,B):
        o=col+np.concatenate([[0],np.cumsum(np.maximum(s.W-1,0))]);off.append(o);col=o[-1]
    nv=col
    hs=[[s.hist(D) for D in R] for s in (A,B)]
    I=[];J=[];V=[];nk=0;eqkeys={}
    for wi,(s,o,H) in enumerate(((A,off[0],hs[0]),(B,off[1],hs[1]))):
        sg=1 if wi==0 else -1
        for D,h in zip(R,H):
            ri,ci=np.nonzero(h);cnt=h[ri,ci]*s.size[ri]
            a,wx=ci//L,ci%L;wy=s.W[ri]
            # value distribution at orbit ri: P(b)=q(b)-q(b+1)
            for b in range(1,L):
                m=wy>=b;r=ri[m];v=cnt[m]*sg
                key=(D*L**4+(a[m]*L**3+b*L**2+(wx[m]*L+wy[m] if wstat else 0))) if wi==0 else (D*L**4+(b*L**3+a[m]*L**2+(wy[m]*L+wx[m] if wstat else 0)))
                if agg is not None:
                    key=agg(D,a[m],np.full(len(r),b),wx[m],wy[m],k,L) if wi==0 else agg(D,np.full(len(r),b),a[m],wy[m],wx[m],k,L)
                c1=np.zeros(len(r),int) if b==1 else o[r]+b-2
                I.append(key);J.append(c1);V.append(v)
                m2=wy[m]>=b+1
                I.append(key[m2]);J.append(o[r[m2]]+b-1);V.append(-v[m2])
    I=np.concatenate(I);J=np.concatenate(J);V=np.concatenate(V);u,I=np.unique(I,return_inverse=True)
    Aeq=sp.coo_matrix((V.astype(float),(I,J)),shape=(len(u),nv)).tocsr();Aeq.eliminate_zeros()
    # scale rows
    mx=np.maximum(abs(Aeq).max(axis=1).toarray().ravel(),1);Aeq=sp.diags(1/mx)@Aeq
    # inequalities
    ii=[];jj=[];vv=[];q=0
    def le(a,b):
        nonlocal q
        a=np.asarray(a);m=len(a);ii.extend([np.arange(q,q+m)]*2);jj.extend([a,np.broadcast_to(b,(m,))]);vv.extend([np.ones(m),-np.ones(m)]);q+=m
    for s,o in ((A,off[0]),(B,off[1])):
        for l in range(2,L):
            r=np.nonzero(s.W>=l)[0]
            le(o[r]+l-2,np.zeros(len(r),int) if l==2 else o[r]+l-3)
            if l>=3:
                e=s.E[(s.W[s.E[:,0]]>=l)];e=e[s.W[e[:,1]]>=l-1];le(o[e[:,0]]+l-2,o[e[:,1]]+l-3)
    if BAND:
        for s,o in ((A,off[0]),(B,off[1])):
            for l in range(2,L):
                r=np.nonzero((s.W>=l)&(l<=s.T-BAND))[0]
                if len(r): ii.extend([np.arange(q,q+len(r))]*2);jj.extend([np.zeros(len(r),int),o[r]+l-2]);vv.extend([np.ones(len(r)),-np.ones(len(r))]);q+=len(r)
                r=np.nonzero((s.W>=l)&(l>s.T+BAND))[0]
                if len(r): ii.append(np.arange(q,q+len(r)));jj.append(o[r]+l-2);vv.append(np.ones(len(r)));q+=len(r)
    Aub=sp.coo_matrix((np.concatenate(vv),(np.concatenate(ii),np.concatenate(jj))),shape=(q,nv)).tocsr()
    obj=np.zeros(nv);r=np.nonzero(A.T==k)[0]
    for x in r:                                   # E = sum (s-k) = sum_l q(l) - (k-1)... with q(1)=M
        obj[0]+=(1-k)*A.size[x]
        for l in range(2,A.W[x]+1): obj[off[0][x]+l-2]+=A.size[x]
    c=np.zeros(nv);r=np.nonzero((A.T<k)&(A.W>=k))[0];c[off[0][r]+k-2]+=A.size[r]
    Aeq=sp.vstack([Aeq,sp.csr_matrix(c[None,:]/A.size.max())]).tocsr();beq=np.zeros(Aeq.shape[0]);beq[-1]=1
    if verbose: print('vars',nv,'eq',Aeq.shape[0],'ub',q,flush=True)
    t=time.time();z=hsolve(obj/A.size.max(),Aub,Aeq,beq)
    if verbose: print('status',z.status,z.message[:60],'%.1fs'%(time.time()-t))
    if ret: return z,off,Aeq,u
    return z.fun if z.status==0 else ('infeasible' if z.status==2 else 'status%d'%z.status)
if __name__=='__main__':
    n,k,f=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3];S=[eval(l) for l in open(f)];ids=eval(sys.argv[4]);Rs=eval(sys.argv[5])
    for i in ids:
        s=Shape(S[i],n)
        for R in Rs:
            t=time.time();print(n,k,'shape',i,'orbits',s.N,'R',R,'min E/c =',solve(s,s,k,R),'%.0fs'%(time.time()-t),flush=True)
