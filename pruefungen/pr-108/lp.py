"""Find weights (floating point, NOT trusted) for one shape; check.cpp verifies them exactly on all 2^n characters.
usage: lp.py n k index|all[:part:of] outdir [mean|levels|auto]"""
import sys,time,subprocess,os
import numpy as np, highspy
from scipy.sparse import coo_matrix
from shapes import parse,shapes,postfix
def orbits(s,n):
    """exact orbit labels of colourings under tree automorphisms and colour swap (nested multisets, no hashing)"""
    adj=parse(s);lv={}
    def order(v,p):
        if len(adj[v])==1 and v!=0: lv[v]=len(lv)
        for u in adj[v]:
            if u!=p: order(u,v)
    lv[0]=0;order(adj[0][0],0)
    deg={v:len(adj[v]) for v in range(len(adj))};left=set(deg)
    while len(left)>2:
        rim=[v for v in left if deg[v]<=1]
        for v in rim:
            left.discard(v)
            for u in adj[v]: deg[u]-=1
    c=sorted(left);D={(0,):0,(1,):1};X=np.arange(1<<n)
    def join(parts):
        M=np.sort(np.stack(parts,1),1);u,inv=np.unique(M,axis=0,return_inverse=True)
        ids=np.array([D.setdefault(tuple(r),len(D)) for r in u.tolist()]);return ids[inv.ravel()]
    def rec(v,p):
        if len(adj[v])==1: return (X>>lv[v])&1
        return join([rec(u,v) for u in adj[v] if u!=p])
    if len(c)==1: I=join([rec(u,c[0]) for u in adj[c[0]]])
    else: I=join([rec(c[0],c[1]),rec(c[1],c[0])])
    return np.unique(np.minimum(I,I[::-1]),return_inverse=True)[1].ravel()
def tlen(p,n):
    X=np.arange(1<<n);st=[];lf=0
    for ch in p:
        if ch=='l': b=(X>>lf)&1;lf+=1;st.append((b*99,(1-b)*99))
        else:
            q=st.pop();r=st.pop();f=lambda a:(np.minimum(a[0],a[1]+1),np.minimum(a[1],a[0]+1));q,r=f(q),f(r);st.append((q[0]+r[0],q[1]+r[1]))
    return np.minimum(*st[0])
class Prob:
    def __init__(s,shape,n):
        s.n=n;s.p=postfix(shape);X=np.arange(1<<n);s.o=o=orbits(shape,n);s.t=tlen(s.p,n);s.m=m=o.max()+1
        s.w=np.bincount(o);rep=np.zeros(m,int);rep[o]=X;s.rep=rep;s.to=s.t[rep];assert (s.to[o]==s.t).all()
        pc=np.array([bin(x).count('1') for x in rep]);s.cap=np.minimum(pc,n-pc);s.zero=o[0]
        Q=[]
        for i in range(n):
            for l in range(i):
                x=X[((X>>i)&1==0)&((X>>l)&1==0)];I=1<<i;L=1<<l
                a,b=np.sort(np.stack([o[x],o[x|I|L]]),0);c,d=np.sort(np.stack([o[x|I],o[x|L]]),0);Q.append(((a*m+b)*m+c)*m+d)
        q,s.qc=np.unique(np.concatenate(Q),return_counts=True);r=np.stack([q//m**3,q//m**2%m,q//m%m,q%m],1);ok=~((r[:,0]==r[:,2])&(r[:,1]==r[:,3]));s.q=r[ok];s.qc=s.qc[ok]
        e,s.ec=np.unique(np.concatenate([o*m+o[X^(1<<i)] for i in range(n)]),return_counts=True);r=np.stack([e//m,e%m],1);ok=r[:,0]!=r[:,1];s.e=r[ok];s.ec=s.ec[ok]
    def solve(s,k,mode,out,strict=1,limit=1500):
        m,n,K=s.m,s.n,s.n//2;J=1 if mode=='mean' else K;R,C,V,lo=[],[],[],[];nr=0
        def add(r,c,v,b,cnt):
            nonlocal nr
            R.append(r+nr);C.append(c);V.append(np.broadcast_to(np.asarray(v,float),r.shape));lo.append(np.broadcast_to(np.asarray(b,float),(cnt,)));nr+=cnt
        ix=lambda o,j:o*J+j-1;f=np.arange(len(s.q));a=np.arange(m)
        add(np.tile(f,4*J),np.concatenate([ix(s.q[:,c],j) for c in range(4) for j in range(1,J+1)]),np.repeat([-1,1],2*J*len(f)),0,len(f))
        g=np.arange(len(s.e))
        if J>1:
            for j in range(1,J): add(np.tile(g,2),np.concatenate([ix(s.e[:,1],j),ix(s.e[:,0],j+1)]),np.repeat([1,-1],len(g)),0,len(g))
            for j in range(1,J): add(np.tile(a,2),np.concatenate([ix(a,j),ix(a,j+1)]),np.repeat([1,-1],m),0,m)
        if strict: add(np.zeros(m*J,int),np.arange(m*J),np.repeat(-(s.w*s.to).astype(float),J),2.-float((s.w*s.to**2).sum()),1)
        ne=nr
        for j in range(1,J+1): add(np.zeros(m,int),ix(a,j),s.w.astype(float),float(s.w[s.to>=j].sum()) if J>1 else float((s.w*s.to).sum()),1)
        lo=np.concatenate(lo);hi=np.full(nr,highspy.kHighsInf);hi[ne:]=lo[ne:]
        A=coo_matrix((np.concatenate(V),(np.concatenate(R),np.concatenate(C))),shape=(nr,m*J)).tocsc();A.sum_duplicates()
        if J>1: u=(s.cap[:,None]>=np.arange(1,J+1)).astype(float).ravel();l=np.zeros(m*J);l[ix(a,1)]=(s.cap>0)
        else: u=s.cap.astype(float);l=(s.cap>0).astype(float)
        c=np.repeat(np.where(s.to==k,s.w,0).astype(float),J);h=highspy.Highs()
        for x,y in (('output_flag',False),('time_limit',float(limit)),('solver','ipm'),('run_crossover','off'),('threads',1),('ipm_optimality_tolerance',1e-10)): h.setOptionValue(x,y)
        L=highspy.HighsLp();L.num_col_,L.num_row_=m*J,nr;L.col_cost_=c;L.col_lower_=l;L.col_upper_=u;L.row_lower_=lo;L.row_upper_=hi
        L.a_matrix_.format_=highspy.MatrixFormat.kColwise;L.a_matrix_.start_=A.indptr;L.a_matrix_.index_=A.indices;L.a_matrix_.value_=A.data
        h.passModel(L);h.run();val=h.getInfo().objective_function_value-k*s.w[s.to==k].sum();s.x=np.array(h.getSolution().col_value)
        y=np.array(h.getSolution().row_dual)
        if len(y)!=nr or not np.isfinite(y).all(): return val,None
        # integer weights per single square / leaf flip / character of the full cube, in units of 2^-40
        S=2.**40;I=lambda v:np.maximum(np.round(v*S),0).astype(np.int64);nf=len(f);ng=len(g)
        with open(out,'wb') as F:
            wq=I(y[:nf]/s.qc);we=np.zeros((ng,K-1),np.int64);wm=np.zeros((m,K-1),np.int64);p=nf
            if J>1:
                for j in range(K-1): we[:,j]=I(y[p:p+ng]/s.ec);p+=ng
                for j in range(K-1): wm[:,j]=I(y[p:p+m]/s.w);p+=m
            eta=int(I(y[p])) if strict else 0;mu=np.round(y[ne:]*S).astype(np.int64);mu=np.repeat(mu,K) if J==1 else mu
            np.array([n,k,K,m,nf,ng,eta],np.int64).tofile(F);mu.tofile(F);s.o.astype(np.int32).tofile(F);s.q.astype(np.int32).tofile(F);wq.tofile(F);s.e.astype(np.int32).tofile(F);we.tofile(F);wm.tofile(F)
        return val,subprocess.run(['./check',s.p,out],capture_output=True,text=True).stdout.strip()
if __name__=='__main__':
    n,k=int(sys.argv[1]),int(sys.argv[2]);sh=shapes(n);a=sys.argv[3].split(':');mode=sys.argv[5] if len(sys.argv)>5 else 'auto'
    todo=[int(x) for x in a[0].split(',')] if a[0]!='all' else range(len(sh))
    if len(a)>1: todo=[i for i in todo if i%int(a[2])==int(a[1])]
    os.makedirs(sys.argv[4],exist_ok=True)
    for i in todo:
        t0=time.time();P=Prob(sh[i],n)
        for md in (['mean','levels'] if mode=='auto' else [mode]):
            t1=time.time();val,b=P.solve(k,md,f'{sys.argv[4]}/{n}_{k}_{i}.bin');print(i,md,'orbits',P.m,'squares',len(P.q),'LP %.5f'%val,'|',b,'| %.0fs'%(time.time()-t1),flush=True)
            if b and 'BEATS' in b: break
