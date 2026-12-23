"""Stronger relaxation of hole systems: joint level distributions on every two-dimensional face {0,1,*}^2 (exact min rule,
steps of size <= 1 and submodularity hold inside each face), edges and words are its marginals, plus tree-independent
distributions for every subset of blocks.  Averaged over the symmetries of T.   usage: holes2.py name [nosq] [step=b or step=i,j]
(the symmetry group is reduced to the part that fixes the removed blocks)"""
import sys,time,itertools
import numpy as np
import highspy
from scipy.sparse import csr_matrix
from holes_lp import fitch_words,automorphisms,block,pmul
def propagate(n,maps):
    lab=np.arange(n)
    while True:
        old=lab.copy()
        for m in maps:
            np.minimum(lab,lab[m],out=lab); np.minimum.at(lab,m,lab)
        lab=lab[lab]
        if (lab==old).all(): break
    return np.unique(lab,return_inverse=True)[1]
TIGHT=False   # True: interior point runs to 1e-10 and is followed by crossover (slower, for large coefficients)
PAT=[]
for c in itertools.product(range(3),repeat=4):
    c00,c01,c10,c11=c
    if min(c)!=0: continue
    if any(abs(x-y)>1 for x,y in ((c00,c01),(c10,c11),(c00,c10),(c01,c11))): continue
    if c00+c11>c01+c10: continue
    r=(min(c00,c01),min(c10,c11)); s=(min(c00,c10),min(c01,c11))
    if max(r)>1 or max(s)>1: continue
    PAT.append((((c00,c01),(c10,c11)),r,s))
def solve_lp(A,lb,ub,cost,sc,const,tl):
    """interior point without crossover, then an exact lower bound: the dual weights are rounded to multiples of 2^-44 and the
    bound they imply is computed in integers (every variable is a probability, so it lies in [0,1])."""
    h=highspy.Highs(); h.setOptionValue('output_flag',False)
    for o,v in (('solver','ipm'),('run_crossover','off'),('threads',1),('time_limit',float(tl))): h.setOptionValue(o,v)
    if TIGHT:
        for o in ('ipm_optimality_tolerance','primal_feasibility_tolerance','dual_feasibility_tolerance'): h.setOptionValue(o,1e-10)
        h.setOptionValue('run_crossover','on')
    A=A.tocsc(); A.sum_duplicates(); lp=highspy.HighsLp(); m,n=A.shape; lp.num_col_=n; lp.num_row_=m
    lp.col_cost_=cost; lp.col_lower_=np.zeros(n); lp.col_upper_=np.full(n,highspy.kHighsInf)
    lp.row_lower_=np.array(lb,float); lp.row_upper_=np.where(np.isinf(ub),highspy.kHighsInf,ub)
    lp.a_matrix_.format_=highspy.MatrixFormat.kColwise; lp.a_matrix_.start_=A.indptr; lp.a_matrix_.index_=A.indices; lp.a_matrix_.value_=A.data
    h.passModel(lp); h.run(); sol=h.getSolution()
    if not sol.dual_valid and len(sol.row_dual)!=m: return None,None
    val=h.getInfo().objective_function_value*sc-const
    Q=1<<44; y=[int(round(v*Q)) for v in sol.row_dual]
    for i in np.where(np.isinf(ub))[0]: y[i]=max(0,y[i])             # rows of type >=
    c=[int(round(v*sc)) for v in cost]                                # integer costs
    red=[v*Q for v in c]; C=A.tocoo(); dat=C.data.astype(np.int64).tolist()
    for i,j,x in zip(C.row.tolist(),C.col.tolist(),dat): red[j]-=sc*y[i]*x
    tot=sum(sc*y[i]*int(lb[i]) for i in range(m))+sum(v for v in red if v<0)-const*Q
    return val,tot/Q
def lead(D,t,sizes,k,a):
    B,N=D.shape; pre=[1]
    for _ in range(a): pre=pmul(pre,[1,2])[:k+1]
    # signature = number of free blocks per size
    us=sorted(set(sizes)); sig=np.zeros(N,int); mult=1; info=[]
    for m in us:
        idx=[b for b in range(B) if sizes[b]==m]; sig+=mult*(D[idx]==2).sum(0); info.append((m,len(idx),mult)); mult*=len(idx)+1
    c=np.zeros(N,object)
    for s in np.unique(sig):
        p=pre
        for m,cnt,mu_ in info:
            f=(s//mu_)%(cnt+1); X,Y=block(m)
            for _ in range(f): p=pmul(p,Y)[:k+1]
            for _ in range(cnt-f): p=pmul(p,X)[:k+1]
        for e in range(len(p)):
            if p[e] and 0<=k-e: c[(sig==s)&(t==k-e)]=p[e]
    return c
def run(tree,sizes,k,a=0,verbose=True,squares=True,step=None,mark=True,obj=None,tl=1500,facesel=None,codim=None,distsel=None,fix=None):
    t0=time.time(); B=len(sizes); N=3**B; P=[3**b for b in range(B)]
    t,dig=fitch_words(tree,B); D=np.array(dig,dtype=np.int8)
    cap=np.minimum((D==0).sum(0),(D==1).sum(0))
    gens=automorphisms(tree,sizes,step if step and mark else ()); 
    sw=np.array([1,0,2]); W=[sum(sw[D[b]]*P[b] for b in range(B))]+[sum(D[b].astype(int)*P[p[b]] for b in range(B)) for p in gens]
    
    if obj is not None: gens=[]; W=W[:1]
    BP=[list(range(B))]+gens; flip=[1]+[0]*len(gens)
    orb=propagate(N,W); no=orb.max()+1; first=np.unique(orb,return_index=True)[1]
    lo=(cap[first]>0).astype(int); hi=cap[first]; off=np.concatenate([[0],np.cumsum(hi-lo+1)]); nv=int(off[-1])
    rows=[];cols=[];vals=[];lb=[];ub=[]
    def row(terms,l,u):
        i=len(lb)
        for c,v in terms: rows.append(i);cols.append(c);vals.append(v)
        lb.append(l);ub.append(u)
    def mu(o,j): return [(off[o]+j-lo[o],1.)] if lo[o]<=j<=hi[o] else []
    neg=lambda T:[(c,-v) for c,v in T]
    for o in range(no): row([(off[o]+i,1.) for i in range(hi[o]-lo[o]+1)],1.,1.)
    if fix is not None:                     # control: insert a real tree S (averaged over the symmetries)
        sS=fitch_words(fix,B)[0]; cn=np.bincount(orb)
        for o in range(no):
            w_=np.where(orb==o)[0]
            for j in range(lo[o],hi[o]+1): q=float((sS[w_]==j).sum())/len(w_); row([(off[o]+j-lo[o],1.)],q,q)
    # oriented edges (v,b,s): v has * at b, end = v with colour s at b
    ids=np.concatenate([np.where(D[b]==2)[0]+N*b for b in range(B)]); M=len(ids); pos=np.full(N*B,-1); pos[ids]=np.arange(M)
    v=ids%N;b=ids//N; maps=[]
    for w,bp,f in zip(W,BP,flip):
        m=pos[w[v]+N*np.array(bp)[b]]; maps.append(np.concatenate([m+f*M,m+(1-f)*M]))
    eo=propagate(2*M,maps); ne=eo.max()+1; ef=np.unique(eo,return_index=True)[1]
    xo=np.zeros(ne,int); xlo=np.zeros(ne,int); xhi=np.zeros(ne,int)
    def X(e,j): return [(xo[e]+j-xlo[e],1.)] if xlo[e]<=j<=xhi[e] else []
    for e in range(ne):
        i=ef[e]; s=i//M; vv=v[i%M]; oo=orb[vv]; xo[e]=nv; xlo[e]=lo[oo]; xhi[e]=hi[oo]; nv+=hi[oo]-lo[oo]+1
    for e in range(ne):
        i=ef[e]; s=i//M; i%=M; vv=v[i]; bb=b[i]; oo=orb[vv]; en=orb[vv-(2-s)*P[bb]]; e2=eo[i+(1-s)*M]
        for j in range(min(lo[oo],lo[en]),max(hi[oo]+1,hi[en])+1):
            T=mu(en,j)+neg(mu(oo,j))+X(e,j)+neg(X(e,j-1))
            if T: row(T,0.,0.)
        for j in range(lo[oo],hi[oo]+1): row(mu(oo,j)+neg(X(e,j)+X(e2,j)),0.,np.inf)
    nsq=0
    def E(vv,bb,s): return eo[pos[vv+N*bb]+s*M]
    if squares:
        prs=list(itertools.combinations(range(B),2)); PI=-np.ones((B,B),int)
        for i,(p,q) in enumerate(prs): PI[p,q]=PI[q,p]=i
        sid=[];sp=[]
        for i,(p,q) in enumerate(prs):
            x=np.where((D[p]==2)&(D[q]==2))[0]; sid.append(x); sp.append(np.full(len(x),i,dtype=np.int64))
        L=len(sid[0]); sv=np.concatenate(sid); si=np.concatenate(sp)
        # rank of v within its pair class: remove digits p,q
        def rank(vv,i):
            r=np.zeros(len(vv),np.int64); PR=np.array(prs)
            p=PR[i,0];q=PR[i,1]; mult=np.ones(len(vv),np.int64)
            for b_ in range(B):
                m=(p!=b_)&(q!=b_); r[m]+=D[b_][vv[m]]*mult[m]; mult[m]*=3
            return r+L*i
        prA=np.array(prs); maps=[]
        assert (rank(sv,si)==np.arange(len(sv))).all()
        for w,bp in zip(W,BP):
            bpa=np.array(bp); maps.append(rank(w[sv],PI[bpa[prA[si,0]],bpa[prA[si,1]]]))
        so=propagate(len(sv),maps); reps=np.unique(so,return_index=True)[1]; nsq=len(reps)
        for i in reps:
            vv=sv[i]; p,q=prs[si[i]]
            if facesel is not None and not facesel(p,q): continue
            oo=orb[vv]; S={}
            for m in range(lo[oo],hi[oo]+1):
                for h,_ in enumerate(PAT): S[m,h]=nv; nv+=1
                row([(S[m,h],1.) for h in range(len(PAT))]+neg(mu(oo,m)),0.,0.)
            for a_ in (0,1):
                for bb,side in ((p,1),(q,2)):
                    e=E(vv,bb,a_)
                    for m in range(lo[oo],hi[oo]+1):
                        row([(S[m,h],1.) for h,pt in enumerate(PAT) if pt[side][a_]==1]+neg(X(e,m)),0.,0.)
                for z in (0,1):
                    for bb,oth,side in ((p,q,1),(q,p,2)):
                        v1=vv-(2-a_)*P[bb]; e=E(v1,oth,z); o1=orb[v1]
                        for j in range(min(lo[o1],lo[oo]),max(hi[o1],hi[oo]+1)+1):
                            T=[(S[m,h],1.) for m in range(lo[oo],hi[oo]+1) for h,pt in enumerate(PAT)
                               if m+pt[side][a_]==j and (pt[0][a_][z] if side==1 else pt[0][z][a_])==pt[side][a_]+1]+neg(X(e,j))
                            if T: row(T,0.,0.)
    sub=np.zeros(N,int)
    for b_ in range(B): sub+=(D[b_]!=2)*(1<<b_)
    order=np.argsort(sub,kind='stable'); st=np.searchsorted(sub[order],np.arange((1<<B)+1)); seen=set()
    for R in range(1<<B):
        ws=order[st[R]:st[R+1]]; cn=np.bincount(orb[ws]); o=np.nonzero(cn)[0]; key=(tuple(o),tuple(cn[o]))
        if key in seen or (codim is not None and bin(R).count('1')<B-codim): continue
        if distsel is not None and not distsel(R): continue
        seen.add(key)
        for j in range(cap[ws].max()+1):
            T=[(c,float(x)) for oo_ in o for c,_ in mu(oo_,j) for x in (cn[oo_],)]
            if T: r_=float((t[ws]==j).sum()); row(T,r_,r_)
    c=lead(D,t,sizes,k,a) if obj is None else obj; co=[0]*no
    if step:        # cherry step: subtract (1+2z) * lead without the blocks in 'step' (two single leaves, or one block of two)
        if len(step)==1 and sizes[step[0]]>2:      # common cherry inside a block with three or more leaves
            c-=lead(D,t,[m-2*(b_==step[0]) for b_,m in enumerate(sizes)],k,a+1); step=()
        o_=[b_ for b_ in range(B) if b_ not in step] if step else []; m_=np.where((D[list(step)]==2).all(0))[0] if step else []
        if step: c[m_]-=lead(D[np.ix_(o_,m_)],t[m_],[sizes[b_] for b_ in o_],k,a+1)
    for w in np.nonzero(c)[0]: co[orb[w]]+=int(c[w])
    const=sum(int(c[w])*int(t[w]) for w in np.nonzero(c)[0]); sc=max(abs(x) for x in co)
    cost=np.zeros(nv)
    for o in range(no):
        for j in range(lo[o],hi[o]+1): cost[off[o]+j-lo[o]]=co[o]*j/sc
    A=csr_matrix((vals,(rows,cols)),shape=(len(lb),nv)); lb=np.array(lb);ub=np.array(ub)
    if verbose: print('vars',nv,'rows',len(lb),'words',no,'edges',ne,'faces',nsq,f'build {time.time()-t0:.0f}s',flush=True)
    val,bound=solve_lp(A,lb,ub,cost,sc,const,tl)
    if verbose: print('n',sum(sizes),'k',k,'a',a,'min',val,'exact lower bound',bound,'scale',sc,f'{time.time()-t0:.0f}s',flush=True)
    return val,bound
if __name__=='__main__':
    from big import R
    st=next((tuple(map(int,x[5:].split(','))) for x in sys.argv if x.startswith('step=')),None); kw={}
    if 'touch' in sys.argv: kw['facesel']=lambda p,q: p in st or q in st
    if 'cherry4' in sys.argv: kw['distsel']=lambda R_: (R_|sum(1<<i for i in st))==(1<<len(sz))-1
    R['S9x2']=(R['S9x3'][0],[2]*9); R['CTRL']=(((0,1),(2,3)),[2]*4)
    nm=sys.argv[1]; T,sz=R[nm]; n=sum(sz)
    A_=next((int(x[2:]) for x in sys.argv if x.startswith('a=')),0); print(nm,sys.argv[2:]); run(T,sz,2 if nm=='CTRL' else (n+2*A_-3)//3,A_,squares='nosq' not in sys.argv,step=st,**kw)
