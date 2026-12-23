"""the same linear program on orbits of the symmetry group of T (balanced trees), deletions of single leaves only, averaged over leaves"""
import sys,time
import numpy as np, scipy.sparse as sp, highspy
class Lev:
    """states of a balanced clade: id -> (msg,t,size weight), flips - -> +"""
    def __init__(s,lower=None):
        if lower is None:
            s.n=1;s.msg=[-1,1];s.t=[0,0];s.w=[1,1];s.up=[{1:1},{}];s.up2=[set(),set()];s.cpl=[1,0]
        else:
            L=lower;s.n=2*L.n;s.id={};s.pairs=[]
            for a in range(len(L.t)):
                for b in range(a,len(L.t)): s.id[(a,b)]=len(s.pairs);s.pairs.append((a,b))
            g=lambda a,b:s.id[(a,b) if a<=b else (b,a)]
            s.msg=[];s.t=[];s.w=[];s.up=[];s.up2=[];s.cpl=[]
            for a,b in s.pairs:
                u,v=L.msg[a],L.msg[b];s.msg.append(0 if u*v==-1 else (u or v));s.t.append(L.t[a]+L.t[b]+(u*v==-1));s.w.append(L.w[a]*L.w[b]*(1 if a==b else 2))
                d={}
                for x,m in L.up[a].items(): k=g(x,b);d[k]=d.get(k,0)+m
                for x,m in L.up[b].items(): k=g(a,x);d[k]=d.get(k,0)+m
                s.up.append(d)
                q=set()
                for (i,j,ij) in L.up2[a]: p,r=g(i,b),g(j,b);q.add((min(p,r),max(p,r),g(ij,b)))
                for (i,j,ij) in L.up2[b]: p,r=g(a,i),g(a,j);q.add((min(p,r),max(p,r),g(a,ij)))
                for x in L.up[a]:
                    for y in L.up[b]: p,r=g(x,b),g(a,y);q.add((min(p,r),max(p,r),g(x,y)))
                s.up2.append(q);s.cpl.append(g(L.cpl[a],L.cpl[b]))
def balanced(d):
    L=Lev()
    for _ in range(d): L=Lev(L)
    return L
class Three:
    """three equal clades at the root"""
    def __init__(s,L):
        N=len(L.t);s.n=3*L.n;s.id={};P=[]
        for a in range(N):
            for b in range(a,N):
                for c in range(b,N): s.id[(a,b,c)]=len(P);P.append((a,b,c))
        g=lambda *p:s.id[tuple(sorted(p))]
        s.msg=[0]*len(P);s.t=[];s.w=[];s.up=[];s.up2=[];s.cpl=[]
        for p in P:
            m=[L.msg[a] for a in p];s.t.append(sum(L.t[a] for a in p)+(1 in m and -1 in m))
            k=len(set(p));s.w.append(L.w[p[0]]*L.w[p[1]]*L.w[p[2]]*(1 if k==1 else 3 if k==2 else 6))
            d={};q=set()
            for z in range(3):
                o=[p[y] for y in range(3) if y!=z]
                for x,mm in L.up[p[z]].items(): kk=g(x,*o);d[kk]=d.get(kk,0)+mm
                for (i,j,ij) in L.up2[p[z]]: a,b=g(i,*o),g(j,*o);q.add((min(a,b),max(a,b),g(ij,*o)))
            for z,y,r in((0,1,2),(0,2,1),(1,2,0)):
                for x in L.up[p[z]]:
                    for x2 in L.up[p[y]]: a,b=g(x,p[y],p[r]),g(p[z],x2,p[r]);q.add((min(a,b),max(a,b),g(x,x2,p[r])))
            s.up.append(d);s.up2.append(q);s.cpl.append(g(*[L.cpl[a] for a in p]))
def solve(L,lipschitz=True,want=False,sub=True):
    n=L.n;N=len(L.t);t=np.array(L.t);w=np.array(L.w,float)
    if n%2==0 and not isinstance(L,Three):
        m=np.array(L.msg)  # two clades joined by an edge: length is already t
    rep=np.minimum(np.arange(N),np.array(L.cpl));cid=-np.ones(N,int);reps=np.unique(rep)
    const=[k for k in range(N) if t[k]==0];
    reps=[r for r in reps if t[r]>0];cid0={r:i for i,r in enumerate(reps)}
    var=np.array([cid0.get(r,-1) for r in rep]);nv=len(reps)
    R=[];C=[];V=[];lo=[];up=[];nr=0
    def row(e,l,u):
        nonlocal nr
        for k,v in e: 
            if k>=0: R.append(nr);C.append(k);V.append(v)
        lo.append(l);up.append(u);nr+=1
    tot=2.0**n
    tv=[];seen={}
    for x in range(N):
        for y,m in L.up[x].items():
            a,b=var[x],var[y];wt=w[x]*m/tot
            key=(min(a,b),max(a,b))
            if t[x]==t[y]:
                if a==b: continue
                seen[key]=seen.get(key,0)+wt
            else:
                h,l=(b,a) if t[y]>t[x] else (a,b)
                tv.append((h,wt));tv.append((l,-wt))
                if lipschitz: seen[('L',h,l)]=1
    for k,v in seen.items():
        if k[0]=='L': row([(k[1],1),(k[2],-1)],-np.inf,0)
        else:
            z=nv;nv+=1;row([(z,1),(k[0],-1),(k[1],1)],0,np.inf);row([(z,1),(k[0],1),(k[1],-1)],0,np.inf);tv.append((z,v))
    agg={}
    for k,v in tv: agg[k]=agg.get(k,0)+v
    row([(k,v) for k,v in agg.items() if k>=0],-np.inf if False else 0,0)
    sq=set()
    if sub:
      for x in range(N):
        for (i,j,ij) in L.up2[x]:
            if t[i]+t[j]==t[x]+t[ij]:
                q=(tuple(sorted((var[i],var[j]))),tuple(sorted((var[x],var[ij]))))
                if q[0]!=q[1]: sq.add(q)
      for (p,q) in sq: row([(p[0],1),(p[1],1),(q[0],-1),(q[1],-1)],0,np.inf)
    W=np.zeros(len(reps));np.add.at(W,var[var>=0],w[var>=0]/tot);tr=t[reps].astype(float)
    row([(i,W[i]) for i in range(len(reps))],0,0);row([(i,-W[i]*tr[i]) for i in range(len(reps))],1,1)
    M=sp.csr_matrix((np.array(V,float),(R,C)),shape=(nr,nv))
    c=np.zeros(nv);c[:len(reps)]=-3*tr*tr*W;lb=np.full(nv,-np.inf);lb[:len(reps)][tr==1]=0
    h=highspy.Highs();h.setOptionValue('output_flag',False);lp=highspy.HighsLp();lp.num_col_=nv;lp.num_row_=nr;lp.col_cost_=c;lp.col_lower_=lb;lp.col_upper_=np.full(nv,np.inf);lp.row_lower_=np.array(lo,float);lp.row_upper_=np.array(up,float)
    lp.a_matrix_.format_=highspy.MatrixFormat.kRowwise;lp.a_matrix_.start_=M.indptr;lp.a_matrix_.index_=M.indices;lp.a_matrix_.value_=M.data
    h.passModel(lp);h.setOptionValue('solver','ipm');h.setOptionValue('run_crossover','off');h.setOptionValue('threads',2);h.run()
    st=h.modelStatusToString(h.getModelStatus())
    r=h.getInfo().objective_function_value-(2*n-7)
    if want: return r,st,np.array(h.getSolution().col_value)[:len(reps)],reps
    return round(r,5),st,len(reps),nr
if __name__=='__main__':
    for name,f in (('8',lambda:balanced(3)),('12',lambda:Three(balanced(2))),('16',lambda:balanced(4)),('24',lambda:Three(balanced(3)))):
        t0=time.time();L=f();print(name,L.n,solve(L),solve(L,lipschitz=False) if name!='24' else '',round(time.time()-t0,1),flush=True)
