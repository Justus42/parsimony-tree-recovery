"""Weights for the version with deletion of one leaf (d) and of two leaves (d2). usage: lp2.py NAME K useD2 OUT [m]   (NAME from SH; useD2 0 or 1; a fifth argument adds the four-part inequality (m))"""
import sys,time,subprocess
import numpy as np, highspy
from scipy.sparse import coo_matrix
from shapes import shapes,key,parse
from lp import tlen
SH={'schnee18':'(((c(cc))(c(cc)))(c(cc)))','bal18':'(((cc)(cc))(((cc)(cc))c))','acht':'((cc)(cc))','sechs':'(((cc)(cc))(cc))','zwoelf':'((c(cc))(c(cc)))'}
def tree(nm):
    # nested tuples, leaves numbered in reading order
    s=SH[nm].replace('c','(ll)');pos=0;lf=0
    def rec():
        nonlocal pos,lf
        ch=s[pos];pos+=1
        if ch=='l': lf+=1;return lf-1
        a=rec();b=rec();pos+=1;return (a,b)
    return rec(),s.replace('(','').replace(')','+')
MM=len(sys.argv)>5;nm,k,d2,out=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),sys.argv[4];T,post=tree(nm);n=post.count('l');K=n//2;t0=time.time()
# unrooted: suppress the root, then canonical form from the centre
adj={}
def bld(t):
    if isinstance(t,int): adj.setdefault(t,[]);return t
    a,b=bld(t[0]),bld(t[1]);v=max(max(adj),n-1)+1;adj[v]=[a,b];adj[a].append(v);adj[b].append(v);return v
a,b=bld(T[0]),bld(T[1]);adj[a].append(b);adj[b].append(a);assert len(adj)==2*n-2
deg={v:len(adj[v]) for v in adj};left=set(adj)
while len(left)>2:
    for v in [v for v in left if deg[v]<=1]:
        left.discard(v)
        for u in adj[v]: deg[u]-=1
cen=sorted(left);D={(0,):0,(1,):1,(2,):2}
def canon(col):
    """col(v) -> colour array (0,1,2=deleted) ; exact orbit id, colour swap included"""
    def join(ps):
        M=np.sort(np.stack(np.broadcast_arrays(*ps),1),1).astype(np.int64);B=1<<21;c=M[:,0]
        for q in range(1,M.shape[1]): c=c*B+M[:,q]
        u,f,inv=np.unique(c,return_index=True,return_inverse=True);ids=np.array([D.setdefault(tuple(r),len(D)) for r in M[f].tolist()]);assert len(D)<B;return ids[inv]
    def tot(f):
        def rec(v,p): return f(v) if v<n else join([rec(u,v) for u in adj[v] if u!=p])
        return join([rec(u,cen[0]) for u in adj[cen[0]]]) if len(cen)==1 else join([rec(cen[0],cen[1]),rec(cen[1],cen[0])])
    sw=np.array([1,0,2]);return np.minimum(tot(col),tot(lambda v:sw[col(v)]))
N=1<<n;X=np.arange(N);t=tlen(post,n)
uo,o=np.unique(canon(lambda v:(X>>v)&1),return_inverse=True);m=len(uo);w=np.bincount(o);rep=np.zeros(m,int);rep[o]=X;to=t[rep];assert (to[o]==t).all()
pc=np.array([bin(x).count('1') for x in rep]);cap=np.minimum(pc,n-pc)
ins=lambda b,i:((b>>i)<<(i+1))|(b&((1<<i)-1));rem=lambda x,i:((x>>(i+1))<<i)|(x&((1<<i)-1))
H=np.arange(N//2);el=np.stack([canon(lambda v:np.full(N//2,2) if v==i else (ins(H,i)>>v)&1) for i in range(n)])
ue,fi,el=np.unique(el,return_index=True,return_inverse=True);el=el.reshape(n,-1);ne=len(ue);ec=np.bincount(el.ravel());ei=fi//(N//2);ex=np.array([ins(int(b),int(i)) for b,i in zip(fi%(N//2),ei)]);ea=o[ex];eb=o[ex|(1<<ei)]
_,lc=np.unique(canon(lambda v:np.where(np.arange(n)==v,2,0)),return_inverse=True)
prs=[(l,i) for l in range(n) for i in range(l+1,n)];Q=np.arange(N//4);fl=None;nf=0
if d2:
    fl=np.stack([canon(lambda v:np.full(N//4,2) if v in p else (ins(ins(Q,p[0]),p[1])>>v)&1) for p in prs]);uf,ff,fl=np.unique(fl,return_index=True,return_inverse=True);fl=fl.reshape(len(prs),-1);nf=len(uf);fc=np.bincount(fl.ravel())
    pi=ff//(N//4);fe=np.zeros((nf,4),int)
    for z in range(nf):
        l,i=prs[pi[z]];x=int(ins(ins(int(ff[z]%(N//4)),l),i));fe[z]=[el[i,rem(x,i)],el[i,rem(x|1<<l,i)],el[l,rem(x,l)],el[l,rem(x|1<<i,l)]]
    _,pcl=np.unique(canon(lambda v:np.array([2 if v in p else 0 for p in prs])),return_inverse=True)
q=[]
for i in range(n):
    for l in range(i):
        x=X[((X>>i)&1==0)&((X>>l)&1==0)];I=1<<i;L=1<<l;a,b=np.sort(np.stack([o[x],o[x|I|L]]),0);c,d=np.sort(np.stack([o[x|I],o[x|L]]),0);q.append(((a*m+b)*m+c)*m+d)
q,qc=np.unique(np.concatenate(q),return_counts=True);q=np.stack([q//m**3,q//m**2%m,q//m%m,q%m],1);ok=~((q[:,0]==q[:,2])&(q[:,1]==q[:,3]));q=q[ok];qc=qc[ok]
print(nm,'n',n,'orbits',m,'edge',ne,'face',nf,'squares',len(q),'%.0fs'%(time.time()-t0),flush=True)
def cat(m_):   # numbers of characters with >= j changes, m_ leaves, counted on the caterpillar
    c=np.bincount(tlen('ll+'+'l+'*(m_-2),m_),minlength=K+2);return np.array([c[j:].sum() for j in range(K+2)])
M0,M1,M2=cat(n),cat(n-1),cat(n-2);R,C,V,lo,eq=[],[],[],[],[];nr=0;pos={}
def add(name,cols,vals,b,e=False):
    """rows sum vals*cols >= b (or = b); cols list of equal-length arrays"""
    global nr
    c=len(cols[0]);pos[name]=(nr,c)
    for a,v in zip(cols,vals): R.append(nr+np.arange(c));C.append(a);V.append(np.full(c,float(v)))
    lo.append(np.full(c,float(b)));eq.append(np.full(c,e));nr+=c
def tot(name,cols,wt,b,e):
    global nr
    pos[name]=(nr,1);R.append(np.full(len(cols),nr));C.append(cols);V.append(np.asarray(wt,float));lo.append(np.array([float(b)]));eq.append(np.array([e]));nr+=1
z=lambda a,j:a*K+j-1;mu=lambda e,j:m*K+e*K+j-1;nu=lambda f,j:(m+ne)*K+f*K+j-1;A_=np.arange(m);E_=np.arange(ne);F_=np.arange(nf);J=range(1,K+1);nv=(m+ne+nf)*K
add('sq',[z(q[:,c],j) for c in range(4) for j in J],[-1]*(2*K)+[1]*(2*K),0)
if MM:
    cc=np.arange(4**(n-1));b0=np.zeros(len(cc),int);b1=b0.copy()
    for i in range(n-1): b0|=((cc>>2*i)&1)<<i;b1|=((cc>>(2*i+1))&1)<<i
    b2=[N-1&~(b0|b1),b0&~b1,b1&~b0,b0&b1];ok=(b2[1]>0)&(b2[2]>0)&(b2[3]>0);b2=[a[ok] for a in b2]
    a=np.sort(np.stack([o[y] for y in b2],1),1);b=np.sort(np.stack([o[b2[0]|y] for y in b2[1:]],1),1);a=np.concatenate([a,b],1);b=0
    for i in range(7): b=b*m+a[:,i]
    mk,mc=np.unique(b,return_counts=True);md=np.stack([mk//m**(6-i)%m for i in range(7)],1)
    add('m',[z(md[:,c],j) for c in range(7) for j in J],[-1]*(4*K)+[1]*(3*K),0)
for j in range(1,K): add(('mo',j),[z(A_,j),z(A_,j+1)],[1,-1],0)
for j in J:
    for sd,a in enumerate((ea,eb)):
        add(('P',sd,j),[z(a,j),mu(E_,j)],[1,-1],0)
        if j<K: add(('Q',sd,j),[mu(E_,j),z(a,j+1)],[1,-1],0)
    add(('R',j),[mu(E_,j),z(ea,j),z(eb,j)],[1,-1,-1],-1)
    for i in range(lc.max()+1):
        y=np.nonzero(lc[ei]==i)[0];tot(('L1',i,j),mu(y,j),ec[y],int((lc==i).sum())*M1[j],True)
    if d2:
        for c in range(4):
            add(('p',c,j),[mu(fe[:,c],j),nu(F_,j)],[1,-1],0)
            if j<K: add(('q',c,j),[nu(F_,j),mu(fe[:,c],j+1)],[1,-1],0)
        for c in (0,1): add(('r',c,j),[nu(F_,j),mu(fe[:,2*c],j),mu(fe[:,2*c+1],j)],[1,-1,-1],-1)
        for i in range(pcl.max()+1):
            y=np.nonzero(pcl[pi]==i)[0];tot(('L2',i,j),nu(y,j),fc[y],int((pcl==i).sum())*M2[j],True)
    tot(('L0',j),z(A_,j),w,M0[j],True)
tot('eta',np.arange(m*K),np.repeat(-(w*to),K),2-int((w*to**2).sum()),False)
lo=np.concatenate(lo);eq=np.concatenate(eq);A=coo_matrix((np.concatenate(V),(np.concatenate(R),np.concatenate(C))),shape=(nr,nv)).tocsc();A.sum_duplicates()
u=np.ones(nv);u[:m*K]=(cap[:,None]>=np.arange(1,K+1)).ravel();l=np.zeros(nv);l[z(A_,1)]=cap>0;c=np.zeros(nv);c[:m*K]=np.repeat(np.where(to==k,w,0),K)
h=highspy.Highs()
for a,b in (('output_flag',False),('time_limit',1500.),('solver','ipm'),('run_crossover','off'),('threads',1),('ipm_optimality_tolerance',1e-11)): h.setOptionValue(a,b)
L=highspy.HighsLp();L.num_col_,L.num_row_=nv,nr;L.col_cost_=c;L.col_lower_=l;L.col_upper_=u;L.row_lower_=lo;L.row_upper_=np.where(eq,lo,highspy.kHighsInf)
L.a_matrix_.format_=highspy.MatrixFormat.kColwise;L.a_matrix_.start_=A.indptr;L.a_matrix_.index_=A.indices;L.a_matrix_.value_=A.data
h.passModel(L);h.run();print(' LP %.6f'%(h.getInfo().objective_function_value-k*w[to==k].sum()),'%.0fs'%(time.time()-t0),flush=True)
y=np.array(h.getSolution().row_dual);S=2.**44;I=lambda v:np.maximum(np.round(v*S),0).astype(np.int64);G=lambda name:y[pos[name][0]:sum(pos[name])]
def sym(labels,W):
    """average weights of positions with equal label; W[pos][orbit], labels[orbit][pos]"""
    W=np.stack(W,1);O=np.zeros_like(W)
    for a in range(W.shape[1]):
        s=labels==labels[:,[a]];O[:,a]=(W*s).sum(1)/s.sum(1)
    return O
with open(out,'wb') as f:
    np.array([n,k,K,m,ne,nf,len(q)],np.int64).tofile(f)
    np.round(np.array([G(('L0',j))[0] for j in J])*S).astype(np.int64).tofile(f);I(G('eta')).tofile(f)
    np.round(np.array([[G(('L1',lc[i],j))[0] for j in J] for i in range(n)])*S).astype(np.int64).tofile(f)
    if d2: np.round(np.array([[G(('L2',pcl[p],j))[0] for j in J] for p in range(len(prs))])*S).astype(np.int64).tofile(f)
    for a in (o,el)+((fl,) if d2 else ()): a.astype(np.int32).tofile(f)
    q.astype(np.int32).tofile(f);I(G('sq')/qc).tofile(f);np.stack([I(G(('mo',j))/w) for j in range(1,K)],1).tofile(f)
    lab=np.stack([ea,eb],1);lab.astype(np.int32).tofile(f);zz=np.zeros(ne)
    for tg in 'PQ':
        W=np.stack([sym(lab,[G((tg,sd,j))/ec if (tg,sd,j) in pos else zz for sd in (0,1)]) for j in J],2);I(W).tofile(f)   # [ne][side][K]
    np.stack([I(G(('R',j))/ec) for j in J],1).tofile(f)
    if d2:
        fe.astype(np.int32).tofile(f);zz=np.zeros(nf)
        for tg in 'pq': I(np.stack([sym(fe,[G((tg,c,j))/fc if (tg,c,j) in pos else zz for c in range(4)]) for j in J],2)).tofile(f)
        I(np.stack([np.stack([G(('r',c,j))/fc for j in J],1) for c in (0,1)],1)).tofile(f)   # [nf][2][K]
if MM:
    with open(out+'.m','wb') as f: mk.astype(np.int64).tofile(f);I(G('m')/mc).tofile(f)
print(' ',subprocess.run(['./check2',post,out]+([out+'.m'] if MM else []),capture_output=True,text=True).stdout.strip(),'%.0fs'%(time.time()-t0),flush=True)
