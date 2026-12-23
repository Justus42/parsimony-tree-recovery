"""the same program restricted to W that depend only on t and the number M of + leaves; gives an UPPER bound for e"""
# upper bound for the S-free optimum: perturbations h = H(t, M) of t, M = number of + leaves; first-order cone, all n by DP
import sys,time
import numpy as np, scipy.sparse as sp, highspy
from scipy.signal import fftconvolve
def comb(u,v): return (0,1) if u*v==-1 else ((u or v),0)
class St:
    """plain[u][t][m] probabilities, marked[(u,u2,dt)][t][m]: one leaf marked, colour -, after flip state u2, t+dt (summed over leaves)"""
    pass
def leaf():
    s=St();s.n=1;s.p={-1:np.array([[.5,0]]),1:np.array([[0,.5]]),0:np.zeros((1,2))};s.k={(-1,1,0):np.array([[.5,0]])};return s
def add(d,k,a):
    if k in d:
        b=d[k];sh=tuple(max(x,y) for x,y in zip(a.shape,b.shape));c=np.zeros(sh);c[:a.shape[0],:a.shape[1]]+=a;c[:b.shape[0],:b.shape[1]]+=b;d[k]=c
    else: d[k]=a
def sh(a,k): return np.vstack([np.zeros((k,a.shape[1])),a]) if k else a
def conv(a,b):
    if min(a.size,b.size)<400:
        o=np.zeros((a.shape[0]+b.shape[0]-1,a.shape[1]+b.shape[1]-1))
        if a.size>b.size:a,b=b,a
        for i in range(a.shape[0]):
            for j in range(a.shape[1]):
                if a[i,j]: o[i:i+b.shape[0],j:j+b.shape[1]]+=a[i,j]*b
        return o
    return np.maximum(fftconvolve(a,b),0)
def join(A,B):
    s=St();s.n=A.n+B.n;s.p={};s.k={}
    for u in(-1,0,1):
        for v in(-1,0,1):
            w,c=comb(u,v);add(s.p,w,sh(conv(A.p[u],B.p[v]),c))
    for X,Y in((A,B),(B,A)):
        for (u,u2,d),a in X.k.items():
            for v in(-1,0,1):
                w,c=comb(u,v);w2,c2=comb(u2,v);add(s.k,(w,w2,d+c2-c),sh(conv(a,Y.p[v]),c))
    return s
def total(A,B):
    """join two rooted trees by an edge"""
    J=join(A,B);N=sum_pad(J.p.values());E={}
    for (u,u2,d),a in J.k.items(): add(E,d,a)
    return J.n,N,E
def sum_pad(L):
    d={}
    for a in L: add(d,0,a)
    return d[0]
def balanced(d):
    s=leaf()
    for _ in range(d): s=join(s,s)
    return s
def cat(m,b=1):
    s=leaf()
    for _ in range(m-1): s=join(s,balanced(b) if b else leaf())
    return s
def solve(n,N,E,c_extra=None,quiet=True,want=False):
    T=N.shape[0];Nm=N;idx={}
    def key(t,m): return (t,min(m,n-m))
    for t in range(1,T):
        for m in range(n+1):
            if m<N.shape[1] and N[t,m]>1e-300 or True:
                if min(m,n-m)>=t: idx.setdefault(key(t,m),len(idx))
    def v(t,m):
        if t==0: return -1 if m in (0,n) else -2
        return idx.get(key(t,m),-2)
    R=[];C=[];V=[];lo=[];up=[];nr=0
    def row(e,l,u):
        nonlocal nr
        for k,a in e:
            if k>=0:R.append(nr);C.append(k);V.append(a)
        lo.append(l);up.append(u);nr+=1
    nv=len(idx);lin=np.zeros(nv);tie=[]
    for d,a in E.items():
        for t in range(a.shape[0]):
            for m in range(min(a.shape[1],n)):
                if a[t,m]<=0: continue
                x,y=v(t,m),v(t+d,m+1)
                if x==-2 or y==-2: continue
                if d==0: tie.append((x,y,a[t,m]))
                else:
                    h,l=(y,x) if d>0 else (x,y)
                    if h>=0:lin[h]+=a[t,m]
                    if l>=0:lin[l]-=a[t,m]
                    row([(h,1),(l,-1)],-np.inf,0)
    e=[]
    z=nv
    for x,y,w in tie:
        if x==y: continue
        row([(z,1),(x,-1),(y,1)],0,np.inf);row([(z,1),(x,1),(y,-1)],0,np.inf);e.append((z,w));z+=1
    e+=[(k,lin[k]) for k in range(nv) if lin[k]]
    row(e,0,0)
    for t in range(T):
        for m in range(n-1):
            for d1 in(-1,0,1):
                for d2 in range(d1,2):
                    q=[v(t+d1,m+1) if t+d1>=0 else -2,v(t+d2,m+1) if t+d2>=0 else -2,v(t,m),v(t+d1+d2,m+2) if t+d1+d2>=0 else -2]
                    if t==0 and 0<m<n: continue
                    if -2 in q: continue
                    row([(q[0],1),(q[1],1),(q[2],-1),(q[3],-1)],0,np.inf)
    W=np.zeros(nv);tr=np.zeros(nv);ms=np.zeros(nv)
    for (t,m),i in idx.items():
        tr[i]=t;ms[i]=m
        for mm in {m,n-m}:
            if mm<N.shape[1]: W[i]+=N[t,mm]
    row([(i,W[i]) for i in range(nv)],0,0)
    row([(i,-W[i]*tr[i]) for i in range(nv)],1,1)
    M=sp.csr_matrix((np.array(V,float),(R,C)),shape=(nr,z));M.sum_duplicates()
    c=np.zeros(z);c[:nv]=-3*tr*tr*W;lb=np.full(z,-1e5);lb[nv:]=0;lb[:nv][tr==1]=0
    h=highspy.Highs();h.setOptionValue('output_flag',not quiet);lp=highspy.HighsLp();lp.num_col_=z;lp.num_row_=nr;lp.col_cost_=c;lp.col_lower_=lb;lp.col_upper_=np.full(z,1e5);lp.row_lower_=np.array(lo,float);lp.row_upper_=np.array(up,float)
    lp.a_matrix_.format_=highspy.MatrixFormat.kRowwise;lp.a_matrix_.start_=M.indptr;lp.a_matrix_.index_=M.indices;lp.a_matrix_.value_=M.data
    h.passModel(lp);h.setOptionValue('solver','ipm');h.setOptionValue('run_crossover','off');h.setOptionValue('threads',1);h.setOptionValue('time_limit',100.);h.run()
    st=h.modelStatusToString(h.getModelStatus());r=h.getInfo().objective_function_value-(2*n-7)
    if want: return r,st,idx,np.array(h.getSolution().col_value)[:nv],W
    return round(r,4),st,nv,nr
if __name__=='__main__':
    for a in sys.argv[1:]:
        t0=time.time()
        if a[0]=='b': d=int(a[1:]);A=balanced(d-1);q=total(A,A)
        else: k=int(a[1:]);q=total(cat(k),balanced(1))
        n,N,E=q;print(a,n,abs(N.sum()-1)<1e-9,solve(n,N,E),round(time.time()-t0,1),flush=True)
