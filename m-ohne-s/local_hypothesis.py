"""induction hypothesis M for smaller trees plus submodular squares of close leaf pairs only: python3 local_hypothesis.py n"""
import sys,time,itertools
import numpy as np, scipy.sparse as sp, highspy
from lp import shapes
from lp2 import tree_len,tlen
from tie import dist
def pc(a): return bin(a).count('1')
def run(r,n,dels,pairs,lowpairs=False,hyp=True,exq=0.0,Dhyp=True,quiet=True,nob=False,want=False):
    """dels: list of leaf-sets (masks) removed; pairs(i,j,D)->bool for submodular squares on the top level"""
    tr=tree_len(r,n);full=(1<<n)-1;D=dist(tr,n)
    sets=[full]+[full&~d for d in dels];X=np.arange(1<<n)
    off=0;T={};maps={}
    for A in sets:
        t=tlen(tr,A,n);T[A]=t;low=A&-A
        ok=((X&~A)==0)&((X&low)==0)&(X!=0)
        m=-np.ones(1<<n,int);m[ok]=off+np.arange(ok.sum());off+=ok.sum()
        y=X&A;y=np.where(y&low,A^y,y);maps[A]=m[y]
    nv=off;R=[];C=[];V=[];nr=0;eq=[];lab=[]
    def add(cols,vals,l):
        nonlocal nr
        k=len(cols[0])
        for c,v in zip(cols,vals):
            g=c>=0;R.append(nr+np.flatnonzero(g));C.append(c[g]);V.append(np.full(g.sum(),float(v)))
        nr+=k;lab.append((l,k))
    def single(sel,m,vals,l,e=False):
        nonlocal nr
        R.append(np.full(len(sel),nr));C.append(m[sel]);V.append(np.asarray(vals,float));
        if e: eq.append(nr)
        nr+=1;lab.append((l,1))
    lb=np.full(nv,-np.inf)
    for A in sets:
        t=T[A];m=maps[A];low=A&-A;a=pc(A)
        base=X[((X&~A)==0)&((X&low)==0)&(X!=0)];ts=t[base].astype(float)
        lb[m[base[t[base]==1]]]=0
        single(base,m,np.ones(len(base)),('mean',A),True)
        if A!=full:
            if Dhyp: single(base,m,-ts,('D',A))
            if hyp and a>=5: single(base,m,-3*ts*ts+(2*a-7+exq)*ts,('M',A))
        L=[i for i in range(n) if A>>i&1]
        for u in range(len(L)):
            for v in range(u+1,len(L)):
                if A!=full and not lowpairs: continue
                if not pairs(L[u],L[v],D): continue
                i,j=1<<L[u],1<<L[v];o=[l for l in L if l not in (L[u],L[v])]
                bs=X[((X&~A)==0)&((X&(i|j))==0)&((X&(1<<o[0]))==0)]
                bs=bs[t[bs|i]+t[bs|j]==t[bs]+t[bs|i|j]]
                add([m[bs|i],m[bs|j],m[bs],m[bs|i|j]],[1,1,-1,-1],('sq',A,L[u],L[v]))
        for B in sets:
            d=A&~B
            if B!=A and (B&~A)==0 and pc(d)==1:
                bs=X[((X&~B)==0)&((X&(B&-B))==0)];tb=T[B][bs]
                for e in (0,d):
                    q=bs[t[bs|e]==tb];add([m[q|e],maps[B][q]],[1,-1],('ln',A,B))
                q=bs[t[bs]+t[bs|d]==2*tb+1];add([maps[B][q],m[q],m[q|d]],[2,-1,-1],('l2',A,B))
    base=X[(X&1)==0];base=base[base>0];tt=T[full][base].astype(float)
    single(base,maps[full],-tt,('norm',),True)
    M=sp.csr_matrix((np.concatenate(V),(np.concatenate(R),np.concatenate(C))),shape=(nr,nv))
    lo=np.zeros(nr);up=np.full(nr,np.inf);up[eq]=0;lo[-1]=up[-1]=1
    c=np.zeros(nv);c[maps[full][base]]=-3*tt*tt
    h=highspy.Highs();h.setOptionValue('output_flag',False)
    lp=highspy.HighsLp();lp.num_col_=nv;lp.num_row_=nr;lp.col_cost_=c;lp.col_lower_=lb;lp.col_upper_=np.full(nv,np.inf);lp.row_lower_=lo;lp.row_upper_=up
    lp.a_matrix_.format_=highspy.MatrixFormat.kRowwise;lp.a_matrix_.start_=M.indptr;lp.a_matrix_.index_=M.indices;lp.a_matrix_.value_=M.data
    h.passModel(lp);h.setOptionValue('solver','ipm')
    if not want: h.setOptionValue('run_crossover','off')
    h.setOptionValue('threads',1);h.run()
    st=h.modelStatusToString(h.getModelStatus())
    val=h.getInfo().objective_function_value-(2*n-7) if st=='Optimal' else None
    if want: return val,st,lab,np.array(h.getSolution().row_dual),np.array(h.getSolution().col_dual),T,maps
    return val,st,nv,nr
if __name__=='__main__':
    n=int(sys.argv[1]);S=shapes(n);ks=sorted(S,key=lambda k:-k.count('(..)'))
    one=[1<<i for i in range(n)];two=[(1<<i)|(1<<j) for i in range(n) for j in range(i)]
    for k in ks:
        r=S[k];D=dist(tree_len(r,n),n);ch=[(1<<i)|(1<<j) for i in range(n) for j in range(i) if D[i,j]==1]
        out=[]
        for name,dels,pf in [('1,d<=1',one,lambda i,j,D:D[i,j]<=1),('1,d<=2',one,lambda i,j,D:D[i,j]<=2),('1,d<=3',one,lambda i,j,D:D[i,j]<=3),
                             ('1+ch,d<=1',one+ch,lambda i,j,D:D[i,j]<=1),('1+2,d<=1',one+two,lambda i,j,D:D[i,j]<=1),('1+2,d<=2',one+two,lambda i,j,D:D[i,j]<=2)]:
            v=run(r,n,dels,pf);out.append((name,None if v[0] is None else round(v[0],3)))
        print(n,k,out,flush=True)
