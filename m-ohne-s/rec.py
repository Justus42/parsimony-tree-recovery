"""one cherry step, everything about the two smaller problems allowed: python3 rec.py n"""
# is M_n implied by facts on the contraction (i=j) and on the average over x_i != x_j, coupled only through the cherry?
import sys
import numpy as np, scipy.sparse as sp, highspy
from lp import shapes
from lp2 import tree_len,tlen
from tie import dist
def run(r,n,ci,cj,mode,e_obj=True):
    tr=tree_len(r,n);full=(1<<n)-1;t=tlen(tr,full,n);X=np.arange(1<<n)
    base=X[((X&1)==0)&(X!=0)];row=-np.ones(1<<n,int);row[base]=np.arange(len(base));row=row[np.where(X&1,full^X,X)]
    N=len(base);nv=N;R=[];C=[];V=[];nr=0;lo=[];cost={}
    def add(cols,vals):
        nonlocal nr
        k=len(cols[0])
        for c,v in zip(cols,vals):
            g=c>=0;R.append(nr+np.flatnonzero(g));C.append(c[g]);V.append(np.full(g.sum(),float(v)))
        nr+=k
    I,J=1<<ci,1<<cj
    for i in range(n):
        for j in range(i+1,n):
            a,b=1<<i,1<<j;o=[l for l in range(n) if l not in(i,j)][0]
            in1=i in(ci,cj);in2=j in(ci,cj)
            if (in1!=in2) and mode!='all':
                # contracted square: flip both I,J and k
                k=b if in1 else a
                if (in1 and i==cj) or (in2 and j==cj): continue
                o=[l for l in range(n) if l not in(ci,cj) and 1<<l!=k][0]
                bs=X[(X&(I|J|k|(1<<o)))==0];p=(bs|I|J,bs|k,bs,bs|I|J|k)
            else:
                bs=X[(X&(a|b|(1<<o)))==0];p=(bs|a,bs|b,bs,bs|a|b)
            g=t[p[0]]+t[p[1]]==t[p[2]]+t[p[3]]
            add([row[q[g]] for q in p],[1,1,-1,-1])
    # variables W_i(y) for each deletion
    eq=[]
    off=N
    for i in range(n):
        a=1<<i;o=1 if i==0 else 0;ob=1<<o
        ys=X[((X&(a|ob))==0)]
        m=off+np.arange(len(ys));z=(ys==0);m=np.where(z,-1,m);off+=len(ys)
        ti=np.minimum(t[ys],t[ys|a])
        for c in(0,a):
            g=t[ys|c]==ti;add([row[(ys|c)[g]],m[g]],[1,-1])
        g=t[ys]+t[ys|a]==2*ti+1;add([m[g],row[ys[g]],row[(ys|a)[g]]],[2,-1,-1])
        k=~z;R.append(np.full(k.sum(),nr));C.append(m[k]);V.append(np.ones(k.sum()));eq.append(nr);nr+=1
    nv=off
    R.append(np.full(N,nr));C.append(np.arange(N));V.append(np.ones(N));eq.append(nr);nr+=1
    tt=t[base].astype(float)
    R.append(np.full(N,nr));C.append(np.arange(N));V.append(-tt);nr+=1
    M=sp.csr_matrix((np.concatenate(V),(np.concatenate(R),np.concatenate(C))),shape=(nr,nv))
    l=np.zeros(nr);u=np.full(nr,np.inf);u[eq]=0;l[-1]=u[-1]=1
    c=np.zeros(nv);c[:N]=-3*tt*tt
    lb=np.full(nv,-np.inf);lb[:N][t[base]==1]=0
    h=highspy.Highs();h.setOptionValue('output_flag',False)
    lp=highspy.HighsLp();lp.num_col_=nv;lp.num_row_=nr;lp.col_cost_=c;lp.col_lower_=lb;lp.col_upper_=np.full(nv,np.inf);lp.row_lower_=l;lp.row_upper_=u
    lp.a_matrix_.format_=highspy.MatrixFormat.kRowwise;lp.a_matrix_.start_=M.indptr;lp.a_matrix_.index_=M.indices;lp.a_matrix_.value_=M.data
    h.passModel(lp);h.setOptionValue('solver','ipm');h.setOptionValue('run_crossover','off');h.setOptionValue('threads',1);h.run()
    st=h.modelStatusToString(h.getModelStatus())
    return round(h.getInfo().objective_function_value-(2*n-7),4) if st=='Optimal' else st
if __name__=='__main__':
    n=int(sys.argv[1]);S=shapes(n)
    for k in sorted(S,key=lambda k:-k.count('(..)')):
        r=S[k];D=dist(tree_len(r,n),n)
        ch=[(i,j) for i in range(n) for j in range(i+1,n) if D[i,j]==1]
        print(n,k,'all',run(r,n,*ch[0],'all'),'cherry-coupled',[run(r,n,i,j,'x') for i,j in ch],flush=True)
