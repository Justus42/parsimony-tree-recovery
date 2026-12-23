"""sparsest (weighted L1) table for a set of shapes, statistics R with aggregation; tangent cone only"""
import sys,numpy as np,scipy.sparse as sp,highspy
from tan import *
from families import AG,shp
def build(shapes,k,R,agg):
    n=shapes[0].n;L=n//2+1;nv=0;I=[];J=[];X=[];ob=[];ee=[]
    for s in shapes:
        hs=[(D,sp.csr_matrix(s.hist(D)).tocoo()) for D in R]
        for wi in (0,1):
            a=s.E[:,0];b=s.E[:,1];dn=s.T[b]==s.T[a]-1;u=(s.T<s.W);d=(s.T>1)
            while True:
                u2=u.copy();u2[a[dn&~u[b]]]=False;d2=d.copy();d2[b[dn&~d[a]]]=False
                if (u2==u).all() and (d2==d).all(): break
                u,d=u2,d2
            iu=np.full(s.N,-1);iu[u]=nv+np.arange(u.sum());nv+=u.sum();id_=np.full(s.N,-1);id_[d]=nv+np.arange(d.sum());nv+=d.sum()
            e1=dn&u[a];e2=dn&d[b];ee+= [np.column_stack([iu[a[e1]],iu[b[e1]]]),np.column_stack([id_[b[e2]],id_[a[e2]]])]
            for D,h in hs:
                ri,ci,cn=h.row,h.col,h.data;x,wx=ci//L,ci%L;wy=s.W[ri];t=s.T[ri];cn=cn*s.size[ri]
                for sg,ix in ((1,iu),(-1,id_)):
                    m=ix[ri]>=0
                    for bb,q in ((t+sg,1),(t,-1)):
                        key=agg(D,x[m],bb[m],wx[m],wy[m],k,L) if wi==0 else agg(D,bb[m],x[m],wy[m],wx[m],k,L)
                        I.append(key);J.append(ix[ri][m]);X.append((q if wi==0 else -q)*cn[m])
            if wi==0: ob.append((s,iu,id_))
    I=np.concatenate(I);u,I=np.unique(I,return_inverse=True);S=sp.coo_matrix((np.concatenate(X).astype(float),(I,np.concatenate(J))),shape=(len(u),nv)).tocsr();S.eliminate_zeros()
    E=np.zeros(nv);c=np.zeros(nv)
    for s,iu,id_ in ob:
        r=(s.T==k)&(iu>=0);E[iu[r]]=s.size[r];r=(s.T==k)&(id_>=0);E[id_[r]]=-s.size[r].astype(float);r=(s.T==k-1)&(iu>=0);c[iu[r]]=s.size[r]
    e=np.unique(np.vstack(ee),axis=0);m=len(e);U=sp.coo_matrix((np.r_[np.ones(m),-np.ones(m)],(np.r_[np.arange(m)]*1 if 0 else np.r_[np.arange(m),np.arange(m)],np.r_[e[:,0],e[:,1]])),shape=(m,nv)).tocsr()
    return S,u,E,c,U,L
def dec(key,L): D,k2=divmod(int(key),L**4);a,k2=divmod(k2,L**3);b,k2=divmod(k2,L**2);x,y=divmod(k2,L);return D,a,b,x,y
def sparse(S,E,c,U,eps,wt):
    inf=highspy.kHighsInf;M=sp.vstack([U,S]).tocsc();h=highspy.Highs();h.setOptionValue('output_flag',False);h.setOptionValue('solver','ipm');h.setOptionValue('threads',1)
    lp=highspy.HighsLp();lp.num_col_=M.shape[1];lp.num_row_=M.shape[0];lp.col_cost_=E-eps*c;lp.col_lower_=np.zeros(M.shape[1]);lp.col_upper_=np.full(M.shape[1],inf)
    lp.row_lower_=np.r_[np.full(U.shape[0],-inf),-wt];lp.row_upper_=np.r_[np.zeros(U.shape[0]),wt];lp.a_matrix_.format_=highspy.MatrixFormat.kColwise;lp.a_matrix_.start_=M.indptr;lp.a_matrix_.index_=M.indices;lp.a_matrix_.value_=M.data
    h.passModel(lp);h.run();return h.modelStatusToString(h.getModelStatus()),h.getInfo().objective_function_value,np.array(h.getSolution().row_dual)[U.shape[0]:]
def cd(D,a,b,x,y,k,L):
    c=lambda v:np.clip(v,k-2,k+1);return D*L**4+c(a)*L**3+c(b)*L**2+(x*(D==0))*L+(y-x+3)*(D>0)
AG['cd']=cd
if __name__=='__main__':
    sh=[shp(a) for a in sys.argv[1].split(',')];k=sh[0][1];R=eval(sys.argv[2]);agg=AG[sys.argv[3]] or ident;eps=float(sys.argv[4])
    S,u,E,c,U,L=build([s for s,_ in sh],k,R,agg);st,v,y=sparse(S,E,c,U,eps,np.ones(len(u)));print(st,'L1',-v,'nonzero',(abs(y)>1e-7).sum(),'of',len(y))
    for q,z in zip(u,y):
        if abs(z)>1e-7: D,a,b,x,w=dec(q,L);print('D%d a=k%+d b=k%+d %s  %.5f'%(D,a-k,b-k,'w=%d'%x if D==0 and sys.argv[3]=='cd' else 'dw=%+d'%(w-3) if sys.argv[3] in('cd','dwonly') else 'wx=%d wy=%d'%(x,w),z))
