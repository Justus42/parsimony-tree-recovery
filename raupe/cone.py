import os,sys
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','neuer-zugang'))
from certify import *
import highspy
def cat(n):
    t=0
    for i in range(1,n-1): t=(t,i)
    return (t,n-1)
class Cone:
    """symmetric submodular s, s(const)=0, on orbits"""
    def __init__(s,n,tree=None):
        s.S=Shape(tree or cat(n));s.n=n;s.q=s.S.squares();s.t=s.S.t;s.w=s.S.w.astype(float);s.N=[s.w[s.t==j].sum() for j in range(n//2+1)]
        s.single=np.unique([s.S.o[1<<i] for i in range(n)])
    def level(s,j): return np.where(s.t==j,s.w,0)/s.N[j]
    def mini(s,c,eqs=(),les=(),ub=1e4,q=None,solver='ipm',want=False):
        """min c.s  s.t. cone, rows a.s=b, a.s<=b"""
        q=s.q if q is None else q;m=s.S.m;h=highspy.Highs();h.setOptionValue('output_flag',False);h.setOptionValue('solver',solver);h.setOptionValue('threads',1);h.setOptionValue('time_limit',100.)
        z=len(q);f=np.arange(z);A=coo_matrix((np.repeat([1.,1,-1,-1],z),(np.tile(f,4),q.T.ravel())),shape=(z,m)).tocsr()
        from scipy.sparse import vstack,csr_matrix
        rows=[A];lo=[np.full(z,-np.inf)];hi=[np.zeros(z)]
        for a,b in eqs: rows.append(csr_matrix(a));lo.append([b]);hi.append([b])
        for a,b in les: rows.append(csr_matrix(a));lo.append([-np.inf]);hi.append([b])
        A=vstack(rows).tocsc();lp=highspy.HighsLp();lp.num_col_=m;lp.num_row_=A.shape[0];lp.col_cost_=np.asarray(c,float);lp.col_lower_=np.zeros(m)
        u=np.full(m,float(ub));u[s.t==0]=0;lp.col_upper_=u;lp.row_lower_=np.concatenate(lo);lp.row_upper_=np.concatenate(hi)
        lp.a_matrix_.format_=highspy.MatrixFormat.kColwise;lp.a_matrix_.start_=A.indptr;lp.a_matrix_.index_=A.indices;lp.a_matrix_.value_=A.data
        h.passModel(lp);h.run();s.status=h.modelStatusToString(h.getModelStatus());v=h.getInfo().objective_function_value;sol=h.getSolution()
        return (v,np.array(sol.col_value),-np.array(sol.row_dual)) if want else v
