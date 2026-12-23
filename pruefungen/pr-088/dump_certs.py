# Runs the author's search and stores its proposals (untrusted): one JSON line per certificate.
import sys, json, os
from own import VT, CERTS
sys.path.insert(0, VT)
import certify as ce
LAST=[None]; _v=ce.verify
def v(row,d,hyps,target,n0,m):
    r=_v(row,d,hyps,target,n0,m)
    LAST[0]=[[sorted(F[0].items()),F[1]] for F in m] if r[0] else None
    return r
ce.verify=v
import prove_path as A, prove_tree as B
from model import add,matmul
from fractions import Fraction
from multiprocessing import Pool
def run(j):
    tag,M,d,hyps,t,n0=j
    row=[add(M[2][i],M[3][i]) for i in range(5)] if t[0]=='q+a' else M[ce.LETTER[t[0]]]
    ok=ce.certify(row,d,hyps,t,n0)[0]
    return json.dumps(dict(tag=tag,d=d,hyps=hyps,target=t,n0=n0,m=LAST[0] if ok else None))
S=A.STEPS; P=A.TARGET_P; J=[]
for n,M,d in S:
    J+=[(['ball',n],M,d,A.BALL,t,5) for t in A.BALL]
    J.append((['P',n],M,d,A.BALL,P,5))
    small=[h[:4]+(B.math.ceil(h[4]*B.LAMBDA),) for h in A.BALL]
    J.append((['P5',n],M,d,small,P,5))
bad=['gap(2, 2)','gap(2, 3)','gap(2, 2, 2)','B11gap(2, 2)','A22gap(2, 2)','B22gap(2, 2)','N111gap(2, 2)','N112gap(2, 2)']
D={n:(M,d) for n,M,d in S}
for b in bad:
    for n,M,d in S: J.append((['P2',n,b],matmul(D[b][0],M),d+D[b][1],A.BALL,P,5))
def words(ls,name,hyps,ts,n0):
    for l in ls:
        for w in B.multisets((1,2,3),l):
            for t in ts: J.append(([name]+list(w),B.word(w),sum(w),hyps,t,n0))
words((7,),'g7',A.BALL,B.scaled(B.RHO7),5)
words((8,9),'g89',A.BALL,B.scaled(B.RHO),5)
for nm,c,W in (('branch',(78,491,666),3),('big',(86,639,770),5)):
    words((9,),nm,[(x,g,'X',W,k) for x,k in zip('qab',c) for g in (1,-1)],B.scaled(B.MU),10)
if __name__=='__main__':
    with Pool() as p, open(CERTS,'w') as f:
        for l in p.imap(run,J,chunksize=4): f.write(l+'\n')
    print(len(J))
