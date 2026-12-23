"""P+ and the range of the conjecture for all pairs on m blocks, sizes 1 and 2.  usage: pplus.py m ...  (needs g++)"""
import os, subprocess, sys, tempfile
from multiprocessing import Pool
from own import *
def job(l):
    v=list(map(int,l.split())); n,mu,R=v[0],v[1],v[2:]
    r=nonneg(lau(R,8-n),True)
    # direct: [z^k]Delta for k <= (n-3)/3 must be > 0
    D=fmpz_poly([0,2])*fmpz_poly([1,-1])*fmpz_poly(R); ok=all(int(D[k])>0 for k in range(1,(n-3)//3+1))
    return r,ok,n,mu,R
exe=os.path.join(tempfile.mkdtemp(),'pplus')
if __name__=='__main__':
  subprocess.run(['g++','-O2','-fopenmp','-o',exe,os.path.join(os.path.dirname(os.path.abspath(__file__)),'pplus.cpp')],check=True)
  for m in sys.argv[1:]:
    L=subprocess.run([exe,m],capture_output=True,text=True,check=True).stdout.split('\n')[:-1]
    with Pool(4) as p: res=p.map(job,L,chunksize=64)
    bad=[x for x in res if x[0][0] is not True]
    print('m',m,'distinct',len(res),'cases',sum(x[3] for x in res),'not strictly positive:',[(x[0],x[2],x[3],x[4]) for x in bad][:4],len(bad),'conjecture range ok:',all(x[1] for x in res),flush=True)
