from test import *
from search_flux import measures,swap
import subprocess,sys,time
def edges(t,b):
    I=[]
    def f(t):
        if isinstance(t,int):return t
        a,c=map(f,t);I.append((a,c));return b+len(I)-1
    assert f(t)==2*b-2
    return I
def calc(n,T,S):
    b=(n+1)//2
    inp=str(n)+"\n"+"\n".join(f"{u} {v}" for u,v in edges(T,b)+edges(S,b))
    a=subprocess.check_output(["./big"],input=inp.encode()).decode()
    M=np.array([[int(s) for s in l.split()] for l in a.splitlines()],dtype=np.int64)
    assert M.sum()==2**n and np.array_equal(M.sum(axis=0),M.sum(axis=1));return M
if __name__=="__main__":
 R.seed(330023)
 for n in [10,12,15,18,21,24,27,30,32,33]:
    b=(n+1)//2
    for j in range(3):
     T=tree(range(b)) if j!=1 else cater(range(b))
     S=tree(range(b)) if j==0 else (cater(list(reversed(range(b)))) if j==1 else swap(T,0,b-1))
     if j==1:
        labels=list(range(b));R.shuffle(labels);S=cater(labels)
     start=time.time(); M=calc(n,T,S)
     if n<=18:
      B=tuple((2*i,2*i+1) if 2*i+1<n else 2*i for i in range(b))
      assert np.array_equal(M,joint(T,S,B))
     if np.count_nonzero(M-np.diag(np.diag(M)))==0:print(n,j,"identical",flush=True);continue
     rec=measures(M,n)
     edge=(n-3)//3; print(n,j,str(rec[0]),rec[1:], "edge",edge, "time", round(time.time()-start,2),json.dumps([T,S]),flush=True)
     if rec[0]<0:
      json.dump([n,T,S,M.tolist(),list(map(str,rec))],open("bigcounter.json","w"));sys.exit(0)
