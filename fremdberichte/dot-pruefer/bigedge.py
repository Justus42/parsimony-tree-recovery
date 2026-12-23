from bigtest import *
from search_edge_flux import measures,alter
import time
R.seed(45723)
for n in [30,33]:
 b=(n+1)//2;best=(None,);tot=0
 for j in range(24):
    if j%6==0:
      T=cater(range(b));S=T
    elif j%6==3:T=tree(range(b));S=T
    for _ in range(1+j%6):S=alter(S)
    M=calc(n,T,S)
    if np.count_nonzero(M-np.diag(np.diag(M)))==0:continue
    for T1,S1,N in [(T,S,M),(S,T,M.T)]:
      rec=measures(N,n);tot+=1
      if best[0] is None or rec[0]<best[0]:
        best=rec;print("BEST",n,str(rec[0]),rec[1:],json.dumps([T1,S1]),flush=True)
      if rec[0]<0:
        json.dump([n,T1,S1,N.tolist(),list(map(str,rec))],open("bigedgecounter.json","w"));sys.exit(0)
 print("END",n,tot,best,flush=True)
