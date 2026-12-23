from repeat import *
from test import R,cater
R.seed(18324)
for b in (8,10,12,16):
 best=None
 for j in range(20):
  labels=list(range(b));R.shuffle(labels)
  T=cater(range(b)) if j%2==0 else tree(range(b));S=cater(labels) if j%2==0 else tree(labels)
  M=calc(T,S,b,1)
  var=sum((i-j)**2*v for i,row in enumerate(M) for j,v in enumerate(row))
  if best is None or var>best[0]:best=(var,T,S)
 print("core",b,best,flush=True)
 _,T,S=best
 for r in (4,8,12,16,24,32,48):
  n=b*r;st=time.time(); M=calc(T,S,b,r,True);K=test(M,n)
  print("repeat",b,r,"n",n,"ratio",float(K[4]),"mean",float(K[5]),float(K[6]),"time",round(time.time()-st,2),flush=True)
  if min(K[1:3])<0:
   print("COUNTEREXAMPLE",json.dumps([T,S,b,r,True,K[:4]]),flush=True)
   json.dump([T,S,b,r,True,M,list(map(str,K))],open("repeat-search-counter.json","w"));sys.exit(0)
