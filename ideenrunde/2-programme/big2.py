"""n = 24, twelve cherries: strengthen the class.  usage: big2.py name loc cuts"""
import sys,time
from big import *
nm,loc,cuts=sys.argv[1],int(sys.argv[2]),int(sys.argv[3])
T,sz=R[nm]; n=sum(sz); k=(n-3)//3; t0=time.time()
r=solve(T,sz,None,k,0,'P',verbose=True,loc=loc,cuts=cuts)
print(nm,'n',n,'k',k,'loc',loc,'cuts',cuts,'min',r,f'{time.time()-t0:.0f}s',flush=True)
