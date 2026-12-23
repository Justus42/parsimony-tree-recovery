from lib import *
import sys
n=int(sys.argv[1]); X=cols(n)
S=alltrees(n); half=2**(n-1)  # x with last leaf + : project needs full, use symmetric
M=np.zeros((len(S),half),np.int8)
Xh=[c[:half] for c in X]
for i,s in enumerate(S): M[i]=fitch(s,Xh)[1]
def ev(w): # w full vector, symmetric; returns E[w W]
    return (M.astype(np.float32)@w[:half].astype(np.float32))
for T in shapes(n):
    t=fitch(T,X)[1].astype(float); 
    f={'E':-t,'M':-3*t*t+(2*n-7)*t}
    for k in range(1,(n-3)//3+1+1): f['k%d%s'%(k,'' if n>=3*k+3 else '!')]=(t==k).astype(float)
    # with (1+2z)^a at boundary for larger k
    from math import comb
    for k in range(1,n//2+2):
        a=max(0,-(-(3*k+3-n)//2))
        if a>0: f['k%da%d'%(k,a)]=sum(comb(a,j)*2**j*(t==k-j) for j in range(a+1)).astype(float)
    cl=clusters(T); g={}
    for name,w in f.items():
        for C in cl:
            if 2<=len(C): 
                p=project(w,C,n); g[name,C]=ev(p)-p[:half]@t[:half]
    allset=frozenset(range(n))
    print(T,flush=True)
    for name in f:
        mn={}; rat=9e9; sup=9e9
        for C,sub in cl.items():
            if len(C)<2: continue
            v=g[name,C]; mn[len(C)]=min(mn.get(len(C),9e9),v.min())
            d=sum((g.get((name,frozenset(leaves(c))),0*v) for c in sub),0*v)
            pos=d>1e-3
            if pos.any(): rat=min(rat,(v[pos]/d[pos]).min())
        print('  ',name,'neg clusters:',{c:round(float(m),4) for c,m in mn.items() if m<-1e-2} or 'none','min ratio node',round(float(rat),4))
