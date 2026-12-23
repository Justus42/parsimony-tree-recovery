"""Exact checks of the statements proved in BERICHT.md."""
import itertools
from fractions import Fraction as Q
from vlib import *
from sankoff import D_sankoff
def cubic():                     # F_0, F_1, F_2 of the wandering cherry, polynomial for all n
    val={}
    for n in range(9,251):
        T,S,o=cherry(n); r=rlist(delta(T,S,o)); val[n]=F(r,n,2); assert val[n][0]==n-4 and val[n][1]==2*(n-4) and 2*sum(r)<=M(r,n)<=Q(20,9)*sum(r)
    pts=[(n,val[n][2]) for n in (10,11,12,13)]
    def lag(x):
        t=Q(0)
        for n,v in pts:
            p=Q(v)
            for m,_ in pts:
                if m!=n: p*=Q(x-m,n-m)
            t+=p
        return t
    assert all(lag(n)==v[2] for n,v in val.items()); d=lag(0); c=[lag(i) for i in range(4)]
    a3=(c[3]-3*c[2]+3*c[1]-c[0])/6; a2=(c[2]-2*c[1]+c[0])/2-3*a3; a1=c[1]-c[0]-a2-a3
    print("F_0 = n-4, F_1 = 2(n-4), F_2 =",a3,"n^3 +",a2,"n^2 +",a1,"n +",d,"for 9 <= n <= 250; 2 <= M' <= 20/9 throughout"); return lag
def X(d,_c={1:[1],2:[1]}):
    if d not in _c:
        a,b=X(d-1),X(d-2); c=[0]*max(len(a),len(b)+1)
        for i,x in enumerate(a): c[i]+=x
        for i,x in enumerate(b): c[i+1]+=2*x
        _c[d]=c
    return _c[d]
def c(d): return Q(2,3)-Q((-1)**d*d,2**d-(-1)**d)
def interchange():
    for d in range(1,301): assert 2-d+3*Q(sum(i*x for i,x in enumerate(X(d))),sum(X(d)))==c(d)
    k=0; cat=lambda l: l[0] if len(l)==1 else (cat(l[:-1]),l[-1])
    for d in itertools.product(range(1,6),repeat=4):
        n=sum(d)
        if n>12: continue
        it=iter(range(n)); a,b_,c_,e=[cat([next(it) for _ in range(q)]) for q in d]; r=rlist(delta(((a,b_),(c_,e)),((a,c_),(b_,e)),list(range(n)))); assert Q(M(r,n),sum(r))==sum(map(c,d)); k+=1
    print("c(d) formula for d <= 300, M' = sum of c(d_i) for",k,"neighbour interchanges; c =",[str(c(d)) for d in range(1,9)])
def tightest():
    T,S=(9,((((6,2),(((5,1),7),0)),(3,4)),8)),(9,(8,(((0,((1,5),7)),(3,4)),(2,6)))); D=D_sankoff(T,S,10); r=rlist([Q(x).numerator for x in D]); print("n = 10: R =",r,"M' =",Q(M(r,10),sum(r)),"(Sankoff)"); assert Q(M(r,10),sum(r))==Q(2,5)
def cumulants():                 # independent random trees: M' -> 17/6 + (3/2) k3/k2 with k_i from log rho(e^t), rho = (1+sqrt(1+8z))/2
    import math
    f=lambda t: math.log((1+math.sqrt(1+8*math.exp(t)))/2); h=1e-3; k2=(f(h)-2*f(0)+f(-h))/h**2; h=1e-2; k3=(f(2*h)-2*f(h)+2*f(-h)-f(-2*h))/(2*h**3)
    print("k2 = %.6f (2/27 = %.6f), k3 = %.5f (-2/81 = %.5f), 17/6 + 1.5 k3/k2 = %.4f"%(k2,2/27,k3,-2/81,17/6+1.5*k3/k2))
if __name__=="__main__": 
    lag=cubic(); print("V fails at K = 1 for n =",[n for n in range(9,31) if lag(n)>(n-4)*(n+2)],"...; exponent 2n for n =",[n for n in range(9,40) if lag(n)>(n-4)*(2*n+4)],"..."); interchange(); tightest(); cumulants()
