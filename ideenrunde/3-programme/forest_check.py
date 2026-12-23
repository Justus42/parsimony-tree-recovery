"""Exact recount of the V5 counterexample (n=9, k=2), independent of small2.py: plain recursion over all 512 colourings."""
from fractions import Fraction as F
from itertools import product
T=(((((((0,1),(2,6)),(3,7)),4),5),8)); forest=[((4,5),8),(0,1),(2,6),(3,7)]
def l(t,x):
    def f(u):
        if not isinstance(u,tuple): return {x[u]},0
        (a,p),(b,q)=f(u[0]),f(u[1]); return (a&b,p+q) if a&b else (a|b,p+q+1)
    return f(t)[1]
r=[(l(T,x),sum(l(c,x) for c in forest)) for x in product((0,1),repeat=9)]
k=2; mu=F(sum(a for a,_ in r),512); mF=F(sum(b for _,b in r),512); A=[b for a,b in r if a==k]
print('mean T',mu,'mean forest',mF,'|A_2|',len(A),'sum forest',sum(A),'value',sum(A)-mF*len(A)+(mu-k)*len(A))
