"""For the wandering cherry: smallest exponent e with F_K/[w^K]u^e never rising for K < Kmax (bisection over integers), and where it binds."""
from vlib import *
def need(f,K):                   # smallest integer e >= 1 with b_{K+1}/b_K >= f_{K+1}/f_K
    q=f[K+1]/f[K]; lo,hi=0,1
    while g(K+1,hi)/g(K,hi)<q: hi*=2
    while hi-lo>1:
        m=(lo+hi)//2
        if g(K+1,m)/g(K,m)>=q: hi=m
        else: lo=m
    return hi
if __name__=="__main__":
    for n in (12,16,20,24,30,40,60,90,130):
        T,S,o=cherry(n); r=rlist(delta(T,S,o)); f=F(r,n,40); e=[need(f,K) for K in range(40)]; m=max(e); print(n,"needed e",m,"at K",e.index(m),"e/n %.2f e/n^2 %.3f"%(m/n,m/n**2),"by K:",e[:8],"M",Q(M(r,n),sum(r)),"r1=(n-4)(n-6)",r[1:2]==[(n-4)*(n-6)],flush=True)
