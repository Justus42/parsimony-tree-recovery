"""Exact check of dense.cpp in integers.  C is a rooted place with three cherries (one neighbour swap) and a further cherry above it.
P = ((C,2),C) with 18 leaves is doubled m times, x -> (x,x), and the last two copies are closed by an edge.
M' = (3R'(1) - (n-8)R(1))/R(1) = 3(<m>-(2n-7)/6) - <W^3>/(2<W^2>); here only sums of t^i and t^i W (i <= 2) over all colourings are needed:
R(1) = -sum t W, R'(1) = -(sum t(t-1) W)/2, both up to the common factor 1/2 of Delta = 2z(1-z)R, minus the shift of the factor z."""
import sys
from fractions import Fraction as Q
from vlib import delta, rlist
def mul(a,b): return (a[0]*b[0], a[1]*b[0]+a[0]*b[1], a[2]*b[0]+2*a[1]*b[1]+a[0]*b[2], a[3]*b[0]+a[0]*b[3],
                      a[4]*b[0]+a[3]*b[1]+a[1]*b[3]+a[0]*b[4], a[5]*b[0]+2*a[4]*b[1]+a[3]*b[2]+a[2]*b[3]+2*a[1]*b[4]+a[0]*b[5])
def shift(a,c,d):                # t += c, W += d ; entries: 1, t, t^2, W, tW, t^2 W
    if c: a=(a[0],a[1]+a[0],a[2]+2*a[1]+a[0],a[3],a[4]+a[3],a[5]+2*a[4]+a[3])
    return a if d==0 else (a[0],a[1],a[2],a[3]+d*a[0],a[4]+d*a[1],a[5]+d*a[2])
def pairs(A,B):
    for (t1,s1),a in A.items():
        for (t2,s2),b in B.items():
            t,s=t1&t2,s1&s2; ct,cs=int(not t),int(not s); yield (t or 3,s or 3),shift(mul(a,b),ct,cs-ct)
def join(A,B):
    r={}
    for k,v in pairs(A,B): r[k]=tuple(x+y for x,y in zip(r.get(k,(0,)*6),v))
    return r
def close(A,B):
    z=(0,)*6
    for k,v in pairs(A,B): z=tuple(x+y for x,y in zip(z,v))
    return z
leaf={(1,1):(1,0,0,0,0,0),(2,2):(1,0,0,0,0,0)}; ch=join(leaf,leaf)
def swap():                      # T: ((a,b),c), S: ((a,c),b) with cherries a, b, c; messages enumerated together
    r={}
    for (a,_),x in ch.items():
        for (b,_),y in ch.items():
            for (c,_),z in ch.items():
                p,q=a&b,a&c; ct,cs=int(not p),int(not q); p,q=p or 3,q or 3; t,s=p&c,q&b; ct+=int(not t); cs+=int(not s); k=(t or 3,s or 3)
                r[k]=tuple(u+v for u,v in zip(r.get(k,(0,)*6),shift1(mul(mul(x,y),z),ct,cs-ct)))
    return r
def shift1(a,c,d):
    for _ in range(c): a=shift(a,1,0)
    return shift(a,0,d)
def mprime(z,n):                 # Delta = 2z(1-z)R: Delta'(1) = -2R(1), Delta''(1) = -4R(1) - 4R'(1)
    assert z[3]==0; R=Q(-z[4],2); R1=Q(-(z[5]-z[4]),4)-R; return (3*R1-(n-8)*R)/R
def tup(i):                      # the same place as nested tuples, leaves from i on
    N=lambda i:((((i,i+1),(i+2,i+3)),(i+4,i+5)),(((i,i+1),(i+4,i+5)),(i+2,i+3)))
    a,b=N(i),N(i+10); c,d=(i+6,i+7),(i+8,i+9); e=(i+16,i+17)
    return tuple((((a[j],c),d),(b[j],e)) for j in (0,1))
if __name__=="__main__":
    C=join(swap(),ch); P=join(join(C,ch),C); n=18; x=P
    T=(tup(0)[0],tup(18)[0]); S=(tup(0)[1],tup(18)[1]); r=rlist(delta(T,S,list(range(36)))); m=Q(sum((3*j+8-36)*v for j,v in enumerate(r)),sum(r))
    print("n=36 full count of R:",m,float(m)); assert m==mprime(close(P,P),36)
    for i in range(int(sys.argv[1]) if len(sys.argv)>1 else 13):
        v=mprime(close(x,x),2*n); e=v/3; print("n=%d M'=%.7f excess M'/3=%.7f"%(2*n,float(v),float(e)),"below 0.2013" if e<Q(2013,10000) else "",flush=True); x=join(x,x); n*=2
