"""I5: pair part (Fourier level 2) of Lambda = sum_x (-3 t^2 + (2n-7) t)(s - t), closed form, any n, exact.
Algebra: s*s = s+2z, s*d = d, d*d = s-2z, unit 1 (a leaf that is missing).  Values of 1, s, d at the end: 1, 2, 0."""
import sys,random,itertools
from holes_lp import adjacency
Z=(1,1,0)                                   # z = 1+e, truncated at e^2
def mul(a,b): return (a[0]*b[0],a[0]*b[1]+a[1]*b[0],a[0]*b[2]+a[1]*b[1]+a[2]*b[0])
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def sc(c,a): return tuple(c*x for x in a)
def coeffs(tree,n):
    """for every pair {i,j}: Taylor coefficients at z=1 of sum_x (-1)^{x_i+x_j} z^{l(x,T)}"""
    adj=adjacency(tree); sub={}
    def even(u,p):                          # product of s over the leaves behind u, = X s + Y
        if (u,p) in sub: return sub[u,p]
        if u<1000: r=((1,0,0),(0,0,0))
        else:
            (X1,Y1),(X2,Y2)=[even(v,u) for v in adj[u] if v!=p]
            r=(add(mul(X1,X2),add(mul(X1,Y2),mul(X2,Y1))),add(sc(2,mul(Z,mul(X1,X2))),mul(Y1,Y2)))
        sub[u,p]=r; return r
    out={}
    for i in range(n):
        # carry c*d along the path from i; hanging subtree (X s + Y) multiplies d by X+Y
        st=[(adj[i][0],i,(1,0,0))]
        while st:
            u,p,c=st.pop()
            if u<1000:
                if u>i: out[i,u]=add(sc(2,c),sc(-2,mul(Z,c)))      # d*d = s-2z  ->  2-2z
                continue
            a,b=[v for v in adj[u] if v!=p]
            for x,y in ((a,b),(b,a)):
                X,Y=even(y,u); st.append((x,u,mul(c,add(X,Y))))
    return out
def level2(T,S,n):
    a=coeffs(T,n);b=coeffs(S,n); r=0
    for k in a:
        f1,f2=a[k][1],2*a[k][2]
        r+=(-3*(f2+f1)+(2*n-7)*f1)*(b[k][1]-a[k][1])
    return r                                # = 2^n * (level-2 part of Lambda)
def balanced(L):
    if len(L)==1: return L[0]
    m=len(L)//2; return (balanced(L[:m]),balanced(L[m:]))
if __name__=='__main__':
    import numpy as np
    sys.argv=[sys.argv[0],'none']; from small_ideas import lens,rnd,nni
    rng=random.Random(5)
    # control against direct summation
    for n in (6,8,10):
        for _ in range(5):
            T=rnd(n,rng);S=rnd(n,rng);t=lens(T,n).astype(np.int64);s=lens(S,n).astype(np.int64); idx=np.arange(1<<n); d=0
            for i,j in itertools.combinations(range(n),2):
                chi=1-2*(((idx>>i)^(idx>>j))&1); d+=int(((-3*t*t+(2*n-7)*t)*chi).sum())*int(((s-t)*chi).sum())
            assert d==level2(T,S,n)
    print('control ok')
    for a in range(4,40):                   # two cherries move together between two balanced halves of size a
        n=2*a+4; A=balanced(list(range(a)));B=balanced(list(range(a,2*a)));c=(2*a,2*a+1);d=(2*a+2,2*a+3)
        T=((A,c),(d,B));S=((A,B),(c,d)); v=level2(T,S,n)
        if v<0 or a%6==0: print('halves',a,'n',n,'level2/4^n',v/4**n,flush=True)
        if v<0: break
