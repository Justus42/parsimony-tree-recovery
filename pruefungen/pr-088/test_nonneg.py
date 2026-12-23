import random
from own import *
# coefficients of u^e by an independent route: Newton/recursion on the series u with u^2 = 1 + 2 w u^3
N=60
def smul(a,b):
    r=[0]*N
    for i,x in enumerate(a):
        if x:
            for j in range(N-i): r[i+j]+=x*b[j]
    return r
from fractions import Fraction as Q
u=[Q(1)]+[Q(0)]*(N-1)
for k in range(1,N):       # u_k from u^2 = 1+2 w u^3
    c=[u[i] for i in range(k)]
    cube=sum(c[i]*c[j]*c[k-1-i-j] for i in range(k) for j in range(k-i))
    u[k]=(2*cube-sum(u[i]*u[k-i] for i in range(1,k)))/2
inv=[Q(1)]+[Q(0)]*(N-1)
for k in range(1,N): inv[k]=-sum(u[i]*inv[k-i] for i in range(1,k+1))
P={0:[Q(1)]+[Q(0)]*(N-1)}
for e in range(1,13): P[e]=smul(P[e-1],u); P[-e]=smul(P[1-e],inv)
f=1
for k in range(N):
    if k: f*=k
    for e in P: assert P[e][k]*f==coef(e,k),(e,k)
print('Lagrange formula ok, e=-12..12, k<',N)
import sys
sys.path.insert(0, VT)
import nonneg as his
random.seed(5); st={}
for it in range(4000):
    lo=random.randint(-14,3); L=random.randint(1,10)
    c={lo+i:random.randint(-9,9) for i in range(L)}
    if it%2:   # borderline: force sum near zero at sqrt 3 / multiply by (u-1)
        c2={}
        for e,x in c.items(): c2[e+1]=c2.get(e+1,0)+x; c2[e]=c2.get(e,0)-x
        c=c2
    c={e:x for e,x in c.items() if x}
    if not c: continue
    strict=random.random()<.5
    v=min(c); F=(fmpq_poly([c.get(v+i,0) for i in range(max(c)-v+1)]),v)
    r=nonneg(F,strict); h=his.prove(c,strict=strict)
    truth=all(sum(x*coef(e,k) for e,x in c.items())>=(1 if strict else 0) for k in range(500))
    if r[0] is not None: assert (r[0]==truth) or (r[0] is False and r[1]>=500),(c,r)
    if h is not None: assert truth,(c,h)
    key=(r[0],h is not None); st[key]=st.get(key,0)+1
print('(own verdict, his proof):',st)
