from pilot import *
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction
from itertools import combinations_with_replacement
from functools import lru_cache
import sys
# polynomials via Laurent tuples ((degree, coeff),...)
def poly(d):return tuple(sorted((i,x) for i,x in d.items() if x))
def add(A,B):
 d=dict(A)
 for i,x in B:d[i]=d.get(i,0)+x
 return poly(d)
def mul(A,B):
 d={}
 for i,x in A:
  for j,y in B:d[i+j]=d.get(i+j,0)+x*y
 return poly(d)
def scale(A,c):return tuple((i,c*x) for i,x in A if c*x)
@lru_cache(None)
def powerZ(j):
 if j==0:return ((0,Fraction(1)),)
 return mul(powerZ(j-1),((0,Fraction(-1,2)),(2,Fraction(1,2))))
def vadd(A,B):return tuple(add(a,b) for a,b in zip(A,B))
def vmul(A,P):return tuple(mul(a,P) for a in A)
@lru_cache(None)
def vector(t):
 if t=='e':return ((),(),(),(),((2,1),))
 n=nleaf(t);W=n+4
 Q,_=compute(t,W)
 out=[]
 for k in [0,1,2,6,8]:
  s=()
  for j in range(n//2+1):
   if c:=coef(Q[k],j,W):s=add(s,scale(powerZ(j),c))
  out.append(tuple((i+2-n,x) for i,x in s))
 return tuple(out)
def key(V):return {(a,i):float(x) for a,p in enumerate(V) for i,x in p}
def exactkey(V):return {(a,i):x for a,p in enumerate(V) for i,x in p}
def minmax(V):
 return min(i for p in V for i,x in p),max(i for p in V for i,x in p)
# positive Laurent multipliers: monomials u^j, w^k, (1-u^-1)^b, u^j(etc).
@lru_cache(None)
def multipliers(lo,hi):
 out=set()
 for j in range(0,9):
  for a in range(0,5):
   for b in range(0,4):
    p=((j,Fraction(1)),)
    for _ in range(a):p=mul(p,((-3,Fraction(-1,2)),(-1,Fraction(1,2))))
    for _ in range(b):p=mul(p,((-1,Fraction(-1)),(0,Fraction(1))))
    if p[0][0]>=lo and p[-1][0]<=hi:out.add(p)
 return tuple(sorted(out))
def solve(gs,t):
 V=vector(t);lo,hi=minmax(V);D=exactkey(V)
 cols=[];keys=[]; allkeys=set(D)
 for i,g in enumerate(gs):
  gv=vector(g);a,b=minmax(gv)
  # no extension of target range; sufficient strategy only
  for p in multipliers(lo-a,hi-b):
   col=exactkey(vmul(gv,p));cols.append(col);keys.append((i,p));allkeys.update(col)
 if not cols:return None
 allkeys=sorted(allkeys)
 A=np.array([[float(c.get(k,0)) for c in cols] for k in allkeys])
 y=np.array([float(D.get(k,0)) for k in allkeys])
 r=linprog(np.ones(len(cols)),A_eq=A,b_eq=y,bounds=(0,None),method='highs')
 if not r.success:return None
 nz=[i for i,v in enumerate(r.x) if v>1e-8];c=[Fraction(float(r.x[i])).limit_denominator(10000) for i in nz]
 if all(sum(cols[i].get(k,0)*x for i,x in zip(nz,c))==D.get(k,0) for k in allkeys):
  return [(keys[i],x) for i,x in zip(nz,c)]
 return None
if __name__=='__main__':
 gs=['e','l',('l','l'),'s'];done={};maxsize=22
 for step in range(50):
  print('step',step,'size',len(gs),flush=True)
  fail=[]
  for i,j in combinations_with_replacement(range(len(gs)),2):
   if 'e' in (gs[i],gs[j]):continue
   if (i,j) in done:continue
   t=gs[i],gs[j]
   v=vector(t)
   eq=next((k for k,g in enumerate(gs) if vector(g)==v),None)
   if eq is not None:done[i,j]='eq';continue
   res=solve(gs,t)
   if res is None:fail.append((nleaf(t),i,j,t))
   else:done[i,j]=res
  print('fail',len(fail),'done',len(done),flush=True)
  if not fail:
   print('CLOSED',gs,flush=True);break
  fail.sort(key=lambda r:r[:3])
  n,i,j,t=fail[0]
  print('add',n,t,flush=True)
  if len(gs)>=maxsize or n>20:break
  gs.append(t)
