from pilot import *
from fractions import Fraction
from math import comb
# independent label expansion; brute on small trees, separate from joint-polynomial recurrence
def graphs(sc):
 g={};leaf={};n=0
 def add():
  v=len(g);g[v]=[];return v
 def edge(a,b):
  g[a].append(b);g[b].append(a)
 def walk(t):
  nonlocal n
  v=add()
  if isinstance(t,str):leaf[v]=t
  else:
   edge(v,walk(t[0]));edge(v,walk(t[1]))
  return v
 r=walk(sc)
 a,b=g[r];g[a].remove(r);g[b].remove(r);del g[r];edge(a,b)
 return g,leaf
def orient(g,L,v,p=-1,Ltypes=None):
 if v in L:return L[v] if Ltypes is None else Ltypes[v]
 ch=[orient(g,L,a,v,Ltypes) for a in g[v] if a!=p]
 assert len(ch)==2
 return tuple(ch)
def expand(t,other=False):
 i=0
 def f(t):
  nonlocal i
  if isinstance(t,str):
   if t=='l':i+=1;return i-1
   a,b,c=i,i+1,i+2;i+=3
   return ((a,c),b) if other and t=='s' else ((a,b),c)
  return f(t[0]),f(t[1])
 return f(t),i
def fitch(t,bits):
 if isinstance(t,int):return 1+((bits>>t)&1),0
 a,i=fitch(t[0],bits);b,j=fitch(t[1],bits)
 return ((a&b),i+j) if a&b else (a|b,i+j+1)
def test(sc):
 g,L=graphs(sc);n=nleaf(sc);W=n+12
 T,_=expand(sc);S,_=expand(sc,True)
 C=Counter();M=Counter()
 for x in range(1<<n):
  a,i=fitch(T,x);b,j=fitch(S,x)
  C[a,b,i]+=1;M[a,b,i]+=j
 Q,U=compute(sc,W,True)
 D=[sum(M[a,b,k]-k*C[a,b,k] for a,b in states) for k in range(n//2+1)]
 for r,(a,b) in enumerate(states):
  for k in range(n//2+1):
   assert C[a,b,k]==coef(Q[r],k,W)
   assert M[a,b,k]==coef(U[r],k,W)
 mark=[v for v in L if L[v]=='s'];LT={v:('t' if L[v]=='s' else L[v]) for v in L}
 P=[0]*(n//2+1)
 for v in mark:
  U=orient(g,L,g[v][0],v,LT)
  p=compute(U,W)[0][0]
  # check P by separate brute Fitch on U
  a,_=expand(U);b,_=expand(U,True)
  N=n-3;P0=Counter()
  for x in range(1<<N):
   A,i=fitch(a,x);B,j=fitch(b,x)
   if A==B==1:P0[i]+=1
  assert all(P0[i]==coef(p,i,W) for i in range(len(P)))
  for k in range(len(P)):P[k]+=coef(p,k,W)
  LT[v]='s'
 assert all(D[k]==2*((P[k-1] if k>=1 else 0)-(P[k-2] if k>=2 else 0)) for k in range(len(D)))
 print('brute',n,len(mark),D)
if __name__=='__main__':
 for t in [('s','s'),('s',('s','s')),('s',('l',('t','s'))),bal(['s']*4),chain(['s']*5),('s',(('l','l'),('s','s')))]:test(t)
