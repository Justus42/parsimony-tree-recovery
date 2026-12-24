import numpy as np
from itertools import product,combinations_with_replacement
from scipy.optimize import linprog
from sympy import Matrix
from fractions import Fraction
from pilot import states,terms
# x=(p,q,a,b,c) in table; symmetric under simultaneous color flip
ix=[0,1,2,1,0,2,3,3,4]
output=[0,1,2,6,8]
pairs=list(combinations_with_replacement(range(5),2))
def flatten(A):return [A[i,j]+(A[j,i] if i!=j else 0) for i,j in pairs]
B=np.zeros((5,2,5,5),dtype=int)
for i in range(9):
 for j in range(9):
  k,e,f=terms[i*9+j]
  if k in output:B[output.index(k),e,ix[i],ix[j]]+=1
# symmetrization from using ordered input forms product sum
def mult(e):
 if e>=0:
  yield (1,0)
  if e:yield(e+3,-e)
 if e>=-1:yield (1,1) if e==-1 else (1,0)
 if e>=-2:yield (1,2)
 if e>=-3:yield (0,1)
raw=[
(3,'p',(1,0,0,0,0)),(1,'q',(0,1,0,0,0)),(2,'a',(0,0,1,0,0)),(0,'b',(0,0,0,1,0)),(1,'c',(0,0,0,0,1)),
(3,'d',(1,-1,0,0,0)),(4,'p-a',(1,0,-1,0,0)),
(2,'p+b',(1,0,0,1,0)),(2,'p+a',(1,0,1,0,0)),(2,'p+c',(1,0,0,0,1)),(3,'p+q',(1,1,0,0,0)),
(1,'e',(1,0,1,1,1)),(1,'e+q',(1,1,1,1,1)),(2,'e-q',(1,-1,1,1,1)),
(2,'p+a+c',(1,0,1,0,1)),(2,'p+b+c',(1,0,0,1,1)),(2,'p+2a+c',(1,0,2,0,1)),(1,'p+2b+c',(1,0,0,2,1)),
(1,'p+2a+2b+c',(1,0,2,2,1)),
(1,'q+a+c',(0,1,1,0,1)),(0,'q+b+c',(0,1,0,1,1)),(1,'q+a+b+c',(0,1,1,1,1)),
(2,'p+c-q',(1,-1,0,0,1)),(2,'p+2a-q',(1,-1,2,0,0)),(2,'p+2b-q',(1,-1,0,2,0)),
(1,'a+b',(0,0,1,1,0)),(0,'b+c',(0,0,0,1,1)),(0,'q+b',(0,1,0,1,0)),
(1,'a+c',(0,0,1,0,1)),(1,'a+q',(0,1,1,0,0)),
(0,'q+2b+c',(0,1,0,2,1)),(0,'a+2b+c',(0,0,1,2,1)),(2,'p+b-q',(1,-1,0,1,0)),(3,'p+a-q',(1,-1,1,0,0)),
(2,'x',(1,1,1,0,0)),(2,'y',(0,0,0,2,1)),(5,'p5',(1,0,0,0,0)),
]
# add scaled forms from empirical list, retaining duplicates when min increases not necessary
forms=raw
def solve(forms,W,L):
 target=np.array(flatten(np.tensordot(L,B,axes=1)[0])+flatten(np.tensordot(L,B,axes=1)[1]),dtype=int)
 gen=[];desc=[]
 for i,j in combinations_with_replacement(range(len(forms)),2):
  w1,n1,v1=forms[i];w2,n2,v2=forms[j]
  C=np.outer(v1,v2)
  # symmetric children: products with distinct forms average ordered product
  x=np.array(flatten(C+C.T),dtype=int)
  for a,b in set(mult(W-w1-w2)):
   col=np.concatenate((a*x,b*x))
   if col.any():gen.append(col);desc.append((i,j,a,b))
 A=np.array(gen).T
 r=linprog(np.ones(len(gen)),A_eq=A,b_eq=target,bounds=(0,None),method='highs')
 if not r.success:return None
 non=[i for i,v in enumerate(r.x) if v>1e-8]
 # exact solve linear system using rational arithmetic; return exact identity
 coeff=[Fraction(float(r.x[i])).limit_denominator(100000) for i in non]
 if any(sum(int(A[j,i])*c for i,c in zip(non,coeff))!=int(target[j]) for j in range(len(target))):
  try:
   rr=Matrix(A[:,non].tolist()).gauss_jordan_solve(Matrix(target.tolist()))[0]
   if any(x.free_symbols or x<0 for x in rr):return None
   coeff=[Fraction(int(x.p),int(x.q)) for x in rr]
  except:return None
 assert all(c>=0 for c in coeff)
 assert all(sum(int(A[j,i])*c for i,c in zip(non,coeff))==int(target[j]) for j in range(len(target)))
 return [(desc[i],str(c)) for i,c in zip(non,coeff)]
if __name__=='__main__':
 import json
 for rnd in range(10):
  print('round',rnd,'forms',len(forms),flush=True)
  res=[]
  for W,n,L in forms:
   cert=solve(forms,W,L)
   res.append(cert)
  print('pass',[n for (_,n,_),c in zip(forms,res) if c is not None],flush=True)
  print('fail',[n for (_,n,_),c in zip(forms,res) if c is None],flush=True)
  if all(c is not None for c in res):
   json.dump([forms,res],open('/tmp/tripilot/cert.json','w'));break
  forms=[f for f,c in zip(forms,res) if c is not None]
  if not forms:break
