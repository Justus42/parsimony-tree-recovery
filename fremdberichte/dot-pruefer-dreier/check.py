from pilot import *
from fractions import Fraction
from math import comb
@lru_cache(None)
def power(e,k):
 if k==0:return Fraction(1)
 return Fraction(e*math.prod(3*k+e-2*i for i in range(1,k)),math.factorial(k))
def trans(vals,n,W,L,weight):
 p=[coef(vals,k,W) for k in range(n//2+1)]
 return [sum((p[j]*power(weight-n+3*j,k-j) for j in range(min(k,len(p)-1)+1) if p[j]),Fraction(0)) for k in range(L+1)]
@lru_cache(None)
def shapes(n):
 if n==1:return ('s','t','l')
 out=set()
 for j in range(1,n//2+1):
  for a in shapes(j):
   for b in shapes(n-j):
    out.add(tuple(sorted((a,b),key=repr)))
 return tuple(sorted(out,key=repr))
def X(n,j):
 if j<0 or n-1-j<j:return 0
 return (1<<j)*comb(n-1-j,j)
def ratio(p,N,shift):
 return all(p[j]*X(N-shift,j-1)>=p[j-1]*X(N-shift,j) for j in range(1,len(p)))
def check(t,check_formal=True):
 n=nleaf(t);W=n+20
 Q,M=compute(t,W,True);p=[coef(Q[0],j,W) for j in range(n//2+1)]
 A=sum(Q);B=sum(M)
 assert sum(coef(A,k,W) for k in range(n//2+1))==1<<n
 assert all(coef(Q[0]+Q[1]+Q[2],j,W)==X(n,j) for j in range(n//2+1))
 assert ratio(p,n,2)
 if check_formal:
  for w in [3,5]:assert all(v>=0 for v in trans(Q[0],n,W,20,w)),(t,w)
 if 's' in repr(t):
  for k in range(1,(n-3)//3+1):
   assert coef(B,k,W)-k*coef(A,k,W)>0,(t,k)
def main():
 t=('s',(('l','l'),('s','s')));n=nleaf(t);W=n+4
 p=compute(t,W)[0][0]
 print('normalization W2:',n,[coef(p,k,W) for k in range(n//2+1)],'w3=',trans(p,n,W,3,2)[3])
 assert trans(p,n,W,3,2)[3]==-2
 # ratio shift 1 fails
 t=('s',('s','s'));W=20;p=[coef(compute(t,W)[0][0],j,W) for j in range(5)]
 assert not ratio(p,9,1)
 print('ratio shift1:',p,'vs',[X(8,j) for j in range(5)])
 # global differential candidate fails even if no swap
 t=bal(['l']*60);W=80;p=[coef(compute(t,W)[0][0],j,W) for j in range(31)]
 j=26;C=Fraction(60-2*j+2)-Fraction(j*p[j],p[j-1])
 assert C>5
 print('differential C:',C,'n=60 j=26')
 for m in range(1,7):
  for t in shapes(m):check(t)
  print('all small shapes',m,len(shapes(m)))
 r=random.Random(78)
 for n in range(10,34):
  for _ in range(10):
   v=['s'];rest=n-3
   while rest:
    a=r.choice(['s','t','l']) if rest>=3 else 'l';v.append(a);rest-=nleaf(a)
   check(rand(v,r))
 print('random 10..33: 240')
 for m in [30,100,200,300]:
  for t in [bal(['s']*m),chain(['s']*m),rand(['s']*m,r)]:
   check(t,False)
 print('ratio shift2 and all permitted levels: 12 dense large cases')
if __name__=='__main__':main()
