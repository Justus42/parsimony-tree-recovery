from test import tree,size,score
import numpy as np
from fractions import Fraction
import sys,time,json
def base_table(T,S,b,unit,stride):
    idx=np.arange(1<<b,dtype=np.int64)
    x=np.array([(idx>>j&1)+1 for j in range(b)],dtype=np.uint8)
    a,t=score(T,x);b,s=score(S,x);out={}
    for i,j,h,k in zip(a,b,t,s):
        key=(int(i),int(j))
        out[key]=out.get(key,0)+(1<<(unit*(int(h)+stride*int(k))))
    return out
def comb(A,B,unit,stride):
    out={}
    for (a,b),P in A.items():
     for (c,d),Q in B.items():
        i,j=a&c,b&d;key=i or a|c,j or b|d
        v=P*Q << (unit*((not i)+stride*(not j)))
        out[key]=out.get(key,0)+v
    return out
def calc(T,S,b,r,balanced=True):
    n=b*r;stride=n//2+1;unit=n+1;mask=(1<<unit)-1
    C=base_table(T,S,b,unit,stride)
    if balanced:
      def rr(r):
        if r==1:return C
        A=rr(r//2)
        return comb(A,A if r%2==0 else rr(r-r//2),unit,stride)
      R=rr(r)
    else:
      R=C
      for i in range(1,r):R=comb(R,C,unit,stride)
    v=sum(R.values());M=[[0]*stride for _ in range(stride)]
    for j in range(stride):
     for i in range(stride):
      M[i][j]=v&mask;v>>=unit
    assert v==0 and sum(map(sum,M))==1<<n
    assert [sum(r) for r in M]==[sum(row[j] for row in M) for j in range(stride)]
    return M
def test(M,n):
    m=len(M);d=[sum((j-i)*M[i][j] for j in range(m)) for i in range(m)]
    A=[sum(M[i][j]*(2*j-2*k-1) for i in range(k+1) for j in range(k+1,m)) for k in range(m)]
    B=[sum(M[i][j]*(2*k+1-2*j) for i in range(k+1,m) for j in range(k+1)) for k in range(m)]
    k=(n-3)//3; a=A[k]-A[k-1];b=B[k]-B[k-1]
    assert a+b==2*d[k]
    return k,a,b,d[k],Fraction(min(a,b),d[k]),Fraction(sum(i*c for i,c in enumerate(A)),sum(A))-Fraction(n-5,3),Fraction(sum(i*c for i,c in enumerate(B)),sum(B))-Fraction(n-5,3)
if __name__=="__main__":
 for T,S,b in [((0,(1,2)),(1,(0,2)),3),(((0,1),(2,3)),((0,2),(1,3)),4),((((0,1),(2,3)),(4,5)),(((0,1),(4,5)),(2,3)),6)]:
  for bal in (True,False):
   for r in (2,4,8,11,16,24,32,48):
    n=b*r
    if n<9:continue
    st=time.time(); M=calc(T,S,b,r,bal);R=test(M,n)
    print("repeat",b,r,bal,"n",n,"ratio",float(R[4]),"mean",float(R[5]),float(R[6]),"time",round(time.time()-st,2),flush=True)
    if R[1]<0 or R[2]<0:
      print("COUNTEREXAMPLE",json.dumps([T,S,b,r,bal,R[:4]]),flush=True)
      json.dump([T,S,b,r,bal,M,list(map(str,R))],open("repeat-counter.json","w"));sys.exit(0)
