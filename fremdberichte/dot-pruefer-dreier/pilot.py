from functools import lru_cache
from collections import Counter
import itertools,random,math,time
# N dimensions: 3 leaf, 's' = swapped triple, 't' = untouched triple, 'l'=one leaf
# Use polynomial packing, base 2**W. No negative coefficients in counted distributions.
def join(a,b):
    common=a&b
    return (common,0) if common else (a|b,1)
states=[(a,b) for a in range(1,4) for b in range(1,4)]
terms=[(states.index((join(a,c)[0],join(b,d)[0])),join(a,c)[1],join(b,d)[1]) for a,b in states for c,d in states]
def compute(tree,W,moment=False):
    Z=1<<W
    @lru_cache(None)
    def f(t):
        Q=[0]*9;M=[0]*9
        if isinstance(t,str):
            if t=='l':Q[0]=Q[4]=1
            elif t=='t':Q[0]=Q[4]=1+2*Z;Q[8]=2*Z
            else:
                assert t=='s'
                Q[0]=Q[4]=1+Z
                for i in [2,5,6,7]:Q[i]=Z
            if moment and t!='l':
                for i in range(9):M[i]=(Q[i]//Z)*Z
            return Q,M
        A,U=f(t[0]);B,V=f(t[1])
        for i,x in enumerate(A):
            if not x:continue
            for j,y in enumerate(B):
                if not y:continue
                k,e,f1=terms[i*9+j]
                Q[k]+=(x*y)<<(W*e)
                if moment:M[k]+=(U[i]*y+x*V[j]+f1*x*y)<<(W*e)
        return Q,M
    return f(tree)
def nleaf(t):
 if isinstance(t,str):return 1 if t=='l' else 3
 return nleaf(t[0])+nleaf(t[1])
def coef(x,k,W):return 0 if k<0 else (x>>(k*W))&((1<<W)-1)
def bal(v):
 if len(v)==1:return v[0]
 m=len(v)//2;return bal(v[:m]),bal(v[m:])
def chain(v):
 x=v[0]
 for y in v[1:]:x=x,y
 return x
def rand(v,r):
 v=v[:]
 while len(v)>1:
  a=v.pop(r.randrange(len(v)));b=v.pop(r.randrange(len(v)));v.append((a,b))
 return v[0]
def check_large(t):
 n=nleaf(t);W=n+20
 Q,M=compute(t,W,True);A=sum(Q);B=sum(M)
 assert sum(coef(A,k,W) for k in range(n//2+1))==1<<n
 k=n//3-1;D=coef(B,k,W)-k*coef(A,k,W)
 assert D>0
 C=Q[0]
 # test level P price when subtree used as outside piece
 assert all(coef(C,j,W)>=coef(C,j-1,W) for j in range(max(0,(n)//3)))
 return n,k,len(str(D)),D
if __name__=='__main__':
 r=random.Random(398)
 for b in (3,30,100,200,300):
  for name,build in [('chain',chain),('balanced',bal),('random',lambda v:rand(v,r))]:
   t=build(['s']*b)
   n,k,d,_=check_large(t);print(name,b,n,k,d,flush=True)
 for i in range(20):
  b=100+i;v=['s']*b+['t']*(i%4)+['l']*(3*(i%6))
  r.shuffle(v);check_large(rand(v,r))
 print('mixed 20',flush=True)
