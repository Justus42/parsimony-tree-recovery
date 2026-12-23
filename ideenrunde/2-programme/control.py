"""control: real trees S satisfy every rule of the class, and the objective is the directly counted J* gain.
Blocks are expanded to leaves and all 2^n colourings are counted with a separate Fitch routine (small_ideas.lens)."""
import sys,random
sys.argv=[sys.argv[0],'none']
import numpy as np
from small_ideas import lens,rnd,poly,lead,restrict
from holes2 import run
from big import R
rng=random.Random(11)
def expand(T,sizes):
    lab=[];c=0
    for m in sizes: lab.append(list(range(c,c+m)));c+=m
    def cat(L): return L[0] if len(L)==1 else (cat(L[:-1]),L[-1])
    f=lambda t: tuple(f(x) for x in t) if isinstance(t,tuple) else cat(lab[t])
    return f(T),c,lab
CASES=dict(R); CASES['n8']=(((((0,1),2),(3,7)),4),(5,6)),[1]*8; CASES['n7']=((((((0,1),2),3),4),5),6),[1]*7
for nm,step in (('M8',(0,1)),('M8c',(0,1)),('n8',(3,7)),('n7',(0,1))):
    T,sz=CASES[nm]
    B=len(sz); n=sum(sz)
    for a in (0,1):
        k=(n+2*a-3)//3
        for _ in range(3):
            S=rnd(B,rng); TT,n,lab=expand(T,sz); SS,_,_=expand(S,sz); drop=lab[step[0]]+lab[step[1]]; m={x:i for i,x in enumerate(x for x in range(n) if x not in drop)}
            # averaging S over the symmetries that fix T and the cherry does not change the gain
            g=lead(poly(lens(TT,n),lens(SS,n),n),k,a)-lead(poly(lens(restrict(TT,m),n-2),lens(restrict(SS,m),n-2),n),k,a+1)
            v=run(T,sz,k,a,False,True,step,fix=S)
            print(nm,'n',n,'k',k,'a',a,'direct',g,'class with G=l(.,S)',None if v[0] is None else round(v[0],3),flush=True)
