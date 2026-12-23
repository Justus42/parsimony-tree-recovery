"""Is the class (with faces) more than mixtures of real trees?  random integer objectives on words, class minimum against the
minimum over all trees.  usage: hull.py B tries [nosq] [cherry]"""
import sys
import numpy as np
from holes_lp import alltrees,fitch_words
from holes2 import run
B=int(sys.argv[1]);m=int(sys.argv[2]); sq='nosq' not in sys.argv
tr=alltrees(B); L=np.array([fitch_words(t,B)[0] for t in tr]); rng=np.random.default_rng(int(next((x[5:] for x in sys.argv if x.startswith("seed=")),1))); N=3**B; gap=0
D=np.array([(np.arange(N)//3**b)%3 for b in range(B)]); full=(D!=2).all(0)
flip=sum(np.array([1,0,2])[D[b]]*3**b for b in range(B))
for i in range(m):
    supp=full if i%2 else ((D[2:]!=2).all(0)&((D[0]!=2)==(D[1]!=2)) if 'cherry' in sys.argv else 1)
    c=rng.integers(-9,10,N)*supp; c=(c+c[flip]).astype(object)
    v,_=run(tr[0],[1]*B,1,0,False,sq,obj=c)
    ref=min(int(x) for x in L@c.astype(int)); base=int((c.astype(int)*L[0]).sum())
    d=v+base-ref; gap+=d<-1e-5
    print(B,'words' if i%2==0 else 'full colourings only','class - trees',round(d,4),'spread over trees',int((L@c.astype(int)).max()-ref),flush=True)
print('objectives where the class is larger:',gap,'of',m)
