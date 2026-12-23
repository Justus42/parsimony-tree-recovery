"""Random search for the smallest q/NNI: r copies of a random cluster pair (6 to 8 leaves, blocks of 1 or 2) at n=3k+3."""
import random, sys, time
from multiprocessing import Pool
from bridge_many import job, nl
def rtree(p,g):
    p=list(p)
    while len(p)>1: a=p.pop(g.randrange(len(p))); b=p.pop(g.randrange(len(p))); p.append((a,b))
    return p[0]
def work(seed):
    g=random.Random(seed); t0=time.time(); out=[]; cnt=neg=0
    while time.time()-t0<45:
        m=g.choice((6,7,8)); bl=[]; i=0
        while i<m:
            if i+1<m and g.random()<.75: bl.append((i,i+1)); i+=2
            else: bl.append(i); i+=1
        if len(bl)<3: continue
        A,B=rtree(bl,g),rtree(bl,g); 
        r=job((A,B,48//m,48%m,g.choice(('bal','cat')))); cnt+=1
        if r[0]<1e8: neg+=int(r[4][0]=='-'); out.append(r)
    out.sort(key=lambda r:r[0]); return cnt,neg,out[:5]
if __name__=='__main__':
    with Pool(4) as p:
        R=p.map(work,range(4)); print('pairs',sum(r[0] for r in R),'negative',sum(r[1] for r in R)); top=sorted((x for r in R for x in r[2]),key=lambda r:r[0])
        seen=[]; 
        for r in top:
            if all(abs(r[0]-s[0])>1e-9 for s in seen): seen.append(r)
        jobs=[]
        for r in seen[:4]:
            print('n=48 %.4f'%r[0],r[3]); A,B=r[3][:2]; jobs+=[(A,B,n//nl(A),n%nl(A),r[3][4]) for n in (144,288)]
        for r in p.map(job,jobs,chunksize=1): print('  n=%d %.4f'%(r[1],r[0]),r[3][:2])
