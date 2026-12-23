"""cherry step inside the class of hole systems, common cherries in blocks: every convex combination of the cherry types"""
from multiprocessing import Pool
from blocks import *
from big import R
def f(x):
    nm,T,sz,bs,lam=x; n=sum(sz);k=(n-3)//3
    fs=[(4,(),k,0)]
    for b,l in zip(bs,(lam,4-lam)):
        if l: fs.append((-l,(b,),k,1) if sz[b]==2 else (-l,(),k,1,[m-2*(i==b) for i,m in enumerate(sz)]))
    return nm,n,k,'blocks',bs,'weights',(lam,4-lam),f'{solve(T,sz,None,k,0,"P",funcs=fs):.6g}'
if __name__=='__main__':
    L=[]
    for nm,T,sz,bs in (('C6x2',C6,[2]*6,(0,2)),('B7x3',B7,[3]*7,(0,6)),('B8x4',B8,[4]*8,(0,0)),('S9x2',S9,[2]*9,(0,2)),('S9x3',S9,[3]*9,(0,2)),('T10',R['T10'][0],[2]*10,(0,4))):
        for lam in range(5): L.append((nm,T,sz,bs,lam))
    with Pool(4) as p:
        for r in p.imap(f,L): print(*r,flush=True)
