"""which rules are needed for the lead itself (mode P)?"""
from multiprocessing import Pool
from blocks import *
def f(x):
    nm,T,sz,k,opt=x
    a=max(0,(3*k+4-sum(sz))//2)
    return nm,sum(sz),k,a,opt,solve(T,sz,None,k,a,'P',**opt)
if __name__=='__main__':
    L=[]
    for nm,T,sz in (('9 single',((0,1),(2,3),(((4,5),6),(7,8))),[1]*9),('A6x2',A6,[2]*6),('B8x4',B8,[4]*8),('S9x2',S9,[2]*9),('BAL9x2',BAL9,[2]*9)):
        k=(sum(sz)-3)//3
        for opt in ({},{'sub':False},{'codim':0},{'codim':1},{'codim':2},{'codim':1,'sub':False},{'codim':2,'sub':False}): L.append((nm,T,sz,k,opt))
    with Pool(4) as p:
        for r in p.imap(f,L): print(*r[:-1],f'{r[-1]:.5g}',flush=True)
