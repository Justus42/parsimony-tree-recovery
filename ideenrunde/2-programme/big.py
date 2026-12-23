"""more blocks: does the lead stay >= 0 over all hole systems?  usage: big.py name"""
import sys,time
from holes_lp import *
c=lambda i:(i,i+1)
q=lambda i:((i,i+1),(i+2,i+3))
R={
 'T12x2':((q(0),q(4),q(8)),[2]*12),                       # n=24 k=7
 'T10':(((q(0),(4,5)),((6,7),(8,9))),[2]*10),             # n=20 k=5
 'T10b':((q(0),q(4),(8,9)),[2]*8+[2,3]),                  # n=21 k=6
 'T12c':(((c(0),c(2)),(c(4),c(6)),(c(8),c(10))),[2]*12),
 'T11x3':((q(0),q(4),((8,9),10)),[3]*11),                 # n=33 k=10
 'S9x3':(((((0,1),2),((3,4),5),((6,7),8))),[3]*9),        # n=27 k=8
 'T9s':((((0,1),2),((3,4),5),((6,7),8)),[1]*9),           # n=9  k=2
 'T12s':((((0,1),(2,3)),((4,5),(6,7)),((8,9),(10,11))),[1]*12), # n=12 k=3
}
R['BAL9x2']=(((0,1),(2,3),((4,5),((6,7),8))),[2]*9)
R['M8']=(((0,1),(2,(3,4)),(5,(6,7))),[1,1,2,2,2,2,2,2])  # n=14, single cherry {0,1}
R['M8b']=(((0,1),((2,3),4),((5,6),7)),[1,1]+[3]*5+[2])
R['M8c']=(((((0,1),(2,3)),(4,5)),(6,7)),[1,1]+[2]*5+[3])      # n=15 k=4
if __name__=='__main__':
    nm=sys.argv[1]; mode=sys.argv[2] if len(sys.argv)>2 else 'P'; mmi=len(sys.argv)>3
    T,sz=R[nm]; n=sum(sz); k=(n-3)//3; t0=time.time()
    r=solve(T,sz,None,k,0,mode,mmi,verbose=True)
    print(nm,'n',n,'k',k,mode,'mmi' if mmi else '','min',r,f'{time.time()-t0:.0f}s',flush=True)
