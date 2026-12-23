"""trees made of common blocks, n = 12 .. 33: minimum over hole systems.  usage: blocks.py job-numbers.. (none = all)"""
import sys,time
from multiprocessing import Pool
from holes_lp import *
three=lambda a,b,c:(a,b,c)
A6=((0,1),(2,3),(4,5)); C6=(((((0,1),2),3),4),5)
B7=((0,1),(2,3),((4,5),6)); C7=((((((0,1),2),3),4),5),6)
B8=(((0,1),(2,3)),((4,5),(6,7))); 
S9=(((0,1),2),((3,4),5),((6,7),8)); BAL9=((0,1),(2,3),((4,5),((6,7),8)))
J=[]
def add(name,T,sz,modes='PS'):
    n=sum(sz); k=(n-3)//3
    for m in modes: J.append((name,T,sz,k,0,m))
add('A6x2',A6,[2]*6); add('C6x2',C6,[2]*6); add('A6x3',A6,[3]*6); add('A6x5',A6,[5]*6); add('C6x5',C6,[5]*6)
add('A6 2,2,2,2,2,14',A6,[2,2,2,2,2,14]); add('C6 2..14',C6,[2,2,2,2,2,14])
add('B7x3',B7,[3]*7); add('C7x3',C7,[3]*7); add('B7 2x6,3',B7,[2]*6+[3])
add('B8x3',B8,[3]*8); add('B8x4',B8,[4]*8)
add('S9x2',S9,[2]*9); add('BAL9x2',BAL9,[2]*9)
def job(i):
    nm,T,sz,k,a,m=J[i]; t0=time.time(); v=solve(T,sz,None,k,a,m); tot=2.0**sum(sz)
    return f'{nm:16s} n {sum(sz)} k {k} a {a} mode {m} min {v:.6g} {time.time()-t0:.0f}s'
if __name__=='__main__':
    ids=[int(x) for x in sys.argv[1:]] or range(len(J))
    with Pool(4) as p:
        for s in p.imap(job,ids): print(s,flush=True)
