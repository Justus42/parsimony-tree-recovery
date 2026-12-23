"""repeat the runs of attack.py whose exact bound was below -1, with tighter solver accuracy.  usage: recheck.py logfile"""
import re,sys
from multiprocessing import Pool
import holes2
holes2.TIGHT=True
def f(l):
    m=re.match(r'n (\d+) k (\d+) a (\d+) step (\(.*?\)) sizes (\[.*?\]) (\(.*\)) min',l); n,k,a=map(int,m.groups()[:3]); st,sz,T=map(eval,m.groups()[3:])
    return n,k,a,st,sz,T,holes2.run(T,sz,k,a,False,True,st)
if __name__=='__main__':
    L=[l for l in open(sys.argv[1]) if '<<<' in l]
    with Pool(3) as p:
        for r in p.imap(f,L): print(*r[:-1],'min %.4g exact bound %.4g'%r[-1],flush=True)
