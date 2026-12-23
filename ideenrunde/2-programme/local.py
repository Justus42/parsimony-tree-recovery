"""which rules does the cherry step need?  faces only at the cherry, distributions only for large or special subsets"""
from multiprocessing import Pool
from holes2 import run
from big import R as BR
S={'cat7':((((((0,1),2),3),4),5),6),'n8':(((((0,1),2),(3,7)),4),(5,6)),'n7':(((((0,1),(2,6)),3),4),5)}
def f(x):
    nm,c,k,opt=x; T=S[nm]; B=7 if '7' in nm else 8; a=max(0,(3*k+4-B)//2); i,j=c; m=(1<<i)|(1<<j); kw={}
    if 'touch' in opt: kw['facesel']=lambda p,q: p in c or q in c
    if 'pair' in opt: kw['facesel']=lambda p,q: (p,q)==tuple(sorted(c))
    if 'away' in opt: kw['facesel']=lambda p,q: not(p in c or q in c)
    for z in opt.split():
        if z.startswith('codim'): kw['codim']=int(z[5:])
        if z=='distfull': kw['distsel']=lambda R: R&m in (0,m)      # both cherry leaves coloured or both missing
        if z=='distcherry': kw['distsel']=lambda R: R&m!=0 or R==(1<<B)-1-m
    v=run(T,[1]*B,k,a,False,True,c,**kw)
    return f'{nm} cherry {c} k {k} a {a} [{opt}] min {v[0]:.5g} exact bound {v[1]:.3g}'
if __name__=='__main__':
    J=[]
    for nm,c in (('n7',(0,1)),('cat7',(0,1)),('n8',(3,7))):
        for k in (2,3):
            for o in ('all','touch','pair','away','all codim2','all codim3','all codim4','all distfull','touch codim3'): J.append((nm,c,k,o))
    with Pool(3) as p:
        for r in p.imap(f,J): print(r,flush=True)
