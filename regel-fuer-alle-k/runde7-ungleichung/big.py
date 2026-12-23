import sys;from cluster import *
def sh(s,o=0):
    """string of nested shapes: digits: 2=cherry,3=(c,leaf), 4=(c,c), 6=((c,c),c), 1=leaf; e.g. '(6,(2,4))'"""
    c=[0]
    def leaf(): c[0]+=1;return c[0]-1
    P={'1':lambda:leaf(),'2':lambda:(leaf(),leaf()),'3':lambda:((leaf(),leaf()),leaf()),'4':lambda:((leaf(),leaf()),(leaf(),leaf())),'6':lambda:(((leaf(),leaf()),(leaf(),leaf())),(leaf(),leaf()))}
    def rec(u): return P[str(u)]() if isinstance(u,int) else (rec(u[0]),rec(u[1]))
    return rec(eval(s))
if __name__=='__main__':
    for nm in sys.argv[1].split(';'):
        for rad in eval(sys.argv[2]):
            for k in eval(sys.argv[3]):
                t=time.time();v=lp(Cl(sh(nm)),k,3*k+3,rad,tl=float(sys.argv[4]));print(nm,'rad',rad,'k',k,'(k-1)E/c',v if isinstance(v,str) else round(v*(k-1),4),'%.0fs'%(time.time()-t),flush=True)
