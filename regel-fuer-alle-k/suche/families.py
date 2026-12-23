"""named shapes and reduced families of tables; families.py NAMES RADII [FAMILIES]"""
import sys,os
from full import *;import sym
q=lambda D,a,b,x,y,L:D*L**4+a*L**3+b*L**2+x*L+y
def noW(D,a,b,x,y,k,L): return q(D,a,b,0,0,L)
def wphi(D,a,b,x,y,k,L): return q(D,a,b,x*(D==0),0,L)
def dwonly(D,a,b,x,y,k,L): return q(D,a,b,x*(D==0),(y-x+3)*(D>0),L)
def clip(D,a,b,x,y,k,L): c=lambda v:np.clip(v,k-2,k+1);return q(D,c(a),c(b),x,y,L)
def clip2(D,a,b,x,y,k,L): c=lambda v:np.clip(v,k-1,k);return q(D,c(a),c(b),x,y,L)
def diffcl(D,a,b,x,y,k,L):  # depends on a and clipped difference
    return q(D,a,np.clip(b-a,-1,1)+2,x,y,L)
AG=dict(full=None,noW=noW,wphi=wphi,dwonly=dwonly,clip=clip,clip2=clip2,diffcl=diffcl)
def shp(nm):
    if nm=='U15': return Shape((((((0,1),(2,3)),(4,5)),(((6,7),(8,9)),(10,11))),((12,13),14)),15),4
    if nm=='U12': return Shape(((((0,1),(2,3)),(4,5)),(((6,7),(8,9)),(10,11))),12),3
    if nm=='U3': return sym.Sym(sym.SH['U3']),5
    if nm=='c8x3': return sym.Sym(sym.SH['c8x3']),7
    if nm=='c7x3': return sym.Sym(sym.SH['c7x3']),6
    if nm=='c9x3': return sym.Sym(sym.SH['c9x3']),8
    if nm=='U4': return sym.Sym(sym.SH['U4']),7
    if nm=='c5x3': return sym.Sym(sym.SH['c5x3']),4
    if nm[0]=='s': n,i,k=map(int,nm[1:].split('_'));return Shape(shapes(n)[i],n),k
if __name__=='__main__':
    for nm in sys.argv[1].split(','):
        s,k=shp(nm)
        for R in eval(sys.argv[2]):
            print(nm,s.n,k,s.N,R,{a:(lambda v:v if isinstance(v,str) else round(v,5))(solve(s,s,k,R,agg=AG[a])) for a in (sys.argv[3].split(',') if len(sys.argv)>3 else AG)},flush=True)
