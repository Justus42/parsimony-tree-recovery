"""Independent count: lengths by minimum over all inner colours (Sankoff), "undecided at y" means both colours of y cost the same."""
import numpy as np
from nested import *
def length(t,n,col):             # col: bool array (n, #colourings); returns lengths
    def go(t):
        if isinstance(t,int): return np.where(col[t],99,0),np.where(col[t],0,99)
        a=go(t[0]); b=go(t[1]); f=lambda p,q: np.minimum(p,q+1)
        return f(a[0],a[1])+f(b[0],b[1]), f(a[1],a[0])+f(b[1],b[0])
    a,b=go(t); return np.minimum(a,b)
def brute(T,S,n):
    x=np.arange(1<<n); col=np.array([(x>>i)&1 for i in range(n)],bool); t=length(T,n,col); s=length(S,n,col)
    lead={k:int((s-t)[t==k].sum()) for k in range(n//2+1)}; W={k:0 for k in range(n//2+2)}
    for y in range(n):
        keep=((x>>y)&1)==0; a=x[keep]; b=a|(1<<y); ta,tb,sa,sb=t[a],t[b],s[a],s[b]; tm=np.minimum(ta,tb)  # length of T without y
        d=(sa==sb).astype(int)-(ta==tb); 
        for k in range(1,n//2+2): W[k]+=int(d[tm==k-1].sum())
    return lead,W
def expand(L,R):                 # nested structure -> numbered trees T, S
    c=itertools.count()
    def go(t):
        if t=='o': i=next(c); return i,i
        if t[0]=='x':
            b=[go(z) for z in t[3]]; sub=lambda q,k: b[q][k] if isinstance(q,int) else (sub(q[0],k),sub(q[1],k)); return sub(t[1],0),sub(t[2],1)
        a,b=go(t[0]),go(t[1]); return (a[0],b[0]),(a[1],b[1])
    a,b=go(L),go(R); return (a[0],b[0]),(a[1],b[1]),next(c)
if __name__=="__main__":
    c2=('o','o'); c3=(c2,'o'); bad=0; cnt=0
    for L,R in [(('x',A,B,[c2,c2,c2]),c3),(('x',A,B,[c2,c2,c2]),(c3,c3)),(('x',X,Y,['o']*4),(('x',A,B,['o',c2,'o']),c3)),((('x',X,Y,['o']*4),('x',X,Y,['o','o',c2,'o'])),('x',A,B,['o']*3))]:
        T,S,n=expand(L,R); l,W=brute(T,S,n); ks=list(range(2,n//2)); _,q=quot(L,R,ks)
        for k,a,b in q: cnt+=1; bad+=(a,b)!=(l[k],W[k])
        print(n,[(k,l[k],W[k]) for k in ks])
    from move import move,trees
    for x,U in [('o',['o']*9),(c2,['o',c2,'o','o',c2,'o']),(c3,['o',c2,c3,'o',c2]),('o',[c2]*5)]:
        T,S=trees(x,U); n=leaves(x)+sum(map(leaves,U)); l,W=brute(T,S,n); ks=list(range(2,n//2)); _,q=move(x,U,ks)
        for k,a,b in q: cnt+=1; bad+=(a,b)!=(l[k],W[k])
        print("move",n,[(k,l[k],W[k]) for k in ks])
    print("values",cnt,"differences",bad)
