"""min over block trees T,S and shifts v of e = mean(Q) - (n-5)/3, Q = Phi/(1-z); e<0 in the limit refutes the shifted version for large k
T and S are built from the same M blocks (leaf, cherry, or a caterpillar with 60 leaves), v is any pattern on the small blocks and one of four on the big ones.
usage: limit_pairs.py M SECONDS"""
import sys,itertools,time,random
import numpy as np
from mean import comb,leaf
pieces={'leaf':(1,lambda o:o),'cherry':(2,lambda o:(o,o+1)),'quart':(4,lambda o:((o,o+1),(o+2,o+3))),'c3':(3,lambda o:((o,o+1),o+2))}
def fam(pat,n):
    t=None;v=[];o=0;i=0
    while o<n:
        nm,vv=pat[i%len(pat)];s,f=pieces[nm]
        if o+s>n: nm,vv,s,f='leaf',vv[:1],1,pieces['leaf'][1]
        q=f(o);t=q if t is None else (t,q);v+=list(vv);o+=s;i+=1
    return t,v
def blk(t,v):
    def f(t): return leaf(v[t]) if isinstance(t,int) else comb(f(t[0]),f(t[1]))
    J=np.zeros((2,3,3,3))
    for (a,b),(p,q) in f(t).items(): J[0,a-1,b-1]+=p;J[1,a-1,b-1]+=q
    return J
N=60
def B(pat,n):
    t,v=fam(pat,n);return n,blk(t,v)
BL={'a0':(1,blk(0,[0])),'a1':(1,blk(0,[1])),'c00':(2,blk((0,1),[0,0])),'c01':(2,blk((0,1),[0,1])),'c11':(2,blk((0,1),[1,1])),
 'I0':B([('leaf',(0,))],N),'I1':B([('leaf',(1,))],N),'Iq':B([('quart',(0,0,1,1))],N),'Im':B([('leaf',(0,)),('leaf',(1,))],N)}
def trees(m):
    L=[(0,1)]
    def ins(u,x):
        yield (u,x)
        if not isinstance(u,int):
            for a in ins(u[0],x): yield (a,u[1])
            for b in ins(u[1],x): yield (u[0],b)
    L=[(0,(1,2))]
    for x in range(3,m): L=[(0,r) for t in L for r in ins(t[1],x)]
    return L
def lens(tr,m):
    S=np.array(list(itertools.product((1,2,3),repeat=m)))
    def f(t):
        if isinstance(t,int): return 0,S[:,t]
        l,a=f(t[0]);r,b=f(t[1]);i=a&b;return l+r+(i==0),np.where(i==0,a|b,i)
    return f(tr)[0]
def jm(a,b): return [a[0]*b[0],a[0]*b[1]+a[1]*b[0],a[0]*b[2]+a[1]*b[1]+a[2]*b[0]]
if __name__=='__main__':
    m=int(sys.argv[1]);secs=float(sys.argv[2]);TR=trees(m);L=np.array([lens(t,m) for t in TR],float);C2=L*(L-1)/2;L2=L*L;L3=L*C2;o1=np.ones_like(L)
    names=list(BL);combos=[c for c in itertools.combinations_with_replacement(names,m) if any(x[0]=='I' for x in c)];random.Random(1).shuffle(combos)
    combos.sort(key=lambda c:-sum(x[0]=='c' for x in c) );t0=time.time();best=[];done=0
    for c in combos:
        if time.time()-t0>secs: break
        G=None
        for x in c:
            n0,J=BL[x];p=[J[0,:,:,i] for i in range(3)];q=[J[1,:,:,i] for i in range(3)]
            if G is None: g,h=p,q;G=1
            else:
                kr=lambda a,b:np.kron(a,b);mul=lambda a,b:[kr(a[0],b[0]),kr(a[0],b[1])+kr(a[1],b[0]),kr(a[0],b[2])+kr(a[1],b[1])+kr(a[2],b[0])]
                h=[u+w for u,w in zip(mul(h,p),mul(g,q))];g=mul(g,p)
        n=sum(BL[x][0] for x in c);ss=lambda M:M.sum(1)   # sum over sigma'
        # terms without S
        A1=(o1@ss(h[1])+L@ss(h[0])-(L@ss(g[1])+L2@ss(g[0])))
        A2=(o1@ss(h[2])+L@ss(h[1])+C2@ss(h[0])-(L@ss(g[2])+L2@ss(g[1])+L3@ss(g[0])))
        F1=A1[:,None]+(o1@g[1]+L@g[0])@L.T;F2=A2[:,None]+(o1@g[2]+L@g[1]+C2@g[0])@L.T
        ok=F1<-1e-9;e=np.where(ok,F2/np.where(ok,F1,1),9e9)-(n-5)/3;i=np.unravel_index(e.argmin(),e.shape);best.append((e[i],c,TR[i[0]],TR[i[1]],float((F1>1e-9).sum())));done+=1
    best.sort(key=lambda r:r[0]);print('m',m,'done',done,'of',len(combos),'%.0fs'%(time.time()-t0))
    for b in best[:12]: print('%.5f'%b[0],*b[1:])
    real=[b for b in best if not (set(b[1])<={'a0','c00','I0'} or set(b[1])<={'a1','c11','I1'})];print('smallest with a proper shift:',*real[0])
