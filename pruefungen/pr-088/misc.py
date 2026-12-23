from check_certs import *
import random
from long_pairs import *
rnd=random.Random(3)
# (3): X, Y, size 0 = missing block
z2=fmpz_poly([0,2]); xy=lambda d: XY(d) if d else (NIL,ONE)
assert all(xy(d)[i]==(1+z2)*xy(d-2)[i]+z2*xy(d-3)[i] for d in range(3,40) for i in (0,1))
# X_n, Y_n for every rooted shape
def shape(n):
    if n==1: return blk(1)
    k=rnd.randint(1,n-1); return compose(J,J,[shape(k),shape(n-k)])
assert all(coords(shape(n))[:2]==list(XY(n)) for n in range(1,16) for _ in range(10))
# (4) for random pairs T,S on m blocks, one block replaced by d, d-2, d-3 (0 = missing)
def rt(L):
    if len(L)==1: return L[0]
    L=L[:]; rnd.shuffle(L); k=rnd.randint(1,len(L)-1); return (rt(L[:k]),rt(L[k:]))
def Rz(T,S,sz):
    D=NIL; ws=[xy(d) for d in sz]
    for f in itertools.product(MSG,repeat=len(sz)):
        t,s=ev(T,f)[1],ev(S,f)[1]
        if s!=t:
            w=Z**t
            for x,g in zip(ws,f): w=w*x[0 if g else 1]
            D=D+w*(s-t)
    q,r=divmod(D,z2*(1-Z)); assert not r; return q
for _ in range(60):
    m=rnd.randint(4,6); T,S=rt(list(range(m))),rt(list(range(m))); sz=[rnd.randint(1,5) for _ in range(m)]; i=rnd.randrange(m); d=rnd.randint(3,7)
    g=lambda e: Rz(T,S,sz[:i]+[e]+sz[i+1:])
    assert g(d)==(1+z2)*g(d-2)+z2*g(d-3)
print('recursions (3), (4) ok')
# gap maps: homogeneous and commuting
for w in GAPS:
    M=matrix((('gap',w),)); assert all(not M[i][j] for i in (2,3,4) for j in (0,1)); assert M==matrix((('gap',w[::-1]),))
print('gap maps homogeneous, order irrelevant')
# 5-leaf example of section 8
ex=compose(((0,1),((2,3),4)),((0,((2,4),3)),1),[blk(1)]*5); c=coords(ex); print('5-leaf example P^ nonneg:',nonneg(lau(XY(5)[0]-c[2]-c[3],-3)))
# theorem B: real states 17 blocks after an event lie in BALL/5 (exact)
def jb(s):
    r=random.Random(s); st,n=treeB(r,r.choice((1,2)),(2,3),(17,18),SZ[r.randrange(3)]); st,n=gap(st,n,17,SZ[r.randrange(3)],r); c=coords(st[0])
    small=[h[:4]+(h[4]/5,) for h in BALL]
    ok=all(nn(ladd(lau(XY(n)[1]*h[4],h[3]-n),lau(c[IDX[h[0]]]*h[1],h[3]-n),-5120)) for h in BALL)
    return ok,P_ok(c,n),n
from multiprocessing import Pool
with Pool(4) as p: r=p.map(jb,range(60))
print('B states in BALL/5:',sum(x[0] for x in r),'P ok:',sum(x[1] for x in r),'of',len(r),'n up to',max(x[2] for x in r))
