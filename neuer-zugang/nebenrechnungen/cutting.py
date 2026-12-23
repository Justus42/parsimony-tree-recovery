#!/usr/bin/env python3
"""S-free certificate for one shape with many cherries, light version of `edges`/`mmi` in ../certify.py plus fact (d2).

Unknowns: P(s >= j) on orbits of characters, P(min >= j) on orbits of edges (one leaf deleted) and of squares (two leaves deleted).
Constraints: (a),(b),(c),(e), the laws (d) and (d2); violated instances of (m) and of submodularity of the one-leaf deletions are
added round by round.  Every round prints LP value and exact bound (integer weak duality, see ../certify.py); each bound is valid
on its own because fewer constraints only lower the minimum.

usage: cutting.py acht|elf|zwoelf|bal18|schnee18|bal15 K SECONDS [nopairs]     (no new round starts after SECONDS; nopairs leaves out (d2))
"""
import os,sys;sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'))
from certify import *
c=lambda i:(2*i,2*i+1)
T={'schnee18':((((c(0),c(1)),c(2)),((c(3),c(4)),c(5))),((c(6),c(7)),c(8))),
'bal18':(((c(0),c(1)),(c(2),c(3))),(((c(4),c(5)),(c(6),c(7))),c(8))),
'acht':((c(0),c(1)),(c(2),c(3))),
'elf':((c(0),c(1)),((c(2),c(3)),(c(4),10))),
'zwoelf':(0, (((((1, 2), (3, 7)), ((4, 8), (9, 10))), (5, 11)), 6)),
'bal15':((((c(0),c(1)),(c(2),c(3)))),((c(4),c(5)),(c(6),14)))}
nm=sys.argv[1];k=int(sys.argv[2]);secs=float(sys.argv[3]);t0=time.time();S=Shape(T[nm]);n=S.n;q=S.squares();K=n//2;o=S.o
rng=np.random.default_rng(1);full=(1<<n)-1;cuts=np.zeros((0,7),int);keep=None
def cand(cnt):
    # random 4-partitions, half of them cherry-aligned
    col=rng.integers(0,4,(cnt,n));h=cnt//2;pairs=rng.random((h,n//2))<.7
    for i in range(n//2): col[:h,2*i+1]=np.where(pairs[:,i],col[:h,2*i],col[:h,2*i+1])
    P=[((col==j)*(1<<np.arange(n))).sum(1) for j in range(4)];ok=np.all([p>0 for p in P],0);return [p[ok] for p in P]
ins = lambda b, i: ((b >> i) << (i + 1)) | (b & ((1 << i) - 1))
H=(1<<n)>>1;B=np.arange(H);Ek=[]
for i in range(n):
    x=ins(B,i);Ek.append(S.key(lambda v: np.full(H,2) if v==i else (x>>v)&1))
_,first,eix,ew=np.unique(np.concatenate(Ek),return_index=True,return_inverse=True,return_counts=True);del Ek;eix=eix.reshape(n,H)
ne=len(first);di=first//H;ex=np.array([ins(b,i) for b,i in zip(first%H,di)]);ea,eb=o[ex],o[ex|(1<<di)]
_,cls=np.unique(S.key(lambda v:(np.arange(n)==v).astype(int)),return_inverse=True);N1=sizes(n-1)
print(nm,'orbits',S.m,'edge orbits',ne,'%.0fs'%(time.time()-t0),flush=True)
rem=lambda x,i:((x>>(i+1))<<i)|(x&((1<<i)-1))
sub=[]                                            # submodularity of the one-leaf deletions: e00+e11 <= e01+e10
for i in range(n):
    r=ex[di==i]
    for j in range(n):
        for l in range(j):
            if i in (j,l) or not len(r): continue
            x=r[((r>>j)&1)==((r>>l)&1)];g=lambda y:eix[i,rem(y,i)];qq=np.stack([g(x),g(x^(1<<j)^(1<<l)),g(x^(1<<j)),g(x^(1<<l))],1)
            sub.append(np.concatenate([np.sort(qq[:,:2],1),np.sort(qq[:,2:],1)],1))
sub=np.unique(np.concatenate(sub),axis=0);print(nm,'minor squares',len(sub),'%.0fs'%(time.time()-t0),flush=True);scuts=np.zeros((0,4),int)
Q4=(1<<n)>>2;B2=np.arange(Q4);Fk=[];prs=[(l,i) for l in range(n) for i in range(l+1,n)]
for l,i in prs:
    x=ins(ins(B2,l),i);Fk.append(np.unique(S.key(lambda v:np.full(Q4,2) if v in (i,l) else (x>>v)&1),return_index=True,return_counts=True))
al=np.concatenate([a[0] for a in Fk]);pi=np.repeat(np.arange(len(prs)),[len(a[0]) for a in Fk]);bi=np.concatenate([a[1] for a in Fk]);ct=np.concatenate([a[2] for a in Fk])
uf,ff,inv=np.unique(al,return_index=True,return_inverse=True);nf=len(uf);fw=np.bincount(inv,weights=ct).astype(int)
pp=np.array(prs)[pi[ff]];xf=np.array([ins(ins(b,l),i) for b,(l,i) in zip(bi[ff],pp)]);l_,i_=pp.T;bl=1<<l_;br=1<<i_
fe=np.stack([[eix[i,rem(x,i)] for x,i in zip(xf,i_)],[eix[i,rem(x|(1<<l),i)] for x,i,l in zip(xf,i_,l_)],[eix[l,rem(x,l)] for x,l in zip(xf,l_)],[eix[l,rem(x|(1<<i),l)] for x,i,l in zip(xf,i_,l_)]],1)
_,pc=np.unique(S.key(lambda v:np.array([1 if v in p else 2 for p in prs])),return_inverse=True)
fc=pc[pi[ff]];N2=sizes(n-2);print(nm,'face orbits',nf,'pair classes',pc.max()+1,'%.0fs'%(time.time()-t0),flush=True)
def pairs(P):
    b0=P.nv;P2=LP(b0+nf*K);P2.R,P2.C,P2.V,P2.b,P2.eq,P2.r=P.R,P.C,P.V,P.b,P.eq,P.r
    P2.u=np.concatenate([P.u,np.ones(nf*K,np.int64)]);P2.c=np.concatenate([P.c,np.zeros(nf*K,np.int64)]);P2.c0=P.c0;f=np.arange(nf)
    nu=lambda j:b0+f*K+j-1;mu=lambda e,j:S.m*K+e*K+j-1
    for j in range(1,K+1):
        for c in range(4):
            P2.rows(nf,np.tile(f,2),np.concatenate([nu(j),mu(fe[:,c],j)]),np.repeat([1,-1],nf),0,False)
            if j<K: P2.rows(nf,np.tile(f,2),np.concatenate([nu(j),mu(fe[:,c],j+1)]),np.repeat([-1,1],nf),0,False)
        for c in (0,2): P2.rows(nf,np.tile(f,3),np.concatenate([mu(fe[:,c],j),mu(fe[:,c+1],j),nu(j)]),np.repeat([1,1,-1],nf),1,False)
        for c in range(pc.max()+1):
            z=np.nonzero(fc==c)[0];P2.rows(1,0*z,nu(j)[z],fw[z],int((pc==c).sum())*(sum(N2[j:]) if j<len(N2) else 0),True)
    return P2
def deck(P):
    b0=P.nv;P2=LP(b0+ne*K);P2.R,P2.C,P2.V,P2.b,P2.eq,P2.r=P.R,P.C,P.V,P.b,P.eq,P.r
    P2.u=np.concatenate([P.u,np.ones(ne*K,np.int64)]);P2.c=np.concatenate([P.c,np.zeros(ne*K,np.int64)]);P2.c0=P.c0;e=np.arange(ne)
    mu=lambda j:b0+e*K+j-1;xx=lambda a,j:a*K+j-1
    for j in range(1,K+1):
        for a in (ea,eb):
            P2.rows(ne,np.tile(e,2),np.concatenate([mu(j),xx(a,j)]),np.repeat([1,-1],ne),0,False)
            if j<K: P2.rows(ne,np.tile(e,2),np.concatenate([mu(j),xx(a,j+1)]),np.repeat([-1,1],ne),0,False)
        P2.rows(ne,np.tile(e,3),np.concatenate([xx(ea,j),xx(eb,j),mu(j)]),np.repeat([1,1,-1],ne),1,False)
        for c in range(cls.max()+1):
            z=np.nonzero(cls[di]==c)[0];P2.rows(1,0*z,mu(j)[z],ew[z],int((cls==c).sum())*sum(N1[j:]),True)
    return P2
while time.time()-t0<secs:
    P=deck(lp_levels(S,k,q));P=P if 'nopairs' in sys.argv else pairs(P);
    if len(cuts):
        r=np.arange(len(cuts));P.rows(len(cuts),np.concatenate([r]*(7*K)),np.concatenate([cuts[:,c]*K+j for c in range(7) for j in range(K)]),np.repeat([1]*(4*K)+[-1]*(3*K),len(cuts)),0,False)
    if len(scuts):
        r=np.arange(len(scuts));P.rows(len(scuts),np.concatenate([r]*(4*K)),np.concatenate([S.m*K+scuts[:,c]*K+j for c in range(4) for j in range(K)]),np.repeat([1]*(2*K)+[-1]*(2*K),len(scuts)),0,False)
    val,b=P.solve(1500);x=P.x if hasattr(P,'x') else None
    print(nm,'cuts',len(cuts),'LP',val,'bound',b,'%.0fs'%(time.time()-t0),flush=True)
    if b and b>0: break
    s=P.sol[:S.m*K].reshape(S.m,K).sum(1)
    se=P.sol[S.m*K:(S.m+ne)*K].reshape(ne,K).sum(1);vv=se[sub[:,:2]].sum(1)-se[sub[:,2:]].sum(1);i=np.argsort(-vv)[:6000];i=i[vv[i]>1e-3];print('  minor viol',vv.max(),(vv>1e-3).sum(),flush=True)
    scuts=np.unique(np.concatenate([scuts,sub[i]]),axis=0);nn=len(i)
    new=[]
    for _ in range(12):
        A,B,C,D=cand(1<<18);R=np.stack([o[A],o[B],o[C],o[D],o[A|B],o[A|C],o[A|D]],1);v=s[R[:,:4]].sum(1)-s[R[:,4:]].sum(1)
        i=np.argsort(-v)[:3000];i=i[v[i]>1e-3];new.append(np.concatenate([np.sort(R[i,:4],1),np.sort(R[i,4:],1)],1))
    new=np.unique(np.concatenate(new),axis=0);v=s[new[:,:4]].sum(1)-s[new[:,4:]].sum(1)
    if not len(new) and nn: continue
    if not len(new): print('no violated cut found');break
    new=new[np.argsort(-v)[:4000]];print('  max viol',v.max(),len(new),flush=True);cuts=np.unique(np.concatenate([cuts,new]),axis=0)
