# J* split at given pairs: for every cherry {i,j} of T: J = W1(e) + Pos ; report range violations of J, W1, Pos (exact ints)
import sys
from base import *
from math import comb
def chain(n):
    T=(0,1)
    for l in range(4,n): T=(T,l)
    T=(T,(2,3))
    S=((0,(2,3)),1)
    for l in range(4,n): S=(S,l)
    return T,S
PAIRS={
 13:("(0,(((((1,((3,8),12)),2),7),5),(4,(((6,9),11),10))))","(0,(((((1,((3,(8,(6,9))),12)),2),7),5),(4,(11,10))))"),
 15:("(14,((7,8),(3,((5,(13,11)),((2,(((12,(4,(0,1))),9),10)),6)))))","(14,(((4,(8,7)),(0,1)),(3,(((13,11),5),(6,(2,(10,(9,12))))))))"),
 22:("(21,((((((((0,1),18),7),8),6),12),9),((((((((((((2,3),17),11),19),14),10),15),13),16),5),4),20)))","(21,((9,(12,(6,((7,(((((3,2),1),(0,18)),(11,17)),(14,19))),8)))),(((((13,(10,15)),16),5),4),20)))"),
}
def poly_of(vals,w,K):
    P=np.zeros(K,dtype=np.int64); np.add.at(P,vals,w); return P
def check(G,n,c,kmax):
    bad=[]
    for k in range(1,kmax+1):
        a0=max(0,-(-(3*k+c-n)//2))
        for a in (a0,a0+1,a0+2):
            v=sum(comb(a,i)*2**i*int(G[k-i]) for i in range(0,k+1) if a>=i and k-i<len(G))
            if v<0: bad.append((k,a,v))
    return bad
def ratio_min(G,D,n,c,kmax):
    best=None
    for k in range(1,kmax+1):
        a0=max(0,-(-(3*k+c-n)//2))
        a=a0
        g=sum(comb(a,i)*2**i*int(G[k-i]) for i in range(0,k+1) if a>=i)
        d=sum(comb(a,i)*2**i*int(D[k-i]) for i in range(0,k+1) if a>=i)
        if d>0:
            q=g/d
            if best is None or q<best[0]: best=(q,k,a)
    return best
def run(T,S,n,kmax):
    t=fitch_all(T,n).astype(np.int16); s=fitch_all(S,n).astype(np.int16)
    K=n+3
    D=poly_of(t,(s-t).astype(np.int64),K)
    print("n",n,"D[1..6]",list(D[1:7]))
    arrT=t.reshape([2]*n); arrS=s.reshape([2]*n)
    for (i,j) in cherries(T,n):
        ax=lambda q:n-1-q
        # T-j, S-j  (min over j)
        Tj=arrT.min(axis=ax(j)); Sj=arrS.min(axis=ax(j))
        # in reduced arrays, axis for i: positions shift if i<j? axes ordered bit n-1..0 ; removing axis ax(j)
        ai=ax(i) if ax(i)<ax(j) else ax(i)-1
        t0=Tj.min(axis=ai); s0=Sj.min(axis=ai)
        tstar=(Tj.take(0,axis=ai)==Tj.take(1,axis=ai))
        d0=(s0-t0).astype(np.int64)
        t0f=t0.reshape(-1).astype(np.int64); d0f=d0.reshape(-1); st=tstar.reshape(-1)
        D0=poly_of(t0f,d0f,K)
        W1=poly_of(np.where(st,t0f,t0f+1),d0f,K)
        J=D-D0-2*np.concatenate([[0],D0[:-1]])
        Pos=J-W1
        bj,bw,bp=check(J,n,3,kmax),check(W1,n,3,kmax),check(Pos,n,3,kmax)
        rJ=ratio_min(J,D,n,3,kmax); rW=ratio_min(W1,D,n,3,kmax); rP=ratio_min(Pos,D,n,3,kmax)
        print(f" cherry {(i,j)}: J bad {bj[:2]} W1 bad {bw[:2]} Pos bad {bp[:2]} | min J/val {rJ} W1/val {rW} Pos/val {rP}")
n=int(sys.argv[1]); kmax=int(sys.argv[2])
if n in PAIRS:
    T=eval(PAIRS[n][0]); S=eval(PAIRS[n][1])
else:
    T,S=chain(n)
run(T,S,n,kmax)
