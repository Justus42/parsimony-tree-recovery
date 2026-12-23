"""orbit version for joins of arbitrary clades: python3 gen.py [names]"""
from orb import *
class Join:
    def __init__(s,A,B,same):
        L=A;s.n=A.n+B.n;s.id={};P=[]
        for a in range(len(A.t)):
            for b in range(a if same else 0,len(B.t)): s.id[(a,b)]=len(P);P.append((a,b))
        s.pairs=P
        g=(lambda a,b:s.id[(a,b) if a<=b else (b,a)]) if same else (lambda a,b:s.id[(a,b)])
        s.msg=[];s.t=[];s.w=[];s.up=[];s.up2=[];s.cpl=[]
        for a,b in P:
            u,v=A.msg[a],B.msg[b];s.msg.append(0 if u*v==-1 else (u or v));s.t.append(A.t[a]+B.t[b]+(u*v==-1));s.w.append(A.w[a]*B.w[b]*(2 if same and a!=b else 1))
            d={}
            for x,m in A.up[a].items(): k=g(x,b);d[k]=d.get(k,0)+m
            for x,m in B.up[b].items(): k=g(a,x);d[k]=d.get(k,0)+m
            s.up.append(d);q=set()
            for (i,j,ij) in A.up2[a]: p,r=g(i,b),g(j,b);q.add((min(p,r),max(p,r),g(ij,b)))
            for (i,j,ij) in B.up2[b]: p,r=g(a,i),g(a,j);q.add((min(p,r),max(p,r),g(a,ij)))
            for x in A.up[a]:
                for y in B.up[b]: p,r=g(x,b),g(a,y);q.add((min(p,r),max(p,r),g(x,y)))
            s.up2.append(q);s.cpl.append(g(A.cpl[a],B.cpl[b]))
def build(e):
    if e==1: return Lev()
    a,b=e
    same=(a==b);A=build(a);B=A if same else build(b);return Join(A,B,same)
if __name__=='__main__':
    c=(1,1);q=(c,c);t3=(c,q);o=(q,q)
    import sys
    tests={'14a':(t3,(q,c) if False else (c,(c,q))),'14:3+4':(t3,o),'16:o,o':(o,o),'16:(q,(c,c..))':((t3,t3),q),'16 cat':((((q,c),c),c),t3),'12:t3t3':(t3,t3),'12:q,o':(q,o),'18':((t3,t3),t3),'20:(o,o),q':((o,o),q),'20:oq,o':((q,o),o)}
    for k in sys.argv[1:] or tests:
        t0=time.time();L=build(tests[k]);print(k,L.n,len(L.t),solve(L),round(time.time()-t0,1),flush=True)
