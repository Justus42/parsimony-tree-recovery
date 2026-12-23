"""Does P_Q in the case S° = T° depend only on the multiset of block sizes of each arm (like every quantity of the arm
automaton in j-stern-gleich, whose steps commute)?  All trees R with N leaves (one per shape), all places p, q1, q2.
Groups the configurations by (sorted block sizes of each arm) and by (far block, sorted rest); counts groups with more than
one value of P_Q.  Positive control: the lead D = Delta(T,S) itself must show no such group (N = 4, 5).
usage: python3 reihenfolge.py"""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "induktionsannahme"))
import sgleich as G, verify as V
from collections import defaultdict
def arms_seq(R, places):
    t = {v: list(a) for v, a in R.items()}; seg = {}
    for i,(u,v) in enumerate(places):
        key=frozenset((u,v)); a,b=seg.get(key,(u,v)); m=('m',i)
        t[a]=[m if x==b else x for x in t[a]]; t[b]=[m if x==a else x for x in t[b]]; t[m]=[a,b]; seg[key]=(m,b)
    def path(a,b):
        st=[[a]]
        while st:
            P=st.pop()
            if P[-1]==b: return P
            st+=[P+[y] for y in t[P[-1]] if y not in P]
    def size(v,p): return 1 if len(t[v])==1 and not isinstance(v,tuple) else sum(size(w,v) for w in t[v] if w!=p)
    P01,P02,P12=path(('m',0),('m',1)),path(('m',0),('m',2)),path(('m',1),('m',2))
    c=next(v for v in P01 if v in P02 and v in P12)
    out=[]
    for i in range(3):
        Q=path(('m',i),c); s=[]
        for r,v in enumerate(Q[:-1]):
            for w in t[v]:
                if w not in (Q[r+1], Q[r-1] if r else None): s.append(size(w,v))
        out.append(tuple(s))
    return out
for N, what in ((4, 'D'), (5, 'D'), (4, 'Q'), (5, 'Q'), (6, 'Q')):
    grp=defaultdict(set); grp2=defaultdict(set)
    for R in G.all_trees(N):
        E=sorted({tuple(sorted((u,v))) for u in R for v in R[u]})
        for p in E:
          for q1 in E:
            for q2 in E:
                if q1==q2==p: continue
                T={v:list(w) for v,w in R.items()}; u,v=p
                T[u]=[900 if x==v else x for x in T[u]]; T[v]=[900 if x==u else x for x in T[v]]
                T[900]=[u,v,901]; T[901]=[900,N,N+1]; T[N]=[901]; T[N+1]=[901]
                S={v:list(w) for v,w in R.items()}; G.insert(S,q1,N,902); e2=q2 if q2!=q1 else (902,q1[1]); G.insert(S,e2,N+1,903)
                a=arms_seq(R,[p,q1,q2])
                pq=tuple(V.PQ(T,S,set(range(N+2)))[:8]) if what=='Q' else tuple(V.lead_parts(T,S,N,N+1,N+2)[0])
                grp[tuple(tuple(sorted(x)) for x in a)].add(pq)
                grp2[tuple((x[:1],tuple(sorted(x[1:]))) for x in a)].add(pq)
    print(what, 'N =', N,'multiset classes',len(grp),'ambiguous',sum(len(s)>1 for s in grp.values()),'| far+multiset classes',len(grp2),'ambiguous',sum(len(s)>1 for s in grp2.values()))
    for k,s in grp.items():
        if len(s)>1: print('  e.g.',k,len(s)); break
