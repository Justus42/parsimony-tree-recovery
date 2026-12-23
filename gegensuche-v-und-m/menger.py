"""Second method for the counterexample: length = number of edge disjoint paths joining leaves of different colour (Menger),
found by augmenting paths.  Only colourings with t <= 3 are needed for F_0, F_1, F_2; they are the cut sets of at most 3 edges."""
import itertools, sys
from fractions import Fraction as Q
from vlib import cherry
def graph(t,n):
    adj={}; c=[n]
    def go(t):
        if isinstance(t,int): adj.setdefault(t,[]); return t
        v=c[0]; c[0]+=1; adj[v]=[]
        for x in t: u=go(x); adj[v].append(u); adj[u].append(v)
        return v
    a,b=go(t[0]),go(t[1]); adj[a].append(b); adj[b].append(a); return adj
def flow(adj,n,one):             # unit capacity per edge and direction with cancellation = undirected edge disjoint paths
    f=set(); val=0
    while True:
        prev={x:None for x in one}; st=list(one); end=None
        while st and end is None:
            x=st.pop()
            for y in adj[x]:
                if y in prev or (x,y) in f: continue
                prev[y]=x
                if y<n and y not in one: end=y; break
                st.append(y)
        if end is None: return val
        y=end
        while prev[y] is not None:
            x=prev[y]
            if (y,x) in f: f.discard((y,x))
            else: f.add((x,y))
            y=x
        val+=1
def main(T,S,n):
    A,B=graph(T,n),graph(S,n); full=(1<<n)-1; sides=[]
    for u in A:
        for v in A[u]:
            if u<v:
                seen={u,v}; st=[v]; m=0
                while st:
                    x=st.pop(); m|=(1<<x) if x<n else 0
                    for y in A[x]:
                        if y not in seen: seen.add(y); st.append(y)
                sides.append(m)
    cols=set()
    for k in (1,2,3):
        for c in itertools.combinations(sides,k):
            m=0
            for x in c: m^=x
            cols.add(m if not m&1 else m^full)
    cols.discard(0); D=[0]*4; N=[0]*4
    for m in cols:
        one=[i for i in range(n) if m>>i&1]; t=flow(A,n,set(one)); assert t<=3; N[t]+=1; D[t]+=flow(B,n,set(one))-t
    r=list(itertools.accumulate(D[1:])); a0,a1=8-n,11-n; F=[r[0],r[1]+a0*r[0],r[2]+a1*r[1]+Q(a0*(a0+4),2)*r[0]]; e=n-2
    print("n",n,"colourings by t",N[1:],"D/2",D[1:],"r",r,"F",[str(x) for x in F],"F1/b1",Q(F[1],e),"F2/b2",F[2]/Q(e*(e+4),2)); return F
if __name__=="__main__":
    n=int(sys.argv[1]) if len(sys.argv)>1 else 20; T,S,_=cherry(n); F=main(T,S,n); assert F[2]/Q((n-2)*(n+2),2)>Q(F[1],n-2); print("V fails at K = 1")
