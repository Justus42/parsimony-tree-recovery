"""big seed seconds: exact R for large pairs of three kinds; checks V, V with exponents 2n, n^2/4, n^2/2, n^2, M, P+, (R)."""
import random,sys,time
from vlib import *
def cat(l):
    t=l[0]
    for x in l[1:]: t=(t,x)
    return t
def lanes(R,n):                  # strongly different: leaves dealt at random to a few caterpillars, separately for T and S
    def tree(q):
        L=[[] for _ in range(q)]; p=R.random()
        for i in range(n): L[R.randrange(q) if R.random()<p or i%q>=q else i%q].append(i)
        L=[cat(x) for x in L if x]; R.shuffle(L); return cat(L) if len(L)>1 else L[0]
    q=R.choice([1,1,2]); return tree(q),tree(R.choice([2,3,3])),list(range(n))
def movers(R,n):                 # a common chain of leaves and cherries, a few blocks sit elsewhere in S
    k=R.choice([1,1,2,2,3]); ids=iter(range(n)); mv=[]
    for _ in range(k): mv.append(next(ids) if R.random()<.4 else (next(ids),next(ids)))
    ch=[]; rest=list(ids)
    pc=R.choice([0,0,.3,1])
    while rest: ch.append((rest.pop(0),rest.pop(0)) if len(rest)>1 and R.random()<pc else rest.pop(0))
    def tree():
        slots={}; end=R.random()<.6
        for m in mv: slots.setdefault(R.choice([0,len(ch)-1]) if end else R.randrange(len(ch)),[]).append(m)
        u=[]
        for i,x in enumerate(ch):
            for m in slots.get(i,[]): x=(x,m) if isinstance(x,int) or R.random()<.5 else ((x[0],m),x[1])
            u.append(x)
        return cat(u)
    fl=lambda t:[t] if isinstance(t,int) else fl(t[0])+fl(t[1]); return tree(),tree(),[i for x in mv+ch for i in fl(x)]
def main(seed,secs):
    R=random.Random(seed); t0=time.time(); cnt={}; low={}; need_=[]
    from expo import need
    while time.time()-t0<secs:
        kind=R.choice([lanes,movers]); n=R.randrange(16,26) if R.random()<.6 else R.randrange(26,70); T,S,o=kind(R,n)
        if R.random()<.5: T,S=S,T
        D=delta(T,S,o)
        if not any(D): continue
        r=rlist(D); K=30; f=F(r,n,K); key=(kind.__name__,"n<=25" if n<=25 else "n>25"); c=cnt.setdefault(key,dict(pairs=0,V=0,e2n=0,n2_4=0,n2_2=0,n2=0,M=0,Pplus=0,R=0)); c['pairs']+=1
        if min(f)<=0: c['Pplus']+=1; print("P+ FAILS",T,S,flush=True); continue
        for nm,e in (('V',n-2),('e2n',2*n),('n2_4',n*n//4),('n2_2',n*n//2),('n2',n*n)): c[nm]+=bool(rises(f,e))
        m=Q(M(r,n),sum(r)); c['M']+=m<=0; c['R']+=any((j+1)*r[j+1]>2*(n-5-j)*r[j] for j in range(len(r)-1))
        if key not in low or m<low[key][0]: low[key]=(m,n,T,S)
        q=[need(f,k) for k in range(8)]; need_.append((max(q)/n**2,n,max(q),q.index(max(q)),key[0],str(f[:4]) and [str(x) for x in f[:4]],T,S))
    for k,c in sorted(cnt.items()): print(k,c,"smallest M %.3f n=%d"%(float(low[k][0]),low[k][1]))
    need_.sort(key=lambda x:-x[0]); [print("needed e/n^2 %.3f n=%d e=%d at K=%d %s F=%s"%x[:6],x[6] if x[1]<26 else "",x[7] if x[1]<26 else "") for x in need_[:4]]
if __name__=="__main__": main(int(sys.argv[1]),float(sys.argv[2]))
