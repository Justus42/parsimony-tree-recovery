"""averages S(P) over sign cubes: for which pairs a,b in P is S(P)+S(P-a-b) <= S(P-a)+S(P-b)?  floating point. matchings.py N"""
# sign-cube averages S(P), P a set of disjoint dominoes [i,i+1], 1<=i<=n-2 (leaf i trigger, i+1 free letter)
from cone import *
import itertools,sys
def words(n,P):
    out=[]
    for c in itertools.product((0,1),repeat=len(P)):
        x=0;ref=0;i=1;it=iter(c);
        while i<n:
            if i in P: x|=(1-ref)<<i;ref=next(it);x|=ref<<(i+1);i+=2
            else: x|=ref<<i;i+=1
        out.append(x)
    return out
if __name__=='__main__':
    n=int(sys.argv[1]);C=Cone(n);m=C.S.m;e=lambda i:np.eye(1,m,i)[0];sg=[(e(i),1.) for i in C.single]
    vec=lambda P:np.bincount([C.S.o[x] for x in words(n,P)],minlength=m)/2.**len(P)
    Ps=[P for r in range(n//2+1) for P in itertools.combinations(range(1,n-1),r) if all(b-a>=2 for a,b in zip(P,P[1:]))]
    v={P:vec(P) for P in Ps}
    for P in Ps: assert all(C.t[C.S.o[x]]==len(P) for x in words(n,P))
    print(n,'Mengen',len(Ps));bad=0;tot=0
    for P in Ps:
        if len(P)>=2:
            for a,b in itertools.combinations(P,2):
                pa=tuple(z for z in P if z!=a);pb=tuple(z for z in P if z!=b);pp=tuple(z for z in pa if z!=b)
                r=C.mini(v[pa]+v[pb]-v[P]-v[pp],[],sg,ub=n);tot+=1
                if r<-1e-6:
                    bad+=1
                    if bad<40: print('  verletzt',P,'ohne',a,b,round(r,3),flush=True)
    print('verletzt',bad,'von',tot)
