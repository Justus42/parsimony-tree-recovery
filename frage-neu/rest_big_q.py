"""Blocks found by rest_big.py: K=infinity values of F and of Q (version B) for remainder and cherry step at every end, h doublings.
Prints per end: remainder/N, cherry step/N, Q-remainder/N, Q-step/N."""
import sys; from rest_big import *; from compb import quartB,xl,hl
class B: pass
def ql(T,S):
    lv=sorted(lvs(T)); mp={x:i for i,x in enumerate(lv)}; f=lambda t: mp[t] if isinstance(t,int) else (f(t[0]),f(t[1])); g=B(); g.T,g.S,g.m=f(T),f(S),len(lv); return [(tuple((len(s),c) for s,c in X),tuple((len(s),c) for s,c in H),m) for X,H,m in quartB(g)]
def Qn(q,n):
    e=0
    for X,H,m in q:
        v=float(m); l=0
        for s,c in X: p,t=xl(n-s if c else s); v*=p; l+=t
        for s,c in H: p,t=hl(n-s if c else s); v*=p; l+=t
        e+=v*(3*l-(n-8))
    return e
def full(T,S,h):
    lv=sorted(lvs(T)); m=len(lv); b=block(T,S,lv); ctx=[b]
    for _ in range(h-1): ctx.append(glue(J,[ctx[-1],ctx[-1]]))
    q=ql(T,S); c=2**h; n=m*c+1; n0=N(total(b,ctx)); q0=c*Qn(q,n); print('n =',n,' N = %.6g  Q/N = %.4f'%(n0,q0/n0)); 
    for i,j,_ in ends(T):
        ls=[x for x in lv if x not in (i,j)]
        def var(X):
            T2,S2=drop(T,X),drop(S,X); L=[x for x in lv if x not in X]; return N(total(block(T2,S2,L),ctx)), (c-1)*Qn(q,n-len(X))+Qn(ql(T2,S2),n-len(X))
        a,qa=var((i,j)); 
        for l in ls: 
            d,qd=var((i,j,l)); print('  end',(i,j),l,'rest %.6f step %.6f   Q-rest %.6f Q-step %.6f'%((n0-.75*a-.25*d)/n0,(n0-.75*a)/n0,(q0-.75*qa-.25*qd)/n0,(q0-.75*qa)/n0))
if __name__=='__main__':
    T,S=(6,((5,(((2,3),(1,0)),4)),7)),(((5,(4,(7,6))),(1,0)),(3,2))
    for h in (0,1,2,3,4,6): full(T,S,h)
