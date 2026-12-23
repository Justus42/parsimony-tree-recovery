from holes_lp import *
T=(((((0, 1), 2), 3), 4), 5)
val,res,orb,off,lo,hi,t,co,D,const=solve(T,[1]*6,(0,1),3,3,'J',True,want=True)
print(val)
seen=set()
for w in range(3**6):
    o=orb[w]
    if o in seen: continue
    seen.add(o)
    m=res.x[off[o]:off[o+1]]; j=np.arange(lo[o],hi[o]+1)
    e=(m*j).sum()
    if abs(e-t[w])>1e-6: print(''.join('01*'[x] for x in D[:,w]),'t',t[w],'dist',dict((int(a),round(float(b),3)) for a,b in zip(j,m) if b>1e-9),'c',co[o])
