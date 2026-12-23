from holes_lp import *
assert [len(alltrees(b)) for b in (4,5,6)]==[3,15,105]
T=(((((0, 1), 2), 3), 4), 5)
for k,a in ((3,3),(4,5),(5,6)):
    print(k,a,[solve(T,[1]*6,(0,1),k,a,'J',loc=r) for r in (0,4,5,6)])
