from holes_lp import *
import time
C7=((((((0, 1), 2), 3), 4), 5), 6)
for k,a in ((2,1),(3,3),(4,4)):
    t0=time.time();print(7,k,a,'r=6',solve(C7,[1]*7,(0,1),k,a,'J',loc=6),round(time.time()-t0),flush=True)
print('P-mode n=7',[solve(C7,[1]*7,(0,1),k,a,'P') for k,a in ((1,0),(2,1),(3,3),(4,4))],flush=True)
C8=(((((((0, 1), 2), 3), 4), 5), 6), 7)
print('P-mode n=8',[solve(C8,[1]*8,(0,1),k,a,'P') for k,a in ((1,0),(2,1),(3,2),(4,4))],flush=True)
for T,ch in ((C8,(0,1)),(((((((0, 1), (2, 7)), 3), 4), 5), 6),(5,6)),(((((((0, 1), 2), (3, 7)), 4), 5), 6),(3,7))):
  for k,a in ((2,1),(3,2)):
    t0=time.time();print(8,T,ch,k,a,'r=5,6',solve(T,[1]*8,ch,k,a,'J',loc=5),solve(T,[1]*8,ch,k,a,'J',loc=6),round(time.time()-t0),flush=True)
