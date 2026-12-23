from holes_lp import *
T=(((((0, 1), 2), 3), 4), 5)
for k in range(1,5):
    a=max(0,(3*k+3-6+1)//2)
    for mode in 'PJ':
        for aa in (a,a+1): print(mode,k,aa,solve(T,[1]*6,(0,1),k,aa,mode), solve(T,[1]*6,(0,1),k,aa,mode,True))
# negative control: n=8,k=2, four cherries, true minimum -2 in mode P (outside the range)
print('control n=8 k=2', solve(((0,1),(2,3),((4,5),(6,7))),[1]*8,(0,1),2,0,'P'), 'blocks', solve(((0,1),(2,3)),[2]*4,(0,1),2,0,'P'))
