"""Bounds for all shapes with n leaves and given k, to compare with the true minima from pairs.cpp and nni.cpp. usage: controls.py n k1,k2,.."""
import sys,os
from lp import *
os.makedirs('oc',exist_ok=True)
n=int(sys.argv[1]);ks=[int(x) for x in sys.argv[2].split(',')]
for i,s in enumerate(shapes(n)):
    P=Prob(s,n);r=[]
    for k in ks:
        for md in ('mean','levels'):
            v,b=P.solve(k,md,f'oc/{n}_{k}_{i}.bin');r.append(f'k={k} {md} {b.split("bound ")[1] if b else b}')
    print(n,'T%d'%i,'; '.join(r),flush=True)
