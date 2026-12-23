"""one table for ALL given shapes at fixed (n,k): upper bound (tangent cone) for its best eps"""
import sys,time;from cross import *;from full import shapes
n,k=int(sys.argv[1]),int(sys.argv[2]);R=eval(sys.argv[3]);kd=sys.argv[4];ids=eval(sys.argv[5]) if len(sys.argv)>5 else None
S=shapes(n);ids=range(len(S)) if ids is None else ids
t=time.time();sh=[(Shape(S[i],n),k) for i in ids]
r=cross(sh,R,key(kd),tl=540);z=r[2];print(n,k,'shapes',len(sh),'orbits',sum(s.N for s,_ in sh),'R',R,kd,'eps',r[0],'classes',r[1],'%.0fs'%(time.time()-t),flush=True)
