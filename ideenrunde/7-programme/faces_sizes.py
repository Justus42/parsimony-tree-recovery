"""Flaechen-Systeme K2: smallest lead over all face systems for the most symmetric T with twelve blocks, all blocks of size m, n = 12m = 3k+3.
Uses the unchanged linear program ideenrunde/2-programme/holes2.py (pull request 184).   faces_sizes.py <dir of holes2.py> m [k]"""
import sys
sys.path.insert(0,sys.argv[1])
import holes2
from big import R
m=int(sys.argv[2]); n=12*m; k=int(sys.argv[3]) if len(sys.argv)>3 else n//3-1
if len(sys.argv)>4: holes2.TIGHT=True
print('T12, blocks of',m,'leaves',flush=True); holes2.run(R['T12x2'][0],[m]*12,k,0,tl=1500)
