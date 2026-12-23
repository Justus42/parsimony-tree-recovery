# control: choose C just below what an actually reachable state needs -> the statement is false -> must be rejected
import json,random
from check_certs import *
L=[l for l in open(CERTS).read().split('\n')[:-1] if '"m": null' not in l]
random.seed(2); L=random.sample([l for l in L if json.loads(l)['tag'][0]=='ball'],150)
st=[]
for s in itertools.product((1,2),repeat=3):
    for g in GAPS:
        st.append((coords(act('gap',g,compose(((0,1),2),((0,2),1),[blk(x) for x in s]))),sum(s)+sum(g)))
acc=rej=skip=0; tr=0; ratios=[]
for l in L:
    c=json.loads(l); ops=parse(c['tag'][1]); M=matrix(ops); d=leaves(ops); f,g,mj,W,C=c['target']
    img=[([sum((fmpz_poly(list(M[i][j]))*v[j] for j in range(5)),NIL) for i in range(5)],n+d) for v,n in st if n<=9]
    lo,hi=0,C      # smallest C valid on the images of the start states
    ok=lambda x: all(bound(v,n,(f,g,mj,W,x)) for v,n in img)
    assert ok(C)
    if ok(0): skip+=1; continue
    while hi-lo>1:
        mid=(lo+hi)//2
        if ok(mid): hi=mid
        else: lo=mid
    ratios.append(hi/C); c['target'][4]=lo; r=check(json.dumps(c))
    if isinstance(r[0],str): rej+=1
    else: acc+=1
print('false statements accepted',acc,'rejected',rej,'skipped (C=0 already true)',skip,'max needed/C',max(ratios))
