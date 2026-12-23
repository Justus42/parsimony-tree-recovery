#!/bin/bash
# single pairs, evaluated by low_rest ($1 = path of the program): the worst pair of order 2 with a longer common chain at
# leaf 4, the order 1 family, and finds of earlier, longer runs that the table in the report quotes
python3 - <<'P' | while read n j T S; do echo "n=$n order $j: $("$1" $n 1 1 1 $j $T $S | tr '\n' ' ')"; done
T="(13,(4,(((8,5),((((0,9),(3,12)),(6,7)),(2,11))),(1,10))))"; S="(13,(4,((((2,11),((5,8),(7,6))),((1,10),(3,12))),(0,9))))"
for L in (0,2,4,8,16,24):
    a="4"
    for i in range(L): a="(%s,%d)"%(a,14+i)
    print(14+L,2,T.replace("(13,(4,","(13,(%s,"%a),S.replace("(13,(4,","(13,(%s,"%a))
for n in (10,12,15,20,30,40):
    t="(0,1)"; s="((0,(2,3)),1)"
    for x in range(4,n): t="(%s,%d)"%(t,x)
    for x in range(4,n-1): s="(%s,%d)"%(s,x)
    print(n,1,"(%s,(2,3))"%t,"(%s,%d)"%(s,n-1))
print(17,1,"(16,(7,(6,(12,((((4,(11,((((9,((1,(2,15)),13)),8),5),0))),14),3),10)))))","(16,((15,2),(7,(6,((10,((14,(4,(11,((5,(8,((13,1),9))),0)))),3)),12)))))")
print(22,2,"(21,(8,((((0,13),((5,18),(2,15))),9),(11,((((4,17),((((1,14),(7,20)),(6,19)),(3,16))),12),10)))))","(21,(8,(((((((5,18),(7,20)),((2,15),(1,14))),((0,13),(6,19))),((3,16),9)),((12,11),10)),(4,17))))")
P
