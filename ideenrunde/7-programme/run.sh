#!/bin/sh
# Reproduces the tables of ../7-blocktest.md (about 15 minutes on 4 cores).  Python needs gmpy2; faces_sizes.py needs numpy, scipy, highspy.
cd "$(dirname "$0")"; F="-O3 -march=native -fopenmp -std=c++17"
g++ $F -o /tmp/repeat repeat.cpp; g++ $F -o /tmp/limit limit.cpp; g++ $F -o /tmp/blim bridge_limit.cpp; g++ $F -DFEW -o /tmp/blimf bridge_limit.cpp
g++ $F -o /tmp/bnest bridge_nested.cpp; g++ $F -o /tmp/bsam bridge_sample.cpp
DOT="(((((((0,1),2),3),4),5),6),7) (((((((1,7),2),5),3),0),4),6)"; SW="(((0,1),(2,3)),(4,5)) (((0,1),(4,5)),(2,3))"; Q="(((0,3),2),1) ((0,(3,2)),1) 2,2,2,2"
P6="(5,((3,((0,4),2)),1)) (4,(0,(5,((3,2),1)))) 2,2,2,2,2,2"
P7="(3,(((1,(0,(2,5))),4),6)) (((3,(6,((4,1),0))),2),5) 2,2,2,2,2,2,2"; P8="((1,((((2,(5,3)),7),0),6)),4) (3,(5,(4,((2,(7,(6,0))),1)))) 2,2,2,2,2,2,2,2"
E=ergebnisse
python3 verify.py brute > $E/verify.txt
(python3 verify.py big $DOT 0 24 32 54; python3 verify.py big $SW 0 12 32 64; python3 verify.py big $SW 1 12; python3 verify.py big "((((0,1),(2,3)),(4,5)),6)" "((((0,1),(4,5)),(2,3)),6)" 0 12; python3 verify.py big "((((0,1),(2,3)),(4,5)),(6,7))" "(((0,1),((2,3),(4,5))),(6,7))" 0 9 64) >> $E/verify.txt
/tmp/repeat rand 75 101 3 8 3 12 84 0 > $E/random.txt; /tmp/repeat rand 75 102 3 6 3 12 100 1 >> $E/random.txt; /tmp/repeat rand 40 103 3 4 12 32 100 0 >> $E/random.txt
(/tmp/repeat one x $DOT 1 0 1 2 4 8 12; /tmp/repeat one $DOT 1 0 24 32 54 96 192; /tmp/repeat one $DOT 1 1 24 54 96) > $E/dot.txt
(/tmp/repeat one $SW 1 0 4 12 32 64 128 256; /tmp/repeat one $SW 1 1 12 32 64 128; /tmp/repeat one $Q 0 3 6 12 24 48 96 192 384) > $E/tight.txt
(/tmp/limit one $DOT 1 0 0 5 10 20; /tmp/limit one $SW 1 0 4 7 10 14 20; /tmp/limit one $Q 0 0 5 10 20; for b in 4 5 6 7 8; do /tmp/limit climb 15 9 $b 0 25 1; done; /tmp/limit climb 15 9 6 1 200 1; /tmp/limit climb 10 9 4 2 5 0) > $E/omega.txt
(/tmp/repeat climb 15 9 8 1 0 bvp 80 0; /tmp/repeat climb 15 9 4 7 0 bvp 100 1; /tmp/repeat climb 15 9 5 4 0 bvp 100 1; /tmp/repeat climb 15 9 6 4 0 bv 100 1; /tmp/repeat climb 15 9 5 12 0 bv 150 1) > $E/climb_bv.txt
(for a in "6 1 0 chalf 60 1" "8 1 0 chalf 90 1" "5 2 0 chalf 60 1" "6 2 0 chalf 60 1" "7 2 1 chalf 80 1" "6 6 0 chalf 120 1" "5 24 0 chalf 200 1"; do /tmp/repeat climb 15 9 $a; done) > $E/climb_chalf.txt
(for a in "6 3 0 jstarK 60 1" "7 6 0 jstarK 120 1" "5 24 0 jstarK 200 1"; do /tmp/repeat climb 15 9 $a; done) > $E/climb_jstar.txt
(/tmp/blim one $P6 0 3 6 20; /tmp/blim one $P7 0 3 6 20; /tmp/blim one $P8 0 3 6 20; /tmp/blim one $Q 5 10 20; /tmp/blim one $DOT 1 3 6 20; for b in 4 5 6 7; do /tmp/blim climb 14 1 $b 20 1; done; /tmp/blim climb 40 4 8 20 1; /tmp/blimf climb 45 4 9 20 1; /tmp/repeat one $P6 0 1 2 4 8 16 32 64) > $E/bridge_blocks.txt
(/tmp/bnest "(5,((3,((0,4),2)),1))" "(4,(0,(5,((3,2),1))))" 2 3; /tmp/bnest "(((0,3),2),1)" "((0,(3,2)),1)" 2 5) > $E/bridge_nested.txt
(/tmp/bsam 60 2 6000 2; /tmp/bsam 240 2 4000 2; /tmp/bsam 960 2 2000 2; /tmp/bsam 3000 2 500 2; /tmp/bsam 12000 2 60 3; /tmp/bsam 60000 2 8 3; /tmp/bsam 480 1 4000 2; /tmp/bsam 120 4 4000 2) > $E/bridge_large.txt
/tmp/repeat one $Q 0 4 16 64 256 > $E/bvplus.txt
# faces: python3 faces_sizes.py ../2-programme m   for m = 1, 2, 3, 4, 6 (two minutes each) > ergebnisse/faces.txt
