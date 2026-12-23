"""Theorem D read word for word on explicit trees with 8 to 13 leaves (graph.py of ../pr-088, only the required number of
free vertices is 1 instead of 2): all 2^n characters, conjecture, P+ and P^(U_j) >= 0.  usage: literal.py pairs"""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'pr-088'))
import graph
from multiprocessing import Pool
SRC = open(graph.__file__).read()
assert SRC.count('o[0] - p[-1] > 2 or p[0] - o[-1] > 2') == 1
exec(compile(SRC.replace('o[0] - p[-1] > 2 or p[0] - o[-1] > 2', 'o[0] - p[-1] > 1 or p[0] - o[-1] > 1').split("if __name__")[0], graph.__file__, 'exec'))
if __name__ == '__main__':
    with Pool(4) as p: q = [x for x in p.imap_unordered(job, [(i, 'A') for i in range(int(sys.argv[1]))], chunksize=8) if x]
    print('theorem D literally: pairs', len(q), 'by number of exchanges', {k: sum(x[1] == k for x in q) for k in range(1, 6)}, '| conjecture violated', sum(not x[2] for x in q),
          '| P+ fails', sum(x[3] is not True for x in q), '(only single exchange, 8 leaves:', all(x[1] == 1 and x[5] == 8 for x in q if x[3] is not True), ') | some P^(U_j) negative', sum(not x[4] for x in q))
