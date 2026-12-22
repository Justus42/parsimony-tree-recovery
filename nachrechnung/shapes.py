"""Print input lines for bnb / local_search: shapes.py n k"""
import sys
from trees import all_shapes
n, k = map(int, sys.argv[1:3])
for t in all_shapes(n):
    print(k, str(t).replace(" ", ""))
