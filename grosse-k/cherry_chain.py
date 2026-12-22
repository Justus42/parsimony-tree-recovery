"""cherry_chain.py M   input lines for limit_search: caterpillar of M cherries and one infinite block"""
import sys

m = int(sys.argv[1])
t = 0
for i in range(1, m + 1):
    t = (t, i)
for a in range(m // 2 + 1):
    print(",".join(map(str, [2] * a + [0] + [2] * (m - a))), str(t).replace(" ", ""))
