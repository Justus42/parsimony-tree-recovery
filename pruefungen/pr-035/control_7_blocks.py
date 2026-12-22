"""Direct count for the pair with seven blocks of two leaves that breaks the claim at n = 14, k = 4 (n = 3k + 2).  usage: ... own_7.txt"""
import sys

T, S = [[int(x) for x in p.split()] for p in open(sys.argv[1]).read().splitlines()[68].split("|")]


def fitch(post, x):
    st, c = [], 0
    for v in post:
        if v >= 0:
            a, b = 1 << (x >> 2 * v & 1), 1 << (x >> 2 * v + 1 & 1)
        else:
            b, a = st.pop(), st.pop()
        c += not a & b
        st.append(a & b or a | b)
    return c


total = {}
for x in range(1 << 14):
    t = fitch(T, x)
    total[t] = total.get(t, 0) + fitch(S, x) - t
print("T =", T, "\nS =", S, "\nsum over l(f,T)=k of l(f,S)-l(f,T):", dict(sorted(total.items())))
