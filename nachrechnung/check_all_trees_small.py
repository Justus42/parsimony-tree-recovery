"""Claim 3, plain enumeration: every shape T against every labelled tree, n = 6..N."""
import sys
from formula import predicted
from trees import *

N = int(sys.argv[1]) if len(sys.argv) > 1 else 9
print("n k shape_index  trees  better_than_T  equal_to_T(excluding T)  in_range  min_excess  min_excess_NNI")
for n in range(6, N + 1):
    C = Characters(n)
    # one state fixed at leaf 0: complementary characters have equal change number
    half = C.full ^ C.one[0]
    trees = [(C.change_masks(u), u) for u in all_trees(n)] if n <= 8 else None
    for idx, t in enumerate(all_shapes(n)):
        A = C.classes(t)
        me = splits(t)
        ks = range(1, len(A)) if n <= 8 else range(1, (n - 3) // 3 + 2)
        sub = {k: A[k] & half for k in ks}
        res = {k: [0, 0, 1 << 60] for k in ks}
        count = 0
        it = trees if trees else ((C.change_masks(u), u) for u in all_trees(n))
        for masks, u in it:
            count += 1
            for k in ks:
                d = sum((m & sub[k]).bit_count() for m in masks) - k * sub[k].bit_count()
                if d < res[k][2] and splits(u) != me:
                    res[k][2] = d
                if d < 0:
                    res[k][0] += 1
                elif d == 0 and splits(u) != me:
                    res[k][1] += 1
        quads = [[len(leaves(s)) for s in (*x, *y)] for x, y in edges(t)
                 if not isinstance(x, int) and not isinstance(y, int)]
        for k in ks:
            better, equal, gap = res[k]
            print(n, k, idx, count, better, equal, "yes" if 3 * k <= n - 3 else "no",
                  2 * gap, min(predicted(q, k) for q in quads), flush=True)
