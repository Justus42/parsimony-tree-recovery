"""Controls for mincut.cpp / flows.cpp: they must reject.  usage: controls.py DIR-WITH-BINARIES-AND-SHAPES TABLES"""
import glob, random, re, subprocess, sys, os
D, T = sys.argv[1], sys.argv[2]; rng = random.Random(3); os.makedirs(D + "/ctl", exist_ok=True)
run = lambda *a: subprocess.run(a, capture_output=True, text=True)
# 1. tables for (n+1, k) cut down to n, for all pairs of shapes: pairs with a real counterexample or tie must not be accepted
def cut(f, n, k, M):
    L = n // 2; ls = open(f).read().split("\n"); out = [f"{n} {k} " + " ".join(ls[0].split()[2:])]
    for l in ls[1:]:
        a = l.split()
        if not a or a[0] in "TS": continue
        if a[0] == "g": out.append(" ".join(a[:L + 1]))
        elif all(int(x) <= L for x in a[1:4]) and (a[0] == "p" or 1 <= int(a[3]) + int(a[4]) <= L): out.append(l)
    idx = " ".join(map(str, range(M))); o = f"{D}/ctl/cut{n}_{os.path.basename(f)}"; open(o, "w").write("\n".join(out + ["T " + idx, "S " + idx]) + "\n"); return o
for n, k, src in ((8, 2, "n9"), (11, 3, "n12")):
    M = len(open(f"{D}/s{n}.txt").readlines()); fs = [cut(f, n, k, M) for f in sorted(glob.glob(f"{T}/{src}/*"))]
    print(run(f"{D}/mincut", f"{D}/s{n}.txt", "1", *fs).stdout)
# 2. one entry of a good table changed
for f in ("n15/au15_c69d82130e.txt", "n16/au16_49.txt", "n15/ax15_b00e871030.txt"):
    if not os.path.exists(f"{T}/{f}"): continue
    ls = open(f"{T}/{f}").read().split("\n"); Q = int(ls[0].split()[2])
    for kind in "gpqr":
        c = [i for i, l in enumerate(ls) if l.startswith(kind) and (kind == "g" or int(l.split()[3]) >= 5)]
        if not c: continue
        i = rng.choice(c); a = ls[i].split(); j = 4 if kind == "g" else -1; a[j] = str(int(a[j]) + rng.choice((-1, 1)) * Q // (1 if kind in "gp" else 10)); m = list(ls); m[i] = " ".join(a); o = f"{D}/ctl/bad.txt"; open(o, "w").write("\n".join(m))
        r = run(f"{D}/mincut", f"{D}/s15.txt", "1", o).stdout.split("\n")[1]; print(f"{f}: '{ls[i][:40]}' -> '{m[i][:40]}':", r)
# 3. flow tables
b = open(f"{T}/ft15_3").read()
for x, y in (("o 0 1 15400", "o 0 1 13000"), ("o 2 3 43400", "o 2 3 40000"), ("f 0 2 1 2162317", "f 0 2 1 2100000"), ("100000 1000000 89576", "100000 1000000 99576")):
    assert x in b; open(f"{D}/ctl/ft", "w").write(b.replace(x, y)); print(f"ft15_3 with {y}:", run(f"{D}/flows", f"{D}/s15.txt", "1", f"{D}/ctl/ft").stdout.split("\n")[1:4])
