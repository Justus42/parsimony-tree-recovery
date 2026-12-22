"""Positive control: certs.py must reject damaged certificates. Usage: python3 -I mutate.py certificates.json certs.py"""
import json, sys, copy, subprocess, tempfile, random
D = json.load(open(sys.argv[1])); rng = random.Random(3)
def run(d):
    with tempfile.NamedTemporaryFile("w", suffix=".json") as f:
        json.dump(d, f); f.flush()
        return subprocess.run([sys.executable, "-I", sys.argv[2], f.name], capture_output=True, text=True)
def m(name, fn):
    d = copy.deepcopy(D); fn(d); r = run(d); print("rejected" if r.returncode else "NOT REJECTED", name)
def e1(d): c = rng.choice([c for c in d["tables"][2]["cells"] if c[2] > 50000]); c[2] -= 3000
def e2(d): d["tables"][0]["eps"] += 50
def e3(d): d["growth"][5]["G"][0] -= 1000000
def e4(d): d["growth"][7]["points"][3][1] += 20000
def e5(d): w = d["growth"][9]["weights"][40]; w = max(w, key=lambda x: x[1]); w[1] //= 2
def e6(d): d["cells"].pop(20)
def e7(d): d["cells"][13]["A"] = "3/8"
def e8(d): d["cells"][12]["u"], d["cells"][12]["d"] = d["cells"][12]["d"], d["cells"][12]["u"]
def e9(d): d["cells"][-1]["to"] = "3/10"
def e10(d): [c for c in d["tables"][4]["cells"] if len(c) == 6 and c[0] == 0][0][4] -= 20000
for n, f in (("table value lowered", e1), ("epsilon raised", e2), ("growth factor lowered", e3), ("point moved", e4), ("weight halved", e5),
             ("cell removed", e6), ("threshold A changed", e7), ("u/d swapped", e8), ("last cell shortened", e9), ("slope lowered", e10)): m(n, f)
