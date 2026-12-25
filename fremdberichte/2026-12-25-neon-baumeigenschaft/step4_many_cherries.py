#!/usr/bin/env python3
"""
Schritt 4 (Test bei vielen Kirschen: n = 15, 18, 24):
1. Ablation für die Vermutung (mode P) auf T12x2 (n = 24, k = 7, zwölf Kirschen),
   wo K1 mit -31.943 fällt: K1+E1, K1+F1, K1+F2.
2. Kirschenschritt J★ auf M8c (n = 15, k = 4) sowie den beiden 9-Kirschen-Bäumen
   S9x2 und BAL9x2 (n = 18, k = 5, step=(0,)) in K1 vs. K1+F1+F2(+F3).
"""
import sys, time
sys.path.insert(0, "fremdberichte/2026-12-25-neon-baumeigenschaft")
sys.path.insert(0, "ideenrunde/2-programme")
from big import R
from step2_k1_f123 import build_model, run_objective


def main():
    print("=== 1. Ablation Vermutung (mode P) auf T12x2 (n=24, k=7, a=0) ===", flush=True)
    T12, sz12 = R["T12x2"]
    for lbl, opts in [
        ("K1+E1", dict(add_sub=True, add_e1=True)),
        ("K1+F1", dict(add_sub=True, add_f1=True)),
        ("K1+F2", dict(add_sub=True, add_f2=True)),
    ]:
        t0 = time.time()
        m = build_model(T12, sz12, step=None, mark=False, **opts)
        val, bnd = run_objective(m, sz12, 7, 0, step=None)
        print(f"  [{lbl}] vars={m[3]} rows={m[0].shape[0]}: min={val:.4f} exakte_Schranke={bnd:.4f} ({time.time()-t0:.1f}s)", flush=True)

    print("\n=== 2. Kirschenschritt J★ bei vielen Kirschen / Blöcken (n = 15, 18) ===", flush=True)
    cases = [
        ("M8c", R["M8c"][0], R["M8c"][1], (0, 1), 4, [("K1", dict(add_sub=True)), ("K1+F1+F2", dict(add_sub=True, add_f1=True, add_f2=True))]),
        ("S9x2", R["S9x3"][0], [2] * 9, (0,), 5, [
            ("K1", dict(add_sub=True)),
            ("K1+F2", dict(add_sub=True, add_f2=True)),
            ("K1+F1+F2", dict(add_sub=True, add_f1=True, add_f2=True)),
            ("K1+F1+F2+F3", dict(add_sub=True, add_f1=True, add_f2=True, add_f3=True)),
        ]),
        ("BAL9x2", R["BAL9x2"][0], R["BAL9x2"][1], (0,), 5, [
            ("K1", dict(add_sub=True)),
            ("K1+F1+F2+F3", dict(add_sub=True, add_f1=True, add_f2=True, add_f3=True)),
        ]),
    ]
    for nm, T, sz, st, k, modes in cases:
        n = sum(sz)
        for lbl, opts in modes:
            t0 = time.time()
            m = build_model(T, sz, step=st, mark=True, **opts)
            val, bnd = run_objective(m, sz, k, 0, step=st)
            print(f"  J★ {nm} (n={n}, k={k}, step={st}) [{lbl}]: vars={m[3]} rows={m[0].shape[0]} min={val:.4f} exakte_Schranke={bnd:.4f} ({time.time()-t0:.1f}s)", flush=True)


if __name__ == "__main__":
    main()
