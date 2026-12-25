#!/usr/bin/env python3
"""
Prüfung von K1 + (F1) + (F2) (und K1 + F1 + F2 + F3) an T12x2 (n = 24, k = 7,
zwölf Kirschen), wo K1 mit -31.943 gefallen ist (und K2 mit >= -0.01 hielt).
"""
import sys, time
sys.path.insert(0, "fremdberichte/2026-12-25-neon-baumeigenschaft")
sys.path.insert(0, "ideenrunde/2-programme")
from big import R
from step2_k1_f123 import build_model, run_objective

def main():
    T, sz = R["T12x2"]
    n = sum(sz); k = 7; a = 0
    for label, opts in [
        ("K1 (Kontrolle)", dict(add_sub=True)),
        ("K1+F1+F2", dict(add_sub=True, add_f1=True, add_f2=True)),
        ("K1+F1+F2+F3", dict(add_sub=True, add_f1=True, add_f2=True, add_f3=True)),
    ]:
        t0 = time.time()
        m = build_model(T, sz, step=None, mark=False, **opts)
        t1 = time.time()
        print(f"[{label}] gebaut in {t1-t0:.1f}s: vars={m[3]}, rows={m[0].shape[0]}, orbits={m[4]}", flush=True)
        val, bnd = run_objective(m, sz, k, a, step=None)
        print(f"[{label}] T12x2 (n={n}, k={k}, a={a}): min_val={val:.4f}, exakte_Schranke={bnd:.4f} ({time.time()-t0:.1f}s)", flush=True)

if __name__ == "__main__":
    main()
