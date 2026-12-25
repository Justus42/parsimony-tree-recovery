#!/usr/bin/env python3
"""
Schritt 3 (Nachweis des Versagens von K1+F1+F2 und K1+F1+F2+F3 auf der
9-Blatt-Raupe bei k = 2, a = 0, direkt am Rand n = 3k + 3 = 9).
"""
import sys, time
sys.path.insert(0, "fremdberichte/2026-12-25-neon-baumeigenschaft")
sys.path.insert(0, "ideenrunde/2-programme")
from step2_k1_f123 import build_model, run_objective


def main():
    T9 = ((((((((0, 1), 2), 3), 4), 5), 6), 7), 8)
    ch = (0, 1)
    for lbl, opts in [
        ("K1+F1+F2", dict(add_sub=True, add_f1=True, add_f2=True, add_f3=False)),
        ("K1+F1+F2+F3", dict(add_sub=True, add_f1=True, add_f2=True, add_f3=True)),
    ]:
        t0 = time.time()
        m = build_model(T9, [1] * 9, step=ch, **opts)
        val, bnd = run_objective(m, [1] * 9, 2, 0, step=ch)
        print(
            f"Raupe n=9 ch=(0,1) k=2 a=0 [{lbl}]: vars={m[3]} rows={m[0].shape[0]} "
            f"min={val:.6f} exakte_Schranke={bnd:.6f} ({time.time()-t0:.1f}s)",
            flush=True,
        )


if __name__ == "__main__":
    main()
