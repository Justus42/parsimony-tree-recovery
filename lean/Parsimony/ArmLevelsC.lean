module

public import Parsimony.ArmTables

/-!
# The certificates for the forms

The kernel checks the table of small arms, the closed family, the chain for `a ≥ 8`, and all certificates in
`ArmTables.lean`.
-/

@[expose] public section

namespace Parsimony.Series

open PowerSeries V5

theorem armTab_ok : TabOk armTab := by unfold TabOk; decide +kernel

theorem family_ok : closedOk armTab starts family = true := by decide +kernel

theorem chain_ok : (chain.all fun s => s.ok (family.map Step.fl)) = true := by decide +kernel

theorem chain_at_eight : (chain.all fun s => s.okAt armTab starts 8) = true := by decide +kernel

theorem chain_at_nine : (chain.all fun s => s.okAt armTab starts 9) = true := by decide +kernel

theorem targets_ok : (targets.all fun s => s.ok (family.map Step.fl)) = true := by decide +kernel

/-- The certificates `cs` prove the forms `fs`, changed by `h`, from the forms in `chain`. -/
def conesOk (h : V5 Pl → V5 Pl) (n : ℤ) : List Fixed → List Cone → Bool
  | [], _ => true
  | _ :: _, [] => false
  | s :: fs, c :: cs => c.ok (chain.map Fixed.fl) (h s.F) (s.p - n) && conesOk h n fs cs

theorem conesOk_sound {h : V5 Pl → V5 Pl} {n : ℤ} {fs : List Fixed} {cs : List Cone} (H : conesOk h n fs cs = true) {s : Fixed}
    (hs : s ∈ fs) : ∃ c : Cone, c.ok (chain.map Fixed.fl) (h s.F) (s.p - n) = true := by
  induction fs generalizing cs with
  | nil => simp at hs
  | cons t fs ih =>
    cases cs with
    | nil => simp [conesOk] at H
    | cons c cs =>
      simp only [conesOk, Bool.and_eq_true] at H
      rcases List.mem_cons.1 hs with rfl | hs
      exacts [⟨c, H.1⟩, ih H.2 hs]

theorem chainStep_ok : conesOk (fun F => f1 (f1 F)) 4 chain chainStep = true := by decide +kernel

theorem targetsLarge_ok : conesOk id 0 targets targetsLarge = true := by decide +kernel

end Parsimony.Series
