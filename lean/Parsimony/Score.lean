module

public import Parsimony.Model
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Basic facts about the parsimony score

The minimum in the definition of the score is attained; score 0 means constant; on `A_0(T)` no tree beats
another one.
-/

@[expose] public section

namespace Parsimony.PhyloTree

variable {X : Type*} (T : PhyloTree X)

instance : Finite T.V := T.finite

theorem exists_isExtension (f : Character X) : ∃ g, T.IsExtension f g :=
  ⟨Function.extend T.leaf f fun _ => false, fun x => T.leaf_injective.extend_apply f _ x⟩

variable {T}

theorem score_le {f : Character X} {g : T.V → Bool} (h : T.IsExtension f g) : T.score f ≤ T.changes g :=
  Nat.sInf_le ⟨g, h, rfl⟩

variable (T)

/-- The minimum in the definition of the score is attained. -/
theorem exists_changes_eq_score (f : Character X) : ∃ g, T.IsExtension f g ∧ T.changes g = T.score f :=
  Nat.sInf_mem (s := {m | ∃ g, T.IsExtension f g ∧ T.changes g = m})
    (let ⟨g, hg⟩ := T.exists_isExtension f; ⟨_, g, hg, rfl⟩)

variable {T}

theorem mem_changeSet {g : T.V → Bool} {u v : T.V} :
    s(u, v) ∈ T.changeSet g ↔ T.graph.Adj u v ∧ g u ≠ g v := by
  constructor
  · rintro ⟨a, b, h, hab, hne⟩
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hab, hne⟩
    · exact ⟨hab.symm, hne.symm⟩
  · exact fun h => ⟨u, v, rfl, h⟩

/-- A state that is the same along every edge is the same everywhere, because the tree is connected. -/
theorem const_of_adj {α : Type*} {g : T.V → α} (h : ∀ u v, T.graph.Adj u v → g u = g v) (u v : T.V) :
    g u = g v := by
  obtain ⟨p⟩ := T.isTree.connected.preconnected u v
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (h _ _ hadj).trans ih

theorem score_eq_zero_iff {f : Character X} : T.score f = 0 ↔ ∀ x y, f x = f y := by
  constructor
  · intro h x y
    obtain ⟨g, hg, hc⟩ := T.exists_changes_eq_score f
    rw [h, changes, Set.ncard_eq_zero] at hc
    rw [← hg x, ← hg y]
    refine const_of_adj (fun u v huv => ?_) _ _
    by_contra hne
    have := mem_changeSet.2 ⟨huv, hne⟩
    simp [hc] at this
  · intro h
    have : ∃ b, ∀ x, f x = b := by
      by_cases hX : Nonempty X
      · exact ⟨f hX.some, fun x => h _ _⟩
      · exact ⟨true, fun x => (hX ⟨x⟩).elim⟩
    obtain ⟨b, hb⟩ := this
    have := score_le (T := T) (f := f) (g := fun _ => b) fun x => (hb x).symm
    have h0 : T.changes (fun _ => b) = 0 := by
      rw [changes, Set.ncard_eq_zero, Set.eq_empty_iff_forall_notMem]
      rintro _ ⟨u, v, -, -, hne⟩
      exact hne rfl
    omega

variable [Fintype X]

@[simp] theorem mem_alignment {k : ℕ} {f : Character X} : f ∈ T.alignment k ↔ T.score f = k := by
  simp [alignment]

/-- Without a change there is nothing to compare: all trees have total score 0 on `A_0(T)`. This is why
the conjecture needs `1 ≤ k`. -/
theorem totalScore_alignment_zero (T T' : PhyloTree X) : T'.totalScore (T.alignment 0) = 0 :=
  Finset.sum_eq_zero fun _ hf => score_eq_zero_iff.2 (score_eq_zero_iff.1 (mem_alignment.1 hf))

end Parsimony.PhyloTree

namespace Parsimony

/-- The condition of the conjecture without fractions. -/
theorem le_div_three_iff (k n : ℕ) : (k : ℚ) ≤ ((n : ℚ) - 3) / 3 ↔ 3 * k + 3 ≤ n := by
  rw [le_div_iff₀ (by norm_num), le_sub_iff_add_le]
  constructor <;> intro h
  · have : ((3 * k + 3 : ℕ) : ℚ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  · have : ((3 * k + 3 : ℕ) : ℚ) ≤ n := by exact_mod_cast h
    push_cast at this; linarith

end Parsimony
