module

public import Parsimony.Flip

/-!
# The bound (D) with an additional 1

`card_add_down_add_one_le`: if `v ≥ 1` and `n > 4v`, then `n + d + 1 ≤ u + 4v`. This is Lemma 1 of
`schranke-4-25k/BEWEIS.md`. The bound itself is known, see The-Anh Vu-Le,
https://github.com/vltanh/phylogenetics-open-questions, commit a657f5f; the proof is our own. It repeats the
induction over cherries of `sum_message_le` for one character, with a flag that says whether a subtree already
contains a change.
-/

@[expose] public section

namespace Parsimony

namespace PhyloTree

/-- The table with a flag. First entry: does the subtree contain a change? Then the message that it receives and the
one that it sends. A subtree without a change does not send `none`; these entries are only there to have a total
function. -/
def flagTable : Bool → Option Bool → Option Bool → ℤ
  | false, some a, some r => if r = a then 0 else 2
  | true, some a, some r => if r = a then -1 else 2
  | false, none, some _ => 1
  | true, none, some _ => 0
  | _, some _, none => -1
  | _, none, none => 0

theorem flagTable_join : ∀ (m r s : Option Bool) (g g' : Bool),
    flagTable g (join m s) r + flagTable g' (join m r) s ≤
      4 * clash r s + flagTable (g || g' || decide (clash r s ≠ 0)) m (join r s) := by decide

theorem le_flagTable : ∀ (p : Option Bool) (r : Bool),
    (if p = some r then 0 else 1) + (if p = some !r then 1 else 0) ≤ flagTable false p (some r) := by decide

/-- **Induction over cherries** with flags: `g j` says that the leaf `j` stands for a subtree with a change. -/
theorem sum_message_flag_le (n : ℕ) :
    ∀ {X : Type*} [Fintype X] [DecidableEq X] (T : PhyloTree X), Fintype.card X = n + 2 →
      ∀ (f : X → Option Bool) (g : X → Bool) (i : X) (p : Option Bool), ∃ G : Bool,
        (∀ j, j ≠ i → g j = true → G = true) ∧
        (T.partialScore (Function.update f i none) ≠ 0 → G = true) ∧
        ∑ j ∈ Finset.univ.erase i, flagTable (g j) (T.message (Function.update f i p) j) (f j) ≤
          4 * T.partialScore (Function.update f i none) + flagTable G p (T.message f i) := by
  induction n with
  | zero =>
    intro X _ _ T hX f g i p
    have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    obtain ⟨j, hj⟩ := exists_ne i
    have hu : Finset.univ.erase i = {j} := by
      refine (Finset.eq_of_subset_of_card_le (by simpa using hj) ?_).symm
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hX]; simp
    refine ⟨g j, fun j' hj' h => ?_, ?_, ?_⟩
    · have : j' ∈ ({j} : Finset X) := hu ▸ Finset.mem_erase.2 ⟨hj', Finset.mem_univ _⟩
      rwa [← Finset.mem_singleton.1 this]
    · rw [partialScore_of_card_eq_two hX hj, Function.update_self]
      simp
    · rw [hu, Finset.sum_singleton, message_of_card_eq_two hX hj,
        message_of_card_eq_two hX hj.symm, partialScore_of_card_eq_two hX hj, Function.update_self,
        Function.update_self]
      simp
  | succ n ih =>
    intro X _ _ T hX f g i p
    obtain ⟨x, y, v, h⟩ := T.exists_isCherry (by omega)
    -- The case that `i` is the leaf `x` of the cherry.
    have key : ∀ {x y : X} {v : T.V}, T.IsCherry x y v → ∃ G : Bool,
        (∀ j, j ≠ x → g j = true → G = true) ∧
        (T.partialScore (Function.update f x none) ≠ 0 → G = true) ∧
        ∑ j ∈ Finset.univ.erase x, flagTable (g j) (T.message (Function.update f x p) j) (f j) ≤
          4 * T.partialScore (Function.update f x none) + flagTable G p (T.message f x) := by
      intro x y v h
      have hcard := card_ne_add_one y
      obtain ⟨G, hG1, hG2, this⟩ :=
        ih (contract h) (by omega) (joinAt f x y) (fun z => g z.1) ⟨x, h.ne⟩ (join p (f y))
      set r := (contract h).message (joinAt f x y) ⟨x, h.ne⟩ with hr
      have hscore : T.partialScore (Function.update f x none) =
          (contract h).partialScore (Function.update (joinAt f x y) ⟨x, h.ne⟩ none) + clash r (f y) := by
        rw [partialScore_contract h, joinAt_update_left h.ne,
          Function.update_self, Function.update_of_ne h.ne.symm, partialScore_update, ← hr]
        rw [clash_comm none, clash_none_right, show join none (f y) = f y from rfl]
        omega
      refine ⟨G || g y || decide (clash r (f y) ≠ 0), fun j hj hgj => ?_, fun h0 => ?_, ?_⟩
      · by_cases hjy : j = y
        · subst hjy; simp [hgj]
        · simp [hG1 ⟨j, hjy⟩ (fun e => hj (congrArg Subtype.val e)) hgj]
      · by_cases h1 : clash r (f y) = 0
        · simp [hG2 (by omega)]
        · simp [h1]
      have hs : ∑ j ∈ Finset.univ.erase x, flagTable (g j) (T.message (Function.update f x p) j) (f j) =
          flagTable (g y) (join r p) (f y) +
          ∑ j ∈ Finset.univ.erase (⟨x, h.ne⟩ : {z : X // z ≠ y}),
            flagTable (g j.1)
              ((contract h).message (Function.update (joinAt f x y) ⟨x, h.ne⟩ (join p (f y))) j)
              (joinAt f x y j) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨h.ne.symm, Finset.mem_univ y⟩)]
        congr 1
        · rw [message_right h, joinAt_update_left h.ne, message_update_self, Function.update_self]
        · refine Finset.sum_bij' (fun j hj => ⟨j, (Finset.mem_erase.1 hj).1⟩) (fun j _ => j.1) ?_ ?_ ?_ ?_ ?_
          · intro j hj; simpa [Subtype.ext_iff] using (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
          · intro j hj; simpa [Subtype.ext_iff, j.2] using hj
          · intro j hj; rfl
          · intro j hj; rfl
          · intro j hj
            have hjy := (Finset.mem_erase.1 hj).1
            have hjx := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
            rw [message_contract h _ hjx hjy, joinAt_update_left h.ne]
            simp [joinAt, hjx]
      have hT := flagTable_join p r (f y) G (g y)
      rw [hs, message_left h, ← hr, hscore, join_comm r p]
      push_cast
      linarith
    by_cases hix : i = x
    · subst hix; exact key h
    by_cases hiy : i = y
    · subst hiy; exact key h.symm
    have hcard := card_ne_add_one y
    set F := joinAt f x y with hF
    set γ : {z : X // z ≠ y} → Bool :=
      fun z => if z.1 = x then g x || g y || decide (clash (f x) (f y) ≠ 0) else g z.1 with hγ
    obtain ⟨G, hG1, hG2, this⟩ := ih (contract h) (by omega) F γ ⟨i, hiy⟩ p
    have hγx : γ ⟨x, h.ne⟩ = (g x || g y || decide (clash (f x) (f y) ≠ 0)) := by simp [hγ]
    have hGx := hG1 ⟨x, h.ne⟩ (fun e => hix (congrArg Subtype.val e).symm)
    rw [hγx] at hGx
    have hscore : T.partialScore (Function.update f i none) = clash (f x) (f y) +
        (contract h).partialScore (Function.update F ⟨i, hiy⟩ none) := by
      rw [partialScore_contract h, joinAt_update_of_ne f hix hiy, Function.update_of_ne (Ne.symm hix),
        Function.update_of_ne (Ne.symm hiy)]
    refine ⟨G, fun j hj hgj => ?_, fun h0 => ?_, ?_⟩
    · by_cases hjx : j = x
      · subst hjx; exact hGx (by simp [hgj])
      by_cases hjy : j = y
      · subst hjy; exact hGx (by simp [hgj])
      · exact hG1 ⟨j, hjy⟩ (fun e => hj (congrArg Subtype.val e)) (by simpa [hγ, hjx] using hgj)
    · by_cases h1 : clash (f x) (f y) = 0
      · exact hG2 (by omega)
      · exact hGx (by simp [h1])
    set q := fun j => flagTable (γ j) ((contract h).message (Function.update F ⟨i, hiy⟩ p) j) (F j) with hq
    have hFx : F ⟨x, h.ne⟩ = join (f x) (f y) := by simp [hF, joinAt]
    set m := (contract h).message (Function.update F ⟨i, hiy⟩ p) ⟨x, h.ne⟩ with hm
    have hs : ∑ j ∈ Finset.univ.erase i, flagTable (g j) (T.message (Function.update f i p) j) (f j) +
          flagTable (γ ⟨x, h.ne⟩) m (join (f x) (f y)) =
        flagTable (g x) (join m (f y)) (f x) + flagTable (g y) (join m (f x)) (f y) +
          ∑ j ∈ Finset.univ.erase (⟨i, hiy⟩ : {z : X // z ≠ y}), q j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨Ne.symm hix, Finset.mem_univ x⟩),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨h.ne.symm,
          Finset.mem_erase.2 ⟨Ne.symm hiy, Finset.mem_univ y⟩⟩),
        ← Finset.add_sum_erase _ q (Finset.mem_erase.2 ⟨fun e => hix (congrArg Subtype.val e).symm,
          Finset.mem_univ (⟨x, h.ne⟩ : {z : X // z ≠ y})⟩)]
      have e1 : q ⟨x, h.ne⟩ = flagTable (γ ⟨x, h.ne⟩) m (join (f x) (f y)) := by rw [hq, ← hFx]
      have e2 : ∑ j ∈ ((Finset.univ.erase i).erase x).erase y,
            flagTable (g j) (T.message (Function.update f i p) j) (f j) =
          ∑ j ∈ (Finset.univ.erase (⟨i, hiy⟩ : {z : X // z ≠ y})).erase ⟨x, h.ne⟩, q j := by
        refine Finset.sum_bij' (fun j hj => ⟨j, (Finset.mem_erase.1 hj).1⟩) (fun j _ => j.1) ?_ ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
          simp [Subtype.ext_iff, hj.2.1, hj.2.2]
        · intro j hj; simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Subtype.ext_iff] at hj
          simp [hj.1, hj.2, j.2]
        · intro j hj; rfl
        · intro j hj; rfl
        · intro j hj
          have hjy := (Finset.mem_erase.1 hj).1
          have hjx := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
          rw [message_contract h _ hjx hjy, joinAt_update_of_ne f hix hiy]
          simp [hq, hγ, hF, joinAt, hjx]
      rw [e1, e2, message_left h, message_right h, joinAt_update_of_ne f hix hiy, ← hF, ← hm,
        Function.update_of_ne (Ne.symm hix), Function.update_of_ne (Ne.symm hiy)]
      ring
    have hT := flagTable_join m (f x) (f y) (g x) (g y)
    rw [← hγx] at hT
    rw [hscore, message_contract h f hix hiy, ← hF]
    push_cast
    linarith

variable {X : Type*} [DecidableEq X] [Fintype X] {T : PhyloTree X} {f : Character X}

/-- `n + d(f) + 1 ≤ u(f) + 4 v(f)`, that is `u - d ≥ n - 4v + 1`, if `f` is not constant and `n > 4 v(f)`. -/
theorem card_add_down_add_one_le (hf : T.score f ≠ 0) (hn : 4 * T.score f < Fintype.card X) :
    Fintype.card X + T.down f + 1 ≤ T.up f + 4 * T.score f := by
  have hX : 2 ≤ Fintype.card X := by omega
  have hu : 0 < T.up f := by have := T.card_add_down_le (f := f) hX; omega
  obtain ⟨i, hi⟩ := Finset.card_pos.1 hu
  have hi := (T.score_flip_eq_add_one_iff f i).1 (Finset.mem_filter.1 hi).2
  obtain ⟨n, hn'⟩ := Nat.exists_eq_add_of_le' hX
  obtain ⟨G, -, hG, h⟩ := sum_message_flag_le n T hn' (full f) (fun _ => false) i (full f i)
  rw [Function.update_eq_self] at h
  have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ.erase i) =>
    le_flagTable (T.message (full f) j) (f j)
  rw [Finset.sum_add_distrib] at h1
  have h2 := T.down_eq_sum f
  have h2' := T.card_sub_up f
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h2 h2'
  have h3 := T.score_eq_rest f i
  rw [hi] at h h2 h2' h3
  have h4 : ∀ b : Bool, clash (some b) (some b) = 0 ∧ flagTable true (some b) (some b) = -1 ∧
      ¬ (some b = some !b) := by decide
  rw [(h4 _).1] at h3
  rw [hG (by omega), show full f i = some (f i) from rfl, (h4 _).2.1] at h
  rw [ite_eq_right (h4 _).2.2] at h2
  rw [ite_eq_left rfl] at h2'
  zify at h3 ⊢
  linarith

end PhyloTree

end Parsimony
