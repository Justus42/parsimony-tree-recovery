module

public import Parsimony.SuitableCherry

/-!
# If removing a cherry never costs too much, the conjecture holds

Theorem 1 (Satz 1) of `jede-kirsche/BERICHT.md`, as an implication. **Its hypothesis is open.**

* `lead T S`: the polynomial whose coefficient at `z ^ k` is the total score of `S` minus that of `T` on `A_k(T)`.
* `CherryStep T S T' S'`: the inequality J* for one cherry; `T'` and `S'` are `T` and `S` without its two leaves.
* `StepForEveryCherry`: J*, for all pairs of trees and every cherry of the first one. Open.
* `StepForSomeCherry`: the same for at least one suitable cherry, and only for trees that are not composed of at most six
  common subtrees. Open, and it follows from J* (`stepForSomeCherry_of_every`).
* `conjecture_of_stepForSomeCherry`, `conjecture_of_stepForEveryCherry`: Fischer's Conjecture 2 follows from either.

The paper proof starts the induction with up to eight common subtrees. Here it starts with six
(`pStarFor_five`, `pStarFor_six`), so nothing but J* is assumed.
-/

@[expose] public section

universe u v

namespace Parsimony

open Polynomial Finset

namespace PhyloTree

variable {X : Type u}

/-! ## The statement -/

open Classical in
/-- `Δ(T, S)`: the sum of `(l(f, S) - l(f, T)) z ^ l(f, T)` over all characters `f`. -/
noncomputable def lead [Fintype X] (T S : PhyloTree X) : ℤ[X] :=
  ∑ f : Character X, C ((S.score f : ℤ) - T.score f) * Polynomial.X ^ T.score f

/-- **The inequality J\*** for the trees `T`, `S` with `n` leaves and the trees `T'`, `S'`, which are meant to be `T` and `S`
without the two leaves of a cherry of `T`: if `k ≥ 1` and `n + 2 a ≥ 3 k + 3`, then the coefficient of `z ^ k` in
`(1 + 2 z) ^ a * (Δ(T, S) - (1 + 2 z) * Δ(T', S'))` is not negative. -/
def CherryStep {Y : Type v} [Fintype X] [Fintype Y] (T S : PhyloTree X) (T' S' : PhyloTree Y) : Prop :=
  ∀ k a : ℕ, 1 ≤ k → 3 * k + 3 ≤ Fintype.card X + 2 * a →
    0 ≤ ((1 + 2 * Polynomial.X) ^ a * (T.lead S - (1 + 2 * Polynomial.X) * T'.lead S')).coeff k

/-- The exceptional pairs of trees: 8 leaves, and every leaf is in a cherry that both trees have. If the trees are different,
they are composed of four common cherries. -/
def FourPairs [Fintype X] (T S : PhyloTree X) : Prop :=
  Fintype.card X = 8 ∧ ∀ x, ∃ y p p', T.IsCherry x y p ∧ S.IsCherry x y p'

end PhyloTree

open PhyloTree

open Classical in
/-- **J\*** (open): for all trees `T`, `S` that are not the same and **every** cherry `i`, `j` of `T`, the inequality `CherryStep`
holds for `T` and `S` without `i` and `j`. -/
def StepForEveryCherry : Prop :=
  ∀ (X : Type u) [Fintype X] (T S : PhyloTree X), ¬ T.Same S → ∀ i j p, T.IsCherry i j p →
    ∀ T' S', T.IsWithout i j T' → S.IsWithout i j S' → T.CherryStep S T' S'

open Classical in
/-- **The weaker hypothesis** (open): if `T` and `S` have at least 7 leaves, are not the same and are not composed of at most six
common rooted subtrees, then `T` has **at least one** cherry `i`, `j` for which the inequality `CherryStep` holds, and
without `i` and `j` the trees are neither the same nor an exceptional pair. -/
def StepForSomeCherry : Prop :=
  ∀ (X : Type u) [Fintype X] (T S : PhyloTree X), 7 ≤ Fintype.card X → ¬ T.Same S → ¬ T.ComposedOf S 6 →
    ∃ i j p T' S', T.IsCherry i j p ∧ T.IsWithout i j T' ∧ S.IsWithout i j S' ∧ ¬ T'.Same S' ∧ ¬ T'.FourPairs S' ∧
      T.CherryStep S T' S'

namespace PhyloTree

variable {X : Type u}

/-! ## The coefficients of `lead` -/

section Lead

variable [Fintype X]

theorem coeff_lead (T S : PhyloTree X) (k : ℕ) :
    (T.lead S).coeff k = (S.totalScore (T.alignment k) : ℤ) - T.totalScore (T.alignment k) := by
  classical
  rw [lead, finsetSum_coeff, totalScore, totalScore, Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
  have h : T.alignment k = univ.filter fun f => T.score f = k := by ext f; simp [alignment]
  rw [h, sum_filter]
  refine sum_congr rfl fun f _ => ?_
  rw [coeff_C_mul, coeff_X_pow]
  by_cases h : T.score f = k
  · simp [h]
  · simp [h, Ne.symm h]

theorem lead_eq_excess [DecidableEq X] (T S : PhyloTree X) : T.lead S = T.excess S fun _ => 0 := by
  ext k; rw [coeff_lead, coeff_excess_zero]

theorem Same.lead_eq_zero {T S : PhyloTree X} (h : T.Same S) : T.lead S = 0 := by
  classical
  exact sum_eq_zero fun f _ => by rw [h.score_eq]; simp

/-- What J* says for `a = 0`, in terms of total scores: `D_k(T, S) ≥ D_k(T', S') + 2 D_{k-1}(T', S')`, if `n ≥ 3 k + 3`. -/
theorem CherryStep.le {Y : Type v} [Fintype Y] {T S : PhyloTree X} {T' S' : PhyloTree Y} (h : T.CherryStep S T' S') {k : ℕ}
    (hn : 3 * (k + 1) + 3 ≤ Fintype.card X) :
    ((S'.totalScore (T'.alignment (k + 1)) : ℤ) - T'.totalScore (T'.alignment (k + 1))) +
        2 * ((S'.totalScore (T'.alignment k) : ℤ) - T'.totalScore (T'.alignment k)) ≤
      (S.totalScore (T.alignment (k + 1)) : ℤ) - T.totalScore (T.alignment (k + 1)) := by
  have := h (k + 1) 0 (by omega) (by omega)
  rw [pow_zero, one_mul, coeff_sub, add_mul, one_mul, coeff_add, coeff_two_X_mul, coeff_lead, coeff_lead, coeff_lead] at this
  linarith

/-- It is enough to have the inequality for the smallest admissible `a`, if one has it for all `k`. -/
theorem cherryStep_of_smallest {Y : Type v} [Fintype Y] {T S : PhyloTree X} {T' S' : PhyloTree Y}
    (h : ∀ k a : ℕ, 1 ≤ k → 3 * k + 3 ≤ Fintype.card X + 2 * a → (a = 0 ∨ Fintype.card X + 2 * a ≤ 3 * k + 4) →
      0 ≤ ((1 + 2 * Polynomial.X) ^ a * (T.lead S - (1 + 2 * Polynomial.X) * T'.lead S')).coeff k) : T.CherryStep S T' S' := by
  have h0 : ∀ a, ((1 + 2 * Polynomial.X) ^ a * (T.lead S - (1 + 2 * Polynomial.X) * T'.lead S')).coeff 0 = 0 := fun a => by
    classical
    rw [mul_coeff_zero, coeff_sub, mul_coeff_zero (1 + 2 * Polynomial.X), lead_eq_excess, lead_eq_excess, coeff_zero_excess,
      coeff_zero_excess]
    simp
  intro k
  induction k with
  | zero => intro a hk; omega
  | succ k ihk =>
    intro a
    induction a with
    | zero => intro hk hn; exact h _ 0 hk hn (.inl rfl)
    | succ a iha =>
      intro hk hn
      by_cases hs : Fintype.card X + 2 * (a + 1) ≤ 3 * (k + 1) + 4
      · exact h _ _ hk hn (.inr hs)
      · have h1 := iha hk (by omega)
        have h2 : 0 ≤ ((1 + 2 * Polynomial.X) ^ a * (T.lead S - (1 + 2 * Polynomial.X) * T'.lead S')).coeff k := by
          rcases Nat.eq_zero_or_pos k with rfl | hk'
          · rw [h0]
          · exact ihk a hk' (by omega)
        rw [pow_succ', mul_assoc, add_mul, one_mul, coeff_add, coeff_two_X_mul]
        linarith

end Lead

/-! ## The start of the induction: at most six common subtrees -/

section Start

/-- The leaf `z` stands for a single leaf in a common cherry of single leaves, or for a subtree with two leaves. -/
def Paired (T S : PhyloTree X) (t : X → ℕ) (z : X) : Prop :=
  t z ≤ 1 ∧ (t z = 0 → ∃ w p p', t w = 0 ∧ T.IsCherry z w p ∧ S.IsCherry z w p')

theorem paired_of_contract [DecidableEq X] {T S : PhyloTree X} {x y : X} {p : T.V} {p' : S.V} (h : T.IsCherry x y p)
    (h' : S.IsCherry x y p') {t : X → ℕ} (H : ∀ z, (contract h).Paired (contract h') (addSize t x y) z) (z : X) :
    T.Paired S t z := by
  have hx := (H ⟨x, h.ne⟩).1
  simp only [addSize, ite_true] at hx
  by_cases hzy : z = y
  · subst hzy; exact ⟨by omega, fun _ => ⟨x, p, p', by omega, h.symm, h'.symm⟩⟩
  by_cases hzx : z = x
  · subst hzx; exact ⟨by omega, fun _ => ⟨y, p, p', by omega, h, h'⟩⟩
  obtain ⟨h1, h2⟩ := H ⟨z, hzy⟩
  simp only [addSize, hzx, ite_false] at h1 h2
  refine ⟨h1, fun h0 => ?_⟩
  obtain ⟨w, q, q', hw, hq, hq'⟩ := h2 h0
  have hwx : w.1 ≠ x := fun e => by simp [e] at hw
  simp only [hwx, ite_false] at hw
  exact ⟨w, q.1, q'.1, hw, h.of_contract hq hzx hwx, h'.of_contract hq' hzx hwx⟩

/-- `ComposedOf.exists_small`, and what it means if all remaining subtrees have two leaves. -/
theorem ComposedOf.exists_small_paired {m : ℕ} : ∀ (n : ℕ) {X₀ : Type u} [Fintype X₀] [DecidableEq X₀] (T S : PhyloTree X₀)
    (t : X₀ → ℕ), Fintype.card X₀ = n + m → T.ComposedOf S m → (∃ σ, T.partialScore σ ≠ S.partialScore σ) →
    ∃ (Y : Type u) (_ : Fintype Y) (_ : DecidableEq Y) (T' S' : PhyloTree Y) (t' : Y → ℕ), Fintype.card Y = m ∧
      (∃ σ, T'.partialScore σ ≠ S'.partialScore σ) ∧ ∑ y, (t' y + 1) = ∑ x, (t x + 1) ∧ T.excess S t = T'.excess S' t' ∧
      ((∀ y, T'.Paired S' t' y) → ∀ x, T.Paired S t x)
  | 0, X₀, _, _, T, S, t, hn, _, hne => ⟨X₀, _, _, T, S, t, by omega, hne, rfl, rfl, id⟩
  | n + 1, X₀, _, _, T, S, t, hn, hc, hne => by
    obtain ⟨x, y, p, p', h, h', hc'⟩ := hc.exists_contract (by omega)
    have hcard := card_ne_add_one y
    obtain ⟨σ, hσ⟩ := hne
    obtain ⟨Y, i1, i2, T', S', t', h1, h2, h3, h4, h5⟩ := ComposedOf.exists_small_paired n (contract h) (contract h')
      (addSize t x y) (by omega) hc'
      ⟨joinAt σ x y, fun e => hσ (by rw [partialScore_contract h, partialScore_contract h', e])⟩
    exact ⟨Y, i1, i2, T', S', t', h1, h2, h3.trans (sum_addSize h.ne t), (excess_contract h h' t).trans h4,
      fun H => paired_of_contract h h' (h5 H)⟩

/-- `exists_noCommonCherry`, and what it means if all remaining subtrees have two leaves. -/
theorem exists_noCommonCherry_paired : ∀ (n : ℕ) {Y : Type u} [Fintype Y] [DecidableEq Y] (T S : PhyloTree Y) (t : Y → ℕ),
    Fintype.card Y = n + 4 → (∃ σ, T.partialScore σ ≠ S.partialScore σ) →
    ∃ (Y' : Type u) (_ : Fintype Y') (_ : DecidableEq Y') (T' S' : PhyloTree Y') (t' : Y' → ℕ), 4 ≤ Fintype.card Y' ∧
      Fintype.card Y' ≤ n + 4 ∧ T'.NoCommonCherry S' ∧ (∃ σ, T'.partialScore σ ≠ S'.partialScore σ) ∧
        ∑ y, (t' y + 1) = ∑ y, (t y + 1) ∧ T.excess S t = T'.excess S' t' ∧
        ((∀ y, T'.Paired S' t' y) → ∀ x, T.Paired S t x) := by
  intro n
  induction n with
  | zero =>
    intro Y _ _ T S t hY hne
    refine ⟨Y, _, _, T, S, t, by omega, by omega, fun x y p p' h h' => ?_, hne, rfl, rfl, id⟩
    obtain ⟨σ, hσ⟩ := hne
    have hcard := card_ne_add_one y
    exact hσ (by rw [partialScore_contract h, partialScore_contract h',
      partialScore_eq_of_card_three (by omega) (contract h) (contract h')])
  | succ n ih =>
    intro Y _ _ T S t hY hne
    by_cases hcc : T.NoCommonCherry S
    · exact ⟨Y, _, _, T, S, t, by omega, by omega, hcc, hne, rfl, rfl, id⟩
    · unfold NoCommonCherry at hcc
      push Not at hcc
      obtain ⟨x, y, p, p', h, h'⟩ := hcc
      have hcard := card_ne_add_one y
      obtain ⟨σ, hσ⟩ := hne
      obtain ⟨Y', i1, i2, T', S', t', h1, h2, h3, h4, h5, h6, h7⟩ := ih (contract h) (contract h') (addSize t x y) (by omega)
        ⟨joinAt σ x y, fun e => hσ (by rw [partialScore_contract h, partialScore_contract h', e])⟩
      exact ⟨Y', i1, i2, T', S', t', h1, by omega, h3, h4, h5.trans (sum_addSize h.ne t), (excess_contract h h' t).trans h6,
        fun H => paired_of_contract h h' (h7 H)⟩

/-- P* for at most six leaves that stand for common subtrees. -/
theorem pStar_of_card_le_six {Y : Type u} [Fintype Y] [DecidableEq Y] (T S : PhyloTree Y) (t : Y → ℕ) (h4 : 4 ≤ Fintype.card Y)
    (h6 : Fintype.card Y ≤ 6) (hne : ∃ σ, T.partialScore σ ≠ S.partialScore σ)
    (hex : ∑ y, (t y + 1) = 8 → ¬ ∀ y, T.Paired S t y) : PStar (T.excess S t) (∑ y, (t y + 1)) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' h4
  obtain ⟨Z, _, _, T', S', t', h1, h2, h3, h5, h7, h8, h9⟩ := exists_noCommonCherry_paired n T S t hn hne
  rw [h8, ← h7]
  by_cases hZ : Fintype.card Z = 4
  · refine pStar_four hZ h5 h3 t' fun ht => hex ?_ (h9 fun y => ⟨(ht y).le, fun e => by rw [ht y] at e; omega⟩)
    rw [← h7]; simp [ht, hZ]
  · refine pStar_of_small le_rfl (fun _ => False) (fun t ht _ => ?_) (fun _ _ _ _ => ⟨id, id⟩) t' id
    obtain h | h : Fintype.card Z = 5 ∨ Fintype.card Z = 6 := by omega
    · exact pStarFor_five Z T' S' t h h3 h5 ht
    · exact pStarFor_six Z T' S' t h h3 h5 ht

/-- **P\* for at most six common subtrees**, except for the exceptional pairs. -/
theorem pStar_of_composedOf_six [Fintype X] {T S : PhyloTree X} (h4 : 4 ≤ Fintype.card X) (hne : ¬ T.Same S) (h : T.ComposedOf S 6)
    (hex : ¬ T.FourPairs S) : PStar (T.lead S) (Fintype.card X) := by
  classical
  have hd := exists_partialScore_ne hne (by omega)
  have hpair : (∀ x, T.Paired S (fun _ => 0) x) → Fintype.card X = 8 → False := fun H h8 =>
    hex ⟨h8, fun x => let ⟨w, p, p', _, h1, h2⟩ := (H x).2 rfl; ⟨w, p, p', h1, h2⟩⟩
  have hsum : ∑ x : X, ((fun _ => 0) x + 1) = Fintype.card X := by simp
  rw [lead_eq_excess]
  by_cases h6 : 6 ≤ Fintype.card X
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' h6
    obtain ⟨Y, _, _, T', S', t', h1, h2, h3, h5, h7⟩ := h.exists_small_paired n T S (fun _ => 0) hn hd
    rw [h5, ← hsum, ← h3]
    exact pStar_of_card_le_six T' S' t' (by omega) (by omega) h2 fun h8 H => hpair (h7 H) (by rw [← hsum, ← h3, h8])
  · have := pStar_of_card_le_six T S (fun _ => 0) h4 (by omega) hd fun h8 H => hpair H (by rw [← hsum, h8])
    rwa [hsum] at this

end Start

/-! ## The induction -/

/-- J* and P* for the smaller trees give P* for the larger ones. Removing two leaves and raising `a` by one keeps
`n + 2 a`, so nothing is lost at the boundary. -/
theorem CherryStep.pStar {Y : Type v} [Fintype X] [Fintype Y] {T S : PhyloTree X} {T' S' : PhyloTree Y} (h : T.CherryStep S T' S')
    (hc : Fintype.card Y + 2 = Fintype.card X) (h' : PStar (T'.lead S') (Fintype.card Y)) :
    PStar (T.lead S) (Fintype.card X) := by
  intro a k hk hn
  have h1 := h k a hk hn
  have h2 := h' (a + 1) k hk (by omega)
  have h3 : (1 + 2 * Polynomial.X) ^ a * T.lead S = (1 + 2 * Polynomial.X) ^ a * (T.lead S - (1 + 2 * Polynomial.X) * T'.lead S') +
      (1 + 2 * Polynomial.X) ^ (a + 1) * T'.lead S' := by ring
  rw [h3, coeff_add]
  omega

/-- Trees with at most six leaves are composed of at most six common subtrees. -/
theorem composedOf_six_of_card_le [Fintype X] (h2 : 2 ≤ Fintype.card X) (h6 : Fintype.card X ≤ 6) (T S : PhyloTree X) :
    T.ComposedOf S 6 :=
  composedOf_of_cherries (m := 0) Fin.elim0 Fin.elim0 (fun s => s.elim0) (fun s => s.elim0) (fun s => s.elim0) (fun s => s.elim0)
    h2 (by omega)

/-- **Positive control: J* holds for all trees with 4 or 5 leaves.** Without a cherry, there is only one tree. -/
theorem cherryStep_of_card_le_five {Y : Type v} [Fintype X] [Fintype Y] {T S : PhyloTree X} {T' S' : PhyloTree Y}
    (h4 : 4 ≤ Fintype.card X) (h5 : Fintype.card X ≤ 5) (hc : Fintype.card Y + 2 = Fintype.card X) (hne : ¬ T.Same S) :
    T.CherryStep S T' S' := by
  have hs : T'.Same S' := by
    by_contra hs
    obtain ⟨f, -, h2⟩ := exists_score_one_two_le (by omega) hs
    obtain ⟨a, b, hab, ha, hb⟩ := exists_two (by omega) h2 true
    obtain ⟨c, d, hcd, hc', hd⟩ := exists_two (by omega) h2 false
    have h := Finset.card_le_univ (Finset.cons a (Finset.cons b (Finset.cons c {d} (by simpa using hcd))
      (by simp [ne_of_state hb hc', ne_of_state hb hd])) (by simp [hab, ne_of_state ha hc', ne_of_state ha hd]))
    simp only [Finset.card_cons, Finset.card_singleton] at h
    omega
  intro k a hk hn
  have h := pStar_of_composedOf_six h4 hne (composedOf_six_of_card_le (by omega) (by omega) T S)
    (fun h => by have := h.1; omega) a k hk hn
  rw [hs.lead_eq_zero, mul_zero, sub_zero]
  exact h.le

/-- **P\* for all pairs of trees**, except for the exceptional ones, if there always is a suitable cherry. -/
theorem pStar_of_stepForSomeCherry (H : StepForSomeCherry.{u}) (n : ℕ) : ∀ {X : Type u} [Fintype X] (T S : PhyloTree X),
    Fintype.card X = n → 4 ≤ n → ¬ T.Same S → ¬ T.FourPairs S → PStar (T.lead S) n := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X _ T S hX hn hne hex
    subst hX
    by_cases h6 : T.ComposedOf S 6
    · exact pStar_of_composedOf_six hn hne h6 hex
    · have h7 : 7 ≤ Fintype.card X := by
        by_contra hcon
        exact h6 (composedOf_six_of_card_le (by omega) (by omega) T S)
      obtain ⟨i, j, p, T', S', hc, -, -, h1, h2, h3⟩ := H X T S h7 hne h6
      have hcard := card_without hc.ne
      exact h3.pStar hcard (ih _ (by omega) T' S' rfl (by omega) h1 h2)

/-- **Theorem 1 from the weaker hypothesis.** For `k ≥ 1` and `n ≥ 3 k + 3` the tree `T` has a smaller score on `A_k(T)` than every
other tree `S`. -/
theorem totalScore_lt_of_stepForSomeCherry (H : StepForSomeCherry.{u}) {X : Type u} [Fintype X] {T S : PhyloTree X} {k : ℕ}
    (hk : 1 ≤ k) (hn : 3 * k + 3 ≤ Fintype.card X) (hne : ¬ T.Same S) :
    T.totalScore (T.alignment k) < S.totalScore (T.alignment k) := by
  by_cases hex : T.FourPairs S
  · have := hex.1
    obtain rfl : k = 1 := by omega
    exact T.isUniqueMPTree_one (by omega) S hne
  · have := pStar_of_stepForSomeCherry H _ T S rfl (by omega) hne hex 0 k hk (by omega)
    rw [pow_zero, one_mul, coeff_lead] at this
    omega

/-! ## J* gives a suitable cherry -/

section Suitable

variable [Fintype X] {T S : PhyloTree X} {i j : X} {T' S' : PhyloTree {z : X // z ≠ i ∧ z ≠ j}}

omit [Fintype X] in
/-- A split of `T` without `i` and `j` comes from a split of `T`. -/
theorem IsWithout.exists_split (h : T.IsWithout i j T') {f : Character {z : X // z ≠ i ∧ z ≠ j}} (hf : T'.score f ≤ 1) :
    ∃ g : Character X, T.score g ≤ 1 ∧ ∀ z : {z : X // z ≠ i ∧ z ≠ j}, g z.1 = f z := by
  obtain ⟨g, hg, hc⟩ := T.exists_score_eq_partialScore (free fun z => some (f z))
  exact ⟨g, by rw [hc, ← h f]; exact hf, fun z => hg z.1 _ (free_val _ z)⟩

omit [Fintype X] in
/-- If the trees without `i` and `j` are the same, every split survives. -/
theorem IsWithout.survive (h : T.IsWithout i j T') (h' : S.IsWithout i j S') (hs : T'.Same S') : T.Survive S i j := by
  intro f hf
  have h1 : T'.score (fun z => f z.1) ≤ 1 := by
    rw [h]
    refine (T.partialScore_le_score fun x b hb => ?_).trans hf
    by_cases hx : x ≠ i ∧ x ≠ j
    · rw [free_val (P := fun z => z ≠ i ∧ z ≠ j) (fun z => some (f z.1)) ⟨x, hx⟩] at hb
      exact Option.some.inj hb
    · rw [free_of_not (P := fun z => z ≠ i ∧ z ≠ j) _ hx] at hb
      exact absurd hb (by simp)
  rw [hs.score_eq] at h1
  obtain ⟨g, hg, h2⟩ := h'.exists_split h1
  exact ⟨g, hg, fun z hi hj => h2 ⟨z, hi, hj⟩⟩

omit [Fintype X] in
open Classical in
/-- If the trees without `i` and `j` are an exceptional pair, every other leaf is in a pair. -/
theorem IsWithout.pairsWithout [Fintype X] (h : T.IsWithout i j T') (h' : S.IsWithout i j S') (hs : T'.FourPairs S') :
    T.PairsWithout S i j := by
  intro z hi hj
  obtain ⟨w, p, p', hp, hp'⟩ := hs.2 ⟨z, hi, hj⟩
  have key : ∀ u : {z : X // z ≠ i ∧ z ≠ j}, pair ⟨z, hi, hj⟩ w u = pair z w.1 u.1 := fun u => by
    simp [pair, Subtype.ext_iff]
  refine ⟨w, fun e => hp.ne (Subtype.ext e.symm), w.2.1, w.2.2, ?_, ?_⟩
  · obtain ⟨g, hg, h1⟩ := h.exists_split hp.score_pair_le
    exact ⟨g, hg, fun u hu hu' => (h1 ⟨u, hu, hu'⟩).trans (key _)⟩
  · obtain ⟨g, hg, h1⟩ := h'.exists_split hp'.score_pair_le
    exact ⟨g, hg, fun u hu hu' => (h1 ⟨u, hu, hu'⟩).trans (key _)⟩

open Classical in
/-- **Theorem 1a.** Two trees with at least 7 leaves that are not the same and not composed of at most six common subtrees have a
suitable cherry: without it, they are neither the same nor an exceptional pair. -/
theorem exists_suitable_cherry (hX : 7 ≤ Fintype.card X) (hne : ¬ T.Same S) (h6 : ¬ T.ComposedOf S 6) :
    ∃ i j p T' S', T.IsCherry i j p ∧ T.IsWithout i j T' ∧ S.IsWithout i j S' ∧ ¬ T'.Same S' ∧ ¬ T'.FourPairs S' := by
  by_contra hcon
  push Not at hcon
  have key : ∀ i j p, T.IsCherry i j p → T.Survive S i j ∨ (Fintype.card X = 10 ∧ T.PairsWithout S i j) := by
    intro i j p hc
    obtain ⟨T', hT⟩ := T.exists_isWithout (by omega) hc.ne
    obtain ⟨S', hS⟩ := S.exists_isWithout (by omega) hc.ne
    by_cases hs : T'.Same S'
    · exact .inl (hT.survive hS hs)
    · have h4 := hcon i j p T' S' hc hT hS hs
      have := card_without hc.ne
      exact .inr ⟨by have := h4.1; omega, hT.pairsWithout hS h4⟩
  by_cases h10 : Fintype.card X = 10
  · exact h6 (composedOf_of_survive_or h10 hne fun i j p hc => (key i j p hc).imp_right And.right)
  · exact h6 (composedOf_of_survive hX hne fun i j p hc => (key i j p hc).resolve_right fun h => h10 h.1)

end Suitable

end PhyloTree

/-- J* for every cherry gives the weaker hypothesis. -/
theorem stepForSomeCherry_of_every (H : StepForEveryCherry.{u}) : StepForSomeCherry.{u} := by
  intro X _ T S hX hne h6
  obtain ⟨i, j, p, T', S', h1, h2, h3, h4, h5⟩ := exists_suitable_cherry hX hne h6
  exact ⟨i, j, p, T', S', h1, h2, h3, h4, h5, H X T S hne i j p h1 T' S' h2 h3⟩

/-! ## The conjecture -/

/-- **If at least one suitable cherry always satisfies J\*, Fischer's Conjecture 2 holds.** The hypothesis is open. -/
theorem conjecture_of_stepForSomeCherry (H : StepForSomeCherry.{0}) : Conjecture := fun _ hk _ _ _ hn _ hne =>
  totalScore_lt_of_stepForSomeCherry H hk ((le_div_three_iff _ _).1 hn) hne

/-- **Theorem 1: if J\* holds, Fischer's Conjecture 2 holds**, for every `k`. The hypothesis is open. -/
theorem conjecture_of_stepForEveryCherry (H : StepForEveryCherry.{0}) : Conjecture :=
  conjecture_of_stepForSomeCherry (stepForSomeCherry_of_every H)

end Parsimony
