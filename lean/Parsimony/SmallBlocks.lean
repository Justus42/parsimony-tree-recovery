module

public import Parsimony.FewBlocks
public import Parsimony.OneChange

/-!
# The conjecture for trees that are composed of few common subtrees

* `totalScore_lt_of_pStar`: Theorem 1 of `kleine-bloecke/BEWEIS.md`. The conjecture follows from P* for pairs of trees
  whose leaves stand for common rooted subtrees with at most three leaves (`PStarFor`). At least five subtrees and no
  common cherry may be assumed.
* `totalScore_lt_of_composedOf_six`: the conjecture for every tree that is composed of the same at most six rooted
  subtrees as `T` in a different way. The kernel evaluates `check`.
-/

@[expose] public section

universe u

namespace Parsimony.PhyloTree

/-! ## Four subtrees -/

/-- All subtrees have two leaves. -/
def allOne (l : List ℕ) : Bool := l.all fun v => Nat.beq v 1

/-- One pair of trees with 4 leaves of each orbit. -/
def pairsFour : List (RTree ℕ × RTree ℕ) := [
  (.node (.leaf 1) (.node (.leaf 2) (.leaf 3)),
    .node (.node (.leaf 1) (.leaf 3)) (.leaf 2))]

/-- For each pair in `pairs 4` the numbering that leads to a pair in `pairsFour`. -/
def movesFour : List (List ℕ × ℕ) := [
  ([0, 1, 2, 3], 0), ([0, 1, 3, 2], 0)]

theorem coverOk_four : coverOk 4 pairsFour (pairs 4) movesFour = true := by decide +kernel

theorem check_four : check 77 1 11 11 4 4 2 allOne pairsFour
    [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] = true := by decide +kernel

/-- P* for four common subtrees, unless all have two leaves. -/
theorem pStar_four {Y : Type u} [Fintype Y] [DecidableEq Y] {T S : PhyloTree Y} (hY : Fintype.card Y = 4)
    (hne : ∃ σ, T.partialScore σ ≠ S.partialScore σ) (hcc : T.NoCommonCherry S) (t : Y → ℕ) (ht : ¬ ∀ y, t y = 1) :
    PStar (T.excess S t) (∑ y, (t y + 1)) := by
  obtain ⟨ν, h⟩ := pStar_of_check (by norm_num) (by norm_num) (fun l v hv h => by
    rw [allOne, List.all_eq_false]
    exact ⟨v, hv, fun e => by have := Nat.eq_of_beq_eq_true e; omega⟩) coverOk_four check_four hY hne hcc
  refine h t ?_
  by_contra hcon
  rw [Bool.not_eq_false, allOne, List.all_eq_true] at hcon
  refine ht fun y => ?_
  have := Nat.eq_of_beq_eq_true (hcon (t (ν (ν.symm y))) (List.mem_ofFn.2 ⟨_, rfl⟩))
  rwa [ν.apply_symm_apply] at this

/-! ## Theorem 1 -/

/-- P* for all pairs of different trees without a common cherry on `m` leaves, where each leaf `y` stands for a common
rooted subtree with `t y + 1 ≤ 3` leaves. -/
def PStarFor (m : ℕ) : Prop := ∀ (Y : Type u) [Fintype Y] [DecidableEq Y] (T S : PhyloTree Y) (t : Y → ℕ),
  Fintype.card Y = m → T.NoCommonCherry S → (∃ σ, T.partialScore σ ≠ S.partialScore σ) → (∀ y, t y ≤ 2) →
    PStar (T.excess S t) (∑ y, (t y + 1))

theorem totalScore_lt_aux {m : ℕ} (H : ∀ m', 5 ≤ m' → m' ≤ m → PStarFor.{u} m') {X : Type u} [Fintype X]
    {T S : PhyloTree X} {k : ℕ} (hk : 1 ≤ k) (hn : 3 * k + 3 ≤ Fintype.card X) (hne : ¬ T.Same S)
    {Y : Type u} [Fintype Y] [DecidableEq Y] {T' S' : PhyloTree Y} {t : Y → ℕ} (hY : 4 ≤ Fintype.card Y)
    (hYm : Fintype.card Y ≤ m) (hd : ∃ σ, T'.partialScore σ ≠ S'.partialScore σ)
    (hsum : ∑ y, (t y + 1) = Fintype.card X) (hex : ∀ k, (T'.excess S' t).coeff k =
      (S.totalScore (T.alignment k) : ℤ) - T.totalScore (T.alignment k)) :
    T.totalScore (T.alignment k) < S.totalScore (T.alignment k) := by
  obtain ⟨n, hY'⟩ := Nat.exists_eq_add_of_le' hY
  obtain ⟨Z, _, _, T'', S'', t', h1, h2, h3, h4, h5, h6⟩ := exists_noCommonCherry n T' S' t hY' hd
  have finish : PStar (T''.excess S'' t') (∑ z, (t' z + 1)) → T.totalScore (T.alignment k) < S.totalScore (T.alignment k) := by
    intro h
    have := h 0 k hk (by omega)
    rw [pow_zero, one_mul, ← h6, hex] at this
    omega
  by_cases h7 : Fintype.card Z = 4
  · by_cases ht : ∀ z, t' z = 1
    · have h8 : ∑ z, (t' z + 1) = 8 := by simp [ht, h7]
      obtain rfl : k = 1 := by omega
      exact T.isUniqueMPTree_one (by omega) S hne
    · exact finish (pStar_four h7 h4 h3 t' ht)
  · exact finish (pStar_of_small le_rfl (fun _ => False) (fun t ht _ => H _ (by omega) (by omega) Z T'' S'' t rfl h3 h4 ht)
      (fun _ _ _ _ => ⟨id, id⟩) t' id)

/-- **Theorem 1.** If P* holds for all pairs of different trees that consist of at least five common rooted subtrees with
at most three leaves and have no common cherry of such subtrees, then the conjecture holds: for `k ≥ 1` and
`n ≥ 3 k + 3` the tree `T` has a smaller score on `A_k(T)` than every other tree `S`. -/
theorem totalScore_lt_of_pStar (H : ∀ m, 5 ≤ m → PStarFor.{u} m) {X : Type u} [Fintype X] {T S : PhyloTree X} {k : ℕ}
    (hk : 1 ≤ k) (hn : 3 * k + 3 ≤ Fintype.card X) (hne : ¬ T.Same S) :
    T.totalScore (T.alignment k) < S.totalScore (T.alignment k) := by
  classical
  exact totalScore_lt_aux (m := Fintype.card X) (fun m h _ => H m h) hk hn hne (t := fun _ => 0) (by omega) le_rfl
    (exists_partialScore_ne hne (by omega)) (by simp) (coeff_excess_zero T S)

/-- Theorem 1 for a bounded number of common subtrees. -/
theorem totalScore_lt_of_composedOf {m : ℕ} (hm : 4 ≤ m) (H : ∀ m', 5 ≤ m' → m' ≤ m → PStarFor.{u} m') {X : Type u}
    [Fintype X] {T S : PhyloTree X} {k : ℕ} (hk : 1 ≤ k) (hn : 3 * k + 3 ≤ Fintype.card X) (hne : ¬ T.Same S)
    (h : T.ComposedOf S m) : T.totalScore (T.alignment k) < S.totalScore (T.alignment k) := by
  classical
  have hd := exists_partialScore_ne hne (by omega)
  rcases le_total m (Fintype.card X) with hmX | hmX
  · obtain ⟨n', hn'⟩ := Nat.exists_eq_add_of_le' hmX
    obtain ⟨Y, _, _, T', S', t, h1, h2, h3, h4⟩ := h.exists_small n' T S (fun _ => 0) hn' hd
    exact totalScore_lt_aux H hk hn hne (by omega) h1.le h2 (h3.trans (by simp)) fun k => by rw [← h4, coeff_excess_zero]
  · exact totalScore_lt_aux H hk hn hne (t := fun _ => 0) (by omega) hmX hd (by simp) (coeff_excess_zero T S)

/-! ## Five and six subtrees -/

/-- One pair of trees with 5 leaves of each orbit. -/
def pairsFive : List (RTree ℕ × RTree ℕ) := [
  (.node (.leaf 1) (.node (.leaf 2) (.node (.leaf 3) (.leaf 4))),
    .node (.node (.node (.leaf 1) (.leaf 4)) (.leaf 3)) (.leaf 2)),
  (.node (.leaf 1) (.node (.leaf 2) (.node (.leaf 3) (.leaf 4))),
    .node (.node (.node (.leaf 1) (.leaf 4)) (.leaf 2)) (.leaf 3))]

/-- For each pair in `pairs 5` the numbering that leads to a pair in `pairsFive`. -/
def movesFive : List (List ℕ × ℕ) := [
  ([0, 1, 2, 3, 4], 0), ([0, 1, 2, 4, 3], 0), ([0, 1, 2, 3, 4], 1), ([1, 0, 2, 4, 3], 0),
  ([4, 3, 2, 1, 0], 0), ([3, 4, 2, 0, 1], 0), ([0, 1, 2, 4, 3], 1), ([1, 0, 2, 3, 4], 0),
  ([4, 3, 2, 0, 1], 0), ([3, 4, 2, 1, 0], 0)]

theorem coverOk_five : coverOk 5 pairsFive (pairs 5) movesFive = true := by decide +kernel

theorem check_five : check 61 2 11 9 2 5 3 (fun _ => false) pairsFive
    [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] = true := by decide +kernel

theorem pStarFor_five : PStarFor.{u} 5 := fun Y _ _ T S t hY hcc hne _ => by
  obtain ⟨ν, h⟩ := pStar_of_check (by norm_num) le_rfl (fun _ _ _ _ => rfl) coverOk_five check_five hY hne hcc
  exact h t rfl

/-- One pair of trees with 6 leaves of each orbit. -/
def pairsSix : List (RTree ℕ × RTree ℕ) := [
  (.node (.leaf 1) (.node (.leaf 2) (.node (.leaf 3) (.node (.leaf 4) (.leaf 5)))),
    .node (.node (.node (.node (.leaf 1) (.leaf 5)) (.leaf 4)) (.leaf 3)) (.leaf 2)),
  (.node (.leaf 1) (.node (.leaf 2) (.node (.leaf 3) (.node (.leaf 4) (.leaf 5)))),
    .node (.node (.node (.node (.leaf 1) (.leaf 5)) (.leaf 3)) (.leaf 4)) (.leaf 2)),
  (.node (.leaf 1) (.node (.leaf 2) (.node (.leaf 3) (.node (.leaf 4) (.leaf 5)))),
    .node (.node (.node (.node (.leaf 1) (.leaf 3)) (.leaf 5)) (.leaf 4)) (.leaf 2)),
  (.node (.leaf 1) (.node (.leaf 2) (.node (.leaf 3) (.node (.leaf 4) (.leaf 5)))),
    .node (.node (.node (.leaf 1) (.node (.leaf 3) (.leaf 5))) (.leaf 4)) (.leaf 2)),
  (.node (.leaf 1) (.node (.leaf 2) (.node (.leaf 3) (.node (.leaf 4) (.leaf 5)))),
    .node (.node (.node (.leaf 1) (.leaf 5)) (.node (.leaf 3) (.leaf 4))) (.leaf 2)),
  (.node (.leaf 1) (.node (.leaf 2) (.node (.leaf 3) (.node (.leaf 4) (.leaf 5)))),
    .node (.node (.leaf 1) (.node (.node (.leaf 3) (.leaf 5)) (.leaf 4))) (.leaf 2)),
  (.node (.leaf 1) (.node (.leaf 2) (.node (.leaf 3) (.node (.leaf 4) (.leaf 5)))),
    .node (.node (.node (.node (.leaf 1) (.leaf 5)) (.leaf 4)) (.leaf 2)) (.leaf 3)),
  (.node (.leaf 1) (.node (.leaf 2) (.node (.leaf 3) (.node (.leaf 4) (.leaf 5)))),
    .node (.node (.node (.node (.leaf 1) (.leaf 5)) (.leaf 2)) (.leaf 4)) (.leaf 3)),
  (.node (.leaf 1) (.node (.leaf 2) (.node (.leaf 3) (.node (.leaf 4) (.leaf 5)))),
    .node (.node (.node (.leaf 1) (.node (.leaf 2) (.leaf 5))) (.leaf 4)) (.leaf 3)),
  (.node (.leaf 1) (.node (.leaf 2) (.node (.leaf 3) (.node (.leaf 4) (.leaf 5)))),
    .node (.node (.node (.leaf 1) (.leaf 5)) (.node (.leaf 2) (.leaf 4))) (.leaf 3)),
  (.node (.leaf 1) (.node (.leaf 2) (.node (.leaf 3) (.node (.leaf 4) (.leaf 5)))),
    .node (.node (.leaf 1) (.node (.node (.leaf 2) (.leaf 5)) (.leaf 4))) (.leaf 3)),
  (.node (.leaf 1) (.node (.leaf 2) (.node (.leaf 3) (.node (.leaf 4) (.leaf 5)))),
    .node (.node (.node (.leaf 1) (.leaf 5)) (.leaf 4)) (.node (.leaf 2) (.leaf 3))),
  (.node (.leaf 1) (.node (.leaf 2) (.node (.leaf 3) (.node (.leaf 4) (.leaf 5)))),
    .node (.node (.node (.node (.leaf 1) (.leaf 5)) (.leaf 3)) (.leaf 2)) (.leaf 4)),
  (.node (.leaf 1) (.node (.leaf 2) (.node (.leaf 3) (.node (.leaf 4) (.leaf 5)))),
    .node (.node (.node (.leaf 1) (.leaf 5)) (.node (.leaf 2) (.leaf 3))) (.leaf 4)),
  (.node (.leaf 1) (.node (.node (.leaf 2) (.leaf 3)) (.node (.leaf 4) (.leaf 5))),
    .node (.node (.node (.node (.leaf 1) (.leaf 5)) (.leaf 4)) (.leaf 3)) (.leaf 2)),
  (.node (.leaf 1) (.node (.node (.leaf 2) (.leaf 3)) (.node (.leaf 4) (.leaf 5))),
    .node (.node (.node (.node (.leaf 1) (.leaf 5)) (.leaf 3)) (.leaf 4)) (.leaf 2)),
  (.node (.leaf 1) (.node (.node (.leaf 2) (.leaf 3)) (.node (.leaf 4) (.leaf 5))),
    .node (.node (.node (.node (.leaf 1) (.leaf 3)) (.leaf 5)) (.leaf 4)) (.leaf 2)),
  (.node (.leaf 1) (.node (.node (.leaf 2) (.leaf 3)) (.node (.leaf 4) (.leaf 5))),
    .node (.node (.node (.leaf 1) (.leaf 5)) (.node (.leaf 3) (.leaf 4))) (.leaf 2))]

/-- For each pair in `pairs 6` the numbering that leads to a pair in `pairsSix`. -/
def movesSix : List (List ℕ × ℕ) := [
  ([0, 1, 2, 3, 4, 5], 0), ([0, 1, 2, 3, 5, 4], 0), ([0, 1, 2, 3, 4, 5], 1), ([0, 1, 2, 3, 4, 5], 2),
  ([0, 1, 2, 3, 4, 5], 3), ([0, 1, 2, 3, 4, 5], 4), ([0, 1, 2, 3, 5, 4], 1), ([0, 1, 2, 3, 5, 4], 2),
  ([0, 1, 2, 3, 5, 4], 3), ([0, 1, 2, 3, 5, 4], 4), ([0, 1, 2, 3, 4, 5], 5), ([0, 1, 2, 3, 5, 4], 5),
  ([0, 1, 2, 3, 4, 5], 6), ([0, 1, 2, 3, 5, 4], 6), ([0, 1, 2, 3, 4, 5], 7), ([1, 0, 2, 3, 5, 4], 2),
  ([0, 1, 2, 3, 4, 5], 8), ([0, 1, 2, 3, 4, 5], 9), ([0, 1, 2, 3, 5, 4], 7), ([1, 0, 2, 3, 4, 5], 2),
  ([0, 1, 2, 3, 5, 4], 8), ([0, 1, 2, 3, 5, 4], 9), ([0, 1, 2, 3, 4, 5], 10), ([0, 1, 2, 3, 5, 4], 10),
  ([0, 1, 2, 3, 4, 5], 11), ([0, 1, 2, 3, 5, 4], 11), ([0, 1, 2, 3, 4, 5], 12), ([1, 0, 2, 3, 5, 4], 7),
  ([5, 4, 3, 2, 1, 0], 1), ([1, 0, 2, 3, 5, 4], 12), ([1, 0, 2, 3, 5, 4], 1), ([5, 4, 3, 2, 1, 0], 7),
  ([0, 1, 2, 3, 4, 5], 13), ([1, 0, 2, 3, 5, 4], 6), ([1, 0, 2, 3, 5, 4], 0), ([1, 0, 2, 3, 5, 4], 11),
  ([1, 0, 2, 3, 5, 4], 9), ([1, 0, 2, 3, 5, 4], 4), ([5, 4, 3, 2, 1, 0], 6), ([5, 4, 3, 2, 1, 0], 11),
  ([5, 4, 3, 2, 1, 0], 0), ([4, 5, 3, 2, 0, 1], 7), ([1, 0, 2, 3, 5, 4], 8), ([5, 4, 3, 2, 1, 0], 2),
  ([4, 5, 3, 2, 0, 1], 1), ([1, 0, 2, 3, 5, 4], 3), ([4, 5, 3, 2, 0, 1], 2), ([4, 5, 3, 2, 0, 1], 6),
  ([4, 5, 3, 2, 0, 1], 11), ([4, 5, 3, 2, 0, 1], 0), ([0, 1, 2, 3, 5, 4], 12), ([1, 0, 2, 3, 4, 5], 7),
  ([5, 4, 3, 2, 0, 1], 1), ([1, 0, 2, 3, 4, 5], 12), ([1, 0, 2, 3, 4, 5], 1), ([5, 4, 3, 2, 0, 1], 7),
  ([0, 1, 2, 3, 5, 4], 13), ([1, 0, 2, 3, 4, 5], 6), ([1, 0, 2, 3, 4, 5], 0), ([1, 0, 2, 3, 4, 5], 11),
  ([1, 0, 2, 3, 4, 5], 9), ([1, 0, 2, 3, 4, 5], 4), ([5, 4, 3, 2, 0, 1], 6), ([5, 4, 3, 2, 0, 1], 11),
  ([5, 4, 3, 2, 0, 1], 0), ([4, 5, 3, 2, 1, 0], 7), ([1, 0, 2, 3, 4, 5], 8), ([5, 4, 3, 2, 0, 1], 2),
  ([4, 5, 3, 2, 1, 0], 1), ([1, 0, 2, 3, 4, 5], 3), ([4, 5, 3, 2, 1, 0], 2), ([4, 5, 3, 2, 1, 0], 6),
  ([4, 5, 3, 2, 1, 0], 11), ([4, 5, 3, 2, 1, 0], 0), ([1, 0, 2, 3, 4, 5], 10), ([1, 0, 2, 3, 5, 4], 10),
  ([1, 0, 2, 3, 4, 5], 5), ([1, 0, 2, 3, 5, 4], 5), ([0, 1, 2, 3, 4, 5], 14), ([0, 1, 2, 3, 5, 4], 14),
  ([0, 1, 2, 3, 4, 5], 15), ([0, 1, 2, 3, 4, 5], 16), ([2, 3, 0, 1, 4, 5], 15), ([0, 1, 2, 3, 4, 5], 17),
  ([0, 1, 2, 3, 5, 4], 15), ([0, 1, 2, 3, 5, 4], 16), ([2, 3, 0, 1, 5, 4], 15), ([0, 1, 2, 3, 5, 4], 17),
  ([2, 3, 0, 1, 4, 5], 14), ([2, 3, 0, 1, 5, 4], 14), ([0, 1, 3, 2, 4, 5], 14), ([0, 1, 3, 2, 5, 4], 14),
  ([0, 1, 3, 2, 4, 5], 15), ([0, 1, 3, 2, 4, 5], 16), ([2, 3, 1, 0, 4, 5], 15), ([0, 1, 3, 2, 4, 5], 17),
  ([0, 1, 3, 2, 5, 4], 15), ([0, 1, 3, 2, 5, 4], 16), ([2, 3, 1, 0, 5, 4], 15), ([0, 1, 3, 2, 5, 4], 17),
  ([2, 3, 1, 0, 4, 5], 14), ([2, 3, 1, 0, 5, 4], 14), ([0, 1, 4, 5, 2, 3], 16), ([0, 1, 4, 5, 2, 3], 15),
  ([2, 3, 4, 5, 0, 1], 15), ([0, 1, 5, 4, 2, 3], 16), ([0, 1, 5, 4, 2, 3], 15), ([2, 3, 5, 4, 0, 1], 15),
  ([0, 1, 4, 5, 2, 3], 14), ([0, 1, 5, 4, 2, 3], 14), ([0, 1, 4, 5, 2, 3], 17), ([0, 1, 5, 4, 2, 3], 17),
  ([2, 3, 5, 4, 0, 1], 14), ([2, 3, 4, 5, 0, 1], 14), ([3, 2, 5, 4, 1, 0], 15), ([3, 2, 1, 0, 5, 4], 15),
  ([4, 5, 0, 1, 2, 3], 16), ([3, 2, 4, 5, 1, 0], 15), ([3, 2, 0, 1, 5, 4], 15), ([4, 5, 1, 0, 2, 3], 16),
  ([3, 2, 5, 4, 1, 0], 14), ([3, 2, 4, 5, 1, 0], 14), ([0, 1, 4, 5, 3, 2], 16), ([0, 1, 4, 5, 3, 2], 15),
  ([2, 3, 4, 5, 1, 0], 15), ([0, 1, 5, 4, 3, 2], 16), ([0, 1, 5, 4, 3, 2], 15), ([2, 3, 5, 4, 1, 0], 15),
  ([0, 1, 4, 5, 3, 2], 14), ([0, 1, 5, 4, 3, 2], 14), ([0, 1, 4, 5, 3, 2], 17), ([0, 1, 5, 4, 3, 2], 17),
  ([2, 3, 5, 4, 1, 0], 14), ([2, 3, 4, 5, 1, 0], 14), ([3, 2, 5, 4, 0, 1], 15), ([3, 2, 1, 0, 4, 5], 15),
  ([4, 5, 0, 1, 3, 2], 16), ([3, 2, 4, 5, 0, 1], 15), ([3, 2, 0, 1, 4, 5], 15), ([4, 5, 1, 0, 3, 2], 16),
  ([3, 2, 5, 4, 0, 1], 14), ([3, 2, 4, 5, 0, 1], 14), ([3, 2, 1, 0, 4, 5], 14), ([3, 2, 1, 0, 5, 4], 14),
  ([3, 2, 0, 1, 4, 5], 14), ([3, 2, 0, 1, 5, 4], 14)]

theorem coverOk_six : coverOk 6 pairsSix (pairs 6) movesSix = true := by decide +kernel

theorem check_six : check 77 18 13 11 2 6 4 (fun _ => false) pairsSix
    [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] = true := by decide +kernel

theorem pStarFor_six : PStarFor.{u} 6 := fun Y _ _ T S t hY hcc hne _ => by
  obtain ⟨ν, h⟩ := pStar_of_check (by norm_num) le_rfl (fun _ _ _ _ => rfl) coverOk_six check_six hY hne hcc
  exact h t rfl

/-- **The conjecture for at most six common subtrees.** Let `T` and `S` be different binary phylogenetic trees with the
same `n` leaves that are composed of at most six common rooted subtrees. Then `T` has a smaller score on `A_k(T)` than `S`
for all `k ≥ 1` with `n ≥ 3 k + 3`. -/
theorem totalScore_lt_of_composedOf_six {X : Type u} [Fintype X] {T S : PhyloTree X} {k : ℕ} (hk : 1 ≤ k)
    (hn : 3 * k + 3 ≤ Fintype.card X) (hne : ¬ T.Same S) (h : T.ComposedOf S 6) :
    T.totalScore (T.alignment k) < S.totalScore (T.alignment k) := by
  refine totalScore_lt_of_composedOf (by norm_num) (fun m h5 h6 => ?_) hk hn hne h
  obtain rfl | rfl : m = 5 ∨ m = 6 := by omega
  · exact pStarFor_five
  · exact pStarFor_six

end Parsimony.PhyloTree
