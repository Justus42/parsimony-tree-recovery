module

public import Parsimony.Examples
public import Parsimony.SampleOne
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# A lower bound for every method

`doubleFactorial_le_card_treeSplits`: there are at least `(2n-5)!!` different trees with `n ≥ 3` leaves (there are
exactly that many, but this is not needed). A new leaf can be put on every edge (`exists_attach`), and the result
determines the tree and the edge.

`one_sub_mul_le_of_method` is Theorem 5 of `stichproben/BEWEIS.md`: whatever rule names a tree for a sample of `m`
characters, if it finds every `T` from `A_k(T)` with probability at least `1 - δ`, then
`(1-δ) (2n-5)!! |A_k| ^ m ≤ 2 ^ (n m)`.
-/

@[expose] public section

namespace Parsimony

open Finset
open scoped Nat

universe u v

namespace PhyloTree

/-- A character on the old leaves, continued to `y` with the state `b`. -/
theorem exists_ext {X Y : Type u} {i : Y → X} {y : X} (hi : Function.Injective i) (hy : ∀ z, z ≠ y ↔ ∃ w, i w = z)
    (g : Character Y) (b : Bool) : ∃ f : Character X, f y = b ∧ ∀ w, f (i w) = g w := by
  classical
  refine ⟨fun z => if h : ∃ w, i w = z then g h.choose else b, ?_, fun w => ?_⟩
  · have : ¬ ∃ w, i w = y := fun h => (hy y).2 h rfl
    simp only [this, dite_false]
  · have h : ∃ w', i w' = i w := ⟨w, rfl⟩
    simp only [h, dite_true]
    exact congrArg g (hi h.choose_spec)

theorem isSingle_comp {X Y : Type u} {i : Y → X} {y : X} (hi : Function.Injective i) (hy : ∀ z, z ≠ y ↔ ∃ w, i w = z)
    (c : Y) {f : Character X} (h : IsSingle f) : IsSingle fun w => f (i w) := by
  obtain ⟨z, hz⟩ := h
  by_cases hzy : z = y
  · subst hzy
    exact ⟨c, fun a b _ _ => hz _ _ ((hy _).2 ⟨a, rfl⟩) ((hy _).2 ⟨b, rfl⟩)⟩
  · obtain ⟨w, rfl⟩ := (hy z).1 hzy
    exact ⟨w, fun a b ha hb => hz _ _ (hi.ne ha) (hi.ne hb)⟩

/-- `S` arises from `T` by putting the new leaf `y` on the edge that belongs to the split `e`. -/
def Attached {X Y : Type u} (T : PhyloTree Y) (S : PhyloTree X) (i : Y → X) (y : X) (e : Character Y) : Prop :=
  (∀ g, T.score g ≤ 1 ↔ ∃ f, S.score f ≤ 1 ∧ ∀ w, f (i w) = g w) ∧
    ∃ e₀ e₁ : Character X, S.score e₀ ≤ 1 ∧ S.score e₁ ≤ 1 ∧ e₀ y ≠ e₁ y ∧ (∀ w, e₀ (i w) = e w) ∧ ∀ w, e₁ (i w) = e w

/-- The new leaf on the edge of a leaf `c`. -/
theorem exists_attach_leaf {X Y : Type u} [Fintype X] [Fintype Y] (hX : 3 ≤ Fintype.card X) (hY : 2 ≤ Fintype.card Y)
    (T : PhyloTree Y) {i : Y → X} {y : X} (hi : Function.Injective i) (hy : ∀ z, z ≠ y ↔ ∃ w, i w = z) {e : Character Y}
    (he : T.score e = 1) (hs : IsSingle e) : ∃ S : PhyloTree X, T.Attached S i y e := by
  obtain ⟨c, hc⟩ := hs
  obtain ⟨S, p, hp, hS⟩ := exists_expand hY T i hi hy c
  refine ⟨S, fun g => ⟨fun hg => ?_, ?_⟩, ?_⟩
  · obtain ⟨f, h1, h2⟩ := exists_ext hi hy g (g c)
    refine ⟨f, ?_, h2⟩
    rw [hS f (by rw [h1, h2])]
    simpa only [h2] using hg
  · rintro ⟨f, h1, h2⟩
    have hg : g = fun w => f (i w) := funext fun w => (h2 w).symm
    by_cases h3 : f (i c) = f y
    · rw [hS f h3] at h1; rwa [hg]
    · rw [hg]; exact T.score_le_one_of_isSingle (isSingle_comp hi hy c (hp.isSingle hX h1 h3))
  · obtain ⟨e₀, h1, h2⟩ := exists_ext hi hy e (e c)
    obtain ⟨e₁, h3, h4⟩ := exists_ext hi hy e (!e c)
    refine ⟨e₀, e₁, ?_, S.score_le_one_of_isSingle ⟨i c, ?_⟩, by simp [h1, h3], h2, h4⟩
    · rw [hS e₀ (by rw [h1, h2])]
      simpa only [h2] using he.le
    · -- all leaves except `c` have the other state
      have h5 : ∀ w, w ≠ c → e w = !e c := by
        intro w hw
        by_contra h6
        have h6 : e w = e c := by revert h6; generalize e w = a; generalize e c = b; revert a b; decide
        have : T.score e = 0 := score_eq_zero_iff.2 fun a b => by
          have : ∀ a, e a = e c := fun a => by
            by_cases ha : a = c
            · rw [ha]
            · exact (hc a w ha hw).trans h6
          rw [this a, this b]
        omega
      have h7 : ∀ z, z ≠ i c → e₁ z = !e c := by
        intro z hz
        by_cases hzy : z = y
        · rw [hzy, h3]
        · obtain ⟨w, rfl⟩ := (hy z).1 hzy
          rw [h4, h5 w fun e => hz (e ▸ rfl)]
      exact fun a b ha hb => (h7 a ha).trans (h7 b hb).symm

/-- **A new leaf on any edge.** -/
theorem exists_attach (n : ℕ) : ∀ {X Y : Type u} [Fintype X] [Fintype Y], Fintype.card X = n + 3 → Fintype.card Y = n + 2 →
    ∀ (T : PhyloTree Y) {i : Y → X} {y : X}, Function.Injective i → (∀ z, z ≠ y ↔ ∃ w, i w = z) →
      ∀ e : Character Y, T.score e = 1 → ∃ S : PhyloTree X, T.Attached S i y e := by
  classical
  induction n with
  | zero =>
    intro X Y _ _ hX hY T i y hi hy e he
    obtain ⟨c, d, hne, huv⟩ := Finset.card_eq_two.1 (by rw [Finset.card_univ, hY] : (univ : Finset Y).card = 2)
    refine exists_attach_leaf hX.ge hY.ge T hi hy he ⟨c, fun a b ha hb => ?_⟩
    have hz : ∀ z, z ≠ c → z = d := fun z hz => by
      have := mem_univ z; rw [huv] at this; simpa [hz] using this
    rw [hz a ha, hz b hb]
  | succ n ih =>
    intro X Y _ _ hX hY T i y hi hy e he
    obtain ⟨c, d, p, h⟩ := T.exists_isCherry (by omega)
    by_cases hcd : e c = e d
    swap
    · exact exists_attach_leaf (by omega) (by omega) T hi hy he (h.isSingle (by omega) he.le hcd)
    have hyd : y ≠ i d := fun h => (hy y).2 ⟨d, h.symm⟩ rfl
    let i' : {w : Y // w ≠ d} → {z : X // z ≠ i d} := fun w => ⟨i w.1, hi.ne w.2⟩
    have hi' : Function.Injective i' := fun a b h => Subtype.ext (hi (congrArg Subtype.val h))
    have hy' : ∀ z : {z : X // z ≠ i d}, z ≠ ⟨y, hyd⟩ ↔ ∃ w, i' w = z := by
      intro z
      constructor
      · intro hz
        obtain ⟨w, hw⟩ := (hy z.1).1 fun e => hz (Subtype.ext e)
        exact ⟨⟨w, fun e => z.2 (by rw [← hw, e])⟩, Subtype.ext hw⟩
      · rintro ⟨w, rfl⟩ e
        exact (hy _).2 ⟨w.1, rfl⟩ (congrArg Subtype.val e)
    have hcX := card_ne_add_one (i d)
    have hcY := card_ne_add_one d
    obtain ⟨S', h1, e₀, e₁, h2, h3, h4, h5, h6⟩ := ih (by omega) (by omega) (contract h) hi' hy' (fun w => e w.1)
      (by rwa [score_contract h hcd])
    obtain ⟨S, q, hq, hS⟩ := exists_expand (by omega) S' (y := i d) Subtype.val Subtype.val_injective
      (fun z => ⟨fun hz => ⟨⟨z, hz⟩, rfl⟩, fun ⟨w, hw⟩ => hw ▸ w.2⟩) (i' ⟨c, h.ne⟩)
    -- continue a character from the leaves without `i d` to `i d`
    have lift : ∀ f : Character {z : X // z ≠ i d}, S'.score f ≤ 1 → ∃ F : Character X, S.score F ≤ 1 ∧
        F (i d) = f (i' ⟨c, h.ne⟩) ∧ ∀ z : {z : X // z ≠ i d}, F z.1 = f z := by
      intro f hf
      obtain ⟨F, hF1, hF2⟩ := exists_ext (y := i d) Subtype.val_injective
        (fun z => ⟨fun hz => ⟨⟨z, hz⟩, rfl⟩, fun ⟨w, hw⟩ => hw ▸ w.2⟩) f (f (i' ⟨c, h.ne⟩))
      refine ⟨F, ?_, hF1, hF2⟩
      rw [hS F (by rw [hF1, hF2])]
      simpa only [hF2] using hf
    have hvals : ∀ {F : Character X} {f : Character {z : X // z ≠ i d}} {g : Character Y}, g c = g d →
        F (i d) = f (i' ⟨c, h.ne⟩) → (∀ z : {z : X // z ≠ i d}, F z.1 = f z) → (∀ w, f (i' w) = g w.1) → ∀ w, F (i w) = g w := by
      intro F f g hg hF1 hF2 hf w
      by_cases hw : w = d
      · rw [hw, hF1, hf, hg]
      · exact (hF2 (i' ⟨w, hw⟩)).trans (hf ⟨w, hw⟩)
    refine ⟨S, fun g => ⟨fun hg => ?_, ?_⟩, ?_⟩
    · by_cases hgcd : g c = g d
      · obtain ⟨f, hf1, hf2⟩ := (h1 fun w => g w.1).1 (by rwa [score_contract h hgcd])
        obtain ⟨F, hF, hF1, hF2⟩ := lift f hf1
        exact ⟨F, hF, hvals hgcd hF1 hF2 hf2⟩
      · obtain ⟨a, ha⟩ := h.isSingle (by omega) hg hgcd
        -- a third leaf besides `a`
        obtain ⟨w, hw⟩ : ∃ w, w ≠ a := by
          have : Nontrivial Y := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
          exact exists_ne a
        obtain ⟨F, hF1, hF2⟩ := exists_ext hi hy g (g w)
        refine ⟨F, S.score_le_one_of_isSingle ⟨i a, ?_⟩, hF2⟩
        have : ∀ z, z ≠ i a → F z = g w := fun z hz => by
          by_cases hzy : z = y
          · rw [hzy, hF1]
          · obtain ⟨v, rfl⟩ := (hy z).1 hzy
            rw [hF2]; exact ha v w (fun e => hz (e ▸ rfl)) hw
        exact fun a b ha hb => (this a ha).trans (this b hb).symm
    · rintro ⟨f, hf1, hf2⟩
      have hg : g = fun w => f (i w) := funext fun w => (hf2 w).symm
      by_cases hfcd : f (i c) = f (i d)
      · rw [hS f hfcd] at hf1
        rw [hg, ← score_contract h hfcd]
        exact (h1 _).2 ⟨_, hf1, fun _ => rfl⟩
      · rw [hg]; exact T.score_le_one_of_isSingle (isSingle_comp hi hy c (hq.isSingle (by omega) hf1 hfcd))
    · obtain ⟨E₀, hE0, hE1, hE2⟩ := lift e₀ h2
      obtain ⟨E₁, hE3, hE4, hE5⟩ := lift e₁ h3
      refine ⟨E₀, E₁, hE0, hE3, ?_, hvals hcd hE1 hE2 h5, hvals hcd hE4 hE5 h6⟩
      rw [hE2 ⟨y, hyd⟩, hE5 ⟨y, hyd⟩]; exact h4

/-- The tree with two leaves. -/
def edgeTree : PhyloTree (Fin 2) :=
  Examples.ofParent (m := 1) (by decide) ![1, 1] (by decide) (by decide) (by decide) (by decide)

section Count

variable {X : Type u} [Fintype X]

open Classical in
/-- One entry for every tree: its set of characters with score at most 1. Different trees have different entries, by
`same_of_splits_eq`. -/
noncomputable def treeSplits (X : Type u) [Fintype X] : Finset (Finset (Character X)) :=
  {F | ∃ S : PhyloTree X, S.splits = F}

theorem mem_treeSplits {F : Finset (Character X)} : F ∈ treeSplits X ↔ ∃ S : PhyloTree X, S.splits = F := by
  simp [treeSplits]

/-- A tree has `2n - 3` edges. -/
theorem card_edges [DecidableEq X] (hX : 2 ≤ Fintype.card X) (T : PhyloTree X) (x₀ : X) :
    #{f ∈ T.alignment 1 | f x₀ = false} + 3 = 2 * Fintype.card X := by
  have h1 := card_alignment_one hX T
  have h2 := card_filter_add_card_filter_not (s := T.alignment 1) fun f => f x₀ = false
  have hinj : Function.Injective (opp : Character X → Character X) := fun f g h => by
    rw [← opp_opp f, h, opp_opp]
  have h3 : (T.alignment 1).filter (fun f => ¬ f x₀ = false) = ((T.alignment 1).filter fun f => f x₀ = false).image opp := by
    ext f
    simp only [mem_filter, mem_alignment, mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨opp f, ⟨by rwa [score_opp], by simpa [opp] using h2⟩, opp_opp f⟩
    · rintro ⟨g, ⟨h1, h2⟩, rfl⟩
      exact ⟨by rwa [score_opp], by simp [opp, h2]⟩
  rw [h3, card_image_of_injective _ hinj] at h2
  omega

/-- One more leaf gives at least `2n - 3` times as many trees. -/
theorem mul_card_treeSplits_le (n : ℕ) (hX : Fintype.card X = n + 3) (y : X) [Fintype {z : X // z ≠ y}] :
    (2 * n + 1) * #(treeSplits {z : X // z ≠ y}) ≤ #(treeSplits X) := by
  classical
  have hY : Fintype.card {z : X // z ≠ y} = n + 2 := by have := card_ne_add_one y; omega
  obtain ⟨x₀⟩ : Nonempty {z : X // z ≠ y} := Fintype.card_pos_iff.1 (by omega)
  -- the edges, read off from the family
  let E : Finset (Character {z : X // z ≠ y}) → Finset (Character {z : X // z ≠ y}) := fun F =>
    F.filter fun e => e x₀ = false ∧ ∃ w, e w ≠ e x₀
  have hE : ∀ T : PhyloTree {z : X // z ≠ y}, E T.splits = (T.alignment 1).filter fun f => f x₀ = false := fun T => by
    ext e
    simp only [E, mem_filter, mem_splits, mem_alignment]
    have h0 := score_eq_zero_iff (T := T) (f := e)
    constructor
    · rintro ⟨h1, h2, w, hw⟩
      have : T.score e ≠ 0 := fun h => hw (h0.1 h w x₀)
      exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1.le, h2, ?_⟩
      by_contra hcon
      push Not at hcon
      have := h0.2 fun a b => (hcon a).trans (hcon b).symm
      omega
  have hy : ∀ z : X, z ≠ y ↔ ∃ w : {z : X // z ≠ y}, w.1 = z := fun z =>
    ⟨fun hz => ⟨⟨z, hz⟩, rfl⟩, fun ⟨w, hw⟩ => hw ▸ w.2⟩
  have hex : ∀ q ∈ (treeSplits {z : X // z ≠ y}).sigma E, ∃ (T : PhyloTree {z : X // z ≠ y}) (S : PhyloTree X),
      T.splits = q.1 ∧ T.Attached S Subtype.val y q.2 := by
    rintro ⟨F, e⟩ hq
    obtain ⟨hF, he⟩ := mem_sigma.1 hq
    obtain ⟨T, rfl⟩ := mem_treeSplits.1 hF
    simp only [hE, mem_filter, mem_alignment] at he
    obtain ⟨S, hS⟩ := exists_attach n hX hY T Subtype.val_injective hy e he.1
    exact ⟨T, S, rfl, hS⟩
  have hcard : #((treeSplits {z : X // z ≠ y}).sigma E) = (2 * n + 1) * #(treeSplits {z : X // z ≠ y}) := by
    rw [card_sigma, sum_const_nat fun F hF => ?_, mul_comm]
    obtain ⟨T, rfl⟩ := mem_treeSplits.1 hF
    have := card_edges (by omega) T x₀
    rw [hE]; omega
  rw [← hcard]
  choose! T S hT hS using hex
  refine card_le_card_of_injOn (fun q => if hq : q ∈ (treeSplits {z : X // z ≠ y}).sigma E then (S q hq).splits else ∅) ?_ ?_
  · intro q hq
    have hq := mem_coe.1 hq
    simp only [hq, dite_true]
    exact mem_coe.2 (mem_treeSplits.2 ⟨_, rfl⟩)
  · intro q hq q' hq' h
    have hq := mem_coe.1 hq
    have hq' := mem_coe.1 hq'
    simp only [hq, hq', dite_true] at h
    obtain ⟨h1, e₀, e₁, h2, h3, h4, h5, h6⟩ := hS q hq
    obtain ⟨h1', e₀', e₁', h2', h3', h4', h5', h6'⟩ := hS q' hq'
    have hF : q.1 = q'.1 := by
      rw [← hT q hq, ← hT q' hq']
      ext g
      rw [mem_splits, mem_splits, h1, h1']
      refine exists_congr fun f => and_congr_left fun _ => ?_
      rw [← mem_splits, h, mem_splits]
    have hx := (mem_filter.1 (mem_sigma.1 hq).2).2
    have hx' := (mem_filter.1 (mem_sigma.1 hq').2).2
    obtain ⟨w, hw⟩ := hx.2
    obtain ⟨w', hw'⟩ := hx'.2
    have off : ∀ {a b : Character X} {e : Character {z : X // z ≠ y}}, (∀ w : {z : X // z ≠ y}, a w.1 = e w) →
        (∀ w : {z : X // z ≠ y}, b w.1 = e w) → ∀ z, z ≠ y → a z = b z := fun h h' z hz =>
      (h ⟨z, hz⟩).trans (h' ⟨z, hz⟩).symm
    have hedge : IsSplitFamily.IsEdge (S q hq).splits y e₀ e₁ :=
      ⟨mem_splits.2 h2, mem_splits.2 h3, h4, off h5 h6, w.1, x₀.1, w.2, x₀.2, by rwa [h5, h5]⟩
    obtain ⟨c, hc⟩ := hedge.eq_xor (S q hq).isSplitFamily_splits (S q hq).isSplitFamily_splits hedge
      (f₀ := e₀') (f₁ := e₁') (h ▸ mem_splits.2 h2') (h ▸ mem_splits.2 h3') h4' (off h5' h6')
      fun hcon => hw' (by have := hcon w'.1 x₀.1 w'.2 x₀.2; rwa [h5', h5'] at this)
    have hc0 := hc x₀.1 x₀.2
    rw [h5, h5', hx.1, hx'.1] at hc0
    have hc0 : c = false := by simpa using hc0.symm
    have he : q.2 = q'.2 := funext fun z => by
      have := hc z.1 z.2
      rw [h5, h5', hc0, Bool.xor_false] at this
      exact this.symm
    exact Sigma.ext hF (heq_of_eq he)

/-- **There are at least `(2n-5)!!` trees with `n` leaves.** -/
theorem doubleFactorial_le_card_treeSplits (n : ℕ) : ∀ {X : Type u} [Fintype X], Fintype.card X = n + 2 →
    (2 * Fintype.card X - 5)‼ ≤ #(treeSplits X) := by
  classical
  induction n with
  | zero =>
    intro X _ hX
    rw [hX]
    let r : Fin 2 ≃ X := (Fintype.equivFinOfCardEq hX).symm
    exact card_pos.2 ⟨_, mem_treeSplits.2 ⟨edgeTree.renameLeaves r, rfl⟩⟩
  | succ n ih =>
    intro X _ hX
    obtain ⟨y⟩ : Nonempty X := Fintype.card_pos_iff.1 (by omega)
    have hY : Fintype.card {z : X // z ≠ y} = n + 2 := by have := card_ne_add_one y; omega
    have h1 := ih hY
    have h2 := mul_card_treeSplits_le n hX y
    refine le_trans ?_ ((Nat.mul_le_mul_left _ h1).trans h2)
    rw [hX, hY]
    rcases n with _ | n
    · decide
    · rw [show 2 * (n + 1 + 1 + 2) - 5 = (2 * n + 1) + 2 by omega, show 2 * (n + 1 + 2) - 5 = 2 * n + 1 by omega,
        Nat.doubleFactorial_add_two]
      exact Nat.mul_le_mul_right _ (by omega)

/-- **Theorem 5.** Let `A` be any rule that names a tree for every sample of `m` characters. If for every binary
phylogenetic tree `T` with the `n ≥ 2` leaves `X` it names `T` with probability at least `1 - δ`, when the characters are
drawn independently and uniformly from `A_k(T)`, then `(1-δ) (2n-5)!! |A_k| ^ m ≤ (2 ^ n) ^ m`. Here `|A_k| = layer n k`
is the same for all trees. -/
theorem one_sub_mul_le_of_method [DecidableEq X] (hX : 2 ≤ Fintype.card X) {k m : ℕ} (hk : 2 * k ≤ Fintype.card X) {δ : ℝ}
    (hδ : δ ≤ 1) (A : (Fin m → Character X) → PhyloTree X)
    [∀ T : PhyloTree X, DecidablePred fun x => T.Same (A x)]
    (hA : ∀ T : PhyloTree X, 1 - δ ≤ (#{x ∈ T.samples k m | T.Same (A x)} : ℝ) / #(T.samples k m)) :
    (1 - δ) * (2 * Fintype.card X - 5)‼ * (layer (Fintype.card X) k : ℝ) ^ m ≤ (2 ^ Fintype.card X) ^ m := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hX
  have h1 := doubleFactorial_le_card_treeSplits n hn
  have hex : ∀ F ∈ treeSplits X, ∃ S : PhyloTree X, S.splits = F := fun F hF => mem_treeSplits.1 hF
  have : Nonempty (PhyloTree X) := by
    obtain ⟨F, hF⟩ := card_pos.1 ((Nat.doubleFactorial_pos _).trans_le h1)
    exact ⟨(hex F hF).choose⟩
  choose! S hS using hex
  have hsize : ∀ T : PhyloTree X, #(T.samples k m) = layer (Fintype.card X) k ^ m := fun T => by
    rw [samples, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, T.card_alignment_eq_layer hX]
  have hpos : (0 : ℝ) < (layer (Fintype.card X) k : ℝ) ^ m := by
    have : (0 : ℝ) < layer (Fintype.card X) k := by exact_mod_cast layer_pos hk
    positivity
  -- a sample is counted for one tree only
  have hdis : ∀ F ∈ treeSplits X, ∀ G ∈ treeSplits X, F ≠ G →
      Disjoint {x ∈ (S F).samples k m | (S F).Same (A x)} {x ∈ (S G).samples k m | (S G).Same (A x)} := by
    intro F hF G hG hne
    rw [disjoint_left]
    intro x hx hx'
    refine hne ?_
    rw [← hS F hF, ← hS G hG]
    ext f
    rw [mem_splits, mem_splits, (mem_filter.1 hx).2.score_eq, (mem_filter.1 hx').2.score_eq]
  have h2 : ∑ F ∈ treeSplits X, #{x ∈ (S F).samples k m | (S F).Same (A x)} ≤ (2 ^ Fintype.card X) ^ m := by
    rw [← card_biUnion hdis]
    refine (card_le_univ _).trans (le_of_eq ?_)
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  have h3 : ∀ F ∈ treeSplits X, (1 - δ) * (layer (Fintype.card X) k : ℝ) ^ m ≤ (#{x ∈ (S F).samples k m | (S F).Same (A x)} : ℝ) :=
    fun F _ => by
      have := hA (S F)
      rw [hsize] at this
      push_cast at this
      rwa [le_div_iff₀ hpos] at this
  have h4 := sum_le_sum h3
  rw [sum_const, nsmul_eq_mul] at h4
  have h5 : ((2 * Fintype.card X - 5)‼ : ℝ) ≤ #(treeSplits X) := by exact_mod_cast h1
  have h2' : ∑ F ∈ treeSplits X, (#{x ∈ (S F).samples k m | (S F).Same (A x)} : ℝ) ≤ (2 ^ Fintype.card X) ^ m := by
    exact_mod_cast h2
  calc (1 - δ) * (2 * Fintype.card X - 5)‼ * (layer (Fintype.card X) k : ℝ) ^ m
      = (2 * Fintype.card X - 5)‼ * ((1 - δ) * (layer (Fintype.card X) k : ℝ) ^ m) := by ring
    _ ≤ #(treeSplits X) * ((1 - δ) * (layer (Fintype.card X) k : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_right h5 (mul_nonneg (by linarith) hpos.le)
    _ ≤ _ := h4.trans h2'

/-- For `k ≥ 1` not all characters have score `k`. -/
theorem layer_lt (hX : 2 ≤ Fintype.card X) {k : ℕ} (hk : 1 ≤ k) : layer (Fintype.card X) k < 2 ^ Fintype.card X := by
  classical
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hX
  obtain ⟨F, hF⟩ := card_pos.1 ((Nat.doubleFactorial_pos _).trans_le (doubleFactorial_le_card_treeSplits n hn))
  obtain ⟨T, -⟩ := mem_treeSplits.1 hF
  rw [← T.card_alignment_eq_layer hX]
  have h1 : Fintype.card (Character X) = 2 ^ Fintype.card X := by rw [Fintype.card_fun, Fintype.card_bool]
  rw [← h1, ← card_univ]
  refine card_lt_card (ssubset_univ_iff.2 fun h => ?_)
  have h2 : (fun _ => true : Character X) ∈ T.alignment k := h ▸ mem_univ _
  rw [mem_alignment, score_eq_zero_iff.2 fun _ _ => rfl] at h2
  omega

/-- **Theorem 5, solved for `m`**: `m ≥ ln ((1-δ) (2n-5)!!) / ln (2 ^ n / |A_k|)`. -/
theorem log_div_log_le_of_method [DecidableEq X] (hX : 2 ≤ Fintype.card X) {k m : ℕ} (hk1 : 1 ≤ k)
    (hk : 2 * k ≤ Fintype.card X) {δ : ℝ} (hδ : δ < 1) (A : (Fin m → Character X) → PhyloTree X)
    [∀ T : PhyloTree X, DecidablePred fun x => T.Same (A x)]
    (hA : ∀ T : PhyloTree X, 1 - δ ≤ (#{x ∈ T.samples k m | T.Same (A x)} : ℝ) / #(T.samples k m)) :
    Real.log ((1 - δ) * (2 * Fintype.card X - 5)‼) / Real.log (2 ^ Fintype.card X / layer (Fintype.card X) k) ≤ m := by
  have h1 := one_sub_mul_le_of_method hX hk hδ.le A hA
  have hl : (0 : ℝ) < layer (Fintype.card X) k := by exact_mod_cast layer_pos hk
  have hlt : (layer (Fintype.card X) k : ℝ) < 2 ^ Fintype.card X := by exact_mod_cast layer_lt hX hk1
  have hd : (0 : ℝ) < (2 * Fintype.card X - 5)‼ := by exact_mod_cast Nat.doubleFactorial_pos _
  rw [div_le_iff₀ (Real.log_pos ((one_lt_div hl).2 hlt)), ← Real.log_pow]
  refine Real.log_le_log (mul_pos (by linarith) hd) ?_
  rwa [div_pow, le_div_iff₀ (by positivity)]

theorem factorial_le_doubleFactorial (m : ℕ) : (m + 1)! ≤ (2 * m + 1)‼ := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, Nat.doubleFactorial_add_two, Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) ih

/-- **At least about `log₂ n` characters are needed, whatever the rule.** With `δ ≤ 1/2` and any `k ≤ n/2` it follows that
`n ≤ 12 * 2 ^ m`, so `m ≥ log₂ n - log₂ 12`. -/
theorem card_le_of_method [DecidableEq X] (hX : 3 ≤ Fintype.card X) {k m : ℕ} (hk : 2 * k ≤ Fintype.card X) {δ : ℝ}
    (hδ : δ ≤ 1 / 2) (A : (Fin m → Character X) → PhyloTree X)
    [∀ T : PhyloTree X, DecidablePred fun x => T.Same (A x)]
    (hA : ∀ T : PhyloTree X, 1 - δ ≤ (#{x ∈ T.samples k m | T.Same (A x)} : ℝ) / #(T.samples k m)) :
    Fintype.card X ≤ 12 * 2 ^ m := by
  have h1 := one_sub_mul_le_of_method (by omega) hk (by linarith) A hA
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hX
  set n := Fintype.card X with hn
  have hl : (1 : ℝ) ≤ (layer n k : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast layer_pos hk)
  have hd : ((j + 1)! : ℝ) ≤ (2 * n - 5)‼ := by
    rw [show 2 * n - 5 = 2 * j + 1 by omega]; exact_mod_cast factorial_le_doubleFactorial j
  have hd0 : (0 : ℝ) < (j + 1)! := by exact_mod_cast Nat.factorial_pos _
  have h2 : ((j + 1)! : ℝ) ≤ 2 * (2 ^ n) ^ m := by
    have h3 : 1 / 2 * ((j + 1)! : ℝ) ≤ (1 - δ) * (2 * n - 5)‼ := mul_le_mul (by linarith) hd hd0.le (by linarith)
    have h4 : (1 - δ) * ((2 * n - 5)‼ : ℝ) ≤ (1 - δ) * (2 * n - 5)‼ * (layer n k : ℝ) ^ m :=
      le_mul_of_one_le_right (le_trans (by positivity) h3) hl
    linarith
  have h5 : (n ! : ℝ) ≤ n ^ 2 * (j + 1)! := by
    have : n ! ≤ n ^ 2 * (j + 1)! := by
      rw [hj, Nat.factorial_succ, Nat.factorial_succ, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (by nlinarith)
    exact_mod_cast this
  have h6 : (n : ℝ) ^ n ≤ 3 ^ n * n ! := by
    have h7 := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg _) n
    rw [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos _)] at h7
    refine h7.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    rw [← mul_one (n : ℝ), Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  have h8 : 2 * (n : ℝ) ^ 2 ≤ 4 ^ n := by
    have h9 : ∀ i, 2 * (i + 3) ^ 2 ≤ 4 ^ (i + 3) := fun i => by
      induction i with
      | zero => decide
      | succ i ih =>
        have h10 : (i + 1 + 3) ^ 2 ≤ 4 * (i + 3) ^ 2 :=
          (Nat.pow_le_pow_left (by omega : i + 1 + 3 ≤ 2 * (i + 3)) 2).trans (le_of_eq (by ring))
        rw [show 4 ^ (i + 1 + 3) = 4 * 4 ^ (i + 3) by ring]
        omega
    have := h9 j
    rw [← hj] at this
    exact_mod_cast this
  have h10 : (n : ℝ) ^ n ≤ (12 * 2 ^ m) ^ n := by
    calc (n : ℝ) ^ n ≤ 3 ^ n * (n ^ 2 * (2 * (2 ^ n) ^ m)) := h6.trans (by gcongr; exact h5.trans (by gcongr))
      _ = 3 ^ n * (2 * n ^ 2) * (2 ^ n) ^ m := by ring
      _ ≤ 3 ^ n * 4 ^ n * (2 ^ n) ^ m := by gcongr
      _ = (12 * 2 ^ m) ^ n := by rw [mul_pow, ← mul_pow, ← pow_mul, ← pow_mul, mul_comm n m]; norm_num
  have := le_of_pow_le_pow_left₀ (by omega) (by positivity) h10
  exact_mod_cast this

/-- The same for parsimony itself: it needs about `log₂ n` characters too. -/
theorem card_le_of_winProb (hX : 3 ≤ Fintype.card X) {k m : ℕ} (hk : 2 * k ≤ Fintype.card X) {δ : ℝ}
    (hδ : δ ≤ 1 / 2) (h : ∀ T : PhyloTree X, 1 - δ ≤ T.winProb k m) : Fintype.card X ≤ 12 * 2 ^ m := by
  classical
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ Fintype.card X by omega)
  obtain ⟨F, hF⟩ := card_pos.1 ((Nat.doubleFactorial_pos _).trans_le (doubleFactorial_le_card_treeSplits n hn))
  obtain ⟨T₀, -⟩ := mem_treeSplits.1 hF
  let A : (Fin m → Character X) → PhyloTree X := fun x => if h : ∃ T : PhyloTree X, T.WinsSample x then h.choose else T₀
  refine card_le_of_method hX hk hδ A fun T => (h T).trans ?_
  rw [winProb]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have : #{x ∈ T.samples k m | T.WinsSample x} ≤ #{x ∈ T.samples k m | T.Same (A x)} :=
    card_le_card fun x hx => by
      obtain ⟨hx, hw⟩ := mem_filter.1 hx
      refine mem_filter.2 ⟨hx, ?_⟩
      have hex : ∃ T : PhyloTree X, T.WinsSample x := ⟨T, hw⟩
      by_contra hne
      have h1 := hw _ hne
      have e : A x = hex.choose := by simp only [A, hex, dite_true]
      have h2 := (e ▸ hex.choose_spec : (A x).WinsSample x) T fun h => hne h.symm
      exact lt_asymm h1 h2
  exact_mod_cast this

end Count

end PhyloTree

end Parsimony
