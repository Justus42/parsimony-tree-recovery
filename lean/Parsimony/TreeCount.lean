module

public import Parsimony.SplitFamily

/-!
# How many trees are close to a given tree

`PhyloTree.card_close_le`: at most `(2n) ^ (2r)` families of characters with score at most 1 on some tree miss
fewer than `2r + 2` of those of `T`. Every split gives two characters, so this is Lemma 1 of
`stichproben/BEWEIS.md`: at most `(2n) ^ (2r)` trees lack exactly `r` splits of `T`. The proof is different: remove
a leaf `y` of a cherry of `T`. If the other tree has the same cherry, it can be recovered. If not, it has lost
one split fewer afterwards, and at most `4n` edges are possible for `y`.
-/

@[expose] public section

namespace Parsimony

open Finset

universe u

namespace PhyloTree

variable {X : Type u} [Fintype X]

open Classical in
/-- The families that miss at most `2r + 1` characters with score at most 1 on `T`. -/
noncomputable def close (T : PhyloTree X) (r : ℕ) : Finset (Finset (Character X)) :=
  {F | IsSplitFamily F ∧ (T.splits \ F).card ≤ 2 * r + 1}

theorem mem_close [DecidableEq X] {T : PhyloTree X} {r : ℕ} {F : Finset (Character X)} :
    F ∈ T.close r ↔ IsSplitFamily F ∧ (T.splits \ F).card ≤ 2 * r + 1 := by
  simp only [close, mem_filter, mem_univ, true_and]

section Cherry

variable [DecidableEq X] {T : PhyloTree X} {x y : X} {p : T.V} (h : T.IsCherry x y p) {F : Finset (Character X)}

/-- Continue a character to `y` with the state of `x`. -/
def copy (x y : X) (hne : x ≠ y) (f : Character {z : X // z ≠ y}) : Character X :=
  fun z => if hz : z ≠ y then f ⟨z, hz⟩ else f ⟨x, hne⟩

omit [Fintype X] in
theorem copy_val {hne : x ≠ y} (f : Character {z : X // z ≠ y}) (z : {z : X // z ≠ y}) : copy x y hne f z.1 = f z := by
  simp [copy, z.2]

omit [Fintype X] in
theorem copy_injective (hne : x ≠ y) : Function.Injective (copy x y hne) := fun f g hfg => by
  ext1 z; rw [← copy_val (hne := hne) f, hfg, copy_val]

omit [Fintype X] in
include h in
theorem score_copy (f : Character {z : X // z ≠ y}) : T.score (copy x y h.ne f) = (contract h).score f := by
  rw [← score_contract h (f := copy x y h.ne f) (by simp [copy, h.ne])]
  congr 1; ext1 z; exact copy_val f z

/-- What is missing after removing `y` was missing before. -/
theorem image_missing_subset :
    (((contract h).splits \ dropLeaf F y).image (copy x y h.ne)) ⊆ T.splits \ F := by
  intro g hg
  obtain ⟨f, hf, rfl⟩ := mem_image.1 hg
  obtain ⟨h1, h2⟩ := mem_sdiff.1 hf
  refine mem_sdiff.2 ⟨?_, fun h3 => h2 (mem_dropLeaf.2 ⟨_, h3, copy_val f⟩)⟩
  rw [mem_splits, score_copy h, ← mem_splits]; exact h1

theorem card_missing_le : ((contract h).splits \ dropLeaf F y).card ≤ (T.splits \ F).card := by
  rw [← card_image_of_injective _ (copy_injective h.ne)]
  exact card_le_card (image_missing_subset h)

omit [Fintype X] [DecidableEq X] in
include h in
theorem score_pair_le : T.score (pair x y) ≤ 1 := by
  rw [← score_contract h (by simp [pair])]
  refine score_single_le ⟨x, h.ne⟩ fun a b ha hb => ?_
  have ha' : a.1 ≠ x := fun e => ha (Subtype.ext e)
  have hb' : b.1 ≠ x := fun e => hb (Subtype.ext e)
  simp [pair, ha', hb', a.2, b.2]

/-- If the cherry is missing, one split fewer is missing after removing `y`. -/
theorem card_missing_add_two_le (hF : IsSplitFamily F) (hp : pair x y ∉ F) :
    ((contract h).splits \ dropLeaf F y).card + 2 ≤ (T.splits \ F).card := by
  classical
  have hx := h.ne
  let q : Character X := fun z => !pair x y z
  have hq : q ∉ F := fun hq => hp (by have := hF.not_mem hq; simpa [q] using this)
  have hne : pair x y ≠ q := fun e => by have := congrFun e x; simp [q] at this
  have hqs : T.score q ≤ 1 := by
    have := T.isSplitFamily_splits.not_mem (mem_splits.2 (score_pair_le h))
    exact mem_splits.1 this
  -- neither the cherry nor its opposite comes from a missing character
  have hout : ∀ g ∈ ((contract h).splits \ dropLeaf F y).image (copy x y h.ne), g ≠ pair x y ∧ g ≠ q := by
    intro g hg
    obtain ⟨f, hf, rfl⟩ := mem_image.1 hg
    have h2 := (mem_sdiff.1 hf).2
    have key : ∀ g : Character X, copy x y h.ne f = g → (∀ a b, a ≠ x → a ≠ y → b ≠ x → b ≠ y → g a = g b) → False := by
      intro g hg hc
      refine h2 ((hF.drop y).mem_of_single ⟨x, h.ne⟩ fun a b ha hb => ?_)
      rw [← copy_val (hne := h.ne) f, ← copy_val (hne := h.ne) f, hg]
      exact hc _ _ (fun e => ha (Subtype.ext e)) a.2 (fun e => hb (Subtype.ext e)) b.2
    refine ⟨fun e => key _ e fun a b h1 h2 h3 h4 => by simp [pair, *], fun e => key _ e fun a b h1 h2 h3 h4 => by
      simp [q, pair, *]⟩
  have hd : Disjoint (((contract h).splits \ dropLeaf F y).image (copy x y h.ne)) {pair x y, q} := by
    rw [disjoint_left]
    intro g hg hg'
    rcases mem_insert.1 hg' with e | e
    · exact (hout g hg).1 e
    · exact (hout g hg).2 (mem_singleton.1 e)
  rw [← card_image_of_injective _ (copy_injective h.ne), ← card_pair hne, ← card_union_of_disjoint hd]
  refine card_le_card (union_subset (image_missing_subset h) ?_)
  intro g hg
  rcases mem_insert.1 hg with rfl | e
  · exact mem_sdiff.2 ⟨mem_splits.2 (score_pair_le h), hp⟩
  · rw [mem_singleton.1 e]; exact mem_sdiff.2 ⟨mem_splits.2 hqs, hq⟩

end Cherry

theorem close_arith (n r : ℕ) : (2 * n) ^ (2 * (r + 1)) + 4 * n * (2 * n) ^ (2 * r) ≤ (2 * (n + 1)) ^ (2 * (r + 1)) := by
  have h1 : (2 * n) ^ (2 * r) ≤ (2 * (n + 1)) ^ (2 * r) := Nat.pow_le_pow_left (by omega) _
  calc (2 * n) ^ (2 * (r + 1)) + 4 * n * (2 * n) ^ (2 * r) = (2 * n) ^ (2 * r) * (4 * n * n + 4 * n) := by ring
    _ ≤ (2 * (n + 1)) ^ (2 * r) * (4 * n * n + 4 * n + (4 * n + 4)) := Nat.mul_le_mul h1 (by omega)
    _ = _ := by ring

/-- **At most `(2n) ^ (2r)` trees lack at most `r` splits of `T`.** -/
theorem card_close_le (m : ℕ) : ∀ {X : Type u} [Fintype X] (T : PhyloTree X), Fintype.card X = m + 2 →
    ∀ r, (T.close r).card ≤ (2 * Fintype.card X) ^ (2 * r) := by
  classical
  induction m with
  | zero =>
    intro X _ T hX r
    refine le_trans (Finset.card_le_one.2 ?_) (Nat.one_le_pow _ _ (by omega))
    -- on two leaves every character singles out one leaf, or none
    have key : ∀ F ∈ T.close r, F = univ := fun F hF => by
      have hF := (mem_close.1 hF).1
      obtain ⟨u, v, hne, huv⟩ := Finset.card_eq_two.1 (by rw [Finset.card_univ, hX] : (univ : Finset X).card = 2)
      refine eq_univ_of_forall fun f => hF.mem_of_single u fun a b ha hb => ?_
      have hz : ∀ z, z ≠ u → z = v := fun z hz => by
        have := mem_univ z; rw [huv] at this; simpa [hz] using this
      rw [hz a ha, hz b hb]
    intro F hF G hG
    rw [key F hF, key G hG]
  | succ m ih =>
    intro X _ T hX r
    obtain ⟨x, y, p, h⟩ := T.exists_isCherry (by omega)
    have hcard := card_ne_add_one y
    have hX' : Fintype.card {z : X // z ≠ y} = m + 2 := by omega
    -- the families with the cherry
    have hA : ((T.close r).filter (pair x y ∈ ·)).card ≤ ((contract h).close r).card := by
      refine card_le_card_of_injOn (fun F => dropLeaf F y) (fun F hF => ?_) fun F hF G hG hFG => ?_
      · have hF := mem_close.1 (mem_filter.1 hF).1
        exact mem_close.2 ⟨hF.1.drop y, (card_missing_le h).trans hF.2⟩
      · have hF := mem_filter.1 (mem_coe.1 hF)
        have hG := mem_filter.1 (mem_coe.1 hG)
        obtain ⟨w, hw⟩ : ∃ w, w ∉ ({x, y} : Finset X) := by
          by_contra hall
          push Not at hall
          have h1 := Finset.card_le_card (fun z _ => hall z : univ ⊆ ({x, y} : Finset X))
          have h2 := Finset.card_le_two (a := x) (b := y)
          rw [Finset.card_univ] at h1
          omega
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        have edge : ∀ F, IsSplitFamily F → pair x y ∈ F →
            IsSplitFamily.IsEdge F y (pair x y) fun z => decide (z = x) := fun F hF hp =>
          { left := hp
            right := hF.mem_of_single x fun a b ha hb => by simp [ha, hb]
            ne := by simp [pair, h.ne.symm]
            eq := fun z hz => by simp [pair, hz]
            nonconst := ⟨x, w, h.ne, hw.2, by simp [pair, hw]⟩ }
        exact (mem_close.1 hF.1).1.eq_of_edge (mem_close.1 hG.1).1 hFG (edge F (mem_close.1 hF.1).1 hF.2)
          (edge G (mem_close.1 hG.1).1 hG.2)
    have hsplit := card_filter_add_card_filter_not (s := T.close r) (pair x y ∈ ·)
    rcases r with _ | r
    · -- nothing may be missing
      have hB : (T.close 0).filter (pair x y ∉ ·) = ∅ := filter_eq_empty_iff.2 fun F hF hp => by
        have hF := mem_close.1 hF
        have := card_missing_add_two_le h hF.1 hp
        omega
      rw [hB, card_empty] at hsplit
      have := ih (contract h) hX' 0
      simp only [mul_zero, pow_zero] at this ⊢
      omega
    -- the families without the cherry
    have hB : ((T.close (r + 1)).filter (pair x y ∉ ·)).card ≤
        4 * Fintype.card {z : X // z ≠ y} * ((contract h).close r).card := by
      have hmap : ∀ F ∈ (T.close (r + 1)).filter (pair x y ∉ ·), dropLeaf F y ∈ (contract h).close r := fun F hF => by
        obtain ⟨hF, hp⟩ := mem_filter.1 hF
        have hF := mem_close.1 hF
        have := card_missing_add_two_le h hF.1 hp
        exact mem_close.2 ⟨hF.1.drop y, by omega⟩
      refine card_le_mul_card_image_of_maps_to hmap _ fun G hG => ?_
      have hG' := (mem_close.1 hG).1
      refine le_trans ?_ (hG'.card_le m hX')
      have hE : ∀ F : Finset (Character X), ∃ e : Character X × Character X, IsSplitFamily F →
          IsSplitFamily.IsEdge F y e.1 e.2 := fun F => by
        by_cases hF : IsSplitFamily F
        · obtain ⟨e₀, e₁, he⟩ := hF.exists_edge (by omega) y
          exact ⟨(e₀, e₁), fun _ => he⟩
        · exact ⟨default, fun h => (hF h).elim⟩
      choose e he using hE
      refine card_le_card_of_injOn (fun F z => (e F).1 z.1) (fun F hF => ?_) fun F hF F' hF' hFF => ?_
      · obtain ⟨hF₁, rfl⟩ := mem_filter.1 (mem_coe.1 hF)
        have hF := (mem_close.1 (mem_filter.1 hF₁).1).1
        exact mem_dropLeaf.2 ⟨_, (he F hF).left, fun _ => rfl⟩
      · obtain ⟨hF, hd⟩ := mem_filter.1 (mem_coe.1 hF)
        obtain ⟨hF', hd'⟩ := mem_filter.1 (mem_coe.1 hF')
        have hF := (mem_close.1 (mem_filter.1 hF).1).1
        have hF' := (mem_close.1 (mem_filter.1 hF').1).1
        have h1 := he F hF
        have h2 := he F' hF'
        have h3 : ∀ z, z ≠ y → (e F).1 z = xor ((e F').1 z) false := fun z hz => by
          rw [Bool.xor_false]; exact congrFun hFF ⟨z, hz⟩
        refine hF.eq_of_edge hF' (hd.trans hd'.symm) h1
          ⟨h2.mem hF' h3, h2.mem hF' fun z hz => (h1.eq z hz).symm.trans (h3 z hz), h1.ne, h1.eq, h1.nonconst⟩
    have h1 := ih (contract h) hX' (r + 1)
    have h2 := ih (contract h) hX' r
    have h3 := close_arith (Fintype.card {z : X // z ≠ y}) r
    rw [hcard] at h3
    calc (T.close (r + 1)).card = _ := hsplit.symm
      _ ≤ _ := Nat.add_le_add (hA.trans h1) (hB.trans (Nat.mul_le_mul_left _ h2))
      _ ≤ _ := h3

end PhyloTree

end Parsimony
