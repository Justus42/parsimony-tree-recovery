module

public import Parsimony.Expand
public import Parsimony.FewBlocks

/-!
# Removing leaves from a tree

`T.IsWithout i j T'` says that `T'` is the tree `T` without the leaves `i` and `j`: a binary phylogenetic tree with the
remaining leaves on which every character needs as many changes as on `T` if the states of `i` and `j` are free. There
always is such a tree (`exists_isWithout`), and only one (`IsWithout.same`).
-/

@[expose] public section

namespace Parsimony.PhyloTree

universe u v

variable {X : Type u}

/-! ## A partial character costs as much as its cheapest completion -/

theorem partialScore_le_score (T : PhyloTree X) {σ : X → Option Bool} {f : Character X} (h : ∀ x b, σ x = some b → f x = b) :
    T.partialScore σ ≤ T.score f := by
  obtain ⟨g, hg, hc⟩ := T.exists_changes_eq_score f
  exact (partialScore_le fun x b hb => (hg x).trans (h x b hb)).trans hc.le

theorem exists_score_eq_partialScore (T : PhyloTree X) (σ : X → Option Bool) :
    ∃ f : Character X, (∀ x b, σ x = some b → f x = b) ∧ T.score f = T.partialScore σ := by
  obtain ⟨g, hg, hc⟩ := T.exists_changes_eq_partialScore σ
  refine ⟨fun x => g (T.leaf x), hg, le_antisymm ?_ (T.partialScore_le_score hg)⟩
  exact (score_le fun _ => rfl).trans hc.le

/-- Two trees whose leaves `i` embeds into the leaves of the other one: if the scores agree when the states of the other
leaves are free, then so do the scores of partial characters. -/
theorem partialScore_eq_of_score {Y : Type v} {T : PhyloTree X} {S : PhyloTree Y} {i : Y → X} (F : (Y → Option Bool) → X → Option Bool)
    (hF : ∀ σ y, F σ (i y) = σ y) (hF' : ∀ σ x, (∀ y, i y ≠ x) → F σ x = none)
    (h : ∀ f : Character Y, S.score f = T.partialScore (F fun y => some (f y))) (σ : Y → Option Bool) :
    S.partialScore σ = T.partialScore (F σ) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨g, hg, hc⟩ := T.exists_score_eq_partialScore (F σ)
    refine (S.partialScore_le_score (f := fun y => g (i y)) fun y b hb => hg _ _ ((hF σ y).trans hb)).trans ?_
    rw [h, ← hc]
    refine T.partialScore_le_score fun x b hb => ?_
    by_cases hx : ∃ y, i y = x
    · obtain ⟨y, rfl⟩ := hx
      rw [hF] at hb
      exact Option.some.inj hb
    · push Not at hx
      rw [hF' _ _ hx] at hb
      exact absurd hb (by simp)
  · obtain ⟨g, hg, hc⟩ := S.exists_score_eq_partialScore σ
    rw [← hc, h]
    obtain ⟨g', hg', hc'⟩ := T.exists_score_eq_partialScore (F fun y => some (g y))
    rw [← hc']
    refine T.partialScore_le_score fun x b hb => ?_
    by_cases hx : ∃ y, i y = x
    · obtain ⟨y, rfl⟩ := hx
      rw [hF] at hb
      rw [hg' (i y) (g y) (hF _ _), hg y b hb]
    · push Not at hx
      rw [hF' _ _ hx] at hb
      exact absurd hb (by simp)

/-! ## Removing one leaf -/

open Classical in
/-- Continue a partial character to all leaves; the new leaves are free. -/
noncomputable def free {P : X → Prop} (σ : {x // P x} → Option Bool) (x : X) : Option Bool := if h : P x then σ ⟨x, h⟩ else none

@[simp] theorem free_val {P : X → Prop} (σ : {x // P x} → Option Bool) (y : {x // P x}) : free σ y.1 = σ y := by
  simp [free, y.2]

theorem free_of_not {P : X → Prop} (σ : {x // P x} → Option Bool) {x : X} (h : ¬ P x) : free σ x = none := by
  simp [free, h]

theorem partialScore_free_eq {P : X → Prop} {T : PhyloTree X} {S : PhyloTree {x // P x}}
    (h : ∀ f : Character {x // P x}, S.score f = T.partialScore (free fun y => some (f y))) (σ : {x // P x} → Option Bool) :
    S.partialScore σ = T.partialScore (free σ) :=
  partialScore_eq_of_score free (fun σ y => free_val σ y)
    (fun σ _ hx => free_of_not σ fun hP => hx ⟨_, hP⟩ rfl) h σ

/-- **Removing one leaf.** -/
theorem exists_without_one (n : ℕ) : ∀ {X : Type u} [Fintype X] (T : PhyloTree X), Fintype.card X = n + 3 → ∀ y : X,
    ∃ T' : PhyloTree {z : X // z ≠ y}, ∀ σ : {z : X // z ≠ y} → Option Bool, T'.partialScore σ = T.partialScore (free σ) := by
  classical
  -- a leaf of a cherry
  have cherry : ∀ {X : Type u} [Fintype X] (T : PhyloTree X) {x y : X} {p : T.V} (h : T.IsCherry x y p)
      (σ : {z : X // z ≠ y} → Option Bool), (contract h).partialScore σ = T.partialScore (free σ) := by
    intro X _ T x y p h σ
    have hy : free σ y = none := free_of_not (P := fun z => z ≠ y) σ (by simp)
    rw [partialScore_contract h, hy, clash_none_right, zero_add]
    congr 1
    ext1 z
    by_cases hz : z.1 = x
    · obtain rfl : z = ⟨x, h.ne⟩ := Subtype.ext hz
      have h1 := free_val σ ⟨x, h.ne⟩
      simp only at h1
      rw [joinAt, ite_eq_left rfl, h1, hy, join_comm]
      rfl
    · rw [joinAt, ite_eq_right hz, free_val]
  induction n with
  | zero =>
    intro X _ T hX y
    obtain ⟨x, hx⟩ := Fintype.exists_ne_of_one_lt_card (by omega) y
    obtain ⟨p, h⟩ := exists_isCherry_of_card_eq_three (T := T) hX hx
    exact ⟨contract h, cherry T h⟩
  | succ n ih =>
    intro X _ T hX y
    obtain ⟨a, b, p, h⟩ := T.exists_isCherry (by omega)
    by_cases hb : b = y
    · subst hb; exact ⟨contract h, cherry T h⟩
    by_cases ha : a = y
    · subst ha; exact ⟨contract h.symm, cherry T h.symm⟩
    have hcard := card_ne_add_one b
    obtain ⟨T₁, hT₁⟩ := ih (contract h) (by omega) ⟨y, Ne.symm hb⟩
    let i : {z : {z : X // z ≠ b} // z ≠ ⟨y, Ne.symm hb⟩} → {z : X // z ≠ y} :=
      fun z => ⟨z.1.1, fun e => z.2 (Subtype.ext e)⟩
    have hi : Function.Injective i := fun z w e => Subtype.ext (Subtype.ext (congrArg (fun z => z.1) e))
    let b' : {z : X // z ≠ y} := ⟨b, hb⟩
    let c : {z : {z : X // z ≠ b} // z ≠ ⟨y, Ne.symm hb⟩} := ⟨⟨a, h.ne⟩, fun e => ha (congrArg Subtype.val e)⟩
    have hcard' := card_ne_add_one (⟨y, Ne.symm hb⟩ : {z : X // z ≠ b})
    obtain ⟨S, q, hq, hS⟩ := exists_expand (y := b') (by omega) T₁ i hi (fun z => ⟨fun hz =>
      ⟨⟨⟨z.1, fun e => hz (Subtype.ext e)⟩, fun e => z.2 (congrArg Subtype.val e)⟩, rfl⟩, by
        rintro ⟨w, rfl⟩ e; exact w.1.2 (congrArg Subtype.val e)⟩) c
    refine ⟨S, fun σ => ?_⟩
    -- contract the cherry `a`, `b` on both sides
    have key : ∀ τ : {z : {z : X // z ≠ y} // z ≠ b'} → Option Bool, (contract hq).partialScore τ =
        T₁.partialScore fun w => τ ⟨i w, fun e => w.1.2 (congrArg (fun z => z.1) e)⟩ := by
      intro τ
      let e : {z : {z : X // z ≠ y} // z ≠ b'} → {z : {z : X // z ≠ b} // z ≠ ⟨y, Ne.symm hb⟩} :=
        fun z => ⟨⟨z.1.1, fun e => z.2 (Subtype.ext e)⟩, fun e => z.1.2 (congrArg Subtype.val e)⟩
      refine partialScore_eq_of_score (i := e)
        (fun τ w => τ ⟨i w, fun e => w.1.2 (congrArg (fun z => z.1) e)⟩) (fun _ _ => rfl)
        (fun _ x hx => (hx ⟨i x, fun e => x.1.2 (congrArg (fun z => z.1) e)⟩ rfl).elim) (fun f => ?_) τ
      obtain ⟨g, hg, hgb, hgg⟩ := exists_score_contract hq f
      have hg' : g (i c) = g b' := by rw [hgb]; exact hgg ⟨i c, hq.ne⟩
      rw [← hg, hS g hg', partialScore_some]
      congr 1
      ext1 w
      exact hgg ⟨i w, fun e => w.1.2 (congrArg (fun z => z.1) e)⟩
    have hay : a ≠ y := ha
    rw [partialScore_contract hq, partialScore_contract h, key, hT₁]
    have e1 : free σ a = σ (i c) := free_val σ (i c)
    have e2 : free σ b = σ b' := free_val σ b'
    rw [e1, e2]
    congr 2
    ext1 z
    by_cases hz : z = ⟨y, Ne.symm hb⟩
    · subst hz
      rw [free_of_not (P := fun z => z ≠ (⟨y, Ne.symm hb⟩ : {z : X // z ≠ b})) _ (by simp), joinAt,
        ite_eq_right (fun e : y = a => ha e.symm), free_of_not (P := fun z => z ≠ y) σ (by simp)]
    · have h1 := free_val (P := fun z => z ≠ (⟨y, Ne.symm hb⟩ : {z : X // z ≠ b}))
        (fun w => joinAt σ (i c) b' ⟨i w, fun e => w.1.2 (congrArg (fun z => z.1) e)⟩) ⟨z, hz⟩
      simp only at h1
      rw [h1]
      have hzy : z.1 ≠ y := fun e => hz (Subtype.ext e)
      have h2 : free σ z.1 = σ ⟨z.1, hzy⟩ := free_val σ ⟨z.1, hzy⟩
      by_cases hza : z.1 = a
      · have h3 : (i ⟨z, hz⟩ : {z : X // z ≠ y}) = i c := Subtype.ext hza
        simp only [joinAt, h3, hza, ite_true, e1, e2]
      · have h3 : (i ⟨z, hz⟩ : {z : X // z ≠ y}) ≠ i c := fun e => hza (congrArg Subtype.val e)
        simp only [joinAt, h3, hza, ite_false, h2]
        rfl

/-! ## Removing two leaves -/

/-- **`T'` is `T` without the leaves `i` and `j`**: on `T'` every character needs as many changes as on `T` if `i` and `j` may
have any state. -/
def IsWithout (T : PhyloTree X) (i j : X) (T' : PhyloTree {z : X // z ≠ i ∧ z ≠ j}) : Prop :=
  ∀ f : Character {z : X // z ≠ i ∧ z ≠ j}, T'.score f = T.partialScore (free fun z => some (f z))

theorem partialScore_renameLeaves {Y : Type v} (T : PhyloTree Y) (φ : Y ≃ X) (σ : X → Option Bool) :
    (T.renameLeaves φ).partialScore σ = T.partialScore fun y => σ (φ y) :=
  partialScore_eq_of_score (i := φ.symm) (fun σ y => σ (φ y)) (fun σ x => by simp)
    (fun _ y hy => (hy (φ y) (by simp)).elim) (fun f => by rw [score_renameLeaves, partialScore_some]) σ

theorem exists_isWithout [Fintype X] (hX : 4 ≤ Fintype.card X) (T : PhyloTree X) {i j : X} (hij : i ≠ j) :
    ∃ T', T.IsWithout i j T' := by
  classical
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hX
  have hcard := card_ne_add_one j
  obtain ⟨T₁, h₁⟩ := exists_without_one (n + 1) T hn j
  obtain ⟨T₂, h₂⟩ := exists_without_one n T₁ (by omega) ⟨i, hij⟩
  let φ : {z : {z : X // z ≠ j} // z ≠ ⟨i, hij⟩} ≃ {z : X // z ≠ i ∧ z ≠ j} :=
    { toFun := fun z => ⟨z.1.1, fun e => z.2 (Subtype.ext e), z.1.2⟩
      invFun := fun z => ⟨⟨z.1, z.2.2⟩, fun e => z.2.1 (congrArg Subtype.val e)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨T₂.renameLeaves φ, fun f => ?_⟩
  rw [score_renameLeaves, ← partialScore_some, h₂, h₁]
  congr 1
  ext1 z
  by_cases hj : z = j
  · rw [free_of_not (P := fun z => z ≠ j) _ (by simp [hj]), free_of_not (P := fun z => z ≠ i ∧ z ≠ j) _ (by simp [hj])]
  by_cases hi : z = i
  · subst hi
    have e := free_val (P := fun z => z ≠ j) (free (P := fun w => w ≠ (⟨z, hij⟩ : {z : X // z ≠ j})) fun y => some (f (φ y))) ⟨z, hj⟩
    simp only at e
    rw [e, free_of_not _ (by simp), free_of_not (P := fun w => w ≠ z ∧ w ≠ j) _ (by simp)]
  · have e := free_val (P := fun z => z ≠ j) (free (P := fun w => w ≠ (⟨i, hij⟩ : {z : X // z ≠ j})) fun y => some (f (φ y))) ⟨z, hj⟩
    simp only at e
    have e2 := free_val (P := fun w => w ≠ (⟨i, hij⟩ : {z : X // z ≠ j})) (fun y => some (f (φ y)))
      ⟨⟨z, hj⟩, fun e => hi (congrArg Subtype.val e)⟩
    simp only at e2
    rw [e, e2]
    exact (free_val (P := fun z => z ≠ i ∧ z ≠ j) (fun z => some (f z)) ⟨z, hi, hj⟩).symm

theorem card_without [Fintype X] {i j : X} (hij : i ≠ j) [Fintype {z : X // z ≠ i ∧ z ≠ j}] :
    Fintype.card {z : X // z ≠ i ∧ z ≠ j} + 2 = Fintype.card X := by
  classical
  rw [Fintype.card_subtype]
  have : (Finset.univ.filter fun z : X => z ≠ i ∧ z ≠ j) = Finset.univ \ {i, j} := by ext z; simp
  rw [this, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair hij, Finset.card_univ]
  have := Finset.card_le_univ ({i, j} : Finset X)
  rw [Finset.card_pair hij] at this
  omega

/-- There is only one tree `T` without `i` and `j`. -/
theorem IsWithout.same [Fintype X] (hX : 4 ≤ Fintype.card X) {T : PhyloTree X} {i j : X} (hij : i ≠ j)
    {T' T'' : PhyloTree {z : X // z ≠ i ∧ z ≠ j}} (h : T.IsWithout i j T') (h' : T.IsWithout i j T'') : T'.Same T'' := by
  classical
  have := card_without hij
  exact same_of_score_one (Fintype.card {z : X // z ≠ i ∧ z ≠ j} - 2) _ _ (by omega) fun f hf => by
    rw [h' f, ← h f, hf]

end Parsimony.PhyloTree
