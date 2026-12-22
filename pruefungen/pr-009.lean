import Parsimony

/-! Own checks of the reviewer, not part of the pull request. -/

open Parsimony Parsimony.PhyloTree

-- `Same` is an equivalence relation
theorem same_refl {X : Type*} (T : PhyloTree X) : T.Same T := ⟨.refl, fun _ => rfl⟩
theorem same_symm {X : Type*} {T T' : PhyloTree X} : T.Same T' → T'.Same T :=
  fun ⟨φ, h⟩ => ⟨φ.symm, fun x => by rw [← h x]; exact φ.symm_apply_apply _⟩
theorem same_trans {X : Type*} {T T' T'' : PhyloTree X} : T.Same T' → T'.Same T'' → T.Same T'' :=
  fun ⟨φ, h⟩ ⟨ψ, h'⟩ => ⟨φ.trans ψ, fun x => by rw [← h' x, ← h x]; rfl⟩

/-- Trees that are the same have the same score, so `¬ Same` cannot be weakened to `≠`. -/
theorem score_le_of_same {X : Type*} {T T' : PhyloTree X} (h : T.Same T') (f : Character X) :
    T'.score f ≤ T.score f := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨g, hg, hc⟩ := T.exists_changes_eq_score f
  have he : T'.IsExtension f (fun v => g (φ.symm v)) := fun x => by
    change g (φ.symm (T'.leaf x)) = f x
    rw [← hφ x, ← hg x]; exact congrArg g (φ.symm_apply_apply _)
  refine (score_le he).trans ?_
  rw [← hc, changes, changes, ← Set.ncard_image_of_injective _ (Sym2.map.injective φ.symm.injective)]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro _ ⟨_, ⟨u, v, rfl, huv, hne⟩, rfl⟩
  exact mem_changeSet.2 ⟨φ.symm.map_adj_iff.2 huv, hne⟩

theorem score_eq_of_same {X : Type*} {T T' : PhyloTree X} (h : T.Same T') (f : Character X) :
    T'.score f = T.score f := (score_le_of_same h f).antisymm (score_le_of_same (same_symm h) f)

/-- There is no tree without leaves. -/
theorem no_empty_tree (T : PhyloTree Empty) : False := by
  have hr : ∀ v, v ∉ Set.range T.leaf := fun v ⟨x, _⟩ => x.elim
  have : Finite T.V := T.finite
  have := Fintype.ofFinite T.V
  classical
  have hE := T.isTree.card_edgeFinset
  have hS := T.graph.sum_degrees_eq_twice_card_edges
  have hd : ∀ v, T.graph.degree v = 3 := fun v => by
    rw [← T.graph.card_neighborSet_eq_degree, ← T.binary v (hr v), Set.ncard_eq_toFinset_card',
      Set.toFinset_card]
  simp only [hd, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hS
  omega

/-- One leaf: the tree with a single vertex is allowed, as in the paper (degree ≤ 1). -/
def single : PhyloTree Unit where
  V := Unit
  finite := inferInstance
  graph := ⊥
  isTree := by
    refine ⟨{ preconnected := fun _ _ => .refl _, nonempty := ⟨()⟩ }, ?_⟩
    exact SimpleGraph.isAcyclic_bot
  leaf := id
  leaf_injective := Function.injective_id
  mem_range_leaf_iff := fun v => by simp [SimpleGraph.neighborSet]
  binary := fun v h => (h ⟨v, rfl⟩).elim

/-- The conjecture in whole numbers, for the leaf set `Fin n` only: nothing is lost. -/
theorem conjecture_iff : Conjecture ↔ ∀ k n : ℕ, 1 ≤ k → 3 * k + 3 ≤ n →
    ∀ T T' : PhyloTree (Fin n), ¬ T.Same T' →
      ∑ f with T.score f = k, T.score f < ∑ f with T.score f = k, T'.score f := by
  constructor
  · intro h k n hk hn T T' hne
    have := h k hk (Fin n) T ((le_div_three_iff _ _).2 (by simpa using hn)) T' hne
    simp only [totalScore] at this
    convert this using 2 <;> (ext f; simp)
  · intro h k hk X _ T hn T' hne
    have hn := (le_div_three_iff _ _).1 hn
    let e : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
    let R : PhyloTree X → PhyloTree (Fin (Fintype.card X)) := fun S =>
      { V := S.V, finite := S.finite, graph := S.graph, isTree := S.isTree
        leaf := S.leaf ∘ e.symm
        leaf_injective := S.leaf_injective.comp e.symm.injective
        mem_range_leaf_iff := fun v => by
          rw [e.symm.surjective.range_comp]; exact S.mem_range_leaf_iff v
        binary := fun v hv => S.binary v (by rwa [e.symm.surjective.range_comp] at hv) }
    have hs : ∀ (S : PhyloTree X) f, (R S).score f = S.score (f ∘ e) := fun S f => by
      have hx : ∀ g : S.V → Bool, (R S).IsExtension f g ↔ S.IsExtension (f ∘ e) g := fun g =>
        ⟨fun hg x => by simpa [R] using hg (e x), fun hg x => by simpa [R] using hg (e.symm x)⟩
      exact congrArg sInf (Set.ext fun m => exists_congr fun g => and_congr_left' (hx g))
    have hR : ¬ (R T).Same (R T') := fun ⟨φ, hφ⟩ =>
      hne ⟨φ, fun x => by simpa [R] using hφ (e x)⟩
    have key := h k _ hk hn (R T) (R T') hR
    simp only [hs] at key
    have move : ∀ S : PhyloTree X, S.totalScore (T.alignment k) =
        ∑ f : Character (Fin (Fintype.card X)) with T.score (f ∘ e) = k, S.score (f ∘ e) := fun S => by
      refine Finset.sum_bij' (fun f _ => f ∘ e.symm) (fun f _ => f ∘ e) ?_ ?_ ?_ ?_ ?_ <;>
        intro f hf <;> simp_all [Function.comp_assoc]
    rw [move, move]
    exact key

-- k = 1: the smallest n in the statement is 6, the theorem itself covers n ≥ 2
example : ((1 : ℕ) : ℚ) ≤ ((6 : ℕ) - 3) / 3 ∧ ¬ ((1 : ℕ) : ℚ) ≤ ((5 : ℕ) - 3) / 3 := by norm_num
#check @isUniqueMPTree_one

#print axioms conjecture_iff
#print axioms Conjecture
#print axioms conjectureFor_one
#print axioms isUniqueMPTree_one
#print axioms exists_changes_eq_score
#print axioms score_contract
#print axioms Examples.score_quartetA
#print axioms Examples.score_quartetB
#print axioms Examples.quartetA_not_same_quartetB
#print axioms Examples.caterpillar_isUniqueMPTree
#print axioms Examples.quartetA_not_isUniqueMPTree_zero
#print axioms score_eq_of_same
#print axioms no_empty_tree
#print axioms single
