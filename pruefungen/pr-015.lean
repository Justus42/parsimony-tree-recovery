import Parsimony

/-!
Reviewer's file for pull request 15 (commit 32ac7d6), not part of the project and not checked by GitHub Actions.
Run from `lean/` after a build: `lake env lean ../pruefungen/pr-015.lean`.

* `klartext` states the theorem with Mathlib notions only and derives it from the theorem of the project.
* `ofP`: the trees of the project are not a smaller class. `exists_score`: the scores in `klartext` exist.
* `closure_of` lists every project constant on which the meaning of the statement depends.
-/
open Finset

namespace Pruefer

universe u v w

/-- number of edges whose ends differ -/
def ch {V : Type v} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (g : V → Bool) : ℕ :=
  #{e ∈ G.edgeFinset | ¬ (e.map g).IsDiag}

/-- `m` is the least number of changes over all extensions of `f` -/
def IsScore {X : Type u} {V : Type v} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : X → V) (f : X → Bool) (m : ℕ) : Prop :=
  IsLeast {c | ∃ g : V → Bool, (∀ x, g (a x) = f x) ∧ ch G g = c} m

/-- unrooted binary phylogenetic `X`-tree: `a` is a bijection onto the vertices of degree ≤ 1 -/
structure IsBinTree {X : Type u} {V : Type v} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : X → V) : Prop where
  conn : G.Connected
  acyc : G.IsAcyclic
  bij : Set.BijOn a Set.univ {v | G.degree v ≤ 1}
  deg : ∀ v, G.degree v ≤ 1 ∨ G.degree v = 3

section
variable {X : Type u} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {a : X → V}

omit [DecidableEq V] in
theorem ncard_nb (v : V) : (G.neighborSet v).ncard = G.degree v := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, Set.ncard_eq_toFinset_card', Set.toFinset_card]

def toP (h : IsBinTree G a) : Parsimony.PhyloTree X where
  V := V
  finite := inferInstance
  graph := G
  isTree := ⟨h.conn, h.acyc⟩
  leaf := a
  leaf_injective := fun x y e => h.bij.injOn (Set.mem_univ x) (Set.mem_univ y) e
  mem_range_leaf_iff v := by
    rw [ncard_nb, ← Set.image_univ, h.bij.image_eq]; rfl
  binary v hv := by
    rw [ncard_nb]
    rw [← Set.image_univ, h.bij.image_eq] at hv
    exact (h.deg v).resolve_left hv

theorem changes_eq (h : IsBinTree G a) (g : V → Bool) : (toP h).changes g = ch G g := by
  unfold Parsimony.PhyloTree.changes ch
  rw [← Set.ncard_coe_finset]
  congr 1
  ext e
  induction e with | _ x y =>
  rw [show (s(x, y) ∈ (toP h).changeSet g ↔ _) from Parsimony.PhyloTree.mem_changeSet]
  simp only [toP, coe_filter, SimpleGraph.mem_edgeFinset]
  exact Iff.rfl

theorem score_eq (h : IsBinTree G a) {f : X → Bool} {m : ℕ} (hm : IsScore G a f m) : (toP h).score f = m := by
  have : {c | ∃ g : V → Bool, (∀ x, g (a x) = f x) ∧ ch G g = c} =
      {m | ∃ g, (toP h).IsExtension f g ∧ (toP h).changes g = m} := by
    ext c
    constructor
    · rintro ⟨g, h1, h2⟩; exact ⟨g, h1, (changes_eq h g).trans h2⟩
    · rintro ⟨g, h1, h2⟩; exact ⟨g, h1, (changes_eq h g).symm.trans h2⟩
  unfold IsScore at hm
  rw [this] at hm
  exact hm.csInf_eq
end

/-- The scores in `klartext` exist, so its hypotheses `hl`, `hl'` can always be met. -/
theorem exists_score {X : Type u} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a : X → V} (h : IsBinTree G a) (f : X → Bool) : ∃ m, IsScore G a f m := by
  obtain ⟨g, hg, -⟩ := (toP h).exists_changes_eq_score f
  exact ⟨_, Nat.sInf_mem ⟨_, g, hg, rfl⟩, fun _ hc => Nat.sInf_le hc⟩

/-- The plain-text statement. `l`, `l'` are ANY functions that give the parsimony scores on the two trees. -/
theorem klartext {X : Type u} [Fintype X] [DecidableEq X]
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]
    (a : X → V) (b : X → W) (hT : IsBinTree G a) (hS : IsBinTree H b)
    (hne : ¬ ∃ φ : V → W, φ.Bijective ∧ (∀ u v, G.Adj u v ↔ H.Adj (φ u) (φ v)) ∧ ∀ x, φ (a x) = b x)
    (l l' : (X → Bool) → ℕ) (hl : ∀ f, IsScore G a f (l f)) (hl' : ∀ f, IsScore H b f (l' f))
    (k : ℕ) (hk : k ≥ 1) (hn : Fintype.card X ≥ 5 * k + 3) :
    ∑ f with l f = k, l f < ∑ f with l f = k, l' f := by
  have e1 : (toP hT).score = l := funext fun f => score_eq hT (hl f)
  have e2 : (toP hS).score = l' := funext fun f => score_eq hS (hl' f)
  have := (toP hT).isUniqueMPTree_of_five_mul_add_three_le hk hn (toP hS) (by
    rintro ⟨φ, hφ⟩
    exact hne ⟨φ, φ.bijective, fun u v => (φ.map_adj_iff).symm, hφ⟩)
  unfold Parsimony.PhyloTree.totalScore Parsimony.PhyloTree.alignment at this
  rw [e1, e2] at this
  convert this

/-- The class of trees is not smaller than intended: every `PhyloTree` is an `IsBinTree`. -/
theorem ofP {X : Type u} (T : Parsimony.PhyloTree X) [Fintype T.V] [DecidableRel T.graph.Adj] :
    IsBinTree T.graph T.leaf := by
  classical
  refine ⟨T.isTree.connected, T.isTree.isAcyclic, ⟨?_, ?_, ?_⟩, fun v => ?_⟩
  · intro x _; exact (ncard_nb (G := T.graph) (T.leaf x)).ge.trans ((T.mem_range_leaf_iff _).1 ⟨x, rfl⟩)
  · exact T.leaf_injective.injOn
  · intro v hv
    obtain ⟨x, hx⟩ := (T.mem_range_leaf_iff v).2 ((ncard_nb (G := T.graph) v).trans_le hv)
    exact ⟨x, Set.mem_univ x, hx⟩
  · by_cases hv : v ∈ Set.range T.leaf
    · exact .inl (ncard_nb (G := T.graph) v ▸ (T.mem_range_leaf_iff _).1 hv)
    · exact .inr (ncard_nb (G := T.graph) v ▸ T.binary v hv)

end Pruefer

#check @Parsimony.PhyloTree.isUniqueMPTree_of_five_mul_add_three_le
#print axioms Parsimony.PhyloTree.isUniqueMPTree_of_five_mul_add_three_le
#print axioms Parsimony.PhyloTree.twoScores
#print axioms Parsimony.Examples.caterpillarA_lt_caterpillarB
#print axioms Pruefer.klartext
#print axioms Pruefer.ofP
#print axioms Pruefer.exists_score
#print Parsimony.PhyloTree
#print Parsimony.PhyloTree.IsUniqueMPTree
#print Parsimony.PhyloTree.alignment
#print Parsimony.PhyloTree.totalScore
#print Parsimony.PhyloTree.score
#print Parsimony.PhyloTree.changes
#print Parsimony.PhyloTree.changeSet
#print Parsimony.PhyloTree.IsExtension
#print Parsimony.PhyloTree.Same
#print Parsimony.Character

open Lean Elab Command in
/-- All constants of the project that the meaning of the statement depends on (types and bodies of definitions). -/
elab "closure_of " n:ident : command => do
  let env ← getEnv
  let some i := env.find? n.getId | throwError "missing"
  let mut todo := i.type.getUsedConstants.toList
  let mut seen : NameSet := {}
  let mut own : Array Name := #[]
  while true do
    match todo with
    | [] => break
    | c :: cs =>
      todo := cs
      if seen.contains c then continue
      seen := seen.insert c
      let some ci := env.find? c | continue
      let some idx := env.getModuleIdxFor? c | continue
      let m := env.header.moduleNames[idx.toNat]!
      if m.getRoot == `Parsimony then
        own := own.push c
        todo := ci.type.getUsedConstants.toList ++ todo
        if let .defnInfo d := ci then todo := d.value.getUsedConstants.toList ++ todo
        if let .inductInfo d := ci then todo := d.ctors ++ todo
  logInfo m!"project constants in the statement: {own}"
  logInfo m!"others directly used: {(seen.toList.filter fun c => !own.contains c)}"
closure_of Parsimony.PhyloTree.isUniqueMPTree_of_five_mul_add_three_le
