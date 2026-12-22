import Parsimony

/-!
Reviewer's file for pull request 52, not part of the build. Run from `lean/` after `lake build`:

    lake env lean ../pruefungen/pr-052.lean

`Klartext` restates the three claims with Mathlib notions and definitions of its own only, nothing from `Model.lean`.
-/

set_option autoImplicit false

/-! ## The statements as Lean sees them -/

section
set_option pp.funBinderTypes true
#check @Parsimony.PhyloTree.isUniqueMPTree_of_seventeen_mul_add_le
#check @Parsimony.PhyloTree.isUniqueMPTree_of_nine_mul_add_le
#check @Parsimony.PhyloTree.isUniqueMPTree_of_leafBound_le
#print Parsimony.PhyloTree
#print Parsimony.PhyloTree.Same
#print Parsimony.PhyloTree.IsExtension
#print Parsimony.PhyloTree.changeSet
#print Parsimony.PhyloTree.changes
#print Parsimony.PhyloTree.score
#print Parsimony.PhyloTree.alignment
#print Parsimony.PhyloTree.totalScore
#print Parsimony.PhyloTree.IsUniqueMPTree
#print Parsimony.leafBound
#print Parsimony.smallBounds
end

/-! ## The claims in plain terms -/

namespace Klartext

/-- `(V, E)` with leaf map `l` is an unrooted binary phylogenetic `X`-tree: connected, no cycle, the vertices of degree at
most 1 are labelled one to one by `X`, all others have degree 3. -/
def IsBinaryTree {X V : Type} (G : SimpleGraph V) (l : X → V) : Prop :=
  Finite V ∧ G.Connected ∧ G.IsAcyclic ∧ Function.Injective l ∧
    (∀ v, (∃ x, l x = v) ↔ Nat.card {w // G.Adj v w} ≤ 1) ∧
    ∀ v, (¬ ∃ x, l x = v) → Nat.card {w // G.Adj v w} = 3

/-- Fischer's `T ≃ T'`: a bijection of the vertices that respects the edges in both directions and fixes the leaves. -/
def Iso {X V W : Type} (G : SimpleGraph V) (l : X → V) (H : SimpleGraph W) (m : X → W) : Prop :=
  ∃ φ : V → W, Function.Bijective φ ∧ (∀ u v, G.Adj u v ↔ H.Adj (φ u) (φ v)) ∧ ∀ x, φ (l x) = m x

/-- `s` is the smallest number of edges with two different ends, over all extensions of `f`. -/
def IsScore {X V : Type} (G : SimpleGraph V) (l : X → V) (f : X → Bool) (s : ℕ) : Prop :=
  IsLeast {c | ∃ g : V → Bool, (∀ x, g (l x) = f x) ∧
    c = Nat.card {e : Sym2 V // e ∈ G.edgeSet ∧ ∃ u v, e = s(u, v) ∧ g u ≠ g v}} s

open Parsimony

/-- A tree in the sense of this file is a tree in the sense of `Model.lean`. -/
def toPhylo {X V : Type} (G : SimpleGraph V) (l : X → V) (h : IsBinaryTree G l) : PhyloTree X where
  V := V
  finite := h.1
  graph := G
  isTree := ⟨h.2.1, h.2.2.1⟩
  leaf := l
  leaf_injective := h.2.2.2.1
  mem_range_leaf_iff v := h.2.2.2.2.1 v
  binary v hv := h.2.2.2.2.2 v hv

/-- And the other way round. -/
theorem ofPhylo {X : Type} (T : PhyloTree X) : IsBinaryTree T.graph T.leaf :=
  ⟨T.finite, T.isTree.1, T.isTree.2, T.leaf_injective, fun v => T.mem_range_leaf_iff v, fun v hv => T.binary v hv⟩

theorem iso_of_same {X : Type} {T S : PhyloTree X} (h : T.Same S) : Iso T.graph T.leaf S.graph S.leaf := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, φ.bijective, fun u v => φ.map_adj_iff.symm, hφ⟩

theorem same_of_iso {X : Type} {T S : PhyloTree X} (h : Iso T.graph T.leaf S.graph S.leaf) : T.Same S := by
  obtain ⟨φ, hb, he, hl⟩ := h
  exact ⟨⟨Equiv.ofBijective φ hb, fun {u v} => (he u v).symm⟩, hl⟩

theorem isScore {X : Type} (T : PhyloTree X) (f : X → Bool) : IsScore T.graph T.leaf f (T.score f) := by
  have key : ∀ g : T.V → Bool,
      Nat.card {e : Sym2 T.V // e ∈ T.graph.edgeSet ∧ ∃ u v, e = s(u, v) ∧ g u ≠ g v} = T.changes g := by
    intro g
    unfold PhyloTree.changes
    rw [← Nat.card_coe_set_eq]
    congr 2
    ext e
    constructor
    · rintro ⟨h1, u, v, rfl, h2⟩
      exact ⟨u, v, rfl, h1, h2⟩
    · rintro ⟨u, v, rfl, h1, h2⟩
      exact ⟨h1, u, v, rfl, h2⟩
  constructor
  · obtain ⟨g, h1, h2⟩ := T.exists_changes_eq_score f
    exact ⟨g, h1, by rw [key, h2]⟩
  · rintro c ⟨g, h1, rfl⟩
    rw [key]
    exact PhyloTree.score_le h1

/-- The conclusion: for any two functions that give the scores on the two trees, the sum over all `f` with score exactly
`k` on the first tree is smaller on the first tree. -/
def Conclusion (n k : ℕ) : Prop :=
  ∀ (V W : Type) (G : SimpleGraph V) (l : Fin n → V) (H : SimpleGraph W) (m : Fin n → W),
    IsBinaryTree G l → IsBinaryTree H m → ¬ Iso G l H m →
    ∀ t s : (Fin n → Bool) → ℕ, (∀ f, IsScore G l f (t f)) → (∀ f, IsScore H m f (s f)) →
      ∑ f ∈ Finset.univ.filter (fun f => t f = k), t f < ∑ f ∈ Finset.univ.filter (fun f => t f = k), s f

theorem conclusion_of {n k : ℕ} (h : ∀ T : PhyloTree (Fin n), T.IsUniqueMPTree (T.alignment k)) : Conclusion n k := by
  intro V W G l H m hG hH hne t s ht hs
  have ht' : t = (toPhylo G l hG).score := funext fun f => (ht f).unique (isScore (toPhylo G l hG) f)
  have hs' : s = (toPhylo H m hH).score := funext fun f => (hs f).unique (isScore (toPhylo H m hH) f)
  have := h (toPhylo G l hG) (toPhylo H m hH) fun h' => hne (iso_of_same h')
  unfold PhyloTree.totalScore PhyloTree.alignment at this
  rw [ht', hs']
  convert this

/-- Claim 1. -/
theorem claim1 (n k : ℕ) (hk : 1 ≤ k) (hn : 4 * n ≥ 17 * k + 48) : Conclusion n k :=
  conclusion_of fun T => T.isUniqueMPTree_of_seventeen_mul_add_le hk (by simpa using hn)

/-- Claim 2. -/
theorem claim2 (n k : ℕ) (hk : 1 ≤ k) (hn : 2 * n ≥ 9 * k + 10) : Conclusion n k :=
  conclusion_of fun T => T.isUniqueMPTree_of_nine_mul_add_le hk (by simpa using hn)

/-- `(k, n_k)`, typed from the assignment, not taken from `smallBounds`. -/
def table : List (ℕ × ℕ) :=
  [(2, 11), (3, 16), (4, 21), (5, 26), (6, 31), (7, 35), (8, 40), (9, 45), (10, 50), (11, 54), (12, 58), (13, 63),
    (14, 68), (15, 73), (16, 77), (17, 82), (18, 86), (19, 90), (20, 94), (21, 99), (22, 103), (23, 107), (24, 112),
    (25, 116), (26, 121), (27, 125)]

example : table.map Prod.fst = (List.range 26).map (· + 2) := by decide

/-- Claim 3. -/
theorem claim3 (n : ℕ) : ∀ p ∈ table, n ≥ p.2 → Conclusion n p.1 := by
  intro p hp hn
  have key : ∀ p ∈ table, 1 ≤ p.1 ∧ leafBound p.1 = p.2 := by decide
  have key := key p hp
  exact conclusion_of fun T => T.isUniqueMPTree_of_leafBound_le key.1 (by simpa [key.2] using hn)

/-! ## `leafBound` -/

example : (List.range 28).map leafBound = [0, 2, 11, 16, 21, 26, 31, 35, 40, 45, 50, 54, 58, 63, 68, 73, 77, 82, 86, 90,
    94, 99, 103, 107, 112, 116, 121, 125] := by decide

/-- For `k ≥ 28`, `n ≥ leafBound k` says exactly `4n ≥ 17k + 48`. -/
theorem leafBound_iff (n k : ℕ) (hk : 28 ≤ k) : leafBound k ≤ n ↔ 17 * k + 48 ≤ 4 * n := by
  unfold leafBound
  rw [ite_eq_right (by omega)]
  omega

/-! ## The hypotheses can be met, together, for every one of the claims -/

open Parsimony.Examples in
/-- `n = 17` and two trees that are not isomorphic: claim 1 with `k = 1`, claim 2 with `k = 2`, claim 3 with `k = 3`. -/
theorem not_empty : IsBinaryTree longCaterpillarA.graph longCaterpillarA.leaf ∧
    IsBinaryTree longCaterpillarB.graph longCaterpillarB.leaf ∧
    ¬ Iso longCaterpillarA.graph longCaterpillarA.leaf longCaterpillarB.graph longCaterpillarB.leaf ∧
    4 * 17 ≥ 17 * 1 + 48 ∧ 2 * 17 ≥ 9 * 2 + 10 ∧ 17 ≥ 16 :=
  ⟨ofPhylo _, ofPhylo _, fun h => longCaterpillarA_not_same_longCaterpillarB (same_of_iso h), by decide, by decide,
    by decide⟩

end Klartext

#print axioms Parsimony.PhyloTree.isUniqueMPTree_of_seventeen_mul_add_le
#print axioms Parsimony.PhyloTree.isUniqueMPTree_of_nine_mul_add_le
#print axioms Parsimony.PhyloTree.isUniqueMPTree_of_leafBound_le
#print axioms Parsimony.FullTables.at2_ok
#print axioms Parsimony.FullTables.from122_ok
#print axioms Klartext.claim1
#print axioms Klartext.claim2
#print axioms Klartext.claim3
#print axioms Klartext.not_empty

/-! ## The tables

The proof term of a table is `of_decide_eq_true (Eq.refl true)`: the kernel itself has to compute `ok`. The test is not
always true: with one leaf less, or one number changed, it is false. -/

section
open Parsimony.FullTables

theorem at2_again : at2.ok = true := of_decide_eq_true (Eq.refl true)
#print axioms at2_again

example : at2.ok = true ∧ { at2 with q := at2.q - 4 }.ok = false := by decide +kernel
example : { at2 with eps := 2 * at2.scale }.ok = false := by decide +kernel
example : at27.ok = true ∧ { at27 with q := at27.q - 4 }.ok = false := by decide +kernel
example : from122.ok = true ∧ { from122 with first := 28 }.ok = false := by decide +kernel
example : from28.ok = true ∧ { from28 with q := from28.q - 4 }.ok = false := by decide +kernel

end
