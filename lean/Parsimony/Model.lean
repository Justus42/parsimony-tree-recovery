module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Card

/-!
# Trees, parsimony score and the conjecture

The definitions follow Section 2.1 of Mareike Fischer, *On the correctness of Maximum Parsimony for data
with few substitutions in the NNI neighborhood of phylogenetic trees*, arXiv:2403.01282v5. The conjecture
is Conjecture 2 there. This file contains definitions only. Nothing here claims that the conjecture holds.
-/

@[expose] public section

namespace Parsimony

/-- An **unrooted binary phylogenetic `X`-tree**: a finite connected acyclic graph whose leaves, the
vertices of degree at most 1, are bijectively labelled by `X`, and whose other vertices have degree 3.

The degree of `v` is the number of its neighbours, `(graph.neighborSet v).ncard`. -/
structure PhyloTree (X : Type*) where
  /-- The vertices. `Type` is no restriction, because there are only finitely many. -/
  V : Type
  finite : Finite V
  /-- The edges: a simple undirected graph. -/
  graph : SimpleGraph V
  /-- Connected and without cycles. -/
  isTree : graph.IsTree
  /-- The vertex that carries the label `x`. -/
  leaf : X → V
  /-- Different labels sit at different vertices … -/
  leaf_injective : Function.Injective leaf
  /-- … and the labelled vertices are exactly the leaves. -/
  mem_range_leaf_iff : ∀ v, v ∈ Set.range leaf ↔ (graph.neighborSet v).ncard ≤ 1
  /-- Every inner vertex has degree 3. -/
  binary : ∀ v, v ∉ Set.range leaf → (graph.neighborSet v).ncard = 3

/-- A **binary character** on `X`: every taxon gets one of two states. -/
abbrev Character (X : Type*) := X → Bool

namespace PhyloTree

variable {X : Type*}

/-- Two trees are **the same** if a graph isomorphism between them keeps every leaf label. The names of
the inner vertices do not matter, the names of the leaves do. -/
def Same (T T' : PhyloTree X) : Prop :=
  ∃ φ : T.graph ≃g T'.graph, ∀ x, φ (T.leaf x) = T'.leaf x

/-- `g` is an **extension** of the character `f`: a state for every vertex that agrees with `f` on the
leaves. -/
def IsExtension (T : PhyloTree X) (f : Character X) (g : T.V → Bool) : Prop :=
  ∀ x, g (T.leaf x) = f x

/-- The edges whose two ends have different states under `g`. -/
def changeSet (T : PhyloTree X) (g : T.V → Bool) : Set (Sym2 T.V) :=
  {e | ∃ u v, e = s(u, v) ∧ T.graph.Adj u v ∧ g u ≠ g v}

/-- The **changing number** `ch(g)`: how many edges have ends with different states. -/
noncomputable def changes (T : PhyloTree X) (g : T.V → Bool) : ℕ :=
  (T.changeSet g).ncard

/-- The **parsimony score** `l(f, T)`: the least changing number of an extension of `f`. That the minimum
is attained is `PhyloTree.exists_changes_eq_score`. -/
noncomputable def score (T : PhyloTree X) (f : Character X) : ℕ :=
  sInf {m | ∃ g, T.IsExtension f g ∧ T.changes g = m}

variable [Fintype X]

open Classical in
/-- `A_k(T)`: the characters with score **exactly** `k` on `T`, each of them once. A character and the one
with both states swapped are two different characters. -/
noncomputable def alignment (T : PhyloTree X) (k : ℕ) : Finset (Character X) :=
  {f | T.score f = k}

/-- The parsimony score `l(A, T)` of a set of characters: the sum of the scores. -/
noncomputable def totalScore (T : PhyloTree X) (A : Finset (Character X)) : ℕ :=
  ∑ f ∈ A, T.score f

/-- `T` is the **unique maximum parsimony tree** for `A`: every other binary phylogenetic tree with the
same leaf labels has a larger score. -/
def IsUniqueMPTree (T : PhyloTree X) (A : Finset (Character X)) : Prop :=
  ∀ T' : PhyloTree X, ¬ T.Same T' → T.totalScore A < T'.totalScore A

end PhyloTree

/-- The conjecture for one number `k` of changes: whenever `k ≤ (n - 3) / 3` (a fraction, not rounded),
every binary phylogenetic tree `T` with `n` leaves is the unique maximum parsimony tree for `A_k(T)`. -/
def ConjectureFor (k : ℕ) : Prop :=
  ∀ (X : Type) [Fintype X] (T : PhyloTree X),
    (k : ℚ) ≤ ((Fintype.card X : ℚ) - 3) / 3 → T.IsUniqueMPTree (T.alignment k)

/-- **Fischer's Conjecture 2.** The condition `1 ≤ k` is left implicit in the paper. It is needed: every
tree has score 0 on `A_0(T)`, see `PhyloTree.totalScore_alignment_zero`. -/
def Conjecture : Prop :=
  ∀ k : ℕ, 1 ≤ k → ConjectureFor k

end Parsimony
