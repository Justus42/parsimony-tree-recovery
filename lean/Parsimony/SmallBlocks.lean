module

public import Parsimony.FewBlocks

/-!
# The conjecture for trees that are composed of few common subtrees

* `totalScore_lt_of_pStar`: Theorem 1 of `kleine-bloecke/BEWEIS.md`. The conjecture follows from P* for pairs of trees
  whose leaves stand for common rooted subtrees with at most three leaves, without a common cherry, at least five of them.
* `totalScore_lt_of_composedOf_five`: the conjecture for every tree that is composed of the same at most five rooted
  subtrees as `T` in a different way.
-/

@[expose] public section

universe u

namespace Parsimony

namespace PhyloTree

/-! ## Four subtrees -/

/-- All subtrees have two leaves. -/
def allOne (l : List ℕ) : Bool := l.all fun v => Nat.beq v 1

/-- P* for all pairs of trees on `m` common subtrees without a common cherry. -/
def PStarFor (m : ℕ) : Prop := ∀ (Y : Type u) [Fintype Y] [DecidableEq Y] (T S : PhyloTree Y) (t : Y → ℕ),
  Fintype.card Y = m → T.NoCommonCherry S → (∃ σ, T.partialScore σ ≠ S.partialScore σ) → (∀ y, t y ≤ 2) →
    PStar (T.excess S t) (∑ y, (t y + 1))

/-- One pair of trees with 4 leaves of each orbit. -/
def pairsFour : List (RTree ℕ × RTree ℕ) := [
  (.node (.leaf 1) (.node (.leaf 2) (.leaf 3)), .node (.node (.leaf 1) (.leaf 3)) (.leaf 2))]

def movesFour : List (List ℕ × ℕ) := [
  ([0, 1, 2, 3], 0), ([0, 1, 3, 2], 0)]

/-- One pair of trees with 5 leaves of each orbit. -/
def pairsFive : List (RTree ℕ × RTree ℕ) := [

  (.node (.leaf 1) (.node (.leaf 2) (.node (.leaf 3) (.leaf 4))), .node (.node (.node (.leaf 1) (.leaf 4)) (.leaf 3)) (.leaf 2)),
  (.node (.leaf 1) (.node (.leaf 2) (.node (.leaf 3) (.leaf 4))), .node (.node (.node (.leaf 1) (.leaf 4)) (.leaf 2)) (.leaf 3))]

def movesFive : List (List ℕ × ℕ) := [
  ([0, 1, 2, 3, 4], 0), ([0, 1, 2, 4, 3], 0), ([0, 1, 2, 3, 4], 1), ([1, 0, 2, 4, 3], 0), ([4, 3, 2, 1, 0], 0),
  ([3, 4, 2, 0, 1], 0), ([0, 1, 2, 4, 3], 1), ([1, 0, 2, 3, 4], 0), ([4, 3, 2, 0, 1], 0), ([3, 4, 2, 1, 0], 0)]

/-- One pair of trees with 6 leaves of each orbit. -/
def pairsSix : List (RTree ℕ × RTree ℕ) := [

  (.node (.leaf 1) (.node (.leaf 2) (.node (.leaf 3) (.node (.leaf 4) (.leaf 5)))), .node (.node (.node (.node (.leaf 1) (.leaf 5)) (.leaf 4)) (.leaf 3)) (.leaf 2)),
  (.node (.leaf 1) (.node (.leaf 2) (.node (.leaf 3) (.node (.leaf 4) (.leaf 5)))), .node (.node (.node (.node (.leaf 1) (.leaf 5)) (.leaf 3)) (.leaf 4)) (.leaf 2)),
  (.node (.leaf 1) (.node (.leaf 2) (.node (.leaf 3) (.node (.leaf 4) (.leaf 5)))), .node (.node (.node (.node (.leaf 1) (.leaf 3)) (.leaf 5)) (.leaf 4)) (.leaf 2)),
  (.node (.leaf 1) (.node (.leaf 2) (.node (.leaf 3) (.node (.leaf 4) (.leaf 5)))), .node (.node (.node (.leaf 1) (.node (.leaf 3) (.leaf 5))) (.leaf 4)) (.leaf 2)),
  (.node (.leaf 1) (.node (.leaf 2) (.node (.leaf 3) (.node (.leaf 4) (.leaf 5)))), .node (.node (.node (.leaf 1) (.leaf 5)) (.node (.leaf 3) (.leaf 4))) (.leaf 2)),
  (.node (.leaf 1) (.node (.leaf 2) (.node (.leaf 3) (.node (.leaf 4) (.leaf 5)))), .node (.node (.leaf 1) (.node (.node (.leaf 3) (.leaf 5)) (.leaf 4))) (.leaf 2)),
  (.node (.leaf 1) (.node (.leaf 2) (.node (.leaf 3) (.node (.leaf 4) (.leaf 5)))), .node (.node (.node (.node (.leaf 1) (.leaf 5)) (.leaf 4)) (.leaf 2)) (.leaf 3)),
  (.node (.leaf 1) (.node (.leaf 2) (.node (.leaf 3) (.node (.leaf 4) (.leaf 5)))), .node (.node (.node (.node (.leaf 1) (.leaf 5)) (.leaf 2)) (.leaf 4)) (.leaf 3)),
  (.node (.leaf 1) (.node (.leaf 2) (.node (.leaf 3) (.node (.leaf 4) (.leaf 5)))), .node (.node (.node (.leaf 1) (.node (.leaf 2) (.leaf 5))) (.leaf 4)) (.leaf 3)),
  (.node (.leaf 1) (.node (.leaf 2) (.node (.leaf 3) (.node (.leaf 4) (.leaf 5)))), .node (.node (.node (.leaf 1) (.leaf 5)) (.node (.leaf 2) (.leaf 4))) (.leaf 3)),
  (.node (.leaf 1) (.node (.leaf 2) (.node (.leaf 3) (.node (.leaf 4) (.leaf 5)))), .node (.node (.leaf 1) (.node (.node (.leaf 2) (.leaf 5)) (.leaf 4))) (.leaf 3)),
  (.node (.leaf 1) (.node (.leaf 2) (.node (.leaf 3) (.node (.leaf 4) (.leaf 5)))), .node (.node (.node (.leaf 1) (.leaf 5)) (.leaf 4)) (.node (.leaf 2) (.leaf 3))),
  (.node (.leaf 1) (.node (.leaf 2) (.node (.leaf 3) (.node (.leaf 4) (.leaf 5)))), .node (.node (.node (.node (.leaf 1) (.leaf 5)) (.leaf 3)) (.leaf 2)) (.leaf 4)),
  (.node (.leaf 1) (.node (.leaf 2) (.node (.leaf 3) (.node (.leaf 4) (.leaf 5)))), .node (.node (.node (.leaf 1) (.leaf 5)) (.node (.leaf 2) (.leaf 3))) (.leaf 4)),
  (.node (.leaf 1) (.node (.node (.leaf 2) (.leaf 3)) (.node (.leaf 4) (.leaf 5))), .node (.node (.node (.node (.leaf 1) (.leaf 5)) (.leaf 4)) (.leaf 3)) (.leaf 2)),
  (.node (.leaf 1) (.node (.node (.leaf 2) (.leaf 3)) (.node (.leaf 4) (.leaf 5))), .node (.node (.node (.node (.leaf 1) (.leaf 5)) (.leaf 3)) (.leaf 4)) (.leaf 2)),
  (.node (.leaf 1) (.node (.node (.leaf 2) (.leaf 3)) (.node (.leaf 4) (.leaf 5))), .node (.node (.node (.node (.leaf 1) (.leaf 3)) (.leaf 5)) (.leaf 4)) (.leaf 2)),
  (.node (.leaf 1) (.node (.node (.leaf 2) (.leaf 3)) (.node (.leaf 4) (.leaf 5))), .node (.node (.node (.leaf 1) (.leaf 5)) (.node (.leaf 3) (.leaf 4))) (.leaf 2))]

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

end PhyloTree

end Parsimony
