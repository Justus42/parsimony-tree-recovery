module

public import Parsimony.Cells
public import Parsimony.SeventeenQuarters

/-!
# Fischer's Conjecture 2 for `n ≥ 3.5k + 200`, `n ≥ 3.75k + 130` and `n ≥ 3.25k + 520`

The theorems of `schranke-3-5k/BEWEIS.md`, for every `k ≥ 1`. For `4n ≥ 17k + 48` the theorem from
`SeventeenQuarters.lean` is used. In the remaining range every pair `n`, `k` lies in one of finitely many cells.
-/

@[expose] public section

namespace Parsimony

namespace PhyloTree

variable {X : Type*} [Fintype X]

/-- If the cells cover the range below `4n = 17k + 48`, the bound `a n ≥ b k + c` is enough. -/
theorem isUniqueMPTree_of_cells (T : PhyloTree X) {L : Line} {C : Cell} {l : List Cell}
    (hok : (C :: l).all (fun C => C.ok L) = true) (hchain : chainOK (C :: l) = true) {k : ℕ} (hk : 1 ≤ k)
    (hL : L.b * k + L.c ≤ L.a * Fintype.card X)
    (hcover : 4 * Fintype.card X < 17 * k + 48 → 10 ≤ k ∧ 2 * k ≤ Fintype.card X ∧
      (C.mid - C.half : ℤ) * (Fintype.card X - (k - 5)) ≤ 100000 * (k - 5) ∧
      (100000 * (k - 5) : ℤ) ≤ (((C :: l).getLast (by simp)).mid + ((C :: l).getLast (by simp)).half) *
        (Fintype.card X - (k - 5))) : T.IsUniqueMPTree (T.alignment k) := by
  rcases Nat.lt_or_ge (4 * Fintype.card X) (17 * k + 48) with h | h
  · obtain ⟨h1, h2, h3, h4⟩ := hcover h
    obtain ⟨D, hD, hD'⟩ := exists_holds (by omega) h2 C l hchain h3 h4
    exact D.isUniqueMPTree T (rateAt_ok _) (upAt_ok _) (downAt_ok _) (List.all_eq_true.1 hok D hD) h1 h2 hD' hL
  · exact T.isUniqueMPTree_of_seventeen_mul_add_le hk h

/-- **`n ≥ 3.5k + 200` is enough.** Let `T` be a binary phylogenetic tree with `n` leaves, `k ≥ 1` and
`2n ≥ 7k + 400`. Then `T` is the unique maximum parsimony tree for `A_k(T)`: every other tree has a larger score. -/
theorem isUniqueMPTree_of_seven_mul_add_le (T : PhyloTree X) {k : ℕ} (hk : 1 ≤ k)
    (hn : 7 * k + 400 ≤ 2 * Fintype.card X) : T.IsUniqueMPTree (T.alignment k) := by
  refine T.isUniqueMPTree_of_cells sevenCells_ok (by decide +kernel) hk hn fun h => ?_
  simp only [List.getLast]
  omega

/-- **`n ≥ 3.75k + 130` is enough.** -/
theorem isUniqueMPTree_of_fifteen_mul_add_le (T : PhyloTree X) {k : ℕ} (hk : 1 ≤ k)
    (hn : 15 * k + 520 ≤ 4 * Fintype.card X) : T.IsUniqueMPTree (T.alignment k) := by
  refine T.isUniqueMPTree_of_cells fifteenCells_ok (by decide +kernel) hk hn fun h => ?_
  simp only [List.getLast]
  omega

/-- **`n ≥ 3.25k + 520` is enough.** -/
theorem isUniqueMPTree_of_thirteen_mul_add_le (T : PhyloTree X) {k : ℕ} (hk : 1 ≤ k)
    (hn : 13 * k + 2080 ≤ 4 * Fintype.card X) : T.IsUniqueMPTree (T.alignment k) := by
  refine T.isUniqueMPTree_of_cells thirteenCells_ok (by decide +kernel) hk hn fun h => ?_
  simp only [List.getLast]
  omega

end PhyloTree

end Parsimony
