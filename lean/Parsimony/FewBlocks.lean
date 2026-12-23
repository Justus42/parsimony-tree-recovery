module

public import Parsimony.StartTable
public import Parsimony.Blocks

/-!
# Trees that are composed of few common subtrees

The last step: `pairs m` lists all pairs of different trees with `m` leaves, and if one evaluation of `check` for this
list is `true`, the conjecture holds for all pairs of trees that are composed of at most `m` common rooted subtrees
(`PhyloTree.totalScore_lt_of_check`).
-/

@[expose] public section

universe u

namespace Parsimony

/-- Equal up to exchanging left and right. -/
def RTree.same : RTree ℕ → RTree ℕ → Bool
  | .leaf a, .leaf b => Nat.beq a b
  | .node a b, .node c d => (a.same c && b.same d) || (a.same d && b.same c)
  | _, _ => false

theorem RTree.equiv_of_same : ∀ e e' : RTree ℕ, e.same e' = true → e.Equiv e'
  | .leaf a, .leaf b, h => by obtain rfl := Nat.eq_of_beq_eq_true h; exact fun σ => ⟨rfl, rfl⟩
  | .node a b, .node c d, h => by
    rw [same, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (equiv_of_same a c h1).node (equiv_of_same b d h2)
    · exact ((equiv_of_same a d h1).node (equiv_of_same b c h2)).trans (Equiv.swap d c)
  | .leaf _, .node _ _, h => absurd h (by simp [same])
  | .node _ _, .leaf _, h => absurd h (by simp [same])

/-- All pairs of different trees with the leaves `0, …, m - 1`, where the first one runs through all shapes. Both are
given by what hangs from the leaf 0. -/
def pairs (m : ℕ) : List (RTree ℕ × RTree ℕ) :=
  (firstTrees m).flatMap fun a => ((RTree.allTrees m (List.range' 1 (m - 1))).filter fun b => !a.same b).map (a, ·)

namespace PhyloTree

variable {X₀ : Type u} [Fintype X₀]

theorem exists_partialScore_ne {T S : PhyloTree X₀} (h : ¬ T.Same S) (hX : 2 ≤ Fintype.card X₀) :
    ∃ σ, T.partialScore σ ≠ S.partialScore σ := by
  obtain ⟨f, h1, h2⟩ := exists_score_one_two_le hX h
  exact ⟨fun x => some (f x), by rw [partialScore_some, partialScore_some]; omega⟩

/-- One evaluation of the checker proves the conjecture for all trees `S` that are composed of the same `m` rooted
subtrees as `T` in a different way. -/
theorem totalScore_lt_of_check {m w n D d : ℕ} {c : Cert} (hm : 3 ≤ m) (hc : check w n D m d (pairs m) c = true)
    {T S : PhyloTree X₀} {k : ℕ} (hk : 1 ≤ k) (hn : 3 * k + 3 ≤ Fintype.card X₀) (hmX : m ≤ Fintype.card X₀)
    (hne : ¬ T.Same S) (h : T.ComposedOf S m) : T.totalScore (T.alignment k) < S.totalScore (T.alignment k) := by
  classical
  obtain ⟨n', hn'⟩ := Nat.exists_eq_add_of_le' hmX
  obtain ⟨Y, _, _, T', S', t, h1, ⟨σ, h2⟩, h3, h4⟩ := h.exists_small n' T S (fun _ => 0) hn'
    (exists_partialScore_ne hne (by omega))
  obtain ⟨ν, a, ha, b, hb, hab⟩ := exists_codes hm T' S' h1
  have hs : a.same b = false := by
    by_contra hs
    have h5 := RTree.equiv_of_same a b (by simpa using hs)
    set τ : ℕ → Option Bool := fun i => if hi : i < m then σ (ν ⟨i, hi⟩) else none with hτ
    obtain ⟨h6, h7⟩ := hab τ σ fun i => by simp [hτ]
    exact h2 (by rw [h6, h7, h5.cost])
  have hp : (a, b) ∈ pairs m :=
    List.mem_flatMap.2 ⟨a, ha, List.mem_map.2 ⟨b, List.mem_filter.2 ⟨hb, by simp [hs]⟩, rfl⟩⟩
  have h8 := (pos_excess ν hab (claim_of_check hc _ hp) t (k := k) (by rw [h3]; simpa using hn)).2 hk
  rw [← h4, coeff_excess_zero] at h8
  omega

end PhyloTree

end Parsimony
