module

public import Parsimony.Counting

/-!
# The hypotheses of the counting argument can be met

Two caterpillar trees with 8 leaves, scored by Fitch's rule: leaves are attached one after the other, once in the
order 0, 1, 2, 3, …, 7 and once in the order 0, 2, 1, 3, …, 7. The kernel checks all 256 characters. This shows
that `TwoScores` is satisfiable with `k = 1` and `n = 8 = 5k + 3`. The scores here are computed by a small
program; that they agree with `PhyloTree.score` is not claimed.
-/

@[expose] public section

namespace Parsimony.CountingExample

/-- One step of Fitch's rule: the changes so far and the state sent on (`none`: both states are optimal). -/
def attach (p : ℕ × Option Bool) (c : Bool) : ℕ × Option Bool :=
  match p.2 with
  | none => (p.1, some c)
  | some b => if b = c then (p.1, some c) else (p.1 + 1, none)

/-- The score of a caterpillar tree with the given order of leaves. Characters are numbers below 256, leaf `i`
has the state given by bit `i`. -/
def caterpillar (order : List ℕ) (x : Fin 256) : ℕ :=
  (order.foldl (fun p i => attach p (x.val.testBit i)) (0, none)).1

def recolour (i : Fin 8) (x : Fin 256) : Fin 256 := ⟨(x.val ^^^ 2 ^ i.val) % 256, Nat.mod_lt _ (by decide)⟩

def first : Fin 256 → ℕ := caterpillar [0, 1, 2, 3, 4, 5, 6, 7]

def second : Fin 256 → ℕ := caterpillar [0, 2, 1, 3, 4, 5, 6, 7]

def IsConst (x : Fin 256) : Prop := x = 0 ∨ x = 255

instance : DecidablePred IsConst := fun x => inferInstanceAs (Decidable (x = 0 ∨ x = 255))

theorem flipScore_first : FlipScore recolour IsConst first where
  flip_le := by decide +kernel
  eq_zero_iff := by decide +kernel
  down_le := by decide +kernel
  card_add_down_le := by decide +kernel
  down_flip_le := by decide +kernel

theorem flipScore_second : FlipScore recolour IsConst second where
  flip_le := by decide +kernel
  eq_zero_iff := by decide +kernel
  down_le := by decide +kernel
  card_add_down_le := by decide +kernel
  down_flip_le := by decide +kernel

theorem twoScores : TwoScores recolour IsConst first second where
  flip_flip := by decide +kernel
  left := flipScore_first
  right := flipScore_second
  card_eq := fun m => by
    have h1 : ∀ m < 8, Finset.card {x | first x = m} = Finset.card {x | second x = m} := by decide +kernel
    have h2 : ∀ x, first x < 8 ∧ second x < 8 := by decide +kernel
    rcases lt_or_ge m 8 with h | h
    · exact h1 m h
    · rw [Finset.card_eq_zero.2, Finset.card_eq_zero.2] <;>
        refine Finset.filter_eq_empty_iff.2 fun x _ => ?_ <;> have := h2 x <;> omega
  exists_split := by decide +kernel

/-- The theorem applies to this example with `k = 1`. -/
example : ∑ x with first x = 1, first x < ∑ x with first x = 1, second x :=
  twoScores.sum_lt_sum le_rfl (by decide)

end Parsimony.CountingExample
