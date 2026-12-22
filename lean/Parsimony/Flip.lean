module

public import Parsimony.Partial
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

/-!
# Flipping the state of one leaf

`flip f i` changes the state of the leaf `i` only. The score changes by at most 1. `up`, `down` and `same`
count the leaves whose flip changes the score by `+1`, `-1` and `0`.

* `down_le`, `card_add_down_le`: `d ≤ 2v` and `n + d ≤ u + 4v`, for every tree with at least two leaves.
  These two bounds are Lemma 1 of The-Anh Vu-Le, *Global parsimony on exact score layers by leaf flips*,
  https://github.com/vltanh/phylogenetics-open-questions, commit a657f5f. The proof here is our own.
* `down_flip_add_card_le`: if the flip of `i` raises the score, then `d(flip f i) + n ≤ u(f) + 4v(f) + 2`.

All of them come from one induction over cherries, `sum_message_le`, with a finite table for each bound.
-/

@[expose] public section

namespace Parsimony

/-- Change the state of the leaf `i`. -/
def flip {X : Type*} [DecidableEq X] (f : Character X) (i : X) : Character X :=
  Function.update f i (!f i)

section Flip

variable {X : Type*} [DecidableEq X] (f : Character X) (i : X)

@[simp] theorem flip_self : flip f i i = !f i := by simp [flip]

theorem flip_of_ne {j : X} (h : j ≠ i) : flip f i j = f j := by simp [flip, h]

/-- Flipping twice changes nothing. -/
@[simp] theorem flip_flip : flip (flip f i) i = f := by simp [flip]

theorem flip_involutive : Function.Involutive fun f : Character X => flip f i := fun f => flip_flip f i

theorem flip_ne : flip f i ≠ f := fun h => by simpa using congrFun h i

/-- Flips at different leaves lead to different characters. -/
theorem flip_injective : Function.Injective (flip f) := fun i j h => by
  by_contra hne
  have := congrFun h i
  simp [flip_of_ne f j hne] at this

end Flip

namespace PhyloTree

section Table

variable {X : Type*}

/-- **Induction over cherries.** Let `k` be a table and `c` a number such that joining two subtrees never
raises `Σ k - c * cost` (`hk`). Give the leaf `i` the state `p` in one character and `q` in another, all
other states being equal. Then the sum of `k (message for p) (message for q) (own state)` over all leaves
except `i` is at most `c` times the cost of the rest, plus one entry of the table. -/
theorem sum_message_le (c : ℤ) (k : Option Bool → Option Bool → Option Bool → ℤ)
    (hk : ∀ p q r s, k (join p s) (join q s) r + k (join p r) (join q r) s ≤
      c * clash r s + k p q (join r s)) (n : ℕ) :
    ∀ {X : Type*} [Fintype X] [DecidableEq X] (T : PhyloTree X), Fintype.card X = n + 2 →
      ∀ (f : X → Option Bool) (i : X) (p q : Option Bool),
        ∑ j ∈ Finset.univ.erase i, k (T.message (Function.update f i p) j)
          (T.message (Function.update f i q) j) (f j) ≤
        c * T.partialScore (Function.update f i none) + k p q (T.message f i) := by
  induction n with
  | zero =>
    intro X _ _ T hX f i p q
    have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    obtain ⟨j, hj⟩ := exists_ne i
    have hu : Finset.univ.erase i = {j} := by
      refine (Finset.eq_of_subset_of_card_le (by simpa using hj) ?_).symm
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hX]; simp
    rw [hu, Finset.sum_singleton, message_of_card_eq_two hX hj, message_of_card_eq_two hX hj,
      message_of_card_eq_two hX hj.symm, partialScore_of_card_eq_two hX hj, Function.update_self,
      Function.update_self, Function.update_self]
    simp
  | succ n ih =>
    intro X _ _ T hX f i p q
    obtain ⟨x, y, v, h⟩ := T.exists_isCherry (by omega)
    -- The case that `i` is the leaf `x` of the cherry.
    have key : ∀ {x y : X} {v : T.V}, T.IsCherry x y v →
        ∑ j ∈ Finset.univ.erase x, k (T.message (Function.update f x p) j)
          (T.message (Function.update f x q) j) (f j) ≤
        c * T.partialScore (Function.update f x none) + k p q (T.message f x) := by
      intro x y v h
      have hcard := card_ne_add_one y
      have := ih (contract h) (by omega) (joinAt f x y) ⟨x, h.ne⟩ (join p (f y)) (join q (f y))
      set r := (contract h).message (joinAt f x y) ⟨x, h.ne⟩ with hr
      have hs : ∑ j ∈ Finset.univ.erase x, k (T.message (Function.update f x p) j)
          (T.message (Function.update f x q) j) (f j) =
          k (join r p) (join r q) (f y) +
          ∑ j ∈ Finset.univ.erase (⟨x, h.ne⟩ : {z : X // z ≠ y}),
            k ((contract h).message (Function.update (joinAt f x y) ⟨x, h.ne⟩ (join p (f y))) j)
              ((contract h).message (Function.update (joinAt f x y) ⟨x, h.ne⟩ (join q (f y))) j)
              (joinAt f x y j) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨h.ne.symm, Finset.mem_univ y⟩)]
        congr 1
        · rw [message_right h, message_right h, joinAt_update_left h.ne, joinAt_update_left h.ne,
            message_update_self, message_update_self, Function.update_self, Function.update_self]
        · refine Finset.sum_bij' (fun j hj => ⟨j, (Finset.mem_erase.1 hj).1⟩) (fun j _ => j.1) ?_ ?_ ?_ ?_ ?_
          · intro j hj; simpa [Subtype.ext_iff] using (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
          · intro j hj; simpa [Subtype.ext_iff, j.2] using hj
          · intro j hj; rfl
          · intro j hj; rfl
          · intro j hj
            have hjy := (Finset.mem_erase.1 hj).1
            have hjx := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
            rw [message_contract h _ hjx hjy, message_contract h _ hjx hjy, joinAt_update_left h.ne,
              joinAt_update_left h.ne]
            simp [joinAt, hjx]
      have hT := hk p q r (f y)
      rw [hs, message_left h, ← hr, partialScore_contract h, joinAt_update_left h.ne,
        Function.update_self, Function.update_of_ne h.ne.symm, partialScore_update, ← hr]
      rw [clash_comm none, clash_none_right, show join none (f y) = f y from rfl]
      rw [join_comm r p, join_comm r q]
      push_cast
      linarith
    by_cases hix : i = x
    · subst hix; exact key h
    by_cases hiy : i = y
    · subst hiy; exact key h.symm
    have hcard := card_ne_add_one y
    have := ih (contract h) (by omega) (joinAt f x y) ⟨i, hiy⟩ p q
    set F := joinAt f x y with hF
    set g := fun j => k ((contract h).message (Function.update F ⟨i, hiy⟩ p) j)
      ((contract h).message (Function.update F ⟨i, hiy⟩ q) j) (F j) with hg
    have hFx : F ⟨x, h.ne⟩ = join (f x) (f y) := by simp [hF, joinAt]
    set m := (contract h).message (Function.update F ⟨i, hiy⟩ p) ⟨x, h.ne⟩ with hm
    set m' := (contract h).message (Function.update F ⟨i, hiy⟩ q) ⟨x, h.ne⟩ with hm'
    have hs : ∑ j ∈ Finset.univ.erase i, k (T.message (Function.update f i p) j)
          (T.message (Function.update f i q) j) (f j) + k m m' (join (f x) (f y)) =
        k (join m (f y)) (join m' (f y)) (f x) + k (join m (f x)) (join m' (f x)) (f y) +
          ∑ j ∈ Finset.univ.erase (⟨i, hiy⟩ : {z : X // z ≠ y}), g j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨Ne.symm hix, Finset.mem_univ x⟩),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨h.ne.symm,
          Finset.mem_erase.2 ⟨Ne.symm hiy, Finset.mem_univ y⟩⟩),
        ← Finset.add_sum_erase _ g (Finset.mem_erase.2 ⟨fun e => hix (congrArg Subtype.val e).symm,
          Finset.mem_univ (⟨x, h.ne⟩ : {z : X // z ≠ y})⟩)]
      have e1 : g ⟨x, h.ne⟩ = k m m' (join (f x) (f y)) := by rw [hg, ← hFx]
      have e2 : ∑ j ∈ ((Finset.univ.erase i).erase x).erase y, k (T.message (Function.update f i p) j)
          (T.message (Function.update f i q) j) (f j) =
          ∑ j ∈ (Finset.univ.erase (⟨i, hiy⟩ : {z : X // z ≠ y})).erase ⟨x, h.ne⟩, g j := by
        refine Finset.sum_bij' (fun j hj => ⟨j, (Finset.mem_erase.1 hj).1⟩) (fun j _ => j.1) ?_ ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
          simp [Subtype.ext_iff, hj.2.1, hj.2.2]
        · intro j hj; simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Subtype.ext_iff] at hj
          simp [hj.1, hj.2, j.2]
        · intro j hj; rfl
        · intro j hj; rfl
        · intro j hj
          have hjy := (Finset.mem_erase.1 hj).1
          have hjx := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
          rw [message_contract h _ hjx hjy, message_contract h _ hjx hjy, joinAt_update_of_ne f hix hiy,
            joinAt_update_of_ne f hix hiy]
          simp [hg, hF, joinAt, hjx]
      rw [e1, e2, message_left h, message_left h, message_right h, message_right h,
        joinAt_update_of_ne f hix hiy, joinAt_update_of_ne f hix hiy, ← hF, ← hm, ← hm',
        Function.update_of_ne (Ne.symm hix), Function.update_of_ne (Ne.symm hiy),
        Function.update_of_ne (Ne.symm hix), Function.update_of_ne (Ne.symm hiy)]
      ring
    have hT := hk m m' (f x) (f y)
    rw [partialScore_contract h, joinAt_update_of_ne f hix hiy, Function.update_of_ne (Ne.symm hix),
      Function.update_of_ne (Ne.symm hiy), message_contract h f hix hiy, ← hF]
    push_cast
    linarith

end Table

/-! ### The two tables -/

/-- The table for the flip lemma. The first entry is the message in the character before the flip, the
second the message after it, the third the state. With two equal messages it gives `n + d ≤ u + 4v`. -/
def table : Option Bool → Option Bool → Option Bool → ℤ
  | some a, some b, some r => if a = b then (if r = a then 0 else 2) else if r = a then 1 else 2
  | some a, some b, none => if a = b then -1 else 0
  | some a, none, some r => if r = a then 0 else 2
  | none, some b, some r => if r = b then 1 else 2
  | none, none, some _ => 1
  | _, _, none => 0

theorem table_join : ∀ p q r s, table (join p s) (join q s) r + table (join p r) (join q r) s ≤
    4 * clash r s + table p q (join r s) := by decide

/-- A leaf that does not receive its own state before, and one that receives the other state after. -/
theorem le_table : ∀ (p q : Option Bool) (r : Bool),
    (if p = some r then 0 else 1) + (if q = some !r then 1 else 0) ≤ table p q (some r) := by decide

/-- The table for `d ≤ 2v`; it uses only the first message. -/
def table' : Option Bool → Option Bool → Option Bool → ℤ
  | some a, _, some r => if r = a then 0 else 1
  | some _, _, none => -1
  | none, _, _ => 0

theorem table'_join : ∀ p q r s, table' (join p s) (join q s) r + table' (join p r) (join q r) s ≤
    2 * clash r s + table' p q (join r s) := by decide

theorem le_table' : ∀ (p q : Option Bool) (r : Bool),
    (if p = some !r then 1 else 0) ≤ table' p q (some r) := by decide

section Count

variable {X : Type*} [DecidableEq X] (T : PhyloTree X) (f : Character X) (i : X)

/-- A character with two states, read as a partial character. -/
abbrev full (f : Character X) : X → Option Bool := fun x => some (f x)

omit [DecidableEq X] in
theorem update_full [DecidableEq X] (b : Bool) :
    Function.update (full f) i (some b) = full (Function.update f i b) := by
  ext1 x; by_cases h : x = i
  · subst h; simp [full]
  · simp [full, h]

theorem score_eq_rest : T.score f =
    T.partialScore (Function.update (full f) i none) + clash (T.message (full f) i) (some (f i)) := by
  rw [← partialScore_update, update_full, Function.update_eq_self]; exact (T.partialScore_some f).symm

theorem score_flip_eq_rest : T.score (flip f i) =
    T.partialScore (Function.update (full f) i none) + clash (T.message (full f) i) (some !f i) := by
  rw [← partialScore_update, update_full]; exact (T.partialScore_some _).symm

/-- A flip raises the score exactly if the leaf receives its own state. -/
theorem score_flip_eq_add_one_iff :
    T.score (flip f i) = T.score f + 1 ↔ T.message (full f) i = some (f i) := by
  have : ∀ (m : Option Bool) (b : Bool), clash m (some !b) = clash m (some b) + 1 ↔ m = some b := by decide
  rw [← this, score_eq_rest T f i, score_flip_eq_rest]; omega

/-- A flip lowers the score exactly if the leaf receives the other state. -/
theorem score_flip_add_one_eq_iff :
    T.score (flip f i) + 1 = T.score f ↔ T.message (full f) i = some !f i := by
  have : ∀ (m : Option Bool) (b : Bool), clash m (some !b) + 1 = clash m (some b) ↔ m = some !b := by decide
  rw [← this, score_eq_rest T f i, score_flip_eq_rest]; omega

/-- **A flip changes the score by at most 1**, upwards … -/
theorem score_flip_le : T.score (flip f i) ≤ T.score f + 1 := by
  have : ∀ (m : Option Bool) (b : Bool), clash m (some !b) ≤ clash m (some b) + 1 := by decide
  have := this (T.message (full f) i) (f i)
  rw [score_eq_rest T f i, score_flip_eq_rest]; omega

/-- … and downwards. -/
theorem score_le_score_flip : T.score f ≤ T.score (flip f i) + 1 := by
  simpa using T.score_flip_le (flip f i) i

variable [Fintype X]

/-- `u(f)`: how many leaves raise the score by 1 when they are flipped. -/
noncomputable def up : ℕ := (Finset.univ.filter fun i => T.score (flip f i) = T.score f + 1).card

/-- `d(f)`: how many leaves lower the score by 1 when they are flipped. -/
noncomputable def down : ℕ := (Finset.univ.filter fun i => T.score (flip f i) + 1 = T.score f).card

/-- `z(f)`: how many leaves keep the score when they are flipped. -/
noncomputable def same : ℕ := (Finset.univ.filter fun i => T.score (flip f i) = T.score f).card

/-- `u + d + z = n`. -/
theorem up_add_down_add_same : T.up f + T.down f + T.same f = Fintype.card X := by
  rw [up, down, same, Finset.card_filter, Finset.card_filter, Finset.card_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.card_univ, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := T.score_flip_le f i
  have h2 := T.score_le_score_flip f i
  split_ifs <;> omega

theorem card_sub_up : (Fintype.card X : ℤ) - T.up f =
    ∑ i, if T.message (full f) i = some (f i) then 0 else 1 := by
  have h : ∀ i, (if T.message (full f) i = some (f i) then (0 : ℤ) else 1) =
      1 - if T.score (flip f i) = T.score f + 1 then 1 else 0 := fun i => by
    simp only [score_flip_eq_add_one_iff]; split_ifs <;> rfl
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_sub_distrib, up, Finset.card_filter]
  simp

theorem down_eq_sum : (T.down f : ℤ) =
    ∑ i, if T.message (full f) i = some !f i then 1 else 0 := by
  rw [down, Finset.card_filter]
  push_cast
  simp only [score_flip_add_one_eq_iff]

variable {T f i}

omit [DecidableEq X] in
/-- A tree on which some character needs a change has at least two leaves. -/
theorem two_le_card_of_ne {x y : X} (h : f x ≠ f y) : 2 ≤ Fintype.card X :=
  Fintype.one_lt_card_iff.2 ⟨x, y, fun e => h (congrArg f e)⟩

/-- `d(f) ≤ 2 v(f)`. It also holds for constant characters, if there are at least two leaves. -/
theorem down_le (hX : 2 ≤ Fintype.card X) : T.down f ≤ 2 * T.score f := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hX
  have : Nonempty X := Fintype.card_pos_iff.1 (by omega)
  let i := Classical.arbitrary X
  have h := sum_message_le 2 table' table'_join n T hn (full f) i (full f i) (full f i)
  rw [Function.update_eq_self] at h
  have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ.erase i) =>
    le_table' (T.message (full f) j) (T.message (full f) j) (f j)
  have h2 := T.down_eq_sum f
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h2
  have h3 := T.score_eq_rest f i
  have h4 : ∀ (m : Option Bool) (b : Bool), (if m = some !b then 1 else 0) + table' (some b) (some b) m ≤
      2 * clash m (some b) := by decide
  have h4 := h4 (T.message (full f) i) (f i)
  zify at h3 ⊢
  linarith

/-- `n + d(f) ≤ u(f) + 4 v(f)`, that is `u - d ≥ n - 4v`. It also holds for constant characters, if there
are at least two leaves. -/
theorem card_add_down_le (hX : 2 ≤ Fintype.card X) :
    Fintype.card X + T.down f ≤ T.up f + 4 * T.score f := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hX
  have : Nonempty X := Fintype.card_pos_iff.1 (by omega)
  let i := Classical.arbitrary X
  have h := sum_message_le 4 table table_join n T hn (full f) i (full f i) (full f i)
  rw [Function.update_eq_self] at h
  have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ.erase i) =>
    le_table (T.message (full f) j) (T.message (full f) j) (f j)
  rw [Finset.sum_add_distrib] at h1
  have h2 := T.down_eq_sum f
  have h2' := T.card_sub_up f
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h2 h2'
  have h3 := T.score_eq_rest f i
  have h4 : ∀ (m : Option Bool) (b : Bool), (if m = some b then 0 else 1) + (if m = some !b then 1 else 0) +
      table (some b) (some b) m ≤ 4 * clash m (some b) := by decide
  have h4 := h4 (T.message (full f) i) (f i)
  zify at h3 ⊢
  linarith

/-- **Flip lemma.** If flipping the leaf `i` raises the score of `f` by 1, then
`d(flip f i) + n ≤ u(f) + 4 v(f) + 2`. -/
theorem down_flip_add_card_le (hi : T.score (flip f i) = T.score f + 1) :
    T.down (flip f i) + Fintype.card X ≤ T.up f + 4 * T.score f + 2 := by
  have hX : 2 ≤ Fintype.card X := by
    by_contra hX
    have : Subsingleton X := Fintype.card_le_one_iff_subsingleton.1 (by omega)
    have := (score_eq_zero_iff (T := T) (f := flip f i)).2 fun x y => congrArg _ (Subsingleton.elim x y)
    omega
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hX
  have hm := (T.score_flip_eq_add_one_iff f i).1 hi
  have h := sum_message_le 4 table table_join n T hn (full f) i (some (f i)) (some !f i)
  have e1 : Function.update (full f) i (some (f i)) = full f := Function.update_eq_self i (full f)
  have e2 : Function.update (full f) i (some !f i) = full (flip f i) := update_full f i _
  rw [e1, e2, hm] at h
  have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ.erase i) =>
    le_table (T.message (full f) j) (T.message (full (flip f i)) j) (f j)
  rw [Finset.sum_add_distrib] at h1
  have h2 := T.down_eq_sum (flip f i)
  have h2' := T.card_sub_up f
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h2 h2'
  rw [Finset.sum_congr rfl fun j hj => by rw [flip_of_ne f i (Finset.ne_of_mem_erase hj)]] at h2
  have h3 := T.score_eq_rest f i
  rw [hm] at h2' h3
  have h4 : ∀ b : Bool, table (some b) (some !b) (some b) = 1 ∧ clash (some b) (some b) = 0 := by decide
  rw [(h4 _).1] at h
  rw [(h4 _).2] at h3
  have h5 : (if T.message (full (flip f i)) i = some !flip f i i then (1 : ℤ) else 0) ≤ 1 := by
    split_ifs <;> decide
  rw [ite_eq_left rfl] at h2'
  zify at h3 ⊢
  linarith

end Count

end PhyloTree

end Parsimony
