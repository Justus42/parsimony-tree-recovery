module

public import Parsimony.Balance

/-!
# Checking a table

A `Table` holds the numbers of the balance lemma for small `r` and `e`; the last row and the last column
stand for all larger values. `Table.okAt k` tests the conditions for one `k`, `Table.okFrom k` for all numbers
from `k` on. Both are computations with integers that the kernel carries out. This file proves that a
passed test gives `Valid`; the tables themselves are in `Parsimony/Tables.lean`.

Paper proof: `schranke-5k/BEWEIS.md`, section 6. Instead of Bernstein coefficients in `1/k` on `[0, 1/K]` we use
the coefficients in `k - K`. They have the same signs.
-/

@[expose] public section

namespace Parsimony

/-- Charge `l + a·Δt + b·Δs` and amount `f` for one pair of scores, all multiplied by `scale` (the charge
also by `k`). -/
structure Entry where
  l : ℤ
  a : ℤ
  b : ℤ
  f : ℤ

/-- A table for the balance lemma. `low = false` is the region for (U), `low = true` the one for (L). -/
structure Table where
  low : Bool
  /-- Common denominator of the entries. -/
  scale : ℤ
  /-- The factor `D` of (U), multiplied by `scale`. Not used for (L). -/
  factor : ℤ
  lastRow : ℕ
  lastCol : ℕ
  /-- The largest `r` that is tested. -/
  window : ℕ
  rows : List (List Entry)

namespace Table

variable (T : Table)

def entry (r e : ℕ) : Entry :=
  (T.rows.getD (min r T.lastRow) []).getD (min e T.lastCol) ⟨0, 0, 0, 0⟩

def shift : ℕ := if T.low then 1 else 0

/-- Capacities: `s - k` for `t = k` and `-D` for `t < k` in (U); in (L), with the trees exchanged, `-(k - 1 - t)`
for `s = k` and 1 for `s > k`. -/
def cap (r e : ℕ) : ℤ :=
  if T.low then (if e = 0 then -(T.scale * r) else T.scale)
  else (if r = 0 then T.scale * e else -T.factor)

/-- A bound for what the possible senders send. -/
def inflow (r : ℕ) : ℕ → ℤ
  | 0 => 0
  | e + 1 => max (T.entry (r - 1) e).f (max (T.entry r e).f (T.entry (r + 1) e).f)

/-- The charges there and back, for a step that lowers `r` by `dr` and raises `e` by `de`. -/
def thereAndBack (p q : Entry) (dr de : ℤ) : ℤ :=
  p.l + q.l + (p.a - q.a) * dr + (p.b - q.b) * de

/-- (B) for `n = 5k + 3` without the arriving amount is `k * slope + const`. -/
def slope (r e : ℕ) : ℤ :=
  T.cap r e + (T.entry r e).f + 5 * (T.entry r e).l + (T.entry r e).a + (T.entry r e).b

def const (r e : ℕ) : ℤ :=
  3 * (T.entry r e).l + (T.entry r e).a * (3 + 4 * T.shift + 4 * r) + (T.entry r e).b * (3 - 4 * e)

def colOK (r e : ℕ) : Bool :=
  decide (0 ≤ (T.entry r e).a) && decide (0 ≤ (T.entry r e).b) && decide (0 ≤ (T.entry r e).f) &&
  decide (0 ≤ (T.entry r e).l + (T.entry r e).a + (T.entry r e).b) &&
  decide (thereAndBack (T.entry r e) (T.entry r e) 0 0 ≤ 0) &&
  decide (thereAndBack (T.entry r e) (T.entry r (e + 1)) 0 1 ≤ 0) &&
  (decide (r ≠ 0) || decide ((T.entry r e).l + (T.entry r e).a + (T.entry r e).b ≤ 0)) &&
  (decide (e ≠ 0) || decide ((T.entry r e).l + (T.entry r e).a - (T.entry r e).b ≤ 0)) &&
  (decide (e ≤ T.lastCol) || (decide ((T.entry r e).b = 0) && decide ((T.entry r e).f = 0)))

def rowOK (r e : ℕ) : Bool :=
  decide (thereAndBack (T.entry r e) (T.entry (r + 1) e) (-1) 0 ≤ 0) &&
  decide (thereAndBack (T.entry r e) (T.entry (r + 1) (e + 1)) (-1) 1 ≤ 0) &&
  decide (thereAndBack (T.entry r (e + 1)) (T.entry (r + 1) e) (-1) (-1) ≤ 0)

def flowOK (k r e : ℕ) : Bool :=
  decide ((T.entry r e).f ≤ 0) || (decide (1 ≤ r) && decide (4 * e ≤ k + 1))

def balanceAt (k r e : ℕ) : Bool :=
  if T.inflow r e = 0 then decide (0 ≤ k * T.slope r e + T.const r e)
  else decide (T.inflow r e * k * (2 * k + 2 * e) ≤ (k * T.slope r e + T.const r e) * (3 * k + 5 - 2 * e))

def balanceFrom (k r e : ℕ) : Bool :=
  if T.inflow r e = 0 then decide (0 ≤ T.slope r e) && decide (0 ≤ k * T.slope r e + T.const r e)
  else
    decide (0 ≤ 3 * T.slope r e - 2 * T.inflow r e) &&
    decide (0 ≤ 2 * k * (3 * T.slope r e - 2 * T.inflow r e) +
      (T.slope r e * (5 - 2 * e) + 3 * T.const r e - 2 * T.inflow r e * e)) &&
    decide (T.inflow r e * k * (2 * k + 2 * e) ≤ (k * T.slope r e + T.const r e) * (3 * k + 5 - 2 * e))

def okWith (balance : ℕ → ℕ → Bool) (k : ℕ) : Bool :=
  decide (0 ≤ T.scale) && decide (T.lastRow ≤ T.window) &&
  (List.range (T.window + 1)).all fun r => (List.range (T.lastCol + 2)).all fun e =>
    T.colOK r e && (decide (r = T.window) || T.rowOK r e) && T.flowOK k r e && balance r e

/-- The test for one `k`: every row that occurs is tested. -/
def okAt (k : ℕ) : Bool := decide (T.window + T.shift + 1 = k) && T.okWith (T.balanceAt k) k

/-- The test for all numbers from `k` on. -/
def okFrom (k : ℕ) : Bool :=
  !T.low && decide (T.window = T.lastRow + 2) && T.okWith (T.balanceFrom k) k

/-- The numbers of the table satisfy the conditions of the balance lemma for `k`. -/
def ValidAt (k : ℕ) : Prop :=
  Valid k T.shift (fun r e => (T.entry r e).l) (fun r e => (T.entry r e).a) (fun r e => (T.entry r e).b)
    (fun r e => (T.entry r e).f) T.inflow T.cap

variable {T}

theorem entry_col {r e : ℕ} (h : T.lastCol ≤ e) : T.entry r e = T.entry r T.lastCol := by
  simp [entry, h]

theorem entry_row {r e : ℕ} (h : T.lastRow ≤ r) : T.entry r e = T.entry T.lastRow e := by
  simp [entry, h]

theorem colOK_all {balance : ℕ → ℕ → Bool} {k : ℕ} (h : T.okWith balance k = true) (r e : ℕ) :
    T.colOK r e = true := by
  simp only [okWith, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨-, hR⟩, h⟩ := h
  have h1 : ∀ r ≤ T.window, T.colOK r e = true := by
    intro r hr
    rcases le_total e (T.lastCol + 1) with he | he
    · exact (h r (by omega) e (by omega)).1.1.1
    · have := (h r (by omega) (T.lastCol + 1) (by omega)).1.1.1
      simp only [colOK, entry_col (show T.lastCol ≤ e by omega), entry_col (show T.lastCol ≤ e + 1 by omega),
        entry_col (show T.lastCol ≤ T.lastCol + 1 by omega), show ¬ e ≤ T.lastCol by omega,
        entry_col (show T.lastCol ≤ T.lastCol + 1 + 1 by omega)] at this ⊢
      have h0 : e ≠ 0 := by omega
      simpa [h0] using this
  rcases le_total r T.window with hr | hr
  · exact h1 r hr
  · rcases hr.eq_or_lt with rfl | hr'
    · exact h1 _ le_rfl
    have := h1 T.window le_rfl
    simp only [colOK, entry_row (show T.lastRow ≤ r by omega), entry_row hR] at this ⊢
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this ⊢
    have h0 : r ≠ 0 := by omega
    tauto

theorem flowOK_all {balance : ℕ → ℕ → Bool} {k : ℕ} (h : T.okWith balance k = true) {r e : ℕ}
    (hf : 0 < (T.entry r e).f) : 1 ≤ r ∧ 4 * e ≤ k + 1 := by
  have hc := colOK_all h r e
  simp only [colOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
  have he : e ≤ T.lastCol := by
    rcases hc.2 with h1 | h1
    · exact h1
    · omega
  simp only [okWith, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨-, hR⟩, h⟩ := h
  rcases le_total r T.window with hr | hr
  · have := (h r (by omega) e (by omega)).1.2
    simp only [flowOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.resolve_left (by omega)
  · have := (h T.window (by omega) e (by omega)).1.2
    rw [entry_row (show T.lastRow ≤ r by omega)] at hf
    simp only [flowOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, entry_row hR] at this
    have := this.resolve_left (by omega)
    omega

/-- The conditions that do not depend on the row number, and the ones that do, give `Valid`. -/
theorem validAt_of {balance : ℕ → ℕ → Bool} {K k : ℕ} (h : T.okWith balance K = true) (hK : K ≤ k)
    (hrow : ∀ r e, r + 1 + T.shift + 1 ≤ k → T.rowOK r e = true)
    (hbal : ∀ r e, r + T.shift + 1 ≤ k → (0 < T.inflow r e → 4 * e ≤ k + 5) →
      (T.inflow r e = 0 → 0 ≤ k * T.slope r e + T.const r e) ∧
      (0 < T.inflow r e → T.inflow r e * k * (2 * k + 2 * e) ≤
        (k * T.slope r e + T.const r e) * (3 * k + 5 - 2 * e))) : T.ValidAt k := by
  have hcol := colOK_all h
  simp only [colOK, rowOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcol hrow
  simp only [thereAndBack] at hcol hrow
  have hflow : ∀ r e, 0 < (T.entry r e).f → 1 ≤ r ∧ 4 * e ≤ k + 1 := fun r e hf => by
    have := flowOK_all h hf
    omega
  have hinflow : ∀ r e, 0 < T.inflow r e → 4 * e ≤ k + 5 := by
    intro r e hm
    cases e with
    | zero => omega
    | succ e =>
      simp only [inflow, lt_max_iff] at hm
      rcases hm with hm | hm | hm <;> have := hflow _ _ hm <;> omega
  refine ⟨fun r e _ => ?_, fun r e _ => ?_, fun r e _ => ?_, fun r e _ => ?_, ?_, fun e _ => ?_, fun r _ => ?_,
    fun r e _ => hflow r e, ?_, ?_, fun r e _ => hinflow r e, ?_⟩
  · have := hcol r e; tauto
  · have := hcol r e; tauto
  · have := hcol r e; tauto
  · have := hcol r e; tauto
  · intro r r' e e' hr hr' h1 h2 h3 h4
    rcases (by omega : r' = r ∨ r' = r + 1 ∨ r = r' + 1) with rfl | rfl | rfl
    · rcases (by omega : e' = e ∨ e' = e + 1 ∨ e = e' + 1) with rfl | rfl | rfl
      · have := (hcol r' e').1.1.1.1.2; linarith
      · have := (hcol r' e).1.1.1.2; push_cast; linarith
      · have := (hcol r' e').1.1.1.2; push_cast; linarith
    · rcases (by omega : e' = e ∨ e' = e + 1 ∨ e = e' + 1) with rfl | rfl | rfl
      · have := (hrow r e' hr').1.1; push_cast; linarith
      · have := (hrow r e hr').1.2; push_cast; linarith
      · have := (hrow r e' hr').2; push_cast; linarith
    · rcases (by omega : e' = e ∨ e' = e + 1 ∨ e = e' + 1) with rfl | rfl | rfl
      · have := (hrow r' e' hr).1.1; push_cast; linarith
      · have := (hrow r' e hr).2; push_cast; linarith
      · have := (hrow r' e' hr).1.2; push_cast; linarith
  · exact (hcol 0 e).1.1.2.resolve_left (by simp)
  · exact (hcol r 0).1.2.resolve_left (by simp)
  · intro r e
    cases e with
    | zero => exact le_rfl
    | succ e => exact le_max_of_le_right (le_max_of_le_left (by have := hcol r e; tauto))
  · intro r r' e _ _ h1 h2
    simp only [inflow, le_max_iff]
    rcases (by omega : r' = r - 1 ∨ r' = r ∨ r' = r + 1) with rfl | rfl | rfl <;> simp
  · intro r e hr
    have := hbal r e hr (hinflow r e)
    have e1 : (k * T.cap r e + k * (T.entry r e).f + (T.entry r e).l * (5 * k + 3) +
        (T.entry r e).a * (k + 3 + 4 * T.shift + 4 * r) + (T.entry r e).b * (k + 3 - 4 * e) : ℤ) =
        k * T.slope r e + T.const r e := by rw [slope, const]; ring
    simp only [e1]
    exact this

/-- From the last column on nothing arrives, and the capacity does not fall. -/
theorem balance_col {balance : ℕ → ℕ → Bool} {K k r e : ℕ} (h : T.okWith balance K = true)
    (he : T.lastCol + 1 ≤ e) (hbal : T.inflow r (T.lastCol + 1) = 0 →
      0 ≤ k * T.slope r (T.lastCol + 1) + T.const r (T.lastCol + 1)) :
    T.inflow r e = 0 ∧ 0 ≤ k * T.slope r e + T.const r e := by
  have h0 : ∀ r e, T.lastCol ≤ e → (T.entry r e).b = 0 ∧ (T.entry r e).f = 0 := by
    intro r e he
    have := colOK_all h r (T.lastCol + 1)
    simp only [colOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
    rw [entry_col he, ← entry_col (T.lastCol.le_succ)]
    exact this.2.resolve_left (by omega)
  have hin : ∀ e, T.lastCol + 1 ≤ e → T.inflow r e = 0 := by
    intro e he
    obtain ⟨e, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
    simp [inflow, (h0 _ e (by omega)).2]
  refine ⟨hin e he, (hbal (hin _ le_rfl)).trans ?_⟩
  have hs : 0 ≤ T.scale := by
    simp only [okWith, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1
  have hcap : T.cap r (T.lastCol + 1) ≤ T.cap r e := by
    have he' : ((T.lastCol + 1 : ℕ) : ℤ) ≤ e := by exact_mod_cast he
    simp only [cap, show e ≠ 0 by omega, T.lastCol.succ_ne_zero, ite_false]
    split_ifs
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_left he' hs
    · exact le_rfl
  have h1 := mul_le_mul_of_nonneg_left hcap (Int.natCast_nonneg k)
  simp only [slope, const, entry_col (show T.lastCol ≤ e by omega),
    entry_col (show T.lastCol ≤ T.lastCol + 1 by omega), (h0 r T.lastCol le_rfl).1]
  linarith

theorem rowOK_col {r e : ℕ} (he : T.lastCol + 1 ≤ e) : T.rowOK r e = T.rowOK r (T.lastCol + 1) := by
  simp only [rowOK, entry_col (show T.lastCol ≤ e by omega), entry_col (show T.lastCol ≤ e + 1 by omega),
    entry_col (show T.lastCol ≤ T.lastCol + 1 by omega),
    entry_col (show T.lastCol ≤ T.lastCol + 1 + 1 by omega)]

/-- A passed test for one `k` gives the conditions of the balance lemma for this `k`. -/
theorem validAt_of_okAt {k : ℕ} (h : T.okAt k = true) : T.ValidAt k := by
  simp only [okAt, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hk, h⟩ := h
  have h' := h
  simp only [okWith, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h'
  have h' := h'.2
  refine validAt_of h le_rfl (fun r e hr => ?_) fun r e hr _ => ?_
  · rcases le_total e (T.lastCol + 1) with he | he
    · exact (h' r (by omega) e (by omega)).1.1.2.resolve_left (by omega)
    · rw [rowOK_col he]
      exact (h' r (by omega) _ (by omega)).1.1.2.resolve_left (by omega)
  · have key : ∀ e ≤ T.lastCol + 1, (T.inflow r e = 0 → 0 ≤ k * T.slope r e + T.const r e) ∧
        (0 < T.inflow r e → T.inflow r e * k * (2 * k + 2 * e) ≤
          (k * T.slope r e + T.const r e) * (3 * k + 5 - 2 * e)) := by
      intro e he
      have := (h' r (by omega) e (by omega)).2
      unfold balanceAt at this
      split_ifs at this with h0
      · exact ⟨fun _ => of_decide_eq_true this, fun h1 => absurd h0 h1.ne'⟩
      · exact ⟨fun h1 => absurd h1 h0, fun _ => of_decide_eq_true this⟩
    rcases le_total e (T.lastCol + 1) with he | he
    · exact key e he
    · have := balance_col h he (key _ le_rfl).1
      exact ⟨fun _ => this.2, fun h1 => absurd this.1 h1.ne'⟩

/-- A passed test from `K` on gives the conditions of the balance lemma for all `k ≥ K`. -/
theorem validAt_of_okFrom {K k : ℕ} (h : T.okFrom K = true) (hK : K ≤ k) : T.ValidAt k := by
  simp only [okFrom, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨hlow, hW⟩, h⟩ := h
  have h' := h
  simp only [okWith, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h'
  have h' := h'.2
  have hcast : (K : ℤ) ≤ k := by exact_mod_cast hK
  refine validAt_of h hK (fun r e _ => ?_) ?_
  · -- rows
    have key : ∀ r ≤ T.lastRow + 1, T.rowOK r e = true := by
      intro r hr
      rcases le_total e (T.lastCol + 1) with he | he
      · exact (h' r (by omega) e (by omega)).1.1.2.resolve_left (by omega)
      · rw [rowOK_col he]
        exact (h' r (by omega) _ (by omega)).1.1.2.resolve_left (by omega)
    rcases le_total r (T.lastRow + 1) with hr | hr
    · exact key r hr
    · have := key _ le_rfl
      simp only [rowOK, entry_row (show T.lastRow ≤ r by omega), entry_row (show T.lastRow ≤ r + 1 by omega),
        entry_row (show T.lastRow ≤ T.lastRow + 1 by omega),
        entry_row (show T.lastRow ≤ T.lastRow + 1 + 1 by omega)] at this ⊢
      exact this
  · -- the balance, first for the rows that are tested
    have key : ∀ r ≤ T.lastRow + 1, ∀ e ≤ T.lastCol + 1,
        (T.inflow r e = 0 → 0 ≤ k * T.slope r e + T.const r e) ∧
        (0 < T.inflow r e → T.inflow r e * k * (2 * k + 2 * e) ≤
          (k * T.slope r e + T.const r e) * (3 * k + 5 - 2 * e)) := by
      intro r hr e he
      have := (h' r (by omega) e (by omega)).2
      obtain ⟨j, hj⟩ : ∃ j : ℤ, (k : ℤ) = K + j := ⟨k - K, by ring⟩
      have hj0 : 0 ≤ j := by linarith
      unfold balanceFrom at this
      split_ifs at this with h0
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        refine ⟨fun _ => ?_, fun h1 => absurd h0 h1.ne'⟩
        have := mul_nonneg hj0 this.1
        rw [hj]; linarith
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        obtain ⟨⟨h2, h1⟩, h3⟩ := this
        refine ⟨fun h1 => absurd h1 h0, fun _ => ?_⟩
        have h4 := mul_nonneg (mul_nonneg hj0 hj0) h2
        have h5 := mul_nonneg hj0 h1
        rw [hj]; linarith
    have key' : ∀ r ≤ T.lastRow + 1, ∀ e, (T.inflow r e = 0 → 0 ≤ k * T.slope r e + T.const r e) ∧
        (0 < T.inflow r e → T.inflow r e * k * (2 * k + 2 * e) ≤
          (k * T.slope r e + T.const r e) * (3 * k + 5 - 2 * e)) := by
      intro r hr e
      rcases le_total e (T.lastCol + 1) with he | he
      · exact key r hr e he
      · have := balance_col h he (key r hr _ le_rfl).1
        exact ⟨fun _ => this.2, fun h1 => absurd this.1 h1.ne'⟩
    intro r e _ hflow
    rcases le_total r (T.lastRow + 1) with hr | hr
    · exact key' r hr e
    · -- for larger `r` only `a * r` changes
      have hin : T.inflow r e = T.inflow (T.lastRow + 1) e := by
        cases e with
        | zero => rfl
        | succ e =>
          simp only [inflow, entry_row (show T.lastRow ≤ r by omega), entry_row (show T.lastRow ≤ r + 1 by omega),
            entry_row (show T.lastRow ≤ r - 1 by omega), entry_row (show T.lastRow ≤ T.lastRow + 1 by omega),
            entry_row (show T.lastRow ≤ T.lastRow + 1 + 1 by omega),
            entry_row (show T.lastRow ≤ T.lastRow + 1 - 1 by omega)]
      have hslope : T.slope r e = T.slope (T.lastRow + 1) e := by
        simp only [slope, cap, hlow, entry_row (show T.lastRow ≤ r by omega),
          entry_row (show T.lastRow ≤ T.lastRow + 1 by omega), show r ≠ 0 by omega]
        simp
      have hconst : T.const (T.lastRow + 1) e ≤ T.const r e := by
        have ha : 0 ≤ (T.entry T.lastRow e).a := by
          have := colOK_all h T.lastRow e
          simp only [colOK, Bool.and_eq_true, decide_eq_true_eq] at this
          tauto
        have hr' : ((T.lastRow + 1 : ℕ) : ℤ) ≤ r := by exact_mod_cast hr
        have := mul_le_mul_of_nonneg_left hr' ha
        simp only [const, entry_row (show T.lastRow ≤ r by omega),
          entry_row (show T.lastRow ≤ T.lastRow + 1 by omega)]
        linarith
      have h1 := key' _ le_rfl e
      rw [← hin, ← hslope] at h1
      refine ⟨fun h0 => (h1.1 h0).trans (by linarith), fun h0 => (h1.2 h0).trans ?_⟩
      have : 4 * (e : ℤ) ≤ k + 5 := by exact_mod_cast hflow h0
      exact mul_le_mul_of_nonneg_right (by linarith) (by omega)

end Table

end Parsimony
