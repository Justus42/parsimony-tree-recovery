module

public import Parsimony.FullBalance

/-!
# Checking a table for all classes

A `FullTable` holds the numbers of the balance lemma `FullValid.sum_cap_nonneg` for `i = t - k` and `j = s - k` from
`-L` to `W - L`; row `r` stands for `i = r - L`, column `c` for `j = c - L`. The last row and the last column stand for
all larger values, the first row for all smaller ones. Below the first column the entries go on linearly: at
`j = -L - m` the entry is `first column + m * tail`.

A table is good for `first ≤ k ≤ last`, or for all `k ≥ first`, and for all `n` with `4n ≥ pk + q`. The share
`2v / (n + 2 - 2v)` of the flow lemma is replaced by a bound that is linear in `k` (`lines`). Then every condition is linear in `k`
and is tested at the ends only, by the kernel, with integers.

Paper proof: `schranke-4-25k/BEWEIS.md`, sections 4 and 5. The linear bounds replace the Bernstein coefficients there.
-/

@[expose] public section

namespace Parsimony

/-- Charge `l + a·Δt + b·Δs` and amounts `f`, `h` for one class, all multiplied by the scale of the table (the
charge also by `k`). -/
structure FullEntry where
  l : ℤ
  a : ℤ
  b : ℤ
  f : ℤ
  h : ℤ

/-- A table for the balance lemma for all classes. -/
structure FullTable where
  first : ℕ
  /-- The last `k`; not used if `unbounded`. -/
  last : ℕ
  unbounded : Bool
  p : ℕ
  q : ℕ
  /-- `L`: the first row and the first column belong to `-L`. -/
  low : ℕ
  /-- `W`: the number of the last row and the last column. -/
  width : ℕ
  scale : ℤ
  eps : ℤ
  /-- One number for each level. -/
  g : List ℤ
  /-- `(u, w)` for each row to which something is sent: `10⁶ · 4k · 2v / (n + 2 - 2v) ≤ u k + w`. -/
  lines : List (ℤ × ℤ)
  rows : List (List FullEntry)
  tails : List FullEntry

namespace FullTable

variable (T : FullTable)

def noEntry : FullEntry := ⟨0, 0, 0, 0, 0⟩

/-- The scale of `lines`. -/
def lineScale : ℤ := 1000000

def entry (r c : ℕ) : FullEntry := (T.rows.getD (min r T.width) []).getD (min c T.width) noEntry

def tail (r : ℕ) : FullEntry := T.tails.getD (min r T.width) noEntry

def level (r : ℕ) : ℤ := T.g.getD (min r T.width) 0

def line (r : ℕ) : ℤ × ℤ := T.lines.getD r (0, 0)

/-- There is one `k` only, and the table has a row for each score. -/
def complete : Bool := !T.unbounded && decide (T.last = T.first) && decide (T.first = T.low + 1)

/-- A linear function of `k` is not negative for any `k` of the table. -/
def linOK (A B : ℤ) : Bool :=
  decide (0 ≤ A * T.first + B) && (if T.unbounded then decide (0 ≤ A) else decide (0 ≤ A * T.last + B))

/-- 4 if the bound (D) has its additional 1 in row `r`. -/
def bonus4 (r : ℕ) : ℤ := if 16 * (T.first + r) < T.p * T.first + T.q + 16 * T.low then 4 else 0

/-- What one sender sends to the class, at most. -/
def inF (r c : ℕ) : ℤ :=
  max (max (T.entry (r - 1) (c - 1)).f (T.entry (r - 1) c).f) (T.entry (r - 1) (c + 1)).f +
    (if c = 0 then (T.tail (r - 1)).f else 0)

def inH (r c : ℕ) : ℤ :=
  if c = 0 then 0 else
    max (max (T.entry (r - 1) (c - 1)).h (T.entry r (c - 1)).h) (T.entry (r + 1) (c - 1)).h

/-- The capacity of a class. -/
def cap (r c : ℕ) : ℤ :=
  (if r = T.low then T.scale * (c - T.low) else 0) + T.level r - T.level c -
    (if r < T.low ∧ T.low ≤ c then T.eps else 0)

def tailCap (r : ℕ) : ℤ := if r = T.low then -T.scale else 0

def slopeB (r c : ℕ) : ℤ :=
  lineScale * (4 * (T.cap r c + (T.entry r c).f + (T.entry r c).h) + T.p * (T.entry r c).l +
    (T.p - 16) * ((T.entry r c).a + (T.entry r c).b)) - T.inF r c * (T.line r).1 - T.inH r c * (T.line c).1

def constB (r c : ℕ) : ℤ :=
  lineScale * (T.q * (T.entry r c).l + (T.entry r c).a * (T.q + 16 * T.low - 16 * r + T.bonus4 r) +
    (T.entry r c).b * (T.q + 16 * T.low - 16 * c + T.bonus4 c)) - T.inF r c * (T.line r).2 -
    T.inH r c * (T.line c).2

def slopeTail (r : ℕ) : ℤ :=
  lineScale * (4 * (T.tailCap r + (T.tail r).f) + T.p * (T.tail r).l + (T.p - 16) * ((T.tail r).a + (T.tail r).b)) -
    (T.tail (r - 1)).f * (T.line r).1

def constTail (r : ℕ) : ℤ :=
  lineScale * (T.q * (T.tail r).l + (T.tail r).a * (T.q + 16 * T.low - 16 * r + T.bonus4 r) +
    (T.tail r).b * (T.q + 16 * T.low + T.bonus4 0) + 16 * (T.entry r 0).b) - (T.tail (r - 1)).f * (T.line r).2

/-- Signs, the last row, who may send. -/
def signOK (x : FullEntry) (r c : ℕ) : Bool :=
  decide (x.l ≤ 0) && decide (0 ≤ x.a) && decide (0 ≤ x.b) && decide (0 ≤ x.f) && decide (0 ≤ x.h) &&
  decide (0 ≤ x.l + x.a + x.b) &&
  (decide (r ≠ T.width) || decide (x.a = 0) && decide (x.f = 0)) &&
  (decide (c ≠ T.width) || decide (x.b = 0) && decide (x.h = 0)) &&
  (decide (x.f = 0) || decide (r + 1 < T.lines.length)) && (decide (x.h = 0) || decide (c + 1 < T.lines.length)) &&
  (decide (c ≠ 0) || decide (x.h = 0))

def balanceOK (r c : ℕ) : Bool :=
  (decide (T.inF r c = 0) || decide (r < T.lines.length)) &&
  (decide (T.inH r c = 0) || decide (c < T.lines.length)) && T.linOK (T.slopeB r c) (T.constB r c)

def tailOK (r : ℕ) : Bool :=
  T.complete || (decide ((T.tail (r - 1)).f = 0) || decide (r < T.lines.length)) &&
    T.linOK (T.slopeTail r) (T.constTail r)

/-- The charges there and back, for a step that changes `t` by `d` and `s` by `e`. -/
def thereAndBack (x y : FullEntry) (d e : ℤ) : ℤ := x.l + y.l + (x.a - y.a) * d + (x.b - y.b) * e

/-- The entry one step below the first column. -/
def below (r : ℕ) : FullEntry :=
  ⟨(T.entry r 0).l + (T.tail r).l, (T.entry r 0).a + (T.tail r).a, (T.entry r 0).b + (T.tail r).b,
    (T.entry r 0).f + (T.tail r).f, (T.entry r 0).h + (T.tail r).h⟩

/-- (P) for all steps from row `r` to row `r'`. -/
def pairOK (r r' : ℕ) (d : ℤ) : Bool :=
  ((List.range (T.width + 1)).all fun c =>
    decide (thereAndBack (T.entry r c) (T.entry r' c) d 0 ≤ 0) &&
    decide (thereAndBack (T.entry r c) (T.entry r' (c + 1)) d 1 ≤ 0) &&
    decide (thereAndBack (T.entry r (c + 1)) (T.entry r' c) d (-1) ≤ 0)) &&
  (T.complete || decide (thereAndBack (T.below r) (T.entry r' 0) d 1 ≤ 0) &&
    decide (thereAndBack (T.entry r 0) (T.below r') d (-1) ≤ 0) &&
    decide (thereAndBack (T.tail r) (T.tail r') d 0 ≤ 0) &&
    decide (thereAndBack (T.tail r) (T.tail r') d 1 ≤ 0) &&
    decide (thereAndBack (T.tail r) (T.tail r') d (-1) ≤ 0))

/-- The bound on the share `2v / (n + 2 - 2v)`, multiplied out. -/
def lineAt (r k : ℕ) : ℤ :=
  ((T.line r).1 * k + (T.line r).2) * ((T.p - 8) * k + T.q + 8 + 8 * T.low - 8 * r) -
    lineScale * 32 * k * (k + r - T.low)

def lineOK (r : ℕ) : Bool :=
  decide (16 * (T.first + r) ≤ T.p * T.first + T.q + 8 + 16 * T.low) &&
  (if T.unbounded then
    decide (0 ≤ T.lineAt r T.first) && decide (0 ≤ (T.line r).1 * (T.p - 8) - lineScale * 32) &&
    decide (0 ≤ 2 * T.first * ((T.line r).1 * (T.p - 8) - lineScale * 32) +
      ((T.line r).1 * (T.q + 8 + 8 * T.low - 8 * r) + (T.line r).2 * (T.p - 8) - lineScale * 32 * (r - T.low)))
  else (List.range (T.last + 1 - T.first)).all fun x => decide (0 ≤ T.lineAt r (T.first + x)))

/-- The whole test. -/
def ok : Bool :=
  decide (16 ≤ T.p) && decide (1 ≤ T.low) && decide (T.low < T.width) && decide (T.low + 1 ≤ T.first) &&
  decide (0 ≤ T.scale) && decide (T.lines.length ≤ T.width) &&
  (List.range T.lines.length).all T.lineOK &&
  (List.range (T.width + 1)).all (fun r =>
    T.signOK (T.tail r) r 0 && T.tailOK r && T.pairOK r r 0 && T.pairOK r (r + 1) 1 &&
    (List.range (T.width + 1)).all fun c => T.signOK (T.entry r c) r c && T.balanceOK r c) &&
  (T.complete || T.pairOK 0 0 1)

/-! ### A passed test is enough -/

/-- `k` is one of the numbers for which the table was tested. -/
def Covers (k : ℕ) : Prop := T.first ≤ k ∧ (T.unbounded = true ∨ k ≤ T.last)

/-- The row for the score `t`, and the column for the score `s`. -/
def index (k t : ℕ) : ℕ := min (t + T.low - k) T.width

/-- How far the score `s` lies below the first column. -/
def depth (k s : ℕ) : ℕ := k - T.low - s

/-- The entry for the scores `t` and `s`. -/
def value (k t s : ℕ) : FullEntry :=
  let x := T.entry (T.index k t) (T.index k s)
  let y := T.tail (T.index k t)
  let m : ℤ := T.depth k s
  ⟨x.l + m * y.l, x.a + m * y.a, x.b + m * y.b, x.f + m * y.f, x.h + m * y.h⟩

/-- The capacity for the scores `t` and `s`. -/
def capacity (k t s : ℕ) : ℤ :=
  (if t = k then T.scale * (s - k) else 0) + T.level (T.index k t) - T.level (T.index k s) -
    (if t < k ∧ k ≤ s then T.eps else 0)

/-- A bound for what one sender sends to the class of `t` and `s`. -/
def sentF (k t s : ℕ) : ℤ :=
  T.inF (T.index k t) (T.index k s) + T.depth k s * (T.tail (T.index k t - 1)).f

def sentH (k t s : ℕ) : ℤ := T.inH (T.index k t) (T.index k s)

/-- The bound on the share `2v / (n + 2 - 2v)`. -/
def share (k v : ℕ) : ℚ :=
  ((T.line (T.index k v)).1 * k + (T.line (T.index k v)).2 : ℚ) / (4 * k * (lineScale : ℚ))

variable {T}

theorem linOK_le {A B : ℤ} (h : T.linOK A B = true) {k : ℕ} (hk : T.Covers k) : 0 ≤ A * k + B := by
  simp only [linOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have h3 : (T.first : ℤ) ≤ k := by exact_mod_cast hk.1
  split_ifs at h2 with hu
  · have := mul_le_mul_of_nonneg_left h3 (of_decide_eq_true h2)
    linarith
  · have h2 := of_decide_eq_true h2
    have h4 : (k : ℤ) ≤ T.last := by exact_mod_cast hk.2.resolve_left hu
    rcases le_total 0 A with hA | hA
    · have := mul_le_mul_of_nonneg_left h3 hA; linarith
    · have := mul_le_mul_of_nonpos_left h4 hA; linarith

/-- What `signOK` says. -/
structure Signs (T : FullTable) (x : FullEntry) (r c : ℕ) : Prop where
  l : x.l ≤ 0
  a : 0 ≤ x.a
  b : 0 ≤ x.b
  f : 0 ≤ x.f
  h : 0 ≤ x.h
  sum : 0 ≤ x.l + x.a + x.b
  row : r = T.width → x.a = 0 ∧ x.f = 0
  col : c = T.width → x.b = 0 ∧ x.h = 0
  sendF : x.f ≠ 0 → r + 1 < T.lines.length
  sendH : x.h ≠ 0 → c + 1 < T.lines.length
  zero : c = 0 → x.h = 0

theorem signs_of {x : FullEntry} {r c : ℕ} (h : T.signOK x r c = true) : Signs T x r c := by
  simp only [signOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  constructor <;> tauto

/-- What the test says, with the lists unfolded. -/
structure Passed (T : FullTable) : Prop where
  p : 16 ≤ T.p
  low : 1 ≤ T.low
  width : T.low < T.width
  first : T.low + 1 ≤ T.first
  scale : 0 ≤ T.scale
  lines : T.lines.length ≤ T.width
  line : ∀ r < T.lines.length, T.lineOK r = true
  tailSigns : ∀ r ≤ T.width, Signs T (T.tail r) r 0
  tail : ∀ r ≤ T.width, T.tailOK r = true
  pair_s : ∀ r ≤ T.width, T.pairOK r r 0 = true
  pair_t : ∀ r ≤ T.width, T.pairOK r (r + 1) 1 = true
  signs : ∀ r ≤ T.width, ∀ c ≤ T.width, Signs T (T.entry r c) r c
  balance : ∀ r ≤ T.width, ∀ c ≤ T.width, T.balanceOK r c = true
  pair_low : T.complete = true ∨ T.pairOK 0 0 1 = true

theorem passed_of_ok (h : T.ok = true) : Passed T := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, fun r hr => signs_of (h8 r (by omega)).1.1.1.1,
    fun r hr => (h8 r (by omega)).1.1.1.2, fun r hr => (h8 r (by omega)).1.1.2,
    fun r hr => (h8 r (by omega)).1.2, fun r hr c hc => signs_of ((h8 r (by omega)).2 c (by omega)).1,
    fun r hr c hc => ((h8 r (by omega)).2 c (by omega)).2, h9⟩

theorem depth_eq_zero (hc : T.complete = true) {k s : ℕ} (hk : T.Covers k) (hs : 1 ≤ s) : T.depth k s = 0 := by
  simp only [complete, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
  have h1 := hk.1
  have h2 := hk.2.resolve_left (by simp [hc.1.1])
  unfold depth
  omega

theorem index_le (k t : ℕ) : T.index k t ≤ T.width := min_le_right _ _

theorem entry_width (r : ℕ) {c : ℕ} (hc : T.width ≤ c) : T.entry r c = T.entry r T.width := by
  simp [entry, hc]

/-- (P) for a step from row `r` to row `r'`, for any two scores `s`, `s'`. -/
theorem pair_le {r r' k : ℕ} {d : ℤ} (h : T.pairOK r r' d = true) (hk : T.Covers k) {s s' : ℕ} (hs : 1 ≤ s)
    (hs' : 1 ≤ s') (h1 : s ≤ s' + 1) (h2 : s' ≤ s + 1) :
    (T.entry r (T.index k s)).l + T.depth k s * (T.tail r).l +
      ((T.entry r' (T.index k s')).l + T.depth k s' * (T.tail r').l) +
      ((T.entry r (T.index k s)).a + T.depth k s * (T.tail r).a -
        ((T.entry r' (T.index k s')).a + T.depth k s' * (T.tail r').a)) * d +
      ((T.entry r (T.index k s)).b + T.depth k s * (T.tail r).b -
        ((T.entry r' (T.index k s')).b + T.depth k s' * (T.tail r').b)) * ((s' : ℤ) - s) ≤ 0 := by
  simp only [pairOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  simp only [thereAndBack, below] at h
  obtain ⟨hin, hout⟩ := h
  by_cases hlow : T.low + s ≤ k ∧ T.low + s' ≤ k ∧ (T.depth k s ≠ 0 ∨ T.depth k s' ≠ 0)
  · -- both scores belong to the first column
    have hc : ¬ T.complete = true := fun hc => by
      have := depth_eq_zero hc hk hs
      have := depth_eq_zero hc hk hs'
      omega
    obtain ⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩ := hout.resolve_left hc
    have e1 : T.index k s = 0 := by unfold index; omega
    have e2 : T.index k s' = 0 := by unfold index; omega
    rw [e1, e2]
    rcases (by omega : s' = s ∨ s' = s + 1 ∨ s = s' + 1) with rfl | rfl | rfl
    · have g0 := (hin 0 (by omega)).1.1
      have := mul_nonneg (Int.natCast_nonneg (T.depth k s')) (sub_nonneg.2 g3)
      linarith
    · have e3 : T.depth k s = T.depth k (s + 1) + 1 := by unfold depth; omega
      have := mul_nonneg (Int.natCast_nonneg (T.depth k (s + 1))) (sub_nonneg.2 g4)
      rw [e3]; push_cast
      linarith
    · have e3 : T.depth k s' = T.depth k (s' + 1) + 1 := by unfold depth; omega
      have := mul_nonneg (Int.natCast_nonneg (T.depth k (s' + 1))) (sub_nonneg.2 g5)
      rw [e3]; push_cast
      linarith
  · have e1 : T.depth k s = 0 := by unfold depth at hlow ⊢; omega
    have e2 : T.depth k s' = 0 := by unfold depth at hlow ⊢; omega
    simp only [e1, e2, Nat.cast_zero, zero_mul, add_zero]
    have hi := T.index_le k s
    have hi' := T.index_le k s'
    rcases (by omega : s' = s ∨ s' = s + 1 ∨ s = s' + 1) with rfl | rfl | rfl
    · have := (hin _ (Nat.lt_succ_of_le hi)).1.1
      linarith
    · have := (hin _ (Nat.lt_succ_of_le hi)).1.2
      have e3 : T.entry r' (T.index k (s + 1)) = T.entry r' (T.index k s + 1) := by
        simp only [entry]; congr 1; unfold index depth at *; omega
      rw [e3]; push_cast
      linarith
    · have := (hin _ (Nat.lt_succ_of_le hi')).2
      have e3 : T.entry r (T.index k (s' + 1)) = T.entry r (T.index k s' + 1) := by
        simp only [entry]; congr 1; unfold index depth at *; omega
      rw [e3]; push_cast
      linarith

/-- The two facts about a line: the flow lemma applies, and the bound holds. -/
theorem line_facts (hp : 16 ≤ T.p) {r k : ℕ} (h : T.lineOK r = true) (hk : T.Covers k) :
    16 * (k + r) ≤ T.p * k + T.q + 8 + 16 * T.low ∧ 0 ≤ T.lineAt r k := by
  simp only [lineOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hk.1
  refine ⟨?_, ?_⟩
  · have := Nat.mul_le_mul_right x hp
    have e := Nat.mul_add T.p T.first x
    omega
  · split_ifs at h2 with hu
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨⟨h3, h4⟩, h5⟩ := h2
      have hx : (0 : ℤ) ≤ x := Int.natCast_nonneg x
      have h6 := mul_nonneg (mul_nonneg hx hx) h4
      have h7 := mul_nonneg hx h5
      simp only [lineAt] at h3 ⊢
      push_cast
      linarith
    · have h3 := hk.2.resolve_left hu
      simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h2
      exact_mod_cast h2 x (by omega)

theorem tail_of_complete (P : Passed T) {k t s : ℕ} (hk : T.Covers k) (hs : 1 ≤ s) (hd : T.depth k s ≠ 0) :
    T.index k s = 0 ∧ T.linOK (T.slopeTail (T.index k t)) (T.constTail (T.index k t)) = true ∧
      ((T.tail (T.index k t - 1)).f = 0 ∨ T.index k t < T.lines.length) := by
  have hc : ¬ T.complete = true := fun hc => hd (depth_eq_zero hc hk hs)
  have h := P.tail _ (T.index_le k t)
  simp only [tailOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  have h := h.resolve_left hc
  exact ⟨by unfold index depth at *; omega, h.2, h.1⟩

/-- The signs of the entry for two scores. -/
theorem value_signs (P : Passed T) (k t s : ℕ) : (T.value k t s).l ≤ 0 ∧ 0 ≤ (T.value k t s).a ∧
    0 ≤ (T.value k t s).b ∧ 0 ≤ (T.value k t s).f ∧ 0 ≤ (T.value k t s).h ∧
    0 ≤ (T.value k t s).l + (T.value k t s).a + (T.value k t s).b := by
  have h1 := P.signs _ (T.index_le k t) _ (T.index_le k s)
  have h2 := P.tailSigns _ (T.index_le k t)
  have hm : (0 : ℤ) ≤ T.depth k s := Int.natCast_nonneg _
  have e1 := mul_nonneg hm h2.a
  have e2 := mul_nonneg hm h2.b
  have e3 := mul_nonneg hm h2.f
  have e4 := mul_nonneg hm h2.h
  have e5 := mul_nonneg hm h2.sum
  have e6 := mul_nonneg hm (neg_nonneg.2 h2.l)
  have := h1.l; have := h1.a; have := h1.b; have := h1.f; have := h1.h; have := h1.sum
  simp only [value]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem inF_nonneg (P : Passed T) {r : ℕ} (hr : r ≤ T.width) (c : ℕ) : 0 ≤ T.inF r c := by
  have h1 := (P.tailSigns (r - 1) (by omega)).f
  have h2 : 0 ≤ (T.entry (r - 1) (c - 1)).f := by
    rcases le_total (c - 1) T.width with hc | hc
    · exact (P.signs _ (by omega) _ hc).f
    · rw [entry_width _ hc]; exact (P.signs _ (by omega) _ le_rfl).f
  unfold inF
  have h3 := le_max_of_le_left (c := (T.entry (r - 1) (c + 1)).f) (le_max_of_le_left (c := (T.entry (r - 1) c).f) h2)
  split_ifs <;> linarith

theorem inH_nonneg (P : Passed T) {r c : ℕ} (hr : r ≤ T.width) (hc : c ≤ T.width) : 0 ≤ T.inH r c := by
  unfold inH
  split_ifs
  · exact le_rfl
  · exact le_max_of_le_left (le_max_of_le_right (P.signs _ hr _ (by omega)).h)

theorem sentF_nonneg (P : Passed T) (k t s : ℕ) : 0 ≤ T.sentF k t s :=
  add_nonneg (inF_nonneg P (T.index_le k t) _)
    (mul_nonneg (Int.natCast_nonneg _) (P.tailSigns _ (by have := T.index_le k t; omega)).f)

theorem sentH_nonneg (P : Passed T) (k t s : ℕ) : 0 ≤ T.sentH k t s :=
  inH_nonneg P (T.index_le k t) (T.index_le k s)

theorem le_sentF (P : Passed T) {k t s s' : ℕ} (h1 : s ≤ s' + 1) (h2 : s' ≤ s + 1) :
    (T.value k t s').f ≤ T.sentF k (t + 1) s := by
  have hS := P.signs _ (T.index_le k t) _ (T.index_le k s')
  have hT := P.tailSigns _ (T.index_le k t)
  by_cases hr : T.index k (t + 1) - 1 = T.index k t
  · simp only [value, sentF, inF, hr]
    set r := T.index k t
    have hm : (0 : ℤ) ≤ T.depth k s := Int.natCast_nonneg _
    have hm' := mul_nonneg hm hT.f
    by_cases hd : T.depth k s' = 0
    · have h3 : (T.entry r (T.index k s')).f ≤ max (max (T.entry r (T.index k s - 1)).f
          (T.entry r (T.index k s)).f) (T.entry r (T.index k s + 1)).f := by
        have : T.entry r (T.index k s') = T.entry r (T.index k s - 1) ∨
            T.entry r (T.index k s') = T.entry r (T.index k s) ∨
            T.entry r (T.index k s') = T.entry r (T.index k s + 1) := by
          rcases (by unfold index; omega : T.index k s' = T.index k s - 1 ∨ T.index k s' = T.index k s ∨
            T.index k s' = T.index k s + 1) with h | h | h <;> simp [h]
        rcases this with h | h | h <;> rw [h] <;> simp
      rw [hd]
      have := hT.f
      split_ifs <;> push_cast <;> linarith
    · have e1 : T.index k s' = 0 := by unfold index depth at *; omega
      have e2 : T.index k s = 0 := by unfold index depth at *; omega
      have e3 : (T.depth k s' : ℤ) ≤ T.depth k s + 1 := by unfold depth; omega
      have h4 := mul_le_mul_of_nonneg_right e3 hT.f
      have h5 : (T.entry r 0).f ≤ max (max (T.entry r (0 - 1)).f (T.entry r 0).f) (T.entry r (0 + 1)).f := by simp
      rw [e1, e2, ite_eq_left rfl]
      linarith
  · have hr' : T.index k t = T.width := by unfold index at *; omega
    simp only [value, (hS.row hr').2, (hT.row hr').2]
    simpa using sentF_nonneg P k (t + 1) s

theorem le_sentH (P : Passed T) {k t t' s : ℕ} (h1 : t ≤ t' + 1) (h2 : t' ≤ t + 1) :
    (T.value k t' s).h ≤ T.sentH k t (s + 1) := by
  have hS := P.signs _ (T.index_le k t') _ (T.index_le k s)
  have hT := P.tailSigns _ (T.index_le k t')
  have e0 : (T.value k t' s).h = (T.entry (T.index k t') (T.index k s)).h := by
    simp [value, hT.zero rfl]
  rw [e0]
  by_cases hc : T.index k s = 0 ∨ T.index k s = T.width
  · have : (T.entry (T.index k t') (T.index k s)).h = 0 := by
      rcases hc with hc | hc
      · exact hS.zero hc
      · exact (hS.col hc).2
    rw [this]
    exact sentH_nonneg P _ _ _
  · have e1 : T.index k (s + 1) - 1 = T.index k s ∧ T.index k (s + 1) ≠ 0 := by unfold index at *; omega
    simp only [sentH, inH, e1, ite_false]
    have : T.entry (T.index k t') (T.index k s) = T.entry (T.index k t - 1) (T.index k s) ∨
        T.entry (T.index k t') (T.index k s) = T.entry (T.index k t) (T.index k s) ∨
        T.entry (T.index k t') (T.index k s) = T.entry (T.index k t + 1) (T.index k s) := by
      rcases (by unfold index; omega : T.index k t' = T.index k t - 1 ∨ T.index k t' = T.index k t ∨
        T.index k t' = T.index k t + 1) with h | h | h <;> simp [h]
    rcases this with h | h | h <;> rw [h] <;> simp

/-- Who sends something has enough receivers. -/
theorem flow_of_lt (P : Passed T) {k n v : ℕ} (hk : T.Covers k) (hn : T.p * k + T.q ≤ 4 * n)
    (h : T.index k v + 1 < T.lines.length) : 4 * v + 2 ≤ n := by
  have h1 := (line_facts P.p (P.line _ h) hk).1
  have := P.lines
  have := P.first
  have := hk.1
  unfold index at *
  omega

/-- The bound on the share that arrives. -/
theorem rate_of_lt (P : Passed T) {k n v : ℕ} (hk : T.Covers k) (hn : T.p * k + T.q ≤ 4 * n) (hv : 1 ≤ v)
    (h : T.index k v < T.lines.length) : 4 * v ≤ n + 2 ∧ (2 * v : ℚ) ≤ T.share k v * (n + 2 - 2 * v) := by
  obtain ⟨h1, h2⟩ := line_facts P.p (P.line _ h) hk
  have h3 := P.lines
  have h4 := P.first
  have h5 := hk.1
  have h6 : v + T.low ≤ k + T.index k v := by unfold index at *; omega
  refine ⟨by omega, ?_⟩
  simp only [lineAt] at h2
  rw [share]
  set r := T.index k v
  set u := (T.line r).1
  set w := (T.line r).2
  have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hv' : (1 : ℤ) ≤ v := by exact_mod_cast hv
  have h1' : 16 * ((k : ℤ) + r) ≤ T.p * k + T.q + 8 + 16 * T.low := by exact_mod_cast h1
  have h6' : (v : ℤ) + T.low ≤ k + r := by exact_mod_cast h6
  have hn' : (T.p : ℤ) * k + T.q ≤ 4 * n := by exact_mod_cast hn
  have hD0 : (0 : ℤ) < (T.p - 8) * k + T.q + 8 + 8 * T.low - 8 * r := by linarith
  have hS : (0 : ℤ) < lineScale := by decide
  have hprod : 0 ≤ lineScale * 32 * k * (k + r - T.low) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hU : 0 ≤ u * k + w := by
    by_contra hneg
    have := mul_neg_of_neg_of_pos (not_le.1 hneg) hD0
    linarith
  have h7 : (u * k + w) * ((T.p - 8) * k + T.q + 8 + 8 * T.low - 8 * r) ≤ (u * k + w) * (4 * n + 8 - 8 * v) :=
    mul_le_mul_of_nonneg_left (by linarith) hU
  have h8 : lineScale * 32 * k * v ≤ lineScale * 32 * k * (k + r - T.low) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) (by linarith))
  have h9 : lineScale * 32 * k * v ≤ (u * k + w) * (4 * n + 8 - 8 * v) := by linarith
  have h9' : (lineScale : ℚ) * 32 * k * v ≤ (u * k + w) * (4 * n + 8 - 8 * v) := by exact_mod_cast h9
  have hS' : (0 : ℚ) < lineScale := by exact_mod_cast hS
  have hk' : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- The bound (D) in the row of `t`, compared with the one at `4n = pk + q`. -/
theorem drift_le (P : Passed T) {k n v : ℕ} (hk : T.Covers k) (hn : T.p * k + T.q ≤ 4 * n)
    (h : T.index k v ≠ T.width) : (T.q + 16 * T.low - 16 * T.index k v + T.bonus4 (T.index k v) : ℤ) +
      (T.p - 16) * k + (4 * n - (T.p * k + T.q)) + 16 * T.depth k v ≤
      4 * n - 16 * v + 4 * (if 4 * v < n then 1 else 0) := by
  have h4 := P.first
  have h5 := hk.1
  have h6 : v + T.low + T.depth k v = k + T.index k v := by unfold index depth at *; omega
  have h7 : T.bonus4 (T.index k v) ≤ 4 * (if 4 * v < n then 1 else 0) := by
    unfold bonus4
    split_ifs with h8 h9
    · simp
    · exfalso
      obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le hk.1
      have := Nat.mul_le_mul_right x P.p
      have e := Nat.mul_add T.p T.first x
      rw [← hx] at e
      have h8 : 16 * (T.first + T.index k v) < T.p * T.first + T.q + 16 * T.low := by exact_mod_cast h8
      omega
    · simp
    · simp
  have h6' : (v : ℤ) + T.low + T.depth k v = k + T.index k v := by exact_mod_cast h6
  linarith

/-- The capacity, compared with the one of the table. -/
theorem cap_le (P : Passed T) {k t s : ℕ} (hk : T.Covers k) :
    T.cap (T.index k t) (T.index k s) + T.depth k s * T.tailCap (T.index k t) ≤ T.capacity k t s := by
  have h1 := P.first
  have h2 := hk.1
  have h3 := P.low
  have h4 := P.width
  have e1 : T.index k t = T.low ↔ t = k := by unfold index; omega
  have e2 : T.index k t < T.low ↔ t < k := by unfold index; omega
  have e3 : T.low ≤ T.index k s ↔ k ≤ s := by unfold index; omega
  have h5 : (T.index k s : ℤ) - T.low - T.depth k s ≤ s - k := by unfold index depth; omega
  have h6 := mul_le_mul_of_nonneg_left h5 P.scale
  simp only [cap, tailCap, capacity, e1, e2, e3]
  split_ifs <;> linarith

/-- **(B)** for all scores, all `k` of the table and all `n`, multiplied out. -/
theorem balance_int (P : Passed T) {k n t s : ℕ} (hk : T.Covers k) (hn : T.p * k + T.q ≤ 4 * n) (hs : 1 ≤ s) :
    0 ≤ lineScale * (4 * k * (T.capacity k t s + (T.value k t s).f + (T.value k t s).h) + 4 * n * (T.value k t s).l +
      (T.value k t s).a * (4 * n - 16 * t + 4 * (if 4 * t < n then 1 else 0)) +
      (T.value k t s).b * (4 * n - 16 * s + 4 * (if 4 * s < n then 1 else 0))) -
      T.sentF k t s * ((T.line (T.index k t)).1 * k + (T.line (T.index k t)).2) -
      T.sentH k t s * ((T.line (T.index k s)).1 * k + (T.line (T.index k s)).2) := by
  obtain ⟨-, ha, hb, -, -, hsum⟩ := value_signs P k t s
  have hS := P.signs _ (T.index_le k t) _ (T.index_le k s)
  have hT := P.tailSigns _ (T.index_le k t)
  have hbal := P.balance _ (T.index_le k t) _ (T.index_le k s)
  simp only [balanceOK, Bool.and_eq_true] at hbal
  have h0 := linOK_le hbal.2 hk
  have hν : (0 : ℤ) ≤ 4 * n - (T.p * k + T.q) := by
    have : (T.p : ℤ) * k + T.q ≤ 4 * n := by exact_mod_cast hn
    linarith
  have hk0 : (0 : ℤ) ≤ k := Int.natCast_nonneg _
  have hm : (0 : ℤ) ≤ T.depth k s := Int.natCast_nonneg _
  -- the charges on `t`
  have h1 : (T.value k t s).a * ((T.q + 16 * T.low - 16 * T.index k t + T.bonus4 (T.index k t) : ℤ) +
      (T.p - 16) * k + (4 * n - (T.p * k + T.q))) ≤
      (T.value k t s).a * (4 * n - 16 * t + 4 * (if 4 * t < n then 1 else 0)) := by
    by_cases hw : T.index k t = T.width
    · simp [value, (hS.row hw).1, (hT.row hw).1]
    · have hmt : (0 : ℤ) ≤ T.depth k t := Int.natCast_nonneg _
      exact mul_le_mul_of_nonneg_left (by have := drift_le P hk hn hw; linarith) ha
  -- the charges on `s`
  have h2 : (T.value k t s).b * ((T.q + 16 * T.low - 16 * T.index k s + T.bonus4 (T.index k s) : ℤ) +
      (T.p - 16) * k + (4 * n - (T.p * k + T.q)) + 16 * T.depth k s) ≤
      (T.value k t s).b * (4 * n - 16 * s + 4 * (if 4 * s < n then 1 else 0)) := by
    by_cases hw : T.index k s = T.width
    · have hd : T.depth k s = 0 := by have := P.width; unfold index depth at *; omega
      simp [value, (hS.col hw).1, hd]
    · exact mul_le_mul_of_nonneg_left (drift_le P hk hn hw) hb
  have h3 := mul_le_mul_of_nonneg_left (cap_le P (t := t) (s := s) hk) hk0
  have h4 := mul_nonneg hsum hν
  -- the part that grows with the depth
  have h5 : 0 ≤ (T.depth k s : ℤ) *
      (T.slopeTail (T.index k t) * k + T.constTail (T.index k t) +
        lineScale * (16 * ((T.value k t s).b - (T.entry (T.index k t) (T.index k s)).b))) := by
    by_cases hd : T.depth k s = 0
    · simp [hd]
    · obtain ⟨-, h6, -⟩ := tail_of_complete P (t := t) hk hs hd
      have h7 := linOK_le h6 hk
      have h8 := mul_nonneg hm hT.b
      refine mul_nonneg hm (add_nonneg h7 (mul_nonneg (by decide) (mul_nonneg (by norm_num) ?_)))
      simp only [value]
      linarith
  have h6 : T.depth k s ≠ 0 → T.index k s = 0 := fun hd => (tail_of_complete P (t := t) hk hs hd).1
  have hLS : (0 : ℤ) ≤ lineScale := by decide
  have h7 := mul_nonneg hLS (add_nonneg (add_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2))
    (add_nonneg (mul_nonneg (by norm_num : (0 : ℤ) ≤ 4) (sub_nonneg.2 h3)) h4))
  have hh := hT.zero rfl
  clear hS hT hbal hsum ha hb h1 h2 h3 h4
  simp only [sentF, sentH, slopeB, constB, slopeTail, constTail] at h0 h5 ⊢
  by_cases hd : T.depth k s = 0
  · simp only [value, hd, Nat.cast_zero, zero_mul, mul_zero, add_zero] at h0 h7 ⊢
    linarith
  · simp only [value, h6 hd, hh, Nat.cast_zero, mul_zero, add_zero, sub_zero] at h0 h5 h7 ⊢
    linarith

/-- **A passed test gives the conditions of the balance lemma.** -/
theorem fullValid_of_ok (h : T.ok = true) {k n : ℕ} (hk : T.Covers k) (hn : T.p * k + T.q ≤ 4 * n) :
    FullValid n (fun t s => (T.value k t s).l) (fun t s => (T.value k t s).a) (fun t s => (T.value k t s).b)
      (fun t s => k * (T.value k t s).f) (fun t s => k * (T.value k t s).h) (fun t s => k * T.capacity k t s)
      (fun t s => k * T.sentF k t s) (fun t s => k * T.sentH k t s) (T.share k) := by
  have P := passed_of_ok h
  have hk0 : 0 < k := by have := P.first; have := hk.1; omega
  have hkq : (0 : ℚ) < k := by exact_mod_cast hk0
  have hV := value_signs P k
  have pair : ∀ t t' s s' : ℕ, ∀ d : ℤ, T.pairOK (T.index k t) (T.index k t') d = true → 1 ≤ s → 1 ≤ s' →
      s ≤ s' + 1 → s' ≤ s + 1 → ((T.value k t s).l : ℚ) + (T.value k t' s').l +
        ((T.value k t s).a - (T.value k t' s').a) * d + ((T.value k t s).b - (T.value k t' s').b) * (s' - s) ≤ 0 := by
    intro t t' s s' d h1 h2 h3 h4 h5
    have := pair_le h1 hk h2 h3 h4 h5
    simp only [value]
    exact_mod_cast this
  have step : ∀ t, 1 ≤ t → T.pairOK (T.index k t) (T.index k (t + 1)) 1 = true := by
    intro t ht
    by_cases h1 : t + 1 + T.low ≤ k
    · have hc : ¬ T.complete = true := fun hc => by
        have := depth_eq_zero hc hk ht
        unfold depth at this
        omega
      have e1 : T.index k t = 0 := by unfold index; omega
      have e2 : T.index k (t + 1) = 0 := by unfold index; omega
      rw [e1, e2]
      exact P.pair_low.resolve_left hc
    · by_cases h2 : T.index k t = T.width
      · have e2 : T.index k (t + 1) = T.width := by unfold index at *; omega
        have h3 := P.pair_t _ le_rfl
        rw [h2, e2]
        have e3 : T.entry (T.width + 1) = T.entry T.width := by ext1 c; simp [entry]
        have e4 : T.tail (T.width + 1) = T.tail T.width := by simp [tail]
        have e5 : T.below (T.width + 1) = T.below T.width := by simp [below, e3, e4]
        unfold pairOK at h3 ⊢
        rwa [e3, e4, e5] at h3
      · have e2 : T.index k (t + 1) = T.index k t + 1 := by unfold index at *; omega
        rw [e2]
        exact P.pair_t _ (T.index_le k t)
  have pos : ∀ {x : ℤ}, (0 : ℚ) < k * x → 0 < x := fun hx => by
    have := pos_of_mul_pos_right hx hkq.le
    exact_mod_cast this
  constructor
  · intro t s _ _; exact_mod_cast (hV t s).1
  · intro t s _ _; exact_mod_cast (hV t s).2.1
  · intro t s _ _; exact_mod_cast (hV t s).2.2.1
  · intro t s _ _; exact mul_nonneg hkq.le (by exact_mod_cast (hV t s).2.2.2.1)
  · intro t s _ _; exact mul_nonneg hkq.le (by exact_mod_cast (hV t s).2.2.2.2.1)
  · intro t s; exact mul_nonneg hkq.le (by exact_mod_cast sentF_nonneg P k t s)
  · intro t s; exact mul_nonneg hkq.le (by exact_mod_cast sentH_nonneg P k t s)
  · intro t s _ hs
    have := pair t t s (s + 1) 0 (P.pair_s _ (T.index_le k t)) hs (by omega) (by omega) (by omega)
    push_cast at this; linarith
  · intro t s ht hs
    have := pair t (t + 1) s s 1 (step t ht) hs hs (by omega) (by omega)
    push_cast at this; linarith
  · intro t s ht hs
    have := pair t (t + 1) s (s + 1) 1 (step t ht) hs (by omega) (by omega) (by omega)
    push_cast at this; linarith
  · intro t s ht hs
    have := pair t (t + 1) (s + 1) s 1 (step t ht) (by omega) hs (by omega) (by omega)
    push_cast at this; linarith
  · intro t s _ _ hf
    have hf := pos hf
    refine flow_of_lt P hk hn ?_
    simp only [value] at hf
    by_cases h1 : (T.entry (T.index k t) (T.index k s)).f = 0
    · refine (P.tailSigns _ (T.index_le k t)).sendF fun h2 => ?_
      simp [h1, h2] at hf
    · exact (P.signs _ (T.index_le k t) _ (T.index_le k s)).sendF h1
  · intro t s _ _ hf
    have hf := pos hf
    refine flow_of_lt P hk hn ?_
    simp only [value, (P.tailSigns _ (T.index_le k t)).zero rfl, mul_zero, add_zero] at hf
    exact (P.signs _ (T.index_le k t) _ (T.index_le k s)).sendH hf.ne'
  · intro t s s' _ _ _ h1 h2
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast le_sentF P h1 h2) hkq.le
  · intro t t' s _ _ _ h1 h2
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast le_sentH P h1 h2) hkq.le
  · intro t s ht hs hF
    have hF := pos hF
    refine rate_of_lt P hk hn ht ?_
    have hbal := P.balance _ (T.index_le k t) _ (T.index_le k s)
    simp only [balanceOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hbal
    rcases hbal.1.1 with h1 | h1
    · rw [sentF, h1, zero_add] at hF
      have hd : T.depth k s ≠ 0 := fun hd => by simp [hd] at hF
      refine (tail_of_complete P (t := t) hk hs hd).2.2.resolve_left fun h2 => ?_
      simp [h2] at hF
    · exact h1
  · intro t s _ hs hH
    have hH := pos hH
    refine rate_of_lt P hk hn hs ?_
    have hbal := P.balance _ (T.index_le k t) _ (T.index_le k s)
    simp only [balanceOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hbal
    exact hbal.1.2.resolve_left hH.ne'
  · intro t s _ hs
    have h1 := balance_int P (t := t) hk hn hs
    have h2 : (0 : ℚ) ≤ lineScale * (4 * k * (T.capacity k t s + (T.value k t s).f + (T.value k t s).h) +
        4 * n * (T.value k t s).l +
        (T.value k t s).a * (4 * n - 16 * t + 4 * (if 4 * t < n then 1 else 0)) +
        (T.value k t s).b * (4 * n - 16 * s + 4 * (if 4 * s < n then 1 else 0))) -
        T.sentF k t s * ((T.line (T.index k t)).1 * k + (T.line (T.index k t)).2) -
        T.sentH k t s * ((T.line (T.index k s)).1 * k + (T.line (T.index k s)).2) := by exact_mod_cast h1
    have hS : (0 : ℚ) < lineScale := by exact_mod_cast (by decide : (0 : ℤ) < lineScale)
    have h3 := div_nonneg h2 (by linarith : (0 : ℚ) ≤ 4 * lineScale)
    refine h3.trans (le_of_eq ?_)
    simp only [share, bonus]
    field_simp
    ring

end FullTable

end Parsimony
