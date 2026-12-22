module

public import Parsimony.RareCounting

/-!
# The final comparison as a finite check

`PhyloTree.isUniqueMPTree_of_rare` asks for a comparison of exponentials in `n` and `k`. All logarithms are bounded by
integer multiples of `unitLog = log (65537 / 65536)`; `logOK` checks such a bound with natural numbers. Then the
comparison for one `Cell`, a small interval for `(k - 5) / (n - k + 5)`, is a linear inequality in `n` and `k`. It
follows from the bounds of the interval and from `a n ≥ b k + c` with the multipliers `upMul`, `downMul`, and this is
checked at three points with rational numbers (`Cell.ok`).

Paper proof: `schranke-3-5k/BEWEIS.md`, section 6. The paper compares at the smallest `n` with 60 digits; the
linear inequalities replace this.
-/

@[expose] public section

namespace Parsimony

/-! ### Bounds for logarithms -/

/-- All logarithms are measured in this unit. -/
noncomputable def unitLog : ℝ := Real.log (65537 / 65536)

theorem unitLog_pos : 0 < unitLog := Real.log_pos (by norm_num)

theorem one_le_unitLog : 1 ≤ 65537 * unitLog := by
  have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 65537 / 65536 by norm_num)
  norm_num at this
  unfold unitLog
  linarith

theorem unitLog_le_one : 65536 * unitLog ≤ 1 := by
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 65537 / 65536 by norm_num)
  norm_num at this
  unfold unitLog
  linarith

/-- Checks `log (a / b) ≤ m * unitLog`. -/
def logOK (a b : ℕ) (m : ℤ) : Bool :=
  decide (0 < a) && decide (0 < b) &&
  if 0 ≤ m then decide (a * 65536 ^ m.toNat ≤ b * 65537 ^ m.toNat)
  else decide (a * 65537 ^ (-m).toNat ≤ b * 65536 ^ (-m).toNat)

theorem log_le_of_logOK {a b : ℕ} {m : ℤ} (h : logOK a b m = true) : Real.log (a / b) ≤ m * unitLog := by
  simp only [logOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ha, hb⟩, h⟩ := h
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hu : unitLog = Real.log 65537 - Real.log 65536 := by
    rw [unitLog, Real.log_div (by norm_num) (by norm_num)]
  rw [Real.log_div ha'.ne' hb'.ne', hu]
  split_ifs at h with hm
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [decide_eq_true_eq, Int.toNat_natCast] at h
    have h1 : (a : ℝ) * 65536 ^ j ≤ b * 65537 ^ j := by exact_mod_cast h
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul ha'.ne' (by positivity), Real.log_mul hb'.ne' (by positivity), Real.log_pow, Real.log_pow] at h2
    push_cast
    linarith
  · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -m by omega)
    rw [decide_eq_true_eq, hj, Int.toNat_natCast] at h
    have h1 : (a : ℝ) * 65537 ^ j ≤ b * 65536 ^ j := by exact_mod_cast h
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul ha'.ne' (by positivity), Real.log_mul hb'.ne' (by positivity), Real.log_pow, Real.log_pow] at h2
    obtain rfl : m = -(j : ℤ) := by omega
    push_cast
    linarith

/-- The logarithm lies below its tangents. -/
theorem log_le_tangent {x : ℝ} (hx : 0 < x) {y : ℕ} {m : ℤ} (h : logOK y 1 m = true) :
    Real.log x ≤ (m + 65537 * (x / y) - 65536) * unitLog := by
  have hy : (0 : ℝ) < y := by
    simp only [logOK, Bool.and_eq_true, decide_eq_true_eq] at h
    exact_mod_cast h.1.1
  have h1 := log_le_of_logOK h
  rw [Nat.cast_one, div_one] at h1
  have h2 := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h2
  have h3 := mul_le_mul_of_nonneg_left one_le_unitLog (div_pos hx hy).le
  have h4 := unitLog_le_one
  linarith

/-! ### Growth tables with logarithms -/

/-- A growth table with bounds for `-log z`, for `-log` of the weight that is not 1, and for `log G`. -/
structure LogGrowth where
  table : GrowthTable
  z : ℤ
  w : ℤ
  g : ℤ

namespace LogGrowth

def ok (T : LogGrowth) : Bool :=
  T.table.ok && logOK T.table.zDen T.table.zNum T.z && logOK T.table.grow T.table.growDen T.g &&
  decide (T.table.zNum ≤ T.table.zDen) && decide (0 < T.table.cap) && decide (0 < T.table.grow)

/-- The table counts raising flips. -/
def okUp (T : LogGrowth) : Bool :=
  T.ok && decide (T.table.down = T.table.unit) && decide (T.table.up ≤ T.table.unit) &&
    logOK T.table.unit T.table.up T.w

/-- The table counts lowering flips. -/
def okDown (T : LogGrowth) : Bool :=
  T.ok && decide (T.table.up = T.table.unit) && decide (T.table.unit ≤ T.table.down) &&
    logOK T.table.unit T.table.down T.w

end LogGrowth

/-! ### Cells -/

/-- The number `b` in front of everything: `a / b = 9216 * (1 + q ^ (R + 1)) ^ 9 * cap / 1000`. -/
def frontNum (R : RateTable) (T : GrowthTable) : ℕ := 9216 * (R.den ^ (R.high + 1) + R.num ^ (R.high + 1)) ^ 9 * T.cap

def frontDen (R : RateTable) : ℕ := 1000 * (R.den ^ (R.high + 1)) ^ 9

/-- An interval `(mid - half) / 100000 ≤ (k - 5) / (n - k + 5) ≤ (mid + half) / 100000`, with everything that is needed to
compare there. -/
structure Cell where
  /-- Numbers of the tables. -/
  rate : ℕ
  up : ℕ
  down : ℕ
  /-- Typical characters have at least `share / 1000 * n` raising flips. -/
  share : ℕ
  mid : ℕ
  half : ℕ
  /-- Bounds for `log p` and `log (1 - p)`, where `p = mid / 100000`. -/
  logP : ℤ
  logQ : ℤ
  /-- Where the tangents touch, with the logarithms there. -/
  slopeAt : ℕ
  logSlope : ℤ
  leavesAt : ℕ
  logLeaves : ℤ
  /-- Bounds for the logarithms of the constants in front. -/
  frontUp : ℤ
  frontDown : ℤ
  /-- Multipliers for the lower end, the upper end and the line, in hundredths. -/
  upMul : ℕ × ℕ × ℕ
  downMul : ℕ × ℕ × ℕ

/-- The condition `a n ≥ b k + c`. -/
structure Line where
  a : ℕ
  b : ℕ
  c : ℕ

namespace Cell

/-- The logarithm of the quotient of both sides, in units of `unitLog`, at most. -/
def total (C : Cell) (R : RateTable) (T : LogGrowth) (front : ℤ) (level : ℚ) (threshold : ℚ) (n k : ℚ) : ℚ :=
  front + (C.logSlope + 65537 * ((2 * (R.top + k * R.steep) / R.eps + 9) / C.slopeAt) - 65536) +
  n * T.g + (k + level) * T.z + threshold * n * T.w +
  (k - 5) * (-45426) + (k - 5) * C.logP + (n - 2 * (k - 5)) * C.logQ +
  65537 * ((C.half : ℚ) ^ 2 / (C.mid * (100000 - C.mid)) * (n - (k - 5))) +
  (C.logLeaves + 65537 * ((n - (k - 5) + 1) / C.leavesAt) - 65536)

/-- What the bounds of the cell and the line contribute. It is not negative. -/
def slack (C : Cell) (L : Line) (m : ℕ × ℕ × ℕ) (n k : ℚ) : ℚ :=
  m.1 / 100 * ((k - 5) - (C.mid - C.half) / 100000 * (n - (k - 5))) +
  m.2.1 / 100 * ((C.mid + C.half) / 100000 * (n - (k - 5)) - (k - 5)) + m.2.2 / 100 * (L.a * n - L.b * k - L.c)

/-- A linear function that is negative for all `n, k ≥ 0`. -/
def negOK (F : ℚ → ℚ → ℚ) : Bool :=
  decide (F 0 0 < 0) && decide (F 1 0 ≤ F 0 0) && decide (F 0 1 ≤ F 0 0)

def okWith (C : Cell) (L : Line) (R : RateTable) (Tu Td : LogGrowth) : Bool :=
  decide (R.num ≤ R.den) && decide (0 < C.share) && decide (0 < C.half) && decide (C.half < C.mid) &&
  decide (C.mid + C.half ≤ 50000) &&
  logOK C.mid 100000 C.logP && logOK (100000 - C.mid) 100000 C.logQ && logOK C.slopeAt 1 C.logSlope &&
  logOK C.leavesAt 1 C.logLeaves && logOK (frontNum R Tu.table) (frontDen R) C.frontUp &&
  logOK (frontNum R Td.table * 1000) (frontDen R * C.share) C.frontDown &&
  negOK (fun n k => C.total R Tu C.frontUp (R.high - 1) (C.share / 1000) n k + C.slack L C.upMul n k) &&
  negOK (fun n k => C.total R Td C.frontDown R.high (R.num / R.den * (C.share / 1000)) n k + C.slack L C.downMul n k)

theorem negOK_neg {F : ℚ → ℚ → ℚ} (h : negOK F = true) (hF : ∀ n k, F n k = F 0 0 + n * (F 1 0 - F 0 0) + k * (F 0 1 - F 0 0))
    {n k : ℚ} (hn : 0 ≤ n) (hk : 0 ≤ k) : F n k < 0 := by
  simp only [negOK, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 := mul_nonpos_of_nonneg_of_nonpos hn (sub_nonpos.2 h.1.2)
  have h2 := mul_nonpos_of_nonneg_of_nonpos hk (sub_nonpos.2 h.2)
  rw [hF]
  linarith [h.1.1]

theorem total_add_slack_linear (C : Cell) (L : Line) (R : RateTable) (T : LogGrowth) (front : ℤ) (level threshold : ℚ)
    (m : ℕ × ℕ × ℕ) (n k : ℚ) :
    C.total R T front level threshold n k + C.slack L m n k =
      (C.total R T front level threshold 0 0 + C.slack L m 0 0) +
      n * ((C.total R T front level threshold 1 0 + C.slack L m 1 0) -
        (C.total R T front level threshold 0 0 + C.slack L m 0 0)) +
      k * ((C.total R T front level threshold 0 1 + C.slack L m 0 1) -
        (C.total R T front level threshold 0 0 + C.slack L m 0 0)) := by
  unfold total slack
  ring

/-- The pair `n`, `k` lies in the cell. -/
def Holds (C : Cell) (n k : ℕ) : Prop :=
  (C.mid - C.half : ℤ) * (n - (k - 5)) ≤ 100000 * (k - 5) ∧ (100000 * (k - 5) : ℤ) ≤ (C.mid + C.half) * (n - (k - 5))

theorem total_neg {C : Cell} {L : Line} {R : RateTable} {T : LogGrowth} {front : ℤ} {level threshold : ℚ} {m : ℕ × ℕ × ℕ}
    (h : negOK (fun n k => C.total R T front level threshold n k + C.slack L m n k) = true) {n k : ℕ}
    (hC : C.Holds n k) (hL : L.b * k + L.c ≤ L.a * n) : C.total R T front level threshold n k < 0 := by
  have h1 := negOK_neg h (C.total_add_slack_linear L R T front level threshold m) (Nat.cast_nonneg n) (Nat.cast_nonneg k)
  have h2 : 0 ≤ C.slack L m n k := by
    have a1 : ((C.mid : ℚ) - C.half) * (n - (k - 5)) ≤ 100000 * (k - 5) := by exact_mod_cast hC.1
    have a2 : (100000 : ℚ) * (k - 5) ≤ (C.mid + C.half) * (n - (k - 5)) := by exact_mod_cast hC.2
    have a3 : (L.b : ℚ) * k + L.c ≤ L.a * n := by exact_mod_cast hL
    unfold slack
    refine add_nonneg (add_nonneg ?_ ?_) ?_ <;> refine mul_nonneg (by positivity) ?_ <;> linarith
  linarith

/-- **The comparison of logarithms.** -/
theorem log_lt_log_layer {C : Cell} {R : RateTable} {T : LogGrowth} {front : ℤ} {level threshold : ℚ} {n k : ℕ}
    (hk : 5 ≤ k) (hn : 2 * k ≤ n) (hC : C.Holds n k) (h0 : 0 < C.half) (h1 : C.half < C.mid) (h2 : C.mid + C.half ≤ 50000)
    (hP : logOK C.mid 100000 C.logP = true) (hQ : logOK (100000 - C.mid) 100000 C.logQ = true)
    (hS : logOK C.slopeAt 1 C.logSlope = true) (hN : logOK C.leavesAt 1 C.logLeaves = true)
    (htot : C.total R T front level threshold n k < 0) (hlev : 0 ≤ k + level) (hthr : 0 ≤ threshold)
    {φ z w g : ℝ} (hφ : φ ≤ front * unitLog) (hz : z ≤ T.z * unitLog) (hw : w ≤ T.w * unitLog) (hg : g ≤ T.g * unitLog) :
    φ + Real.log (2 * (R.top + k * R.steep) / R.eps + 9) + n * g + (k + level) * z + threshold * n * w <
      Real.log (layer n (k - 5)) := by
  have hu := unitLog_pos
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : 2 * (k : ℝ) ≤ n := by exact_mod_cast hn
  have hmid : (0 : ℝ) < C.mid := by exact_mod_cast (by omega : 0 < C.mid)
  have hmid1 : (C.mid : ℝ) < 100000 := by exact_mod_cast (by omega : C.mid < 100000)
  have hp : (0 : ℝ) < C.mid / 100000 := by positivity
  have hp1 : (C.mid : ℝ) / 100000 < 1 := by rw [div_lt_one (by norm_num)]; exact hmid1
  have hv : ((k - 5 : ℕ) : ℝ) = k - 5 := by rw [Nat.cast_sub hk]; norm_num
  have l1 := log_layer_ge (n := n) (v := k - 5) (by omega) (by omega) hp hp1
  rw [hv] at l1
  have hN0 : (0 : ℝ) < n - (k - 5) := by linarith
  have lP := log_le_of_logOK hP
  have lQ := log_le_of_logOK hQ
  have l2 := log_le_of_logOK (show logOK 1 2 (-45426) = true by decide +kernel)
  rw [Nat.cast_one, one_div, Real.log_inv] at l2
  rw [Nat.cast_sub (by omega), show ((100000 : ℕ) : ℝ) = 100000 by norm_num,
    show (100000 - C.mid : ℝ) / 100000 = 1 - C.mid / 100000 by field_simp] at lQ
  rw [show ((100000 : ℕ) : ℝ) = 100000 by norm_num] at lP
  have lS := log_le_tangent (x := 2 * (R.top + k * R.steep) / R.eps + 9) (by positivity) hS
  have lN := log_le_tangent (x := (n : ℝ) - (k - 5) + 1) (by linarith) hN
  -- the error of the entropy
  have lC : ((k : ℝ) - 5 - (n - (k - 5)) * (C.mid / 100000)) ^ 2 /
      ((n - (k - 5)) * (C.mid / 100000 * (1 - C.mid / 100000))) ≤
      65537 * ((C.half : ℝ) ^ 2 / (C.mid * (100000 - C.mid)) * (n - (k - 5))) * unitLog := by
    have a1 : ((C.mid : ℝ) - C.half) * (n - (k - 5)) ≤ 100000 * (k - 5) := by exact_mod_cast hC.1
    have a2 : (100000 : ℝ) * (k - 5) ≤ (C.mid + C.half) * (n - (k - 5)) := by exact_mod_cast hC.2
    have a3 : ((k : ℝ) - 5 - (n - (k - 5)) * (C.mid / 100000)) ^ 2 ≤ (C.half / 100000 * (n - (k - 5))) ^ 2 :=
      sq_le_sq' (by linarith) (by linarith)
    have hm : 0 < 1 - (C.mid : ℝ) / 100000 := by linarith
    have hm' : (0 : ℝ) < 100000 - C.mid := by linarith
    have a4 : (C.half / 100000 * (n - (k - 5) : ℝ)) ^ 2 / ((n - (k - 5)) * (C.mid / 100000 * (1 - C.mid / 100000))) =
        (C.half : ℝ) ^ 2 / (C.mid * (100000 - C.mid)) * (n - (k - 5)) := by
      field_simp
    have a5 : 0 ≤ (C.half : ℝ) ^ 2 / (C.mid * (100000 - C.mid)) * (n - (k - 5)) := by positivity
    refine (div_le_div_of_nonneg_right a3 (by positivity)).trans ?_
    rw [a4]
    linarith [mul_le_mul_of_nonneg_left one_le_unitLog a5]
  have htot' : (C.total R T front level threshold n k : ℝ) < 0 := by exact_mod_cast htot
  unfold total at htot'
  push_cast at htot'
  have hlev' : (0 : ℝ) ≤ k + level := by exact_mod_cast hlev
  have hthr' : (0 : ℝ) ≤ threshold * n := by
    have : (0 : ℝ) ≤ threshold := by exact_mod_cast hthr
    positivity
  have m1 := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) n)
  have m2 := mul_le_mul_of_nonneg_left hz hlev'
  have m3 := mul_le_mul_of_nonneg_left hw hthr'
  have m4 := mul_le_mul_of_nonneg_left lP (by linarith : (0 : ℝ) ≤ k - 5)
  have m5 := mul_le_mul_of_nonneg_left lQ (by linarith : (0 : ℝ) ≤ n - 2 * (k - 5))
  have m6 := mul_le_mul_of_nonneg_left l2 (by linarith : (0 : ℝ) ≤ k - 5)
  have m7 := mul_neg_of_neg_of_pos htot' hu
  push_cast at m6
  linarith

/-- What `okWith` gives for a tree. -/
theorem isUniqueMPTree {X : Type*} [Fintype X] (T : PhyloTree X) {C : Cell} {L : Line} {R : RateTable} {Tu Td : LogGrowth}
    (hR : R.ok = true) (hTu : Tu.okUp = true) (hTd : Td.okDown = true) (h : C.okWith L R Tu Td = true) {k : ℕ}
    (hk : 10 ≤ k) (hn : 2 * k ≤ Fintype.card X) (hC : C.Holds (Fintype.card X) k) (hL : L.b * k + L.c ≤ L.a * Fintype.card X) :
    T.IsUniqueMPTree (T.alignment k) := by
  classical
  simp only [okWith, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hq, hA⟩, h0⟩, h1⟩, h2⟩, hP⟩, hQ⟩, hS⟩, hN⟩, hFu⟩, hFd⟩, hnu⟩, hnd⟩ := h
  simp only [LogGrowth.okUp, LogGrowth.okDown, LogGrowth.ok, Bool.and_eq_true, decide_eq_true_eq] at hTu hTd
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨u1, u2⟩, u3⟩, u4⟩, u5⟩, u6⟩, u7⟩, u8⟩, u9⟩ := hTu
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨d1, d2⟩, d3⟩, d4⟩, d5⟩, d6⟩, d7⟩, d8⟩, d9⟩ := hTd
  have hok := hR
  simp only [RateTable.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  have hden : (0 : ℝ) < R.den := by exact_mod_cast hok.1.1.1.1.1.1.1.1.1.1.1
  have hH : 0 < R.high := hok.1.1.1.1.1.1.1.1.1.1.2
  clear hok
  have hX : 2 ≤ Fintype.card X := by omega
  have hnR : (0 : ℝ) < Fintype.card X := by exact_mod_cast (by omega : 0 < Fintype.card X)
  have hA' : (0 : ℝ) < (C.share : ℝ) / 1000 := by
    have : (0 : ℝ) < C.share := by exact_mod_cast hA
    positivity
  have flip_log : ∀ a b : ℝ, Real.log (a / b) = -Real.log (b / a) := fun a b => by rw [← Real.log_inv, inv_div]
  have hH' : (1 : ℚ) ≤ R.high := by exact_mod_cast hH
  -- both comparisons
  have cu := log_lt_log_layer (by omega) hn hC h0 h1 h2 hP hQ hS hN (total_neg hnu hC hL)
    (by have := Nat.cast_nonneg (α := ℚ) k; linarith) (by positivity) (log_le_of_logOK hFu) (log_le_of_logOK u2)
    (log_le_of_logOK u9) (log_le_of_logOK u3)
  have cd := log_lt_log_layer (by omega) hn hC h0 h1 h2 hP hQ hS hN (total_neg hnd hC hL)
    (by positivity) (by positivity) (log_le_of_logOK hFd) (log_le_of_logOK d2)
    (log_le_of_logOK d9) (log_le_of_logOK d3)
  rw [flip_log Tu.table.zDen, flip_log Tu.table.unit] at cu
  rw [flip_log Td.table.zDen, flip_log Td.table.unit] at cd
  push_cast at cu cd
  have hlay : (0 : ℝ) < layer (Fintype.card X) (k - 5) := by exact_mod_cast layer_pos (by omega)
  have capu : (0 : ℝ) < Tu.table.cap := by exact_mod_cast u5
  have capd : (0 : ℝ) < Td.table.cap := by exact_mod_cast d5
  have hC0 : (0 : ℝ) < C.share := by exact_mod_cast hA
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : ℝ, Γ = (1 + (R.num / R.den : ℝ) ^ (R.high + 1)) ^ 9 := ⟨_, rfl⟩
  have hΓ0 : 0 < Γ := by rw [hΓ]; positivity
  have hfront : ∀ G : GrowthTable, (frontNum R G : ℝ) / frontDen R = 9216 * Γ * (G.cap / 1000) := fun G => by
    rw [hΓ, frontNum, frontDen, div_pow, one_add_div (by positivity)]
    push_cast
    field_simp
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = 2 * (R.top + k * R.steep) / R.eps + 9 := ⟨_, rfl⟩
  have hY0 : 0 < Y := by rw [hY]; positivity
  rw [← hY] at cu cd
  have fu : (frontNum R Tu.table : ℝ) / frontDen R = 9216 * Γ * (Tu.table.cap / 1000) := hfront _
  have fd : (frontNum R Td.table : ℝ) * 1000 / (frontDen R * C.share) =
      9216 * Γ * (Td.table.cap / 1000) * (C.share / 1000 : ℝ)⁻¹ := by
    rw [← hfront]; field_simp
  rw [fu, Real.log_mul (by positivity) (by positivity)] at cu
  rw [fd, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)] at cd
  -- bounds for the exceptions
  let βu : ℝ := Real.log (Tu.table.cap / 1000) + Fintype.card X * Real.log (Tu.table.grow / Tu.table.growDen) -
    ((((k + R.high : ℕ) : ℝ) - 1) * Real.log (Tu.table.zNum / Tu.table.zDen) +
      (C.share / 1000 * Fintype.card X) * Real.log (Tu.table.up / Tu.table.unit))
  let βd : ℝ := Real.log (Td.table.cap / 1000) + Fintype.card X * Real.log (Td.table.grow / Td.table.growDen) -
    (((k + R.high : ℕ) : ℝ) * Real.log (Td.table.zNum / Td.table.zDen) +
      ((R.num / R.den : ℝ) * (C.share / 1000 * Fintype.card X)) * Real.log (Td.table.down / Td.table.unit))
  have hexp : ∀ {m : ℕ} {β : ℝ}, (0 < m → Real.log m ≤ β) → (m : ℝ) ≤ Real.exp β := fun {m β} hm => by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simpa using (Real.exp_pos β).le
    · rw [← Real.log_le_iff_le_exp (by exact_mod_cast h)]; exact hm h
  refine T.isUniqueMPTree_of_rare hk hX hR hq hA' (Real.exp_pos βu).le (Real.exp_pos βd).le
    (fun S => hexp fun hpos => Tu.table.log_card_up_le u1 u5 u6 u7 u8 u4 S hX hpos)
    (fun S => hexp fun hpos => Td.table.log_card_down_le d1 d5 d6 d7 d8 d4 S hX hpos) ?_
  rw [← hY, ← hΓ]
  have eu : 9216 * Γ * Y * Real.exp βu < layer (Fintype.card X) (k - 5) := by
    rw [← Real.log_lt_log_iff (by positivity) hlay, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul (by positivity) (by positivity)]
    refine lt_of_eq_of_lt ?_ cu
    simp only [βu]; push_cast; ring
  have ed : 9216 * Γ * Y * (Real.exp βd / (C.share / 1000)) < layer (Fintype.card X) (k - 5) := by
    rw [div_eq_mul_inv, ← Real.log_lt_log_iff (by positivity) hlay,
      Real.log_mul (x := 9216 * Γ * Y) (by positivity) (by positivity),
      Real.log_mul (x := 9216 * Γ) (by positivity) (by positivity),
      Real.log_mul (x := Real.exp βd) (by positivity) (by positivity), Real.log_exp]
    refine lt_of_eq_of_lt ?_ cd
    simp only [βd]; push_cast; ring
  linarith

end Cell

/-! ### Lists of cells -/

/-- The next cell begins before the last one ends. -/
def chainOK : List Cell → Bool
  | [] => true
  | [_] => true
  | C :: C' :: l => decide (C'.mid ≤ C.mid + C.half + C'.half) && chainOK (C' :: l)

theorem exists_holds {n k : ℕ} (hk : 5 ≤ k) (hn : 2 * k ≤ n) : ∀ (C : Cell) (l : List Cell), chainOK (C :: l) = true →
    (C.mid - C.half : ℤ) * (n - (k - 5)) ≤ 100000 * (k - 5) →
    (100000 * (k - 5) : ℤ) ≤ (((C :: l).getLast (by simp)).mid + ((C :: l).getLast (by simp)).half) * (n - (k - 5)) →
    ∃ C' ∈ C :: l, C'.Holds n k := by
  intro C l
  induction l generalizing C with
  | nil => intro _ h1 h2; exact ⟨C, by simp, h1, by simpa using h2⟩
  | cons C' l ih =>
    intro h h1 h2
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases le_total ((100000 : ℤ) * (k - 5)) ((C.mid + C.half) * (n - (k - 5))) with h3 | h3
    · exact ⟨C, by simp, h1, h3⟩
    · have h4 : (C'.mid - C'.half : ℤ) * (n - (k - 5)) ≤ (C.mid + C.half) * (n - (k - 5)) :=
        mul_le_mul_of_nonneg_right (by omega) (by omega)
      obtain ⟨D, hD, hD'⟩ := ih C' h.2 (h4.trans h3) (by simpa using h2)
      exact ⟨D, List.mem_cons_of_mem _ hD, hD'⟩

end Parsimony
