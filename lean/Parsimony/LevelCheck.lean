module

public import Parsimony.SeriesCone

/-!
# A checker for levels

Polynomials with integer coefficients are lists, constant coefficient first. All levels are multiples of one half and are
stored as twice their value.

* `baseOk p N`: a test that proves that the polynomial `p` has level `N / 2` (`baseOk_sound`). For small `k` it computes the
  number `cf (N / 2) k p` up to a positive factor, for large `k` it computes a polynomial in `k` whose value is this number up
  to a positive factor, and looks at the signs of its coefficients.
* `greedy p N`: a faster test, which is sufficient for most polynomials: it tries to write `p` as a sum of products of `z` and
  `1 + 2 z` that have the right levels (`greedy_sound`).
* `levOk`: one of the two tests succeeds, after removing zeros at the end of the list.
-/

@[expose] public section

namespace Parsimony.Series

/-! ### Polynomials as lists -/

/-- Integer polynomials. -/
abbrev Pl := List ℤ

/-- Sum. -/
def padd : Pl → Pl → Pl
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: padd p q

/-- Multiple by an integer. -/
def psmul (c : ℤ) (p : Pl) : Pl := p.map (c * ·)

/-- Product. -/
def pmul : Pl → Pl → Pl
  | [], _ => []
  | a :: p, q => padd (psmul a q) (0 :: pmul p q)

/-- All coefficients are zero. -/
def pzero (p : Pl) : Bool := p.all (· == 0)

/-- The two polynomials are equal. -/
def peq (p q : Pl) : Bool := pzero (padd p (psmul (-1) q))

section Eval

variable {R : Type*} [CommRing R] (x : R)

/-- The value at `x`. -/
def ev (x : R) : Pl → R
  | [] => 0
  | a :: p => (a : R) + x * ev x p

@[simp] theorem ev_nil : ev x [] = 0 := rfl
@[simp] theorem ev_cons (a : ℤ) (p : Pl) : ev x (a :: p) = (a : R) + x * ev x p := rfl

@[simp] theorem ev_padd : ∀ p q : Pl, ev x (padd p q) = ev x p + ev x q
  | [], q => by simp [padd]
  | a :: p, [] => by simp [padd]
  | a :: p, b :: q => by simp only [padd, ev_cons, ev_padd p q]; push_cast; ring

@[simp] theorem ev_psmul (c : ℤ) (p : Pl) : ev x (psmul c p) = c * ev x p := by
  induction p with
  | nil => simp [psmul]
  | cons a p ih =>
    rw [psmul, List.map_cons, ev_cons, show List.map (c * ·) p = psmul c p from rfl, ih, ev_cons]; push_cast; ring

@[simp] theorem ev_pmul (p q : Pl) : ev x (pmul p q) = ev x p * ev x q := by
  induction p with
  | nil => simp [pmul]
  | cons a p ih => rw [pmul, ev_padd, ev_psmul, ev_cons, ih, ev_cons]; push_cast; ring

theorem ev_of_pzero {p : Pl} (h : pzero p = true) : ev x p = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [pzero, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rw [ev_cons, ih (by simpa [pzero] using h.2), h.1]; simp

theorem ev_of_peq {p q : Pl} (h : peq p q = true) : ev x p = ev x q := by
  have := ev_of_pzero x h
  rw [ev_padd, ev_psmul] at this
  push_cast at this
  linear_combination this

end Eval

theorem ev_nonneg {p : Pl} (h : p.all (0 ≤ ·) = true) {x : ℚ} (hx : 0 ≤ x) : 0 ≤ ev x p := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 : (0 : ℚ) ≤ a := by exact_mod_cast h.1
    exact add_nonneg h1 (mul_nonneg hx (ih h.2))

/-! ### The test for one polynomial -/

open PowerSeries Finset

/-- The value of a polynomial as a power series. -/
noncomputable abbrev sv (p : Pl) : ℚ⟦X⟧ := ev (X : ℚ⟦X⟧) p

/-- The recursion behind `baseOk`, with `m` steps. The list `q` are the coefficients of `(1 - z) * p` that are still to come,
`i` is the index of the next one, `K` stands for `k` and is a polynomial, `d` is the product of `2 * (k - j)` for `j < i`, and
`g` is the sum so far. -/
def horner (N : ℤ) (K : Pl) : ℕ → Pl → ℕ → Pl → Pl → Pl
  | 0, _, _, _, g => g
  | m + 1, q, i, d, g =>
    horner N K m q.tail (i + 1) (pmul (padd K [-(i : ℤ)]) (psmul 2 d))
      (padd (psmul (q.headD 0) d) (pmul (padd (psmul 2 K) [4 * (i : ℤ) - 4 - N]) g))

theorem cf_eq_sum (N : ℚ) (k : ℕ) (p : Pl) : cf N k (sv p) =
    ∑ i ∈ range (k + 1), ((padd p (0 :: psmul (-1) p)).getD i 0 : ℚ) * coeff (k - i) (pw ((3 * k - 2 - N) / 2)) := by
  have h : ∀ (q : Pl) (i : ℕ), coeff i (sv q) = (q.getD i 0 : ℚ) := by
    intro q
    induction q with
    | nil => intro i; simp
    | cons a q ih =>
      rintro (_ | i)
      · simp
      · rw [sv, ev_cons, map_add, coeff_succ_X_mul, ih]
        rw [show ((a : ℤ) : ℚ⟦X⟧) = C (a : ℚ) by simp, coeff_C]
        simp
  have h1 : (1 - X) * pw ((3 * k - 2 - N) / 2) * sv p = sv (padd p (0 :: psmul (-1) p)) * pw ((3 * k - 2 - N) / 2) := by
    rw [sv, sv, ev_padd, ev_cons, ev_psmul]; push_cast; ring
  rw [cf, h1, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact sum_congr rfl fun i _ => by rw [h]

/-- What `horner` computes. Here `t j` are the coefficients of a power of `1 + 2 z`. -/
theorem horner_spec (N : ℤ) (K : Pl) (x : ℚ) (k : ℕ) (hK : ev x K = k) (t : ℕ → ℚ)
    (ht : ∀ j : ℕ, ((j : ℚ) + 1) * t (j + 1) = 2 * ((3 * k - 2 - (N : ℚ) / 2) / 2 - j) * t j) :
    ∀ (m : ℕ) (q : Pl) (i : ℕ) (d g : Pl) (s : ℚ), i + (m + 1) ≤ k + 1 → 0 < ev x d →
      s * ev x d = 2 * ((k : ℚ) + 1 - i) * t (k + 1 - i) * ev x g →
      ∃ D : ℚ, 0 < D ∧ (s + ∑ r ∈ range (m + 1), (q.getD r 0 : ℚ) * t (k - (i + r))) * D =
        t (k - (i + m)) * ev x (horner N K (m + 1) q i d g) := by
  intro m
  induction m with
  | zero =>
    intro q i d g s hi hd hs
    refine ⟨ev x d, hd, ?_⟩
    have h1 := ht (k - i)
    rw [show k - i + 1 = k + 1 - i by omega, Nat.cast_sub (by omega)] at h1
    have h0 : (q.getD 0 0 : ℚ) = q.headD 0 := by cases q <;> simp
    simp only [horner, zero_add, sum_range_one, add_zero, ev_padd, ev_pmul, ev_psmul, ev_cons, ev_nil, hK, h0]
    push_cast
    linear_combination hs + 2 * ev x g * h1
  | succ m ih =>
    intro q i d g s hi hd hs
    have h1 := ht (k - i)
    rw [show k - i + 1 = k + 1 - i by omega, Nat.cast_sub (by omega)] at h1
    have hki : (0 : ℚ) < k - i := by
      have : (i : ℚ) + 1 ≤ k := by exact_mod_cast (by omega : i + 1 ≤ k)
      linarith
    have h0 : (q.getD 0 0 : ℚ) = q.headD 0 := by cases q <;> simp
    obtain ⟨D, hD, h⟩ := ih q.tail (i + 1) (pmul (padd K [-(i : ℤ)]) (psmul 2 d))
      (padd (psmul (q.headD 0) d) (pmul (padd (psmul 2 K) [4 * (i : ℤ) - 4 - N]) g)) (s + (q.getD 0 0 : ℚ) * t (k - i)) (by omega)
      (by
        simp only [ev_padd, ev_pmul, ev_psmul, ev_cons, ev_nil, hK]
        push_cast
        have : (0 : ℚ) < ((k : ℚ) - i) * (2 * ev x d) := by positivity
        linarith)
      (by
        rw [h0, show k + 1 - (i + 1) = k - i by omega]
        simp only [ev_padd, ev_pmul, ev_psmul, ev_cons, ev_nil, hK]
        push_cast
        linear_combination 2 * ((k : ℚ) - i) * hs + 4 * ((k : ℚ) - i) * ev x g * h1)
    refine ⟨D, hD, ?_⟩
    rw [horner, show i + (m + 1) = i + 1 + m by omega, ← h, sum_range_succ' _ (m + 1)]
    have h2 : ∀ r, q.tail.getD r 0 = q.getD (r + 1) 0 := fun r => by cases q <;> simp
    simp only [h2, add_zero, show ∀ r, i + 1 + r = i + (r + 1) from fun r => by omega]
    ring

/-- All coefficients are nonnegative. -/
def pnn (p : Pl) : Bool := p.all (0 ≤ ·)

/-- The test that `p` has level `N / 2`. -/
def baseOk (p : Pl) (N : ℤ) : Bool :=
  let q := padd p (0 :: psmul (-1) p)
  let n := q.length
  decide (N ≤ 6 * n - 4) && pnn (horner N [(n : ℤ), 1] n q 0 [1] []) &&
    (List.range n).all fun k => pnn (horner N [(k : ℤ)] (k + 1) q 0 [1] [])

theorem baseOk_sound {p : Pl} {N : ℤ} (h : baseOk p N = true) : Lev ((N : ℚ) / 2) (sv p) := by
  intro k
  rw [cf_eq_sum]
  set q := padd p (0 :: psmul (-1) p) with hq
  simp only [baseOk, Bool.and_eq_true, decide_eq_true_eq, ← hq] at h
  obtain ⟨⟨hN, h1⟩, h2⟩ := h
  have hn : 1 ≤ q.length := by rw [hq]; cases p <;> simp [padd]
  set t : ℕ → ℚ := fun j => coeff j (pw ((3 * k - 2 - (N : ℚ) / 2) / 2)) with htd
  have ht := fun j => coeff_pw_succ ((3 * k - 2 - (N : ℚ) / 2) / 2) j
  by_cases hk : k < q.length
  · obtain ⟨D, hD, h3⟩ := horner_spec N [(k : ℤ)] 0 k (by simp) t ht k q 0 [1] [] 0 (by omega) (by simp) (by simp)
    have h4 : 0 ≤ ev (0 : ℚ) (horner N [(k : ℤ)] (k + 1) q 0 [1] []) :=
      ev_nonneg (List.all_eq_true.1 h2 k (List.mem_range.2 hk)) le_rfl
    simp only [zero_add, Nat.sub_self] at h3
    refine nonneg_of_mul_nonneg_left (b := D) ?_ hD
    rw [h3]
    exact mul_nonneg (by rw [htd]; simp [coeff_pw_zero]) h4
  · obtain ⟨m, hm⟩ : ∃ m, q.length = m + 1 := ⟨q.length - 1, by omega⟩
    obtain ⟨D, hD, h3⟩ := horner_spec N [(q.length : ℤ), 1] ((k : ℚ) - q.length) k (by simp) t ht m q 0 [1] [] 0 (by omega)
      (by simp) (by simp)
    have hx : (q.length : ℚ) ≤ k := by exact_mod_cast not_lt.1 hk
    rw [← hm] at h3
    have h4 := ev_nonneg h1 (x := (k : ℚ) - q.length) (by linarith)
    simp only [zero_add] at h3
    have h5 : ∑ i ∈ range (k + 1), (q.getD i 0 : ℚ) * t (k - i) = ∑ i ∈ range q.length, (q.getD i 0 : ℚ) * t (k - i) := by
      refine (sum_subset (range_mono (by omega)) fun i _ hi => ?_).symm
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hi)]; simp
    refine nonneg_of_mul_nonneg_left (b := D) ?_ hD
    refine le_of_le_of_eq ?_ (congrArg (· * D) h5).symm
    rw [h3]
    refine mul_nonneg (coeff_pw_nonneg _ ?_) h4
    have h6 : ((k - m : ℕ) : ℚ) = k - m := by rw [Nat.cast_sub (by omega)]
    have h7 : (q.length : ℚ) = m + 1 := by rw [hm]; push_cast; ring
    have h8 : (N : ℚ) ≤ 6 * q.length - 4 := by exact_mod_cast hN
    rw [h6]
    linarith

/-! ### The faster test -/

/-- The powers of `1 + 2 z` for small exponents, and `[]` for large ones. -/
def ptab : List Pl := [
  [1],
  [1, 2],
  [1, 4, 4],
  [1, 6, 12, 8],
  [1, 8, 24, 32, 16],
  [1, 10, 40, 80, 80, 32],
  [1, 12, 60, 160, 240, 192, 64],
  [1, 14, 84, 280, 560, 672, 448, 128],
  [1, 16, 112, 448, 1120, 1792, 1792, 1024, 256],
  [1, 18, 144, 672, 2016, 4032, 5376, 4608, 2304, 512],
  [1, 20, 180, 960, 3360, 8064, 13440, 15360, 11520, 5120, 1024],
  [1, 22, 220, 1320, 5280, 14784, 29568, 42240, 42240, 28160, 11264, 2048],
  [1, 24, 264, 1760, 7920, 25344, 59136, 101376, 126720, 112640, 67584, 24576, 4096],
  [1, 26, 312, 2288, 11440, 41184, 109824, 219648, 329472, 366080, 292864, 159744, 53248, 8192],
  [1, 28, 364, 2912, 16016, 64064, 192192, 439296, 768768, 1025024, 1025024, 745472, 372736, 114688, 16384],
  [1, 30, 420, 3640, 21840, 96096, 320320, 823680, 1647360, 2562560, 3075072, 2795520, 1863680, 860160, 245760, 32768],
    [1, 32, 480, 4480, 29120, 139776, 512512, 1464320, 3294720, 5857280, 8200192, 8945664, 7454720, 4587520, 1966080,
    524288, 65536],
    [1, 34, 544, 5440, 38080, 198016, 792064, 2489344, 6223360, 12446720, 19914752, 25346048, 25346048, 19496960,
    11141120, 4456448, 1114112, 131072],
    [1, 36, 612, 6528, 48960, 274176, 1188096, 4073472, 11202048, 24893440, 44808192, 65175552, 76038144, 70189056,
    50135040, 26738688, 10027008, 2359296, 262144],
    [1, 38, 684, 7752, 62016, 372096, 1736448, 6449664, 19348992, 47297536, 94595072, 154791936, 206389248, 222265344,
    190513152, 127008768, 63504384, 22413312, 4980736, 524288],
    [1, 40, 760, 9120, 77520, 496128, 2480640, 9922560, 32248320, 85995520, 189190144, 343982080, 515973120, 635043840,
    635043840, 508035072, 317521920, 149422080, 49807360, 10485760, 1048576],
    [1, 42, 840, 10640, 95760, 651168, 3472896, 14883840, 52093440, 150492160, 361181184, 722362368, 1203937280,
    1666990080, 1905131520, 1778122752, 1333592064, 784465920, 348651520, 110100480, 22020096, 2097152],
    [1, 44, 924, 12320, 117040, 842688, 4775232, 21829632, 81861120, 254679040, 662165504, 1444724736, 2648662016,
    4074864640, 5239111680, 5588385792, 4889837568, 3451650048, 1917583360, 807403520, 242221056, 46137344, 4194304],
    [1, 46, 1012, 14168, 141680, 1076768, 6460608, 31380096, 125520384, 418401280, 1171523584, 2769055744, 5538111488,
    9372188672, 13388840960, 16066609152, 16066609152, 13231325184, 8820883456, 4642570240, 1857028096, 530579456,
    96468992, 8388608],
    [1, 48, 1104, 16192, 170016, 1360128, 8614144, 44301312, 188280576, 669442048, 2008326144, 5112102912, 11076222976,
    20448411648, 32133218304, 42844291072, 48199827456, 45364543488, 35283533824, 22284337152, 11142168576, 4244635648,
    1157627904, 201326592, 16777216],
    [1, 50, 1200, 18400, 202400, 1700160, 11334400, 61529600, 276883200, 1046003200, 3347210240, 9128755200,
    21300428800, 42600857600, 73030041600, 107110727680, 133888409600, 141764198400, 126012620800, 92851404800,
    55710842880, 26528972800, 9646899200, 2516582400, 419430400, 33554432],
    [1, 52, 1300, 20800, 239200, 2104960, 14734720, 84198400, 399942400, 1599769600, 5439216640, 15823175680,
    39557939200, 85201715200, 158231756800, 253170810880, 348109864960, 409541017600, 409541017600, 344876646400,
    241413652480, 137950658560, 62704844800, 21810380800, 5452595200, 872415232, 67108864]]

/-- `T` lists `p, p * (1 + 2 z), …`. -/
def ptabOk : Pl → List Pl → Bool
  | _, [] => true
  | p, q :: T => peq p q && ptabOk (pmul [1, 2] q) T

theorem ptabOk_sound {p : Pl} {T : List Pl} (h : ptabOk p T = true) {i : ℕ} (hi : i < T.length) :
    sv (T.getD i []) = (1 + 2 * X) ^ i * sv p := by
  induction T generalizing p i with
  | nil => simp at hi
  | cons q T ih =>
    simp only [ptabOk, Bool.and_eq_true] at h
    have h1 := ev_of_peq (X : ℚ⟦X⟧) h.1
    cases i with
    | zero => simp [sv, h1]
    | succ i =>
      rw [List.getD_cons_succ, ih h.2 (by simpa using hi), sv, sv, ev_pmul, h1, pow_succ]
      simp only [ev_cons, ev_nil]; push_cast; ring

/-- Subtract multiples of `(2 + r z) * (1 + 2 z) ^ i`, always for the smallest power of `z`. -/
def greedy : ℕ → ℤ → Pl → Bool
  | 0, _, p => pzero p
  | _ + 1, _, [] => true
  | f + 1, N, c :: p =>
    if c = 0 then greedy f (N - 6) p else
      let m := N.toNat
      let Q := ptab.getD (m / 4) []
      decide (0 ≤ c) && decide (m / 4 < ptab.length) &&
        greedy f (N - 6) (padd (psmul 2 p) (psmul (-c) (pmul [2, ((m % 4 : ℕ) : ℤ)] Q).tail))

theorem lev_two_add (r : ℕ) (hr : r ≤ 4) : Lev ((r : ℚ) / 2) (2 + (r : ℚ⟦X⟧) * X) := by
  have h4 : (r : ℚ) ≤ 4 := by exact_mod_cast hr
  have h0 : (0 : ℚ) ≤ r := by positivity
  have := (lev_linear (g := (r : ℚ) / 2) (w := (r : ℚ) / 2) (by linarith) le_rfl (fun k => by
    have : (0 : ℚ) ≤ k := by positivity
    have h1 : 0 ≤ (r : ℚ) / 2 * (2 - r / 2) := mul_nonneg (by linarith) (by linarith)
    nlinarith [mul_nonneg this h1])).C_mul (c := 2) (by norm_num)
  convert this using 1
  rw [show (r : ℚ⟦X⟧) = C 2 * C ((r : ℚ) / 2) by rw [← map_mul, mul_div_cancel₀ _ two_ne_zero, map_natCast],
    show (C 2 : ℚ⟦X⟧) = 2 from map_ofNat C 2]
  ring

theorem lev_pow_two (i : ℕ) : Lev (2 * i) ((1 + 2 * X) ^ i) := by
  rw [← pw_nat, ← mul_one (pw i)]
  intro k
  rw [cf_pw_mul, show (2 * i - 2 * i : ℚ) = 0 by ring]
  exact lev_one k

theorem ptab_ok : ptabOk [1] ptab = true := by decide +kernel

theorem greedy_sound : ∀ (f : ℕ) (N : ℤ) (p : Pl), greedy f N p = true → Lev ((N : ℚ) / 2) (sv p) := by
  intro f
  induction f with
  | zero => intro N p h; rw [sv, ev_of_pzero _ h]; exact Lev.zero _
  | succ f ih =>
    rintro N (_ | ⟨c, p⟩) h
    · exact Lev.zero _
    · rw [greedy] at h
      have h6 : ((N : ℚ) / 2) = ((N - 6 : ℤ) : ℚ) / 2 + 3 := by push_cast; ring
      split at h
      · next hc =>
        rw [sv, ev_cons, hc, Int.cast_zero, zero_add, h6, lev_X_mul]
        exact ih _ _ h
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨hc, hm⟩, h⟩ := h
        set m := N.toNat with hmd
        have h1 := lev_X_mul.2 (ih _ _ h)
        rw [← h6] at h1
        have h2 := ptabOk_sound ptab_ok hm
        set Q := ptab.getD (m / 4) []
        have h3 : ∀ q : Pl, X * sv q.tail = sv q - (q.headD 0 : ℚ⟦X⟧) := fun q => by cases q <;> simp
        have h4 := ((lev_two_add (m % 4) (by omega)).mul (lev_pow_two (m / 4))).C_mul (c := (c : ℚ)) (by exact_mod_cast hc)
        have h5 : (N : ℚ) / 2 ≤ ((m % 4 : ℕ) : ℚ) / 2 + 2 * ((m / 4 : ℕ) : ℚ) := by
          have : N ≤ ((m % 4 : ℕ) : ℤ) + 4 * ((m / 4 : ℕ) : ℤ) := by omega
          have := (Int.cast_le (R := ℚ)).2 this
          simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] at this
          linarith
        have h7 := h1.add (h4.mono h5)
        refine Lev.of_C_mul (c := 2) (by norm_num) ?_
        convert h7 using 1
        have h8 : (((pmul [2, ((m % 4 : ℕ) : ℤ)] Q).headD 0 : ℤ) : ℚ⟦X⟧) = 2 := by
          have h9 := congrArg (coeff 0) h2
          have h10 : ∀ q : Pl, coeff 0 (sv q) = (q.headD 0 : ℚ) := fun q => by cases q <;> simp
          rw [h10, coeff_zero_mul'] at h9
          have h11 : Q.headD 0 = 1 := by
            have : (Q.headD 0 : ℚ) = 1 := by rw [h9]; simp
            exact_mod_cast this
          cases hQ : Q with
          | nil => rw [hQ] at h11; simp at h11
          | cons a q => rw [hQ] at h11; simp at h11; subst h11; cases q <;> simp [pmul, psmul, padd]
        rw [show (C 2 : ℚ⟦X⟧) = 2 from map_ofNat C 2, sv, sv, ev_cons, ev_padd, ev_psmul, ev_psmul, mul_add X, mul_left_comm X,
          mul_left_comm X, h3, h8, sv, ev_pmul, show ev X Q = _ from h2]
        rw [show C (c : ℚ) = ((c : ℤ) : ℚ⟦X⟧) by simp]
        simp only [ev_cons, ev_nil, Int.cast_natCast, Int.cast_ofNat, Int.cast_neg]
        ring

/-- A new first coefficient, but no zero polynomial. -/
def tcons (a : ℤ) : Pl → Pl
  | [] => if a = 0 then [] else [a]
  | b :: q => a :: b :: q

/-- Removes zeros at the end. -/
def ptrim : Pl → Pl
  | [] => []
  | a :: p => tcons a (ptrim p)

theorem sv_ptrim (p : Pl) : sv (ptrim p) = sv p := by
  have key : ∀ a q, sv (tcons a q) = sv (a :: q) := by
    rintro a (_ | ⟨b, q⟩)
    · by_cases h : a = 0 <;> simp [tcons, h]
    · rfl
  induction p with
  | nil => rfl
  | cons a p ih => rw [ptrim, key, sv, sv, ev_cons, ev_cons, show ev X (ptrim p) = _ from ih]

/-- One of the two tests succeeds. -/
def levOk (p : Pl) (N : ℤ) : Bool := match ptrim p with
  | q => greedy (q.length + 1) N q || baseOk q N

theorem levOk_sound {p : Pl} {N : ℤ} (h : levOk p N = true) : Lev ((N : ℚ) / 2) (sv p) := by
  rw [← sv_ptrim]
  simp only [levOk, Bool.or_eq_true] at h
  exact h.elim (greedy_sound _ _ _) baseOk_sound

end Parsimony.Series
