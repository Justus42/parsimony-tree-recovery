module

public import Parsimony.FixedPair
public import Parsimony.Packing
public import Mathlib.Data.ZMod.Basic

/-!
# Testing P* for many pairs of trees at once

`J` is a list of pairs of trees, and `g j` is a polynomial for each of them. The kernel only knows one natural number `x`
which holds all coefficients of all these polynomials (`Rep₀`). `testOk` tests all conditions of `pStar_of_rows` for all
`j` with one bitwise operation, and `pStar_of_testOk` says that the test is right.
-/

@[expose] public section

namespace Parsimony

open Polynomial Finset

/-! ## More on packing -/

theorem packInt_append (B : ℤ) (l l' : List ℤ) : packInt B (l ++ l') = packInt B l + B ^ l.length * packInt B l' := by
  induction l with
  | nil => simp [packInt]
  | cons p l ih => simp only [List.cons_append, packInt, ih, List.length_cons, pow_succ]; ring

theorem packInt_mem {B : ℤ} (hB : 0 < B) : ∀ l : List ℤ, (∀ v ∈ l, 0 ≤ v ∧ v < B) →
    0 ≤ packInt B l ∧ packInt B l < B ^ l.length
  | [], _ => by simp [packInt]
  | v :: l, h => by
    obtain ⟨h1, h2⟩ := packInt_mem hB l fun v hv => h v (List.mem_cons_of_mem _ hv)
    obtain ⟨h3, h4⟩ := h v List.mem_cons_self
    rw [packInt, List.length_cons, pow_succ]
    refine ⟨by positivity, ?_⟩
    have : B * (packInt B l + 1) ≤ B * B ^ l.length := mul_le_mul_of_nonneg_left h2 hB.le
    linarith

/-- Packing in two steps. -/
theorem packInt_flatMap {ι : Type*} (B : ℤ) (J : List ι) (r : ℕ → ι → ℤ) (R : ℕ) :
    packInt B ((List.range R).flatMap fun q => J.map (r q)) =
      ∑ q ∈ range R, packInt B (J.map (r q)) * (B ^ J.length) ^ q := by
  have hl : ∀ R, ((List.range R).flatMap fun q => J.map (r q)).length = J.length * R := fun R => by
    simp [List.length_flatMap, mul_comm]
  induction R with
  | zero => simp [packInt]
  | succ R ih =>
    rw [List.range_succ, List.flatMap_append, packInt_append, ih, hl, Finset.sum_range_succ, pow_mul]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    ring

/-- `a₀ + Z a₁ + Z² a₂ + ⋯` for natural numbers. -/
def packN (Z : ℕ) (l : List ℕ) : ℕ := List.rec 0 (fun a _ r => Nat.add a (Nat.mul Z r)) l

theorem packN_eq (Z : ℕ) : ∀ l : List ℕ, packN Z l = ∑ q ∈ range l.length, l.getD q 0 * Z ^ q
  | [] => rfl
  | a :: l => by
    change a + Z * packN Z l = _
    rw [packN_eq Z l, List.length_cons, Finset.sum_range_succ', Finset.mul_sum, add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
    congr 1
    exact Finset.sum_congr rfl fun q _ => by ring

/-- The sum of the products of the entries of `cs` with the digits of `X` in base `Z`. -/
def dot (Z : ℕ) (cs : List ℕ) (X acc : ℕ) : ℕ :=
  List.rec (fun _ acc => acc) (fun c _ ih X acc => ih (Nat.div X Z) (Nat.add acc (Nat.mul c (Nat.mod X Z)))) cs X acc

theorem dot_spec {Z : ℕ} : ∀ (cs : List ℕ) (m : ℕ) (u : ℕ → ℕ) (X acc : ℕ), cs.length ≤ m → (∀ i, u i < Z) →
    X = ∑ i ∈ range m, u i * Z ^ i → dot Z cs X acc = acc + ∑ i ∈ range cs.length, u i * cs.getD i 0
  | [], _, _, _, _, _, _, _ => rfl
  | c :: cs, 0, _, _, _, h, _, _ => absurd h (by simp)
  | c :: cs, m + 1, u, X, acc, h, hu, hX => by
    have hZ : 0 < Z := (Nat.zero_le _).trans_lt (hu 0)
    have h1 : X = u 0 + Z * ∑ i ∈ range m, u (i + 1) * Z ^ i := by
      rw [hX, Finset.sum_range_succ', Finset.mul_sum, add_comm]
      simp only [pow_zero, mul_one]
      congr 1
      exact Finset.sum_congr rfl fun q _ => by ring
    have h2 : X % Z = u 0 := by rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hu 0)]
    have h3 : X / Z = ∑ i ∈ range m, u (i + 1) * Z ^ i := by
      rw [h1, Nat.add_mul_div_left _ _ hZ, Nat.div_eq_of_lt (hu 0), Nat.zero_add]
    change dot Z cs (X / Z) (acc + c * (X % Z)) = _
    rw [dot_spec cs m (fun i => u (i + 1)) _ _ (by simpa using h) (fun i => hu _) h3, h2, List.length_cons,
      Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

theorem packInt_sum {ι κ : Type*} (B : ℤ) (J : List ι) (S : Finset κ) (c : κ → ℤ) (g : κ → ι → ℤ) :
    packInt B (J.map fun j => ∑ i ∈ S, g i j * c i) = ∑ i ∈ S, packInt B (J.map (g i)) * c i := by
  induction J with
  | nil => simp [packInt]
  | cons j J ih =>
    simp only [List.map_cons, packInt, ih, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring

/-! ## Numbers that hold many polynomials -/

section Rep

variable {ι : Type*} (J : List ι) (w D : ℕ)

/-- Fields of `w + 1` bits, one for each pair of trees; `base` is the room for one coefficient of all polynomials. -/
def base (w n : ℕ) : ℕ := 2 ^ ((w + 1) * n)

theorem base_cast (w n : ℕ) : ((base w n : ℕ) : ℤ) = (2 ^ (w + 1)) ^ n := by rw [base, pow_mul]; push_cast; rfl

/-- `x` holds the polynomials `g j`; their degrees are at most `d`, their coefficients at most `b`. -/
def Rep₀ (g : ι → ℤ[X]) (x d b : ℕ) : Prop :=
  (∀ j ∈ J, (g j).natDegree ≤ d) ∧ (∀ j ∈ J, ∀ i, |(g j).coeff i| ≤ b) ∧
    ((x : ℕ) : ZMod (base w J.length ^ D)) =
      (((packPoly (2 ^ (w + 1)) (J.map g)).eval (base w J.length : ℤ) : ℤ) : ZMod (base w J.length ^ D))

/-- The coefficients number `i`, made nonnegative. -/
def field (g : ι → ℤ[X]) (i : ℕ) : ℤ := packInt (2 ^ (w + 1)) (J.map fun j => (g j).coeff i + 2 ^ w)

theorem packInt_zero (B : ℤ) : packInt B (J.map fun _ => 0) = 0 := by
  induction J with
  | nil => rfl
  | cons j J ih => rw [List.map_cons, packInt, ih, mul_zero, add_zero]

/-- A constant in all fields. -/
theorem packInt_const (B c : ℤ) : packInt B (J.map fun _ => c) = c * packInt B (J.map fun _ => 1) := by
  have := packInt_add_mul B J c (fun _ => 0) (fun _ => 1)
  simp only [zero_add, mul_one] at this
  rw [this, packInt_zero, zero_add]

variable {J w D}

theorem field_mem {g : ι → ℤ[X]} {b : ℕ} (hb : b < 2 ^ w) (hg : ∀ j ∈ J, ∀ i, |(g j).coeff i| ≤ b) (i : ℕ) :
    0 ≤ field J w g i ∧ field J w g i < base w J.length := by
  have := packInt_mem (B := 2 ^ (w + 1)) (by positivity) (J.map fun j => (g j).coeff i + 2 ^ w) (by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hv
    have h1 := abs_le.1 (hg j hj i)
    have h2 : (b : ℤ) < 2 ^ w := by exact_mod_cast hb
    rw [pow_succ]
    constructor <;> linarith)
  rwa [List.length_map, ← base_cast] at this

theorem Rep₀.digits {g : ι → ℤ[X]} {x d b : ℕ} (h : Rep₀ J w D g x d b) (hd : d < D) (hb : b < 2 ^ w) :
    (x + 2 ^ w * ones (w + 1) (J.length * D)) % base w J.length ^ D =
      ∑ i ∈ range D, (field J w g i).toNat * base w J.length ^ i := by
  obtain ⟨h1, h2, h3⟩ := h
  set Z := base w J.length with hZ
  have hu := field_mem hb h2
  have hu' : ∀ i, (field J w g i).toNat < Z := fun i => by
    have := (hu i).2; zify; rw [Int.toNat_of_nonneg (hu i).1]; exact this
  have hlt : ∑ i ∈ range D, (field J w g i).toNat * Z ^ i < Z ^ D := by
    clear hd h3
    induction D with
    | zero => simp
    | succ D ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have : ((field J w g D).toNat + 1) * Z ^ D ≤ Z * Z ^ D := Nat.mul_le_mul_right _ (hu' D)
      linarith
  rw [← Nat.mod_eq_of_lt hlt]
  refine (ZMod.natCast_eq_natCast_iff _ _ _).1 ?_
  have hdeg : (packPoly (2 ^ (w + 1)) (J.map g)).natDegree < D := by
    refine lt_of_le_of_lt (natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_) hd
    rw [coeff_packPoly, List.map_map]
    have : J.map ((fun p : ℤ[X] => p.coeff i) ∘ g) = J.map fun _ => 0 :=
      List.map_congr_left fun j hj => coeff_eq_zero_of_natDegree_lt ((h1 j hj).trans_lt hi)
    rw [this, packInt_const]; ring
  have h4 : ((∑ i ∈ range D, (field J w g i).toNat * Z ^ i : ℕ) : ℤ) =
      (packPoly (2 ^ (w + 1)) (J.map g)).eval (Z : ℤ) + (2 ^ w * ones (w + 1) (J.length * D) : ℕ) := by
    have h5 : (ones (w + 1) (J.length * D) : ℤ) =
        ∑ i ∈ range D, packInt (2 ^ (w + 1)) (J.map fun _ => 1) * ((2 ^ (w + 1)) ^ J.length) ^ i := by
      rw [← packInt_flatMap, show J.length * D = ((List.range D).flatMap fun _ => J).length by
        simp [List.length_flatMap, mul_comm], ones_eq_packInt (by omega), List.map_flatMap]
    rw [eval_eq_sum_range' hdeg]
    push_cast
    rw [h5, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Int.toNat_of_nonneg (hu i).1, field, hZ, base_cast, coeff_packPoly, List.map_map]
    have := packInt_add_mul (2 ^ (w + 1)) J (2 ^ w) (fun j => (g j).coeff i) (fun _ => 1)
    simp only [mul_one] at this
    rw [this, add_mul, mul_assoc]; rfl
  have h6 := congrArg (Int.cast : ℤ → ZMod (Z ^ D)) h4
  push_cast at h6 ⊢
  rw [h6, h3]

end Rep

/-! ## The test -/

/-- Entrywise sum. -/
def addList (l l' : List ℕ) : List ℕ := List.zipWith Nat.add l l'

theorem addList_spec {l l' : List ℕ} {n : ℕ} (h : l.length = n) (h' : l'.length = n) :
    (addList l l').length = n ∧ ∀ q, (addList l l').getD q 0 = l.getD q 0 + l'.getD q 0 := by
  refine ⟨by simp [addList, h, h'], fun q => ?_⟩
  by_cases hq : q < n
  · rw [List.getD_eq_getElem _ _ (by simp [addList, h, h', hq]), List.getD_eq_getElem _ _ (by omega),
      List.getD_eq_getElem _ _ (by omega)]
    simp [addList]
  · rw [List.getD_eq_default _ _ (by simp [addList, h, h']; omega), List.getD_eq_default _ _ (by omega),
      List.getD_eq_default _ _ (by omega)]

/-- The sums of the weights in each row, over the first `i` columns. -/
def rowSums (L K n : ℕ) : ℕ → List ℕ
  | 0 => List.replicate (numRows L K) 0
  | i + 1 => addList (col L K n i) (rowSums L K n i)

theorem rowSums_spec {L K : ℕ} (n : ℕ) (hLK : L ≤ K) : ∀ i ≤ L, (rowSums L K n i).length = numRows L K ∧
    ∀ q, (rowSums L K n i).getD q 0 = ∑ i ∈ range i, (col L K n i).getD q 0
  | 0, _ => by
    refine ⟨by simp [rowSums], fun q => ?_⟩
    rw [rowSums, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl
  | i + 1, hi => by
    obtain ⟨h1, h2⟩ := rowSums_spec n hLK i (by omega)
    obtain ⟨h5, h6⟩ := addList_spec (length_col (L := L) (K := K) (i := i) n (by omega)) h1
    exact ⟨h5, fun q => by rw [rowSums, h6, h2, Finset.sum_range_succ, add_comm]⟩

/-- The largest entry. -/
def maxList (l : List ℕ) : ℕ := l.foldr Nat.max 0

theorem getD_le_maxList : ∀ (l : List ℕ) (q : ℕ), l.getD q 0 ≤ maxList l
  | [], q => by simp [maxList]
  | a :: l, 0 => le_max_left _ _
  | a :: l, q + 1 => by rw [List.getD_cons_succ]; exact (getD_le_maxList l q).trans (le_max_right _ _)

theorem strict_le_one (L K : ℕ) : ∀ x ∈ strict L K, x ≤ 1 := by
  intro x hx
  simp only [strict, List.mem_append, List.mem_cons, List.mem_replicate] at hx
  omega

/-- What is subtracted from the fields: the part that comes from making the coefficients nonnegative, and 1 in the
strict rows. -/
def corr (w m L K n : ℕ) : ℕ :=
  packN (base w m) ((List.zipWith (fun r s => Nat.mul (ones (w + 1) m) (Nat.add (Nat.mul (2 ^ w) r) s)) (rowSums L K n L)
    (strict L K)))

def packedCol (w m L K n : ℕ) : List ℕ := (List.range L).map fun i => packN (base w m) (col L K n i)

/-- The highest bit of each field. -/
def high (w m R : ℕ) : ℕ := 2 ^ w * ones (w + 1) (m * R)

/-- The test for all conditions of `pStar_of_rows` and all `m` pairs of trees at once, for trees with `n` leaves and
polynomials of degree `d < L`. -/
def testOk (w m D L K n x d b : ℕ) : Bool :=
  Nat.ble 1 K && Nat.ble L K && Nat.ble n (K + 3) && Nat.ble L D && Nat.blt d L && Nat.blt b (2 ^ w) &&
    Nat.blt (b * maxList (rowSums L K n L) + 1) (2 ^ w) &&
      Nat.beq (Nat.land (Nat.sub
        (dot (base w m) (packedCol w m L K n) (Nat.mod (Nat.add x (high w m D)) (base w m ^ D))
          (high w m (numRows L K))) (corr w m L K n)) (high w m (numRows L K))) (high w m (numRows L K))

theorem pStar_of_testOk {ι : Type*} {J : List ι} {w D L K n x d b : ℕ} {g : ι → ℤ[X]}
    (h : testOk w J.length D L K n x d b = true) (hg : Rep₀ J w D g x d b) :
    ∀ j ∈ J, (g j).coeff 0 = 0 → PStar (g j) n := by
  simp only [testOk, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hK, hLK⟩, hKn⟩, hLD⟩, hd⟩, hb⟩, hS⟩, ht⟩ := h
  have ht := Nat.eq_of_beq_eq_true ht
  have e0 : Nat.mod (Nat.add x (high w J.length D)) (base w J.length ^ D) = _ := hg.digits (by omega) hb
  obtain ⟨d0, c0, -⟩ := hg
  set Z := base w J.length with hZ
  set R := numRows L K with hR
  set S := maxList (rowSums L K n L) with hS'
  obtain ⟨r1, r2⟩ := rowSums_spec n hLK L le_rfl
  have lt : ∀ i, (field J w g i).toNat < Z := fun i => by
    have := field_mem hb c0 i; zify; rw [Int.toNat_of_nonneg this.1]; exact this.2
  -- the value of a row for the pair `j`, minus 1 if it has to be positive
  set v : ℕ → ι → ℤ := fun q j => rowVal L K n (g j).coeff q - (strict L K).getD q 0 with hv
  have hvb : ∀ q, ∀ j ∈ J, |v q j| < 2 ^ w := by
    intro q j hj
    have k1 : |rowVal L K n (g j).coeff q| ≤ b * (rowSums L K n L).getD q 0 := by
      rw [r2, rowVal]
      push_cast
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_right (c0 j hj i) (by positivity)
    have k2 : (b * (rowSums L K n L).getD q 0 : ℤ) ≤ b * S := by
      exact_mod_cast Nat.mul_le_mul_left b (getD_le_maxList _ q)
    have k3 : (strict L K).getD q 0 ≤ 1 := by
      by_cases hq : q < (strict L K).length
      · rw [List.getD_eq_getElem _ _ hq]
        exact strict_le_one L K _ (List.getElem_mem hq)
      · rw [List.getD_eq_default _ _ (by omega)]; omega
    have k4 : (b * S + 1 : ℤ) < 2 ^ w := by exact_mod_cast hS
    have k5 : ((strict L K).getD q 0 : ℤ) ≤ 1 := by exact_mod_cast k3
    have k6 : (0 : ℤ) ≤ (strict L K).getD q 0 := by positivity
    rw [hv]
    have := abs_le.1 k1
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  -- the number in the test
  have hy : ∀ i < L, (packedCol w J.length L K n).getD i 0 = ∑ q ∈ range R, (col L K n i).getD q 0 * Z ^ q := fun i hi => by
    rw [packedCol, getD_map_range _ hi, packN_eq, length_col n (by omega)]
  have hc : (corr w J.length L K n : ℤ) = ∑ q ∈ range R, packInt (2 ^ (w + 1)) (J.map fun _ => 1) *
      (2 ^ w * (rowSums L K n L).getD q 0 + (strict L K).getD q 0) * (Z : ℤ) ^ q := by
    have hl : (List.zipWith (fun r s => Nat.mul (ones (w + 1) J.length) (Nat.add (Nat.mul (2 ^ w) r) s)) (rowSums L K n L)
        (strict L K)).length = R := by simp [r1, length_strict, hR]
    rw [corr, packN_eq, hl]
    push_cast
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq := Finset.mem_range.1 hq
    rw [List.getD_eq_getElem _ _ (by omega), List.getElem_zipWith, List.getD_eq_getElem _ _ (by omega),
      List.getD_eq_getElem _ _ (by rw [length_strict]; omega), ← ones_eq_packInt (by omega)]
    simp only [Nat.mul_eq, Nat.add_eq]
    push_cast; rfl
  have hh : (high w J.length R : ℤ) = ∑ q ∈ range R, 2 ^ w * packInt (2 ^ (w + 1)) (J.map fun _ => 1) * (Z : ℤ) ^ q := by
    rw [high, show J.length * R = ((List.range R).flatMap fun _ => J).length by
      simp [List.length_flatMap, mul_comm]]
    push_cast
    rw [ones_eq_packInt (by omega), List.map_flatMap, packInt_flatMap, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by rw [hZ, base_cast]; ring
  set V := dot Z (packedCol w J.length L K n) (Nat.mod (Nat.add x (high w J.length D)) (Z ^ D)) (high w J.length R) with hV
  have hV1 : (V : ℤ) = high w J.length R + ∑ q ∈ range R, packInt (2 ^ (w + 1)) (J.map fun j =>
      ∑ i ∈ range L, ((g j).coeff i + 2 ^ w) * (col L K n i).getD q 0) * (Z : ℤ) ^ q := by
    rw [hV, dot_spec _ D _ _ _ (by simp [packedCol, hLD]) lt e0,
      show (packedCol w J.length L K n).length = L by simp [packedCol]]
    push_cast
    congr 1
    have k1 : ∀ i ∈ range L, ((field J w g i).toNat : ℤ) * ((packedCol w J.length L K n).getD i 0 : ℤ) =
        ∑ q ∈ range R, (field J w g i * (col L K n i).getD q 0) * (Z : ℤ) ^ q := by
      intro i hi
      have hi := Finset.mem_range.1 hi
      rw [Int.toNat_of_nonneg (field_mem hb c0 i).1, hy i hi]
      push_cast
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    rw [Finset.sum_congr rfl k1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [packInt_sum, Finset.sum_mul]
    rfl
  set l := (List.range R).flatMap fun q => J.map (v q) with hl
  have hlen : l.length = J.length * R := by simp [hl, List.length_flatMap, mul_comm]
  have hV2 : (V : ℤ) = packInt (2 ^ (w + 1)) l + high w J.length R + corr w J.length L K n := by
    rw [hV1, hl, packInt_flatMap, hc, add_right_comm, add_comm, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hZ, base_cast, ← add_mul]
    congr 1
    have := packInt_add_mul (2 ^ (w + 1)) J (2 ^ w * (rowSums L K n L).getD q 0 + (strict L K).getD q 0) (v q) fun _ => 1
    rw [mul_comm (packInt _ _), ← this]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    simp only [hv]
    rw [r2, rowVal]
    push_cast
    rw [Finset.mul_sum, mul_one, add_comm (∑ i ∈ range L, _ : ℤ) (((strict L K).getD q 0 : ℕ) : ℤ), ← add_assoc,
      sub_add_cancel, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hfield : ∀ x ∈ l, 2 * |x| < 2 ^ (w + 1) := by
    intro x hx
    obtain ⟨q, -, hq⟩ := List.mem_flatMap.1 hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hq
    rw [pow_succ]; linarith [hvb q j hj]
  obtain ⟨p1, p2⟩ := nonneg_of_land l hfield
  rw [hlen] at p1 p2
  have hV3 : V - corr w J.length L K n =
      (packInt (2 ^ (w + 1)) l + (2 ^ w * ones (w + 1) (J.length * R) : ℕ)).toNat := by
    have : (V : ℤ) = (packInt (2 ^ (w + 1)) l + (2 ^ w * ones (w + 1) (J.length * R) : ℕ)) + corr w J.length L K n := hV2
    omega
  have hall := p2 (by rw [← hV3]; exact ht)
  intro j hj hg0
  refine pStar_of_rows (g j) hg0 hK hLK hKn ((d0 j hj).trans_lt hd) fun q hq => ?_
  exact hall _ (List.mem_flatMap.2 ⟨q, List.mem_range.2 hq, List.mem_map.2 ⟨j, hj, rfl⟩⟩)

end Parsimony
