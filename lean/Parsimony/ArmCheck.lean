module

public import Parsimony.LevelCheck

/-!
# Five polynomials for an arm, and a checker for their levels

An arm is a list of block sizes. It enters the count of characters through five polynomials `D, g, b, k, e` (`V5`), which are
computed one block after the other: `M` is the effect of a block of size 1, and `blk x y` that of a block for which `x`
characters give a fixed state and `y` characters leave the state open.

`Cert.ok` checks that a list of certificates proves levels of linear forms (`V5 Pl`) in these five polynomials for all arms with
`a` blocks of size 1 and `b` blocks of size 2 (`Table.holds`); `HoldsAll.of_blocks` then gives all arms with blocks of
any size.
-/

@[expose] public section

namespace Parsimony.Series

open PowerSeries

/-- Five values. -/
@[ext] structure V5 (α : Type*) where
  /-- The first value. -/
  D : α
  /-- The second value. -/
  g : α
  /-- The third value. -/
  b : α
  /-- The fourth value. -/
  k : α
  /-- The fifth value. -/
  e : α

namespace V5

section Ring

variable {R : Type*} [CommRing R] (z : R)

/-- The empty arm. -/
def nil : V5 R := ⟨1, 0, 0, 0, 0⟩

/-- Another block of size 1. -/
def M (v : V5 R) : V5 R := ⟨z * v.g, v.D, v.b + z * v.e + v.g, v.k + z * v.e, v.b + v.k⟩

/-- Another block, with the numbers `x` and `y`. -/
def blk (x y : R) (v : V5 R) : V5 R :=
  ⟨y * v.D + x * (M z v).D, y * v.g + x * (M z v).g, y * v.b + x * (M z v).b, y * v.k + x * (M z v).k, y * v.e + x * (M z v).e⟩

/-- Another block of size 2. -/
def M2 (v : V5 R) : V5 R := blk z 1 (2 * z) v

/-- The value of a linear form. -/
def val (F : V5 Pl) (v : V5 R) : R := ev z F.D * v.D + ev z F.g * v.g + ev z F.b * v.b + ev z F.k * v.k + ev z F.e * v.e

/-- `a` blocks of size 1 and `b` blocks of size 2. -/
def arm (a b : ℕ) : V5 R := (M2 z)^[b] ((M z)^[a] nil)

theorem M_blk (x y : R) (v : V5 R) : M z (blk z x y v) = blk z x y (M z v) := by
  ext <;> simp only [M, blk] <;> ring

theorem blk_blk (x y x' y' : R) (v : V5 R) : blk z x y (blk z x' y' v) = blk z x' y' (blk z x y v) := by
  ext <;> simp only [M, blk] <;> ring

theorem val_blk (F : V5 Pl) (x y : R) (v : V5 R) : val z F (blk z x y v) = y * val z F v + x * val z F (M z v) := by
  simp only [val, blk]; ring

end Ring

/-- Multiplication by `z`. -/
def zm (p : Pl) : Pl := 0 :: p

/-- The form after another block of size 1. -/
def f1 (F : V5 Pl) : V5 Pl :=
  ⟨F.g, padd (zm F.D) F.b, padd F.b F.e, padd F.k F.e, padd (zm F.b) (zm F.k)⟩

/-- The form after another block of size 2. -/
def f2 (F : V5 Pl) : V5 Pl :=
  ⟨padd (zm (psmul 2 F.D)) F.g, padd (zm (padd F.D (psmul 2 F.g))) F.b, padd (padd F.b (zm (psmul 2 F.b))) F.e,
    padd (padd F.k (zm (psmul 2 F.k))) F.e, zm (padd (padd F.b F.k) (psmul 2 F.e))⟩

variable {R : Type*} [CommRing R] (z : R)

theorem val_f1 (F : V5 Pl) (v : V5 R) : val z (f1 F) v = val z F (M z v) := by
  simp only [val, f1, M, zm, ev_padd, ev_cons, Int.cast_zero, zero_add]; ring

theorem val_f2 (F : V5 Pl) (v : V5 R) : val z (f2 F) v = val z F (M2 z v) := by
  simp only [val, f2, M2, blk, M, zm, ev_padd, ev_cons, ev_psmul, Int.cast_zero, zero_add]; push_cast; ring

/-- Sum of two forms. -/
def add (F G : V5 Pl) : V5 Pl := ⟨padd F.D G.D, padd F.g G.g, padd F.b G.b, padd F.k G.k, padd F.e G.e⟩

/-- Multiple of a form. -/
def smul (p : Pl) (F : V5 Pl) : V5 Pl := ⟨pmul p F.D, pmul p F.g, pmul p F.b, pmul p F.k, pmul p F.e⟩

/-- Equality of forms. -/
def eqb (F G : V5 Pl) : Bool := peq F.D G.D && peq F.g G.g && peq F.b G.b && peq F.k G.k && peq F.e G.e

/-- The zero form. -/
def zero : V5 Pl := ⟨[], [], [], [], []⟩

theorem val_add (F G : V5 Pl) (v : V5 R) : val z (add F G) v = val z F v + val z G v := by
  simp only [val, add, ev_padd]; ring

theorem val_smul (p : Pl) (F : V5 Pl) (v : V5 R) : val z (smul p F) v = ev z p * val z F v := by
  simp only [val, smul, ev_pmul]; ring

theorem val_eqb {F G : V5 Pl} (h : eqb F G = true) (v : V5 R) : val z F v = val z G v := by
  simp only [eqb, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  simp only [val, ev_of_peq z h1, ev_of_peq z h2, ev_of_peq z h3, ev_of_peq z h4, ev_of_peq z h5]

theorem val_zero (v : V5 R) : val z zero v = 0 := by simp [val, zero]

end V5

open V5

/-! ### Multipliers -/

/-- The polynomials `1`, `2 - z`, `5 - 3 z`, `10 - 7 z`. -/
def frac : ℕ → Pl
  | 1 => [2, -1]
  | 2 => [5, -3]
  | 3 => [10, -7]
  | _ => [1]

/-- Twice their levels. -/
def fracW : ℕ → ℤ
  | 1 => -6
  | 2 => -9
  | 3 => -14
  | _ => 0

/-- `(1 + 2 z) ^ (m / 2)`, times `1 + z` if `m` is odd. -/
def upow : ℕ → Pl
  | 0 => [1]
  | 1 => [1, 1]
  | m + 2 => pmul [1, 2] (upow m)

theorem lev_const_mul {g w c : ℚ} (hc : 0 ≤ c) (hw : w ≤ 2) (h1 : w ≤ g)
    (h2 : ∀ k : ℕ, 0 ≤ ((k : ℚ) + 2) * (3 * g - w - w * g) - w * (2 - w)) : Lev w (C c * (1 + C g * X)) :=
  (lev_linear hw h1 h2).C_mul hc

theorem lev_frac (n : ℕ) : Lev ((fracW n : ℚ) / 2) (sv (frac n)) := by
  have key : ∀ a c : ℚ, ∀ p : Pl, sv p = C a * (1 + C (-c) * X) → ∀ N : ℤ, 0 ≤ a → 0 ≤ c → c < 1 →
      (N : ℚ) / 2 * (1 - c) = -3 * c → Lev ((N : ℚ) / 2) (sv p) := by
    intro a c p hp N ha hc hc1 hN
    have h0 : (N : ℚ) / 2 ≤ -3 * c := by nlinarith
    rw [hp]
    refine lev_const_mul ha (by linarith) (by linarith) fun k => ?_
    have : (3 * -c - (N : ℚ) / 2 - (N : ℚ) / 2 * -c) = 0 := by linear_combination -hN
    rw [this]
    nlinarith
  have hC : ∀ n : ℤ, ((n : ℤ) : ℚ⟦X⟧) = C (n : ℚ) := fun n => by simp
  have hm : ∀ a c : ℚ, (C a * (1 + C (-c) * X) : ℚ⟦X⟧) = C a + X * C (a * -c) := fun a c => by rw [map_mul]; ring
  unfold frac fracW
  split
  · refine key 2 (1 / 2) _ ?_ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [sv, ev_cons, ev_cons, ev_nil, hC, hC, hm]; norm_num
  · refine key 5 (3 / 5) _ ?_ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [sv, ev_cons, ev_cons, ev_nil, hC, hC, hm]; norm_num
  · refine key 10 (7 / 10) _ ?_ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [sv, ev_cons, ev_cons, ev_nil, hC, hC, hm]; norm_num
  · simpa using lev_one

theorem lev_two : Lev 2 (1 + 2 * X) := by
  have := lev_linear (g := 2) (w := 2) (by norm_num) (by norm_num) (fun k => by norm_num)
  rwa [show (C 2 : ℚ⟦X⟧) = 2 from map_ofNat C 2] at this

theorem lev_upow : ∀ m : ℕ, Lev m (sv (upow m))
  | 0 => by simpa [upow] using lev_one
  | 1 => by
    have := lev_linear (g := 1) (w := 1) (by norm_num) (by norm_num) (fun k => by
      have : (0 : ℚ) ≤ k := by positivity
      linarith)
    simpa [upow] using this
  | m + 2 => by
    have := lev_two.mul (lev_upow m)
    rw [upow, sv, ev_pmul]
    push_cast
    convert this using 1
    · ring
    · simp; ring

/-! ### Certificates -/

/-- The value of the form `F` at `v` has level `A - p / 2`. -/
def Holds (F : V5 Pl) (p : ℤ) (v : V5 ℚ⟦X⟧) (A : ℕ) : Prop := Lev ((A : ℚ) - (p : ℚ) / 2) (val X F v)

/-- One summand: `c * z ^ j * upow m * frac f * G`, where `G` is the form with number `i` in a list. -/
structure Term where
  /-- The coefficient. -/
  c : ℕ
  /-- The power of `z`. -/
  j : ℕ
  /-- The first multiplier. -/
  m : ℕ
  /-- The second multiplier. -/
  f : ℕ
  /-- The number of the form. -/
  i : ℕ

/-- A certificate: `d * z ^ l` times the form is the sum of the terms. -/
structure Cone where
  /-- The denominator. -/
  d : ℕ
  /-- The power of `z`. -/
  l : ℕ
  /-- The summands. -/
  t : List Term

/-- A form with twice its level. -/
abbrev FL := V5 Pl × ℤ

/-- `z ^ j * p`. -/
def zpow (j : ℕ) (p : Pl) : Pl := (zm)^[j] p

theorem ev_zpow {R : Type*} [CommRing R] (z : R) (j : ℕ) (p : Pl) : ev z (zpow j p) = z ^ j * ev z p := by
  induction j with
  | zero => simp [zpow]
  | succ j ih => rw [zpow, Function.iterate_succ_apply', zm, ev_cons, show (zm)^[j] p = zpow j p from rfl, ih]; push_cast; ring

/-- The coefficient of a term. -/
def Term.poly (t : Term) : Pl := psmul t.c (zpow t.j (pmul (upow t.m) (frac t.f)))

/-- The sum of the terms. -/
def total (gens : List FL) : List Term → V5 Pl
  | [] => zero
  | t :: l => add (smul t.poly (gens.getD t.i (zero, 0)).1) (total gens l)

/-- The certificate proves the form `F` with the level `p / 2` from the forms `gens` with their levels. -/
def Cone.ok (C : Cone) (gens : List FL) (F : V5 Pl) (p : ℤ) : Bool :=
  decide (0 < C.d) &&
  (C.t.all fun t => decide ((gens.getD t.i (zero, 0)).2 + 6 * C.l ≤ p + 6 * t.j + 2 * t.m + fracW t.f)) &&
  eqb (smul (psmul C.d (zpow C.l [1])) F) (total gens C.t)

theorem lev_X_pow_mul {N : ℚ} {p : ℚ⟦X⟧} : ∀ l : ℕ, Lev (N + 3 * l) (X ^ l * p) ↔ Lev N p
  | 0 => by simp
  | l + 1 => by
    rw [pow_succ', mul_assoc, show N + 3 * ((l + 1 : ℕ) : ℚ) = N + 3 * l + 3 by push_cast; ring, lev_X_mul, lev_X_pow_mul l]

theorem holds_getD {gens : List FL} {v : V5 ℚ⟦X⟧} {A : ℕ} (h : ∀ G ∈ gens, Holds G.1 G.2 v A) (i : ℕ) :
    Holds (gens.getD i (zero, 0)).1 (gens.getD i (zero, 0)).2 v A := by
  by_cases hi : i < gens.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    simp only [Option.getD_none, Holds, val_zero]
    exact Lev.zero _

theorem Cone.sound {C : Cone} {gens : List FL} {F : V5 Pl} {p : ℤ} (hC : C.ok gens F p = true) {v : V5 ℚ⟦X⟧} {A : ℕ}
    (h : ∀ G ∈ gens, Holds G.1 G.2 v A) : Holds F p v A := by
  simp only [Cone.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hC
  obtain ⟨⟨hd, h1⟩, h2⟩ := hC
  have h3 := val_eqb (X : ℚ⟦X⟧) h2 v
  rw [val_smul, ev_psmul, ev_zpow] at h3
  have h4 : ∀ l : List Term, (∀ t ∈ l, (gens.getD t.i (zero, 0)).2 + 6 * C.l ≤ p + 6 * t.j + 2 * t.m + fracW t.f) →
      Lev ((A : ℚ) - (p : ℚ) / 2 + 3 * C.l) (val X (total gens l) v) := by
    intro l hl
    induction l with
    | nil => rw [total, val_zero]; exact Lev.zero _
    | cons t l ih =>
      rw [total, val_add, val_smul]
      refine Lev.add ?_ (ih fun s hs => hl s (List.mem_cons_of_mem _ hs))
      have h5 := hl t List.mem_cons_self
      have h6 : ((gens.getD t.i (zero, 0)).2 : ℚ) + 6 * C.l ≤ p + 6 * t.j + 2 * t.m + fracW t.f := by exact_mod_cast h5
      have h7 := ((lev_X_pow_mul (N := (t.m : ℚ) + (fracW t.f : ℚ) / 2) t.j).2 ((lev_upow t.m).mul (lev_frac t.f))).mul
        (holds_getD h t.i)
      have h8 := (h7.C_mul (c := (t.c : ℚ)) (by positivity)).mono (M := (A : ℚ) - (p : ℚ) / 2 + 3 * C.l) (by linarith)
      convert h8 using 1
      rw [Term.poly, ev_psmul, ev_zpow, ev_pmul]
      simp only [map_natCast]
      push_cast
      ring
  have h5 := h4 C.t h1
  rw [← h3] at h5
  refine (lev_X_pow_mul C.l).1 (Lev.of_C_mul (c := (C.d : ℚ)) (by exact_mod_cast hd) ?_)
  convert h5 using 1
  simp only [map_natCast, ev_cons, ev_nil]
  push_cast
  ring

/-! ### Forms on all arms -/

/-- The form has its level for `a` blocks of size 1 and `b` blocks of size 2. -/
def HoldsAt (F : V5 Pl) (p : ℤ) (a b : ℕ) : Prop := Holds F p (arm X a b) (a + 2 * b)

theorem arm_succ (a b : ℕ) : arm (X : ℚ⟦X⟧) a (b + 1) = M2 X (arm X a b) := by rw [arm, Function.iterate_succ_apply', ← arm]

theorem M_M2 {R : Type*} [CommRing R] (z : R) (v : V5 R) : M z (M2 z v) = M2 z (M z v) := M_blk z _ _ v

theorem arm_succ_left (a b : ℕ) : arm (X : ℚ⟦X⟧) (a + 1) b = M X (arm X a b) := by
  rw [arm, Function.iterate_succ_apply', arm]
  exact ((Function.Commute.iterate_right (fun v => (M_M2 X v)) b).eq _).symm

theorem holdsAt_f2 {F : V5 Pl} {p : ℤ} {a b : ℕ} (h : Holds (f2 F) (p - 4) (arm X a b) (a + 2 * b)) : HoldsAt F p a (b + 1) := by
  rw [HoldsAt, arm_succ, Holds, ← val_f2]
  rw [Holds] at h
  convert h using 1; push_cast; ring

theorem holdsAt_f1 {F : V5 Pl} {p : ℤ} {a b : ℕ} (h : Holds (f1 (f1 F)) (p - 4) (arm X a b) (a + 2 * b)) :
    HoldsAt F p (a + 2) b := by
  rw [HoldsAt, arm_succ_left, arm_succ_left, Holds, ← val_f1, ← val_f1]
  rw [Holds] at h
  convert h using 1; push_cast; ring

/-- The values of lists as power series. -/
noncomputable def tr (v : V5 Pl) : V5 ℚ⟦X⟧ := ⟨sv v.D, sv v.g, sv v.b, sv v.k, sv v.e⟩

/-- The list version of `M`. -/
def l1 (v : V5 Pl) : V5 Pl := ⟨zm v.g, v.D, padd (padd v.b (zm v.e)) v.g, padd v.k (zm v.e), padd v.b v.k⟩

/-- The list version of `M2`. -/
def l2 (v : V5 Pl) : V5 Pl :=
  ⟨zm (padd (psmul 2 v.D) v.g), padd (zm (psmul 2 v.g)) v.D, padd (padd v.b (zm (padd (psmul 2 v.b) v.e))) v.g,
    padd v.k (zm (padd (psmul 2 v.k) v.e)), padd (padd v.b v.k) (zm (psmul 2 v.e))⟩

theorem tr_l1 (v : V5 Pl) : tr (l1 v) = M X (tr v) := by
  ext1 <;> simp only [tr, l1, M, sv, zm, ev_padd, ev_cons, Int.cast_zero, zero_add]

theorem tr_l2 (v : V5 Pl) : tr (l2 v) = M2 X (tr v) := by
  ext1 <;> simp only [tr, l2, M2, blk, M, sv, zm, ev_padd, ev_cons, ev_psmul, Int.cast_zero, zero_add] <;> push_cast <;> ring

theorem tr_eqb {v w : V5 Pl} (h : eqb v w = true) : tr v = tr w := by
  simp only [eqb, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  simp only [tr, sv, ev_of_peq _ h1, ev_of_peq _ h2, ev_of_peq _ h3, ev_of_peq _ h4, ev_of_peq _ h5]

/-- The value of a form on lists. -/
def lval (F v : V5 Pl) : Pl :=
  padd (pmul F.D v.D) (padd (pmul F.g v.g) (padd (pmul F.b v.b) (padd (pmul F.k v.k) (pmul F.e v.e))))

theorem sv_lval (F v : V5 Pl) : sv (lval F v) = val X F (tr v) := by
  simp only [sv, lval, ev_padd, ev_pmul, val, tr]; ring

/-- `T` lists the arms with `b` blocks of size 2, for `b = 0, 1, …`, starting with `v`. -/
def rowOk : V5 Pl → List (V5 Pl) → Bool
  | _, [] => true
  | v, w :: T => eqb v w && rowOk (l2 w) T

/-- `T` lists these lists for `a = 0, 1, …`, starting with `v`. -/
def tabOk : V5 Pl → List (List (V5 Pl)) → Bool
  | _, [] => true
  | v, r :: T => rowOk v r && tabOk (l1 v) T

/-- The entry for `a` and `b`. -/
def entry (T : List (List (V5 Pl))) (a b : ℕ) : Option (V5 Pl) := (T.getD a [])[b]?

theorem rowOk_sound {v w : V5 Pl} {T : List (V5 Pl)} {b : ℕ} (h : rowOk v T = true) (hb : T[b]? = some w) :
    tr w = (M2 X)^[b] (tr v) := by
  induction T generalizing v b with
  | nil => simp at hb
  | cons r T ih =>
    simp only [rowOk, Bool.and_eq_true] at h
    cases b with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hb; subst hb; exact (tr_eqb h.1).symm
    | succ b =>
      rw [List.getElem?_cons_succ] at hb
      rw [ih h.2 hb, tr_l2, ← tr_eqb h.1, Function.iterate_succ_apply]

theorem tabOk_sound {v w : V5 Pl} {T : List (List (V5 Pl))} {a b : ℕ} (h : tabOk v T = true) (hb : entry T a b = some w) :
    tr w = (M2 X)^[b] ((M X)^[a] (tr v)) := by
  induction T generalizing v a with
  | nil => simp [entry] at hb
  | cons r T ih =>
    simp only [tabOk, Bool.and_eq_true] at h
    cases a with
    | zero => exact rowOk_sound h.1 hb
    | succ a => rw [ih h.2 hb, tr_l1, Function.iterate_succ_apply]

/-- The test for a form at one arm of the table. -/
def atOk (T : List (List (V5 Pl))) (F : V5 Pl) (p : ℤ) (a b : ℕ) : Bool :=
  match entry T a b with
  | none => false
  | some v => levOk (lval F v) (2 * (a + 2 * b : ℕ) - p)

/-- The table of arms is right. -/
def TabOk (T : List (List (V5 Pl))) : Prop := tabOk ⟨[1], [], [], [], []⟩ T = true

theorem atOk_sound {T : List (List (V5 Pl))} (hT : TabOk T) {F : V5 Pl} {p : ℤ} {a b : ℕ} (h : atOk T F p a b = true) :
    HoldsAt F p a b := by
  unfold atOk at h
  split at h
  · simp at h
  · next v hv =>
    have h1 := levOk_sound h
    have h2 := tabOk_sound hT hv
    rw [show tr ⟨[1], [], [], [], []⟩ = (nil : V5 ℚ⟦X⟧) by simp [tr, nil, sv]] at h2
    rw [sv_lval, h2] at h1
    rw [HoldsAt, Holds, arm]
    convert h1 using 1
    push_cast; ring

/-- A form with its level and the certificate for another block of size 2. -/
structure Step where
  /-- The form. -/
  F : V5 Pl
  /-- Twice its level. -/
  p : ℤ
  /-- The certificate. -/
  C : Cone

/-- The form with its level. -/
def Step.fl (s : Step) : FL := (s.F, s.p)

/-- The family is closed under another block of size 2, and all its forms hold at the arms `(a, B a)`. -/
def closedOk (T : List (List (V5 Pl))) (B : List ℕ) (S : List Step) : Bool :=
  S.all fun s => s.C.ok (S.map Step.fl) (f2 s.F) (s.p - 4) && (List.range B.length).all fun a => atOk T s.F s.p a (B.getD a 0)

theorem closed_holds {T : List (List (V5 Pl))} (hT : TabOk T) {B : List ℕ} {S : List Step} (h : closedOk T B S = true) {a : ℕ}
    (ha : a < B.length) (n : ℕ) : ∀ G ∈ S.map Step.fl, HoldsAt G.1 G.2 a (B.getD a 0 + n) := by
  simp only [closedOk, List.all_eq_true, Bool.and_eq_true] at h
  induction n with
  | zero =>
    rintro G hG
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hG
    exact atOk_sound hT ((h s hs).2 a (List.mem_range.2 ha))
  | succ n ih =>
    rintro G hG
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hG
    exact holdsAt_f2 (Cone.sound (h s hs).1 ih)

/-- The form after `n` further blocks of size 2. -/
def orbit (F : V5 Pl) (p : ℤ) : ℕ → List FL
  | 0 => []
  | n + 1 => (F, p) :: orbit (f2 F) (p - 4) n

/-- A form for fixed `a`: the numbers `n` and `C` are the length of the orbit and the certificate that closes it. If `n = 0`,
the certificate proves the form directly from the closed family. -/
structure Fixed where
  /-- The form. -/
  F : V5 Pl
  /-- Twice its level. -/
  p : ℤ
  /-- The length of the orbit. -/
  n : ℕ
  /-- The certificate that closes the orbit. -/
  C : Cone

/-- The form with its level. -/
def Fixed.fl (s : Fixed) : FL := (s.F, s.p)

/-- The part of the check that does not depend on `a`. -/
def Fixed.ok (S : List FL) (s : Fixed) : Bool :=
  let o := orbit s.F s.p (s.n + 1)
  s.C.ok (S ++ o.dropLast) (o.getLastD (zero, 0)).1 (o.getLastD (zero, 0)).2

/-- The part of the check for one `a`: small `b`, and the start of the orbit. -/
def Fixed.okAt (T : List (List (V5 Pl))) (B : List ℕ) (s : Fixed) (a : ℕ) : Bool :=
  (List.range (B.getD a 0 + s.n)).all fun b => atOk T s.F s.p a b

theorem orbit_holds {F : V5 Pl} {p : ℤ} {a b : ℕ} : ∀ n, (∀ i < n, HoldsAt F p a (b + i)) → ∀ G ∈ orbit F p n, HoldsAt G.1 G.2 a b := by
  intro n
  induction n generalizing F p with
  | zero => simp [orbit]
  | succ n ih =>
    intro h G hG
    rcases List.mem_cons.1 hG with rfl | hG
    · exact h 0 (by omega)
    · refine ih (fun i hi => ?_) G hG
      have := h (i + 1) (by omega)
      rw [← add_assoc] at this
      rw [HoldsAt, arm_succ, Holds, ← val_f2] at this
      rw [HoldsAt, Holds]
      convert this using 1; push_cast; ring

theorem orbit_succ (F : V5 Pl) (p : ℤ) : ∀ n, ∃ G q, orbit F p (n + 1) = orbit F p n ++ [(G, q)] ∧
    ∀ a b, Holds G q (arm X a b) (a + 2 * b) → HoldsAt F p a (b + n) := by
  intro n
  induction n generalizing F p with
  | zero => exact ⟨F, p, rfl, fun a b h => h⟩
  | succ n ih =>
    obtain ⟨G, q, h1, h2⟩ := ih (f2 F) (p - 4)
    refine ⟨G, q, by rw [orbit, h1, orbit]; rfl, fun a b h => ?_⟩
    have := h2 a b h
    exact holdsAt_f2 this

theorem Fixed.holds {T : List (List (V5 Pl))} (hT : TabOk T) {B : List ℕ} {S : List Step} (h : closedOk T B S = true) {s : Fixed}
    (hs : s.ok (S.map Step.fl) = true) {a : ℕ} (ha : a < B.length) (h' : s.okAt T B a = true) (b : ℕ) : HoldsAt s.F s.p a b := by
  obtain ⟨G, q, h1, h2⟩ := orbit_succ s.F s.p s.n
  simp only [Fixed.ok, h1, List.dropLast_concat, List.getLastD_concat] at hs
  simp only [Fixed.okAt, List.all_eq_true, List.mem_range] at h'
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    by_cases hb : b < B.getD a 0 + s.n
    · exact atOk_sound hT (h' b hb)
    · obtain ⟨c, rfl⟩ : ∃ c, b = B.getD a 0 + c + s.n := ⟨b - s.n - B.getD a 0, by omega⟩
      refine h2 a _ (Cone.sound hs fun G hG => ?_)
      rcases List.mem_append.1 hG with hG | hG
      · exact closed_holds hT h ha c G hG
      · exact orbit_holds s.n (fun i hi => ih _ (by omega)) G hG

end Parsimony.Series
