module

public import Parsimony.ThreeArmsSum
public import Parsimony.ArmLevels

/-!
# Closed forms for three arms

The walk along one arm is a linear combination of its possible ends; the coefficients are linear forms in the five
polynomials `D, g, b, k, e` of the arm (`walk_left`, `walk_right`, `walk_none`). So the sum over three arms is a trilinear form,
with 125 coefficients that are polynomials in `z` (`threeSum_eq`). The five polynomials of two arms, one after the other, are
bilinear in those of the arms (`armOf_append`).
-/

@[expose] public section

namespace Parsimony.Series

open Polynomial Regraft V5 PhyloTree

/-- The five polynomials of an arm. -/
noncomputable abbrev av (l : List ℕ) : V5 ℤ[X] := armOf X xs ys l

/-! ### One arm -/

theorem walk_eq (l : List ℕ) : ∀ (F : Option Bool → Option Bool → ℤ → ℤ[X]) (c : ℤ),
    (∀ a : Bool, walk F l (some a) none c =
      (X * (av l).e + (av l).k) * F (some !a) (some !a) c + (av l).b * F (some !a) (some !a) (c + 1) +
        (av l).g * F none (some !a) (c + 1) + (X * ((av l).b + (av l).k)) * F none none c + (X * (av l).e) * F none none (c + 1) +
        (av l).D * F (some a) none c + ((av l).b + X * (av l).e + (av l).g) * F (some a) (some a) c +
        (av l).k * F (some a) (some a) (c + 1)) ∧
    (∀ a : Bool, walk F l none (some a) c =
      (X * (av l).e + (av l).k) * F (some !a) (some !a) c + (X * (av l).b) * F (some !a) (some !a) (c - 1) +
        (X * (av l).g) * F (some !a) none (c - 1) + (X * ((av l).b + (av l).k)) * F none none c +
        (X * (X * (av l).e)) * F none none (c - 1) +
        (av l).D * F none (some a) c + ((av l).b + X * (av l).e + (av l).g) * F (some a) (some a) c +
        (X * (av l).k) * F (some a) (some a) (c - 1)) ∧
    (walk F l none none c = ((av l).b + X * (av l).e + (av l).g + (av l).k) * F (some true) (some true) c +
      ((av l).b + X * (av l).e + (av l).g + (av l).k) * F (some false) (some false) c +
      (X * ((av l).b + (av l).k) + X * (av l).e + (av l).D) * F none none c) ∧
    (∀ a : Bool, walk F l (some a) (some a) c =
      (X * (av l).e + (av l).k + X * (av l).b) * F (some !a) (some !a) c +
        (X * (av l).g + X * ((av l).b + (av l).k) + X * (X * (av l).e)) * F none none c +
        ((av l).D + (av l).b + X * (av l).e + (av l).g + X * (av l).k) * F (some a) (some a) c) := by
  induction l with
  | nil => intro F c; simp [walk, av, nil]
  | cons d l ih =>
    intro F c
    have h1 := fun c => (ih F c).1
    have h2 := fun c => (ih F c).2.1
    have h3 := fun c => (ih F c).2.2.1
    have h4 := fun c => (ih F c).2.2.2
    refine ⟨fun a => ?_, fun a => ?_, ?_, fun a => ?_⟩
    all_goals
      simp only [walk, Fintype.sum_option, Fintype.sum_bool, wt_none, wt_some, armOf_cons, blk, M]
      try cases a
      all_goals
        simp only [join, clash, Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false,
          Nat.cast_zero, Nat.cast_one, add_zero, sub_zero, pow_zero, pow_one, one_mul, h1, h2, h3, h4]
        ring_nf

/-- One possible end of a walk: its coefficient, the two states, and the difference of the costs. -/
structure End where
  /-- The coefficient, a linear form. -/
  f : V5 Pl
  /-- The first state. -/
  E : Option Bool
  /-- The second state. -/
  M : Option Bool
  /-- The difference of the costs. -/
  δ : ℤ

/-- The ends of a walk that starts with the states `some a` and `none`. -/
def endsLeft (a : Bool) : List End := [⟨⟨[], [], [], [1], [0, 1]⟩, some !a, some !a, 0⟩, ⟨⟨[], [], [1], [], []⟩, some !a, some !a, 1⟩,
  ⟨⟨[], [1], [], [], []⟩, none, some !a, 1⟩, ⟨⟨[], [], [0, 1], [0, 1], []⟩, none, none, 0⟩, ⟨⟨[], [], [], [], [0, 1]⟩, none, none, 1⟩,
  ⟨⟨[1], [], [], [], []⟩, some a, none, 0⟩, ⟨⟨[], [1], [1], [], [0, 1]⟩, some a, some a, 0⟩, ⟨⟨[], [], [], [1], []⟩, some a, some a, 1⟩]

/-- The ends of a walk that starts with the states `none` and `some a`. -/
def endsRight (a : Bool) : List End := [⟨⟨[], [], [], [1], [0, 1]⟩, some !a, some !a, 0⟩,
  ⟨⟨[], [], [0, 1], [], []⟩, some !a, some !a, -1⟩, ⟨⟨[], [0, 1], [], [], []⟩, some !a, none, -1⟩,
  ⟨⟨[], [], [0, 1], [0, 1], []⟩, none, none, 0⟩, ⟨⟨[], [], [], [], [0, 0, 1]⟩, none, none, -1⟩,
  ⟨⟨[1], [], [], [], []⟩, none, some a, 0⟩, ⟨⟨[], [1], [1], [], [0, 1]⟩, some a, some a, 0⟩,
  ⟨⟨[], [], [], [0, 1], []⟩, some a, some a, -1⟩]

/-- The ends of a walk without states at the beginning. -/
def endsNone : List End := [⟨⟨[], [1], [1], [1], [0, 1]⟩, some true, some true, 0⟩, ⟨⟨[], [1], [1], [1], [0, 1]⟩, some false, some false, 0⟩,
  ⟨⟨[1], [], [0, 1], [0, 1], [0, 1]⟩, none, none, 0⟩]

/-- The sum over a list. -/
def lsum {α R : Type*} [Zero R] [Add R] (l : List α) (h : α → R) : R := (l.map h).sum

theorem walk_left (F : Option Bool → Option Bool → ℤ → ℤ[X]) (l : List ℕ) (a : Bool) (c : ℤ) :
    walk F l (some a) none c = lsum (endsLeft a) fun e => val X e.f (av l) * F e.E e.M (c + e.δ) := by
  rw [(walk_eq l F c).1 a]
  simp only [lsum, endsLeft, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val, ev_cons, ev_nil, Int.cast_one, Int.cast_zero,
    add_zero]
  ring

theorem walk_right (F : Option Bool → Option Bool → ℤ → ℤ[X]) (l : List ℕ) (a : Bool) (c : ℤ) :
    walk F l none (some a) c = lsum (endsRight a) fun e => val X e.f (av l) * F e.E e.M (c + e.δ) := by
  rw [(walk_eq l F c).2.1 a]
  simp only [lsum, endsRight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val, ev_cons, ev_nil, Int.cast_one, Int.cast_zero,
    add_zero, ← sub_eq_add_neg]
  ring

theorem walk_none (F : Option Bool → Option Bool → ℤ → ℤ[X]) (l : List ℕ) (c : ℤ) :
    walk F l none none c = lsum endsNone fun e => val X e.f (av l) * F e.E e.M (c + e.δ) := by
  rw [(walk_eq l F c).2.2.1]
  simp only [lsum, endsNone, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val, ev_cons, ev_nil, Int.cast_one, Int.cast_zero,
    add_zero]
  ring

/-- The numbers of characters on an arm. -/
theorem xs_sum (l : List ℕ) : xs l.sum = (av l).b + X * (av l).e + (av l).g + (av l).k ∧
    ys l.sum = X * ((av l).b + (av l).k) + X * (av l).e + (av l).D := by
  induction l with
  | nil => simp [av, nil]
  | cons d l ih =>
    rw [List.sum_cons, xs_add, ys_add, ih.1, ih.2]
    simp only [armOf_cons, blk, M]
    constructor <;> ring

/-! ### Bilinear and trilinear forms -/

/-- Bilinear forms. -/
abbrev T2 := V5 (V5 Pl)

/-- Trilinear forms. -/
abbrev T3 := V5 T2

section Forms

variable {R : Type*} [CommRing R] (z : R)

/-- The value of a bilinear form. -/
def val2 (T : T2) (v w : V5 R) : R := val z T.D w * v.D + val z T.g w * v.g + val z T.b w * v.b + val z T.k w * v.k + val z T.e w * v.e

/-- The value of a trilinear form. -/
def val3 (T : T3) (u v w : V5 R) : R :=
  val2 z T.D v w * u.D + val2 z T.g v w * u.g + val2 z T.b v w * u.b + val2 z T.k v w * u.k + val2 z T.e v w * u.e

/-- Sum. -/
def add2 (S T : T2) : T2 := ⟨add S.D T.D, add S.g T.g, add S.b T.b, add S.k T.k, add S.e T.e⟩

/-- Sum. -/
def add3 (S T : T3) : T3 := ⟨add2 S.D T.D, add2 S.g T.g, add2 S.b T.b, add2 S.k T.k, add2 S.e T.e⟩

/-- Zero. -/
def zero2 : T2 := ⟨zero, zero, zero, zero, zero⟩

/-- Zero. -/
def zero3 : T3 := ⟨zero2, zero2, zero2, zero2, zero2⟩

/-- Multiple. -/
def smul2 (p : Pl) (T : T2) : T2 := ⟨smul p T.D, smul p T.g, smul p T.b, smul p T.k, smul p T.e⟩

/-- Multiple. -/
def smul3 (p : Pl) (T : T3) : T3 := ⟨smul2 p T.D, smul2 p T.g, smul2 p T.b, smul2 p T.k, smul2 p T.e⟩

/-- Product of two linear forms. -/
def outer (F G : V5 Pl) : T2 := ⟨smul F.D G, smul F.g G, smul F.b G, smul F.k G, smul F.e G⟩

/-- Product of a linear form in the first arm and a bilinear form in the others. -/
def outer3 (F : V5 Pl) (S : T2) : T3 := ⟨smul2 F.D S, smul2 F.g S, smul2 F.b S, smul2 F.k S, smul2 F.e S⟩

/-- Product of a bilinear form in the first two arms and a linear form in the third. -/
def outerL (S : T2) (G : V5 Pl) : T3 := ⟨outer S.D G, outer S.g G, outer S.b G, outer S.k G, outer S.e G⟩

/-- Product of a bilinear form in the first and the third arm and a linear form in the second. -/
def outerM (S : T2) (G : V5 Pl) : T3 := ⟨outer G S.D, outer G S.g, outer G S.b, outer G S.k, outer G S.e⟩

/-- Equality. -/
def eqb2 (S T : T2) : Bool := eqb S.D T.D && eqb S.g T.g && eqb S.b T.b && eqb S.k T.k && eqb S.e T.e

/-- Equality. -/
def eqb3 (S T : T3) : Bool := eqb2 S.D T.D && eqb2 S.g T.g && eqb2 S.b T.b && eqb2 S.k T.k && eqb2 S.e T.e

theorem val2_add (S T : T2) (v w : V5 R) : val2 z (add2 S T) v w = val2 z S v w + val2 z T v w := by
  simp only [val2, add2, val_add]; ring

theorem val3_add (S T : T3) (u v w : V5 R) : val3 z (add3 S T) u v w = val3 z S u v w + val3 z T u v w := by
  simp only [val3, add3, val2_add]; ring

theorem val2_zero (v w : V5 R) : val2 z zero2 v w = 0 := by simp [val2, zero2, val_zero]

theorem val3_zero (u v w : V5 R) : val3 z zero3 u v w = 0 := by simp [val3, zero3, val2_zero]

theorem val2_smul (p : Pl) (T : T2) (v w : V5 R) : val2 z (smul2 p T) v w = ev z p * val2 z T v w := by
  simp only [val2, smul2, val_smul]; ring

theorem val3_smul (p : Pl) (T : T3) (u v w : V5 R) : val3 z (smul3 p T) u v w = ev z p * val3 z T u v w := by
  simp only [val3, smul3, val2_smul]; ring

theorem val2_outer (F G : V5 Pl) (v w : V5 R) : val2 z (outer F G) v w = val z F v * val z G w := by
  simp only [val2, outer, val_smul]; simp only [val]; ring

theorem val3_outer3 (F : V5 Pl) (S : T2) (u v w : V5 R) : val3 z (outer3 F S) u v w = val z F u * val2 z S v w := by
  simp only [val3, outer3, val2_smul]; rw [val]; ring

theorem val3_outerL (S : T2) (G : V5 Pl) (u v w : V5 R) : val3 z (outerL S G) u v w = val2 z S u v * val z G w := by
  simp only [val3, outerL, val2_outer]; rw [val2]; ring

theorem val3_outerM (S : T2) (G : V5 Pl) (u v w : V5 R) : val3 z (outerM S G) u v w = val2 z S u w * val z G v := by
  simp only [val3, outerM, val2_outer]; rw [val2]; ring

theorem val2_eqb {S T : T2} (h : eqb2 S T = true) (v w : V5 R) : val2 z S v w = val2 z T v w := by
  simp only [eqb2, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  simp only [val2, val_eqb z h1, val_eqb z h2, val_eqb z h3, val_eqb z h4, val_eqb z h5]

theorem val3_eqb {S T : T3} (h : eqb3 S T = true) (u v w : V5 R) : val3 z S u v w = val3 z T u v w := by
  simp only [eqb3, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  simp only [val3, val2_eqb z h1, val2_eqb z h2, val2_eqb z h3, val2_eqb z h4, val2_eqb z h5]

/-- Sum of a list of forms. -/
def sum1 : List (V5 Pl) → V5 Pl
  | [] => zero
  | F :: l => add F (sum1 l)

/-- Sum of a list of bilinear forms. -/
def sum2 : List T2 → T2
  | [] => zero2
  | F :: l => add2 F (sum2 l)

/-- Sum of a list of trilinear forms. -/
def sum3 : List T3 → T3
  | [] => zero3
  | F :: l => add3 F (sum3 l)

theorem val_sum1 {α : Type*} (l : List α) (h : α → V5 Pl) (v : V5 R) : val z (sum1 (l.map h)) v = lsum l fun a => val z (h a) v := by
  induction l with
  | nil => simp [sum1, val_zero, lsum]
  | cons a l ih => simp only [List.map_cons, sum1, val_add, ih, lsum, List.sum_cons]

theorem val2_sum2 {α : Type*} (l : List α) (h : α → T2) (v w : V5 R) : val2 z (sum2 (l.map h)) v w = lsum l fun a => val2 z (h a) v w := by
  induction l with
  | nil => simp [sum2, val2_zero, lsum]
  | cons a l ih => simp only [List.map_cons, sum2, val2_add, ih, lsum, List.sum_cons]

theorem val3_sum3 {α : Type*} (l : List α) (h : α → T3) (u v w : V5 R) :
    val3 z (sum3 (l.map h)) u v w = lsum l fun a => val3 z (h a) u v w := by
  induction l with
  | nil => simp [sum3, val3_zero, lsum]
  | cons a l ih => simp only [List.map_cons, sum3, val3_add, ih, lsum, List.sum_cons]

theorem mul_lsum {α : Type*} (a : R) (l : List α) (h : α → R) : a * lsum l h = lsum l fun x => a * h x := by
  induction l with
  | nil => simp [lsum]
  | cons b l ih => simp only [lsum, List.map_cons, List.sum_cons, mul_add] at ih ⊢; rw [ih]

theorem lsum_congr {α : Type*} {l : List α} {h h' : α → R} (H : ∀ a, h a = h' a) : lsum l h = lsum l h' := by
  rw [show h = h' from funext H]

end Forms

/-- The trilinear form for given ends of the three walks. -/
def endForm (A0 A1 A2 : List End) (c : ℤ) : T3 :=
  sum3 (A0.map fun e0 => outer3 e0.f (sum2 (A1.map fun e1 => outer e1.f (sum1 (A2.map fun e2 =>
    smul (zpow (star e0.M e1.M e2.M)
      [c + e0.δ + e1.δ + e2.δ + star e0.E e1.E e2.E - star e0.M e1.M e2.M]) e2.f)))))

/-- **The sum over three arms as a trilinear form.** -/
theorem threeSum_eq {A0 A1 A2 : List End} {L : Fin 3 → List ℕ} {E M : Fin 3 → Option Bool}
    (h0 : ∀ F c, walk F (L 0) (E 0) (M 0) c = lsum A0 fun e => val X e.f (av (L 0)) * F e.E e.M (c + e.δ))
    (h1 : ∀ F c, walk F (L 1) (E 1) (M 1) c = lsum A1 fun e => val X e.f (av (L 1)) * F e.E e.M (c + e.δ))
    (h2 : ∀ F c, walk F (L 2) (E 2) (M 2) c = lsum A2 fun e => val X e.f (av (L 2)) * F e.E e.M (c + e.δ)) (c : ℤ) :
    threeSum (fun n => (n : ℤ[X])) L E M c = val3 X (endForm A0 A1 A2 c) (av (L 0)) (av (L 1)) (av (L 2)) := by
  rw [threeSum, h0, endForm, val3_sum3]
  refine lsum_congr fun e0 => ?_
  rw [h1, val3_outer3, val2_sum2]
  congr 1
  refine lsum_congr fun e1 => ?_
  rw [h2, val2_outer, val_sum1]
  congr 1
  refine lsum_congr fun e2 => ?_
  rw [val_smul, ev_zpow, finish]
  simp only [ev_cons, ev_nil, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  push_cast
  ring

end Parsimony.Series
