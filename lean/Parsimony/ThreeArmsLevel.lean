module

public import Parsimony.ThreeArmsCheck

/-!
# Three arms: the coefficients are positive

`threeArms_pos`: let three arms with sizes `A₀`, `A₁`, `A₂` be given, at most one of them empty. Then the coefficient of `z ^ k`
in `(1 + 2 z) ^ a` times the sum over the three arms is positive if `k ≥ 1` and `3 k + 1 ≤ A₀ + A₁ + A₂ + 2 a`.
-/

@[expose] public section

namespace Parsimony.Series

open Regraft V5

section

open PowerSeries

/-! ### Arms as power series -/

/-- Integer polynomials as power series. -/
noncomputable def ps : Polynomial ℤ →+* ℚ⟦X⟧ := (Polynomial.coeToPowerSeries.ringHom).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))

theorem coeff_ps (p : Polynomial ℤ) (k : ℕ) : coeff k (ps p) = (p.coeff k : ℚ) := by simp [ps]

@[simp] theorem ps_X : ps Polynomial.X = X := by simp [ps]

/-- The five values of an arm, as power series. -/
noncomputable abbrev aw (l : List ℕ) : V5 ℚ⟦X⟧ := armOf X (fun d => ps (xs d)) (fun d => ps (ys d)) l

theorem ps_ev (p : Pl) : ps (ev Polynomial.X p) = ev X p := by
  induction p with
  | nil => simp
  | cons a p ih => rw [ev_cons, ev_cons, map_add, map_mul, ps_X, ih, map_intCast]

theorem ps_av (l : List ℕ) : ps (av l).D = (aw l).D ∧ ps (av l).g = (aw l).g ∧ ps (av l).b = (aw l).b ∧ ps (av l).k = (aw l).k ∧
    ps (av l).e = (aw l).e := by
  induction l with
  | nil => simp [av, aw, nil]
  | cons d l ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    simp only [armOf_cons, blk, M, map_add, map_mul, ps_X, h1, h2, h3, h4, h5, and_self]

theorem ps_val (F : V5 Pl) (l : List ℕ) : ps (val Polynomial.X F (av l)) = val X F (aw l) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ps_av l
  simp only [val, map_add, map_mul, ps_ev, h1, h2, h3, h4, h5]

theorem ps_val3 (T : T3) (l l' l'' : List ℕ) :
    ps (val3 Polynomial.X T (av l) (av l') (av l'')) = val3 X T (aw l) (aw l') (aw l'') := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ps_av l
  obtain ⟨g1, g2, g3, g4, g5⟩ := ps_av l'
  simp only [val3, val2, map_add, map_mul, ps_val, h1, h2, h3, h4, h5, g1, g2, g3, g4, g5]

theorem sizes_ps : Sizes X (fun d => ps (xs d)) fun d => ps (ys d) where
  x0 := by simp
  y0 := by simp
  x1 := by simp
  y1 := by rw [ys_succ]; simp
  x2 := by simp
  y2 := by rw [ys_succ]; simp [map_ofNat]
  x3 d := by simp only [xs_add_three, u, map_add, map_mul, map_one, map_ofNat, ps_X]; ring
  y3 d := by simp only [ys_add_three, u, map_add, map_mul, map_one, map_ofNat, ps_X]; ring

/-! ### The terms -/

theorem holds_form (i : ℕ) (l : List ℕ) : Holds (form i) (formP i) (aw l) l.sum :=
  holds_getD (fun G hG => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hG
    exact targets_holds sizes_ps hs l) i

theorem val2_un (F : V5 Pl) (l l' : List ℕ) : val2 X (un F) (aw l) (aw l') = val X F (aw (l ++ l')) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := armOf_append (X : ℚ⟦X⟧) (fun d => ps (xs d)) (fun d => ps (ys d)) l l'
  simp only [un, val2_add, val2_smul]
  rw [val, h1, h2, h3, h4, h5]
  ring

theorem lev_term {t : ProdTerm} (ht : t.ok = true) (l l' l'' : List ℕ) :
    Lev (((l.sum + l'.sum + l''.sum : ℕ) : ℚ) - 3) (val3 X (smul3 t.poly t.form) (aw l) (aw l') (aw l'')) := by
  simp only [ProdTerm.ok, decide_eq_true_eq] at ht
  have ht' : (formP t.a : ℚ) + formP t.b + (if t.kind = 0 then (formP t.c' : ℚ) else 0) ≤ 6 + 6 * t.j + 2 * t.m := by
    exact_mod_cast ht
  rw [val3_smul, ProdTerm.poly, ev_psmul, ev_zpow]
  have key : ∀ (q : ℚ⟦X⟧) (N : ℚ), Lev N q → (l.sum + l'.sum + l''.sum : ℚ) - 3 ≤ N + t.m + 3 * t.j →
      Lev (((l.sum + l'.sum + l''.sum : ℕ) : ℚ) - 3) (((t.c : ℤ) : ℚ⟦X⟧) * (X ^ t.j * ev X (upow t.m)) * q) := by
    intro q N hq hN
    have h1 := ((lev_X_pow_mul t.j).2 ((lev_upow t.m).mul hq)).C_mul (c := (t.c : ℚ)) (by positivity)
    refine (h1.mono (by push_cast [-Nat.cast_list_sum]; linarith)).congr ?_
    rw [map_natCast, Int.cast_natCast, sv]
    ring
  unfold ProdTerm.form
  split
  · next h =>
    rw [ite_eq_left h] at ht'
    rw [val3_outer3, val2_outer]
    refine key _ _ ((holds_form t.a l).mul ((holds_form t.b l').mul (holds_form t.c' l''))) ?_
    linarith
  · next h =>
    rw [ite_eq_right (by omega)] at ht'
    rw [val3_outerL, val2_un]
    refine key _ _ ((holds_form t.a (l ++ l')).mul (holds_form t.b l'')) ?_
    rw [List.sum_append]; push_cast [-Nat.cast_list_sum]; linarith
  · next h h' =>
    rw [ite_eq_right h] at ht'
    rw [val3_outerM, val2_un]
    refine key _ _ ((holds_form t.a (l ++ l'')).mul (holds_form t.b l')) ?_
    rw [List.sum_append]; push_cast [-Nat.cast_list_sum]; linarith

theorem lev_rest (l l' l'' : List ℕ) :
    Lev (((l.sum + l'.sum + l''.sum : ℕ) : ℚ) - 3) (val3 X restForm (aw l) (aw l') (aw l'')) := by
  rw [restForm, val3_sum3]
  have h := List.all_eq_true.1 terms_ok
  generalize threeTerms = L at h
  induction L with
  | nil => exact Lev.zero _
  | cons t L ih =>
    rw [lsum, List.map_cons, List.sum_cons]
    exact (lev_term (h t List.mem_cons_self) l l' l'').add (ih fun s hs => h s (List.mem_cons_of_mem _ hs))

theorem val3_swap (T : T3) (u v w : V5 ℚ⟦X⟧) : val3 X (swap T) u v w = val3 X T v u w := by
  simp only [val3, val2, swap]; ring

/-! ### The main term -/

/-- The sum of the values of `xs` for two states, as a series: level `A - 2`. -/
theorem lev_xs : ∀ A : ℕ, Lev ((A : ℚ) - 2) (ps (xs A))
  | 0 => by simpa using Lev.zero _
  | 1 => by simpa using lev_one.mono (by norm_num)
  | 2 => by simpa using lev_one
  | A + 3 => by
    have h1 := lev_two.mul (lev_xs (A + 1))
    have h2 := lev_X_mul.2 ((lev_xs A).C_mul (c := 2) (by norm_num))
    refine ((h1.mono (M := ((A + 3 : ℕ) : ℚ) - 2) (by push_cast [-Nat.cast_list_sum]; linarith)).add (h2.mono (by push_cast [-Nat.cast_list_sum]; linarith))).congr ?_
    rw [sizes_ps.x3, map_ofNat]; ring

theorem coeff_zero_xs : ∀ A : ℕ, coeff 0 (ps (xs (A + 1))) = 1
  | 0 => by simp
  | 1 => by simp
  | A + 2 => by
    rw [show A + 2 + 1 = A + 3 by ring, sizes_ps.x3, map_add, coeff_zero_mul', coeff_zero_xs A]
    simp [mul_assoc]

theorem slev_xs : ∀ A : ℕ, 1 ≤ A → A ≠ 2 → SLev ((A : ℚ) - 2) (ps (xs A))
  | 0, h, _ => by omega
  | 1, _, _ => by simpa using lev_one.strict (M := (1 : ℚ) - 2) (by norm_num) (by simp)
  | 2, _, h => by omega
  | A + 3, _, _ => by
    by_cases hA : A = 1
    · subst hA
      rw [show 1 + 3 = 4 from rfl, show ps (xs 4) = 1 + X * C 4 from by
        rw [show 4 = 1 + 3 from rfl, sizes_ps.x3, map_ofNat]; simp; ring]
      rintro (_ | k)
      · rw [cf_zero]; simp
      · rw [cf_add, cf_X_mul, show (((1 + 3 : ℕ) : ℚ) - 2) = 2 by norm_num, ← mul_one (C 4), cf_C_mul]
        have h1 : 0 ≤ cf 2 (k + 1) (1 + 2 * X) := lev_two _
        have h2 : 0 < cf (2 - 3) k 1 := lev_one.strict (by norm_num) (by simp) k
        have h3 : cf 2 (k + 1) (1 + 2 * X) = cf 2 (k + 1) 1 + 2 * cf (2 - 3) k 1 := by
          rw [cf_add, show (2 : ℚ⟦X⟧) * X = X * (C 2 * 1) by rw [map_ofNat]; ring, cf_X_mul, cf_C_mul]
        linarith
    · have h1 := (slev_xs (A + 1) (by omega) (by omega))
      have h2 := lev_X_mul.2 ((lev_xs A).C_mul (c := 2) (by norm_num))
      have h3 := (h1.mul lev_two (by simp))
      refine ((h3.congr_level (by push_cast [-Nat.cast_list_sum]; ring)).add (h2.mono (M := ((A + 3 : ℕ) : ℚ) - 2) (by push_cast [-Nat.cast_list_sum]; linarith))).congr ?_
      rw [sizes_ps.x3, map_ofNat]; ring

theorem val_formX (l : List ℕ) : val X formX (aw l) = ps (xs l.sum) := by
  rw [← ps_val, (xs_sum l).1]
  congr 1
  simp [val, formX]; ring

theorem val_formD (l : List ℕ) : val X formD (aw l) = (aw l).D := by simp [val, formD]

theorem lev_D (l : List ℕ) : Lev (l.sum : ℚ) (aw l).D := by
  have := holds_form 2 l
  rw [Holds, show form 2 = formD from rfl, show formP 2 = 0 from rfl, val_formD] at this
  simpa using this

theorem val_main (l l' l'' : List ℕ) : val3 X mainForm (aw l) (aw l') (aw l'') =
    ps (xs l.sum) * (ps (xs l'.sum) * ps (xs l''.sum)) + ((aw l).D * (ps (xs l'.sum) * ps (xs l''.sum)) +
      (ps (xs l.sum) * ((aw l').D * ps (xs l''.sum)) + ps (xs l.sum) * (ps (xs l'.sum) * (aw l'').D))) := by
  simp only [mainForm, val3_add, val3_outer3, val2_outer, val_formX, val_formD]

theorem sum_pos_of_ne {l : List ℕ} (hp : ∀ d ∈ l, 1 ≤ d) (h : l ≠ []) : 1 ≤ l.sum := by
  rcases l with _ | ⟨d, l⟩
  · exact absurd rfl h
  · have := hp d List.mem_cons_self; rw [List.sum_cons]; omega

theorem coeff_zero_xs' {A : ℕ} (h : 1 ≤ A) : coeff 0 (ps (xs A)) = 1 := by
  obtain ⟨B, rfl⟩ := Nat.exists_eq_add_of_le' h; exact coeff_zero_xs B

/-- An arm of size 2. -/
theorem D_of_sum_two {l : List ℕ} (hp : ∀ d ∈ l, 1 ≤ d) (h : l.sum = 2) : (aw l).D = X * C 2 ∨ (aw l).D = X * C 1 := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
  · simp at h
  · obtain rfl : a = 2 := by simpa using h
    left; simp only [armOf_cons, armOf_nil, blk, M, nil]; rw [sizes_ps.y2, map_ofNat]; ring
  · have h1 := hp a (by simp)
    have h2 := hp b (by simp)
    simp only [List.sum_cons, List.sum_nil] at h
    obtain rfl : a = 1 := by omega
    obtain rfl : b = 1 := by omega
    right; simp only [armOf_cons, armOf_nil, blk, M, nil]; rw [sizes_ps.x1, sizes_ps.y1]; simp
  · have h1 := hp a (by simp)
    have h2 := hp b (by simp)
    have h3 := hp c (by simp)
    simp only [List.sum_cons] at h
    omega

theorem slev_two {p q r : ℚ⟦X⟧} (hp : p = X * C 2 ∨ p = X * C 1) (hq : Lev 0 q) (hr : Lev 0 r) : SLev 0 (1 + (p + (q + r))) := by
  have hpos : ∀ k, 0 < cf (0 - 3) k 1 := lev_one.strict (by norm_num) (by simp)
  have h1 : SLev 0 (1 + p) := by
    rintro (_ | k)
    · rw [cf_zero]; rcases hp with rfl | rfl <;> simp
    · rw [cf_add]
      have h0 := lev_one (k + 1)
      have h2 : 0 < cf 0 (k + 1) p := by
        rcases hp with rfl | rfl
        · rw [cf_X_mul, ← mul_one (C 2), cf_C_mul]; exact mul_pos (by norm_num) (hpos k)
        · rw [cf_X_mul, ← mul_one (C 1), cf_C_mul]; exact mul_pos (by norm_num) (hpos k)
      linarith
  exact (h1.add (hq.add hr)).congr (by ring)

/-- **The main term is strictly positive.** -/
theorem slev_main {l l' l'' : List ℕ} (h : ∀ d ∈ l, 1 ≤ d) (h' : ∀ d ∈ l', 1 ≤ d) (h'' : ∀ d ∈ l'', 1 ≤ d)
    (h1 : l ≠ [] ∨ l' ≠ []) (h2 : l ≠ [] ∨ l'' ≠ []) (h3 : l' ≠ [] ∨ l'' ≠ []) :
    SLev (((l.sum + l'.sum + l''.sum : ℕ) : ℚ) - 6) (val3 X mainForm (aw l) (aw l') (aw l'')) := by
  rw [val_main]
  have a0 := lev_xs l.sum
  have a1 := lev_xs l'.sum
  have a2 := lev_xs l''.sum
  have two : ∀ A B : ℕ, 1 ≤ A → 1 ≤ B → SLev ((A + B : ℚ) - 6) (ps (xs A) * ps (xs B)) := fun A B hA hB =>
    ((lev_xs A).mul (lev_xs B)).strict (by linarith) (by rw [coeff_zero_mul', coeff_zero_xs' hA, coeff_zero_xs' hB]; norm_num)
  by_cases e : l = []
  · subst e
    have := two _ _ (sum_pos_of_ne h' (by simpa using h1)) (sum_pos_of_ne h'' (by simpa using h2))
    refine (this.congr_level (by push_cast [-Nat.cast_list_sum]; simp)).congr ?_
    simp [aw, nil]
  by_cases e' : l' = []
  · subst e'
    have := two _ _ (sum_pos_of_ne h e) (sum_pos_of_ne h'' (by simpa using h3))
    refine (this.congr_level (by push_cast [-Nat.cast_list_sum]; simp)).congr ?_
    simp [aw, nil]
  by_cases e'' : l'' = []
  · subst e''
    have := two _ _ (sum_pos_of_ne h e) (sum_pos_of_ne h' e')
    refine (this.congr_level (by push_cast [-Nat.cast_list_sum]; simp)).congr ?_
    simp [aw, nil]
  have s0 := sum_pos_of_ne h e
  have s1 := sum_pos_of_ne h' e'
  have s2 := sum_pos_of_ne h'' e''
  have d0 := lev_D l
  have d1 := lev_D l'
  have d2 := lev_D l''
  have c0 : 0 < coeff 0 (ps (xs l.sum)) := by rw [coeff_zero_xs' s0]; norm_num
  have c1 : 0 < coeff 0 (ps (xs l'.sum)) := by rw [coeff_zero_xs' s1]; norm_num
  have c2 : 0 < coeff 0 (ps (xs l''.sum)) := by rw [coeff_zero_xs' s2]; norm_num
  by_cases hall : l.sum = 2 ∧ l'.sum = 2 ∧ l''.sum = 2
  · obtain ⟨g0, g1, g2⟩ := hall
    rw [g1] at d1
    rw [g2] at d2
    refine ((slev_two (D_of_sum_two h g0) (d1.mono (by norm_num)) (d2.mono (by norm_num))).congr_level ?_).congr ?_
    · rw [g0, g1, g2]; norm_num
    · rw [g0, g1, g2]; simp
  · have rest : Lev (((l.sum + l'.sum + l''.sum : ℕ) : ℚ) - 6) ((aw l).D * (ps (xs l'.sum) * ps (xs l''.sum)) +
        (ps (xs l.sum) * ((aw l').D * ps (xs l''.sum)) + ps (xs l.sum) * (ps (xs l'.sum) * (aw l'').D))) :=
      ((d0.mul (a1.mul a2)).mono (by push_cast [-Nat.cast_list_sum]; linarith)).add
        (((a0.mul (d1.mul a2)).mono (by push_cast [-Nat.cast_list_sum]; linarith)).add ((a0.mul (a1.mul d2)).mono (by push_cast [-Nat.cast_list_sum]; linarith)))
    refine SLev.add ?_ rest
    by_cases g0 : l.sum = 2
    · by_cases g1 : l'.sum = 2
      · have g2 : l''.sum ≠ 2 := fun g2 => hall ⟨g0, g1, g2⟩
        have := ((slev_xs _ s2 g2).mul (a0.mul a1) (by rw [coeff_zero_mul']; positivity))
        exact (this.congr_level (by push_cast [-Nat.cast_list_sum]; ring)).congr (by ring)
      · have := ((slev_xs _ s1 g1).mul (a0.mul a2) (by rw [coeff_zero_mul']; positivity))
        exact (this.congr_level (by push_cast [-Nat.cast_list_sum]; ring)).congr (by ring)
    · have := ((slev_xs _ s0 g0).mul (a1.mul a2) (by rw [coeff_zero_mul']; positivity))
      exact (this.congr_level (by push_cast [-Nat.cast_list_sum]; ring)).congr (by ring)

/-! ### The sum over three arms -/

/-- The identity as series. -/
theorem val_leadForm (l l' l'' : List ℕ) : (threeDen : ℚ⟦X⟧) * val3 X leadForm (aw l) (aw l') (aw l'') =
    2 * (1 - X) * (X * (((threeDen / 4 : ℕ) : ℚ⟦X⟧) * val3 X mainForm (aw l) (aw l') (aw l'')) +
      (val3 X restForm (aw l) (aw l') (aw l'') + val3 X restForm (aw l') (aw l) (aw l''))) := by
  have h := val3_eqb (X : ℚ⟦X⟧) lead_ok (aw l) (aw l') (aw l'')
  simp only [val3_smul, val3_add, val3_swap] at h
  simp only [ev_cons, ev_nil, Int.cast_natCast, Int.cast_zero, Int.cast_neg, Int.cast_ofNat, mul_zero, add_zero, zero_add] at h
  rw [h]; ring

end

open Polynomial in
/-- **The coefficients are positive.** -/
theorem coeff_leadForm_pos {l l' l'' : List ℕ} (h : ∀ d ∈ l, 1 ≤ d) (h' : ∀ d ∈ l', 1 ≤ d) (h'' : ∀ d ∈ l'', 1 ≤ d)
    (h1 : l ≠ [] ∨ l' ≠ []) (h2 : l ≠ [] ∨ l'' ≠ []) (h3 : l' ≠ [] ∨ l'' ≠ []) {k a : ℕ} (hk : 1 ≤ k)
    (hn : 3 * k + 1 ≤ l.sum + l'.sum + l''.sum + 2 * a) :
    0 < ((1 + 2 * X) ^ a * val3 X leadForm (av l) (av l') (av l'')).coeff k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hn' : (3 * (k + 1) + 1 : ℚ) ≤ l.sum + l'.sum + l''.sum + 2 * a := by exact_mod_cast hn
  have key := congr_arg (PowerSeries.coeff (k + 1)) (congr_arg (pw a * ·) (val_leadForm l l' l''))
  set N : ℚ := 3 * ((k + 1 : ℕ) : ℚ) - 2 - 2 * a with hN
  have ha : (a : ℚ) = (3 * ((k + 1 : ℕ) : ℚ) - 2 - N) / 2 := by rw [hN]; ring
  have r1 := (lev_rest l l' l'').mono (M := N) (by rw [hN]; push_cast [-Nat.cast_list_sum]; linarith)
  have r2 := (lev_rest l' l l'').mono (M := N) (by rw [hN]; push_cast [-Nat.cast_list_sum]; linarith)
  have m0 := (slev_main h h' h'' h1 h2 h3).mono (M := N - 3) (by rw [hN]; push_cast [-Nat.cast_list_sum]; linarith) k
  set P := val3 PowerSeries.X mainForm (aw l) (aw l') (aw l'')
  set R := val3 PowerSeries.X restForm (aw l) (aw l') (aw l'')
  set R' := val3 PowerSeries.X restForm (aw l') (aw l) (aw l'')
  have e1 : pw a * (2 * (1 - PowerSeries.X) * (PowerSeries.X * (((threeDen / 4 : ℕ) : PowerSeries ℚ) * P) + (R + R'))) =
      PowerSeries.C 2 * ((1 - PowerSeries.X) * pw a * (PowerSeries.X * (PowerSeries.C ((threeDen / 4 : ℕ) : ℚ) * P) + (R + R'))) := by
    rw [map_ofNat, map_natCast]; ring
  have e2 : pw a * ((threeDen : PowerSeries ℚ) * val3 PowerSeries.X leadForm (aw l) (aw l') (aw l'')) =
      PowerSeries.C (threeDen : ℚ) * ps ((1 + 2 * X) ^ a * val3 X leadForm (av l) (av l') (av l'')) := by
    rw [map_mul, ps_val3, map_pow, map_add, map_mul, map_one, map_ofNat, ps_X, pw_nat, map_natCast]; ring
  rw [e1, e2, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_ps, ha,
    show PowerSeries.coeff (k + 1) ((1 - PowerSeries.X) * pw ((3 * ((k + 1 : ℕ) : ℚ) - 2 - N) / 2) *
      (PowerSeries.X * (PowerSeries.C ((threeDen / 4 : ℕ) : ℚ) * P) + (R + R'))) =
      cf N (k + 1) (PowerSeries.X * (PowerSeries.C ((threeDen / 4 : ℕ) : ℚ) * P) + (R + R')) from rfl,
    cf_add, cf_X_mul, cf_C_mul] at key
  have h4 : (0 : ℚ) < ((threeDen / 4 : ℕ) : ℚ) := by norm_num [threeDen]
  have h5 : (0 : ℚ) < (threeDen : ℚ) := by norm_num [threeDen]
  have h6 := (r1.add r2) (k + 1)
  have h7 : (0 : ℚ) < threeDen * (((1 + 2 * X) ^ a * val3 X leadForm (av l) (av l') (av l'')).coeff (k + 1) : ℚ) := by
    rw [key]; have := mul_pos h4 m0; linarith
  exact_mod_cast pos_of_mul_pos_right h7 h5.le

end Parsimony.Series
