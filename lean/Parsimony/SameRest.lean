module

public import Parsimony.Amalgam
public import Parsimony.CherryStep
public import Parsimony.ThreeArmsLevel

/-!
# J* if the trees are the same without the cherry

Let `i`, `j` be a cherry of `T` but not of `S`, and let `T` and `S` be the same tree without the leaves `i` and `j`. So `S`
comes from `T` by taking out the two leaves of the cherry and putting them back one by one elsewhere.

* `lead_pos_of_same_rest`: for `k ≥ 1` and `n + 2 a ≥ 3 k + 3`, the coefficient of `z ^ k` in `(1 + 2 z) ^ a * Δ(T, S)` is positive.
* `cherryStep_of_same_rest`: J* holds for this cherry, for all `k`.
* `totalScore_lt_of_same_rest`: Fischer's Conjecture 2 holds for these pairs of trees, including the boundary `n = 3 k + 3`.

The proof follows `j-stern-gleich/BEWEIS.md` in this repository. There is one tree with the leaves of `T` and one more leaf `p`
at the place of the cherry (`exists_common`), and all sums run over its three arms (`exists_arms`).
-/

@[expose] public section

namespace Parsimony

open Polynomial Finset

namespace PhyloTree

universe u

/-! ### Sums over characters with additional leaves -/

section Sums

variable {W : Type u} [Fintype W] [DecidableEq W]

theorem sum_opt (F : (Option W → Option Bool) → ℤ[X]) : ∑ h : Option W → Option Bool, F h = ∑ s, ∑ σ : W → Option Bool, F (opt s σ) := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ⟨fun h => (h none, fun w => h (some w)), fun q => opt q.1 q.2, fun h => (eq_opt h).symm, fun q => rfl⟩ _ _
    fun h => ?_
  exact congrArg F (eq_opt h)

/-- A character with the state `s` at the additional leaf. -/
def optC (s : Bool) (f : W → Bool) : Option W → Bool
  | none => s
  | some w => f w

theorem sum_optC (F : (Option W → Bool) → ℤ[X]) : ∑ h : Option W → Bool, F h = ∑ s, ∑ f : W → Bool, F (optC s f) := by
  rw [← Fintype.sum_prod_type']
  have e : ∀ h : Option W → Bool, h = optC (h none) fun w => h (some w) := fun h => by ext1 w; cases w <;> rfl
  refine Fintype.sum_equiv ⟨fun h => (h none, fun w => h (some w)), fun q => optC q.1 q.2, fun h => (e h).symm, fun q => rfl⟩ _ _
    fun h => ?_
  exact congrArg F (e h)

/-- The sizes of the leaves: 0 for the three special ones. -/
def sizes : Option (Option (Option W)) → ℕ
  | some (some (some _)) => 1
  | _ => 0

open Regraft in
theorem sum_sizes (G : (Option (Option (Option W)) → Option Bool) → ℤ[X]) :
    ∑ h, (∏ j, wt (sizes j) (h j)) * G h = ∑ f : W → Bool, G (opt none (opt none (opt none fun w => some (f w)))) := by
  have h0 : ∀ s : Bool, wt 0 (some s) = 0 := fun s => by simp
  have h0' : wt 0 none = 1 := by simp
  rw [sum_opt]
  simp only [Fintype.prod_option, opt_none, opt_some, sizes, Fintype.sum_option (α := Bool), h0, h0', zero_mul, one_mul, sum_const_zero,
    add_zero, sum_opt]
  symm
  refine Fintype.sum_of_injective (fun f w => some (f w)) (fun f g h => funext fun w => Option.some.inj (congrFun h w)) _ _
    (fun σ hσ => ?_) fun f => ?_
  · have : ∃ w, σ w = none := by
      by_contra hcon
      push Not at hcon
      exact hσ ⟨fun w => (σ w).get (Option.isSome_iff_ne_none.2 (hcon w)), funext fun w => by simp⟩
    obtain ⟨w, hw⟩ := this
    rw [prod_eq_zero (mem_univ w) (by rw [hw]; simp [ys_succ]), zero_mul]
  · simp

end Sums

/-! ### The common tree -/

section Common

variable {X : Type u} [Fintype X] {T S : PhyloTree X} {i j : X}

omit [Fintype X] in
theorem clash_none_left (r : Option Bool) : clash none r = 0 := by rw [clash_comm, clash_none_right]

theorem IsCherry.three_le_card {p : T.V} (h : T.IsCherry i j p) : 3 ≤ Fintype.card X := by
  classical
  have h2 : 2 ≤ Fintype.card X := Fintype.one_lt_card_iff.2 ⟨i, j, h.ne⟩
  have h1 := T.card_vertices h2
  have := Fintype.ofFinite T.V
  have h3 := Finset.card_le_univ ({p, T.leaf i, T.leaf j} : Finset T.V)
  rw [Finset.card_eq_three.2 ⟨p, T.leaf i, T.leaf j, fun e => h.inner ⟨i, e.symm⟩, fun e => h.inner ⟨j, e.symm⟩,
    fun e => h.ne (T.leaf_injective e), rfl⟩, ← Nat.card_eq_fintype_card] at h3
  omega

/-- Remove the additional leaf. -/
theorem exists_drop {W : Type u} [Fintype W] (h2 : 2 ≤ Fintype.card W) (R : PhyloTree (Option W)) :
    ∃ R' : PhyloTree W, ∀ σ, R'.partialScore σ = R.partialScore (opt none σ) := by
  classical
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' h2
  obtain ⟨R', h⟩ := exists_without_one n R (by rw [Fintype.card_option, hn]) none
  let φ : {z : Option W // z ≠ none} ≃ W :=
    { toFun := fun z => z.1.get (Option.isSome_iff_ne_none.2 z.2)
      invFun := fun w => ⟨some w, by simp⟩
      left_inv := fun z => Subtype.ext (by simp)
      right_inv := fun w => by simp }
  refine ⟨R'.renameLeaves φ, fun σ => ?_⟩
  rw [partialScore_renameLeaves, h]
  congr 1
  ext1 z
  cases z with
  | none => rw [free_of_not (P := fun z => z ≠ none) _ (by simp)]; rfl
  | some w => exact free_val (P := fun z => z ≠ none) (fun z => σ (φ z)) ⟨some w, by simp⟩

/-- The leaves of `T`: `none` is `i` and `some none` is `j`. -/
noncomputable def names [DecidableEq X] (hij : i ≠ j) : X ≃ Option (Option {z : X // z ≠ i ∧ z ≠ j}) where
  toFun z := if h : z = i then none else if h' : z = j then some none else some (some ⟨z, h, h'⟩)
  invFun
    | none => i
    | some none => j
    | some (some z) => z.1
  left_inv z := by
    by_cases h : z = i
    · simp [h]
    · by_cases h' : z = j
      · simp [h', hij.symm]
      · simp [h, h']
  right_inv := by
    rintro (_ | _ | z)
    · simp
    · simp [hij.symm]
    · simp [z.2.1, z.2.2]

/-- **The common tree.** Its leaves are `p`, `i`, `j` and the other ones, in this order. With `p` free it is `S`; and `T` arises
if the cherry `i`, `j` is attached at `p`. No two of the leaves `p`, `i`, `j` are a cherry. -/
theorem exists_common [DecidableEq X] {T' S' : PhyloTree {z : X // z ≠ i ∧ z ≠ j}} {p : T.V} (h : T.IsCherry i j p)
    (hS : ¬ ∃ q, S.IsCherry i j q) (hT' : T.IsWithout i j T') (hS' : S.IsWithout i j S') (hs : T'.Same S') :
    ∃ R : PhyloTree (Option (Option (Option {z : X // z ≠ i ∧ z ≠ j}))),
      (∀ f : Character X, S.score f = R.partialScore (opt none (opt (some (f i)) (opt (some (f j)) fun z => some (f z.1))))) ∧
      (∀ f : Character X, T.score f = clash (some (f i)) (some (f j)) +
        R.partialScore (opt (join (some (f i)) (some (f j))) (opt none (opt none fun z => some (f z.1))))) ∧
      1 < R.score (pair (some none) (some (some none))) ∧ 1 < R.score (pair none (some (some none))) ∧
      1 < R.score (pair none (some none)) := by
  have hij := h.ne
  have h3 := h.three_le_card
  have hcard := card_without hij
  have h4 : 4 ≤ Fintype.card X := by
    by_contra hcon
    exact hS (exists_isCherry_of_card_eq_three (T := S) (by omega) hij)
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card {z : X // z ≠ i ∧ z ≠ j} = n + 2 := ⟨_, (Nat.sub_add_cancel (by omega)).symm⟩
  -- every partial character on `X` in the new names
  have ren : ∀ (Q : PhyloTree X) (σ : X → Option Bool), (Q.renameLeaves (names hij)).partialScore
      (opt (σ i) (opt (σ j) fun z => σ z.1)) = Q.partialScore σ := by
    intro Q σ
    rw [partialScore_renameLeaves]
    congr 1
    ext1 z
    by_cases h1 : z = i
    · subst h1; simp [names]
    · by_cases h2 : z = j
      · subst h2; simp [names, h1]
      · simp [names, h1, h2]
  have ren' : ∀ (Q : PhyloTree X) (a b : Option Bool) (σ : {z : X // z ≠ i ∧ z ≠ j} → Option Bool),
      (Q.renameLeaves (names hij)).partialScore (opt a (opt b σ)) =
        Q.partialScore fun z => opt a (opt b σ) (names hij z) := fun Q a b σ => partialScore_renameLeaves _ _ _
  set S₁ := S.renameLeaves (names hij)
  set T₁ := T.renameLeaves (names hij)
  -- without `i` and `j` the trees are the same
  have rest : ∀ σ, S₁.partialScore (opt none (opt none σ)) = T₁.partialScore (opt none (opt none σ)) := by
    intro σ
    have key : ∀ {Q : PhyloTree X} {Q' : PhyloTree {z : X // z ≠ i ∧ z ≠ j}}, Q.IsWithout i j Q' →
        (Q.renameLeaves (names hij)).partialScore (opt none (opt none σ)) = Q'.partialScore σ := by
      intro Q Q' hQ
      rw [partialScore_free_eq (P := fun z => z ≠ i ∧ z ≠ j) hQ σ, ← ren Q (free σ)]
      rw [free_of_not (P := fun z => z ≠ i ∧ z ≠ j) σ (by simp : ¬ (i ≠ i ∧ i ≠ j)),
        free_of_not (P := fun z => z ≠ i ∧ z ≠ j) σ (by simp : ¬ (j ≠ i ∧ j ≠ j))]
      congr 3
      ext1 z
      exact (free_val σ z).symm
    rw [key hS', key hT']
    refine partialScore_eq_of_score (i := id) (fun σ => σ) (fun _ _ => rfl) (fun _ x hx => (hx x rfl).elim) (fun f => ?_) σ
    rw [partialScore_some, hs.score_eq]
  -- contract the cherry of `T`
  obtain ⟨G, hG⟩ : ∃ G : PhyloTree (Option {z : X // z ≠ i ∧ z ≠ j}), ∀ a b σ,
      T₁.partialScore (opt a (opt b σ)) = clash a b + G.partialScore (opt (join a b) σ) := by
    have h' : T.IsCherry j i p := h.symm
    let φ : {z : X // z ≠ i} ≃ Option {z : X // z ≠ i ∧ z ≠ j} :=
      { toFun := fun z => if e : z.1 = j then none else some ⟨z.1, z.2, e⟩
        invFun := fun w => match w with
          | none => ⟨j, hij.symm⟩
          | some w => ⟨w.1, w.2.1⟩
        left_inv := fun z => by
          by_cases e : z.1 = j
          · simp only [e, dite_true]; exact Subtype.ext e.symm
          · simp [e]
        right_inv := fun w => by
          rcases w with _ | w
          · simp
          · simp [w.2.2] }
    refine ⟨(contract h').renameLeaves φ, fun a b σ => ?_⟩
    rw [ren', partialScore_contract h', partialScore_renameLeaves]
    have ei : names hij i = none := by simp [names]
    have ej : names hij j = some none := by simp [names, hij.symm]
    rw [ei, ej, opt_none, opt_some, opt_none, clash_comm]
    congr 2
    ext1 z
    by_cases e : z.1 = j
    · simp only [joinAt, e, ite_true, ei, ej, opt_none, opt_some, φ, Equiv.coe_fn_mk, dite_true]
      exact join_comm _ _
    · have : names hij z.1 = some (some ⟨z.1, z.2, e⟩) := by simp [names, z.2, e]
      simp only [joinAt, e, ite_false, this, opt_some, φ, Equiv.coe_fn_mk, dite_false]
  obtain ⟨Sj, hSj⟩ := exists_drop (by rw [Fintype.card_option]; omega) S₁
  obtain ⟨M, hM1, hM2, hM3⟩ := exists_amalgam n Sj G hn fun σ => by
    rw [hSj, rest, hG]; simp [clash, join]
  obtain ⟨R, hR1, hR2, hR3⟩ := exists_amalgam (n + 1) S₁ M (by rw [Fintype.card_option, hn]) fun σ => by
    rw [eq_opt σ, hM1, hSj]
  have low : ∀ (f : Character (Option (Option (Option {z : X // z ≠ i ∧ z ≠ j})))) (σ : Option (Option (Option {z : X // z ≠ i ∧ z ≠ j})) →
      Option Bool), (∀ x b, σ x = some b → f x = b) → R.partialScore σ ≤ R.score f := fun f σ hf => R.partialScore_le_score hf
  refine ⟨R, fun f => ?_, fun f => ?_, ?_, ?_, hR3⟩
  · rw [hR1, ← partialScore_some, ← ren S]
  · rw [hR2, hM2, ← hG, ← partialScore_some, ← ren T]
  · by_contra hcon
    refine hS ?_
    have hX : ∃ c, c ≠ i ∧ c ≠ j := by
      obtain ⟨z⟩ : Nonempty {z : X // z ≠ i ∧ z ≠ j} := Fintype.card_pos_iff.1 (by omega)
      exact ⟨z.1, z.2⟩
    obtain ⟨c, hc1, hc2⟩ := hX
    refine isCherry_of_pair S hij hc1 hc2 (le_trans ?_ (not_lt.1 hcon))
    rw [← partialScore_some, ← ren S, ← hR1]
    refine low _ _ ?_
    rintro (_ | _ | _ | z) b hb
    · simp at hb
    · simpa [pair] using hb
    · simpa [pair] using hb
    · simpa [pair, z.2.1, z.2.2] using hb
  · refine lt_of_lt_of_le hM3 ?_
    rw [score_eq_opt M, ← hR2]
    refine low _ _ ?_
    rintro (_ | _ | _ | z) b hb
    · simpa [pair] using hb
    · simp at hb
    · simpa [pair] using hb
    · simpa [pair] using hb

end Common

/-! ### The sum over three arms -/

section Main

variable {X : Type u} [Fintype X] {T S : PhyloTree X} {i j : X}

/-- The leaves `i`, `j`, `p` of the common tree. -/
def special (W : Type u) : Fin 3 → Option (Option (Option W)) := ![some none, some (some none), none]

theorem special_injective (W : Type u) : Function.Injective (special W) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [special]

open Regraft in
theorem put_opt {W : Type u} [DecidableEq W] (σ : W → Option Bool) (A : Fin 3 → Option Bool) :
    put (special W) (opt none (opt none (opt none σ))) A = opt (A 2) (opt (A 0) (opt (A 1) σ)) := by
  have h := put_special (special_injective W) (opt none (opt none (opt none σ))) A
  ext1 z
  rcases z with _ | _ | _ | z
  · exact h 2
  · exact h 0
  · exact h 1
  · refine put_of_ne _ _ fun t => ?_
    fin_cases t <;> simp [special]

open Regraft Series Classical in
/-- **`Δ(T, S)` as a sum over three arms.** The arms have `n - 2` leaves together, and at most one of them is empty. -/
theorem exists_lead_eq {T' S' : PhyloTree {z : X // z ≠ i ∧ z ≠ j}} {p : T.V} (h : T.IsCherry i j p)
    (hS : ¬ ∃ q, S.IsCherry i j q) (hT' : T.IsWithout i j T') (hS' : S.IsWithout i j S') (hs : T'.Same S') :
    ∃ L : Fin 3 → List ℕ, (∀ t, ∀ d ∈ L t, 1 ≤ d) ∧ (L 0).sum + (L 1).sum + (L 2).sum + 2 = Fintype.card X ∧
      (∀ t t', t ≠ t' → L t ≠ [] ∨ L t' ≠ []) ∧
      T.lead S = val3 Polynomial.X leadForm (av (L 0)) (av (L 1)) (av (L 2)) := by
  obtain ⟨R, hRS, hRT, h01, h21, h20⟩ := exists_common h hS hT' hS' hs
  have hcard := card_without h.ne
  have hc : Fintype.card (Option (Option (Option {z : X // z ≠ i ∧ z ≠ j}))) = Fintype.card {z : X // z ≠ i ∧ z ≠ j} + 3 := by
    simp only [Fintype.card_option]
  obtain ⟨L, hL1, hL2, hL3, hL4⟩ := exists_arms _ R hc (special _) sizes (special_injective _)
    (fun t => by fin_cases t <;> rfl) (fun x hx => by
      rcases x with _ | _ | _ | x
      exacts [(hx 2 rfl).elim, (hx 0 rfl).elim, (hx 1 rfl).elim, le_rfl])
  have hsum : ∑ x : Option (Option (Option {z : X // z ≠ i ∧ z ≠ j})), sizes x = Fintype.card {z : X // z ≠ i ∧ z ≠ j} := by
    simp [Fintype.sum_option, sizes]
  refine ⟨L, hL1, by rw [hL2, hsum, hcard], ?_, ?_⟩
  · have sym : ∀ a b, pair a b = (pair b a : Character (Option (Option (Option {z : X // z ≠ i ∧ z ≠ j})))) := fun a b => by
      ext1 z; simp [pair, or_comm]
    intro t t' htt
    refine hL3 t t' htt ?_
    fin_cases t <;> fin_cases t' <;> first | exact absurd rfl htt | skip
    exacts [h01, by rw [sym]; exact h20, by rw [sym]; exact h01, by rw [sym]; exact h21, h20, h21]
  -- the sum for given states of `i` and `j`
  have part : ∀ a b : Bool, ∑ f : {z : X // z ≠ i ∧ z ≠ j} → Bool,
      Polynomial.X ^ R.partialScore (opt (join (some a) (some b)) (opt none (opt none fun z => some (f z)))) *
        (((-(clash (some a) (some b) : ℤ) + R.partialScore (opt none (opt (some a) (opt (some b) fun z => some (f z)))) -
          R.partialScore (opt (join (some a) (some b)) (opt none (opt none fun z => some (f z)))) : ℤ)) : ℤ[X]) =
      threeSum (fun n => (n : ℤ[X])) L ![some a, some b, none] ![none, none, join (some a) (some b)] (-(clash (some a) (some b) : ℤ)) := by
    intro a b
    rw [← hL4, sum_sizes]
    refine sum_congr rfl fun f _ => ?_
    rw [put_opt, put_opt]
    rfl
  have total : T.lead S = ∑ a : Bool, ∑ b : Bool, Polynomial.X ^ clash (some a) (some b) *
      threeSum (fun n => (n : ℤ[X])) L ![some a, some b, none] ![none, none, join (some a) (some b)] (-(clash (some a) (some b) : ℤ)) := by
    rw [lead]
    rw [Fintype.sum_equiv ((names h.ne).arrowCongr (Equiv.refl Bool)) _
      (fun g : Option (Option {z : X // z ≠ i ∧ z ≠ j}) → Bool => C ((S.score (fun x => g (names h.ne x)) : ℤ) -
        T.score fun x => g (names h.ne x)) * Polynomial.X ^ T.score fun x => g (names h.ne x))
      (fun f => by simp [Equiv.arrowCongr, Function.comp_def])]
    rw [sum_optC]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_optC]
    refine sum_congr rfl fun b _ => ?_
    rw [← part, mul_sum]
    refine sum_congr rfl fun f _ => ?_
    have ei : names h.ne i = none := by simp [names]
    have ej : names h.ne j = some none := by simp [names, h.ne.symm]
    have ez : ∀ z : {z : X // z ≠ i ∧ z ≠ j}, names h.ne z.1 = some (some z) := fun z => by simp [names, z.2.1, z.2.2]
    rw [hRS, hRT]
    simp only [ei, ej, ez, optC]
    rw [pow_add, show ∀ n : ℤ, (C n : ℤ[X]) = (n : ℤ[X]) from fun n => by simp]
    push_cast
    ring
  rw [total]
  simp only [Fintype.sum_bool, clash, join, ite_true, ite_false, Bool.true_eq_false, Bool.false_eq_true, pow_zero, one_mul, pow_one,
    Nat.cast_zero, Nat.cast_one, neg_zero]
  rw [threeSum_eq (A0 := endsLeft true) (A1 := endsLeft true) (A2 := endsRight true) (fun F c => walk_left F _ _ c)
      (fun F c => walk_left F _ _ c) (fun F c => walk_right F _ _ c),
    threeSum_eq (A0 := endsLeft true) (A1 := endsLeft false) (A2 := endsNone) (fun F c => walk_left F _ _ c)
      (fun F c => walk_left F _ _ c) (fun F c => walk_none F _ c),
    threeSum_eq (A0 := endsLeft false) (A1 := endsLeft true) (A2 := endsNone) (fun F c => walk_left F _ _ c)
      (fun F c => walk_left F _ _ c) (fun F c => walk_none F _ c),
    threeSum_eq (A0 := endsLeft false) (A1 := endsLeft false) (A2 := endsRight false) (fun F c => walk_left F _ _ c)
      (fun F c => walk_left F _ _ c) (fun F c => walk_right F _ _ c)]
  simp only [leadForm, val3_add, val3_smul, ev_cons, ev_nil]
  push_cast
  ring

/-- **The coefficients of `(1 + 2 z) ^ a * Δ(T, S)` are positive** if `T` and `S` are the same tree without the leaves `i` and `j`,
which are a cherry of `T` but not of `S`: for all `k ≥ 1` and `a` with `n + 2 a ≥ 3 k + 3`. -/
theorem lead_pos_of_same_rest {T' S' : PhyloTree {z : X // z ≠ i ∧ z ≠ j}} {p : T.V} (h : T.IsCherry i j p)
    (hS : ¬ ∃ q, S.IsCherry i j q) (hT' : T.IsWithout i j T') (hS' : S.IsWithout i j S') (hs : T'.Same S') {k a : ℕ} (hk : 1 ≤ k)
    (hn : 3 * k + 3 ≤ Fintype.card X + 2 * a) : 0 < ((1 + 2 * Polynomial.X) ^ a * T.lead S).coeff k := by
  obtain ⟨L, h1, h2, h3, h4⟩ := exists_lead_eq h hS hT' hS' hs
  rw [h4]
  exact Series.coeff_leadForm_pos (h1 0) (h1 1) (h1 2) (h3 0 1 (by decide)) (h3 0 2 (by decide)) (h3 1 2 (by decide)) hk (by omega)

open Classical in
/-- **J\* if the trees are the same without the cherry**, for all `k`. -/
theorem cherryStep_of_same_rest {T' S' : PhyloTree {z : X // z ≠ i ∧ z ≠ j}} {p : T.V} (h : T.IsCherry i j p)
    (hS : ¬ ∃ q, S.IsCherry i j q) (hT' : T.IsWithout i j T') (hS' : S.IsWithout i j S') (hs : T'.Same S') :
    T.CherryStep S T' S' := by
  intro k a hk hn
  rw [hs.lead_eq_zero, mul_zero, sub_zero]
  exact (lead_pos_of_same_rest h hS hT' hS' hs hk hn).le

/-- **Fischer's Conjecture 2 for these pairs of trees**: for `k ≥ 1` and `n ≥ 3 k + 3`, the tree `T` has a smaller total score on
the alignment `A_k(T)` than `S`. -/
theorem totalScore_lt_of_same_rest {T' S' : PhyloTree {z : X // z ≠ i ∧ z ≠ j}} {p : T.V} (h : T.IsCherry i j p)
    (hS : ¬ ∃ q, S.IsCherry i j q) (hT' : T.IsWithout i j T') (hS' : S.IsWithout i j S') (hs : T'.Same S') {k : ℕ} (hk : 1 ≤ k)
    (hn : 3 * k + 3 ≤ Fintype.card X) : T.totalScore (T.alignment k) < S.totalScore (T.alignment k) := by
  have := lead_pos_of_same_rest h hS hT' hS' hs (a := 0) hk (by omega)
  rw [pow_zero, one_mul, coeff_lead] at this
  omega

end Main

end PhyloTree

end Parsimony
