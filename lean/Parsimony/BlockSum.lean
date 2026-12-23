module

public import Parsimony.Blocks
public import Parsimony.Sequences
public import Parsimony.Distribution
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The excess as a polynomial, and what contracting a common cherry does to it

Section 1 of `verschmelzen/BEWEIS.md`. `excess T S t` is the polynomial `Δ`: the sum over all partial characters `σ` of
`z ^ (score on T) * (score on S - score on T)`, where a leaf `x` that stands for a rooted subtree with `t x + 1` leaves
has the weight `msgWeight (t x) (σ x)`. For `t = 0` its coefficients are the differences of the total scores that the
conjecture compares. Contracting a common cherry adds the sizes and does not change the excess (`excess_contract`).
-/

@[expose] public section

universe u

namespace Parsimony

open Polynomial Finset

/-- A rooted tree with `t + 1` leaves has the generating function `msgWeight t s` for the characters that send the message
`s` to its root, counted by the number of changes. -/
noncomputable def msgWeight (t : ℕ) (s : Option Bool) : ℤ[X] :=
  seq (X : ℤ[X]) (if s = none then 0 else 1) (if s = none then 2 * X else 1) t

theorem msgWeight_add_two (t : ℕ) (s : Option Bool) :
    msgWeight (t + 2) s = msgWeight (t + 1) s + 2 * X * msgWeight t s := rfl

@[simp] theorem msgWeight_zero (s : Option Bool) : msgWeight 0 s = if s = none then 0 else 1 := rfl
@[simp] theorem msgWeight_one (s : Option Bool) : msgWeight 1 s = if s = none then 2 * X else 1 := rfl

/-- The characters on two rooted trees with a common root that send the message `q`. -/
noncomputable def cherrySum (q : Option Bool) (a b : ℕ) : ℤ[X] :=
  ∑ r : Option Bool, ∑ s : Option Bool,
    (if join r s = q then X ^ clash r s else 0) * (msgWeight a r * msgWeight b s)

theorem cherrySum_left (q : Option Bool) (u v : ℕ) :
    cherrySum q (u + 2) v = cherrySum q (u + 1) v + (2 * (X : ℤ[X])) • cherrySum q u v := by
  simp only [cherrySum, smul_eq_mul, mul_sum, ← sum_add_distrib, msgWeight_add_two]
  exact sum_congr rfl fun r _ => sum_congr rfl fun s _ => by ring

theorem cherrySum_right (q : Option Bool) (u v : ℕ) :
    cherrySum q u (v + 2) = cherrySum q u (v + 1) + (2 * (X : ℤ[X])) • cherrySum q u v := by
  simp only [cherrySum, smul_eq_mul, mul_sum, ← sum_add_distrib, msgWeight_add_two]
  exact sum_congr rfl fun r _ => sum_congr rfl fun s _ => by ring

theorem cherrySum_none (a b : ℕ) : cherrySum none a b = msgWeight a none * msgWeight b none +
    X * (msgWeight a (some true) * msgWeight b (some false) + msgWeight a (some false) * msgWeight b (some true)) := by
  have h : ∀ r s, (if join r s = none then (X : ℤ[X]) ^ clash r s else 0) =
      if r = none ∧ s = none then 1 else if r ≠ none ∧ s ≠ none ∧ r ≠ s then X else 0 := by
    rintro (_ | _ | _) (_ | _ | _) <;> simp [join, clash]
  simp only [cherrySum, h, Fintype.sum_option, Fintype.sum_bool]
  simp
  ring

theorem cherrySum_some (c : Bool) (a b : ℕ) : cherrySum (some c) a b = msgWeight a none * msgWeight b (some c) +
    msgWeight a (some c) * msgWeight b none + msgWeight a (some c) * msgWeight b (some c) := by
  have h : ∀ r s, (if join r s = some c then (X : ℤ[X]) ^ clash r s else 0) =
      if (r = none ∧ s = some c) ∨ (r = some c ∧ s = none) ∨ (r = some c ∧ s = some c) then 1 else 0 := by
    rcases c with _ | _ <;> rintro (_ | _ | _) (_ | _ | _) <;> simp [join, clash]
  simp only [cherrySum, h, Fintype.sum_option, Fintype.sum_bool]
  rcases c with _ | _ <;> simp <;> ring

/-- Two rooted trees with a common root count like one rooted tree with as many leaves. -/
theorem cherrySum_eq (a b : ℕ) (q : Option Bool) : cherrySum q a b = msgWeight (a + b + 1) q := by
  have h00 : cherrySum q 0 0 = msgWeight 1 q := by
    rcases q with _ | _ | _ <;> simp [cherrySum_none, cherrySum_some]; ring
  have h01 : cherrySum q 0 1 = msgWeight 2 q := by
    rcases q with _ | _ | _ <;> simp [cherrySum_none, cherrySum_some, msgWeight_add_two] <;> ring
  have h10 : cherrySum q 1 0 = cherrySum q 0 1 := by
    rcases q with _ | _ | _ <;> simp [cherrySum_none, cherrySum_some]
  have h11 : cherrySum q 1 1 = cherrySum q 0 1 + (2 * (X : ℤ[X])) • cherrySum q 0 0 := by
    rcases q with _ | _ | _ <;> simp [cherrySum_none, cherrySum_some] <;> ring
  rw [eq_seq_add (X : ℤ[X]) (cherrySum_left q) (cherrySum_right q) h10 h11 a b, h00, h01]
  exact (seq_shift (X : ℤ[X]) _ _ 1 (a + b)).trans (congrArg (fun t => msgWeight t q) (by ring))

namespace PhyloTree

variable {X₀ : Type*} [Fintype X₀] [DecidableEq X₀]

/-- The polynomial `Δ` of the paper proof. -/
noncomputable def excess (T S : PhyloTree X₀) (t : X₀ → ℕ) : ℤ[X] :=
  ∑ σ : X₀ → Option Bool, X ^ T.partialScore σ * ((S.partialScore σ : ℤ[X]) - (T.partialScore σ : ℤ[X])) *
    ∏ x, msgWeight (t x) (σ x)

/-- The sizes after contracting the cherry `x`, `y`. -/
def addSize (t : X₀ → ℕ) (x y : X₀) (z : {z : X₀ // z ≠ y}) : ℕ := if z.1 = x then t x + t y + 1 else t z.1

theorem prod_univ_split {M : Type*} [CommMonoid M] {x y : X₀} (hne : x ≠ y) (g : X₀ → M) :
    ∏ z, g z = g x * g y * ∏ z ∈ (univ : Finset {z : X₀ // z ≠ y}).erase ⟨x, hne⟩, g z.1 := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun z => z ≠ y) g,
    ← mul_prod_erase (univ : Finset {z : X₀ // z ≠ y}) (fun z => g z.1) (mem_univ ⟨x, hne⟩)]
  have : ∏ i : {z // ¬ z ≠ y}, g i.1 = g y := by
    rw [Fintype.prod_eq_single ⟨y, by simp⟩]
    rintro ⟨z, hz⟩ hz'
    exact (hz' (Subtype.ext (by simpa using hz))).elim
  rw [this]
  exact mul_right_comm _ _ _

theorem sum_addSize {x y : X₀} (hne : x ≠ y) (t : X₀ → ℕ) : ∑ z, (addSize t x y z + 1) = ∑ z, (t z + 1) := by
  have e1 : ∑ x, (t x + 1) = (t x + 1) + (t y + 1) +
      ∑ z ∈ (univ : Finset {z : X₀ // z ≠ y}).erase ⟨x, hne⟩, (t z.1 + 1) :=
    prod_univ_split (M := Multiplicative ℕ) hne fun z => t z + 1
  rw [e1, ← add_sum_erase _ _ (mem_univ (⟨x, hne⟩ : {z : X₀ // z ≠ y}))]
  congr 1
  · simp [addSize]; ring
  · refine sum_congr rfl fun z hz => ?_
    have : z.1 ≠ x := fun e => (mem_erase.1 hz).1 (Subtype.ext e)
    simp [addSize, this]

/-- **Contracting a common cherry** adds the two sizes and does not change the excess. -/
theorem excess_contract {T S : PhyloTree X₀} {x y : X₀} {p : T.V} {p' : S.V} (h : T.IsCherry x y p)
    (h' : S.IsCherry x y p') (t : X₀ → ℕ) :
    T.excess S t = (contract h).excess (contract h') (addSize t x y) := by
  have hne := h.ne
  unfold excess
  rw [← sum_fiberwise (univ : Finset (X₀ → Option Bool)) (fun σ => joinAt σ x y)]
  refine sum_congr rfl fun τ _ => ?_
  let R : ℤ[X] := ∏ z ∈ (univ : Finset {z : X₀ // z ≠ y}).erase ⟨x, hne⟩, msgWeight (t z.1) (τ z)
  let D : ℤ[X] := X ^ (contract h).partialScore τ * (((contract h').partialScore τ : ℤ[X]) - ((contract h).partialScore τ : ℤ[X]))
  have hR : ∏ z, msgWeight (addSize t x y z) (τ z) = msgWeight (t x + t y + 1) (τ ⟨x, hne⟩) * R := by
    rw [← mul_prod_erase _ _ (mem_univ (⟨x, hne⟩ : {z : X₀ // z ≠ y}))]
    congr 1
    · simp [addSize]
    · refine prod_congr rfl fun z hz => ?_
      have : z.1 ≠ x := fun e => (mem_erase.1 hz).1 (Subtype.ext e)
      simp [addSize, this]
  have hval : ∀ σ ∈ univ.filter (fun σ : X₀ → Option Bool => joinAt σ x y = τ),
      X ^ T.partialScore σ * ((S.partialScore σ : ℤ[X]) - (T.partialScore σ : ℤ[X])) * ∏ z, msgWeight (t z) (σ z) =
        D * R * (X ^ clash (σ x) (σ y) * (msgWeight (t x) (σ x) * msgWeight (t y) (σ y))) := by
    intro σ hσ
    have hσ : joinAt σ x y = τ := (mem_filter.1 hσ).2
    have hr : ∏ z ∈ (univ : Finset {z : X₀ // z ≠ y}).erase ⟨x, hne⟩, msgWeight (t z.1) (σ z.1) = R := by
      refine prod_congr rfl fun z hz => ?_
      have : z.1 ≠ x := fun e => (mem_erase.1 hz).1 (Subtype.ext e)
      rw [← hσ, joinAt, ite_eq_right this]
    rw [prod_univ_split hne, hr, partialScore_contract h σ, partialScore_contract h' σ, hσ, pow_add]
    push_cast
    ring
  rw [sum_congr rfl hval, ← mul_sum, hR, ← cherrySum_eq]
  have hsum : ∑ σ ∈ univ.filter (fun σ : X₀ → Option Bool => joinAt σ x y = τ),
      (X ^ clash (σ x) (σ y) * (msgWeight (t x) (σ x) * msgWeight (t y) (σ y)) : ℤ[X]) =
      cherrySum (τ ⟨x, hne⟩) (t x) (t y) := by
    simp only [cherrySum, ite_mul, zero_mul]
    rw [← Fintype.sum_prod_type', ← sum_filter]
    refine sum_bij' (fun σ _ => (σ x, σ y))
      (fun q _ => fun z => if hz : z = y then q.2 else if z = x then q.1 else τ ⟨z, hz⟩) ?_ ?_ ?_ ?_ ?_
    · intro σ hσ
      have hσ : joinAt σ x y = τ := (mem_filter.1 hσ).2
      exact mem_filter.2 ⟨mem_univ _, by rw [← hσ]; simp [joinAt]⟩
    · rintro ⟨r, s⟩ hq
      have hq := (mem_filter.1 hq).2
      refine mem_filter.2 ⟨mem_univ _, funext fun z => ?_⟩
      by_cases hz : z.1 = x
      · obtain rfl : z = ⟨x, hne⟩ := Subtype.ext hz
        simpa [joinAt, hne] using hq
      · simp [joinAt, hz, z.2]
    · intro σ hσ
      have hσ : joinAt σ x y = τ := (mem_filter.1 hσ).2
      funext z
      by_cases hz : z = y
      · simp [hz]
      by_cases hzx : z = x
      · simp [hzx, hne]
      · simp [hz, hzx, ← hσ, joinAt]
    · rintro ⟨r, s⟩ _
      simp [hne]
    · intro σ _; rfl
  rw [hsum]
  ring

/-- For single leaves the excess counts characters. -/
theorem coeff_excess_zero (T S : PhyloTree X₀) (k : ℕ) :
    (T.excess S fun _ => 0).coeff k = (S.totalScore (T.alignment k) : ℤ) - T.totalScore (T.alignment k) := by
  classical
  have h1 : T.excess S (fun _ => 0) =
      ∑ f : Character X₀, X ^ T.score f * ((S.score f : ℤ[X]) - (T.score f : ℤ[X])) := by
    unfold excess
    symm
    refine sum_of_injOn (fun f x => some (f x)) (fun f _ g _ hfg => funext fun x => Option.some.inj (congrFun hfg x))
      (fun f _ => mem_univ _) ?_ ?_
    · intro σ _ hσ
      have : ∃ x, σ x = none := by
        by_contra hcon
        push Not at hcon
        refine hσ ⟨fun x => (σ x).getD true, mem_univ _, funext fun x => ?_⟩
        obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (hcon x)
        simp [hb]
      obtain ⟨x, hx⟩ := this
      rw [prod_eq_zero (mem_univ x) (by simp [hx]), mul_zero]
    · intro f _
      simp [partialScore_some]
  rw [h1, finsetSum_coeff, totalScore, totalScore, Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
  have h2 : T.alignment k = univ.filter fun f => T.score f = k := by
    ext f; simp [alignment]
  rw [h2, sum_filter]
  refine sum_congr rfl fun f _ => ?_
  have h3 : ((S.score f : ℤ[X]) - (T.score f : ℤ[X])) = C ((S.score f : ℤ) - T.score f) := by simp
  rw [h3, mul_comm, coeff_C_mul, coeff_X_pow]
  split_ifs with h h' h'
  · ring
  · exact (h' h.symm).elim
  · exact (h h'.symm).elim
  · ring

/-- Two trees that are composed of at most `m` common rooted subtrees come from two trees with `m` leaves. -/
theorem ComposedOf.exists_small {m : ℕ} : ∀ (n : ℕ) {X₀ : Type u} [Fintype X₀] [DecidableEq X₀] (T S : PhyloTree X₀)
    (t : X₀ → ℕ), Fintype.card X₀ = n + m → T.ComposedOf S m → (∃ σ, T.partialScore σ ≠ S.partialScore σ) →
    ∃ (Y : Type u) (_ : Fintype Y) (_ : DecidableEq Y) (T' S' : PhyloTree Y) (t' : Y → ℕ), Fintype.card Y = m ∧
      (∃ σ, T'.partialScore σ ≠ S'.partialScore σ) ∧ ∑ y, (t' y + 1) = ∑ x, (t x + 1) ∧ T.excess S t = T'.excess S' t'
  | 0, X₀, _, _, T, S, t, hn, _, hne => ⟨X₀, _, _, T, S, t, by omega, hne, rfl, rfl⟩
  | n + 1, X₀, _, _, T, S, t, hn, hc, hne => by
    obtain ⟨x, y, p, p', h, h', hc'⟩ := hc.exists_contract (by omega)
    have hcard := card_ne_add_one y
    obtain ⟨σ, hσ⟩ := hne
    obtain ⟨Y, i1, i2, T', S', t', h1, h2, h3, h4⟩ := ComposedOf.exists_small n (contract h) (contract h') (addSize t x y)
      (by omega) hc' ⟨joinAt σ x y, fun e => hσ (by rw [partialScore_contract h, partialScore_contract h', e])⟩
    refine ⟨Y, i1, i2, T', S', t', h1, h2, h3.trans (sum_addSize h.ne t), (excess_contract h h' t).trans h4⟩

end PhyloTree

end Parsimony
