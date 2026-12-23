module

public import Parsimony.PackedTest

/-!
# Testing all sizes

`sizesOk` runs through all sizes `t ≤ M` of the common subtrees and tests P* for each of them, for all pairs of trees in
the list `J` at once. The kernel evaluates it on natural numbers, and `allSizes_of_sizesOk` says that the answer `true`
proves P* for all these sizes and pairs.
-/

@[expose] public section

namespace Parsimony

open Polynomial Finset

/-! ## Tables of packed numbers -/

/-- `x + c y`, reduced modulo `Q`, in every entry. -/
def tableComb (Q c : ℕ) : (f : ℕ) → SizeTable ℕ f → SizeTable ℕ f → SizeTable ℕ f
  | 0, x, y => Nat.mod (Nat.add x (Nat.mul c y)) Q
  | f + 1, x, y => (tableComb Q c f x.1 y.1, tableComb Q c f x.2 y.2)

section Rep

variable {ι : Type*} (J : List ι) (w D : ℕ)

/-- The table `x` holds the tables `g j` of polynomials. -/
def Rep : (f : ℕ) → (ι → SizeTable ℤ[X] f) → SizeTable ℕ f → ℕ → ℕ → Prop
  | 0, g, x, d, b => Rep₀ J w D g x d b
  | f + 1, g, x, d, b => Rep f (fun j => (g j).1) x.1 d b ∧ Rep f (fun j => (g j).2) x.2 d b

variable {J w D}

theorem Rep₀.tableComb {g h : ι → ℤ[X]} {x y d₁ d₂ d b₁ b₂ b c s : ℕ} {k : ℤ} (hg : Rep₀ J w D g x d₁ b₁)
    (hh : Rep₀ J w D h y d₂ b₂) (h1 : d₁ ≤ d) (h2 : d₂ + s ≤ d) (hb : b₁ + k.natAbs * b₂ ≤ b)
    (hc : ((c : ℕ) : ZMod (base w J.length ^ D)) = ((k * (base w J.length : ℤ) ^ s : ℤ) : ZMod (base w J.length ^ D))) :
    Rep₀ J w D (fun j => g j + (C k * (X : ℤ[X]) ^ s) * h j) (Nat.mod (Nat.add x (Nat.mul c y)) (base w J.length ^ D)) d b := by
  obtain ⟨g1, g2, g3⟩ := hg
  obtain ⟨k1, k2, k3⟩ := hh
  refine ⟨fun j hj => ?_, fun j hj i => ?_, ?_⟩
  · refine natDegree_add_le_of_degree_le ((g1 j hj).trans h1) (natDegree_mul_le.trans ?_)
    have := natDegree_C_mul_X_pow_le k s
    have := k1 j hj
    omega
  · have e1 : (C k * (X : ℤ[X]) ^ s * h j).coeff i = k * (if s ≤ i then (h j).coeff (i - s) else 0) := by
      rw [mul_assoc, coeff_C_mul, mul_comm (X ^ s), coeff_mul_X_pow']
    have e2 : |if s ≤ i then (h j).coeff (i - s) else 0| ≤ b₂ := by
      split_ifs
      · exact k2 j hj _
      · simp
    rw [coeff_add, e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have e3 : ((b₁ + k.natAbs * b₂ : ℕ) : ℤ) ≤ b := by exact_mod_cast hb
    push_cast at e3
    have := mul_le_mul_of_nonneg_left e2 (abs_nonneg k)
    linarith [g2 j hj i]
  · change (((x + c * y) % base w J.length ^ D : ℕ) : ZMod (base w J.length ^ D)) = _
    rw [ZMod.natCast_mod]
    push_cast at hc ⊢
    rw [packPoly_add_mul, eval_add, eval_mul, eval_mul, eval_C, eval_pow, eval_X, g3, k3, hc]
    push_cast
    ring

theorem Rep.tableComb : ∀ (f : ℕ) {g h : ι → SizeTable ℤ[X] f} {x y : SizeTable ℕ f} {d₁ d₂ d b₁ b₂ b c s : ℕ} {k : ℤ},
    Rep J w D f g x d₁ b₁ → Rep J w D f h y d₂ b₂ → d₁ ≤ d → d₂ + s ≤ d → b₁ + k.natAbs * b₂ ≤ b →
    ((c : ℕ) : ZMod (base w J.length ^ D)) = ((k * (base w J.length : ℤ) ^ s : ℤ) : ZMod (base w J.length ^ D)) →
    Rep J w D f (fun j => g j + (C k * (X : ℤ[X]) ^ s) • h j) (tableComb (base w J.length ^ D) c f x y) d b
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, hg, hh, h1, h2, hb, hc => Rep₀.tableComb hg hh h1 h2 hb hc
  | f + 1, _, _, _, _, _, _, _, _, _, _, _, _, _, hg, hh, h1, h2, hb, hc =>
    ⟨Rep.tableComb f hg.1 hh.1 h1 h2 hb hc, Rep.tableComb f hg.2 hh.2 h1 h2 hb hc⟩

theorem Rep.mono : ∀ (f : ℕ) {g : ι → SizeTable ℤ[X] f} {x : SizeTable ℕ f} {d d' b b' : ℕ}, Rep J w D f g x d b → d ≤ d' →
    b ≤ b' → Rep J w D f g x d' b'
  | 0, _, _, _, _, _, _, h, hd, hb =>
    ⟨fun j hj => (h.1 j hj).trans hd, fun j hj i => (h.2.1 j hj i).trans (by exact_mod_cast hb), h.2.2⟩
  | f + 1, _, _, _, _, _, _, h, hd, hb => ⟨Rep.mono f h.1 hd hb, Rep.mono f h.2 hd hb⟩

/-- One step of the recursion. -/
theorem Rep.next {f : ℕ} {g h : ι → SizeTable ℤ[X] f} {x y : SizeTable ℕ f} {d d' b b' : ℕ} (hg : Rep J w D f g x d b)
    (hh : Rep J w D f h y d' b') (hd : d' ≤ d + 1) :
    Rep J w D f (fun j => h j + (2 * (X : ℤ[X])) • g j) (Parsimony.tableComb (base w J.length ^ D) (2 * base w J.length) f y x)
      (d + 1) (b' + 2 * b) := by
  have := Rep.tableComb f (s := 1) (k := 2) (c := 2 * base w J.length) (d := d + 1) (b := b' + 2 * b) hh hg hd le_rfl le_rfl
    (by push_cast; ring)
  rwa [pow_one] at this

end Rep

/-! ## All sizes up to `M` -/

/-- P* for all sizes `t ≤ M` except those in `E`; `n - f` is the sum of the sizes that are fixed already. -/
def AllSizes (M : ℕ) : (f : ℕ) → (List ℕ → Bool) → SizeTable ℤ[X] f → ℕ → Prop
  | 0, E, p, n => p.coeff 0 = 0 → E [] = false → PStar p n
  | f + 1, E, F, n => ∀ t ≤ M, AllSizes M f (fun l => E (t :: l)) (seq (X : ℤ[X]) F.1 F.2 t) (n + t)

/-- Apply `step` to `u` terms of the sequence that starts with `x`, `y`; `c` stands for `2 z`. -/
def seqOk (Q c f : ℕ) (step : ℕ → SizeTable ℕ f → (d b : ℕ) → Bool) : (u i : ℕ) → (x y : SizeTable ℕ f) → (d d' b b' : ℕ) → Bool
  | 0, _, _, _, _, _, _, _ => true
  | u + 1, i, x, y, d, d', b, b' =>
    step i x d b && seqOk Q c f step u (i + 1) y (tableComb Q c f y x) d' (d + 1) b' (b' + 2 * b)

/-- `ns` lists the possible numbers of leaves. -/
def sizesOk (w m D L M : ℕ) (ns : List ℕ) : (f : ℕ) → (List ℕ → Bool) → SizeTable ℕ f → (n d b : ℕ) → Bool
  | 0, E, x, n, d, b => E [] || ns.any fun a => Nat.beq a n && testOk w m D L (Nat.max L (a - 3)) a x d b
  | f + 1, E, F, n, d, b =>
    seqOk (base w m ^ D) (2 * base w m) f (fun i x d b => sizesOk w m D L M ns f (fun l => E (i :: l)) x (n + i) d b)
      (M + 1) 0 F.1 F.2 d d b b

section Sound

variable {ι : Type*} {J : List ι} {w D : ℕ}

theorem of_seqOk {f : ℕ} {step : ℕ → SizeTable ℕ f → (d b : ℕ) → Bool} {P : ℕ → (ι → SizeTable ℤ[X] f) → Prop}
    (hs : ∀ i g x d b, step i x d b = true → Rep J w D f g x d b → P i g) :
    ∀ (u i : ℕ) (x y : SizeTable ℕ f) (d d' b b' : ℕ) (g h : ι → SizeTable ℤ[X] f),
      seqOk (base w J.length ^ D) (2 * base w J.length) f step u i x y d d' b b' = true → d' ≤ d + 1 → d ≤ d' →
      Rep J w D f g x d b → Rep J w D f h y d' b' → ∀ e < u, P (i + e) fun j => seq (X : ℤ[X]) (g j) (h j) e
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e, he => absurd he (Nat.not_lt_zero _)
  | u + 1, i, x, y, d, d', b, b', g, h, hok, h1, h2, hg, hh, e, he => by
    rw [seqOk, Bool.and_eq_true] at hok
    cases e with
    | zero => exact hs i g x d b hok.1 hg
    | succ e =>
      have := of_seqOk hs u (i + 1) y _ d' (d + 1) b' (b' + 2 * b) h _ hok.2 (by omega) (by omega) hh (Rep.next hg hh h1) e
        (by omega)
      have e1 : ∀ j, seq (X : ℤ[X]) (h j) (h j + (2 * (X : ℤ[X])) • g j) e = seq (X : ℤ[X]) (g j) (h j) (e + 1) := fun j => by
        rw [add_comm e 1, ← seq_shift]; rfl
      simp only [e1] at this
      rwa [show i + 1 + e = i + (e + 1) by ring] at this

theorem allSizes_of_sizesOk {L M : ℕ} {ns : List ℕ} : ∀ (f : ℕ) (E : List ℕ → Bool) (F : SizeTable ℕ f) (n d b : ℕ)
    (g : ι → SizeTable ℤ[X] f), sizesOk w J.length D L M ns f E F n d b = true → Rep J w D f g F d b →
      ∀ j ∈ J, AllSizes M f E (g j) n
  | 0, E, x, n, d, b, g, h, hg, j, hj => by
    intro h0 hE
    rw [sizesOk, hE, Bool.false_or, List.any_eq_true] at h
    obtain ⟨a, -, h⟩ := h
    rw [Bool.and_eq_true] at h
    obtain rfl := Nat.eq_of_beq_eq_true h.1
    exact pStar_of_testOk h.2 hg j hj h0
  | f + 1, E, F, n, d, b, g, h, hg, j, hj => by
    intro t ht
    have := of_seqOk (P := fun i g => ∀ j ∈ J, AllSizes M f (fun l => E (i :: l)) (g j) (n + i))
      (fun i g x d b h hg => allSizes_of_sizesOk f _ x (n + i) d b g h hg) (M + 1) 0 F.1 F.2 d d b b _ _ h (by omega) le_rfl
      hg.1 hg.2 t (by omega) j hj
    rwa [Nat.zero_add] at this

end Sound

end Parsimony
