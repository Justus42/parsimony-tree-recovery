module

public import Parsimony.LeafCheck

/-!
# The checker

`chk` follows a certificate (`Cert`) that says how the induction runs: which two sizes are merged with which `r`, and
where the case of one size is reached. All pairs of trees in the list `J` are treated at once. The kernel evaluates
`chk` on natural numbers, and `claim_of_chk` says that the answer `true` proves `Claim` for every pair in `J`.
-/

@[expose] public section

namespace Parsimony

open Polynomial Finset

/-! ## Tables of packed numbers -/

/-- `x + c y`, reduced modulo `Q`, in every entry. -/
def comb (Q c : ℕ) : (f : ℕ) → Table ℕ f → Table ℕ f → Table ℕ f
  | 0, x, y => Nat.mod (Nat.add x (Nat.mul c y)) Q
  | f + 1, x, y => (comb Q c f x.1 y.1, comb Q c f x.2 y.2)

/-- The terms `t` and `t + 1` of the sequence that starts with `a`, `b`; `c` stands for `2 z`. -/
def run (Q c f : ℕ) (a b : Table ℕ f) (t : ℕ) : Table ℕ f × Table ℕ f :=
  Nat.rec (a, b) (fun _ p => (p.2, comb Q c f p.2 p.1)) t

section Rep

variable {ι : Type*} (J : List ι) (w D : ℕ)

/-- The table `x` holds the tables `g j` of polynomials. -/
def Rep : (f : ℕ) → (ι → Table ℤ[X] f) → Table ℕ f → ℕ → ℕ → Prop
  | 0, g, x, d, b => Rep₀ J w D g x d b
  | f + 1, g, x, d, b => Rep f (fun j => (g j).1) x.1 d b ∧ Rep f (fun j => (g j).2) x.2 d b

variable {J w D}

theorem Rep₀.comb {g h : ι → ℤ[X]} {x y d₁ d₂ d b₁ b₂ b c s : ℕ} {k : ℤ} (hg : Rep₀ J w D g x d₁ b₁)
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

theorem Rep.comb : ∀ (f : ℕ) {g h : ι → Table ℤ[X] f} {x y : Table ℕ f} {d₁ d₂ d b₁ b₂ b c s : ℕ} {k : ℤ},
    Rep J w D f g x d₁ b₁ → Rep J w D f h y d₂ b₂ → d₁ ≤ d → d₂ + s ≤ d → b₁ + k.natAbs * b₂ ≤ b →
    ((c : ℕ) : ZMod (base w J.length ^ D)) = ((k * (base w J.length : ℤ) ^ s : ℤ) : ZMod (base w J.length ^ D)) →
    Rep J w D f (fun j => g j + (C k * (X : ℤ[X]) ^ s) • h j) (comb (base w J.length ^ D) c f x y) d b
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, hg, hh, h1, h2, hb, hc => Rep₀.comb hg hh h1 h2 hb hc
  | f + 1, _, _, _, _, _, _, _, _, _, _, _, _, _, hg, hh, h1, h2, hb, hc =>
    ⟨Rep.comb f hg.1 hh.1 h1 h2 hb hc, Rep.comb f hg.2 hh.2 h1 h2 hb hc⟩

theorem Rep.mono : ∀ (f : ℕ) {g : ι → Table ℤ[X] f} {x : Table ℕ f} {d d' b b' : ℕ}, Rep J w D f g x d b → d ≤ d' →
    b ≤ b' → Rep J w D f g x d' b'
  | 0, _, _, _, _, _, _, h, hd, hb =>
    ⟨fun j hj => (h.1 j hj).trans hd, fun j hj i => (h.2.1 j hj i).trans (by exact_mod_cast hb), h.2.2⟩
  | f + 1, _, _, _, _, _, _, h, hd, hb => ⟨Rep.mono f h.1 hd hb, Rep.mono f h.2 hd hb⟩

/-- One step of the recursion. -/
theorem Rep.next {f : ℕ} {g h : ι → Table ℤ[X] f} {x y : Table ℕ f} {d d' b b' : ℕ} (hg : Rep J w D f g x d b)
    (hh : Rep J w D f h y d' b') (hd : d' ≤ d + 1) :
    Rep J w D f (fun j => h j + (2 * (X : ℤ[X])) • g j) (Parsimony.comb (base w J.length ^ D) (2 * base w J.length) f y x)
      (d + 1) (b' + 2 * b) := by
  have := Rep.comb f (s := 1) (k := 2) (c := 2 * base w J.length) (d := d + 1) (b := b' + 2 * b) hh hg hd le_rfl le_rfl
    (by push_cast; ring)
  rwa [pow_one] at this

theorem Rep.run {f : ℕ} {g h : ι → Table ℤ[X] f} {x y : Table ℕ f} {d b : ℕ} (hg : Rep J w D f g x d b)
    (hh : Rep J w D f h y d b) (t : ℕ) :
    Rep J w D f (fun j => seq (X : ℤ[X]) (g j) (h j) t)
        (Parsimony.run (base w J.length ^ D) (2 * base w J.length) f x y t).1 (d + t / 2) (b * 2 ^ t) ∧
      Rep J w D f (fun j => seq (X : ℤ[X]) (g j) (h j) (t + 1))
        (Parsimony.run (base w J.length ^ D) (2 * base w J.length) f x y t).2 (d + (t + 1) / 2) (b * 2 ^ (t + 1)) := by
  induction t with
  | zero =>
    exact ⟨hg.mono f (by omega) (by simp), hh.mono f (by omega) (by simp; omega)⟩
  | succ t ih =>
    refine ⟨ih.2, ?_⟩
    have := Rep.next ih.1 ih.2 (by omega)
    rw [show d + t / 2 + 1 = d + (t + 1 + 1) / 2 by omega,
      show b * 2 ^ (t + 1) + 2 * (b * 2 ^ t) = b * 2 ^ (t + 1 + 1) by ring] at this
    exact this

end Rep

/-! ## Certificates -/

/-- How the induction runs. `step r g u v`: merge the first two sizes with `r`; `g` treats the merged function, `u` and
`v` the slices, which are lists built from `nil` and `cons`. `leaf N I`: one size is left. -/
inductive Cert where
  | leaf (N I : ℕ)
  | step (r : ℕ) (g u v : Cert)
  | nil
  | cons (c l : Cert)

/-- The first component checks a certificate for one table; the second component checks a list of `n` certificates for
the sequence that starts with two tables. -/
noncomputable def chk (w n D : ℕ) (c : Cert) : ((f : ℕ) → Table ℕ f → (N d b : ℕ) → Bool) ×
    ((f : ℕ) → Table ℕ f → Table ℕ f → (N d d' b b' m : ℕ) → Bool) :=
  Cert.rec
    (fun N' I => (fun f => match f with
      | 1 => fun F N d b => Nat.beq N N' && leafOk w n D I N' F.1 F.2 d b
      | _ => fun _ _ _ _ => false, fun _ _ _ _ _ _ _ _ _ => false))
    (fun r _ _ _ g u v => (fun f => match f with
      | f + 2 => fun F N d b =>
        Nat.ble 1 r &&
          (let p := (run (base w n ^ D) (2 * base w n) (f + 1) F.1 F.2 (2 * r)).1
           let q := run (base w n ^ D) (2 * base w n) f p.1 p.2 (2 * r)
           let c := 4 ^ r * base w n ^ (2 * r) * (base w n ^ D - 1)
           g.1 (f + 1) (comb (base w n ^ D) c f q.1 F.1.1, comb (base w n ^ D) c f q.2 F.1.2) (N + 4 * r) (d + 2 * r)
            (b * 2 ^ (4 * r + 2))) &&
          u.2 (f + 1) F.1 F.2 N d d b b (2 * r) &&
          v.2 (f + 1) (F.1.1, F.2.1) (F.1.2, F.2.2) N d d b b (2 * r)
      | _ => fun _ _ _ _ => false, fun _ _ _ _ _ _ _ _ _ => false))
    (fun _ _ _ _ _ => false, fun _ _ _ _ _ _ _ _ m => Nat.beq m 0)
    (fun _ _ c l => (fun _ _ _ _ _ => false, fun f x y N d d' b b' m =>
      Nat.ble 1 m && c.1 f x N d b &&
        l.2 f y (comb (base w n ^ D) (2 * base w n) f y x) (N + 1) d' (d + 1) b' (b' + 2 * b) (m - 1)))
    c

section Sound

variable {ι : Type*} {J : List ι} {w D : ℕ}

theorem claim_of_chk (c : Cert) :
    (∀ (f : ℕ) (F : Table ℕ f) (N d b : ℕ), (chk w J.length D c).1 f F N d b = true → ∀ g : ι → Table ℤ[X] f,
      Rep J w D f g F d b → ∀ j ∈ J, Claim f (g j) N) ∧
    (∀ (f : ℕ) (x y : Table ℕ f) (N d d' b b' m : ℕ), (chk w J.length D c).2 f x y N d d' b b' m = true → d' ≤ d + 1 →
      d ≤ d' → ∀ g h : ι → Table ℤ[X] f, Rep J w D f g x d b → Rep J w D f h y d' b' →
        ∀ e < m, ∀ j ∈ J, Claim f (seq (X : ℤ[X]) (g j) (h j) e) (N + e)) := by
  induction c with
  | leaf N' I =>
    refine ⟨fun f F N d b h g hg => ?_, fun f x y N d d' b b' m h => absurd h (by simp [chk])⟩
    match f, F, g, hg, h with
    | 0, _, _, _, h => exact absurd h (by simp [chk])
    | f + 2, _, _, _, h => exact absurd h (by simp [chk])
    | 1, F, g, hg, h =>
      have h : (Nat.beq N N' && leafOk w J.length D I N' F.1 F.2 d b) = true := h
      rw [Bool.and_eq_true] at h
      obtain rfl := Nat.eq_of_beq_eq_true h.1
      exact claim_of_leafOk (f0 := fun j => (g j).1) (f1 := fun j => (g j).2) h.2 hg.1 hg.2
  | nil =>
    refine ⟨fun f F N d b h => absurd h (by simp [chk]), fun f x y N d d' b b' m h _ _ g k _ _ e he => ?_⟩
    have h : Nat.beq m 0 = true := h
    obtain rfl := Nat.eq_of_beq_eq_true h
    exact absurd he (Nat.not_lt_zero _)
  | cons c l hc hl =>
    refine ⟨fun f F N d b h => absurd h (by simp [chk]), fun f x y N d d' b b' m h h1 h2 g k hg hk e he j hj => ?_⟩
    have h : (Nat.ble 1 m && (chk w J.length D c).1 f x N d b && (chk w J.length D l).2 f y
      (comb (base w J.length ^ D) (2 * base w J.length) f y x) (N + 1) d' (d + 1) b' (b' + 2 * b) (m - 1)) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    cases e with
    | zero => exact hc.1 f x N d b h.1.2 g hg j hj
    | succ e =>
      have := hl.2 f y _ (N + 1) d' (d + 1) b' (b' + 2 * b) (m - 1) h.2 (by omega) (by omega) k _ hk (Rep.next hg hk h1) e
        (by omega) j hj
      have e1 : seq (X : ℤ[X]) (k j) (k j + (2 * (X : ℤ[X])) • g j) e = seq (X : ℤ[X]) (g j) (k j) (e + 1) := by
        rw [add_comm e 1, ← seq_shift]; rfl
      rw [e1, show N + 1 + e = N + (e + 1) by ring] at this
      exact this
  | step r g u v hg hu hv =>
    refine ⟨fun f F N d b h G hG j hj => ?_, fun f x y N d d' b b' m h => absurd h (by simp [chk])⟩
    match f, F, G, hG, h with
    | 0, _, _, _, h => exact absurd h (by simp [chk])
    | 1, _, _, _, h => exact absurd h (by simp [chk])
    | f + 2, F, G, hG, h =>
      set Q := base w J.length ^ D with hQ
      set z := 2 * base w J.length with hz
      have h : (Nat.ble 1 r && (chk w J.length D g).1 (f + 1)
          (comb Q (4 ^ r * base w J.length ^ (2 * r) * (Q - 1)) f
              (run Q z f (run Q z (f + 1) F.1 F.2 (2 * r)).1.1 (run Q z (f + 1) F.1 F.2 (2 * r)).1.2 (2 * r)).1 F.1.1,
            comb Q (4 ^ r * base w J.length ^ (2 * r) * (Q - 1)) f
              (run Q z f (run Q z (f + 1) F.1 F.2 (2 * r)).1.1 (run Q z (f + 1) F.1 F.2 (2 * r)).1.2 (2 * r)).2 F.1.2)
            (N + 4 * r) (d + 2 * r) (b * 2 ^ (4 * r + 2)) &&
          (chk w J.length D u).2 (f + 1) F.1 F.2 N d d b b (2 * r) &&
          (chk w J.length D v).2 (f + 1) (F.1.1, F.2.1) (F.1.2, F.2.2) N d d b b (2 * r)) = true := h
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      have hQ1 : 1 ≤ Q := Nat.one_le_pow _ _ (Nat.two_pow_pos _)
      have hcast : ((4 ^ r * base w J.length ^ (2 * r) * (Q - 1) : ℕ) : ZMod Q) =
          (((-4 ^ r : ℤ) * (base w J.length : ℤ) ^ (2 * r) : ℤ) : ZMod Q) := by
        push_cast [hQ1]
        rw [ZMod.natCast_self]; ring
      have a1 := (Rep.run hG.1 hG.2 (2 * r)).1
      have a2 := Rep.run a1.1 a1.2 (2 * r)
      have hs : ∀ j, seq (X : ℤ[X]) (G j).1 (G j).2 (2 * r) =
          ((seq (X : ℤ[X]) (G j).1.1 (G j).2.1 (2 * r), seq (X : ℤ[X]) (G j).1.2 (G j).2.2 (2 * r)) :
            Table ℤ[X] f × Table ℤ[X] f) := fun j => Table.seq_succ _ _ _ _
      have hC : ∀ (p q : Table ℤ[X] f), p + (C (-4 ^ r : ℤ) * (X : ℤ[X]) ^ (2 * r)) • q =
          p - (4 * (X : ℤ[X]) ^ 2) ^ r • q := fun p q => by
        rw [mul_pow, ← pow_mul, C_neg, C_pow, show (C 4 : ℤ[X]) = 4 from rfl, neg_mul, neg_smul, sub_eq_add_neg]
      have hp : 2 ^ (4 * r + 2) = 4 * (2 ^ (2 * r) * 2 ^ (2 * r)) := by ring
      have hp' : (-4 ^ r : ℤ).natAbs = 2 ^ (2 * r) := by
        rw [Int.natAbs_neg, Int.natAbs_pow, pow_mul]; rfl
      have hp1 : 2 ^ (2 * r) ≤ 2 ^ (2 * r) * 2 ^ (2 * r) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
      have hb1 : b * 2 ^ (2 * r) * 2 ^ (2 * r) + (-4 ^ r : ℤ).natAbs * b ≤ b * 2 ^ (4 * r + 2) := by
        rw [hp, hp']
        have := Nat.mul_le_mul_left b hp1
        nlinarith
      have hb2 : b * 2 ^ (2 * r) * 2 ^ (2 * r + 1) + (-4 ^ r : ℤ).natAbs * b ≤ b * 2 ^ (4 * r + 2) := by
        rw [hp, hp', pow_succ]
        have := Nat.mul_le_mul_left b hp1
        nlinarith
      have b1 := Rep.comb f (d := d + 2 * r) a2.1 hG.1.1 (by omega) le_rfl hb1 hcast
      have b2 := Rep.comb f (d := d + 2 * r) a2.2 hG.1.2 (by omega) le_rfl hb2 hcast
      have k1 := hg.1 (f + 1) _ _ _ _ h2 (fun j => (_, _)) ⟨b1, b2⟩ j hj
      have hs2 : ∀ v, seq (X : ℤ[X]) (seq (X : ℤ[X]) (G j).1 (G j).2 (2 * r)).1 (seq (X : ℤ[X]) (G j).1 (G j).2 (2 * r)).2 v =
          seq₂ (X : ℤ[X]) (G j).1.1 (G j).1.2 (G j).2.1 (G j).2.2 (2 * r) v := fun v =>
        (congrArg₂ (fun p q => seq (X : ℤ[X]) p q v) (congrArg Prod.fst (hs j)) (congrArg Prod.snd (hs j))).trans
          (seq_seq _ _ _ _ _ _ _).symm
      refine claim_step (G j).1.1 (G j).1.2 (G j).2.1 (G j).2.2 N r h1 ?_ (fun e he => ?_) fun e he => ?_
      · have e1 := (hC _ (G j).1.1).trans (congrArg (· - (4 * (X : ℤ[X]) ^ 2) ^ r • (G j).1.1) (hs2 (2 * r)))
        have e2 := (hC _ (G j).1.2).trans (congrArg (· - (4 * (X : ℤ[X]) ^ 2) ^ r • (G j).1.2) (hs2 (2 * r + 1)))
        exact (congrArg (fun p => Claim (f + 1) p (N + 4 * r)) (congrArg₂ Prod.mk e1 e2)).mp k1
      · have := hu.2 (f + 1) _ _ N d d b b (2 * r) h3 (by omega) le_rfl (fun j => (G j).1) (fun j => (G j).2) hG.1 hG.2 e he j hj
        exact (congrArg (fun p => Claim (f + 1) p (N + e)) (Table.seq_succ (X : ℤ[X]) (G j).1 (G j).2 e)).mp this
      · have := hv.2 (f + 1) _ _ N d d b b (2 * r) h4 (by omega) le_rfl (fun j => ((G j).1.1, (G j).2.1))
          (fun j => ((G j).1.2, (G j).2.2)) ⟨hG.1.1, hG.2.1⟩ ⟨hG.1.2, hG.2.2⟩ e he j hj
        exact (congrArg (fun p => Claim (f + 1) p (N + e)) (Table.seq_succ (X : ℤ[X]) (f := f) ((G j).1.1, (G j).2.1)
          ((G j).1.2, (G j).2.2) e)).mp this

end Sound

end Parsimony
