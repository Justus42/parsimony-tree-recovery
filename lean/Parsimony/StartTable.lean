module

public import Parsimony.SizeTable
public import Parsimony.SmallTrees

/-!
# The start of the computation

For two trees with `m` leaves the polynomial `excess` is a function of the `m` sizes `t`. `tableTotal` computes its values at
sizes 0 and 1 (`pStar_of_allSizes_tableTotal`), and `startTable` does the same for all pairs of trees in a list with packed
numbers (`rep_startTable`). `allSizes_of_check` puts everything together: one evaluation of `check` proves P* for all
pairs in the list and all sizes up to `M + 1`.
-/

@[expose] public section

universe u

namespace Parsimony

open Polynomial Finset

/-! ## The table of a function of the messages -/

/-- The table of `t ↦ ∑ σ, h σ * ∏ i, msgWeight (t i) (σ i)`. -/
noncomputable def tableTotal : (f : ℕ) → (List (Option Bool) → ℤ[X]) → SizeTable ℤ[X] f
  | 0, h => h []
  | f + 1, h =>
    (tableTotal f (fun l => h (some false :: l)) + tableTotal f (fun l => h (some true :: l)),
      tableTotal f (fun l => h (some false :: l)) + tableTotal f (fun l => h (some true :: l)) +
        (2 * (X : ℤ[X])) • tableTotal f fun l => h (none :: l))

theorem total_add : ∀ (f : ℕ) (h h' : List (Option Bool) → ℤ[X]), tableTotal f (fun l => h l + h' l) = tableTotal f h + tableTotal f h'
  | 0, _, _ => rfl
  | f + 1, h, h' => by
    simp only [tableTotal]
    rw [total_add f (fun l => h (some false :: l)) fun l => h' (some false :: l),
      total_add f (fun l => h (some true :: l)) fun l => h' (some true :: l),
      total_add f (fun l => h (none :: l)) fun l => h' (none :: l)]
    exact congrArg₂ Prod.mk (by module) (by module)

theorem total_mul (p : ℤ[X]) : ∀ (f : ℕ) (h : List (Option Bool) → ℤ[X]), tableTotal f (fun l => p * h l) = p • tableTotal f h
  | 0, _ => rfl
  | f + 1, h => by
    simp only [tableTotal]
    rw [total_mul p f fun l => h (some false :: l), total_mul p f fun l => h (some true :: l),
      total_mul p f fun l => h (none :: l)]
    exact congrArg₂ Prod.mk (by module) (by module)

/-- Fixing the first size. -/
theorem seq_tableTotal (f : ℕ) (h : List (Option Bool) → ℤ[X]) (t : ℕ) :
    seq (X : ℤ[X]) (tableTotal (f + 1) h).1 (tableTotal (f + 1) h).2 t =
      tableTotal f fun l => ∑ s : Option Bool, msgWeight t s * h (s :: l) := by
  induction t using Nat.twoStepInduction with
  | zero =>
    simp only [Fintype.sum_option, Fintype.sum_bool, msgWeight_zero, ite_true, reduceCtorEq, ite_false, zero_mul, one_mul,
      zero_add]
    exact (add_comm _ _).trans (total_add f _ _).symm
  | one =>
    simp only [Fintype.sum_option, Fintype.sum_bool, msgWeight_one, ite_true, reduceCtorEq, ite_false, one_mul]
    rw [total_add, total_add, total_mul]
    simp only [seq_one, tableTotal]
    module
  | more t h1 h2 =>
    have : (fun l => ∑ s : Option Bool, msgWeight (t + 2) s * h (s :: l)) = fun l =>
        (∑ s : Option Bool, msgWeight (t + 1) s * h (s :: l)) + 2 * X * ∑ s : Option Bool, msgWeight t s * h (s :: l) := by
      funext l
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by rw [msgWeight_add_two]; ring
    rw [this, total_add, total_mul, ← h1, ← h2, seq_add_two]

theorem pStar_of_allSizes_tableTotal {M : ℕ} : ∀ (f : ℕ) (E : List ℕ → Bool) (h : List (Option Bool) → ℤ[X]) (n : ℕ),
    AllSizes M f E (tableTotal f h) n → ∀ t : Fin f → ℕ, (∀ i, t i ≤ M) → E (List.ofFn t) = false →
      (∑ σ : Fin f → Option Bool, h (List.ofFn σ) * ∏ i, msgWeight (t i) (σ i)).coeff 0 = 0 →
        PStar (∑ σ : Fin f → Option Bool, h (List.ofFn σ) * ∏ i, msgWeight (t i) (σ i)) (n + ∑ i, t i)
  | 0, E, h, n, hc, t, _, hE, h0 => by
    have := hc (by simpa [tableTotal] using h0) (by simpa using hE)
    simpa [tableTotal] using this
  | f + 1, E, h, n, hc, t, ht, hE, h0 => by
    have h1 := hc (t 0) (ht 0)
    rw [seq_tableTotal] at h1
    have e : ∑ σ : Fin (f + 1) → Option Bool, h (List.ofFn σ) * ∏ i, msgWeight (t i) (σ i) =
        ∑ σ : Fin f → Option Bool, (∑ s : Option Bool, msgWeight (t 0) s * h (s :: List.ofFn σ)) *
          ∏ i, msgWeight (t (Fin.succ i)) (σ i) := by
      rw [← (Fin.consEquiv fun _ => Option Bool).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, Fin.prod_univ_succ]
      ring
    rw [e] at h0 ⊢
    rw [Fin.sum_univ_succ, ← add_assoc]
    exact pStar_of_allSizes_tableTotal f _ _ _ h1 (fun i => t i.succ) (fun i => ht _) (by rwa [List.ofFn_succ] at hE) h0

/-! ## Two trees -/

/-- The states of the leaves as a function. -/
def stateOf (l : List (Option Bool)) (i : ℕ) : Option Bool := l.getD i none

/-- The score of the tree with the root leaf 0. -/
def treeCost (e : RTree ℕ) (l : List (Option Bool)) : ℕ := e.cost (stateOf l 0) (stateOf l)

/-- `z ^ (score on T) * (score on S - score on T)` -/
noncomputable def pairTerm (p : RTree ℕ × RTree ℕ) (l : List (Option Bool)) : ℤ[X] :=
  X ^ treeCost p.1 l * ((treeCost p.2 l : ℤ[X]) - (treeCost p.1 l : ℤ[X]))

/-- If P* holds for a pair of coded trees, it holds for the trees. -/
theorem PhyloTree.pStar_excess {m M : ℕ} {E : List ℕ → Bool} {Y : Type u} [Fintype Y] [DecidableEq Y] {T S : PhyloTree Y}
    (ν : Fin m ≃ Y) {p : RTree ℕ × RTree ℕ}
    (hp : ∀ σ : ℕ → Option Bool, ∀ τ : Y → Option Bool, (∀ i : Fin m, τ (ν i) = σ i) →
      T.partialScore τ = p.1.cost (σ 0) σ ∧ S.partialScore τ = p.2.cost (σ 0) σ)
    (hc : AllSizes M m E (tableTotal m (pairTerm p)) m) (t : Y → ℕ) (ht : ∀ y, t y ≤ M)
    (hE : E (List.ofFn fun i => t (ν i)) = false) : PStar (T.excess S t) (∑ y, (t y + 1)) := by
  have hm : ∑ y, (t y + 1) = m + ∑ i, t (ν i) := by
    rw [← ν.sum_comp, Finset.sum_add_distrib]; simp [add_comm]
  have e : T.excess S t = ∑ σ : Fin m → Option Bool, pairTerm p (List.ofFn σ) * ∏ i, msgWeight (t (ν i)) (σ i) := by
    rw [PhyloTree.excess, ← (ν.arrowCongr (Equiv.refl (Option Bool))).sum_comp]
    refine Finset.sum_congr rfl fun σ _ => ?_
    obtain ⟨h1, h2⟩ := hp (stateOf (List.ofFn σ)) (ν.arrowCongr (Equiv.refl _) σ) fun i => by
      simp [stateOf, List.getD_eq_getElem?_getD]
    rw [h1, h2, ← ν.prod_comp, pairTerm, treeCost, treeCost]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by simp
  have h0 := coeff_zero_excess T S t
  rw [e] at h0 ⊢
  rw [hm]
  exact pStar_of_allSizes_tableTotal m E _ m hc (fun i => t (ν i)) (fun i => ht _) hE h0

/-! ## The packed table -/

/-- The number of leaves without the root. -/
def RTree.size {α : Type*} : RTree α → ℕ
  | .leaf _ => 1
  | .node l r => l.size + r.size

theorem clash_le_one (a b : Option Bool) : clash a b ≤ 1 := by
  rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> simp [clash]

theorem RTree.num_lt_size {α : Type*} (σ : α → Option Bool) : ∀ e : RTree α, e.num σ < e.size
  | .leaf _ => Nat.one_pos
  | .node l r => by
    have h1 := l.num_lt_size σ
    have h2 := r.num_lt_size σ
    have h3 := clash_le_one (l.msg σ) (r.msg σ)
    simp only [num, size]; omega

theorem treeCost_le (e : RTree ℕ) (l : List (Option Bool)) : treeCost e l ≤ e.size := by
  have h1 := e.num_lt_size (stateOf l)
  have h3 := clash_le_one (stateOf l 0) (e.msg (stateOf l))
  rw [treeCost, RTree.cost]; omega

/-- The terms of all pairs, packed. -/
def packedTerm (B Z Q : ℕ) (J : List (RTree ℕ × RTree ℕ)) (l : List (Option Bool)) : ℕ :=
  J.foldr (fun p r => Nat.add (Nat.mul (Nat.pow Z (treeCost p.1 l)) (Nat.sub (Nat.add (treeCost p.2 l) Q) (treeCost p.1 l)))
    (Nat.mul B r)) 0

/-- The table of all pairs, packed. -/
def startTable (Q c : ℕ) : (f : ℕ) → (List (Option Bool) → ℕ) → SizeTable ℕ f
  | 0, h => h []
  | f + 1, h =>
    let a := tableComb Q 1 f (startTable Q c f fun l => h (some false :: l)) (startTable Q c f fun l => h (some true :: l))
    (a, tableComb Q c f a (startTable Q c f fun l => h (none :: l)))

section

variable {ι : Type*} {J : List ι} {w D : ℕ}

theorem rep_startTable : ∀ (f : ℕ) {g : ι → List (Option Bool) → ℤ[X]} {h : List (Option Bool) → ℕ} {d b : ℕ},
    (∀ l, Rep₀ J w D (fun j => g j l) (h l) d b) →
    Rep J w D f (fun j => tableTotal f (g j)) (startTable (base w J.length ^ D) (2 * base w J.length) f h) (d + f) (b * 4 ^ f)
  | 0, _, _, _, _, hr => by
    rw [Nat.add_zero, pow_zero, Nat.mul_one]; exact hr []
  | f + 1, g, h, d, b, hr => by
    have h1 := rep_startTable f fun l => hr (some false :: l)
    have h2 := rep_startTable f fun l => hr (some true :: l)
    have h3 := rep_startTable f fun l => hr (none :: l)
    have h4 := Rep.tableComb f (s := 0) (k := 1) (c := 1) (d := d + f) (b := b * 4 ^ f + b * 4 ^ f) h1 h2 le_rfl le_rfl
      (by simp) (by simp)
    simp only [C_1, pow_zero, one_mul, one_smul] at h4
    have h5 := Rep.next h3 h4 (by omega)
    exact ⟨h4.mono f (by omega) (by rw [show b * 4 ^ (f + 1) = 4 * (b * 4 ^ f) by ring]; omega), h5.mono f (by omega) (by rw [show b * 4 ^ (f + 1) = 4 * (b * 4 ^ f) by ring]; omega)⟩

theorem packInt_inj {B : ℤ} : ∀ (l l' : List ℤ), l.length = l'.length → (∀ v ∈ l, 0 ≤ v ∧ v < B) →
    (∀ v ∈ l', 0 ≤ v ∧ v < B) → packInt B l = packInt B l' → l = l'
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, h, _, _, _ => absurd h (by simp)
  | _ :: _, [], h, _, _, _ => absurd h (by simp)
  | v :: l, v' :: l', hl, h, h', e => by
    obtain ⟨h1, h2⟩ := h v List.mem_cons_self
    obtain ⟨h3, h4⟩ := h' v' List.mem_cons_self
    simp only [packInt] at e
    have e1 : v = v' := by
      have := congrArg (· % B) e
      simpa [Int.add_mul_emod_self_left, Int.emod_eq_of_lt h1 h2, Int.emod_eq_of_lt h3 h4] using this
    subst e1
    have e2 : packInt B l = packInt B l' := mul_left_cancel₀ (by omega : B ≠ 0) (add_left_cancel e)
    rw [packInt_inj l l' (by simpa using hl) (fun v hv => h v (List.mem_cons_of_mem _ hv))
      (fun v hv => h' v (List.mem_cons_of_mem _ hv)) e2]

theorem digit_eq {Z : ℕ} : ∀ (k m : ℕ) (u : ℕ → ℕ), k < m → (∀ i, u i < Z) → (∑ i ∈ range m, u i * Z ^ i) / Z ^ k % Z = u k
  | k, 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | k, m + 1, u, h, hu => by
    have hZ : 0 < Z := (Nat.zero_le _).trans_lt (hu 0)
    have h1 : ∑ i ∈ range (m + 1), u i * Z ^ i = u 0 + Z * ∑ i ∈ range m, u (i + 1) * Z ^ i := by
      rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
      simp only [pow_zero, mul_one]
      congr 1
      exact Finset.sum_congr rfl fun q _ => by ring
    rw [h1]
    cases k with
    | zero => rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hu 0)]
    | succ k =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hZ, Nat.div_eq_of_lt (hu 0), Nat.zero_add]
      exact digit_eq k m (fun i => u (i + 1)) (by omega) fun i => hu _

/-- The coefficients from `d` on are 0 in all fields. -/
def trimOk₀ (w n D d x : ℕ) : Bool :=
  Nat.beq (Nat.div (Nat.mod (Nat.add x (high w n D)) (base w n ^ D)) (base w n ^ d))
    (Nat.div (Nat.mod (high w n D) (base w n ^ D)) (base w n ^ d))

theorem Rep₀.trim {g : ι → ℤ[X]} {x d b e : ℕ} (h : Rep₀ J w D g x d b) (hd : d < D) (hb : b < 2 ^ w)
    (ht : trimOk₀ w J.length D (e + 1) x = true) : Rep₀ J w D g x e b := by
  refine ⟨fun j hj => natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_, h.2⟩
  by_cases hiD : D ≤ i
  · exact coeff_eq_zero_of_natDegree_lt ((h.1 j hj).trans_lt (by omega))
  have h0 : Rep₀ J w D (fun _ : ι => (0 : ℤ[X])) 0 d b := by
    refine ⟨by simp, by simp, ?_⟩
    have := packPoly_add_mul (2 ^ (w + 1)) J (-1) (fun _ => (0 : ℤ[X])) fun _ => 0
    have h2 : ∀ J : List ι, packPoly (2 ^ (w + 1)) (J.map fun _ => (0 : ℤ[X])) = 0 := fun J => by
      induction J with
      | nil => rfl
      | cons j J ih => rw [List.map_cons, packPoly, ih]; simp
    rw [h2]; simp
  have e1 := h.digits hd hb
  have e2 := h0.digits hd hb
  have ht : (x + 2 ^ w * ones (w + 1) (J.length * D)) % base w J.length ^ D / base w J.length ^ (e + 1) =
      (2 ^ w * ones (w + 1) (J.length * D)) % base w J.length ^ D / base w J.length ^ (e + 1) := Nat.eq_of_beq_eq_true ht
  rw [Nat.zero_add] at e2
  have lt : ∀ {g : ι → ℤ[X]}, (∀ j ∈ J, ∀ i, |(g j).coeff i| ≤ b) → ∀ i, (field J w g i).toNat < base w J.length :=
    fun hg i => by
      have := field_mem hb hg i; zify; rw [Int.toNat_of_nonneg this.1]; exact this.2
  have h3 : (field J w g i).toNat = (field J w (fun _ => 0) i).toNat := by
    rw [← digit_eq i D _ (by omega) (lt h.2.1), ← digit_eq i D _ (by omega) (lt h0.2.1), ← e1, ← e2,
      show i = (e + 1) + (i - (e + 1)) by omega, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ht]
  have h4 : field J w g i = field J w (fun _ => 0) i := by
    rw [← Int.toNat_of_nonneg (field_mem hb h.2.1 i).1, h3, Int.toNat_of_nonneg (field_mem hb h0.2.1 i).1]
  have bd : ∀ {g : ι → ℤ[X]}, (∀ j ∈ J, ∀ i, |(g j).coeff i| ≤ b) →
      ∀ v ∈ J.map (fun j => (g j).coeff i + 2 ^ w), 0 ≤ v ∧ v < 2 ^ (w + 1) := by
    intro g hg v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hv
    have h1 := abs_le.1 (hg j hj i)
    have h2 : (b : ℤ) < 2 ^ w := by exact_mod_cast hb
    rw [pow_succ]
    constructor <;> linarith
  have h5 := List.map_inj_left.1 (packInt_inj _ _ (by simp) (bd h.2.1) (bd h0.2.1) h4) j hj
  simpa using h5

def trimOk (w n D d : ℕ) : (f : ℕ) → SizeTable ℕ f → Bool
  | 0, x => trimOk₀ w n D d x
  | f + 1, x => trimOk w n D d f x.1 && trimOk w n D d f x.2

theorem Rep.trim : ∀ (f : ℕ) {g : ι → SizeTable ℤ[X] f} {x : SizeTable ℕ f} {d b e : ℕ}, Rep J w D f g x d b → d < D →
    b < 2 ^ w → trimOk w J.length D (e + 1) f x = true → Rep J w D f g x e b
  | 0, _, _, _, _, _, h, hd, hb, ht => Rep₀.trim h hd hb ht
  | f + 1, _, _, _, _, _, h, hd, hb, ht => by
    rw [trimOk, Bool.and_eq_true] at ht
    exact ⟨Rep.trim f h.1 hd hb ht.1, Rep.trim f h.2 hd hb ht.2⟩

end

theorem rep_packedTerm {J : List (RTree ℕ × RTree ℕ)} {w D m : ℕ}
    (hJ : ∀ p ∈ J, p.1.size ≤ m ∧ p.2.size ≤ m) (l : List (Option Bool)) (hQ : m ≤ base w J.length ^ D) :
    Rep₀ J w D (fun p => pairTerm p l) (packedTerm (2 ^ (w + 1)) (base w J.length) (base w J.length ^ D) J l) m m := by
  have hc : ∀ p : RTree ℕ × RTree ℕ, pairTerm p l =
      C ((treeCost p.2 l : ℤ) - treeCost p.1 l) * X ^ treeCost p.1 l := fun p => by
    rw [pairTerm, mul_comm]; simp
  refine ⟨fun p hp => ?_, fun p hp i => ?_, ?_⟩
  · change (pairTerm p l).natDegree ≤ m
    rw [hc]
    exact (natDegree_C_mul_X_pow_le _ _).trans ((treeCost_le _ _).trans (hJ p hp).1)
  · change |(pairTerm p l).coeff i| ≤ m
    rw [hc, coeff_C_mul_X_pow]
    have h1 := (treeCost_le p.1 l).trans (hJ p hp).1
    have h2 := (treeCost_le p.2 l).trans (hJ p hp).2
    split_ifs
    · rw [abs_le]; constructor <;> omega
    · simp
  · generalize base w J.length = Z at hQ ⊢
    have key : ∀ J' : List (RTree ℕ × RTree ℕ), (∀ p ∈ J', p ∈ J) →
        ((packedTerm (2 ^ (w + 1)) Z (Z ^ D) J' l : ℕ) : ZMod (Z ^ D)) =
          (((packPoly (2 ^ (w + 1)) (J'.map fun p => pairTerm p l)).eval (Z : ℤ) : ℤ) : ZMod (Z ^ D)) := by
      intro J'
      induction J' with
      | nil => intro _; simp [packedTerm, packPoly]
      | cons p J' ih =>
        intro hJ'
        have ih := ih fun p hp => hJ' p (List.mem_cons_of_mem _ hp)
        have h1 := ((treeCost_le p.1 l).trans (hJ p (hJ' p List.mem_cons_self)).1).trans hQ
        change ((Z ^ treeCost p.1 l * (treeCost p.2 l + Z ^ D - treeCost p.1 l) +
          2 ^ (w + 1) * packedTerm (2 ^ (w + 1)) Z (Z ^ D) J' l : ℕ) : ZMod (Z ^ D)) = _
        have h3 : ((Z ^ D : ℕ) : ZMod (Z ^ D)) = 0 := ZMod.natCast_self _
        rw [List.map_cons, packPoly, eval_add, eval_mul, eval_C, hc, eval_mul, eval_C, eval_pow, eval_X]
        push_cast [show treeCost p.1 l ≤ treeCost p.2 l + Z ^ D by omega] at h3 ih ⊢
        rw [ih, h3]; ring
    exact key J fun _ h => h

/-! ## The whole computation -/

/-- The whole computation for the pairs in `J`: `n` is their number, `m` the number of leaves, `d` the degree of the start
polynomials, `L` the number of coefficients for the largest sizes; the sizes up to `M + 1` are tested, except those in
`E`. Fields have `w + 1` bits, and there is room for `D` coefficients. -/
def check (w n D L M m d : ℕ) (E : List ℕ → Bool) (J : List (RTree ℕ × RTree ℕ)) (ns : List ℕ) : Bool :=
  Nat.beq J.length n && J.all (fun p => Nat.ble p.1.size m && Nat.ble p.2.size m) && Nat.blt (m + m) D &&
    Nat.blt (m * 4 ^ m) (2 ^ w) && Nat.ble m (base w n ^ D) &&
      (let F := startTable (base w n ^ D) (2 * base w n) m (packedTerm (2 ^ (w + 1)) (base w n) (base w n ^ D) J)
       trimOk w n D (d + 1) m F && sizesOk w n D L M ns m E F m d (m * 4 ^ m))

theorem allSizes_of_check {w n D L M m d : ℕ} {E : List ℕ → Bool} {J : List (RTree ℕ × RTree ℕ)} {ns : List ℕ}
    (h : check w n D L M m d E J ns = true) : ∀ p ∈ J, AllSizes M m E (tableTotal m (pairTerm p)) m := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6, h7⟩ := h
  obtain rfl := Nat.eq_of_beq_eq_true h1
  have r := rep_startTable m fun l => rep_packedTerm (D := D) h2 l h5
  exact allSizes_of_sizesOk m E _ m d _ _ h7 (r.trim m h3 h4 h6)

end Parsimony
