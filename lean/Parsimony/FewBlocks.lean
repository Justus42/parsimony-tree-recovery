module

public import Parsimony.StartTable
public import Parsimony.Blocks

/-!
# Trees that are composed of few common subtrees

From the computation to real trees. `pairs m` lists all pairs of different trees with `m` leaves and without a common
cherry. If one evaluation of `check` is `true`, P* holds for all pairs of trees on `m` common subtrees of any sizes
(`pStar_of_check`). `totalScore_lt_of_pStar` is Theorem 1 of `kleine-bloecke/BEWEIS.md`: P* for common subtrees with at
most three leaves implies the conjecture.
-/

@[expose] public section

universe u

namespace Parsimony

/-- Equal up to exchanging left and right. -/
def RTree.same : RTree ℕ → RTree ℕ → Bool
  | .leaf a, .leaf b => Nat.beq a b
  | .node a b, .node c d => (a.same c && b.same d) || (a.same d && b.same c)
  | _, _ => false

theorem RTree.equiv_of_same : ∀ e e' : RTree ℕ, e.same e' = true → e.Equiv e'
  | .leaf a, .leaf b, h => by obtain rfl := Nat.eq_of_beq_eq_true h; exact fun σ => ⟨rfl, rfl⟩
  | .node a b, .node c d, h => by
    rw [same, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (equiv_of_same a c h1).node (equiv_of_same b d h2)
    · exact ((equiv_of_same a d h1).node (equiv_of_same b c h2)).trans (Equiv.swap d c)
  | .leaf _, .node _ _, h => absurd h (by simp [same])
  | .node _ _, .leaf _, h => absurd h (by simp [same])

/-- The character that singles out the leaves `i` and `j`. -/
def twoLeaves (i j l : ℕ) : Option Bool := some (Nat.beq l i || Nat.beq l j)

/-- Whether two leaves form a cherry in both trees: separating them from all others takes one change. -/
def commonCherry (m : ℕ) (p : RTree ℕ × RTree ℕ) : Bool :=
  (List.range m).any fun i => (List.range m).any fun j => Nat.blt i j &&
    Nat.ble (p.1.cost (twoLeaves i j 0) (twoLeaves i j)) 1 && Nat.ble (p.2.cost (twoLeaves i j 0) (twoLeaves i j)) 1

/-- All pairs of different trees with the leaves `0, …, m - 1` and without a common cherry, where the first one runs
through all shapes. Both are given by what hangs from the leaf 0. -/
def pairs (m : ℕ) : List (RTree ℕ × RTree ℕ) :=
  (firstTrees m).flatMap fun a => (((RTree.allTrees m (List.range' 1 (m - 1))).filter fun b => !a.same b).map
    (a, ·)).filter fun p => !commonCherry m p

/-! ## Symmetry

A pair of trees may be renumbered. So the checker only has to treat one pair of each orbit, and with a good numbering. -/

namespace RTree

/-- The whole tree, where the root is a leaf 0. -/
def full (e : RTree ℕ) : RTree ℕ := .node (.leaf 0) e

theorem num_full (e : RTree ℕ) (σ : ℕ → Option Bool) : e.full.num σ = e.cost (σ 0) σ := by
  simp only [full, num, msg, cost]; omega

/-- Whether the leaf `x` occurs. -/
def has (x : ℕ) : RTree ℕ → Bool
  | .leaf a => Nat.beq a x
  | .node a b => a.has x || b.has x

/-- What hangs from the leaf `x` of `e` in the unrooted tree that consists of `acc` and `e`, joined by an edge. -/
def hang (x : ℕ) (acc : RTree ℕ) : RTree ℕ → RTree ℕ
  | .leaf _ => acc
  | .node a b => if a.has x then hang x (.node b acc) a else hang x (.node a acc) b

theorem num_hang (x : ℕ) (σ : ℕ → Option Bool) : ∀ (e acc : RTree ℕ), e.has x = true →
    (RTree.node (.leaf x) (hang x acc e)).num σ = (RTree.node acc e).num σ
  | .leaf a, acc, h => by
    obtain rfl := Nat.eq_of_beq_eq_true h
    simp only [hang, num, msg, clash_comm (acc.msg σ)]; omega
  | .node a b, acc, h => by
    have move : ∀ p q r : Option Bool, clash p q + clash r (join p q) = clash q r + clash (join q r) p := by decide
    have h1 := move (a.msg σ) (b.msg σ) (acc.msg σ)
    have h2 := move (b.msg σ) (a.msg σ) (acc.msg σ)
    rw [hang]
    split_ifs with ha
    · rw [num_hang x σ a _ ha]; simp only [num, msg]; omega
    · rw [num_hang x σ b _ (by simpa [has, ha] using h)]
      simp only [num, msg]
      rw [join_comm (b.msg σ), clash_comm (b.msg σ)] at h2
      omega

/-- The tree `e`, whose root is the leaf 0, after renumbering the leaves; again as what hangs from the leaf 0. -/
def renumber (π : List ℕ) (e : RTree ℕ) : RTree ℕ :=
  match e.full.map fun i => π.getD i 0 with
  | .leaf a => .leaf a
  | .node a b => if a.has 0 then hang 0 b a else hang 0 a b

/-- `e'` is the tree `e` after renumbering. -/
def moved (π : List ℕ) (e e' : RTree ℕ) : Bool :=
  (e.full.map fun i => π.getD i 0).has 0 && (e.renumber π).same e'

theorem cost_of_moved {π : List ℕ} {e e' : RTree ℕ} (h : e.moved π e' = true) (σ : ℕ → Option Bool) :
    e'.cost (σ 0) σ = e.cost (σ (π.getD 0 0)) fun i => σ (π.getD i 0) := by
  rw [moved, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have h3 := num_full e fun i => σ (π.getD i 0)
  rw [← (equiv_of_same _ _ h2).cost, ← num_full, ← h3, full,
    ← (msg_map (fun i => π.getD i 0) (σ := σ) (e := e.full) fun _ _ => rfl).2]
  simp only [full, map, has, Bool.or_eq_true] at h1
  simp only [renumber, full, map]
  by_cases h4 : has 0 (.leaf (π.getD 0 0)) = true
  · rw [ite_eq_left h4, num_hang 0 σ _ _ h4]
    simp only [num, msg, clash_comm (σ (π.getD 0 0))]; omega
  · rw [ite_eq_right h4, num_hang 0 σ _ _ (h1.resolve_left h4)]

end RTree

/-- `π` lists each of `0, …, m - 1` once. -/
def permOk (m : ℕ) (π : List ℕ) : Bool :=
  Nat.beq π.length m && π.all (fun a => Nat.blt a m) && (List.range m).all fun a => π.any fun b => Nat.beq a b

/-- For each pair in the first list, the second list has a numbering and the position of a pair in `J` that it leads to. -/
def coverOk (m : ℕ) (J : List (RTree ℕ × RTree ℕ)) :
    List (RTree ℕ × RTree ℕ) → List (List ℕ × ℕ) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | p :: l, (π, j) :: l' => (permOk m π && match J[j]? with
      | some q => p.1.moved π q.1 && p.2.moved π q.2
      | none => false) && coverOk m J l l'

theorem exists_of_coverOk {m : ℕ} {J : List (RTree ℕ × RTree ℕ)} : ∀ (l : List (RTree ℕ × RTree ℕ))
    (l' : List (List ℕ × ℕ)), coverOk m J l l' = true → ∀ p ∈ l, ∃ (π : Fin m ≃ Fin m) (q : RTree ℕ × RTree ℕ), q ∈ J ∧
      ∀ σ σ' : ℕ → Option Bool, (∀ i : Fin m, σ' i = σ (π i)) → 0 < m → (∀ i, m ≤ i → σ' i = σ 0) →
        q.1.cost (σ 0) σ = p.1.cost (σ' 0) σ' ∧ q.2.cost (σ 0) σ = p.2.cost (σ' 0) σ'
  | [], _, _, p, hp => absurd hp (by simp)
  | _ :: _, [], h, _, _ => absurd h (by simp [coverOk])
  | p₀ :: l, (π, j) :: l', h, p, hp => by
    rw [coverOk, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rcases List.mem_cons.1 hp with rfl | hp
    · simp only [permOk, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Nat.blt_eq, List.mem_range] at h1
      obtain ⟨⟨hl, ha⟩, hs⟩ := h1
      have hl := Nat.eq_of_beq_eq_true hl
      have hlt : ∀ i : Fin m, π.getD i 0 < m := fun i => by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact ha _ (List.getElem_mem _)
      have hsurj : Function.Surjective fun i : Fin m => (⟨π.getD i 0, hlt i⟩ : Fin m) := fun a => by
        obtain ⟨b, hb, hab⟩ := hs a a.2
        obtain ⟨i, hi, hi'⟩ := List.getElem_of_mem hb
        refine ⟨⟨i, by omega⟩, Fin.ext ?_⟩
        simp only [List.getD_eq_getElem _ _ hi, hi']
        exact (Nat.eq_of_beq_eq_true hab).symm
      cases hq : J[j]? with
      | none => rw [hq] at h2; exact absurd h2 (by simp)
      | some q =>
        rw [hq] at h2
        simp only [Bool.and_eq_true] at h2
        refine ⟨Equiv.ofBijective _ (Finite.surjective_iff_bijective.1 hsurj), q, List.mem_of_getElem? hq,
          fun σ σ' hσ hm hσ' => ?_⟩
        have : (fun i => σ (π.getD i 0)) = σ' := by
          funext i
          by_cases hi : i < m
          · exact (hσ ⟨i, hi⟩).symm
          · rw [List.getD_eq_default _ _ (by omega), hσ' i (by omega)]
        have e0 : σ (π.getD 0 0) = σ' 0 := congrFun this 0
        rw [RTree.cost_of_moved h2.1, RTree.cost_of_moved h2.2, this, e0]
        exact ⟨rfl, rfl⟩
    · exact exists_of_coverOk l l' h3 p hp

namespace PhyloTree

variable {X₀ : Type u} [Fintype X₀]

theorem exists_partialScore_ne {T S : PhyloTree X₀} (h : ¬ T.Same S) (hX : 2 ≤ Fintype.card X₀) :
    ∃ σ, T.partialScore σ ≠ S.partialScore σ := by
  obtain ⟨f, h1, h2⟩ := exists_score_one_two_le hX h
  exact ⟨fun x => some (f x), by rw [partialScore_some, partialScore_some]; omega⟩

/-- No two leaves form a cherry in both trees. -/
def NoCommonCherry {X : Type*} (T S : PhyloTree X) : Prop := ∀ x y p p', T.IsCherry x y p → ¬ S.IsCherry x y p'

/-- **One evaluation of the checker** proves P* for all pairs of trees on `m` common subtrees without a common cherry, for
all sizes `t x + 1` of the subtrees, except for the sizes in `E`. -/
theorem pStar_of_check {m w n D L M d : ℕ} {E : List ℕ → Bool} {J : List (RTree ℕ × RTree ℕ)} {W : List (List ℕ × ℕ)}
    {ns : List ℕ} (hm : 3 ≤ m) (hM : 2 ≤ M) (hE : ∀ l : List ℕ, ∀ v ∈ l, M ≤ v + 2 → E l = false)
    (hW : coverOk m J (pairs m) W = true) (hc : check w n D L M m d E J ns = true) {Y : Type u} [Fintype Y] [DecidableEq Y]
    {T S : PhyloTree Y} (hY : Fintype.card Y = m) (hne : ∃ σ, T.partialScore σ ≠ S.partialScore σ)
    (hcc : T.NoCommonCherry S) : ∃ ν : Fin m ≃ Y, ∀ t : Y → ℕ, E (List.ofFn fun i => t (ν i)) = false →
      PStar (T.excess S t) (∑ y, (t y + 1)) := by
  classical
  obtain ⟨σ, h2⟩ := hne
  obtain ⟨ν, a, ha, b, hb, hab⟩ := exists_codes hm T S hY
  have hs : a.same b = false := by
    by_contra hs
    have h5 := RTree.equiv_of_same a b (by simpa using hs)
    set τ : ℕ → Option Bool := fun i => if hi : i < m then σ (ν ⟨i, hi⟩) else none with hτ
    obtain ⟨h6, h7⟩ := hab τ σ fun i => by simp [hτ]
    exact h2 (by rw [h6, h7, h5.cost])
  have hcc' : commonCherry m (a, b) = false := by
    by_contra hcon
    simp only [commonCherry, Bool.not_eq_false, List.any_eq_true, List.mem_range, Bool.and_eq_true, Nat.blt_eq,
      Nat.ble_eq] at hcon
    obtain ⟨i, hi, j, hj, ⟨hij, h3⟩, h4⟩ := hcon
    have hν : ν ⟨i, hi⟩ ≠ ν ⟨j, hj⟩ := fun e => by have := congrArg Fin.val (ν.injective e); simp at this; omega
    obtain ⟨h5, h6⟩ := hab (twoLeaves i j) (fun y => some (pair (ν ⟨i, hi⟩) (ν ⟨j, hj⟩) y)) fun l => by
      have hb : ∀ a b, Nat.beq a b = decide (a = b) := fun a b => by
        rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩
      simp only [twoLeaves, pair, ν.injective.eq_iff, Fin.ext_iff, hb, Bool.decide_or]
    rw [partialScore_some] at h5 h6
    obtain ⟨n', hn'⟩ := Nat.exists_eq_add_of_le' hm
    obtain ⟨p, hp⟩ := exists_isCherry_of_score_pair n' T (by omega) hν (by omega)
    obtain ⟨p', hp'⟩ := exists_isCherry_of_score_pair n' S (by omega) hν (by omega)
    exact hcc _ _ p p' hp hp'
  have hp : (a, b) ∈ pairs m := List.mem_flatMap.2 ⟨a, ha, List.mem_filter.2
    ⟨List.mem_map.2 ⟨b, List.mem_filter.2 ⟨hb, by simp [hs]⟩, rfl⟩, by simp [hcc']⟩⟩
  obtain ⟨π, q, hq, hq'⟩ := exists_of_coverOk _ _ hW _ hp
  have hab' : ∀ σ : ℕ → Option Bool, ∀ τ : Y → Option Bool, (∀ i : Fin m, τ ((π.symm.trans ν) i) = σ i) →
      T.partialScore τ = q.1.cost (σ 0) σ ∧ S.partialScore τ = q.2.cost (σ 0) σ := by
    intro σ τ h
    set σ' : ℕ → Option Bool := fun i => if hi : i < m then σ (π ⟨i, hi⟩) else σ 0 with hσ'
    obtain ⟨e1, e2⟩ := hq' σ σ' (fun i => by simp [hσ']) (by omega) fun i hi => by simp [hσ', Nat.not_lt.2 hi]
    rw [e1, e2]
    refine hab σ' τ fun i => ?_
    have := h (π i)
    simpa [hσ'] using this
  refine ⟨π.symm.trans ν, fun t ht => pStar_of_small hM (fun t => E (List.ofFn fun i => t ((π.symm.trans ν) i)) ≠ false)
    (fun t ht hE => ?_) (fun t x s hs => ?_) t (by simpa using ht)⟩
  · exact pStar_excess _ hab' (allSizes_of_check hc _ hq) t ht (by simpa using hE)
  · have h1 : ∀ j, j ∈ List.ofFn fun i => Function.update t x j ((π.symm.trans ν) i) := fun j =>
      List.mem_ofFn.2 ⟨(π.symm.trans ν).symm x, by simp⟩
    simp only [ne_eq, not_not]
    exact ⟨hE _ _ (h1 _) (by omega), hE _ _ (h1 _) (by omega)⟩

/-- Trees with three leaves are all the same. -/
theorem partialScore_eq_of_card_three {Y : Type u} [Fintype Y] (hY : Fintype.card Y = 3) (T S : PhyloTree Y)
    (σ : Y → Option Bool) : T.partialScore σ = S.partialScore σ := by
  classical
  obtain ⟨ν, a, ha, b, hb, hab⟩ := exists_codes le_rfl T S hY
  have key : ∀ a ∈ firstTrees 3, ∀ b ∈ RTree.allTrees 3 (List.range' 1 (3 - 1)), a.same b = true := by decide
  have h5 := RTree.equiv_of_same a b (key a ha b hb)
  set τ : ℕ → Option Bool := fun i => if hi : i < 3 then σ (ν ⟨i, hi⟩) else none with hτ
  obtain ⟨h6, h7⟩ := hab τ σ fun i => by simp [hτ]
  rw [h6, h7, h5.cost]

/-- Common cherries can be contracted until there is none. -/
theorem exists_noCommonCherry : ∀ (n : ℕ) {Y : Type u} [Fintype Y] [DecidableEq Y] (T S : PhyloTree Y) (t : Y → ℕ),
    Fintype.card Y = n + 4 → (∃ σ, T.partialScore σ ≠ S.partialScore σ) →
    ∃ (Y' : Type u) (_ : Fintype Y') (_ : DecidableEq Y') (T' S' : PhyloTree Y') (t' : Y' → ℕ), 4 ≤ Fintype.card Y' ∧
      Fintype.card Y' ≤ n + 4 ∧ T'.NoCommonCherry S' ∧ (∃ σ, T'.partialScore σ ≠ S'.partialScore σ) ∧
        ∑ y, (t' y + 1) = ∑ y, (t y + 1) ∧ T.excess S t = T'.excess S' t' := by
  intro n
  induction n with
  | zero =>
    intro Y _ _ T S t hY hne
    refine ⟨Y, _, _, T, S, t, by omega, by omega, fun x y p p' h h' => ?_, hne, rfl, rfl⟩
    obtain ⟨σ, hσ⟩ := hne
    have hcard := card_ne_add_one y
    exact hσ (by rw [partialScore_contract h, partialScore_contract h',
      partialScore_eq_of_card_three (by omega) (contract h) (contract h')])
  | succ n ih =>
    intro Y _ _ T S t hY hne
    by_cases hcc : T.NoCommonCherry S
    · exact ⟨Y, _, _, T, S, t, by omega, by omega, hcc, hne, rfl, rfl⟩
    · unfold NoCommonCherry at hcc
      push Not at hcc
      obtain ⟨x, y, p, p', h, h'⟩ := hcc
      have hcard := card_ne_add_one y
      obtain ⟨σ, hσ⟩ := hne
      obtain ⟨Y', i1, i2, T', S', t', h1, h2, h3, h4, h5, h6⟩ := ih (contract h) (contract h') (addSize t x y) (by omega)
        ⟨joinAt σ x y, fun e => hσ (by rw [partialScore_contract h, partialScore_contract h', e])⟩
      exact ⟨Y', i1, i2, T', S', t', h1, by omega, h3, h4, h5.trans (sum_addSize h.ne t), (excess_contract h h' t).trans h6⟩

end PhyloTree

end Parsimony
