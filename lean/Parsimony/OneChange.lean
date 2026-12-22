module

public import Parsimony.Cherry

/-!
# One change: the known case `k = 1`

For `k = 1` the conjecture is known (Fischer 2019, arXiv:1808.07098). It is proved here in full, as a
positive control for the definitions: `conjectureFor_one`. The proof is by induction on the number of
leaves. If every character with score 1 on `T` also has score at most 1 on `T'`, then a cherry of `T` is a
cherry of `T'`; contract it in both trees.
-/

@[expose] public section

namespace Parsimony.PhyloTree

variable {X : Type*} {T : PhyloTree X}

/-- A character that singles out one leaf has score at most 1. -/
theorem score_single_le (x : X) {f : Character X} (hf : ∀ y z, y ≠ x → z ≠ x → f y = f z) :
    T.score f ≤ 1 := by
  classical
  have : ∃ b, ∀ y, y ≠ x → f y = b := by
    by_cases h : ∃ y, y ≠ x
    · exact ⟨f h.choose, fun y hy => hf _ _ hy h.choose_spec⟩
    · exact ⟨true, fun y hy => (h ⟨y, hy⟩).elim⟩
  obtain ⟨b, hb⟩ := this
  have hext : T.IsExtension f fun v => if v = T.leaf x then f x else b := fun y => by
    by_cases hy : y = x
    · simp [hy]
    · simp [T.leaf_injective.ne hy, hb y hy]
  refine (score_le hext).trans ((Set.ncard_le_one_iff (Set.toFinite _)).2 ?_)
  have key : ∀ e, e ∈ T.changeSet (fun v => if v = T.leaf x then f x else b) →
      ∃ p, T.graph.Adj p (T.leaf x) ∧ e = s(p, T.leaf x) := by
    rintro _ ⟨u, v, rfl, huv, hne⟩
    by_cases hu : u = T.leaf x
    · exact ⟨v, hu ▸ huv.symm, by rw [hu, Sym2.eq_swap]⟩
    by_cases hv : v = T.leaf x
    · exact ⟨u, hv ▸ huv, by rw [hv]⟩
    simp [hu, hv] at hne
  intro d e hd he
  obtain ⟨p, hp, rfl⟩ := key d hd
  obtain ⟨q, hq, rfl⟩ := key e he
  rw [eq_of_adj_leaf hp hq]

/-- If the only change sits at the leaf `a`, all other leaves have the same state. -/
theorem eq_of_change_at_leaf {f : Character X} {g : T.V → Bool} (hg : T.IsExtension f g)
    (h1 : T.changes g ≤ 1) {a : X} {p : T.V} (hp : T.graph.Adj p (T.leaf a)) (hne : g p ≠ g (T.leaf a))
    {b c : X} (hb : b ≠ a) (hc : c ≠ a) : f b = f c := by
  classical
  have key := const_of_adj (T := T) (g := fun v => if v = T.leaf a then g p else g v) (fun u v huv => by
    by_cases hu : u = T.leaf a
    · subst hu
      simp [eq_of_adj_leaf huv.symm hp, hp.ne]
    by_cases hv : v = T.leaf a
    · subst hv
      simp [eq_of_adj_leaf huv hp, hp.ne]
    simp only [hu, hv, ite_false]
    by_contra hguv
    have := (Set.ncard_le_one_iff (Set.toFinite _)).1 h1 (mem_changeSet.2 ⟨huv, hguv⟩)
      (mem_changeSet.2 ⟨hp, hne⟩)
    rcases Sym2.eq_iff.1 this with ⟨-, e⟩ | ⟨e, -⟩
    exacts [hv e, hu e]) (T.leaf b) (T.leaf c)
  simpa [T.leaf_injective.ne hb, T.leaf_injective.ne hc, hg b, hg c] using key

/-- A character with at most one change that separates a cherry is constant on all other leaves. -/
theorem IsCherry.eq_of_ne {x y : X} {p : T.V} (h : T.IsCherry x y p) {f : Character X}
    (h1 : T.score f ≤ 1) (hf : f x ≠ f y) {b c : X} (hbx : b ≠ x) (hby : b ≠ y) (hcx : c ≠ x)
    (hcy : c ≠ y) : f b = f c := by
  obtain ⟨g, hg, hc⟩ := T.exists_changes_eq_score f
  rw [← hc] at h1
  by_cases hp : g p = f x
  · exact eq_of_change_at_leaf hg h1 h.right (by rwa [hp, hg]) hby hcy
  · exact eq_of_change_at_leaf hg h1 h.left (by rwa [hg]) hbx hcx

open Classical in
/-- The character that separates `x` and `y` from all other leaves. -/
noncomputable def pair (x y : X) : Character X := fun z => decide (z = x ∨ z = y)

/-- If one change separates `x`, `y` from the other leaves, then `x` and `y` form a cherry. -/
theorem exists_isCherry_of_score_pair (n : ℕ) : ∀ {X : Type*} [Fintype X] (T : PhyloTree X),
    Fintype.card X = n + 3 → ∀ {x y : X}, x ≠ y → T.score (pair x y) ≤ 1 → ∃ p, T.IsCherry x y p := by
  classical
  induction n with
  | zero => intro X _ T hX x y hne _; exact exists_isCherry_of_card_eq_three hX hne
  | succ n ih =>
    intro X _ T hX x y hne h1
    obtain ⟨u, v, p, h⟩ := T.exists_isCherry (by omega)
    by_cases huv : pair x y u = pair x y v
    · by_cases hu : u = x ∨ u = y
      · have hv : v = x ∨ v = y := by simpa [pair, hu] using huv
        have := h.ne
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        exacts [(this rfl).elim, ⟨p, h⟩, ⟨p, h.symm⟩, (this rfl).elim]
      · have hv : ¬ (v = x ∨ v = y) := by simpa [pair, hu] using huv
        push Not at hu hv
        rw [← score_contract h huv] at h1
        have hcard := card_ne_add_one v
        obtain ⟨q, hq⟩ := ih (contract h) (by omega) (x := ⟨x, hv.1.symm⟩) (y := ⟨y, hv.2.symm⟩)
          (fun e => hne (congrArg Subtype.val e))
          (by convert h1 using 2; ext z; simp [pair, Subtype.ext_iff])
        have hl := hq.left
        have hr := hq.right
        rw [contract_adj, contract_leaf_of_ne h hu.1.symm] at hl
        rw [contract_adj, contract_leaf_of_ne h hu.2.symm] at hr
        refine ⟨q.1, hne, hl, hr, ?_⟩
        exact inner_of_adj_leaf (by omega) hl
    · have hs : ({x, y, u, v} : Finset X).card ≤ 3 := by
        have : u ∈ ({x, y} : Finset X) ∨ v ∈ ({x, y} : Finset X) := by
          by_contra hcon
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcon
          simp [pair, hcon.1.1, hcon.1.2, hcon.2.1, hcon.2.2] at huv
        have h2 : ∀ a b c : X, ({a, b, c} : Finset X).card ≤ 3 := fun _ _ _ => Finset.card_le_three
        rcases this with hm | hm
        · convert h2 x y v using 2
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
          constructor <;> intro hz <;> rcases hm with rfl | rfl <;> tauto
        · convert h2 x y u using 2
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
          constructor <;> intro hz <;> rcases hm with rfl | rfl <;> tauto
      obtain ⟨w, hw⟩ : ∃ w, w ∉ ({x, y, u, v} : Finset X) := by
        by_contra hcon
        push Not at hcon
        have := Finset.card_le_card (fun z _ => hcon z : Finset.univ ⊆ ({x, y, u, v} : Finset X))
        rw [Finset.card_univ] at this
        omega
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      have hwp : pair x y w = false := by simp [pair, hw.1, hw.2.1]
      have hout : ∀ b, b ≠ u → b ≠ v → pair x y b = false := fun b hbu hbv =>
        (h.eq_of_ne h1 huv hbu hbv hw.2.2.1 hw.2.2.2).trans hwp
      have hxt : pair x y x = true := by simp [pair]
      have hyt : pair x y y = true := by simp [pair]
      have hx : x = u ∨ x = v := by
        by_contra hcon; push Not at hcon
        rw [hout x hcon.1 hcon.2] at hxt; exact absurd hxt (by decide)
      have hy : y = u ∨ y = v := by
        by_contra hcon; push Not at hcon
        rw [hout y hcon.1 hcon.2] at hyt; exact absurd hyt (by decide)
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      exacts [(hne rfl).elim, ⟨p, h⟩, ⟨p, h.symm⟩, (hne rfl).elim]

section Lift

variable {T' : PhyloTree X} {x y : X} {p : T.V} {p' : T'.V}

open Classical in
/-- Put the two leaves of a cherry back: a map between the contracted trees becomes a map between the
trees. -/
noncomputable def lift (h : T.IsCherry x y p) (h' : T'.IsCherry x y p')
    (φ : (contract h).V → (contract h').V) (v : T.V) : T'.V :=
  if hv : v ≠ T.leaf x ∧ v ≠ T.leaf y then (φ ⟨v, hv⟩).1 else
    if v = T.leaf x then T'.leaf x else T'.leaf y

variable (h : T.IsCherry x y p) (h' : T'.IsCherry x y p') (φ : (contract h).V → (contract h').V)

theorem lift_left : lift h h' φ (T.leaf x) = T'.leaf x := by simp [lift]

theorem lift_right : lift h h' φ (T.leaf y) = T'.leaf y := by simp [lift, h.leaf_ne_leaf.symm]

theorem lift_val (v : (contract h).V) : lift h h' φ v.1 = (φ v).1 :=
  dite_eq_left (c := v.1 ≠ T.leaf x ∧ v.1 ≠ T.leaf y) v.2

theorem cases_vertex (h : T.IsCherry x y p) (v : T.V) :
    v = T.leaf x ∨ v = T.leaf y ∨ ∃ w : (contract h).V, w.1 = v := by
  by_cases hx : v = T.leaf x
  · exact .inl hx
  by_cases hy : v = T.leaf y
  · exact .inr (.inl hy)
  exact .inr (.inr ⟨⟨v, hx, hy⟩, rfl⟩)

theorem lift_lift {ψ : (contract h').V → (contract h).V} (hψ : ∀ v, ψ (φ v) = v) (v : T.V) :
    lift h' h ψ (lift h h' φ v) = v := by
  rcases cases_vertex h v with rfl | rfl | ⟨w, rfl⟩
  · rw [lift_left, lift_left]
  · rw [lift_right, lift_right]
  · rw [lift_val, lift_val, hψ]

theorem lift_adj (hφ : ∀ u v, (contract h).graph.Adj u v → (contract h').graph.Adj (φ u) (φ v))
    (hl : φ ((contract h).leaf ⟨x, h.ne⟩) = (contract h').leaf ⟨x, h.ne⟩) {u v : T.V}
    (huv : T.graph.Adj u v) : T'.graph.Adj (lift h h' φ u) (lift h h' φ v) := by
  have hp : lift h h' φ p = p' := by
    have := lift_val h h' φ ((contract h).leaf ⟨x, h.ne⟩)
    rwa [contract_leaf_self h, hl, contract_leaf_self h'] at this
  rcases cases_vertex h u with rfl | rfl | ⟨a, rfl⟩
  · rw [eq_of_adj_leaf huv.symm h.left, hp, lift_left]; exact h'.left.symm
  · rw [eq_of_adj_leaf huv.symm h.right, hp, lift_right]; exact h'.right.symm
  rcases cases_vertex h v with rfl | rfl | ⟨b, rfl⟩
  · rw [eq_of_adj_leaf huv h.left, hp, lift_left]; exact h'.left
  · rw [eq_of_adj_leaf huv h.right, hp, lift_right]; exact h'.right
  rw [lift_val, lift_val]
  exact hφ a b huv

/-- If the trees agree after contracting the same cherry, they agree. -/
theorem same_of_contract (hs : (contract h).Same (contract h')) : T.Same T' := by
  obtain ⟨φ, hφ⟩ := hs
  have hback : φ.symm ((contract h').leaf ⟨x, h.ne⟩) = (contract h).leaf ⟨x, h.ne⟩ := by
    rw [← hφ]; exact φ.symm_apply_apply _
  let e : T.V ≃ T'.V :=
    { toFun := lift h h' φ
      invFun := lift h' h φ.symm
      left_inv := lift_lift h h' φ φ.symm_apply_apply
      right_inv := lift_lift h' h φ.symm φ.apply_symm_apply }
  refine ⟨⟨e, fun {u v} => ⟨fun huv => ?_, lift_adj h h' φ (fun _ _ => φ.map_adj_iff.2) (hφ _)⟩⟩, ?_⟩
  · have := lift_adj h' h φ.symm (fun _ _ => φ.symm.map_adj_iff.2) hback huv
    rwa [← e.symm_apply_apply u, ← e.symm_apply_apply v]
  · intro z
    change lift h h' φ (T.leaf z) = T'.leaf z
    by_cases hzx : z = x
    · rw [hzx, lift_left]
    by_cases hzy : z = y
    · rw [hzy, lift_right]
    rw [← contract_leaf_of_ne h (z := ⟨z, hzy⟩) hzx, lift_val, hφ, contract_leaf_of_ne h' hzx]

end Lift

/-- Two trees on two leaves are the same. -/
theorem same_of_card_eq_two [Fintype X] (hX : Fintype.card X = 2) (T T' : PhyloTree X) : T.Same T' := by
  classical
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have key : ∀ T : PhyloTree X, Function.Bijective T.leaf ∧
      ∀ u v, T.graph.Adj u v ↔ u ≠ v := fun T => by
    have := Fintype.ofFinite T.V
    have hV := card_vertices (T := T) hX.ge
    rw [Nat.card_eq_fintype_card] at hV
    have hb : Function.Bijective T.leaf :=
      (Fintype.bijective_iff_injective_and_card _).2 ⟨T.leaf_injective, by omega⟩
    refine ⟨hb, fun u v => ⟨fun h => h.ne, fun hne => ?_⟩⟩
    obtain ⟨x, rfl⟩ := hb.2 u
    obtain ⟨w, hw⟩ := T.exists_adj_leaf x
    have : w = v := by
      by_contra hwv
      have h3 : ({T.leaf x, v, w} : Finset T.V).card = 3 :=
        Finset.card_eq_three.2 ⟨_, _, _, hne, hw.ne', Ne.symm hwv, rfl⟩
      have := Finset.card_le_univ ({T.leaf x, v, w} : Finset T.V)
      omega
    exact this ▸ hw.symm
  let e := (Equiv.ofBijective _ (key T).1).symm.trans (Equiv.ofBijective _ (key T').1)
  refine ⟨⟨e, fun {u v} => ?_⟩, fun x => ?_⟩
  · rw [(key T).2, (key T').2, e.injective.ne_iff]
  · simp [e]

/-- **Trees with the same one-change characters are the same.** It is enough that every character with
score 1 on `T` has score at most 1 on `T'`. -/
theorem same_of_score_one (n : ℕ) : ∀ {X : Type*} [Fintype X] (T T' : PhyloTree X),
    Fintype.card X = n + 2 → (∀ f, T.score f = 1 → T'.score f ≤ 1) → T.Same T' := by
  classical
  induction n with
  | zero => intro X _ T T' hX _; exact same_of_card_eq_two hX T T'
  | succ n ih =>
    intro X _ T T' hX hs
    obtain ⟨x, y, p, h⟩ := T.exists_isCherry (by omega)
    have hxy : pair x y x = pair x y y := by simp [pair]
    have h1 : T.score (pair x y) = 1 := by
      apply le_antisymm
      · rw [← score_contract h hxy]
        refine score_single_le ⟨x, h.ne⟩ fun a b ha hb => ?_
        have ha' : a.1 ≠ x := fun e => ha (Subtype.ext e)
        have hb' : b.1 ≠ x := fun e => hb (Subtype.ext e)
        simp [pair, ha', hb', a.2, b.2]
      · rw [Nat.one_le_iff_ne_zero, Ne, score_eq_zero_iff]
        intro hcon
        obtain ⟨z, hz⟩ : ∃ z, z ∉ ({x, y} : Finset X) := by
          by_contra hall
          push Not at hall
          have := Finset.card_le_card (fun z _ => hall z : Finset.univ ⊆ ({x, y} : Finset X))
          have := Finset.card_le_two (a := x) (b := y)
          rw [Finset.card_univ] at *
          omega
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        have := hcon x z
        simp [pair, hz] at this
    obtain ⟨p', h'⟩ := exists_isCherry_of_score_pair n T' hX h.ne (hs _ h1)
    have hcard := card_ne_add_one y
    refine same_of_contract h h' (ih _ _ (by omega) fun f hf => ?_)
    let F : Character X := fun z => if hz : z ≠ y then f ⟨z, hz⟩ else f ⟨x, h.ne⟩
    have hF : F x = F y := by simp [F, h.ne]
    have hFf : (fun z : {z : X // z ≠ y} => F z.1) = f := by ext z; simp [F, z.2]
    have e1 := score_contract h hF
    have e2 := score_contract h' hF
    rw [hFf] at e1 e2
    rw [e2]
    exact hs _ (e1 ▸ hf)

/-- **The case `k = 1`** for every number `n ≥ 2` of leaves: `T` is the unique maximum parsimony tree for
the characters that need exactly one change on `T`. -/
theorem isUniqueMPTree_one [Fintype X] (h : 2 ≤ Fintype.card X) (T : PhyloTree X) :
    T.IsUniqueMPTree (T.alignment 1) := by
  intro T' hne
  have hpos : ∀ f ∈ T.alignment 1, T.score f ≤ T'.score f := fun f hf => by
    rw [mem_alignment] at hf
    rw [hf, Nat.one_le_iff_ne_zero, Ne, score_eq_zero_iff, ← score_eq_zero_iff (T := T), hf]
    exact one_ne_zero
  refine Finset.sum_lt_sum hpos ?_
  by_contra hcon
  push Not at hcon
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h
  refine hne (same_of_score_one n T T' (by omega) fun f hf => ?_)
  exact (hcon f (mem_alignment.2 hf)).trans hf.le

end Parsimony.PhyloTree

namespace Parsimony

/-- **Positive control: the conjecture holds for `k = 1`.** -/
theorem conjectureFor_one : ConjectureFor 1 := fun X _ T hk =>
  T.isUniqueMPTree_one (by have := (le_div_three_iff _ _).1 hk; omega)

end Parsimony
