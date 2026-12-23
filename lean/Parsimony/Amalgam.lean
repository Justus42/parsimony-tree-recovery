module

public import Parsimony.SuitableCherry

/-!
# A common tree for two trees that differ in one leaf each

Let `U` be a tree with the leaves `Y` and one more leaf `s`, and `G` a tree with the leaves `Y` and one more leaf `p`. If both
are the same tree without the additional leaf, there is a tree with the leaves `Y`, `s` and `p` that gives `U` without `p`
and `G` without `s`, and in which `p` and `s` are not a cherry (`exists_amalgam`). Such an additional leaf is `none` in
`Option Y`. "The same tree" is expressed by the scores of partial characters.
-/

@[expose] public section

namespace Parsimony.PhyloTree

universe u

variable {X Y : Type u}

/-- A partial character with the state `s` at the additional leaf. -/
def opt (s : Option Bool) (σ : Y → Option Bool) : Option Y → Option Bool
  | none => s
  | some y => σ y

@[simp] theorem opt_none (s : Option Bool) (σ : Y → Option Bool) : opt s σ none = s := rfl
@[simp] theorem opt_some (s : Option Bool) (σ : Y → Option Bool) (y : Y) : opt s σ (some y) = σ y := rfl

theorem eq_opt (σ : Option Y → Option Bool) : σ = opt (σ none) fun y => σ (some y) := by ext1 y; cases y <;> rfl

/-- In a cherry, the states of both leaves can be moved to one of them. -/
theorem IsCherry.partialScore_eq [DecidableEq X] {T : PhyloTree X} {x y : X} {p : T.V} (h : T.IsCherry x y p) {σ τ : X → Option Bool}
    (hx : τ x = join (σ x) (σ y)) (hy : τ y = none) (hz : ∀ z, z ≠ x → z ≠ y → τ z = σ z) :
    T.partialScore σ = clash (σ x) (σ y) + T.partialScore τ := by
  rw [partialScore_contract h σ, partialScore_contract h τ, hy, clash_none_right, zero_add]
  congr 2
  ext1 z
  by_cases hzx : z.1 = x
  · simp only [joinAt, hzx, ite_true]; rw [hx, hy, join_comm _ none]; rfl
  · simp only [joinAt, hzx, ite_false]; exact (hz _ hzx z.2).symm

/-- **Replacing a leaf by a cherry**, for partial characters. -/
theorem exists_expand_partial [DecidableEq X] [Fintype Y] (hY : 2 ≤ Fintype.card Y) (T : PhyloTree Y) {y : X} (i : Y → X)
    (hi : Function.Injective i) (hy : ∀ z, z ≠ y ↔ ∃ w, i w = z) (c : Y) :
    ∃ (S : PhyloTree X) (p : S.V), S.IsCherry (i c) y p ∧ ∀ (σ : X → Option Bool) (τ : Y → Option Bool),
      τ c = join (σ (i c)) (σ y) → (∀ w, w ≠ c → τ w = σ (i w)) →
        S.partialScore σ = clash (σ (i c)) (σ y) + T.partialScore τ := by
  obtain ⟨S, p, h, hS⟩ := exists_expand hY T i hi hy c
  refine ⟨S, p, h, fun σ τ h1 h2 => ?_⟩
  have key : ∀ ρ : {z : X // z ≠ y} → Option Bool, (contract h).partialScore ρ =
      T.partialScore fun w => ρ ⟨i w, (hy _).2 ⟨w, rfl⟩⟩ := by
    intro ρ
    choose e he using fun z : {z : X // z ≠ y} => (hy z.1).1 z.2
    refine partialScore_eq_of_score (i := e) (fun ρ w => ρ ⟨i w, (hy _).2 ⟨w, rfl⟩⟩)
      (fun ρ z => congrArg ρ (Subtype.ext (he z))) (fun _ w hw => (hw ⟨i w, (hy _).2 ⟨w, rfl⟩⟩ (hi (he _))).elim) (fun f => ?_) ρ
    obtain ⟨g, hg, hgb, hgg⟩ := exists_score_contract h f
    have hg' : g (i c) = g y := by rw [hgb]; exact hgg ⟨i c, h.ne⟩
    rw [← hg, hS g hg', partialScore_some]
    congr 1
    ext1 w
    exact hgg ⟨i w, (hy _).2 ⟨w, rfl⟩⟩
  rw [partialScore_contract h, key]
  congr 2
  ext1 w
  by_cases hw : w = c
  · subst hw; simp [joinAt, h1]
  · have : i w ≠ i c := fun e => hw (hi e)
    simp [joinAt, this, h2 w hw]

/-- The leaves after removing `some b`. -/
def optNe [DecidableEq Y] (b : Y) : {z : Option Y // z ≠ some b} ≃ Option {y : Y // y ≠ b} where
  toFun
    | ⟨none, _⟩ => none
    | ⟨some y, h⟩ => some ⟨y, fun e => h (congrArg some e)⟩
  invFun
    | none => ⟨none, by simp⟩
    | some y => ⟨some y.1, fun e => y.2 (Option.some.inj e)⟩
  left_inv := by rintro ⟨_ | y, h⟩ <;> rfl
  right_inv := by rintro (_ | y) <;> rfl

/-- Contracting a cherry that does not contain the additional leaf. -/
theorem exists_contract_opt [DecidableEq Y] {T : PhyloTree (Option Y)} {a b : Y} {p : T.V} (h : T.IsCherry (some a) (some b) p) :
    ∃ T' : PhyloTree (Option {y : Y // y ≠ b}), ∀ s σ, T.partialScore (opt s σ) = clash (σ a) (σ b) + T'.partialScore (opt s (joinAt σ a b)) := by
  refine ⟨(contract h).renameLeaves (optNe b), fun s σ => ?_⟩
  rw [partialScore_contract h, partialScore_renameLeaves]
  congr 2
  ext1 ⟨z, hz⟩
  cases z with
  | none => simp [joinAt, optNe]
  | some y => simp [joinAt, optNe]

/-- If a character with at most one change has the state `true` exactly at `x` and `y`, these leaves are a cherry. -/
theorem isCherry_of_pair [Fintype X] [DecidableEq X] (T : PhyloTree X) {x y c : X} (hxy : x ≠ y) (hx : c ≠ x) (hy : c ≠ y)
    (h : T.score (pair x y) ≤ 1) : ∃ p, T.IsCherry x y p := by
  have h3 : 3 ≤ Fintype.card X := by
    have := Finset.card_le_univ ({x, y, c} : Finset X)
    rwa [Finset.card_eq_three.2 ⟨x, y, c, hxy, hx.symm, hy.symm, rfl⟩] at this
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' h3
  obtain ⟨u, v, p, hp, hu, hv⟩ := exists_isCherry_true n T hn h hxy (pair_apply.2 (.inl rfl)) (pair_apply.2 (.inr rfl))
    (pair_eq_false.2 ⟨hx, hy⟩)
  rw [pair_apply] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  exacts [(hp.ne rfl).elim, ⟨p, hp⟩, ⟨p, hp.symm⟩, (hp.ne rfl).elim]

/-- A leaf is in at most one cherry, if there are at least four leaves. -/
theorem IsCherry.two_le_score [Fintype X] {T : PhyloTree X} {a b c d : X} {p : T.V} (h : T.IsCherry a b p) (hc : c ≠ a ∧ c ≠ b)
    (hd : d ≠ a ∧ d ≠ b ∧ d ≠ c) : 1 < T.score (pair c b) := by
  by_contra hcon
  have hab := h.ne
  have h2 : 2 ≤ Fintype.card X := Fintype.one_lt_card_iff.2 ⟨a, b, hab⟩
  obtain ⟨r, s, H⟩ := compat' h.score_pair_le (not_lt.1 hcon) h2
  have h1 := H a
  have h2 := H b
  have h3 := H c
  have h4 := H d
  simp only [pair, hab, hab.symm, hc.1, hc.1.symm, hc.2, hc.2.symm, hd.1, hd.2.1, hd.2.2, or_false, or_true, or_self,
    decide_true, decide_false] at h1 h2 h3 h4
  revert h1 h2 h3 h4
  cases r <;> cases s <;> simp

theorem score_eq_opt (T : PhyloTree (Option Y)) (f : Character (Option Y)) :
    T.score f = T.partialScore (opt (some (f none)) fun y => some (f (some y))) := by
  rw [← partialScore_some]; congr 1; ext1 y; cases y <;> rfl

theorem exists_third [Fintype Y] (hY : 2 ≤ Fintype.card Y) (y : Y) : ∃ z, z ≠ y :=
  Fintype.exists_ne_of_one_lt_card hY y

/-- **The common tree.** The leaf `none` stands for `p` and `some none` for `s`. -/
theorem exists_amalgam (n : ℕ) : ∀ {Y : Type u} [Fintype Y] [DecidableEq Y] (U G : PhyloTree (Option Y)), Fintype.card Y = n + 2 →
    (∀ σ, U.partialScore (opt none σ) = G.partialScore (opt none σ)) →
    ∃ R : PhyloTree (Option (Option Y)), (∀ s σ, R.partialScore (opt none (opt s σ)) = U.partialScore (opt s σ)) ∧
      (∀ s σ, R.partialScore (opt s (opt none σ)) = G.partialScore (opt s σ)) ∧ 1 < R.score (pair none (some none)) := by
  -- the additional leaf of `U` is in a cherry
  have first : ∀ {Y : Type u} [Fintype Y] [DecidableEq Y] (U G : PhyloTree (Option Y)), 2 ≤ Fintype.card Y →
      (∀ σ, U.partialScore (opt none σ) = G.partialScore (opt none σ)) → ∀ (y : Y) (p : U.V), U.IsCherry none (some y) p →
      ∃ R : PhyloTree (Option (Option Y)), (∀ s σ, R.partialScore (opt none (opt s σ)) = U.partialScore (opt s σ)) ∧
        (∀ s σ, R.partialScore (opt s (opt none σ)) = G.partialScore (opt s σ)) ∧
        ∃ q, R.IsCherry (some (some y)) (some none) q := by
    intro Y _ _ U G hY hUG y p h
    have hcard : Fintype.card (Option Y) = Fintype.card Y + 1 := Fintype.card_option
    obtain ⟨R, q, hq, hR⟩ := exists_expand_partial (X := Option (Option Y)) (y := some none) (by omega) G
      (fun o => o.map some) (Option.map_injective (Option.some_injective Y))
      (by rintro (_ | _ | z)
          · simp
          · simp
          · simp) (some y)
    have h1 : ∀ s t σ, R.partialScore (opt t (opt s σ)) = clash (σ y) s + G.partialScore (opt t (Function.update σ y (join (σ y) s))) := by
      intro s t σ
      refine hR _ _ (by simp) ?_
      rintro (_ | z) hz
      · rfl
      · have : z ≠ y := fun e => hz (congrArg some e)
        simp [this]
    refine ⟨R, fun s σ => ?_, fun s σ => ?_, q, hq⟩
    · rw [h1, h.symm.partialScore_eq (σ := opt s σ) (τ := opt none (Function.update σ y (join (σ y) s))) (by simp) rfl, hUG]
      · rfl
      · rintro (_ | z) hz hz'
        · exact (hz' rfl).elim
        · have : z ≠ y := fun e => hz (congrArg some e)
          simp [this]
    · rw [h1, clash_none_right, zero_add, join_comm]
      congr 2
      exact Function.update_eq_self y σ
  induction n with
  | zero =>
    intro Y _ _ U G hY hUG
    obtain ⟨y⟩ : Nonempty Y := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨p, h⟩ := exists_isCherry_of_card_eq_three (T := U) (by rw [Fintype.card_option]; omega) (Option.some_ne_none y).symm
    obtain ⟨R, h1, h2, q, h3⟩ := first U G (by omega) hUG y p h
    obtain ⟨z, hz⟩ := exists_third (by omega) y
    exact ⟨R, h1, h2, h3.two_le_score (d := some (some z)) (by simp) (by simpa using hz)⟩
  | succ n ih =>
    intro Y _ _ U G hY hUG
    by_cases hU : ∃ y p, U.IsCherry none (some y) p
    · obtain ⟨y, p, h⟩ := hU
      obtain ⟨R, h1, h2, q, h3⟩ := first U G (by omega) hUG y p h
      obtain ⟨z, hz⟩ := exists_third (by omega) y
      exact ⟨R, h1, h2, h3.two_le_score (d := some (some z)) (by simp) (by simpa using hz)⟩
    by_cases hG : ∃ y p, G.IsCherry none (some y) p
    · obtain ⟨y, p, h⟩ := hG
      obtain ⟨R, h1, h2, q, h3⟩ := first G U (by omega) (fun σ => (hUG σ).symm) y p h
      obtain ⟨z, hz⟩ := exists_third (by omega) y
      -- exchange the two additional leaves
      let e : Option (Option Y) ≃ Option (Option Y) :=
        { toFun := fun o => match o with
            | none => some none
            | some none => none
            | some (some y) => some (some y)
          invFun := fun o => match o with
            | none => some none
            | some none => none
            | some (some y) => some (some y)
          left_inv := by rintro (_ | _ | y) <;> rfl
          right_inv := by rintro (_ | _ | y) <;> rfl }
      have he : ∀ s t σ, (fun o => opt s (opt t σ) (e o)) = opt t (opt s σ) := fun s t σ => by
        ext1 o; rcases o with _ | _ | y <;> rfl
      refine ⟨R.renameLeaves e, fun s σ => ?_, fun s σ => ?_, ?_⟩
      · rw [partialScore_renameLeaves, he, h2]
      · rw [partialScore_renameLeaves, he, h1]
      · rw [score_renameLeaves]
        have := h3.two_le_score (c := none) (d := some (some z)) (by simp) (by simpa using hz)
        convert this using 2
        ext1 o
        rcases o with _ | _ | y <;> simp [pair, e]
    -- no cherry contains an additional leaf
    have hord : ∀ T : PhyloTree (Option Y), (¬ ∃ y p, T.IsCherry none (some y) p) → ∀ {u v p}, T.IsCherry u v p →
        ∃ a b, u = some a ∧ v = some b := by
      intro T hT u v p h
      rcases u with _ | u <;> rcases v with _ | v
      · exact (h.ne rfl).elim
      · exact (hT ⟨v, p, h⟩).elim
      · exact (hT ⟨u, p, h.symm⟩).elim
      · exact ⟨u, v, rfl, rfl⟩
    have hcard : Fintype.card (Option Y) = n + 1 + 3 := by rw [Fintype.card_option]; omega
    obtain ⟨u, v, p, h⟩ := U.exists_isCherry (by omega)
    obtain ⟨a, b, rfl, rfl⟩ := hord U hU h
    have hab : a ≠ b := fun e => h.ne (congrArg some e)
    -- the same cherry in `G`
    have hG' : ∃ q, G.IsCherry (some a) (some b) q := by
      have h1 : G.partialScore (opt none fun y => some (pair a b y)) ≤ 1 := by
        rw [← hUG]
        refine (partialScore_le_score U (f := pair (some a) (some b)) ?_).trans h.score_pair_le
        rintro (_ | y) c hc
        · simp at hc
        · simpa [pair] using hc
      obtain ⟨g, hg, hg1⟩ := G.exists_score_eq_partialScore (opt none fun y => some (pair a b y))
      have hg' : ∀ y, g (some y) = pair a b y := fun y => hg (some y) _ rfl
      obtain ⟨c, hc⟩ : ∃ c, c ∉ [a, b] := exists_notMem_list _ (by simp; omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hc
      obtain ⟨u, v, q, hq, hu, hv⟩ := exists_isCherry_true (n + 1) G hcard (f := g) (by omega) (a := some a) (b := some b)
        (c := some c) (by simpa using hab) (by rw [hg', pair_apply]; exact .inl rfl) (by rw [hg', pair_apply]; exact .inr rfl)
        (by rw [hg', pair_eq_false]; exact hc)
      obtain ⟨u, v, rfl, rfl⟩ := hord G hG hq
      rw [hg', pair_apply] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      exacts [(hq.ne rfl).elim, ⟨q, hq⟩, ⟨q, hq.symm⟩, (hq.ne rfl).elim]
    obtain ⟨q, hq⟩ := hG'
    obtain ⟨U', hU'⟩ := exists_contract_opt h
    obtain ⟨G', hG'⟩ := exists_contract_opt hq
    have hcard' := card_ne_add_one b
    have hext : ∀ τ : {y : Y // y ≠ b} → Option Bool, ∃ σ : Y → Option Bool, σ b = none ∧ joinAt σ a b = τ := by
      intro τ
      refine ⟨fun y => if h : y ≠ b then τ ⟨y, h⟩ else none, by simp, ?_⟩
      ext1 ⟨y, hy⟩
      by_cases hya : y = a
      · subst hya; simp [joinAt, hab, join_comm _ none]; rfl
      · simp [joinAt, hya, hy]
    obtain ⟨R', h1, h2, h3⟩ := ih U' G' (by omega) fun τ => by
      obtain ⟨σ, hσ, rfl⟩ := hext τ
      have e1 := hU' none σ
      have e2 := hG' none σ
      have e3 := hUG σ
      omega
    have hR' : 2 ≤ Fintype.card (Option (Option {y : Y // y ≠ b})) := by
      rw [Fintype.card_option, Fintype.card_option]; omega
    obtain ⟨R, q, hq, hR⟩ := exists_expand_partial (X := Option (Option Y)) (y := some (some b)) hR' R'
      (fun o => o.map (Option.map Subtype.val)) (Option.map_injective (Option.map_injective Subtype.val_injective))
      (by rintro (_ | _ | z)
          · exact ⟨fun _ => ⟨none, rfl⟩, fun _ => by simp⟩
          · exact ⟨fun _ => ⟨some none, rfl⟩, fun _ => by simp⟩
          · refine ⟨fun hz => ⟨some (some ⟨z, fun e => hz (by rw [e])⟩), rfl⟩, ?_⟩
            rintro ⟨_ | _ | w, hw⟩ e
            · simp at hw
            · simp at hw
            · simp only [Option.map_some, Option.some.injEq] at hw e
              exact w.2 (hw.trans e)) (some (some ⟨a, hab⟩))
    have h4 : ∀ s t σ, R.partialScore (opt t (opt s σ)) = clash (σ a) (σ b) + R'.partialScore (opt t (opt s (joinAt σ a b))) := by
      intro s t σ
      refine hR _ _ (by simp [joinAt]) ?_
      rintro (_ | _ | z) hz
      · rfl
      · rfl
      · have : z.1 ≠ a := fun e => hz (congrArg (some ∘ some) (Subtype.ext e))
        simp [joinAt, this]
    refine ⟨R, fun s σ => by rw [h4, h1, hU'], fun s σ => by rw [h4, h2, hG'], ?_⟩
    convert h3 using 1
    rw [score_eq_opt, score_eq_opt]
    have e1 : ∀ (Z : Type u) [DecidableEq (Option (Option Z))], (fun o : Option Z => some (pair none (some none) (some o))) = opt (some true) fun _ => some false := by
      intro Z _; ext1 o; cases o <;> simp [pair]
    rw [e1, e1, h4]
    have e2 : joinAt (fun _ : Y => some false) a b = fun _ => some false := by ext1 y; simp [joinAt, join]
    rw [e2]
    simp [clash, pair]

end Parsimony.PhyloTree
