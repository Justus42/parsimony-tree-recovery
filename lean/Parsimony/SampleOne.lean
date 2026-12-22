module

public import Parsimony.Expand
public import Mathlib.Combinatorics.Enumerative.InclusionExclusion

/-!
# One change: the exact probability

For `k = 1` a sample decides for `T` exactly if it contains every inner split of `T`, in one of its two forms
(`winsSample_iff`). If an inner split is missing, some other tree has all the others (`exists_neighbour`). Counting
gives `winProb_one`, Theorem 1 of `stichproben/BEWEIS.md`.
-/

@[expose] public section

namespace Parsimony

open Finset

universe u

/-- The character singles out one leaf, or none. Its split belongs to every tree. -/
def IsSingle {X : Type u} (f : Character X) : Prop := ∃ y, ∀ a b, a ≠ y → b ≠ y → f a = f b

/-- Exchange the two states. -/
def opp {X : Type u} (f : Character X) : Character X := fun x => !f x

@[simp] theorem opp_opp {X : Type u} (f : Character X) : opp (opp f) = f := by ext1 x; simp [opp]

theorem IsSingle.opp {X : Type u} {f : Character X} (h : IsSingle f) : IsSingle (opp f) :=
  let ⟨y, hy⟩ := h; ⟨y, fun a b ha hb => congrArg not (hy a b ha hb)⟩

namespace PhyloTree

variable {X : Type u}

theorem score_le_one_of_isSingle (T : PhyloTree X) {f : Character X} (h : IsSingle f) : T.score f ≤ 1 :=
  let ⟨y, hy⟩ := h; score_single_le y hy

theorem score_opp (T : PhyloTree X) (f : Character X) : T.score (opp f) = T.score f := by
  have key : ∀ f, T.score (opp f) ≤ T.score f := fun f => by
    have h0 : T.score (fun _ => true) = 0 := score_eq_zero_iff.2 fun _ _ => rfl
    have := T.score_tog_le (fun _ => true) f
    have e : tog (fun _ => true) f = opp f := by ext1 z; simp [tog, opp]
    rw [e] at this
    omega
  refine le_antisymm (key f) ?_
  simpa using key (opp f)

variable {T : PhyloTree X}

/-- A split that separates a cherry singles out one leaf. -/
theorem IsCherry.isSingle [Fintype X] (hX : 3 ≤ Fintype.card X) {x y : X} {p : T.V} (h : T.IsCherry x y p)
    {f : Character X} (h1 : T.score f ≤ 1) (hf : f x ≠ f y) : IsSingle f := by
  classical
  obtain ⟨w, hw⟩ : ∃ w, w ∉ ({x, y} : Finset X) := by
    by_contra hall
    push Not at hall
    have h1 := Finset.card_le_card (fun z _ => hall z : univ ⊆ ({x, y} : Finset X))
    have h2 := Finset.card_le_two (a := x) (b := y)
    rw [Finset.card_univ] at h1
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  have hc : ∀ z, z ≠ x → z ≠ y → f z = f w := fun z h2 h3 => h.eq_of_ne h1 hf h2 h3 hw.1 hw.2
  by_cases hx : f x = f w
  · refine ⟨y, ?_⟩
    have : ∀ a, a ≠ y → f a = f w := fun a ha => if e : a = x then e ▸ hx else hc a e ha
    exact fun a b ha hb => (this a ha).trans (this b hb).symm
  · refine ⟨x, ?_⟩
    have hy : f y = f w := by
      revert hf hx; generalize f x = a; generalize f y = b; generalize f w = c; revert a b c; decide
    have : ∀ a, a ≠ x → f a = f w := fun a ha => if e : a = y then e ▸ hy else hc a ha e
    exact fun a b ha hb => (this a ha).trans (this b hb).symm

/-- If a character has equal states at `c`, `d` and singles out a leaf after removing `d`, but not before, then it
separates `c`, `d` from the rest. -/
theorem eq_of_isSingle_drop {c d : X} (hne : c ≠ d) {f : Character X} (hf : f c = f d) (h : ¬ IsSingle f)
    (h' : IsSingle fun z : {z : X // z ≠ d} => f z.1) : ∃ b, ∀ z, z ≠ c → z ≠ d → f z = b ∧ f c ≠ b := by
  obtain ⟨⟨y, hyd⟩, hy⟩ := h'
  by_cases hyc : y = c
  · subst hyc
    by_cases hw : ∃ w, w ≠ y ∧ w ≠ d
    · obtain ⟨w, hwc, hwd⟩ := hw
      refine ⟨f w, fun z hz hzd => ⟨hy ⟨z, hzd⟩ ⟨w, hwd⟩ (fun e => hz (congrArg Subtype.val e))
        fun e => hwc (congrArg Subtype.val e), fun e => h ⟨y, fun a b _ _ => ?_⟩⟩⟩
      have : ∀ a, f a = f w := fun a => by
        by_cases h1 : a = y
        · rw [h1, e]
        by_cases h2 : a = d
        · rw [h2, ← hf, e]
        exact hy ⟨a, h2⟩ ⟨w, hwd⟩ (fun e => h1 (congrArg Subtype.val e)) fun e => hwc (congrArg Subtype.val e)
      rw [this a, this b]
    · exact ⟨true, fun z hz hzd => (hw ⟨z, hz, hzd⟩).elim⟩
  · refine (h ⟨y, ?_⟩).elim
    have : ∀ a, a ≠ y → f a = f c := fun a ha => by
      by_cases h2 : a = d
      · rw [h2, hf]
      exact hy ⟨a, h2⟩ ⟨c, hne⟩ (fun e => ha (congrArg Subtype.val e)) fun e => hyc (congrArg Subtype.val e).symm
    exact fun a b ha hb => (this a ha).trans (this b hb).symm

/-- **A neighbour.** For every inner split `f` of `T` there is another tree that has all other splits of `T`. -/
theorem exists_neighbour (n : ℕ) : ∀ {X : Type u} [Fintype X] (T : PhyloTree X), Fintype.card X = n + 4 →
    ∀ f : Character X, T.score f ≤ 1 → ¬ IsSingle f →
      ∃ S : PhyloTree X, ¬ T.Same S ∧ ∀ g, T.score g ≤ 1 → g ≠ f → g ≠ opp f → S.score g ≤ 1 := by
  classical
  induction n with
  | zero =>
    intro X _ T hX f h1 hf
    obtain ⟨x, y, p, h⟩ := T.exists_isCherry (by omega)
    have hxy : f x = f y := by
      by_contra hne; exact hf (h.isSingle (by omega) h1 hne)
    -- the two other leaves
    have h2 : ((univ.erase x).erase y).card = 2 := by
      rw [card_erase_of_mem (mem_erase.2 ⟨h.ne.symm, mem_univ _⟩), card_erase_of_mem (mem_univ _), card_univ, hX]
    obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 h2
    have hmem : ∀ z, z ≠ x → z ≠ y → z = a ∨ z = b := fun z h3 h4 => by
      have : z ∈ (univ.erase x).erase y := by simp [h3, h4]
      rw [he] at this; simpa using this
    have ha : a ≠ x ∧ a ≠ y := by
      have : a ∈ (univ.erase x).erase y := by rw [he]; simp
      simpa [and_comm] using this
    have hb : b ≠ x ∧ b ≠ y := by
      have : b ∈ (univ.erase x).erase y := by rw [he]; simp
      simpa [and_comm] using this
    have hall : ∀ z, z = x ∨ z = y ∨ z = a ∨ z = b := fun z => by
      by_cases h3 : z = x
      · exact .inl h3
      by_cases h4 : z = y
      · exact .inr (.inl h4)
      · exact .inr (.inr (hmem z h3 h4))
    -- an inner split is the split of the cherry
    have key : ∀ g : Character X, T.score g ≤ 1 → ¬ IsSingle g → g x = g y ∧ g a = g b ∧ g x ≠ g a := by
      intro g h3 h4
      have h5 : g x = g y := by
        by_contra hne; exact h4 (h.isSingle (by omega) h3 hne)
      have h6 : g a = g b := by
        by_contra h6
        have : g a = g x ∨ g b = g x := by
          revert h6; generalize g a = r; generalize g b = s; generalize g x = t; revert r s t; decide
        rcases this with h7 | h7
        · refine h4 ⟨b, fun c d hc hd => ?_⟩
          have : ∀ c, c ≠ b → g c = g x := fun c hc => by
            rcases hall c with rfl | rfl | rfl | rfl
            exacts [rfl, h5.symm, h7, (hc rfl).elim]
          rw [this c hc, this d hd]
        · refine h4 ⟨a, fun c d hc hd => ?_⟩
          have : ∀ c, c ≠ a → g c = g x := fun c hc => by
            rcases hall c with rfl | rfl | rfl | rfl
            exacts [rfl, h5.symm, (hc rfl).elim, h7]
          rw [this c hc, this d hd]
      refine ⟨h5, h6, fun h7 => h4 ⟨a, fun c d _ _ => ?_⟩⟩
      have : ∀ c, g c = g x := fun c => by
        rcases hall c with rfl | rfl | rfl | rfl
        exacts [rfl, h5.symm, h7.symm, (h7.trans h6).symm]
      rw [this c, this d]
    have hcard := card_ne_add_one y
    obtain ⟨S, q, hq, hS⟩ := exists_expand (by omega) (contract h) (y := y) Subtype.val Subtype.val_injective
      (fun z => ⟨fun hz => ⟨⟨z, hz⟩, rfl⟩, fun ⟨w, hw⟩ => hw ▸ w.2⟩) ⟨a, ha.2⟩
    refine ⟨S, fun hs => ?_, fun g h3 h4 h5 => ?_⟩
    · -- `a`, `y` is a cherry of `S`, but not of `T`
      have h3 : S.score (pair a y) ≤ 1 := score_pair_le hq
      rw [← hs.score_eq] at h3
      obtain ⟨r, s, hrs⟩ := T.compat 2 hX (score_pair_le h) h3
      have e1 := hrs x
      have e2 := hrs y
      have e3 := hrs a
      have e4 := hrs b
      clear hrs
      simp only [pair, h.ne, ha.1, ha.2, hb.1, hb.2, hab.symm, ha.1.symm, or_true, or_false, decide_true, decide_false] at e1 e2 e3 e4
      revert e1 e2 e3 e4 r s; decide
    · by_cases h6 : IsSingle g
      · exact S.score_le_one_of_isSingle h6
      · obtain ⟨g1, g2, g3⟩ := key g h3 h6
        obtain ⟨f1, f2, f3⟩ := key f h1 hf
        have : g x = f x ∨ g x = !f x := by
          generalize g x = r; generalize f x = s; revert r s; decide
        have hne : ∀ r s : Bool, r ≠ s → s = !r := by decide
        rcases this with h7 | h7
        · refine (h4 (funext fun z => ?_)).elim
          rcases hall z with rfl | rfl | rfl | rfl
          · exact h7
          · rw [← g1, h7, f1]
          · rw [hne _ _ g3, h7, hne _ _ f3]
          · rw [← g2, ← f2, hne _ _ g3, h7, hne _ _ f3]
        · refine (h5 (funext fun z => ?_)).elim
          rcases hall z with rfl | rfl | rfl | rfl
          · exact h7
          · rw [← g1, h7, opp, f1]
          · rw [hne _ _ g3, h7, opp, hne _ _ f3]
          · rw [← g2, opp, ← f2, hne _ _ g3, h7, hne _ _ f3]
  | succ n ih =>
    intro X _ T hX f h1 hf
    -- a cherry that is not cut off by `f`
    have step : ∀ {c d : X} {p : T.V}, T.IsCherry c d p → ¬ IsSingle (fun z : {z : X // z ≠ d} => f z.1) →
        ∃ S : PhyloTree X, ¬ T.Same S ∧ ∀ g, T.score g ≤ 1 → g ≠ f → g ≠ opp f → S.score g ≤ 1 := by
      intro c d p h hs
      have hcd : f c = f d := by
        by_contra hne; exact hf (h.isSingle (by omega) h1 hne)
      have hcard := card_ne_add_one d
      obtain ⟨S', hS', hg'⟩ := ih (contract h) (by omega) _ (by rwa [score_contract h hcd]) hs
      obtain ⟨S, q, hq, hS⟩ := exists_expand (by omega) S' (y := d) Subtype.val Subtype.val_injective
        (fun z => ⟨fun hz => ⟨⟨z, hz⟩, rfl⟩, fun ⟨w, hw⟩ => hw ▸ w.2⟩) ⟨c, h.ne⟩
      refine ⟨S, fun hT => hS' (same_of_splits_eq (by omega) ?_), fun g h3 h4 h5 => ?_⟩
      · ext g
        have e : copy c d h.ne g c = copy c d h.ne g d := by simp [copy, h.ne]
        rw [mem_splits, mem_splits, ← score_copy h, hT.score_eq, hS _ e]
        simp only [copy_val]
      · by_cases hg : g c = g d
        · rw [hS g hg]
          have ext : ∀ f : Character X, f c = f d → (fun w : {z : X // z ≠ d} => g w.1) = (fun w => f w.1) → g = f :=
            fun f hf e => funext fun z => by
              by_cases hz : z = d
              · rw [hz, ← hg, ← hf]; exact congrFun e ⟨c, h.ne⟩
              · exact congrFun e ⟨z, hz⟩
          exact hg' _ (by rwa [score_contract h hg]) (fun e => h4 (ext f hcd e))
            fun e => h5 (ext (opp f) (congrArg not hcd) e)
        · exact S.score_le_one_of_isSingle (h.isSingle (by omega) h3 hg)
    obtain ⟨c, d, p, h⟩ := T.exists_isCherry (by omega)
    by_cases hs : IsSingle (fun z : {z : X // z ≠ d} => f z.1)
    · obtain ⟨c', d', p', h', hc', hd'⟩ := T.exists_isCherry_ne (n + 2) hX c
      by_cases hs' : IsSingle (fun z : {z : X // z ≠ d'} => f z.1)
      · exfalso
        have hcd : f c = f d := by
          by_contra hne; exact hf (h.isSingle (by omega) h1 hne)
        have hcd' : f c' = f d' := by
          by_contra hne; exact hf (h'.isSingle (by omega) h1 hne)
        obtain ⟨b, hb⟩ := eq_of_isSingle_drop h.ne hcd hf hs
        obtain ⟨b', hb'⟩ := eq_of_isSingle_drop h'.ne hcd' hf hs'
        have h2 := (hb' c hc'.symm hd'.symm)
        have hsub : (univ : Finset X) ⊆ {c, d, c', d'} := fun z _ => by
          simp only [mem_insert, mem_singleton]
          by_contra hz
          push Not at hz
          have h3 := hb z hz.1 hz.2.1
          have h4 := hb' z hz.2.2.1 hz.2.2.2
          exact h3.2 (h2.1.trans (h4.1.symm.trans h3.1))
        have := card_le_card hsub
        rw [card_univ, hX] at this
        have := card_le_four (a := c) (b := d) (c := c') (d := d')
        omega
      · exact step h' hs'
    · exact step h hs

section Count

variable {X : Type u} [Fintype X]

open Classical in
/-- The inner splits of `T`, each in the form with state `false` at `x₀`. -/
noncomputable def innerSplits (T : PhyloTree X) (x₀ : X) : Finset (Character X) :=
  {f | T.score f = 1 ∧ ¬ IsSingle f ∧ f x₀ = false}

theorem mem_innerSplits {T : PhyloTree X} {x₀ : X} {f : Character X} :
    f ∈ T.innerSplits x₀ ↔ T.score f = 1 ∧ ¬ IsSingle f ∧ f x₀ = false := by simp [innerSplits]

omit [Fintype X] in
theorem opp_ne [Nonempty X] (f : Character X) : opp f ≠ f := fun e => by
  have := congrFun e (Classical.arbitrary X); simp [opp] at this

open Classical in
/-- `2n` characters single out one leaf. -/
theorem card_isSingle (hX : 3 ≤ Fintype.card X) (T : PhyloTree X) :
    #{f : Character X | T.score f = 1 ∧ IsSingle f} = 2 * Fintype.card X := by
  classical
  let P : X × Bool → Character X := fun q z => if z = q.1 then !q.2 else q.2
  have other : ∀ a b : X, ∃ w, w ≠ a ∧ w ≠ b := fun a b => by
    by_contra hall
    push Not at hall
    have h1 := Finset.card_le_card (fun z _ => by
      by_cases h : z = a
      · simp [h]
      · simp [hall z h] : univ ⊆ ({a, b} : Finset X))
    have h2 := Finset.card_le_two (a := a) (b := b)
    rw [Finset.card_univ] at h1
    omega
  have hP : Function.Injective P := by
    rintro ⟨a, r⟩ ⟨b, s⟩ h
    obtain ⟨w, hwa, hwb⟩ := other a b
    have h1 := congrFun h w
    simp only [P, hwa, hwb, ite_false] at h1
    subst h1
    have h2 := congrFun h a
    simp only [P, ite_true] at h2
    by_cases hab : a = b
    · rw [hab]
    · simp [hab] at h2
  have he : (univ.filter fun f : Character X => T.score f = 1 ∧ IsSingle f) = univ.image P := by
    ext f
    simp only [mem_filter, mem_univ, true_and, mem_image, Prod.exists]
    constructor
    · rintro ⟨h1, y, hy⟩
      obtain ⟨w, hw, -⟩ := other y y
      refine ⟨y, f w, funext fun z => ?_⟩
      by_cases hz : z = y
      · subst hz
        have : f z ≠ f w := fun e => by
          have h0 : T.score f = 0 := score_eq_zero_iff.2 fun a b => by
            have : ∀ a, f a = f w := fun a => by
              by_cases ha : a = z
              · rw [ha, e]
              · exact hy a w ha hw
            rw [this a, this b]
          omega
        simp only [P, ite_true]
        revert this; generalize f z = r; generalize f w = s; revert r s; decide
      · simp only [P, hz, ite_false]; exact hy w z hw hz
    · rintro ⟨y, b, rfl⟩
      have hs : IsSingle (P (y, b)) := ⟨y, fun c d hc hd => by simp [P, hc, hd]⟩
      refine ⟨le_antisymm (T.score_le_one_of_isSingle hs) ?_, hs⟩
      rw [Nat.one_le_iff_ne_zero, Ne, score_eq_zero_iff]
      intro h
      obtain ⟨w, hw, -⟩ := other y y
      have := h y w
      simp [P, hw] at this
  rw [he, card_image_of_injective _ hP, card_univ, Fintype.card_prod, Fintype.card_bool, mul_comm]

theorem card_alignment_one (hX : 2 ≤ Fintype.card X) (T : PhyloTree X) : #(T.alignment 1) + 6 = 4 * Fintype.card X := by
  rw [T.card_alignment_eq_layer hX, layer]
  simp only [Nat.choose_one_right]
  omega

/-- **`T` has `n - 3` inner splits.** -/
theorem card_innerSplits (hX : 3 ≤ Fintype.card X) (T : PhyloTree X) (x₀ : X) :
    #(T.innerSplits x₀) + 3 = Fintype.card X := by
  classical
  have h1 := card_filter_add_card_filter_not (s := T.alignment 1) IsSingle
  have h2 := card_filter_add_card_filter_not (s := (T.alignment 1).filter (¬ IsSingle ·)) fun f => f x₀ = false
  have h3 : #((T.alignment 1).filter IsSingle) = 2 * Fintype.card X := by
    rw [← card_isSingle hX T]; congr 1; ext f; simp
  have h4 : ((T.alignment 1).filter (¬ IsSingle ·)).filter (fun f => f x₀ = false) = T.innerSplits x₀ := by
    ext f; simp [mem_innerSplits, and_assoc]
  have h5 : ((T.alignment 1).filter (¬ IsSingle ·)).filter (fun f => ¬ f x₀ = false) = (T.innerSplits x₀).image opp := by
    ext f
    simp only [mem_filter, mem_alignment, mem_image, mem_innerSplits]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨opp f, ⟨by rwa [score_opp], fun h => h2 (by simpa using h.opp), by simpa [opp] using h3⟩, opp_opp f⟩
    · rintro ⟨g, ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨⟨by rwa [score_opp], fun h => h2 (by simpa using h.opp)⟩, by simp [opp, h3]⟩
  have hinj : Function.Injective (opp : Character X → Character X) := fun f g h => by
    rw [← opp_opp f, h, opp_opp]
  have h6 := card_alignment_one (by omega) T
  rw [h4, h5, card_image_of_injective _ hinj] at h2
  omega

/-- **What a sample must contain.** `T` wins a sample from `A_1(T)` exactly if every inner split was drawn. -/
theorem winsSample_iff (hX : 4 ≤ Fintype.card X) (T : PhyloTree X) (x₀ : X) {m : ℕ} {x : Fin m → Character X}
    (hx : ∀ j, T.score (x j) = 1) : T.WinsSample x ↔ ∀ f ∈ T.innerSplits x₀, ∃ j, x j = f ∨ x j = opp f := by
  constructor
  · intro hw f hf
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2, -⟩ := mem_innerSplits.1 hf
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hX
    obtain ⟨S, hS, h3⟩ := exists_neighbour n T hn f h1.le h2
    refine (hw S hS).not_ge (sum_le_sum fun j _ => ?_)
    rw [hx j]
    exact h3 _ (hx j).le (hcon j).1 (hcon j).2
  · intro h T' hT
    have hle : ∀ j, T.score (x j) ≤ T'.score (x j) := fun j => by
      rw [hx j, Nat.one_le_iff_ne_zero, Ne, ← score_eq_zero_congr T, hx j]; exact one_ne_zero
    obtain ⟨f, h1, h2⟩ := exists_score_one_two_le (by omega) hT
    have h3 : ¬ IsSingle f := fun h => absurd (T'.score_le_one_of_isSingle h) (by omega)
    obtain ⟨j, hj⟩ : ∃ j, x j = f ∨ x j = opp f := by
      by_cases h4 : f x₀ = false
      · exact h f (mem_innerSplits.2 ⟨h1, h3, h4⟩)
      · obtain ⟨j, hj⟩ := h (opp f) (mem_innerSplits.2 ⟨by rwa [score_opp], fun h => h3 (by simpa using h.opp), by simpa [opp] using h4⟩)
        rw [opp_opp] at hj
        exact ⟨j, hj.symm⟩
    refine sum_lt_sum (fun j _ => hle j) ⟨j, mem_univ _, ?_⟩
    have : T'.score (x j) = T'.score f := by
      rcases hj with h | h <;> rw [h]
      exact score_opp _ _
    rw [hx j, this]; omega

/-- The number of samples from `A_1(T)` that contain none of the inner splits in `t`. -/
theorem card_avoid (T : PhyloTree X) (x₀ : X) (m : ℕ) {t : Finset (Character X)} (ht : t ⊆ T.innerSplits x₀)
    [DecidablePred fun x : Fin m → Character X => ∀ f ∈ t, ∀ j, x j ≠ f ∧ x j ≠ opp f] :
    #{x ∈ T.samples 1 m | ∀ f ∈ t, ∀ j, x j ≠ f ∧ x j ≠ opp f} = (#(T.alignment 1) - 2 * #t) ^ m := by
  classical
  have : Nonempty X := ⟨x₀⟩
  have hinj : Function.Injective (opp : Character X → Character X) := fun f g h => by
    rw [← opp_opp f, h, opp_opp]
  have h1 : ((T.samples 1 m).filter fun x => ∀ f ∈ t, ∀ j, x j ≠ f ∧ x j ≠ opp f) =
      Fintype.piFinset fun _ : Fin m => T.alignment 1 \ (t ∪ t.image opp) := by
    ext x
    simp only [mem_filter, samples, Fintype.mem_piFinset, mem_sdiff, mem_union, mem_image, not_or, not_exists, not_and]
    constructor
    · rintro ⟨h1, h2⟩ j
      exact ⟨h1 j, fun h => (h2 _ h j).1 rfl, fun f hf e => (h2 f hf j).2 e.symm⟩
    · intro h
      exact ⟨fun j => (h j).1, fun f hf j => ⟨fun e => (h j).2.1 (e ▸ hf), fun e => (h j).2.2 f hf e.symm⟩⟩
  have hd : Disjoint t (t.image opp) := by
    rw [disjoint_left]
    intro f hf hf'
    obtain ⟨g, hg, rfl⟩ := mem_image.1 hf'
    have h2 := (mem_innerSplits.1 (ht hf)).2.2
    have h3 := (mem_innerSplits.1 (ht hg)).2.2
    simp [opp, h3] at h2
  have hsub : t ∪ t.image opp ⊆ T.alignment 1 := by
    intro f hf
    rcases mem_union.1 hf with h | h
    · exact mem_alignment.2 (mem_innerSplits.1 (ht h)).1
    · obtain ⟨g, hg, rfl⟩ := mem_image.1 h
      rw [mem_alignment, score_opp]; exact (mem_innerSplits.1 (ht hg)).1
  rw [h1, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, card_sdiff_of_subset hsub, card_union_of_disjoint hd,
    card_image_of_injective _ hinj, two_mul]

/-- **Theorem 1.** Let `T` be a binary phylogenetic tree with `n ≥ 4` leaves. If `m` characters are drawn independently
and uniformly from `A_1(T)`, then `T` is the unique maximum parsimony tree of the sample with probability exactly
`∑ j ≤ n - 3, (-1) ^ j * C(n-3, j) * (1 - j / (2n-3)) ^ m`. -/
theorem winProb_one (hX : 4 ≤ Fintype.card X) (T : PhyloTree X) (m : ℕ) :
    T.winProb 1 m = ∑ j ∈ range (Fintype.card X - 3 + 1),
      (-1) ^ j * (Fintype.card X - 3).choose j * (1 - j / (2 * Fintype.card X - 3) : ℝ) ^ m := by
  classical
  obtain ⟨x₀⟩ : Nonempty X := Fintype.card_pos_iff.1 (by omega)
  set I := T.innerSplits x₀ with hI
  have hIc : #I = Fintype.card X - 3 := by
    have : #I + 3 = _ := card_innerSplits (by omega) T x₀
    omega
  have hA := card_alignment_one (by omega) T
  have hA' : (#(T.alignment 1) : ℝ) = 2 * (2 * Fintype.card X - 3) := by
    have : (#(T.alignment 1) : ℝ) + 6 = 4 * Fintype.card X := by exact_mod_cast hA
    linarith
  have hn : (4 : ℝ) ≤ Fintype.card X := by exact_mod_cast hX
  let S : Character X → Finset (Fin m → Character X) := fun f => univ.filter fun x => ∀ j, x j ≠ f ∧ x j ≠ opp f
  have h1 := inclusion_exclusion_sum_inf_compl I S fun x => if x ∈ T.samples 1 m then (1 : ℤ) else 0
  have hL : ∑ x ∈ I.inf fun i => (S i)ᶜ, (if x ∈ T.samples 1 m then (1 : ℤ) else 0) = #{x ∈ T.samples 1 m | T.WinsSample x} := by
    rw [sum_boole]
    congr 2
    ext x
    simp only [mem_filter, mem_inf, mem_compl, S, mem_univ, true_and, not_forall]
    rw [and_comm]
    refine and_congr_right fun hx => ?_
    rw [winsSample_iff hX T x₀ fun j => mem_alignment.1 (Fintype.mem_piFinset.1 hx j)]
    refine forall₂_congr fun f _ => exists_congr fun j => ?_
    tauto
  have hR : ∀ t ∈ I.powerset, ∑ x ∈ t.inf S, (if x ∈ T.samples 1 m then (1 : ℤ) else 0) =
      ((#(T.alignment 1) - 2 * #t : ℕ) : ℤ) ^ m := fun t ht => by
    rw [sum_boole]
    have h2 := card_avoid T x₀ m (mem_powerset.1 ht)
    have h3 : (univ.filter fun x => x ∈ t.inf S ∧ x ∈ T.samples 1 m) = (T.samples 1 m).filter fun x => ∀ f ∈ t, ∀ j, x j ≠ f ∧ x j ≠ opp f := by
      ext x; simp only [mem_filter, mem_inf, S, mem_univ, true_and]; exact and_comm
    have h4 : ((t.inf S).filter fun x => x ∈ T.samples 1 m) = univ.filter fun x => x ∈ t.inf S ∧ x ∈ T.samples 1 m := by
      ext x; simp
    rw [h4, h3, h2]; push_cast; rfl
  rw [hL, sum_congr rfl fun t ht => by rw [hR t ht]] at h1
  have h5 : (#{x ∈ T.samples 1 m | T.WinsSample x} : ℝ) =
      ∑ t ∈ I.powerset, (-1) ^ #t * ((#(T.alignment 1) - 2 * #t : ℕ) : ℝ) ^ m := by
    have := congrArg (Int.cast : ℤ → ℝ) h1
    push_cast at this
    simpa using this
  have h6 : (#(T.samples 1 m) : ℝ) = (#(T.alignment 1) : ℝ) ^ m := by
    rw [samples, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]; push_cast; rfl
  rw [winProb, h5, h6, sum_div, sum_powerset_apply_card fun j => (-1 : ℝ) ^ j * ((#(T.alignment 1) - 2 * j : ℕ) : ℝ) ^ m / (#(T.alignment 1) : ℝ) ^ m,
    hIc]
  refine sum_congr rfl fun j hj => ?_
  have hj : j ≤ Fintype.card X - 3 := by have := mem_range.1 hj; omega
  rw [nsmul_eq_mul, Nat.cast_sub (by omega), mul_div_assoc, ← div_pow, hA']
  push_cast
  have : (2 * (2 * (Fintype.card X : ℝ) - 3) - 2 * j) / (2 * (2 * Fintype.card X - 3)) = 1 - j / (2 * Fintype.card X - 3) := by
    have : (2 * (Fintype.card X : ℝ) - 3) ≠ 0 := by linarith
    field_simp
  rw [this]; ring

/-- Theorem 1, second part: `m ≥ (2n-3) ln ((n-3)/δ)` characters from `A_1(T)` suffice for probability `1 - δ`. -/
theorem one_sub_le_winProb_one (hX : 4 ≤ Fintype.card X) (T : PhyloTree X) {m : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hm : (2 * Fintype.card X - 3) * Real.log ((Fintype.card X - 3) / δ) ≤ m) : 1 - δ ≤ T.winProb 1 m := by
  classical
  obtain ⟨x₀⟩ : Nonempty X := Fintype.card_pos_iff.1 (by omega)
  have hn : (4 : ℝ) ≤ Fintype.card X := by exact_mod_cast hX
  have hN : (0 : ℝ) < 2 * Fintype.card X - 3 := by linarith
  have hIc : (#(T.innerSplits x₀) : ℝ) = Fintype.card X - 3 := by
    have : (#(T.innerSplits x₀) : ℝ) + 3 = Fintype.card X := by exact_mod_cast card_innerSplits (by omega) T x₀
    linarith
  have hA := card_alignment_one (by omega) T
  have hA' : (#(T.alignment 1) : ℝ) = 2 * (2 * Fintype.card X - 3) := by
    have : (#(T.alignment 1) : ℝ) + 6 = 4 * Fintype.card X := by exact_mod_cast hA
    linarith
  have h6 : (#(T.samples 1 m) : ℝ) = (#(T.alignment 1) : ℝ) ^ m := by
    rw [samples, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]; push_cast; rfl
  have hpos : (0 : ℝ) < #(T.samples 1 m) := by rw [h6, hA']; positivity
  have h1 : ((T.samples 1 m).filter fun x => ¬ T.WinsSample x) ⊆ (T.innerSplits x₀).biUnion fun f =>
      (T.samples 1 m).filter fun x => ∀ g ∈ ({f} : Finset (Character X)), ∀ j, x j ≠ g ∧ x j ≠ opp g := by
    intro x hx
    obtain ⟨hx, hw⟩ := mem_filter.1 hx
    rw [winsSample_iff hX T x₀ fun j => mem_alignment.1 (Fintype.mem_piFinset.1 hx j)] at hw
    push Not at hw
    obtain ⟨f, hf, h⟩ := hw
    exact mem_biUnion.2 ⟨f, hf, mem_filter.2 ⟨hx, fun g hg => by rw [mem_singleton.1 hg]; exact h⟩⟩
  have h2 : #((T.samples 1 m).filter fun x => ¬ T.WinsSample x) ≤ #(T.innerSplits x₀) * (#(T.alignment 1) - 2) ^ m := by
    refine (card_le_card h1).trans (card_biUnion_le_card_mul _ _ _ fun f hf => ?_)
    rw [card_avoid T x₀ m (singleton_subset_iff.2 hf), card_singleton, mul_one]
  have h3 : (#((T.samples 1 m).filter fun x => ¬ T.WinsSample x) : ℝ) ≤ δ * #(T.samples 1 m) := by
    have h4 : (#((T.samples 1 m).filter fun x => ¬ T.WinsSample x) : ℝ) ≤
        #(T.innerSplits x₀) * ((#(T.alignment 1) - 2 : ℕ) : ℝ) ^ m := by exact_mod_cast h2
    refine h4.trans ?_
    rw [Nat.cast_sub (by omega), hIc, h6, hA']
    have h7 : (2 * (2 * (Fintype.card X : ℝ) - 3) - (2 : ℕ)) ≤ 2 * (2 * Fintype.card X - 3) * Real.exp (-(1 / (2 * Fintype.card X - 3))) := by
      have h8 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(1 / (2 * (Fintype.card X : ℝ) - 3)))) (by linarith : (0 : ℝ) ≤ 2 * (2 * Fintype.card X - 3))
      refine le_trans (le_of_eq ?_) h8
      push_cast; field_simp; ring
    have h9 : ((Fintype.card X : ℝ) - 3) * Real.exp (-(1 / (2 * Fintype.card X - 3))) ^ m ≤ δ := by
      rw [← Real.exp_natCast_mul]
      have h10 : (m : ℝ) * -(1 / (2 * Fintype.card X - 3)) ≤ -Real.log ((Fintype.card X - 3) / δ) := by
        rw [mul_neg, neg_le_neg_iff, mul_one_div, le_div_iff₀ hN]; linarith
      refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h10) (by linarith)).trans (le_of_eq ?_)
      rw [Real.exp_neg, Real.exp_log (div_pos (by linarith) hδ), inv_div]
      have : (Fintype.card X : ℝ) - 3 ≠ 0 := by linarith
      field_simp
    calc ((Fintype.card X : ℝ) - 3) * (2 * (2 * Fintype.card X - 3) - (2 : ℕ)) ^ m
        ≤ (Fintype.card X - 3) * (2 * (2 * Fintype.card X - 3) * Real.exp (-(1 / (2 * Fintype.card X - 3)))) ^ m := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ h7 m) (by linarith)
          push_cast; linarith
      _ = (Fintype.card X - 3) * Real.exp (-(1 / (2 * Fintype.card X - 3))) ^ m * (2 * (2 * Fintype.card X - 3)) ^ m := by
          rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h9 (by positivity)
  have h4 : (#{x ∈ T.samples 1 m | T.WinsSample x} : ℝ) + #{x ∈ T.samples 1 m | ¬ T.WinsSample x} = #(T.samples 1 m) := by
    exact_mod_cast card_filter_add_card_filter_not _
  rw [winProb, le_div_iff₀ hpos]
  linarith

end Count

end PhyloTree

end Parsimony
