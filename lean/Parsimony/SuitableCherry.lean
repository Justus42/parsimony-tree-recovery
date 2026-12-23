module

public import Parsimony.Without
public import Parsimony.SampleOne
public import Parsimony.SmallBlocksExample

/-!
# There is always a suitable cherry

Theorem 1a (Satz 1a) of `gemeinsame-kirsche/BERICHT.md`, here for all pairs of trees that are not composed of at most six
common subtrees (the paper proof needs nine). Everything is said with characters of score at most 1, which are the
splits of a tree.

* `Survive T S i j`: every split of `T` is a split of `S`, up to the states of `i` and `j`. If `T` and `S` are the same
  without `i` and `j`, this holds.
* `composedOf_of_survive`: if this holds for every cherry of `T`, then `T` and `S` are the same or composed of six common subtrees.
* `composedOf_of_survive_or`: for 10 leaves, some cherries may instead lead to the exceptional pair of trees with 8 leaves.
-/

@[expose] public section

namespace Parsimony.PhyloTree

universe u

variable {X : Type u}

/-! ## Combining splits -/

section Cuts

variable [Fintype X] {S : PhyloTree X} {f g : Character X}

theorem exists_notMem_list (l : List X) (h : l.length < Fintype.card X) : ∃ z, z ∉ l := by
  classical
  by_contra hcon
  push Not at hcon
  have h1 : (Finset.univ : Finset X) ⊆ l.toFinset := fun z _ => List.mem_toFinset.2 (hcon z)
  have := (Finset.card_le_card h1).trans l.toFinset_card_le
  rw [Finset.card_univ] at this
  omega

omit [Fintype X] in
theorem score_not (T : PhyloTree X) (f : Character X) : T.score (fun z => !f z) = T.score f := T.score_opp f

theorem compat' (hf : S.score f ≤ 1) (hg : S.score g ≤ 1) (hX : 2 ≤ Fintype.card X) : ∃ a b, ∀ z, ¬ (f z = a ∧ g z = b) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hX
  exact S.compat n hn hf hg

/-- If three combinations of states occur, the fourth one does not. -/
theorem le_of_corners (hX : 2 ≤ Fintype.card X) (hf : S.score f ≤ 1) (hg : S.score g ≤ 1) {u v w : X}
    (hu : f u = true ∧ g u = true) (hv : f v = true ∧ g v = false) (hw : f w = false ∧ g w = false) {z : X} (hz : g z = true) :
    f z = true := by
  obtain ⟨a, b, h⟩ := compat' hf hg hX
  cases a <;> cases b
  · exact (h w hw).elim
  · by_contra hcon
    exact h z ⟨by simpa using hcon, hz⟩
  · exact (h v hv).elim
  · exact (h u hu).elim

theorem score_or_le (hX : 2 ≤ Fintype.card X) (hf : S.score f ≤ 1) (hg : S.score g ≤ 1) {u : X}
    (hu : f u = true) (hu' : g u = true) : S.score (fun z => f z || g z) ≤ 1 := by
  obtain ⟨a, b, h⟩ := compat' hf hg hX
  cases a <;> cases b
  · refine (score_eq_zero_iff.2 fun x y => ?_).le.trans zero_le_one
    have h1 := h x
    have h2 := h y
    revert h1 h2
    cases f x <;> cases g x <;> cases f y <;> cases g y <;> simp
  · convert hf using 2
    ext1 z
    have := h z
    revert this
    cases f z <;> cases g z <;> simp
  · convert hg using 2
    ext1 z
    have := h z
    revert this
    cases f z <;> cases g z <;> simp
  · exact (h u ⟨hu, hu'⟩).elim

theorem score_and_le (hX : 2 ≤ Fintype.card X) (hf : S.score f ≤ 1) (hg : S.score g ≤ 1) {u : X}
    (hu : f u = false) (hu' : g u = false) : S.score (fun z => f z && g z) ≤ 1 := by
  rw [← score_not] at hf hg ⊢
  have := score_or_le hX hf hg (u := u) (by simp [hu]) (by simp [hu'])
  simpa using this

/-- Two splits that agree with `f` except at `i`, `j` and except at `k`, `l`. -/
theorem score_le_of_two (hX : 2 ≤ Fintype.card X) {i j k l α : X} {g' : Character X} (hg : S.score g ≤ 1) (hg' : S.score g' ≤ 1)
    (h : ∀ z, z ≠ i → z ≠ j → g z = f z) (h' : ∀ z, z ≠ k → z ≠ l → g' z = f z) {c : Bool}
    (hi : f i = c) (hj : f j = c) (hk : f k = c) (hl : f l = c) (hα : f α = c)
    (hd : i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l) (hα' : α ≠ i ∧ α ≠ j ∧ α ≠ k ∧ α ≠ l) : S.score f ≤ 1 := by
  have h1 : g α = c := (h α hα'.1 hα'.2.1).trans hα
  have h2 : g' α = c := (h' α hα'.2.2.1 hα'.2.2.2).trans hα
  have key : ∀ z, (g z = f z ∧ g' z = f z) ∨ (f z = c ∧ (g z = c ∨ g' z = c)) := fun z => by
    by_cases h3 : z = i ∨ z = j
    · have h4 : z ≠ k ∧ z ≠ l := by rcases h3 with rfl | rfl; exacts [⟨hd.1, hd.2.1⟩, ⟨hd.2.2.1, hd.2.2.2⟩]
      have h5 : f z = c := by rcases h3 with rfl | rfl <;> assumption
      exact .inr ⟨h5, .inr ((h' z h4.1 h4.2).trans h5)⟩
    · push Not at h3
      by_cases h4 : z = k ∨ z = l
      · have h5 : f z = c := by rcases h4 with rfl | rfl <;> assumption
        exact .inr ⟨h5, .inl ((h z h3.1 h3.2).trans h5)⟩
      · push Not at h4
        exact .inl ⟨h z h3.1 h3.2, h' z h4.1 h4.2⟩
  cases c
  · convert score_and_le hX hg hg' h1 h2 using 2
    ext1 z
    rcases key z with ⟨h3, h4⟩ | ⟨h3, h4 | h4⟩ <;> simp [h3, h4]
  · convert score_or_le hX hg hg' h1 h2 using 2
    ext1 z
    rcases key z with ⟨h3, h4⟩ | ⟨h3, h4 | h4⟩ <;> simp [h3, h4]

end Cuts

/-! ## Cherries inside one side of a split -/

theorem pair_apply {x y z : X} : pair x y z = true ↔ z = x ∨ z = y := by simp [pair]

theorem pair_eq_false {x y z : X} : pair x y z = false ↔ z ≠ x ∧ z ≠ y := by simp [pair]

theorem IsCherry.score_pair_le {T : PhyloTree X} {x y : X} {p : T.V} (h : T.IsCherry x y p) : T.score (pair x y) ≤ 1 := by
  rw [← score_contract h (by simp [pair])]
  refine score_single_le ⟨x, h.ne⟩ fun a b ha hb => ?_
  have h1 : a.1 ≠ x := fun e => ha (Subtype.ext e)
  have h2 : b.1 ≠ x := fun e => hb (Subtype.ext e)
  rw [pair_eq_false.2 ⟨h1, a.2⟩, pair_eq_false.2 ⟨h2, b.2⟩]

/-- A side of a split with two leaves contains a cherry. -/
theorem exists_isCherry_true (n : ℕ) : ∀ {X : Type u} [Fintype X] (T : PhyloTree X), Fintype.card X = n + 3 →
    ∀ {f : Character X}, T.score f ≤ 1 → ∀ {a b c : X}, a ≠ b → f a = true → f b = true → f c = false →
      ∃ x y p, T.IsCherry x y p ∧ f x = true ∧ f y = true := by
  classical
  induction n with
  | zero =>
    intro X _ T hX f _ a b c hab ha hb _
    obtain ⟨p, hp⟩ := exists_isCherry_of_card_eq_three (T := T) hX hab
    exact ⟨a, b, p, hp, ha, hb⟩
  | succ n ih =>
    intro X _ T hX f hf a b c hab ha hb hc
    obtain ⟨x, y, p, h⟩ := T.exists_isCherry (by omega)
    -- the cherry is split
    have split : ∀ {x y : X} {p : T.V}, T.IsCherry x y p → f x = false → f y = true →
        ∃ x y p, T.IsCherry x y p ∧ f x = true ∧ f y = true := by
      intro x y p h hx hy
      obtain ⟨e, hex, hey, he⟩ : ∃ e, e ≠ x ∧ e ≠ y ∧ f e = true := by
        by_cases hay : a = y
        · exact ⟨b, fun e => by rw [e, hx] at hb; simp at hb, fun e => hab (hay.trans e.symm), hb⟩
        · exact ⟨a, fun e => by rw [e, hx] at ha; simp at ha, hay, ha⟩
      have hall : ∀ z, z ≠ x → f z = true := fun z hz => by
        by_cases hzy : z = y
        · rw [hzy, hy]
        · rw [h.eq_of_ne hf (by simp [hx, hy]) hz hzy hex hey, he]
      obtain ⟨u, v, q, hq, hu, hv⟩ := T.exists_isCherry_ne (n + 1) hX x
      exact ⟨u, v, q, hq, hall u hu, hall v hv⟩
    cases hx : f x <;> cases hy : f y
    · have hcard := card_ne_add_one y
      have hne : ∀ {a}, f a = true → a ≠ y := fun ha e => by rw [e, hy] at ha; simp at ha
      obtain ⟨u, v, q, hq, hu, hv⟩ := ih (contract h) (by omega) (f := fun z => f z.1) (by rwa [score_contract h (hx.trans hy.symm)])
        (a := ⟨a, hne ha⟩) (b := ⟨b, hne hb⟩) (c := ⟨x, h.ne⟩) (fun e => hab (congrArg Subtype.val e)) ha hb hx
      have hne' : ∀ {a}, f a = true → a ≠ x := fun ha e => by rw [e, hx] at ha; simp at ha
      exact ⟨u, v, q.1, h.of_contract hq (hne' hu) (hne' hv), hu, hv⟩
    · exact split h hx hy
    · exact split h.symm hy hx
    · exact ⟨x, y, p, h, hx, hy⟩

open Classical in
/-- **The next leaf.** Let the split `d` be smaller than the split `f`. Next to `d` there is a single leaf, or a cherry. -/
theorem exists_next (n : ℕ) : ∀ {X : Type u} [Fintype X] (T : PhyloTree X), Fintype.card X = n + 3 →
    ∀ {f d : Character X}, T.score f ≤ 1 → T.score d ≤ 1 → (∀ z, d z = true → f z = true) →
      ∀ {a b c : X}, f a = true → d a = false → d b = true → f c = false →
      (∃ x y p, T.IsCherry x y p ∧ (f x = true ∧ d x = false) ∧ (f y = true ∧ d y = false)) ∨
        ∃ x, (f x = true ∧ d x = false) ∧ T.score (fun z => d z || decide (z = x)) ≤ 1 := by
  induction n with
  | zero =>
    intro X _ T hX f d _ _ hdf a b c ha hda hb hc
    have hbc : b ≠ c := fun e => by rw [← e, hdf b hb] at hc; simp at hc
    have hac : a ≠ c := fun e => by rw [← e, ha] at hc; simp at hc
    have hab : a ≠ b := fun e => by rw [← e, hda] at hb; simp at hb
    refine .inr ⟨a, ⟨ha, hda⟩, score_single_le c fun y z hy hz => ?_⟩
    have hall : ∀ z, z ≠ c → (d z || decide (z = a)) = true := fun z hz => by
      by_contra hcon
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hcon
      have hzb : z ≠ b := fun e => hcon.1 (e ▸ hb)
      have h4 : ({a, b, c, z} : Finset X).card = 4 := by
        rw [Finset.card_eq_succ]
        refine ⟨a, {b, c, z}, by simp [hab, hac, Ne.symm hcon.2], rfl, Finset.card_eq_three.2 ⟨b, c, z, hbc, hzb.symm, hz.symm, rfl⟩⟩
      have := Finset.card_le_univ ({a, b, c, z} : Finset X)
      omega
    rw [hall y hy, hall z hz]
  | succ n ih =>
    intro X _ T hX f d hf hd hdf a b c ha hda hb hc
    obtain ⟨x, y, p, h⟩ := T.exists_isCherry (by omega)
    have hcard := card_ne_add_one y
    -- `d` separates the leaves of the cherry
    have case₁ : ∀ {x y : X} {p : T.V}, T.IsCherry x y p → d x = true → d y = false →
        (∃ x y p, T.IsCherry x y p ∧ (f x = true ∧ d x = false) ∧ (f y = true ∧ d y = false)) ∨
        ∃ x, (f x = true ∧ d x = false) ∧ T.score (fun z => d z || decide (z = x)) ≤ 1 := by
      intro x y p h hx hy
      have hco : ∀ {u v}, u ≠ x → u ≠ y → v ≠ x → v ≠ y → d u = d v := fun h1 h2 h3 h4 =>
        h.eq_of_ne hd (by simp [hx, hy]) h1 h2 h3 h4
      by_cases hother : ∃ u, u ≠ x ∧ u ≠ y ∧ d u = true
      · obtain ⟨u, h1, h2, h3⟩ := hother
        have h4 : ∀ z, z ≠ y → d z = true := fun z hz => by
          by_cases hzx : z = x
          · rw [hzx, hx]
          · rw [hco hzx hz h1 h2, h3]
        have hay : a = y := by by_contra e; rw [h4 a e] at hda; simp at hda
        have hcy : c = y := by by_contra e; rw [hdf c (h4 c e)] at hc; simp at hc
        rw [hay, ← hcy, hc] at ha
        simp at ha
      · push Not at hother
        cases hfy : f y
        · have hax : a ≠ x := fun e => by rw [e, hx] at hda; simp at hda
          have hay : a ≠ y := fun e => by rw [e, hfy] at ha; simp at ha
          have hall : ∀ z, z ≠ x → z ≠ y → f z = true := fun z h1 h2 => by
            rw [h.eq_of_ne hf (by simp [hdf x hx, hfy]) h1 h2 hax hay, ha]
          obtain ⟨u, v, q, hq, hu, hv⟩ := T.exists_isCherry_ne (n + 1) hX x
          -- the other cherry does not contain `y`
          have hyy : ∀ {u v : X} {q : T.V}, T.IsCherry u v q → u ≠ x → v ≠ x → u ≠ y := by
            rintro u v q hq hu hv rfl
            obtain ⟨w, hw⟩ := exists_notMem_list [x, u, v] (by simp; omega)
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
            have := h.eq_of_ne hq.score_pair_le (by
              rw [pair_eq_false.2 ⟨h.ne, hv.symm⟩, pair_apply.2 (.inl rfl)]; simp) hv hq.ne.symm hw.1 hw.2.1
            rw [pair_apply.2 (.inr rfl), pair_eq_false.2 ⟨hw.2.1, hw.2.2⟩] at this
            simp at this
          have hu' := hyy hq hu hv
          have hv' := hyy hq.symm hv hu
          exact .inl ⟨u, v, q, hq, ⟨hall u hu hu', by simpa using hother u hu hu'⟩, hall v hv hv', by simpa using hother v hv hv'⟩
        · refine .inr ⟨y, ⟨hfy, hy⟩, ?_⟩
          convert h.score_pair_le using 2
          ext1 z
          by_cases h1 : z = x
          · simp [pair, h1, hx]
          · by_cases h2 : z = y
            · simp [pair, h2]
            · have := hother z h1 h2
              simp [pair, h1, h2, this]
    -- `f` separates the leaves of the cherry
    have case₂ : ∀ {x y : X} {p : T.V}, T.IsCherry x y p → d x = false → d y = false → f x = true → f y = false →
        (∃ x y p, T.IsCherry x y p ∧ (f x = true ∧ d x = false) ∧ (f y = true ∧ d y = false)) ∨
        ∃ x, (f x = true ∧ d x = false) ∧ T.score (fun z => d z || decide (z = x)) ≤ 1 := by
      intro x y p h hdx hdy hfx hfy
      have hbx : b ≠ x := fun e => by rw [e, hdx] at hb; simp at hb
      have hby : b ≠ y := fun e => by rw [e, hdy] at hb; simp at hb
      have hall : ∀ z, z ≠ x → z ≠ y → f z = true := fun z h1 h2 => by
        rw [h.eq_of_ne hf (by simp [hfx, hfy]) h1 h2 hbx hby, hdf b hb]
      by_cases hother : ∃ u, u ≠ x ∧ u ≠ y ∧ d u = false
      · obtain ⟨u, h1, h2, h3⟩ := hother
        have hcard := card_ne_add_one y
        let f' : Character {z : X // z ≠ y} := fun z => decide (z.1 ≠ x)
        rcases ih (contract h) (by omega) (f := f') (d := fun z => d z.1)
          (score_single_le ⟨x, h.ne⟩ fun a b ha hb => by
            have h1 : a.1 ≠ x := fun e => ha (Subtype.ext e)
            have h2 : b.1 ≠ x := fun e => hb (Subtype.ext e)
            simp [f', h1, h2]) (by rwa [score_contract h (hdx.trans hdy.symm)])
          (fun z hz => by
            have : z.1 ≠ x := fun e => by rw [e, hdx] at hz; simp at hz
            simpa [f'] using this)
          (a := ⟨u, h2⟩) (b := ⟨b, hby⟩) (c := ⟨x, h.ne⟩) (by simpa [f'] using h1) h3 hb (by simp [f']) with
          ⟨u, v, q, hq, ⟨h4, h5⟩, h6, h7⟩ | ⟨u, ⟨h4, h5⟩, h6⟩
        · have h4 : u.1 ≠ x := by simpa [f'] using h4
          have h6 : v.1 ≠ x := by simpa [f'] using h6
          exact .inl ⟨u, v, q.1, h.of_contract hq h4 h6, ⟨hall _ h4 u.2, h5⟩, hall _ h6 v.2, h7⟩
        · have h4 : u.1 ≠ x := by simpa [f'] using h4
          refine .inr ⟨u, ⟨hall _ h4 u.2, h5⟩, ?_⟩
          rw [← score_contract h (by simp [hdx, hdy, Ne.symm h4, u.2.symm])]
          convert h6 using 2
          ext1 z
          simp [Subtype.ext_iff]
      · push Not at hother
        refine .inr ⟨x, ⟨hfx, hdx⟩, score_single_le y fun u v hu hv => ?_⟩
        have : ∀ z, z ≠ y → (d z || decide (z = x)) = true := fun z hz => by
          by_cases hzx : z = x
          · simp [hzx]
          · simpa [hzx] using hother z hzx hz
        rw [this u hu, this v hv]
    by_cases hdxy : d x = d y
    · by_cases hfxy : f x = f y
      · by_cases hnew : f x = true ∧ d x = false
        · exact .inl ⟨x, y, p, h, hnew, hfxy ▸ hnew.1, hdxy ▸ hnew.2⟩
        · have move : ∀ (P : Bool → Bool → Prop) (a : X), P (f a) (d a) → ∃ a' : {z : X // z ≠ y}, P (f a'.1) (d a'.1) := by
            intro P a ha
            by_cases hay : a = y
            · exact ⟨⟨x, h.ne⟩, by rw [hfxy, hdxy, ← hay]; exact ha⟩
            · exact ⟨⟨a, hay⟩, ha⟩
          obtain ⟨a', ha'⟩ := move (fun s t => s = true ∧ t = false) a ⟨ha, hda⟩
          obtain ⟨b', hb'⟩ := move (fun _ t => t = true) b hb
          obtain ⟨c', hc'⟩ := move (fun s _ => s = false) c hc
          rcases ih (contract h) (by omega) (f := fun z => f z.1) (d := fun z => d z.1) (by rwa [score_contract h hfxy])
            (by rwa [score_contract h hdxy]) (fun z hz => hdf _ hz) ha'.1 ha'.2 hb' hc' with
            ⟨u, v, q, hq, h4, h5⟩ | ⟨u, h4, h6⟩
          · exact .inl ⟨u, v, q.1, h.of_contract hq (fun e => hnew (e ▸ h4)) (fun e => hnew (e ▸ h5)), h4, h5⟩
          · have h7 : u.1 ≠ x := fun e => hnew (e ▸ h4)
            refine .inr ⟨u, h4, ?_⟩
            rw [← score_contract h (by simp [hdxy, Ne.symm h7, u.2.symm])]
            convert h6 using 2
            ext1 z
            simp [Subtype.ext_iff]
      · cases hdx : d x
        · have hdy : d y = false := hdxy ▸ hdx
          cases hfx : f x
          · exact case₂ h.symm hdy hdx (by simpa [hfx] using hfxy) hfx
          · exact case₂ h hdx hdy hfx (by simpa [hfx] using hfxy)
        · exact (hfxy ((hdf x hdx).trans (hdf y (hdxy ▸ hdx)).symm)).elim
    · cases hdx : d x
      · exact case₁ h.symm (by simpa [hdx] using hdxy) hdx
      · exact case₁ h hdx (by simpa [hdx] using hdxy)

/-! ## Common cherries as common subtrees -/

variable [Fintype X] {T S : PhyloTree X}

/-- `m` disjoint common cherries, and at most `m + 6` leaves: the trees are composed of at most six common subtrees. -/
theorem composedOf_of_cherries {m : ℕ} (a b : Fin m → X) (hb : Function.Injective b) (ha : Function.Injective a)
    (hab : ∀ s t, a s ≠ b t) (h : ∀ t, (∃ p, T.IsCherry (a t) (b t) p) ∧ ∃ p, S.IsCherry (a t) (b t) p)
    (hX : 2 ≤ Fintype.card X) (hm : Fintype.card X ≤ m + 6) : T.ComposedOf S 6 := by
  classical
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.1 hX
  let D : Finset X := Finset.univ.image b
  have hD : ∀ z, z ∈ D ↔ ∃ t, b t = z := fun z => by simp [D]
  let r : X → {z // z ∉ D} := fun z => if h : ∃ t, b t = z then
    ⟨a h.choose, fun e => let ⟨t, ht⟩ := (hD _).1 e; hab _ _ ht.symm⟩ else ⟨z, fun e => h ((hD _).1 e)⟩
  have hr : ∀ t, (r (b t)).1 = a t := fun t => by
    have h : ∃ t', b t' = b t := ⟨t, rfl⟩
    simp only [r, dite_eq_left h]
    exact congrArg a (hb h.choose_spec)
  have hr' : ∀ z, (∀ t, b t ≠ z) → (r z).1 = z := fun z hz => by
    simp only [r, dite_eq_right (not_exists.2 hz)]
  have hcard : Fintype.card {z // z ∉ D} ≤ Fintype.card (Fin 6) := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_image_of_injective _ hb, Finset.card_univ, Fintype.card_fin,
      Fintype.card_fin]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  have key : ∀ x y, e (r y) = e (r x) ↔ (r y).1 = (r x).1 := fun x y => by rw [e.injective.eq_iff, Subtype.ext_iff]
  have hpair : ∀ t x, (r x).1 = a t ↔ x = a t ∨ x = b t := fun t x => by
    by_cases hx : ∃ t', b t' = x
    · obtain ⟨t', rfl⟩ := hx
      rw [hr, ha.eq_iff, hb.eq_iff]
      exact ⟨.inr, fun h => h.resolve_left fun e => hab _ _ e.symm⟩
    · push Not at hx
      rw [hr' x hx]
      exact ⟨.inl, fun h => h.resolve_right fun e => hx t e.symm⟩
  refine ⟨fun x => e (r x), fun x => ?_⟩
  by_cases hx : ∃ t, x = a t ∨ x = b t
  · obtain ⟨t, ht⟩ := hx
    obtain ⟨⟨p, hp⟩, p', hp'⟩ := h t
    convert commonSubtree_pair hp hp' using 1
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [key, (hpair t x).2 ht, hpair]
  · push Not at hx
    convert commonSubtree_singleton T S x using 1
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    rw [key, hr' x fun t e => (hx t).2 e.symm]
    by_cases hy : ∃ t, b t = y
    · obtain ⟨t, rfl⟩ := hy
      rw [hr]
      exact ⟨fun e => ((hx t).1 e.symm).elim, fun e => ((hx t).2 e.symm).elim⟩
    · push Not at hy
      rw [hr' y hy]

/-! ## The case that every cherry fails -/

/-- Every split of `T` is a split of `S`, up to the states of `i` and `j`. -/
def Survive (T S : PhyloTree X) (i j : X) : Prop :=
  ∀ f : Character X, T.score f ≤ 1 → ∃ g : Character X, S.score g ≤ 1 ∧ ∀ z, z ≠ i → z ≠ j → g z = f z

/-- If all other leaves have the state `true`, the score is at most 1. So a split with a higher score has two leaves on
each side. -/
theorem exists_two (hX : 2 ≤ Fintype.card X) {f : Character X} (h : 2 ≤ S.score f) (s : Bool) :
    ∃ a b, a ≠ b ∧ f a = s ∧ f b = s := by
  have : Nonempty X := Fintype.card_pos_iff.1 (by omega)
  by_contra hcon
  push Not at hcon
  have : ∃ x, ∀ y, y ≠ x → f y = !s := by
    by_cases hx : ∃ x, f x = s
    · obtain ⟨x, hx⟩ := hx
      exact ⟨x, fun y hy => by have := hcon x y hy.symm hx; revert this; cases f y <;> cases s <;> simp⟩
    · push Not at hx
      exact ⟨Classical.arbitrary X, fun y _ => by have := hx y; revert this; cases f y <;> cases s <;> simp⟩
  obtain ⟨x, hx⟩ := this
  have := S.score_single_le x (f := f) fun y z hy hz => (hx y hy).trans (hx z hz).symm
  omega

theorem Survive.score_le (hX : 2 ≤ Fintype.card X) {f : Character X} (hf : T.score f ≤ 1) {i j k l α : X} (h : T.Survive S i j)
    (h' : T.Survive S k l) {c : Bool} (hi : f i = c) (hj : f j = c) (hk : f k = c) (hl : f l = c) (hα : f α = c)
    (hd : i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l) (hα' : α ≠ i ∧ α ≠ j ∧ α ≠ k ∧ α ≠ l) : S.score f ≤ 1 := by
  obtain ⟨g, hg, h1⟩ := h f hf
  obtain ⟨g', hg', h2⟩ := h' f hf
  exact score_le_of_two hX hg hg' h1 h2 hi hj hk hl hα hd hα'

omit [Fintype X] in
theorem ne_of_state {f : Character X} {x y : X} (hx : f x = true) (hy : f y = false) : x ≠ y := fun e => by
  rw [e, hy] at hx; simp at hx

/-- The split `f` without the cherry `i`, `j` and the smaller split `d` without the cherry `k`, `l` give `f`. -/
theorem Survive.score_le_of_smaller (hX : 2 ≤ Fintype.card X) {f d : Character X} (hf : T.score f ≤ 1) (hd : T.score d ≤ 1)
    {i j k l x y w : X} (h : T.Survive S i j) (h' : T.Survive S k l) (hi : f i = true ∧ d i = true) (hj : f j = true ∧ d j = true)
    (hk : f k = false) (hl : f l = false) (hx : (x ≠ i ∧ x ≠ j) ∧ f x = true ∧ d x = true) (hy : f y = true ∧ d y = false)
    (hw : (w ≠ k ∧ w ≠ l) ∧ f w = false ∧ d w = false) : S.score f ≤ 1 := by
  obtain ⟨g, hg, h1⟩ := h f hf
  obtain ⟨g', hg', h2⟩ := h' d hd
  have hg'' : ∀ z, f z = true → g' z = d z := fun z hz => h2 z (ne_of_state hz hk) (ne_of_state hz hl)
  have key := @le_of_corners X _ S g g' hX hg hg' x y w
    ⟨(h1 x hx.1.1 hx.1.2).trans hx.2.1, (hg'' x hx.2.1).trans hx.2.2⟩
    ⟨(h1 y (ne_of_state hi.2 hy.2).symm (ne_of_state hj.2 hy.2).symm).trans hy.1, (hg'' y hy.1).trans hy.2⟩
    ⟨(h1 w (ne_of_state hi.1 hw.2.1).symm (ne_of_state hj.1 hw.2.1).symm).trans hw.2.1, (h2 w hw.1.1 hw.1.2).trans hw.2.2⟩
  convert hg using 2
  ext1 z
  by_cases hzi : z = i
  · rw [hzi, hi.1, key ((hg'' i hi.1).trans hi.2)]
  by_cases hzj : z = j
  · rw [hzj, hj.1, key ((hg'' j hj.1).trans hj.2)]
  exact (h1 z hzi hzj).symm

open Classical in
/-- What one side of a split of `T` that is not a split of `S` looks like, if every cherry of `T` fails. -/
theorem side_of_survive (hX : 7 ≤ Fintype.card X) (H : ∀ i j p, T.IsCherry i j p → T.Survive S i j) {f : Character X}
    (hf : T.score f ≤ 1) (hS : 2 ≤ S.score f) {i j k l : X} {p q : T.V} (hij : T.IsCherry i j p) (hkl : T.IsCherry k l q)
    (hi : f i = true) (hj : f j = true) (hk : f k = false) (hl : f l = false) :
    (∃ x, ∀ z, f z = true → z = i ∨ z = j ∨ z = x) ∨
      ∃ u v r, T.IsCherry u v r ∧ (f u = true ∧ f v = true) ∧ (i ≠ u ∧ i ≠ v ∧ j ≠ u ∧ j ≠ v) ∧
        ∀ z, f z = true → z = i ∨ z = j ∨ z = u ∨ z = v := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ Fintype.card X by omega)
  have hX2 : 2 ≤ Fintype.card X := by omega
  have h1 := H _ _ _ hij
  have h2 := H _ _ _ hkl
  by_cases h0 : ∃ a, f a = true ∧ a ≠ i ∧ a ≠ j
  swap
  · push Not at h0
    exact .inl ⟨i, fun z hz => by by_cases e : z = i; exacts [.inl e, .inr (.inl (h0 z hz e))]⟩
  obtain ⟨a, ha, hai, haj⟩ := h0
  have hpf : ∀ z, pair i j z = true → f z = true := fun z hz => by
    rcases pair_apply.1 hz with rfl | rfl <;> assumption
  -- a second cherry on this side
  have second : ∀ {u v r}, T.IsCherry u v r → f u = true → f v = true → (i ≠ u ∧ i ≠ v ∧ j ≠ u ∧ j ≠ v) →
      ∀ z, f z = true → z = i ∨ z = j ∨ z = u ∨ z = v := by
    intro u v r huv hu hv hd z hz
    by_contra hcon
    push Not at hcon
    have := h1.score_le hX2 hf (H _ _ _ huv) hi hj hu hv hz hd hcon
    omega
  rcases exists_next n T hn hf hij.score_pair_le hpf ha (pair_eq_false.2 ⟨hai, haj⟩) (b := i) (pair_apply.2 (.inl rfl)) hk with
    ⟨u, v, r, huv, ⟨hu, hu'⟩, hv, hv'⟩ | ⟨x, ⟨hx, hx'⟩, hd⟩
  · have h3 := pair_eq_false.1 hu'
    have h4 := pair_eq_false.1 hv'
    have h5 : i ≠ u ∧ i ≠ v ∧ j ≠ u ∧ j ≠ v := ⟨h3.1.symm, h4.1.symm, h3.2.symm, h4.2.symm⟩
    exact .inr ⟨u, v, r, huv, ⟨hu, hv⟩, h5, second huv hu hv h5⟩
  by_cases h3 : ∃ y, f y = true ∧ y ≠ i ∧ y ≠ j ∧ y ≠ x
  swap
  · push Not at h3
    refine .inl ⟨x, fun z hz => ?_⟩
    by_cases e : z = i
    · exact .inl e
    by_cases e' : z = j
    exacts [.inr (.inl e'), .inr (.inr (h3 z hz e e'))]
  obtain ⟨y, hy, hyi, hyj, hyx⟩ := h3
  exfalso
  have hx'' := pair_eq_false.1 hx'
  set d : Character X := fun z => pair i j z || decide (z = x) with hddef
  have hdt : ∀ z, d z = true ↔ z = i ∨ z = j ∨ z = x := fun z => by simp [hddef, pair, or_assoc]
  have hdf : ∀ z, d z = false ↔ z ≠ i ∧ z ≠ j ∧ z ≠ x := fun z => by simp [hddef, pair, and_assoc]
  have hdle : ∀ z, d z = true → f z = true := fun z hz => by
    rcases (hdt z).1 hz with rfl | rfl | rfl <;> assumption
  by_cases h4 : ∃ w, f w = false ∧ w ≠ k ∧ w ≠ l
  · obtain ⟨w, hw, hw'⟩ := h4
    have := h1.score_le_of_smaller hX2 hf hd h2 ⟨hi, (hdt i).2 (.inl rfl)⟩ ⟨hj, (hdt j).2 (.inr (.inl rfl))⟩ hk hl
      ⟨hx'', hx, (hdt x).2 (.inr (.inr rfl))⟩ ⟨hy, (hdf y).2 ⟨hyi, hyj, hyx⟩⟩
      ⟨hw', hw, by by_contra e; exact ne_of_state (hdle w (by simpa using e)) hw rfl⟩
    omega
  push Not at h4
  rcases exists_next n T hn hf hd hdle hy ((hdf y).2 ⟨hyi, hyj, hyx⟩) (b := i) ((hdt i).2 (.inl rfl)) hk with
    ⟨u, v, r, huv, ⟨hu, hu'⟩, hv, hv'⟩ | ⟨x', ⟨hx₁, hx₂⟩, hd'⟩
  · have h5 := (hdf u).1 hu'
    have h6 := (hdf v).1 hv'
    rcases second huv hu hv ⟨h5.1.symm, h6.1.symm, h5.2.1.symm, h6.2.1.symm⟩ x hx with e | e | e | e
    exacts [hx''.1 e, hx''.2 e, h5.2.2 e.symm, h6.2.2 e.symm]
  · set d' : Character X := fun z => d z || decide (z = x') with hd'def
    have hd't : ∀ z, d' z = true ↔ d z = true ∨ z = x' := fun z => by simp [hd'def]
    have hd'f : ∀ z, d' z = false ↔ d z = false ∧ z ≠ x' := fun z => by simp [hd'def]
    have hd'le : ∀ z, d' z = true → f z = true := fun z hz => by
      rcases (hd't z).1 hz with h | rfl
      exacts [hdle z h, hx₁]
    obtain ⟨w, hw⟩ := exists_notMem_list [i, j, x, x', k, l] (by simp; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
    obtain ⟨hw1, hw2, hw3, hw4, hw5, hw6⟩ := hw
    have hdw : d w = false := (hdf w).2 ⟨hw1, hw2, hw3⟩
    have hfw : f w = true := by
      by_contra e
      exact hw6 (h4 w (by simpa using e) hw5)
    have hfalse : ∀ {z}, f z = false → d' z = false := fun {z} hz => by
      by_contra e; exact ne_of_state (hd'le z (by simpa using e)) hz rfl
    have hdi : d i = true := (hdt i).2 (.inl rfl)
    have hdj : d j = true := (hdt j).2 (.inr (.inl rfl))
    have hdx : d x = true := (hdt x).2 (.inr (.inr rfl))
    have h5 := h1.score_le_of_smaller (f := d') (d := d) hX2 hd' hd h2 ⟨(hd't i).2 (.inl hdi), hdi⟩ ⟨(hd't j).2 (.inl hdj), hdj⟩
      (hfalse hk) (hfalse hl) ⟨hx'', (hd't x).2 (.inl hdx), hdx⟩ ⟨(hd't x').2 (.inr rfl), hx₂⟩
      ⟨⟨hw5, hw6⟩, (hd'f w).2 ⟨hdw, hw4⟩, hdw⟩
    obtain ⟨g, hg, h6⟩ := h1 f hf
    have h7 := score_or_le hX2 hg h5 (u := x) ((h6 x hx''.1 hx''.2).trans hx) ((hd't x).2 (.inl hdx))
    have : S.score f ≤ 1 := by
      convert h7 using 2
      ext1 z
      by_cases hzi : z = i
      · rw [hzi, hi, (hd't i).2 (.inl hdi)]; simp
      by_cases hzj : z = j
      · rw [hzj, hj, (hd't j).2 (.inl hdj)]; simp
      rw [h6 z hzi hzj]
      cases hz : f z
      · simp [hfalse hz]
      · simp
    omega

/-- A cherry of `T` is a cherry of `S`, if two other cherries fail. -/
theorem IsCherry.of_survive (hX : 7 ≤ Fintype.card X) {i j k l u v : X} {p : T.V} (h : T.IsCherry i j p) (h1 : T.Survive S k l)
    (h2 : T.Survive S u v) (hd : k ≠ u ∧ k ≠ v ∧ l ≠ u ∧ l ≠ v) (hk : k ≠ i ∧ k ≠ j) (hl : l ≠ i ∧ l ≠ j) (hu : u ≠ i ∧ u ≠ j)
    (hv : v ≠ i ∧ v ≠ j) : ∃ p', S.IsCherry i j p' := by
  obtain ⟨w, hw⟩ := exists_notMem_list [i, j, k, l, u, v] (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
  obtain ⟨hw1, hw2, hw3⟩ := hw
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ Fintype.card X by omega)
  exact exists_isCherry_of_score_pair n S hn h.ne (h1.score_le (by omega) h.score_pair_le h2 (pair_eq_false.2 hk)
    (pair_eq_false.2 hl) (pair_eq_false.2 hu) (pair_eq_false.2 hv) (pair_eq_false.2 ⟨hw1, hw2⟩) hd hw3)

theorem card_le_of_list (l : List X) (h : ∀ z, z ∈ l) : Fintype.card X ≤ l.length := by
  by_contra hcon
  obtain ⟨z, hz⟩ := exists_notMem_list l (by omega)
  exact hz (h z)

/-- **If every cherry fails**, two different trees with at least 7 leaves are composed of at most six common subtrees. -/
theorem composedOf_of_survive (hX : 7 ≤ Fintype.card X) (hne : ¬ T.Same S)
    (H : ∀ i j p, T.IsCherry i j p → T.Survive S i j) : T.ComposedOf S 6 := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ Fintype.card X by omega)
  obtain ⟨f, hf, hS⟩ := exists_score_one_two_le (by omega) hne
  have hf := hf.le
  obtain ⟨a, b, hab, ha, hb⟩ := exists_two (by omega) hS true
  obtain ⟨c, d, hcd, hc, hd⟩ := exists_two (by omega) hS false
  obtain ⟨i, j, p, hij, hi, hj⟩ := exists_isCherry_true n T hn hf hab ha hb hc
  have hf' : T.score (fun z => !f z) ≤ 1 := by rwa [score_not]
  have hS' : 2 ≤ S.score fun z => !f z := by rwa [score_not]
  obtain ⟨k, l, q, hkl, hk, hl⟩ := exists_isCherry_true n T hn hf' hcd (by simp [hc]) (by simp [hd]) (c := a) (by simp [ha])
  have h1 := side_of_survive hX H hf hS hij hkl hi hj (by simpa using hk) (by simpa using hl)
  have h2 := side_of_survive hX H hf' hS' hkl hij hk hl (by simp [hi]) (by simp [hj])
  have hk : f k = false := by simpa using hk
  have hl : f l = false := by simpa using hl
  -- at most eight leaves
  have h8 : Fintype.card X ≤ 8 := by
    obtain ⟨u, v, h1⟩ : ∃ u v, ∀ z, f z = true → z = i ∨ z = j ∨ z = u ∨ z = v := by
      rcases h1 with ⟨x, h⟩ | ⟨u, v, _, _, _, _, h⟩
      · exact ⟨x, x, fun z hz => by rcases h z hz with e | e | e <;> simp [e]⟩
      · exact ⟨u, v, h⟩
    obtain ⟨u', v', h2⟩ : ∃ u v, ∀ z, (!f z) = true → z = k ∨ z = l ∨ z = u ∨ z = v := by
      rcases h2 with ⟨x, h⟩ | ⟨u, v, _, _, _, _, h⟩
      · exact ⟨x, x, fun z hz => by rcases h z hz with e | e | e <;> simp [e]⟩
      · exact ⟨u, v, h⟩
    refine card_le_of_list [i, j, u, v, k, l, u', v'] fun z => ?_
    cases hz : f z
    · rcases h2 z (by simp [hz]) with e | e | e | e <;> simp [e]
    · rcases h1 z hz with e | e | e | e <;> simp [e]
  -- a third cherry
  obtain ⟨u, v, r, huv, h3, h4⟩ : ∃ u v r, T.IsCherry u v r ∧ (i ≠ u ∧ i ≠ v ∧ j ≠ u ∧ j ≠ v) ∧
      (k ≠ u ∧ k ≠ v ∧ l ≠ u ∧ l ≠ v) := by
    rcases h1 with ⟨x, h1⟩ | ⟨u, v, r, huv, ⟨hu, hv⟩, h3, -⟩
    · rcases h2 with ⟨x', h2⟩ | ⟨u, v, r, huv, ⟨hu, hv⟩, h3, -⟩
      · have := card_le_of_list [i, j, x, k, l, x'] fun z => by
          cases hz : f z
          · rcases h2 z (by simp [hz]) with e | e | e <;> simp [e]
          · rcases h1 z hz with e | e | e <;> simp [e]
        simp only [List.length_cons, List.length_nil] at this
        omega
      · have hu : f u = false := by simpa using hu
        have hv : f v = false := by simpa using hv
        exact ⟨u, v, r, huv, ⟨ne_of_state hi hu, ne_of_state hi hv, ne_of_state hj hu, ne_of_state hj hv⟩, h3⟩
    · exact ⟨u, v, r, huv, h3, (ne_of_state hu hk).symm, (ne_of_state hv hk).symm,
        (ne_of_state hu hl).symm, (ne_of_state hv hl).symm⟩
  have nik := ne_of_state hi hk
  have nil := ne_of_state hi hl
  have njk := ne_of_state hj hk
  have njl := ne_of_state hj hl
  have c1 := hij.of_survive hX (H _ _ _ hkl) (H _ _ _ huv) h4 ⟨nik.symm, njk.symm⟩ ⟨nil.symm, njl.symm⟩
    ⟨h3.1.symm, h3.2.2.1.symm⟩ ⟨h3.2.1.symm, h3.2.2.2.symm⟩
  have c2 := hkl.of_survive hX (H _ _ _ hij) (H _ _ _ huv) h3 ⟨nik, nil⟩ ⟨njk, njl⟩
    ⟨h4.1.symm, h4.2.2.1.symm⟩ ⟨h4.2.1.symm, h4.2.2.2.symm⟩
  refine composedOf_of_cherries ![i, k] ![j, l] ?_ ?_ ?_ ?_ (by omega) (by omega)
  · intro s t; fin_cases s <;> fin_cases t <;> simp [njl, njl.symm]
  · intro s t; fin_cases s <;> fin_cases t <;> simp [nik, nik.symm]
  · intro s t; fin_cases s <;> fin_cases t <;> simp [hij.ne, hkl.ne, nil, njk.symm]
  · intro t; fin_cases t
    exacts [⟨⟨p, hij⟩, c1⟩, ⟨⟨q, hkl⟩, c2⟩]

/-! ## Ten leaves -/

/-- Without `i` and `j`, every leaf is in a cherry that both trees have. -/
def PairsWithout (T S : PhyloTree X) (i j : X) : Prop :=
  ∀ z, z ≠ i → z ≠ j → ∃ w, w ≠ z ∧ w ≠ i ∧ w ≠ j ∧
    (∃ g : Character X, T.score g ≤ 1 ∧ ∀ u, u ≠ i → u ≠ j → g u = pair z w u) ∧
    ∃ g : Character X, S.score g ≤ 1 ∧ ∀ u, u ≠ i → u ≠ j → g u = pair z w u

/-- Two cherries without `i`, `j` that share a leaf are the same. -/
theorem pair_unique (hX : 6 ≤ Fintype.card X) {i j a b c : X} {g g' : Character X} (hg : T.score g ≤ 1) (hg' : T.score g' ≤ 1)
    (h : ∀ u, u ≠ i → u ≠ j → g u = pair a b u) (h' : ∀ u, u ≠ i → u ≠ j → g' u = pair a c u) (ha : a ≠ i ∧ a ≠ j)
    (hb : b ≠ i ∧ b ≠ j) (hc : c ≠ i ∧ c ≠ j) (hab : b ≠ a) (hac : c ≠ a) : b = c := by
  by_contra hbc
  obtain ⟨w, hw⟩ := exists_notMem_list [i, j, a, b, c] (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
  obtain ⟨hw1, hw2, hw3, hw4, hw5⟩ := hw
  have := le_of_corners (by omega) hg hg' (u := a) (v := b) (w := w) (z := c)
    ⟨by simp [h a ha.1 ha.2, pair], by simp [h' a ha.1 ha.2, pair]⟩
    ⟨by simp [h b hb.1 hb.2, pair], by simp [h' b hb.1 hb.2, pair, hab, hbc]⟩
    ⟨by simp [h w hw1 hw2, pair, hw3, hw4], by simp [h' w hw1 hw2, pair, hw3, hw5]⟩
    (by simp [h' c hc.1 hc.2, pair])
  rw [h c hc.1 hc.2, pair_apply] at this
  exact this.elim hac (Ne.symm hbc)

/-- In both cases a cherry of `T` is a cherry of `S`, up to the leaves `i` and `j`. -/
theorem exists_pair_of_or (hX : 6 ≤ Fintype.card X) {i j a b : X} {p : T.V} (h : T.Survive S i j ∨ T.PairsWithout S i j)
    (hab : T.IsCherry a b p) (ha : a ≠ i ∧ a ≠ j) (hb : b ≠ i ∧ b ≠ j) :
    ∃ g : Character X, S.score g ≤ 1 ∧ ∀ u, u ≠ i → u ≠ j → g u = pair a b u := by
  rcases h with h | h
  · exact h _ hab.score_pair_le
  · obtain ⟨c, hca, hci, hcj, ⟨g, hg, h1⟩, g', hg', h2⟩ := h a ha.1 ha.2
    obtain rfl := pair_unique hX hab.score_pair_le hg (fun _ _ _ => rfl) h1 ha hb ⟨hci, hcj⟩ hab.ne.symm hca
    exact ⟨g', hg', h2⟩

/-- **Ten leaves.** If every cherry of `T` fails or leads to a pair of trees in which all leaves are in common cherries, then
the trees are composed of at most six common subtrees. -/
theorem composedOf_of_survive_or (hX : Fintype.card X = 10) (hne : ¬ T.Same S)
    (H : ∀ i j p, T.IsCherry i j p → T.Survive S i j ∨ T.PairsWithout S i j) : T.ComposedOf S 6 := by
  by_cases hall : ∀ i j p, T.IsCherry i j p → T.Survive S i j
  · exact composedOf_of_survive (by omega) hne hall
  push Not at hall
  obtain ⟨i, j, p, hij, hnot⟩ := hall
  have hP := (H i j p hij).resolve_left hnot
  have : Nonempty X := ⟨i⟩
  choose! w hwz hwi hwj hT hS using hP
  have hX6 : 6 ≤ Fintype.card X := by omega
  have hX2 : 2 ≤ Fintype.card X := by omega
  -- `w` is an involution
  have hww : ∀ z, z ≠ i → z ≠ j → w (w z) = z := by
    intro z hi hj
    obtain ⟨g, hg, h1⟩ := hT z hi hj
    obtain ⟨g', hg', h2⟩ := hT (w z) (hwi z hi hj) (hwj z hi hj)
    exact (pair_unique hX6 hg hg' (a := w z) (b := z) (fun u h3 h4 => by rw [h1 u h3 h4]; simp [pair, or_comm]) h2
      ⟨hwi z hi hj, hwj z hi hj⟩ ⟨hi, hj⟩ ⟨hwi _ (hwi z hi hj) (hwj z hi hj), hwj _ (hwi z hi hj) (hwj z hi hj)⟩
      (hwz z hi hj).symm (hwz _ (hwi z hi hj) (hwj z hi hj))).symm
  -- of two of these pairs, one is a cherry of `T`
  have hone : ∀ z z', z ≠ i → z ≠ j → z' ≠ i → z' ≠ j → z' ≠ z → z' ≠ w z →
      T.score (pair z (w z)) ≤ 1 ∨ T.score (pair z' (w z')) ≤ 1 := by
    intro z z' hi hj hi' hj' h1 h2
    have hcut : ∀ z, z ≠ i → z ≠ j → T.score (pair z (w z)) ≤ 1 ∨
        ∃ g : Character X, T.score g ≤ 1 ∧ (∀ u, u ≠ i → u ≠ j → g u = pair z (w z) u) ∧ g i = true := by
      intro z hi hj
      obtain ⟨g, hg, h1⟩ := hT z hi hj
      by_cases h2 : g i = true
      · exact .inr ⟨g, hg, h1, h2⟩
      · left
        have h2 : g i = false := by simpa using h2
        have h3 : T.score (fun u => !pair i j u) ≤ 1 := by rw [score_not]; exact hij.score_pair_le
        convert score_and_le hX2 hg h3 (u := i) h2 (by simp [pair]) using 2
        ext1 u
        by_cases hu : u = i
        · subst hu; rw [h2, pair_eq_false.2 ⟨hi.symm, (hwi z hi hj).symm⟩]; simp
        by_cases hu' : u = j
        · subst hu'; rw [pair_eq_false.2 ⟨hj.symm, (hwj z hi hj).symm⟩]; simp [pair]
        rw [h1 u hu hu', pair_eq_false.2 ⟨hu, hu'⟩]; simp
    rcases hcut z hi hj with h | ⟨g, hg, h3, h4⟩
    · exact .inl h
    rcases hcut z' hi' hj' with h | ⟨g', hg', h3', h4'⟩
    · exact .inr h
    exfalso
    obtain ⟨u, hu⟩ := exists_notMem_list [i, j, z, w z, z', w z'] (by simp; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hu
    obtain ⟨hu1, hu2, hu3, hu4, hu5, hu6⟩ := hu
    have h5 : z ≠ w z' := fun e => h2 (by rw [e, hww z' hi' hj'])
    have := le_of_corners hX2 hg hg' (u := i) (v := z) (w := u) (z := z') ⟨h4, h4'⟩
      ⟨by rw [h3 z hi hj, pair_apply]; exact .inl rfl, by rw [h3' z hi hj, pair_eq_false]; exact ⟨h1.symm, h5⟩⟩
      ⟨by rw [h3 u hu1 hu2, pair_eq_false]; exact ⟨hu3, hu4⟩, by rw [h3' u hu1 hu2, pair_eq_false]; exact ⟨hu5, hu6⟩⟩
      (by rw [h3' z' hi' hj', pair_apply]; exact .inl rfl)
    rw [h3 z' hi' hj', pair_apply] at this
    exact this.elim h1 h2
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ Fintype.card X by omega)
  -- all but one of the pairs are cherries of `T`
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, ∀ z, z ≠ i → z ≠ j → z ≠ z₀ → z ≠ w z₀ → ∃ q, T.IsCherry z (w z) q := by
    by_cases h : ∃ z₀, z₀ ≠ i ∧ z₀ ≠ j ∧ ¬ T.score (pair z₀ (w z₀)) ≤ 1
    · obtain ⟨z₀, h1, h2, h3⟩ := h
      exact ⟨z₀, fun z h4 h5 h6 h7 => exists_isCherry_of_score_pair n T hn (hwz z h4 h5).symm
        ((hone z₀ z h1 h2 h4 h5 h6 h7).resolve_left h3)⟩
    · push Not at h
      exact ⟨i, fun z h4 h5 _ _ => exists_isCherry_of_score_pair n T hn (hwz z h4 h5).symm (h z h4 h5)⟩
  obtain ⟨a, ha⟩ := exists_notMem_list [i, j, z₀, w z₀] (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ha
  obtain ⟨ha1, ha2, ha3, ha4⟩ := ha
  obtain ⟨b, hb⟩ := exists_notMem_list [i, j, z₀, w z₀, a, w a] (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hb
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩ := hb
  obtain ⟨c, hc⟩ := exists_notMem_list [i, j, z₀, w z₀, a, w a, b, w b] (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hc
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8⟩ := hc
  obtain ⟨q₁, ca⟩ := hz₀ a ha1 ha2 ha3 ha4
  obtain ⟨q₂, cb⟩ := hz₀ b hb1 hb2 hb3 hb4
  obtain ⟨q₃, cc⟩ := hz₀ c hc1 hc2 hc3 hc4
  have wa := hww a ha1 ha2
  have wb := hww b hb1 hb2
  have wc := hww c hc1 hc2
  have flip : ∀ {x y}, w (w x) = x → w (w y) = y → y ≠ x → y ≠ w x → w y ≠ x ∧ w y ≠ w x := fun h1 h2 h3 h4 =>
    ⟨fun e => h4 (by rw [← e, h2]), fun e => h3 (by rw [← h2, e, h1])⟩
  have fab := flip wa wb hb5 hb6
  have fac := flip wa wc hc5 hc6
  have fbc := flip wb wc hc7 hc8
  have wa1 := hwi a ha1 ha2
  have wa2 := hwj a ha1 ha2
  have wb1 := hwi b hb1 hb2
  have wb2 := hwj b hb1 hb2
  have wc1 := hwi c hc1 hc2
  have wc2 := hwj c hc1 hc2
  -- they are cherries of `S`, too
  have common : ∀ {x y k l k' l' : X} {g g' : Character X}, x ≠ y → S.score g ≤ 1 → S.score g' ≤ 1 →
      (∀ u, u ≠ k → u ≠ l → g u = pair x y u) → (∀ u, u ≠ k' → u ≠ l' → g' u = pair x y u) →
      (k ≠ x ∧ k ≠ y) → (l ≠ x ∧ l ≠ y) → (k' ≠ x ∧ k' ≠ y) → (l' ≠ x ∧ l' ≠ y) → (k ≠ k' ∧ k ≠ l' ∧ l ≠ k' ∧ l ≠ l') →
      ∃ q, S.IsCherry x y q := by
    intro x y k l k' l' g g' hxy hg hg' h1 h2 hk hl hk' hl' hd
    obtain ⟨u, hu⟩ := exists_notMem_list [x, y, k, l, k', l'] (by simp; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hu
    exact exists_isCherry_of_score_pair n S hn hxy (score_le_of_two hX2 hg hg' h1 h2 (pair_eq_false.2 hk) (pair_eq_false.2 hl)
      (pair_eq_false.2 hk') (pair_eq_false.2 hl') (pair_eq_false.2 ⟨hu.1, hu.2.1⟩) hd hu.2.2)
  have Ha := H _ _ _ ca
  have Hb := H _ _ _ cb
  have si : ∃ q, S.IsCherry i j q := by
    obtain ⟨g, hg, h1⟩ := exists_pair_of_or hX6 Ha hij ⟨Ne.symm ha1, wa1.symm⟩ ⟨Ne.symm ha2, wa2.symm⟩
    obtain ⟨g', hg', h2⟩ := exists_pair_of_or hX6 Hb hij ⟨Ne.symm hb1, wb1.symm⟩ ⟨Ne.symm hb2, wb2.symm⟩
    exact common hij.ne hg hg' h1 h2 ⟨ha1, ha2⟩ ⟨wa1, wa2⟩ ⟨hb1, hb2⟩ ⟨wb1, wb2⟩
      ⟨Ne.symm hb5, fab.1.symm, Ne.symm hb6, fab.2.symm⟩
  have sa : ∃ q, S.IsCherry a (w a) q := by
    obtain ⟨g, hg, h1⟩ := hS a ha1 ha2
    obtain ⟨g', hg', h2⟩ := exists_pair_of_or hX6 Hb ca ⟨Ne.symm hb5, fab.1.symm⟩ ⟨Ne.symm hb6, fab.2.symm⟩
    exact common ca.ne hg hg' h1 h2 ⟨Ne.symm ha1, wa1.symm⟩ ⟨Ne.symm ha2, wa2.symm⟩ ⟨hb5, hb6⟩ fab
      ⟨Ne.symm hb1, wb1.symm, Ne.symm hb2, wb2.symm⟩
  have sb : ∃ q, S.IsCherry b (w b) q := by
    obtain ⟨g, hg, h1⟩ := hS b hb1 hb2
    obtain ⟨g', hg', h2⟩ := exists_pair_of_or hX6 Ha cb ⟨hb5, hb6⟩ fab
    exact common cb.ne hg hg' h1 h2 ⟨Ne.symm hb1, wb1.symm⟩ ⟨Ne.symm hb2, wb2.symm⟩ ⟨Ne.symm hb5, fab.1.symm⟩
      ⟨Ne.symm hb6, fab.2.symm⟩
      ⟨Ne.symm ha1, wa1.symm, Ne.symm ha2, wa2.symm⟩
  have sc : ∃ q, S.IsCherry c (w c) q := by
    obtain ⟨g, hg, h1⟩ := hS c hc1 hc2
    obtain ⟨g', hg', h2⟩ := exists_pair_of_or hX6 Ha cc ⟨hc5, hc6⟩ fac
    exact common cc.ne hg hg' h1 h2 ⟨Ne.symm hc1, wc1.symm⟩ ⟨Ne.symm hc2, wc2.symm⟩ ⟨Ne.symm hc5, fac.1.symm⟩
      ⟨Ne.symm hc6, fac.2.symm⟩
      ⟨Ne.symm ha1, wa1.symm, Ne.symm ha2, wa2.symm⟩
  refine composedOf_of_cherries ![i, a, b, c] ![j, w a, w b, w c] ?_ ?_ ?_ ?_ (by omega) (by omega)
  · intro s t
    fin_cases s <;> fin_cases t <;>
      simp [wa2, wb2, wc2, wa2.symm, wb2.symm, wc2.symm, fab.2, fac.2, fbc.2, fab.2.symm, fac.2.symm, fbc.2.symm]
  · intro s t
    fin_cases s <;> fin_cases t <;>
      simp [ha1, hb1, hc1, Ne.symm ha1, Ne.symm hb1, Ne.symm hc1, hb5, hc5, hc7, Ne.symm hb5, Ne.symm hc5, Ne.symm hc7]
  · intro s t
    fin_cases s <;> fin_cases t <;>
      simp [hij.ne, ca.ne, cb.ne, cc.ne, ha2, hb2, hc2, wa1.symm, wb1.symm, wc1.symm, hb6, hc6, hc8, fab.1.symm, fac.1.symm,
        fbc.1.symm]
  · intro t
    fin_cases t
    exacts [⟨⟨p, hij⟩, si⟩, ⟨⟨q₁, ca⟩, sa⟩, ⟨⟨q₂, cb⟩, sb⟩, ⟨⟨q₃, cc⟩, sc⟩]

end Parsimony.PhyloTree
