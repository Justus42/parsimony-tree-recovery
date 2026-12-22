module

public import Parsimony.Separate

/-!
# The characters with score at most 1, restricted to a part of the leaves

`IsSplitFamily F` says that `F` consists of the restrictions to `X` of all characters with score at most 1 on
some tree whose leaves contain `X`. Restricting further gives such a family again, so one can remove leaves one
by one without building a new tree.

* `IsSplitFamily.compat`: any two members miss one of the four combinations of states.
* `IsSplitFamily.exists_edge`: every leaf `y` hangs at some edge. Seen from the other leaves, this edge is a member
  that may be continued to `y` with either state.
* `IsSplitFamily.eq_of_edge`: the family without `y` and this edge determine the family.
* `IsSplitFamily.card_le`: a family has at most `4n` members.
-/

@[expose] public section

namespace Parsimony

open Finset

universe u

namespace PhyloTree

/-- **Compatible splits.** Two characters with score at most 1 on the same tree miss one of the four combinations. -/
theorem compat (n : ℕ) : ∀ {Z : Type u} [Fintype Z] (S : PhyloTree Z), Fintype.card Z = n + 2 →
    ∀ {f g : Character Z}, S.score f ≤ 1 → S.score g ≤ 1 → ∃ a b, ∀ z, ¬ (f z = a ∧ g z = b) := by
  classical
  induction n with
  | zero =>
    intro Z _ S hZ f g _ _
    obtain ⟨u, v, hne, huv⟩ := Finset.card_eq_two.1 (by rw [Finset.card_univ, hZ] : (univ : Finset Z).card = 2)
    have hz : ∀ z, z = u ∨ z = v := fun z => by have := mem_univ z; rw [huv] at this; simpa using this
    by_cases h : f u = f v
    · exact ⟨!f u, true, fun z ⟨h1, _⟩ => by
        rcases hz z with rfl | rfl
        · simp at h1
        · rw [← h] at h1; simp at h1⟩
    · refine ⟨f u, !g u, fun z ⟨h1, h2⟩ => ?_⟩
      rcases hz z with rfl | rfl
      · simp at h2
      · exact h h1.symm
  | succ n ih =>
    intro Z _ S hZ f g hf hg
    obtain ⟨x, y, p, h⟩ := S.exists_isCherry (by omega)
    obtain ⟨w, hw⟩ : ∃ w, w ∉ ({x, y} : Finset Z) := by
      by_contra hall
      push Not at hall
      have h1 := Finset.card_le_card (fun z _ => hall z : univ ⊆ ({x, y} : Finset Z))
      have h2 := Finset.card_le_two (a := x) (b := y)
      rw [Finset.card_univ] at h1
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    -- a character that separates the cherry singles out one leaf
    have single : ∀ {f : Character Z}, S.score f ≤ 1 → f x ≠ f y → ∃ u a, ∀ z, f z = a → z = u := by
      intro f hf hne
      have hc : ∀ z, z ≠ x → z ≠ y → f z = f w := fun z h1 h2 => h.eq_of_ne hf hne h1 h2 hw.1 hw.2
      by_cases hx : f x = f w
      · refine ⟨y, f y, fun z hz => ?_⟩
        by_contra hzy
        by_cases hzx : z = x
        · exact hne (hzx ▸ hz)
        · exact hne (hx.trans ((hc z hzx hzy).symm.trans hz))
      · refine ⟨x, f x, fun z hz => ?_⟩
        by_contra hzx
        by_cases hzy : z = y
        · exact hne (hzy ▸ hz).symm
        · exact hx (hz.symm.trans (hc z hzx hzy))
    by_cases h1 : f x = f y
    · by_cases h2 : g x = g y
      · obtain ⟨a, b, hab⟩ := ih (contract h) (by have := card_ne_add_one y; omega)
          (by rwa [score_contract h h1]) (by rwa [score_contract h h2])
        refine ⟨a, b, fun z => ?_⟩
        by_cases hzy : z = y
        · subst hzy; rw [← h1, ← h2]; exact hab ⟨x, h.ne⟩
        · exact hab ⟨z, hzy⟩
      · obtain ⟨u, a, hu⟩ := single hg h2
        exact ⟨!f u, a, fun z ⟨h3, h4⟩ => by rw [hu z h4] at h3; simp at h3⟩
    · obtain ⟨u, a, hu⟩ := single hf h1
      exact ⟨a, !g u, fun z ⟨h3, h4⟩ => by rw [hu z h3] at h4; simp at h4⟩

/-- A character after contracting a cherry comes from one before, with the same score. -/
theorem exists_score_contract {Z : Type u} {S : PhyloTree Z} {x y : Z} {p : S.V} (h : S.IsCherry x y p)
    (f : Character {z : Z // z ≠ y}) :
    ∃ g : Character Z, S.score g = (contract h).score f ∧ g y = f ⟨x, h.ne⟩ ∧ ∀ z : {z : Z // z ≠ y}, g z = f z := by
  classical
  let F : Character Z := fun z => if hz : z ≠ y then f ⟨z, hz⟩ else f ⟨x, h.ne⟩
  have hFf : (fun z : {z : Z // z ≠ y} => F z.1) = f := by ext z; simp [F, z.2]
  refine ⟨F, ?_, by simp [F], congrFun hFf⟩
  rw [← score_contract h (f := F) (by simp [F, h.ne]), hFf]

/-- Among the leaves `Y`, the leaf `y` hangs at some edge: two characters with score at most 1 agree on `Y` except at
`y`, and are not constant there. -/
theorem exists_edge (n : ℕ) : ∀ {Z : Type u} [Fintype Z] (S : PhyloTree Z), Fintype.card Z = n + 3 →
    ∀ (Y : Finset Z) (y : Z), y ∈ Y → 3 ≤ Y.card → ∃ f g : Character Z, S.score f ≤ 1 ∧ S.score g ≤ 1 ∧ f y ≠ g y ∧
      (∀ z ∈ Y, z ≠ y → f z = g z) ∧ ∃ z ∈ Y, ∃ w ∈ Y, z ≠ y ∧ w ≠ y ∧ f z ≠ f w := by
  classical
  induction n with
  | zero =>
    intro Z _ S hZ Y y hy hY
    obtain ⟨c, d, p, h, hc, hd⟩ := S.exists_isCherry_ne 0 hZ y
    have hY' : Y = univ := (Finset.card_eq_iff_eq_univ _).1 (le_antisymm (card_le_univ _) (by omega))
    subst hY'
    have hall : ({c, d, y} : Finset Z) = univ := (Finset.card_eq_iff_eq_univ _).1 (by
      rw [hZ, Finset.card_eq_three]; exact ⟨c, d, y, h.ne, hc, hd, rfl⟩)
    have hz : ∀ z, z ≠ y → z = c ∨ z = d := fun z hz => by
      have := mem_univ z; rw [← hall] at this; simpa [hz] using this
    refine ⟨fun z => decide (z = c), fun z => !decide (z = d),
      score_single_le c fun a b ha hb => by simp [ha, hb], score_single_le d fun a b ha hb => by simp [ha, hb],
      by simp [hc.symm, hd.symm], fun z _ hzy => ?_, c, mem_univ _, d, mem_univ _, hc, hd, by simp [h.ne.symm]⟩
    rcases hz z hzy with rfl | rfl
    · simp [h.ne]
    · simp [h.ne.symm]
  | succ n ih =>
    intro Z _ S hZ Y y hy hY
    obtain ⟨c, d, p, h, hc, hd⟩ := S.exists_isCherry_ne (n + 1) hZ y
    -- if one leaf of the cherry may be dropped, use induction
    have key : ∀ {c d : Z} {p}, S.IsCherry c d p → d ≠ y → 3 ≤ (Y.erase d).card → (d ∈ Y → c ∈ Y ∧ c ≠ y) →
        ∃ f g : Character Z, S.score f ≤ 1 ∧ S.score g ≤ 1 ∧ f y ≠ g y ∧
          (∀ z ∈ Y, z ≠ y → f z = g z) ∧ ∃ z ∈ Y, ∃ w ∈ Y, z ≠ y ∧ w ≠ y ∧ f z ≠ f w := by
      intro c d p h hdy hcard hdY
      have h3 : (Y.subtype (· ≠ d)).card = (Y.erase d).card := by
        rw [card_subtype, filter_ne']
      obtain ⟨f, g, hf, hg, hne, hag, a, ha, b, hb, hay, hby, hab⟩ := ih (contract h)
        (by have := card_ne_add_one d; omega) (Y.subtype (· ≠ d)) ⟨y, hdy.symm⟩ (by simpa using hy) (by omega)
      obtain ⟨f', hf', hfd, hff⟩ := exists_score_contract h f
      obtain ⟨g', hg', hgd, hgg⟩ := exists_score_contract h g
      refine ⟨f', g', by rwa [hf'], by rwa [hg'], ?_, fun z hz hzy => ?_, a, by simpa using ha, b, by simpa using hb,
        fun e => hay (Subtype.ext e), fun e => hby (Subtype.ext e), by rwa [hff, hff]⟩
      · rwa [hff ⟨y, hdy.symm⟩, hgg ⟨y, hdy.symm⟩]
      · by_cases hzd : z = d
        · subst hzd
          rw [hfd, hgd]
          exact hag _ (by simpa using (hdY hz).1) fun e => (hdY hz).2 (congrArg Subtype.val e)
        · rw [hff ⟨z, hzd⟩, hgg ⟨z, hzd⟩]
          exact hag _ (by simpa using hz) fun e => hzy (congrArg Subtype.val e)
    by_cases hdY : d ∈ Y
    · by_cases hcY : c ∈ Y
      · by_cases h4 : 4 ≤ Y.card
        · exact key h hd (by rw [card_erase_of_mem hdY]; omega) fun _ => ⟨hcY, hc⟩
        · have hall : ({c, d, y} : Finset Z) = Y := by
            refine Finset.eq_of_subset_of_card_le ?_ ?_
            · intro z hz
              simp only [mem_insert, mem_singleton] at hz
              rcases hz with rfl | rfl | rfl <;> assumption
            · rw [Finset.card_eq_three.2 ⟨c, d, y, h.ne, hc, hd, rfl⟩]; omega
          refine ⟨fun z => decide (z = c), fun z => !decide (z = d),
            score_single_le c fun a b ha hb => by simp [ha, hb], score_single_le d fun a b ha hb => by simp [ha, hb],
            by simp [hc.symm, hd.symm], fun z hz hzy => ?_, c, hcY, d, hdY, hc, hd, by simp [h.ne.symm]⟩
          rw [← hall] at hz
          simp only [mem_insert, mem_singleton, hzy, or_false] at hz
          rcases hz with rfl | rfl
          · simp [h.ne]
          · simp [h.ne.symm]
      · exact key h.symm hc (by rwa [erase_eq_of_notMem hcY]) fun e => (hcY e).elim
    · exact key h hd (by rwa [erase_eq_of_notMem hdY]) fun e => (hdY e).elim

end PhyloTree

/-- The restrictions to `X` of the characters with score at most 1 on a tree whose leaves contain `X`. -/
def IsSplitFamily {X : Type u} (F : Finset (Character X)) : Prop :=
  ∃ (Z : Type u) (_ : Fintype Z) (S : PhyloTree Z) (j : X → Z), Function.Injective j ∧
    ∀ g, g ∈ F ↔ ∃ f, S.score f ≤ 1 ∧ ∀ x, f (j x) = g x

open Classical in
/-- The members of `F`, restricted to the leaves other than `y`. -/
noncomputable def dropLeaf {X : Type u} (F : Finset (Character X)) (y : X) : Finset (Character {z : X // z ≠ y}) :=
  F.image fun f z => f z.1

theorem mem_dropLeaf {X : Type u} {F : Finset (Character X)} {y : X} {g : Character {z : X // z ≠ y}} :
    g ∈ dropLeaf F y ↔ ∃ f ∈ F, ∀ z : {z : X // z ≠ y}, f z = g z := by
  classical
  simp only [dropLeaf, mem_image, funext_iff]

open Classical in
/-- The characters with score at most 1 on `T`. -/
noncomputable def PhyloTree.splits {X : Type u} [Fintype X] (T : PhyloTree X) : Finset (Character X) :=
  {f | T.score f ≤ 1}

theorem PhyloTree.mem_splits {X : Type u} [Fintype X] {T : PhyloTree X} {f : Character X} :
    f ∈ T.splits ↔ T.score f ≤ 1 := by simp [PhyloTree.splits]

theorem PhyloTree.isSplitFamily_splits {X : Type u} [Fintype X] (T : PhyloTree X) : IsSplitFamily T.splits :=
  ⟨X, inferInstance, T, id, Function.injective_id, fun g => by
    rw [PhyloTree.mem_splits]
    exact ⟨fun h => ⟨g, h, fun _ => rfl⟩, fun ⟨f, h, hf⟩ => (funext hf : f = g) ▸ h⟩⟩

/-- What two edges and the two states of a leaf at them allow. -/
theorem combinations : ∀ p : Bool → Bool → Bool,
    (∀ i c : Bool, ∃ a b, p a b = false ∧ ¬ (i = a ∧ c = b)) → (∀ a, ∃ b, p a b = true) → (∀ b, ∃ a, p a b = true) →
    ∃ c, ∀ a b, p a b = true → b = xor a c := by decide

/-- If `e` and `f` can both be continued to `y` with either state, they are equal or opposite. -/
theorem eq_xor_of_compat {X : Type u} {y : X} {e₀ e₁ f₀ f₁ : Character X} (he : e₀ y ≠ e₁ y) (hf : f₀ y ≠ f₁ y)
    (hee : ∀ z, z ≠ y → e₀ z = e₁ z) (hff : ∀ z, z ≠ y → f₀ z = f₁ z)
    (h00 : ∃ a b, ∀ z, ¬ (e₀ z = a ∧ f₀ z = b)) (h01 : ∃ a b, ∀ z, ¬ (e₀ z = a ∧ f₁ z = b))
    (h10 : ∃ a b, ∀ z, ¬ (e₁ z = a ∧ f₀ z = b)) (h11 : ∃ a b, ∀ z, ¬ (e₁ z = a ∧ f₁ z = b))
    (hce : ∃ z w, z ≠ y ∧ w ≠ y ∧ e₀ z ≠ e₀ w) (hcf : ∃ z w, z ≠ y ∧ w ≠ y ∧ f₀ z ≠ f₀ w) :
    ∃ c, ∀ z, z ≠ y → f₀ z = xor (e₀ z) c := by
  classical
  obtain ⟨c, hc⟩ := combinations (fun a b => decide (∃ z, z ≠ y ∧ e₀ z = a ∧ f₀ z = b)) (by
      intro i c
      have hi : i = e₀ y ∨ i = e₁ y := by revert he; generalize e₀ y = a; generalize e₁ y = b; revert i a b; decide
      have hc : c = f₀ y ∨ c = f₁ y := by revert hf; generalize f₀ y = a; generalize f₁ y = b; revert c a b; decide
      have main : ∀ e f : Character X, (∀ z, z ≠ y → e₀ z = e z) → (∀ z, z ≠ y → f₀ z = f z) →
          (∃ a b, ∀ z, ¬ (e z = a ∧ f z = b)) →
          ∃ a b, decide (∃ z, z ≠ y ∧ e₀ z = a ∧ f₀ z = b) = false ∧ ¬ (e y = a ∧ f y = b) := by
        rintro e f h1 h2 ⟨a, b, h⟩
        refine ⟨a, b, decide_eq_false ?_, h y⟩
        rintro ⟨z, hz, ha, hb⟩
        exact h z ⟨(h1 z hz).symm.trans ha, (h2 z hz).symm.trans hb⟩
      rcases hi with rfl | rfl <;> rcases hc with rfl | rfl
      exacts [main _ _ (fun _ _ => rfl) (fun _ _ => rfl) h00, main _ _ (fun _ _ => rfl) hff h01,
        main _ _ hee (fun _ _ => rfl) h10, main _ _ hee hff h11])
    (by
      obtain ⟨z, w, hz, hw, hzw⟩ := hce
      intro a
      have : a = e₀ z ∨ a = e₀ w := by revert hzw; generalize e₀ z = b; generalize e₀ w = c; revert a b c; decide
      rcases this with rfl | rfl
      exacts [⟨f₀ z, decide_eq_true ⟨z, hz, rfl, rfl⟩⟩, ⟨f₀ w, decide_eq_true ⟨w, hw, rfl, rfl⟩⟩])
    (by
      obtain ⟨z, w, hz, hw, hzw⟩ := hcf
      intro a
      have : a = f₀ z ∨ a = f₀ w := by revert hzw; generalize f₀ z = b; generalize f₀ w = c; revert a b c; decide
      rcases this with rfl | rfl
      exacts [⟨e₀ z, decide_eq_true ⟨z, hz, rfl, rfl⟩⟩, ⟨e₀ w, decide_eq_true ⟨w, hw, rfl, rfl⟩⟩])
  exact ⟨c, fun z hz => hc _ _ (decide_eq_true ⟨z, hz, rfl, rfl⟩)⟩

namespace IsSplitFamily

variable {X : Type u} {F G : Finset (Character X)}

theorem drop (h : IsSplitFamily F) (y : X) : IsSplitFamily (dropLeaf F y) := by
  obtain ⟨Z, _, S, j, hj, hF⟩ := h
  refine ⟨Z, inferInstance, S, fun x => j x.1, hj.comp Subtype.val_injective, fun g => ?_⟩
  rw [mem_dropLeaf]
  constructor
  · rintro ⟨f, hf, hfg⟩
    obtain ⟨f', h1, h2⟩ := (hF f).1 hf
    exact ⟨f', h1, fun x => (h2 _).trans (hfg x)⟩
  · rintro ⟨f, h1, h2⟩
    exact ⟨fun x => f (j x), (hF _).2 ⟨f, h1, fun _ => rfl⟩, h2⟩

/-- Exchanging the two states. -/
theorem not_mem (h : IsSplitFamily F) {f : Character X} (hf : f ∈ F) : (fun x => !f x) ∈ F := by
  obtain ⟨Z, _, S, j, hj, hF⟩ := h
  obtain ⟨g, hg, hgf⟩ := (hF f).1 hf
  refine (hF _).2 ⟨fun z => !g z, ?_, fun x => congrArg _ (hgf x)⟩
  have h0 : S.score (fun _ => true) = 0 := PhyloTree.score_eq_zero_iff.2 fun _ _ => rfl
  have := S.score_tog_le (fun _ => true) g
  have e : tog (fun _ => true) g = fun z => !g z := by ext1 z; simp [tog]
  rw [e] at this
  omega

/-- A character that singles out one leaf, or none, belongs to every family. -/
theorem mem_of_single (h : IsSplitFamily F) (y : X) {f : Character X} (hf : ∀ a b, a ≠ y → b ≠ y → f a = f b) :
    f ∈ F := by
  classical
  obtain ⟨Z, _, S, j, hj, hF⟩ := h
  obtain ⟨b, hb⟩ : ∃ b, ∀ a, a ≠ y → f a = b := by
    by_cases h : ∃ a, a ≠ y
    · exact ⟨f h.choose, fun a ha => hf _ _ ha h.choose_spec⟩
    · exact ⟨true, fun a ha => (h ⟨a, ha⟩).elim⟩
  refine (hF f).2 ⟨fun z => if z = j y then f y else b,
    PhyloTree.score_single_le (j y) fun c d hc hd => by simp [hc, hd], fun x => ?_⟩
  by_cases hx : x = y
  · simp [hx]
  · simp [hj.ne hx, hb x hx]

theorem compat [Nontrivial X] (h : IsSplitFamily F) {f g : Character X} (hf : f ∈ F) (hg : g ∈ F) :
    ∃ a b, ∀ z, ¬ (f z = a ∧ g z = b) := by
  obtain ⟨Z, _, S, j, hj, hF⟩ := h
  obtain ⟨f', hf', h1⟩ := (hF f).1 hf
  obtain ⟨g', hg', h2⟩ := (hF g).1 hg
  have := hj.nontrivial
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (Fintype.one_lt_card_iff_nontrivial.2 this)
  obtain ⟨a, b, hab⟩ := S.compat n hn hf' hg'
  exact ⟨a, b, fun z => by rw [← h1, ← h2]; exact hab _⟩

/-- `e₀` and `e₁` are the two continuations to `y` of the edge at which `y` hangs. -/
structure IsEdge (F : Finset (Character X)) (y : X) (e₀ e₁ : Character X) : Prop where
  left : e₀ ∈ F
  right : e₁ ∈ F
  ne : e₀ y ≠ e₁ y
  eq : ∀ z, z ≠ y → e₀ z = e₁ z
  nonconst : ∃ z w, z ≠ y ∧ w ≠ y ∧ e₀ z ≠ e₀ w

theorem exists_edge [Fintype X] (hX : 3 ≤ Fintype.card X) (h : IsSplitFamily F) (y : X) : ∃ e₀ e₁, IsEdge F y e₀ e₁ := by
  classical
  obtain ⟨Z, _, S, j, hj, hF⟩ := h
  have hc : (univ.image j).card = Fintype.card X := by rw [card_image_of_injective _ hj, card_univ]
  have hZ : Fintype.card X ≤ Fintype.card Z := Fintype.card_le_of_injective j hj
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (hX.trans hZ)
  obtain ⟨f, g, hf, hg, hne, hag, z, hz, w, hw, hzy, hwy, hzw⟩ :=
    S.exists_edge n hn (univ.image j) (j y) (mem_image_of_mem _ (mem_univ _)) (by omega)
  obtain ⟨z, -, rfl⟩ := mem_image.1 hz
  obtain ⟨w, -, rfl⟩ := mem_image.1 hw
  exact ⟨fun x => f (j x), fun x => g (j x), (hF _).2 ⟨f, hf, fun _ => rfl⟩, (hF _).2 ⟨g, hg, fun _ => rfl⟩, hne,
    fun x hx => hag _ (mem_image_of_mem _ (mem_univ _)) (hj.ne hx), z, w, fun e => hzy (e ▸ rfl), fun e => hwy (e ▸ rfl), hzw⟩

theorem IsEdge.nontrivial {y : X} {e₀ e₁ : Character X} (h : IsEdge F y e₀ e₁) : Nontrivial X :=
  let ⟨z, _, hz, _⟩ := h.nonconst; ⟨z, y, hz⟩

/-- A member that can be continued to `y` in both ways is constant elsewhere, or it is the edge. -/
theorem IsEdge.eq_xor (hF : IsSplitFamily F) (hG : IsSplitFamily G) {y : X} {e₀ e₁ f₀ f₁ : Character X}
    (h : IsEdge F y e₀ e₁) (h' : IsEdge G y e₀ e₁) (h0 : f₀ ∈ F) (h1 : f₁ ∈ G) (hne : f₀ y ≠ f₁ y)
    (hff : ∀ z, z ≠ y → f₀ z = f₁ z) (hc : ¬ ∀ a b, a ≠ y → b ≠ y → f₀ a = f₀ b) :
    ∃ c, ∀ z, z ≠ y → f₀ z = xor (e₀ z) c := by
  have := h.nontrivial
  push Not at hc
  obtain ⟨a, b, ha, hb, hab⟩ := hc
  exact eq_xor_of_compat h.ne hne h.eq hff (hF.compat h.left h0) (hG.compat h'.left h1) (hF.compat h.right h0)
    (hG.compat h'.right h1) h.nonconst ⟨a, b, ha, hb, hab⟩

/-- Members of the form "the edge or its opposite, with any state at `y`". -/
theorem IsEdge.mem (hG : IsSplitFamily G) {y : X} {e₀ e₁ f : Character X} (h : IsEdge G y e₀ e₁) {c : Bool}
    (hf : ∀ z, z ≠ y → f z = xor (e₀ z) c) : f ∈ G := by
  have key : ∀ e ∈ G, (∀ z, z ≠ y → e z = e₀ z) → f y = xor (e y) c → f ∈ G := by
    intro e he h1 h2
    have : f = fun z => xor (e z) c := by
      ext1 z
      by_cases hz : z = y
      · rw [hz, h2]
      · rw [hf z hz, h1 z hz]
    rw [this]
    cases c
    · simpa using he
    · simpa using hG.not_mem he
  have : f y = xor (e₀ y) c ∨ f y = xor (e₁ y) c := by
    have key : ∀ a b c d : Bool, b ≠ d → a = xor b c ∨ a = xor d c := by decide
    exact key _ _ _ _ h.ne
  rcases this with h2 | h2
  · exact key e₀ h.left (fun _ _ => rfl) h2
  · exact key e₁ h.right (fun z hz => (h.eq z hz).symm) h2

theorem subset_of_edge (hF : IsSplitFamily F) (hG : IsSplitFamily G) {y : X} (hd : dropLeaf F y = dropLeaf G y)
    {e₀ e₁ : Character X} (h : IsEdge F y e₀ e₁) (h' : IsEdge G y e₀ e₁) : F ⊆ G := by
  intro f hf
  have : (fun z : {z : X // z ≠ y} => f z.1) ∈ dropLeaf G y := hd ▸ mem_dropLeaf.2 ⟨f, hf, fun _ => rfl⟩
  obtain ⟨g, hg, hgf⟩ := mem_dropLeaf.1 this
  have hgf : ∀ z, z ≠ y → f z = g z := fun z hz => (hgf ⟨z, hz⟩).symm
  by_cases hy : f y = g y
  · have : f = g := by
      ext1 z
      by_cases hz : z = y
      · rw [hz, hy]
      · exact hgf z hz
    rwa [this]
  by_cases hc : ∀ a b, a ≠ y → b ≠ y → f a = f b
  · exact hG.mem_of_single y hc
  obtain ⟨c, hc⟩ := h.eq_xor hF hG h' hf hg hy hgf hc
  exact h'.mem hG hc

/-- **The family without `y` and the edge at which `y` hangs determine the family.** -/
theorem eq_of_edge (hF : IsSplitFamily F) (hG : IsSplitFamily G) {y : X} (hd : dropLeaf F y = dropLeaf G y)
    {e₀ e₁ : Character X} (h : IsEdge F y e₀ e₁) (h' : IsEdge G y e₀ e₁) : F = G :=
  (subset_of_edge hF hG hd h h').antisymm (subset_of_edge hG hF hd.symm h' h)

/-- One more leaf gives at most four more members. -/
theorem card_le_card_dropLeaf [Fintype X] (hX : 3 ≤ Fintype.card X) (hF : IsSplitFamily F) (y : X) :
    F.card ≤ (dropLeaf F y).card + 4 := by
  classical
  obtain ⟨e₀, e₁, h⟩ := hF.exists_edge hX y
  let P : Bool → Bool → Character X := fun a c z => if z = y then true else if a then c else xor (e₀ z) c
  let B : Finset (Character X) := univ.image fun q : Bool × Bool => P q.1 q.2
  have hB : B.card ≤ 4 := card_image_le.trans (by decide)
  have h1 : (F \ B).card ≤ (dropLeaf F y).card := by
    refine card_le_card_of_injOn (fun f z => f z.1)
      (fun f hf => mem_dropLeaf.2 ⟨f, (mem_sdiff.1 hf).1, fun _ => rfl⟩) ?_
    -- of two members that differ only at `y`, the one with state `true` lies in `B`
    have key : ∀ f ∈ F, ∀ g ∈ F, (∀ z, z ≠ y → f z = g z) → f y = true → g y = false → f ∈ B := by
      intro f hf g hg hfg h1 h2
      by_cases hc : ∀ a b, a ≠ y → b ≠ y → f a = f b
      · obtain ⟨z, -, hz, -⟩ := h.nonconst
        refine mem_image.2 ⟨(true, f z), mem_univ _, ?_⟩
        ext1 w
        by_cases hw : w = y
        · simp [P, hw, h1]
        · simp [P, hw, hc w z hw hz]
      · obtain ⟨c, hc⟩ := h.eq_xor hF hF h hf hg (by simp [h1, h2]) hfg hc
        refine mem_image.2 ⟨(false, c), mem_univ _, ?_⟩
        ext1 w
        by_cases hw : w = y
        · simp [P, hw, h1]
        · simp [P, hw, hc w hw]
    intro f hf g hg hfg
    have hf := mem_sdiff.1 (mem_coe.1 hf)
    have hg := mem_sdiff.1 (mem_coe.1 hg)
    have hfg' : ∀ z, z ≠ y → f z = g z := fun z hz => congrFun hfg ⟨z, hz⟩
    by_contra hne
    have hy : f y ≠ g y := fun e => hne (by
      ext1 z
      by_cases hz : z = y
      · rw [hz, e]
      · exact hfg' z hz)
    rcases hfy : f y with _ | _
    · have : g y = true := by revert hy; rw [hfy]; cases g y <;> simp
      exact hg.2 (key g hg.1 f hf.1 (fun z hz => (hfg' z hz).symm) this hfy)
    · have : g y = false := by revert hy; rw [hfy]; cases g y <;> simp
      exact hf.2 (key f hf.1 g hg.1 hfg' hfy this)
  have h2 := card_le_card_sdiff_add_card (s := F) (t := B)
  omega

/-- **A family has at most `4n` members.** -/
theorem card_le (n : ℕ) : ∀ {X : Type u} [Fintype X] {F : Finset (Character X)}, Fintype.card X = n + 2 →
    IsSplitFamily F → F.card ≤ 4 * Fintype.card X := by
  classical
  induction n with
  | zero =>
    intro X _ F hX _
    refine (card_le_univ F).trans ?_
    rw [Fintype.card_fun, hX]; decide
  | succ n ih =>
    intro X _ F hX hF
    obtain ⟨y⟩ : Nonempty X := Fintype.card_pos_iff.1 (by omega)
    have hc := PhyloTree.card_ne_add_one y
    have h1 := hF.card_le_card_dropLeaf (by omega) y
    have h2 := ih (by omega) (hF.drop y)
    omega

end IsSplitFamily

end Parsimony
