import Parsimony.LargeK
import Mathlib

/-!
Independent restatement for the review of pull request 28 (commit e452f5f).

Section 1 states the claim again with definitions of our own, taken from Fischer, arXiv:2403.01282v5, Section 2.1.
They do not use anything from `Parsimony`. Section 2 derives the claim from the theorem under review. The number
`bound ε` there is one number for all leaf types, whatever their universe. Section 3 shows that the hypotheses can be
met for every `ε` and arbitrarily large `k`, by two different trees.

Run in `lean/`: `lake env lean ../pruefungen/pr-028.lean`
-/

namespace Review28

open Finset

/-! ### 1. The claim, without any definition of the project -/

/-- `G` with the leaf labels `b` is an unrooted binary phylogenetic `X`-tree. -/
structure IsBinaryTree {X V : Type*} (G : SimpleGraph V) (b : X → V) : Prop where
  nonempty : Nonempty V
  joined : ∀ u v, G.Reachable u v
  noCycle : ∀ (v : V) (c : G.Walk v v), ¬ c.IsCycle
  labelsDiffer : ∀ x y, b x = b y → x = y
  leaves : ∀ v, (∃ x, b x = v) ↔ Nat.card {w // G.Adj v w} ≤ 1
  inner : ∀ v, (¬ ∃ x, b x = v) → Nat.card {w // G.Adj v w} = 3

/-- Fischer's `T ≃ T'`: a bijection of the vertices that keeps edges, non-edges and leaf labels. -/
def Iso {X V W : Type*} (G : SimpleGraph V) (b : X → V) (H : SimpleGraph W) (c : X → W) : Prop :=
  ∃ φ : V → W, Function.Bijective φ ∧ (∀ u v, G.Adj u v ↔ H.Adj (φ u) (φ v)) ∧ ∀ x, φ (b x) = c x

/-- `m` is `l(f, T)`: some extension of `f` has exactly `m` edges with a change, and none has fewer. -/
def HasScore {X V : Type*} (G : SimpleGraph V) (b : X → V) (f : X → Bool) (m : ℕ) : Prop :=
  (∃ g : V → Bool, (∀ x, g (b x) = f x) ∧
    Nat.card {e : Sym2 V // ∃ u v, e = s(u, v) ∧ G.Adj u v ∧ g u ≠ g v} = m) ∧
  ∀ g : V → Bool, (∀ x, g (b x) = f x) →
    m ≤ Nat.card {e : Sym2 V // ∃ u v, e = s(u, v) ∧ G.Adj u v ∧ g u ≠ g v}

/-- The claim for one `ε` and one `K`: for all `k ≥ K`, all leaf sets, all pairs of different trees. The sums run over
all functions `X → Bool` with score `k` on the first tree, each of them once. -/
def Claim.{u} (ε : ℝ) (K : ℕ) : Prop :=
  ∀ k : ℕ, K ≤ k → ∀ (X : Type u) [Fintype X] [DecidableEq X] (V W : Type) [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) (b : X → V) (c : X → W),
    IsBinaryTree G b → IsBinaryTree H c → ¬ Iso G b H c →
    (3 + ε) * (k : ℝ) ≤ (Fintype.card X : ℝ) →
    ∀ l l' : (X → Bool) → ℕ, (∀ f, HasScore G b f (l f)) → (∀ f, HasScore H c f (l' f)) →
      ∑ f : X → Bool with l f = k, l f < ∑ f : X → Bool with l f = k, l' f

/-! ### 2. It follows from the theorem under review -/

open Parsimony

/-- The tree of the project that belongs to `G` and `b`, with new names `Y` for the leaves. -/
def toPhylo {X V : Type*} {Y : Type} [Finite V] {V' : Type} (i : V' ≃ V) (e : Y ≃ X) (G : SimpleGraph V) (b : X → V)
    (h : IsBinaryTree G b) : PhyloTree Y :=
  have hc : ∀ v, ((G.comap i).neighborSet v).ncard = Nat.card {w // G.Adj (i v) w} := fun v =>
    Nat.card_congr (i.subtypeEquiv fun _ => Iff.rfl)
  have hr : ∀ v, v ∈ Set.range (fun y => i.symm (b (e y))) ↔ ∃ x, b x = i v := fun v =>
    ⟨fun ⟨y, hy⟩ => ⟨e y, by rw [← hy]; simp⟩, fun ⟨x, hx⟩ => ⟨e.symm x, by simp [hx]⟩⟩
  have iso : G.comap i ≃g G := ⟨i, Iff.rfl⟩
  { V := V'
    finite := Finite.of_equiv V i.symm
    graph := G.comap i
    isTree := by
      have hG : G.IsTree := 
        { preconnected := fun u v => h.joined u v, nonempty := h.nonempty, isAcyclic := fun v c => h.noCycle v c }
      exact iso.isTree_iff.2 hG
    leaf := fun y => i.symm (b (e y))
    leaf_injective := fun x y hxy => e.injective (h.labelsDiffer _ _ (i.symm.injective hxy))
    mem_range_leaf_iff := fun v => by rw [hc, hr]; exact h.leaves _
    binary := fun v hv => by rw [hc]; exact h.inner _ fun hx => hv ((hr v).2 hx) }

theorem toPhylo_score {X V : Type*} {Y : Type} [Finite V] {V' : Type} (i : V' ≃ V) (e : Y ≃ X) (G : SimpleGraph V)
    (b : X → V) (h : IsBinaryTree G b) (f : X → Bool) (m : ℕ) (hm : HasScore G b f m) :
    (toPhylo i e G b h).score (f ∘ e) = m := by
  have key : ∀ g : V → Bool, (toPhylo i e G b h).changes (g ∘ i) =
      Nat.card {x : Sym2 V // ∃ u v, x = s(u, v) ∧ G.Adj u v ∧ g u ≠ g v} := fun g => by
    let s2 : Sym2 V' ≃ Sym2 V := ⟨Sym2.map i, Sym2.map i.symm, fun x => by simp [Sym2.map_map], fun x => by simp [Sym2.map_map]⟩
    refine Nat.card_congr (s2.subtypeEquiv fun x => ?_)
    constructor
    · rintro ⟨u, v, he, ha, hn⟩
      exact ⟨i u, i v, by rw [he]; rfl, ha, hn⟩
    · rintro ⟨u, v, he, ha, hn⟩
      refine ⟨i.symm u, i.symm v, ?_, ?_, ?_⟩
      · apply s2.injective
        rw [he]
        exact (congrArg₂ (fun p q => s(p, q)) (i.apply_symm_apply u) (i.apply_symm_apply v)).symm
      · change G.Adj (i (i.symm u)) (i (i.symm v)); simpa using ha
      · change g (i (i.symm u)) ≠ g (i (i.symm v)); simpa using hn
  obtain ⟨⟨g, hg, hgm⟩, hmin⟩ := hm
  apply le_antisymm
  · rw [← hgm, ← key]
    exact PhyloTree.score_le fun y => by change g (i (i.symm (b (e y)))) = _; simp [hg]
  · obtain ⟨g', hg', hc⟩ := (toPhylo i e G b h).exists_changes_eq_score (f ∘ e)
    have h3 : (toPhylo i e G b h).changes ((fun v => g' (i.symm v)) ∘ i) = (toPhylo i e G b h).changes g' :=
      congrArg (toPhylo i e G b h).changes (funext fun v => congrArg g' (i.symm_apply_apply v))
    rw [← hc, ← h3, key]
    refine hmin _ fun x => ?_
    have := hg' (e.symm x)
    simpa [toPhylo] using this

/-- One number for all universes: it is taken from the theorem for leaf types in `Type`. -/
noncomputable def bound (ε : ℝ) (hε : 0 < ε) : ℕ := (PhyloTree.exists_isUniqueMPTree.{0} hε).choose

/-- **The claim holds**, with a number that depends on `ε` only. -/
theorem claim.{u} (ε : ℝ) (hε : 0 < ε) : Claim.{u} ε (bound ε hε) := by
  intro k hk X _ _ V W _ _ G H b c hG hH hne hn l l' hl hl'
  obtain ⟨p, ⟨i⟩⟩ := Finite.exists_equiv_fin V
  obtain ⟨q, ⟨j⟩⟩ := Finite.exists_equiv_fin W
  let e : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
  let T := toPhylo i.symm e G b hG
  let S := toPhylo j.symm e H c hH
  have hTS : ¬ T.Same S := by
    rintro ⟨φ, hφ⟩
    refine hne ⟨fun v => j.symm (φ (i v)), ?_, fun u v => ?_, fun x => ?_⟩
    · exact j.symm.bijective.comp (φ.bijective.comp i.bijective)
    · have := φ.map_adj_iff (v := i u) (w := i v)
      change H.Adj (j.symm (φ (i u))) (j.symm (φ (i v))) ↔ G.Adj (i.symm (i u)) (i.symm (i v)) at this
      simpa using this.symm
    · have := hφ (e.symm x)
      change φ (i (b (e (e.symm x)))) = j (c (e (e.symm x))) at this
      simp only [Equiv.apply_symm_apply] at this
      exact (congrArg j.symm this).trans (j.symm_apply_apply _)
  have main := (PhyloTree.exists_isUniqueMPTree.{0} hε).choose_spec k hk T (by simpa using hn) S hTS
  have hT : ∀ f : X → Bool, T.score (f ∘ e) = l f := fun f => toPhylo_score _ _ _ _ _ _ _ (hl f)
  have hS : ∀ f : X → Bool, S.score (f ∘ e) = l' f := fun f => toPhylo_score _ _ _ _ _ _ _ (hl' f)
  have conv : ∀ R : PhyloTree (Fin (Fintype.card X)),
      R.totalScore (T.alignment k) = ∑ f : X → Bool with l f = k, R.score (f ∘ e) := fun R => by
    unfold PhyloTree.totalScore
    symm
    refine sum_bij (fun f _ => f ∘ e) (fun f hf => ?_) (fun f _ g _ hfg => ?_) (fun f hf => ?_) fun _ _ => rfl
    · rw [PhyloTree.mem_alignment, hT]; exact (mem_filter.1 hf).2
    · funext x; simpa using congrFun hfg (e.symm x)
    · refine ⟨f ∘ e.symm, ?_, by funext x; simp⟩
      rw [mem_filter, ← hT]
      refine ⟨mem_univ _, ?_⟩
      have : (f ∘ e.symm) ∘ e = f := by funext x; simp
      rw [this]; exact PhyloTree.mem_alignment.1 hf
  rw [conv, conv] at main
  simpa only [hT, hS] using main

/-! ### 3. The hypotheses can be met -/

/-- The neighbour with the larger number in the caterpillar with the leaves `0, …, n - 1` and the inner vertices
`n, …, 2n - 3`: leaf `0` and leaf `1` hang on `n`, leaf `i` on `n + i - 1`, leaf `n - 1` on `2n - 3`. -/
def parent (n v : ℕ) : ℕ := if v = 0 then n else if v < n - 1 then n + v - 1 else if v = n - 1 then 2 * n - 3 else v + 1

def cat (n : ℕ) : SimpleGraph (Fin (2 * n - 2)) where
  Adj u v := (u.1 < v.1 ∧ parent n u = v) ∨ (v.1 < u.1 ∧ parent n v = u)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

theorem cat_card (n : ℕ) (hn : 4 ≤ n) (v : Fin (2 * n - 2)) :
    Nat.card {w // (cat n).Adj v w} = if v.1 < n then 1 else 3 := by
  have h : ∀ s : Finset (Fin (2 * n - 2)), (∀ w, (cat n).Adj v w ↔ w ∈ s) → Nat.card {w // (cat n).Adj v w} = #s :=
    fun s hs => by rw [Nat.card_congr (Equiv.subtypeEquivRight hs)]; simp
  obtain ⟨v, hv⟩ := v
  by_cases h1 : v < n
  · rw [h {⟨parent n v, by unfold parent; split_ifs <;> omega⟩}, card_singleton, ite_eq_left h1]
    rintro ⟨w, hw⟩
    simp only [cat, mem_singleton, Fin.mk.injEq, parent]
    split_ifs <;> omega
  · rw [ite_eq_right h1]
    have three : ∀ a b c : Fin (2 * n - 2), a.1 ≠ b.1 → a.1 ≠ c.1 → b.1 ≠ c.1 →
        (∀ w, (cat n).Adj ⟨v, hv⟩ w ↔ w.1 = a.1 ∨ w.1 = b.1 ∨ w.1 = c.1) →
        Nat.card {w // (cat n).Adj ⟨v, hv⟩ w} = 3 := fun a b c hab hac hbc hw => by
      rw [h {a, b, c} fun w => by rw [hw]; simp [Fin.ext_iff],
        card_eq_three.2 ⟨a, b, c, fun h => hab (h ▸ rfl), fun h => hac (h ▸ rfl), fun h => hbc (h ▸ rfl), rfl⟩]
    by_cases h2 : v = n
    · refine three ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨n + 1, by omega⟩ ?_ ?_ ?_ ?_ <;> try (simp only; omega)
      rintro ⟨w, hw⟩
      simp only [cat, parent]
      split_ifs <;> omega
    · by_cases h3 : v = 2 * n - 3
      · refine three ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ ⟨v - 1, by omega⟩ ?_ ?_ ?_ ?_ <;> try (simp only; omega)
        rintro ⟨w, hw⟩
        simp only [cat, parent]
        split_ifs <;> omega
      · refine three ⟨v - n + 1, by omega⟩ ⟨v - 1, by omega⟩ ⟨v + 1, by omega⟩ ?_ ?_ ?_ ?_ <;> try (simp only; omega)
        rintro ⟨w, hw⟩
        simp only [cat, parent]
        split_ifs <;> omega

theorem cat_reachable (n : ℕ) (hn : 4 ≤ n) (v : Fin (2 * n - 2)) :
    (cat n).Reachable v ⟨2 * n - 3, by omega⟩ := by
  induction v using WellFoundedGT.induction with
  | ind v ih =>
    by_cases hv : v.1 = 2 * n - 3
    · rw [show v = ⟨2 * n - 3, by omega⟩ from Fin.ext hv]
    · have h1 : v.1 < parent n v ∧ parent n v < 2 * n - 2 := by
        have := v.2
        unfold parent; split_ifs <;> omega
      have h2 : (cat n).Adj v ⟨parent n v, h1.2⟩ := Or.inl ⟨h1.1, rfl⟩
      exact h2.reachable.trans (ih _ h1.1)

theorem cat_isTree (n : ℕ) (hn : 4 ≤ n) : (cat n).IsTree := by
  classical
  have hconn : (cat n).Connected :=
    { preconnected := fun u v => (cat_reachable n hn u).trans (cat_reachable n hn v).symm
      nonempty := ⟨⟨0, by omega⟩⟩ }
  refine (SimpleGraph.isTree_iff_connected_and_card).2 ⟨hconn, ?_⟩
  -- the degree sum is n + 3 (n - 2) = 2 (2n - 3)
  have h1 := (cat n).sum_degrees_eq_twice_card_edges
  have h2 : ∀ v, (cat n).degree v = if v.1 < n then 1 else 3 := fun v => by
    rw [← cat_card n hn v, ← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]; rfl
  rw [sum_congr rfl fun v _ => h2 v, Fin.sum_univ_eq_sum_range (fun v => if v < n then 1 else 3)] at h1
  have h3 : ∑ v ∈ range (2 * n - 2), (if v < n then 1 else 3) = n + 3 * (n - 2) := by
    rw [show 2 * n - 2 = n + (n - 2) by omega, sum_range_add, sum_congr rfl fun v hv => ite_eq_left (mem_range.1 hv),
      sum_congr rfl fun v _ => ite_eq_right (by omega)]
    simp [mul_comm]
  rw [h3] at h1
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

/-- The caterpillar, its leaves named after a permutation. -/
def label (n : ℕ) (hn : 4 ≤ n) (σ : Equiv.Perm (Fin n)) (x : Fin n) : Fin (2 * n - 2) :=
  ⟨(σ x).1, by have := (σ x).2; omega⟩

theorem cat_isBinaryTree (n : ℕ) (hn : 4 ≤ n) (σ : Equiv.Perm (Fin n)) : IsBinaryTree (cat n) (label n hn σ) := by
  have hr : ∀ v, (∃ x, label n hn σ x = v) ↔ v.1 < n := fun v =>
    ⟨fun ⟨x, hx⟩ => hx ▸ (σ x).2, fun h => ⟨σ.symm ⟨v, h⟩, by simp [label]⟩⟩
  have ht := cat_isTree n hn
  refine ⟨ht.connected.nonempty, ht.connected.preconnected, fun v c => ht.isAcyclic c,
    fun x y h => σ.injective (Fin.ext (Fin.mk.inj h)), fun v => ?_, fun v hv => ?_⟩
  · rw [hr, cat_card n hn]; split_ifs with h <;> simp [h]
  · rw [hr] at hv; rw [cat_card n hn, ite_eq_right hv]

/-- Exchanging the names `1` and `2` gives a different tree: `0` and `1` are neighbours of one vertex in the first
tree only. -/
theorem cat_not_iso (n : ℕ) (hn : 4 ≤ n) : ¬ Iso (cat n) (label n hn 1) (cat n)
    (label n hn (Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩)) := by
  rintro ⟨φ, -, hadj, hlab⟩
  have h0 := hlab ⟨0, by omega⟩
  have h1 := hlab ⟨1, by omega⟩
  have e0 : label n hn (Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩) ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    simp [label, Equiv.swap_apply_def]
  have e1 : label n hn (Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩) ⟨1, by omega⟩ = ⟨2, by omega⟩ := by
    simp [label]
  rw [e0] at h0
  rw [e1] at h1
  have a0 : (cat n).Adj ⟨n, by omega⟩ (label n hn 1 ⟨0, by omega⟩) := by
    simp only [cat, label, parent, Equiv.Perm.one_apply]; split_ifs <;> omega
  have a1 : (cat n).Adj ⟨n, by omega⟩ (label n hn 1 ⟨1, by omega⟩) := by
    simp only [cat, label, parent, Equiv.Perm.one_apply]; split_ifs <;> omega
  have b0 := (hadj _ _).1 a0
  have b1 := (hadj _ _).1 a1
  rw [h0] at b0
  rw [h1] at b1
  obtain ⟨w, hw⟩ := φ ⟨n, by omega⟩
  simp only [cat, parent] at b0 b1
  split_ifs at b0 b1 <;> omega

/-- **Not empty.** For every `ε` and every `K` there are `k ≥ K`, a number `n ≥ (3 + ε) k` and two different binary
phylogenetic trees with `n` leaves. So the theorem says something for every `ε`, whatever its `K` is. -/
theorem hypotheses_can_be_met (ε : ℝ) (K : ℕ) : ∃ k n : ℕ, K ≤ k ∧ 1 ≤ k ∧ (3 + ε) * (k : ℝ) ≤ (Fintype.card (Fin n) : ℝ) ∧
    ∃ (G H : SimpleGraph (Fin (2 * n - 2))) (b c : Fin n → Fin (2 * n - 2)),
      IsBinaryTree G b ∧ IsBinaryTree H c ∧ ¬ Iso G b H c := by
  obtain ⟨n, hn⟩ := exists_nat_ge ((3 + ε) * ((K + 1 : ℕ) : ℝ))
  refine ⟨K + 1, n + 4, by omega, by omega, ?_, cat _, cat _, _, _, cat_isBinaryTree _ (by omega) 1,
    cat_isBinaryTree _ (by omega) (Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩), cat_not_iso _ (by omega)⟩
  rw [Fintype.card_fin]; push_cast at hn ⊢; linarith

#check @PhyloTree.exists_isUniqueMPTree
#print axioms PhyloTree.exists_isUniqueMPTree
#print axioms claim
#print axioms hypotheses_can_be_met

end Review28
