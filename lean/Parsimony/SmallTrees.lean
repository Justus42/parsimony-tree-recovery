module

public import Parsimony.BlockSum
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.List.Nodup

/-!
# A list of all trees with few leaves

A tree is written as an expression: it hangs from one leaf, the root, and the rest is a rooted binary tree (`RTree`).
Fitch's rule computes the score (`RTree.cost`). `exists_codes` says: up to numbering the leaves, the first of two trees is
in the list `firstTrees m`, and at the same time the second is in `allTrees`, a list of all trees.
-/

@[expose] public section

universe u

namespace Parsimony

/-- A rooted binary tree with names at its leaves. -/
inductive RTree (α : Type*) where
  | leaf : α → RTree α
  | node : RTree α → RTree α → RTree α

namespace RTree

variable {α β : Type*}

def leaves : RTree α → List α
  | leaf a => [a]
  | node l r => l.leaves ++ r.leaves

/-- The message to the root. -/
def msg (σ : α → Option Bool) : RTree α → Option Bool
  | leaf a => σ a
  | node l r => join (l.msg σ) (r.msg σ)

/-- The number of changes that Fitch's rule counts. -/
def num (σ : α → Option Bool) : RTree α → ℕ
  | leaf _ => 0
  | node l r => l.num σ + r.num σ + clash (l.msg σ) (r.msg σ)

/-- The score of the tree that arises if `e` hangs from a leaf with the state `s`. -/
def cost (s : Option Bool) (σ : α → Option Bool) (e : RTree α) : ℕ := e.num σ + clash s (e.msg σ)

def map (g : α → β) : RTree α → RTree β
  | leaf a => leaf (g a)
  | node l r => node (l.map g) (r.map g)

/-- Replace the leaf `x` by a cherry of `x` and `y`. -/
def split [DecidableEq α] (x y : α) : RTree α → RTree α
  | leaf a => if a = x then node (leaf x) (leaf y) else leaf a
  | node l r => node (l.split x y) (r.split x y)

theorem leaves_map (g : α → β) (e : RTree α) : (e.map g).leaves = e.leaves.map g := by
  induction e with
  | leaf a => rfl
  | node l r hl hr => simp [map, leaves, hl, hr]

theorem msg_map (g : α → β) {σ : β → Option Bool} {τ : α → Option Bool} {e : RTree α}
    (h : ∀ a ∈ e.leaves, σ (g a) = τ a) : (e.map g).msg σ = e.msg τ ∧ (e.map g).num σ = e.num τ := by
  induction e with
  | leaf a => exact ⟨h a (by simp [leaves]), rfl⟩
  | node l r hl hr =>
    obtain ⟨h1, h2⟩ := hl fun a ha => h a (by simp [leaves, ha])
    obtain ⟨h3, h4⟩ := hr fun a ha => h a (by simp [leaves, ha])
    exact ⟨by simp only [map, msg, h1, h3], by simp only [map, num, h1, h2, h3, h4]⟩

theorem leaves_ne_nil (e : RTree α) : e.leaves ≠ [] := by
  induction e with
  | leaf a => simp [leaves]
  | node l r hl hr => simp [leaves, hl]

theorem length_leaves_pos (e : RTree α) : 0 < e.leaves.length := List.length_pos_iff.2 e.leaves_ne_nil

theorem split_eval [DecidableEq α] {x y : α} (hxy : x ≠ y) (σ : α → Option Bool) (e : RTree {z : α // z ≠ y}) :
    ((e.map Subtype.val).split x y).msg σ = e.msg (PhyloTree.joinAt σ x y) ∧
      ((e.map Subtype.val).split x y).num σ =
        e.num (PhyloTree.joinAt σ x y) + e.leaves.count ⟨x, hxy⟩ * clash (σ x) (σ y) := by
  induction e with
  | leaf a =>
    by_cases ha : a.1 = x
    · obtain rfl : a = ⟨x, hxy⟩ := Subtype.ext ha
      simp [map, split, msg, num, PhyloTree.joinAt, leaves]
    · have : ¬ a = ⟨x, hxy⟩ := fun e => ha (congrArg Subtype.val e)
      simp [map, split, msg, num, PhyloTree.joinAt, leaves, ha, this]
  | node l r hl hr =>
    refine ⟨by simp only [map, split, msg, hl.1, hr.1], ?_⟩
    simp only [map, split, num, hl.1, hl.2, hr.1, hr.2, leaves, List.count_append]
    ring

theorem mem_leaves_split [DecidableEq α] {x y : α} (e : RTree α) (z : α) :
    z ∈ (e.split x y).leaves ↔ z ∈ e.leaves ∨ (z = y ∧ x ∈ e.leaves) := by
  induction e with
  | leaf a =>
    by_cases ha : a = x
    · simp [split, leaves, ha]
    · simp [split, leaves, ha, Ne.symm ha]
  | node l r hl hr => simp only [split, leaves, List.mem_append, hl, hr]; tauto

theorem nodup_leaves_split [DecidableEq α] {x y : α} {e : RTree α} (h : e.leaves.Nodup) (hy : y ∉ e.leaves) :
    (e.split x y).leaves.Nodup := by
  induction e with
  | leaf a =>
    by_cases ha : a = x
    · subst ha
      have : ¬ a = y := fun e => hy (by simp [leaves, e])
      simp [split, leaves, this]
    · simp [split, leaves, ha]
  | node l r hl hr =>
    simp only [leaves, List.nodup_append, List.mem_append, not_or] at h hy ⊢
    refine List.nodup_append.2 ⟨hl h.1 hy.1, hr h.2.1 hy.2, ?_⟩
    intro a ha b hb hab
    subst hab
    rw [mem_leaves_split] at ha hb
    rcases ha with ha | ⟨rfl, ha⟩ <;> rcases hb with hb | ⟨hb', hb⟩
    · exact h.2.2 a ha a hb rfl
    · exact hy.1 (hb' ▸ ha)
    · exact hy.2 hb
    · exact h.2.2 x ha x hb rfl

/-! ## Every tree has such an expression -/

end RTree

namespace PhyloTree

open RTree

/-- `e` is an expression for `T`, hanging from the leaf `y₀`. -/
structure Code {Y : Type u} (T : PhyloTree Y) (y₀ : Y) (e : RTree Y) : Prop where
  nodup : e.leaves.Nodup
  mem : ∀ y, y ∈ e.leaves ↔ y ≠ y₀
  score : ∀ σ, T.partialScore σ = e.cost (σ y₀) σ

theorem Code.of_contract_root {Y : Type u} [DecidableEq Y] {T : PhyloTree Y} {x y : Y} {p : T.V} (h : T.IsCherry x y p)
    {e : RTree {z : Y // z ≠ y}} (he : (contract h).Code ⟨x, h.ne⟩ e) :
    T.Code x (.node (.leaf y) (e.map Subtype.val)) := by
  refine ⟨?_, fun z => ?_, fun σ => ?_⟩
  · simp only [leaves, leaves_map, List.singleton_append, List.nodup_cons]
    exact ⟨by simp, he.nodup.map Subtype.val_injective⟩
  · simp only [leaves, leaves_map, List.singleton_append, List.mem_cons, List.mem_map]
    constructor
    · rintro (rfl | ⟨w, hw, rfl⟩)
      · exact h.ne.symm
      · exact fun e => (he.mem w).1 hw (Subtype.ext e)
    · intro hz
      by_cases hzy : z = y
      · exact .inl hzy
      · exact .inr ⟨⟨z, hzy⟩, (he.mem _).2 fun e => hz (congrArg Subtype.val e), rfl⟩
  · have h1 := msg_map (Subtype.val : {z : Y // z ≠ y} → Y) (σ := σ) (τ := joinAt σ x y) (e := e) fun a ha => by
      have : a.1 ≠ x := fun e => (he.mem a).1 ha (Subtype.ext e)
      simp [joinAt, this]
    rw [partialScore_contract h, he.score]
    simp only [cost, num, msg, h1.1, h1.2]
    have h2 : joinAt σ x y ⟨x, h.ne⟩ = join (σ x) (σ y) := by simp [joinAt]
    rw [h2]
    have := clash_join (e.msg (joinAt σ x y)) (σ x) (σ y)
    have h3 := clash_join (σ x) (σ y) (e.msg (joinAt σ x y))
    have h4 : ∀ a b c : Option Bool, clash a b + clash (join a b) c = clash b c + clash a (join b c) := by decide
    have := h4 (σ x) (σ y) (e.msg (joinAt σ x y))
    omega

theorem Code.of_contract {Y : Type u} [DecidableEq Y] {T : PhyloTree Y} {x y y₀ : Y} {p : T.V} (h : T.IsCherry x y p)
    (hx : y₀ ≠ x) (hy : y₀ ≠ y) {e : RTree {z : Y // z ≠ y}} (he : (contract h).Code ⟨y₀, hy⟩ e) :
    T.Code y₀ ((e.map Subtype.val).split x y) := by
  have hmem : ∀ z, z ∈ (e.map Subtype.val).leaves ↔ z ≠ y₀ ∧ z ≠ y := fun z => by
    rw [leaves_map, List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨fun e => (he.mem w).1 hw (Subtype.ext e), w.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨z, h2⟩, (he.mem _).2 fun e => h1 (congrArg Subtype.val e), rfl⟩
  refine ⟨nodup_leaves_split ?_ fun h => ((hmem y).1 h).2 rfl, fun z => ?_, fun σ => ?_⟩
  · rw [leaves_map]; exact he.nodup.map Subtype.val_injective
  · rw [mem_leaves_split, hmem, hmem]
    constructor
    · rintro (h1 | ⟨rfl, -⟩)
      · exact h1.1
      · exact hy.symm
    · intro hz
      by_cases hzy : z = y
      · exact .inr ⟨hzy, hx.symm, h.ne⟩
      · exact .inl ⟨hz, hzy⟩
  · obtain ⟨h1, h2⟩ := split_eval h.ne σ e
    have h3 : e.leaves.count ⟨x, h.ne⟩ = 1 :=
      List.count_eq_one_of_mem he.nodup ((he.mem _).2 fun e => hx (congrArg Subtype.val e).symm)
    rw [partialScore_contract h, he.score]
    simp only [cost, h1, h2, h3]
    have h4 : joinAt σ x y ⟨y₀, hy⟩ = σ y₀ := by simp [joinAt, hx]
    rw [h4]; ring

theorem exists_code : ∀ (n : ℕ) {Y : Type u} [Fintype Y] (T : PhyloTree Y) (y₀ : Y), Fintype.card Y = n + 2 →
    ∃ e, T.Code y₀ e
  | 0, Y, _, T, y₀, hn => by
    classical
    have : Nontrivial Y := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    obtain ⟨y, hy⟩ := exists_ne y₀
    refine ⟨.leaf y, by simp [leaves], fun z => ?_, fun σ => ?_⟩
    · simp only [leaves, List.mem_singleton]
      refine ⟨fun e => e ▸ hy, fun hz => ?_⟩
      by_contra hzy
      have h3 : ({y₀, y, z} : Finset Y).card = 3 := Finset.card_eq_three.2 ⟨_, _, _, hy.symm, Ne.symm hz, Ne.symm hzy, rfl⟩
      have := Finset.card_le_univ ({y₀, y, z} : Finset Y)
      omega
    · rw [partialScore_of_card_eq_two (by omega) hy.symm]
      simp [cost, num, msg]
  | n + 1, Y, _, T, y₀, hn => by
    classical
    obtain ⟨x, y, p, h⟩ := T.exists_isCherry (by omega)
    have key : ∀ {x y : Y} {p : T.V}, T.IsCherry x y p → y₀ ≠ y → ∃ e, T.Code y₀ e := by
      intro x y p h hy
      have hcard := card_ne_add_one y
      obtain ⟨e, he⟩ := exists_code n (contract h) ⟨y₀, hy⟩ (by omega)
      by_cases hx : y₀ = x
      · subst hx; exact ⟨_, Code.of_contract_root h he⟩
      · exact ⟨_, Code.of_contract h hx hy he⟩
    by_cases hy : y₀ = y
    · exact key h.symm (hy ▸ h.ne.symm)
    · exact key h hy

/-- A tree with at least three leaves hangs from a leaf of a cherry. -/
theorem exists_code_cherry {Y : Type u} [Fintype Y] (T : PhyloTree Y) (hY : 3 ≤ Fintype.card Y) :
    ∃ y₀ y₁ e, T.Code y₀ (.node (.leaf y₁) e) := by
  classical
  obtain ⟨x, y, p, h⟩ := T.exists_isCherry hY
  have hcard := card_ne_add_one y
  obtain ⟨e, he⟩ := exists_code (Fintype.card Y - 3) (contract h) ⟨x, h.ne⟩ (by omega)
  exact ⟨_, _, _, Code.of_contract_root h he⟩

end PhyloTree

/-! ## The lists -/

namespace RTree

variable {α β : Type*}

/-- All pairs of a tree from the first and a tree from the second list. -/
def nodes (l r : List (RTree ℕ)) : List (RTree ℕ) := l.flatMap fun a => r.map fun b => node a b

theorem mem_nodes {l r : List (RTree ℕ)} {a b : RTree ℕ} (ha : a ∈ l) (hb : b ∈ r) : node a b ∈ nodes l r :=
  List.mem_flatMap.2 ⟨a, ha, List.mem_map.2 ⟨b, hb, rfl⟩⟩

/-- All rooted trees with the leaves `s, s + 1, …, s + n - 1` in this order in which the left part is never the larger one. -/
def ordered : ℕ → ℕ → ℕ → List (RTree ℕ)
  | 0, _, _ => []
  | fuel + 1, s, n => if n = 1 then [leaf s] else
      (List.range (n / 2)).flatMap fun a => nodes (ordered fuel s (a + 1)) (ordered fuel (s + (a + 1)) (n - (a + 1)))

/-- All ways to split a list in two. -/
def splits : List ℕ → List (List ℕ × List ℕ)
  | [] => [([], [])]
  | a :: L => (splits L).flatMap fun p => [(a :: p.1, p.2), (p.1, a :: p.2)]

/-- All rooted trees with the leaves in the list, up to exchanging left and right. -/
def allTrees : ℕ → List ℕ → List (RTree ℕ)
  | 0, _ => []
  | _ + 1, [] => []
  | _ + 1, [a] => [leaf a]
  | fuel + 1, a :: L => (splits L).flatMap fun p => nodes (allTrees fuel (a :: p.1)) (allTrees fuel p.2)

/-- Both expressions have the same messages and numbers of changes for all states of the leaves. -/
def Equiv (e e' : RTree α) : Prop := ∀ σ, e.msg σ = e'.msg σ ∧ e.num σ = e'.num σ

theorem Equiv.cost {e e' : RTree α} (h : e.Equiv e') (s σ) : e.cost s σ = e'.cost s σ := by
  rw [RTree.cost, RTree.cost, (h σ).1, (h σ).2]

theorem Equiv.trans {e e' e'' : RTree α} (h : e.Equiv e') (h' : e'.Equiv e'') : e.Equiv e'' := fun σ =>
  ⟨(h σ).1.trans (h' σ).1, (h σ).2.trans (h' σ).2⟩

theorem Equiv.node {a a' b b' : RTree α} (ha : a.Equiv a') (hb : b.Equiv b') : (RTree.node a b).Equiv (.node a' b') :=
  fun σ => ⟨by simp only [msg, (ha σ).1, (hb σ).1], by simp only [num, (ha σ).1, (hb σ).1, (ha σ).2, (hb σ).2]⟩

theorem Equiv.swap (a b : RTree α) : (RTree.node a b).Equiv (.node b a) := fun σ =>
  ⟨by simp only [msg]; exact join_comm _ _, by simp only [num, clash_comm (a.msg σ)]; omega⟩

theorem mem_splits (P : ℕ → Prop) [DecidablePred P] : ∀ L : List ℕ, (L.filter (P ·), L.filter (¬ P ·)) ∈ splits L
  | [] => by simp [splits]
  | a :: L => by
    refine List.mem_flatMap.2 ⟨_, mem_splits P L, ?_⟩
    by_cases h : P a <;> simp [h]

/-- The list `allTrees` is complete. -/
theorem exists_mem_allTrees : ∀ (fuel : ℕ) (e : RTree ℕ) (L : List ℕ), L.length ≤ fuel → L.Nodup → e.leaves.Perm L →
    ∃ e' ∈ allTrees fuel L, e.Equiv e'
  | 0, e, L, hL, _, hp => by
    have := e.length_leaves_pos
    rw [hp.length_eq] at this
    omega
  | fuel + 1, .leaf a, L, _, _, hp => by
    obtain rfl : L = [a] := by simpa [leaves] using hp.symm
    exact ⟨leaf a, by simp [allTrees], fun σ => ⟨rfl, rfl⟩⟩
  | fuel + 1, .node l r, [], _, _, hp => absurd hp.eq_nil (leaves_ne_nil _)
  | fuel + 1, .node l r, [a], _, _, hp => by
    have h1 := hp.length_eq
    have h2 := l.length_leaves_pos
    have h3 := r.length_leaves_pos
    simp only [leaves, List.length_append, List.length_singleton] at h1
    omega
  | fuel + 1, .node l r, a :: b :: L, hL, hnd, hp => by
    have key : ∀ l r : RTree ℕ, (l.leaves ++ r.leaves).Perm (a :: b :: L) → a ∈ l.leaves →
        ∃ e' ∈ allTrees (fuel + 1) (a :: b :: L), (node l r).Equiv e' := by
      intro l r hp ha
      have hnd' : (l.leaves ++ r.leaves).Nodup := hp.nodup_iff.2 hnd
      have hdis := (List.nodup_append.1 hnd').2.2
      have hl : l.leaves.Perm (a :: (b :: L).filter (· ∈ l.leaves)) := by
        have h1 := hp.filter (· ∈ l.leaves)
        rw [List.filter_append, List.filter_eq_self.2 (by simp), List.filter_eq_nil_iff.2 (by
          intro c hc; simpa using fun h => hdis c h c hc rfl), List.append_nil, List.filter_cons_of_pos (by simpa using ha)] at h1
        exact h1
      have hr : r.leaves.Perm ((b :: L).filter (¬ · ∈ l.leaves)) := by
        have h1 := hp.filter (¬ · ∈ l.leaves)
        rw [List.filter_append, List.filter_eq_nil_iff.2 (by simp), List.filter_eq_self.2 (by
          intro c hc; simpa using fun h => hdis c h c hc rfl), List.nil_append, List.filter_cons_of_neg (by simpa using ha)] at h1
        exact h1
      have hlen := hp.length_eq
      have h2 := l.length_leaves_pos
      have h3 := r.length_leaves_pos
      rw [List.length_append] at hlen
      have hnd1 := hl.nodup_iff.1 (List.nodup_append.1 hnd').1
      have hnd2 := hr.nodup_iff.1 (List.nodup_append.1 hnd').2.1
      obtain ⟨l', hl', el⟩ := exists_mem_allTrees fuel l _ (by rw [← hl.length_eq]; omega) hnd1 hl
      obtain ⟨r', hr', er⟩ := exists_mem_allTrees fuel r _ (by rw [← hr.length_eq]; omega) hnd2 hr
      exact ⟨node l' r', List.mem_flatMap.2 ⟨_, mem_splits (· ∈ l.leaves) (b :: L), mem_nodes hl' hr'⟩, el.node er⟩
    have hp : (l.leaves ++ r.leaves).Perm (a :: b :: L) := hp
    rcases List.mem_append.1 (hp.mem_iff.2 (List.mem_cons_self (a := a))) with ha | ha
    · exact key l r hp ha
    · obtain ⟨e', h1, h2⟩ := key r l (List.perm_append_comm.trans hp) ha
      exact ⟨e', h1, (Equiv.swap l r).trans h2⟩

/-- Exchange left and right so that the left part is never the larger one. -/
theorem exists_ordered : ∀ (fuel : ℕ) (e : RTree α), e.leaves.length ≤ fuel → ∃ e' : RTree α, e.Equiv e' ∧
    e'.leaves.Perm e.leaves ∧ ∀ (g : α → ℕ) (s : ℕ), e'.leaves.map g = List.range' s e.leaves.length →
      e'.map g ∈ ordered fuel s e.leaves.length
  | 0, e, h => absurd e.length_leaves_pos (by omega)
  | fuel + 1, .leaf a, _ => ⟨.leaf a, fun σ => ⟨rfl, rfl⟩, .refl _, fun g s h => by
      have : g a = s := by simpa [leaves] using h
      simp [ordered, map, leaves, this]⟩
  | fuel + 1, .node l r, h => by
    have h2 := l.length_leaves_pos
    have h3 := r.length_leaves_pos
    simp only [leaves, List.length_append] at h
    obtain ⟨l', el, pl, ml⟩ := exists_ordered fuel l (by omega)
    obtain ⟨r', er, pr, mr⟩ := exists_ordered fuel r (by omega)
    have key : ∀ {l r l' r' : RTree α}, 0 < l.leaves.length → l.leaves.length ≤ r.leaves.length →
        l'.leaves.Perm l.leaves →
        (∀ (g : α → ℕ) (s : ℕ), l'.leaves.map g = List.range' s l.leaves.length → l'.map g ∈ ordered fuel s l.leaves.length) →
        (∀ (g : α → ℕ) (s : ℕ), r'.leaves.map g = List.range' s r.leaves.length → r'.map g ∈ ordered fuel s r.leaves.length) →
        ∀ (g : α → ℕ) (s : ℕ), (node l' r').leaves.map g = List.range' s (l.leaves.length + r.leaves.length) →
          (node l' r').map g ∈ ordered (fuel + 1) s (l.leaves.length + r.leaves.length) := by
      intro l r l' r' h2 hle pl ml mr g s hs
      rw [leaves, List.map_append, ← List.range'_append_1] at hs
      obtain ⟨e1, e2⟩ := List.append_inj hs (by simp [pl.length_eq])
      rw [ordered, ite_eq_right (by omega)]
      refine List.mem_flatMap.2 ⟨l.leaves.length - 1, List.mem_range.2 (by omega), ?_⟩
      rw [show l.leaves.length - 1 + 1 = l.leaves.length by omega,
        show l.leaves.length + r.leaves.length - l.leaves.length = r.leaves.length by omega]
      exact mem_nodes (ml g s e1) (mr g _ e2)
    simp only [leaves, List.length_append]
    rcases Nat.le_total l.leaves.length r.leaves.length with hle | hle
    · exact ⟨node l' r', el.node er, by simp only [leaves]; exact pl.append pr, key h2 hle pl ml mr⟩
    · refine ⟨node r' l', (Equiv.swap l r).trans (er.node el), ?_, ?_⟩
      · simp only [leaves]; exact (pr.append pl).trans List.perm_append_comm
      · rw [Nat.add_comm]; exact key h3 hle pr mr ml

end RTree

/-- Up to the numbers of the leaves, these are all trees with `m` leaves, hanging from a leaf of a cherry. -/
def firstTrees (m : ℕ) : List (RTree ℕ) := RTree.nodes [.leaf 1] (RTree.ordered m 2 (m - 2))

/-- Two trees with `m` leaves: the leaves can be numbered so that both are in the lists. -/
theorem exists_codes {m : ℕ} (hm : 3 ≤ m) {Y : Type u} [Fintype Y] [DecidableEq Y] (T S : PhyloTree Y)
    (hY : Fintype.card Y = m) : ∃ (ν : Fin m ≃ Y), ∃ eT ∈ firstTrees m, ∃ eS ∈ RTree.allTrees m (List.range' 1 (m - 1)),
      ∀ σ : ℕ → Option Bool, ∀ τ : Y → Option Bool, (∀ i : Fin m, τ (ν i) = σ i) →
        T.partialScore τ = eT.cost (σ 0) σ ∧ S.partialScore τ = eS.cost (σ 0) σ := by
  obtain ⟨y₀, y₁, e, hT⟩ := T.exists_code_cherry (by omega)
  obtain ⟨eS, hS⟩ := PhyloTree.exists_code (m - 2) S y₀ (by omega)
  obtain ⟨e', h1, h2, h3⟩ := RTree.exists_ordered m e (by
    have h4 := hT.nodup
    simp only [RTree.leaves, List.singleton_append] at h4
    have := h4.of_cons.length_le_card
    omega)
  -- the leaves in their new order
  let L : List Y := y₀ :: y₁ :: e'.leaves
  have hmemL : ∀ y, y ∈ L := fun y => by
    by_cases hy : y = y₀
    · simp [L, hy]
    · have := (hT.mem y).2 hy
      simp only [RTree.leaves, List.singleton_append, List.mem_cons] at this
      simp only [L, List.mem_cons, h2.mem_iff]
      exact .inr this
  have hnd : L.Nodup := by
    have h4 := hT.nodup
    simp only [RTree.leaves, List.singleton_append] at h4
    have h5 : (y₁ :: e'.leaves).Nodup := ((h2.cons y₁).nodup_iff).2 h4
    refine List.nodup_cons.2 ⟨fun hy => ?_, h5⟩
    have h6 : y₀ ∈ (RTree.node (.leaf y₁) e).leaves := by
      simp only [RTree.leaves, List.singleton_append]; exact ((h2.cons y₁).mem_iff).1 hy
    exact (hT.mem y₀).1 h6 rfl
  have hlen : L.length = m := by
    rw [← hY, ← Fintype.card_fin L.length]
    exact Fintype.card_congr (List.Nodup.getEquivOfForallMemList L hnd hmemL)
  let g : Y → ℕ := fun y => L.idxOf y
  have hgL : L.map g = List.range' 0 m := by
    refine List.ext_getElem (by simp [hlen]) fun i h4 h5 => ?_
    rw [List.length_map] at h4
    simp [g, hnd.idxOf_getElem]
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  simp only [L, List.map_cons, List.range'_succ, List.cons.injEq] at hgL
  obtain ⟨g0, g1, g2⟩ := hgL
  have hel : e.leaves.length = m := by
    have := congrArg List.length g2
    simpa [h2.length_eq] using this
  have hperm : (eS.map g).leaves.Perm (List.range' 1 (m + 2 - 1)) := by
    rw [RTree.leaves_map, show m + 2 - 1 = m + 1 by omega, List.range'_succ, ← g2]
    change (eS.leaves.map g).Perm ((0 + 1) :: e'.leaves.map g)
    rw [← g1, ← List.map_cons]
    refine List.Perm.map g ((List.perm_ext_iff_of_nodup hS.nodup hnd.of_cons).2 fun y => ?_)
    rw [hS.mem]
    constructor
    · intro hy
      exact (List.mem_cons.1 (hmemL y)).resolve_left hy
    · rintro hy rfl
      exact (List.nodup_cons.1 hnd).1 hy
  obtain ⟨eS', hS1, hS2⟩ := RTree.exists_mem_allTrees (m + 2) _ _ (by simp) List.nodup_range' hperm
  refine ⟨(finCongr hlen.symm).trans (hnd.getEquivOfForallMemList L hmemL), _,
    RTree.mem_nodes (a := .leaf 1) (by simp) (hel ▸ h3 g 2 (by rw [g2, hel])), eS', hS1, fun σ τ hστ => ?_⟩
  have hτ : ∀ y, σ (g y) = τ y := fun y => by
    have hi : L.idxOf y < m + 2 := hlen ▸ List.idxOf_lt_length_of_mem (hmemL y)
    have := hστ ⟨L.idxOf y, hi⟩
    rw [← this]
    congr 1
    simp
  have hm1 := RTree.msg_map g (σ := σ) (τ := τ) (e := e') fun a _ => hτ a
  have hm2 := RTree.msg_map g (σ := σ) (τ := τ) (e := eS) fun a _ => hτ a
  have h0 : σ 0 = τ y₀ := by rw [← hτ, g0]
  have h1' : σ 1 = τ y₁ := by rw [← hτ, g1]
  constructor
  · rw [hT.score]
    simp only [RTree.cost, RTree.msg, RTree.num, hm1.1, hm1.2, h0, h1', (h1 τ).1, (h1 τ).2]
  · rw [hS.score, ← hS2.cost]
    simp only [RTree.cost, hm2.1, hm2.2, h0]

end Parsimony
