import Lean
import Parsimony.BelowFour

/-!
Reviewer's file for pull request 60. Not part of the build; run from `lean/` with
`lake env lean ../pruefungen/pr-060.lean`.

1. Fischer's definitions written down again without using `Parsimony.Model`, and the three theorems for them.
2. For every `n ≥ 4` two different trees with `n` leaves, so no theorem is empty.
3. The cells and tables are not vacuous checks: small changes are rejected.
4. Statements, all definitions below them, axioms (own walk through the proof terms, not the stored record).
-/

open Finset

namespace Pr060

universe u v w

/-! ### 1. Own definitions -/

/-- Unrooted binary phylogenetic `X`-tree: connected, one edge fewer than vertices, leaves (degree at most 1)
bijectively labelled, all other vertices of degree 3. -/
structure IsXTree {X : Type u} {V : Type v} (G : SimpleGraph V) (l : X → V) : Prop where
  finite : Finite V
  connected : G.Connected
  edges : Nat.card G.edgeSet + 1 = Nat.card V
  inj : Function.Injective l
  leaves : ∀ v, (∃ x, l x = v) ↔ Nat.card {w // G.Adj v w} ≤ 1
  inner : ∀ v, 2 ≤ Nat.card {w // G.Adj v w} → Nat.card {w // G.Adj v w} = 3

/-- Changing number. -/
noncomputable def ch {V : Type v} (G : SimpleGraph V) (g : V → Bool) : ℕ :=
  Nat.card {e : Sym2 V // e ∈ G.edgeSet ∧ ∃ u v, e = s(u, v) ∧ g u ≠ g v}

/-- `m` is the minimum of the changing number over all extensions of `f`. -/
def IsScore {X : Type u} {V : Type v} (G : SimpleGraph V) (l : X → V) (f : X → Bool) (m : ℕ) : Prop :=
  IsLeast {c | ∃ g : V → Bool, (∀ x, g (l x) = f x) ∧ c = ch G g} m

/-- Graph isomorphism that keeps the labels. -/
def Iso {X : Type u} {V : Type v} {W : Type w} (G : SimpleGraph V) (l : X → V) (H : SimpleGraph W) (l' : X → W) : Prop :=
  ∃ φ : V → W, Function.Bijective φ ∧ (∀ a b, G.Adj a b ↔ H.Adj (φ a) (φ b)) ∧ ∀ x, φ (l x) = l' x

open Classical in
/-- The claim in plain words for one `n = |X|` and one `k`. -/
def Claim (X : Type u) [Fintype X] (k : ℕ) : Prop :=
  ∀ (V : Type v) (W : Type w) (G : SimpleGraph V) (l : X → V) (H : SimpleGraph W) (l' : X → W),
    IsXTree G l → IsXTree H l' → ¬ Iso G l H l' →
    ∀ s s' : (X → Bool) → ℕ, (∀ f, IsScore G l f (s f)) → (∀ f, IsScore H l' f (s' f)) →
      ∑ f with s f = k, s f < ∑ f with s f = k, s' f

section transport
variable {X : Type u} {V : Type v} {G : SimpleGraph V} {l : X → V}

/-- An own tree, moved to vertices in `Type`, is one of the trees of the pull request. -/
noncomputable def toPhylo [Finite V] (h : IsXTree G l) : Parsimony.PhyloTree X :=
  have := h.finite
  let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
  have hdeg : ∀ v, ((G.comap e.symm).neighborSet v).ncard = Nat.card {w // G.Adj (e.symm v) w} := fun v => by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_congr (e.symm.subtypeEquiv fun w => Iff.rfl)
  { V := Fin (Nat.card V)
    finite := inferInstance
    graph := G.comap e.symm
    isTree := by
      have i : G.comap e.symm ≃g G := ⟨e.symm, Iff.rfl⟩
      rw [SimpleGraph.isTree_iff_connected_and_card]
      refine ⟨i.connected_iff.2 h.connected, ?_⟩
      rw [Nat.card_congr i.mapEdgeSet, h.edges, Nat.card_fin]
    leaf := e ∘ l
    leaf_injective := e.injective.comp h.inj
    mem_range_leaf_iff := fun v => by
      rw [hdeg, ← h.leaves]
      simp [Set.mem_range, ← Equiv.eq_symm_apply]
    binary := fun v hv => by
      rw [hdeg]
      apply h.inner
      by_contra hc
      obtain ⟨x, hx⟩ := (h.leaves (e.symm v)).2 (by omega)
      exact hv ⟨x, by simp [hx]⟩ }

/-- A bijection of the vertices gives one of the unordered pairs. -/
def sym2Congr {A : Type u} {B : Type v} (e : A ≃ B) : Sym2 A ≃ Sym2 B :=
  ⟨Sym2.map e, Sym2.map e.symm, fun x => by simp [Sym2.map_map], fun x => by simp [Sym2.map_map]⟩

theorem changes_toPhylo [Finite V] (h : IsXTree G l) (g : V → Bool) :
    (toPhylo h).changes (g ∘ (Finite.equivFin V).symm : Fin (Nat.card V) → Bool) = ch G g := by
  refine (Nat.card_coe_set_eq _).symm.trans ?_
  refine Nat.card_congr ((sym2Congr (Finite.equivFin V).symm).subtypeEquiv fun e => ?_)
  induction e with
  | _ a b =>
    refine (Parsimony.PhyloTree.mem_changeSet (T := toPhylo h) (u := a) (v := b)).trans ?_
    change G.Adj _ _ ∧ _ ↔ G.Adj _ _ ∧ _
    refine and_congr_right fun _ => ⟨fun hne => ⟨_, _, rfl, hne⟩, ?_⟩
    rintro ⟨u, v, huv, hne⟩
    rcases Sym2.eq_iff.1 huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simpa [h1, h2] using hne
    · simpa [h1, h2] using hne.symm

theorem score_toPhylo [Finite V] (h : IsXTree G l) {f : X → Bool} {m : ℕ} (hm : IsScore G l f m) : (toPhylo h).score f = m := by
  refine IsLeast.csInf_eq ?_
  suffices hset : {c | ∃ g, (toPhylo h).IsExtension f g ∧ (toPhylo h).changes g = c} =
      {c | ∃ g : V → Bool, (∀ x, g (l x) = f x) ∧ c = ch G g} by rw [hset]; exact hm
  ext c
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨g ∘ Finite.equivFin V, fun x => hg x, ?_⟩
    rw [← changes_toPhylo h]
    congr 1; funext x
    exact congrArg g ((Finite.equivFin V).apply_symm_apply x).symm
  · rintro ⟨g, hg, rfl⟩
    refine ⟨g ∘ (Finite.equivFin V).symm, fun x => ?_, changes_toPhylo h g⟩
    change g ((Finite.equivFin V).symm (Finite.equivFin V (l x))) = f x
    simpa using hg x

theorem iso_of_same [Finite V] {W : Type w} [Finite W] {H : SimpleGraph W} {l' : X → W} (h : IsXTree G l) (h' : IsXTree H l')
    (hs : (toPhylo h).Same (toPhylo h')) : Iso G l H l' := by
  obtain ⟨φ, hφ⟩ := hs
  let ψ : Fin (Nat.card V) ≃ Fin (Nat.card W) := φ.toEquiv
  refine ⟨(Finite.equivFin W).symm ∘ ψ ∘ Finite.equivFin V,
    ((Finite.equivFin W).symm.bijective.comp ψ.bijective).comp (Finite.equivFin V).bijective, fun a b => ?_, fun x => ?_⟩
  · have := φ.map_rel_iff' (a := Finite.equivFin V a) (b := Finite.equivFin V b)
    change H.Adj ((Finite.equivFin W).symm (ψ _)) ((Finite.equivFin W).symm (ψ _)) ↔
      G.Adj ((Finite.equivFin V).symm _) ((Finite.equivFin V).symm _) at this
    simpa using this.symm
  · have : ψ (Finite.equivFin V (l x)) = Finite.equivFin W (l' x) := hφ x
    simp [this]

end transport

theorem claim_of (X : Type u) [Fintype X] (k : ℕ)
    (h : ∀ T : Parsimony.PhyloTree X, T.IsUniqueMPTree (T.alignment k)) : Claim.{u, v, w} X k := by
  intro V W G l H l' hG hH hne s s' hs hs'
  have := hG.finite
  have := hH.finite
  have := h (toPhylo hG) (toPhylo hH) fun hc => hne (iso_of_same hG hH hc)
  have e1 : ∀ f, (toPhylo hG).score f = s f := fun f => score_toPhylo hG (hs f)
  have e2 : ∀ f, (toPhylo hH).score f = s' f := fun f => score_toPhylo hH (hs' f)
  simpa [Parsimony.PhyloTree.totalScore, Parsimony.PhyloTree.alignment, e1, e2] using this

/-- Statement 1. -/
theorem statement1 (X : Type u) [Fintype X] (k : ℕ) (hk : 1 ≤ k) (hn : 2 * Fintype.card X ≥ 7 * k + 400) :
    Claim.{u, v, w} X k :=
  claim_of X k fun T => T.isUniqueMPTree_of_seven_mul_add_le hk hn

/-- Statement 2. -/
theorem statement2 (X : Type u) [Fintype X] (k : ℕ) (hk : 1 ≤ k) (hn : 4 * Fintype.card X ≥ 15 * k + 520) :
    Claim.{u, v, w} X k :=
  claim_of X k fun T => T.isUniqueMPTree_of_fifteen_mul_add_le hk hn

/-- Statement 3. -/
theorem statement3 (X : Type u) [Fintype X] (k : ℕ) (hk : 1 ≤ k) (hn : 4 * Fintype.card X ≥ 13 * k + 2080) :
    Claim.{u, v, w} X k :=
  claim_of X k fun T => T.isUniqueMPTree_of_thirteen_mul_add_le hk hn

/-! ### 2. Two different trees for every `n ≥ 4`

Caterpillar: inner vertices `0 – 1 – … – m`, leaf `i` hangs at `min (i - 1) m`. It has `m + 3` leaves. -/

abbrev Vert (m : ℕ) := Fin (m + 3) ⊕ Fin (m + 1)

/-- The inner vertex at which a leaf hangs. -/
def at' (m : ℕ) (i : Fin (m + 3)) : Fin (m + 1) := ⟨min (i - 1) m, by omega⟩

def par (m : ℕ) : Vert m → Vert m
  | .inl i => .inr (at' m i)
  | .inr j => .inr ⟨j - 1, by omega⟩

def cat (m : ℕ) : SimpleGraph (Vert m) where
  Adj a b := a ≠ b ∧ (par m a = b ∨ par m b = a)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Distance to the root, the inner vertex 0. -/
def rk (m : ℕ) : Vert m → ℕ
  | .inl _ => m + 1
  | .inr j => j

theorem rk_par {m : ℕ} {a : Vert m} (h : a ≠ .inr 0) : rk m (par m a) < rk m a := by
  rcases a with i | j
  · simp only [rk, par, at']; omega
  · have : (j : ℕ) ≠ 0 := fun hc => h (congrArg _ (Fin.ext hc))
    simp only [rk, par]; omega

theorem adj_par {m : ℕ} {a : Vert m} (h : a ≠ .inr 0) : (cat m).Adj a (par m a) :=
  ⟨fun hc => absurd (rk_par h) (by rw [← hc]; exact lt_irrefl _), .inl rfl⟩

theorem cat_connected (m : ℕ) : (cat m).Connected := by
  have key : ∀ r, ∀ a : Vert m, rk m a = r → (cat m).Reachable a (.inr 0) := fun r => by
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro a ha
      by_cases h : a = .inr 0
      · rw [h]
      · exact (adj_par h).reachable.trans (ih _ (ha ▸ rk_par h) _ rfl)
  exact { preconnected := fun a b => (key _ a rfl).trans (key _ b rfl).symm, nonempty := ⟨.inr 0⟩ }

theorem cat_edges (m : ℕ) : Nat.card (cat m).edgeSet + 1 = Nat.card (Vert m) := by
  have hb : Function.Bijective (fun a : {a : Vert m // a ≠ .inr 0} =>
      (⟨s(a.1, par m a.1), adj_par a.2⟩ : (cat m).edgeSet)) := by
    constructor
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ h
      have h := congrArg Subtype.val h
      rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact Subtype.ext h1
      · have r1 := rk_par ha
        have r2 := rk_par hb
        have h1 : a = par m b := h1
        have h2 : par m a = b := h2
        rw [h2] at r1; rw [← h1] at r2; omega
    · rintro ⟨e, he⟩
      induction e with
      | _ a b =>
        have he : (cat m).Adj a b := he
        have root : par m (.inr 0) = .inr 0 := rfl
        rcases he.2 with h | h
        · exact ⟨⟨a, fun hc => he.1 (by rw [← h, hc, root])⟩, Subtype.ext (by simp [h])⟩
        · exact ⟨⟨b, fun hc => he.1 (by rw [← h, hc, root])⟩, Subtype.ext (by simp [h, Sym2.eq_swap])⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hb), Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have : 0 < Fintype.card (Vert m) := Fintype.card_pos_iff.2 ⟨.inr 0⟩
  omega

theorem adj_leaf {m : ℕ} {i : Fin (m + 3)} {b : Vert m} : (cat m).Adj (.inl i) b ↔ b = .inr (at' m i) := by
  constructor
  · rintro ⟨-, h | h⟩
    · exact h.symm
    · rcases b with j | j <;> simp [par] at h
  · rintro rfl; exact ⟨by simp, .inl rfl⟩

theorem card_leaf {m : ℕ} (i : Fin (m + 3)) : Nat.card {w // (cat m).Adj (.inl i) w} = 1 := by
  simp only [adj_leaf]; simp

theorem card_inner {m : ℕ} (j : Fin (m + 1)) : Nat.card {w // (cat m).Adj (.inr j) w} = 3 := by
  have h : ∃ a b c : Vert m, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ w, (cat m).Adj (.inr j) w ↔ w = a ∨ w = b ∨ w = c := by
    obtain ⟨j, hj⟩ := j
    refine ⟨if j = 0 then .inl ⟨0, by omega⟩ else .inr ⟨j - 1, by omega⟩, .inl ⟨j + 1, by omega⟩,
      if h : j = m then .inl ⟨m + 2, by omega⟩ else .inr ⟨j + 1, by omega⟩, ?_, ?_, ?_, ?_⟩
    · split_ifs <;> simp
    · split_ifs <;> simp
    · split_ifs <;> simp; omega
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩) <;> simp only [cat, par, at'] <;> split_ifs <;>
        simp [Fin.ext_iff] <;> omega
  obtain ⟨a, b, c, hab, hac, hbc, h⟩ := h
  have : {w | (cat m).Adj (.inr j) w} = {a, b, c} := by ext w; simp [h]
  change Nat.card ({w | (cat m).Adj (.inr j) w} : Set _) = 3
  rw [this, Nat.card_coe_set_eq]
  exact Set.ncard_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩

/-- The caterpillar with its leaves labelled through `σ`. -/
theorem cat_isXTree (m : ℕ) (σ : Equiv.Perm (Fin (m + 3))) : IsXTree (cat m) (fun i => .inl (σ i) : _ → Vert m) where
  finite := inferInstance
  connected := cat_connected m
  edges := cat_edges m
  inj := Sum.inl_injective.comp σ.injective
  leaves := by
    rintro (i | j)
    · rw [card_leaf]; exact ⟨fun _ => le_rfl, fun _ => ⟨σ.symm i, by simp⟩⟩
    · rw [card_inner]; simp
  inner := by
    rintro (i | j) h
    · rw [card_leaf] at h; omega
    · exact card_inner j

/-- With at least 4 leaves, exchanging the labels 1 and 2 gives a different tree. -/
theorem cat_not_iso (m : ℕ) (hm : 1 ≤ m) :
    ¬ Iso (cat m) (fun i => .inl i : Fin (m + 3) → Vert m) (cat m) (fun i => .inl (Equiv.swap 1 2 i)) := by
  rintro ⟨φ, -, hadj, hl⟩
  have h0 : (cat m).Adj (.inl 0) (.inr (at' m 0)) := adj_leaf.2 rfl
  have h1 : (cat m).Adj (.inl 1) (.inr (at' m 0)) := adj_leaf.2 (by simp [at'])
  rw [hadj, hl, adj_leaf] at h0 h1
  rw [h0] at h1
  have e0 : Equiv.swap (1 : Fin (m + 3)) 2 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [Fin.ext_iff, Nat.mod_eq_of_lt])
  rw [e0, Equiv.swap_apply_left] at h1
  simp [at', Nat.mod_eq_of_lt] at h1
  omega

/-- For every number of leaves from 4 on there are two different trees. -/
theorem exists_two_trees (n : ℕ) (hn : 4 ≤ n) : ∃ (V : Type) (G H : SimpleGraph V) (l l' : Fin n → V),
    IsXTree G l ∧ IsXTree H l' ∧ ¬ Iso G l H l' := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  exact ⟨_, _, _, _, _, cat_isXTree m 1, cat_isXTree m _, cat_not_iso m (by omega)⟩

/-- The least `n` for `k = 1`, and for each line a pair that `4n ≥ 17k + 48` does not cover. -/
example : 2 * 204 ≥ 7 * 1 + 400 ∧ 4 * 134 ≥ 15 * 1 + 520 ∧ 4 * 524 ≥ 13 * 1 + 2080 := by decide
example : (2 * 3700 ≥ 7 * 1000 + 400 ∧ ¬ 4 * 3700 ≥ 17 * 1000 + 48) ∧
    (4 * 3880 ≥ 15 * 1000 + 520 ∧ ¬ 4 * 3880 ≥ 17 * 1000 + 48) ∧
    (4 * 3770 ≥ 13 * 1000 + 2080 ∧ ¬ 4 * 3770 ≥ 17 * 1000 + 48) := by decide

open Classical in
/-- Statement 3 for these two trees: a strict inequality without any hypothesis about trees. -/
theorem caterpillars (m k : ℕ) (hk : 1 ≤ k) (hn : 4 * (m + 3) ≥ 13 * k + 2080) (s s' : (Fin (m + 3) → Bool) → ℕ)
    (hs : ∀ f, IsScore (cat m) (fun i => .inl i : Fin (m + 3) → Vert m) f (s f))
    (hs' : ∀ f, IsScore (cat m) (fun i => .inl (Equiv.swap 1 2 i) : Fin (m + 3) → Vert m) f (s' f)) :
    ∑ f with s f = k, s f < ∑ f with s f = k, s' f := by
  convert statement3 (Fin (m + 3)) k hk (by rwa [Fintype.card_fin]) _ _ _ _ _ _
    (cat_isXTree m 1) (cat_isXTree m _) (cat_not_iso m (by omega)) s s' hs hs'

/-! ### 3. Changed numbers are rejected by the kernel -/

section mutations
open Parsimony

/-- A wrong logarithm, a line that is too low, a table with one changed number. -/
example : logOK 2 1 45425 = false := by decide +kernel
example : sevenCells.all (fun C => C.ok ⟨2, 6, 400⟩) = false := by decide +kernel
example : fifteenCells.all (fun C => C.ok ⟨4, 14, 520⟩) = false := by decide +kernel
example : thirteenCells.all (fun C => C.ok ⟨4, 12, 2080⟩) = false := by decide +kernel
example : ({ RateTable.rate90 with num := RateTable.rate90.num + 5 } : RateTable).ok = false := by decide +kernel
example : ({ RateTable.rate75 with eps := 1000 * RateTable.rate75.eps } : RateTable).ok = false := by decide +kernel
example : ({ LogGrowth.up8 with g := LogGrowth.up8.g - 2 } : LogGrowth).okUp = false := by decide +kernel
example : ({ LogGrowth.down56 with g := LogGrowth.down56.g - 2 } : LogGrowth).okDown = false := by decide +kernel
example : chainOK (sevenCells.eraseIdx 3) = false := by decide +kernel

end mutations

end Pr060

/-! ### 4. Statements, definitions, axioms -/

section
open Lean

/-- Constants of a declaration; the value is followed for definitions, and for theorems if `proofs`. -/
def usedBy (proofs : Bool) (c : ConstantInfo) : Array Name :=
  c.type.getUsedConstants ++ match c with
    | .defnInfo v => v.value.getUsedConstants
    | .opaqueInfo v => v.value.getUsedConstants
    | .thmInfo v => if proofs then v.value.getUsedConstants else #[]
    | .inductInfo v => v.ctors.toArray
    | _ => #[]

partial def walk (env : Environment) (proofs : Bool) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | n :: r =>
    if seen.contains n then walk env proofs r seen
    else match env.find? n with
      | none => walk env proofs r (seen.insert (n ++ `MISSING))
      | some c => walk env proofs ((usedBy proofs c).toList ++ r) (seen.insert n)

def isOurs (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!.getRoot == `Parsimony
  | none => false

run_meta do
  let env ← getEnv
  for t in [``Parsimony.PhyloTree.isUniqueMPTree_of_seven_mul_add_le, ``Parsimony.PhyloTree.isUniqueMPTree_of_fifteen_mul_add_le,
      ``Parsimony.PhyloTree.isUniqueMPTree_of_thirteen_mul_add_le] do
    let st := walk env false (env.find? t).get!.type.getUsedConstants.toList {}
    let pf := walk env true [t] {}
    let ax := pf.toList.filter fun n => (env.find? n).any (· matches .axiomInfo _)
    let missing := pf.toList.filter fun n => (env.find? n).isNone
    logInfo m!"{t}\nproject constants below the statement: {st.toList.filter (isOurs env)}\naxioms in the statement: {
      st.toList.filter fun n => (env.find? n).any (· matches .axiomInfo _)}\nconstants below the proof: {pf.size}, {
      ""}of these in the project: {(pf.toList.filter (isOurs env)).length}, axioms: {ax}, missing: {missing}, {
      ""}compiled code or gaps: {pf.toList.filter fun n =>
        ["reduceBool", "reduceNat", "ofReduce", "trustCompiler", "sorryAx"].any fun w => (n.toString.splitOn w).length > 1}"
end

set_option pp.explicit true in
#print Parsimony.PhyloTree.IsUniqueMPTree
set_option pp.universes true in
#check @Parsimony.PhyloTree.isUniqueMPTree_of_seven_mul_add_le
#check @Parsimony.PhyloTree.isUniqueMPTree_of_fifteen_mul_add_le
#check @Parsimony.PhyloTree.isUniqueMPTree_of_thirteen_mul_add_le
#print axioms Parsimony.PhyloTree.isUniqueMPTree_of_seven_mul_add_le
#print axioms Parsimony.PhyloTree.isUniqueMPTree_of_fifteen_mul_add_le
#print axioms Parsimony.PhyloTree.isUniqueMPTree_of_thirteen_mul_add_le
#print axioms Pr060.statement1
#print axioms Pr060.statement2
#print axioms Pr060.statement3
#print axioms Pr060.exists_two_trees
#print axioms Pr060.caterpillars
