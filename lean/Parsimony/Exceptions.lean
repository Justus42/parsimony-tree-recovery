module

public import Parsimony.Gadget
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Counting characters with few raising or many lowering flips

`gadgetSum_le_of_points`: finitely many functions of a message and a state, such that merging two of them never leaves
their convex hull, up to making values smaller. Then a sum over all partial characters is bounded for all trees at
once. The induction goes over cherries.

`GrowthTable` holds such functions as natural numbers, `GrowthTable.ok` is a finite check for the kernel, and
`GrowthTable.sum_le` bounds the sum of `z ^ score * u ^ up * w ^ down` by `cap * G ^ n`. Markov's inequality gives
`GrowthTable.card_up_le` and `GrowthTable.card_down_le`. Paper proof: `schranke-3-5k/BEWEIS.md`, section 3.
-/

@[expose] public section

namespace Parsimony.PhyloTree

open Finset

section Points

variable {z : ℝ} {P : ℕ → Option Bool → Option Bool → ℝ} {N : ℕ} {C : ℝ}

/-- The sum is linear in the function at one leaf. -/
theorem gadgetSum_slot_le {X : Type*} [Fintype X] [DecidableEq X] (hz : 0 ≤ z) (T : PhyloTree X)
    {G : X → Option Bool → Option Bool → ℝ} (hG : ∀ x p r, 0 ≤ G x p r) (x : X) (L : List (ℕ × ℝ))
    (hL : ∀ l ∈ L, 0 ≤ l.2) (hx : ∀ p r, G x p r ≤ (L.map fun l => l.2 * P l.1 p r).sum)
    (h : ∀ l ∈ L, T.gadgetSum z (Function.update G x (P l.1)) ≤ C) :
    T.gadgetSum z G ≤ (L.map Prod.snd).sum * C := by
  let R : (X → Option Bool) → ℝ := fun f =>
    (∏ j : {j // j ≠ x}, G j.1 (T.message f j.1) (f j.1)) * z ^ T.partialScore f
  have hR : ∀ f, 0 ≤ R f := fun f => mul_nonneg (prod_nonneg fun _ _ => hG _ _ _) (pow_nonneg hz _)
  have h1 : ∀ H, T.gadgetSum z (Function.update G x H) = ∑ f, H (T.message f x) (f x) * R f := fun H => by
    refine sum_congr rfl fun f _ => ?_
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ x, Function.update_self, mul_assoc]
    congr 2
    exact prod_congr rfl fun j _ => by rw [Function.update_of_ne j.2]
  have h2 : ∀ L : List (ℕ × ℝ), (∀ l ∈ L, 0 ≤ l.2) → (∀ l ∈ L, T.gadgetSum z (Function.update G x (P l.1)) ≤ C) →
      ∑ f, (L.map fun l => l.2 * P l.1 (T.message f x) (f x)).sum * R f ≤ (L.map Prod.snd).sum * C := fun L => by
    induction L with
    | nil => intro _ _; simp
    | cons l L ih =>
      intro h3 h4
      have h5 := ih (fun l hl => h3 l (List.mem_cons_of_mem _ hl)) fun l hl => h4 l (List.mem_cons_of_mem _ hl)
      have h6 := mul_le_mul_of_nonneg_left (h4 l List.mem_cons_self) (h3 l List.mem_cons_self)
      rw [h1, mul_sum] at h6
      simp only [List.map_cons, List.sum_cons, add_mul, sum_add_distrib, mul_assoc]
      exact add_le_add h6 h5
  have h3 := h1 (G x)
  rw [Function.update_eq_self] at h3
  rw [h3]
  exact (sum_le_sum fun f _ => mul_le_mul_of_nonneg_right (hx _ _) (hR f)).trans (h2 L hL h)

/-- **Finitely many points are enough.** -/
theorem gadgetSum_le_of_points (hz : 0 ≤ z) (hP : ∀ l p r, 0 ≤ P l p r) (hC : 0 ≤ C)
    (hstep : ∀ i < N, ∀ j < N, ∃ L : List (ℕ × ℝ), (∀ l ∈ L, l.1 < N ∧ 0 ≤ l.2) ∧ (L.map Prod.snd).sum ≤ 1 ∧
      ∀ p r, merge z (P i) (P j) p r ≤ (L.map fun l => l.2 * P l.1 p r).sum)
    (hbase : ∀ i < N, ∀ j < N, ∑ r, ∑ s, P i r s * P j s r * z ^ clash s r ≤ C) (n : ℕ) :
    ∀ {X : Type*} [Fintype X] [DecidableEq X] (T : PhyloTree X), Fintype.card X = n + 2 →
      ∀ i : X → ℕ, (∀ x, i x < N) → T.gadgetSum z (fun x => P (i x)) ≤ C := by
  induction n with
  | zero =>
    intro X _ _ T hX i hi
    have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    obtain ⟨x, y, hne⟩ := exists_pair_ne X
    have hu : (univ : Finset X) = {x, y} := by
      refine (eq_of_subset_of_card_le (subset_univ _) ?_).symm
      rw [card_univ, hX, card_pair hne]
    let e := Equiv.funSplitAt y (Option Bool)
    have : Unique {j // j ≠ y} :=
      { default := ⟨x, hne⟩
        uniq := fun j => Subtype.ext (by
          have := mem_univ j.1
          rw [hu] at this
          simpa [j.2] using this) }
    refine le_trans (le_of_eq ?_) (hbase (i x) (hi x) (i y) (hi y))
    rw [gadgetSum, ← e.symm.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun r _ => ?_
    rw [← (Equiv.funUnique {j // j ≠ y} (Option Bool)).symm.sum_comp]
    refine sum_congr rfl fun s _ => ?_
    have h1 : e.symm (r, (Equiv.funUnique {j // j ≠ y} (Option Bool)).symm s) y = r := by
      simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
    have h2 : e.symm (r, (Equiv.funUnique {j // j ≠ y} (Option Bool)).symm s) x = s := by
      simp [e, Equiv.funSplitAt, Equiv.piSplitAt, hne]
    rw [hu, prod_pair hne, partialScore_of_card_eq_two hX hne, message_of_card_eq_two hX hne,
      message_of_card_eq_two hX hne.symm, h1, h2]
  | succ n ih =>
    intro X _ _ T hX i hi
    obtain ⟨x, y, p, hc⟩ := T.exists_isCherry (by omega)
    have hcard := card_ne_add_one y
    obtain ⟨L, hL, hL1, hm⟩ := hstep (i x) (hi x) (i y) (hi y)
    rw [gadgetSum_contract z hc]
    have hG : ∀ (j : {j : X // j ≠ y}) p r, 0 ≤ mergeAt z (fun x => P (i x)) x y j p r := fun j p r => by
      unfold mergeAt
      split_ifs
      · refine sum_nonneg fun s _ => sum_nonneg fun s' _ => ?_
        split_ifs
        · exact mul_nonneg (pow_nonneg hz _) (mul_nonneg (hP _ _ _) (hP _ _ _))
        · exact le_rfl
      · exact hP _ _ _
    refine ((contract hc).gadgetSum_slot_le hz hG ⟨x, hc.ne⟩ L (fun l hl => (hL l hl).2)
      (fun p r => by simpa [mergeAt] using hm p r) fun l hl => ?_).trans (mul_le_of_le_one_left hC hL1)
    refine le_trans (le_of_eq ?_) (ih (contract hc) (by omega) (fun j => if j.1 = x then l.1 else i j.1)
      fun j => by split_ifs; exacts [(hL l hl).1, hi _])
    congr 1
    ext1 j
    by_cases hj : j = ⟨x, hc.ne⟩
    · subst hj; simp
    · have : j.1 ≠ x := fun e => hj (Subtype.ext e)
      simp [Function.update_of_ne hj, mergeAt, this]

end Points

theorem merge_cls (z a b g d e a' b' g' d' e' : ℝ) (p r : Option Bool) :
    merge z (cls a b g d e) (cls a' b' g' d' e') p r =
      cls (a * a' + a * d' + d * a') (g * g' + b * e' + e * b') (a * a' + g * d' + d * g')
        (z * (g * b' + b * g') + d * d') (z * (2 * (b * b')) + e * e') p r := by
  rcases r with _ | c
  · rw [merge_none]
    rcases p with _ | _ | _ <;> simp [join, cls] <;> ring
  · rw [merge_some]
    rcases p with _ | _ | _ <;> cases c <;> simp [join, cls]

end Parsimony.PhyloTree

namespace Parsimony

/-- Five natural numbers that stand for the function `cls a b g d e` of a message and a state. -/
structure Point where
  a : ℕ
  b : ℕ
  g : ℕ
  d : ℕ
  e : ℕ

/-- Functions for `PhyloTree.gadgetSum_le_of_points`. A leaf that receives its own state has the weight `up / unit`, and
one that receives the other state `down / unit`. -/
structure GrowthTable where
  /-- `z = zNum / zDen`. -/
  zNum : ℕ
  zDen : ℕ
  up : ℕ
  down : ℕ
  unit : ℕ
  /-- The growth `G = grow / growDen` for each leaf. -/
  grow : ℕ
  growDen : ℕ
  /-- `1000` times the constant in front. -/
  cap : ℕ
  /-- All points are divided by this number. -/
  scale : ℕ
  points : List Point
  /-- The point for a leaf. -/
  start : ℕ
  /-- `weights[i][j - i]`: pairs of a point and its weight, for merging the points `i ≤ j`. -/
  weights : List (List (List (ℕ × ℕ)))

namespace GrowthTable

open Finset

variable (T : GrowthTable)

/-- The weights are divided by this number. -/
def weightScale : ℕ := 1000000000

def point (i : ℕ) : Point := T.points.getD i ⟨0, 0, 0, 0, 0⟩

/-- The combination of points with the weights `L`. -/
def comb (F : Point → ℕ) (L : List (ℕ × ℕ)) : ℕ := (L.map fun l => l.2 * F (T.point l.1)).sum

def mergeOK (p q : Point) (L : List (ℕ × ℕ)) : Bool :=
  (L.all fun l => decide (l.1 < T.points.length)) && decide ((L.map Prod.snd).sum ≤ weightScale) &&
  decide ((p.a * q.a + p.a * q.d + p.d * q.a) * weightScale ≤ T.scale * T.comb Point.a L) &&
  decide ((p.g * q.g + p.b * q.e + p.e * q.b) * weightScale ≤ T.scale * T.comb Point.b L) &&
  decide ((p.a * q.a + p.g * q.d + p.d * q.g) * weightScale ≤ T.scale * T.comb Point.g L) &&
  decide ((T.zNum * (p.g * q.b + p.b * q.g) + T.zDen * (p.d * q.d)) * weightScale ≤
    T.zDen * T.scale * T.comb Point.d L) &&
  decide ((T.zNum * (2 * (p.b * q.b)) + T.zDen * (p.e * q.e)) * weightScale ≤ T.zDen * T.scale * T.comb Point.e L)

def capOK (p q : Point) : Bool :=
  decide (1000 * (T.zDen * (2 * (p.a * q.a + p.g * q.d + p.d * q.g) + p.e * q.e) + T.zNum * (2 * (p.b * q.b))) ≤
    T.cap * T.zDen * T.scale ^ 2)

/-- The finite check. -/
def ok : Bool :=
  decide (0 < T.zNum) && decide (0 < T.zDen) && decide (0 < T.up) && decide (0 < T.down) && decide (0 < T.unit) &&
  decide (0 < T.growDen) && decide (0 < T.scale) && decide (T.start < T.points.length) &&
  decide (T.up * T.scale * T.growDen ≤ T.grow * (T.point T.start).a * T.unit) &&
  decide (T.down * T.scale * T.growDen ≤ T.grow * (T.point T.start).b * T.unit) &&
  decide (T.scale * T.growDen ≤ T.grow * (T.point T.start).g) &&
  (List.range T.points.length).all fun i => (List.range (T.points.length - i)).all fun m =>
    T.mergeOK (T.point i) (T.point (i + m)) ((T.weights.getD i []).getD m []) && T.capOK (T.point i) (T.point (i + m))

variable {T}

/-- The point as a function of a message and a state. -/
noncomputable def fn (T : GrowthTable) (i : ℕ) : Option Bool → Option Bool → ℝ :=
  PhyloTree.cls ((T.point i).a / T.scale) ((T.point i).b / T.scale) ((T.point i).g / T.scale)
    ((T.point i).d / T.scale) ((T.point i).e / T.scale)

theorem comb_cast (F : Point → ℕ) (L : List (ℕ × ℕ)) :
    ((L.map fun l => (l.1, (l.2 : ℝ) / weightScale)).map fun l => l.2 * ((F (T.point l.1) : ℝ) / T.scale)).sum =
      T.comb F L / (weightScale * T.scale) := by
  induction L with
  | nil => simp [comb]
  | cons l L ih =>
    simp only [List.map_cons, List.sum_cons, ih, comb]
    push_cast
    rw [add_div, div_mul_div_comm]

theorem fn_nonneg (i : ℕ) (p r : Option Bool) : 0 ≤ T.fn i p r := by
  unfold fn
  rcases p with _ | p <;> rcases r with _ | r <;> simp only [PhyloTree.cls] <;> try split_ifs
  all_goals positivity

theorem exists_merge_le (hz : 0 < T.zDen) (hS : 0 < T.scale) {i j : ℕ} {L : List (ℕ × ℕ)}
    (h : T.mergeOK (T.point i) (T.point j) L = true) :
    ∃ L : List (ℕ × ℝ), (∀ l ∈ L, l.1 < T.points.length ∧ 0 ≤ l.2) ∧ (L.map Prod.snd).sum ≤ 1 ∧
      ∀ p r, PhyloTree.merge (T.zNum / T.zDen) (T.fn i) (T.fn j) p r ≤ (L.map fun l => l.2 * T.fn l.1 p r).sum := by
  simp only [mergeOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, ha⟩, hb⟩, hg⟩, hd⟩, he⟩ := h
  have hW : (0 : ℝ) < weightScale := by norm_num [weightScale]
  have hS' : (0 : ℝ) < T.scale := by exact_mod_cast hS
  have hz' : (0 : ℝ) < T.zDen := by exact_mod_cast hz
  refine ⟨L.map fun l => (l.1, (l.2 : ℝ) / weightScale), ?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
    exact ⟨h1 m hm, by positivity⟩
  · have : ((L.map fun l => (l.1, (l.2 : ℝ) / weightScale)).map Prod.snd).sum = ((L.map Prod.snd).sum : ℕ) / (weightScale : ℝ) := by
      clear h1 h2 ha hb hg hd he
      induction L with
      | nil => simp
      | cons l L ih => simp only [List.map_cons, List.sum_cons, ih]; push_cast; rw [add_div]
    rw [this, div_le_one hW]
    exact_mod_cast h2
  · have key : ∀ {m D : ℕ} {c : ℝ} (F : Point → ℕ), 0 < D → m * weightScale ≤ D * T.scale * T.comb F L →
        c * T.scale ^ 2 * D = m → c ≤ T.comb F L / (weightScale * T.scale) := fun {m D c} F hD h hc => by
      have h' : (m : ℝ) * weightScale ≤ D * T.scale * T.comb F L := by exact_mod_cast h
      have hD' : (0 : ℝ) < D := by exact_mod_cast hD
      rw [le_div_iff₀ (by positivity)]
      refine le_of_mul_le_mul_left ?_ (mul_pos hD' hS')
      rw [← hc] at h'
      linarith
    have a1 : (T.point i).a / T.scale * ((T.point j).a / T.scale) + (T.point i).a / T.scale * ((T.point j).d / T.scale) +
        (T.point i).d / T.scale * ((T.point j).a / T.scale) ≤ T.comb Point.a L / (weightScale * T.scale : ℝ) :=
      key (D := 1) _ Nat.one_pos (ha.trans_eq (by rw [Nat.one_mul])) (by push_cast; field_simp)
    have b1 : (T.point i).g / T.scale * ((T.point j).g / T.scale) + (T.point i).b / T.scale * ((T.point j).e / T.scale) +
        (T.point i).e / T.scale * ((T.point j).b / T.scale) ≤ T.comb Point.b L / (weightScale * T.scale : ℝ) :=
      key (D := 1) _ Nat.one_pos (hb.trans_eq (by rw [Nat.one_mul])) (by push_cast; field_simp)
    have g1 : (T.point i).a / T.scale * ((T.point j).a / T.scale) + (T.point i).g / T.scale * ((T.point j).d / T.scale) +
        (T.point i).d / T.scale * ((T.point j).g / T.scale) ≤ T.comb Point.g L / (weightScale * T.scale : ℝ) :=
      key (D := 1) _ Nat.one_pos (hg.trans_eq (by rw [Nat.one_mul])) (by push_cast; field_simp)
    have d1 : T.zNum / T.zDen * ((T.point i).g / T.scale * ((T.point j).b / T.scale) +
        (T.point i).b / T.scale * ((T.point j).g / T.scale)) + (T.point i).d / T.scale * ((T.point j).d / T.scale) ≤
        T.comb Point.d L / (weightScale * T.scale : ℝ) :=
      key _ hz hd (by push_cast; field_simp)
    have e1 : T.zNum / T.zDen * (2 * ((T.point i).b / T.scale * ((T.point j).b / T.scale))) +
        (T.point i).e / T.scale * ((T.point j).e / T.scale) ≤ T.comb Point.e L / (weightScale * T.scale : ℝ) :=
      key _ hz he (by push_cast; field_simp)
    rw [← comb_cast] at a1 b1 g1 d1 e1
    intro p r
    unfold fn
    rw [PhyloTree.merge_cls]
    rcases p with _ | p <;> rcases r with _ | r <;> simp only [PhyloTree.cls] <;> try split_ifs
    all_goals assumption

theorem mergeOK_iff_get (h : T.ok = true) {i j : ℕ} (hi : i < T.points.length) (hj : j < T.points.length) (hij : i ≤ j) :
    (∃ L, T.mergeOK (T.point i) (T.point j) L = true) ∧ T.capOK (T.point i) (T.point j) = true := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 := h.2
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true] at h1
  have h2 := h1 i hi (j - i) (by omega)
  rw [Nat.add_sub_cancel' hij] at h2
  exact ⟨⟨_, h2.1⟩, h2.2⟩

theorem fn_base_le (hz : 0 < T.zDen) (hS : 0 < T.scale) {i j : ℕ} (h : T.capOK (T.point i) (T.point j) = true) :
    ∑ r, ∑ s, T.fn i r s * T.fn j s r * ((T.zNum : ℝ) / T.zDen) ^ clash s r ≤ T.cap / 1000 := by
  have hS' : (0 : ℝ) < T.scale := by exact_mod_cast hS
  have hz' : (0 : ℝ) < T.zDen := by exact_mod_cast hz
  rw [capOK, decide_eq_true_eq] at h
  have h' : (1000 : ℝ) * (T.zDen * (2 * ((T.point i).a * (T.point j).a + (T.point i).g * (T.point j).d +
      (T.point i).d * (T.point j).g) + (T.point i).e * (T.point j).e) + T.zNum * (2 * ((T.point i).b * (T.point j).b))) ≤
      T.cap * T.zDen * T.scale ^ 2 := by exact_mod_cast h
  rw [le_div_iff₀ (by norm_num)]
  refine le_of_mul_le_mul_right (a := (T.zDen : ℝ) * T.scale ^ 2) ?_ (by positivity)
  refine le_trans (le_of_eq ?_) (h'.trans (le_of_eq (by ring)))
  simp only [Fintype.sum_option, Fintype.sum_bool, clash, fn, PhyloTree.cls]
  simp
  field_simp
  ring

theorem merge_comm (z : ℝ) (i j : ℕ) (p r : Option Bool) :
    PhyloTree.merge z (T.fn i) (T.fn j) p r = PhyloTree.merge z (T.fn j) (T.fn i) p r := by
  unfold fn
  rw [PhyloTree.merge_cls, PhyloTree.merge_cls]
  congr 1 <;> ring

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **The estimate for all trees.** -/
theorem sum_le (h : T.ok = true) (S : PhyloTree X) (hX : 2 ≤ Fintype.card X) :
    ∑ f : Character X, ((T.zNum : ℝ) / T.zDen) ^ S.score f * (((T.up : ℝ) / T.unit) ^ S.up f *
      ((T.down : ℝ) / T.unit) ^ S.down f) ≤ T.cap / 1000 * ((T.grow : ℝ) / T.growDen) ^ Fintype.card X := by
  have hget := fun i j (hi : i < T.points.length) hj hij => mergeOK_iff_get (j := j) h hi hj hij
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, -⟩ := h
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hX
  have r1 : (0 : ℝ) < T.zDen := by exact_mod_cast h2
  have r2 : (0 : ℝ) < T.unit := by exact_mod_cast h5
  have r3 : (0 : ℝ) < T.growDen := by exact_mod_cast h6
  have r4 : (0 : ℝ) < T.scale := by exact_mod_cast h7
  set z : ℝ := T.zNum / T.zDen with hz
  have hz0 : 0 ≤ z := by positivity
  set G : ℝ := T.grow / T.growDen with hG
  have hG0 : 0 ≤ G := by positivity
  set u : ℝ := T.up / T.unit with hu
  set w : ℝ := T.down / T.unit with hw
  have hpts := PhyloTree.gadgetSum_le_of_points (P := T.fn) (N := T.points.length) (C := T.cap / 1000) hz0
    (fun i p r => T.fn_nonneg i p r) (by positivity)
    (fun i hi j hj => by
      rcases le_total i j with hij | hij
      · obtain ⟨L, hL⟩ := (hget i j hi hj hij).1
        exact exists_merge_le h2 h7 hL
      · obtain ⟨L, hL⟩ := (hget j i hj hi hij).1
        obtain ⟨L', e1, e2, e3⟩ := exists_merge_le h2 h7 hL
        exact ⟨L', e1, e2, fun p r => by rw [merge_comm]; exact e3 p r⟩)
    (fun i hi j hj => by
      rcases le_total i j with hij | hij
      · exact fn_base_le h2 h7 (hget i j hi hj hij).2
      · refine le_trans (le_of_eq ?_) (fn_base_le h2 h7 (hget j i hj hi hij).2)
        rw [sum_comm]
        refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
        rw [clash_comm]; ring) n S hn (fun _ => T.start) fun _ => h8
  -- the function of a leaf
  have hleaf : ∀ p r, PhyloTree.cls u w 1 0 0 p r ≤ G * T.fn T.start p r := by
    have a1 : u ≤ G * ((T.point T.start).a / T.scale) := by
      rw [hu, hG, div_mul_div_comm, div_le_div_iff₀ r2 (by positivity)]
      have : (T.up : ℝ) * T.scale * T.growDen ≤ T.grow * (T.point T.start).a * T.unit := by exact_mod_cast h9
      linarith
    have b1 : w ≤ G * ((T.point T.start).b / T.scale) := by
      rw [hw, hG, div_mul_div_comm, div_le_div_iff₀ r2 (by positivity)]
      have : (T.down : ℝ) * T.scale * T.growDen ≤ T.grow * (T.point T.start).b * T.unit := by exact_mod_cast h10
      linarith
    have g1 : 1 ≤ G * ((T.point T.start).g / T.scale) := by
      rw [hG, div_mul_div_comm, one_le_div (by positivity)]
      have : (T.scale : ℝ) * T.growDen ≤ T.grow * (T.point T.start).g := by exact_mod_cast h11
      linarith
    intro p r
    unfold fn
    rcases p with _ | p <;> rcases r with _ | r <;> simp only [PhyloTree.cls] <;> try split_ifs
    all_goals first | assumption | positivity
  have hleaf0 : ∀ p r, 0 ≤ PhyloTree.cls u w 1 0 0 p r := fun p r => by
    rcases p with _ | p <;> rcases r with _ | r <;> simp only [PhyloTree.cls] <;> try split_ifs
    all_goals positivity
  have e1 : ∑ f : Character X, z ^ S.score f * (u ^ S.up f * w ^ S.down f) =
      S.gadgetSum z fun _ => PhyloTree.cls u w 1 0 0 := by
    rw [PhyloTree.gadgetSum, PhyloTree.sum_full]
    · refine sum_congr rfl fun f _ => ?_
      have h1 : ∀ (m : Option Bool) (b : Bool), PhyloTree.cls u w 1 0 0 m (some b) =
          (if m = some b then u else 1) * (if m = some !b then w else 1) := by
        rintro (_ | m) b
        · simp [PhyloTree.cls]
        · cases m <;> cases b <;> simp [PhyloTree.cls]
      rw [show S.partialScore (PhyloTree.full f) = S.score f from S.partialScore_some f, mul_comm]
      congr 1
      rw [prod_congr rfl fun x _ => h1 (S.message (PhyloTree.full f) x) (f x), prod_mul_distrib, prod_ite, prod_ite]
      simp only [prod_const, one_pow, mul_one, PhyloTree.up, PhyloTree.down, PhyloTree.score_flip_eq_add_one_iff,
        PhyloTree.score_flip_add_one_eq_iff]
    · intro f x hx
      have : PhyloTree.cls u w 1 0 0 (S.message f x) (f x) = 0 := by
        rw [hx]; cases S.message f x <;> rfl
      rw [prod_eq_zero (mem_univ x) this, zero_mul]
  have e2 : S.gadgetSum z (fun _ => PhyloTree.cls u w 1 0 0) ≤ G ^ Fintype.card X * S.gadgetSum z fun _ => T.fn T.start := by
    rw [PhyloTree.gadgetSum, PhyloTree.gadgetSum, mul_sum]
    refine sum_le_sum fun f _ => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hz0 _)
    refine (prod_le_prod₀ (fun x _ => hleaf0 _ _) fun x _ => hleaf _ _).trans (le_of_eq ?_)
    rw [prod_mul_distrib, prod_const, card_univ]
  rw [e1, mul_comm]
  exact e2.trans (mul_le_mul_of_nonneg_left hpts (pow_nonneg hG0 _))

/-- Markov's inequality for logarithms. -/
theorem log_card_le {ι : Type*} [Fintype ι] {F : ι → ℝ} (hF : ∀ i, 0 ≤ F i) {p : ι → Prop} [DecidablePred p] {a B : ℝ}
    (hB : ∑ i, F i ≤ B) (ha : ∀ i, p i → Real.exp a ≤ F i) (hpos : 0 < #{i | p i}) :
    Real.log #{i | p i} ≤ Real.log B - a := by
  have h1 : (#{i | p i} : ℝ) * Real.exp a ≤ B := by
    rw [← nsmul_eq_mul]
    exact (card_nsmul_le_sum _ _ _ fun i hi => ha i (mem_filter.1 hi).2).trans
      ((sum_le_univ_sum_of_nonneg hF).trans hB)
  have h2 : (0 : ℝ) < #{i | p i} := by exact_mod_cast hpos
  have h3 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul h2.ne' (Real.exp_pos _).ne', Real.log_exp] at h3
  linarith

theorem pow_mul_pow_eq_exp {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (a b : ℕ) :
    x ^ a * y ^ b = Real.exp (a * Real.log x + b * Real.log y) := by
  rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_natCast_mul, Real.exp_log hx, Real.exp_log hy]

theorem log_bound (h : T.ok = true) (hc : 0 < T.cap) (hg : 0 < T.grow) (n : ℕ) :
    Real.log ((T.cap : ℝ) / 1000 * ((T.grow : ℝ) / T.growDen) ^ n) =
      Real.log (T.cap / 1000) + n * Real.log (T.grow / T.growDen) := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  have h6 := h.1.1.1.1.1.1.2
  have : (0 : ℝ) < T.cap := by exact_mod_cast hc
  have : (0 : ℝ) < T.grow := by exact_mod_cast hg
  have : (0 : ℝ) < T.growDen := by exact_mod_cast h6
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]

/-- **Few characters have few raising flips.** -/
theorem log_card_up_le (h : T.ok = true) (hc : 0 < T.cap) (hg : 0 < T.grow) (hd : T.down = T.unit) (hu : T.up ≤ T.unit)
    (hz : T.zNum ≤ T.zDen) (S : PhyloTree X) (hX : 2 ≤ Fintype.card X) {K : ℕ} {U : ℝ}
    (hpos : 0 < #{f | S.score f < K ∧ (S.up f : ℝ) < U}) :
    Real.log #{f | S.score f < K ∧ (S.up f : ℝ) < U} ≤ Real.log (T.cap / 1000) +
      Fintype.card X * Real.log (T.grow / T.growDen) - ((K - 1) * Real.log (T.zNum / T.zDen) +
        U * Real.log (T.up / T.unit)) := by
  have h' := h
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h'
  have r0 : (0 : ℝ) < T.zNum := by exact_mod_cast h1
  have r1 : (0 : ℝ) < T.zDen := by exact_mod_cast h2
  have r2 : (0 : ℝ) < T.unit := by exact_mod_cast h5
  have r3 : (0 : ℝ) < T.up := by exact_mod_cast h3
  rw [← log_bound h hc hg]
  refine log_card_le (fun f => by positivity) (sum_le h S hX) (fun f hf => ?_) hpos
  rw [hd, div_self r2.ne', one_pow, mul_one, pow_mul_pow_eq_exp (by positivity) (by positivity)]
  have l1 : Real.log (T.zNum / T.zDen) ≤ 0 :=
    Real.log_nonpos (by positivity) ((div_le_one r1).2 (by exact_mod_cast hz))
  have l2 : Real.log (T.up / T.unit) ≤ 0 :=
    Real.log_nonpos (by positivity) ((div_le_one r2).2 (by exact_mod_cast hu))
  have h7 : (S.score f : ℝ) ≤ K - 1 := by
    have : ((S.score f + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast hf.1
    push_cast at this; linarith
  exact Real.exp_le_exp.2 (add_le_add (mul_le_mul_of_nonpos_right h7 l1) (mul_le_mul_of_nonpos_right hf.2.le l2))

/-- **Few characters have many lowering flips.** -/
theorem log_card_down_le (h : T.ok = true) (hc : 0 < T.cap) (hg : 0 < T.grow) (hu : T.up = T.unit) (hd : T.unit ≤ T.down)
    (hz : T.zNum ≤ T.zDen) (S : PhyloTree X) (hX : 2 ≤ Fintype.card X) {K : ℕ} {D : ℝ}
    (hpos : 0 < #{f | S.score f ≤ K ∧ D < (S.down f : ℝ)}) :
    Real.log #{f | S.score f ≤ K ∧ D < (S.down f : ℝ)} ≤ Real.log (T.cap / 1000) +
      Fintype.card X * Real.log (T.grow / T.growDen) - (K * Real.log (T.zNum / T.zDen) +
        D * Real.log (T.down / T.unit)) := by
  have h' := h
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h'
  have r0 : (0 : ℝ) < T.zNum := by exact_mod_cast h1
  have r1 : (0 : ℝ) < T.zDen := by exact_mod_cast h2
  have r2 : (0 : ℝ) < T.unit := by exact_mod_cast h5
  have r3 : (0 : ℝ) < T.down := by exact_mod_cast h4
  rw [← log_bound h hc hg]
  refine log_card_le (fun f => by positivity) (sum_le h S hX) (fun f hf => ?_) hpos
  rw [hu, div_self r2.ne', one_pow, one_mul, pow_mul_pow_eq_exp (by positivity) (by positivity)]
  have l1 : Real.log (T.zNum / T.zDen) ≤ 0 :=
    Real.log_nonpos (by positivity) ((div_le_one r1).2 (by exact_mod_cast hz))
  have l2 : 0 ≤ Real.log (T.down / T.unit) := Real.log_nonneg ((one_le_div r2).2 (by exact_mod_cast hd))
  have h7 : (S.score f : ℝ) ≤ K := by exact_mod_cast hf.1
  exact Real.exp_le_exp.2 (add_le_add (mul_le_mul_of_nonpos_right h7 l1) (mul_le_mul_of_nonneg_right hf.2.le l2))

end GrowthTable

end Parsimony
