module

public import Parsimony.Amalgam
public import Parsimony.RegraftSum

/-!
# Three leaves in a tree: the sum over all characters

Let three leaves `s 0`, `s 1`, `s 2` of a tree be special. They get their states by hand, once the states `M` and once the
states `E`; all other leaves stand for subtrees and are weighted as in `RegraftSum.lean`. The paths from the special leaves
meet in one vertex, so the tree consists of three arms: `L t` are the sizes of the subtrees along the path from `s t`.
`exists_arms` says that the sum over all characters of `z ^ (score with M)`, times a function of the difference of the two
scores, depends on the three lists only (`threeSum`), and that two of the lists are not both empty unless their special
leaves are a cherry. This is where all positions of the special leaves are covered.
-/

@[expose] public section

namespace Parsimony.Regraft

open Polynomial PhyloTree Finset

/-! ### Walking along an arm -/

/-- Walk along the subtrees `l`. The states at the special leaf are `E` and `M` at first, `c` counts how much more the
walk with `E` costs, and `F` is evaluated at the end. -/
noncomputable def walk (F : Option Bool → Option Bool → ℤ → ℤ[X]) : List ℕ → Option Bool → Option Bool → ℤ → ℤ[X]
  | [], E, M, c => F E M c
  | d :: l, E, M, c => ∑ s, wt d s * (X ^ clash M s * walk F l (join E s) (join M s) (c + clash E s - clash M s))

theorem walk_congr {F G : Option Bool → Option Bool → ℤ → ℤ[X]} (h : ∀ E M c, F E M c = G E M c) (l : List ℕ)
    (E M : Option Bool) (c : ℤ) : walk F l E M c = walk G l E M c := by
  rw [show F = G from funext fun E => funext fun M => funext fun c => h E M c]

theorem walk_shift (F : Option Bool → Option Bool → ℤ → ℤ[X]) (k : ℤ) (l : List ℕ) : ∀ (E M : Option Bool) (c : ℤ),
    walk (fun E M c => F E M (c + k)) l E M c = walk F l E M (c + k) := by
  induction l with
  | nil => intro E M c; rfl
  | cons d l ih =>
    intro E M c
    simp only [walk]
    refine sum_congr rfl fun s _ => ?_
    rw [ih, show c + clash E s - clash M s + k = c + k + clash E s - clash M s by ring]

theorem walk_sum (a : Option Bool → ℤ[X]) (F : Option Bool → Option Bool → Option Bool → ℤ → ℤ[X]) (l : List ℕ) :
    ∀ (E M : Option Bool) (c : ℤ),
      walk (fun E M c => ∑ s, a s * F s E M c) l E M c = ∑ s, a s * walk (F s) l E M c := by
  induction l with
  | nil => intro E M c; rfl
  | cons d l ih =>
    intro E M c
    simp only [walk, ih, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun s _ => sum_congr rfl fun r _ => by ring

/-- The cost of joining three states. -/
def star (a b c : Option Bool) : ℕ := clash a b + clash (join a b) c

/-- The end of the three walks. -/
noncomputable def finish (φ : ℤ → ℤ[X]) (E M : Fin 3 → Option Bool) (c : ℤ) : ℤ[X] :=
  X ^ star (M 0) (M 1) (M 2) * φ (c + star (E 0) (E 1) (E 2) - star (M 0) (M 1) (M 2))

/-- The three walks. -/
noncomputable def threeSum (φ : ℤ → ℤ[X]) (L : Fin 3 → List ℕ) (E M : Fin 3 → Option Bool) (c : ℤ) : ℤ[X] :=
  walk (fun E0 M0 c => walk (fun E1 M1 c => walk (fun E2 M2 c => finish φ ![E0, E1, E2] ![M0, M1, M2] c)
    (L 2) (E 2) (M 2) c) (L 1) (E 1) (M 1) c) (L 0) (E 0) (M 0) c

/-- Another subtree at the beginning of an arm. -/
theorem threeSum_cons (φ : ℤ → ℤ[X]) (L : Fin 3 → List ℕ) (E M : Fin 3 → Option Bool) (c : ℤ) (t : Fin 3) (d : ℕ) :
    threeSum φ (Function.update L t (d :: L t)) E M c = ∑ s, wt d s * (X ^ clash (M t) s *
      threeSum φ L (Function.update E t (join (E t) s)) (Function.update M t (join (M t) s)) (c + clash (E t) s - clash (M t) s)) := by
  fin_cases t
  · simp [threeSum, walk]
  · simp only [threeSum, Fin.mk_one, Function.update_self, Function.update_of_ne (show (0 : Fin 3) ≠ 1 by decide),
      Function.update_of_ne (show (2 : Fin 3) ≠ 1 by decide), walk]
    simp only [← mul_assoc]
    rw [walk_sum (fun s => wt d s * X ^ clash (M 1) s)
      (fun s E0 M0 c => walk (fun E1 M1 c => walk (fun E2 M2 c => finish φ ![E0, E1, E2] ![M0, M1, M2] c)
        (L 2) (E 2) (M 2) c) (L 1) (join (E 1) s) (join (M 1) s) (c + clash (E 1) s - clash (M 1) s))]
    refine sum_congr rfl fun s _ => ?_
    simp only [add_sub_assoc]
    rw [walk_shift (fun E0 M0 c => walk (fun E1 M1 c => walk (fun E2 M2 c => finish φ ![E0, E1, E2] ![M0, M1, M2] c)
        (L 2) (E 2) (M 2) c) (L 1) (join (E 1) s) (join (M 1) s) c)]
  · simp only [threeSum, Fin.reduceFinMk, Function.update_self, Function.update_of_ne (show (0 : Fin 3) ≠ 2 by decide),
      Function.update_of_ne (show (1 : Fin 3) ≠ 2 by decide), walk]
    simp only [← mul_assoc]
    have h1 : ∀ E0 M0 c, walk (fun E1 M1 c => ∑ s, wt d s * X ^ clash (M 2) s * walk (fun E2 M2 c => finish φ ![E0, E1, E2] ![M0, M1, M2] c)
        (L 2) (join (E 2) s) (join (M 2) s) (c + clash (E 2) s - clash (M 2) s)) (L 1) (E 1) (M 1) c =
        ∑ s, wt d s * X ^ clash (M 2) s * walk (fun E1 M1 c => walk (fun E2 M2 c => finish φ ![E0, E1, E2] ![M0, M1, M2] c)
          (L 2) (join (E 2) s) (join (M 2) s) (c + clash (E 2) s - clash (M 2) s)) (L 1) (E 1) (M 1) c := fun E0 M0 c =>
      walk_sum (fun s => wt d s * X ^ clash (M 2) s) (fun s E1 M1 c => walk (fun E2 M2 c => finish φ ![E0, E1, E2] ![M0, M1, M2] c)
        (L 2) (join (E 2) s) (join (M 2) s) (c + clash (E 2) s - clash (M 2) s)) (L 1) (E 1) (M 1) c
    simp only [h1]
    rw [walk_sum (fun s => wt d s * X ^ clash (M 2) s)
      (fun s E0 M0 c => walk (fun E1 M1 c => walk (fun E2 M2 c => finish φ ![E0, E1, E2] ![M0, M1, M2] c)
        (L 2) (join (E 2) s) (join (M 2) s) (c + clash (E 2) s - clash (M 2) s)) (L 1) (E 1) (M 1) c)]
    refine sum_congr rfl fun s _ => ?_
    simp only [add_sub_assoc]
    have h2 : ∀ (k : ℤ) E0 M0 c, walk (fun E1 M1 c => walk (fun E2 M2 c => finish φ ![E0, E1, E2] ![M0, M1, M2] c)
        (L 2) (join (E 2) s) (join (M 2) s) (c + k)) (L 1) (E 1) (M 1) c =
        walk (fun E1 M1 c => walk (fun E2 M2 c => finish φ ![E0, E1, E2] ![M0, M1, M2] c)
          (L 2) (join (E 2) s) (join (M 2) s) c) (L 1) (E 1) (M 1) (c + k) := fun k E0 M0 c =>
      walk_shift (fun E1 M1 c => walk (fun E2 M2 c => finish φ ![E0, E1, E2] ![M0, M1, M2] c)
        (L 2) (join (E 2) s) (join (M 2) s) c) k (L 1) (E 1) (M 1) c
    simp only [h2]
    rw [walk_shift (fun E0 M0 c => walk (fun E1 M1 c => walk (fun E2 M2 c => finish φ ![E0, E1, E2] ![M0, M1, M2] c)
        (L 2) (join (E 2) s) (join (M 2) s) c) (L 1) (E 1) (M 1) c)]

/-! ### The states of the special leaves -/

universe u

variable {X : Type u} [Fintype X] [DecidableEq X]

/-- The partial character `f`, with the states `A` at the special leaves. -/
def put (s : Fin 3 → X) (f : X → Option Bool) (A : Fin 3 → Option Bool) : X → Option Bool :=
  Function.update (Function.update (Function.update f (s 0) (A 0)) (s 1) (A 1)) (s 2) (A 2)

omit [Fintype X] in
theorem put_special {s : Fin 3 → X} (hs : Function.Injective s) (f : X → Option Bool) (A : Fin 3 → Option Bool) (t : Fin 3) :
    put s f A (s t) = A t := by
  have h01 : s 0 ≠ s 1 := hs.ne (by decide)
  have h02 : s 0 ≠ s 2 := hs.ne (by decide)
  have h12 : s 1 ≠ s 2 := hs.ne (by decide)
  fin_cases t <;> simp [put, h01, h02, h12]

omit [Fintype X] in
theorem put_of_ne {s : Fin 3 → X} (f : X → Option Bool) (A : Fin 3 → Option Bool) {x : X} (h : ∀ t, x ≠ s t) : put s f A x = f x := by
  simp [put, h 0, h 1, h 2]

omit [Fintype X] in
theorem joinAt_put {s : Fin 3 → X} (hs : Function.Injective s) {x y : X} (hx : ∀ t, x ≠ s t) (hy : ∀ t, y ≠ s t)
    (f : X → Option Bool) (A : Fin 3 → Option Bool) :
    joinAt (put s f A) x y = put (fun t => (⟨s t, (hy t).symm⟩ : {z // z ≠ y})) (joinAt f x y) A := by
  have hs' : Function.Injective fun t => (⟨s t, (hy t).symm⟩ : {z // z ≠ y}) := fun a b e => hs (congrArg Subtype.val e)
  ext1 z
  by_cases hz : ∃ t, z.1 = s t
  · obtain ⟨t, ht⟩ := hz
    obtain rfl : z = ⟨s t, (hy t).symm⟩ := Subtype.ext ht
    rw [put_special hs', joinAt, ite_eq_right (hx t).symm, put_special hs]
  · push Not at hz
    rw [put_of_ne _ _ fun t e => hz t (congrArg Subtype.val e)]
    simp only [joinAt, put_of_ne f A hx, put_of_ne f A hy, put_of_ne f A hz]

omit [Fintype X] in
theorem joinAt_put_special {s : Fin 3 → X} (hs : Function.Injective s) {y : X} (t : Fin 3) (hy : ∀ t, y ≠ s t)
    (f : X → Option Bool) (A : Fin 3 → Option Bool) :
    joinAt (put s f A) (s t) y = put (fun t => (⟨s t, (hy t).symm⟩ : {z // z ≠ y})) (fun z => f z.1)
      (Function.update A t (join (A t) (f y))) := by
  have hs' : Function.Injective fun t => (⟨s t, (hy t).symm⟩ : {z // z ≠ y}) := fun a b e => hs (congrArg Subtype.val e)
  ext1 z
  by_cases hz : ∃ t, z.1 = s t
  · obtain ⟨r, hr⟩ := hz
    obtain rfl : z = ⟨s r, (hy r).symm⟩ := Subtype.ext hr
    rw [put_special hs', joinAt, put_special hs, put_special hs, put_of_ne _ _ hy]
    by_cases h : r = t
    · subst h; simp
    · rw [ite_eq_right (hs.ne h), Function.update_of_ne h]
  · push Not at hz
    rw [put_of_ne _ _ fun t e => hz t (congrArg Subtype.val e), joinAt, ite_eq_right (hz t), put_of_ne _ _ hz]

/-! ### The decomposition -/

omit [DecidableEq X] in
/-- With at least four leaves, some cherry has a leaf that is not special. -/
theorem exists_isCherry_ordinary {n : ℕ} (T : PhyloTree X) (hX : Fintype.card X = n + 4) (s : Fin 3 → X) :
    ∃ x y p, T.IsCherry x y p ∧ ∀ t, y ≠ s t := by
  obtain ⟨x, y, p, h, hx, hy⟩ := T.exists_isCherry_ne (n + 1) hX (s 0)
  by_cases hy' : ∀ t, y ≠ s t
  · exact ⟨x, y, p, h, hy'⟩
  by_cases hx' : ∀ t, x ≠ s t
  · exact ⟨y, x, p, h.symm, hx'⟩
  -- the cherry consists of `s 1` and `s 2`
  push Not at hx' hy'
  obtain ⟨a, rfl⟩ := hx'
  obtain ⟨b, rfl⟩ := hy'
  have ha : a ≠ 0 := fun e => hx (by rw [e])
  have hb : b ≠ 0 := fun e => hy (by rw [e])
  have hab : a ≠ b := fun e => h.ne (by rw [e])
  obtain ⟨u, v, q, h', hu, hv⟩ := T.exists_isCherry_ne (n + 1) hX (s a)
  -- `s b` is not in the second cherry either
  have key : ∀ {u v q}, T.IsCherry u v q → u ≠ s a → v ≠ s a → v ≠ s b := by
    rintro u v q h' hu hv rfl
    obtain ⟨c, hc⟩ := exists_notMem_list [s a, s b, u] (by simp; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hc
    exact absurd h'.score_pair_le (not_le.2 (h.two_le_score ⟨hu, h'.ne⟩ hc))
  have hv' := key h' hu hv
  have hu' := key h'.symm hv hu
  have h0 : ∀ {w}, w ≠ s a → w ≠ s b → w ≠ s 0 → ∀ t, w ≠ s t := by
    intro w h1 h2 h3 t
    have : t = a ∨ t = b ∨ t = 0 := by omega
    rcases this with rfl | rfl | rfl <;> assumption
  by_cases hv0 : v = s 0
  · exact ⟨v, u, q, h'.symm, h0 hu hu' fun e => h'.ne (e.trans hv0.symm)⟩
  · exact ⟨u, v, q, h', h0 hv hv' hv0⟩

/-- Three leaves. -/
theorem partialScore_put (T : PhyloTree X) (hX : Fintype.card X = 3) {s : Fin 3 → X} (hs : Function.Injective s)
    (f : X → Option Bool) (A : Fin 3 → Option Bool) : T.partialScore (put s f A) = star (A 0) (A 1) (A 2) := by
  have h01 : s 0 ≠ s 1 := hs.ne (by decide)
  have h02 : s 0 ≠ s 2 := hs.ne (by decide)
  have h12 : s 1 ≠ s 2 := hs.ne (by decide)
  obtain ⟨p, h⟩ := exists_isCherry_of_card_eq_three (T := T) hX h01
  have hcard := card_ne_add_one (s 1)
  rw [partialScore_contract h, partialScore_of_card_eq_two (x := (⟨s 0, h01⟩ : {z // z ≠ s 1})) (y := ⟨s 2, h12.symm⟩) (by omega)
    (fun e => h02 (congrArg Subtype.val e))]
  simp only [joinAt, put_special hs, ite_true, h02.symm, ite_false, star]

omit [DecidableEq X] in
theorem sum_weights_zero [DecidableEq X] (m : X → ℕ) (hm : ∀ x, m x = 0) (a : ℤ[X]) : ∑ f : X → Option Bool, (∏ j, wt (m j) (f j)) * a = a := by
  rw [← sum_mul]
  simp only [hm]
  rw [← Fintype.prod_sum (fun (_ : X) s => wt 0 s)]
  simp [Fintype.sum_option]

/-- **The three arms.** -/
theorem exists_arms (n : ℕ) : ∀ {X : Type u} [Fintype X] [DecidableEq X] (T : PhyloTree X), Fintype.card X = n + 3 →
    ∀ (s : Fin 3 → X) (m : X → ℕ), Function.Injective s → (∀ t, m (s t) = 0) →
    (∀ x, (∀ t, x ≠ s t) → 1 ≤ m x) →
    ∃ L : Fin 3 → List ℕ, (∀ t, ∀ d ∈ L t, 1 ≤ d) ∧ (L 0).sum + (L 1).sum + (L 2).sum = ∑ j, m j ∧
      (∀ t t', t ≠ t' → 1 < T.score (pair (s t) (s t')) → L t ≠ [] ∨ L t' ≠ []) ∧
      ∀ (φ : ℤ → ℤ[X]) (E M : Fin 3 → Option Bool) (c : ℤ),
        ∑ f : X → Option Bool, (∏ j, wt (m j) (f j)) * (Polynomial.X ^ T.partialScore (put s f M) *
          φ (c + T.partialScore (put s f E) - T.partialScore (put s f M))) = threeSum φ L E M c := by
  induction n with
  | zero =>
    intro X _ _ T hX s m hs hm hpos
    have hsurj : Function.Surjective s := ((Fintype.bijective_iff_injective_and_card s).2 ⟨hs, by simp [hX]⟩).2
    have hm0 : ∀ x, m x = 0 := fun x => by obtain ⟨t, rfl⟩ := hsurj x; exact hm t
    refine ⟨fun _ => [], by simp, by simp [hm0], fun t t' htt h => ?_, fun φ E M c => ?_⟩
    · obtain ⟨p, hp⟩ := exists_isCherry_of_card_eq_three (T := T) hX (hs.ne htt)
      exact absurd hp.score_pair_le (not_le.2 h)
    · simp only [partialScore_put T hX hs]
      rw [sum_weights_zero m hm0]
      rfl
  | succ n ih =>
    intro X _ _ T hX s m hs hm hpos
    obtain ⟨x, y, p, h, hy⟩ := exists_isCherry_ordinary (n := n) T (by omega) s
    have hcard := card_ne_add_one y
    let s' : Fin 3 → {z // z ≠ y} := fun t => ⟨s t, (hy t).symm⟩
    have hs' : Function.Injective s' := fun a b e => hs (congrArg Subtype.val e)
    have hpair : ∀ t t', x ≠ s t → x ≠ s t' → (contract h).score (pair (s' t) (s' t')) = T.score (pair (s t) (s t')) := by
      intro t t' h1 h2
      rw [← score_contract h (f := pair (s t) (s t'))]
      · congr 1; ext1 z; simp [pair, s', Subtype.ext_iff]
      · rw [pair_eq_false.2 ⟨h1, h2⟩, pair_eq_false.2 ⟨hy t, hy t'⟩]
    by_cases hx : ∃ t, x = s t
    · obtain ⟨t, rfl⟩ := hx
      obtain ⟨L, h0, h1, h2, h3⟩ := ih (contract h) (by omega) s' (fun j => m j.1) hs' hm
        fun z hz => hpos z.1 fun r e => hz r (Subtype.ext e)
      refine ⟨Function.update L t (m y :: L t), fun r d hd => ?_, ?_, fun a b hab hscore => ?_, fun φ E M c => ?_⟩
      · by_cases hr : r = t
        · subst hr
          rw [Function.update_self] at hd
          rcases List.mem_cons.1 hd with rfl | hd
          exacts [hpos y hy, h0 _ d hd]
        · rw [Function.update_of_ne hr] at hd; exact h0 r d hd
      · rw [Fintype.sum_eq_add_sum_subtype_ne _ y, ← h1]
        fin_cases t <;> simp <;> ring
      · by_cases ha : a = t
        · left; subst ha; simp
        by_cases hb : b = t
        · right; subst hb; simp
        rw [Function.update_of_ne ha, Function.update_of_ne hb]
        exact h2 a b hab (by rwa [hpair a b (hs.ne (Ne.symm ha)) (hs.ne (Ne.symm hb))])
      · rw [threeSum_cons]
        have hP : ∀ f A, T.partialScore (put s f A) = clash (A t) (f y) +
            (contract h).partialScore (put s' (fun z => f z.1) (Function.update A t (join (A t) (f y)))) := fun f A => by
          rw [partialScore_contract h, joinAt_put_special hs t hy, put_special hs, put_of_ne _ _ hy]
        simp only [hP]
        refine (sum_split (fun j => wt (m j)) y fun r f => Polynomial.X ^ (clash (M t) r +
          (contract h).partialScore (put s' f (Function.update M t (join (M t) r)))) *
          φ (c + ((clash (E t) r + (contract h).partialScore (put s' f (Function.update E t (join (E t) r))) : ℕ) : ℤ) -
            ((clash (M t) r + (contract h).partialScore (put s' f (Function.update M t (join (M t) r))) : ℕ) : ℤ))).trans ?_
        refine sum_congr rfl fun r _ => ?_
        rw [← h3, mul_sum univ _ (Polynomial.X ^ clash (M t) r)]
        congr 1
        refine sum_congr rfl fun f _ => ?_
        rw [pow_add, show ∀ a b d e : ℕ, c + ((a + b : ℕ) : ℤ) - ((d + e : ℕ) : ℤ) = c + a - d + b - e from
          fun a b d e => by push_cast; ring]
        ring
    · push Not at hx
      obtain ⟨L, h0, h1, h2, h3⟩ := ih (contract h) (by omega) s' (addAt m x y) hs' (fun t => by
        simp only [addAt, s', ite_eq_right (hx t).symm]; exact hm t) fun z hz => by
          have := hpos y hy
          have := hpos z.1 fun r e => hz r (Subtype.ext e)
          unfold addAt; split_ifs <;> omega
      refine ⟨L, h0, h1.trans (sum_addAt m h.ne), fun a b hab hscore => h2 a b hab (by rwa [hpair a b (hx a) (hx b)]), fun φ E M c => ?_⟩
      rw [← h3]
      have hP : ∀ f A, T.partialScore (put s f A) = clash (f x) (f y) + (contract h).partialScore (put s' (joinAt f x y) A) := fun f A => by
        rw [partialScore_contract h, joinAt_put hs hx hy, put_of_ne _ _ hx, put_of_ne _ _ hy]
      refine sum_contract_om m h.ne fun f => ?_
      rw [hP, hP, pow_add, show ∀ a b d : ℕ, c + ((a + b : ℕ) : ℤ) - ((a + d : ℕ) : ℤ) = c + b - d from
        fun a b d => by push_cast; ring]
      ring

end Parsimony.Regraft
