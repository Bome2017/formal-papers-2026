module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalev Ben-David, M. H. Ebtehaj, "Faux
   Determinism", lipics-ccc-2026-39, DOI: https://doi.org/10.4230/LIPIcs.CCC.2026.39. Original
   paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2026_39.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# Majority-Vote Amplification for Pseudodeterministic Algorithms

This module formalizes majority-vote amplification of constant-error pseudodeterministic
decision trees (`error ≤ 1/3`) to negligible-error pseudodeterministic decision trees, used in
Lemma 4 (`PseudoP ⊆ FauxP`) of Shalev Ben-David and M. H. Ebtehaj, *Faux Determinism* (LIPIcs
CCC 2026, DOI `10.4230/LIPIcs.CCC.2026.39`), on standard Lean axioms.

## Main definitions

- `majorityRandDTree`: `m`-fold i.i.d. repetition and majority vote of a randomized decision tree.

## Main results

- `maxDepth_majorityRandDTree_le`: `majorityRandDTree 𝒯 m` has depth at most `m * 𝒯.maxDepth`.
- `isPseudoDetSolver_majority`: repeating a `(1 / 3)`-pseudodeterministic solver `2 * k` times
  and taking the majority vote yields an `(8 / 9) ^ k`-pseudodeterministic solver.
- `isPolyLog_amplifiedDepth`, `isNegligible_eight_ninths_logSq_add_one`: asymptotic polylogarithmic
  depth and negligible error bounds for `k(n) = (Nat.log 2 n)^2 + 1`.
-/

public section

namespace Papers.lipics_ccc_2026_39

open Cslib Cslib.BitString QueryComplexity

/-! ### Private probability and decision-tree utilities -/

private def pickLeaf' {I O : Type*} : DTree I Bool O → O
  | .leaf o => o
  | .node _ k => pickLeaf' (k false)

private def mapDTree' {I A O₁ O₂ : Type*} (f : O₁ → O₂) : DTree I A O₁ → DTree I A O₂
  | .leaf o => .leaf (f o)
  | .node i k => .node i (fun a => mapDTree' f (k a))

private lemma eval_mapDTree' {I A O₁ O₂ : Type*} (f : O₁ → O₂) (T : DTree I A O₁)
    (x : I → A) : (mapDTree' f T).eval x = f (T.eval x) := by
  induction T with
  | leaf _ => rfl
  | node _ _ ih => simp [mapDTree', ih]

private lemma depth_mapDTree' {I A O₁ O₂ : Type*} [Fintype A] (f : O₁ → O₂)
    (T : DTree I A O₁) : (mapDTree' f T).depth = T.depth := by
  induction T with
  | leaf _ => rfl
  | node _ _ ih => simp [mapDTree', ih]

private def bindDTree' {I A O₁ O₂ : Type*} (T₁ : DTree I A O₁) (k : O₁ → DTree I A O₂) :
    DTree I A O₂ :=
  match T₁ with
  | .leaf o => k o
  | .node i f => .node i (fun a => bindDTree' (f a) k)

private lemma eval_bindDTree' {I A O₁ O₂ : Type*} (T₁ : DTree I A O₁) (k : O₁ → DTree I A O₂)
    (x : I → A) : (bindDTree' T₁ k).eval x = (k (T₁.eval x)).eval x := by
  induction T₁ with
  | leaf _ => rfl
  | node _ _ ih => exact ih (x _)

private lemma depth_bindDTree'_le {I A O₁ O₂ : Type*} [Fintype A] (T₁ : DTree I A O₁)
    (k : O₁ → DTree I A O₂) (D : ℕ) (hk : ∀ o, (k o).depth ≤ D) :
    (bindDTree' T₁ k).depth ≤ T₁.depth + D := by
  induction T₁ with
  | leaf o => simpa [bindDTree'] using hk o
  | node i f ih =>
    simp only [bindDTree', DTree.depth_node]
    have hsup : (Finset.univ.sup fun a => (bindDTree' (f a) k).depth) ≤
        (Finset.univ.sup fun a => (f a).depth) + D :=
      Finset.sup_le fun a _ =>
        le_trans (ih a) (Nat.add_le_add_right
          (Finset.le_sup (f := fun a : A => (f a).depth) (Finset.mem_univ a)) D)
    omega

private def seqDTrees {I A O : Type*} : List (DTree I A O) → DTree I A (List O)
  | [] => DTree.leaf []
  | T :: Ts => bindDTree' T fun o => mapDTree' (o :: ·) (seqDTrees Ts)

private lemma eval_seqDTrees {I A O : Type*} (Ts : List (DTree I A O)) (x : I → A) :
    (seqDTrees Ts).eval x = Ts.map (fun T => T.eval x) := by
  induction Ts with
  | nil => rfl
  | cons T Ts ih => simp [seqDTrees, eval_bindDTree', eval_mapDTree', ih]

private lemma depth_seqDTrees_le {I A O : Type*} [Fintype A] (Ts : List (DTree I A O)) (d : ℕ)
    (hTs : ∀ T ∈ Ts, T.depth ≤ d) :
    (seqDTrees Ts).depth ≤ Ts.length * d := by
  induction Ts with
  | nil => simp [seqDTrees]
  | cons T Ts ih =>
    simp only [seqDTrees, List.length_cons, Nat.succ_mul]
    have hrest : (seqDTrees Ts).depth ≤ Ts.length * d :=
      ih fun T' hT' => hTs T' (List.mem_cons_of_mem T hT')
    have hbind := depth_bindDTree'_le T (fun o => mapDTree' (o :: ·) (seqDTrees Ts))
      (Ts.length * d) fun _ => by rw [depth_mapDTree']; exact hrest
    have hT : T.depth ≤ d := hTs T List.mem_cons_self
    omega

private def majList {O : Type*} [DecidableEq O] (fallback : O) : List O → O
  | [] => fallback
  | a :: as =>
      let l := a :: as
      l.foldl (fun best x => if l.count best < l.count x then x else best) a

private lemma count_le_foldl_step {O : Type*} [DecidableEq O] (l xs : List O) (acc : O) :
    l.count acc ≤
      l.count (xs.foldl (fun best x => if l.count best < l.count x then x else best) acc) ∧
    ∀ x ∈ xs, l.count x ≤
      l.count (xs.foldl (fun best x => if l.count best < l.count x then x else best) acc) := by
  induction xs generalizing acc with
  | nil => simp
  | cons a t ih =>
    let step : O → O → O := fun best x => if l.count best < l.count x then x else best
    have h1 : l.count acc ≤ l.count (step acc a) := by
      dsimp only [step]; split_ifs with h <;> [exact le_of_lt h; exact le_rfl]
    have h2 : l.count a ≤ l.count (step acc a) := by
      dsimp only [step]; split_ifs with h <;> [exact le_rfl; exact Nat.le_of_not_lt h]
    obtain ⟨ih1, ih2⟩ := ih (step acc a)
    refine ⟨h1.trans ih1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact h2.trans ih1
    · exact ih2 x hxt

private lemma count_add_count_le_length {O : Type*} [DecidableEq O] {z y : O} (hne : z ≠ y) :
    ∀ l : List O, l.count z + l.count y ≤ l.length
  | [] => by simp
  | a :: t => by
    have ih := count_add_count_le_length hne t
    simp only [List.count_cons, List.length_cons, beq_iff_eq]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hne
    · omega
    · omega
    · omega

private lemma majList_eq_of_strict_majority {O : Type*} [DecidableEq O] (fallback : O)
    (l : List O) (y : O) (hmaj : l.length < 2 * l.count y) :
    majList fallback l = y := by
  cases l with
  | nil => simp at hmaj
  | cons a as =>
    set l := a :: as
    have hy_pos : 0 < l.count y := by omega
    have hy_mem : y ∈ l := List.count_pos_iff.mp hy_pos
    have hle : l.count y ≤ l.count (majList fallback l) :=
      (count_le_foldl_step l l a).2 y hy_mem
    by_contra hne
    have hsum := count_add_count_le_length hne l
    omega

private lemma count_ofFn_eq_card_filter {O : Type*} [DecidableEq O] :
    ∀ {m : ℕ} (f : Fin m → O) (y : O),
      (List.ofFn f).count y = (Finset.univ.filter fun i : Fin m => f i = y).card
  | 0, _, _ => by simp
  | m + 1, f, y => by
    rw [List.ofFn_succ, List.count_cons, count_ofFn_eq_card_filter (fun i => f i.succ) y,
      Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
    simp only [beq_iff_eq]
    split_ifs with h <;> omega

private def majorityDTree {I A O : Type*} [DecidableEq O] (fallback : O) (m : ℕ)
    (Ts : Fin m → DTree I A O) : DTree I A O :=
  mapDTree' (majList fallback) (seqDTrees (List.ofFn Ts))

private lemma depth_majorityDTree_le {I A O : Type*} [Fintype A] [DecidableEq O] (fallback : O)
    (m d : ℕ) (Ts : Fin m → DTree I A O) (hTs : ∀ i, (Ts i).depth ≤ d) :
    (majorityDTree fallback m Ts).depth ≤ m * d := by
  rw [majorityDTree, depth_mapDTree']
  refine (depth_seqDTrees_le _ d fun T hT => ?_).trans_eq (by rw [List.length_ofFn])
  rw [List.mem_ofFn] at hT
  obtain ⟨i, rfl⟩ := hT
  exact hTs i

private lemma eval_majorityDTree_eq_of_strict_majority {I A O : Type*} [DecidableEq O]
    (fallback : O) (k : ℕ) (Ts : Fin (2 * k) → DTree I A O) (x : I → A) (y : O)
    (hfail : (Finset.univ.filter fun i : Fin (2 * k) => (Ts i).eval x ≠ y).card < k) :
    (majorityDTree fallback (2 * k) Ts).eval x = y := by
  rw [majorityDTree, eval_mapDTree', eval_seqDTrees]
  apply majList_eq_of_strict_majority
  have hmap : (List.ofFn Ts).map (fun T => T.eval x) = List.ofFn (fun i => (Ts i).eval x) := by
    rw [List.map_ofFn]; rfl
  rw [hmap, List.length_ofFn, count_ofFn_eq_card_filter]
  have hpart :=
    Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * k))))
      (fun i => (Ts i).eval x = y)
  simp only [Finset.card_univ, Fintype.card_fin] at hpart
  simp only [ne_eq] at hfail
  omega

/-! ### Product PMF and expectation utilities -/

private lemma pmf_toOuterMeasure_le_one' {α : Type*} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s ≤ 1 :=
  (p.toOuterMeasure.mono (Set.subset_univ _)).trans_eq
    (by simp [PMF.toOuterMeasure_apply, PMF.tsum_coe])

private lemma summable_pmf_toReal' {α : Type*} (p : PMF α) :
    Summable fun a => (p a).toReal :=
  ENNReal.summable_toReal (by simp [PMF.tsum_coe])

private lemma tsum_pmf_toReal' {α : Type*} (p : PMF α) :
    ∑' a, (p a).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun a => p.apply_ne_top a), PMF.tsum_coe, ENNReal.toReal_one]

private lemma pmf_toOuterMeasure_toReal_eq_tsum' {α : Type*} (p : PMF α) (s : Set α) :
    (p.toOuterMeasure s).toReal =
      ∑' a, by classical exact if a ∈ s then (p a).toReal else 0 := by
  classical
  rw [PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq]
  · congr 1; ext a; by_cases ha : a ∈ s <;> simp [ha]
  · intro a; by_cases ha : a ∈ s
    · simpa [Set.indicator_of_mem ha] using p.apply_ne_top a
    · simp [Set.indicator_of_notMem ha]

private noncomputable def pmfPow {α : Type*} (p : PMF α) : (m : ℕ) → PMF (Fin m → α)
  | 0 => PMF.pure Fin.elim0
  | m + 1 => p.bind fun a => (pmfPow p m).map (Fin.cons a)

private lemma pmfPow_succ_apply {α : Type*} (p : PMF α) (m : ℕ) (f : Fin (m + 1) → α) :
    pmfPow p (m + 1) f = p (f 0) * pmfPow p m (Fin.tail f) := by
  classical
  change (p.bind fun a => (pmfPow p m).map (Fin.cons a)) f = _
  rw [PMF.bind_apply]
  have hinner : ∀ a : α, ((pmfPow p m).map (Fin.cons a)) f =
      if a = f 0 then pmfPow p m (Fin.tail f) else 0 := fun a => by
    rw [PMF.map_apply]
    by_cases ha : a = f 0
    · subst ha
      have huniq : ∀ g : Fin m → α, (f = Fin.cons (f 0) g) ↔ g = Fin.tail f := fun g => by
        constructor
        · intro h; rw [h, Fin.tail_cons]
        · intro h; rw [h, Fin.cons_self_tail]
      simp_rw [huniq]
      simp [tsum_ite_eq]
    · have hne : ∀ g : Fin m → α, f ≠ Fin.cons a g := fun g h =>
        ha (by have := congrArg (fun u => u 0) h; simpa using this.symm)
      simp [hne, ha]
  simp_rw [hinner]
  have hmul : (fun a : α => p a * if a = f 0 then pmfPow p m (Fin.tail f) else 0) =
      fun a : α => if a = f 0 then p (f 0) * pmfPow p m (Fin.tail f) else 0 := by
    ext a; split_ifs with ha
    · subst ha; rfl
    · simp
  rw [hmul, tsum_ite_eq]

private lemma mem_support_pmfPow {α : Type*} (p : PMF α) :
    ∀ {m : ℕ} {f : Fin m → α}, f ∈ (pmfPow p m).support → ∀ i : Fin m, f i ∈ p.support
  | 0, _, _, i => i.elim0
  | m + 1, f, hf, i => by
    rw [PMF.mem_support_iff, pmfPow_succ_apply, mul_ne_zero_iff] at hf
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [PMF.mem_support_iff]; exact hf.1
    · exact mem_support_pmfPow p (by rw [PMF.mem_support_iff]; exact hf.2) j

private noncomputable def expectPow' {α : Type*} (p : PMF α) :
    (m : ℕ) → ((Fin m → α) → ℝ) → ℝ
  | 0, g => g Fin.elim0
  | m + 1, g => ∑' a : α, (p a).toReal * expectPow' p m (fun f => g (Fin.cons a f))

private lemma expectPow'_bounds {α : Type*} (p : PMF α) :
    ∀ (m : ℕ) (g : (Fin m → α) → ℝ) (C : ℝ), 0 ≤ C →
      (∀ f, 0 ≤ g f) → (∀ f, g f ≤ C) → 0 ≤ expectPow' p m g ∧ expectPow' p m g ≤ C
  | 0, _, _, _, h0, hle => ⟨h0 _, hle _⟩
  | m + 1, g, C, hC, h0, hle => by
    have hih := fun a => expectPow'_bounds p m (fun f => g (Fin.cons a f)) C hC
      (fun f => h0 _) (fun f => hle _)
    have hsumm : Summable fun a => (p a).toReal * expectPow' p m (fun f => g (Fin.cons a f)) :=
      ((summable_pmf_toReal' p).mul_right C).of_nonneg_of_le
        (fun a => mul_nonneg ENNReal.toReal_nonneg (hih a).1)
        (fun a => mul_le_mul_of_nonneg_left (hih a).2 ENNReal.toReal_nonneg)
    refine ⟨tsum_nonneg fun a => mul_nonneg ENNReal.toReal_nonneg (hih a).1, ?_⟩
    calc ∑' a, (p a).toReal * expectPow' p m (fun f => g (Fin.cons a f))
        ≤ ∑' a, (p a).toReal * C :=
          hsumm.tsum_le_tsum (fun a => mul_le_mul_of_nonneg_left (hih a).2 ENNReal.toReal_nonneg)
            ((summable_pmf_toReal' p).mul_right C)
      _ = C := by rw [tsum_mul_right, tsum_pmf_toReal', one_mul]

private lemma expectPow'_summable {α : Type*} (p : PMF α) (m : ℕ)
    (g : (Fin (m + 1) → α) → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h0 : ∀ f, 0 ≤ g f) (hle : ∀ f, g f ≤ C) :
    Summable fun a => (p a).toReal * expectPow' p m (fun f => g (Fin.cons a f)) :=
  ((summable_pmf_toReal' p).mul_right C).of_nonneg_of_le
    (fun _a => mul_nonneg ENNReal.toReal_nonneg
      (expectPow'_bounds p m _ C hC (fun _f => h0 _) (fun _f => hle _)).1)
    (fun _a => mul_le_mul_of_nonneg_left
      (expectPow'_bounds p m _ C hC (fun _f => h0 _) (fun _f => hle _)).2 ENNReal.toReal_nonneg)

private lemma expectPow'_mono {α : Type*} (p : PMF α) :
    ∀ (m : ℕ) (g₁ g₂ : (Fin m → α) → ℝ) (C : ℝ), 0 ≤ C →
      (∀ f, 0 ≤ g₁ f) → (∀ f, g₁ f ≤ C) →
      (∀ f, 0 ≤ g₂ f) → (∀ f, g₂ f ≤ C) →
      (∀ f, g₁ f ≤ g₂ f) → expectPow' p m g₁ ≤ expectPow' p m g₂
  | 0, _, _, _, _, _, _, _, _, hle => hle _
  | m + 1, g₁, g₂, C, hC, h01, hc1, h02, hc2, hle =>
    (expectPow'_summable p m g₁ C hC h01 hc1).tsum_le_tsum
      (fun _a => mul_le_mul_of_nonneg_left
        (expectPow'_mono p m _ _ C hC (fun _f => h01 _) (fun _f => hc1 _)
          (fun _f => h02 _) (fun _f => hc2 _) (fun _f => hle _))
        ENNReal.toReal_nonneg)
      (expectPow'_summable p m g₂ C hC h02 hc2)

private lemma expectPow'_mul_const {α : Type*} (p : PMF α) (c : ℝ) :
    ∀ (m : ℕ) (g : (Fin m → α) → ℝ),
      expectPow' p m (fun f => c * g f) = c * expectPow' p m g
  | 0, _ => rfl
  | m + 1, g => by
    simp only [expectPow', expectPow'_mul_const p c m]
    have hrew : (fun a : α => (p a).toReal * (c * expectPow' p m fun f => g (Fin.cons a f))) =
        fun a : α => c * ((p a).toReal * expectPow' p m fun f => g (Fin.cons a f)) := by
      ext a; ring
    rw [hrew, tsum_mul_left]

private lemma expectPow'_prod {α : Type*} (p : PMF α) (h : α → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hh0 : ∀ a, 0 ≤ h a) (hhC : ∀ a, h a ≤ C) :
    ∀ m : ℕ, expectPow' p m (fun f => ∏ i : Fin m, h (f i)) = (∑' a : α, (p a).toReal * h a) ^ m
  | 0 => by simp [expectPow']
  | m + 1 => by
    unfold expectPow'
    have hstep : ∀ a : α,
        expectPow' p m (fun f : Fin m → α =>
          ∏ i : Fin (m + 1), h (Fin.cons (α := fun _ => α) a f i)) =
        h a * expectPow' p m (fun f : Fin m → α => ∏ i : Fin m, h (f i)) := fun a => by
      have hprod : (fun f : Fin m → α =>
            ∏ i : Fin (m + 1), h (Fin.cons (α := fun _ => α) a f i)) =
          fun f : Fin m → α => h a * ∏ i : Fin m, h (f i) := by
        ext f; rw [Fin.prod_univ_succ]; simp
      rw [hprod, expectPow'_mul_const]
    simp_rw [hstep, expectPow'_prod p h C hC hh0 hhC m]
    have hrew : (fun a : α => (p a).toReal * (h a * (∑' b : α, (p b).toReal * h b) ^ m)) =
        fun a : α => ((p a).toReal * h a) * (∑' b : α, (p b).toReal * h b) ^ m := by
      ext a; ring
    rw [hrew, tsum_mul_right, pow_succ']

private lemma tsum_pmfPow_mul_eq_expectPow' {α : Type*} (p : PMF α) :
    ∀ (m : ℕ) (g : (Fin m → α) → ℝ) (C : ℝ), 0 ≤ C → (∀ f, 0 ≤ g f) → (∀ f, g f ≤ C) →
      ∑' f : Fin m → α, (pmfPow p m f).toReal * g f = expectPow' p m g
  | 0, g, _, _, _, _ => by
    have huniq : ∀ f : Fin 0 → α, f = Fin.elim0 := fun f => Subsingleton.elim _ _
    have hrew : (fun f : Fin 0 → α => (pmfPow p 0 f).toReal * g f) =
        fun f : Fin 0 → α => if f = Fin.elim0 then g Fin.elim0 else 0 := by
      ext f; rw [huniq f]; simp [pmfPow]
    rw [hrew, tsum_ite_eq]; rfl
  | m + 1, g, C, hC, h0, hle => by
    let e : α × (Fin m → α) ≃ (Fin (m + 1) → α) :=
      { toFun := fun q => Fin.cons q.1 q.2
        invFun := fun f => (f 0, Fin.tail f)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun f => Fin.cons_self_tail f }
    have he : ∀ q : α × (Fin m → α), e q = Fin.cons q.1 q.2 := fun _ => rfl
    have hs : Summable fun q : α × (Fin m → α) =>
        (p q.1).toReal * ((pmfPow p m q.2).toReal * g (Fin.cons q.1 q.2)) := by
      have hs0 : Summable fun f : Fin (m + 1) → α => (pmfPow p (m + 1) f).toReal * g f :=
        ((summable_pmf_toReal' (pmfPow p (m + 1))).mul_right C).of_nonneg_of_le
          (fun f => mul_nonneg ENNReal.toReal_nonneg (h0 f))
          (fun f => mul_le_mul_of_nonneg_left (hle f) ENNReal.toReal_nonneg)
      have hs_e := (e.summable_iff).mpr hs0
      refine hs_e.congr fun q => ?_
      dsimp only [Function.comp_apply]
      rw [he q, pmfPow_succ_apply, Fin.cons_zero, Fin.tail_cons, ENNReal.toReal_mul, mul_assoc]
    calc ∑' f : Fin (m + 1) → α, (pmfPow p (m + 1) f).toReal * g f
        = ∑' q : α × (Fin m → α), (pmfPow p (m + 1) (e q)).toReal * g (e q) :=
          (e.tsum_eq _).symm
      _ = ∑' q : α × (Fin m → α),
            (p q.1).toReal * ((pmfPow p m q.2).toReal * g (Fin.cons q.1 q.2)) := by
          congr 1; ext ⟨a, f'⟩
          rw [he (a, f'), pmfPow_succ_apply, Fin.cons_zero, Fin.tail_cons,
            ENNReal.toReal_mul, mul_assoc]
      _ = ∑' a : α, ∑' f' : Fin m → α,
            (p a).toReal * ((pmfPow p m f').toReal * g (Fin.cons a f')) := hs.tsum_prod
      _ = ∑' a : α, (p a).toReal *
            ∑' f' : Fin m → α, (pmfPow p m f').toReal * g (Fin.cons a f') := by
          congr 1; ext a; rw [tsum_mul_left]
      _ = ∑' a : α, (p a).toReal * expectPow' p m (fun f' => g (Fin.cons a f')) := by
          congr 1; ext a
          rw [tsum_pmfPow_mul_eq_expectPow' p m (fun f' => g (Fin.cons a f')) C hC
            (fun f' => h0 _) (fun f' => hle _)]
      _ = expectPow' p (m + 1) g := rfl

private lemma pmfPow_toOuterMeasure_toReal_eq_expectPow' {α : Type*} (p : PMF α) (m : ℕ)
    (s : Set (Fin m → α)) :
    ((pmfPow p m).toOuterMeasure s).toReal =
      expectPow' p m (fun f => by classical exact if f ∈ s then (1 : ℝ) else 0) := by
  classical
  rw [pmf_toOuterMeasure_toReal_eq_tsum']
  have hrew : (fun f : Fin m → α => if f ∈ s then (pmfPow p m f).toReal else 0) =
      fun f : Fin m → α => (pmfPow p m f).toReal * (if f ∈ s then (1 : ℝ) else 0) := by
    ext f; split_ifs <;> simp
  rw [hrew]
  exact tsum_pmfPow_mul_eq_expectPow' p m _ 1 zero_le_one
    (fun f => by split_ifs <;> norm_num) (fun f => by split_ifs <;> norm_num)

/-! ### Majority-vote randomized amplification -/

/-- `m`-fold i.i.d. repetition and plurality/majority vote of a randomized decision tree `𝒯`. -/
@[nolint defsWithUnderscore]
noncomputable def majorityRandDTree {n : ℕ} {O : Type*} (𝒯 : RandDTree (Fin n) Bool O)
    (m : ℕ) : RandDTree (Fin n) Bool O where
  dist := by
    classical
    let fallback : O := pickLeaf' (Classical.choose 𝒯.dist.support_nonempty)
    exact (pmfPow 𝒯.dist m).map (majorityDTree fallback m)
  bddDepth := by
    classical
    refine ⟨m * 𝒯.maxDepth, ?_⟩
    rintro _ ⟨T, hT, rfl⟩
    rw [PMF.support_map] at hT
    obtain ⟨Ts, hTs, rfl⟩ := hT
    refine depth_majorityDTree_le _ m 𝒯.maxDepth Ts fun i => ?_
    exact (RandDTree.maxDepth_le_iff 𝒯).mp le_rfl (Ts i) (mem_support_pmfPow 𝒯.dist hTs i)

lemma maxDepth_majorityRandDTree_le {n : ℕ} {O : Type*} (𝒯 : RandDTree (Fin n) Bool O)
    (m : ℕ) : (majorityRandDTree 𝒯 m).maxDepth ≤ m * 𝒯.maxDepth := by
  classical
  rw [RandDTree.maxDepth_le_iff]
  intro T hT
  unfold majorityRandDTree at hT
  dsimp only at hT
  rw [PMF.support_map] at hT
  obtain ⟨Ts, hTs, rfl⟩ := hT
  refine depth_majorityDTree_le _ m 𝒯.maxDepth Ts fun i => ?_
  exact (RandDTree.maxDepth_le_iff 𝒯).mp le_rfl (Ts i) (mem_support_pmfPow 𝒯.dist hTs i)

/-- **Quantitative majority-vote amplification**: repeating a `(1 / 3)`-pseudodeterministic
solver `2 * k` times and taking the majority vote yields an `(8 / 9) ^ k`-pseudodeterministic
solver. -/
theorem isPseudoDetSolver_majority {n : ℕ} {O : Type*} {R : SearchRel n O}
    {𝒯 : RandDTree (Fin n) Bool O} (h : IsPseudoDetSolver R (1 / 3) 𝒯) (k : ℕ) :
    IsPseudoDetSolver R ((8 / 9 : ℝ) ^ k) (majorityRandDTree 𝒯 (2 * k)) := by
  classical
  rw [isPseudoDetSolver_iff] at h ⊢
  intro x hx
  obtain ⟨y, hy, herr⟩ := h x hx
  refine ⟨y, hy, ?_⟩
  let fallback : O := pickLeaf' (Classical.choose 𝒯.dist.support_nonempty)
  let sTree : Set (DTree (Fin n) Bool O) := { T | T.eval x ≠ y }
  let sPre : Set (Fin (2 * k) → DTree (Fin n) Bool O) :=
    { Ts | (majorityDTree fallback (2 * k) Ts).eval x ≠ y }
  let sBad : Set (Fin (2 * k) → DTree (Fin n) Bool O) :=
    { Ts | k ≤ (Finset.univ.filter fun i : Fin (2 * k) => (Ts i).eval x ≠ y).card }
  have hpre_eq : (majorityRandDTree 𝒯 (2 * k)).dist.toOuterMeasure sTree =
      (pmfPow 𝒯.dist (2 * k)).toOuterMeasure sPre := by
    unfold majorityRandDTree; dsimp only
    exact PMF.toOuterMeasure_map_apply (majorityDTree fallback (2 * k))
      (pmfPow 𝒯.dist (2 * k)) sTree
  have hsub : sPre ⊆ sBad := by
    intro Ts hTs
    by_contra hlt
    have hlt' : (Finset.univ.filter fun i : Fin (2 * k) => (Ts i).eval x ≠ y).card < k := by
      simpa [sBad] using hlt
    exact hTs (eval_majorityDTree_eq_of_strict_majority fallback k Ts x y hlt')
  have hmeas_le : ((majorityRandDTree 𝒯 (2 * k)).dist.toOuterMeasure sTree).toReal ≤
      ((pmfPow 𝒯.dist (2 * k)).toOuterMeasure sBad).toReal := by
    rw [hpre_eq]
    refine ENNReal.toReal_mono ?_ ((pmfPow 𝒯.dist (2 * k)).toOuterMeasure.mono hsub)
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one' _ _)
  let bad : (Fin (2 * k) → DTree (Fin n) Bool O) → ℝ :=
    fun Ts => if Ts ∈ sBad then 1 else 0
  let w : DTree (Fin n) Bool O → ℝ := fun T => if T.eval x = y then 1 else 2
  have hw0 : ∀ T, 0 ≤ w T := fun T => by dsimp only [w]; split_ifs <;> norm_num
  have hw2 : ∀ T, w T ≤ 2 := fun T => by dsimp only [w]; split_ifs <;> norm_num
  have hbad_le_prod : ∀ Ts, (2 : ℝ) ^ k * bad Ts ≤ ∏ i : Fin (2 * k), w (Ts i) := by
    intro Ts
    dsimp only [bad]
    split_ifs with hmem
    · rw [mul_one]
      let failSet := Finset.univ.filter fun i : Fin (2 * k) => (Ts i).eval x ≠ y
      have hk_le : k ≤ failSet.card := hmem
      have hprod_eq : (∏ i : Fin (2 * k), w (Ts i)) = (2 : ℝ) ^ failSet.card := by
        have hrew : (fun i : Fin (2 * k) => w (Ts i)) =
            fun i => if i ∈ failSet then (2 : ℝ) else 1 := by
          ext i; dsimp only [w, failSet]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with h1 h2 <;> simp_all
        rw [hrew, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        congr 2; ext i; simp [failSet]
      rw [hprod_eq]
      exact pow_le_pow_right₀ (by norm_num) hk_le
    · rw [mul_zero]
      exact Finset.prod_nonneg fun i _ => hw0 (Ts i)
  have hsingle : ∑' T : DTree (Fin n) Bool O, (𝒯.dist T).toReal * w T ≤ 4 / 3 := by
    have hrew : (fun T : DTree (Fin n) Bool O => (𝒯.dist T).toReal * w T) =
        fun T => (𝒯.dist T).toReal +
          (if T ∈ { T : DTree (Fin n) Bool O | T.eval x ≠ y }
            then (𝒯.dist T).toReal else 0) := by
      ext T; dsimp only [w]; simp only [Set.mem_ofPred_eq]
      by_cases h1 : T.eval x = y <;> simp [h1]; ring
    have hs1 := summable_pmf_toReal' 𝒯.dist
    have hs2 : Summable fun T : DTree (Fin n) Bool O =>
        if T ∈ { T : DTree (Fin n) Bool O | T.eval x ≠ y }
          then (𝒯.dist T).toReal else 0 :=
      hs1.of_nonneg_of_le (fun T => by split_ifs <;> positivity)
        (fun T => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
    have herr_eq : (∑' T : DTree (Fin n) Bool O,
        if T ∈ { T : DTree (Fin n) Bool O | T.eval x ≠ y }
          then (𝒯.dist T).toReal else 0) =
        (𝒯.dist.toOuterMeasure { T : DTree (Fin n) Bool O | T.eval x ≠ y }).toReal := by
      rw [pmf_toOuterMeasure_toReal_eq_tsum']
      congr 1; ext T; simp only [Set.mem_ofPred_eq]; convert rfl
    rw [hrew, hs1.tsum_add hs2, tsum_pmf_toReal', herr_eq]
    linarith
  have hexp_le : expectPow' 𝒯.dist (2 * k) (fun Ts => (2 : ℝ) ^ k * bad Ts) ≤
      expectPow' 𝒯.dist (2 * k) (fun Ts => ∏ i : Fin (2 * k), w (Ts i)) := by
    refine expectPow'_mono 𝒯.dist (2 * k) _ _ ((2 : ℝ) ^ (2 * k)) (by positivity)
      (fun Ts => mul_nonneg (by positivity) (by dsimp only [bad]; split_ifs <;> norm_num))
      (fun Ts => by
        calc (2 : ℝ) ^ k * bad Ts ≤ (2 : ℝ) ^ k * 1 :=
              mul_le_mul_of_nonneg_left (by dsimp only [bad]; split_ifs <;> norm_num)
                (by positivity)
          _ = (2 : ℝ) ^ k := mul_one _
          _ ≤ (2 : ℝ) ^ (2 * k) := pow_le_pow_right₀ (by norm_num) (by omega))
      (fun Ts => Finset.prod_nonneg fun i _ => hw0 (Ts i))
      (fun Ts => by
        have hle_s : ∀ s : Finset (Fin (2 * k)), ∏ i ∈ s, w (Ts i) ≤ (2 : ℝ) ^ s.card := by
          intro s; induction s using Finset.induction_on with
          | empty => simp
          | @insert i t hi ih =>
            rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
            exact mul_le_mul (hw2 (Ts i)) ih
              (Finset.prod_nonneg fun j _ => hw0 (Ts j)) (by norm_num)
        simpa using hle_s Finset.univ)
      hbad_le_prod
  have hprod_exp :
      expectPow' 𝒯.dist (2 * k) (fun Ts => ∏ i : Fin (2 * k), w (Ts i)) ≤ (16 / 9 : ℝ) ^ k := by
    rw [expectPow'_prod 𝒯.dist w 2 (by norm_num) hw0 hw2 (2 * k)]
    have hnonneg : 0 ≤ ∑' T : DTree (Fin n) Bool O, (𝒯.dist T).toReal * w T :=
      tsum_nonneg fun T => mul_nonneg ENNReal.toReal_nonneg (hw0 T)
    calc (∑' T : DTree (Fin n) Bool O, (𝒯.dist T).toReal * w T) ^ (2 * k)
        ≤ (4 / 3 : ℝ) ^ (2 * k) := pow_le_pow_left₀ hnonneg hsingle (2 * k)
      _ = ((4 / 3 : ℝ) ^ 2) ^ k := by rw [pow_mul]
      _ = (16 / 9 : ℝ) ^ k := by norm_num
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hbad_bound : expectPow' 𝒯.dist (2 * k) bad ≤ (8 / 9 : ℝ) ^ k := by
    have hmul : (2 : ℝ) ^ k * expectPow' 𝒯.dist (2 * k) bad ≤ (16 / 9 : ℝ) ^ k := by
      rw [← expectPow'_mul_const]; exact hexp_le.trans hprod_exp
    have h89 : (8 / 9 : ℝ) ^ k = (16 / 9 : ℝ) ^ k / (2 : ℝ) ^ k := by
      rw [← div_pow]; norm_num
    rw [h89, le_div_iff₀ h2k_pos]
    linarith
  have hbad_eq : ((pmfPow 𝒯.dist (2 * k)).toOuterMeasure sBad).toReal =
      expectPow' 𝒯.dist (2 * k) bad := by
    convert pmfPow_toOuterMeasure_toReal_eq_expectPow' 𝒯.dist (2 * k) sBad
  exact hmeas_le.trans (hbad_eq.le.trans hbad_bound)

/-! ### Asymptotic polylogarithmic depth and negligible error for Lemma 4 -/

lemma isPolyLog_amplifiedDepth {d : ℕ → ℕ} (hd : IsPolyLog d) :
    IsPolyLog (fun n => 2 * ((Nat.log 2 n) ^ 2 + 1) * d n) := by
  rw [isPolyLog_iff] at hd ⊢
  obtain ⟨C, k, hC, hd_ev⟩ := hd
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_half_le_exp : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h_exp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [Real.exp_neg] at h_half_le_exp
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) h_half_le_exp
    simpa using this
  have h_half_le_log2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    rw [← Real.log_exp (1 / 2 : ℝ)]
    exact Real.log_le_log (Real.exp_pos _) h_exp_half
  let C' : ℝ := C * (2 / (Real.log 2) ^ 2 + 2)
  refine ⟨C', k + 2, by positivity, ?_⟩
  filter_upwards [hd_ev, Filter.eventually_ge_atTop 4] with n hdn hn4
  have hpow_le : (2 ^ Nat.log 2 n : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hlog_le : (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
    have h1 : Real.log ((2 : ℝ) ^ Nat.log 2 n) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) (by simpa using hpow_le)
    rw [Real.log_pow] at h1
    exact (le_div_iff₀ hlog2_pos).mpr h1
  have h1_le_log : 1 ≤ Real.log (n : ℝ) := by
    have h4 : (2 : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
    have h1 : Real.log ((2 : ℝ) ^ 2) ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) h4
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hsq_le : ((Nat.log 2 n : ℝ) ^ 2 + 1) ≤
      (1 / (Real.log 2) ^ 2 + 1) * (Real.log (n : ℝ)) ^ 2 := by
    have h1 : (Nat.log 2 n : ℝ) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 / (Real.log 2) ^ 2 := by
      rw [← div_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hlog_le 2
    have h2 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := one_le_pow₀ h1_le_log
    nlinarith [show (Real.log (n : ℝ)) ^ 2 / (Real.log 2) ^ 2 =
      (1 / (Real.log 2) ^ 2) * (Real.log (n : ℝ)) ^ 2 by ring]
  have hmul_le : ((2 * ((Nat.log 2 n) ^ 2 + 1) : ℕ) : ℝ) ≤
      (2 / (Real.log 2) ^ 2 + 2) * (Real.log (n : ℝ)) ^ 2 := by
    push_cast
    calc 2 * ((Nat.log 2 n : ℝ) ^ 2 + 1)
        ≤ 2 * ((1 / (Real.log 2) ^ 2 + 1) * (Real.log (n : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq_le (by norm_num)
      _ = (2 / (Real.log 2) ^ 2 + 2) * (Real.log (n : ℝ)) ^ 2 := by ring
  have hdn_nonneg : 0 ≤ (d n : ℝ) := Nat.cast_nonneg _
  calc ((2 * ((Nat.log 2 n) ^ 2 + 1) * d n : ℕ) : ℝ)
      = ((2 * ((Nat.log 2 n) ^ 2 + 1) : ℕ) : ℝ) * (d n : ℝ) := by push_cast; ring
    _ ≤ ((2 / (Real.log 2) ^ 2 + 2) * (Real.log (n : ℝ)) ^ 2) * (C * (Real.log (n : ℝ)) ^ k) :=
        mul_le_mul hmul_le hdn hdn_nonneg (by positivity)
    _ = C' * (Real.log (n : ℝ)) ^ (k + 2) := by
        rw [pow_add]; dsimp only [C']; ring

lemma isNegligible_eight_ninths_logSq_add_one :
    IsNegligible (fun n => (8 / 9 : ℝ) ^ ((Nat.log 2 n) ^ 2 + 1)) := by
  rw [isNegligible_iff]
  intro c
  filter_upwards [Filter.eventually_ge_atTop (2 ^ (6 * c + 6))] with n hn
  have hL : 6 * c + 6 ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by norm_num) hn
  have hLsq : 6 * c * (Nat.log 2 n + 1) ≤ (Nat.log 2 n) ^ 2 := by
    have h1 : 6 * c * (Nat.log 2 n + 1) ≤ (6 * c + 6) * Nat.log 2 n := by nlinarith
    have h2 : (6 * c + 6) * Nat.log 2 n ≤ Nat.log 2 n * Nat.log 2 n :=
      Nat.mul_le_mul_right _ hL
    simpa [sq] using h1.trans h2
  have hn_lt : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ 2 ^ (6 * c + 6) := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast (by omega : 0 < n)
  have h89_six : (8 / 9 : ℝ) ^ 6 ≤ 1 / 2 := by norm_num
  have h1 : (8 / 9 : ℝ) ^ ((Nat.log 2 n) ^ 2 + 1) ≤ (8 / 9 : ℝ) ^ (6 * c * (Nat.log 2 n + 1)) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h2 : (8 / 9 : ℝ) ^ (6 * c * (Nat.log 2 n + 1)) ≤ (1 / 2 : ℝ) ^ (c * (Nat.log 2 n + 1)) := by
    rw [mul_assoc, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h89_six (c * (Nat.log 2 n + 1))
  have h3 : (1 / 2 : ℝ) ^ (c * (Nat.log 2 n + 1)) = (((2 : ℝ) ^ (Nat.log 2 n + 1)) ^ c)⁻¹ := by
    rw [mul_comm, pow_mul]; simp only [one_div, inv_pow]
  have h4 : (((2 : ℝ) ^ (Nat.log 2 n + 1)) ^ c)⁻¹ ≤ ((n : ℝ) ^ c)⁻¹ := by
    refine inv_anti₀ (pow_pos hn_pos c) ?_
    exact pow_le_pow_left₀ hn_pos.le hn_lt.le c
  have h5 : ((n : ℝ) ^ c)⁻¹ = (n : ℝ) ^ (-(c : ℤ)) := by
    rw [zpow_neg, zpow_natCast]
  exact h1.trans (h2.trans (h3.trans_le (h4.trans_eq h5)))

end Papers.lipics_ccc_2026_39

end
