module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie-Pierre Béal, Vincent Jugé, Eugene
   Gilburg, Jean Mairesse, Dominique Perrin, "Sofic measures", arXiv:2604.11212 (v2),
   https://arxiv.org/abs/2604.11212v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11212.RepresentationEquivalence

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Source Discrepancy Counterexamples for Sofic and Markov Measures

This module formalizes three rigorous counterexamples witnessing statement discrepancies in
Marie-Pierre Béal, Vincent Jugé, Eugene Gilburg, Jean Mairesse, and Dominique Perrin,
*Sofic measures* (`arXiv:2604.11212v2`), together with a joint non-vacuity witness for the
standing hypotheses, all proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Discrepancy 1 — Irreducibility assumption (`twoPointMeasure_counterexample`)**: the two-point
   invariant measure `twoPointMeasure = (1/2) δ_{false^ℤ} + (1/2) δ_{true^ℤ}` on `Bool^ℤ` admits
   a `2`-dimensional reduced stochastic linear representation `twoPointRep` whose letter matrices
   have rank `≤ 1`, satisfies `0 < μ̂([b])` and the division-form Markov identity of Lemma 4.5
   (`\label{lemmaJM}`, lines 577–604), and is `IsOneStepMarkovMeasureUnrestricted` and
   `IsSoficMeasureUnrestricted`, yet is neither `IsOneStepMarkovMeasure` nor `IsSoficMeasure` when
   irreducibility of `M` (Section 2, lines 275–285; 275–291) is enforced in Theorem 3.1
   (`\label{theoremHP}`, lines 322–388) and Theorem 4.4 (`\label{theoremHolland}`, lines 571–650).
2. **Discrepancy 2 — Non-sofic host subshift under morphism pushforward
   (`nonSoficSupport_counterexample`)**: the two-sided increasing-gap subshift `nonSoficGapSubshift`
   is not sofic (`nonSoficGapSubshift_not_isSofic`), yet carries the invariant Dirac measure
   `diracZero` represented by `constFalseRep` (`IsStochasticPresentation`, `IsReducedRep`), which
   is `IsSoficMorphismMeasure` without being `IsSoficMeasureUnrestricted` or `IsSoficMeasure`
   (Section 3, lines 294–296, and Theorem 3.1, lines 322–388).
3. **Discrepancy 3 — Shift-invariance and positive-denominator assumptions in Lemma 4.5
   (`nonInvariant_lemmaJM_counterexample`)**: the non-invariant two-point Borel probability measure
   `nonInvTwoPoint` on `Bool^ℤ` has the exact same word measures on `List Bool` as
   `twoPointMeasure` (so `0 < μ̂([b])` and the division-form Lemma 4.5,
   lines 577–604, identity hold), yet fails shift-invariance and hence is not `1`-step Markov.

## Main declarations

* `Papers.arxiv_2604_11212.twoPointMeasure`, `Papers.arxiv_2604_11212.twoPointRep`,
  `Papers.arxiv_2604_11212.twoPointMeasure_counterexample`.
* `Papers.arxiv_2604_11212.nonSoficGapSubshift`, `Papers.arxiv_2604_11212.diracZero`,
  `Papers.arxiv_2604_11212.constFalseRep`,
  `Papers.arxiv_2604_11212.nonSoficGapSubshift_not_isSofic`,
  `Papers.arxiv_2604_11212.nonSoficSupport_counterexample`.
* `Papers.arxiv_2604_11212.nonInvTwoPoint`,
  `Papers.arxiv_2604_11212.nonInvariant_lemmaJM_counterexample`.
* `Papers.arxiv_2604_11212.errata_standing_nonvacuous`.
-/

public section

noncomputable section

open MeasureTheory Set SymbolicDynamics.FullShift

namespace Papers.arxiv_2604_11212

/-! ### 1. Irreducibility Counterexample: Two-Point Measure on `Bool^ℤ` -/

section TwoPointCounterexample

private def constFalseFull : (⊤ : Subshift Bool ℤ) := ⟨fun _ ↦ false, trivial⟩
private def constTrueFull : (⊤ : Subshift Bool ℤ) := ⟨fun _ ↦ true, trivial⟩

/-- Invariant two-point convex combination `(1/2) δ_{false^ℤ} + (1/2) δ_{true^ℤ}` on
`⊤ : Subshift Bool ℤ`. -/
@[expose]
def twoPointMeasure : Measure (⊤ : Subshift Bool ℤ) :=
  (1 / 2 : ENNReal) • Measure.dirac ⟨fun _ ↦ false, trivial⟩ +
    (1 / 2 : ENNReal) • Measure.dirac ⟨fun _ ↦ true, trivial⟩

/-- Definitional expansion of `twoPointMeasure`. -/
theorem twoPointMeasure_def :
    twoPointMeasure =
      (1 / 2 : ENNReal) • Measure.dirac ⟨fun _ ↦ false, trivial⟩ +
        (1 / 2 : ENNReal) • Measure.dirac ⟨fun _ ↦ true, trivial⟩ := by rfl

/-- `2`-dimensional reduced stochastic linear representation realizing `twoPointMeasure`. -/
@[expose]
def twoPointRep : TauCeti.LinearRepresentation Bool (Fin 2) ℝ where
  init := ![1 / 2, 1 / 2]
  transition
    | false => Matrix.of ![![1, 0], ![0, 0]]
    | true => Matrix.of ![![0, 0], ![0, 1]]
  final := ![1, 1]

/-- Initial vector of `twoPointRep`. -/
@[simp]
theorem twoPointRep_init : twoPointRep.init = ![1 / 2, 1 / 2] := by rfl

/-- Transition matrix for `false` in `twoPointRep`. -/
@[simp]
theorem twoPointRep_transition_false :
    twoPointRep.transition false = Matrix.of ![![1, 0], ![0, 0]] := by rfl

/-- Transition matrix for `true` in `twoPointRep`. -/
@[simp]
theorem twoPointRep_transition_true :
    twoPointRep.transition true = Matrix.of ![![0, 0], ![0, 1]] := by rfl

/-- Final vector of `twoPointRep`. -/
@[simp]
theorem twoPointRep_final : twoPointRep.final = ![1, 1] := by rfl

private lemma twoPointMeasure_apply {s : Set (⊤ : Subshift Bool ℤ)} (hs : MeasurableSet s)
    [Decidable (constFalseFull ∈ s)] [Decidable (constTrueFull ∈ s)] :
    twoPointMeasure s =
      (if constFalseFull ∈ s then (1 / 2 : ENNReal) else 0) +
        (if constTrueFull ∈ s then (1 / 2 : ENNReal) else 0) := by
  change ((1 / 2 : ENNReal) • Measure.dirac constFalseFull +
      (1 / 2 : ENNReal) • Measure.dirac constTrueFull) s = _
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]
  by_cases h1 : constFalseFull ∈ s <;> by_cases h2 : constTrueFull ∈ s <;>
    simp [Set.indicator, h1, h2]

private lemma twoPointMeasure_isShiftInvariant : IsShiftInvariantMeasure ⊤ twoPointMeasure := by
  classical
  refine ⟨⟨?_⟩, fun U hU ↦ ?_⟩
  · rw [twoPointMeasure_apply MeasurableSet.univ]
    simp [ENNReal.inv_two_add_inv_two]
  · have hpre : MeasurableSet ((⊤ : Subshift Bool ℤ).restrictShift 1 ⁻¹' U) :=
      ((⊤ : Subshift Bool ℤ).continuous_restrictShift 1).measurable hU
    rw [twoPointMeasure_apply hpre, twoPointMeasure_apply hU]
    have hf : (⊤ : Subshift Bool ℤ).restrictShift 1 constFalseFull = constFalseFull := rfl
    have ht : (⊤ : Subshift Bool ℤ).restrictShift 1 constTrueFull = constTrueFull := rfl
    simp [Set.mem_preimage, hf, ht]

private lemma wordMeasure_twoPointMeasure (w : List Bool) :
    wordMeasure twoPointMeasure w =
      if w = [] then 1
      else if ∀ b ∈ w, b = false then 1 / 2
      else if ∀ b ∈ w, b = true then 1 / 2
      else 0 := by
  classical
  rw [wordMeasure_def, measureReal_def,
    twoPointMeasure_apply (measurableSet_subshiftCylinder ⊤ w)]
  have hf_mem : constFalseFull ∈ subshiftCylinder ⊤ w ↔ ∀ b ∈ w, b = false := by
    simp only [mem_subshiftCylinder_iff, mem_fullCylinder_iff, constFalseFull]
    constructor
    · intro h b hb
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
      exact (h i hi).symm
    · intro h i hi
      exact (h w[i] (List.getElem_mem hi)).symm
  have ht_mem : constTrueFull ∈ subshiftCylinder ⊤ w ↔ ∀ b ∈ w, b = true := by
    simp only [mem_subshiftCylinder_iff, mem_fullCylinder_iff, constTrueFull]
    constructor
    · intro h b hb
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
      exact (h i hi).symm
    · intro h i hi
      exact (h w[i] (List.getElem_mem hi)).symm
  simp only [hf_mem, ht_mem]
  cases w with
  | nil =>
    simp [ENNReal.inv_two_add_inv_two]
  | cons a w' =>
    rw [ite_eq_right (List.cons_ne_nil a w')]
    by_cases hf : ∀ b ∈ a :: w', b = false
    · have ht : ¬ ∀ b ∈ a :: w', b = true := by
        intro h
        have h1 := hf a (by simp)
        have h2 := h a (by simp)
        exact Bool.false_ne_true (h1.symm.trans h2)
      rw [ite_eq_left hf, ite_eq_right ht, ite_eq_left hf]
      simp [one_div]
    · by_cases ht : ∀ b ∈ a :: w', b = true
      · rw [ite_eq_right hf, ite_eq_left ht, ite_eq_right hf, ite_eq_left ht]
        simp [one_div]
      · rw [ite_eq_right hf, ite_eq_right ht, ite_eq_right hf, ite_eq_right ht]
        simp

private lemma twoPointRep_evalVec_eq (w : List Bool) :
    twoPointRep.evalVec w =
      if w = [] then ![1 / 2, 1 / 2]
      else if ∀ b ∈ w, b = false then ![1 / 2, 0]
      else if ∀ b ∈ w, b = true then ![0, 1 / 2]
      else ![0, 0] := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [TauCeti.LinearRepresentation.evalVec_nil]
    simp
  | append_singleton w a ih =>
    rw [TauCeti.LinearRepresentation.evalVec_append_singleton,
      TauCeti.LinearRepresentation.stepVec_def, ih]
    cases w with
    | nil =>
      cases a <;> ext j <;> fin_cases j <;>
        simp [Matrix.vecMul, dotProduct, twoPointRep]
    | cons c cs =>
      have hne : c :: cs ++ [a] ≠ [] := by simp
      have hne0 : c :: cs ≠ [] := by simp
      rw [ite_eq_right hne0, ite_eq_right hne]
      by_cases hf : ∀ b ∈ c :: cs, b = false
      · rw [ite_eq_left hf]
        cases a
        · have hf' : ∀ b ∈ c :: cs ++ [false], b = false := by
            intro b hb
            rcases List.mem_append.mp hb with hb | hb
            · exact hf b hb
            · simpa using hb
          rw [ite_eq_left hf']
          ext j
          fin_cases j <;> simp [Matrix.vecMul, dotProduct, twoPointRep]
        · have hf' : ¬ ∀ b ∈ c :: cs ++ [true], b = false := by
            intro h
            exact Bool.false_ne_true.symm (h true (by simp))
          have ht' : ¬ ∀ b ∈ c :: cs ++ [true], b = true := by
            intro h
            exact Bool.false_ne_true ((hf c (by simp)).symm.trans (h c (by simp)))
          rw [ite_eq_right hf', ite_eq_right ht']
          ext j
          fin_cases j <;> simp [Matrix.vecMul, dotProduct, twoPointRep]
      · rw [ite_eq_right hf]
        by_cases ht : ∀ b ∈ c :: cs, b = true
        · rw [ite_eq_left ht]
          cases a
          · have hf' : ¬ ∀ b ∈ c :: cs ++ [false], b = false := by
              intro h
              exact Bool.false_ne_true.symm ((ht c (by simp)).symm.trans (h c (by simp)))
            have ht' : ¬ ∀ b ∈ c :: cs ++ [false], b = true := by
              intro h
              exact Bool.false_ne_true (h false (by simp))
            rw [ite_eq_right hf', ite_eq_right ht']
            ext j
            fin_cases j <;> simp [Matrix.vecMul, dotProduct, twoPointRep]
          · have hf' : ¬ ∀ b ∈ c :: cs ++ [true], b = false := by
              intro h
              exact Bool.false_ne_true.symm (h true (by simp))
            have ht' : ∀ b ∈ c :: cs ++ [true], b = true := by
              intro b hb
              rcases List.mem_append.mp hb with hb | hb
              · exact ht b hb
              · simpa using hb
            rw [ite_eq_right hf', ite_eq_left ht']
            ext j
            fin_cases j <;> simp [Matrix.vecMul, dotProduct, twoPointRep]
        · rw [ite_eq_right ht]
          have hf' : ¬ ∀ b ∈ c :: cs ++ [a], b = false := fun h ↦
            hf fun b hb ↦ h b (List.mem_append_left [a] hb)
          have ht' : ¬ ∀ b ∈ c :: cs ++ [a], b = true := fun h ↦
            ht fun b hb ↦ h b (List.mem_append_left [a] hb)
          rw [ite_eq_right hf', ite_eq_right ht']
          cases a <;> ext j <;> fin_cases j <;> simp [Matrix.vecMul, dotProduct, twoPointRep]

private lemma span_eq_top_of_single {n : ℕ} (S : Submodule ℝ (Fin n → ℝ))
    (hsing : ∀ i : Fin n, Pi.single i (1 : ℝ) ∈ S) : S = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  rw [hx]
  exact Submodule.sum_mem S fun i _ ↦ S.smul_mem (x i) (hsing i)

private lemma matrixPow_nonneg_of_fintype {B : Type*} [Fintype B] [DecidableEq B]
    {M : Matrix B B ℝ} (hM : ∀ i j, 0 ≤ M i j) : ∀ (k : ℕ) (i j : B), 0 ≤ (M ^ k) i j
  | 0, i, j => by
    by_cases hij : i = j <;> simp [hij]
  | k + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (matrixPow_nonneg_of_fintype hM k i r) (hM r j)

private lemma exists_pos_markovTransitionProd_of_pow_pos {B : Type*} [Fintype B] [DecidableEq B]
    {M : Matrix B B ℝ} (hM : ∀ i j, 0 ≤ M i j) :
    ∀ {k : ℕ}, 0 < k → ∀ i j : B, 0 < (M ^ k) i j →
      ∃ mid : List B, 0 < markovTransitionProd M i (mid ++ [j])
  | 0, hk, _, _, _ => absurd hk (lt_irrefl 0)
  | 1, _, i, j, hpow => by
    refine ⟨[], ?_⟩
    simpa [markovTransitionProd] using hpow
  | m + 2, _, i, j, hpow => by
    rw [pow_succ, Matrix.mul_apply] at hpow
    obtain ⟨r, _, hr⟩ := exists_pos_of_sum_pos Finset.univ _ hpow
    have hpow_nonneg : 0 ≤ (M ^ (m + 1)) i r := matrixPow_nonneg_of_fintype hM (m + 1) i r
    have hMr_nonneg : 0 ≤ M r j := hM r j
    have hm_pos : 0 < (M ^ (m + 1)) i r := by
      by_contra hle
      push Not at hle
      have h0 : (M ^ (m + 1)) i r = 0 := le_antisymm hle hpow_nonneg
      simp [h0] at hr
    have hMr_pos : 0 < M r j := by
      by_contra hle
      push Not at hle
      have h0 : M r j = 0 := le_antisymm hle hMr_nonneg
      simp [h0] at hr
    obtain ⟨mid, hmid⟩ :=
      exists_pos_markovTransitionProd_of_pow_pos hM (Nat.succ_pos m) i r hm_pos
    refine ⟨mid ++ [r], ?_⟩
    rw [markovTransitionProd_append_singleton]
    have hlast : ∀ (l : List B) (d : B), (l ++ [r]).getLastD d = r := by
      intro l
      induction l with
      | nil => intro d; rfl
      | cons a xs ih =>
        intro d
        cases xs with
        | nil => rfl
        | cons y ys => exact ih y
    rw [hlast mid i]
    exact mul_pos hmid hMr_pos

private lemma markovTransitionProd_append_cons {B : Type*}
    (M : Matrix B B ℝ) (a : B) (l₁ : List B) (b : B) (l₂ : List B) :
    markovTransitionProd M a (l₁ ++ (b :: l₂)) =
      markovTransitionProd M a (l₁ ++ [b]) * markovTransitionProd M b l₂ := by
  induction l₁ generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, markovTransitionProd_cons, ih, mul_assoc]

private lemma markovWordFun_append_cons {B : Type*}
    (v : B → ℝ) (M : Matrix B B ℝ) (a₀ : B) (u₀ mid : List B) (b : B) (tail : List B) :
    markovWordFun v M ((a₀ :: u₀) ++ mid ++ (b :: tail)) =
      markovWordFun v M (a₀ :: u₀) *
        markovTransitionProd M ((a₀ :: u₀).getLastD a₀) (mid ++ [b]) *
        markovTransitionProd M b tail := by
  rw [show (a₀ :: u₀) ++ mid ++ (b :: tail) = a₀ :: ((u₀ ++ mid) ++ (b :: tail)) by simp,
    markovWordFun_cons, markovTransitionProd_append_cons, markovWordFun_cons]
  have heq : markovTransitionProd M a₀ ((u₀ ++ mid) ++ [b]) =
      markovTransitionProd M a₀ u₀ *
        markovTransitionProd M ((a₀ :: u₀).getLastD a₀) (mid ++ [b]) := by
    induction u₀ generalizing a₀ with
    | nil => simp
    | cons x xs ih =>
      simp only [List.cons_append, markovTransitionProd_cons, List.getLastD_cons] at ih ⊢
      rw [ih x, mul_assoc]
  rw [heq]
  ring

/-- **Source Discrepancy 1 (`twoPointMeasure_counterexample`)**: `twoPointMeasure` is a
shift-invariant Borel probability measure on `⊤ : Subshift Bool ℤ` with a reduced stochastic
linear presentation `twoPointRep` whose transition matrices have rank `≤ 1`, satisfies
`0 < μ̂([b])` and the division-form Lemma 4.5 (`\label{lemmaJM}`, lines 577–604) identity, and
is `IsOneStepMarkovMeasureUnrestricted` and `IsSoficMeasureUnrestricted`, yet is neither
`IsOneStepMarkovMeasure` nor `IsSoficMeasure` when the irreducibility condition on `M`
(Section 2, lines 275–285; 275–291) is required in Theorem 3.1 (`\label{theoremHP}`,
lines 322–388) and Theorem 4.4 (`\label{theoremHolland}`, lines 571–650). -/
theorem twoPointMeasure_counterexample :
    IsShiftInvariantMeasure ⊤ twoPointMeasure ∧
    IsStochasticPresentation twoPointRep ∧
    IsReducedRep twoPointRep ∧
    (∀ a : Bool, (twoPointRep.transition a).rank ≤ 1) ∧
    (∀ w : List Bool, twoPointRep.eval w = wordMeasure twoPointMeasure w) ∧
    (∀ b : Bool, 0 < wordMeasure twoPointMeasure [b]) ∧
    (∀ (a b : Bool) (w : List Bool),
      wordMeasure twoPointMeasure (a :: b :: w) =
        wordMeasure twoPointMeasure [a, b] * wordMeasure twoPointMeasure (b :: w) /
          wordMeasure twoPointMeasure [b]) ∧
    IsOneStepMarkovMeasureUnrestricted ⊤ twoPointMeasure ∧
    IsSoficMeasureUnrestricted ⊤ twoPointMeasure ∧
    ¬ IsOneStepMarkovMeasure ⊤ twoPointMeasure ∧
    ¬ IsSoficMeasure ⊤ twoPointMeasure := by
  have hinv : IsShiftInvariantMeasure ⊤ twoPointMeasure := twoPointMeasure_isShiftInvariant
  have hstoch : IsStochasticPresentation twoPointRep := by
    refine ⟨⟨fun i ↦ ?_, fun c i j ↦ ?_, fun j ↦ ?_⟩,
      ⟨fun i j ↦ ?_, fun i ↦ ?_⟩, ⟨fun i ↦ ?_, ?_⟩, fun j ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [twoPointRep]
    · cases c <;> fin_cases i <;> fin_cases j <;> norm_num [twoPointRep]
    · fin_cases j <;> norm_num [twoPointRep]
    · simp only [Fintype.sum_bool, Matrix.add_apply]
      fin_cases i <;> fin_cases j <;> norm_num [twoPointRep]
    · simp only [Fintype.sum_bool, Matrix.add_apply, Fin.sum_univ_two]
      fin_cases i <;> norm_num [twoPointRep]
    · fin_cases i <;> norm_num [twoPointRep]
    · norm_num [Fin.sum_univ_two, twoPointRep]
    · fin_cases j <;> norm_num [twoPointRep]
    · ext j
      simp only [Fintype.sum_bool, Matrix.vecMul, dotProduct, Matrix.add_apply, Fin.sum_univ_two]
      fin_cases j <;> norm_num [twoPointRep]
  have hred : IsReducedRep twoPointRep := by
    refine ⟨span_eq_top_of_single _ fun i ↦ ?_, span_eq_top_of_single _ fun i ↦ ?_⟩
    · let S := Submodule.span ℝ (Set.range twoPointRep.evalVec)
      have hrf : twoPointRep.evalVec [false] ∈ S := Submodule.subset_span ⟨[false], rfl⟩
      have hrt : twoPointRep.evalVec [true] ∈ S := Submodule.subset_span ⟨[true], rfl⟩
      have hvf : twoPointRep.evalVec [false] = ![1 / 2, 0] := by
        rw [twoPointRep_evalVec_eq [false]]
        simp
      have hvt : twoPointRep.evalVec [true] = ![0, 1 / 2] := by
        rw [twoPointRep_evalVec_eq [true]]
        simp
      fin_cases i
      · change Pi.single (0 : Fin 2) (1 : ℝ) ∈ S
        rw [show Pi.single (0 : Fin 2) (1 : ℝ) = (2 : ℝ) • twoPointRep.evalVec [false] by
          rw [hvf]; ext j; fin_cases j <;> norm_num [Pi.single_apply]]
        exact S.smul_mem 2 hrf
      · change Pi.single (1 : Fin 2) (1 : ℝ) ∈ S
        rw [show Pi.single (1 : Fin 2) (1 : ℝ) = (2 : ℝ) • twoPointRep.evalVec [true] by
          rw [hvt]; ext j; fin_cases j <;> norm_num [Pi.single_apply]]
        exact S.smul_mem 2 hrt
    · let S := Submodule.span ℝ (Set.range (colVec twoPointRep))
      have hcf : colVec twoPointRep [false] ∈ S := Submodule.subset_span ⟨[false], rfl⟩
      have hct : colVec twoPointRep [true] ∈ S := Submodule.subset_span ⟨[true], rfl⟩
      have hvf : colVec twoPointRep [false] = ![1, 0] := by
        ext j
        rw [colVec_cons, colVec_nil]
        fin_cases j <;> simp [Matrix.mulVec, dotProduct, twoPointRep]
      have hvt : colVec twoPointRep [true] = ![0, 1] := by
        ext j
        rw [colVec_cons, colVec_nil]
        fin_cases j <;> simp [Matrix.mulVec, dotProduct, twoPointRep]
      fin_cases i
      · change Pi.single (0 : Fin 2) (1 : ℝ) ∈ S
        rw [show Pi.single (0 : Fin 2) (1 : ℝ) = colVec twoPointRep [false] by
          rw [hvf]; ext j; fin_cases j <;> norm_num [Pi.single_apply]]
        exact hcf
      · change Pi.single (1 : Fin 2) (1 : ℝ) ∈ S
        rw [show Pi.single (1 : Fin 2) (1 : ℝ) = colVec twoPointRep [true] by
          rw [hvt]; ext j; fin_cases j <;> norm_num [Pi.single_apply]]
        exact hct
  have hrank : ∀ a : Bool, (twoPointRep.transition a).rank ≤ 1 := by
    intro a
    rw [rank_le_one_iff_exists_outer]
    cases a
    · refine ⟨![1, 0], ![1, 0], ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [twoPointRep, Matrix.vecMulVec]
    · refine ⟨![0, 1], ![0, 1], ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [twoPointRep, Matrix.vecMulVec]
  have heval : ∀ w : List Bool, twoPointRep.eval w = wordMeasure twoPointMeasure w := by
    intro w
    rw [TauCeti.LinearRepresentation.eval_def, twoPointRep_evalVec_eq w,
      wordMeasure_twoPointMeasure w]
    split_ifs <;> simp [dotProduct, twoPointRep]; norm_num
  have hpos1 : ∀ b : Bool, 0 < wordMeasure twoPointMeasure [b] := by
    intro b
    rw [← heval [b], TauCeti.LinearRepresentation.eval_def, twoPointRep_evalVec_eq [b]]
    cases b <;> simp [dotProduct, twoPointRep]
  have hjm : ∀ (a b : Bool) (w : List Bool),
      wordMeasure twoPointMeasure (a :: b :: w) =
        wordMeasure twoPointMeasure [a, b] * wordMeasure twoPointMeasure (b :: w) /
          wordMeasure twoPointMeasure [b] := by
    intro a b w
    rw [wordMeasure_twoPointMeasure (a :: b :: w), wordMeasure_twoPointMeasure [a, b],
      wordMeasure_twoPointMeasure (b :: w), wordMeasure_twoPointMeasure [b]]
    cases a <;> cases b
    · by_cases hw : ∀ x ∈ w, x = false
      · have h1 : ∀ x ∈ false :: false :: w, x = false := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx1
          · rfl
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · rfl
            · exact hw x hx2
        have h2 : ∀ x ∈ false :: w, x = false := fun x hx ↦ by
          rcases List.mem_cons.mp hx with rfl | hx1 <;> [rfl; exact hw x hx1]
        have h3 : ∀ x ∈ [false, false], x = false := by decide
        have h4 : ∀ x ∈ [false], x = false := by decide
        rw [ite_eq_right (by simp), ite_eq_left h1, ite_eq_right (by simp), ite_eq_left h3,
          ite_eq_right (by simp), ite_eq_left h2, ite_eq_right (by simp), ite_eq_left h4]
        norm_num
      · have h1 : ¬ ∀ x ∈ false :: false :: w, x = false := fun h ↦
          hw fun x hx ↦ h x (by simp [hx])
        have h2 : ¬ ∀ x ∈ false :: false :: w, x = true := fun h ↦
          Bool.false_ne_true (h false (by simp))
        have h3 : ¬ ∀ x ∈ false :: w, x = false := fun h ↦ hw fun x hx ↦ h x (by simp [hx])
        have h4 : ¬ ∀ x ∈ false :: w, x = true := fun h ↦
          Bool.false_ne_true (h false (by simp))
        have h5 : ∀ x ∈ [false, false], x = false := by decide
        have h6 : ∀ x ∈ [false], x = false := by decide
        rw [ite_eq_right (by simp), ite_eq_right h1, ite_eq_right h2, ite_eq_right (by simp),
          ite_eq_left h5, ite_eq_right (by simp), ite_eq_right h3, ite_eq_right h4,
          ite_eq_right (by simp), ite_eq_left h6]
        norm_num
    · simp only [List.cons_ne_self, ↓reduceIte]
      have h1 : ¬ ∀ x ∈ false :: true :: w, x = false := fun h ↦
        Bool.false_ne_true.symm (h true (by simp))
      have h2 : ¬ ∀ x ∈ false :: true :: w, x = true := fun h ↦
        Bool.false_ne_true (h false (by simp))
      have h3 : ¬ ∀ x ∈ [false, true], x = false := by decide
      have h4 : ¬ ∀ x ∈ [false, true], x = true := by decide
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
      simp
    · simp only [List.cons_ne_self, ↓reduceIte]
      have h1 : ¬ ∀ x ∈ true :: false :: w, x = false := fun h ↦
        Bool.false_ne_true.symm (h true (by simp))
      have h2 : ¬ ∀ x ∈ true :: false :: w, x = true := fun h ↦
        Bool.false_ne_true (h false (by simp))
      have h3 : ¬ ∀ x ∈ [true, false], x = false := by decide
      have h4 : ¬ ∀ x ∈ [true, false], x = true := by decide
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
      simp
    · by_cases hw : ∀ x ∈ w, x = true
      · have h1 : ¬ ∀ x ∈ true :: true :: w, x = false := fun h ↦
          Bool.false_ne_true.symm (h true (by simp))
        have h2 : ∀ x ∈ true :: true :: w, x = true := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx1
          · rfl
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · rfl
            · exact hw x hx2
        have h3 : ¬ ∀ x ∈ true :: w, x = false := fun h ↦
          Bool.false_ne_true.symm (h true (by simp))
        have h4 : ∀ x ∈ true :: w, x = true := fun x hx ↦ by
          rcases List.mem_cons.mp hx with rfl | hx1 <;> [rfl; exact hw x hx1]
        have h5 : ¬ ∀ x ∈ [true, true], x = false := by decide
        have h6 : ∀ x ∈ [true, true], x = true := by decide
        have h7 : ¬ ∀ x ∈ [true], x = false := by decide
        have h8 : ∀ x ∈ [true], x = true := by decide
        rw [ite_eq_right (by simp), ite_eq_right h1, ite_eq_left h2, ite_eq_right (by simp),
          ite_eq_right h5, ite_eq_left h6, ite_eq_right (by simp), ite_eq_right h3,
          ite_eq_left h4, ite_eq_right (by simp), ite_eq_right h7, ite_eq_left h8]
        norm_num
      · have h1 : ¬ ∀ x ∈ true :: true :: w, x = false := fun h ↦
          Bool.false_ne_true.symm (h true (by simp))
        have h2 : ¬ ∀ x ∈ true :: true :: w, x = true := fun h ↦
          hw fun x hx ↦ h x (by simp [hx])
        have h3 : ¬ ∀ x ∈ true :: w, x = false := fun h ↦
          Bool.false_ne_true.symm (h true (by simp))
        have h4 : ¬ ∀ x ∈ true :: w, x = true := fun h ↦ hw fun x hx ↦ h x (by simp [hx])
        have h5 : ¬ ∀ x ∈ [true, true], x = false := by decide
        have h6 : ∀ x ∈ [true, true], x = true := by decide
        have h7 : ¬ ∀ x ∈ [true], x = false := by decide
        have h8 : ∀ x ∈ [true], x = true := by decide
        rw [ite_eq_right (by simp), ite_eq_right h1, ite_eq_right h2, ite_eq_right (by simp),
          ite_eq_right h5, ite_eq_left h6, ite_eq_right (by simp), ite_eq_right h3,
          ite_eq_right h4, ite_eq_right (by simp), ite_eq_right h7, ite_eq_left h8]
        norm_num
  have hunresM : IsOneStepMarkovMeasureUnrestricted ⊤ twoPointMeasure := by
    let v : Bool → ℝ := fun _ ↦ 1 / 2
    let M : Matrix Bool Bool ℝ := 1
    have hp : IsMarkovPairUnrestricted v M :=
      { probDist := ⟨fun _ ↦ by norm_num, by norm_num [Fintype.sum_bool, v]⟩
        stochasticMat :=
          ⟨fun a b ↦ by cases a <;> cases b <;> norm_num [M],
           fun a ↦ by cases a <;> norm_num [Fintype.sum_bool, M]⟩
        stationary := by
          ext b
          cases b <;> simp [Matrix.vecMul, dotProduct, v, M] }
    refine isOneStepMarkovMeasureUnrestricted_iff.mpr ⟨hinv, v, M, hp, le_top, fun w ↦ ?_⟩
    rw [wordMeasure_twoPointMeasure w]
    cases w with
    | nil => simp
    | cons a w' =>
      have htr : ∀ x : Bool, ∀ l : List Bool,
          markovTransitionProd M x l = if ∀ c ∈ l, c = x then 1 else 0 := by
        intro x l
        induction l generalizing x with
        | nil => simp
        | cons y ys ih =>
          simp only [markovTransitionProd_cons, List.mem_cons, forall_eq_or_imp]
          by_cases hxy : x = y
          · subst hxy
            simp [M, ih x]
          · simp [M, hxy, Ne.symm hxy]
      rw [ite_eq_right (List.cons_ne_nil a w'), markovWordFun_cons, htr a w']
      by_cases hsame : ∀ c ∈ w', c = a
      · rw [ite_eq_left hsame]
        cases a
        · have hf : ∀ b ∈ false :: w', b = false := fun b hb ↦ by
            rcases List.mem_cons.mp hb with rfl | hb' <;> [rfl; exact hsame b hb']
          have ht : ¬ ∀ b ∈ false :: w', b = true := fun h ↦
            Bool.false_ne_true (h false (by simp))
          rw [ite_eq_left hf]
          simp [v]
        · have hf : ¬ ∀ b ∈ true :: w', b = false := fun h ↦
            Bool.false_ne_true.symm (h true (by simp))
          have ht : ∀ b ∈ true :: w', b = true := fun b hb ↦ by
            rcases List.mem_cons.mp hb with rfl | hb' <;> [rfl; exact hsame b hb']
          rw [ite_eq_right hf, ite_eq_left ht]
          simp [v]
      · rw [ite_eq_right hsame]
        have hf : ¬ ∀ b ∈ a :: w', b = false := by
          intro h
          apply hsame
          intro c hc
          exact (h c (by simp [hc])).trans (h a (by simp)).symm
        have ht : ¬ ∀ b ∈ a :: w', b = true := by
          intro h
          apply hsame
          intro c hc
          exact (h c (by simp [hc])).trans (h a (by simp)).symm
        rw [ite_eq_right hf, ite_eq_right ht]
        simp
  have hunresS : IsSoficMeasureUnrestricted ⊤ twoPointMeasure :=
    ⟨Bool, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      ⊤, twoPointMeasure, id, Subshift.isOfFiniteType_top, hunresM,
      Subshift.isFactorMap_id ⊤, Measure.map_id⟩
  have hnotSofic : ¬ IsSoficMeasure ⊤ twoPointMeasure := by
    classical
    intro hsof
    rcases hsof with ⟨B, tB, dB, mB, bB, ftB, iB, X, μ, ϕ, _,
      ⟨hμ_inv, v, M, hp, _, hword⟩, hϕ, hmap⟩
    have : SecondCountableTopology B := Finite.toSecondCountableTopology
    have : IsProbabilityMeasure μ := hμ_inv.isProbability
    obtain ⟨U, f, hϕ_code⟩ := (X.isMorphism_iff_exists_slidingBlockCode ⊤ ϕ).mp hϕ.1
    let N : ℕ := U.sup Int.natAbs
    let evalBlock : (Fin (2 * N + 1) → B) → Bool := fun u ↦
      f fun w : U ↦ u ⟨(w.1 + (N : ℤ)).toNat, by
        have hle : w.1.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) w.2
        omega⟩
    have hevalBlock_eq : ∀ (x : X) (u : Fin (2 * N + 1) → B),
        X.restrictShift (-(N : ℤ)) x ∈ subshiftCylinder X (List.ofFn u) →
        (ϕ x).1 0 = evalBlock u := by
      intro x u hx
      rw [hϕ_code x, slidingBlockCode_apply]
      dsimp only [evalBlock]
      congr 1
      ext w
      have hle : w.1.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) w.2
      have hx_idx := hx (w.1 + (N : ℤ)).toNat (by simp; omega)
      simp only [List.getElem_ofFn, Subshift.coe_restrictShift, shift_apply] at hx_idx
      have hcast : -(N : ℤ) + (((w.1 + (N : ℤ)).toNat : ℕ) : ℤ) = 0 + w.1 := by omega
      rw [hcast] at hx_idx
      exact hx_idx
    have hex_block : ∀ b : Bool,
        ∃ u : Fin (2 * N + 1) → B, evalBlock u = b ∧ 0 < markovWordFun v M (List.ofFn u) := by
      intro b
      by_contra hno
      push Not at hno
      let S : Finset (Fin (2 * N + 1) → B) := Finset.univ.filter fun u ↦ evalBlock u = b
      have hsub : ϕ ⁻¹' subshiftCylinder ⊤ [b] ⊆
          ⋃ u ∈ S, X.restrictShift (-(N : ℤ)) ⁻¹' subshiftCylinder X (List.ofFn u) := by
        intro x hx
        have hx0 : (ϕ x).1 0 = b := by
          simpa using hx 0 Nat.zero_lt_one
        let u : Fin (2 * N + 1) → B :=
          fun i ↦ (X.restrictShift (-(N : ℤ)) x).1 (i.1 : ℤ)
        have hxu : X.restrictShift (-(N : ℤ)) x ∈ subshiftCylinder X (List.ofFn u) := by
          intro i hi
          rw [List.getElem_ofFn]
        have hevb : evalBlock u = b := (hevalBlock_eq x u hxu).symm.trans hx0
        exact Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hevb⟩, hxu⟩⟩
      have hnull_u : ∀ u ∈ S,
          μ (X.restrictShift (-(N : ℤ)) ⁻¹' subshiftCylinder X (List.ofFn u)) = 0 := by
        intro u hu
        rw [hμ_inv.shift_invariant_int (-(N : ℤ)) _
          (measurableSet_subshiftCylinder X (List.ofFn u))]
        have hw0 : wordMeasure μ (List.ofFn u) = 0 := by
          rw [hword (List.ofFn u)]
          exact le_antisymm (hno u (Finset.mem_filter.mp hu).2)
            (markovWordFun_nonneg hp.toIsMarkovPairUnrestricted _)
        rw [wordMeasure_def, measureReal_def] at hw0
        exact ((ENNReal.toReal_eq_zero_iff _).mp hw0).resolve_right (measure_ne_top μ _)
      have hzero_pre : μ (ϕ ⁻¹' subshiftCylinder ⊤ [b]) = 0 :=
        measure_mono_null hsub (measure_biUnion_null_iff S.countable_toSet |>.mpr hnull_u)
      have hpos_b : 0 < wordMeasure twoPointMeasure [b] := hpos1 b
      have hzero_b : wordMeasure twoPointMeasure [b] = 0 := by
        rw [wordMeasure_def, measureReal_def, ← hmap,
          Measure.map_apply hϕ.1.1.measurable (measurableSet_subshiftCylinder ⊤ [b]), hzero_pre]
        simp
      linarith
    obtain ⟨u₀, hu₀_eval, hu₀_pos⟩ := hex_block false
    obtain ⟨u₁, hu₁_eval, hu₁_pos⟩ := hex_block true
    let b₀ : B := u₀ ⟨2 * N, by omega⟩
    let b₁ : B := u₁ ⟨0, by omega⟩
    obtain ⟨k, hk_pos, hk_pow⟩ :=
      (Matrix.isIrreducible_iff_exists_pow_pos hp.stochasticMat.nonneg).mp hp.irreducible b₀ b₁
    obtain ⟨mid, hmid_pos⟩ :=
      exists_pos_markovTransitionProd_of_pow_pos hp.stochasticMat.nonneg hk_pos b₀ b₁ hk_pow
    let a₀ : B := u₀ ⟨0, by omega⟩
    let u₀_tail : List B := List.ofFn fun i : Fin (2 * N) ↦ u₀ i.succ
    let u₁_tail : List B := List.ofFn fun i : Fin (2 * N) ↦ u₁ i.succ
    have hu₀_cons : List.ofFn u₀ = a₀ :: u₀_tail := List.ofFn_succ
    have hu₁_cons : List.ofFn u₁ = b₁ :: u₁_tail := List.ofFn_succ
    have hlast_u₀ : (a₀ :: u₀_tail).getLastD a₀ = b₀ := by
      rw [← hu₀_cons]
      have hgetLast : ∀ (l : List B) (d : B) (hl : 0 < l.length),
          l.getLastD d = l[l.length - 1]'(by omega) := by
        intro l d hl
        induction l generalizing d with
        | nil => simp at hl
        | cons x xs ih => cases xs with | nil => rfl | cons y ys => exact ih x (by simp)
      rw [hgetLast (List.ofFn u₀) a₀ (by simp)]
      simp only [List.length_ofFn, List.getElem_ofFn]
      rfl
    have hu₁_tail_pos : 0 < markovTransitionProd M b₁ u₁_tail := by
      rw [hu₁_cons, markovWordFun_cons] at hu₁_pos
      have ht_nn : 0 ≤ markovTransitionProd M b₁ u₁_tail :=
        markovTransitionProd_nonneg hp.stochasticMat b₁ u₁_tail
      by_contra hle
      push Not at hle
      have h0 : markovTransitionProd M b₁ u₁_tail = 0 := le_antisymm hle ht_nn
      simp [h0] at hu₁_pos
    let w : List B := List.ofFn u₀ ++ mid ++ List.ofFn u₁
    have hw_pos : 0 < markovWordFun v M w := by
      dsimp only [w]
      rw [hu₀_cons, hu₁_cons, markovWordFun_append_cons, hlast_u₀, ← hu₀_cons]
      exact mul_pos (mul_pos hu₀_pos hmid_pos) hu₁_tail_pos
    have hμ_w_pos : 0 < μ (subshiftCylinder X w) := by
      have hw_real : 0 < μ.real (subshiftCylinder X w) := by
        rw [← wordMeasure_def, hword w]
        exact hw_pos
      rw [measureReal_def] at hw_real
      exact ENNReal.toReal_pos_iff.mp hw_real |>.1
    let L : ℕ := (List.ofFn u₀ ++ mid).length
    let i₁ : ℤ := (N : ℤ)
    let i₂ : ℤ := ((L + N : ℕ) : ℤ)
    have hcyl_eval : ∀ x ∈ subshiftCylinder X w,
        (ϕ x).1 i₁ = false ∧ (ϕ x).1 i₂ = true := by
      intro x hx
      have hstep1 : (ϕ x).1 i₁ = evalBlock u₀ := by
        rw [hϕ_code x, slidingBlockCode_apply]
        dsimp only [evalBlock]
        congr 1
        ext t
        have hle : t.1.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) t.2
        have hlt_w : (i₁ + t.1).toNat < w.length := by
          dsimp [w, i₁]
          simp only [List.length_append, List.length_ofFn]
          omega
        have hx_t := hx (i₁ + t.1).toNat hlt_w
        have hcast : (((i₁ + t.1).toNat : ℕ) : ℤ) = i₁ + t.1 := by dsimp [i₁]; omega
        rw [hcast] at hx_t
        rw [hx_t]
        simp only [w, List.append_assoc]
        rw [List.getElem_append_left (by simp [i₁]; omega), List.getElem_ofFn]
        congr 1
        apply Fin.ext
        dsimp [i₁]
        omega
      have hstep2 : (ϕ x).1 i₂ = evalBlock u₁ := by
        rw [hϕ_code x, slidingBlockCode_apply]
        dsimp only [evalBlock]
        congr 1
        ext t
        have hle : t.1.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) t.2
        have hlt_w : (i₂ + t.1).toNat < w.length := by
          dsimp [w, L, i₂]
          simp only [List.length_append, List.length_ofFn]
          omega
        have hx_t := hx (i₂ + t.1).toNat hlt_w
        have hcast : (((i₂ + t.1).toNat : ℕ) : ℤ) = i₂ + t.1 := by dsimp [i₂]; omega
        rw [hcast] at hx_t
        rw [hx_t]
        have hge : L ≤ (i₂ + t.1).toNat := by dsimp [L, i₂]; omega
        simp only [w]
        rw [List.getElem_append_right hge, List.getElem_ofFn]
        congr 1
        apply Fin.ext
        dsimp [L, i₂]
        omega
      exact ⟨hstep1.trans hu₀_eval, hstep2.trans hu₁_eval⟩
    let E : Set (⊤ : Subshift Bool ℤ) := {y | y.1 i₁ = false ∧ y.1 i₂ = true}
    have hE_closed : IsClosed E :=
      (isClosed_eq ((continuous_apply i₁).comp continuous_subtype_val) continuous_const).inter
        (isClosed_eq ((continuous_apply i₂).comp continuous_subtype_val) continuous_const)
    have hE_zero : twoPointMeasure E = 0 := by
      rw [twoPointMeasure_apply hE_closed.measurableSet]
      have hfE : constFalseFull ∉ E := fun h ↦ Bool.false_ne_true h.2
      have htE : constTrueFull ∉ E := fun h ↦ Bool.false_ne_true.symm h.1
      rw [ite_eq_right hfE, ite_eq_right htE]
      simp
    have hsub_E : subshiftCylinder X w ⊆ ϕ ⁻¹' E := fun x hx ↦ hcyl_eval x hx
    have hle_E : μ (subshiftCylinder X w) ≤ twoPointMeasure E := by
      calc μ (subshiftCylinder X w)
        _ ≤ μ (ϕ ⁻¹' E) := measure_mono hsub_E
        _ = (μ.map ϕ) E := (Measure.map_apply hϕ.1.1.measurable hE_closed.measurableSet).symm
        _ = twoPointMeasure E := by rw [hmap]
    rw [hE_zero] at hle_E
    exact absurd hle_E (not_le_of_gt hμ_w_pos)
  have hnotMarkov : ¬ IsOneStepMarkovMeasure ⊤ twoPointMeasure := fun hm ↦
    hnotSofic ⟨Bool, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, ⊤, twoPointMeasure, id, Subshift.isOfFiniteType_top, hm,
      Subshift.isFactorMap_id ⊤, Measure.map_id⟩
  exact ⟨hinv, hstoch, hred, hrank, heval, hpos1, hjm, hunresM, hunresS, hnotMarkov, hnotSofic⟩

end TwoPointCounterexample

/-! ### 2. Non-Sofic Support Counterexample: `nonSoficGapSubshift` and `diracZero` -/

section NonSoficSupportCounterexample

/-- Two-sided increasing-gap subshift on `Bool`: sequences `x : ℤ → Bool` in which every triple
`i < j < k` of `true` positions satisfies `j - i ≤ k - j`. -/
@[expose]
def nonSoficGapSubshift : Subshift Bool ℤ where
  carrier := {x : ℤ → Bool | ∀ i j k : ℤ, i < j → j < k →
    x i = true → x j = true → x k = true → j - i ≤ k - j}
  isClosed := by
    have heq : {x : ℤ → Bool | ∀ i j k : ℤ, i < j → j < k →
        x i = true → x j = true → x k = true → j - i ≤ k - j} =
      ⋂ (i : ℤ) (j : ℤ) (k : ℤ) (_ : i < j) (_ : j < k) (_ : ¬ j - i ≤ k - j),
        (fun x : ℤ → Bool ↦ (x i, x j, x k)) ⁻¹' {(true, true, true)}ᶜ := by
      ext x
      simp only [Set.mem_ofPred_eq, mem_iInter, mem_preimage, mem_compl_iff,
        mem_singleton_iff, Prod.mk.injEq]
      exact ⟨fun h i j k hij hjk hnot ⟨hi, hj, hk⟩ ↦ hnot (h i j k hij hjk hi hj hk),
        fun h i j k hij hjk hi hj hk ↦ by_contra fun hnot ↦ h i j k hij hjk hnot ⟨hi, hj, hk⟩⟩
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun k ↦
      isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
        (isClosed_discrete _).preimage
          ((continuous_apply i).prodMk ((continuous_apply j).prodMk (continuous_apply k)))
  mapsTo r x hx i j k hij hjk hxi hxj hxk := by
    have hle := hx (r + i) (r + j) (r + k) (by omega) (by omega) hxi hxj hxk
    omega

/-- Definitional expansion of `nonSoficGapSubshift`. -/
theorem nonSoficGapSubshift_def :
    (nonSoficGapSubshift : Set (ℤ → Bool)) =
      {x : ℤ → Bool | ∀ i j k : ℤ, i < j → j < k →
        x i = true → x j = true → x k = true → j - i ≤ k - j} := rfl

/-- Membership characterization for `nonSoficGapSubshift`. -/
@[simp]
theorem mem_nonSoficGapSubshift_iff {x : ℤ → Bool} :
    x ∈ nonSoficGapSubshift ↔ ∀ i j k : ℤ, i < j → j < k →
      x i = true → x j = true → x k = true → j - i ≤ k - j := Iff.rfl

/-- The all-`false` sequence belongs to `nonSoficGapSubshift`. -/
theorem const_false_mem_nonSoficGapSubshift :
    (fun _ : ℤ ↦ false) ∈ nonSoficGapSubshift := by
  simp

/-- The Dirac measure concentrated at `false^ℤ` inside `nonSoficGapSubshift`. -/
@[expose]
def diracZero : Measure nonSoficGapSubshift :=
  Measure.dirac ⟨fun _ ↦ false, const_false_mem_nonSoficGapSubshift⟩

/-- Definitional expansion of `diracZero`. -/
theorem diracZero_def :
    diracZero = Measure.dirac ⟨fun _ ↦ false, const_false_mem_nonSoficGapSubshift⟩ := rfl

/-- `1`-dimensional reduced stochastic linear representation realizing `diracZero`. -/
@[expose]
def constFalseRep : TauCeti.LinearRepresentation Bool (Fin 1) ℝ where
  init := ![1]
  transition
    | false => Matrix.of ![![1]]
    | true => Matrix.of ![![0]]
  final := ![1]

/-- Initial vector of `constFalseRep`. -/
@[simp]
theorem constFalseRep_init : constFalseRep.init = ![1] := rfl

/-- Transition matrix for `false` in `constFalseRep`. -/
@[simp]
theorem constFalseRep_transition_false :
    constFalseRep.transition false = Matrix.of ![![1]] := rfl

/-- Transition matrix for `true` in `constFalseRep`. -/
@[simp]
theorem constFalseRep_transition_true :
    constFalseRep.transition true = Matrix.of ![![0]] := rfl

/-- Final vector of `constFalseRep`. -/
@[simp]
theorem constFalseRep_final : constFalseRep.final = ![1] := rfl

/-- `nonSoficGapSubshift` is **not** a sofic subshift. -/
theorem nonSoficGapSubshift_not_isSofic : ¬ nonSoficGapSubshift.IsSofic := by
  classical
  intro hsof
  rcases hsof with ⟨B, tB, dB, fB, iB, X, Φ, hX, hΦ⟩
  obtain ⟨F, rfl⟩ := hX
  obtain ⟨U, f, hΦ_code⟩ :=
    (Subshift.isMorphism_iff_exists_slidingBlockCode (Subshift.ofForbidden (↑F : Set (Pattern B ℤ)))
      nonSoficGapSubshift Φ).mp hΦ.1
  let mF : ℕ := (F.biUnion Pattern.support).sup Int.natAbs
  let mU : ℕ := U.sup Int.natAbs
  let R : ℕ := max mF mU + 1
  have hmF_le : ∀ p ∈ F, ∀ h ∈ p.support, -(R : ℤ) ≤ h ∧ h ≤ (R : ℤ) := by
    intro p hp h hh
    have hle : h.natAbs ≤ mF := Finset.le_sup (f := Int.natAbs) (Finset.mem_biUnion.mpr ⟨p, hp, hh⟩)
    omega
  have hmU_le : ∀ u ∈ U, -(R : ℤ) < u ∧ u < (R : ℤ) := by
    intro u hu
    have hle : u.natAbs ≤ mU := Finset.le_sup (f := Int.natAbs) hu
    omega
  let y : ℕ → nonSoficGapSubshift := fun k ↦
    ⟨fun t ↦ decide (t = -((R + 1 + k : ℕ) : ℤ) ∨ t = 0 ∨ t = ((R + 1 + k : ℕ) : ℤ)),
      mem_nonSoficGapSubshift_iff.mpr fun i j m hij hjm hi hj hm ↦ by
        simp only [decide_eq_true_eq] at hi hj hm
        omega⟩
  have hex_x : ∀ k : ℕ, ∃ x : Subshift.ofForbidden (↑F : Set (Pattern B ℤ)), Φ x = y k :=
    fun k ↦ hΦ.2 (y k)
  choose x hx using hex_x
  let I : Finset ℤ := Finset.Icc (-(R : ℤ)) (R : ℤ)
  let restrictFn : ℕ → (I → B) := fun k i ↦ (x k).1 i.1
  have : Finite (I → B) := inferInstance
  obtain ⟨k₁', k₂', hk_ne, hreq⟩ := Finite.exists_ne_map_eq_of_infinite restrictFn
  have hlt_or_gt : ∃ (k₁ k₂ : ℕ), k₁ < k₂ ∧ restrictFn k₁ = restrictFn k₂ := by
    rcases lt_or_gt_of_ne hk_ne with hlt | hgt
    · exact ⟨k₁', k₂', hlt, hreq⟩
    · exact ⟨k₂', k₁', hgt, hreq.symm⟩
  obtain ⟨k₁, k₂, hk₁₂, heq_I⟩ := hlt_or_gt
  have heq_coord : ∀ t : ℤ, -(R : ℤ) ≤ t → t ≤ (R : ℤ) → (x k₁).1 t = (x k₂).1 t := by
    intro t ht₁ ht₂
    exact congrFun heq_I ⟨t, Finset.mem_Icc.mpr ⟨ht₁, ht₂⟩⟩
  let z : ℤ → B := fun t ↦ if t ≤ 0 then (x k₂).1 t else (x k₁).1 t
  have hz_left : ∀ t : ℤ, t ≤ (R : ℤ) → z t = (x k₂).1 t := by
    intro t ht
    dsimp only [z]
    split_ifs with h0
    · rfl
    · exact heq_coord t (by omega) ht
  have hz_right : ∀ t : ℤ, -(R : ℤ) ≤ t → z t = (x k₁).1 t := by
    intro t ht
    dsimp only [z]
    split_ifs with h0
    · exact (heq_coord t ht (by omega)).symm
    · rfl
  have hz_mem : z ∈ Subshift.ofForbidden (↑F : Set (Pattern B ℤ)) := by
    rw [Subshift.mem_ofForbidden_iff]
    intro p hp g hoc
    have hpF : p ∈ F := Finset.mem_coe.mp hp
    by_cases hg : g ≤ 0
    · have hk2 := (x k₂).2
      rw [Subshift.mem_ofForbidden_iff] at hk2
      refine hk2 p hp g (Pattern.occursInAt_iff.mpr fun h hh ↦ ?_)
      have hle := (hmF_le p hpF h hh).2
      rw [← hz_left (g + h) (by omega)]
      exact Pattern.occursInAt_iff.mp hoc h hh
    · have hk1 := (x k₁).2
      rw [Subshift.mem_ofForbidden_iff] at hk1
      refine hk1 p hp g (Pattern.occursInAt_iff.mpr fun h hh ↦ ?_)
      have hge := (hmF_le p hpF h hh).1
      rw [← hz_right (g + h) (by omega)]
      exact Pattern.occursInAt_iff.mp hoc h hh
  let Z : Subshift.ofForbidden (↑F : Set (Pattern B ℤ)) := ⟨z, hz_mem⟩
  have hPhi_left : (Φ Z).1 (-((R + 1 + k₂ : ℕ) : ℤ)) = true := by
    rw [hΦ_code Z, slidingBlockCode_apply]
    have hblock : (fun u : U ↦ Z.1 (-((R + 1 + k₂ : ℕ) : ℤ) + u.1)) =
        (fun u : U ↦ (x k₂).1 (-((R + 1 + k₂ : ℕ) : ℤ) + u.1)) := by
      ext u
      have hu := (hmU_le u.1 u.2).2
      exact hz_left _ (by omega)
    rw [hblock, ← slidingBlockCode_apply U f (x k₂).1, ← hΦ_code (x k₂), hx k₂]
    simp [y]
  have hPhi_zero : (Φ Z).1 0 = true := by
    rw [hΦ_code Z, slidingBlockCode_apply]
    have hblock : (fun u : U ↦ Z.1 (0 + u.1)) = (fun u : U ↦ (x k₂).1 (0 + u.1)) := by
      ext u
      have hu := (hmU_le u.1 u.2).2
      exact hz_left _ (by omega)
    rw [hblock, ← slidingBlockCode_apply U f (x k₂).1, ← hΦ_code (x k₂), hx k₂]
    simp [y]
  have hPhi_right : (Φ Z).1 ((R + 1 + k₁ : ℕ) : ℤ) = true := by
    rw [hΦ_code Z, slidingBlockCode_apply]
    have hblock : (fun u : U ↦ Z.1 (((R + 1 + k₁ : ℕ) : ℤ) + u.1)) =
        (fun u : U ↦ (x k₁).1 (((R + 1 + k₁ : ℕ) : ℤ) + u.1)) := by
      ext u
      have hu := (hmU_le u.1 u.2).1
      exact hz_right _ (by omega)
    rw [hblock, ← slidingBlockCode_apply U f (x k₁).1, ← hΦ_code (x k₁), hx k₁]
    simp [y]
  have hgap := mem_nonSoficGapSubshift_iff.mp (Φ Z).2
    (-((R + 1 + k₂ : ℕ) : ℤ)) 0 ((R + 1 + k₁ : ℕ) : ℤ) (by omega) (by omega)
    hPhi_left hPhi_zero hPhi_right
  omega

/-- **Source Discrepancy 2 (`nonSoficSupport_counterexample`)**: `diracZero` on
`nonSoficGapSubshift` is a shift-invariant probability measure represented by `constFalseRep`
(`IsStochasticPresentation`, `IsReducedRep`) and is `IsSoficMorphismMeasure`, yet is neither
`IsSoficMeasureUnrestricted` nor `IsSoficMeasure` because its host subshift `nonSoficGapSubshift`
is not sofic (Section 3, lines 294–296, and Theorem 3.1,
lines 322–388). -/
theorem nonSoficSupport_counterexample :
    IsShiftInvariantMeasure nonSoficGapSubshift diracZero ∧
    IsStochasticPresentation constFalseRep ∧
    IsReducedRep constFalseRep ∧
    (∀ w : List Bool, constFalseRep.eval w = wordMeasure diracZero w) ∧
    IsSoficMorphismMeasure nonSoficGapSubshift diracZero ∧
    ¬ IsSoficMeasureUnrestricted nonSoficGapSubshift diracZero ∧
    ¬ IsSoficMeasure nonSoficGapSubshift diracZero := by
  have hinv : IsShiftInvariantMeasure nonSoficGapSubshift diracZero := by
    refine ⟨by dsimp [diracZero]; infer_instance, fun U hU ↦ ?_⟩
    dsimp [diracZero]
    rw [Measure.dirac_apply' _ (((nonSoficGapSubshift.continuous_restrictShift 1).measurable) hU),
      Measure.dirac_apply' _ hU]
    rfl
  have hstoch : IsStochasticPresentation constFalseRep := by
    refine ⟨⟨fun i ↦ ?_, fun c i j ↦ ?_, fun j ↦ ?_⟩,
      ⟨fun i j ↦ ?_, fun i ↦ ?_⟩, ⟨fun i ↦ ?_, ?_⟩, fun j ↦ ?_, ?_⟩
    · fin_cases i; norm_num [constFalseRep]
    · cases c <;> fin_cases i <;> fin_cases j <;> norm_num [constFalseRep]
    · fin_cases j; norm_num [constFalseRep]
    · simp only [Fintype.sum_bool, Matrix.add_apply]
      fin_cases i; fin_cases j; norm_num [constFalseRep]
    · simp only [Fintype.sum_bool, Matrix.add_apply, Fin.sum_univ_one]
      fin_cases i; norm_num [constFalseRep]
    · fin_cases i; norm_num [constFalseRep]
    · norm_num [Fin.sum_univ_one, constFalseRep]
    · fin_cases j; norm_num [constFalseRep]
    · ext j
      fin_cases j
      simp [Matrix.vecMul, dotProduct, constFalseRep]
  have hred : IsReducedRep constFalseRep := by
    refine ⟨span_eq_top_of_single _ fun i ↦ ?_, span_eq_top_of_single _ fun i ↦ ?_⟩
    · fin_cases i
      change Pi.single (0 : Fin 1) (1 : ℝ) ∈ Submodule.span ℝ (Set.range constFalseRep.evalVec)
      rw [show Pi.single (0 : Fin 1) (1 : ℝ) = constFalseRep.evalVec [] by
        ext j; fin_cases j; rw [TauCeti.LinearRepresentation.evalVec_nil]
        norm_num [constFalseRep, Pi.single_apply]]
      exact Submodule.subset_span ⟨[], rfl⟩
    · fin_cases i
      change Pi.single (0 : Fin 1) (1 : ℝ) ∈ Submodule.span ℝ (Set.range (colVec constFalseRep))
      rw [show Pi.single (0 : Fin 1) (1 : ℝ) = colVec constFalseRep [] by
        ext j; fin_cases j; rw [colVec_nil]
        norm_num [constFalseRep, Pi.single_apply]]
      exact Submodule.subset_span ⟨[], rfl⟩
  have heval : ∀ w : List Bool, constFalseRep.eval w = wordMeasure diracZero w := by
    intro w
    have hvec : constFalseRep.evalVec w = if ∀ b ∈ w, b = false then ![1] else ![0] := by
      induction w using List.reverseRecOn with
      | nil =>
        rw [TauCeti.LinearRepresentation.evalVec_nil]
        simp [constFalseRep]
      | append_singleton w a ih =>
        rw [TauCeti.LinearRepresentation.evalVec_append_singleton,
          TauCeti.LinearRepresentation.stepVec_def, ih]
        cases a
        · by_cases hw : ∀ b ∈ w, b = false
          · have hw' : ∀ b ∈ w ++ [false], b = false := fun b hb ↦ by
              rcases List.mem_append.mp hb with hb | hb
              · exact hw b hb
              · simpa using hb
            rw [ite_eq_left hw, ite_eq_left hw']
            ext j; fin_cases j; simp [Matrix.vecMul, dotProduct, constFalseRep]
          · have hw' : ¬ ∀ b ∈ w ++ [false], b = false :=
              fun h ↦ hw fun b hb ↦ h b (by simp [hb])
            rw [ite_eq_right hw, ite_eq_right hw']
            ext j; fin_cases j; simp [Matrix.vecMul, dotProduct, constFalseRep]
        · have hw' : ¬ ∀ b ∈ w ++ [true], b = false :=
            fun h ↦ Bool.false_ne_true (h true (by simp)).symm
          rw [ite_eq_right hw']
          split_ifs <;> ext j <;> fin_cases j <;> simp [Matrix.vecMul, dotProduct, constFalseRep]
    rw [TauCeti.LinearRepresentation.eval_def, hvec, wordMeasure_def, measureReal_def,
      diracZero_def, Measure.dirac_apply' _ (measurableSet_subshiftCylinder nonSoficGapSubshift w)]
    have hmem : (⟨fun _ ↦ false, const_false_mem_nonSoficGapSubshift⟩ : nonSoficGapSubshift) ∈
        subshiftCylinder nonSoficGapSubshift w ↔ ∀ b ∈ w, b = false := by
      simp only [mem_subshiftCylinder_iff, mem_fullCylinder_iff]
      constructor
      · intro h b hb
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
        exact (h i hi).symm
      · intro h i hi
        exact (h w[i] (List.getElem_mem hi)).symm
    by_cases hw : ∀ b ∈ w, b = false
    · have hmem' : (⟨fun _ ↦ false, const_false_mem_nonSoficGapSubshift⟩ :
          nonSoficGapSubshift) ∈ subshiftCylinder nonSoficGapSubshift w := hmem.mpr hw
      rw [ite_eq_left hw, Set.indicator_of_mem hmem']
      simp [dotProduct, constFalseRep]
    · have hmem' : (⟨fun _ ↦ false, const_false_mem_nonSoficGapSubshift⟩ :
          nonSoficGapSubshift) ∉ subshiftCylinder nonSoficGapSubshift w := mt hmem.mp hw
      rw [ite_eq_right hw, Set.indicator_of_notMem hmem']
      simp [dotProduct, constFalseRep]
  have hmor : IsSoficMorphismMeasure nonSoficGapSubshift diracZero := by
    let X : Subshift (Fin 1) ℤ := ⊤
    let μ : Measure X := Measure.dirac ⟨fun _ ↦ 0, trivial⟩
    let v : Fin 1 → ℝ := ![1]
    let M : Matrix (Fin 1) (Fin 1) ℝ := 1
    have hp : IsMarkovPairUnrestricted v M :=
      { probDist := ⟨fun i ↦ by fin_cases i; norm_num [v], by norm_num [Fin.sum_univ_one, v]⟩
        stochasticMat :=
          ⟨fun i j ↦ by fin_cases i; fin_cases j; norm_num [M],
           fun i ↦ by fin_cases i; norm_num [Fin.sum_univ_one, M]⟩
        stationary := by
          ext j
          fin_cases j
          simp [Matrix.vecMul, dotProduct, v, M] }
    have hμ_inv : IsShiftInvariantMeasure X μ := by
      refine ⟨by dsimp [μ]; infer_instance, fun U hU ↦ ?_⟩
      dsimp [μ]
      rw [Measure.dirac_apply' _ (((X.continuous_restrictShift 1).measurable) hU),
        Measure.dirac_apply' _ hU]
      rfl
    have hμ_word : ∀ u : List (Fin 1), wordMeasure μ u = markovWordFun v M u := by
      intro u
      have hmem : (⟨fun _ ↦ (0 : Fin 1), trivial⟩ : X) ∈ subshiftCylinder X u := by
        intro i hi
        exact (Fin.eq_zero _).symm
      have htr : ∀ (a : Fin 1) (l : List (Fin 1)), markovTransitionProd M a l = 1 := by
        intro a l
        induction l generalizing a with
        | nil => simp
        | cons b bs ih =>
          rw [markovTransitionProd_cons, ih b, mul_one]
          fin_cases a; fin_cases b; simp [M]
      rw [wordMeasure_def, measureReal_def,
        Measure.dirac_apply' _ (measurableSet_subshiftCylinder X u), Set.indicator_of_mem hmem]
      cases u with
      | nil => simp
      | cons a us =>
        rw [markovWordFun_cons, htr a us, mul_one]
        fin_cases a
        simp [v]
    have hμ_unres : IsOneStepMarkovMeasureUnrestricted X μ :=
      ⟨hμ_inv, v, M, hp, le_top, hμ_word⟩
    let ϕ : X → nonSoficGapSubshift :=
      fun _ ↦ ⟨fun _ ↦ false, const_false_mem_nonSoficGapSubshift⟩
    have hϕ_mor : X.IsMorphism nonSoficGapSubshift ϕ :=
      ⟨continuous_const, fun _ _ ↦ rfl⟩
    have hmap : μ.map ϕ = diracZero := by
      have : IsProbabilityMeasure μ := hμ_inv.isProbability
      rw [Measure.map_const]
      simp [diracZero]
    exact ⟨Fin 1, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, X, μ, ϕ, Subshift.isOfFiniteType_top, hμ_unres, hϕ_mor, hmap⟩
  have hnotUnres : ¬ IsSoficMeasureUnrestricted nonSoficGapSubshift diracZero := by
    rintro ⟨B, tB, dB, mB, bB, ftB, iB, X, μ, ϕ, hX, _, hϕ, _⟩
    exact nonSoficGapSubshift_not_isSofic ⟨B, tB, dB, inferInstance, iB, X, ϕ, hX, hϕ⟩
  have hnotSofic : ¬ IsSoficMeasure nonSoficGapSubshift diracZero :=
    fun h ↦ hnotUnres h.toUnrestricted
  exact ⟨hinv, hstoch, hred, heval, hmor, hnotUnres, hnotSofic⟩

end NonSoficSupportCounterexample

/-! ### 3. Shift-Invariance Counterexample for Lemma 4.5 (`nonInvTwoPoint`) -/

section NonInvariantCounterexample

private def stepFalseFull : (⊤ : Subshift Bool ℤ) := ⟨fun z ↦ decide (z < 0), trivial⟩

/-- Non-shift-invariant two-point probability measure on `⊤ : Subshift Bool ℤ` agreeing with
`twoPointMeasure` on all forward cylinder sets `subshiftCylinder ⊤ w`. -/
@[expose]
def nonInvTwoPoint : Measure (⊤ : Subshift Bool ℤ) :=
  (1 / 2 : ENNReal) • Measure.dirac ⟨fun z ↦ decide (z < 0), trivial⟩ +
    (1 / 2 : ENNReal) • Measure.dirac ⟨fun _ ↦ true, trivial⟩

/-- Definitional expansion of `nonInvTwoPoint`. -/
theorem nonInvTwoPoint_def :
    nonInvTwoPoint =
      (1 / 2 : ENNReal) • Measure.dirac ⟨fun z ↦ decide (z < 0), trivial⟩ +
        (1 / 2 : ENNReal) • Measure.dirac ⟨fun _ ↦ true, trivial⟩ := rfl

private lemma nonInvTwoPoint_apply {s : Set (⊤ : Subshift Bool ℤ)} (hs : MeasurableSet s)
    [Decidable (stepFalseFull ∈ s)] [Decidable (constTrueFull ∈ s)] :
    nonInvTwoPoint s =
      (if stepFalseFull ∈ s then (1 / 2 : ENNReal) else 0) +
        (if constTrueFull ∈ s then (1 / 2 : ENNReal) else 0) := by
  change ((1 / 2 : ENNReal) • Measure.dirac stepFalseFull +
      (1 / 2 : ENNReal) • Measure.dirac constTrueFull) s = _
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]
  by_cases h1 : stepFalseFull ∈ s <;> by_cases h2 : constTrueFull ∈ s <;>
    simp [Set.indicator, h1, h2]

/-- **Source Discrepancy 3 (`nonInvariant_lemmaJM_counterexample`)**: `nonInvTwoPoint` is a
Borel probability measure on `⊤ : Subshift Bool ℤ` having identical word measures to
`twoPointMeasure` (and hence satisfying `0 < μ̂([b])` and the division-form Lemma 4.5, lines
577–604, identity), yet is **not** shift-invariant and therefore **not**
`IsOneStepMarkovMeasureUnrestricted`. -/
theorem nonInvariant_lemmaJM_counterexample :
    IsProbabilityMeasure nonInvTwoPoint ∧
    (∀ w : List Bool, wordMeasure nonInvTwoPoint w = wordMeasure twoPointMeasure w) ∧
    (∀ b : Bool, 0 < wordMeasure nonInvTwoPoint [b]) ∧
    (∀ (a b : Bool) (w : List Bool),
      wordMeasure nonInvTwoPoint (a :: b :: w) =
        wordMeasure nonInvTwoPoint [a, b] * wordMeasure nonInvTwoPoint (b :: w) /
          wordMeasure nonInvTwoPoint [b]) ∧
    ¬ IsShiftInvariantMeasure ⊤ nonInvTwoPoint ∧
    ¬ IsOneStepMarkovMeasureUnrestricted ⊤ nonInvTwoPoint := by
  classical
  have hprob : IsProbabilityMeasure nonInvTwoPoint := ⟨by
    rw [nonInvTwoPoint_apply MeasurableSet.univ]
    simp [ENNReal.inv_two_add_inv_two]⟩
  have hword_eq : ∀ w : List Bool,
      wordMeasure nonInvTwoPoint w = wordMeasure twoPointMeasure w := by
    intro w
    rw [wordMeasure_def, wordMeasure_def, measureReal_def, measureReal_def,
      nonInvTwoPoint_apply (measurableSet_subshiftCylinder ⊤ w),
      twoPointMeasure_apply (measurableSet_subshiftCylinder ⊤ w)]
    have hstep_eq : stepFalseFull ∈ subshiftCylinder ⊤ w ↔
        constFalseFull ∈ subshiftCylinder ⊤ w := by
      simp only [mem_subshiftCylinder_iff, mem_fullCylinder_iff, stepFalseFull, constFalseFull]
      refine forall₂_congr fun i _ ↦ ?_
      simp [show ¬ (i : ℤ) < 0 by omega]
    by_cases hs : stepFalseFull ∈ subshiftCylinder ⊤ w
    · rw [ite_eq_left hs, ite_eq_left (hstep_eq.mp hs)]
    · rw [ite_eq_right hs, ite_eq_right (mt hstep_eq.mpr hs)]
  have hpos1 : ∀ b : Bool, 0 < wordMeasure nonInvTwoPoint [b] := fun b ↦ by
    rw [hword_eq [b]]
    exact twoPointMeasure_counterexample.2.2.2.2.2.1 b
  have hjm : ∀ (a b : Bool) (w : List Bool),
      wordMeasure nonInvTwoPoint (a :: b :: w) =
        wordMeasure nonInvTwoPoint [a, b] * wordMeasure nonInvTwoPoint (b :: w) /
          wordMeasure nonInvTwoPoint [b] := fun a b w ↦ by
    simp only [hword_eq]
    exact twoPointMeasure_counterexample.2.2.2.2.2.2.1 a b w
  have hnotInv : ¬ IsShiftInvariantMeasure ⊤ nonInvTwoPoint := by
    intro hinv
    let U : Set (⊤ : Subshift Bool ℤ) := {x | x.1 (-1) = false}
    have hU_closed : IsClosed U :=
      isClosed_eq ((continuous_apply (-1 : ℤ)).comp continuous_subtype_val) continuous_const
    have heq := hinv.shift_invariant U hU_closed.measurableSet
    have hpre_meas : MeasurableSet ((⊤ : Subshift Bool ℤ).restrictShift 1 ⁻¹' U) :=
      ((⊤ : Subshift Bool ℤ).continuous_restrictShift 1).measurable hU_closed.measurableSet
    rw [nonInvTwoPoint_apply hpre_meas, nonInvTwoPoint_apply hU_closed.measurableSet] at heq
    have hs_pre : stepFalseFull ∈ (⊤ : Subshift Bool ℤ).restrictShift 1 ⁻¹' U := by
      simp [U, stepFalseFull, shift_apply]
    have ht_pre : constTrueFull ∉ (⊤ : Subshift Bool ℤ).restrictShift 1 ⁻¹' U := by
      simp [U, constTrueFull, shift_apply]
    have hs_U : stepFalseFull ∉ U := by
      simp [U, stepFalseFull]
    have ht_U : constTrueFull ∉ U := by
      simp [U, constTrueFull]
    rw [ite_eq_left hs_pre, ite_eq_right ht_pre, ite_eq_right hs_U, ite_eq_right ht_U,
      add_zero, zero_add] at heq
    simp at heq
  have hnotMarkov : ¬ IsOneStepMarkovMeasureUnrestricted ⊤ nonInvTwoPoint :=
    fun hm ↦ hnotInv hm.1
  exact ⟨hprob, hword_eq, hpos1, hjm, hnotInv, hnotMarkov⟩

end NonInvariantCounterexample

/-! ### 4. Joint Standing-Hypothesis Non-Vacuity Witness -/

section StandingNonVacuity

/-- Joint non-vacuity witness for the standing hypotheses in this source-discrepancy module:
`Subshift Bool ℤ` is nonempty, the symmetric `2`-state fair coin pair on `Bool` forms a
non-trivial irreducible Markov pair whose `1`-step Markov measure on `⊤ : Subshift Bool ℤ` is a
positive-cylinder sofic measure, `twoPointMeasure` is `IsSoficMeasureUnrestricted`, and
`diracZero` is a shift-invariant probability measure on `nonSoficGapSubshift`. -/
theorem errata_standing_nonvacuous :
    Nonempty (Subshift Bool ℤ) ∧
    (∃ (v : Bool → ℝ) (M : Matrix Bool Bool ℝ) (ν : Measure (⊤ : Subshift Bool ℤ)),
      IsMarkovPair v M ∧ IsOneStepMarkovMeasure ⊤ ν ∧ IsSoficMeasure ⊤ ν ∧
      0 < wordMeasure ν [false] ∧ 0 < wordMeasure ν [true]) ∧
    IsSoficMeasureUnrestricted ⊤ twoPointMeasure ∧
    IsShiftInvariantMeasure nonSoficGapSubshift diracZero := by
  let v : Bool → ℝ := fun _ ↦ 1 / 2
  let M : Matrix Bool Bool ℝ := Matrix.of fun _ _ ↦ 1 / 2
  have hp : IsMarkovPair v M :=
    { probDist := ⟨fun _ ↦ by norm_num [v], by norm_num [Fintype.sum_bool, v]⟩
      stochasticMat :=
        ⟨fun _ _ ↦ by norm_num [M], fun _ ↦ by norm_num [Fintype.sum_bool, M]⟩
      stationary := by
        ext b
        cases b <;> simp [Matrix.vecMul, dotProduct, v, M]
      irreducible := by
        rw [Matrix.isIrreducible_iff_exists_pow_pos (fun _ _ ↦ by norm_num [M])]
        intro i j
        refine ⟨1, Nat.one_pos, ?_⟩
        simp [M] }
  obtain ⟨ν, hν_inv, hν_word⟩ :=
    exists_markovMeasure hp.toIsMarkovPairUnrestricted (⊤ : Subshift Bool ℤ) le_top
  have hν_markov : IsOneStepMarkovMeasure ⊤ ν := ⟨hν_inv, v, M, hp, le_top, hν_word⟩
  have hν_sofic : IsSoficMeasure ⊤ ν :=
    ⟨Bool, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, ⊤, ν, id, Subshift.isOfFiniteType_top, hν_markov,
      Subshift.isFactorMap_id ⊤, Measure.map_id⟩
  have hpos_f : 0 < wordMeasure ν [false] := by
    rw [hν_word [false]]
    simp [v]
  have hpos_t : 0 < wordMeasure ν [true] := by
    rw [hν_word [true]]
    simp [v]
  exact ⟨⟨⊤⟩, ⟨v, M, ν, hp, hν_markov, hν_sofic, hpos_f, hpos_t⟩,
    twoPointMeasure_counterexample.2.2.2.2.2.2.2.2.1,
    nonSoficSupport_counterexample.1⟩

end StandingNonVacuity

end Papers.arxiv_2604_11212
