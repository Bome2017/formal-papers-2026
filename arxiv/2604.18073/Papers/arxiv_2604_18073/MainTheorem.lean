module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tian Caolin, "Pick-up Sticks and the
   General Fibonacci Numbers", arXiv:2604.18073, https://arxiv.org/abs/2604.18073. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2604_18073.IteratedIntegral

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Main Theorem, Specializations, and Concrete Witnesses

This module assembles the main polygon-avoidance theorem (Theorem `\ref{Mainresult}`) of Tian
Caolin's *Pick-up Sticks and the General Fibonacci Numbers* (`arXiv:2604.18073`), together with
specializations and an explicit product-uniform sample-space witness.

## Main declarations

* `Papers.arxiv_2604_18073.prob_not_canFormPolygon_eq`,
  `Papers.arxiv_2604_18073.probReal_not_canFormPolygon_eq`: exact `ℝ≥0∞` and `ℝ`-valued
  avoidance probabilities for `Polygon.CanFormPolygon (k + 1)` (`2 ≤ k`, `k - 2 ≤ n`).
* `Papers.arxiv_2604_18073.prob_not_canFormStrictPolygon_eq`,
  `Papers.arxiv_2604_18073.probReal_not_canFormStrictPolygon_eq`: exact `ℝ≥0∞` and `ℝ`-valued
  avoidance probabilities for `Polygon.CanFormStrictPolygon (k + 1)` (`2 ≤ k`, `k - 2 ≤ n`).
* `Papers.arxiv_2604_18073.probReal_not_canFormPolygon_ge_of_isUniform`,
  `Papers.arxiv_2604_18073.probReal_not_canFormStrictPolygon_ge_of_isUniform`: direct
  `MeasureTheory.pdf.IsUniform _ (Set.Icc 0 1)` formulations for `3 ≤ k ≤ n`.
* `Papers.arxiv_2604_18073.probReal_not_canFormPolygon_two`,
  `Papers.arxiv_2604_18073.probReal_not_canFormStrictPolygon_two`: `k = 2` triangle avoidance
  yielding the reciprocal Fibonacci factorial `∏_{l=1}^n 1 / Fib_l`.
* `Papers.arxiv_2604_18073.probReal_not_canFormPolygon_succ`,
  `Papers.arxiv_2604_18073.probReal_not_canFormStrictPolygon_succ`,
  `Papers.arxiv_2604_18073.probReal_not_canFormPolygon_self`: `n = k + 1` single-polygon
  avoidance `1 / k!`.
* `Papers.arxiv_2604_18073.matA_four_eq`, `Papers.arxiv_2604_18073.tetranacci_rec`,
  `Papers.arxiv_2604_18073.tetranacci_values`,
  `Papers.arxiv_2604_18073.probReal_not_canFormPolygon_four`,
  `Papers.arxiv_2604_18073.probReal_not_canFormPolygon_four_five`,
  `Papers.arxiv_2604_18073.probReal_not_canFormPolygon_four_six`: `k = 4` pentagon example,
  Tetranacci initial values, and explicit evaluations `1 / 24` (`n = 5`) and `1 / 336` (`n = 6`).
* `Papers.arxiv_2604_18073.iIndepFun_eval_pi_uniformMeasure`,
  `Papers.arxiv_2604_18073.hasLaw_eval_pi_uniformMeasure`,
  `Papers.arxiv_2604_18073.pi_uniformMeasure_not_canFormPolygon_eq`,
  `Papers.arxiv_2604_18073.pi_uniformMeasure_pentagon_six`: concrete `[0, 1]^n` product uniform
  probability space witness confirming joint hypothesis inhabitation.

## Source correspondence

* `main.tex`:
  * Abstract (`k ≥ 2`) and Section 1 (`k = 2` Fibonacci factorial, `n = k + 1` equal to `1 / k!`):
    `probReal_not_canFormPolygon_two`, `probReal_not_canFormPolygon_succ`,
    `probReal_not_canFormPolygon_self`.
  * Section 2, Theorem `\ref{Mainresult}`: `prob_not_canFormPolygon_eq`,
    `probReal_not_canFormPolygon_eq`, `prob_not_canFormStrictPolygon_eq`,
    `probReal_not_canFormStrictPolygon_eq`, `probReal_not_canFormPolygon_ge_of_isUniform`,
    `probReal_not_canFormStrictPolygon_ge_of_isUniform`.
  * Section 2, Example (`k = 4` pentagon, lines 231–255): `matA_four_eq`, `tetranacci_rec`,
    `tetranacci_values`, `probReal_not_canFormPolygon_four`,
    `probReal_not_canFormStrictPolygon_four`, `probReal_not_canFormPolygon_four_five`,
    `probReal_not_canFormPolygon_four_six`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set PaperLib
open scoped ENNReal Matrix

namespace Papers.arxiv_2604_18073

/-! ### Main probability formula for `(k + 1)`-gon avoidance -/

private lemma prod_kStepFib_eq_one_of_le {k n : ℕ} (hk : 2 ≤ k) (hnk : n ≤ k) :
    ∏ l ∈ Finset.Icc 1 (n + 2 - k), 1 / (kStepFib k (l : ℤ) : ℝ) = 1 := by
  refine Finset.prod_eq_one fun l hl ↦ ?_
  rw [Finset.mem_Icc] at hl
  have h12 : l = 1 ∨ l = 2 := by omega
  rcases h12 with rfl | rfl
  · simp
  · simp [kStepFib_two (by omega : 1 ≤ k)]

private lemma prod_thm1DenomFactor_inv_eq_one_of_le {k n : ℕ} (hk : 2 ≤ k) (hn : k - 2 ≤ n)
    (hnk : n ≤ k) :
    ∏ i ∈ Finset.Icc 1 (k - 2),
        1 / ((kStepFib k ((n : ℤ) - i + 1) : ℝ) -
          ∑ j ∈ Finset.Icc 1 (k - i - 1),
            ((k - i - j : ℕ) : ℝ) * (kStepFib k ((n : ℤ) - k + j) : ℝ)) = 1 := by
  by_cases hn1 : 1 ≤ n
  · refine Finset.prod_eq_one fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [thm1DenomFactor_eq_vecRExt hk hn1 hi.1 hi.2]
    by_cases hlt : n < k
    · have hvec := vecRExt_of_lt hk (by omega : n - 1 < k) ⟨i - 1, by omega⟩
      have hle : i - 1 ≤ n - 1 := by omega
      simp [hvec, hle]
    · have hnk_eq : n = k := by omega
      subst hnk_eq
      rw [vecRExt_sub_one hk]
      norm_num
  · have hk2 : k = 2 := by omega
    simp [hk2]

private lemma thm1_product_nonneg {k n : ℕ} (hk : 2 ≤ k) (hn : k - 2 ≤ n) :
    0 ≤
      (∏ l ∈ Finset.Icc 1 (n + 2 - k), 1 / (kStepFib k (l : ℤ) : ℝ)) *
        ∏ i ∈ Finset.Icc 1 (k - 2),
          1 / ((kStepFib k ((n : ℤ) - i + 1) : ℝ) -
            ∑ j ∈ Finset.Icc 1 (k - i - 1),
              ((k - i - j : ℕ) : ℝ) * (kStepFib k ((n : ℤ) - k + j) : ℝ)) := by
  refine mul_nonneg ?_ ?_
  · refine Finset.prod_nonneg fun l _ ↦ ?_
    exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  · refine Finset.prod_nonneg fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have h1 := one_le_thm1DenomFactor hk hn hi.1 hi.2
    exact div_nonneg zero_le_one (le_trans zero_le_one h1)

private lemma hasLaw_uniformMeasure_of_isUniform_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : pdf.IsUniform X (Set.Icc (0 : ℝ) 1) P volume) :
    HasLaw X (TauCeti.Probability.uniformMeasure 0 1) P := by
  have hcond : ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1) =
      TauCeti.Probability.uniformMeasure 0 1 := by
    rw [TauCeti.Probability.uniformMeasure_eq_smul, ProbabilityTheory.cond,
      Real.volume_Icc, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  exact ⟨hX.aemeasurable, hX.map_eq.trans hcond⟩

/-- Exact `ℝ≥0∞`-valued probability that `n` independent unit-uniform stick lengths contain no
`k + 1` sticks forming a planar `(k + 1)`-gon (`2 ≤ k`, `k - 2 ≤ n`). -/
theorem prob_not_canFormPolygon_eq {k n : ℕ} (hk : 2 ≤ k) (hn : k - 2 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Fin n → Ω → ℝ} (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    P {ω | ¬ Polygon.CanFormPolygon (k + 1) (fun i ↦ U i ω)} =
      ENNReal.ofReal
        ((∏ l ∈ Finset.Icc 1 (n + 2 - k), 1 / (kStepFib k (l : ℤ) : ℝ)) *
          ∏ i ∈ Finset.Icc 1 (k - 2),
            1 / ((kStepFib k ((n : ℤ) - i + 1) : ℝ) -
              ∑ j ∈ Finset.Icc 1 (k - i - 1),
                ((k - i - j : ℕ) : ℝ) * (kStepFib k ((n : ℤ) - k + j) : ℝ))) := by
  by_cases hkn : k ≤ n
  · rw [prob_not_canFormPolygon_eq_lintegral hk hindep hlaw]
    exact lintegral_regionSet_eq_prod_kStepFib hk hkn
  · have hnk : n ≤ k := by omega
    rw [prob_not_canFormPolygon_of_le hnk U, prod_kStepFib_eq_one_of_le hk hnk,
      prod_thm1DenomFactor_inv_eq_one_of_le hk hn hnk, mul_one, ENNReal.ofReal_one]

/-- Exact `ℝ`-valued probability that `n` independent unit-uniform stick lengths contain no `k + 1`
sticks forming a planar `(k + 1)`-gon (`2 ≤ k`, `k - 2 ≤ n`). -/
theorem probReal_not_canFormPolygon_eq {k n : ℕ} (hk : 2 ≤ k) (hn : k - 2 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Fin n → Ω → ℝ} (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    P.real {ω | ¬ Polygon.CanFormPolygon (k + 1) (fun i ↦ U i ω)} =
      (∏ l ∈ Finset.Icc 1 (n + 2 - k), 1 / (kStepFib k (l : ℤ) : ℝ)) *
        ∏ i ∈ Finset.Icc 1 (k - 2),
          1 / ((kStepFib k ((n : ℤ) - i + 1) : ℝ) -
            ∑ j ∈ Finset.Icc 1 (k - i - 1),
              ((k - i - j : ℕ) : ℝ) * (kStepFib k ((n : ℤ) - k + j) : ℝ)) := by
  rw [Measure.real, prob_not_canFormPolygon_eq hk hn hindep hlaw,
    ENNReal.toReal_ofReal (thm1_product_nonneg hk hn)]

/-- Exact `ℝ≥0∞`-valued probability that `n` independent unit-uniform stick lengths contain no
`k + 1` sticks forming a strict planar `(k + 1)`-gon (`2 ≤ k`, `k - 2 ≤ n`). -/
theorem prob_not_canFormStrictPolygon_eq {k n : ℕ} (hk : 2 ≤ k) (hn : k - 2 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Fin n → Ω → ℝ} (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    P {ω | ¬ Polygon.CanFormStrictPolygon (k + 1) (fun i ↦ U i ω)} =
      ENNReal.ofReal
        ((∏ l ∈ Finset.Icc 1 (n + 2 - k), 1 / (kStepFib k (l : ℤ) : ℝ)) *
          ∏ i ∈ Finset.Icc 1 (k - 2),
            1 / ((kStepFib k ((n : ℤ) - i + 1) : ℝ) -
              ∑ j ∈ Finset.Icc 1 (k - i - 1),
                ((k - i - j : ℕ) : ℝ) * (kStepFib k ((n : ℤ) - k + j) : ℝ))) := by
  rw [← prob_not_canFormPolygon_eq_prob_not_canFormStrictPolygon hk hindep hlaw]
  exact prob_not_canFormPolygon_eq hk hn hindep hlaw

/-- Exact `ℝ`-valued probability that `n` independent unit-uniform stick lengths contain no `k + 1`
sticks forming a strict planar `(k + 1)`-gon (`2 ≤ k`, `k - 2 ≤ n`). -/
theorem probReal_not_canFormStrictPolygon_eq {k n : ℕ} (hk : 2 ≤ k) (hn : k - 2 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Fin n → Ω → ℝ} (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    P.real {ω | ¬ Polygon.CanFormStrictPolygon (k + 1) (fun i ↦ U i ω)} =
      (∏ l ∈ Finset.Icc 1 (n + 2 - k), 1 / (kStepFib k (l : ℤ) : ℝ)) *
        ∏ i ∈ Finset.Icc 1 (k - 2),
          1 / ((kStepFib k ((n : ℤ) - i + 1) : ℝ) -
            ∑ j ∈ Finset.Icc 1 (k - i - 1),
              ((k - i - j : ℕ) : ℝ) * (kStepFib k ((n : ℤ) - k + j) : ℝ)) := by
  rw [Measure.real, prob_not_canFormStrictPolygon_eq hk hn hindep hlaw,
    ENNReal.toReal_ofReal (thm1_product_nonneg hk hn)]

/-- Closed `[0, 1]` uniform-law variant of the weak `(k + 1)`-gon avoidance formula for
`3 ≤ k ≤ n`, written with `n - k + 2`. -/
theorem probReal_not_canFormPolygon_ge_of_isUniform {k n : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Fin n → Ω → ℝ} (hindep : iIndepFun U P)
    (hlaw : ∀ i, pdf.IsUniform (U i) (Set.Icc (0 : ℝ) 1) P volume) :
    P.real {ω | ¬ Polygon.CanFormPolygon (k + 1) (fun i ↦ U i ω)} =
      (∏ l ∈ Finset.Icc 1 (n - k + 2), 1 / (kStepFib k (l : ℤ) : ℝ)) *
        ∏ i ∈ Finset.Icc 1 (k - 2),
          1 / ((kStepFib k ((n : ℤ) - i + 1) : ℝ) -
            ∑ j ∈ Finset.Icc 1 (k - i - 1),
              ((k - i - j : ℕ) : ℝ) * (kStepFib k ((n : ℤ) - k + j) : ℝ)) := by
  have heq : n - k + 2 = n + 2 - k := by omega
  rw [heq]
  exact probReal_not_canFormPolygon_eq (by omega) (by omega) hindep
    fun i ↦ hasLaw_uniformMeasure_of_isUniform_Icc (hlaw i)

/-- Closed `[0, 1]` uniform-law variant of the strict `(k + 1)`-gon avoidance formula for
`3 ≤ k ≤ n`, written with `n - k + 2`. -/
theorem probReal_not_canFormStrictPolygon_ge_of_isUniform {k n : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Fin n → Ω → ℝ} (hindep : iIndepFun U P)
    (hlaw : ∀ i, pdf.IsUniform (U i) (Set.Icc (0 : ℝ) 1) P volume) :
    P.real {ω | ¬ Polygon.CanFormStrictPolygon (k + 1) (fun i ↦ U i ω)} =
      (∏ l ∈ Finset.Icc 1 (n - k + 2), 1 / (kStepFib k (l : ℤ) : ℝ)) *
        ∏ i ∈ Finset.Icc 1 (k - 2),
          1 / ((kStepFib k ((n : ℤ) - i + 1) : ℝ) -
            ∑ j ∈ Finset.Icc 1 (k - i - 1),
              ((k - i - j : ℕ) : ℝ) * (kStepFib k ((n : ℤ) - k + j) : ℝ)) := by
  have heq : n - k + 2 = n + 2 - k := by omega
  rw [heq]
  exact probReal_not_canFormStrictPolygon_eq (by omega) (by omega) hindep
    fun i ↦ hasLaw_uniformMeasure_of_isUniform_Icc (hlaw i)

/-! ### Specializations: `k = 2` triangles and `n = k + 1` single `(k + 1)`-gons -/

/-- For `k = 2`, the probability that no three of `n` independent unit-uniform stick lengths can
form a triangle equals `∏ l ∈ Finset.Icc 1 n, 1 / (Nat.fib l : ℝ)`. -/
theorem probReal_not_canFormPolygon_two (n : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Fin n → Ω → ℝ} (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    P.real {ω | ¬ Polygon.CanFormPolygon 3 (fun i ↦ U i ω)} =
      ∏ l ∈ Finset.Icc 1 n, 1 / (Nat.fib l : ℝ) := by
  rw [probReal_not_canFormPolygon_eq (k := 2) le_rfl (Nat.zero_le n) hindep hlaw]
  simp only [Nat.sub_self, Finset.Icc_eq_empty_of_lt (by decide : 0 < 1), Finset.prod_empty,
    mul_one, show n + 2 - 2 = n by omega]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [kStepFib_two_eq_fib (Int.natCast_nonneg l), Int.toNat_natCast]

/-- Strict triangle specialization (`k = 2`): the probability that no three of `n` independent
unit-uniform stick lengths can form a nondegenerate, non-collinear triangle equals
`∏ l ∈ Finset.Icc 1 n, 1 / (Nat.fib l : ℝ)`. -/
theorem probReal_not_canFormStrictPolygon_two (n : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Fin n → Ω → ℝ} (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    P.real {ω | ¬ Polygon.CanFormStrictPolygon 3 (fun i ↦ U i ω)} =
      ∏ l ∈ Finset.Icc 1 n, 1 / (Nat.fib l : ℝ) := by
  have heq : P {ω | ¬ Polygon.CanFormPolygon 3 (fun i ↦ U i ω)} =
      P {ω | ¬ Polygon.CanFormStrictPolygon 3 (fun i ↦ U i ω)} :=
    prob_not_canFormPolygon_eq_prob_not_canFormStrictPolygon (k := 2) le_rfl hindep hlaw
  rw [Measure.real, ← heq, ← Measure.real]
  exact probReal_not_canFormPolygon_two n hindep hlaw

private lemma prod_fin_sub_eq_factorial :
    ∀ k : ℕ, ∏ i : Fin k, ((k - i.1 : ℕ) : ℝ) = (k.factorial : ℝ)
  | 0 => by simp
  | k + 1 => by
    rw [Fin.prod_univ_succ, Nat.factorial_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub, Nat.cast_mul]
    congr 1
    exact prod_fin_sub_eq_factorial k

/-- For `n = k + 1` sticks (`2 ≤ k`), the probability that they cannot form a `(k + 1)`-gon
equals `1 / (k.factorial : ℝ)`. -/
theorem probReal_not_canFormPolygon_succ {k : ℕ} (hk : 2 ≤ k)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Fin (k + 1) → Ω → ℝ} (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    P.real {ω | ¬ Polygon.CanFormPolygon (k + 1) (fun i ↦ U i ω)} = 1 / (k.factorial : ℝ) := by
  have hint : P {ω | ¬ Polygon.CanFormPolygon (k + 1) (fun i ↦ U i ω)} =
      ENNReal.ofReal (1 / (k.factorial : ℝ)) := by
    rw [prob_not_canFormPolygon_eq_lintegral hk hindep hlaw, ← regionSet_def,
      lintegral_regionSet_eq_prod_vecR hk (by omega : k ≤ k + 1)]
    congr 1
    have hfirst : ∏ l ∈ Finset.Icc 1 (k + 1 - k), (vecR k l ⟨k - 1, by omega⟩)⁻¹ = 1 := by
      have hIcc : Finset.Icc 1 (k + 1 - k) = {1} := by
        rw [show k + 1 - k = 1 by omega, Finset.Icc_self]
      rw [hIcc, Finset.prod_singleton, Int.natCast_one, vecR_apply_last hk le_rfl, kStepFib_one,
        Nat.cast_one, inv_one]
    have hR2 : vecR k (((k + 1 : ℕ) : ℤ) - k + 1) = fun i : Fin k ↦ ((k - i.1 : ℕ) : ℝ) := by
      ext i
      have harg : ((k + 1 : ℕ) : ℤ) - k + 1 = 1 + 1 := by omega
      rw [harg, vecR_add_one le_rfl, vecR_one, matA_mulVec_apply hk]
      have hik : i.1 ≤ k := by omega
      have hsub1 : ((k - i.1 : ℕ) : ℝ) = (k : ℝ) - (i.1 : ℝ) := Nat.cast_sub hik
      rw [mul_one, hsub1]
      ring
    rw [hfirst, one_mul, hR2]
    dsimp only
    rw [Finset.prod_inv_distrib, prod_fin_sub_eq_factorial k, one_div]
  rw [Measure.real, hint, ENNReal.toReal_ofReal (by positivity)]

/-- Strict `n = k + 1` specialization (`2 ≤ k`): the probability that `k + 1` independent
unit-uniform stick lengths cannot form a strict `(k + 1)`-gon equals `1 / (k.factorial : ℝ)`. -/
theorem probReal_not_canFormStrictPolygon_succ {k : ℕ} (hk : 2 ≤ k)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Fin (k + 1) → Ω → ℝ} (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    P.real {ω | ¬ Polygon.CanFormStrictPolygon (k + 1) (fun i ↦ U i ω)} =
      1 / (k.factorial : ℝ) := by
  have heq : P {ω | ¬ Polygon.CanFormPolygon (k + 1) (fun i ↦ U i ω)} =
      P {ω | ¬ Polygon.CanFormStrictPolygon (k + 1) (fun i ↦ U i ω)} :=
    prob_not_canFormPolygon_eq_prob_not_canFormStrictPolygon hk hindep hlaw
  rw [Measure.real, ← heq, ← Measure.real]
  exact probReal_not_canFormPolygon_succ hk hindep hlaw

/-- The probability that `n` independent unit-uniform stick lengths (`3 ≤ n`) cannot form an
`n`-gon equals `1 / ((n - 1).factorial : ℝ)`. -/
theorem probReal_not_canFormPolygon_self {n : ℕ} (hn : 3 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Fin n → Ω → ℝ} (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    P.real {ω | ¬ Polygon.CanFormPolygon n (fun i ↦ U i ω)} = 1 / ((n - 1).factorial : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact probReal_not_canFormPolygon_succ (k := k) (by omega) hindep hlaw

/-! ### Pentagon example (`k = 4`) and Tetranacci specializations -/

/-- Explicit $4 \times 4$ matrix formula for `matA 4`. -/
theorem matA_four_eq :
    matA 4 =
      Matrix.of (fun i j : Fin 4 ↦
        (![![1, 0, 0, 3], ![1, 0, 0, 2], ![0, 1, 0, 1], ![0, 0, 1, 0]] :
          Fin 4 → Fin 4 → ℝ) i j) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matA_apply] <;> norm_num

/-- Four-step recurrence satisfied by the Tetranacci sequence `kStepFib 4 l` for `2 ≤ l`. -/
theorem tetranacci_rec {l : ℤ} (hl : 2 ≤ l) :
    kStepFib 4 l =
      kStepFib 4 (l - 1) + kStepFib 4 (l - 2) + kStepFib 4 (l - 3) + kStepFib 4 (l - 4) := by
  rw [kStepFib_rec hl]
  have hIcc : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
  rw [hIcc]
  simp [add_assoc]

/-- First six values of the Tetranacci sequence `kStepFib 4`. -/
theorem tetranacci_values :
    kStepFib 4 1 = 1 ∧ kStepFib 4 2 = 1 ∧ kStepFib 4 3 = 2 ∧
      kStepFib 4 4 = 4 ∧ kStepFib 4 5 = 8 ∧ kStepFib 4 6 = 15 := by
  have h1 : kStepFib 4 1 = 1 := kStepFib_one 4
  have h2 : kStepFib 4 2 = 1 := kStepFib_two (by decide)
  have h3 : kStepFib 4 3 = 2 := by
    rw [tetranacci_rec (by omega), show (3 - 1 : ℤ) = 2 by rfl, show (3 - 2 : ℤ) = 1 by rfl,
      show (3 - 3 : ℤ) = 0 by rfl, show (3 - 4 : ℤ) = -1 by rfl, h2, h1, kStepFib_zero,
      kStepFib_of_nonpos (by omega)]
  have h4 : kStepFib 4 4 = 4 := by
    rw [tetranacci_rec (by omega), show (4 - 1 : ℤ) = 3 by rfl, show (4 - 2 : ℤ) = 2 by rfl,
      show (4 - 3 : ℤ) = 1 by rfl, show (4 - 4 : ℤ) = 0 by rfl, h3, h2, h1, kStepFib_zero]
  have h5 : kStepFib 4 5 = 8 := by
    rw [tetranacci_rec (by omega), show (5 - 1 : ℤ) = 4 by rfl, show (5 - 2 : ℤ) = 3 by rfl,
      show (5 - 3 : ℤ) = 2 by rfl, show (5 - 4 : ℤ) = 1 by rfl, h4, h3, h2, h1]
  have h6 : kStepFib 4 6 = 15 := by
    rw [tetranacci_rec (by omega), show (6 - 1 : ℤ) = 5 by rfl, show (6 - 2 : ℤ) = 4 by rfl,
      show (6 - 3 : ℤ) = 3 by rfl, show (6 - 4 : ℤ) = 2 by rfl, h5, h4, h3, h2]
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private lemma prod_four_rhs_eq {n : ℕ} :
    (∏ l ∈ Finset.Icc 1 (n + 2 - 4), 1 / (kStepFib 4 (l : ℤ) : ℝ)) *
        ∏ i ∈ Finset.Icc (1 : ℕ) (4 - 2),
          1 / ((kStepFib 4 ((n : ℤ) - (i : ℕ) + 1) : ℝ) -
            ∑ j ∈ Finset.Icc (1 : ℕ) (4 - i - 1),
              ((4 - i - j : ℕ) : ℝ) * (kStepFib 4 ((n : ℤ) - (4 : ℕ) + (j : ℕ)) : ℝ)) =
      (1 / (((kStepFib 4 ((n : ℤ) - 1) : ℝ) - (kStepFib 4 ((n : ℤ) - 3) : ℝ)) *
        ((kStepFib 4 (n : ℤ) : ℝ) - (kStepFib 4 ((n : ℤ) - 2) : ℝ) -
          2 * (kStepFib 4 ((n : ℤ) - 3) : ℝ)))) *
        ∏ i ∈ Finset.Icc 1 (n - 2), 1 / (kStepFib 4 (i : ℤ) : ℝ) := by
  have hIcc2 : Finset.Icc (1 : ℕ) (4 - 2) = ({1, 2} : Finset ℕ) := by decide
  have hIcc12 : Finset.Icc (1 : ℕ) 2 = ({1, 2} : Finset ℕ) := by decide
  have hIcc11 : Finset.Icc (1 : ℕ) 1 = ({1} : Finset ℕ) := by decide
  rw [show n + 2 - 4 = n - 2 by omega, hIcc2, Finset.prod_pair (by decide)]
  simp only [Nat.cast_one, Nat.cast_ofNat, hIcc12, hIcc11,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Finset.sum_singleton]
  have ha1 : (n : ℤ) - (1 : ℤ) + 1 = (n : ℤ) := by omega
  have ha2 : (n : ℤ) - (2 : ℤ) + 1 = (n : ℤ) - 1 := by omega
  have hb1 : (n : ℤ) - (4 : ℤ) + (1 : ℤ) = (n : ℤ) - 3 := by omega
  have hb2 : (n : ℤ) - (4 : ℤ) + (2 : ℤ) = (n : ℤ) - 2 := by omega
  rw [ha1, ha2, hb1, hb2]
  have hinv :
      (1 / ((kStepFib 4 (n : ℤ) : ℝ) -
          (((4 - 1 - 1 : ℕ) : ℝ) * (kStepFib 4 ((n : ℤ) - 3) : ℝ) +
            ((4 - 1 - 2 : ℕ) : ℝ) * (kStepFib 4 ((n : ℤ) - 2) : ℝ)))) *
        (1 / ((kStepFib 4 ((n : ℤ) - 1) : ℝ) -
          ((4 - 2 - 1 : ℕ) : ℝ) * (kStepFib 4 ((n : ℤ) - 3) : ℝ))) =
      1 / (((kStepFib 4 ((n : ℤ) - 1) : ℝ) - (kStepFib 4 ((n : ℤ) - 3) : ℝ)) *
        ((kStepFib 4 (n : ℤ) : ℝ) - (kStepFib 4 ((n : ℤ) - 2) : ℝ) -
          2 * (kStepFib 4 ((n : ℤ) - 3) : ℝ))) := by
    rw [one_div_mul_one_div, mul_comm]
    rw [show ((4 - 1 - 1 : ℕ) : ℝ) = 2 by norm_num,
      show ((4 - 1 - 2 : ℕ) : ℝ) = 1 by norm_num]
    congr 1
    ring
  rw [hinv, mul_comm]

/-- Pentagon specialization (`k = 4`, `2 ≤ n`): probability that no `5` of `n` independent
unit-uniform stick lengths can form a pentagon. -/
theorem probReal_not_canFormPolygon_four {n : ℕ} (hn : 2 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Fin n → Ω → ℝ} (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    P.real {ω | ¬ Polygon.CanFormPolygon 5 (fun i ↦ U i ω)} =
      (1 / (((kStepFib 4 ((n : ℤ) - 1) : ℝ) - (kStepFib 4 ((n : ℤ) - 3) : ℝ)) *
        ((kStepFib 4 (n : ℤ) : ℝ) - (kStepFib 4 ((n : ℤ) - 2) : ℝ) -
          2 * (kStepFib 4 ((n : ℤ) - 3) : ℝ)))) *
        ∏ i ∈ Finset.Icc 1 (n - 2), 1 / (kStepFib 4 (i : ℤ) : ℝ) := by
  rw [probReal_not_canFormPolygon_eq (k := 4) (by omega) (by omega) hindep hlaw, prod_four_rhs_eq]

/-- Strict pentagon specialization (`k = 4`, `2 ≤ n`): probability that no `5` of `n` independent
unit-uniform stick lengths can form a strict pentagon. -/
theorem probReal_not_canFormStrictPolygon_four {n : ℕ} (hn : 2 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Fin n → Ω → ℝ} (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    P.real {ω | ¬ Polygon.CanFormStrictPolygon 5 (fun i ↦ U i ω)} =
      (1 / (((kStepFib 4 ((n : ℤ) - 1) : ℝ) - (kStepFib 4 ((n : ℤ) - 3) : ℝ)) *
        ((kStepFib 4 (n : ℤ) : ℝ) - (kStepFib 4 ((n : ℤ) - 2) : ℝ) -
          2 * (kStepFib 4 ((n : ℤ) - 3) : ℝ)))) *
        ∏ i ∈ Finset.Icc 1 (n - 2), 1 / (kStepFib 4 (i : ℤ) : ℝ) := by
  rw [probReal_not_canFormStrictPolygon_eq (k := 4) (by omega) (by omega) hindep hlaw,
    prod_four_rhs_eq]

/-- Pentagon probability for `n = 5` independent unit-uniform sticks equals `1 / 24`. -/
theorem probReal_not_canFormPolygon_four_five
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Fin 5 → Ω → ℝ} (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    P.real {ω | ¬ Polygon.CanFormPolygon 5 (fun i ↦ U i ω)} = 1 / 24 := by
  rw [probReal_not_canFormPolygon_four (n := 5) (by omega) hindep hlaw]
  have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  obtain ⟨h1, h2, h3, h4, h5, _⟩ := tetranacci_values
  rw [show (5 - 2 : ℕ) = 3 by decide, hIcc]
  norm_num [h1, h2, h3, h4, h5]

/-- Pentagon probability for `n = 6` independent unit-uniform sticks equals `1 / 336`. -/
theorem probReal_not_canFormPolygon_four_six
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Fin 6 → Ω → ℝ} (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    P.real {ω | ¬ Polygon.CanFormPolygon 5 (fun i ↦ U i ω)} = 1 / 336 := by
  rw [probReal_not_canFormPolygon_four (n := 6) (by omega) hindep hlaw]
  have hIcc : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := tetranacci_values
  rw [show (6 - 2 : ℕ) = 4 by decide, hIcc]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton, Nat.cast_one,
    Nat.cast_ofNat]
  norm_num [h1, h2, h3, h4, h5, h6]

/-! ### Concrete `[0, 1]^n` uniform sample-space inhabitation witness -/

/-- On the product uniform measure `Measure.pi (fun _ : Fin n ↦ uniformMeasure 0 1)`, the
coordinate projections are mutually independent. -/
theorem iIndepFun_eval_pi_uniformMeasure (n : ℕ) :
    iIndepFun (fun i (ω : Fin n → ℝ) ↦ ω i)
      (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1) :=
  iIndepFun_pi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ aemeasurable_id)

/-- On the product uniform measure `Measure.pi (fun _ : Fin n ↦ uniformMeasure 0 1)`, each
coordinate projection has law `TauCeti.Probability.uniformMeasure 0 1`. -/
theorem hasLaw_eval_pi_uniformMeasure (n : ℕ) (i : Fin n) :
    HasLaw (fun ω : Fin n → ℝ ↦ ω i) (TauCeti.Probability.uniformMeasure 0 1)
      (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1) :=
  ⟨(measurable_pi_apply i).aemeasurable,
    (measurePreserving_eval (fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1) i).map_eq⟩

/-- Instantiation of the `(k + 1)`-gon avoidance formula on the concrete product space
`(Fin n → ℝ, Measure.pi (fun _ ↦ uniformMeasure 0 1))` (`2 ≤ k`, `k - 2 ≤ n`). -/
theorem pi_uniformMeasure_not_canFormPolygon_eq {k n : ℕ} (hk : 2 ≤ k) (hn : k - 2 ≤ n) :
    (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).real
        {ω : Fin n → ℝ | ¬ Polygon.CanFormPolygon (k + 1) ω} =
      (∏ l ∈ Finset.Icc 1 (n + 2 - k), 1 / (kStepFib k (l : ℤ) : ℝ)) *
        ∏ i ∈ Finset.Icc 1 (k - 2),
          1 / ((kStepFib k ((n : ℤ) - i + 1) : ℝ) -
            ∑ j ∈ Finset.Icc 1 (k - i - 1),
              ((k - i - j : ℕ) : ℝ) * (kStepFib k ((n : ℤ) - k + j) : ℝ)) :=
  probReal_not_canFormPolygon_eq hk hn (iIndepFun_eval_pi_uniformMeasure n)
    (hasLaw_eval_pi_uniformMeasure n)

/-- Concrete non-vacuity evaluation on the product uniform space: the probability that `6`
independent unit-uniform sticks cannot form a pentagon (`k = 4, n = 6`) equals `1 / 336`. -/
theorem pi_uniformMeasure_pentagon_six :
    (Measure.pi fun _ : Fin 6 ↦ TauCeti.Probability.uniformMeasure 0 1).real
        {ω : Fin 6 → ℝ | ¬ Polygon.CanFormPolygon 5 ω} = 1 / 336 :=
  probReal_not_canFormPolygon_four_six (iIndepFun_eval_pi_uniformMeasure 6)
    (hasLaw_eval_pi_uniformMeasure 6)

end Papers.arxiv_2604_18073
