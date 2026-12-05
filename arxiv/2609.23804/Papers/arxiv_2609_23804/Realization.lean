module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Normalized Orbit Frames and
   Essential Spectrum", arXiv:2609.23804, https://arxiv.org/abs/2609.23804. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fredholm.EssentialSpectrum
public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame
public import Papers.arxiv_2609_23804.AtomicStructure
public import Papers.arxiv_2609_23804.BergmanRiesz
public import Papers.arxiv_2609_23804.CircleHarmonic
public import Papers.arxiv_2609_23804.HyperbolicDisk
public import Papers.arxiv_2609_23804.MeasureModel
public import Papers.arxiv_2609_23804.OuterSpectrum
public import Papers.arxiv_2609_23804.SpectralBridge

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Atomic Measure Construction, Operator Realization, and Solution of Problem 1.1

Formalization of the main theorems of James Tian, *Normalized Orbit Frames and Essential Spectrum*
(`arXiv:2609.23804`, Section 4, `thm:4-4`, `thm:4-5`, and `prob:1-1`):

1. **Atomic measure realization (`thm:4-4`, `eq:4-5`, `eq:4-6`)**: for every closed subset
   `E ⊆ Metric.sphere (0 : ℂ) 1` with `0 < haarCircle.real E`, there exist absolute constants
   `a, C > 0` and a finite purely atomic measure `μ = ∑_{λ ∈ Λ} δ(λ)³ δ_λ` on `Metric.ball 0 1`
   whose atoms are distinct, bounded away from `0`, isolated in `Metric.ball 0 1`, accumulate at
   `E` on the unit circle, satisfy two-sided moment bounds
   `c · haarCircle.real E / (n + 1)² ≤ moment μ n ≤ C / ((n + 1)(n + 2))`, and make the
   normalized monomials `(normMonomial μ)` a Hilbert frame for `Lp ℂ 2 μ` with frame bounds
   `a ≤ A_E ≤ B_E ≤ C / haarCircle.real E`.
2. **Operator realization and converse (`thm:4-5`, `eq:4-7`, `eq:4-8`, `prob:1-1`)**: a closed
   nonempty subset `E ⊆ Metric.sphere (0 : ℂ) 1` occurs as `essentialSpectrum ℂ T` for a bounded
   normal operator `T` admitting a normalized orbit frame if and only if `0 < haarCircle.real E`.
   Moreover, when `0 < haarCircle.real E`, `T` may be chosen invertible, diagonal with simple
   eigenvalues, with cyclic vector `g`, and normalized orbit frame bounds
   `a ≤ A_E ≤ B_E ≤ C / haarCircle.real E`; conversely, any normalized orbit frame with upper
   bound `B` satisfies `1 ≤ B * haarCircle.real E`.

## Main declarations

- `exists_atomicMeasure_frame_of_isClosed_sphere` (`thm:4-4`, `eq:4-5`, `eq:4-6`)
- `exists_normal_operator_frame_of_isClosed_sphere` (`thm:4-5` forward direction, `eq:4-7`)
- `besselBound_mul_haarCircle_ge_one_of_essentialSpectrum_eq` (`thm:4-5` converse, `eq:4-8`)
- `exists_normal_operator_normalizedOrbit_frame_iff` (`thm:4-5` equivalence)
- `solution_problem_1_1` (`prob:1-1`)

## Source correspondence

From `orbit.tex` (`arXiv:2609.23804`):

- `\label{thm:4-4}`, `\label{eq:4-6}`:
  `exists_atomicMeasure_frame_of_isClosed_sphere`.
- `\label{thm:4-5}`, `\label{eq:4-8}`:
  `exists_normal_operator_frame_of_isClosed_sphere`,
  `besselBound_mul_haarCircle_ge_one_of_essentialSpectrum_eq`,
  `exists_normal_operator_normalizedOrbit_frame_iff`.
- `\label{prob:1-1}`: `solution_problem_1_1`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2609_23804

/-! ### 1. Moment formulas and elementary integral bounds (`eq:4-11`, `eq:4-5`) -/

section MomentEstimates

private lemma moment_atomicMeasure_eq_tsum {ι : Type*} {lam : ι → ℂ}
    (hlam : ∀ j, lam j ∈ Metric.ball (0 : ℂ) 1) {w : ι → ℝ} (hw_pos : ∀ j, 0 < w j)
    (hw_sum : Summable w) (n : ℕ) :
    Summable (fun j : ι ↦ w j * ‖lam j‖ ^ (2 * n)) ∧
      moment (atomicMeasure lam w) n = ∑' j : ι, w j * ‖lam j‖ ^ (2 * n) := by
  have hsum : Summable (fun j : ι ↦ w j * ‖lam j‖ ^ (2 * n)) := by
    refine Summable.of_nonneg_of_le
      (fun j ↦ mul_nonneg (hw_pos j).le (pow_nonneg (norm_nonneg _) _)) (fun j ↦ ?_) hw_sum
    have hnorm : ‖lam j‖ ≤ 1 := by
      have hb := hlam j
      rw [Metric.mem_ball, dist_zero_right] at hb
      exact hb.le
    calc w j * ‖lam j‖ ^ (2 * n)
        ≤ w j * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hnorm) (hw_pos j).le
      _ = w j := mul_one _
  refine ⟨hsum, ?_⟩
  have hfin : IsFiniteMeasure (atomicMeasure lam w) := isFiniteMeasure_atomicMeasure hw_pos hw_sum
  rw [moment_def, integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) _) (by fun_prop)]
  have hlint : (∫⁻ z : ℂ, ENNReal.ofReal (‖z‖ ^ (2 * n)) ∂atomicMeasure lam w) =
      ∑' j : ι, ENNReal.ofReal (w j * ‖lam j‖ ^ (2 * n)) := by
    rw [atomicMeasure_def, lintegral_sum_measure]
    refine tsum_congr fun j ↦ ?_
    rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, ENNReal.ofReal_mul (hw_pos j).le]
  rw [hlint, ← ENNReal.ofReal_tsum_of_nonneg
    (fun j ↦ mul_nonneg (hw_pos j).le (pow_nonneg (norm_nonneg _) _)) hsum,
    ENNReal.toReal_ofReal (tsum_nonneg fun j ↦
      mul_nonneg (hw_pos j).le (pow_nonneg (norm_nonneg _) _))]

private lemma hasDerivAt_one_sub (t : ℝ) : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
  have h : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) - x) (0 - 1) t :=
    (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
  simpa using h

private lemma integral_one_sub_pow_succ (k : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ (k + 1) = 1 / ((k : ℝ) + 2) := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ -(1 - x) ^ (k + 2) / ((k : ℝ) + 2)) ((1 - t) ^ (k + 1)) t := by
    intro t _
    have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (k + 2))
        (((k + 2 : ℕ) : ℝ) * (1 - t) ^ (k + 1) * (-1)) t :=
      (hasDerivAt_one_sub t).pow (k + 2)
    refine (h2.neg.div_const _).congr_deriv ?_
    have hk : (k : ℝ) + 2 ≠ 0 := by positivity
    push_cast; field_simp [hk]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun x : ℝ ↦ (1 - x) ^ (k + 1)).intervalIntegrable _ _)]
  simp [neg_div, one_div]

private lemma integral_mul_one_sub_pow (k : ℕ) :
    ∫ t in (0 : ℝ)..1, t * (1 - t) ^ k = 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ -x * (1 - x) ^ (k + 1))
        (-(1 - t) ^ (k + 1) + ((k : ℝ) + 1) * t * (1 - t) ^ k) t := by
    intro t _
    have hneg_id : HasDerivAt (fun x : ℝ ↦ -x) (-1) t := (hasDerivAt_id t).neg
    have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * (1 - t) ^ k * (-1)) t :=
      (hasDerivAt_one_sub t).pow (k + 1)
    refine (hneg_id.mul h2).congr_deriv ?_
    push_cast; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun x : ℝ ↦
      -(1 - x) ^ (k + 1) + ((k : ℝ) + 1) * x * (1 - x) ^ k).intervalIntegrable _ _)
  simp only [sub_self, zero_pow (Nat.succ_ne_zero k), mul_zero, neg_zero, sub_zero] at hftc
  rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun y : ℝ ↦ -(1 - y) ^ (k + 1)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun y : ℝ ↦
        ((k : ℝ) + 1) * y * (1 - y) ^ k).intervalIntegrable _ _),
    intervalIntegral.integral_neg, integral_one_sub_pow_succ k] at hftc
  have hpull : (∫ t in (0 : ℝ)..1, ((k : ℝ) + 1) * t * (1 - t) ^ k) =
      ((k : ℝ) + 1) * ∫ t in (0 : ℝ)..1, t * (1 - t) ^ k := by
    have heq : (fun t : ℝ ↦ ((k : ℝ) + 1) * t * (1 - t) ^ k) =
        fun t : ℝ ↦ ((k : ℝ) + 1) * (t * (1 - t) ^ k) := by ext t; ring
    rw [heq, intervalIntegral.integral_const_mul]
  rw [hpull] at hftc
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have hlin : ((k : ℝ) + 1) * (∫ t in (0 : ℝ)..1, t * (1 - t) ^ k) = 1 / ((k : ℝ) + 2) := by
    linarith
  calc ∫ t in (0 : ℝ)..1, t * (1 - t) ^ k
      = (((k : ℝ) + 1) * ∫ t in (0 : ℝ)..1, t * (1 - t) ^ k) / ((k : ℝ) + 1) := by field_simp [hk1]
    _ = (1 / ((k : ℝ) + 2)) / ((k : ℝ) + 1) := by rw [hlin]
    _ = 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by field_simp [hk1, hk2]

private lemma integral_sq_mul_one_sub_pow {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * ∫ t in (0 : ℝ)..1, t ^ 2 * (1 - t) ^ (n - 1) =
      2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ -x ^ 2 * (1 - x) ^ (m + 1))
        (-2 * t * (1 - t) ^ (m + 1) + ((m : ℝ) + 1) * t ^ 2 * (1 - t) ^ m) t := by
    intro t _
    have hsq : HasDerivAt (fun x : ℝ ↦ -x ^ 2) (-2 * t) t := by
      convert (hasDerivAt_pow 2 t).neg using 1; ring
    have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (m + 1))
        (((m + 1 : ℕ) : ℝ) * (1 - t) ^ m * (-1)) t :=
      (hasDerivAt_one_sub t).pow (m + 1)
    refine (hsq.mul h2).congr_deriv ?_
    push_cast; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun x : ℝ ↦
      -2 * x * (1 - x) ^ (m + 1) + ((m : ℝ) + 1) * x ^ 2 * (1 - x) ^ m).intervalIntegrable _ _)
  simp only [sub_self, zero_pow (Nat.succ_ne_zero m), zero_pow (by norm_num : 2 ≠ 0),
    mul_zero, zero_mul, neg_zero, sub_zero] at hftc
  rw [intervalIntegral.integral_add
    ((by fun_prop : Continuous fun y : ℝ ↦ -2 * y * (1 - y) ^ (m + 1)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun y : ℝ ↦
      ((m : ℝ) + 1) * y ^ 2 * (1 - y) ^ m).intervalIntegrable _ _)] at hftc
  have h1 : (∫ t in (0 : ℝ)..1, -2 * t * (1 - t) ^ (m + 1)) =
      (-2) * ∫ t in (0 : ℝ)..1, t * (1 - t) ^ (m + 1) := by
    have heq : (fun t : ℝ ↦ -2 * t * (1 - t) ^ (m + 1)) =
        fun t : ℝ ↦ (-2) * (t * (1 - t) ^ (m + 1)) := by ext t; ring
    rw [heq, intervalIntegral.integral_const_mul]
  have h2 : (∫ t in (0 : ℝ)..1, ((m : ℝ) + 1) * t ^ 2 * (1 - t) ^ m) =
      ((m : ℝ) + 1) * ∫ t in (0 : ℝ)..1, t ^ 2 * (1 - t) ^ m := by
    have heq : (fun t : ℝ ↦ ((m : ℝ) + 1) * t ^ 2 * (1 - t) ^ m) =
        fun t : ℝ ↦ ((m : ℝ) + 1) * (t ^ 2 * (1 - t) ^ m) := by ext t; ring
    rw [heq, intervalIntegral.integral_const_mul]
  rw [h1, h2, integral_mul_one_sub_pow (m + 1)] at hftc
  push_cast at hftc ⊢; ring_nf at hftc ⊢; linarith

private lemma integrableOn_uIoc_indicator_mul (δ c : ℝ) (k : ℕ) :
    Integrable (fun t : ℝ ↦ (if δ ≤ t then c else 0) * (1 - t) ^ k)
      (volume.restrict (Set.uIoc (0 : ℝ) 1)) := by
  rw [Set.uIoc_of_le zero_le_one]
  have hcont : Continuous fun t : ℝ ↦ c * (1 - t) ^ k := by fun_prop
  have hint : Integrable (fun t : ℝ ↦ c * (1 - t) ^ k)
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  refine (hint.indicator (measurableSet_Ici (a := δ))).congr (Eventually.of_forall fun t ↦ ?_)
  by_cases h : δ ≤ t <;> simp [Set.indicator, h]

private lemma intervalIntegrable_indicator_mul (δ c : ℝ) (k : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦ (if δ ≤ t then c else 0) * (1 - t) ^ k) volume 0 1 := by
  refine ⟨?_, ?_⟩
  · have h := integrableOn_uIoc_indicator_mul δ c k
    rwa [Set.uIoc_of_le zero_le_one] at h
  · rw [Set.Ioc_eq_empty (by norm_num)]
    exact integrableOn_empty

private lemma delta_cubed_mul_one_sub_pow_le_integral {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    δ ^ 3 * (1 - δ) ^ n ≤
      (n : ℝ) * ∫ t in (0 : ℝ)..1, (if δ ≤ t then δ ^ 3 else 0) * (1 - t) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hderiv : ∀ t ∈ Set.uIcc δ 1,
      HasDerivAt (fun x : ℝ ↦ -δ ^ 3 * (1 - x) ^ (m + 1))
        (((m : ℝ) + 1) * δ ^ 3 * (1 - t) ^ m) t := by
    intro t _
    have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (m + 1))
        (((m + 1 : ℕ) : ℝ) * (1 - t) ^ m * (-1)) t :=
      (hasDerivAt_one_sub t).pow (m + 1)
    refine ((hasDerivAt_const t (-δ ^ 3)).mul h2).congr_deriv ?_
    push_cast; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun x : ℝ ↦
      ((m : ℝ) + 1) * δ ^ 3 * (1 - x) ^ m).intervalIntegrable _ _)
  simp only [sub_self, zero_pow (Nat.succ_ne_zero m), mul_zero, zero_sub] at hftc
  have hint_all := intervalIntegrable_indicator_mul δ (δ ^ 3) m
  have hδ_mem : δ ∈ Set.uIcc (0 : ℝ) 1 := Set.mem_uIcc.mpr (Or.inl ⟨hδ0, hδ1⟩)
  have hsplit : (∫ t in (0 : ℝ)..1, (if δ ≤ t then δ ^ 3 else 0) * (1 - t) ^ m) =
      (∫ t in (0 : ℝ)..δ, (if δ ≤ t then δ ^ 3 else 0) * (1 - t) ^ m) +
        (∫ t in δ..1, (if δ ≤ t then δ ^ 3 else 0) * (1 - t) ^ m) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_all.mono_set (Set.uIcc_subset_uIcc_left hδ_mem))
      (hint_all.mono_set (Set.uIcc_subset_uIcc_right hδ_mem))).symm
  have hint0 : (∫ t in (0 : ℝ)..δ, (if δ ≤ t then δ ^ 3 else 0) * (1 - t) ^ m) = 0 := by
    rw [intervalIntegral.integral_of_le hδ0]
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    rw [ae_iff]
    refine measure_mono_null (fun t ht ↦ ?_) (measure_singleton δ)
    simp only [Set.mem_ofPred_eq, Classical.not_imp, Set.mem_Ioc, Set.mem_singleton_iff] at ht ⊢
    by_cases hle : δ ≤ t
    · exact le_antisymm ht.1.2 hle
    · exact absurd (by simp [hle]) ht.2
  have hint1 : (∫ t in δ..1, (if δ ≤ t then δ ^ 3 else 0) * (1 - t) ^ m) =
      ∫ t in δ..1, δ ^ 3 * (1 - t) ^ m := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hδ1] at ht; simp [ht.1]
  have hpull : (∫ t in δ..1, ((m : ℝ) + 1) * δ ^ 3 * (1 - t) ^ m) =
      ((m : ℝ) + 1) * ∫ t in δ..1, δ ^ 3 * (1 - t) ^ m := by
    have heq : (fun t : ℝ ↦ ((m : ℝ) + 1) * δ ^ 3 * (1 - t) ^ m) =
        fun t : ℝ ↦ ((m : ℝ) + 1) * (δ ^ 3 * (1 - t) ^ m) := by ext t; ring
    rw [heq, intervalIntegral.integral_const_mul]
  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
  rw [hsplit, hint0, zero_add, hint1]; push_cast; linarith

private lemma one_sub_pow_ge_exp_neg_one (n : ℕ) {δ : ℝ} (hδ : δ ≤ 1 / ((n : ℝ) + 1)) :
    Real.exp (-1) ≤ (1 - δ) ^ n := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  have h1δ_ge : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 - δ := by
    have h1 : (n : ℝ) / ((n : ℝ) + 1) = 1 - 1 / ((n : ℝ) + 1) := by
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne]; ring
    linarith
  have hexp_le : (((n : ℝ) + 1) / (n : ℝ)) ^ n ≤ Real.exp 1 := by
    have hadd : ((n : ℝ) + 1) / (n : ℝ) ≤ Real.exp (1 / (n : ℝ)) := by
      have heq : ((n : ℝ) + 1) / (n : ℝ) = 1 / (n : ℝ) + 1 := by field_simp [hn_pos.ne']; ring
      rw [heq]; exact Real.add_one_le_exp _
    calc (((n : ℝ) + 1) / (n : ℝ)) ^ n
        ≤ (Real.exp (1 / (n : ℝ))) ^ n := pow_le_pow_left₀ (by positivity) hadd n
      _ = Real.exp ((n : ℝ) * (1 / (n : ℝ))) := (Real.exp_nat_mul _ n).symm
      _ = Real.exp 1 := by field_simp [hn_pos.ne']
  have hinv_le : Real.exp (-1) ≤ ((n : ℝ) / ((n : ℝ) + 1)) ^ n := by
    rw [Real.exp_neg]
    have h1 := inv_anti₀ (by positivity : (0 : ℝ) < (((n : ℝ) + 1) / (n : ℝ)) ^ n) hexp_le
    rwa [← inv_pow, inv_div] at h1
  exact hinv_le.trans (pow_le_pow_left₀ (by positivity) h1δ_ge n)

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 1) :
    IntervalIntegrable (fun t : ℝ ↦ ∑ i ∈ s, f i t) volume 0 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s')).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_interval {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 1) :
    (∫ t in (0 : ℝ)..1, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in (0 : ℝ)..1, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
      simp only [Finset.sum_insert ha]
      have hsum_int :=
        intervalIntegrable_finset_sum s' f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      rw [intervalIntegral.integral_add (hf a (Finset.mem_insert_self a s')) hsum_int,
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

end MomentEstimates

/-! ### 2. Atomic measure realization (`thm:4-4`, `eq:4-5`, `eq:4-6`) -/

section AtomicRealization

private lemma mem_ball_of_mem_gammaSector {E : Set ℂ} (hE : E ⊆ Metric.sphere (0 : ℂ) 1)
    {z : ℂ} (hz : z ∈ gammaSector E) : z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [gammaSector_def] at hz
  obtain ⟨r, ⟨hr0, hr1⟩, ζ, hζ, rfl⟩ := hz
  have hζ1 : ‖ζ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hE hζ
  rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by linarith), hζ1, mul_one]
  exact hr1

private lemma half_lt_norm_of_mem_gammaSector {E : Set ℂ} (hE : E ⊆ Metric.sphere (0 : ℂ) 1)
    {z : ℂ} (hz : z ∈ gammaSector E) : 1 / 2 < ‖z‖ := by
  rw [gammaSector_def] at hz
  obtain ⟨r, ⟨hr0, _⟩, ζ, hζ, rfl⟩ := hz
  have hζ1 : ‖ζ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hE hζ
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hζ1, mul_one]
  exact hr0

private theorem moment_atomicMeasure_bounds_of_massAccum {E : Set ℂ}
    (hE_pos : 0 < haarCircle.real E)
    {Λ : Set ℂ} {c_M C_M : ℝ}
    (hball : ∀ j : Λ, j.1 ∈ Metric.ball (0 : ℂ) 1)
    (hmass : ∀ t : ℝ, 0 < t → t ≤ 1 →
      c_M * haarCircle.real E * t ^ 2 ≤ massAccum Λ t ∧ massAccum Λ t ≤ C_M * t ^ 2)
    (hw_pos : ∀ j : Λ, 0 < (diskDelta j.1) ^ 3)
    (hw_sum : Summable (fun j : Λ ↦ (diskDelta j.1) ^ 3)) :
    let μ := atomicMeasure (Subtype.val : Λ → ℂ) (fun j : Λ ↦ (diskDelta j.1) ^ 3)
    ∀ n : ℕ,
      (c_M * Real.exp (-1) * haarCircle.real E) / ((n : ℝ) + 1) ^ 2 ≤ moment μ n ∧
        moment μ n ≤ (2 * C_M) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  intro μ n
  have hδ_le_one : ∀ j : Λ, diskDelta j.1 ≤ 1 := by
    intro j
    rw [diskDelta_def]
    nlinarith [norm_nonneg j.1]
  have hmom_formula : Summable (fun j : Λ ↦ (diskDelta j.1) ^ 3 * (1 - diskDelta j.1) ^ n) ∧
      moment μ n = ∑' j : Λ, (diskDelta j.1) ^ 3 * (1 - diskDelta j.1) ^ n := by
    obtain ⟨hs, hval⟩ := moment_atomicMeasure_eq_tsum hball hw_pos hw_sum n
    have heq : (fun j : Λ ↦ (diskDelta j.1) ^ 3 * ‖j.1‖ ^ (2 * n)) =
        fun j : Λ ↦ (diskDelta j.1) ^ 3 * (1 - diskDelta j.1) ^ n := by
      ext j
      rw [diskDelta_def, pow_mul]
      ring
    rw [heq] at hs hval
    exact ⟨hs, hval⟩
  obtain ⟨hs, hval⟩ := hmom_formula
  refine ⟨?_, ?_⟩
  · rw [hval]
    let t : ℝ := 1 / ((n : ℝ) + 1)
    have ht_pos : 0 < t := by dsimp [t]; positivity
    have ht_le_one : t ≤ 1 := by
      dsimp [t]
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨hmass_low, _⟩ := hmass t ht_pos ht_le_one
    rw [massAccum_def] at hmass_low
    have hs_mass : Summable (fun j : Λ ↦ if diskDelta j.1 ≤ t then (diskDelta j.1) ^ 3 else 0) :=
      Summable.of_nonneg_of_le
        (fun j ↦ by split_ifs <;> [exact pow_nonneg (diskDelta_pos (hball j)).le 3; exact le_rfl])
        (fun j ↦ by split_ifs <;> [exact le_rfl; exact pow_nonneg (diskDelta_pos (hball j)).le 3])
        hw_sum
    have htsum_ge :
        Real.exp (-1) * (∑' j : Λ, if diskDelta j.1 ≤ t then (diskDelta j.1) ^ 3 else 0) ≤
          ∑' j : Λ, (diskDelta j.1) ^ 3 * (1 - diskDelta j.1) ^ n := by
      rw [← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun j ↦ ?_) (hs_mass.mul_left (Real.exp (-1))) hs
      by_cases hj : diskDelta j.1 ≤ t
      · simp only [hj, ↓reduceIte]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (one_sub_pow_ge_exp_neg_one n hj)
          (pow_nonneg (diskDelta_pos (hball j)).le 3)
      · simp only [hj, ↓reduceIte, mul_zero]
        have hd : 0 ≤ diskDelta j.1 := (diskDelta_pos (hball j)).le
        have h1d : 0 ≤ 1 - diskDelta j.1 := sub_nonneg.mpr (hδ_le_one j)
        positivity
    calc (c_M * Real.exp (-1) * haarCircle.real E) / ((n : ℝ) + 1) ^ 2
        = Real.exp (-1) * (c_M * haarCircle.real E * t ^ 2) := by
          dsimp [t]
          have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hn1]
      _ ≤ Real.exp (-1) * (∑' j : Λ, if diskDelta j.1 ≤ t then (diskDelta j.1) ^ 3 else 0) :=
          mul_le_mul_of_nonneg_left hmass_low (Real.exp_pos _).le
      _ ≤ ∑' j : Λ, (diskDelta j.1) ^ 3 * (1 - diskDelta j.1) ^ n := htsum_ge
  · rw [hval]
    refine hs.tsum_le_of_sum_le fun F ↦ ?_
    by_cases hn0 : n = 0
    · subst hn0
      simp only [pow_zero, mul_one, Nat.cast_zero, zero_add, one_mul]
      have hmass1 := (hmass 1 zero_lt_one le_rfl).2
      rw [massAccum_def] at hmass1
      have hsum_le : ∑ j ∈ F, (diskDelta j.1) ^ 3 ≤
          ∑' j : Λ, if diskDelta j.1 ≤ 1 then (diskDelta j.1) ^ 3 else 0 := by
        calc ∑ j ∈ F, (diskDelta j.1) ^ 3
            = ∑ j ∈ F, if diskDelta j.1 ≤ 1 then (diskDelta j.1) ^ 3 else 0 := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              symm
              rw [ite_eq_left_iff]
              intro hnot
              exact absurd (hδ_le_one j) hnot
          _ ≤ ∑' j : Λ, if diskDelta j.1 ≤ 1 then (diskDelta j.1) ^ 3 else 0 :=
              Summable.sum_le_tsum F (fun j _ ↦ by
                split_ifs
                · exact pow_nonneg (diskDelta_pos (hball j)).le 3
                · exact le_rfl)
                (Summable.of_nonneg_of_le
                  (fun j ↦ by
                    split_ifs <;> [exact pow_nonneg (diskDelta_pos (hball j)).le 3; exact le_rfl])
                  (fun j ↦ by
                    split_ifs <;> [exact le_rfl; exact pow_nonneg (diskDelta_pos (hball j)).le 3])
                  hw_sum)
      have hdiv : C_M * 1 ^ 2 ≤ (2 * C_M) / 2 := by linarith
      linarith
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hstep1 : ∑ j ∈ F, (diskDelta j.1) ^ 3 * (1 - diskDelta j.1) ^ n ≤
          (n : ℝ) * ∫ t in (0 : ℝ)..1,
            (∑ j ∈ F, if diskDelta j.1 ≤ t then (diskDelta j.1) ^ 3 else 0) *
              (1 - t) ^ (n - 1) := by
        have hsum_int :
            (∫ t in (0 : ℝ)..1,
              (∑ j ∈ F, if diskDelta j.1 ≤ t then (diskDelta j.1) ^ 3 else 0) *
                (1 - t) ^ (n - 1)) =
            ∑ j ∈ F, ∫ t in (0 : ℝ)..1,
              (if diskDelta j.1 ≤ t then (diskDelta j.1) ^ 3 else 0) *
                (1 - t) ^ (n - 1) := by
          have heq : (fun t : ℝ ↦
              (∑ j ∈ F, if diskDelta j.1 ≤ t then (diskDelta j.1) ^ 3 else 0) *
                (1 - t) ^ (n - 1)) =
              fun t : ℝ ↦ ∑ j ∈ F,
                (if diskDelta j.1 ≤ t then (diskDelta j.1) ^ 3 else 0) *
                  (1 - t) ^ (n - 1) := by
            ext t; rw [Finset.sum_mul]
          rw [heq]
          refine integral_finset_sum_interval F _ fun j _ ↦ ?_
          exact intervalIntegrable_indicator_mul (diskDelta j.1) ((diskDelta j.1) ^ 3) (n - 1)
        rw [hsum_int, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact delta_cubed_mul_one_sub_pow_le_integral
          (diskDelta_pos (hball j)).le (hδ_le_one j) hn1
      have hstep2 :
          (∫ t in (0 : ℝ)..1,
            (∑ j ∈ F, if diskDelta j.1 ≤ t then (diskDelta j.1) ^ 3 else 0) *
              (1 - t) ^ (n - 1)) ≤
          ∫ t in (0 : ℝ)..1, (C_M * t ^ 2) * (1 - t) ^ (n - 1) := by
        refine intervalIntegral.integral_mono_on zero_le_one ?_
          ((by fun_prop : Continuous fun t : ℝ ↦
            (C_M * t ^ 2) * (1 - t) ^ (n - 1)).intervalIntegrable _ _) fun t ht ↦ ?_
        · have heq : (fun t : ℝ ↦
              (∑ j ∈ F, if diskDelta j.1 ≤ t then (diskDelta j.1) ^ 3 else 0) *
                (1 - t) ^ (n - 1)) =
              fun t : ℝ ↦ ∑ j ∈ F,
                (if diskDelta j.1 ≤ t then (diskDelta j.1) ^ 3 else 0) *
                  (1 - t) ^ (n - 1) := by
            ext t; rw [Finset.sum_mul]
          rw [heq]
          exact intervalIntegrable_finset_sum F _ fun j _ ↦
            intervalIntegrable_indicator_mul (diskDelta j.1) ((diskDelta j.1) ^ 3) (n - 1)
        · have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg h1t (n - 1))
          by_cases ht0 : t = 0
          · rw [ht0]
            have hzero : (∑ j ∈ F, if diskDelta j.1 ≤ 0 then (diskDelta j.1) ^ 3 else 0) = 0 := by
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              rw [ite_eq_right_iff]
              intro hle
              exact absurd hle (not_le.mpr (diskDelta_pos (hball j)))
            rw [hzero]
            have : 0 ≤ C_M * 0 ^ 2 := by norm_num
            exact this
          · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
            have hmass_t := (hmass t ht_pos ht.2).2
            rw [massAccum_def] at hmass_t
            have hsum_t :
                Summable (fun j : Λ ↦ if diskDelta j.1 ≤ t then (diskDelta j.1) ^ 3 else 0) :=
              Summable.of_nonneg_of_le
                (fun j ↦ by
                  split_ifs <;> [exact pow_nonneg (diskDelta_pos (hball j)).le 3; exact le_rfl])
                (fun j ↦ by
                  split_ifs <;> [exact le_rfl; exact pow_nonneg (diskDelta_pos (hball j)).le 3])
                hw_sum
            exact (Summable.sum_le_tsum F (fun j _ ↦ by
              split_ifs
              · exact pow_nonneg (diskDelta_pos (hball j)).le 3
              · exact le_rfl) hsum_t).trans hmass_t
      have hstep3 : (n : ℝ) * ∫ t in (0 : ℝ)..1, (C_M * t ^ 2) * (1 - t) ^ (n - 1) =
          (2 * C_M) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
        have heq : (fun t : ℝ ↦ (C_M * t ^ 2) * (1 - t) ^ (n - 1)) =
            fun t : ℝ ↦ C_M * (t ^ 2 * (1 - t) ^ (n - 1)) := by ext t; ring
        rw [heq, intervalIntegral.integral_const_mul,
          ← mul_assoc, mul_comm (n : ℝ) C_M, mul_assoc, integral_sq_mul_one_sub_pow hn1]
        ring
      calc ∑ j ∈ F, (diskDelta j.1) ^ 3 * (1 - diskDelta j.1) ^ n
          ≤ (n : ℝ) * ∫ t in (0 : ℝ)..1,
              (∑ j ∈ F, if diskDelta j.1 ≤ t then (diskDelta j.1) ^ 3 else 0) *
                (1 - t) ^ (n - 1) := hstep1
        _ ≤ (n : ℝ) * ∫ t in (0 : ℝ)..1, (C_M * t ^ 2) * (1 - t) ^ (n - 1) :=
            mul_le_mul_of_nonneg_left hstep2 (Nat.cast_nonneg n)
        _ = (2 * C_M) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := hstep3

private theorem isHilbertFrame_normMonomial_of_moment_bounds {E : Set ℂ}
    (hE_pos : 0 < haarCircle.real E) {ι : Type}
    {lam : ι → ℂ} (hinj : Function.Injective lam) (hball : ∀ j : ι, lam j ∈ Metric.ball (0 : ℂ) 1)
    {c_M C_M : ℝ} (hc_M : 0 < c_M) (hC_M : 0 < C_M)
    (hberg_seq : InnerProductSpace.IsRieszSequence ℂ
      (fun j : ι ↦ bergmanNormKernel (lam j)) (1 / 2) (3 / 2))
    (hw_pos : ∀ j : ι, 0 < (diskDelta (lam j)) ^ 3)
    (hw_sum : Summable (fun j : ι ↦ (diskDelta (lam j)) ^ 3))
    (hmom_pos : ∀ n : ℕ, 0 < moment (atomicMeasure lam (fun j : ι ↦ (diskDelta (lam j)) ^ 3)) n)
    (hrad : outerRadius (atomicMeasure lam (fun j : ι ↦ (diskDelta (lam j)) ^ 3)) = 1)
    (hmom_bounds : ∀ n : ℕ,
      (c_M * Real.exp (-1) * haarCircle.real E) / ((n : ℝ) + 1) ^ 2 ≤
        moment (atomicMeasure lam (fun j : ι ↦ (diskDelta (lam j)) ^ 3)) n ∧
      moment (atomicMeasure lam (fun j : ι ↦ (diskDelta (lam j)) ^ 3)) n ≤
        (2 * C_M) / (((n : ℝ) + 1) * ((n : ℝ) + 2))) :
    let μ := atomicMeasure lam (fun j : ι ↦ (diskDelta (lam j)) ^ 3)
    let A_E : ℝ := (1 / C_M) * (1 / 2)
    let B_E : ℝ := ((2 * Real.exp 1) / (c_M * haarCircle.real E)) * (3 / 2)
    InnerProductSpace.IsHilbertFrame ℂ (normMonomial μ) A_E B_E ∧ A_E ≤ B_E := by
  classical
  intro μ A_E B_E
  have : IsFiniteMeasure μ := isFiniteMeasure_atomicMeasure hw_pos hw_sum
  have hμ_cb : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0 := atomicMeasure_closedBall_compl hball
  let c₀ : ℝ := c_M * Real.exp (-1)
  have hc₀_pos : 0 < c₀ := by positivity
  let h : ι → H0Space μ hmom_pos := fun j ↦
    (Real.sqrt ((diskDelta (lam j)) ^ 3) : ℂ) •
      kernelVec (moment μ) hmom_pos
        (fun r hr0 hr1 ↦ moment_summable_of_outerRadius_eq_one hμ_cb hrad hmom_pos hr0 hr1)
        (lam j)
  have hsqrt_w : ∀ j : ι, Real.sqrt ((diskDelta (lam j)) ^ 3) =
      (diskDelta (lam j)) ^ ((3 : ℝ) / 2) := by
    intro j
    have hd : 0 ≤ diskDelta (lam j) := (diskDelta_pos (hball j)).le
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hd]
    norm_num
  have hnorm_comp : ∀ (s : Finset ι) (c : ι → ℂ),
      (1 / C_M) * ‖∑ j ∈ s, c j • bergmanNormKernel (lam j)‖ ^ 2 ≤
        ‖∑ j ∈ s, c j • h j‖ ^ 2 ∧
      ‖∑ j ∈ s, c j • h j‖ ^ 2 ≤
        ((2 * Real.exp 1) / (c_M * haarCircle.real E)) *
          ‖∑ j ∈ s, c j • bergmanNormKernel (lam j)‖ ^ 2 := by
    intro s c
    let c' : ι → ℂ := fun j ↦ c j * (((diskDelta (lam j)) ^ ((3 : ℝ) / 2) : ℝ) : ℂ)
    have hsum_h_eq : ∑ j ∈ s, c j • h j =
        ∑ j ∈ s, c' j • kernelVec (moment μ) hmom_pos
          (fun r hr0 hr1 ↦ moment_summable_of_outerRadius_eq_one hμ_cb hrad hmom_pos hr0 hr1)
          (lam j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change c j • ((Real.sqrt ((diskDelta (lam j)) ^ 3) : ℝ) : ℂ) •
          kernelVec (moment μ) hmom_pos _ (lam j) =
        (c j * (((diskDelta (lam j)) ^ ((3 : ℝ) / 2) : ℝ) : ℂ)) •
          kernelVec (moment μ) hmom_pos _ (lam j)
      rw [hsqrt_w j, mul_smul]
    have hsum_b_eq : ∑ j ∈ s, c j • bergmanNormKernel (lam j) =
        ∑ j ∈ s, c' j • kernelVec bergmanSpaceWeight bergmanSpaceWeight_pos
          bergmanSpaceWeight_summable (lam j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [bergmanNormKernel_def, mul_smul]
    rw [hsum_h_eq, hsum_b_eq,
      norm_sum_kernelVec_sq _ s c' lam (fun j _ ↦ hball j),
      norm_sum_kernelVec_sq _ s c' lam (fun j _ ↦ hball j)]
    let S : ℕ → ℝ := fun n ↦ ‖∑ j ∈ s, c' j * (starRingEnd ℂ (lam j)) ^ n‖ ^ 2
    have hS_nonneg : ∀ n : ℕ, 0 ≤ S n := fun _ ↦ sq_nonneg _
    have hsum_berg : Summable (fun n : ℕ ↦ (1 / bergmanSpaceWeight n) * S n) := by
      have hlp := summable_norm_coeff_sq_mul (∑ j ∈ s, c' j • kernelVec bergmanSpaceWeight
        bergmanSpaceWeight_pos bergmanSpaceWeight_summable (lam j))
      refine hlp.congr fun n ↦ ?_
      have hcoeff : coeff (∑ j ∈ s, c' j • kernelVec bergmanSpaceWeight
          bergmanSpaceWeight_pos bergmanSpaceWeight_summable (lam j)) n =
          (∑ j ∈ s, c' j * (starRingEnd ℂ (lam j)) ^ n) / (bergmanSpaceWeight n : ℂ) := by
        clear hsum_h_eq hsum_b_eq S hS_nonneg hlp
        induction s using Finset.induction_on with
        | empty => simp [coeff_zero]
        | @insert a' s' ha' ih =>
          conv_lhs => rw [Finset.sum_insert ha']
          rw [coeff_add, coeff_smul, coeff_kernelVec _ (hball a') n, ih,
            Finset.sum_insert ha', ← mul_div_assoc, add_div]
      rw [hcoeff, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (bergmanSpaceWeight_pos n).le, div_pow, one_div]
      have hb_ne : bergmanSpaceWeight n ≠ 0 := (bergmanSpaceWeight_pos n).ne'
      dsimp [S]
      field_simp [hb_ne]
    have hcoeff_cmp : ∀ n : ℕ,
        (1 / C_M) * (1 / bergmanSpaceWeight n) ≤ 1 / moment μ n ∧
          1 / moment μ n ≤
            ((2 * Real.exp 1) / (c_M * haarCircle.real E)) * (1 / bergmanSpaceWeight n) := by
      intro n
      have hmn := hmom_pos n
      obtain ⟨hlow, hup⟩ := hmom_bounds n
      rw [bergmanSpaceWeight_def, one_div_div]
      refine ⟨?_, ?_⟩
      · have hprod : moment μ n * (((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤ 2 * C_M := by
          rw [le_div_iff₀ (by positivity)] at hup
          exact hup
        rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) hmn]
        linarith
      · have hprod : c₀ * haarCircle.real E ≤ moment μ n * ((n : ℝ) + 1) ^ 2 := by
          rw [div_le_iff₀ (by positivity)] at hlow
          exact hlow
        have hsq_le : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) * ((n : ℝ) + 2) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
        have hprod2 : c₀ * haarCircle.real E ≤
            moment μ n * (((n : ℝ) + 1) * ((n : ℝ) + 2)) :=
          hprod.trans (mul_le_mul_of_nonneg_left hsq_le hmn.le)
        rw [div_mul_div_comm, div_le_div_iff₀ hmn (by positivity)]
        have hcancel : Real.exp 1 * Real.exp (-1) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        calc 1 * (c_M * haarCircle.real E * 2)
            = (2 * Real.exp 1) * (c₀ * haarCircle.real E) := by
              dsimp [c₀]
              calc 1 * (c_M * haarCircle.real E * 2)
                  = 2 * (Real.exp 1 * Real.exp (-1)) * (c_M * haarCircle.real E) := by
                    rw [hcancel]; ring
                _ = (2 * Real.exp 1) * (c_M * Real.exp (-1) * haarCircle.real E) := by ring
          _ ≤ (2 * Real.exp 1) * (moment μ n * (((n : ℝ) + 1) * ((n : ℝ) + 2))) :=
              mul_le_mul_of_nonneg_left hprod2 (by positivity)
          _ = 2 * Real.exp 1 * (((n : ℝ) + 1) * ((n : ℝ) + 2)) * moment μ n := by ring
    have hsum_h : Summable (fun n : ℕ ↦ (1 / moment μ n) * S n) := by
      refine Summable.of_nonneg_of_le
        (fun n ↦ mul_nonneg (one_div_nonneg.mpr (hmom_pos n).le) (hS_nonneg n))
        (fun n ↦ mul_le_mul_of_nonneg_right (hcoeff_cmp n).2 (hS_nonneg n))
        ((hsum_berg.mul_left _).congr fun n ↦ (mul_assoc _ _ _).symm)
    refine ⟨?_, ?_⟩
    · rw [← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun n ↦ ?_) (hsum_berg.mul_left (1 / C_M)) hsum_h
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hcoeff_cmp n).1 (hS_nonneg n)
    · rw [← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun n ↦ ?_) hsum_h (hsum_berg.mul_left _)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hcoeff_cmp n).2 (hS_nonneg n)
  obtain ⟨_, _, hberg_fin⟩ := InnerProductSpace.isRieszSequence_iff_finset.mp hberg_seq
  have hA_pos : 0 < A_E := by dsimp [A_E]; positivity
  have hAB : A_E ≤ B_E := by
    have hne : Nonempty ι := by
      by_contra hemp
      rw [not_nonempty_iff] at hemp
      have h0 : moment μ 0 = 0 := by
        obtain ⟨_, hval⟩ := moment_atomicMeasure_eq_tsum hball hw_pos hw_sum 0
        rw [hval, tsum_empty]
      linarith [hmom_pos 0]
    obtain ⟨j₀⟩ := hne
    have h1 := (hberg_fin {j₀} (fun _ ↦ 1)).1
    have h2 := (hnorm_comp {j₀} (fun _ ↦ 1)).1
    have h3 := (hnorm_comp {j₀} (fun _ ↦ 1)).2
    have h4 := (hberg_fin {j₀} (fun _ ↦ 1)).2
    simp only [Finset.sum_singleton, norm_one, one_pow, mul_one, one_smul] at h1 h2 h3 h4
    calc A_E = (1 / C_M) * (1 / 2) := rfl
      _ ≤ (1 / C_M) * ‖bergmanNormKernel (lam j₀)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ ‖h j₀‖ ^ 2 := h2
      _ ≤ ((2 * Real.exp 1) / (c_M * haarCircle.real E)) * ‖bergmanNormKernel (lam j₀)‖ ^ 2 := h3
      _ ≤ ((2 * Real.exp 1) / (c_M * haarCircle.real E)) * (3 / 2) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = B_E := rfl
  have hriesz_h : InnerProductSpace.IsRieszSequence ℂ h A_E B_E := by
    refine InnerProductSpace.isRieszSequence_iff_finset.mpr ⟨hA_pos, hAB, fun s c ↦ ?_⟩
    refine ⟨?_, ?_⟩
    · calc A_E * ∑ j ∈ s, ‖c j‖ ^ 2
          = (1 / C_M) * ((1 / 2) * ∑ j ∈ s, ‖c j‖ ^ 2) := by dsimp [A_E]; ring
        _ ≤ (1 / C_M) * ‖∑ j ∈ s, c j • bergmanNormKernel (lam j)‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (hberg_fin s c).1 (by positivity)
        _ ≤ ‖∑ j ∈ s, c j • h j‖ ^ 2 := (hnorm_comp s c).1
    · calc ‖∑ j ∈ s, c j • h j‖ ^ 2
          ≤ ((2 * Real.exp 1) / (c_M * haarCircle.real E)) *
              ‖∑ j ∈ s, c j • bergmanNormKernel (lam j)‖ ^ 2 := (hnorm_comp s c).2
        _ ≤ ((2 * Real.exp 1) / (c_M * haarCircle.real E)) *
              ((3 / 2) * ∑ j ∈ s, ‖c j‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hberg_fin s c).2 (by positivity)
        _ = B_E * ∑ j ∈ s, ‖c j‖ ^ 2 := by dsimp [B_E]; ring
  exact ⟨(isHilbertFrame_normMonomial_iff_isRieszSequence_kernelVec
    hinj hball hw_pos hw_sum rfl hmom_pos hrad A_E B_E).mpr hriesz_h, hAB⟩

/-- **Theorem 4.4**: there exist absolute
constants `a, C > 0` such that for every closed subset `E ⊆ Metric.sphere (0 : ℂ) 1` with
`0 < haarCircle.real E`, there exist a countable index type `ι`, an injective sequence
`lam : ι → ℂ` in `Metric.ball (0 : ℂ) 1` bounded away from `0` with no accumulation point in
`Metric.ball 0 1` and boundary accumulation set `E`, and positive summable weights `w : ι → ℝ`
such that `μ = atomicMeasure lam w` satisfies the two-sided moment bounds (`eq:4-5`) and
`(normMonomial μ)` is a Hilbert frame for `Lp ℂ 2 μ` with bounds
`a ≤ A_E ≤ B_E ≤ C / haarCircle.real E` (`eq:4-6`). -/
theorem exists_atomicMeasure_frame_of_isClosed_sphere :
    ∃ (a C : ℝ), 0 < a ∧ 0 < C ∧
      ∀ {E : Set ℂ}, IsClosed E → E ⊆ Metric.sphere (0 : ℂ) 1 →
        0 < haarCircle.real E →
        ∃ (ι : Type) (_ : Countable ι) (lam : ι → ℂ),
          Function.Injective lam ∧
          (∀ j, lam j ∈ Metric.ball (0 : ℂ) 1) ∧
          (∀ j, 1 / 2 < ‖lam j‖) ∧
          (∀ z ∈ Metric.ball (0 : ℂ) 1, ¬ AccPt z (Filter.principal (Set.range lam))) ∧
          closure (Set.range lam) ∩ Metric.sphere (0 : ℂ) 1 = E ∧
          ∃ (w : ι → ℝ),
            (∀ j, 0 < w j) ∧
            Summable w ∧
            let μ := atomicMeasure lam w
            (∀ n : ℕ, 0 < moment μ n) ∧
            outerRadius μ = 1 ∧
            (∀ n : ℕ,
              (a * haarCircle.real E) / ((n : ℝ) + 1) ^ 2 ≤ moment μ n ∧
                moment μ n ≤ C / (((n : ℝ) + 1) * ((n : ℝ) + 2))) ∧
            ∃ (A_E B_E : ℝ),
              InnerProductSpace.IsHilbertFrame ℂ (normMonomial μ) A_E B_E ∧
                a ≤ A_E ∧ A_E ≤ B_E ∧ B_E ≤ C / haarCircle.real E := by
  obtain ⟨M, hM2, hRiesz_berg⟩ := exists_poincareSep_isRieszSequence_bergman
  have hM_pos : 0 < M := by linarith
  obtain ⟨c_M, C_M, hc_M, hC_M, hprop43⟩ := exists_maximal_poincareSep_gammaSector hM_pos
  let c₀ : ℝ := c_M * Real.exp (-1)
  have hc₀_pos : 0 < c₀ := by positivity
  let a : ℝ := min c₀ (1 / (2 * C_M))
  let C : ℝ := max (2 * C_M) ((3 * Real.exp 1) / c_M)
  have ha_pos : 0 < a := lt_min hc₀_pos (by positivity)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity : 0 < 2 * C_M) (le_max_left _ _)
  refine ⟨a, C, ha_pos, hC_pos, fun {E} hE_closed hE_sub hE_pos ↦ ?_⟩
  obtain ⟨Λ, hΛ_count, hΛ_sub, hsep, hno_acc, hclos, hmass⟩ := hprop43 hE_closed hE_sub
  have : Countable Λ := hΛ_count
  let lam : Λ → ℂ := Subtype.val
  have hinj : Function.Injective lam := Subtype.val_injective
  have hball : ∀ j : Λ, lam j ∈ Metric.ball (0 : ℂ) 1 :=
    fun j ↦ mem_ball_of_mem_gammaSector hE_sub (hΛ_sub j.2)
  have hnorm_half : ∀ j : Λ, 1 / 2 < ‖lam j‖ :=
    fun j ↦ half_lt_norm_of_mem_gammaSector hE_sub (hΛ_sub j.2)
  have hrng_eq : Set.range lam = Λ := Subtype.range_val
  let w : Λ → ℝ := fun j ↦ (diskDelta (lam j)) ^ 3
  have hw_pos : ∀ j : Λ, 0 < w j := fun j ↦ pow_pos (diskDelta_pos (hball j)) 3
  have hδ_le_one : ∀ j : Λ, diskDelta (lam j) ≤ 1 := by
    intro j
    rw [diskDelta_def]
    nlinarith [norm_nonneg (lam j)]
  have hw_sum : Summable w := by
    obtain ⟨h1, _⟩ := hmass 1 zero_lt_one le_rfl
    rw [massAccum_def] at h1
    have hpos : 0 < ∑' j : Λ, if diskDelta j.1 ≤ 1 then (diskDelta j.1) ^ 3 else 0 :=
      lt_of_lt_of_le (by positivity) h1
    have hsum_ind :
        Summable (fun j : Λ ↦ if diskDelta j.1 ≤ 1 then (diskDelta j.1) ^ 3 else 0) := by
      by_contra hnot
      exact hpos.ne' (tsum_eq_zero_of_not_summable hnot)
    refine hsum_ind.congr fun j ↦ ?_
    rw [ite_eq_left_iff]
    intro hnot
    exact absurd (hδ_le_one j) hnot
  let μ := atomicMeasure lam w
  have : IsFiniteMeasure μ := isFiniteMeasure_atomicMeasure hw_pos hw_sum
  have hμ_cb : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0 := atomicMeasure_closedBall_compl hball
  have hE_ne : E.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hE_pos
  have hrad : outerRadius μ = 1 := by
    have hrad_le : outerRadius μ ≤ 1 := outerRadius_le_one hμ_cb
    have hrad_ge : 1 ≤ outerRadius μ := by
      rw [outerRadius_def]
      refine le_csInf ⟨1, zero_le_one, ?_⟩ ?_
      · have hset : {z : ℂ | (1 : ℝ) < ‖z‖} = (Metric.closedBall (0 : ℂ) 1)ᶜ := by
          ext z; simp [Metric.mem_closedBall, dist_zero_right]
        rwa [hset]
      · rintro s ⟨hs0, hsnull⟩
        by_contra hlt
        push Not at hlt
        obtain ⟨ζ, hζE⟩ := hE_ne
        have hζ_sph : ζ ∈ Metric.sphere (0 : ℂ) 1 := hE_sub hζE
        have hζ1 : ‖ζ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hζ_sph
        have hζ_cl : ζ ∈ closure Λ := (hclos ▸ hζE).1
        rw [Metric.mem_closure_iff] at hζ_cl
        have hε_pos : 0 < 1 - max s (1 / 2) := by
          have : max s (1 / 2) < 1 := max_lt hlt (by norm_num)
          linarith
        obtain ⟨z₀, hz₀Λ, hdist⟩ := hζ_cl (1 - max s (1 / 2)) hε_pos
        have hz₀_gt : s < ‖z₀‖ := by
          rw [dist_eq_norm] at hdist
          have htri := norm_sub_norm_le ζ z₀
          have hmax : s ≤ max s (1 / 2) := le_max_left _ _
          linarith
        have hsub_set : ({z₀} : Set ℂ) ⊆ {z : ℂ | s < ‖z‖} := by
          intro z hz
          rw [mem_singleton_iff] at hz
          rwa [hz]
        have hpos_m : 0 < μ {z₀} := by
          change 0 < atomicMeasure lam w {lam ⟨z₀, hz₀Λ⟩}
          rw [atomicMeasure_singleton hinj w ⟨z₀, hz₀Λ⟩]
          exact ENNReal.ofReal_pos.mpr (hw_pos ⟨z₀, hz₀Λ⟩)
        exact hpos_m.ne' (measure_mono_null hsub_set hsnull)
    exact le_antisymm hrad_le hrad_ge
  have hmom_bounds := moment_atomicMeasure_bounds_of_massAccum hE_pos hball hmass hw_pos hw_sum
  have hmom_pos : ∀ n : ℕ, 0 < moment μ n := by
    intro n
    have hlow := (hmom_bounds n).1
    have hpos_lhs : 0 < (c_M * Real.exp (-1) * haarCircle.real E) / ((n : ℝ) + 1) ^ 2 := by
      positivity
    exact lt_of_lt_of_le hpos_lhs hlow
  have hberg_seq :=
    hRiesz_berg hinj hball fun i j hij ↦ hsep i.1 i.2 j.1 j.2 (Subtype.coe_ne_coe.mpr hij)
  obtain ⟨hframe, hAB⟩ := isHilbertFrame_normMonomial_of_moment_bounds hE_pos hinj hball
    hc_M hC_M hberg_seq hw_pos hw_sum hmom_pos hrad hmom_bounds
  let A_E : ℝ := (1 / C_M) * (1 / 2)
  let B_E : ℝ := ((2 * Real.exp 1) / (c_M * haarCircle.real E)) * (3 / 2)
  have ha_le_AE : a ≤ A_E := by
    have h1 : A_E = 1 / (2 * C_M) := by dsimp [A_E]; ring
    rw [h1]
    exact min_le_right _ _
  have hBE_le_C : B_E ≤ C / haarCircle.real E := by
    have h1 : B_E = ((3 * Real.exp 1) / c_M) / haarCircle.real E := by
      dsimp [B_E]
      field_simp [hc_M.ne', hE_pos.ne']
    rw [h1]
    exact div_le_div_of_nonneg_right (le_max_right _ _) hE_pos.le
  refine ⟨Λ, hΛ_count, lam, hinj, hball, hnorm_half, ?_, ?_,
    w, hw_pos, hw_sum, hmom_pos, hrad, fun n ↦ ⟨?_, ?_⟩, A_E, B_E, hframe, ha_le_AE, hAB, hBE_le_C⟩
  · simpa [hrng_eq] using hno_acc
  · simpa [hrng_eq] using hclos
  · calc (a * haarCircle.real E) / ((n : ℝ) + 1) ^ 2
        ≤ (c₀ * haarCircle.real E) / ((n : ℝ) + 1) ^ 2 := by
          gcongr
          exact min_le_left _ _
      _ ≤ moment μ n := (hmom_bounds n).1
  · calc moment μ n
        ≤ (2 * C_M) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := (hmom_bounds n).2
      _ ≤ C / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
          gcongr
          exact le_max_left _ _

end AtomicRealization

/-! ### 3. Operator realization, converse, and Problem 1.1 (`thm:4-5`, `prob:1-1`) -/

section OperatorRealization

private lemma essentialSpectrum_eq_of_linearIsometryEquiv {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (e : H₁ ≃ₗᵢ[ℂ] H₂) (T₁ : H₁ →L[ℂ] H₁) (T₂ : H₂ →L[ℂ] H₂)
    (hconj : ∀ x : H₁, e (T₁ x) = T₂ (e x)) :
    ContinuousLinearMap.essentialSpectrum ℂ T₁ = ContinuousLinearMap.essentialSpectrum ℂ T₂ := by
  let eL : H₁ ≃L[ℂ] H₂ := e.toContinuousLinearEquiv
  have hconj_sub : ∀ ζ : ℂ,
      (eL : H₁ →L[ℂ] H₂).comp ((T₁ - ζ • 1).comp (eL.symm : H₂ →L[ℂ] H₁)) = T₂ - ζ • 1 := by
    intro ζ
    ext y
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul]
    have hx := hconj (e.symm y)
    have hsymm : e (e.symm y) = y := e.apply_symm_apply y
    dsimp [eL]
    rw [hx, hsymm]
  have hconj_sub' : ∀ ζ : ℂ,
      (eL.symm : H₂ →L[ℂ] H₁).comp ((T₂ - ζ • 1).comp (eL : H₁ →L[ℂ] H₂)) = T₁ - ζ • 1 := by
    intro ζ
    ext x
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul]
    have hx := congrArg e.symm (hconj x)
    rw [e.symm_apply_apply] at hx
    dsimp [eL]
    rw [hx, e.symm_apply_apply]
  ext ζ
  rw [ContinuousLinearMap.mem_essentialSpectrum_iff, ContinuousLinearMap.mem_essentialSpectrum_iff,
    not_iff_not]
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · rw [← hconj_sub ζ]
    exact eL.isFredholm.comp (h1.comp eL.symm.isFredholm)
  · rw [← hconj_sub' ζ]
    exact eL.symm.isFredholm.comp (h2.comp eL.isFredholm)

/-- **Theorem 4.5 (`\label{thm:4-5}`, forward direction & `\label{eq:4-7}`)**: there exist absolute
constants `a, C > 0` such that for every closed subset `E ⊆ Metric.sphere (0 : ℂ) 1` with
`0 < haarCircle.real E`, there exist a complex Hilbert space `H`, an invertible bounded normal
operator `T : H →L[ℂ] H` with an orthonormal eigenbasis `(e_j)` having distinct eigenvalues
`(lam j)` (hence simple eigenvalues), and a cyclic vector `g : H` with `∀ n : ℕ, (T ^ n) g ≠ 0`
such that `essentialSpectrum ℂ T = E` and the normalized orbit `(‖(T ^ n) g‖⁻¹ • (T ^ n) g)` is
a Hilbert frame for `H` with bounds `a ≤ A_E ≤ B_E ≤ C / haarCircle.real E`. -/
theorem exists_normal_operator_frame_of_isClosed_sphere.{u} :
    ∃ (a C : ℝ), 0 < a ∧ 0 < C ∧
      ∀ {E : Set ℂ}, IsClosed E → E ⊆ Metric.sphere (0 : ℂ) 1 →
        0 < haarCircle.real E →
        ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
          (T : H →L[ℂ] H) (_ : IsStarNormal T) (g : H)
          (ι : Type) (_ : Countable ι) (e : HilbertBasis ι ℂ H) (lam : ι → ℂ),
          IsUnit T ∧
          Function.Injective lam ∧
          (∀ j, T (e j) = lam j • e j) ∧
          cyclicSubspace T g = ⊤ ∧
          ContinuousLinearMap.essentialSpectrum ℂ T = E ∧
          (∀ n : ℕ, (T ^ n) g ≠ 0) ∧
          ∃ (A_E B_E : ℝ),
            InnerProductSpace.IsHilbertFrame ℂ
              (fun n : ℕ ↦ (‖(T ^ n) g‖⁻¹ : ℂ) • (T ^ n) g) A_E B_E ∧
              a ≤ A_E ∧ A_E ≤ B_E ∧ B_E ≤ C / haarCircle.real E := by
  obtain ⟨a, C, ha, hC, hthm44⟩ := exists_atomicMeasure_frame_of_isClosed_sphere
  refine ⟨a, C, ha, hC, fun {E} hE_closed hE_sub hE_pos ↦ ?_⟩
  classical
  obtain ⟨ι, hι_count, lam, hinj, hball, hnorm_half, hno_acc, hclos,
    w, hw_pos, hw_sum, hmom_pos, _, _, A_E, B_E, hframe_mon, ha_le, hAB, hBE_le⟩ :=
    hthm44 hE_closed hE_sub hE_pos
  let μ := atomicMeasure lam w
  have : IsFiniteMeasure μ := isFiniteMeasure_atomicMeasure hw_pos hw_sum
  have hμ_cb : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0 := atomicMeasure_closedBall_compl hball
  let T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := multZ μ zero_le_one hμ_cb
  have hT_norm : IsStarNormal T := isStarNormal_multZ μ zero_le_one hμ_cb
  let g : Lp ℂ 2 μ := oneLp μ
  let e : HilbertBasis ι ℂ (Lp ℂ 2 μ) := atomHilbertBasis hinj hw_pos hw_sum
  have hT_unit : IsUnit T :=
    isUnit_multZ_of_norm_ge hball hw_pos hw_sum (by norm_num) (fun j ↦ (hnorm_half j).le)
  have hT_eig : ∀ j : ι, T (e j) = lam j • e j := by
    intro j
    dsimp [e, T]
    rw [atomHilbertBasis_apply]
    exact multZ_atomONB hball hw_pos hw_sum j
  have hT_spec : ContinuousLinearMap.essentialSpectrum ℂ T = E :=
    (essentialSpectrum_multZ_atomic hinj hball hw_pos hw_sum hno_acc).trans hclos
  have hnorm_eq : ∀ n : ℕ, ‖(T ^ n) g‖ = Real.sqrt (moment μ n) := by
    intro n
    have hpow_ae : ((T ^ n) g : ℂ → ℂ) =ᵐ[μ] fun z : ℂ ↦ z ^ n :=
      multZ_pow_one_ae_eq μ zero_le_one hμ_cb n
    have hnorm_sq : ‖(T ^ n) g‖ ^ 2 = moment μ n := by
      have h1 : ((‖(T ^ n) g‖ ^ 2 : ℝ) : ℂ) = ⟪(T ^ n) g, (T ^ n) g⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K]
        exact Complex.ofReal_pow ‖(T ^ n) g‖ 2
      rw [L2.inner_def] at h1
      have hae : (fun z : ℂ ↦ ⟪((T ^ n) g : ℂ → ℂ) z, ((T ^ n) g : ℂ → ℂ) z⟫_ℂ) =ᵐ[μ]
          fun z : ℂ ↦ ((‖z‖ ^ (2 * n) : ℝ) : ℂ) := by
        filter_upwards [hpow_ae] with z hz
        rw [hz, inner_self_eq_norm_sq_to_K, norm_pow]
        norm_cast
        rw [← pow_mul, mul_comm n 2]
        rfl
      rw [integral_congr_ae hae, integral_complex_ofReal] at h1
      exact (Complex.ofReal_injective h1).trans (moment_def μ n).symm
    calc ‖(T ^ n) g‖ = Real.sqrt (‖(T ^ n) g‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt (moment μ n) := by rw [hnorm_sq]
  have horbit_eq : (fun n : ℕ ↦ (‖(T ^ n) g‖⁻¹ : ℂ) • (T ^ n) g) = normMonomial μ := by
    ext n
    have hpow_ae : ((T ^ n) g : ℂ → ℂ) =ᵐ[μ] fun z : ℂ ↦ z ^ n :=
      multZ_pow_one_ae_eq μ zero_le_one hμ_cb n
    filter_upwards [Lp.coeFn_smul ((‖(T ^ n) g‖⁻¹ : ℂ)) ((T ^ n) g), hpow_ae,
      normMonomial_ae_eq hμ_cb n] with z h1 h2 h3
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3, hnorm_eq n, inv_mul_eq_div]
  have hframe_orb : InnerProductSpace.IsHilbertFrame ℂ
      (fun n : ℕ ↦ (‖(T ^ n) g‖⁻¹ : ℂ) • (T ^ n) g) A_E B_E := by
    rw [horbit_eq]
    exact hframe_mon
  let e_ulift : HilbertBasis (ULift.{u} ι) ℂ (Lp ℂ 2 μ) :=
    HilbertBasis.mkOfOrthogonalEqBot
      (e.orthonormal.comp (fun j : ULift.{u} ι ↦ j.down) Equiv.ulift.injective) <| by
        rw [Submodule.eq_bot_iff]; intro f hf
        rw [Submodule.mem_orthogonal] at hf
        apply e.repr.injective; ext j
        simpa [HilbertBasis.repr_apply_apply] using hf (e j) (Submodule.subset_span ⟨⟨j⟩, rfl⟩)
  let H := lp (fun _ : ULift.{u} ι ↦ ℂ) 2
  let U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] H := e_ulift.repr
  let T_u : H →L[ℂ] H :=
    (U.toContinuousLinearEquiv : Lp ℂ 2 μ →L[ℂ] H).comp
      (T.comp (U.symm.toContinuousLinearEquiv : H →L[ℂ] Lp ℂ 2 μ))
  have hT_u_apply : ∀ y : Lp ℂ 2 μ, T_u (U y) = U (T y) := fun y ↦ by simp [T_u]
  let g_u : H := U g
  have horth_u : Orthonormal ℂ (fun j : ι ↦ U (e j)) := by
    rw [orthonormal_iff_ite]; intro i j
    by_cases hij : i = j
    · subst hij; simp [e.orthonormal.1]
    · simp [hij, U.inner_map_map, e.orthonormal.2 hij]
  let e_u : HilbertBasis ι ℂ H :=
    HilbertBasis.mkOfOrthogonalEqBot horth_u <| by
      rw [Submodule.eq_bot_iff]; intro y hy
      rw [Submodule.mem_orthogonal] at hy
      have h0 : U.symm y = 0 := by
        apply e.repr.injective; ext j
        have hmap : ⟪U (e j), y⟫_ℂ = ⟪e j, U.symm y⟫_ℂ := by
          simpa [U.apply_symm_apply] using U.inner_map_map (e j) (U.symm y)
        simpa [HilbertBasis.repr_apply_apply, ← hmap] using
          hy (U (e j)) (Submodule.subset_span ⟨j, rfl⟩)
      simpa using congrArg U h0
  have he_u_apply : ∀ j : ι, e_u j = U (e j) := fun j ↦ by
    dsimp [e_u]; rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  have hT_u_norm : IsStarNormal T_u := by
    let T_u_adj : H →L[ℂ] H :=
      (U.toContinuousLinearEquiv : Lp ℂ 2 μ →L[ℂ] H).comp
        ((ContinuousLinearMap.adjoint T).comp
          (U.symm.toContinuousLinearEquiv : H →L[ℂ] Lp ℂ 2 μ))
    have hadj_eq : ContinuousLinearMap.adjoint T_u = T_u_adj := by
      refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_right]
      have h1 : ⟪T_u y, x⟫_ℂ = ⟪T (U.symm y), U.symm x⟫_ℂ := by
        have hy : y = U (U.symm y) := (U.apply_symm_apply y).symm
        have hx : x = U (U.symm x) := (U.apply_symm_apply x).symm
        conv_lhs => rw [hy, hx, hT_u_apply]
        exact U.inner_map_map _ _
      have h2 : ⟪y, T_u_adj x⟫_ℂ = ⟪U.symm y, ContinuousLinearMap.adjoint T (U.symm x)⟫_ℂ := by
        have hy : y = U (U.symm y) := (U.apply_symm_apply y).symm
        conv_lhs => rw [hy]
        dsimp [T_u_adj]
        exact U.inner_map_map _ _
      rw [h1, h2, ContinuousLinearMap.adjoint_inner_right]
    refine ⟨?_⟩
    change ContinuousLinearMap.adjoint T_u * T_u = T_u * ContinuousLinearMap.adjoint T_u
    rw [hadj_eq]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have hx : x = U (U.symm x) := (U.apply_symm_apply x).symm
    conv_lhs => rw [hx]
    conv_rhs => rw [hx]
    have hstar_adj : star T = ContinuousLinearMap.adjoint T := rfl
    have hcomm := congrArg (fun A ↦ U (A (U.symm x))) (hstar_adj ▸ hT_norm.star_comm_self)
    simpa [T_u, T_u_adj, _root_.mul_apply_eq_comp] using hcomm
  have hT_u_unit : IsUnit T_u := by
    obtain ⟨uT, huT⟩ := hT_unit
    let invT : H →L[ℂ] H :=
      (U.toContinuousLinearEquiv : Lp ℂ 2 μ →L[ℂ] H).comp
        ((uT.inv : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ).comp
          (U.symm.toContinuousLinearEquiv : H →L[ℂ] Lp ℂ 2 μ))
    refine ⟨⟨T_u, invT, ?_, ?_⟩, rfl⟩
    · refine ContinuousLinearMap.ext fun x ↦ ?_
      have hx : x = U (U.symm x) := (U.apply_symm_apply x).symm
      conv_lhs => rw [hx]
      have h1 := congrArg (fun A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ U (A (U.symm x))) (huT ▸ uT.val_inv)
      simpa [T_u, invT, _root_.mul_apply_eq_comp] using h1
    · refine ContinuousLinearMap.ext fun x ↦ ?_
      have hx : x = U (U.symm x) := (U.apply_symm_apply x).symm
      conv_lhs => rw [hx]
      have h1 := congrArg (fun A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ U (A (U.symm x))) (huT ▸ uT.inv_val)
      simpa [T_u, invT, _root_.mul_apply_eq_comp] using h1
  have hT_u_eig : ∀ j : ι, T_u (e_u j) = lam j • e_u j := fun j ↦ by
    rw [he_u_apply j, hT_u_apply, hT_eig j, map_smul]
  have hT_u_pow_g : ∀ n : ℕ, (T_u ^ n) g_u = U ((T ^ n) g) := by
    intro n
    induction n with
    | zero => simp [g_u]
    | succ n ih =>
        rw [pow_succ', pow_succ', _root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ih]
        dsimp [T_u]
        simp [U.symm_apply_apply]
  have hg_u_ne : ∀ n : ℕ, (T_u ^ n) g_u ≠ 0 := by
    intro n h0
    rw [hT_u_pow_g n] at h0
    have h0' : (T ^ n) g = 0 := U.injective (h0.trans (map_zero U).symm)
    have hnorm0 : ‖(T ^ n) g‖ = 0 := by rw [h0', norm_zero]
    rw [hnorm_eq n] at hnorm0
    exact (Real.sqrt_pos.mpr (hmom_pos n)).ne' hnorm0
  have horbit_u :
      (fun n : ℕ ↦ (‖(T_u ^ n) g_u‖⁻¹ : ℂ) • (T_u ^ n) g_u) =
        fun n : ℕ ↦ U ((‖(T ^ n) g‖⁻¹ : ℂ) • (T ^ n) g) := by
    ext n; rw [hT_u_pow_g n, U.norm_map, map_smul]
  have hframe_u : InnerProductSpace.IsHilbertFrame ℂ
      (fun n : ℕ ↦ (‖(T_u ^ n) g_u‖⁻¹ : ℂ) • (T_u ^ n) g_u) A_E B_E := by
    rw [horbit_u]
    exact (InnerProductSpace.isHilbertFrame_map_linearIsometryEquiv_iff U).mpr hframe_orb
  have hcyc_u : cyclicSubspace T_u g_u = ⊤ :=
    cyclicSubspace_eq_top_of_isHilbertFrame T_u g_u hframe_u
  have hT_u_spec : ContinuousLinearMap.essentialSpectrum ℂ T_u = E :=
    (essentialSpectrum_eq_of_linearIsometryEquiv U T T_u (fun x ↦ (hT_u_apply x).symm)).symm.trans
      hT_spec
  refine ⟨H, inferInstance, inferInstance, inferInstance,
    T_u, hT_u_norm, g_u, ι, hι_count, e_u, lam, hT_u_unit, hinj, hT_u_eig, hcyc_u, hT_u_spec,
    hg_u_ne, A_E, B_E, hframe_u, ha_le, hAB, hBE_le⟩

private lemma essentialSpectrum_smul_ne_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) {c : ℂ} (hc : c ≠ 0) :
    ContinuousLinearMap.essentialSpectrum ℂ (c • T) =
      (fun z : ℂ ↦ c * z) '' ContinuousLinearMap.essentialSpectrum ℂ T := by
  ext ζ
  rw [ContinuousLinearMap.mem_essentialSpectrum_iff]
  constructor
  · intro hnotF
    refine ⟨c⁻¹ * ζ, ?_, mul_inv_cancel_left₀ hc ζ⟩
    rw [ContinuousLinearMap.mem_essentialSpectrum_iff]
    intro hF
    apply hnotF
    have heq : (c • T) - ζ • (1 : H →L[ℂ] H) = c • (T - (c⁻¹ * ζ) • 1) := by
      rw [smul_sub, ← mul_smul, mul_inv_cancel_left₀ hc]
    rw [heq]
    exact hF.smul hc
  · rintro ⟨w, hw, rfl⟩
    rw [ContinuousLinearMap.mem_essentialSpectrum_iff] at hw
    intro hF
    apply hw
    have heq : T - w • (1 : H →L[ℂ] H) = c⁻¹ • ((c • T) - (c * w) • 1) := by
      rw [smul_sub, ← mul_smul, ← mul_smul, inv_mul_cancel₀ hc, one_smul, inv_mul_cancel_left₀ hc]
    rw [heq]
    exact hF.smul (inv_ne_zero hc)

private lemma measure_outerRadius_lt_eq_zero_of_closedBall {μ : Measure ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hμ : μ (Metric.closedBall (0 : ℂ) R)ᶜ = 0) :
    μ {z : ℂ | outerRadius μ < ‖z‖} = 0 := by
  rw [outerRadius_def]
  have hne : {s : ℝ | 0 ≤ s ∧ μ {z : ℂ | s < ‖z‖} = 0}.Nonempty := by
    refine ⟨R, hR, ?_⟩
    have hset : {z : ℂ | R < ‖z‖} = (Metric.closedBall (0 : ℂ) R)ᶜ := by
      ext z; simp [Metric.mem_closedBall, dist_zero_right]
    rwa [hset]
  by_contra hpos
  have hlt : sInf {s : ℝ | 0 ≤ s ∧ μ {z : ℂ | s < ‖z‖} = 0} <
      sInf {s : ℝ | 0 ≤ s ∧ μ {z : ℂ | s < ‖z‖} = 0} + 1 := by linarith
  obtain ⟨s, hs, hsr⟩ := exists_lt_of_csInf_lt hne hlt
  have hsub : {z : ℂ | sInf {s : ℝ | 0 ≤ s ∧ μ {z : ℂ | s < ‖z‖} = 0} < ‖z‖} ⊆
      ⋃ k : ℕ, {z : ℂ | sInf {s : ℝ | 0 ≤ s ∧ μ {z : ℂ | s < ‖z‖} = 0} +
        1 / ((k : ℝ) + 1) < ‖z‖} := by
    intro z hz
    simp only [Set.mem_ofPred_eq] at hz
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (‖z‖ - sInf {s : ℝ | 0 ≤ s ∧ μ {z : ℂ | s < ‖z‖} = 0}))
    refine mem_iUnion.mpr ⟨k, ?_⟩
    simp only [Set.mem_ofPred_eq]
    have hdiff : 0 < ‖z‖ - sInf {s : ℝ | 0 ≤ s ∧ μ {z : ℂ | s < ‖z‖} = 0} := sub_pos.mpr hz
    rw [div_lt_iff₀ hdiff] at hk
    have h1 : 1 / ((k : ℝ) + 1) < ‖z‖ - sInf {s : ℝ | 0 ≤ s ∧ μ {z : ℂ | s < ‖z‖} = 0} := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    linarith
  have hnull_k : ∀ k : ℕ, μ {z : ℂ | sInf {s : ℝ | 0 ≤ s ∧ μ {z : ℂ | s < ‖z‖} = 0} +
      1 / ((k : ℝ) + 1) < ‖z‖} = 0 := by
    intro k
    have hlt_k : sInf {s : ℝ | 0 ≤ s ∧ μ {z : ℂ | s < ‖z‖} = 0} <
        sInf {s : ℝ | 0 ≤ s ∧ μ {z : ℂ | s < ‖z‖} = 0} + 1 / ((k : ℝ) + 1) := by
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    obtain ⟨s', hs', hs'_lt⟩ := exists_lt_of_csInf_lt hne hlt_k
    exact measure_mono_null (fun z hz ↦ lt_trans hs'_lt hz) hs'.2
  exact hpos (measure_mono_null hsub (measure_iUnion_null hnull_k))

/-- **Theorem 4.5 (`\label{thm:4-5}`, converse direction & `\label{eq:4-8}`)**: if `T` is a bounded
normal operator on a complex Hilbert space `H` whose essential spectrum `E = essentialSpectrum ℂ T`
is a subset of `Metric.sphere (0 : ℂ) 1`, and `g : H` satisfies `∀ n : ℕ, (T ^ n) g ≠ 0` with
the normalized orbit `(‖(T ^ n) g‖⁻¹ • (T ^ n) g)` a Hilbert frame for `H` with upper frame
bound `B`, then `1 ≤ B * haarCircle.real E` (and in particular `0 < haarCircle.real E`). -/
theorem besselBound_mul_haarCircle_ge_one_of_essentialSpectrum_eq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) [IsStarNormal T] (g : H)
    (hg_ne : ∀ n : ℕ, (T ^ n) g ≠ 0)
    {E : Set ℂ} (hE_sub : E ⊆ Metric.sphere (0 : ℂ) 1)
    (hspec : ContinuousLinearMap.essentialSpectrum ℂ T = E)
    {A B : ℝ}
    (hframe : InnerProductSpace.IsHilbertFrame ℂ
      (fun n : ℕ ↦ (‖(T ^ n) g‖⁻¹ : ℂ) • (T ^ n) g) A B) :
    1 ≤ B * haarCircle.real E ∧ 0 < haarCircle.real E := by
  classical
  have hnot_fin : ¬ FiniteDimensional ℂ H := by
    intro hfin
    let b := stdOrthonormalBasis ℂ H
    let u : ℕ → H := fun n ↦ (‖(T ^ n) g‖⁻¹ : ℂ) • (T ^ n) g
    have hu_norm : ∀ n : ℕ, ‖u n‖ = 1 := by
      intro n
      dsimp [u]
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hg_ne n))]
    have hparseval : ∀ n : ℕ, ∑ i : Fin (Module.finrank ℂ H), ‖⟪u n, b i⟫_ℂ‖ ^ 2 = 1 := by
      intro n
      simp_rw [norm_inner_symm (u n)]
      rw [b.sum_sq_norm_inner_right (u n), hu_norm n, one_pow]
    have hbessel := (InnerProductSpace.isBesselFamily_iff.mp hframe.isBesselFamily).2
    let N : ℕ := Nat.floor (max 0 ((Module.finrank ℂ H : ℝ) * B)) + 1
    have hsum_le : (N : ℝ) ≤ (Module.finrank ℂ H : ℝ) * B := by
      calc (N : ℝ) = ∑ _ ∈ Finset.range N, (1 : ℝ) := by simp
        _ = ∑ n ∈ Finset.range N, ∑ i : Fin (Module.finrank ℂ H), ‖⟪u n, b i⟫_ℂ‖ ^ 2 :=
            Finset.sum_congr rfl fun n _ ↦ (hparseval n).symm
        _ = ∑ i : Fin (Module.finrank ℂ H), ∑ n ∈ Finset.range N, ‖⟪u n, b i⟫_ℂ‖ ^ 2 :=
            Finset.sum_comm
        _ ≤ ∑ i : Fin (Module.finrank ℂ H), B * ‖b i‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦
              ((hbessel (b i)).1.sum_le_tsum (Finset.range N) (fun _ _ ↦ sq_nonneg _)).trans
                (hbessel (b i)).2
        _ = ∑ _ : Fin (Module.finrank ℂ H), B := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [b.orthonormal.1 i, one_pow, mul_one]
        _ = (Module.finrank ℂ H : ℝ) * B := by simp
    have hlt : max 0 ((Module.finrank ℂ H : ℝ) * B) < (N : ℝ) := by
      dsimp [N]
      push_cast
      exact Nat.lt_floor_add_one _
    linarith [le_max_right (0 : ℝ) ((Module.finrank ℂ H : ℝ) * B)]
  have hE_ne : E.Nonempty :=
    hspec ▸ ContinuousLinearMap.essentialSpectrum_nonempty hnot_fin T
  obtain ⟨hr_pos, hcor⟩ :=
    besselBound_mul_haarCircle_outerSpectralSet_operator_ge_one T g hg_ne hframe.isBesselFamily
  let μ := scalarSpectralMeasure T g
  let r : ℝ := outerRadius μ
  let μ_scaled : Measure ℂ := scaleMeasure μ r
  have hμ_lt : μ {z : ℂ | r < ‖z‖} = 0 :=
    measure_outerRadius_lt_eq_zero_of_closedBall (norm_nonneg T)
      (scalarSpectralMeasure_closedBall_compl T g)
  have hμ_scaled_cb : μ_scaled (Metric.closedBall (0 : ℂ) 1)ᶜ = 0 :=
    scaleMeasure_closedBall_compl_eq_zero hr_pos hμ_lt
  have hrad_scaled : outerRadius μ_scaled = 1 := by
    have hrad_le : outerRadius μ_scaled ≤ 1 := outerRadius_le_one hμ_scaled_cb
    have hrad_ge : 1 ≤ outerRadius μ_scaled := by
      rw [outerRadius_def]
      refine le_csInf ⟨1, zero_le_one, ?_⟩ ?_
      · have hset : {z : ℂ | (1 : ℝ) < ‖z‖} = (Metric.closedBall (0 : ℂ) 1)ᶜ := by
          ext z; simp [Metric.mem_closedBall, dist_zero_right]
        rwa [hset]
      · rintro s ⟨hs0, hsnull⟩
        by_contra hlt
        push Not at hlt
        have hmeas : MeasurableSet {z : ℂ | s < ‖z‖} :=
          (isOpen_lt continuous_const continuous_norm).measurableSet
        dsimp [μ_scaled] at hsnull
        rw [scaleMeasure_def, Measure.map_apply (by fun_prop) hmeas] at hsnull
        have hpre : (fun z : ℂ ↦ (r⁻¹ : ℂ) * z) ⁻¹' {z : ℂ | s < ‖z‖} =
            {z : ℂ | r * s < ‖z‖} := by
          ext z
          simp only [mem_preimage, Set.mem_ofPred_eq, norm_mul, norm_inv, Complex.norm_real]
          rw [Real.norm_of_nonneg (show 0 ≤ r from hr_pos.le), inv_mul_eq_div,
            lt_div_iff₀ hr_pos, mul_comm]
        rw [hpre] at hsnull
        have hpos := measure_lt_outerRadius_pos (mul_nonneg hr_pos.le hs0)
          (mul_lt_of_lt_one_right hr_pos hlt)
        exact hpos.ne' hsnull
    exact le_antisymm hrad_le hrad_ge
  have hmom_μ : ∀ n : ℕ, 0 < moment μ n := by
    intro n
    have hnorm := norm_pow_apply_eq_sqrt_moment T g n
    have hpos : 0 < ‖(T ^ n) g‖ := norm_pos_iff.mpr (hg_ne n)
    rw [hnorm, Real.sqrt_pos] at hpos
    exact hpos
  have hmom_scaled : ∀ n : ℕ, 0 < moment μ_scaled n := fun n ↦
    moment_scaleMeasure_pos hr_pos (hmom_μ n)
  have hsqrt_scaled_eq : ∀ n : ℕ,
      Real.sqrt (moment μ_scaled n) = Real.sqrt (moment μ n) / r ^ n := by
    intro n
    have hpow : r ^ (-(2 * n : ℤ)) = ((r ^ n)⁻¹) ^ 2 := by
      have : -(2 * n : ℤ) = (n : ℤ) * (-2 : ℤ) := by ring
      rw [this, zpow_mul, zpow_natCast, show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast,
        inv_pow]
    change Real.sqrt (moment μ_scaled n) = Real.sqrt (moment μ n) / (outerRadius μ) ^ n
    rw [moment_scaleMeasure μ hr_pos n, hpow, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (inv_nonneg.mpr (pow_nonneg hr_pos.le n)), inv_mul_eq_div]
  have hcyc : cyclicSubspace T g = ⊤ := cyclicSubspace_eq_top_of_isHilbertFrame T g hframe
  let eTop : H ≃ₗᵢ[ℂ] cyclicSubspace T g :=
    (LinearIsometryEquiv.ofTop (R := ℂ) (E := H) (cyclicSubspace T g) hcyc).symm
  let e : H ≃ₗᵢ[ℂ] Lp ℂ 2 μ_scaled :=
    eTop.trans ((cyclicSpectralEquiv T g).trans (scaleLpEquiv μ hr_pos))
  have he_map : ∀ n : ℕ, e ((‖(T ^ n) g‖⁻¹ : ℂ) • (T ^ n) g) = normMonomial μ_scaled n := by
    intro n
    have htop_apply : eTop ((‖(T ^ n) g‖⁻¹ : ℂ) • (T ^ n) g) =
        (‖(T ^ n) g‖⁻¹ : ℂ) • ⟨(T ^ n) g, mem_cyclicSubspace_pow T g n⟩ := by
      ext1; rfl
    change (scaleLpEquiv μ hr_pos)
      ((cyclicSpectralEquiv T g) (eTop ((‖(T ^ n) g‖⁻¹ : ℂ) • (T ^ n) g))) = normMonomial μ_scaled n
    rw [htop_apply, map_smul, map_smul, cyclicSpectralEquiv_pow T g n, Lp.ext_iff]
    have h1 := Lp.coeFn_smul ((‖(T ^ n) g‖⁻¹ : ℂ))
      (scaleLpEquiv μ hr_pos
        ((multZ μ (norm_nonneg T) (scalarSpectralMeasure_closedBall_compl T g) ^ n) (oneLp μ)))
    have h2 := scaleLpEquiv_apply_ae hr_pos
      ((multZ μ (norm_nonneg T) (scalarSpectralMeasure_closedBall_compl T g) ^ n) (oneLp μ))
    have h3 : (fun w : ℂ ↦
        ((multZ μ (norm_nonneg T) (scalarSpectralMeasure_closedBall_compl T g) ^ n)
          (oneLp μ) : ℂ → ℂ) ((r : ℂ) * w)) =ᵐ[μ_scaled]
        fun w : ℂ ↦ ((r : ℂ) * w) ^ n := by
      have hmp : MeasurePreserving (fun w : ℂ ↦ (r : ℂ) * w) μ_scaled μ :=
        ⟨by fun_prop, by
          dsimp [μ_scaled]
          rw [scaleMeasure_def, Measure.map_map (by fun_prop) (by fun_prop)]
          have hcomp : ((fun w : ℂ ↦ (r : ℂ) * w) ∘ fun z : ℂ ↦ (r⁻¹ : ℂ) * z) = id := by
            ext z
            simp only [Function.comp_apply, id_eq, ← mul_assoc]
            rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne'), one_mul]
          rw [hcomp, Measure.map_id]⟩
      exact hmp.quasiMeasurePreserving.ae
        (multZ_pow_one_ae_eq μ (norm_nonneg T) (scalarSpectralMeasure_closedBall_compl T g) n)
    have h4 := normMonomial_ae_eq hμ_scaled_cb n
    filter_upwards [h1, h2, h3, h4] with w hw1 hw2 hw3 hw4
    rw [hw1, Pi.smul_apply, smul_eq_mul, hw2, hw3, hw4, norm_pow_apply_eq_sqrt_moment T g n,
      hsqrt_scaled_eq n, mul_pow, Complex.ofReal_div, Complex.ofReal_pow, div_div_eq_mul_div,
      mul_comm (w ^ n), inv_mul_eq_div]
  have hframe_scaled : InnerProductSpace.IsHilbertFrame ℂ (normMonomial μ_scaled) A B := by
    have heq : (fun n : ℕ ↦ e ((‖(T ^ n) g‖⁻¹ : ℂ) • (T ^ n) g)) = normMonomial μ_scaled :=
      funext he_map
    rw [← heq]
    exact (InnerProductSpace.isHilbertFrame_map_linearIsometryEquiv_iff e).mpr hframe
  obtain ⟨_, ι', hι'_count, lam', w', hinj', hball', hw'_pos, hw'_sum, hμ_eq', hno_acc'⟩ :=
    atomicStructure_of_isHilbertFrame hμ_scaled_cb hmom_scaled hrad_scaled hframe_scaled
  let T_scaled : Lp ℂ 2 μ_scaled →L[ℂ] Lp ℂ 2 μ_scaled := multZ μ_scaled zero_le_one hμ_scaled_cb
  have hconj_T : ∀ x : H, e (T x) = ((r : ℂ) • T_scaled) (e x) := by
    let V : Submodule ℂ (Lp ℂ 2 μ_scaled) :=
      (Submodule.span ℂ (Set.range (normMonomial μ_scaled))).topologicalClosure
    have hV_top : V = ⊤ := by
      rw [Submodule.eq_top_iff']
      have : CompleteSpace V :=
        (Submodule.span ℂ
          (Set.range (normMonomial μ_scaled))).isClosed_topologicalClosure.completeSpace_coe
      have : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V
      have horth : Vᗮ = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro y hy
        rw [Submodule.mem_orthogonal] at hy
        refine hframe_scaled.eq_zero_of_forall_inner_eq_zero fun n ↦ ?_
        exact hy (normMonomial μ_scaled n)
          (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩))
      intro y
      have hmem := Submodule.sub_starProjection_mem_orthogonal (K := V) y
      rw [horth, Submodule.mem_bot, sub_eq_zero] at hmem
      rw [hmem]
      exact Submodule.starProjection_apply_mem V y
    have hdense_mon : Dense (Submodule.span ℂ (Set.range (normMonomial μ_scaled)) :
        Set (Lp ℂ 2 μ_scaled)) := by
      rw [Submodule.dense_iff_topologicalClosure_eq_top]
      exact hV_top
    have h_on_orb : ∀ n : ℕ, e (T ((‖(T ^ n) g‖⁻¹ : ℂ) • (T ^ n) g)) =
        ((r : ℂ) • T_scaled) (e ((‖(T ^ n) g‖⁻¹ : ℂ) • (T ^ n) g)) := by
      intro n
      rw [he_map n, smul_apply, Lp.ext_iff]
      have hLHS_ae : (e (T ((‖(T ^ n) g‖⁻¹ : ℂ) • (T ^ n) g)) : ℂ → ℂ) =ᵐ[μ_scaled]
          fun w : ℂ ↦ ((r : ℂ) * w) * (normMonomial μ_scaled n : ℂ → ℂ) w := by
        have hstep_T : T ((‖(T ^ n) g‖⁻¹ : ℂ) • (T ^ n) g) =
            (‖(T ^ n) g‖⁻¹ : ℂ) • (T ^ (n + 1)) g := by
          rw [map_smul, pow_succ', _root_.mul_apply_eq_comp]
        have h_orb_n1 : (T ^ (n + 1)) g =
            (‖(T ^ (n + 1)) g‖ : ℂ) • ((‖(T ^ (n + 1)) g‖⁻¹ : ℂ) • (T ^ (n + 1)) g) := by
          rw [smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
            mul_inv_cancel₀ (norm_pos_iff.mpr (hg_ne (n + 1))).ne', Complex.ofReal_one, one_smul]
        rw [hstep_T, h_orb_n1, map_smul, map_smul, he_map (n + 1)]
        filter_upwards [Lp.coeFn_smul ((‖(T ^ n) g‖⁻¹ : ℂ))
          ((‖(T ^ (n + 1)) g‖ : ℂ) • normMonomial μ_scaled (n + 1)),
          Lp.coeFn_smul ((‖(T ^ (n + 1)) g‖ : ℂ)) (normMonomial μ_scaled (n + 1)),
          normMonomial_ae_eq hμ_scaled_cb (n + 1),
          normMonomial_ae_eq hμ_scaled_cb n] with w hw1 hw2 hw3 hw4
        rw [hw1, Pi.smul_apply, smul_eq_mul, hw2, Pi.smul_apply, smul_eq_mul, hw3, hw4,
          norm_pow_apply_eq_sqrt_moment T g n, norm_pow_apply_eq_sqrt_moment T g (n + 1)]
        have hsqrt_n1 : Real.sqrt (moment μ (n + 1)) =
            Real.sqrt (moment μ_scaled (n + 1)) * r ^ (n + 1) := by
          rw [hsqrt_scaled_eq (n + 1),
            div_mul_cancel₀ _ (pow_ne_zero (n + 1) hr_pos.ne')]
        have hsqrt_n : Real.sqrt (moment μ n) = Real.sqrt (moment μ_scaled n) * r ^ n := by
          rw [hsqrt_scaled_eq n, div_mul_cancel₀ _ (pow_ne_zero n hr_pos.ne')]
        rw [hsqrt_n1, hsqrt_n, Complex.ofReal_mul, Complex.ofReal_mul,
          Complex.ofReal_pow, Complex.ofReal_pow, pow_succ, pow_succ]
        have hne1 : (Real.sqrt (moment μ_scaled n) : ℂ) ≠ 0 := by
          exact_mod_cast (Real.sqrt_pos.mpr (hmom_scaled n)).ne'
        have hne2 : (Real.sqrt (moment μ_scaled (n + 1)) : ℂ) ≠ 0 := by
          exact_mod_cast (Real.sqrt_pos.mpr (hmom_scaled (n + 1))).ne'
        have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
        field_simp [hne1, hne2, hr_ne]
      filter_upwards [hLHS_ae, Lp.coeFn_smul ((r : ℂ)) (T_scaled (normMonomial μ_scaled n)),
        multZ_ae_eq μ_scaled zero_le_one hμ_scaled_cb (normMonomial μ_scaled n)] with w h1 h2 h3
      rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
      ring
    let eCLM : H →L[ℂ] Lp ℂ 2 μ_scaled := e.toContinuousLinearEquiv.toContinuousLinearMap
    have h_on_span : ∀ y ∈ Submodule.span ℂ (Set.range (normMonomial μ_scaled)),
        (eCLM.comp T) (e.symm y) = (((r : ℂ) • T_scaled).comp eCLM) (e.symm y) := by
      intro y hy
      refine Submodule.span_induction (fun _ ⟨n, hn⟩ ↦ ?_) (by simp)
        (fun x₁ x₂ _ _ hx₁ hx₂ ↦ by rw [map_add, map_add, map_add, hx₁, hx₂])
        (fun c x _ hx ↦ by rw [map_smul, map_smul, map_smul, hx]) hy
      rw [← hn, ← he_map n, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      change e (T (e.symm (e ((‖(T ^ n) g‖⁻¹ : ℂ) • (T ^ n) g)))) =
        ((r : ℂ) • T_scaled) (e (e.symm (e ((‖(T ^ n) g‖⁻¹ : ℂ) • (T ^ n) g))))
      rw [e.symm_apply_apply]
      exact h_on_orb n
    have h_all : ∀ y : Lp ℂ 2 μ_scaled,
        (eCLM.comp T) (e.symm y) = (((r : ℂ) • T_scaled).comp eCLM) (e.symm y) := by
      have hclosed : IsClosed {y : Lp ℂ 2 μ_scaled |
          (eCLM.comp T) (e.symm y) = (((r : ℂ) • T_scaled).comp eCLM) (e.symm y)} :=
        isClosed_eq ((eCLM.comp T).continuous.comp e.symm.continuous)
          ((((r : ℂ) • T_scaled).comp eCLM).continuous.comp e.symm.continuous)
      exact fun y ↦ hclosed.closure_subset_iff.mpr h_on_span (hdense_mon y)
    intro x
    simpa [eCLM] using h_all (e x)
  have hspec_T_scaled : ContinuousLinearMap.essentialSpectrum ℂ T_scaled =
      outerSpectralSet μ_scaled := by
    have hgen : ∀ (ν : Measure ℂ) [IsFiniteMeasure ν]
        (hν : ν (Metric.closedBall (0 : ℂ) 1)ᶜ = 0),
        ν = atomicMeasure lam' w' →
        ContinuousLinearMap.essentialSpectrum ℂ (multZ ν zero_le_one hν) =
          closure (Set.range lam') ∩ Metric.sphere (0 : ℂ) 1 := by
      have : Countable ι' := hι'_count
      rintro ν _ hν rfl
      exact essentialSpectrum_multZ_atomic hinj' hball' hw'_pos hw'_sum hno_acc'
    have h1 : ContinuousLinearMap.essentialSpectrum ℂ T_scaled =
        closure (Set.range lam') ∩ Metric.sphere (0 : ℂ) 1 :=
      hgen μ_scaled hμ_scaled_cb hμ_eq'
    have hsupp : μ_scaled.support = closure (Set.range lam') := by
      rw [hμ_eq']
      exact support_atomicMeasure hw'_pos hw'_sum
    rw [h1, outerSpectralSet_def, hsupp]
  have hspec_eq : E = (fun z : ℂ ↦ (r : ℂ) * z) '' outerSpectralSet μ_scaled := by
    rw [← hspec, essentialSpectrum_eq_of_linearIsometryEquiv e T ((r : ℂ) • T_scaled) hconj_T,
      essentialSpectrum_smul_ne_zero T_scaled (Complex.ofReal_ne_zero.mpr hr_pos.ne'),
      hspec_T_scaled]
  have hr_eq_one : r = 1 := by
    obtain ⟨ζ, hζE⟩ := hE_ne
    have hζ_sph : ζ ∈ Metric.sphere (0 : ℂ) 1 := hE_sub hζE
    have hζ1 : ‖ζ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hζ_sph
    rw [hspec_eq] at hζE
    obtain ⟨w₀, hw₀_out, rfl⟩ := hζE
    rw [outerSpectralSet_def] at hw₀_out
    have hw₀_sph : w₀ ∈ Metric.sphere (0 : ℂ) 1 := hw₀_out.2
    have hw₀1 : ‖w₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw₀_sph
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, hw₀1, mul_one] at hζ1
    exact hζ1
  have hE_eq_out : E = outerSpectralSet μ_scaled := by
    rw [hspec_eq, hr_eq_one]
    ext z
    simp
  have hB_ge : 1 ≤ B * haarCircle.real E := by
    rw [hE_eq_out]
    exact hcor
  have hframe_unfold := InnerProductSpace.isHilbertFrame_iff.mp hframe
  have hB_pos : 0 < B := hframe_unfold.1.trans_le hframe_unfold.2.1
  have hhaar_pos : 0 < haarCircle.real E := by
    by_contra hnot
    have hle0 : haarCircle.real E ≤ 0 := not_lt.mp hnot
    have hprod0 : B * haarCircle.real E ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hB_pos.le hle0
    linarith
  exact ⟨hB_ge, hhaar_pos⟩

/-- **Theorem 4.5 (`\label{thm:4-5}`, full equivalence)**: for a closed subset
`E ⊆ Metric.sphere (0 : ℂ) 1`, `0 < haarCircle.real E` if and only if there exist a complex Hilbert
space `H`, an invertible diagonal normal operator `T : H →L[ℂ] H` with simple eigenvalues, and a
cyclic vector `g : H` with `∀ n : ℕ, (T ^ n) g ≠ 0` such that `essentialSpectrum ℂ T = E` and
the normalized orbit `(‖(T ^ n) g‖⁻¹ • (T ^ n) g)` is a Hilbert frame for `H`. -/
theorem exists_normal_operator_normalizedOrbit_frame_iff.{u} {E : Set ℂ}
    (hE_closed : IsClosed E) (hE_sub : E ⊆ Metric.sphere (0 : ℂ) 1) :
    0 < haarCircle.real E ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (T : H →L[ℂ] H) (_ : IsStarNormal T) (g : H)
        (ι : Type) (_ : Countable ι) (e : HilbertBasis ι ℂ H) (lam : ι → ℂ),
        IsUnit T ∧
        Function.Injective lam ∧
        (∀ j, T (e j) = lam j • e j) ∧
        cyclicSubspace T g = ⊤ ∧
        ContinuousLinearMap.essentialSpectrum ℂ T = E ∧
        (∀ n : ℕ, (T ^ n) g ≠ 0) ∧
        ∃ (A_E B_E : ℝ),
          InnerProductSpace.IsHilbertFrame ℂ
            (fun n : ℕ ↦ (‖(T ^ n) g‖⁻¹ : ℂ) • (T ^ n) g) A_E B_E := by
  constructor
  · intro hpos
    obtain ⟨_, _, _, _, hthm45⟩ := exists_normal_operator_frame_of_isClosed_sphere.{u}
    obtain ⟨H, _, _, _, T, _, g, ι, hι, e, lam, hunit, hinj, heig, hcyc, hspec, hg_ne,
      A_E, B_E, hframe, _, _, _⟩ := hthm45 hE_closed hE_sub hpos
    exact ⟨H, inferInstance, inferInstance, inferInstance, T, inferInstance, g,
      ι, hι, e, lam, hunit, hinj, heig, hcyc, hspec, hg_ne, A_E, B_E, hframe⟩
  · rintro ⟨_, _, _, _, T, _, g, _, _, _, _, _, _, _, _, hspec, hg_ne, _, _, hframe⟩
    exact (besselBound_mul_haarCircle_ge_one_of_essentialSpectrum_eq
      T g hg_ne hE_sub hspec hframe).2

/-- **Solution of Problem 1.1**: the closed subsets
`E ⊆ Metric.sphere (0 : ℂ) 1` that occur as `essentialSpectrum ℂ T` for a bounded normal operator
`T` admitting a normalized orbit frame (`∀ n : ℕ, (T ^ n) g ≠ 0`) are precisely those satisfying
`0 < haarCircle.real E`. -/
theorem solution_problem_1_1.{u} {E : Set ℂ}
    (hE_closed : IsClosed E) (hE_sub : E ⊆ Metric.sphere (0 : ℂ) 1) :
    (∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (T : H →L[ℂ] H) (_ : IsStarNormal T) (g : H) (A B : ℝ),
        ContinuousLinearMap.essentialSpectrum ℂ T = E ∧
        (∀ n : ℕ, (T ^ n) g ≠ 0) ∧
        InnerProductSpace.IsHilbertFrame ℂ
          (fun n : ℕ ↦ (‖(T ^ n) g‖⁻¹ : ℂ) • (T ^ n) g) A B) ↔
      0 < haarCircle.real E := by
  constructor
  · rintro ⟨_, _, _, _, T, _, g, _, _, hspec, hg_ne, hframe⟩
    exact (besselBound_mul_haarCircle_ge_one_of_essentialSpectrum_eq
      T g hg_ne hE_sub hspec hframe).2
  · intro hpos
    obtain ⟨H, _, _, _, T, _, g, _, _, _, _, _, _, _, _, hspec, hg_ne, A, B, hframe⟩ :=
      (exists_normal_operator_normalizedOrbit_frame_iff.{u} hE_closed hE_sub).mp hpos
    exact ⟨H, inferInstance, inferInstance, inferInstance, T, inferInstance, g,
      A, B, hspec, hg_ne, hframe⟩

end OperatorRealization

end Papers.arxiv_2609_23804

end
