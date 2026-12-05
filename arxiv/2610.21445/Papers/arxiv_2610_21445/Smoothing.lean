module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Jiao, Sijie Luo, and Lian Wu,
   "The Sharp Scale Inequality for the Schatten Trace Class", arXiv:2610.21445,
   https://arxiv.org/abs/2610.21445. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21445.Expectation
public import Papers.arxiv_2610_21445.Kernel

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Differentiable Three-Matrix Smoothing Approximation

Formalization of Section 5 (`\label{approximate section}`, Proposition `\label{prop:smoothing}`)
of Yong Jiao, Sijie Luo, and Lian Wu, *The Sharp Scale Inequality for the Schatten Trace Class*
(`arXiv:2610.21445`):

- **Cell probabilities `MeasureTheory.smoothMixProb`**: definition, nonnegativity, upper bound
  `≤ 1`, finite-range partition of unity, translation invariance / periodicity, $C^1$ regularity,
  integral representation of partial derivatives, and score representation.
- **Smoothing approximation `MeasureTheory.smoothMixApprox`**: definition over three independent
  copies of `smoothMixMeasure n`, summation representation, Hermitian preservation, $C^1$
  regularity, symmetrized derivative formula (`3 • ...`) and score expectation representation,
  coordinate `m`-periodicity preservation, and the local approximation and Euclidean gradient
  trace-norm bounds.

## Main declarations

- `MeasureTheory.smoothMixProb`, `MeasureTheory.smoothMixProb_def`,
  `MeasureTheory.smoothMixProb_nonneg`, `MeasureTheory.smoothMixProb_le_one`,
  `MeasureTheory.smoothMixProb_eq_integral_add`, `MeasureTheory.smoothMixProb_eq_measureReal`,
  `MeasureTheory.sum_smoothMixProb_eq_one`, `MeasureTheory.smoothMixProb_add_eq_of_forall_add`,
  `MeasureTheory.hasFDerivAt_smoothMixProb`, `MeasureTheory.fderiv_smoothMixProb_eq`,
  `MeasureTheory.contDiff_smoothMixProb_one`, `MeasureTheory.fderiv_smoothMixProb_single`,
  `MeasureTheory.fderiv_smoothMixProb_single_eq_integral_score`.
- `MeasureTheory.smoothMixApprox`, `MeasureTheory.smoothMixApprox_def`,
  `MeasureTheory.smoothMixApprox_add_eq_of_forall_add`,
  `MeasureTheory.smoothMixApprox_periodic_single`, `MeasureTheory.smoothMixApprox_eq_sum`,
  `MeasureTheory.isHermitian_smoothMixApprox`, `MeasureTheory.contDiff_smoothMixApprox_one`,
  `MeasureTheory.fderiv_smoothMixApprox_eq_sum`, `MeasureTheory.fderiv_smoothMixApprox_single`,
  `MeasureTheory.isHermitian_fderiv_smoothMixApprox`,
  `MeasureTheory.schattenNorm_one_smoothMixApprox_sub_le`,
  `MeasureTheory.sqrt_sum_schattenNorm_one_fderiv_smoothMixApprox_le`.
- **Non-vacuity sanity check**: `MeasureTheory.exists_smoothMixApprox_fin_two`.

## Source correspondence

Corresponds to Section 5 of `Schatten-class-geometry-JLW.tex`,
Proposition `\label{prop:smoothing}` (`\label{eq:smoothing}`, and coordinate `m`-periodicity
preservation).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_21445

open Filter Matrix MeasureTheory Set Topology
open scoped Matrix.Norms.Frobenius

/-! ### 1. Cell probability functions `p_A` -/

section SmoothMixProb

/-- The cell probability function
$p_A(z) = \int_{\mathbb{R}^n} \mathbf{1}_{\{F(y) = A\}} \rho(y - z)\,dy$
for a mapping `F : (Fin n → ℝ) → α` and target value `A : α`. -/
def smoothMixProb {n : ℕ} {α : Type*} (F : (Fin n → ℝ) → α) (A : α)
    (z : Fin n → ℝ) : ℝ :=
  ∫ y : Fin n → ℝ, {y | F y = A}.indicator (fun y ↦ smoothMixDensity n (y - z)) y

/-- Definitional unfolding of `MeasureTheory.smoothMixProb`. -/
theorem smoothMixProb_def {n : ℕ} {α : Type*} (F : (Fin n → ℝ) → α) (A : α)
    (z : Fin n → ℝ) :
    smoothMixProb F A z =
      ∫ y : Fin n → ℝ, {y | F y = A}.indicator (fun y ↦ smoothMixDensity n (y - z)) y := rfl

/-- Nonnegativity of `smoothMixProb`. -/
theorem smoothMixProb_nonneg {n : ℕ} {α : Type*} (F : (Fin n → ℝ) → α) (A : α)
    (z : Fin n → ℝ) : 0 ≤ smoothMixProb F A z := by
  rw [smoothMixProb_def]
  refine integral_nonneg fun y ↦ Set.indicator_nonneg (fun _ _ ↦ smoothMixDensity_nonneg n _) y

/-- Change-of-variables representation `p_A(z) = 𝔼_W[1_{F(z + W) = A}]`. -/
theorem smoothMixProb_eq_integral_add {n : ℕ} {α : Type*} (F : (Fin n → ℝ) → α) (A : α)
    (z : Fin n → ℝ) :
    smoothMixProb F A z =
      ∫ w : Fin n → ℝ, {w | F (z + w) = A}.indicator (fun _ ↦ (1 : ℝ)) w
        ∂smoothMixMeasure n := by
  rw [smoothMixProb_def, ← integral_add_left_eq_self (μ := volume)
    (fun y ↦ {y | F y = A}.indicator (fun y ↦ smoothMixDensity n (y - z)) y) z]
  rw [integral_smoothMixMeasure_smul]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  by_cases hw : F (z + w) = A
  · simp [hw]
  · simp [hw]

/-- Measure-theoretic probability expression
`p_A(z) = (smoothMixMeasure n).real {w | F (z + w) = A}` when `F` is measurable into a space with
measurable singletons. -/
theorem smoothMixProb_eq_measureReal {n : ℕ} {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {F : (Fin n → ℝ) → α} (hF : Measurable F) (A : α)
    (z : Fin n → ℝ) :
    smoothMixProb F A z = (smoothMixMeasure n).real {w | F (z + w) = A} := by
  rw [smoothMixProb_eq_integral_add]
  have hmeas : MeasurableSet {w : Fin n → ℝ | F (z + w) = A} :=
    (hF.comp (measurable_const.add measurable_id)) (measurableSet_singleton A)
  rw [show (fun _ : Fin n → ℝ ↦ (1 : ℝ)) = 1 from rfl, integral_indicator_one hmeas]

/-- Upper bound `smoothMixProb F A z ≤ 1`. -/
theorem smoothMixProb_le_one {n : ℕ} {α : Type*} (F : (Fin n → ℝ) → α) (A : α)
    (z : Fin n → ℝ) : smoothMixProb F A z ≤ 1 := by
  rw [smoothMixProb_eq_integral_add]
  by_cases hint : Integrable ({w : Fin n → ℝ | F (z + w) = A}.indicator (fun _ ↦ (1 : ℝ)))
      (smoothMixMeasure n)
  · calc ∫ w : Fin n → ℝ, {w | F (z + w) = A}.indicator (fun _ ↦ (1 : ℝ)) w
            ∂smoothMixMeasure n
        ≤ ∫ _w : Fin n → ℝ, (1 : ℝ) ∂smoothMixMeasure n := by
          refine integral_mono hint (integrable_const 1) fun w ↦ ?_
          by_cases hw : F (z + w) = A <;> simp [hw]
      _ = 1 := by simp
  · rw [integral_undef hint]
    exact zero_le_one

/-- Vanishing of `smoothMixProb` outside the range of `F`. -/
theorem smoothMixProb_eq_zero_of_notMem_range {n : ℕ} {α : Type*} {F : (Fin n → ℝ) → α}
    {A : α} (hA : A ∉ Set.range F) (z : Fin n → ℝ) :
    smoothMixProb F A z = 0 := by
  rw [smoothMixProb_def]
  have hset : {y : Fin n → ℝ | F y = A} = ∅ := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hy
    exact hA ⟨y, hy⟩
  simp [hset]

/-- Partition-of-unity identity: if `S` covers `Set.range F`, then `∑ a ∈ S, p_a(z) = 1`. -/
theorem sum_smoothMixProb_eq_one {n : ℕ} {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {F : (Fin n → ℝ) → α} (hF : Measurable F)
    {S : Finset α} (hS : ∀ y, F y ∈ S) (z : Fin n → ℝ) :
    ∑ a ∈ S, smoothMixProb F a z = 1 := by
  simp_rw [smoothMixProb_eq_integral_add]
  have hint : ∀ a ∈ S, Integrable ({w : Fin n → ℝ | F (z + w) = a}.indicator (fun _ ↦ (1 : ℝ)))
      (smoothMixMeasure n) := fun a _ ↦ by
    have hmeas : MeasurableSet {w : Fin n → ℝ | F (z + w) = a} :=
      (hF.comp (measurable_const.add measurable_id)) (measurableSet_singleton a)
    exact (integrable_const (1 : ℝ)).indicator hmeas
  rw [← integral_finsetSum S hint]
  have hsum_one : (fun w : Fin n → ℝ ↦
      ∑ a ∈ S, {w | F (z + w) = a}.indicator (fun _ ↦ (1 : ℝ)) w) = fun _ ↦ (1 : ℝ) := by
    ext w
    rw [Finset.sum_eq_single (F (z + w))]
    · simp
    · intro a _ ha
      simp [ha.symm]
    · intro hnot
      exact absurd (hS (z + w)) hnot
  rw [show (fun w : Fin n → ℝ ↦
      ∑ a ∈ S, {w | F (z + w) = a}.indicator (fun _ ↦ (1 : ℝ)) w) = fun _ ↦ (1 : ℝ) from hsum_one]
  simp

/-- Translation invariance: if `F` is `v`-periodic, then so is `smoothMixProb F A`. -/
theorem smoothMixProb_add_eq_of_forall_add {n : ℕ} {α : Type*} {F : (Fin n → ℝ) → α}
    {v : Fin n → ℝ} (hv : ∀ y, F (y + v) = F y) (A : α) (z : Fin n → ℝ) :
    smoothMixProb F A (z + v) = smoothMixProb F A z := by
  simp_rw [smoothMixProb_eq_integral_add, add_right_comm z v, hv]

end SmoothMixProb

/-! ### 2. `C¹` regularity and derivative representations of `smoothMixProb` -/

section SmoothMixProbDeriv

private lemma integrable_smoothMixDensity (n : ℕ) :
    Integrable (smoothMixDensity n) volume :=
  (continuous_smoothMixDensity n).integrable_of_hasCompactSupport
    (hasCompactSupport_smoothMixDensity n)

private lemma smoothMixDensity_fderiv_bound (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w : Fin n → ℝ, ‖fderiv ℝ (smoothMixDensity n) w‖ ≤ M := by
  obtain ⟨M, hM⟩ := ((contDiff_smoothMixDensity_one n).continuous_fderiv
    one_ne_zero).bounded_above_of_compact_support ((hasCompactSupport_smoothMixDensity n).fderiv ℝ)
  exact ⟨M, (norm_nonneg _).trans (hM 0), hM⟩

private lemma not_mem_cube_of_not_mem_closedBall {n : ℕ} {z₀ z y : Fin n → ℝ}
    (hy : y ∉ Metric.closedBall z₀ 2) (hz : z ∈ Metric.ball z₀ 1) :
    y - z ∉ Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1 := by
  intro hmem
  have hnorm_yz : ‖y - z‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hi := hmem i (Set.mem_univ i)
    rw [Set.mem_Icc] at hi
    rw [Real.norm_eq_abs, abs_le]
    exact hi
  have hdist_yz₀ : dist y z₀ ≤ 2 := by
    calc dist y z₀ ≤ dist y z + dist z z₀ := dist_triangle y z z₀
      _ = ‖y - z‖ + dist z z₀ := by rw [dist_eq_norm]
      _ ≤ 1 + 1 := add_le_add hnorm_yz (Metric.mem_ball.mp hz).le
      _ = 2 := by norm_num
  exact hy (Metric.mem_closedBall.mpr hdist_yz₀)

private lemma hasFDerivAt_indicator_smoothMixDensity {n : ℕ} {α : Type*}
    (F : (Fin n → ℝ) → α) (A : α) (z y : Fin n → ℝ) :
    HasFDerivAt
      (fun z' ↦ {y' | F y' = A}.indicator (fun y' ↦ smoothMixDensity n (y' - z')) y)
      ({y' | F y' = A}.indicator (fun y' ↦ -(fderiv ℝ (smoothMixDensity n) (y' - z))) y) z := by
  by_cases hy : F y = A
  · have hfn : (fun z' ↦ {y' | F y' = A}.indicator (fun y' ↦ smoothMixDensity n (y' - z')) y) =
        fun z' ↦ smoothMixDensity n (y - z') := by
      ext z'
      simp [hy]
    rw [hfn]
    simp only [Set.mem_ofPred_eq, hy, Set.indicator_of_mem]
    have hdiff : DifferentiableAt ℝ (smoothMixDensity n) (y - z) :=
      ((contDiff_smoothMixDensity_one n).differentiable one_ne_zero).differentiableAt
    have hsub : HasFDerivAt (fun z' : Fin n → ℝ ↦ y - z')
        (-ContinuousLinearMap.id ℝ (Fin n → ℝ)) z := by
      simpa using (hasFDerivAt_const (𝕜 := ℝ) (F := Fin n → ℝ) y z).sub
        (hasFDerivAt_id (𝕜 := ℝ) (E := Fin n → ℝ) z)
    have hcomp := hdiff.hasFDerivAt.comp z hsub
    simpa [Function.comp_def, ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id] using hcomp
  · have hfn : (fun z' ↦ {y' | F y' = A}.indicator (fun y' ↦ smoothMixDensity n (y' - z')) y) =
        fun _ ↦ (0 : ℝ) := by
      ext z'
      simp [hy]
    rw [hfn]
    simp only [Set.mem_ofPred_eq, hy, not_false_eq_true, Set.indicator_of_notMem]
    exact hasFDerivAt_const (0 : ℝ) z

private lemma smoothMixProb_fderiv_bound_integrable {n : ℕ} (z₀ : Fin n → ℝ) (M : ℝ) :
    Integrable ((Metric.closedBall z₀ 2).indicator (fun _ : Fin n → ℝ ↦ M)) volume := by
  rw [integrable_indicator_iff measurableSet_closedBall]
  exact integrableOn_const (measure_closedBall_lt_top.ne)

private lemma smoothMixProb_fderiv_integrand_le {n : ℕ} {α : Type*}
    (F : (Fin n → ℝ) → α) (A : α) (z₀ : Fin n → ℝ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ w : Fin n → ℝ, ‖fderiv ℝ (smoothMixDensity n) w‖ ≤ M) :
    ∀ y : Fin n → ℝ, ∀ z ∈ Metric.ball z₀ 1,
      ‖{y' | F y' = A}.indicator (fun y' ↦ -(fderiv ℝ (smoothMixDensity n) (y' - z))) y‖ ≤
        (Metric.closedBall z₀ 2).indicator (fun _ ↦ M) y := by
  intro y z hz
  by_cases hy_ball : y ∈ Metric.closedBall z₀ 2
  · rw [Set.indicator_of_mem hy_ball]
    by_cases hy : F y = A
    · simp only [Set.mem_ofPred_eq, hy, Set.indicator_of_mem, norm_neg]
      exact hM (y - z)
    · simp only [Set.mem_ofPred_eq, hy, not_false_eq_true, Set.indicator_of_notMem, norm_zero]
      exact hM0
  · rw [Set.indicator_of_notMem hy_ball]
    have hzero : fderiv ℝ (smoothMixDensity n) (y - z) = 0 :=
      fderiv_smoothMixDensity_eq_zero_of_not_mem (not_mem_cube_of_not_mem_closedBall hy_ball hz)
    by_cases hy : F y = A
    · simp [hy, hzero]
    · simp [hy]

variable {n : ℕ} {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
  {F : (Fin n → ℝ) → α}

/-- Explicit Fréchet differentiability of `smoothMixProb F A` at every `z₀ : Fin n → ℝ`. -/
theorem hasFDerivAt_smoothMixProb (hF : Measurable F) (A : α) (z₀ : Fin n → ℝ) :
    HasFDerivAt (smoothMixProb F A)
      (∫ y : Fin n → ℝ,
        {y' | F y' = A}.indicator (fun y' ↦ -(fderiv ℝ (smoothMixDensity n) (y' - z₀))) y) z₀ := by
  have hA_meas : MeasurableSet {y' : Fin n → ℝ | F y' = A} := hF (measurableSet_singleton A)
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable
      (fun y ↦ {y' | F y' = A}.indicator (fun y' ↦ smoothMixDensity n (y' - z)) y) volume := by
    refine Eventually.of_forall fun z ↦ ?_
    have hm : Measurable (fun y ↦ {y' | F y' = A}.indicator
        (fun y' ↦ smoothMixDensity n (y' - z)) y) :=
      ((continuous_smoothMixDensity n).comp
        (continuous_id.sub continuous_const)).measurable.indicator hA_meas
    exact hm.aestronglyMeasurable
  have hF_int : Integrable
      (fun y ↦ {y' | F y' = A}.indicator (fun y' ↦ smoothMixDensity n (y' - z₀)) y) volume := by
    exact ((integrable_smoothMixDensity n).comp_sub_right z₀).indicator hA_meas
  have hF'_meas : AEStronglyMeasurable
      (fun y ↦ {y' | F y' = A}.indicator
        (fun y' ↦ -(fderiv ℝ (smoothMixDensity n) (y' - z₀))) y) volume := by
    have hcont : Continuous (fun y : Fin n → ℝ ↦ -(fderiv ℝ (smoothMixDensity n) (y - z₀))) :=
      ((contDiff_smoothMixDensity_one n).continuous_fderiv one_ne_zero).comp
        (continuous_id.sub continuous_const) |>.neg
    exact (hcont.stronglyMeasurable.indicator hA_meas).aestronglyMeasurable
  obtain ⟨M, hM0, hM⟩ := smoothMixDensity_fderiv_bound n
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds z₀ zero_lt_one) hF_meas hF_int hF'_meas
    (Eventually.of_forall (smoothMixProb_fderiv_integrand_le F A z₀ hM0 hM))
    (smoothMixProb_fderiv_bound_integrable z₀ M)
    (Eventually.of_forall fun y z _ ↦ hasFDerivAt_indicator_smoothMixDensity F A z y)

/-- Explicit formula for `fderiv ℝ (smoothMixProb F A) z`. -/
theorem fderiv_smoothMixProb_eq (hF : Measurable F) (A : α) (z : Fin n → ℝ) :
    fderiv ℝ (smoothMixProb F A) z =
      ∫ y : Fin n → ℝ,
        {y' | F y' = A}.indicator (fun y' ↦ -(fderiv ℝ (smoothMixDensity n) (y' - z))) y :=
  (hasFDerivAt_smoothMixProb hF A z).fderiv

/-- `smoothMixProb F A` is continuously differentiable (`C¹`) on `Fin n → ℝ`. -/
theorem contDiff_smoothMixProb_one (hF : Measurable F) (A : α) :
    ContDiff ℝ 1 (smoothMixProb F A) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun z ↦ (hasFDerivAt_smoothMixProb hF A z).differentiableAt, ?_⟩
  rw [show fderiv ℝ (smoothMixProb F A) = fun z ↦ ∫ y : Fin n → ℝ,
      {y' | F y' = A}.indicator (fun y' ↦ -(fderiv ℝ (smoothMixDensity n) (y' - z))) y from
    funext (fderiv_smoothMixProb_eq hF A)]
  rw [continuous_iff_continuousAt]
  intro z₀
  have hA_meas : MeasurableSet {y' : Fin n → ℝ | F y' = A} := hF (measurableSet_singleton A)
  obtain ⟨M, hM0, hM⟩ := smoothMixDensity_fderiv_bound n
  refine continuousAt_of_dominated (x₀ := z₀)
    (bound := (Metric.closedBall z₀ 2).indicator (fun _ ↦ M)) ?_ ?_
    (smoothMixProb_fderiv_bound_integrable z₀ M) ?_
  · refine Eventually.of_forall fun z ↦ ?_
    have hcont : Continuous (fun y : Fin n → ℝ ↦ -(fderiv ℝ (smoothMixDensity n) (y - z))) :=
      ((contDiff_smoothMixDensity_one n).continuous_fderiv one_ne_zero).comp
        (continuous_id.sub continuous_const) |>.neg
    exact (hcont.stronglyMeasurable.indicator hA_meas).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds z₀ zero_lt_one] with z hz
    exact Eventually.of_forall fun y ↦ smoothMixProb_fderiv_integrand_le F A z₀ hM0 hM y z hz
  · refine Eventually.of_forall fun y ↦ ?_
    by_cases hy : F y = A
    · have hfn : (fun z ↦ {y' | F y' = A}.indicator
          (fun y' ↦ -(fderiv ℝ (smoothMixDensity n) (y' - z))) y) =
          fun z ↦ -(fderiv ℝ (smoothMixDensity n) (y - z)) := by
        ext z; simp [hy]
      rw [hfn]
      have hcont : Continuous (fun z : Fin n → ℝ ↦ -(fderiv ℝ (smoothMixDensity n) (y - z))) :=
        ((contDiff_smoothMixDensity_one n).continuous_fderiv one_ne_zero).comp
          (continuous_const.sub continuous_id) |>.neg
      exact hcont.continuousAt
    · have hfn : (fun z ↦ {y' | F y' = A}.indicator
          (fun y' ↦ -(fderiv ℝ (smoothMixDensity n) (y' - z))) y) = fun _ ↦ 0 := by
        ext z; simp [hy]
      rw [hfn]
      exact continuousAt_const

private lemma integrable_smoothMixProb_fderiv_integrand (hF : Measurable F) (A : α)
    (z : Fin n → ℝ) :
    Integrable
      (fun y ↦ {y' | F y' = A}.indicator (fun y' ↦ -(fderiv ℝ (smoothMixDensity n) (y' - z))) y)
      volume := by
  have hA_meas : MeasurableSet {y' : Fin n → ℝ | F y' = A} := hF (measurableSet_singleton A)
  obtain ⟨M, hM0, hM⟩ := smoothMixDensity_fderiv_bound n
  have hcont : Continuous (fun y : Fin n → ℝ ↦ -(fderiv ℝ (smoothMixDensity n) (y - z))) :=
    ((contDiff_smoothMixDensity_one n).continuous_fderiv one_ne_zero).comp
      (continuous_id.sub continuous_const) |>.neg
  refine (smoothMixProb_fderiv_bound_integrable z M).mono'
    (hcont.stronglyMeasurable.indicator hA_meas).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ ?_)
  exact smoothMixProb_fderiv_integrand_le F A z hM0 hM y z (Metric.mem_ball_self zero_lt_one)

/-- Directional derivative integral representation for `smoothMixProb`. -/
theorem fderiv_smoothMixProb_apply (hF : Measurable F) (A : α) (z v : Fin n → ℝ) :
    fderiv ℝ (smoothMixProb F A) z v =
      -∫ y : Fin n → ℝ,
        {y' | F y' = A}.indicator (fun y' ↦ fderiv ℝ (smoothMixDensity n) (y' - z) v) y := by
  rw [fderiv_smoothMixProb_eq hF A z,
    ContinuousLinearMap.integral_apply (integrable_smoothMixProb_fderiv_integrand hF A z),
    ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  by_cases hy : F y = A <;> simp [hy]

/-- Partial derivative integral representation for `smoothMixProb` along coordinate `j`. -/
theorem fderiv_smoothMixProb_single (hF : Measurable F) (A : α) (z : Fin n → ℝ) (j : Fin n) :
    fderiv ℝ (smoothMixProb F A) z (Pi.single j 1) =
      -∫ y : Fin n → ℝ,
        {y' | F y' = A}.indicator
          (fun y' ↦ fderiv ℝ (smoothMixDensity n) (y' - z) (Pi.single j 1)) y :=
  fderiv_smoothMixProb_apply hF A z (Pi.single j 1)

/-- Score expectation representation for the `j`-th partial derivative of `smoothMixProb`:
`∂_j p_A(z) = 𝔼_W[ξ_j(W) 1_{F(z + W) = A}]`. -/
theorem fderiv_smoothMixProb_single_eq_integral_score (hF : Measurable F) (A : α)
    (z : Fin n → ℝ) (j : Fin n) :
    fderiv ℝ (smoothMixProb F A) z (Pi.single j 1) =
      ∫ w : Fin n → ℝ, {w | F (z + w) = A}.indicator (smoothMixScore j) w
        ∂smoothMixMeasure n := by
  rw [fderiv_smoothMixProb_single hF A z j, ← integral_neg,
    ← integral_add_left_eq_self (μ := volume)
      (fun y ↦ -({y' | F y' = A}.indicator
        (fun y' ↦ fderiv ℝ (smoothMixDensity n) (y' - z) (Pi.single j 1)) y)) z,
    integral_smoothMixMeasure_smul]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  by_cases hw : F (z + w) = A
  · simp only [Set.mem_ofPred_eq, hw, Set.indicator_of_mem, add_sub_cancel_left, smul_eq_mul]
    rw [neg_fderiv_smoothMixDensity_single, mul_comm]
  · simp [hw]

end SmoothMixProbDeriv

/-! ### 3. The smoothing approximation `smoothMixApprox` -/

section SmoothMixApprox

variable {n : ℕ} {d : Type*} [Fintype d] [DecidableEq d]

/-- The nonlinear three-matrix smoothing approximation
$g(z) = \mathbb{E}\Phi_{\mathrm{mix}}(F(z + W^{(1)}), F(z + W^{(2)}), F(z + W^{(3)}))$
for `F : (Fin n → ℝ) → Matrix d d ℂ`. -/
def smoothMixApprox (F : (Fin n → ℝ) → Matrix d d ℂ) (z : Fin n → ℝ) : Matrix d d ℂ :=
  ∫ ω : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ),
    mixingOp (F (z + ω.1)) (F (z + ω.2.1)) (F (z + ω.2.2))
      ∂((smoothMixMeasure n).prod ((smoothMixMeasure n).prod (smoothMixMeasure n)))

/-- Definitional unfolding of `MeasureTheory.smoothMixApprox`. -/
theorem smoothMixApprox_def (F : (Fin n → ℝ) → Matrix d d ℂ) (z : Fin n → ℝ) :
    smoothMixApprox F z =
      ∫ ω : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ),
        mixingOp (F (z + ω.1)) (F (z + ω.2.1)) (F (z + ω.2.2))
          ∂((smoothMixMeasure n).prod ((smoothMixMeasure n).prod (smoothMixMeasure n))) := rfl

/-- Translation invariance: if `F` is `v`-periodic, then so is `smoothMixApprox F`. -/
theorem smoothMixApprox_add_eq_of_forall_add {F : (Fin n → ℝ) → Matrix d d ℂ}
    {v : Fin n → ℝ} (hv : ∀ y, F (y + v) = F y) (z : Fin n → ℝ) :
    smoothMixApprox F (z + v) = smoothMixApprox F z := by
  simp_rw [smoothMixApprox_def, add_right_comm z v, hv]

/-- Coordinate `m`-periodicity preservation for `smoothMixApprox`. -/
theorem smoothMixApprox_periodic_single {F : (Fin n → ℝ) → Matrix d d ℂ}
    (m : ℝ) (j : Fin n) (hper : ∀ y, F (y + m • Pi.single j 1) = F y) (z : Fin n → ℝ) :
    smoothMixApprox F (z + m • Pi.single j 1) = smoothMixApprox F z :=
  smoothMixApprox_add_eq_of_forall_add hper z

private lemma prod_triple_indicator_eq_self {α E : Type*} [AddCommMonoid E] [Module ℝ E]
    (F : (Fin n → ℝ) → α) (G : α → α → α → E) (S : Finset α) (hS : ∀ y, F y ∈ S)
    (z : Fin n → ℝ) (ω : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) :
    G (F (z + ω.1)) (F (z + ω.2.1)) (F (z + ω.2.2)) =
      ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S,
        ({w | F (z + w) = a}.indicator (fun _ ↦ (1 : ℝ)) ω.1 *
          ({w | F (z + w) = b}.indicator (fun _ ↦ (1 : ℝ)) ω.2.1 *
           {w | F (z + w) = c}.indicator (fun _ ↦ (1 : ℝ)) ω.2.2)) • G a b c := by
  rw [Finset.sum_eq_single (F (z + ω.1))]
  · rw [Finset.sum_eq_single (F (z + ω.2.1))]
    · rw [Finset.sum_eq_single (F (z + ω.2.2))]
      · simp
      · intro c _ hc
        simp [hc.symm]
      · intro hnot
        exact absurd (hS (z + ω.2.2)) hnot
    · intro b _ hb
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      simp [hb.symm]
    · intro hnot
      exact absurd (hS (z + ω.2.1)) hnot
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    simp [ha.symm]
  · intro hnot
    exact absurd (hS (z + ω.1)) hnot

private lemma integrable_triple_indicator_smul {n : ℕ} {α E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace α] [MeasurableSingletonClass α]
    {F : (Fin n → ℝ) → α} (hF : Measurable F) (G : α → α → α → E) (z : Fin n → ℝ)
    (a b c : α) :
    Integrable (fun ω : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦
      ({w | F (z + w) = a}.indicator (fun _ ↦ (1 : ℝ)) ω.1 *
        ({w | F (z + w) = b}.indicator (fun _ ↦ (1 : ℝ)) ω.2.1 *
         {w | F (z + w) = c}.indicator (fun _ ↦ (1 : ℝ)) ω.2.2)) • G a b c)
      ((smoothMixMeasure n).prod ((smoothMixMeasure n).prod (smoothMixMeasure n))) := by
  have hint_ind (x : α) :
      Integrable ({w : Fin n → ℝ | F (z + w) = x}.indicator (fun _ ↦ (1 : ℝ)))
        (smoothMixMeasure n) := by
    have hmeas : MeasurableSet {w : Fin n → ℝ | F (z + w) = x} :=
      (hF.comp (measurable_const.add measurable_id)) (measurableSet_singleton x)
    exact (integrable_const (1 : ℝ)).indicator hmeas
  have h23 : Integrable (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦
      {w | F (z + w) = b}.indicator (fun _ ↦ (1 : ℝ)) q.1 *
        {w | F (z + w) = c}.indicator (fun _ ↦ (1 : ℝ)) q.2)
      ((smoothMixMeasure n).prod (smoothMixMeasure n)) :=
    (hint_ind b).mul_prod (hint_ind c)
  exact ((hint_ind a).mul_prod h23).smul_const (G a b c)

/-- Finite-range summation representation of `smoothMixApprox`:
$g(z) = \sum_{a,b,c \in S} p_a(z) p_b(z) p_c(z) \Phi_{\mathrm{mix}}(a, b, c)$. -/
theorem smoothMixApprox_eq_sum {F : (Fin n → ℝ) → Matrix d d ℂ} (hF : Measurable F)
    {S : Finset (Matrix d d ℂ)} (hS : ∀ y, F y ∈ S) (z : Fin n → ℝ) :
    smoothMixApprox F z =
      ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S,
        (smoothMixProb F a z * smoothMixProb F b z * smoothMixProb F c z) •
          mixingOp a b c := by
  rw [smoothMixApprox_def]
  have hfn : (fun ω : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦
      mixingOp (F (z + ω.1)) (F (z + ω.2.1)) (F (z + ω.2.2))) =
      fun ω ↦ ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S,
        ({w | F (z + w) = a}.indicator (fun _ ↦ (1 : ℝ)) ω.1 *
          ({w | F (z + w) = b}.indicator (fun _ ↦ (1 : ℝ)) ω.2.1 *
           {w | F (z + w) = c}.indicator (fun _ ↦ (1 : ℝ)) ω.2.2)) • mixingOp a b c := by
    funext ω
    exact prod_triple_indicator_eq_self F mixingOp S hS z ω
  rw [hfn, integral_finsetSum S]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum S]
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [integral_finsetSum S]
      · refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [integral_smul_const]
        let g₁ : (Fin n → ℝ) → ℝ := {w | F (z + w) = a}.indicator (fun _ ↦ (1 : ℝ))
        let g₂ : (Fin n → ℝ) → ℝ := {w | F (z + w) = b}.indicator (fun _ ↦ (1 : ℝ))
        let g₃ : (Fin n → ℝ) → ℝ := {w | F (z + w) = c}.indicator (fun _ ↦ (1 : ℝ))
        let g₂₃ : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun q ↦ g₂ q.1 * g₃ q.2
        have hmul_fn : (fun ω : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦
            {w | F (z + w) = a}.indicator (fun _ ↦ (1 : ℝ)) ω.1 *
              ({w | F (z + w) = b}.indicator (fun _ ↦ (1 : ℝ)) ω.2.1 *
               {w | F (z + w) = c}.indicator (fun _ ↦ (1 : ℝ)) ω.2.2)) =
            fun ω ↦ g₁ ω.1 * g₂₃ ω.2 := rfl
        rw [hmul_fn, integral_prod_mul g₁ g₂₃]
        have hg23 : ∫ q : (Fin n → ℝ) × (Fin n → ℝ), g₂₃ q
            ∂((smoothMixMeasure n).prod (smoothMixMeasure n)) =
            (∫ w, g₂ w ∂smoothMixMeasure n) * ∫ w, g₃ w ∂smoothMixMeasure n :=
          integral_prod_mul g₂ g₃
        rw [hg23, ← smoothMixProb_eq_integral_add, ← smoothMixProb_eq_integral_add,
          ← smoothMixProb_eq_integral_add, mul_assoc]
      · exact fun c _ ↦ integrable_triple_indicator_smul hF mixingOp z a b c
    · exact fun b _ ↦ integrable_finsetSum S fun c _ ↦
        integrable_triple_indicator_smul hF mixingOp z a b c
  · exact fun a _ ↦ integrable_finsetSum S fun b _ ↦ integrable_finsetSum S fun c _ ↦
      integrable_triple_indicator_smul hF mixingOp z a b c

omit [Fintype d] [DecidableEq d] in
private lemma isHermitian_smul_real {r : ℝ} {A : Matrix d d ℂ} (hA : A.IsHermitian) :
    (r • A).IsHermitian := by
  ext i j
  simp [Complex.real_smul, hA.apply i j]

omit [Fintype d] [DecidableEq d] in
private lemma isHermitian_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix d d ℂ)
    (hf : ∀ i ∈ s, (f i).IsHermitian) : (∑ i ∈ s, f i).IsHermitian := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.isHermitian_zero]
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `smoothMixApprox F z` is Hermitian whenever `F` takes Hermitian values, is measurable, and has
finite range. -/
theorem isHermitian_smoothMixApprox {F : (Fin n → ℝ) → Matrix d d ℂ}
    (hF_meas : Measurable F) (hF_sa : ∀ y, (F y).IsHermitian)
    (hF_fin : (Set.range F).Finite) (z : Fin n → ℝ) :
    (smoothMixApprox F z).IsHermitian := by
  classical
  let S : Finset (Matrix d d ℂ) := hF_fin.toFinset
  have hS : ∀ y, F y ∈ S := fun y ↦ hF_fin.mem_toFinset.mpr ⟨y, rfl⟩
  rw [smoothMixApprox_eq_sum hF_meas hS z]
  refine isHermitian_sum S _ fun a ha ↦ isHermitian_sum S _ fun b _ ↦
    isHermitian_sum S _ fun c _ ↦ ?_
  obtain ⟨y, rfl⟩ := hF_fin.mem_toFinset.mp ha
  exact isHermitian_smul_real (isHermitian_mixingOp (hF_sa y) b c)

/-- `smoothMixApprox F` is continuously differentiable (`C¹`) on `ℝⁿ`. -/
theorem contDiff_smoothMixApprox_one {F : (Fin n → ℝ) → Matrix d d ℂ}
    (hF_meas : Measurable F) (hF_fin : (Set.range F).Finite) :
    ContDiff ℝ 1 (smoothMixApprox F) := by
  classical
  let S : Finset (Matrix d d ℂ) := hF_fin.toFinset
  have hS : ∀ y, F y ∈ S := fun y ↦ hF_fin.mem_toFinset.mpr ⟨y, rfl⟩
  have hfn : smoothMixApprox F = fun z ↦ ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S,
      (smoothMixProb F a z * smoothMixProb F b z * smoothMixProb F c z) •
        mixingOp a b c :=
    funext (smoothMixApprox_eq_sum hF_meas hS)
  rw [hfn]
  refine ContDiff.sum fun a _ ↦ ContDiff.sum fun b _ ↦ ContDiff.sum fun c _ ↦ ?_
  have hpa : ContDiff ℝ 1 (smoothMixProb F a) := contDiff_smoothMixProb_one hF_meas a
  have hpb : ContDiff ℝ 1 (smoothMixProb F b) := contDiff_smoothMixProb_one hF_meas b
  have hpc : ContDiff ℝ 1 (smoothMixProb F c) := contDiff_smoothMixProb_one hF_meas c
  exact ((hpa.mul hpb).mul hpc).smul contDiff_const

private lemma hasFDerivAt_smoothMixApprox_term {F : (Fin n → ℝ) → Matrix d d ℂ}
    (hF_meas : Measurable F) (a b c : Matrix d d ℂ) (z : Fin n → ℝ) :
    HasFDerivAt
      (fun z' ↦ (smoothMixProb F a z' * smoothMixProb F b z' * smoothMixProb F c z') •
        mixingOp a b c)
      (((smoothMixProb F b z * smoothMixProb F c z) • fderiv ℝ (smoothMixProb F a) z +
          (smoothMixProb F a z * smoothMixProb F c z) • fderiv ℝ (smoothMixProb F b) z +
          (smoothMixProb F a z * smoothMixProb F b z) • fderiv ℝ (smoothMixProb F c) z).smulRight
        (mixingOp a b c)) z := by
  have ha := (hasFDerivAt_smoothMixProb hF_meas a z).congr_fderiv
    (fderiv_smoothMixProb_eq hF_meas a z).symm
  have hb := (hasFDerivAt_smoothMixProb hF_meas b z).congr_fderiv
    (fderiv_smoothMixProb_eq hF_meas b z).symm
  have hc := (hasFDerivAt_smoothMixProb hF_meas c z).congr_fderiv
    (fderiv_smoothMixProb_eq hF_meas c z).symm
  have hprod : HasFDerivAt
      (fun z' ↦ smoothMixProb F a z' * smoothMixProb F b z' * smoothMixProb F c z')
      ((smoothMixProb F b z * smoothMixProb F c z) • fderiv ℝ (smoothMixProb F a) z +
        (smoothMixProb F a z * smoothMixProb F c z) • fderiv ℝ (smoothMixProb F b) z +
        (smoothMixProb F a z * smoothMixProb F b z) • fderiv ℝ (smoothMixProb F c) z) z := by
    convert (ha.mul hb).mul hc using 1
    ext v
    simp [smul_eq_mul]
    ring
  exact hprod.smul_const (mixingOp a b c)

/-- Symmetrized summation formula for the directional/partial derivative of `smoothMixApprox`:
`∂_v g(z) = 3 • ∑ a,b,c ∈ S, (∂_v p_a(z)) p_b(z) p_c(z) • Φ_mix(a, b, c)`. -/
theorem fderiv_smoothMixApprox_eq_sum {F : (Fin n → ℝ) → Matrix d d ℂ}
    (hF_meas : Measurable F) (hF_sa : ∀ y, (F y).IsHermitian)
    {S : Finset (Matrix d d ℂ)} (hS : ∀ y, F y ∈ S) (z v : Fin n → ℝ) :
    fderiv ℝ (smoothMixApprox F) z v =
      (3 : ℝ) • ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S,
        (fderiv ℝ (smoothMixProb F a) z v * smoothMixProb F b z * smoothMixProb F c z) •
          mixingOp a b c := by
  classical
  have hfn : smoothMixApprox F = fun z' ↦ ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S,
      (smoothMixProb F a z' * smoothMixProb F b z' * smoothMixProb F c z') •
        mixingOp a b c :=
    funext (smoothMixApprox_eq_sum hF_meas hS)
  have hderiv : HasFDerivAt (smoothMixApprox F)
      (∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S,
        ((smoothMixProb F b z * smoothMixProb F c z) • fderiv ℝ (smoothMixProb F a) z +
            (smoothMixProb F a z * smoothMixProb F c z) • fderiv ℝ (smoothMixProb F b) z +
            (smoothMixProb F a z * smoothMixProb F b z) • fderiv ℝ (smoothMixProb F c) z).smulRight
          (mixingOp a b c)) z := by
    rw [hfn]
    exact HasFDerivAt.fun_sum fun a _ ↦ HasFDerivAt.fun_sum fun b _ ↦ HasFDerivAt.fun_sum
      fun c _ ↦ hasFDerivAt_smoothMixApprox_term hF_meas a b c z
  rw [hderiv.fderiv]
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply,
    add_apply, smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib]
  have hS_fin : (Set.range F).Finite := S.finite_toSet.subset (by rintro _ ⟨y, rfl⟩; exact hS y)
  let R : Finset (Matrix d d ℂ) := hS_fin.toFinset
  have hRS : R ⊆ S := fun a ha ↦ by
    obtain ⟨y, rfl⟩ := hS_fin.mem_toFinset.mp ha
    exact hS y
  have hprob_zero : ∀ a ∉ R, smoothMixProb F a z = 0 := fun a ha ↦
    smoothMixProb_eq_zero_of_notMem_range (fun h ↦ ha (hS_fin.mem_toFinset.mpr h)) z
  have hfderiv_zero : ∀ a ∉ R, fderiv ℝ (smoothMixProb F a) z v = 0 := fun a ha ↦ by
    have h0 : smoothMixProb F a = 0 := funext fun w ↦
      smoothMixProb_eq_zero_of_notMem_range (fun h ↦ ha (hS_fin.mem_toFinset.mpr h)) w
    simp [h0]
  have hperm_ab :
      (∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S,
        (smoothMixProb F a z * smoothMixProb F c z * fderiv ℝ (smoothMixProb F b) z v) •
          mixingOp a b c) =
      ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S,
        (fderiv ℝ (smoothMixProb F a) z v * smoothMixProb F b z * smoothMixProb F c z) •
          mixingOp a b c := by
    have hreduce1 :
        (∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S,
          (smoothMixProb F a z * smoothMixProb F c z * fderiv ℝ (smoothMixProb F b) z v) •
            mixingOp a b c) =
        ∑ a ∈ R, ∑ b ∈ R, ∑ c ∈ R,
          (smoothMixProb F a z * smoothMixProb F c z * fderiv ℝ (smoothMixProb F b) z v) •
            mixingOp a b c := by
      rw [← Finset.sum_subset hRS (fun a _ ha ↦ by simp [hprob_zero a ha])]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_subset hRS (fun b _ hb ↦ by simp [hfderiv_zero b hb])]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      exact (Finset.sum_subset hRS (fun c _ hc ↦ by simp [hprob_zero c hc])).symm
    have hreduce2 :
        (∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S,
          (fderiv ℝ (smoothMixProb F a) z v * smoothMixProb F b z * smoothMixProb F c z) •
            mixingOp a b c) =
        ∑ a ∈ R, ∑ b ∈ R, ∑ c ∈ R,
          (fderiv ℝ (smoothMixProb F a) z v * smoothMixProb F b z * smoothMixProb F c z) •
            mixingOp a b c := by
      rw [← Finset.sum_subset hRS (fun a _ ha ↦ by simp [hfderiv_zero a ha])]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_subset hRS (fun b _ hb ↦ by simp [hprob_zero b hb])]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      exact (Finset.sum_subset hRS (fun c _ hc ↦ by simp [hprob_zero c hc])).symm
    rw [hreduce1, hreduce2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b hb ↦ Finset.sum_congr rfl fun a ha ↦
      Finset.sum_congr rfl fun c _ ↦ ?_
    obtain ⟨ya, rfl⟩ := hS_fin.mem_toFinset.mp ha
    obtain ⟨yb, rfl⟩ := hS_fin.mem_toFinset.mp hb
    rw [mixingOp_perm_left_mid (hF_sa ya) (hF_sa yb) c]
    ring_nf
  have hperm_ac :
      (∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S,
        (smoothMixProb F a z * smoothMixProb F b z * fderiv ℝ (smoothMixProb F c) z v) •
          mixingOp a b c) =
      ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S,
        (fderiv ℝ (smoothMixProb F a) z v * smoothMixProb F b z * smoothMixProb F c z) •
          mixingOp a b c := by
    have hreduce1 :
        (∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S,
          (smoothMixProb F a z * smoothMixProb F b z * fderiv ℝ (smoothMixProb F c) z v) •
            mixingOp a b c) =
        ∑ a ∈ R, ∑ b ∈ R, ∑ c ∈ R,
          (smoothMixProb F a z * smoothMixProb F b z * fderiv ℝ (smoothMixProb F c) z v) •
            mixingOp a b c := by
      rw [← Finset.sum_subset hRS (fun a _ ha ↦ by simp [hprob_zero a ha])]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_subset hRS (fun b _ hb ↦ by simp [hprob_zero b hb])]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      exact (Finset.sum_subset hRS (fun c _ hc ↦ by simp [hfderiv_zero c hc])).symm
    have hreduce2 :
        (∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S,
          (fderiv ℝ (smoothMixProb F a) z v * smoothMixProb F b z * smoothMixProb F c z) •
            mixingOp a b c) =
        ∑ a ∈ R, ∑ b ∈ R, ∑ c ∈ R,
          (fderiv ℝ (smoothMixProb F a) z v * smoothMixProb F b z * smoothMixProb F c z) •
            mixingOp a b c := by
      rw [← Finset.sum_subset hRS (fun a _ ha ↦ by simp [hfderiv_zero a ha])]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_subset hRS (fun b _ hb ↦ by simp [hprob_zero b hb])]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      exact (Finset.sum_subset hRS (fun c _ hc ↦ by simp [hprob_zero c hc])).symm
    rw [hreduce1, hreduce2]
    calc ∑ a ∈ R, ∑ b ∈ R, ∑ c ∈ R,
          (smoothMixProb F a z * smoothMixProb F b z * fderiv ℝ (smoothMixProb F c) z v) •
            mixingOp a b c
        = ∑ a ∈ R, ∑ c ∈ R, ∑ b ∈ R,
            (smoothMixProb F a z * smoothMixProb F b z * fderiv ℝ (smoothMixProb F c) z v) •
              mixingOp a b c := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
      _ = ∑ c ∈ R, ∑ a ∈ R, ∑ b ∈ R,
            (smoothMixProb F a z * smoothMixProb F b z * fderiv ℝ (smoothMixProb F c) z v) •
              mixingOp a b c := Finset.sum_comm
      _ = ∑ c ∈ R, ∑ b ∈ R, ∑ a ∈ R,
            (fderiv ℝ (smoothMixProb F c) z v * smoothMixProb F b z * smoothMixProb F a z) •
              mixingOp c b a := by
          refine Finset.sum_congr rfl fun c hc ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a ha ↦ ?_
          obtain ⟨ya, hya⟩ := hS_fin.mem_toFinset.mp ha
          obtain ⟨yc, hyc⟩ := hS_fin.mem_toFinset.mp hc
          have ha_sa : a.IsHermitian := hya ▸ hF_sa ya
          have hc_sa : c.IsHermitian := hyc ▸ hF_sa yc
          have hsym : mixingOp a b c = mixingOp c b a := by
            rw [mixingOp_perm_mid_right a b c,
              mixingOp_perm_left_mid ha_sa hc_sa b,
              mixingOp_perm_mid_right c a b]
          rw [hsym]
          ring_nf
  have h1 :
      (∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S,
        (smoothMixProb F b z * smoothMixProb F c z * fderiv ℝ (smoothMixProb F a) z v) •
          mixingOp a b c) =
      ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S,
        (fderiv ℝ (smoothMixProb F a) z v * smoothMixProb F b z * smoothMixProb F c z) •
          mixingOp a b c := by
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ ?_
    ring_nf
  rw [h1, hperm_ab, hperm_ac]
  module

/-- Expectation representation of `(∂_j p_A(z)) p_B(z) p_C(z)`. -/
theorem fderiv_smoothMixProb_single_mul_smoothMixProb_eq {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {F : (Fin n → ℝ) → α} (hF : Measurable F)
    (A B C : α) (z : Fin n → ℝ) (j : Fin n) :
    fderiv ℝ (smoothMixProb F A) z (Pi.single j 1) * smoothMixProb F B z * smoothMixProb F C z =
      ∫ ω : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ),
        smoothMixScore j ω.1 *
          ({w | F (z + w) = A}.indicator (fun _ ↦ (1 : ℝ)) ω.1 *
            ({w | F (z + w) = B}.indicator (fun _ ↦ (1 : ℝ)) ω.2.1 *
             {w | F (z + w) = C}.indicator (fun _ ↦ (1 : ℝ)) ω.2.2))
        ∂((smoothMixMeasure n).prod ((smoothMixMeasure n).prod (smoothMixMeasure n))) := by
  let g₁ : (Fin n → ℝ) → ℝ := {w | F (z + w) = A}.indicator (smoothMixScore j)
  let g₂ : (Fin n → ℝ) → ℝ := {w | F (z + w) = B}.indicator (fun _ ↦ (1 : ℝ))
  let g₃ : (Fin n → ℝ) → ℝ := {w | F (z + w) = C}.indicator (fun _ ↦ (1 : ℝ))
  let g₂₃ : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun q ↦ g₂ q.1 * g₃ q.2
  have hprod :
      (fun ω : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦
        smoothMixScore j ω.1 *
          ({w | F (z + w) = A}.indicator (fun _ ↦ (1 : ℝ)) ω.1 *
            ({w | F (z + w) = B}.indicator (fun _ ↦ (1 : ℝ)) ω.2.1 *
             {w | F (z + w) = C}.indicator (fun _ ↦ (1 : ℝ)) ω.2.2))) =
      fun ω ↦ g₁ ω.1 * g₂₃ ω.2 := by
    ext ω
    by_cases hA : F (z + ω.1) = A <;> simp [g₁, g₂, g₃, g₂₃, hA]
  rw [hprod, integral_prod_mul g₁ g₂₃]
  have hg23 : ∫ q : (Fin n → ℝ) × (Fin n → ℝ), g₂₃ q
      ∂((smoothMixMeasure n).prod (smoothMixMeasure n)) =
      (∫ w, g₂ w ∂smoothMixMeasure n) * ∫ w, g₃ w ∂smoothMixMeasure n :=
    integral_prod_mul g₂ g₃
  rw [hg23, ← fderiv_smoothMixProb_single_eq_integral_score hF A z j,
    ← smoothMixProb_eq_integral_add, ← smoothMixProb_eq_integral_add, mul_assoc]

private lemma integrable_score_triple_indicator_smul {α E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace α] [MeasurableSingletonClass α]
    {F : (Fin n → ℝ) → α} (hF : Measurable F) (G : α → α → α → E)
    (z : Fin n → ℝ) (j : Fin n) (a b c : α) :
    Integrable (fun ω : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦
      (smoothMixScore j ω.1 *
        ({w | F (z + w) = a}.indicator (fun _ ↦ (1 : ℝ)) ω.1 *
          ({w | F (z + w) = b}.indicator (fun _ ↦ (1 : ℝ)) ω.2.1 *
           {w | F (z + w) = c}.indicator (fun _ ↦ (1 : ℝ)) ω.2.2))) • G a b c)
      ((smoothMixMeasure n).prod ((smoothMixMeasure n).prod (smoothMixMeasure n))) := by
  have ha : Integrable ({w : Fin n → ℝ | F (z + w) = a}.indicator (smoothMixScore j))
      (smoothMixMeasure n) := by
    have hmeas : MeasurableSet {w : Fin n → ℝ | F (z + w) = a} :=
      (hF.comp (measurable_const.add measurable_id)) (measurableSet_singleton a)
    exact (integrable_smoothMixScore j).indicator hmeas
  have hint_ind (x : α) :
      Integrable ({w : Fin n → ℝ | F (z + w) = x}.indicator (fun _ ↦ (1 : ℝ)))
        (smoothMixMeasure n) := by
    have hmeas : MeasurableSet {w : Fin n → ℝ | F (z + w) = x} :=
      (hF.comp (measurable_const.add measurable_id)) (measurableSet_singleton x)
    exact (integrable_const (1 : ℝ)).indicator hmeas
  have h23 : Integrable (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦
      {w | F (z + w) = b}.indicator (fun _ ↦ (1 : ℝ)) q.1 *
        {w | F (z + w) = c}.indicator (fun _ ↦ (1 : ℝ)) q.2)
      ((smoothMixMeasure n).prod (smoothMixMeasure n)) :=
    (hint_ind b).mul_prod (hint_ind c)
  have heq : (fun ω : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦
      (smoothMixScore j ω.1 *
        ({w | F (z + w) = a}.indicator (fun _ ↦ (1 : ℝ)) ω.1 *
          ({w | F (z + w) = b}.indicator (fun _ ↦ (1 : ℝ)) ω.2.1 *
           {w | F (z + w) = c}.indicator (fun _ ↦ (1 : ℝ)) ω.2.2))) • G a b c) =
      fun ω ↦
        ({w | F (z + w) = a}.indicator (smoothMixScore j) ω.1 *
          ({w | F (z + w) = b}.indicator (fun _ ↦ (1 : ℝ)) ω.2.1 *
           {w | F (z + w) = c}.indicator (fun _ ↦ (1 : ℝ)) ω.2.2)) • G a b c := by
    ext ω
    by_cases hA : F (z + ω.1) = a <;> simp [hA]
  rw [heq]
  exact (ha.mul_prod h23).smul_const (G a b c)

/-- Score-expectation formula for the `j`-th partial derivative of `smoothMixApprox`:
`∂_j g(z) = 3 • 𝔼[ξ_j(W⁽¹⁾) Φ_mix(F(z + W⁽¹⁾), F(z + W⁽²⁾), F(z + W⁽³⁾))]`. -/
theorem fderiv_smoothMixApprox_single {F : (Fin n → ℝ) → Matrix d d ℂ}
    (hF_meas : Measurable F) (hF_sa : ∀ y, (F y).IsHermitian)
    (hF_fin : (Set.range F).Finite) (z : Fin n → ℝ) (j : Fin n) :
    fderiv ℝ (smoothMixApprox F) z (Pi.single j 1) =
      (3 : ℝ) • ∫ ω : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ),
        smoothMixScore j ω.1 •
          mixingOp (F (z + ω.1)) (F (z + ω.2.1)) (F (z + ω.2.2))
        ∂((smoothMixMeasure n).prod ((smoothMixMeasure n).prod (smoothMixMeasure n))) := by
  classical
  let S : Finset (Matrix d d ℂ) := hF_fin.toFinset
  have hS : ∀ y, F y ∈ S := fun y ↦ hF_fin.mem_toFinset.mpr ⟨y, rfl⟩
  rw [fderiv_smoothMixApprox_eq_sum hF_meas hF_sa hS z (Pi.single j 1)]
  congr 1
  have hfn : (fun ω : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦
      smoothMixScore j ω.1 •
        mixingOp (F (z + ω.1)) (F (z + ω.2.1)) (F (z + ω.2.2))) =
      fun ω ↦ ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S,
        (smoothMixScore j ω.1 *
          ({w | F (z + w) = a}.indicator (fun _ ↦ (1 : ℝ)) ω.1 *
            ({w | F (z + w) = b}.indicator (fun _ ↦ (1 : ℝ)) ω.2.1 *
             {w | F (z + w) = c}.indicator (fun _ ↦ (1 : ℝ)) ω.2.2))) •
          mixingOp a b c := by
    funext ω
    have hpt := prod_triple_indicator_eq_self F mixingOp S hS z ω
    rw [hpt, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [smul_smul]
  symm
  rw [hfn, integral_finsetSum S]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum S]
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [integral_finsetSum S]
      · refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [integral_smul_const, fderiv_smoothMixProb_single_mul_smoothMixProb_eq hF_meas a b c z j]
      · exact fun c _ ↦ integrable_score_triple_indicator_smul hF_meas mixingOp z j a b c
    · exact fun b _ ↦ integrable_finsetSum S fun c _ ↦
        integrable_score_triple_indicator_smul hF_meas mixingOp z j a b c
  · exact fun a _ ↦ integrable_finsetSum S fun b _ ↦ integrable_finsetSum S fun c _ ↦
      integrable_score_triple_indicator_smul hF_meas mixingOp z j a b c

/-- Every directional derivative of `smoothMixApprox F` is Hermitian whenever `F` takes Hermitian
values, is measurable, and has finite range. -/
theorem isHermitian_fderiv_smoothMixApprox {F : (Fin n → ℝ) → Matrix d d ℂ}
    (hF_meas : Measurable F) (hF_sa : ∀ y, (F y).IsHermitian)
    (hF_fin : (Set.range F).Finite) (z v : Fin n → ℝ) :
    (fderiv ℝ (smoothMixApprox F) z v).IsHermitian := by
  classical
  let S : Finset (Matrix d d ℂ) := hF_fin.toFinset
  have hS : ∀ y, F y ∈ S := fun y ↦ hF_fin.mem_toFinset.mpr ⟨y, rfl⟩
  rw [fderiv_smoothMixApprox_eq_sum hF_meas hF_sa hS z v]
  refine isHermitian_smul_real (isHermitian_sum S _ fun a ha ↦
    isHermitian_sum S _ fun b _ ↦ isHermitian_sum S _ fun c _ ↦ ?_)
  obtain ⟨y, rfl⟩ := hF_fin.mem_toFinset.mp ha
  exact isHermitian_smul_real (isHermitian_mixingOp (hF_sa y) b c)

/-- **Local approximation bound** (`\label{eq:localapprox}` of Proposition
`\label{prop:smoothing}`): for every measurable finite-range Hermitian function
`F : (Fin n → ℝ) → Matrix d d ℂ` and every `z : Fin n → ℝ`,
`Matrix.schattenNorm 1 (smoothMixApprox F z - F z) ≤`
`3 * ∫ w, Matrix.schattenNorm 1 (F (z + w) - F z) ∂smoothMixMeasure n`. -/
theorem schattenNorm_one_smoothMixApprox_sub_le {F : (Fin n → ℝ) → Matrix d d ℂ}
    (hF_meas : Measurable F) (hF_sa : ∀ y, (F y).IsHermitian)
    (hF_fin : (Set.range F).Finite) (z : Fin n → ℝ) :
    Matrix.schattenNorm 1 (smoothMixApprox F z - F z) ≤
      3 * ∫ w : Fin n → ℝ, Matrix.schattenNorm 1 (F (z + w) - F z) ∂smoothMixMeasure n := by
  let X : (Fin n → ℝ) → Matrix d d ℂ := fun w ↦ F (z + w)
  have hX_meas : Measurable X := hF_meas.comp (measurable_const.add measurable_id)
  have hX_sa : ∀ w, (X w).IsHermitian := fun w ↦ hF_sa (z + w)
  have hX_fin : (Set.range X).Finite :=
    hF_fin.subset (by rintro _ ⟨w, rfl⟩; exact ⟨z + w, rfl⟩)
  exact schattenNorm_one_integral_mixingOp_sub_le_prod_self hX_meas hX_sa hX_fin (F z)

omit [Fintype d] [DecidableEq d] in
private lemma measurable_matrix_sub {Ω : Type*} [MeasurableSpace Ω]
    {G₁ G₂ : Ω → Matrix d d ℂ} (hG₁ : Measurable G₁) (hG₂ : Measurable G₂) :
    Measurable (fun ω ↦ G₁ ω - G₂ ω) :=
  Measurable.of_eval_matrix _ fun i j ↦
    (hG₁.eval_matrix (i := i) (j := j)).sub (hG₂.eval_matrix (i := i) (j := j))

private lemma integrable_schattenNorm_one_shift {F : (Fin n → ℝ) → Matrix d d ℂ}
    (hF_meas : Measurable F) (hF_fin : (Set.range F).Finite) (z : Fin n → ℝ) :
    Integrable (fun w : Fin n → ℝ ↦ Matrix.schattenNorm 1 (F (z + w) - F z))
      (smoothMixMeasure n) := by
  classical
  let S : Finset (Matrix d d ℂ) := hF_fin.toFinset
  have hmeas : Measurable (fun w : Fin n → ℝ ↦ Matrix.schattenNorm 1 (F (z + w) - F z)) :=
    continuous_schattenNorm_one.measurable.comp
      (measurable_matrix_sub (hF_meas.comp (measurable_const.add measurable_id)) measurable_const)
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    (∑ A ∈ S, Matrix.schattenNorm 1 (A - F z)) (Eventually.of_forall fun w ↦ ?_)
  rw [Real.norm_of_nonneg (Matrix.schattenNorm_nonneg 1 _)]
  have hmem : F (z + w) ∈ S := hF_fin.mem_toFinset.mpr ⟨z + w, rfl⟩
  exact Finset.single_le_sum (f := fun A ↦ Matrix.schattenNorm 1 (A - F z))
    (fun A _ ↦ Matrix.schattenNorm_nonneg 1 _) hmem

/-- **Local Euclidean gradient bound** (`\label{eq:localgradient}` of Proposition
`\label{prop:smoothing}`): for every measurable finite-range Hermitian function
`F : (Fin n → ℝ) → Matrix d d ℂ` and every `z : Fin n → ℝ`,
`√(∑ j : Fin n, Matrix.schattenNorm 1 (fderiv ℝ (smoothMixApprox F) z (Pi.single j 1)) ^ 2) ≤`
`6 * √70 * ∫ w, Matrix.schattenNorm 1 (F (z + w) - F z) ∂smoothMixMeasure n`. -/
theorem sqrt_sum_schattenNorm_one_fderiv_smoothMixApprox_le {F : (Fin n → ℝ) → Matrix d d ℂ}
    (hF_meas : Measurable F) (hF_sa : ∀ y, (F y).IsHermitian)
    (hF_fin : (Set.range F).Finite) (z : Fin n → ℝ) :
    √(∑ j : Fin n,
        Matrix.schattenNorm 1 (fderiv ℝ (smoothMixApprox F) z (Pi.single j 1)) ^ 2) ≤
      6 * √70 * ∫ w : Fin n → ℝ, Matrix.schattenNorm 1 (F (z + w) - F z) ∂smoothMixMeasure n := by
  let X : (Fin n → ℝ) → Matrix d d ℂ := fun w ↦ F (z + w)
  have hX_meas : Measurable X := hF_meas.comp (measurable_const.add measurable_id)
  have hX_sa : ∀ w, (X w).IsHermitian := fun w ↦ hF_sa (z + w)
  have hX_fin : (Set.range X).Finite :=
    hF_fin.subset (by rintro _ ⟨w, rfl⟩; exact ⟨z + w, rfl⟩)
  have hcov : ∀ i j : Fin n,
      ∫ w, smoothMixScore i w * smoothMixScore j w ∂smoothMixMeasure n =
        if i = j then (√70) ^ 2 else 0 := by
    intro i j
    rw [integral_smoothMixScore_mul i j, Real.sq_sqrt (by norm_num)]
  have hscore := sqrt_sum_schattenNorm_one_integral_smul_mixingOp_le_prod_self
    hX_meas hX_sa hX_fin memLp_smoothMixScore_two (Real.sqrt_nonneg 70)
    integral_smoothMixScore_eq_zero hcov
  have hfactor :
      √(∑ j : Fin n,
          Matrix.schattenNorm 1 (fderiv ℝ (smoothMixApprox F) z (Pi.single j 1)) ^ 2) =
        3 * √(∑ j : Fin n,
          Matrix.schattenNorm 1 (∫ ω : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ),
            smoothMixScore j ω.1 • mixingOp (X ω.1) (X ω.2.1) (X ω.2.2)
              ∂((smoothMixMeasure n).prod
                ((smoothMixMeasure n).prod (smoothMixMeasure n)))) ^ 2) := by
    have hsum_eq :
        ∑ j : Fin n,
            Matrix.schattenNorm 1 (fderiv ℝ (smoothMixApprox F) z (Pi.single j 1)) ^ 2 =
          9 * ∑ j : Fin n,
            Matrix.schattenNorm 1 (∫ ω : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ),
              smoothMixScore j ω.1 • mixingOp (X ω.1) (X ω.2.1) (X ω.2.2)
                ∂((smoothMixMeasure n).prod
                  ((smoothMixMeasure n).prod (smoothMixMeasure n)))) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [fderiv_smoothMixApprox_single hF_meas hF_sa hF_fin z j]
      have hsmul_c : ∀ M : Matrix d d ℂ, (3 : ℝ) • M = (3 : ℂ) • M := fun M ↦ by
        ext a b; simp [Complex.real_smul]
      rw [hsmul_c, Matrix.schattenNorm_smul zero_lt_one]
      have h3 : ‖(3 : ℂ)‖ = (3 : ℝ) := by norm_num
      rw [h3, mul_pow]
      change 3 ^ 2 * _ = 9 * _
      norm_num
      rfl
    rw [hsum_eq, Real.sqrt_mul (by norm_num),
      show √(9 : ℝ) = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hint_w : Integrable (fun w : Fin n → ℝ ↦ Matrix.schattenNorm 1 (F (z + w) - F z))
      (smoothMixMeasure n) :=
    integrable_schattenNorm_one_shift hF_meas hF_fin z
  have hint_p1 : Integrable
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ Matrix.schattenNorm 1 (F (z + p.1) - F z))
      ((smoothMixMeasure n).prod (smoothMixMeasure n)) :=
    hint_w.comp_fst (ν := smoothMixMeasure n)
  have hint_p2 : Integrable
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ Matrix.schattenNorm 1 (F (z + p.2) - F z))
      ((smoothMixMeasure n).prod (smoothMixMeasure n)) :=
    hint_w.comp_snd (μ := smoothMixMeasure n)
  have hint_p12 : Integrable
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ Matrix.schattenNorm 1 (X p.1 - X p.2))
      ((smoothMixMeasure n).prod (smoothMixMeasure n)) := by
    have hm : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        Matrix.schattenNorm 1 (X p.1 - X p.2)) :=
      continuous_schattenNorm_one.measurable.comp
        (measurable_matrix_sub (hX_meas.comp measurable_fst) (hX_meas.comp measurable_snd))
    refine (hint_p1.add hint_p2).mono' hm.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (Matrix.schattenNorm_nonneg 1 _)]
    calc Matrix.schattenNorm 1 (X p.1 - X p.2)
        = Matrix.schattenNorm 1 ((X p.1 - F z) + (F z - X p.2)) := by congr 1; abel
      _ ≤ Matrix.schattenNorm 1 (X p.1 - F z) + Matrix.schattenNorm 1 (F z - X p.2) :=
          Matrix.schattenNorm_add_le le_rfl _ _
      _ = Matrix.schattenNorm 1 (F (z + p.1) - F z) +
            Matrix.schattenNorm 1 (F (z + p.2) - F z) := by
          rw [schattenNorm_one_sub_comm (F z) (X p.2)]
  have hprod_bound :
      ∫ p : (Fin n → ℝ) × (Fin n → ℝ), Matrix.schattenNorm 1 (X p.1 - X p.2)
          ∂((smoothMixMeasure n).prod (smoothMixMeasure n)) ≤
        2 * ∫ w : Fin n → ℝ, Matrix.schattenNorm 1 (F (z + w) - F z) ∂smoothMixMeasure n := by
    let φ : (Fin n → ℝ) → ℝ := fun w ↦ Matrix.schattenNorm 1 (F (z + w) - F z)
    calc ∫ p : (Fin n → ℝ) × (Fin n → ℝ), Matrix.schattenNorm 1 (X p.1 - X p.2)
            ∂((smoothMixMeasure n).prod (smoothMixMeasure n))
        ≤ ∫ p : (Fin n → ℝ) × (Fin n → ℝ), (φ p.1 + φ p.2)
            ∂((smoothMixMeasure n).prod (smoothMixMeasure n)) := by
          refine integral_mono hint_p12 (hint_p1.add hint_p2) fun p ↦ ?_
          calc Matrix.schattenNorm 1 (X p.1 - X p.2)
              = Matrix.schattenNorm 1 ((X p.1 - F z) + (F z - X p.2)) := by congr 1; abel
            _ ≤ Matrix.schattenNorm 1 (X p.1 - F z) + Matrix.schattenNorm 1 (F z - X p.2) :=
                Matrix.schattenNorm_add_le le_rfl _ _
            _ = φ p.1 + φ p.2 := by
                rw [schattenNorm_one_sub_comm (F z) (X p.2)]
      _ = (∫ p : (Fin n → ℝ) × (Fin n → ℝ), φ p.1
              ∂((smoothMixMeasure n).prod (smoothMixMeasure n))) +
            ∫ p : (Fin n → ℝ) × (Fin n → ℝ), φ p.2
              ∂((smoothMixMeasure n).prod (smoothMixMeasure n)) :=
          integral_add hint_p1 hint_p2
      _ = 2 * ∫ w : Fin n → ℝ, φ w ∂smoothMixMeasure n := by
          rw [integral_fun_fst φ, integral_fun_snd φ, probReal_univ, one_smul, two_mul]
  calc √(∑ j : Fin n,
          Matrix.schattenNorm 1 (fderiv ℝ (smoothMixApprox F) z (Pi.single j 1)) ^ 2)
      = 3 * √(∑ j : Fin n,
          Matrix.schattenNorm 1 (∫ ω : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ),
            smoothMixScore j ω.1 •
              mixingOp (X ω.1) (X ω.2.1) (X ω.2.2)
              ∂((smoothMixMeasure n).prod ((smoothMixMeasure n).prod (smoothMixMeasure n)))) ^ 2) :=
          hfactor
    _ ≤ 3 * (√70 * ∫ p : (Fin n → ℝ) × (Fin n → ℝ), Matrix.schattenNorm 1 (X p.1 - X p.2)
          ∂((smoothMixMeasure n).prod (smoothMixMeasure n))) :=
          mul_le_mul_of_nonneg_left hscore (by norm_num)
    _ ≤ 3 * (√70 * (2 * ∫ w : Fin n → ℝ, Matrix.schattenNorm 1 (F (z + w) - F z)
          ∂smoothMixMeasure n)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hprod_bound (Real.sqrt_nonneg 70)) (by norm_num)
    _ = 6 * √70 * ∫ w : Fin n → ℝ, Matrix.schattenNorm 1 (F (z + w) - F z)
          ∂smoothMixMeasure n := by ring

end SmoothMixApprox

/-! ### 4. Non-Vacuity `Fin 2` Witness -/

section Witness

/-- Non-vacuity witness on `Fin 2`: a periodic, measurable, finite-range Hermitian step function
`F : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ` whose two values do not commute (`A * B ≠ B * A`)
and which is `2`-periodic in each coordinate, together with the induced `C¹`, Hermitian, periodic
smoothing approximation `smoothMixApprox F` satisfying both Proposition `\label{prop:smoothing}`
bounds (`\label{eq:localapprox}` and `\label{eq:localgradient}`). -/
theorem exists_smoothMixApprox_fin_two :
    ∃ F : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ,
      Measurable F ∧ (∀ y, (F y).IsHermitian) ∧ (Set.range F).Finite ∧
        F 0 * F (Pi.single 0 1) ≠ F (Pi.single 0 1) * F 0 ∧
        (∀ j : Fin 2, ∀ y, F (y + (2 : ℝ) • Pi.single j 1) = F y) ∧
        ContDiff ℝ 1 (smoothMixApprox F) ∧
        (∀ z, (smoothMixApprox F z).IsHermitian) ∧
        (∀ j : Fin 2, ∀ z,
          smoothMixApprox F (z + (2 : ℝ) • Pi.single j 1) = smoothMixApprox F z) ∧
        (∀ z, Matrix.schattenNorm 1 (smoothMixApprox F z - F z) ≤
          3 * ∫ w : Fin 2 → ℝ, Matrix.schattenNorm 1 (F (z + w) - F z) ∂smoothMixMeasure 2) ∧
        (∀ z, √(∑ j : Fin 2,
            Matrix.schattenNorm 1 (fderiv ℝ (smoothMixApprox F) z (Pi.single j 1)) ^ 2) ≤
          6 * √70 * ∫ w : Fin 2 → ℝ, Matrix.schattenNorm 1 (F (z + w) - F z)
            ∂smoothMixMeasure 2) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 0 else 1
  let F : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ :=
    fun y ↦ if (⌊y 0⌋ + ⌊y 1⌋) % 2 = 0 then A else B
  have hA_sa : A.IsHermitian := by
    rw [Matrix.isHermitian_diagonal_iff]
    intro i
    fin_cases i <;> simp [isSelfAdjoint_iff]
  have hB_sa : B.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hF_meas : Measurable F := by
    have hsum : Measurable (fun y : Fin 2 → ℝ ↦ ⌊y 0⌋ + ⌊y 1⌋) :=
      (Int.measurable_floor.comp (measurable_pi_apply 0)).add
        (Int.measurable_floor.comp (measurable_pi_apply 1))
    have hpred : Measurable (fun y : Fin 2 → ℝ ↦ (⌊y 0⌋ + ⌊y 1⌋) % 2) :=
      (measurable_from_top : Measurable (fun k : ℤ ↦ k % 2)).comp hsum
    exact Measurable.ite (measurableSet_eq_fun hpred measurable_const)
      measurable_const measurable_const
  have hF_sa : ∀ y, (F y).IsHermitian := fun y ↦ by
    dsimp only [F]; split_ifs <;> assumption
  have hF_fin : (Set.range F).Finite := by
    refine (Set.finite_singleton A |>.insert B).subset ?_
    rintro _ ⟨y, rfl⟩
    dsimp only [F]
    split_ifs <;> simp
  have hnc : F 0 * F (Pi.single 0 1) ≠ F (Pi.single 0 1) * F 0 := by
    have h0 : F 0 = A := by simp [F]
    have h1 : F (Pi.single 0 1) = B := by simp [F]
    rw [h0, h1]
    intro h
    have h01 := congrArg Complex.re (congrFun (congrFun h 0) 1)
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  have hF_per : ∀ j : Fin 2, ∀ y, F (y + (2 : ℝ) • Pi.single j 1) = F y := by
    intro j y
    fin_cases j
    · change F (y + (2 : ℝ) • Pi.single 0 1) = F y
      have h0 : ⌊(y + (2 : ℝ) • (Pi.single 0 1 : Fin 2 → ℝ)) 0⌋ = ⌊y 0⌋ + 2 := by
        simp [show y 0 + 2 = y 0 + ((2 : ℤ) : ℝ) by norm_num, Int.floor_add_intCast]
      have h1 : ⌊(y + (2 : ℝ) • (Pi.single 0 1 : Fin 2 → ℝ)) 1⌋ = ⌊y 1⌋ := by simp
      have hmod : (⌊(y + (2 : ℝ) • (Pi.single 0 1 : Fin 2 → ℝ)) 0⌋ +
          ⌊(y + (2 : ℝ) • (Pi.single 0 1 : Fin 2 → ℝ)) 1⌋) % 2 = (⌊y 0⌋ + ⌊y 1⌋) % 2 := by
        rw [h0, h1]; omega
      dsimp only [F]
      rw [hmod]
    · change F (y + (2 : ℝ) • Pi.single 1 1) = F y
      have h0 : ⌊(y + (2 : ℝ) • (Pi.single 1 1 : Fin 2 → ℝ)) 0⌋ = ⌊y 0⌋ := by simp
      have h1 : ⌊(y + (2 : ℝ) • (Pi.single 1 1 : Fin 2 → ℝ)) 1⌋ = ⌊y 1⌋ + 2 := by
        simp [show y 1 + 2 = y 1 + ((2 : ℤ) : ℝ) by norm_num, Int.floor_add_intCast]
      have hmod : (⌊(y + (2 : ℝ) • (Pi.single 1 1 : Fin 2 → ℝ)) 0⌋ +
          ⌊(y + (2 : ℝ) • (Pi.single 1 1 : Fin 2 → ℝ)) 1⌋) % 2 = (⌊y 0⌋ + ⌊y 1⌋) % 2 := by
        rw [h0, h1]; omega
      dsimp only [F]
      rw [hmod]
  exact ⟨F, hF_meas, hF_sa, hF_fin, hnc, hF_per,
    contDiff_smoothMixApprox_one hF_meas hF_fin,
    fun z ↦ isHermitian_smoothMixApprox hF_meas hF_sa hF_fin z,
    fun j z ↦ smoothMixApprox_periodic_single 2 j (hF_per j) z,
    fun z ↦ schattenNorm_one_smoothMixApprox_sub_le hF_meas hF_sa hF_fin z,
    fun z ↦ sqrt_sum_schattenNorm_one_fderiv_smoothMixApprox_le hF_meas hF_sa hF_fin z⟩

end Witness

end Papers.arxiv_2610_21445
