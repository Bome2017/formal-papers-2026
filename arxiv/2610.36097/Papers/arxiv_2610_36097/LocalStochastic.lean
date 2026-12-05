module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack J. Mayo, "Minimax-Optimal Small-Loss
   Bounds for Online Linear Optimisation on $\ell_p$ Balls", arXiv:2610.36097 (v1),
   https://arxiv.org/abs/2610.36097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36097.StochasticSignal

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2610_36097.MeasurableLearners

/-!
# Local Curvature Stochastics, Hindsight Limit, and FTL Asymptotics

Covariance matrix, empirical-mean moment and tail bounds, hindsight correction limit,
second-order Taylor expectation reduction, harmonic summation lemma, and FTL local logarithmic
regret asymptotics for `prop:local-stochastic` from Jack J. Mayo, *Minimax-Optimal Small-Loss
Bounds for Online Linear Optimisation on $\ell_p$ Balls* (`arXiv:2610.36097v1`,
`olo_paper_stochastic_core.tex:78-115` and `olo_paper_stochastic_proofs.tex:252-319`), under
standard Lean axioms only. Algorithm 1 and Algorithm 2 local limits and the full
`prop_local_stochastic` package live in `LocalStochasticRate.lean`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace Matrix ProbabilityTheory

namespace Papers.arxiv_2610_36097

/-! ### 1. Covariance Matrix, Moment Bounds, and Tail Estimates for `empMean θ n - μ` -/

section CovarianceAndMoments

/-- Covariance matrix $\Sigma = \mathbb E[(\theta_0 - \mu)(\theta_0 - \mu)^\top]$ on
`EuclideanSpace ℝ (Fin d)`. -/
def stochasticCovMatrix {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (θ0 : Ω → EuclideanSpace ℝ (Fin d)) (μ : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∫ ω, (θ0 ω - μ).ofLp i * (θ0 ω - μ).ofLp j ∂P

/-- Pointwise unfolding of `stochasticCovMatrix`. -/
@[simp]
theorem stochasticCovMatrix_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (θ0 : Ω → EuclideanSpace ℝ (Fin d)) (μ : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    stochasticCovMatrix P θ0 μ i j =
      ∫ ω, (θ0 ω - μ).ofLp i * (θ0 ω - μ).ofLp j ∂P := by rfl

/-- Symmetry of `stochasticCovMatrix`. -/
theorem stochasticCovMatrix_isSymm {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (θ0 : Ω → EuclideanSpace ℝ (Fin d)) (μ : EuclideanSpace ℝ (Fin d)) :
    (stochasticCovMatrix P θ0 μ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, stochasticCovMatrix_apply]
  congr 1; ext ω; exact mul_comm _ _

/-- Trace formula for `supportHessian p μ * stochasticCovMatrix P θ0 μ`. -/
theorem trace_supportHessian_mul_stochasticCovMatrix {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {d : ℕ} (p : ℝ) (θ0 : Ω → EuclideanSpace ℝ (Fin d))
    (μ : EuclideanSpace ℝ (Fin d)) :
    Matrix.trace (supportHessian p μ * stochasticCovMatrix P θ0 μ) =
      ∑ i : Fin d, ∑ j : Fin d,
        supportHessian p μ i j * ∫ ω, (θ0 ω - μ).ofLp i * (θ0 ω - μ).ofLp j ∂P := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, stochasticCovMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2; ext ω; exact mul_comm _ _

private lemma iid_scalar_sum_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (Y : ℕ → Ω → ℝ) (hYm : ∀ t, Measurable (Y t))
    (hYind : ProbabilityTheory.iIndepFun Y P) (hYmean : ∀ t, ∫ ω, Y t ω ∂P = 0)
    {C : ℝ} (hYbd : ∀ t, ∀ᵐ ω ∂P, |Y t ω| ≤ C) (m : ℕ) :
    ∫ ω, (∑ t ∈ Finset.range m, Y t ω) ^ 2 ∂P ≤ (m : ℝ) * C ^ 2 := by
  have hYpow_int : ∀ k : ℕ, ∀ t : ℕ, Integrable (fun ω ↦ Y t ω ^ k) P := fun k t ↦
    integrable_of_meas_bd ((hYm t).pow_const k) (C := C ^ k) (by
      filter_upwards [hYbd t] with ω hω
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hω k)
  have hS_meas : ∀ n : ℕ, Measurable (fun ω ↦ ∑ t ∈ Finset.range n, Y t ω) := fun n ↦
    Finset.measurable_sum _ fun t _ ↦ hYm t
  have hS_bd : ∀ n : ℕ, ∀ᵐ ω ∂P, |∑ t ∈ Finset.range n, Y t ω| ≤ (n : ℝ) * C := fun n ↦ by
    filter_upwards [ae_all_iff.2 hYbd] with ω hω
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun t _ ↦ hω t).trans_eq (by simp))
  have hS_pow_int : ∀ n k : ℕ, Integrable (fun ω ↦ (∑ t ∈ Finset.range n, Y t ω) ^ k) P :=
    fun n k ↦ integrable_of_meas_bd ((hS_meas n).pow_const k) (C := ((n : ℝ) * C) ^ k) (by
      filter_upwards [hS_bd n] with ω hω
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hω k)
  have hS_mean : ∀ n : ℕ, ∫ ω, ∑ t ∈ Finset.range n, Y t ω ∂P = 0 := fun n ↦ by
    have h1 := integral_finsetSum (Finset.range n) fun t _ ↦
      (hYpow_int 1 t).congr (Eventually.of_forall fun ω ↦ pow_one _)
    rw [h1]; simp [hYmean]
  induction m with
  | zero => simp
  | succ k ih =>
    have hind : (fun ω ↦ ∑ t ∈ Finset.range k, Y t ω) ⟂ᵢ[P] (Y k) := by
      have hfin := (hYind.indepFun_finset (Finset.range k) {k}
        (by simp [Finset.disjoint_singleton_right]) hYm).comp
        (measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
        (measurable_pi_apply ⟨k, Finset.mem_singleton_self k⟩)
      refine hfin.congr (Eventually.of_forall fun ω ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
      exact Finset.sum_coe_sort (Finset.range k) (fun t ↦ Y t ω)
    have h12 : ∫ ω, (∑ t ∈ Finset.range k, Y t ω) * Y k ω ∂P =
        (∫ ω, ∑ t ∈ Finset.range k, Y t ω ∂P) * ∫ ω, Y k ω ∂P :=
      hind.integral_fun_mul_eq_mul_integral (hS_meas k).aestronglyMeasurable
        (hYm k).aestronglyMeasurable
    have hY2 : ∫ ω, Y k ω ^ 2 ∂P ≤ C ^ 2 :=
      (integral_mono_ae (hYpow_int 2 k) (integrable_const _) (by
        filter_upwards [hYbd k] with ω hω
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hω 2)).trans_eq (by simp)
    have h1_int : Integrable (fun ω ↦ 2 * ((∑ t ∈ Finset.range k, Y t ω) * Y k ω)) P :=
      (hind.integrable_mul
        ((hS_pow_int k 1).congr (Eventually.of_forall fun _ ↦ pow_one _))
        ((hYpow_int 1 k).congr (Eventually.of_forall fun _ ↦ pow_one _))).const_mul 2
    have h12_int : Integrable (fun ω ↦ (∑ t ∈ Finset.range k, Y t ω) ^ 2 +
        2 * ((∑ t ∈ Finset.range k, Y t ω) * Y k ω)) P := (hS_pow_int k 2).add h1_int
    have hexp : (fun ω ↦ (∑ t ∈ Finset.range (k + 1), Y t ω) ^ 2) =
        fun ω ↦ (∑ t ∈ Finset.range k, Y t ω) ^ 2 +
          2 * ((∑ t ∈ Finset.range k, Y t ω) * Y k ω) + Y k ω ^ 2 := funext fun ω ↦ by
      rw [Finset.sum_range_succ]; ring
    rw [hexp, integral_add h12_int (hYpow_int 2 k), integral_add (hS_pow_int k 2) h1_int,
      integral_const_mul, h12, hS_mean k, zero_mul, mul_zero, add_zero]
    push_cast; linarith

private lemma iid_scalar_sum_fourth_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (Y : ℕ → Ω → ℝ) (hYm : ∀ t, Measurable (Y t))
    (hYind : ProbabilityTheory.iIndepFun Y P) (hYmean : ∀ t, ∫ ω, Y t ω ∂P = 0)
    {C : ℝ} (hYbd : ∀ t, ∀ᵐ ω ∂P, |Y t ω| ≤ C) (n : ℕ) :
    ∫ ω, (∑ t ∈ Finset.range n, Y t ω) ^ 4 ∂P ≤ 3 * C ^ 4 * (n : ℝ) ^ 2 := by
  have hYpow_int : ∀ k : ℕ, ∀ t : ℕ, Integrable (fun ω ↦ Y t ω ^ k) P := fun k t ↦
    integrable_of_meas_bd ((hYm t).pow_const k) (C := C ^ k) (by
      filter_upwards [hYbd t] with ω hω
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hω k)
  have hS_meas : ∀ m : ℕ, Measurable (fun ω ↦ ∑ t ∈ Finset.range m, Y t ω) := fun m ↦
    Finset.measurable_sum _ fun t _ ↦ hYm t
  have hS_bd : ∀ m : ℕ, ∀ᵐ ω ∂P, |∑ t ∈ Finset.range m, Y t ω| ≤ (m : ℝ) * C := fun m ↦ by
    filter_upwards [ae_all_iff.2 hYbd] with ω hω
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun t _ ↦ hω t).trans_eq (by simp))
  have hS_pow_int : ∀ m k : ℕ, Integrable (fun ω ↦ (∑ t ∈ Finset.range m, Y t ω) ^ k) P :=
    fun m k ↦ integrable_of_meas_bd ((hS_meas m).pow_const k) (C := ((m : ℝ) * C) ^ k) (by
      filter_upwards [hS_bd m] with ω hω
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hω k)
  have hS_mean : ∀ m : ℕ, ∫ ω, ∑ t ∈ Finset.range m, Y t ω ∂P = 0 := fun m ↦ by
    have h1 := integral_finsetSum (Finset.range m) fun t _ ↦
      (hYpow_int 1 t).congr (Eventually.of_forall fun ω ↦ pow_one _)
    rw [h1]; simp [hYmean]
  have hS_sq : ∀ m : ℕ, ∫ ω, (∑ t ∈ Finset.range m, Y t ω) ^ 2 ∂P ≤ (m : ℝ) * C ^ 2 :=
    fun m ↦ iid_scalar_sum_sq_le Y hYm hYind hYmean hYbd m
  induction n with
  | zero => simp
  | succ k ih =>
    have hind : (fun ω ↦ ∑ t ∈ Finset.range k, Y t ω) ⟂ᵢ[P] (Y k) := by
      have hfin := (hYind.indepFun_finset (Finset.range k) {k}
        (by simp [Finset.disjoint_singleton_right]) hYm).comp
        (measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
        (measurable_pi_apply ⟨k, Finset.mem_singleton_self k⟩)
      refine hfin.congr (Eventually.of_forall fun ω ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
      exact Finset.sum_coe_sort (Finset.range k) (fun t ↦ Y t ω)
    have hS1 : Integrable (fun ω ↦ ∑ t ∈ Finset.range k, Y t ω) P :=
      (hS_pow_int k 1).congr (Eventually.of_forall fun _ ↦ pow_one _)
    have hY1 : Integrable (Y k) P :=
      (hYpow_int 1 k).congr (Eventually.of_forall fun _ ↦ pow_one _)
    have h31 : Integrable (fun ω ↦ 4 * ((∑ t ∈ Finset.range k, Y t ω) ^ 3 * Y k ω)) P :=
      ((hind.comp (measurable_id.pow_const 3) measurable_id).integrable_mul
        (hS_pow_int k 3) hY1).const_mul 4
    have h22 : Integrable (fun ω ↦ 6 * ((∑ t ∈ Finset.range k, Y t ω) ^ 2 * Y k ω ^ 2)) P :=
      ((hind.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)).integrable_mul
        (hS_pow_int k 2) (hYpow_int 2 k)).const_mul 6
    have h13 : Integrable (fun ω ↦ 4 * ((∑ t ∈ Finset.range k, Y t ω) * Y k ω ^ 3)) P :=
      ((hind.comp measurable_id (measurable_id.pow_const 3)).integrable_mul
        hS1 (hYpow_int 3 k)).const_mul 4
    have h_a : Integrable (fun ω ↦ (∑ t ∈ Finset.range k, Y t ω) ^ 4 +
        4 * ((∑ t ∈ Finset.range k, Y t ω) ^ 3 * Y k ω)) P := (hS_pow_int k 4).add h31
    have h_b : Integrable (fun ω ↦ (∑ t ∈ Finset.range k, Y t ω) ^ 4 +
        4 * ((∑ t ∈ Finset.range k, Y t ω) ^ 3 * Y k ω) +
        6 * ((∑ t ∈ Finset.range k, Y t ω) ^ 2 * Y k ω ^ 2)) P := h_a.add h22
    have h_c : Integrable (fun ω ↦ (∑ t ∈ Finset.range k, Y t ω) ^ 4 +
        4 * ((∑ t ∈ Finset.range k, Y t ω) ^ 3 * Y k ω) +
        6 * ((∑ t ∈ Finset.range k, Y t ω) ^ 2 * Y k ω ^ 2) +
        4 * ((∑ t ∈ Finset.range k, Y t ω) * Y k ω ^ 3)) P := h_b.add h13
    have h31_eq : ∫ ω, (∑ t ∈ Finset.range k, Y t ω) ^ 3 * Y k ω ∂P = 0 := by
      have hind' : (fun ω ↦ (∑ t ∈ Finset.range k, Y t ω) ^ 3) ⟂ᵢ[P] (fun ω ↦ Y k ω) :=
        hind.comp (measurable_id.pow_const 3) measurable_id
      have hm := hind'.integral_fun_mul_eq_mul_integral
        ((hS_meas k).pow_const 3).aestronglyMeasurable (hYm k).aestronglyMeasurable
      rw [hm, hYmean k, mul_zero]
    have h13_eq : ∫ ω, (∑ t ∈ Finset.range k, Y t ω) * Y k ω ^ 3 ∂P = 0 := by
      have hind' : (fun ω ↦ ∑ t ∈ Finset.range k, Y t ω) ⟂ᵢ[P] (fun ω ↦ Y k ω ^ 3) :=
        hind.comp measurable_id (measurable_id.pow_const 3)
      have hm := hind'.integral_fun_mul_eq_mul_integral
        (hS_meas k).aestronglyMeasurable ((hYm k).pow_const 3).aestronglyMeasurable
      rw [hm, hS_mean k, zero_mul]
    have h22_eq : ∫ ω, (∑ t ∈ Finset.range k, Y t ω) ^ 2 * Y k ω ^ 2 ∂P =
        (∫ ω, (∑ t ∈ Finset.range k, Y t ω) ^ 2 ∂P) * ∫ ω, Y k ω ^ 2 ∂P :=
      (hind.comp (measurable_id.pow_const 2)
        (measurable_id.pow_const 2)).integral_fun_mul_eq_mul_integral
        ((hS_meas k).pow_const 2).aestronglyMeasurable
        ((hYm k).pow_const 2).aestronglyMeasurable
    have hY2 : ∫ ω, Y k ω ^ 2 ∂P ≤ C ^ 2 :=
      (integral_mono_ae (hYpow_int 2 k) (integrable_const _) (by
        filter_upwards [hYbd k] with ω hω
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hω 2)).trans_eq (by simp)
    have hY4 : ∫ ω, Y k ω ^ 4 ∂P ≤ C ^ 4 :=
      (integral_mono_ae (hYpow_int 4 k) (integrable_const _) (by
        filter_upwards [hYbd k] with ω hω
        have h4 : |Y k ω| ^ 4 = Y k ω ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
        rw [← h4]; exact pow_le_pow_left₀ (abs_nonneg _) hω 4)).trans_eq (by simp)
    have hexp : (fun ω ↦ (∑ t ∈ Finset.range (k + 1), Y t ω) ^ 4) =
        fun ω ↦ (∑ t ∈ Finset.range k, Y t ω) ^ 4 +
          4 * ((∑ t ∈ Finset.range k, Y t ω) ^ 3 * Y k ω) +
          6 * ((∑ t ∈ Finset.range k, Y t ω) ^ 2 * Y k ω ^ 2) +
          4 * ((∑ t ∈ Finset.range k, Y t ω) * Y k ω ^ 3) + Y k ω ^ 4 := funext fun ω ↦ by
      rw [Finset.sum_range_succ]; ring
    rw [hexp, integral_add h_c (hYpow_int 4 k), integral_add h_b h13,
      integral_add h_a h22, integral_add (hS_pow_int k 4) h31,
      integral_const_mul, integral_const_mul, integral_const_mul,
      h31_eq, h13_eq, h22_eq, mul_zero, add_zero, add_zero]
    have h22_le : (∫ ω, (∑ t ∈ Finset.range k, Y t ω) ^ 2 ∂P) * ∫ ω, Y k ω ^ 2 ∂P ≤
        ((k : ℝ) * C ^ 2) * C ^ 2 :=
      mul_le_mul (hS_sq k) hY2 (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
    have hstep : 3 * C ^ 4 * (k : ℝ) ^ 2 + 6 * ((k : ℝ) * C ^ 2 * C ^ 2) + C ^ 4 ≤
        3 * C ^ 4 * ((k : ℝ) + 1) ^ 2 := by
      have hC4 : 0 ≤ C ^ 4 := by positivity
      nlinarith [sq_nonneg C]
    push_cast; linarith

/-- Cauchy--Schwarz inequality for square-integrable real random variables. -/
theorem sq_integral_mul_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf2 : Integrable (fun ω ↦ f ω ^ 2) P)
    (hg2 : Integrable (fun ω ↦ g ω ^ 2) P) (hfg : Integrable (fun ω ↦ f ω * g ω) P) :
    (∫ ω, f ω * g ω ∂P) ^ 2 ≤ (∫ ω, f ω ^ 2 ∂P) * ∫ ω, g ω ^ 2 ∂P := by
  set a := ∫ ω, f ω ^ 2 ∂P
  set b := ∫ ω, f ω * g ω ∂P
  set c := ∫ ω, g ω ^ 2 ∂P
  have ha : 0 ≤ a := integral_nonneg fun _ ↦ sq_nonneg _
  have hc : 0 ≤ c := integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le ha with ha0 | ha_pos
  · have hq : ∀ t : ℝ, 0 ≤ t ^ 2 * a + 2 * t * b + c := fun t ↦ by
      have hint1 : Integrable (fun ω ↦ t ^ 2 * f ω ^ 2 + 2 * t * (f ω * g ω)) P :=
        (hf2.const_mul (t ^ 2)).add (hfg.const_mul (2 * t))
      have hint : ∫ ω, (t * f ω + g ω) ^ 2 ∂P = t ^ 2 * a + 2 * t * b + c := by
        have heq : (fun ω ↦ (t * f ω + g ω) ^ 2) =
            fun ω ↦ t ^ 2 * f ω ^ 2 + 2 * t * (f ω * g ω) + g ω ^ 2 := funext fun ω ↦ by ring
        rw [heq, integral_add hint1 hg2, integral_add (hf2.const_mul _) (hfg.const_mul _),
          integral_const_mul, integral_const_mul]
      rw [← hint]
      exact integral_nonneg fun _ ↦ sq_nonneg _
    rw [← ha0, zero_mul]
    by_contra hb0
    have hb_ne : b ≠ 0 := by intro h; rw [h, zero_pow two_ne_zero] at hb0; exact hb0 le_rfl
    have h1 := hq (-(c + 1) / (2 * b))
    have h2 : (-(c + 1) / (2 * b)) ^ 2 * a + 2 * (-(c + 1) / (2 * b)) * b + c = -1 := by
      rw [← ha0]; field_simp [hb_ne]; ring
    linarith
  · have hint1 : Integrable (fun ω ↦ a ^ 2 * g ω ^ 2 - 2 * a * b * (f ω * g ω)) P :=
      (hg2.const_mul (a ^ 2)).sub (hfg.const_mul (2 * a * b))
    have hint : ∫ ω, (a * g ω - b * f ω) ^ 2 ∂P = a * (a * c - b ^ 2) := by
      have heq : (fun ω ↦ (a * g ω - b * f ω) ^ 2) =
          fun ω ↦ a ^ 2 * g ω ^ 2 - 2 * a * b * (f ω * g ω) + b ^ 2 * f ω ^ 2 :=
        funext fun ω ↦ by ring
      rw [heq, integral_add hint1 (hf2.const_mul _), integral_sub (hg2.const_mul _)
        (hfg.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul]
      dsimp only [a, b, c]; ring
    have hnn : 0 ≤ a * (a * c - b ^ 2) := hint ▸ integral_nonneg fun _ ↦ sq_nonneg _
    have hsub : 0 ≤ a * c - b ^ 2 := (mul_nonneg_iff_of_pos_left ha_pos).1 hnn
    linarith

/-- Covariance identity, $L^2$/$L^4$/$L^3$ moment bounds, and Chebyshev-4 tail bound for
`e_n = empMean θ n - μ`. -/
theorem empMean_moment_bounds {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hθm : ∀ t, Measurable (θ t))
    (hθind : ProbabilityTheory.iIndepFun θ P)
    (hθid : ∀ t, ProbabilityTheory.IdentDistrib (θ t) (θ 0) P P)
    (hθb : ∀ t, ∀ᵐ ω ∂P, supportFun p (θ t ω) ≤ 1) :
    let μ := ∫ ω, θ 0 ω ∂P
    let e : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun n ω ↦ empMean (fun t ↦ θ t ω) n - μ
    let cov := stochasticCovMatrix P (θ 0) μ
    (∀ n : ℕ, 1 ≤ n → ∀ i j : Fin d,
      ∫ ω, (e n ω).ofLp i * (e n ω).ofLp j ∂P = (n : ℝ)⁻¹ * cov i j) ∧
    (∀ n : ℕ, 1 ≤ n → ∫ ω, ‖e n ω‖ ^ 2 ∂P ≤ (n : ℝ)⁻¹) ∧
    (∀ n : ℕ, 1 ≤ n → ∫ ω, ‖e n ω‖ ^ 4 ∂P ≤ 48 * (d : ℝ) ^ 2 * (n : ℝ)⁻¹ ^ 2) ∧
    (∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ 2 * (∫ ω, ‖e n ω‖ ^ 3 ∂P) ^ 2 ≤ 48 * (d : ℝ) ^ 2 * (n : ℝ)⁻¹) ∧
    (∀ δ > 0, ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) * P.real {ω | δ ≤ ‖e n ω‖} ≤ 48 * (d : ℝ) ^ 2 / δ ^ 4 * (n : ℝ)⁻¹) := by
  intro μ e cov
  have hθ_bd1 : ∀ t, ∀ᵐ ω ∂P, ‖θ t ω‖ ≤ 1 := fun t ↦ by
    filter_upwards [hθb t] with ω hω; exact (norm_le_supportFun hp _).trans hω
  have hint_t : ∀ t, Integrable (θ t) P := fun t ↦ integrable_theta hp hθm hθb t
  have hμ_bd : ‖μ‖ ≤ 1 := (norm_integral_le_integral_norm _).trans ((integral_mono_ae
    (hint_t 0).norm (integrable_const 1) (hθ_bd1 0)).trans_eq (by simp))
  let Z : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦ θ t ω - μ
  have hZm : ∀ t, Measurable (Z t) := fun t ↦ (hθm t).sub measurable_const
  have hZind : ProbabilityTheory.iIndepFun Z P :=
    hθind.comp (fun _ v ↦ v - μ) fun _ ↦ measurable_id.sub measurable_const
  have hZid : ∀ t, ProbabilityTheory.IdentDistrib (Z t) (Z 0) P P := fun t ↦
    (hθid t).comp (measurable_id.sub measurable_const)
  have hZbd : ∀ t, ∀ᵐ ω ∂P, ‖Z t ω‖ ≤ 2 := fun t ↦ by
    filter_upwards [hθ_bd1 t] with ω hω
    exact (norm_sub_le _ _).trans (by linarith)
  have hZcoord_m : ∀ (i : Fin d) (t : ℕ), Measurable (fun ω ↦ (Z t ω).ofLp i) := fun i t ↦
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).measurable.comp (hZm t)
  have hZcoord_bd : ∀ (i : Fin d) (t : ℕ), ∀ᵐ ω ∂P, |(Z t ω).ofLp i| ≤ 2 := fun i t ↦ by
    filter_upwards [hZbd t] with ω hω
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (Z t ω) i).trans hω
  have hZcoord_mean : ∀ (i : Fin d) (t : ℕ), ∫ ω, (Z t ω).ofLp i ∂P = 0 := fun i t ↦ by
    let proj : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := EuclideanSpace.proj i
    have hp_int := proj.integral_comp_comm (hint_t t)
    have hZ_eq : (fun ω ↦ (Z t ω).ofLp i) = fun ω ↦ proj (θ t ω) - μ.ofLp i := funext fun ω ↦ rfl
    rw [hZ_eq, integral_sub (proj.integrable_comp (hint_t t)) (integrable_const _), hp_int,
      (hθid t).integral_eq, integral_const, smul_eq_mul]
    simp [proj, μ, Measure.real]
  have he_eq : ∀ n : ℕ, 1 ≤ n → ∀ ω, e n ω = (n : ℝ)⁻¹ • ∑ t ∈ Finset.range n, Z t ω :=
    fun n hn ω ↦ by
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      dsimp only [e, Z]
      rw [empMean_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        smul_sub, ← Nat.cast_smul_eq_nsmul ℝ n μ, smul_smul, inv_mul_cancel₀ hn0, one_smul]
  have he_m : ∀ n : ℕ, Measurable (e n) := fun n ↦ by
    have h1 : (fun ω ↦ empMean (fun t ↦ θ t ω) n - μ) =
        fun ω ↦ (n : ℝ)⁻¹ • ∑ t ∈ Finset.range n, θ t ω - μ :=
      funext fun ω ↦ by rw [empMean_apply]
    change Measurable (fun ω ↦ empMean (fun t ↦ θ t ω) n - μ)
    rw [h1]
    exact (((Finset.measurable_sum _ fun t _ ↦ hθm t).const_smul
      (n : ℝ)⁻¹).sub measurable_const)
  have hebd : ∀ n : ℕ, 1 ≤ n → ∀ᵐ ω ∂P, ‖e n ω‖ ≤ 2 := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := by positivity
    filter_upwards [ae_all_iff.2 hZbd] with ω hω
    rw [he_eq n hn ω, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn_pos.le)]
    have hsum : ‖∑ t ∈ Finset.range n, Z t ω‖ ≤ (n : ℝ) * 2 :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun t _ ↦ hω t).trans_eq (by simp))
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hn_pos.le)).trans_eq
      (by field_simp [hn_pos.ne'])
  have hint_pow : ∀ (k : ℕ) (n : ℕ), 1 ≤ n → Integrable (fun ω ↦ ‖e n ω‖ ^ k) P :=
    fun k n hn ↦ integrable_of_meas_bd ((he_m n).norm.pow_const k) (C := (2 : ℝ) ^ k) (by
      filter_upwards [hebd n hn] with ω hω
      rw [abs_of_nonneg (pow_nonneg (norm_nonneg _) k)]
      exact pow_le_pow_left₀ (norm_nonneg _) hω k)
  have hcov : ∀ n : ℕ, 1 ≤ n → ∀ i j : Fin d,
      ∫ ω, (e n ω).ofLp i * (e n ω).ofLp j ∂P = (n : ℝ)⁻¹ * cov i j := by
    intro n hn i j
    have hn_pos : (0 : ℝ) < n := by positivity
    have hint_prod : ∀ s t : ℕ,
        Integrable (fun ω ↦ (Z s ω).ofLp i * (Z t ω).ofLp j) P := fun s t ↦
      integrable_of_meas_bd ((hZcoord_m i s).mul (hZcoord_m j t)) (C := 4) (by
        filter_upwards [hZcoord_bd i s, hZcoord_bd j t] with ω hs ht
        rw [abs_mul]; nlinarith [abs_nonneg ((Z s ω).ofLp i), abs_nonneg ((Z t ω).ofLp j)])
    have hterm_eq : ∀ s t : ℕ,
        ∫ ω, (Z s ω).ofLp i * (Z t ω).ofLp j ∂P = if s = t then cov i j else 0 := fun s t ↦ by
      split_ifs with hst
      · subst hst
        have hcomp : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp i * z.ofLp j) :=
          (((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).measurable).mul
            (((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).measurable)
        simpa [Z, cov, stochasticCovMatrix_apply] using ((hZid s).comp hcomp).integral_eq
      · have hind : (fun ω ↦ (Z s ω).ofLp i) ⟂ᵢ[P] (fun ω ↦ (Z t ω).ofLp j) :=
          (hZind.indepFun hst).comp
            ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).measurable
            ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).measurable
        rw [hind.integral_fun_mul_eq_mul_integral (hZcoord_m i s).aestronglyMeasurable
          (hZcoord_m j t).aestronglyMeasurable, hZcoord_mean i s, hZcoord_mean j t, mul_zero]
    have hpt : (fun ω ↦ (e n ω).ofLp i * (e n ω).ofLp j) =
        fun ω ↦ (n : ℝ)⁻¹ ^ 2 * ∑ s ∈ Finset.range n, ∑ t ∈ Finset.range n,
          (Z s ω).ofLp i * (Z t ω).ofLp j := funext fun ω ↦ by
      have h1 : (e n ω).ofLp i = (n : ℝ)⁻¹ * ∑ s ∈ Finset.range n, (Z s ω).ofLp i := by
        rw [he_eq n hn ω, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
          Finset.sum_apply]
      have h2 : (e n ω).ofLp j = (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, (Z t ω).ofLp j := by
        rw [he_eq n hn ω, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
          Finset.sum_apply]
      rw [h1, h2]
      calc ((n : ℝ)⁻¹ * ∑ s ∈ Finset.range n, (Z s ω).ofLp i) *
              ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, (Z t ω).ofLp j)
          = (n : ℝ)⁻¹ ^ 2 * ((∑ s ∈ Finset.range n, (Z s ω).ofLp i) *
              ∑ t ∈ Finset.range n, (Z t ω).ofLp j) := by ring
        _ = (n : ℝ)⁻¹ ^ 2 * ∑ s ∈ Finset.range n, ∑ t ∈ Finset.range n,
              (Z s ω).ofLp i * (Z t ω).ofLp j := by
            rw [Finset.sum_mul]; congr 1
            exact Finset.sum_congr rfl fun s _ ↦ Finset.mul_sum _ _ _
    rw [hpt, integral_const_mul,
      integral_finsetSum _ fun s _ ↦ integrable_finsetSum _ fun t _ ↦ hint_prod s t]
    have hsum : ∑ s ∈ Finset.range n, ∫ ω, ∑ t ∈ Finset.range n,
        (Z s ω).ofLp i * (Z t ω).ofLp j ∂P = (n : ℝ) * cov i j := by
      have hs_eq : ∀ s ∈ Finset.range n,
          ∫ ω, ∑ t ∈ Finset.range n, (Z s ω).ofLp i * (Z t ω).ofLp j ∂P = cov i j := fun s hs ↦ by
        rw [integral_finsetSum _ fun t _ ↦ hint_prod s t]
        simp_rw [hterm_eq s]
        simp [Finset.mem_range.1 hs]
      rw [Finset.sum_congr rfl hs_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsum]; field_simp [hn_pos.ne']
  have hl2 : ∀ n : ℕ, 1 ≤ n → ∫ ω, ‖e n ω‖ ^ 2 ∂P ≤ (n : ℝ)⁻¹ := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have h0_le1 : ∫ ω, ‖θ 0 ω‖ ^ 2 ∂P ≤ 1 :=
      (integral_mono_ae (integrable_of_meas_bd ((hθm 0).norm.pow_const 2) (C := 1) (by
        filter_upwards [hθ_bd1 0] with ω hω
        rw [abs_of_nonneg (sq_nonneg _)]; exact (pow_le_pow_left₀ (norm_nonneg _) hω 2).trans_eq
          (one_pow 2))) (integrable_const 1) (by
        filter_upwards [hθ_bd1 0] with ω hω
        exact (pow_le_pow_left₀ (norm_nonneg _) hω 2).trans_eq (one_pow 2))).trans_eq (by simp)
    have hsq := iid_sum_norm_sq_le P θ hθm hθind hθid zero_le_one hθ_bd1 n
    have hpt : (fun ω ↦ ‖e n ω‖ ^ 2) =
        fun ω ↦ (n : ℝ)⁻¹ ^ 2 * ‖∑ t ∈ Finset.range n, (θ t ω - ∫ ω', θ 0 ω' ∂P)‖ ^ 2 :=
      funext fun ω ↦ by
        have he' : e n ω = (n : ℝ)⁻¹ • ∑ t ∈ Finset.range n, (θ t ω - ∫ ω', θ 0 ω' ∂P) :=
          he_eq n hn ω
        rw [he', norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn_pos.le), mul_pow]
    rw [hpt, integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (hsq.trans (mul_le_of_le_one_right hn_pos.le h0_le1))
      (sq_nonneg _)).trans_eq ?_
    field_simp [hn_pos.ne']
  have hl4 : ∀ n : ℕ, 1 ≤ n → ∫ ω, ‖e n ω‖ ^ 4 ∂P ≤ 48 * (d : ℝ) ^ 2 * (n : ℝ)⁻¹ ^ 2 := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hint_coord4 : ∀ i : Fin d, Integrable (fun ω ↦ (e n ω).ofLp i ^ 4) P := fun i ↦
      integrable_of_meas_bd ((((continuous_apply i).comp
        (PiLp.continuous_ofLp 2 _)).measurable.comp (he_m n)).pow_const 4) (C := 16) (by
        filter_upwards [hebd n hn] with ω hω
        have hi : |(e n ω).ofLp i| ≤ 2 := by
          simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (e n ω) i).trans hω
        have h4 : |(e n ω).ofLp i| ^ 4 = (e n ω).ofLp i ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
        rw [abs_of_nonneg (h4 ▸ pow_nonneg (abs_nonneg _) 4), ← h4]
        exact (pow_le_pow_left₀ (abs_nonneg _) hi 4).trans_eq (by norm_num))
    have hpt_le : ∀ ω, ‖e n ω‖ ^ 4 ≤ (d : ℝ) * ∑ i : Fin d, (e n ω).ofLp i ^ 4 := fun ω ↦ by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, EuclideanSpace.real_norm_sq_eq]
      have hsq := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f :=
        fun i : Fin d ↦ (e n ω).ofLp i ^ 2)
      simp only [Finset.card_univ, Fintype.card_fin] at hsq
      refine hsq.trans_eq ?_
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hcoord4 : ∀ i : Fin d, ∫ ω, (e n ω).ofLp i ^ 4 ∂P ≤ 48 * (n : ℝ)⁻¹ ^ 2 := fun i ↦ by
      have hYi : ProbabilityTheory.iIndepFun (fun t ω ↦ (Z t ω).ofLp i) P :=
        hZind.comp (fun _ v ↦ v.ofLp i) fun _ ↦
          ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).measurable
      have h4 := iid_scalar_sum_fourth_le (fun t ω ↦ (Z t ω).ofLp i) (hZcoord_m i) hYi
        (hZcoord_mean i) (hZcoord_bd i) n
      have hpt_c : (fun ω ↦ (e n ω).ofLp i ^ 4) =
          fun ω ↦ (n : ℝ)⁻¹ ^ 4 * (∑ t ∈ Finset.range n, (Z t ω).ofLp i) ^ 4 := funext fun ω ↦ by
        rw [he_eq n hn ω, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum]
        simp only [Finset.sum_apply]; ring
      rw [hpt_c, integral_const_mul]
      refine (mul_le_mul_of_nonneg_left h4 (pow_nonneg (inv_nonneg.2 hn_pos.le) 4)).trans_eq ?_
      field_simp [hn_pos.ne']; ring
    have hint_rhs : Integrable (fun ω ↦ (d : ℝ) * ∑ i : Fin d, (e n ω).ofLp i ^ 4) P :=
      (integrable_finsetSum _ fun i _ ↦ hint_coord4 i).const_mul (d : ℝ)
    refine (integral_mono (hint_pow 4 n hn) hint_rhs hpt_le).trans ?_
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_coord4 i]
    calc (d : ℝ) * ∑ i : Fin d, ∫ ω, (e n ω).ofLp i ^ 4 ∂P
        ≤ (d : ℝ) * ∑ _i : Fin d, (48 * (n : ℝ)⁻¹ ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hcoord4 i) (Nat.cast_nonneg d)
      _ = 48 * (d : ℝ) ^ 2 * (n : ℝ)⁻¹ ^ 2 := by simp; ring
  have hl3 : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ 2 * (∫ ω, ‖e n ω‖ ^ 3 ∂P) ^ 2 ≤ 48 * (d : ℝ) ^ 2 * (n : ℝ)⁻¹ := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hint4 : Integrable (fun ω ↦ (‖e n ω‖ ^ 2) ^ 2) P :=
      (hint_pow 4 n hn).congr (Eventually.of_forall fun ω ↦ by ring)
    have hcs := sq_integral_mul_le (P := P) (f := fun ω ↦ ‖e n ω‖) (g := fun ω ↦ ‖e n ω‖ ^ 2)
      (hint_pow 2 n hn) hint4 ((hint_pow 3 n hn).congr (Eventually.of_forall fun ω ↦ by ring))
    have h3_eq : (fun ω ↦ ‖e n ω‖ * ‖e n ω‖ ^ 2) = fun ω ↦ ‖e n ω‖ ^ 3 := funext fun ω ↦ by ring
    have h4_eq : (fun ω ↦ (‖e n ω‖ ^ 2) ^ 2) = fun ω ↦ ‖e n ω‖ ^ 4 := funext fun ω ↦ by ring
    rw [h3_eq, h4_eq] at hcs
    have hmul := mul_le_mul (hl2 n hn) (hl4 n hn)
      (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _)
      (inv_nonneg.2 hn_pos.le)
    have hfin := mul_le_mul_of_nonneg_left (hcs.trans hmul) (sq_nonneg (n : ℝ))
    refine hfin.trans_eq ?_
    field_simp [hn_pos.ne']
  have htail : ∀ δ > 0, ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) * P.real {ω | δ ≤ ‖e n ω‖} ≤ 48 * (d : ℝ) ^ 2 / δ ^ 4 * (n : ℝ)⁻¹ := by
    intro δ hδ n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun ω ↦ pow_nonneg (norm_nonneg (e n ω)) 4) (hint_pow 4 n hn) (δ ^ 4)
    have hsub : {ω | δ ≤ ‖e n ω‖} ⊆ {ω | δ ^ 4 ≤ ‖e n ω‖ ^ 4} := fun ω hω ↦
      pow_le_pow_left₀ hδ.le hω 4
    have hm_le : P.real {ω | δ ≤ ‖e n ω‖} ≤ P.real {ω | δ ^ 4 ≤ ‖e n ω‖ ^ 4} :=
      measureReal_mono hsub
    have hprob_le : δ ^ 4 * P.real {ω | δ ≤ ‖e n ω‖} ≤ 48 * (d : ℝ) ^ 2 * (n : ℝ)⁻¹ ^ 2 :=
      (mul_le_mul_of_nonneg_left hm_le (pow_nonneg hδ.le 4)).trans (hmarkov.trans (hl4 n hn))
    have hdiv := (le_div_iff₀' (pow_pos hδ 4)).2 hprob_le
    refine (mul_le_mul_of_nonneg_left hdiv hn_pos.le).trans_eq ?_
    field_simp [hn_pos.ne', hδ.ne']
  exact ⟨hcov, hl2, hl4, hl3, htail⟩

/-- Coordinate-wise centering of the empirical mean deviation `empMean θ n - μ`. -/
theorem empMean_coord_mean_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hθm : ∀ t, Measurable (θ t))
    (hθid : ∀ t, ProbabilityTheory.IdentDistrib (θ t) (θ 0) P P)
    (hθb : ∀ t, ∀ᵐ ω ∂P, supportFun p (θ t ω) ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) (i : Fin d) :
    let μ := ∫ ω, θ 0 ω ∂P
    ∫ ω, (empMean (fun t ↦ θ t ω) n - μ).ofLp i ∂P = 0 := by
  intro μ
  have hint_t : ∀ t, Integrable (θ t) P := fun t ↦ integrable_theta hp hθm hθb t
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  let proj : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := EuclideanSpace.proj i
  have hterm : ∀ t : ℕ, Integrable (fun ω ↦ proj (θ t ω) - μ.ofLp i) P := fun t ↦
    (proj.integrable_comp (hint_t t)).sub (integrable_const _)
  have hmean0 : ∀ t : ℕ, ∫ ω, (proj (θ t ω) - μ.ofLp i) ∂P = 0 := fun t ↦ by
    rw [integral_sub (proj.integrable_comp (hint_t t)) (integrable_const _),
      proj.integral_comp_comm (hint_t t), (hθid t).integral_eq, integral_const, smul_eq_mul]
    simp [proj, μ, Measure.real]
  have hpt : (fun ω ↦ (empMean (fun t ↦ θ t ω) n - μ).ofLp i) =
      fun ω ↦ (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, (proj (θ t ω) - μ.ofLp i) := funext fun ω ↦ by
    have heq : empMean (fun t ↦ θ t ω) n - μ =
        (n : ℝ)⁻¹ • ∑ t ∈ Finset.range n, (θ t ω - μ) := by
      rw [empMean_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        smul_sub, ← Nat.cast_smul_eq_nsmul ℝ n μ, smul_smul, inv_mul_cancel₀ hn0, one_smul]
    rw [heq, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
    congr 1
  rw [hpt, integral_const_mul, integral_finsetSum _ fun t _ ↦ hterm t]
  simp [hmean0]

/-- Decay of `n * E[‖e n‖^3]` and `n * P.real {δ ≤ ‖e n‖}` from `empMean_moment_bounds`. -/
theorem empMean_cubic_and_tail_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (e : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hl3 : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ 2 * (∫ ω, ‖e n ω‖ ^ 3 ∂P) ^ 2 ≤ 48 * (d : ℝ) ^ 2 * (n : ℝ)⁻¹)
    (htail : ∀ δ > 0, ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) * P.real {ω | δ ≤ ‖e n ω‖} ≤ 48 * (d : ℝ) ^ 2 / δ ^ 4 * (n : ℝ)⁻¹)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ∫ ω, ‖e n ω‖ ^ 3 ∂P) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * P.real {ω | δ ≤ ‖e n ω‖}) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  refine ⟨?_, ?_⟩
  · have hup0 : Tendsto (fun n : ℕ ↦ 48 * (d : ℝ) ^ 2 * (n : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 48 * (d : ℝ) ^ 2)).mul hinv
    have hup : Tendsto (fun n : ℕ ↦ Real.sqrt (48 * (d : ℝ) ^ 2 * (n : ℝ)⁻¹)) atTop (𝓝 0) :=
      Real.sqrt_zero ▸ (Real.continuous_sqrt.continuousAt.tendsto.comp hup0)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun n ↦
        mul_nonneg (Nat.cast_nonneg n) (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 3)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnn : 0 ≤ (n : ℝ) * ∫ ω, ‖e n ω‖ ^ 3 ∂P :=
      mul_nonneg (Nat.cast_nonneg n) (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 3)
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt (by rw [mul_pow]; exact hl3 n hn)
  · have hup : Tendsto (fun n : ℕ ↦ 48 * (d : ℝ) ^ 2 / δ ^ 4 * (n : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 48 * (d : ℝ) ^ 2 / δ ^ 4)).mul hinv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun n ↦ mul_nonneg (Nat.cast_nonneg n) measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact htail δ hδ n hn

end CovarianceAndMoments

/-! ### 2. Hindsight Correction Limit -/

section HindsightLimit

/-- Hindsight correction limit: under the hypotheses of `prop:local-stochastic`,
`E[h(∑_{t<T} θ_t)] - T * h(μ) → (1 / 2) * trace(∇²h(μ) Σ)` as `T → ∞`. -/
theorem hindsight_correction_limit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hθm : ∀ t, Measurable (θ t))
    (hθind : ProbabilityTheory.iIndepFun θ P)
    (hθid : ∀ t, ProbabilityTheory.IdentDistrib (θ t) (θ 0) P P)
    (hθb : ∀ t, ∀ᵐ ω ∂P, supportFun p (θ t ω) ≤ 1)
    (hμ : (∫ ω, θ 0 ω ∂P) ≠ 0)
    (hp2 : p = 2 ∨ ∀ i : Fin d, (∫ ω, θ 0 ω ∂P).ofLp i ≠ 0) :
    let μ := ∫ ω, θ 0 ω ∂P
    let cov := stochasticCovMatrix P (θ 0) μ
    Tendsto (fun T : ℕ ↦
      (∫ ω, supportFun p (∑ t ∈ Finset.range T, θ t ω) ∂P) - (T : ℝ) * supportFun p μ)
      atTop (𝓝 ((1 / 2 : ℝ) * Matrix.trace (supportHessian p μ * cov))) := by
  intro μ cov
  have hp1 : 1 < p := by linarith
  have hθ_all : ∀ᵐ ω ∂P, ∀ t, supportFun p (θ t ω) ≤ 1 := ae_all_iff.2 hθb
  have hθ_bd1 : ∀ t, ∀ᵐ ω ∂P, ‖θ t ω‖ ≤ 1 := fun t ↦ by
    filter_upwards [hθb t] with ω hω; exact (norm_le_supportFun hp _).trans hω
  have hint_t : ∀ t, Integrable (θ t) P := fun t ↦ integrable_theta hp hθm hθb t
  have hμ_bd : ‖μ‖ ≤ 1 := (norm_integral_le_integral_norm _).trans ((integral_mono_ae
    (hint_t 0).norm (integrable_const 1) (hθ_bd1 0)).trans_eq (by simp))
  obtain ⟨hcov, _, _, hl3, htail⟩ := empMean_moment_bounds P hp θ hθm hθind hθid hθb
  obtain ⟨δ, hδ_pos, Ctay, hCtay0, hTaylor⟩ := supportBregman_taylor_locallyUniform hp hμ hp2
  let e : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun n ω ↦ empMean (fun t ↦ θ t ω) n - μ
  let H := supportHessian p μ
  let HCLM := supportHessianCLM p μ
  have hem_meas : ∀ n : ℕ, Measurable (fun ω ↦ empMean (fun t ↦ θ t ω) n) := fun n ↦ by
    rw [show (fun ω ↦ empMean (fun t ↦ θ t ω) n) =
        fun ω ↦ (n : ℝ)⁻¹ • ∑ t ∈ Finset.range n, θ t ω from
      funext fun ω ↦ empMean_apply _ n]
    exact (Finset.measurable_sum _ fun t _ ↦ hθm t).const_smul (n : ℝ)⁻¹
  have he_m : ∀ n : ℕ, Measurable (e n) := fun n ↦ (hem_meas n).sub measurable_const
  have he_bd : ∀ n : ℕ, 1 ≤ n → ∀ᵐ ω ∂P, ‖e n ω‖ ≤ 2 := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := by positivity
    filter_upwards [hθ_all] with ω hω
    have hmean1 : ‖empMean (fun t ↦ θ t ω) n‖ ≤ 1 := by
      rw [empMean_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn_pos.le)]
      have hsum : ‖∑ t ∈ Finset.range n, θ t ω‖ ≤ (n : ℝ) :=
        (norm_sum_le _ _).trans ((Finset.sum_le_sum fun t _ ↦
          (norm_le_supportFun hp _).trans (hω t)).trans_eq (by simp))
      exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hn_pos.le)).trans_eq
        (inv_mul_cancel₀ hn_pos.ne')
    exact (norm_sub_le _ _).trans (by linarith)
  let Koff : ℝ := 2 + (1 / 2 : ℝ) * ‖HCLM‖ * 4
  have hKoff_nn : 0 ≤ Koff := by positivity
  have hquad_eq : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) * ∫ ω, (1 / 2 : ℝ) * ((e n ω).ofLp ⬝ᵥ (H *ᵥ (e n ω).ofLp)) ∂P =
        (1 / 2 : ℝ) * Matrix.trace (H * cov) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hint_ij : ∀ i j : Fin d, Integrable (fun ω ↦ (e n ω).ofLp i * (e n ω).ofLp j) P :=
      fun i j ↦ integrable_of_meas_bd ((((continuous_apply i).comp
        (PiLp.continuous_ofLp 2 _)).measurable.comp (he_m n)).mul (((continuous_apply j).comp
          (PiLp.continuous_ofLp 2 _)).measurable.comp (he_m n))) (C := 4) (by
        filter_upwards [he_bd n hn] with ω hω
        have hi : |(e n ω).ofLp i| ≤ 2 := by
          simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (e n ω) i).trans hω
        have hj : |(e n ω).ofLp j| ≤ 2 := by
          simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (e n ω) j).trans hω
        rw [abs_mul]; nlinarith [abs_nonneg ((e n ω).ofLp i), abs_nonneg ((e n ω).ofLp j)])
    have hsum_eq : (fun ω ↦ (e n ω).ofLp ⬝ᵥ (H *ᵥ (e n ω).ofLp)) =
        fun ω ↦ ∑ i : Fin d, ∑ j : Fin d, H i j * ((e n ω).ofLp i * (e n ω).ofLp j) :=
      funext fun ω ↦ by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [integral_const_mul, hsum_eq,
      integral_finsetSum (Finset.univ) fun i _ ↦
        integrable_finsetSum (Finset.univ) fun j _ ↦ (hint_ij i j).const_mul (H i j)]
    have hterm : ∀ i : Fin d,
        ∫ ω, ∑ j : Fin d, H i j * ((e n ω).ofLp i * (e n ω).ofLp j) ∂P =
          ∑ j : Fin d, H i j * ((n : ℝ)⁻¹ * cov i j) := fun i ↦ by
      rw [integral_finsetSum (Finset.univ) fun j _ ↦ (hint_ij i j).const_mul (H i j)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, hcov n hn i j]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
    have halg : (∑ i : Fin d, ∑ j : Fin d, H i j * ((n : ℝ)⁻¹ * cov i j)) =
        (n : ℝ)⁻¹ * ∑ i : Fin d, ∑ j : Fin d, H i j * cov i j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [halg, trace_supportHessian_mul_stochasticCovMatrix]
    dsimp [H, cov]
    rw [show (∑ i : Fin d, ∑ j : Fin d, supportHessian p μ i j *
        stochasticCovMatrix P (θ 0) μ i j) =
      ∑ i : Fin d, ∑ j : Fin d, supportHessian p μ i j *
        ∫ ω, (θ 0 ω - μ).ofLp i * (θ 0 ω - μ).ofLp j ∂P from
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [stochasticCovMatrix_apply]]
    have hsub_eq : (∑ i : Fin d, ∑ j : Fin d, supportHessian p μ i j *
          ∫ ω, ((θ 0 ω).ofLp i - μ.ofLp i) * ((θ 0 ω).ofLp j - μ.ofLp j) ∂P) =
        ∑ i : Fin d, ∑ j : Fin d, supportHessian p μ i j *
          ∫ ω, (θ 0 ω - μ).ofLp i * (θ 0 ω - μ).ofLp j ∂P := rfl
    rw [hsub_eq]
    field_simp [hn_pos.ne']
  have hdiff_tend : Tendsto (fun n : ℕ ↦
      (n : ℝ) * ∫ ω, supportBregman p (empMean (fun t ↦ θ t ω) n) μ ∂P -
        (1 / 2 : ℝ) * Matrix.trace (H * cov)) atTop (𝓝 0) := by
    have hsup := (continuous_supportFun (d := d) hp1).measurable
    obtain ⟨h3_tend, htail_tend⟩ := empMean_cubic_and_tail_tendsto e hl3 htail hδ_pos
    have hupper : Tendsto (fun n : ℕ ↦
        Ctay * ((n : ℝ) * ∫ ω, ‖e n ω‖ ^ 3 ∂P) +
          Koff * ((n : ℝ) * P.real {ω | δ ≤ ‖e n ω‖})) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := Ctay)).mul h3_tend).add
        ((tendsto_const_nhds (x := Koff)).mul htail_tend)
    refine tendsto_zero_iff_norm_tendsto_zero.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hupper (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hemp_le : ∀ ω, (∀ t, supportFun p (θ t ω) ≤ 1) →
        supportFun p (empMean (fun t ↦ θ t ω) n) ≤ 1 := fun ω hω ↦ by
      have hsum_le : supportFun p (∑ t ∈ Finset.range n, θ t ω) ≤ (n : ℝ) := by
        clear * - hp1 hω
        have htri : ∀ m : ℕ, supportFun p (∑ t ∈ Finset.range m, θ t ω) ≤
            ∑ t ∈ Finset.range m, supportFun p (θ t ω) := fun m ↦ by
          induction m with
          | zero => simp [supportFun_zero hp1]
          | succ k ih =>
            rw [Finset.sum_range_succ, Finset.sum_range_succ]
            exact (supportFun_add_le hp1 _ _).trans (add_le_add ih le_rfl)
        exact (htri n).trans ((Finset.sum_le_sum fun t _ ↦ hω t).trans_eq (by simp))
      rw [empMean_apply, supportFun_smul hp1, abs_of_pos (inv_pos.2 hn_pos)]
      exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 hn_pos.le)).trans_eq
        (inv_mul_cancel₀ hn_pos.ne')
    have hsb_int : Integrable (fun ω ↦ supportBregman p (empMean (fun t ↦ θ t ω) n) μ) P :=
      integrable_of_meas_bd (by
        simp_rw [supportBregman_apply]
        exact (hsup.comp (hem_meas n)).sub ((innerSL ℝ (ftlSelect p μ)).continuous.measurable.comp
          (hem_meas n))) (C := 2) (by
        filter_upwards [hθ_all] with ω hω
        rw [abs_of_nonneg (supportBregman_nonneg hp1 _ _)]
        exact (supportBregman_le_two_mul_supportFun hp1 _ _).trans (by linarith [hemp_le ω hω]))
    have hqf_meas : Measurable (fun ω ↦ (1 / 2 : ℝ) * ((e n ω).ofLp ⬝ᵥ (H *ᵥ (e n ω).ofLp))) := by
      have heq : (fun ω ↦ (1 / 2 : ℝ) * ((e n ω).ofLp ⬝ᵥ (H *ᵥ (e n ω).ofLp))) =
          fun ω ↦ (1 / 2 : ℝ) * ⟪e n ω, HCLM (e n ω)⟫_ℝ := funext fun ω ↦ by
        simp [HCLM, H, supportHessianCLM_apply, PiLp.inner_apply, dotProduct, mul_comm]
      rw [heq]
      exact ((((continuous_inner (𝕜 := ℝ)).comp
        (continuous_id.prodMk HCLM.continuous)).measurable).comp (he_m n)).const_mul (1 / 2)
    have hqf_bd : ∀ ω, ‖e n ω‖ ≤ 2 →
        |(1 / 2 : ℝ) * ((e n ω).ofLp ⬝ᵥ (H *ᵥ (e n ω).ofLp))| ≤
          (1 / 2 : ℝ) * ‖HCLM‖ * 4 := fun ω hω ↦ by
      have heq : (e n ω).ofLp ⬝ᵥ (H *ᵥ (e n ω).ofLp) = ⟪e n ω, HCLM (e n ω)⟫_ℝ := by
        simp [HCLM, H, supportHessianCLM_apply, PiLp.inner_apply, dotProduct, mul_comm]
      rw [heq, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
      have h1 : |⟪e n ω, HCLM (e n ω)⟫_ℝ| ≤ ‖e n ω‖ * (‖HCLM‖ * ‖e n ω‖) :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (HCLM.le_opNorm _) (norm_nonneg _))
      have h2 : ‖e n ω‖ * (‖HCLM‖ * ‖e n ω‖) ≤ ‖HCLM‖ * 4 := by
        have hsq : ‖e n ω‖ ^ 2 ≤ 4 := (pow_le_pow_left₀ (norm_nonneg _) hω 2).trans_eq (by norm_num)
        nlinarith [norm_nonneg HCLM]
      nlinarith
    have hqf_int : Integrable (fun ω ↦ (1 / 2 : ℝ) * ((e n ω).ofLp ⬝ᵥ (H *ᵥ (e n ω).ofLp))) P :=
      integrable_of_meas_bd hqf_meas (C := (1 / 2 : ℝ) * ‖HCLM‖ * 4) (by
        filter_upwards [he_bd n hn] with ω hω; exact hqf_bd ω hω)
    have hint3 : Integrable (fun ω ↦ ‖e n ω‖ ^ 3) P :=
      integrable_of_meas_bd ((he_m n).norm.pow_const 3) (C := 8) (by
        filter_upwards [he_bd n hn] with ω hω
        rw [abs_of_nonneg (pow_nonneg (norm_nonneg _) 3)]
        exact (pow_le_pow_left₀ (norm_nonneg _) hω 3).trans_eq (by norm_num))
    have hset_m : MeasurableSet {ω | δ ≤ ‖e n ω‖} := measurableSet_le measurable_const (he_m n).norm
    have hind_int : Integrable (fun ω ↦ ({ω | δ ≤ ‖e n ω‖} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) ω)
        P := (integrable_const 1).indicator hset_m
    have hpt_bd : ∀ᵐ ω ∂P,
        |supportBregman p (empMean (fun t ↦ θ t ω) n) μ -
          (1 / 2 : ℝ) * ((e n ω).ofLp ⬝ᵥ (H *ᵥ (e n ω).ofLp))| ≤
          Ctay * ‖e n ω‖ ^ 3 +
            Koff * ({ω | δ ≤ ‖e n ω‖} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) ω := by
      filter_upwards [hθ_all, he_bd n hn] with ω hω hω_bd
      by_cases hδ_mem : ‖e n ω‖ ≤ δ
      · have hT := (hTaylor μ (Metric.mem_closedBall_self hδ_pos.le) (e n ω) hδ_mem).1
        rw [show μ + e n ω = empMean (fun t ↦ θ t ω) n by simp [e]] at hT
        have hnn : 0 ≤ Koff * ({ω | δ ≤ ‖e n ω‖} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) ω :=
          mul_nonneg hKoff_nn (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        linarith
      · push Not at hδ_mem
        have hsb_le : |supportBregman p (empMean (fun t ↦ θ t ω) n) μ| ≤ 2 := by
          rw [abs_of_nonneg (supportBregman_nonneg hp1 _ _)]
          exact (supportBregman_le_two_mul_supportFun hp1 _ _).trans (by linarith [hemp_le ω hω])
        have hq_le := hqf_bd ω hω_bd
        rw [Set.indicator_of_mem hδ_mem.le, mul_one]
        have h3_nn : 0 ≤ Ctay * ‖e n ω‖ ^ 3 := mul_nonneg hCtay0 (pow_nonneg (norm_nonneg _) 3)
        have hKoff_eq : Koff = 2 + (1 / 2 : ℝ) * ‖HCLM‖ * 4 := rfl
        exact (abs_sub _ _).trans (by linarith)
    rw [← hquad_eq n hn, ← mul_sub, ← integral_sub hsb_int hqf_int, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hn_pos.le]
    have habs_le := abs_integral_le_integral_abs.trans
      (integral_mono_ae (hsb_int.sub hqf_int).abs ((hint3.const_mul Ctay).add
        (hind_int.const_mul Koff)) hpt_bd)
    change |∫ ω, (supportBregman p (empMean (fun t ↦ θ t ω) n) μ -
        (1 / 2 : ℝ) * ((e n ω).ofLp ⬝ᵥ (H *ᵥ (e n ω).ofLp))) ∂P| ≤
      ∫ ω, (Ctay * ‖e n ω‖ ^ 3 +
        Koff * ({ω | δ ≤ ‖e n ω‖} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) ω) ∂P at habs_le
    rw [integral_add (hint3.const_mul Ctay) (hind_int.const_mul Koff), integral_const_mul,
      integral_const_mul, integral_indicator hset_m, setIntegral_const, smul_eq_mul, mul_one]
      at habs_le
    exact (mul_le_mul_of_nonneg_left habs_le hn_pos.le).trans_eq (by ring)
  have hlim := hdiff_tend.add (tendsto_const_nhds (x := (1 / 2 : ℝ) * Matrix.trace (H * cov)))
  rw [zero_add] at hlim
  refine hlim.congr fun T ↦ ?_
  have hbi := (stochastic_bregman_information P hp θ hθm hθid hθb).2.2 T
  rw [← hbi.2]; ring

end HindsightLimit

/-! ### 3. Shared Helpers, Population Excess Loss, and FTL Regret Limit -/

section PopulationExcessLossAndShift

/-- Continuity of `ftlSelect p` away from `0` for `1 < p`. -/
theorem continuousAt_ftlSelect_of_ne_zero {d : ℕ} {p : ℝ} (hp : 1 < p)
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0) :
    ContinuousAt (ftlSelect (d := d) p) a := by
  have hr : 1 < dualExp p := (dualExp_holderConjugate hp).symm.lt
  have hha : 0 < supportFun p a := (supportFun_pos_iff hp a).mpr ha
  have hgrad : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
      fun i : Fin d ↦ Convex.lpPowerDeriv (dualExp p) (y.ofLp i)) :=
    continuous_pi fun i ↦ (Convex.continuous_lpPowerDeriv hr).comp
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))
  have hden : ContinuousAt (fun y : EuclideanSpace ℝ (Fin d) ↦
      supportFun p y ^ (dualExp p - 1)) a :=
    (continuous_supportFun hp).continuousAt.rpow continuousAt_const (Or.inl hha.ne')
  have hcomp := (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.mpr fun i ↦
    (((continuous_apply i).comp hgrad).continuousAt).div hden (Real.rpow_pos_of_pos hha _).ne')
  refine hcomp.congr (Eventually.of_forall fun y ↦ ?_)
  ext i; simp [ftlSelect_apply, Convex.lpVecNormGrad_apply, ← supportFun_apply]

/-- Borel measurability of `beta2 d p`. -/
theorem measurable_beta2 {d : ℕ} (p : ℝ) : Measurable (beta2 d p) := by
  rw [show beta2 d p = fun u ↦ if dStar d p ≤ u then
      Real.sqrt (mp p * (u + 2) / capF2 d p) else 0 from funext fun u ↦ beta2_apply d p u]
  exact Measurable.ite (measurableSet_le measurable_const measurable_id)
    (Real.continuous_sqrt.measurable.comp
      ((measurable_const.mul (measurable_id.add measurable_const)).div_const _))
    measurable_const

/-- Borel measurability of `beta1 d p`. -/
theorem measurable_beta1 {d : ℕ} (p : ℝ) : Measurable (beta1 d p) := by
  rw [show beta1 d p = fun u ↦ if u < dStar d p then
      epsP p * (u + 2) ^ (1 / dualExp p) else beta2 d p u from funext fun u ↦ beta1_apply d p u]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    (measurable_const.mul ((measurable_id.add measurable_const).pow_const _))
    (measurable_beta2 p)

/-- Measurability of the cumulative shifted-loss state of Algorithm 1 (`algOneClockState`). -/
theorem measurable_algOneClock_shiftedSum {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 2 ≤ p)
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hθm : ∀ t, Measurable (θ t)) (n : ℕ) :
    Measurable (fun ω ↦ (algOneClockState p (fun s ↦ θ s ω) n).shiftedSum) := by
  have hp1 : 1 < p := by linarith
  have hxm := fun t ↦ causal_meas_of hθm (algOneClock_isMeasurableCausalLP hd hp) t
  rw [show (fun ω ↦ (algOneClockState p (fun s ↦ θ s ω) n).shiftedSum) =
      fun ω ↦ slack p (fun s ↦ θ s ω) n +
        ((∑ t ∈ Finset.range n, ⟪algOneClockAction p (fun s ↦ θ s ω) t, θ t ω⟫_ℝ) +
          supportFun p (- ∑ t ∈ Finset.range n, θ t ω)) from funext fun ω ↦ by
    rw [((algOneClock_state_spec hd hp _).1 n).2.1, shiftedLossSum_eq_slack_add_regret,
      regret_apply, negCumLoss_apply]]
  exact (measurable_slack hp1 hθm n).add ((Finset.measurable_sum _ fun t _ ↦
    (continuous_inner (𝕜 := ℝ)).measurable.comp ((hxm t).prodMk (hθm t))).add
    ((continuous_supportFun hp1).measurable.comp (Finset.measurable_sum _ fun t _ ↦ hθm t).neg))

/-- Measurability of the empirical mean `ω ↦ empMean (fun t ↦ θ t ω) n`. -/
theorem measurable_empMean {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hθm : ∀ t, Measurable (θ t)) (n : ℕ) :
    Measurable (fun ω ↦ empMean (fun t ↦ θ t ω) n) := by
  rw [show (fun ω ↦ empMean (fun t ↦ θ t ω) n) =
      fun ω ↦ (n : ℝ)⁻¹ • ∑ t ∈ Finset.range n, θ t ω from funext fun ω ↦ empMean_apply _ n]
  exact (Finset.measurable_sum _ fun t _ ↦ hθm t).const_smul (n : ℝ)⁻¹

/-- Cesàro averages of a nonnegative sequence tending to `0` also tend to `0`. -/
theorem cesaro_tendsto_zero {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (hunn : ∀ t, 0 ≤ u t) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, u t) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hu ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hu (ε / 2) (by positivity)
  let K := ∑ t ∈ Finset.range N, u t
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * K / ε)
  refine ⟨max N (max M 1), fun n hn ↦ ?_⟩
  have hNn : N ≤ n := (le_max_left _ _).trans hn
  have hMn : M ≤ n := (le_max_left M 1).trans ((le_max_right _ _).trans hn)
  have hn1 : 1 ≤ n := (le_max_right M 1).trans ((le_max_right _ _).trans hn)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsplit : ∑ t ∈ Finset.range n, u t = K + ∑ t ∈ Finset.Ico N n, u t := by
    dsimp [K]
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le N) hNn,
      ← Finset.range_eq_Ico]
  have htail : ∑ t ∈ Finset.Ico N n, u t ≤ (n - N : ℕ) * (ε / 2) :=
    (Finset.sum_le_sum fun t ht ↦ by
      simpa [Real.dist_eq, abs_of_nonneg (hunn t)] using (hN t (Finset.mem_Ico.1 ht).1).le).trans_eq
      (by simp [Nat.card_Ico])
  have hK_lt : K / (n : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hn_pos]
    have hMlt : 2 * K / ε < n := lt_of_lt_of_le hM (by exact_mod_cast hMn)
    calc K = (ε / 2) * (2 * K / ε) := by field_simp [hε.ne']
      _ < (ε / 2) * n := by gcongr
  have htail_bd : (n : ℝ)⁻¹ * ∑ t ∈ Finset.Ico N n, u t ≤ ε / 2 := by
    have hsub : ((n - N : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n N
    calc (n : ℝ)⁻¹ * ∑ t ∈ Finset.Ico N n, u t
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (ε / 2)) := by
          gcongr; exact htail.trans (mul_le_mul_of_nonneg_right hsub (by positivity))
      _ = ε / 2 := by field_simp [hn_pos.ne']
  have hnn : 0 ≤ (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, u t :=
    mul_nonneg (inv_nonneg.2 hn_pos.le) (Finset.sum_nonneg fun t _ ↦ hunn t)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn, hsplit, mul_add]
  linarith [show (n : ℝ)⁻¹ * K = K / n by ring]

/-- Elementary inequality `(√u - √v)^2 ≤ |u - v|` for `u, v ≥ 0`. -/
theorem sq_sqrt_sub_sqrt_le_abs {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (Real.sqrt u - Real.sqrt v) ^ 2 ≤ |u - v| := by
  wlog huv : u ≤ v generalizing u v
  · rw [show (Real.sqrt u - Real.sqrt v) ^ 2 = (Real.sqrt v - Real.sqrt u) ^ 2 by ring,
      abs_sub_comm]
    exact this hv hu (le_of_not_ge huv)
  have h1 : u ≤ Real.sqrt u * Real.sqrt v := by
    rw [← Real.sqrt_mul hu]
    conv_lhs => rw [← Real.sqrt_sq hu]
    exact Real.sqrt_le_sqrt (by rw [sq]; exact mul_le_mul_of_nonneg_left huv hu)
  rw [sub_sq, Real.sq_sqrt hu, Real.sq_sqrt hv, abs_of_nonpos (sub_nonpos.2 huv)]
  linarith

/-- $L^1$–$L^2$ moment inequality `(E|f|)^2 ≤ E[f^2]` for bounded measurable functions. -/
theorem l1_le_sqrt_l2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f) {C : ℝ}
    (hbd : ∀ᵐ ω ∂P, |f ω| ≤ C) :
    (∫ ω, |f ω| ∂P) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂P := by
  have h1 : Integrable (fun _ : Ω ↦ (1 : ℝ) ^ 2) P := integrable_const _
  have h2 : Integrable (fun ω ↦ |f ω| ^ 2) P :=
    integrable_of_meas_bd ((continuous_abs.measurable.comp hf).pow_const 2) (C := C ^ 2) (by
      filter_upwards [hbd] with ω hω
      rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (abs_nonneg _) hω 2)
  have h12 : Integrable (fun ω ↦ (1 : ℝ) * |f ω|) P :=
    integrable_of_meas_bd (measurable_const.mul (continuous_abs.measurable.comp hf))
      (C := C) (by filter_upwards [hbd] with ω hω; simpa using hω)
  have hcs := sq_integral_mul_le h1 h2 h12
  simpa [sq_abs] using hcs

/-- Second-order Taylor expectation limit for bounded random perturbations `u n` whose scaled
second-moment matrix converges to `limMat` and whose cubic moments and tail probabilities decay
faster than `n⁻¹`. -/
theorem quadratic_taylor_expectation_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (p : ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hum : ∀ n, Measurable (u n))
    {U : ℝ} (hU : 0 ≤ U) (hubd : ∀ n : ℕ, 1 ≤ n → ∀ᵐ ω ∂P, ‖u n ω‖ ≤ U)
    (F : ℕ → Ω → ℝ) (hFm : ∀ n, Measurable (F n)) {M : ℝ} (hM : 0 ≤ M)
    (hFbd : ∀ n : ℕ, 1 ≤ n → ∀ᵐ ω ∂P, |F n ω| ≤ M)
    (limMat : Fin d → Fin d → ℝ)
    (hmat : ∀ i j : Fin d,
      Tendsto (fun n : ℕ ↦ (n : ℝ) * ∫ ω, (u n ω).ofLp i * (u n ω).ofLp j ∂P)
        atTop (𝓝 (limMat i j)))
    {δ Ctay : ℝ} (_hδ : 0 < δ) (hCtay : 0 ≤ Ctay)
    (hTay : ∀ n : ℕ, 1 ≤ n → ∀ᵐ ω ∂P, ‖u n ω‖ ≤ δ →
      |F n ω - (1 / 2 : ℝ) * ((u n ω).ofLp ⬝ᵥ (supportHessian p μ *ᵥ (u n ω).ofLp))| ≤
        Ctay * ‖u n ω‖ ^ 3)
    (hu3 : Tendsto (fun n : ℕ ↦ (n : ℝ) * ∫ ω, ‖u n ω‖ ^ 3 ∂P) atTop (𝓝 0))
    (hutail : Tendsto (fun n : ℕ ↦ (n : ℝ) * P.real {ω | δ ≤ ‖u n ω‖}) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ∫ ω, F n ω ∂P) atTop
      (𝓝 ((1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, supportHessian p μ i j * limMat i j)) := by
  let H := supportHessian p μ
  let HCLM := supportHessianCLM p μ
  let Koff : ℝ := M + (1 / 2 : ℝ) * ‖HCLM‖ * U ^ 2
  have hKoff_nn : 0 ≤ Koff := by positivity
  have hquad_tend : Tendsto (fun n : ℕ ↦
      (n : ℝ) * ∫ ω, (1 / 2 : ℝ) * ((u n ω).ofLp ⬝ᵥ (H *ᵥ (u n ω).ofLp)) ∂P)
      atTop (𝓝 ((1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, H i j * limMat i j)) := by
    have hfin_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → ℕ → ℝ) (a : ι → ℝ),
        (∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) →
        Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
      intro ι s f a hfa
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert k s hks ih =>
        simp_rw [Finset.sum_insert hks]
        exact (hfa k (Finset.mem_insert_self k s)).add
          (ih fun i hi ↦ hfa i (Finset.mem_insert_of_mem hi))
    have hsum_tend : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        H i j * ((n : ℝ) * ∫ ω, (u n ω).ofLp i * (u n ω).ofLp j ∂P))
        atTop (𝓝 ((1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, H i j * limMat i j)) :=
      (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
        (hfin_sum Finset.univ
          (fun i n ↦ ∑ j : Fin d, H i j * ((n : ℝ) * ∫ ω, (u n ω).ofLp i * (u n ω).ofLp j ∂P))
          (fun i ↦ ∑ j : Fin d, H i j * limMat i j)
          fun i _ ↦ hfin_sum Finset.univ
            (fun j n ↦ H i j * ((n : ℝ) * ∫ ω, (u n ω).ofLp i * (u n ω).ofLp j ∂P))
            (fun j ↦ H i j * limMat i j)
            fun j _ ↦ (tendsto_const_nhds (x := H i j)).mul (hmat i j))
    refine hsum_tend.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hint_ij : ∀ i j : Fin d, Integrable (fun ω ↦ (u n ω).ofLp i * (u n ω).ofLp j) P :=
      fun i j ↦ integrable_of_meas_bd ((((continuous_apply i).comp
        (PiLp.continuous_ofLp 2 _)).measurable.comp (hum n)).mul (((continuous_apply j).comp
          (PiLp.continuous_ofLp 2 _)).measurable.comp (hum n))) (C := U ^ 2) (by
        filter_upwards [hubd n hn] with ω hω
        have hi : |(u n ω).ofLp i| ≤ U := by
          simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (u n ω) i).trans hω
        have hj : |(u n ω).ofLp j| ≤ U := by
          simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (u n ω) j).trans hω
        rw [abs_mul]; exact (mul_le_mul hi hj (abs_nonneg _) hU).trans_eq (sq U).symm)
    have hsum_eq : (fun ω ↦ (u n ω).ofLp ⬝ᵥ (H *ᵥ (u n ω).ofLp)) =
        fun ω ↦ ∑ i : Fin d, ∑ j : Fin d, H i j * ((u n ω).ofLp i * (u n ω).ofLp j) :=
      funext fun ω ↦ by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [integral_const_mul, hsum_eq, integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (hint_ij i j).const_mul (H i j)]
    have hterm : ∀ i : Fin d,
        ∫ ω, ∑ j : Fin d, H i j * ((u n ω).ofLp i * (u n ω).ofLp j) ∂P =
          ∑ j : Fin d, H i j * ∫ ω, (u n ω).ofLp i * (u n ω).ofLp j ∂P := fun i ↦ by
      rw [integral_finsetSum Finset.univ fun j _ ↦ (hint_ij i j).const_mul (H i j)]
      refine Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
    rw [mul_left_comm]; congr 1
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hdiff_tend : Tendsto (fun n : ℕ ↦ (n : ℝ) * ∫ ω, F n ω ∂P -
      (n : ℝ) * ∫ ω, (1 / 2 : ℝ) * ((u n ω).ofLp ⬝ᵥ (H *ᵥ (u n ω).ofLp)) ∂P) atTop (𝓝 0) := by
    have hup : Tendsto (fun n : ℕ ↦ Ctay * ((n : ℝ) * ∫ ω, ‖u n ω‖ ^ 3 ∂P) +
        Koff * ((n : ℝ) * P.real {ω | δ ≤ ‖u n ω‖})) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := Ctay)).mul hu3).add
        ((tendsto_const_nhds (x := Koff)).mul hutail)
    refine tendsto_zero_iff_norm_tendsto_zero.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hup (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hF_int : Integrable (F n) P := integrable_of_meas_bd (hFm n) (C := M) (hFbd n hn)
    have hqf_meas : Measurable (fun ω ↦ (1 / 2 : ℝ) * ((u n ω).ofLp ⬝ᵥ (H *ᵥ (u n ω).ofLp))) := by
      have heq : (fun ω ↦ (1 / 2 : ℝ) * ((u n ω).ofLp ⬝ᵥ (H *ᵥ (u n ω).ofLp))) =
          fun ω ↦ (1 / 2 : ℝ) * ⟪u n ω, HCLM (u n ω)⟫_ℝ := funext fun ω ↦ by
        simp [HCLM, H, supportHessianCLM_apply, PiLp.inner_apply, dotProduct, mul_comm]
      rw [heq]
      exact ((((continuous_inner (𝕜 := ℝ)).comp
        (continuous_id.prodMk HCLM.continuous)).measurable).comp (hum n)).const_mul (1 / 2)
    have hqf_bd : ∀ ω, ‖u n ω‖ ≤ U →
        |(1 / 2 : ℝ) * ((u n ω).ofLp ⬝ᵥ (H *ᵥ (u n ω).ofLp))| ≤
          (1 / 2 : ℝ) * ‖HCLM‖ * U ^ 2 := fun ω hω ↦ by
      have heq : (u n ω).ofLp ⬝ᵥ (H *ᵥ (u n ω).ofLp) = ⟪u n ω, HCLM (u n ω)⟫_ℝ := by
        simp [HCLM, H, supportHessianCLM_apply, PiLp.inner_apply, dotProduct, mul_comm]
      rw [heq, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
      have h1 : |⟪u n ω, HCLM (u n ω)⟫_ℝ| ≤ ‖u n ω‖ * (‖HCLM‖ * ‖u n ω‖) :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (HCLM.le_opNorm _) (norm_nonneg _))
      have h2 : ‖u n ω‖ * (‖HCLM‖ * ‖u n ω‖) ≤ ‖HCLM‖ * U ^ 2 := by
        have hsq : ‖u n ω‖ ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hω 2
        nlinarith [norm_nonneg HCLM]
      nlinarith
    have hqf_int : Integrable (fun ω ↦ (1 / 2 : ℝ) * ((u n ω).ofLp ⬝ᵥ (H *ᵥ (u n ω).ofLp))) P :=
      integrable_of_meas_bd hqf_meas (C := (1 / 2 : ℝ) * ‖HCLM‖ * U ^ 2)
        (by filter_upwards [hubd n hn] with ω hω; exact hqf_bd ω hω)
    have hint3 : Integrable (fun ω ↦ ‖u n ω‖ ^ 3) P :=
      integrable_of_meas_bd ((hum n).norm.pow_const 3) (C := U ^ 3) (by
        filter_upwards [hubd n hn] with ω hω
        rw [abs_of_nonneg (pow_nonneg (norm_nonneg _) 3)]
        exact pow_le_pow_left₀ (norm_nonneg _) hω 3)
    have hset_m : MeasurableSet {ω | δ ≤ ‖u n ω‖} := measurableSet_le measurable_const (hum n).norm
    have hind_int : Integrable (fun ω ↦ ({ω | δ ≤ ‖u n ω‖} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) ω)
        P := (integrable_const 1).indicator hset_m
    have hpt_bd : ∀ᵐ ω ∂P, |F n ω - (1 / 2 : ℝ) * ((u n ω).ofLp ⬝ᵥ (H *ᵥ (u n ω).ofLp))| ≤
        Ctay * ‖u n ω‖ ^ 3 +
          Koff * ({ω | δ ≤ ‖u n ω‖} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) ω := by
      filter_upwards [hFbd n hn, hubd n hn, hTay n hn] with ω _ hUω hTω
      by_cases hδ_mem : ‖u n ω‖ ≤ δ
      · have hnn : 0 ≤ Koff * ({ω | δ ≤ ‖u n ω‖} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) ω :=
          mul_nonneg hKoff_nn (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        linarith [hTω hδ_mem]
      · push Not at hδ_mem
        have hq := hqf_bd ω hUω
        rw [Set.indicator_of_mem hδ_mem.le, mul_one]
        have h3_nn : 0 ≤ Ctay * ‖u n ω‖ ^ 3 := mul_nonneg hCtay (pow_nonneg (norm_nonneg _) 3)
        have hKoff_eq : Koff = M + (1 / 2 : ℝ) * ‖HCLM‖ * U ^ 2 := rfl
        exact (abs_sub _ _).trans (by linarith)
    rw [← mul_sub, ← integral_sub hF_int hqf_int, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hn_pos.le]
    have habs_le := abs_integral_le_integral_abs.trans
      (integral_mono_ae (hF_int.sub hqf_int).abs ((hint3.const_mul Ctay).add
        (hind_int.const_mul Koff)) hpt_bd)
    change |∫ ω, (F n ω - (1 / 2 : ℝ) * ((u n ω).ofLp ⬝ᵥ (H *ᵥ (u n ω).ofLp))) ∂P| ≤
      ∫ ω, (Ctay * ‖u n ω‖ ^ 3 +
        Koff * ({ω | δ ≤ ‖u n ω‖} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) ω) ∂P at habs_le
    rw [integral_add (hint3.const_mul Ctay) (hind_int.const_mul Koff), integral_const_mul,
      integral_const_mul, integral_indicator hset_m, setIntegral_const, smul_eq_mul, mul_one]
      at habs_le
    exact (mul_le_mul_of_nonneg_left habs_le hn_pos.le).trans_eq (by ring)
  simpa using hdiff_tend.add hquad_tend

/-- Population excess loss limit for FTL:
`n * E[h(μ) + ⟪μ, ftlSeq p θ n⟫] → (1 / 2) * trace(∇²h(μ) Σ)` as `n → ∞`. -/
theorem ftl_local_excess_loss {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hθm : ∀ t, Measurable (θ t))
    (hθind : ProbabilityTheory.iIndepFun θ P)
    (hθid : ∀ t, ProbabilityTheory.IdentDistrib (θ t) (θ 0) P P)
    (hθb : ∀ t, ∀ᵐ ω ∂P, supportFun p (θ t ω) ≤ 1)
    (hμ : (∫ ω, θ 0 ω ∂P) ≠ 0)
    (hp2 : p = 2 ∨ ∀ i : Fin d, (∫ ω, θ 0 ω ∂P).ofLp i ≠ 0) :
    let μ := ∫ ω, θ 0 ω ∂P
    let cov := stochasticCovMatrix P (θ 0) μ
    Tendsto (fun n : ℕ ↦
      (n : ℝ) * ∫ ω, (supportFun p μ + ⟪μ, ftlSeq p (fun t ↦ θ t ω) n⟫_ℝ) ∂P)
      atTop (𝓝 ((1 / 2 : ℝ) * Matrix.trace (supportHessian p μ * cov))) := by
  intro μ cov
  have hp1 : 1 < p := by linarith
  have hθ_all : ∀ᵐ ω ∂P, ∀ t, supportFun p (θ t ω) ≤ 1 := ae_all_iff.2 hθb
  have hμ_bd : ‖μ‖ ≤ 1 := (norm_integral_le_integral_norm _).trans ((integral_mono_ae
    (integrable_theta hp hθm hθb 0).norm (integrable_const 1) (by
      filter_upwards [hθb 0] with ω hω
      exact (norm_le_supportFun hp _).trans hω)).trans_eq (by simp))
  obtain ⟨hcov, _, _, hl3, htail⟩ := empMean_moment_bounds P hp θ hθm hθind hθid hθb
  obtain ⟨δ, hδ_pos, Ctay, hCtay0, hTaylor⟩ := supportBregman_taylor_locallyUniform hp hμ hp2
  let e : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun n ω ↦ empMean (fun t ↦ θ t ω) n - μ
  let F : ℕ → Ω → ℝ := fun n ω ↦ supportFun p μ + ⟪μ, ftlSeq p (fun t ↦ θ t ω) n⟫_ℝ
  have he_m : ∀ n, Measurable (e n) := fun n ↦ (measurable_empMean hθm n).sub measurable_const
  have he_bd : ∀ n : ℕ, 1 ≤ n → ∀ᵐ ω ∂P, ‖e n ω‖ ≤ 2 := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := by positivity
    filter_upwards [hθ_all] with ω hω
    have hmean1 : ‖empMean (fun t ↦ θ t ω) n‖ ≤ 1 := by
      rw [empMean_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn_pos.le)]
      have hsum : ‖∑ t ∈ Finset.range n, θ t ω‖ ≤ (n : ℝ) :=
        (norm_sum_le _ _).trans ((Finset.sum_le_sum fun t _ ↦
          (norm_le_supportFun hp _).trans (hω t)).trans_eq (by simp))
      exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hn_pos.le)).trans_eq
        (inv_mul_cancel₀ hn_pos.ne')
    exact (norm_sub_le _ _).trans (by linarith)
  have hFm : ∀ n, Measurable (F n) := fun n ↦ measurable_const.add
    ((innerSL ℝ μ).continuous.measurable.comp
      (causal_meas_of hθm (ftlSeq_isMeasurableCausalLP hp1) n))
  have hFbd : ∀ n : ℕ, 1 ≤ n → ∀ᵐ ω ∂P, |F n ω| ≤ 2 * supportFun p μ := fun n _ ↦
    Eventually.of_forall fun ω ↦ by
      have h_abs : |⟪μ, ftlSeq p (fun t ↦ θ t ω) n⟫_ℝ| ≤ supportFun p μ := by
        rw [real_inner_comm]
        exact (abs_inner_le_primalNorm_mul_supportFun hp1 _ _).trans
          (mul_le_of_le_one_left (supportFun_nonneg p _)
            (mem_lpBall_iff.1 (by rw [ftlSeq_apply]; exact ftlSelect_mem_lpBall hp1 _)))
      dsimp [F]; rw [abs_of_nonneg (by linarith [(abs_le.1 h_abs).1])]
      linarith [(abs_le.1 h_abs).2]
  have hmat : ∀ i j : Fin d,
      Tendsto (fun n : ℕ ↦ (n : ℝ) * ∫ ω, (e n ω).ofLp i * (e n ω).ofLp j ∂P)
        atTop (𝓝 (cov i j)) := fun i j ↦
    (tendsto_const_nhds (x := cov i j)).congr' (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := by positivity
      rw [hcov n hn i j]; dsimp [cov, μ]; field_simp [hn_pos.ne'])
  have hTay : ∀ n : ℕ, 1 ≤ n → ∀ᵐ ω ∂P, ‖e n ω‖ ≤ δ →
      |F n ω - (1 / 2 : ℝ) * ((e n ω).ofLp ⬝ᵥ (supportHessian p μ *ᵥ (e n ω).ofLp))| ≤
        Ctay * ‖e n ω‖ ^ 3 := fun n hn ↦ Eventually.of_forall fun ω hδ_mem ↦ by
    have hn_pos : (0 : ℝ) < n := by positivity
    have hμe : μ + e n ω = empMean (fun t ↦ θ t ω) n := by simp [e]
    have hF_eq : F n ω = supportBregman p μ (μ + e n ω) := by
      have hftl : ftlSeq p (fun t ↦ θ t ω) n = -ftlSelect p (empMean (fun t ↦ θ t ω) n) := by
        rw [ftlSeq_apply, negCumLoss_apply, show - ∑ t ∈ Finset.range n, θ t ω =
            -((n : ℝ) • empMean (fun t ↦ θ t ω) n) by
          rw [empMean_apply, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul],
          ftlSelect_neg, ftlSelect_smul_pos hp1 hn_pos]
      rw [hμe]; dsimp [F]
      rw [hftl, supportBregman_apply, inner_neg_right, real_inner_comm μ]; ring
    rw [hF_eq]; exact (hTaylor μ (Metric.mem_closedBall_self hδ_pos.le) (e n ω) hδ_mem).2
  obtain ⟨h3_tend, htail_tend⟩ := empMean_cubic_and_tail_tendsto e hl3 htail hδ_pos
  have hlim := quadratic_taylor_expectation_limit p μ e he_m zero_le_two he_bd F hFm
    (mul_nonneg zero_le_two (supportFun_nonneg p μ)) hFbd cov hmat hδ_pos hCtay0 hTay
    h3_tend htail_tend
  dsimp only [cov, μ] at hlim
  simp_rw [stochasticCovMatrix_apply] at hlim
  rwa [← trace_supportHessian_mul_stochasticCovMatrix P p (θ 0) μ] at hlim

/-- Any ambient dimension containing a nonzero vector satisfies `1 ≤ d`. -/
private lemma hd_ge_one_of_ne_zero {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    1 ≤ d :=
  Nat.pos_of_ne_zero fun h0 ↦ hv (by subst h0; ext i; exact i.elim0)

/-- Harmonic summation limit: if `n * u n → L`, then `(∑ t < T, u t) / log T → L`. -/
theorem harmonic_avg_tendsto_of_mul_tendsto (u : ℕ → ℝ) (L : ℝ)
    (hu : Tendsto (fun n : ℕ ↦ (n : ℝ) * u n) atTop (𝓝 L)) :
    Tendsto (fun T : ℕ ↦ (∑ t ∈ Finset.range T, u t) / Real.log T) atTop (𝓝 L) := by
  let err : ℕ → ℝ := fun n ↦ (n : ℝ) * u n - L
  have herr : Tendsto err atTop (𝓝 0) := by
    simpa [err] using hu.sub (tendsto_const_nhds (x := L))
  have hlog_tend : Tendsto (fun T : ℕ ↦ Real.log (T : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_inv : Tendsto (fun T : ℕ ↦ (Real.log (T : ℝ))⁻¹) atTop (𝓝 0) :=
    hlog_tend.inv_tendsto_atTop
  have hharm : Tendsto (fun T : ℕ ↦ genHarmonicSum 2 T / Real.log T) atTop (𝓝 1) := by
    have hupp : Tendsto (fun T : ℕ ↦ (1 : ℝ) + (Real.log (T : ℝ))⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hlog_inv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupp ?_ ?_ <;>
      filter_upwards [eventually_ge_atTop 2] with T hT
    · have hT_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast hT)
      have hb := (genHarmonicSum_bounds zero_le_two le_rfl (by omega : 1 ≤ T)).2 rfl
      exact (one_le_div hT_pos).2 hb.1
    · have hT_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast hT)
      have hb := (genHarmonicSum_bounds zero_le_two le_rfl (by omega : 1 ≤ T)).2 rfl
      have hdiv := div_le_div_of_nonneg_right hb.2 hT_pos.le
      rwa [add_div, div_self hT_pos.ne', one_div] at hdiv
  have herr_div : Tendsto (fun T : ℕ ↦
      (∑ t ∈ Finset.Ico 1 T, err t / (t : ℝ)) / Real.log T) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at herr ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := herr (ε / 2) (by positivity)
    let N' := max N 1
    let K := ∑ t ∈ Finset.Ico 1 N', |err t| / (t : ℝ)
    obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1
      (hlog_tend.eventually_gt_atTop (max (4 * K / ε) 2))
    refine ⟨max (max N' 2) T₀, fun T hT ↦ ?_⟩
    have hN'1 : 1 ≤ N' := le_max_right _ _
    have hN'T : N' ≤ T := (le_max_left N' 2).trans ((le_max_left _ _).trans hT)
    have hT2 : 2 ≤ T := (le_max_right N' 2).trans ((le_max_left _ _).trans hT)
    have hlog_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast hT2)
    have hM := hT₀ T ((le_max_right _ _).trans hT)
    have hM1 : 4 * K / ε < Real.log (T : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM
    have hM2 : 2 < Real.log (T : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM
    have hsplit : |∑ t ∈ Finset.Ico 1 T, err t / (t : ℝ)| ≤
        K + ∑ t ∈ Finset.Ico N' T, |err t| * (t : ℝ)⁻¹ := by
      rw [← Finset.sum_Ico_consecutive _ hN'1 hN'T]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t ht ↦ ?_)
        have ht_pos : (0 : ℝ) < t := by have := (Finset.mem_Ico.1 ht).1; positivity
        rw [abs_div, abs_of_pos ht_pos]
      · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t ht ↦ ?_)
        have ht_pos : (0 : ℝ) < t := by
          have := hN'1.trans (Finset.mem_Ico.1 ht).1; positivity
        rw [div_eq_mul_inv, abs_mul, abs_of_pos (inv_pos.2 ht_pos)]
    have htail : ∑ t ∈ Finset.Ico N' T, |err t| * (t : ℝ)⁻¹ ≤
        (ε / 2) * (Real.log (T : ℝ) + 1) := by
      have h1 : ∀ t ∈ Finset.Ico N' T, |err t| * (t : ℝ)⁻¹ ≤ (ε / 2) * (t : ℝ)⁻¹ := fun t ht ↦ by
        have htN : N ≤ t := (le_max_left N 1).trans (Finset.mem_Ico.1 ht).1
        have he_le : |err t| ≤ ε / 2 := by simpa [Real.dist_eq] using (hN t htN).le
        exact mul_le_mul_of_nonneg_right he_le (inv_nonneg.2 (Nat.cast_nonneg t))
      have hsub : ∑ t ∈ Finset.Ico N' T, (t : ℝ)⁻¹ ≤ genHarmonicSum 2 T := by
        have hs : ∑ t ∈ Finset.Ico N' T, (t : ℝ)⁻¹ ≤ ∑ t ∈ Finset.Ico 1 T, (t : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hN'1 le_rfl)
            fun _ _ _ ↦ inv_nonneg.2 (Nat.cast_nonneg _)
        refine hs.trans_eq ?_
        rw [genHarmonicSum_apply]
        exact Finset.sum_congr rfl fun t _ ↦ by
          rw [show (-(2 / 2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
      have hb := (genHarmonicSum_bounds zero_le_two le_rfl (by omega : 1 ≤ T)).2 rfl
      calc ∑ t ∈ Finset.Ico N' T, |err t| * (t : ℝ)⁻¹
          ≤ ∑ t ∈ Finset.Ico N' T, (ε / 2) * (t : ℝ)⁻¹ := Finset.sum_le_sum h1
        _ = (ε / 2) * ∑ t ∈ Finset.Ico N' T, (t : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
        _ ≤ (ε / 2) * (Real.log (T : ℝ) + 1) := by gcongr; exact hsub.trans hb.2
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hlog_pos, div_lt_iff₀ hlog_pos]
    have hK_lt : K < (ε / 4) * Real.log (T : ℝ) := by
      have := mul_lt_mul_of_pos_left hM1 (by positivity : 0 < ε / 4)
      rwa [show (ε / 4) * (4 * K / ε) = K by field_simp [hε.ne']] at this
    have h2_lt : ε / 2 < (ε / 4) * Real.log (T : ℝ) := by nlinarith
    have hrest : K + (ε / 2) * (Real.log (T : ℝ) + 1) < ε * Real.log (T : ℝ) := by linarith
    exact hsplit.trans_lt ((add_le_add le_rfl htail).trans_lt hrest)
  have hu0_div : Tendsto (fun T : ℕ ↦ u 0 / Real.log T) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := u 0)).mul hlog_inv
  have hcomb := (hu0_div.add ((tendsto_const_nhds (x := L)).mul hharm)).add herr_div
  rw [zero_add, mul_one, add_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with T hT
  have hsplit : ∑ t ∈ Finset.range T, u t = u 0 + ∑ t ∈ Finset.Ico 1 T, u t := by
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) (by omega : 1 ≤ T),
      Nat.Ico_succ_singleton, Finset.sum_singleton]
  have hIco : ∑ t ∈ Finset.Ico 1 T, u t =
      L * genHarmonicSum 2 T + ∑ t ∈ Finset.Ico 1 T, err t / (t : ℝ) := by
    rw [genHarmonicSum_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht0 : (t : ℝ) ≠ 0 := by have := (Finset.mem_Ico.1 ht).1; positivity
    rw [show (-(2 / 2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
    dsimp [err]; field_simp [ht0]; ring
  rw [hsplit, hIco]; ring

/-- Local logarithmic regret limit for FTL (`prop:local-stochastic`):
`E[Reg_T^{FTL}] / log T → (1 / 2) * trace(∇²h(μ) Σ)` as `T → ∞`. -/
theorem ftl_local_regret_limit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hθm : ∀ t, Measurable (θ t))
    (hθind : ProbabilityTheory.iIndepFun θ P)
    (hθid : ∀ t, ProbabilityTheory.IdentDistrib (θ t) (θ 0) P P)
    (hθb : ∀ t, ∀ᵐ ω ∂P, supportFun p (θ t ω) ≤ 1)
    (hμ : (∫ ω, θ 0 ω ∂P) ≠ 0)
    (hp2 : p = 2 ∨ ∀ i : Fin d, (∫ ω, θ 0 ω ∂P).ofLp i ≠ 0) :
    let μ := ∫ ω, θ 0 ω ∂P
    let cov := stochasticCovMatrix P (θ 0) μ
    Tendsto (fun T : ℕ ↦
      (∫ ω, regret p (fun t ↦ ftlSeq p (fun s ↦ θ s ω) t) (fun s ↦ θ s ω) T ∂P) /
        Real.log T)
      atTop (𝓝 ((1 / 2 : ℝ) * Matrix.trace (supportHessian p μ * cov))) := by
  intro μ cov
  have hp1 : 1 < p := by linarith
  have hpop := harmonic_avg_tendsto_of_mul_tendsto
    (fun n ↦ ∫ ω, (supportFun p μ + ⟪μ, ftlSeq p (fun t ↦ θ t ω) n⟫_ℝ) ∂P)
    ((1 / 2 : ℝ) * Matrix.trace (supportHessian p μ * cov))
    (ftl_local_excess_loss P hp θ hθm hθind hθid hθb hμ hp2)
  have hhind := hindsight_correction_limit P hp θ hθm hθind hθid hθb hμ hp2
  have hlog_inv : Tendsto (fun T : ℕ ↦ (Real.log (T : ℝ))⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hhind_div : Tendsto (fun T : ℕ ↦
      ((∫ ω, supportFun p (∑ t ∈ Finset.range T, θ t ω) ∂P) - (T : ℝ) * supportFun p μ) /
        Real.log T) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hhind.mul hlog_inv
  have hsum := hpop.add hhind_div
  rw [add_zero] at hsum
  refine hsum.congr fun T ↦ ?_
  have hdec := stochastic_hindsight_decomposition P hp θ hθm hθind hθid hθb
    (fun t θ' ↦ ftlSeq p θ' t) (ftlSeq_isMeasurableCausalLP hp1) T
  dsimp only at hdec
  rw [hdec, add_sub_assoc, add_div]

end PopulationExcessLossAndShift

end Papers.arxiv_2610_36097
