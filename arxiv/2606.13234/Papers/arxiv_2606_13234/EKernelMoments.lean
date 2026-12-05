module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sharma, "Switching Hamiltonian Monte
   Carlo for sampling from mixture distributions", arXiv:2606.13234 (v1),
   https://arxiv.org/abs/2606.13234v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2606_13234.Defs
public import Papers.arxiv_2606_13234.Integrators
public import Papers.arxiv_2606_13234.OrderStats
public import Papers.arxiv_2606_13234.RegularityClasses
public import Papers.arxiv_2606_13234.SplittingSchemes

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Polynomial Moment Bounds and One-Step Expansions for the `E`-Kernel

Polynomial-growth integrability, moment bounds, semigroup composition, Poisson tail estimates, and
first- and second-order one-step error bounds for the exact velocity-position jump kernel
`eKernelPhase` and `eKernel` in A. Sharma, *Switching Hamiltonian Monte Carlo for sampling from
mixture distributions* (`arXiv:2606.13234v1`).

## Main declarations

* `Papers.arxiv_2606_13234.eJumpNoiseMeasure_eq`, `norm_eJumpStep_le`,
  `integrable_norm_pow_eJumpNoise`: noise marginal and polynomial growth of `eJumpStep`.
* `Papers.arxiv_2606_13234.integrable_eJumpCondKernel_of_poly`,
  `integral_norm_eJumpCondKernel_of_poly_le`, `integrable_eCountCondKernel_of_poly`,
  `integral_norm_eCountCondKernel_of_poly_le`: conditional jump-count integrability and bounds.
* `Papers.arxiv_2606_13234.integrable_eKernelPhase_of_poly`, `integrable_eKernel_of_poly`,
  `markovStepOp_eKernel_comp_of_poly`, `integral_one_add_norm_pow_eKernelPhase_le`: full
  `E`-kernel polynomial integrability, uniform moment bounds, and semigroup composition.
* `Papers.arxiv_2606_13234.abs_exp_neg_sub_one_le`, `abs_exp_neg_sub_one_sub_le`,
  `norm_sub_le_of_norm_fderiv_poly`, `eCountCondKernel_zero_apply`,
  `eCountCondKernel_poly_summable`, `eCountCondKernel_tail_bound`: Poisson remainder and MVT
  helpers.
* `Papers.arxiv_2606_13234.abs_eKernelPhase_sub_id_le`, `abs_eKernelPhase_sub_opE_le`:
  first-order `O(δ)` and second-order `O(δ²)` one-step bounds for `eKernelPhase`.

## Source correspondence

`main.tex` (`arXiv:2606.13234v1`):
* Section 5 (lines 1212–1265): polynomial moment integrability and substep expansion estimates for
  the exact `E`-step semigroup `P^E_s`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped Topology ENNReal NNReal BigOperators

namespace Papers.arxiv_2606_13234

/-! ### 1. Polynomial Moments for `eJumpStep`, `eCountCondKernel`, and `eKernel` -/

section EKernelMoments

variable {d m : ℕ}

/-- Definitional unfolding of `eJumpNoiseMeasure` as an i.i.d. product of `stdGaussian`. -/
theorem eJumpNoiseMeasure_eq (d n : ℕ) :
    eJumpNoiseMeasure d n = Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d)) :=
  rfl

private lemma map_eval_eJumpNoiseMeasure (d n : ℕ) (j : Fin n) :
    (eJumpNoiseMeasure d n).map (fun Z : Fin n → EuclideanSpace ℝ (Fin d) ↦ Z j) =
      stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  rw [eJumpNoiseMeasure_eq, Measure.pi_map_eval]; simp

private lemma measurable_eJumpStep_noise (φ t : ℝ) {n : ℕ} (τ : Fin n → ℝ)
    (p : PhaseSpace d) :
    Measurable (fun Z : Fin n → EuclideanSpace ℝ (Fin d) ↦ eJumpStep φ t τ p Z) :=
  (measurable_eJumpStep (d := d) φ t n).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))

/-- Polynomial norm bound on `1 + ‖eJumpStep φ t τ p Z‖` in terms of `t`, `‖p‖`, and the sum of
Gaussian jump norms `‖Z j‖`. -/
theorem norm_eJumpStep_le {φ t : ℝ} (ht : 0 ≤ t) {n : ℕ} {τ : Fin n → ℝ}
    (hτ_mem : ∀ j, τ j ∈ Icc 0 t) (hτ_mono : Monotone τ) (p : PhaseSpace d)
    (Z : Fin n → EuclideanSpace ℝ (Fin d)) :
    1 + ‖eJumpStep φ t τ p Z‖ ≤ (1 + t) * (1 + ‖p‖) * (1 + ∑ j : Fin n, ‖Z j‖) := by
  have hA : |coeffA φ t τ| ≤ t := abs_coeffA_le ht hτ_mem hτ_mono
  have ha (j : Fin n) : |aCoeff φ t τ (j.1 + 1)| ≤ t := abs_aCoeff_le ht hτ_mem hτ_mono (j.1 + 1)
  have hB : |coeffB φ n| ≤ 1 := by
    rw [coeffB_def, abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one φ)
  have hfst : ‖(eJumpStep φ t τ p Z).1‖ ≤ ‖p‖ + t * ‖p‖ + t * ∑ j : Fin n, ‖Z j‖ := by
    rw [eJumpStep_def]
    refine (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (norm_fst_le_phase p) ?_)) ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hA (norm_snd_le_phase p) (norm_nonneg _) ht
    · rw [norm_smul, Real.norm_eq_abs]
      refine (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one φ)).trans ?_
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (ha j) (norm_nonneg _)
  have hsnd : ‖(eJumpStep φ t τ p Z).2‖ ≤ ‖p‖ + ∑ j : Fin n, ‖Z j‖ := by
    rw [eJumpStep_def]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) hB).trans (norm_snd_le_phase p)
    · rw [norm_smul, Real.norm_eq_abs]
      refine (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one φ)).trans ?_
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_pow]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one φ))
  have hsum0 : 0 ≤ ∑ j : Fin n, ‖Z j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hnorm : ‖eJumpStep φ t τ p Z‖ ≤ (1 + t) * (‖p‖ + ∑ j : Fin n, ‖Z j‖) := by
    rw [norm_phase_eq_max]
    refine max_le (hfst.trans ?_) ?_
    · have h1 : 0 ≤ t * ∑ j : Fin n, ‖Z j‖ := mul_nonneg ht hsum0
      linarith
    · have h2 : 0 ≤ t * (‖p‖ + ∑ j : Fin n, ‖Z j‖) :=
        mul_nonneg ht (add_nonneg (norm_nonneg p) hsum0)
      linarith
  have hprod : 0 ≤ (1 + t) * (‖p‖ * ∑ j : Fin n, ‖Z j‖) := by positivity
  calc 1 + ‖eJumpStep φ t τ p Z‖
      ≤ 1 + (1 + t) * (‖p‖ + ∑ j : Fin n, ‖Z j‖) := by linarith
    _ ≤ 1 + (1 + t) * (‖p‖ + ∑ j : Fin n, ‖Z j‖) + t +
          (1 + t) * (‖p‖ * ∑ j : Fin n, ‖Z j‖) := by linarith
    _ = (1 + t) * (1 + ‖p‖) * (1 + ∑ j : Fin n, ‖Z j‖) := by ring

/-- Coordinate moments `‖Z j‖ ^ deg` are integrable under `eJumpNoiseMeasure d n`. -/
theorem integrable_norm_pow_eJumpNoise (d n deg : ℕ) (j : Fin n) :
    Integrable (fun Z : Fin n → EuclideanSpace ℝ (Fin d) ↦ ‖Z j‖ ^ deg)
      (eJumpNoiseMeasure d n) := by
  have hstd : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ deg)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    rcases eq_or_ne deg 0 with rfl | hdeg0
    · simp
    · exact ((IsGaussian.memLp_id (μ := stdGaussian (EuclideanSpace ℝ (Fin d))) deg
        (by simp)).norm.integrable_norm_pow (mod_cast hdeg0)).congr
        (ae_of_all _ fun x ↦ by simp)
  rw [← map_eval_eJumpNoiseMeasure d n j] at hstd
  exact (integrable_map_measure hstd.aestronglyMeasurable
    (measurable_pi_apply j).aemeasurable).mp hstd

private lemma integral_norm_pow_eJumpNoise (d n deg : ℕ) (j : Fin n) :
    ∫ Z : Fin n → EuclideanSpace ℝ (Fin d), ‖Z j‖ ^ deg ∂eJumpNoiseMeasure d n =
      ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ deg ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  rw [← map_eval_eJumpNoiseMeasure d n j,
    integral_map (measurable_pi_apply j).aemeasurable (by fun_prop)]

private lemma integrable_eJump_poly_dom (d n deg : ℕ) (t C : ℝ) (p : PhaseSpace d) :
    Integrable (fun Z : Fin n → EuclideanSpace ℝ (Fin d) ↦
      |C| * ((1 + t) * (1 + ‖p‖)) ^ deg * (2 : ℝ) ^ deg *
        (1 + (n : ℝ) ^ deg * ∑ j : Fin n, ‖Z j‖ ^ deg)) (eJumpNoiseMeasure d n) :=
  ((integrable_const _).add ((integrable_finsetSum Finset.univ fun j _ ↦
    integrable_norm_pow_eJumpNoise d n deg j).const_mul _)).const_mul _

private lemma abs_eJump_poly_dom_le {φ t : ℝ} (ht : 0 ≤ t) {n : ℕ} {τ : Fin n → ℝ}
    (hτ_mem : ∀ j, τ j ∈ Icc 0 t) (hτ_mono : Monotone τ) (p : PhaseSpace d)
    {G : PhaseSpace d → ℝ} {C : ℝ} {deg : ℕ}
    (hG : ∀ q : PhaseSpace d, |G q| ≤ C * (1 + ‖q‖) ^ deg)
    (Z : Fin n → EuclideanSpace ℝ (Fin d)) :
    |G (eJumpStep φ t τ p Z)| ≤
      |C| * ((1 + t) * (1 + ‖p‖)) ^ deg * (2 : ℝ) ^ deg *
        (1 + (n : ℝ) ^ deg * ∑ j : Fin n, ‖Z j‖ ^ deg) := by
  have h1 : (1 + ‖eJumpStep φ t τ p Z‖) ^ deg ≤
      ((1 + t) * (1 + ‖p‖)) ^ deg * (1 + ∑ j : Fin n, ‖Z j‖) ^ deg := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (norm_eJumpStep_le ht hτ_mem hτ_mono p Z) deg
  have h2 : (1 + ∑ j : Fin n, ‖Z j‖) ^ deg ≤
      (2 : ℝ) ^ deg * (1 + (n : ℝ) ^ deg * ∑ j : Fin n, ‖Z j‖ ^ deg) := by
    by_cases hn : n = 0
    · subst hn; simpa using one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    · refine (add_pow_le_two_pow deg zero_le_one
        (Finset.sum_nonneg fun j _ ↦ norm_nonneg (Z j))).trans ?_
      rw [one_pow]
      exact mul_le_mul_of_nonneg_left (add_le_add_right
        (fin_sum_nonneg_pow_le (Nat.pos_of_ne_zero hn) deg
          (fun j ↦ ‖Z j‖) fun j ↦ norm_nonneg _) 1) (by positivity)
  calc |G (eJumpStep φ t τ p Z)| ≤ C * (1 + ‖eJumpStep φ t τ p Z‖) ^ deg := hG _
    _ ≤ |C| * (1 + ‖eJumpStep φ t τ p Z‖) ^ deg :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ ≤ |C| * (((1 + t) * (1 + ‖p‖)) ^ deg * (2 : ℝ) ^ deg *
          (1 + (n : ℝ) ^ deg * ∑ j : Fin n, ‖Z j‖ ^ deg)) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) (abs_nonneg C)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-- Measurable polynomial-growth functions are integrable under `eJumpCondKernel φ t τ p`. -/
theorem integrable_eJumpCondKernel_of_poly {φ t : ℝ} (ht : 0 ≤ t) {n : ℕ}
    {τ : Fin n → ℝ} (hτ_mem : ∀ j, τ j ∈ Icc 0 t) (hτ_mono : Monotone τ)
    (p : PhaseSpace d) {G : PhaseSpace d → ℝ} (hGm : Measurable G)
    {C : ℝ} {deg : ℕ} (hG : ∀ q : PhaseSpace d, |G q| ≤ C * (1 + ‖q‖) ^ deg) :
    Integrable G (eJumpCondKernel (d := d) φ t τ p) := by
  let F : (Fin n → EuclideanSpace ℝ (Fin d)) → PhaseSpace d := fun Z ↦ eJumpStep φ t τ p Z
  have hF : Measurable F := measurable_eJumpStep_noise φ t τ p
  rw [eJumpCondKernel_apply, integrable_map_measure hGm.aestronglyMeasurable hF.aemeasurable]
  refine (integrable_eJump_poly_dom d n deg t C p).mono (hGm.comp hF).aestronglyMeasurable
    (ae_of_all _ fun Z ↦ ?_)
  change ‖G (F Z)‖ ≤ _
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact abs_eJump_poly_dom_le ht hτ_mem hτ_mono p hG Z

/-- Quantitative `L¹` bound under `eJumpCondKernel φ t τ p` for polynomial-growth functions. -/
theorem integral_norm_eJumpCondKernel_of_poly_le {φ t : ℝ} (ht : 0 ≤ t) {n : ℕ}
    {τ : Fin n → ℝ} (hτ_mem : ∀ j, τ j ∈ Icc 0 t) (hτ_mono : Monotone τ)
    (p : PhaseSpace d) {G : PhaseSpace d → ℝ} (hGm : Measurable G)
    {C : ℝ} {deg : ℕ} (hG : ∀ q : PhaseSpace d, |G q| ≤ C * (1 + ‖q‖) ^ deg) :
    ∫ q, ‖G q‖ ∂eJumpCondKernel (d := d) φ t τ p ≤
      |C| * (2 * (1 + t)) ^ deg * (1 + ‖p‖) ^ deg * (1 + (n : ℝ) ^ (deg + 1) *
        ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ deg ∂stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let F : (Fin n → EuclideanSpace ℝ (Fin d)) → PhaseSpace d := fun Z ↦ eJumpStep φ t τ p Z
  have hF : Measurable F := measurable_eJumpStep_noise φ t τ p
  rw [eJumpCondKernel_apply, integral_map hF.aemeasurable hGm.norm.aestronglyMeasurable]
  calc ∫ Z, ‖G (F Z)‖ ∂eJumpNoiseMeasure d n
      ≤ ∫ Z, |C| * ((1 + t) * (1 + ‖p‖)) ^ deg * (2 : ℝ) ^ deg *
          (1 + (n : ℝ) ^ deg * ∑ j : Fin n, ‖Z j‖ ^ deg) ∂eJumpNoiseMeasure d n :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          (integrable_eJump_poly_dom d n deg t C p) (ae_of_all _ fun Z ↦ by
            change ‖G (F Z)‖ ≤ _; rw [Real.norm_eq_abs]
            exact abs_eJump_poly_dom_le ht hτ_mem hτ_mono p hG Z)
    _ = _ := by
        rw [integral_const_mul, integral_add (integrable_const _)
          ((integrable_finsetSum Finset.univ fun j _ ↦
            integrable_norm_pow_eJumpNoise d n deg j).const_mul _),
          integral_const, integral_const_mul,
          integral_finsetSum Finset.univ fun j _ ↦ integrable_norm_pow_eJumpNoise d n deg j]
        simp_rw [integral_norm_pow_eJumpNoise]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
        rw [mul_pow, mul_pow, pow_succ]
        ring

/-- Measurable polynomial-growth functions are integrable under `eCountCondKernel φ t n p`. -/
theorem integrable_eCountCondKernel_of_poly {φ t : ℝ} (ht : 0 ≤ t) (n : ℕ)
    (p : PhaseSpace d) {G : PhaseSpace d → ℝ} (hGm : Measurable G)
    {C : ℝ} {deg : ℕ} (hG : ∀ q : PhaseSpace d, |G q| ≤ C * (1 + ‖q‖) ^ deg) :
    Integrable G (eCountCondKernel (d := d) φ t n p) := by
  let M : ℝ := ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ deg ∂stdGaussian (EuclideanSpace ℝ (Fin d))
  let κτ : Kernel (Fin n → ℝ) (PhaseSpace d) :=
    ⟨fun τ ↦ eJumpCondKernel (d := d) φ t τ p, measurable_eJumpCondKernel_curried φ t n p⟩
  rw [eCountCondKernel_apply]
  refine (Measure.integrable_bind_iff (measurable_eJumpCondKernel_curried φ t n p)
    hGm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_mem_Icc_and_monotone_orderStatMeasure (n := n) ht] with τ hτ
    exact integrable_eJumpCondKernel_of_poly ht hτ.1 hτ.2 p hGm hG
  · have hsm : AEStronglyMeasurable
        (fun τ : Fin n → ℝ ↦ ∫ q, ‖G q‖ ∂eJumpCondKernel (d := d) φ t τ p)
        (orderStatMeasure n t) :=
      (hGm.norm.stronglyMeasurable.integral_kernel (κ := κτ)).aestronglyMeasurable
    refine (integrable_const (|C| * (2 * (1 + t)) ^ deg * (1 + ‖p‖) ^ deg *
        (1 + (n : ℝ) ^ (deg + 1) * M))).mono hsm ?_
    filter_upwards [ae_mem_Icc_and_monotone_orderStatMeasure (n := n) ht] with τ hτ
    have hM0 : 0 ≤ M := integral_nonneg fun _ ↦ by positivity
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
      Real.norm_of_nonneg (by positivity)]
    exact integral_norm_eJumpCondKernel_of_poly_le ht hτ.1 hτ.2 p hGm hG

/-- Quantitative `L¹` bound under `eCountCondKernel φ t n p` for polynomial-growth functions. -/
theorem integral_norm_eCountCondKernel_of_poly_le {φ t : ℝ} (ht : 0 ≤ t) (n : ℕ)
    (p : PhaseSpace d) {G : PhaseSpace d → ℝ} (hGm : Measurable G)
    {C : ℝ} {deg : ℕ} (hG : ∀ q : PhaseSpace d, |G q| ≤ C * (1 + ‖q‖) ^ deg) :
    ∫ q, ‖G q‖ ∂eCountCondKernel (d := d) φ t n p ≤
      |C| * (2 * (1 + t)) ^ deg * (1 + ‖p‖) ^ deg * (1 + (n : ℝ) ^ (deg + 1) *
        ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ deg ∂stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hint : Integrable G (eCountCondKernel (d := d) φ t n p) :=
    integrable_eCountCondKernel_of_poly ht n p hGm hG
  rw [eCountCondKernel_apply] at hint ⊢
  rw [Measure.integral_bind (measurable_eJumpCondKernel_curried φ t n p).aemeasurable hint.norm]
  calc ∫ τ, ∫ q, ‖G q‖ ∂eJumpCondKernel (d := d) φ t τ p ∂orderStatMeasure n t
      ≤ ∫ _τ : Fin n → ℝ, |C| * (2 * (1 + t)) ^ deg * (1 + ‖p‖) ^ deg *
          (1 + (n : ℝ) ^ (deg + 1) *
            ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ deg ∂stdGaussian (EuclideanSpace ℝ (Fin d)))
          ∂orderStatMeasure n t := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
          (integrable_const _) ?_
        filter_upwards [ae_mem_Icc_and_monotone_orderStatMeasure (n := n) ht] with τ hτ
        exact integral_norm_eJumpCondKernel_of_poly_le ht hτ.1 hτ.2 p hGm hG
    _ = _ := by simp [measureReal_def]

private lemma poisson_integrable_pow (r : ℝ) (k : ℕ) :
    Integrable (fun n : ℕ ↦ (n : ℝ) ^ k) (poissonMeasure r.toNNReal) :=
  (TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r.toNNReal
    (Nat.cast_nonneg k)).congr (ae_of_all _ fun n ↦ Real.rpow_natCast (n : ℝ) k)

/-- Any measurable function on `PhaseSpace d` of polynomial growth is integrable under
`eKernelPhase lam φ t p` for `0 ≤ t`. -/
theorem integrable_eKernelPhase_of_poly {lam φ t : ℝ} (ht : 0 ≤ t) (p : PhaseSpace d)
    {G : PhaseSpace d → ℝ} (hGm : Measurable G) {C : ℝ} {deg : ℕ}
    (hG : ∀ q : PhaseSpace d, |G q| ≤ C * (1 + ‖q‖) ^ deg) :
    Integrable G (eKernelPhase (d := d) lam φ t p) := by
  let M : ℝ := ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ deg ∂stdGaussian (EuclideanSpace ℝ (Fin d))
  have hM0 : 0 ≤ M := integral_nonneg fun _ ↦ by positivity
  rw [eKernelPhase_apply]
  refine (Measure.integrable_bind_iff Measurable.of_discrete hGm.aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun n ↦ integrable_eCountCondKernel_of_poly ht n p hGm hG, ?_⟩
  have hrpow := poisson_integrable_pow (lam * t) (deg + 1)
  let A : ℝ := |C| * (2 * (1 + t)) ^ deg * (1 + ‖p‖) ^ deg
  have hdom : Integrable (fun n : ℕ ↦ A + (A * M) * (n : ℝ) ^ (deg + 1))
      (poissonMeasure (lam * t).toNNReal) :=
    (integrable_const A).add (hrpow.const_mul _)
  refine hdom.mono Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun n ↦ ?_)
  have hb := integral_norm_eCountCondKernel_of_poly_le ht n p hGm hG (φ := φ)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
    Real.norm_of_nonneg (by positivity)]
  calc ∫ q, ‖G q‖ ∂eCountCondKernel (d := d) φ t n p
      ≤ A * (1 + (n : ℝ) ^ (deg + 1) * M) := hb
    _ = A + (A * M) * (n : ℝ) ^ (deg + 1) := by ring

/-- Any measurable function on `RegimeState d m` of slicewise polynomial growth is integrable under
`eKernel lam φ t z` for `0 ≤ t`. -/
theorem integrable_eKernel_of_poly {lam φ t : ℝ} (ht : 0 ≤ t) (z : RegimeState d m)
    {g : RegimeState d m → ℝ} (hgm : ∀ i, Measurable (fun p : PhaseSpace d ↦ g (p, i)))
    {C : ℝ} {deg : ℕ} (hg : ∀ (p : PhaseSpace d) (i : Fin m), |g (p, i)| ≤ C * (1 + ‖p‖) ^ deg) :
    Integrable g (eKernel (d := d) (m := m) lam φ t z) := by
  rcases z with ⟨p, i⟩
  rw [eKernel_apply]
  have hint : Integrable (fun q ↦ g (q, i)) (eKernelPhase (d := d) lam φ t p) :=
    integrable_eKernelPhase_of_poly ht p (hgm i) (fun q ↦ hg q i)
  have hmeas : Measurable g := (measurable_regimeState_iff g).mpr hgm
  rw [show (eKernelPhase (d := d) lam φ t p).prod (Measure.dirac i) =
      (eKernelPhase (d := d) lam φ t p).map (fun q ↦ (q, i)) by
    classical
    ext s hs
    have hm : Measurable (fun q : PhaseSpace d ↦ (q, i)) := measurable_id.prodMk measurable_const
    rw [Measure.prod_apply hs, Measure.map_apply hm hs, ← lintegral_indicator_one (hs.preimage hm)]
    refine lintegral_congr fun q ↦ ?_
    rw [Measure.dirac_apply' _ (hs.preimage measurable_prodMk_left), Set.indicator_apply,
      Set.indicator_apply]
    by_cases hq : (q, i) ∈ s <;> simp [hq]]
  exact (integrable_map_measure hmeas.aestronglyMeasurable
    (measurable_id.prodMk measurable_const).aemeasurable).mpr hint

/-- Semigroup composition identity for `markovStepOp (eKernel lam φ ·)` on polynomial-growth
observables (`0 ≤ lam`, `0 ≤ s`, `0 ≤ t`). -/
theorem markovStepOp_eKernel_comp_of_poly {lam φ s t : ℝ} (hlam : 0 ≤ lam) (hs : 0 ≤ s)
    (ht : 0 ≤ t) {g : RegimeState d m → ℝ}
    (hgm : ∀ i, Measurable (fun p : PhaseSpace d ↦ g (p, i)))
    {C : ℝ} {deg : ℕ} (hg : ∀ (p : PhaseSpace d) (i : Fin m), |g (p, i)| ≤ C * (1 + ‖p‖) ^ deg)
    (z : RegimeState d m) :
    markovStepOp (eKernel (d := d) (m := m) lam φ (s + t)) g z =
      markovStepOp (eKernel (d := d) (m := m) lam φ t)
        (markovStepOp (eKernel (d := d) (m := m) lam φ s) g) z :=
  markovStepOp_eKernel_add_of_integrable hlam hs ht
    (integrable_eKernel_of_poly (add_nonneg hs ht) z hgm hg)

/-- Uniform-in-`t ∈ [0, T]` polynomial moment bound for `eKernelPhase lam φ t p`. -/
theorem integral_one_add_norm_pow_eKernelPhase_le (lam φ : ℝ) {T : ℝ} (hlam : 0 ≤ lam)
    (hT : 0 ≤ T) (deg : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc 0 T, ∀ p : PhaseSpace d,
      ∫ q : PhaseSpace d, (1 + ‖q‖) ^ deg ∂(eKernelPhase (d := d) lam φ t p) ≤
        K * (1 + ‖p‖) ^ deg := by
  let M : ℝ := ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ deg ∂stdGaussian (EuclideanSpace ℝ (Fin d))
  have hM0 : 0 ≤ M := integral_nonneg fun _ ↦ by positivity
  let R : ℝ := lam * T
  have hR0 : 0 ≤ R := mul_nonneg hlam hT
  have hrpow := poisson_integrable_pow R (deg + 1)
  let S_R : ℝ := ∫ n : ℕ, (1 + (n : ℝ) ^ (deg + 1) * M) ∂(poissonMeasure R.toNNReal)
  have hS_R0 : 0 ≤ S_R := integral_nonneg fun _ ↦ by positivity
  let K : ℝ := (2 * (1 + T)) ^ deg * Real.exp R * S_R
  refine ⟨K, by positivity, fun t ht p ↦ ?_⟩
  have hG : ∀ q : PhaseSpace d, |(1 + ‖q‖) ^ deg| ≤ 1 * (1 + ‖q‖) ^ deg := fun q ↦ by
    rw [abs_of_nonneg (by positivity), one_mul]
  have hint : Integrable (fun q : PhaseSpace d ↦ (1 + ‖q‖) ^ deg)
      (eKernelPhase (d := d) lam φ t p) :=
    integrable_eKernelPhase_of_poly ht.1 p (by fun_prop) hG
  have heq : (fun q : PhaseSpace d ↦ (1 + ‖q‖) ^ deg) = fun q ↦ ‖(1 + ‖q‖) ^ deg‖ :=
    funext fun q ↦ (Real.norm_of_nonneg (by positivity)).symm
  rw [← markovStepOp_apply (eKernelPhase (d := d) lam φ t) (fun q ↦ (1 + ‖q‖) ^ deg) p,
    markovStepOp_eKernelPhase_eq_tsum lam φ t p hint]
  have hlamt : 0 ≤ lam * t := mul_nonneg hlam ht.1
  have hRcoe : (R.toNNReal : ℝ) = R := Real.coe_toNNReal R hR0
  have hcoe : ((lam * t).toNNReal : ℝ) = lam * t := Real.coe_toNNReal _ hlamt
  have hterm (n : ℕ) :
      Real.exp (-((lam * t).toNNReal : ℝ)) *
        (((lam * t).toNNReal : ℝ) ^ n / (n.factorial : ℝ)) *
          markovStepOp (eCountCondKernel (d := d) φ t n) (fun q ↦ (1 + ‖q‖) ^ deg) p ≤
        Real.exp R * ((2 * (1 + T)) ^ deg * (1 + ‖p‖) ^ deg) *
          (Real.exp (-R) * (R ^ n / (n.factorial : ℝ)) * (1 + (n : ℝ) ^ (deg + 1) * M)) := by
    have hmc : markovStepOp (eCountCondKernel (d := d) φ t n)
        (fun q ↦ (1 + ‖q‖) ^ deg) p ≤
        (2 * (1 + T)) ^ deg * (1 + ‖p‖) ^ deg * (1 + (n : ℝ) ^ (deg + 1) * M) := by
      have hm := integral_norm_eCountCondKernel_of_poly_le ht.1 n p (by fun_prop) hG (φ := φ)
      simp only [markovStepOp_apply, heq, abs_one, one_mul] at hm ⊢
      refine hm.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by linarith [ht.1]) (by linarith [ht.2]) deg) (by positivity))
        (by positivity))
    have hwt : Real.exp (-((lam * t).toNNReal : ℝ)) *
        (((lam * t).toNNReal : ℝ) ^ n / (n.factorial : ℝ)) ≤
        Real.exp R * (Real.exp (-R) * (R ^ n / (n.factorial : ℝ))) := by
      rw [hcoe]
      have h1 : Real.exp (-(lam * t)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hlamt)
      have h2 : (lam * t) ^ n ≤ R ^ n :=
        pow_le_pow_left₀ hlamt (mul_le_mul_of_nonneg_left ht.2 hlam) n
      have h3 : Real.exp R * Real.exp (-R) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc Real.exp (-(lam * t)) * ((lam * t) ^ n / (n.factorial : ℝ))
          ≤ 1 * (R ^ n / (n.factorial : ℝ)) := by gcongr
        _ = Real.exp R * (Real.exp (-R) * (R ^ n / (n.factorial : ℝ))) := by
            rw [← mul_assoc, h3, one_mul]
    calc Real.exp (-((lam * t).toNNReal : ℝ)) *
          (((lam * t).toNNReal : ℝ) ^ n / (n.factorial : ℝ)) *
            markovStepOp (eCountCondKernel (d := d) φ t n) (fun q ↦ (1 + ‖q‖) ^ deg) p
        ≤ (Real.exp R * (Real.exp (-R) * (R ^ n / (n.factorial : ℝ)))) *
            ((2 * (1 + T)) ^ deg * (1 + ‖p‖) ^ deg * (1 + (n : ℝ) ^ (deg + 1) * M)) := by
          refine mul_le_mul hwt hmc ?_ (by positivity)
          exact integral_nonneg fun _ ↦ by positivity
      _ = _ := by ring
  have hsum_R : Summable (fun n : ℕ ↦
      Real.exp (-R) * (R ^ n / (n.factorial : ℝ)) * (1 + (n : ℝ) ^ (deg + 1) * M)) := by
    have hint_R : Integrable (fun n : ℕ ↦ 1 + (n : ℝ) ^ (deg + 1) * M)
        (poissonMeasure R.toNNReal) := (integrable_const 1).add (hrpow.mul_const M)
    refine (integrable_poissonMeasure_iff.mp hint_R).congr fun n ↦ ?_
    rw [hRcoe, Real.norm_of_nonneg (by positivity), mul_div_assoc]
  have hS_eq : S_R = ∑' n : ℕ,
      Real.exp (-R) * (R ^ n / (n.factorial : ℝ)) * (1 + (n : ℝ) ^ (deg + 1) * M) := by
    dsimp only [S_R]
    rw [integral_poissonMeasure]
    refine tsum_congr fun n ↦ ?_
    rw [hRcoe, smul_eq_mul]; ring
  have hsum_lhs : Summable (fun n : ℕ ↦
      Real.exp (-((lam * t).toNNReal : ℝ)) *
        (((lam * t).toNNReal : ℝ) ^ n / (n.factorial : ℝ)) *
          markovStepOp (eCountCondKernel (d := d) φ t n) (fun q ↦ (1 + ‖q‖) ^ deg) p) := by
    refine Summable.of_nonneg_of_le (fun n ↦ ?_) hterm (hsum_R.mul_left _)
    exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)
  calc ∑' n : ℕ, Real.exp (-((lam * t).toNNReal : ℝ)) *
          (((lam * t).toNNReal : ℝ) ^ n / (n.factorial : ℝ)) *
            markovStepOp (eCountCondKernel (d := d) φ t n) (fun q ↦ (1 + ‖q‖) ^ deg) p
      ≤ ∑' n : ℕ, Real.exp R * ((2 * (1 + T)) ^ deg * (1 + ‖p‖) ^ deg) *
          (Real.exp (-R) * (R ^ n / (n.factorial : ℝ)) * (1 + (n : ℝ) ^ (deg + 1) * M)) :=
        hsum_lhs.tsum_le_tsum hterm (hsum_R.mul_left _)
    _ = Real.exp R * ((2 * (1 + T)) ^ deg * (1 + ‖p‖) ^ deg) * S_R := by
        rw [tsum_mul_left, hS_eq]
    _ = K * (1 + ‖p‖) ^ deg := by dsimp only [K]; ring

end EKernelMoments

/-! ### 2. One-Step `O(δ)` and `O(δ²)` Bounds for `eKernelPhase` -/

section EKernelExpansions

variable {d : ℕ}

/-- Linear bound `|exp (-r) - 1| ≤ r` for `0 ≤ r`. -/
theorem abs_exp_neg_sub_one_le {r : ℝ} (hr : 0 ≤ r) : |Real.exp (-r) - 1| ≤ r := by
  have h1 : 1 - r ≤ Real.exp (-r) := by linarith [Real.add_one_le_exp (-r)]
  have h2 : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)
  rw [abs_le]; constructor <;> linarith

/-- Quadratic bound `|exp (-r) - (1 - r)| ≤ r ^ 2` for `0 ≤ r`. -/
theorem abs_exp_neg_sub_one_sub_le {r : ℝ} (hr : 0 ≤ r) :
    |Real.exp (-r) - (1 - r)| ≤ r ^ 2 := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) r,
      HasDerivAt (fun u ↦ u + Real.exp (-u)) (1 - Real.exp (-t)) t := fun t _ ↦ by
    have h1 := hasDerivAt_id t
    have h2 := (hasDerivAt_neg t).exp
    convert h1.add h2 using 1
    · rfl
    · ring
  have hcont : Continuous (fun t : ℝ ↦ 1 - Real.exp (-t)) := by fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 r)
  have heq : Real.exp (-r) - (1 - r) = ∫ t in (0 : ℝ)..r, (1 - Real.exp (-t)) := by
    rw [hint]; simp; ring
  have hnonneg : 0 ≤ Real.exp (-r) - (1 - r) := by linarith [Real.add_one_le_exp (-r)]
  rw [abs_of_nonneg hnonneg, heq]
  have hbound : ∫ t in (0 : ℝ)..r, (1 - Real.exp (-t)) ≤ ∫ _t in (0 : ℝ)..r, r := by
    refine intervalIntegral.integral_mono_on hr (hcont.intervalIntegrable 0 r)
      intervalIntegrable_const fun t ht ↦ ?_
    have h1 := abs_exp_neg_sub_one_le ht.1
    rw [abs_le] at h1
    linarith [ht.2]
  refine hbound.trans ?_
  simp [smul_eq_mul, ← sq]

/-- Zero-jump evaluation of `eCountCondKernel` as a deterministic free-transport Dirac measure. -/
theorem eCountCondKernel_zero_apply (φ u : ℝ) (p : PhaseSpace d) :
    eCountCondKernel (d := d) φ u 0 p = Measure.dirac (p.1 + u • p.2, p.2) := by
  have hord : orderStatMeasure 0 u = Measure.dirac (default : Fin 0 → ℝ) := by
    ext A _
    by_cases h : (default : Fin 0 → ℝ) ∈ A
    · have hA1 : A = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun x ↦ Subsingleton.elim x default ▸ h
      simp [hA1]
    · have hA0 : A = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x hm ↦ h (Subsingleton.elim x default ▸ hm)
      simp [hA0]
  have hstep : ∀ Z : Fin 0 → EuclideanSpace ℝ (Fin d),
      eJumpStep φ u (default : Fin 0 → ℝ) p Z = (p.1 + u • p.2, p.2) := fun Z ↦ by
    rw [eJumpStep_def, coeffA_def, coeffB_def]; simp [jumpSpacing_def]
  rw [eCountCondKernel_apply, hord,
    Measure.dirac_bind (measurable_eJumpCondKernel_curried φ u 0 p), eJumpCondKernel_apply]
  simp_rw [hstep]; simp

/-- Mean-value increment estimate on `PhaseSpace d` under polynomial derivative growth. -/
theorem norm_sub_le_of_norm_fderiv_poly {G' : Type*} [NormedAddCommGroup G']
    [NormedSpace ℝ G'] {F : PhaseSpace d → G'} (hF : ContDiff ℝ 1 F)
    {C : ℝ} {deg : ℕ} (hC : 0 ≤ C) (hb : ∀ y : PhaseSpace d, ‖fderiv ℝ F y‖ ≤ C * (1 + ‖y‖) ^ deg)
    (q₀ q₁ : PhaseSpace d) :
    ‖F q₁ - F q₀‖ ≤ C * (1 + max ‖q₀‖ ‖q₁‖) ^ deg * ‖q₁ - q₀‖ := by
  let R : ℝ := max ‖q₀‖ ‖q₁‖
  have hconv : Convex ℝ (Metric.closedBall (0 : PhaseSpace d) R) := convex_closedBall 0 R
  have h0 : q₀ ∈ Metric.closedBall (0 : PhaseSpace d) R := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact le_max_left _ _
  have h1 : q₁ ∈ Metric.closedBall (0 : PhaseSpace d) R := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact le_max_right _ _
  refine hconv.norm_image_sub_le_of_norm_fderiv_le
    (fun y _ ↦ (hF.differentiable one_ne_zero y)) (fun y hy ↦ ?_) h0 h1
  have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
  exact (hb y).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith) deg) hC)

/-- Summability of the Poisson-weighted `eCountCondKernel` series for polynomial-growth `G`. -/
theorem eCountCondKernel_poly_summable {lam φ δ : ℝ} (hlam : 0 ≤ lam) (hδ0 : 0 ≤ δ)
    (p : PhaseSpace d) {G : PhaseSpace d → ℝ} (hGm : Measurable G) {C : ℝ} {deg : ℕ}
    (hG : ∀ q, |G q| ≤ C * (1 + ‖q‖) ^ deg) :
    Summable (fun n : ℕ ↦ Real.exp (-(lam * δ)) * ((lam * δ) ^ n / (n.factorial : ℝ)) *
      markovStepOp (eCountCondKernel (d := d) φ δ n) G p) := by
  let r : ℝ := lam * δ
  have hr : 0 ≤ r := mul_nonneg hlam hδ0
  let M : ℝ := ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ deg ∂stdGaussian (EuclideanSpace ℝ (Fin d))
  have hM0 : 0 ≤ M := integral_nonneg fun _ ↦ by positivity
  let A : ℝ := |C| * (2 * (1 + δ)) ^ deg * (1 + ‖p‖) ^ deg
  have hhrpow := poisson_integrable_pow r (deg + 1)
  have hint : Integrable (fun n : ℕ ↦ A * (1 + (n : ℝ) ^ (deg + 1) * M))
      (poissonMeasure r.toNNReal) := ((integrable_const 1).add (hhrpow.mul_const M)).const_mul A
  have hs : Summable (fun n : ℕ ↦
      Real.exp (-r) * (r ^ n / (n.factorial : ℝ)) * (A * (1 + (n : ℝ) ^ (deg + 1) * M))) := by
    have hcoe : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr
    refine (integrable_poissonMeasure_iff.mp hint).congr fun n ↦ ?_
    rw [hcoe, Real.norm_of_nonneg (by positivity), mul_div_assoc]
  refine Summable.of_norm_bounded hs fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (Real.exp_pos _).le, abs_of_nonneg (div_nonneg (pow_nonneg hr n) (by positivity))]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.exp_pos _).le
    (div_nonneg (pow_nonneg hr n) (by positivity)))
  calc |markovStepOp (eCountCondKernel (d := d) φ δ n) G p|
      = ‖∫ q, G q ∂eCountCondKernel (d := d) φ δ n p‖ := by
        rw [markovStepOp_apply, Real.norm_eq_abs]
    _ ≤ ∫ q, ‖G q‖ ∂eCountCondKernel (d := d) φ δ n p := norm_integral_le_integral_norm _
    _ ≤ A * (1 + (n : ℝ) ^ (deg + 1) * M) :=
        integral_norm_eCountCondKernel_of_poly_le hδ0 n p hGm hG

/-- Uniform `O(δ ^ N₀)` bound on the Poisson tail starting from `N₀` jumps. -/
theorem eCountCondKernel_tail_bound (lam φ : ℝ) {deg : ℕ} (N₀ : ℕ)
    {G : PhaseSpace d → ℝ} (hGm : Measurable G) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hb₀ : ∀ q : PhaseSpace d, |G q| ≤ C₀ * (1 + ‖q‖) ^ deg) (hlam : 0 ≤ lam) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → ∀ p : PhaseSpace d,
      |∑' k : ℕ, Real.exp (-(lam * δ)) *
          ((lam * δ) ^ (k + N₀) / ((k + N₀).factorial : ℝ)) *
          markovStepOp (eCountCondKernel (d := d) φ δ (k + N₀)) G p| ≤
        K * δ ^ N₀ * (1 + ‖p‖) ^ deg := by
  let M : ℝ := ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ deg
    ∂stdGaussian (EuclideanSpace ℝ (Fin d))
  have hM0 : 0 ≤ M := integral_nonneg fun _ ↦ by positivity
  have hrpow := poisson_integrable_pow lam (deg + 1)
  let S_N : ℝ := ∫ k : ℕ, (1 + (2 : ℝ) ^ (deg + 1) *
    ((k : ℝ) ^ (deg + 1) + (N₀ : ℝ) ^ (deg + 1)) * M) ∂(poissonMeasure lam.toNNReal)
  have hS0 : 0 ≤ S_N := integral_nonneg fun _ ↦ by positivity
  let K : ℝ := lam ^ N₀ * C₀ * (4 : ℝ) ^ deg * Real.exp lam * S_N
  refine ⟨K, by positivity, fun δ hδ0 hδ1 p ↦ ?_⟩
  let r : ℝ := lam * δ
  have hr : 0 ≤ r := mul_nonneg hlam hδ0
  have hsumm' : Summable (fun k : ℕ ↦
      Real.exp (-r) * (r ^ (k + N₀) / ((k + N₀).factorial : ℝ)) *
        markovStepOp (eCountCondKernel (d := d) φ δ (k + N₀)) G p) :=
    (eCountCondKernel_poly_summable (φ := φ) hlam hδ0 p hGm hb₀).comp_injective
      (add_left_injective N₀)
  have hlam_coe : (lam.toNNReal : ℝ) = lam := Real.coe_toNNReal lam hlam
  have hsum_lam : Summable (fun k : ℕ ↦ Real.exp (-lam) * (lam ^ k / (k.factorial : ℝ)) *
      (1 + (2 : ℝ) ^ (deg + 1) * ((k : ℝ) ^ (deg + 1) + (N₀ : ℝ) ^ (deg + 1)) * M)) := by
    have hint_l : Integrable (fun k : ℕ ↦
        1 + (2 : ℝ) ^ (deg + 1) * ((k : ℝ) ^ (deg + 1) + (N₀ : ℝ) ^ (deg + 1)) * M)
        (poissonMeasure lam.toNNReal) :=
      (integrable_const 1).add (((hrpow.add (integrable_const _)).const_mul _).mul_const M)
    refine (integrable_poissonMeasure_iff.mp hint_l).congr fun k ↦ ?_
    rw [hlam_coe, Real.norm_of_nonneg (by positivity), mul_div_assoc]
  have hS_eq : S_N = ∑' k : ℕ, Real.exp (-lam) * (lam ^ k / (k.factorial : ℝ)) *
      (1 + (2 : ℝ) ^ (deg + 1) * ((k : ℝ) ^ (deg + 1) + (N₀ : ℝ) ^ (deg + 1)) * M) := by
    dsimp only [S_N]
    rw [integral_poissonMeasure]
    refine tsum_congr fun k ↦ ?_
    rw [hlam_coe, smul_eq_mul]; ring
  let A_K : ℝ := lam ^ N₀ * C₀ * (4 : ℝ) ^ deg * Real.exp lam * δ ^ N₀ * (1 + ‖p‖) ^ deg
  let maj : ℕ → ℝ := fun k ↦ A_K * (Real.exp (-lam) * (lam ^ k / (k.factorial : ℝ)) *
    (1 + (2 : ℝ) ^ (deg + 1) * ((k : ℝ) ^ (deg + 1) + (N₀ : ℝ) ^ (deg + 1)) * M))
  have hterm_le (k : ℕ) :
      ‖Real.exp (-r) * (r ^ (k + N₀) / ((k + N₀).factorial : ℝ)) *
        markovStepOp (eCountCondKernel (d := d) φ δ (k + N₀)) G p‖ ≤ maj k := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.exp_pos _).le,
      abs_of_nonneg (div_nonneg (pow_nonneg hr _) (by positivity))]
    have hfac : (k.factorial : ℝ) ≤ ((k + N₀).factorial : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le (Nat.le_add_right k N₀))
    have hwt : Real.exp (-r) * (r ^ (k + N₀) / ((k + N₀).factorial : ℝ)) ≤
        lam ^ N₀ * δ ^ N₀ * Real.exp lam * (Real.exp (-lam) * (lam ^ k / (k.factorial : ℝ))) := by
      have h1 : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)
      have hrk : r ^ k ≤ lam ^ k := pow_le_pow_left₀ hr (mul_le_of_le_one_right hlam hδ1) k
      have hdiv : r ^ k / ((k + N₀).factorial : ℝ) ≤ lam ^ k / (k.factorial : ℝ) :=
        (div_le_div_of_nonneg_right hrk (by positivity)).trans
          (div_le_div_of_nonneg_left (pow_nonneg hlam k)
            (Nat.cast_pos.mpr (Nat.factorial_pos k)) hfac)
      have h3 : Real.exp lam * Real.exp (-lam) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hr_eq : r ^ (k + N₀) / ((k + N₀).factorial : ℝ) =
          (lam ^ N₀ * δ ^ N₀) * (r ^ k / ((k + N₀).factorial : ℝ)) := by
        dsimp only [r]; rw [pow_add, mul_pow]; ring
      calc Real.exp (-r) * (r ^ (k + N₀) / ((k + N₀).factorial : ℝ))
          ≤ 1 * (r ^ (k + N₀) / ((k + N₀).factorial : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (lam ^ N₀ * δ ^ N₀) * (r ^ k / ((k + N₀).factorial : ℝ)) := by
            rw [one_mul, hr_eq]
        _ ≤ (lam ^ N₀ * δ ^ N₀) * (lam ^ k / (k.factorial : ℝ)) := by gcongr
        _ = lam ^ N₀ * δ ^ N₀ * (Real.exp lam * Real.exp (-lam)) *
              (lam ^ k / (k.factorial : ℝ)) := by rw [h3, mul_one]
        _ = _ := by ring
    have hmc : |markovStepOp (eCountCondKernel (d := d) φ δ (k + N₀)) G p| ≤
        C₀ * (4 : ℝ) ^ deg * (1 + ‖p‖) ^ deg *
          (1 + (2 : ℝ) ^ (deg + 1) * ((k : ℝ) ^ (deg + 1) + (N₀ : ℝ) ^ (deg + 1)) * M) := by
      have hm := integral_norm_eCountCondKernel_of_poly_le hδ0 (k + N₀) p hGm hb₀ (φ := φ)
      rw [abs_of_nonneg hC₀] at hm
      have hn : |markovStepOp (eCountCondKernel (d := d) φ δ (k + N₀)) G p| ≤
          ∫ q, ‖G q‖ ∂eCountCondKernel (d := d) φ δ (k + N₀) p := by
        rw [markovStepOp_apply, ← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      have h21 : (2 * (1 + δ)) ^ deg ≤ (4 : ℝ) ^ deg :=
        pow_le_pow_left₀ (by positivity) (by linarith only [hδ1]) deg
      have hkpow : (((k + N₀ : ℕ) : ℝ)) ^ (deg + 1) ≤
          (2 : ℝ) ^ (deg + 1) * ((k : ℝ) ^ (deg + 1) + (N₀ : ℝ) ^ (deg + 1)) := by
        push_cast
        exact add_pow_le_two_pow (deg + 1) (Nat.cast_nonneg k) (Nat.cast_nonneg N₀)
      refine hn.trans (hm.trans (mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h21 hC₀) (by positivity))
        (add_le_add_right (mul_le_mul_of_nonneg_right hkpow hM0) 1)
        (by positivity) (by positivity)))
    calc Real.exp (-r) * (r ^ (k + N₀) / ((k + N₀).factorial : ℝ)) *
          |markovStepOp (eCountCondKernel (d := d) φ δ (k + N₀)) G p|
        ≤ (lam ^ N₀ * δ ^ N₀ * Real.exp lam * (Real.exp (-lam) * (lam ^ k / (k.factorial : ℝ)))) *
            (C₀ * (4 : ℝ) ^ deg * (1 + ‖p‖) ^ deg * (1 + (2 : ℝ) ^ (deg + 1) *
              ((k : ℝ) ^ (deg + 1) + (N₀ : ℝ) ^ (deg + 1)) * M)) :=
          mul_le_mul hwt hmc (abs_nonneg _) (by positivity)
      _ = maj k := by dsimp only [maj, A_K]; ring
  have htsum_le := norm_tsum_le_tsum_norm hsumm'.norm
  rw [Real.norm_eq_abs] at htsum_le
  have htsum_maj : ∑' k : ℕ, ‖Real.exp (-r) * (r ^ (k + N₀) / ((k + N₀).factorial : ℝ)) *
        markovStepOp (eCountCondKernel (d := d) φ δ (k + N₀)) G p‖ ≤
      ∑' k : ℕ, maj k :=
    Summable.tsum_le_tsum hterm_le hsumm'.norm (hsum_lam.mul_left A_K)
  have hmaj_eq : ∑' k : ℕ, maj k = K * δ ^ N₀ * (1 + ‖p‖) ^ deg := by
    dsimp only [maj]
    rw [tsum_mul_left, ← hS_eq]
    dsimp only [A_K, K]; ring
  exact htsum_le.trans (htsum_maj.trans_eq hmaj_eq)

private lemma eJump_n0_norm_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (p : PhaseSpace d) :
    1 + ‖(p.1 + δ • p.2, p.2)‖ ≤ 2 * (1 + ‖p‖) := by
  have hp_add : ‖(δ • p.2, (0 : EuclideanSpace ℝ (Fin d)))‖ ≤ ‖p‖ := by
    rw [norm_phase_eq_max, norm_zero, max_eq_left (norm_nonneg _), norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hδ0]
    exact (mul_le_of_le_one_left (norm_nonneg _) hδ1).trans (norm_snd_le_phase p)
  have hqp : (p.1 + δ • p.2, p.2) = p + (δ • p.2, 0) := by ext <;> simp
  have hq1 : ‖(p.1 + δ • p.2, p.2)‖ ≤ 2 * ‖p‖ := by
    rw [hqp]; linarith only [norm_add_le p (δ • p.2, 0), hp_add]
  linarith only [hq1]

private lemma eJump_n0_diff_bound {deg : ℕ} {G : PhaseSpace d → ℝ} (hG1 : ContDiff ℝ 1 G)
    {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (hb₁ : ∀ y, ‖fderiv ℝ G y‖ ≤ C₁ * (1 + ‖y‖) ^ deg)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (p : PhaseSpace d) :
    |G (p.1 + δ • p.2, p.2) - G p| ≤ C₁ * (2 : ℝ) ^ deg * δ * (1 + ‖p‖) ^ (deg + 1) := by
  let q : PhaseSpace d := (p.1 + δ • p.2, p.2)
  have hq_norm := eJump_n0_norm_le hδ0 hδ1 p
  have hmvt := norm_sub_le_of_norm_fderiv_poly hG1 hC₁ hb₁ p q
  rw [Real.norm_eq_abs] at hmvt
  have hmax : (1 + max ‖p‖ ‖q‖) ^ deg ≤ (2 : ℝ) ^ deg * (1 + ‖p‖) ^ deg := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ deg
    have : 1 + max ‖p‖ ‖q‖ ≤ max (1 + ‖p‖) (1 + ‖q‖) := by
      rcases le_total ‖p‖ ‖q‖ with h | h <;> simp [h]
    exact this.trans (max_le (by linarith only [norm_nonneg p]) hq_norm)
  have hdiff : ‖q - p‖ ≤ δ * (1 + ‖p‖) := by
    have hqp : q - p = (δ • p.2, 0) := by ext <;> simp [q]
    rw [hqp, norm_phase_eq_max, norm_zero, max_eq_left (norm_nonneg _), norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hδ0]
    exact mul_le_mul_of_nonneg_left ((norm_snd_le_phase p).trans (by linarith only)) hδ0
  calc |G q - G p| ≤ C₁ * (1 + max ‖p‖ ‖q‖) ^ deg * ‖q - p‖ := hmvt
    _ ≤ C₁ * ((2 : ℝ) ^ deg * (1 + ‖p‖) ^ deg) * (δ * (1 + ‖p‖)) := by gcongr
    _ = C₁ * (2 : ℝ) ^ deg * δ * (1 + ‖p‖) ^ (deg + 1) := by rw [pow_succ]; ring

/-- First-order `O(δ)` remainder bound for `eKernelPhase lam φ δ` on `IsSmoothCompactXPolySlice 1`.
-/
theorem abs_eKernelPhase_sub_id_le (lam φ : ℝ) {deg : ℕ} {G : PhaseSpace d → ℝ}
    (hG : IsSmoothCompactXPolySlice 1 deg G) (hlam : 0 ≤ lam) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → ∀ p : PhaseSpace d,
      |markovStepOp (eKernelPhase (d := d) lam φ δ) G p - G p| ≤
        K * δ * (1 + ‖p‖) ^ (deg + 1) := by
  obtain ⟨hcd, _, hbd⟩ := (isSmoothCompactXPolySlice_def _ _ _).mp hG
  obtain ⟨C₀, hC₀, hb₀⟩ := hbd 0 (Nat.zero_le 1)
  obtain ⟨C₁, hC₁, hb₁⟩ := hbd 1 le_rfl
  have hb₀' : ∀ q, |G q| ≤ C₀ * (1 + ‖q‖) ^ deg := fun q ↦ by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hb₀ q
  have hb₁' : ∀ q, ‖fderiv ℝ G q‖ ≤ C₁ * (1 + ‖q‖) ^ deg := fun q ↦ by
    simpa only [norm_iteratedFDeriv_one] using hb₁ q
  obtain ⟨K_t, hKt0, hKt⟩ := eCountCondKernel_tail_bound (φ := φ) lam 1 hcd.continuous.measurable
    hC₀ hb₀' hlam
  let K : ℝ := lam * C₀ * (2 : ℝ) ^ deg + C₁ * (2 : ℝ) ^ deg + K_t
  refine ⟨K, by positivity, fun δ hδ0 hδ1 p ↦ ?_⟩
  let r : ℝ := lam * δ
  have hr : 0 ≤ r := mul_nonneg hlam hδ0
  have hint : Integrable G (eKernelPhase (d := d) lam φ δ p) :=
    integrable_eKernelPhase_of_poly hδ0 p hcd.continuous.measurable hb₀'
  have htsum := markovStepOp_eKernelPhase_eq_tsum lam φ δ p hint
  have hcoe : ((lam * δ).toNNReal : ℝ) = r := Real.coe_toNNReal r hr
  simp_rw [hcoe] at htsum
  have hsumm : Summable (fun n : ℕ ↦ Real.exp (-r) * (r ^ n / (n.factorial : ℝ)) *
      markovStepOp (eCountCondKernel (d := d) φ δ n) G p) :=
    eCountCondKernel_poly_summable (φ := φ) hlam hδ0 p hcd.continuous.measurable hb₀'
  rw [htsum, ← hsumm.sum_add_tsum_nat_add 1, Finset.sum_range_one]
  have hn0 : markovStepOp (eCountCondKernel (d := d) φ δ 0) G p = G (p.1 + δ • p.2, p.2) := by
    rw [markovStepOp_apply, eCountCondKernel_zero_apply, integral_dirac]
  let q : PhaseSpace d := (p.1 + δ • p.2, p.2)
  have h0_bound : |Real.exp (-r) * G q - G p| ≤
      (lam * C₀ * (2 : ℝ) ^ deg + C₁ * (2 : ℝ) ^ deg) * δ * (1 + ‖p‖) ^ (deg + 1) := by
    have hsplit : Real.exp (-r) * G q - G p = (Real.exp (-r) - 1) * G q + (G q - G p) := by ring
    have ht1 : |(Real.exp (-r) - 1) * G q| ≤
        lam * C₀ * (2 : ℝ) ^ deg * δ * (1 + ‖p‖) ^ (deg + 1) := by
      rw [abs_mul]
      have h1 : |Real.exp (-r) - 1| ≤ lam * δ := abs_exp_neg_sub_one_le hr
      have h2 : |G q| ≤ C₀ * (2 : ℝ) ^ deg * (1 + ‖p‖) ^ deg := by
        rw [mul_assoc]
        refine (hb₀' q).trans (mul_le_mul_of_nonneg_left ?_ hC₀)
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (eJump_n0_norm_le hδ0 hδ1 p) deg
      have h3 : (1 + ‖p‖) ^ deg ≤ (1 + ‖p‖) ^ (deg + 1) :=
        pow_le_pow_right₀ (by linarith only [norm_nonneg p]) (Nat.le_succ deg)
      calc |Real.exp (-r) - 1| * |G q|
          ≤ (lam * δ) * (C₀ * (2 : ℝ) ^ deg * (1 + ‖p‖) ^ (deg + 1)) := by
            gcongr; exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
        _ = _ := by ring
    have ht2 := eJump_n0_diff_bound hcd hC₁ hb₁' hδ0 hδ1 p
    rw [hsplit]
    exact (abs_add_le _ _).trans (by linarith only [ht1, ht2])
  have htail : |∑' k : ℕ, Real.exp (-r) * (r ^ (k + 1) / ((k + 1).factorial : ℝ)) *
      markovStepOp (eCountCondKernel (d := d) φ δ (k + 1)) G p| ≤
      K_t * δ * (1 + ‖p‖) ^ (deg + 1) := by
    have hp1 : (1 + ‖p‖) ^ deg ≤ (1 + ‖p‖) ^ (deg + 1) :=
      pow_le_pow_right₀ (by linarith only [norm_nonneg p]) (Nat.le_succ deg)
    have hkt := hKt δ hδ0 hδ1 p
    rw [pow_one] at hkt
    exact hkt.trans (by gcongr)
  simp only [pow_zero, div_one, Nat.factorial_zero, Nat.cast_one, mul_one, hn0]
  have hrw : Real.exp (-r) * G q +
      (∑' k : ℕ, Real.exp (-r) * (r ^ (k + 1) / ((k + 1).factorial : ℝ)) *
        markovStepOp (eCountCondKernel (d := d) φ δ (k + 1)) G p) - G p =
      (Real.exp (-r) * G q - G p) +
      (∑' k : ℕ, Real.exp (-r) * (r ^ (k + 1) / ((k + 1).factorial : ℝ)) *
        markovStepOp (eCountCondKernel (d := d) φ δ (k + 1)) G p) := by ring
  rw [hrw]
  refine (abs_add_le _ _).trans ?_
  dsimp only [K]; linarith only [h0_bound, htail]

/-- Second-order `O(δ²)` remainder bound for `eKernelPhase lam φ δ` minus `I + δ * E` on
`IsSmoothCompactXPolySlice 2`. -/
theorem abs_eKernelPhase_sub_opE_le (lam φ : ℝ) {deg : ℕ} {G : PhaseSpace d → ℝ}
    (hG : IsSmoothCompactXPolySlice 2 deg G) (hlam : 0 ≤ lam) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → ∀ p : PhaseSpace d,
      |markovStepOp (eKernelPhase (d := d) lam φ δ) G p - G p -
        δ * (fderiv ℝ G p (p.2, 0) + lam * ((∫ w : EuclideanSpace ℝ (Fin d),
          G (p.1, Real.cos φ • p.2 + Real.sin φ • w)
            ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) -
          G p))| ≤ K * δ ^ 2 * (1 + ‖p‖) ^ (deg + 2) := by
  obtain ⟨hcd, _, hbd⟩ := (isSmoothCompactXPolySlice_def _ _ _).mp hG
  have hcd1 : ContDiff ℝ 1 G := hcd.of_le (by norm_num)
  obtain ⟨C₀, hC₀, hb₀⟩ := hbd 0 (Nat.zero_le 2)
  obtain ⟨C₁, hC₁, hb₁⟩ := hbd 1 (by decide)
  obtain ⟨C₂, hC₂, hb₂⟩ := hbd 2 le_rfl
  have hb₀' : ∀ q, |G q| ≤ C₀ * (1 + ‖q‖) ^ deg := fun q ↦ by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hb₀ q
  have hb₁' : ∀ q, ‖fderiv ℝ G q‖ ≤ C₁ * (1 + ‖q‖) ^ deg := fun q ↦ by
    simpa only [norm_iteratedFDeriv_one] using hb₁ q
  have hb₂' : ∀ q, ‖fderiv ℝ (fderiv ℝ G) q‖ ≤ C₂ * (1 + ‖q‖) ^ deg := fun q ↦ by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hb₂ q
  let M : ℝ := ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ deg
    ∂stdGaussian (EuclideanSpace ℝ (Fin d))
  let M1 : ℝ := ∫ x : EuclideanSpace ℝ (Fin d), (1 + ‖x‖) ^ (deg + 1)
    ∂stdGaussian (EuclideanSpace ℝ (Fin d))
  have hM0 : 0 ≤ M := integral_nonneg fun _ ↦ by positivity
  have hM10 : 0 ≤ M1 := integral_nonneg fun _ ↦ by positivity
  obtain ⟨K_t, hKt0, hKt⟩ := eCountCondKernel_tail_bound (φ := φ) lam 2 hcd.continuous.measurable
    hC₀ hb₀' hlam
  let K0 : ℝ := lam ^ 2 * C₀ * (2 : ℝ) ^ deg + C₂ * (2 : ℝ) ^ deg + lam * C₁ * (2 : ℝ) ^ deg
  let K1 : ℝ := lam * C₁ * (2 : ℝ) ^ deg * M1 + lam ^ 2 * C₀ * (4 : ℝ) ^ deg * (1 + M)
  refine ⟨K0 + K1 + K_t, by positivity, fun δ hδ0 hδ1 p ↦ ?_⟩
  let r : ℝ := lam * δ
  have hr : 0 ≤ r := mul_nonneg hlam hδ0
  have hint : Integrable G (eKernelPhase (d := d) lam φ δ p) :=
    integrable_eKernelPhase_of_poly hδ0 p hcd.continuous.measurable hb₀'
  have htsum := markovStepOp_eKernelPhase_eq_tsum lam φ δ p hint
  have hcoe : ((lam * δ).toNNReal : ℝ) = r := Real.coe_toNNReal r hr
  simp_rw [hcoe] at htsum
  have hsumm : Summable (fun n : ℕ ↦ Real.exp (-r) * (r ^ n / (n.factorial : ℝ)) *
      markovStepOp (eCountCondKernel (d := d) φ δ n) G p) :=
    eCountCondKernel_poly_summable (φ := φ) hlam hδ0 p hcd.continuous.measurable hb₀'
  rw [htsum, ← hsumm.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one]
  have hn0 : markovStepOp (eCountCondKernel (d := d) φ δ 0) G p = G (p.1 + δ • p.2, p.2) := by
    rw [markovStepOp_apply, eCountCondKernel_zero_apply, integral_dirac]
  let q : PhaseSpace d := (p.1 + δ • p.2, p.2)
  have h_n0 : |Real.exp (-r) * G q - G p - (δ * fderiv ℝ G p (p.2, 0) - r * G p)| ≤
      K0 * δ ^ 2 * (1 + ‖p‖) ^ (deg + 2) := by
    have hsplit : Real.exp (-r) * G q - G p - (δ * fderiv ℝ G p (p.2, 0) - r * G p) =
        (Real.exp (-r) - (1 - r)) * G q + (G q - G p - δ * fderiv ℝ G p (p.2, 0)) -
          r * (G q - G p) := by ring
    have h1 : |(Real.exp (-r) - (1 - r)) * G q| ≤
        lam ^ 2 * C₀ * (2 : ℝ) ^ deg * δ ^ 2 * (1 + ‖p‖) ^ (deg + 2) := by
      rw [abs_mul]
      have ha := abs_exp_neg_sub_one_sub_le hr
      have hb : |G q| ≤ C₀ * (2 : ℝ) ^ deg * (1 + ‖p‖) ^ deg := by
        rw [mul_assoc]
        refine (hb₀' q).trans (mul_le_mul_of_nonneg_left ?_ hC₀)
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (eJump_n0_norm_le hδ0 hδ1 p) deg
      have hc : (1 + ‖p‖) ^ deg ≤ (1 + ‖p‖) ^ (deg + 2) :=
        pow_le_pow_right₀ (by linarith only [norm_nonneg p]) (Nat.le_add_right deg 2)
      calc |Real.exp (-r) - (1 - r)| * |G q|
          ≤ r ^ 2 * (C₀ * (2 : ℝ) ^ deg * (1 + ‖p‖) ^ (deg + 2)) := by
            gcongr; exact hb.trans (mul_le_mul_of_nonneg_left hc (by positivity))
        _ = _ := by dsimp only [r]; ring
    have htay : |G q - G p - δ * fderiv ℝ G p (p.2, 0)| ≤
        C₂ * (2 : ℝ) ^ deg * δ ^ 2 * (1 + ‖p‖) ^ (deg + 2) := by
      let γ : ℝ → PhaseSpace d := fun t ↦ p + t • (p.2, 0)
      have hγ_deriv : ∀ t ∈ Set.uIcc 0 δ,
          HasDerivAt (fun u ↦ G (γ u)) (fderiv ℝ G (γ t) (p.2, 0)) t := fun t _ ↦ by
        have h1 : HasDerivAt γ (p.2, 0) t := by
          convert ((hasDerivAt_id t).smul_const
            (p.2, (0 : EuclideanSpace ℝ (Fin d)))).const_add p using 1
          · rfl
          · simp
        exact (hcd1.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t h1
      have hγ_cont : Continuous (fun t : ℝ ↦ fderiv ℝ G (γ t) (p.2, 0)) :=
        ((hcd1.continuous_fderiv one_ne_zero).comp
          (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hγ_deriv
        (hγ_cont.intervalIntegrable 0 δ)
      have hγ0 : γ 0 = p := by simp [γ]
      have hγδ : γ δ = q := by ext <;> simp [γ, q]
      rw [hγ0, hγδ] at hftc
      have heq_int : G q - G p - δ * fderiv ℝ G p (p.2, 0) =
          ∫ t in (0 : ℝ)..δ, (fderiv ℝ G (γ t) (p.2, 0) - fderiv ℝ G p (p.2, 0)) := by
        rw [← hftc, intervalIntegral.integral_sub (hγ_cont.intervalIntegrable 0 δ)
          intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      rw [heq_int, ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_integral_norm hδ0).trans ?_
      have h_integrand : ∀ t ∈ Icc 0 δ,
          ‖fderiv ℝ G (γ t) (p.2, 0) - fderiv ℝ G p (p.2, 0)‖ ≤
            C₂ * (2 : ℝ) ^ deg * (1 + ‖p‖) ^ (deg + 2) * δ := fun t ht ↦ by
        have hm := norm_sub_le_of_norm_fderiv_poly (hcd.fderiv_right (by norm_num)) hC₂ hb₂'
          p (γ t)
        have hsub : ‖fderiv ℝ G (γ t) (p.2, 0) - fderiv ℝ G p (p.2, 0)‖ ≤
            ‖fderiv ℝ G (γ t) - fderiv ℝ G p‖ * ‖(p.2, (0 : EuclideanSpace ℝ (Fin d)))‖ := by
          rw [← sub_apply]
          exact ContinuousLinearMap.le_opNorm _ _
        have hγt_norm : ‖γ t‖ ≤ 2 * ‖p‖ + 1 := by
          have h1 : ‖t • (p.2, (0 : EuclideanSpace ℝ (Fin d)))‖ ≤ ‖p‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
            exact (mul_le_of_le_one_left (norm_nonneg _) (ht.2.trans hδ1)).trans
              (by simp [norm_phase_eq_max])
          linarith only [norm_add_le p (t • (p.2, (0 : EuclideanSpace ℝ (Fin d)))), h1]
        have hmax : (1 + max ‖p‖ ‖γ t‖) ^ deg ≤ (2 : ℝ) ^ deg * (1 + ‖p‖) ^ deg := by
          rw [← mul_pow]
          refine pow_le_pow_left₀ (by positivity) ?_ deg
          have : 1 + max ‖p‖ ‖γ t‖ ≤ max (1 + ‖p‖) (1 + ‖γ t‖) := by
            rcases le_total ‖p‖ ‖γ t‖ with h | h <;> simp [h]
          exact this.trans (max_le (by linarith only [norm_nonneg p]) (by linarith only [hγt_norm]))
        have hp2 : ‖(p.2, (0 : EuclideanSpace ℝ (Fin d)))‖ ≤ 1 + ‖p‖ := by
          rw [norm_phase_eq_max, norm_zero, max_eq_left (norm_nonneg _)]
          exact (norm_snd_le_phase p).trans (le_add_of_nonneg_left zero_le_one)
        have hdiff : ‖γ t - p‖ ≤ δ * (1 + ‖p‖) := by
          have : γ t - p = t • (p.2, 0) := by simp [γ]
          rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
          exact mul_le_mul ht.2 hp2 (norm_nonneg _) hδ0
        calc ‖fderiv ℝ G (γ t) (p.2, 0) - fderiv ℝ G p (p.2, 0)‖
            ≤ ‖fderiv ℝ G (γ t) - fderiv ℝ G p‖ * ‖(p.2, (0 : EuclideanSpace ℝ (Fin d)))‖ :=
              hsub
          _ ≤ (C₂ * ((2 : ℝ) ^ deg * (1 + ‖p‖) ^ deg) * (δ * (1 + ‖p‖))) * (1 + ‖p‖) := by
              gcongr; exact hm.trans (by gcongr)
          _ = C₂ * (2 : ℝ) ^ deg * (1 + ‖p‖) ^ (deg + 2) * δ := by
              rw [pow_succ, pow_succ]; ring
      have hint_l : IntervalIntegrable
          (fun t ↦ ‖fderiv ℝ G (γ t) (p.2, 0) - fderiv ℝ G p (p.2, 0)‖) volume 0 δ :=
        ((hγ_cont.sub continuous_const).norm).intervalIntegrable 0 δ
      refine (intervalIntegral.integral_mono_on hδ0 hint_l intervalIntegrable_const
        h_integrand).trans ?_
      simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul]
      exact le_of_eq (by ring)
    have h3 : |r * (G q - G p)| ≤ lam * C₁ * (2 : ℝ) ^ deg * δ ^ 2 * (1 + ‖p‖) ^ (deg + 2) := by
      rw [abs_mul, abs_of_nonneg hr]
      have hp12 : (1 + ‖p‖) ^ (deg + 1) ≤ (1 + ‖p‖) ^ (deg + 2) :=
        pow_le_pow_right₀ (by linarith only [norm_nonneg p]) (Nat.le_succ _)
      calc r * |G q - G p| ≤ (lam * δ) * (C₁ * (2 : ℝ) ^ deg * δ * (1 + ‖p‖) ^ (deg + 2)) := by
            gcongr
            exact (eJump_n0_diff_bound hcd1 hC₁ hb₁' hδ0 hδ1 p).trans
              (mul_le_mul_of_nonneg_left hp12 (by positivity))
        _ = lam * C₁ * (2 : ℝ) ^ deg * δ ^ 2 * (1 + ‖p‖) ^ (deg + 2) := by ring
    rw [hsplit]
    have htri : |(Real.exp (-r) - (1 - r)) * G q + (G q - G p - δ * fderiv ℝ G p (p.2, 0)) -
        r * (G q - G p)| ≤ |(Real.exp (-r) - (1 - r)) * G q| +
        |G q - G p - δ * fderiv ℝ G p (p.2, 0)| + |r * (G q - G p)| :=
      (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    refine htri.trans ?_
    dsimp only [K0]; linarith only [h1, htay, h3]
  have h_n1 : |Real.exp (-r) * r * markovStepOp (eCountCondKernel (d := d) φ δ 1) G p -
      r * ∫ w : EuclideanSpace ℝ (Fin d), G (p.1, Real.cos φ • p.2 + Real.sin φ • w)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))| ≤
      K1 * δ ^ 2 * (1 + ‖p‖) ^ (deg + 2) := by
    let opR_p : ℝ := ∫ w : EuclideanSpace ℝ (Fin d),
      G (p.1, Real.cos φ • p.2 + Real.sin φ • w) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))
    have hsplit : Real.exp (-r) * r * markovStepOp (eCountCondKernel (d := d) φ δ 1) G p -
        r * opR_p =
        r * (markovStepOp (eCountCondKernel (d := d) φ δ 1) G p - opR_p) +
        (Real.exp (-r) - 1) * r * markovStepOp (eCountCondKernel (d := d) φ δ 1) G p := by ring
    have hdiff_1 : |markovStepOp (eCountCondKernel (d := d) φ δ 1) G p - opR_p| ≤
        C₁ * (2 : ℝ) ^ deg * M1 * δ * (1 + ‖p‖) ^ (deg + 1) := by
      have hopR_eq : opR_p = ∫ _τ : Fin 1 → ℝ, ∫ Z : Fin 1 → EuclideanSpace ℝ (Fin d),
          G (p.1, Real.cos φ • p.2 + Real.sin φ • Z 0)
            ∂(eJumpNoiseMeasure d 1) ∂(orderStatMeasure 1 δ) := by
        have hev_eq : opR_p = ∫ Z : Fin 1 → EuclideanSpace ℝ (Fin d),
            G (p.1, Real.cos φ • p.2 + Real.sin φ • Z 0) ∂(eJumpNoiseMeasure d 1) := by
          dsimp only [opR_p]
          rw [← map_eval_eJumpNoiseMeasure d 1 0,
            integral_map (measurable_pi_apply 0).aemeasurable]
          exact (hcd.continuous.comp (continuous_const.prodMk
            (continuous_const.add (continuous_const_smul _)))).aestronglyMeasurable
        simp [hev_eq, integral_const, measureReal_def]
      have hint1 : Integrable G (eCountCondKernel (d := d) φ δ 1 p) :=
        integrable_eCountCondKernel_of_poly hδ0 1 p hcd.continuous.measurable hb₀'
      rw [eCountCondKernel_apply] at hint1
      have hbind1 : markovStepOp (eCountCondKernel (d := d) φ δ 1) G p =
          ∫ τ : Fin 1 → ℝ, ∫ Z : Fin 1 → EuclideanSpace ℝ (Fin d),
            G (eJumpStep φ δ τ p Z) ∂(eJumpNoiseMeasure d 1) ∂(orderStatMeasure 1 δ) := by
        rw [markovStepOp_apply, eCountCondKernel_apply,
          Measure.integral_bind (measurable_eJumpCondKernel_curried φ δ 1 p).aemeasurable hint1]
        refine integral_congr_ae ?_
        filter_upwards [((Measure.integrable_bind_iff
          (measurable_eJumpCondKernel_curried φ δ 1 p) hint1.aestronglyMeasurable).mp hint1).1]
          with τ hτ
        rw [eJumpCondKernel_apply] at hτ ⊢
        rw [integral_map (measurable_eJumpStep_noise φ δ τ p).aemeasurable hτ.aestronglyMeasurable]
      have h_int_τ : Integrable (fun τ : Fin 1 → ℝ ↦
          ∫ Z : Fin 1 → EuclideanSpace ℝ (Fin d),
            G (eJumpStep φ δ τ p Z) ∂(eJumpNoiseMeasure d 1)) (orderStatMeasure 1 δ) := by
        refine (Measure.integrable_integral_bind
          (measurable_eJumpCondKernel_curried φ δ 1 p) hint1).congr ?_
        filter_upwards [ae_mem_Icc_and_monotone_orderStatMeasure (n := 1) hδ0] with τ hτ
        have hτi := integrable_eJumpCondKernel_of_poly (φ := φ) hδ0 hτ.1 hτ.2 p
          hcd.continuous.measurable hb₀'
        rw [eJumpCondKernel_apply] at hτi ⊢
        exact integral_map (measurable_eJumpStep_noise φ δ τ p).aemeasurable
          hτi.aestronglyMeasurable
      have hint_opR : Integrable (fun _τ : Fin 1 → ℝ ↦
          ∫ Z : Fin 1 → EuclideanSpace ℝ (Fin d),
            G (p.1, Real.cos φ • p.2 + Real.sin φ • Z 0) ∂(eJumpNoiseMeasure d 1))
          (orderStatMeasure 1 δ) := integrable_const _
      rw [hbind1, hopR_eq, ← integral_sub h_int_τ hint_opR, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have h_ae_τ : ∀ᵐ τ ∂(orderStatMeasure 1 δ),
          ‖(∫ Z : Fin 1 → EuclideanSpace ℝ (Fin d),
              G (eJumpStep φ δ τ p Z) ∂(eJumpNoiseMeasure d 1)) -
            ∫ Z : Fin 1 → EuclideanSpace ℝ (Fin d),
              G (p.1, Real.cos φ • p.2 + Real.sin φ • Z 0) ∂(eJumpNoiseMeasure d 1)‖ ≤
          C₁ * (2 : ℝ) ^ deg * M1 * δ * (1 + ‖p‖) ^ (deg + 1) := by
        filter_upwards [ae_mem_Icc_and_monotone_orderStatMeasure (n := 1) hδ0] with τ hτ
        have hint_Z1 : Integrable (fun Z : Fin 1 → EuclideanSpace ℝ (Fin d) ↦
            G (eJumpStep φ δ τ p Z)) (eJumpNoiseMeasure d 1) := by
          refine (integrable_eJump_poly_dom d 1 deg δ C₀ p).mono ?_ (ae_of_all _ fun Z ↦ ?_)
          · exact (hcd.continuous.measurable.comp
              (measurable_eJumpStep_noise φ δ τ p)).aestronglyMeasurable
          · rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
            exact abs_eJump_poly_dom_le hδ0 hτ.1 hτ.2 p hb₀' Z
        have hint_Z2 : Integrable (fun Z : Fin 1 → EuclideanSpace ℝ (Fin d) ↦
            G (p.1, Real.cos φ • p.2 + Real.sin φ • Z 0)) (eJumpNoiseMeasure d 1) := by
          have hstd : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
              G (p.1, Real.cos φ • p.2 + Real.sin φ • w))
              (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
            have hdom : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
                C₀ * ((1 + ‖p‖) + ‖w‖) ^ deg) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
              (integrable_const_add_norm_pow_stdGaussian d deg (by positivity)).const_mul C₀
            refine hdom.mono' (hcd.continuous.comp (continuous_const.prodMk
              (continuous_const.add (continuous_const_smul _)))).aestronglyMeasurable
              (ae_of_all _ fun w ↦ (hb₀' _).trans (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by positivity) ?_ deg) hC₀))
            have hq : (p.1, Real.cos φ • p.2 + Real.sin φ • w) =
                refreshMap φ p + (0, Real.sin φ • w) := by
              ext <;> simp [refreshMap_fst, refreshMap_snd]
            rw [hq]; linarith only [norm_refreshMap_add_le φ p w]
          rw [← map_eval_eJumpNoiseMeasure d 1 0] at hstd
          exact (integrable_map_measure hstd.aestronglyMeasurable
            (measurable_pi_apply 0).aemeasurable).mp hstd
        rw [← integral_sub hint_Z1 hint_Z2]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hdom_Z : Integrable (fun Z : Fin 1 → EuclideanSpace ℝ (Fin d) ↦
            C₁ * (2 : ℝ) ^ deg * δ * (1 + ‖p‖) ^ (deg + 1) * (1 + ‖Z 0‖) ^ (deg + 1))
            (eJumpNoiseMeasure d 1) := by
          have hm1 : Integrable (fun Z : Fin 1 → EuclideanSpace ℝ (Fin d) ↦
              (1 + ‖Z 0‖) ^ (deg + 1)) (eJumpNoiseMeasure d 1) := by
            have hstd := integrable_const_add_norm_pow_stdGaussian d (deg + 1) zero_le_one
            rw [← map_eval_eJumpNoiseMeasure d 1 0] at hstd
            exact (integrable_map_measure hstd.aestronglyMeasurable
              (measurable_pi_apply 0).aemeasurable).mp hstd
          exact hm1.const_mul _
        have hint_Z_le : ∫ Z : Fin 1 → EuclideanSpace ℝ (Fin d),
            ‖G (eJumpStep φ δ τ p Z) - G (p.1, Real.cos φ • p.2 + Real.sin φ • Z 0)‖
              ∂(eJumpNoiseMeasure d 1) ≤
            ∫ Z : Fin 1 → EuclideanSpace ℝ (Fin d),
              C₁ * (2 : ℝ) ^ deg * δ * (1 + ‖p‖) ^ (deg + 1) * (1 + ‖Z 0‖) ^ (deg + 1)
                ∂(eJumpNoiseMeasure d 1) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hdom_Z
            (ae_of_all _ fun Z ↦ ?_)
          let q₀ : PhaseSpace d := (p.1, Real.cos φ • p.2 + Real.sin φ • Z 0)
          let q₁ : PhaseSpace d := eJumpStep φ δ τ p Z
          have hmvt := norm_sub_le_of_norm_fderiv_poly hcd1 hC₁ hb₁' q₀ q₁
          have hq0 : 1 + ‖q₀‖ ≤ (1 + ‖p‖) * (1 + ‖Z 0‖) := by
            have h1 : q₀ = refreshMap φ p + (0, Real.sin φ • Z 0) := by
              ext <;> simp [q₀, refreshMap_fst, refreshMap_snd]
            have h2 := norm_refreshMap_add_le φ p (Z 0)
            rw [← h1] at h2
            nlinarith only [h2, norm_nonneg p, norm_nonneg (Z 0)]
          have hq1 : 1 + ‖q₁‖ ≤ 2 * (1 + ‖p‖) * (1 + ‖Z 0‖) := by
            have h1 := norm_eJumpStep_le (φ := φ) hδ0 hτ.1 hτ.2 p Z
            have hs1 : ∑ j : Fin 1, ‖Z j‖ = ‖Z 0‖ := by simp
            rw [hs1] at h1
            have h2 : 1 + δ ≤ 2 := by linarith only [hδ1]
            calc 1 + ‖q₁‖ ≤ (1 + δ) * (1 + ‖p‖) * (1 + ‖Z 0‖) := h1
              _ ≤ 2 * (1 + ‖p‖) * (1 + ‖Z 0‖) := by gcongr
          have hmax : 1 + max ‖q₀‖ ‖q₁‖ ≤ 2 * (1 + ‖p‖) * (1 + ‖Z 0‖) := by
            have h0' : 1 + ‖q₀‖ ≤ 2 * (1 + ‖p‖) * (1 + ‖Z 0‖) := by
              nlinarith only [hq0, norm_nonneg p, norm_nonneg (Z 0)]
            rcases le_total ‖q₀‖ ‖q₁‖ with h | h <;> simp [h, h0', hq1]
          have hdiff : ‖q₁ - q₀‖ ≤ δ * (1 + ‖p‖) * (1 + ‖Z 0‖) := by
            have hsnd : q₁.2 = q₀.2 := by
              simp [q₁, q₀, eJumpStep_def, coeffB_def]
            have hfst : ‖q₁.1 - q₀.1‖ ≤ δ * ‖p‖ + δ * ‖Z 0‖ := by
              have heq : q₁.1 - q₀.1 =
                  coeffA φ δ τ • p.2 + Real.sin φ • (aCoeff φ δ τ 1 • Z 0) := by
                simp [q₁, q₀, eJumpStep_def]; abel
              rw [heq]
              refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
              · rw [norm_smul, Real.norm_eq_abs]
                exact mul_le_mul (abs_coeffA_le hδ0 hτ.1 hτ.2) (norm_snd_le_phase p)
                  (norm_nonneg _) hδ0
              · rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs]
                calc |Real.sin φ| * (|aCoeff φ δ τ 1| * ‖Z 0‖)
                    ≤ 1 * (δ * ‖Z 0‖) := by
                      gcongr
                      · exact Real.abs_sin_le_one φ
                      · exact abs_aCoeff_le hδ0 hτ.1 hτ.2 1
                  _ = δ * ‖Z 0‖ := one_mul _
            have hnr : ‖q₁ - q₀‖ = ‖q₁.1 - q₀.1‖ := by
              rw [norm_phase_eq_max]; simp [hsnd]
            rw [hnr]
            refine hfst.trans ?_
            have hmul : ‖p‖ + ‖Z 0‖ ≤ (1 + ‖p‖) * (1 + ‖Z 0‖) := by
              nlinarith only [norm_nonneg p, norm_nonneg (Z 0)]
            calc δ * ‖p‖ + δ * ‖Z 0‖ = δ * (‖p‖ + ‖Z 0‖) := by ring
              _ ≤ δ * ((1 + ‖p‖) * (1 + ‖Z 0‖)) := mul_le_mul_of_nonneg_left hmul hδ0
              _ = _ := by ring
          calc ‖G q₁ - G q₀‖
              ≤ C₁ * (1 + max ‖q₀‖ ‖q₁‖) ^ deg * ‖q₁ - q₀‖ := hmvt
            _ ≤ C₁ * (2 * (1 + ‖p‖) * (1 + ‖Z 0‖)) ^ deg *
                  (δ * (1 + ‖p‖) * (1 + ‖Z 0‖)) := by gcongr
            _ = C₁ * (2 : ℝ) ^ deg * δ * (1 + ‖p‖) ^ (deg + 1) * (1 + ‖Z 0‖) ^ (deg + 1) := by
                rw [mul_pow, mul_pow, pow_succ (1 + ‖p‖), pow_succ (1 + ‖Z 0‖)]; ring
        have hM1_eq : ∫ Z : Fin 1 → EuclideanSpace ℝ (Fin d), (1 + ‖Z 0‖) ^ (deg + 1)
            ∂(eJumpNoiseMeasure d 1) = M1 := by
          dsimp only [M1]
          rw [← map_eval_eJumpNoiseMeasure d 1 0,
            integral_map (measurable_pi_apply 0).aemeasurable (by fun_prop)]
        refine hint_Z_le.trans ?_
        rw [integral_const_mul, hM1_eq]; exact le_of_eq (by ring)
      calc ∫ τ : Fin 1 → ℝ, ‖(∫ Z, G (eJumpStep φ δ τ p Z) ∂eJumpNoiseMeasure d 1) -
              ∫ Z, G (p.1, Real.cos φ • p.2 + Real.sin φ • Z 0) ∂eJumpNoiseMeasure d 1‖
              ∂(orderStatMeasure 1 δ)
          ≤ ∫ _τ : Fin 1 → ℝ, C₁ * (2 : ℝ) ^ deg * M1 * δ * (1 + ‖p‖) ^ (deg + 1)
              ∂(orderStatMeasure 1 δ) :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              (integrable_const _) h_ae_τ
        _ = _ := by simp [measureReal_def]
    have hmc1 : |markovStepOp (eCountCondKernel (d := d) φ δ 1) G p| ≤
        C₀ * (4 : ℝ) ^ deg * (1 + M) * (1 + ‖p‖) ^ deg := by
      have hm := integral_norm_eCountCondKernel_of_poly_le hδ0 1 p hcd.continuous.measurable
        hb₀' (φ := φ)
      rw [abs_of_nonneg hC₀] at hm
      have hnorm_le : |markovStepOp (eCountCondKernel (d := d) φ δ 1) G p| ≤
          ∫ q, ‖G q‖ ∂eCountCondKernel (d := d) φ δ 1 p := by
        rw [markovStepOp_apply, ← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      have h21 : (2 * (1 + δ)) ^ deg ≤ (4 : ℝ) ^ deg :=
        pow_le_pow_left₀ (by positivity) (by linarith only [hδ1]) deg
      calc |markovStepOp (eCountCondKernel (d := d) φ δ 1) G p|
          ≤ C₀ * (2 * (1 + δ)) ^ deg * (1 + ‖p‖) ^ deg *
              (1 + ((1 : ℕ) : ℝ) ^ (deg + 1) * M) :=
            hnorm_le.trans hm
        _ ≤ C₀ * (4 : ℝ) ^ deg * (1 + ‖p‖) ^ deg * (1 + 1 * M) := by
            simp only [Nat.cast_one, one_pow, one_mul]; gcongr
        _ = _ := by ring
    have ht1 : |r * (markovStepOp (eCountCondKernel (d := d) φ δ 1) G p - opR_p)| ≤
        lam * C₁ * (2 : ℝ) ^ deg * M1 * δ ^ 2 * (1 + ‖p‖) ^ (deg + 2) := by
      rw [abs_mul, abs_of_nonneg hr]
      have hp12 : (1 + ‖p‖) ^ (deg + 1) ≤ (1 + ‖p‖) ^ (deg + 2) :=
        pow_le_pow_right₀ (by linarith only [norm_nonneg p]) (Nat.le_succ _)
      calc r * |markovStepOp (eCountCondKernel (d := d) φ δ 1) G p - opR_p|
          ≤ (lam * δ) * (C₁ * (2 : ℝ) ^ deg * M1 * δ * (1 + ‖p‖) ^ (deg + 2)) := by
            gcongr; exact hdiff_1.trans (mul_le_mul_of_nonneg_left hp12 (by positivity))
        _ = _ := by ring
    have ht2 : |(Real.exp (-r) - 1) * r *
        markovStepOp (eCountCondKernel (d := d) φ δ 1) G p| ≤
        lam ^ 2 * C₀ * (4 : ℝ) ^ deg * (1 + M) * δ ^ 2 * (1 + ‖p‖) ^ (deg + 2) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hr]
      have hp02 : (1 + ‖p‖) ^ deg ≤ (1 + ‖p‖) ^ (deg + 2) :=
        pow_le_pow_right₀ (by linarith only [norm_nonneg p]) (Nat.le_add_right deg 2)
      calc |Real.exp (-r) - 1| * r * |markovStepOp (eCountCondKernel (d := d) φ δ 1) G p|
          ≤ (lam * δ) * (lam * δ) *
              (C₀ * (4 : ℝ) ^ deg * (1 + M) * (1 + ‖p‖) ^ (deg + 2)) := by
            gcongr
            · exact abs_exp_neg_sub_one_le hr
            · exact hmc1.trans (mul_le_mul_of_nonneg_left hp02 (by positivity))
        _ = _ := by ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (by dsimp only [K1]; linarith only [ht1, ht2])
  have htail : |∑' k : ℕ, Real.exp (-r) * (r ^ (k + 2) / ((k + 2).factorial : ℝ)) *
      markovStepOp (eCountCondKernel (d := d) φ δ (k + 2)) G p| ≤
      K_t * δ ^ 2 * (1 + ‖p‖) ^ (deg + 2) := by
    have hp02 : (1 + ‖p‖) ^ deg ≤ (1 + ‖p‖) ^ (deg + 2) :=
      pow_le_pow_right₀ (by linarith only [norm_nonneg p]) (Nat.le_add_right deg 2)
    simpa using (hKt δ hδ0 hδ1 p).trans (by gcongr)
  simp only [pow_zero, pow_one, div_one, Nat.factorial_zero, Nat.factorial_one,
    Nat.cast_one, mul_one, hn0]
  have hrw : Real.exp (-r) * G q + Real.exp (-r) * r *
        markovStepOp (eCountCondKernel (d := d) φ δ 1) G p +
      (∑' k : ℕ, Real.exp (-r) * (r ^ (k + 2) / ((k + 2).factorial : ℝ)) *
        markovStepOp (eCountCondKernel (d := d) φ δ (k + 2)) G p) - G p -
      δ * (fderiv ℝ G p (p.2, 0) + lam * (∫ w, G (p.1, Real.cos φ • p.2 + Real.sin φ • w)
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) - G p)) =
      (Real.exp (-r) * G q - G p - (δ * fderiv ℝ G p (p.2, 0) - r * G p)) +
      (Real.exp (-r) * r * markovStepOp (eCountCondKernel (d := d) φ δ 1) G p -
        r * ∫ w, G (p.1, Real.cos φ • p.2 + Real.sin φ • w)
          ∂stdGaussian (EuclideanSpace ℝ (Fin d))) +
      (∑' k : ℕ, Real.exp (-r) * (r ^ (k + 2) / ((k + 2).factorial : ℝ)) *
        markovStepOp (eCountCondKernel (d := d) φ δ (k + 2)) G p) := by
    dsimp only [r]; ring
  rw [hrw]
  have htri : ∀ a b c : ℝ, |a + b + c| ≤ |a| + |b| + |c| := fun a b c ↦
    (abs_add_le _ _).trans (add_le_add (abs_add_le a b) le_rfl)
  refine (htri _ _ _).trans ?_
  linarith only [h_n0, h_n1, htail]

end EKernelExpansions

end Papers.arxiv_2606_13234
