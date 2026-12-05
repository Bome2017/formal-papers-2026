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

public import PaperLib.Probability.MarkovProcess.PoissonSemigroup
public import Papers.arxiv_2606_13234.Defs
public import Papers.arxiv_2606_13234.Integrators
public import Papers.arxiv_2606_13234.LyapunovParams
public import Papers.arxiv_2606_13234.OrderStats

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Quadratic Lyapunov Drift for `[EBE]` and Convex Switching Lifts (`[SEBES]`)

This module formalizes Lemma `lemma_lyapunov_ebe` of A. Sharma, *Switching Hamiltonian Monte
Carlo for sampling from mixture distributions* (`arXiv:2606.13234v1`), establishing the uniform
in-`h` one-step and `K_ε`-step quadratic Lyapunov drift bounds under standard Lean axioms:

1. **One-step `[EBE]` kernel and quadratic integrability**: `ebePhaseKernel`,
   `integral_lyapunovQuad_eKernelPhase_le`, `integrable_ebePhaseKernel_of_quadratic`.
2. **Uniform one-step Lyapunov drift**: `lyapunov_drift_ebe_single` and `lemma_lyapunov_ebe`
   using the explicit parameters `(lyapA, lyapB, lyapC)` from `LyapunovParams`.
3. **Convex-combination switching lift and multi-step bounds**: `lyapunov_drift_of_ebe_convex`
   for `[SEBES]` and iterated `K_ε`-step bounds `lyapunov_drift_pow_le` /
   `lyapunov_drift_pow_le_exp_neg`.

## Source correspondence

`main.tex` (`arXiv:2606.13234v1`):
* Section 4 (lines 460–470, 503–512): Lyapunov function `W`, `LambdaCondition`, and
  `lemma_lyapunov_ebe`.
* Section 6.1 (lines 985–1175): proof of `lemma_lyapunov_ebe` for `[EBE]` and `[SEBES]`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal BigOperators InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2606_13234

/-! ### 1. `[EBE]` Phase Kernel, Integrability, and One-Step Drift -/

section EbeDrift

variable {d : ℕ}

private lemma integral_add4 {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f₁ f₂ f₃ f₄ : α → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) :
    ∫ x, (f₁ x + f₂ x + f₃ x + f₄ x) ∂μ =
      (∫ x, f₁ x ∂μ) + (∫ x, f₂ x ∂μ) + (∫ x, f₃ x ∂μ) + (∫ x, f₄ x ∂μ) := by
  rw [integral_add (f := fun x ↦ f₁ x + f₂ x + f₃ x) (g := f₄) ((h₁.add h₂).add h₃) h₄,
    integral_add (f := fun x ↦ f₁ x + f₂ x) (g := f₃) (h₁.add h₂) h₃, integral_add h₁ h₂]

/-- One-step `[EBE]` Markov kernel on `PhaseSpace d` for potential `U₀`. -/
@[expose] def ebePhaseKernel (U₀ : EuclideanSpace ℝ (Fin d) → ℝ) (lam φ h : ℝ) :
    Kernel (PhaseSpace d) (PhaseSpace d) :=
  (eKernelPhase lam φ (h / 2)) ∘ₖ (bKernelPhase U₀ h) ∘ₖ (eKernelPhase lam φ (h / 2))

/-- Definitional unfolding of `ebePhaseKernel`. -/
theorem ebePhaseKernel_def (U₀ : EuclideanSpace ℝ (Fin d) → ℝ) (lam φ h : ℝ) :
    ebePhaseKernel (d := d) U₀ lam φ h =
      (eKernelPhase lam φ (h / 2)) ∘ₖ (bKernelPhase U₀ h) ∘ₖ (eKernelPhase lam φ (h / 2)) := rfl

/-- `ebePhaseKernel U₀ lam φ h` is a Markov kernel. -/
instance instIsMarkovKernelEbePhaseKernel (U₀ : EuclideanSpace ℝ (Fin d) → ℝ) (lam φ h : ℝ) :
    IsMarkovKernel (ebePhaseKernel (d := d) U₀ lam φ h) := by
  rw [ebePhaseKernel_def]; infer_instance

private lemma integrable_orderStat_of_ae_bound {n : ℕ} {t B : ℝ} (ht : 0 ≤ t)
    {f : (Fin n → ℝ) → ℝ} (hf : Measurable f)
    (hbnd : ∀ τ : Fin n → ℝ, (∀ j, τ j ∈ Set.Icc 0 t) → Monotone τ → |f τ| ≤ B) :
    Integrable f (orderStatMeasure n t) :=
  Integrable.of_bound hf.aestronglyMeasurable B (by
    filter_upwards [ae_mem_Icc_and_monotone_orderStatMeasure (n := n) ht] with τ hτ
    rw [Real.norm_eq_abs]; exact hbnd τ hτ.1 hτ.2)

private lemma integrable_poisson_of_bound (r : ℝ≥0) {f : ℕ → ℝ} {B : ℝ}
    (hbnd : ∀ n : ℕ, |f n| ≤ B) : Integrable f (poissonMeasure r) :=
  Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable B
    (ae_of_all _ fun n ↦ by rw [Real.norm_eq_abs]; exact hbnd n)

private lemma integrable_coeffA_orderStat (φ : ℝ) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    Integrable (fun τ : Fin n → ℝ ↦ coeffA φ t τ) (orderStatMeasure n t) :=
  integrable_orderStat_of_ae_bound ht (measurable_coeffA φ t n)
    fun _ h1 h2 ↦ abs_coeffA_le (φ := φ) ht h1 h2

private lemma integrable_coeffA_sq_orderStat (φ : ℝ) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    Integrable (fun τ : Fin n → ℝ ↦ (coeffA φ t τ) ^ 2) (orderStatMeasure n t) :=
  integrable_orderStat_of_ae_bound ht ((measurable_coeffA φ t n).pow_const 2) fun τ h1 h2 ↦ by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_coeffA_le (φ := φ) ht h1 h2) 2

private lemma integrable_sigmaXX_orderStat (φ : ℝ) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    Integrable (fun τ : Fin n → ℝ ↦ sigmaXX φ t τ) (orderStatMeasure n t) :=
  integrable_orderStat_of_ae_bound ht (measurable_sigmaXX φ t n) fun τ h1 h2 ↦ by
    rw [abs_of_nonneg (sigmaXX_nonneg (φ := φ) (t := t) τ)]; exact sigmaXX_le ht h1 h2

private lemma abs_coeffB_le_one (φ : ℝ) (n : ℕ) : |coeffB φ n| ≤ 1 := by
  rw [coeffB_def, abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one φ)

private lemma coeffB_sq_le_one (φ : ℝ) (n : ℕ) : (coeffB φ n) ^ 2 ≤ 1 := by
  calc (coeffB φ n) ^ 2 = |coeffB φ n| ^ 2 := (sq_abs _).symm
    _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_coeffB_le_one φ n) 2
    _ = 1 := one_pow 2

private lemma abs_lyapunovQuad_le (a b c : ℝ) (q : PhaseSpace d) :
    |lyapunovQuad a b c q| ≤ (max |a| |b| + |c| / 2) * (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) := by
  rw [lyapunovQuad_apply]
  have h1 : |a * ‖q.1‖ ^ 2 + b * ‖q.2‖ ^ 2 + c * ⟪q.1, q.2⟫_ℝ| ≤
      |a| * ‖q.1‖ ^ 2 + |b| * ‖q.2‖ ^ 2 + |c| * (‖q.1‖ * ‖q.2‖) := by
    calc _ ≤ |a * ‖q.1‖ ^ 2 + b * ‖q.2‖ ^ 2| + |c * ⟪q.1, q.2⟫_ℝ| := abs_add_le _ _
      _ ≤ |a * ‖q.1‖ ^ 2| + |b * ‖q.2‖ ^ 2| + |c * ⟪q.1, q.2⟫_ℝ| := by
          gcongr; exact abs_add_le _ _
      _ = |a| * ‖q.1‖ ^ 2 + |b| * ‖q.2‖ ^ 2 + |c| * |⟪q.1, q.2⟫_ℝ| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖q.1‖),
            abs_of_nonneg (sq_nonneg ‖q.2‖)]
      _ ≤ _ := by gcongr; exact abs_real_inner_le_norm q.1 q.2
  have h2 : ‖q.1‖ * ‖q.2‖ ≤ (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖q.1‖ - ‖q.2‖)]
  have ha := mul_le_mul_of_nonneg_right (le_max_left |a| |b|) (sq_nonneg ‖q.1‖)
  have hb := mul_le_mul_of_nonneg_right (le_max_right |a| |b|) (sq_nonneg ‖q.2‖)
  have hc := mul_le_mul_of_nonneg_left h2 (abs_nonneg c)
  have hnn : 0 ≤ max |a| |b| + |c| / 2 := by positivity
  nlinarith

private lemma abs_lyapunovW_le (a b c : ℝ) (q : PhaseSpace d) :
    |lyapunovW a b c q| ≤ (1 + max |a| |b| + |c| / 2) * (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) := by
  rw [lyapunovW_apply]
  have hq := abs_lyapunovQuad_le a b c q
  have h1 := (abs_add_le (1 : ℝ) (lyapunovQuad a b c q)).trans_eq (by rw [abs_one])
  have h2 : (1 : ℝ) ≤ 1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := by
    nlinarith [sq_nonneg ‖q.1‖, sq_nonneg ‖q.2‖]
  nlinarith [le_max_left |a| |b|, abs_nonneg c]

private lemma integral_lyapunovQuad_eCountCondKernel_le (a b c : ℝ) {φ t : ℝ}
    (ht0 : 0 ≤ t) (hsin : 0 ≤ Real.sin φ) (n : ℕ) (p : PhaseSpace d) :
    ∫ q, lyapunovQuad a b c q ∂eCountCondKernel (d := d) φ t n p ≤
      a * ‖p.1‖ ^ 2 +
        (a * (∫ τ, (coeffA φ t τ) ^ 2 ∂orderStatMeasure n t) + b * (coeffB φ n) ^ 2 +
          c * (∫ τ, coeffA φ t τ * coeffB φ n ∂orderStatMeasure n t)) * ‖p.2‖ ^ 2 +
        (2 * a * (∫ τ, coeffA φ t τ ∂orderStatMeasure n t) + c * coeffB φ n) * ⟪p.1, p.2⟫_ℝ +
        (max |a| |b| + |c| / 2) * (d : ℝ) * (∫ τ, ((Real.sin φ) ^ 2 * sigmaXX φ t τ +
          (1 - (Real.cos φ) ^ (2 * n))) ∂orderStatMeasure n t) := by
  let Mq : ℝ := max |a| |b| + |c| / 2
  have hcnt_int := integrable_eCountCondKernel_of_quadratic (d := d) (φ := φ) ht0 n p
    (measurable_lyapunovQuad a b c) (abs_lyapunovQuad_le a b c)
  rw [← markovStepOp_apply,
    markovStepOp_eCountCondKernel_eq_integral_cholesky hsin t n p hcnt_int]
  let κτ : Kernel (Fin n → ℝ) (PhaseSpace d) :=
    ⟨fun τ ↦ eCholeskyCondKernel (d := d) φ t τ p, by
      rw [show (fun τ : Fin n → ℝ ↦ eCholeskyCondKernel (d := d) φ t τ p) =
          fun τ ↦ eJumpCondKernel (d := d) φ t τ p from
        funext fun τ ↦ DFunLike.congr_fun (eCholeskyCondKernel_eq_eJumpCondKernel hsin t τ) p]
      exact measurable_eJumpCondKernel_curried φ t n p⟩
  have heq_int (τ : Fin n → ℝ) :
      ∫ ξ, lyapunovQuad a b c (eCholeskyStep φ t τ p ξ) ∂eCholeskyNoiseMeasure d =
        ∫ q, lyapunovQuad a b c q ∂κτ τ := by
    change _ = ∫ q, lyapunovQuad a b c q ∂eCholeskyCondKernel (d := d) φ t τ p
    rw [eCholeskyCondKernel_apply,
      integral_map _ (measurable_lyapunovQuad a b c).aestronglyMeasurable]
    exact ((measurable_eCholeskyStep (d := d) φ t n).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aemeasurable
  have hmeas_inner : AEStronglyMeasurable (fun τ : Fin n → ℝ ↦
      ∫ ξ : PhaseSpace d, lyapunovQuad a b c (eCholeskyStep φ t τ p ξ)
        ∂eCholeskyNoiseMeasure d) (orderStatMeasure n t) := by
    simp_rw [heq_int]
    exact (measurable_lyapunovQuad a b c).stronglyMeasurable.integral_kernel.aestronglyMeasurable
  have hle_tau : Integrable (fun τ : Fin n → ℝ ↦
      ∫ ξ, lyapunovQuad a b c (eCholeskyStep φ t τ p ξ) ∂eCholeskyNoiseMeasure d)
      (orderStatMeasure n t) := by
    rw [eCountCondKernel_apply] at hcnt_int
    have hbind := (Measure.integrable_bind_iff (measurable_eJumpCondKernel_curried φ t n p)
      (measurable_lyapunovQuad a b c).aestronglyMeasurable).mp hcnt_int
    refine hbind.2.mono' hmeas_inner ?_
    filter_upwards [hbind.1] with τ _
    have heq1 : ∫ ξ, lyapunovQuad a b c (eCholeskyStep φ t τ p ξ) ∂eCholeskyNoiseMeasure d =
        ∫ q, lyapunovQuad a b c q ∂eJumpCondKernel (d := d) φ t τ p := by
      rw [heq_int]; change ∫ q, _ ∂eCholeskyCondKernel (d := d) φ t τ p = _
      rw [eCholeskyCondKernel_eq_eJumpCondKernel hsin]
    rw [heq1]; exact norm_integral_le_integral_norm _
  have hdet (τ : Fin n → ℝ) :
      lyapunovQuad a b c (p.1 + coeffA φ t τ • p.2, coeffB φ n • p.2) =
        a * ‖p.1‖ ^ 2 +
          (a * (coeffA φ t τ) ^ 2 + b * (coeffB φ n) ^ 2 + c * (coeffA φ t τ * coeffB φ n)) *
            ‖p.2‖ ^ 2 +
          (2 * a * coeffA φ t τ + c * coeffB φ n) * ⟪p.1, p.2⟫_ℝ := by
    simp only [lyapunovQuad_apply, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
      inner_add_left, real_inner_smul_left, real_inner_smul_right, mul_pow, sq_abs,
      real_inner_self_eq_norm_sq]; ring
  have hA := integrable_coeffA_orderStat φ ht0 n
  have hA2 := integrable_coeffA_sq_orderStat φ ht0 n
  have hI2 : Integrable (fun τ : Fin n → ℝ ↦
      (a * (coeffA φ t τ) ^ 2 + b * (coeffB φ n) ^ 2 + c * (coeffA φ t τ * coeffB φ n)) *
        ‖p.2‖ ^ 2) (orderStatMeasure n t) :=
    (((hA2.const_mul a).add (integrable_const _)).add
      ((hA.mul_const (coeffB φ n)).const_mul c)).mul_const (‖p.2‖ ^ 2)
  have hI3 : Integrable (fun τ : Fin n → ℝ ↦
      (2 * a * coeffA φ t τ + c * coeffB φ n) * ⟪p.1, p.2⟫_ℝ) (orderStatMeasure n t) :=
    ((hA.const_mul (2 * a)).add (integrable_const _)).mul_const ⟪p.1, p.2⟫_ℝ
  have hI4 : Integrable (fun τ : Fin n → ℝ ↦
      Mq * (d : ℝ) * ((Real.sin φ) ^ 2 * sigmaXX φ t τ + (1 - (Real.cos φ) ^ (2 * n))))
      (orderStatMeasure n t) :=
    (((integrable_sigmaXX_orderStat φ ht0 n).const_mul _).add
      (integrable_const _)).const_mul (Mq * (d : ℝ))
  have hdom_tau : Integrable (fun τ : Fin n → ℝ ↦
      lyapunovQuad a b c (p.1 + coeffA φ t τ • p.2, coeffB φ n • p.2) +
        Mq * (d : ℝ) * ((Real.sin φ) ^ 2 * sigmaXX φ t τ +
          (1 - (Real.cos φ) ^ (2 * n)))) (orderStatMeasure n t) := by
    simp_rw [hdet]; exact (((integrable_const _).add hI2).add hI3).add hI4
  refine (integral_mono hle_tau hdom_tau fun τ ↦
    integral_lyapunovQuad_eCholeskyStep_le a b c φ t τ p).trans_eq ?_
  simp_rw [hdet]
  rw [integral_add4 _ (integrable_const _) hI2 hI3 hI4, integral_const, probReal_univ, one_smul,
    integral_mul_const, integral_mul_const, integral_const_mul,
    integral_add (f := fun τ ↦ a * (coeffA φ t τ) ^ 2 + b * (coeffB φ n) ^ 2)
      ((hA2.const_mul a).add (integrable_const _)) ((hA.mul_const (coeffB φ n)).const_mul c),
    integral_add (f := fun τ ↦ a * (coeffA φ t τ) ^ 2) (hA2.const_mul a) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_add (f := fun τ ↦ 2 * a * coeffA φ t τ) (hA.const_mul (2 * a)) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul]

private lemma abs_orderStat_coeffA_le (φ : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (n : ℕ) :
    |∫ τ, coeffA φ t τ ∂orderStatMeasure n t| ≤ t :=
  (abs_integral_le_integral_abs).trans ((integral_mono_ae
    (integrable_coeffA_orderStat φ ht0 n).abs (integrable_const t) (by
      filter_upwards [ae_mem_Icc_and_monotone_orderStatMeasure (n := n) ht0] with τ hτ
      exact abs_coeffA_le (φ := φ) ht0 hτ.1 hτ.2)).trans_eq (by simp))

private lemma integrable_eA_poisson (r : ℝ≥0) (φ : ℝ) {t : ℝ} (ht0 : 0 ≤ t) :
    Integrable (fun n : ℕ ↦ ∫ τ, coeffA φ t τ ∂orderStatMeasure n t) (poissonMeasure r) :=
  integrable_poisson_of_bound r (abs_orderStat_coeffA_le φ ht0)

private lemma integrable_eA2_poisson (r : ℝ≥0) (φ : ℝ) {t : ℝ} (ht0 : 0 ≤ t) :
    Integrable (fun n : ℕ ↦ ∫ τ, (coeffA φ t τ) ^ 2 ∂orderStatMeasure n t) (poissonMeasure r) :=
  integrable_poisson_of_bound r (B := t ^ 2) fun n ↦ by
    rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact orderStatExp_coeffA_sq_le φ ht0 n

private lemma integrable_eB2_poisson (r : ℝ≥0) (φ : ℝ) :
    Integrable (fun n : ℕ ↦ (coeffB φ n) ^ 2) (poissonMeasure r) :=
  integrable_poisson_of_bound r (B := 1) fun n ↦ by
    rw [abs_of_nonneg (sq_nonneg _)]; exact coeffB_sq_le_one φ n

/-- Master `E`-step quadratic expectation bound for `lyapunovQuad a b c` under
`eKernelPhase lam φ t`. -/
theorem integral_lyapunovQuad_eKernelPhase_le (a b c : ℝ) {lam φ t : ℝ}
    (hlam : 0 ≤ lam) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hsin : 0 ≤ Real.sin φ)
    (p : PhaseSpace d) :
    ∫ q, lyapunovQuad a b c q ∂(eKernelPhase (d := d) lam φ t p) ≤
      lyapunovQuad a
        (a * (∫ n : ℕ, (∫ τ, (coeffA φ t τ) ^ 2 ∂(orderStatMeasure n t))
            ∂(poissonMeasure (lam * t).toNNReal)) +
          b * (∫ n : ℕ, (coeffB φ n) ^ 2 ∂(poissonMeasure (lam * t).toNNReal)) +
          c * (∫ n : ℕ, (∫ τ, coeffA φ t τ * coeffB φ n ∂(orderStatMeasure n t))
            ∂(poissonMeasure (lam * t).toNNReal)))
        (2 * a * (∫ n : ℕ, (∫ τ, coeffA φ t τ ∂(orderStatMeasure n t))
            ∂(poissonMeasure (lam * t).toNNReal)) +
          c * (∫ n : ℕ, coeffB φ n ∂(poissonMeasure (lam * t).toNNReal)))
        p +
        (max |a| |b| + |c| / 2) * (2 * (d : ℝ) * lam * t) := by
  let r : ℝ≥0 := (lam * t).toNNReal
  have hr_eq : r = ⟨lam * t, mul_nonneg hlam ht0⟩ := by
    ext; exact Real.coe_toNNReal _ (mul_nonneg hlam ht0)
  let Mq : ℝ := max |a| |b| + |c| / 2
  have hMq : 0 ≤ Mq := by positivity
  have hint_full : Integrable (lyapunovQuad (d := d) a b c) (eKernelPhase lam φ t p) :=
    integrable_eKernelPhase_of_quadratic ht0 p (measurable_lyapunovQuad a b c)
      (abs_lyapunovQuad_le a b c)
  rw [eKernelPhase_apply] at hint_full ⊢
  rw [Measure.integral_bind Measurable.of_discrete.aemeasurable hint_full]
  have hint_eA := integrable_eA_poisson r φ ht0
  have hint_eA2 := integrable_eA2_poisson r φ ht0
  have hint_eB := integrable_poisson_of_bound r (abs_coeffB_le_one φ)
  have hint_eB2 := integrable_eB2_poisson r φ
  have hint_eAB : Integrable (fun n : ℕ ↦ ∫ τ, coeffA φ t τ * coeffB φ n ∂orderStatMeasure n t)
      (poissonMeasure r) := integrable_poisson_of_bound r (B := t) fun n ↦
    (abs_integral_le_integral_abs).trans ((integral_mono_ae
      ((integrable_coeffA_orderStat φ ht0 n).mul_const _).abs (integrable_const t) (by
        filter_upwards [ae_mem_Icc_and_monotone_orderStatMeasure (n := n) ht0] with τ hτ
        rw [abs_mul]
        calc |coeffA φ t τ| * |coeffB φ n| ≤ t * 1 :=
              mul_le_mul (abs_coeffA_le (φ := φ) ht0 hτ.1 hτ.2) (abs_coeffB_le_one φ n)
                (abs_nonneg _) ht0
          _ = t := mul_one t)).trans_eq (by simp))
  have hint_tr_n : Integrable (fun n : ℕ ↦ ∫ τ,
      ((Real.sin φ) ^ 2 * sigmaXX φ t τ + (1 - (Real.cos φ) ^ (2 * n))) ∂orderStatMeasure n t)
      (poissonMeasure r) := by
    have hnat : Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure r) := by
      simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r zero_le_one
    refine ((hnat.mul_const (t ^ 2)).add (integrable_const 2)).mono'
      Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun n ↦ ?_)
    have hpow : (Real.cos φ) ^ (2 * n) ≤ 1 := by
      rw [pow_mul]; exact pow_le_one₀ (sq_nonneg _) (by nlinarith [Real.sin_sq_add_cos_sq φ])
    rw [Real.norm_of_nonneg (integral_nonneg fun τ ↦ add_nonneg
      (mul_nonneg (sq_nonneg _) (sigmaXX_nonneg (φ := φ) (t := t) τ)) (sub_nonneg.mpr hpow))]
    have hti : Integrable (fun τ : Fin n → ℝ ↦
        (Real.sin φ) ^ 2 * sigmaXX φ t τ + (1 - (Real.cos φ) ^ (2 * n))) (orderStatMeasure n t) :=
      ((integrable_sigmaXX_orderStat φ ht0 n).const_mul _).add (integrable_const _)
    refine (integral_mono_ae hti (integrable_const ((n : ℝ) * t ^ 2 + 2)) (by
      filter_upwards [ae_mem_Icc_and_monotone_orderStatMeasure (n := n) ht0] with τ hτ
      have hs1 : (Real.sin φ) ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq φ]
      have hc1 : -1 ≤ (Real.cos φ) ^ (2 * n) := by
        have habs : |(Real.cos φ) ^ (2 * n)| ≤ 1 := by
          rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one φ)
        linarith [(abs_le.mp habs).1]
      nlinarith [sigmaXX_nonneg (φ := φ) (t := t) τ, sigmaXX_le ht0 (φ := φ) hτ.1 hτ.2])).trans_eq
        (by simp)
  have hN2 : Integrable (fun n : ℕ ↦
      (a * (∫ τ, (coeffA φ t τ) ^ 2 ∂orderStatMeasure n t) + b * (coeffB φ n) ^ 2 +
        c * (∫ τ, coeffA φ t τ * coeffB φ n ∂orderStatMeasure n t)) * ‖p.2‖ ^ 2)
      (poissonMeasure r) :=
    (((hint_eA2.const_mul a).add (hint_eB2.const_mul b)).add
      (hint_eAB.const_mul c)).mul_const (‖p.2‖ ^ 2)
  have hN3 : Integrable (fun n : ℕ ↦
      (2 * a * (∫ τ, coeffA φ t τ ∂orderStatMeasure n t) + c * coeffB φ n) * ⟪p.1, p.2⟫_ℝ)
      (poissonMeasure r) :=
    ((hint_eA.const_mul (2 * a)).add (hint_eB.const_mul c)).mul_const ⟪p.1, p.2⟫_ℝ
  have hN4 : Integrable (fun n : ℕ ↦
      Mq * (d : ℝ) * ∫ τ, ((Real.sin φ) ^ 2 * sigmaXX φ t τ + (1 - (Real.cos φ) ^ (2 * n)))
        ∂orderStatMeasure n t) (poissonMeasure r) :=
    hint_tr_n.const_mul (Mq * (d : ℝ))
  have hint_lhs : Integrable (fun n : ℕ ↦ ∫ q, lyapunovQuad a b c q ∂eCountCondKernel φ t n p)
      (poissonMeasure r) :=
    ((Measure.integrable_bind_iff Measurable.of_discrete
      (measurable_lyapunovQuad a b c).aestronglyMeasurable).mp hint_full).2.mono'
      Measurable.of_discrete.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ norm_integral_le_integral_norm _)
  have hdom_n : Integrable (fun n : ℕ ↦
      a * ‖p.1‖ ^ 2 +
        (a * (∫ τ, (coeffA φ t τ) ^ 2 ∂orderStatMeasure n t) + b * (coeffB φ n) ^ 2 +
          c * (∫ τ, coeffA φ t τ * coeffB φ n ∂orderStatMeasure n t)) * ‖p.2‖ ^ 2 +
        (2 * a * (∫ τ, coeffA φ t τ ∂orderStatMeasure n t) + c * coeffB φ n) * ⟪p.1, p.2⟫_ℝ +
        Mq * (d : ℝ) * ∫ τ, ((Real.sin φ) ^ 2 * sigmaXX φ t τ + (1 - (Real.cos φ) ^ (2 * n)))
          ∂orderStatMeasure n t) (poissonMeasure r) :=
    (((integrable_const _).add hN2).add hN3).add hN4
  refine (integral_mono hint_lhs hdom_n
    (fun n ↦ integral_lyapunovQuad_eCountCondKernel_le a b c ht0 hsin n p)).trans ?_
  rw [integral_add4 _ (integrable_const _) hN2 hN3 hN4,
    integral_const, probReal_univ, one_smul, integral_mul_const, integral_mul_const,
    integral_const_mul,
    integral_add (f := fun n ↦ a * (∫ τ, (coeffA φ t τ) ^ 2 ∂orderStatMeasure n t) +
      b * (coeffB φ n) ^ 2) ((hint_eA2.const_mul a).add (hint_eB2.const_mul b))
      (hint_eAB.const_mul c),
    integral_add (f := fun n ↦ a * (∫ τ, (coeffA φ t τ) ^ 2 ∂orderStatMeasure n t))
      (hint_eA2.const_mul a) (hint_eB2.const_mul b),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_add (f := fun n ↦ 2 * a * (∫ τ, coeffA φ t τ ∂orderStatMeasure n t))
      (hint_eA.const_mul (2 * a)) (hint_eB.const_mul c),
    integral_const_mul, integral_const_mul, lyapunovQuad_apply]
  have hmul := mul_le_mul_of_nonneg_left
    (hr_eq ▸ poissonExp_traceFactor_le hlam ht0 ht1 φ) (mul_nonneg hMq (Nat.cast_nonneg d))
  change _ ≤ a * ‖p.1‖ ^ 2 + (a * _ + b * _ + c * _) * ‖p.2‖ ^ 2 +
    (2 * a * _ + c * _) * ⟪p.1, p.2⟫_ℝ + Mq * (2 * (d : ℝ) * lam * t)
  linarith

private theorem integral_norm_quad_eKernelPhase_le {lam φ t : ℝ}
    (hlam : 0 ≤ lam) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hsin : 0 ≤ Real.sin φ) (p : PhaseSpace d) :
    ∫ q, lyapunovQuad 1 1 0 q ∂(eKernelPhase (d := d) lam φ t p) ≤
      (1 + t ^ 2 + t) * lyapunovQuad 1 1 0 p + 2 * (d : ℝ) * lam * t := by
  have h := integral_lyapunovQuad_eKernelPhase_le (d := d) 1 1 0 hlam ht0 ht1 hsin p
  let r : ℝ≥0 := (lam * t).toNNReal
  have heA2 : ∫ n : ℕ, ∫ τ, (coeffA φ t τ) ^ 2 ∂orderStatMeasure n t ∂poissonMeasure r ≤ t ^ 2 :=
    (integral_mono (integrable_eA2_poisson r φ ht0)
      (integrable_const _) (orderStatExp_coeffA_sq_le φ ht0)).trans_eq (by simp)
  have heB2 : ∫ n : ℕ, (coeffB φ n) ^ 2 ∂poissonMeasure r ≤ 1 :=
    (integral_mono (integrable_eB2_poisson r φ)
      (integrable_const _) (coeffB_sq_le_one φ)).trans_eq (by simp)
  have heA_abs : |∫ n : ℕ, ∫ τ, coeffA φ t τ ∂orderStatMeasure n t ∂poissonMeasure r| ≤ t :=
    (abs_integral_le_integral_abs).trans ((integral_mono (integrable_eA_poisson r φ ht0).abs
      (integrable_const t) (abs_orderStat_coeffA_le φ ht0)).trans_eq (by simp))
  have hcs : 2 * (∫ n : ℕ, ∫ τ, coeffA φ t τ ∂orderStatMeasure n t ∂poissonMeasure r) *
      ⟪p.1, p.2⟫_ℝ ≤ t * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
    have h1 : (∫ n : ℕ, ∫ τ, coeffA φ t τ ∂orderStatMeasure n t ∂poissonMeasure r) *
        ⟪p.1, p.2⟫_ℝ ≤ t * (‖p.1‖ * ‖p.2‖) :=
      ((le_abs_self _).trans_eq (abs_mul _ _)).trans
        (mul_le_mul heA_abs (abs_real_inner_le_norm p.1 p.2) (abs_nonneg _) ht0)
    have h2 : 2 * (‖p.1‖ * ‖p.2‖) ≤ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
      nlinarith [sq_nonneg (‖p.1‖ - ‖p.2‖)]
    nlinarith
  simp only [lyapunovQuad_apply, one_mul, zero_mul, add_zero, abs_one, abs_zero, max_self,
    zero_div] at h ⊢
  nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]

/-- Quadratic integrability under the full one-step `[EBE]` kernel `ebePhaseKernel` whenever
`‖∇U₀(x)‖² ≤ L₁ ‖x‖² + L₂` and `0 ≤ lam`, `0 ≤ h ≤ 2`, `0 ≤ sin φ`. -/
theorem integrable_ebePhaseKernel_of_quadratic
    {U₀ : EuclideanSpace ℝ (Fin d) → ℝ} {L₁ L₂ lam φ h : ℝ}
    (hlam : 0 ≤ lam) (hh0 : 0 ≤ h) (hh2 : h ≤ 2) (hsin : 0 ≤ Real.sin φ)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hgrad : ∀ x, ‖gradient U₀ x‖ ^ 2 ≤ L₁ * ‖x‖ ^ 2 + L₂)
    (p : PhaseSpace d) {f : PhaseSpace d → ℝ} (hf_meas : Measurable f)
    {C : ℝ} (hf_bound : ∀ q : PhaseSpace d, |f q| ≤ C * (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) :
    Integrable f (ebePhaseKernel (d := d) U₀ lam φ h p) := by
  have ht0 : 0 ≤ h / 2 := by linarith
  have ht1 : h / 2 ≤ 1 := by linarith
  let η : Kernel (PhaseSpace d) (PhaseSpace d) :=
    (eKernelPhase lam φ (h / 2)) ∘ₖ (bKernelPhase U₀ h)
  have hη_eq (q : PhaseSpace d) : η q = eKernelPhase lam φ (h / 2) (bStep U₀ h q) := by
    rw [Kernel.comp_apply, bKernelPhase_apply,
      Measure.dirac_bind (eKernelPhase lam φ (h / 2)).measurable]
  rw [ebePhaseKernel_def, integrable_comp_iff hf_meas.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun q ↦ ?_, ?_⟩
  · rw [hη_eq]; exact integrable_eKernelPhase_of_quadratic ht0 (bStep U₀ h q) hf_meas hf_bound
  · have hmeas_int : Measurable (fun q : PhaseSpace d ↦ ∫ y, ‖f y‖ ∂η q) :=
      hf_meas.norm.stronglyMeasurable.integral_kernel.measurable
    let K_e : ℝ := 1 + (h / 2) ^ 2 + h / 2
    let C_b : ℝ := |C| * (1 + K_e * (2 + 2 * h ^ 2 * L₁ + 2 * h ^ 2 * L₂) +
      2 * (d : ℝ) * lam * (h / 2))
    refine integrable_eKernelPhase_of_quadratic ht0 p hmeas_int (C := C_b) fun q ↦ ?_
    change |∫ y, ‖f y‖ ∂η q| ≤ _
    rw [hη_eq, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hint_norm := (integrable_eKernelPhase_of_quadratic (lam := lam) (φ := φ)
      ht0 (bStep U₀ h q) hf_meas hf_bound).norm
    have hint_g : Integrable (fun y : PhaseSpace d ↦ |C| * (1 + lyapunovQuad 1 1 0 y))
        (eKernelPhase lam φ (h / 2) (bStep U₀ h q)) :=
      ((integrable_const _).add (integrable_eKernelPhase_of_quadratic ht0 (bStep U₀ h q)
        (measurable_lyapunovQuad 1 1 0) (abs_lyapunovQuad_le 1 1 0))).const_mul _
    have hV_step := integral_norm_quad_eKernelPhase_le (d := d) hlam ht0 ht1 hsin (bStep U₀ h q)
    have hb_norm : lyapunovQuad 1 1 0 (bStep U₀ h q) ≤
        (2 + 2 * h ^ 2 * L₁ + 2 * h ^ 2 * L₂) * (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) := by
      rw [bStep_def, lyapunovQuad_apply]; dsimp only; simp only [one_mul, zero_mul, add_zero]
      have hle := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le q.2 (h • gradient U₀ q.1)) 2
      rw [norm_smul, Real.norm_of_nonneg hh0] at hle
      have hsq : ‖q.2 - h • gradient U₀ q.1‖ ^ 2 ≤
          2 * ‖q.2‖ ^ 2 + 2 * h ^ 2 * ‖gradient U₀ q.1‖ ^ 2 := by
        nlinarith [sq_nonneg (‖q.2‖ - h * ‖gradient U₀ q.1‖)]
      have hg := hgrad q.1
      have hgrow : 2 * h ^ 2 * (L₁ * ‖q.1‖ ^ 2 + L₂) ≤
          (2 * h ^ 2 * L₁ + 2 * h ^ 2 * L₂) * (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) := by
        have hc1 : 0 ≤ 2 * h ^ 2 * L₁ := by positivity
        have hc2 : 0 ≤ 2 * h ^ 2 * L₂ := by positivity
        nlinarith [sq_nonneg ‖q.1‖, sq_nonneg ‖q.2‖]
      nlinarith [sq_nonneg ‖q.1‖, sq_nonneg ‖q.2‖]
    calc ∫ y, ‖f y‖ ∂eKernelPhase lam φ (h / 2) (bStep U₀ h q)
        ≤ ∫ y, |C| * (1 + lyapunovQuad 1 1 0 y)
            ∂eKernelPhase lam φ (h / 2) (bStep U₀ h q) :=
          integral_mono hint_norm hint_g fun y ↦ by
            rw [Real.norm_eq_abs, lyapunovQuad_apply]
            have h1 : 1 * ‖y.1‖ ^ 2 + 1 * ‖y.2‖ ^ 2 + 0 * ⟪y.1, y.2⟫_ℝ =
                ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2 := by ring
            rw [h1, ← add_assoc]
            exact (hf_bound y).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
      _ = |C| * (1 + ∫ y, lyapunovQuad 1 1 0 y
            ∂eKernelPhase lam φ (h / 2) (bStep U₀ h q)) := by
          rw [integral_const_mul, integral_add (integrable_const _)
            (integrable_eKernelPhase_of_quadratic ht0 _ (measurable_lyapunovQuad 1 1 0)
              (abs_lyapunovQuad_le 1 1 0)), integral_const, probReal_univ, one_smul]
      _ ≤ |C| * (1 + K_e * lyapunovQuad 1 1 0 (bStep U₀ h q) + 2 * (d : ℝ) * lam * (h / 2)) := by
          rw [add_assoc (1 : ℝ)]
          exact mul_le_mul_of_nonneg_left (add_le_add_right hV_step 1) (abs_nonneg C)
      _ ≤ C_b * (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) := by
          have hKe : 0 ≤ K_e := by dsimp [K_e]; positivity
          have h1 : 1 ≤ 1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := by
            nlinarith [sq_nonneg ‖q.1‖, sq_nonneg ‖q.2‖]
          dsimp [C_b]; rw [mul_assoc |C|]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg C)
          have h2 := mul_le_mul_of_nonneg_left hb_norm hKe
          rw [lyapunovQuad_apply] at h2
          have h3 : 2 * (d : ℝ) * lam * (h / 2) ≤
              2 * (d : ℝ) * lam * (h / 2) * (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) :=
            le_mul_of_one_le_right (by positivity) h1
          linarith

private lemma bStep_lyapunovQuad_le
    {U₀ : EuclideanSpace ℝ (Fin d) → ℝ} {L₁ L₂ κ ℓ h a k₁ k₂ ups : ℝ}
    (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (hh : 0 ≤ h) (hups : 0 < ups)
    (hgrad : ∀ x, ‖gradient U₀ x‖ ^ 2 ≤ L₁ * ‖x‖ ^ 2 + L₂)
    (hdis : ∀ x, -⟪x, gradient U₀ x⟫_ℝ ≤ -κ * ‖x‖ ^ 2 + ℓ)
    (p : PhaseSpace d) :
    lyapunovQuad a k₁ k₂ (bStep U₀ h p) ≤
      lyapunovQuad (a + L₁ * k₁ * h ^ 2 + L₁ * ups⁻¹ * k₁ * h - k₂ * h * κ)
        (k₁ * (1 + h * ups)) k₂ p +
        k₁ * (h ^ 2 + h * ups⁻¹) * L₂ + k₂ * h * max ℓ 0 := by
  rw [bStep_def, lyapunovQuad_apply, lyapunovQuad_apply]; dsimp only
  have hv_sq : ‖p.2 - h • gradient U₀ p.1‖ ^ 2 =
      ‖p.2‖ ^ 2 - 2 * h * ⟪p.2, gradient U₀ p.1⟫_ℝ + h ^ 2 * ‖gradient U₀ p.1‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hh, real_inner_smul_right]; ring
  have hdiv : 2 * ‖p.2‖ * ‖gradient U₀ p.1‖ ≤
      ups * ‖p.2‖ ^ 2 + ups⁻¹ * ‖gradient U₀ p.1‖ ^ 2 := by
    rw [← sub_nonneg]
    calc 0 ≤ ups⁻¹ * (ups * ‖p.2‖ - ‖gradient U₀ p.1‖) ^ 2 := by positivity
      _ = ups * ‖p.2‖ ^ 2 + ups⁻¹ * ‖gradient U₀ p.1‖ ^ 2 -
            2 * ‖p.2‖ * ‖gradient U₀ p.1‖ := by field_simp [hups.ne']; ring
  have hyoung : -2 * h * ⟪p.2, gradient U₀ p.1⟫_ℝ ≤
      h * ups * ‖p.2‖ ^ 2 + h * ups⁻¹ * ‖gradient U₀ p.1‖ ^ 2 := by
    have hcs : -⟪p.2, gradient U₀ p.1⟫_ℝ ≤ ‖p.2‖ * ‖gradient U₀ p.1‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    nlinarith
  have hinner : ⟪p.1, p.2 - h • gradient U₀ p.1⟫_ℝ =
      ⟪p.1, p.2⟫_ℝ + h * (-⟪p.1, gradient U₀ p.1⟫_ℝ) := by
    rw [inner_sub_right, real_inner_smul_right]; ring
  have hg := hgrad p.1
  have hd : -⟪p.1, gradient U₀ p.1⟫_ℝ ≤ -κ * ‖p.1‖ ^ 2 + max ℓ 0 :=
    (hdis p.1).trans (add_le_add_right (le_max_left ℓ 0) _)
  have hv1 : ‖p.2 - h • gradient U₀ p.1‖ ^ 2 ≤
      (1 + h * ups) * ‖p.2‖ ^ 2 + (h ^ 2 + h * ups⁻¹) * (L₁ * ‖p.1‖ ^ 2 + L₂) := by
    have hnn : 0 ≤ h ^ 2 + h * ups⁻¹ := by positivity
    nlinarith
  have hterm1 := mul_le_mul_of_nonneg_left hv1 hk₁
  have hterm2 := mul_le_mul_of_nonneg_left hd (mul_nonneg hk₂ hh)
  rw [hinner]; nlinarith

private lemma poissonExp_bounds_half {L κ lam φ h : ℝ} (hlam_pos : 0 < lam)
    (hh0 : 0 ≤ h) (hlam : LambdaCondition L κ φ lam) :
    let t := h / 2
    let r : ℝ≥0 := (lam * t).toNNReal
    let eA := ∫ n : ℕ, (∫ τ, coeffA φ t τ ∂(orderStatMeasure n t)) ∂(poissonMeasure r)
    let eB := ∫ n : ℕ, coeffB φ n ∂(poissonMeasure r)
    let eB2 := ∫ n : ℕ, (coeffB φ n) ^ 2 ∂(poissonMeasure r)
    let eAB := ∫ n : ℕ, (∫ τ, coeffA φ t τ * coeffB φ n ∂(orderStatMeasure n t))
      ∂(poissonMeasure r)
    let eA2 := ∫ n : ℕ, (∫ τ, (coeffA φ t τ) ^ 2 ∂(orderStatMeasure n t)) ∂(poissonMeasure r)
    (0 ≤ eA ∧ eA ≤ h / 2 ∧ |eA - h / 2| ≤ (lam / 4) * h ^ 2) ∧
      (0 ≤ eB ∧ eB ≤ 1 ∧ |eB - (1 - (lam * (1 - Real.cos φ) / 2) * h)| ≤ (lam ^ 2 / 2) * h ^ 2) ∧
      (0 ≤ eB2 ∧ eB2 ≤ 1 ∧ |eB2 - (1 - (lam * Real.sin φ ^ 2 / 2) * h)| ≤ (lam ^ 2 / 8) * h ^ 2) ∧
      (0 ≤ eAB ∧ eAB ≤ h / 2 ∧ |eAB - h / 2| ≤ (lam / 4) * h ^ 2) ∧
      (0 ≤ eA2 ∧ eA2 ≤ (1 / 4) * h ^ 2) := by
  intro t r eA eB eB2 eAB eA2
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have hcos : 0 ≤ Real.cos φ := hlam.cos_phi_nonneg
  have hr : r = ⟨lam * t, mul_nonneg hlam_pos.le ht0⟩ := by
    ext; exact Real.coe_toNNReal _ (mul_nonneg hlam_pos.le ht0)
  have h_os_poiss {g : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (hm : ∀ n, Measurable (g n))
      (hb : ∀ n τ, (∀ j, τ j ∈ Set.Icc 0 t) → Monotone τ → 0 ≤ g n τ ∧ g n τ ≤ h / 2) :
      0 ≤ (∫ n : ℕ, (∫ τ, g n τ ∂orderStatMeasure n t) ∂poissonMeasure r) ∧
        (∫ n : ℕ, (∫ τ, g n τ ∂orderStatMeasure n t) ∂poissonMeasure r) ≤ h / 2 := by
    have h0 (n : ℕ) : 0 ≤ ∫ τ, g n τ ∂orderStatMeasure n t := integral_nonneg_of_ae (by
      filter_upwards [ae_mem_Icc_and_monotone_orderStatMeasure (n := n) ht0] with τ hτ
      exact (hb n τ hτ.1 hτ.2).1)
    have hle (n : ℕ) : ∫ τ, g n τ ∂orderStatMeasure n t ≤ h / 2 :=
      (integral_mono_ae (integrable_orderStat_of_ae_bound ht0 (hm n) fun τ h1 h2 ↦ by
        rw [abs_of_nonneg (hb n τ h1 h2).1]; exact (hb n τ h1 h2).2) (integrable_const t) (by
        filter_upwards [ae_mem_Icc_and_monotone_orderStatMeasure (n := n) ht0] with τ hτ
        exact (hb n τ hτ.1 hτ.2).2)).trans_eq (by simp [t])
    refine ⟨integral_nonneg h0, (integral_mono (integrable_poisson_of_bound r (B := h / 2)
      fun n ↦ by rw [abs_of_nonneg (h0 n)]; exact hle n) (integrable_const (h / 2)) hle).trans_eq
      (by simp)⟩
  obtain ⟨heA0, heA_le⟩ := h_os_poiss (fun n ↦ measurable_coeffA φ t n)
    fun _ _ h1 h2 ↦ coeffA_mem_Icc ht0 hcos h1 h2
  have heA_err : |eA - h / 2| ≤ (lam / 4) * h ^ 2 := by
    have hsub := abs_poissonExp_coeffA_sub_self hlam_pos.le ht0 φ
    rw [← hr] at hsub; exact hsub.trans_eq (by dsimp [t]; ring)
  have heB_le : eB ≤ 1 := (integral_mono (integrable_poisson_of_bound r (abs_coeffB_le_one φ))
    (integrable_const 1) (coeffB_le_one φ)).trans_eq (by simp)
  have heB_err : |eB - (1 - (lam * (1 - Real.cos φ) / 2) * h)| ≤ (lam ^ 2 / 2) * h ^ 2 := by
    have hsub := abs_poissonExp_coeffB_sub_linear_le hlam_pos.le ht0 φ; rw [← hr] at hsub
    simpa [t, show lam * (1 - Real.cos φ) * (h / 2) = (lam * (1 - Real.cos φ) / 2) * h by ring,
      show 2 * lam ^ 2 * (h / 2) ^ 2 = (lam ^ 2 / 2) * h ^ 2 by ring] using hsub
  have heB2_le : eB2 ≤ 1 := (integral_mono (integrable_poisson_of_bound r (B := 1) fun n ↦ by
    rw [abs_of_nonneg (sq_nonneg _)]; exact coeffB_sq_le_one φ n)
    (integrable_const 1) (coeffB_sq_le_one φ)).trans_eq (by simp)
  have heB2_err : |eB2 - (1 - (lam * Real.sin φ ^ 2 / 2) * h)| ≤ (lam ^ 2 / 8) * h ^ 2 := by
    have hsub := abs_poissonExp_coeffB_sq_sub_linear hlam_pos.le ht0 φ; rw [← hr] at hsub
    simpa [t, show lam * Real.sin φ ^ 2 * (h / 2) = (lam * Real.sin φ ^ 2 / 2) * h by ring,
      show (lam ^ 2 / 2) * (h / 2) ^ 2 = (lam ^ 2 / 8) * h ^ 2 by ring] using hsub
  obtain ⟨heAB0, heAB_le⟩ := h_os_poiss (fun n ↦ (measurable_coeffA φ t n).mul_const _)
    fun n _ h1 h2 ↦ by
      have hA := coeffA_mem_Icc ht0 hcos h1 h2; have hA2 : coeffA φ t _ ≤ h / 2 := hA.2
      refine ⟨mul_nonneg hA.1 (coeffB_nonneg hcos n), ?_⟩
      nlinarith [coeffB_nonneg hcos n, coeffB_le_one φ n, hA.1, hA2]
  have heAB_err : |eAB - h / 2| ≤ (lam / 4) * h ^ 2 := by
    have hsub := abs_poissonExp_coeffA_mul_coeffB_sub_self hlam_pos.le ht0
      hlam.phi_pos hlam.phi_le_pi_div_two
    rw [← hr] at hsub; exact hsub.trans_eq (by dsimp [t]; ring)
  have heA2_le : eA2 ≤ (1 / 4) * h ^ 2 := by
    have hsub := poissonExp_coeffA_sq_le hlam_pos.le ht0 φ
    rw [← hr] at hsub; exact hsub.trans_eq (by dsimp [t]; ring)
  exact ⟨⟨heA0, heA_le, heA_err⟩, ⟨integral_nonneg fun n ↦ coeffB_nonneg hcos n, heB_le, heB_err⟩,
    ⟨integral_nonneg fun _ ↦ sq_nonneg _, heB2_le, heB2_err⟩, ⟨heAB0, heAB_le, heAB_err⟩,
    ⟨integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _, heA2_le⟩⟩

private lemma abs_sub_le_abs_add_abs (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  rw [sub_eq_add_neg]; exact (abs_add_le x (-y)).trans_eq (by rw [abs_neg])

private lemma abs_add_sub_le (x y z : ℝ) : |x + y - z| ≤ |x| + |y| + |z| := by
  linarith [abs_sub_le_abs_add_abs (x + y) z, abs_add_le x y]

private lemma abs_add4_le (w x y z : ℝ) : |w + x + y + z| ≤ |w| + |x| + |y| + |z| := by
  linarith [abs_add_le (w + x + y) z, abs_add_le (w + x) y, abs_add_le w x]

private lemma abs_add_sub_add_le (a₁ a₂ a₃ a₄ a₅ a₆ : ℝ) :
    |a₁ + a₂ + a₃ - a₄ + a₅ + a₆| ≤ |a₁| + |a₂| + |a₃| + |a₄| + |a₅| + |a₆| := by
  linarith [abs_add_le (a₁ + a₂ + a₃ - a₄ + a₅) a₆, abs_add_le (a₁ + a₂ + a₃ - a₄) a₅,
    abs_sub_le_abs_add_abs (a₁ + a₂ + a₃) a₄, abs_add_le (a₁ + a₂) a₃, abs_add_le a₁ a₂]

private lemma ebe_drift_beta_bound
    {a b c ups lam φ h eB2 eAB k₁ k₂ k₃ M₃ C_k2 : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hups : 0 < ups)
    (hlam_pos : 0 < lam) (hh_pos : 0 < h) (hh1 : h ≤ 1) (hsin1 : Real.sin φ ^ 2 ≤ 1)
    (heB2_0 : 0 ≤ eB2) (heB2_le : eB2 ≤ 1)
    (heB2_err : |eB2 - (1 - (lam * Real.sin φ ^ 2 / 2) * h)| ≤ (lam ^ 2 / 8) * h ^ 2)
    (heAB0 : 0 ≤ eAB) (heAB_le : eAB ≤ h / 2) (heAB_err : |eAB - h / 2| ≤ (lam / 4) * h ^ 2)
    (heA2_0 : 0 ≤ (k₁ - b * eB2 - c * eAB) / a)
    (heA2_le : (k₁ - b * eB2 - c * eAB) / a ≤ (1 / 4) * h ^ 2)
    (hk₃_abs : |k₃| ≤ M₃) (hk₂_c : |k₂ - c| ≤ C_k2 * h) :
    |(k₃ * ((k₁ - b * eB2 - c * eAB) / a) + k₁ * (1 + h * ups) * eB2 + k₂ * eAB) -
      (b - (b * (lam * Real.sin φ ^ 2 - ups) - c) * h)| ≤
    (M₃ / 4 + a * (1 + ups) / 4 +
      b * (1 + ups) * ((2 + lam / 2) * (lam ^ 2 / 8) + lam ^ 2 / 4) + b * ups * lam +
      c * (lam / 4) * (1 + ups) + (c / 2) * (ups + lam / 2 + lam ^ 2 / 8) +
      C_k2 / 2 + c * (lam / 4)) * h ^ 2 := by
  let eA2 := (k₁ - b * eB2 - c * eAB) / a
  have hk₁_eq : k₁ = a * eA2 + b * eB2 + c * eAB := by
    dsimp [eA2]; rw [mul_div_cancel₀ _ ha.ne']; ring
  have hM₃ : 0 ≤ M₃ := (abs_nonneg k₃).trans hk₃_abs
  have hCk2 : 0 ≤ C_k2 := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hk₂_c) hh_pos
  have hh2 : h ^ 2 ≤ h := by nlinarith
  have hs₂_nn : 0 ≤ (lam * Real.sin φ ^ 2 / 2) * h := by positivity
  have hs₂_le : (lam * Real.sin φ ^ 2 / 2) * h ≤ (lam / 2) * h := by
    have h1 : lam * Real.sin φ ^ 2 ≤ lam * 1 := mul_le_mul_of_nonneg_left hsin1 hlam_pos.le
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith) zero_le_two) hh_pos.le
  have hB2_1 : |eB2 - 1| ≤ (lam / 2 + lam ^ 2 / 8) * h := by
    rw [show eB2 - 1 = (eB2 - (1 - (lam * Real.sin φ ^ 2 / 2) * h)) -
      (lam * Real.sin φ ^ 2 / 2) * h by ring]
    have h2 := abs_sub_le_abs_add_abs (eB2 - (1 - (lam * Real.sin φ ^ 2 / 2) * h))
      ((lam * Real.sin φ ^ 2 / 2) * h)
    rw [abs_of_nonneg hs₂_nn] at h2
    have h3 : (lam ^ 2 / 8) * h ^ 2 ≤ (lam ^ 2 / 8) * h := by gcongr
    linarith
  let s₂ := (lam * Real.sin φ ^ 2 / 2) * h
  let ε_B2 := eB2 - (1 - s₂); let ε_AB := eAB - h / 2
  have heq : (k₃ * eA2 + k₁ * (1 + h * ups) * eB2 + k₂ * eAB) -
      (b - (b * (lam * Real.sin φ ^ 2 - ups) - c) * h) =
      k₃ * eA2 + a * eA2 * (1 + h * ups) * eB2 +
      b * (1 + h * ups) * (ε_B2 * (eB2 + (1 - s₂)) + s₂ ^ 2) -
      (b * ups * lam * Real.sin φ ^ 2) * h ^ 2 +
      (c * ε_AB * (1 + h * ups) * eB2 + c * (h / 2) * (h * ups * eB2 + (eB2 - 1))) +
      ((k₂ - c) * eAB + c * ε_AB) := by rw [hk₁_eq]; dsimp [s₂, ε_B2, ε_AB]; ring
  change |(k₃ * eA2 + k₁ * (1 + h * ups) * eB2 + k₂ * eAB) - _| ≤ _
  rw [heq]
  have h_ups : h * ups ≤ ups := mul_le_of_le_one_left hups.le hh1
  have hsum_le : |eB2 + (1 - s₂)| ≤ 2 + lam / 2 := by
    have := (abs_add_le eB2 (1 - s₂)).trans
      (add_le_add_right (abs_sub_le_abs_add_abs 1 s₂) |eB2|)
    rw [abs_of_nonneg heB2_0, abs_one, abs_of_nonneg hs₂_nn] at this
    have hs₂_le1 : s₂ ≤ lam / 2 := hs₂_le.trans (mul_le_of_le_one_right (by positivity) hh1)
    dsimp [s₂] at this hs₂_le1; linarith
  have hs₂_sq : s₂ ^ 2 ≤ (lam ^ 2 / 4) * h ^ 2 :=
    (pow_le_pow_left₀ hs₂_nn hs₂_le 2).trans_eq (by ring)
  have ht1 : |k₃ * eA2| ≤ (M₃ / 4) * h ^ 2 := by
    rw [abs_mul, abs_of_nonneg heA2_0]
    exact (mul_le_mul hk₃_abs heA2_le heA2_0 hM₃).trans_eq (by ring)
  have ht2 : |a * eA2 * (1 + h * ups) * eB2| ≤ (a * (1 + ups) / 4) * h ^ 2 := by
    have h1 : (1 + h * ups) * eB2 ≤ (1 + ups) * 1 :=
      mul_le_mul (by linarith) heB2_le heB2_0 (by positivity)
    calc |a * eA2 * (1 + h * ups) * eB2|
        = (a * eA2) * ((1 + h * ups) * eB2) := by rw [abs_of_nonneg (by positivity)]; ring
      _ ≤ (a * ((1 / 4) * h ^ 2)) * ((1 + ups) * 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left heA2_le ha.le) h1 (by positivity) (by positivity)
      _ = (a * (1 + ups) / 4) * h ^ 2 := by ring
  have ht3 : |b * (1 + h * ups) * (ε_B2 * (eB2 + (1 - s₂)) + s₂ ^ 2)| ≤
      b * (1 + ups) * ((2 + lam / 2) * (lam ^ 2 / 8) + lam ^ 2 / 4) * h ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hm1 : |ε_B2 * (eB2 + (1 - s₂))| ≤ ((lam ^ 2 / 8) * h ^ 2) * (2 + lam / 2) := by
      rw [abs_mul]; exact mul_le_mul heB2_err hsum_le (abs_nonneg _) (by positivity)
    have hm2 : |ε_B2 * (eB2 + (1 - s₂)) + s₂ ^ 2| ≤
        ((2 + lam / 2) * (lam ^ 2 / 8) + lam ^ 2 / 4) * h ^ 2 := by
      have := (abs_add_le (ε_B2 * (eB2 + (1 - s₂))) (s₂ ^ 2)).trans
        (add_le_add hm1 ((abs_of_nonneg (sq_nonneg s₂)).trans_le hs₂_sq))
      linarith
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith : 1 + h * ups ≤ 1 + ups) hb.le) hm2
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have ht4 : |(b * ups * lam * Real.sin φ ^ 2) * h ^ 2| ≤ b * ups * lam * h ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (sq_nonneg h)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hsin1) (sq_nonneg h)
  have ht5 : |c * ε_AB * (1 + h * ups) * eB2 + c * (h / 2) * (h * ups * eB2 + (eB2 - 1))| ≤
      (c * (lam / 4) * (1 + ups) + (c / 2) * (ups + lam / 2 + lam ^ 2 / 8)) * h ^ 2 := by
    rw [add_mul]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [show c * ε_AB * (1 + h * ups) * eB2 = c * ε_AB * ((1 + h * ups) * eB2) by ring,
        abs_mul, abs_mul, abs_of_pos hc, abs_of_nonneg (by positivity : 0 ≤ (1 + h * ups) * eB2)]
      have h1 := mul_le_mul (by linarith : 1 + h * ups ≤ 1 + ups) heB2_le heB2_0 (by positivity)
      calc c * |ε_AB| * ((1 + h * ups) * eB2)
          ≤ (c * ((lam / 4) * h ^ 2)) * ((1 + ups) * 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left heAB_err hc.le) h1 (by positivity) (by positivity)
        _ = c * (lam / 4) * (1 + ups) * h ^ 2 := by ring
    · rw [abs_mul, abs_mul, abs_of_pos hc, abs_of_nonneg (by positivity : 0 ≤ h / 2)]
      have h2 : |h * ups * eB2 + (eB2 - 1)| ≤ h * ups + |eB2 - 1| := by
        have h3 : |h * ups * eB2| ≤ h * ups := by
          rw [abs_of_nonneg (by positivity : 0 ≤ h * ups * eB2)]
          exact mul_le_of_le_one_right (by positivity) heB2_le
        linarith [abs_add_le (h * ups * eB2) (eB2 - 1)]
      calc c * (h / 2) * |h * ups * eB2 + (eB2 - 1)|
          ≤ c * (h / 2) * (h * ups + (lam / 2 + lam ^ 2 / 8) * h) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (c / 2) * (ups + lam / 2 + lam ^ 2 / 8) * h ^ 2 := by ring
  have ht6 : |(k₂ - c) * eAB + c * ε_AB| ≤ (C_k2 / 2 + c * (lam / 4)) * h ^ 2 := by
    have ha1 : |(k₂ - c) * eAB| ≤ (C_k2 / 2) * h ^ 2 := by
      rw [abs_mul, abs_of_nonneg heAB0]
      exact (mul_le_mul hk₂_c heAB_le heAB0 (mul_nonneg hCk2 hh_pos.le)).trans_eq (by ring)
    have ha2 : |c * ε_AB| ≤ c * (lam / 4) * h ^ 2 := by
      rw [abs_mul, abs_of_pos hc]
      exact (mul_le_mul_of_nonneg_left heAB_err hc.le).trans_eq (by ring)
    exact (abs_add_le _ _).trans ((add_le_add ha1 ha2).trans_eq (by ring))
  clear_value eA2 s₂ ε_B2 ε_AB
  exact (abs_add_sub_add_le _ _ _ _ _ _).trans (by linarith)

private lemma ebe_drift_delta_bound
    {a c lam φ h eA eB k₃ C_k3 : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hlam_pos : 0 < lam) (hh_pos : 0 < h) (hh1 : h ≤ 1)
    (hcos0 : 0 ≤ 1 - Real.cos φ) (hcos2 : 1 - Real.cos φ ≤ 2)
    (hcancel : 2 * a - c * lam * (1 - Real.cos φ) = 0)
    (heA0 : 0 ≤ eA) (heA_le : eA ≤ h / 2) (heA_err : |eA - h / 2| ≤ (lam / 4) * h ^ 2)
    (heB0 : 0 ≤ eB) (heB_le : eB ≤ 1)
    (heB_err : |eB - (1 - (lam * (1 - Real.cos φ) / 2) * h)| ≤ (lam ^ 2 / 2) * h ^ 2)
    (hk₃_a : |k₃ - a| ≤ C_k3 * h) :
    |(2 * k₃ * eA + (2 * a * eA + c * eB) * eB) - c| ≤
      (C_k3 + a * lam + a * (lam + lam ^ 2 / 2) + c * ((2 + lam) * (lam ^ 2 / 2) + lam ^ 2)) *
        h ^ 2 := by
  have hCk3 : 0 ≤ C_k3 := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hk₃_a) hh_pos
  have hh2 : h ^ 2 ≤ h := by nlinarith
  let s₁ := (lam * (1 - Real.cos φ) / 2) * h
  let ε_A := eA - h / 2; let ε_B := eB - (1 - s₁)
  have hs₁_nn : 0 ≤ s₁ := by dsimp [s₁]; positivity
  have hs₁_le : s₁ ≤ lam * h := mul_le_mul_of_nonneg_right
    (by linarith [mul_le_mul_of_nonneg_left hcos2 hlam_pos.le]) hh_pos.le
  have hB_1 : |eB - 1| ≤ (lam + lam ^ 2 / 2) * h := by
    rw [show eB - 1 = ε_B - s₁ by dsimp [ε_B]; ring]
    have h2 := abs_sub_le_abs_add_abs ε_B s₁; rw [abs_of_nonneg hs₁_nn] at h2
    have h3 : (lam ^ 2 / 2) * h ^ 2 ≤ (lam ^ 2 / 2) * h := by gcongr
    dsimp [ε_B] at h2; linarith
  have heq : (2 * k₃ * eA + (2 * a * eA + c * eB) * eB) - c =
      2 * (k₃ - a) * eA + (2 * a * ε_A + 2 * a * ε_A * eB) +
      2 * a * (h / 2) * (eB - 1) + c * (ε_B * (eB + (1 - s₁)) + s₁ ^ 2) +
      (2 * a - c * lam * (1 - Real.cos φ)) * h := by dsimp [s₁, ε_A, ε_B]; ring
  rw [heq, hcancel, zero_mul, add_zero]
  have hsum_le : |eB + (1 - s₁)| ≤ 2 + lam := by
    have := (abs_add_le eB (1 - s₁)).trans (add_le_add_right (abs_sub_le_abs_add_abs 1 s₁) |eB|)
    rw [abs_of_nonneg heB0, abs_one, abs_of_nonneg hs₁_nn] at this
    have hs₁_le1 : s₁ ≤ lam := hs₁_le.trans (mul_le_of_le_one_right hlam_pos.le hh1)
    dsimp [s₁] at this hs₁_le1; linarith
  have hs₁_sq : s₁ ^ 2 ≤ lam ^ 2 * h ^ 2 :=
    (pow_le_pow_left₀ hs₁_nn hs₁_le 2).trans_eq (by ring)
  have ht1 : |2 * (k₃ - a) * eA| ≤ C_k3 * h ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_nonneg heA0]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hk₃_a two_pos.le) heA_le heA0
      (mul_nonneg two_pos.le (mul_nonneg hCk3 hh_pos.le))).trans_eq (by ring)
  have ht2 : |2 * a * ε_A + 2 * a * ε_A * eB| ≤ a * lam * h ^ 2 := by
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos ha, abs_of_nonneg heB0]
    have h1 : 2 * a * |ε_A| * eB ≤ 2 * a * |ε_A| * 1 := by gcongr
    have h2 : 2 * a * |ε_A| ≤ 2 * a * ((lam / 4) * h ^ 2) := by gcongr
    linarith
  have ht3 : |2 * a * (h / 2) * (eB - 1)| ≤ a * (lam + lam ^ 2 / 2) * h ^ 2 := by
    rw [show 2 * a * (h / 2) * (eB - 1) = a * h * (eB - 1) by ring, abs_mul, abs_mul,
      abs_of_pos ha, abs_of_pos hh_pos]
    exact (mul_le_mul_of_nonneg_left hB_1 (by positivity)).trans_eq (by ring)
  have ht4 : |c * (ε_B * (eB + (1 - s₁)) + s₁ ^ 2)| ≤
      c * ((2 + lam) * (lam ^ 2 / 2) + lam ^ 2) * h ^ 2 := by
    rw [abs_mul, abs_of_pos hc]
    have hm1 : |ε_B * (eB + (1 - s₁))| ≤ ((lam ^ 2 / 2) * h ^ 2) * (2 + lam) := by
      rw [abs_mul]; exact mul_le_mul heB_err hsum_le (abs_nonneg _) (by positivity)
    have hm2 : |ε_B * (eB + (1 - s₁)) + s₁ ^ 2| ≤
        ((2 + lam) * (lam ^ 2 / 2) + lam ^ 2) * h ^ 2 := by
      have hm := (abs_add_le (ε_B * (eB + (1 - s₁))) (s₁ ^ 2)).trans
        (add_le_add hm1 ((abs_of_nonneg (sq_nonneg s₁)).trans_le hs₁_sq))
      linarith
    exact (mul_le_mul_of_nonneg_left hm2 hc.le).trans_eq (by ring)
  clear_value s₁ ε_A ε_B
  exact (abs_add4_le _ _ _ _).trans (by linarith)

private lemma lyapunovQuad_contraction
    {a b c c₁ h α₀ β₀ c_hi α β δ : ℝ}
    (hc₁_pos : 0 < c₁) (hh_pos : 0 < h)
    (hc1_hi : c₁ * c_hi ≤ min α₀ β₀ / 2)
    (hcoer : ∀ p : PhaseSpace d,
      lyapunovQuad a b c p ≤ c_hi * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))
    (hα_bd : α ≤ a - α₀ * h) (hβ_bd : β ≤ b - β₀ * h) (hδ_bd : |δ - c| ≤ min α₀ β₀ * h)
    (p : PhaseSpace d) :
    lyapunovQuad α β δ p ≤ (1 - c₁ * h) * lyapunovQuad a b c p := by
  have hcs : (δ - c) * ⟪p.1, p.2⟫_ℝ ≤ (min α₀ β₀ / 2) * h * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
    have h1 := (le_abs_self _).trans ((abs_mul (δ - c) ⟪p.1, p.2⟫_ℝ).trans_le
      (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)))
    have ham : ‖p.1‖ * ‖p.2‖ ≤ (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖p.1‖ - ‖p.2‖)]
    have hm1 := mul_le_mul_of_nonneg_left ham (abs_nonneg (δ - c))
    have hm2 := mul_le_mul_of_nonneg_right hδ_bd (by positivity : 0 ≤ (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 2)
    linarith
  have hdiff : lyapunovQuad α β δ p - lyapunovQuad a b c p ≤
      -(min α₀ β₀ / 2) * h * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
    rw [lyapunovQuad_apply, lyapunovQuad_apply]
    have hma := mul_le_mul_of_nonneg_right
      (by nlinarith [min_le_left α₀ β₀] : α - a ≤ -(min α₀ β₀ * h)) (sq_nonneg ‖p.1‖)
    have hmb := mul_le_mul_of_nonneg_right
      (by nlinarith [min_le_right α₀ β₀] : β - b ≤ -(min α₀ β₀ * h)) (sq_nonneg ‖p.2‖)
    linarith
  have h1 := mul_le_mul_of_nonneg_left (hcoer p) (mul_nonneg hc₁_pos.le hh_pos.le)
  have h2 : c₁ * h * (c_hi * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) ≤
      (min α₀ β₀ / 2) * h * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
    rw [show c₁ * h * (c_hi * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) =
      (c₁ * c_hi) * (h * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) by ring]
    exact (mul_le_mul_of_nonneg_right hc1_hi
      (mul_nonneg hh_pos.le (add_nonneg (sq_nonneg ‖p.1‖) (sq_nonneg ‖p.2‖)))).trans_eq (by ring)
  linarith

/-- Single-potential uniform one-step quadratic Lyapunov drift bound for `ebePhaseKernel`
with explicit parameters `lyapA`, `lyapB`, `lyapC`. -/
theorem lyapunov_drift_ebe_single
    {L κ L₂ ℓ φ lam : ℝ} (hL : 0 < L) (hκ : 0 < κ) (hL₂ : 0 ≤ L₂)
    (hlam : LambdaCondition L κ φ lam) :
    ∃ c₁ c₂ h₀ : ℝ, 0 < c₁ ∧ c₁ < 1 ∧ 0 ≤ c₂ ∧ 0 < h₀ ∧ h₀ < 1 ∧ c₁ * h₀ < 1 ∧
      ∀ (U₀ : EuclideanSpace ℝ (Fin d) → ℝ),
        (∀ x, ‖gradient U₀ x‖ ^ 2 ≤ 2 * L ^ 2 * ‖x‖ ^ 2 + L₂) →
        (∀ x, -⟪x, gradient U₀ x⟫_ℝ ≤ -κ * ‖x‖ ^ 2 + ℓ) →
        ∀ h, 0 < h → h ≤ h₀ → ∀ p : PhaseSpace d,
          Integrable (lyapunovW (lyapA L κ φ lam) lyapB (lyapC L κ φ lam))
            (ebePhaseKernel U₀ lam φ h p) ∧
          ∫ q, lyapunovW (lyapA L κ φ lam) lyapB (lyapC L κ φ lam) q
              ∂(ebePhaseKernel U₀ lam φ h p) ≤
            (1 - c₁ * h) * lyapunovW (lyapA L κ φ lam) lyapB (lyapC L κ φ lam) p + c₂ * h := by
  let a := lyapA L κ φ lam; let b := lyapB; let c := lyapC L κ φ lam
  let L₁ := lyapL1 L; let ups := lyapUpsilon L κ
  have ha : 0 < a := lyapA_pos hL hκ hlam; have hb : 0 < b := lyapB_pos
  have hc : 0 < c := lyapC_pos hL hκ hlam; have hups : 0 < ups := lyapUpsilon_pos hL hκ
  have hdisc : c ^ 2 / 4 < a * b := lyapC_sq_div_four_lt hL hκ hlam
  have hL1_eq : L₁ = 2 * L ^ 2 := lyapL1_def L
  have hL1_nn : 0 ≤ L₁ := by rw [hL1_eq]; positivity
  have halpha_pos : 0 < κ * c - L₁ * ups⁻¹ * b := lyap_alpha_coeff_pos hL hκ hlam
  have hbeta_pos : 0 < b * (lam * Real.sin φ ^ 2 - ups) - c := lyap_beta_coeff_pos hL hκ hlam
  have hdelta_zero : 2 * a - c * lam * (1 - Real.cos φ) = 0 := lyap_delta_coeff_eq_zero L κ φ lam
  have hlam_pos : 0 < lam := hlam.lam_pos hL.le hκ
  have hsin_nn : 0 ≤ Real.sin φ := hlam.sin_phi_pos.le
  obtain ⟨c_lo, _, c_hi, _, hcoer⟩ := lyapunovQuad_coercive (d := d) ha hb hdisc
  change ∃ c₁ c₂ h₀ : ℝ, 0 < c₁ ∧ c₁ < 1 ∧ 0 ≤ c₂ ∧ 0 < h₀ ∧ h₀ < 1 ∧ c₁ * h₀ < 1 ∧
    ∀ (U₀ : EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ x, ‖gradient U₀ x‖ ^ 2 ≤ 2 * L ^ 2 * ‖x‖ ^ 2 + L₂) →
      (∀ x, -⟪x, gradient U₀ x⟫_ℝ ≤ -κ * ‖x‖ ^ 2 + ℓ) →
      ∀ h, 0 < h → h ≤ h₀ → ∀ p : PhaseSpace d,
        Integrable (lyapunovW a b c) (ebePhaseKernel U₀ lam φ h p) ∧
        ∫ q, lyapunovW a b c q ∂(ebePhaseKernel U₀ lam φ h p) ≤
          (1 - c₁ * h) * lyapunovW a b c p + c₂ * h
  clear_value a b c L₁ ups
  let α₀ := (κ * c - L₁ * ups⁻¹ * b) / 2; let β₀ := (b * (lam * Real.sin φ ^ 2 - ups) - c) / 2
  have hα₀ : 0 < α₀ := half_pos halpha_pos; have hβ₀ : 0 < β₀ := half_pos hbeta_pos
  let M₁ := a + b + c; let M₂ := 2 * a + c
  let M₃ := a + L₁ * M₁ + L₁ * ups⁻¹ * M₁ + M₂ * κ; let Mq := max M₃ (M₁ * (1 + ups)) + M₂ / 2
  let C_k1 := a / 4 + b * (lam / 2 + lam ^ 2 / 8) + c / 2; let C_k2 := a + c * (lam + lam ^ 2 / 2)
  let C_k3 := L₁ * M₁ + L₁ * ups⁻¹ * M₁ + M₂ * κ
  let C_α := L₁ * M₁ + L₁ * ups⁻¹ * C_k1 + C_k2 * κ
  let C_β := M₃ / 4 + a * (1 + ups) / 4 +
    b * (1 + ups) * ((2 + lam / 2) * (lam ^ 2 / 8) + lam ^ 2 / 4) + b * ups * lam +
    c * (lam / 4) * (1 + ups) + (c / 2) * (ups + lam / 2 + lam ^ 2 / 8) + C_k2 / 2 + c * (lam / 4)
  let C_δ := C_k3 + a * lam + a * (lam + lam ^ 2 / 2) + c * ((2 + lam) * (lam ^ 2 / 2) + lam ^ 2)
  let c₁ := min (1 / 2) ((min α₀ β₀) / (2 * c_hi))
  have hc₁_pos : 0 < c₁ := lt_min (by norm_num) (div_pos (lt_min hα₀ hβ₀) (by positivity))
  have hc₁_lt : c₁ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let C₀ := (max a b + c / 2 + Mq) * (d : ℝ) * lam + M₁ * (1 + ups⁻¹) * L₂ + M₂ * max ℓ 0
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  let c₂ := c₁ + C₀
  have hCα_nn : 0 ≤ C_α := by dsimp [C_α, M₁, C_k1, C_k2]; positivity
  have hCβ_nn : 0 ≤ C_β := by dsimp [C_β, M₃, M₁, M₂, C_k2]; positivity
  have hCδ_nn : 0 ≤ C_δ := by dsimp [C_δ, C_k3, M₃, M₁, M₂]; positivity
  let h₀ := min (1 / 2) (min (α₀ / (C_α + 1)) (min (β₀ / (C_β + 1)) ((min α₀ β₀) / (C_δ + 1))))
  have hh₀_pos : 0 < h₀ := lt_min (by norm_num) (lt_min (div_pos hα₀ (by linarith))
    (lt_min (div_pos hβ₀ (by linarith)) (div_pos (lt_min hα₀ hβ₀) (by linarith))))
  have hh₀_lt : h₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hc₁h₀ : c₁ * h₀ < 1 :=
    (mul_le_mul (min_le_left _ _) (min_le_left _ _) hh₀_pos.le (by norm_num)).trans_lt (by norm_num)
  refine ⟨c₁, c₂, h₀, hc₁_pos, hc₁_lt, by linarith, hh₀_pos, hh₀_lt, hc₁h₀, ?_⟩
  intro U₀ hgrad hdis h hh_pos hh_le p
  have hh1 : h ≤ 1 := hh_le.trans hh₀_lt.le
  have hh2 : h ^ 2 ≤ h := by rw [sq]; exact mul_le_of_le_one_left hh_pos.le hh1
  have hh2_1 : h ^ 2 ≤ 1 := hh2.trans hh1
  have h_ups : h * ups ≤ ups := mul_le_of_le_one_left hups.le hh1
  have ht0 : 0 ≤ h / 2 := by linarith
  have ht1 : h / 2 ≤ 1 := by linarith
  have hint_W : Integrable (lyapunovW (d := d) a b c) (ebePhaseKernel U₀ lam φ h p) :=
    integrable_ebePhaseKernel_of_quadratic hlam_pos.le hh_pos.le (by linarith) hsin_nn
      hL1_nn hL₂ (hL1_eq ▸ hgrad) p (measurable_lyapunovW a b c) (abs_lyapunovW_le a b c)
  refine ⟨hint_W, ?_⟩
  have hint_V : Integrable (lyapunovQuad (d := d) a b c) (ebePhaseKernel U₀ lam φ h p) :=
    integrable_ebePhaseKernel_of_quadratic hlam_pos.le hh_pos.le (by linarith) hsin_nn
      hL1_nn hL₂ (hL1_eq ▸ hgrad) p (measurable_lyapunovQuad a b c) (abs_lyapunovQuad_le a b c)
  simp_rw [lyapunovW_apply]
  rw [integral_add (integrable_const _) hint_V, integral_const, probReal_univ, one_smul]
  let t := h / 2; let r : ℝ≥0 := (lam * t).toNNReal
  let eA := ∫ n : ℕ, (∫ τ, coeffA φ t τ ∂(orderStatMeasure n t)) ∂(poissonMeasure r)
  let eB := ∫ n : ℕ, coeffB φ n ∂(poissonMeasure r)
  let eB2 := ∫ n : ℕ, (coeffB φ n) ^ 2 ∂(poissonMeasure r)
  let eAB := ∫ n : ℕ, (∫ τ, coeffA φ t τ * coeffB φ n ∂(orderStatMeasure n t)) ∂(poissonMeasure r)
  let eA2 := ∫ n : ℕ, (∫ τ, (coeffA φ t τ) ^ 2 ∂(orderStatMeasure n t)) ∂(poissonMeasure r)
  have hpb := poissonExp_bounds_half hlam_pos hh_pos.le hlam
  change (0 ≤ eA ∧ eA ≤ h / 2 ∧ |eA - h / 2| ≤ (lam / 4) * h ^ 2) ∧
    (0 ≤ eB ∧ eB ≤ 1 ∧ |eB - (1 - (lam * (1 - Real.cos φ) / 2) * h)| ≤ (lam ^ 2 / 2) * h ^ 2) ∧
    (0 ≤ eB2 ∧ eB2 ≤ 1 ∧ |eB2 - (1 - (lam * Real.sin φ ^ 2 / 2) * h)| ≤ (lam ^ 2 / 8) * h ^ 2) ∧
    (0 ≤ eAB ∧ eAB ≤ h / 2 ∧ |eAB - h / 2| ≤ (lam / 4) * h ^ 2) ∧
    (0 ≤ eA2 ∧ eA2 ≤ (1 / 4) * h ^ 2) at hpb
  obtain ⟨⟨heA0, heA_le, heA_err⟩, ⟨heB0, heB_le, heB_err⟩,
    ⟨heB2_0, heB2_le, heB2_err⟩, ⟨heAB0, heAB_le, heAB_err⟩, ⟨heA2_0, heA2_le⟩⟩ := hpb
  let k₁ := a * eA2 + b * eB2 + c * eAB; let k₂ := 2 * a * eA + c * eB
  let k₃ := a + L₁ * k₁ * h ^ 2 + L₁ * ups⁻¹ * k₁ * h - k₂ * h * κ
  have hk₁_nn : 0 ≤ k₁ := by dsimp [k₁]; positivity
  have hk₂_nn : 0 ≤ k₂ := by dsimp [k₂]; positivity
  have hsin1 : Real.sin φ ^ 2 ≤ 1 := by
    linarith [Real.sin_sq_add_cos_sq φ, sq_nonneg (Real.cos φ)]
  have hk₁_le : k₁ ≤ M₁ := by
    have h1 : a * eA2 ≤ a := mul_le_of_le_one_right ha.le (by linarith)
    have h2 : b * eB2 ≤ b := mul_le_of_le_one_right hb.le heB2_le
    have h3 : c * eAB ≤ c := mul_le_of_le_one_right hc.le (by linarith)
    dsimp [k₁, M₁]; linarith
  have hk₂_le : k₂ ≤ M₂ := by
    have h1 : 2 * a * eA ≤ 2 * a := mul_le_of_le_one_right (by positivity) (by linarith)
    have h2 : c * eB ≤ c := mul_le_of_le_one_right hc.le heB_le
    dsimp [k₂, M₂]; linarith
  have hk₃_abs : |k₃| ≤ M₃ := by
    have h1 := abs_add_sub_le (a + L₁ * k₁ * h ^ 2) (L₁ * ups⁻¹ * k₁ * h) (k₂ * h * κ)
    have h2 := abs_add_le a (L₁ * k₁ * h ^ 2)
    rw [abs_of_nonneg (by positivity : 0 ≤ L₁ * ups⁻¹ * k₁ * h),
      abs_of_nonneg (by positivity : 0 ≤ k₂ * h * κ)] at h1
    rw [abs_of_pos ha, abs_of_nonneg (by positivity : 0 ≤ L₁ * k₁ * h ^ 2)] at h2
    have hm1 : L₁ * k₁ * h ^ 2 ≤ L₁ * M₁ :=
      (mul_le_of_le_one_right (by positivity) hh2_1).trans (mul_le_mul_of_nonneg_left hk₁_le hL1_nn)
    have hm2 : L₁ * ups⁻¹ * k₁ * h ≤ L₁ * ups⁻¹ * M₁ :=
      (mul_le_of_le_one_right (by positivity) hh1).trans
        (mul_le_mul_of_nonneg_left hk₁_le (by positivity))
    have hm3 : k₂ * h * κ ≤ M₂ * κ :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hk₂_nn hh1 |>.trans hk₂_le) hκ.le
    dsimp [k₃, M₃]; linarith
  have hsub1 {x s c₀ S : ℝ} (hs0 : 0 ≤ s) (hsS : s ≤ S) (hc0 : 0 ≤ c₀)
      (herr : |x - (1 - s * h)| ≤ c₀ * h ^ 2) : |x - 1| ≤ (S + c₀) * h := by
    rw [show x - 1 = (x - (1 - s * h)) - s * h by ring]
    have h2 := (abs_sub_le_abs_add_abs (x - (1 - s * h)) (s * h)).trans
      (add_le_add herr (le_of_eq (abs_of_nonneg (by positivity : 0 ≤ s * h))))
    have h3 : c₀ * h ^ 2 ≤ c₀ * h := by gcongr
    have h4 : s * h ≤ S * h := mul_le_mul_of_nonneg_right hsS hh_pos.le
    linarith
  have hB2_1 : |eB2 - 1| ≤ (lam / 2 + lam ^ 2 / 8) * h := hsub1 (by positivity)
    (div_le_div_of_nonneg_right (mul_le_of_le_one_right hlam_pos.le hsin1) zero_le_two)
    (by positivity) heB2_err
  have hcos2 : 1 - Real.cos φ ≤ 2 := by linarith [Real.neg_one_le_cos φ]
  have hB_1 : |eB - 1| ≤ (lam + lam ^ 2 / 2) * h := hsub1
    (div_nonneg (mul_nonneg hlam_pos.le hlam.one_sub_cos_phi_pos.le) zero_le_two)
    (by linarith [mul_le_mul_of_nonneg_left hcos2 hlam_pos.le]) (by positivity) heB_err
  have hk₁_b : |k₁ - b| ≤ C_k1 * h := by
    rw [show k₁ - b = a * eA2 + b * (eB2 - 1) + c * eAB by dsimp [k₁]; ring]
    have htri : |a * eA2 + b * (eB2 - 1) + c * eAB| ≤
        |a * eA2| + |b * (eB2 - 1)| + |c * eAB| := by
      linarith [abs_add_le (a * eA2 + b * (eB2 - 1)) (c * eAB),
        abs_add_le (a * eA2) (b * (eB2 - 1))]
    rw [abs_of_nonneg (by positivity : 0 ≤ a * eA2), abs_mul, abs_of_pos hb,
      abs_of_nonneg (by positivity : 0 ≤ c * eAB)] at htri
    have hm1 : a * eA2 ≤ (a / 4) * h :=
      (mul_le_mul_of_nonneg_left (heA2_le.trans
        (mul_le_mul_of_nonneg_left hh2 (by norm_num))) ha.le).trans_eq (by ring)
    have hm2 : b * |eB2 - 1| ≤ b * (lam / 2 + lam ^ 2 / 8) * h :=
      (mul_le_mul_of_nonneg_left hB2_1 hb.le).trans_eq (by ring)
    have hm3 : c * eAB ≤ (c / 2) * h := (by gcongr : c * eAB ≤ c * (h / 2)).trans_eq (by ring)
    dsimp [C_k1]; linarith
  have hk₂_c : |k₂ - c| ≤ C_k2 * h := by
    rw [show k₂ - c = 2 * a * eA + c * (eB - 1) by dsimp [k₂]; ring]
    have htri := (abs_add_le (2 * a * eA) (c * (eB - 1))).trans_eq (by
      rw [abs_of_nonneg (by positivity : 0 ≤ 2 * a * eA), abs_mul, abs_of_pos hc])
    have hm1 : 2 * a * eA ≤ a * h := (by gcongr : 2 * a * eA ≤ 2 * a * (h / 2)).trans_eq (by ring)
    have hm2 : c * |eB - 1| ≤ c * (lam + lam ^ 2 / 2) * h :=
      (mul_le_mul_of_nonneg_left hB_1 hc.le).trans_eq (by ring)
    dsimp [C_k2]; linarith
  have hk₃_a : |k₃ - a| ≤ C_k3 * h := by
    rw [show k₃ - a = L₁ * k₁ * h ^ 2 + L₁ * ups⁻¹ * k₁ * h - k₂ * h * κ by dsimp [k₃]; ring]
    have htri := (abs_add_sub_le (L₁ * k₁ * h ^ 2) (L₁ * ups⁻¹ * k₁ * h) (k₂ * h * κ)).trans_eq (by
      rw [abs_of_nonneg (by positivity : 0 ≤ L₁ * k₁ * h ^ 2),
        abs_of_nonneg (by positivity : 0 ≤ L₁ * ups⁻¹ * k₁ * h),
        abs_of_nonneg (by positivity : 0 ≤ k₂ * h * κ)])
    have hm1 : L₁ * k₁ * h ^ 2 ≤ L₁ * M₁ * h := by gcongr
    have hm2 : L₁ * ups⁻¹ * k₁ * h ≤ L₁ * ups⁻¹ * M₁ * h := by gcongr
    have hm3 : k₂ * h * κ ≤ M₂ * κ * h :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk₂_le hh_pos.le) hκ.le).trans_eq
        (by ring)
    dsimp [C_k3]; linarith
  have hα_err : |k₃ - (a - (κ * c - L₁ * ups⁻¹ * b) * h)| ≤ C_α * h ^ 2 := by
    rw [show k₃ - (a - (κ * c - L₁ * ups⁻¹ * b) * h) = L₁ * k₁ * h ^ 2 +
      L₁ * ups⁻¹ * (k₁ - b) * h - (k₂ - c) * κ * h by dsimp [k₃]; ring]
    have h1 := abs_add_sub_le (L₁ * k₁ * h ^ 2) (L₁ * ups⁻¹ * (k₁ - b) * h) ((k₂ - c) * κ * h)
    simp only [abs_mul, abs_of_nonneg hL1_nn, abs_of_nonneg hk₁_nn, abs_of_nonneg (sq_nonneg h),
      abs_of_pos hups, abs_inv, abs_of_pos hh_pos, abs_of_pos hκ] at h1
    have hm1 : L₁ * k₁ * h ^ 2 ≤ L₁ * M₁ * h ^ 2 := by gcongr
    have hm2 : L₁ * ups⁻¹ * |k₁ - b| * h ≤ L₁ * ups⁻¹ * C_k1 * h ^ 2 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk₁_b (by positivity))
        hh_pos.le).trans_eq (by ring)
    have hm3 : |k₂ - c| * κ * h ≤ C_k2 * κ * h ^ 2 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk₂_c hκ.le) hh_pos.le).trans_eq
        (by ring)
    dsimp [C_α]; linarith
  have heA2_div : (k₁ - b * eB2 - c * eAB) / a = eA2 := by
    dsimp [k₁]; rw [show a * eA2 + b * eB2 + c * eAB - b * eB2 - c * eAB = a * eA2 by ring,
      mul_div_cancel_left₀ _ ha.ne']
  have hβ_err := ebe_drift_beta_bound ha hb hc hups hlam_pos hh_pos hh1 hsin1
    heB2_0 heB2_le heB2_err heAB0 heAB_le heAB_err
    (heA2_div.symm ▸ heA2_0) (heA2_div.symm ▸ heA2_le) hk₃_abs hk₂_c
  rw [heA2_div] at hβ_err
  have hδ_err := ebe_drift_delta_bound ha hc hlam_pos hh_pos hh1
    hlam.one_sub_cos_phi_pos.le hcos2 hdelta_zero heA0 heA_le heA_err heB0 heB_le heB_err hk₃_a
  let C₂ := (max |a| |b| + |c| / 2) * (2 * (d : ℝ) * lam * t)
  let C_B := k₁ * (h ^ 2 + h * ups⁻¹) * L₂ + k₂ * h * max ℓ 0
  let C₁ := (max |k₃| |k₁ * (1 + h * ups)| + |k₂| / 2) * (2 * (d : ℝ) * lam * t)
  let η : Kernel (PhaseSpace d) (PhaseSpace d) := (eKernelPhase lam φ t) ∘ₖ (bKernelPhase U₀ h)
  have hη_eq (q : PhaseSpace d) : η q = eKernelPhase lam φ t (bStep U₀ h q) := by
    rw [Kernel.comp_apply, bKernelPhase_apply, Measure.dirac_bind (eKernelPhase lam φ t).measurable]
  have hint_top : Integrable (fun q : PhaseSpace d ↦
      lyapunovQuad k₃ (k₁ * (1 + h * ups)) k₂ q + (C₂ + C_B)) (eKernelPhase lam φ t p) :=
    (integrable_eKernelPhase_of_quadratic (lam := lam) (φ := φ) ht0 p
      (measurable_lyapunovQuad k₃ (k₁ * (1 + h * ups)) k₂)
      (abs_lyapunovQuad_le _ _ _)).add (integrable_const (C₂ + C_B))
  have hquad_ebe : ∫ q, lyapunovQuad a b c q ∂ebePhaseKernel U₀ lam φ h p ≤
      lyapunovQuad k₃ (k₃ * eA2 + k₁ * (1 + h * ups) * eB2 + k₂ * eAB)
        (2 * k₃ * eA + k₂ * eB) p + (C₂ + C_B + C₁) := by
    rw [ebePhaseKernel_def, Kernel.integral_comp hint_V]
    have h1 := integral_mono hint_V.integral_comp hint_top fun q ↦ by
      change ∫ y, lyapunovQuad a b c y ∂η q ≤ _
      rw [hη_eq q]
      have hi : ∫ y, lyapunovQuad a b c y ∂(eKernelPhase lam φ t (bStep U₀ h q)) ≤
          lyapunovQuad a k₁ k₂ (bStep U₀ h q) + C₂ :=
        integral_lyapunovQuad_eKernelPhase_le a b c hlam_pos.le ht0 ht1 hsin_nn (bStep U₀ h q)
      have hb : lyapunovQuad a k₁ k₂ (bStep U₀ h q) ≤
          lyapunovQuad k₃ (k₁ * (1 + h * ups)) k₂ q + C_B :=
        (bStep_lyapunovQuad_le (a := a) hk₁_nn hk₂_nn hh_pos.le hups (hL1_eq ▸ hgrad)
          hdis q).trans_eq (add_assoc _ _ _)
      linarith only [hi, hb]
    rw [integral_add (integrable_eKernelPhase_of_quadratic (lam := lam) (φ := φ) ht0 p
      (measurable_lyapunovQuad _ _ _) (abs_lyapunovQuad_le _ _ _)) (integrable_const _),
      integral_const, probReal_univ, one_smul] at h1
    have h3 : ∫ q, lyapunovQuad k₃ (k₁ * (1 + h * ups)) k₂ q ∂(eKernelPhase lam φ t p) ≤
        lyapunovQuad k₃ (k₃ * eA2 + k₁ * (1 + h * ups) * eB2 + k₂ * eAB)
          (2 * k₃ * eA + k₂ * eB) p + C₁ :=
      integral_lyapunovQuad_eKernelPhase_le (d := d) k₃ (k₁ * (1 + h * ups)) k₂
        hlam_pos.le ht0 ht1 hsin_nn p
    change ∫ x, ∫ y, lyapunovQuad a b c y ∂(eKernelPhase lam φ t ∘ₖ bKernelPhase U₀ h) x
        ∂(eKernelPhase lam φ t) p ≤
      ∫ q, lyapunovQuad k₃ (k₁ * (1 + h * ups)) k₂ q ∂(eKernelPhase lam φ t) p + (C₂ + C_B) at h1
    linarith only [h1, h3]
  let α := k₃; let β := k₃ * eA2 + k₁ * (1 + h * ups) * eB2 + k₂ * eAB
  let δ := 2 * k₃ * eA + k₂ * eB
  have hC_div {C B : ℝ} (hC : 0 ≤ C) (hb : h ≤ B / (C + 1)) : C * h ≤ B := by
    have := (le_div_iff₀ (by linarith : 0 < C + 1)).mp hb; linarith
  have hCα_h := hC_div hCα_nn (hh_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hCβ_h := hC_div hCβ_nn
    (hh_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hCδ_h := hC_div hCδ_nn
    (hh_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hα_bd : α ≤ a - α₀ * h := by
    have hmul : C_α * h ^ 2 ≤ α₀ * h :=
      (show C_α * h ^ 2 = (C_α * h) * h by ring).trans_le
        (mul_le_mul_of_nonneg_right hCα_h hh_pos.le)
    have herr := (abs_le.mp hα_err).2
    dsimp [α, α₀] at *; linarith
  have hβ_bd : β ≤ b - β₀ * h := by
    have hmul : C_β * h ^ 2 ≤ β₀ * h :=
      (show C_β * h ^ 2 = (C_β * h) * h by ring).trans_le
        (mul_le_mul_of_nonneg_right hCβ_h hh_pos.le)
    have herr : β - (b - (b * (lam * Real.sin φ ^ 2 - ups) - c) * h) ≤ C_β * h ^ 2 :=
      (abs_le.mp hβ_err).2
    dsimp [β₀] at *; linarith
  have hδ_bd : |δ - c| ≤ min α₀ β₀ * h := by
    have hmul : C_δ * h ^ 2 ≤ min α₀ β₀ * h :=
      (show C_δ * h ^ 2 = (C_δ * h) * h by ring).trans_le
        (mul_le_mul_of_nonneg_right hCδ_h hh_pos.le)
    have herr : |δ - c| ≤ C_δ * h ^ 2 := hδ_err
    linarith
  have hc1_hi : c₁ * c_hi ≤ min α₀ β₀ / 2 := by
    have hle : c₁ ≤ min α₀ β₀ / (2 * c_hi) := min_le_right _ _
    have hmul : c₁ * (2 * c_hi) ≤ min α₀ β₀ :=
      (le_div_iff₀ (by positivity : 0 < 2 * c_hi)).mp hle
    linarith only [hmul]
  have hquad_contr : lyapunovQuad k₃ (k₃ * eA2 + k₁ * (1 + h * ups) * eB2 + k₂ * eAB)
      (2 * k₃ * eA + k₂ * eB) p ≤ (1 - c₁ * h) * lyapunovQuad a b c p :=
    lyapunovQuad_contraction hc₁_pos hh_pos hc1_hi (fun q ↦ (hcoer q).2) hα_bd hβ_bd hδ_bd p
  have hC_sum : C₂ + C_B + C₁ ≤ C₀ * h := by
    have hC2_le : C₂ ≤ (max a b + c / 2) * (d : ℝ) * lam * h := by
      dsimp [C₂, t]; rw [abs_of_pos ha, abs_of_pos hb, abs_of_pos hc]; ring_nf; exact le_rfl
    have hCB_le : C_B ≤ (M₁ * (1 + ups⁻¹) * L₂ + M₂ * max ℓ 0) * h := by
      dsimp [C_B]
      have hfactor : h ^ 2 + h * ups⁻¹ ≤ (1 + ups⁻¹) * h := by linarith only [hh2]
      have h1 : k₁ * (h ^ 2 + h * ups⁻¹) * L₂ ≤ M₁ * (1 + ups⁻¹) * h * L₂ := by
        have hp : k₁ * (h ^ 2 + h * ups⁻¹) ≤ M₁ * ((1 + ups⁻¹) * h) :=
          mul_le_mul hk₁_le hfactor (by positivity) (by positivity)
        exact (mul_le_mul_of_nonneg_right hp hL₂).trans_eq (by ring)
      have h2 : k₂ * h * max ℓ 0 ≤ M₂ * h * max ℓ 0 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk₂_le hh_pos.le) (le_max_right _ _)
      linarith only [h1, h2]
    have hC1_le : C₁ ≤ Mq * (d : ℝ) * lam * h := by
      have hnn1 : 0 ≤ k₁ * (1 + h * ups) := mul_nonneg hk₁_nn (by positivity)
      have h1 : |k₁ * (1 + h * ups)| ≤ M₁ * (1 + ups) := by
        rw [abs_of_nonneg hnn1]
        have hup : 1 + h * ups ≤ 1 + ups := by linarith only [h_ups]
        exact mul_le_mul hk₁_le hup (by positivity) (by positivity)
      have hmax : max |k₃| |k₁ * (1 + h * ups)| + |k₂| / 2 ≤ Mq := by
        have h2 : |k₂| ≤ M₂ := by rw [abs_of_nonneg hk₂_nn]; exact hk₂_le
        have hm := max_le_max hk₃_abs h1
        dsimp [Mq]; linarith only [hm, h2]
      dsimp [C₁, t]
      exact (mul_le_mul_of_nonneg_right hmax (by positivity)).trans_eq (by ring)
    dsimp [C₀]; linarith only [hC2_le, hCB_le, hC1_le]
  have hgoal : 1 + ((1 - c₁ * h) * lyapunovQuad a b c p + C₀ * h) =
      (1 - c₁ * h) * (1 + lyapunovQuad a b c p) + c₂ * h := by dsimp [c₂]; ring
  linarith only [hquad_ebe, hquad_contr, hC_sum, hgoal]

/-- **Lemma `lemma_lyapunov_ebe` (`main.tex:503-512, 985-1155`)**:
Under `IsAssumption1`, `IsAssumption2`, and `LambdaCondition`, there exist explicit quadratic
Lyapunov weights `(a, b, c)` with `0 < a`, `0 < b`, `c^2 / 4 < a * b`, and uniform constants
`c₁ ∈ (0, 1)`, `c₂ ≥ 0`, `h₀ ∈ (0, 1)` (`c₁ * h₀ < 1`) independent of `h` and regime `k`,
such that `ebePhaseKernel (U k) lam φ h` satisfies the uniform one-step `W`-drift bound for all
`0 < h ≤ h₀`. -/
theorem lemma_lyapunov_ebe
    {d m : ℕ} {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    {L Lq qBound κ ℓ φ lam : ℝ}
    (h1 : IsAssumption1 U Q L Lq qBound) (h2 : IsAssumption2 U Q κ ℓ)
    (hlam : LambdaCondition L κ φ lam) :
    ∃ a b c c₁ c₂ h₀ : ℝ,
      0 < a ∧ 0 < b ∧ c ^ 2 / 4 < a * b ∧
      0 < c₁ ∧ c₁ < 1 ∧ 0 ≤ c₂ ∧ 0 < h₀ ∧ h₀ < 1 ∧ c₁ * h₀ < 1 ∧
      ∀ (k : Fin m) (h : ℝ), 0 < h → h ≤ h₀ → ∀ p : PhaseSpace d,
        Integrable (lyapunovW a b c) (ebePhaseKernel (U k) lam φ h p) ∧
        ∫ q, lyapunovW a b c q ∂(ebePhaseKernel (U k) lam φ h p) ≤
          (1 - c₁ * h) * lyapunovW a b c p + c₂ * h := by
  let L₂ : ℝ := 2 * ∑ j : Fin m, ‖gradient (U j) 0‖ ^ 2
  have hL₂ : 0 ≤ L₂ := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  obtain ⟨c₁, c₂, h₀, hc₁_pos, hc₁_lt, hc₂, hh₀_pos, hh₀_lt, hc₁h₀, hsingle⟩ :=
    lyapunov_drift_ebe_single (d := d) (ℓ := ℓ) h1.L_pos h2.kappa_pos hL₂ hlam
  refine ⟨lyapA L κ φ lam, lyapB, lyapC L κ φ lam, c₁, c₂, h₀,
    lyapA_pos h1.L_pos h2.kappa_pos hlam, lyapB_pos,
    lyapC_sq_div_four_lt h1.L_pos h2.kappa_pos hlam,
    hc₁_pos, hc₁_lt, hc₂, hh₀_pos, hh₀_lt, hc₁h₀, fun k h hh_pos hh_le p ↦ ?_⟩
  have hgrad_k : ∀ x, ‖gradient (U k) x‖ ^ 2 ≤ 2 * L ^ 2 * ‖x‖ ^ 2 + L₂ := fun x ↦ by
    have hg := norm_gradient_sq_le_of_isAssumption1 h1 k x
    have hsum := Finset.single_le_sum (f := fun j : Fin m ↦ ‖gradient (U j) 0‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
    dsimp [L₂]; linarith
  exact hsingle (U k) hgrad_k (h2.dissipative k) h hh_pos hh_le p

end EbeDrift

/-! ### 2. Convex Switching Lift (`[SEBES]`) and Iterated `K_ε`-Step Drift -/

section ConvexAndIteratedDrift

/-- Convex-combination / `[SEBES]` switching lift: if the phase marginal `(P (p, i)).map Prod.fst`
of a kernel `P` on `RegimeState d m` is a convex combination of `ebePhaseKernel (U k) lam φ h p`,
then `P` inherits the same one-step `lyapunovW` drift bound. -/
theorem lyapunov_drift_of_ebe_convex
    {d m : ℕ} {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {lam φ h a b c c₁ c₂ : ℝ}
    {P : Kernel (RegimeState d m) (RegimeState d m)}
    {p : PhaseSpace d} {i : Fin m} {w : Fin m → ℝ}
    (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k : Fin m, w k = 1)
    (hmap : (P (p, i)).map Prod.fst =
      ∑ k : Fin m, ENNReal.ofReal (w k) • ebePhaseKernel (U k) lam φ h p)
    (hdrift : ∀ k : Fin m,
      Integrable (lyapunovW a b c) (ebePhaseKernel (U k) lam φ h p) ∧
      ∫ q, lyapunovW a b c q ∂(ebePhaseKernel (U k) lam φ h p) ≤
        (1 - c₁ * h) * lyapunovW a b c p + c₂ * h) :
    Integrable (fun z' : RegimeState d m ↦ lyapunovW a b c z'.1) (P (p, i)) ∧
    ∫ z', lyapunovW a b c z'.1 ∂(P (p, i)) ≤
      (1 - c₁ * h) * lyapunovW a b c p + c₂ * h := by
  have hint_sum : Integrable (lyapunovW (d := d) a b c)
      (∑ k : Fin m, ENNReal.ofReal (w k) • ebePhaseKernel (U k) lam φ h p) :=
    integrable_finsetSum_measure.mpr fun k _ ↦ (hdrift k).1.smul_measure ENNReal.ofReal_ne_top
  refine ⟨(integrable_map_measure (measurable_lyapunovW a b c).aestronglyMeasurable
    measurable_fst.aemeasurable).mp (hmap ▸ hint_sum), ?_⟩
  rw [← integral_map measurable_fst.aemeasurable
    (measurable_lyapunovW a b c).aestronglyMeasurable, hmap,
    integral_finsetSum_measure fun k _ ↦ (hdrift k).1.smul_measure ENNReal.ofReal_ne_top]
  calc ∑ k : Fin m,
        ∫ q, lyapunovW a b c q ∂(ENNReal.ofReal (w k) • ebePhaseKernel (U k) lam φ h p)
      = ∑ k : Fin m, w k * ∫ q, lyapunovW a b c q ∂(ebePhaseKernel (U k) lam φ h p) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [integral_smul_measure, ENNReal.toReal_ofReal (hw0 k), smul_eq_mul]
    _ ≤ ∑ k : Fin m, w k * ((1 - c₁ * h) * lyapunovW a b c p + c₂ * h) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hdrift k).2 (hw0 k)
    _ = (1 - c₁ * h) * lyapunovW a b c p + c₂ * h := by rw [← Finset.sum_mul, hw1, one_mul]

/-- Iterated `K`-step quadratic Lyapunov drift bound (`main.tex:509`):
iterating a one-step drift `(1 - c₁ h) W + c₂ h` for `K` steps yields
`𝔼[W(Z_K)] ≤ exp(-c₁ K h) W(z) + c₂ / c₁`. -/
theorem lyapunov_drift_pow_le
    {d m : ℕ} {a b c c₁ c₂ h : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hdisc : c ^ 2 / 4 < a * b)
    (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hh : 0 ≤ h) (hc₁h : c₁ * h < 1)
    (κ : Kernel (RegimeState d m) (RegimeState d m)) [IsMarkovKernel κ]
    (hdrift : ∀ z : RegimeState d m,
      Integrable (fun z' : RegimeState d m ↦ lyapunovW a b c z'.1) (κ z) ∧
      ∫ z', lyapunovW a b c z'.1 ∂(κ z) ≤ (1 - c₁ * h) * lyapunovW a b c z.1 + c₂ * h)
    (K : ℕ) (z : RegimeState d m) :
    Integrable (fun z' : RegimeState d m ↦ lyapunovW a b c z'.1) ((κ ^ K) z) ∧
    ∫ z', lyapunovW a b c z'.1 ∂((κ ^ K) z) ≤
      Real.exp (-c₁ * (K : ℝ) * h) * lyapunovW a b c z.1 + c₂ / c₁ := by
  let γ : ℝ := 1 - c₁ * h; have hγ_pos : 0 < γ := sub_pos.mpr hc₁h
  let W : RegimeState d m → ℝ := fun z' ↦ lyapunovW a b c z'.1
  have hW_meas : Measurable W := (measurable_lyapunovW a b c).comp measurable_fst
  have hW_nn : ∀ z' : RegimeState d m, 0 ≤ W z' := fun z' ↦
    le_trans zero_le_one (one_le_lyapunovW (d := d) ha hb hdisc z'.1)
  have hind : ∀ n : ℕ, ∀ z₀ : RegimeState d m,
      Integrable W ((κ ^ n) z₀) ∧
      ∫ z', W z' ∂((κ ^ n) z₀) ≤ γ ^ n * W z₀ + (∑ j ∈ Finset.range n, γ ^ j) * (c₂ * h) := by
    intro n; induction n with
    | zero =>
      intro z₀; rw [pow_zero, Kernel.one_def, Kernel.id_apply]
      simp [integrable_dirac, integral_dirac' W z₀ hW_meas.stronglyMeasurable]
    | succ n ih =>
      intro z₀; rw [Kernel.pow_add, pow_one]; have hstep := hdrift z₀
      have hdom : Integrable (fun z' ↦ γ ^ n * W z' +
          (∑ j ∈ Finset.range n, γ ^ j) * (c₂ * h)) (κ z₀) :=
        (hstep.1.const_mul _).add (integrable_const _)
      have h_int_inner : Integrable (fun z' ↦ ∫ y, ‖W y‖ ∂((κ ^ n) z')) (κ z₀) := by
        refine hdom.mono hW_meas.norm.stronglyMeasurable.integral_kernel.aestronglyMeasurable
          (ae_of_all _ fun z' ↦ ?_)
        rw [integral_congr_ae (ae_of_all _ fun y ↦ Real.norm_of_nonneg (hW_nn y)),
          Real.norm_of_nonneg (integral_nonneg fun y ↦ hW_nn y),
          Real.norm_of_nonneg (add_nonneg (mul_nonneg (pow_nonneg hγ_pos.le n) (hW_nn z'))
            (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hγ_pos.le _) (mul_nonneg hc₂ hh)))]
        exact (ih z').2
      have h_int_comp : Integrable W (((κ ^ n) ∘ₖ κ) z₀) :=
        (integrable_comp_iff hW_meas.aestronglyMeasurable).mpr
          ⟨ae_of_all _ fun z' ↦ (ih z').1, h_int_inner⟩
      refine ⟨h_int_comp, ?_⟩
      rw [Kernel.integral_comp h_int_comp]
      calc ∫ z', ∫ y, W y ∂((κ ^ n) z') ∂(κ z₀)
          ≤ ∫ z', (γ ^ n * W z' + (∑ j ∈ Finset.range n, γ ^ j) * (c₂ * h)) ∂(κ z₀) :=
            integral_mono h_int_comp.integral_comp hdom fun z' ↦ (ih z').2
        _ = γ ^ n * (∫ z', W z' ∂(κ z₀)) + (∑ j ∈ Finset.range n, γ ^ j) * (c₂ * h) := by
            rw [integral_add (hstep.1.const_mul _) (integrable_const _), integral_const_mul,
              integral_const, probReal_univ, one_smul]
        _ ≤ γ ^ n * (γ * W z₀ + c₂ * h) + (∑ j ∈ Finset.range n, γ ^ j) * (c₂ * h) :=
            add_le_add_left (mul_le_mul_of_nonneg_left hstep.2 (pow_nonneg hγ_pos.le n)) _
        _ = γ ^ (n + 1) * W z₀ + (∑ j ∈ Finset.range (n + 1), γ ^ j) * (c₂ * h) := by
            rw [Finset.sum_range_succ, pow_succ]; ring
  obtain ⟨hint_K, hbd_K⟩ := hind K z
  refine ⟨hint_K, hbd_K.trans ?_⟩
  have hpow_exp : γ ^ K ≤ Real.exp (-c₁ * (K : ℝ) * h) := by
    have h1 : γ ≤ Real.exp (-(c₁ * h)) := by dsimp [γ]; linarith [Real.add_one_le_exp (-(c₁ * h))]
    exact (pow_le_pow_left₀ hγ_pos.le h1 K).trans_eq (by rw [← Real.exp_nat_mul]; congr 1; ring)
  have hgeom : (∑ j ∈ Finset.range K, γ ^ j) * (c₂ * h) ≤ c₂ / c₁ := by
    have hsum_mul := geom_sum_mul_neg γ K
    rw [show 1 - γ = c₁ * h by dsimp [γ]; ring] at hsum_mul
    have hle1 : (∑ j ∈ Finset.range K, γ ^ j) * (c₁ * h) ≤ 1 := by linarith [pow_nonneg hγ_pos.le K]
    have hmul := mul_le_mul_of_nonneg_left hle1 hc₂
    rw [show c₂ * ((∑ j ∈ Finset.range K, γ ^ j) * (c₁ * h)) =
      c₁ * ((∑ j ∈ Finset.range K, γ ^ j) * (c₂ * h)) by ring] at hmul
    exact (le_div_iff₀ hc₁).mpr (by linarith)
  exact add_le_add (mul_le_mul_of_nonneg_right hpow_exp (hW_nn z)) hgeom

/-- Multi-step `K_ε`-step drift bound in terms of `ε` when `ε ≤ K_ε * h` (`main.tex:509`). -/
theorem lyapunov_drift_pow_le_exp_neg
    {d m : ℕ} {a b c c₁ c₂ h ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hdisc : c ^ 2 / 4 < a * b)
    (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hh : 0 ≤ h) (hc₁h : c₁ * h < 1)
    (κ : Kernel (RegimeState d m) (RegimeState d m)) [IsMarkovKernel κ]
    (hdrift : ∀ z : RegimeState d m,
      Integrable (fun z' : RegimeState d m ↦ lyapunovW a b c z'.1) (κ z) ∧
      ∫ z', lyapunovW a b c z'.1 ∂(κ z) ≤ (1 - c₁ * h) * lyapunovW a b c z.1 + c₂ * h)
    {K_ε : ℕ} (hK : ε ≤ (K_ε : ℝ) * h) (z : RegimeState d m) :
    Integrable (fun z' : RegimeState d m ↦ lyapunovW a b c z'.1) ((κ ^ K_ε) z) ∧
    ∫ z', lyapunovW a b c z'.1 ∂((κ ^ K_ε) z) ≤
      Real.exp (-c₁ * ε) * lyapunovW a b c z.1 + c₂ / c₁ := by
  obtain ⟨hint, hbd⟩ := lyapunov_drift_pow_le ha hb hdisc hc₁ hc₂ hh hc₁h κ hdrift K_ε z
  refine ⟨hint, hbd.trans ?_⟩
  have hW_nn := le_trans zero_le_one (one_le_lyapunovW (d := d) ha hb hdisc z.1)
  have hexp : Real.exp (-c₁ * (K_ε : ℝ) * h) ≤ Real.exp (-c₁ * ε) :=
    Real.exp_le_exp.mpr (by nlinarith)
  nlinarith

end ConvexAndIteratedDrift

end Papers.arxiv_2606_13234
