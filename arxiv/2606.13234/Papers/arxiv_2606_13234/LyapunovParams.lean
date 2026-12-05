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

public import Papers.arxiv_2606_13234.Defs
public import Papers.arxiv_2606_13234.Integrators
public import Papers.arxiv_2606_13234.OrderStats

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Gaussian Noise Moments and Explicit Quadratic Lyapunov Parameters

This module establishes the Gaussian moment identities for the Cholesky noise representation of the
exact velocity-jump `E`-step and defines the explicit quadratic Lyapunov parameters `(a, b, c)`
from Section 6.1 of A. Sharma, *Switching Hamiltonian Monte Carlo for sampling from mixture
distributions* (`arXiv:2606.13234v1`), under standard Lean axioms:

1. **Standard Gaussian and Cholesky noise moments**: `integral_inner_stdGaussian_eq_zero`,
   `integral_norm_sq_stdGaussian`, `integral_norm_sq_choleskyNoise`,
   `poissonExp_norm_sq_choleskyNoise_le`, and `integral_lyapunovQuad_eCholeskyStep_le`.
2. **Explicit Lyapunov parameters**: `lyapL1`, `lyapUpsilon`, `lyapR`, `lyapA`, `lyapB`, `lyapC`
   satisfying positivity, positive-definiteness `c^2 / 4 < a * b`, and the three linear drift sign
   identities under `LambdaCondition`.

## Source correspondence

`main.tex` (`arXiv:2606.13234v1`):
* Section 4 (lines 460–470, 503–512): Lyapunov function `W` and `LambdaCondition`.
* Section 6.1 (lines 1030–1095): Cholesky noise second moments and explicit parameter choice
  `(a, b, c)`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal BigOperators InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2606_13234

/-! ### 1. Standard Gaussian Moments and Cholesky Noise Expectations -/

section GaussianMoments

variable {d : ℕ}

private lemma integral_add4 {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f₁ f₂ f₃ f₄ : α → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) :
    ∫ x, (f₁ x + f₂ x + f₃ x + f₄ x) ∂μ =
      (∫ x, f₁ x ∂μ) + (∫ x, f₂ x ∂μ) + (∫ x, f₃ x ∂μ) + (∫ x, f₄ x ∂μ) := by
  rw [integral_add (f := fun x ↦ f₁ x + f₂ x + f₃ x) (g := f₄) ((h₁.add h₂).add h₃) h₄,
    integral_add (f := fun x ↦ f₁ x + f₂ x) (g := f₃) (h₁.add h₂) h₃, integral_add h₁ h₂]

/-- The first moment of any linear functional `ξ ↦ ⟪w, ξ⟫` under `stdGaussian` vanishes. -/
theorem integral_inner_stdGaussian_eq_zero (w : EuclideanSpace ℝ (Fin d)) :
    ∫ ξ : EuclideanSpace ℝ (Fin d), ⟪w, ξ⟫_ℝ ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = 0 := by
  simpa [innerSL_apply_apply] using integral_strongDual_stdGaussian (innerSL ℝ w)

/-- The expected squared Euclidean norm under `stdGaussian` on `ℝ^d` equals `d`. -/
theorem integral_norm_sq_stdGaussian (d : ℕ) :
    ∫ ξ : EuclideanSpace ℝ (Fin d), ‖ξ‖ ^ 2
      ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = (d : ℝ) := by
  let μ := Measure.pi (fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ))
  have hmap (i : Fin d) : μ.map (fun x : Fin d → ℝ ↦ x i) = gaussianReal 0 1 := by
    dsimp [μ]; rw [Measure.pi_map_eval]; simp
  have h1 : ∫ y : ℝ, y ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have hv := variance_eq_sub (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp))
    rw [variance_id_gaussianReal] at hv; simpa using hv.symm
  have hg : Integrable (fun y : ℝ ↦ y ^ 2) (gaussianReal 0 1) := by
    simpa using (IsGaussian.memLp_two_id (μ := gaussianReal 0 1)).norm.integrable_sq
  have hint_coord (i : Fin d) : Integrable (fun x : Fin d → ℝ ↦ (x i) ^ 2) μ := by
    have hg' := hg; rw [← hmap i] at hg'
    exact (integrable_map_measure hg'.aestronglyMeasurable
      (measurable_pi_apply i).aemeasurable).mp hg'
  have hint_eval (i : Fin d) : ∫ x : Fin d → ℝ, (x i) ^ 2 ∂μ = 1 := by
    rw [← h1, ← hmap i, integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)]
  rw [← map_pi_eq_stdGaussian, integral_map (Measurable.aemeasurable (by fun_prop))
    (Measurable.aestronglyMeasurable (by fun_prop))]
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  change ∫ x : Fin d → ℝ, ∑ i : Fin d, (x i) ^ 2 ∂μ = (d : ℝ)
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint_coord i]; simp [hint_eval]

private theorem integrable_inner_stdGaussian (w : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ⟪w, ξ⟫_ℝ)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
  IsGaussian.integrable_dual (stdGaussian _) (innerSL ℝ w)

private theorem integrable_norm_sq_stdGaussian (d : ℕ) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖ξ‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
  (IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ (Fin d)))).norm.integrable_sq

private lemma cholesky_xx_sq_eq (φ t : ℝ) {n : ℕ} (τ : Fin n → ℝ) :
    (Real.sin φ * (sigmaXV φ t τ / Real.sqrt (sigmaVV φ n))) ^ 2 +
        (Real.sin φ * Real.sqrt (sigmaXX φ t τ - (sigmaXV φ t τ) ^ 2 / sigmaVV φ n)) ^ 2 =
      (Real.sin φ) ^ 2 * sigmaXX φ t τ := by
  by_cases hn : n = 0
  · subst hn; simp [sigmaXX_zero, sigmaXV_zero]
  · by_cases hsin0 : Real.sin φ = 0
    · simp [hsin0]
    · have hvv : 0 < sigmaVV φ n := lt_of_lt_of_le zero_lt_one (one_le_sigmaVV hsin0 n)
      have hschur : 0 ≤ sigmaXX φ t τ - (sigmaXV φ t τ) ^ 2 / sigmaVV φ n := by
        rw [sub_nonneg, div_le_iff₀ hvv]; exact sigmaXV_sq_le_sigmaXX_mul_sigmaVV hsin0 t τ
      calc _ = (Real.sin φ) ^ 2 * ((sigmaXV φ t τ) ^ 2 / (Real.sqrt (sigmaVV φ n)) ^ 2 +
              (Real.sqrt (sigmaXX φ t τ - (sigmaXV φ t τ) ^ 2 / sigmaVV φ n)) ^ 2) := by ring
        _ = (Real.sin φ) ^ 2 * sigmaXX φ t τ := by
            rw [Real.sq_sqrt hvv.le, Real.sq_sqrt hschur]; ring

private lemma cholesky_vv_sq_eq (φ : ℝ) (n : ℕ) :
    (Real.sqrt (1 - (Real.cos φ) ^ (2 * n))) ^ 2 = 1 - (Real.cos φ) ^ (2 * n) :=
  Real.sq_sqrt (sub_nonneg.mpr (by
    rw [pow_mul]; exact pow_le_one₀ (sq_nonneg _) (by nlinarith [Real.sin_sq_add_cos_sq φ])))

private lemma lyapunovQuad_affine_cholesky_expand (a b c : ℝ) (m : PhaseSpace d)
    (c11 c12 c21 : ℝ) (ξ : PhaseSpace d) :
    lyapunovQuad a b c (m.1 + (c11 • ξ.1 + c12 • ξ.2), m.2 + c21 • ξ.1) =
      (lyapunovQuad a b c m + (a * c11 ^ 2 + b * c21 ^ 2 + c * c11 * c21) * ‖ξ.1‖ ^ 2 +
        (a * c12 ^ 2) * ‖ξ.2‖ ^ 2 + (2 * a * c11 * c12 + c * c12 * c21) * ⟪ξ.1, ξ.2⟫_ℝ) +
        (⟪(2 * a * c11 + c * c21) • m.1 + (c * c11 + 2 * b * c21) • m.2, ξ.1⟫_ℝ +
        ⟪(2 * a * c12) • m.1 + (c * c12) • m.2, ξ.2⟫_ℝ) := by
  simp only [lyapunovQuad_apply, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    mul_pow, sq_abs, real_inner_self_eq_norm_sq]
  rw [real_inner_comm ξ.1 m.1, real_inner_comm ξ.2 m.1, real_inner_comm ξ.2 ξ.1,
    real_inner_comm ξ.1 m.2, real_inner_comm ξ.2 m.2]; ring

private lemma integral_lyapunovQuad_affine_cholesky (a b c : ℝ) (m : PhaseSpace d)
    (c11 c12 c21 : ℝ) :
    ∫ ξ : PhaseSpace d,
        lyapunovQuad a b c (m.1 + (c11 • ξ.1 + c12 • ξ.2), m.2 + c21 • ξ.1)
        ∂eCholeskyNoiseMeasure d =
      lyapunovQuad a b c m +
        (d : ℝ) * (a * (c11 ^ 2 + c12 ^ 2) + b * c21 ^ 2 + c * (c11 * c21)) := by
  let γ : Measure (EuclideanSpace ℝ (Fin d)) := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hmeas_eq : eCholeskyNoiseMeasure d = γ.prod γ := rfl
  rw [hmeas_eq]
  have hexp : (fun ξ : PhaseSpace d ↦
      lyapunovQuad a b c (m.1 + (c11 • ξ.1 + c12 • ξ.2), m.2 + c21 • ξ.1)) = fun ξ ↦
      (lyapunovQuad a b c m + (a * c11 ^ 2 + b * c21 ^ 2 + c * c11 * c21) * ‖ξ.1‖ ^ 2 +
        (a * c12 ^ 2) * ‖ξ.2‖ ^ 2 + (2 * a * c11 * c12 + c * c12 * c21) * ⟪ξ.1, ξ.2⟫_ℝ) +
        (⟪(2 * a * c11 + c * c21) • m.1 + (c * c11 + 2 * b * c21) • m.2, ξ.1⟫_ℝ +
        ⟪(2 * a * c12) • m.1 + (c * c12) • m.2, ξ.2⟫_ℝ) :=
    funext (lyapunovQuad_affine_cholesky_expand a b c m c11 c12 c21)
  rw [hexp]
  have hn1 : Integrable (fun ξ : PhaseSpace d ↦ ‖ξ.1‖ ^ 2) (γ.prod γ) :=
    (integrable_norm_sq_stdGaussian d).comp_fst γ
  have hn2 : Integrable (fun ξ : PhaseSpace d ↦ ‖ξ.2‖ ^ 2) (γ.prod γ) :=
    (integrable_norm_sq_stdGaussian d).comp_snd γ
  have hcr : Integrable (fun ξ : PhaseSpace d ↦ ⟪ξ.1, ξ.2⟫_ℝ) (γ.prod γ) := by
    have hnorm := (IsGaussian.integrable_id (μ := γ)).norm
    exact (hnorm.mul_prod hnorm).mono' (by fun_prop) (ae_of_all _ fun ξ ↦ by
      rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm ξ.1 ξ.2)
  have hi1 (w : EuclideanSpace ℝ (Fin d)) :
      Integrable (fun ξ : PhaseSpace d ↦ ⟪w, ξ.1⟫_ℝ) (γ.prod γ) :=
    (integrable_inner_stdGaussian w).comp_fst γ
  have hi2 (w : EuclideanSpace ℝ (Fin d)) :
      Integrable (fun ξ : PhaseSpace d ↦ ⟪w, ξ.2⟫_ℝ) (γ.prod γ) :=
    (integrable_inner_stdGaussian w).comp_snd γ
  have hn1_int : ∫ ξ : PhaseSpace d, ‖ξ.1‖ ^ 2 ∂(γ.prod γ) = (d : ℝ) := by
    change ∫ ξ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), ‖ξ.1‖ ^ 2 ∂(γ.prod γ) = _
    rw [integral_fun_fst (f := fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2)]
    simp [γ, integral_norm_sq_stdGaussian]
  have hn2_int : ∫ ξ : PhaseSpace d, ‖ξ.2‖ ^ 2 ∂(γ.prod γ) = (d : ℝ) := by
    change ∫ ξ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), ‖ξ.2‖ ^ 2 ∂(γ.prod γ) = _
    rw [integral_fun_snd (f := fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2)]
    simp [γ, integral_norm_sq_stdGaussian]
  have hcr_int : ∫ ξ : PhaseSpace d, ⟪ξ.1, ξ.2⟫_ℝ ∂(γ.prod γ) = 0 := by
    rw [integral_prod _ hcr]; simp [γ, integral_inner_stdGaussian_eq_zero]
  have hi1_int (w : EuclideanSpace ℝ (Fin d)) :
      ∫ ξ : PhaseSpace d, ⟪w, ξ.1⟫_ℝ ∂(γ.prod γ) = 0 := by
    change ∫ ξ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), ⟪w, ξ.1⟫_ℝ ∂(γ.prod γ) = _
    rw [integral_fun_fst (f := fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪w, x⟫_ℝ)]
    simp [γ, integral_inner_stdGaussian_eq_zero]
  have hi2_int (w : EuclideanSpace ℝ (Fin d)) :
      ∫ ξ : PhaseSpace d, ⟪w, ξ.2⟫_ℝ ∂(γ.prod γ) = 0 := by
    change ∫ ξ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), ⟪w, ξ.2⟫_ℝ ∂(γ.prod γ) = _
    rw [integral_fun_snd (f := fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪w, x⟫_ℝ)]
    simp [γ, integral_inner_stdGaussian_eq_zero]
  rw [integral_add
      (f := fun ξ : PhaseSpace d ↦ lyapunovQuad a b c m + (a * c11 ^ 2 + b * c21 ^ 2 +
        c * c11 * c21) * ‖ξ.1‖ ^ 2 + (a * c12 ^ 2) * ‖ξ.2‖ ^ 2 +
        (2 * a * c11 * c12 + c * c12 * c21) * ⟪ξ.1, ξ.2⟫_ℝ)
      (g := fun ξ : PhaseSpace d ↦
        ⟪(2 * a * c11 + c * c21) • m.1 + (c * c11 + 2 * b * c21) • m.2, ξ.1⟫_ℝ +
        ⟪(2 * a * c12) • m.1 + (c * c12) • m.2, ξ.2⟫_ℝ)
      ((((integrable_const _).add (hn1.const_mul _)).add (hn2.const_mul _)).add (hcr.const_mul _))
      ((hi1 _).add (hi2 _)),
    integral_add4 _ (integrable_const _) (hn1.const_mul _) (hn2.const_mul _) (hcr.const_mul _),
    integral_add (f := fun ξ : PhaseSpace d ↦ ⟪(2 * a * c11 + c * c21) • m.1 +
      (c * c11 + 2 * b * c21) • m.2, ξ.1⟫_ℝ) (hi1 _) (hi2 _),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_const_mul, hn1_int, hn2_int, hcr_int, hi1_int, hi2_int]; ring

/-- Exact second-moment expectation of the Cholesky Gaussian noise `(Δ_x, Δ_v)` in
`eCholeskyStep`. -/
theorem integral_norm_sq_choleskyNoise (φ t : ℝ) {n : ℕ} (τ : Fin n → ℝ) :
    ∫ ξ : PhaseSpace d,
        (‖(eCholeskyStep φ t τ (0, 0) ξ).1‖ ^ 2 + ‖(eCholeskyStep φ t τ (0, 0) ξ).2‖ ^ 2)
        ∂eCholeskyNoiseMeasure d =
      (d : ℝ) * ((Real.sin φ) ^ 2 * sigmaXX φ t τ + (1 - (Real.cos φ) ^ (2 * n))) := by
  let c11 := Real.sin φ * (sigmaXV φ t τ / Real.sqrt (sigmaVV φ n))
  let c12 := Real.sin φ * Real.sqrt (sigmaXX φ t τ - (sigmaXV φ t τ) ^ 2 / sigmaVV φ n)
  let c21 := Real.sqrt (1 - (Real.cos φ) ^ (2 * n))
  have heq : (fun ξ : PhaseSpace d ↦
      ‖(eCholeskyStep φ t τ (0, 0) ξ).1‖ ^ 2 + ‖(eCholeskyStep φ t τ (0, 0) ξ).2‖ ^ 2) =
      fun ξ : PhaseSpace d ↦
        lyapunovQuad 1 1 0 ((0 : EuclideanSpace ℝ (Fin d)) + (c11 • ξ.1 + c12 • ξ.2),
          (0 : EuclideanSpace ℝ (Fin d)) + c21 • ξ.1) := by
    ext ξ; simp only [eCholeskyStep_def, lyapunovQuad_apply, smul_zero, add_zero, zero_add,
      smul_add, smul_smul, one_mul, zero_mul, c11, c12, c21]
  rw [heq]
  convert integral_lyapunovQuad_affine_cholesky (d := d) 1 1 0 (0, 0) c11 c12 c21 using 1
  simp only [lyapunovQuad_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, inner_zero_left, add_zero, one_mul, zero_add]
  rw [cholesky_xx_sq_eq φ t τ, cholesky_vv_sq_eq φ n]; ring

/-- Poisson expectation bound on the Cholesky noise second moment: at most `2 * d * lam * t`
for `0 ≤ lam` and `0 ≤ t ≤ 1`. -/
theorem poissonExp_norm_sq_choleskyNoise_le {lam t : ℝ} (hlam : 0 ≤ lam) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (φ : ℝ) :
    ∫ n : ℕ, (∫ τ, (∫ ξ : PhaseSpace d,
        (‖(eCholeskyStep φ t τ (0, 0) ξ).1‖ ^ 2 + ‖(eCholeskyStep φ t τ (0, 0) ξ).2‖ ^ 2)
        ∂eCholeskyNoiseMeasure d) ∂(orderStatMeasure n t))
        ∂(poissonMeasure (lam * t).toNNReal) ≤
      2 * (d : ℝ) * lam * t := by
  have hr : (lam * t).toNNReal = ⟨lam * t, mul_nonneg hlam ht0⟩ := by
    ext; exact Real.coe_toNNReal _ (mul_nonneg hlam ht0)
  simp_rw [integral_norm_sq_choleskyNoise, integral_const_mul, hr]
  have hmul := mul_le_mul_of_nonneg_left
    (poissonExp_traceFactor_le hlam ht0 ht1 φ) (Nat.cast_nonneg d)
  linarith

/-- Expectation bound for `lyapunovQuad a b c (eCholeskyStep φ t τ p ξ)` under standard Gaussian
noise `eCholeskyNoiseMeasure d`. -/
theorem integral_lyapunovQuad_eCholeskyStep_le (a b c φ t : ℝ) {n : ℕ} (τ : Fin n → ℝ)
    (p : PhaseSpace d) :
    ∫ ξ : PhaseSpace d, lyapunovQuad a b c (eCholeskyStep φ t τ p ξ) ∂eCholeskyNoiseMeasure d ≤
      lyapunovQuad a b c (p.1 + coeffA φ t τ • p.2, coeffB φ n • p.2) +
        (max |a| |b| + |c| / 2) * (d : ℝ) *
          ((Real.sin φ) ^ 2 * sigmaXX φ t τ + (1 - (Real.cos φ) ^ (2 * n))) := by
  let m : PhaseSpace d := (p.1 + coeffA φ t τ • p.2, coeffB φ n • p.2)
  let c11 := Real.sin φ * (sigmaXV φ t τ / Real.sqrt (sigmaVV φ n))
  let c12 := Real.sin φ * Real.sqrt (sigmaXX φ t τ - (sigmaXV φ t τ) ^ 2 / sigmaVV φ n)
  let c21 := Real.sqrt (1 - (Real.cos φ) ^ (2 * n))
  have heq : (fun ξ : PhaseSpace d ↦ lyapunovQuad a b c (eCholeskyStep φ t τ p ξ)) =
      fun ξ : PhaseSpace d ↦ lyapunovQuad a b c (m.1 + (c11 • ξ.1 + c12 • ξ.2),
        m.2 + c21 • ξ.1) := by
    ext ξ; simp only [eCholeskyStep_def, m, c11, c12, c21, smul_add, smul_smul, add_assoc]
  rw [heq, integral_lyapunovQuad_affine_cholesky]
  have hcross : |c * (c11 * c21)| ≤ (|c| / 2) * ((c11 ^ 2 + c12 ^ 2) + c21 ^ 2) := by
    rw [abs_mul]
    have h2 : 2 * |c11 * c21| ≤ c11 ^ 2 + c21 ^ 2 := by
      rw [abs_mul, ← sq_abs c11, ← sq_abs c21]; nlinarith [sq_nonneg (|c11| - |c21|)]
    nlinarith [abs_nonneg c, sq_nonneg c12]
  have hdiag : a * (c11 ^ 2 + c12 ^ 2) + b * c21 ^ 2 + c * (c11 * c21) ≤
      (max |a| |b| + |c| / 2) * ((c11 ^ 2 + c12 ^ 2) + c21 ^ 2) := by
    have ha1 := mul_le_mul_of_nonneg_right ((le_abs_self a).trans (le_max_left |a| |b|))
      (by positivity : 0 ≤ c11 ^ 2 + c12 ^ 2)
    have hb1 := mul_le_mul_of_nonneg_right ((le_abs_self b).trans (le_max_right |a| |b|))
      (sq_nonneg c21)
    linarith [(le_abs_self (c * (c11 * c21))).trans hcross]
  have hmul := mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg d)
  rw [cholesky_xx_sq_eq φ t τ, cholesky_vv_sq_eq φ n] at hmul ⊢; dsimp [m] at hmul ⊢; linarith

end GaussianMoments

/-! ### 2. Explicit Lyapunov Parameters and Algebraic Signs (`main.tex:1085-1091`) -/

section LyapunovParams

/-- Squared-gradient growth factor `L₁ = 2 L²` arising from Assumption 1. -/
@[expose] def lyapL1 (L : ℝ) : ℝ := 2 * L ^ 2

/-- Definitional unfolding of `lyapL1`. -/
theorem lyapL1_def (L : ℝ) : lyapL1 L = 2 * L ^ 2 := rfl

/-- Young-inequality balance constant `Υ = √(2 L² / κ)`. -/
@[expose] def lyapUpsilon (L κ : ℝ) : ℝ := Real.sqrt (lyapL1 L / κ)

/-- Definitional unfolding of `lyapUpsilon`. -/
theorem lyapUpsilon_def (L κ : ℝ) : lyapUpsilon L κ = Real.sqrt (lyapL1 L / κ) := rfl

/-- Cross-term weight `r = Υ + (1 / 2) min (λ sin² φ - 2 Υ, 2 λ (1 - cos φ) - Υ)`. -/
@[expose] def lyapR (L κ φ lam : ℝ) : ℝ :=
  lyapUpsilon L κ + (1 / 2) * min (lam * Real.sin φ ^ 2 - 2 * lyapUpsilon L κ)
    (2 * lam * (1 - Real.cos φ) - lyapUpsilon L κ)

/-- Definitional unfolding of `lyapR`. -/
theorem lyapR_def (L κ φ lam : ℝ) :
    lyapR L κ φ lam = lyapUpsilon L κ + (1 / 2) * min (lam * Real.sin φ ^ 2 - 2 * lyapUpsilon L κ)
      (2 * lam * (1 - Real.cos φ) - lyapUpsilon L κ) := rfl

/-- Position quadratic weight `a = (r / 2) λ (1 - cos φ)`. -/
@[expose] def lyapA (L κ φ lam : ℝ) : ℝ := (lyapR L κ φ lam / 2) * lam * (1 - Real.cos φ)

/-- Definitional unfolding of `lyapA`. -/
theorem lyapA_def (L κ φ lam : ℝ) :
    lyapA L κ φ lam = (lyapR L κ φ lam / 2) * lam * (1 - Real.cos φ) := rfl

/-- Velocity quadratic weight `b = 1`. -/
@[expose] def lyapB : ℝ := 1

/-- Definitional unfolding of `lyapB`. -/
theorem lyapB_def : lyapB = 1 := rfl

/-- Cross quadratic weight `c = r`. -/
@[expose] def lyapC (L κ φ lam : ℝ) : ℝ := lyapR L κ φ lam

/-- Definitional unfolding of `lyapC`. -/
theorem lyapC_def (L κ φ lam : ℝ) : lyapC L κ φ lam = lyapR L κ φ lam := rfl

/-- Closed-form identity `lyapUpsilon L κ = √2 L / √κ` for `0 < L` and `0 < κ`. -/
theorem lyapUpsilon_eq {L κ : ℝ} (hL : 0 < L) (hκ : 0 < κ) :
    lyapUpsilon L κ = Real.sqrt 2 * L / Real.sqrt κ := by
  rw [lyapUpsilon_def, lyapL1_def]
  have hsq : (Real.sqrt 2 * L / Real.sqrt κ) ^ 2 = 2 * L ^ 2 / κ := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hκ.le]
  rw [← hsq, Real.sqrt_sq (by positivity)]

/-- Strict positivity of `lyapUpsilon L κ` for `0 < L` and `0 < κ`. -/
theorem lyapUpsilon_pos {L κ : ℝ} (hL : 0 < L) (hκ : 0 < κ) : 0 < lyapUpsilon L κ := by
  rw [lyapUpsilon_eq hL hκ]; positivity

/-- Algebraic identity `L₁ * Υ⁻¹ = κ * Υ` for `0 < L` and `0 < κ`. -/
theorem lyapL1_mul_inv_lyapUpsilon {L κ : ℝ} (hL : 0 < L) (hκ : 0 < κ) :
    lyapL1 L * (lyapUpsilon L κ)⁻¹ = κ * lyapUpsilon L κ := by
  have hup := lyapUpsilon_pos hL hκ
  have hsq : (lyapUpsilon L κ) ^ 2 = lyapL1 L / κ := by
    rw [lyapUpsilon_def, Real.sq_sqrt (div_nonneg (by rw [lyapL1_def]; positivity) hκ.le)]
  have hL1 : lyapL1 L = κ * (lyapUpsilon L κ) ^ 2 := by rw [hsq, mul_div_cancel₀ _ hκ.ne']
  rw [hL1]; field_simp

private lemma two_mul_lyapUpsilon_lt {L κ φ lam : ℝ} (hL : 0 < L) (hκ : 0 < κ)
    (hlam : LambdaCondition L κ φ lam) : 2 * lyapUpsilon L κ < lam * Real.sin φ ^ 2 := by
  rw [lyapUpsilon_eq hL hκ, show 2 * (Real.sqrt 2 * L / Real.sqrt κ) =
    2 * Real.sqrt 2 * L / Real.sqrt κ by ring]; exact hlam.two_mul_lt_lam_mul_sin_sq

private lemma lyapUpsilon_lt_two_mul_lam {L κ φ lam : ℝ} (hL : 0 < L) (hκ : 0 < κ)
    (hlam : LambdaCondition L κ φ lam) : lyapUpsilon L κ < 2 * lam * (1 - Real.cos φ) := by
  rw [lyapUpsilon_eq hL hκ]; exact hlam.lt_two_mul_lam_mul_one_sub_cos

/-- Lower bound `Υ < r` under `LambdaCondition`. -/
theorem lyapUpsilon_lt_lyapR {L κ φ lam : ℝ} (hL : 0 < L) (hκ : 0 < κ)
    (hlam : LambdaCondition L κ φ lam) : lyapUpsilon L κ < lyapR L κ φ lam := by
  rw [lyapR_def]; linarith [lt_min (sub_pos.mpr (two_mul_lyapUpsilon_lt hL hκ hlam))
    (sub_pos.mpr (lyapUpsilon_lt_two_mul_lam hL hκ hlam))]

/-- Upper bound `r < λ sin² φ - Υ` under `LambdaCondition`. -/
theorem lyapR_lt_lam_sin_sq_sub_lyapUpsilon {L κ φ lam : ℝ} (hL : 0 < L) (hκ : 0 < κ)
    (hlam : LambdaCondition L κ φ lam) :
    lyapR L κ φ lam < lam * Real.sin φ ^ 2 - lyapUpsilon L κ := by
  have := two_mul_lyapUpsilon_lt hL hκ hlam
  rw [lyapR_def]; linarith [min_le_left (lam * Real.sin φ ^ 2 - 2 * lyapUpsilon L κ)
    (2 * lam * (1 - Real.cos φ) - lyapUpsilon L κ)]

/-- Upper bound `r < 2 λ (1 - cos φ)` under `LambdaCondition`. -/
theorem lyapR_lt_two_mul_lam_one_sub_cos {L κ φ lam : ℝ} (hL : 0 < L) (hκ : 0 < κ)
    (hlam : LambdaCondition L κ φ lam) :
    lyapR L κ φ lam < 2 * lam * (1 - Real.cos φ) := by
  have := lyapUpsilon_lt_two_mul_lam hL hκ hlam
  rw [lyapR_def]; linarith [min_le_right (lam * Real.sin φ ^ 2 - 2 * lyapUpsilon L κ)
    (2 * lam * (1 - Real.cos φ) - lyapUpsilon L κ)]

/-- Strict positivity of `lyapC`. -/
theorem lyapC_pos {L κ φ lam : ℝ} (hL : 0 < L) (hκ : 0 < κ)
    (hlam : LambdaCondition L κ φ lam) : 0 < lyapC L κ φ lam := by
  rw [lyapC_def]; exact (lyapUpsilon_pos hL hκ).trans (lyapUpsilon_lt_lyapR hL hκ hlam)

/-- Strict positivity of `lyapB`. -/
theorem lyapB_pos : 0 < lyapB := by rw [lyapB_def]; norm_num

/-- Strict positivity of `lyapA`. -/
theorem lyapA_pos {L κ φ lam : ℝ} (hL : 0 < L) (hκ : 0 < κ)
    (hlam : LambdaCondition L κ φ lam) : 0 < lyapA L κ φ lam := by
  rw [lyapA_def, ← lyapC_def]
  have := lyapC_pos hL hκ hlam; have := hlam.lam_pos hL.le hκ; have := hlam.one_sub_cos_phi_pos
  positivity

/-- Positive-definiteness condition `c² / 4 < a b` for `(lyapA, lyapB, lyapC)`. -/
theorem lyapC_sq_div_four_lt {L κ φ lam : ℝ} (hL : 0 < L) (hκ : 0 < κ)
    (hlam : LambdaCondition L κ φ lam) :
    (lyapC L κ φ lam) ^ 2 / 4 < lyapA L κ φ lam * lyapB := by
  have hc := lyapC_pos hL hκ hlam
  have hr : lyapC L κ φ lam < 2 * lam * (1 - Real.cos φ) := by
    rw [lyapC_def]; exact lyapR_lt_two_mul_lam_one_sub_cos hL hκ hlam
  rw [lyapA_def, lyapB_def, ← lyapC_def]; nlinarith

/-- Key linear drift sign for the position coefficient: `κ c - L₁ Υ⁻¹ b > 0`. -/
theorem lyap_alpha_coeff_pos {L κ φ lam : ℝ} (hL : 0 < L) (hκ : 0 < κ)
    (hlam : LambdaCondition L κ φ lam) :
    0 < κ * lyapC L κ φ lam - lyapL1 L * (lyapUpsilon L κ)⁻¹ * lyapB := by
  rw [lyapB_def, mul_one, lyapL1_mul_inv_lyapUpsilon hL hκ, lyapC_def]
  have := mul_pos hκ (sub_pos.mpr (lyapUpsilon_lt_lyapR hL hκ hlam)); linarith

/-- Key linear drift sign for the velocity coefficient: `b (λ sin² φ - Υ) - c > 0`. -/
theorem lyap_beta_coeff_pos {L κ φ lam : ℝ} (hL : 0 < L) (hκ : 0 < κ)
    (hlam : LambdaCondition L κ φ lam) :
    0 < lyapB * (lam * Real.sin φ ^ 2 - lyapUpsilon L κ) - lyapC L κ φ lam := by
  rw [lyapB_def, one_mul, lyapC_def]; linarith [lyapR_lt_lam_sin_sq_sub_lyapUpsilon hL hκ hlam]

/-- Exact cancellation of the cross-term linear drift coefficient:
`2 a - c λ (1 - cos φ) = 0`. -/
theorem lyap_delta_coeff_eq_zero (L κ φ lam : ℝ) :
    2 * lyapA L κ φ lam - lyapC L κ φ lam * lam * (1 - Real.cos φ) = 0 := by
  rw [lyapA_def, lyapC_def]; ring

end LyapunovParams

end Papers.arxiv_2606_13234
