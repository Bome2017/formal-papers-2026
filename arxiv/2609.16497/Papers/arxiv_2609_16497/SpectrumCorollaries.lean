module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henock Mwanza Lubukayi, Mechack Kabanga
   Ntolo, "Locally calibrated and mesh-free inference for spatial point distributions:
   closed-form null, contamination law, and detectability threshold", arXiv:2609.16497 (v1),
   https://arxiv.org/abs/2609.16497. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_16497.GaussianRigidity
public import Papers.arxiv_2609_16497.SecondOrderMoment

import Papers.arxiv_2609_16497.CalibratedNull
import TauCeti.Analysis.Calculus.Gradient

/-!
# Normalized Covariance Spectrum Corollaries and Non-Vacuity Witnesses

This module formalizes the Section 2.2 spectral corollaries and Section 2.1 non-vacuity witnesses
of Lubukayi and Ntolo (`arXiv:2609.16497v1`):

1. The exact Hessian-spectrum shift `s_{(k)}(x, σ) = 1 + σ^2 λ_{(k)}(H(log L)(x, σ))` for the
   ascendingly ordered normalized covariance eigenvalues (`main.tex:152`).
2. Complete spatial randomness (CSR) unit-spectrum identities `s_{(k)} = 1` for the untruncated
   Gaussian kernel and `s_{(k)} / C_d(τ) = 1` for the `τ`-truncated Gaussian kernel
   (`main.tex:155, 163`).
3. Concrete non-vacuity witnesses for Proposition 2.1 on a two-point atomic measure and for the
   hypotheses of Theorem 2.2 on `gaussianKernel σ`.

## Main declarations

- `normalizedSpectrumInc_eq_one_add_spatialHessian`: ascending normalized spectrum expressed via
  the ascending eigenvalues of the spatial Hessian `H(log L)(x, σ)` (Section 2.2).
- `normalizedSpectrumInc_gaussianKernel_csr`: unit normalized spectrum under CSR for the
  untruncated Gaussian kernel (Section 2.2).
- `correctedNormalizedSpectrumInc_truncatedGaussianKernel_csr`: unit truncation-corrected
  normalized spectrum under CSR for the `τ`-truncated Gaussian kernel (Section 2.2).
- `prop_2_1_atomic_witness`: non-degenerate two-point atomic witness satisfying all Proposition 2.1
  hypotheses with `localCov (gaussianKernel σ) lam 0 ≠ 0`.
- `thm_2_2_gaussian_witness`: witness verifying that `gaussianKernel σ` satisfies all hypotheses
  of Theorem 2.2 (`gaussian_rigidity`).

## Source correspondence

- Section 2.2 (`main.tex:147-164`): `normalizedSpectrumInc_eq_one_add_spatialHessian`,
  `normalizedSpectrumInc_gaussianKernel_csr`,
  `correctedNormalizedSpectrumInc_truncatedGaussianKernel_csr`.
- Section 2.1, Proposition 2.1 (`main.tex:100-120`): `prop_2_1_atomic_witness`.
- Section 2.1, Theorem 2.2 (`main.tex:125-145`): `thm_2_2_gaussian_witness`.
-/

public section

noncomputable section

open Finset MeasureTheory Real Set
open scoped BigOperators ENNReal Gradient Matrix

namespace Papers.arxiv_2609_16497

section SpectrumCorollaries

private lemma isFiniteMeasure_of_isFiniteAtomicMeasure {d : ℕ}
    {lam : Measure (EuclideanSpace ℝ (Fin d))} (hlam : IsFiniteAtomicMeasure lam) :
    IsFiniteMeasure lam := by
  obtain ⟨n, c, y, _, rfl⟩ := (isFiniteAtomicMeasure_def lam).mp hlam
  refine Finset.sum_induction (fun i ↦ ENNReal.ofReal (c i) • Measure.dirac (y i))
    (fun μ ↦ IsFiniteMeasure μ) (fun _ _ _ _ ↦ inferInstance) inferInstance fun i _ ↦ ?_
  exact ⟨by simp [smul_apply, ENNReal.ofReal_lt_top]⟩

private lemma integrable_two_mul_gaussianKernel_of_isFiniteAtomicMeasure {d : ℕ}
    {lam : Measure (EuclideanSpace ℝ (Fin d))} (hlam : IsFiniteAtomicMeasure lam)
    (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ gaussianKernel (2 * σ) (x - y)) lam := by
  have : IsFiniteMeasure lam := isFiniteMeasure_of_isFiniteAtomicMeasure hlam
  refine (integrable_const (1 : ℝ)).mono'
    (Continuous.aestronglyMeasurable (by simp only [gaussianKernel_def]; fun_prop))
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (gaussianKernel_pos (2 * σ) (x - y)).le]
  exact gaussianKernel_le_one (2 * σ) (x - y)

/-- Spectral shift identity for the ascendingly ordered normalized covariance eigenvalues:
`s_{(k)}(x, σ) = 1 + σ^2 * λ_{(k)}(H(log L)(x, σ))` (Section 2.2, `main.tex:152`). -/
theorem normalizedSpectrumInc_eq_one_add_spatialHessian {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {lam : Measure (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hint : Integrable (fun y ↦ gaussianKernel (2 * σ) (x - y)) lam)
    (hL : 0 < smoothedIntensity (gaussianKernel σ) lam x)
    (hCov : (localCov (gaussianKernel σ) lam x).IsHermitian)
    (hH : (spatialHessian
      (fun z ↦ Real.log (smoothedIntensity (gaussianKernel σ) lam z)) x).IsHermitian) :
    ∀ k : Fin (Fintype.card (Fin d)),
      normalizedSpectrumInc hCov σ k = 1 + σ ^ 2 * hH.eigenvaluesInc k := by
  intro k
  have heq := localCov_eq_smul_one_add_smul_spatialHessian hσ hint hL
  have hAff :
      (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ) +
        σ ^ 4 • spatialHessian
          (fun z ↦ Real.log (smoothedIntensity (gaussianKernel σ) lam z)) x).IsHermitian :=
    hH.smul_one_add_smul_real (σ ^ 2) (σ ^ 4)
  have hcongr := Matrix.IsHermitian.eigenvaluesInc_congr heq hCov hAff
  have heig := hH.eigenvaluesInc_smul_one_add_real_of_nonneg (σ ^ 2) (by positivity : 0 ≤ σ ^ 4)
    hAff k
  rw [normalizedSpectrumInc_def, congrFun hcongr k, heig]
  have hσne : σ ≠ 0 := hσ.ne'
  field_simp

/-- Under complete spatial randomness (`λ = ρ • volume`, `ρ > 0`), every ascendingly ordered
normalized covariance eigenvalue of the untruncated Gaussian kernel equals `1`
(Section 2.2, `main.tex:155`). -/
theorem normalizedSpectrumInc_gaussianKernel_csr {d : ℕ} {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin d))
    (hS : (localCov (gaussianKernel σ) ((ENNReal.ofReal ρ) • volume) x).IsHermitian) :
    ∀ k : Fin (Fintype.card (Fin d)), normalizedSpectrumInc hS σ k = 1 := by
  intro k
  have heq := localCov_gaussianKernel_csr hρ hσ x
  have h1 : ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian :=
    Matrix.IsHermitian.smul_one_real (σ ^ 2)
  have hcongr := Matrix.IsHermitian.eigenvaluesInc_congr heq hS h1
  have heig := Matrix.IsHermitian.eigenvaluesInc_smul_one_real (σ ^ 2) h1 k
  rw [normalizedSpectrumInc_def, congrFun hcongr k, heig]
  exact div_self (by positivity)

/-- Under complete spatial randomness (`λ = ρ • volume`, `ρ > 0`), dividing the normalized
covariance eigenvalues of the `τ`-truncated Gaussian kernel by `C_d(τ)` restores `1` for
every `1 ≤ d` (Section 2.2, `main.tex:163`). -/
theorem correctedNormalizedSpectrumInc_truncatedGaussianKernel_csr {d : ℕ} (hd : 1 ≤ d)
    {ρ σ τ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) (hτ : 0 < τ) (x : EuclideanSpace ℝ (Fin d))
    (hS : (localCov (truncatedGaussianKernel σ τ) ((ENNReal.ofReal ρ) • volume) x).IsHermitian) :
    ∀ k : Fin (Fintype.card (Fin d)), correctedNormalizedSpectrumInc hS σ τ k = 1 := by
  intro k
  have heq := localCov_truncatedGaussianKernel_csr hd hρ hσ hτ x
  have h1 : ((σ ^ 2 * truncFactor d τ) • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian :=
    Matrix.IsHermitian.smul_one_real (σ ^ 2 * truncFactor d τ)
  have hcongr := Matrix.IsHermitian.eigenvaluesInc_congr heq hS h1
  have heig := Matrix.IsHermitian.eigenvaluesInc_smul_one_real (σ ^ 2 * truncFactor d τ) h1 k
  rw [correctedNormalizedSpectrumInc_def, normalizedSpectrumInc_def, congrFun hcongr k, heig]
  have hσne : σ ≠ 0 := hσ.ne'
  have hCne : truncFactor d τ ≠ 0 := (truncFactor_pos hd hτ).ne'
  field_simp

/-- Concrete non-vacuity witness for Proposition 2.1 on the two-point atomic measure
`δ_0 + δ_{e₀}` (`1 ≤ d`, any scale `σ`), verifying finite atomicity, kernel integrability, strictly
positive smoothed intensity everywhere, and non-vanishing local covariance at the origin. -/
theorem prop_2_1_atomic_witness {d : ℕ} (hd : 1 ≤ d) (σ : ℝ) :
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
    let lam : Measure (EuclideanSpace ℝ (Fin d)) :=
      Measure.dirac (0 : EuclideanSpace ℝ (Fin d)) + Measure.dirac e₀
    IsFiniteAtomicMeasure lam ∧
      (∀ x, Integrable (fun y ↦ gaussianKernel (2 * σ) (x - y)) lam) ∧
      (∀ x, 0 < smoothedIntensity (gaussianKernel σ) lam x) ∧
      localCov (gaussianKernel σ) lam 0 ≠ 0 := by
  dsimp only
  set i₀ : Fin d := ⟨0, by omega⟩
  set e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ (1 : ℝ)
  set lam : Measure (EuclideanSpace ℝ (Fin d)) :=
    Measure.dirac (0 : EuclideanSpace ℝ (Fin d)) + Measure.dirac e₀
  have hAtom : IsFiniteAtomicMeasure lam := by
    rw [isFiniteAtomicMeasure_def]
    refine ⟨2, fun _ ↦ 1, ![0, e₀], fun _ ↦ zero_le_one, ?_⟩
    simp [Fin.sum_univ_two, lam]
  have hint : ∀ x, Integrable (fun y ↦ gaussianKernel (2 * σ) (x - y)) lam :=
    integrable_two_mul_gaussianKernel_of_isFiniteAtomicMeasure hAtom σ
  have hL : ∀ x, 0 < smoothedIntensity (gaussianKernel σ) lam x := by
    intro x
    rw [smoothedIntensity_def,
      integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top),
      integral_dirac, integral_dirac]
    exact add_pos (gaussianKernel_pos σ (x - 0)) (gaussianKernel_pos σ (x - e₀))
  refine ⟨hAtom, hint, hL, ?_⟩
  have hL0 : smoothedIntensity (gaussianKernel σ) lam 0 = 1 + gaussianKernel σ e₀ := by
    rw [smoothedIntensity_def,
      integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top),
      integral_dirac, integral_dirac, sub_zero, zero_sub, gaussianKernel_zero,
      gaussianKernel_neg]
  have hμ0 : localMean (gaussianKernel σ) lam 0 =
      ((1 + gaussianKernel σ e₀)⁻¹ * gaussianKernel σ e₀) • e₀ := by
    rw [localMean_def, hL0,
      integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top),
      integral_dirac, integral_dirac, sub_zero, zero_sub, gaussianKernel_neg, smul_zero,
      zero_add, smul_smul]
  have hμ_coord : localMean (gaussianKernel σ) lam 0 i₀ =
      gaussianKernel σ e₀ / (1 + gaussianKernel σ e₀) := by
    rw [hμ0, PiLp.smul_apply, smul_eq_mul]
    have he₀ : e₀ i₀ = 1 := by simp [e₀]
    rw [he₀, mul_one, inv_mul_eq_div]
  have hcov_entry : localCov (gaussianKernel σ) lam 0 i₀ i₀ =
      gaussianKernel σ e₀ / (1 + gaussianKernel σ e₀) ^ 2 := by
    rw [localCov_apply,
      integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top),
      integral_dirac, integral_dirac, hL0, hμ_coord, sub_zero, zero_sub, gaussianKernel_zero,
      gaussianKernel_neg]
    have he₀ : e₀ i₀ = 1 := by simp [e₀]
    have h0 : (0 : EuclideanSpace ℝ (Fin d)) i₀ = 0 := rfl
    rw [h0, he₀]
    have hw_pos : 0 < gaussianKernel σ e₀ := gaussianKernel_pos σ e₀
    have hden : 1 + gaussianKernel σ e₀ ≠ 0 := by positivity
    field_simp
    ring
  have hcov_pos : 0 < localCov (gaussianKernel σ) lam 0 i₀ i₀ := by
    rw [hcov_entry]
    have hw_pos : 0 < gaussianKernel σ e₀ := gaussianKernel_pos σ e₀
    positivity
  intro hzero
  have hzero_entry : localCov (gaussianKernel σ) lam 0 i₀ i₀ = 0 := by
    rw [hzero]
    rfl
  linarith

/-- Non-vacuity and converse witness for Theorem 2.2: for any `0 < σ`, `gaussianKernel σ` is
strictly positive, differentiable, integrable over `volume`, and satisfies the first-order
Tweedie–Miyasawa identity on every finite atomic measure `lam` at every point `x` with positive
smoothed intensity. -/
theorem thm_2_2_gaussian_witness {d : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    let K : EuclideanSpace ℝ (Fin d) → ℝ := gaussianKernel σ
    (∀ u, 0 < K u) ∧
      Differentiable ℝ K ∧
      Integrable K volume ∧
      ∀ lam : Measure (EuclideanSpace ℝ (Fin d)), IsFiniteAtomicMeasure lam →
        ∀ x : EuclideanSpace ℝ (Fin d), 0 < smoothedIntensity K lam x →
          localMean K lam x - x =
            σ ^ 2 • gradient (fun z ↦ Real.log (smoothedIntensity K lam z)) x := by
  dsimp only
  refine ⟨gaussianKernel_pos σ, ?_, integrable_gaussianKernel d hσ, fun lam hlam x hL ↦ ?_⟩
  · intro u
    have hnorm : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖ ^ 2) u := by
      simpa using
        (TauCeti.hasGradientAt_norm_sq_sub (0 : EuclideanSpace ℝ (Fin d)) u).differentiableAt
    have hexp : DifferentiableAt ℝ (fun t : ℝ ↦ Real.exp (-t / (2 * σ ^ 2))) (‖u‖ ^ 2) := by
      fun_prop
    have hcomp : DifferentiableAt ℝ
        ((fun t : ℝ ↦ Real.exp (-t / (2 * σ ^ 2))) ∘
          fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖ ^ 2) u :=
      hexp.comp u hnorm
    have hfun : gaussianKernel (d := d) σ =
        (fun t : ℝ ↦ Real.exp (-t / (2 * σ ^ 2))) ∘
          fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖ ^ 2 := by
      ext w; simp [gaussianKernel_def]
    rwa [hfun]
  · exact localMean_sub_eq_smul_gradient_log_smoothedIntensity hσ
      (integrable_two_mul_gaussianKernel_of_isFiniteAtomicMeasure hlam σ x) hL

end SpectrumCorollaries

end Papers.arxiv_2609_16497
