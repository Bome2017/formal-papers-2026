module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zilin You, Zhenli Xu, Wei Cai, "Multiscale
   Fourier Neural Operator for Inverse Wave Scattering in Highly Oscillatory Media",
   arXiv:2606.08448, https://arxiv.org/abs/2606.08448v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08448.HelmholtzScattering
public import Mathlib.Order.Filter.Extr
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Multi-Source FWI Observation Operator and Gaussian Point-Source Regularization

This module formalizes in Lean with standard Lean axioms the discrete observation model,
variational objective, and Gaussian point-source regularization for acoustic full-waveform
inversion (FWI) on $\mathbb{R}^d$:

1. **Multi-source / multi-receiver observation matrix and regularized FWI objective**:
   Clean and additive-noise complex observation matrices $Y^\delta \in \mathbb{C}^{M \times N}$ for
   $M$ sources and $N$ receivers, the normalized $\ell^2$ / Frobenius data-misfit functional, its
   exact real-imaginary channel decomposition, zero-misfit identifiability on nonempty arrays,
   ground-truth noise residual $(M N)^{-1} \|\epsilon\|_F^2$, and global optimality for the
   regularized FWI objective $\mathcal{J}(\alpha) = \mathcal{L}(\alpha) + \mathcal{R}(\alpha)$.

2. **Gaussian point-source regularization**:
   The unnormalized Gaussian source profile $\exp(-\|x - x_s\|^2 / (2 \sigma_\varepsilon^2))$ and
   its mass-normalized counterpart $(2 \pi \sigma_\varepsilon^2)^{-d/2} \exp(-\|x - x_s\|^2 /
   (2 \sigma_\varepsilon^2))$ on $\mathbb{R}^d$, proving global $C^\infty$ smoothness, strict
   positivity, sharp upper bound $1$ attained uniquely at $x_s$ when $\sigma_\varepsilon \neq 0$,
   radial and orthogonal invariance, exponential pointwise decay off $x_s$ as
   $\sigma_\varepsilon \to 0^+$, unit $L^1(\mathbb{R}^d)$ mass, and distributional convergence to
   $\varphi(x_s)$ against every bounded continuous test function $\varphi : \mathbb{R}^d \to
   \mathbb{R}$.

## Main declarations

* `Papers.arxiv_2606_08448.cleanObsMatrix`, `Papers.arxiv_2606_08448.noisyObsMatrix`,
  `Papers.arxiv_2606_08448.fwiDataMisfit`, `Papers.arxiv_2606_08448.fwiObjective`: multi-source
  observation operators, Frobenius misfit, and regularized FWI objective.
* `Papers.arxiv_2606_08448.gaussianSourceApprox`,
  `Papers.arxiv_2606_08448.normalizedGaussianSource`,
  `Papers.arxiv_2606_08448.integral_normalizedGaussianSource`,
  `Papers.arxiv_2606_08448.tendsto_integral_normalizedGaussianSource_mul`: Gaussian point-source
  regularization, total integral identity, and Dirac delta approximation as
  $\sigma_\varepsilon \to 0^+$.

## Source correspondence

* `arXiv:2606.08448`, Section 2 (Eqs. (6)–(7), lines 122–161):
  `cleanObsMatrix`, `noisyObsMatrix`, `fwiDataMisfit`, `fwiDataMisfit_eq_frobenius`,
  `fwiDataMisfit_eq_re_im`, `fwiDataMisfit_eq_zero_iff`, `fwiDataMisfit_noisyObsMatrix`,
  `fwiObjective`, `isMinOn_fwiObjective_of_cleanObsMatrix_eq`.
* `arXiv:2606.08448`, Section 4.1 (Eq. (33), lines 679–686):
  `gaussianSourceApprox`, `normalizedGaussianSource`, `contDiff_gaussianSourceApprox`,
  `gaussianSourceApprox_pos`, `gaussianSourceApprox_le_one`, `gaussianSourceApprox_eq_one_iff`,
  `tendsto_gaussianSourceApprox_nhdsGT_zero`, `integral_normalizedGaussianSource`,
  `tendsto_integral_normalizedGaussianSource_mul`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_08448

open Filter InnerProductSpace MeasureTheory
open scoped Topology RealInnerProductSpace Matrix.Norms.Frobenius

/-! ### Multi-source / multi-receiver observation matrix and regularized FWI objective -/

section FWIObservationAndObjective

variable {d M N : ℕ}

/-- Noise-free $M \times N$ complex observation matrix whose $(m, n)$-entry evaluates the forward
wavefield $K(\alpha, f_m)$ at receiver location $x_r^n$. -/
def cleanObsMatrix
    (K : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℂ) →
      (EuclideanSpace ℝ (Fin d) → ℂ))
    (α : EuclideanSpace ℝ (Fin d) → ℝ)
    (f_src : Fin M → (EuclideanSpace ℝ (Fin d) → ℂ))
    (x_rec : Fin N → EuclideanSpace ℝ (Fin d)) : Matrix (Fin M) (Fin N) ℂ :=
  fun m n ↦ K α (f_src m) (x_rec n)

theorem cleanObsMatrix_def
    (K : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℂ) →
      (EuclideanSpace ℝ (Fin d) → ℂ))
    (α : EuclideanSpace ℝ (Fin d) → ℝ)
    (f_src : Fin M → (EuclideanSpace ℝ (Fin d) → ℂ))
    (x_rec : Fin N → EuclideanSpace ℝ (Fin d)) :
    cleanObsMatrix K α f_src x_rec = fun m n ↦ K α (f_src m) (x_rec n) :=
  rfl

@[simp, grind =]
theorem cleanObsMatrix_apply
    (K : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℂ) →
      (EuclideanSpace ℝ (Fin d) → ℂ))
    (α : EuclideanSpace ℝ (Fin d) → ℝ)
    (f_src : Fin M → (EuclideanSpace ℝ (Fin d) → ℂ))
    (x_rec : Fin N → EuclideanSpace ℝ (Fin d))
    (m : Fin M) (n : Fin N) :
    cleanObsMatrix K α f_src x_rec m n = K α (f_src m) (x_rec n) :=
  rfl

/-- Noisy $M \times N$ complex observation matrix
$y_{m,n}^\delta = K(\alpha, f_m)(x_r^n) + \epsilon_{m,n}$ corrupted by complex additive noise
$\epsilon \in \mathbb{C}^{M \times N}$. -/
def noisyObsMatrix
    (K : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℂ) →
      (EuclideanSpace ℝ (Fin d) → ℂ))
    (α : EuclideanSpace ℝ (Fin d) → ℝ)
    (f_src : Fin M → (EuclideanSpace ℝ (Fin d) → ℂ))
    (x_rec : Fin N → EuclideanSpace ℝ (Fin d))
    (eps : Matrix (Fin M) (Fin N) ℂ) : Matrix (Fin M) (Fin N) ℂ :=
  cleanObsMatrix K α f_src x_rec + eps

theorem noisyObsMatrix_def
    (K : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℂ) →
      (EuclideanSpace ℝ (Fin d) → ℂ))
    (α : EuclideanSpace ℝ (Fin d) → ℝ)
    (f_src : Fin M → (EuclideanSpace ℝ (Fin d) → ℂ))
    (x_rec : Fin N → EuclideanSpace ℝ (Fin d))
    (eps : Matrix (Fin M) (Fin N) ℂ) :
    noisyObsMatrix K α f_src x_rec eps = cleanObsMatrix K α f_src x_rec + eps :=
  rfl

@[simp, grind =]
theorem noisyObsMatrix_apply
    (K : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℂ) →
      (EuclideanSpace ℝ (Fin d) → ℂ))
    (α : EuclideanSpace ℝ (Fin d) → ℝ)
    (f_src : Fin M → (EuclideanSpace ℝ (Fin d) → ℂ))
    (x_rec : Fin N → EuclideanSpace ℝ (Fin d))
    (eps : Matrix (Fin M) (Fin N) ℂ) (m : Fin M) (n : Fin N) :
    noisyObsMatrix K α f_src x_rec eps m n = K α (f_src m) (x_rec n) + eps m n :=
  rfl

@[simp]
theorem noisyObsMatrix_zero_noise
    (K : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℂ) →
      (EuclideanSpace ℝ (Fin d) → ℂ))
    (α : EuclideanSpace ℝ (Fin d) → ℝ)
    (f_src : Fin M → (EuclideanSpace ℝ (Fin d) → ℂ))
    (x_rec : Fin N → EuclideanSpace ℝ (Fin d)) :
    noisyObsMatrix K α f_src x_rec 0 = cleanObsMatrix K α f_src x_rec :=
  add_zero _

/-- Normalized least-squares FWI data-misfit functional
$(M N)^{-1} \sum_{m=1}^M \sum_{n=1}^N |K(\alpha, f_m)(x_r^n) - Y_{\mathrm{obs}}(m,n)|^2$. -/
noncomputable def fwiDataMisfit
    (K : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℂ) →
      (EuclideanSpace ℝ (Fin d) → ℂ))
    (f_src : Fin M → (EuclideanSpace ℝ (Fin d) → ℂ))
    (x_rec : Fin N → EuclideanSpace ℝ (Fin d))
    (Y_obs : Matrix (Fin M) (Fin N) ℂ)
    (α : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ((M : ℝ) * (N : ℝ))⁻¹ * ∑ m : Fin M, ∑ n : Fin N, ‖K α (f_src m) (x_rec n) - Y_obs m n‖ ^ 2

theorem fwiDataMisfit_def
    (K : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℂ) →
      (EuclideanSpace ℝ (Fin d) → ℂ))
    (f_src : Fin M → (EuclideanSpace ℝ (Fin d) → ℂ))
    (x_rec : Fin N → EuclideanSpace ℝ (Fin d))
    (Y_obs : Matrix (Fin M) (Fin N) ℂ)
    (α : EuclideanSpace ℝ (Fin d) → ℝ) :
    fwiDataMisfit K f_src x_rec Y_obs α =
      ((M : ℝ) * (N : ℝ))⁻¹ *
        ∑ m : Fin M, ∑ n : Fin N, ‖K α (f_src m) (x_rec n) - Y_obs m n‖ ^ 2 :=
  rfl

/-- Nonnegativity of the FWI data-misfit functional. -/
theorem fwiDataMisfit_nonneg
    (K : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℂ) →
      (EuclideanSpace ℝ (Fin d) → ℂ))
    (f_src : Fin M → (EuclideanSpace ℝ (Fin d) → ℂ))
    (x_rec : Fin N → EuclideanSpace ℝ (Fin d))
    (Y_obs : Matrix (Fin M) (Fin N) ℂ)
    (α : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ fwiDataMisfit K f_src x_rec Y_obs α := by
  rw [fwiDataMisfit_def]
  positivity

/-- Exact Frobenius-norm representation of the FWI data misfit:
$\mathcal{L}(\alpha) = (M N)^{-1} \|\mathrm{cleanObsMatrix}(K, \alpha, f_{\mathrm{src}},
x_{\mathrm{rec}}) - Y_{\mathrm{obs}}\|_F^2$. -/
theorem fwiDataMisfit_eq_frobenius
    (K : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℂ) →
      (EuclideanSpace ℝ (Fin d) → ℂ))
    (f_src : Fin M → (EuclideanSpace ℝ (Fin d) → ℂ))
    (x_rec : Fin N → EuclideanSpace ℝ (Fin d))
    (Y_obs : Matrix (Fin M) (Fin N) ℂ)
    (α : EuclideanSpace ℝ (Fin d) → ℝ) :
    fwiDataMisfit K f_src x_rec Y_obs α =
      ((M : ℝ) * (N : ℝ))⁻¹ * ‖cleanObsMatrix K α f_src x_rec - Y_obs‖ ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq, fwiDataMisfit_def]
  simp [Complex.normSq_eq_norm_sq]

/-- Exact real and imaginary channel decomposition of the complex FWI data misfit. -/
theorem fwiDataMisfit_eq_re_im
    (K : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℂ) →
      (EuclideanSpace ℝ (Fin d) → ℂ))
    (f_src : Fin M → (EuclideanSpace ℝ (Fin d) → ℂ))
    (x_rec : Fin N → EuclideanSpace ℝ (Fin d))
    (Y_obs : Matrix (Fin M) (Fin N) ℂ)
    (α : EuclideanSpace ℝ (Fin d) → ℝ) :
    fwiDataMisfit K f_src x_rec Y_obs α =
      ((M : ℝ) * (N : ℝ))⁻¹ *
        ∑ m : Fin M, ∑ n : Fin N,
          (((K α (f_src m) (x_rec n)).re - (Y_obs m n).re) ^ 2 +
            ((K α (f_src m) (x_rec n)).im - (Y_obs m n).im) ^ 2) := by
  rw [fwiDataMisfit_def]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [sq]

/-- For nonempty source and receiver arrays ($M \neq 0$, $N \neq 0$), the FWI data misfit vanishes
if and only if the predicted clean observation matrix matches $Y_{\mathrm{obs}}$ entrywise. -/
theorem fwiDataMisfit_eq_zero_iff [NeZero M] [NeZero N]
    (K : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℂ) →
      (EuclideanSpace ℝ (Fin d) → ℂ))
    (f_src : Fin M → (EuclideanSpace ℝ (Fin d) → ℂ))
    (x_rec : Fin N → EuclideanSpace ℝ (Fin d))
    (Y_obs : Matrix (Fin M) (Fin N) ℂ)
    (α : EuclideanSpace ℝ (Fin d) → ℝ) :
    fwiDataMisfit K f_src x_rec Y_obs α = 0 ↔ cleanObsMatrix K α f_src x_rec = Y_obs := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hMN : ((M : ℝ) * (N : ℝ))⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero hM hN)
  rw [fwiDataMisfit_eq_frobenius, mul_eq_zero, or_iff_right hMN, sq_eq_zero_iff, norm_eq_zero,
    sub_eq_zero]

/-- At the ground-truth medium perturbation $\alpha$, the FWI data misfit against noisy
measurements $Y^\delta = \mathrm{cleanObsMatrix}(K, \alpha, f_{\mathrm{src}}, x_{\mathrm{rec}}) +
\epsilon$ equals $(M N)^{-1} \|\epsilon\|_F^2$. -/
theorem fwiDataMisfit_noisyObsMatrix
    (K : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℂ) →
      (EuclideanSpace ℝ (Fin d) → ℂ))
    (f_src : Fin M → (EuclideanSpace ℝ (Fin d) → ℂ))
    (x_rec : Fin N → EuclideanSpace ℝ (Fin d))
    (α : EuclideanSpace ℝ (Fin d) → ℝ)
    (eps : Matrix (Fin M) (Fin N) ℂ) :
    fwiDataMisfit K f_src x_rec (noisyObsMatrix K α f_src x_rec eps) α =
      ((M : ℝ) * (N : ℝ))⁻¹ * ‖eps‖ ^ 2 := by
  rw [fwiDataMisfit_eq_frobenius, noisyObsMatrix_def, sub_add_cancel_left, norm_neg]

@[simp]
theorem fwiDataMisfit_cleanObsMatrix
    (K : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℂ) →
      (EuclideanSpace ℝ (Fin d) → ℂ))
    (f_src : Fin M → (EuclideanSpace ℝ (Fin d) → ℂ))
    (x_rec : Fin N → EuclideanSpace ℝ (Fin d))
    (α : EuclideanSpace ℝ (Fin d) → ℝ) :
    fwiDataMisfit K f_src x_rec (cleanObsMatrix K α f_src x_rec) α = 0 := by
  simpa using fwiDataMisfit_noisyObsMatrix K f_src x_rec α 0

/-- Regularized PDE-constrained FWI objective functional
$\mathcal{J}(\alpha) = \mathcal{L}(\alpha) + \mathcal{R}(\alpha)$ combining the normalized data
misfit with a prior regularization functional $R$. -/
noncomputable def fwiObjective
    (K : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℂ) →
      (EuclideanSpace ℝ (Fin d) → ℂ))
    (f_src : Fin M → (EuclideanSpace ℝ (Fin d) → ℂ))
    (x_rec : Fin N → EuclideanSpace ℝ (Fin d))
    (Y_obs : Matrix (Fin M) (Fin N) ℂ)
    (R : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (α : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  fwiDataMisfit K f_src x_rec Y_obs α + R α

theorem fwiObjective_def
    (K : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℂ) →
      (EuclideanSpace ℝ (Fin d) → ℂ))
    (f_src : Fin M → (EuclideanSpace ℝ (Fin d) → ℂ))
    (x_rec : Fin N → EuclideanSpace ℝ (Fin d))
    (Y_obs : Matrix (Fin M) (Fin N) ℂ)
    (R : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ) :
    fwiObjective K f_src x_rec Y_obs R =
      fun α ↦ fwiDataMisfit K f_src x_rec Y_obs α + R α :=
  rfl

@[simp, grind =]
theorem fwiObjective_apply
    (K : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℂ) →
      (EuclideanSpace ℝ (Fin d) → ℂ))
    (f_src : Fin M → (EuclideanSpace ℝ (Fin d) → ℂ))
    (x_rec : Fin N → EuclideanSpace ℝ (Fin d))
    (Y_obs : Matrix (Fin M) (Fin N) ℂ)
    (R : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (α : EuclideanSpace ℝ (Fin d) → ℝ) :
    fwiObjective K f_src x_rec Y_obs R α = fwiDataMisfit K f_src x_rec Y_obs α + R α :=
  rfl

/-- Because the data misfit is nonnegative, the regularized FWI objective is bounded below by the
regularizer $R(\alpha)$. -/
theorem le_fwiObjective
    (K : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℂ) →
      (EuclideanSpace ℝ (Fin d) → ℂ))
    (f_src : Fin M → (EuclideanSpace ℝ (Fin d) → ℂ))
    (x_rec : Fin N → EuclideanSpace ℝ (Fin d))
    (Y_obs : Matrix (Fin M) (Fin N) ℂ)
    (R : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (α : EuclideanSpace ℝ (Fin d) → ℝ) :
    R α ≤ fwiObjective K f_src x_rec Y_obs R α :=
  le_add_of_nonneg_left (fwiDataMisfit_nonneg K f_src x_rec Y_obs α)

/-- Global optimality of a ground-truth medium $\alpha$: if $\alpha$ reproduces the observation
matrix $Y_{\mathrm{obs}}$ exactly and globally minimizes the regularizer $R$, then $\alpha$
globally minimizes `fwiObjective`. -/
theorem isMinOn_fwiObjective_of_cleanObsMatrix_eq
    {K : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℂ) →
      (EuclideanSpace ℝ (Fin d) → ℂ)}
    {f_src : Fin M → (EuclideanSpace ℝ (Fin d) → ℂ)}
    {x_rec : Fin N → EuclideanSpace ℝ (Fin d)}
    {Y_obs : Matrix (Fin M) (Fin N) ℂ}
    {R : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ}
    {α : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_fit : cleanObsMatrix K α f_src x_rec = Y_obs)
    (h_reg : IsMinOn R Set.univ α) :
    IsMinOn (fwiObjective K f_src x_rec Y_obs R) Set.univ α := by
  intro α' hα'
  have h0 : fwiDataMisfit K f_src x_rec Y_obs α = 0 := by
    rw [← h_fit, fwiDataMisfit_cleanObsMatrix]
  calc fwiObjective K f_src x_rec Y_obs R α
      = R α := by simp [h0]
    _ ≤ R α' := h_reg hα'
    _ ≤ fwiObjective K f_src x_rec Y_obs R α' := le_fwiObjective K f_src x_rec Y_obs R α'

/-- Exact data-consistency of any competing global minimizer $\alpha'$ on nonempty arrays when an
exact regularizer-minimizing model $\alpha$ exists. -/
theorem cleanObsMatrix_eq_of_isMinOn_fwiObjective [NeZero M] [NeZero N]
    {K : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℂ) →
      (EuclideanSpace ℝ (Fin d) → ℂ)}
    {f_src : Fin M → (EuclideanSpace ℝ (Fin d) → ℂ)}
    {x_rec : Fin N → EuclideanSpace ℝ (Fin d)}
    {Y_obs : Matrix (Fin M) (Fin N) ℂ}
    {R : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ}
    {α α' : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_fit : cleanObsMatrix K α f_src x_rec = Y_obs)
    (h_reg : IsMinOn R Set.univ α)
    (h_min' : IsMinOn (fwiObjective K f_src x_rec Y_obs R) Set.univ α') :
    cleanObsMatrix K α' f_src x_rec = Y_obs ∧ R α' = R α := by
  have hle : fwiDataMisfit K f_src x_rec Y_obs α' + R α' ≤ R α := by
    have h1 := h_min' (Set.mem_univ α)
    have h0 : fwiDataMisfit K f_src x_rec Y_obs α = 0 := by
      rw [← h_fit, fwiDataMisfit_cleanObsMatrix]
    simpa [fwiObjective_apply, h0] using h1
  have hR : R α ≤ R α' := h_reg (Set.mem_univ α')
  have hnn : 0 ≤ fwiDataMisfit K f_src x_rec Y_obs α' :=
    fwiDataMisfit_nonneg K f_src x_rec Y_obs α'
  have hmisfit : fwiDataMisfit K f_src x_rec Y_obs α' = 0 := by linarith
  exact ⟨(fwiDataMisfit_eq_zero_iff K f_src x_rec Y_obs α').mp hmisfit, by linarith⟩

end FWIObservationAndObjective

/-! ### Gaussian point-source regularization and distributional Dirac convergence -/

section GaussianPointSource

variable {d : ℕ}

/-- Unnormalized smooth Gaussian point-source profile
$\exp(-\|x - x_s\|^2 / (2 \sigma_\varepsilon^2))$ centered at $x_s \in \mathbb{R}^d$ with width
parameter $\sigma_\varepsilon \in \mathbb{R}$. -/
noncomputable def gaussianSourceApprox (x_s : EuclideanSpace ℝ (Fin d)) (σ_eps : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-‖x - x_s‖ ^ 2 / (2 * σ_eps ^ 2))

theorem gaussianSourceApprox_def (x_s : EuclideanSpace ℝ (Fin d)) (σ_eps : ℝ) :
    gaussianSourceApprox x_s σ_eps =
      fun x ↦ Real.exp (-‖x - x_s‖ ^ 2 / (2 * σ_eps ^ 2)) :=
  rfl

@[simp, grind =]
theorem gaussianSourceApprox_apply (x_s : EuclideanSpace ℝ (Fin d)) (σ_eps : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianSourceApprox x_s σ_eps x = Real.exp (-‖x - x_s‖ ^ 2 / (2 * σ_eps ^ 2)) :=
  rfl

/-- At the source center $x = x_s$, the unnormalized Gaussian profile takes peak value $1$. -/
theorem gaussianSourceApprox_self (x_s : EuclideanSpace ℝ (Fin d)) (σ_eps : ℝ) :
    gaussianSourceApprox x_s σ_eps x_s = 1 := by
  simp

/-- Mass-normalized $d$-dimensional Gaussian point-source density
$(2 \pi \sigma_\varepsilon^2)^{-d/2} \exp(-\|x - x_s\|^2 / (2 \sigma_\varepsilon^2))$. -/
noncomputable def normalizedGaussianSource (x_s : EuclideanSpace ℝ (Fin d)) (σ_eps : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 * Real.pi * σ_eps ^ 2) ^ (-((d : ℝ) / 2)) * gaussianSourceApprox x_s σ_eps x

theorem normalizedGaussianSource_def (x_s : EuclideanSpace ℝ (Fin d)) (σ_eps : ℝ) :
    normalizedGaussianSource x_s σ_eps =
      fun x ↦ (2 * Real.pi * σ_eps ^ 2) ^ (-((d : ℝ) / 2)) * gaussianSourceApprox x_s σ_eps x :=
  rfl

@[simp, grind =]
theorem normalizedGaussianSource_apply (x_s : EuclideanSpace ℝ (Fin d)) (σ_eps : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    normalizedGaussianSource x_s σ_eps x =
      (2 * Real.pi * σ_eps ^ 2) ^ (-((d : ℝ) / 2)) * gaussianSourceApprox x_s σ_eps x :=
  rfl

/-- The Gaussian point-source approximation is globally $C^\infty$ on $\mathbb{R}^d$. -/
theorem contDiff_gaussianSourceApprox (x_s : EuclideanSpace ℝ (Fin d)) (σ_eps : ℝ) :
    ContDiff ℝ ⊤ (gaussianSourceApprox x_s σ_eps) := by
  have hsq : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - x_s‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  exact Real.contDiff_exp.comp (hsq.neg.div_const (2 * σ_eps ^ 2))

/-- The mass-normalized Gaussian source is globally $C^\infty$ on $\mathbb{R}^d$. -/
theorem contDiff_normalizedGaussianSource (x_s : EuclideanSpace ℝ (Fin d)) (σ_eps : ℝ) :
    ContDiff ℝ ⊤ (normalizedGaussianSource x_s σ_eps) :=
  contDiff_const.mul (contDiff_gaussianSourceApprox x_s σ_eps)

/-- Strict positivity of `gaussianSourceApprox` throughout $\mathbb{R}^d$. -/
theorem gaussianSourceApprox_pos (x_s : EuclideanSpace ℝ (Fin d)) (σ_eps : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 < gaussianSourceApprox x_s σ_eps x :=
  Real.exp_pos _

/-- Strict positivity of `normalizedGaussianSource` when $\sigma_\varepsilon > 0$. -/
theorem normalizedGaussianSource_pos (x_s : EuclideanSpace ℝ (Fin d)) {σ_eps : ℝ}
    (hσ : 0 < σ_eps) (x : EuclideanSpace ℝ (Fin d)) :
    0 < normalizedGaussianSource x_s σ_eps x :=
  mul_pos (Real.rpow_pos_of_pos (by positivity) _) (gaussianSourceApprox_pos x_s σ_eps x)

/-- Global upper bound `gaussianSourceApprox x_s σ_eps x ≤ 1`. -/
theorem gaussianSourceApprox_le_one (x_s : EuclideanSpace ℝ (Fin d)) (σ_eps : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianSourceApprox x_s σ_eps x ≤ 1 := by
  rw [gaussianSourceApprox_apply, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

/-- Unique peak characterization: for $\sigma_\varepsilon \neq 0$, the Gaussian profile attains its
maximum value $1$ at $x$ if and only if $x = x_s$. -/
theorem gaussianSourceApprox_eq_one_iff (x_s : EuclideanSpace ℝ (Fin d)) {σ_eps : ℝ}
    (hσ : σ_eps ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianSourceApprox x_s σ_eps x = 1 ↔ x = x_s := by
  have hden : 2 * σ_eps ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hσ)
  rw [gaussianSourceApprox_apply, Real.exp_eq_one_iff, div_eq_zero_iff, or_iff_left hden,
    neg_eq_zero, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- Radial symmetry: `gaussianSourceApprox` depends on $x$ solely through the Euclidean distance
$\|x - x_s\|$. -/
theorem gaussianSourceApprox_eq_of_norm_sub_eq (x_s : EuclideanSpace ℝ (Fin d)) (σ_eps : ℝ)
    {x y : EuclideanSpace ℝ (Fin d)} (h : ‖x - x_s‖ = ‖y - x_s‖) :
    gaussianSourceApprox x_s σ_eps x = gaussianSourceApprox x_s σ_eps y := by
  simp [h]

/-- Reflection and orthogonal symmetry of `gaussianSourceApprox` around the source center $x_s$. -/
theorem gaussianSourceApprox_linearIsometryEquiv (x_s : EuclideanSpace ℝ (Fin d)) (σ_eps : ℝ)
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) :
    gaussianSourceApprox x_s σ_eps (x_s + U v) = gaussianSourceApprox x_s σ_eps (x_s + v) := by
  apply gaussianSourceApprox_eq_of_norm_sub_eq
  simp

/-- Pointwise off-source decay: at every $x \neq x_s$, `gaussianSourceApprox x_s σ_eps x` tends
exponentially to $0$ as $\sigma_\varepsilon \to 0^+$. -/
theorem tendsto_gaussianSourceApprox_nhdsGT_zero {x_s x : EuclideanSpace ℝ (Fin d)}
    (hx : x ≠ x_s) :
    Filter.Tendsto (fun σ_eps ↦ gaussianSourceApprox x_s σ_eps x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hc : 0 < ‖x - x_s‖ ^ 2 / 2 := by
    have hpos : 0 < ‖x - x_s‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
    positivity
  have hsq : Tendsto (fun s : ℝ ↦ s ^ 2) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun s : ℝ ↦ s ^ 2) := continuous_pow 2
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      exact pow_pos hs 2
  have hinv : Tendsto (fun s : ℝ ↦ (s ^ 2)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsq
  have harg : Tendsto (fun s : ℝ ↦ -‖x - x_s‖ ^ 2 / (2 * s ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) atBot := by
    have hmul : Tendsto (fun s : ℝ ↦ -(‖x - x_s‖ ^ 2 / 2 * (s ^ 2)⁻¹))
        (nhdsWithin 0 (Set.Ioi 0)) atBot :=
      tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hc hinv)
    refine hmul.congr fun s ↦ ?_
    ring
  exact Real.tendsto_exp_atBot.comp harg

/-- Integrability of `gaussianSourceApprox` on $\mathbb{R}^d$ for every $\sigma_\varepsilon > 0$. -/
theorem integrable_gaussianSourceApprox (x_s : EuclideanSpace ℝ (Fin d)) {σ_eps : ℝ}
    (hσ : 0 < σ_eps) :
    Integrable (gaussianSourceApprox x_s σ_eps) := by
  let b : ℂ := ((2 * σ_eps ^ 2)⁻¹ : ℝ)
  have hb : 0 < b.re := by simp only [b, Complex.ofReal_re]; positivity
  have hcexp := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := EuclideanSpace ℝ (Fin d)) hb 0 0
  have hre : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-(2 * σ_eps ^ 2)⁻¹ * ‖v‖ ^ 2)) := by
    have h1 := hcexp.norm
    refine h1.congr (Eventually.of_forall fun v ↦ ?_)
    have hsq : ((‖v‖ : ℂ) ^ 2) = ((‖v‖ ^ 2 : ℝ) : ℂ) := by norm_cast
    dsimp only
    rw [zero_mul, add_zero, Complex.norm_exp, neg_mul, Complex.neg_re, hsq,
      show b * ((‖v‖ ^ 2 : ℝ) : ℂ) = (((2 * σ_eps ^ 2)⁻¹ * ‖v‖ ^ 2 : ℝ) : ℂ) by
        simp only [b]; push_cast; ring,
      Complex.ofReal_re, neg_mul]
  have hshift := hre.comp_sub_right x_s
  refine hshift.congr (Eventually.of_forall fun x ↦ ?_)
  simp only [gaussianSourceApprox_apply]
  congr 1
  ring

/-- Integrability of `normalizedGaussianSource` on $\mathbb{R}^d$ for $\sigma_\varepsilon > 0$. -/
theorem integrable_normalizedGaussianSource (x_s : EuclideanSpace ℝ (Fin d)) {σ_eps : ℝ}
    (hσ : 0 < σ_eps) :
    Integrable (normalizedGaussianSource x_s σ_eps) :=
  (integrable_gaussianSourceApprox x_s hσ).const_mul _

/-- Total $\mathbb{R}^d$ integral of the unnormalized Gaussian source:
$\int_{\mathbb{R}^d} \exp(-\|x - x_s\|^2 / (2 \sigma_\varepsilon^2)) \, dx =
(2 \pi \sigma_\varepsilon^2)^{d/2}$ for $\sigma_\varepsilon > 0$. -/
theorem integral_gaussianSourceApprox (x_s : EuclideanSpace ℝ (Fin d)) {σ_eps : ℝ}
    (hσ : 0 < σ_eps) :
    (∫ x : EuclideanSpace ℝ (Fin d), gaussianSourceApprox x_s σ_eps x) =
      (2 * Real.pi * σ_eps ^ 2) ^ ((d : ℝ) / 2) := by
  have hb : 0 < (2 * σ_eps ^ 2)⁻¹ := by positivity
  have hrew : (fun x : EuclideanSpace ℝ (Fin d) ↦ gaussianSourceApprox x_s σ_eps x) =
      fun x ↦ Real.exp (-(2 * σ_eps ^ 2)⁻¹ * ‖x - x_s‖ ^ 2) := by
    ext x
    rw [gaussianSourceApprox_apply]
    congr 1
    ring
  rw [hrew, MeasureTheory.integral_sub_right_eq_self
      (fun v : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(2 * σ_eps ^ 2)⁻¹ * ‖v‖ ^ 2)) x_s,
    GaussianFourier.integral_rexp_neg_mul_sq_norm hb, finrank_euclideanSpace_fin, div_inv_eq_mul]
  congr 1
  ring

/-- Total $\mathbb{R}^d$ Gaussian integral identity: for every $\sigma_\varepsilon > 0$,
$\int_{\mathbb{R}^d} \mathrm{normalizedGaussianSource}(x_s, \sigma_\varepsilon)(x) \, dx = 1$. -/
theorem integral_normalizedGaussianSource (x_s : EuclideanSpace ℝ (Fin d)) {σ_eps : ℝ}
    (hσ : 0 < σ_eps) :
    (∫ x : EuclideanSpace ℝ (Fin d), normalizedGaussianSource x_s σ_eps x) = 1 := by
  rw [normalizedGaussianSource_def, MeasureTheory.integral_const_mul,
    integral_gaussianSourceApprox x_s hσ, ← Real.rpow_add (by positivity), neg_add_cancel,
    Real.rpow_zero]

/-- Change-of-variables rescaling identity reducing the integral against
`normalizedGaussianSource x_s σ_eps` to an integral against the standard unit-width density
`normalizedGaussianSource 0 1`. -/
private theorem integral_normalizedGaussianSource_mul_eq (x_s : EuclideanSpace ℝ (Fin d))
    {σ_eps : ℝ} (hσ : 0 < σ_eps) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∫ x : EuclideanSpace ℝ (Fin d), normalizedGaussianSource x_s σ_eps x * φ x) =
      ∫ z : EuclideanSpace ℝ (Fin d), normalizedGaussianSource 0 1 z * φ (σ_eps • z + x_s) := by
  have hσ_ne : σ_eps ≠ 0 := hσ.ne'
  have hpow : (2 * Real.pi * σ_eps ^ 2) ^ (-((d : ℝ) / 2)) =
      (σ_eps ^ d)⁻¹ * (2 * Real.pi * 1 ^ 2) ^ (-((d : ℝ) / 2)) := by
    rw [one_pow, mul_one, Real.mul_rpow (by positivity) (by positivity), mul_comm]
    congr 1
    rw [← Real.rpow_two, ← Real.rpow_mul hσ.le]
    have hexp : (2 : ℝ) * -((d : ℝ) / 2) = -(d : ℝ) := by ring
    rw [hexp, Real.rpow_neg hσ.le, Real.rpow_natCast]
  let g : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z ↦ normalizedGaussianSource 0 1 z * φ (σ_eps • z + x_s)
  have hpt : ∀ y : EuclideanSpace ℝ (Fin d),
      normalizedGaussianSource x_s σ_eps (y + x_s) * φ (y + x_s) =
        (σ_eps ^ d)⁻¹ * g (σ_eps⁻¹ • y) := by
    intro y
    simp only [g, normalizedGaussianSource_apply, gaussianSourceApprox_apply, add_sub_cancel_right,
      sub_zero, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hσ, smul_smul,
      mul_inv_cancel₀ hσ_ne, one_smul]
    rw [hpow]
    have hexp_arg : -‖y‖ ^ 2 / (2 * σ_eps ^ 2) = -(σ_eps⁻¹ * ‖y‖) ^ 2 / (2 * 1 ^ 2) := by
      field_simp [hσ_ne]
    rw [hexp_arg]
    ring
  calc (∫ x : EuclideanSpace ℝ (Fin d), normalizedGaussianSource x_s σ_eps x * φ x)
      = ∫ y : EuclideanSpace ℝ (Fin d),
          normalizedGaussianSource x_s σ_eps (y + x_s) * φ (y + x_s) := by
        symm
        exact MeasureTheory.integral_add_right_eq_self
          (fun x ↦ normalizedGaussianSource x_s σ_eps x * φ x) x_s
    _ = (σ_eps ^ d)⁻¹ * ∫ y : EuclideanSpace ℝ (Fin d), g (σ_eps⁻¹ • y) := by
        simp_rw [hpt, MeasureTheory.integral_const_mul]
    _ = ∫ z : EuclideanSpace ℝ (Fin d), g z := by
        rw [Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (EuclideanSpace ℝ (Fin d)))
          g hσ.le, finrank_euclideanSpace_fin, smul_eq_mul,
          inv_mul_cancel_left₀ (pow_ne_zero d hσ_ne)]

/-- Distributional Dirac approximation: for every bounded continuous test function
$\varphi : \mathbb{R}^d \to \mathbb{R}$, integrating $\varphi$ against
`normalizedGaussianSource x_s σ_eps` converges to $\varphi(x_s)$ as $\sigma_\varepsilon \to 0^+$. -/
theorem tendsto_integral_normalizedGaussianSource_mul (x_s : EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ_cont : Continuous φ)
    (hφ_bdd : ∃ C, ∀ x, |φ x| ≤ C) :
    Filter.Tendsto (fun σ_eps ↦ ∫ x, normalizedGaussianSource x_s σ_eps x * φ x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (φ x_s)) := by
  obtain ⟨C, hC⟩ := hφ_bdd
  let M : ℝ := max C 0
  have hM_nonneg : 0 ≤ M := le_max_right C 0
  have hφ_le : ∀ x, |φ x| ≤ M := fun x ↦ (hC x).trans (le_max_left C 0)
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun σ_eps z ↦ normalizedGaussianSource 0 1 z * φ (σ_eps • z + x_s)
  let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ M * normalizedGaussianSource 0 1 z
  have h_eq : (fun σ_eps ↦ ∫ x, normalizedGaussianSource x_s σ_eps x * φ x) =ᶠ[nhdsWithin 0
      (Set.Ioi 0)] fun σ_eps ↦ ∫ z, F σ_eps z := by
    filter_upwards [self_mem_nhdsWithin] with σ_eps (hσ : 0 < σ_eps)
    exact integral_normalizedGaussianSource_mul_eq x_s hσ φ
  have h_meas : ∀ᶠ σ_eps in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      AEStronglyMeasurable (F σ_eps) volume := by
    refine Eventually.of_forall fun σ_eps ↦ ?_
    have hcont : Continuous (F σ_eps) :=
      (contDiff_normalizedGaussianSource 0 1).continuous.mul
        (hφ_cont.comp ((continuous_id.const_smul σ_eps).add continuous_const))
    exact hcont.aestronglyMeasurable
  have h_bound : ∀ᶠ σ_eps in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ᵐ z ∂volume, ‖F σ_eps z‖ ≤ bound z := by
    refine Eventually.of_forall fun σ_eps ↦ Eventually.of_forall fun z ↦ ?_
    have hpos : 0 ≤ normalizedGaussianSource (0 : EuclideanSpace ℝ (Fin d)) 1 z :=
      (normalizedGaussianSource_pos 0 zero_lt_one z).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos, mul_comm]
    exact mul_le_mul_of_nonneg_right (hφ_le _) hpos
  have h_bound_int : Integrable bound volume :=
    (integrable_normalizedGaussianSource 0 zero_lt_one).const_mul M
  have h_lim : ∀ᵐ z ∂volume,
      Tendsto (fun σ_eps ↦ F σ_eps z) (nhdsWithin 0 (Set.Ioi 0))
        (𝓝 (normalizedGaussianSource 0 1 z * φ x_s)) := by
    refine Eventually.of_forall fun z ↦ ?_
    have hpath : Continuous (fun σ_eps : ℝ ↦ φ (σ_eps • z + x_s)) :=
      hφ_cont.comp ((continuous_id.smul continuous_const).add continuous_const)
    have ht0 : Tendsto (fun σ_eps : ℝ ↦ φ (σ_eps • z + x_s))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (φ x_s)) := by
      simpa using (hpath.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact ht0.const_mul (normalizedGaussianSource 0 1 z)
  have hdct := tendsto_integral_filter_of_dominated_convergence bound h_meas h_bound h_bound_int
    h_lim
  have hint_lim : (∫ z : EuclideanSpace ℝ (Fin d), normalizedGaussianSource 0 1 z * φ x_s) =
      φ x_s := by
    rw [MeasureTheory.integral_mul_const, integral_normalizedGaussianSource 0 zero_lt_one, one_mul]
  rw [hint_lim] at hdct
  exact hdct.congr' h_eq.symm

end GaussianPointSource

end Papers.arxiv_2606_08448
