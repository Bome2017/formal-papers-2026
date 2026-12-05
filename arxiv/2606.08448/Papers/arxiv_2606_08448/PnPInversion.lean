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

public import Papers.arxiv_2606_08448.HelmholtzObservation
public import Papers.arxiv_2606_08448.DiffusionPrior
public import Papers.arxiv_2606_08448.MultiscaleFNO
public import PaperLib.Optimization.FirstOrder.Adam
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Plug-and-Play Diffusion-Guided FWI with Multiscale Neural Operator Surrogates

Formalization in Lean with standard Lean axioms of the plug-and-play (PnP) full-waveform inversion
(FWI) algorithm (`\label{alg:pnp_diffusion}`, Section 3.1) and the Section 4.2 noise, schedule,
and regularization comparisons in `arXiv:2606.08448`:

1. **Batched neural-operator prediction and grid data-fidelity objective (Eqs. 8--11)**:
   Batched surrogate evaluation `batchedOperatorPred` across $M$ sources, grid observation matrix
   `gridCleanObsMatrix`, and normalized data-misfit functional `gridFwiDataMisfit`, together with
   exact equivalence to `cleanObsMatrix`, `fwiDataMisfit`, and the scaled squared Frobenius norm
   $(M N)^{-1} \|\widehat{\bm{Y}} - \bm{Y}^\delta\|_F^2$.
2. **Automatic differentiation and Fréchet gradient chain rule (Eqs. 12--13)**:
   Global $C^n$ smoothness and Fréchet differentiability of `gridFwiDataMisfit` on
   `EuclideanSpace ℝ (Fin G)` when the forward surrogate is a `DiscreteMscaleFNO` with $C^n$
   activations ($n \neq 0$), exact sum-of-squares expansion of `fderiv ℝ` and the Riesz gradient
   `gradient (gridFwiDataMisfit ...)` via `InnerProductSpace.toDual`.
3. **Adam data-consistency and periodic / delayed PnP diffusion rollouts (Eqs. 14--15, Alg. 1)**:
   Coordinatewise Adam update `pnpDataConsistencyStep` powered by `Optimization.adamStep`, exact
   Algorithm 1 rollout `pnpDiffusionRollout`, Section 4.2 delayed warmup rollout
   `delayedPnpDiffusionRollout` ($\mathrm{warmup} = 200$, $T = 30$, $I = 1000$, $S = 4$), and
   exact EDM trigger counts (`I / T` and `27`).
4. **Complex additive Gaussian noise floor (Section 4.2)**:
   Exact second-moment identity $\mathbb{E}[\|\eta^\delta\|_2^2] = 2\sigma^2$ for independent
   centered Gaussian real/imaginary perturbations and explicit noise floor $4\delta^2 u_{\max}^2$
   ($0.04\,u_{\max}^2$ at $\delta = 10\%$).
5. **Regularization comparison: unregularized vs. Tikhonov vs. PnP sawtooth dynamics**:
   Exact scalar/modewise comparison proving $O(s^{-1})$ inverse noise amplification without
   regularization, closed-form Tikhonov ridge shrinkage $s^2 / (s^2 + \lambda)$ and strictly
   increasing smoothing bias, and sawtooth manifold-residual contraction across EDM trigger cycles
   under `IsIdempotentRayProj`.

## Main declarations

* `Papers.arxiv_2606_08448.batchedOperatorPred`,
  `Papers.arxiv_2606_08448.gridCleanObsMatrix`,
  `Papers.arxiv_2606_08448.gridFwiDataMisfit`,
  `Papers.arxiv_2606_08448.gridFwiDataMisfit_eq_frobenius`: batched forward predictions and grid
  Frobenius data-fidelity functional.
* `Papers.arxiv_2606_08448.differentiable_gridFwiDataMisfit`,
  `Papers.arxiv_2606_08448.fderiv_gridFwiDataMisfit`,
  `Papers.arxiv_2606_08448.hasFDerivAt_norm_sq_discreteMscaleFNO_sub`,
  `Papers.arxiv_2606_08448.gradient_gridFwiDataMisfit`: differentiability and exact Fréchet /
  Riesz gradient backpropagation formulas through `DiscreteMscaleFNO`.
* `Papers.arxiv_2606_08448.pnpDataConsistencyStep`,
  `Papers.arxiv_2606_08448.pnpInitState`,
  `Papers.arxiv_2606_08448.pnpMedium`,
  `Papers.arxiv_2606_08448.pnpDiffusionStep`,
  `Papers.arxiv_2606_08448.pnpDiffusionRollout`,
  `Papers.arxiv_2606_08448.delayedPnpDiffusionRollout`,
  `Papers.arxiv_2606_08448.edmCallCount_periodic_eq_div`,
  `Papers.arxiv_2606_08448.edmCallCount_benchmark`: Algorithm 1 and Section 4.2 delayed warmup
  PnP trajectories and exact EDM invocation counts.
* `Papers.arxiv_2606_08448.complexGaussianNoise_expected_norm_sq`,
  `Papers.arxiv_2606_08448.complexGaussianNoise_expected_norm_sq_benchmark`: exact noise
  variance identity and 10% benchmark floor.
* `Papers.arxiv_2606_08448.tikhonovScalarMinimizer`,
  `Papers.arxiv_2606_08448.tikhonovScalar_bias_strictMono`,
  `Papers.arxiv_2606_08448.pnpDiffusionStep_edmTrigger_contract`,
  `Papers.arxiv_2606_08448.delayedPnpDiffusionStep_sawtooth_drop`: unregularized vs. Tikhonov
  vs. PnP sawtooth contraction dynamics.

## Source correspondence

* `arXiv:2606.08448`, Section 3.1 (Eqs. (8)--(15), Algorithm 1 `\label{alg:pnp_diffusion}`,
  lines 166--340):
  `batchedOperatorPred`, `gridCleanObsMatrix`, `gridFwiDataMisfit`,
  `gridFwiDataMisfit_eq_fwiDataMisfit`, `gridFwiDataMisfit_eq_frobenius`,
  `differentiable_gridFwiDataMisfit`, `fderiv_gridFwiDataMisfit`, `gradient_gridFwiDataMisfit`,
  `pnpDataConsistencyStep`, `pnpInitState`, `pnpMedium`, `pnpDiffusionStep`,
  `pnpDiffusionRollout`, `edmCallCount`.
* `arXiv:2606.08448`, Section 4.2 (lines 748--770, 1138--1189):
  `delayedPnpDiffusionStep`, `delayedPnpDiffusionRollout`, `edmCallCount_benchmark`,
  `complexGaussianNoise_expected_norm_sq`, `complexGaussianNoise_expected_norm_sq_benchmark`,
  `unregLinearResidual_amplification`, `tikhonovScalarMinimizer`, `tikhonovScalar_isMinOn`,
  `tikhonovScalar_bias_strictMono`, `pnpDiffusionStep_edmTrigger_contract`,
  `delayedPnpDiffusionStep_sawtooth_drop`.

## Formalization Notes

None (for the Karras index orientation in Eq. (29) / Section 4.2, see `DiffusionPrior.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2606_08448

open Filter InnerProductSpace MeasureTheory Optimization ProbabilityTheory
open scoped BigOperators ContDiff Matrix.Norms.Frobenius NNReal

/-! ### 1. Batched Neural-Operator Prediction and Grid Data Fidelity (Eqs. 8--11) -/

section BatchedPredictionAndDataFidelity

variable {α f u : Type*} {M N G d : ℕ}

/-- Batched neural-operator forward evaluation
$\mathcal{K}_\theta^{\mathrm{batch}}(\{(\alpha, f_m)\}_{m=1}^M) :=
\{\mathcal{K}_\theta(\alpha, f_m)\}_{m=1}^M$. -/
def batchedOperatorPred (K : α → f → u) (a : α) (f_src : Fin M → f) : Fin M → u :=
  fun m ↦ K a (f_src m)

theorem batchedOperatorPred_def (K : α → f → u) (a : α) (f_src : Fin M → f) :
    batchedOperatorPred K a f_src = fun m ↦ K a (f_src m) :=
  rfl

@[simp, grind =]
theorem batchedOperatorPred_apply (K : α → f → u) (a : α) (f_src : Fin M → f) (m : Fin M) :
    batchedOperatorPred K a f_src m = K a (f_src m) :=
  rfl

/-- Predicted $M \times N$ complex wavefield observation matrix on a discrete grid of $G$ nodes:
$\widehat{Y}_{m, n} = K(\alpha, f_m)(r_n)$ for receiver grid indices $r : \mathrm{Fin}\,N \to
\mathrm{Fin}\,G$. -/
def gridCleanObsMatrix (K : EuclideanSpace ℝ (Fin G) → (Fin G → ℝ) → (Fin G → ℂ))
    (α : EuclideanSpace ℝ (Fin G)) (f_src : Fin M → (Fin G → ℝ))
    (r_idx : Fin N → Fin G) : Matrix (Fin M) (Fin N) ℂ :=
  fun m n ↦ batchedOperatorPred K α f_src m (r_idx n)

theorem gridCleanObsMatrix_def (K : EuclideanSpace ℝ (Fin G) → (Fin G → ℝ) → (Fin G → ℂ))
    (α : EuclideanSpace ℝ (Fin G)) (f_src : Fin M → (Fin G → ℝ))
    (r_idx : Fin N → Fin G) :
    gridCleanObsMatrix K α f_src r_idx = fun m n ↦ K α (f_src m) (r_idx n) :=
  rfl

@[simp, grind =]
theorem gridCleanObsMatrix_apply (K : EuclideanSpace ℝ (Fin G) → (Fin G → ℝ) → (Fin G → ℂ))
    (α : EuclideanSpace ℝ (Fin G)) (f_src : Fin M → (Fin G → ℝ))
    (r_idx : Fin N → Fin G) (m : Fin M) (n : Fin N) :
    gridCleanObsMatrix K α f_src r_idx m n = K α (f_src m) (r_idx n) :=
  rfl

/-- Normalized discrete grid FWI data-misfit functional
$\mathcal{L}(\alpha) = (M N)^{-1} \sum_{m=1}^M \sum_{n=1}^N
\|K(\alpha, f_m)(r_n) - y_{m,n}^\delta\|_2^2$. -/
noncomputable def gridFwiDataMisfit
    (K : EuclideanSpace ℝ (Fin G) → (Fin G → ℝ) → (Fin G → ℂ))
    (f_src : Fin M → (Fin G → ℝ)) (r_idx : Fin N → Fin G)
    (Y_obs : Matrix (Fin M) (Fin N) ℂ) (α : EuclideanSpace ℝ (Fin G)) : ℝ :=
  ((M : ℝ) * (N : ℝ))⁻¹ *
    ∑ m : Fin M, ∑ n : Fin N, ‖K α (f_src m) (r_idx n) - Y_obs m n‖ ^ 2

theorem gridFwiDataMisfit_def
    (K : EuclideanSpace ℝ (Fin G) → (Fin G → ℝ) → (Fin G → ℂ))
    (f_src : Fin M → (Fin G → ℝ)) (r_idx : Fin N → Fin G)
    (Y_obs : Matrix (Fin M) (Fin N) ℂ) (α : EuclideanSpace ℝ (Fin G)) :
    gridFwiDataMisfit K f_src r_idx Y_obs α =
      ((M : ℝ) * (N : ℝ))⁻¹ *
        ∑ m : Fin M, ∑ n : Fin N, ‖K α (f_src m) (r_idx n) - Y_obs m n‖ ^ 2 :=
  rfl

/-- Nonnegativity of `gridFwiDataMisfit`. -/
theorem gridFwiDataMisfit_nonneg
    (K : EuclideanSpace ℝ (Fin G) → (Fin G → ℝ) → (Fin G → ℂ))
    (f_src : Fin M → (Fin G → ℝ)) (r_idx : Fin N → Fin G)
    (Y_obs : Matrix (Fin M) (Fin N) ℂ) (α : EuclideanSpace ℝ (Fin G)) :
    0 ≤ gridFwiDataMisfit K f_src r_idx Y_obs α := by
  rw [gridFwiDataMisfit_def]
  positivity

/-- Exact Frobenius-norm representation of `gridFwiDataMisfit` matching Algorithm 1:
$\mathcal{L}(\alpha) = (M N)^{-1} \|\widehat{\bm{Y}} - \bm{Y}^\delta\|_F^2$. -/
theorem gridFwiDataMisfit_eq_frobenius
    (K : EuclideanSpace ℝ (Fin G) → (Fin G → ℝ) → (Fin G → ℂ))
    (f_src : Fin M → (Fin G → ℝ)) (r_idx : Fin N → Fin G)
    (Y_obs : Matrix (Fin M) (Fin N) ℂ) (α : EuclideanSpace ℝ (Fin G)) :
    gridFwiDataMisfit K f_src r_idx Y_obs α =
      ((M : ℝ) * (N : ℝ))⁻¹ * ‖gridCleanObsMatrix K α f_src r_idx - Y_obs‖ ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq, gridFwiDataMisfit_def]
  simp [Complex.normSq_eq_norm_sq]

/-- Exact equivalence between the continuous-domain `cleanObsMatrix` from `HelmholtzObservation`
and the finite-grid `gridCleanObsMatrix` whenever a continuous field and its grid discretization
agree on the grid coordinates `xCoord`. -/
theorem gridCleanObsMatrix_eq_cleanObsMatrix
    (K_cont : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℂ) →
      (EuclideanSpace ℝ (Fin d) → ℂ))
    (K_grid : EuclideanSpace ℝ (Fin G) → (Fin G → ℝ) → (Fin G → ℂ))
    (α_cont : EuclideanSpace ℝ (Fin d) → ℝ) (α_grid : EuclideanSpace ℝ (Fin G))
    (f_cont : Fin M → (EuclideanSpace ℝ (Fin d) → ℂ)) (f_grid : Fin M → (Fin G → ℝ))
    (xCoord : Fin G → EuclideanSpace ℝ (Fin d)) (r_idx : Fin N → Fin G)
    (h_agree : ∀ m g, K_cont α_cont (f_cont m) (xCoord g) = K_grid α_grid (f_grid m) g) :
    gridCleanObsMatrix K_grid α_grid f_grid r_idx =
      cleanObsMatrix K_cont α_cont f_cont (fun n ↦ xCoord (r_idx n)) := by
  ext m n
  exact (h_agree m (r_idx n)).symm

/-- Exact equivalence between `gridFwiDataMisfit` and the continuous-domain `fwiDataMisfit` from
`HelmholtzObservation` when predictions agree at receiver nodes `xCoord (r_idx n)`. -/
theorem gridFwiDataMisfit_eq_fwiDataMisfit
    (K_cont : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℂ) →
      (EuclideanSpace ℝ (Fin d) → ℂ))
    (K_grid : EuclideanSpace ℝ (Fin G) → (Fin G → ℝ) → (Fin G → ℂ))
    (α_cont : EuclideanSpace ℝ (Fin d) → ℝ) (α_grid : EuclideanSpace ℝ (Fin G))
    (f_cont : Fin M → (EuclideanSpace ℝ (Fin d) → ℂ)) (f_grid : Fin M → (Fin G → ℝ))
    (xCoord : Fin G → EuclideanSpace ℝ (Fin d)) (r_idx : Fin N → Fin G)
    (Y_obs : Matrix (Fin M) (Fin N) ℂ)
    (h_agree : ∀ m g, K_cont α_cont (f_cont m) (xCoord g) = K_grid α_grid (f_grid m) g) :
    gridFwiDataMisfit K_grid f_grid r_idx Y_obs α_grid =
      fwiDataMisfit K_cont f_cont (fun n ↦ xCoord (r_idx n)) Y_obs α_cont := by
  rw [gridFwiDataMisfit_def, fwiDataMisfit_def]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  rw [h_agree m (r_idx n)]

/-- Zero-misfit characterization on nonempty source and receiver arrays ($M \neq 0$, $N \neq 0$).
-/
theorem gridFwiDataMisfit_eq_zero_iff [NeZero M] [NeZero N]
    (K : EuclideanSpace ℝ (Fin G) → (Fin G → ℝ) → (Fin G → ℂ))
    (f_src : Fin M → (Fin G → ℝ)) (r_idx : Fin N → Fin G)
    (Y_obs : Matrix (Fin M) (Fin N) ℂ) (α : EuclideanSpace ℝ (Fin G)) :
    gridFwiDataMisfit K f_src r_idx Y_obs α = 0 ↔
      gridCleanObsMatrix K α f_src r_idx = Y_obs := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hMN : ((M : ℝ) * (N : ℝ))⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero hM hN)
  rw [gridFwiDataMisfit_eq_frobenius, mul_eq_zero, or_iff_right hMN, sq_eq_zero_iff, norm_eq_zero,
    sub_eq_zero]

end BatchedPredictionAndDataFidelity

/-! ### 2. Automatic Differentiation and Fréchet Gradient Backpropagation (Eqs. 12--13) -/

section AutomaticDifferentiation

variable {M N G B C d : ℕ}

/-- Smoothness ($C^n$) of the batched `DiscreteMscaleFNO` data-misfit functional on
`EuclideanSpace ℝ (Fin G)` whenever every branch activation is $C^n$. -/
theorem contDiff_gridFwiDataMisfit {n : ℕ∞ω} (net : DiscreteMscaleFNO G B C d)
    (hlayers : ∀ i : Fin B, ∀ L ∈ (net.branches i).layers, ContDiff ℝ n L.act)
    (f_src : Fin M → (Fin G → ℝ)) (xCoord : Fin G → EuclideanSpace ℝ (Fin d))
    (r_idx : Fin N → Fin G) (Y_obs : Matrix (Fin M) (Fin N) ℂ) :
    ContDiff ℝ n
      (gridFwiDataMisfit (fun α f ↦ net.eval α f xCoord) f_src r_idx Y_obs) := by
  have hdef : gridFwiDataMisfit (fun α f ↦ net.eval α f xCoord) f_src r_idx Y_obs =
      fun α ↦ ((M : ℝ) * (N : ℝ))⁻¹ *
        ∑ m : Fin M, ∑ n' : Fin N,
          ‖net.eval α (f_src m) xCoord (r_idx n') - Y_obs m n'‖ ^ 2 := by
    ext α
    exact gridFwiDataMisfit_def _ _ _ _ _
  rw [hdef]
  refine contDiff_const.mul (ContDiff.sum fun m _ ↦ ContDiff.sum fun n' _ ↦ ?_)
  exact contDiff_norm_sq_discreteMscaleFNO_sub
    net hlayers (f_src m) xCoord (r_idx n') (Y_obs m n')

/-- Global Fréchet differentiability of the batched `DiscreteMscaleFNO` data-misfit functional
on `EuclideanSpace ℝ (Fin G)` whenever every branch activation is $C^n$ with $n \neq 0$. -/
theorem differentiable_gridFwiDataMisfit {n : ℕ∞ω} (net : DiscreteMscaleFNO G B C d)
    (hn : n ≠ 0) (hlayers : ∀ i : Fin B, ∀ L ∈ (net.branches i).layers, ContDiff ℝ n L.act)
    (f_src : Fin M → (Fin G → ℝ)) (xCoord : Fin G → EuclideanSpace ℝ (Fin d))
    (r_idx : Fin N → Fin G) (Y_obs : Matrix (Fin M) (Fin N) ℂ) :
    Differentiable ℝ
      (gridFwiDataMisfit (fun α f ↦ net.eval α f xCoord) f_src r_idx Y_obs) :=
  (contDiff_gridFwiDataMisfit net hlayers f_src xCoord r_idx Y_obs).differentiable hn

/-- Exact Fréchet derivative expansion of the batched `DiscreteMscaleFNO` data-misfit functional
(backpropagation over all $(m, n)$ source-receiver pairs). -/
theorem fderiv_gridFwiDataMisfit {n : ℕ∞ω} (net : DiscreteMscaleFNO G B C d)
    (hn : n ≠ 0) (hlayers : ∀ i : Fin B, ∀ L ∈ (net.branches i).layers, ContDiff ℝ n L.act)
    (f_src : Fin M → (Fin G → ℝ)) (xCoord : Fin G → EuclideanSpace ℝ (Fin d))
    (r_idx : Fin N → Fin G) (Y_obs : Matrix (Fin M) (Fin N) ℂ)
    (α : EuclideanSpace ℝ (Fin G)) :
    fderiv ℝ (gridFwiDataMisfit (fun a f ↦ net.eval a f xCoord) f_src r_idx Y_obs) α =
      ((M : ℝ) * (N : ℝ))⁻¹ • ∑ m : Fin M, ∑ k : Fin N,
        fderiv ℝ
          (fun a : EuclideanSpace ℝ (Fin G) ↦
            ‖net.eval a (f_src m) xCoord (r_idx k) - Y_obs m k‖ ^ 2) α := by
  have hterm : ∀ m : Fin M, ∀ k : Fin N, DifferentiableAt ℝ
      (fun a : EuclideanSpace ℝ (Fin G) ↦
        ‖net.eval a (f_src m) xCoord (r_idx k) - Y_obs m k‖ ^ 2) α :=
    fun m k ↦ (differentiable_norm_sq_discreteMscaleFNO_sub net hn hlayers
      (f_src m) xCoord (r_idx k) (Y_obs m k)) α
  have hrow : ∀ m : Fin M, DifferentiableAt ℝ
      (fun a : EuclideanSpace ℝ (Fin G) ↦
        ∑ k : Fin N, ‖net.eval a (f_src m) xCoord (r_idx k) - Y_obs m k‖ ^ 2) α :=
    fun m ↦ DifferentiableAt.fun_sum fun k _ ↦ hterm m k
  have hsum : DifferentiableAt ℝ
      (fun a : EuclideanSpace ℝ (Fin G) ↦
        ∑ m : Fin M, ∑ k : Fin N,
          ‖net.eval a (f_src m) xCoord (r_idx k) - Y_obs m k‖ ^ 2) α :=
    DifferentiableAt.fun_sum fun m _ ↦ hrow m
  have hdef : gridFwiDataMisfit (fun a f ↦ net.eval a f xCoord) f_src r_idx Y_obs =
      fun a ↦ ((M : ℝ) * (N : ℝ))⁻¹ •
        ∑ m : Fin M, ∑ k : Fin N,
          ‖net.eval a (f_src m) xCoord (r_idx k) - Y_obs m k‖ ^ 2 := by
    ext a
    rw [gridFwiDataMisfit_def, smul_eq_mul]
  rw [hdef, fderiv_fun_const_smul hsum, fderiv_fun_sum (fun m _ ↦ hrow m)]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  exact fderiv_fun_sum fun k _ ↦ hterm m k

/-- Exact backpropagation VJP identity for each $(m, k)$-residual term:
$D_\alpha \|u_{m,k}(\alpha) - y_{m,k}\|^2(v) =
2\,\mathrm{Re}\big(\langle u_{m,k}(\alpha) - y_{m,k},\, D_\alpha u_{m,k}(\alpha)(v) \rangle\big)$,
connecting the Fréchet derivative of the complex squared loss directly to the surrogate
Jacobian. -/
theorem hasFDerivAt_norm_sq_discreteMscaleFNO_sub {n : ℕ∞ω}
    (net : DiscreteMscaleFNO G B C d) (hn : n ≠ 0)
    (hlayers : ∀ i : Fin B, ∀ L ∈ (net.branches i).layers, ContDiff ℝ n L.act)
    (f : Fin G → ℝ) (xCoord : Fin G → EuclideanSpace ℝ (Fin d)) (r : Fin G) (yObs : ℂ)
    (α : EuclideanSpace ℝ (Fin G)) :
    HasFDerivAt
      (fun a : EuclideanSpace ℝ (Fin G) ↦ ‖net.eval a f xCoord r - yObs‖ ^ 2)
      ((2 : ℝ) •
        ((innerSL ℝ (net.eval α f xCoord r - yObs)).comp
          (fderiv ℝ (fun a : EuclideanSpace ℝ (Fin G) ↦ net.eval a f xCoord r) α)))
      α := by
  have hu : HasFDerivAt (fun a : EuclideanSpace ℝ (Fin G) ↦ net.eval a f xCoord r - yObs)
      (fderiv ℝ (fun a : EuclideanSpace ℝ (Fin G) ↦ net.eval a f xCoord r) α) α := by
    have hdiff := (differentiable_discreteMscaleFNO_eval_at net hn hlayers f xCoord r) α
    simpa using hdiff.hasFDerivAt.sub_const yObs
  simpa [two_smul] using hu.norm_sq

/-- Exact Riesz gradient vector $g = \nabla_\alpha \mathcal{L}(\alpha) \in
\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,G)$ expanded as a sum of per-pair gradients
via `InnerProductSpace.toDual`. -/
theorem gradient_gridFwiDataMisfit {n : ℕ∞ω} (net : DiscreteMscaleFNO G B C d)
    (hn : n ≠ 0) (hlayers : ∀ i : Fin B, ∀ L ∈ (net.branches i).layers, ContDiff ℝ n L.act)
    (f_src : Fin M → (Fin G → ℝ)) (xCoord : Fin G → EuclideanSpace ℝ (Fin d))
    (r_idx : Fin N → Fin G) (Y_obs : Matrix (Fin M) (Fin N) ℂ)
    (α : EuclideanSpace ℝ (Fin G)) :
    gradient (gridFwiDataMisfit (fun a f ↦ net.eval a f xCoord) f_src r_idx Y_obs) α =
      ((M : ℝ) * (N : ℝ))⁻¹ • ∑ m : Fin M, ∑ k : Fin N,
        gradient
          (fun a : EuclideanSpace ℝ (Fin G) ↦
            ‖net.eval a (f_src m) xCoord (r_idx k) - Y_obs m k‖ ^ 2) α := by
  simp only [gradient]
  rw [fderiv_gridFwiDataMisfit net hn hlayers f_src xCoord r_idx Y_obs α]
  rw [map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  exact map_sum _ _ _

/-- First-order directional Taylor identity: the Euclidean inner product of the automatic
differentiation gradient `gradient L α` with any perturbation $v$ equals the Fréchet derivative
$D_\alpha \mathcal{L}(\alpha)(v)$. -/
theorem inner_gradient_gridFwiDataMisfit (net : DiscreteMscaleFNO G B C d)
    (f_src : Fin M → (Fin G → ℝ)) (xCoord : Fin G → EuclideanSpace ℝ (Fin d))
    (r_idx : Fin N → Fin G) (Y_obs : Matrix (Fin M) (Fin N) ℂ)
    (α v : EuclideanSpace ℝ (Fin G)) :
    ⟪gradient (gridFwiDataMisfit (fun a f ↦ net.eval a f xCoord) f_src r_idx Y_obs) α, v⟫_ℝ =
      fderiv ℝ (gridFwiDataMisfit (fun a f ↦ net.eval a f xCoord) f_src r_idx Y_obs) α v :=
  inner_gradient_left

end AutomaticDifferentiation

/-! ### 3. Adam Data-Consistency and Periodic / Delayed PnP Diffusion Rollout (Alg. 1) -/

section PnPDiffusionAlgorithm

variable {G : ℕ}

/-- Convert a Euclidean grid vector `α : EuclideanSpace ℝ (Fin G)` to a coordinate vector
`Fin G → ℝ` for `Optimization.AdamState`. -/
noncomputable def toGridFun (α : EuclideanSpace ℝ (Fin G)) : Fin G → ℝ :=
  EuclideanSpace.equiv (Fin G) ℝ α

/-- Convert a coordinate vector `Fin G → ℝ` back to `EuclideanSpace ℝ (Fin G)`. -/
noncomputable def ofGridFun (v : Fin G → ℝ) : EuclideanSpace ℝ (Fin G) :=
  (EuclideanSpace.equiv (Fin G) ℝ).symm v

@[simp]
theorem ofGridFun_toGridFun (α : EuclideanSpace ℝ (Fin G)) :
    ofGridFun (toGridFun α) = α :=
  (EuclideanSpace.equiv (Fin G) ℝ).symm_apply_apply α

@[simp]
theorem toGridFun_ofGridFun (v : Fin G → ℝ) :
    toGridFun (ofGridFun v) = v :=
  (EuclideanSpace.equiv (Fin G) ℝ).apply_symm_apply v

/-- Single Adam data-consistency update step on an `Optimization.AdamState (Fin G)` using the
Euclidean gradient `grad : EuclideanSpace ℝ (Fin G) → EuclideanSpace ℝ (Fin G)` of the FWI
data-misfit functional `L`. -/
noncomputable def pnpDataConsistencyStep (cfg : AdamParams)
    (grad : EuclideanSpace ℝ (Fin G) → EuclideanSpace ℝ (Fin G))
    (st : AdamState (Fin G)) : AdamState (Fin G) :=
  adamStep cfg st (toGridFun (grad (ofGridFun st.params)))

theorem pnpDataConsistencyStep_def (cfg : AdamParams)
    (grad : EuclideanSpace ℝ (Fin G) → EuclideanSpace ℝ (Fin G))
    (st : AdamState (Fin G)) :
    pnpDataConsistencyStep cfg grad st =
      adamStep cfg st (toGridFun (grad (ofGridFun st.params))) :=
  rfl

/-- Initial Algorithm 1 Adam state at iteration $0$ with initial medium sample $\alpha^{(0)}$ and
zero Adam moment accumulators. -/
noncomputable def pnpInitState (α₀ : EuclideanSpace ℝ (Fin G)) : AdamState (Fin G) :=
  AdamState.init (toGridFun α₀)

/-- Current Euclidean-space medium reconstruction $\alpha^{(i)} \in
\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,G)$ extracted from an `AdamState (Fin G)`. -/
noncomputable def pnpMedium (st : AdamState (Fin G)) : EuclideanSpace ℝ (Fin G) :=
  ofGridFun st.params

theorem pnpMedium_def (st : AdamState (Fin G)) :
    pnpMedium st = ofGridFun st.params :=
  rfl

@[simp]
theorem pnpMedium_pnpInitState (α₀ : EuclideanSpace ℝ (Fin G)) :
    pnpMedium (pnpInitState α₀) = α₀ := by
  simp [pnpInitState, pnpMedium]

/-- Algorithm 1 single iteration (`\label{alg:pnp_diffusion}`, Eq. 15, lines 273--334):
1. Compute gradient $g^{(i)} = \nabla_\alpha \mathcal{L}(\alpha^{(i)})$ and Adam data-consistency
   update $\tilde{\alpha}^{(i)} = \mathrm{AdamStep}(\alpha^{(i)}, g^{(i)}; \eta)$.
2. If $(i + 1) \bmod T = 0$, apply the EDM sampler
   $\alpha^{(i+1)} = \mathrm{EDM\_sampler}(\tilde{\alpha}^{(i)}, \{\sigma_s^{(i)}\}_{s=0}^S)$;
   otherwise keep $\alpha^{(i+1)} = \tilde{\alpha}^{(i)}$. -/
noncomputable def pnpDiffusionStep (cfg : AdamParams)
    (grad : EuclideanSpace ℝ (Fin G) → EuclideanSpace ℝ (Fin G))
    (D : EuclideanSpace ℝ (Fin G) → ℝ → EuclideanSpace ℝ (Fin G))
    (σ_sched : ℕ → ℕ → ℝ) (T S i : ℕ)
    (st : AdamState (Fin G)) : AdamState (Fin G) :=
  let st_tilde := pnpDataConsistencyStep cfg grad st
  let α_next : EuclideanSpace ℝ (Fin G) :=
    if (i + 1) % T = 0 then edmSampler D (σ_sched i) S (ofGridFun st_tilde.params)
    else ofGridFun st_tilde.params
  { st_tilde with params := toGridFun α_next }

theorem pnpDiffusionStep_def (cfg : AdamParams)
    (grad : EuclideanSpace ℝ (Fin G) → EuclideanSpace ℝ (Fin G))
    (D : EuclideanSpace ℝ (Fin G) → ℝ → EuclideanSpace ℝ (Fin G))
    (σ_sched : ℕ → ℕ → ℝ) (T S i : ℕ)
    (st : AdamState (Fin G)) :
    pnpDiffusionStep cfg grad D σ_sched T S i st =
      let st_tilde := pnpDataConsistencyStep cfg grad st
      let α_next :=
        if (i + 1) % T = 0 then edmSampler D (σ_sched i) S (ofGridFun st_tilde.params)
        else ofGridFun st_tilde.params
      { st_tilde with params := toGridFun α_next } :=
  rfl

/-- Exact Algorithm 1 medium update at trigger vs. non-trigger iterations. -/
theorem pnpMedium_pnpDiffusionStep_of_mod_eq_zero (cfg : AdamParams)
    (grad : EuclideanSpace ℝ (Fin G) → EuclideanSpace ℝ (Fin G))
    (D : EuclideanSpace ℝ (Fin G) → ℝ → EuclideanSpace ℝ (Fin G))
    (σ_sched : ℕ → ℕ → ℝ) {T S i : ℕ} (hmod : (i + 1) % T = 0)
    (st : AdamState (Fin G)) :
    pnpMedium (pnpDiffusionStep cfg grad D σ_sched T S i st) =
      edmSampler D (σ_sched i) S (ofGridFun (pnpDataConsistencyStep cfg grad st).params) := by
  simp [pnpDiffusionStep, pnpMedium, hmod]

theorem pnpMedium_pnpDiffusionStep_of_mod_ne_zero (cfg : AdamParams)
    (grad : EuclideanSpace ℝ (Fin G) → EuclideanSpace ℝ (Fin G))
    (D : EuclideanSpace ℝ (Fin G) → ℝ → EuclideanSpace ℝ (Fin G))
    (σ_sched : ℕ → ℕ → ℝ) {T S i : ℕ} (hmod : (i + 1) % T ≠ 0)
    (st : AdamState (Fin G)) :
    pnpMedium (pnpDiffusionStep cfg grad D σ_sched T S i st) =
      ofGridFun (pnpDataConsistencyStep cfg grad st).params := by
  simp [pnpDiffusionStep, pnpMedium, hmod]

/-- $I$-iteration Algorithm 1 rollout from $\alpha^{(0)}$. -/
noncomputable def pnpDiffusionRollout (cfg : AdamParams)
    (grad : EuclideanSpace ℝ (Fin G) → EuclideanSpace ℝ (Fin G))
    (D : EuclideanSpace ℝ (Fin G) → ℝ → EuclideanSpace ℝ (Fin G))
    (σ_sched : ℕ → ℕ → ℝ) (T S : ℕ) : ℕ → EuclideanSpace ℝ (Fin G) → AdamState (Fin G)
  | 0, α₀ => pnpInitState α₀
  | i + 1, α₀ =>
    pnpDiffusionStep cfg grad D σ_sched T S i
      (pnpDiffusionRollout cfg grad D σ_sched T S i α₀)

@[simp]
theorem pnpDiffusionRollout_zero (cfg : AdamParams)
    (grad : EuclideanSpace ℝ (Fin G) → EuclideanSpace ℝ (Fin G))
    (D : EuclideanSpace ℝ (Fin G) → ℝ → EuclideanSpace ℝ (Fin G))
    (σ_sched : ℕ → ℕ → ℝ) (T S : ℕ) (α₀ : EuclideanSpace ℝ (Fin G)) :
    pnpDiffusionRollout cfg grad D σ_sched T S 0 α₀ = pnpInitState α₀ :=
  rfl

@[simp]
theorem pnpDiffusionRollout_succ (cfg : AdamParams)
    (grad : EuclideanSpace ℝ (Fin G) → EuclideanSpace ℝ (Fin G))
    (D : EuclideanSpace ℝ (Fin G) → ℝ → EuclideanSpace ℝ (Fin G))
    (σ_sched : ℕ → ℕ → ℝ) (T S i : ℕ) (α₀ : EuclideanSpace ℝ (Fin G)) :
    pnpDiffusionRollout cfg grad D σ_sched T S (i + 1) α₀ =
      pnpDiffusionStep cfg grad D σ_sched T S i
        (pnpDiffusionRollout cfg grad D σ_sched T S i α₀) :=
  rfl

/-- Adam step counter invariance along `pnpDiffusionRollout`: after $i$ iterations,
`st.step = i`. -/
@[simp]
theorem pnpDiffusionRollout_step (cfg : AdamParams)
    (grad : EuclideanSpace ℝ (Fin G) → EuclideanSpace ℝ (Fin G))
    (D : EuclideanSpace ℝ (Fin G) → ℝ → EuclideanSpace ℝ (Fin G))
    (σ_sched : ℕ → ℕ → ℝ) (T S i : ℕ) (α₀ : EuclideanSpace ℝ (Fin G)) :
    (pnpDiffusionRollout cfg grad D σ_sched T S i α₀).step = i := by
  induction i with
  | zero => simp [pnpInitState]
  | succ k ih =>
    simp [pnpDiffusionStep, pnpDataConsistencyStep, ih]

/-- Delayed warmup variant used in Section 4.2 (lines 758--770): the EDM prior is triggered every
$T$ steps strictly after the warmup threshold (`warmup ≤ i ∧ (i + 1) % T = 0`). -/
noncomputable def delayedPnpDiffusionStep (cfg : AdamParams)
    (grad : EuclideanSpace ℝ (Fin G) → EuclideanSpace ℝ (Fin G))
    (D : EuclideanSpace ℝ (Fin G) → ℝ → EuclideanSpace ℝ (Fin G))
    (σ_sched : ℕ → ℕ → ℝ) (T warmup S i : ℕ)
    (st : AdamState (Fin G)) : AdamState (Fin G) :=
  let st_tilde := pnpDataConsistencyStep cfg grad st
  let α_next : EuclideanSpace ℝ (Fin G) :=
    if warmup ≤ i ∧ (i + 1) % T = 0 then edmSampler D (σ_sched i) S (ofGridFun st_tilde.params)
    else ofGridFun st_tilde.params
  { st_tilde with params := toGridFun α_next }

/-- $I$-iteration Section 4.2 delayed-warmup PnP diffusion rollout. -/
noncomputable def delayedPnpDiffusionRollout (cfg : AdamParams)
    (grad : EuclideanSpace ℝ (Fin G) → EuclideanSpace ℝ (Fin G))
    (D : EuclideanSpace ℝ (Fin G) → ℝ → EuclideanSpace ℝ (Fin G))
    (σ_sched : ℕ → ℕ → ℝ) (T warmup S : ℕ) :
    ℕ → EuclideanSpace ℝ (Fin G) → AdamState (Fin G)
  | 0, α₀ => pnpInitState α₀
  | i + 1, α₀ =>
    delayedPnpDiffusionStep cfg grad D σ_sched T warmup S i
      (delayedPnpDiffusionRollout cfg grad D σ_sched T warmup S i α₀)

/-- During the warmup phase `i ≤ warmup`, `delayedPnpDiffusionRollout` performs pure Adam
data-consistency updates with zero EDM prior triggers, matching `adamFeedback`. -/
theorem delayedPnpDiffusionRollout_warmup_eq_adamFeedback (cfg : AdamParams)
    (grad : EuclideanSpace ℝ (Fin G) → EuclideanSpace ℝ (Fin G))
    (D : EuclideanSpace ℝ (Fin G) → ℝ → EuclideanSpace ℝ (Fin G))
    (σ_sched : ℕ → ℕ → ℝ) (T warmup S i : ℕ) (hi : i ≤ warmup)
    (α₀ : EuclideanSpace ℝ (Fin G)) :
    delayedPnpDiffusionRollout cfg grad D σ_sched T warmup S i α₀ =
      adamFeedback cfg (fun v ↦ toGridFun (grad (ofGridFun v))) i (toGridFun α₀) := by
  induction i with
  | zero => rfl
  | succ k ih =>
    have hk_lt : k < warmup := hi
    have hk_not : ¬ (warmup ≤ k ∧ (k + 1) % T = 0) := fun h ↦ absurd h.1 (not_le.mpr hk_lt)
    rw [delayedPnpDiffusionRollout, delayedPnpDiffusionStep, ite_eq_right_iff.mpr (fun h ↦
      False.elim (hk_not h)), toGridFun_ofGridFun, ih hk_lt.le, adamFeedback_succ]
    rfl

/-- Number of EDM prior invocations across $I$ iterations when triggered at iterations matching a
decidable predicate `trigger : ℕ → Prop` on `Finset.range I`. -/
def edmCallCount (trigger : ℕ → Prop) [DecidablePred trigger] (I : ℕ) : ℕ :=
  ((Finset.range I).filter trigger).card

theorem edmCallCount_periodic_succ (T I : ℕ) :
    edmCallCount (fun i ↦ (i + 1) % T = 0) (I + 1) =
      edmCallCount (fun i ↦ (i + 1) % T = 0) I + if (I + 1) % T = 0 then 1 else 0 := by
  rw [edmCallCount, edmCallCount, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · rfl

/-- Exact EDM invocation count for periodic Algorithm 1: across $I$ iterations with period
$T > 0$, the EDM sampler is called $\lfloor I / T \rfloor$ times. -/
theorem edmCallCount_periodic_eq_div (T I : ℕ) (hT : 0 < T) :
    edmCallCount (fun i ↦ (i + 1) % T = 0) I = I / T := by
  induction I with
  | zero => simp [edmCallCount]
  | succ k ih =>
    rw [edmCallCount_periodic_succ T k, ih]
    by_cases hdiv : T ∣ k + 1
    · have hmod : (k + 1) % T = 0 := Nat.dvd_iff_mod_eq_zero.mp hdiv
      rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hmod))]
      rcases hdiv with ⟨q, hq⟩
      have hq_pos : 0 < q := by
        rcases Nat.eq_zero_or_pos q with rfl | hpos
        · simp at hq
        · exact hpos
      have hk_eq : k = T * (q - 1) + (T - 1) := by
        have h1 : T * q = T * (q - 1) + T := by
          calc T * q = T * (q - 1 + 1) := by congr 1; omega
            _ = T * (q - 1) + T := by ring
        omega
      rw [hq, Nat.mul_div_right _ hT, hk_eq, Nat.mul_add_div hT,
        Nat.div_eq_of_lt (Nat.sub_lt hT Nat.zero_lt_one), add_zero]
      omega
    · have hmod : (k + 1) % T ≠ 0 := mt Nat.dvd_iff_mod_eq_zero.mpr hdiv
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hmod h)), add_zero]
      have hk1_eq : k + 1 = T * (k / T) + (k % T + 1) := by
        have := Nat.div_add_mod k T
        omega
      have hrem_lt : k % T + 1 < T := by
        have hlt : k % T < T := Nat.mod_lt k hT
        have hne : k % T + 1 ≠ T := by
          intro heq
          apply hdiv
          refine ⟨k / T + 1, ?_⟩
          have := Nat.div_add_mod k T
          linarith
        omega
      rw [hk1_eq, Nat.mul_add_div hT, Nat.div_eq_of_lt hrem_lt, add_zero]

/-- Exact EDM invocation count in the Section 4.2 benchmark (`I = 1000`, `T = 30`,
`warmup = 200`): the EDM sampler is called `27` times (at $i + 1 \in \{210, 240, \dots, 990\}$).
-/
theorem edmCallCount_benchmark :
    edmCallCount (fun i ↦ 200 ≤ i ∧ (i + 1) % 30 = 0) 1000 = 27 := by
  have hsplit : (Finset.range 1000).filter (fun i ↦ 200 ≤ i ∧ (i + 1) % 30 = 0) =
      (Finset.range 1000).filter (fun i ↦ (i + 1) % 30 = 0) \
        (Finset.range 200).filter (fun i ↦ (i + 1) % 30 = 0) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff]
    omega
  have hsub : (Finset.range 200).filter (fun i ↦ (i + 1) % 30 = 0) ⊆
      (Finset.range 1000).filter (fun i ↦ (i + 1) % 30 = 0) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    exact ⟨by omega, hi.2⟩
  have h1000 : ((Finset.range 1000).filter (fun i ↦ (i + 1) % 30 = 0)).card = 1000 / 30 :=
    edmCallCount_periodic_eq_div 30 1000 (by decide)
  have h200 : ((Finset.range 200).filter (fun i ↦ (i + 1) % 30 = 0)).card = 200 / 30 :=
    edmCallCount_periodic_eq_div 30 200 (by decide)
  rw [edmCallCount, hsplit, Finset.card_sdiff_of_subset hsub, h1000, h200]

end PnPDiffusionAlgorithm

/-! ### 4. Complex Additive Gaussian Noise Variance and Benchmark Floor (Section 4.2) -/

section ComplexGaussianNoise

private lemma integral_sq_gaussianReal_centered (v : ℝ≥0) :
    ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v = (v : ℝ) := by
  have hvar := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
  simpa using hvar

private lemma integrable_sq_gaussianReal_centered (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 v) :=
  (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq

/-- Exact expected squared complex modulus of additive Gaussian noise
$\eta^\delta = \varepsilon_{\mathrm{re}} + i\,\varepsilon_{\mathrm{im}}$ with independent
$\varepsilon_{\mathrm{re}}, \varepsilon_{\mathrm{im}} \sim \mathcal{N}(0, \sigma^2)$:
$\mathbb{E}[\|\eta^\delta\|^2] = 2\sigma^2$. -/
theorem complexGaussianNoise_expected_norm_sq (σ : ℝ) :
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    (∫ re : ℝ, (∫ im : ℝ, ‖(⟨re, im⟩ : ℂ)‖ ^ 2 ∂gaussianReal 0 v) ∂gaussianReal 0 v) =
      2 * σ ^ 2 := by
  intro v
  have hnorm : ∀ re im : ℝ, ‖(⟨re, im⟩ : ℂ)‖ ^ 2 = re ^ 2 + im ^ 2 := by
    intro re im
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [sq]
  simp_rw [hnorm]
  have h_inner : ∀ re : ℝ,
      (∫ im : ℝ, (re ^ 2 + im ^ 2) ∂gaussianReal 0 v) = re ^ 2 + σ ^ 2 := by
    intro re
    rw [integral_add (integrable_const _) (integrable_sq_gaussianReal_centered v),
      integral_const, probReal_univ, one_smul, integral_sq_gaussianReal_centered]
    rfl
  simp_rw [h_inner]
  rw [integral_add (integrable_sq_gaussianReal_centered v) (integrable_const _),
    integral_sq_gaussianReal_centered, integral_const, probReal_univ, one_smul]
  change σ ^ 2 + σ ^ 2 = 2 * σ ^ 2
  ring

/-- Benchmark complex Gaussian noise floor (Section 4.2, lines 751--756): when
$\sigma = \sqrt{2}\,\delta\,u_{\max}$, the expected squared noise power is
$2\sigma^2 = 4\delta^2 u_{\max}^2$, which equals $0.04\,u_{\max}^2$ at $\delta = 10\%$. -/
theorem complexGaussianNoise_expected_norm_sq_benchmark (δ u_max : ℝ) :
    let σ := Real.sqrt 2 * δ * u_max
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    (∫ re : ℝ, (∫ im : ℝ, ‖(⟨re, im⟩ : ℂ)‖ ^ 2 ∂gaussianReal 0 v) ∂gaussianReal 0 v) =
      4 * δ ^ 2 * u_max ^ 2 := by
  intro σ v
  rw [complexGaussianNoise_expected_norm_sq σ]
  have hσ_sq : σ ^ 2 = 2 * δ ^ 2 * u_max ^ 2 := by
    dsimp [σ]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  rw [hσ_sq]
  ring

theorem complexGaussianNoise_expected_norm_sq_ten_percent (u_max : ℝ) :
    let σ := Real.sqrt 2 * (1 / 10 : ℝ) * u_max
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    (∫ re : ℝ, (∫ im : ℝ, ‖(⟨re, im⟩ : ℂ)‖ ^ 2 ∂gaussianReal 0 v) ∂gaussianReal 0 v) =
      (1 / 25 : ℝ) * u_max ^ 2 := by
  intro σ v
  rw [complexGaussianNoise_expected_norm_sq_benchmark (1 / 10 : ℝ) u_max]
  ring

/-- Matrix-level expected squared Frobenius noise power over $M$ sources and $N$ receivers:
with per-entry expected squared noise $2\sigma^2$, the normalized expected ground-truth misfit
$(M N)^{-1} \mathbb{E}[\|\epsilon\|_F^2]$ equals $2\sigma^2$ (and $4\delta^2 u_{\max}^2$ at
$\sigma = \sqrt{2}\,\delta\,u_{\max}$). -/
theorem matrix_complexGaussianNoise_expected_frobenius_sq (M N : ℕ) [NeZero M] [NeZero N]
    (σ : ℝ) :
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    ((M : ℝ) * (N : ℝ))⁻¹ * ∑ _m : Fin M, ∑ _n : Fin N,
        (∫ re : ℝ, (∫ im : ℝ, ‖(⟨re, im⟩ : ℂ)‖ ^ 2 ∂gaussianReal 0 v) ∂gaussianReal 0 v) =
      2 * σ ^ 2 := by
  intro v
  rw [complexGaussianNoise_expected_norm_sq σ]
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hM, hN]

end ComplexGaussianNoise

/-! ### 5. Regularization Comparison: Unregularized vs. Tikhonov vs. PnP Sawtooth Dynamics -/

section RegularizationComparison

/-- Unregularized normal-equation residual error amplification for a linearized mode with
singular value $s > 0$ under perturbation $y = s \alpha_{\mathrm{true}} + \delta y$: solving
$\min_\alpha (s \alpha - y)^2$ recovers $\hat{\alpha}_{\mathrm{unreg}} = \alpha_{\mathrm{true}} +
\delta y / s$, amplifying small-singular-value errors by $s^{-1}$. -/
theorem unregLinearResidual_amplification {s α_true δy : ℝ} (hs : s ≠ 0) :
    let y := s * α_true + δy
    let α_hat := y / s
    IsMinOn (fun α : ℝ ↦ (s * α - y) ^ 2) Set.univ α_hat ∧
      |α_hat - α_true| = |δy| / |s| := by
  intro y α_hat
  have hzero : (s * α_hat - y) ^ 2 = 0 := by
    dsimp [α_hat]
    rw [mul_div_cancel₀ _ hs, sub_self, sq_eq_zero_iff]
  refine ⟨fun α _ ↦ ?_, ?_⟩
  · change (s * α_hat - y) ^ 2 ≤ (s * α - y) ^ 2
    rw [hzero]
    exact sq_nonneg _
  · have hdiff : α_hat - α_true = δy / s := by
      dsimp [α_hat, y]
      field_simp [hs]
      ring
    rw [hdiff, abs_div]

/-- Exact closed-form Tikhonov regularized scalar objective
$J_\lambda(\alpha) = (s \alpha - y)^2 + \lambda \alpha^2$ for singular value $s$ and penalty
$\lambda \ge 0$. -/
noncomputable def tikhonovScalarObj (s y lam α : ℝ) : ℝ :=
  (s * α - y) ^ 2 + lam * α ^ 2

/-- Closed-form ridge minimizer $\hat{\alpha}_\lambda = \frac{s y}{s^2 + \lambda}$ of
`tikhonovScalarObj`. -/
noncomputable def tikhonovScalarMinimizer (s y lam : ℝ) : ℝ :=
  (s * y) / (s ^ 2 + lam)

/-- Exact completion-of-squares identity around `tikhonovScalarMinimizer` proving global
optimality of the Tikhonov ridge estimator whenever $0 < s^2 + \lambda$. -/
theorem tikhonovScalarObj_eq_add_sq {s lam : ℝ} (hsl : s ^ 2 + lam ≠ 0) (y α : ℝ) :
    tikhonovScalarObj s y lam α =
      tikhonovScalarObj s y lam (tikhonovScalarMinimizer s y lam) +
        (s ^ 2 + lam) * (α - tikhonovScalarMinimizer s y lam) ^ 2 := by
  dsimp [tikhonovScalarObj, tikhonovScalarMinimizer]
  field_simp [hsl]
  ring

/-- Global optimality of `tikhonovScalarMinimizer` for $0 < s^2 + \lambda$. -/
theorem tikhonovScalar_isMinOn {s lam : ℝ} (hsl : 0 < s ^ 2 + lam) (y : ℝ) :
    IsMinOn (tikhonovScalarObj s y lam) Set.univ (tikhonovScalarMinimizer s y lam) := by
  intro α _
  change tikhonovScalarObj s y lam (tikhonovScalarMinimizer s y lam) ≤
    tikhonovScalarObj s y lam α
  rw [tikhonovScalarObj_eq_add_sq hsl.ne' y α]
  exact le_add_of_nonneg_right (mul_nonneg hsl.le (sq_nonneg _))

/-- Exact shrinkage and bias of the Tikhonov solution on clean data
$y = s \alpha_{\mathrm{true}}$:
$\hat{\alpha}_\lambda = \frac{s^2}{s^2 + \lambda}\alpha_{\mathrm{true}}$
and $|\hat{\alpha}_\lambda - \alpha_{\mathrm{true}}| = \frac{\lambda}{s^2 + \lambda}
|\alpha_{\mathrm{true}}|$, explaining the peak/trough attenuation observed in Figure 10(b). -/
theorem tikhonovScalar_clean_shrinkage_and_bias (s lam α_true : ℝ) (hsl : s ^ 2 + lam ≠ 0) :
    let y := s * α_true
    tikhonovScalarMinimizer s y lam = (s ^ 2 / (s ^ 2 + lam)) * α_true ∧
      |tikhonovScalarMinimizer s y lam - α_true| =
        (|lam| / |s ^ 2 + lam|) * |α_true| := by
  intro y
  have hshr : tikhonovScalarMinimizer s y lam = (s ^ 2 / (s ^ 2 + lam)) * α_true := by
    dsimp [tikhonovScalarMinimizer, y]
    ring
  refine ⟨hshr, ?_⟩
  have hbias : tikhonovScalarMinimizer s y lam - α_true = -(lam / (s ^ 2 + lam)) * α_true := by
    rw [hshr]
    field_simp [hsl]
    ring
  rw [hbias, abs_mul, abs_neg, abs_div]

/-- Monotone oversmoothing bias: for any mode with true amplitude $\alpha_{\mathrm{true}} \neq 0$,
increasing the Tikhonov penalty $\lambda_1 < \lambda_2$ strictly increases the relative estimation
bias $\frac{\lambda}{s^2 + \lambda}|\alpha_{\mathrm{true}}|$ on clean observations. -/
theorem tikhonovScalar_bias_strictMono {s α_true lam₁ lam₂ : ℝ} (hα : α_true ≠ 0)
    (hlam₁ : 0 ≤ lam₁) (hlam : lam₁ < lam₂) (hs : s ≠ 0) :
    |tikhonovScalarMinimizer s (s * α_true) lam₁ - α_true| <
      |tikhonovScalarMinimizer s (s * α_true) lam₂ - α_true| := by
  have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
  have hsl₁ : 0 < s ^ 2 + lam₁ := by linarith
  have hsl₂ : 0 < s ^ 2 + lam₂ := by linarith
  have h1 := (tikhonovScalar_clean_shrinkage_and_bias s lam₁ α_true hsl₁.ne').2
  have h2 := (tikhonovScalar_clean_shrinkage_and_bias s lam₂ α_true hsl₂.ne').2
  rw [h1, h2, abs_of_nonneg hlam₁, abs_of_pos (lt_of_le_of_lt hlam₁ hlam),
    abs_of_pos hsl₁, abs_of_pos hsl₂]
  have hα_pos : 0 < |α_true| := abs_pos.mpr hα
  have hfrac : lam₁ / (s ^ 2 + lam₁) < lam₂ / (s ^ 2 + lam₂) := by
    rw [div_lt_div_iff₀ hsl₁ hsl₂]
    nlinarith
  exact mul_lt_mul_of_pos_right hfrac hα_pos

/-- Exact manifold-preservation and off-manifold contraction on every EDM trigger step of
`pnpDiffusionStep`: if the prior denoiser projects onto an admissible manifold
(`IsIdempotentRayProj P`) with a positive reverse-indexed schedule
`IsEDMNoiseSchedule S (σ_sched i)` (`1 ≤ S`), then at every trigger `(i + 1) % T = 0`, any clean
data-consistency iterate `α_tilde = P α_tilde` is preserved (`edmSampler_fixed_of_clean`), while
any off-manifold residual `α_tilde ≠ P α_tilde` strictly contracts by
`σ_sched i 0 / σ_sched i S < 1`. -/
theorem pnpDiffusionStep_edmTrigger_contract {G : ℕ} (cfg : AdamParams)
    (grad : EuclideanSpace ℝ (Fin G) → EuclideanSpace ℝ (Fin G))
    (P : EuclideanSpace ℝ (Fin G) → EuclideanSpace ℝ (Fin G))
    (hP : IsIdempotentRayProj P) (σ_sched : ℕ → ℕ → ℝ) {T S i : ℕ}
    (hS : 1 ≤ S) (hsched : IsEDMNoiseSchedule S (σ_sched i))
    (hmod : (i + 1) % T = 0) (st : AdamState (Fin G)) :
    let α_tilde := ofGridFun (pnpDataConsistencyStep cfg grad st).params
    let α_next := pnpMedium (pnpDiffusionStep cfg grad (fun x _ ↦ P x) σ_sched T S i st)
    P α_next = P α_tilde ∧
      ‖α_next - P α_tilde‖ = (σ_sched i 0 / σ_sched i S) * ‖α_tilde - P α_tilde‖ ∧
      (α_tilde = P α_tilde → α_next = α_tilde) ∧
      (α_tilde ≠ P α_tilde → ‖α_next - P α_tilde‖ < ‖α_tilde - P α_tilde‖) := by
  intro α_tilde α_next
  have hα_next : α_next = edmSampler (fun x _ ↦ P x) (σ_sched i) S α_tilde :=
    pnpMedium_pnpDiffusionStep_of_mod_eq_zero cfg grad (fun x _ ↦ P x) σ_sched hmod st
  have hrat := hsched.ratio_mem_Ioo hS
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hα_next]
    exact proj_edmSampler_rayProj hP (σ_sched i) S α_tilde
  · rw [hα_next, norm_edmSampler_rayProj_sub_proj hP (fun s hs ↦ hsched.ne_zero hs) α_tilde,
      abs_of_pos hrat.1]
  · intro hclean
    rw [hα_next]
    exact edmSampler_fixed_of_clean P (σ_sched i) S hclean.symm
  · intro hoff
    rw [hα_next]
    exact norm_edmSampler_rayProj_sub_proj_lt hP hsched hS hoff

/-- Sawtooth cycle theorem for delayed-warmup PnP diffusion (Section 4.2, Figure 10 / 11):
comparing the residual to a clean manifold target `α_star` satisfying `P α_star = α_star` on an
EDM trigger step `warmup ≤ i ∧ (i + 1) % T = 0` under a Hilbert subspace orthogonal projection
`K.starProjection` (so `‖z - α_star‖^2 = ‖K.starProjection z - α_star‖^2 +
‖z - K.starProjection z‖^2`): the EDM trigger leaves the in-manifold component
`K.starProjection α_tilde` completely unattenuated while damping the orthogonal artifact norm by
`σ_min / σ_max_now ∈ (0, 1)`, strictly reducing the total squared reconstruction error
`‖α_next - α_star‖^2 < ‖α_tilde - α_star‖^2` whenever `α_tilde ≠ K.starProjection α_tilde`. -/
theorem delayedPnpDiffusionStep_sawtooth_drop {G : ℕ} (cfg : AdamParams)
    (grad : EuclideanSpace ℝ (Fin G) → EuclideanSpace ℝ (Fin G))
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin G))) [K.HasOrthogonalProjection]
    (σ_sched : ℕ → ℕ → ℝ) {T warmup S i : ℕ} (hS : 1 ≤ S)
    (hsched : IsEDMNoiseSchedule S (σ_sched i))
    (hwarm : warmup ≤ i) (hmod : (i + 1) % T = 0)
    {α_star : EuclideanSpace ℝ (Fin G)} (hstar : α_star ∈ K)
    (st : AdamState (Fin G)) :
    let α_tilde := ofGridFun (pnpDataConsistencyStep cfg grad st).params
    let α_next := pnpMedium
      (delayedPnpDiffusionStep cfg grad (fun x _ ↦ K.starProjection x)
        σ_sched T warmup S i st)
    K.starProjection α_next = K.starProjection α_tilde ∧
      ‖α_next - α_star‖ ^ 2 =
        ‖K.starProjection α_tilde - α_star‖ ^ 2 +
          (σ_sched i 0 / σ_sched i S) ^ 2 * ‖α_tilde - K.starProjection α_tilde‖ ^ 2 ∧
      (α_tilde ≠ K.starProjection α_tilde → ‖α_next - α_star‖ < ‖α_tilde - α_star‖) := by
  intro α_tilde α_next
  have hP := isIdempotentRayProj_starProjection K
  have hα_next : α_next =
      edmSampler (fun x _ ↦ K.starProjection x) (σ_sched i) S α_tilde := by
    dsimp only [α_next, α_tilde]
    rw [pnpMedium_def, delayedPnpDiffusionStep]
    dsimp only
    rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn ⟨hwarm, hmod⟩)), ofGridFun_toGridFun]
  have hpyth_tilde :
      ‖α_tilde - α_star‖ ^ 2 =
        ‖K.starProjection α_tilde - α_star‖ ^ 2 +
          ‖α_tilde - K.starProjection α_tilde‖ ^ 2 := by
    have hsplit : α_tilde - α_star =
        (K.starProjection α_tilde - α_star) + (α_tilde - K.starProjection α_tilde) := by
      abel
    have hmem1 : K.starProjection α_tilde - α_star ∈ K :=
      K.sub_mem (K.starProjection_apply_mem α_tilde) hstar
    have hmem2 : α_tilde - K.starProjection α_tilde ∈ Kᗮ :=
      K.sub_starProjection_mem_orthogonal α_tilde
    have horth : ⟪K.starProjection α_tilde - α_star, α_tilde - K.starProjection α_tilde⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (K.mem_orthogonal' _).mp hmem2 _ hmem1
    rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]
  have hproj : K.starProjection α_next = K.starProjection α_tilde := by
    rw [hα_next]
    exact proj_edmSampler_rayProj hP (σ_sched i) S α_tilde
  have hpyth_next :
      ‖α_next - α_star‖ ^ 2 =
        ‖K.starProjection α_tilde - α_star‖ ^ 2 +
          (σ_sched i 0 / σ_sched i S) ^ 2 * ‖α_tilde - K.starProjection α_tilde‖ ^ 2 := by
    have hsplit : α_next - α_star =
        (K.starProjection α_tilde - α_star) + (α_next - K.starProjection α_tilde) := by
      abel
    have hmem1 : K.starProjection α_tilde - α_star ∈ K :=
      K.sub_mem (K.starProjection_apply_mem α_tilde) hstar
    have hmem2 : α_next - K.starProjection α_tilde ∈ Kᗮ := by
      rw [← hproj]
      exact K.sub_starProjection_mem_orthogonal α_next
    have horth : ⟪K.starProjection α_tilde - α_star, α_next - K.starProjection α_tilde⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (K.mem_orthogonal' _).mp hmem2 _ hmem1
    have hres : ‖α_next - K.starProjection α_tilde‖ =
        (σ_sched i 0 / σ_sched i S) * ‖α_tilde - K.starProjection α_tilde‖ := by
      rw [hα_next, norm_edmSampler_rayProj_sub_proj hP (fun s hs ↦ hsched.ne_zero hs) α_tilde,
        abs_of_pos (hsched.ratio_mem_Ioo hS).1]
    rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero, hres, mul_pow]
  refine ⟨hproj, hpyth_next, fun hoff ↦ ?_⟩
  have hrat := hsched.ratio_mem_Ioo hS
  have hrat_sq_lt : (σ_sched i 0 / σ_sched i S) ^ 2 < 1 := by
    nlinarith [hrat.1, hrat.2]
  have hoff_sq_pos : 0 < ‖α_tilde - K.starProjection α_tilde‖ ^ 2 :=
    sq_pos_of_pos (norm_sub_pos_iff.mpr hoff)
  have hsq_lt : ‖α_next - α_star‖ ^ 2 < ‖α_tilde - α_star‖ ^ 2 := by
    rw [hpyth_next, hpyth_tilde]
    nlinarith
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_lt

/-- Non-vacuous joint witness instantiating the Section 4.2 benchmark parameters (`G = 2`,
`M = 50`, `N = 240`, `T = 30`, `warmup = 200`, `S = 4`, `ρ = 7`, `σ_min = 0.002`,
`σ_init = 0.3`, `σ_final = 0.01`, `η = 0.001`) on a concrete differentiable `DiscreteMscaleFNO`
and a 1D admissible subspace `K ⊂ EuclideanSpace ℝ (Fin 2)` at the first EDM trigger `i = 209`
(iteration `210`): proves differentiability of the batched misfit, exact 27-call EDM count, and
strict `≤ (1 / 5)` off-manifold artifact contraction with zero in-manifold distortion. -/
theorem pnpInversion_benchmark_witness :
    let G := 2
    let net : DiscreteMscaleFNO G 4 2 2 :=
      { scaleFactors := ![10, 100, 500, 2000]
        branchWeights := ![1, 1, 1, 1]
        branches := fun _ ↦
          { liftWeight := 0
            liftBias := 0
            layers := [{ localWeight := 1, localBias := 0, spectralMatrix := 0, act := Real.sin }]
            projWeight := 0
            projBias := 0 } }
    let f_src : Fin 50 → (Fin G → ℝ) := fun _ _ ↦ 0
    let xCoord : Fin G → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let r_idx : Fin 240 → Fin G := fun _ ↦ 0
    let Y_obs : Matrix (Fin 50) (Fin 240) ℂ := 0
    let K : Submodule ℝ (EuclideanSpace ℝ (Fin G)) := ℝ ∙ EuclideanSpace.single 0 1
    let σ_sched : ℕ → ℕ → ℝ := fun i ↦
      repairedKarrasSigma (adaptiveSigmaMax (3 / 10) (1 / 100) 1000 i) (2 / 1000) 7 4
    let st := pnpInitState (EuclideanSpace.single 1 1)
    Differentiable ℝ (gridFwiDataMisfit (fun α f ↦ net.eval α f xCoord) f_src r_idx Y_obs) ∧
      edmCallCount (fun i ↦ 200 ≤ i ∧ (i + 1) % 30 = 0) 1000 = 27 ∧
      let α_tilde := ofGridFun (pnpDataConsistencyStep adamDefaultParams
        (gradient (gridFwiDataMisfit (fun α f ↦ net.eval α f xCoord) f_src r_idx Y_obs))
        st).params
      let α_next := pnpMedium (delayedPnpDiffusionStep adamDefaultParams
        (gradient (gridFwiDataMisfit (fun α f ↦ net.eval α f xCoord) f_src r_idx Y_obs))
        (fun x _ ↦ K.starProjection x) σ_sched 30 200 4 209 st)
      K.starProjection α_next = K.starProjection α_tilde ∧
        ‖α_next - K.starProjection α_tilde‖ ≤ (1 / 5) * ‖α_tilde - K.starProjection α_tilde‖ := by
  intro G net f_src xCoord r_idx Y_obs K σ_sched st
  have hact : ∀ i : Fin 4, ∀ L ∈ (net.branches i).layers, ContDiff ℝ ⊤ L.act := by
    intro i L hL
    simp only [net, List.mem_singleton] at hL
    subst hL
    exact Real.contDiff_sin
  have hdiff := differentiable_gridFwiDataMisfit net WithTop.top_ne_zero hact f_src
    xCoord r_idx Y_obs
  refine ⟨hdiff, edmCallCount_benchmark, ?_⟩
  intro α_tilde α_next
  have hmem := adaptiveSigmaMax_mem_Ico (σ_init := (3 / 10 : ℝ)) (σ_final := (1 / 100 : ℝ))
    (by norm_num) (by decide : 209 < 1000)
  have hlt : (2 / 1000 : ℝ) < adaptiveSigmaMax (3 / 10) (1 / 100) 1000 209 := by linarith [hmem.1]
  have hsched := isEDMNoiseSchedule_repairedKarrasSigma (by decide : 0 < 4)
    (by norm_num : (0 : ℝ) < 7) (by norm_num : (0 : ℝ) < 2 / 1000) hlt
  have hP := isIdempotentRayProj_starProjection K
  have hα_next : α_next =
      edmSampler (fun x _ ↦ K.starProjection x) (σ_sched 209) 4 α_tilde := by
    dsimp only [α_next, α_tilde]
    rw [pnpMedium_def, delayedPnpDiffusionStep]
    dsimp only
    rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn ⟨by decide, by decide⟩)), ofGridFun_toGridFun]
  have hproj : K.starProjection α_next = K.starProjection α_tilde := by
    rw [hα_next]
    exact proj_edmSampler_rayProj hP (σ_sched 209) 4 α_tilde
  have hnorm : ‖α_next - K.starProjection α_tilde‖ =
      (σ_sched 209 0 / σ_sched 209 4) * ‖α_tilde - K.starProjection α_tilde‖ := by
    rw [hα_next, norm_edmSampler_rayProj_sub_proj hP (fun s hs ↦ hsched.ne_zero hs) α_tilde,
      abs_of_pos (hsched.ratio_mem_Ioo (by decide : 1 ≤ 4)).1]
  have hrat_le : σ_sched 209 0 / σ_sched 209 4 ≤ 1 / 5 := by
    have h0 : σ_sched 209 0 = 2 / 1000 :=
      repairedKarrasSigma_zero _ 4 (by norm_num) (by norm_num)
    have h4 : σ_sched 209 4 = adaptiveSigmaMax (3 / 10) (1 / 100) 1000 209 :=
      repairedKarrasSigma_last _ (by decide) (by norm_num) (by linarith [hmem.1])
    rw [h0, h4, div_le_iff₀ (by linarith [hmem.1])]
    linarith [hmem.1]
  refine ⟨hproj, ?_⟩
  rw [hnorm]
  exact mul_le_mul_of_nonneg_right hrat_le (norm_nonneg _)

end RegularizationComparison

end Papers.arxiv_2606_08448
