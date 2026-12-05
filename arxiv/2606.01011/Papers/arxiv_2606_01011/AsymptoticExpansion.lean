module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yin Tang, Yanyuan Ma, Bing Li,
   "Semiparametric Efficiency of Residual Correlation Testing under Gaussian Additive Noise
   Models", arXiv:2606.01011, https://arxiv.org/abs/2606.01011. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01011.Model
public import Mathlib.Analysis.Calculus.Taylor

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.StrongLaw

/-!
# Sample-Splitting, Cross-Fitting, and Asymptotic Influence Expansion

This module formalizes Section 3.3 and Appendix A.3 of Tang, Ma, and Li (`arXiv:2606.01011`):

- Cross-fitted residual correlation estimators $\hat\rho_1$, $\hat\rho_2$, and
  $\hat\rho = (\hat\rho_1 + \hat\rho_2)/2$ (`sec:splitting`).
- Second-order Taylor expansion of the sample correlation functional around
  $(\sigma_x^2, \sigma_y^2, \sigma_{xy})$ (`rho2_taylor_decomp`) and exact variance/covariance
  decompositions (`sigmaHatX2Sq_sub_eq`, `sigmaHatY2Sq_sub_eq`, `sigmaHatXY2_sub_eq`).
- Conditional Markov and Chebyshev rate bounds under $\|\hat m_{xk} - m_x\|_2 = o_p(n_1^{-1/4})$
  and $\|\hat m_{yk} - m_y\|_2 = o_p(n_1^{-1/4})$.
- Theorem 1 (`thm_rho2_if`): asymptotic linear expansion of $n^{1/2}(\hat\rho - \rho)$ in terms of
  the efficient influence function $\phi_{\mathrm{eff}}(X_i, Y_i, \mathbf{Z}_i)$, together with the
  parametric-rate remainder corollary (`thm_rho2_if_parametric_rate`) and Remark 1
  (`remark_reg_bias`) on regression misspecification bias.

## Main declarations

- `Papers.arxiv_2606_01011.rhoHat1`, `Papers.arxiv_2606_01011.rhoHat2`,
  `Papers.arxiv_2606_01011.rhoHatCrossFit`: split-sample and cross-fitted correlation estimators.
- `Papers.arxiv_2606_01011.rho2_taylor_decomp`: second-order Lagrange Taylor decomposition.
- `Papers.arxiv_2606_01011.thm_rho2_if`: asymptotic linear expansion of the cross-fitted
  residual correlation estimator.
- `Papers.arxiv_2606_01011.thm_rho2_if_parametric_rate`: $O_p((2m)^{-1/2})$ remainder bound under
  parametric $O_p(m^{-1/2})$ nuisance estimation rates.
- `Papers.arxiv_2606_01011.remark_reg_bias`: probability limit under misspecified nuisance
  limits $m_x^*, m_y^*$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2606_01011

section SampleSplitting

variable {Ω 𝒵 : Type*}

/-- First-split residual $\hat\epsilon_{xi1} = X_i - \hat m_{x1}(\mathbf{Z}_i)$ for
$i \in \{n_1, \dots, n_1 + n_2 - 1\}$ (`sec:splitting`). -/
@[expose] noncomputable def residX1 (X : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵) (mxHat1 : Ω → 𝒵 → ℝ)
    (i : ℕ) (ω : Ω) : ℝ :=
  X i ω - mxHat1 ω (Z i ω)

/-- First-split residual $\hat\epsilon_{yi1} = Y_i - \hat m_{y1}(\mathbf{Z}_i)$ for
$i \in \{n_1, \dots, n_1 + n_2 - 1\}$ (`sec:splitting`). -/
@[expose] noncomputable def residY1 (Y : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵) (myHat1 : Ω → 𝒵 → ℝ)
    (i : ℕ) (ω : Ω) : ℝ :=
  Y i ω - myHat1 ω (Z i ω)

/-- Second-split residual $\hat\epsilon_{xi2} = X_i - \hat m_{x2}(\mathbf{Z}_i)$ for
$i \in \{0, \dots, n_1 - 1\}$ (`sec:splitting`). -/
@[expose] noncomputable def residX2 (X : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵) (mxHat2 : Ω → 𝒵 → ℝ)
    (i : ℕ) (ω : Ω) : ℝ :=
  X i ω - mxHat2 ω (Z i ω)

/-- Second-split residual $\hat\epsilon_{yi2} = Y_i - \hat m_{y2}(\mathbf{Z}_i)$ for
$i \in \{0, \dots, n_1 - 1\}$ (`sec:splitting`). -/
@[expose] noncomputable def residY2 (Y : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵) (myHat2 : Ω → 𝒵 → ℝ)
    (i : ℕ) (ω : Ω) : ℝ :=
  Y i ω - myHat2 ω (Z i ω)

/-- Second-fold residual variance estimator
$\hat\sigma_{x2}^2 = n_2^{-1} \sum_{i=n_1}^{n_1+n_2-1} \hat\epsilon_{xi1}^2$. -/
@[expose] noncomputable def sigmaHatX2Sq (n1 n2 : ℕ) (X : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵)
    (mxHat1 : Ω → 𝒵 → ℝ) (ω : Ω) : ℝ :=
  (n2 : ℝ)⁻¹ * ∑ i ∈ Finset.Ico n1 (n1 + n2), (residX1 X Z mxHat1 i ω) ^ 2

/-- Second-fold residual variance estimator
$\hat\sigma_{y2}^2 = n_2^{-1} \sum_{i=n_1}^{n_1+n_2-1} \hat\epsilon_{yi1}^2$. -/
@[expose] noncomputable def sigmaHatY2Sq (n1 n2 : ℕ) (Y : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵)
    (myHat1 : Ω → 𝒵 → ℝ) (ω : Ω) : ℝ :=
  (n2 : ℝ)⁻¹ * ∑ i ∈ Finset.Ico n1 (n1 + n2), (residY1 Y Z myHat1 i ω) ^ 2

/-- Second-fold residual covariance estimator
$\hat\sigma_{xy2} = n_2^{-1} \sum_{i=n_1}^{n_1+n_2-1} \hat\epsilon_{xi1}\hat\epsilon_{yi1}$. -/
@[expose] noncomputable def sigmaHatXY2 (n1 n2 : ℕ) (X Y : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵)
    (mxHat1 myHat1 : Ω → 𝒵 → ℝ) (ω : Ω) : ℝ :=
  (n2 : ℝ)⁻¹ * ∑ i ∈ Finset.Ico n1 (n1 + n2),
    residX1 X Z mxHat1 i ω * residY1 Y Z myHat1 i ω

/-- First-fold residual variance estimator
$\hat\sigma_{x1}^2 = n_1^{-1} \sum_{i=0}^{n_1-1} \hat\epsilon_{xi2}^2$. -/
@[expose] noncomputable def sigmaHatX1Sq (n1 : ℕ) (X : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵)
    (mxHat2 : Ω → 𝒵 → ℝ) (ω : Ω) : ℝ :=
  (n1 : ℝ)⁻¹ * ∑ i ∈ Finset.range n1, (residX2 X Z mxHat2 i ω) ^ 2

/-- First-fold residual variance estimator
$\hat\sigma_{y1}^2 = n_1^{-1} \sum_{i=0}^{n_1-1} \hat\epsilon_{yi2}^2$. -/
@[expose] noncomputable def sigmaHatY1Sq (n1 : ℕ) (Y : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵)
    (myHat2 : Ω → 𝒵 → ℝ) (ω : Ω) : ℝ :=
  (n1 : ℝ)⁻¹ * ∑ i ∈ Finset.range n1, (residY2 Y Z myHat2 i ω) ^ 2

/-- First-fold residual covariance estimator
$\hat\sigma_{xy1} = n_1^{-1} \sum_{i=0}^{n_1-1} \hat\epsilon_{xi2}\hat\epsilon_{yi2}$. -/
@[expose] noncomputable def sigmaHatXY1 (n1 : ℕ) (X Y : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵)
    (mxHat2 myHat2 : Ω → 𝒵 → ℝ) (ω : Ω) : ℝ :=
  (n1 : ℝ)⁻¹ * ∑ i ∈ Finset.range n1,
    residX2 X Z mxHat2 i ω * residY2 Y Z myHat2 i ω

/-- Second-fold residual correlation estimator
$\hat\rho_2 = \hat\sigma_{xy2} / (\hat\sigma_{x2}\hat\sigma_{y2})$ \eqref{eq:hat-rho2}. -/
@[expose] noncomputable def rhoHat2 (n1 n2 : ℕ) (X Y : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵)
    (mxHat1 myHat1 : Ω → 𝒵 → ℝ) (ω : Ω) : ℝ :=
  sigmaHatXY2 n1 n2 X Y Z mxHat1 myHat1 ω /
    (Real.sqrt (sigmaHatX2Sq n1 n2 X Z mxHat1 ω) * Real.sqrt (sigmaHatY2Sq n1 n2 Y Z myHat1 ω))

/-- First-fold residual correlation estimator
$\hat\rho_1 = \hat\sigma_{xy1} / (\hat\sigma_{x1}\hat\sigma_{y1})$. -/
@[expose] noncomputable def rhoHat1 (n1 _n2 : ℕ) (X Y : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵)
    (mxHat2 myHat2 : Ω → 𝒵 → ℝ) (ω : Ω) : ℝ :=
  sigmaHatXY1 n1 X Y Z mxHat2 myHat2 ω /
    (Real.sqrt (sigmaHatX1Sq n1 X Z mxHat2 ω) * Real.sqrt (sigmaHatY1Sq n1 Y Z myHat2 ω))

/-- Cross-fitted residual correlation estimator $\hat\rho = (\hat\rho_1 + \hat\rho_2) / 2$
\eqref{eq:rho-hat-final}. -/
@[expose] noncomputable def rhoHatCrossFit (n1 n2 : ℕ) (X Y : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵)
    (mxHat1 myHat1 mxHat2 myHat2 : Ω → 𝒵 → ℝ) (ω : Ω) : ℝ :=
  (rhoHat1 n1 n2 X Y Z mxHat2 myHat2 ω + rhoHat2 n1 n2 X Y Z mxHat1 myHat1 ω) / 2

@[simp] theorem residX1_apply (X : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵) (mxHat1 : Ω → 𝒵 → ℝ)
    (i : ℕ) (ω : Ω) : residX1 X Z mxHat1 i ω = X i ω - mxHat1 ω (Z i ω) := rfl

@[simp] theorem residY1_apply (Y : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵) (myHat1 : Ω → 𝒵 → ℝ)
    (i : ℕ) (ω : Ω) : residY1 Y Z myHat1 i ω = Y i ω - myHat1 ω (Z i ω) := rfl

@[simp] theorem residX2_apply (X : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵) (mxHat2 : Ω → 𝒵 → ℝ)
    (i : ℕ) (ω : Ω) : residX2 X Z mxHat2 i ω = X i ω - mxHat2 ω (Z i ω) := rfl

@[simp] theorem residY2_apply (Y : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵) (myHat2 : Ω → 𝒵 → ℝ)
    (i : ℕ) (ω : Ω) : residY2 Y Z myHat2 i ω = Y i ω - myHat2 ω (Z i ω) := rfl

@[simp] theorem sigmaHatX2Sq_apply (n1 n2 : ℕ) (X : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵)
    (mxHat1 : Ω → 𝒵 → ℝ) (ω : Ω) :
    sigmaHatX2Sq n1 n2 X Z mxHat1 ω =
      (n2 : ℝ)⁻¹ * ∑ i ∈ Finset.Ico n1 (n1 + n2), (residX1 X Z mxHat1 i ω) ^ 2 := rfl

@[simp] theorem sigmaHatY2Sq_apply (n1 n2 : ℕ) (Y : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵)
    (myHat1 : Ω → 𝒵 → ℝ) (ω : Ω) :
    sigmaHatY2Sq n1 n2 Y Z myHat1 ω =
      (n2 : ℝ)⁻¹ * ∑ i ∈ Finset.Ico n1 (n1 + n2), (residY1 Y Z myHat1 i ω) ^ 2 := rfl

@[simp] theorem sigmaHatXY2_apply (n1 n2 : ℕ) (X Y : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵)
    (mxHat1 myHat1 : Ω → 𝒵 → ℝ) (ω : Ω) :
    sigmaHatXY2 n1 n2 X Y Z mxHat1 myHat1 ω =
      (n2 : ℝ)⁻¹ * ∑ i ∈ Finset.Ico n1 (n1 + n2),
        residX1 X Z mxHat1 i ω * residY1 Y Z myHat1 i ω := rfl

@[simp] theorem sigmaHatX1Sq_apply (n1 : ℕ) (X : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵)
    (mxHat2 : Ω → 𝒵 → ℝ) (ω : Ω) :
    sigmaHatX1Sq n1 X Z mxHat2 ω =
      (n1 : ℝ)⁻¹ * ∑ i ∈ Finset.range n1, (residX2 X Z mxHat2 i ω) ^ 2 := rfl

@[simp] theorem sigmaHatY1Sq_apply (n1 : ℕ) (Y : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵)
    (myHat2 : Ω → 𝒵 → ℝ) (ω : Ω) :
    sigmaHatY1Sq n1 Y Z myHat2 ω =
      (n1 : ℝ)⁻¹ * ∑ i ∈ Finset.range n1, (residY2 Y Z myHat2 i ω) ^ 2 := rfl

@[simp] theorem sigmaHatXY1_apply (n1 : ℕ) (X Y : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵)
    (mxHat2 myHat2 : Ω → 𝒵 → ℝ) (ω : Ω) :
    sigmaHatXY1 n1 X Y Z mxHat2 myHat2 ω =
      (n1 : ℝ)⁻¹ * ∑ i ∈ Finset.range n1,
        residX2 X Z mxHat2 i ω * residY2 Y Z myHat2 i ω := rfl

@[simp] theorem rhoHat2_apply (n1 n2 : ℕ) (X Y : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵)
    (mxHat1 myHat1 : Ω → 𝒵 → ℝ) (ω : Ω) :
    rhoHat2 n1 n2 X Y Z mxHat1 myHat1 ω =
      sigmaHatXY2 n1 n2 X Y Z mxHat1 myHat1 ω /
        (Real.sqrt (sigmaHatX2Sq n1 n2 X Z mxHat1 ω) *
          Real.sqrt (sigmaHatY2Sq n1 n2 Y Z myHat1 ω)) := rfl

@[simp] theorem rhoHat1_apply (n1 n2 : ℕ) (X Y : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵)
    (mxHat2 myHat2 : Ω → 𝒵 → ℝ) (ω : Ω) :
    rhoHat1 n1 n2 X Y Z mxHat2 myHat2 ω =
      sigmaHatXY1 n1 X Y Z mxHat2 myHat2 ω /
        (Real.sqrt (sigmaHatX1Sq n1 X Z mxHat2 ω) *
          Real.sqrt (sigmaHatY1Sq n1 Y Z myHat2 ω)) := rfl

@[simp] theorem rhoHatCrossFit_apply (n1 n2 : ℕ) (X Y : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵)
    (mxHat1 myHat1 mxHat2 myHat2 : Ω → 𝒵 → ℝ) (ω : Ω) :
    rhoHatCrossFit n1 n2 X Y Z mxHat1 myHat1 mxHat2 myHat2 ω =
      (rhoHat1 n1 n2 X Y Z mxHat2 myHat2 ω + rhoHat2 n1 n2 X Y Z mxHat1 myHat1 ω) / 2 := rfl

/-- Unnormalized sum-of-products ratio representation \eqref{eq:hat-rho2} of $\hat\rho_2$ when
$n_2 > 0$. -/
theorem rhoHat2_eq_sum_ratio {n1 n2 : ℕ} (hn2 : 0 < n2) (X Y : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵)
    (mxHat1 myHat1 : Ω → 𝒵 → ℝ) (ω : Ω) :
    rhoHat2 n1 n2 X Y Z mxHat1 myHat1 ω =
      (∑ i ∈ Finset.Ico n1 (n1 + n2), residX1 X Z mxHat1 i ω * residY1 Y Z myHat1 i ω) /
        (Real.sqrt (∑ i ∈ Finset.Ico n1 (n1 + n2), (residX1 X Z mxHat1 i ω) ^ 2) *
          Real.sqrt (∑ i ∈ Finset.Ico n1 (n1 + n2), (residY1 Y Z myHat1 i ω) ^ 2)) := by
  have hn2_nonneg : (0 : ℝ) ≤ (n2 : ℝ)⁻¹ := by positivity
  have hn2_ne : (n2 : ℝ)⁻¹ ≠ 0 := by positivity
  simp only [rhoHat2_apply, sigmaHatXY2_apply, sigmaHatX2Sq_apply, sigmaHatY2Sq_apply]
  rw [Real.sqrt_mul hn2_nonneg, Real.sqrt_mul hn2_nonneg]
  have hden :
      (Real.sqrt (n2 : ℝ)⁻¹ *
          Real.sqrt (∑ i ∈ Finset.Ico n1 (n1 + n2), (residX1 X Z mxHat1 i ω) ^ 2)) *
        (Real.sqrt (n2 : ℝ)⁻¹ *
          Real.sqrt (∑ i ∈ Finset.Ico n1 (n1 + n2), (residY1 Y Z myHat1 i ω) ^ 2)) =
      (n2 : ℝ)⁻¹ *
        (Real.sqrt (∑ i ∈ Finset.Ico n1 (n1 + n2), (residX1 X Z mxHat1 i ω) ^ 2) *
          Real.sqrt (∑ i ∈ Finset.Ico n1 (n1 + n2), (residY1 Y Z myHat1 i ω) ^ 2)) := by
    calc _ = (Real.sqrt (n2 : ℝ)⁻¹ * Real.sqrt (n2 : ℝ)⁻¹) *
            (Real.sqrt (∑ i ∈ Finset.Ico n1 (n1 + n2), (residX1 X Z mxHat1 i ω) ^ 2) *
              Real.sqrt (∑ i ∈ Finset.Ico n1 (n1 + n2), (residY1 Y Z myHat1 i ω) ^ 2)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hn2_nonneg]
  rw [hden, mul_div_mul_left _ _ hn2_ne]

end SampleSplitting

section TaylorAndAlgebra

/-- Second-order Lagrange Taylor decomposition of the correlation map
$(u, v, w) \mapsto w / (\sqrt{u}\sqrt{v})$ around $(\sigma_x^2, \sigma_y^2, \sigma_{xy})$
(equations \eqref{eq:rho2-decomp}--\eqref{eq:remainder}). -/
theorem rho2_taylor_decomp {σx σy u v : ℝ} (hσx : 0 < σx) (hσy : 0 < σy)
    (hu : 0 < u) (hv : 0 < v) (w σxy : ℝ) :
    ∃ σxStar σyStar σxyStar : ℝ,
      0 < σxStar ∧ 0 < σyStar ∧
      σxStar ^ 2 ∈ Set.uIcc (σx ^ 2) u ∧
      σyStar ^ 2 ∈ Set.uIcc (σy ^ 2) v ∧
      σxyStar ∈ Set.uIcc σxy w ∧
      w / (Real.sqrt u * Real.sqrt v) - σxy / (σx * σy) =
        (σx * σy)⁻¹ * (w - σxy) - σxy / (2 * σx ^ 3 * σy) * (u - σx ^ 2) -
        σxy / (2 * σx * σy ^ 3) * (v - σy ^ 2) +
        (-(2 * σxStar ^ 3 * σyStar)⁻¹ * (w - σxy) * (u - σx ^ 2) -
         (2 * σxStar * σyStar ^ 3)⁻¹ * (w - σxy) * (v - σy ^ 2) +
         σxyStar / (4 * σxStar ^ 3 * σyStar ^ 3) * (u - σx ^ 2) * (v - σy ^ 2) +
         3 * σxyStar / (8 * σxStar ^ 5 * σyStar) * (u - σx ^ 2) ^ 2 +
         3 * σxyStar / (8 * σxStar * σyStar ^ 5) * (v - σy ^ 2) ^ 2) := by
  by_cases heq : u = σx ^ 2 ∧ v = σy ^ 2 ∧ w = σxy
  · rcases heq with ⟨rfl, rfl, rfl⟩
    refine ⟨σx, σy, w, hσx, hσy, left_mem_uIcc, left_mem_uIcc, left_mem_uIcc, ?_⟩
    rw [Real.sqrt_sq hσx.le, Real.sqrt_sq hσy.le]; ring
  · let Δu := u - σx ^ 2; let Δv := v - σy ^ 2; let Δw := w - σxy
    let a : ℝ → ℝ := fun t ↦ σx ^ 2 + t * Δu
    let b : ℝ → ℝ := fun t ↦ σy ^ 2 + t * Δv
    let c : ℝ → ℝ := fun t ↦ σxy + t * Δw
    let f : ℝ → ℝ := fun t ↦ c t / (Real.sqrt (a t) * Real.sqrt (b t))
    let f₁ : ℝ → ℝ := fun t ↦
      Δw / (Real.sqrt (a t) * Real.sqrt (b t)) -
      (c t * Δu) / (2 * Real.sqrt (a t) ^ 3 * Real.sqrt (b t)) -
      (c t * Δv) / (2 * Real.sqrt (a t) * Real.sqrt (b t) ^ 3)
    let f₂ : ℝ → ℝ := fun t ↦
      -(Real.sqrt (a t) ^ 3 * Real.sqrt (b t))⁻¹ * Δw * Δu -
      (Real.sqrt (a t) * Real.sqrt (b t) ^ 3)⁻¹ * Δw * Δv +
      c t / (2 * Real.sqrt (a t) ^ 3 * Real.sqrt (b t) ^ 3) * Δu * Δv +
      3 * c t / (4 * Real.sqrt (a t) ^ 5 * Real.sqrt (b t)) * Δu ^ 2 +
      3 * c t / (4 * Real.sqrt (a t) * Real.sqrt (b t) ^ 5) * Δv ^ 2
    let U : Set ℝ := {t | 0 < a t ∧ 0 < b t}
    have hlin_pos : ∀ {x₀ x₁ t : ℝ}, 0 < x₀ → 0 < x₁ → t ∈ Set.Icc (0 : ℝ) 1 →
        0 < x₀ + t * (x₁ - x₀) := by
      intro x₀ x₁ t hx₀ hx₁ ht
      have h1 : x₀ + t * (x₁ - x₀) = (1 - t) * x₀ + t * x₁ := by ring
      rw [h1]
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simp [hx₀]
      · have h2 : 0 ≤ (1 - t) * x₀ := by nlinarith [ht.2]
        have h3 : 0 < t * x₁ := mul_pos ht0 hx₁
        linarith
    have hIcc_sub_U : Set.Icc (0 : ℝ) 1 ⊆ U := fun t ht ↦
      ⟨hlin_pos (sq_pos_of_pos hσx) hu ht, hlin_pos (sq_pos_of_pos hσy) hv ht⟩
    have ha_deriv : ∀ t, HasDerivAt a Δu t := fun t ↦ by
      simpa [a] using ((hasDerivAt_id t).mul_const Δu).const_add (σx ^ 2)
    have hb_deriv : ∀ t, HasDerivAt b Δv t := fun t ↦ by
      simpa [b] using ((hasDerivAt_id t).mul_const Δv).const_add (σy ^ 2)
    have hc_deriv : ∀ t, HasDerivAt c Δw t := fun t ↦ by
      simpa [c] using ((hasDerivAt_id t).mul_const Δw).const_add σxy
    have hsqrt_a : ∀ t ∈ U,
        HasDerivAt (fun s ↦ Real.sqrt (a s)) (Δu / (2 * Real.sqrt (a t))) t :=
      fun t ht ↦ HasDerivAt.sqrt (ha_deriv t) ht.1.ne'
    have hsqrt_b : ∀ t ∈ U,
        HasDerivAt (fun s ↦ Real.sqrt (b s)) (Δv / (2 * Real.sqrt (b t))) t :=
      fun t ht ↦ HasDerivAt.sqrt (hb_deriv t) ht.2.ne'
    have hf_deriv : ∀ t ∈ U, HasDerivAt f (f₁ t) t := by
      intro t ht
      have hpa : 0 < Real.sqrt (a t) := Real.sqrt_pos.mpr ht.1
      have hpb : 0 < Real.sqrt (b t) := Real.sqrt_pos.mpr ht.2
      refine ((hc_deriv t).div ((hsqrt_a t ht).mul (hsqrt_b t ht))
        (mul_ne_zero hpa.ne' hpb.ne')).congr_deriv ?_
      dsimp only [f₁, Pi.mul_apply]; field_simp [hpa.ne', hpb.ne']; ring
    have hf₁_deriv : ∀ t ∈ U, HasDerivAt f₁ (f₂ t) t := by
      intro t ht
      have hpa : 0 < Real.sqrt (a t) := Real.sqrt_pos.mpr ht.1
      have hpb : 0 < Real.sqrt (b t) := Real.sqrt_pos.mpr ht.2
      have h1 := (hasDerivAt_const t Δw).div ((hsqrt_a t ht).mul (hsqrt_b t ht))
        (mul_ne_zero hpa.ne' hpb.ne')
      have h2 := ((hc_deriv t).mul_const Δu).div
        ((((hsqrt_a t ht).pow 3).const_mul 2).mul (hsqrt_b t ht))
        (by simp only [Pi.mul_apply, Pi.pow_apply]; positivity)
      have h3 := ((hc_deriv t).mul_const Δv).div
        (((hsqrt_a t ht).const_mul 2).mul ((hsqrt_b t ht).pow 3))
        (by simp only [Pi.mul_apply, Pi.pow_apply]; positivity)
      refine ((h1.sub h2).sub h3).congr_deriv ?_
      dsimp only [f₂, Pi.mul_apply, Pi.pow_apply]; field_simp [hpa.ne', hpb.ne']; ring
    have huIcc_eq : Set.uIcc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := Set.uIcc_of_le zero_le_one
    have huIoo_eq : Set.uIoo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := Set.uIoo_of_le zero_le_one
    have hderiv1 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        iteratedDerivWithin 1 f (Set.Icc (0 : ℝ) 1) t = f₁ t := fun t ht ↦ by
      rw [iteratedDerivWithin_one]
      exact (hf_deriv t (hIcc_sub_U ht)).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one t ht)
    have hf_contDiff1 : ContDiffOn ℝ 1 f (Set.uIcc (0 : ℝ) 1) := by
      rw [huIcc_eq, contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
      refine ⟨fun t ht ↦ (hf_deriv t (hIcc_sub_U ht)).differentiableAt.differentiableWithinAt,
        (ContinuousOn.mono (fun t ht ↦ (hf₁_deriv t ht).continuousAt.continuousWithinAt)
          hIcc_sub_U).congr
          fun t ht ↦ (hf_deriv t (hIcc_sub_U ht)).hasDerivWithinAt.derivWithin
            (uniqueDiffOn_Icc zero_lt_one t ht)⟩
    have hf_diff2 : DifferentiableOn ℝ (iteratedDerivWithin 1 f (Set.uIcc (0 : ℝ) 1))
        (Set.uIoo (0 : ℝ) 1) := by
      rw [huIcc_eq, huIoo_eq]
      exact DifferentiableOn.congr
        (fun t ht ↦ (hf₁_deriv t
          (hIcc_sub_U (Set.Ioo_subset_Icc_self ht))).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ hderiv1 t (Set.Ioo_subset_Icc_self ht))
    obtain ⟨t', ht'_mem, ht'_eq⟩ :=
      taylor_mean_remainder_lagrange zero_ne_one hf_contDiff1 hf_diff2
    rw [huIoo_eq] at ht'_mem
    have ht'_Icc : t' ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht'_mem
    have ha_t' : 0 < a t' := (hIcc_sub_U ht'_Icc).1
    have hb_t' : 0 < b t' := (hIcc_sub_U ht'_Icc).2
    have hmem_uIcc : ∀ x₀ x₁ : ℝ, x₀ + t' * (x₁ - x₀) ∈ Set.uIcc x₀ x₁ := by
      intro x₀ x₁
      rcases le_total x₀ x₁ with hle | hle
      · rw [Set.uIcc_of_le hle]
        exact ⟨by nlinarith [ht'_Icc.1], by nlinarith [ht'_Icc.2]⟩
      · rw [Set.uIcc_of_ge hle]
        exact ⟨by nlinarith [ht'_Icc.2], by nlinarith [ht'_Icc.1]⟩
    refine ⟨Real.sqrt (a t'), Real.sqrt (b t'), c t',
      Real.sqrt_pos.mpr ha_t', Real.sqrt_pos.mpr hb_t',
      by rw [Real.sq_sqrt ha_t'.le]; exact hmem_uIcc _ _,
      by rw [Real.sq_sqrt hb_t'.le]; exact hmem_uIcc _ _, hmem_uIcc _ _, ?_⟩
    have htaylor : taylorWithinEval f 1 (Set.uIcc (0 : ℝ) 1) 0 1 = f 0 + f₁ 0 := by
      rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, sub_zero, pow_zero, mul_one,
        iteratedDerivWithin_zero, Nat.factorial_one, pow_one, smul_eq_mul, one_mul]
      rw [huIcc_eq, hderiv1 0 ⟨le_rfl, zero_le_one⟩]
    have hderiv2 : iteratedDerivWithin 2 f (Set.uIcc (0 : ℝ) 1) t' = f₂ t' := by
      rw [huIcc_eq, iteratedDerivWithin_succ]
      have heq_nhds : iteratedDerivWithin 1 f (Set.Icc (0 : ℝ) 1) =ᶠ[𝓝 t'] f₁ := by
        filter_upwards [isOpen_Ioo.mem_nhds ht'_mem] with s hs
        exact hderiv1 s (Set.Ioo_subset_Icc_self hs)
      have hnhds : Set.Icc (0 : ℝ) 1 ∈ 𝓝 t' :=
        Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht'_mem) Set.Ioo_subset_Icc_self
      rw [derivWithin_of_mem_nhds hnhds, heq_nhds.deriv_eq]
      exact (hf₁_deriv t' (hIcc_sub_U ht'_Icc)).deriv
    rw [htaylor, hderiv2] at ht'_eq
    have hf1_eq : f 1 = w / (Real.sqrt u * Real.sqrt v) := by simp [f, a, b, c, Δu, Δv, Δw]
    have hf0_eq : f 0 = σxy / (σx * σy) := by
      simp [f, a, b, c, Real.sqrt_sq hσx.le, Real.sqrt_sq hσy.le]
    have hf₁0_eq : f₁ 0 =
        (σx * σy)⁻¹ * (w - σxy) - σxy / (2 * σx ^ 3 * σy) * (u - σx ^ 2) -
        σxy / (2 * σx * σy ^ 3) * (v - σy ^ 2) := by
      simp only [f₁, a, b, c, zero_mul, add_zero, Real.sqrt_sq hσx.le, Real.sqrt_sq hσy.le]
      dsimp only [Δu, Δv, Δw]; field_simp [hσx.ne', hσy.ne']
    rw [hf1_eq, hf0_eq, hf₁0_eq] at ht'_eq
    have hrem : f₂ t' * (1 - 0) ^ (1 + 1) / ((1 + 1 : ℕ).factorial : ℝ) =
        (-(2 * Real.sqrt (a t') ^ 3 * Real.sqrt (b t'))⁻¹ * (w - σxy) * (u - σx ^ 2) -
         (2 * Real.sqrt (a t') * Real.sqrt (b t') ^ 3)⁻¹ * (w - σxy) * (v - σy ^ 2) +
         c t' / (4 * Real.sqrt (a t') ^ 3 * Real.sqrt (b t') ^ 3) * (u - σx ^ 2) * (v - σy ^ 2) +
         3 * c t' / (8 * Real.sqrt (a t') ^ 5 * Real.sqrt (b t')) * (u - σx ^ 2) ^ 2 +
         3 * c t' / (8 * Real.sqrt (a t') * Real.sqrt (b t') ^ 5) * (v - σy ^ 2) ^ 2) := by
      dsimp only [f₂, Δu, Δv, Δw]
      have hfact : (((1 + 1 : ℕ).factorial : ℝ)) = 2 := by norm_num
      rw [hfact]; field_simp [(Real.sqrt_pos.mpr ha_t').ne', (Real.sqrt_pos.mpr hb_t').ne']; ring
    linarith

/-- Counterexample showing that the minus signs before the squared quadratic remainder terms in
\eqref{eq:remainder} cannot hold in general: for $\sigma_x = \sigma_y = 1$,
$\sigma_{xy} = w = 1/2$, $u = 4$, and $v = 1$, no intermediate values $\sigma_{x*} > 0$,
$\sigma_{y*} > 0$, $\sigma_{xy*} \in [1/2, 1/2]$ satisfy \eqref{eq:remainder} with minus signs. -/
theorem erratum_remainder_sign_counterexample :
    ¬ ∃ σxStar σyStar σxyStar : ℝ,
      0 < σxStar ∧ 0 < σyStar ∧
      σxStar ^ 2 ∈ Set.uIcc ((1 : ℝ) ^ 2) 4 ∧
      σyStar ^ 2 ∈ Set.uIcc ((1 : ℝ) ^ 2) 1 ∧
      σxyStar ∈ Set.uIcc ((1 : ℝ) / 2) ((1 : ℝ) / 2) ∧
      ((1 : ℝ) / 2) / (Real.sqrt 4 * Real.sqrt 1) - ((1 : ℝ) / 2) / (1 * 1) =
        ((1 : ℝ) * 1)⁻¹ * (1 / 2 - 1 / 2) - (1 / 2) / (2 * 1 ^ 3 * 1) * (4 - 1 ^ 2) -
        (1 / 2) / (2 * 1 * 1 ^ 3) * (1 - 1 ^ 2) +
        (-(2 * σxStar ^ 3 * σyStar)⁻¹ * (1 / 2 - 1 / 2) * (4 - 1 ^ 2) -
         (2 * σxStar * σyStar ^ 3)⁻¹ * (1 / 2 - 1 / 2) * (1 - 1 ^ 2) +
         σxyStar / (4 * σxStar ^ 3 * σyStar ^ 3) * (4 - 1 ^ 2) * (1 - 1 ^ 2) -
         3 * σxyStar / (8 * σxStar ^ 5 * σyStar) * (4 - 1 ^ 2) ^ 2 -
         3 * σxyStar / (8 * σxStar * σyStar ^ 5) * (1 - 1 ^ 2) ^ 2) := by
  rintro ⟨sx, sy, sxy, hsx, hsy, _, _, hsxy, heq⟩
  rw [Set.uIcc_self, Set.mem_singleton_iff] at hsxy
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4, Real.sqrt_one, hsxy] at heq
  have hpos : 0 < 3 * ((1 : ℝ) / 2) / (8 * sx ^ 5 * sy) * (4 - 1 ^ 2) ^ 2 := by positivity
  linarith

private noncomputable def sigmaSqOn {Ω 𝒵 : Type*} (s : Finset ℕ) (X : ℕ → Ω → ℝ)
    (Z : ℕ → Ω → 𝒵) (mxHat : Ω → 𝒵 → ℝ) (ω : Ω) : ℝ :=
  (s.card : ℝ)⁻¹ * ∑ i ∈ s, (X i ω - mxHat ω (Z i ω)) ^ 2

private noncomputable def sigmaXYOn {Ω 𝒵 : Type*} (s : Finset ℕ) (X Y : ℕ → Ω → ℝ)
    (Z : ℕ → Ω → 𝒵) (mxHat myHat : Ω → 𝒵 → ℝ) (ω : Ω) : ℝ :=
  (s.card : ℝ)⁻¹ * ∑ i ∈ s, (X i ω - mxHat ω (Z i ω)) * (Y i ω - myHat ω (Z i ω))

private noncomputable def rhoOn {Ω 𝒵 : Type*} (s : Finset ℕ) (X Y : ℕ → Ω → ℝ)
    (Z : ℕ → Ω → 𝒵) (mxHat myHat : Ω → 𝒵 → ℝ) (ω : Ω) : ℝ :=
  sigmaXYOn s X Y Z mxHat myHat ω /
    (Real.sqrt (sigmaSqOn s X Z mxHat ω) * Real.sqrt (sigmaSqOn s Y Z myHat ω))

private lemma sigmaSqOn_sub_eq {Ω 𝒵 : Type*} (s : Finset ℕ) (X : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵)
    (mx : 𝒵 → ℝ) (mxHat : Ω → 𝒵 → ℝ) (σx : ℝ) (ω : Ω) :
    sigmaSqOn s X Z mxHat ω - σx ^ 2 =
      ((s.card : ℝ)⁻¹ * ∑ i ∈ s, (X i ω - mx (Z i ω)) ^ 2 - σx ^ 2) +
      (s.card : ℝ)⁻¹ * ∑ i ∈ s, (mx (Z i ω) - mxHat ω (Z i ω)) ^ 2 +
      2 * ((s.card : ℝ)⁻¹ * ∑ i ∈ s, (mx (Z i ω) - mxHat ω (Z i ω)) * (X i ω - mx (Z i ω))) := by
  simp only [sigmaSqOn]
  have hsum :
      ∑ i ∈ s, (X i ω - mxHat ω (Z i ω)) ^ 2 =
        ∑ i ∈ s, (X i ω - mx (Z i ω)) ^ 2 +
        ∑ i ∈ s, (mx (Z i ω) - mxHat ω (Z i ω)) ^ 2 +
        2 * ∑ i ∈ s, (mx (Z i ω) - mxHat ω (Z i ω)) * (X i ω - mx (Z i ω)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]; ring

private lemma sigmaXYOn_sub_eq {Ω 𝒵 : Type*} (s : Finset ℕ) (X Y : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵)
    (mx my : 𝒵 → ℝ) (mxHat myHat : Ω → 𝒵 → ℝ) (σxy : ℝ) (ω : Ω) :
    sigmaXYOn s X Y Z mxHat myHat ω - σxy =
      ((s.card : ℝ)⁻¹ * ∑ i ∈ s, (X i ω - mx (Z i ω)) * (Y i ω - my (Z i ω)) - σxy) +
      (s.card : ℝ)⁻¹ * ∑ i ∈ s, (mx (Z i ω) - mxHat ω (Z i ω)) * (my (Z i ω) - myHat ω (Z i ω)) +
      (s.card : ℝ)⁻¹ * ∑ i ∈ s, (mx (Z i ω) - mxHat ω (Z i ω)) * (Y i ω - my (Z i ω)) +
      (s.card : ℝ)⁻¹ * ∑ i ∈ s, (my (Z i ω) - myHat ω (Z i ω)) * (X i ω - mx (Z i ω)) := by
  simp only [sigmaXYOn]
  have hsum :
      ∑ i ∈ s, (X i ω - mxHat ω (Z i ω)) * (Y i ω - myHat ω (Z i ω)) =
        ∑ i ∈ s, (X i ω - mx (Z i ω)) * (Y i ω - my (Z i ω)) +
        ∑ i ∈ s, (mx (Z i ω) - mxHat ω (Z i ω)) * (my (Z i ω) - myHat ω (Z i ω)) +
        ∑ i ∈ s, (mx (Z i ω) - mxHat ω (Z i ω)) * (Y i ω - my (Z i ω)) +
        ∑ i ∈ s, (my (Z i ω) - myHat ω (Z i ω)) * (X i ω - mx (Z i ω)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]; ring

/-- Exact decomposition \eqref{eq:sigmax2-decomp} of $\hat\sigma_{x2}^2 - \sigma_x^2$. -/
theorem sigmaHatX2Sq_sub_eq {Ω 𝒵 : Type*} (n1 n2 : ℕ) (X : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵)
    (mx : 𝒵 → ℝ) (mxHat1 : Ω → 𝒵 → ℝ) (σx : ℝ) (ω : Ω) :
    sigmaHatX2Sq n1 n2 X Z mxHat1 ω - σx ^ 2 =
      ((n2 : ℝ)⁻¹ * ∑ i ∈ Finset.Ico n1 (n1 + n2), (X i ω - mx (Z i ω)) ^ 2 - σx ^ 2) +
      (n2 : ℝ)⁻¹ * ∑ i ∈ Finset.Ico n1 (n1 + n2), (mx (Z i ω) - mxHat1 ω (Z i ω)) ^ 2 +
      2 * ((n2 : ℝ)⁻¹ * ∑ i ∈ Finset.Ico n1 (n1 + n2),
        (mx (Z i ω) - mxHat1 ω (Z i ω)) * (X i ω - mx (Z i ω))) := by
  simpa [sigmaHatX2Sq, sigmaSqOn, residX1] using
    sigmaSqOn_sub_eq (Finset.Ico n1 (n1 + n2)) X Z mx mxHat1 σx ω

/-- Exact decomposition of $\hat\sigma_{y2}^2 - \sigma_y^2$ analogous to
\eqref{eq:sigmax2-decomp}. -/
theorem sigmaHatY2Sq_sub_eq {Ω 𝒵 : Type*} (n1 n2 : ℕ) (Y : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵)
    (my : 𝒵 → ℝ) (myHat1 : Ω → 𝒵 → ℝ) (σy : ℝ) (ω : Ω) :
    sigmaHatY2Sq n1 n2 Y Z myHat1 ω - σy ^ 2 =
      ((n2 : ℝ)⁻¹ * ∑ i ∈ Finset.Ico n1 (n1 + n2), (Y i ω - my (Z i ω)) ^ 2 - σy ^ 2) +
      (n2 : ℝ)⁻¹ * ∑ i ∈ Finset.Ico n1 (n1 + n2), (my (Z i ω) - myHat1 ω (Z i ω)) ^ 2 +
      2 * ((n2 : ℝ)⁻¹ * ∑ i ∈ Finset.Ico n1 (n1 + n2),
        (my (Z i ω) - myHat1 ω (Z i ω)) * (Y i ω - my (Z i ω))) := by
  simpa [sigmaHatY2Sq, sigmaSqOn, residY1] using
    sigmaSqOn_sub_eq (Finset.Ico n1 (n1 + n2)) Y Z my myHat1 σy ω

/-- Exact decomposition \eqref{eq:sigmaxy-decomp} of $\hat\sigma_{xy2} - \sigma_{xy}$. -/
theorem sigmaHatXY2_sub_eq {Ω 𝒵 : Type*} (n1 n2 : ℕ) (X Y : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵)
    (mx my : 𝒵 → ℝ) (mxHat1 myHat1 : Ω → 𝒵 → ℝ) (σxy : ℝ) (ω : Ω) :
    sigmaHatXY2 n1 n2 X Y Z mxHat1 myHat1 ω - σxy =
      ((n2 : ℝ)⁻¹ * ∑ i ∈ Finset.Ico n1 (n1 + n2),
        (X i ω - mx (Z i ω)) * (Y i ω - my (Z i ω)) - σxy) +
      (n2 : ℝ)⁻¹ * ∑ i ∈ Finset.Ico n1 (n1 + n2),
        (mx (Z i ω) - mxHat1 ω (Z i ω)) * (my (Z i ω) - myHat1 ω (Z i ω)) +
      (n2 : ℝ)⁻¹ * ∑ i ∈ Finset.Ico n1 (n1 + n2),
        (mx (Z i ω) - mxHat1 ω (Z i ω)) * (Y i ω - my (Z i ω)) +
      (n2 : ℝ)⁻¹ * ∑ i ∈ Finset.Ico n1 (n1 + n2),
        (my (Z i ω) - myHat1 ω (Z i ω)) * (X i ω - mx (Z i ω)) := by
  simpa [sigmaHatXY2, sigmaXYOn, residX1, residY1] using
    sigmaXYOn_sub_eq (Finset.Ico n1 (n1 + n2)) X Y Z mx my mxHat1 myHat1 σxy ω

/-- Pointwise algebraic identity relating the first-order Taylor terms to the efficient influence
function $\phi_{\mathrm{eff}}$ (equations \eqref{eq:rho2-decomp}--\eqref{eq:rho2-if}). -/
theorem linear_part_eq_efficientInfluence {σx σy : ℝ} (hσx : σx ≠ 0) (hσy : σy ≠ 0)
    (ρ ex ey : ℝ) :
    (σx * σy)⁻¹ * (ex * ey - ρ * σx * σy) -
      (ρ * σx * σy) / (2 * σx ^ 3 * σy) * (ex ^ 2 - σx ^ 2) -
      (ρ * σx * σy) / (2 * σx * σy ^ 3) * (ey ^ 2 - σy ^ 2) =
      -(2 : ℝ)⁻¹ * (ρ * (ex / σx) ^ 2 - 2 * (ex / σx) * (ey / σy) + ρ * (ey / σy) ^ 2) := by
  field_simp [hσx, hσy]
  ring

end TaylorAndAlgebra


private lemma taylor_rem_abs_le {sx sy sxy du dv dw : ℝ} (hsx : 0 < sx) (hsy : 0 < sy) :
    |-(2 * sx ^ 3 * sy)⁻¹ * dw * du - (2 * sx * sy ^ 3)⁻¹ * dw * dv +
      sxy / (4 * sx ^ 3 * sy ^ 3) * du * dv +
      3 * sxy / (8 * sx ^ 5 * sy) * du ^ 2 +
      3 * sxy / (8 * sx * sy ^ 5) * dv ^ 2| ≤
      (2 * sx ^ 3 * sy)⁻¹ * (|dw| * |du|) +
      (2 * sx * sy ^ 3)⁻¹ * (|dw| * |dv|) +
      (|sxy| / (4 * sx ^ 3 * sy ^ 3)) * (|du| * |dv|) +
      (3 * |sxy| / (8 * sx ^ 5 * sy)) * du ^ 2 +
      (3 * |sxy| / (8 * sx * sy ^ 5)) * dv ^ 2 := by
  have hd31 : 0 < 4 * sx ^ 3 * sy ^ 3 := by positivity
  have hd51 : 0 < 8 * sx ^ 5 * sy := by positivity
  have hd15 : 0 < 8 * sx * sy ^ 5 := by positivity
  have t1 : |-(2 * sx ^ 3 * sy)⁻¹ * dw * du| = (2 * sx ^ 3 * sy)⁻¹ * (|dw| * |du|) := by
    rw [neg_mul, neg_mul, abs_neg, abs_mul, abs_mul, abs_of_pos (by positivity), mul_assoc]
  have t2 : |(2 * sx * sy ^ 3)⁻¹ * dw * dv| = (2 * sx * sy ^ 3)⁻¹ * (|dw| * |dv|) := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity), mul_assoc]
  have t3 : |sxy / (4 * sx ^ 3 * sy ^ 3) * du * dv| =
      (|sxy| / (4 * sx ^ 3 * sy ^ 3)) * (|du| * |dv|) := by
    rw [abs_mul, abs_mul, abs_div, abs_of_pos hd31, mul_assoc]
  have t4 : |3 * sxy / (8 * sx ^ 5 * sy) * du ^ 2| =
      (3 * |sxy| / (8 * sx ^ 5 * sy)) * du ^ 2 := by
    rw [abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_pos hd51, abs_of_nonneg (sq_nonneg du)]
  have t5 : |3 * sxy / (8 * sx * sy ^ 5) * dv ^ 2| =
      (3 * |sxy| / (8 * sx * sy ^ 5)) * dv ^ 2 := by
    rw [abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_pos hd15, abs_of_nonneg (sq_nonneg dv)]
  have h12 : |-(2 * sx ^ 3 * sy)⁻¹ * dw * du - (2 * sx * sy ^ 3)⁻¹ * dw * dv| ≤
      (2 * sx ^ 3 * sy)⁻¹ * (|dw| * |du|) + (2 * sx * sy ^ 3)⁻¹ * (|dw| * |dv|) := by
    rw [← t1, ← t2]; exact abs_sub _ _
  have h123 : |-(2 * sx ^ 3 * sy)⁻¹ * dw * du - (2 * sx * sy ^ 3)⁻¹ * dw * dv +
      sxy / (4 * sx ^ 3 * sy ^ 3) * du * dv| ≤
      (2 * sx ^ 3 * sy)⁻¹ * (|dw| * |du|) + (2 * sx * sy ^ 3)⁻¹ * (|dw| * |dv|) +
      (|sxy| / (4 * sx ^ 3 * sy ^ 3)) * (|du| * |dv|) := by
    calc _ ≤ |-(2 * sx ^ 3 * sy)⁻¹ * dw * du - (2 * sx * sy ^ 3)⁻¹ * dw * dv| +
            |sxy / (4 * sx ^ 3 * sy ^ 3) * du * dv| := abs_add_le _ _
      _ ≤ _ := by rw [t3]; exact add_le_add_left h12 _
  have h1234 : |-(2 * sx ^ 3 * sy)⁻¹ * dw * du - (2 * sx * sy ^ 3)⁻¹ * dw * dv +
      sxy / (4 * sx ^ 3 * sy ^ 3) * du * dv +
      3 * sxy / (8 * sx ^ 5 * sy) * du ^ 2| ≤
      (2 * sx ^ 3 * sy)⁻¹ * (|dw| * |du|) + (2 * sx * sy ^ 3)⁻¹ * (|dw| * |dv|) +
      (|sxy| / (4 * sx ^ 3 * sy ^ 3)) * (|du| * |dv|) +
      (3 * |sxy| / (8 * sx ^ 5 * sy)) * du ^ 2 := by
    calc _ ≤ |-(2 * sx ^ 3 * sy)⁻¹ * dw * du - (2 * sx * sy ^ 3)⁻¹ * dw * dv +
            sxy / (4 * sx ^ 3 * sy ^ 3) * du * dv| +
            |3 * sxy / (8 * sx ^ 5 * sy) * du ^ 2| := abs_add_le _ _
      _ ≤ _ := by rw [t4]; exact add_le_add_left h123 _
  calc _ ≤ |-(2 * sx ^ 3 * sy)⁻¹ * dw * du - (2 * sx * sy ^ 3)⁻¹ * dw * dv +
          sxy / (4 * sx ^ 3 * sy ^ 3) * du * dv +
          3 * sxy / (8 * sx ^ 5 * sy) * du ^ 2| +
          |3 * sxy / (8 * sx * sy ^ 5) * dv ^ 2| := abs_add_le _ _
    _ ≤ _ := by rw [t5]; exact add_le_add_left h1234 _

private lemma abs_mul_le_sum_sq (a b c : ℝ) : |a| * |b| ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  have h1 : 2 * (|a| * |b|) ≤ a ^ 2 + b ^ 2 := by
    nlinarith [sq_abs a, sq_abs b, sq_nonneg (|a| - |b|)]
  have h2 : 0 ≤ |a| * |b| := by positivity
  have h3 : 0 ≤ c ^ 2 := sq_nonneg c
  linarith

theorem taylor_quad_bound {σx σy σxy u v w : ℝ} (hσx : 0 < σx) (hσy : 0 < σy)
    (hu : |u - σx ^ 2| ≤ σx ^ 2 / 2) (hv : |v - σy ^ 2| ≤ σy ^ 2 / 2) (hw : |w - σxy| ≤ 1) :
    |(w / (Real.sqrt u * Real.sqrt v) - σxy / (σx * σy)) -
      ((σx * σy)⁻¹ * (w - σxy) - σxy / (2 * σx ^ 3 * σy) * (u - σx ^ 2) -
        σxy / (2 * σx * σy ^ 3) * (v - σy ^ 2))| ≤
      (4 / (σx ^ 3 * σy) + 4 / (σx * σy ^ 3) +
        4 * (|σxy| + 1) / (σx ^ 3 * σy ^ 3) +
        6 * (|σxy| + 1) / (σx ^ 5 * σy) +
        6 * (|σxy| + 1) / (σx * σy ^ 5)) *
      ((u - σx ^ 2) ^ 2 + (v - σy ^ 2) ^ 2 + (w - σxy) ^ 2) := by
  have hu_lb : σx ^ 2 / 2 ≤ u := by linarith [(abs_le.mp hu).1]
  have hv_lb : σy ^ 2 / 2 ≤ v := by linarith [(abs_le.mp hv).1]
  have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_lb
  have hv_pos : 0 < v := lt_of_lt_of_le (by positivity) hv_lb
  obtain ⟨sx, sy, sxy, hsx, hsy, hsx_mem, hsy_mem, hsxy_mem, hdecomp⟩ :=
    rho2_taylor_decomp hσx hσy hu_pos hv_pos w σxy
  have hsx_sq_lb : σx ^ 2 / 2 ≤ sx ^ 2 :=
    (le_min (by linarith [sq_pos_of_pos hσx]) hu_lb).trans hsx_mem.1
  have hsy_sq_lb : σy ^ 2 / 2 ≤ sy ^ 2 :=
    (le_min (by linarith [sq_pos_of_pos hσy]) hv_lb).trans hsy_mem.1
  have hs2_pos : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hsx_lb : σx / Real.sqrt 2 ≤ sx := by
    have hsq : (σx / Real.sqrt 2) ^ 2 ≤ sx ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; exact hsx_sq_lb
    exact (abs_le_of_sq_le_sq' hsq hsx.le).2
  have hsy_lb : σy / Real.sqrt 2 ≤ sy := by
    have hsq : (σy / Real.sqrt 2) ^ 2 ≤ sy ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; exact hsy_sq_lb
    exact (abs_le_of_sq_le_sq' hsq hsy.le).2
  have hsxy_ub : |sxy| ≤ |σxy| + 1 := by
    rcases le_total σxy w with hle | hle
    · rw [Set.uIcc_of_le hle] at hsxy_mem
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le σxy, hsxy_mem.1],
        by linarith [le_abs_self σxy, (abs_le.mp hw).2, hsxy_mem.2]⟩
    · rw [Set.uIcc_of_ge hle] at hsxy_mem
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le σxy, (abs_le.mp hw).1, hsxy_mem.1],
        by linarith [le_abs_self σxy, hsxy_mem.2]⟩
  have hpow4_2 : (Real.sqrt 2) ^ 4 = 4 := by
    calc (Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 := by ring
      _ = 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
      _ = 4 := by norm_num
  have hpow6_2 : (Real.sqrt 2) ^ 6 = 8 := by
    calc (Real.sqrt 2) ^ 6 = ((Real.sqrt 2) ^ 2) ^ 3 := by ring
      _ = 2 ^ 3 := by rw [Real.sq_sqrt (by norm_num)]
      _ = 8 := by norm_num
  have hc1 : (2 * sx ^ 3 * sy)⁻¹ ≤ 4 / (σx ^ 3 * σy) := by
    have hprod : (σx / Real.sqrt 2) ^ 3 * (σy / Real.sqrt 2) ≤ sx ^ 3 * sy :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hsx_lb 3) hsy_lb (by positivity) (by positivity)
    have hlhs : 2 * ((σx / Real.sqrt 2) ^ 3 * (σy / Real.sqrt 2)) = σx ^ 3 * σy / 2 := by
      rw [div_pow]
      have h4 : (Real.sqrt 2) ^ 3 * Real.sqrt 2 = 4 := by
        calc (Real.sqrt 2) ^ 3 * Real.sqrt 2 = (Real.sqrt 2) ^ 4 := by ring
          _ = 4 := hpow4_2
      field_simp [hs2_pos.ne']; linarith
    calc (2 * sx ^ 3 * sy)⁻¹ ≤ (σx ^ 3 * σy / 2)⁻¹ := inv_anti₀ (by positivity) (by linarith)
      _ = 2 / (σx ^ 3 * σy) := by field_simp [hσx.ne', hσy.ne']
      _ ≤ 4 / (σx ^ 3 * σy) := by gcongr; norm_num
  have hc2 : (2 * sx * sy ^ 3)⁻¹ ≤ 4 / (σx * σy ^ 3) := by
    have hprod : (σx / Real.sqrt 2) * (σy / Real.sqrt 2) ^ 3 ≤ sx * sy ^ 3 :=
      mul_le_mul hsx_lb (pow_le_pow_left₀ (by positivity) hsy_lb 3) (by positivity) (by positivity)
    have hlhs : 2 * ((σx / Real.sqrt 2) * (σy / Real.sqrt 2) ^ 3) = σx * σy ^ 3 / 2 := by
      rw [div_pow]
      have h4 : Real.sqrt 2 * (Real.sqrt 2) ^ 3 = 4 := by
        calc Real.sqrt 2 * (Real.sqrt 2) ^ 3 = (Real.sqrt 2) ^ 4 := by ring
          _ = 4 := hpow4_2
      field_simp [hs2_pos.ne']; linarith
    calc (2 * sx * sy ^ 3)⁻¹ ≤ (σx * σy ^ 3 / 2)⁻¹ := inv_anti₀ (by positivity) (by linarith)
      _ = 2 / (σx * σy ^ 3) := by field_simp [hσx.ne', hσy.ne']
      _ ≤ 4 / (σx * σy ^ 3) := by gcongr; norm_num
  have hc3 : |sxy| / (4 * sx ^ 3 * sy ^ 3) ≤ 4 * (|σxy| + 1) / (σx ^ 3 * σy ^ 3) := by
    have hprod : (σx / Real.sqrt 2) ^ 3 * (σy / Real.sqrt 2) ^ 3 ≤ sx ^ 3 * sy ^ 3 :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hsx_lb 3)
        (pow_le_pow_left₀ (by positivity) hsy_lb 3) (by positivity) (by positivity)
    have hlhs : 4 * ((σx / Real.sqrt 2) ^ 3 * (σy / Real.sqrt 2) ^ 3) = σx ^ 3 * σy ^ 3 / 2 := by
      rw [div_pow, div_pow]
      have h8 : (Real.sqrt 2) ^ 3 * (Real.sqrt 2) ^ 3 = 8 := by
        calc (Real.sqrt 2) ^ 3 * (Real.sqrt 2) ^ 3 = (Real.sqrt 2) ^ 6 := by ring
          _ = 8 := hpow6_2
      field_simp [hs2_pos.ne']; linarith
    calc |sxy| / (4 * sx ^ 3 * sy ^ 3)
        ≤ (|σxy| + 1) / (σx ^ 3 * σy ^ 3 / 2) :=
          div_le_div₀ (by positivity) hsxy_ub (by positivity) (by linarith)
      _ = 2 * (|σxy| + 1) / (σx ^ 3 * σy ^ 3) := by field_simp [hσx.ne', hσy.ne']
      _ ≤ 4 * (|σxy| + 1) / (σx ^ 3 * σy ^ 3) := by gcongr; norm_num
  have hc4 : 3 * |sxy| / (8 * sx ^ 5 * sy) ≤ 6 * (|σxy| + 1) / (σx ^ 5 * σy) := by
    have hprod : (σx / Real.sqrt 2) ^ 5 * (σy / Real.sqrt 2) ≤ sx ^ 5 * sy :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hsx_lb 5) hsy_lb (by positivity) (by positivity)
    have hlhs : 8 * ((σx / Real.sqrt 2) ^ 5 * (σy / Real.sqrt 2)) = σx ^ 5 * σy := by
      rw [div_pow]
      have h8 : (Real.sqrt 2) ^ 5 * Real.sqrt 2 = 8 := by
        calc (Real.sqrt 2) ^ 5 * Real.sqrt 2 = (Real.sqrt 2) ^ 6 := by ring
          _ = 8 := hpow6_2
      field_simp [hs2_pos.ne']; linarith
    calc 3 * |sxy| / (8 * sx ^ 5 * sy)
        ≤ 3 * (|σxy| + 1) / (σx ^ 5 * σy) :=
          div_le_div₀ (by positivity) (by linarith) (by positivity) (by linarith)
      _ ≤ 6 * (|σxy| + 1) / (σx ^ 5 * σy) := by gcongr; norm_num
  have hc5 : 3 * |sxy| / (8 * sx * sy ^ 5) ≤ 6 * (|σxy| + 1) / (σx * σy ^ 5) := by
    have hprod : (σx / Real.sqrt 2) * (σy / Real.sqrt 2) ^ 5 ≤ sx * sy ^ 5 :=
      mul_le_mul hsx_lb (pow_le_pow_left₀ (by positivity) hsy_lb 5) (by positivity) (by positivity)
    have hlhs : 8 * ((σx / Real.sqrt 2) * (σy / Real.sqrt 2) ^ 5) = σx * σy ^ 5 := by
      rw [div_pow]
      have h8 : Real.sqrt 2 * (Real.sqrt 2) ^ 5 = 8 := by
        calc Real.sqrt 2 * (Real.sqrt 2) ^ 5 = (Real.sqrt 2) ^ 6 := by ring
          _ = 8 := hpow6_2
      field_simp [hs2_pos.ne']; linarith
    calc 3 * |sxy| / (8 * sx * sy ^ 5)
        ≤ 3 * (|σxy| + 1) / (σx * σy ^ 5) :=
          div_le_div₀ (by positivity) (by linarith) (by positivity) (by linarith)
      _ ≤ 6 * (|σxy| + 1) / (σx * σy ^ 5) := by gcongr; norm_num
  have hdiff : (w / (Real.sqrt u * Real.sqrt v) - σxy / (σx * σy)) -
      ((σx * σy)⁻¹ * (w - σxy) - σxy / (2 * σx ^ 3 * σy) * (u - σx ^ 2) -
        σxy / (2 * σx * σy ^ 3) * (v - σy ^ 2)) =
      (-(2 * sx ^ 3 * sy)⁻¹ * (w - σxy) * (u - σx ^ 2) -
       (2 * sx * sy ^ 3)⁻¹ * (w - σxy) * (v - σy ^ 2) +
       sxy / (4 * sx ^ 3 * sy ^ 3) * (u - σx ^ 2) * (v - σy ^ 2) +
       3 * sxy / (8 * sx ^ 5 * sy) * (u - σx ^ 2) ^ 2 +
       3 * sxy / (8 * sx * sy ^ 5) * (v - σy ^ 2) ^ 2) := by
    linarith [hdecomp]
  rw [hdiff]
  have habs := taylor_rem_abs_le (sxy := sxy) (du := u - σx ^ 2) (dv := v - σy ^ 2)
    (dw := w - σxy) hsx hsy
  have h1 : (2 * sx ^ 3 * sy)⁻¹ * (|w - σxy| * |u - σx ^ 2|) ≤
      (4 / (σx ^ 3 * σy)) * ((u - σx ^ 2) ^ 2 + (v - σy ^ 2) ^ 2 + (w - σxy) ^ 2) :=
    mul_le_mul hc1 ((abs_mul_le_sum_sq (w - σxy) (u - σx ^ 2) (v - σy ^ 2)).trans_eq (by ring))
      (by positivity) (by positivity)
  have h2 : (2 * sx * sy ^ 3)⁻¹ * (|w - σxy| * |v - σy ^ 2|) ≤
      (4 / (σx * σy ^ 3)) * ((u - σx ^ 2) ^ 2 + (v - σy ^ 2) ^ 2 + (w - σxy) ^ 2) :=
    mul_le_mul hc2 ((abs_mul_le_sum_sq (w - σxy) (v - σy ^ 2) (u - σx ^ 2)).trans_eq (by ring))
      (by positivity) (by positivity)
  have h3 : (|sxy| / (4 * sx ^ 3 * sy ^ 3)) * (|u - σx ^ 2| * |v - σy ^ 2|) ≤
      (4 * (|σxy| + 1) / (σx ^ 3 * σy ^ 3)) *
        ((u - σx ^ 2) ^ 2 + (v - σy ^ 2) ^ 2 + (w - σxy) ^ 2) :=
    mul_le_mul hc3 (abs_mul_le_sum_sq (u - σx ^ 2) (v - σy ^ 2) (w - σxy))
      (by positivity) (by positivity)
  have h4 : (3 * |sxy| / (8 * sx ^ 5 * sy)) * (u - σx ^ 2) ^ 2 ≤
      (6 * (|σxy| + 1) / (σx ^ 5 * σy)) *
        ((u - σx ^ 2) ^ 2 + (v - σy ^ 2) ^ 2 + (w - σxy) ^ 2) :=
    mul_le_mul hc4 (by have := sq_nonneg (v - σy ^ 2); have := sq_nonneg (w - σxy); linarith)
      (sq_nonneg _) (by positivity)
  have h5 : (3 * |sxy| / (8 * sx * sy ^ 5)) * (v - σy ^ 2) ^ 2 ≤
      (6 * (|σxy| + 1) / (σx * σy ^ 5)) *
        ((u - σx ^ 2) ^ 2 + (v - σy ^ 2) ^ 2 + (w - σxy) ^ 2) :=
    mul_le_mul hc5 (by have := sq_nonneg (u - σx ^ 2); have := sq_nonneg (w - σxy); linarith)
      (sq_nonneg _) (by positivity)
  calc |-(2 * sx ^ 3 * sy)⁻¹ * (w - σxy) * (u - σx ^ 2) -
          (2 * sx * sy ^ 3)⁻¹ * (w - σxy) * (v - σy ^ 2) +
          sxy / (4 * sx ^ 3 * sy ^ 3) * (u - σx ^ 2) * (v - σy ^ 2) +
          3 * sxy / (8 * sx ^ 5 * sy) * (u - σx ^ 2) ^ 2 +
          3 * sxy / (8 * sx * sy ^ 5) * (v - σy ^ 2) ^ 2|
      ≤ (2 * sx ^ 3 * sy)⁻¹ * (|w - σxy| * |u - σx ^ 2|) +
        (2 * sx * sy ^ 3)⁻¹ * (|w - σxy| * |v - σy ^ 2|) +
        (|sxy| / (4 * sx ^ 3 * sy ^ 3)) * (|u - σx ^ 2| * |v - σy ^ 2|) +
        (3 * |sxy| / (8 * sx ^ 5 * sy)) * (u - σx ^ 2) ^ 2 +
        (3 * |sxy| / (8 * sx * sy ^ 5)) * (v - σy ^ 2) ^ 2 := habs
    _ ≤ (4 / (σx ^ 3 * σy)) * ((u - σx ^ 2) ^ 2 + (v - σy ^ 2) ^ 2 + (w - σxy) ^ 2) +
        (4 / (σx * σy ^ 3)) * ((u - σx ^ 2) ^ 2 + (v - σy ^ 2) ^ 2 + (w - σxy) ^ 2) +
        (4 * (|σxy| + 1) / (σx ^ 3 * σy ^ 3)) *
          ((u - σx ^ 2) ^ 2 + (v - σy ^ 2) ^ 2 + (w - σxy) ^ 2) +
        (6 * (|σxy| + 1) / (σx ^ 5 * σy)) *
          ((u - σx ^ 2) ^ 2 + (v - σy ^ 2) ^ 2 + (w - σxy) ^ 2) +
        (6 * (|σxy| + 1) / (σx * σy ^ 5)) *
          ((u - σx ^ 2) ^ 2 + (v - σy ^ 2) ^ 2 + (w - σxy) ^ 2) := by linarith
    _ = _ := by ring

end Papers.arxiv_2606_01011
