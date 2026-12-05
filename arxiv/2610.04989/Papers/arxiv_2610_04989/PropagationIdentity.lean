module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Richardson, "When Is a Graph a
   Covariance? Bayesian Residual Propagation under Covariance Uncertainty", arXiv:2610.04989,
   https://arxiv.org/abs/2610.04989. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04989.QuadraticGain

import Mathlib.Probability.Independence.Integration

/-!
# The Residual Propagation Identity

This module formalizes the probabilistic $L^2$ residual propagation risk identity, optimal linear
residual update, quadratic excess-error decomposition, uncentred second-moment and affine
recalibration remarks, single-reveal scalar corollaries, and cross-covariance sign harm from
Section 2 and Supplement Section S1.1 of Robert Richardson, *When Is a Graph a Covariance? Bayesian
Residual Propagation under Covariance Uncertainty* (`arXiv:2610.04989v1`), building on
`Papers.«arxiv-2610.04989».QuadraticGain`.

For centred square-integrable residuals $r(\omega) \in \mathbb{R}^V$ with covariance
$\Sigma^\star = \mathrm{Cov}(r)$ and noisy observed residuals $z_S = r_S + \varepsilon$ on a fixed
subset $S \subseteq V$ ($U = S^{\mathrm{c}}$, independent zero-mean noise $\varepsilon$ of
covariance $\sigma^2 I$), the expected Euclidean squared-error reduction
$\Delta(C; S) = \mathbb{E}[\|r_U\|_2^2] - \mathbb{E}[\|r_U - C z_S\|_2^2]$ equals
$2\,\mathrm{tr}(C \Sigma^\star_{SU}) - \mathrm{tr}(C V_S C^\top)$ ($V_S = \Sigma^\star_{SS} +
\sigma^2 I$), uniquely maximised when $V_S \succ 0$ at $C^\star = \Sigma^\star_{US} V_S^{-1}$ with
regret $\mathrm{tr}((C - C^\star) V_S (C - C^\star)^\top) = \|(C - C^\star) V_S^{1/2}\|_F^2$.

## Main declarations

* `linearPropGain` (`_def`, `_zero`): expected $L^2$ squared-error reduction $\Delta(C; S)$.
* `integral_obsResidual_eq_zero`, `memLp_obsResidual`, `integral_obsResidual_mul_obsResidual`,
  `integral_obsResidual_mul_residual`: first and second moments of $z_S = r_S + \varepsilon$.
* `linearPropGain_eq_quadraticPropGain_secondMoment`, `expectedSqError_affine_sub_eq`,
  `expectedSqError_affine_lt_of_mean_ne_zero`: uncentred identity and affine bias-shift strict gain.
* `linearPropGain_eq_quadraticPropGain`, `linearPropGain_le_opt`, `linearPropGain_eq_opt_iff`,
  `linearPropGain_opt_sub_eq_trace`, `linearPropGain_opt_sub_eq_frobenius_norm_sq`: multiple-reveal
  propagation identity, optimality of $C^\star$, and quadratic excess-error decompositions.
* `singleRevealPropGain` (`_def`, `_zero`), `linearPropGain_singleton`,
  `linearPropGain_singleton_of_compl_eq_singleton`, `singleRevealPropGain_eq`,
  `singleRevealPropGain_eq_quadraticSingleRevealGain`, `singleRevealPropGain_le_opt`,
  `singleRevealPropGain_eq_opt_iff`, `singleRevealPropGain_opt_sub_eq`,
  `singleRevealPropGain_eq_of_cov_eq_zero`, `singleRevealPropGain_lt_zero_of_cov_eq_zero`,
  `singleRevealPropGain_lt_zero_of_cov_neg`: single-reveal scalar corollaries and sign harm.
* `exists_anticorrelated_two_node_propagation_witness`: intended-domain non-vacuity witness.

## Source correspondence

* Section 2 uncentred remark (lines 83–85) and Supplement S1.1 (lines 968–974):
  `linearPropGain_eq_quadraticPropGain_secondMoment`, `expectedSqError_affine_sub_eq`,
  `expectedSqError_affine_lt_of_mean_ne_zero`.
* `\label{thm:delta}`, `\label{eq:delta}`, `\label{eq:quad}` (Section 2, lines 87–123; Supplement
  S1.1, lines 918–966): `linearPropGain`, observed-residual moment lemmas,
  `linearPropGain_eq_quadraticPropGain`, `linearPropGain_le_opt`, `linearPropGain_eq_opt_iff`,
  `linearPropGain_opt_sub_eq_trace`, `linearPropGain_opt_sub_eq_frobenius_norm_sq`.
* `\label{cor:scalar}` (Section 2, lines 134–147; Supplement S1.1, lines 976–981):
  `singleRevealPropGain`, singleton bridges, `singleRevealPropGain_eq`,
  `singleRevealPropGain_eq_quadraticSingleRevealGain`, `singleRevealPropGain_le_opt`,
  `singleRevealPropGain_eq_opt_iff`, `singleRevealPropGain_opt_sub_eq`.
* `\label{cor:hurt}` and negative cross-covariance remark (Section 2, lines 149–163):
  `singleRevealPropGain_eq_of_cov_eq_zero`, `singleRevealPropGain_lt_zero_of_cov_eq_zero`,
  `singleRevealPropGain_lt_zero_of_cov_neg`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_04989

open MeasureTheory Matrix ProbabilityTheory
open scoped Matrix MatrixOrder

/-! ### 1. Linear Propagation Gain Functional -/

section Definition

/-- Reduction in total expected Euclidean squared prediction error on $U = S^{\mathrm{c}}$ from the
linear propagation update $\hat r_U = C z_S$:
$$\Delta(C; S) = \mathbb{E}[\|r_U\|_2^2] - \mathbb{E}[\|r_U - C z_S\|_2^2].$$ -/
def linearPropGain {Ω V : Type*} {mΩ : MeasurableSpace Ω} [Fintype V] [DecidableEq V]
    (S : Finset V) (r : Ω → V → ℝ) (ε : Ω → ↥S → ℝ) (μ : Measure Ω)
    (C : Matrix ↥(Sᶜ) ↥S ℝ) : ℝ :=
  (∫ ω, ‖WithLp.toLp 2 (fun i : ↥(Sᶜ) ↦ r ω i)‖ ^ 2 ∂μ) -
    (∫ ω, ‖WithLp.toLp 2 (fun i : ↥(Sᶜ) ↦ r ω i - (C *ᵥ obsResidual S r ε ω) i)‖ ^ 2 ∂μ)

/-- Definitional expansion of `linearPropGain`. -/
theorem linearPropGain_def {Ω V : Type*} {mΩ : MeasurableSpace Ω} [Fintype V] [DecidableEq V]
    (S : Finset V) (r : Ω → V → ℝ) (ε : Ω → ↥S → ℝ) (μ : Measure Ω)
    (C : Matrix ↥(Sᶜ) ↥S ℝ) :
    linearPropGain S r ε μ C =
      (∫ ω, ‖WithLp.toLp 2 (fun i : ↥(Sᶜ) ↦ r ω i)‖ ^ 2 ∂μ) -
        (∫ ω, ‖WithLp.toLp 2 (fun i : ↥(Sᶜ) ↦ r ω i - (C *ᵥ obsResidual S r ε ω) i)‖ ^ 2 ∂μ) :=
  rfl

@[simp]
theorem linearPropGain_zero {Ω V : Type*} {mΩ : MeasurableSpace Ω} [Fintype V] [DecidableEq V]
    (S : Finset V) (r : Ω → V → ℝ) (ε : Ω → ↥S → ℝ) (μ : Measure Ω) :
    linearPropGain S r ε μ 0 = 0 := by
  simp [linearPropGain]

end Definition

/-! ### 2. Moments of Observed Residuals and the Multiple-Reveal Propagation Identity -/

section PropagationIdentity

variable {Ω V : Type*} {mΩ : MeasurableSpace Ω}

private lemma integrable_sq_fun {μ : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    Integrable (fun ω ↦ (f ω) ^ 2) μ :=
  hf.integrable_sq

private lemma integrable_mul_fun {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ f ω * g ω) μ :=
  hf.integrable_mul hg

private lemma integrable_sub_sq_fun {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ (f ω - g ω) ^ 2) μ :=
  (hf.sub hg).integrable_sq

private lemma integral_sq_sub_integral_sub_sq {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ ω, (f ω) ^ 2 ∂μ) - (∫ ω, (f ω - g ω) ^ 2 ∂μ) =
      2 * (∫ ω, f ω * g ω ∂μ) - ∫ ω, (g ω) ^ 2 ∂μ := by
  have hexp : (fun ω ↦ (f ω - g ω) ^ 2) =
      fun ω ↦ ((f ω) ^ 2 - 2 * (f ω * g ω)) + (g ω) ^ 2 := by ext ω; ring
  have hf2 := integrable_sq_fun hf
  have hfg := (integrable_mul_fun hf hg).const_mul 2
  have hsub : Integrable (fun ω ↦ (f ω) ^ 2 - 2 * (f ω * g ω)) μ := hf2.sub hfg
  rw [hexp, integral_add hsub (integrable_sq_fun hg), integral_sub hf2 hfg, integral_const_mul]
  ring

/-- If each residual coordinate $r_a$ and noise coordinate $\varepsilon_a$ has mean zero and lies
in $L^2(\mu)$ under a probability measure, then every observed residual $z_a = r_a + \varepsilon_a$
has mean zero. -/
theorem integral_obsResidual_eq_zero {S : Finset V} {r : Ω → V → ℝ} {ε : Ω → ↥S → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hr_lp : ∀ v, MemLp (fun ω ↦ r ω v) 2 μ) (hr_mean : ∀ v, ∫ ω, r ω v ∂μ = 0)
    (hε_lp : ∀ a, MemLp (fun ω ↦ ε ω a) 2 μ) (hε_mean : ∀ a, ∫ ω, ε ω a ∂μ = 0) (a : ↥S) :
    ∫ ω, obsResidual S r ε ω a ∂μ = 0 := by
  simp only [obsResidual_apply]
  rw [integral_add ((hr_lp a).integrable one_le_two) ((hε_lp a).integrable one_le_two),
    hr_mean a, hε_mean a, add_zero]

/-- If $r_v \in L^2(\mu)$ and $\varepsilon_a \in L^2(\mu)$, then every observed residual coordinate
$z_a = r_a + \varepsilon_a$ belongs to $L^2(\mu)$. -/
theorem memLp_obsResidual {S : Finset V} {r : Ω → V → ℝ} {ε : Ω → ↥S → ℝ} {μ : Measure Ω}
    (hr_lp : ∀ v, MemLp (fun ω ↦ r ω v) 2 μ) (hε_lp : ∀ a, MemLp (fun ω ↦ ε ω a) 2 μ) (a : ↥S) :
    MemLp (fun ω ↦ obsResidual S r ε ω a) 2 μ := by
  simp_rw [obsResidual_apply]
  exact (hr_lp a).add (hε_lp a)

private lemma integral_residual_mul_noise_eq_zero {S : Finset V} {r : Ω → V → ℝ}
    {ε : Ω → ↥S → ℝ} {μ : Measure Ω} (hr_lp : ∀ v, MemLp (fun ω ↦ r ω v) 2 μ)
    (h_indep : IndepFun r ε μ) (hε_lp : ∀ a, MemLp (fun ω ↦ ε ω a) 2 μ)
    (hε_mean : ∀ a, ∫ ω, ε ω a ∂μ = 0) (v : V) (a : ↥S) :
    ∫ ω, r ω v * ε ω a ∂μ = 0 := by
  have hind : IndepFun (fun ω ↦ r ω v) (fun ω ↦ ε ω a) μ :=
    h_indep.comp (measurable_pi_apply v) (measurable_pi_apply a)
  rw [hind.integral_fun_mul_eq_mul_integral (hr_lp v).aestronglyMeasurable
    (hε_lp a).aestronglyMeasurable, hε_mean a, mul_zero]

private lemma integral_obsResidual_mul_residual_secondMoment {S : Finset V} {r : Ω → V → ℝ}
    {ε : Ω → ↥S → ℝ} {μ : Measure Ω} (hr_lp : ∀ v, MemLp (fun ω ↦ r ω v) 2 μ)
    (h_indep : IndepFun r ε μ) (hε_lp : ∀ a, MemLp (fun ω ↦ ε ω a) 2 μ)
    (hε_mean : ∀ a, ∫ ω, ε ω a ∂μ = 0) (a : ↥S) (v : V) :
    ∫ ω, obsResidual S r ε ω a * r ω v ∂μ = ∫ ω, r ω a * r ω v ∂μ := by
  have hexp : (fun ω ↦ obsResidual S r ε ω a * r ω v) =
      fun ω ↦ r ω a * r ω v + r ω v * ε ω a := by ext ω; simp [obsResidual_apply]; ring
  rw [hexp, integral_add (integrable_mul_fun (hr_lp a) (hr_lp v))
      (integrable_mul_fun (hr_lp v) (hε_lp a)),
    integral_residual_mul_noise_eq_zero hr_lp h_indep hε_lp hε_mean v a, add_zero]

private lemma integral_obsResidual_mul_obsResidual_secondMoment [DecidableEq V] {S : Finset V}
    {r : Ω → V → ℝ} {ε : Ω → ↥S → ℝ} {μ : Measure Ω} {σ : ℝ}
    (hr_lp : ∀ v, MemLp (fun ω ↦ r ω v) 2 μ) (h_indep : IndepFun r ε μ)
    (hε_lp : ∀ a, MemLp (fun ω ↦ ε ω a) 2 μ) (hε_mean : ∀ a, ∫ ω, ε ω a ∂μ = 0)
    (hε_cov : ∀ a b : ↥S, ∫ ω, ε ω a * ε ω b ∂μ = if a = b then σ ^ 2 else 0) (a b : ↥S) :
    ∫ ω, obsResidual S r ε ω a * obsResidual S r ε ω b ∂μ =
      obsDispersionMatrix (Matrix.of fun u v ↦ ∫ ω, r ω u * r ω v ∂μ) S σ a b := by
  have hexp : (fun ω ↦ obsResidual S r ε ω a * obsResidual S r ε ω b) =
      fun ω ↦ (r ω a * r ω b + r ω a * ε ω b) + (r ω b * ε ω a + ε ω a * ε ω b) := by
    ext ω; simp [obsResidual_apply]; ring
  have h1 := integrable_mul_fun (hr_lp a) (hr_lp b)
  have h2 := integrable_mul_fun (hr_lp a) (hε_lp b)
  have h3 := integrable_mul_fun (hr_lp b) (hε_lp a)
  have h4 := integrable_mul_fun (hε_lp a) (hε_lp b)
  rw [hexp, integral_add (h1.fun_add h2) (h3.fun_add h4), integral_add h1 h2, integral_add h3 h4,
    integral_residual_mul_noise_eq_zero hr_lp h_indep hε_lp hε_mean a b,
    integral_residual_mul_noise_eq_zero hr_lp h_indep hε_lp hε_mean b a, hε_cov a b,
    obsDispersionMatrix_apply, of_apply]
  ring

/-- Under centred residuals and independent zero-mean spherical noise with variance $\sigma^2$,
the second moment $\mathbb{E}[z_a z_b]$ of the observed residuals equals entry $(a, b)$ of
$V_S = \Sigma^\star_{SS} + \sigma^2 I$. -/
theorem integral_obsResidual_mul_obsResidual [DecidableEq V] {S : Finset V}
    {r : Ω → V → ℝ} {ε : Ω → ↥S → ℝ} {μ : Measure Ω} {σ : ℝ}
    (hr_lp : ∀ v, MemLp (fun ω ↦ r ω v) 2 μ) (hr_mean : ∀ v, ∫ ω, r ω v ∂μ = 0)
    (h_indep : IndepFun r ε μ) (hε_lp : ∀ a, MemLp (fun ω ↦ ε ω a) 2 μ)
    (hε_mean : ∀ a, ∫ ω, ε ω a ∂μ = 0)
    (hε_cov : ∀ a b : ↥S, ∫ ω, ε ω a * ε ω b ∂μ = if a = b then σ ^ 2 else 0) (a b : ↥S) :
    ∫ ω, obsResidual S r ε ω a * obsResidual S r ε ω b ∂μ =
      obsDispersionMatrix (residualCovMatrix r μ) S σ a b := by
  rw [residualCovMatrix_eq_of_mean_zero hr_mean]
  exact integral_obsResidual_mul_obsResidual_secondMoment hr_lp h_indep hε_lp hε_mean hε_cov a b

/-- Under centred residuals and independent zero-mean observation noise, the cross-moment
$\mathbb{E}[z_a r_v]$ equals $\Sigma^\star_{av}$. -/
theorem integral_obsResidual_mul_residual {S : Finset V} {r : Ω → V → ℝ} {ε : Ω → ↥S → ℝ}
    {μ : Measure Ω} (hr_lp : ∀ v, MemLp (fun ω ↦ r ω v) 2 μ) (hr_mean : ∀ v, ∫ ω, r ω v ∂μ = 0)
    (h_indep : IndepFun r ε μ) (hε_lp : ∀ a, MemLp (fun ω ↦ ε ω a) 2 μ)
    (hε_mean : ∀ a, ∫ ω, ε ω a ∂μ = 0) (a : ↥S) (v : V) :
    ∫ ω, obsResidual S r ε ω a * r ω v ∂μ = residualCovMatrix r μ a v := by
  rw [residualCovMatrix_eq_secondMoment_of_mean_zero hr_mean]
  exact integral_obsResidual_mul_residual_secondMoment hr_lp h_indep hε_lp hε_mean a v

section FinitePool

variable [Fintype V] [DecidableEq V]

private lemma memLp_mulVec_obsResidual {S : Finset V} {r : Ω → V → ℝ} {ε : Ω → ↥S → ℝ}
    {μ : Measure Ω} (hr_lp : ∀ v, MemLp (fun ω ↦ r ω v) 2 μ)
    (hε_lp : ∀ a, MemLp (fun ω ↦ ε ω a) 2 μ) (C : Matrix ↥(Sᶜ) ↥S ℝ) (i : ↥(Sᶜ)) :
    MemLp (fun ω ↦ (C *ᵥ obsResidual S r ε ω) i) 2 μ := by
  simp only [mulVec, dotProduct]
  exact memLp_finsetSum Finset.univ fun a _ ↦
    (memLp_obsResidual hr_lp hε_lp a).const_mul (C i a)

private lemma norm_toLp_two_sq {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i : ι, (x i) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

/-- **Uncentred propagation identity**: without assuming $\mathbb{E}[r] = 0$, the expected
Euclidean squared-error reduction $\Delta(C; S)$ equals `quadraticPropGain` evaluated at the raw
residual second-moment matrix $M_{uv} = \mathbb{E}[r_u r_v]$. -/
theorem linearPropGain_eq_quadraticPropGain_secondMoment {S : Finset V} {r : Ω → V → ℝ}
    {ε : Ω → ↥S → ℝ} {μ : Measure Ω} {σ : ℝ}
    (hr_lp : ∀ v, MemLp (fun ω ↦ r ω v) 2 μ) (h_indep : IndepFun r ε μ)
    (hε_lp : ∀ a, MemLp (fun ω ↦ ε ω a) 2 μ) (hε_mean : ∀ a, ∫ ω, ε ω a ∂μ = 0)
    (hε_cov : ∀ a b : ↥S, ∫ ω, ε ω a * ε ω b ∂μ = if a = b then σ ^ 2 else 0)
    (C : Matrix ↥(Sᶜ) ↥S ℝ) :
    linearPropGain S r ε μ C =
      quadraticPropGain (Matrix.of fun u v ↦ ∫ ω, r ω u * r ω v ∂μ) S σ C := by
  let M : Matrix V V ℝ := Matrix.of fun u v ↦ ∫ ω, r ω u * r ω v ∂μ
  let yhat : Ω → ↥(Sᶜ) → ℝ := fun ω i ↦ (C *ᵥ obsResidual S r ε ω) i
  have hy_lp : ∀ i : ↥(Sᶜ), MemLp (fun ω ↦ yhat ω i) 2 μ :=
    fun i ↦ memLp_mulVec_obsResidual hr_lp hε_lp C i
  rw [linearPropGain]
  simp_rw [norm_toLp_two_sq]
  rw [integral_finsetSum Finset.univ (fun (i : ↥(Sᶜ)) _ ↦ integrable_sq_fun (hr_lp i)),
    integral_finsetSum Finset.univ
      (fun (i : ↥(Sᶜ)) _ ↦ integrable_sub_sq_fun (hr_lp i) (hy_lp i)),
    ← Finset.sum_sub_distrib]
  simp_rw [fun i : ↥(Sᶜ) ↦ integral_sq_sub_integral_sub_sq (hr_lp i) (hy_lp i),
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hcross_sum : (∑ i : ↥(Sᶜ), ∫ ω, r ω i * yhat ω i ∂μ) =
      (C * M.submatrix Subtype.val Subtype.val).trace := by
    rw [trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hexp : (fun ω ↦ r ω i * yhat ω i) =
        fun ω ↦ ∑ a : ↥S, C i a * (obsResidual S r ε ω a * r ω i) := by
      ext ω; simp only [yhat, mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hexp, integral_finsetSum Finset.univ fun (a : ↥S) _ ↦
      (integrable_mul_fun (memLp_obsResidual hr_lp hε_lp a) (hr_lp i)).const_mul (C i a)]
    simp only [diag_apply, Matrix.mul_apply, submatrix_apply, M, of_apply]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [integral_const_mul,
        integral_obsResidual_mul_residual_secondMoment hr_lp h_indep hε_lp hε_mean a i]
  have hquad_sum : (∑ i : ↥(Sᶜ), ∫ ω, (yhat ω i) ^ 2 ∂μ) =
      (C * obsDispersionMatrix M S σ * Cᵀ).trace := by
    rw [trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hz_int : ∀ a b : ↥S, Integrable (fun ω ↦
        (C i a * C i b) * (obsResidual S r ε ω a * obsResidual S r ε ω b)) μ := fun a b ↦
      (integrable_mul_fun (memLp_obsResidual hr_lp hε_lp a)
        (memLp_obsResidual hr_lp hε_lp b)).const_mul _
    have hexp : (fun ω ↦ (yhat ω i) ^ 2) = fun ω ↦ ∑ a : ↥S, ∑ b : ↥S,
        (C i a * C i b) * (obsResidual S r ε ω a * obsResidual S r ε ω b) := by
      ext ω; simp only [yhat, sq, mulVec, dotProduct, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hexp, integral_finsetSum Finset.univ fun (a : ↥S) _ ↦
      integrable_finsetSum Finset.univ fun (b : ↥S) _ ↦ hz_int a b]
    simp_rw [integral_finsetSum Finset.univ (fun (b : ↥S) _ ↦ hz_int _ b), integral_const_mul,
      integral_obsResidual_mul_obsResidual_secondMoment hr_lp h_indep hε_lp hε_mean hε_cov]
    simp only [diag_apply, Matrix.mul_apply, transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hcross_sum, hquad_sum, ← quadraticPropGain_def]

/-- **Bias-variance identity for affine propagation updates**: under a probability measure and
square-integrable residuals and noise, shifting a linear predictor $\hat r_U = C z_S$ by the mean
post-propagation residual $b_i = \mathbb{E}[r_i - (C z_S)_i]$ reduces total expected Euclidean
squared error by $\|b\|_2^2$. -/
theorem expectedSqError_affine_sub_eq {S : Finset V} {r : Ω → V → ℝ} {ε : Ω → ↥S → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hr_lp : ∀ v, MemLp (fun ω ↦ r ω v) 2 μ) (hε_lp : ∀ a, MemLp (fun ω ↦ ε ω a) 2 μ)
    (C : Matrix ↥(Sᶜ) ↥S ℝ) :
    let b : ↥(Sᶜ) → ℝ := fun i ↦ ∫ ω, (r ω i - (C *ᵥ obsResidual S r ε ω) i) ∂μ
    (∫ ω, ‖WithLp.toLp 2
        (fun i : ↥(Sᶜ) ↦ r ω i - ((C *ᵥ obsResidual S r ε ω) i + b i))‖ ^ 2 ∂μ) =
      (∫ ω, ‖WithLp.toLp 2
          (fun i : ↥(Sᶜ) ↦ r ω i - (C *ᵥ obsResidual S r ε ω) i)‖ ^ 2 ∂μ) -
        ‖WithLp.toLp 2 b‖ ^ 2 := by
  intro b
  let e : Ω → ↥(Sᶜ) → ℝ := fun ω i ↦ r ω i - (C *ᵥ obsResidual S r ε ω) i
  have he_lp : ∀ i : ↥(Sᶜ), MemLp (fun ω ↦ e ω i) 2 μ :=
    fun i ↦ (hr_lp i).sub (memLp_mulVec_obsResidual hr_lp hε_lp C i)
  have hrew : ∀ ω (i : ↥(Sᶜ)),
      r ω i - ((C *ᵥ obsResidual S r ε ω) i + b i) = e ω i - b i := fun _ _ ↦ by
    simp only [e]; ring
  simp_rw [hrew, norm_toLp_two_sq]
  change (∫ ω, ∑ i : ↥(Sᶜ), (e ω i - b i) ^ 2 ∂μ) =
    (∫ ω, ∑ i : ↥(Sᶜ), (e ω i) ^ 2 ∂μ) - ∑ i : ↥(Sᶜ), (b i) ^ 2
  rw [integral_finsetSum Finset.univ
      (fun (i : ↥(Sᶜ)) _ ↦ integrable_sub_sq_fun (he_lp i) (memLp_const (b i))),
    integral_finsetSum Finset.univ (fun (i : ↥(Sᶜ)) _ ↦ integrable_sq_fun (he_lp i)),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdiff := integral_sq_sub_integral_sub_sq (he_lp i) (memLp_const (b i))
  have hmul : ∫ ω, e ω i * b i ∂μ = (b i) ^ 2 := by
    rw [integral_mul_const]; change b i * b i = (b i) ^ 2; ring
  have hsq : ∫ _ : Ω, (b i) ^ 2 ∂μ = (b i) ^ 2 := by simp
  linarith

/-- When the post-propagation residual mean $b_i = \mathbb{E}[r_i - (C z_S)_i]$ is nonzero on
$U = S^{\mathrm{c}}$, adding the affine shift $b$ strictly reduces expected squared prediction
error. -/
theorem expectedSqError_affine_lt_of_mean_ne_zero {S : Finset V} {r : Ω → V → ℝ}
    {ε : Ω → ↥S → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hr_lp : ∀ v, MemLp (fun ω ↦ r ω v) 2 μ) (hε_lp : ∀ a, MemLp (fun ω ↦ ε ω a) 2 μ)
    (C : Matrix ↥(Sᶜ) ↥S ℝ)
    (hb : (fun i : ↥(Sᶜ) ↦ ∫ ω, (r ω i - (C *ᵥ obsResidual S r ε ω) i) ∂μ) ≠ 0) :
    (∫ ω, ‖WithLp.toLp 2 (fun i : ↥(Sᶜ) ↦ r ω i - ((C *ᵥ obsResidual S r ε ω) i +
        ∫ ω', (r ω' i - (C *ᵥ obsResidual S r ε ω') i) ∂μ))‖ ^ 2 ∂μ) <
      (∫ ω, ‖WithLp.toLp 2
          (fun i : ↥(Sᶜ) ↦ r ω i - (C *ᵥ obsResidual S r ε ω) i)‖ ^ 2 ∂μ) := by
  let b : ↥(Sᶜ) → ℝ := fun i ↦ ∫ ω, (r ω i - (C *ᵥ obsResidual S r ε ω) i) ∂μ
  have hident := expectedSqError_affine_sub_eq hr_lp hε_lp C
  dsimp only at hident
  have hpos : 0 < ‖WithLp.toLp 2 b‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hb (WithLp.toLp_injective 2 h0))
  linarith

/-- **Propagation identity, multiple reveals**: for centred square-integrable residuals $r$ and
independent zero-mean spherical observation noise $\varepsilon$ with covariance $\sigma^2 I$, the
expected squared-error reduction $\Delta(C; S)$ equals
$2\,\mathrm{tr}(C \Sigma^\star_{SU}) - \mathrm{tr}(C V_S C^\top)$. -/
theorem linearPropGain_eq_quadraticPropGain {S : Finset V} {r : Ω → V → ℝ}
    {ε : Ω → ↥S → ℝ} {μ : Measure Ω} {σ : ℝ}
    (hr_lp : ∀ v, MemLp (fun ω ↦ r ω v) 2 μ) (hr_mean : ∀ v, ∫ ω, r ω v ∂μ = 0)
    (h_indep : IndepFun r ε μ) (hε_lp : ∀ a, MemLp (fun ω ↦ ε ω a) 2 μ)
    (hε_mean : ∀ a, ∫ ω, ε ω a ∂μ = 0)
    (hε_cov : ∀ a b : ↥S, ∫ ω, ε ω a * ε ω b ∂μ = if a = b then σ ^ 2 else 0)
    (C : Matrix ↥(Sᶜ) ↥S ℝ) :
    linearPropGain S r ε μ C = quadraticPropGain (residualCovMatrix r μ) S σ C := by
  rw [residualCovMatrix_eq_of_mean_zero hr_mean]
  exact linearPropGain_eq_quadraticPropGain_secondMoment hr_lp h_indep hε_lp hε_mean hε_cov C

/-- **Optimality in the multiple-reveal propagation identity**: under centred residuals,
independent zero-mean spherical observation noise, and $V_S = \Sigma^\star_{SS} + \sigma^2 I \succ
0$, the linear update $C^\star = \Sigma^\star_{US} V_S^{-1}$ maximises expected squared-error
reduction $\Delta(C; S)$ over all $C \in \mathbb{R}^{U \times S}$. -/
theorem linearPropGain_le_opt {S : Finset V} {r : Ω → V → ℝ} {ε : Ω → ↥S → ℝ}
    {μ : Measure Ω} {σ : ℝ} (hr_lp : ∀ v, MemLp (fun ω ↦ r ω v) 2 μ)
    (hr_mean : ∀ v, ∫ ω, r ω v ∂μ = 0) (h_indep : IndepFun r ε μ)
    (hε_lp : ∀ a, MemLp (fun ω ↦ ε ω a) 2 μ) (hε_mean : ∀ a, ∫ ω, ε ω a ∂μ = 0)
    (hε_cov : ∀ a b : ↥S, ∫ ω, ε ω a * ε ω b ∂μ = if a = b then σ ^ 2 else 0)
    (hVS : (obsDispersionMatrix (residualCovMatrix r μ) S σ).PosDef)
    (C : Matrix ↥(Sᶜ) ↥S ℝ) :
    linearPropGain S r ε μ C ≤
      linearPropGain S r ε μ (optLinearPropMatrix (residualCovMatrix r μ) S σ) := by
  simp_rw [linearPropGain_eq_quadraticPropGain hr_lp hr_mean h_indep hε_lp hε_mean hε_cov]
  exact quadraticPropGain_le_opt (isSymm_residualCovMatrix r μ) hVS C

/-- **Uniqueness of the optimal linear propagation matrix**: $\Delta(C; S) = \Delta(C^\star; S)$
holds if and only if $C = C^\star = \Sigma^\star_{US} V_S^{-1}$. -/
theorem linearPropGain_eq_opt_iff {S : Finset V} {r : Ω → V → ℝ} {ε : Ω → ↥S → ℝ}
    {μ : Measure Ω} {σ : ℝ} (hr_lp : ∀ v, MemLp (fun ω ↦ r ω v) 2 μ)
    (hr_mean : ∀ v, ∫ ω, r ω v ∂μ = 0) (h_indep : IndepFun r ε μ)
    (hε_lp : ∀ a, MemLp (fun ω ↦ ε ω a) 2 μ) (hε_mean : ∀ a, ∫ ω, ε ω a ∂μ = 0)
    (hε_cov : ∀ a b : ↥S, ∫ ω, ε ω a * ε ω b ∂μ = if a = b then σ ^ 2 else 0)
    (hVS : (obsDispersionMatrix (residualCovMatrix r μ) S σ).PosDef)
    {C : Matrix ↥(Sᶜ) ↥S ℝ} :
    linearPropGain S r ε μ C =
        linearPropGain S r ε μ (optLinearPropMatrix (residualCovMatrix r μ) S σ) ↔
      C = optLinearPropMatrix (residualCovMatrix r μ) S σ := by
  simp_rw [linearPropGain_eq_quadraticPropGain hr_lp hr_mean h_indep hε_lp hε_mean hε_cov]
  exact quadraticPropGain_eq_opt_iff (isSymm_residualCovMatrix r μ) hVS

/-- **Quadratic excess-error trace identity**: for every $C \in \mathbb{R}^{U \times S}$,
$$\Delta(C^\star; S) - \Delta(C; S) =
  \mathrm{tr}\!\bigl((C - C^\star) V_S (C - C^\star)^\top\bigr).$$ -/
theorem linearPropGain_opt_sub_eq_trace {S : Finset V} {r : Ω → V → ℝ} {ε : Ω → ↥S → ℝ}
    {μ : Measure Ω} {σ : ℝ} (hr_lp : ∀ v, MemLp (fun ω ↦ r ω v) 2 μ)
    (hr_mean : ∀ v, ∫ ω, r ω v ∂μ = 0) (h_indep : IndepFun r ε μ)
    (hε_lp : ∀ a, MemLp (fun ω ↦ ε ω a) 2 μ) (hε_mean : ∀ a, ∫ ω, ε ω a ∂μ = 0)
    (hε_cov : ∀ a b : ↥S, ∫ ω, ε ω a * ε ω b ∂μ = if a = b then σ ^ 2 else 0)
    (hVS : (obsDispersionMatrix (residualCovMatrix r μ) S σ).PosDef)
    (C : Matrix ↥(Sᶜ) ↥S ℝ) :
    linearPropGain S r ε μ (optLinearPropMatrix (residualCovMatrix r μ) S σ) -
        linearPropGain S r ε μ C =
      ((C - optLinearPropMatrix (residualCovMatrix r μ) S σ) *
        obsDispersionMatrix (residualCovMatrix r μ) S σ *
        (C - optLinearPropMatrix (residualCovMatrix r μ) S σ)ᵀ).trace := by
  simp_rw [linearPropGain_eq_quadraticPropGain hr_lp hr_mean h_indep hε_lp hε_mean hε_cov,
    ← linearPropRegret_def]
  exact linearPropRegret_eq_trace (isSymm_residualCovMatrix r μ) hVS C

open scoped Matrix.Norms.Frobenius in
/-- **Quadratic excess-error Frobenius-norm identity**: for every $C \in \mathbb{R}^{U \times S}$,
$$\Delta(C^\star; S) - \Delta(C; S) = \bigl\|(C - C^\star) V_S^{1/2}\bigr\|_F^2.$$ -/
theorem linearPropGain_opt_sub_eq_frobenius_norm_sq {S : Finset V} {r : Ω → V → ℝ}
    {ε : Ω → ↥S → ℝ} {μ : Measure Ω} {σ : ℝ} (hr_lp : ∀ v, MemLp (fun ω ↦ r ω v) 2 μ)
    (hr_mean : ∀ v, ∫ ω, r ω v ∂μ = 0) (h_indep : IndepFun r ε μ)
    (hε_lp : ∀ a, MemLp (fun ω ↦ ε ω a) 2 μ) (hε_mean : ∀ a, ∫ ω, ε ω a ∂μ = 0)
    (hε_cov : ∀ a b : ↥S, ∫ ω, ε ω a * ε ω b ∂μ = if a = b then σ ^ 2 else 0)
    (hVS : (obsDispersionMatrix (residualCovMatrix r μ) S σ).PosDef)
    (C : Matrix ↥(Sᶜ) ↥S ℝ) :
    linearPropGain S r ε μ (optLinearPropMatrix (residualCovMatrix r μ) S σ) -
        linearPropGain S r ε μ C =
      ‖(C - optLinearPropMatrix (residualCovMatrix r μ) S σ) *
        CFC.sqrt (obsDispersionMatrix (residualCovMatrix r μ) S σ)‖ ^ 2 := by
  simp_rw [linearPropGain_eq_quadraticPropGain hr_lp hr_mean h_indep hε_lp hε_mean hε_cov,
    ← linearPropRegret_def]
  exact linearPropRegret_eq_frobenius_norm_sq (isSymm_residualCovMatrix r μ) hVS C

end FinitePool

end PropagationIdentity

/-! ### 3. Single-Reveal Scalar Corollaries and Cross-Covariance Sign Harm -/

section SingleReveal

variable {Ω V : Type*} {mΩ : MeasurableSpace Ω}

/-- Expected squared-error reduction $\Delta_i(c) = \mathbb{E}[r_i^2] - \mathbb{E}[(r_i - c(r_a +
\varepsilon_a))^2]$ at target node $i$ from propagating a single noisy revealed residual at node
$a$ with scalar coefficient $c \in \mathbb{R}$. -/
def singleRevealPropGain (r : Ω → V → ℝ) (εa : Ω → ℝ) (μ : Measure Ω) (a i : V) (c : ℝ) : ℝ :=
  (∫ ω, (r ω i) ^ 2 ∂μ) - (∫ ω, (r ω i - c * (r ω a + εa ω)) ^ 2 ∂μ)

/-- Definitional expansion of `singleRevealPropGain`. -/
theorem singleRevealPropGain_def (r : Ω → V → ℝ) (εa : Ω → ℝ) (μ : Measure Ω) (a i : V)
    (c : ℝ) :
    singleRevealPropGain r εa μ a i c =
      (∫ ω, (r ω i) ^ 2 ∂μ) - (∫ ω, (r ω i - c * (r ω a + εa ω)) ^ 2 ∂μ) :=
  rfl

@[simp]
theorem singleRevealPropGain_zero (r : Ω → V → ℝ) (εa : Ω → ℝ) (μ : Measure Ω) (a i : V) :
    singleRevealPropGain r εa μ a i 0 = 0 := by
  simp [singleRevealPropGain]

section SingletonBridges

variable [Fintype V] [DecidableEq V]

/-- On a single-reveal set $S = \{a\}$, `linearPropGain {a} r ε μ C` decomposes as the sum of
`singleRevealPropGain` across all unrevealed target nodes $i \in \{a\}^{\mathrm{c}}$. -/
theorem linearPropGain_singleton {a : V} {r : Ω → V → ℝ} {ε : Ω → ↥({a} : Finset V) → ℝ}
    {μ : Measure Ω} (hr_lp : ∀ v, MemLp (fun ω ↦ r ω v) 2 μ)
    (hε_lp : ∀ x, MemLp (fun ω ↦ ε ω x) 2 μ)
    (C : Matrix ↥(({a} : Finset V)ᶜ) ↥({a} : Finset V) ℝ) :
    linearPropGain ({a} : Finset V) r ε μ C =
      ∑ i : ↥(({a} : Finset V)ᶜ),
        singleRevealPropGain r (fun ω ↦ ε ω ⟨a, Finset.mem_singleton_self a⟩) μ a i.1
          (C i ⟨a, Finset.mem_singleton_self a⟩) := by
  let aS : ↥({a} : Finset V) := ⟨a, Finset.mem_singleton_self a⟩
  have hmulVec : ∀ ω (i : ↥(({a} : Finset V)ᶜ)),
      (C *ᵥ obsResidual ({a} : Finset V) r ε ω) i = C i aS * (r ω a + ε ω aS) := fun ω i ↦ by
    rw [mulVec, dotProduct, Fintype.sum_unique, Subsingleton.elim (default : ↥({a} : Finset V)) aS,
      obsResidual_apply]
  have hcz : ∀ i : ↥(({a} : Finset V)ᶜ), MemLp (fun ω ↦ C i aS * (r ω a + ε ω aS)) 2 μ :=
    fun i ↦ ((hr_lp a).add (hε_lp aS)).const_mul (C i aS)
  rw [linearPropGain]
  simp_rw [hmulVec, norm_toLp_two_sq]
  rw [integral_finsetSum Finset.univ
      (fun (i : ↥(({a} : Finset V)ᶜ)) _ ↦ integrable_sq_fun (hr_lp i)),
    integral_finsetSum Finset.univ
      (fun (i : ↥(({a} : Finset V)ᶜ)) _ ↦ integrable_sub_sq_fun (hr_lp i) (hcz i)),
    ← Finset.sum_sub_distrib]
  rfl

/-- When $S = \{a\}$ and its complement is a single target node $\{a\}^{\mathrm{c}} = \{i\}$,
`linearPropGain {a} r ε μ C` coincides unconditionally with `singleRevealPropGain`. -/
theorem linearPropGain_singleton_of_compl_eq_singleton {a i : V} (hi : ({a} : Finset V)ᶜ = {i})
    (r : Ω → V → ℝ) (ε : Ω → ↥({a} : Finset V) → ℝ) (μ : Measure Ω)
    (C : Matrix ↥(({a} : Finset V)ᶜ) ↥({a} : Finset V) ℝ) :
    linearPropGain ({a} : Finset V) r ε μ C =
      singleRevealPropGain r (fun ω ↦ ε ω ⟨a, Finset.mem_singleton_self a⟩) μ a i
        (C ⟨i, hi ▸ Finset.mem_singleton_self i⟩ ⟨a, Finset.mem_singleton_self a⟩) := by
  let aS : ↥({a} : Finset V) := ⟨a, Finset.mem_singleton_self a⟩
  let iU : ↥(({a} : Finset V)ᶜ) := ⟨i, hi ▸ Finset.mem_singleton_self i⟩
  let _ : Unique ↥(({a} : Finset V)ᶜ) :=
    { default := iU
      uniq := fun ⟨_, hx⟩ ↦ Subtype.ext (Finset.mem_singleton.mp (hi ▸ hx)) }
  have hdefS : (default : ↥({a} : Finset V)) = aS := Subsingleton.elim _ _
  have hdefU : (default : ↥(({a} : Finset V)ᶜ)) = iU := rfl
  rw [linearPropGain]
  simp_rw [norm_toLp_two_sq, Fintype.sum_unique, mulVec, dotProduct, Fintype.sum_unique,
    hdefS, hdefU, obsResidual_apply]
  rfl

end SingletonBridges

/-- **Single-reveal propagation identity**: for centred square-integrable residuals $r$ and
independent zero-mean scalar observation noise $\varepsilon_a$ with $\mathbb{E}[\varepsilon_a^2] =
\sigma^2$, the single-reveal expected squared-error reduction at target node $i$ is
$$\Delta_i(c) = 2 c \Sigma^\star_{ia} - (\Sigma^\star_{aa} + \sigma^2) c^2.$$ -/
theorem singleRevealPropGain_eq {r : Ω → V → ℝ} {εa : Ω → ℝ} {μ : Measure Ω} {σ : ℝ}
    (hr_lp : ∀ v, MemLp (fun ω ↦ r ω v) 2 μ) (hr_mean : ∀ v, ∫ ω, r ω v ∂μ = 0)
    (h_indep : IndepFun r εa μ) (hε_lp : MemLp εa 2 μ) (hε_mean : ∫ ω, εa ω ∂μ = 0)
    (hε_var : ∫ ω, (εa ω) ^ 2 ∂μ = σ ^ 2) (a i : V) (c : ℝ) :
    singleRevealPropGain r εa μ a i c =
      2 * c * residualCovMatrix r μ i a - (residualCovMatrix r μ a a + σ ^ 2) * c ^ 2 := by
  let z : Ω → ℝ := fun ω ↦ r ω a + εa ω
  have hcz_lp : MemLp (fun ω ↦ c * z ω) 2 μ := ((hr_lp a).add hε_lp).const_mul c
  rw [singleRevealPropGain, integral_sq_sub_integral_sub_sq (hr_lp i) hcz_lp]
  have hcross : ∀ v : V, ∫ ω, r ω v * εa ω ∂μ = 0 := fun v ↦ by
    have hind : IndepFun (fun ω ↦ r ω v) εa μ :=
      h_indep.comp (measurable_pi_apply v) measurable_id
    rw [hind.integral_fun_mul_eq_mul_integral (hr_lp v).aestronglyMeasurable
      hε_lp.aestronglyMeasurable, hε_mean, mul_zero]
  have h_riz : ∫ ω, r ω i * (c * z ω) ∂μ = c * residualCovMatrix r μ i a := by
    have hsplit : (fun ω ↦ r ω i * (c * z ω)) =
        fun ω ↦ c * (r ω i * r ω a + r ω i * εa ω) := by ext ω; simp only [z]; ring
    rw [hsplit, integral_const_mul, integral_add (integrable_mul_fun (hr_lp i) (hr_lp a))
        (integrable_mul_fun (hr_lp i) hε_lp),
      hcross i, add_zero, residualCovMatrix_eq_secondMoment_of_mean_zero hr_mean]
  have h_z2 : ∫ ω, (c * z ω) ^ 2 ∂μ = c ^ 2 * (residualCovMatrix r μ a a + σ ^ 2) := by
    have hsplit : (fun ω ↦ (c * z ω) ^ 2) =
        fun ω ↦ c ^ 2 * ((r ω a * r ω a + 2 * (r ω a * εa ω)) + (εa ω) ^ 2) := by
      ext ω; simp only [z]; ring
    rw [hsplit, integral_const_mul, integral_add ((integrable_mul_fun (hr_lp a) (hr_lp a)).fun_add
        ((integrable_mul_fun (hr_lp a) hε_lp).const_mul 2)) (integrable_sq_fun hε_lp),
      integral_add (integrable_mul_fun (hr_lp a) (hr_lp a))
        ((integrable_mul_fun (hr_lp a) hε_lp).const_mul 2),
      integral_const_mul, hcross a, mul_zero, add_zero, hε_var,
      residualCovMatrix_eq_secondMoment_of_mean_zero hr_mean]
  rw [h_riz, h_z2]; ring

/-- `singleRevealPropGain` coincides with `quadraticSingleRevealGain` evaluated at
`residualCovMatrix r μ`. -/
theorem singleRevealPropGain_eq_quadraticSingleRevealGain {r : Ω → V → ℝ} {εa : Ω → ℝ}
    {μ : Measure Ω} {σ : ℝ} (hr_lp : ∀ v, MemLp (fun ω ↦ r ω v) 2 μ)
    (hr_mean : ∀ v, ∫ ω, r ω v ∂μ = 0) (h_indep : IndepFun r εa μ) (hε_lp : MemLp εa 2 μ)
    (hε_mean : ∫ ω, εa ω ∂μ = 0) (hε_var : ∫ ω, (εa ω) ^ 2 ∂μ = σ ^ 2) (a i : V) (c : ℝ) :
    singleRevealPropGain r εa μ a i c =
      quadraticSingleRevealGain (residualCovMatrix r μ) σ a i c := by
  rw [quadraticSingleRevealGain_def]
  exact singleRevealPropGain_eq hr_lp hr_mean h_indep hε_lp hε_mean hε_var a i c

/-- **Single-reveal optimal coefficient**: when $V = \Sigma^\star_{aa} + \sigma^2 > 0$, the
single-reveal propagation gain $\Delta_i(c)$ is maximised over $c \in \mathbb{R}$ at
$c^\star = \Sigma^\star_{ia} / V$. -/
theorem singleRevealPropGain_le_opt {r : Ω → V → ℝ} {εa : Ω → ℝ} {μ : Measure Ω} {σ : ℝ}
    {a i : V} (hr_lp : ∀ v, MemLp (fun ω ↦ r ω v) 2 μ) (hr_mean : ∀ v, ∫ ω, r ω v ∂μ = 0)
    (h_indep : IndepFun r εa μ) (hε_lp : MemLp εa 2 μ) (hε_mean : ∫ ω, εa ω ∂μ = 0)
    (hε_var : ∫ ω, (εa ω) ^ 2 ∂μ = σ ^ 2) (hV : 0 < residualCovMatrix r μ a a + σ ^ 2)
    (c : ℝ) :
    singleRevealPropGain r εa μ a i c ≤
      singleRevealPropGain r εa μ a i (optSingleRevealCoeff (residualCovMatrix r μ) σ a i) := by
  simp_rw [singleRevealPropGain_eq_quadraticSingleRevealGain hr_lp hr_mean h_indep hε_lp hε_mean
    hε_var]
  exact quadraticSingleRevealGain_le_opt hV i c

/-- **Uniqueness of the single-reveal optimal coefficient**: $\Delta_i(c) = \Delta_i(c^\star)$
holds if and only if $c = c^\star = \Sigma^\star_{ia} / (\Sigma^\star_{aa} + \sigma^2)$. -/
theorem singleRevealPropGain_eq_opt_iff {r : Ω → V → ℝ} {εa : Ω → ℝ} {μ : Measure Ω} {σ : ℝ}
    {a i : V} (hr_lp : ∀ v, MemLp (fun ω ↦ r ω v) 2 μ) (hr_mean : ∀ v, ∫ ω, r ω v ∂μ = 0)
    (h_indep : IndepFun r εa μ) (hε_lp : MemLp εa 2 μ) (hε_mean : ∫ ω, εa ω ∂μ = 0)
    (hε_var : ∫ ω, (εa ω) ^ 2 ∂μ = σ ^ 2) (hV : 0 < residualCovMatrix r μ a a + σ ^ 2)
    {c : ℝ} :
    singleRevealPropGain r εa μ a i c =
        singleRevealPropGain r εa μ a i (optSingleRevealCoeff (residualCovMatrix r μ) σ a i) ↔
      c = optSingleRevealCoeff (residualCovMatrix r μ) σ a i := by
  simp_rw [singleRevealPropGain_eq_quadraticSingleRevealGain hr_lp hr_mean h_indep hε_lp hε_mean
    hε_var]
  exact quadraticSingleRevealGain_eq_opt_iff hV

/-- **Single-reveal excess-error identity**: for $V = \Sigma^\star_{aa} + \sigma^2 > 0$,
$$\Delta_i(c^\star) - \Delta_i(c) = V (c - c^\star)^2.$$ -/
theorem singleRevealPropGain_opt_sub_eq {r : Ω → V → ℝ} {εa : Ω → ℝ} {μ : Measure Ω} {σ : ℝ}
    {a i : V} (hr_lp : ∀ v, MemLp (fun ω ↦ r ω v) 2 μ) (hr_mean : ∀ v, ∫ ω, r ω v ∂μ = 0)
    (h_indep : IndepFun r εa μ) (hε_lp : MemLp εa 2 μ) (hε_mean : ∫ ω, εa ω ∂μ = 0)
    (hε_var : ∫ ω, (εa ω) ^ 2 ∂μ = σ ^ 2) (hV : 0 < residualCovMatrix r μ a a + σ ^ 2)
    (c : ℝ) :
    singleRevealPropGain r εa μ a i (optSingleRevealCoeff (residualCovMatrix r μ) σ a i) -
        singleRevealPropGain r εa μ a i c =
      (residualCovMatrix r μ a a + σ ^ 2) *
        (c - optSingleRevealCoeff (residualCovMatrix r μ) σ a i) ^ 2 := by
  simp_rw [singleRevealPropGain_eq_quadraticSingleRevealGain hr_lp hr_mean h_indep hε_lp hε_mean
    hε_var]
  exact quadraticSingleRevealGain_opt_sub_eq hV.ne' i c

/-- **Propagation with zero residual cross-covariance (identity form)**: if $\Sigma^\star_{ia} =
0$, then $\Delta_i(c) = -(\Sigma^\star_{aa} + \sigma^2) c^2$ for every $c \in \mathbb{R}$. -/
theorem singleRevealPropGain_eq_of_cov_eq_zero {r : Ω → V → ℝ} {εa : Ω → ℝ} {μ : Measure Ω}
    {σ : ℝ} {a i : V} (hr_lp : ∀ v, MemLp (fun ω ↦ r ω v) 2 μ)
    (hr_mean : ∀ v, ∫ ω, r ω v ∂μ = 0) (h_indep : IndepFun r εa μ) (hε_lp : MemLp εa 2 μ)
    (hε_mean : ∫ ω, εa ω ∂μ = 0) (hε_var : ∫ ω, (εa ω) ^ 2 ∂μ = σ ^ 2)
    (hcov : residualCovMatrix r μ i a = 0) (c : ℝ) :
    singleRevealPropGain r εa μ a i c = -(residualCovMatrix r μ a a + σ ^ 2) * c ^ 2 := by
  rw [singleRevealPropGain_eq hr_lp hr_mean h_indep hε_lp hε_mean hε_var a i c, hcov]; ring

/-- **Propagation with zero residual cross-covariance (strict harm)**: if $\Sigma^\star_{ia} = 0$
and $V = \Sigma^\star_{aa} + \sigma^2 > 0$, then every nonzero propagation coefficient $c \neq 0$
yields $\Delta_i(c) < 0$, strictly increasing expected squared prediction error. -/
theorem singleRevealPropGain_lt_zero_of_cov_eq_zero {r : Ω → V → ℝ} {εa : Ω → ℝ}
    {μ : Measure Ω} {σ : ℝ} {a i : V} (hr_lp : ∀ v, MemLp (fun ω ↦ r ω v) 2 μ)
    (hr_mean : ∀ v, ∫ ω, r ω v ∂μ = 0) (h_indep : IndepFun r εa μ) (hε_lp : MemLp εa 2 μ)
    (hε_mean : ∫ ω, εa ω ∂μ = 0) (hε_var : ∫ ω, (εa ω) ^ 2 ∂μ = σ ^ 2)
    (hcov : residualCovMatrix r μ i a = 0) (hV : 0 < residualCovMatrix r μ a a + σ ^ 2)
    {c : ℝ} (hc : c ≠ 0) :
    singleRevealPropGain r εa μ a i c < 0 := by
  rw [singleRevealPropGain_eq_of_cov_eq_zero hr_lp hr_mean h_indep hε_lp hε_mean hε_var hcov c]
  have hpos : 0 < (residualCovMatrix r μ a a + σ ^ 2) * c ^ 2 :=
    mul_pos hV (sq_pos_of_ne_zero hc)
  linarith

/-- **Positive propagation under negative residual cross-covariance**: if $\Sigma^\star_{ia} < 0$
and $c > 0$, then both $2 c \Sigma^\star_{ia} < 0$ and $(\Sigma^\star_{aa} + \sigma^2) c^2 > 0$
hold automatically (without a separate positivity hypothesis on $V$), so $\Delta_i(c) < 0$. -/
theorem singleRevealPropGain_lt_zero_of_cov_neg {r : Ω → V → ℝ} {εa : Ω → ℝ} {μ : Measure Ω}
    {σ : ℝ} {a i : V} (hr_lp : ∀ v, MemLp (fun ω ↦ r ω v) 2 μ)
    (hr_mean : ∀ v, ∫ ω, r ω v ∂μ = 0) (h_indep : IndepFun r εa μ) (hε_lp : MemLp εa 2 μ)
    (hε_mean : ∫ ω, εa ω ∂μ = 0) (hε_var : ∫ ω, (εa ω) ^ 2 ∂μ = σ ^ 2)
    (hcov : residualCovMatrix r μ i a < 0) {c : ℝ} (hc : 0 < c) :
    singleRevealPropGain r εa μ a i c < 0 := by
  rw [singleRevealPropGain_eq hr_lp hr_mean h_indep hε_lp hε_mean hε_var a i c]
  have hdiag : 0 < residualCovMatrix r μ a a :=
    residualCovMatrix_diag_pos_of_ne_zero hr_lp hr_mean hcov.ne
  have hterm1 : 2 * c * residualCovMatrix r μ i a < 0 :=
    mul_neg_of_pos_of_neg (mul_pos two_pos hc) hcov
  have hterm2 : 0 < (residualCovMatrix r μ a a + σ ^ 2) * c ^ 2 :=
    mul_pos (add_pos_of_pos_of_nonneg hdiag (sq_nonneg σ)) (sq_pos_of_pos hc)
  linarith

end SingleReveal

/-! ### 4. Intended-Domain Non-Vacuity Witness -/

section NonVacuity

/-- Concrete non-vacuity check on a genuine two-node probability space with anti-correlated
centred residuals and independent observation noise ($\sigma = 1$), simultaneously inhabiting all
hypotheses of the multiple-reveal propagation identity, normalized regret ($C^\star \neq 0$), and
negative cross-covariance harm ($\Sigma^\star_{10} = -1 < 0$). -/
theorem exists_anticorrelated_two_node_propagation_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (r : Ω → Fin 2 → ℝ) (ε : Ω → ↥({0} : Finset (Fin 2)) → ℝ),
      (∀ v, MemLp (fun ω ↦ r ω v) 2 μ) ∧
      (∀ v, ∫ ω, r ω v ∂μ = 0) ∧
      IndepFun r ε μ ∧
      (∀ a, MemLp (fun ω ↦ ε ω a) 2 μ) ∧
      (∀ a, ∫ ω, ε ω a ∂μ = 0) ∧
      (∀ a b : ↥({0} : Finset (Fin 2)),
        ∫ ω, ε ω a * ε ω b ∂μ = if a = b then (1 : ℝ) ^ 2 else 0) ∧
      (obsDispersionMatrix (residualCovMatrix r μ) ({0} : Finset (Fin 2)) 1).PosDef ∧
      residualCovMatrix r μ 1 0 < 0 ∧
      optLinearPropMatrix (residualCovMatrix r μ) ({0} : Finset (Fin 2)) 1 ≠ 0 := by
  let μB : Measure Bool := (1 / 2 : ENNReal) • (Measure.dirac true + Measure.dirac false)
  have : IsProbabilityMeasure μB := ⟨by
    simp only [μB, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, one_div, one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (a := 2) (by norm_num) (by norm_num)⟩
  let μ : Measure (Bool × Bool) := μB.prod μB
  let r0 : Bool → Fin 2 → ℝ := fun b i ↦
    if i = 0 then (if b then 1 else -1) else (if b then -1 else 1)
  let e0 : Bool → ↥({0} : Finset (Fin 2)) → ℝ := fun b _ ↦ if b then 1 else -1
  let r : Bool × Bool → Fin 2 → ℝ := fun ω ↦ r0 ω.1
  let ε : Bool × Bool → ↥({0} : Finset (Fin 2)) → ℝ := fun ω ↦ e0 ω.2
  have hμB_int : ∀ g : Bool → ℝ, ∫ b, g b ∂μB = (1 / 2 : ℝ) * (g true + g false) := fun g ↦ by
    dsimp only [μB]
    rw [integral_smul_measure,
      integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
      integral_dirac, integral_dirac]
    simp [smul_eq_mul]
  have hfst : ∀ g : Bool → ℝ, ∫ ω, g ω.1 ∂μ = (1 / 2 : ℝ) * (g true + g false) := fun g ↦ by
    rw [← integral_map measurable_fst.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
      Measure.map_fst_prod, measure_univ, one_smul, hμB_int]
  have hsnd : ∀ g : Bool → ℝ, ∫ ω, g ω.2 ∂μ = (1 / 2 : ℝ) * (g true + g false) := fun g ↦ by
    rw [← integral_map measurable_snd.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
      Measure.map_snd_prod, measure_univ, one_smul, hμB_int]
  have hr_lp : ∀ v, MemLp (fun ω ↦ r ω v) 2 μ := fun v ↦
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1 <| Filter.Eventually.of_forall
      fun ω ↦ by fin_cases v <;> simp only [r, r0] <;> split_ifs <;> norm_num
  have hr_mean : ∀ v, ∫ ω, r ω v ∂μ = 0 := fun v ↦ by
    rw [hfst fun b ↦ r0 b v]; fin_cases v <;> simp [r0]
  have hcov10 : residualCovMatrix r μ 1 0 = -1 := by
    rw [residualCovMatrix_eq_secondMoment_of_mean_zero hr_mean, hfst fun b ↦ r0 b 1 * r0 b 0]
    norm_num [r0]
  refine ⟨Bool × Bool, inferInstance, μ, inferInstance, r, ε, hr_lp, hr_mean,
    indepFun_prod Measurable.of_discrete Measurable.of_discrete, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun a ↦ MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1 <|
      Filter.Eventually.of_forall fun ω ↦ by simp only [ε, e0]; split_ifs <;> norm_num
  · exact fun a ↦ by rw [hsnd fun b ↦ e0 b a]; simp [e0]
  · intro a b; rcases Subsingleton.elim a b with rfl
    rw [hsnd fun b ↦ e0 b a * e0 b a]; norm_num [e0]
  · exact posDef_obsDispersionMatrix_of_ne_zero (posSemidef_residualCovMatrix hr_lp) _ one_ne_zero
  · linarith
  · intro hopt0
    let i1 : ↥(({0} : Finset (Fin 2))ᶜ) := ⟨1, by decide⟩
    have h10 : optLinearPropMatrix (residualCovMatrix r μ) ({0} : Finset (Fin 2)) 1 i1
        ⟨0, Finset.mem_singleton_self 0⟩ = 0 := by rw [hopt0, Matrix.zero_apply]
    rw [optLinearPropMatrix_singleton_apply] at h10
    have hV : 0 < residualCovMatrix r μ 0 0 + (1 : ℝ) ^ 2 :=
      add_pos_of_nonneg_of_pos (posSemidef_residualCovMatrix hr_lp).diag_nonneg (by positivity)
    linarith [(optSingleRevealCoeff_eq_zero_iff hV).mp h10]

end NonVacuity

end Papers.arxiv_2610_04989
