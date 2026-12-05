module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Wang, Arnab Ganguly, "Variational
   Smoothing and Inference for SDEs from Sparse Data with Dynamic Neural Flows",
   arXiv:2605.05606 (v1), https://arxiv.org/abs/2605.05606. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio

/-!
# Path-Space Smoothing Posterior, Linear Gaussian Observations, and Variational ELBO

Formalizes Section 2 (Model and problem setup), the beginning of Section 3 (Theorem 1:
variational representation of the log-likelihood and the Evidence Lower Bound), and the
path-space KL decomposition proof in Appendix B of Yu Wang and Arnab Ganguly, *Variational
Smoothing and Inference for SDEs from Sparse Data with Dynamic Neural Flows*
(`arXiv:2605.05606v1`).

## Main declarations

* `Papers.arxiv_2605_05606.PathSpace`: the path space $C([0, T], \mathbb{R}^d)$ of continuous
  trajectories on $[0, T]$ valued in $\mathbb{R}^d$ equipped with its Borel $\sigma$-algebra.
* `Papers.arxiv_2605_05606.linearGaussianObs`,
  `Papers.arxiv_2605_05606.linearGaussianObsDensity`,
  `Papers.arxiv_2605_05606.isotropicGaussianObsDensity`: the linear Gaussian observation model
  $Y(t_m) = G X(t_m) + \varepsilon_m$ and its conditional Gaussian density
  $\rho_{\mathrm{obs}}(y \mid x) = \mathcal{N}_{d_0}(y \mid G x, \Sigma_{\mathrm{noise}})$,
  together with strict positivity, uniform upper bounds, and exact log-density formulas.
* `Papers.arxiv_2605_05606.pathObsLikelihood`,
  `Papers.arxiv_2605_05606.pathLogObsLikelihood`,
  `Papers.arxiv_2605_05606.marginalObsLikelihood`,
  `Papers.arxiv_2605_05606.logLikelihood`,
  `Papers.arxiv_2605_05606.smoothingPosterior`: the discrete-time observation likelihood product
  $\prod_{m=1}^{M_0} \rho_{\mathrm{obs}}(y_m \mid X(t_m))$, log-likelihood function
  $\ell(\kappa \mid \mathbf{y}_{1:M_0})$, and smoothing posterior measure
  $\Pi_{\mathrm{post}}^{(\kappa)}(\cdot \mid \mathbf{y}_{1:M_0})$ on $C([0, T], \mathbb{R}^d)$,
  with its Radon–Nikodym characterization.
* `Papers.arxiv_2605_05606.pathELBO`,
  `Papers.arxiv_2605_05606.admissibleVariationalMeasures`,
  `Papers.arxiv_2605_05606.logLikelihood_eq_toReal_klDiv_add_pathELBO`,
  `Papers.arxiv_2605_05606.pathELBO_le_logLikelihood`,
  `Papers.arxiv_2605_05606.pathELBO_eq_logLikelihood_iff`,
  `Papers.arxiv_2605_05606.pathELBO_smoothingPosterior`,
  `Papers.arxiv_2605_05606.isGreatest_pathELBO`,
  `Papers.arxiv_2605_05606.logLikelihood_eq_sSup_pathELBO`: Theorem 1 and its
  Appendix B proof establishing the exact identity
  $\ell(\kappa \mid \mathbf{y}_{1:M_0}) =
  \mathrm{KL}(Q \,\|\, \Pi_{\mathrm{post}}^{(\kappa)}(\cdot \mid \mathbf{y}_{1:M_0})) +
  \mathrm{ELBO}(Q, \kappa \mid \mathbf{y}_{1:M_0})$, the upper bound
  $\mathrm{ELBO}(Q, \kappa \mid \mathbf{y}_{1:M_0}) \le \ell(\kappa \mid \mathbf{y}_{1:M_0})$,
  unique attainment at $Q^* = \Pi_{\mathrm{post}}^{(\kappa)}(\cdot \mid \mathbf{y}_{1:M_0})$,
  variational supremum identity, compact MLE existence, and exact variational EM monotonicity.

## Source correspondence

* `main.tex` (`arXiv:2605.05606v1`):
  * Section 2, `\label{eq:obs}` (lines 166–170): `linearGaussianObs`,
    `linearGaussianObsDensity`, `isotropicGaussianObsDensity`.
  * Section 2, `\label{eq:prior-post-RN}` and `\label{eq:log-like}` (lines 178–190):
    `pathObsLikelihood`, `pathLogObsLikelihood`, `marginalObsLikelihood`, `logLikelihood`,
    `smoothingPosterior`, `toReal_rnDeriv_smoothingPosterior`, `exists_isMaxOn_logLikelihood`.
  * Section 3, Theorem 1 (`\label{thm:elbo-lower-bound}`, lines 239–285) and Appendix B (Proof
    of Theorem 1, lines 861–873):
    `pathELBO`, `admissibleVariationalMeasures`, `logLikelihood_eq_toReal_klDiv_add_pathELBO`,
    `pathELBO_le_logLikelihood`, `pathELBO_eq_logLikelihood_iff`, `pathELBO_smoothingPosterior`,
    `isGreatest_pathELBO`, `logLikelihood_eq_sSup_pathELBO`,
    `logLikelihood_le_of_variationalEM_step`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` and
`Papers/arxiv_2605_05606/GirsanovDiscretization.lean` for the covariance-exponent discrepancy
between Section 3.2 `\label{eq:elbo-controlled}` and Appendix B `\label{eq:elbo-expression}`).
-/

@[expose] public section

open Filter Finset InformationTheory MeasureTheory Matrix Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2605_05606

/-! ### Section 1: Continuous Trajectory Path Space $C([0, T], \mathbb{R}^d)$ -/

section PathSpace

/-- The trajectory path space $C([0, T], \mathbb{R}^d)$ of continuous paths on the time interval
$[0, T]$ taking values in $\mathbb{R}^d$. -/
abbrev PathSpace (T : ℝ) (d : ℕ) : Type := C(Set.Icc (0 : ℝ) T, Fin d → ℝ)

/-- Pointwise evaluation of a trajectory $X \in C([0, T], \mathbb{R}^d)$ at time
$t \in [0, T]$. -/
def pathEval {T : ℝ} {d : ℕ} (t : Set.Icc (0 : ℝ) T) (X : PathSpace T d) : Fin d → ℝ := X t

/-- Unfolding equation for `pathEval`. -/
theorem pathEval_def {T : ℝ} {d : ℕ} (t : Set.Icc (0 : ℝ) T) :
    pathEval (d := d) t = fun X ↦ X t := rfl

/-- Pointwise evaluation formula for `pathEval`. -/
@[simp, grind =]
theorem pathEval_apply {T : ℝ} {d : ℕ} (t : Set.Icc (0 : ℝ) T) (X : PathSpace T d) :
    pathEval t X = X t := rfl

/-- Continuity of trajectory evaluation $X \mapsto X(t)$ on $C([0, T], \mathbb{R}^d)$. -/
@[fun_prop]
theorem continuous_pathEval {T : ℝ} {d : ℕ} (t : Set.Icc (0 : ℝ) T) :
    Continuous (pathEval (T := T) (d := d) t) :=
  continuous_eval_const t

/-- Borel measurability of trajectory evaluation $X \mapsto X(t)$ on $C([0, T], \mathbb{R}^d)$. -/
@[fun_prop]
theorem measurable_pathEval {T : ℝ} {d : ℕ} (t : Set.Icc (0 : ℝ) T) :
    Measurable (pathEval (T := T) (d := d) t) :=
  ContinuousMap.measurable_eval t

end PathSpace

/-! ### Section 2: Linear Gaussian Observation Model -/

section ObservationModel

variable {d d₀ : ℕ}

/-- Linear Gaussian observation mapping $Y(t_m) = G X(t_m) + \varepsilon_m$. -/
def linearGaussianObs (G : Matrix (Fin d₀) (Fin d) ℝ) (x : Fin d → ℝ) (ε : Fin d₀ → ℝ) :
    Fin d₀ → ℝ :=
  G *ᵥ x + ε

/-- Unfolding equation for `linearGaussianObs`. -/
theorem linearGaussianObs_def (G : Matrix (Fin d₀) (Fin d) ℝ) :
    linearGaussianObs G = fun x ε ↦ G *ᵥ x + ε := rfl

/-- Pointwise evaluation of `linearGaussianObs`. -/
@[simp, grind =]
theorem linearGaussianObs_apply (G : Matrix (Fin d₀) (Fin d) ℝ) (x : Fin d → ℝ)
    (ε : Fin d₀ → ℝ) :
    linearGaussianObs G x ε = G *ᵥ x + ε := rfl

/-- At zero observation noise $\varepsilon = 0$, `linearGaussianObs G x 0` equals the noiseless
linear measurement $G x$. -/
theorem linearGaussianObs_zero_noise (G : Matrix (Fin d₀) (Fin d) ℝ) (x : Fin d → ℝ) :
    linearGaussianObs G x 0 = G *ᵥ x := by
  simp [linearGaussianObs_apply]

/-- The conditional observation density
$$\rho_{\mathrm{obs}}(y \mid x) = \mathcal{N}_{d_0}(y \mid G x, \Sigma_{\mathrm{noise}}) =
(2\pi)^{-d_0 / 2} (\det \Sigma_{\mathrm{noise}})^{-1 / 2}
\exp\!\left(-\frac{1}{2}(y - G x)^\top \Sigma_{\mathrm{noise}}^{-1} (y - G x)\right)$$
for the linear Gaussian observation model. -/
noncomputable def linearGaussianObsDensity (G : Matrix (Fin d₀) (Fin d) ℝ)
    (S_noise : Matrix (Fin d₀) (Fin d₀) ℝ) (y : Fin d₀ → ℝ) (x : Fin d → ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(d₀ : ℝ) / 2) * (S_noise.det) ^ (-(1 / 2 : ℝ)) *
    Real.exp (-(1 / 2 : ℝ) * dotProduct (y - G *ᵥ x) (S_noise⁻¹ *ᵥ (y - G *ᵥ x)))

/-- Unfolding equation for `linearGaussianObsDensity`. -/
theorem linearGaussianObsDensity_def (G : Matrix (Fin d₀) (Fin d) ℝ)
    (S_noise : Matrix (Fin d₀) (Fin d₀) ℝ) :
    linearGaussianObsDensity G S_noise = fun y x ↦
      (2 * Real.pi) ^ (-(d₀ : ℝ) / 2) * (S_noise.det) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(1 / 2 : ℝ) * dotProduct (y - G *ᵥ x) (S_noise⁻¹ *ᵥ (y - G *ᵥ x))) := rfl

/-- Pointwise evaluation of `linearGaussianObsDensity`. -/
@[simp, grind =]
theorem linearGaussianObsDensity_apply (G : Matrix (Fin d₀) (Fin d) ℝ)
    (S_noise : Matrix (Fin d₀) (Fin d₀) ℝ) (y : Fin d₀ → ℝ) (x : Fin d → ℝ) :
    linearGaussianObsDensity G S_noise y x =
      (2 * Real.pi) ^ (-(d₀ : ℝ) / 2) * (S_noise.det) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(1 / 2 : ℝ) * dotProduct (y - G *ᵥ x) (S_noise⁻¹ *ᵥ (y - G *ᵥ x))) := rfl

/-- Continuity of `x ↦ linearGaussianObsDensity G S_noise y x`. -/
@[fun_prop]
theorem continuous_linearGaussianObsDensity (G : Matrix (Fin d₀) (Fin d) ℝ)
    (S_noise : Matrix (Fin d₀) (Fin d₀) ℝ) (y : Fin d₀ → ℝ) :
    Continuous (linearGaussianObsDensity G S_noise y) := by
  rw [linearGaussianObsDensity_def]
  simp only [dotProduct, Matrix.mulVec, Pi.sub_apply]
  fun_prop

/-- Strict positivity of `linearGaussianObsDensity` when $\det \Sigma_{\mathrm{noise}} > 0$. -/
theorem linearGaussianObsDensity_pos (G : Matrix (Fin d₀) (Fin d) ℝ)
    {S_noise : Matrix (Fin d₀) (Fin d₀) ℝ} (hdet : 0 < S_noise.det)
    (y : Fin d₀ → ℝ) (x : Fin d → ℝ) :
    0 < linearGaussianObsDensity G S_noise y x := by
  rw [linearGaussianObsDensity_apply]
  have hpi : 0 < (2 * Real.pi) ^ (-(d₀ : ℝ) / 2) := Real.rpow_pos_of_pos Real.two_pi_pos _
  have hd : 0 < (S_noise.det) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hdet _
  positivity

/-- Uniform upper bound on `linearGaussianObsDensity` when $\det \Sigma_{\mathrm{noise}} > 0$
and $\Sigma_{\mathrm{noise}}^{-1}$ has nonnegative quadratic form. -/
theorem linearGaussianObsDensity_le (G : Matrix (Fin d₀) (Fin d) ℝ)
    {S_noise : Matrix (Fin d₀) (Fin d₀) ℝ} (hdet : 0 < S_noise.det)
    (hpsd : ∀ v : Fin d₀ → ℝ, 0 ≤ dotProduct v (S_noise⁻¹ *ᵥ v))
    (y : Fin d₀ → ℝ) (x : Fin d → ℝ) :
    linearGaussianObsDensity G S_noise y x ≤
      (2 * Real.pi) ^ (-(d₀ : ℝ) / 2) * (S_noise.det) ^ (-(1 / 2 : ℝ)) := by
  rw [linearGaussianObsDensity_apply]
  have hpi : 0 ≤ (2 * Real.pi) ^ (-(d₀ : ℝ) / 2) := (Real.rpow_pos_of_pos Real.two_pi_pos _).le
  have hd : 0 ≤ (S_noise.det) ^ (-(1 / 2 : ℝ)) := (Real.rpow_pos_of_pos hdet _).le
  have hq : -(1 / 2 : ℝ) * dotProduct (y - G *ᵥ x) (S_noise⁻¹ *ᵥ (y - G *ᵥ x)) ≤ 0 := by
    have := hpsd (y - G *ᵥ x)
    linarith
  exact mul_le_of_le_one_right (mul_nonneg hpi hd) (Real.exp_le_one_iff.mpr hq)

/-- Exact logarithm of `linearGaussianObsDensity` when $\det \Sigma_{\mathrm{noise}} > 0$. -/
theorem log_linearGaussianObsDensity (G : Matrix (Fin d₀) (Fin d) ℝ)
    {S_noise : Matrix (Fin d₀) (Fin d₀) ℝ} (hdet : 0 < S_noise.det)
    (y : Fin d₀ → ℝ) (x : Fin d → ℝ) :
    Real.log (linearGaussianObsDensity G S_noise y x) =
      -((d₀ : ℝ) / 2) * Real.log (2 * Real.pi) - (1 / 2 : ℝ) * Real.log S_noise.det -
        (1 / 2 : ℝ) * dotProduct (y - G *ᵥ x) (S_noise⁻¹ *ᵥ (y - G *ᵥ x)) := by
  have hpi_pos : 0 < (2 * Real.pi) ^ (-(d₀ : ℝ) / 2) := Real.rpow_pos_of_pos Real.two_pi_pos _
  have hd_pos : 0 < (S_noise.det) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hdet _
  rw [linearGaussianObsDensity_apply,
    Real.log_mul (mul_pos hpi_pos hd_pos).ne' (Real.exp_pos _).ne',
    Real.log_mul hpi_pos.ne' hd_pos.ne',
    Real.log_rpow Real.two_pi_pos, Real.log_rpow hdet, Real.log_exp]
  ring

/-- The isotropic additive Gaussian observation density
$$\rho_{\mathrm{obs}}(y \mid x) = (2\pi \sigma_{\mathrm{obs}}^2)^{-d / 2}
\exp\!\left(-\frac{1}{2\sigma_{\mathrm{obs}}^2}\sum_{i=1}^d (y_i - x_i)^2\right)$$
corresponding to $y_m = X(t_m) + \varepsilon_m$ with
$\varepsilon_m \sim \mathcal{N}(0, \sigma_{\mathrm{obs}}^2 I_d)$ as used in Section 4 and
Appendix C. -/
noncomputable def isotropicGaussianObsDensity (σ_obs : ℝ) (y x : Fin d → ℝ) : ℝ :=
  (2 * Real.pi * σ_obs ^ 2) ^ (-(d : ℝ) / 2) *
    Real.exp (-(1 / (2 * σ_obs ^ 2)) * ∑ i : Fin d, (y i - x i) ^ 2)

/-- Unfolding equation for `isotropicGaussianObsDensity`. -/
theorem isotropicGaussianObsDensity_def (σ_obs : ℝ) :
    isotropicGaussianObsDensity (d := d) σ_obs = fun y x ↦
      (2 * Real.pi * σ_obs ^ 2) ^ (-(d : ℝ) / 2) *
        Real.exp (-(1 / (2 * σ_obs ^ 2)) * ∑ i : Fin d, (y i - x i) ^ 2) := rfl

/-- Pointwise evaluation of `isotropicGaussianObsDensity`. -/
@[simp, grind =]
theorem isotropicGaussianObsDensity_apply (σ_obs : ℝ) (y x : Fin d → ℝ) :
    isotropicGaussianObsDensity σ_obs y x =
      (2 * Real.pi * σ_obs ^ 2) ^ (-(d : ℝ) / 2) *
        Real.exp (-(1 / (2 * σ_obs ^ 2)) * ∑ i : Fin d, (y i - x i) ^ 2) := rfl

/-- Continuity of `x ↦ isotropicGaussianObsDensity σ_obs y x`. -/
@[fun_prop]
theorem continuous_isotropicGaussianObsDensity (σ_obs : ℝ) (y : Fin d → ℝ) :
    Continuous (isotropicGaussianObsDensity σ_obs y) := by
  rw [isotropicGaussianObsDensity_def]
  fun_prop

/-- Strict positivity of `isotropicGaussianObsDensity` for $\sigma_{\mathrm{obs}} \ne 0$. -/
theorem isotropicGaussianObsDensity_pos {σ_obs : ℝ} (hσ : σ_obs ≠ 0) (y x : Fin d → ℝ) :
    0 < isotropicGaussianObsDensity σ_obs y x := by
  rw [isotropicGaussianObsDensity_apply]
  have hbase : 0 < 2 * Real.pi * σ_obs ^ 2 := mul_pos Real.two_pi_pos (sq_pos_of_ne_zero hσ)
  exact mul_pos (Real.rpow_pos_of_pos hbase _) (Real.exp_pos _)

/-- Uniform upper bound on `isotropicGaussianObsDensity` for $\sigma_{\mathrm{obs}} \ne 0$. -/
theorem isotropicGaussianObsDensity_le {σ_obs : ℝ} (hσ : σ_obs ≠ 0) (y x : Fin d → ℝ) :
    isotropicGaussianObsDensity σ_obs y x ≤ (2 * Real.pi * σ_obs ^ 2) ^ (-(d : ℝ) / 2) := by
  rw [isotropicGaussianObsDensity_apply]
  have hbase : 0 < 2 * Real.pi * σ_obs ^ 2 := mul_pos Real.two_pi_pos (sq_pos_of_ne_zero hσ)
  have hsum : 0 ≤ ∑ i : Fin d, (y i - x i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hσ2 : 0 ≤ 1 / (2 * σ_obs ^ 2) := by positivity
  have hexp : -(1 / (2 * σ_obs ^ 2)) * ∑ i : Fin d, (y i - x i) ^ 2 ≤ 0 := by
    nlinarith
  exact mul_le_of_le_one_right (Real.rpow_pos_of_pos hbase _).le (Real.exp_le_one_iff.mpr hexp)

/-- Exact logarithm of `isotropicGaussianObsDensity` for $\sigma_{\mathrm{obs}} \ne 0$. -/
theorem log_isotropicGaussianObsDensity {σ_obs : ℝ} (hσ : σ_obs ≠ 0) (y x : Fin d → ℝ) :
    Real.log (isotropicGaussianObsDensity σ_obs y x) =
      -((d : ℝ) / 2) * Real.log (2 * Real.pi * σ_obs ^ 2) -
        (1 / (2 * σ_obs ^ 2)) * ∑ i : Fin d, (y i - x i) ^ 2 := by
  have hbase : 0 < 2 * Real.pi * σ_obs ^ 2 := mul_pos Real.two_pi_pos (sq_pos_of_ne_zero hσ)
  have hrpow : 0 < (2 * Real.pi * σ_obs ^ 2) ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos hbase _
  rw [isotropicGaussianObsDensity_apply, Real.log_mul hrpow.ne' (Real.exp_pos _).ne',
    Real.log_rpow hbase, Real.log_exp]
  ring

end ObservationModel

/-! ### Section 3: Path Likelihood, Log-Likelihood, and Smoothing Posterior -/

section SmoothingPosterior

variable {K₀ : Type*} {T : ℝ} {d d₀ M₀ : ℕ}

/-- The discrete-time trajectory observation likelihood
$$L(\mathbf{y}_{1:M_0} \mid X_{[0, T]}) = \prod_{m=1}^{M_0} \rho_{\mathrm{obs}}(y_m \mid X(t_m))$$
for a continuous trajectory $X \in C([0, T], \mathbb{R}^d)$. -/
def pathObsLikelihood (ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ)
    (t : Fin M₀ → Set.Icc (0 : ℝ) T) (y : Fin M₀ → Fin d₀ → ℝ) (X : PathSpace T d) : ℝ :=
  ∏ m : Fin M₀, ρ_obs (y m) (X (t m))

/-- Unfolding equation for `pathObsLikelihood`. -/
theorem pathObsLikelihood_def (ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ)
    (t : Fin M₀ → Set.Icc (0 : ℝ) T) (y : Fin M₀ → Fin d₀ → ℝ) :
    pathObsLikelihood ρ_obs t y = fun X ↦ ∏ m : Fin M₀, ρ_obs (y m) (X (t m)) := rfl

/-- Pointwise evaluation of `pathObsLikelihood`. -/
@[simp, grind =]
theorem pathObsLikelihood_apply (ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ)
    (t : Fin M₀ → Set.Icc (0 : ℝ) T) (y : Fin M₀ → Fin d₀ → ℝ) (X : PathSpace T d) :
    pathObsLikelihood ρ_obs t y X = ∏ m : Fin M₀, ρ_obs (y m) (X (t m)) := rfl

/-- The discrete-time trajectory log-observation likelihood
$$\sum_{m=1}^{M_0} \ln \rho_{\mathrm{obs}}(y_m \mid X(t_m))$$
appearing in the ELBO. -/
noncomputable def pathLogObsLikelihood (ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ)
    (t : Fin M₀ → Set.Icc (0 : ℝ) T) (y : Fin M₀ → Fin d₀ → ℝ) (X : PathSpace T d) : ℝ :=
  ∑ m : Fin M₀, Real.log (ρ_obs (y m) (X (t m)))

/-- Unfolding equation for `pathLogObsLikelihood`. -/
theorem pathLogObsLikelihood_def (ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ)
    (t : Fin M₀ → Set.Icc (0 : ℝ) T) (y : Fin M₀ → Fin d₀ → ℝ) :
    pathLogObsLikelihood ρ_obs t y =
      fun X ↦ ∑ m : Fin M₀, Real.log (ρ_obs (y m) (X (t m))) := rfl

/-- Pointwise evaluation of `pathLogObsLikelihood`. -/
@[simp, grind =]
theorem pathLogObsLikelihood_apply (ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ)
    (t : Fin M₀ → Set.Icc (0 : ℝ) T) (y : Fin M₀ → Fin d₀ → ℝ) (X : PathSpace T d) :
    pathLogObsLikelihood ρ_obs t y X =
      ∑ m : Fin M₀, Real.log (ρ_obs (y m) (X (t m))) := rfl

/-- Strict positivity of `pathObsLikelihood` when each observation density factor is positive. -/
theorem pathObsLikelihood_pos {ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ}
    {t : Fin M₀ → Set.Icc (0 : ℝ) T} {y : Fin M₀ → Fin d₀ → ℝ} {X : PathSpace T d}
    (hpos : ∀ m : Fin M₀, 0 < ρ_obs (y m) (X (t m))) :
    0 < pathObsLikelihood ρ_obs t y X :=
  Finset.prod_pos fun m _ ↦ hpos m

/-- Exponential of `pathLogObsLikelihood` recovers `pathObsLikelihood` when all observation
density factors are strictly positive. -/
theorem exp_pathLogObsLikelihood {ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ}
    {t : Fin M₀ → Set.Icc (0 : ℝ) T} {y : Fin M₀ → Fin d₀ → ℝ} {X : PathSpace T d}
    (hpos : ∀ m : Fin M₀, 0 < ρ_obs (y m) (X (t m))) :
    Real.exp (pathLogObsLikelihood ρ_obs t y X) = pathObsLikelihood ρ_obs t y X := by
  rw [pathLogObsLikelihood_apply, pathObsLikelihood_apply, Real.exp_sum]
  exact Finset.prod_congr rfl fun m _ ↦ Real.exp_log (hpos m)

/-- Logarithm of `pathObsLikelihood` equals `pathLogObsLikelihood` when all observation density
factors are strictly positive. -/
theorem log_pathObsLikelihood {ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ}
    {t : Fin M₀ → Set.Icc (0 : ℝ) T} {y : Fin M₀ → Fin d₀ → ℝ} {X : PathSpace T d}
    (hpos : ∀ m : Fin M₀, 0 < ρ_obs (y m) (X (t m))) :
    Real.log (pathObsLikelihood ρ_obs t y X) = pathLogObsLikelihood ρ_obs t y X := by
  rw [← exp_pathLogObsLikelihood hpos, Real.log_exp]

/-- Continuity of `pathObsLikelihood` when `x ↦ ρ_obs (y m) x` is continuous for each $m$. -/
@[fun_prop]
theorem continuous_pathObsLikelihood {ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ}
    (t : Fin M₀ → Set.Icc (0 : ℝ) T) (y : Fin M₀ → Fin d₀ → ℝ)
    (hcont : ∀ m : Fin M₀, Continuous (ρ_obs (y m))) :
    Continuous (pathObsLikelihood ρ_obs t y) := by
  rw [pathObsLikelihood_def]
  have h : ∀ m : Fin M₀, Continuous (fun X : PathSpace T d ↦ ρ_obs (y m) (X (t m))) :=
    fun m ↦ (hcont m).comp (continuous_eval_const (t m))
  fun_prop

/-- Measurability of `pathObsLikelihood` when `x ↦ ρ_obs (y m) x` is measurable for each $m$. -/
@[fun_prop]
theorem measurable_pathObsLikelihood {ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ}
    (t : Fin M₀ → Set.Icc (0 : ℝ) T) (y : Fin M₀ → Fin d₀ → ℝ)
    (hmeas : ∀ m : Fin M₀, Measurable (ρ_obs (y m))) :
    Measurable (pathObsLikelihood ρ_obs t y) := by
  rw [pathObsLikelihood_def]
  exact Finset.measurable_prod _ fun m _ ↦ (hmeas m).comp (ContinuousMap.measurable_eval (t m))

/-- Measurability of `pathLogObsLikelihood` when `x ↦ ρ_obs (y m) x` is measurable for each $m$. -/
@[fun_prop]
theorem measurable_pathLogObsLikelihood {ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ}
    (t : Fin M₀ → Set.Icc (0 : ℝ) T) (y : Fin M₀ → Fin d₀ → ℝ)
    (hmeas : ∀ m : Fin M₀, Measurable (ρ_obs (y m))) :
    Measurable (pathLogObsLikelihood ρ_obs t y) := by
  rw [pathLogObsLikelihood_def]
  exact Finset.measurable_sum _ fun m _ ↦
    ((hmeas m).comp (ContinuousMap.measurable_eval (t m))).log

/-- The marginal observation likelihood
$$\psi_Y^{(\kappa)}(\mathbf{y}_{1:M_0}) =
\mathbb{E}_\kappa\!\left[\prod_{m=1}^{M_0} \rho_{\mathrm{obs}}(y_m \mid X(t_m))\right]$$
under the prior path measure $\Pi_{\mathrm{pre}}^{(\kappa)}$. -/
noncomputable def marginalObsLikelihood (P_pre : K₀ → Measure (PathSpace T d))
    (ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ)
    (t : Fin M₀ → Set.Icc (0 : ℝ) T) (y : Fin M₀ → Fin d₀ → ℝ) (κ : K₀) : ℝ :=
  ∫ X, pathObsLikelihood ρ_obs t y X ∂(P_pre κ)

/-- Unfolding equation for `marginalObsLikelihood`. -/
theorem marginalObsLikelihood_def (P_pre : K₀ → Measure (PathSpace T d))
    (ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ)
    (t : Fin M₀ → Set.Icc (0 : ℝ) T) (y : Fin M₀ → Fin d₀ → ℝ) (κ : K₀) :
    marginalObsLikelihood P_pre ρ_obs t y κ =
      ∫ X, pathObsLikelihood ρ_obs t y X ∂(P_pre κ) := rfl

/-- The log-likelihood function (`\label{eq:log-like}`, Eq. (4))
$$\ell(\kappa \mid \mathbf{y}_{1:M_0}) =
\ln \mathbb{E}_\kappa\!\left[\prod_{m=1}^{M_0} \rho_{\mathrm{obs}}(y_m \mid X(t_m))\right].$$ -/
noncomputable def logLikelihood (P_pre : K₀ → Measure (PathSpace T d))
    (ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ)
    (t : Fin M₀ → Set.Icc (0 : ℝ) T) (y : Fin M₀ → Fin d₀ → ℝ) (κ : K₀) : ℝ :=
  Real.log (marginalObsLikelihood P_pre ρ_obs t y κ)

/-- Unfolding equation for `logLikelihood`. -/
theorem logLikelihood_def (P_pre : K₀ → Measure (PathSpace T d))
    (ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ)
    (t : Fin M₀ → Set.Icc (0 : ℝ) T) (y : Fin M₀ → Fin d₀ → ℝ) (κ : K₀) :
    logLikelihood P_pre ρ_obs t y κ =
      Real.log (∫ X, pathObsLikelihood ρ_obs t y X ∂(P_pre κ)) := rfl

/-- The smoothing (posterior) distribution $\Pi_{\mathrm{post}}^{(\kappa)}(\cdot \mid
\mathbf{y}_{1:M_0})$ on $C([0, T], \mathbb{R}^d)$, defined via its Radon–Nikodym density
(`\label{eq:prior-post-RN}`, Eq. (3))
$$\frac{\mathrm{d}\Pi_{\mathrm{post}}^{(\kappa)}(\cdot \mid \mathbf{y}_{1:M_0})}
{\mathrm{d}\Pi_{\mathrm{pre}}^{(\kappa)}}(X_{[0, T]}) =
\frac{\prod_{m=1}^{M_0} \rho_{\mathrm{obs}}(y_m \mid X(t_m))}
{e^{\ell(\kappa \mid \mathbf{y}_{1:M_0})}}.$$ -/
noncomputable def smoothingPosterior (P_pre : K₀ → Measure (PathSpace T d))
    (ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ)
    (t : Fin M₀ → Set.Icc (0 : ℝ) T) (y : Fin M₀ → Fin d₀ → ℝ) (κ : K₀) :
    Measure (PathSpace T d) :=
  (P_pre κ).withDensity fun X ↦
    ENNReal.ofReal (pathObsLikelihood ρ_obs t y X /
      Real.exp (logLikelihood P_pre ρ_obs t y κ))

/-- Unfolding equation for `smoothingPosterior`. -/
theorem smoothingPosterior_def (P_pre : K₀ → Measure (PathSpace T d))
    (ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ)
    (t : Fin M₀ → Set.Icc (0 : ℝ) T) (y : Fin M₀ → Fin d₀ → ℝ) (κ : K₀) :
    smoothingPosterior P_pre ρ_obs t y κ =
      (P_pre κ).withDensity fun X ↦
        ENNReal.ofReal (pathObsLikelihood ρ_obs t y X /
          Real.exp (logLikelihood P_pre ρ_obs t y κ)) := rfl

/-- Evaluation of `smoothingPosterior` on a measurable set $\mathcal{A} \subset
C([0, T], \mathbb{R}^d)$. -/
theorem smoothingPosterior_apply (P_pre : K₀ → Measure (PathSpace T d))
    (ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ)
    (t : Fin M₀ → Set.Icc (0 : ℝ) T) (y : Fin M₀ → Fin d₀ → ℝ) (κ : K₀)
    {A : Set (PathSpace T d)} (hA : MeasurableSet A) :
    smoothingPosterior P_pre ρ_obs t y κ A =
      ∫⁻ X in A, ENNReal.ofReal (pathObsLikelihood ρ_obs t y X /
        Real.exp (logLikelihood P_pre ρ_obs t y κ)) ∂(P_pre κ) :=
  withDensity_apply _ hA

/-- Strict positivity of the marginal observation likelihood when `P_pre κ` is nonzero and the
observation density is positive and integrable. -/
theorem marginalObsLikelihood_pos {P_pre : K₀ → Measure (PathSpace T d)}
    {ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ}
    {t : Fin M₀ → Set.Icc (0 : ℝ) T} {y : Fin M₀ → Fin d₀ → ℝ} {κ : K₀}
    [NeZero (P_pre κ)]
    (hpos : ∀ (X : PathSpace T d) (m : Fin M₀), 0 < ρ_obs (y m) (X (t m)))
    (hint : Integrable (pathObsLikelihood ρ_obs t y) (P_pre κ)) :
    0 < marginalObsLikelihood P_pre ρ_obs t y κ := by
  have heq : pathObsLikelihood ρ_obs t y =
      fun X ↦ Real.exp (pathLogObsLikelihood ρ_obs t y X) :=
    funext fun X ↦ (exp_pathLogObsLikelihood (hpos X)).symm
  rw [marginalObsLikelihood_def, heq]
  exact integral_exp_pos (heq ▸ hint)

/-- When the marginal observation likelihood is positive, $e^{\ell(\kappa \mid \mathbf{y}_{1:M_0})}$
equals the marginal observation likelihood $\psi_Y^{(\kappa)}(\mathbf{y}_{1:M_0})$. -/
theorem exp_logLikelihood {P_pre : K₀ → Measure (PathSpace T d)}
    {ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ}
    {t : Fin M₀ → Set.Icc (0 : ℝ) T} {y : Fin M₀ → Fin d₀ → ℝ} {κ : K₀}
    [NeZero (P_pre κ)]
    (hpos : ∀ (X : PathSpace T d) (m : Fin M₀), 0 < ρ_obs (y m) (X (t m)))
    (hint : Integrable (pathObsLikelihood ρ_obs t y) (P_pre κ)) :
    Real.exp (logLikelihood P_pre ρ_obs t y κ) =
      marginalObsLikelihood P_pre ρ_obs t y κ :=
  Real.exp_log (marginalObsLikelihood_pos hpos hint)

/-- **Identification of `smoothingPosterior` as an exponentially tilted measure**: when
$\rho_{\mathrm{obs}}(y_m \mid X(t_m)) > 0$ and the likelihood product is integrable under
$\Pi_{\mathrm{pre}}^{(\kappa)}$, the smoothing posterior coincides with
$(\Pi_{\mathrm{pre}}^{(\kappa)}).\mathrm{tilted}(\sum_{m=1}^{M_0} \ln \rho_{\mathrm{obs}}(y_m \mid
X(t_m)))$. -/
theorem smoothingPosterior_eq_tilted {P_pre : K₀ → Measure (PathSpace T d)}
    {ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ}
    {t : Fin M₀ → Set.Icc (0 : ℝ) T} {y : Fin M₀ → Fin d₀ → ℝ} {κ : K₀}
    [NeZero (P_pre κ)]
    (hpos : ∀ (X : PathSpace T d) (m : Fin M₀), 0 < ρ_obs (y m) (X (t m)))
    (hint : Integrable (pathObsLikelihood ρ_obs t y) (P_pre κ)) :
    smoothingPosterior P_pre ρ_obs t y κ =
      (P_pre κ).tilted (pathLogObsLikelihood ρ_obs t y) := by
  have heq : pathObsLikelihood ρ_obs t y =
      fun X ↦ Real.exp (pathLogObsLikelihood ρ_obs t y X) :=
    funext fun X ↦ (exp_pathLogObsLikelihood (hpos X)).symm
  rw [smoothingPosterior_def, Measure.tilted, exp_logLikelihood hpos hint,
    marginalObsLikelihood_def, heq]

/-- `smoothingPosterior` is a probability measure whenever $\Pi_{\mathrm{pre}}^{(\kappa)}$ is
nonzero, $\rho_{\mathrm{obs}} > 0$, and `pathObsLikelihood` is integrable. -/
theorem isProbabilityMeasure_smoothingPosterior {P_pre : K₀ → Measure (PathSpace T d)}
    {ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ}
    {t : Fin M₀ → Set.Icc (0 : ℝ) T} {y : Fin M₀ → Fin d₀ → ℝ} {κ : K₀}
    [NeZero (P_pre κ)]
    (hpos : ∀ (X : PathSpace T d) (m : Fin M₀), 0 < ρ_obs (y m) (X (t m)))
    (hint : Integrable (pathObsLikelihood ρ_obs t y) (P_pre κ)) :
    IsProbabilityMeasure (smoothingPosterior P_pre ρ_obs t y κ) := by
  have heq : pathObsLikelihood ρ_obs t y =
      fun X ↦ Real.exp (pathLogObsLikelihood ρ_obs t y X) :=
    funext fun X ↦ (exp_pathLogObsLikelihood (hpos X)).symm
  rw [smoothingPosterior_eq_tilted hpos hint]
  exact isProbabilityMeasure_tilted (heq ▸ hint)

/-- `smoothingPosterior` is always absolutely continuous with respect to the prior path measure
$\Pi_{\mathrm{pre}}^{(\kappa)}$. -/
theorem smoothingPosterior_absolutelyContinuous (P_pre : K₀ → Measure (PathSpace T d))
    (ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ)
    (t : Fin M₀ → Set.Icc (0 : ℝ) T) (y : Fin M₀ → Fin d₀ → ℝ) (κ : K₀) :
    smoothingPosterior P_pre ρ_obs t y κ ≪ P_pre κ :=
  withDensity_absolutelyContinuous _ _

/-- When $\rho_{\mathrm{obs}} > 0$ and `pathObsLikelihood` is integrable, the prior path measure
$\Pi_{\mathrm{pre}}^{(\kappa)}$ is also absolutely continuous with respect to
`smoothingPosterior`. -/
theorem absolutelyContinuous_smoothingPosterior {P_pre : K₀ → Measure (PathSpace T d)}
    {ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ}
    {t : Fin M₀ → Set.Icc (0 : ℝ) T} {y : Fin M₀ → Fin d₀ → ℝ} {κ : K₀}
    [NeZero (P_pre κ)]
    (hpos : ∀ (X : PathSpace T d) (m : Fin M₀), 0 < ρ_obs (y m) (X (t m)))
    (hint : Integrable (pathObsLikelihood ρ_obs t y) (P_pre κ)) :
    P_pre κ ≪ smoothingPosterior P_pre ρ_obs t y κ := by
  have heq : pathObsLikelihood ρ_obs t y =
      fun X ↦ Real.exp (pathLogObsLikelihood ρ_obs t y X) :=
    funext fun X ↦ (exp_pathLogObsLikelihood (hpos X)).symm
  rw [smoothingPosterior_eq_tilted hpos hint]
  exact absolutelyContinuous_tilted (heq ▸ hint)

/-- **Radon–Nikodym theorem for the smoothing posterior (`\label{eq:prior-post-RN}`, Eq. (3))**:
under a $\sigma$-finite nonzero prior path measure $\Pi_{\mathrm{pre}}^{(\kappa)}$ with positive
integrable observation likelihood, the Radon–Nikodym derivative of
$\Pi_{\mathrm{post}}^{(\kappa)}(\cdot \mid \mathbf{y}_{1:M_0})$ with respect to
$\Pi_{\mathrm{pre}}^{(\kappa)}$ satisfies
$$\frac{\mathrm{d}\Pi_{\mathrm{post}}^{(\kappa)}(\cdot \mid \mathbf{y}_{1:M_0})}
{\mathrm{d}\Pi_{\mathrm{pre}}^{(\kappa)}}(X) =
\frac{\prod_{m=1}^{M_0} \rho_{\mathrm{obs}}(y_m \mid X(t_m))}
{e^{\ell(\kappa \mid \mathbf{y}_{1:M_0})}}$$
for $\Pi_{\mathrm{pre}}^{(\kappa)}$-almost every path $X \in C([0, T], \mathbb{R}^d)$. -/
theorem toReal_rnDeriv_smoothingPosterior {P_pre : K₀ → Measure (PathSpace T d)}
    {ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ}
    {t : Fin M₀ → Set.Icc (0 : ℝ) T} {y : Fin M₀ → Fin d₀ → ℝ} {κ : K₀}
    [SigmaFinite (P_pre κ)] [NeZero (P_pre κ)]
    (hpos : ∀ (X : PathSpace T d) (m : Fin M₀), 0 < ρ_obs (y m) (X (t m)))
    (hint : Integrable (pathObsLikelihood ρ_obs t y) (P_pre κ)) :
    ∀ᵐ X ∂(P_pre κ),
      ((smoothingPosterior P_pre ρ_obs t y κ).rnDeriv (P_pre κ) X).toReal =
        pathObsLikelihood ρ_obs t y X / Real.exp (logLikelihood P_pre ρ_obs t y κ) := by
  have heq : pathObsLikelihood ρ_obs t y =
      fun X ↦ Real.exp (pathLogObsLikelihood ρ_obs t y X) :=
    funext fun X ↦ (exp_pathLogObsLikelihood (hpos X)).symm
  have hint_exp : Integrable (fun X ↦ Real.exp (pathLogObsLikelihood ρ_obs t y X)) (P_pre κ) :=
    heq ▸ hint
  have hmeas : AEMeasurable (pathLogObsLikelihood ρ_obs t y) (P_pre κ) :=
    aemeasurable_of_aemeasurable_exp hint_exp.1.aemeasurable
  rw [smoothingPosterior_eq_tilted hpos hint]
  filter_upwards [rnDeriv_tilted_left_self hmeas] with X hX
  rw [hX, exp_logLikelihood hpos hint, marginalObsLikelihood_def, heq,
    ENNReal.toReal_ofReal (div_nonneg (Real.exp_nonneg _) (integral_exp_pos hint_exp).le)]

/-- **Existence of a Maximum Likelihood Estimate on a compact parameter space $K_0$**:
when $K_0$ is compact and nonempty and $\kappa \mapsto \ell(\kappa \mid \mathbf{y}_{1:M_0})$ is
continuous on $K_0$, there exists $\hat{\kappa}_{\mathrm{MLE}} \in K_0$ maximizing the
log-likelihood over $K_0$. -/
theorem exists_isMaxOn_logLikelihood [TopologicalSpace K₀] {s : Set K₀}
    (hs_compact : IsCompact s) (hs_nonempty : s.Nonempty)
    (P_pre : K₀ → Measure (PathSpace T d)) (ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ)
    (t : Fin M₀ → Set.Icc (0 : ℝ) T) (y : Fin M₀ → Fin d₀ → ℝ)
    (hcont : ContinuousOn (logLikelihood P_pre ρ_obs t y) s) :
    ∃ κ_mle ∈ s, IsMaxOn (logLikelihood P_pre ρ_obs t y) s κ_mle :=
  hs_compact.exists_isMaxOn hs_nonempty hcont

end SmoothingPosterior

/-! ### Section 4: Theorem 1 — Variational Representation of the Log-Likelihood and ELBO -/

section VariationalELBO

variable {K₀ : Type*} {T : ℝ} {d d₀ M₀ : ℕ}

/-- The Evidence Lower Bound (`\label{eq:elbo-clean}`, Eq. (6))
$$\mathrm{ELBO}(Q, \kappa \mid \mathbf{y}_{1:M_0}) =
\mathbb{E}_Q\!\left[\sum_{m=1}^{M_0} \ln \rho_{\mathrm{obs}}(y_m \mid X(t_m))\right] -
\mathrm{KL}\big(Q \,\|\, \Pi_{\mathrm{pre}}^{(\kappa)}\big)$$
for a probability measure $Q$ on the path space $C([0, T], \mathbb{R}^d)$. -/
noncomputable def pathELBO (P_pre : K₀ → Measure (PathSpace T d))
    (ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ)
    (t : Fin M₀ → Set.Icc (0 : ℝ) T) (y : Fin M₀ → Fin d₀ → ℝ)
    (Q : Measure (PathSpace T d)) (κ : K₀) : ℝ :=
  (∫ X, pathLogObsLikelihood ρ_obs t y X ∂Q) - (klDiv Q (P_pre κ)).toReal

/-- Unfolding equation for `pathELBO`. -/
theorem pathELBO_def (P_pre : K₀ → Measure (PathSpace T d))
    (ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ)
    (t : Fin M₀ → Set.Icc (0 : ℝ) T) (y : Fin M₀ → Fin d₀ → ℝ)
    (Q : Measure (PathSpace T d)) (κ : K₀) :
    pathELBO P_pre ρ_obs t y Q κ =
      (∫ X, pathLogObsLikelihood ρ_obs t y X ∂Q) - (klDiv Q (P_pre κ)).toReal := rfl

/-- The family of admissible variational probability measures $Q \in
\mathcal{P}(C([0, T], \mathbb{R}^d))$ for which the KL divergence
$\mathrm{KL}(Q \,\|\, \Pi_{\mathrm{pre}}^{(\kappa)})$ is finite and the log-observation likelihood
is $Q$-integrable (guarding against `ENNReal.toReal ⊤ = 0`; cf. Section 3, line 286). -/
def admissibleVariationalMeasures (P_pre : K₀ → Measure (PathSpace T d))
    (ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ)
    (t : Fin M₀ → Set.Icc (0 : ℝ) T) (y : Fin M₀ → Fin d₀ → ℝ) (κ : K₀) :
    Set (Measure (PathSpace T d)) :=
  {Q : Measure (PathSpace T d) |
    IsProbabilityMeasure Q ∧
      klDiv Q (P_pre κ) ≠ ∞ ∧
      Integrable (pathLogObsLikelihood ρ_obs t y) Q}

/-- Membership characterization for `admissibleVariationalMeasures`. -/
@[simp, grind =]
theorem mem_admissibleVariationalMeasures_iff (P_pre : K₀ → Measure (PathSpace T d))
    (ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ)
    (t : Fin M₀ → Set.Icc (0 : ℝ) T) (y : Fin M₀ → Fin d₀ → ℝ) (κ : K₀)
    (Q : Measure (PathSpace T d)) :
    Q ∈ admissibleVariationalMeasures P_pre ρ_obs t y κ ↔
      IsProbabilityMeasure Q ∧
        klDiv Q (P_pre κ) ≠ ∞ ∧
        Integrable (pathLogObsLikelihood ρ_obs t y) Q := Iff.rfl

/-- For any $Q \in \mathrm{admissibleVariationalMeasures}$, the KL divergence
$\mathrm{KL}(Q \,\|\, \Pi_{\mathrm{post}}^{(\kappa)}(\cdot \mid \mathbf{y}_{1:M_0}))$ is finite. -/
theorem klDiv_smoothingPosterior_ne_top_of_mem_admissible
    {P_pre : K₀ → Measure (PathSpace T d)} {ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ}
    {t : Fin M₀ → Set.Icc (0 : ℝ) T} {y : Fin M₀ → Fin d₀ → ℝ} {κ : K₀}
    [IsProbabilityMeasure (P_pre κ)]
    (hpos : ∀ (X : PathSpace T d) (m : Fin M₀), 0 < ρ_obs (y m) (X (t m)))
    (hint : Integrable (pathObsLikelihood ρ_obs t y) (P_pre κ))
    {Q : Measure (PathSpace T d)}
    (hQ : Q ∈ admissibleVariationalMeasures P_pre ρ_obs t y κ) :
    klDiv Q (smoothingPosterior P_pre ρ_obs t y κ) ≠ ∞ := by
  rcases hQ with ⟨hQ_prob, hkl_ne_top, hlog_int⟩
  obtain ⟨hQ_ac, hllr_int⟩ := klDiv_ne_top_iff.mp hkl_ne_top
  have heq : pathObsLikelihood ρ_obs t y =
      fun X ↦ Real.exp (pathLogObsLikelihood ρ_obs t y X) :=
    funext fun X ↦ (exp_pathLogObsLikelihood (hpos X)).symm
  have hint_exp : Integrable (fun X ↦ Real.exp (pathLogObsLikelihood ρ_obs t y X)) (P_pre κ) :=
    heq ▸ hint
  rw [smoothingPosterior_eq_tilted hpos hint]
  exact klDiv_ne_top (hQ_ac.trans (absolutelyContinuous_tilted hint_exp))
    (integrable_llr_tilted_right hQ_ac hlog_int hllr_int hint_exp)

/-- **Fundamental KL-ELBO decomposition identity (Appendix B, Proof of Theorem 1, line 870)**:
for any admissible variational probability measure $Q$ on $C([0, T], \mathbb{R}^d)$,
$$\ell(\kappa \mid \mathbf{y}_{1:M_0}) =
\mathrm{KL}\big(Q \,\|\, \Pi_{\mathrm{post}}^{(\kappa)}(\cdot \mid \mathbf{y}_{1:M_0})\big) +
\mathrm{ELBO}(Q, \kappa \mid \mathbf{y}_{1:M_0}).$$ -/
theorem logLikelihood_eq_toReal_klDiv_add_pathELBO
    {P_pre : K₀ → Measure (PathSpace T d)} {ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ}
    {t : Fin M₀ → Set.Icc (0 : ℝ) T} {y : Fin M₀ → Fin d₀ → ℝ} {κ : K₀}
    [IsProbabilityMeasure (P_pre κ)]
    (hpos : ∀ (X : PathSpace T d) (m : Fin M₀), 0 < ρ_obs (y m) (X (t m)))
    (hint : Integrable (pathObsLikelihood ρ_obs t y) (P_pre κ))
    {Q : Measure (PathSpace T d)}
    (hQ : Q ∈ admissibleVariationalMeasures P_pre ρ_obs t y κ) :
    logLikelihood P_pre ρ_obs t y κ =
      (klDiv Q (smoothingPosterior P_pre ρ_obs t y κ)).toReal +
        pathELBO P_pre ρ_obs t y Q κ := by
  rcases hQ with ⟨hQ_prob, hkl_ne_top, hlog_int⟩
  obtain ⟨hQ_ac, hllr_int⟩ := klDiv_ne_top_iff.mp hkl_ne_top
  have heq : pathObsLikelihood ρ_obs t y =
      fun X ↦ Real.exp (pathLogObsLikelihood ρ_obs t y X) :=
    funext fun X ↦ (exp_pathLogObsLikelihood (hpos X)).symm
  have hint_exp : Integrable (fun X ↦ Real.exp (pathLogObsLikelihood ρ_obs t y X)) (P_pre κ) :=
    heq ▸ hint
  have hpost_prob : IsProbabilityMeasure (smoothingPosterior P_pre ρ_obs t y κ) :=
    isProbabilityMeasure_smoothingPosterior hpos hint
  have hQ_post_ac : Q ≪ smoothingPosterior P_pre ρ_obs t y κ :=
    hQ_ac.trans (absolutelyContinuous_smoothingPosterior hpos hint)
  have hllr_post_int :
      Integrable (llr Q (smoothingPosterior P_pre ρ_obs t y κ)) Q := by
    rw [smoothingPosterior_eq_tilted hpos hint]
    exact integrable_llr_tilted_right hQ_ac hlog_int hllr_int hint_exp
  rw [pathELBO_def, toReal_klDiv hQ_ac hllr_int, toReal_klDiv hQ_post_ac hllr_post_int]
  simp only [probReal_univ, add_sub_cancel_right]
  rw [smoothingPosterior_eq_tilted hpos hint,
    integral_llr_tilted_right hQ_ac hlog_int hint_exp hllr_int,
    logLikelihood_def, heq]
  ring

/-- **Theorem 1 (Evidence Lower Bound inequality)**:
for every admissible variational probability measure $Q \in \mathcal{P}(C([0, T], \mathbb{R}^d))$,
$$\mathrm{ELBO}(Q, \kappa \mid \mathbf{y}_{1:M_0}) \le \ell(\kappa \mid \mathbf{y}_{1:M_0}).$$ -/
theorem pathELBO_le_logLikelihood
    {P_pre : K₀ → Measure (PathSpace T d)} {ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ}
    {t : Fin M₀ → Set.Icc (0 : ℝ) T} {y : Fin M₀ → Fin d₀ → ℝ} {κ : K₀}
    [IsProbabilityMeasure (P_pre κ)]
    (hpos : ∀ (X : PathSpace T d) (m : Fin M₀), 0 < ρ_obs (y m) (X (t m)))
    (hint : Integrable (pathObsLikelihood ρ_obs t y) (P_pre κ))
    {Q : Measure (PathSpace T d)}
    (hQ : Q ∈ admissibleVariationalMeasures P_pre ρ_obs t y κ) :
    pathELBO P_pre ρ_obs t y Q κ ≤ logLikelihood P_pre ρ_obs t y κ := by
  rw [logLikelihood_eq_toReal_klDiv_add_pathELBO hpos hint hQ]
  linarith [ENNReal.toReal_nonneg (a := klDiv Q (smoothingPosterior P_pre ρ_obs t y κ))]

/-- **Theorem 1 (Equality characterization in the Evidence Lower Bound)**:
for any admissible variational probability measure $Q \in \mathcal{P}(C([0, T], \mathbb{R}^d))$,
$\mathrm{ELBO}(Q, \kappa \mid \mathbf{y}_{1:M_0}) = \ell(\kappa \mid \mathbf{y}_{1:M_0})$ holds if
and only if $Q = \Pi_{\mathrm{post}}^{(\kappa)}(\cdot \mid \mathbf{y}_{1:M_0})$. -/
theorem pathELBO_eq_logLikelihood_iff
    {P_pre : K₀ → Measure (PathSpace T d)} {ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ}
    {t : Fin M₀ → Set.Icc (0 : ℝ) T} {y : Fin M₀ → Fin d₀ → ℝ} {κ : K₀}
    [IsProbabilityMeasure (P_pre κ)]
    (hpos : ∀ (X : PathSpace T d) (m : Fin M₀), 0 < ρ_obs (y m) (X (t m)))
    (hint : Integrable (pathObsLikelihood ρ_obs t y) (P_pre κ))
    {Q : Measure (PathSpace T d)}
    (hQ : Q ∈ admissibleVariationalMeasures P_pre ρ_obs t y κ) :
    pathELBO P_pre ρ_obs t y Q κ = logLikelihood P_pre ρ_obs t y κ ↔
      Q = smoothingPosterior P_pre ρ_obs t y κ := by
  have hkl_ne_top := klDiv_smoothingPosterior_ne_top_of_mem_admissible hpos hint hQ
  have hQ_prob : IsProbabilityMeasure Q := hQ.1
  have hpost_prob : IsProbabilityMeasure (smoothingPosterior P_pre ρ_obs t y κ) :=
    isProbabilityMeasure_smoothingPosterior hpos hint
  rw [logLikelihood_eq_toReal_klDiv_add_pathELBO hpos hint hQ,
    show (pathELBO P_pre ρ_obs t y Q κ =
      (klDiv Q (smoothingPosterior P_pre ρ_obs t y κ)).toReal +
        pathELBO P_pre ρ_obs t y Q κ) ↔
      (klDiv Q (smoothingPosterior P_pre ρ_obs t y κ)).toReal = 0 by
      constructor <;> intro h <;> linarith,
    ENNReal.toReal_eq_zero_iff, or_iff_left hkl_ne_top, klDiv_eq_zero_iff]

/-- The smoothing posterior $Q^* = \Pi_{\mathrm{post}}^{(\kappa)}(\cdot \mid \mathbf{y}_{1:M_0})$
belongs to `admissibleVariationalMeasures` whenever the log-observation likelihood is integrable
under $\Pi_{\mathrm{post}}^{(\kappa)}(\cdot \mid \mathbf{y}_{1:M_0})$. -/
theorem smoothingPosterior_mem_admissibleVariationalMeasures
    {P_pre : K₀ → Measure (PathSpace T d)} {ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ}
    {t : Fin M₀ → Set.Icc (0 : ℝ) T} {y : Fin M₀ → Fin d₀ → ℝ} {κ : K₀}
    [IsProbabilityMeasure (P_pre κ)]
    (hpos : ∀ (X : PathSpace T d) (m : Fin M₀), 0 < ρ_obs (y m) (X (t m)))
    (hint : Integrable (pathObsLikelihood ρ_obs t y) (P_pre κ))
    (hlog_post : Integrable (pathLogObsLikelihood ρ_obs t y)
      (smoothingPosterior P_pre ρ_obs t y κ)) :
    smoothingPosterior P_pre ρ_obs t y κ ∈
      admissibleVariationalMeasures P_pre ρ_obs t y κ := by
  have hpost_prob : IsProbabilityMeasure (smoothingPosterior P_pre ρ_obs t y κ) :=
    isProbabilityMeasure_smoothingPosterior hpos hint
  have hpost_ac : smoothingPosterior P_pre ρ_obs t y κ ≪ P_pre κ :=
    smoothingPosterior_absolutelyContinuous P_pre ρ_obs t y κ
  have heq : pathObsLikelihood ρ_obs t y =
      fun X ↦ Real.exp (pathLogObsLikelihood ρ_obs t y X) :=
    funext fun X ↦ (exp_pathLogObsLikelihood (hpos X)).symm
  have hint_exp : Integrable (fun X ↦ Real.exp (pathLogObsLikelihood ρ_obs t y X)) (P_pre κ) :=
    heq ▸ hint
  have hllr_ae : llr (smoothingPosterior P_pre ρ_obs t y κ) (P_pre κ) =ᵐ[
      smoothingPosterior P_pre ρ_obs t y κ]
      fun X ↦ pathLogObsLikelihood ρ_obs t y X - logLikelihood P_pre ρ_obs t y κ := by
    refine hpost_ac.ae_le ?_
    rw [smoothingPosterior_eq_tilted hpos hint, logLikelihood_def, heq]
    exact log_rnDeriv_tilted_left_self hint_exp
  have hllr_int : Integrable (llr (smoothingPosterior P_pre ρ_obs t y κ) (P_pre κ))
      (smoothingPosterior P_pre ρ_obs t y κ) :=
    (hlog_post.sub (integrable_const _)).congr hllr_ae.symm
  exact ⟨hpost_prob, klDiv_ne_top hpost_ac hllr_int, hlog_post⟩

/-- **Attainment of the log-likelihood at $Q^* = \Pi_{\mathrm{post}}^{(\kappa)}(\cdot \mid
\mathbf{y}_{1:M_0})$ (`\label{thm:elbo-lower-bound}`, line 258)**:
$$\mathrm{ELBO}\big(\Pi_{\mathrm{post}}^{(\kappa)}(\cdot \mid \mathbf{y}_{1:M_0}), \kappa \mid
\mathbf{y}_{1:M_0}\big) = \ell(\kappa \mid \mathbf{y}_{1:M_0}).$$ -/
theorem pathELBO_smoothingPosterior
    {P_pre : K₀ → Measure (PathSpace T d)} {ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ}
    {t : Fin M₀ → Set.Icc (0 : ℝ) T} {y : Fin M₀ → Fin d₀ → ℝ} {κ : K₀}
    [IsProbabilityMeasure (P_pre κ)]
    (hpos : ∀ (X : PathSpace T d) (m : Fin M₀), 0 < ρ_obs (y m) (X (t m)))
    (hint : Integrable (pathObsLikelihood ρ_obs t y) (P_pre κ))
    (hlog_post : Integrable (pathLogObsLikelihood ρ_obs t y)
      (smoothingPosterior P_pre ρ_obs t y κ)) :
    pathELBO P_pre ρ_obs t y (smoothingPosterior P_pre ρ_obs t y κ) κ =
      logLikelihood P_pre ρ_obs t y κ := by
  have hadm := smoothingPosterior_mem_admissibleVariationalMeasures hpos hint hlog_post
  exact (pathELBO_eq_logLikelihood_iff hpos hint hadm).mpr rfl

/-- **Theorem 1 (Greatest-element variational formulation)**:
$\ell(\kappa \mid \mathbf{y}_{1:M_0})$ is the greatest element of
$\{\mathrm{ELBO}(Q, \kappa \mid \mathbf{y}_{1:M_0}) \mid Q \in \mathcal{A}(\kappa)\}$, attained at
$Q^* = \Pi_{\mathrm{post}}^{(\kappa)}(\cdot \mid \mathbf{y}_{1:M_0})$. -/
theorem isGreatest_pathELBO
    {P_pre : K₀ → Measure (PathSpace T d)} {ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ}
    {t : Fin M₀ → Set.Icc (0 : ℝ) T} {y : Fin M₀ → Fin d₀ → ℝ} {κ : K₀}
    [IsProbabilityMeasure (P_pre κ)]
    (hpos : ∀ (X : PathSpace T d) (m : Fin M₀), 0 < ρ_obs (y m) (X (t m)))
    (hint : Integrable (pathObsLikelihood ρ_obs t y) (P_pre κ))
    (hlog_post : Integrable (pathLogObsLikelihood ρ_obs t y)
      (smoothingPosterior P_pre ρ_obs t y κ)) :
    IsGreatest
      ((fun Q ↦ pathELBO P_pre ρ_obs t y Q κ) ''
        admissibleVariationalMeasures P_pre ρ_obs t y κ)
      (logLikelihood P_pre ρ_obs t y κ) := by
  refine ⟨⟨smoothingPosterior P_pre ρ_obs t y κ,
    smoothingPosterior_mem_admissibleVariationalMeasures hpos hint hlog_post,
    pathELBO_smoothingPosterior hpos hint hlog_post⟩, ?_⟩
  rintro _ ⟨Q, hQ, rfl⟩
  exact pathELBO_le_logLikelihood hpos hint hQ

/-- **Theorem 1 (Variational supremum representation of the log-likelihood, Eq. (5))**:
for any $\kappa \in K_0$,
$$\ell(\kappa \mid \mathbf{y}_{1:M_0}) =
\sup_{Q \in \mathcal{A}(\kappa)} \mathrm{ELBO}(Q, \kappa \mid \mathbf{y}_{1:M_0}).$$ -/
theorem logLikelihood_eq_sSup_pathELBO
    {P_pre : K₀ → Measure (PathSpace T d)} {ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ}
    {t : Fin M₀ → Set.Icc (0 : ℝ) T} {y : Fin M₀ → Fin d₀ → ℝ} {κ : K₀}
    [IsProbabilityMeasure (P_pre κ)]
    (hpos : ∀ (X : PathSpace T d) (m : Fin M₀), 0 < ρ_obs (y m) (X (t m)))
    (hint : Integrable (pathObsLikelihood ρ_obs t y) (P_pre κ))
    (hlog_post : Integrable (pathLogObsLikelihood ρ_obs t y)
      (smoothingPosterior P_pre ρ_obs t y κ)) :
    logLikelihood P_pre ρ_obs t y κ =
      sSup ((fun Q ↦ pathELBO P_pre ρ_obs t y Q κ) ''
        admissibleVariationalMeasures P_pre ρ_obs t y κ) :=
  (isGreatest_pathELBO hpos hint hlog_post).csSup_eq.symm

/-- **Variational EM monotonicity under an exact E-step (Section 3, lines 269–285)**:
if at iteration $i$ the variational distribution is set to the exact posterior
$Q_i = \Pi_{\mathrm{post}}^{(\kappa_i)}(\cdot \mid \mathbf{y}_{1:M_0})$ (E-step) and the next
parameter iterate $\kappa_{i+1}$ improves the ELBO
$\mathrm{ELBO}(Q_i, \kappa_i \mid \mathbf{y}_{1:M_0}) \le
\mathrm{ELBO}(Q_i, \kappa_{i+1} \mid \mathbf{y}_{1:M_0})$ (M-step), then the marginal
log-likelihood is nondecreasing:
$$\ell(\kappa_i \mid \mathbf{y}_{1:M_0}) \le \ell(\kappa_{i+1} \mid \mathbf{y}_{1:M_0}).$$ -/
theorem logLikelihood_le_of_variationalEM_step
    {P_pre : K₀ → Measure (PathSpace T d)} {ρ_obs : (Fin d₀ → ℝ) → (Fin d → ℝ) → ℝ}
    {t : Fin M₀ → Set.Icc (0 : ℝ) T} {y : Fin M₀ → Fin d₀ → ℝ} {κ_i κ_next : K₀}
    [IsProbabilityMeasure (P_pre κ_i)] [IsProbabilityMeasure (P_pre κ_next)]
    (hpos : ∀ (X : PathSpace T d) (m : Fin M₀), 0 < ρ_obs (y m) (X (t m)))
    (hint_i : Integrable (pathObsLikelihood ρ_obs t y) (P_pre κ_i))
    (hint_next : Integrable (pathObsLikelihood ρ_obs t y) (P_pre κ_next))
    (hlog_i : Integrable (pathLogObsLikelihood ρ_obs t y)
      (smoothingPosterior P_pre ρ_obs t y κ_i))
    (hadm_next : smoothingPosterior P_pre ρ_obs t y κ_i ∈
      admissibleVariationalMeasures P_pre ρ_obs t y κ_next)
    (hmstep : pathELBO P_pre ρ_obs t y (smoothingPosterior P_pre ρ_obs t y κ_i) κ_i ≤
      pathELBO P_pre ρ_obs t y (smoothingPosterior P_pre ρ_obs t y κ_i) κ_next) :
    logLikelihood P_pre ρ_obs t y κ_i ≤ logLikelihood P_pre ρ_obs t y κ_next := by
  calc logLikelihood P_pre ρ_obs t y κ_i
      = pathELBO P_pre ρ_obs t y (smoothingPosterior P_pre ρ_obs t y κ_i) κ_i :=
        (pathELBO_smoothingPosterior hpos hint_i hlog_i).symm
    _ ≤ pathELBO P_pre ρ_obs t y (smoothingPosterior P_pre ρ_obs t y κ_i) κ_next := hmstep
    _ ≤ logLikelihood P_pre ρ_obs t y κ_next :=
        pathELBO_le_logLikelihood hpos hint_next hadm_next

end VariationalELBO

/-! ### Section 5: Intended-Domain Non-Vacuity Witness on $C([0, T], \mathbb{R}^2)$ -/

section NonVacuityWitness

/-- **Concrete intended-domain inhabitation and non-vacuity witness for Theorem 1**:
on the 2D continuous trajectory space $C([0, 1], \mathbb{R}^2)$ with a prior path probability
measure supported on the non-constant trajectory $X^{(0)}(t) = (t, 1 - t)$, isotropic Gaussian
observation density $\rho_{\mathrm{obs}}(y \mid x)$ with $\sigma_{\mathrm{obs}} = 0.2$ (as in
Section 4), and observation $y_1 = (1, 0)$ at $t_1 = 1$, all hypotheses of Theorem 1 hold jointly,
the smoothing posterior $\Pi_{\mathrm{post}}$ belongs to the admissible variational family, and
$\mathrm{ELBO}(\Pi_{\mathrm{post}}) = \ell = \sup_Q \mathrm{ELBO}(Q)$. -/
theorem exists_twoDim_pathSpace_variationalELBO_witness :
    ∃ (P_pre : Unit → Measure (PathSpace 1 2))
      (ρ_obs : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ)
      (t : Fin 1 → Set.Icc (0 : ℝ) 1)
      (y : Fin 1 → Fin 2 → ℝ),
      IsProbabilityMeasure (P_pre ()) ∧
        (∀ (X : PathSpace 1 2) (m : Fin 1), 0 < ρ_obs (y m) (X (t m))) ∧
        Integrable (pathObsLikelihood ρ_obs t y) (P_pre ()) ∧
        smoothingPosterior P_pre ρ_obs t y () ∈
          admissibleVariationalMeasures P_pre ρ_obs t y () ∧
        pathELBO P_pre ρ_obs t y (smoothingPosterior P_pre ρ_obs t y ()) () =
          logLikelihood P_pre ρ_obs t y () ∧
        logLikelihood P_pre ρ_obs t y () =
          sSup ((fun Q ↦ pathELBO P_pre ρ_obs t y Q ()) ''
            admissibleVariationalMeasures P_pre ρ_obs t y ()) := by
  let γ₀ : PathSpace 1 2 :=
    ⟨fun s ↦ ![(s : ℝ), 1 - (s : ℝ)], continuous_pi fun i ↦ by fin_cases i <;> fun_prop⟩
  let P_pre : Unit → Measure (PathSpace 1 2) := fun _ ↦ Measure.dirac γ₀
  let ρ_obs : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := isotropicGaussianObsDensity 0.2
  let t : Fin 1 → Set.Icc (0 : ℝ) 1 := fun _ ↦ ⟨1, by norm_num, by norm_num⟩
  let y : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![1, 0]
  have hprob : IsProbabilityMeasure (P_pre ()) := Measure.dirac.isProbabilityMeasure
  have hσ : (0.2 : ℝ) ≠ 0 := by norm_num
  have hpos : ∀ (X : PathSpace 1 2) (m : Fin 1), 0 < ρ_obs (y m) (X (t m)) :=
    fun X m ↦ isotropicGaussianObsDensity_pos hσ (y m) (X (t m))
  have hint : Integrable (pathObsLikelihood ρ_obs t y) (P_pre ()) :=
    integrable_dirac eNorm_lt_top
  have hprod_int : Integrable
      (fun X ↦ Real.exp (pathLogObsLikelihood ρ_obs t y X) • pathLogObsLikelihood ρ_obs t y X)
      (P_pre ()) :=
    integrable_dirac eNorm_lt_top
  have hlog_post : Integrable (pathLogObsLikelihood ρ_obs t y)
      (smoothingPosterior P_pre ρ_obs t y ()) := by
    have heq : pathObsLikelihood ρ_obs t y =
        fun X ↦ Real.exp (pathLogObsLikelihood ρ_obs t y X) :=
      funext fun X ↦ (exp_pathLogObsLikelihood (hpos X)).symm
    rw [smoothingPosterior_eq_tilted hpos hint, integrable_tilted_iff (heq ▸ hint)]
    exact hprod_int
  exact ⟨P_pre, ρ_obs, t, y, hprob, hpos, hint,
    smoothingPosterior_mem_admissibleVariationalMeasures hpos hint hlog_post,
    pathELBO_smoothingPosterior hpos hint hlog_post,
    logLikelihood_eq_sSup_pathELBO hpos hint hlog_post⟩

end NonVacuityWitness

end Papers.arxiv_2605_05606
