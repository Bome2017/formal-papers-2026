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

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Probability.Moments.Covariance

/-!
# Quadratic Residual Propagation Gain and Regret

This module formalizes the residual covariance matrix, observed dispersion matrix, algebraic
quadratic residual propagation gain functional, optimal linear propagation matrix, completion of
the square for propagation regret, normalized regret identities, and single-reveal scalar
specializations from Section 2, Section 6, and Supplement Sections S1.1, S3, and S4 of Robert
Richardson, *When Is a Graph a Covariance? Bayesian Residual Propagation under Covariance
Uncertainty* (`arXiv:2610.04989v1`).

Given target outcomes $g(\omega) \in \mathbb{R}^V$, predictor scores $m(\omega) \in \mathbb{R}^V$,
prediction residual $r(\omega) = g(\omega) - m(\omega)$, and residual covariance matrix
$\Sigma^\star = \mathrm{Cov}(r) = \mathbb{E}[r r^\top] - \mathbb{E}[r]\mathbb{E}[r]^\top$,
revealing noisy residuals $z_S = r_S + \varepsilon$ on a fixed node subset $S \subseteq V$ (with
$U = S^{\mathrm{c}}$ and observation noise variance $\sigma^2$) induces the observed dispersion
matrix $V_S = M_{SS} + \sigma^2 I$. For any linear propagation matrix
$C \in \mathbb{R}^{U \times S}$, the algebraic quadratic propagation gain is
$$2\,\mathrm{tr}(C M_{SU}) - \mathrm{tr}(C V_S C^\top).$$
When $V_S \succ 0$, this quadratic functional is uniquely maximised at
$C^\star = M_{US} V_S^{-1}$, with propagation regret
$$\mathcal{R}(C) = \mathrm{tr}\!\bigl((C - C^\star) V_S (C - C^\star)^\top\bigr)
  = \bigl\|(C - C^\star) V_S^{1/2}\bigr\|_F^2.$$

## Main declarations

* `residualVec`, `residualCovMatrix`: pointwise prediction residual $r = g - m$ and residual
  covariance matrix $\Sigma^\star = \mathrm{Cov}(r)$, with symmetry (`isSymm_residualCovMatrix`),
  positive semidefiniteness (`posSemidef_residualCovMatrix`), and strict diagonal positivity under
  nonzero cross-covariance (`residualCovMatrix_diag_pos_of_ne_zero`,
  `pos_residualCovMatrix_diag_of_ne_zero`).
* `obsResidual`, `obsDispersionMatrix`: observed noisy residuals $z_S = r_S + \varepsilon$ on $S$
  and dispersion matrix $V_S = M_{SS} + \sigma^2 I$, with positive semidefiniteness
  (`posSemidef_obsDispersionMatrix`) and positive definiteness under either $\sigma \neq 0$
  (`posDef_obsDispersionMatrix_of_ne_zero`) or $M \succ 0$ (`posDef_obsDispersionMatrix_of_posDef`).
* `quadraticPropGain`, `optLinearPropMatrix`, `linearPropRegret`: algebraic quadratic trace
  functional, optimal linear propagation matrix $C^\star = M_{US} V_S^{-1}$, and propagation regret
  $\mathcal{R}(C)$.
* `quadraticPropGain_opt`, `linearPropRegret_eq_trace`, `linearPropRegret_eq_frobenius_norm_sq`,
  `quadraticPropGain_le_opt`, `quadraticPropGain_eq_opt_iff`, `quadraticPropGain_lt_opt_of_ne`:
  completion of the square, unique maximisation at $C^\star$, and normalized regret identities
  relative to the zero-propagation baseline (`linearPropRegret_zero_div_self`,
  `linearPropRegret_opt_div_zero`, `linearPropRegret_div_zero_eq_zero_iff`).
* `quadraticSingleRevealGain`, `optSingleRevealCoeff`, `quadraticSingleRevealGain_opt_sub_eq`,
  `quadraticSingleRevealGain_le_opt`, `quadraticSingleRevealGain_eq_opt_iff`,
  `optLinearPropMatrix_singleton_apply`: single-reveal scalar quadratic gain, optimal coefficient
  $c^\star = M_{ia} / (M_{aa} + \sigma^2)$, and singleton entrywise bridge.

## Source correspondence

* `\label{sec:theory}`, `\label{eq:sigdef}` (Section 2, lines 60–72): `residualVec`,
  `residualCovMatrix`, `residualCovMatrix_eq_secondMoment_of_mean_zero`,
  `isSymm_residualCovMatrix`, `posSemidef_residualCovMatrix`,
  `residualCovMatrix_diag_pos_of_ne_zero`, `pos_residualCovMatrix_diag_of_ne_zero`.
* `\label{thm:delta}`, `\label{eq:quad}` (Section 2, lines 87–123; Supplement S1.1, lines
  918–966): `obsResidual`, `obsDispersionMatrix`, `quadraticPropGain`, `optLinearPropMatrix`,
  `linearPropRegret`, `quadraticPropGain_opt`, `linearPropRegret_eq_trace`,
  `linearPropRegret_eq_frobenius_norm_sq`, `linearPropRegret_nonneg`,
  `linearPropRegret_eq_zero_iff`.
* Section 6 plug-in evaluation remark (lines 838–844) and Supplement S3 (lines 1234–1236):
  `quadraticPropGain_le_opt`, `quadraticPropGain_eq_opt_iff`, `quadraticPropGain_lt_opt_of_ne`.
* `\label{sec:action}` Supplement S4 normalized regret (lines 1249–1256):
  `quadraticPropGain_zero`, `linearPropRegret_zero`, `linearPropRegret_zero_eq_zero_iff`,
  `linearPropRegret_zero_pos_of_opt_ne_zero`, `linearPropRegret_zero_div_self`,
  `linearPropRegret_opt_div_zero`, `linearPropRegret_div_zero_eq_zero_iff`.
* `\label{cor:scalar}` (Section 2, lines 134–147; Supplement S1.1, lines 976–981):
  `quadraticSingleRevealGain`, `optSingleRevealCoeff`, `optSingleRevealCoeff_eq_zero_iff`,
  `quadraticSingleRevealGain_opt_sub_eq`, `quadraticSingleRevealGain_le_opt`,
  `quadraticSingleRevealGain_eq_opt_iff`, `optLinearPropMatrix_singleton_apply`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_04989

open MeasureTheory Matrix ProbabilityTheory
open scoped Matrix MatrixOrder ProbabilityTheory

/-! ### 1. Residual Vector and Residual Covariance Matrix -/

section ResidualCov

variable {Ω V : Type*}

/-- Pointwise prediction residual vector $r(\omega) = g(\omega) - m(\omega)$ recording the
difference between target outcomes $g$ and predictor scores $m$. -/
def residualVec (g m : Ω → V → ℝ) (ω : Ω) : V → ℝ :=
  g ω - m ω

/-- Definitional expansion of `residualVec`. -/
theorem residualVec_def (g m : Ω → V → ℝ) (ω : Ω) :
    residualVec g m ω = g ω - m ω :=
  rfl

@[simp, grind =]
theorem residualVec_apply (g m : Ω → V → ℝ) (ω : Ω) (v : V) :
    residualVec g m ω v = g ω v - m ω v :=
  rfl

variable {mΩ : MeasurableSpace Ω}

/-- The residual covariance matrix
$\Sigma^\star_{uv} = \mathbb{E}[r_u r_v] - \mathbb{E}[r_u]\,\mathbb{E}[r_v]$ of a node-indexed
random residual vector $r : \Omega \to V \to \mathbb{R}$ with respect to a measure $\mu$. -/
def residualCovMatrix (r : Ω → V → ℝ) (μ : Measure Ω) : Matrix V V ℝ :=
  Matrix.of fun u v ↦ (∫ ω, r ω u * r ω v ∂μ) - (∫ ω, r ω u ∂μ) * (∫ ω, r ω v ∂μ)

/-- Definitional expansion of `residualCovMatrix`. -/
theorem residualCovMatrix_def (r : Ω → V → ℝ) (μ : Measure Ω) :
    residualCovMatrix r μ =
      Matrix.of fun u v ↦ (∫ ω, r ω u * r ω v ∂μ) - (∫ ω, r ω u ∂μ) * (∫ ω, r ω v ∂μ) :=
  rfl

@[simp, grind =]
theorem residualCovMatrix_apply (r : Ω → V → ℝ) (μ : Measure Ω) (u v : V) :
    residualCovMatrix r μ u v =
      (∫ ω, r ω u * r ω v ∂μ) - (∫ ω, r ω u ∂μ) * (∫ ω, r ω v ∂μ) :=
  rfl

/-- Under a probability measure and square-integrability, each entry of `residualCovMatrix` agrees
with Mathlib's scalar `ProbabilityTheory.covariance`. -/
theorem residualCovMatrix_apply_eq_covariance {r : Ω → V → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hr_lp : ∀ v, MemLp (fun ω ↦ r ω v) 2 μ) (u v : V) :
    residualCovMatrix r μ u v = cov[fun ω ↦ r ω u, fun ω ↦ r ω v; μ] :=
  (covariance_eq_sub (hr_lp u) (hr_lp v)).symm

/-- When every component of $r$ has mean zero, `residualCovMatrix` coincides entrywise with the raw
second-moment matrix $\mathbb{E}[r_u r_v]$. -/
theorem residualCovMatrix_eq_secondMoment_of_mean_zero {r : Ω → V → ℝ} {μ : Measure Ω}
    (hr_mean : ∀ v, ∫ ω, r ω v ∂μ = 0) (u v : V) :
    residualCovMatrix r μ u v = ∫ ω, r ω u * r ω v ∂μ := by
  simp [hr_mean]

/-- Matrix-level form of `residualCovMatrix_eq_secondMoment_of_mean_zero`. -/
theorem residualCovMatrix_eq_of_mean_zero {r : Ω → V → ℝ} {μ : Measure Ω}
    (hr_mean : ∀ v, ∫ ω, r ω v ∂μ = 0) :
    residualCovMatrix r μ = Matrix.of fun u v ↦ ∫ ω, r ω u * r ω v ∂μ := by
  ext u v
  exact residualCovMatrix_eq_secondMoment_of_mean_zero hr_mean u v

/-- The residual covariance matrix is symmetric for every residual field and measure. -/
theorem isSymm_residualCovMatrix (r : Ω → V → ℝ) (μ : Measure Ω) :
    (residualCovMatrix r μ).IsSymm := by
  ext u v
  simp only [transpose_apply, residualCovMatrix_apply, mul_comm (∫ ω, r ω v ∂μ)]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)

@[simp]
theorem transpose_residualCovMatrix (r : Ω → V → ℝ) (μ : Measure Ω) :
    (residualCovMatrix r μ)ᵀ = residualCovMatrix r μ :=
  isSymm_residualCovMatrix r μ

/-- Under a probability measure, if each coordinate $r_v$ belongs to $L^2(\mu)$, the residual
covariance matrix $\mathrm{Cov}(r)$ is positive semidefinite. -/
theorem posSemidef_residualCovMatrix {r : Ω → V → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hr_lp : ∀ v, MemLp (fun ω ↦ r ω v) 2 μ) :
    (residualCovMatrix r μ).PosSemidef := by
  refine ⟨(isHermitian_iff_isSymm (A := residualCovMatrix r μ)).mpr
    (isSymm_residualCovMatrix r μ), fun x ↦ ?_⟩
  let c : V → Ω → ℝ := fun v ω ↦ r ω v - ∫ ω', r ω' v ∂μ
  have hc_lp : ∀ v, MemLp (c v) 2 μ := fun v ↦ (hr_lp v).sub (memLp_const _)
  have hterm_int : ∀ u v, Integrable (fun ω ↦ (x u * c u ω) * (x v * c v ω)) μ := fun u v ↦ by
    have hlin : (fun ω ↦ (x u * c u ω) * (x v * c v ω)) =
        fun ω ↦ (x u * x v) * (c u ω * c v ω) := by ext ω; ring
    rw [hlin]
    exact ((hc_lp u).integrable_mul (hc_lp v)).const_mul _
  have hsum_eq :
      (x.sum fun u xu ↦ x.sum fun v xv ↦ star xu * residualCovMatrix r μ u v * xv) =
        ∫ ω, (x.sum fun u xu ↦ xu * c u ω) ^ 2 ∂μ := by
    simp only [Finsupp.sum, star_trivial, residualCovMatrix_apply_eq_covariance hr_lp, covariance]
    have h_inner : ∀ u ∈ x.support,
        (∑ v ∈ x.support, x u * (∫ ω, c u ω * c v ω ∂μ) * x v) =
          ∫ ω, ∑ v ∈ x.support, (x u * c u ω) * (x v * c v ω) ∂μ := by
      intro u _
      rw [integral_finsetSum _ fun v _ ↦ hterm_int u v]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hlin : (fun ω ↦ (x u * c u ω) * (x v * c v ω)) =
          fun ω ↦ (x u * x v) * (c u ω * c v ω) := by ext ω; ring
      rw [hlin, integral_const_mul]
      ring
    rw [Finset.sum_congr rfl h_inner,
      ← integral_finsetSum _ fun u _ ↦ integrable_finsetSum _ fun v _ ↦ hterm_int u v]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [sq, Finset.sum_mul_sum])
  rw [hsum_eq]
  exact integral_nonneg fun _ ↦ sq_nonneg _

private lemma integral_mul_eq_zero_of_integral_self_eq_zero {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hzero : ∫ ω, f ω * f ω ∂μ = 0) :
    ∫ ω, g ω * f ω ∂μ = 0 := by
  have hae : (fun ω ↦ f ω * f ω) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun ω ↦ mul_self_nonneg (f ω))
      (hf.integrable_mul hf)).mp hzero
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hae] with ω hω
  simp [mul_self_eq_zero.mp hω]

/-- Cauchy–Schwarz consequence for centred square-integrable residuals: if
$\mathrm{Cov}(r)_{ia} \neq 0$, then the diagonal variance $\mathrm{Cov}(r)_{aa}$ is strictly
positive. -/
theorem residualCovMatrix_diag_pos_of_ne_zero {r : Ω → V → ℝ} {μ : Measure Ω}
    (hr_lp : ∀ v, MemLp (fun ω ↦ r ω v) 2 μ) (hr_mean : ∀ v, ∫ ω, r ω v ∂μ = 0)
    {i a : V} (hne : residualCovMatrix r μ i a ≠ 0) :
    0 < residualCovMatrix r μ a a := by
  rw [residualCovMatrix_eq_secondMoment_of_mean_zero hr_mean] at hne ⊢
  exact lt_of_le_of_ne (integral_nonneg fun ω ↦ mul_self_nonneg (r ω a)) fun h0 ↦
    hne (integral_mul_eq_zero_of_integral_self_eq_zero (hr_lp a) h0.symm)

/-- Under a probability measure and square-integrability, any nonzero covariance entry
$\mathrm{Cov}(r)_{ia} \neq 0$ forces $\mathrm{Cov}(r)_{aa} > 0$ without assuming centredness. -/
theorem pos_residualCovMatrix_diag_of_ne_zero {r : Ω → V → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hr_lp : ∀ v, MemLp (fun ω ↦ r ω v) 2 μ)
    {i a : V} (hne : residualCovMatrix r μ i a ≠ 0) :
    0 < residualCovMatrix r μ a a := by
  let c : V → Ω → ℝ := fun v ω ↦ r ω v - ∫ ω', r ω' v ∂μ
  have hc_lp : ∀ v, MemLp (c v) 2 μ := fun v ↦ (hr_lp v).sub (memLp_const _)
  rw [residualCovMatrix_apply_eq_covariance hr_lp, covariance] at hne ⊢
  exact lt_of_le_of_ne (integral_nonneg fun ω ↦ mul_self_nonneg (c a ω)) fun h0 ↦
    hne (integral_mul_eq_zero_of_integral_self_eq_zero (hc_lp a) h0.symm)

end ResidualCov

/-! ### 2. Observed Noisy Residuals, Dispersion Matrix, Quadratic Gain, and Regret -/

section Definitions

/-- Observed noisy residual vector $z_S(\omega) = r_S(\omega) + \varepsilon(\omega)$ on a revealed
subset $S \subseteq V$. -/
def obsResidual {Ω V : Type*} (S : Finset V) (r : Ω → V → ℝ) (ε : Ω → ↥S → ℝ) (ω : Ω) :
    ↥S → ℝ :=
  fun a ↦ r ω a + ε ω a

/-- Definitional expansion of `obsResidual`. -/
theorem obsResidual_def {Ω V : Type*} (S : Finset V) (r : Ω → V → ℝ) (ε : Ω → ↥S → ℝ)
    (ω : Ω) : obsResidual S r ε ω = fun a : ↥S ↦ r ω a + ε ω a :=
  rfl

@[simp, grind =]
theorem obsResidual_apply {Ω V : Type*} (S : Finset V) (r : Ω → V → ℝ) (ε : Ω → ↥S → ℝ)
    (ω : Ω) (a : ↥S) : obsResidual S r ε ω a = r ω a + ε ω a :=
  rfl

/-- Dispersion matrix $V_S = M_{SS} + \sigma^2 I$ of the observed residuals on $S$. -/
def obsDispersionMatrix {V : Type*} [DecidableEq V] (M : Matrix V V ℝ) (S : Finset V) (σ : ℝ) :
    Matrix ↥S ↥S ℝ :=
  M.submatrix Subtype.val Subtype.val + (σ ^ 2) • 1

/-- Definitional expansion of `obsDispersionMatrix`. -/
theorem obsDispersionMatrix_def {V : Type*} [DecidableEq V] (M : Matrix V V ℝ) (S : Finset V)
    (σ : ℝ) :
    obsDispersionMatrix M S σ = M.submatrix Subtype.val Subtype.val + (σ ^ 2) • 1 :=
  rfl

@[simp, grind =]
theorem obsDispersionMatrix_apply {V : Type*} [DecidableEq V] (M : Matrix V V ℝ) (S : Finset V)
    (σ : ℝ) (a b : ↥S) :
    obsDispersionMatrix M S σ a b = M a b + if a = b then σ ^ 2 else 0 := by
  simp [obsDispersionMatrix, Matrix.one_apply]

@[simp]
theorem obsDispersionMatrix_zero {V : Type*} [DecidableEq V] (M : Matrix V V ℝ) (S : Finset V) :
    obsDispersionMatrix M S 0 = M.submatrix Subtype.val Subtype.val := by
  simp [obsDispersionMatrix]

/-- If $M$ is symmetric, then the observed dispersion matrix $V_S = M_{SS} + \sigma^2 I$ is
symmetric. -/
theorem isSymm_obsDispersionMatrix {V : Type*} [DecidableEq V] {M : Matrix V V ℝ}
    (hM : M.IsSymm) (S : Finset V) (σ : ℝ) :
    (obsDispersionMatrix M S σ).IsSymm := by
  ext a b
  simp only [transpose_apply, obsDispersionMatrix_apply, hM.apply b a, eq_comm]

/-- Transpose invariance of `obsDispersionMatrix` for symmetric $M$. -/
theorem transpose_obsDispersionMatrix {V : Type*} [DecidableEq V] {M : Matrix V V ℝ}
    (hM : M.IsSymm) (S : Finset V) (σ : ℝ) :
    (obsDispersionMatrix M S σ)ᵀ = obsDispersionMatrix M S σ :=
  isSymm_obsDispersionMatrix hM S σ

/-- If $M$ is positive semidefinite, then $V_S = M_{SS} + \sigma^2 I$ is positive semidefinite for
every $\sigma \in \mathbb{R}$. -/
theorem posSemidef_obsDispersionMatrix {V : Type*} [DecidableEq V] {M : Matrix V V ℝ}
    (hM : M.PosSemidef) (S : Finset V) (σ : ℝ) :
    (obsDispersionMatrix M S σ).PosSemidef :=
  (hM.submatrix Subtype.val).add (Matrix.PosSemidef.one.smul (sq_nonneg σ))

/-- If $M$ is positive semidefinite and $\sigma \neq 0$, then $V_S = M_{SS} + \sigma^2 I$ is
strictly positive definite. -/
theorem posDef_obsDispersionMatrix_of_ne_zero {V : Type*} [DecidableEq V] {M : Matrix V V ℝ}
    (hM : M.PosSemidef) (S : Finset V) {σ : ℝ} (hσ : σ ≠ 0) :
    (obsDispersionMatrix M S σ).PosDef :=
  Matrix.PosDef.posSemidef_add (hM.submatrix Subtype.val)
    (Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσ))

/-- If $M$ is positive definite, then $V_S = M_{SS} + \sigma^2 I$ is strictly positive definite
for every $\sigma \in \mathbb{R}$. -/
theorem posDef_obsDispersionMatrix_of_posDef {V : Type*} [DecidableEq V] {M : Matrix V V ℝ}
    (hM : M.PosDef) (S : Finset V) (σ : ℝ) :
    (obsDispersionMatrix M S σ).PosDef :=
  (hM.submatrix Subtype.val_injective).add_posSemidef
    (Matrix.PosSemidef.one.smul (sq_nonneg σ))

/-- Algebraic quadratic propagation gain functional
$$2\,\mathrm{tr}(C M_{SU}) - \mathrm{tr}(C V_S C^\top)$$
associated with a matrix $M \in \mathbb{R}^{V \times V}$, revealed set $S \subseteq V$, and noise
scale $\sigma \in \mathbb{R}$. -/
def quadraticPropGain {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (S : Finset V) (σ : ℝ) (C : Matrix ↥(Sᶜ) ↥S ℝ) : ℝ :=
  2 * (C * M.submatrix Subtype.val Subtype.val).trace -
    (C * obsDispersionMatrix M S σ * Cᵀ).trace

/-- Definitional expansion of `quadraticPropGain`. -/
theorem quadraticPropGain_def {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (S : Finset V) (σ : ℝ) (C : Matrix ↥(Sᶜ) ↥S ℝ) :
    quadraticPropGain M S σ C =
      2 * (C * M.submatrix Subtype.val Subtype.val).trace -
        (C * obsDispersionMatrix M S σ * Cᵀ).trace :=
  rfl

@[simp]
theorem quadraticPropGain_zero {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (S : Finset V) (σ : ℝ) :
    quadraticPropGain M S σ 0 = 0 := by
  simp [quadraticPropGain]

/-- Optimal linear propagation matrix $C^\star = M_{US} V_S^{-1}$ mapping observed residuals on
$S$ to predicted residuals on $U = S^{\mathrm{c}}$. -/
def optLinearPropMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (S : Finset V) (σ : ℝ) : Matrix ↥(Sᶜ) ↥S ℝ :=
  M.submatrix Subtype.val Subtype.val * (obsDispersionMatrix M S σ)⁻¹

/-- Definitional expansion of `optLinearPropMatrix`. -/
theorem optLinearPropMatrix_def {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (S : Finset V) (σ : ℝ) :
    optLinearPropMatrix M S σ =
      M.submatrix Subtype.val Subtype.val * (obsDispersionMatrix M S σ)⁻¹ :=
  rfl

@[simp]
theorem optLinearPropMatrix_zero_noise {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (S : Finset V) :
    optLinearPropMatrix M S 0 =
      M.submatrix (Subtype.val : ↥(Sᶜ) → V) (Subtype.val : ↥S → V) *
        (M.submatrix (Subtype.val : ↥S → V) (Subtype.val : ↥S → V))⁻¹ := by
  simp [optLinearPropMatrix]

/-- Propagation regret $\mathcal{R}(C) = \Delta(C^\star; S) - \Delta(C; S)$ measuring the excess
expected squared prediction error of $C$ relative to $C^\star = M_{US} V_S^{-1}$. -/
def linearPropRegret {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (S : Finset V) (σ : ℝ) (C : Matrix ↥(Sᶜ) ↥S ℝ) : ℝ :=
  quadraticPropGain M S σ (optLinearPropMatrix M S σ) - quadraticPropGain M S σ C

/-- Definitional expansion of `linearPropRegret`. -/
theorem linearPropRegret_def {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (S : Finset V) (σ : ℝ) (C : Matrix ↥(Sᶜ) ↥S ℝ) :
    linearPropRegret M S σ C =
      quadraticPropGain M S σ (optLinearPropMatrix M S σ) - quadraticPropGain M S σ C :=
  rfl

@[simp]
theorem linearPropRegret_opt {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (S : Finset V) (σ : ℝ) :
    linearPropRegret M S σ (optLinearPropMatrix M S σ) = 0 :=
  sub_self _

@[simp]
theorem linearPropRegret_zero {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (S : Finset V) (σ : ℝ) :
    linearPropRegret M S σ 0 = quadraticPropGain M S σ (optLinearPropMatrix M S σ) := by
  simp [linearPropRegret]

end Definitions

/-! ### 3. Completion of the Square, Uniqueness, and Normalized Regret -/

section MatrixAlgebra

variable {V : Type*} [Fintype V] [DecidableEq V]

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_eq_trace_mul_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = (A * Aᵀ).trace := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq, abs_mul_abs_self, trace, diag_apply,
    Matrix.mul_apply, transpose_apply]

/-- Right-multiplying `optLinearPropMatrix M S σ` by `obsDispersionMatrix M S σ` recovers the
cross-covariance block $M_{US}$ whenever $V_S \succ 0$. -/
theorem optLinearPropMatrix_mul_obsDispersionMatrix {M : Matrix V V ℝ} {S : Finset V} {σ : ℝ}
    (hVS : (obsDispersionMatrix M S σ).PosDef) :
    optLinearPropMatrix M S σ * obsDispersionMatrix M S σ =
      M.submatrix Subtype.val Subtype.val := by
  have hdet : IsUnit (obsDispersionMatrix M S σ).det := (isUnit_iff_isUnit_det _).mp hVS.isUnit
  rw [optLinearPropMatrix, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]

private lemma trace_mul_submatrix_eq_trace_mul_obsDispersionMatrix {M : Matrix V V ℝ}
    (hM : M.IsSymm) {S : Finset V} {σ : ℝ} (hVS : (obsDispersionMatrix M S σ).PosDef)
    (C : Matrix ↥(Sᶜ) ↥S ℝ) :
    (C * M.submatrix Subtype.val Subtype.val).trace =
      (C * obsDispersionMatrix M S σ * (optLinearPropMatrix M S σ)ᵀ).trace := by
  have hSU : (M.submatrix (Subtype.val : ↥S → V) (Subtype.val : ↥(Sᶜ) → V)) =
      (M.submatrix (Subtype.val : ↥(Sᶜ) → V) (Subtype.val : ↥S → V))ᵀ := by
    ext a i; simp [hM.apply i a]
  rw [hSU, ← optLinearPropMatrix_mul_obsDispersionMatrix hVS, transpose_mul,
    transpose_obsDispersionMatrix hM S σ, Matrix.mul_assoc]

/-- At the optimal linear update $C^\star = M_{US} V_S^{-1}$, the quadratic propagation gain
equals $\mathrm{tr}(C^\star V_S C^{\star\top})$. -/
theorem quadraticPropGain_opt {M : Matrix V V ℝ} (hM : M.IsSymm) {S : Finset V} {σ : ℝ}
    (hVS : (obsDispersionMatrix M S σ).PosDef) :
    quadraticPropGain M S σ (optLinearPropMatrix M S σ) =
      (optLinearPropMatrix M S σ * obsDispersionMatrix M S σ *
        (optLinearPropMatrix M S σ)ᵀ).trace := by
  rw [quadraticPropGain,
    trace_mul_submatrix_eq_trace_mul_obsDispersionMatrix hM hVS (optLinearPropMatrix M S σ)]
  ring

/-- Completion-of-the-square trace identity for propagation regret:
$$\mathcal{R}(C) = \mathrm{tr}\!\bigl((C - C^\star) V_S (C - C^\star)^\top\bigr).$$ -/
theorem linearPropRegret_eq_trace {M : Matrix V V ℝ} (hM : M.IsSymm) {S : Finset V} {σ : ℝ}
    (hVS : (obsDispersionMatrix M S σ).PosDef) (C : Matrix ↥(Sᶜ) ↥S ℝ) :
    linearPropRegret M S σ C =
      ((C - optLinearPropMatrix M S σ) * obsDispersionMatrix M S σ *
        (C - optLinearPropMatrix M S σ)ᵀ).trace := by
  set V_S := obsDispersionMatrix M S σ
  set Cstar := optLinearPropMatrix M S σ
  have hVsymm : V_Sᵀ = V_S := transpose_obsDispersionMatrix hM S σ
  have hcross : (Cstar * V_S * Cᵀ).trace = (C * V_S * Cstarᵀ).trace := by
    rw [← trace_transpose (Cstar * V_S * Cᵀ)]
    simp only [transpose_mul, transpose_transpose, hVsymm, Matrix.mul_assoc]
  rw [linearPropRegret, quadraticPropGain_opt hM hVS, quadraticPropGain,
    trace_mul_submatrix_eq_trace_mul_obsDispersionMatrix hM hVS C]
  have hexpand : (C - Cstar) * V_S * (C - Cstar)ᵀ =
      C * V_S * Cᵀ - C * V_S * Cstarᵀ - Cstar * V_S * Cᵀ + Cstar * V_S * Cstarᵀ := by
    simp only [transpose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
  rw [hexpand, trace_add, trace_sub, trace_sub, hcross]
  ring

open scoped Matrix.Norms.Frobenius in
/-- Weighted Frobenius-norm representation of propagation regret:
$$\mathcal{R}(C) = \bigl\|(C - C^\star) V_S^{1/2}\bigr\|_F^2.$$ -/
theorem linearPropRegret_eq_frobenius_norm_sq {M : Matrix V V ℝ} (hM : M.IsSymm)
    {S : Finset V} {σ : ℝ} (hVS : (obsDispersionMatrix M S σ).PosDef)
    (C : Matrix ↥(Sᶜ) ↥S ℝ) :
    linearPropRegret M S σ C =
      ‖(C - optLinearPropMatrix M S σ) * CFC.sqrt (obsDispersionMatrix M S σ)‖ ^ 2 := by
  set V_S := obsDispersionMatrix M S σ
  set D := C - optLinearPropMatrix M S σ
  set W := CFC.sqrt V_S
  have hW_symm : Wᵀ = W :=
    (isHermitian_iff_isSymm (A := W)).mp (CFC.sqrt_nonneg V_S).posSemidef.isHermitian
  have hW_sq : W * W = V_S := CFC.sqrt_mul_sqrt_self V_S hVS.posSemidef.nonneg
  rw [linearPropRegret_eq_trace hM hVS C, frobenius_norm_sq_eq_trace_mul_transpose]
  congr 1
  calc
    D * V_S * Dᵀ = D * (W * W) * Dᵀ := by rw [hW_sq]
    _ = (D * W) * (Wᵀ * Dᵀ) := by simp only [hW_symm, Matrix.mul_assoc]
    _ = (D * W) * (D * W)ᵀ := by rw [transpose_mul]

/-- Propagation regret is nonnegative for all candidate matrices $C$. -/
theorem linearPropRegret_nonneg {M : Matrix V V ℝ} (hM : M.IsSymm) {S : Finset V} {σ : ℝ}
    (hVS : (obsDispersionMatrix M S σ).PosDef) (C : Matrix ↥(Sᶜ) ↥S ℝ) :
    0 ≤ linearPropRegret M S σ C := by
  let _ := Matrix.frobeniusNormedAddCommGroup (m := ↥(Sᶜ)) (n := ↥S) (α := ℝ)
  rw [linearPropRegret_eq_frobenius_norm_sq hM hVS C]
  exact sq_nonneg _

/-- Propagation regret vanishes if and only if $C = C^\star = M_{US} V_S^{-1}$. -/
theorem linearPropRegret_eq_zero_iff {M : Matrix V V ℝ} (hM : M.IsSymm) {S : Finset V} {σ : ℝ}
    (hVS : (obsDispersionMatrix M S σ).PosDef) {C : Matrix ↥(Sᶜ) ↥S ℝ} :
    linearPropRegret M S σ C = 0 ↔ C = optLinearPropMatrix M S σ := by
  let _ := Matrix.frobeniusNormedAddCommGroup (m := ↥(Sᶜ)) (n := ↥S) (α := ℝ)
  rw [linearPropRegret_eq_frobenius_norm_sq hM hVS C, sq_eq_zero_iff, norm_eq_zero]
  refine ⟨fun hDW ↦ ?_, fun hC ↦ by simp [hC]⟩
  set V_S := obsDispersionMatrix M S σ
  set D := C - optLinearPropMatrix M S σ
  have hDV : D * V_S = 0 := by
    rw [← CFC.sqrt_mul_sqrt_self V_S hVS.posSemidef.nonneg, ← Matrix.mul_assoc, hDW,
      Matrix.zero_mul]
  have hdet : IsUnit V_S.det := (isUnit_iff_isUnit_det _).mp hVS.isUnit
  have hD : D = 0 := by
    rw [← Matrix.mul_one D, ← Matrix.mul_nonsing_inv V_S hdet, ← Matrix.mul_assoc, hDV,
      Matrix.zero_mul]
  exact sub_eq_zero.mp hD

/-- For any symmetric $M$ with $V_S \succ 0$, `optLinearPropMatrix M S σ` maximises
`quadraticPropGain M S σ` over all $C \in \mathbb{R}^{U \times S}$. In particular, evaluating the
quadratic gain at an estimated covariance $\hat\Sigma$ selects the plug-in update
$\hat\Sigma_{US}\hat V_S^{-1}$ by construction. -/
theorem quadraticPropGain_le_opt {M : Matrix V V ℝ} (hM : M.IsSymm) {S : Finset V} {σ : ℝ}
    (hVS : (obsDispersionMatrix M S σ).PosDef) (C : Matrix ↥(Sᶜ) ↥S ℝ) :
    quadraticPropGain M S σ C ≤ quadraticPropGain M S σ (optLinearPropMatrix M S σ) :=
  sub_nonneg.mp (linearPropRegret_nonneg hM hVS C)

/-- Equality `quadraticPropGain M S σ C = quadraticPropGain M S σ (optLinearPropMatrix M S σ)`
holds if and only if $C = M_{US} V_S^{-1}$. -/
theorem quadraticPropGain_eq_opt_iff {M : Matrix V V ℝ} (hM : M.IsSymm) {S : Finset V} {σ : ℝ}
    (hVS : (obsDispersionMatrix M S σ).PosDef) {C : Matrix ↥(Sᶜ) ↥S ℝ} :
    quadraticPropGain M S σ C = quadraticPropGain M S σ (optLinearPropMatrix M S σ) ↔
      C = optLinearPropMatrix M S σ := by
  rw [eq_comm, ← sub_eq_zero]
  exact linearPropRegret_eq_zero_iff hM hVS

/-- Strict optimality of the plug-in update: every $C \neq M_{US} V_S^{-1}$ achieves strictly
smaller `quadraticPropGain`. -/
theorem quadraticPropGain_lt_opt_of_ne {M : Matrix V V ℝ} (hM : M.IsSymm) {S : Finset V}
    {σ : ℝ} (hVS : (obsDispersionMatrix M S σ).PosDef) {C : Matrix ↥(Sᶜ) ↥S ℝ}
    (hC : C ≠ optLinearPropMatrix M S σ) :
    quadraticPropGain M S σ C < quadraticPropGain M S σ (optLinearPropMatrix M S σ) :=
  lt_of_le_of_ne (quadraticPropGain_le_opt hM hVS C)
    (mt (quadraticPropGain_eq_opt_iff hM hVS).mp hC)

/-- The regret $\mathcal{R}(0)$ of refusing to propagate vanishes if and only if the optimal
propagation matrix $C^\star$ is zero (as under the null no-dependence covariance family $M_0$). -/
theorem linearPropRegret_zero_eq_zero_iff {M : Matrix V V ℝ} (hM : M.IsSymm) {S : Finset V}
    {σ : ℝ} (hVS : (obsDispersionMatrix M S σ).PosDef) :
    linearPropRegret M S σ 0 = 0 ↔ optLinearPropMatrix M S σ = 0 :=
  (linearPropRegret_eq_zero_iff hM hVS (C := 0)).trans eq_comm

/-- Whenever $C^\star \neq 0$, the regret $\mathcal{R}(0)$ of refusing to propagate is strictly
positive, so normalizing regret by $\mathcal{R}(0)$ is well-defined without division by zero. -/
theorem linearPropRegret_zero_pos_of_opt_ne_zero {M : Matrix V V ℝ} (hM : M.IsSymm)
    {S : Finset V} {σ : ℝ} (hVS : (obsDispersionMatrix M S σ).PosDef)
    (h_opt : optLinearPropMatrix M S σ ≠ 0) :
    0 < linearPropRegret M S σ 0 :=
  lt_of_le_of_ne (linearPropRegret_nonneg hM hVS 0)
    (Ne.symm (mt (linearPropRegret_zero_eq_zero_iff hM hVS).mp h_opt))

/-- Normalized regret check: on any covariance truth with $C^\star \neq 0$, refusing to propagate
($C = 0$) incurs normalized regret $\mathcal{R}(0) / \mathcal{R}(0) = 1$. -/
theorem linearPropRegret_zero_div_self {M : Matrix V V ℝ} (hM : M.IsSymm) {S : Finset V}
    {σ : ℝ} (hVS : (obsDispersionMatrix M S σ).PosDef)
    (h_opt : optLinearPropMatrix M S σ ≠ 0) :
    linearPropRegret M S σ 0 / linearPropRegret M S σ 0 = 1 :=
  div_self (linearPropRegret_zero_pos_of_opt_ne_zero hM hVS h_opt).ne'

/-- Normalized regret at the oracle propagation matrix $C^\star$ is $0$. -/
theorem linearPropRegret_opt_div_zero (M : Matrix V V ℝ) (S : Finset V) (σ : ℝ) :
    linearPropRegret M S σ (optLinearPropMatrix M S σ) / linearPropRegret M S σ 0 = 0 := by
  simp

/-- When $C^\star \neq 0$, normalized regret $\mathcal{R}(C) / \mathcal{R}(0)$ vanishes if and only
if $C = C^\star$. -/
theorem linearPropRegret_div_zero_eq_zero_iff {M : Matrix V V ℝ} (hM : M.IsSymm)
    {S : Finset V} {σ : ℝ} (hVS : (obsDispersionMatrix M S σ).PosDef)
    (h_opt : optLinearPropMatrix M S σ ≠ 0) {C : Matrix ↥(Sᶜ) ↥S ℝ} :
    linearPropRegret M S σ C / linearPropRegret M S σ 0 = 0 ↔
      C = optLinearPropMatrix M S σ :=
  (div_eq_zero_iff.trans
    (or_iff_left (linearPropRegret_zero_pos_of_opt_ne_zero hM hVS h_opt).ne')).trans
    (linearPropRegret_eq_zero_iff hM hVS (C := C))

end MatrixAlgebra

/-! ### 4. Single-Reveal Scalar Quadratic Gain -/

section SingleReveal

variable {V : Type*}

/-- Scalar quadratic propagation gain $2 c M_{ia} - (M_{aa} + \sigma^2) c^2$ for a single reveal
at $a$ and target node $i$. -/
def quadraticSingleRevealGain (M : Matrix V V ℝ) (σ : ℝ) (a i : V) (c : ℝ) : ℝ :=
  2 * c * M i a - (M a a + σ ^ 2) * c ^ 2

/-- Definitional expansion of `quadraticSingleRevealGain`. -/
theorem quadraticSingleRevealGain_def (M : Matrix V V ℝ) (σ : ℝ) (a i : V) (c : ℝ) :
    quadraticSingleRevealGain M σ a i c = 2 * c * M i a - (M a a + σ ^ 2) * c ^ 2 :=
  rfl

@[simp]
theorem quadraticSingleRevealGain_zero (M : Matrix V V ℝ) (σ : ℝ) (a i : V) :
    quadraticSingleRevealGain M σ a i 0 = 0 := by
  simp [quadraticSingleRevealGain]

/-- Optimal scalar propagation coefficient $c^\star = M_{ia} / (M_{aa} + \sigma^2)$ for a single
revealed node $a$ and target node $i$. -/
def optSingleRevealCoeff (M : Matrix V V ℝ) (σ : ℝ) (a i : V) : ℝ :=
  M i a / (M a a + σ ^ 2)

/-- Definitional expansion of `optSingleRevealCoeff`. -/
theorem optSingleRevealCoeff_def (M : Matrix V V ℝ) (σ : ℝ) (a i : V) :
    optSingleRevealCoeff M σ a i = M i a / (M a a + σ ^ 2) :=
  rfl

/-- When $V = M_{aa} + \sigma^2 > 0$, the optimal single-reveal coefficient $c^\star$ vanishes if
and only if the cross-covariance $M_{ia}$ vanishes. -/
theorem optSingleRevealCoeff_eq_zero_iff {M : Matrix V V ℝ} {σ : ℝ} {a i : V}
    (hV : 0 < M a a + σ ^ 2) :
    optSingleRevealCoeff M σ a i = 0 ↔ M i a = 0 := by
  rw [optSingleRevealCoeff, div_eq_zero_iff]
  simp [hV.ne']

/-- Completion-of-the-square identity for `quadraticSingleRevealGain` whenever
$V = M_{aa} + \sigma^2 \neq 0$. -/
theorem quadraticSingleRevealGain_opt_sub_eq {M : Matrix V V ℝ} {σ : ℝ} {a : V}
    (hV : M a a + σ ^ 2 ≠ 0) (i : V) (c : ℝ) :
    quadraticSingleRevealGain M σ a i (optSingleRevealCoeff M σ a i) -
        quadraticSingleRevealGain M σ a i c =
      (M a a + σ ^ 2) * (c - optSingleRevealCoeff M σ a i) ^ 2 := by
  simp only [quadraticSingleRevealGain, optSingleRevealCoeff]
  field_simp [hV]
  ring

/-- For $V = M_{aa} + \sigma^2 > 0$, `optSingleRevealCoeff M σ a i` maximises
`quadraticSingleRevealGain M σ a i` over $c \in \mathbb{R}$. -/
theorem quadraticSingleRevealGain_le_opt {M : Matrix V V ℝ} {σ : ℝ} {a : V}
    (hV : 0 < M a a + σ ^ 2) (i : V) (c : ℝ) :
    quadraticSingleRevealGain M σ a i c ≤
      quadraticSingleRevealGain M σ a i (optSingleRevealCoeff M σ a i) := by
  have hdiff := quadraticSingleRevealGain_opt_sub_eq hV.ne' i c
  have hnonneg : 0 ≤ (M a a + σ ^ 2) * (c - optSingleRevealCoeff M σ a i) ^ 2 :=
    mul_nonneg hV.le (sq_nonneg _)
  linarith

/-- For $V = M_{aa} + \sigma^2 > 0$, `quadraticSingleRevealGain M σ a i c` attains its maximum if
and only if $c = M_{ia} / (M_{aa} + \sigma^2)$. -/
theorem quadraticSingleRevealGain_eq_opt_iff {M : Matrix V V ℝ} {σ : ℝ} {a i : V}
    (hV : 0 < M a a + σ ^ 2) {c : ℝ} :
    quadraticSingleRevealGain M σ a i c =
        quadraticSingleRevealGain M σ a i (optSingleRevealCoeff M σ a i) ↔
      c = optSingleRevealCoeff M σ a i := by
  have hdiff := quadraticSingleRevealGain_opt_sub_eq hV.ne' i c
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hzero : (M a a + σ ^ 2) * (c - optSingleRevealCoeff M σ a i) ^ 2 = 0 := by linarith
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hzero).resolve_left hV.ne'))

/-- Entrywise bridge between `optLinearPropMatrix` on a singleton reveal $S = \{a\}$ and
`optSingleRevealCoeff`. -/
@[simp]
theorem optLinearPropMatrix_singleton_apply [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (σ : ℝ) (a : V) (i : ↥(({a} : Finset V)ᶜ)) :
    optLinearPropMatrix M ({a} : Finset V) σ i ⟨a, Finset.mem_singleton_self a⟩ =
      optSingleRevealCoeff M σ a i.1 := by
  let aS : ↥({a} : Finset V) := ⟨a, Finset.mem_singleton_self a⟩
  have hdef : (default : ↥({a} : Finset V)) = aS := Subsingleton.elim _ _
  rw [optLinearPropMatrix, Matrix.mul_apply, Fintype.sum_unique]
  have hdet : (obsDispersionMatrix M ({a} : Finset V) σ).det = M a a + σ ^ 2 := by
    rw [det_unique, hdef, obsDispersionMatrix_apply]; simp [aS]
  have hadj : (obsDispersionMatrix M ({a} : Finset V) σ).adjugate default aS = 1 := by
    rw [adjugate_apply, det_unique, ← hdef]; simp
  rw [inv_def, Matrix.smul_apply, hadj, hdet, smul_eq_mul, mul_one, Ring.inverse_eq_inv',
    submatrix_apply, hdef, ← div_eq_mul_inv, optSingleRevealCoeff]

end SingleReveal

end Papers.arxiv_2610_04989
