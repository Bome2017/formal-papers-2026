module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamidreza Behjoo, "The Risk-Sensitive
   Schrödinger Bridge: Is Not a KL Projection", arXiv:2609.27250 (v1),
   https://arxiv.org/abs/2609.27250v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.RiskMeasure
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Probability.Moments.Variance

/-!
# Definitions and Core Calculus for the Risk-Sensitive Schrödinger Bridge

This module formalizes the foundational definitions, differential operators, gauge-invariant
bridge value (Definition 1), hard-constrained risk-sensitive value
and first-order variance–covariance gap, and Donsker–Varadhan inf–sup structure (Remark 1) from
Sections II and III of Hamidreza Behjoo, *The Risk-Sensitive Schrödinger
Bridge Is Not a KL Projection* (`arXiv:2609.27250v1`).
-/

public section

open Filter Topology MeasureTheory ProbabilityTheory InformationTheory
open InnerProductSpace Laplacian Gradient
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

namespace Papers.arxiv_2609_27250

/-! ### Section II: Risk parameter and Cole–Hopf exponent -/

/-- The dual risk parameter $\alpha := 1 - \theta$ (`letter.tex:123`). -/
def riskAlpha (θ : ℝ) : ℝ := 1 - θ

/-- Definitional equality for `riskAlpha`. -/
lemma riskAlpha_def (θ : ℝ) : riskAlpha θ = 1 - θ := by rfl

/-- Pointwise evaluation of `riskAlpha`. -/
@[simp]
lemma riskAlpha_apply (θ : ℝ) : riskAlpha θ = 1 - θ := by rfl

lemma riskAlpha_zero : riskAlpha 0 = 1 := by simp

lemma riskAlpha_pos {θ : ℝ} (hθ : θ < 1) : 0 < riskAlpha θ := by
  simp; linarith

lemma riskAlpha_ne_zero {θ : ℝ} (hθ : θ < 1) : riskAlpha θ ≠ 0 :=
  (riskAlpha_pos hθ).ne'

lemma one_sub_riskAlpha (θ : ℝ) : 1 - riskAlpha θ = θ := by
  simp

/-- The asymmetric factorisation exponent $r(\theta) := (1 - \theta)^{-1}$
(`letter.tex:300`, Proposition 1). -/
noncomputable def coleHopfExponent (θ : ℝ) : ℝ := (1 - θ)⁻¹

/-- Definitional equality for `coleHopfExponent`. -/
lemma coleHopfExponent_def (θ : ℝ) : coleHopfExponent θ = (1 - θ)⁻¹ := by rfl

/-- Pointwise evaluation of `coleHopfExponent`. -/
@[simp]
lemma coleHopfExponent_apply (θ : ℝ) : coleHopfExponent θ = (1 - θ)⁻¹ := by rfl

lemma coleHopfExponent_zero : coleHopfExponent 0 = 1 := by simp

lemma coleHopfExponent_pos {θ : ℝ} (hθ : θ < 1) : 0 < coleHopfExponent θ :=
  inv_pos.mpr (by linarith)

lemma coleHopfExponent_sub_one {θ : ℝ} (hθ : θ < 1) :
    coleHopfExponent θ - 1 = θ / (1 - θ) := by
  have h1 : 1 - θ ≠ 0 := by linarith
  rw [coleHopfExponent_apply, inv_eq_one_div, div_sub_one h1]
  ring

lemma coleHopfExponent_mul_sub_one {θ : ℝ} (hθ : θ < 1) :
    coleHopfExponent θ * (coleHopfExponent θ - 1) = θ / (1 - θ) ^ 2 := by
  have h1 : 1 - θ ≠ 0 := by linarith
  rw [coleHopfExponent_sub_one hθ, coleHopfExponent_apply]
  field_simp [h1]

/-! ### Spatial and temporal differential operators on $\mathbb{R} \times E$ -/

/-- Time partial derivative $\partial_t u(t, x)$ of a space-time function
$u : \mathbb{R} \to E \to \mathbb{R}$. -/
noncomputable def timeDeriv {E : Type*} (u : ℝ → E → ℝ) (t : ℝ) (x : E) : ℝ :=
  deriv (fun s ↦ u s x) t

/-- Definitional equality for `timeDeriv`. -/
lemma timeDeriv_def {E : Type*} (u : ℝ → E → ℝ) (t : ℝ) (x : E) :
    timeDeriv u t x = deriv (fun s ↦ u s x) t := by rfl

/-- Pointwise evaluation of `timeDeriv`. -/
@[simp]
lemma timeDeriv_apply {E : Type*} (u : ℝ → E → ℝ) (t : ℝ) (x : E) :
    timeDeriv u t x = deriv (fun s ↦ u s x) t := by rfl

/-- Spatial gradient $\nabla u(t, x)$ of a space-time function
$u : \mathbb{R} \to E \to \mathbb{R}$. -/
noncomputable def spatialGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (u : ℝ → E → ℝ) (t : ℝ) (x : E) : E :=
  ∇ (u t) x

/-- Definitional equality for `spatialGrad`. -/
lemma spatialGrad_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (u : ℝ → E → ℝ) (t : ℝ) (x : E) :
    spatialGrad u t x = ∇ (u t) x := by rfl

/-- Pointwise evaluation of `spatialGrad`. -/
@[simp]
lemma spatialGrad_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (u : ℝ → E → ℝ) (t : ℝ) (x : E) :
    spatialGrad u t x = ∇ (u t) x := by rfl

/-- Spatial Laplacian $\Delta u(t, x)$ of a space-time function
$u : \mathbb{R} \to E \to \mathbb{R}$. -/
noncomputable def spatialLaplacian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (u : ℝ → E → ℝ) (t : ℝ) (x : E) : ℝ :=
  Δ (u t) x

/-- Definitional equality for `spatialLaplacian`. -/
lemma spatialLaplacian_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (u : ℝ → E → ℝ) (t : ℝ) (x : E) :
    spatialLaplacian u t x = Δ (u t) x := by rfl

/-- Pointwise evaluation of `spatialLaplacian`. -/
@[simp]
lemma spatialLaplacian_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (u : ℝ → E → ℝ) (t : ℝ) (x : E) :
    spatialLaplacian u t x = Δ (u t) x := by rfl

/-- Spatial divergence $\nabla \cdot F(x)$ of a vector field $F : E \to E$ on a finite-dimensional
real inner product space $E$. -/
noncomputable def spatialDiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (F : E → E) (x : E) : ℝ :=
  ∑ i, ⟪fderiv ℝ F x (stdOrthonormalBasis ℝ E i), stdOrthonormalBasis ℝ E i⟫_ℝ

/-- Definitional equality for `spatialDiv`. -/
lemma spatialDiv_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (F : E → E) (x : E) :
    spatialDiv F x =
      ∑ i, ⟪fderiv ℝ F x (stdOrthonormalBasis ℝ E i), stdOrthonormalBasis ℝ E i⟫_ℝ := by rfl

/-- Pointwise evaluation of `spatialDiv`. -/
@[simp]
lemma spatialDiv_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (F : E → E) (x : E) :
    spatialDiv F x =
      ∑ i, ⟪fderiv ℝ F x (stdOrthonormalBasis ℝ E i), stdOrthonormalBasis ℝ E i⟫_ℝ := by rfl

section SpatialCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma spatialDiv_add {F G : E → E} {x : E}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    spatialDiv (fun y ↦ F y + G y) x = spatialDiv F x + spatialDiv G x := by
  simp only [spatialDiv_apply, fderiv_fun_add hF hG, add_apply,
    inner_add_left, Finset.sum_add_distrib]

lemma spatialDiv_sub {F G : E → E} {x : E}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    spatialDiv (fun y ↦ F y - G y) x = spatialDiv F x - spatialDiv G x := by
  simp only [spatialDiv_apply, fderiv_fun_sub hF hG, sub_apply,
    inner_sub_left, Finset.sum_sub_distrib]

/-- Product rule for the spatial divergence of a scalar function times a vector field:
$\nabla \cdot (g F)(x) = \langle \nabla g(x), F(x) \rangle + g(x) (\nabla \cdot F(x))$. -/
theorem spatialDiv_smul {g : E → ℝ} {F : E → E} {x : E}
    (hg : DifferentiableAt ℝ g x) (hF : DifferentiableAt ℝ F x) :
    spatialDiv (fun y ↦ g y • F y) x = ⟪∇ g x, F x⟫_ℝ + g x * spatialDiv F x := by
  rw [spatialDiv_apply, fderiv_fun_smul hg hF]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    inner_add_left, inner_smul_left, RCLike.conj_to_real,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [add_comm]
  congr 1
  have hsum : ∑ i, fderiv ℝ g x (stdOrthonormalBasis ℝ E i) *
      ⟪F x, stdOrthonormalBasis ℝ E i⟫_ℝ = ⟪∇ g x, F x⟫_ℝ := by
    rw [← (stdOrthonormalBasis ℝ E).sum_inner_mul_inner (∇ g x) (F x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_gradient_left, real_inner_comm (stdOrthonormalBasis ℝ E i) (F x)]
  exact hsum

lemma spatialDiv_const_smul (c : ℝ) {F : E → E} {x : E} (hF : DifferentiableAt ℝ F x) :
    spatialDiv (fun y ↦ c • F y) x = c * spatialDiv F x := by
  simpa using spatialDiv_smul (differentiableAt_const c) hF

/-- The divergence of the gradient of a scalar function equals its Laplacian:
$\nabla \cdot (\nabla g)(x) = \Delta g(x)$. -/
theorem spatialDiv_gradient_eq_laplacian (g : E → ℝ) (x : E) :
    spatialDiv (∇ g) x = Δ g x := by
  rw [TauCeti.laplacian_eq_traceL, TauCeti.traceL_apply, spatialDiv_apply]
  have hcomp : fderiv ℝ (∇ g) x =
      (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ g) x) :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.comp_fderiv
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hcomp, ContinuousLinearMap.comp_apply]
  exact InnerProductSpace.toDual_symm_apply

end SpatialCalculus

/-- Spatial logarithmic gradient $\nabla \log \psi(t, x)$ (`letter.tex:286,310`). -/
noncomputable def logGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (ψ : ℝ → E → ℝ) (t : ℝ) (x : E) : E :=
  ∇ (fun y ↦ Real.log (ψ t y)) x

/-- Definitional equality for `logGrad`. -/
lemma logGrad_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (ψ : ℝ → E → ℝ) (t : ℝ) (x : E) :
    logGrad ψ t x = ∇ (fun y ↦ Real.log (ψ t y)) x := by rfl

/-- Pointwise evaluation of `logGrad`. -/
@[simp]
lemma logGrad_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (ψ : ℝ → E → ℝ) (t : ℝ) (x : E) :
    logGrad ψ t x = ∇ (fun y ↦ Real.log (ψ t y)) x := by rfl

/-- For $\psi(t, x) \neq 0$, $\nabla \log \psi(t, x) = \psi(t, x)^{-1} \nabla \psi(t, x)$. -/
theorem logGrad_eq_inv_smul_spatialGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ψ : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hψ : DifferentiableAt ℝ (ψ t) x) (hne : ψ t x ≠ 0) :
    logGrad ψ t x = (ψ t x)⁻¹ • spatialGrad ψ t x := by
  rw [logGrad_apply, spatialGrad_apply]
  have hf : HasFDerivAt (fun y ↦ Real.log (ψ t y)) ((ψ t x)⁻¹ • fderiv ℝ (ψ t) x) x :=
    hψ.hasFDerivAt.log hne
  have hg : HasGradientAt (fun y ↦ Real.log (ψ t y)) ((ψ t x)⁻¹ • ∇ (ψ t) x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul, toDual_gradient]
    exact hf
  exact hg.gradient

/-- Score energy $\mathcal{I}[\psi](t, x) := \|\nabla \log \psi(t, x)\|^2$
(`letter.tex:310,788`). -/
noncomputable def scoreEnergy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (ψ : ℝ → E → ℝ) (t : ℝ) (x : E) : ℝ :=
  ‖logGrad ψ t x‖ ^ 2

/-- Definitional equality for `scoreEnergy`. -/
lemma scoreEnergy_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (ψ : ℝ → E → ℝ) (t : ℝ) (x : E) :
    scoreEnergy ψ t x = ‖logGrad ψ t x‖ ^ 2 := by rfl

/-- Pointwise evaluation of `scoreEnergy`. -/
@[simp]
lemma scoreEnergy_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (ψ : ℝ → E → ℝ) (t : ℝ) (x : E) :
    scoreEnergy ψ t x = ‖logGrad ψ t x‖ ^ 2 := by rfl

lemma scoreEnergy_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (ψ : ℝ → E → ℝ) (t : ℝ) (x : E) :
    0 ≤ scoreEnergy ψ t x := sq_nonneg _

theorem scoreEnergy_eq_div_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ψ : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hψ : DifferentiableAt ℝ (ψ t) x) (hne : ψ t x ≠ 0) :
    scoreEnergy ψ t x = ‖spatialGrad ψ t x‖ ^ 2 / (ψ t x) ^ 2 := by
  rw [scoreEnergy_apply, logGrad_eq_inv_smul_spatialGrad hψ hne, norm_smul, Real.norm_eq_abs,
    abs_inv, mul_pow, inv_pow, sq_abs, inv_mul_eq_div]

/-! ### Problem data and PDE definitions (Sections II and III) -/

/-- Problem data $(f, \kappa, V)$ for the controlled diffusion on $\mathbb{R} \times E$:
drift field $f_t(x)$, scalar diffusivity $\kappa_t$, and potential $V_t(x)$
(`letter.tex:126-135`). -/
structure BridgeProblemData (E : Type*) where
  /-- Uncontrolled drift field $f_t(x)$. -/
  drift : ℝ → E → E
  /-- Scalar diffusivity $\kappa_t$. -/
  diffusivity : ℝ → ℝ
  /-- Running state potential $V_t(x)$. -/
  potential : ℝ → E → ℝ

/-- Effective potential $V_{\mathrm{eff}}(t, x) = V(t, x) + \frac{\kappa_t \theta}{2(1-\theta)^2}
\|\nabla \log \psi(t, x)\|^2$ (`letter.tex:309-310`, `\eqref{eq:Veff}`). -/
noncomputable def effectivePotential {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (D : BridgeProblemData E) (θ : ℝ)
    (ψ : ℝ → E → ℝ) (t : ℝ) (x : E) : ℝ :=
  D.potential t x + D.diffusivity t * θ / (2 * (1 - θ) ^ 2) * scoreEnergy ψ t x

/-- Definitional equality for `effectivePotential`. -/
lemma effectivePotential_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (D : BridgeProblemData E) (θ : ℝ)
    (ψ : ℝ → E → ℝ) (t : ℝ) (x : E) :
    effectivePotential D θ ψ t x =
      D.potential t x + D.diffusivity t * θ / (2 * (1 - θ) ^ 2) * scoreEnergy ψ t x := by rfl

/-- Pointwise evaluation of `effectivePotential`. -/
@[simp]
lemma effectivePotential_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (D : BridgeProblemData E) (θ : ℝ)
    (ψ : ℝ → E → ℝ) (t : ℝ) (x : E) :
    effectivePotential D θ ψ t x =
      D.potential t x + D.diffusivity t * θ / (2 * (1 - θ) ^ 2) * scoreEnergy ψ t x := by rfl

lemma effectivePotential_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (D : BridgeProblemData E)
    (ψ : ℝ → E → ℝ) (t : ℝ) (x : E) :
    effectivePotential D 0 ψ t x = D.potential t x := by
  simp

/-- Pointwise dominance $V_{\mathrm{eff}}(t, x) \ge V(t, x)$ for $\theta \ge 0$ and $\kappa_t \ge 0$
(`letter.tex:324-325`). -/
theorem potential_le_effectivePotential {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (D : BridgeProblemData E) {θ : ℝ}
    (hθ : 0 ≤ θ) (ψ : ℝ → E → ℝ) {t : ℝ} (hκ : 0 ≤ D.diffusivity t) (x : E) :
    D.potential t x ≤ effectivePotential D θ ψ t x := by
  rw [effectivePotential_apply, le_add_iff_nonneg_right]
  exact mul_nonneg (div_nonneg (mul_nonneg hκ hθ) (mul_nonneg zero_le_two (sq_nonneg _)))
    (scoreEnergy_nonneg ψ t x)

/-- Strict dominance $V_{\mathrm{eff}}(t, x) > V(t, x)$ wherever $\theta \in (0, 1)$,
$\kappa_t > 0$, and $\nabla \log \psi(t, x) \neq 0$ (`letter.tex:324-327`). -/
theorem potential_lt_effectivePotential {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (D : BridgeProblemData E) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (ψ : ℝ → E → ℝ) {t : ℝ} (hκ : 0 < D.diffusivity t)
    {x : E} (hgrad : logGrad ψ t x ≠ 0) :
    D.potential t x < effectivePotential D θ ψ t x := by
  rw [effectivePotential_apply, lt_add_iff_pos_right]
  have h1 : 0 < 1 - θ := by linarith
  have h2 : 0 < scoreEnergy ψ t x := by
    rw [scoreEnergy_apply]
    exact sq_pos_of_pos (norm_pos_iff.mpr hgrad)
  positivity

section PDEs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The risk-sensitive Hamilton–Jacobi–Bellman equation (`letter.tex:260-265`, `\eqref{eq:hjb-rs}`):
$-\partial_t S_\theta = V_t + f_t \cdot \nabla S_\theta + \frac{\kappa_t}{2} \Delta S_\theta
- \frac{\kappa_t}{2}(1-\theta)\|\nabla S_\theta\|^2$ with terminal condition
$S_\theta(1, x) = \lambda(x)$. At $\theta = 0$ this is `\eqref{eq:hjb-std}`. -/
def SolvesRiskSensitiveHJB (D : BridgeProblemData E) (θ : ℝ) (lam : E → ℝ)
    (S : ℝ → E → ℝ) : Prop :=
  (∀ t x, -timeDeriv S t x =
    D.potential t x + ⟪D.drift t x, spatialGrad S t x⟫_ℝ +
      D.diffusivity t / 2 * spatialLaplacian S t x -
      D.diffusivity t / 2 * (1 - θ) * ‖spatialGrad S t x‖ ^ 2) ∧
  (∀ x, S 1 x = lam x)

/-- Definitional equality for `SolvesRiskSensitiveHJB`. -/
lemma solvesRiskSensitiveHJB_def (D : BridgeProblemData E) (θ : ℝ) (lam : E → ℝ)
    (S : ℝ → E → ℝ) :
    SolvesRiskSensitiveHJB D θ lam S =
      ((∀ t x, -timeDeriv S t x =
        D.potential t x + ⟪D.drift t x, spatialGrad S t x⟫_ℝ +
          D.diffusivity t / 2 * spatialLaplacian S t x -
          D.diffusivity t / 2 * (1 - θ) * ‖spatialGrad S t x‖ ^ 2) ∧
      (∀ x, S 1 x = lam x)) := by rfl

/-- Standard ($\theta = 0$) HJB equation (`letter.tex:143-148`, `\eqref{eq:hjb-std}`). -/
def SolvesStandardHJB (D : BridgeProblemData E) (lam : E → ℝ) (S₀ : ℝ → E → ℝ) : Prop :=
  SolvesRiskSensitiveHJB D 0 lam S₀

/-- Definitional equality for `SolvesStandardHJB`. -/
lemma solvesStandardHJB_def (D : BridgeProblemData E) (lam : E → ℝ) (S₀ : ℝ → E → ℝ) :
    SolvesStandardHJB D lam S₀ = SolvesRiskSensitiveHJB D 0 lam S₀ := by rfl

/-- The linearised backward Cole–Hopf PDE (`letter.tex:276-281`, `\eqref{eq:psi-rs}`):
$-\partial_t \psi_t + (1-\theta) V_t \psi_t =
f_t \cdot \nabla \psi_t + \frac{\kappa_t}{2} \Delta \psi_t$
with terminal condition $\psi(1, x) = e^{-(1-\theta)\lambda(x)}$. At $\theta = 0$ this is
`\eqref{eq:psi-bwd}`. -/
def SolvesBackwardColeHopfPDE (D : BridgeProblemData E) (θ : ℝ) (lam : E → ℝ)
    (ψ : ℝ → E → ℝ) : Prop :=
  (∀ t x, -timeDeriv ψ t x + (1 - θ) * D.potential t x * ψ t x =
    ⟪D.drift t x, spatialGrad ψ t x⟫_ℝ + D.diffusivity t / 2 * spatialLaplacian ψ t x) ∧
  (∀ x, ψ 1 x = Real.exp (-(1 - θ) * lam x))

/-- Definitional equality for `SolvesBackwardColeHopfPDE`. -/
lemma solvesBackwardColeHopfPDE_def (D : BridgeProblemData E) (θ : ℝ) (lam : E → ℝ)
    (ψ : ℝ → E → ℝ) :
    SolvesBackwardColeHopfPDE D θ lam ψ =
      ((∀ t x, -timeDeriv ψ t x + (1 - θ) * D.potential t x * ψ t x =
        ⟪D.drift t x, spatialGrad ψ t x⟫_ℝ + D.diffusivity t / 2 * spatialLaplacian ψ t x) ∧
      (∀ x, ψ 1 x = Real.exp (-(1 - θ) * lam x))) := by rfl

/-- Closed linear forward equation for $\varphi$ under the effective potential $V_{\mathrm{eff}}$
(`letter.tex:304-312`, `\eqref{eq:G-fwd}`). At $\theta = 0$ this is `\eqref{eq:phi-fwd}`. -/
def SolvesForwardEffectivePDE (D : BridgeProblemData E) (θ : ℝ)
    (ψ φ : ℝ → E → ℝ) : Prop :=
  ∀ t x, timeDeriv φ t x =
    -spatialDiv (fun y ↦ φ t y • D.drift t y) x +
      D.diffusivity t / 2 * spatialLaplacian φ t x -
      effectivePotential D θ ψ t x * φ t x

/-- Definitional equality for `SolvesForwardEffectivePDE`. -/
lemma solvesForwardEffectivePDE_def (D : BridgeProblemData E) (θ : ℝ)
    (ψ φ : ℝ → E → ℝ) :
    SolvesForwardEffectivePDE D θ ψ φ =
      (∀ t x, timeDeriv φ t x =
        -spatialDiv (fun y ↦ φ t y • D.drift t y) x +
          D.diffusivity t / 2 * spatialLaplacian φ t x -
          effectivePotential D θ ψ t x * φ t x) := by rfl

/-- Fokker–Planck equation for a controlled density $p(t, x)$ under Markov control $u_t(x)$:
$\partial_t p = -\nabla \cdot ((f_t + u_t) p) + \frac{\kappa_t}{2} \Delta p$
(`letter.tex:290-292`). -/
def SolvesControlledFokkerPlanck (D : BridgeProblemData E) (u : ℝ → E → E)
    (p : ℝ → E → ℝ) : Prop :=
  ∀ t x, timeDeriv p t x =
    -spatialDiv (fun y ↦ p t y • (D.drift t y + u t y)) x +
      D.diffusivity t / 2 * spatialLaplacian p t x

/-- Definitional equality for `SolvesControlledFokkerPlanck`. -/
lemma solvesControlledFokkerPlanck_def (D : BridgeProblemData E) (u : ℝ → E → E)
    (p : ℝ → E → ℝ) :
    SolvesControlledFokkerPlanck D u p =
      (∀ t x, timeDeriv p t x =
        -spatialDiv (fun y ↦ p t y • (D.drift t y + u t y)) x +
          D.diffusivity t / 2 * spatialLaplacian p t x) := by rfl

end PDEs

/-- Optimal feedback control $u_t^*(x) = \frac{\kappa_t}{1-\theta} \nabla \log \psi_t(x)$
(`letter.tex:285-286`, `\eqref{eq:u-star}`). -/
noncomputable def optimalFeedbackControl {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (D : BridgeProblemData E) (θ : ℝ)
    (ψ : ℝ → E → ℝ) (t : ℝ) (x : E) : E :=
  (D.diffusivity t / (1 - θ)) • logGrad ψ t x

/-- Definitional equality for `optimalFeedbackControl`. -/
lemma optimalFeedbackControl_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (D : BridgeProblemData E) (θ : ℝ)
    (ψ : ℝ → E → ℝ) (t : ℝ) (x : E) :
    optimalFeedbackControl D θ ψ t x = (D.diffusivity t / (1 - θ)) • logGrad ψ t x := by rfl

/-- Pointwise evaluation of `optimalFeedbackControl`. -/
@[simp]
lemma optimalFeedbackControl_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (D : BridgeProblemData E) (θ : ℝ)
    (ψ : ℝ → E → ℝ) (t : ℝ) (x : E) :
    optimalFeedbackControl D θ ψ t x = (D.diffusivity t / (1 - θ)) • logGrad ψ t x := by rfl

/-- Generalised power ansatz $p(t, x) = \varphi(t, x) \psi(t, x)^r$ (`letter.tex:316`). -/
noncomputable def powerFactorDensity {E : Type*} (r : ℝ) (φ ψ : ℝ → E → ℝ)
    (t : ℝ) (x : E) : ℝ :=
  φ t x * (ψ t x) ^ r

/-- Definitional equality for `powerFactorDensity`. -/
lemma powerFactorDensity_def {E : Type*} (r : ℝ) (φ ψ : ℝ → E → ℝ) (t : ℝ) (x : E) :
    powerFactorDensity r φ ψ t x = φ t x * (ψ t x) ^ r := by rfl

/-- Pointwise evaluation of `powerFactorDensity`. -/
@[simp]
lemma powerFactorDensity_apply {E : Type*} (r : ℝ) (φ ψ : ℝ → E → ℝ) (t : ℝ) (x : E) :
    powerFactorDensity r φ ψ t x = φ t x * (ψ t x) ^ r := by rfl

/-- Asymmetric factorisation density $p^*(t, x) = \varphi(t, x) \psi(t, x)^{1/(1-\theta)}$
(`letter.tex:299-300`, `\eqref{eq:factor-rs}`). -/
noncomputable def asymmetricFactorDensity {E : Type*} (θ : ℝ) (φ ψ : ℝ → E → ℝ)
    (t : ℝ) (x : E) : ℝ :=
  powerFactorDensity (coleHopfExponent θ) φ ψ t x

/-- Definitional equality for `asymmetricFactorDensity`. -/
lemma asymmetricFactorDensity_def {E : Type*} (θ : ℝ) (φ ψ : ℝ → E → ℝ) (t : ℝ) (x : E) :
    asymmetricFactorDensity θ φ ψ t x = φ t x * (ψ t x) ^ ((1 - θ)⁻¹) := by rfl

/-- Pointwise evaluation of `asymmetricFactorDensity`. -/
@[simp]
lemma asymmetricFactorDensity_apply {E : Type*} (θ : ℝ) (φ ψ : ℝ → E → ℝ) (t : ℝ) (x : E) :
    asymmetricFactorDensity θ φ ψ t x = φ t x * (ψ t x) ^ ((1 - θ)⁻¹) := by rfl

/-- At $\theta = 0$, the asymmetric factorisation reduces to the symmetric factorisation
$p^*(t, x) = \varphi(t, x) \psi(t, x)$ (`letter.tex:163,335-337`). -/
lemma asymmetricFactorDensity_zero {E : Type*} (φ ψ : ℝ → E → ℝ) (t : ℝ) (x : E) :
    asymmetricFactorDensity 0 φ ψ t x = φ t x * ψ t x := by
  simp

/-- Terminal coupling $\varphi(1, x) \psi(1, x)^{1/(1-\theta)} = \mu_1(x)$
(`letter.tex:330-332`, `\eqref{eq:Psi1}`). -/
def SatisfiesTerminalCoupling {E : Type*} (θ : ℝ) (φ ψ : ℝ → E → ℝ) (μ₁ : E → ℝ) : Prop :=
  ∀ x, asymmetricFactorDensity θ φ ψ 1 x = μ₁ x

/-- Definitional equality for `SatisfiesTerminalCoupling`. -/
lemma satisfiesTerminalCoupling_def {E : Type*} (θ : ℝ) (φ ψ : ℝ → E → ℝ) (μ₁ : E → ℝ) :
    SatisfiesTerminalCoupling θ φ ψ μ₁ =
      (∀ x, asymmetricFactorDensity θ φ ψ 1 x = μ₁ x) := by rfl

/-- Equivalently, under the terminal boundary condition $\psi(1, x) = e^{-(1-\theta)\lambda^*(x)}$,
the terminal coupling `\eqref{eq:Psi1}` reads $\varphi(1, x) e^{-\lambda^*(x)} = \mu_1(x)$
and is blind to shifting $\psi$ and $\varphi$ by complementary constant gauges
(`letter.tex:189-191,333-335`). -/
theorem terminalCoupling_iff_exp_neg_multiplier {E : Type*} {θ : ℝ} (hθ : θ < 1)
    {φ ψ : ℝ → E → ℝ} {lamStar μ₁ : E → ℝ}
    (hψ1 : ∀ x, ψ 1 x = Real.exp (-(1 - θ) * lamStar x)) :
    SatisfiesTerminalCoupling θ φ ψ μ₁ ↔
      ∀ x, φ 1 x * Real.exp (-lamStar x) = μ₁ x := by
  have h1 : 1 - θ ≠ 0 := by linarith
  simp only [satisfiesTerminalCoupling_def, asymmetricFactorDensity_apply, hψ1,
    ← Real.exp_mul]
  refine forall_congr' fun x ↦ ?_
  have hexp : -(1 - θ) * lamStar x * (1 - θ)⁻¹ = -lamStar x := by
    field_simp [h1]
  rw [hexp]

/-! ### Section III-A: Gauge-invariant bridge value (Definition 1) -/

/-- Shift-equivariance of a soft value functional $S_\theta(\lambda + c) = S_\theta(\lambda) + c$
(`letter.tex:188-189`). -/
def IsShiftEquivariant {X : Type*} (S : (X → ℝ) → ℝ) : Prop :=
  ∀ (lam : X → ℝ) (c : ℝ), S (fun x ↦ lam x + c) = S lam + c

/-- Definitional equality for `IsShiftEquivariant`. -/
lemma isShiftEquivariant_def {X : Type*} (S : (X → ℝ) → ℝ) :
    IsShiftEquivariant S =
      (∀ (lam : X → ℝ) (c : ℝ), S (fun x ↦ lam x + c) = S lam + c) := by rfl

/-- Soft risk-sensitive objective (`letter.tex:174-179`, `\eqref{eq:rs-obj}`), expressed in terms
of `ProbabilityTheory.entropicRisk` over a family of controlled path laws $P^u$ and path costs
$K^u$. -/
noncomputable def softRiskObjective {Ω X U : Type*} [MeasurableSpace Ω]
    (P : U → Measure Ω) (K : U → Ω → ℝ) (X₁ : Ω → X) (θ : ℝ) (lam : X → ℝ) : ℝ :=
  ⨅ u : U, ProbabilityTheory.entropicRisk (P u) θ (fun ω ↦ K u ω + lam (X₁ ω))

/-- Definitional equality for `softRiskObjective`. -/
lemma softRiskObjective_def {Ω X U : Type*} [MeasurableSpace Ω]
    (P : U → Measure Ω) (K : U → Ω → ℝ) (X₁ : Ω → X) (θ : ℝ) (lam : X → ℝ) :
    softRiskObjective P K X₁ θ lam =
      ⨅ u : U, ProbabilityTheory.entropicRisk (P u) θ (fun ω ↦ K u ω + lam (X₁ ω)) := by rfl

/-- Pointwise evaluation of `softRiskObjective`. -/
@[simp]
lemma softRiskObjective_apply {Ω X U : Type*} [MeasurableSpace Ω]
    (P : U → Measure Ω) (K : U → Ω → ℝ) (X₁ : Ω → X) (θ : ℝ) (lam : X → ℝ) :
    softRiskObjective P K X₁ θ lam =
      ⨅ u : U, ProbabilityTheory.entropicRisk (P u) θ (fun ω ↦ K u ω + lam (X₁ ω)) := by rfl

/-- Shift-equivariance of `ProbabilityTheory.entropicRisk` for any constant shift $c \in \mathbb{R}$
when $\theta \neq 0$ and $\int e^{\theta Z} \, dP > 0$. -/
theorem entropicRisk_add_const_of_integral_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {θ : ℝ} (hθ : θ ≠ 0)
    {Z : Ω → ℝ} (hpos : 0 < ∫ ω, Real.exp (θ * Z ω) ∂P) (c : ℝ) :
    ProbabilityTheory.entropicRisk P θ (fun ω ↦ Z ω + c) =
      ProbabilityTheory.entropicRisk P θ Z + c := by
  rw [ProbabilityTheory.entropicRisk_apply, ProbabilityTheory.entropicRisk_apply]
  have hrew : (fun ω ↦ Real.exp (θ * (Z ω + c))) =
      fun ω ↦ Real.exp (θ * Z ω) * Real.exp (θ * c) := by
    ext ω; rw [mul_add, Real.exp_add]
  rw [hrew, integral_mul_const, Real.log_mul hpos.ne' (Real.exp_pos _).ne', Real.log_exp,
    mul_add, inv_mul_cancel_left₀ hθ]

/-- **Definition 1 (`\label{def:bridge-value}` — Bridge value, `letter.tex:194-205`)**:
The gauge-invariant risk-sensitive bridge value
$J_\theta(\mu_0 \to \mu_1) := S_\theta(\lambda^*) - \langle \lambda^*, \mu_1 \rangle$. -/
noncomputable def bridgeValue {X : Type*} [MeasurableSpace X]
    (S_θ : (X → ℝ) → ℝ) (μ₁ : Measure X) (lamStar : X → ℝ) : ℝ :=
  S_θ lamStar - ∫ x, lamStar x ∂μ₁

/-- Definitional equality for `bridgeValue`. -/
lemma bridgeValue_def {X : Type*} [MeasurableSpace X]
    (S_θ : (X → ℝ) → ℝ) (μ₁ : Measure X) (lamStar : X → ℝ) :
    bridgeValue S_θ μ₁ lamStar = S_θ lamStar - ∫ x, lamStar x ∂μ₁ := by rfl

/-- Pointwise evaluation of `bridgeValue`. -/
@[simp]
lemma bridgeValue_apply {X : Type*} [MeasurableSpace X]
    (S_θ : (X → ℝ) → ℝ) (μ₁ : Measure X) (lamStar : X → ℝ) :
    bridgeValue S_θ μ₁ lamStar = S_θ lamStar - ∫ x, lamStar x ∂μ₁ := by rfl

/-- **Gauge invariance of the bridge value** (`letter.tex:190-205`, Definition 1):
if $S_\theta$ is shift-equivariant and $\mu_1$ is a probability measure, then
$J_\theta$ depends only on the multiplier coset $\lambda^* + \mathbb{R}$. -/
theorem bridgeValue_add_const {X : Type*} [MeasurableSpace X]
    {S_θ : (X → ℝ) → ℝ} (hS : IsShiftEquivariant S_θ)
    (μ₁ : Measure X) [IsProbabilityMeasure μ₁] {lamStar : X → ℝ}
    (hlam : Integrable lamStar μ₁) (c : ℝ) :
    bridgeValue S_θ μ₁ (fun x ↦ lamStar x + c) = bridgeValue S_θ μ₁ lamStar := by
  rw [bridgeValue_apply, bridgeValue_apply, hS lamStar c,
    integral_add hlam (integrable_const c), integral_const, Measure.real,
    measure_univ, ENNReal.toReal_one, one_smul]
  ring

/-- Under the centred gauge $\langle \lambda^*, \mu_1 \rangle = 0$, the bridge value equals
$S_\theta(\lambda^*)$ (`letter.tex:202-204`, Definition 1). -/
theorem bridgeValue_eq_of_integral_zero {X : Type*} [MeasurableSpace X]
    (S_θ : (X → ℝ) → ℝ) (μ₁ : Measure X)
    {lamStar : X → ℝ} (h0 : ∫ x, lamStar x ∂μ₁ = 0) :
    bridgeValue S_θ μ₁ lamStar = S_θ lamStar := by
  rw [bridgeValue_apply, h0, sub_zero]

/-- Centred gauge representative $\lambda_0^*(x) := \lambda^*(x) - \langle \lambda^*, \mu_1 \rangle$
in the coset $\lambda^* + \mathbb{R}$, satisfying $\langle \lambda_0^*, \mu_1 \rangle = 0$ and
$S_\theta(\lambda_0^*) = J_\theta$ (`letter.tex:202-205`). -/
theorem exists_gauge_fixed_representative {X : Type*} [MeasurableSpace X]
    {S_θ : (X → ℝ) → ℝ} (hS : IsShiftEquivariant S_θ)
    (μ₁ : Measure X) [IsProbabilityMeasure μ₁] {lamStar : X → ℝ}
    (hlam : Integrable lamStar μ₁) :
    ∃ c : ℝ, (∫ x, (lamStar x + c) ∂μ₁ = 0) ∧
      S_θ (fun x ↦ lamStar x + c) = bridgeValue S_θ μ₁ lamStar := by
  refine ⟨-(∫ x, lamStar x ∂μ₁), ?_, ?_⟩
  · rw [integral_add hlam (integrable_const _), integral_const, Measure.real,
      measure_univ, ENNReal.toReal_one, one_smul, add_neg_cancel]
  · rw [hS, bridgeValue_apply, sub_eq_add_neg]

/-! ### Section III-B: Hard value, first-order gap, and Donsker–Varadhan inf–sup -/

/-- Hard-constrained risk-sensitive control value $\mathcal{J}_\theta(\mu_0 \to \mu_1)$
(`letter.tex:222-228`, `\eqref{eq:hard-rs}`). -/
noncomputable def hardRiskValue {Ω X U : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : U → Measure Ω) (K : U → Ω → ℝ)
    (X₀ X₁ : Ω → X) (μ₀ μ₁ : Measure X) (θ : ℝ) : ℝ :=
  ⨅ u : {u : U // (P u).map X₀ = μ₀ ∧ (P u).map X₁ = μ₁},
    ProbabilityTheory.entropicRisk (P u.1) θ (K u.1)

/-- Definitional equality for `hardRiskValue`. -/
lemma hardRiskValue_def {Ω X U : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : U → Measure Ω) (K : U → Ω → ℝ)
    (X₀ X₁ : Ω → X) (μ₀ μ₁ : Measure X) (θ : ℝ) :
    hardRiskValue P K X₀ X₁ μ₀ μ₁ θ =
      ⨅ u : {u : U // (P u).map X₀ = μ₀ ∧ (P u).map X₁ = μ₁},
        ProbabilityTheory.entropicRisk (P u.1) θ (K u.1) := by rfl

/-- First-order $\theta$-slope $\frac{1}{2} \mathrm{Var}^{u_0^*}(K + \lambda_0^*(X_1))$ of the
fixed-point bridge value $J_\theta$ (`letter.tex:242-245`, `\eqref{eq:first-order-value}`). -/
noncomputable def firstOrderBridgeSlope {Ω : Type*} [MeasurableSpace Ω]
    (P₀ : Measure Ω) (K Λ : Ω → ℝ) : ℝ :=
  2⁻¹ * Var[K + Λ; P₀]

/-- Definitional equality for `firstOrderBridgeSlope`. -/
lemma firstOrderBridgeSlope_def {Ω : Type*} [MeasurableSpace Ω]
    (P₀ : Measure Ω) (K Λ : Ω → ℝ) :
    firstOrderBridgeSlope P₀ K Λ = 2⁻¹ * Var[K + Λ; P₀] := by rfl

/-- Pointwise evaluation of `firstOrderBridgeSlope`. -/
@[simp]
lemma firstOrderBridgeSlope_apply {Ω : Type*} [MeasurableSpace Ω]
    (P₀ : Measure Ω) (K Λ : Ω → ℝ) :
    firstOrderBridgeSlope P₀ K Λ = 2⁻¹ * Var[K + Λ; P₀] := by rfl

/-- First-order $\theta$-slope $\frac{1}{2} \mathrm{Var}^{u_0^*}(K)$ of the hard-constrained
risk-sensitive value $\mathcal{J}_\theta$ (`letter.tex:246-247`). -/
noncomputable def firstOrderHardSlope {Ω : Type*} [MeasurableSpace Ω]
    (P₀ : Measure Ω) (K : Ω → ℝ) : ℝ :=
  2⁻¹ * Var[K; P₀]

/-- Definitional equality for `firstOrderHardSlope`. -/
lemma firstOrderHardSlope_def {Ω : Type*} [MeasurableSpace Ω]
    (P₀ : Measure Ω) (K : Ω → ℝ) :
    firstOrderHardSlope P₀ K = 2⁻¹ * Var[K; P₀] := by rfl

/-- Pointwise evaluation of `firstOrderHardSlope`. -/
@[simp]
lemma firstOrderHardSlope_apply {Ω : Type*} [MeasurableSpace Ω]
    (P₀ : Measure Ω) (K : Ω → ℝ) :
    firstOrderHardSlope P₀ K = 2⁻¹ * Var[K; P₀] := by rfl

/-- First-order variance–covariance gap coefficient
$\frac{1}{2} \mathrm{Var}^{u_0^*}(\lambda_0^*(X_1)) +
\mathrm{Cov}^{u_0^*}(K, \lambda_0^*(X_1))$ between $J_\theta$ and $\mathcal{J}_\theta$
(`letter.tex:234-238`, `\eqref{eq:first-order-gap}`). -/
noncomputable def firstOrderGapCoeff {Ω : Type*} [MeasurableSpace Ω]
    (P₀ : Measure Ω) (K Λ : Ω → ℝ) : ℝ :=
  2⁻¹ * Var[Λ; P₀] + cov[K, Λ; P₀]

/-- Definitional equality for `firstOrderGapCoeff`. -/
lemma firstOrderGapCoeff_def {Ω : Type*} [MeasurableSpace Ω]
    (P₀ : Measure Ω) (K Λ : Ω → ℝ) :
    firstOrderGapCoeff P₀ K Λ = 2⁻¹ * Var[Λ; P₀] + cov[K, Λ; P₀] := by rfl

/-- Pointwise evaluation of `firstOrderGapCoeff`. -/
@[simp]
lemma firstOrderGapCoeff_apply {Ω : Type*} [MeasurableSpace Ω]
    (P₀ : Measure Ω) (K Λ : Ω → ℝ) :
    firstOrderGapCoeff P₀ K Λ = 2⁻¹ * Var[Λ; P₀] + cov[K, Λ; P₀] := by rfl

/-- **First-order variance–covariance gap identity** (`letter.tex:234-247`,
`\eqref{eq:first-order-gap}` and `\eqref{eq:first-order-value}`):
the difference between the first-order cumulant slope of $J_\theta$ and that of $\mathcal{J}_\theta$
is $\frac{1}{2}\mathrm{Var}(\Lambda) + \mathrm{Cov}(K, \Lambda)$. -/
theorem firstOrderBridgeSlope_sub_firstOrderHardSlope {Ω : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {K Λ : Ω → ℝ}
    (hK : MemLp K 2 P₀) (hΛ : MemLp Λ 2 P₀) :
    firstOrderBridgeSlope P₀ K Λ - firstOrderHardSlope P₀ K =
      firstOrderGapCoeff P₀ K Λ := by
  rw [firstOrderBridgeSlope_apply, firstOrderHardSlope_apply, firstOrderGapCoeff_apply,
    variance_add hK hΛ]
  ring

/-- **Remark 1 (`\label{rem:dv}` — Donsker–Varadhan inf–sup representation,
`letter.tex:611-618`)**:
for any control $u$ and bounded measurable total path cost
$Z_u(\omega) = K^u(\omega) + \lambda(X_1(\omega))$, the entropic risk objective is attained
as the supremum over tilted probability measures $Q \ll P^u$ of
$\int Z_u \, dQ - \frac{1}{\theta} \mathrm{KL}(Q \| P^u)$. -/
theorem entropicRisk_eq_tilted_variational {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {θ : ℝ} (hθ : 0 < θ) {Z : Ω → ℝ} (hZ_meas : Measurable Z)
    (hZ_bdd : ∃ M, ∀ ω, |Z ω| ≤ M) :
    (∀ Q : Measure Ω, IsProbabilityMeasure Q → klDiv Q P ≠ ∞ →
      (∫ ω, Z ω ∂Q) - θ⁻¹ * (klDiv Q P).toReal ≤ ProbabilityTheory.entropicRisk P θ Z) ∧
    ((∫ ω, Z ω ∂(P.tilted (fun ω ↦ θ * Z ω))) -
      θ⁻¹ * (klDiv (P.tilted (fun ω ↦ θ * Z ω)) P).toReal =
      ProbabilityTheory.entropicRisk P θ Z) := by
  refine ⟨fun Q hQ hkl ↦ ?_, ProbabilityTheory.entropicRisk_duality_tilted_eq hθ hZ_meas hZ_bdd⟩
  exact ProbabilityTheory.entropicRisk_duality_le hθ hZ_meas hZ_bdd hkl

end Papers.arxiv_2609_27250
