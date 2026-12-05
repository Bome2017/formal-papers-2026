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

public import Papers.arxiv_2609_27250.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Generalised Cole–Hopf Transform, Forward Decoupling, Matching Condition, and First-Order Expansion

This module formalizes Sections III-C, III-D (Proposition 1), IV-A
(Lemma 1), and VI (Proposition 4) of
Hamidreza Behjoo, *The Risk-Sensitive Schrödinger Bridge Is Not a KL Projection*
(`arXiv:2609.27250v1`).
-/

public section

open Filter Topology MeasureTheory ProbabilityTheory
open InnerProductSpace Laplacian Gradient
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

namespace Papers.arxiv_2609_27250

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Section III-C: Generalised Cole–Hopf transform -/

/-- Generalised Cole–Hopf transform $\psi_t(x) := \exp(-(1-\theta) S_\theta(t, x))$
(`\eqref{eq:ch-rs}`). -/
noncomputable def coleHopfTransform {E : Type*} (θ : ℝ) (S : ℝ → E → ℝ) (t : ℝ) (x : E) : ℝ :=
  Real.exp (-(1 - θ) * S t x)

/-- Definitional equality for `coleHopfTransform`. -/
lemma coleHopfTransform_def {E : Type*} (θ : ℝ) (S : ℝ → E → ℝ) (t : ℝ) (x : E) :
    coleHopfTransform θ S t x = Real.exp (-(1 - θ) * S t x) := by rfl

/-- Pointwise evaluation of `coleHopfTransform`. -/
@[simp]
lemma coleHopfTransform_apply {E : Type*} (θ : ℝ) (S : ℝ → E → ℝ) (t : ℝ) (x : E) :
    coleHopfTransform θ S t x = Real.exp (-(1 - θ) * S t x) := by rfl

/-- At $\theta = 0$, $\psi_t(x) = \exp(-S_0(t, x))$ (`letter.tex:150`). -/
lemma coleHopfTransform_zero {E : Type*} (S : ℝ → E → ℝ) (t : ℝ) (x : E) :
    coleHopfTransform 0 S t x = Real.exp (-S t x) := by simp

/-- Positivity of the Cole–Hopf transform $\psi_t(x) > 0$. -/
theorem coleHopfTransform_pos {E : Type*} (θ : ℝ) (S : ℝ → E → ℝ) (t : ℝ) (x : E) :
    0 < coleHopfTransform θ S t x := Real.exp_pos _

/-- Nonvanishing of the Cole–Hopf transform $\psi_t(x) \neq 0$. -/
theorem coleHopfTransform_ne_zero {E : Type*} (θ : ℝ) (S : ℝ → E → ℝ) (t : ℝ) (x : E) :
    coleHopfTransform θ S t x ≠ 0 := (coleHopfTransform_pos θ S t x).ne'

/-- Inverse generalised Cole–Hopf transform $S_\theta(t, x) := -\frac{\log \psi_t(x)}{1-\theta}$
(`\eqref{eq:ch-rs}`). -/
noncomputable def invColeHopfTransform {E : Type*} (θ : ℝ) (ψ : ℝ → E → ℝ) (t : ℝ) (x : E) : ℝ :=
  -Real.log (ψ t x) / (1 - θ)

/-- Definitional equality for `invColeHopfTransform`. -/
lemma invColeHopfTransform_def {E : Type*} (θ : ℝ) (ψ : ℝ → E → ℝ) (t : ℝ) (x : E) :
    invColeHopfTransform θ ψ t x = -Real.log (ψ t x) / (1 - θ) := by rfl

/-- Pointwise evaluation of `invColeHopfTransform`. -/
@[simp]
lemma invColeHopfTransform_apply {E : Type*} (θ : ℝ) (ψ : ℝ → E → ℝ) (t : ℝ) (x : E) :
    invColeHopfTransform θ ψ t x = -Real.log (ψ t x) / (1 - θ) := by rfl

/-- At $\theta = 0$, $S_0(t, x) = -\log \psi_t(x)$ (`letter.tex:150`). -/
lemma invColeHopfTransform_zero {E : Type*} (ψ : ℝ → E → ℝ) (t : ℝ) (x : E) :
    invColeHopfTransform 0 ψ t x = -Real.log (ψ t x) := by simp

/-- Left inverse identity for the generalised Cole–Hopf transform (`\eqref{eq:ch-rs}`). -/
theorem invColeHopfTransform_coleHopfTransform {E : Type*} {θ : ℝ} (hθ : θ < 1)
    (S : ℝ → E → ℝ) (t : ℝ) (x : E) :
    invColeHopfTransform θ (coleHopfTransform θ S) t x = S t x := by
  have h1 : 1 - θ ≠ 0 := by linarith
  rw [invColeHopfTransform_apply, coleHopfTransform_apply, Real.log_exp]; field_simp [h1]

/-- Right inverse identity for the generalised Cole–Hopf transform (`\eqref{eq:ch-rs}`). -/
theorem coleHopfTransform_invColeHopfTransform {E : Type*} {θ : ℝ} (hθ : θ < 1)
    {ψ : ℝ → E → ℝ} {t : ℝ} {x : E} (hψ : 0 < ψ t x) :
    coleHopfTransform θ (invColeHopfTransform θ ψ) t x = ψ t x := by
  have h1 : 1 - θ ≠ 0 := by linarith
  rw [coleHopfTransform_apply, invColeHopfTransform_apply]
  have hmul : -(1 - θ) * (-Real.log (ψ t x) / (1 - θ)) = Real.log (ψ t x) := by field_simp [h1]
  rw [hmul, Real.exp_log hψ]

/-- Time derivative of the generalised Cole–Hopf transform. -/
theorem timeDeriv_coleHopfTransform {E : Type*} (θ : ℝ) {S : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hS : DifferentiableAt ℝ (fun s ↦ S s x) t) :
    timeDeriv (coleHopfTransform θ S) t x =
      -(1 - θ) * coleHopfTransform θ S t x * timeDeriv S t x := by
  rw [timeDeriv_apply, timeDeriv_apply]
  have h2 := (hS.hasDerivAt.const_mul (-(1 - θ))).exp
  change HasDerivAt (fun s ↦ coleHopfTransform θ S s x) _ t at h2
  rw [h2.deriv, coleHopfTransform_apply]; ring

/-- Spatial gradient of the generalised Cole–Hopf transform. -/
theorem spatialGrad_coleHopfTransform (θ : ℝ) {S : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hS : DifferentiableAt ℝ (S t) x) :
    spatialGrad (coleHopfTransform θ S) t x =
      (-(1 - θ) * coleHopfTransform θ S t x) • spatialGrad S t x := by
  rw [spatialGrad_apply, spatialGrad_apply]
  have h2 : HasFDerivAt (coleHopfTransform θ S t)
      (Real.exp (-(1 - θ) * S t x) • (-(1 - θ) • fderiv ℝ (S t) x)) x :=
    (hS.hasFDerivAt.const_mul (-(1 - θ))).exp
  rw [smul_smul, mul_comm] at h2
  have h3 : HasGradientAt (coleHopfTransform θ S t)
      ((-(1 - θ) * coleHopfTransform θ S t x) • ∇ (S t) x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul, toDual_gradient, coleHopfTransform_apply]; exact h2
  exact h3.gradient

/-- Logarithmic gradient of the generalised Cole–Hopf transform. -/
theorem logGrad_coleHopfTransform (θ : ℝ) {S : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hS : DifferentiableAt ℝ (S t) x) :
    logGrad (coleHopfTransform θ S) t x = (-(1 - θ)) • spatialGrad S t x := by
  have hdiff : DifferentiableAt ℝ (coleHopfTransform θ S t) x := (hS.const_mul (-(1 - θ))).exp
  rw [logGrad_eq_inv_smul_spatialGrad hdiff (coleHopfTransform_ne_zero θ S t x),
    spatialGrad_coleHopfTransform θ hS, smul_smul,
    mul_comm (-(1 - θ)) (coleHopfTransform θ S t x),
    inv_mul_cancel_left₀ (coleHopfTransform_ne_zero θ S t x)]

/-- Score energy of the generalised Cole–Hopf transform. -/
theorem scoreEnergy_coleHopfTransform (θ : ℝ) {S : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hS : DifferentiableAt ℝ (S t) x) :
    scoreEnergy (coleHopfTransform θ S) t x = (1 - θ) ^ 2 * ‖spatialGrad S t x‖ ^ 2 := by
  rw [scoreEnergy_apply, logGrad_coleHopfTransform θ hS, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, neg_sq]

/-- Optimal feedback control in terms of $S_\theta$ (`letter.tex:283-287`, `\eqref{eq:u-star}`). -/
theorem optimalFeedbackControl_coleHopfTransform (D : BridgeProblemData E) {θ : ℝ}
    (hθ : θ < 1) {S : ℝ → E → ℝ} {t : ℝ} {x : E} (hS : DifferentiableAt ℝ (S t) x) :
    optimalFeedbackControl D θ (coleHopfTransform θ S) t x =
      (-D.diffusivity t) • spatialGrad S t x := by
  have h1 : 1 - θ ≠ 0 := by linarith
  rw [optimalFeedbackControl_apply, logGrad_coleHopfTransform θ hS, smul_smul]
  congr 1; field_simp [h1]

private lemma deriv_exp_neg_one_sub_mul (θ : ℝ) :
    deriv (fun u : ℝ ↦ Real.exp (-(1 - θ) * u)) =
      fun u ↦ -(1 - θ) * Real.exp (-(1 - θ) * u) := by
  ext u; rw [(((hasDerivAt_id' u).const_mul (-(1 - θ))).exp).deriv]; ring

private lemma deriv_deriv_exp_neg_one_sub_mul (θ : ℝ) (u : ℝ) :
    deriv (deriv (fun v : ℝ ↦ Real.exp (-(1 - θ) * v))) u =
      (1 - θ) ^ 2 * Real.exp (-(1 - θ) * u) := by
  rw [deriv_exp_neg_one_sub_mul,
    ((((hasDerivAt_id' u).const_mul (-(1 - θ))).exp).const_mul (-(1 - θ))).deriv]; ring

/-- Spatial Laplacian of the generalised Cole–Hopf transform. -/
theorem spatialLaplacian_coleHopfTransform (θ : ℝ) {S : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hS : ContDiffAt ℝ 2 (S t) x) :
    spatialLaplacian (coleHopfTransform θ S) t x =
      (1 - θ) ^ 2 * coleHopfTransform θ S t x * ‖spatialGrad S t x‖ ^ 2 -
        (1 - θ) * coleHopfTransform θ S t x * spatialLaplacian S t x := by
  rw [spatialLaplacian_apply, spatialLaplacian_apply, spatialGrad_apply]
  let F : ℝ → ℝ := fun u ↦ Real.exp (-(1 - θ) * u)
  have hF : ContDiffAt ℝ 2 F (S t x) := ((contDiff_const.mul contDiff_id).exp).contDiffAt
  have hcomp : Δ (coleHopfTransform θ S t) x = Δ (F ∘ (S t)) x := rfl
  rw [hcomp, hF.laplacian_comp hS, deriv_deriv_exp_neg_one_sub_mul,
    deriv_exp_neg_one_sub_mul, coleHopfTransform_apply]; ring

/-- **Exact equivalence between the risk-sensitive HJB equation and the linearised backward
Cole–Hopf PDE** (`letter.tex:259-282`, `\eqref{eq:hjb-rs}`, `\eqref{eq:ch-rs}`,
`\eqref{eq:psi-rs}`). -/
theorem solvesBackwardColeHopfPDE_coleHopfTransform_iff (D : BridgeProblemData E)
    {θ : ℝ} (hθ : θ < 1) (lam : E → ℝ) {S : ℝ → E → ℝ}
    (hS_t : ∀ t x, DifferentiableAt ℝ (fun s ↦ S s x) t)
    (hS_x : ∀ t x, ContDiffAt ℝ 2 (S t) x) :
    SolvesBackwardColeHopfPDE D θ lam (coleHopfTransform θ S) ↔
      SolvesRiskSensitiveHJB D θ lam S := by
  have h1 : 1 - θ ≠ 0 := by linarith
  rw [solvesBackwardColeHopfPDE_def, solvesRiskSensitiveHJB_def]
  refine and_congr (forall_congr' fun t ↦ forall_congr' fun x ↦ ?_) (forall_congr' fun x ↦ ?_)
  · have hdiff_x : DifferentiableAt ℝ (S t) x := (hS_x t x).differentiableAt (by norm_num)
    rw [timeDeriv_coleHopfTransform θ (hS_t t x), spatialGrad_coleHopfTransform θ hdiff_x,
      spatialLaplacian_coleHopfTransform θ (hS_x t x), inner_smul_right]
    have hfactor : (1 - θ) * coleHopfTransform θ S t x ≠ 0 :=
      mul_ne_zero h1 (coleHopfTransform_ne_zero θ S t x)
    refine ⟨fun h ↦ mul_left_cancel₀ hfactor (by linarith), fun h ↦ ?_⟩
    linear_combination -(1 - θ) * coleHopfTransform θ S t x * h
  · rw [coleHopfTransform_apply, Real.exp_eq_exp, mul_eq_mul_left_iff]
    exact or_iff_left (neg_ne_zero.mpr h1)

/-- At $\theta = 0$, the standard Cole–Hopf transform $\psi = e^{-S_0}$ linearises the standard
HJB equation `\eqref{eq:hjb-std}` to `\eqref{eq:psi-bwd}` (`letter.tex:143-155`). -/
theorem solvesBackwardColeHopfPDE_zero_coleHopfTransform_iff (D : BridgeProblemData E)
    (lam : E → ℝ) {S₀ : ℝ → E → ℝ}
    (hS_t : ∀ t x, DifferentiableAt ℝ (fun s ↦ S₀ s x) t)
    (hS_x : ∀ t x, ContDiffAt ℝ 2 (S₀ t) x) :
    SolvesBackwardColeHopfPDE D 0 lam (coleHopfTransform 0 S₀) ↔
      SolvesStandardHJB D lam S₀ := by
  rw [solvesStandardHJB_def]
  exact solvesBackwardColeHopfPDE_coleHopfTransform_iff D zero_lt_one lam hS_t hS_x

/-! ### Section III-D: Asymmetric factorisation and Proposition 1 -/

private lemma powerFactorDensity_slice_eq {E : Type*} (r : ℝ) (φ ψ : ℝ → E → ℝ) (t : ℝ) :
    powerFactorDensity r φ ψ t = fun y ↦ φ t y * (ψ t y) ^ r := by
  ext y; exact powerFactorDensity_apply r φ ψ t y

/-- Time derivative of the power ansatz $p(t, x) = \varphi(t, x) \psi(t, x)^r$. -/
theorem timeDeriv_powerFactorDensity {E : Type*} (r : ℝ) {φ ψ : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hψ_pos : 0 < ψ t x) (hφ_t : DifferentiableAt ℝ (fun s ↦ φ s x) t)
    (hψ_t : DifferentiableAt ℝ (fun s ↦ ψ s x) t) :
    timeDeriv (powerFactorDensity r φ ψ) t x =
      timeDeriv φ t x * (ψ t x) ^ r + r * φ t x * (ψ t x) ^ (r - 1) * timeDeriv ψ t x := by
  simp only [timeDeriv_apply, powerFactorDensity_apply]
  have h1 := hψ_t.hasDerivAt.rpow_const (p := r) (Or.inl hψ_pos.ne')
  have h2 : HasDerivAt (fun s ↦ φ s x * (ψ s x) ^ r) _ t := hφ_t.hasDerivAt.mul h1
  rw [h2.deriv]; ring

/-- Spatial gradient of a power $\psi(t, \cdot)^r$ for $\psi(t, x) > 0$. -/
theorem spatialGrad_rpow (r : ℝ) {ψ : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hψ_pos : 0 < ψ t x) (hψ : DifferentiableAt ℝ (ψ t) x) :
    ∇ (fun y ↦ (ψ t y) ^ r) x = (r * (ψ t x) ^ (r - 1)) • spatialGrad ψ t x := by
  rw [spatialGrad_apply]
  have hg : HasGradientAt (fun y ↦ (ψ t y) ^ r) ((r * (ψ t x) ^ (r - 1)) • ∇ (ψ t) x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul, toDual_gradient]
    exact hψ.hasFDerivAt.rpow_const (Or.inl hψ_pos.ne')
  exact hg.gradient

/-- Spatial gradient of the power ansatz $p(t, x) = \varphi(t, x) \psi(t, x)^r$. -/
theorem spatialGrad_powerFactorDensity (r : ℝ) {φ ψ : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hψ_pos : 0 < ψ t x) (hφ : DifferentiableAt ℝ (φ t) x) (hψ : DifferentiableAt ℝ (ψ t) x) :
    spatialGrad (powerFactorDensity r φ ψ) t x =
      (ψ t x) ^ r • spatialGrad φ t x + (r * φ t x * (ψ t x) ^ (r - 1)) • spatialGrad ψ t x := by
  rw [spatialGrad_apply, spatialGrad_apply, spatialGrad_apply, powerFactorDensity_slice_eq]
  have h2 := hφ.hasFDerivAt.mul (hψ.hasFDerivAt.rpow_const (p := r) (Or.inl hψ_pos.ne'))
  have h3 : HasGradientAt (fun y ↦ φ t y * (ψ t y) ^ r)
      ((ψ t x) ^ r • ∇ (φ t) x + (r * φ t x * (ψ t x) ^ (r - 1)) • ∇ (ψ t) x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add, map_smul, map_smul,
      toDual_gradient, toDual_gradient]
    convert h2 using 1; rw [add_comm, smul_smul]; ring_nf
  exact h3.gradient

private lemma asymmetricFactorDensity_eq_powerFactorDensity {E : Type*} (θ : ℝ)
    (φ ψ : ℝ → E → ℝ) :
    asymmetricFactorDensity θ φ ψ = powerFactorDensity (coleHopfExponent θ) φ ψ := by
  ext t x; simp

private lemma deriv_deriv_rpow_const (r u : ℝ) :
    deriv (deriv (fun v : ℝ ↦ v ^ r)) u = r * (r - 1) * u ^ (r - 2) := by
  rw [Real.deriv_rpow_const', deriv_const_mul_field r, Real.deriv_rpow_const]
  have hsub : r - 1 - 1 = r - 2 := by ring
  rw [hsub]; ring

/-- Spatial Laplacian of a power $\psi(t, \cdot)^r$ for $\psi(t, x) > 0$. -/
theorem spatialLaplacian_rpow (r : ℝ) {ψ : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hψ_pos : 0 < ψ t x) (hψ : ContDiffAt ℝ 2 (ψ t) x) :
    Δ (fun y ↦ (ψ t y) ^ r) x =
      r * (r - 1) * (ψ t x) ^ (r - 2) * ‖spatialGrad ψ t x‖ ^ 2 +
        r * (ψ t x) ^ (r - 1) * spatialLaplacian ψ t x := by
  rw [spatialGrad_apply, spatialLaplacian_apply]
  have hF : ContDiffAt ℝ 2 (fun u : ℝ ↦ u ^ r) (ψ t x) :=
    Real.contDiffAt_rpow_const_of_ne hψ_pos.ne'
  change Δ ((fun u : ℝ ↦ u ^ r) ∘ (ψ t)) x = _
  rw [hF.laplacian_comp hψ, deriv_deriv_rpow_const, Real.deriv_rpow_const]

/-- Spatial Laplacian of the power ansatz $p(t, x) = \varphi(t, x) \psi(t, x)^r$. -/
theorem spatialLaplacian_powerFactorDensity (r : ℝ) {φ ψ : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hψ_pos : 0 < ψ t x) (hφ : ContDiffAt ℝ 2 (φ t) x) (hψ : ContDiffAt ℝ 2 (ψ t) x) :
    spatialLaplacian (powerFactorDensity r φ ψ) t x =
      (ψ t x) ^ r * spatialLaplacian φ t x +
        2 * r * (ψ t x) ^ (r - 1) * ⟪spatialGrad φ t x, spatialGrad ψ t x⟫_ℝ +
        r * φ t x * (ψ t x) ^ (r - 1) * spatialLaplacian ψ t x +
        r * (r - 1) * φ t x * (ψ t x) ^ (r - 2) * ‖spatialGrad ψ t x‖ ^ 2 := by
  rw [spatialLaplacian_apply, powerFactorDensity_slice_eq,
    hφ.laplacian_fun_mul (hψ.rpow_const_of_ne hψ_pos.ne'),
    spatialLaplacian_rpow r hψ_pos hψ,
    spatialGrad_rpow r hψ_pos (hψ.differentiableAt (by norm_num)),
    inner_smul_right, ← spatialGrad_apply, ← spatialLaplacian_apply]; ring

private lemma differentiableAt_gradient_of_contDiffAt_two {g : E → ℝ} {x : E}
    (hg : ContDiffAt ℝ 2 g x) : DifferentiableAt ℝ (∇ g) x := by
  have hf' : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hcomp : ∇ g = (InnerProductSpace.toDual ℝ E).symm ∘ fderiv ℝ g := by
    ext y; exact (InnerProductSpace.toDual ℝ E).symm_apply_eq.mpr
      (toDual_gradient (𝕜 := ℝ) (F := E) (f := g) (x := y)).symm
  rw [hcomp]; exact (InnerProductSpace.toDual ℝ E).symm.differentiableAt.comp x hf'

/-- Divergence of the uncontrolled drift flux $(\varphi \psi^r) f_t$. -/
theorem spatialDiv_powerFactorDensity_drift (D : BridgeProblemData E) (r : ℝ)
    {φ ψ : ℝ → E → ℝ} {t : ℝ} {x : E} (hψ_pos : 0 < ψ t x)
    (hφ : DifferentiableAt ℝ (φ t) x) (hψ : DifferentiableAt ℝ (ψ t) x)
    (hf : DifferentiableAt ℝ (D.drift t) x) :
    spatialDiv (fun y ↦ powerFactorDensity r φ ψ t y • D.drift t y) x =
      (ψ t x) ^ r * spatialDiv (fun y ↦ φ t y • D.drift t y) x +
        r * φ t x * (ψ t x) ^ (r - 1) * ⟪D.drift t x, spatialGrad ψ t x⟫_ℝ := by
  have hrew : (fun y ↦ powerFactorDensity r φ ψ t y • D.drift t y) =
      fun y ↦ (ψ t y) ^ r • (φ t y • D.drift t y) := by
    ext y; rw [powerFactorDensity_apply, mul_comm, mul_smul]
  rw [hrew, spatialDiv_smul (hψ.rpow_const (Or.inl hψ_pos.ne')) (hφ.fun_smul hf),
    spatialGrad_rpow r hψ_pos hψ, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    real_inner_comm (spatialGrad ψ t x) (D.drift t x)]; ring

private lemma powerFactorDensity_smul_optimalFeedbackControl_eventuallyEq
    (D : BridgeProblemData E) (θ r : ℝ) (φ ψ : ℝ → E → ℝ) {t : ℝ} {x : E}
    (hψ_pos : ∀ y, 0 < ψ t y) (hψ : ContDiffAt ℝ 2 (ψ t) x) :
    (fun y ↦ powerFactorDensity r φ ψ t y • optimalFeedbackControl D θ ψ t y) =ᶠ[𝓝 x]
      fun y ↦ (D.diffusivity t / (1 - θ)) •
        (powerFactorDensity (r - 1) φ ψ t y • ∇ (ψ t) y) := by
  have hψ_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (ψ t) y :=
    (hψ.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  filter_upwards [hψ_ev] with y hy
  rw [optimalFeedbackControl_apply, logGrad_eq_inv_smul_spatialGrad hy (hψ_pos y).ne',
    spatialGrad_apply, powerFactorDensity_apply, powerFactorDensity_apply,
    smul_smul, smul_smul, smul_smul]
  congr 1
  rw [mul_comm (φ t y * (ψ t y) ^ r), mul_assoc, mul_assoc,
    ← div_eq_mul_inv ((ψ t y) ^ r) (ψ t y), ← Real.rpow_sub_one (hψ_pos y).ne' r]

/-- Divergence of the optimal feedback flux $(\varphi \psi^r) u_t^*$ (`letter.tex:316-321`). -/
theorem spatialDiv_powerFactorDensity_optimalFeedbackControl (D : BridgeProblemData E)
    (θ r : ℝ) {φ ψ : ℝ → E → ℝ} {t : ℝ} {x : E} (hψ_pos : ∀ y, 0 < ψ t y)
    (hφ : DifferentiableAt ℝ (φ t) x) (hψ : ContDiffAt ℝ 2 (ψ t) x) :
    spatialDiv (fun y ↦ powerFactorDensity r φ ψ t y • optimalFeedbackControl D θ ψ t y) x =
      (D.diffusivity t / (1 - θ)) *
        ((ψ t x) ^ (r - 1) * ⟪spatialGrad φ t x, spatialGrad ψ t x⟫_ℝ +
          (r - 1) * φ t x * (ψ t x) ^ (r - 2) * ‖spatialGrad ψ t x‖ ^ 2 +
          φ t x * (ψ t x) ^ (r - 1) * spatialLaplacian ψ t x) := by
  have hfeq := powerFactorDensity_smul_optimalFeedbackControl_eventuallyEq D θ r φ ψ hψ_pos hψ
  have hdiv_eq : spatialDiv
      (fun y ↦ powerFactorDensity r φ ψ t y • optimalFeedbackControl D θ ψ t y) x =
      spatialDiv (fun y ↦ (D.diffusivity t / (1 - θ)) •
        (powerFactorDensity (r - 1) φ ψ t y • ∇ (ψ t) y)) x := by
    simp only [spatialDiv_apply, hfeq.fderiv_eq]
  have hψ_diff : DifferentiableAt ℝ (ψ t) x := hψ.differentiableAt (by norm_num)
  have hpow_diff : DifferentiableAt ℝ (powerFactorDensity (r - 1) φ ψ t) x := by
    rw [powerFactorDensity_slice_eq]
    exact hφ.fun_mul (hψ_diff.rpow_const (Or.inl (hψ_pos x).ne'))
  have hgrad_diff := differentiableAt_gradient_of_contDiffAt_two hψ
  rw [hdiv_eq, spatialDiv_const_smul _ (hpow_diff.fun_smul hgrad_diff),
    spatialDiv_smul hpow_diff hgrad_diff, spatialDiv_gradient_eq_laplacian,
    ← spatialGrad_apply (powerFactorDensity (r - 1) φ ψ) t x,
    spatialGrad_powerFactorDensity (r - 1) (hψ_pos x) hφ hψ_diff,
    ← spatialGrad_apply ψ t x, ← spatialLaplacian_apply ψ t x,
    powerFactorDensity_apply, inner_add_left, inner_smul_left, inner_smul_left,
    RCLike.conj_to_real, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  have hsub : r - 1 - 1 = r - 2 := by ring
  rw [hsub]

/-- Total controlled Fokker–Planck drift divergence for the power ansatz $p = \varphi \psi^r$
under the optimal feedback control $u_t^*$ (`letter.tex:316-321`). -/
theorem spatialDiv_powerFactorDensity_totalDrift (D : BridgeProblemData E)
    (θ r : ℝ) {φ ψ : ℝ → E → ℝ} {t : ℝ} {x : E} (hψ_pos : ∀ y, 0 < ψ t y)
    (hφ : DifferentiableAt ℝ (φ t) x) (hψ : ContDiffAt ℝ 2 (ψ t) x)
    (hf : DifferentiableAt ℝ (D.drift t) x) :
    spatialDiv (fun y ↦ powerFactorDensity r φ ψ t y •
      (D.drift t y + optimalFeedbackControl D θ ψ t y)) x =
      (ψ t x) ^ r * spatialDiv (fun y ↦ φ t y • D.drift t y) x +
        r * φ t x * (ψ t x) ^ (r - 1) * ⟪D.drift t x, spatialGrad ψ t x⟫_ℝ +
        (D.diffusivity t / (1 - θ)) *
          ((ψ t x) ^ (r - 1) * ⟪spatialGrad φ t x, spatialGrad ψ t x⟫_ℝ +
            (r - 1) * φ t x * (ψ t x) ^ (r - 2) * ‖spatialGrad ψ t x‖ ^ 2 +
            φ t x * (ψ t x) ^ (r - 1) * spatialLaplacian ψ t x) := by
  have hψ_diff : DifferentiableAt ℝ (ψ t) x := hψ.differentiableAt (by norm_num)
  have hpow_diff : ∀ s, DifferentiableAt ℝ (powerFactorDensity s φ ψ t) x := fun s ↦ by
    rw [powerFactorDensity_slice_eq]
    exact hφ.fun_mul (hψ_diff.rpow_const (Or.inl (hψ_pos x).ne'))
  have hfeq := powerFactorDensity_smul_optimalFeedbackControl_eventuallyEq D θ r φ ψ hψ_pos hψ
  have hu_diff : DifferentiableAt ℝ
      (fun y ↦ powerFactorDensity r φ ψ t y • optimalFeedbackControl D θ ψ t y) x :=
    DifferentiableAt.congr_of_eventuallyEq
      (((hpow_diff (r - 1)).fun_smul
        (differentiableAt_gradient_of_contDiffAt_two hψ)).const_smul _) hfeq
  have hadd : (fun y ↦ powerFactorDensity r φ ψ t y •
      (D.drift t y + optimalFeedbackControl D θ ψ t y)) =
      fun y ↦ powerFactorDensity r φ ψ t y • D.drift t y +
        powerFactorDensity r φ ψ t y • optimalFeedbackControl D θ ψ t y := by
    ext y; exact smul_add _ _ _
  rw [hadd, spatialDiv_add ((hpow_diff r).fun_smul hf) hu_diff,
    spatialDiv_powerFactorDensity_drift D r (hψ_pos x) hφ hψ_diff hf,
    spatialDiv_powerFactorDensity_optimalFeedbackControl D θ r hψ_pos hφ hψ]

/-- **Cross-term coefficient in the Fokker–Planck equation for $p = \varphi \psi^r$**
(`letter.tex:316-319`, proof of Proposition 1): the coefficient of
$\kappa_t \psi^{r-1} \langle \nabla \varphi, \nabla \psi \rangle$ vanishes iff
$r = (1-\theta)^{-1}$. -/
theorem fokkerPlanck_powerFactorDensity_crossTerm_coeff_eq_zero_iff (θ r : ℝ) :
    r - (1 - θ)⁻¹ = 0 ↔ r = coleHopfExponent θ := by
  rw [sub_eq_zero, coleHopfExponent_apply]

/-- Full Fokker–Planck spatial operator on the power ansatz $p = \varphi \psi^r$
(`letter.tex:316-322`). -/
theorem fokkerPlanck_powerFactorDensity_rhs (D : BridgeProblemData E)
    (θ r : ℝ) {φ ψ : ℝ → E → ℝ} {t : ℝ} {x : E} (hψ_pos : ∀ y, 0 < ψ t y)
    (hφ : ContDiffAt ℝ 2 (φ t) x) (hψ : ContDiffAt ℝ 2 (ψ t) x)
    (hf : DifferentiableAt ℝ (D.drift t) x) :
    -spatialDiv (fun y ↦ powerFactorDensity r φ ψ t y •
        (D.drift t y + optimalFeedbackControl D θ ψ t y)) x +
      D.diffusivity t / 2 * spatialLaplacian (powerFactorDensity r φ ψ) t x =
      (ψ t x) ^ r *
        (-spatialDiv (fun y ↦ φ t y • D.drift t y) x +
          D.diffusivity t / 2 * spatialLaplacian φ t x) +
      (r - (1 - θ)⁻¹) *
        (D.diffusivity t * (ψ t x) ^ (r - 1) * ⟪spatialGrad φ t x, spatialGrad ψ t x⟫_ℝ) -
      r * φ t x * (ψ t x) ^ (r - 1) * ⟪D.drift t x, spatialGrad ψ t x⟫_ℝ +
      (r / 2 - (1 - θ)⁻¹) * D.diffusivity t *
        φ t x * (ψ t x) ^ (r - 1) * spatialLaplacian ψ t x +
      D.diffusivity t * (r / 2 - (1 - θ)⁻¹) * (r - 1) *
        φ t x * (ψ t x) ^ (r - 2) * ‖spatialGrad ψ t x‖ ^ 2 := by
  rw [spatialDiv_powerFactorDensity_totalDrift D θ r hψ_pos
      (hφ.differentiableAt (by norm_num)) hψ hf,
    spatialLaplacian_powerFactorDensity r (hψ_pos x) hφ hψ, div_eq_mul_inv]; ring

/-- **Proposition 1 (`\label{prop:decouple}` — Forward decoupling, `letter.tex:294-322`,
`\eqref{eq:factor-rs}`, `\eqref{eq:G-fwd}`, `\eqref{eq:Veff}`)**:
If $\psi > 0$ solves `\eqref{eq:psi-rs}`, then
$p^*(t, x) = \varphi(t, x) \psi(t, x)^{1/(1-\theta)}$ solves the controlled Fokker–Planck
equation under $u_t^*$ iff $\varphi$ solves `\eqref{eq:G-fwd}` with effective potential
$V_{\mathrm{eff}}$ `\eqref{eq:Veff}`. -/
theorem prop_forward_decoupling (D : BridgeProblemData E) {θ : ℝ} (hθ : θ < 1)
    (lam : E → ℝ) {ψ φ : ℝ → E → ℝ} (hψ_pos : ∀ t x, 0 < ψ t x)
    (hψ_t : ∀ t x, DifferentiableAt ℝ (fun s ↦ ψ s x) t)
    (hψ_x : ∀ t x, ContDiffAt ℝ 2 (ψ t) x)
    (hφ_t : ∀ t x, DifferentiableAt ℝ (fun s ↦ φ s x) t)
    (hφ_x : ∀ t x, ContDiffAt ℝ 2 (φ t) x)
    (hf : ∀ t x, DifferentiableAt ℝ (D.drift t) x)
    (hψ_pde : SolvesBackwardColeHopfPDE D θ lam ψ) :
    SolvesControlledFokkerPlanck D (optimalFeedbackControl D θ ψ)
      (asymmetricFactorDensity θ φ ψ) ↔
      SolvesForwardEffectivePDE D θ ψ φ := by
  have h1 : 1 - θ ≠ 0 := by linarith
  rw [solvesControlledFokkerPlanck_def, solvesForwardEffectivePDE_def]
  rw [solvesBackwardColeHopfPDE_def] at hψ_pde
  refine forall_congr' fun t ↦ forall_congr' fun x ↦ ?_
  let r := coleHopfExponent θ
  have hr : r = (1 - θ)⁻¹ := coleHopfExponent_apply θ
  rw [asymmetricFactorDensity_eq_powerFactorDensity θ φ ψ,
    timeDeriv_powerFactorDensity r (hψ_pos t x) (hφ_t t x) (hψ_t t x),
    fokkerPlanck_powerFactorDensity_rhs D θ r (hψ_pos t) (hφ_x t x) (hψ_x t x) (hf t x)]
  have hcross : r - (1 - θ)⁻¹ = 0 := by rw [hr, sub_self]
  have hhalf : r / 2 - (1 - θ)⁻¹ = -(r / 2) := by rw [hr]; ring
  have hψ_ne : ψ t x ≠ 0 := (hψ_pos t x).ne'
  have hψ_diff : DifferentiableAt ℝ (ψ t) x := (hψ_x t x).differentiableAt (by norm_num)
  have hr_one : r * (1 - θ) = 1 := by rw [hr]; exact inv_mul_cancel₀ h1
  have hrpow1 : (ψ t x) ^ (r - 1) * ψ t x = (ψ t x) ^ r := by
    rw [← Real.rpow_add_one hψ_ne (r - 1), sub_add_cancel]
  have hrpow2 : (ψ t x) ^ (r - 2) = (ψ t x) ^ r / (ψ t x) ^ 2 := by
    rw [Real.rpow_sub (hψ_pos t x), Real.rpow_two]
  have hscore_term : D.diffusivity t * -(r / 2) * (r - 1) *
      φ t x * (ψ t x) ^ (r - 2) * ‖spatialGrad ψ t x‖ ^ 2 =
      -(D.diffusivity t / 2 * (r * (r - 1)) *
        φ t x * (ψ t x) ^ (r - 2) * ‖spatialGrad ψ t x‖ ^ 2) := by ring
  rw [hcross, zero_mul, add_zero, hhalf, hscore_term,
    coleHopfExponent_mul_sub_one hθ, div_mul_div_comm (D.diffusivity t) 2 θ ((1 - θ) ^ 2),
    effectivePotential_apply, scoreEnergy_eq_div_sq hψ_diff hψ_ne, hrpow2]
  have hbwd : r * φ t x * (ψ t x) ^ (r - 1) * ⟪D.drift t x, spatialGrad ψ t x⟫_ℝ +
      r / 2 * D.diffusivity t * φ t x * (ψ t x) ^ (r - 1) * spatialLaplacian ψ t x =
      -r * φ t x * (ψ t x) ^ (r - 1) * timeDeriv ψ t x +
        (r * (1 - θ)) * ((ψ t x) ^ (r - 1) * ψ t x) * D.potential t x * φ t x := by
    linear_combination -r * φ t x * (ψ t x) ^ (r - 1) * (hψ_pde.1 t x)
  rw [hr_one, hrpow1] at hbwd
  have hψr_ne : (ψ t x) ^ r ≠ 0 := (Real.rpow_pos_of_pos (hψ_pos t x) r).ne'
  refine ⟨fun h ↦ mul_left_cancel₀ hψr_ne (by linear_combination h - hbwd),
    fun h ↦ by linear_combination (ψ t x) ^ r * h + hbwd⟩

/-- At $\theta = 0$, `\eqref{eq:G-fwd}` reduces to `\eqref{eq:phi-fwd}` (`letter.tex:335-337`). -/
theorem solvesForwardEffectivePDE_zero_iff (D : BridgeProblemData E) (ψ φ : ℝ → E → ℝ) :
    SolvesForwardEffectivePDE D 0 ψ φ ↔
      ∀ t x, timeDeriv φ t x = -spatialDiv (fun y ↦ φ t y • D.drift t y) x +
        D.diffusivity t / 2 * spatialLaplacian φ t x - D.potential t x * φ t x := by
  rw [solvesForwardEffectivePDE_def]
  refine forall_congr' fun t ↦ forall_congr' fun x ↦ ?_; rw [effectivePotential_zero]

/-- Initial condition equivalence for $\varphi(0, x)$ in Proposition 1 (`letter.tex:312`). -/
theorem asymmetricFactorDensity_init_eq_iff {E : Type*} (θ : ℝ)
    {φ ψ : ℝ → E → ℝ} {μ₀ : E → ℝ} {x : E} (hψ0 : 0 < ψ 0 x) :
    asymmetricFactorDensity θ φ ψ 0 x = μ₀ x ↔ φ 0 x = μ₀ x / (ψ 0 x) ^ ((1 - θ)⁻¹) := by
  rw [asymmetricFactorDensity_apply]
  have hne : (ψ 0 x) ^ ((1 - θ)⁻¹) ≠ 0 := (Real.rpow_pos_of_pos hψ0 _).ne'
  exact ⟨fun h ↦ by rw [← h, mul_div_cancel_right₀ _ hne],
    fun h ↦ by rw [h, div_mul_cancel₀ _ hne]⟩

/-- Terminal coupling equivalence in terms of $\varphi(1, x)$ (`\eqref{eq:Psi1}`). -/
theorem satisfiesTerminalCoupling_iff_div {E : Type*} (θ : ℝ)
    {φ ψ : ℝ → E → ℝ} {μ₁ : E → ℝ} (hψ1 : ∀ x, 0 < ψ 1 x) :
    SatisfiesTerminalCoupling θ φ ψ μ₁ ↔ ∀ x, φ 1 x = μ₁ x / (ψ 1 x) ^ ((1 - θ)⁻¹) := by
  rw [satisfiesTerminalCoupling_def]; refine forall_congr' fun x ↦ ?_
  rw [asymmetricFactorDensity_apply]
  have hne : (ψ 1 x) ^ ((1 - θ)⁻¹) ≠ 0 := (Real.rpow_pos_of_pos (hψ1 x) _).ne'
  exact ⟨fun h ↦ by rw [← h, mul_div_cancel_right₀ _ hne],
    fun h ↦ by rw [h, div_mul_cancel₀ _ hne]⟩

/-! ### Section IV-A: Circularity matching condition (Lemma 1) -/

/-- The matching potential $U(t, x)$ of Lemma 1 (`letter.tex:398-403`, `\eqref{eq:match}`). -/
noncomputable def matchingPotential (D : BridgeProblemData E) (θ : ℝ)
    (h : ℝ → E → E) (S_θ : ℝ → E → ℝ) (t : ℝ) (x : E) : ℝ :=
  D.potential t x + ⟪D.drift t x - h t x, spatialGrad S_θ t x⟫_ℝ +
    D.diffusivity t * θ / 2 * ‖spatialGrad S_θ t x‖ ^ 2

/-- Definitional equality for `matchingPotential`. -/
lemma matchingPotential_def (D : BridgeProblemData E) (θ : ℝ)
    (h : ℝ → E → E) (S_θ : ℝ → E → ℝ) (t : ℝ) (x : E) :
    matchingPotential D θ h S_θ t x =
      D.potential t x + ⟪D.drift t x - h t x, spatialGrad S_θ t x⟫_ℝ +
        D.diffusivity t * θ / 2 * ‖spatialGrad S_θ t x‖ ^ 2 := by rfl

/-- Pointwise evaluation of `matchingPotential`. -/
@[simp]
lemma matchingPotential_apply (D : BridgeProblemData E) (θ : ℝ)
    (h : ℝ → E → E) (S_θ : ℝ → E → ℝ) (t : ℝ) (x : E) :
    matchingPotential D θ h S_θ t x =
      D.potential t x + ⟪D.drift t x - h t x, spatialGrad S_θ t x⟫_ℝ +
        D.diffusivity t * θ / 2 * ‖spatialGrad S_θ t x‖ ^ 2 := by rfl

/-- **Lemma 1 (`\label{lem:match}` — Matching condition, `letter.tex:392-420`,
`\eqref{eq:match}`)**. -/
theorem lemma_matching_condition (D : BridgeProblemData E) (θ : ℝ) (lam : E → ℝ)
    (h : ℝ → E → E) (U : ℝ → E → ℝ) {S_θ : ℝ → E → ℝ}
    (hS_θ : SolvesRiskSensitiveHJB D θ lam S_θ) :
    SolvesStandardHJB ⟨h, D.diffusivity, U⟩ lam S_θ ↔
      ∀ t x, U t x = matchingPotential D θ h S_θ t x := by
  rw [solvesStandardHJB_def, solvesRiskSensitiveHJB_def]
  rw [solvesRiskSensitiveHJB_def] at hS_θ; rw [and_iff_left hS_θ.2]
  refine forall_congr' fun t ↦ forall_congr' fun x ↦ ?_
  have h1 := hS_θ.1 t x; rw [matchingPotential_apply, inner_sub_left]
  constructor <;> intro h2 <;> linarith

/-- **Lemma 1 (necessity and sufficiency under HJB uniqueness, `letter.tex:395-415`)**. -/
theorem lemma_matching_condition_iff_eq (D : BridgeProblemData E) (θ : ℝ) (lam : E → ℝ)
    (h : ℝ → E → E) (U : ℝ → E → ℝ) {S₀ S_θ : ℝ → E → ℝ}
    (hS₀ : SolvesStandardHJB ⟨h, D.diffusivity, U⟩ lam S₀)
    (hS_θ : SolvesRiskSensitiveHJB D θ lam S_θ)
    (huniq : ∀ S₁ S₂, SolvesStandardHJB ⟨h, D.diffusivity, U⟩ lam S₁ →
      SolvesStandardHJB ⟨h, D.diffusivity, U⟩ lam S₂ → S₁ = S₂) :
    S₀ = S_θ ↔ ∀ t x, U t x = matchingPotential D θ h S_θ t x := by
  rw [← lemma_matching_condition D θ lam h U hS_θ]
  exact ⟨fun heq ↦ heq ▸ hS₀, fun hS_std ↦ huniq S₀ S_θ hS₀ hS_std⟩

/-- **Lemma 1 specialization to $h = f$ (`letter.tex:404-419`)**: $U = V_{\mathrm{eff}}$. -/
theorem matchingPotential_self_drift_eq_effectivePotential (D : BridgeProblemData E)
    {θ : ℝ} (hθ : θ < 1) {S_θ : ℝ → E → ℝ} {t : ℝ} {x : E} (hS : DifferentiableAt ℝ (S_θ t) x) :
    matchingPotential D θ D.drift S_θ t x =
      effectivePotential D θ (coleHopfTransform θ S_θ) t x := by
  have h1 : 1 - θ ≠ 0 := by linarith
  rw [matchingPotential_apply, effectivePotential_apply,
    scoreEnergy_coleHopfTransform θ hS, sub_self, inner_zero_left, add_zero]
  congr 1; field_simp [h1]

/-- **Lemma 1 optimizer drift coincidence (`letter.tex:404-419`)**: when $h = f$ and
$S_0 = S_\theta$, the reference optimal drift $f_t - \kappa_t \nabla S_0$ equals $f_t + u_t^*$. -/
theorem referenceOptimalTotalDrift_eq_riskSensitiveTotalDrift (D : BridgeProblemData E)
    {θ : ℝ} (hθ : θ < 1) {S_θ : ℝ → E → ℝ} {t : ℝ} {x : E} (hS : DifferentiableAt ℝ (S_θ t) x) :
    D.drift t x - D.diffusivity t • spatialGrad S_θ t x =
      D.drift t x + optimalFeedbackControl D θ (coleHopfTransform θ S_θ) t x := by
  rw [optimalFeedbackControl_coleHopfTransform D hθ hS, neg_smul, sub_eq_add_neg]

/-! ### Section VI: First-order expansion and Proposition 4 -/

/-- First-order density correction $p_1(t, x)$ (`letter.tex:757-763`, `\eqref{eq:p1}`,
Proposition 4). -/
noncomputable def firstOrderDensityCorrection {E : Type*} (φ₀ φ₁ ψ₀ ψ₁ : ℝ → E → ℝ)
    (t : ℝ) (x : E) : ℝ :=
  φ₀ t x * ψ₀ t x * Real.log (ψ₀ t x) + φ₀ t x * ψ₁ t x + φ₁ t x * ψ₀ t x

/-- Definitional equality for `firstOrderDensityCorrection`. -/
lemma firstOrderDensityCorrection_def {E : Type*} (φ₀ φ₁ ψ₀ ψ₁ : ℝ → E → ℝ) (t : ℝ) (x : E) :
    firstOrderDensityCorrection φ₀ φ₁ ψ₀ ψ₁ t x =
      φ₀ t x * ψ₀ t x * Real.log (ψ₀ t x) + φ₀ t x * ψ₁ t x + φ₁ t x * ψ₀ t x := by rfl

/-- Pointwise evaluation of `firstOrderDensityCorrection`. -/
@[simp]
lemma firstOrderDensityCorrection_apply {E : Type*} (φ₀ φ₁ ψ₀ ψ₁ : ℝ → E → ℝ) (t : ℝ) (x : E) :
    firstOrderDensityCorrection φ₀ φ₁ ψ₀ ψ₁ t x =
      φ₀ t x * ψ₀ t x * Real.log (ψ₀ t x) + φ₀ t x * ψ₁ t x + φ₁ t x * ψ₀ t x := by rfl

private lemma hasDerivAt_one_sub_zero : HasDerivAt (fun θ : ℝ ↦ 1 - θ) (-1) 0 := by
  convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id' (0 : ℝ)) using 1; norm_num

private lemma hasDerivAt_inv_one_sub_zero : HasDerivAt (fun θ : ℝ ↦ (1 - θ)⁻¹) 1 0 := by
  convert hasDerivAt_one_sub_zero.inv (by norm_num) using 1; norm_num

/-- **Proposition 4, Part 1 (`\label{prop:first-order}`, `\eqref{eq:p1}`,
`letter.tex:755-764`)**: $\left.\partial_\theta p_\theta^*(t, x)\right|_{\theta=0} = p_1(t, x)$. -/
theorem hasDerivAt_asymmetricFactorDensity_zero {E : Type*}
    {φ_fam ψ_fam : ℝ → ℝ → E → ℝ} {φ₁ ψ₁ : ℝ → E → ℝ} {t : ℝ} {x : E} (hψ₀ : 0 < ψ_fam 0 t x)
    (hφ : HasDerivAt (fun θ ↦ φ_fam θ t x) (φ₁ t x) 0)
    (hψ : HasDerivAt (fun θ ↦ ψ_fam θ t x) (ψ₁ t x) 0) :
    HasDerivAt (fun θ ↦ asymmetricFactorDensity θ (φ_fam θ) (ψ_fam θ) t x)
      (firstOrderDensityCorrection (φ_fam 0) φ₁ (ψ_fam 0) ψ₁ t x) 0 := by
  simp only [asymmetricFactorDensity_apply, firstOrderDensityCorrection_apply]
  have hrpow : HasDerivAt (fun θ ↦ (ψ_fam θ t x) ^ ((1 - θ)⁻¹))
      (ψ₁ t x + ψ_fam 0 t x * Real.log (ψ_fam 0 t x)) 0 := by
    convert hψ.rpow hasDerivAt_inv_one_sub_zero hψ₀ using 1; simp
  convert hφ.mul hrpow using 1; simp; ring

/-- Pointwise first-order logarithmic expansion
$\left.\partial_\theta \log \psi_\theta(t, x)\right|_{\theta=0} =
\psi^{(1)}(t, x) / \psi^{(0)}(t, x)$ (`letter.tex:765,780`). -/
theorem hasDerivAt_log_psi_zero {E : Type*}
    {ψ_fam : ℝ → ℝ → E → ℝ} {ψ₁ : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hψ₀ : 0 < ψ_fam 0 t x) (hψ : HasDerivAt (fun θ ↦ ψ_fam θ t x) (ψ₁ t x) 0) :
    HasDerivAt (fun θ ↦ Real.log (ψ_fam θ t x)) (ψ₁ t x / ψ_fam 0 t x) 0 :=
  hψ.log hψ₀.ne'

/-- First-order backward PDE for $\psi^{(1)}$ with source $V \psi^{(0)}$ (`letter.tex:748-749`). -/
def SolvesFirstOrderBackwardPDE (D : BridgeProblemData E) (ψ₀ ψ₁ : ℝ → E → ℝ) : Prop :=
  ∀ t x, -timeDeriv ψ₁ t x + D.potential t x * ψ₁ t x - D.potential t x * ψ₀ t x =
    ⟪D.drift t x, spatialGrad ψ₁ t x⟫_ℝ + D.diffusivity t / 2 * spatialLaplacian ψ₁ t x

/-- Definitional equality for `SolvesFirstOrderBackwardPDE`. -/
lemma solvesFirstOrderBackwardPDE_def (D : BridgeProblemData E) (ψ₀ ψ₁ : ℝ → E → ℝ) :
    SolvesFirstOrderBackwardPDE D ψ₀ ψ₁ =
      (∀ t x, -timeDeriv ψ₁ t x + D.potential t x * ψ₁ t x - D.potential t x * ψ₀ t x =
        ⟪D.drift t x, spatialGrad ψ₁ t x⟫_ℝ +
          D.diffusivity t / 2 * spatialLaplacian ψ₁ t x) := by rfl

/-- First-order forward PDE for $\varphi^{(1)}$ with negative score-energy source
$-\frac{\kappa_t}{2} \|\nabla \log \psi^{(0)}\|^2 \varphi^{(0)}$ (`letter.tex:749-751`). -/
def SolvesFirstOrderForwardPDE (D : BridgeProblemData E) (ψ₀ φ₀ φ₁ : ℝ → E → ℝ) : Prop :=
  ∀ t x, timeDeriv φ₁ t x =
    -spatialDiv (fun y ↦ φ₁ t y • D.drift t y) x +
      D.diffusivity t / 2 * spatialLaplacian φ₁ t x -
      D.potential t x * φ₁ t x - D.diffusivity t / 2 * scoreEnergy ψ₀ t x * φ₀ t x

/-- Definitional equality for `SolvesFirstOrderForwardPDE`. -/
lemma solvesFirstOrderForwardPDE_def (D : BridgeProblemData E) (ψ₀ φ₀ φ₁ : ℝ → E → ℝ) :
    SolvesFirstOrderForwardPDE D ψ₀ φ₀ φ₁ =
      (∀ t x, timeDeriv φ₁ t x =
        -spatialDiv (fun y ↦ φ₁ t y • D.drift t y) x +
          D.diffusivity t / 2 * spatialLaplacian φ₁ t x -
          D.potential t x * φ₁ t x - D.diffusivity t / 2 * scoreEnergy ψ₀ t x * φ₀ t x) := by rfl

/-- Linearised Fokker–Planck equation for the first-order density correction $p_1$
(`letter.tex:766-774`, `\eqref{eq:p1-cons}`, Proposition 4). -/
def SolvesFirstOrderFokkerPlanck (D : BridgeProblemData E) (ψ₀ p₀ χ p₁ : ℝ → E → ℝ) : Prop :=
  ∀ t x, timeDeriv p₁ t x =
    -spatialDiv (fun y ↦ p₁ t y • (D.drift t y + D.diffusivity t • logGrad ψ₀ t y)) x +
      D.diffusivity t / 2 * spatialLaplacian p₁ t x -
      D.diffusivity t * spatialDiv (fun y ↦ p₀ t y • (logGrad ψ₀ t y + spatialGrad χ t y)) x

/-- Definitional equality for `SolvesFirstOrderFokkerPlanck`. -/
lemma solvesFirstOrderFokkerPlanck_def (D : BridgeProblemData E) (ψ₀ p₀ χ p₁ : ℝ → E → ℝ) :
    SolvesFirstOrderFokkerPlanck D ψ₀ p₀ χ p₁ =
      (∀ t x, timeDeriv p₁ t x =
        -spatialDiv (fun y ↦ p₁ t y • (D.drift t y + D.diffusivity t • logGrad ψ₀ t y)) x +
          D.diffusivity t / 2 * spatialLaplacian p₁ t x -
          D.diffusivity t *
            spatialDiv (fun y ↦ p₀ t y • (logGrad ψ₀ t y + spatialGrad χ t y)) x) := by rfl

/-- Differentiating `\eqref{eq:psi-rs}` at $\theta = 0$ yields the first-order backward PDE
with source $V \psi^{(0)}$ (`letter.tex:747-749`). -/
theorem solvesFirstOrderBackwardPDE_of_theta_deriv (D : BridgeProblemData E)
    {ψ_fam : ℝ → ℝ → E → ℝ} {ψ₁ : ℝ → E → ℝ}
    (hpde : ∀ θ t x,
      -timeDeriv (ψ_fam θ) t x + (1 - θ) * D.potential t x * ψ_fam θ t x =
        ⟪D.drift t x, spatialGrad (ψ_fam θ) t x⟫_ℝ +
          D.diffusivity t / 2 * spatialLaplacian (ψ_fam θ) t x)
    (hψ : ∀ t x, HasDerivAt (fun θ ↦ ψ_fam θ t x) (ψ₁ t x) 0)
    (hdt : ∀ t x, HasDerivAt (fun θ ↦ timeDeriv (ψ_fam θ) t x) (timeDeriv ψ₁ t x) 0)
    (hgrad : ∀ t x, HasDerivAt (fun θ ↦ spatialGrad (ψ_fam θ) t x) (spatialGrad ψ₁ t x) 0)
    (hlap : ∀ t x, HasDerivAt (fun θ ↦ spatialLaplacian (ψ_fam θ) t x)
      (spatialLaplacian ψ₁ t x) 0) :
    SolvesFirstOrderBackwardPDE D (ψ_fam 0) ψ₁ := by
  rw [solvesFirstOrderBackwardPDE_def]; intro t x
  have hlhs := (hdt t x).fun_neg.fun_add
    ((hasDerivAt_one_sub_zero.mul_const (D.potential t x)).fun_mul (hψ t x))
  have hrhs := ((hasDerivAt_const (0 : ℝ) (D.drift t x)).inner ℝ (hgrad t x)).fun_add
    ((hlap t x).const_mul (D.diffusivity t / 2))
  have hfun : (fun θ ↦ -timeDeriv (ψ_fam θ) t x + (1 - θ) * D.potential t x * ψ_fam θ t x) =
      fun θ ↦ ⟪D.drift t x, spatialGrad (ψ_fam θ) t x⟫_ℝ +
        D.diffusivity t / 2 * spatialLaplacian (ψ_fam θ) t x := funext fun θ ↦ hpde θ t x
  rw [hfun] at hlhs
  have heq := hlhs.unique hrhs
  rw [inner_zero_left] at heq; linarith

/-- First-order $\theta$-derivative of $V_{\mathrm{eff}}$ at $\theta = 0$
(`letter.tex:310,749-751`). -/
theorem hasDerivAt_effectivePotential_zero (D : BridgeProblemData E)
    {ψ_fam : ℝ → ℝ → E → ℝ} {s' : ℝ} {t : ℝ} {x : E}
    (hscore : HasDerivAt (fun θ ↦ scoreEnergy (ψ_fam θ) t x) s' 0) :
    HasDerivAt (fun θ ↦ effectivePotential D θ (ψ_fam θ) t x)
      (D.diffusivity t / 2 * scoreEnergy (ψ_fam 0) t x) 0 := by
  have hcoeff : HasDerivAt (fun θ : ℝ ↦ D.diffusivity t * θ / (2 * (1 - θ) ^ 2))
      (D.diffusivity t / 2) 0 := by
    have hnum : HasDerivAt (fun θ : ℝ ↦ D.diffusivity t * θ) (D.diffusivity t * 1) 0 :=
      (hasDerivAt_id' (0 : ℝ)).const_mul (D.diffusivity t)
    have hden : HasDerivAt (fun θ : ℝ ↦ 2 * (1 - θ) ^ 2)
        (2 * ((2 : ℕ) * (1 - (0 : ℝ)) ^ (2 - 1) * (-1))) 0 :=
      (hasDerivAt_one_sub_zero.pow 2).const_mul 2
    convert hnum.div hden (by norm_num) using 1; ring
  have hfun : (fun θ ↦ effectivePotential D θ (ψ_fam θ) t x) =
      fun θ ↦ D.potential t x +
        (D.diffusivity t * θ / (2 * (1 - θ) ^ 2)) * scoreEnergy (ψ_fam θ) t x :=
    funext fun θ ↦ effectivePotential_apply D θ (ψ_fam θ) t x
  rw [hfun]
  convert (hasDerivAt_const (0 : ℝ) (D.potential t x)).add (hcoeff.mul hscore) using 1; ring

/-- Differentiating `\eqref{eq:G-fwd}` at $\theta = 0$ yields the first-order forward PDE with
source $-\frac{\kappa_t}{2} \|\nabla \log \psi^{(0)}\|^2 \varphi^{(0)}$ (`letter.tex:749-751`). -/
theorem solvesFirstOrderForwardPDE_of_theta_deriv (D : BridgeProblemData E)
    {ψ_fam φ_fam : ℝ → ℝ → E → ℝ} {φ₁ : ℝ → E → ℝ} {s' : ℝ → E → ℝ}
    (hpde : ∀ θ, SolvesForwardEffectivePDE D θ (ψ_fam θ) (φ_fam θ))
    (hscore : ∀ t x, HasDerivAt (fun θ ↦ scoreEnergy (ψ_fam θ) t x) (s' t x) 0)
    (hφ : ∀ t x, HasDerivAt (fun θ ↦ φ_fam θ t x) (φ₁ t x) 0)
    (hdt : ∀ t x, HasDerivAt (fun θ ↦ timeDeriv (φ_fam θ) t x) (timeDeriv φ₁ t x) 0)
    (hdiv : ∀ t x, HasDerivAt (fun θ ↦ spatialDiv (fun y ↦ φ_fam θ t y • D.drift t y) x)
      (spatialDiv (fun y ↦ φ₁ t y • D.drift t y) x) 0)
    (hlap : ∀ t x, HasDerivAt (fun θ ↦ spatialLaplacian (φ_fam θ) t x)
      (spatialLaplacian φ₁ t x) 0) :
    SolvesFirstOrderForwardPDE D (ψ_fam 0) (φ_fam 0) φ₁ := by
  rw [solvesFirstOrderForwardPDE_def]; intro t x
  have hprod := (hasDerivAt_effectivePotential_zero D (hscore t x)).mul (hφ t x)
  have hrhs := ((hdiv t x).neg.add ((hlap t x).const_mul (D.diffusivity t / 2))).sub hprod
  have hfun : (fun θ ↦ timeDeriv (φ_fam θ) t x) =
      fun θ ↦ -spatialDiv (fun y ↦ φ_fam θ t y • D.drift t y) x +
        D.diffusivity t / 2 * spatialLaplacian (φ_fam θ) t x -
        effectivePotential D θ (ψ_fam θ) t x * φ_fam θ t x :=
    funext fun θ ↦ by have h := hpde θ; rw [solvesForwardEffectivePDE_def] at h; exact h t x
  have hdt' := hdt t x; rw [hfun] at hdt'
  have heq := hdt'.unique hrhs; rw [effectivePotential_zero] at heq; linarith

/-- First-order $\theta$-derivative of the optimal feedback control $u_\theta^*(t, x)$ at
$\theta = 0$ (`letter.tex:779-782`). -/
theorem hasDerivAt_optimalFeedbackControl_zero (D : BridgeProblemData E)
    {ψ_fam : ℝ → ℝ → E → ℝ} {χ : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hlog : HasDerivAt (fun θ ↦ logGrad (ψ_fam θ) t x) (spatialGrad χ t x) 0) :
    HasDerivAt (fun θ ↦ optimalFeedbackControl D θ (ψ_fam θ) t x)
      (D.diffusivity t • (logGrad (ψ_fam 0) t x + spatialGrad χ t x)) 0 := by
  have hfun : (fun θ ↦ optimalFeedbackControl D θ (ψ_fam θ) t x) =
      fun θ ↦ (D.diffusivity t / (1 - θ)) • logGrad (ψ_fam θ) t x :=
    funext fun θ ↦ optimalFeedbackControl_apply D θ (ψ_fam θ) t x
  rw [hfun]
  have hcoeff : HasDerivAt (fun θ : ℝ ↦ D.diffusivity t / (1 - θ)) (D.diffusivity t) 0 := by
    simpa [div_eq_mul_inv] using hasDerivAt_inv_one_sub_zero.const_mul (D.diffusivity t)
  convert hcoeff.smul hlog using 1; rw [sub_zero, div_one, smul_add, add_comm]

/-- First-order $\theta$-derivative of the controlled Fokker–Planck probability flux at $\theta = 0$
(`letter.tex:770-782`). -/
theorem hasDerivAt_fokkerPlanck_flux_zero (D : BridgeProblemData E)
    {ψ_fam p_fam : ℝ → ℝ → E → ℝ} {χ p₁ : ℝ → E → ℝ} {t : ℝ} {y : E}
    (hp : HasDerivAt (fun θ ↦ p_fam θ t y) (p₁ t y) 0)
    (hlog : HasDerivAt (fun θ ↦ logGrad (ψ_fam θ) t y) (spatialGrad χ t y) 0) :
    HasDerivAt
      (fun θ ↦ p_fam θ t y • (D.drift t y + optimalFeedbackControl D θ (ψ_fam θ) t y))
      (p₁ t y • (D.drift t y + D.diffusivity t • logGrad (ψ_fam 0) t y) +
        D.diffusivity t • (p_fam 0 t y • (logGrad (ψ_fam 0) t y + spatialGrad χ t y))) 0 := by
  have hdrift : HasDerivAt (fun θ ↦ D.drift t y + optimalFeedbackControl D θ (ψ_fam θ) t y)
      (D.diffusivity t • (logGrad (ψ_fam 0) t y + spatialGrad χ t y)) 0 := by
    convert (hasDerivAt_const (0 : ℝ) (D.drift t y)).add
      (hasDerivAt_optimalFeedbackControl_zero D hlog) using 1
    rw [zero_add]
  convert hp.smul hdrift using 1
  rw [optimalFeedbackControl_apply, sub_zero, div_one,
    smul_comm (p_fam 0 t y) (D.diffusivity t), add_comm]

/-- **Proposition 4, Part 2 (`\label{prop:first-order}`, `\eqref{eq:p1-cons}`,
`letter.tex:765-784`)**:
Differentiating the controlled Fokker–Planck equation for $p_\theta^*$ at $\theta = 0$ yields the
linearised Fokker–Planck equation `\eqref{eq:p1-cons}` for $p_1$. -/
theorem prop_first_order_fokkerPlanck (D : BridgeProblemData E)
    {ψ_fam p_fam : ℝ → ℝ → E → ℝ} {χ p₁ : ℝ → E → ℝ}
    (hfp : ∀ θ, SolvesControlledFokkerPlanck D
      (optimalFeedbackControl D θ (ψ_fam θ)) (p_fam θ))
    (hdt : ∀ t x, HasDerivAt (fun θ ↦ timeDeriv (p_fam θ) t x) (timeDeriv p₁ t x) 0)
    (hdiv : ∀ t x, HasDerivAt
      (fun θ ↦ spatialDiv
        (fun y ↦ p_fam θ t y • (D.drift t y + optimalFeedbackControl D θ (ψ_fam θ) t y)) x)
      (spatialDiv
        (fun y ↦ p₁ t y • (D.drift t y + D.diffusivity t • logGrad (ψ_fam 0) t y)) x +
        D.diffusivity t *
          spatialDiv (fun y ↦ p_fam 0 t y • (logGrad (ψ_fam 0) t y + spatialGrad χ t y)) x) 0)
    (hlap : ∀ t x, HasDerivAt (fun θ ↦ spatialLaplacian (p_fam θ) t x)
      (spatialLaplacian p₁ t x) 0) :
    SolvesFirstOrderFokkerPlanck D (ψ_fam 0) (p_fam 0) χ p₁ := by
  rw [solvesFirstOrderFokkerPlanck_def]; intro t x
  have hrhs := (hdiv t x).neg.add ((hlap t x).const_mul (D.diffusivity t / 2))
  have hfun : (fun θ ↦ timeDeriv (p_fam θ) t x) =
      fun θ ↦ -spatialDiv
          (fun y ↦ p_fam θ t y • (D.drift t y + optimalFeedbackControl D θ (ψ_fam θ) t y)) x +
        D.diffusivity t / 2 * spatialLaplacian (p_fam θ) t x :=
    funext fun θ ↦ by have h := hfp θ; rw [solvesControlledFokkerPlanck_def] at h; exact h t x
  have hdt' := hdt t x; rw [hfun] at hdt'
  linarith [hdt'.unique hrhs]

/-- **Proposition 4, Part 3 (`\label{prop:first-order}`, `letter.tex:775,782-783`)**:
Differentiating $\int p_\theta^*(t, x)\,dx = 1$ at $\theta = 0$ yields $\int p_1(t, x)\,dx = 0$. -/
theorem integral_firstOrderDensityCorrection_eq_zero {E : Type*} [MeasurableSpace E]
    (μ : Measure E) {p_fam : ℝ → ℝ → E → ℝ} {p₁ : ℝ → E → ℝ} {t : ℝ}
    (hmass : ∀ θ, ∫ x, p_fam θ t x ∂μ = 1)
    (hderiv : HasDerivAt (fun θ ↦ ∫ x, p_fam θ t x ∂μ) (∫ x, p₁ t x ∂μ) 0) :
    ∫ x, p₁ t x ∂μ = 0 := by
  have hconst : HasDerivAt (fun θ : ℝ ↦ ∫ x, p_fam θ t x ∂μ) 0 0 := by
    simpa [hmass] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  exact hderiv.unique hconst

end Papers.arxiv_2609_27250
