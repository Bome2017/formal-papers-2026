module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel McBride, Pratik Khandagale, Cristina
   Garcia-Cardona, Yen Ting Lin, "Wasserstein Gradient Flows and Forward-Only Diffusion Are Not
   Enough for Multimodal Sampling", arXiv:2610.02081 (v1), https://arxiv.org/abs/2610.02081v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02081.VariationalWGF
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# Fokker--Planck Consolidation, Weighted-$L^2$ Uniqueness, and Spectral Expansion

Continuous-space forward Fokker--Planck operator, backward FODP Kolmogorov generator,
weighted-$L^2(\nu^{-1})$ Dirichlet symmetry and marginal-law uniqueness, equilibrium path-law
distinction, and spectral eigenexpansion decay under standard Lean axioms on
`EuclideanSpace ℝ (Fin D)`.

## Main declarations

* **Fokker--Planck consolidation and backward generator duality**:
  * `Papers.arxiv_2610_02081.fokkerPlanckOp`,
    `Papers.arxiv_2610_02081.neg_eucDiv_wgfKLVelocity_eq_fokkerPlanckOp`,
    `Papers.arxiv_2610_02081.fokkerPlanckOp_eq_eucDiv`,
    `Papers.arxiv_2610_02081.fokkerPlanckOp_self`,
    `Papers.arxiv_2610_02081.fokkerPlanckOp_const_mul`.
  * `Papers.arxiv_2610_02081.fodpGenerator`,
    `Papers.arxiv_2610_02081.fodpGenerator_eq_divFormGenerator`,
    `Papers.arxiv_2610_02081.fodpGenerator_eq_inv_mul_eucDiv`,
    `Papers.arxiv_2610_02081.fokkerPlanckOp_mul_eq_mul_fodpGenerator`,
    `Papers.arxiv_2610_02081.integral_fodpGenerator_mul_eq_integral_mul_fokkerPlanckOp`.
* **Weighted-$L^2(\nu^{-1})$ uniqueness and equilibrium path-law distinction**:
  * `Papers.arxiv_2610_02081.weightedL2Inner`,
    `Papers.arxiv_2610_02081.weightedL2Inner_fokkerPlanckOp_eq_neg_dirichlet`,
    `Papers.arxiv_2610_02081.weightedL2Inner_fokkerPlanckOp_symm`,
    `Papers.arxiv_2610_02081.wgf_fodp_marginal_equivalence`,
    `Papers.arxiv_2610_02081.stationary_wgf_zero_displacement_vs_ou_msd_pos`.
* **Spectral decomposition and exponential relaxation**:
  * `Papers.arxiv_2610_02081.eigenvalue_nonpos_of_fokkerPlanckOp`,
    `Papers.arxiv_2610_02081.fokkerPlanckOp_eq_zero_iff_exists_const_mul`,
    `Papers.arxiv_2610_02081.integral_eq_zero_of_fokkerPlanckOp_eigenfunction`,
    `Papers.arxiv_2610_02081.weightedL2Inner_eq_zero_of_ne_eigenvalues`,
    `Papers.arxiv_2610_02081.eigenExpansion`,
    `Papers.arxiv_2610_02081.hasDerivAt_eigenExpansion_eq_fokkerPlanckOp`,
    `Papers.arxiv_2610_02081.deriv_eigenExpansion_eq_fokkerPlanckOp`,
    `Papers.arxiv_2610_02081.weightedL2Inner_eigenExpansion_sub_le_exp`.

## Source correspondence

`neurips_2026.tex`:
* `\label{sec:theory}` (`\label{eq:FPE1}`, lines 211--253): Fokker--Planck consolidation,
  weighted-$L^2$
  marginal equivalence, path-law distinction at equilibrium, and spectral eigenexpansion.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2610_02081

/-! ### Fokker--Planck Consolidation, Weighted-$L^2$ Uniqueness, and Spectral Expansion -/

section FokkerPlanckAndSpectral

variable {D : ℕ}

private lemma eucGrad_sub_fps {u v : EuclideanSpace ℝ (Fin D) → ℝ}
    {x : EuclideanSpace ℝ (Fin D)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    ProbabilityTheory.eucGrad (fun y ↦ u y - v y) x =
      ProbabilityTheory.eucGrad u x - ProbabilityTheory.eucGrad v x := by
  apply ext_inner_right ℝ; intro w
  rw [ProbabilityTheory.inner_eucGrad]
  change fderiv ℝ (u - v) x w = _
  rw [(hu.hasFDerivAt.sub hv.hasFDerivAt).fderiv, sub_apply,
    inner_sub_left, ProbabilityTheory.inner_eucGrad, ProbabilityTheory.inner_eucGrad]

private lemma eucGrad_mul_fps {u v : EuclideanSpace ℝ (Fin D) → ℝ}
    {x : EuclideanSpace ℝ (Fin D)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    ProbabilityTheory.eucGrad (fun y ↦ u y * v y) x =
      v x • ProbabilityTheory.eucGrad u x + u x • ProbabilityTheory.eucGrad v x := by
  apply ext_inner_right ℝ; intro w
  rw [ProbabilityTheory.inner_eucGrad]
  change fderiv ℝ (u * v) x w = _
  rw [(hu.hasFDerivAt.mul hv.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul,
    inner_add_left, inner_smul_left, RCLike.conj_to_real, ProbabilityTheory.inner_eucGrad]
  ring

private lemma eucGrad_eq_zero_iff_fderiv_eq_zero_fps {u : EuclideanSpace ℝ (Fin D) → ℝ}
    {x : EuclideanSpace ℝ (Fin D)} :
    ProbabilityTheory.eucGrad u x = 0 ↔ fderiv ℝ u x = 0 := by
  constructor
  · intro h
    ext v
    rw [← ProbabilityTheory.inner_eucGrad, h, inner_zero_left, zero_apply]
  · intro h
    apply ext_inner_right ℝ; intro v
    rw [ProbabilityTheory.inner_eucGrad, h, zero_apply, inner_zero_left]

/-- Forward Fokker--Planck operator associated with a target density $\nu$ on
`EuclideanSpace ℝ (Fin D)`:
$\mathcal{L}_{\mathrm{FP}} \rho(x)
= -\nabla_x \cdot (\rho(x) \nabla_x \log \nu(x)) + \Delta_x \rho(x)$. -/
def fokkerPlanckOp (ν ρ : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  -ProbabilityTheory.eucDiv (fun y ↦ ρ y • scoreField ν y) x +
    ProbabilityTheory.eucLaplacian ρ x

/-- Definitional unfolding of `fokkerPlanckOp`. -/
theorem fokkerPlanckOp_def (ν ρ : EuclideanSpace ℝ (Fin D) → ℝ) :
    fokkerPlanckOp ν ρ =
      fun x ↦ -ProbabilityTheory.eucDiv (fun y ↦ ρ y • scoreField ν y) x +
        ProbabilityTheory.eucLaplacian ρ x := rfl

/-- Pointwise evaluation of `fokkerPlanckOp`. -/
@[simp, grind =]
theorem fokkerPlanckOp_apply (ν ρ : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    fokkerPlanckOp ν ρ x =
      -ProbabilityTheory.eucDiv (fun y ↦ ρ y • scoreField ν y) x +
        ProbabilityTheory.eucLaplacian ρ x := rfl

private lemma eucDiv_sub_fps
    {F G : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {x : EuclideanSpace ℝ (Fin D)}
    (hF : ∀ i : Fin D, DifferentiableAt ℝ (fun y ↦ F y i) x)
    (hG : ∀ i : Fin D, DifferentiableAt ℝ (fun y ↦ G y i) x) :
    ProbabilityTheory.eucDiv (fun y ↦ F y - G y) x =
      ProbabilityTheory.eucDiv F x - ProbabilityTheory.eucDiv G x := by
  rw [ProbabilityTheory.eucDiv_apply, ProbabilityTheory.eucDiv_apply,
    ProbabilityTheory.eucDiv_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub : (fun y : EuclideanSpace ℝ (Fin D) ↦ (F y - G y) i) =
      fun y ↦ F y i - G y i := by ext y; simp
  rw [hsub, ProbabilityTheory.eucPartial_apply, ProbabilityTheory.eucPartial_apply,
    ProbabilityTheory.eucPartial_apply]
  change fderiv ℝ ((fun y ↦ F y i) - (fun y ↦ G y i)) x _ = _
  rw [((hF i).hasFDerivAt.sub (hG i).hasFDerivAt).fderiv, sub_apply]

private lemma eucDiv_eucGrad_eq_eucLaplacian
    {ρ : EuclideanSpace ℝ (Fin D) → ℝ}
    (x : EuclideanSpace ℝ (Fin D)) :
    ProbabilityTheory.eucDiv (ProbabilityTheory.eucGrad ρ) x =
      ProbabilityTheory.eucLaplacian ρ x :=
  (ProbabilityTheory.eucLaplacian_eq_eucDiv_eucGrad ρ x).symm

/-- **KL Wasserstein gradient flow equals forward Fokker--Planck operator**: for $C^2$ strictly
positive $\nu, \rho > 0$,
$-\nabla_x \cdot (\rho(x)\,v_{\mathrm{WGF, KL}}(x)) = \mathcal{L}_{\mathrm{FP}} \rho(x)$. -/
theorem neg_eucDiv_wgfKLVelocity_eq_fokkerPlanckOp
    {ν ρ : EuclideanSpace ℝ (Fin D) → ℝ}
    (hν : ContDiff ℝ 2 ν) (hν_pos : ∀ x, 0 < ν x)
    (hρ : ContDiff ℝ 2 ρ) (hρ_pos : ∀ x, 0 < ρ x)
    (x : EuclideanSpace ℝ (Fin D)) :
    -ProbabilityTheory.eucDiv (fun y ↦ ρ y • wgfKLVelocity ν ρ y) x =
      fokkerPlanckOp ν ρ x := by
  have hflux_eq : (fun y ↦ ρ y • wgfKLVelocity ν ρ y) =
      fun y ↦ ρ y • scoreField ν y - ProbabilityTheory.eucGrad ρ y := by
    ext y i
    rw [wgfKLVelocity_apply, smul_sub,
      scoreField_eq_inv_smul_eucGrad (hρ_pos y) (hρ.differentiable (by norm_num) y),
      smul_smul, mul_inv_cancel₀ (hρ_pos y).ne', one_smul]
  have hF_diff : ∀ i : Fin D, DifferentiableAt ℝ (fun y ↦ (ρ y • scoreField ν y) i) x := fun i ↦ by
    have hlog : ContDiff ℝ 2 (fun y ↦ Real.log (ν y)) :=
      hν.log fun y ↦ (hν_pos y).ne'
    have hsc_i : ContDiff ℝ 1 (fun y ↦ scoreField ν y i) := by
      have hc : (fun y ↦ scoreField ν y i) =
          ProbabilityTheory.eucPartial i (fun y ↦ Real.log (ν y)) := by
        ext y; rw [scoreField_apply, ProbabilityTheory.eucGrad_coord]
      rw [hc]
      exact ProbabilityTheory.contDiff_one_eucPartial hlog i
    have hprod_i : (fun y : EuclideanSpace ℝ (Fin D) ↦ (ρ y • scoreField ν y) i) =
        fun y ↦ ρ y * scoreField ν y i := by ext y; simp [smul_eq_mul]
    rw [hprod_i]
    exact ((hρ.of_le (by norm_num)).mul hsc_i).differentiable one_ne_zero x
  have hG_diff : ∀ i : Fin D,
      DifferentiableAt ℝ (fun y ↦ ProbabilityTheory.eucGrad ρ y i) x := fun i ↦ by
    have hc : (fun y ↦ ProbabilityTheory.eucGrad ρ y i) = ProbabilityTheory.eucPartial i ρ := by
      ext y; exact ProbabilityTheory.eucGrad_coord ρ y i
    rw [hc]
    exact (ProbabilityTheory.contDiff_one_eucPartial hρ i).differentiable one_ne_zero x
  rw [hflux_eq, eucDiv_sub_fps hF_diff hG_diff, eucDiv_eucGrad_eq_eucLaplacian x,
    fokkerPlanckOp_apply]
  ring

/-- Divergence-form representation of `fokkerPlanckOp`: for $C^2$ strictly positive $\nu > 0$ and
$C^2$ $\rho$,
$\mathcal{L}_{\mathrm{FP}} \rho(x)
= \nabla_x \cdot \left(\nu(x) \nabla_x \left(\frac{\rho(x)}{\nu(x)}\right)\right)$. -/
theorem fokkerPlanckOp_eq_eucDiv
    {ν ρ : EuclideanSpace ℝ (Fin D) → ℝ}
    (hν : ContDiff ℝ 2 ν) (hν_pos : ∀ x, 0 < ν x)
    (hρ : ContDiff ℝ 2 ρ)
    (x : EuclideanSpace ℝ (Fin D)) :
    fokkerPlanckOp ν ρ x =
      ProbabilityTheory.eucDiv
        (fun y ↦ ν y • ProbabilityTheory.eucGrad (fun z ↦ ρ z / ν z) y) x := by
  have hvec : (fun y ↦ ν y • ProbabilityTheory.eucGrad (fun z ↦ ρ z / ν z) y) =
      fun y ↦ ProbabilityTheory.eucGrad ρ y - ρ y • scoreField ν y := by
    ext y i
    have hν_diff : DifferentiableAt ℝ ν y := hν.differentiable (by norm_num) y
    have hρ_diff : DifferentiableAt ℝ ρ y := hρ.differentiable (by norm_num) y
    have hinv_diff : DifferentiableAt ℝ (fun z ↦ (ν z)⁻¹) y := hν_diff.inv (hν_pos y).ne'
    have hinv_grad : ProbabilityTheory.eucGrad (fun z ↦ (ν z)⁻¹) y =
        -((ν y) ^ 2)⁻¹ • ProbabilityTheory.eucGrad ν y := by
      have hd_inv : DifferentiableAt ℝ (fun u : ℝ ↦ u⁻¹) (ν y) :=
        differentiableAt_inv (hν_pos y).ne'
      rw [ProbabilityTheory.eucGrad_comp_scalar hd_inv hν_diff, deriv_inv, neg_smul]
    have hdiv_eq : (fun z ↦ ρ z / ν z) = fun z ↦ ρ z * (ν z)⁻¹ := by
      ext z; rw [div_eq_mul_inv]
    rw [hdiv_eq, eucGrad_mul_fps hρ_diff hinv_diff, hinv_grad,
      scoreField_eq_inv_smul_eucGrad (hν_pos y) hν_diff]
    simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
    have hne : ν y ≠ 0 := (hν_pos y).ne'
    field_simp [hne]
    ring
  have hG_diff : ∀ i : Fin D,
      DifferentiableAt ℝ (fun y ↦ ProbabilityTheory.eucGrad ρ y i) x := fun i ↦ by
    have hc : (fun y ↦ ProbabilityTheory.eucGrad ρ y i) = ProbabilityTheory.eucPartial i ρ := by
      ext y; exact ProbabilityTheory.eucGrad_coord ρ y i
    rw [hc]
    exact (ProbabilityTheory.contDiff_one_eucPartial hρ i).differentiable one_ne_zero x
  have hF_diff : ∀ i : Fin D, DifferentiableAt ℝ (fun y ↦ (ρ y • scoreField ν y) i) x := fun i ↦ by
    have hlog : ContDiff ℝ 2 (fun y ↦ Real.log (ν y)) :=
      hν.log fun y ↦ (hν_pos y).ne'
    have hsc_i : ContDiff ℝ 1 (fun y ↦ scoreField ν y i) := by
      have hc : (fun y ↦ scoreField ν y i) =
          ProbabilityTheory.eucPartial i (fun y ↦ Real.log (ν y)) := by
        ext y; rw [scoreField_apply, ProbabilityTheory.eucGrad_coord]
      rw [hc]
      exact ProbabilityTheory.contDiff_one_eucPartial hlog i
    have hprod_i : (fun y : EuclideanSpace ℝ (Fin D) ↦ (ρ y • scoreField ν y) i) =
        fun y ↦ ρ y * scoreField ν y i := by ext y; simp [smul_eq_mul]
    rw [hprod_i]
    exact ((hρ.of_le (by norm_num)).mul hsc_i).differentiable one_ne_zero x
  rw [hvec, eucDiv_sub_fps hG_diff hF_diff, eucDiv_eucGrad_eq_eucLaplacian x,
    fokkerPlanckOp_apply]
  ring

/-- Stationarity of the target density under `fokkerPlanckOp`:
$\mathcal{L}_{\mathrm{FP}} \nu = 0$. -/
theorem fokkerPlanckOp_self
    {ν : EuclideanSpace ℝ (Fin D) → ℝ}
    (hν : ContDiff ℝ 2 ν) (hν_pos : ∀ x, 0 < ν x)
    (x : EuclideanSpace ℝ (Fin D)) :
    fokkerPlanckOp ν ν x = 0 := by
  rw [fokkerPlanckOp_eq_eucDiv hν hν_pos hν x]
  have h1 : (fun z ↦ ν z / ν z) = fun _ ↦ (1 : ℝ) := by
    ext z; exact div_self (hν_pos z).ne'
  have hzero : (fun y ↦ ν y • ProbabilityTheory.eucGrad (fun z ↦ ν z / ν z) y) = 0 := by
    ext y i
    rw [h1, ProbabilityTheory.eucGrad_const, smul_zero, Pi.zero_apply]
  rw [hzero, ProbabilityTheory.eucDiv_apply]
  simp [ProbabilityTheory.eucPartial_apply]

/-- Constant multiples of the target density are stationary:
$\mathcal{L}_{\mathrm{FP}} (c \nu) = 0$. -/
theorem fokkerPlanckOp_const_mul
    {ν : EuclideanSpace ℝ (Fin D) → ℝ} (c : ℝ)
    (hν : ContDiff ℝ 2 ν) (hν_pos : ∀ x, 0 < ν x)
    (x : EuclideanSpace ℝ (Fin D)) :
    fokkerPlanckOp ν (fun y ↦ c * ν y) x = 0 := by
  rw [fokkerPlanckOp_eq_eucDiv hν hν_pos (contDiff_const.mul hν) x]
  have hc : (fun z ↦ (c * ν z) / ν z) = fun _ ↦ c := by
    ext z; exact mul_div_cancel_right₀ c (hν_pos z).ne'
  have hzero : (fun y ↦ ν y • ProbabilityTheory.eucGrad (fun z ↦ (c * ν z) / ν z) y) = 0 := by
    ext y i
    rw [hc, ProbabilityTheory.eucGrad_const, smul_zero, Pi.zero_apply]
  rw [hzero, ProbabilityTheory.eucDiv_apply]
  simp [ProbabilityTheory.eucPartial_apply]

/-- Backward Kolmogorov generator of the overdamped forward-only diffusion process
$\mathrm{d}x_t = \nabla_x \log \nu(x_t)\,\mathrm{d}t + \sqrt{2}\,\mathrm{d}w_t$:
$\mathcal{L}_{\mathrm{B}} \varphi(x)
= \langle \nabla_x \log \nu(x), \nabla_x \varphi(x) \rangle + \Delta_x \varphi(x)$. -/
def fodpGenerator (ν φ : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ⟪scoreField ν x, ProbabilityTheory.eucGrad φ x⟫ + ProbabilityTheory.eucLaplacian φ x

/-- Definitional unfolding of `fodpGenerator`. -/
theorem fodpGenerator_def (ν φ : EuclideanSpace ℝ (Fin D) → ℝ) :
    fodpGenerator ν φ =
      fun x ↦ ⟪scoreField ν x, ProbabilityTheory.eucGrad φ x⟫ +
        ProbabilityTheory.eucLaplacian φ x := rfl

/-- Pointwise evaluation of `fodpGenerator`. -/
@[simp, grind =]
theorem fodpGenerator_apply (ν φ : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    fodpGenerator ν φ x =
      ⟪scoreField ν x, ProbabilityTheory.eucGrad φ x⟫ +
        ProbabilityTheory.eucLaplacian φ x := rfl

/-- Exact bridge between `fodpGenerator ν` and the canonical symmetric divergence-form diffusion
generator `ProbabilityTheory.divFormGenerator ν (fun _ ↦ 1)` (unit diffusivity $a \equiv 1$
corresponding to noise coefficient $\sqrt{2}$). -/
theorem fodpGenerator_eq_divFormGenerator
    {ν : EuclideanSpace ℝ (Fin D) → ℝ} (φ : EuclideanSpace ℝ (Fin D) → ℝ)
    {x : EuclideanSpace ℝ (Fin D)} (hν_pos : 0 < ν x) (hν_diff : DifferentiableAt ℝ ν x) :
    fodpGenerator ν φ x =
      ProbabilityTheory.divFormGenerator ν (fun _ ↦ (1 : ℝ)) φ x := by
  rw [fodpGenerator_apply, ProbabilityTheory.divFormGenerator_apply,
    ProbabilityTheory.divFormDrift_apply, ProbabilityTheory.eucGrad_const, add_zero, one_div,
    one_mul, scoreField_eq_inv_smul_eucGrad hν_pos hν_diff]

/-- Divergence-form identity for `fodpGenerator`:
$\mathcal{L}_{\mathrm{B}} \varphi(x) = \nu(x)^{-1} \nabla_x \cdot (\nu(x) \nabla_x \varphi(x))$. -/
theorem fodpGenerator_eq_inv_mul_eucDiv
    {ν φ : EuclideanSpace ℝ (Fin D) → ℝ}
    (hν : ContDiff ℝ 1 ν) (hν_pos : ∀ x, 0 < ν x)
    (hφ : ContDiff ℝ 2 φ)
    (x : EuclideanSpace ℝ (Fin D)) :
    fodpGenerator ν φ x =
      (ν x)⁻¹ *
        ProbabilityTheory.eucDiv (fun y ↦ ν y • ProbabilityTheory.eucGrad φ y) x := by
  rw [fodpGenerator_eq_divFormGenerator φ (hν_pos x) (hν.differentiable one_ne_zero x),
    ProbabilityTheory.divFormGenerator_eq_eucDiv (hν_pos x).ne'
      (hν.differentiable one_ne_zero x) (differentiableAt_const 1) hφ]
  have h1 : (fun y : EuclideanSpace ℝ (Fin D) ↦ (ν y * (1 : ℝ)) • ProbabilityTheory.eucGrad φ y) =
      fun y ↦ ν y • ProbabilityTheory.eucGrad φ y := by ext y i; simp
  rw [h1]

/-- Density-ratio conjugation identity between the forward Fokker--Planck operator and the backward
FODP generator: $\mathcal{L}_{\mathrm{FP}}(\nu h)(x) = \nu(x)\,\mathcal{L}_{\mathrm{B}} h(x)$. -/
theorem fokkerPlanckOp_mul_eq_mul_fodpGenerator
    {ν h : EuclideanSpace ℝ (Fin D) → ℝ}
    (hν : ContDiff ℝ 2 ν) (hν_pos : ∀ x, 0 < ν x)
    (hh : ContDiff ℝ 2 h)
    (x : EuclideanSpace ℝ (Fin D)) :
    fokkerPlanckOp ν (fun y ↦ ν y * h y) x = ν x * fodpGenerator ν h x := by
  rw [fokkerPlanckOp_eq_eucDiv hν hν_pos (hν.mul hh) x,
    fodpGenerator_eq_inv_mul_eucDiv (hν.of_le (by norm_num)) hν_pos hh x]
  have hratio : (fun z ↦ (ν z * h z) / ν z) = h := by
    ext z; exact mul_div_cancel_left₀ (h z) (hν_pos z).ne'
  rw [hratio, mul_inv_cancel_left₀ (hν_pos x).ne']

/-- Formal $L^2(\mathrm{d}x)$ duality between `fodpGenerator ν` and `fokkerPlanckOp ν` for compactly
supported $C^2$ observables $\varphi$:
$\int (\mathcal{L}_{\mathrm{B}} \varphi(x))\,\rho(x)\,\mathrm{d}x
= \int \varphi(x)\,(\mathcal{L}_{\mathrm{FP}} \rho(x))\,\mathrm{d}x$. -/
theorem integral_fodpGenerator_mul_eq_integral_mul_fokkerPlanckOp
    {ν ρ φ : EuclideanSpace ℝ (Fin D) → ℝ}
    (hν : ContDiff ℝ 2 ν) (hν_pos : ∀ x, 0 < ν x)
    (hρ : ContDiff ℝ 2 ρ) (hφ : ContDiff ℝ 2 φ) (hφ_supp : HasCompactSupport φ) :
    (∫ x, fodpGenerator ν φ x * ρ x) = ∫ x, φ x * fokkerPlanckOp ν ρ x := by
  have hφ_c1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hJ : ContDiff ℝ 1 (fun y ↦ ν y • ProbabilityTheory.eucGrad (fun z ↦ ρ z / ν z) y) := by
    have hquot : ContDiff ℝ 2 (fun z ↦ ρ z / ν z) :=
      hρ.div hν fun z ↦ (hν_pos z).ne'
    have hgrad : ContDiff ℝ 1 (ProbabilityTheory.eucGrad (fun z ↦ ρ z / ν z)) := by
      change ContDiff ℝ 1
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin D))).symm ∘
          fderiv ℝ (fun z ↦ ρ z / ν z))
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin D))).symm.contDiff.comp
        (hquot.fderiv_right (by norm_num))
    exact (hν.of_le (by norm_num)).smul hgrad
  have hK : ContDiff ℝ 1 (fun y ↦ ν y • ProbabilityTheory.eucGrad φ y) := by
    have hgrad : ContDiff ℝ 1 (ProbabilityTheory.eucGrad φ) := by
      change ContDiff ℝ 1
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin D))).symm ∘ fderiv ℝ φ)
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin D))).symm.contDiff.comp
        (hφ.fderiv_right (by norm_num))
    exact (hν.of_le (by norm_num)).smul hgrad
  have hsupp_K : HasCompactSupport (fun y ↦ ν y • ProbabilityTheory.eucGrad φ y) := by
    refine HasCompactSupport.mono (hφ_supp.fderiv (𝕜 := ℝ)) fun x hx ↦ ?_
    rw [Function.mem_support] at hx ⊢
    intro h0; apply hx
    rw [eucGrad_eq_zero_iff_fderiv_eq_zero_fps.mpr h0, smul_zero]
  have hrhs : (∫ x, φ x * fokkerPlanckOp ν ρ x) =
      -∫ x, ⟪ν x • ProbabilityTheory.eucGrad (fun z ↦ ρ z / ν z) x,
        ProbabilityTheory.eucGrad φ x⟫ := by
    have hrew : (fun x ↦ φ x * fokkerPlanckOp ν ρ x) =
        fun x ↦ -(φ x * (-ProbabilityTheory.eucDiv
          (fun y ↦ ν y • ProbabilityTheory.eucGrad (fun z ↦ ρ z / ν z) y) x)) := by
      ext x; rw [fokkerPlanckOp_eq_eucDiv hν hν_pos hρ x]; ring
    rw [hrew, integral_neg,
      integral_mul_neg_eucDiv_eq_inner_eucGrad_of_hasCompactSupport hφ_c1 hJ hφ_supp]
  have hlhs : (∫ x, fodpGenerator ν φ x * ρ x) =
      -∫ x, ⟪ν x • ProbabilityTheory.eucGrad φ x,
        ProbabilityTheory.eucGrad (fun z ↦ ρ z / ν z) x⟫ := by
    have hrew : (fun x ↦ fodpGenerator ν φ x * ρ x) =
        fun x ↦ -((ρ x / ν x) *
          (-ProbabilityTheory.eucDiv (fun y ↦ ν y • ProbabilityTheory.eucGrad φ y) x)) := by
      ext x
      rw [fodpGenerator_eq_inv_mul_eucDiv (hν.of_le (by norm_num)) hν_pos hφ x]
      have hne : ν x ≠ 0 := (hν_pos x).ne'
      field_simp [hne]
    have hquot_c1 : ContDiff ℝ 1 (fun z ↦ ρ z / ν z) :=
      (hρ.div hν fun z ↦ (hν_pos z).ne').of_le (by norm_num)
    have hKi : ∀ i : Fin D,
        ContDiff ℝ 1 (fun x ↦ (ν x • ProbabilityTheory.eucGrad φ x) i) := fun i ↦
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ).contDiff).comp hK
    have hsupp_Ki : ∀ i : Fin D,
        HasCompactSupport (fun x ↦ (ν x • ProbabilityTheory.eucGrad φ x) i) := fun i ↦ by
      refine hsupp_K.mono fun x hx ↦ ?_
      rw [Function.mem_support] at hx ⊢
      intro h0; apply hx; simp [h0]
    have hibp := integral_mul_neg_eucDiv_eq_inner_eucGrad_of_integrable
      (φ := fun z ↦ ρ z / ν z) (J := fun y ↦ ν y • ProbabilityTheory.eucGrad φ y)
      (hquot_c1.differentiable one_ne_zero)
      (fun i ↦ (hKi i).differentiable one_ne_zero)
      (fun i ↦ (hquot_c1.continuous.mul (hKi i).continuous).integrable_of_hasCompactSupport
        (hsupp_Ki i).mul_left)
      (fun i ↦ ((ProbabilityTheory.continuous_eucPartial hquot_c1 i).mul
        (hKi i).continuous).integrable_of_hasCompactSupport (hsupp_Ki i).mul_left)
      (fun i ↦ by
        have hsupp_div : HasCompactSupport
            (ProbabilityTheory.eucPartial i (fun y ↦ (ν y • ProbabilityTheory.eucGrad φ y) i)) := by
          refine HasCompactSupport.mono ((hsupp_Ki i).fderiv (𝕜 := ℝ)) fun x hx ↦ ?_
          rw [Function.mem_support] at hx ⊢
          intro h0; apply hx
          rw [ProbabilityTheory.eucPartial_apply, h0, zero_apply]
        exact (hquot_c1.continuous.mul
          (ProbabilityTheory.continuous_eucPartial (hKi i) i)).integrable_of_hasCompactSupport
          hsupp_div.mul_left)
    rw [hrew, integral_neg, hibp]
  rw [hlhs, hrhs]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [inner_smul_left, inner_smul_left, RCLike.conj_to_real, real_inner_comm]

/-- Weighted inner product $\langle f, g \rangle_{\nu^{-1}}
= \int_{\mathbb{R}^D} f(x) g(x) \nu(x)^{-1}\,\mathrm{d}x$ on $L^2(\nu^{-1})$ in which the forward
Fokker--Planck operator $\mathcal{L}_{\mathrm{FP}}$ is symmetric and nonpositive. -/
def weightedL2Inner (ν f g : EuclideanSpace ℝ (Fin D) → ℝ) : ℝ :=
  ∫ x, f x * g x / ν x

/-- Definitional unfolding of `weightedL2Inner`. -/
theorem weightedL2Inner_def (ν f g : EuclideanSpace ℝ (Fin D) → ℝ) :
    weightedL2Inner ν f g = ∫ x, f x * g x / ν x := rfl

/-- Evaluation formula for `weightedL2Inner`. -/
@[simp, grind =]
theorem weightedL2Inner_apply (ν f g : EuclideanSpace ℝ (Fin D) → ℝ) :
    weightedL2Inner ν f g = ∫ x, f x * g x / ν x := rfl

/-- Symmetry of `weightedL2Inner`:
$\langle f, g \rangle_{\nu^{-1}} = \langle g, f \rangle_{\nu^{-1}}$. -/
theorem weightedL2Inner_comm (ν f g : EuclideanSpace ℝ (Fin D) → ℝ) :
    weightedL2Inner ν f g = weightedL2Inner ν g f := by
  simp_rw [weightedL2Inner_apply, mul_comm (f _) (g _)]

/-- Nonnegativity of $\langle f, f \rangle_{\nu^{-1}}$ for positive target density $\nu > 0$. -/
theorem weightedL2Inner_self_nonneg {ν : EuclideanSpace ℝ (Fin D) → ℝ}
    (hν_pos : ∀ x, 0 < ν x) (f : EuclideanSpace ℝ (Fin D) → ℝ) :
    0 ≤ weightedL2Inner ν f f := by
  rw [weightedL2Inner_apply]
  exact integral_nonneg fun x ↦ div_nonneg (mul_self_nonneg (f x)) (hν_pos x).le

/-- Weighted-$L^2(\nu^{-1})$ Dirichlet-form identity for `fokkerPlanckOp`: under whole-space
integration-by-parts integrability (satisfied for both compactly supported perturbations and
Gaussian/confining eigenmodes),
$\langle \mathcal{L}_{\mathrm{FP}} f, g \rangle_{\nu^{-1}}
= -\int \langle \nabla(f/\nu)(x), \nabla(g/\nu)(x) \rangle \nu(x)\,\mathrm{d}x$. -/
theorem weightedL2Inner_fokkerPlanckOp_eq_neg_dirichlet
    {ν f g : EuclideanSpace ℝ (Fin D) → ℝ}
    (hν : ContDiff ℝ 2 ν) (hν_pos : ∀ x, 0 < ν x)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hprod_int : ∀ i : Fin D,
      Integrable
        (fun x ↦ (g x / ν x) *
          (ν x * ProbabilityTheory.eucGrad (fun z ↦ f z / ν z) x i)) volume)
    (hgrad_int : ∀ i : Fin D,
      Integrable
        (fun x ↦ ProbabilityTheory.eucPartial i (fun z ↦ g z / ν z) x *
          (ν x * ProbabilityTheory.eucGrad (fun z ↦ f z / ν z) x i)) volume)
    (hdiv_int : ∀ i : Fin D,
      Integrable
        (fun x ↦ (g x / ν x) *
          ProbabilityTheory.eucPartial i
            (fun y ↦ ν y * ProbabilityTheory.eucGrad (fun z ↦ f z / ν z) y i) x) volume) :
    weightedL2Inner ν (fokkerPlanckOp ν f) g =
      -∫ x, ⟪ProbabilityTheory.eucGrad (fun z ↦ f z / ν z) x,
        ProbabilityTheory.eucGrad (fun z ↦ g z / ν z) x⟫ * ν x := by
  let J : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) :=
    fun y ↦ ν y • ProbabilityTheory.eucGrad (fun z ↦ f z / ν z) y
  have hJi_eq : ∀ i : Fin D, (fun y ↦ J y i) =
      fun y ↦ ν y * ProbabilityTheory.eucGrad (fun z ↦ f z / ν z) y i := fun i ↦ by
    ext y; simp [J, smul_eq_mul]
  have hJi_diff : ∀ i : Fin D, Differentiable ℝ (fun y ↦ J y i) := fun i ↦ by
    have hquot : ContDiff ℝ 2 (fun z ↦ f z / ν z) :=
      hf.div hν fun z ↦ (hν_pos z).ne'
    have hc : (fun y ↦ ν y * ProbabilityTheory.eucGrad (fun z ↦ f z / ν z) y i) =
        fun y ↦ ν y * ProbabilityTheory.eucPartial i (fun z ↦ f z / ν z) y := by
      ext y; rw [ProbabilityTheory.eucGrad_coord]
    rw [hJi_eq i, hc]
    exact ((hν.of_le (by norm_num)).mul
      (ProbabilityTheory.contDiff_one_eucPartial hquot i)).differentiable one_ne_zero
  have hquot_g : ContDiff ℝ 1 (fun z ↦ g z / ν z) :=
    hg.div (hν.of_le (by norm_num)) fun z ↦ (hν_pos z).ne'
  have hibp := integral_mul_neg_eucDiv_eq_inner_eucGrad_of_integrable
    (φ := fun z ↦ g z / ν z) (J := J)
    (hquot_g.differentiable one_ne_zero) hJi_diff
    (fun i ↦ by
      have heq : (fun x ↦ (g x / ν x) * J x i) =
          fun x ↦ (g x / ν x) * (ν x * ProbabilityTheory.eucGrad (fun z ↦ f z / ν z) x i) := by
        ext x; simp [J, smul_eq_mul]
      rw [heq]; exact hprod_int i)
    (fun i ↦ by
      have heq : (fun x ↦ ProbabilityTheory.eucPartial i (fun z ↦ g z / ν z) x * J x i) =
          fun x ↦ ProbabilityTheory.eucPartial i (fun z ↦ g z / ν z) x *
            (ν x * ProbabilityTheory.eucGrad (fun z ↦ f z / ν z) x i) := by
        ext x; simp [J, smul_eq_mul]
      rw [heq]; exact hgrad_int i)
    (fun i ↦ by
      have heq : (fun x ↦ (g x / ν x) *
          ProbabilityTheory.eucPartial i (fun y ↦ J y i) x) =
          fun x ↦ (g x / ν x) * ProbabilityTheory.eucPartial i
            (fun y ↦ ν y * ProbabilityTheory.eucGrad (fun z ↦ f z / ν z) y i) x := by
        ext x; simp [J, smul_eq_mul]
      rw [heq]; exact hdiv_int i)
  have hlhs : (fun x ↦ fokkerPlanckOp ν f x * g x / ν x) =
      fun x ↦ -((g x / ν x) * (-ProbabilityTheory.eucDiv J x)) := by
    ext x
    rw [fokkerPlanckOp_eq_eucDiv hν hν_pos hf x]
    ring
  rw [weightedL2Inner_apply, hlhs, integral_neg, hibp]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp [J]
  rw [inner_smul_left, RCLike.conj_to_real, mul_comm]

/-- Self-adjoint symmetry of `fokkerPlanckOp` in $L^2(\nu^{-1})$:
$\langle \mathcal{L}_{\mathrm{FP}} f, g \rangle_{\nu^{-1}}
= \langle f, \mathcal{L}_{\mathrm{FP}} g \rangle_{\nu^{-1}}$. -/
theorem weightedL2Inner_fokkerPlanckOp_symm
    {ν f g : EuclideanSpace ℝ (Fin D) → ℝ}
    (hν : ContDiff ℝ 2 ν) (hν_pos : ∀ x, 0 < ν x)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hprod_fg : ∀ i : Fin D,
      Integrable
        (fun x ↦ (g x / ν x) *
          (ν x * ProbabilityTheory.eucGrad (fun z ↦ f z / ν z) x i)) volume)
    (hgrad_fg : ∀ i : Fin D,
      Integrable
        (fun x ↦ ProbabilityTheory.eucPartial i (fun z ↦ g z / ν z) x *
          (ν x * ProbabilityTheory.eucGrad (fun z ↦ f z / ν z) x i)) volume)
    (hdiv_fg : ∀ i : Fin D,
      Integrable
        (fun x ↦ (g x / ν x) *
          ProbabilityTheory.eucPartial i
            (fun y ↦ ν y * ProbabilityTheory.eucGrad (fun z ↦ f z / ν z) y i) x) volume)
    (hprod_gf : ∀ i : Fin D,
      Integrable
        (fun x ↦ (f x / ν x) *
          (ν x * ProbabilityTheory.eucGrad (fun z ↦ g z / ν z) x i)) volume)
    (hgrad_gf : ∀ i : Fin D,
      Integrable
        (fun x ↦ ProbabilityTheory.eucPartial i (fun z ↦ f z / ν z) x *
          (ν x * ProbabilityTheory.eucGrad (fun z ↦ g z / ν z) x i)) volume)
    (hdiv_gf : ∀ i : Fin D,
      Integrable
        (fun x ↦ (f x / ν x) *
          ProbabilityTheory.eucPartial i
            (fun y ↦ ν y * ProbabilityTheory.eucGrad (fun z ↦ g z / ν z) y i) x) volume) :
    weightedL2Inner ν (fokkerPlanckOp ν f) g =
      weightedL2Inner ν f (fokkerPlanckOp ν g) := by
  rw [weightedL2Inner_comm ν f (fokkerPlanckOp ν g),
    weightedL2Inner_fokkerPlanckOp_eq_neg_dirichlet hν hν_pos hf (hg.of_le (by norm_num))
      hprod_fg hgrad_fg hdiv_fg,
    weightedL2Inner_fokkerPlanckOp_eq_neg_dirichlet hν hν_pos hg (hf.of_le (by norm_num))
      hprod_gf hgrad_gf hdiv_gf]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [real_inner_comm]

/-- **Marginal-law equivalence of canonical KL-WGF and FODP** (Sec. 2.1): if $\rho_{\mathrm{WGF}}$
solves the KL-WGF continuity equation $\partial_t \rho = -\nabla \cdot (\rho v_{\mathrm{WGF, KL}})$
and $\rho_{\mathrm{FODP}}$ solves the forward Fokker--Planck equation
$\partial_t \rho = \mathcal{L}_{\mathrm{FP}} \rho$ on $[0, T]$ from the same initial density
$\rho_{\mathrm{WGF}}(0) = \rho_{\mathrm{FODP}}(0)$, with finite $L^2(\nu^{-1})$ difference norm and
valid integration by parts on $(0, T)$, then $\rho_{\mathrm{WGF}}(t) = \rho_{\mathrm{FODP}}(t)$
everywhere on $[0, T] \times \mathbb{R}^D$. -/
theorem wgf_fodp_marginal_equivalence
    {ν : EuclideanSpace ℝ (Fin D) → ℝ}
    {ρ₁ ρ₂ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    {T : ℝ}
    (hν : ContDiff ℝ 2 ν) (hν_pos : ∀ x, 0 < ν x)
    (hρ₁_reg : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (ρ₁ t))
    (hρ₁_pos : ∀ t ∈ Icc 0 T, ∀ x, 0 < ρ₁ t x)
    (hρ₂_reg : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (ρ₂ t))
    (hinit : ∀ x, ρ₁ 0 x = ρ₂ 0 x)
    (hwgf_pde : ∀ t ∈ Ico 0 T, ∀ x,
      deriv (fun s ↦ ρ₁ s x) t =
        -ProbabilityTheory.eucDiv (fun y ↦ ρ₁ t y • wgfKLVelocity ν (ρ₁ t) y) x)
    (hfodp_pde : ∀ t ∈ Ico 0 T, ∀ x,
      deriv (fun s ↦ ρ₂ s x) t = fokkerPlanckOp ν (ρ₂ t) x)
    (henergy_cont : ContinuousOn
      (fun t ↦ weightedL2Inner ν (fun x ↦ ρ₁ t x - ρ₂ t x) (fun x ↦ ρ₁ t x - ρ₂ t x))
      (Icc 0 T))
    (henergy_deriv : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt
        (fun s ↦ weightedL2Inner ν (fun x ↦ ρ₁ s x - ρ₂ s x) (fun x ↦ ρ₁ s x - ρ₂ s x))
        (2 * ∫ x, (deriv (fun s ↦ ρ₁ s x) t - deriv (fun s ↦ ρ₂ s x) t) *
          (ρ₁ t x - ρ₂ t x) / ν x)
        (Ici t) t)
    (hibp_prod : ∀ t ∈ Ico 0 T, ∀ i : Fin D,
      Integrable
        (fun x ↦ ((ρ₁ t x - ρ₂ t x) / ν x) *
          (ν x * ProbabilityTheory.eucGrad (fun z ↦ (ρ₁ t z - ρ₂ t z) / ν z) x i)) volume)
    (hibp_grad : ∀ t ∈ Ico 0 T, ∀ i : Fin D,
      Integrable
        (fun x ↦ ProbabilityTheory.eucPartial i (fun z ↦ (ρ₁ t z - ρ₂ t z) / ν z) x *
          (ν x * ProbabilityTheory.eucGrad (fun z ↦ (ρ₁ t z - ρ₂ t z) / ν z) x i)) volume)
    (hibp_div : ∀ t ∈ Ico 0 T, ∀ i : Fin D,
      Integrable
        (fun x ↦ ((ρ₁ t x - ρ₂ t x) / ν x) *
          ProbabilityTheory.eucPartial i
            (fun y ↦ ν y * ProbabilityTheory.eucGrad (fun z ↦ (ρ₁ t z - ρ₂ t z) / ν z) y i) x)
        volume)
    (hsq_int : ∀ t ∈ Icc 0 T,
      Integrable (fun x ↦ (ρ₁ t x - ρ₂ t x) * (ρ₁ t x - ρ₂ t x) / ν x) volume) :
    ∀ t ∈ Icc 0 T, ∀ x, ρ₁ t x = ρ₂ t x := by
  let E : ℝ → ℝ := fun t ↦
    weightedL2Inner ν (fun x ↦ ρ₁ t x - ρ₂ t x) (fun x ↦ ρ₁ t x - ρ₂ t x)
  have hE0 : E 0 ≤ 0 := by
    change weightedL2Inner ν (fun x ↦ ρ₁ 0 x - ρ₂ 0 x) (fun x ↦ ρ₁ 0 x - ρ₂ 0 x) ≤ 0
    rw [weightedL2Inner_apply]
    simp_rw [hinit, sub_self, zero_mul, zero_div]
    rw [integral_zero]
  have hE_le : ∀ t ∈ Icc 0 T, E t ≤ 0 := by
    have hB : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 T) := continuousOn_const
    have hB' : ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Ici t) t :=
      fun t _ ↦ hasDerivWithinAt_const t (Ici t) 0
    have hbound : ∀ t ∈ Ico 0 T,
        2 * (∫ x, (deriv (fun s ↦ ρ₁ s x) t - deriv (fun s ↦ ρ₂ s x) t) *
          (ρ₁ t x - ρ₂ t x) / ν x) ≤ 0 := fun t ht ↦ by
      have ht_icc : t ∈ Icc 0 T := Ico_subset_Icc_self ht
      let w : EuclideanSpace ℝ (Fin D) → ℝ := fun x ↦ ρ₁ t x - ρ₂ t x
      have hw_reg : ContDiff ℝ 2 w := (hρ₁_reg t ht_icc).sub (hρ₂_reg t ht_icc)
      have hpde_w : ∀ x,
          deriv (fun s ↦ ρ₁ s x) t - deriv (fun s ↦ ρ₂ s x) t = fokkerPlanckOp ν w x := fun x ↦ by
        rw [hwgf_pde t ht x,
          neg_eucDiv_wgfKLVelocity_eq_fokkerPlanckOp hν hν_pos (hρ₁_reg t ht_icc)
            (hρ₁_pos t ht_icc) x,
          hfodp_pde t ht x,
          fokkerPlanckOp_eq_eucDiv hν hν_pos (hρ₁_reg t ht_icc) x,
          fokkerPlanckOp_eq_eucDiv hν hν_pos (hρ₂_reg t ht_icc) x,
          fokkerPlanckOp_eq_eucDiv hν hν_pos hw_reg x]
        have hvec_sub : (fun y ↦ ν y • ProbabilityTheory.eucGrad (fun z ↦ w z / ν z) y) =
            fun y ↦ ν y • ProbabilityTheory.eucGrad (fun z ↦ ρ₁ t z / ν z) y -
              ν y • ProbabilityTheory.eucGrad (fun z ↦ ρ₂ t z / ν z) y := by
          ext y i
          have hq₁ : DifferentiableAt ℝ (fun z ↦ ρ₁ t z / ν z) y :=
            ((hρ₁_reg t ht_icc).div hν fun z ↦ (hν_pos z).ne').differentiable (by norm_num) y
          have hq₂ : DifferentiableAt ℝ (fun z ↦ ρ₂ t z / ν z) y :=
            ((hρ₂_reg t ht_icc).div hν fun z ↦ (hν_pos z).ne').differentiable (by norm_num) y
          have hq_sub : (fun z ↦ w z / ν z) =
              fun z ↦ ρ₁ t z / ν z - ρ₂ t z / ν z := by
            ext z; dsimp [w]; rw [sub_div]
          rw [hq_sub, eucGrad_sub_fps hq₁ hq₂, smul_sub]
        have hF₁ : ∀ i : Fin D, DifferentiableAt ℝ
            (fun y ↦ (ν y • ProbabilityTheory.eucGrad (fun z ↦ ρ₁ t z / ν z) y) i) x := fun i ↦ by
          have hq : ContDiff ℝ 2 (fun z ↦ ρ₁ t z / ν z) :=
            (hρ₁_reg t ht_icc).div hν fun z ↦ (hν_pos z).ne'
          have hc : (fun y ↦ (ν y • ProbabilityTheory.eucGrad (fun z ↦ ρ₁ t z / ν z) y) i) =
              fun y ↦ ν y * ProbabilityTheory.eucPartial i (fun z ↦ ρ₁ t z / ν z) y := by
            ext y; simp [smul_eq_mul, ProbabilityTheory.eucGrad_coord]
          rw [hc]
          exact ((hν.of_le (by norm_num)).mul
            (ProbabilityTheory.contDiff_one_eucPartial hq i)).differentiable one_ne_zero x
        have hF₂ : ∀ i : Fin D, DifferentiableAt ℝ
            (fun y ↦ (ν y • ProbabilityTheory.eucGrad (fun z ↦ ρ₂ t z / ν z) y) i) x := fun i ↦ by
          have hq : ContDiff ℝ 2 (fun z ↦ ρ₂ t z / ν z) :=
            (hρ₂_reg t ht_icc).div hν fun z ↦ (hν_pos z).ne'
          have hc : (fun y ↦ (ν y • ProbabilityTheory.eucGrad (fun z ↦ ρ₂ t z / ν z) y) i) =
              fun y ↦ ν y * ProbabilityTheory.eucPartial i (fun z ↦ ρ₂ t z / ν z) y := by
            ext y; simp [smul_eq_mul, ProbabilityTheory.eucGrad_coord]
          rw [hc]
          exact ((hν.of_le (by norm_num)).mul
            (ProbabilityTheory.contDiff_one_eucPartial hq i)).differentiable one_ne_zero x
        rw [hvec_sub, eucDiv_sub_fps hF₁ hF₂]
      simp_rw [hpde_w]
      rw [← weightedL2Inner_apply,
        weightedL2Inner_fokkerPlanckOp_eq_neg_dirichlet hν hν_pos hw_reg
          (hw_reg.of_le (by norm_num)) (hibp_prod t ht) (hibp_grad t ht) (hibp_div t ht)]
      have hdir_nn : 0 ≤ ∫ x,
          ⟪ProbabilityTheory.eucGrad (fun z ↦ w z / ν z) x,
            ProbabilityTheory.eucGrad (fun z ↦ w z / ν z) x⟫ * ν x :=
        integral_nonneg fun x ↦ mul_nonneg
          (by rw [real_inner_self_eq_norm_sq]; exact sq_nonneg _) (hν_pos x).le
      linarith
    intro t ht
    exact image_le_of_deriv_right_le_deriv_boundary henergy_cont henergy_deriv hE0 hB hB' hbound ht
  intro t ht x
  have hEt_zero : E t = 0 :=
    le_antisymm (hE_le t ht) (weightedL2Inner_self_nonneg hν_pos _)
  have hae_zero : (fun y ↦ (ρ₁ t y - ρ₂ t y) * (ρ₁ t y - ρ₂ t y) / ν y) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun y ↦ div_nonneg (mul_self_nonneg _) (hν_pos y).le)
      (hsq_int t ht)).mp hEt_zero
  have hcont_diff : Continuous (fun y ↦ ρ₁ t y - ρ₂ t y) :=
    ((hρ₁_reg t ht).continuous).sub ((hρ₂_reg t ht).continuous)
  have hall_zero : ∀ y, ρ₁ t y - ρ₂ t y = 0 := by
    have hae_diff : (fun y ↦ ρ₁ t y - ρ₂ t y) =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hae_zero] with y hy
      have hmul0 : (ρ₁ t y - ρ₂ t y) * (ρ₁ t y - ρ₂ t y) = 0 :=
        (div_eq_zero_iff.mp hy).resolve_right (hν_pos y).ne'
      exact mul_self_eq_zero.mp hmul0
    intro y
    exact congrFun (Measure.eq_of_ae_eq hae_diff hcont_diff continuous_const) y
  exact sub_eq_zero.mp (hall_zero x)

/-- **Path-law distinction at equilibrium** (Sec. 2.1, p. 3): at equilibrium $\rho_t = \nu$, the
deterministic KL-WGF velocity field vanishes identically so every deterministic WGF particle has
zero displacement ($x_t - x_0 = 0$), whereas the stationary 1D Ornstein--Uhlenbeck FODP
($\nu = \mathcal{N}(0, 1)$, transition law
$X_t \mid X_0 = x_0 \sim \mathcal{N}(e^{-t} x_0, 1 - e^{-2t})$) has strictly positive mean-squared
displacement $2(1 - e^{-t}) > 0$ for every $t > 0$ while preserving the marginal law
$\mathcal{N}(0, 1)$. -/
theorem stationary_wgf_zero_displacement_vs_ou_msd_pos
    {t : ℝ} (ht : 0 < t) :
    (∀ (D : ℕ) (ν : EuclideanSpace ℝ (Fin D) → ℝ)
      (x : ℝ → EuclideanSpace ℝ (Fin D)),
      (∀ s ∈ Icc 0 t, HasDerivWithinAt x (wgfKLVelocity ν ν (x s)) (Icc 0 t) s) →
      x t - x 0 = 0) ∧
    (let v : ℝ≥0 := (1 - Real.exp (-2 * t)).toNNReal
     (∫ x₀ : ℝ, (∫ x₁ : ℝ, (x₁ - x₀) ^ 2 ∂ProbabilityTheory.gaussianReal (Real.exp (-t) * x₀) v)
        ∂ProbabilityTheory.gaussianReal 0 1) = 2 * (1 - Real.exp (-t)) ∧
     0 < 2 * (1 - Real.exp (-t))) := by
  refine ⟨?_, ?_⟩
  · intro D ν x hx
    have hself : ∀ y, wgfKLVelocity ν ν y = 0 := fun y ↦ by
      rw [wgfKLVelocity_apply, sub_self]
    have hzero : ∀ s ∈ Icc 0 t, HasDerivWithinAt x 0 (Icc 0 t) s := fun s hs ↦ by
      simpa [hself] using hx s hs
    have hconst := constant_of_has_deriv_right_zero
      (fun s hs ↦ (hzero s hs).continuousWithinAt)
      (fun s hs ↦ (hzero s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hs))
      t ⟨ht.le, le_rfl⟩
    exact sub_eq_zero.mpr hconst
  · intro v
    have hexp_lt : Real.exp (-2 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hexp1_lt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hv_pos : 0 < 1 - Real.exp (-2 * t) := sub_pos.mpr hexp_lt
    have hv_coe : (v : ℝ) = 1 - Real.exp (-2 * t) := Real.coe_toNNReal _ hv_pos.le
    have hinner : ∀ x₀ : ℝ,
        (∫ x₁ : ℝ, (x₁ - x₀) ^ 2 ∂ProbabilityTheory.gaussianReal (Real.exp (-t) * x₀) v) =
          (1 - Real.exp (-2 * t)) + (Real.exp (-t) - 1) ^ 2 * x₀ ^ 2 := fun x₀ ↦ by
      let μx : Measure ℝ := ProbabilityTheory.gaussianReal (Real.exp (-t) * x₀) v
      have hmem2 : MemLp id 2 μx := ProbabilityTheory.memLp_id_gaussianReal' 2 (by norm_num)
      have hint_id : Integrable id μx := hmem2.integrable (by norm_num)
      have hint_sq : Integrable (fun x₁ : ℝ ↦ (x₁ - Real.exp (-t) * x₀) ^ 2) μx :=
        (hmem2.sub (memLp_const _)).integrable_sq
      have hint_lin : Integrable
          (fun x₁ : ℝ ↦ 2 * (Real.exp (-t) - 1) * x₀ * (x₁ - Real.exp (-t) * x₀)) μx :=
        (hint_id.sub (integrable_const _)).const_mul _
      have hint_rhs : Integrable
          (fun x₁ : ℝ ↦ 2 * (Real.exp (-t) - 1) * x₀ * (x₁ - Real.exp (-t) * x₀) +
            (Real.exp (-t) - 1) ^ 2 * x₀ ^ 2) μx :=
        hint_lin.add (integrable_const _)
      have hdecomp : (fun x₁ : ℝ ↦ (x₁ - x₀) ^ 2) = fun x₁ ↦
          (x₁ - Real.exp (-t) * x₀) ^ 2 +
            (2 * (Real.exp (-t) - 1) * x₀ * (x₁ - Real.exp (-t) * x₀) +
              (Real.exp (-t) - 1) ^ 2 * x₀ ^ 2) := by
        ext x₁; ring
      have hsub_zero : ∫ x₁ : ℝ, (x₁ - Real.exp (-t) * x₀) ∂μx = 0 := by
        have hlin_sub : (fun x₁ : ℝ ↦ x₁ - Real.exp (-t) * x₀) =
            fun x₁ ↦ id x₁ - (fun _ ↦ Real.exp (-t) * x₀) x₁ := rfl
        rw [hlin_sub, integral_sub hint_id (integrable_const _), integral_const]
        have hm1 : ∫ x₁ : ℝ, id x₁ ∂μx = Real.exp (-t) * x₀ :=
          ProbabilityTheory.integral_id_gaussianReal
        rw [hm1]
        simp [μx]
      have hvar : ∫ x₁ : ℝ, (x₁ - Real.exp (-t) * x₀) ^ 2 ∂μx = (v : ℝ) := by
        have hmean : ∫ x₁ : ℝ, id x₁ ∂μx = Real.exp (-t) * x₀ :=
          ProbabilityTheory.integral_id_gaussianReal
        have hv1 : ProbabilityTheory.variance id μx = (v : ℝ) :=
          ProbabilityTheory.variance_id_gaussianReal
        rw [ProbabilityTheory.variance_eq_integral hmem2.aemeasurable, hmean] at hv1
        simpa using hv1
      calc ∫ x₁ : ℝ, (x₁ - x₀) ^ 2 ∂μx
          = ∫ x₁ : ℝ, ((x₁ - Real.exp (-t) * x₀) ^ 2 +
              (2 * (Real.exp (-t) - 1) * x₀ * (x₁ - Real.exp (-t) * x₀) +
                (Real.exp (-t) - 1) ^ 2 * x₀ ^ 2)) ∂μx := by rw [hdecomp]
        _ = (∫ x₁ : ℝ, (x₁ - Real.exp (-t) * x₀) ^ 2 ∂μx) +
              (∫ x₁ : ℝ, (2 * (Real.exp (-t) - 1) * x₀ * (x₁ - Real.exp (-t) * x₀) +
                (Real.exp (-t) - 1) ^ 2 * x₀ ^ 2) ∂μx) :=
            integral_add hint_sq hint_rhs
        _ = (v : ℝ) + ((∫ x₁ : ℝ, 2 * (Real.exp (-t) - 1) * x₀ *
              (x₁ - Real.exp (-t) * x₀) ∂μx) +
              ∫ _ : ℝ, (Real.exp (-t) - 1) ^ 2 * x₀ ^ 2 ∂μx) := by
            rw [hvar, integral_add hint_lin (integrable_const _)]
        _ = (v : ℝ) + (2 * (Real.exp (-t) - 1) * x₀ * 0 + (Real.exp (-t) - 1) ^ 2 * x₀ ^ 2) := by
            rw [integral_const_mul, hsub_zero, integral_const]
            simp [μx]
        _ = (1 - Real.exp (-2 * t)) + (Real.exp (-t) - 1) ^ 2 * x₀ ^ 2 := by
            rw [hv_coe]; ring
    simp_rw [hinner]
    have hmem0 : MemLp id 2 (ProbabilityTheory.gaussianReal 0 1) :=
      ProbabilityTheory.memLp_id_gaussianReal' 2 (by norm_num)
    have hsq0_int : Integrable (fun x₀ : ℝ ↦ x₀ ^ 2) (ProbabilityTheory.gaussianReal 0 1) :=
      hmem0.integrable_sq
    have hsq0_val : (∫ x₀ : ℝ, x₀ ^ 2 ∂ProbabilityTheory.gaussianReal 0 1) = 1 := by
      have hv0 : ProbabilityTheory.variance id (ProbabilityTheory.gaussianReal 0 1) = (1 : ℝ≥0) :=
        ProbabilityTheory.variance_id_gaussianReal
      rw [ProbabilityTheory.variance_eq_integral hmem0.aemeasurable] at hv0
      simpa [ProbabilityTheory.integral_id_gaussianReal] using hv0
    refine ⟨?_, by linarith⟩
    rw [integral_add (integrable_const _) (hsq0_int.const_mul _),
      integral_const_mul, hsq0_val]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_one]
    have hexp2 : Real.exp (-2 * t) = (Real.exp (-t)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hexp2]
    ring

/-- **Eigenvalues of `fokkerPlanckOp` are nonpositive**: if
$\mathcal{L}_{\mathrm{FP}} \phi_n = \lambda_n \phi_n$ with positive weighted-$L^2(\nu^{-1})$
norm and valid Dirichlet integration by parts, then $\lambda_n \le 0$. -/
theorem eigenvalue_nonpos_of_fokkerPlanckOp
    {ν φ : EuclideanSpace ℝ (Fin D) → ℝ} {lam : ℝ}
    (hν : ContDiff ℝ 2 ν) (hν_pos : ∀ x, 0 < ν x)
    (hφ : ContDiff ℝ 2 φ)
    (heig : ∀ x, fokkerPlanckOp ν φ x = lam * φ x)
    (hnorm_pos : 0 < weightedL2Inner ν φ φ)
    (hprod_int : ∀ i : Fin D,
      Integrable
        (fun x ↦ (φ x / ν x) *
          (ν x * ProbabilityTheory.eucGrad (fun z ↦ φ z / ν z) x i)) volume)
    (hgrad_int : ∀ i : Fin D,
      Integrable
        (fun x ↦ ProbabilityTheory.eucPartial i (fun z ↦ φ z / ν z) x *
          (ν x * ProbabilityTheory.eucGrad (fun z ↦ φ z / ν z) x i)) volume)
    (hdiv_int : ∀ i : Fin D,
      Integrable
        (fun x ↦ (φ x / ν x) *
          ProbabilityTheory.eucPartial i
            (fun y ↦ ν y * ProbabilityTheory.eucGrad (fun z ↦ φ z / ν z) y i) x) volume) :
    lam ≤ 0 := by
  have hlhs : weightedL2Inner ν (fokkerPlanckOp ν φ) φ = lam * weightedL2Inner ν φ φ := by
    rw [weightedL2Inner_apply, weightedL2Inner_apply]
    simp_rw [heig, mul_assoc, mul_div_assoc]
    rw [integral_const_mul]
  have hrhs := weightedL2Inner_fokkerPlanckOp_eq_neg_dirichlet
    hν hν_pos hφ (hφ.of_le (by norm_num)) hprod_int hgrad_int hdiv_int
  rw [hlhs] at hrhs
  have hdir_nn : 0 ≤ ∫ x,
      ⟪ProbabilityTheory.eucGrad (fun z ↦ φ z / ν z) x,
        ProbabilityTheory.eucGrad (fun z ↦ φ z / ν z) x⟫ * ν x :=
    integral_nonneg fun x ↦ mul_nonneg
      (by rw [real_inner_self_eq_norm_sq]; exact sq_nonneg _) (hν_pos x).le
  have hprod_np : lam * weightedL2Inner ν φ φ ≤ 0 := by linarith
  exact nonpos_of_mul_nonpos_left hprod_np hnorm_pos

/-- **Simplicity of the stationary mode ($\ker \mathcal{L}_{\mathrm{FP}} = \mathbb{R} \cdot \nu$)**:
for strictly positive $C^2$ target density $\nu > 0$ and $C^2$ function $\phi$ satisfying Dirichlet
integration by parts, $\mathcal{L}_{\mathrm{FP}} \phi = 0$ everywhere if and only if $\phi = c \nu$
for some constant $c \in \mathbb{R}$. -/
theorem fokkerPlanckOp_eq_zero_iff_exists_const_mul
    {ν φ : EuclideanSpace ℝ (Fin D) → ℝ}
    (hν : ContDiff ℝ 2 ν) (hν_pos : ∀ x, 0 < ν x)
    (hφ : ContDiff ℝ 2 φ)
    (hprod_int : ∀ i : Fin D,
      Integrable
        (fun x ↦ (φ x / ν x) *
          (ν x * ProbabilityTheory.eucGrad (fun z ↦ φ z / ν z) x i)) volume)
    (hgrad_int : ∀ i : Fin D,
      Integrable
        (fun x ↦ ProbabilityTheory.eucPartial i (fun z ↦ φ z / ν z) x *
          (ν x * ProbabilityTheory.eucGrad (fun z ↦ φ z / ν z) x i)) volume)
    (hdiv_int : ∀ i : Fin D,
      Integrable
        (fun x ↦ (φ x / ν x) *
          ProbabilityTheory.eucPartial i
            (fun y ↦ ν y * ProbabilityTheory.eucGrad (fun z ↦ φ z / ν z) y i) x) volume)
    (hdir_int : Integrable
      (fun x ↦ ‖ProbabilityTheory.eucGrad (fun z ↦ φ z / ν z) x‖ ^ 2 * ν x) volume) :
    (∀ x, fokkerPlanckOp ν φ x = 0) ↔ ∃ c : ℝ, ∀ x, φ x = c * ν x := by
  constructor
  · intro h0
    have hlhs : weightedL2Inner ν (fokkerPlanckOp ν φ) φ = 0 := by
      rw [weightedL2Inner_apply]
      simp_rw [h0, zero_mul, zero_div]
      rw [integral_zero]
    have hrhs := weightedL2Inner_fokkerPlanckOp_eq_neg_dirichlet
      hν hν_pos hφ (hφ.of_le (by norm_num)) hprod_int hgrad_int hdiv_int
    rw [hlhs] at hrhs
    have hdir_zero : (∫ x, ‖ProbabilityTheory.eucGrad (fun z ↦ φ z / ν z) x‖ ^ 2 * ν x) = 0 := by
      have hrew : (fun x ↦
          ⟪ProbabilityTheory.eucGrad (fun z ↦ φ z / ν z) x,
            ProbabilityTheory.eucGrad (fun z ↦ φ z / ν z) x⟫ * ν x) =
          fun x ↦ ‖ProbabilityTheory.eucGrad (fun z ↦ φ z / ν z) x‖ ^ 2 * ν x := by
        ext x; rw [real_inner_self_eq_norm_sq]
      rw [hrew] at hrhs
      linarith
    have hae_zero :
        (fun x ↦ ‖ProbabilityTheory.eucGrad (fun z ↦ φ z / ν z) x‖ ^ 2 * ν x) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun x ↦ mul_nonneg (sq_nonneg _) (hν_pos x).le) hdir_int).mp hdir_zero
    have hquot_c2 : ContDiff ℝ 2 (fun z ↦ φ z / ν z) :=
      hφ.div hν fun z ↦ (hν_pos z).ne'
    have hgrad_cont : Continuous (ProbabilityTheory.eucGrad (fun z ↦ φ z / ν z)) :=
      ProbabilityTheory.continuous_eucGrad (hquot_c2.of_le (by norm_num))
    have hae_grad : ProbabilityTheory.eucGrad (fun z ↦ φ z / ν z) =ᵐ[volume] fun _ ↦ 0 := by
      filter_upwards [hae_zero] with x hx
      have hsq0 : ‖ProbabilityTheory.eucGrad (fun z ↦ φ z / ν z) x‖ ^ 2 = 0 :=
        (mul_eq_zero.mp hx).resolve_right (hν_pos x).ne'
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hgrad_all : ∀ x, ProbabilityTheory.eucGrad (fun z ↦ φ z / ν z) x = 0 := fun x ↦
      congrFun (Measure.eq_of_ae_eq hae_grad hgrad_cont continuous_const) x
    have hfderiv_all : ∀ x, fderiv ℝ (fun z ↦ φ z / ν z) x = 0 := fun x ↦
      eucGrad_eq_zero_iff_fderiv_eq_zero_fps.mp (hgrad_all x)
    have hconst : ∀ x, φ x / ν x = φ 0 / ν 0 := fun x ↦
      is_const_of_fderiv_eq_zero (hquot_c2.differentiable (by norm_num)) hfderiv_all x 0
    refine ⟨φ 0 / ν 0, fun x ↦ ?_⟩
    exact (div_eq_iff (hν_pos x).ne').mp (hconst x)
  · rintro ⟨c, hc⟩ x
    have hfun : φ = fun y ↦ c * ν y := funext hc
    rw [hfun]
    exact fokkerPlanckOp_const_mul c hν hν_pos x

/-- Every eigenfunction $\phi_n$ of `fokkerPlanckOp ν` with nonzero eigenvalue $\lambda_n \ne 0$
and integrable flux has zero total mass: $\int_{\mathbb{R}^D} \phi_n(x)\,\mathrm{d}x = 0$. -/
theorem integral_eq_zero_of_fokkerPlanckOp_eigenfunction
    {ν φ : EuclideanSpace ℝ (Fin D) → ℝ} {lam : ℝ}
    (hlam : lam ≠ 0)
    (hν : ContDiff ℝ 2 ν) (hν_pos : ∀ x, 0 < ν x)
    (hφ : ContDiff ℝ 2 φ)
    (heig : ∀ x, fokkerPlanckOp ν φ x = lam * φ x)
    (hJ_int : ∀ i : Fin D,
      Integrable (fun x ↦ ν x * ProbabilityTheory.eucGrad (fun z ↦ φ z / ν z) x i) volume)
    (hdJ_int : ∀ i : Fin D,
      Integrable
        (ProbabilityTheory.eucPartial i
          (fun x ↦ ν x * ProbabilityTheory.eucGrad (fun z ↦ φ z / ν z) x i)) volume) :
    ∫ x, φ x = 0 := by
  let J : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) :=
    fun x ↦ ν x • ProbabilityTheory.eucGrad (fun z ↦ φ z / ν z) x
  have hJi_eq : ∀ i : Fin D, (fun x ↦ J x i) =
      fun x ↦ ν x * ProbabilityTheory.eucGrad (fun z ↦ φ z / ν z) x i := fun i ↦ by
    ext x; simp [J, smul_eq_mul]
  have hJi_diff : ∀ i : Fin D, Differentiable ℝ (fun x ↦ J x i) := fun i ↦ by
    have hquot : ContDiff ℝ 2 (fun z ↦ φ z / ν z) :=
      hφ.div hν fun z ↦ (hν_pos z).ne'
    have hc : (fun y ↦ ν y * ProbabilityTheory.eucGrad (fun z ↦ φ z / ν z) y i) =
        fun y ↦ ν y * ProbabilityTheory.eucPartial i (fun z ↦ φ z / ν z) y := by
      ext y; rw [ProbabilityTheory.eucGrad_coord]
    rw [hJi_eq i, hc]
    exact ((hν.of_le (by norm_num)).mul
      (ProbabilityTheory.contDiff_one_eucPartial hquot i)).differentiable one_ne_zero
  have hdiv_zero := integral_eucDiv_eq_zero_of_integrable (F := J) hJi_diff
    (fun i ↦ by
      have heq : (fun x ↦ J x i) =
          fun x ↦ ν x * ProbabilityTheory.eucGrad (fun z ↦ φ z / ν z) x i := by
        ext x; simp [J, smul_eq_mul]
      rw [heq]; exact hJ_int i)
    (fun i ↦ by
      have heq : (fun x ↦ J x i) =
          fun x ↦ ν x * ProbabilityTheory.eucGrad (fun z ↦ φ z / ν z) x i := by
        ext x; simp [J, smul_eq_mul]
      simp_rw [heq]; exact hdJ_int i)
  have hdiv_eq : (fun x ↦ ProbabilityTheory.eucDiv J x) = fun x ↦ lam * φ x := by
    ext x
    rw [← fokkerPlanckOp_eq_eucDiv hν hν_pos hφ x, heig x]
  rw [hdiv_eq, integral_const_mul] at hdiv_zero
  exact (mul_eq_zero.mp hdiv_zero).resolve_left hlam

/-- Weighted-$L^2(\nu^{-1})$ orthogonality of eigenfunctions of `fokkerPlanckOp` with distinct
eigenvalues $\lambda_1 \ne \lambda_2$. -/
theorem weightedL2Inner_eq_zero_of_ne_eigenvalues
    {ν φ₁ φ₂ : EuclideanSpace ℝ (Fin D) → ℝ} {lam₁ lam₂ : ℝ}
    (hne : lam₁ ≠ lam₂)
    (heig₁ : ∀ x, fokkerPlanckOp ν φ₁ x = lam₁ * φ₁ x)
    (heig₂ : ∀ x, fokkerPlanckOp ν φ₂ x = lam₂ * φ₂ x)
    (hsym : weightedL2Inner ν (fokkerPlanckOp ν φ₁) φ₂ =
      weightedL2Inner ν φ₁ (fokkerPlanckOp ν φ₂)) :
    weightedL2Inner ν φ₁ φ₂ = 0 := by
  have hlhs : weightedL2Inner ν (fokkerPlanckOp ν φ₁) φ₂ = lam₁ * weightedL2Inner ν φ₁ φ₂ := by
    rw [weightedL2Inner_apply, weightedL2Inner_apply]
    simp_rw [heig₁, mul_assoc, mul_div_assoc]
    rw [integral_const_mul]
  have hrhs : weightedL2Inner ν φ₁ (fokkerPlanckOp ν φ₂) = lam₂ * weightedL2Inner ν φ₁ φ₂ := by
    rw [weightedL2Inner_apply, weightedL2Inner_apply]
    have hpt : (fun x ↦ φ₁ x * (lam₂ * φ₂ x) / ν x) =
        fun x ↦ lam₂ * (φ₁ x * φ₂ x / ν x) := by ext x; ring
    simp_rw [heig₂]
    rw [hpt, integral_const_mul]
  rw [hlhs, hrhs] at hsym
  have hsub : (lam₁ - lam₂) * weightedL2Inner ν φ₁ φ₂ = 0 := by linarith
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)

/-- Spectral eigenexpansion of the Fokker--Planck density evolution
$\rho(x, t) = \nu(x) + \sum_{n=0}^\infty c_{n+1} e^{\lambda_{n+1} t} \phi_{n+1}(x)$
(`\label{eq:eigenExpansion}`, indexing non-stationary modes by `n : ℕ` corresponding to paper index
$n \ge 1$). -/
def eigenExpansion (ν : EuclideanSpace ℝ (Fin D) → ℝ)
    (c lam : ℕ → ℝ) (φ : ℕ → EuclideanSpace ℝ (Fin D) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ν x + ∑' n : ℕ, c n * Real.exp (lam n * t) * φ n x

/-- Definitional unfolding of `eigenExpansion`. -/
theorem eigenExpansion_def (ν : EuclideanSpace ℝ (Fin D) → ℝ)
    (c lam : ℕ → ℝ) (φ : ℕ → EuclideanSpace ℝ (Fin D) → ℝ) :
    eigenExpansion ν c lam φ =
      fun t x ↦ ν x + ∑' n : ℕ, c n * Real.exp (lam n * t) * φ n x := rfl

/-- Pointwise evaluation of `eigenExpansion`. -/
@[simp, grind =]
theorem eigenExpansion_apply (ν : EuclideanSpace ℝ (Fin D) → ℝ)
    (c lam : ℕ → ℝ) (φ : ℕ → EuclideanSpace ℝ (Fin D) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    eigenExpansion ν c lam φ t x =
      ν x + ∑' n : ℕ, c n * Real.exp (lam n * t) * φ n x := rfl

/-- **Termwise PDE satisfaction of the Fokker--Planck eigenexpansion**: when each mode satisfies
$\mathcal{L}_{\mathrm{FP}} \phi_n = \lambda_n \phi_n$ ($\lambda_n \le 0$) and the derivative series
is uniformly summable on $t \ge t_0$ (with `fokkerPlanckOp ν` commuting with the convergent spatial
series at time $t$), $\partial_t \rho(x, t) = \mathcal{L}_{\mathrm{FP}} \rho(x, t)$. -/
theorem hasDerivAt_eigenExpansion_eq_fokkerPlanckOp
    {ν : EuclideanSpace ℝ (Fin D) → ℝ}
    {c lam : ℕ → ℝ} {φ : ℕ → EuclideanSpace ℝ (Fin D) → ℝ}
    {t t₀ : ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (ht₀ : t₀ < t)
    (hlam_np : ∀ n, lam n ≤ 0)
    (heig : ∀ n, fokkerPlanckOp ν (φ n) x = lam n * φ n x)
    (hsum_val : Summable (fun n : ℕ ↦ c n * Real.exp (lam n * t₀) * φ n x))
    (hsum_der : Summable (fun n : ℕ ↦ |c n * lam n * φ n x| * Real.exp (lam n * t₀)))
    (hop_comm : fokkerPlanckOp ν (eigenExpansion ν c lam φ t) x =
      fokkerPlanckOp ν ν x +
        ∑' n : ℕ, c n * Real.exp (lam n * t) * fokkerPlanckOp ν (φ n) x)
    (hν : ContDiff ℝ 2 ν) (hν_pos : ∀ y, 0 < ν y) :
    HasDerivAt (fun s ↦ eigenExpansion ν c lam φ s x)
      (fokkerPlanckOp ν (eigenExpansion ν c lam φ t) x) t := by
  let f : ℕ → ℝ → ℝ := fun n s ↦ c n * Real.exp (lam n * s) * φ n x
  let f' : ℕ → ℝ → ℝ := fun n s ↦ c n * lam n * Real.exp (lam n * s) * φ n x
  let u : ℕ → ℝ := fun n ↦ |c n * lam n * φ n x| * Real.exp (lam n * t₀)
  have hf_der : ∀ n (s : ℝ), s ∈ Ioi t₀ → HasDerivAt (f n) (f' n s) s := fun n s _ ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ lam n * r) (lam n) s := by
      simpa using (hasDerivAt_id s).const_mul (lam n)
    have hexp := ((hlin.exp.const_mul (c n)).mul_const (φ n x))
    exact hexp.congr_deriv (by dsimp [f']; ring)
  have hf'_le : ∀ n (s : ℝ), s ∈ Ioi t₀ → ‖f' n s‖ ≤ u n := fun n s hs ↦ by
    change |c n * lam n * Real.exp (lam n * s) * φ n x| ≤ u n
    dsimp [u]
    have hs_le : t₀ ≤ s := (mem_Ioi.mp hs).le
    have hexp_le : Real.exp (lam n * s) ≤ Real.exp (lam n * t₀) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hs_le (hlam_np n))
    rw [show c n * lam n * Real.exp (lam n * s) * φ n x =
        (c n * lam n * φ n x) * Real.exp (lam n * s) by ring,
      abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)
  have hsum_t : Summable (fun n ↦ f n t) := by
    have hdiff_bound : ∀ n : ℕ, ‖f n t - f n t₀‖ ≤ u n * ‖t - t₀‖ := fun n ↦ by
      refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := f n) (f' := f' n) (C := u n)
        (fun s _ ↦ (((hasDerivAt_id s).const_mul (lam n)).exp.const_mul (c n)
          |>.mul_const (φ n x) |>.congr_deriv (by dsimp [f']; ring)).hasDerivWithinAt)
        (fun s hs ↦ by
          change |c n * lam n * Real.exp (lam n * s) * φ n x| ≤ u n
          dsimp [u]
          have hexp_le : Real.exp (lam n * s) ≤ Real.exp (lam n * t₀) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (mem_Ici.mp hs) (hlam_np n))
          rw [show c n * lam n * Real.exp (lam n * s) * φ n x =
              (c n * lam n * φ n x) * Real.exp (lam n * s) by ring,
            abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _))
        (convex_Ici t₀) (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht₀.le)
    have hdiff_sum : Summable (fun n ↦ f n t - f n t₀) :=
      Summable.of_norm_bounded (hsum_der.mul_right ‖t - t₀‖) hdiff_bound
    have hval' : Summable (fun n ↦ f n t₀) := by simpa [f] using hsum_val
    simpa [sub_add_cancel] using hdiff_sum.add hval'
  have htsum_der := hasDerivAt_tsum_of_isPreconnected (g := f) (g' := f') (u := u)
    hsum_der isOpen_Ioi isPreconnected_Ioi hf_der hf'_le (mem_Ioi.mpr ht₀) hsum_t
    (mem_Ioi.mpr ht₀)
  have hmain := (hasDerivAt_const t (ν x)).add htsum_der
  refine hmain.congr_deriv ?_
  rw [zero_add, hop_comm, fokkerPlanckOp_self hν hν_pos x, zero_add]
  have hterm : (fun n ↦ f' n t) =
      fun n ↦ c n * Real.exp (lam n * t) * fokkerPlanckOp ν (φ n) x := by
    ext n
    change c n * lam n * Real.exp (lam n * t) * φ n x =
      c n * Real.exp (lam n * t) * fokkerPlanckOp ν (φ n) x
    rw [heig n]
    ring
  exact congrArg tsum hterm

/-- Time-derivative form $\partial_t \rho(x, t) = \mathcal{L}_{\mathrm{FP}} \rho(x, t)$ of
`hasDerivAt_eigenExpansion_eq_fokkerPlanckOp`. -/
theorem deriv_eigenExpansion_eq_fokkerPlanckOp
    {ν : EuclideanSpace ℝ (Fin D) → ℝ}
    {c lam : ℕ → ℝ} {φ : ℕ → EuclideanSpace ℝ (Fin D) → ℝ}
    {t t₀ : ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (ht₀ : t₀ < t)
    (hlam_np : ∀ n, lam n ≤ 0)
    (heig : ∀ n, fokkerPlanckOp ν (φ n) x = lam n * φ n x)
    (hsum_val : Summable (fun n : ℕ ↦ c n * Real.exp (lam n * t₀) * φ n x))
    (hsum_der : Summable (fun n : ℕ ↦ |c n * lam n * φ n x| * Real.exp (lam n * t₀)))
    (hop_comm : fokkerPlanckOp ν (eigenExpansion ν c lam φ t) x =
      fokkerPlanckOp ν ν x +
        ∑' n : ℕ, c n * Real.exp (lam n * t) * fokkerPlanckOp ν (φ n) x)
    (hν : ContDiff ℝ 2 ν) (hν_pos : ∀ y, 0 < ν y) :
    deriv (fun s ↦ eigenExpansion ν c lam φ s x) t =
      fokkerPlanckOp ν (eigenExpansion ν c lam φ t) x :=
  (hasDerivAt_eigenExpansion_eq_fokkerPlanckOp ht₀ hlam_np heig hsum_val hsum_der
    hop_comm hν hν_pos).deriv

/-- **Spectral-gap exponential relaxation in $L^2(\nu^{-1})$** (Sec. 2.2, p. 4): when the
non-stationary modes are orthonormal in $L^2(\nu^{-1})$ (Parseval identity
$\|\rho(\cdot, t) - \nu\|_{L^2(\nu^{-1})}^2 = \sum_{n=0}^\infty c_n^2 e^{2 \lambda_n t}$) and
$\lambda_n \le \lambda_0 < 0$ for all $n$ (where $\lambda_0$ denotes paper's slowest decaying
non-stationary eigenvalue $\lambda_1 < 0$), the squared weighted-$L^2(\nu^{-1})$ distance to the
target decays at rate $e^{2 \lambda_0 t}$:
$\|\rho(\cdot, t) - \nu\|_{L^2(\nu^{-1})}^2
\le e^{2 \lambda_0 t} \|\rho(\cdot, 0) - \nu\|_{L^2(\nu^{-1})}^2$. -/
theorem weightedL2Inner_eigenExpansion_sub_le_exp
    {ν : EuclideanSpace ℝ (Fin D) → ℝ}
    {c lam : ℕ → ℝ} {φ : ℕ → EuclideanSpace ℝ (Fin D) → ℝ}
    {t : ℝ} (ht : 0 ≤ t)
    (hlam_le : ∀ n, lam n ≤ lam 0)
    (hsum₀ : Summable (fun n : ℕ ↦ (c n) ^ 2))
    (hparseval : ∀ s : ℝ, 0 ≤ s →
      weightedL2Inner ν
        (fun x ↦ eigenExpansion ν c lam φ s x - ν x)
        (fun x ↦ eigenExpansion ν c lam φ s x - ν x) =
        ∑' n : ℕ, (c n) ^ 2 * Real.exp (2 * lam n * s)) :
    weightedL2Inner ν
      (fun x ↦ eigenExpansion ν c lam φ t x - ν x)
      (fun x ↦ eigenExpansion ν c lam φ t x - ν x) ≤
      Real.exp (2 * lam 0 * t) *
        weightedL2Inner ν
          (fun x ↦ eigenExpansion ν c lam φ 0 x - ν x)
          (fun x ↦ eigenExpansion ν c lam φ 0 x - ν x) := by
  have h0 : weightedL2Inner ν
      (fun x ↦ eigenExpansion ν c lam φ 0 x - ν x)
      (fun x ↦ eigenExpansion ν c lam φ 0 x - ν x) = ∑' n : ℕ, (c n) ^ 2 := by
    rw [hparseval 0 le_rfl]
    simp
  rw [hparseval t ht, h0, ← tsum_mul_left]
  have hterm_le : ∀ n : ℕ,
      (c n) ^ 2 * Real.exp (2 * lam n * t) ≤
        Real.exp (2 * lam 0 * t) * (c n) ^ 2 := fun n ↦ by
    rw [mul_comm (Real.exp _)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg (c n))
    apply Real.exp_le_exp.mpr
    nlinarith [hlam_le n]
  have hsum_t : Summable (fun n : ℕ ↦ (c n) ^ 2 * Real.exp (2 * lam n * t)) :=
    Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
      hterm_le (hsum₀.mul_left _)
  exact hsum_t.tsum_le_tsum hterm_le (hsum₀.mul_left _)

end FokkerPlanckAndSpectral

end Papers.arxiv_2610_02081
