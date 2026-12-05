module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daozhi Han, Nan Jiang, Jonah H. Nissan,
   Sayantan Sarkar, "A family of second order, linear, unconditionally stable methods for the
   Cahn-Hilliard-Navier-Stokes equations", arXiv:2608.26046, https://arxiv.org/abs/2608.26046.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ParabolicEllipticSchauder.UnitBallDomain
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Papers.arxiv_2608_26046.CHNSModel

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Section 4 Benchmark Profiles, Exact Identities, and Buoyancy-Coupled CHNS

Formalizes the analytical definitions and exact identities from Section `\label{nume}`
(`CHNS_final.tex`, lines 476--1166):

1. **Method of Manufactured Solutions (MMS) chemical potential (`\S 4.1`)**:
   `mmsChemPot`, `laplacian_mmsPhi`, `mmsChemPot_eq`, `contDiff_mmsChemPot`,
   `mmsChemPot_normalDeriv_eq_zero_on_faces`.
2. **Temporal Cauchy convergence rate (`\S 4.2.1`)**:
   `cauchyConvergenceRate`, `cauchyConvergenceRate_quadratic`.
3. **Planar vorticity and enstrophy (`\S 4.2.2`)**:
   `vorticity2D`, `vorticity2D_zero`, `vorticity2D_gradient_eq_zero`, `enstrophy2D`,
   `enstrophy2D_nonneg`, `enstrophy2D_zero`.
4. **Spinodal decomposition, square droplet, lid-driven cavity, and Rayleigh--Taylor profiles
   (`\S 4.3`--`\S 4.6`)**:
   `spinodalInitPhi`, `spinodalInitPhi_mem_Icc`, `squareDropletInitPhi`,
   `squareDropletInitPhi_sq_eq_one`, `bulkDoubleWell_squareDropletInitPhi`, `cavityInitPhi`,
   `cavityInitPhi_half_eq_zero`, `cavityTopLidSpeed`, `cavityTopLidSpeed_zero`,
   `cavityTopLidSpeed_one`, `cavityTopLidSpeed_half`, `cavityTopLidSpeed_nonneg`,
   `cavityTopLidSpeed_le_one`, `rtDensity`, `rtDensity_one`, `rtDensity_neg_one`,
   `rtDensity_zero`, `rtInterfaceY`, `rtInterfaceY_mem_Icc`.
5. **Buoyancy-coupled phase-field PDE (`\S 4.6`, lines 991--1036)**:
   `IsClassicalBuoyancyCHNS`, `IsClassicalBuoyancyCHNS.integral_phase_timeDeriv_eq_zero`,
   `IsClassicalBuoyancyCHNS.hasDerivAt_integral_phase_eq_zero`, `rt_hydrostatic_momentum_balance`,
   `nonvacuous_IsClassicalBuoyancyCHNS`.

## Source correspondence

- `CHNS_final.tex`:
  - Section `\label{nume}` (`\S 4.1`--`\S 4.6`, lines 476--1166): `mmsChemPot`,
    `cauchyConvergenceRate`, `vorticity2D`, `enstrophy2D`, `spinodalInitPhi`,
    `squareDropletInitPhi`, `cavityInitPhi`, `cavityTopLidSpeed`, `rtDensity`,
    `rtInterfaceY`, and `IsClassicalBuoyancyCHNS`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_26046

open InnerProductSpace Laplacian MeasureTheory Set TauCeti TopologicalSpace
open scoped ContDiff Gradient RealInnerProductSpace

/-! ### 1. Method of Manufactured Solutions (MMS) Chemical Potential (`\S 4.1`) -/

section MMSChemicalPotential

/-- Exact manufactured chemical potential
$\mu_{ex}(x, y, t) = \lambda(-\Delta \phi_{ex}(x, y, t) + f(\phi_{ex}(x, y, t)))$
corresponding to the MMS phase field `mmsPhi` (`\S 4.1`). -/
def mmsChemPot (lam η t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  lam * (-Δ (mmsPhi t) x + bulkChemicalDeriv η (mmsPhi t x))

/-- Definitional unfolding of `mmsChemPot`. -/
theorem mmsChemPot_def (lam η t : ℝ) :
    mmsChemPot lam η t = fun x ↦
      lam * (-Δ (mmsPhi t) x + bulkChemicalDeriv η (mmsPhi t x)) := by rfl

@[simp, grind =]
theorem mmsChemPot_apply (lam η t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    mmsChemPot lam η t x =
      lam * (-Δ (mmsPhi t) x + bulkChemicalDeriv η (mmsPhi t x)) := by rfl

private lemma fderiv_apply_basisFun_eq_deriv
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f x)
    (i : Fin 2) {dval : ℝ}
    (hd : HasDerivAt (fun s : ℝ ↦ f (x + s • EuclideanSpace.basisFun (Fin 2) ℝ i)) dval 0) :
    fderiv ℝ f x (EuclideanSpace.basisFun (Fin 2) ℝ i) = dval := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.basisFun (Fin 2) ℝ i)
      (EuclideanSpace.basisFun (Fin 2) ℝ i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.basisFun (Fin 2) ℝ i)).const_add x
  have hfx : HasFDerivAt f (fderiv ℝ f x)
      (x + (0 : ℝ) • EuclideanSpace.basisFun (Fin 2) ℝ i) := by
    simpa using hf.hasFDerivAt
  exact (by simpa [Function.comp_def] using hfx.comp_hasDerivAt 0 hline :
    HasDerivAt (fun s : ℝ ↦ f (x + s • EuclideanSpace.basisFun (Fin 2) ℝ i)) _ 0).unique hd

private lemma hasDerivAt_cos_pi_add_local (a : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (Real.pi * (a + s)))
      (-Real.sin (Real.pi * a) * Real.pi) 0 := by
  have haff : HasDerivAt (fun s : ℝ ↦ Real.pi * (a + s)) Real.pi 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add a).const_mul Real.pi
  simpa [add_zero] using HasDerivAt.cos haff

private lemma hasDerivAt_sin_pi_add_local (a : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (Real.pi * (a + s)))
      (Real.cos (Real.pi * a) * Real.pi) 0 := by
  have haff : HasDerivAt (fun s : ℝ ↦ Real.pi * (a + s)) Real.pi 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add a).const_mul Real.pi
  simpa [add_zero] using HasDerivAt.sin haff

private lemma fderiv_mmsPhi_basis_zero (t : ℝ) :
    (fun y : EuclideanSpace ℝ (Fin 2) ↦
      fderiv ℝ (mmsPhi t) y (EuclideanSpace.basisFun (Fin 2) ℝ 0)) =
      fun y ↦ -(1 / 10 : ℝ) * Real.pi * Real.cos t *
        Real.sin (Real.pi * y 0) * Real.cos (Real.pi * y 1) := by
  ext y
  have hdiff : DifferentiableAt ℝ (mmsPhi t) y :=
    ((contDiff_mmsPhi t).differentiable (by simp)) y
  have hline : HasDerivAt (fun s : ℝ ↦ mmsPhi t (y + s • EuclideanSpace.basisFun (Fin 2) ℝ 0))
      (-(1 / 10 : ℝ) * Real.pi * Real.cos t *
        Real.sin (Real.pi * y 0) * Real.cos (Real.pi * y 1)) 0 := by
    simp only [mmsPhi_apply, EuclideanSpace.basisFun_apply, PiLp.add_apply, PiLp.smul_apply,
      PiLp.single_apply, Fin.isValue, ↓reduceIte, smul_eq_mul, mul_one, one_ne_zero,
      mul_zero, add_zero]
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (((hasDerivAt_cos_pi_add_local (y 0)).const_mul ((1 / 10 : ℝ) * Real.cos t)).mul_const
        (Real.cos (Real.pi * y 1)))
  exact fderiv_apply_basisFun_eq_deriv hdiff 0 hline

private lemma fderiv_mmsPhi_basis_one (t : ℝ) :
    (fun y : EuclideanSpace ℝ (Fin 2) ↦
      fderiv ℝ (mmsPhi t) y (EuclideanSpace.basisFun (Fin 2) ℝ 1)) =
      fun y ↦ -(1 / 10 : ℝ) * Real.pi * Real.cos t *
        Real.cos (Real.pi * y 0) * Real.sin (Real.pi * y 1) := by
  ext y
  have hdiff : DifferentiableAt ℝ (mmsPhi t) y :=
    ((contDiff_mmsPhi t).differentiable (by simp)) y
  have hline : HasDerivAt (fun s : ℝ ↦ mmsPhi t (y + s • EuclideanSpace.basisFun (Fin 2) ℝ 1))
      (-(1 / 10 : ℝ) * Real.pi * Real.cos t *
        Real.cos (Real.pi * y 0) * Real.sin (Real.pi * y 1)) 0 := by
    simp only [mmsPhi_apply, EuclideanSpace.basisFun_apply, PiLp.add_apply, PiLp.smul_apply,
      PiLp.single_apply, Fin.isValue, zero_ne_one, ↓reduceIte, smul_eq_mul, mul_zero,
      add_zero, mul_one]
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      ((hasDerivAt_cos_pi_add_local (y 1)).const_mul
        ((1 / 10 : ℝ) * Real.cos t * Real.cos (Real.pi * y 0)))
  exact fderiv_apply_basisFun_eq_deriv hdiff 1 hline

/-- Eigenfunction identity $\Delta \phi_{ex}(x, t) = -2\pi^2 \phi_{ex}(x, t)$ for the
manufactured phase field `mmsPhi` (`\eqref{eq:mms_phi}`). -/
theorem laplacian_mmsPhi (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (mmsPhi t) x = -2 * Real.pi ^ 2 * mmsPhi t x := by
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (mmsPhi t)) x :=
    (((contDiff_mmsPhi t).contDiffAt.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hfd_diff,
    Fin.sum_univ_two, fderiv_mmsPhi_basis_zero, fderiv_mmsPhi_basis_one]
  have hd0 : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(1 / 10 : ℝ) * Real.pi * Real.cos t *
        Real.sin (Real.pi * y 0) * Real.cos (Real.pi * y 1)) x := by
    have h0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) 0).differentiableAt
    have h1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) 1).differentiableAt
    exact ((((differentiableAt_const _).mul (h0.const_mul Real.pi).sin).mul
      (h1.const_mul Real.pi).cos))
  have hd1 : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(1 / 10 : ℝ) * Real.pi * Real.cos t *
        Real.cos (Real.pi * y 0) * Real.sin (Real.pi * y 1)) x := by
    have h0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) 0).differentiableAt
    have h1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) 1).differentiableAt
    exact ((((differentiableAt_const _).mul (h0.const_mul Real.pi).cos).mul
      (h1.const_mul Real.pi).sin))
  have hline0 : HasDerivAt
      (fun s : ℝ ↦ -(1 / 10 : ℝ) * Real.pi * Real.cos t *
        Real.sin (Real.pi * (x + s • EuclideanSpace.basisFun (Fin 2) ℝ 0) 0) *
        Real.cos (Real.pi * (x + s • EuclideanSpace.basisFun (Fin 2) ℝ 0) 1))
      (-(1 / 10 : ℝ) * Real.pi * Real.cos t * (Real.cos (Real.pi * x 0) * Real.pi) *
        Real.cos (Real.pi * x 1)) 0 := by
    simp only [EuclideanSpace.basisFun_apply, PiLp.add_apply, PiLp.smul_apply,
      PiLp.single_apply, Fin.isValue, ↓reduceIte, smul_eq_mul, mul_one, one_ne_zero,
      mul_zero, add_zero]
    simpa [mul_assoc] using
      (((hasDerivAt_sin_pi_add_local (x 0)).const_mul
        (-(1 / 10 : ℝ) * Real.pi * Real.cos t)).mul_const (Real.cos (Real.pi * x 1)))
  have hline1 : HasDerivAt
      (fun s : ℝ ↦ -(1 / 10 : ℝ) * Real.pi * Real.cos t *
        Real.cos (Real.pi * (x + s • EuclideanSpace.basisFun (Fin 2) ℝ 1) 0) *
        Real.sin (Real.pi * (x + s • EuclideanSpace.basisFun (Fin 2) ℝ 1) 1))
      (-(1 / 10 : ℝ) * Real.pi * Real.cos t * Real.cos (Real.pi * x 0) *
        (Real.cos (Real.pi * x 1) * Real.pi)) 0 := by
    simp only [EuclideanSpace.basisFun_apply, PiLp.add_apply, PiLp.smul_apply,
      PiLp.single_apply, Fin.isValue, zero_ne_one, ↓reduceIte, smul_eq_mul, mul_zero,
      add_zero, mul_one]
    simpa [mul_assoc] using
      ((hasDerivAt_sin_pi_add_local (x 1)).const_mul
        (-(1 / 10 : ℝ) * Real.pi * Real.cos t * Real.cos (Real.pi * x 0)))
  rw [fderiv_apply_basisFun_eq_deriv hd0 0 hline0, fderiv_apply_basisFun_eq_deriv hd1 1 hline1,
    mmsPhi_apply]
  ring

/-- Closed-form polynomial-in-$\phi_{ex}$ expression for `mmsChemPot`:
$\mu_{ex}(x, t) = \lambda(2\pi^2 \phi_{ex}(x, t) + f(\phi_{ex}(x, t)))$. -/
theorem mmsChemPot_eq (lam η t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    mmsChemPot lam η t x =
      lam * (2 * Real.pi ^ 2 * mmsPhi t x + bulkChemicalDeriv η (mmsPhi t x)) := by
  rw [mmsChemPot_apply, laplacian_mmsPhi]
  ring

/-- Smoothness (`C^∞`) of the manufactured chemical potential `mmsChemPot lam η t` on `ℝ²`. -/
theorem contDiff_mmsChemPot (lam η t : ℝ) : ContDiff ℝ ∞ (mmsChemPot lam η t) := by
  have heq : mmsChemPot lam η t = fun x ↦
      lam * (2 * Real.pi ^ 2 * mmsPhi t x + (1 / η ^ 2) * mmsPhi t x * (mmsPhi t x ^ 2 - 1)) := by
    ext x; rw [mmsChemPot_eq, bulkChemicalDeriv_def]
  rw [heq]
  have hφ := contDiff_mmsPhi t
  exact contDiff_const.mul ((contDiff_const.mul hφ).add
    ((contDiff_const.mul hφ).mul ((hφ.pow 2).sub contDiff_const)))

/-- Homogeneous Neumann boundary condition for `mmsChemPot lam η t` on all four faces of
`[0, 1]²`. -/
theorem mmsChemPot_normalDeriv_eq_zero_on_faces (lam η t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (x 0 = 0 → ⟪∇ (mmsChemPot lam η t) x, -(EuclideanSpace.single 0 1)⟫_ℝ = 0) ∧
    (x 0 = 1 → ⟪∇ (mmsChemPot lam η t) x, EuclideanSpace.single 0 1⟫_ℝ = 0) ∧
    (x 1 = 0 → ⟪∇ (mmsChemPot lam η t) x, -(EuclideanSpace.single 1 1)⟫_ℝ = 0) ∧
    (x 1 = 1 → ⟪∇ (mmsChemPot lam η t) x, EuclideanSpace.single 1 1⟫_ℝ = 0) := by
  let g : ℝ → ℝ := fun s ↦ lam * (2 * Real.pi ^ 2 * s + (1 / η ^ 2) * s * (s ^ 2 - 1))
  have hg_diff : Differentiable ℝ g := by
    intro s
    exact ((differentiableAt_id.const_mul (2 * Real.pi ^ 2)).add
      ((differentiableAt_id.const_mul (1 / η ^ 2)).mul
        ((differentiableAt_id.pow 2).sub (differentiableAt_const 1)))).const_mul lam
  have hcomp : mmsChemPot lam η t = g ∘ mmsPhi t := by
    ext y; simp only [Function.comp_apply, g]; rw [mmsChemPot_eq, bulkChemicalDeriv_def]
  have hgrad_chain : ∇ (mmsChemPot lam η t) x = deriv g (mmsPhi t x) • ∇ (mmsPhi t) x := by
    rw [hcomp]
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
    simp only [toDual_gradient, map_smul]
    exact ((hg_diff (mmsPhi t x)).hasDerivAt.comp_hasFDerivAt x
      (((contDiff_mmsPhi t).differentiable (by simp)) x).hasFDerivAt).fderiv
  obtain ⟨hL, hR, hB, hT⟩ := mmsPhi_normalDeriv_eq_zero_on_faces t x
  rw [hgrad_chain]
  simp only [inner_smul_left, conj_trivial]
  exact ⟨fun h ↦ by rw [hL h, mul_zero], fun h ↦ by rw [hR h, mul_zero],
    fun h ↦ by rw [hB h, mul_zero], fun h ↦ by rw [hT h, mul_zero]⟩

end MMSChemicalPotential

/-! ### 2. Temporal Cauchy Convergence Rate (`\S 4.2.1`) -/

section TemporalCauchyRate

/-- Empirical temporal Cauchy convergence rate
$r_{\Delta t} = \log_2(E_{\Delta t} / E_{\Delta t / 2})$ (`\S 4.2.1`, line 596). -/
def cauchyConvergenceRate (eCoarse eFine : ℝ) : ℝ :=
  Real.logb 2 (eCoarse / eFine)

/-- Definitional unfolding of `cauchyConvergenceRate`. -/
theorem cauchyConvergenceRate_def (eCoarse eFine : ℝ) :
    cauchyConvergenceRate eCoarse eFine = Real.logb 2 (eCoarse / eFine) := by rfl

@[simp, grind =]
theorem cauchyConvergenceRate_apply (eCoarse eFine : ℝ) :
    cauchyConvergenceRate eCoarse eFine = Real.logb 2 (eCoarse / eFine) := by rfl

/-- Exact second-order rate $r_{\Delta t} = 2$ for asymptotic quadratic error decay
$E_{\Delta t} = C \Delta t^2$ with $C > 0$ and $\Delta t > 0$. -/
theorem cauchyConvergenceRate_quadratic {C Δt : ℝ} (hC : 0 < C) (hΔt : 0 < Δt) :
    cauchyConvergenceRate (C * Δt ^ 2) (C * (Δt / 2) ^ 2) = 2 := by
  rw [cauchyConvergenceRate_apply,
    show (C * Δt ^ 2) / (C * (Δt / 2) ^ 2) = (2 : ℝ) ^ (2 : ℕ) by
      field_simp [hC.ne', hΔt.ne'],
    Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  norm_num

end TemporalCauchyRate

/-! ### 3. Two-Dimensional Vorticity and Enstrophy (`\S 4.2.2`) -/

section VorticityAndEnstrophy

/-- Planar scalar vorticity $\omega = \partial_{x_0} u_1 - \partial_{x_1} u_0$ of a
2D vector field $u : \mathbb{R}^2 \to \mathbb{R}^2$ (`\S 4.2.2`, line 628). -/
def vorticity2D (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fderiv ℝ (fun y ↦ u y 1) x (EuclideanSpace.single 0 1) -
    fderiv ℝ (fun y ↦ u y 0) x (EuclideanSpace.single 1 1)

/-- Definitional unfolding of `vorticity2D`. -/
theorem vorticity2D_def (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    vorticity2D u = fun x ↦
      fderiv ℝ (fun y ↦ u y 1) x (EuclideanSpace.single 0 1) -
        fderiv ℝ (fun y ↦ u y 0) x (EuclideanSpace.single 1 1) := by rfl

@[grind =]
theorem vorticity2D_apply (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    vorticity2D u x =
      fderiv ℝ (fun y ↦ u y 1) x (EuclideanSpace.single 0 1) -
        fderiv ℝ (fun y ↦ u y 0) x (EuclideanSpace.single 1 1) := by rfl

/-- The zero planar vector field has identically zero vorticity. -/
@[simp, grind =]
theorem vorticity2D_zero (x : EuclideanSpace ℝ (Fin 2)) : vorticity2D 0 x = 0 := by
  simp [vorticity2D_apply]

/-- Curl-free property of planar gradients: for any `C²` scalar field
$\psi : \mathbb{R}^2 \to \mathbb{R}$, `vorticity2D (∇ ψ) x = 0`. -/
theorem vorticity2D_gradient_eq_zero {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hψ : ContDiffAt ℝ 2 ψ x) :
    vorticity2D (∇ ψ) x = 0 := by
  have hgrad_eq : ∀ (j : Fin 2) (y : EuclideanSpace ℝ (Fin 2)),
      ∇ ψ y j = fderiv ℝ ψ y (EuclideanSpace.single j 1) := fun j y ↦ by
    have hproj : ⟪∇ ψ y, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = ∇ ψ y j := by
      rw [EuclideanSpace.inner_single_right]; simp
    rw [← hproj, gradient, InnerProductSpace.toDual_symm_apply]
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    (hψ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hd0 : fderiv ℝ (fun y ↦ ∇ ψ y 1) x (EuclideanSpace.single 0 1) =
      fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) := by
    simp_rw [hgrad_eq 1]
    have hL := (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 1 1)).hasFDerivAt.comp x
      hfd_diff.hasFDerivAt
    change fderiv ℝ
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 1 1)) ∘ fderiv ℝ ψ) x
        (EuclideanSpace.single 0 1) = _
    rw [hL.fderiv]
    rfl
  have hd1 : fderiv ℝ (fun y ↦ ∇ ψ y 0) x (EuclideanSpace.single 1 1) =
      fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) := by
    simp_rw [hgrad_eq 0]
    have hL := (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 0 1)).hasFDerivAt.comp x
      hfd_diff.hasFDerivAt
    change fderiv ℝ
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 0 1)) ∘ fderiv ℝ ψ) x
        (EuclideanSpace.single 1 1) = _
    rw [hL.fderiv]
    rfl
  rw [vorticity2D_apply, hd0, hd1,
    (hψ.isSymmSndFDerivAt (by simp)).eq (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1),
    sub_self]

/-- Planar enstrophy $\mathcal{E}(u) = \int_\Omega |\omega(x)|^2\,dx$ (`\S 4.2.2`, line 628). -/
def enstrophy2D (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ x in Ω, (vorticity2D u x) ^ 2

/-- Definitional unfolding of `enstrophy2D`. -/
theorem enstrophy2D_def (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    enstrophy2D Ω u = ∫ x in Ω, (vorticity2D u x) ^ 2 := by rfl

/-- Nonnegativity of `enstrophy2D Ω u`. -/
theorem enstrophy2D_nonneg (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ enstrophy2D Ω u :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- The zero velocity field has zero enstrophy. -/
@[simp, grind =]
theorem enstrophy2D_zero (Ω : Set (EuclideanSpace ℝ (Fin 2))) : enstrophy2D Ω 0 = 0 := by
  simp [enstrophy2D_def]

end VorticityAndEnstrophy

/-! ### 4. Spinodal Decomposition, Square Droplet, Cavity, and Rayleigh--Taylor Profiles -/

section BenchmarkInitialProfiles

/-- Spinodal decomposition initial phase profile $\phi_0(\mathbf{x}) = 0.2 - 0.01\, r(\mathbf{x})$
(`\S 4.3`, lines 688--690). -/
def spinodalInitPhi (r : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  0.2 - 0.01 * r x

/-- Definitional unfolding of `spinodalInitPhi`. -/
theorem spinodalInitPhi_def (r : EuclideanSpace ℝ (Fin 2) → ℝ) :
    spinodalInitPhi r = fun x ↦ 0.2 - 0.01 * r x := by rfl

@[simp, grind =]
theorem spinodalInitPhi_apply (r : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    spinodalInitPhi r x = 0.2 - 0.01 * r x := by rfl

/-- Bounded perturbation guarantee: whenever $|r(\mathbf{x})| \le 1$, the spinodal initial
phase satisfies $\phi_0(\mathbf{x}) \in [0.19, 0.21]$. -/
theorem spinodalInitPhi_mem_Icc {r : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hr : |r x| ≤ 1) :
    spinodalInitPhi r x ∈ Set.Icc 0.19 0.21 := by
  rcases abs_le.mp hr with ⟨h1, h2⟩
  rw [spinodalInitPhi_apply]
  exact ⟨by linarith, by linarith⟩

/-- Square droplet initial phase profile $\phi_0 = 1$ on $[0.4, 0.6]^2$ and $\phi_0 = -1$
elsewhere (`\S 4.4`, lines 831--843). -/
def squareDropletInitPhi (x : EuclideanSpace ℝ (Fin 2)) : ℝ := by
  classical
  exact if x ∈
      PaperLib.Analysis.PDE.euclideanBox (WithLp.toLp 2 ![0.4, 0.4]) (WithLp.toLp 2 ![0.6, 0.6])
    then 1 else -1

/-- Definitional unfolding of `squareDropletInitPhi`. -/
theorem squareDropletInitPhi_def :
    squareDropletInitPhi = fun x ↦
      by
        classical
        exact if x ∈
            PaperLib.Analysis.PDE.euclideanBox (WithLp.toLp 2 ![0.4, 0.4])
              (WithLp.toLp 2 ![0.6, 0.6])
          then 1 else -1 := by rfl

@[grind =]
theorem squareDropletInitPhi_apply (x : EuclideanSpace ℝ (Fin 2)) :
    squareDropletInitPhi x =
      by
        classical
        exact if x ∈
            PaperLib.Analysis.PDE.euclideanBox (WithLp.toLp 2 ![0.4, 0.4])
              (WithLp.toLp 2 ![0.6, 0.6])
          then 1 else -1 := by rfl

/-- The square droplet initial profile takes pure-phase values $\phi_0(\mathbf{x})^2 = 1$
everywhere. -/
@[simp, grind =]
theorem squareDropletInitPhi_sq_eq_one (x : EuclideanSpace ℝ (Fin 2)) :
    (squareDropletInitPhi x) ^ 2 = 1 := by
  rw [squareDropletInitPhi_apply]
  split_ifs <;> norm_num

/-- The bulk double-well free-energy density vanishes identically on `squareDropletInitPhi`. -/
@[simp, grind =]
theorem bulkDoubleWell_squareDropletInitPhi (η : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    bulkDoubleWell η (squareDropletInitPhi x) = 0 := by
  rw [bulkDoubleWell_def, squareDropletInitPhi_sq_eq_one]
  ring

/-- Two-phase lid-driven cavity initial diffuse-interface profile
$\phi_0(x, y) = \tanh\left(\frac{0.5 - y}{\sqrt{2}\eta}\right)$ (`\S 4.5`, lines 905--912). -/
def cavityInitPhi (η : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.tanh ((0.5 - x 1) / (Real.sqrt 2 * η))

/-- Definitional unfolding of `cavityInitPhi`. -/
theorem cavityInitPhi_def (η : ℝ) :
    cavityInitPhi η = fun x ↦ Real.tanh ((0.5 - x 1) / (Real.sqrt 2 * η)) := by rfl

@[grind =]
theorem cavityInitPhi_apply (η : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    cavityInitPhi η x = Real.tanh ((0.5 - x 1) / (Real.sqrt 2 * η)) := by rfl

/-- The diffuse interface of `cavityInitPhi` is centered along the horizontal midline
$x_1 = 0.5$. -/
@[simp, grind =]
theorem cavityInitPhi_half_eq_zero (η : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 = 0.5) :
    cavityInitPhi η x = 0 := by
  simp [cavityInitPhi_apply, hx]

/-- Regularized horizontal lid velocity profile $u(s, 1) = 16 s^2 (s - 1)^2$ on the top boundary
of $[0, 1]^2$ (`\S 4.5`, line 915). -/
def cavityTopLidSpeed (s : ℝ) : ℝ :=
  16 * s ^ 2 * (s - 1) ^ 2

/-- Definitional unfolding of `cavityTopLidSpeed`. -/
theorem cavityTopLidSpeed_def :
    cavityTopLidSpeed = fun s ↦ 16 * s ^ 2 * (s - 1) ^ 2 := by rfl

@[grind =]
theorem cavityTopLidSpeed_apply (s : ℝ) :
    cavityTopLidSpeed s = 16 * s ^ 2 * (s - 1) ^ 2 := by rfl

/-- Corner vanishing of `cavityTopLidSpeed` at $s = 0$. -/
@[simp, grind =]
theorem cavityTopLidSpeed_zero : cavityTopLidSpeed 0 = 0 := by
  simp [cavityTopLidSpeed_apply]

/-- Corner vanishing of `cavityTopLidSpeed` at $s = 1$. -/
@[simp, grind =]
theorem cavityTopLidSpeed_one : cavityTopLidSpeed 1 = 0 := by
  simp [cavityTopLidSpeed_apply]

/-- Midpoint peak value `cavityTopLidSpeed (1 / 2) = 1`. -/
@[grind =]
theorem cavityTopLidSpeed_half : cavityTopLidSpeed (1 / 2) = 1 := by
  rw [cavityTopLidSpeed_apply]
  norm_num

/-- Nonnegativity of `cavityTopLidSpeed s` for all $s \in \mathbb{R}$. -/
theorem cavityTopLidSpeed_nonneg (s : ℝ) : 0 ≤ cavityTopLidSpeed s := by
  rw [cavityTopLidSpeed_apply]
  positivity

/-- Unit upper bound `cavityTopLidSpeed s ≤ 1` for all $s \in [0, 1]$. -/
theorem cavityTopLidSpeed_le_one {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    cavityTopLidSpeed s ≤ 1 := by
  rw [cavityTopLidSpeed_apply]
  have h1 : 0 ≤ (1 - 2 * s) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ 1 + 4 * s * (1 - s) := by nlinarith
  have hid : 1 - 16 * s ^ 2 * (s - 1) ^ 2 = (1 - 2 * s) ^ 2 * (1 + 4 * s * (1 - s)) := by ring
  nlinarith [mul_nonneg h1 h2]

/-- Rayleigh--Taylor phase-interpolated fluid density
$\rho(\phi) = \rho_1 \frac{1 + \phi}{2} + \rho_2 \frac{1 - \phi}{2}$ (`\S 4.6`, line 1026). -/
def rtDensity (ρ₁ ρ₂ φ : ℝ) : ℝ :=
  ρ₁ * ((1 + φ) / 2) + ρ₂ * ((1 - φ) / 2)

/-- Definitional unfolding of `rtDensity`. -/
theorem rtDensity_def (ρ₁ ρ₂ φ : ℝ) :
    rtDensity ρ₁ ρ₂ φ = ρ₁ * ((1 + φ) / 2) + ρ₂ * ((1 - φ) / 2) := by rfl

@[grind =]
theorem rtDensity_apply (ρ₁ ρ₂ φ : ℝ) :
    rtDensity ρ₁ ρ₂ φ = ρ₁ * ((1 + φ) / 2) + ρ₂ * ((1 - φ) / 2) := by rfl

/-- Pure-phase density $\rho(1) = \rho_1$. -/
@[simp, grind =]
theorem rtDensity_one (ρ₁ ρ₂ : ℝ) : rtDensity ρ₁ ρ₂ 1 = ρ₁ := by
  rw [rtDensity_apply]
  ring

/-- Pure-phase density $\rho(-1) = \rho_2$. -/
@[simp, grind =]
theorem rtDensity_neg_one (ρ₁ ρ₂ : ℝ) : rtDensity ρ₁ ρ₂ (-1) = ρ₂ := by
  rw [rtDensity_apply]
  ring

/-- Background arithmetic-mean density $\rho(0) = (\rho_1 + \rho_2) / 2$ (`\S 4.6`, line 1058). -/
@[simp, grind =]
theorem rtDensity_zero (ρ₁ ρ₂ : ℝ) : rtDensity ρ₁ ρ₂ 0 = (ρ₁ + ρ₂) / 2 := by
  rw [rtDensity_apply]
  ring

/-- Perturbed initial interface curve $y_0(s) = 2 + 0.1 \cos(2\pi s)$ for the Rayleigh--Taylor
instability benchmark (`\S 4.6`, line 1044). -/
def rtInterfaceY (s : ℝ) : ℝ :=
  2 + 0.1 * Real.cos (2 * Real.pi * s)

/-- Definitional unfolding of `rtInterfaceY`. -/
theorem rtInterfaceY_def :
    rtInterfaceY = fun s ↦ 2 + 0.1 * Real.cos (2 * Real.pi * s) := by rfl

@[simp, grind =]
theorem rtInterfaceY_apply (s : ℝ) :
    rtInterfaceY s = 2 + 0.1 * Real.cos (2 * Real.pi * s) := by rfl

/-- Vertical range bound $y_0(s) \in [1.9, 2.1]$ for all $s \in \mathbb{R}$. -/
theorem rtInterfaceY_mem_Icc (s : ℝ) : rtInterfaceY s ∈ Set.Icc 1.9 2.1 := by
  rw [rtInterfaceY_apply]
  have hc1 := Real.neg_one_le_cos (2 * Real.pi * s)
  have hc2 := Real.cos_le_one (2 * Real.pi * s)
  exact ⟨by linarith, by linarith⟩

end BenchmarkInitialProfiles

/-! ### 5. Buoyancy-Coupled Phase-Field PDE (`\S 4.6`, lines 991--1036) -/

section BuoyancyCHNS

/-- Classical smooth solution predicate for the 2D buoyancy-coupled phase-field system of
Section 4.6 (`CHNS_final.tex`, lines 991--1036):
- $\phi_t + \nabla\cdot(\phi u) = M \Delta\mu$,
- $\mu = \lambda(-\Delta\phi + f(\phi))$,
- $\rho_0(u_t + (u\cdot\nabla)u) + \nabla p - \nu\Delta u = -\rho(\phi) g \mathbf{j}$ where
  $\rho(\phi) = \mathrm{rtDensity}\,\rho_1\,\rho_2\,\phi$ and $\mathbf{j} = (0, 1)^T$,
- $\nabla\cdot u = 0$, with no-slip velocity and homogeneous Neumann phase/chemical-potential
  boundary conditions on `D : GaussGreenBundle 2`. -/
def IsClassicalBuoyancyCHNS
    (Ω U : Set (EuclideanSpace ℝ (Fin 2))) (D : GaussGreenBundle 2)
    (I : Set ℝ) (M lam η ν ρ₀ ρ₁ ρ₂ g : ℝ)
    (φ μ p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsOpen U ∧ closure Ω ⊆ U ∧
    IsGaussGreenBoundaryDomain Ω D ∧
    IsOpen I ∧
    ContDiffOn ℝ 2 (Function.uncurry φ) (I ×ˢ U) ∧
    (∀ t ∈ I, ContDiffOn ℝ 2 (μ t) U) ∧
    (∀ t ∈ I, ContDiffOn ℝ 1 (p t) U) ∧
    ContDiffOn ℝ 1 (Function.uncurry u) (I ×ˢ U) ∧
    (∀ t ∈ I, ContDiffOn ℝ 2 (u t) U) ∧
    (∀ t ∈ I, ∀ x ∈ Ω,
      deriv (fun s ↦ φ s x) t + fderivDivergence (fun y ↦ φ t y • u t y) x = M * Δ (μ t) x) ∧
    (∀ t ∈ I, ∀ x ∈ Ω, μ t x = lam * (-Δ (φ t) x + bulkChemicalDeriv η (φ t x))) ∧
    (∀ t ∈ I, ∀ x ∈ Ω,
      ρ₀ • (deriv (fun s ↦ u s x) t + TauCeti.PDE.directionalConvection (u t) (u t) x) +
        ∇ (p t) x - ν • Δ (u t) x =
        -(rtDensity ρ₁ ρ₂ (φ t x) * g) • EuclideanSpace.single 1 1) ∧
    (∀ t ∈ I, ∀ x ∈ Ω, fderivDivergence (u t) x = 0) ∧
    (∀ t ∈ I, ∀ y ∈ frontier Ω, u t y = 0) ∧
    (∀ t ∈ I, ∀ y ∈ frontier Ω, ⟪∇ (φ t) y, D.outwardNormal y⟫_ℝ = 0) ∧
    (∀ t ∈ I, ∀ y ∈ frontier Ω, ⟪∇ (μ t) y, D.outwardNormal y⟫_ℝ = 0)

/-- Definitional unfolding of `IsClassicalBuoyancyCHNS`. -/
theorem IsClassicalBuoyancyCHNS_def
    (Ω U : Set (EuclideanSpace ℝ (Fin 2))) (D : GaussGreenBundle 2)
    (I : Set ℝ) (M lam η ν ρ₀ ρ₁ ρ₂ g : ℝ)
    (φ μ p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    IsClassicalBuoyancyCHNS Ω U D I M lam η ν ρ₀ ρ₁ ρ₂ g φ μ p u ↔
      IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsOpen U ∧ closure Ω ⊆ U ∧
        IsGaussGreenBoundaryDomain Ω D ∧
        IsOpen I ∧
        ContDiffOn ℝ 2 (Function.uncurry φ) (I ×ˢ U) ∧
        (∀ t ∈ I, ContDiffOn ℝ 2 (μ t) U) ∧
        (∀ t ∈ I, ContDiffOn ℝ 1 (p t) U) ∧
        ContDiffOn ℝ 1 (Function.uncurry u) (I ×ˢ U) ∧
        (∀ t ∈ I, ContDiffOn ℝ 2 (u t) U) ∧
        (∀ t ∈ I, ∀ x ∈ Ω,
          deriv (fun s ↦ φ s x) t + fderivDivergence (fun y ↦ φ t y • u t y) x =
            M * Δ (μ t) x) ∧
        (∀ t ∈ I, ∀ x ∈ Ω, μ t x = lam * (-Δ (φ t) x + bulkChemicalDeriv η (φ t x))) ∧
        (∀ t ∈ I, ∀ x ∈ Ω,
          ρ₀ • (deriv (fun s ↦ u s x) t + TauCeti.PDE.directionalConvection (u t) (u t) x) +
            ∇ (p t) x - ν • Δ (u t) x =
            -(rtDensity ρ₁ ρ₂ (φ t x) * g) • EuclideanSpace.single 1 1) ∧
        (∀ t ∈ I, ∀ x ∈ Ω, fderivDivergence (u t) x = 0) ∧
        (∀ t ∈ I, ∀ y ∈ frontier Ω, u t y = 0) ∧
        (∀ t ∈ I, ∀ y ∈ frontier Ω, ⟪∇ (φ t) y, D.outwardNormal y⟫_ℝ = 0) ∧
        (∀ t ∈ I, ∀ y ∈ frontier Ω, ⟪∇ (μ t) y, D.outwardNormal y⟫_ℝ = 0) := by rfl

/-- Phase mass conservation for the buoyancy-coupled CHNS system: the spatial integral of
$\partial_t \phi(x, t)$ vanishes at every $t \in I$. -/
theorem IsClassicalBuoyancyCHNS.integral_phase_timeDeriv_eq_zero
    {Ω U : Set (EuclideanSpace ℝ (Fin 2))} {D : GaussGreenBundle 2}
    {I : Set ℝ} {M lam η ν ρ₀ ρ₁ ρ₂ g : ℝ}
    {φ μ p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (h : IsClassicalBuoyancyCHNS Ω U D I M lam η ν ρ₀ ρ₁ ρ₂ g φ μ p u)
    {t : ℝ} (ht : t ∈ I) :
    ∫ x in Ω, deriv (fun s ↦ φ s x) t = 0 := by
  rcases h with ⟨hΩ_open, hΩ_bdd, hU, hcl, hD, hI, hφ_st, hμ, _, _, hu,
    heq1, _, _, _, hu_bdy, _, hμ_bdy⟩
  have hφ : ContDiffOn ℝ 2 (φ t) U :=
    hφ_st.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx ↦ ⟨ht, hx⟩
  have hφt : ContDiffOn ℝ 1 (fun y ↦ deriv (fun s ↦ φ s y) t) U := by
    have hf' := hφ_st.fderiv_left hI (n := 1)
    have h1 : ContDiffOn ℝ 1 (fun y ↦ fderiv ℝ (fun r ↦ φ r y) t (1 : ℝ)) U :=
      (hf'.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy ↦ ⟨ht, hy⟩).clm_apply
        contDiffOn_const
    exact h1.congr fun y _ ↦ by rw [fderiv_eq_smul_deriv, one_smul]
  have hdiv0 : ∫ x in Ω, fderivDivergence (fun y ↦ φ t y • u t y) x = 0 := by
    rw [integral_fderivDivergence_eq_boundary_of_contDiffOn hΩ_open hΩ_bdd hU hcl hD
      (F := fun y ↦ φ t y • u t y)
      ((hφ.of_le (by norm_num)).smul ((hu t ht).of_le (by norm_num)))]
    exact setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by simp [hu_bdy t ht y hy]
  have hlap0 : ∫ x in Ω, Δ (μ t) x = 0 := by
    have h1 := integral_mul_laplacian_eq_neg_inner_grad hΩ_open hΩ_bdd hU hcl hD
      (ψ := fun _ ↦ (1 : ℝ)) contDiffOn_const (hμ t ht) (hμ_bdy t ht)
    simpa [gradient_const] using h1
  have hpt :
      ∫ x in Ω, (deriv (fun s ↦ φ s x) t + fderivDivergence (fun y ↦ φ t y • u t y) x) =
      ∫ x in Ω, M * Δ (μ t) x :=
    setIntegral_congr_fun hΩ_open.measurableSet fun x hx ↦ heq1 t ht x hx
  have hint_φt : IntegrableOn (fun y ↦ deriv (fun s ↦ φ s y) t) Ω volume :=
    ((hφt.continuousOn.mono hcl).integrableOn_compact hΩ_bdd.isCompact_closure).mono_set
      subset_closure
  have hint_div : IntegrableOn (fderivDivergence (fun y ↦ φ t y • u t y)) Ω volume :=
    integrableOn_fderivDivergence_of_contDiffOn hΩ_bdd hU hcl
      ((hφ.of_le (by norm_num)).smul ((hu t ht).of_le (by norm_num)))
  rw [integral_add hint_φt hint_div, integral_const_mul, hdiv0, hlap0, mul_zero, add_zero] at hpt
  exact hpt

/-- Continuous phase mass conservation (`HasDerivAt` form) for `IsClassicalBuoyancyCHNS`. -/
theorem IsClassicalBuoyancyCHNS.hasDerivAt_integral_phase_eq_zero
    {Ω U : Set (EuclideanSpace ℝ (Fin 2))} {D : GaussGreenBundle 2}
    {I : Set ℝ} {M lam η ν ρ₀ ρ₁ ρ₂ g : ℝ}
    {φ μ p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (h : IsClassicalBuoyancyCHNS Ω U D I M lam η ν ρ₀ ρ₁ ρ₂ g φ μ p u)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ ∫ x in Ω, φ s x) 0 t := by
  have h0 := h.integral_phase_timeDeriv_eq_zero ht
  rcases h with ⟨_, hΩ_bdd, _, hcl, _, hI, hφ_st, _⟩
  have hF := hφ_st.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hfd := hasFDerivAt_integral_of_contDiffOn (μ := volume) (hI.mem_nhds ht)
    hΩ_bdd.isCompact_closure hΩ_bdd.measure_lt_top.ne subset_closure
    (hF.mono (prod_mono_right hcl))
  have hcont_fd : ContinuousOn
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ (fun r ↦ φ r x) t) U :=
    ((hF.fderiv_left hI (n := 0)).continuousOn).comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ hx ↦ ⟨ht, hx⟩
  have hint_fd : Integrable (fun x ↦ fderiv ℝ (fun r ↦ φ r x) t) (volume.restrict Ω) :=
    ((hcont_fd.mono hcl).integrableOn_compact hΩ_bdd.isCompact_closure).mono_set subset_closure
  have hd := hfd.hasDerivAt
  rw [ContinuousLinearMap.integral_apply hint_fd (1 : ℝ)] at hd
  refine (hd.congr_deriv ?_).congr_deriv h0
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [fderiv_eq_smul_deriv, one_smul]

/-- Pointwise hydrostatic balance of the Rayleigh--Taylor momentum equation on the benchmark box
$[0, 1] \times [0, 4]$: for pure lighter phase $\phi \equiv -1$, $u \equiv 0$, and hydrostatic
pressure $p(x) = -\rho_2 g x_1$, the buoyancy momentum equation holds identically. -/
theorem rt_hydrostatic_momentum_balance (ρ₀ ρ₁ ρ₂ g ν : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    let p : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ -(ρ₂ * g * y 1)
    let u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ 0
    ρ₀ • (deriv (fun s ↦ u s x) 0 + TauCeti.PDE.directionalConvection (u 0) (u 0) x) +
      ∇ p x - ν • Δ (u 0) x =
      -(rtDensity ρ₁ ρ₂ (-1) * g) • EuclideanSpace.single 1 1 ∧
    (∇ p x ≠ 0 ∨ ρ₂ * g = 0) := by
  intro p u
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := -(ρ₂ * g) • EuclideanSpace.proj (𝕜 := ℝ) 1
  have hp_lin : HasFDerivAt p L x :=
    L.hasFDerivAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by simp [L, p])
  have hgrad_p : ∇ p x = -(ρ₂ * g) • EuclideanSpace.single 1 1 := by
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
    rw [toDual_gradient, hp_lin.fderiv]
    ext v
    simp [L, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  have hlap_v0 : Δ (u 0) x = 0 := by simp [u, TauCeti.laplacian_eq_traceL]
  refine ⟨?_, ?_⟩
  · dsimp only [u]
    rw [hlap_v0, hgrad_p]
    simp [TauCeti.PDE.directionalConvection_apply, deriv_const, neg_smul]
  · by_cases h0 : ρ₂ * g = 0
    · exact Or.inr h0
    · refine Or.inl ?_
      rw [hgrad_p]
      intro h
      have hcoord : -(ρ₂ * g) = 0 := by
        simpa [PiLp.single_apply] using
          congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v : Fin 2 → ℝ)) h) 1
      exact h0 (neg_eq_zero.mp hcoord)

/-- **Intended-domain joint non-vacuity of `IsClassicalBuoyancyCHNS`**: on the 2D unit disk
$B(0, 1) \subseteq \mathbb{R}^2$ with the Section 4.6 Rayleigh--Taylor parameters
$\rho_1 = 3, \rho_2 = 1, \rho_0 = 2, g = 10, \eta = 0.01, \lambda = 10^{-4}, M = 0.1, \nu = 1$,
the hydrostatic pure-phase state $\phi \equiv -1$, $\mu \equiv 0$, $u \equiv 0$,
$p(x) = -\rho_2 g x_1$ satisfies `IsClassicalBuoyancyCHNS` with non-vanishing pressure gradient
`∇ (p 0) 0 ≠ 0` and continuous mass conservation. -/
theorem nonvacuous_IsClassicalBuoyancyCHNS :
    ∃ (φ μ p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
      (u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      IsClassicalBuoyancyCHNS (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) Set.univ
        (TauCeti.PDE.ballGaussGreenBundle (0 : EuclideanSpace ℝ (Fin 2)) 1)
        Set.univ 0.1 1e-4 0.01 1 2 3 1 10 φ μ p u ∧
      (∀ t : ℝ, HasDerivAt
        (fun s ↦ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, φ s x) 0 t) ∧
      ∇ (p 0) 0 ≠ 0 := by
  let φ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ -1
  let μ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 0
  let p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ y ↦ -(1 * 10 * y 1)
  let u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ 0
  let L0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    -((1 : ℝ) * 10) • EuclideanSpace.proj (𝕜 := ℝ) 1
  have hp_cd : ∀ t : ℝ, ContDiffOn ℝ 1 (p t) Set.univ := fun t ↦
    (L0.contDiff (𝕜 := ℝ) (n := 1)).contDiffOn.congr fun y _ ↦ by simp [L0, p]
  have hgrad_const : ∀ (c : ℝ) (y : EuclideanSpace ℝ (Fin 2)),
      ∇ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c) y = 0 := fun c y ↦ by
    change ∇ (Function.const _ c) y = 0
    rw [gradient_const]
  have hlap_const : ∀ (c : ℝ) (y : EuclideanSpace ℝ (Fin 2)),
      Δ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c) y = 0 := fun c y ↦ by
    simp [TauCeti.laplacian_eq_traceL]
  have hlap_v0 : ∀ y : EuclideanSpace ℝ (Fin 2),
      Δ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : EuclideanSpace ℝ (Fin 2))) y = 0 := fun y ↦ by
    simp [TauCeti.laplacian_eq_traceL]
  have hdiv_v0 : ∀ y : EuclideanSpace ℝ (Fin 2),
      fderivDivergence (fun _ : EuclideanSpace ℝ (Fin 2) ↦
        (0 : EuclideanSpace ℝ (Fin 2))) y = 0 := fun y ↦ by
    simp [fderivDivergence_apply]
  have hgrad_p : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      ∇ (p t) x = -((1 : ℝ) * 10) • EuclideanSpace.single 1 1 := fun t x ↦ by
    have hlin : HasFDerivAt (p t) L0 x :=
      L0.hasFDerivAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by simp [L0, p])
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
    rw [toDual_gradient, hlin.fderiv]
    ext v
    simp [L0, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  have hsys : IsClassicalBuoyancyCHNS (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) Set.univ
      (TauCeti.PDE.ballGaussGreenBundle (0 : EuclideanSpace ℝ (Fin 2)) 1)
      Set.univ 0.1 1e-4 0.01 1 2 3 1 10 φ μ p u := by
    rw [IsClassicalBuoyancyCHNS_def]
    refine ⟨Metric.isOpen_ball, Metric.isBounded_ball, isOpen_univ, subset_univ _,
      TauCeti.PDE.isGaussGreenBoundaryDomain_ball (by norm_num) _ zero_lt_one,
      isOpen_univ, contDiffOn_const, fun _ _ ↦ contDiffOn_const, fun t _ ↦ hp_cd t,
      contDiffOn_const, fun _ _ ↦ contDiffOn_const,
      fun _ _ x _ ↦ ?_, fun _ _ x _ ↦ ?_, fun t _ x _ ↦ ?_,
      fun _ _ x _ ↦ hdiv_v0 x, fun _ _ _ _ ↦ rfl,
      fun _ _ y _ ↦ by dsimp only [φ]; rw [hgrad_const, inner_zero_left],
      fun _ _ y _ ↦ by dsimp only [μ]; rw [hgrad_const, inner_zero_left]⟩
    · dsimp only [φ, u, μ]
      rw [hlap_const _ x]
      simp [deriv_const, hdiv_v0]
    · dsimp only [φ, μ]
      rw [hlap_const _ x]
      simp [bulkChemicalDeriv_def]
    · dsimp only [φ, u]
      rw [hlap_v0, hgrad_p t x]
      simp [TauCeti.PDE.directionalConvection_apply, deriv_const, neg_smul]
  refine ⟨φ, μ, p, u, hsys,
    fun t ↦ hsys.hasDerivAt_integral_phase_eq_zero (Set.mem_univ t), ?_⟩
  rw [hgrad_p 0 0]
  intro h
  have hcoord : -((1 : ℝ) * 10) = 0 := by
    simpa [PiLp.single_apply] using
      congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v : Fin 2 → ℝ)) h) 1
  norm_num at hcoord

end BuoyancyCHNS

end Papers.arxiv_2608_26046

end
