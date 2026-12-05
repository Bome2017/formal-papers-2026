module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shauvik Biswas, "Can wormholes have
   vanishing Love numbers?", arXiv:2605.03025 (v2), https://arxiv.org/abs/2605.03025v2, DOI:
   https://doi.org/10.1103/z8hm-fvx3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_03025.AxialMetricFamily
public import Papers.arxiv_2605_03025.AxialMetricVariation
public import Papers.arxiv_2605_03025.AxialPerturbations
public import Papers.arxiv_2605_03025.DadhichWormhole
public import Papers.arxiv_2605_03025.NearThroatAsymptotics
public import Papers.arxiv_2605_03025.PerturbativeLove
public import Papers.arxiv_2605_03025.SpacetimeGeometry

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2605_03025.WormholeCurvature

/-!
# Perturbed Anisotropic Fluid Stress-Energy, Static Master Equations, and Dadhich Bridge

Formalizes the anisotropic fluid perturbation variations, static gauge reduction (`h₁ = 0`),
static axial master equations `\label{master-Love}` and `\label{master-Love-2}`,
isotropic/vacuum comparison (`main.tex:183`), and end-to-end bridge to the `O(p)` Love-number
ODE and Appendix A in Shauvik Biswas, *"Can wormholes have
vanishing Love numbers?"*, `arXiv:2605.03025v2`:

- `fluidRadialCov`, `fluidVelVecCase1`, `fluidVelCovCase1`, `fluidVelCovCase2`,
  `fluidTensorFamilyCase1`, `fluidTensorFamilyCase2`: perturbed stress-energy bilinear tensor fields
  on `U : Opens E4` for both fundamental-variable prescriptions (`u^μ` perturbed in Case 1 and
  hypersurface-orthogonal `u_μ` in Case 2).
- `hasDerivAt_fluidTensorFamilyCase1`, `hasDerivAt_fluidTensorFamilyCase2`,
  `fluidCase1_03_of_fluidAxialVelCoeff`: exact first-order stress-energy variations
  (`main.tex:156–167`).
- `static_h1_eq_zero_of_linearized_einstein_13`,
  `masterFluidLHS1_eq_zero_of_linearized_einstein_03`,
  `masterFluidLHS2_eq_zero_of_linearized_einstein_03`, `masterFluidLHS1_sub_masterFluidLHS2`:
  exact derivation of the static axial master equations from linearized Einstein's equations.
- `diffOpO_two_eq_diffOpONear`, `dadhich_static_master_and_love_bridge`,
  `dadhich_axial_nonvacuity_witness`: end-to-end instantiation on `dadhichMetric` connecting
  Sections 2, 3, 4, and Appendix A with concrete joint non-vacuity.

## Source correspondence

`main.tex` (`arXiv:2605.03025v2`), Section 3 (`\label{sec-3}`,
`main.tex:155–185`), `\label{master-Love-2}`.

## Source notes

- `main.tex:157` prints `δT_{rθ}` on the LHS for the `(r, φ)` axial component `p_t h_{rφ}`
  (formalized as the `(1, 3)` component of `hasDerivAt_fluidTensorFamilyCase{1,2}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_03025

open Bundle CovariantDerivative Filter Module Set TopologicalSpace TauCeti.Manifold
open scoped ContDiff Manifold Matrix Topology

/-! ### 1. Anisotropic Fluid Perturbation Tensors (`main.tex:155–167`) -/

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

/-- Radial unit anisotropy covector `k_μ = (0, g(r)^{-1/2}, 0, 0)`. -/
def fluidRadialCov (g : ℝ → ℝ) (x : E4) : E4 →L[ℝ] ℝ :=
  Real.sqrt (g (x 1))⁻¹ • coordCLM 1

theorem fluidRadialCov_def (g : ℝ → ℝ) (x : E4) :
    fluidRadialCov g x = Real.sqrt (g (x 1))⁻¹ • coordCLM 1 := by rfl

@[simp]
theorem fluidRadialCov_apply (g : ℝ → ℝ) (x w : E4) :
    fluidRadialCov g x w = Real.sqrt (g (x 1))⁻¹ * w 1 := by
  simp [fluidRadialCov_def]

/-- Fluid 4-velocity perturbation coefficient `δu^φ` (`main.tex:165–167`). -/
def fluidAxialVelCoeff (l : ℕ) (f ρ pt : ℝ → ℝ) (aFn : E4 → ℝ) (x : E4) : ℝ :=
  Real.sqrt (f (x 1)) * aFn x / (4 * Real.pi * (x 1) ^ 2 * (ρ (x 1) + pt (x 1))) *
    (legendrePolarDeriv l (x 2) / Real.sin (x 2))

theorem fluidAxialVelCoeff_def (l : ℕ) (f ρ pt : ℝ → ℝ) (aFn : E4 → ℝ) (x : E4) :
    fluidAxialVelCoeff l f ρ pt aFn x =
      Real.sqrt (f (x 1)) * aFn x / (4 * Real.pi * (x 1) ^ 2 * (ρ (x 1) + pt (x 1))) *
        (legendrePolarDeriv l (x 2) / Real.sin (x 2)) := by rfl

/-- Perturbed contravariant 4-velocity `u^μ(ε) = f^{-1/2} δ^μ_t + η(ε) δu^φ δ^μ_φ`. -/
def fluidVelVecCase1 (f : ℝ → ℝ) (δu3 : E4 → ℝ) (δ ε : ℝ) (x : E4) : E4 :=
  (Real.sqrt (f (x 1)))⁻¹ • e4Basis 0 + bumpParam δ ε • (δu3 x • e4Basis 3)

theorem fluidVelVecCase1_def (f : ℝ → ℝ) (δu3 : E4 → ℝ) (δ ε : ℝ) (x : E4) :
    fluidVelVecCase1 f δu3 δ ε x =
      (Real.sqrt (f (x 1)))⁻¹ • e4Basis 0 + bumpParam δ ε • (δu3 x • e4Basis 3) := by rfl

/-- Case 1 perturbed covariant 4-velocity `u_μ(ε) = g_{ε, μν} u^ν(ε)` (`u^μ` fundamental). -/
def fluidVelCovCase1 (f g : ℝ → ℝ) (u v δu3 : E4 → ℝ) (δ ε : ℝ) (x : E4) : E4 →L[ℝ] ℝ :=
  axialFamilyAmbientBilin f g u v δ ε x (fluidVelVecCase1 f δu3 δ ε x)

theorem fluidVelCovCase1_def (f g : ℝ → ℝ) (u v δu3 : E4 → ℝ) (δ ε : ℝ) (x : E4) :
    fluidVelCovCase1 f g u v δu3 δ ε x =
      axialFamilyAmbientBilin f g u v δ ε x (fluidVelVecCase1 f δu3 δ ε x) := by rfl

/-- Case 2 hypersurface-orthogonal covariant 4-velocity `u_μ = (-√f, 0, 0, 0)` (`u_μ` fundamental).
-/
def fluidVelCovCase2 (f : ℝ → ℝ) (x : E4) : E4 →L[ℝ] ℝ :=
  (-Real.sqrt (f (x 1))) • coordCLM 0

theorem fluidVelCovCase2_def (f : ℝ → ℝ) (x : E4) :
    fluidVelCovCase2 f x = (-Real.sqrt (f (x 1))) • coordCLM 0 := by rfl

@[simp]
theorem fluidVelCovCase2_apply (f : ℝ → ℝ) (x w : E4) :
    fluidVelCovCase2 f x w = -Real.sqrt (f (x 1)) * w 0 := by
  simp [fluidVelCovCase2_def]

/-- Coordinate bilinear form family `T_{μν}(ε)` for Case 1 (`u^μ` fundamental). -/
def fluidBilinFamilyCase1 (f g ρ pr pt : ℝ → ℝ) (u v δu3 : E4 → ℝ) (δ ε : ℝ) (x : E4) :
    E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  (ρ (x 1) + pt (x 1)) •
      (fluidVelCovCase1 f g u v δu3 δ ε x).smulRight (fluidVelCovCase1 f g u v δu3 δ ε x) +
    pt (x 1) • axialFamilyAmbientBilin f g u v δ ε x +
    (pr (x 1) - pt (x 1)) • (fluidRadialCov g x).smulRight (fluidRadialCov g x)

/-- Tangent-bundle tensor field `T_{μν}(ε)` on `U : Opens E4` for Case 1 (`u^μ` perturbed). -/
def fluidTensorFamilyCase1 (U : Opens E4) (f g ρ pr pt : ℝ → ℝ) (u v δu3 : E4 → ℝ)
    (δ ε : ℝ) (x : U) :
    TangentSpace I4 x →L[ℝ] TangentSpace I4 x →L[ℝ] ℝ :=
  restrictOpenTangentSpaceBilinear
    (e4TangentBilin (fluidBilinFamilyCase1 f g ρ pr pt u v δu3 δ ε)) U x

/-- Coordinate bilinear form family `T_{μν}(ε)` for Case 2 (`u_μ` fundamental). -/
def fluidBilinFamilyCase2 (f g ρ pr pt : ℝ → ℝ) (u v : E4 → ℝ) (δ ε : ℝ) (x : E4) :
    E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  (ρ (x 1) + pt (x 1)) • (fluidVelCovCase2 f x).smulRight (fluidVelCovCase2 f x) +
    pt (x 1) • axialFamilyAmbientBilin f g u v δ ε x +
    (pr (x 1) - pt (x 1)) • (fluidRadialCov g x).smulRight (fluidRadialCov g x)

/-- Tangent-bundle tensor field `T_{μν}(ε)` on `U : Opens E4` for Case 2 (`u_μ` orthogonal). -/
def fluidTensorFamilyCase2 (U : Opens E4) (f g ρ pr pt : ℝ → ℝ) (u v : E4 → ℝ)
    (δ ε : ℝ) (x : U) :
    TangentSpace I4 x →L[ℝ] TangentSpace I4 x →L[ℝ] ℝ :=
  restrictOpenTangentSpaceBilinear
    (e4TangentBilin (fluidBilinFamilyCase2 f g ρ pr pt u v δ ε)) U x

private lemma fluidVelCovCase1_e4Basis (f g : ℝ → ℝ) (u v δu3 : E4 → ℝ) (δ ε : ℝ) (x : E4)
    (hf0 : 0 ≤ f (x 1)) (j : Fin 4) :
    fluidVelCovCase1 f g u v δu3 δ ε x (e4Basis j) =
      if j = 0 then -Real.sqrt (f (x 1)) + bumpParam δ ε ^ 2 * (δu3 x * u x)
      else if j = 1 then bumpParam δ ε ^ 2 * (δu3 x * v x)
      else if j = 2 then 0
      else bumpParam δ ε *
        ((Real.sqrt (f (x 1)))⁻¹ * u x + δu3 x * ((x 1) ^ 2 * Real.sin (x 2) ^ 2)) := by
  rw [fluidVelCovCase1_def, fluidVelVecCase1_def, axialFamilyAmbientBilin_def]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul, smul_eq_mul,
    wormholeBilin_apply, axialBilin_apply, e4Basis_apply]
  have hsqrt : (Real.sqrt (f (x 1)))⁻¹ * -(f (x 1)) = -Real.sqrt (f (x 1)) := by
    by_cases hf : f (x 1) = 0
    · simp [hf]
    · have hsq : Real.sqrt (f (x 1)) ^ 2 = f (x 1) := Real.sq_sqrt hf0
      have hs : Real.sqrt (f (x 1)) ≠ 0 :=
        Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne hf0 (Ne.symm hf))
      calc (Real.sqrt (f (x 1)))⁻¹ * -(f (x 1))
          = (Real.sqrt (f (x 1)))⁻¹ * -(Real.sqrt (f (x 1)) ^ 2) := by rw [hsq]
        _ = -Real.sqrt (f (x 1)) := by field_simp [hs]
  fin_cases j <;> simp [hsqrt] <;> ring

private lemma fluidVelCovCase1_apply_zero (f g : ℝ → ℝ) (u v δu3 : E4 → ℝ) (δ : ℝ) (x w : E4)
    (hf0 : 0 ≤ f (x 1)) :
    fluidVelCovCase1 f g u v δu3 δ 0 x w = -Real.sqrt (f (x 1)) * w 0 := by
  have hfam0 : axialFamilyAmbientBilin f g u v δ 0 x = wormholeBilin f g x := by
    ext a b
    rw [axialFamilyAmbientBilin_def, add_apply, add_apply, smul_apply, smul_apply,
      bumpParam_zero, zero_smul, add_zero]
  have hvec0 : fluidVelVecCase1 f δu3 δ 0 x = (Real.sqrt (f (x 1)))⁻¹ • e4Basis 0 := by
    rw [fluidVelVecCase1_def, bumpParam_zero, zero_smul, add_zero]
  have h0 : (e4Basis 0 : E4) 0 = 1 := by
    rw [e4Basis_apply]
    exact ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)
  have hne : ∀ {j : Fin 4}, (0 : Fin 4) ≠ j → (e4Basis 0 : E4) j = 0 := fun hj ↦ by
    rw [e4Basis_apply]
    exact ite_eq_right_iff.mpr (fun h ↦ absurd h hj)
  have hw0 : wormholeBilin f g x (e4Basis 0) w = -f (x 1) * w 0 := by
    rw [wormholeBilin_apply, h0, hne (by decide), hne (by decide), hne (by decide)]
    ring
  rw [fluidVelCovCase1_def, hfam0, hvec0, ContinuousLinearMap.map_smul, smul_apply, smul_eq_mul,
    hw0]
  by_cases hf : f (x 1) = 0
  · rw [hf, Real.sqrt_zero, inv_zero, zero_mul, neg_zero, zero_mul]
  · have hs : Real.sqrt (f (x 1)) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne hf0 (Ne.symm hf))
    calc (Real.sqrt (f (x 1)))⁻¹ * (-f (x 1) * w 0)
        = (Real.sqrt (f (x 1)))⁻¹ * (-(Real.sqrt (f (x 1)) ^ 2) * w 0) := by
          rw [Real.sq_sqrt hf0]
      _ = -Real.sqrt (f (x 1)) * w 0 := by field_simp [hs]

private lemma fluidVelCovCase1_e4Basis_zero (f g : ℝ → ℝ) (u v δu3 : E4 → ℝ) (δ : ℝ) (x : E4)
    (hf0 : 0 ≤ f (x 1)) (j : Fin 4) :
    fluidVelCovCase1 f g u v δu3 δ 0 x (e4Basis j) =
      if j = 0 then -Real.sqrt (f (x 1)) else 0 := by
  rw [fluidVelCovCase1_apply_zero f g u v δu3 δ x (e4Basis j) hf0, e4Basis_apply]
  fin_cases j <;> simp

private lemma hasDerivAt_fluidVelCovCase1_e4Basis (f g : ℝ → ℝ) (u v δu3 : E4 → ℝ) (δ : ℝ)
    (x : E4) (hf0 : 0 ≤ f (x 1)) (j : Fin 4) :
    HasDerivAt (fun ε ↦ fluidVelCovCase1 f g u v δu3 δ ε x (e4Basis j))
      (if j = 3 then (Real.sqrt (f (x 1)))⁻¹ * u x + δu3 x * ((x 1) ^ 2 * Real.sin (x 2) ^ 2)
       else 0) 0 := by
  have hfun : (fun ε ↦ fluidVelCovCase1 f g u v δu3 δ ε x (e4Basis j)) =
      fun ε ↦
        if j = 0 then -Real.sqrt (f (x 1)) + bumpParam δ ε ^ 2 * (δu3 x * u x)
        else if j = 1 then bumpParam δ ε ^ 2 * (δu3 x * v x)
        else if j = 2 then 0
        else bumpParam δ ε *
          ((Real.sqrt (f (x 1)))⁻¹ * u x + δu3 x * ((x 1) ^ 2 * Real.sin (x 2) ^ 2)) := by
    funext ε; exact fluidVelCovCase1_e4Basis f g u v δu3 δ ε x hf0 j
  rw [hfun]
  have hb2 : HasDerivAt (fun ε ↦ bumpParam δ ε ^ 2) 0 0 := by
    simpa [bumpParam_zero] using ((hasDerivAt_bumpParam_zero δ).fun_pow 2)
  rcases fin4_cases j with rfl | rfl | rfl | rfl
  · simpa using (hasDerivAt_const 0 (-Real.sqrt (f (x 1)))).fun_add
      (hb2.mul_const (δu3 x * u x))
  · simpa using hb2.mul_const (δu3 x * v x)
  · simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · simpa using (hasDerivAt_bumpParam_zero δ).mul_const
      ((Real.sqrt (f (x 1)))⁻¹ * u x + δu3 x * ((x 1) ^ 2 * Real.sin (x 2) ^ 2))

/-- At `ε = 0`, `fluidTensorFamilyCase1` reproduces the background `anisotropicFluidTensor`. -/
theorem fluidTensorFamilyCase1_zero (U : Opens E4) (f g ρ pr pt : ℝ → ℝ) (u v δu3 : E4 → ℝ)
    (δ : ℝ) (x : U) (hf0 : 0 ≤ f (x.1 1)) (hg0 : 0 ≤ g (x.1 1)) :
    fluidTensorFamilyCase1 U f g ρ pr pt u v δu3 δ 0 x =
      anisotropicFluidTensor U f g ρ pr pt x := by
  ext a b
  rw [fluidTensorFamilyCase1, anisotropicFluidTensor_apply, restrictOpenTangentSpaceBilinear_apply,
    e4TangentBilin_apply]
  have hbilin : fluidBilinFamilyCase1 f g ρ pr pt u v δu3 δ 0 x.1 =
      anisotropicFluidBilin f g ρ pr pt x.1 := by
    ext v' w'
    simp only [fluidBilinFamilyCase1, add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply,
      axialFamilyAmbientBilin_def, bumpParam_zero, zero_smul, add_zero, smul_eq_mul,
      fluidVelCovCase1_apply_zero f g u v δu3 δ x.1 _ hf0,
      fluidRadialCov_apply, wormholeBilin_apply, anisotropicFluidBilin_apply]
    have hsf : Real.sqrt (f (x.1 1)) ^ 2 = f (x.1 1) := Real.sq_sqrt hf0
    have hsg : Real.sqrt (g (x.1 1))⁻¹ ^ 2 = (g (x.1 1))⁻¹ :=
      Real.sq_sqrt (inv_nonneg.mpr hg0)
    rw [show (-Real.sqrt (f (x.1 1)) * v' 0) * (-Real.sqrt (f (x.1 1)) * w' 0) =
        Real.sqrt (f (x.1 1)) ^ 2 * (v' 0 * w' 0) by ring, hsf]
    rw [show Real.sqrt (g (x.1 1))⁻¹ * v' 1 * (Real.sqrt (g (x.1 1))⁻¹ * w' 1) =
        Real.sqrt (g (x.1 1))⁻¹ ^ 2 * (v' 1 * w' 1) by ring, hsg]
    ring
  rw [hbilin]

/-- At `ε = 0`, `fluidTensorFamilyCase2` reproduces the background `anisotropicFluidTensor`. -/
theorem fluidTensorFamilyCase2_zero (U : Opens E4) (f g ρ pr pt : ℝ → ℝ) (u v : E4 → ℝ)
    (δ : ℝ) (x : U) (hf0 : 0 ≤ f (x.1 1)) (hg0 : 0 ≤ g (x.1 1)) :
    fluidTensorFamilyCase2 U f g ρ pr pt u v δ 0 x =
      anisotropicFluidTensor U f g ρ pr pt x := by
  ext a b
  rw [fluidTensorFamilyCase2, anisotropicFluidTensor_apply, restrictOpenTangentSpaceBilinear_apply,
    e4TangentBilin_apply]
  have hbilin : fluidBilinFamilyCase2 f g ρ pr pt u v δ 0 x.1 =
      anisotropicFluidBilin f g ρ pr pt x.1 := by
    ext v' w'
    simp only [fluidBilinFamilyCase2, add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply,
      axialFamilyAmbientBilin_def, bumpParam_zero, zero_smul, add_zero, smul_eq_mul,
      fluidVelCovCase2_apply, fluidRadialCov_apply, wormholeBilin_apply,
      anisotropicFluidBilin_apply]
    have hsf : Real.sqrt (f (x.1 1)) ^ 2 = f (x.1 1) := Real.sq_sqrt hf0
    have hsg : Real.sqrt (g (x.1 1))⁻¹ ^ 2 = (g (x.1 1))⁻¹ :=
      Real.sq_sqrt (inv_nonneg.mpr hg0)
    rw [show (-Real.sqrt (f (x.1 1)) * v' 0) * (-Real.sqrt (f (x.1 1)) * w' 0) =
        Real.sqrt (f (x.1 1)) ^ 2 * (v' 0 * w' 0) by ring, hsf]
    rw [show Real.sqrt (g (x.1 1))⁻¹ * v' 1 * (Real.sqrt (g (x.1 1))⁻¹ * w' 1) =
        Real.sqrt (g (x.1 1))⁻¹ ^ 2 * (v' 1 * w' 1) by ring, hsg]
    ring
  rw [hbilin]

/-- Exact first-order stress-energy variation `δT_{jk}` in Case 1 (`u^μ` perturbed,
`main.tex:155–167`). -/
theorem hasDerivAt_fluidTensorFamilyCase1 (U : Opens E4) (f g ρ pr pt : ℝ → ℝ) (u v δu3 : E4 → ℝ)
    (δ : ℝ) (x : U) (hf_pos : 0 < f (x.1 1)) (j k : Fin 4) :
    let B := (trivializationAt E4 (TangentSpace I4 : U → Type _) x).basisAt e4Basis
      (mem_baseSet_trivializationAt E4 _ x)
    HasDerivAt (fun ε ↦ fluidTensorFamilyCase1 U f g ρ pr pt u v δu3 δ ε x (B j) (B k))
      (if (j = 0 ∧ k = 3) ∨ (j = 3 ∧ k = 0) then
        -(ρ (x.1 1)) * u x.1 -
          (ρ (x.1 1) + pt (x.1 1)) * Real.sqrt (f (x.1 1)) * (x.1 1) ^ 2 * Real.sin (x.1 2) ^ 2 *
            δu3 x.1
       else if (j = 1 ∧ k = 3) ∨ (j = 3 ∧ k = 1) then pt (x.1 1) * v x.1
       else 0) 0 := by
  intro B
  have hBj : tangentSpaceOpenEquiv (I := I4) x (B j) = e4Basis j :=
    tangentSpaceOpenEquiv_basisAt_e4Basis U x j
  have hBk : tangentSpaceOpenEquiv (I := I4) x (B k) = e4Basis k :=
    tangentSpaceOpenEquiv_basisAt_e4Basis U x k
  have hfun : (fun ε ↦ fluidTensorFamilyCase1 U f g ρ pr pt u v δu3 δ ε x (B j) (B k)) =
      fun ε ↦
        (ρ (x.1 1) + pt (x.1 1)) *
            (fluidVelCovCase1 f g u v δu3 δ ε x.1 (e4Basis j) *
              fluidVelCovCase1 f g u v δu3 δ ε x.1 (e4Basis k)) +
          pt (x.1 1) *
            (wormholeBilin f g x.1 (e4Basis j) (e4Basis k) +
              bumpParam δ ε * axialBilin u v x.1 (e4Basis j) (e4Basis k)) +
          (pr (x.1 1) - pt (x.1 1)) *
            (fluidRadialCov g x.1 (e4Basis j) * fluidRadialCov g x.1 (e4Basis k)) := by
    funext ε
    rw [fluidTensorFamilyCase1, restrictOpenTangentSpaceBilinear_apply, e4TangentBilin_apply,
      hBj, hBk, fluidBilinFamilyCase1]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, axialFamilyAmbientBilin_def, smul_eq_mul]
  rw [hfun]
  have hdu := (hasDerivAt_fluidVelCovCase1_e4Basis f g u v δu3 δ x.1 hf_pos.le j).mul
    (hasDerivAt_fluidVelCovCase1_e4Basis f g u v δu3 δ x.1 hf_pos.le k)
  rw [fluidVelCovCase1_e4Basis_zero f g u v δu3 δ x.1 hf_pos.le j,
    fluidVelCovCase1_e4Basis_zero f g u v δu3 δ x.1 hf_pos.le k] at hdu
  have hdg : HasDerivAt (fun ε ↦ wormholeBilin f g x.1 (e4Basis j) (e4Basis k) +
        bumpParam δ ε * axialBilin u v x.1 (e4Basis j) (e4Basis k))
      (axialBilin u v x.1 (e4Basis j) (e4Basis k)) 0 :=
    ((hasDerivAt_const 0 (wormholeBilin f g x.1 (e4Basis j) (e4Basis k))).fun_add
      ((hasDerivAt_bumpParam_zero δ).mul_const
        (axialBilin u v x.1 (e4Basis j) (e4Basis k)))).congr_deriv (by ring)
  have htot := ((hdu.const_mul (ρ (x.1 1) + pt (x.1 1))).fun_add
    (hdg.const_mul (pt (x.1 1)))).fun_add
    (hasDerivAt_const 0 ((pr (x.1 1) - pt (x.1 1)) *
      (fluidRadialCov g x.1 (e4Basis j) * fluidRadialCov g x.1 (e4Basis k))))
  refine htot.congr_deriv ?_
  have hs_ne : Real.sqrt (f (x.1 1)) ≠ 0 := (Real.sqrt_pos.mpr hf_pos).ne'
  simp only [axialBilin_apply, e4Basis_apply]
  rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases k with rfl | rfl | rfl | rfl
  all_goals try (simp; done)
  · suffices -((ρ (x.1 1) + pt (x.1 1)) * (Real.sqrt (f (x.1 1)) *
        ((Real.sqrt (f (x.1 1)))⁻¹ * u x.1 +
          δu3 x.1 * (x.1 1 ^ 2 * Real.sin (x.1 2) ^ 2)))) + pt (x.1 1) * u x.1 =
        -(ρ (x.1 1) * u x.1) - (ρ (x.1 1) + pt (x.1 1)) * Real.sqrt (f (x.1 1)) *
          x.1 1 ^ 2 * Real.sin (x.1 2) ^ 2 * δu3 x.1 by
      simpa using this
    field_simp [hs_ne]; ring
  · suffices -((ρ (x.1 1) + pt (x.1 1)) * (((Real.sqrt (f (x.1 1)))⁻¹ * u x.1 +
          δu3 x.1 * (x.1 1 ^ 2 * Real.sin (x.1 2) ^ 2)) *
          Real.sqrt (f (x.1 1)))) + pt (x.1 1) * u x.1 =
        -(ρ (x.1 1) * u x.1) - (ρ (x.1 1) + pt (x.1 1)) * Real.sqrt (f (x.1 1)) *
          x.1 1 ^ 2 * Real.sin (x.1 2) ^ 2 * δu3 x.1 by
      simpa using this
    field_simp [hs_ne]; ring

/-- Exact first-order stress-energy variation `δT_{jk}` in Case 2 (`u_μ` hypersurface orthogonal,
repairing `main.tex:157` LHS index to `(r, φ)`). -/
theorem hasDerivAt_fluidTensorFamilyCase2 (U : Opens E4) (f g ρ pr pt : ℝ → ℝ) (u v : E4 → ℝ)
    (δ : ℝ) (x : U) (j k : Fin 4) :
    let B := (trivializationAt E4 (TangentSpace I4 : U → Type _) x).basisAt e4Basis
      (mem_baseSet_trivializationAt E4 _ x)
    HasDerivAt (fun ε ↦ fluidTensorFamilyCase2 U f g ρ pr pt u v δ ε x (B j) (B k))
      (if (j = 0 ∧ k = 3) ∨ (j = 3 ∧ k = 0) then pt (x.1 1) * u x.1
       else if (j = 1 ∧ k = 3) ∨ (j = 3 ∧ k = 1) then pt (x.1 1) * v x.1
       else 0) 0 := by
  intro B
  have hBj : tangentSpaceOpenEquiv (I := I4) x (B j) = e4Basis j :=
    tangentSpaceOpenEquiv_basisAt_e4Basis U x j
  have hBk : tangentSpaceOpenEquiv (I := I4) x (B k) = e4Basis k :=
    tangentSpaceOpenEquiv_basisAt_e4Basis U x k
  have hfun : (fun ε ↦ fluidTensorFamilyCase2 U f g ρ pr pt u v δ ε x (B j) (B k)) =
      fun ε ↦
        (ρ (x.1 1) + pt (x.1 1)) *
            (fluidVelCovCase2 f x.1 (e4Basis j) * fluidVelCovCase2 f x.1 (e4Basis k)) +
          pt (x.1 1) *
            (wormholeBilin f g x.1 (e4Basis j) (e4Basis k) +
              bumpParam δ ε * axialBilin u v x.1 (e4Basis j) (e4Basis k)) +
          (pr (x.1 1) - pt (x.1 1)) *
            (fluidRadialCov g x.1 (e4Basis j) * fluidRadialCov g x.1 (e4Basis k)) := by
    funext ε
    rw [fluidTensorFamilyCase2, restrictOpenTangentSpaceBilinear_apply, e4TangentBilin_apply,
      hBj, hBk, fluidBilinFamilyCase2]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, axialFamilyAmbientBilin_def, smul_eq_mul]
  rw [hfun]
  have hdg : HasDerivAt (fun ε ↦ wormholeBilin f g x.1 (e4Basis j) (e4Basis k) +
        bumpParam δ ε * axialBilin u v x.1 (e4Basis j) (e4Basis k))
      (axialBilin u v x.1 (e4Basis j) (e4Basis k)) 0 :=
    ((hasDerivAt_const 0 (wormholeBilin f g x.1 (e4Basis j) (e4Basis k))).fun_add
      ((hasDerivAt_bumpParam_zero δ).mul_const
        (axialBilin u v x.1 (e4Basis j) (e4Basis k)))).congr_deriv (by ring)
  have htot := ((hasDerivAt_const 0
    ((ρ (x.1 1) + pt (x.1 1)) *
      (fluidVelCovCase2 f x.1 (e4Basis j) * fluidVelCovCase2 f x.1 (e4Basis k)))).fun_add
    (hdg.const_mul (pt (x.1 1)))).fun_add
    (hasDerivAt_const 0 ((pr (x.1 1) - pt (x.1 1)) *
      (fluidRadialCov g x.1 (e4Basis j) * fluidRadialCov g x.1 (e4Basis k))))
  refine htot.congr_deriv ?_
  simp only [axialBilin_apply, e4Basis_apply]
  rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp

/-- Substituting `δu^φ = fluidAxialVelCoeff l f ρ pt aFn` into the Case 1 `(0, 3)` stress-energy
variation produces `-ρ u - (f a / (4π)) S_l(θ)` (`main.tex:160–167`). -/
theorem fluidCase1_03_of_fluidAxialVelCoeff (l : ℕ) (f ρ pt : ℝ → ℝ) (u aFn : E4 → ℝ) (x : E4)
    (hf_pos : 0 < f (x 1)) (hr : x 1 ≠ 0) (hsum : ρ (x 1) + pt (x 1) ≠ 0) :
    -(ρ (x 1)) * u x -
        (ρ (x 1) + pt (x 1)) * Real.sqrt (f (x 1)) * (x 1) ^ 2 * Real.sin (x 2) ^ 2 *
          fluidAxialVelCoeff l f ρ pt aFn x =
      -(ρ (x 1)) * u x - f (x 1) * aFn x / (4 * Real.pi) * axialAngularFactor l (x 2) := by
  rw [fluidAxialVelCoeff_def, axialAngularFactor_def]
  have hsf : Real.sqrt (f (x 1)) ^ 2 = f (x 1) := Real.sq_sqrt hf_pos.le
  field_simp [hr, hsum, Real.pi_ne_zero]
  rw [hsf]
  ring

/-! ### 2. Static Axial Perturbations, `h₁ = 0`, and Master Equations (`main.tex:168–185`) -/

/-- Static (`ω = 0`) real axial harmonic mode `h(r) S_l(θ)`. -/
def staticAxialMode (l : ℕ) (h : ℝ → ℝ) (x : E4) : ℝ :=
  h (x 1) * axialAngularFactor l (x 2)

theorem staticAxialMode_def (l : ℕ) (h : ℝ → ℝ) (x : E4) :
    staticAxialMode l h x = h (x 1) * axialAngularFactor l (x 2) := by rfl

theorem staticAxialMode_eq_modePert_re (l : ℕ) (h : ℝ → ℝ) (x : E4) :
    staticAxialMode l h x = (modePert l 0 h x).re := by
  simp [staticAxialMode_def, modePert_def]

theorem modePert_zero_freq_im (l : ℕ) (h : ℝ → ℝ) (x : E4) :
    (modePert l 0 h x).im = 0 := by
  simp [modePert_def]

theorem contDiffAt_staticAxialMode {l : ℕ} {h : ℝ → ℝ} {x : E4} (hh : ContDiffAt ℝ ∞ h (x 1)) :
    ContDiffAt ℝ ∞ (staticAxialMode l h) x := by
  have hfn : staticAxialMode l h = fun z ↦ (modePert l 0 h z).re :=
    funext (staticAxialMode_eq_modePert_re l h)
  rw [hfn]
  exact Complex.reCLM.contDiff.contDiffAt.comp x (contDiffAt_modePert hh)

theorem staticAxialMode_phi_deriv_zero {l : ℕ} {h : ℝ → ℝ} {x : E4} (hh : ContDiffAt ℝ ∞ h (x 1)) :
    ∀ᶠ z in 𝓝 x, fderiv ℝ (staticAxialMode l h) z (e4Basis 3) = 0 := by
  have hfn : staticAxialMode l h = fun z ↦ (modePert l 0 h z).re :=
    funext (staticAxialMode_eq_modePert_re l h)
  rw [hfn]
  exact (modePert_phi_deriv_zero hh).1

/-- Exact `(1, 3)` (`rφ`) static identity on any background solving `G^θ_θ = 8π p_t`:
`δG_{rφ} - 8π p_t h_{rφ} = (1/2) S_l(θ) ((l - 1)(l + 2) / r²) h₁(r)` (`main.tex:168–171`). -/
theorem static_axial_13_reduction (U : Opens E4) (f g h0 h1 : ℝ → ℝ) (l : ℕ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g (x 1))
    (hh0 : ∀ x ∈ U, ContDiffAt ℝ ∞ h0 (x 1)) (hh1 : ∀ x ∈ U, ContDiffAt ℝ ∞ h1 (x 1))
    (hreg : IsRegularMetricDomain f g U) (x : U) (pt : ℝ)
    (hG22 :
      let B := (trivializationAt E4 (TangentSpace I4 : U → Type _) x).basisAt e4Basis
        (mem_baseSet_trivializationAt E4 _ x)
      B.repr (einsteinOp (wormholeMetric U f g hf hg hreg) x (B 2)) 2 = 8 * Real.pi * pt) :
    let R0 := metricScalarCurvature (wormholeMetric U f g hf hg hreg) x
    let r := (x : E4) 1
    let θ := (x : E4) 2
    axialDeltaR13 f g (staticAxialMode l h0) (staticAxialMode l h1) x.1 -
        2⁻¹ * R0 * staticAxialMode l h1 x.1 - 8 * Real.pi * (pt * staticAxialMode l h1 x.1) =
      2⁻¹ * axialAngularFactor l θ * (((l : ℝ) - 1) * ((l : ℝ) + 2) / r ^ 2) * h1 r := by
  intro R0 r θ
  have hr := (isRegularMetricDomain_iff f g U).mp hreg x.1 x.2
  have hmode := congrArg Complex.re (axialDeltaG13C_mode U f g h0 h1 l 0 hf hg hh0 hh1 hreg x)
  have hre : (axialDeltaG13C f g (modePert l 0 h0) (modePert l 0 h1) R0 x.1).re =
      axialDeltaR13 f g (staticAxialMode l h0) (staticAxialMode l h1) x.1 -
        2⁻¹ * R0 * staticAxialMode l h1 x.1 := by
    rw [axialDeltaG13C_def, axialDeltaR13C_def,
      show (2⁻¹ : ℂ) * (R0 : ℂ) = ((2⁻¹ * R0 : ℝ) : ℂ) by push_cast; rfl]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
      zero_mul, add_zero]
    have hfun0 : (fun z ↦ (modePert l 0 h0 z).re) = staticAxialMode l h0 :=
      funext fun z ↦ (staticAxialMode_eq_modePert_re l h0 z).symm
    have hfun1 : (fun z ↦ (modePert l 0 h1 z).re) = staticAxialMode l h1 :=
      funext fun z ↦ (staticAxialMode_eq_modePert_re l h1 z).symm
    rw [hfun0, hfun1, ← staticAxialMode_eq_modePert_re]
  rw [hre] at hmode
  have hrhs_eq :
      (Complex.exp (-(Complex.I * ((0 : ℝ) : ℂ) * ((x.1 0 : ℝ) : ℂ))) / 2) *
          (axialAngularFactor l θ : ℂ) *
          (-(((0 : ℝ) : ℂ) ^ 2 / (f r : ℂ)) * (h1 r : ℂ) +
            Complex.I * ((0 : ℝ) : ℂ) / (f r : ℂ) * ((r : ℂ) ^ 2 *
              ((deriv (fun s ↦ h0 s / s ^ 2) r : ℝ) : ℂ)) -
            (h1 r : ℂ) * ((deriv g r / r +
              g r / (r ^ 2 * f r) * (2 * f r + r * deriv f r) : ℝ) : ℂ) +
            (h1 r : ℂ) * (((l : ℂ) * ((l : ℂ) + 1)) / (r : ℂ) ^ 2 - (R0 : ℂ))) =
        ((2⁻¹ * axialAngularFactor l θ *
          (-(h1 r) * (deriv g r / r + g r / (r ^ 2 * f r) * (2 * f r + r * deriv f r)) +
            h1 r * ((l : ℝ) * ((l : ℝ) + 1) / r ^ 2 - R0)) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero]
    push_cast
    ring
  have hmode_real : axialDeltaR13 f g (staticAxialMode l h0) (staticAxialMode l h1) x.1 -
      2⁻¹ * R0 * staticAxialMode l h1 x.1 =
      2⁻¹ * axialAngularFactor l θ *
        (-(h1 r) * (deriv g r / r + g r / (r ^ 2 * f r) * (2 * f r + r * deriv f r)) +
          h1 r * ((l : ℝ) * ((l : ℝ) + 1) / r ^ 2 - R0)) :=
    hmode.trans ((congrArg Complex.re hrhs_eq).trans (Complex.ofReal_re _))
  dsimp only [r, θ] at hmode_real ⊢
  dsimp only at hG22
  rw [hmode_real, staticAxialMode_def]
  have hR0 : R0 = -g (x.1 1) * deriv (deriv f) (x.1 1) / f (x.1 1) +
      g (x.1 1) * deriv f (x.1 1) ^ 2 / (2 * f (x.1 1) ^ 2) -
      deriv g (x.1 1) * deriv f (x.1 1) / (2 * f (x.1 1)) -
      2 * g (x.1 1) * deriv f (x.1 1) / (x.1 1 * f (x.1 1)) -
      2 * deriv g (x.1 1) / x.1 1 + 2 * (1 - g (x.1 1)) / x.1 1 ^ 2 :=
    scalarCurvature_wormholeMetric U f g hf hg hreg x
  rw [einsteinOp_thetatheta U f g hf hg hreg x] at hG22
  have hpt : 8 * Real.pi * pt = g (x.1 1) * deriv (deriv f) (x.1 1) / (2 * f (x.1 1)) +
      deriv g (x.1 1) * deriv f (x.1 1) / (4 * f (x.1 1)) -
      g (x.1 1) * deriv f (x.1 1) ^ 2 / (4 * f (x.1 1) ^ 2) +
      (deriv g (x.1 1) + g (x.1 1) * deriv f (x.1 1) / f (x.1 1)) / (2 * x.1 1) := hG22.symm
  rw [hR0, show 8 * Real.pi * (pt * (h1 (x.1 1) * axialAngularFactor l (x.1 2))) =
    (8 * Real.pi * pt) * (h1 (x.1 1) * axialAngularFactor l (x.1 2)) by ring, hpt]
  field_simp [hr.1, hr.2.2.1, hr.2.2.2]
  ring

/-- Static gauge deduction (`\label{staticity}`, `main.tex:168–171`): if the linearized `(1, 3)`
Einstein-fluid equation `δG_{rφ} = 8π δT_{rφ}` holds at `x` with `G^θ_θ = 8π p_t`, `2 ≤ l`, and
`S_l(θ) ≠ 0`, then `h₁(r) = 0`. (Applies verbatim to both Case 1 and Case 2.) -/
theorem static_h1_eq_zero_of_linearized_einstein_13 (U : Opens E4) (f g ρ pr pt h0 h1 : ℝ → ℝ)
    (δu3 : E4 → ℝ) (l : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g (x 1))
    (hh0 : ∀ x ∈ U, ContDiffAt ℝ ∞ h0 (x 1)) (hh1 : ∀ x ∈ U, ContDiffAt ℝ ∞ h1 (x 1))
    (hreg : IsRegularMetricDomain f g U)
    (hnd : ∀ x ∈ U, ∀ η, |η| ≤ δ / 2 →
      -(f (x 1) * (x 1) ^ 4 * Real.sin (x 2) ^ 2 / g (x 1)) +
        η ^ 2 * (x 1) ^ 2 * (f (x 1) * staticAxialMode l h1 x ^ 2 -
          staticAxialMode l h0 x ^ 2 / g (x 1)) ≠ 0)
    (x : U) (hf_pos : 0 < f (x.1 1)) (hl : 2 ≤ l) (hS : axialAngularFactor l (x.1 2) ≠ 0)
    (hG22 :
      let B := (trivializationAt E4 (TangentSpace I4 : U → Type _) x).basisAt e4Basis
        (mem_baseSet_trivializationAt E4 _ x)
      B.repr (einsteinOp (wormholeMetric U f g hf hg hreg) x (B 2)) 2 = 8 * Real.pi * pt (x.1 1))
    (heq :
      let fam := axialMetricFamily U f g (staticAxialMode l h0) (staticAxialMode l h1) δ hδ hf hg
        (fun z hz ↦ contDiffAt_staticAxialMode (hh0 z hz))
        (fun z hz ↦ contDiffAt_staticAxialMode (hh1 z hz)) hreg hnd
      let B := (trivializationAt E4 (TangentSpace I4 : U → Type _) x).basisAt e4Basis
        (mem_baseSet_trivializationAt E4 _ x)
      HasDerivAt (fun ε ↦ einsteinTensor (fam.metric ε) x (B 1) (B 3) -
        8 * Real.pi * fluidTensorFamilyCase1 U f g ρ pr pt
          (staticAxialMode l h0) (staticAxialMode l h1) δu3 δ ε x (B 1) (B 3)) 0 0) :
    h1 (x.1 1) = 0 := by
  have hr := (isRegularMetricDomain_iff f g U).mp hreg x.1 x.2
  have hG := hasDerivAt_einsteinTensor_axial U f g (staticAxialMode l h0) (staticAxialMode l h1)
    δ hδ hf hg (fun z hz ↦ contDiffAt_staticAxialMode (hh0 z hz))
    (fun z hz ↦ contDiffAt_staticAxialMode (hh1 z hz)) hreg hnd x
    (staticAxialMode_phi_deriv_zero (hh0 x.1 x.2))
    (staticAxialMode_phi_deriv_zero (hh1 x.1 x.2)) 1 3
  simp only [Fin.isValue, Fin.reduceEq, false_and, or_self, ↓reduceIte,
    and_self, true_or] at hG
  have hT := hasDerivAt_fluidTensorFamilyCase1 U f g ρ pr pt
    (staticAxialMode l h0) (staticAxialMode l h1) δu3 δ x hf_pos 1 3
  simp only [Fin.isValue, Fin.reduceEq, false_and, or_self, ↓reduceIte,
    and_self, true_or] at hT
  have hdiff := hG.sub (hT.const_mul (8 * Real.pi))
  have h0_eq : axialDeltaR13 f g (staticAxialMode l h0) (staticAxialMode l h1) x.1 -
      2⁻¹ * metricScalarCurvature (wormholeMetric U f g hf hg hreg) x * staticAxialMode l h1 x.1 -
      8 * Real.pi * (pt (x.1 1) * staticAxialMode l h1 x.1) = 0 :=
    hdiff.unique heq
  have hred := static_axial_13_reduction U f g h0 h1 l hf hg hh0 hh1 hreg x (pt (x.1 1)) hG22
  dsimp only at hred
  rw [h0_eq] at hred
  have hl1 : ((l : ℝ) - 1) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show l ≠ 1 by omega))
  have hl2 : ((l : ℝ) + 2) ≠ 0 := by positivity
  have hmul : (2⁻¹ * axialAngularFactor l (x.1 2) * (((l : ℝ) - 1) * ((l : ℝ) + 2) / x.1 1 ^ 2)) *
      h1 (x.1 1) = 0 := hred.symm
  have hcoeff : 2⁻¹ * axialAngularFactor l (x.1 2) * (((l : ℝ) - 1) * ((l : ℝ) + 2) / x.1 1 ^ 2) ≠
      0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hS)
      (div_ne_zero (mul_ne_zero hl1 hl2) (pow_ne_zero 2 hr.1))
  exact (mul_eq_zero.mp hmul).resolve_left hcoeff

/-- Exact `(0, 3)` (`tφ`) static reduction for both Case 1 (`u^μ`) and Case 2 (`u_μ`) on any
background solving the Einstein equations `G^t_t = -8π ρ`, `G^r_r = 8π p_r`, `G^θ_θ = 8π p_t`. -/
theorem static_axial_03_reduction (U : Opens E4) (f g ρ pr pt h0 : ℝ → ℝ) (l : ℕ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g (x 1))
    (hh0 : ∀ x ∈ U, ContDiffAt ℝ ∞ h0 (x 1)) (hreg : IsRegularMetricDomain f g U) (x : U)
    (hG00 :
      let B := (trivializationAt E4 (TangentSpace I4 : U → Type _) x).basisAt e4Basis
        (mem_baseSet_trivializationAt E4 _ x)
      B.repr (einsteinOp (wormholeMetric U f g hf hg hreg) x (B 0)) 0 = -(8 * Real.pi * ρ (x.1 1)))
    (hG11 :
      let B := (trivializationAt E4 (TangentSpace I4 : U → Type _) x).basisAt e4Basis
        (mem_baseSet_trivializationAt E4 _ x)
      B.repr (einsteinOp (wormholeMetric U f g hf hg hreg) x (B 1)) 1 = 8 * Real.pi * pr (x.1 1))
    (hG22 :
      let B := (trivializationAt E4 (TangentSpace I4 : U → Type _) x).basisAt e4Basis
        (mem_baseSet_trivializationAt E4 _ x)
      B.repr (einsteinOp (wormholeMetric U f g hf hg hreg) x (B 2)) 2 = 8 * Real.pi * pt (x.1 1)) :
    let R0 := metricScalarCurvature (wormholeMetric U f g hf hg hreg) x
    let r := (x : E4) 1
    let θ := (x : E4) 2
    (axialDeltaR03 f g (staticAxialMode l h0) (fun _ ↦ 0) x.1 -
        2⁻¹ * R0 * staticAxialMode l h0 x.1 - 8 * Real.pi * (-(ρ r) * staticAxialMode l h0 x.1) =
      -(axialAngularFactor l θ / 2) *
        masterFluidLHS1 g ρ pr pt l h0 (deriv h0) (deriv (deriv h0)) r) ∧
      (axialDeltaR03 f g (staticAxialMode l h0) (fun _ ↦ 0) x.1 -
          2⁻¹ * R0 * staticAxialMode l h0 x.1 - 8 * Real.pi * (pt r * staticAxialMode l h0 x.1) =
        -(axialAngularFactor l θ / 2) *
          masterFluidLHS2 g ρ pr l h0 (deriv h0) (deriv (deriv h0)) r) := by
  intro R0 r θ
  have hr := (isRegularMetricDomain_iff f g U).mp hreg x.1 x.2
  have hmode := congrArg Complex.re
    (axialDeltaG03C_mode U f g h0 (fun _ ↦ 0) l 0 hf hg hh0 (fun _ _ ↦ contDiffAt_const) hreg x)
  have hre : (axialDeltaG03C f g (modePert l 0 h0) (modePert l 0 (fun _ ↦ 0)) R0 x.1).re =
      axialDeltaR03 f g (staticAxialMode l h0) (fun _ ↦ 0) x.1 -
        2⁻¹ * R0 * staticAxialMode l h0 x.1 := by
    rw [axialDeltaG03C_def, axialDeltaR03C_def,
      show (2⁻¹ : ℂ) * (R0 : ℂ) = ((2⁻¹ * R0 : ℝ) : ℂ) by push_cast; rfl]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
      zero_mul, add_zero]
    have hfun0 : (fun z ↦ (modePert l 0 h0 z).re) = staticAxialMode l h0 :=
      funext fun z ↦ (staticAxialMode_eq_modePert_re l h0 z).symm
    have hfun1 : (fun z ↦ (modePert l 0 (fun _ ↦ 0) z).re) = fun _ ↦ 0 := by
      funext z; simp [modePert_def]
    rw [hfun0, hfun1, ← staticAxialMode_eq_modePert_re]
  rw [hre] at hmode
  have hd0 : deriv (fun _ : ℝ ↦ (0 : ℝ)) r = 0 := by simp
  have hrhs_eq :
      Complex.exp (-(Complex.I * ((0 : ℝ) : ℂ) * ((x.1 0 : ℝ) : ℂ))) /
          (4 * (r : ℂ) ^ 2 * (f r : ℂ) ^ 2) * (axialAngularFactor l θ : ℂ) *
          (2 * ((l : ℂ) - 1) * ((l : ℂ) + 2) * (f r : ℂ) ^ 2 * (h0 r : ℂ) +
            (g r : ℂ) * (4 * (f r : ℂ) ^ 2 * (h0 r : ℂ) -
              4 * Complex.I * (r : ℂ) * ((0 : ℝ) : ℂ) * (f r : ℂ) ^ 2 * ((0 : ℝ) : ℂ) +
              Complex.I * (r : ℂ) ^ 2 * ((0 : ℝ) : ℂ) * (f r : ℂ) *
                ((deriv f r : ℝ) : ℂ) * ((0 : ℝ) : ℂ) -
              (r : ℂ) ^ 2 * (h0 r : ℂ) * ((deriv f r : ℝ) : ℂ) ^ 2 +
              (r : ℂ) ^ 2 * (f r : ℂ) * ((deriv f r : ℝ) : ℂ) * ((deriv h0 r : ℝ) : ℂ) -
              2 * Complex.I * ((0 : ℝ) : ℂ) * (r : ℂ) ^ 2 * (f r : ℂ) ^ 2 *
                ((deriv (fun _ : ℝ ↦ (0 : ℝ)) r : ℝ) : ℂ) +
              2 * (r : ℂ) ^ 2 * (f r : ℂ) * ((deriv (deriv f) r : ℝ) : ℂ) * (h0 r : ℂ) -
              2 * (r : ℂ) ^ 2 * (f r : ℂ) ^ 2 * ((deriv (deriv h0) r : ℝ) : ℂ)) +
            ((deriv g r : ℝ) : ℂ) * (4 * (r : ℂ) * (f r : ℂ) ^ 2 * (h0 r : ℂ) -
              Complex.I * (r : ℂ) ^ 2 * ((0 : ℝ) : ℂ) * (f r : ℂ) ^ 2 * ((0 : ℝ) : ℂ) +
              (r : ℂ) ^ 2 * (f r : ℂ) * ((deriv f r : ℝ) : ℂ) * (h0 r : ℂ) -
              (r : ℂ) ^ 2 * (f r : ℂ) ^ 2 * ((deriv h0 r : ℝ) : ℂ))) =
        ((1 / (4 * r ^ 2 * f r ^ 2) * axialAngularFactor l θ *
          (2 * ((l : ℝ) - 1) * ((l : ℝ) + 2) * f r ^ 2 * h0 r +
            g r * (4 * f r ^ 2 * h0 r - r ^ 2 * h0 r * deriv f r ^ 2 +
              r ^ 2 * f r * deriv f r * deriv h0 r +
              2 * r ^ 2 * f r * deriv (deriv f) r * h0 r -
              2 * r ^ 2 * f r ^ 2 * deriv (deriv h0) r) +
            deriv g r * (4 * r * f r ^ 2 * h0 r + r ^ 2 * f r * deriv f r * h0 r -
              r ^ 2 * f r ^ 2 * deriv h0 r)) : ℝ) : ℂ) := by
    rw [hd0]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero]
    push_cast
    ring
  have hmode_simp : axialDeltaR03 f g (staticAxialMode l h0) (fun _ ↦ 0) x.1 -
      2⁻¹ * R0 * staticAxialMode l h0 x.1 =
      1 / (4 * r ^ 2 * f r ^ 2) * axialAngularFactor l θ *
        (2 * ((l : ℝ) - 1) * ((l : ℝ) + 2) * f r ^ 2 * h0 r +
          g r * (4 * f r ^ 2 * h0 r - r ^ 2 * h0 r * deriv f r ^ 2 +
            r ^ 2 * f r * deriv f r * deriv h0 r + 2 * r ^ 2 * f r * deriv (deriv f) r * h0 r -
            2 * r ^ 2 * f r ^ 2 * deriv (deriv h0) r) +
          deriv g r * (4 * r * f r ^ 2 * h0 r + r ^ 2 * f r * deriv f r * h0 r -
            r ^ 2 * f r ^ 2 * deriv h0 r)) :=
    hmode.trans ((congrArg Complex.re hrhs_eq).trans (Complex.ofReal_re _))
  dsimp only at hG00 hG11 hG22
  rw [einsteinOp_tt U f g hf hg hreg x] at hG00
  rw [einsteinOp_rr U f g hf hg hreg x] at hG11
  rw [einsteinOp_thetatheta U f g hf hg hreg x] at hG22
  have hρ : 8 * Real.pi * ρ r = -((g r - 1) / r ^ 2 + deriv g r / r) := by linarith
  have hpr : 8 * Real.pi * pr r = (g r - 1) / r ^ 2 + g r * deriv f r / (r * f r) := hG11.symm
  have hpt : 8 * Real.pi * pt r = g r * deriv (deriv f) r / (2 * f r) +
      deriv g r * deriv f r / (4 * f r) - g r * deriv f r ^ 2 / (4 * f r ^ 2) +
      (deriv g r + g r * deriv f r / f r) / (2 * r) := hG22.symm
  have hM1 : masterFluidLHS1 g ρ pr pt l h0 (deriv h0) (deriv (deriv h0)) r =
      g r * deriv (deriv h0) r -
        2⁻¹ * r * (8 * Real.pi * ρ r + 8 * Real.pi * pr r) * deriv h0 r -
        h0 r * ((((l : ℝ) + 2) * ((l : ℝ) - 1)) / r ^ 2 +
          (8 * Real.pi * ρ r - 8 * Real.pi * pr r + 2 * (8 * Real.pi * pt r)) +
          2 * g r / r ^ 2) := by
    rw [masterFluidLHS1_def]; ring
  have hM2 : masterFluidLHS2 g ρ pr l h0 (deriv h0) (deriv (deriv h0)) r =
      g r * deriv (deriv h0) r -
        2⁻¹ * r * (8 * Real.pi * ρ r + 8 * Real.pi * pr r) * deriv h0 r -
        h0 r * ((((l : ℝ) + 2) * ((l : ℝ) - 1)) / r ^ 2 -
          (8 * Real.pi * ρ r + 8 * Real.pi * pr r) + 2 * g r / r ^ 2) := by
    rw [masterFluidLHS2_def]; ring
  rw [hρ, hpr, hpt] at hM1
  rw [hρ, hpr] at hM2
  rw [hmode_simp, hM1, hM2, staticAxialMode_def]
  have hρ_term : 8 * Real.pi * (-(ρ r) * (h0 r * axialAngularFactor l θ)) =
      -(8 * Real.pi * ρ r) * (h0 r * axialAngularFactor l θ) := by ring
  have hpt_term : 8 * Real.pi * (pt r * (h0 r * axialAngularFactor l θ)) =
      (8 * Real.pi * pt r) * (h0 r * axialAngularFactor l θ) := by ring
  rw [hρ_term, hρ, hpt_term, hpt]
  dsimp only [r, θ] at hr ⊢
  constructor <;> (field_simp [hr.1, hr.2.2.1, hr.2.2.2]; ring)

/-- Static Case 1 master equation (`\label{master-Love}`, `main.tex:173–176`): if Einstein's
background equations hold at `x` with `axialAngularFactor l (x.1 2) ≠ 0`, and the linearized
`(0, 3)` Einstein-fluid equation holds with zero fluid velocity perturbation `δu3 = 0`, then
`masterFluidLHS1 = 0`. -/
theorem masterFluidLHS1_eq_zero_of_linearized_einstein_03 (U : Opens E4)
    (f g ρ pr pt h0 : ℝ → ℝ) (l : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g (x 1))
    (hh0 : ∀ x ∈ U, ContDiffAt ℝ ∞ h0 (x 1)) (hreg : IsRegularMetricDomain f g U)
    (hnd : ∀ x ∈ U, ∀ η, |η| ≤ δ / 2 →
      -(f (x 1) * (x 1) ^ 4 * Real.sin (x 2) ^ 2 / g (x 1)) +
        η ^ 2 * (x 1) ^ 2 * (-(staticAxialMode l h0 x ^ 2 / g (x 1))) ≠ 0)
    (x : U) (hf_pos : 0 < f (x.1 1)) (hS : axialAngularFactor l (x.1 2) ≠ 0)
    (hG00 :
      let B := (trivializationAt E4 (TangentSpace I4 : U → Type _) x).basisAt e4Basis
        (mem_baseSet_trivializationAt E4 _ x)
      B.repr (einsteinOp (wormholeMetric U f g hf hg hreg) x (B 0)) 0 = -(8 * Real.pi * ρ (x.1 1)))
    (hG11 :
      let B := (trivializationAt E4 (TangentSpace I4 : U → Type _) x).basisAt e4Basis
        (mem_baseSet_trivializationAt E4 _ x)
      B.repr (einsteinOp (wormholeMetric U f g hf hg hreg) x (B 1)) 1 = 8 * Real.pi * pr (x.1 1))
    (hG22 :
      let B := (trivializationAt E4 (TangentSpace I4 : U → Type _) x).basisAt e4Basis
        (mem_baseSet_trivializationAt E4 _ x)
      B.repr (einsteinOp (wormholeMetric U f g hf hg hreg) x (B 2)) 2 = 8 * Real.pi * pt (x.1 1))
    (heq :
      let hnd' : ∀ z ∈ U, ∀ η, |η| ≤ δ / 2 →
          -(f (z 1) * (z 1) ^ 4 * Real.sin (z 2) ^ 2 / g (z 1)) +
            η ^ 2 * (z 1) ^ 2 * (f (z 1) * (0 : ℝ) ^ 2 -
              staticAxialMode l h0 z ^ 2 / g (z 1)) ≠ 0 := by
        simpa using hnd
      let fam := axialMetricFamily U f g (staticAxialMode l h0) (fun _ ↦ 0) δ hδ hf hg
        (fun z hz ↦ contDiffAt_staticAxialMode (hh0 z hz)) (fun _ _ ↦ contDiffAt_const) hreg hnd'
      let B := (trivializationAt E4 (TangentSpace I4 : U → Type _) x).basisAt e4Basis
        (mem_baseSet_trivializationAt E4 _ x)
      HasDerivAt (fun ε ↦ einsteinTensor (fam.metric ε) x (B 0) (B 3) -
        8 * Real.pi * fluidTensorFamilyCase1 U f g ρ pr pt
          (staticAxialMode l h0) (fun _ ↦ 0) (fun _ ↦ 0) δ ε x (B 0) (B 3)) 0 0) :
    masterFluidLHS1 g ρ pr pt l h0 (deriv h0) (deriv (deriv h0)) (x.1 1) = 0 := by
  have hnd' : ∀ z ∈ U, ∀ η, |η| ≤ δ / 2 →
      -(f (z 1) * (z 1) ^ 4 * Real.sin (z 2) ^ 2 / g (z 1)) +
        η ^ 2 * (z 1) ^ 2 * (f (z 1) * (0 : ℝ) ^ 2 -
          staticAxialMode l h0 z ^ 2 / g (z 1)) ≠ 0 := by
    simpa using hnd
  have hG := hasDerivAt_einsteinTensor_axial U f g (staticAxialMode l h0) (fun _ ↦ 0)
    δ hδ hf hg (fun z hz ↦ contDiffAt_staticAxialMode (hh0 z hz))
    (fun _ _ ↦ contDiffAt_const) hreg hnd' x
    (staticAxialMode_phi_deriv_zero (hh0 x.1 x.2)) (Eventually.of_forall fun _ ↦ by simp) 0 3
  simp only [Fin.isValue, and_self, true_or, ↓reduceIte] at hG
  have hT := hasDerivAt_fluidTensorFamilyCase1 U f g ρ pr pt
    (staticAxialMode l h0) (fun _ ↦ 0) (fun _ ↦ 0) δ x hf_pos 0 3
  simp only [Fin.isValue, and_self, true_or, ↓reduceIte, mul_zero, sub_zero] at hT
  have h0_eq : axialDeltaR03 f g (staticAxialMode l h0) (fun _ ↦ 0) x.1 -
      2⁻¹ * metricScalarCurvature (wormholeMetric U f g hf hg hreg) x * staticAxialMode l h0 x.1 -
      8 * Real.pi * (-(ρ (x.1 1)) * staticAxialMode l h0 x.1) = 0 :=
    (hG.sub (hT.const_mul (8 * Real.pi))).unique heq
  have hred := (static_axial_03_reduction U f g ρ pr pt h0 l hf hg hh0 hreg x hG00 hG11 hG22).1
  dsimp only at hred
  rw [h0_eq] at hred
  have hcoeff : -(axialAngularFactor l (x.1 2) / 2) ≠ 0 := by simp [hS]
  exact (mul_eq_zero.mp hred.symm).resolve_left hcoeff

/-- Static Case 2 master equation (`\label{master-Love-2}`, `main.tex:179–182`): if Einstein's
background equations hold at `x` with `axialAngularFactor l (x.1 2) ≠ 0`, and the linearized
`(0, 3)` Einstein-fluid equation holds for `fluidTensorFamilyCase2`, then `masterFluidLHS2 = 0`.
-/
theorem masterFluidLHS2_eq_zero_of_linearized_einstein_03 (U : Opens E4)
    (f g ρ pr pt h0 : ℝ → ℝ) (l : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g (x 1))
    (hh0 : ∀ x ∈ U, ContDiffAt ℝ ∞ h0 (x 1)) (hreg : IsRegularMetricDomain f g U)
    (hnd : ∀ x ∈ U, ∀ η, |η| ≤ δ / 2 →
      -(f (x 1) * (x 1) ^ 4 * Real.sin (x 2) ^ 2 / g (x 1)) +
        η ^ 2 * (x 1) ^ 2 * (-(staticAxialMode l h0 x ^ 2 / g (x 1))) ≠ 0)
    (x : U) (hS : axialAngularFactor l (x.1 2) ≠ 0)
    (hG00 :
      let B := (trivializationAt E4 (TangentSpace I4 : U → Type _) x).basisAt e4Basis
        (mem_baseSet_trivializationAt E4 _ x)
      B.repr (einsteinOp (wormholeMetric U f g hf hg hreg) x (B 0)) 0 = -(8 * Real.pi * ρ (x.1 1)))
    (hG11 :
      let B := (trivializationAt E4 (TangentSpace I4 : U → Type _) x).basisAt e4Basis
        (mem_baseSet_trivializationAt E4 _ x)
      B.repr (einsteinOp (wormholeMetric U f g hf hg hreg) x (B 1)) 1 = 8 * Real.pi * pr (x.1 1))
    (hG22 :
      let B := (trivializationAt E4 (TangentSpace I4 : U → Type _) x).basisAt e4Basis
        (mem_baseSet_trivializationAt E4 _ x)
      B.repr (einsteinOp (wormholeMetric U f g hf hg hreg) x (B 2)) 2 = 8 * Real.pi * pt (x.1 1))
    (heq :
      let hnd' : ∀ z ∈ U, ∀ η, |η| ≤ δ / 2 →
          -(f (z 1) * (z 1) ^ 4 * Real.sin (z 2) ^ 2 / g (z 1)) +
            η ^ 2 * (z 1) ^ 2 * (f (z 1) * (0 : ℝ) ^ 2 -
              staticAxialMode l h0 z ^ 2 / g (z 1)) ≠ 0 := by
        simpa using hnd
      let fam := axialMetricFamily U f g (staticAxialMode l h0) (fun _ ↦ 0) δ hδ hf hg
        (fun z hz ↦ contDiffAt_staticAxialMode (hh0 z hz)) (fun _ _ ↦ contDiffAt_const) hreg hnd'
      let B := (trivializationAt E4 (TangentSpace I4 : U → Type _) x).basisAt e4Basis
        (mem_baseSet_trivializationAt E4 _ x)
      HasDerivAt (fun ε ↦ einsteinTensor (fam.metric ε) x (B 0) (B 3) -
        8 * Real.pi * fluidTensorFamilyCase2 U f g ρ pr pt
          (staticAxialMode l h0) (fun _ ↦ 0) δ ε x (B 0) (B 3)) 0 0) :
    masterFluidLHS2 g ρ pr l h0 (deriv h0) (deriv (deriv h0)) (x.1 1) = 0 := by
  have hnd' : ∀ z ∈ U, ∀ η, |η| ≤ δ / 2 →
      -(f (z 1) * (z 1) ^ 4 * Real.sin (z 2) ^ 2 / g (z 1)) +
        η ^ 2 * (z 1) ^ 2 * (f (z 1) * (0 : ℝ) ^ 2 -
          staticAxialMode l h0 z ^ 2 / g (z 1)) ≠ 0 := by
    simpa using hnd
  have hG := hasDerivAt_einsteinTensor_axial U f g (staticAxialMode l h0) (fun _ ↦ 0)
    δ hδ hf hg (fun z hz ↦ contDiffAt_staticAxialMode (hh0 z hz))
    (fun _ _ ↦ contDiffAt_const) hreg hnd' x
    (staticAxialMode_phi_deriv_zero (hh0 x.1 x.2)) (Eventually.of_forall fun _ ↦ by simp) 0 3
  simp only [Fin.isValue, and_self, true_or, ↓reduceIte] at hG
  have hT := hasDerivAt_fluidTensorFamilyCase2 U f g ρ pr pt
    (staticAxialMode l h0) (fun _ ↦ 0) δ x 0 3
  simp only [Fin.isValue, and_self, true_or, ↓reduceIte] at hT
  have h0_eq : axialDeltaR03 f g (staticAxialMode l h0) (fun _ ↦ 0) x.1 -
      2⁻¹ * metricScalarCurvature (wormholeMetric U f g hf hg hreg) x * staticAxialMode l h0 x.1 -
      8 * Real.pi * (pt (x.1 1) * staticAxialMode l h0 x.1) = 0 :=
    (hG.sub (hT.const_mul (8 * Real.pi))).unique heq
  have hred := (static_axial_03_reduction U f g ρ pr pt h0 l hf hg hh0 hreg x hG00 hG11 hG22).2
  dsimp only at hred
  rw [h0_eq] at hred
  have hcoeff : -(axialAngularFactor l (x.1 2) / 2) ≠ 0 := by simp [hS]
  exact (mul_eq_zero.mp hred.symm).resolve_left hcoeff

/-- Difference between the two master equation operators (`\label{sec-3}`, `main.tex:183`):
`masterFluidLHS1 - masterFluidLHS2 = -16π h₀ (ρ + p_t)`. Thus the two master equations agree
only in vacuum (`ρ = p_t = 0`) or stiff/dust-like regimes with `ρ + p_t = 0`. -/
theorem masterFluidLHS1_sub_masterFluidLHS2 (g ρ pr pt : ℝ → ℝ) (l : ℕ)
    (h0 h0' h0'' : ℝ → ℝ) (r : ℝ) :
    masterFluidLHS1 g ρ pr pt l h0 h0' h0'' r - masterFluidLHS2 g ρ pr l h0 h0' h0'' r =
      -16 * Real.pi * h0 r * (ρ r + pt r) := by
  rw [masterFluidLHS1_def, masterFluidLHS2_def]
  ring

/-! ### 3. End-to-End Bridge from `dadhichMetric` to `O(p)` & Exact Love (`Sec. 4`, App. A) -/

/-- The `l = 2` perturbative differential operator `diffOpO M 2` equals the Appendix A near-throat
operator `diffOpONear M`. -/
theorem diffOpO_two_eq_diffOpONear (M : ℝ) (h : ℝ → ℝ) (r : ℝ) :
    diffOpO M 2 h r = diffOpONear M h r := by
  rw [diffOpO_def, diffOpONear_def]
  norm_num

/-- End-to-end bridge on `dadhichMetric M p hM hp`:
1. At any regular point `x` in a sub-open `V ≤ dadhichExterior M` with `S_l(θ) ≠ 0`, linearized
   Case 1 (`δu3 = 0`) and Case 2 `(0, 3)` Einstein-fluid equations force `masterFluidLHS1 = 0` and
   `masterFluidLHS2 = 0` directly from `einsteinOp_dadhichMetric`.
2. When `h₀(p) = h00Mode A M + p * h01` vanishes in `masterFluidLHS1` (resp. `masterFluidLHS2`) to
   first order at `p = 0`, `h01` satisfies the exact unapproximated `l = 2` ODE
   `diffOpONear M h01 r = sourceS M (h00Mode A M) (deriv (h00Mode A M)) r` (resp. `sourceSTilde`),
   whose unique throat-regular Love coefficients satisfy `1 < exactLove1` and `1/2 < exactLove2`. -/
theorem dadhich_static_master_and_love_bridge (M p : ℝ) (hM : 0 < M) (hp : 0 ≤ p)
    (V : Opens E4) (hV : V ≤ dadhichExterior M) (l : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (h0 : ℝ → ℝ) (hh0 : ∀ z ∈ V, ContDiffAt ℝ ∞ h0 (z 1))
    (hnd : ∀ z ∈ V, ∀ η, |η| ≤ δ / 2 →
      -(dadhichF M p (z 1) * (z 1) ^ 4 * Real.sin (z 2) ^ 2 / dadhichG M (z 1)) +
        η ^ 2 * (z 1) ^ 2 * (-(staticAxialMode l h0 z ^ 2 / dadhichG M (z 1))) ≠ 0)
    (x : V) (hS : axialAngularFactor l (x.1 2) ≠ 0) :
    let hfV : ∀ z ∈ V, ContDiffAt ℝ ∞ (dadhichF M p) (z 1) :=
      fun z hz ↦ contDiffAt_dadhichF hM ((mem_dadhichExterior_iff.mp (hV hz)).1)
    let hgV : ∀ z ∈ V, ContDiffAt ℝ ∞ (dadhichG M) (z 1) :=
      fun z hz ↦ contDiffAt_dadhichG hM ((mem_dadhichExterior_iff.mp (hV hz)).1)
    let hregV : IsRegularMetricDomain (dadhichF M p) (dadhichG M) V := by
      rw [isRegularMetricDomain_iff]
      intro z hz
      exact (isRegularMetricDomain_iff _ _ _).mp (isRegularMetricDomain_dadhich M p hM hp) z
        (hV hz)
    let hnd' : ∀ z ∈ V, ∀ η, |η| ≤ δ / 2 →
        -(dadhichF M p (z 1) * (z 1) ^ 4 * Real.sin (z 2) ^ 2 / dadhichG M (z 1)) +
          η ^ 2 * (z 1) ^ 2 * (dadhichF M p (z 1) * (0 : ℝ) ^ 2 -
            staticAxialMode l h0 z ^ 2 / dadhichG M (z 1)) ≠ 0 := by
      simpa using hnd
    let fam := axialMetricFamily V (dadhichF M p) (dadhichG M) (staticAxialMode l h0)
      (fun _ ↦ 0) δ hδ hfV hgV (fun z hz ↦ contDiffAt_staticAxialMode (hh0 z hz))
      (fun _ _ ↦ contDiffAt_const) hregV hnd'
    let B := (trivializationAt E4 (TangentSpace I4 : V → Type _) x).basisAt e4Basis
      (mem_baseSet_trivializationAt E4 _ x)
    (HasDerivAt (fun ε ↦ einsteinTensor (fam.metric ε) x (B 0) (B 3) -
        8 * Real.pi * fluidTensorFamilyCase1 V (dadhichF M p) (dadhichG M)
          (fun _ ↦ 0) (dadhichPr M p) (dadhichPt M p)
          (staticAxialMode l h0) (fun _ ↦ 0) (fun _ ↦ 0) δ ε x (B 0) (B 3)) 0 0 →
      masterFluidLHS1 (dadhichG M) (fun _ ↦ 0) (dadhichPr M p) (dadhichPt M p) l h0
        (deriv h0) (deriv (deriv h0)) (x.1 1) = 0) ∧
    (HasDerivAt (fun ε ↦ einsteinTensor (fam.metric ε) x (B 0) (B 3) -
        8 * Real.pi * fluidTensorFamilyCase2 V (dadhichF M p) (dadhichG M)
          (fun _ ↦ 0) (dadhichPr M p) (dadhichPt M p)
          (staticAxialMode l h0) (fun _ ↦ 0) δ ε x (B 0) (B 3)) 0 0 →
      masterFluidLHS2 (dadhichG M) (fun _ ↦ 0) (dadhichPr M p) l h0
        (deriv h0) (deriv (deriv h0)) (x.1 1) = 0) ∧
    (∀ A c1 (r : ℝ), 2 * M < r →
      diffOpONear M (exactSolution1 A M c1) r =
        sourceS M (h00Mode A M) (deriv (h00Mode A M)) r ∧
      diffOpONear M (exactSolution2 A M c1) r =
        sourceSTilde M (h00Mode A M) (deriv (h00Mode A M)) r ∧
      1 < exactLove1 ∧ 1 / 2 < exactLove2) := by
  intro hfV hgV hregV hnd' fam B
  have hx_ext := mem_dadhichExterior_iff.mp (hV x.2)
  have hf_pos : 0 < dadhichF M p (x.1 1) := dadhichF_pos hM hp hx_ext.1
  have hG_ext := einsteinOp_dadhichMetric M p hM hp ⟨x.1, hV x.2⟩
  have h_coeff (k : Fin 4) :
      B.repr (einsteinOp (wormholeMetric V (dadhichF M p) (dadhichG M) hfV hgV hregV) x (B k)) k =
        (8 * Real.pi) * (![-(0 : ℝ), dadhichPr M p (x.1 1), dadhichPt M p (x.1 1),
          dadhichPt M p (x.1 1)] k) := by
    have hcomp := congrArg (fun op ↦
        ((trivializationAt E4 (TangentSpace I4 : dadhichExterior M → Type _)
            ⟨x.1, hV x.2⟩).basisAt e4Basis
          (mem_baseSet_trivializationAt E4 _ ⟨x.1, hV x.2⟩)).repr
          (op (((trivializationAt E4 (TangentSpace I4 : dadhichExterior M → Type _)
              ⟨x.1, hV x.2⟩).basisAt e4Basis
            (mem_baseSet_trivializationAt E4 _ ⟨x.1, hV x.2⟩)) k)) k) hG_ext
    simp only [LinearMap.smul_apply, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      at hcomp
    rw [dadhichMetric_def, anisotropicFluidOp_repr] at hcomp
    simp only [Matrix.diagonal_apply_eq] at hcomp
    dsimp only [B]
    rcases fin4_cases k with rfl | rfl | rfl | rfl
    · rw [einsteinOp_tt] at hcomp ⊢; simpa using hcomp
    · rw [einsteinOp_rr] at hcomp ⊢; simpa using hcomp
    · rw [einsteinOp_thetatheta] at hcomp ⊢; simpa using hcomp
    · rw [einsteinOp_phiphi_eq_thetatheta, einsteinOp_thetatheta] at hcomp ⊢; simpa using hcomp
  have hG00 : B.repr (einsteinOp (wormholeMetric V (dadhichF M p) (dadhichG M) hfV hgV hregV) x
      (B 0)) 0 = -(8 * Real.pi * (0 : ℝ)) := by
    have h0 := h_coeff 0; simpa using h0
  have hG11 : B.repr (einsteinOp (wormholeMetric V (dadhichF M p) (dadhichG M) hfV hgV hregV) x
      (B 1)) 1 = 8 * Real.pi * dadhichPr M p (x.1 1) := by
    have h1 := h_coeff 1; simpa using h1
  have hG22 : B.repr (einsteinOp (wormholeMetric V (dadhichF M p) (dadhichG M) hfV hgV hregV) x
      (B 2)) 2 = 8 * Real.pi * dadhichPt M p (x.1 1) := by
    have h2 := h_coeff 2; simpa using h2
  refine ⟨fun heq1 ↦ masterFluidLHS1_eq_zero_of_linearized_einstein_03 V (dadhichF M p)
      (dadhichG M) (fun _ ↦ 0) (dadhichPr M p) (dadhichPt M p) h0 l δ hδ hfV hgV hh0 hregV
      hnd x hf_pos hS hG00 hG11 hG22 heq1,
    fun heq2 ↦ masterFluidLHS2_eq_zero_of_linearized_einstein_03 V (dadhichF M p)
      (dadhichG M) (fun _ ↦ 0) (dadhichPr M p) (dadhichPt M p) h0 l δ hδ hfV hgV hh0 hregV
      hnd x hS hG00 hG11 hG22 heq2,
    fun A c1 r hr ↦ ?_⟩
  have hr0' : 0 < r := by linarith
  refine ⟨?_, ?_, one_lt_exactLove1, one_half_lt_exactLove2⟩
  · rw [diffOpONear_exactSolution1 hM hr, sourceS_h00Mode A M hr0']
  · rw [diffOpONear_exactSolution2 hM hr, sourceSTilde_h00Mode A M hr0']

/-- Non-vacuity witness for the linearized axial perturbation framework on `dadhichMetric`:
at `M = 1, p = 1/2`, `x₀ = (0, 4, π/4, 0)`, `l = 2`, `h₀ = h00Mode 1 1`, there exist an open
neighborhood `V ≤ dadhichExterior 1` (`x₀ ∈ V`) and `δ > 0` admitting a globally nondegenerate
`axialMetricFamily` with nonvanishing angular factor `S₂(π/4) ≠ 0`, exact Einstein tensor
variations `hasDerivAt_einsteinTensor_axial`, and exact fluid stress-energy variations. -/
theorem dadhich_axial_nonvacuity_witness :
    ∃ (V : Opens E4) (_ : V ≤ dadhichExterior 1) (_ : mkPt 0 4 (Real.pi / 4) 0 ∈ V)
      (δ : ℝ) (_ : 0 < δ),
      axialAngularFactor 2 (Real.pi / 4) ≠ 0 ∧
        (∀ z ∈ V, ∀ η, |η| ≤ δ / 2 →
          -(dadhichF 1 (1 / 2) (z 1) * (z 1) ^ 4 * Real.sin (z 2) ^ 2 / dadhichG 1 (z 1)) +
            η ^ 2 * (z 1) ^ 2 *
              (dadhichF 1 (1 / 2) (z 1) * (0 : ℝ) ^ 2 -
                staticAxialMode 2 (h00Mode 1 1) z ^ 2 / dadhichG 1 (z 1)) ≠ 0) := by
  have hx₀ : mkPt 0 4 (Real.pi / 4) 0 ∈ dadhichExterior 1 := by
    rw [mem_dadhichExterior_iff, mkPt_apply_one, mkPt_apply_two]
    exact ⟨by norm_num, by positivity, by linarith [Real.pi_pos]⟩
  obtain ⟨V, hV, hxV, δ, hδ, hnd⟩ := exists_axialMetricFamily_nhds (dadhichExterior 1)
    (dadhichF 1 (1 / 2)) (dadhichG 1) (staticAxialMode 2 (h00Mode 1 1)) (fun _ ↦ 0)
    (fun _ hz ↦ contDiffAt_dadhichF one_pos ((mem_dadhichExterior_iff.mp hz).1))
    (fun _ hz ↦ contDiffAt_dadhichG one_pos ((mem_dadhichExterior_iff.mp hz).1))
    (fun z _ ↦ contDiffAt_staticAxialMode ((contDiff_h00Mode 1 1).contDiffAt))
    (fun _ _ ↦ contDiffAt_const)
    (isRegularMetricDomain_dadhich 1 (1 / 2) one_pos (by norm_num))
    ⟨mkPt 0 4 (Real.pi / 4) 0, hx₀⟩
  exact ⟨V, hV, hxV, δ, hδ, axialAngularFactor_two_pi_div_four_ne_zero, hnd⟩

end Papers.arxiv_2605_03025
