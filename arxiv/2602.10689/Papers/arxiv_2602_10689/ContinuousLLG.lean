module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changjian Xie, Yingxi Miao, Haocheng Yang,
   "An Efficient Energy Stable Structure Preserving Method for The Landau-Lifshitz Equation",
   arXiv:2602.10689 (v1), https://arxiv.org/abs/2602.10689. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Continuous Landau–Lifshitz–Gilbert Equations and Energy Identities

Formalization in Lean 4 (under standard Lean axioms) of the continuous Landau–Lifshitz–Gilbert
(LLG) physical model, Gibbs free energy, stray field via the 3D Newtonian kernel, undamped/damped
specializations, and structural identities from Section 2 and the continuous PDE models of
Section 3 of Changjian Xie, Yingxi Miao, and Haocheng Yang, *"An Efficient Energy Stable Structure
Preserving Method for The Landau-Lifshitz Equation"* (`arXiv:2602.10689v1`,
https://arxiv.org/abs/2602.10689).

## Main declarations

- **Spatial calculus on `EuclideanSpace ℝ (Fin d)`**:
  - `Papers.«arxiv-2602.10689».spatialPartial`, `Papers.«arxiv-2602.10689».gradNormSq`,
    `Papers.«arxiv-2602.10689».vectorLaplacian`, and
    `Papers.«arxiv-2602.10689».vectorLaplacian_eq_laplacian`.
- **Stray field, effective field, source term, and Gibbs free energy**:
  - `Papers.«arxiv-2602.10689».strayPotential`, `Papers.«arxiv-2602.10689».strayField`,
    `Papers.«arxiv-2602.10689».uniaxialEffectiveField`,
    `Papers.«arxiv-2602.10689».compositeSourceField`,
    `Papers.«arxiv-2602.10689».uniaxialEffectiveField_eq_add_compositeSourceField`, and
    `Papers.«arxiv-2602.10689».gibbsFreeEnergy`.
- **Continuous LLG formulations and specializations**:
  - `Papers.«arxiv-2602.10689».llgEffectiveRHS`, `Papers.«arxiv-2602.10689».llgVectorField`,
    `Papers.«arxiv-2602.10689».llgUndampedVectorField`,
    `Papers.«arxiv-2602.10689».llgDampedNoSourceVectorField`, and
    `Papers.«arxiv-2602.10689».llgExpandedVectorField`.
- **Main theorems**:
  - `Papers.«arxiv-2602.10689».dotProduct_vectorLaplacian_eq_neg_gradNormSq`:
    unit-sphere Laplacian orthogonality `m x ⬝ᵥ Δm x = -|∇m x|²`.
  - `Papers.«arxiv-2602.10689».llgVectorField_eq_llgExpandedVectorField`:
    equivalence between the cross-product and expanded LLG formulations on the unit sphere.
  - `Papers.«arxiv-2602.10689».hasDerivAt_dotProduct_self_eq_zero_of_llg`,
    `Papers.«arxiv-2602.10689».dotProduct_self_const_of_llg`:
    continuous unit-length conservation.
  - `Papers.«arxiv-2602.10689».dotProduct_llgEffectiveRHS_self`,
    `Papers.«arxiv-2602.10689».integral_dotProduct_deriv_deriv_eq_neg_of_neumann`,
    `Papers.«arxiv-2602.10689».hasDerivAt_gibbsFreeEnergy1D_of_neumann`,
    `Papers.«arxiv-2602.10689».hasDerivAt_gibbsFreeEnergy1D_of_llg`,
    `Papers.«arxiv-2602.10689».gibbsFreeEnergy1D_antitone_of_llg`:
    pointwise dissipation and 1D Neumann-boundary Gibbs free energy dissipation law.

## Source correspondence

- `draft1_simulation_v1.tex` (`arXiv:2602.10689v1`), Section 2
  ("The physical model and governing equation", lines 146–192) and Section 3 (lines 223–226 and
  537–540):
  - Governing LLG equation `\label{c1-large}` (lines 152–154): `llgEffectiveRHS`.
  - Homogeneous Neumann boundary condition `\label{boundary-large}` (lines 156–158):
    1D endpoint derivative conditions in `integral_dotProduct_deriv_deriv_eq_neg_of_neumann` and
    `hasDerivAt_gibbsFreeEnergy1D_of_neumann`.
  - Gibbs free energy functional `\label{LL-Energy}` (lines 165–168): `gibbsFreeEnergy` and
    `gibbsFreeEnergy1D` (with `gibbsFreeEnergy_one_Icc_eq_gibbsFreeEnergy1D`).
  - Uniaxial effective field (line 171), magnetostatic stray field `\label{eqn:div}` (line 176),
    and composite source `\label{eq-4}` (line 182, printed with uppercase `Q` for `q`):
    `strayPotential`, `strayField`, `uniaxialEffectiveField`, `compositeSourceField`, and
    `uniaxialEffectiveField_eq_add_compositeSourceField`.
  - Re-expressed LLG equation `\label{eq-5}` (lines 185–187) and expanded equivalent formulation
    `\label{eq-model}` (lines 188–191): `llgVectorField`, `llgExpandedVectorField`, and
    `llgVectorField_eq_llgExpandedVectorField`.
  - Undamped zero-source specialization `\label{eq-alpha-0}` (lines 223–226) and damped zero-source
    specialization `\label{eq-alpha}` (lines 537–540): `llgUndampedVectorField`,
    `llgVectorField_zero_one_zero`, `llgDampedNoSourceVectorField`, and `llgVectorField_one_zero`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_10689

open MeasureTheory
open scoped Matrix ContDiff Interval RealInnerProductSpace

/-! ### 1. Spatial Calculus on `EuclideanSpace ℝ (Fin d)` -/

/-- Spatial partial derivative of `m : EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ` along the `i`-th
coordinate direction at `x`. -/
def spatialPartial (d : ℕ) (m : EuclideanSpace ℝ (Fin d) → (Fin 3 → ℝ)) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : Fin 3 → ℝ :=
  fderiv ℝ m x (EuclideanSpace.single i 1)

theorem spatialPartial_def (d : ℕ) (m : EuclideanSpace ℝ (Fin d) → (Fin 3 → ℝ)) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialPartial d m i x = fderiv ℝ m x (EuclideanSpace.single i 1) :=
  rfl

/-- Evaluation of `spatialPartial` from an explicit `HasFDerivAt` witness. -/
theorem spatialPartial_eq_of_hasFDerivAt {d : ℕ} {m : EuclideanSpace ℝ (Fin d) → (Fin 3 → ℝ)}
    {m' : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin 3 → ℝ)} {x : EuclideanSpace ℝ (Fin d)}
    (i : Fin d) (hm : HasFDerivAt m m' x) :
    spatialPartial d m i x = m' (EuclideanSpace.single i 1) := by
  rw [spatialPartial_def, hm.fderiv]

@[simp, grind =]
theorem spatialPartial_zero (d : ℕ) (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    spatialPartial d 0 i x = 0 := by
  simp [spatialPartial_def]

@[simp]
theorem spatialPartial_const (d : ℕ) (c : Fin 3 → ℝ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialPartial d (fun _ ↦ c) i x = 0 := by
  simp [spatialPartial_def]

@[simp]
theorem spatialPartial_neg (d : ℕ) (m : EuclideanSpace ℝ (Fin d) → (Fin 3 → ℝ)) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialPartial d (fun y ↦ -m y) i x = -spatialPartial d m i x := by
  simp [spatialPartial_def, fderiv_fun_neg]

theorem spatialPartial_add {d : ℕ} {m₁ m₂ : EuclideanSpace ℝ (Fin d) → (Fin 3 → ℝ)}
    {x : EuclideanSpace ℝ (Fin d)} (i : Fin d)
    (hm₁ : DifferentiableAt ℝ m₁ x) (hm₂ : DifferentiableAt ℝ m₂ x) :
    spatialPartial d (fun y ↦ m₁ y + m₂ y) i x =
      spatialPartial d m₁ i x + spatialPartial d m₂ i x := by
  simp [spatialPartial_def, fderiv_fun_add hm₁ hm₂]

theorem spatialPartial_const_smul {d : ℕ} {m : EuclideanSpace ℝ (Fin d) → (Fin 3 → ℝ)}
    {x : EuclideanSpace ℝ (Fin d)} (c : ℝ) (i : Fin d) (hm : DifferentiableAt ℝ m x) :
    spatialPartial d (fun y ↦ c • m y) i x = c • spatialPartial d m i x := by
  rw [spatialPartial_def, fderiv_fun_const_smul hm c, smul_apply, spatialPartial_def]

/-- Squared Frobenius norm `|∇m(x)|² = ∑ i, ∂_i m(x) · ∂_i m(x)`. -/
def gradNormSq (d : ℕ) (m : EuclideanSpace ℝ (Fin d) → (Fin 3 → ℝ))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, spatialPartial d m i x ⬝ᵥ spatialPartial d m i x

theorem gradNormSq_def (d : ℕ) (m : EuclideanSpace ℝ (Fin d) → (Fin 3 → ℝ))
    (x : EuclideanSpace ℝ (Fin d)) :
    gradNormSq d m x = ∑ i : Fin d, spatialPartial d m i x ⬝ᵥ spatialPartial d m i x :=
  rfl

theorem gradNormSq_nonneg (d : ℕ) (m : EuclideanSpace ℝ (Fin d) → (Fin 3 → ℝ))
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ gradNormSq d m x :=
  Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (spatialPartial d m i x k)

@[simp, grind =]
theorem gradNormSq_zero (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    gradNormSq d 0 x = 0 := by
  simp [gradNormSq_def]

@[simp]
theorem gradNormSq_const (d : ℕ) (c : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gradNormSq d (fun _ ↦ c) x = 0 := by
  simp [gradNormSq_def]

/-- Componentwise spatial vector Laplacian `Δm(x) = ∑ i, ∂_i (∂_i m)(x)`. -/
def vectorLaplacian (d : ℕ) (m : EuclideanSpace ℝ (Fin d) → (Fin 3 → ℝ))
    (x : EuclideanSpace ℝ (Fin d)) : Fin 3 → ℝ :=
  ∑ i : Fin d, spatialPartial d (fun y ↦ spatialPartial d m i y) i x

theorem vectorLaplacian_def (d : ℕ) (m : EuclideanSpace ℝ (Fin d) → (Fin 3 → ℝ))
    (x : EuclideanSpace ℝ (Fin d)) :
    vectorLaplacian d m x =
      ∑ i : Fin d, spatialPartial d (fun y ↦ spatialPartial d m i y) i x :=
  rfl

@[simp, grind =]
theorem vectorLaplacian_zero (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    vectorLaplacian d 0 x = 0 := by
  simp [vectorLaplacian_def, spatialPartial_def]

@[simp]
theorem vectorLaplacian_const (d : ℕ) (c : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    vectorLaplacian d (fun _ ↦ c) x = 0 := by
  simp [vectorLaplacian_def, spatialPartial_def]

/-- For a `C²` field `m`, `vectorLaplacian` agrees with Mathlib's `Laplacian.laplacian`. -/
theorem vectorLaplacian_eq_laplacian {d : ℕ} {m : EuclideanSpace ℝ (Fin d) → (Fin 3 → ℝ)}
    {x : EuclideanSpace ℝ (Fin d)} (hm : ContDiffAt ℝ 2 m x) :
    vectorLaplacian d m x = Laplacian.laplacian m x := by
  have hm' : DifferentiableAt ℝ (fderiv ℝ m) x :=
    (hm.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis m
    (EuclideanSpace.basisFun (Fin d) ℝ), vectorLaplacian_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [spatialPartial_def]
  rw [fderiv_clm_apply hm' (differentiableAt_const _), fderiv_fun_const, Pi.zero_apply,
    ContinuousLinearMap.comp_zero, zero_add, EuclideanSpace.basisFun_apply,
    iteratedFDeriv_two_apply]
  rfl

private theorem differentiableAt_spatialPartial {d : ℕ}
    {m : EuclideanSpace ℝ (Fin d) → (Fin 3 → ℝ)} {x : EuclideanSpace ℝ (Fin d)}
    (hm : ContDiff ℝ 2 m) (i : Fin d) :
    DifferentiableAt ℝ (fun y ↦ spatialPartial d m i y) x :=
  ((hm.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x).clm_apply
    (differentiableAt_const _)

private theorem fderiv_dotProduct_spatialPartial {d : ℕ}
    {u v : EuclideanSpace ℝ (Fin d) → (Fin 3 → ℝ)} {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (i : Fin d) :
    fderiv ℝ (fun y ↦ u y ⬝ᵥ v y) x (EuclideanSpace.single i 1) =
      spatialPartial d u i x ⬝ᵥ v x + u x ⬝ᵥ spatialPartial d v i x := by
  have hfd := HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
    (hasFDerivAt_pi'.1 hu.hasFDerivAt k).mul (hasFDerivAt_pi'.1 hv.hasFDerivAt k)
  change HasFDerivAt (fun y ↦ u y ⬝ᵥ v y) _ x at hfd
  rw [hfd.fderiv]
  simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.sum_add_distrib, spatialPartial_def,
    dotProduct, add_comm]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-! ### 2. Stray Field, Uniaxial Effective Field, Composite Source, and Gibbs Free Energy -/

/-- Scalar magnetostatic potential `∫_Ω (∇ G₃)(x - y) · m(y) dy` defined via the 3D Newtonian
kernel `TauCeti.newtonianKernel 3` (`G₃(z) = (4 π ‖z‖)⁻¹`). -/
def strayPotential (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (m : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ)) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ y in Ω, ∑ k : Fin 3,
    fderiv ℝ (TauCeti.newtonianKernel 3) (x - y) (EuclideanSpace.single k 1) * m y k

theorem strayPotential_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (m : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ)) (x : EuclideanSpace ℝ (Fin 3)) :
    strayPotential Ω m x =
      ∫ y in Ω, ∑ k : Fin 3,
        fderiv ℝ (TauCeti.newtonianKernel 3) (x - y) (EuclideanSpace.single k 1) * m y k :=
  rfl

/-- Closed-form kernel-derivative identity `(∂_k G₃)(x - y) = -(4 π)⁻¹ ‖x - y‖⁻³ (x - y)_k`
matching the `(4 π)⁻¹` stray-field integral factor in `\label{eqn:div}`. -/
theorem strayPotential_integrand_eq (x y : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    fderiv ℝ (TauCeti.newtonianKernel 3) (x - y) (EuclideanSpace.single k 1) =
      -(4 * Real.pi)⁻¹ * ‖x - y‖ ^ (-3 : ℝ) * (x - y) k := by
  rw [TauCeti.fderiv_newtonianKernel_apply 3 (by norm_num)]
  have hvol : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) =
      Real.pi * 4 / 3 := by
    rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three]
    simp only [one_pow, ENNReal.ofReal_one, one_mul]
    exact ENNReal.toReal_ofReal (by positivity)
  have hinner : inner ℝ (x - y) (EuclideanSpace.single k (1 : ℝ)) = (x - y) k := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  change -((((3 : ℕ) : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1))⁻¹ *
      ‖x - y‖ ^ (-3 : ℝ) * inner ℝ (x - y) (EuclideanSpace.single k (1 : ℝ))) =
    -(4 * Real.pi)⁻¹ * ‖x - y‖ ^ (-3 : ℝ) * (x - y) k
  rw [hvol, hinner]
  have hc : -(((3 : ℕ) : ℝ) * (Real.pi * 4 / 3))⁻¹ = -(4 * Real.pi)⁻¹ := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    norm_num
  rw [← neg_mul, ← neg_mul, hc]

@[simp]
theorem strayPotential_zero (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) :
    strayPotential Ω 0 x = 0 := by
  simp [strayPotential_def]

@[simp]
theorem strayPotential_empty (m : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ))
    (x : EuclideanSpace ℝ (Fin 3)) :
    strayPotential ∅ m x = 0 := by
  simp [strayPotential_def]

/-- Magnetostatic stray field `h_s(x) = ∇ u(x)` from Section 2 (`\label{eqn:div}`), defined as the
spatial gradient of `strayPotential Ω m`. -/
def strayField (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (m : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ)) (x : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ :=
  fun k ↦ fderiv ℝ (strayPotential Ω m) x (EuclideanSpace.single k 1)

theorem strayField_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (m : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ)) (x : EuclideanSpace ℝ (Fin 3)) :
    strayField Ω m x =
      fun k ↦ fderiv ℝ (strayPotential Ω m) x (EuclideanSpace.single k 1) :=
  rfl

@[simp]
theorem strayField_zero (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) :
    strayField Ω 0 x = 0 := by
  have h0 : strayPotential Ω 0 = 0 := funext (strayPotential_zero Ω)
  ext k; simp [strayField_def, h0]

@[simp]
theorem strayField_empty (m : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ))
    (x : EuclideanSpace ℝ (Fin 3)) :
    strayField ∅ m x = 0 := by
  have h0 : strayPotential ∅ m = 0 := funext (strayPotential_empty m)
  ext k; simp [strayField_def, h0]

/-- Uniaxial effective field `h_eff = ε Δm - q (m_2 e_2 + m_3 e_3) + h_s + h_e` in 0-indexed
`Fin 3 → ℝ` coordinates. -/
def uniaxialEffectiveField (ε q : ℝ) (lap hs he m : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ε • lap - q • ![0, m 1, m 2] + hs + he

theorem uniaxialEffectiveField_def (ε q : ℝ) (lap hs he m : Fin 3 → ℝ) :
    uniaxialEffectiveField ε q lap hs he m = ε • lap - q • ![0, m 1, m 2] + hs + he :=
  rfl

/-- Equivalence between `![0, m 1, m 2]` and `m 1 • e₂ + m 2 • e₃`. -/
theorem hardAxis_eq_smul_basis (m : Fin 3 → ℝ) :
    ![0, m 1, m 2] = m 1 • (![0, 1, 0] : Fin 3 → ℝ) + m 2 • (![0, 0, 1] : Fin 3 → ℝ) := by
  ext i
  fin_cases i <;> simp

/-- Composite source field `f = -q (m_2 e_2 + m_3 e_3) + h_s + h_e`. -/
def compositeSourceField (q : ℝ) (hs he m : Fin 3 → ℝ) : Fin 3 → ℝ :=
  -q • ![0, m 1, m 2] + hs + he

theorem compositeSourceField_def (q : ℝ) (hs he m : Fin 3 → ℝ) :
    compositeSourceField q hs he m = -q • ![0, m 1, m 2] + hs + he :=
  rfl

@[simp]
theorem uniaxialEffectiveField_eq_add_compositeSourceField (ε q : ℝ)
    (lap hs he m : Fin 3 → ℝ) :
    uniaxialEffectiveField ε q lap hs he m = ε • lap + compositeSourceField q hs he m := by
  rw [uniaxialEffectiveField_def, compositeSourceField_def, neg_smul, sub_eq_add_neg]
  abel

/-- Dimensionless exchange parameter `ε = C_ex / (μ₀ M_s² L²)` from Section 2 (line 173). -/
def exchangeParam (Cex μ₀ Ms L : ℝ) : ℝ :=
  Cex / (μ₀ * Ms ^ 2 * L ^ 2)

theorem exchangeParam_def (Cex μ₀ Ms L : ℝ) :
    exchangeParam Cex μ₀ Ms L = Cex / (μ₀ * Ms ^ 2 * L ^ 2) :=
  rfl

theorem exchangeParam_pos {Cex μ₀ Ms L : ℝ} (hC : 0 < Cex) (hμ : 0 < μ₀)
    (hM : Ms ≠ 0) (hL : L ≠ 0) :
    0 < exchangeParam Cex μ₀ Ms L := by
  rw [exchangeParam_def]
  have hM2 : 0 < Ms ^ 2 := sq_pos_of_ne_zero hM
  have hL2 : 0 < L ^ 2 := sq_pos_of_ne_zero hL
  positivity

/-- Dimensionless uniaxial anisotropy parameter `q = K_u / (μ₀ M_s²)` from Section 2 (line 173). -/
def anisotropyParam (Ku μ₀ Ms : ℝ) : ℝ :=
  Ku / (μ₀ * Ms ^ 2)

theorem anisotropyParam_def (Ku μ₀ Ms : ℝ) :
    anisotropyParam Ku μ₀ Ms = Ku / (μ₀ * Ms ^ 2) :=
  rfl

theorem anisotropyParam_pos {Ku μ₀ Ms : ℝ} (hK : 0 < Ku) (hμ : 0 < μ₀) (hM : Ms ≠ 0) :
    0 < anisotropyParam Ku μ₀ Ms := by
  rw [anisotropyParam_def]
  have hM2 : 0 < Ms ^ 2 := sq_pos_of_ne_zero hM
  positivity

/-- Micromagnetic Gibbs free energy functional
`F[m] = (μ₀ Ms² / 2) ∫_Ω (ε |∇m|² + q (m₁² + m₂²) - 2 h_e · m - h_s · m) dx`. -/
def gibbsFreeEnergy (d : ℕ) (μ₀ Ms ε q : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (he hs m : EuclideanSpace ℝ (Fin d) → (Fin 3 → ℝ)) : ℝ :=
  (μ₀ * Ms ^ 2 / 2) *
    ∫ x in Ω,
      (ε * gradNormSq d m x + q * (m x 1 ^ 2 + m x 2 ^ 2) -
        2 * (he x ⬝ᵥ m x) - hs x ⬝ᵥ m x)

theorem gibbsFreeEnergy_def (d : ℕ) (μ₀ Ms ε q : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (he hs m : EuclideanSpace ℝ (Fin d) → (Fin 3 → ℝ)) :
    gibbsFreeEnergy d μ₀ Ms ε q Ω he hs m =
      (μ₀ * Ms ^ 2 / 2) *
        ∫ x in Ω,
          (ε * gradNormSq d m x + q * (m x 1 ^ 2 + m x 2 ^ 2) -
            2 * (he x ⬝ᵥ m x) - hs x ⬝ᵥ m x) :=
  rfl

@[simp]
theorem gibbsFreeEnergy_empty (d : ℕ) (μ₀ Ms ε q : ℝ)
    (he hs m : EuclideanSpace ℝ (Fin d) → (Fin 3 → ℝ)) :
    gibbsFreeEnergy d μ₀ Ms ε q ∅ he hs m = 0 := by
  simp [gibbsFreeEnergy_def]

/-! ### 3. Continuous LLG Formulations and Specializations -/

/-- General Landau–Lifshitz–Gilbert right-hand side `-m × h_eff - α m × (m × h_eff)` in terms of an
effective field vector `hEff`. -/
def llgEffectiveRHS (α : ℝ) (hEff m : Fin 3 → ℝ) : Fin 3 → ℝ :=
  -m ⨯₃ hEff - α • (m ⨯₃ (m ⨯₃ hEff))

theorem llgEffectiveRHS_def (α : ℝ) (hEff m : Fin 3 → ℝ) :
    llgEffectiveRHS α hEff m = -m ⨯₃ hEff - α • (m ⨯₃ (m ⨯₃ hEff)) :=
  rfl

/-- Continuous LLG vector field `-m × (ε lap + f) - α m × (m × (ε lap + f))`. -/
def llgVectorField (α ε : ℝ) (lap f m : Fin 3 → ℝ) : Fin 3 → ℝ :=
  -m ⨯₃ (ε • lap + f) - α • (m ⨯₃ (m ⨯₃ (ε • lap + f)))

theorem llgVectorField_def (α ε : ℝ) (lap f m : Fin 3 → ℝ) :
    llgVectorField α ε lap f m = -m ⨯₃ (ε • lap + f) - α • (m ⨯₃ (m ⨯₃ (ε • lap + f))) :=
  rfl

theorem llgVectorField_eq_llgEffectiveRHS (α ε : ℝ) (lap f m : Fin 3 → ℝ) :
    llgVectorField α ε lap f m = llgEffectiveRHS α (ε • lap + f) m :=
  rfl

theorem llgVectorField_compositeSourceField (α ε q : ℝ) (lap hs he m : Fin 3 → ℝ) :
    llgVectorField α ε lap (compositeSourceField q hs he m) m =
      llgEffectiveRHS α (uniaxialEffectiveField ε q lap hs he m) m := by
  rw [llgVectorField_eq_llgEffectiveRHS, uniaxialEffectiveField_eq_add_compositeSourceField]

/-- Undamped zero-source LLG vector field `-m × lap` (`α = 0`, `ε = 1`, `f = 0`). -/
def llgUndampedVectorField (lap m : Fin 3 → ℝ) : Fin 3 → ℝ :=
  -m ⨯₃ lap

theorem llgUndampedVectorField_def (lap m : Fin 3 → ℝ) :
    llgUndampedVectorField lap m = -m ⨯₃ lap :=
  rfl

/-- Damped zero-source LLG vector field `-m × lap - α m × (m × lap)` (`ε = 1`, `f = 0`). -/
def llgDampedNoSourceVectorField (α : ℝ) (lap m : Fin 3 → ℝ) : Fin 3 → ℝ :=
  -m ⨯₃ lap - α • (m ⨯₃ (m ⨯₃ lap))

theorem llgDampedNoSourceVectorField_def (α : ℝ) (lap m : Fin 3 → ℝ) :
    llgDampedNoSourceVectorField α lap m = -m ⨯₃ lap - α • (m ⨯₃ (m ⨯₃ lap)) :=
  rfl

@[simp]
theorem llgVectorField_alpha_zero (ε : ℝ) (lap f m : Fin 3 → ℝ) :
    llgVectorField 0 ε lap f m = -m ⨯₃ (ε • lap + f) := by
  simp [llgVectorField_def]

theorem llgVectorField_zero_one_zero (lap m : Fin 3 → ℝ) :
    llgVectorField 0 1 lap 0 m = llgUndampedVectorField lap m := by
  simp [llgVectorField_def, llgUndampedVectorField_def]

@[simp]
theorem llgDampedNoSourceVectorField_zero (lap m : Fin 3 → ℝ) :
    llgDampedNoSourceVectorField 0 lap m = llgUndampedVectorField lap m := by
  simp [llgDampedNoSourceVectorField_def, llgUndampedVectorField_def]

@[simp]
theorem llgVectorField_one_zero (α : ℝ) (lap m : Fin 3 → ℝ) :
    llgVectorField α 1 lap 0 m = llgDampedNoSourceVectorField α lap m := by
  simp [llgVectorField_def, llgDampedNoSourceVectorField_def]

/-- Expanded continuous LLG vector field
`α (ε lap + f) + α (ε gradSq - m · f) m - m × (ε lap + f)`. -/
def llgExpandedVectorField (α ε : ℝ) (lap : Fin 3 → ℝ) (gradSq : ℝ)
    (f m : Fin 3 → ℝ) : Fin 3 → ℝ :=
  α • (ε • lap + f) + (α * (ε * gradSq - m ⬝ᵥ f)) • m - m ⨯₃ (ε • lap + f)

theorem llgExpandedVectorField_def (α ε : ℝ) (lap : Fin 3 → ℝ) (gradSq : ℝ)
    (f m : Fin 3 → ℝ) :
    llgExpandedVectorField α ε lap gradSq f m =
      α • (ε • lap + f) + (α * (ε * gradSq - m ⬝ᵥ f)) • m - m ⨯₃ (ε • lap + f) :=
  rfl

/-! ### 4. Unit-Sphere Laplacian Orthogonality and Equivalence of Formulations -/

/-- Differentiating `m · m = 1` once yields `m x · ∂_i m(x) = 0` for all `i` and `x`. -/
theorem dotProduct_spatialPartial_eq_zero {d : ℕ} {m : EuclideanSpace ℝ (Fin d) → (Fin 3 → ℝ)}
    {x : EuclideanSpace ℝ (Fin d)} (hm : DifferentiableAt ℝ m x)
    (hnorm : ∀ y, m y ⬝ᵥ m y = 1) (i : Fin d) :
    m x ⬝ᵥ spatialPartial d m i x = 0 := by
  have hfun : (fun y ↦ m y ⬝ᵥ m y) = fun _ ↦ (1 : ℝ) := funext hnorm
  have hzero : fderiv ℝ (fun y ↦ m y ⬝ᵥ m y) x (EuclideanSpace.single i 1) = 0 := by
    simp [hfun]
  rw [fderiv_dotProduct_spatialPartial hm hm i, dotProduct_comm (spatialPartial d m i x) (m x)]
    at hzero
  linarith

/-- **Unit-sphere Laplacian orthogonality**: if `m` is `C²` and satisfies `m · m = 1` everywhere,
then `m x · vectorLaplacian d m x = -gradNormSq d m x` at every point `x`. -/
theorem dotProduct_vectorLaplacian_eq_neg_gradNormSq {d : ℕ}
    {m : EuclideanSpace ℝ (Fin d) → (Fin 3 → ℝ)} (hm : ContDiff ℝ 2 m)
    (hnorm : ∀ y, m y ⬝ᵥ m y = 1) (x : EuclideanSpace ℝ (Fin d)) :
    m x ⬝ᵥ vectorLaplacian d m x = -gradNormSq d m x := by
  have hmDiff : Differentiable ℝ m := hm.differentiable (by norm_num)
  have hterm : ∀ i : Fin d,
      m x ⬝ᵥ spatialPartial d (fun y ↦ spatialPartial d m i y) i x =
        -(spatialPartial d m i x ⬝ᵥ spatialPartial d m i x) := by
    intro i
    have horth : (fun y ↦ m y ⬝ᵥ spatialPartial d m i y) = fun _ ↦ (0 : ℝ) :=
      funext fun y ↦ dotProduct_spatialPartial_eq_zero (hmDiff y) hnorm i
    have hzero : fderiv ℝ (fun y ↦ m y ⬝ᵥ spatialPartial d m i y) x (EuclideanSpace.single i 1) =
        0 := by simp [horth]
    rw [fderiv_dotProduct_spatialPartial (hmDiff x) (differentiableAt_spatialPartial hm i) i]
      at hzero
    linarith
  rw [vectorLaplacian_def, dotProduct_sum, gradNormSq_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ hterm i

/-- Algebraic equivalence between the cross-product LLG right-hand side and the expanded
formulation whenever `m · m = 1` and `m · lap = -gradSq`. -/
theorem llgVectorField_eq_llgExpandedVectorField_of_dotProduct (α ε : ℝ)
    {lap f m : Fin 3 → ℝ} {gradSq : ℝ}
    (hm : m ⬝ᵥ m = 1) (hlap : m ⬝ᵥ lap = -gradSq) :
    llgVectorField α ε lap f m = llgExpandedVectorField α ε lap gradSq f m := by
  have htrip : m ⨯₃ (m ⨯₃ (ε • lap + f)) =
      (m ⬝ᵥ (ε • lap + f)) • m - (ε • lap + f) := by
    rw [cross_cross_eq_smul_sub_smul', hm, one_smul]
  have hdot : m ⬝ᵥ (ε • lap + f) = -(ε * gradSq - m ⬝ᵥ f) := by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hlap]
    ring
  rw [llgVectorField_def, llgExpandedVectorField_def, htrip, hdot]
  ext i
  simp only [LinearMap.map_neg₂, Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- **Equivalence of cross-product and expanded LLG formulations**: for any `C²` unit-length field
`m`, `llgVectorField` and `llgExpandedVectorField` agree pointwise everywhere. -/
theorem llgVectorField_eq_llgExpandedVectorField {d : ℕ} (α ε : ℝ)
    {m : EuclideanSpace ℝ (Fin d) → (Fin 3 → ℝ)} (f : EuclideanSpace ℝ (Fin d) → (Fin 3 → ℝ))
    (hm : ContDiff ℝ 2 m) (hnorm : ∀ y, m y ⬝ᵥ m y = 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    llgVectorField α ε (vectorLaplacian d m x) (f x) (m x) =
      llgExpandedVectorField α ε (vectorLaplacian d m x) (gradNormSq d m x) (f x) (m x) :=
  llgVectorField_eq_llgExpandedVectorField_of_dotProduct α ε (hnorm x)
    (dotProduct_vectorLaplacian_eq_neg_gradNormSq hm hnorm x)

/-! ### 5. Continuous Unit-Length Conservation and Energy Dissipation -/

theorem dotProduct_llgEffectiveRHS_self_left (α : ℝ) (hEff m : Fin 3 → ℝ) :
    m ⬝ᵥ llgEffectiveRHS α hEff m = 0 := by
  rw [llgEffectiveRHS_def, dotProduct_sub, dotProduct_smul,
    LinearMap.map_neg₂ crossProduct m hEff, dotProduct_neg, dot_self_cross, neg_zero,
    dot_self_cross, smul_zero, sub_zero]

theorem dotProduct_llgVectorField_self_left (α ε : ℝ) (lap f m : Fin 3 → ℝ) :
    m ⬝ᵥ llgVectorField α ε lap f m = 0 :=
  dotProduct_llgEffectiveRHS_self_left α (ε • lap + f) m

private theorem hasDerivAt_dotProduct {u v : ℝ → (Fin 3 → ℝ)} {u' v' : Fin 3 → ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ u s ⬝ᵥ v s) (u' ⬝ᵥ v t + u t ⬝ᵥ v') t := by
  have hu' := hasDerivAt_pi.1 hu
  have hv' := hasDerivAt_pi.1 hv
  have hderiv : HasDerivAt (fun s ↦ ∑ k : Fin 3, u s k * v s k)
      (∑ k : Fin 3, (u' k * v t k + u t k * v' k)) t :=
    HasDerivAt.fun_sum fun k _ ↦ (hu' k).mul (hv' k)
  change HasDerivAt (fun s ↦ u s ⬝ᵥ v s) _ t at hderiv
  simpa [dotProduct, Finset.sum_add_distrib] using hderiv

/-- **Continuous unit-length conservation (infinitesimal form)**: along any differentiable curve
`m : ℝ → Fin 3 → ℝ` satisfying `m' = llgVectorField α ε lap f (m t)`, `m · m` has derivative `0`
at `t`. -/
theorem hasDerivAt_dotProduct_self_eq_zero_of_llg {α ε : ℝ} {lap f m' : Fin 3 → ℝ}
    {m : ℝ → (Fin 3 → ℝ)} {t : ℝ} (hm : HasDerivAt m m' t)
    (heq : m' = llgVectorField α ε lap f (m t)) :
    HasDerivAt (fun s ↦ m s ⬝ᵥ m s) 0 t := by
  have hzero : m' ⬝ᵥ m t + m t ⬝ᵥ m' = 0 := by
    rw [heq, dotProduct_comm (llgVectorField α ε lap f (m t)) (m t),
      dotProduct_llgVectorField_self_left, add_zero]
  simpa [hzero] using hasDerivAt_dotProduct hm hm

/-- **Continuous unit-length conservation (global in time)**: if `m : ℝ → Fin 3 → ℝ` solves the
LLG ODE at every `t : ℝ`, then `m t · m t` is constant in time. -/
theorem dotProduct_self_const_of_llg {α ε : ℝ} {lap f : ℝ → (Fin 3 → ℝ)}
    {m : ℝ → (Fin 3 → ℝ)}
    (hm : ∀ t, HasDerivAt m (llgVectorField α ε (lap t) (f t) (m t)) t)
    (t t₀ : ℝ) :
    m t ⬝ᵥ m t = m t₀ ⬝ᵥ m t₀ := by
  have hdiff : Differentiable ℝ (fun s ↦ m s ⬝ᵥ m s) :=
    fun s ↦ (hasDerivAt_dotProduct_self_eq_zero_of_llg (hm s) rfl).differentiableAt
  have hderiv : ∀ s, deriv (fun r ↦ m r ⬝ᵥ m r) s = 0 :=
    fun s ↦ (hasDerivAt_dotProduct_self_eq_zero_of_llg (hm s) rfl).deriv
  exact is_const_of_deriv_eq_zero hdiff hderiv t t₀

/-- **Pointwise energy dissipation identity**:
`h_eff · (-m × h_eff - α m × (m × h_eff)) = α |m × h_eff|²`. -/
theorem dotProduct_llgEffectiveRHS_self (α : ℝ) (hEff m : Fin 3 → ℝ) :
    hEff ⬝ᵥ llgEffectiveRHS α hEff m = α * ((m ⨯₃ hEff) ⬝ᵥ (m ⨯₃ hEff)) := by
  rw [llgEffectiveRHS_def, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  simp_rw [LinearMap.map_neg₂, dotProduct_neg, dot_cross_self, neg_zero, zero_sub]
  simp_rw [cross_apply, dotProduct, Fin.sum_univ_three]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem dotProduct_llgEffectiveRHS_self_nonneg {α : ℝ} (hα : 0 ≤ α) (hEff m : Fin 3 → ℝ) :
    0 ≤ hEff ⬝ᵥ llgEffectiveRHS α hEff m := by
  rw [dotProduct_llgEffectiveRHS_self]
  exact mul_nonneg hα (Finset.sum_nonneg fun k _ ↦ mul_self_nonneg ((m ⨯₃ hEff) k))

theorem dotProduct_llgEffectiveRHS_self_zero (hEff m : Fin 3 → ℝ) :
    hEff ⬝ᵥ llgEffectiveRHS 0 hEff m = 0 := by
  rw [dotProduct_llgEffectiveRHS_self, zero_mul]

private theorem intervalIntegral_dotProduct_sum {u v : ℝ → (Fin 3 → ℝ)}
    (h : ∀ k : Fin 3, IntervalIntegrable (fun x ↦ u x k * v x k) volume 0 1) :
    ∫ x in (0 : ℝ)..1, u x ⬝ᵥ v x = ∑ k : Fin 3, ∫ x in (0 : ℝ)..1, u x k * v x k := by
  simp only [dotProduct, Fin.sum_univ_three]
  rw [intervalIntegral.integral_add ((h 0).add (h 1)) (h 2),
    intervalIntegral.integral_add (h 0) (h 1)]

/-- **1D Neumann integration by parts**: under homogeneous Neumann boundary conditions
`m_x 0 = 0` and `m_x 1 = 0`, `∫_0^1 v · m_xx dx = -∫_0^1 m_x · v_x dx`. -/
theorem integral_dotProduct_deriv_eq_neg_of_neumann
    {v v_x m_x m_xx : ℝ → (Fin 3 → ℝ)}
    (hv : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt v (v_x x) x)
    (hm_x : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt m_x (m_xx x) x)
    (hv_int : IntervalIntegrable v_x volume 0 1)
    (hm_xx_int : IntervalIntegrable m_xx volume 0 1)
    (hm0 : m_x 0 = 0) (hm1 : m_x 1 = 0) :
    ∫ x in (0 : ℝ)..1, v x ⬝ᵥ m_xx x = -∫ x in (0 : ℝ)..1, m_x x ⬝ᵥ v_x x := by
  have hvCont : ∀ k : Fin 3, ContinuousOn (fun x ↦ v x k) [[(0 : ℝ), 1]] := fun k x hx ↦
    (hasDerivAt_pi.1
      (hv x (Set.uIcc_of_le (zero_le_one' ℝ) ▸ hx)) k).continuousAt.continuousWithinAt
  have hmCont : ∀ k : Fin 3, ContinuousOn (fun x ↦ m_x x k) [[(0 : ℝ), 1]] := fun k x hx ↦
    (hasDerivAt_pi.1
      (hm_x x (Set.uIcc_of_le (zero_le_one' ℝ) ▸ hx)) k).continuousAt.continuousWithinAt
  have hv_x_int : ∀ k : Fin 3, IntervalIntegrable (fun x ↦ v_x x k) volume 0 1 := fun k ↦
    ⟨(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).integrable_comp hv_int.1,
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).integrable_comp hv_int.2⟩
  have hm_xx_int' : ∀ k : Fin 3, IntervalIntegrable (fun x ↦ m_xx x k) volume 0 1 := fun k ↦
    ⟨(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).integrable_comp hm_xx_int.1,
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).integrable_comp hm_xx_int.2⟩
  have h1 : ∀ k : Fin 3, IntervalIntegrable (fun x ↦ v x k * m_xx x k) volume 0 1 :=
    fun k ↦ (hm_xx_int' k).continuousOn_mul (hvCont k)
  have h2 : ∀ k : Fin 3, IntervalIntegrable (fun x ↦ m_x x k * v_x x k) volume 0 1 :=
    fun k ↦ (hv_x_int k).continuousOn_mul (hmCont k)
  rw [intervalIntegral_dotProduct_sum h1, intervalIntegral_dotProduct_sum h2,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x hx ↦ hasDerivAt_pi.1 (hv x (Set.uIcc_of_le (zero_le_one' ℝ) ▸ hx)) k)
    (fun x hx ↦ hasDerivAt_pi.1 (hm_x x (Set.uIcc_of_le (zero_le_one' ℝ) ▸ hx)) k)
    (hv_x_int k) (hm_xx_int' k)
  rw [hibp, hm0, hm1, Pi.zero_apply, mul_zero, mul_zero, sub_zero, zero_sub]
  congr 1
  exact intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _

/-- **1D Neumann integration by parts (`C²` / `deriv` form)**: if `m` is `C²`, `v` is `C¹`, and
`deriv (fun x ↦ m x k) 0 = 0` and `deriv (fun x ↦ m x k) 1 = 0` for all `k : Fin 3`, then
`∫_0^1 v · deriv (deriv m) dx = -∫_0^1 deriv m · deriv v dx`. -/
theorem integral_dotProduct_deriv_deriv_eq_neg_of_neumann
    {v m : ℝ → (Fin 3 → ℝ)} (hm : ContDiff ℝ 2 m) (hv : ContDiff ℝ 1 v)
    (hm0 : ∀ k : Fin 3, deriv (fun x ↦ m x k) 0 = 0)
    (hm1 : ∀ k : Fin 3, deriv (fun x ↦ m x k) 1 = 0) :
    ∫ x in (0 : ℝ)..1, v x ⬝ᵥ deriv (deriv m) x =
      -∫ x in (0 : ℝ)..1, deriv m x ⬝ᵥ deriv v x := by
  have hm1Diff : Differentiable ℝ (deriv m) :=
    (contDiff_succ_iff_deriv (n := 1).mp hm).2.2.differentiable (by norm_num)
  have hvDiff : Differentiable ℝ v := hv.differentiable (by norm_num)
  have hmDiff : Differentiable ℝ m := hm.differentiable (by norm_num)
  have hvCont : Continuous (deriv v) := hv.continuous_deriv (by norm_num)
  have hmxxCont : Continuous (deriv (deriv m)) :=
    (contDiff_succ_iff_deriv (n := 1).mp hm).2.2.continuous_deriv (by norm_num)
  have hbc : ∀ x₀ : ℝ, (∀ k : Fin 3, deriv (fun x ↦ m x k) x₀ = 0) → deriv m x₀ = 0 :=
    fun x₀ hx₀ ↦ funext fun k ↦ by
      rw [← (hasDerivAt_pi.1 (hmDiff x₀).hasDerivAt k).deriv, hx₀ k, Pi.zero_apply]
  exact integral_dotProduct_deriv_eq_neg_of_neumann
    (fun x _ ↦ (hvDiff x).hasDerivAt) (fun x _ ↦ (hm1Diff x).hasDerivAt)
    (hvCont.intervalIntegrable 0 1) (hmxxCont.intervalIntegrable 0 1)
    (hbc 0 hm0) (hbc 1 hm1)

/-- 1D Gibbs free energy functional on `[0, 1]` without stray field. -/
def gibbsFreeEnergy1D (μ₀ Ms ε q : ℝ) (he m : ℝ → (Fin 3 → ℝ)) : ℝ :=
  (μ₀ * Ms ^ 2 / 2) *
    ∫ x in (0 : ℝ)..1,
      (ε * (deriv m x ⬝ᵥ deriv m x) + q * (m x 1 ^ 2 + m x 2 ^ 2) - 2 * (he x ⬝ᵥ m x))

theorem gibbsFreeEnergy1D_def (μ₀ Ms ε q : ℝ) (he m : ℝ → (Fin 3 → ℝ)) :
    gibbsFreeEnergy1D μ₀ Ms ε q he m =
      (μ₀ * Ms ^ 2 / 2) *
        ∫ x in (0 : ℝ)..1,
          (ε * (deriv m x ⬝ᵥ deriv m x) + q * (m x 1 ^ 2 + m x 2 ^ 2) -
            2 * (he x ⬝ᵥ m x)) :=
  rfl

private theorem spatialPartial_one_comp_coord {m : ℝ → (Fin 3 → ℝ)} (hm : Differentiable ℝ m)
    (x : EuclideanSpace ℝ (Fin 1)) :
    spatialPartial 1 (fun y ↦ m (y 0)) 0 x = deriv m (x 0) := by
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hc : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ m (y 0))
      (ContinuousLinearMap.toSpanSingleton ℝ (deriv m (x 0)) ∘SL proj0) x :=
    (hm (x 0)).hasDerivAt.hasFDerivAt.comp x proj0.hasFDerivAt
  rw [spatialPartial_eq_of_hasFDerivAt 0 hc]
  have hsingle : proj0 (EuclideanSpace.single (0 : Fin 1) 1) = 1 := by simp [proj0]
  simp [hsingle]

/-- Equivalence between `gibbsFreeEnergy` on `Ω = {x ∈ ℝ¹ | x₀ ∈ [0, 1]}` (with `h_s = 0`) and
the 1D interval functional `gibbsFreeEnergy1D`. -/
theorem gibbsFreeEnergy_one_Icc_eq_gibbsFreeEnergy1D (μ₀ Ms ε q : ℝ)
    (he : ℝ → (Fin 3 → ℝ)) {m : ℝ → (Fin 3 → ℝ)} (hm : Differentiable ℝ m) :
    gibbsFreeEnergy 1 μ₀ Ms ε q {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (0 : ℝ) 1}
        (fun x ↦ he (x 0)) 0 (fun x ↦ m (x 0)) =
      gibbsFreeEnergy1D μ₀ Ms ε q he m := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he_mp : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
      (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ)
  let g : ℝ → ℝ := fun r ↦
    ε * (deriv m r ⬝ᵥ deriv m r) + q * (m r 1 ^ 2 + m r 2 ^ 2) - 2 * (he r ⬝ᵥ m r)
  have hset : e ⁻¹' Set.Icc (0 : ℝ) 1 =
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (0 : ℝ) 1} := by
    ext x; simp [e]
  have hintegrand :
      (fun x : EuclideanSpace ℝ (Fin 1) ↦
        ε * gradNormSq 1 (fun y ↦ m (y 0)) x + q * (m (x 0) 1 ^ 2 + m (x 0) 2 ^ 2) -
          2 * (he (x 0) ⬝ᵥ m (x 0)) - (0 : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ) x ⬝ᵥ m (x 0)) =
      fun x ↦ g (e x) := by
    ext x; simp [g, e, gradNormSq_def, spatialPartial_one_comp_coord hm x]
  rw [gibbsFreeEnergy_def, gibbsFreeEnergy1D_def, hintegrand, ← hset,
    he_mp.setIntegral_preimage_emb e.measurableEmbedding g (Set.Icc (0 : ℝ) 1),
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one' ℝ)]

private theorem hasDerivAt_fst_of_contDiff {m : ℝ × ℝ → (Fin 3 → ℝ)} (hm : ContDiff ℝ 1 m)
    (t x : ℝ) :
    HasDerivAt (fun s ↦ m (s, x)) (fderiv ℝ m (t, x) (1, 0)) t := by
  have hp : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact (hm.differentiable (by norm_num) (t, x)).hasFDerivAt.comp_hasDerivAt t hp

private theorem hasDerivAt_snd_of_contDiff {m : ℝ × ℝ → (Fin 3 → ℝ)} (hm : ContDiff ℝ 1 m)
    (t x : ℝ) :
    HasDerivAt (fun y ↦ m (t, y)) (fderiv ℝ m (t, x) (0, 1)) x := by
  have hp : HasDerivAt (fun y : ℝ ↦ (t, y)) (0, 1) x :=
    (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
  exact (hm.differentiable (by norm_num) (t, x)).hasFDerivAt.comp_hasDerivAt x hp

private theorem hasDerivAt_fst_snd_of_contDiff_two {m : ℝ × ℝ → (Fin 3 → ℝ)}
    (hm : ContDiff ℝ 2 m) (t x : ℝ) :
    HasDerivAt (fun s ↦ deriv (fun y ↦ m (s, y)) x)
      (fderiv ℝ (fderiv ℝ m) (t, x) (1, 0) (0, 1)) t := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ m) := hm.fderiv_right (by norm_num)
  have hfun : (fun s ↦ deriv (fun y ↦ m (s, y)) x) = fun s ↦ fderiv ℝ m (s, x) (0, 1) :=
    funext fun s ↦ (hasDerivAt_snd_of_contDiff (hm.of_le (by norm_num)) s x).deriv
  rw [hfun]
  have hp : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have hd := ((h1.differentiable (by norm_num) (t, x)).hasFDerivAt.comp_hasDerivAt t hp).clm_apply
    (hasDerivAt_const t ((0 : ℝ), (1 : ℝ)))
  exact hd.congr_deriv (by simp)

private theorem mixed_deriv_comm_of_contDiff_two {m : ℝ × ℝ → (Fin 3 → ℝ)}
    (hm : ContDiff ℝ 2 m) (t x : ℝ) :
    deriv (fun s ↦ deriv (fun y ↦ m (s, y)) x) t =
      deriv (fun y ↦ deriv (fun s ↦ m (s, y)) t) x := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ m) := hm.fderiv_right (by norm_num)
  have hfun : (fun y ↦ deriv (fun s ↦ m (s, y)) t) = fun y ↦ fderiv ℝ m (t, y) (1, 0) :=
    funext fun y ↦ (hasDerivAt_fst_of_contDiff (hm.of_le (by norm_num)) t y).deriv
  have hp : HasDerivAt (fun y : ℝ ↦ (t, y)) (0, 1) x :=
    (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
  have htx : HasDerivAt (fun y ↦ deriv (fun s ↦ m (s, y)) t)
      (fderiv ℝ (fderiv ℝ m) (t, x) (0, 1) (1, 0)) x := by
    rw [hfun]
    have hd := ((h1.differentiable (by norm_num) (t, x)).hasFDerivAt.comp_hasDerivAt
      x hp).clm_apply (hasDerivAt_const x ((1 : ℝ), (0 : ℝ)))
    exact hd.congr_deriv (by simp)
  rw [(hasDerivAt_fst_snd_of_contDiff_two hm t x).deriv, htx.deriv]
  exact ((hm.contDiffAt (x := (t, x))).isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)

private theorem hasDerivAt_intervalIntegral_of_continuousOn {Φ Φ' : ℝ → ℝ → ℝ} {t : ℝ}
    (hΦ : ContinuousOn Φ.uncurry (Set.univ ×ˢ [[(0 : ℝ), 1]]))
    (hΦ' : ContinuousOn Φ'.uncurry (Set.univ ×ˢ [[(0 : ℝ), 1]]))
    (hd : ∀ s x, HasDerivAt (fun r ↦ Φ r x) (Φ' s x) s) :
    HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..1, Φ s x) (∫ x in (0 : ℝ)..1, Φ' t x) t := by
  have hF3 : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ (fun r ↦ Φ r p.2) p.1)
      (Set.univ ×ˢ [[(0 : ℝ), 1]]) := by
    have hfun : (fun p : ℝ × ℝ ↦ fderiv ℝ (fun r ↦ Φ r p.2) p.1) =
        fun p ↦ Φ' p.1 p.2 • ContinuousLinearMap.id ℝ ℝ := by
      ext p; simp [← toSpanSingleton_deriv, (hd p.1 p.2).deriv]
    rw [hfun]
    exact hΦ'.smul continuousOn_const
  have hfd := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
    (μ := volume) (x₀ := t) Filter.univ_mem hΦ
    (fun x _ r _ ↦ (hd r x).differentiableAt.differentiableWithinAt) hF3
  have hc : ContinuousOn (fun x ↦ fderiv ℝ (fun r ↦ Φ r x) t) [[(0 : ℝ), 1]] :=
    hF3.comp (Continuous.continuousOn (continuous_const.prodMk continuous_id))
      fun _ hx ↦ ⟨trivial, hx⟩
  have h1 := hfd.hasDerivAt
  rw [ContinuousLinearMap.intervalIntegral_apply hc.intervalIntegrable 1] at h1
  refine h1.congr_deriv (intervalIntegral.integral_congr fun x _ ↦ ?_)
  simp [← toSpanSingleton_deriv, (hd t x).deriv]

/-- **1D Neumann-domain energy derivative identity**: for a `C²` spacetime field `m(t, x)`
satisfying homogeneous Neumann boundary conditions `∂_x m_k(t, 0) = ∂_x m_k(t, 1) = 0`, the time
derivative of `gibbsFreeEnergy1D` equals `μ₀ Ms² ∫_0^1 m_t · (-h_eff) dx`. -/
theorem hasDerivAt_gibbsFreeEnergy1D_of_neumann (μ₀ Ms ε q : ℝ)
    {he : ℝ → (Fin 3 → ℝ)} (hhe : ContinuousOn he (Set.Icc (0 : ℝ) 1))
    {m : ℝ × ℝ → (Fin 3 → ℝ)} (hm : ContDiff ℝ 2 m) (t : ℝ)
    (hm0 : ∀ k : Fin 3, deriv (fun x ↦ m (t, x) k) 0 = 0)
    (hm1 : ∀ k : Fin 3, deriv (fun x ↦ m (t, x) k) 1 = 0) :
    let m_t : ℝ → (Fin 3 → ℝ) := fun x ↦ deriv (fun s ↦ m (s, x)) t
    let m_xx : ℝ → (Fin 3 → ℝ) := fun x ↦ deriv (fun y ↦ deriv (fun z ↦ m (t, z)) y) x
    let hEff : ℝ → (Fin 3 → ℝ) := fun x ↦
      uniaxialEffectiveField ε q (m_xx x) 0 (he x) (m (t, x))
    HasDerivAt (fun s ↦ gibbsFreeEnergy1D μ₀ Ms ε q he (fun x ↦ m (s, x)))
      (μ₀ * Ms ^ 2 * ∫ x in (0 : ℝ)..1, m_t x ⬝ᵥ (-hEff x)) t := by
  dsimp only
  have hm1C : ContDiff ℝ 1 m := hm.of_le (by norm_num)
  have hfd_c1 : ContDiff ℝ 1 (fderiv ℝ m) := hm.fderiv_right (by norm_num)
  have hmx_c : Continuous (fun p : ℝ × ℝ ↦ deriv (fun z ↦ m (p.1, z)) p.2) := by
    have hfun : (fun p : ℝ × ℝ ↦ deriv (fun z ↦ m (p.1, z)) p.2) =
        fun p ↦ fderiv ℝ m p (0, 1) :=
      funext fun p ↦ (hasDerivAt_snd_of_contDiff hm1C p.1 p.2).deriv
    rw [hfun]; exact hfd_c1.continuous.clm_apply continuous_const
  have hmt_c : Continuous (fun p : ℝ × ℝ ↦ deriv (fun r ↦ m (r, p.2)) p.1) := by
    have hfun : (fun p : ℝ × ℝ ↦ deriv (fun r ↦ m (r, p.2)) p.1) =
        fun p ↦ fderiv ℝ m p (1, 0) :=
      funext fun p ↦ (hasDerivAt_fst_of_contDiff hm1C p.1 p.2).deriv
    rw [hfun]; exact hfd_c1.continuous.clm_apply continuous_const
  have hmxt_c : Continuous (fun p : ℝ × ℝ ↦
      deriv (fun r ↦ deriv (fun z ↦ m (r, z)) p.2) p.1) := by
    have hfun : (fun p : ℝ × ℝ ↦ deriv (fun r ↦ deriv (fun z ↦ m (r, z)) p.2) p.1) =
        fun p ↦ fderiv ℝ (fderiv ℝ m) p (1, 0) (0, 1) :=
      funext fun p ↦ (hasDerivAt_fst_snd_of_contDiff_two hm p.1 p.2).deriv
    rw [hfun]
    exact ((hfd_c1.fderiv_right (m := 0) (by norm_num)).continuous.clm_apply
      continuous_const).clm_apply continuous_const
  let Φ : ℝ → ℝ → ℝ := fun s x ↦
    ε * (deriv (fun z ↦ m (s, z)) x ⬝ᵥ deriv (fun z ↦ m (s, z)) x) +
      q * (m (s, x) 1 ^ 2 + m (s, x) 2 ^ 2) - 2 * (he x ⬝ᵥ m (s, x))
  let Φ' : ℝ → ℝ → ℝ := fun s x ↦
    2 * (ε * (deriv (fun r ↦ deriv (fun z ↦ m (r, z)) x) s ⬝ᵥ deriv (fun z ↦ m (s, z)) x) +
      q * (m (s, x) 1 * deriv (fun r ↦ m (r, x)) s 1 +
        m (s, x) 2 * deriv (fun r ↦ m (r, x)) s 2) -
      he x ⬝ᵥ deriv (fun r ↦ m (r, x)) s)
  have hΦ_d : ∀ s x, HasDerivAt (fun r ↦ Φ r x) (Φ' s x) s := fun s x ↦ by
    have hd1 : HasDerivAt (fun r ↦ deriv (fun z ↦ m (r, z)) x)
        (deriv (fun r ↦ deriv (fun z ↦ m (r, z)) x) s) s := by
      have hds := hasDerivAt_fst_snd_of_contDiff_two hm s x
      rwa [← hds.deriv] at hds
    have hd2 : HasDerivAt (fun r ↦ m (r, x)) (deriv (fun r ↦ m (r, x)) s) s := by
      have hds := hasDerivAt_fst_of_contDiff hm1C s x
      rwa [← hds.deriv] at hds
    have hdot1 := (hasDerivAt_dotProduct hd1 hd1).const_mul ε
    have hsq := ((HasDerivAt.pow (hasDerivAt_pi.1 hd2 1) 2).add
      (HasDerivAt.pow (hasDerivAt_pi.1 hd2 2) 2)).const_mul q
    have hdot2 := (hasDerivAt_dotProduct (hasDerivAt_const s (he x)) hd2).const_mul 2
    convert (hdot1.add hsq).sub hdot2 using 1
    simp only [Φ', dotProduct, Fin.sum_univ_three, Pi.zero_apply]
    ring
  have hhe_c : ContinuousOn (fun p : ℝ × ℝ ↦ he p.2) (Set.univ ×ˢ [[(0 : ℝ), 1]]) :=
    (Set.uIcc_of_le (zero_le_one' ℝ) ▸ hhe).comp continuousOn_snd fun _ hx ↦ hx.2
  have hdot_c : ∀ (u v : ℝ × ℝ → Fin 3 → ℝ), ContinuousOn u (Set.univ ×ˢ [[(0 : ℝ), 1]]) →
      ContinuousOn v (Set.univ ×ˢ [[(0 : ℝ), 1]]) →
      ContinuousOn (fun p ↦ u p ⬝ᵥ v p) (Set.univ ×ˢ [[(0 : ℝ), 1]]) := fun u v hu hv ↦ by
    simp_rw [dotProduct, Fin.sum_univ_three]
    have hu0 := continuousOn_pi.1 hu 0; have hv0 := continuousOn_pi.1 hv 0
    have hu1 := continuousOn_pi.1 hu 1; have hv1 := continuousOn_pi.1 hv 1
    have hu2 := continuousOn_pi.1 hu 2; have hv2 := continuousOn_pi.1 hv 2
    exact ((hu0.fun_mul hv0).fun_add (hu1.fun_mul hv1)).fun_add (hu2.fun_mul hv2)
  have hm_c : Continuous m := hm1C.continuous
  have hΦ_c : ContinuousOn Φ.uncurry (Set.univ ×ˢ [[(0 : ℝ), 1]]) :=
    ((continuousOn_const.fun_mul (hdot_c _ _ hmx_c.continuousOn hmx_c.continuousOn)).fun_add
      (continuousOn_const.fun_mul
        ((((continuous_apply 1).comp hm_c).pow 2).fun_add
          (((continuous_apply 2).comp hm_c).pow 2)).continuousOn)).fun_sub
      (continuousOn_const.fun_mul (hdot_c _ _ hhe_c hm_c.continuousOn))
  have hΦ'_c : ContinuousOn Φ'.uncurry (Set.univ ×ˢ [[(0 : ℝ), 1]]) :=
    continuousOn_const.fun_mul
      (((continuousOn_const.fun_mul (hdot_c _ _ hmxt_c.continuousOn hmx_c.continuousOn)).fun_add
        (continuousOn_const.fun_mul
          ((((continuous_apply 1).comp hm_c).fun_mul ((continuous_apply 1).comp hmt_c)).fun_add
          (((continuous_apply 2).comp hm_c).fun_mul
            ((continuous_apply 2).comp hmt_c))).continuousOn)).fun_sub
        (hdot_c _ _ hhe_c hmt_c.continuousOn))
  have hd_int := hasDerivAt_intervalIntegral_of_continuousOn (t := t) hΦ_c hΦ'_c hΦ_d
  have hm_t_c1 : ContDiff ℝ 1 (fun x ↦ deriv (fun s ↦ m (s, x)) t) := by
    have hfun : (fun x ↦ deriv (fun s ↦ m (s, x)) t) = fun x ↦ fderiv ℝ m (t, x) (1, 0) :=
      funext fun x ↦ (hasDerivAt_fst_of_contDiff hm1C t x).deriv
    rw [hfun]
    exact (hfd_c1.comp (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const
  have hm_c2 : ContDiff ℝ 2 (fun x ↦ m (t, x)) := hm.comp (contDiff_const.prodMk contDiff_id)
  have hibp := integral_dotProduct_deriv_deriv_eq_neg_of_neumann hm_c2 hm_t_c1 hm0 hm1
  have hmxt_eq : ∀ x, deriv (fun r ↦ deriv (fun z ↦ m (r, z)) x) t ⬝ᵥ deriv (fun z ↦ m (t, z)) x =
      deriv (fun z ↦ m (t, z)) x ⬝ᵥ deriv (fun x' ↦ deriv (fun s ↦ m (s, x')) t) x := fun x ↦ by
    rw [mixed_deriv_comm_of_contDiff_two hm t x, dotProduct_comm]
  have hibp' : ∫ x in (0 : ℝ)..1,
      deriv (fun r ↦ deriv (fun z ↦ m (r, z)) x) t ⬝ᵥ deriv (fun z ↦ m (t, z)) x =
      -∫ x in (0 : ℝ)..1,
        deriv (fun s ↦ m (s, x)) t ⬝ᵥ deriv (fun y ↦ deriv (fun z ↦ m (t, z)) y) x := by
    simp_rw [hmxt_eq]
    exact neg_eq_iff_eq_neg.mp hibp.symm
  have hPhi'_eq : (μ₀ * Ms ^ 2 / 2) * ∫ x in (0 : ℝ)..1, Φ' t x =
      μ₀ * Ms ^ 2 * ∫ x in (0 : ℝ)..1,
        deriv (fun s ↦ m (s, x)) t ⬝ᵥ
          (-uniaxialEffectiveField ε q
            (deriv (fun y ↦ deriv (fun z ↦ m (t, z)) y) x) 0 (he x) (m (t, x))) := by
    let g1 : ℝ → ℝ := fun x ↦
      ε * (deriv (fun r ↦ deriv (fun z ↦ m (r, z)) x) t ⬝ᵥ deriv (fun z ↦ m (t, z)) x)
    let g2 : ℝ → ℝ := fun x ↦
      deriv (fun s ↦ m (s, x)) t ⬝ᵥ (q • ![0, m (t, x) 1, m (t, x) 2] - he x)
    have hdot1D : ∀ {s : Set ℝ} (u v : ℝ → Fin 3 → ℝ), ContinuousOn u s →
        ContinuousOn v s → ContinuousOn (fun x ↦ u x ⬝ᵥ v x) s :=
      fun {s} u v hu hv ↦ by
        simp_rw [dotProduct, Fin.sum_univ_three]
        have hu0 := continuousOn_pi.1 hu 0; have hv0 := continuousOn_pi.1 hv 0
        have hu1 := continuousOn_pi.1 hu 1; have hv1 := continuousOn_pi.1 hv 1
        have hu2 := continuousOn_pi.1 hu 2; have hv2 := continuousOn_pi.1 hv 2
        exact ((hu0.fun_mul hv0).fun_add (hu1.fun_mul hv1)).fun_add (hu2.fun_mul hv2)
    have hmxt_x : Continuous (fun x ↦ deriv (fun r ↦ deriv (fun z ↦ m (r, z)) x) t) :=
      hmxt_c.comp (continuous_const.prodMk continuous_id)
    have hmx_x : Continuous (fun x ↦ deriv (fun z ↦ m (t, z)) x) :=
      hmx_c.comp (continuous_const.prodMk continuous_id)
    have hg1_c : ContinuousOn g1 [[(0 : ℝ), 1]] :=
      continuousOn_const.fun_mul (hdot1D _ _ hmxt_x.continuousOn hmx_x.continuousOn)
    have hhe1 : ContinuousOn he [[(0 : ℝ), 1]] := Set.uIcc_of_le (zero_le_one' ℝ) ▸ hhe
    have hg2_c : ContinuousOn g2 [[(0 : ℝ), 1]] := by
      have hfun : g2 = fun x ↦
          q * (m (t, x) 1 * deriv (fun s ↦ m (s, x)) t 1 +
            m (t, x) 2 * deriv (fun s ↦ m (s, x)) t 2) -
          he x ⬝ᵥ deriv (fun s ↦ m (s, x)) t := by
        ext x; simp [g2, dotProduct, Fin.sum_univ_three]; ring
      rw [hfun]
      have hm1_c : Continuous (fun x ↦ m (t, x) 1) :=
        continuous_pi_iff.1 hm_c2.continuous 1
      have hm2_c : Continuous (fun x ↦ m (t, x) 2) :=
        continuous_pi_iff.1 hm_c2.continuous 2
      have hmt1_c : Continuous (fun x ↦ deriv (fun s ↦ m (s, x)) t 1) :=
        continuous_pi_iff.1 hm_t_c1.continuous 1
      have hmt2_c : Continuous (fun x ↦ deriv (fun s ↦ m (s, x)) t 2) :=
        continuous_pi_iff.1 hm_t_c1.continuous 2
      exact (continuousOn_const.fun_mul
        ((hm1_c.fun_mul hmt1_c).fun_add (hm2_c.fun_mul hmt2_c)).continuousOn).fun_sub
        (hdot1D _ _ hhe1 hm_t_c1.continuous.continuousOn)
    have hsplit : (fun x ↦ Φ' t x) = fun x ↦ 2 * (g1 x + g2 x) := by
      ext x
      simp only [Φ', g1, g2, dotProduct, Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hmxx_c : Continuous (fun x ↦
        deriv (fun s ↦ m (s, x)) t ⬝ᵥ (ε • deriv (fun y ↦ deriv (fun z ↦ m (t, z)) y) x)) := by
      have hmx1 : Continuous (deriv (fun y ↦ deriv (fun z ↦ m (t, z)) y)) :=
        (contDiff_succ_iff_deriv (n := 1).mp hm_c2).2.2.continuous_deriv (by norm_num)
      have heps : Continuous (fun x ↦ ε • deriv (fun y ↦ deriv (fun z ↦ m (t, z)) y) x) :=
        (continuous_const (y := ε)).smul hmx1
      rw [← continuousOn_univ]
      exact hdot1D _ _ hm_t_c1.continuous.continuousOn heps.continuousOn
    have hg1_int : ∫ x in (0 : ℝ)..1, g1 x = -∫ x in (0 : ℝ)..1,
        deriv (fun s ↦ m (s, x)) t ⬝ᵥ (ε • deriv (fun y ↦ deriv (fun z ↦ m (t, z)) y) x) := by
      simp only [g1, intervalIntegral.integral_const_mul, dotProduct_smul, smul_eq_mul, hibp']
      ring
    have hmxx_neg_int : IntervalIntegrable
        (fun x ↦ -(deriv (fun s ↦ m (s, x)) t ⬝ᵥ ε • deriv (fun y ↦ deriv (fun z ↦ m (t, z)) y) x))
        volume 0 1 :=
      (hmxx_c.intervalIntegrable 0 1).neg
    rw [hsplit, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hg1_c.intervalIntegrable hg2_c.intervalIntegrable, hg1_int,
      ← intervalIntegral.integral_neg,
      ← intervalIntegral.integral_add hmxx_neg_int hg2_c.intervalIntegrable]
    have hcongr : ∫ x in (0 : ℝ)..1,
        (-(deriv (fun s ↦ m (s, x)) t ⬝ᵥ (ε • deriv (fun y ↦ deriv (fun z ↦ m (t, z)) y) x)) +
          g2 x) =
        ∫ x in (0 : ℝ)..1, deriv (fun s ↦ m (s, x)) t ⬝ᵥ
          (-uniaxialEffectiveField ε q
            (deriv (fun y ↦ deriv (fun z ↦ m (t, z)) y) x) 0 (he x) (m (t, x))) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [← dotProduct_neg, ← dotProduct_add]
      congr 1; rw [uniaxialEffectiveField_def]; ext k
      fin_cases k <;> simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, add_zero] <;> ring
    rw [hcongr]; ring
  dsimp only [Φ] at hd_int
  have hd_scaled := hd_int.const_mul (μ₀ * Ms ^ 2 / 2)
  rw [hPhi'_eq] at hd_scaled
  simpa only [gibbsFreeEnergy1D_def] using hd_scaled

/-- **1D Neumann-domain Gibbs free energy dissipation law**: if `m(t, x)` solves the 1D LLG
equation on `[0, 1]` with homogeneous Neumann boundary conditions, then
`d/dt E_1D = -μ₀ Ms² α ∫_0^1 |m × h_eff|² dx`. -/
theorem hasDerivAt_gibbsFreeEnergy1D_of_llg (α μ₀ Ms ε q : ℝ)
    {he : ℝ → (Fin 3 → ℝ)} (hhe : ContinuousOn he (Set.Icc (0 : ℝ) 1))
    {m : ℝ × ℝ → (Fin 3 → ℝ)} (hm : ContDiff ℝ 2 m) (t : ℝ)
    (hm0 : ∀ k : Fin 3, deriv (fun x ↦ m (t, x) k) 0 = 0)
    (hm1 : ∀ k : Fin 3, deriv (fun x ↦ m (t, x) k) 1 = 0)
    (hllg : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      deriv (fun s ↦ m (s, x)) t =
        llgEffectiveRHS α
          (uniaxialEffectiveField ε q (deriv (fun y ↦ deriv (fun z ↦ m (t, z)) y) x)
            0 (he x) (m (t, x)))
          (m (t, x))) :
    let m_xx : ℝ → (Fin 3 → ℝ) := fun x ↦ deriv (fun y ↦ deriv (fun z ↦ m (t, z)) y) x
    let hEff : ℝ → (Fin 3 → ℝ) := fun x ↦
      uniaxialEffectiveField ε q (m_xx x) 0 (he x) (m (t, x))
    HasDerivAt (fun s ↦ gibbsFreeEnergy1D μ₀ Ms ε q he (fun x ↦ m (s, x)))
      (-(μ₀ * Ms ^ 2 * α) * ∫ x in (0 : ℝ)..1, (m (t, x) ⨯₃ hEff x) ⬝ᵥ (m (t, x) ⨯₃ hEff x)) t := by
  dsimp only
  refine (hasDerivAt_gibbsFreeEnergy1D_of_neumann μ₀ Ms ε q hhe hm t hm0 hm1).congr_deriv ?_
  have hint :
      ∫ x in (0 : ℝ)..1,
        deriv (fun s ↦ m (s, x)) t ⬝ᵥ
          (-uniaxialEffectiveField ε q (deriv (fun y ↦ deriv (fun z ↦ m (t, z)) y) x)
            0 (he x) (m (t, x))) =
      -α * ∫ x in (0 : ℝ)..1,
        (m (t, x) ⨯₃
          uniaxialEffectiveField ε q (deriv (fun y ↦ deriv (fun z ↦ m (t, z)) y) x)
            0 (he x) (m (t, x))) ⬝ᵥ
        (m (t, x) ⨯₃
          uniaxialEffectiveField ε q (deriv (fun y ↦ deriv (fun z ↦ m (t, z)) y) x)
            0 (he x) (m (t, x))) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := Set.uIcc_of_le (zero_le_one' ℝ) ▸ hx
    rw [hllg x hxIcc, dotProduct_neg, dotProduct_comm, dotProduct_llgEffectiveRHS_self]
    ring
  rw [hint]; ring

/-- **1D Gibbs free energy monotonicity**: for `μ₀ ≥ 0` and `α ≥ 0`, any global `C²` 1D LLG
solution with homogeneous Neumann boundary conditions has non-increasing Gibbs free energy. -/
theorem gibbsFreeEnergy1D_antitone_of_llg {α μ₀ Ms ε q : ℝ} (hμ₀ : 0 ≤ μ₀) (hα : 0 ≤ α)
    {he : ℝ → (Fin 3 → ℝ)} (hhe : ContinuousOn he (Set.Icc (0 : ℝ) 1))
    {m : ℝ × ℝ → (Fin 3 → ℝ)} (hm : ContDiff ℝ 2 m)
    (hm0 : ∀ t, ∀ k : Fin 3, deriv (fun x ↦ m (t, x) k) 0 = 0)
    (hm1 : ∀ t, ∀ k : Fin 3, deriv (fun x ↦ m (t, x) k) 1 = 0)
    (hllg : ∀ t, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      deriv (fun s ↦ m (s, x)) t =
        llgEffectiveRHS α
          (uniaxialEffectiveField ε q (deriv (fun y ↦ deriv (fun z ↦ m (t, z)) y) x)
            0 (he x) (m (t, x)))
          (m (t, x))) :
    Antitone (fun t ↦ gibbsFreeEnergy1D μ₀ Ms ε q he (fun x ↦ m (t, x))) := by
  refine antitone_of_deriv_nonpos (fun t ↦ (hasDerivAt_gibbsFreeEnergy1D_of_llg α μ₀ Ms ε q
    hhe hm t (hm0 t) (hm1 t) (hllg t)).differentiableAt) fun t ↦ ?_
  rw [(hasDerivAt_gibbsFreeEnergy1D_of_llg α μ₀ Ms ε q hhe hm t (hm0 t) (hm1 t) (hllg t)).deriv]
  have hint_nn : 0 ≤ ∫ x in (0 : ℝ)..1,
      (m (t, x) ⨯₃
        uniaxialEffectiveField ε q (deriv (fun y ↦ deriv (fun z ↦ m (t, z)) y) x)
          0 (he x) (m (t, x))) ⬝ᵥ
      (m (t, x) ⨯₃
        uniaxialEffectiveField ε q (deriv (fun y ↦ deriv (fun z ↦ m (t, z)) y) x)
          0 (he x) (m (t, x))) :=
    intervalIntegral.integral_nonneg (zero_le_one' ℝ) fun x _ ↦
      Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _
  have hcoef : 0 ≤ μ₀ * Ms ^ 2 * α := mul_nonneg (mul_nonneg hμ₀ (sq_nonneg Ms)) hα
  nlinarith

end Papers.arxiv_2602_10689
end
