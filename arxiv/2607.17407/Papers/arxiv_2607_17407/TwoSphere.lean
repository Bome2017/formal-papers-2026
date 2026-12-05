module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Azuaje, Juan Carlos Marrero, Edith
   Padrón, "Fouling maps and polynomial first integrals from symmetric tensor fields",
   arXiv:2607.17407 (v2), https://arxiv.org/abs/2607.17407. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17407.MechanicalPolynomial
public import PaperLib.Geometry.Sphere.ColatitudeChart
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Spherical Coordinates, Round Metric, and Connection Calculus on `U_S2 ⊂ S²`

This module sets up the coordinate chart, round metric pullback, Levi-Civita connection,
Christoffel symbols, covariant derivatives of coordinate `1`-forms, and mechanical Hamiltonian for
Section 6 (`\label{sec5}`, lines 1227–1265) of `ReebCosy.tex` (`arXiv:2607.17407v2`). Degree 1–3
fouling characterizations live in `Papers/arxiv_2607_17407/TwoSphereSystems.lean`, and Examples
6.1–6.2 live in `TwoSphereExamples.lean` and `TwoSphereExample62.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_17407

open Bundle Filter Function Metric Set Manifold TauCeti VectorField
open SmoothForm (degreeOneEquiv degreeOneEquiv_mextDeriv_ofFunction evalVectorField
  evalVectorField_apply degreeOneEquiv_apply_apply_vec isClosed_iff_mextDerivₗ_eq_zero
  isClosed_mextDerivₗ)
open ContravariantTensor (ext_evalForms isSymmetric_iff isSymmetric_iff_evalForms)
open Geometry.Sphere
open scoped ContDiff Manifold Topology

local instance instFactFinrankEuclideanSpaceThree :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-! ### Spherical coordinate chart, round metric pullback, and coordinate calculus -/

/-- Open spherical coordinate chart `U_S2 = {(θ, φ) ∈ ℝ × ℝ | 0 < θ ∧ θ < π}` on `S²`. -/
def U_S2 : TopologicalSpace.Opens (ℝ × ℝ) :=
  ⟨{p : ℝ × ℝ | 0 < p.1 ∧ p.1 < Real.pi}, isOpen_Ioo.preimage continuous_fst⟩

theorem mem_U_S2_iff (p : ℝ × ℝ) : p ∈ U_S2 ↔ 0 < p.1 ∧ p.1 < Real.pi := by rfl

theorem sin_pos_of_mem_U_S2 (q : U_S2) : 0 < Real.sin q.1.1 :=
  Real.sin_pos_of_pos_of_lt_pi q.2.1 q.2.2

theorem sin_ne_zero_of_mem_U_S2 (q : U_S2) : Real.sin q.1.1 ≠ 0 :=
  (sin_pos_of_mem_U_S2 q).ne'

/-- Ambient Euclidean colatitude parameterization `(θ, φ) ↦ colatUnitRadial θ φ` in `ℝ³`. -/
def colatEmbed (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm (colatUnitRadial p.1 p.2)

private theorem norm_colatEmbed (p : ℝ × ℝ) : ‖colatEmbed p‖ = 1 := by
  have hsq : ‖colatEmbed p‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [colatEmbed, dotProduct, Fin.sum_univ_three, sq] using
      colatUnitRadial_dot_self p.1 p.2
  nlinarith [norm_nonneg (colatEmbed p)]

private theorem contDiff_colatEmbed : ContDiff ℝ ω colatEmbed := by
  have hcomp : ContDiff ℝ ω (fun p : ℝ × ℝ ↦ colatUnitRadial p.1 p.2) := by
    rw [contDiff_pi]
    intro i; fin_cases i
    · exact (Real.contDiff_sin.comp contDiff_fst).mul (Real.contDiff_cos.comp contDiff_snd)
    · exact (Real.contDiff_sin.comp contDiff_fst).mul (Real.contDiff_sin.comp contDiff_snd)
    · exact Real.contDiff_cos.comp contDiff_fst
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp hcomp

private theorem hasFDerivAt_colatEmbed (p : ℝ × ℝ) :
    HasFDerivAt colatEmbed
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
          ((EuclideanSpace.equiv (Fin 3) ℝ).symm (colatUnitTheta p.1 p.2)) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (Real.sin p.1 • (EuclideanSpace.equiv (Fin 3) ℝ).symm (colatUnitPhi p.2))) p := by
  let e := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  have hpi : HasFDerivAt (fun x : ℝ × ℝ ↦ colatUnitRadial x.1 x.2)
      (ContinuousLinearMap.pi fun i : Fin 3 ↦
        (colatUnitTheta p.1 p.2 i) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (Real.sin p.1 * colatUnitPhi p.2 i) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    rw [hasFDerivAt_pi]
    intro i
    have ht' := (Real.hasDerivAt_sin p.1).hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
    have hc' := (Real.hasDerivAt_cos p.1).hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
    have hp1 := (Real.hasDerivAt_cos p.2).hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
    have hp2 := (Real.hasDerivAt_sin p.2).hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
    fin_cases i
    · refine ((ht'.mul hp1).congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall
        fun _ ↦ by simp [colatUnitRadial_def])
      apply ContinuousLinearMap.ext; rintro ⟨u₁, u₂⟩
      simp [colatUnitTheta_def, colatUnitPhi_def, -colatUnitPhi_eq_unitTangentPhi]; ring
    · refine ((ht'.mul hp2).congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall
        fun _ ↦ by simp [colatUnitRadial_def])
      apply ContinuousLinearMap.ext; rintro ⟨u₁, u₂⟩
      simp [colatUnitTheta_def, colatUnitPhi_def, -colatUnitPhi_eq_unitTangentPhi]; ring
    · refine (hc'.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall
        fun _ ↦ by simp [colatUnitRadial_def])
      apply ContinuousLinearMap.ext; rintro ⟨u₁, u₂⟩
      simp [colatUnitTheta_def, colatUnitPhi_def, -colatUnitPhi_eq_unitTangentPhi]; ring
  refine (e.hasFDerivAt.comp p hpi).congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨u₁, u₂⟩
  apply PiLp.ext; intro i; fin_cases i <;>
    simp [e, colatUnitTheta_def, colatUnitPhi_def, -colatUnitPhi_eq_unitTangentPhi] <;> ring

/-- Smooth immersion `ι_S2 : U_S2 → S² ⊂ ℝ³` given by colatitude-azimuthal coordinates. -/
def ι_S2 : U_S2 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  Set.codRestrict (colatEmbed ∘ Subtype.val) (Metric.sphere 0 1) fun q ↦
    mem_sphere_zero_iff_norm.mpr (norm_colatEmbed q.1)

theorem contMDiff_ι_S2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ω ι_S2 :=
  (contDiff_colatEmbed.contMDiff.comp contMDiff_subtype_val).codRestrict_sphere _

theorem mfderiv_coe_ι_S2_apply (q : U_S2) (u : TangentSpace 𝓘(ℝ, ℝ × ℝ) q) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) ∘ ι_S2)
        q u =
      u.1 • (EuclideanSpace.equiv (Fin 3) ℝ).symm (colatUnitTheta q.1.1 q.1.2) +
        (u.2 * Real.sin q.1.1) • (EuclideanSpace.equiv (Fin 3) ℝ).symm (colatUnitPhi q.1.2) := by
  have hcomp : (((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) ∘
      ι_S2) = colatEmbed ∘ Subtype.val := rfl
  rw [hcomp, TauCeti.Manifold.mfderiv_comp_subtype_val_apply, mfderiv_eq_fderiv,
    (hasFDerivAt_colatEmbed q.1).fderiv]
  change u.1 • (EuclideanSpace.equiv (Fin 3) ℝ).symm (colatUnitTheta q.1.1 q.1.2) +
      u.2 • (Real.sin q.1.1 • (EuclideanSpace.equiv (Fin 3) ℝ).symm (colatUnitPhi q.1.2)) = _
  rw [smul_smul, mul_comm u.2]

private theorem inner_colat_theta_self (q : U_S2) :
    inner ℝ ((EuclideanSpace.equiv (Fin 3) ℝ).symm (colatUnitTheta q.1.1 q.1.2))
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm (colatUnitTheta q.1.1 q.1.2)) = 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  exact colatUnitTheta_dot_self q.1.1 q.1.2

private theorem inner_colat_phi_self (q : U_S2) :
    inner ℝ ((EuclideanSpace.equiv (Fin 3) ℝ).symm (colatUnitPhi q.1.2))
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm (colatUnitPhi q.1.2)) = 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  exact colatUnitPhi_dot_self q.1.2

private theorem inner_colat_theta_phi (q : U_S2) :
    inner ℝ ((EuclideanSpace.equiv (Fin 3) ℝ).symm (colatUnitTheta q.1.1 q.1.2))
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm (colatUnitPhi q.1.2)) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  exact colatUnitTheta_dot_colatUnitPhi q.1.1 q.1.2

private theorem inner_colat_phi_theta (q : U_S2) :
    inner ℝ ((EuclideanSpace.equiv (Fin 3) ℝ).symm (colatUnitPhi q.1.2))
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm (colatUnitTheta q.1.1 q.1.2)) = 0 := by
  rw [real_inner_comm]; exact inner_colat_theta_phi q

theorem injective_mfderiv_ι_S2 (q : U_S2) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ι_S2 q) := by
  intro u v huv
  have h1 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) ∘ ι_S2)
      q u =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) ∘ ι_S2)
      q v := by
    have hd1 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
        (ι_S2 q) := (contMDiff_coe_sphere (m := 1) (ι_S2 q)).mdifferentiableAt one_ne_zero
    have hd2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ι_S2 q :=
      contMDiff_ι_S2.mdifferentiableAt (by simp)
    rw [mfderiv_comp q hd1 hd2, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, huv]
  rw [mfderiv_coe_ι_S2_apply, mfderiv_coe_ι_S2_apply] at h1
  let eθ := (EuclideanSpace.equiv (Fin 3) ℝ).symm (colatUnitTheta q.1.1 q.1.2)
  let eφ := (EuclideanSpace.equiv (Fin 3) ℝ).symm (colatUnitPhi q.1.2)
  have i1 := congrArg (inner ℝ · eθ) h1
  have i2 := congrArg (inner ℝ · eφ) h1
  simp only [inner_add_left, real_inner_smul_left, eθ, eφ, inner_colat_theta_self,
    inner_colat_phi_self, inner_colat_theta_phi, inner_colat_phi_theta, mul_one, mul_zero,
    add_zero, zero_add] at i1 i2
  exact Prod.ext i1 (mul_right_cancel₀ (sin_ne_zero_of_mem_U_S2 q) i2)

/-- Smooth pullback Riemannian metric on `U_S2` induced by `ι_S2 : U_S2 → S²`. -/
def g_S2_riem :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℝ × ℝ) ∞ (ℝ × ℝ)
      (fun q : U_S2 ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ) q) :=
  ((TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin 3))).ofLE le_top).pullback ι_S2
    (contMDiff_ι_S2.of_le (by simp)) injective_mfderiv_ι_S2

/-- Canonical smooth nondegenerate metric `g_S2 = dθ² + sin² θ dφ²` on `U_S2`. -/
def g_S2 : Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ)) (M := U_S2) :=
  g_S2_riem.toNondegenerateMetric

/-- Coordinate formula `g_S2(θ, φ)(u, v) = u₁ v₁ + sin² θ · u₂ v₂` (`ReebCosy.tex`, line 1231). -/
@[simp]
theorem g_S2_apply (q : U_S2) (u v : TangentSpace 𝓘(ℝ, ℝ × ℝ) q) :
    g_S2 q u v = u.1 * v.1 + Real.sin q.1.1 ^ 2 * u.2 * v.2 := by
  rw [g_S2, Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply, g_S2_riem,
    Bundle.ContMDiffRiemannianMetric.pullback_inner, Bundle.ContMDiffRiemannianMetric.ofLE_inner,
    TauCeti.sphereRoundMetric_inner]
  have hd1 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
      (ι_S2 q) := (contMDiff_coe_sphere (m := 1) (ι_S2 q)).mdifferentiableAt one_ne_zero
  have hd2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ι_S2 q :=
    contMDiff_ι_S2.mdifferentiableAt (by simp)
  have hchain (w : TangentSpace 𝓘(ℝ, ℝ × ℝ) q) :
      mvfderiv (𝓡 2)
          ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
          (ι_S2 q) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ι_S2 q w) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) ∘
            ι_S2) q w := by
    rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_comp q hd1 hd2, ContinuousLinearMap.comp_apply]
  rw [hchain u, hchain v, mfderiv_coe_ι_S2_apply, mfderiv_coe_ι_S2_apply]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_colat_theta_self, inner_colat_phi_self, inner_colat_theta_phi, inner_colat_phi_theta]
  ring

/-- Smooth coordinate function `θ : U_S2 → ℝ`. -/
def θ_coord : C^∞⟮𝓘(ℝ, ℝ × ℝ), U_S2; ℝ⟯ :=
  ⟨fun q ↦ q.1.1, contDiff_fst.contMDiff.comp contMDiff_subtype_val⟩

/-- Smooth coordinate function `φ : U_S2 → ℝ`. -/
def φ_coord : C^∞⟮𝓘(ℝ, ℝ × ℝ), U_S2; ℝ⟯ :=
  ⟨fun q ↦ q.1.2, contDiff_snd.contMDiff.comp contMDiff_subtype_val⟩

/-- Smooth function `sin² θ : U_S2 → ℝ`. -/
def sinSq : C^∞⟮𝓘(ℝ, ℝ × ℝ), U_S2; ℝ⟯ :=
  ⟨fun q ↦ Real.sin q.1.1 ^ 2, (Real.contDiff_sin.pow 2).contMDiff.comp
    (contDiff_fst.contMDiff.comp contMDiff_subtype_val)⟩

/-- Smooth reciprocal `1 / sin² θ : U_S2 → ℝ` (well-defined since `sin θ > 0` on `U_S2`). -/
def invSinSq : C^∞⟮𝓘(ℝ, ℝ × ℝ), U_S2; ℝ⟯ :=
  ⟨fun q ↦ (Real.sin q.1.1 ^ 2)⁻¹, fun q ↦
    (sinSq.contMDiff q).inv₀ (pow_ne_zero 2 (sin_ne_zero_of_mem_U_S2 q))⟩

@[simp] theorem θ_coord_apply (q : U_S2) : θ_coord q = q.1.1 := by rfl
@[simp] theorem φ_coord_apply (q : U_S2) : φ_coord q = q.1.2 := by rfl
@[simp] theorem sinSq_apply (q : U_S2) : sinSq q = Real.sin q.1.1 ^ 2 := by rfl
@[simp] theorem invSinSq_apply (q : U_S2) : invSinSq q = (Real.sin q.1.1 ^ 2)⁻¹ := by rfl

/-- Coordinate `1`-form `dθ` on `U_S2`. -/
def dθ : SmoothForm 𝓘(ℝ, ℝ × ℝ) U_S2 ℝ 1 :=
  mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 0 (SmoothForm.ofFunction θ_coord)

/-- Coordinate `1`-form `dφ` on `U_S2`. -/
def dφ : SmoothForm 𝓘(ℝ, ℝ × ℝ) U_S2 ℝ 1 :=
  mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 0 (SmoothForm.ofFunction φ_coord)

theorem degreeOneEquiv_dθ (q : U_S2) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) q) :
    degreeOneEquiv dθ q v = v.1 := by
  rw [dθ, degreeOneEquiv_mextDeriv_ofFunction, mvfderiv_apply_eq_mfderiv_apply,
    show ⇑θ_coord = Prod.fst ∘ Subtype.val from rfl,
    TauCeti.Manifold.mfderiv_comp_subtype_val_apply, mfderiv_eq_fderiv,
    (hasFDerivAt_fst (𝕜 := ℝ) (p := q.1)).fderiv]
  rfl

theorem degreeOneEquiv_dφ (q : U_S2) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) q) :
    degreeOneEquiv dφ q v = v.2 := by
  rw [dφ, degreeOneEquiv_mextDeriv_ofFunction, mvfderiv_apply_eq_mfderiv_apply,
    show ⇑φ_coord = Prod.snd ∘ Subtype.val from rfl,
    TauCeti.Manifold.mfderiv_comp_subtype_val_apply, mfderiv_eq_fderiv,
    (hasFDerivAt_snd (𝕜 := ℝ) (p := q.1)).fderiv]
  rfl

@[simp] theorem dθ_apply_vec (q : U_S2) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) q) :
    dθ.1 q ![v] = v.1 := by
  rw [← degreeOneEquiv_apply_apply_vec, degreeOneEquiv_dθ]

@[simp] theorem dφ_apply_vec (q : U_S2) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) q) :
    dφ.1 q ![v] = v.2 := by
  rw [← degreeOneEquiv_apply_apply_vec, degreeOneEquiv_dφ]

/-- Coordinate vector field `∂_θ := ♯(dθ)` on `U_S2`. -/
def dθ_vf : Cₛ^∞⟮𝓘(ℝ, ℝ × ℝ); ℝ × ℝ, (TangentSpace 𝓘(ℝ, ℝ × ℝ) : U_S2 → Type _)⟯ :=
  sharpOneForm g_S2 dθ

/-- Coordinate vector field `∂_φ := sin² θ • ♯(dφ)` on `U_S2`. -/
def dφ_vf : Cₛ^∞⟮𝓘(ℝ, ℝ × ℝ); ℝ × ℝ, (TangentSpace 𝓘(ℝ, ℝ × ℝ) : U_S2 → Type _)⟯ :=
  sinSq • sharpOneForm g_S2 dφ

theorem dθ_vf_apply (q : U_S2) : (dθ_vf q : ℝ × ℝ) = (1, 0) := by
  let eθ : TangentSpace 𝓘(ℝ, ℝ × ℝ) q := (1, 0)
  let eφ : TangentSpace 𝓘(ℝ, ℝ × ℝ) q := (0, 1)
  have hg (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) q) : g_S2 q (dθ_vf q) v = v.1 := by
    have h := DFunLike.congr_fun (degreeOneEquiv_flatVectorField g_S2 dθ_vf q) v
    rw [show flatVectorField g_S2 dθ_vf = dθ from flatVectorField_sharpOneForm g_S2 dθ,
      degreeOneEquiv_dθ] at h
    exact h.symm
  have h1 := hg eθ; have h2 := hg eφ
  rw [g_S2_apply] at h1 h2
  simp only [eθ, eφ, mul_one, mul_zero, add_zero, zero_add] at h1 h2
  exact Prod.ext h1 ((mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 (sin_ne_zero_of_mem_U_S2 q)))

theorem dφ_vf_apply (q : U_S2) : (dφ_vf q : ℝ × ℝ) = (0, 1) := by
  let eθ : TangentSpace 𝓘(ℝ, ℝ × ℝ) q := (1, 0)
  let eφ : TangentSpace 𝓘(ℝ, ℝ × ℝ) q := (0, 1)
  have hg (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) q) : g_S2 q (sharpOneForm g_S2 dφ q) v = v.2 := by
    have h := DFunLike.congr_fun
      (degreeOneEquiv_flatVectorField g_S2 (sharpOneForm g_S2 dφ) q) v
    rw [flatVectorField_sharpOneForm, degreeOneEquiv_dφ] at h
    exact h.symm
  have h1 := hg eθ; have h2 := hg eφ
  rw [g_S2_apply] at h1 h2
  simp only [eθ, eφ, mul_one, mul_zero, add_zero, zero_add] at h1 h2
  rw [show dφ_vf = sinSq • sharpOneForm g_S2 dφ from rfl, ContMDiffSection.smul_apply, sinSq_apply]
  exact Prod.ext (by change Real.sin q.1.1 ^ 2 * (sharpOneForm g_S2 dφ q).1 = 0; rw [h1, mul_zero])
    h2

@[simp] theorem dθ_vf_fst (q : U_S2) : (dθ_vf q : ℝ × ℝ).1 = 1 := by rw [dθ_vf_apply]
@[simp] theorem dθ_vf_snd (q : U_S2) : (dθ_vf q : ℝ × ℝ).2 = 0 := by rw [dθ_vf_apply]
@[simp] theorem dφ_vf_fst (q : U_S2) : (dφ_vf q : ℝ × ℝ).1 = 0 := by rw [dφ_vf_apply]
@[simp] theorem dφ_vf_snd (q : U_S2) : (dφ_vf q : ℝ × ℝ).2 = 1 := by rw [dφ_vf_apply]

/-- `♯(dθ) = ∂_θ` and `♯(dφ) = (sin² θ)⁻¹ ∂_φ` (`ReebCosy.tex`, line 1246). -/
@[simp] theorem sharpOneForm_dθ : sharpOneForm g_S2 dθ = dθ_vf := by rfl

@[simp] theorem sharpOneForm_dφ : sharpOneForm g_S2 dφ = invSinSq • dφ_vf := by
  ext q
  rw [ContMDiffSection.smul_apply, invSinSq_apply,
    show dφ_vf = sinSq • sharpOneForm g_S2 dφ from rfl, ContMDiffSection.smul_apply, sinSq_apply,
    smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 (sin_ne_zero_of_mem_U_S2 q)), one_smul]

/-- `♭(∂_θ) = dθ` and `♭(∂_φ) = sin² θ dφ` (`ReebCosy.tex`, line 1248). -/
@[simp] theorem flatVectorField_dθ_vf : flatVectorField g_S2 dθ_vf = dθ :=
  flatVectorField_sharpOneForm g_S2 dθ

@[simp] theorem flatVectorField_dφ_vf : flatVectorField g_S2 dφ_vf = sinSq • dφ := by
  rw [show dφ_vf = sinSq • sharpOneForm g_S2 dφ from rfl, flatVectorField_smul_contMDiffMap,
    flatVectorField_sharpOneForm]

@[simp] theorem evalVectorField_dθ_dθ_vf : evalVectorField dθ dθ_vf = 1 := by
  ext q; rw [evalVectorField_apply, degreeOneEquiv_dθ, dθ_vf_fst]; rfl
@[simp] theorem evalVectorField_dθ_dφ_vf : evalVectorField dθ dφ_vf = 0 := by
  ext q; rw [evalVectorField_apply, degreeOneEquiv_dθ, dφ_vf_fst]; rfl
@[simp] theorem evalVectorField_dφ_dθ_vf : evalVectorField dφ dθ_vf = 0 := by
  ext q; rw [evalVectorField_apply, degreeOneEquiv_dφ, dθ_vf_snd]; rfl
@[simp] theorem evalVectorField_dφ_dφ_vf : evalVectorField dφ dφ_vf = 1 := by
  ext q; rw [evalVectorField_apply, degreeOneEquiv_dφ, dφ_vf_snd]; rfl

theorem dθ_ne_dφ : dθ ≠ dφ := fun h ↦ by
  have h1 := congrArg (fun θ ↦ evalVectorField θ dθ_vf ⟨(Real.pi / 2, 0),
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩) h
  simp at h1

theorem tangentSpace_eq_dθ_dφ (q : U_S2) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) q) :
    v = v.1 • dθ_vf q + v.2 • dφ_vf q := by
  apply Prod.ext
  · change v.1 = v.1 * (dθ_vf q).1 + v.2 * (dφ_vf q).1; simp
  · change v.2 = v.1 * (dθ_vf q).2 + v.2 * (dφ_vf q).2; simp

theorem covector_eq_dθ_dφ (q : U_S2) (ξ : TangentSpace 𝓘(ℝ, ℝ × ℝ) q →L[ℝ] ℝ) :
    ξ = ξ (dθ_vf q) • degreeOneEquiv dθ q + ξ (dφ_vf q) • degreeOneEquiv dφ q := by
  apply ContinuousLinearMap.ext; intro v
  conv_lhs => rw [tangentSpace_eq_dθ_dφ q v]
  rw [map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply, degreeOneEquiv_dθ,
    degreeOneEquiv_dφ]
  simp only [smul_eq_mul]; ring

theorem oneForm_eq_dθ_dφ (α : SmoothForm 𝓘(ℝ, ℝ × ℝ) U_S2 ℝ 1) :
    α = (evalVectorField α dθ_vf) • dθ + (evalVectorField α dφ_vf) • dφ := by
  apply degreeOneEquiv.injective; ext q v
  rw [map_add, SmoothForm.degreeOneEquiv_smul_contMDiffMap,
    SmoothForm.degreeOneEquiv_smul_contMDiffMap]
  conv_lhs => rw [covector_eq_dθ_dφ q (degreeOneEquiv α q)]
  simp [evalVectorField_apply]

/-- Coordinate partial derivative `∂_θ f(q) = (df)_q(∂_θ)`. -/
def partialTheta (f : U_S2 → ℝ) (q : U_S2) : ℝ := mvfderiv 𝓘(ℝ, ℝ × ℝ) f q (dθ_vf q)

/-- Coordinate partial derivative `∂_φ f(q) = (df)_q(∂_φ)`. -/
def partialPhi (f : U_S2 → ℝ) (q : U_S2) : ℝ := mvfderiv 𝓘(ℝ, ℝ × ℝ) f q (dφ_vf q)

theorem partialTheta_eq_vectorFieldDerivation (f : C^∞⟮𝓘(ℝ, ℝ × ℝ), U_S2; ℝ⟯) (q : U_S2) :
    partialTheta f q = vectorFieldDerivation dθ_vf f q :=
  (ContMDiffSection.vectorFieldDerivation_apply_apply dθ_vf f q).symm

theorem partialPhi_eq_vectorFieldDerivation (f : C^∞⟮𝓘(ℝ, ℝ × ℝ), U_S2; ℝ⟯) (q : U_S2) :
    partialPhi f q = vectorFieldDerivation dφ_vf f q :=
  (ContMDiffSection.vectorFieldDerivation_apply_apply dφ_vf f q).symm

@[simp] theorem partialTheta_const (c : ℝ) (q : U_S2) : partialTheta (fun _ ↦ c) q = 0 := by
  rw [partialTheta, mvfderiv_apply_eq_mfderiv_apply, mfderiv_const]; rfl

@[simp] theorem partialPhi_const (c : ℝ) (q : U_S2) : partialPhi (fun _ ↦ c) q = 0 := by
  rw [partialPhi, mvfderiv_apply_eq_mfderiv_apply, mfderiv_const]; rfl

theorem partialTheta_mul {f₁ f₂ : U_S2 → ℝ} {q : U_S2}
    (hf₁ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) f₁ q)
    (hf₂ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) f₂ q) :
    partialTheta (fun y ↦ f₁ y * f₂ y) q =
      f₁ q * partialTheta f₂ q + f₂ q * partialTheta f₁ q := by
  simp only [partialTheta, mvfderiv_fun_mul hf₁ hf₂, add_apply, smul_apply, smul_eq_mul]

theorem partialTheta_of_hasFDerivAt {F : ℝ × ℝ → ℝ} {F' : (ℝ × ℝ) →L[ℝ] ℝ} {q : U_S2}
    (hF : HasFDerivAt F F' q.1) : partialTheta (F ∘ Subtype.val) q = F' (1, 0) := by
  rw [partialTheta, mvfderiv_apply_eq_mfderiv_apply,
    TauCeti.Manifold.mfderiv_comp_subtype_val_apply, mfderiv_eq_fderiv, hF.fderiv]
  change F' (dθ_vf q : ℝ × ℝ) = F' (1, 0)
  rw [dθ_vf_apply]

theorem partialPhi_of_hasFDerivAt {F : ℝ × ℝ → ℝ} {F' : (ℝ × ℝ) →L[ℝ] ℝ} {q : U_S2}
    (hF : HasFDerivAt F F' q.1) : partialPhi (F ∘ Subtype.val) q = F' (0, 1) := by
  rw [partialPhi, mvfderiv_apply_eq_mfderiv_apply,
    TauCeti.Manifold.mfderiv_comp_subtype_val_apply, mfderiv_eq_fderiv, hF.fderiv]
  change F' (dφ_vf q : ℝ × ℝ) = F' (0, 1)
  rw [dφ_vf_apply]

theorem partialTheta_sin_pow {m : ℕ} (q : U_S2) :
    partialTheta (fun y ↦ Real.sin y.1.1 ^ m) q =
      (m : ℝ) * Real.sin q.1.1 ^ (m - 1) * Real.cos q.1.1 := by
  let F : ℝ × ℝ → ℝ := fun p ↦ Real.sin p.1 ^ m
  have hF : HasFDerivAt F
      (((m : ℝ) * Real.sin q.1.1 ^ (m - 1) * Real.cos q.1.1) • ContinuousLinearMap.fst ℝ ℝ ℝ)
      q.1 := by
    have h1 := ((hasDerivAt_pow m (Real.sin q.1.1)).comp q.1.1
      (Real.hasDerivAt_sin q.1.1)).hasFDerivAt.comp q.1 (hasFDerivAt_fst (𝕜 := ℝ) (p := q.1))
    refine h1.congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨u₁, u₂⟩; simp; ring
  change partialTheta (F ∘ Subtype.val) q = _
  simpa using partialTheta_of_hasFDerivAt hF

theorem hasDerivAt_theta_slice {f : U_S2 → ℝ} (hf : MDifferentiable 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) f)
    {φ : ℝ} {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    HasDerivAt
      (fun t : ℝ ↦ if ht : t ∈ Ioo 0 Real.pi then f ⟨(t, φ), (mem_U_S2_iff _).mpr ht⟩ else 0)
      (partialTheta f ⟨(θ, φ), (mem_U_S2_iff _).mpr hθ⟩) θ := by
  let q : U_S2 := ⟨(θ, φ), (mem_U_S2_iff _).mpr hθ⟩
  let γ : ℝ → U_S2 := fun t ↦
    if ht : t ∈ Ioo 0 Real.pi then ⟨(t, φ), (mem_U_S2_iff _).mpr ht⟩ else q
  have hγ_eq : γ θ = q := by simp only [γ, hθ, ↓reduceDIte]; rfl
  have hsub : Subtype.val ∘ γ =ᶠ[𝓝 θ] fun t : ℝ ↦ (t, φ) := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht
    simp only [Function.comp_apply, γ, ht, ↓reduceDIte]
  have hline : HasFDerivAt (fun t : ℝ ↦ (t, φ)) (ContinuousLinearMap.id ℝ ℝ |>.prod 0) θ :=
    (hasFDerivAt_id θ).prodMk (hasFDerivAt_const φ θ)
  have hγ_d : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) γ θ :=
    (TauCeti.Manifold.mdifferentiableAt_subtype_val_comp_iff (I := 𝓘(ℝ, ℝ × ℝ)) (J := 𝓘(ℝ, ℝ))
      (f := γ)).mp <| (hline.hasMFDerivAt.congr_of_eventuallyEq hsub).mdifferentiableAt
  have hγ_mf : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) γ θ 1 = dθ_vf q := by
    rw [← TauCeti.Manifold.mfderiv_subtype_val_comp_apply (I := 𝓘(ℝ, ℝ × ℝ)) (J := 𝓘(ℝ, ℝ))
      (f := γ), hsub.mfderiv_eq, mfderiv_eq_fderiv, hline.fderiv]
    change ((1 : ℝ), (0 : ℝ)) = (dθ_vf q : ℝ × ℝ)
    exact (dθ_vf_apply q).symm
  have hcomp := ((hf (γ θ)).hasMFDerivAt.comp θ hγ_d.hasMFDerivAt).hasFDerivAt
  have hderiv : HasDerivAt (f ∘ γ) (partialTheta f q) θ := by
    rw [hasDerivAt_iff_hasFDerivAt]
    refine hcomp.congr_fderiv (ContinuousLinearMap.ext_ring ?_)
    change (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) f (γ θ)) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) γ θ 1) =
      (ContinuousLinearMap.toSpanSingleton ℝ (partialTheta f q)) 1
    rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul,
      hγ_mf, hγ_eq, ← mvfderiv_apply_eq_mfderiv_apply]; rfl
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht
  simp only [Function.comp_apply, γ, ht, ↓reduceDIte]

theorem hasDerivAt_phi_slice {f : U_S2 → ℝ} (hf : MDifferentiable 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) f)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ f ⟨(θ, t), (mem_U_S2_iff _).mpr hθ⟩)
      (partialPhi f ⟨(θ, φ), (mem_U_S2_iff _).mpr hθ⟩) φ := by
  let q : U_S2 := ⟨(θ, φ), (mem_U_S2_iff _).mpr hθ⟩
  let γ : ℝ → U_S2 := fun t ↦ ⟨(θ, t), (mem_U_S2_iff _).mpr hθ⟩
  have hline : HasFDerivAt (fun t : ℝ ↦ (θ, t)) ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ))
      φ := (hasFDerivAt_const θ φ).prodMk (hasFDerivAt_id φ)
  have hγ_d : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) γ φ :=
    (TauCeti.Manifold.mdifferentiableAt_subtype_val_comp_iff (I := 𝓘(ℝ, ℝ × ℝ)) (J := 𝓘(ℝ, ℝ))
      (f := γ)).mp <|
      (show Subtype.val ∘ γ = fun t : ℝ ↦ (θ, t) from rfl).symm ▸
        hline.hasMFDerivAt.mdifferentiableAt
  have hγ_mf : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) γ φ 1 = dφ_vf q := by
    rw [← TauCeti.Manifold.mfderiv_subtype_val_comp_apply (I := 𝓘(ℝ, ℝ × ℝ)) (J := 𝓘(ℝ, ℝ))
      (f := γ), show Subtype.val ∘ γ = fun t : ℝ ↦ (θ, t) from rfl, mfderiv_eq_fderiv,
      hline.fderiv]
    change ((0 : ℝ), (1 : ℝ)) = (dφ_vf q : ℝ × ℝ)
    exact (dφ_vf_apply q).symm
  have hcomp := ((hf q).hasMFDerivAt.comp φ hγ_d.hasMFDerivAt).hasFDerivAt
  rw [hasDerivAt_iff_hasFDerivAt]
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext_ring ?_)
  change (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) f q) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) γ φ 1) =
    (ContinuousLinearMap.toSpanSingleton ℝ (partialPhi f q)) 1
  rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul,
    hγ_mf, ← mvfderiv_apply_eq_mfderiv_apply]; rfl

theorem eq_of_partialTheta_eq_zero {f : U_S2 → ℝ} (hf : MDifferentiable 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) f)
    (h0 : ∀ q : U_S2, partialTheta f q = 0) {q₁ q₂ : U_S2} (hφ : q₁.1.2 = q₂.1.2) :
    f q₁ = f q₂ := by
  let g : ℝ → ℝ := fun t ↦
    if ht : t ∈ Ioo 0 Real.pi then f ⟨(t, q₁.1.2), (mem_U_S2_iff _).mpr ht⟩ else 0
  have hd : DifferentiableOn ℝ g (Ioo 0 Real.pi) := fun t ht ↦
    (hasDerivAt_theta_slice hf ht).differentiableAt.differentiableWithinAt
  have hder : Set.EqOn (deriv g) (deriv fun _ ↦ g q₂.1.1) (Ioo 0 Real.pi) := fun t ht ↦ by
    rw [(hasDerivAt_theta_slice hf ht).deriv, h0, deriv_const]
  have h1 := isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo hd (differentiableOn_const _) hder
    ((mem_U_S2_iff _).mp q₂.2) rfl ((mem_U_S2_iff _).mp q₁.2)
  have hq1g : g q₁.1.1 = f q₁ := by
    dsimp [g]; split_ifs with ht
    · exact congrArg f (Subtype.ext rfl)
    · exact absurd ((mem_U_S2_iff _).mp q₁.2) ht
  have hq2g : g q₂.1.1 = f q₂ := by
    dsimp [g]; split_ifs with ht
    · exact congrArg f (Subtype.ext (Prod.ext rfl hφ))
    · exact absurd ((mem_U_S2_iff _).mp q₂.2) ht
  exact hq1g.symm.trans (h1.trans hq2g)

theorem mem_U_S2_half_pi (φ : ℝ) : (Real.pi / 2, φ) ∈ U_S2 :=
  (mem_U_S2_iff _).mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

theorem mem_U_S2_quarter_pi (φ : ℝ) : (Real.pi / 4, φ) ∈ U_S2 :=
  (mem_U_S2_iff _).mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

theorem eq_const_on_half_pi_of_partialPhi_eq_zero {f : U_S2 → ℝ}
    (hf : MDifferentiable 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) f)
    (h0 : ∀ φ : ℝ, partialPhi f ⟨(Real.pi / 2, φ), mem_U_S2_half_pi φ⟩ = 0) (φ : ℝ) :
    f ⟨(Real.pi / 2, φ), mem_U_S2_half_pi φ⟩ = f ⟨(Real.pi / 2, 0), mem_U_S2_half_pi 0⟩ := by
  have hθ : Real.pi / 2 ∈ Ioo 0 Real.pi := (mem_U_S2_iff _).mp (mem_U_S2_half_pi 0)
  let g : ℝ → ℝ := fun t ↦ f ⟨(Real.pi / 2, t), (mem_U_S2_iff _).mpr hθ⟩
  have hd : Differentiable ℝ g := fun t ↦ (hasDerivAt_phi_slice hf hθ t).differentiableAt
  have hder : ∀ t, deriv g t = 0 := fun t ↦ by
    rw [(hasDerivAt_phi_slice hf hθ t).deriv]; exact h0 t
  exact is_const_of_deriv_eq_zero hd hder φ 0

/-- Key integrating-factor lemma for ODEs `∂_θ f + m cot θ f = 0` on `U_S2`:
`f(θ, φ) = f(π / 2, φ) / sin^m θ`. -/
theorem eq_div_sin_pow_of_partialTheta_add_cot {f : U_S2 → ℝ}
    (hf : MDifferentiable 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) f) (m : ℕ)
    (hm : ∀ q : U_S2, partialTheta f q + (m : ℝ) * (Real.cos q.1.1 / Real.sin q.1.1) * f q = 0)
    (q : U_S2) :
    f q = f ⟨(Real.pi / 2, q.1.2), mem_U_S2_half_pi q.1.2⟩ / Real.sin q.1.1 ^ m := by
  let g : U_S2 → ℝ := fun y ↦ Real.sin y.1.1 ^ m * f y
  have hsin_c : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun z : U_S2 ↦ Real.sin z.1.1 ^ m) :=
    (Real.contDiff_sin.pow m).contMDiff.comp (contDiff_fst.contMDiff.comp contMDiff_subtype_val)
  have hsin_md (y : U_S2) : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ)
      (fun z : U_S2 ↦ Real.sin z.1.1 ^ m) y := hsin_c.mdifferentiableAt (by simp)
  have hg_d : MDifferentiable 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) g := fun y ↦ (hsin_md y).mul (hf y)
  have hg_θ (y : U_S2) : partialTheta g y = 0 := by
    rw [show g = fun z ↦ Real.sin z.1.1 ^ m * f z from rfl,
      partialTheta_mul (hsin_md y) (hf y), partialTheta_sin_pow]
    rcases m with _ | k
    · simpa using hm y
    · have hne := sin_ne_zero_of_mem_U_S2 y
      calc Real.sin y.1.1 ^ (k + 1) * partialTheta f y +
            f y * (↑(k + 1) * Real.sin y.1.1 ^ k * Real.cos y.1.1)
          = Real.sin y.1.1 ^ (k + 1) *
              (partialTheta f y + ↑(k + 1) * (Real.cos y.1.1 / Real.sin y.1.1) * f y) := by
            field_simp [hne]; ring
        _ = 0 := by rw [hm y, mul_zero]
  have heq := eq_of_partialTheta_eq_zero hg_d hg_θ
    (q₁ := q) (q₂ := ⟨(Real.pi / 2, q.1.2), mem_U_S2_half_pi q.1.2⟩) rfl
  simp only [g, Real.sin_pi_div_two, one_pow, one_mul] at heq
  exact (eq_div_iff (pow_ne_zero m (sin_ne_zero_of_mem_U_S2 q))).mpr (by rw [mul_comm]; exact heq)

/-! ### Lie bracket, Christoffel symbols `\label{sC}`, and Hamiltonian `H` -/

@[simp]
theorem mlieBracket_dθ_vf_dφ_vf (q : U_S2) : mlieBracket 𝓘(ℝ, ℝ × ℝ) dθ_vf dφ_vf q = 0 := by
  have hθc : dθ.IsClosed := isClosed_mextDerivₗ (SmoothForm.ofFunction θ_coord)
  have hφc : dφ.IsClosed := isClosed_mextDerivₗ (SmoothForm.ofFunction φ_coord)
  have hθ : (mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 1 dθ).1 q ![dθ_vf q, dφ_vf q] = 0 := by
    rw [(isClosed_iff_mextDerivₗ_eq_zero dθ).mp hθc]; rfl
  have hφ : (mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 1 dφ).1 q ![dθ_vf q, dφ_vf q] = 0 := by
    rw [(isClosed_iff_mextDerivₗ_eq_zero dφ).mp hφc]; rfl
  rw [mextDerivₗ_apply, SmoothForm.mextDeriv_apply_one
      (dθ_vf.contMDiff.mdifferentiableAt (by simp))
      (dφ_vf.contMDiff.mdifferentiableAt (by simp))] at hθ hφ
  have h1 : (fun y : U_S2 ↦ dθ.1 y ![dφ_vf y]) = fun _ ↦ (0 : ℝ) := by ext y; simp
  have h2 : (fun y : U_S2 ↦ dθ.1 y ![dθ_vf y]) = fun _ ↦ (1 : ℝ) := by ext y; simp
  have h3 : (fun y : U_S2 ↦ dφ.1 y ![dφ_vf y]) = fun _ ↦ (1 : ℝ) := by ext y; simp
  have h4 : (fun y : U_S2 ↦ dφ.1 y ![dθ_vf y]) = fun _ ↦ (0 : ℝ) := by ext y; simp
  rw [h1, h2, mvfderiv_const (0 : ℝ), mvfderiv_const (1 : ℝ)] at hθ
  rw [h3, h4, mvfderiv_const (1 : ℝ), mvfderiv_const (0 : ℝ)] at hφ
  simp only [zero_apply, sub_zero, zero_sub, neg_eq_zero] at hθ hφ
  rw [dθ_apply_vec] at hθ
  rw [dφ_apply_vec] at hφ
  exact Prod.ext hθ hφ

@[simp] theorem mlieBracket_dφ_vf_dθ_vf (q : U_S2) :
    mlieBracket 𝓘(ℝ, ℝ × ℝ) dφ_vf dθ_vf q = 0 := by
  have h : mlieBracket 𝓘(ℝ, ℝ × ℝ) (⇑dφ_vf) (⇑dθ_vf) q =
      -(mlieBracket 𝓘(ℝ, ℝ × ℝ) (⇑dθ_vf) (⇑dφ_vf) q) := by
    rw [VectorField.mlieBracket_swap]; rfl
  rw [h, mlieBracket_dθ_vf_dφ_vf, neg_zero]

theorem g_S2_dθ_dθ (y : U_S2) : g_S2 y (dθ_vf y) (dθ_vf y) = 1 := by
  rw [g_S2_apply, dθ_vf_fst, dθ_vf_snd]; ring
theorem g_S2_dθ_dφ (y : U_S2) : g_S2 y (dθ_vf y) (dφ_vf y) = 0 := by
  rw [g_S2_apply, dθ_vf_fst, dθ_vf_snd, dφ_vf_fst, dφ_vf_snd]; ring
theorem g_S2_dφ_dθ (y : U_S2) : g_S2 y (dφ_vf y) (dθ_vf y) = 0 := by
  rw [g_S2_apply, dφ_vf_fst, dφ_vf_snd, dθ_vf_fst, dθ_vf_snd]; ring
theorem g_S2_dφ_dφ (y : U_S2) : g_S2 y (dφ_vf y) (dφ_vf y) = sinSq y := by
  rw [g_S2_apply, dφ_vf_fst, dφ_vf_snd, sinSq_apply]; ring

private theorem partialTheta_sinSq (q : U_S2) :
    partialTheta sinSq q = 2 * Real.sin q.1.1 * Real.cos q.1.1 := by
  simpa [sinSq, pow_one] using partialTheta_sin_pow (m := 2) q

private theorem partialPhi_sinSq (q : U_S2) : partialPhi sinSq q = 0 := by
  let F : ℝ × ℝ → ℝ := fun p ↦ Real.sin p.1 ^ 2
  have hF : HasFDerivAt F
      ((2 * Real.sin q.1.1 * Real.cos q.1.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) q.1 := by
    have h1 := ((hasDerivAt_pow 2 (Real.sin q.1.1)).comp q.1.1
      (Real.hasDerivAt_sin q.1.1)).hasFDerivAt.comp q.1 (hasFDerivAt_fst (𝕜 := ℝ) (p := q.1))
    refine h1.congr_fderiv ?_; apply ContinuousLinearMap.ext; rintro ⟨u₁, u₂⟩; simp; ring
  change partialPhi (F ∘ Subtype.val) q = 0
  simpa using partialPhi_of_hasFDerivAt hF

private theorem g_S2_eq_iff (q : U_S2) (u w : TangentSpace 𝓘(ℝ, ℝ × ℝ) q) :
    u = w ↔ g_S2 q u (dθ_vf q) = g_S2 q w (dθ_vf q) ∧
      g_S2 q u (dφ_vf q) = g_S2 q w (dφ_vf q) := by
  refine ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨hθ, hφ⟩ ↦ (g_S2.isInvertible q).injective ?_⟩
  apply ContinuousLinearMap.ext; intro v
  conv_lhs => rw [tangentSpace_eq_dθ_dφ q v]
  conv_rhs => rw [tangentSpace_eq_dθ_dφ q v]
  simp only [map_add, map_smul, smul_eq_mul, hθ, hφ]

private theorem leviCivita_eq_of_koszul (X Y : Cₛ^∞⟮𝓘(ℝ, ℝ × ℝ); ℝ × ℝ,
      (TangentSpace 𝓘(ℝ, ℝ × ℝ) : U_S2 → Type _)⟯)
    (q : U_S2) (w : TangentSpace 𝓘(ℝ, ℝ × ℝ) q)
    (h1 : 2 * g_S2 q w (dθ_vf q) = g_S2.koszul X Y dθ_vf q)
    (h2 : 2 * g_S2 q w (dφ_vf q) = g_S2.koszul X Y dφ_vf q) :
    g_S2.leviCivitaConnection Y q (X q) = w := by
  have hkθ := g_S2.two_apply_leviCivitaConnection_eq_koszul
    (X.contMDiff.mdifferentiableAt (by simp))
    (Y.contMDiff.mdifferentiableAt (by simp))
    (dθ_vf.contMDiff.mdifferentiableAt (by simp)) (x := q)
  have hkφ := g_S2.two_apply_leviCivitaConnection_eq_koszul
    (X.contMDiff.mdifferentiableAt (by simp))
    (Y.contMDiff.mdifferentiableAt (by simp))
    (dφ_vf.contMDiff.mdifferentiableAt (by simp)) (x := q)
  rw [g_S2_eq_iff]; constructor <;> linarith

@[simp]
theorem leviCivita_dθ_vf_dθ_vf (q : U_S2) : g_S2.leviCivitaConnection dθ_vf q (dθ_vf q) = 0 := by
  refine leviCivita_eq_of_koszul dθ_vf dθ_vf q 0 ?_ ?_
  · rw [g_S2.koszul_apply]; simp [mvfderiv_const]
  · rw [g_S2.koszul_apply]; simp [mvfderiv_const]

@[simp]
theorem leviCivita_dθ_vf_dφ_vf (q : U_S2) :
    g_S2.leviCivitaConnection dφ_vf q (dθ_vf q) = (Real.cos q.1.1 / Real.sin q.1.1) • dφ_vf q := by
  refine leviCivita_eq_of_koszul dθ_vf dφ_vf q ((Real.cos q.1.1 / Real.sin q.1.1) • dφ_vf q) ?_ ?_
  · rw [g_S2.koszul_apply]; simp [mvfderiv_const]
  · rw [g_S2.koszul_apply]
    simp only [g_S2_dφ_dφ, g_S2_dφ_dθ, g_S2_dθ_dφ, mlieBracket_self, Pi.zero_apply,
      show mlieBracket 𝓘(ℝ, ℝ × ℝ) (⇑dθ_vf) (⇑dφ_vf) q = 0 from mlieBracket_dθ_vf_dφ_vf q,
      map_zero, zero_apply, sub_zero, add_zero, mvfderiv_const]
    rw [show mvfderiv 𝓘(ℝ, ℝ × ℝ) (fun y : U_S2 ↦ sinSq y) q (dθ_vf q) =
        2 * Real.sin q.1.1 * Real.cos q.1.1 from partialTheta_sinSq q]
    have hne := sin_ne_zero_of_mem_U_S2 q
    rw [map_smul, smul_apply, smul_eq_mul, g_S2_dφ_dφ, sinSq_apply]
    field_simp [hne]

@[simp]
theorem leviCivita_dφ_vf_dθ_vf (q : U_S2) :
    g_S2.leviCivitaConnection dθ_vf q (dφ_vf q) = (Real.cos q.1.1 / Real.sin q.1.1) • dφ_vf q := by
  refine leviCivita_eq_of_koszul dφ_vf dθ_vf q ((Real.cos q.1.1 / Real.sin q.1.1) • dφ_vf q) ?_ ?_
  · rw [g_S2.koszul_apply]; simp [mvfderiv_const]
  · rw [g_S2.koszul_apply]
    simp only [g_S2_dφ_dθ, g_S2_dθ_dφ, g_S2_dφ_dφ, mlieBracket_self, Pi.zero_apply,
      show mlieBracket 𝓘(ℝ, ℝ × ℝ) (⇑dφ_vf) (⇑dθ_vf) q = 0 from mlieBracket_dφ_vf_dθ_vf q,
      show mlieBracket 𝓘(ℝ, ℝ × ℝ) (⇑dθ_vf) (⇑dφ_vf) q = 0 from mlieBracket_dθ_vf_dφ_vf q,
      map_zero, zero_apply, sub_zero, add_zero, mvfderiv_const]
    rw [show mvfderiv 𝓘(ℝ, ℝ × ℝ) (fun y : U_S2 ↦ sinSq y) q (dθ_vf q) =
        2 * Real.sin q.1.1 * Real.cos q.1.1 from partialTheta_sinSq q,
      map_smul, smul_apply, smul_eq_mul, g_S2_dφ_dφ, sinSq_apply]
    have hne := sin_ne_zero_of_mem_U_S2 q
    simp only [zero_add]
    field_simp [hne]

@[simp]
theorem leviCivita_dφ_vf_dφ_vf (q : U_S2) :
    g_S2.leviCivitaConnection dφ_vf q (dφ_vf q) = -(Real.sin q.1.1 * Real.cos q.1.1) • dθ_vf q := by
  refine leviCivita_eq_of_koszul dφ_vf dφ_vf q (-(Real.sin q.1.1 * Real.cos q.1.1) • dθ_vf q) ?_ ?_
  · rw [g_S2.koszul_apply]
    simp only [g_S2_dφ_dθ, g_S2_dθ_dφ, g_S2_dφ_dφ, mlieBracket_self, Pi.zero_apply,
      show mlieBracket 𝓘(ℝ, ℝ × ℝ) (⇑dφ_vf) (⇑dθ_vf) q = 0 from mlieBracket_dφ_vf_dθ_vf q,
      map_zero, zero_apply, add_zero, mvfderiv_const]
    rw [show mvfderiv 𝓘(ℝ, ℝ × ℝ) (fun y : U_S2 ↦ sinSq y) q (dθ_vf q) =
        2 * Real.sin q.1.1 * Real.cos q.1.1 from partialTheta_sinSq q,
      map_smul, smul_apply, smul_eq_mul, g_S2_dθ_dθ]
    simp only [zero_sub]
    ring
  · rw [g_S2.koszul_apply]
    simp only [g_S2_dφ_dφ, mlieBracket_self, Pi.zero_apply, map_zero, zero_apply, sub_zero,
      add_zero]
    rw [show mvfderiv 𝓘(ℝ, ℝ × ℝ) (fun y : U_S2 ↦ sinSq y) q (dφ_vf q) = 0 from
        partialPhi_sinSq q,
      map_smul, smul_apply, smul_eq_mul, g_S2_dθ_dφ]; ring

/-- Standard coordinate basis `(∂_θ, ∂_φ) = ((1, 0), (0, 1))` of `ℝ × ℝ`. -/
def basisS2 : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
  Module.Basis.ofEquivFun
    { toFun := fun x ↦ ![x.1, x.2], invFun := fun v ↦ (v 0, v 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun v ↦ funext fun i ↦ by fin_cases i <;> rfl
      map_add' := fun _ _ ↦ funext fun i ↦ by fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ funext fun i ↦ by fin_cases i <;> rfl }

private theorem localFrame_basisS2_eq (q₀ : U_S2) :
    (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) q₀).localFrame basisS2 0 = dθ_vf ∧
      (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) q₀).localFrame basisS2 1 = dφ_vf := by
  have hext : (extChartAt 𝓘(ℝ, ℝ × ℝ) q₀ : U_S2 → ℝ × ℝ) = Subtype.val := funext fun z ↦ by
    simp [extChartAt, TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_coe]
  have hpt (i : Fin 2) (y : U_S2) :
      ((trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) q₀).localFrame basisS2 i y : ℝ × ℝ) =
        basisS2 i := by
    have hy : y ∈ (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) q₀).baseSet := by
      simp [TangentBundle.trivializationAt_baseSet, TopologicalSpace.Opens.chartAt_eq]
    rw [← TauCeti.Manifold.symmL_basis_eq_localFrame basisS2 hy i,
      ← TauCeti.Manifold.inverse_mfderiv_extChartAt q₀ (by simpa using hy),
      hext, TauCeti.Manifold.mfderiv_subtype_val]
    let L := TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ)) y
    have hid1 : L.toContinuousLinearMap.comp L.symm.toContinuousLinearMap =
        ContinuousLinearMap.id ℝ _ := by
      apply ContinuousLinearMap.ext; intro w; simp [L]
    have hid2 : L.symm.toContinuousLinearMap.comp L.toContinuousLinearMap =
        ContinuousLinearMap.id ℝ _ := by
      apply ContinuousLinearMap.ext; intro w; simp [L]
    rw [ContinuousLinearMap.inverse_eq hid1 hid2]
    exact TauCeti.Manifold.tangentSpaceOpenEquiv_symm_apply y (basisS2 i)
  refine ⟨funext fun y ↦ (hpt 0 y).trans ?_, funext fun y ↦ (hpt 1 y).trans ?_⟩
  · exact (show basisS2 0 = (1, 0) from by simp [basisS2]).trans (dθ_vf_apply y).symm
  · exact (show basisS2 1 = (0, 1) from by simp [basisS2]).trans (dφ_vf_apply y).symm

/-- **Christoffel symbols `\label{sC}`** (`ReebCosy.tex`, line 1251):
`Γ^θ_{φφ} = -sin θ cos θ`, `Γ^φ_{θφ} = Γ^φ_{φθ} = cot θ`, and all other components vanish. -/
theorem christoffelSymbol_S2 (q₀ q : U_S2) (i j k : Fin 2) :
    TauCeti.Manifold.christoffelSymbol 𝓘(ℝ, ℝ × ℝ) basisS2
        (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) q₀)
        g_S2.leviCivitaConnection i j k q =
      if i = 1 ∧ j = 1 ∧ k = 0 then -(Real.sin q.1.1 * Real.cos q.1.1)
      else if ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) ∧ k = 1 then Real.cos q.1.1 / Real.sin q.1.1
      else 0 := by
  let e := trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) q₀
  have hq : q ∈ e.baseSet := by
    simp [e, TangentBundle.trivializationAt_baseSet, TopologicalSpace.Opens.chartAt_eq]
  obtain ⟨h0, h1⟩ := localFrame_basisS2_eq q₀
  have hcoeff (c : ℝ) (r : Fin 2) :
      e.localFrameCoeff 𝓘(ℝ, ℝ × ℝ) basisS2 k q (c • e.localFrame basisS2 r q) =
        c * if k = r then 1 else 0 := by
    rw [map_smul, smul_eq_mul, TauCeti.Manifold.localFrameCoeff_localFrame basisS2 hq k r]
  rw [TauCeti.Manifold.christoffelSymbol_apply]
  match i, j with
  | 0, 0 => rw [h0]; simp [leviCivita_dθ_vf_dθ_vf]
  | 0, 1 => rw [h1, h0, leviCivita_dθ_vf_dφ_vf, ← h1, hcoeff _ 1]; fin_cases k <;> simp
  | 1, 0 => rw [h0, h1, leviCivita_dφ_vf_dθ_vf, ← h1, hcoeff _ 1]; fin_cases k <;> simp
  | 1, 1 => rw [h1, leviCivita_dφ_vf_dφ_vf, ← h0, hcoeff _ 0]; fin_cases k <;> simp

private theorem covDerivOneForm_eq_basis (X : Cₛ^∞⟮𝓘(ℝ, ℝ × ℝ); ℝ × ℝ,
      (TangentSpace 𝓘(ℝ, ℝ × ℝ) : U_S2 → Type _)⟯)
    (α : SmoothForm 𝓘(ℝ, ℝ × ℝ) U_S2 ℝ 1) (c₁ c₂ : U_S2 → ℝ)
    (h1 : ∀ q, evalVectorField (covDerivOneForm g_S2 X α) dθ_vf q = c₁ q)
    (h2 : ∀ q, evalVectorField (covDerivOneForm g_S2 X α) dφ_vf q = c₂ q) :
    ∀ q, degreeOneEquiv (covDerivOneForm g_S2 X α) q =
      c₁ q • degreeOneEquiv dθ q + c₂ q • degreeOneEquiv dφ q := fun q ↦ by
  rw [covector_eq_dθ_dφ q (degreeOneEquiv (covDerivOneForm g_S2 X α) q)]
  simp only [← evalVectorField_apply, h1 q, h2 q]

private theorem mvfderiv_one (q : U_S2) :
    mvfderiv 𝓘(ℝ, ℝ × ℝ) (⇑(1 : C^∞⟮𝓘(ℝ, ℝ × ℝ), U_S2; ℝ⟯)) q = 0 := by
  ext v; rw [mvfderiv_apply_eq_mfderiv_apply]
  change mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun _ : U_S2 ↦ (1 : ℝ)) q v = 0
  rw [mfderiv_const]; rfl

private theorem mvfderiv_zero_fn (q : U_S2) :
    mvfderiv 𝓘(ℝ, ℝ × ℝ) (⇑(0 : C^∞⟮𝓘(ℝ, ℝ × ℝ), U_S2; ℝ⟯)) q = 0 := by
  ext v; rw [mvfderiv_apply_eq_mfderiv_apply]
  change mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun _ : U_S2 ↦ (0 : ℝ)) q v = 0
  rw [mfderiv_const]; rfl

@[simp] private theorem ts_fst_zero (q : U_S2) :
    ((0 : TangentSpace 𝓘(ℝ, ℝ × ℝ) q) : ℝ × ℝ).1 = 0 := rfl
@[simp] private theorem ts_snd_zero (q : U_S2) :
    ((0 : TangentSpace 𝓘(ℝ, ℝ × ℝ) q) : ℝ × ℝ).2 = 0 := rfl
@[simp] private theorem ts_fst_smul (q : U_S2) (c : ℝ) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) q) :
    ((c • v : TangentSpace 𝓘(ℝ, ℝ × ℝ) q) : ℝ × ℝ).1 = c * v.1 := rfl
@[simp] private theorem ts_snd_smul (q : U_S2) (c : ℝ) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) q) :
    ((c • v : TangentSpace 𝓘(ℝ, ℝ × ℝ) q) : ℝ × ℝ).2 = c * v.2 := rfl

/-- **Covariant derivatives `\label{nablaS2}`** (`ReebCosy.tex`, line 1256):
`∇_{∂_θ} dθ = 0`, `∇_{∂_θ} dφ = -cot θ dφ`, `∇_{∂_φ} dθ = sin θ cos θ dφ`,
`∇_{∂_φ} dφ = -cot θ dθ`. -/
@[simp] theorem covDerivOneForm_dθ_vf_dθ : covDerivOneForm g_S2 dθ_vf dθ = 0 := by
  apply degreeOneEquiv.injective; ext q v
  rw [covDerivOneForm_eq_basis dθ_vf dθ (fun _ ↦ 0) (fun _ ↦ 0) (fun y ↦ by
      rw [evalVectorField_covDerivOneForm, evalVectorField_dθ_dθ_vf, mvfderiv_one]; simp)
    (fun y ↦ by
      rw [evalVectorField_covDerivOneForm, evalVectorField_dθ_dφ_vf, mvfderiv_zero_fn]; simp) q]
  simp

theorem covDerivOneForm_dθ_vf_dφ (q : U_S2) :
    degreeOneEquiv (covDerivOneForm g_S2 dθ_vf dφ) q =
      (-(Real.cos q.1.1 / Real.sin q.1.1)) • degreeOneEquiv dφ q := by
  rw [covDerivOneForm_eq_basis dθ_vf dφ (fun _ ↦ 0) (fun y ↦ -(Real.cos y.1.1 / Real.sin y.1.1))
    (fun y ↦ by
      rw [evalVectorField_covDerivOneForm, evalVectorField_dφ_dθ_vf, mvfderiv_zero_fn]; simp)
    (fun y ↦ by
      rw [evalVectorField_covDerivOneForm, evalVectorField_dφ_dφ_vf, mvfderiv_one]; simp) q]
  simp

theorem covDerivOneForm_dφ_vf_dθ (q : U_S2) :
    degreeOneEquiv (covDerivOneForm g_S2 dφ_vf dθ) q =
      (Real.sin q.1.1 * Real.cos q.1.1) • degreeOneEquiv dφ q := by
  rw [covDerivOneForm_eq_basis dφ_vf dθ (fun _ ↦ 0) (fun y ↦ Real.sin y.1.1 * Real.cos y.1.1)
    (fun y ↦ by
      rw [evalVectorField_covDerivOneForm, evalVectorField_dθ_dθ_vf, mvfderiv_one]; simp)
    (fun y ↦ by
      rw [evalVectorField_covDerivOneForm, evalVectorField_dθ_dφ_vf, mvfderiv_zero_fn]; simp) q]
  simp

theorem covDerivOneForm_dφ_vf_dφ (q : U_S2) :
    degreeOneEquiv (covDerivOneForm g_S2 dφ_vf dφ) q =
      (-(Real.cos q.1.1 / Real.sin q.1.1)) • degreeOneEquiv dθ q := by
  rw [covDerivOneForm_eq_basis dφ_vf dφ (fun y ↦ -(Real.cos y.1.1 / Real.sin y.1.1)) (fun _ ↦ 0)
    (fun y ↦ by
      rw [evalVectorField_covDerivOneForm, evalVectorField_dφ_dθ_vf, mvfderiv_zero_fn]; simp)
    (fun y ↦ by
      rw [evalVectorField_covDerivOneForm, evalVectorField_dφ_dφ_vf, mvfderiv_one]; simp) q]
  simp

/-- Dual metric formula on `(U_S2, g_S2)` (`ReebCosy.tex`, line 1238). -/
@[simp]
theorem dualMetric_S2_apply (q : U_S2) (ξ η : TangentSpace 𝓘(ℝ, ℝ × ℝ) q →L[ℝ] ℝ) :
    dualMetric g_S2 q ξ η =
      ξ (dθ_vf q) * η (dθ_vf q) + (Real.sin q.1.1 ^ 2)⁻¹ * ξ (dφ_vf q) * η (dφ_vf q) := by
  have hinv : (g_S2 q).inverse ξ =
      ξ (dθ_vf q) • dθ_vf q + ((Real.sin q.1.1 ^ 2)⁻¹ * ξ (dφ_vf q)) • dφ_vf q := by
    apply (g_S2.isInvertible q).injective
    rw [(g_S2.isInvertible q).self_apply_inverse]
    apply ContinuousLinearMap.ext; intro v
    conv_lhs => rw [covector_eq_dθ_dφ q ξ]
    rw [map_add, map_smul, map_smul]
    conv_rhs => rw [tangentSpace_eq_dθ_dφ q v]
    simp only [map_add, map_smul, g_S2_dθ_dθ, g_S2_dθ_dφ, g_S2_dφ_dθ, g_S2_dφ_dφ, sinSq_apply,
      add_apply, smul_apply, smul_eq_mul, degreeOneEquiv_dθ, degreeOneEquiv_dφ]
    have hsin : (Real.sin q.1.1 ^ 2)⁻¹ * ξ (dφ_vf q) * Real.sin q.1.1 ^ 2 = ξ (dφ_vf q) := by
      rw [mul_right_comm, inv_mul_cancel₀ (pow_ne_zero 2 (sin_ne_zero_of_mem_U_S2 q)), one_mul]
    rw [hsin]; ring
  rw [dualMetric_def, hinv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Canonical angular momentum coordinate `p_θ = ∂_θ^ℓ` on `T* U_S2`. -/
def pθ : C^∞⟮𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ) →L[ℝ] ℝ),
    CotangentBundle 𝓘(ℝ, ℝ × ℝ) U_S2; ℝ⟯ :=
  linearFunction dθ_vf

/-- Canonical azimuthal momentum coordinate `p_φ = ∂_φ^ℓ` on `T* U_S2`. -/
def pφ : C^∞⟮𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ) →L[ℝ] ℝ),
    CotangentBundle 𝓘(ℝ, ℝ × ℝ) U_S2; ℝ⟯ :=
  linearFunction dφ_vf

@[simp] theorem pθ_apply (α : CotangentBundle 𝓘(ℝ, ℝ × ℝ) U_S2) :
    pθ α = α.2 (dθ_vf α.proj) := by
  rw [pθ, linearFunction_apply]

@[simp] theorem pφ_apply (α : CotangentBundle 𝓘(ℝ, ℝ × ℝ) U_S2) :
    pφ α = α.2 (dφ_vf α.proj) := by
  rw [pφ, linearFunction_apply]

/-- Mechanical Hamiltonian formula `H(θ, φ, p_θ, p_φ) = (1 / 2)(p_θ² + p_φ² / sin² θ) + V(θ, φ)`
(`ReebCosy.tex`, line 1262). -/
theorem mechanicalHamiltonian_S2_apply (V : C^∞⟮𝓘(ℝ, ℝ × ℝ), U_S2; ℝ⟯)
    (α : CotangentBundle 𝓘(ℝ, ℝ × ℝ) U_S2) :
    mechanicalHamiltonian g_S2 V α =
      2⁻¹ * (pθ α ^ 2 + pφ α ^ 2 / Real.sin α.proj.1.1 ^ 2) + V α.proj := by
  rw [mechanicalHamiltonian_apply, dualMetric_S2_apply, pθ_apply, pφ_apply]
  ring

end Papers.arxiv_2607_17407
