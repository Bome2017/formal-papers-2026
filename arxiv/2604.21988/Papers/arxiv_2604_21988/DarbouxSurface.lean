module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Liu, Kaushik Bhattacharya, "Local
   growth laws determine global shape of molluscan shells", arXiv:2604.21988 (v1),
   https://arxiv.org/abs/2604.21988. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.FundamentalTheorem
public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Christoffel
public import TauCeti.Geometry.Euclidean.Angle.Unoriented.CrossProduct

import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Darboux Frames, Reciprocal Tangent Bases, and Surface Compatibility Equations

Differential-geometric apparatus on parametrized surfaces `σ : ℝ² → ℝ³` from Appendix A
(`\ref{app:geom}`, eqs. 11–23) of Liu and Bhattacharya (`arXiv:2604.21988v1`):

1. **Tangential projection & reciprocal tangent basis (`\ref{P}`, eq. 11)**:
   `tangentProj`, `reciprocalTangent`, duality `⟪∂ᵢσ, eʲ⟫ = δᵢʲ`, orthogonal decomposition
   `tangentProj σ p z = ∑ i, ⟪eⁱ, z⟫ • ∂ᵢσ`, and Christoffel/inverse-metric inner products.
2. **Speeds, coordinate angle `θ`, unit tangents, and Darboux triads (eqs. 15–16)**:
   growth speed `v = growthSpeed`, lateral dilatation speed `u = lateralSpeed`, unit tangents
   `unitE1`, `unitE2`, in-plane normals `unitE1Perp = n̂ × ê₁`, `unitE2Perp = n̂ × ê₂`,
   right-handed Darboux frames `{êᵢ, êᵢ^⊥, n̂}`, coordinate angle `θ = coordAngle ∈ (0, π)`,
   and the exact dual basis formulas `e¹ = -(v sin θ)⁻¹ ê₂^⊥`, `e² = (u sin θ)⁻¹ ê₁^⊥`.
3. **Darboux invariants and fundamental forms (`\ref{darboux}`, `\ref{chris_b}`, eqs. 17–21)**:
   geodesic curvatures `κ_{g1}, κ_{g2}`, normal curvatures `κ_{n1}, κ_{n2}`, geodesic torsions
   `τ_{r1}, τ_{r2}`, Darboux frame derivative equations, explicit metric `g_{ij}`, inverse
   metric `g^{ij}`, second fundamental form `b_{ij}`, and Christoffel symbols `Γᵏ_{ij}` when `θ`
   is independent of `t`.
4. **Covariant derivative of growth velocity & compatibility (`\ref{covariant_def}`,
   `\ref{eq:covv}`, `\ref{GW-GC}`₃)**: `covariantDerivVel`, `∇v(∂ⱼσ) = ∑ᵢ Γⁱ_{1j} ∂ᵢσ`, and
   the Gauss–Codazzi compatibility identity `u_t sin θ = u v (κ_{g2} - κ_{g1} cos θ) - v θ_x`.

All proofs use only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open InnerProductGeometry Matrix ParametricSurface Set Topology WithLp
open scoped ContDiff EuclideanSpace Matrix RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2604_21988

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Tangential projection and reciprocal tangent basis -/

section TangentialProjection

/-- Orthogonal projection `P(z) = z - ⟨n̂, z⟩ n̂` onto the tangent plane of `σ` at `p`. -/
def tangentProj (σ : ℝ² → ℝ³) (p : ℝ²) (z : ℝ³) : ℝ³ :=
  z - ⟪unitNormal σ p, z⟫ • unitNormal σ p

theorem tangentProj_def (σ : ℝ² → ℝ³) (p : ℝ²) (z : ℝ³) :
    tangentProj σ p z = z - ⟪unitNormal σ p, z⟫ • unitNormal σ p := by
  unfold tangentProj; rfl

@[simp]
theorem tangentProj_zero (σ : ℝ² → ℝ³) (p : ℝ²) : tangentProj σ p 0 = 0 := by
  simp [tangentProj_def]

theorem tangentProj_add (σ : ℝ² → ℝ³) (p : ℝ²) (z₁ z₂ : ℝ³) :
    tangentProj σ p (z₁ + z₂) = tangentProj σ p z₁ + tangentProj σ p z₂ := by
  simp only [tangentProj_def, inner_add_right, add_smul]; abel

theorem tangentProj_smul (σ : ℝ² → ℝ³) (p : ℝ²) (c : ℝ) (z : ℝ³) :
    tangentProj σ p (c • z) = c • tangentProj σ p z := by
  simp only [tangentProj_def, real_inner_smul_right, smul_sub, smul_smul]

@[simp]
theorem tangentProj_paramTangent (σ : ℝ² → ℝ³) (p : ℝ²) (i : Fin 2) :
    tangentProj σ p (paramTangent σ p i) = paramTangent σ p i := by
  simp [tangentProj_def]

@[simp]
theorem inner_unitNormal_tangentProj {σ : ℝ² → ℝ³} {p : ℝ²}
    (hnc : normalCross σ p ≠ 0) (z : ℝ³) :
    ⟪unitNormal σ p, tangentProj σ p z⟫ = 0 := by
  rw [tangentProj_def, inner_sub_right, real_inner_smul_right,
    inner_self_unitNormal_of_ne_zero hnc, mul_one, sub_self]

/-- The `i`-th reciprocal (dual) tangent basis vector `eⁱ = ∑ⱼ g^{ij} eⱼ` at `p`. -/
def reciprocalTangent (σ : ℝ² → ℝ³) (p : ℝ²) (i : Fin 2) : ℝ³ :=
  ∑ j : Fin 2, invFirstFundForm σ p i j • paramTangent σ p j

theorem reciprocalTangent_def (σ : ℝ² → ℝ³) (p : ℝ²) (i : Fin 2) :
    reciprocalTangent σ p i = ∑ j : Fin 2, invFirstFundForm σ p i j • paramTangent σ p j := by
  unfold reciprocalTangent; rfl

/-- Duality `⟨eᵢ, eʲ⟩ = δᵢʲ` between natural and reciprocal tangent bases at a regular point. -/
theorem inner_paramTangent_reciprocalTangent {σ : ℝ² → ℝ³} {p : ℝ²}
    (hnc : normalCross σ p ≠ 0) (i j : Fin 2) :
    ⟪paramTangent σ p i, reciprocalTangent σ p j⟫ = if i = j then 1 else 0 := by
  rw [reciprocalTangent_def, inner_sum]
  have hsymm : ∀ k : Fin 2, invFirstFundForm σ p j k = invFirstFundForm σ p k j :=
    fun k ↦ (invFirstFundForm_isSymm σ p).apply k j
  simp_rw [real_inner_smul_right, ← firstFundForm_apply, hsymm, mul_comm]
  have hmul := congrFun (congrFun (firstFundForm_mul_invFirstFundForm hnc) i) j
  simpa [Matrix.mul_apply, Matrix.one_apply] using hmul

/-- Duality `⟨eⁱ, eⱼ⟩ = δⁱⱼ` between reciprocal and natural tangent bases at a regular point. -/
theorem inner_reciprocalTangent_paramTangent {σ : ℝ² → ℝ³} {p : ℝ²}
    (hnc : normalCross σ p ≠ 0) (i j : Fin 2) :
    ⟪reciprocalTangent σ p i, paramTangent σ p j⟫ = if i = j then 1 else 0 := by
  rw [real_inner_comm, inner_paramTangent_reciprocalTangent hnc j i]
  simp only [eq_comm]

/-- Each reciprocal tangent vector is orthogonal to the unit normal `n̂`. -/
@[simp]
theorem inner_unitNormal_reciprocalTangent (σ : ℝ² → ℝ³) (p : ℝ²) (i : Fin 2) :
    ⟪unitNormal σ p, reciprocalTangent σ p i⟫ = 0 := by
  simp [reciprocalTangent_def, Fin.sum_univ_two, inner_add_right, real_inner_smul_right]

/-- Tangential projection decomposed in the dual basis: `P(z) = ∑ᵢ ⟨eⁱ, z⟩ eᵢ`. -/
theorem tangentProj_eq_sum_reciprocal {σ : ℝ² → ℝ³} {p : ℝ²}
    (hnc : normalCross σ p ≠ 0) (z : ℝ³) :
    tangentProj σ p z = ∑ i : Fin 2, ⟪reciprocalTangent σ p i, z⟫ • paramTangent σ p i := by
  let w : ℝ³ := tangentProj σ p z - ∑ i : Fin 2, ⟪reciprocalTangent σ p i, z⟫ • paramTangent σ p i
  have hw_orth : w ∈ (fderiv ℝ σ p).rangeᗮ := by
    rw [Submodule.mem_orthogonal']
    rintro _ ⟨v, rfl⟩
    rw [ContinuousLinearMap.coe_coe, fderiv_eq_sum_paramTangent, inner_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [real_inner_smul_right]
    suffices hcoord : ⟪paramTangent σ p k, w⟫ = 0 by rw [real_inner_comm, hcoord, mul_zero]
    have hid : ∑ i : Fin 2, firstFundForm σ p k i • reciprocalTangent σ p i =
        paramTangent σ p k := by
      simp_rw [reciprocalTangent_def, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      have hrow : ∀ j : Fin 2,
          (∑ i : Fin 2, firstFundForm σ p k i * invFirstFundForm σ p i j) =
            if k = j then 1 else 0 := fun j ↦ by
        have hmul := congrFun (congrFun (firstFundForm_mul_invFirstFundForm hnc) k) j
        simpa [Matrix.mul_apply, Matrix.one_apply] using hmul
      simp_rw [← Finset.sum_smul, hrow]
      simp
    have hproj : ⟪paramTangent σ p k, tangentProj σ p z⟫ = ⟪paramTangent σ p k, z⟫ := by
      rw [tangentProj_def, inner_sub_right, real_inner_smul_right,
        inner_paramTangent_unitNormal, mul_zero, sub_zero]
    have hsum :
        ⟪paramTangent σ p k, ∑ i : Fin 2, ⟪reciprocalTangent σ p i, z⟫ • paramTangent σ p i⟫ =
          ⟪paramTangent σ p k, z⟫ := by
      calc
        ⟪paramTangent σ p k, ∑ i : Fin 2, ⟪reciprocalTangent σ p i, z⟫ • paramTangent σ p i⟫
          = ⟪∑ i : Fin 2, firstFundForm σ p k i • reciprocalTangent σ p i, z⟫ := by
              simp [Fin.sum_univ_two, inner_add_right, inner_add_left, real_inner_smul_right,
                real_inner_smul_left, firstFundForm_apply, mul_comm]
        _ = ⟪paramTangent σ p k, z⟫ := by rw [hid]
    dsimp [w]
    rw [inner_sub_right, hproj, hsum, sub_self]
  have hw_n : ⟪unitNormal σ p, w⟫ = 0 := by
    dsimp [w]
    rw [inner_sub_right, inner_unitNormal_tangentProj hnc, inner_sum]
    simp [real_inner_smul_right]
  have hw_zero : w = 0 := by
    rw [eq_smul_unitNormal_of_mem_orthogonal hnc hw_orth, hw_n, zero_smul]
  exact sub_eq_zero.mp hw_zero

/-- Christoffel symbols of the second kind via the reciprocal basis: `Γᵏ_{ij} = ⟨∂ᵢ∂ⱼσ, eᵏ⟩`. -/
theorem christoffelSecond_eq_inner_reciprocal (σ : ℝ² → ℝ³) (p : ℝ²) (k i j : Fin 2) :
    christoffelSecond σ p k i j = ⟪paramSecondDeriv σ p i j, reciprocalTangent σ p k⟫ := by
  rw [christoffelSecond_def, reciprocalTangent_def, inner_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [real_inner_smul_right, christoffelFirst_def]

/-- Inverse metric entries as inner products of reciprocal tangent vectors: `g^{ij} = ⟨eⁱ, eʲ⟩`. -/
theorem invFirstFundForm_apply_eq_inner_reciprocal {σ : ℝ² → ℝ³} {p : ℝ²}
    (hnc : normalCross σ p ≠ 0) (i j : Fin 2) :
    invFirstFundForm σ p i j = ⟪reciprocalTangent σ p i, reciprocalTangent σ p j⟫ := by
  rw [reciprocalTangent_def, sum_inner]
  simp only [real_inner_smul_left, inner_paramTangent_reciprocalTangent hnc, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

end TangentialProjection

/-! ### 2. Speeds, coordinate angle, unit tangents, and Darboux triads -/

section DarbouxTriads

/-- Growth velocity speed `v = ‖∂σ/∂t‖ = ‖e₁‖`. -/
def growthSpeed (σ : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  ‖paramTangent σ p 0‖

theorem growthSpeed_def (σ : ℝ² → ℝ³) (p : ℝ²) :
    growthSpeed σ p = ‖paramTangent σ p 0‖ := by unfold growthSpeed; rfl

/-- Lateral dilatation speed `u = ‖∂σ/∂x‖ = ‖e₂‖`. -/
def lateralSpeed (σ : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  ‖paramTangent σ p 1‖

theorem lateralSpeed_def (σ : ℝ² → ℝ³) (p : ℝ²) :
    lateralSpeed σ p = ‖paramTangent σ p 1‖ := by unfold lateralSpeed; rfl

/-- Unit growth direction `ê₁ = v⁻¹ e₁`. -/
def unitE1 (σ : ℝ² → ℝ³) (p : ℝ²) : ℝ³ :=
  (growthSpeed σ p)⁻¹ • paramTangent σ p 0

theorem unitE1_def (σ : ℝ² → ℝ³) (p : ℝ²) :
    unitE1 σ p = (growthSpeed σ p)⁻¹ • paramTangent σ p 0 := by unfold unitE1; rfl

/-- Unit lateral tangent direction `ê₂ = u⁻¹ e₂`. -/
def unitE2 (σ : ℝ² → ℝ³) (p : ℝ²) : ℝ³ :=
  (lateralSpeed σ p)⁻¹ • paramTangent σ p 1

theorem unitE2_def (σ : ℝ² → ℝ³) (p : ℝ²) :
    unitE2 σ p = (lateralSpeed σ p)⁻¹ • paramTangent σ p 1 := by unfold unitE2; rfl

/-- In-plane normal `ê₁^⊥ = n̂ × ê₁` completing the Darboux frame along the `t`-curve. -/
def unitE1Perp (σ : ℝ² → ℝ³) (p : ℝ²) : ℝ³ :=
  toLp 2 (ofLp (unitNormal σ p) ⨯₃ ofLp (unitE1 σ p))

theorem unitE1Perp_def (σ : ℝ² → ℝ³) (p : ℝ²) :
    unitE1Perp σ p = toLp 2 (ofLp (unitNormal σ p) ⨯₃ ofLp (unitE1 σ p)) := by
  unfold unitE1Perp; rfl

/-- In-plane normal `ê₂^⊥ = n̂ × ê₂` completing the Darboux frame along the `x`-curve. -/
def unitE2Perp (σ : ℝ² → ℝ³) (p : ℝ²) : ℝ³ :=
  toLp 2 (ofLp (unitNormal σ p) ⨯₃ ofLp (unitE2 σ p))

theorem unitE2Perp_def (σ : ℝ² → ℝ³) (p : ℝ²) :
    unitE2Perp σ p = toLp 2 (ofLp (unitNormal σ p) ⨯₃ ofLp (unitE2 σ p)) := by
  unfold unitE2Perp; rfl

/-- Coordinate angle `θ = arccos ⟨ê₁, ê₂⟩` between the two coordinate tangent directions. -/
def coordAngle (σ : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  Real.arccos ⟪unitE1 σ p, unitE2 σ p⟫

theorem coordAngle_def (σ : ℝ² → ℝ³) (p : ℝ²) :
    coordAngle σ p = Real.arccos ⟪unitE1 σ p, unitE2 σ p⟫ := by unfold coordAngle; rfl

private lemma normalCross_eq_cross3 (σ : ℝ² → ℝ³) (p : ℝ²) :
    normalCross σ p = cross3 (paramTangent σ p 0) (paramTangent σ p 1) := by
  rw [normalCross_def, cross3_def]

private lemma unitE1Perp_eq_cross3 (σ : ℝ² → ℝ³) (p : ℝ²) :
    unitE1Perp σ p = cross3 (unitNormal σ p) (unitE1 σ p) := by
  rw [unitE1Perp_def, cross3_def]

private lemma unitE2Perp_eq_cross3 (σ : ℝ² → ℝ³) (p : ℝ²) :
    unitE2Perp σ p = cross3 (unitNormal σ p) (unitE2 σ p) := by
  rw [unitE2Perp_def, cross3_def]

theorem growthSpeed_pos {σ : ℝ² → ℝ³} {p : ℝ²} (hnc : normalCross σ p ≠ 0) :
    0 < growthSpeed σ p := by
  rw [growthSpeed_def, norm_pos_iff]
  intro h0
  apply hnc
  rw [normalCross_eq_cross3, h0, cross3_zero_left]

theorem lateralSpeed_pos {σ : ℝ² → ℝ³} {p : ℝ²} (hnc : normalCross σ p ≠ 0) :
    0 < lateralSpeed σ p := by
  rw [lateralSpeed_def, norm_pos_iff]
  intro h0
  apply hnc
  rw [normalCross_eq_cross3, h0, cross3_zero_right]

theorem norm_unitE1 {σ : ℝ² → ℝ³} {p : ℝ²} (hnc : normalCross σ p ≠ 0) :
    ‖unitE1 σ p‖ = 1 := by
  have hv := (growthSpeed_pos hnc).ne'
  rw [unitE1_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (growthSpeed_pos hnc),
    growthSpeed_def]
  exact inv_mul_cancel₀ hv

theorem norm_unitE2 {σ : ℝ² → ℝ³} {p : ℝ²} (hnc : normalCross σ p ≠ 0) :
    ‖unitE2 σ p‖ = 1 := by
  have hu := (lateralSpeed_pos hnc).ne'
  rw [unitE2_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (lateralSpeed_pos hnc),
    lateralSpeed_def]
  exact inv_mul_cancel₀ hu

theorem paramTangent_zero_eq_smul {σ : ℝ² → ℝ³} {p : ℝ²} (hnc : normalCross σ p ≠ 0) :
    paramTangent σ p 0 = growthSpeed σ p • unitE1 σ p := by
  rw [unitE1_def, smul_smul, mul_inv_cancel₀ (growthSpeed_pos hnc).ne', one_smul]

theorem paramTangent_one_eq_smul {σ : ℝ² → ℝ³} {p : ℝ²} (hnc : normalCross σ p ≠ 0) :
    paramTangent σ p 1 = lateralSpeed σ p • unitE2 σ p := by
  rw [unitE2_def, smul_smul, mul_inv_cancel₀ (lateralSpeed_pos hnc).ne', one_smul]

@[simp]
theorem inner_unitNormal_unitE1 (σ : ℝ² → ℝ³) (p : ℝ²) :
    ⟪unitNormal σ p, unitE1 σ p⟫ = 0 := by
  simp [unitE1_def, real_inner_smul_right]

@[simp]
theorem inner_unitNormal_unitE2 (σ : ℝ² → ℝ³) (p : ℝ²) :
    ⟪unitNormal σ p, unitE2 σ p⟫ = 0 := by
  simp [unitE2_def, real_inner_smul_right]

/-- `{ê₁, ê₁^⊥, n̂}` is a right-handed orthonormal Darboux frame at every regular point. -/
theorem isRightHandedFrame3_darboux1 {σ : ℝ² → ℝ³} {p : ℝ²} (hnc : normalCross σ p ≠ 0) :
    IsRightHandedFrame3 (unitE1 σ p) (unitE1Perp σ p) (unitNormal σ p) := by
  have he1 := norm_unitE1 hnc
  have hn := norm_unitNormal_of_ne_zero hnc
  have hne1 := inner_unitNormal_unitE1 σ p
  have he1n : ⟪unitE1 σ p, unitNormal σ p⟫ = 0 := by rw [real_inner_comm, hne1]
  rw [isRightHandedFrame3_iff]
  refine ⟨he1, ?_, ?_, ?_⟩
  · rw [unitE1Perp_eq_cross3, norm_cross3_of_inner_eq_zero hne1, hn, he1, mul_one]
  · rw [unitE1Perp_eq_cross3, real_inner_comm, inner_cross3_right_self]
  · rw [unitE1Perp_eq_cross3, cross3_cross3_right, real_inner_self_eq_norm_sq, he1, he1n,
      one_pow, one_smul, zero_smul, sub_zero]

/-- `{ê₂, ê₂^⊥, n̂}` is a right-handed orthonormal Darboux frame at every regular point. -/
theorem isRightHandedFrame3_darboux2 {σ : ℝ² → ℝ³} {p : ℝ²} (hnc : normalCross σ p ≠ 0) :
    IsRightHandedFrame3 (unitE2 σ p) (unitE2Perp σ p) (unitNormal σ p) := by
  have he2 := norm_unitE2 hnc
  have hn := norm_unitNormal_of_ne_zero hnc
  have hne2 := inner_unitNormal_unitE2 σ p
  have he2n : ⟪unitE2 σ p, unitNormal σ p⟫ = 0 := by rw [real_inner_comm, hne2]
  rw [isRightHandedFrame3_iff]
  refine ⟨he2, ?_, ?_, ?_⟩
  · rw [unitE2Perp_eq_cross3, norm_cross3_of_inner_eq_zero hne2, hn, he2, mul_one]
  · rw [unitE2Perp_eq_cross3, real_inner_comm, inner_cross3_right_self]
  · rw [unitE2Perp_eq_cross3, cross3_cross3_right, real_inner_self_eq_norm_sq, he2, he2n,
      one_pow, one_smul, zero_smul, sub_zero]

private lemma norm_unitE1_le_one (σ : ℝ² → ℝ³) (p : ℝ²) : ‖unitE1 σ p‖ ≤ 1 := by
  rw [unitE1_def, norm_smul, Real.norm_eq_abs, abs_inv, growthSpeed_def, abs_norm]
  by_cases h0 : ‖paramTangent σ p 0‖ = 0
  · simp [h0]
  · simp [inv_mul_cancel₀ h0]

private lemma norm_unitE2_le_one (σ : ℝ² → ℝ³) (p : ℝ²) : ‖unitE2 σ p‖ ≤ 1 := by
  rw [unitE2_def, norm_smul, Real.norm_eq_abs, abs_inv, lateralSpeed_def, abs_norm]
  by_cases h0 : ‖paramTangent σ p 1‖ = 0
  · simp [h0]
  · simp [inv_mul_cancel₀ h0]

@[simp]
theorem cos_coordAngle (σ : ℝ² → ℝ³) (p : ℝ²) :
    Real.cos (coordAngle σ p) = ⟪unitE1 σ p, unitE2 σ p⟫ := by
  have habs : |⟪unitE1 σ p, unitE2 σ p⟫| ≤ 1 :=
    (abs_real_inner_le_norm _ _).trans
      (by nlinarith [norm_unitE1_le_one σ p, norm_unitE2_le_one σ p,
        norm_nonneg (unitE1 σ p), norm_nonneg (unitE2 σ p)])
  rw [coordAngle_def, Real.cos_arccos (neg_le_of_abs_le habs) (le_of_abs_le habs)]

private lemma abs_inner_unitE1_unitE2_lt_one {σ : ℝ² → ℝ³} {p : ℝ²} (hnc : normalCross σ p ≠ 0) :
    |⟪unitE1 σ p, unitE2 σ p⟫| < 1 := by
  have hcross :
      cross3 (unitE1 σ p) (unitE2 σ p) =
        ((growthSpeed σ p)⁻¹ * (lateralSpeed σ p)⁻¹) • normalCross σ p := by
    rw [unitE1_def, unitE2_def, cross3_smul_left, cross3_smul_right, smul_smul,
      ← normalCross_eq_cross3]
  have hpos : 0 < ‖cross3 (unitE1 σ p) (unitE2 σ p)‖ ^ 2 := by
    rw [hcross, norm_smul, mul_pow]
    exact mul_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr
      (mul_ne_zero (inv_ne_zero (growthSpeed_pos hnc).ne')
        (inv_ne_zero (lateralSpeed_pos hnc).ne'))))
      (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hnc))
  rw [norm_cross3_sq, norm_unitE1 hnc, norm_unitE2 hnc, one_pow, one_mul] at hpos
  nlinarith [sq_abs ⟪unitE1 σ p, unitE2 σ p⟫, abs_nonneg ⟪unitE1 σ p, unitE2 σ p⟫]

/-- At a regular point, `θ = coordAngle σ p` lies strictly in `(0, π)`. -/
theorem coordAngle_mem_Ioo {σ : ℝ² → ℝ³} {p : ℝ²} (hnc : normalCross σ p ≠ 0) :
    coordAngle σ p ∈ Ioo 0 Real.pi := by
  have habs := abs_lt.mp (abs_inner_unitE1_unitE2_lt_one hnc)
  rw [coordAngle_def, mem_Ioo, Real.arccos_pos, Real.arccos_lt_pi]
  exact ⟨habs.2, habs.1⟩

theorem sin_coordAngle_pos {σ : ℝ² → ℝ³} {p : ℝ²} (hnc : normalCross σ p ≠ 0) :
    0 < Real.sin (coordAngle σ p) :=
  Real.sin_pos_of_mem_Ioo (coordAngle_mem_Ioo hnc)

private lemma norm_normalCross_eq_speeds_sin {σ : ℝ² → ℝ³} {p : ℝ²}
    (hnc : normalCross σ p ≠ 0) :
    ‖normalCross σ p‖ = growthSpeed σ p * lateralSpeed σ p * Real.sin (coordAngle σ p) := by
  have hcomm : ⟪unitE2 σ p, unitE1 σ p⟫ = Real.cos (coordAngle σ p) := by
    rw [real_inner_comm, cos_coordAngle]
  have hdet :
      (firstFundForm σ p).det =
        (growthSpeed σ p * lateralSpeed σ p * Real.sin (coordAngle σ p)) ^ 2 := by
    rw [Matrix.det_fin_two]
    simp only [firstFundForm_apply, real_inner_self_eq_norm_sq, ← growthSpeed_def,
      ← lateralSpeed_def]
    rw [paramTangent_zero_eq_smul hnc, paramTangent_one_eq_smul hnc]
    simp only [real_inner_smul_left, real_inner_smul_right, ← cos_coordAngle, hcomm]
    have hcs : Real.sin (coordAngle σ p) ^ 2 = 1 - Real.cos (coordAngle σ p) ^ 2 := by
      linarith [Real.cos_sq_add_sin_sq (coordAngle σ p)]
    rw [mul_pow, hcs]
    ring
  rw [norm_normalCross_eq_sqrt_det, hdet,
    Real.sqrt_sq (by positivity [growthSpeed_pos hnc, lateralSpeed_pos hnc,
      sin_coordAngle_pos hnc])]

private lemma cross3_unitE1_unitE2_eq_sin {σ : ℝ² → ℝ³} {p : ℝ²}
    (hnc : normalCross σ p ≠ 0) :
    cross3 (unitE1 σ p) (unitE2 σ p) = Real.sin (coordAngle σ p) • unitNormal σ p := by
  have hcross :
      cross3 (unitE1 σ p) (unitE2 σ p) =
        ((growthSpeed σ p)⁻¹ * (lateralSpeed σ p)⁻¹) • normalCross σ p := by
    rw [unitE1_def, unitE2_def, cross3_smul_left, cross3_smul_right, smul_smul,
      ← normalCross_eq_cross3]
  rw [hcross, unitNormal_def, smul_smul, norm_normalCross_eq_speeds_sin hnc]
  congr 1
  field_simp [(growthSpeed_pos hnc).ne', (lateralSpeed_pos hnc).ne', (sin_coordAngle_pos hnc).ne']

/-- Decomposition of `ê₂` in the Darboux basis `{ê₁, ê₁^⊥}`: `ê₂ = cos θ ê₁ + sin θ ê₁^⊥`. -/
theorem unitE2_eq_cos_sin {σ : ℝ² → ℝ³} {p : ℝ²} (hnc : normalCross σ p ≠ 0) :
    unitE2 σ p =
      Real.cos (coordAngle σ p) • unitE1 σ p + Real.sin (coordAngle σ p) • unitE1Perp σ p := by
  have hf := isRightHandedFrame3_darboux1 hnc
  have hperp : ⟪unitE1Perp σ p, unitE2 σ p⟫ = Real.sin (coordAngle σ p) := by
    rw [unitE1Perp_eq_cross3, real_inner_comm, ← tripleProduct3_def, tripleProduct3_cyclic,
      tripleProduct3_def, cross3_unitE1_unitE2_eq_sin hnc, real_inner_smul_right,
      inner_self_unitNormal_of_ne_zero hnc, mul_one]
  rw [hf.eq_inner_smul_add (unitE2 σ p), cos_coordAngle, hperp, inner_unitNormal_unitE2,
    zero_smul, add_zero]

/-- Decomposition of `ê₁` in the Darboux basis `{ê₂, ê₂^⊥}`: `ê₁ = cos θ ê₂ - sin θ ê₂^⊥`. -/
theorem unitE1_eq_cos_sub_sin {σ : ℝ² → ℝ³} {p : ℝ²} (hnc : normalCross σ p ≠ 0) :
    unitE1 σ p =
      Real.cos (coordAngle σ p) • unitE2 σ p - Real.sin (coordAngle σ p) • unitE2Perp σ p := by
  have hf := isRightHandedFrame3_darboux2 hnc
  have hperp : ⟪unitE2Perp σ p, unitE1 σ p⟫ = -Real.sin (coordAngle σ p) := by
    rw [unitE2Perp_eq_cross3, real_inner_comm, ← tripleProduct3_def, tripleProduct3_cyclic,
      tripleProduct3_def, cross3_anticomm, cross3_unitE1_unitE2_eq_sin hnc, inner_neg_right,
      real_inner_smul_right, inner_self_unitNormal_of_ne_zero hnc, mul_one]
  rw [hf.eq_inner_smul_add (unitE1 σ p), real_inner_comm (unitE1 σ p) (unitE2 σ p),
    cos_coordAngle, hperp, inner_unitNormal_unitE1, zero_smul, add_zero, neg_smul, sub_eq_add_neg]

/-- `ê₂^⊥ = cos θ ê₁^⊥ - sin θ ê₁`. -/
theorem unitE2Perp_eq_cos_sub_sin {σ : ℝ² → ℝ³} {p : ℝ²} (hnc : normalCross σ p ≠ 0) :
    unitE2Perp σ p =
      Real.cos (coordAngle σ p) • unitE1Perp σ p - Real.sin (coordAngle σ p) • unitE1 σ p := by
  have hf := isRightHandedFrame3_darboux1 hnc
  rw [unitE2Perp_eq_cross3, unitE2_eq_cos_sin hnc, cross3_add_right, cross3_smul_right,
    cross3_smul_right, hf.cross3_b_n, ← unitE1Perp_eq_cross3, smul_neg, sub_eq_add_neg]

/-- `ê₁^⊥ = cos θ ê₂^⊥ + sin θ ê₂`. -/
theorem unitE1Perp_eq_cos_add_sin {σ : ℝ² → ℝ³} {p : ℝ²} (hnc : normalCross σ p ≠ 0) :
    unitE1Perp σ p =
      Real.cos (coordAngle σ p) • unitE2Perp σ p + Real.sin (coordAngle σ p) • unitE2 σ p := by
  have hf := isRightHandedFrame3_darboux2 hnc
  rw [unitE1Perp_eq_cross3, unitE1_eq_cos_sub_sin hnc, cross3_sub_right, cross3_smul_right,
    cross3_smul_right, hf.cross3_b_n, ← unitE2Perp_eq_cross3, smul_neg, sub_neg_eq_add]

/-- First reciprocal basis vector (corrected eq. 16): `e¹ = -(v sin θ)⁻¹ ê₂^⊥`. -/
theorem reciprocalTangent_zero_eq {σ : ℝ² → ℝ³} {p : ℝ²} (hnc : normalCross σ p ≠ 0) :
    reciprocalTangent σ p 0 =
      -(1 / (growthSpeed σ p * Real.sin (coordAngle σ p))) • unitE2Perp σ p := by
  have hf2 := isRightHandedFrame3_darboux2 hnc
  let r : ℝ³ := -(1 / (growthSpeed σ p * Real.sin (coordAngle σ p))) • unitE2Perp σ p
  have hr_orth : r - reciprocalTangent σ p 0 ∈ (fderiv ℝ σ p).rangeᗮ := by
    rw [Submodule.mem_orthogonal']
    rintro _ ⟨v, rfl⟩
    rw [ContinuousLinearMap.coe_coe, fderiv_eq_sum_paramTangent, inner_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [real_inner_smul_right]
    suffices h : ⟪paramTangent σ p i, r - reciprocalTangent σ p 0⟫ = 0 by
      rw [real_inner_comm, h, mul_zero]
    rw [inner_sub_right, inner_paramTangent_reciprocalTangent hnc i 0]
    fin_cases i
    · dsimp [r]
      rw [paramTangent_zero_eq_smul hnc, real_inner_smul_left, real_inner_smul_right,
        unitE1_eq_cos_sub_sin hnc, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        hf2.inner_t_n, hf2.inner_n_n]
      have hv : growthSpeed σ p ≠ 0 := (growthSpeed_pos hnc).ne'
      have hs : Real.sin (coordAngle σ p) ≠ 0 := (sin_coordAngle_pos hnc).ne'
      field_simp [hv, hs]; ring
    · dsimp [r]
      rw [paramTangent_one_eq_smul hnc, real_inner_smul_left, real_inner_smul_right,
        hf2.inner_t_n]
      simp
  have hr_n : ⟪unitNormal σ p, r - reciprocalTangent σ p 0⟫ = 0 := by
    rw [inner_sub_right, inner_unitNormal_reciprocalTangent, sub_zero]
    dsimp [r]; rw [real_inner_smul_right, hf2.inner_b_n, mul_zero]
  have hd0 : r - reciprocalTangent σ p 0 = 0 := by
    rw [eq_smul_unitNormal_of_mem_orthogonal hnc hr_orth, hr_n, zero_smul]
  exact (sub_eq_zero.mp hd0).symm

/-- Second reciprocal basis vector (corrected eq. 16): `e² = (u sin θ)⁻¹ ê₁^⊥`. -/
theorem reciprocalTangent_one_eq {σ : ℝ² → ℝ³} {p : ℝ²} (hnc : normalCross σ p ≠ 0) :
    reciprocalTangent σ p 1 =
      (1 / (lateralSpeed σ p * Real.sin (coordAngle σ p))) • unitE1Perp σ p := by
  have hf1 := isRightHandedFrame3_darboux1 hnc
  let r : ℝ³ := (1 / (lateralSpeed σ p * Real.sin (coordAngle σ p))) • unitE1Perp σ p
  have hr_orth : r - reciprocalTangent σ p 1 ∈ (fderiv ℝ σ p).rangeᗮ := by
    rw [Submodule.mem_orthogonal']
    rintro _ ⟨v, rfl⟩
    rw [ContinuousLinearMap.coe_coe, fderiv_eq_sum_paramTangent, inner_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [real_inner_smul_right]
    suffices h : ⟪paramTangent σ p i, r - reciprocalTangent σ p 1⟫ = 0 by
      rw [real_inner_comm, h, mul_zero]
    rw [inner_sub_right, inner_paramTangent_reciprocalTangent hnc i 1]
    fin_cases i
    · dsimp [r]
      rw [paramTangent_zero_eq_smul hnc, real_inner_smul_left, real_inner_smul_right,
        hf1.inner_t_n]
      simp
    · dsimp [r]
      rw [paramTangent_one_eq_smul hnc, real_inner_smul_left, real_inner_smul_right,
        unitE2_eq_cos_sin hnc, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        hf1.inner_t_n, hf1.inner_n_n]
      have hu : lateralSpeed σ p ≠ 0 := (lateralSpeed_pos hnc).ne'
      have hs : Real.sin (coordAngle σ p) ≠ 0 := (sin_coordAngle_pos hnc).ne'
      field_simp [hu, hs]; ring
  have hr_n : ⟪unitNormal σ p, r - reciprocalTangent σ p 1⟫ = 0 := by
    rw [inner_sub_right, inner_unitNormal_reciprocalTangent, sub_zero]
    dsimp [r]; rw [real_inner_smul_right, hf1.inner_b_n, mul_zero]
  have hd0 : r - reciprocalTangent σ p 1 = 0 := by
    rw [eq_smul_unitNormal_of_mem_orthogonal hnc hr_orth, hr_n, zero_smul]
  exact (sub_eq_zero.mp hd0).symm

end DarbouxTriads

/-! ### 3. Darboux invariants, fundamental forms, and Christoffel symbols -/

section DarbouxInvariantsAndChristoffel

/-- Geodesic curvature `κ_{g1} = v⁻¹ ⟨(ê₁)_{,t}, ê₁^⊥⟩` along the `t`-curve (`x` fixed). -/
def geodesicCurv1 (σ : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  (growthSpeed σ p)⁻¹ *
    ⟪deriv (fun s ↦ unitE1 σ (toLp 2 ![s, p 1])) (p 0), unitE1Perp σ p⟫

theorem geodesicCurv1_def (σ : ℝ² → ℝ³) (p : ℝ²) :
    geodesicCurv1 σ p = (growthSpeed σ p)⁻¹ *
      ⟪deriv (fun s ↦ unitE1 σ (toLp 2 ![s, p 1])) (p 0), unitE1Perp σ p⟫ := by
  unfold geodesicCurv1; rfl

/-- Normal curvature `κ_{n1} = v⁻¹ ⟨(ê₁)_{,t}, n̂⟩` along the `t`-curve (`x` fixed). -/
def normalCurv1 (σ : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  (growthSpeed σ p)⁻¹ *
    ⟪deriv (fun s ↦ unitE1 σ (toLp 2 ![s, p 1])) (p 0), unitNormal σ p⟫

theorem normalCurv1_def (σ : ℝ² → ℝ³) (p : ℝ²) :
    normalCurv1 σ p = (growthSpeed σ p)⁻¹ *
      ⟪deriv (fun s ↦ unitE1 σ (toLp 2 ![s, p 1])) (p 0), unitNormal σ p⟫ := by
  unfold normalCurv1; rfl

/-- Geodesic torsion `τ_{r1} = v⁻¹ ⟨(ê₁^⊥)_{,t}, n̂⟩` along the `t`-curve (`x` fixed). -/
def geodesicTorsion1 (σ : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  (growthSpeed σ p)⁻¹ *
    ⟪deriv (fun s ↦ unitE1Perp σ (toLp 2 ![s, p 1])) (p 0), unitNormal σ p⟫

theorem geodesicTorsion1_def (σ : ℝ² → ℝ³) (p : ℝ²) :
    geodesicTorsion1 σ p = (growthSpeed σ p)⁻¹ *
      ⟪deriv (fun s ↦ unitE1Perp σ (toLp 2 ![s, p 1])) (p 0), unitNormal σ p⟫ := by
  unfold geodesicTorsion1; rfl

/-- Geodesic curvature `κ_{g2} = u⁻¹ ⟨(ê₂)_{,x}, ê₂^⊥⟩` along the `x`-curve (`t` fixed). -/
def geodesicCurv2 (σ : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  (lateralSpeed σ p)⁻¹ *
    ⟪deriv (fun y ↦ unitE2 σ (toLp 2 ![p 0, y])) (p 1), unitE2Perp σ p⟫

theorem geodesicCurv2_def (σ : ℝ² → ℝ³) (p : ℝ²) :
    geodesicCurv2 σ p = (lateralSpeed σ p)⁻¹ *
      ⟪deriv (fun y ↦ unitE2 σ (toLp 2 ![p 0, y])) (p 1), unitE2Perp σ p⟫ := by
  unfold geodesicCurv2; rfl

/-- Normal curvature `κ_{n2} = u⁻¹ ⟨(ê₂)_{,x}, n̂⟩` along the `x`-curve (`t` fixed). -/
def normalCurv2 (σ : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  (lateralSpeed σ p)⁻¹ *
    ⟪deriv (fun y ↦ unitE2 σ (toLp 2 ![p 0, y])) (p 1), unitNormal σ p⟫

theorem normalCurv2_def (σ : ℝ² → ℝ³) (p : ℝ²) :
    normalCurv2 σ p = (lateralSpeed σ p)⁻¹ *
      ⟪deriv (fun y ↦ unitE2 σ (toLp 2 ![p 0, y])) (p 1), unitNormal σ p⟫ := by
  unfold normalCurv2; rfl

/-- Geodesic torsion `τ_{r2} = u⁻¹ ⟨(ê₂^⊥)_{,x}, n̂⟩` along the `x`-curve (`t` fixed). -/
def geodesicTorsion2 (σ : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  (lateralSpeed σ p)⁻¹ *
    ⟪deriv (fun y ↦ unitE2Perp σ (toLp 2 ![p 0, y])) (p 1), unitNormal σ p⟫

theorem geodesicTorsion2_def (σ : ℝ² → ℝ³) (p : ℝ²) :
    geodesicTorsion2 σ p = (lateralSpeed σ p)⁻¹ *
      ⟪deriv (fun y ↦ unitE2Perp σ (toLp 2 ![p 0, y])) (p 1), unitNormal σ p⟫ := by
  unfold geodesicTorsion2; rfl

private lemma sliceT_self (p : ℝ²) : (toLp 2 ![p 0, p 1] : ℝ²) = p := by
  ext i; fin_cases i <;> simp

private lemma hasDerivAt_sliceT (p : ℝ²) (s : ℝ) :
    HasDerivAt (fun r ↦ (toLp 2 ![r, p 1] : ℝ²)) (EuclideanSpace.single (0 : Fin 2) 1) s := by
  have hfun : (fun r ↦ (toLp 2 ![r, p 1] : ℝ²)) = fun r ↦
      r • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (p 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    funext r; ext i; fin_cases i <;> simp
  rw [hfun]
  simpa using ((hasDerivAt_id s).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add_const
    ((p 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

private lemma hasDerivAt_sliceX (p : ℝ²) (y : ℝ) :
    HasDerivAt (fun r ↦ (toLp 2 ![p 0, r] : ℝ²)) (EuclideanSpace.single (1 : Fin 2) 1) y := by
  have hfun : (fun r ↦ (toLp 2 ![p 0, r] : ℝ²)) = fun r ↦
      (p 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        r • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    funext r; ext i; fin_cases i <;> simp
  rw [hfun]
  simpa using (((hasDerivAt_id y).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add
    ((p 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))

private lemma hasDerivAt_paramTangent_along {σ : ℝ² → ℝ³} {γ : ℝ → ℝ²} {p v : ℝ²} {t₀ : ℝ}
    (hγ0 : γ t₀ = p) (hγ : HasDerivAt γ v t₀) (hσ : ContDiffAt ℝ 2 σ p) (i : Fin 2) :
    HasDerivAt (fun t ↦ paramTangent σ (γ t) i)
      (∑ l : Fin 2, v l • paramSecondDeriv σ p l i) t₀ := by
  have hd : HasFDerivAt (fun q ↦ paramTangent σ q i)
      ((fderiv ℝ (fderiv ℝ σ) p).flip (EuclideanSpace.single i 1)) p := by
    simpa only [paramTangent_def] using
      hσ.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single i 1)
  have hcomp := hd.comp_hasDerivAt_of_eq t₀ hγ hγ0.symm
  have hv : ∑ l : Fin 2, v l • EuclideanSpace.single l (1 : ℝ) = v := by
    simpa [EuclideanSpace.basisFun_apply] using (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v
  have heval : (fderiv ℝ (fderiv ℝ σ) p).flip (EuclideanSpace.single i 1) v =
      ∑ l : Fin 2, v l • paramSecondDeriv σ p l i := by
    conv_lhs => rw [← hv]
    simp [map_smul, paramSecondDeriv_eq_fderiv_fderiv hσ]
  rwa [heval] at hcomp

private lemma hasDerivAt_norm_curve {f : ℝ → ℝ³} {f' : ℝ³} {t : ℝ}
    (hf : HasDerivAt f f' t) (h0 : f t ≠ 0) :
    HasDerivAt (fun s ↦ ‖f s‖) (⟪‖f t‖⁻¹ • f t, f'⟫) t := by
  have hsq := hf.norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr h0))
  have heq : (fun s ↦ √(‖f s‖ ^ 2)) = fun s ↦ ‖f s‖ :=
    funext fun _ ↦ Real.sqrt_sq (norm_nonneg _)
  rw [heq, Real.sqrt_sq (norm_nonneg _), mul_div_mul_left _ _ two_ne_zero] at hsq
  refine hsq.congr_deriv ?_
  simp only [real_inner_smul_left, inv_mul_eq_div]

private lemma differentiableAt_darboux_along {σ : ℝ² → ℝ³} {γ : ℝ → ℝ²} {p v : ℝ²} {t₀ : ℝ}
    (hγ0 : γ t₀ = p) (hγ : HasDerivAt γ v t₀) (hσ : ContDiffAt ℝ 2 σ p)
    (hnc : normalCross σ p ≠ 0) :
    (∀ᶠ t in 𝓝 t₀, normalCross σ (γ t) ≠ 0) ∧
    DifferentiableAt ℝ (fun t ↦ growthSpeed σ (γ t)) t₀ ∧
    DifferentiableAt ℝ (fun t ↦ lateralSpeed σ (γ t)) t₀ ∧
    DifferentiableAt ℝ (fun t ↦ unitE1 σ (γ t)) t₀ ∧
    DifferentiableAt ℝ (fun t ↦ unitE2 σ (γ t)) t₀ ∧
    DifferentiableAt ℝ (fun t ↦ unitNormal σ (γ t)) t₀ ∧
    DifferentiableAt ℝ (fun t ↦ unitE1Perp σ (γ t)) t₀ ∧
    DifferentiableAt ℝ (fun t ↦ unitE2Perp σ (γ t)) t₀ ∧
    DifferentiableAt ℝ (fun t ↦ coordAngle σ (γ t)) t₀ := by
  have ht0 := hasDerivAt_paramTangent_along hγ0 hγ hσ 0
  have ht1 := hasDerivAt_paramTangent_along hγ0 hγ hσ 1
  have hv_ne : paramTangent σ (γ t₀) 0 ≠ 0 := by
    rw [hγ0]; exact norm_pos_iff.mp (growthSpeed_pos hnc)
  have hu_ne : paramTangent σ (γ t₀) 1 ≠ 0 := by
    rw [hγ0]; exact norm_pos_iff.mp (lateralSpeed_pos hnc)
  have hv_diff : DifferentiableAt ℝ (fun t ↦ growthSpeed σ (γ t)) t₀ :=
    (hasDerivAt_norm_curve ht0 hv_ne).differentiableAt
  have hu_diff : DifferentiableAt ℝ (fun t ↦ lateralSpeed σ (γ t)) t₀ :=
    (hasDerivAt_norm_curve ht1 hu_ne).differentiableAt
  have hv0 : growthSpeed σ (γ t₀) ≠ 0 := by rw [hγ0]; exact (growthSpeed_pos hnc).ne'
  have hu0 : lateralSpeed σ (γ t₀) ≠ 0 := by rw [hγ0]; exact (lateralSpeed_pos hnc).ne'
  have he1_diff : DifferentiableAt ℝ (fun t ↦ unitE1 σ (γ t)) t₀ :=
    (hv_diff.inv hv0).smul ht0.differentiableAt
  have he2_diff : DifferentiableAt ℝ (fun t ↦ unitE2 σ (γ t)) t₀ :=
    (hu_diff.inv hu0).smul ht1.differentiableAt
  have hnc_curve := hasDerivAt_cross3 ht0 ht1
  have hfn_nc : (fun t ↦ cross3 (paramTangent σ (γ t) 0) (paramTangent σ (γ t) 1)) =
      fun t ↦ normalCross σ (γ t) := funext fun t ↦ (normalCross_eq_cross3 σ (γ t)).symm
  rw [hfn_nc] at hnc_curve
  have hnc_ne : normalCross σ (γ t₀) ≠ 0 := by rw [hγ0]; exact hnc
  have hev_nc : ∀ᶠ t in 𝓝 t₀, normalCross σ (γ t) ≠ 0 :=
    hnc_curve.continuousAt.eventually_ne hnc_ne
  have hn_norm_diff : DifferentiableAt ℝ (fun t ↦ ‖normalCross σ (γ t)‖) t₀ :=
    (hasDerivAt_norm_curve hnc_curve hnc_ne).differentiableAt
  have hn_diff : DifferentiableAt ℝ (fun t ↦ unitNormal σ (γ t)) t₀ :=
    (hn_norm_diff.inv (norm_ne_zero_iff.mpr hnc_ne)).smul hnc_curve.differentiableAt
  have he1p_diff : DifferentiableAt ℝ (fun t ↦ unitE1Perp σ (γ t)) t₀ := by
    have hfn : (fun t ↦ cross3 (unitNormal σ (γ t)) (unitE1 σ (γ t))) =
        fun t ↦ unitE1Perp σ (γ t) := funext fun t ↦ (unitE1Perp_eq_cross3 σ (γ t)).symm
    rw [← hfn]; exact (hasDerivAt_cross3 hn_diff.hasDerivAt he1_diff.hasDerivAt).differentiableAt
  have he2p_diff : DifferentiableAt ℝ (fun t ↦ unitE2Perp σ (γ t)) t₀ := by
    have hfn : (fun t ↦ cross3 (unitNormal σ (γ t)) (unitE2 σ (γ t))) =
        fun t ↦ unitE2Perp σ (γ t) := funext fun t ↦ (unitE2Perp_eq_cross3 σ (γ t)).symm
    rw [← hfn]; exact (hasDerivAt_cross3 hn_diff.hasDerivAt he2_diff.hasDerivAt).differentiableAt
  have hcos_diff := he1_diff.inner ℝ he2_diff
  have habs := abs_lt.mp (abs_inner_unitE1_unitE2_lt_one hnc)
  have hlt1 : ⟪unitE1 σ (γ t₀), unitE2 σ (γ t₀)⟫ < 1 := by
    rw [hγ0]; exact habs.2
  have hgt1 : -1 < ⟪unitE1 σ (γ t₀), unitE2 σ (γ t₀)⟫ := by
    rw [hγ0]; exact habs.1
  have hθ_diff : DifferentiableAt ℝ (fun t ↦ coordAngle σ (γ t)) t₀ :=
    ((Real.hasDerivAt_arccos hgt1.ne' hlt1.ne).comp t₀ hcos_diff.hasDerivAt).differentiableAt
  exact ⟨hev_nc, hv_diff, hu_diff, he1_diff, he2_diff, hn_diff, he1p_diff, he2p_diff, hθ_diff⟩

private lemma inner_deriv_eq_zero_of_norm_one {f : ℝ → ℝ³} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hunit : ∀ᶠ s in 𝓝 t, ‖f s‖ = 1) :
    ⟪f t, deriv f t⟫ = 0 := by
  have hsq : (fun s ↦ ⟪f s, f s⟫) =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
    hunit.mono fun s hs ↦ show ⟪f s, f s⟫ = 1 by rw [real_inner_self_eq_norm_sq, hs, one_pow]
  have h0 := (hf.hasDerivAt.inner ℝ hf.hasDerivAt).unique
    ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hsq)
  rw [real_inner_comm (f t) (deriv f t)] at h0
  linarith

private lemma inner_deriv_orthogonal_pair {f g : ℝ → ℝ³} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t)
    (horth : ∀ᶠ s in 𝓝 t, ⟪f s, g s⟫ = 0) :
    ⟪f t, deriv g t⟫ = -⟪deriv f t, g t⟫ := by
  have h0 := (hf.hasDerivAt.inner ℝ hg.hasDerivAt).unique
    ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq horth)
  linarith

/-- First Darboux equation along the `t`-curve (`\ref{darboux}`, eq. 17). -/
theorem deriv_unitE1_along_t {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) :
    deriv (fun s ↦ unitE1 σ (toLp 2 ![s, p 1])) (p 0) =
      growthSpeed σ p •
        (geodesicCurv1 σ p • unitE1Perp σ p + normalCurv1 σ p • unitNormal σ p) := by
  have h0 := sliceT_self p
  have hd := differentiableAt_darboux_along h0 (hasDerivAt_sliceT p (p 0)) hσ hnc
  have hf := isRightHandedFrame3_darboux1 hnc
  let w := deriv (fun s ↦ unitE1 σ (toLp 2 ![s, p 1])) (p 0)
  have hw1 : ⟪unitE1 σ p, w⟫ = 0 := by
    simpa [h0] using inner_deriv_eq_zero_of_norm_one hd.2.2.2.1 (hd.1.mono fun _ h ↦ norm_unitE1 h)
  have hw2 : ⟪unitE1Perp σ p, w⟫ = growthSpeed σ p * geodesicCurv1 σ p := by
    rw [geodesicCurv1_def, real_inner_comm, mul_inv_cancel_left₀ (growthSpeed_pos hnc).ne']
  have hw3 : ⟪unitNormal σ p, w⟫ = growthSpeed σ p * normalCurv1 σ p := by
    rw [normalCurv1_def, real_inner_comm, mul_inv_cancel_left₀ (growthSpeed_pos hnc).ne']
  exact (hf.eq_inner_smul_add w).trans (by rw [hw1, hw2, hw3]; module)

/-- Second Darboux equation along the `t`-curve (`\ref{darboux}`, eq. 17). -/
theorem deriv_unitE1Perp_along_t {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) :
    deriv (fun s ↦ unitE1Perp σ (toLp 2 ![s, p 1])) (p 0) =
      growthSpeed σ p •
        (-geodesicCurv1 σ p • unitE1 σ p + geodesicTorsion1 σ p • unitNormal σ p) := by
  have h0 := sliceT_self p
  have hd := differentiableAt_darboux_along h0 (hasDerivAt_sliceT p (p 0)) hσ hnc
  have hf := isRightHandedFrame3_darboux1 hnc
  let w := deriv (fun s ↦ unitE1Perp σ (toLp 2 ![s, p 1])) (p 0)
  have hw2 : ⟪unitE1Perp σ p, w⟫ = 0 := by
    simpa [h0] using inner_deriv_eq_zero_of_norm_one hd.2.2.2.2.2.2.1
      (hd.1.mono fun _ h ↦ (isRightHandedFrame3_darboux1 h).norm_n)
  have hw1 : ⟪unitE1 σ p, w⟫ = -(growthSpeed σ p * geodesicCurv1 σ p) := by
    have horth := inner_deriv_orthogonal_pair hd.2.2.2.1 hd.2.2.2.2.2.2.1
      (hd.1.mono fun _ h ↦ (isRightHandedFrame3_darboux1 h).inner_t_n)
    simp only [h0] at horth
    rw [horth, geodesicCurv1_def, mul_inv_cancel_left₀ (growthSpeed_pos hnc).ne']
  have hw3 : ⟪unitNormal σ p, w⟫ = growthSpeed σ p * geodesicTorsion1 σ p := by
    rw [geodesicTorsion1_def, real_inner_comm, mul_inv_cancel_left₀ (growthSpeed_pos hnc).ne']
  exact (hf.eq_inner_smul_add w).trans (by rw [hw1, hw2, hw3]; module)

/-- Third Darboux equation along the `t`-curve (`\ref{darboux}`, eq. 17). -/
theorem deriv_unitNormal_along_t {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) :
    deriv (fun s ↦ unitNormal σ (toLp 2 ![s, p 1])) (p 0) =
      growthSpeed σ p •
        (-normalCurv1 σ p • unitE1 σ p - geodesicTorsion1 σ p • unitE1Perp σ p) := by
  have h0 := sliceT_self p
  have hd := differentiableAt_darboux_along h0 (hasDerivAt_sliceT p (p 0)) hσ hnc
  have hf := isRightHandedFrame3_darboux1 hnc
  let w := deriv (fun s ↦ unitNormal σ (toLp 2 ![s, p 1])) (p 0)
  have hw3 : ⟪unitNormal σ p, w⟫ = 0 := by
    simpa [h0] using inner_deriv_eq_zero_of_norm_one hd.2.2.2.2.2.1
      (hd.1.mono fun _ h ↦ norm_unitNormal_of_ne_zero h)
  have hw1 : ⟪unitE1 σ p, w⟫ = -(growthSpeed σ p * normalCurv1 σ p) := by
    have horth := inner_deriv_orthogonal_pair hd.2.2.2.1 hd.2.2.2.2.2.1
      (Filter.Eventually.of_forall fun _ ↦ by
        rw [real_inner_comm]; exact inner_unitNormal_unitE1 _ _)
    simp only [h0] at horth
    rw [horth, normalCurv1_def, mul_inv_cancel_left₀ (growthSpeed_pos hnc).ne']
  have hw2 : ⟪unitE1Perp σ p, w⟫ = -(growthSpeed σ p * geodesicTorsion1 σ p) := by
    have horth := inner_deriv_orthogonal_pair hd.2.2.2.2.2.2.1 hd.2.2.2.2.2.1
      (hd.1.mono fun _ h ↦ (isRightHandedFrame3_darboux1 h).inner_n_b)
    simp only [h0] at horth
    rw [horth, geodesicTorsion1_def, mul_inv_cancel_left₀ (growthSpeed_pos hnc).ne']
  exact (hf.eq_inner_smul_add w).trans (by rw [hw1, hw2, hw3]; module)

/-- First Darboux equation along the `x`-curve (`\ref{darboux}`, eq. 17). -/
theorem deriv_unitE2_along_x {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) :
    deriv (fun y ↦ unitE2 σ (toLp 2 ![p 0, y])) (p 1) =
      lateralSpeed σ p •
        (geodesicCurv2 σ p • unitE2Perp σ p + normalCurv2 σ p • unitNormal σ p) := by
  have h0 := sliceT_self p
  have hd := differentiableAt_darboux_along h0 (hasDerivAt_sliceX p (p 1)) hσ hnc
  have hf := isRightHandedFrame3_darboux2 hnc
  let w := deriv (fun y ↦ unitE2 σ (toLp 2 ![p 0, y])) (p 1)
  have hw1 : ⟪unitE2 σ p, w⟫ = 0 := by
    simpa [h0] using
      inner_deriv_eq_zero_of_norm_one hd.2.2.2.2.1 (hd.1.mono fun _ h ↦ norm_unitE2 h)
  have hw2 : ⟪unitE2Perp σ p, w⟫ = lateralSpeed σ p * geodesicCurv2 σ p := by
    rw [geodesicCurv2_def, real_inner_comm, mul_inv_cancel_left₀ (lateralSpeed_pos hnc).ne']
  have hw3 : ⟪unitNormal σ p, w⟫ = lateralSpeed σ p * normalCurv2 σ p := by
    rw [normalCurv2_def, real_inner_comm, mul_inv_cancel_left₀ (lateralSpeed_pos hnc).ne']
  exact (hf.eq_inner_smul_add w).trans (by rw [hw1, hw2, hw3]; module)

/-- Second Darboux equation along the `x`-curve (`\ref{darboux}`, eq. 17). -/
theorem deriv_unitE2Perp_along_x {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) :
    deriv (fun y ↦ unitE2Perp σ (toLp 2 ![p 0, y])) (p 1) =
      lateralSpeed σ p •
        (-geodesicCurv2 σ p • unitE2 σ p + geodesicTorsion2 σ p • unitNormal σ p) := by
  have h0 := sliceT_self p
  have hd := differentiableAt_darboux_along h0 (hasDerivAt_sliceX p (p 1)) hσ hnc
  have hf := isRightHandedFrame3_darboux2 hnc
  let w := deriv (fun y ↦ unitE2Perp σ (toLp 2 ![p 0, y])) (p 1)
  have hw2 : ⟪unitE2Perp σ p, w⟫ = 0 := by
    simpa [h0] using inner_deriv_eq_zero_of_norm_one hd.2.2.2.2.2.2.2.1
      (hd.1.mono fun _ h ↦ (isRightHandedFrame3_darboux2 h).norm_n)
  have hw1 : ⟪unitE2 σ p, w⟫ = -(lateralSpeed σ p * geodesicCurv2 σ p) := by
    have horth := inner_deriv_orthogonal_pair hd.2.2.2.2.1 hd.2.2.2.2.2.2.2.1
      (hd.1.mono fun _ h ↦ (isRightHandedFrame3_darboux2 h).inner_t_n)
    simp only [h0] at horth
    rw [horth, geodesicCurv2_def, mul_inv_cancel_left₀ (lateralSpeed_pos hnc).ne']
  have hw3 : ⟪unitNormal σ p, w⟫ = lateralSpeed σ p * geodesicTorsion2 σ p := by
    rw [geodesicTorsion2_def, real_inner_comm, mul_inv_cancel_left₀ (lateralSpeed_pos hnc).ne']
  exact (hf.eq_inner_smul_add w).trans (by rw [hw1, hw2, hw3]; module)

/-- Third Darboux equation along the `x`-curve (`\ref{darboux}`, eq. 17). -/
theorem deriv_unitNormal_along_x {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) :
    deriv (fun y ↦ unitNormal σ (toLp 2 ![p 0, y])) (p 1) =
      lateralSpeed σ p •
        (-normalCurv2 σ p • unitE2 σ p - geodesicTorsion2 σ p • unitE2Perp σ p) := by
  have h0 := sliceT_self p
  have hd := differentiableAt_darboux_along h0 (hasDerivAt_sliceX p (p 1)) hσ hnc
  have hf := isRightHandedFrame3_darboux2 hnc
  let w := deriv (fun y ↦ unitNormal σ (toLp 2 ![p 0, y])) (p 1)
  have hw3 : ⟪unitNormal σ p, w⟫ = 0 := by
    simpa [h0] using inner_deriv_eq_zero_of_norm_one hd.2.2.2.2.2.1
      (hd.1.mono fun _ h ↦ norm_unitNormal_of_ne_zero h)
  have hw1 : ⟪unitE2 σ p, w⟫ = -(lateralSpeed σ p * normalCurv2 σ p) := by
    have horth := inner_deriv_orthogonal_pair hd.2.2.2.2.1 hd.2.2.2.2.2.1
      (Filter.Eventually.of_forall fun _ ↦ by
        rw [real_inner_comm]; exact inner_unitNormal_unitE2 _ _)
    simp only [h0] at horth
    rw [horth, normalCurv2_def, mul_inv_cancel_left₀ (lateralSpeed_pos hnc).ne']
  have hw2 : ⟪unitE2Perp σ p, w⟫ = -(lateralSpeed σ p * geodesicTorsion2 σ p) := by
    have horth := inner_deriv_orthogonal_pair hd.2.2.2.2.2.2.2.1 hd.2.2.2.2.2.1
      (hd.1.mono fun _ h ↦ (isRightHandedFrame3_darboux2 h).inner_n_b)
    simp only [h0] at horth
    rw [horth, geodesicTorsion2_def, mul_inv_cancel_left₀ (lateralSpeed_pos hnc).ne']
  exact (hf.eq_inner_smul_add w).trans (by rw [hw1, hw2, hw3]; module)

/-- Explicit metric tensor `g_{ij}` in terms of speeds `v, u` and coordinate angle `θ` (eq. 18). -/
theorem firstFundForm_eq_speeds_angle {σ : ℝ² → ℝ³} {p : ℝ²} (hnc : normalCross σ p ≠ 0) :
    firstFundForm σ p =
      !![growthSpeed σ p ^ 2, growthSpeed σ p * lateralSpeed σ p * Real.cos (coordAngle σ p);
         growthSpeed σ p * lateralSpeed σ p * Real.cos (coordAngle σ p), lateralSpeed σ p ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · simp only [firstFundForm_apply, Matrix.of_apply, Matrix.cons_val_zero,
      real_inner_self_eq_norm_sq, ← growthSpeed_def]
  · simp only [firstFundForm_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      paramTangent_zero_eq_smul hnc, paramTangent_one_eq_smul hnc, real_inner_smul_left,
      real_inner_smul_right, ← cos_coordAngle]
    ring
  · simp only [firstFundForm_apply, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      paramTangent_zero_eq_smul hnc, paramTangent_one_eq_smul hnc, real_inner_smul_left,
      real_inner_smul_right]
    rw [real_inner_comm, ← cos_coordAngle]
    ring
  · simp only [firstFundForm_apply, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      real_inner_self_eq_norm_sq, ← lateralSpeed_def]

/-- Explicit inverse metric tensor `g^{ij}` in terms of `v, u, θ` (eq. 19). -/
theorem invFirstFundForm_eq_speeds_angle {σ : ℝ² → ℝ³} {p : ℝ²} (hnc : normalCross σ p ≠ 0) :
    invFirstFundForm σ p =
      !![1 / (growthSpeed σ p ^ 2 * Real.sin (coordAngle σ p) ^ 2),
         -Real.cos (coordAngle σ p) /
           (growthSpeed σ p * lateralSpeed σ p * Real.sin (coordAngle σ p) ^ 2);
         -Real.cos (coordAngle σ p) /
           (growthSpeed σ p * lateralSpeed σ p * Real.sin (coordAngle σ p) ^ 2),
         1 / (lateralSpeed σ p ^ 2 * Real.sin (coordAngle σ p) ^ 2)] := by
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    !![1 / (growthSpeed σ p ^ 2 * Real.sin (coordAngle σ p) ^ 2),
       -Real.cos (coordAngle σ p) /
         (growthSpeed σ p * lateralSpeed σ p * Real.sin (coordAngle σ p) ^ 2);
       -Real.cos (coordAngle σ p) /
         (growthSpeed σ p * lateralSpeed σ p * Real.sin (coordAngle σ p) ^ 2),
       1 / (lateralSpeed σ p ^ 2 * Real.sin (coordAngle σ p) ^ 2)]
  have hv : growthSpeed σ p ≠ 0 := (growthSpeed_pos hnc).ne'
  have hu : lateralSpeed σ p ≠ 0 := (lateralSpeed_pos hnc).ne'
  have hs : Real.sin (coordAngle σ p) ≠ 0 := (sin_coordAngle_pos hnc).ne'
  have hcs := Real.cos_sq_add_sin_sq (coordAngle σ p)
  have hmul : firstFundForm σ p * M = 1 := by
    rw [firstFundForm_eq_speeds_angle hnc]
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · simp only [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.one_apply, ↓reduceIte]
      field_simp [hv, hu, hs]; linarith
    · simp only [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.one_apply, Fin.ext_iff, zero_ne_one, ↓reduceIte]
      field_simp [hv, hu, hs]; ring
    · simp only [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero, Matrix.one_apply, Fin.ext_iff, one_ne_zero, ↓reduceIte]
      field_simp [hv, hu, hs]; ring
    · simp only [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero, Matrix.one_apply, ↓reduceIte]
      field_simp [hv, hu, hs]; linarith
  have hleft := congrArg (fun N ↦ invFirstFundForm σ p * N) hmul
  simp only [← Matrix.mul_assoc, invFirstFundForm_mul_firstFundForm hnc, Matrix.one_mul,
    Matrix.mul_one] at hleft
  exact hleft.symm

private lemma paramSecondDeriv_zero_zero_eq {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) :
    paramSecondDeriv σ p 0 0 =
      deriv (fun s ↦ growthSpeed σ (toLp 2 ![s, p 1])) (p 0) • unitE1 σ p +
        (growthSpeed σ p ^ 2 * geodesicCurv1 σ p) • unitE1Perp σ p +
        (growthSpeed σ p ^ 2 * normalCurv1 σ p) • unitNormal σ p := by
  have h0 := sliceT_self p
  have hd := differentiableAt_darboux_along h0 (hasDerivAt_sliceT p (p 0)) hσ hnc
  have heq : (fun s ↦ growthSpeed σ (toLp 2 ![s, p 1]) • unitE1 σ (toLp 2 ![s, p 1])) =ᶠ[𝓝 (p 0)]
      fun s ↦ paramTangent σ (toLp 2 ![s, p 1]) 0 :=
    hd.1.mono fun s hs ↦ (paramTangent_zero_eq_smul hs).symm
  have huniq := (hasDerivAt_paramTangent_along h0 (hasDerivAt_sliceT p (p 0)) hσ 0).unique
    ((hd.2.1.hasDerivAt.smul hd.2.2.2.1.hasDerivAt).congr_of_eventuallyEq heq.symm)
  have huniq' : paramSecondDeriv σ p 0 0 =
      growthSpeed σ p • deriv (fun s ↦ unitE1 σ (toLp 2 ![s, p 1])) (p 0) +
        deriv (fun s ↦ growthSpeed σ (toLp 2 ![s, p 1])) (p 0) • unitE1 σ p := by
    simpa [h0] using huniq
  rw [huniq', deriv_unitE1_along_t hσ hnc]
  module

private lemma paramSecondDeriv_one_one_eq {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) :
    paramSecondDeriv σ p 1 1 =
      deriv (fun y ↦ lateralSpeed σ (toLp 2 ![p 0, y])) (p 1) • unitE2 σ p +
        (lateralSpeed σ p ^ 2 * geodesicCurv2 σ p) • unitE2Perp σ p +
        (lateralSpeed σ p ^ 2 * normalCurv2 σ p) • unitNormal σ p := by
  have h0 := sliceT_self p
  have hd := differentiableAt_darboux_along h0 (hasDerivAt_sliceX p (p 1)) hσ hnc
  have heq : (fun y ↦ lateralSpeed σ (toLp 2 ![p 0, y]) • unitE2 σ (toLp 2 ![p 0, y])) =ᶠ[𝓝 (p 1)]
      fun y ↦ paramTangent σ (toLp 2 ![p 0, y]) 1 :=
    hd.1.mono fun y hy ↦ (paramTangent_one_eq_smul hy).symm
  have huniq := (hasDerivAt_paramTangent_along h0 (hasDerivAt_sliceX p (p 1)) hσ 1).unique
    ((hd.2.2.1.hasDerivAt.smul hd.2.2.2.2.1.hasDerivAt).congr_of_eventuallyEq heq.symm)
  have huniq' : paramSecondDeriv σ p 1 1 =
      lateralSpeed σ p • deriv (fun y ↦ unitE2 σ (toLp 2 ![p 0, y])) (p 1) +
        deriv (fun y ↦ lateralSpeed σ (toLp 2 ![p 0, y])) (p 1) • unitE2 σ p := by
    simpa [h0] using huniq
  rw [huniq', deriv_unitE2_along_x hσ hnc]
  module

private lemma paramSecondDeriv_zero_one_eq {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0)
    (hθt : HasDerivAt (fun s ↦ coordAngle σ (toLp 2 ![s, p 1])) 0 (p 0)) :
    paramSecondDeriv σ p 0 1 =
      deriv (fun s ↦ lateralSpeed σ (toLp 2 ![s, p 1])) (p 0) • unitE2 σ p +
        (lateralSpeed σ p * growthSpeed σ p * geodesicCurv1 σ p) • unitE2Perp σ p +
        (lateralSpeed σ p * growthSpeed σ p *
          (normalCurv1 σ p * Real.cos (coordAngle σ p) +
            geodesicTorsion1 σ p * Real.sin (coordAngle σ p))) • unitNormal σ p := by
  have h0 := sliceT_self p
  have hd := differentiableAt_darboux_along h0 (hasDerivAt_sliceT p (p 0)) hσ hnc
  have hcos : HasDerivAt (fun s ↦ Real.cos (coordAngle σ (toLp 2 ![s, p 1]))) 0 (p 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (Real.hasDerivAt_cos (coordAngle σ (toLp 2 ![p 0, p 1]))).comp (p 0) hθt
  have hsin : HasDerivAt (fun s ↦ Real.sin (coordAngle σ (toLp 2 ![s, p 1]))) 0 (p 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (Real.hasDerivAt_sin (coordAngle σ (toLp 2 ![p 0, p 1]))).comp (p 0) hθt
  have he2_eq : (fun s ↦ Real.cos (coordAngle σ (toLp 2 ![s, p 1])) • unitE1 σ (toLp 2 ![s, p 1]) +
      Real.sin (coordAngle σ (toLp 2 ![s, p 1])) • unitE1Perp σ (toLp 2 ![s, p 1])) =ᶠ[𝓝 (p 0)]
      fun s ↦ unitE2 σ (toLp 2 ![s, p 1]) :=
    hd.1.mono fun s hs ↦ (unitE2_eq_cos_sin hs).symm
  have he2_deriv : deriv (fun s ↦ unitE2 σ (toLp 2 ![s, p 1])) (p 0) =
      Real.cos (coordAngle σ p) • deriv (fun s ↦ unitE1 σ (toLp 2 ![s, p 1])) (p 0) +
        Real.sin (coordAngle σ p) • deriv (fun s ↦ unitE1Perp σ (toLp 2 ![s, p 1])) (p 0) := by
    have hu := hd.2.2.2.2.1.hasDerivAt.unique
      (((hcos.smul hd.2.2.2.1.hasDerivAt).add
        (hsin.smul hd.2.2.2.2.2.2.1.hasDerivAt)).congr_of_eventuallyEq he2_eq.symm)
    simp only [h0] at hu
    rw [hu]
    module
  have heq : (fun s ↦ lateralSpeed σ (toLp 2 ![s, p 1]) • unitE2 σ (toLp 2 ![s, p 1])) =ᶠ[𝓝 (p 0)]
      fun s ↦ paramTangent σ (toLp 2 ![s, p 1]) 1 :=
    hd.1.mono fun s hs ↦ (paramTangent_one_eq_smul hs).symm
  have huniq := (hasDerivAt_paramTangent_along h0 (hasDerivAt_sliceT p (p 0)) hσ 1).unique
    ((hd.2.2.1.hasDerivAt.smul hd.2.2.2.2.1.hasDerivAt).congr_of_eventuallyEq heq.symm)
  have huniq' : paramSecondDeriv σ p 0 1 =
      lateralSpeed σ p • deriv (fun s ↦ unitE2 σ (toLp 2 ![s, p 1])) (p 0) +
        deriv (fun s ↦ lateralSpeed σ (toLp 2 ![s, p 1])) (p 0) • unitE2 σ p := by
    simpa [h0] using huniq
  rw [huniq', he2_deriv, deriv_unitE1_along_t hσ hnc, deriv_unitE1Perp_along_t hσ hnc,
    unitE2Perp_eq_cos_sub_sin hnc]
  module

private lemma paramSecondDeriv_one_zero_eq {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) :
    paramSecondDeriv σ p 1 0 =
      deriv (fun y ↦ growthSpeed σ (toLp 2 ![p 0, y])) (p 1) • unitE1 σ p +
        (growthSpeed σ p *
          (lateralSpeed σ p * geodesicCurv2 σ p -
            deriv (fun y ↦ coordAngle σ (toLp 2 ![p 0, y])) (p 1))) • unitE1Perp σ p +
        (growthSpeed σ p * lateralSpeed σ p *
          (normalCurv2 σ p * Real.cos (coordAngle σ p) -
            geodesicTorsion2 σ p * Real.sin (coordAngle σ p))) • unitNormal σ p := by
  have h0 := sliceT_self p
  have hd := differentiableAt_darboux_along h0 (hasDerivAt_sliceX p (p 1)) hσ hnc
  let θx := deriv (fun y ↦ coordAngle σ (toLp 2 ![p 0, y])) (p 1)
  have hcos : HasDerivAt (fun y ↦ Real.cos (coordAngle σ (toLp 2 ![p 0, y])))
      (-Real.sin (coordAngle σ p) * θx) (p 1) := by
    simpa only [Function.comp_def, h0, θx] using
      (Real.hasDerivAt_cos (coordAngle σ (toLp 2 ![p 0, p 1]))).comp (p 1)
        hd.2.2.2.2.2.2.2.2.hasDerivAt
  have hsin : HasDerivAt (fun y ↦ Real.sin (coordAngle σ (toLp 2 ![p 0, y])))
      (Real.cos (coordAngle σ p) * θx) (p 1) := by
    simpa only [Function.comp_def, h0, θx] using
      (Real.hasDerivAt_sin (coordAngle σ (toLp 2 ![p 0, p 1]))).comp (p 1)
        hd.2.2.2.2.2.2.2.2.hasDerivAt
  have he1_eq : (fun y ↦ Real.cos (coordAngle σ (toLp 2 ![p 0, y])) • unitE2 σ (toLp 2 ![p 0, y]) -
      Real.sin (coordAngle σ (toLp 2 ![p 0, y])) • unitE2Perp σ (toLp 2 ![p 0, y])) =ᶠ[𝓝 (p 1)]
      fun y ↦ unitE1 σ (toLp 2 ![p 0, y]) :=
    hd.1.mono fun y hy ↦ (unitE1_eq_cos_sub_sin hy).symm
  have he1_deriv : deriv (fun y ↦ unitE1 σ (toLp 2 ![p 0, y])) (p 1) =
      (-Real.sin (coordAngle σ p) * θx) • unitE2 σ p +
        Real.cos (coordAngle σ p) • deriv (fun y ↦ unitE2 σ (toLp 2 ![p 0, y])) (p 1) -
        ((Real.cos (coordAngle σ p) * θx) • unitE2Perp σ p +
          Real.sin (coordAngle σ p) • deriv (fun y ↦ unitE2Perp σ (toLp 2 ![p 0, y])) (p 1)) := by
    have hu := hd.2.2.2.1.hasDerivAt.unique
      (((hcos.smul hd.2.2.2.2.1.hasDerivAt).sub
        (hsin.smul hd.2.2.2.2.2.2.2.1.hasDerivAt)).congr_of_eventuallyEq he1_eq.symm)
    simp only [h0] at hu
    rw [hu]
    module
  have heq : (fun y ↦ growthSpeed σ (toLp 2 ![p 0, y]) • unitE1 σ (toLp 2 ![p 0, y])) =ᶠ[𝓝 (p 1)]
      fun y ↦ paramTangent σ (toLp 2 ![p 0, y]) 0 :=
    hd.1.mono fun y hy ↦ (paramTangent_zero_eq_smul hy).symm
  have huniq := (hasDerivAt_paramTangent_along h0 (hasDerivAt_sliceX p (p 1)) hσ 0).unique
    ((hd.2.1.hasDerivAt.smul hd.2.2.2.1.hasDerivAt).congr_of_eventuallyEq heq.symm)
  have huniq' : paramSecondDeriv σ p 1 0 =
      growthSpeed σ p • deriv (fun y ↦ unitE1 σ (toLp 2 ![p 0, y])) (p 1) +
        deriv (fun y ↦ growthSpeed σ (toLp 2 ![p 0, y])) (p 1) • unitE1 σ p := by
    simpa [h0] using huniq
  rw [huniq', he1_deriv, deriv_unitE2_along_x hσ hnc, deriv_unitE2Perp_along_x hσ hnc,
    unitE1Perp_eq_cos_add_sin hnc]
  dsimp [θx]
  module

/-- Explicit second fundamental form matrix `b_{ij}` in terms of Darboux invariants (eq. 20). -/
theorem secondFundFormMat_eq_darboux {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0)
    (hθt : HasDerivAt (fun s ↦ coordAngle σ (toLp 2 ![s, p 1])) 0 (p 0)) :
    secondFundFormMat σ p =
      !![growthSpeed σ p ^ 2 * normalCurv1 σ p,
         growthSpeed σ p * lateralSpeed σ p *
           (normalCurv1 σ p * Real.cos (coordAngle σ p) +
             geodesicTorsion1 σ p * Real.sin (coordAngle σ p));
         growthSpeed σ p * lateralSpeed σ p *
           (normalCurv2 σ p * Real.cos (coordAngle σ p) -
             geodesicTorsion2 σ p * Real.sin (coordAngle σ p)),
         lateralSpeed σ p ^ 2 * normalCurv2 σ p] := by
  have hf1 := isRightHandedFrame3_darboux1 hnc
  have hf2 := isRightHandedFrame3_darboux2 hnc
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · rw [secondFundFormMat_apply, paramSecondDeriv_zero_zero_eq hσ hnc]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, inner_add_left, real_inner_smul_left,
      hf1.inner_t_b, hf1.inner_n_b, hf1.inner_b_b, mul_zero, zero_add, mul_one]
  · rw [secondFundFormMat_apply, paramSecondDeriv_zero_one_eq hσ hnc hθt]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      inner_add_left, real_inner_smul_left, hf2.inner_t_b, hf2.inner_n_b, hf2.inner_b_b,
      mul_zero, zero_add, mul_one]
    ring
  · rw [secondFundFormMat_apply, paramSecondDeriv_one_zero_eq hσ hnc]
    simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      inner_add_left, real_inner_smul_left, hf1.inner_t_b, hf1.inner_n_b, hf1.inner_b_b,
      mul_zero, zero_add, mul_one]
  · rw [secondFundFormMat_apply, paramSecondDeriv_one_one_eq hσ hnc]
    simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      inner_add_left, real_inner_smul_left, hf2.inner_t_b, hf2.inner_n_b, hf2.inner_b_b,
      mul_zero, zero_add, mul_one]

/-- `Γ¹₁₁ = v_t / v - (v κ_{g1} cos θ) / sin θ` (`\ref{chris_b}`, eq. 21). -/
theorem christoffelSecond_zero_zero_zero {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) :
    christoffelSecond σ p 0 0 0 =
      deriv (fun s ↦ growthSpeed σ (toLp 2 ![s, p 1])) (p 0) / growthSpeed σ p -
        growthSpeed σ p * geodesicCurv1 σ p * Real.cos (coordAngle σ p) /
          Real.sin (coordAngle σ p) := by
  have hf2 := isRightHandedFrame3_darboux2 hnc
  have hv : growthSpeed σ p ≠ 0 := (growthSpeed_pos hnc).ne'
  have hs : Real.sin (coordAngle σ p) ≠ 0 := (sin_coordAngle_pos hnc).ne'
  rw [christoffelSecond_eq_inner_reciprocal, reciprocalTangent_zero_eq hnc,
    paramSecondDeriv_zero_zero_eq hσ hnc, unitE1_eq_cos_sub_sin hnc, unitE1Perp_eq_cos_add_sin hnc]
  simp only [real_inner_smul_right, inner_add_left, inner_sub_left, real_inner_smul_left,
    hf2.inner_t_n, hf2.inner_n_n, hf2.inner_b_n]
  field_simp [hv, hs]; ring

/-- `Γ²₁₁ = (v² κ_{g1}) / (u sin θ)` (`\ref{chris_b}`, eq. 21). -/
theorem christoffelSecond_one_zero_zero {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) :
    christoffelSecond σ p 1 0 0 =
      growthSpeed σ p ^ 2 * geodesicCurv1 σ p /
        (lateralSpeed σ p * Real.sin (coordAngle σ p)) := by
  have hf1 := isRightHandedFrame3_darboux1 hnc
  have hu : lateralSpeed σ p ≠ 0 := (lateralSpeed_pos hnc).ne'
  have hs : Real.sin (coordAngle σ p) ≠ 0 := (sin_coordAngle_pos hnc).ne'
  rw [christoffelSecond_eq_inner_reciprocal, reciprocalTangent_one_eq hnc,
    paramSecondDeriv_zero_zero_eq hσ hnc]
  simp only [real_inner_smul_right, inner_add_left, real_inner_smul_left,
    hf1.inner_t_n, hf1.inner_n_n, hf1.inner_b_n]
  field_simp [hu, hs]; ring

/-- `Γ¹₁₂ = v_x / v + (θ_x - u κ_{g2}) cos θ / sin θ` (`\ref{chris_b}`, eq. 21). -/
theorem christoffelSecond_zero_zero_one {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) :
    christoffelSecond σ p 0 0 1 =
      deriv (fun y ↦ growthSpeed σ (toLp 2 ![p 0, y])) (p 1) / growthSpeed σ p +
        (deriv (fun y ↦ coordAngle σ (toLp 2 ![p 0, y])) (p 1) -
          lateralSpeed σ p * geodesicCurv2 σ p) * Real.cos (coordAngle σ p) /
          Real.sin (coordAngle σ p) := by
  have hf2 := isRightHandedFrame3_darboux2 hnc
  have hv : growthSpeed σ p ≠ 0 := (growthSpeed_pos hnc).ne'
  have hs : Real.sin (coordAngle σ p) ≠ 0 := (sin_coordAngle_pos hnc).ne'
  rw [christoffelSecond_comm hσ, christoffelSecond_eq_inner_reciprocal,
    reciprocalTangent_zero_eq hnc, paramSecondDeriv_one_zero_eq hσ hnc,
    unitE1_eq_cos_sub_sin hnc, unitE1Perp_eq_cos_add_sin hnc]
  simp only [real_inner_smul_right, inner_add_left, inner_sub_left, real_inner_smul_left,
    hf2.inner_t_n, hf2.inner_n_n, hf2.inner_b_n]
  field_simp [hv, hs]; ring

/-- `Γ²₁₂ = (v κ_{g2}) / sin θ - (v θ_x) / (u sin θ)` (`\ref{chris_b}`, eq. 21). -/
theorem christoffelSecond_one_zero_one {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) :
    christoffelSecond σ p 1 0 1 =
      growthSpeed σ p * geodesicCurv2 σ p / Real.sin (coordAngle σ p) -
        growthSpeed σ p * deriv (fun y ↦ coordAngle σ (toLp 2 ![p 0, y])) (p 1) /
          (lateralSpeed σ p * Real.sin (coordAngle σ p)) := by
  have hf1 := isRightHandedFrame3_darboux1 hnc
  have hu : lateralSpeed σ p ≠ 0 := (lateralSpeed_pos hnc).ne'
  have hs : Real.sin (coordAngle σ p) ≠ 0 := (sin_coordAngle_pos hnc).ne'
  rw [christoffelSecond_comm hσ, christoffelSecond_eq_inner_reciprocal,
    reciprocalTangent_one_eq hnc, paramSecondDeriv_one_zero_eq hσ hnc]
  simp only [real_inner_smul_right, inner_add_left, real_inner_smul_left,
    hf1.inner_t_n, hf1.inner_n_n, hf1.inner_b_n]
  field_simp [hu, hs]; ring

/-- `Γ¹₂₁ = -(u κ_{g1}) / sin θ` (`\ref{chris_b}`, eq. 21, when `θ` is independent of `t`). -/
theorem christoffelSecond_zero_one_zero {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0)
    (hθt : HasDerivAt (fun s ↦ coordAngle σ (toLp 2 ![s, p 1])) 0 (p 0)) :
    christoffelSecond σ p 0 1 0 =
      -(lateralSpeed σ p * geodesicCurv1 σ p / Real.sin (coordAngle σ p)) := by
  have hf2 := isRightHandedFrame3_darboux2 hnc
  have hv : growthSpeed σ p ≠ 0 := (growthSpeed_pos hnc).ne'
  have hs : Real.sin (coordAngle σ p) ≠ 0 := (sin_coordAngle_pos hnc).ne'
  rw [christoffelSecond_comm hσ, christoffelSecond_eq_inner_reciprocal,
    reciprocalTangent_zero_eq hnc, paramSecondDeriv_zero_one_eq hσ hnc hθt]
  simp only [real_inner_smul_right, inner_add_left, real_inner_smul_left,
    hf2.inner_t_n, hf2.inner_n_n, hf2.inner_b_n]
  field_simp [hv, hs]; ring

/-- `Γ²₂₁ = u_t / u + (v κ_{g1} cos θ) / sin θ` (`\ref{chris_b}`, eq. 21, when `θ` is independent
of `t`). -/
theorem christoffelSecond_one_one_zero {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0)
    (hθt : HasDerivAt (fun s ↦ coordAngle σ (toLp 2 ![s, p 1])) 0 (p 0)) :
    christoffelSecond σ p 1 1 0 =
      deriv (fun s ↦ lateralSpeed σ (toLp 2 ![s, p 1])) (p 0) / lateralSpeed σ p +
        growthSpeed σ p * geodesicCurv1 σ p * Real.cos (coordAngle σ p) /
          Real.sin (coordAngle σ p) := by
  have hf1 := isRightHandedFrame3_darboux1 hnc
  have hu : lateralSpeed σ p ≠ 0 := (lateralSpeed_pos hnc).ne'
  have hs : Real.sin (coordAngle σ p) ≠ 0 := (sin_coordAngle_pos hnc).ne'
  rw [christoffelSecond_comm hσ, christoffelSecond_eq_inner_reciprocal,
    reciprocalTangent_one_eq hnc, paramSecondDeriv_zero_one_eq hσ hnc hθt,
    unitE2_eq_cos_sin hnc, unitE2Perp_eq_cos_sub_sin hnc]
  simp only [real_inner_smul_right, inner_add_left, inner_sub_left, real_inner_smul_left,
    hf1.inner_t_n, hf1.inner_n_n, hf1.inner_b_n]
  field_simp [hu, hs]; ring

/-- Corrected formula for `Γ¹₂₂ = -(u² κ_{g2}) / (v sin θ)` (eq. 21). -/
theorem christoffelSecond_zero_one_one {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) :
    christoffelSecond σ p 0 1 1 =
      -(lateralSpeed σ p ^ 2 * geodesicCurv2 σ p /
        (growthSpeed σ p * Real.sin (coordAngle σ p))) := by
  have hf2 := isRightHandedFrame3_darboux2 hnc
  have hv : growthSpeed σ p ≠ 0 := (growthSpeed_pos hnc).ne'
  have hs : Real.sin (coordAngle σ p) ≠ 0 := (sin_coordAngle_pos hnc).ne'
  rw [christoffelSecond_eq_inner_reciprocal, reciprocalTangent_zero_eq hnc,
    paramSecondDeriv_one_one_eq hσ hnc]
  simp only [real_inner_smul_right, inner_add_left, real_inner_smul_left,
    hf2.inner_t_n, hf2.inner_n_n, hf2.inner_b_n]
  field_simp [hv, hs]; ring

/-- Corrected formula for `Γ²₂₂ = u_x / u + (u κ_{g2} cos θ) / sin θ` (eq. 21). -/
theorem christoffelSecond_one_one_one {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) :
    christoffelSecond σ p 1 1 1 =
      deriv (fun y ↦ lateralSpeed σ (toLp 2 ![p 0, y])) (p 1) / lateralSpeed σ p +
        lateralSpeed σ p * geodesicCurv2 σ p * Real.cos (coordAngle σ p) /
          Real.sin (coordAngle σ p) := by
  have hf1 := isRightHandedFrame3_darboux1 hnc
  have hu : lateralSpeed σ p ≠ 0 := (lateralSpeed_pos hnc).ne'
  have hs : Real.sin (coordAngle σ p) ≠ 0 := (sin_coordAngle_pos hnc).ne'
  rw [christoffelSecond_eq_inner_reciprocal, reciprocalTangent_one_eq hnc,
    paramSecondDeriv_one_one_eq hσ hnc, unitE2_eq_cos_sin hnc, unitE2Perp_eq_cos_sub_sin hnc]
  simp only [real_inner_smul_right, inner_add_left, inner_sub_left, real_inner_smul_left,
    hf1.inner_t_n, hf1.inner_n_n, hf1.inner_b_n]
  field_simp [hu, hs]; ring

end DarbouxInvariantsAndChristoffel

/-! ### 4. Covariant derivative of growth velocity and Gauss–Codazzi compatibility -/

section CovariantDerivativeAndCompatibility

/-- Covariant derivative operator `(∇v)(z)` of the growth velocity field `v = ∂σ/∂t` acting on
`z : ℝ³` (`\ref{covariant_def}`, `\ref{eq:covv}`, eqs. 22–23). -/
def covariantDerivVel (σ : ℝ² → ℝ³) (p : ℝ²) (z : ℝ³) : ℝ³ :=
  tangentProj σ p
    (fderiv ℝ (fun q ↦ paramTangent σ q 0) p
      (∑ j : Fin 2, ⟪reciprocalTangent σ p j, z⟫ • EuclideanSpace.single j 1))

theorem covariantDerivVel_def (σ : ℝ² → ℝ³) (p : ℝ²) (z : ℝ³) :
    covariantDerivVel σ p z =
      tangentProj σ p
        (fderiv ℝ (fun q ↦ paramTangent σ q 0) p
          (∑ j : Fin 2, ⟪reciprocalTangent σ p j, z⟫ • EuclideanSpace.single j 1)) := by
  unfold covariantDerivVel; rfl

theorem covariantDerivVel_add (σ : ℝ² → ℝ³) (p : ℝ²) (z₁ z₂ : ℝ³) :
    covariantDerivVel σ p (z₁ + z₂) = covariantDerivVel σ p z₁ + covariantDerivVel σ p z₂ := by
  simp only [covariantDerivVel_def, inner_add_right, add_smul, Finset.sum_add_distrib, map_add,
    tangentProj_add]

theorem covariantDerivVel_smul (σ : ℝ² → ℝ³) (p : ℝ²) (c : ℝ) (z : ℝ³) :
    covariantDerivVel σ p (c • z) = c • covariantDerivVel σ p z := by
  simp only [covariantDerivVel_def, real_inner_smul_right, mul_smul, ← Finset.smul_sum, map_smul,
    tangentProj_smul]

/-- Action of `∇v` on the coordinate tangent basis (`\ref{eq:covv}`, eq. 23):
`(∇v)(eⱼ) = ∑ᵢ Γⁱ_{1j} eᵢ`. -/
theorem covariantDerivVel_paramTangent {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) (j : Fin 2) :
    covariantDerivVel σ p (paramTangent σ p j) =
      ∑ i : Fin 2, christoffelSecond σ p i 0 j • paramTangent σ p i := by
  have hsum :
      (∑ k : Fin 2, ⟪reciprocalTangent σ p k, paramTangent σ p j⟫ •
        (EuclideanSpace.single k 1 : ℝ²)) = EuclideanSpace.single j 1 := by
    simp [inner_reciprocalTangent_paramTangent hnc]
  rw [covariantDerivVel_def, hsum]
  change tangentProj σ p (paramSecondDeriv σ p j 0) = _
  rw [paramSecondDeriv_comm hσ j 0, tangentProj_eq_sum_reciprocal hnc]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm, christoffelSecond_eq_inner_reciprocal]

/-- When `∂σ/∂t = A ∘ σ` for a continuous linear map `A : ℝ³ →L[ℝ] ℝ³`, `(∇v)(eⱼ) = P(A eⱼ)`
(`\ref{governing}`, eq. 24). -/
theorem covariantDerivVel_paramTangent_of_clm {σ : ℝ² → ℝ³} {p : ℝ²} {A : ℝ³ →L[ℝ] ℝ³}
    (hσ : DifferentiableAt ℝ σ p) (hnc : normalCross σ p ≠ 0)
    (hv : ∀ q : ℝ², paramTangent σ q 0 = A (σ q)) (j : Fin 2) :
    covariantDerivVel σ p (paramTangent σ p j) = tangentProj σ p (A (paramTangent σ p j)) := by
  have hsum :
      (∑ k : Fin 2, ⟪reciprocalTangent σ p k, paramTangent σ p j⟫ •
        (EuclideanSpace.single k 1 : ℝ²)) = EuclideanSpace.single j 1 := by
    simp [inner_reciprocalTangent_paramTangent hnc]
  have hfun : (fun q ↦ paramTangent σ q 0) = ⇑A ∘ σ := funext hv
  have hfderiv : fderiv ℝ (fun q ↦ paramTangent σ q 0) p = A.comp (fderiv ℝ σ p) := by
    rw [hfun]
    exact (A.hasFDerivAt.comp p hσ.hasFDerivAt).fderiv
  rw [covariantDerivVel_def, hsum, hfderiv, ContinuousLinearMap.comp_apply, paramTangent_def]

/-- **Gauss–Codazzi tangential compatibility identity (`\ref{GW-GC}`₃)**:
at a regular `C²` point where `θ` is independent of `t`,
`u_t sin θ = u v (κ_{g2} - κ_{g1} cos θ) - v θ_x`. -/
theorem compatibility_speed_geodesicCurv {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0)
    (hθt : HasDerivAt (fun s ↦ coordAngle σ (toLp 2 ![s, p 1])) 0 (p 0)) :
    deriv (fun s ↦ lateralSpeed σ (toLp 2 ![s, p 1])) (p 0) * Real.sin (coordAngle σ p) =
      lateralSpeed σ p * growthSpeed σ p *
        (geodesicCurv2 σ p - geodesicCurv1 σ p * Real.cos (coordAngle σ p)) -
      growthSpeed σ p * deriv (fun x ↦ coordAngle σ (toLp 2 ![p 0, x])) (p 1) := by
  have hcomm := christoffelSecond_comm hσ 1 0 1
  rw [christoffelSecond_one_zero_one hσ hnc, christoffelSecond_one_one_zero hσ hnc hθt] at hcomm
  have hu : lateralSpeed σ p ≠ 0 := (lateralSpeed_pos hnc).ne'
  have hs : Real.sin (coordAngle σ p) ≠ 0 := (sin_coordAngle_pos hnc).ne'
  have hmul := congrArg (· * (lateralSpeed σ p * Real.sin (coordAngle σ p))) hcomm
  dsimp at hmul
  field_simp [hu, hs] at hmul
  linarith

end CovariantDerivativeAndCompatibility

end Papers.arxiv_2604_21988
