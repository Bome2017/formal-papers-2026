module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandar Borković, Michael H. Gfrerer,
   Roger A. Sauer, "A computational model for short-range van der Waals interactions between
   beams and shells", arXiv:2602.24076 (v1), https://arxiv.org/abs/2602.24076v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Euclidean.Angle.Unoriented.CrossProduct

/-!
# Bernoulli–Euler Beam Kinematics, Smallest-Rotation Frame, and Reference Strains

This module formalizes the nonlinear three-dimensional Bernoulli–Euler (BE) beam geometry,
smallest-rotation (SR) director transport, moving-frame equations, equidistant line metric, and
Green–Lagrange reference strains from Sections 3.2.1 and 3.2.2 of Borković, Gfrerer, and Sauer
(`arXiv:2602.24076v1`) on smooth space curves `ℝ → EuclideanSpace ℝ (Fin 3)` and twist angle fields
`ℝ → ℝ`, proved under standard Lean axioms. Cross-sectional stress resultants and strain/rotational
variations (Section 3.2.3) are formalized in `Papers.arxiv_2602_24076.BeamVariation`, and
consistent linearizations (Appendix B) in `Papers.arxiv_2602_24076.BeamLinearization`.

## Main declarations

* `Papers.arxiv_2602_24076.deformedBeamAxis`, `Papers.arxiv_2602_24076.beamTangentVec`,
  `Papers.arxiv_2602_24076.beamMetricScalar`, `Papers.arxiv_2602_24076.beamJacobian`, and
  `Papers.arxiv_2602_24076.beamUnitTangent`: deformed beam centerline `r_B = R_B + u_B`,
  convective tangent `a_1`, metric scalar `a = ‖a_1‖ ^ 2`, arc-length Jacobian `j_B = √a`, and unit
  tangent `t = j_B⁻¹ • a_1`.
* `Papers.arxiv_2602_24076.srDenom`, `Papers.arxiv_2602_24076.srDirector`,
  `Papers.arxiv_2602_24076.srRotationOp`, `Papers.arxiv_2602_24076.beamDirector2`, and
  `Papers.arxiv_2602_24076.beamDirector3`: smallest-rotation (SR) director transport, the full
  `SO(3)` rotation linear isometry equivalence `srRotationOp` with determinant `1` sending `T ↦ t`
  and `A_α ↦ srDirector A_α T t`, Rodrigues expansion `srRotationVec_eq_rodrigues`, and
  preservation of positively oriented orthonormal triads under both SR transport and planar twist.
* `Papers.arxiv_2602_24076.beamAxisMetric`, `Papers.arxiv_2602_24076.beamChristoffel`,
  `Papers.arxiv_2602_24076.beamTorsion`, `Papers.arxiv_2602_24076.beamCurvature2`, and
  `Papers.arxiv_2602_24076.beamCurvature3`: covariant/contravariant axis bases, `3 × 3` metric
  duality, inverse `[a_{ij}]⁻¹ = [a^{ij}]`, determinant `det [a_{ij}] = a`, moving-frame derivative
  equations, and SR torsion twist decomposition `k_1 = ⟪a^SR_{2,1}, a^SR_3⟫ + φ'`.
* `Papers.arxiv_2602_24076.beamEquidistantPos`, `Papers.arxiv_2602_24076.beamShifter`,
  `Papers.arxiv_2602_24076.beamEquidistantMetric`, `Papers.arxiv_2602_24076.beamAxialStrain`,
  `Papers.arxiv_2602_24076.beamTorsionalStrain`, `Papers.arxiv_2602_24076.beamBendingStrain2`,
  and `Papers.arxiv_2602_24076.beamBendingStrain3`: equidistant line kinematics, exact `3 × 3`
  metric determinant cancellation `det [\bar{a}_{ij}] = a_0 ^ 2 * a`, linearized equidistant axial
  metric, Green–Lagrange reference strains, and concrete counterexamples documenting clerical
  discrepancies in the printed equidistant strain formulas.

## Source correspondence

* `beamshell03.tex`, Section 3.2.1 (`765-878`): `deformedBeamAxis` through
  `beamTorsion_sr_twist_eq`.
* `beamshell03.tex`, Section 3.2.2 (`880-942`): `beamEquidistantPos` through
  `erratum_beamBendingStrain_expanded_circle`.

## Formalization Notes

* `beamshell03.tex`, Section 3.2.2 (`935-938`, `arXiv:2602.24076v1`):
  printed Eq. (29) omits `1 / 2` in `\epsilon_{11} := a_{11} - A_{11}` and in
  `\bar{\epsilon}_{1\alpha}`, flips the sign of `\bar{\epsilon}_{13}`, and writes
  `\kappa_\alpha := a (k_\alpha - K_\alpha)` instead of `a k_\alpha - A K_\alpha`. Verified by
  `erratum_beamAxialStrain_stretched_straight`, `erratum_beamShearStrain_twisted_straight`, and
  `erratum_beamBendingStrain_expanded_circle`.
-/

@[expose] public section

noncomputable section

open Function Matrix Set Real InnerProductSpace WithLp
open scoped ContDiff Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2602_24076

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Three-dimensional Euclidean cross product, tensor operators, and oriented triads -/

/-- Three-dimensional Euclidean cross product on `EuclideanSpace ℝ (Fin 3)`. -/
def beamCross (u v : ℝ³) : ℝ³ :=
  toLp 2 (ofLp u ⨯₃ ofLp v)

theorem beamCross_def (u v : ℝ³) : beamCross u v = toLp 2 (ofLp u ⨯₃ ofLp v) := rfl

@[simp, grind =]
theorem beamCross_apply (u v : ℝ³) (i : Fin 3) :
    (beamCross u v).ofLp i = (ofLp u ⨯₃ ofLp v) i := rfl

local infixl:70 " ×₃ " => beamCross

/-- Rank-one outer product operator `(u ⊗ w) v = ⟪w, v⟫ • u` on `ℝ³`. -/
def beamOuterProd (u w : ℝ³) : ℝ³ →L[ℝ] ℝ³ :=
  (innerSL ℝ w).smulRight u

theorem beamOuterProd_def (u w : ℝ³) : beamOuterProd u w = (innerSL ℝ w).smulRight u := rfl

@[simp, grind =]
theorem beamOuterProd_apply (u w v : ℝ³) : beamOuterProd u w v = ⟪w, v⟫ • u := rfl

/-- Skew-symmetric cross-product operator `u_× v = u ×₃ v` on `ℝ³`. -/
def beamSkewOp (u : ℝ³) : ℝ³ →L[ℝ] ℝ³ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ u ×₃ v
      map_add' := fun v w ↦ by
        ext i; change (ofLp u ⨯₃ (ofLp v + ofLp w)) i = _
        rw [map_add, Pi.add_apply]; rfl
      map_smul' := fun c v ↦ by
        ext i; change (ofLp u ⨯₃ (c • ofLp v)) i = _
        rw [map_smul, Pi.smul_apply]; rfl }

theorem beamSkewOp_def (u : ℝ³) :
    beamSkewOp u = LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ u ×₃ v
        map_add' := fun v w ↦ by
          ext i; change (ofLp u ⨯₃ (ofLp v + ofLp w)) i = _
          rw [map_add, Pi.add_apply]; rfl
        map_smul' := fun c v ↦ by
          ext i; change (ofLp u ⨯₃ (c • ofLp v)) i = _
          rw [map_smul, Pi.smul_apply]; rfl } := rfl

@[simp, grind =]
theorem beamSkewOp_apply (u v : ℝ³) : beamSkewOp u v = u ×₃ v := rfl

/-- Normal-plane projection operator `t_I = I - t ⊗ t` orthogonal to a vector `t ∈ ℝ³`. -/
def beamNormalProj (t : ℝ³) : ℝ³ →L[ℝ] ℝ³ :=
  ContinuousLinearMap.id ℝ ℝ³ - beamOuterProd t t

theorem beamNormalProj_def (t : ℝ³) :
    beamNormalProj t = ContinuousLinearMap.id ℝ ℝ³ - beamOuterProd t t := rfl

@[simp, grind =]
theorem beamNormalProj_apply (t v : ℝ³) : beamNormalProj t v = v - ⟪t, v⟫ • t := rfl

private theorem inner_eq_dot3 (u v : ℝ³) : ⟪u, v⟫ = ofLp u ⬝ᵥ ofLp v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private theorem ext_ofLp3 {u v : ℝ³} (h : ∀ i : Fin 3, u.ofLp i = v.ofLp i) : u = v := by
  ext i; exact h i

@[simp] theorem beamCross_self (u : ℝ³) : u ×₃ u = 0 := by
  apply ext_ofLp3; intro i; simp [cross_self]

@[simp] theorem beamCross_zero_right (u : ℝ³) : u ×₃ 0 = 0 := by
  apply ext_ofLp3; intro i; simp

@[simp] theorem beamCross_zero_left (u : ℝ³) : 0 ×₃ u = 0 := by
  apply ext_ofLp3; intro i; simp

theorem beamCross_anticomm (u v : ℝ³) : u ×₃ v = -(v ×₃ u) := by
  apply ext_ofLp3; intro i
  change (ofLp u ⨯₃ ofLp v) i = -((ofLp v ⨯₃ ofLp u) i)
  rw [← Pi.neg_apply, cross_anticomm]

theorem beamCross_add_right (u v w : ℝ³) : u ×₃ (v + w) = u ×₃ v + u ×₃ w := by
  apply ext_ofLp3; intro i
  change (ofLp u ⨯₃ (ofLp v + ofLp w)) i = _
  rw [map_add, Pi.add_apply]; rfl

theorem beamCross_sub_right (u v w : ℝ³) : u ×₃ (v - w) = u ×₃ v - u ×₃ w := by
  apply ext_ofLp3; intro i
  change (ofLp u ⨯₃ (ofLp v - ofLp w)) i = _
  rw [map_sub, Pi.sub_apply]; rfl

theorem beamCross_smul_right (c : ℝ) (u v : ℝ³) : u ×₃ (c • v) = c • (u ×₃ v) := by
  apply ext_ofLp3; intro i
  change (ofLp u ⨯₃ (c • ofLp v)) i = _
  rw [map_smul, Pi.smul_apply]; rfl

@[simp] theorem beamCross_neg_right (u v : ℝ³) : beamCross u (-v) = -beamCross u v := by
  simpa using beamCross_smul_right (-1) u v

theorem beamCross_add_left (u v w : ℝ³) :
    beamCross (u + v) w = beamCross u w + beamCross v w := by
  rw [beamCross_anticomm, beamCross_add_right, neg_add, ← beamCross_anticomm, ← beamCross_anticomm]

theorem beamCross_sub_left (u v w : ℝ³) :
    beamCross (u - v) w = beamCross u w - beamCross v w := by
  rw [beamCross_anticomm, beamCross_sub_right, neg_sub, beamCross_anticomm w v,
    beamCross_anticomm w u]
  abel

theorem beamCross_smul_left (c : ℝ) (u v : ℝ³) :
    beamCross (c • u) v = c • beamCross u v := by
  rw [beamCross_anticomm, beamCross_smul_right, ← smul_neg, ← beamCross_anticomm]

@[simp] theorem beamCross_neg_left (u v : ℝ³) : beamCross (-u) v = -beamCross u v := by
  simpa using beamCross_smul_left (-1) u v

theorem inner_beamCross_left (u v w : ℝ³) : ⟪u ×₃ v, w⟫ = ⟪u, v ×₃ w⟫ := by
  rw [inner_eq_dot3, inner_eq_dot3, beamCross_def, beamCross_def, ofLp_toLp, ofLp_toLp,
    dotProduct_comm _ (ofLp w), triple_product_permutation]

/-- Vector triple product (BAC–CAB) identity `(u ×₃ v) ×₃ w = ⟪u, w⟫ • v - ⟪v, w⟫ • u`. -/
theorem beamCross_beamCross_left (u v w : ℝ³) :
    (u ×₃ v) ×₃ w = ⟪u, w⟫ • v - ⟪v, w⟫ • u := by
  simp only [inner_eq_dot3, vec3_dotProduct]
  apply ext_ofLp3; intro i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, beamCross_apply,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, cross_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;>
    ring

/-- Right-associated vector triple product `u ×₃ (v ×₃ w) = ⟪u, w⟫ • v - ⟪u, v⟫ • w`. -/
theorem beamCross_beamCross_right (u v w : ℝ³) :
    u ×₃ (v ×₃ w) = ⟪u, w⟫ • v - ⟪u, v⟫ • w := by
  rw [beamCross_anticomm u (v ×₃ w), beamCross_beamCross_left, neg_sub,
    real_inner_comm v u, real_inner_comm w u]

/-- Binet–Cauchy / Lagrange identity `⟪u ×₃ v, p ×₃ m⟫ = ⟪u, p⟫ * ⟪v, m⟫ - ⟪u, m⟫ * ⟪v, p⟫`. -/
theorem inner_beamCross_beamCross (u v p m : ℝ³) :
    ⟪u ×₃ v, p ×₃ m⟫ = ⟪u, p⟫ * ⟪v, m⟫ - ⟪u, m⟫ * ⟪v, p⟫ := by
  rw [← inner_beamCross_left, beamCross_beamCross_left, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left]
  ring

/-- Skew-symmetric part of a rank-one outer product:
`⟪p, (u ⊗ w) m⟫ - ⟪m, (u ⊗ w) p⟫ = ⟪u ×₃ w, p ×₃ m⟫`. -/
theorem inner_beamOuterProd_skew (u w p m : ℝ³) :
    ⟪p, beamOuterProd u w m⟫ - ⟪m, beamOuterProd u w p⟫ = ⟪u ×₃ w, p ×₃ m⟫ := by
  simp only [beamOuterProd_apply, real_inner_smul_right, inner_beamCross_beamCross]
  rw [real_inner_comm p u, real_inner_comm m u]
  ring

/-- Predicate asserting that `(e₁, e₂, e₃)` is a positively oriented (right-handed) orthonormal
triad in `EuclideanSpace ℝ (Fin 3)`. -/
def IsPositivelyOrientedTriad (e₁ e₂ e₃ : ℝ³) : Prop :=
  ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ‖e₃‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧ ⟪e₁, e₃⟫ = 0 ∧ ⟪e₂, e₃⟫ = 0 ∧ e₁ ×₃ e₂ = e₃

theorem IsPositivelyOrientedTriad.def (e₁ e₂ e₃ : ℝ³) :
    IsPositivelyOrientedTriad e₁ e₂ e₃ =
      (‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ‖e₃‖ = 1 ∧
        ⟪e₁, e₂⟫ = 0 ∧ ⟪e₁, e₃⟫ = 0 ∧ ⟪e₂, e₃⟫ = 0 ∧ e₁ ×₃ e₂ = e₃) := rfl

@[simp, grind =]
theorem isPositivelyOrientedTriad_iff (e₁ e₂ e₃ : ℝ³) :
    IsPositivelyOrientedTriad e₁ e₂ e₃ ↔
      ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ‖e₃‖ = 1 ∧
        ⟪e₁, e₂⟫ = 0 ∧ ⟪e₁, e₃⟫ = 0 ∧ ⟪e₂, e₃⟫ = 0 ∧ e₁ ×₃ e₂ = e₃ := Iff.rfl

/-- Cyclic cross-product identities `e₂ ×₃ e₃ = e₁`, `e₃ ×₃ e₁ = e₂`, and `e₁ ×₃ e₃ = -e₂` for a
positively oriented orthonormal triad. -/
theorem IsPositivelyOrientedTriad.cross_two_three {e₁ e₂ e₃ : ℝ³}
    (h : IsPositivelyOrientedTriad e₁ e₂ e₃) : e₂ ×₃ e₃ = e₁ := by
  rcases h with ⟨_, he₂, _, he₁₂, _, _, rfl⟩
  rw [beamCross_beamCross_right, real_inner_self_eq_norm_sq, he₂, one_pow, one_smul,
    real_inner_comm, he₁₂, zero_smul, sub_zero]

theorem IsPositivelyOrientedTriad.cross_three_one {e₁ e₂ e₃ : ℝ³}
    (h : IsPositivelyOrientedTriad e₁ e₂ e₃) : e₃ ×₃ e₁ = e₂ := by
  rcases h with ⟨he₁, _, _, he₁₂, _, _, rfl⟩
  rw [beamCross_beamCross_left, real_inner_self_eq_norm_sq, he₁, one_pow, one_smul,
    real_inner_comm, he₁₂, zero_smul, sub_zero]

theorem IsPositivelyOrientedTriad.cross_one_three {e₁ e₂ e₃ : ℝ³}
    (h : IsPositivelyOrientedTriad e₁ e₂ e₃) : e₁ ×₃ e₃ = -e₂ := by
  rw [beamCross_anticomm, h.cross_three_one]

/-- Orthonormal basis expansion of any vector `v ∈ ℝ³` along a positively oriented triad. -/
theorem IsPositivelyOrientedTriad.eq_sum_inner {e₁ e₂ e₃ : ℝ³}
    (h : IsPositivelyOrientedTriad e₁ e₂ e₃) (v : ℝ³) :
    v = ⟪e₁, v⟫ • e₁ + ⟪e₂, v⟫ • e₂ + ⟪e₃, v⟫ • e₃ := by
  rcases h with ⟨he₁, he₂, he₃, he₁₂, he₁₃, he₂₃, _⟩
  have hon : Orthonormal ℝ ![e₁, e₂, e₃] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [he₁, he₂, he₃, he₁₂, he₁₃, he₂₃, real_inner_comm e₁, real_inner_comm e₂]
  let b := (basisOfOrthonormalOfCardEqFinrank hon (by simp)).toOrthonormalBasis
    (by rwa [coe_basisOfOrthonormalOfCardEqFinrank])
  simpa [b, Fin.sum_univ_three, coe_basisOfOrthonormalOfCardEqFinrank, add_assoc] using
    (b.sum_repr' v).symm

/-- Canonical standard basis `(e₁, e₂, e₃)` of `ℝ³` is a positively oriented orthonormal triad. -/
theorem isPositivelyOrientedTriad_std :
    IsPositivelyOrientedTriad (toLp 2 ![1, 0, 0]) (toLp 2 ![0, 1, 0]) (toLp 2 ![0, 0, 1]) := by
  have norm_one_of_sq : ∀ x : ℝ³, ⟪x, x⟫ = 1 → ‖x‖ = 1 := fun x hx ↦ by
    have hsq : ‖x‖ ^ 2 = 1 ^ 2 := by rw [← real_inner_self_eq_norm_sq, hx, one_pow]
    exact (sq_eq_sq₀ (norm_nonneg x) zero_le_one).mp hsq
  refine ⟨norm_one_of_sq _ ?_, norm_one_of_sq _ ?_, norm_one_of_sq _ ?_, ?_, ?_, ?_, ?_⟩
  · rw [inner_eq_dot3]; simp
  · rw [inner_eq_dot3]; simp
  · rw [inner_eq_dot3]; simp
  · rw [inner_eq_dot3]; simp
  · rw [inner_eq_dot3]; simp
  · rw [inner_eq_dot3]; simp
  · apply ext_ofLp3; intro i; fin_cases i <;> simp [cross_apply]

/-! ### Section 3.2.1: Beam axis metric, smallest rotation (SR) triad, and moving frame -/

/-- Deformed beam centerline position `r_B(ξ) = R_B(ξ) + u_B(ξ)`. -/
def deformedBeamAxis (R_B u_B : ℝ → ℝ³) (ξ : ℝ) : ℝ³ := R_B ξ + u_B ξ
theorem deformedBeamAxis_def (R_B u_B : ℝ → ℝ³) (ξ : ℝ) :
    deformedBeamAxis R_B u_B ξ = R_B ξ + u_B ξ := rfl
@[simp, grind =] theorem deformedBeamAxis_apply (R_B u_B : ℝ → ℝ³) (ξ : ℝ) :
    deformedBeamAxis R_B u_B ξ = R_B ξ + u_B ξ := rfl

/-- Convective tangent vector `a_1(ξ) = r'_{B}(ξ)` along a beam centerline `r_B`. -/
def beamTangentVec (r_B : ℝ → ℝ³) (ξ : ℝ) : ℝ³ := deriv r_B ξ
theorem beamTangentVec_def (r_B : ℝ → ℝ³) (ξ : ℝ) : beamTangentVec r_B ξ = deriv r_B ξ := rfl
@[simp, grind =] theorem beamTangentVec_apply (r_B : ℝ → ℝ³) (ξ : ℝ) :
    beamTangentVec r_B ξ = deriv r_B ξ := rfl

/-- Tangent decomposition `a_1 = A_1 + u'_{B}` at differentiable points. -/
theorem beamTangentVec_deformedBeamAxis {R_B u_B : ℝ → ℝ³} {ξ : ℝ}
    (hR : DifferentiableAt ℝ R_B ξ) (hu : DifferentiableAt ℝ u_B ξ) :
    beamTangentVec (deformedBeamAxis R_B u_B) ξ =
      beamTangentVec R_B ξ + beamTangentVec u_B ξ :=
  (hR.hasDerivAt.add hu.hasDerivAt).deriv

/-- Beam axis metric scalar `a(ξ) = ⟪a_1(ξ), a_1(ξ)⟫ = ‖a_1(ξ)‖ ^ 2`. -/
def beamMetricScalar (r_B : ℝ → ℝ³) (ξ : ℝ) : ℝ :=
  ⟪beamTangentVec r_B ξ, beamTangentVec r_B ξ⟫
theorem beamMetricScalar_def (r_B : ℝ → ℝ³) (ξ : ℝ) :
    beamMetricScalar r_B ξ = ⟪beamTangentVec r_B ξ, beamTangentVec r_B ξ⟫ := rfl
@[simp, grind =] theorem beamMetricScalar_apply (r_B : ℝ → ℝ³) (ξ : ℝ) :
    beamMetricScalar r_B ξ = ⟪beamTangentVec r_B ξ, beamTangentVec r_B ξ⟫ := rfl

/-- Arc-length Jacobian `j_B(ξ) = ‖a_1(ξ)‖ = √a(ξ)` of the beam axis. -/
def beamJacobian (r_B : ℝ → ℝ³) (ξ : ℝ) : ℝ := ‖beamTangentVec r_B ξ‖
theorem beamJacobian_def (r_B : ℝ → ℝ³) (ξ : ℝ) :
    beamJacobian r_B ξ = ‖beamTangentVec r_B ξ‖ := rfl
@[simp, grind =] theorem beamJacobian_apply (r_B : ℝ → ℝ³) (ξ : ℝ) :
    beamJacobian r_B ξ = ‖beamTangentVec r_B ξ‖ := rfl

theorem beamJacobian_sq (r_B : ℝ → ℝ³) (ξ : ℝ) :
    beamJacobian r_B ξ ^ 2 = beamMetricScalar r_B ξ := by
  rw [beamJacobian_def, beamMetricScalar_def, real_inner_self_eq_norm_sq]

theorem beamJacobian_eq_sqrt (r_B : ℝ → ℝ³) (ξ : ℝ) :
    beamJacobian r_B ξ = √(beamMetricScalar r_B ξ) := by
  rw [← beamJacobian_sq, beamJacobian_def, Real.sqrt_sq (norm_nonneg _)]

theorem beamMetricScalar_nonneg (r_B : ℝ → ℝ³) (ξ : ℝ) : 0 ≤ beamMetricScalar r_B ξ := by
  rw [← beamJacobian_sq]; positivity

/-- Unit tangent vector `t(ξ) = j_B(ξ)⁻¹ • a_1(ξ)` of the beam axis. -/
def beamUnitTangent (r_B : ℝ → ℝ³) (ξ : ℝ) : ℝ³ :=
  (beamJacobian r_B ξ)⁻¹ • beamTangentVec r_B ξ

theorem beamUnitTangent_def (r_B : ℝ → ℝ³) (ξ : ℝ) :
    beamUnitTangent r_B ξ = (beamJacobian r_B ξ)⁻¹ • beamTangentVec r_B ξ := rfl

@[simp, grind =]
theorem beamUnitTangent_apply (r_B : ℝ → ℝ³) (ξ : ℝ) :
    beamUnitTangent r_B ξ = ‖deriv r_B ξ‖⁻¹ • deriv r_B ξ := rfl

theorem norm_beamUnitTangent {r_B : ℝ → ℝ³} {ξ : ℝ} (hreg : beamTangentVec r_B ξ ≠ 0) :
    ‖beamUnitTangent r_B ξ‖ = 1 := by
  rw [beamUnitTangent_def, beamJacobian_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hreg)

theorem beamTangentVec_eq_smul_beamUnitTangent {r_B : ℝ → ℝ³} {ξ : ℝ} :
    beamJacobian r_B ξ • beamUnitTangent r_B ξ = beamTangentVec r_B ξ := by
  by_cases h : beamTangentVec r_B ξ = 0
  · rw [beamJacobian_def, h, norm_zero, zero_smul]
  · have hj : beamJacobian r_B ξ ≠ 0 := norm_ne_zero_iff.mpr h
    rw [beamUnitTangent_def, smul_smul, mul_inv_cancel₀ hj, one_smul]

/-- Smallest-rotation denominator `t_T = 1 + ⟪T, t⟫`. -/
def srDenom (T t : ℝ³) : ℝ := 1 + ⟪T, t⟫
theorem srDenom_def (T t : ℝ³) : srDenom T t = 1 + ⟪T, t⟫ := rfl
@[simp, grind =] theorem srDenom_apply (T t : ℝ³) : srDenom T t = 1 + ⟪T, t⟫ := rfl

/-- For unit vectors `T` and `t`, `srDenom T t` is nonnegative, and strictly positive if and only
if `t ≠ -T` (equivalently `srDenom T t ≠ 0`). -/
theorem srDenom_nonneg {T t : ℝ³} (hT : ‖T‖ = 1) (ht : ‖t‖ = 1) : 0 ≤ srDenom T t := by
  have hcs := neg_le_of_abs_le (abs_real_inner_le_norm T t)
  rw [hT, ht, mul_one] at hcs
  rw [srDenom_def]; linarith

theorem norm_sq_add_eq_two_mul_srDenom {T t : ℝ³} (hT : ‖T‖ = 1) (ht : ‖t‖ = 1) :
    ‖t + T‖ ^ 2 = 2 * srDenom T t := by
  rw [norm_add_sq_real, hT, ht, srDenom_def, real_inner_comm t T]; ring

theorem srDenom_pos_iff {T t : ℝ³} (hT : ‖T‖ = 1) (ht : ‖t‖ = 1) :
    0 < srDenom T t ↔ t ≠ -T := by
  have hnn := srDenom_nonneg hT ht
  have hsq := norm_sq_add_eq_two_mul_srDenom hT ht
  refine ⟨fun hpos heq ↦ ?_, fun hne ↦ ?_⟩
  · subst heq; rw [neg_add_cancel, norm_zero, zero_pow two_ne_zero] at hsq; linarith
  · have hsum_ne : t + T ≠ 0 := fun h0 ↦ hne (eq_neg_of_add_eq_zero_left h0)
    linarith [pow_pos (norm_pos_iff.mpr hsum_ne) 2]

/-- Smallest-rotation (SR) transported director `a_α^SR = A_α - (⟪A_α, t⟫ / t_T) • (t + T)`. -/
def srDirector (A_α T t : ℝ³) : ℝ³ := A_α - (⟪A_α, t⟫ / srDenom T t) • (t + T)
theorem srDirector_def (A_α T t : ℝ³) :
    srDirector A_α T t = A_α - (⟪A_α, t⟫ / srDenom T t) • (t + T) := rfl
@[simp, grind =] theorem srDirector_apply (A_α T t : ℝ³) :
    srDirector A_α T t = A_α - (⟪A_α, t⟫ / (1 + ⟪T, t⟫)) • (t + T) := rfl

/-- Current cross-sectional director `a_2 = cos φ • a_2^SR + sin φ • a_3^SR`. -/
def beamDirector2 (A_2 A_3 T t : ℝ³) (φ : ℝ) : ℝ³ :=
  Real.cos φ • srDirector A_2 T t + Real.sin φ • srDirector A_3 T t
theorem beamDirector2_def (A_2 A_3 T t : ℝ³) (φ : ℝ) :
    beamDirector2 A_2 A_3 T t φ =
      Real.cos φ • srDirector A_2 T t + Real.sin φ • srDirector A_3 T t := rfl
@[grind =] theorem beamDirector2_apply (A_2 A_3 T t : ℝ³) (φ : ℝ) :
    beamDirector2 A_2 A_3 T t φ =
      Real.cos φ • srDirector A_2 T t + Real.sin φ • srDirector A_3 T t := rfl

/-- Current cross-sectional director `a_3 = -sin φ • a_2^SR + cos φ • a_3^SR`. -/
def beamDirector3 (A_2 A_3 T t : ℝ³) (φ : ℝ) : ℝ³ :=
  -Real.sin φ • srDirector A_2 T t + Real.cos φ • srDirector A_3 T t
theorem beamDirector3_def (A_2 A_3 T t : ℝ³) (φ : ℝ) :
    beamDirector3 A_2 A_3 T t φ =
      -Real.sin φ • srDirector A_2 T t + Real.cos φ • srDirector A_3 T t := rfl
@[grind =] theorem beamDirector3_apply (A_2 A_3 T t : ℝ³) (φ : ℝ) :
    beamDirector3 A_2 A_3 T t φ =
      -Real.sin φ • srDirector A_2 T t + Real.cos φ • srDirector A_3 T t := rfl

/-- Explicit vector formula for the full `SO(3)` smallest-rotation operator mapping `T ↦ t`:
`Λ_SR v = v + (2 * ⟪T, v⟫) • t - (⟪t + T, v⟫ / (1 + ⟪T, t⟫)) • (t + T)`. -/
def srRotationVec (T t v : ℝ³) : ℝ³ :=
  v + (2 * ⟪T, v⟫) • t - (⟪t + T, v⟫ / srDenom T t) • (t + T)
theorem srRotationVec_def (T t v : ℝ³) :
    srRotationVec T t v = v + (2 * ⟪T, v⟫) • t - (⟪t + T, v⟫ / srDenom T t) • (t + T) := rfl
@[simp, grind =] theorem srRotationVec_apply (T t v : ℝ³) :
    srRotationVec T t v = v + (2 * ⟪T, v⟫) • t - (⟪t + T, v⟫ / (1 + ⟪T, t⟫)) • (t + T) := rfl

/-- Full `SO(3)` smallest-rotation orthogonal operator `Λ_SR : ℝ³ ≃ₗᵢ[ℝ] ℝ³`, realized as the
composition of the Householder reflection across `Tᗮ` followed by the Householder reflection
across `(t + T)ᗮ`. -/
def srRotationOp (T t : ℝ³) : ℝ³ ≃ₗᵢ[ℝ] ℝ³ :=
  (Submodule.reflection (ℝ ∙ T)ᗮ).trans (Submodule.reflection (ℝ ∙ (t + T))ᗮ)
theorem srRotationOp_def (T t : ℝ³) :
    srRotationOp T t =
      (Submodule.reflection (ℝ ∙ T)ᗮ).trans (Submodule.reflection (ℝ ∙ (t + T))ᗮ) := rfl

private theorem reflection_orth_singleton_eq (u x : ℝ³) :
    Submodule.reflection (ℝ ∙ u)ᗮ x = x - (2 * ⟪u, x⟫ / ‖u‖ ^ 2) • u := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, neg_sub,
    two_smul, ← add_smul, ← two_mul, mul_div_assoc]
  rfl

/-- Action of `srRotationOp T t` matches `srRotationVec T t v` whenever `‖T‖ = 1`, `‖t‖ = 1`, and
`srDenom T t ≠ 0`. -/
theorem srRotationOp_apply_eq_srRotationVec {T t : ℝ³}
    (hT : ‖T‖ = 1) (ht : ‖t‖ = 1) (hd : srDenom T t ≠ 0) (v : ℝ³) :
    srRotationOp T t v = srRotationVec T t v := by
  rw [srRotationOp_def, LinearIsometryEquiv.trans_apply, reflection_orth_singleton_eq,
    reflection_orth_singleton_eq, hT, norm_sq_add_eq_two_mul_srDenom hT ht]
  have hTT : ⟪T, T⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hT, one_pow]
  have h1 : ⟪t + T, v - (2 * ⟪T, v⟫ / 1 ^ 2) • T⟫ = ⟪t + T, v⟫ - 2 * ⟪T, v⟫ * srDenom T t := by
    rw [inner_sub_right, real_inner_smul_right]
    have htT : ⟪t + T, T⟫ = srDenom T t := by
      rw [inner_add_left, hTT, srDenom_def, real_inner_comm T t]; ring
    rw [htT]; ring
  rw [h1]
  have hcoeff : 2 * (⟪t + T, v⟫ - 2 * ⟪T, v⟫ * srDenom T t) / (2 * srDenom T t) =
      ⟪t + T, v⟫ / srDenom T t - 2 * ⟪T, v⟫ := by field_simp [hd]
  rw [hcoeff, sub_smul, smul_add, srRotationVec_def]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, one_pow, div_one]
  ring

/-- Rodrigues expansion of `srRotationVec T t v`:
`v + (T ×₃ t) ×₃ v + (srDenom T t)⁻¹ • ((T ×₃ t) ×₃ ((T ×₃ t) ×₃ v))`. -/
theorem srRotationVec_eq_rodrigues {T t : ℝ³}
    (hT : ‖T‖ = 1) (ht : ‖t‖ = 1) (hd : srDenom T t ≠ 0) (v : ℝ³) :
    srRotationVec T t v =
      v + (T ×₃ t) ×₃ v + (srDenom T t)⁻¹ • ((T ×₃ t) ×₃ ((T ×₃ t) ×₃ v)) := by
  rw [beamCross_beamCross_left, beamCross_sub_right, beamCross_smul_right, beamCross_smul_right,
    beamCross_beamCross_left, beamCross_beamCross_left, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, hT, ht, srRotationVec_def, inner_add_left, smul_add]
  have hcomm : ⟪t, T⟫ = ⟪T, t⟫ := real_inner_comm T t
  rw [hcomm]
  have hd' : 1 + ⟪T, t⟫ ≠ 0 := by simpa [srDenom_def] using hd
  have ht_coeff : 2 * ⟪T, v⟫ - (⟪t, v⟫ + ⟪T, v⟫) / srDenom T t =
      ⟪T, v⟫ + (srDenom T t)⁻¹ * (⟪T, v⟫ * ⟪T, t⟫ - ⟪t, v⟫ * 1 ^ 2) := by
    rw [srDenom_def]; field_simp [hd']; ring
  have hT_coeff : -((⟪t, v⟫ + ⟪T, v⟫) / srDenom T t) =
      -⟪t, v⟫ + (srDenom T t)⁻¹ * (-(⟪T, v⟫ * 1 ^ 2) + ⟪t, v⟫ * ⟪T, t⟫) := by
    rw [srDenom_def]; field_simp [hd']; ring
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination (t.ofLp i) * ht_coeff + (T.ofLp i) * hT_coeff

/-- Proper orthogonality (`SO(3)` determinant `1`) of `srRotationOp T t` when `‖T‖ = 1`,
`‖t‖ = 1`, and `srDenom T t ≠ 0`. -/
theorem srRotationOp_det {T t : ℝ³}
    (hT : ‖T‖ = 1) (ht : ‖t‖ = 1) (hd : srDenom T t ≠ 0) :
    LinearMap.det (srRotationOp T t).toLinearMap = 1 := by
  have hT_ne : T ≠ 0 := by intro h0; simp [h0] at hT
  have hsum_ne : t + T ≠ 0 := by
    intro h0
    have hsq := norm_sq_add_eq_two_mul_srDenom hT ht
    rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
    exact hd (by linarith)
  have hdet_refl : ∀ {u : ℝ³}, u ≠ 0 →
      LinearMap.det (Submodule.reflection (ℝ ∙ u)ᗮ).toLinearMap = -1 := by
    intro u hu
    rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton hu,
      pow_one]
  change LinearMap.det ((Submodule.reflection (ℝ ∙ (t + T))ᗮ).toLinearMap ∘ₗ
    (Submodule.reflection (ℝ ∙ T)ᗮ).toLinearMap) = 1
  rw [LinearMap.det_comp, hdet_refl hsum_ne, hdet_refl hT_ne]; norm_num

/-- Standard-basis `3 × 3` matrix determinant of `srRotationOp T t` equals `1`. -/
theorem srRotationOp_toMatrix_det {T t : ℝ³}
    (hT : ‖T‖ = 1) (ht : ‖t‖ = 1) (hd : srDenom T t ≠ 0) :
    Matrix.det (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (srRotationOp T t).toLinearMap) = 1 := by
  rw [LinearMap.det_toMatrix, srRotationOp_det hT ht hd]

/-- Any proper orthogonal linear isometry (`det = 1`) on `ℝ³` preserves the cross product. -/
theorem linearIsometryEquiv_beamCross (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (hdet : LinearMap.det Q.toLinearMap = 1) (u w : ℝ³) :
    Q (u ×₃ w) = Q u ×₃ Q w := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let M : Matrix (Fin 3) (Fin 3) ℝ := LinearMap.toMatrix b b Q.toLinearMap
  have hM_det : M.det = 1 := by simp [M, LinearMap.det_toMatrix, hdet]
  have hQ_vec : ∀ z : ℝ³, ofLp (Q z) = (ofLp z) ᵥ* Mᵀ := by
    intro z
    have hrepr : (b.repr (Q z) : Fin 3 → ℝ) = M *ᵥ (b.repr z : Fin 3 → ℝ) :=
      (LinearMap.toMatrix_mulVec_repr b b Q.toLinearMap z).symm
    have hb : ∀ x : ℝ³, (b.repr x : Fin 3 → ℝ) = ofLp x := fun _ ↦ rfl
    rw [← hb (Q z), ← hb z, hrepr, Matrix.vecMul_transpose]
  refine ext_inner_left ℝ fun x ↦ ?_
  have hx : x = Q (Q.symm x) := (Q.apply_symm_apply x).symm
  rw [hx, Q.inner_map_map, inner_eq_dot3, inner_eq_dot3, beamCross_def, beamCross_def,
    ofLp_toLp, ofLp_toLp, triple_product_eq_det, triple_product_eq_det]
  have hmat : Matrix.of ![ofLp (Q (Q.symm x)), ofLp (Q u), ofLp (Q w)] =
      Matrix.of ![ofLp (Q.symm x), ofLp u, ofLp w] * Mᵀ := by
    ext i j
    fin_cases i <;>
      simp only [Matrix.of_apply, hQ_vec, Matrix.mul_apply, Matrix.transpose_apply] <;> rfl
  symm
  change (Matrix.of ![ofLp (Q (Q.symm x)), ofLp (Q u), ofLp (Q w)]).det =
    (Matrix.of ![ofLp (Q.symm x), ofLp u, ofLp w]).det
  rw [hmat, Matrix.det_mul, Matrix.det_transpose, hM_det, mul_one]

/-- `srRotationOp T t` maps the reference tangent `T` to the current unit tangent `t`. -/
theorem srRotationOp_apply_refTangent {T t : ℝ³}
    (hT : ‖T‖ = 1) (ht : ‖t‖ = 1) (hd : srDenom T t ≠ 0) :
    srRotationOp T t T = t := by
  rw [srRotationOp_apply_eq_srRotationVec hT ht hd, srRotationVec_def,
    real_inner_self_eq_norm_sq, hT, one_pow, mul_one]
  have h1 : ⟪t + T, T⟫ = srDenom T t := by
    rw [inner_add_left, real_inner_self_eq_norm_sq, hT, one_pow, srDenom_def,
      real_inner_comm T t]; ring
  rw [h1, div_self hd, one_smul]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- On any reference director `A_α` orthogonal to `T` (`⟪T, A_α⟫ = 0`), `srRotationOp T t` agrees
with `srDirector A_α T t`. -/
theorem srRotationOp_apply_director {T t A_α : ℝ³}
    (hT : ‖T‖ = 1) (ht : ‖t‖ = 1) (hd : srDenom T t ≠ 0) (horth : ⟪T, A_α⟫ = 0) :
    srRotationOp T t A_α = srDirector A_α T t := by
  rw [srRotationOp_apply_eq_srRotationVec hT ht hd, srRotationVec_def, horth, mul_zero, zero_smul,
    add_zero, inner_add_left, horth, add_zero, srDirector_def, real_inner_comm A_α t]

/-- Smallest-rotation transport maps a positively oriented orthonormal reference triad
`(T, A_2, A_3)` to a positively oriented orthonormal triad `(t, a_2^SR, a_3^SR)` whenever `‖t‖ = 1`
and `srDenom T t ≠ 0`. -/
theorem isPositivelyOrientedTriad_srDirector {T A_2 A_3 t : ℝ³}
    (htriad : IsPositivelyOrientedTriad T A_2 A_3) (ht : ‖t‖ = 1) (hd : srDenom T t ≠ 0) :
    IsPositivelyOrientedTriad t (srDirector A_2 T t) (srDirector A_3 T t) := by
  rcases htriad with ⟨hT, hA2, hA3, hTA2, hTA3, hA23, hcross⟩
  let Q := srRotationOp T t
  have hQt : Q T = t := srRotationOp_apply_refTangent hT ht hd
  have hQ2 : Q A_2 = srDirector A_2 T t := srRotationOp_apply_director hT ht hd hTA2
  have hQ3 : Q A_3 = srDirector A_3 T t := srRotationOp_apply_director hT ht hd hTA3
  suffices IsPositivelyOrientedTriad (Q T) (Q A_2) (Q A_3) by
    rwa [hQt, hQ2, hQ3] at this
  rw [isPositivelyOrientedTriad_iff]
  refine ⟨by rw [Q.norm_map, hT], by rw [Q.norm_map, hA2], by rw [Q.norm_map, hA3],
    by rw [Q.inner_map_map, hTA2], by rw [Q.inner_map_map, hTA3], by rw [Q.inner_map_map, hA23],
    ?_⟩
  rw [← linearIsometryEquiv_beamCross Q (srRotationOp_det hT ht hd), hcross]

/-- Rotating a positively oriented orthonormal triad `(t, e₂, e₃)` in the `(e₂, e₃)`-plane by any
twist angle `φ` preserves positive orientation and orthonormality. -/
theorem isPositivelyOrientedTriad_planarTwist {t e₂ e₃ : ℝ³}
    (htriad : IsPositivelyOrientedTriad t e₂ e₃) (φ : ℝ) :
    IsPositivelyOrientedTriad t
      (Real.cos φ • e₂ + Real.sin φ • e₃)
      (-Real.sin φ • e₂ + Real.cos φ • e₃) := by
  have hte2 : t ×₃ e₂ = e₃ := htriad.2.2.2.2.2.2
  have hte3 : t ×₃ e₃ = -e₂ := htriad.cross_one_three
  rcases htriad with ⟨ht, he₂, he₃, hte₂_in, hte₃_in, he₂₃_in, _⟩
  have he22 : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₂, one_pow]
  have he33 : ⟪e₃, e₃⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₃, one_pow]
  have he32 : ⟪e₃, e₂⟫ = 0 := by rw [real_inner_comm, he₂₃_in]
  have hcs := Real.cos_sq_add_sin_sq φ
  have norm_one_of_sq : ∀ x : ℝ³, ⟪x, x⟫ = 1 → ‖x‖ = 1 := fun x hx ↦ by
    have hsq : ‖x‖ ^ 2 = 1 ^ 2 := by rw [← real_inner_self_eq_norm_sq, hx, one_pow]
    exact (sq_eq_sq₀ (norm_nonneg x) zero_le_one).mp hsq
  refine ⟨ht, norm_one_of_sq _ ?_, norm_one_of_sq _ ?_, ?_, ?_, ?_, ?_⟩
  · rw [inner_add_left, inner_add_right, inner_add_right]
    simp only [real_inner_smul_left, real_inner_smul_right, he22, he33, he₂₃_in, he32]
    linear_combination hcs
  · rw [inner_add_left, inner_add_right, inner_add_right]
    simp only [real_inner_smul_left, real_inner_smul_right, he22, he33, he₂₃_in, he32]
    linear_combination hcs
  · simp [inner_add_right, real_inner_smul_right, hte₂_in, hte₃_in]
  · simp [inner_add_right, real_inner_smul_right, hte₂_in, hte₃_in]
  · rw [inner_add_left, inner_add_right, inner_add_right]
    simp only [real_inner_smul_left, real_inner_smul_right, he22, he33, he₂₃_in, he32]
    ring
  · rw [beamCross_add_right, beamCross_smul_right, beamCross_smul_right, hte2, hte3,
      smul_neg, ← neg_smul, add_comm]

/-- Full SR + twist current triad `(t, beamDirector2, beamDirector3)` is a positively oriented
orthonormal triad whenever `(T, A_2, A_3)` is positively oriented orthonormal, `‖t‖ = 1`, and
`srDenom T t ≠ 0` (in particular for `0 < srDenom T t`). -/
theorem isPositivelyOrientedTriad_beamDirector {T A_2 A_3 t : ℝ³}
    (htriad : IsPositivelyOrientedTriad T A_2 A_3) (ht : ‖t‖ = 1) (hd : srDenom T t ≠ 0)
    (φ : ℝ) :
    IsPositivelyOrientedTriad t
      (beamDirector2 A_2 A_3 T t φ) (beamDirector3 A_2 A_3 T t φ) :=
  isPositivelyOrientedTriad_planarTwist (isPositivelyOrientedTriad_srDirector htriad ht hd) φ

/-- Covariant axis basis `(a_1, a_2, a_3)`. -/
def beamCovariantBasis (a_1 a_2 a_3 : ℝ³) : Fin 3 → ℝ³ :=
  ![a_1, a_2, a_3]

theorem beamCovariantBasis_def (a_1 a_2 a_3 : ℝ³) :
    beamCovariantBasis a_1 a_2 a_3 = ![a_1, a_2, a_3] := rfl

@[simp, grind =]
theorem beamCovariantBasis_zero (a_1 a_2 a_3 : ℝ³) :
    beamCovariantBasis a_1 a_2 a_3 0 = a_1 := rfl

@[simp, grind =]
theorem beamCovariantBasis_one (a_1 a_2 a_3 : ℝ³) :
    beamCovariantBasis a_1 a_2 a_3 1 = a_2 := rfl

@[simp, grind =]
theorem beamCovariantBasis_two (a_1 a_2 a_3 : ℝ³) :
    beamCovariantBasis a_1 a_2 a_3 2 = a_3 := rfl

/-- Contravariant (reciprocal) axis basis `(a^1, a^2, a^3) = (⟪a_1, a_1⟫⁻¹ • a_1, a_2, a_3)`. -/
def beamContravariantBasis (a_1 a_2 a_3 : ℝ³) : Fin 3 → ℝ³ :=
  ![(⟪a_1, a_1⟫)⁻¹ • a_1, a_2, a_3]

theorem beamContravariantBasis_def (a_1 a_2 a_3 : ℝ³) :
    beamContravariantBasis a_1 a_2 a_3 = ![(⟪a_1, a_1⟫)⁻¹ • a_1, a_2, a_3] := rfl

@[simp, grind =]
theorem beamContravariantBasis_zero (a_1 a_2 a_3 : ℝ³) :
    beamContravariantBasis a_1 a_2 a_3 0 = (⟪a_1, a_1⟫)⁻¹ • a_1 := rfl

@[simp, grind =]
theorem beamContravariantBasis_one (a_1 a_2 a_3 : ℝ³) :
    beamContravariantBasis a_1 a_2 a_3 1 = a_2 := rfl

@[simp, grind =]
theorem beamContravariantBasis_two (a_1 a_2 a_3 : ℝ³) :
    beamContravariantBasis a_1 a_2 a_3 2 = a_3 := rfl

/-- Covariant `3 × 3` metric matrix `[a_{ij}] = [⟪a_i, a_j⟫]` of the beam axis. -/
def beamAxisMetric (a_1 a_2 a_3 : ℝ³) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ ⟪beamCovariantBasis a_1 a_2 a_3 i, beamCovariantBasis a_1 a_2 a_3 j⟫

theorem beamAxisMetric_def (a_1 a_2 a_3 : ℝ³) :
    beamAxisMetric a_1 a_2 a_3 =
      Matrix.of fun i j ↦
        ⟪beamCovariantBasis a_1 a_2 a_3 i, beamCovariantBasis a_1 a_2 a_3 j⟫ := rfl

@[simp, grind =]
theorem beamAxisMetric_apply (a_1 a_2 a_3 : ℝ³) (i j : Fin 3) :
    beamAxisMetric a_1 a_2 a_3 i j =
      ⟪beamCovariantBasis a_1 a_2 a_3 i, beamCovariantBasis a_1 a_2 a_3 j⟫ := rfl

/-- Contravariant `3 × 3` metric matrix `[a^{ij}] = [⟪a^i, a^j⟫]` of the beam axis. -/
def beamAxisInvMetric (a_1 a_2 a_3 : ℝ³) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    ⟪beamContravariantBasis a_1 a_2 a_3 i, beamContravariantBasis a_1 a_2 a_3 j⟫

theorem beamAxisInvMetric_def (a_1 a_2 a_3 : ℝ³) :
    beamAxisInvMetric a_1 a_2 a_3 =
      Matrix.of fun i j ↦
        ⟪beamContravariantBasis a_1 a_2 a_3 i, beamContravariantBasis a_1 a_2 a_3 j⟫ := rfl

@[simp, grind =]
theorem beamAxisInvMetric_apply (a_1 a_2 a_3 : ℝ³) (i j : Fin 3) :
    beamAxisInvMetric a_1 a_2 a_3 i j =
      ⟪beamContravariantBasis a_1 a_2 a_3 i, beamContravariantBasis a_1 a_2 a_3 j⟫ := rfl

/-- Covariant–contravariant basis duality `⟪a_i, a^j⟫ = δ_i^j`. -/
theorem inner_beamCovariantBasis_beamContravariantBasis {a_1 a_2 a_3 : ℝ³}
    (ha1 : a_1 ≠ 0) (ha2 : ‖a_2‖ = 1) (ha3 : ‖a_3‖ = 1)
    (h12 : ⟪a_1, a_2⟫ = 0) (h13 : ⟪a_1, a_3⟫ = 0) (h23 : ⟪a_2, a_3⟫ = 0) (i j : Fin 3) :
    ⟪beamCovariantBasis a_1 a_2 a_3 i, beamContravariantBasis a_1 a_2 a_3 j⟫ =
      if i = j then 1 else 0 := by
  have ha_ne : ‖a_1‖ ≠ 0 := norm_ne_zero_iff.mpr ha1
  fin_cases i <;> fin_cases j <;>
    simp [beamCovariantBasis, beamContravariantBasis, real_inner_smul_right, ha2, ha3, h12, h13,
      h23, real_inner_comm a_1, real_inner_comm a_2]
  · field_simp [ha_ne]

/-- Exact determinant `det [a_{ij}] = ⟪a_1, a_1⟫` of the `3 × 3` beam axis metric. -/
theorem beamAxisMetric_det {a_1 a_2 a_3 : ℝ³}
    (ha2 : ‖a_2‖ = 1) (ha3 : ‖a_3‖ = 1)
    (h12 : ⟪a_1, a_2⟫ = 0) (h13 : ⟪a_1, a_3⟫ = 0) (h23 : ⟪a_2, a_3⟫ = 0) :
    (beamAxisMetric a_1 a_2 a_3).det = ⟪a_1, a_1⟫ := by
  rw [Matrix.det_fin_three]
  simp [beamAxisMetric, beamCovariantBasis, h12, h13, h23, ha2, ha3,
    real_inner_comm a_1, real_inner_comm a_2]

/-- Matrix inverse identity `[a_{ij}]⁻¹ = [a^{ij}]` for a regular beam axis basis. -/
theorem beamAxisMetric_inv_eq {a_1 a_2 a_3 : ℝ³}
    (ha1 : a_1 ≠ 0) (ha2 : ‖a_2‖ = 1) (ha3 : ‖a_3‖ = 1)
    (h12 : ⟪a_1, a_2⟫ = 0) (h13 : ⟪a_1, a_3⟫ = 0) (h23 : ⟪a_2, a_3⟫ = 0) :
    (beamAxisMetric a_1 a_2 a_3)⁻¹ = beamAxisInvMetric a_1 a_2 a_3 := by
  have ha_ne : ‖a_1‖ ≠ 0 := norm_ne_zero_iff.mpr ha1
  have h11 : ⟪a_1, a_1⟫ = ‖a_1‖ ^ 2 := real_inner_self_eq_norm_sq a_1
  have h22 : ⟪a_2, a_2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha2, one_pow]
  have h33 : ⟪a_3, a_3⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha3, one_pow]
  have h21 : ⟪a_2, a_1⟫ = 0 := by rw [real_inner_comm, h12]
  have h31 : ⟪a_3, a_1⟫ = 0 := by rw [real_inner_comm, h13]
  have h32 : ⟪a_3, a_2⟫ = 0 := by rw [real_inner_comm, h23]
  have hmul : beamAxisMetric a_1 a_2 a_3 * beamAxisInvMetric a_1 a_2 a_3 = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, beamAxisMetric_apply,
        beamAxisInvMetric_apply, beamCovariantBasis_zero, beamCovariantBasis_one,
        beamCovariantBasis_two, beamContravariantBasis_zero, beamContravariantBasis_one,
        beamContravariantBasis_two, real_inner_smul_left, real_inner_smul_right, h11, h22, h33,
        h12, h13, h23, h21, h31, h32, ↓reduceIte] <;>
      norm_num
    field_simp [ha_ne]
  exact Matrix.inv_eq_right_inv hmul

/-- Axis Christoffel symbol `Γ(ξ) = ⟪a'_{1}(ξ), a_1(ξ)⟫ / a(ξ)`. -/
def beamChristoffel (r_B : ℝ → ℝ³) (ξ : ℝ) : ℝ :=
  ⟪deriv (beamTangentVec r_B) ξ, beamTangentVec r_B ξ⟫ / beamMetricScalar r_B ξ
theorem beamChristoffel_def (r_B : ℝ → ℝ³) (ξ : ℝ) :
    beamChristoffel r_B ξ =
      ⟪deriv (beamTangentVec r_B) ξ, beamTangentVec r_B ξ⟫ / beamMetricScalar r_B ξ := rfl
@[simp, grind =] theorem beamChristoffel_apply (r_B : ℝ → ℝ³) (ξ : ℝ) :
    beamChristoffel r_B ξ =
      ⟪deriv (beamTangentVec r_B) ξ, beamTangentVec r_B ξ⟫ / beamMetricScalar r_B ξ := rfl

/-- Cross-sectional torsion component `k_1(ξ) = ⟪a'_{2}(ξ), a_3(ξ)⟫`. -/
def beamTorsion (a_2 a_3 : ℝ → ℝ³) (ξ : ℝ) : ℝ := ⟪deriv a_2 ξ, a_3 ξ⟫
theorem beamTorsion_def (a_2 a_3 : ℝ → ℝ³) (ξ : ℝ) : beamTorsion a_2 a_3 ξ = ⟪deriv a_2 ξ, a_3 ξ⟫ :=
  rfl
@[simp, grind =] theorem beamTorsion_apply (a_2 a_3 : ℝ → ℝ³) (ξ : ℝ) :
    beamTorsion a_2 a_3 ξ = ⟪deriv a_2 ξ, a_3 ξ⟫ := rfl

/-- Second curvature component `k_2(ξ) = -⟪a'_{1}(ξ), a_3(ξ)⟫ / a(ξ)`. -/
def beamCurvature2 (r_B a_3 : ℝ → ℝ³) (ξ : ℝ) : ℝ :=
  -⟪deriv (beamTangentVec r_B) ξ, a_3 ξ⟫ / beamMetricScalar r_B ξ
theorem beamCurvature2_def (r_B a_3 : ℝ → ℝ³) (ξ : ℝ) :
    beamCurvature2 r_B a_3 ξ =
      -⟪deriv (beamTangentVec r_B) ξ, a_3 ξ⟫ / beamMetricScalar r_B ξ := rfl
@[simp, grind =] theorem beamCurvature2_apply (r_B a_3 : ℝ → ℝ³) (ξ : ℝ) :
    beamCurvature2 r_B a_3 ξ =
      -⟪deriv (beamTangentVec r_B) ξ, a_3 ξ⟫ / beamMetricScalar r_B ξ := rfl

/-- Third curvature component `k_3(ξ) = ⟪a'_{1}(ξ), a_2(ξ)⟫ / a(ξ)`. -/
def beamCurvature3 (r_B a_2 : ℝ → ℝ³) (ξ : ℝ) : ℝ :=
  ⟪deriv (beamTangentVec r_B) ξ, a_2 ξ⟫ / beamMetricScalar r_B ξ
theorem beamCurvature3_def (r_B a_2 : ℝ → ℝ³) (ξ : ℝ) :
    beamCurvature3 r_B a_2 ξ =
      ⟪deriv (beamTangentVec r_B) ξ, a_2 ξ⟫ / beamMetricScalar r_B ξ := rfl
@[simp, grind =] theorem beamCurvature3_apply (r_B a_2 : ℝ → ℝ³) (ξ : ℝ) :
    beamCurvature3 r_B a_2 ξ =
      ⟪deriv (beamTangentVec r_B) ξ, a_2 ξ⟫ / beamMetricScalar r_B ξ := rfl

private theorem inner_deriv_self_zero_of_eventually_unit {e : ℝ → ℝ³} {ξ : ℝ}
    (he : DifferentiableAt ℝ e ξ) (hunit : ∀ᶠ s in 𝓝 ξ, ‖e s‖ = 1) :
    ⟪deriv e ξ, e ξ⟫ = 0 := by
  have h1 : (fun s ↦ ⟪e s, e s⟫) =ᶠ[𝓝 ξ] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hunit] with s hs; simp [hs]
  have hd := (he.hasDerivAt.inner ℝ he.hasDerivAt).unique
    ((hasDerivAt_const ξ (1 : ℝ)).congr_of_eventuallyEq h1)
  rw [real_inner_comm (e ξ)] at hd
  rw [real_inner_comm]; linarith

private theorem inner_deriv_add_eq_zero_of_eventually_orth {e f : ℝ → ℝ³} {ξ : ℝ}
    (he : DifferentiableAt ℝ e ξ) (hf : DifferentiableAt ℝ f ξ)
    (horth : ∀ᶠ s in 𝓝 ξ, ⟪e s, f s⟫ = 0) :
    ⟪deriv e ξ, f ξ⟫ + ⟪e ξ, deriv f ξ⟫ = 0 := by
  have hd := (he.hasDerivAt.inner ℝ hf.hasDerivAt).unique
    ((hasDerivAt_const ξ (0 : ℝ)).congr_of_eventuallyEq horth)
  linarith

/-- First moving-frame derivative equation:
`a'_{1} = Γ • a_1 + (a * k_3) • a_2 - (a * k_2) • a_3`. -/
theorem deriv_beamTangentVec_eq {r_B a_2 a_3 : ℝ → ℝ³} {ξ : ℝ}
    (hreg : beamTangentVec r_B ξ ≠ 0)
    (htriad : IsPositivelyOrientedTriad (beamUnitTangent r_B ξ) (a_2 ξ) (a_3 ξ)) :
    deriv (beamTangentVec r_B) ξ =
      beamChristoffel r_B ξ • beamTangentVec r_B ξ +
        (beamMetricScalar r_B ξ * beamCurvature3 r_B a_2 ξ) • a_2 ξ -
        (beamMetricScalar r_B ξ * beamCurvature2 r_B a_3 ξ) • a_3 ξ := by
  have hj_ne : beamJacobian r_B ξ ≠ 0 := norm_ne_zero_iff.mpr hreg
  have ha_ne : beamMetricScalar r_B ξ ≠ 0 := by
    rw [← beamJacobian_sq]; exact pow_ne_zero 2 hj_ne
  have hexp := htriad.eq_sum_inner (deriv (beamTangentVec r_B) ξ)
  have ht_term : ⟪beamUnitTangent r_B ξ, deriv (beamTangentVec r_B) ξ⟫ • beamUnitTangent r_B ξ =
      beamChristoffel r_B ξ • beamTangentVec r_B ξ := by
    rw [beamUnitTangent_def, real_inner_smul_left, smul_smul, beamChristoffel_def,
      ← beamJacobian_sq, real_inner_comm (beamTangentVec r_B ξ)]
    congr 1; field_simp [hj_ne]
  have ha2_term : (beamMetricScalar r_B ξ * beamCurvature3 r_B a_2 ξ) =
      ⟪a_2 ξ, deriv (beamTangentVec r_B) ξ⟫ := by
    rw [beamCurvature3_def, real_inner_comm (a_2 ξ)]; field_simp [ha_ne]
  have ha3_term : -(beamMetricScalar r_B ξ * beamCurvature2 r_B a_3 ξ) =
      ⟪a_3 ξ, deriv (beamTangentVec r_B) ξ⟫ := by
    rw [beamCurvature2_def, real_inner_comm (a_3 ξ)]; field_simp [ha_ne]
  rw [ht_term, ← ha2_term, ← ha3_term, neg_smul, ← sub_eq_add_neg] at hexp
  exact hexp

/-- Second moving-frame derivative equation: `a'_{2} = (-k_3) • a_1 + k_1 • a_3`. -/
theorem deriv_beamDirector_two_eq {r_B a_2 a_3 : ℝ → ℝ³} {ξ : ℝ}
    (ha1 : DifferentiableAt ℝ (beamTangentVec r_B) ξ)
    (ha2 : DifferentiableAt ℝ a_2 ξ)
    (hreg : beamTangentVec r_B ξ ≠ 0)
    (htriad : ∀ᶠ s in 𝓝 ξ, IsPositivelyOrientedTriad (beamUnitTangent r_B s) (a_2 s) (a_3 s)) :
    deriv a_2 ξ =
      (-beamCurvature3 r_B a_2 ξ) • beamTangentVec r_B ξ +
        beamTorsion a_2 a_3 ξ • a_3 ξ := by
  have htriad0 : IsPositivelyOrientedTriad (beamUnitTangent r_B ξ) (a_2 ξ) (a_3 ξ) :=
    htriad.self_of_nhds
  have hj_ne : beamJacobian r_B ξ ≠ 0 := norm_ne_zero_iff.mpr hreg
  have horth12 : ∀ᶠ s in 𝓝 ξ, ⟪beamTangentVec r_B s, a_2 s⟫ = 0 := by
    refine htriad.mono fun s hs ↦ ?_
    rw [← beamTangentVec_eq_smul_beamUnitTangent, real_inner_smul_left, hs.2.2.2.1, mul_zero]
  have h12' := inner_deriv_add_eq_zero_of_eventually_orth ha1 ha2 horth12
  have h22' := inner_deriv_self_zero_of_eventually_unit ha2 (htriad.mono fun _ hs ↦ hs.2.1)
  have hexp := htriad0.eq_sum_inner (deriv a_2 ξ)
  have ht_term : ⟪beamUnitTangent r_B ξ, deriv a_2 ξ⟫ • beamUnitTangent r_B ξ =
      (-beamCurvature3 r_B a_2 ξ) • beamTangentVec r_B ξ := by
    rw [beamUnitTangent_def, real_inner_smul_left, smul_smul, beamCurvature3_def,
      ← beamJacobian_sq]
    congr 1
    have h_in : ⟪beamTangentVec r_B ξ, deriv a_2 ξ⟫ = -⟪deriv (beamTangentVec r_B) ξ, a_2 ξ⟫ := by
      linarith
    rw [h_in]; field_simp [hj_ne]
  have h22_symm : ⟪a_2 ξ, deriv a_2 ξ⟫ = 0 := by rw [real_inner_comm]; exact h22'
  have h32_eq : ⟪a_3 ξ, deriv a_2 ξ⟫ = beamTorsion a_2 a_3 ξ := by
    rw [real_inner_comm, ← beamTorsion_def]
  rw [ht_term, h22_symm, zero_smul, add_zero, h32_eq] at hexp
  exact hexp

/-- Third moving-frame derivative equation: `a'_{3} = k_2 • a_1 - k_1 • a_2`. -/
theorem deriv_beamDirector_three_eq {r_B a_2 a_3 : ℝ → ℝ³} {ξ : ℝ}
    (ha1 : DifferentiableAt ℝ (beamTangentVec r_B) ξ)
    (ha2 : DifferentiableAt ℝ a_2 ξ)
    (ha3 : DifferentiableAt ℝ a_3 ξ)
    (hreg : beamTangentVec r_B ξ ≠ 0)
    (htriad : ∀ᶠ s in 𝓝 ξ, IsPositivelyOrientedTriad (beamUnitTangent r_B s) (a_2 s) (a_3 s)) :
    deriv a_3 ξ =
      beamCurvature2 r_B a_3 ξ • beamTangentVec r_B ξ -
        beamTorsion a_2 a_3 ξ • a_2 ξ := by
  have htriad0 : IsPositivelyOrientedTriad (beamUnitTangent r_B ξ) (a_2 ξ) (a_3 ξ) :=
    htriad.self_of_nhds
  have hj_ne : beamJacobian r_B ξ ≠ 0 := norm_ne_zero_iff.mpr hreg
  have horth13 : ∀ᶠ s in 𝓝 ξ, ⟪beamTangentVec r_B s, a_3 s⟫ = 0 := by
    refine htriad.mono fun s hs ↦ ?_
    rw [← beamTangentVec_eq_smul_beamUnitTangent, real_inner_smul_left, hs.2.2.2.2.1, mul_zero]
  have h13' := inner_deriv_add_eq_zero_of_eventually_orth ha1 ha3 horth13
  have h23' := inner_deriv_add_eq_zero_of_eventually_orth ha2 ha3
    (htriad.mono fun _ hs ↦ hs.2.2.2.2.2.1)
  have h33' := inner_deriv_self_zero_of_eventually_unit ha3 (htriad.mono fun _ hs ↦ hs.2.2.1)
  have hexp := htriad0.eq_sum_inner (deriv a_3 ξ)
  have ht_term : ⟪beamUnitTangent r_B ξ, deriv a_3 ξ⟫ • beamUnitTangent r_B ξ =
      beamCurvature2 r_B a_3 ξ • beamTangentVec r_B ξ := by
    rw [beamUnitTangent_def, real_inner_smul_left, smul_smul, beamCurvature2_def,
      ← beamJacobian_sq]
    congr 1
    have h_in : ⟪beamTangentVec r_B ξ, deriv a_3 ξ⟫ = -⟪deriv (beamTangentVec r_B) ξ, a_3 ξ⟫ := by
      linarith
    rw [h_in]; field_simp [hj_ne]
  have ha2_in : ⟪a_2 ξ, deriv a_3 ξ⟫ = -beamTorsion a_2 a_3 ξ := by
    rw [beamTorsion_def]; linarith
  have h33_symm : ⟪a_3 ξ, deriv a_3 ξ⟫ = 0 := by rw [real_inner_comm]; exact h33'
  rw [ht_term, ha2_in, h33_symm, zero_smul, add_zero, neg_smul, ← sub_eq_add_neg] at hexp
  exact hexp

/-- Derivative of the unit tangent vector: `t' = (√a * k_3) • a_2 - (√a * k_2) • a_3`. -/
theorem deriv_beamUnitTangent_eq {r_B a_2 a_3 : ℝ → ℝ³} {ξ : ℝ}
    (ha1 : DifferentiableAt ℝ (beamTangentVec r_B) ξ)
    (hreg : beamTangentVec r_B ξ ≠ 0)
    (htriad : IsPositivelyOrientedTriad (beamUnitTangent r_B ξ) (a_2 ξ) (a_3 ξ)) :
    deriv (beamUnitTangent r_B) ξ =
      (beamJacobian r_B ξ * beamCurvature3 r_B a_2 ξ) • a_2 ξ -
        (beamJacobian r_B ξ * beamCurvature2 r_B a_3 ξ) • a_3 ξ := by
  have hj_ne : beamJacobian r_B ξ ≠ 0 := norm_ne_zero_iff.mpr hreg
  have hsq : HasDerivAt (fun s ↦ ‖beamTangentVec r_B s‖ ^ 2)
      (2 * ⟪beamTangentVec r_B ξ, deriv (beamTangentVec r_B) ξ⟫) ξ := ha1.hasDerivAt.norm_sq
  have hnorm : HasDerivAt (beamJacobian r_B)
      (⟪beamTangentVec r_B ξ, deriv (beamTangentVec r_B) ξ⟫ / beamJacobian r_B ξ) ξ := by
    have hs := hsq.sqrt (pow_ne_zero 2 hj_ne)
    have hfn : (fun s ↦ √(‖beamTangentVec r_B s‖ ^ 2)) = beamJacobian r_B :=
      funext fun s ↦ Real.sqrt_sq (norm_nonneg _)
    rw [hfn, Real.sqrt_sq (norm_nonneg _), mul_div_mul_left _ _ two_ne_zero] at hs
    exact hs
  have ht : HasDerivAt (beamUnitTangent r_B)
      ((beamJacobian r_B ξ)⁻¹ • deriv (beamTangentVec r_B) ξ -
        ((⟪beamTangentVec r_B ξ, deriv (beamTangentVec r_B) ξ⟫ / beamJacobian r_B ξ) /
          beamJacobian r_B ξ ^ 2) • beamTangentVec r_B ξ) ξ := by
    refine ((hnorm.inv hj_ne).smul ha1.hasDerivAt).congr_deriv ?_
    ext i
    simp only [Pi.inv_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [ht.deriv, deriv_beamTangentVec_eq hreg htriad, beamChristoffel_def, ← beamJacobian_sq,
    real_inner_comm (beamTangentVec r_B ξ)]
  have h12 : ⟪beamTangentVec r_B ξ, a_2 ξ⟫ = 0 := by
    have h := htriad.2.2.2.1
    rw [← beamTangentVec_eq_smul_beamUnitTangent, real_inner_smul_left, h, mul_zero]
  have h13 : ⟪beamTangentVec r_B ξ, a_3 ξ⟫ = 0 := by
    have h := htriad.2.2.2.2.1
    rw [← beamTangentVec_eq_smul_beamUnitTangent, real_inner_smul_left, h, mul_zero]
  have h2 : (beamJacobian r_B ξ)⁻¹ * (beamJacobian r_B ξ ^ 2 * beamCurvature3 r_B a_2 ξ) =
      beamJacobian r_B ξ * beamCurvature3 r_B a_2 ξ := by field_simp [hj_ne]
  have h3 : (beamJacobian r_B ξ)⁻¹ * (beamJacobian r_B ξ ^ 2 * beamCurvature2 r_B a_3 ξ) =
      beamJacobian r_B ξ * beamCurvature2 r_B a_3 ξ := by field_simp [hj_ne]
  rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, h12, h13, mul_zero, mul_zero, add_zero, sub_zero,
    real_inner_self_eq_norm_sq, ← beamJacobian_def]
  ext i
  simp only [smul_add, smul_sub, smul_smul, h2, h3, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul]
  field_simp; ring

/-- SR torsion twist decomposition: for `a_2(ξ) = cos φ(ξ) • e_2(ξ) + sin φ(ξ) • e_3(ξ)` and
`a_3(ξ) = -sin φ(ξ) • e_2(ξ) + cos φ(ξ) • e_3(ξ)` where `(e_2, e_3)` is an orthonormal pair near
`ξ` (in particular `(srDirector A_2 T t, srDirector A_3 T t)`), the torsion decomposes as
`beamTorsion a_2 a_3 ξ = ⟪deriv e_2 ξ, e_3 ξ⟫ + deriv φ ξ`. -/
theorem beamTorsion_planarTwist_eq {e_2 e_3 : ℝ → ℝ³} {φ : ℝ → ℝ} {ξ : ℝ}
    (he2 : DifferentiableAt ℝ e_2 ξ) (he3 : DifferentiableAt ℝ e_3 ξ)
    (hφ : DifferentiableAt ℝ φ ξ)
    (h2 : ∀ᶠ s in 𝓝 ξ, ‖e_2 s‖ = 1) (h3 : ∀ᶠ s in 𝓝 ξ, ‖e_3 s‖ = 1)
    (h23 : ∀ᶠ s in 𝓝 ξ, ⟪e_2 s, e_3 s⟫ = 0) :
    beamTorsion
      (fun s ↦ Real.cos (φ s) • e_2 s + Real.sin (φ s) • e_3 s)
      (fun s ↦ -Real.sin (φ s) • e_2 s + Real.cos (φ s) • e_3 s) ξ =
      ⟪deriv e_2 ξ, e_3 ξ⟫ + deriv φ ξ := by
  have he22' := inner_deriv_self_zero_of_eventually_unit he2 h2
  have he33' := inner_deriv_self_zero_of_eventually_unit he3 h3
  have he23' := inner_deriv_add_eq_zero_of_eventually_orth he2 he3 h23
  have hd_cos : HasDerivAt (fun s ↦ Real.cos (φ s)) (-Real.sin (φ ξ) * deriv φ ξ) ξ := by
    simpa [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_cos (φ ξ)).comp ξ hφ.hasDerivAt
  have hd_sin : HasDerivAt (fun s ↦ Real.sin (φ s)) (Real.cos (φ ξ) * deriv φ ξ) ξ := by
    simpa [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_sin (φ ξ)).comp ξ hφ.hasDerivAt
  have hd_a2 : HasDerivAt (fun s ↦ Real.cos (φ s) • e_2 s + Real.sin (φ s) • e_3 s)
      ((Real.cos (φ ξ) • deriv e_2 ξ + (-Real.sin (φ ξ) * deriv φ ξ) • e_2 ξ) +
        (Real.sin (φ ξ) • deriv e_3 ξ + (Real.cos (φ ξ) * deriv φ ξ) • e_3 ξ)) ξ :=
    (hd_cos.smul he2.hasDerivAt).add (hd_sin.smul he3.hasDerivAt)
  rw [beamTorsion_def, hd_a2.deriv]
  have h22_1 : ⟪e_2 ξ, e_2 ξ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h2.self_of_nhds, one_pow]
  have h33_1 : ⟪e_3 ξ, e_3 ξ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h3.self_of_nhds, one_pow]
  have h230 : ⟪e_2 ξ, e_3 ξ⟫ = 0 := h23.self_of_nhds
  have h320 : ⟪e_3 ξ, e_2 ξ⟫ = 0 := by rw [real_inner_comm, h230]
  have h32' : ⟪deriv e_3 ξ, e_2 ξ⟫ = -⟪deriv e_2 ξ, e_3 ξ⟫ := by
    rw [real_inner_comm (e_2 ξ) (deriv e_3 ξ)]; linarith
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    h22_1, h33_1, h230, h320, he22', he33', h32']
  linear_combination (⟪deriv e_2 ξ, e_3 ξ⟫ + deriv φ ξ) * Real.cos_sq_add_sin_sq (φ ξ)

/-- Specialization of the torsion twist decomposition directly to SR directors `beamDirector2` and
`beamDirector3`. -/
theorem beamTorsion_sr_twist_eq {A_2 A_3 T t : ℝ → ℝ³} {φ : ℝ → ℝ} {ξ : ℝ}
    (hA2 : DifferentiableAt ℝ A_2 ξ) (hA3 : DifferentiableAt ℝ A_3 ξ)
    (hT : DifferentiableAt ℝ T ξ) (ht : DifferentiableAt ℝ t ξ)
    (hφ : DifferentiableAt ℝ φ ξ)
    (htriad : ∀ᶠ s in 𝓝 ξ, IsPositivelyOrientedTriad (T s) (A_2 s) (A_3 s))
    (ht_norm : ∀ᶠ s in 𝓝 ξ, ‖t s‖ = 1)
    (hd : srDenom (T ξ) (t ξ) ≠ 0) :
    beamTorsion
      (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (T s) (t s) (φ s))
      (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (T s) (t s) (φ s)) ξ =
      ⟪deriv (fun s ↦ srDirector (A_2 s) (T s) (t s)) ξ, srDirector (A_3 ξ) (T ξ) (t ξ)⟫ +
        deriv φ ξ := by
  have hd_diff : DifferentiableAt ℝ (fun s ↦ srDenom (T s) (t s)) ξ :=
    (differentiableAt_const 1).add (hT.inner ℝ ht)
  have hd_ev : ∀ᶠ s in 𝓝 ξ, srDenom (T s) (t s) ≠ 0 :=
    hd_diff.continuousAt.eventually_ne hd
  have hsr_diff : ∀ {A : ℝ → ℝ³}, DifferentiableAt ℝ A ξ →
      DifferentiableAt ℝ (fun s ↦ srDirector (A s) (T s) (t s)) ξ := by
    intro A hA
    exact hA.sub (((hA.inner ℝ ht).div hd_diff hd).smul (ht.add hT))
  have hsr_triad : ∀ᶠ s in 𝓝 ξ,
      IsPositivelyOrientedTriad (t s)
        (srDirector (A_2 s) (T s) (t s)) (srDirector (A_3 s) (T s) (t s)) := by
    filter_upwards [htriad, ht_norm, hd_ev] with s htr htn hdn
    exact isPositivelyOrientedTriad_srDirector htr htn hdn
  exact beamTorsion_planarTwist_eq (hsr_diff hA2) (hsr_diff hA3) hφ
    (hsr_triad.mono fun _ h ↦ h.2.1) (hsr_triad.mono fun _ h ↦ h.2.2.1)
    (hsr_triad.mono fun _ h ↦ h.2.2.2.2.2.1)

/-! ### Section 3.2.2: Equidistant line kinematics, exact metric determinant, and strains -/

/-- Position vector along an equidistant fiber `\bar{r}_B(ξ) = r_B(ξ) + η • a_2(ξ) + ς • a_3(ξ)`
at cross-sectional coordinates `(η, ς)`. -/
def beamEquidistantPos (r_B a_2 a_3 : ℝ → ℝ³) (ξ η ς : ℝ) : ℝ³ :=
  r_B ξ + η • a_2 ξ + ς • a_3 ξ

theorem beamEquidistantPos_def (r_B a_2 a_3 : ℝ → ℝ³) (ξ η ς : ℝ) :
    beamEquidistantPos r_B a_2 a_3 ξ η ς = r_B ξ + η • a_2 ξ + ς • a_3 ξ := rfl

@[simp, grind =]
theorem beamEquidistantPos_apply (r_B a_2 a_3 : ℝ → ℝ³) (ξ η ς : ℝ) :
    beamEquidistantPos r_B a_2 a_3 ξ η ς = r_B ξ + η • a_2 ξ + ς • a_3 ξ := rfl

/-- Beam shifter scalar `a_0 = 1 - η * k_3 + ς * k_2`. -/
def beamShifter (k_2 k_3 η ς : ℝ) : ℝ :=
  1 - η * k_3 + ς * k_2

theorem beamShifter_def (k_2 k_3 η ς : ℝ) :
    beamShifter k_2 k_3 η ς = 1 - η * k_3 + ς * k_2 := rfl

@[simp, grind =]
theorem beamShifter_apply (k_2 k_3 η ς : ℝ) :
    beamShifter k_2 k_3 η ς = 1 - η * k_3 + ς * k_2 := rfl

/-- Equidistant tangent vector expansion
`\bar{a}_1 = a_0 • a_1 - (ς * k_1) • a_2 + (η * k_1) • a_3`. -/
theorem deriv_beamEquidistantPos {r_B a_2 a_3 : ℝ → ℝ³} {ξ : ℝ} (η ς : ℝ)
    (hr : DifferentiableAt ℝ r_B ξ)
    (ha1 : DifferentiableAt ℝ (beamTangentVec r_B) ξ)
    (ha2 : DifferentiableAt ℝ a_2 ξ) (ha3 : DifferentiableAt ℝ a_3 ξ)
    (hreg : beamTangentVec r_B ξ ≠ 0)
    (htriad : ∀ᶠ s in 𝓝 ξ, IsPositivelyOrientedTriad (beamUnitTangent r_B s) (a_2 s) (a_3 s)) :
    deriv (fun s ↦ beamEquidistantPos r_B a_2 a_3 s η ς) ξ =
      beamShifter (beamCurvature2 r_B a_3 ξ) (beamCurvature3 r_B a_2 ξ) η ς •
          beamTangentVec r_B ξ -
        (ς * beamTorsion a_2 a_3 ξ) • a_2 ξ +
        (η * beamTorsion a_2 a_3 ξ) • a_3 ξ := by
  have hd : HasDerivAt (fun s ↦ r_B s + η • a_2 s + ς • a_3 s)
      (deriv r_B ξ + η • deriv a_2 ξ + ς • deriv a_3 ξ) ξ :=
    (hr.hasDerivAt.add (ha2.hasDerivAt.const_smul η)).add (ha3.hasDerivAt.const_smul ς)
  change deriv (fun s ↦ r_B s + η • a_2 s + ς • a_3 s) ξ = _
  rw [hd.deriv, deriv_beamDirector_two_eq ha1 ha2 hreg htriad,
    deriv_beamDirector_three_eq ha1 ha2 ha3 hreg htriad, beamShifter_def, ← beamTangentVec_def]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Covariant basis `(\bar{a}_1, a_2, a_3)` at an equidistant fiber. -/
def beamEquidistantBasis (a_1 a_2 a_3 : ℝ³) (k_1 k_2 k_3 η ς : ℝ) : Fin 3 → ℝ³ :=
  ![beamShifter k_2 k_3 η ς • a_1 - (ς * k_1) • a_2 + (η * k_1) • a_3, a_2, a_3]

theorem beamEquidistantBasis_def (a_1 a_2 a_3 : ℝ³) (k_1 k_2 k_3 η ς : ℝ) :
    beamEquidistantBasis a_1 a_2 a_3 k_1 k_2 k_3 η ς =
      ![beamShifter k_2 k_3 η ς • a_1 - (ς * k_1) • a_2 + (η * k_1) • a_3, a_2, a_3] := rfl

/-- Exact `3 × 3` covariant metric matrix `[\bar{a}_{ij}]` at an equidistant fiber. -/
def beamEquidistantMetric (a_1 a_2 a_3 : ℝ³) (k_1 k_2 k_3 η ς : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    ⟪beamEquidistantBasis a_1 a_2 a_3 k_1 k_2 k_3 η ς i,
      beamEquidistantBasis a_1 a_2 a_3 k_1 k_2 k_3 η ς j⟫

theorem beamEquidistantMetric_def (a_1 a_2 a_3 : ℝ³) (k_1 k_2 k_3 η ς : ℝ) :
    beamEquidistantMetric a_1 a_2 a_3 k_1 k_2 k_3 η ς =
      Matrix.of fun i j ↦
        ⟪beamEquidistantBasis a_1 a_2 a_3 k_1 k_2 k_3 η ς i,
          beamEquidistantBasis a_1 a_2 a_3 k_1 k_2 k_3 η ς j⟫ := rfl

@[simp, grind =]
theorem beamEquidistantMetric_apply (a_1 a_2 a_3 : ℝ³) (k_1 k_2 k_3 η ς : ℝ) (i j : Fin 3) :
    beamEquidistantMetric a_1 a_2 a_3 k_1 k_2 k_3 η ς i j =
      ⟪beamEquidistantBasis a_1 a_2 a_3 k_1 k_2 k_3 η ς i,
        beamEquidistantBasis a_1 a_2 a_3 k_1 k_2 k_3 η ς j⟫ := rfl

/-- Exact entries `\bar{a}_{11}`, `\bar{a}_{12}`, and `\bar{a}_{13}` of the equidistant metric. -/
theorem beamEquidistantMetric_entries {a_1 a_2 a_3 : ℝ³} (k_1 k_2 k_3 η ς : ℝ)
    (ha2 : ‖a_2‖ = 1) (ha3 : ‖a_3‖ = 1)
    (h12 : ⟪a_1, a_2⟫ = 0) (h13 : ⟪a_1, a_3⟫ = 0) (h23 : ⟪a_2, a_3⟫ = 0) :
    beamEquidistantMetric a_1 a_2 a_3 k_1 k_2 k_3 η ς 0 0 =
        beamShifter k_2 k_3 η ς ^ 2 * ⟪a_1, a_1⟫ + (η ^ 2 + ς ^ 2) * k_1 ^ 2 ∧
      beamEquidistantMetric a_1 a_2 a_3 k_1 k_2 k_3 η ς 0 1 = -ς * k_1 ∧
      beamEquidistantMetric a_1 a_2 a_3 k_1 k_2 k_3 η ς 0 2 = η * k_1 := by
  have h21 : ⟪a_2, a_1⟫ = 0 := by rw [real_inner_comm, h12]
  have h31 : ⟪a_3, a_1⟫ = 0 := by rw [real_inner_comm, h13]
  have h32 : ⟪a_3, a_2⟫ = 0 := by rw [real_inner_comm, h23]
  have h22 : ⟪a_2, a_2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha2, one_pow]
  have h33 : ⟪a_3, a_3⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha3, one_pow]
  refine ⟨?_, ?_, ?_⟩
  · simp only [beamEquidistantMetric_apply, beamEquidistantBasis_def, Matrix.cons_val_zero,
      inner_add_left, inner_sub_left, inner_add_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, h12, h13, h23, h21, h31, h32, h22, h33]
    ring
  · simp only [beamEquidistantMetric_apply, beamEquidistantBasis_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, inner_add_left, inner_sub_left, real_inner_smul_left, h12, h32, h22]
    ring
  · simp only [beamEquidistantMetric_apply, beamEquidistantBasis_def, Matrix.cons_val_zero,
      Matrix.cons_val, inner_add_left, inner_sub_left, real_inner_smul_left, h13, h23, h33]
    ring

/-- **Exact equidistant metric determinant cancellation**: in `det [\bar{a}_{ij}]`, the torsional
term `(η ^ 2 + ς ^ 2) * k_1 ^ 2` cancels identically against the off-diagonal shear entries,
leaving `det [\bar{a}_{ij}] = a_0 ^ 2 * ⟪a_1, a_1⟫` without any approximation. -/
theorem beamEquidistantMetric_det {a_1 a_2 a_3 : ℝ³} (k_1 k_2 k_3 η ς : ℝ)
    (ha2 : ‖a_2‖ = 1) (ha3 : ‖a_3‖ = 1)
    (h12 : ⟪a_1, a_2⟫ = 0) (h13 : ⟪a_1, a_3⟫ = 0) (h23 : ⟪a_2, a_3⟫ = 0) :
    (beamEquidistantMetric a_1 a_2 a_3 k_1 k_2 k_3 η ς).det =
      beamShifter k_2 k_3 η ς ^ 2 * ⟪a_1, a_1⟫ := by
  obtain ⟨h00, h01, h02⟩ :=
    beamEquidistantMetric_entries k_1 k_2 k_3 η ς ha2 ha3 h12 h13 h23
  have h22_1 : ⟪a_2, a_2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha2, one_pow]
  have h33_1 : ⟪a_3, a_3⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha3, one_pow]
  have h32 : ⟪a_3, a_2⟫ = 0 := by rw [real_inner_comm, h23]
  have h10 : beamEquidistantMetric a_1 a_2 a_3 k_1 k_2 k_3 η ς 1 0 = -ς * k_1 := by
    rw [beamEquidistantMetric_apply, real_inner_comm, ← beamEquidistantMetric_apply, h01]
  have h20 : beamEquidistantMetric a_1 a_2 a_3 k_1 k_2 k_3 η ς 2 0 = η * k_1 := by
    rw [beamEquidistantMetric_apply, real_inner_comm, ← beamEquidistantMetric_apply, h02]
  have h11 : beamEquidistantMetric a_1 a_2 a_3 k_1 k_2 k_3 η ς 1 1 = 1 := by
    simpa [beamEquidistantMetric, beamEquidistantBasis] using h22_1
  have h12' : beamEquidistantMetric a_1 a_2 a_3 k_1 k_2 k_3 η ς 1 2 = 0 := by
    simpa [beamEquidistantMetric, beamEquidistantBasis] using h23
  have h21' : beamEquidistantMetric a_1 a_2 a_3 k_1 k_2 k_3 η ς 2 1 = 0 := by
    simpa [beamEquidistantMetric, beamEquidistantBasis] using h32
  have h22 : beamEquidistantMetric a_1 a_2 a_3 k_1 k_2 k_3 η ς 2 2 = 1 := by
    simpa [beamEquidistantMetric, beamEquidistantBasis] using h33_1
  rw [Matrix.det_fin_three, h00, h01, h02, h10, h20, h11, h12', h21', h22]
  ring

/-- Equidistant line Jacobian `\bar{j}_B = √(det [\bar{a}_{ij}])`. -/
def beamEquidistantJacobian (a_1 a_2 a_3 : ℝ³) (k_1 k_2 k_3 η ς : ℝ) : ℝ :=
  √((beamEquidistantMetric a_1 a_2 a_3 k_1 k_2 k_3 η ς).det)

theorem beamEquidistantJacobian_def (a_1 a_2 a_3 : ℝ³) (k_1 k_2 k_3 η ς : ℝ) :
    beamEquidistantJacobian a_1 a_2 a_3 k_1 k_2 k_3 η ς =
      √((beamEquidistantMetric a_1 a_2 a_3 k_1 k_2 k_3 η ς).det) := rfl

@[simp, grind =]
theorem beamEquidistantJacobian_apply (a_1 a_2 a_3 : ℝ³) (k_1 k_2 k_3 η ς : ℝ) :
    beamEquidistantJacobian a_1 a_2 a_3 k_1 k_2 k_3 η ς =
      √((beamEquidistantMetric a_1 a_2 a_3 k_1 k_2 k_3 η ς).det) := rfl

theorem beamEquidistantJacobian_eq_abs {a_1 a_2 a_3 : ℝ³} (k_1 k_2 k_3 η ς : ℝ)
    (ha2 : ‖a_2‖ = 1) (ha3 : ‖a_3‖ = 1)
    (h12 : ⟪a_1, a_2⟫ = 0) (h13 : ⟪a_1, a_3⟫ = 0) (h23 : ⟪a_2, a_3⟫ = 0) :
    beamEquidistantJacobian a_1 a_2 a_3 k_1 k_2 k_3 η ς =
      |beamShifter k_2 k_3 η ς| * ‖a_1‖ := by
  rw [beamEquidistantJacobian_def,
    beamEquidistantMetric_det k_1 k_2 k_3 η ς ha2 ha3 h12 h13 h23,
    real_inner_self_eq_norm_sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
    Real.sqrt_sq (norm_nonneg _)]

theorem beamEquidistantJacobian_of_shifter_nonneg {a_1 a_2 a_3 : ℝ³} {k_1 k_2 k_3 η ς : ℝ}
    (ha0 : 0 ≤ beamShifter k_2 k_3 η ς)
    (ha2 : ‖a_2‖ = 1) (ha3 : ‖a_3‖ = 1)
    (h12 : ⟪a_1, a_2⟫ = 0) (h13 : ⟪a_1, a_3⟫ = 0) (h23 : ⟪a_2, a_3⟫ = 0) :
    beamEquidistantJacobian a_1 a_2 a_3 k_1 k_2 k_3 η ς =
      beamShifter k_2 k_3 η ς * ‖a_1‖ := by
  rw [beamEquidistantJacobian_eq_abs k_1 k_2 k_3 η ς ha2 ha3 h12 h13 h23, abs_of_nonneg ha0]

/-- Linearized equidistant axial metric `\bar{a}^{\mathrm{lin}}_{11} = (1 - 2 η k_3 + 2 ς k_2) a`
obtained by neglecting quadratic terms in cross-sectional coordinates `(η, ς)`. -/
def beamLinearizedEquidistantMetric11 (a k_2 k_3 η ς : ℝ) : ℝ :=
  (1 - 2 * η * k_3 + 2 * ς * k_2) * a

theorem beamLinearizedEquidistantMetric11_def (a k_2 k_3 η ς : ℝ) :
    beamLinearizedEquidistantMetric11 a k_2 k_3 η ς =
      (1 - 2 * η * k_3 + 2 * ς * k_2) * a := rfl

@[simp, grind =]
theorem beamLinearizedEquidistantMetric11_apply (a k_2 k_3 η ς : ℝ) :
    beamLinearizedEquidistantMetric11 a k_2 k_3 η ς =
      (1 - 2 * η * k_3 + 2 * ς * k_2) * a := rfl

/-- Exact quadratic remainder between `\bar{a}_{11}` and `\bar{a}^{\mathrm{lin}}_{11}`. -/
theorem beamEquidistantMetric11_sub_linearized {a_1 a_2 a_3 : ℝ³} (k_1 k_2 k_3 η ς : ℝ)
    (ha2 : ‖a_2‖ = 1) (ha3 : ‖a_3‖ = 1)
    (h12 : ⟪a_1, a_2⟫ = 0) (h13 : ⟪a_1, a_3⟫ = 0) (h23 : ⟪a_2, a_3⟫ = 0) :
    beamEquidistantMetric a_1 a_2 a_3 k_1 k_2 k_3 η ς 0 0 -
        beamLinearizedEquidistantMetric11 ⟪a_1, a_1⟫ k_2 k_3 η ς =
      (-η * k_3 + ς * k_2) ^ 2 * ⟪a_1, a_1⟫ + (η ^ 2 + ς ^ 2) * k_1 ^ 2 := by
  rw [(beamEquidistantMetric_entries k_1 k_2 k_3 η ς ha2 ha3 h12 h13 h23).1,
    beamLinearizedEquidistantMetric11_def, beamShifter_def]
  ring

/-- Axial Green–Lagrange reference strain `ε_{11}(ξ) = (1 / 2) * (a(ξ) - A(ξ))` of the beam
centerline. -/
def beamAxialStrain (R_B r_B : ℝ → ℝ³) (ξ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (beamMetricScalar r_B ξ - beamMetricScalar R_B ξ)

theorem beamAxialStrain_def (R_B r_B : ℝ → ℝ³) (ξ : ℝ) :
    beamAxialStrain R_B r_B ξ =
      (1 / 2 : ℝ) * (beamMetricScalar r_B ξ - beamMetricScalar R_B ξ) := rfl

@[simp, grind =]
theorem beamAxialStrain_apply (R_B r_B : ℝ → ℝ³) (ξ : ℝ) :
    beamAxialStrain R_B r_B ξ =
      (1 / 2 : ℝ) * (beamMetricScalar r_B ξ - beamMetricScalar R_B ξ) := rfl

/-- Torsional reference strain `κ_1 = k_1 - K_1`. -/
def beamTorsionalStrain (K_1 k_1 : ℝ) : ℝ :=
  k_1 - K_1

theorem beamTorsionalStrain_def (K_1 k_1 : ℝ) : beamTorsionalStrain K_1 k_1 = k_1 - K_1 := rfl

@[simp, grind =]
theorem beamTorsionalStrain_apply (K_1 k_1 : ℝ) : beamTorsionalStrain K_1 k_1 = k_1 - K_1 := rfl

/-- Second bending reference strain `κ_2 = a * k_2 - A * K_2` (`= -⟪a'_{1}, a_3⟫ + ⟪A'_{1}, A_3⟫`
on regular axes). -/
def beamBendingStrain2 (R_B A_3 r_B a_3 : ℝ → ℝ³) (ξ : ℝ) : ℝ :=
  beamMetricScalar r_B ξ * beamCurvature2 r_B a_3 ξ -
    beamMetricScalar R_B ξ * beamCurvature2 R_B A_3 ξ

theorem beamBendingStrain2_def (R_B A_3 r_B a_3 : ℝ → ℝ³) (ξ : ℝ) :
    beamBendingStrain2 R_B A_3 r_B a_3 ξ =
      beamMetricScalar r_B ξ * beamCurvature2 r_B a_3 ξ -
        beamMetricScalar R_B ξ * beamCurvature2 R_B A_3 ξ := rfl

@[simp, grind =]
theorem beamBendingStrain2_apply (R_B A_3 r_B a_3 : ℝ → ℝ³) (ξ : ℝ) :
    beamBendingStrain2 R_B A_3 r_B a_3 ξ =
      beamMetricScalar r_B ξ * beamCurvature2 r_B a_3 ξ -
        beamMetricScalar R_B ξ * beamCurvature2 R_B A_3 ξ := rfl

theorem beamBendingStrain2_eq_inner {R_B A_3 r_B a_3 : ℝ → ℝ³} {ξ : ℝ}
    (hR : beamTangentVec R_B ξ ≠ 0) (hr : beamTangentVec r_B ξ ≠ 0) :
    beamBendingStrain2 R_B A_3 r_B a_3 ξ =
      -⟪deriv (beamTangentVec r_B) ξ, a_3 ξ⟫ + ⟪deriv (beamTangentVec R_B) ξ, A_3 ξ⟫ := by
  have hA : beamMetricScalar R_B ξ ≠ 0 := inner_self_ne_zero.mpr hR
  have ha : beamMetricScalar r_B ξ ≠ 0 := inner_self_ne_zero.mpr hr
  rw [beamBendingStrain2_def, beamCurvature2_def, beamCurvature2_def]
  field_simp [hA, ha]; ring

/-- Third bending reference strain `κ_3 = a * k_3 - A * K_3` (`= ⟪a'_{1}, a_2⟫ - ⟪A'_{1}, A_2⟫`
on regular axes). -/
def beamBendingStrain3 (R_B A_2 r_B a_2 : ℝ → ℝ³) (ξ : ℝ) : ℝ :=
  beamMetricScalar r_B ξ * beamCurvature3 r_B a_2 ξ -
    beamMetricScalar R_B ξ * beamCurvature3 R_B A_2 ξ

theorem beamBendingStrain3_def (R_B A_2 r_B a_2 : ℝ → ℝ³) (ξ : ℝ) :
    beamBendingStrain3 R_B A_2 r_B a_2 ξ =
      beamMetricScalar r_B ξ * beamCurvature3 r_B a_2 ξ -
        beamMetricScalar R_B ξ * beamCurvature3 R_B A_2 ξ := rfl

@[simp, grind =]
theorem beamBendingStrain3_apply (R_B A_2 r_B a_2 : ℝ → ℝ³) (ξ : ℝ) :
    beamBendingStrain3 R_B A_2 r_B a_2 ξ =
      beamMetricScalar r_B ξ * beamCurvature3 r_B a_2 ξ -
        beamMetricScalar R_B ξ * beamCurvature3 R_B A_2 ξ := rfl

theorem beamBendingStrain3_eq_inner {R_B A_2 r_B a_2 : ℝ → ℝ³} {ξ : ℝ}
    (hR : beamTangentVec R_B ξ ≠ 0) (hr : beamTangentVec r_B ξ ≠ 0) :
    beamBendingStrain3 R_B A_2 r_B a_2 ξ =
      ⟪deriv (beamTangentVec r_B) ξ, a_2 ξ⟫ - ⟪deriv (beamTangentVec R_B) ξ, A_2 ξ⟫ := by
  have hA : beamMetricScalar R_B ξ ≠ 0 := inner_self_ne_zero.mpr hR
  have ha : beamMetricScalar r_B ξ ≠ 0 := inner_self_ne_zero.mpr hr
  rw [beamBendingStrain3_def, beamCurvature3_def, beamCurvature3_def]
  field_simp [hA, ha]

/-- Linearized equidistant axial Green–Lagrange strain identity:
`(1 / 2) * (\bar{a}^{\mathrm{lin}}_{11} - \bar{A}^{\mathrm{lin}}_{11}) = ε_{11} - η κ_3 + ς κ_2`.
-/
theorem beamEquidistantAxialStrain_linearized_eq
    (R_B A_2 A_3 r_B a_2 a_3 : ℝ → ℝ³) (ξ η ς : ℝ) :
    (1 / 2 : ℝ) *
        (beamLinearizedEquidistantMetric11 (beamMetricScalar r_B ξ)
            (beamCurvature2 r_B a_3 ξ) (beamCurvature3 r_B a_2 ξ) η ς -
          beamLinearizedEquidistantMetric11 (beamMetricScalar R_B ξ)
            (beamCurvature2 R_B A_3 ξ) (beamCurvature3 R_B A_2 ξ) η ς) =
      beamAxialStrain R_B r_B ξ - η * beamBendingStrain3 R_B A_2 r_B a_2 ξ +
        ς * beamBendingStrain2 R_B A_3 r_B a_3 ξ := by
  simp only [beamLinearizedEquidistantMetric11_def, beamAxialStrain_def,
    beamBendingStrain2_def, beamBendingStrain3_def]
  ring

/-- Exact equidistant shear Green–Lagrange strain identities:
`(1 / 2) * (\bar{a}_{12} - \bar{A}_{12}) = -(1 / 2) * ς * κ_1` and
`(1 / 2) * (\bar{a}_{13} - \bar{A}_{13}) = (1 / 2) * η * κ_1`. -/
theorem beamEquidistantShearStrains_eq
    {A_1 A_2 A_3 a_1 a_2 a_3 : ℝ³} (K_1 K_2 K_3 k_1 k_2 k_3 η ς : ℝ)
    (hA2 : ‖A_2‖ = 1) (hA3 : ‖A_3‖ = 1)
    (hA12 : ⟪A_1, A_2⟫ = 0) (hA13 : ⟪A_1, A_3⟫ = 0) (hA23 : ⟪A_2, A_3⟫ = 0)
    (ha2 : ‖a_2‖ = 1) (ha3 : ‖a_3‖ = 1)
    (ha12 : ⟪a_1, a_2⟫ = 0) (ha13 : ⟪a_1, a_3⟫ = 0) (ha23 : ⟪a_2, a_3⟫ = 0) :
    (1 / 2 : ℝ) *
        (beamEquidistantMetric a_1 a_2 a_3 k_1 k_2 k_3 η ς 0 1 -
          beamEquidistantMetric A_1 A_2 A_3 K_1 K_2 K_3 η ς 0 1) =
        -(1 / 2 : ℝ) * ς * beamTorsionalStrain K_1 k_1 ∧
      (1 / 2 : ℝ) *
        (beamEquidistantMetric a_1 a_2 a_3 k_1 k_2 k_3 η ς 0 2 -
          beamEquidistantMetric A_1 A_2 A_3 K_1 K_2 K_3 η ς 0 2) =
        (1 / 2 : ℝ) * η * beamTorsionalStrain K_1 k_1 := by
  obtain ⟨_, h01, h02⟩ := beamEquidistantMetric_entries k_1 k_2 k_3 η ς ha2 ha3 ha12 ha13 ha23
  obtain ⟨_, hA01, hA02⟩ := beamEquidistantMetric_entries K_1 K_2 K_3 η ς hA2 hA3 hA12 hA13 hA23
  rw [h01, hA01, h02, hA02, beamTorsionalStrain_def]
  constructor <;> ring

private theorem hasDerivAt_toLp3 {f₀ f₁ f₂ : ℝ → ℝ} {f₀' f₁' f₂' ξ : ℝ}
    (h₀ : HasDerivAt f₀ f₀' ξ) (h₁ : HasDerivAt f₁ f₁' ξ) (h₂ : HasDerivAt f₂ f₂' ξ) :
    HasDerivAt (fun s ↦ (toLp 2 ![f₀ s, f₁ s, f₂ s] : ℝ³)) (toLp 2 ![f₀', f₁', f₂']) ξ := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_euclidean]
  intro i
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ (toLp 2 ![f₀', f₁', f₂'] : ℝ³) =
      ContinuousLinearMap.toSpanSingleton ℝ (![f₀', f₁', f₂'] i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
  fin_cases i <;> simpa using ‹_›

/-- **Counterexample 1 (uniformly stretched straight beam)**: for `R_B(ξ) = (ξ, 0, 0)` and
`r_B(ξ) = (2 ξ, 0, 0)` (`J_B = 1 > 0`, `j_B = 2 > 0`), the Green–Lagrange strain on the beam axis
(`η = ς = 0`) equals `3 / 2`, whereas `a_{11} - A_{11} = 3`. -/
theorem erratum_beamAxialStrain_stretched_straight (ξ : ℝ) :
    let R_B : ℝ → ℝ³ := fun s ↦ toLp 2 ![s, 0, 0]
    let r_B : ℝ → ℝ³ := fun s ↦ toLp 2 ![2 * s, 0, 0]
    let e₂ : ℝ³ := toLp 2 ![0, 1, 0]
    let e₃ : ℝ³ := toLp 2 ![0, 0, 1]
    0 < beamJacobian R_B ξ ∧ 0 < beamJacobian r_B ξ ∧
      (1 / 2 : ℝ) *
          (beamEquidistantMetric (beamTangentVec r_B ξ) e₂ e₃ 0 0 0 0 0 0 0 -
            beamEquidistantMetric (beamTangentVec R_B ξ) e₂ e₃ 0 0 0 0 0 0 0) = 3 / 2 ∧
      beamMetricScalar r_B ξ - beamMetricScalar R_B ξ = 3 ∧
      (1 / 2 : ℝ) *
          (beamEquidistantMetric (beamTangentVec r_B ξ) e₂ e₃ 0 0 0 0 0 0 0 -
            beamEquidistantMetric (beamTangentVec R_B ξ) e₂ e₃ 0 0 0 0 0 0 0) ≠
        beamMetricScalar r_B ξ - beamMetricScalar R_B ξ := by
  intro R_B r_B e₂ e₃
  have hdR : beamTangentVec R_B ξ = toLp 2 ![1, 0, 0] :=
    (hasDerivAt_toLp3 (hasDerivAt_id ξ) (hasDerivAt_const ξ 0) (hasDerivAt_const ξ 0)).deriv
  have hdr : beamTangentVec r_B ξ = toLp 2 ![2, 0, 0] := by
    have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 ξ := by
      simpa using (hasDerivAt_id ξ).const_mul 2
    exact (hasDerivAt_toLp3 h2 (hasDerivAt_const ξ 0) (hasDerivAt_const ξ 0)).deriv
  have hmR : beamMetricScalar R_B ξ = 1 := by
    rw [beamMetricScalar_def, hdR, inner_eq_dot3]; simp
  have hmr : beamMetricScalar r_B ξ = 4 := by
    rw [beamMetricScalar_def, hdr, inner_eq_dot3]; simp; norm_num
  have hjR : 0 < beamJacobian R_B ξ := by rw [beamJacobian_eq_sqrt, hmR]; norm_num
  have hjr : 0 < beamJacobian r_B ξ := by rw [beamJacobian_eq_sqrt, hmr]; norm_num
  have heq : (1 / 2 : ℝ) *
      (beamEquidistantMetric (beamTangentVec r_B ξ) e₂ e₃ 0 0 0 0 0 0 0 -
        beamEquidistantMetric (beamTangentVec R_B ξ) e₂ e₃ 0 0 0 0 0 0 0) = 3 / 2 := by
    simp only [beamEquidistantMetric_apply, beamEquidistantBasis_def, beamShifter_def,
      Matrix.cons_val_zero, hdR, hdr, inner_eq_dot3]
    norm_num [vec3_dotProduct]
  exact ⟨hjR, hjr, heq, by linarith, by linarith⟩

/-- **Counterexample 2 (uniformly twisted straight beam)**: for `R_B(ξ) = r_B(ξ) = (ξ, 0, 0)` with
untwisted reference frame (`K_1 = 0`) and linear twist `φ(ξ) = ξ` (`k_1 = 1`), at `η = 1, ς = 1`
the equidistant shear strains equal `-1 / 2` and `+1 / 2`, differing from the printed `-ς κ_1 = -1`
and `-η κ_1 = -1`. -/
theorem erratum_beamShearStrain_twisted_straight (ξ : ℝ) :
    let r_B : ℝ → ℝ³ := fun s ↦ toLp 2 ![s, 0, 0]
    let A_2 : ℝ → ℝ³ := fun _ ↦ toLp 2 ![0, 1, 0]
    let A_3 : ℝ → ℝ³ := fun _ ↦ toLp 2 ![0, 0, 1]
    let a_2 : ℝ → ℝ³ := fun s ↦ toLp 2 ![0, Real.cos s, Real.sin s]
    let a_3 : ℝ → ℝ³ := fun s ↦ toLp 2 ![0, -Real.sin s, Real.cos s]
    let K_1 := beamTorsion A_2 A_3 ξ
    let k_1 := beamTorsion a_2 a_3 ξ
    let κ_1 := beamTorsionalStrain K_1 k_1
    0 < beamJacobian r_B ξ ∧ K_1 = 0 ∧ k_1 = 1 ∧
      (1 / 2 : ℝ) *
          (beamEquidistantMetric (beamTangentVec r_B ξ) (a_2 ξ) (a_3 ξ) k_1 0 0 1 1 0 1 -
            beamEquidistantMetric (beamTangentVec r_B ξ) (A_2 ξ) (A_3 ξ) K_1 0 0 1 1 0 1) =
        -1 / 2 ∧
      (-1 / 2 : ℝ) ≠ -(1 : ℝ) * κ_1 ∧
      (1 / 2 : ℝ) *
          (beamEquidistantMetric (beamTangentVec r_B ξ) (a_2 ξ) (a_3 ξ) k_1 0 0 1 1 0 2 -
            beamEquidistantMetric (beamTangentVec r_B ξ) (A_2 ξ) (A_3 ξ) K_1 0 0 1 1 0 2) =
        1 / 2 ∧
      (1 / 2 : ℝ) ≠ -(1 : ℝ) * κ_1 := by
  intro r_B A_2 A_3 a_2 a_3 K_1 k_1 κ_1
  have hdr : beamTangentVec r_B ξ = toLp 2 ![1, 0, 0] :=
    (hasDerivAt_toLp3 (hasDerivAt_id ξ) (hasDerivAt_const ξ 0) (hasDerivAt_const ξ 0)).deriv
  have hjr : 0 < beamJacobian r_B ξ := by
    rw [beamJacobian_eq_sqrt, beamMetricScalar_def, hdr, inner_eq_dot3]
    norm_num [vec3_dotProduct]
  have hK1 : K_1 = 0 := by
    simp [K_1, A_2]
  have hda2 : deriv a_2 ξ = toLp 2 ![0, -Real.sin ξ, Real.cos ξ] :=
    (hasDerivAt_toLp3 (hasDerivAt_const ξ 0) (Real.hasDerivAt_cos ξ) (Real.hasDerivAt_sin ξ)).deriv
  have hk1 : k_1 = 1 := by
    rw [show k_1 = ⟪deriv a_2 ξ, a_3 ξ⟫ from rfl, hda2, inner_eq_dot3]
    simp only [a_3, vec3_dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination Real.cos_sq_add_sin_sq ξ
  have hκ1 : κ_1 = 1 := by simp [κ_1, hK1, hk1]
  have htriad_r : IsPositivelyOrientedTriad (toLp 2 ![1, 0, 0]) (a_2 ξ) (a_3 ξ) := by
    convert isPositivelyOrientedTriad_planarTwist isPositivelyOrientedTriad_std ξ using 1
    · apply ext_ofLp3; intro i; fin_cases i <;> simp [a_2]
    · apply ext_ofLp3; intro i; fin_cases i <;> simp [a_3]
  have htriad_R := isPositivelyOrientedTriad_std
  obtain ⟨hs12, hs13⟩ := beamEquidistantShearStrains_eq
    (A_1 := beamTangentVec r_B ξ) (A_2 := A_2 ξ) (A_3 := A_3 ξ)
    (a_1 := beamTangentVec r_B ξ) (a_2 := a_2 ξ) (a_3 := a_3 ξ)
    K_1 0 0 k_1 0 0 1 1
    htriad_R.2.1 htriad_R.2.2.1
    (hdr ▸ htriad_R.2.2.2.1) (hdr ▸ htriad_R.2.2.2.2.1) htriad_R.2.2.2.2.2.1
    htriad_r.2.1 htriad_r.2.2.1
    (hdr ▸ htriad_r.2.2.2.1) (hdr ▸ htriad_r.2.2.2.2.1) htriad_r.2.2.2.2.2.1
  have hκ1' : beamTorsionalStrain K_1 k_1 = 1 := hκ1
  rw [hκ1'] at hs12 hs13
  exact ⟨hjr, hK1, hk1, by linarith, by rw [hκ1]; norm_num, by linarith, by rw [hκ1]; norm_num⟩

/-- **Counterexample 3 (radially expanded circular beam)**: for `R_B(ξ) = (cos ξ, sin ξ, 0)` and
`r_B(ξ) = (2 cos ξ, 2 sin ξ, 0)` with inward normal director `A_2(ξ) = a_2(ξ) = (-cos ξ, -sin ξ, 0)`
(`J_B = 1 > 0`, `j_B = 2 > 0`), `κ_3 = a k_3 - A K_3 = 1`, whereas the printed formula
`a (k_3 - K_3)` gives `-2`. -/
theorem erratum_beamBendingStrain_expanded_circle (ξ : ℝ) :
    let R_B : ℝ → ℝ³ := fun s ↦ toLp 2 ![Real.cos s, Real.sin s, 0]
    let r_B : ℝ → ℝ³ := fun s ↦ toLp 2 ![2 * Real.cos s, 2 * Real.sin s, 0]
    let A_2 : ℝ → ℝ³ := fun s ↦ toLp 2 ![-Real.cos s, -Real.sin s, 0]
    0 < beamJacobian R_B ξ ∧ 0 < beamJacobian r_B ξ ∧
      beamBendingStrain3 R_B A_2 r_B A_2 ξ = 1 ∧
      beamMetricScalar r_B ξ * (beamCurvature3 r_B A_2 ξ - beamCurvature3 R_B A_2 ξ) = -2 ∧
      beamBendingStrain3 R_B A_2 r_B A_2 ξ ≠
        beamMetricScalar r_B ξ * (beamCurvature3 r_B A_2 ξ - beamCurvature3 R_B A_2 ξ) := by
  intro R_B r_B A_2
  have hdR_all : ∀ s, beamTangentVec R_B s = toLp 2 ![-Real.sin s, Real.cos s, 0] := fun s ↦
    (hasDerivAt_toLp3 (Real.hasDerivAt_cos s) (Real.hasDerivAt_sin s) (hasDerivAt_const s 0)).deriv
  have hdr_all : ∀ s, beamTangentVec r_B s = toLp 2 ![-2 * Real.sin s, 2 * Real.cos s, 0] := by
    intro s
    have h0 : HasDerivAt (fun u ↦ 2 * Real.cos u) (-2 * Real.sin s) s := by
      simpa [neg_mul] using (Real.hasDerivAt_cos s).const_mul 2
    have h1 : HasDerivAt (fun u ↦ 2 * Real.sin u) (2 * Real.cos s) s :=
      (Real.hasDerivAt_sin s).const_mul 2
    exact (hasDerivAt_toLp3 h0 h1 (hasDerivAt_const s 0)).deriv
  have hddR : deriv (beamTangentVec R_B) ξ = toLp 2 ![-Real.cos ξ, -Real.sin ξ, 0] := by
    rw [funext hdR_all]
    exact (hasDerivAt_toLp3 (Real.hasDerivAt_sin ξ).neg (Real.hasDerivAt_cos ξ)
      (hasDerivAt_const ξ 0)).deriv
  have hddr : deriv (beamTangentVec r_B) ξ = toLp 2 ![-2 * Real.cos ξ, -2 * Real.sin ξ, 0] := by
    rw [funext hdr_all]
    have h0 : HasDerivAt (fun u ↦ -2 * Real.sin u) (-2 * Real.cos ξ) ξ :=
      (Real.hasDerivAt_sin ξ).const_mul (-2)
    have h1 : HasDerivAt (fun u ↦ 2 * Real.cos u) (-2 * Real.sin ξ) ξ := by
      simpa [neg_mul] using (Real.hasDerivAt_cos ξ).const_mul 2
    exact (hasDerivAt_toLp3 h0 h1 (hasDerivAt_const ξ 0)).deriv
  have hmR : beamMetricScalar R_B ξ = 1 := by
    rw [beamMetricScalar_def, hdR_all ξ, inner_eq_dot3]
    simp only [vec3_dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination Real.cos_sq_add_sin_sq ξ
  have hmr : beamMetricScalar r_B ξ = 4 := by
    rw [beamMetricScalar_def, hdr_all ξ, inner_eq_dot3]
    simp only [vec3_dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination 4 * Real.cos_sq_add_sin_sq ξ
  have hKR : beamCurvature3 R_B A_2 ξ = 1 := by
    rw [beamCurvature3_def, hddR, hmR, inner_eq_dot3]
    simp only [A_2, vec3_dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, div_one]
    linear_combination Real.cos_sq_add_sin_sq ξ
  have hkr : beamCurvature3 r_B A_2 ξ = 1 / 2 := by
    rw [beamCurvature3_def, hddr, hmr, inner_eq_dot3]
    simp only [A_2, vec3_dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (1 / 2) * Real.cos_sq_add_sin_sq ξ
  have hjR : 0 < beamJacobian R_B ξ := by rw [beamJacobian_eq_sqrt, hmR]; norm_num
  have hjr : 0 < beamJacobian r_B ξ := by rw [beamJacobian_eq_sqrt, hmr]; norm_num
  have hbend : beamBendingStrain3 R_B A_2 r_B A_2 ξ = 1 := by
    rw [beamBendingStrain3_def, hmr, hkr, hmR, hKR]; norm_num
  have hprinted : beamMetricScalar r_B ξ * (beamCurvature3 r_B A_2 ξ - beamCurvature3 R_B A_2 ξ) =
      -2 := by
    rw [hmr, hkr, hKR]; norm_num
  exact ⟨hjR, hjr, hbend, hprinted, by linarith⟩

end Papers.arxiv_2602_24076
end
