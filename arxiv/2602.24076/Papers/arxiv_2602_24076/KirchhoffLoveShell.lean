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

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Basic
public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Christoffel
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Kirchhoff–Love Shell Kinematics, Constitutive Law, and Virtual Work

This module formalizes the Kirchhoff–Love (KL) thin-shell formulation from Section 3.1 of
Borković, Gfrerer, and Sauer (`arXiv:2602.24076v1`) on genuine smooth surface parametrizations
`EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)` via
`PaperLib.Geometry.DifferentialGeometry.ParametricSurface`, proved under standard Lean axioms.
Consistent linearization of the shell virtual work (Appendix A) is formalized in
`Papers.arxiv_2602_24076.ShellLinearization`.

## Main declarations

* `Papers.arxiv_2602_24076.deformedMidsurface` and
  `Papers.arxiv_2602_24076.shellContravariantBasis`: deformed shell midsurface
  `r_S = R_S + u_S` and contravariant tangent basis `g^α = ∑_β g^{αβ} g_β`, with duality
  `g_α · g^β = δ_α^β`, metric identity `g^α · g^β = g^{αβ}`, normal orthogonality
  `g^α · n = 0`, and 3D Euclidean identity decompositions.
* `Papers.arxiv_2602_24076.shellDeformGrad`, `Papers.arxiv_2602_24076.shellMembraneStrain`,
  `Papers.arxiv_2602_24076.shellBendingStrain`, and
  `Papers.arxiv_2602_24076.shellCurvatureTensor`: surface deformation gradient
  `F = ∑_α g_α ⊗ G^α`, Green–Lagrange membrane strain `E_{αβ} = (1 / 2)(g_{αβ} - G_{αβ})`,
  bending strain `K_{αβ} = b_{αβ} - B_{αβ}`, Weingarten normal-derivative identities
  `b_{αβ} = -g_α · n_{,β}` and `n_{,β} = -∑_α b_{αβ} g^α`, and pullback `F^T b F`.
* `Papers.arxiv_2602_24076.shellEquidistantPos` and
  `Papers.arxiv_2602_24076.shellLinearizedEquidistantMetric`: equidistant surface geometry,
  tangent vectors `\bar{g}_α`, exact metric `\bar{g}_{αβ}`, linearized metric
  `g_{αβ} - 2 ζ b_{αβ}`, and the corrected equidistant Green–Lagrange strain
  `\bar{E}_{αβ} = E_{αβ} - ζ K_{αβ}` (with a concrete globally regular smooth shell witness
  refuting the printed factor `(1 / 2) E_{αβ}`).
* `Papers.arxiv_2602_24076.shellConstitutiveTensor`,
  `Papers.arxiv_2602_24076.shellMembraneForce`,
  `Papers.arxiv_2602_24076.shellBendingMoment`: St. Venant–Kirchhoff plane-stress constitutive
  tensor (with major/minor symmetries and strict positive definiteness for `μ > 0` and
  `-1 < ν < 1`), section force and moment resultants, and exact 1D Bochner interval integration
  across `[-h / 2, h / 2]`.
* `Papers.arxiv_2602_24076.shellMembraneStrainVariation`,
  `Papers.arxiv_2602_24076.shellBendingStrainVariation`,
  `Papers.arxiv_2602_24076.shellStrainEnergyDensity`,
  `Papers.arxiv_2602_24076.shellVirtualWorkIntegrand`, and
  `Papers.arxiv_2602_24076.shellVirtualWork`: first variations `δE_{αβ}`, `δn`, `δK_{αβ}`,
  pointwise strain energy derivative via major symmetry of `shellConstitutiveTensor`, and the
  2D area-integrated shell virtual work functional over a measurable parametric domain `A_S`.

## Source correspondence

* `beamshell03.tex`, Section 3.1.1 (`517-620`): midsurface kinematics, contravariant basis,
  Weingarten identities,
  deformation gradient, and Green–Lagrange strains.
* `beamshell03.tex`, Section 3.1.2 (`621-670`, `\label{eqs11}`–`\label{eqs4}`): equidistant
  surface kinematics and corrected equidistant strain.
* `beamshell03.tex`, Section 3.1.3 (`671-732`): plane-stress
  constitutive law, thickness integration, variations `δE_{αβ}`, `δK_{αβ}`, and virtual work.

## Formalization Notes

* `beamshell03.tex`, Section 3.1.2 (`667`): the last equality in the displayed equidistant
  Green–Lagrange strain prints `((1 / 2) E_{αβ} - ζ K_{αβ})`, whereas substituting the linearized
  equidistant metric yields `(1 / 2)(\bar{g}^{\mathrm{lin}}_{αβ} - \bar{G}^{\mathrm{lin}}_{αβ}) =
  E_{αβ} - ζ K_{αβ}` (without the spurious `1 / 2` factor on `E_{αβ}`). Verified on a concrete
  globally regular smooth stretched flat shell (`erratum_equidistantStrain_witness_regular`,
  `erratum_equidistantStrain_printed_factor_ne`).
-/

@[expose] public section

open Function Matrix ParametricSurface WithLp
open scoped ContDiff Matrix RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2602_24076

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Section 3.1.1: Midsurface kinematics, contravariant basis, and 3D identity split -/

section MidsurfaceKinematics

/-- Deformed shell midsurface position `r_S(θ) = R_S(θ) + u_S(θ)`. -/
def deformedMidsurface (R_S u_S : ℝ² → ℝ³) (θ : ℝ²) : ℝ³ :=
  R_S θ + u_S θ

theorem deformedMidsurface_def (R_S u_S : ℝ² → ℝ³) (θ : ℝ²) :
    deformedMidsurface R_S u_S θ = R_S θ + u_S θ := rfl

@[simp, grind =]
theorem deformedMidsurface_apply (R_S u_S : ℝ² → ℝ³) (θ : ℝ²) :
    deformedMidsurface R_S u_S θ = R_S θ + u_S θ := rfl

/-- At differentiable points of `R_S` and `u_S`, `g_α = G_α + u_{S,α}`. -/
theorem paramTangent_deformedMidsurface {R_S u_S : ℝ² → ℝ³} {θ : ℝ²}
    (hR : DifferentiableAt ℝ R_S θ) (hu : DifferentiableAt ℝ u_S θ) (α : Fin 2) :
    paramTangent (deformedMidsurface R_S u_S) θ α =
      paramTangent R_S θ α + paramTangent u_S θ α := by
  have hfun : deformedMidsurface R_S u_S = fun q ↦ R_S q + u_S q := rfl
  simp only [paramTangent_def, hfun]
  rw [(hR.hasFDerivAt.fun_add hu.hasFDerivAt).fderiv, add_apply]

/-- Contravariant tangent basis vector `g^α(θ) = ∑_β g^{αβ}(θ) g_β(θ)` of a surface
parametrization `r_S : ℝ² → ℝ³` at `θ`. -/
def shellContravariantBasis (r_S : ℝ² → ℝ³) (θ : ℝ²) (α : Fin 2) : ℝ³ :=
  ∑ β : Fin 2, invFirstFundForm r_S θ α β • paramTangent r_S θ β

theorem shellContravariantBasis_def (r_S : ℝ² → ℝ³) (θ : ℝ²) (α : Fin 2) :
    shellContravariantBasis r_S θ α =
      ∑ β : Fin 2, invFirstFundForm r_S θ α β • paramTangent r_S θ β := rfl

@[grind =]
theorem shellContravariantBasis_apply (r_S : ℝ² → ℝ³) (θ : ℝ²) (α : Fin 2) :
    shellContravariantBasis r_S θ α =
      ∑ β : Fin 2, invFirstFundForm r_S θ α β • paramTangent r_S θ β := rfl

/-- Covariant–contravariant basis duality `⟪g_α, g^β⟫ = δ_α^β` at a regular point. -/
theorem inner_paramTangent_shellContravariantBasis {r_S : ℝ² → ℝ³} {θ : ℝ²}
    (hnc : normalCross r_S θ ≠ 0) (α β : Fin 2) :
    inner ℝ (paramTangent r_S θ α) (shellContravariantBasis r_S θ β) =
      if α = β then 1 else 0 := by
  rw [shellContravariantBasis_def, inner_sum]
  have hterm : ∀ γ : Fin 2,
      inner ℝ (paramTangent r_S θ α) (invFirstFundForm r_S θ β γ • paramTangent r_S θ γ) =
        firstFundForm r_S θ α γ * invFirstFundForm r_S θ γ β := by
    intro γ
    rw [real_inner_smul_right, mul_comm]
    have hsym : invFirstFundForm r_S θ β γ = invFirstFundForm r_S θ γ β := by
      simpa using congrFun (congrFun (invFirstFundForm_isSymm r_S θ).eq γ) β
    rw [hsym, firstFundForm_apply]
  simp_rw [hterm]
  have hmul := congrFun (congrFun (firstFundForm_mul_invFirstFundForm hnc) α) β
  simpa [Matrix.mul_apply, Matrix.one_apply] using hmul

/-- Contravariant–covariant duality `⟪g^α, g_β⟫ = δ_α^β` at a regular point. -/
theorem inner_shellContravariantBasis_paramTangent {r_S : ℝ² → ℝ³} {θ : ℝ²}
    (hnc : normalCross r_S θ ≠ 0) (α β : Fin 2) :
    inner ℝ (shellContravariantBasis r_S θ α) (paramTangent r_S θ β) =
      if α = β then 1 else 0 := by
  rw [real_inner_comm, inner_paramTangent_shellContravariantBasis hnc β α]
  simp [eq_comm]

/-- Contravariant metric identity `⟪g^α, g^β⟫ = g^{αβ}` at a regular point. -/
theorem inner_shellContravariantBasis {r_S : ℝ² → ℝ³} {θ : ℝ²}
    (hnc : normalCross r_S θ ≠ 0) (α β : Fin 2) :
    inner ℝ (shellContravariantBasis r_S θ α) (shellContravariantBasis r_S θ β) =
      invFirstFundForm r_S θ α β := by
  rw [shellContravariantBasis_def, sum_inner]
  have hterm : ∀ γ : Fin 2,
      inner ℝ (invFirstFundForm r_S θ α γ • paramTangent r_S θ γ)
          (shellContravariantBasis r_S θ β) =
        invFirstFundForm r_S θ α γ * (if γ = β then 1 else 0) := by
    intro γ
    rw [real_inner_smul_left, inner_paramTangent_shellContravariantBasis hnc γ β]
  simp_rw [hterm]
  simp

/-- Orthogonality `⟪g^α, n⟫ = 0` between contravariant tangent vectors and the unit normal. -/
@[simp]
theorem inner_shellContravariantBasis_unitNormal (r_S : ℝ² → ℝ³) (θ : ℝ²) (α : Fin 2) :
    inner ℝ (shellContravariantBasis r_S θ α) (unitNormal r_S θ) = 0 := by
  rw [shellContravariantBasis_def, sum_inner]
  simp [real_inner_smul_left]

/-- Orthogonality `⟪n, g^α⟫ = 0` between the unit normal and contravariant tangent vectors. -/
@[simp]
theorem inner_unitNormal_shellContravariantBasis (r_S : ℝ² → ℝ³) (θ : ℝ²) (α : Fin 2) :
    inner ℝ (unitNormal r_S θ) (shellContravariantBasis r_S θ α) = 0 := by
  rw [real_inner_comm, inner_shellContravariantBasis_unitNormal]

/-- Expressing a covariant tangent vector as `g_α = ∑_β g_{αβ} g^β` at a regular point. -/
theorem paramTangent_eq_sum_firstFundForm_smul_contravariant {r_S : ℝ² → ℝ³} {θ : ℝ²}
    (hnc : normalCross r_S θ ≠ 0) (α : Fin 2) :
    paramTangent r_S θ α =
      ∑ β : Fin 2, firstFundForm r_S θ α β • shellContravariantBasis r_S θ β := by
  simp_rw [shellContravariantBasis_def, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hterm : ∀ γ : Fin 2,
      (∑ β : Fin 2, (firstFundForm r_S θ α β * invFirstFundForm r_S θ β γ) •
        paramTangent r_S θ γ) =
      (if α = γ then (1 : ℝ) else 0) • paramTangent r_S θ γ := by
    intro γ
    rw [← Finset.sum_smul]
    have hmul := congrFun (congrFun (firstFundForm_mul_invFirstFundForm hnc) α) γ
    simpa [Matrix.mul_apply, Matrix.one_apply] using
      congrArg (· • paramTangent r_S θ γ) hmul
  simp_rw [hterm]
  simp

private lemma linearIndependent_paramTangent_unitNormal {r_S : ℝ² → ℝ³} {θ : ℝ²}
    (hnc : normalCross r_S θ ≠ 0) :
    LinearIndependent ℝ ![paramTangent r_S θ 0, paramTangent r_S θ 1, unitNormal r_S θ] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hc_eq :
      c 0 • paramTangent r_S θ 0 + c 1 • paramTangent r_S θ 1 + c 2 • unitNormal r_S θ = 0 := by
    simpa [Fin.sum_univ_three] using hc
  have hc2 : c 2 = 0 := by
    have hcn := congrArg (inner ℝ (unitNormal r_S θ)) hc_eq
    rw [inner_zero_right, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, inner_unitNormal_paramTangent,
      inner_unitNormal_paramTangent, inner_self_unitNormal_of_ne_zero hnc] at hcn
    linarith
  have hc_tang : c 0 • paramTangent r_S θ 0 + c 1 • paramTangent r_S θ 1 = 0 := by
    simpa [hc2] using hc_eq
  have hc01 := Fintype.linearIndependent_iff.mp
    ((normalCross_ne_zero_iff_linearIndependent r_S θ).mp hnc) ![c 0, c 1]
    (by simpa [Fin.sum_univ_two] using hc_tang)
  intro i
  fin_cases i <;> [exact hc01 0; exact hc01 1; exact hc2]

/-- **3D Identity Tensor Split (covariant-left form).** At a regular point, every vector
`v : ℝ³` satisfies `v = (∑ α, ⟪g^α, v⟫ • g_α) + ⟪n, v⟫ • n`. -/
theorem eq_sum_paramTangent_inner_shellContravariantBasis_add_unitNormal
    {r_S : ℝ² → ℝ³} {θ : ℝ²} (hnc : normalCross r_S θ ≠ 0) (v : ℝ³) :
    v = (∑ α : Fin 2, inner ℝ (shellContravariantBasis r_S θ α) v • paramTangent r_S θ α) +
      inner ℝ (unitNormal r_S θ) v • unitNormal r_S θ := by
  have hli := linearIndependent_paramTangent_unitNormal hnc
  have hspan :
      Submodule.span ℝ
        (Set.range ![paramTangent r_S θ 0, paramTangent r_S θ 1, unitNormal r_S θ]) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by simp)
  have htest : ∀ w : ℝ³, inner ℝ w v = inner ℝ w
      ((∑ α : Fin 2, inner ℝ (shellContravariantBasis r_S θ α) v • paramTangent r_S θ α) +
        inner ℝ (unitNormal r_S θ) v • unitNormal r_S θ) := by
    intro w
    have hw : w ∈ Submodule.span ℝ
        (Set.range ![paramTangent r_S θ 0, paramTangent r_S θ 1, unitNormal r_S θ]) := by
      rw [hspan]; trivial
    induction hw using Submodule.span_induction with
    | mem _ hmem =>
        rcases hmem with ⟨i, rfl⟩
        have htang (j : Fin 2) : inner ℝ (paramTangent r_S θ j) v = inner ℝ (paramTangent r_S θ j)
            ((∑ α : Fin 2, inner ℝ (shellContravariantBasis r_S θ α) v • paramTangent r_S θ α) +
              inner ℝ (unitNormal r_S θ) v • unitNormal r_S θ) := by
          rw [inner_add_right, inner_sum, real_inner_smul_right, inner_paramTangent_unitNormal,
            mul_zero, add_zero]
          have hterm : ∀ α : Fin 2,
              inner ℝ (paramTangent r_S θ j)
                (inner ℝ (shellContravariantBasis r_S θ α) v • paramTangent r_S θ α) =
                inner ℝ (firstFundForm r_S θ j α • shellContravariantBasis r_S θ α) v := fun α ↦ by
            rw [real_inner_smul_right, real_inner_smul_left, firstFundForm_apply, mul_comm]
          simp_rw [hterm]
          rw [← sum_inner, ← paramTangent_eq_sum_firstFundForm_smul_contravariant hnc j]
        fin_cases i
        · exact htang 0
        · exact htang 1
        · dsimp
          rw [inner_add_right, inner_sum, real_inner_smul_right,
            inner_self_unitNormal_of_ne_zero hnc, mul_one]
          have hzero : ∀ α : Fin 2,
              inner ℝ (unitNormal r_S θ)
                (inner ℝ (shellContravariantBasis r_S θ α) v • paramTangent r_S θ α) = 0 := by
            intro α
            rw [real_inner_smul_right, inner_unitNormal_paramTangent, mul_zero]
          rw [Finset.sum_eq_zero (fun α _ ↦ hzero α), zero_add]
    | zero => simp
    | add _ _ _ _ hx hy => simp [inner_add_left, hx, hy]
    | smul _ _ _ hx => simp [real_inner_smul_left, hx]
  exact ext_inner_left ℝ htest

/-- **3D Identity Tensor Split (contravariant-left form).** At a regular point, every vector
`v : ℝ³` satisfies `v = (∑ α, ⟪g_α, v⟫ • g^α) + ⟪n, v⟫ • n`. -/
theorem eq_sum_shellContravariantBasis_inner_paramTangent_add_unitNormal
    {r_S : ℝ² → ℝ³} {θ : ℝ²} (hnc : normalCross r_S θ ≠ 0) (v : ℝ³) :
    v = (∑ α : Fin 2, inner ℝ (paramTangent r_S θ α) v • shellContravariantBasis r_S θ α) +
      inner ℝ (unitNormal r_S θ) v • unitNormal r_S θ := by
  refine (eq_sum_paramTangent_inner_shellContravariantBasis_add_unitNormal hnc v).trans ?_
  congr 1
  simp_rw [shellContravariantBasis_def, sum_inner, real_inner_smul_left, Finset.sum_smul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  rw [(invFirstFundForm_isSymm r_S θ).apply α β, mul_comm]

/-- As an operator identity on `ℝ³`, `I = ∑ α, g_α ⊗ g^α + n ⊗ n`. -/
theorem id_eq_sum_rankOne_paramTangent_contravariant_add_unitNormal
    {r_S : ℝ² → ℝ³} {θ : ℝ²} (hnc : normalCross r_S θ ≠ 0) :
    ContinuousLinearMap.id ℝ ℝ³ =
      (∑ α : Fin 2, InnerProductSpace.rankOne ℝ (paramTangent r_S θ α)
        (shellContravariantBasis r_S θ α)) +
        InnerProductSpace.rankOne ℝ (unitNormal r_S θ) (unitNormal r_S θ) := by
  ext1 v
  simpa [add_apply, sum_apply, InnerProductSpace.rankOne_apply] using
    eq_sum_paramTangent_inner_shellContravariantBasis_add_unitNormal hnc v

end MidsurfaceKinematics

/-! ### Weingarten identities, deformation gradient, and pullback of curvature -/

section CurvatureAndPullback

private def crossProdCLM : ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ³ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ toLp 2 (ofLp u ⨯₃ ofLp v)
          map_add' := fun v w ↦ by ext k; fin_cases k <;> simp [cross_apply] <;> ring
          map_smul' := fun c v ↦ by ext k; fin_cases k <;> simp [cross_apply] }
      map_add' := fun u₁ u₂ ↦ by ext v k; fin_cases k <;> simp [cross_apply]
      map_smul' := fun c u ↦ by ext v k; fin_cases k <;> simp [cross_apply] }
    1
    fun u v ↦ by
      have hsq : ‖toLp 2 (ofLp u ⨯₃ ofLp v)‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
          star_trivial, cross_dot_cross]
        have hu0 : ofLp u ⬝ᵥ ofLp u = ‖u‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        have hv0 : ofLp v ⬝ᵥ ofLp v = ‖v‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        rw [hu0, hv0, dotProduct_comm (ofLp v) (ofLp u)]
        nlinarith [sq_nonneg (ofLp u ⬝ᵥ ofLp v)]
      have hle : ‖toLp 2 (ofLp u ⨯₃ ofLp v)‖ ≤ ‖u‖ * ‖v‖ :=
        le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg u) (norm_nonneg v))
      simpa using hle

private lemma crossProdCLM_apply (u v : ℝ³) : crossProdCLM u v = toLp 2 (ofLp u ⨯₃ ofLp v) := rfl

private lemma differentiableAt_unitNormal {r_S : ℝ² → ℝ³} {θ : ℝ²}
    (hr : ContDiffAt ℝ 2 r_S θ) (hnc : normalCross r_S θ ≠ 0) :
    DifferentiableAt ℝ (unitNormal r_S) θ := by
  have hpt : ∀ i : Fin 2, DifferentiableAt ℝ (fun q ↦ paramTangent r_S q i) θ := fun i ↦
    (hr.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single i 1)).differentiableAt
  have hcross : DifferentiableAt ℝ (normalCross r_S) θ := by
    have hfun : normalCross r_S = fun q ↦ crossProdCLM (paramTangent r_S q 0)
        (paramTangent r_S q 1) := by
      funext q; rw [crossProdCLM_apply, normalCross_def]
    rw [hfun]
    exact (crossProdCLM.hasFDerivAt_of_bilinear (hpt 0).hasFDerivAt
      (hpt 1).hasFDerivAt).differentiableAt
  have hnorm : DifferentiableAt ℝ (fun q ↦ ‖normalCross r_S q‖) θ :=
    hcross.norm ℝ hnc
  have hinv : DifferentiableAt ℝ (fun q ↦ ‖normalCross r_S q‖⁻¹) θ :=
    hnorm.inv (norm_ne_zero_iff.mpr hnc)
  have hfun : unitNormal r_S = fun q ↦ ‖normalCross r_S q‖⁻¹ • normalCross r_S q := by
    funext q; rw [unitNormal_def]
  rw [hfun]
  exact hinv.smul hcross

/-- **Weingarten normal-derivative identity.** At a `C²` regular point, `b_{αβ} = -⟪g_α, n_{,β}⟫`.
-/
theorem secondFundFormMat_eq_neg_inner_paramTangent_fderiv_unitNormal
    {r_S : ℝ² → ℝ³} {θ : ℝ²} (hr : ContDiffAt ℝ 2 r_S θ) (hnc : normalCross r_S θ ≠ 0)
    (α β : Fin 2) :
    secondFundFormMat r_S θ α β =
      -inner ℝ (paramTangent r_S θ α)
        (fderiv ℝ (unitNormal r_S) θ (EuclideanSpace.single β 1)) := by
  let e : ℝ² := EuclideanSpace.single β 1
  let γ : ℝ → ℝ² := fun t ↦ θ + t • e
  have hγ0 : γ 0 = θ := by simp [γ]
  have hγ : HasDerivAt γ e 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add θ
  have hg := hasDerivAt_paramTangent_comp hγ0 hγ hr α
  have hTe : ∑ l : Fin 2, e l • paramSecondDeriv r_S θ l α = paramSecondDeriv r_S θ β α := by
    simp [e, PiLp.single_apply]
  rw [hTe] at hg
  have hn : HasDerivAt (fun t ↦ unitNormal r_S (γ t)) (fderiv ℝ (unitNormal r_S) θ e) 0 :=
    (differentiableAt_unitNormal hr hnc).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ hγ0.symm
  have hzero : (fun t ↦ inner ℝ (paramTangent r_S (γ t) α) (unitNormal r_S (γ t))) =
      fun _ ↦ (0 : ℝ) := funext fun t ↦ inner_paramTangent_unitNormal r_S (γ t) α
  have hd0 := (hg.inner ℝ hn).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ congrFun hzero t))
  rw [hγ0] at hd0
  rw [secondFundFormMat_apply, paramSecondDeriv_comm hr α β]; linarith

/-- **Weingarten normal derivative expansion.** At a `C²` regular point,
`n_{,β} = -∑ α, b_{αβ} g^α`. -/
theorem fderiv_unitNormal_eq_neg_sum_secondFundFormMat_smul_contravariant
    {r_S : ℝ² → ℝ³} {θ : ℝ²} (hr : ContDiffAt ℝ 2 r_S θ) (hnc : normalCross r_S θ ≠ 0)
    (β : Fin 2) :
    fderiv ℝ (unitNormal r_S) θ (EuclideanSpace.single β 1) =
      -∑ α : Fin 2, secondFundFormMat r_S θ α β • shellContravariantBasis r_S θ α := by
  let e : ℝ² := EuclideanSpace.single β 1
  let γ : ℝ → ℝ² := fun t ↦ θ + t • e
  have hγ0 : γ 0 = θ := by simp [γ]
  have hγ : HasDerivAt γ e 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add θ
  have hn : HasDerivAt (fun t ↦ unitNormal r_S (γ t)) (fderiv ℝ (unitNormal r_S) θ e) 0 :=
    (differentiableAt_unitNormal hr hnc).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ hγ0.symm
  have hnn := inner_unitNormal_deriv_eq_zero hγ0 hγ hr hnc hn
  have hsplit := eq_sum_shellContravariantBasis_inner_paramTangent_add_unitNormal hnc
    (fderiv ℝ (unitNormal r_S) θ e)
  rw [hnn, zero_smul, add_zero] at hsplit
  rw [hsplit, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hweing := secondFundFormMat_eq_neg_inner_paramTangent_fderiv_unitNormal hr hnc α β
  have hneg : inner ℝ (paramTangent r_S θ α) (fderiv ℝ (unitNormal r_S) θ e) =
      -secondFundFormMat r_S θ α β := by
    change inner ℝ (paramTangent r_S θ α)
        (fderiv ℝ (unitNormal r_S) θ (EuclideanSpace.single β 1)) = _
    linarith [hweing]
  rw [hneg, neg_smul]

/-- **Weingarten normal derivative expansion in covariant basis.** At a `C²` regular point,
`n_{,β} = -∑ γ, b_β^γ g_γ` where `b_β^γ = ∑ α, b_{αβ} g^{αγ}`. -/
theorem fderiv_unitNormal_eq_neg_sum_weingarten_smul_paramTangent
    {r_S : ℝ² → ℝ³} {θ : ℝ²} (hr : ContDiffAt ℝ 2 r_S θ) (hnc : normalCross r_S θ ≠ 0)
    (β : Fin 2) :
    fderiv ℝ (unitNormal r_S) θ (EuclideanSpace.single β 1) =
      -∑ γ : Fin 2, (∑ α : Fin 2, secondFundFormMat r_S θ α β * invFirstFundForm r_S θ α γ) •
        paramTangent r_S θ γ := by
  rw [fderiv_unitNormal_eq_neg_sum_secondFundFormMat_smul_contravariant hr hnc β]
  congr 1; simp_rw [shellContravariantBasis_def, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_smul.symm

/-- Surface deformation gradient `F(θ) = ∑_α g_α(θ) ⊗ G^α(θ)` as a continuous linear map
`ℝ³ →L[ℝ] ℝ³`. -/
def shellDeformGrad (R_S r_S : ℝ² → ℝ³) (θ : ℝ²) : ℝ³ →L[ℝ] ℝ³ :=
  ∑ α : Fin 2,
    InnerProductSpace.rankOne ℝ (paramTangent r_S θ α) (shellContravariantBasis R_S θ α)

theorem shellDeformGrad_def (R_S r_S : ℝ² → ℝ³) (θ : ℝ²) :
    shellDeformGrad R_S r_S θ =
      ∑ α : Fin 2,
        InnerProductSpace.rankOne ℝ (paramTangent r_S θ α) (shellContravariantBasis R_S θ α) := rfl

@[simp, grind =]
theorem shellDeformGrad_apply (R_S r_S : ℝ² → ℝ³) (θ : ℝ²) (v : ℝ³) :
    shellDeformGrad R_S r_S θ v =
      ∑ α : Fin 2, inner ℝ (shellContravariantBasis R_S θ α) v • paramTangent r_S θ α := by
  simp [shellDeformGrad_def, InnerProductSpace.rankOne_apply]

/-- `F G_β = g_β` at a regular reference point. -/
theorem shellDeformGrad_apply_paramTangent {R_S r_S : ℝ² → ℝ³} {θ : ℝ²}
    (hR : normalCross R_S θ ≠ 0) (β : Fin 2) :
    shellDeformGrad R_S r_S θ (paramTangent R_S θ β) = paramTangent r_S θ β := by
  simp [shellDeformGrad_apply, inner_shellContravariantBasis_paramTangent hR]

/-- `F N = 0` (the surface deformation gradient annihilates the reference normal). -/
@[grind =]
theorem shellDeformGrad_apply_unitNormal (R_S r_S : ℝ² → ℝ³) (θ : ℝ²) :
    shellDeformGrad R_S r_S θ (unitNormal R_S θ) = 0 := by
  simp [shellDeformGrad_apply]

/-- Spatial curvature tensor `b = ∑_{α,β} b_{αβ} g^α ⊗ g^β` as a continuous linear map
`ℝ³ →L[ℝ] ℝ³`. -/
def shellCurvatureTensor (r_S : ℝ² → ℝ³) (θ : ℝ²) : ℝ³ →L[ℝ] ℝ³ :=
  ∑ α : Fin 2, ∑ β : Fin 2,
    secondFundFormMat r_S θ α β •
      InnerProductSpace.rankOne ℝ (shellContravariantBasis r_S θ α)
        (shellContravariantBasis r_S θ β)

theorem shellCurvatureTensor_def (r_S : ℝ² → ℝ³) (θ : ℝ²) :
    shellCurvatureTensor r_S θ =
      ∑ α : Fin 2, ∑ β : Fin 2,
        secondFundFormMat r_S θ α β •
          InnerProductSpace.rankOne ℝ (shellContravariantBasis r_S θ α)
            (shellContravariantBasis r_S θ β) := rfl

@[simp, grind =]
theorem shellCurvatureTensor_apply (r_S : ℝ² → ℝ³) (θ : ℝ²) (v : ℝ³) :
    shellCurvatureTensor r_S θ v =
      ∑ α : Fin 2, ∑ β : Fin 2,
        secondFundFormMat r_S θ α β •
          (inner ℝ (shellContravariantBasis r_S θ β) v • shellContravariantBasis r_S θ α) := by
  rw [shellCurvatureTensor_def, sum_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [sum_apply]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [smul_apply, InnerProductSpace.rankOne_apply]

/-- Pullback of the spatial curvature tensor to the reference basis:
`F^T b F = ∑_{α,β} b_{αβ} G^α ⊗ G^β` at a regular current point (`normalCross r_S θ ≠ 0`). -/
theorem shellDeformGrad_adjoint_comp_shellCurvatureTensor_comp {R_S r_S : ℝ² → ℝ³} {θ : ℝ²}
    (hr : normalCross r_S θ ≠ 0) :
    ContinuousLinearMap.adjoint (shellDeformGrad R_S r_S θ) ∘L
        shellCurvatureTensor r_S θ ∘L shellDeformGrad R_S r_S θ =
      ∑ α : Fin 2, ∑ β : Fin 2,
        secondFundFormMat r_S θ α β •
          InnerProductSpace.rankOne ℝ (shellContravariantBasis R_S θ α)
            (shellContravariantBasis R_S θ β) := by
  ext1 v
  refine ext_inner_left ℝ fun w ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]
  have hbFv : shellCurvatureTensor r_S θ (shellDeformGrad R_S r_S θ v) =
      ∑ α : Fin 2, ∑ β : Fin 2,
        (secondFundFormMat r_S θ α β * inner ℝ (shellContravariantBasis R_S θ β) v) •
          shellContravariantBasis r_S θ α := by
    rw [shellCurvatureTensor_apply, shellDeformGrad_apply]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    have hsum : (∑ δ : Fin 2, inner ℝ (shellContravariantBasis r_S θ β)
        (inner ℝ (shellContravariantBasis R_S θ δ) v • paramTangent r_S θ δ)) =
        inner ℝ (shellContravariantBasis R_S θ β) v := by
      have hterm : ∀ δ : Fin 2,
          inner ℝ (shellContravariantBasis r_S θ β)
            (inner ℝ (shellContravariantBasis R_S θ δ) v • paramTangent r_S θ δ) =
            inner ℝ (shellContravariantBasis R_S θ δ) v * (if β = δ then 1 else 0) := fun δ ↦ by
        rw [real_inner_smul_right, inner_shellContravariantBasis_paramTangent hr β δ, mul_comm]
      simp_rw [hterm]; simp
    rw [inner_sum, hsum, smul_smul]
  rw [shellDeformGrad_apply, hbFv, sum_inner]
  simp_rw [real_inner_smul_left, inner_sum, real_inner_smul_right,
    inner_paramTangent_shellContravariantBasis hr, sum_apply, smul_apply,
    InnerProductSpace.rankOne_apply, inner_sum, real_inner_smul_right]
  simp only [Fin.sum_univ_two, ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero]
  rw [real_inner_comm w (shellContravariantBasis R_S θ 0),
    real_inner_comm w (shellContravariantBasis R_S θ 1)]
  ring

/-- Green–Lagrange membrane strain matrix `E_{αβ} = (1 / 2) (g_{αβ} - G_{αβ})`. -/
def shellMembraneStrain (R_S r_S : ℝ² → ℝ³) (θ : ℝ²) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • (firstFundForm r_S θ - firstFundForm R_S θ)

theorem shellMembraneStrain_def (R_S r_S : ℝ² → ℝ³) (θ : ℝ²) :
    shellMembraneStrain R_S r_S θ = (1 / 2 : ℝ) • (firstFundForm r_S θ - firstFundForm R_S θ) :=
  rfl

@[simp, grind =]
theorem shellMembraneStrain_apply (R_S r_S : ℝ² → ℝ³) (θ : ℝ²) (α β : Fin 2) :
    shellMembraneStrain R_S r_S θ α β =
      (1 / 2 : ℝ) * (firstFundForm r_S θ α β - firstFundForm R_S θ α β) := rfl

theorem shellMembraneStrain_isSymm (R_S r_S : ℝ² → ℝ³) (θ : ℝ²) :
    (shellMembraneStrain R_S r_S θ).IsSymm := by
  ext α β
  simp only [Matrix.transpose_apply, shellMembraneStrain_apply, firstFundForm_apply,
    real_inner_comm]

/-- Pullback representation `⟪F G_α, F G_β⟫ - ⟪G_α, G_β⟫ = 2 E_{αβ}` at a regular reference point.
-/
theorem two_mul_shellMembraneStrain_eq_inner_deformGrad {R_S r_S : ℝ² → ℝ³} {θ : ℝ²}
    (hR : normalCross R_S θ ≠ 0) (α β : Fin 2) :
    2 * shellMembraneStrain R_S r_S θ α β =
      inner ℝ (shellDeformGrad R_S r_S θ (paramTangent R_S θ α))
          (shellDeformGrad R_S r_S θ (paramTangent R_S θ β)) -
        inner ℝ (paramTangent R_S θ α) (paramTangent R_S θ β) := by
  rw [shellDeformGrad_apply_paramTangent hR α, shellDeformGrad_apply_paramTangent hR β,
    shellMembraneStrain_apply, firstFundForm_apply, firstFundForm_apply]
  ring

/-- Bending (change-of-curvature) strain matrix `K_{αβ} = b_{αβ} - B_{αβ}`. -/
def shellBendingStrain (R_S r_S : ℝ² → ℝ³) (θ : ℝ²) : Matrix (Fin 2) (Fin 2) ℝ :=
  secondFundFormMat r_S θ - secondFundFormMat R_S θ

theorem shellBendingStrain_def (R_S r_S : ℝ² → ℝ³) (θ : ℝ²) :
    shellBendingStrain R_S r_S θ = secondFundFormMat r_S θ - secondFundFormMat R_S θ := rfl

@[simp, grind =]
theorem shellBendingStrain_apply (R_S r_S : ℝ² → ℝ³) (θ : ℝ²) (α β : Fin 2) :
    shellBendingStrain R_S r_S θ α β =
      secondFundFormMat r_S θ α β - secondFundFormMat R_S θ α β := rfl

theorem shellBendingStrain_isSymm {R_S r_S : ℝ² → ℝ³} {θ : ℝ²}
    (hR : ContDiffAt ℝ 2 R_S θ) (hr : ContDiffAt ℝ 2 r_S θ) :
    (shellBendingStrain R_S r_S θ).IsSymm := by
  ext α β
  simp only [Matrix.transpose_apply, shellBendingStrain_apply, secondFundFormMat_apply,
    paramSecondDeriv_comm hR α β, paramSecondDeriv_comm hr α β]

end CurvatureAndPullback

/-! ### Section 3.1.2: Equidistant surface kinematics -/

section EquidistantSurface

/-- Equidistant surface position `\bar{r}_S(θ, ζ) = r_S(θ) + ζ n(θ)`. -/
def shellEquidistantPos (r_S : ℝ² → ℝ³) (ζ : ℝ) (θ : ℝ²) : ℝ³ :=
  r_S θ + ζ • unitNormal r_S θ

theorem shellEquidistantPos_def (r_S : ℝ² → ℝ³) (ζ : ℝ) (θ : ℝ²) :
    shellEquidistantPos r_S ζ θ = r_S θ + ζ • unitNormal r_S θ := rfl

@[simp, grind =]
theorem shellEquidistantPos_apply (r_S : ℝ² → ℝ³) (ζ : ℝ) (θ : ℝ²) :
    shellEquidistantPos r_S ζ θ = r_S θ + ζ • unitNormal r_S θ := rfl

/-- Equidistant covariant tangent vector `\bar{g}_α = g_α + ζ n_{,α}` at a `C²` regular point.
-/
theorem paramTangent_shellEquidistantPos {r_S : ℝ² → ℝ³} {θ : ℝ²}
    (hr : ContDiffAt ℝ 2 r_S θ) (hnc : normalCross r_S θ ≠ 0) (ζ : ℝ) (α : Fin 2) :
    paramTangent (shellEquidistantPos r_S ζ) θ α =
      paramTangent r_S θ α + ζ • fderiv ℝ (unitNormal r_S) θ (EuclideanSpace.single α 1) := by
  have hr1 : DifferentiableAt ℝ r_S θ := hr.differentiableAt (by norm_num)
  have hn1 : DifferentiableAt ℝ (unitNormal r_S) θ := differentiableAt_unitNormal hr hnc
  change (fderiv ℝ (r_S + ζ • unitNormal r_S) θ) (EuclideanSpace.single α 1) = _
  rw [(hr1.hasFDerivAt.add (hn1.hasFDerivAt.const_smul ζ)).fderiv, add_apply, smul_apply]
  rfl

/-- Weingarten expansion of the equidistant covariant tangent vector:
`\bar{g}_α = g_α - ζ ∑_γ (∑_δ b_{δα} g^{δγ}) g_γ`. -/
theorem paramTangent_shellEquidistantPos_eq_weingarten {r_S : ℝ² → ℝ³} {θ : ℝ²}
    (hr : ContDiffAt ℝ 2 r_S θ) (hnc : normalCross r_S θ ≠ 0) (ζ : ℝ) (α : Fin 2) :
    paramTangent (shellEquidistantPos r_S ζ) θ α =
      paramTangent r_S θ α -
        ζ • ∑ γ : Fin 2,
          (∑ δ : Fin 2, secondFundFormMat r_S θ δ α * invFirstFundForm r_S θ δ γ) •
            paramTangent r_S θ γ := by
  rw [paramTangent_shellEquidistantPos hr hnc ζ α,
    fderiv_unitNormal_eq_neg_sum_weingarten_smul_paramTangent hr hnc α, smul_neg, sub_eq_add_neg]

/-- Exact metric tensor of the equidistant surface:
`\bar{g}_{αβ} = g_{αβ} - 2 ζ b_{αβ} + ζ² ⟪n_{,α}, n_{,β}⟫`. -/
theorem firstFundForm_shellEquidistantPos {r_S : ℝ² → ℝ³} {θ : ℝ²}
    (hr : ContDiffAt ℝ 2 r_S θ) (hnc : normalCross r_S θ ≠ 0) (ζ : ℝ) (α β : Fin 2) :
    firstFundForm (shellEquidistantPos r_S ζ) θ α β =
      firstFundForm r_S θ α β - 2 * ζ * secondFundFormMat r_S θ α β +
        ζ ^ 2 * inner ℝ (fderiv ℝ (unitNormal r_S) θ (EuclideanSpace.single α 1))
          (fderiv ℝ (unitNormal r_S) θ (EuclideanSpace.single β 1)) := by
  rw [firstFundForm_apply, paramTangent_shellEquidistantPos hr hnc ζ α,
    paramTangent_shellEquidistantPos hr hnc ζ β, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
  have hb1 := secondFundFormMat_eq_neg_inner_paramTangent_fderiv_unitNormal hr hnc α β
  have hb2 := secondFundFormMat_eq_neg_inner_paramTangent_fderiv_unitNormal hr hnc β α
  have hsym : secondFundFormMat r_S θ β α = secondFundFormMat r_S θ α β :=
    (secondFundFormMat_isSymm hr).apply α β
  have h1 : inner ℝ (paramTangent r_S θ α)
      (fderiv ℝ (unitNormal r_S) θ (EuclideanSpace.single β 1)) =
      -secondFundFormMat r_S θ α β := by linarith
  have h2 : inner ℝ (fderiv ℝ (unitNormal r_S) θ (EuclideanSpace.single α 1))
      (paramTangent r_S θ β) = -secondFundFormMat r_S θ α β := by
    rw [real_inner_comm]; linarith
  rw [h1, h2, ← firstFundForm_apply]
  ring

/-- Thin-shell linearized equidistant metric `\bar{g}^{\mathrm{lin}}_{αβ} = g_{αβ} - 2 ζ b_{αβ}`,
obtained by neglecting the `O(ζ²)` term in `firstFundForm (shellEquidistantPos r_S ζ)`. -/
def shellLinearizedEquidistantMetric (r_S : ℝ² → ℝ³) (ζ : ℝ) (θ : ℝ²) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  firstFundForm r_S θ - (2 * ζ) • secondFundFormMat r_S θ

theorem shellLinearizedEquidistantMetric_def (r_S : ℝ² → ℝ³) (ζ : ℝ) (θ : ℝ²) :
    shellLinearizedEquidistantMetric r_S ζ θ =
      firstFundForm r_S θ - (2 * ζ) • secondFundFormMat r_S θ := rfl

@[simp, grind =]
theorem shellLinearizedEquidistantMetric_apply (r_S : ℝ² → ℝ³) (ζ : ℝ) (θ : ℝ²)
    (α β : Fin 2) :
    shellLinearizedEquidistantMetric r_S ζ θ α β =
      firstFundForm r_S θ α β - 2 * ζ * secondFundFormMat r_S θ α β := by
  simp [shellLinearizedEquidistantMetric_def, mul_assoc]

/-- **Repaired equidistant Green–Lagrange strain identity.** Substituting the linearized
equidistant metric yields `\bar{E}_{αβ} = (1 / 2)(\bar{g}_{αβ} - \bar{G}_{αβ}) = E_{αβ} - ζ K_{αβ}`
(without the spurious `1 / 2` factor on `E_{αβ}`). -/
theorem equidistantStrain_linearized_eq (R_S r_S : ℝ² → ℝ³) (ζ : ℝ) (θ : ℝ²) :
    (1 / 2 : ℝ) •
        (shellLinearizedEquidistantMetric r_S ζ θ -
          shellLinearizedEquidistantMetric R_S ζ θ) =
      shellMembraneStrain R_S r_S θ - ζ • shellBendingStrain R_S r_S θ := by
  ext α β
  simp only [Matrix.smul_apply, Matrix.sub_apply, shellLinearizedEquidistantMetric_apply,
    shellMembraneStrain_apply, shellBendingStrain_apply, smul_eq_mul]
  ring

private lemma stretchedFlat_tang_and_snd (s : ℝ) (p : ℝ²) :
    let σ : ℝ² → ℝ³ := fun q ↦ toLp 2 ![s * q 0, q 1, 0]
    ContDiff ℝ (⊤ : ℕ∞) σ ∧
      paramTangent σ p 0 = s • EuclideanSpace.single 0 1 ∧
      paramTangent σ p 1 = EuclideanSpace.single 1 1 ∧
      paramSecondDeriv σ p 0 0 = 0 := by
  intro σ
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  have hfun : σ = fun q ↦ (s * P0 q) • e0 + P1 q • e1 := by
    funext q; ext k; fin_cases k <;> simp [σ, P0, P1, e0, e1]
  have hfd : ∀ q : ℝ², fderiv ℝ σ q = (s • P0).smulRight e0 + P1.smulRight e1 := fun q ↦ by
    rw [hfun, (((P0.hasFDerivAt.const_mul s).smul_const e0).fun_add
      (P1.hasFDerivAt.smul_const e1)).fderiv]
  have ht0 : ∀ q : ℝ², paramTangent σ q 0 = s • e0 := fun q ↦ by
    rw [paramTangent_def, hfd q]; ext k; fin_cases k <;> simp [P0, P1, e0, e1]
  refine ⟨?_, ht0 p, ?_, ?_⟩
  · rw [hfun]
    exact ((contDiff_const.mul P0.contDiff).smul contDiff_const).add
      (P1.contDiff.smul contDiff_const)
  · rw [paramTangent_def, hfd p]; ext k; fin_cases k <;> simp [P0, P1, e0, e1]
  · rw [paramSecondDeriv_def, funext ht0, (hasFDerivAt_const (s • e0) p).fderiv]; simp

/-- **Global smoothness and regularity of the stretched flat shell witness.**
Both `R_S(u₀, u₁) = (u₀, u₁, 0)` and `r_S(u₀, u₁) = ((1 + ε) u₀, u₁, 0)` with `0 < ε` are
`C^∞` surface parametrizations `ℝ² → ℝ³` with nonvanishing normal cross product everywhere. -/
theorem erratum_equidistantStrain_witness_regular {ε : ℝ} (hε : 0 < ε) :
    let R_S : ℝ² → ℝ³ := flatPlaneParam
    let r_S : ℝ² → ℝ³ := fun p ↦ toLp 2 ![(1 + ε) * p 0, p 1, 0]
    ContDiff ℝ (⊤ : ℕ∞) R_S ∧ ContDiff ℝ (⊤ : ℕ∞) r_S ∧
      (∀ p : ℝ², normalCross R_S p ≠ 0) ∧ (∀ p : ℝ², normalCross r_S p ≠ 0) := by
  intro R_S r_S
  have hR_eq : R_S = fun p : ℝ² ↦ toLp 2 ![(1 : ℝ) * p 0, p 1, 0] := by
    funext p; ext k; fin_cases k <;> simp [R_S, flatPlaneParam_def]
  refine ⟨hR_eq ▸ (stretchedFlat_tang_and_snd 1 0).1, (stretchedFlat_tang_and_snd (1 + ε) 0).1,
    fun p ↦ (areaElement_ne_zero_iff R_S p).mp (by simp [R_S, areaElement_flatPlaneParam]),
    fun p hzero ↦ ?_⟩
  obtain ⟨_, hr0, hr1, _⟩ := stretchedFlat_tang_and_snd (1 + ε) p
  have hz2 := congrArg (fun v : ℝ³ ↦ v 2) hzero
  simp [r_S, normalCross_def, hr0, hr1, EuclideanSpace.single, cross_apply] at hz2
  linarith

/-- **Erratum counterexample on a genuine `C^∞` regular stretched flat shell.**
For `R_S(u₀, u₁) = (u₀, u₁, 0)` and uniformly stretched `r_S(u₀, u₁) = ((1 + ε) u₀, u₁, 0)`
with `ε > 0`, the true linearized equidistant strain is `E_{00} = (ε² + 2 ε) / 2 > 0` while the
printed formula `(1 / 2) E_{00} - ζ K_{00}` equals `(1 / 2) E_{00} ≠ E_{00}`, and thickness
integration yields `h C^{00νγ} ((1 / 2) E_{νγ}) ≠ N^{00}` whenever `h > 0`. -/
theorem erratum_equidistantStrain_printed_factor_ne {ε ζ : ℝ} (hε : 0 < ε) :
    let R_S : ℝ² → ℝ³ := flatPlaneParam
    let r_S : ℝ² → ℝ³ := fun p ↦ toLp 2 ![(1 + ε) * p 0, p 1, 0]
    (1 / 2 : ℝ) *
        (shellLinearizedEquidistantMetric r_S ζ 0 0 0 -
          shellLinearizedEquidistantMetric R_S ζ 0 0 0) ≠
      (1 / 2 : ℝ) * shellMembraneStrain R_S r_S 0 0 0 -
        ζ * shellBendingStrain R_S r_S 0 0 0 := by
  intro R_S r_S
  have hR_eq : R_S = fun p : ℝ² ↦ toLp 2 ![(1 : ℝ) * p 0, p 1, 0] := by
    funext p; ext k; fin_cases k <;> simp [R_S, flatPlaneParam_def]
  obtain ⟨_, hR0, _, hR_snd⟩ := stretchedFlat_tang_and_snd 1 0
  obtain ⟨_, hr0, _, hr_snd⟩ := stretchedFlat_tang_and_snd (1 + ε) 0
  have hI0 : firstFundForm R_S 0 0 0 = 1 := by
    rw [hR_eq, firstFundForm_apply, hR0, one_smul]; simp [EuclideanSpace.single]
  have hI1 : firstFundForm r_S 0 0 0 = (1 + ε) ^ 2 := by
    rw [firstFundForm_apply, hr0, real_inner_smul_left, real_inner_smul_right]
    simp [EuclideanSpace.single, sq]
  have hII0 : secondFundFormMat R_S 0 0 0 = 0 := by
    rw [hR_eq, secondFundFormMat_apply, hR_snd, inner_zero_left]
  have hII1 : secondFundFormMat r_S 0 0 0 = 0 := by
    rw [secondFundFormMat_apply, hr_snd, inner_zero_left]
  simp only [shellLinearizedEquidistantMetric_apply, shellMembraneStrain_apply,
    shellBendingStrain_apply, hI0, hI1, hII0, hII1]
  intro hEq
  nlinarith

end EquidistantSurface

/-! ### Section 3.1.3: Plane-stress St. Venant–Kirchhoff law, integration, and variations -/

section ConstitutiveAndVariations

/-- Plane-stress St. Venant–Kirchhoff 4th-order constitutive tensor (symmetrized minor form):
`C^{αβγδ} = μ * (G^{αγ} G^{βδ} + G^{αδ} G^{βγ} + (2 ν / (1 - ν)) G^{αβ} G^{γδ})`. -/
def shellConstitutiveTensor (μ ν : ℝ) (G_inv : Matrix (Fin 2) (Fin 2) ℝ)
    (α β γ δ : Fin 2) : ℝ :=
  μ * (G_inv α γ * G_inv β δ + G_inv α δ * G_inv β γ +
    (2 * ν / (1 - ν)) * G_inv α β * G_inv γ δ)

theorem shellConstitutiveTensor_def (μ ν : ℝ) (G_inv : Matrix (Fin 2) (Fin 2) ℝ)
    (α β γ δ : Fin 2) :
    shellConstitutiveTensor μ ν G_inv α β γ δ =
      μ * (G_inv α γ * G_inv β δ + G_inv α δ * G_inv β γ +
        (2 * ν / (1 - ν)) * G_inv α β * G_inv γ δ) := rfl

@[simp, grind =]
theorem shellConstitutiveTensor_apply (μ ν : ℝ) (G_inv : Matrix (Fin 2) (Fin 2) ℝ)
    (α β γ δ : Fin 2) :
    shellConstitutiveTensor μ ν G_inv α β γ δ =
      μ * (G_inv α γ * G_inv β δ + G_inv α δ * G_inv β γ +
        (2 * ν / (1 - ν)) * G_inv α β * G_inv γ δ) := rfl

/-- Minor symmetry in `(α, β)` and `(γ, δ)`. -/
theorem shellConstitutiveTensor_minor_symm_left (μ ν : ℝ) {G_inv : Matrix (Fin 2) (Fin 2) ℝ}
    (hG : G_inv.IsSymm) (α β γ δ : Fin 2) :
    shellConstitutiveTensor μ ν G_inv β α γ δ = shellConstitutiveTensor μ ν G_inv α β γ δ := by
  have h1 : G_inv β α = G_inv α β := hG.apply α β
  simp only [shellConstitutiveTensor_apply, h1]
  ring

theorem shellConstitutiveTensor_minor_symm_right (μ ν : ℝ) {G_inv : Matrix (Fin 2) (Fin 2) ℝ}
    (hG : G_inv.IsSymm) (α β γ δ : Fin 2) :
    shellConstitutiveTensor μ ν G_inv α β δ γ = shellConstitutiveTensor μ ν G_inv α β γ δ := by
  have h1 : G_inv δ γ = G_inv γ δ := hG.apply γ δ
  simp only [shellConstitutiveTensor_apply, h1]
  ring

/-- Major symmetry swapping `(α, β)` and `(γ, δ)`. -/
theorem shellConstitutiveTensor_major_symm (μ ν : ℝ) {G_inv : Matrix (Fin 2) (Fin 2) ℝ}
    (hG : G_inv.IsSymm) (α β γ δ : Fin 2) :
    shellConstitutiveTensor μ ν G_inv γ δ α β = shellConstitutiveTensor μ ν G_inv α β γ δ := by
  have h1 : G_inv γ α = G_inv α γ := hG.apply α γ
  have h2 : G_inv δ β = G_inv β δ := hG.apply β δ
  have h3 : G_inv γ β = G_inv β γ := hG.apply β γ
  have h4 : G_inv δ α = G_inv α δ := hG.apply α δ
  simp only [shellConstitutiveTensor_apply, h1, h2, h3, h4]
  ring

/-- Equivalence on symmetric strain tensors between the symmetrized constitutive form and the
nonsymmetrized expression `2 μ (G^{αγ} G^{βδ} + (ν / (1 - ν)) G^{αβ} G^{γδ}) E_{γδ}`. -/
theorem sum_shellConstitutiveTensor_eq_nonsym_of_isSymm (μ ν : ℝ)
    (G_inv : Matrix (Fin 2) (Fin 2) ℝ) {E : Matrix (Fin 2) (Fin 2) ℝ} (hE : E.IsSymm)
    (α β : Fin 2) :
    ∑ γ : Fin 2, ∑ δ : Fin 2, shellConstitutiveTensor μ ν G_inv α β γ δ * E γ δ =
      ∑ γ : Fin 2, ∑ δ : Fin 2,
        2 * μ * (G_inv α γ * G_inv β δ + (ν / (1 - ν)) * G_inv α β * G_inv γ δ) * E γ δ := by
  have hdiv : 2 * ν / (1 - ν) = 2 * (ν / (1 - ν)) := mul_div_assoc 2 ν (1 - ν)
  obtain ⟨k, hk⟩ : ∃ k : ℝ, ν / (1 - ν) = k := ⟨_, rfl⟩
  have hE10 : E 1 0 = E 0 1 := hE.apply 0 1
  simp only [shellConstitutiveTensor_apply, hdiv, hk, Fin.sum_univ_two, hE10]
  ring

private lemma eq_zero_of_sq_sum_nonpos {x y z : ℝ} (h : x ^ 2 + 2 * y ^ 2 + z ^ 2 ≤ 0) :
    x = 0 ∧ y = 0 ∧ z = 0 :=
  ⟨by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z],
   by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z],
   by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]⟩

/-- **Strict positive definiteness of the plane-stress St. Venant–Kirchhoff strain energy.**
When `G_inv.PosDef`, `0 < μ`, and `-1 < ν < 1`, the quadratic form
`∑_{α,β,γ,δ} C^{αβγδ} E_{αβ} E_{γδ}` is strictly positive for any nonzero symmetric `E`. -/
theorem shellConstitutiveTensor_pos {μ ν : ℝ} {G_inv E : Matrix (Fin 2) (Fin 2) ℝ}
    (hG : G_inv.PosDef) (hμ : 0 < μ) (hν1 : -1 < ν) (hν2 : ν < 1)
    (hE_sym : E.IsSymm) (hE_ne : E ≠ 0) :
    0 < ∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2, ∑ δ : Fin 2,
      shellConstitutiveTensor μ ν G_inv α β γ δ * E α β * E γ δ := by
  have hG_sym : G_inv.IsSymm := Matrix.isHermitian_iff_isSymm.mp hG.isHermitian
  have h1mν : 0 < 1 - ν := sub_pos.mpr hν2
  have h1pν : 0 < 1 + ν := by linarith
  have hG00 : 0 < G_inv 0 0 := by
    have he := hG.dotProduct_mulVec_pos (x := ![1, 0]) (by intro h; simp at h)
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using he
  have hG10 : G_inv 1 0 = G_inv 0 1 := hG_sym.apply 0 1
  have hE10 : E 1 0 = E 0 1 := hE_sym.apply 0 1
  have hdetG : 0 < G_inv 0 0 * G_inv 1 1 - G_inv 0 1 ^ 2 := by
    have hdet := hG.det_pos; rw [Matrix.det_fin_two, hG10, ← sq] at hdet; exact hdet
  obtain ⟨a, ha, ha2⟩ : ∃ a : ℝ, 0 < a ∧ G_inv 0 0 = a ^ 2 :=
    ⟨√(G_inv 0 0), Real.sqrt_pos.mpr hG00, (Real.sq_sqrt hG00.le).symm⟩
  obtain ⟨b, hab⟩ : ∃ b : ℝ, G_inv 0 1 = a * b := ⟨G_inv 0 1 / a, by field_simp [ha.ne']⟩
  obtain ⟨c, hc, hc2⟩ : ∃ c : ℝ, 0 < c ∧ G_inv 1 1 = b ^ 2 + c ^ 2 := by
    refine ⟨√(G_inv 0 0 * G_inv 1 1 - G_inv 0 1 ^ 2) / a,
      div_pos (Real.sqrt_pos.mpr hdetG) ha, ?_⟩
    have hsq := Real.sq_sqrt hdetG.le
    have hb_eq : b = G_inv 0 1 / a := by rw [hab]; field_simp [ha.ne']
    rw [hb_eq, div_pow, div_pow, hsq, ← ha2]; field_simp [hG00.ne']; ring
  obtain ⟨k, hk⟩ : ∃ k : ℝ, ν / (1 - ν) = k := ⟨_, rfl⟩
  have hdiv : 2 * ν / (1 - ν) = 2 * k := by rw [mul_div_assoc, hk]
  obtain ⟨s00, hs00_def⟩ : ∃ s00 : ℝ, a ^ 2 * E 0 0 + 2 * a * b * E 0 1 + b ^ 2 * E 1 1 = s00 :=
    ⟨_, rfl⟩
  obtain ⟨s01, hs01_def⟩ : ∃ s01 : ℝ, a * c * E 0 1 + b * c * E 1 1 = s01 := ⟨_, rfl⟩
  obtain ⟨s11, hs11_def⟩ : ∃ s11 : ℝ, c ^ 2 * E 1 1 = s11 := ⟨_, rfl⟩
  have hQuad :
      (∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2, ∑ δ : Fin 2,
        shellConstitutiveTensor μ ν G_inv α β γ δ * E α β * E γ δ) =
      2 * μ * ((s00 ^ 2 + 2 * s01 ^ 2 + s11 ^ 2) + k * (s00 + s11) ^ 2) := by
    simp only [shellConstitutiveTensor_apply, hdiv, Fin.sum_univ_two, hG10, hE10, ha2, hab, hc2]
    rw [← hs00_def, ← hs01_def, ← hs11_def]; ring
  rw [hQuad]
  have hs_ne : 0 < s00 ^ 2 + 2 * s01 ^ 2 + s11 ^ 2 := by
    by_contra hle; push Not at hle
    obtain ⟨hs00, hs01, hs11⟩ := eq_zero_of_sq_sum_nonpos hle
    have hE11 : E 1 1 = 0 := by
      rw [hs11] at hs11_def; exact (mul_eq_zero.mp hs11_def).resolve_left (pow_ne_zero 2 hc.ne')
    have hE01 : E 0 1 = 0 := by
      rw [hs01, hE11, mul_zero, add_zero] at hs01_def
      exact (mul_eq_zero.mp hs01_def).resolve_left (mul_ne_zero ha.ne' hc.ne')
    have hE00 : E 0 0 = 0 := by
      rw [hs00, hE01, hE11, mul_zero, mul_zero, add_zero, add_zero] at hs00_def
      exact (mul_eq_zero.mp hs00_def).resolve_left (pow_ne_zero 2 ha.ne')
    exact hE_ne (by ext i j; fin_cases i <;> fin_cases j <;> simp [hE00, hE01, hE10, hE11])
  have hinner_pos : 0 < (s00 ^ 2 + 2 * s01 ^ 2 + s11 ^ 2) + k * (s00 + s11) ^ 2 := by
    rw [← hk]
    have hid : (s00 ^ 2 + 2 * s01 ^ 2 + s11 ^ 2) + (ν / (1 - ν)) * (s00 + s11) ^ 2 =
        (1 / 2) * (s00 - s11) ^ 2 + 2 * s01 ^ 2 +
          ((1 + ν) / (2 * (1 - ν))) * (s00 + s11) ^ 2 := by field_simp [h1mν.ne']; ring
    have hpar : (1 / 2) * (s00 - s11) ^ 2 + 2 * s01 ^ 2 + (1 / 2) * (s00 + s11) ^ 2 =
        s00 ^ 2 + 2 * s01 ^ 2 + s11 ^ 2 := by ring
    rw [hid]
    have hcoef : 0 < (1 + ν) / (2 * (1 - ν)) := div_pos h1pν (by positivity)
    by_cases hz : s00 + s11 = 0
    · have hright : 0 < (1 / 2) * (s00 - s11) ^ 2 + 2 * s01 ^ 2 := by
        rw [hz] at hpar; linarith
      have hnonneg : 0 ≤ ((1 + ν) / (2 * (1 - ν))) * (s00 + s11) ^ 2 :=
        mul_nonneg hcoef.le (sq_nonneg _)
      linarith
    · have hleft : 0 < ((1 + ν) / (2 * (1 - ν))) * (s00 + s11) ^ 2 :=
        mul_pos hcoef (sq_pos_iff.mpr hz)
      have hge : 0 ≤ (1 / 2) * (s00 - s11) ^ 2 + 2 * s01 ^ 2 := by positivity
      linarith
  exact mul_pos (by positivity) hinner_pos

/-- Membrane section force resultant `N^{αβ} = h ∑_{γ,δ} C^{αβγδ} E_{γδ}`. -/
def shellMembraneForce (h : ℝ) (C : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ)
    (E : Matrix (Fin 2) (Fin 2) ℝ) (α β : Fin 2) : ℝ :=
  h * ∑ γ : Fin 2, ∑ δ : Fin 2, C α β γ δ * E γ δ

theorem shellMembraneForce_def (h : ℝ) (C : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ)
    (E : Matrix (Fin 2) (Fin 2) ℝ) (α β : Fin 2) :
    shellMembraneForce h C E α β = h * ∑ γ : Fin 2, ∑ δ : Fin 2, C α β γ δ * E γ δ := rfl

@[simp, grind =]
theorem shellMembraneForce_apply (h : ℝ) (C : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ)
    (E : Matrix (Fin 2) (Fin 2) ℝ) (α β : Fin 2) :
    shellMembraneForce h C E α β = h * ∑ γ : Fin 2, ∑ δ : Fin 2, C α β γ δ * E γ δ := rfl

/-- Bending section moment resultant `M^{αβ} = (h³ / 12) ∑_{γ,δ} C^{αβγδ} K_{γδ}`. -/
def shellBendingMoment (h : ℝ) (C : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ)
    (K : Matrix (Fin 2) (Fin 2) ℝ) (α β : Fin 2) : ℝ :=
  (h ^ 3 / 12 : ℝ) * ∑ γ : Fin 2, ∑ δ : Fin 2, C α β γ δ * K γ δ

theorem shellBendingMoment_def (h : ℝ) (C : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ)
    (K : Matrix (Fin 2) (Fin 2) ℝ) (α β : Fin 2) :
    shellBendingMoment h C K α β =
      (h ^ 3 / 12 : ℝ) * ∑ γ : Fin 2, ∑ δ : Fin 2, C α β γ δ * K γ δ := rfl

@[simp, grind =]
theorem shellBendingMoment_apply (h : ℝ) (C : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ)
    (K : Matrix (Fin 2) (Fin 2) ℝ) (α β : Fin 2) :
    shellBendingMoment h C K α β =
      (h ^ 3 / 12 : ℝ) * ∑ γ : Fin 2, ∑ δ : Fin 2, C α β γ δ * K γ δ := rfl

/-- **Exact Bochner thickness integration of the Kirchhoff–Love shell virtual work.**
Integrating the 2nd Piola–Kirchhoff stress `\bar{S}^{αβ}(ζ) = ∑_{γ,δ} C^{αβγδ}(E_{γδ} - ζ K_{γδ})`
contracted against `\delta \bar{E}_{αβ}(ζ) = δE_{αβ} - ζ δK_{αβ}` over `ζ ∈ [-h / 2, h / 2]`
yields `∑_{α,β} (N^{αβ} δE_{αβ} + M^{αβ} δK_{αβ})`. -/
theorem intervalIntegral_shellVirtualWork_thickness (h : ℝ)
    (C : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ)
    (E K δE δK : Matrix (Fin 2) (Fin 2) ℝ) :
    (∫ ζ in (-h / 2)..(h / 2),
      ∑ α : Fin 2, ∑ β : Fin 2,
        (∑ γ : Fin 2, ∑ δ : Fin 2, C α β γ δ * (E γ δ - ζ * K γ δ)) *
          (δE α β - ζ * δK α β)) =
      ∑ α : Fin 2, ∑ β : Fin 2,
        (shellMembraneForce h C E α β * δE α β +
          shellBendingMoment h C K α β * δK α β) := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ,
      (∑ α : Fin 2, ∑ β : Fin 2, (∑ γ : Fin 2, ∑ δ : Fin 2, C α β γ δ * E γ δ) * δE α β) = A :=
    ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ,
      (∑ α : Fin 2, ∑ β : Fin 2,
        (-(∑ γ : Fin 2, ∑ δ : Fin 2, C α β γ δ * E γ δ) * δK α β -
          (∑ γ : Fin 2, ∑ δ : Fin 2, C α β γ δ * K γ δ) * δE α β)) = B := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ,
      (∑ α : Fin 2, ∑ β : Fin 2, (∑ γ : Fin 2, ∑ δ : Fin 2, C α β γ δ * K γ δ) * δK α β) = D :=
    ⟨_, rfl⟩
  have hpoly : ∀ ζ : ℝ,
      (∑ α : Fin 2, ∑ β : Fin 2,
        (∑ γ : Fin 2, ∑ δ : Fin 2, C α β γ δ * (E γ δ - ζ * K γ δ)) *
          (δE α β - ζ * δK α β)) = A + B * ζ + D * ζ ^ 2 := by
    intro ζ
    have hterm : ∀ α β : Fin 2,
        (∑ γ : Fin 2, ∑ δ : Fin 2, C α β γ δ * (E γ δ - ζ * K γ δ)) * (δE α β - ζ * δK α β) =
          (∑ γ : Fin 2, ∑ δ : Fin 2, C α β γ δ * E γ δ) * δE α β +
          (-(∑ γ : Fin 2, ∑ δ : Fin 2, C α β γ δ * E γ δ) * δK α β -
            (∑ γ : Fin 2, ∑ δ : Fin 2, C α β γ δ * K γ δ) * δE α β) * ζ +
          ((∑ γ : Fin 2, ∑ δ : Fin 2, C α β γ δ * K γ δ) * δK α β) * ζ ^ 2 := fun α β ↦ by
      have hsub : (∑ γ : Fin 2, ∑ δ : Fin 2, C α β γ δ * (E γ δ - ζ * K γ δ)) =
          (∑ γ : Fin 2, ∑ δ : Fin 2, C α β γ δ * E γ δ) -
            ζ * (∑ γ : Fin 2, ∑ δ : Fin 2, C α β γ δ * K γ δ) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsub]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [hA, hB, hD]
  simp_rw [hpoly]
  have hintA : IntervalIntegrable (fun _ : ℝ ↦ A) MeasureTheory.volume (-h / 2) (h / 2) :=
    intervalIntegrable_const
  have hintB : IntervalIntegrable (fun ζ : ℝ ↦ B * ζ) MeasureTheory.volume (-h / 2) (h / 2) :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hintD : IntervalIntegrable (fun ζ : ℝ ↦ D * ζ ^ 2) MeasureTheory.volume (-h / 2) (h / 2) :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hintA.add hintB) hintD,
    intervalIntegral.integral_add hintA hintB,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  have hlen : h / 2 - -h / 2 = h := by ring
  have hodd : ((h / 2) ^ 2 - (-h / 2) ^ 2) / 2 = 0 := by ring
  have hcube : ((h / 2) ^ (2 + 1) - (-h / 2) ^ (2 + 1)) / ((2 : ℕ) + 1 : ℝ) = h ^ 3 / 12 := by
    norm_num; ring
  rw [hlen, hodd, hcube, smul_eq_mul, mul_zero, add_zero, ← hA, ← hD,
    Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [shellMembraneForce_apply, shellBendingMoment_apply]; ring

/-- Linearity of `paramTangent` along an affine displacement ray `r₀ + ε • δu`. -/
theorem paramTangent_add_smul {r₀ δu : ℝ² → ℝ³} {θ : ℝ²}
    (hr₀ : DifferentiableAt ℝ r₀ θ) (hδu : DifferentiableAt ℝ δu θ) (ε : ℝ) (α : Fin 2) :
    paramTangent (fun q ↦ r₀ q + ε • δu q) θ α =
      paramTangent r₀ θ α + ε • paramTangent δu θ α := by
  change (fderiv ℝ (r₀ + ε • δu) θ) (EuclideanSpace.single α 1) = _
  rw [(hr₀.hasFDerivAt.add (hδu.hasFDerivAt.const_smul ε)).fderiv, add_apply, smul_apply]
  rfl

/-- Linearity of `paramSecondDeriv` along an affine displacement ray `r₀ + ε • δu` at `C²` points.
-/
theorem paramSecondDeriv_add_smul {r₀ δu : ℝ² → ℝ³} {θ : ℝ²}
    (hr₀ : ContDiffAt ℝ 2 r₀ θ) (hδu : ContDiffAt ℝ 2 δu θ) (ε : ℝ) (α β : Fin 2) :
    paramSecondDeriv (fun q ↦ r₀ q + ε • δu q) θ α β =
      paramSecondDeriv r₀ θ α β + ε • paramSecondDeriv δu θ α β := by
  have hev_r₀ : ∀ᶠ q in 𝓝 θ, DifferentiableAt ℝ r₀ q :=
    ((hr₀.of_le (by norm_num)).eventually (by norm_num)).mono fun _ h ↦
      h.differentiableAt one_ne_zero
  have hev_δu : ∀ᶠ q in 𝓝 θ, DifferentiableAt ℝ δu q :=
    ((hδu.of_le (by norm_num)).eventually (by norm_num)).mono fun _ h ↦
      h.differentiableAt one_ne_zero
  have hev : (fun q ↦ paramTangent (fun y ↦ r₀ y + ε • δu y) q β) =ᶠ[𝓝 θ]
      ((fun q ↦ paramTangent r₀ q β) + ε • fun q ↦ paramTangent δu q β) := by
    filter_upwards [hev_r₀, hev_δu] with q hqr hqδ
    exact paramTangent_add_smul hqr hqδ ε β
  have hr₂ : DifferentiableAt ℝ (fun q ↦ paramTangent r₀ q β) θ :=
    (hr₀.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single β 1)).differentiableAt
  have hδ₂ : DifferentiableAt ℝ (fun q ↦ paramTangent δu q β) θ :=
    (hδu.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single β 1)).differentiableAt
  rw [paramSecondDeriv_def, hev.fderiv_eq,
    (hr₂.hasFDerivAt.add (hδ₂.hasFDerivAt.const_smul ε)).fderiv, add_apply, smul_apply]
  rfl

private lemma hasDerivAt_paramTangent_ray {r₀ δu : ℝ² → ℝ³} {θ : ℝ²}
    (hr₀ : DifferentiableAt ℝ r₀ θ) (hδu : DifferentiableAt ℝ δu θ) (γ : Fin 2) :
    HasDerivAt (fun ε : ℝ ↦ paramTangent (fun q ↦ r₀ q + ε • δu q) θ γ)
      (paramTangent δu θ γ) (0 : ℝ) := by
  have hfun : (fun ε : ℝ ↦ paramTangent (fun q ↦ r₀ q + ε • δu q) θ γ) =
      fun ε : ℝ ↦ paramTangent r₀ θ γ + ε • paramTangent δu θ γ :=
    funext fun ε ↦ paramTangent_add_smul hr₀ hδu ε γ
  rw [hfun]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (paramTangent δu θ γ)).const_add
    (paramTangent r₀ θ γ)

/-- First variation of the Green–Lagrange membrane strain tensor:
`δE_{αβ}(r_S, δu) = (1 / 2) (⟪g_α, δu_{,β}⟫ + ⟪g_β, δu_{,α}⟫)`. -/
def shellMembraneStrainVariation (r_S δu : ℝ² → ℝ³) (θ : ℝ²) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun α β ↦
    (1 / 2 : ℝ) *
      (inner ℝ (paramTangent r_S θ α) (paramTangent δu θ β) +
        inner ℝ (paramTangent r_S θ β) (paramTangent δu θ α))

theorem shellMembraneStrainVariation_def (r_S δu : ℝ² → ℝ³) (θ : ℝ²) :
    shellMembraneStrainVariation r_S δu θ =
      Matrix.of fun α β ↦
        (1 / 2 : ℝ) *
          (inner ℝ (paramTangent r_S θ α) (paramTangent δu θ β) +
            inner ℝ (paramTangent r_S θ β) (paramTangent δu θ α)) := rfl

@[simp, grind =]
theorem shellMembraneStrainVariation_apply (r_S δu : ℝ² → ℝ³) (θ : ℝ²) (α β : Fin 2) :
    shellMembraneStrainVariation r_S δu θ α β =
      (1 / 2 : ℝ) *
        (inner ℝ (paramTangent r_S θ α) (paramTangent δu θ β) +
          inner ℝ (paramTangent r_S θ β) (paramTangent δu θ α)) := rfl

theorem shellMembraneStrainVariation_isSymm (r_S δu : ℝ² → ℝ³) (θ : ℝ²) :
    (shellMembraneStrainVariation r_S δu θ).IsSymm := by
  ext α β; simp only [Matrix.transpose_apply, shellMembraneStrainVariation_apply, add_comm]

/-- **First variation of the membrane strain tensor** along `r_S ε = r₀ + ε • δu`:
`d/dε|_{0} E_{αβ}(r₀ + ε δu) = δE_{αβ}(r₀, δu)`. -/
theorem hasDerivAt_shellMembraneStrain
    {R_S r₀ δu : ℝ² → ℝ³} {θ : ℝ²}
    (hr₀ : DifferentiableAt ℝ r₀ θ) (hδu : DifferentiableAt ℝ δu θ) (α β : Fin 2) :
    HasDerivAt (fun ε : ℝ ↦ shellMembraneStrain R_S (fun q ↦ r₀ q + ε • δu q) θ α β)
      (shellMembraneStrainVariation r₀ δu θ α β) (0 : ℝ) := by
  have hI : HasDerivAt (fun ε : ℝ ↦ firstFundForm (fun q ↦ r₀ q + ε • δu q) θ α β)
      (inner ℝ (paramTangent r₀ θ α) (paramTangent δu θ β) +
        inner ℝ (paramTangent δu θ α) (paramTangent r₀ θ β)) (0 : ℝ) := by
    have h := (hasDerivAt_paramTangent_ray hr₀ hδu α).inner ℝ
      (hasDerivAt_paramTangent_ray hr₀ hδu β)
    simpa only [firstFundForm_apply, zero_smul, add_zero] using h
  refine ((hI.sub_const (firstFundForm R_S θ α β)).const_mul (1 / 2 : ℝ)).congr_deriv ?_
  rw [shellMembraneStrainVariation_apply, real_inner_comm (paramTangent r₀ θ β)]

/-- **First variation of the unit normal** along `r_S ε = r₀ + ε • δu`:
`δn = -∑_α ⟪n, δu_{,α}⟫ g^α`. -/
theorem hasDerivAt_shellUnitNormal_variation
    {r₀ δu : ℝ² → ℝ³} {θ : ℝ²}
    (hr₀ : DifferentiableAt ℝ r₀ θ) (hδu : DifferentiableAt ℝ δu θ)
    (hnc : normalCross r₀ θ ≠ 0) :
    HasDerivAt (fun ε : ℝ ↦ unitNormal (fun q ↦ r₀ q + ε • δu q) θ)
      (-∑ α : Fin 2, inner ℝ (unitNormal r₀ θ) (paramTangent δu θ α) •
        shellContravariantBasis r₀ θ α) (0 : ℝ) := by
  have hg : ∀ γ : Fin 2,
      HasDerivAt (fun ε : ℝ ↦ paramTangent (fun q ↦ r₀ q + ε • δu q) θ γ)
        (paramTangent δu θ γ) (0 : ℝ) := hasDerivAt_paramTangent_ray hr₀ hδu
  have hcross : HasDerivAt (fun ε : ℝ ↦ normalCross (fun q ↦ r₀ q + ε • δu q) θ)
      (crossProdCLM (paramTangent r₀ θ 0) (paramTangent δu θ 1) +
        crossProdCLM (paramTangent δu θ 0) (paramTangent r₀ θ 1)) (0 : ℝ) := by
    have hbl := crossProdCLM.hasDerivAt_of_bilinear (fun _ ↦ hg 0) (fun _ ↦ hg 1)
    have hfun : (fun ε : ℝ ↦ crossProdCLM (paramTangent (fun q ↦ r₀ q + ε • δu q) θ 0)
        (paramTangent (fun q ↦ r₀ q + ε • δu q) θ 1)) =
        fun ε : ℝ ↦ normalCross (fun q ↦ r₀ q + ε • δu q) θ :=
      funext fun _ ↦ rfl
    rw [hfun] at hbl
    simpa only [zero_smul, add_zero, add_comm] using hbl
  have hn0 : normalCross (fun q ↦ r₀ q + (0 : ℝ) • δu q) θ ≠ 0 := by
    simpa only [zero_smul, add_zero] using hnc
  have hinv : DifferentiableAt ℝ
      (fun ε : ℝ ↦ ‖normalCross (fun q ↦ r₀ q + ε • δu q) θ‖⁻¹) (0 : ℝ) :=
    (hcross.differentiableAt.norm ℝ hn0).inv (norm_ne_zero_iff.mpr hn0)
  have hdiffN :
      DifferentiableAt ℝ (fun ε : ℝ ↦ unitNormal (fun q ↦ r₀ q + ε • δu q) θ) (0 : ℝ) := by
    have hfun : (fun ε : ℝ ↦ unitNormal (fun q ↦ r₀ q + ε • δu q) θ) =
        fun ε : ℝ ↦ ‖normalCross (fun q ↦ r₀ q + ε • δu q) θ‖⁻¹ •
          normalCross (fun q ↦ r₀ q + ε • δu q) θ := funext fun ε ↦ unitNormal_def _ _
    rw [hfun]; exact hinv.smul hcross.differentiableAt
  set N' := deriv (fun ε : ℝ ↦ unitNormal (fun q ↦ r₀ q + ε • δu q) θ) (0 : ℝ)
  have hN' : HasDerivAt (fun ε : ℝ ↦ unitNormal (fun q ↦ r₀ q + ε • δu q) θ) N' (0 : ℝ) :=
    hdiffN.hasDerivAt
  have hev_nc : ∀ᶠ ε in 𝓝 (0 : ℝ), normalCross (fun q ↦ r₀ q + ε • δu q) θ ≠ 0 :=
    hcross.continuousAt.eventually_ne hn0
  have hN'_orth_N : inner ℝ (unitNormal r₀ θ) N' = 0 := by
    have hev_one : (fun ε : ℝ ↦ inner ℝ (unitNormal (fun q ↦ r₀ q + ε • δu q) θ)
        (unitNormal (fun q ↦ r₀ q + ε • δu q) θ)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (1 : ℝ) :=
      hev_nc.mono fun _ hε ↦ inner_self_unitNormal_of_ne_zero hε
    have h0 := (hN'.inner ℝ hN').unique
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hev_one)
    simp only [zero_smul, add_zero] at h0
    have h0' : inner ℝ (unitNormal r₀ θ) N' + inner ℝ N' (unitNormal r₀ θ) = 0 := h0
    rw [real_inner_comm (unitNormal r₀ θ) N'] at h0'
    linarith
  have hN'_tang : ∀ α : Fin 2,
      inner ℝ (paramTangent r₀ θ α) N' = -inner ℝ (unitNormal r₀ θ) (paramTangent δu θ α) := by
    intro α
    have hzero : (fun ε : ℝ ↦ inner ℝ (paramTangent (fun q ↦ r₀ q + ε • δu q) θ α)
        (unitNormal (fun q ↦ r₀ q + ε • δu q) θ)) = fun _ ↦ (0 : ℝ) :=
      funext fun _ ↦ inner_paramTangent_unitNormal _ θ α
    have h0 := ((hg α).inner ℝ hN').unique
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun ε ↦ congrFun hzero ε))
    simp only [zero_smul, add_zero] at h0
    have h0' : inner ℝ (paramTangent r₀ θ α) N' +
        inner ℝ (paramTangent δu θ α) (unitNormal r₀ θ) = 0 := h0
    rw [real_inner_comm (unitNormal r₀ θ) (paramTangent δu θ α)] at h0'
    linarith
  have hsplit := eq_sum_shellContravariantBasis_inner_paramTangent_add_unitNormal hnc N'
  rw [hN'_orth_N, zero_smul, add_zero] at hsplit
  have hN'_eq : N' = -∑ α : Fin 2, inner ℝ (unitNormal r₀ θ) (paramTangent δu θ α) •
      shellContravariantBasis r₀ θ α := by
    rw [hsplit, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [hN'_tang α, neg_smul]
  exact hN'_eq ▸ hN'

/-- First variation of the bending (curvature change) strain tensor:
`δK_{αβ}(r_S, δu) = ⟪n, δu_{,αβ} - ∑_γ Γ^γ_{αβ} • δu_{,γ}⟫`. -/
def shellBendingStrainVariation (r_S δu : ℝ² → ℝ³) (θ : ℝ²) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun α β ↦
    inner ℝ (unitNormal r_S θ)
      (paramSecondDeriv δu θ α β -
        ∑ γ : Fin 2, christoffelSecond r_S θ γ α β • paramTangent δu θ γ)

theorem shellBendingStrainVariation_def (r_S δu : ℝ² → ℝ³) (θ : ℝ²) :
    shellBendingStrainVariation r_S δu θ =
      Matrix.of fun α β ↦
        inner ℝ (unitNormal r_S θ)
          (paramSecondDeriv δu θ α β -
            ∑ γ : Fin 2, christoffelSecond r_S θ γ α β • paramTangent δu θ γ) := rfl

@[simp, grind =]
theorem shellBendingStrainVariation_apply (r_S δu : ℝ² → ℝ³) (θ : ℝ²) (α β : Fin 2) :
    shellBendingStrainVariation r_S δu θ α β =
      inner ℝ (unitNormal r_S θ)
        (paramSecondDeriv δu θ α β -
          ∑ γ : Fin 2, christoffelSecond r_S θ γ α β • paramTangent δu θ γ) := rfl

theorem shellBendingStrainVariation_isSymm {r_S δu : ℝ² → ℝ³} {θ : ℝ²}
    (hr : ContDiffAt ℝ 2 r_S θ) (hδu : ContDiffAt ℝ 2 δu θ) :
    (shellBendingStrainVariation r_S δu θ).IsSymm := by
  ext α β
  simp only [Matrix.transpose_apply, shellBendingStrainVariation_apply,
    paramSecondDeriv_comm hδu β α, christoffelSecond_comm hr _ β α]

/-- **First variation of the bending (curvature change) strain tensor** along `r_S ε = r₀ + ε • δu`:
`d/dε|_{0} K_{αβ}(r₀ + ε δu) = δK_{αβ}(r₀, δu)`. -/
theorem hasDerivAt_shellBendingStrain
    {R_S r₀ δu : ℝ² → ℝ³} {θ : ℝ²}
    (hr₀ : ContDiffAt ℝ 2 r₀ θ) (hδu : ContDiffAt ℝ 2 δu θ)
    (hnc : normalCross r₀ θ ≠ 0) (α β : Fin 2) :
    HasDerivAt (fun ε : ℝ ↦ shellBendingStrain R_S (fun q ↦ r₀ q + ε • δu q) θ α β)
      (shellBendingStrainVariation r₀ δu θ α β) (0 : ℝ) := by
  have hr₀1 : DifferentiableAt ℝ r₀ θ := hr₀.differentiableAt (by norm_num)
  have hδu1 : DifferentiableAt ℝ δu θ := hδu.differentiableAt (by norm_num)
  have h2 : HasDerivAt (fun ε : ℝ ↦ paramSecondDeriv (fun q ↦ r₀ q + ε • δu q) θ α β)
      (paramSecondDeriv δu θ α β) (0 : ℝ) := by
    have hfun : (fun ε : ℝ ↦ paramSecondDeriv (fun q ↦ r₀ q + ε • δu q) θ α β) =
        fun ε : ℝ ↦ paramSecondDeriv r₀ θ α β + ε • paramSecondDeriv δu θ α β :=
      funext fun ε ↦ paramSecondDeriv_add_smul hr₀ hδu ε α β
    rw [hfun]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (paramSecondDeriv δu θ α β)).const_add
      (paramSecondDeriv r₀ θ α β)
  have hN := hasDerivAt_shellUnitNormal_variation hr₀1 hδu1 hnc
  have hK := ((h2.inner ℝ hN).sub_const (secondFundFormMat R_S θ α β)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine hK.congr_deriv ?_
  simp only [zero_smul, add_zero]
  change inner ℝ (paramSecondDeriv r₀ θ α β) _ +
      inner ℝ (paramSecondDeriv δu θ α β) (unitNormal r₀ θ) = _
  have hgauss := paramSecondDeriv_eq_sum_christoffel_add_secondFundForm hnc α β
  have hsecond : inner ℝ (paramSecondDeriv r₀ θ α β)
      (-∑ γ : Fin 2, inner ℝ (unitNormal r₀ θ) (paramTangent δu θ γ) •
        shellContravariantBasis r₀ θ γ) =
      -∑ γ : Fin 2, christoffelSecond r₀ θ γ α β *
        inner ℝ (unitNormal r₀ θ) (paramTangent δu θ γ) := by
    rw [inner_neg_right, inner_sum]; congr 1; refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [real_inner_smul_right, hgauss, inner_add_left, sum_inner, real_inner_smul_left,
      inner_unitNormal_shellContravariantBasis, mul_zero, add_zero]
    have hsum : (∑ k : Fin 2, inner ℝ (christoffelSecond r₀ θ k α β • paramTangent r₀ θ k)
        (shellContravariantBasis r₀ θ γ)) = christoffelSecond r₀ θ γ α β := by
      have hterm : ∀ k : Fin 2,
          inner ℝ (christoffelSecond r₀ θ k α β • paramTangent r₀ θ k)
            (shellContravariantBasis r₀ θ γ) =
            christoffelSecond r₀ θ k α β * (if k = γ then 1 else 0) := fun k ↦ by
        rw [real_inner_smul_left, inner_paramTangent_shellContravariantBasis hnc k γ]
      simp_rw [hterm]; simp
    rw [hsum, mul_comm]
  rw [hsecond, real_inner_comm (unitNormal r₀ θ) (paramSecondDeriv δu θ α β),
    shellBendingStrainVariation_apply, inner_sub_right, inner_sum]
  simp_rw [real_inner_smul_right]; ring

/-- Pointwise thickness-integrated Kirchhoff–Love shell strain energy density per unit parametric
area: `(1 / 2) (∑_{α,β} (N^{αβ} E_{αβ} + M^{αβ} K_{αβ})) J_S`. -/
def shellStrainEnergyDensity (h : ℝ) (C : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ)
    (R_S r_S : ℝ² → ℝ³) (θ : ℝ²) : ℝ :=
  (1 / 2 : ℝ) * (∑ α : Fin 2, ∑ β : Fin 2,
    (shellMembraneForce h C (shellMembraneStrain R_S r_S θ) α β *
        shellMembraneStrain R_S r_S θ α β +
      shellBendingMoment h C (shellBendingStrain R_S r_S θ) α β *
        shellBendingStrain R_S r_S θ α β)) * areaElement R_S θ

theorem shellStrainEnergyDensity_def (h : ℝ) (C : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ)
    (R_S r_S : ℝ² → ℝ³) (θ : ℝ²) :
    shellStrainEnergyDensity h C R_S r_S θ =
      (1 / 2 : ℝ) * (∑ α : Fin 2, ∑ β : Fin 2,
        (shellMembraneForce h C (shellMembraneStrain R_S r_S θ) α β *
            shellMembraneStrain R_S r_S θ α β +
          shellBendingMoment h C (shellBendingStrain R_S r_S θ) α β *
            shellBendingStrain R_S r_S θ α β)) * areaElement R_S θ := rfl

@[simp, grind =]
theorem shellStrainEnergyDensity_apply (h : ℝ) (C : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ)
    (R_S r_S : ℝ² → ℝ³) (θ : ℝ²) :
    shellStrainEnergyDensity h C R_S r_S θ =
      (1 / 2 : ℝ) * (∑ α : Fin 2, ∑ β : Fin 2,
        (shellMembraneForce h C (shellMembraneStrain R_S r_S θ) α β *
            shellMembraneStrain R_S r_S θ α β +
          shellBendingMoment h C (shellBendingStrain R_S r_S θ) α β *
            shellBendingStrain R_S r_S θ α β)) * areaElement R_S θ := rfl

/-- Pointwise Kirchhoff–Love shell virtual work integrand per unit parametric area:
`(∑_{α,β} (N^{αβ} δE_{αβ} + M^{αβ} δK_{αβ})) J_S`. -/
def shellVirtualWorkIntegrand (h : ℝ) (C : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ)
    (R_S r_S δu : ℝ² → ℝ³) (θ : ℝ²) : ℝ :=
  (∑ α : Fin 2, ∑ β : Fin 2,
    (shellMembraneForce h C (shellMembraneStrain R_S r_S θ) α β *
        shellMembraneStrainVariation r_S δu θ α β +
      shellBendingMoment h C (shellBendingStrain R_S r_S θ) α β *
        shellBendingStrainVariation r_S δu θ α β)) * areaElement R_S θ

theorem shellVirtualWorkIntegrand_def (h : ℝ) (C : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ)
    (R_S r_S δu : ℝ² → ℝ³) (θ : ℝ²) :
    shellVirtualWorkIntegrand h C R_S r_S δu θ =
      (∑ α : Fin 2, ∑ β : Fin 2,
        (shellMembraneForce h C (shellMembraneStrain R_S r_S θ) α β *
            shellMembraneStrainVariation r_S δu θ α β +
          shellBendingMoment h C (shellBendingStrain R_S r_S θ) α β *
            shellBendingStrainVariation r_S δu θ α β)) * areaElement R_S θ := rfl

@[simp, grind =]
theorem shellVirtualWorkIntegrand_apply (h : ℝ) (C : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ)
    (R_S r_S δu : ℝ² → ℝ³) (θ : ℝ²) :
    shellVirtualWorkIntegrand h C R_S r_S δu θ =
      (∑ α : Fin 2, ∑ β : Fin 2,
        (shellMembraneForce h C (shellMembraneStrain R_S r_S θ) α β *
            shellMembraneStrainVariation r_S δu θ α β +
          shellBendingMoment h C (shellBendingStrain R_S r_S θ) α β *
            shellBendingStrainVariation r_S δu θ α β)) * areaElement R_S θ := rfl

private lemma quadratic_majorSymm_sum (c : ℝ) {C : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ}
    (hC : ∀ α β γ δ, C γ δ α β = C α β γ δ) (X Y : Matrix (Fin 2) (Fin 2) ℝ) :
    (∑ α : Fin 2, ∑ β : Fin 2,
      ((c * ∑ γ : Fin 2, ∑ δ : Fin 2, C α β γ δ * Y γ δ) * X α β +
        (c * ∑ γ : Fin 2, ∑ δ : Fin 2, C α β γ δ * X γ δ) * Y α β)) =
      2 * ∑ α : Fin 2, ∑ β : Fin 2,
        (c * ∑ γ : Fin 2, ∑ δ : Fin 2, C α β γ δ * X γ δ) * Y α β := by
  simp_rw [Finset.sum_add_distrib]
  suffices hswap :
      (∑ α : Fin 2, ∑ β : Fin 2, (c * ∑ γ : Fin 2, ∑ δ : Fin 2, C α β γ δ * Y γ δ) * X α β) =
      ∑ α : Fin 2, ∑ β : Fin 2, (c * ∑ γ : Fin 2, ∑ δ : Fin 2, C α β γ δ * X γ δ) * Y α β by
    rw [hswap]; ring
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  trans (∑ γ : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2, ∑ δ : Fin 2, c * (C α β γ δ * Y γ δ) * X α β)
  · exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
  · trans (∑ γ : Fin 2, ∑ δ : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2, c * (C α β γ δ * Y γ δ) * X α β)
    · exact Finset.sum_congr rfl fun _ _ ↦
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
    · refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
        Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦ ?_
      rw [hC α β γ δ]; ring

/-- **Pointwise variation of shell strain energy density (for major-symmetric `C`).**
Along `r_S(ε) = r₀ + ε • δu` at `ε = 0`, the derivative of `shellStrainEnergyDensity` equals
`shellVirtualWorkIntegrand`. -/
theorem hasDerivAt_shellStrainEnergyDensity_of_majorSymm
    {h : ℝ} {C : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ}
    (hC : ∀ α β γ δ, C γ δ α β = C α β γ δ)
    {R_S r₀ δu : ℝ² → ℝ³} {θ : ℝ²}
    (hr₀ : ContDiffAt ℝ 2 r₀ θ) (hδu : ContDiffAt ℝ 2 δu θ)
    (hnc : normalCross r₀ θ ≠ 0) :
    HasDerivAt
      (fun ε : ℝ ↦ shellStrainEnergyDensity h C R_S (fun q ↦ r₀ q + ε • δu q) θ)
      (shellVirtualWorkIntegrand h C R_S r₀ δu θ) (0 : ℝ) := by
  have hr₀1 : DifferentiableAt ℝ r₀ θ := hr₀.differentiableAt (by norm_num)
  have hδu1 : DifferentiableAt ℝ δu θ := hδu.differentiableAt (by norm_num)
  have hE : ∀ α β : Fin 2,
      HasDerivAt (fun ε : ℝ ↦ shellMembraneStrain R_S (fun q ↦ r₀ q + ε • δu q) θ α β)
        (shellMembraneStrainVariation r₀ δu θ α β) (0 : ℝ) :=
    fun α β ↦ hasDerivAt_shellMembraneStrain hr₀1 hδu1 α β
  have hK : ∀ α β : Fin 2,
      HasDerivAt (fun ε : ℝ ↦ shellBendingStrain R_S (fun q ↦ r₀ q + ε • δu q) θ α β)
        (shellBendingStrainVariation r₀ δu θ α β) (0 : ℝ) :=
    fun α β ↦ hasDerivAt_shellBendingStrain hr₀ hδu hnc α β
  have hN : ∀ α β : Fin 2,
      HasDerivAt
        (fun ε : ℝ ↦
          shellMembraneForce h C (shellMembraneStrain R_S (fun q ↦ r₀ q + ε • δu q) θ) α β)
        (h * ∑ γ : Fin 2, ∑ δ : Fin 2,
          C α β γ δ * shellMembraneStrainVariation r₀ δu θ γ δ) (0 : ℝ) := fun α β ↦ by
    simp only [shellMembraneForce_def]
    exact (HasDerivAt.fun_sum (u := Finset.univ) fun γ _ ↦
      HasDerivAt.fun_sum (u := Finset.univ) fun δ _ ↦
        (hE γ δ).const_mul (C α β γ δ)).const_mul h
  have hM : ∀ α β : Fin 2,
      HasDerivAt
        (fun ε : ℝ ↦
          shellBendingMoment h C (shellBendingStrain R_S (fun q ↦ r₀ q + ε • δu q) θ) α β)
        ((h ^ 3 / 12 : ℝ) * ∑ γ : Fin 2, ∑ δ : Fin 2,
          C α β γ δ * shellBendingStrainVariation r₀ δu θ γ δ) (0 : ℝ) := fun α β ↦ by
    simp only [shellBendingMoment_def]
    exact (HasDerivAt.fun_sum (u := Finset.univ) fun γ _ ↦
      HasDerivAt.fun_sum (u := Finset.univ) fun δ _ ↦
        (hK γ δ).const_mul (C α β γ δ)).const_mul (h ^ 3 / 12 : ℝ)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun α _ ↦
    HasDerivAt.fun_sum (u := Finset.univ) fun β _ ↦
      ((hN α β).mul (hE α β)).add ((hM α β).mul (hK α β))
  have hd : HasDerivAt
      (fun ε : ℝ ↦ shellStrainEnergyDensity h C R_S (fun q ↦ r₀ q + ε • δu q) θ) _ (0 : ℝ) :=
    ((hsum.const_mul (1 / 2 : ℝ)).mul_const (areaElement R_S θ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine hd.congr_deriv ?_
  simp only [zero_smul, add_zero, shellVirtualWorkIntegrand_apply,
    shellMembraneForce_def, shellBendingMoment_def]
  congr 1
  have hmem := quadratic_majorSymm_sum h hC (shellMembraneStrain R_S r₀ θ)
    (shellMembraneStrainVariation r₀ δu θ)
  have hbend := quadratic_majorSymm_sum (h ^ 3 / 12 : ℝ) hC (shellBendingStrain R_S r₀ θ)
    (shellBendingStrainVariation r₀ δu θ)
  simp_rw [Finset.sum_add_distrib] at hmem hbend ⊢
  linarith

/-- **Pointwise variation of the St. Venant–Kirchhoff shell strain energy density.**
Using major symmetry of `shellConstitutiveTensor μ ν (invFirstFundForm R_S θ)`, differentiating
`shellStrainEnergyDensity` along `r₀ + ε • δu` at `ε = 0` yields `shellVirtualWorkIntegrand`. -/
theorem hasDerivAt_shellStrainEnergyDensity
    {h μ ν : ℝ} {R_S r₀ δu : ℝ² → ℝ³} {θ : ℝ²}
    (hr₀ : ContDiffAt ℝ 2 r₀ θ) (hδu : ContDiffAt ℝ 2 δu θ)
    (hnc : normalCross r₀ θ ≠ 0) :
    HasDerivAt
      (fun ε : ℝ ↦
        shellStrainEnergyDensity h (shellConstitutiveTensor μ ν (invFirstFundForm R_S θ))
          R_S (fun q ↦ r₀ q + ε • δu q) θ)
      (shellVirtualWorkIntegrand h (shellConstitutiveTensor μ ν (invFirstFundForm R_S θ))
        R_S r₀ δu θ) (0 : ℝ) :=
  hasDerivAt_shellStrainEnergyDensity_of_majorSymm
    (shellConstitutiveTensor_major_symm μ ν (invFirstFundForm_isSymm R_S θ)) hr₀ hδu hnc

/-- **Area-integrated Kirchhoff–Love shell virtual work functional** over a parametric domain
`A_S ⊆ ℝ²`:
`δΠ_{S,str} = ∫_{A_S} (∑_{α,β} (N^{αβ} δE_{αβ} + M^{αβ} δK_{αβ})) J_S dθ¹ dθ²`. -/
def shellVirtualWork (h μ ν : ℝ) (A_S : Set ℝ²) (R_S r_S δu : ℝ² → ℝ³) : ℝ :=
  ∫ θ in A_S,
    shellVirtualWorkIntegrand h (shellConstitutiveTensor μ ν (invFirstFundForm R_S θ))
      R_S r_S δu θ

theorem shellVirtualWork_def (h μ ν : ℝ) (A_S : Set ℝ²) (R_S r_S δu : ℝ² → ℝ³) :
    shellVirtualWork h μ ν A_S R_S r_S δu =
      ∫ θ in A_S,
        shellVirtualWorkIntegrand h (shellConstitutiveTensor μ ν (invFirstFundForm R_S θ))
          R_S r_S δu θ := rfl

@[simp, grind =]
theorem shellVirtualWork_apply (h μ ν : ℝ) (A_S : Set ℝ²) (R_S r_S δu : ℝ² → ℝ³) :
    shellVirtualWork h μ ν A_S R_S r_S δu =
      ∫ θ in A_S,
        (∑ α : Fin 2, ∑ β : Fin 2,
          (shellMembraneForce h (shellConstitutiveTensor μ ν (invFirstFundForm R_S θ))
              (shellMembraneStrain R_S r_S θ) α β *
              shellMembraneStrainVariation r_S δu θ α β +
            shellBendingMoment h (shellConstitutiveTensor μ ν (invFirstFundForm R_S θ))
              (shellBendingStrain R_S r_S θ) α β *
              shellBendingStrainVariation r_S δu θ α β)) * areaElement R_S θ := rfl

/-- **2D area integral of the pointwise strain-energy variation matches `shellVirtualWork`.**
Over any measurable parametric domain `A_S ⊆ ℝ²` on which `r₀, δu` are `C²` and `r₀` is regular,
integrating the directional derivative of `shellStrainEnergyDensity` along `r₀ + ε • δu` yields
`shellVirtualWork h μ ν A_S R_S r₀ δu`. -/
theorem setIntegral_deriv_shellStrainEnergyDensity_eq_shellVirtualWork
    (h μ ν : ℝ) {A_S : Set ℝ²} (hA : MeasurableSet A_S)
    (R_S : ℝ² → ℝ³) {r₀ δu : ℝ² → ℝ³}
    (hr₀ : ∀ θ ∈ A_S, ContDiffAt ℝ 2 r₀ θ)
    (hδu : ∀ θ ∈ A_S, ContDiffAt ℝ 2 δu θ)
    (hnc : ∀ θ ∈ A_S, normalCross r₀ θ ≠ 0) :
    (∫ θ in A_S,
      deriv (fun ε : ℝ ↦
        shellStrainEnergyDensity h (shellConstitutiveTensor μ ν (invFirstFundForm R_S θ))
          R_S (fun q ↦ r₀ q + ε • δu q) θ) (0 : ℝ)) =
      shellVirtualWork h μ ν A_S R_S r₀ δu := by
  rw [shellVirtualWork_def]
  exact MeasureTheory.setIntegral_congr_fun hA fun θ hθ ↦
    (hasDerivAt_shellStrainEnergyDensity (hr₀ θ hθ) (hδu θ hθ) (hnc θ hθ)).deriv

/-- **3D-to-2D reduction of the shell virtual work over `A_S × [-h / 2, h / 2]`.**
Integrating the thickness interval integral of `\bar{S}^{αβ}(θ, ζ) δ\bar{E}_{αβ}(θ, ζ)` weighted
by `areaElement R_S θ` over a measurable parametric domain `A_S` yields `shellVirtualWork`. -/
theorem setIntegral_intervalIntegral_thickness_eq_shellVirtualWork
    (h μ ν : ℝ) {A_S : Set ℝ²} (hA : MeasurableSet A_S) (R_S r_S δu : ℝ² → ℝ³) :
    (∫ θ in A_S,
      (∫ ζ in (-h / 2)..(h / 2),
        ∑ α : Fin 2, ∑ β : Fin 2,
          (∑ γ : Fin 2, ∑ δ : Fin 2,
            shellConstitutiveTensor μ ν (invFirstFundForm R_S θ) α β γ δ *
              (shellMembraneStrain R_S r_S θ γ δ - ζ * shellBendingStrain R_S r_S θ γ δ)) *
            (shellMembraneStrainVariation r_S δu θ α β -
              ζ * shellBendingStrainVariation r_S δu θ α β)) * areaElement R_S θ) =
      shellVirtualWork h μ ν A_S R_S r_S δu := by
  rw [shellVirtualWork_def]
  refine MeasureTheory.setIntegral_congr_fun hA fun θ _ ↦ ?_
  rw [intervalIntegral_shellVirtualWork_thickness, shellVirtualWorkIntegrand_apply]

end ConstitutiveAndVariations

end Papers.arxiv_2602_24076
end
