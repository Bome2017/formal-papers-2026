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

public import Papers.arxiv_2602_24076.KirchhoffLoveShell

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Consistent Linearization of Kirchhoff–Love Shell Virtual Work

This module formalizes the consistent linearization of the Kirchhoff–Love thin-shell strain
variations, surface frame quantities, Christoffel symbols, and internal virtual work from
Appendix A of Borković, Gfrerer, and Sauer (`arXiv:2602.24076v1`) on genuine smooth surface
parametrizations `EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)`, proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2602_24076.deltaShellMembraneStrain`,
  `Papers.arxiv_2602_24076.hasDerivAt_deltaShellMembraneStrain`, and
  `Papers.arxiv_2602_24076.deltaShellMembraneStrain_symm`: linearized membrane strain variation
  `ΔδE_{αβ}`, curve derivative of `δE_{αβ}(r₀ + t • Δu, δu)` at `t = 0`, and `(δu, Δu)` symmetry.
* `Papers.arxiv_2602_24076.hasDerivAt_shellContravariantBasis`: consistent linearization `Δg^α`
  of the contravariant tangent basis vectors along `r₀ + t • Δu`.
* `Papers.arxiv_2602_24076.hasDerivAt_christoffelSecond`: consistent linearization `ΔΓ^γ_{αβ}`
  of the Christoffel symbols of the second kind via Gauss decomposition of `r_{0,αβ}`.
* `Papers.arxiv_2602_24076.deltaShellBendingStrain`,
  `Papers.arxiv_2602_24076.hasDerivAt_deltaShellBendingStrain`, and
  `Papers.arxiv_2602_24076.deltaShellBendingStrain_symm`: 5-term linearized bending strain
  variation `ΔδK_{αβ}`, curve derivative of `δK_{αβ}(r₀ + t • Δu, δu)` at `t = 0`, and exact
  symmetry in `(δu, Δu)`.
* `Papers.arxiv_2602_24076.shellMaterialStiffnessIntegrand`,
  `Papers.arxiv_2602_24076.shellGeometricStiffnessIntegrand`,
  `Papers.arxiv_2602_24076.shellTangentStiffnessIntegrand`,
  `Papers.arxiv_2602_24076.hasDerivAt_shellVirtualWorkIntegrand`,
  `Papers.arxiv_2602_24076.shellTangentStiffnessIntegrand_symm`, and
  `Papers.arxiv_2602_24076.shellTangentStiffness`: material and geometric (initial-stress)
  parts of the linearized shell virtual work, full product-rule derivative, exact `(δu, Δu)`
  symmetry, and 2D area-integrated tangent bilinear form over a parametric domain `A_S`.
* `Papers.arxiv_2602_24076.erratum_shellLinearization_geometricStiffness_ne_zero`: concrete
  prestressed stretched flat shell witness showing that the geometric stiffness term is nonzero
  while the material-only integrand vanishes.

## Source correspondence

* `beamshell03.tex`, Appendix A (`4192-4260`):
  - `4201-4204`: material stiffness part of `ΔδΠ_{S,str}`.
  - `4208-4210`: increment `ΔδE_{αβ}` of the membrane strain variation.
  - `4238-4241`: increment `Δg^α` of contravariant basis vectors.
  - `4245-4248`: increment `ΔΓ^γ_{αβ}` of Christoffel symbols.
  - `4252-4257`: 5-term increment `ΔδK_{αβ}` of the bending strain variation.

## Formalization Notes

* `beamshell03.tex`, Appendix A (`4201-4204`): the opening displayed equation for
  `ΔδΠ_{S,str}` writes only the material (constitutive) stiffness terms
  `h C^{αβνγ} ΔE_{νγ} δE_{αβ} + (h³ / 12) C^{αβνγ} ΔK_{νγ} δK_{αβ}` and omits writing the
  geometric (initial-stress) stiffness terms `N^{αβ} ΔδE_{αβ} + M^{αβ} ΔδK_{αβ}`, although lines
  `4208-4256` immediately derive `ΔδE_{αβ}` and `ΔδK_{αβ}` needed for those geometric terms. By
  the product rule on `(N^{αβ} δE_{αβ} + M^{αβ} δK_{αβ}) J_S`, the consistent linearization
  equals the sum of the material and geometric parts (`hasDerivAt_shellVirtualWorkIntegrand`). On
  a prestressed uniformly stretched flat shell with out-of-plane perturbation `δu = Δu`
  (`erratum_shellLinearization_geometricStiffness_ne_zero`), `ΔE = 0` and `ΔK = 0` while
  `N^{00} ΔδE_{00} ≠ 0`, so the full second variation strictly differs from the material-only
  expression.
* `beamshell03.tex`, Appendix A (`4216`): the intermediate expansion prints
  `+ ΔΓ^γ_{αβ} n · δu_{,γ}` instead of `- ΔΓ^γ_{αβ} n · δu_{,γ}`, whereas the final 5-term
  formula on lines `4254-4255` uses the accurate minus sign and matches
  `hasDerivAt_deltaShellBendingStrain` identically.
-/

@[expose] public section

open Function Matrix ParametricSurface WithLp
open scoped ContDiff Matrix RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2602_24076

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Linearization of membrane strain variation, contravariant basis, and Christoffel symbols -/

section KinematicsLinearization

/-- Linearized increment of the membrane strain variation:
`ΔδE_{αβ}(δu, Δu) = (1 / 2) (⟪Δu_{,α}, δu_{,β}⟫ + ⟪Δu_{,β}, δu_{,α}⟫)`. -/
def deltaShellMembraneStrain (δu Δu : ℝ² → ℝ³) (θ : ℝ²) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun α β ↦
    (1 / 2 : ℝ) *
      (inner ℝ (paramTangent Δu θ α) (paramTangent δu θ β) +
        inner ℝ (paramTangent Δu θ β) (paramTangent δu θ α))

theorem deltaShellMembraneStrain_def (δu Δu : ℝ² → ℝ³) (θ : ℝ²) :
    deltaShellMembraneStrain δu Δu θ =
      Matrix.of fun α β ↦
        (1 / 2 : ℝ) *
          (inner ℝ (paramTangent Δu θ α) (paramTangent δu θ β) +
            inner ℝ (paramTangent Δu θ β) (paramTangent δu θ α)) := rfl

@[simp, grind =]
theorem deltaShellMembraneStrain_apply (δu Δu : ℝ² → ℝ³) (θ : ℝ²) (α β : Fin 2) :
    deltaShellMembraneStrain δu Δu θ α β =
      (1 / 2 : ℝ) *
        (inner ℝ (paramTangent Δu θ α) (paramTangent δu θ β) +
          inner ℝ (paramTangent Δu θ β) (paramTangent δu θ α)) := rfl

/-- **Consistent linearization of the membrane strain variation (`ΔδE_{αβ}`).**
Along `r(t) = r₀ + t • Δu`, differentiating `δE_{αβ}(r(t), δu)` at `t = 0` yields
`deltaShellMembraneStrain δu Δu θ α β`. -/
theorem hasDerivAt_deltaShellMembraneStrain
    {r₀ δu Δu : ℝ² → ℝ³} {θ : ℝ²}
    (hr₀ : DifferentiableAt ℝ r₀ θ) (hΔu : DifferentiableAt ℝ Δu θ)
    (α β : Fin 2) :
    HasDerivAt
      (fun t : ℝ ↦ shellMembraneStrainVariation (fun q ↦ r₀ q + t • Δu q) δu θ α β)
      (deltaShellMembraneStrain δu Δu θ α β) (0 : ℝ) := by
  have hg : ∀ γ : Fin 2,
      HasDerivAt (fun t : ℝ ↦ paramTangent (fun q ↦ r₀ q + t • Δu q) θ γ)
        (paramTangent Δu θ γ) (0 : ℝ) := by
    intro γ
    have hfun : (fun t : ℝ ↦ paramTangent (fun q ↦ r₀ q + t • Δu q) θ γ) =
        fun t : ℝ ↦ paramTangent r₀ θ γ + t • paramTangent Δu θ γ :=
      funext fun t ↦ paramTangent_add_smul hr₀ hΔu t γ
    rw [hfun]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (paramTangent Δu θ γ)).const_add
      (paramTangent r₀ θ γ)
  have ha := (hg α).inner ℝ (hasDerivAt_const (0 : ℝ) (paramTangent δu θ β))
  have hb := (hg β).inner ℝ (hasDerivAt_const (0 : ℝ) (paramTangent δu θ α))
  simpa [shellMembraneStrainVariation_apply, deltaShellMembraneStrain_apply] using
    (ha.add hb).const_mul (1 / 2 : ℝ)

/-- Exact symmetry of `ΔδE_{αβ}` under exchanging `(δu, Δu)`. -/
theorem deltaShellMembraneStrain_symm (δu Δu : ℝ² → ℝ³) (θ : ℝ²) (α β : Fin 2) :
    deltaShellMembraneStrain δu Δu θ α β = deltaShellMembraneStrain Δu δu θ α β := by
  simp only [deltaShellMembraneStrain_apply]
  rw [real_inner_comm (paramTangent δu θ β) (paramTangent Δu θ α),
    real_inner_comm (paramTangent δu θ α) (paramTangent Δu θ β), add_comm]

/-- **Consistent linearization of the contravariant basis vectors (`Δg^α`).**
Along `r(t) = r₀ + t • Δu` at a regular point `normalCross r₀ θ ≠ 0`,
`d/dt|_{0} g^α(t) = ∑_β (g^{αβ} ⟪n, Δu_{,β}⟫) • n - ∑_β ⟪g^α, Δu_{,β}⟫ • g^β`. -/
theorem hasDerivAt_shellContravariantBasis
    {r₀ Δu : ℝ² → ℝ³} {θ : ℝ²}
    (hr₀ : DifferentiableAt ℝ r₀ θ) (hΔu : DifferentiableAt ℝ Δu θ)
    (hnc : normalCross r₀ θ ≠ 0) (α : Fin 2) :
    HasDerivAt (fun t : ℝ ↦ shellContravariantBasis (fun q ↦ r₀ q + t • Δu q) θ α)
      ((∑ β : Fin 2, (invFirstFundForm r₀ θ α β *
          inner ℝ (unitNormal r₀ θ) (paramTangent Δu θ β)) • unitNormal r₀ θ) -
        ∑ β : Fin 2, inner ℝ (shellContravariantBasis r₀ θ α) (paramTangent Δu θ β) •
          shellContravariantBasis r₀ θ β) (0 : ℝ) := by
  have hg : ∀ γ : Fin 2,
      HasDerivAt (fun t : ℝ ↦ paramTangent (fun q ↦ r₀ q + t • Δu q) θ γ)
        (paramTangent Δu θ γ) (0 : ℝ) := by
    intro γ
    have hfun : (fun t : ℝ ↦ paramTangent (fun q ↦ r₀ q + t • Δu q) θ γ) =
        fun t : ℝ ↦ paramTangent r₀ θ γ + t • paramTangent Δu θ γ :=
      funext fun t ↦ paramTangent_add_smul hr₀ hΔu t γ
    rw [hfun]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (paramTangent Δu θ γ)).const_add
      (paramTangent r₀ θ γ)
  have hI_entry : ∀ a b : Fin 2,
      HasDerivAt (fun t : ℝ ↦ firstFundForm (fun q ↦ r₀ q + t • Δu q) θ a b)
        (inner ℝ (paramTangent r₀ θ a) (paramTangent Δu θ b) +
          inner ℝ (paramTangent Δu θ a) (paramTangent r₀ θ b)) (0 : ℝ) := by
    intro a b
    have h := (hg a).inner ℝ (hg b)
    simpa only [firstFundForm_apply, zero_smul, add_zero] using h
  let I' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun a b ↦
    inner ℝ (paramTangent r₀ θ a) (paramTangent Δu θ b) +
      inner ℝ (paramTangent Δu θ a) (paramTangent r₀ θ b)
  have hdet0 : (firstFundForm (fun q ↦ r₀ q + (0 : ℝ) • Δu q) θ).det ≠ 0 := by
    simpa only [zero_smul, add_zero] using ((firstFundForm_det_pos_iff r₀ θ).mpr hnc).ne'
  have hinv_mat := hasDerivAt_matrix_inv_of_entrywise hI_entry hdet0
  have hinv_entry : ∀ β : Fin 2,
      HasDerivAt (fun t : ℝ ↦ invFirstFundForm (fun q ↦ r₀ q + t • Δu q) θ α β)
        (-∑ a : Fin 2, ∑ b : Fin 2,
          invFirstFundForm r₀ θ α a * I' a b * invFirstFundForm r₀ θ b β) (0 : ℝ) := by
    intro β
    have h := (hasDerivAt_matrix_iff_entrywise.mp hinv_mat) α β
    refine h.congr_deriv ?_
    simp only [zero_smul, add_zero, ← invFirstFundForm_def]
    change (((-invFirstFundForm r₀ θ) * I') * invFirstFundForm r₀ θ) α β = _
    simp only [Matrix.neg_mul, Matrix.mul_apply, Matrix.neg_apply, Fin.sum_univ_two]
    dsimp only [I', Matrix.of_apply]
    ring
  have hprod : ∀ β : Fin 2,
      HasDerivAt
        (fun t : ℝ ↦ invFirstFundForm (fun q ↦ r₀ q + t • Δu q) θ α β •
          paramTangent (fun q ↦ r₀ q + t • Δu q) θ β)
        (invFirstFundForm r₀ θ α β • paramTangent Δu θ β +
          (-∑ a : Fin 2, ∑ b : Fin 2,
              invFirstFundForm r₀ θ α a * I' a b * invFirstFundForm r₀ θ b β) •
            paramTangent r₀ θ β) (0 : ℝ) := fun β ↦ by
    refine ((hinv_entry β).smul (hg β)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
    simp only [zero_smul, add_zero]
  have hsum : HasDerivAt
      (fun t : ℝ ↦ shellContravariantBasis (fun q ↦ r₀ q + t • Δu q) θ α) _ (0 : ℝ) :=
    (HasDerivAt.fun_sum (u := Finset.univ) fun β _ ↦ hprod β).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ (shellContravariantBasis_def _ θ α).symm)
  refine hsum.congr_deriv ?_
  have hsplit_Δu : ∀ β : Fin 2,
      paramTangent Δu θ β =
        (∑ γ : Fin 2, inner ℝ (paramTangent r₀ θ γ) (paramTangent Δu θ β) •
          shellContravariantBasis r₀ θ γ) +
          inner ℝ (unitNormal r₀ θ) (paramTangent Δu θ β) • unitNormal r₀ θ := fun β ↦
    eq_sum_shellContravariantBasis_inner_paramTangent_add_unitNormal hnc (paramTangent Δu θ β)
  conv_lhs =>
    arg 2; ext β; arg 1; arg 2; rw [hsplit_Δu β]
  have hc00 := real_inner_comm (paramTangent Δu θ 0) (paramTangent r₀ θ 0)
  have hc01 := real_inner_comm (paramTangent Δu θ 0) (paramTangent r₀ θ 1)
  have hc10 := real_inner_comm (paramTangent Δu θ 1) (paramTangent r₀ θ 0)
  have hc11 := real_inner_comm (paramTangent Δu θ 1) (paramTangent r₀ θ 1)
  ext k
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    Fin.sum_univ_two, shellContravariantBasis_def, inner_add_left,
    real_inner_smul_left, I', Matrix.of_apply, smul_eq_mul, hc00, hc01, hc10, hc11]
  ring

/-- **Consistent linearization of Christoffel symbols of the second kind (`ΔΓ^γ_{αβ}`).**
Along `r(t) = r₀ + t • Δu` at a `C²` regular point `normalCross r₀ θ ≠ 0`,
`d/dt|_{0} Γ^γ_{αβ}(t) = ⟪g^γ, Δu_{,αβ}⟫ +
  ∑_δ (b_{αβ} g^{γδ} ⟪n, Δu_{,δ}⟫ - Γ^δ_{αβ} ⟪g^γ, Δu_{,δ}⟫)`. -/
theorem hasDerivAt_christoffelSecond
    {r₀ Δu : ℝ² → ℝ³} {θ : ℝ²}
    (hr₀ : ContDiffAt ℝ 2 r₀ θ) (hΔu : ContDiffAt ℝ 2 Δu θ)
    (hnc : normalCross r₀ θ ≠ 0) (γ α β : Fin 2) :
    HasDerivAt (fun t : ℝ ↦ christoffelSecond (fun q ↦ r₀ q + t • Δu q) θ γ α β)
      (inner ℝ (shellContravariantBasis r₀ θ γ) (paramSecondDeriv Δu θ α β) +
        ∑ δ : Fin 2,
          (secondFundFormMat r₀ θ α β * invFirstFundForm r₀ θ γ δ *
              inner ℝ (unitNormal r₀ θ) (paramTangent Δu θ δ) -
            christoffelSecond r₀ θ δ α β *
              inner ℝ (shellContravariantBasis r₀ θ γ) (paramTangent Δu θ δ))) (0 : ℝ) := by
  have hr₀1 : DifferentiableAt ℝ r₀ θ := hr₀.differentiableAt (by norm_num)
  have hΔu1 : DifferentiableAt ℝ Δu θ := hΔu.differentiableAt (by norm_num)
  have h2 : HasDerivAt (fun t : ℝ ↦ paramSecondDeriv (fun q ↦ r₀ q + t • Δu q) θ α β)
      (paramSecondDeriv Δu θ α β) (0 : ℝ) := by
    have hfun : (fun t : ℝ ↦ paramSecondDeriv (fun q ↦ r₀ q + t • Δu q) θ α β) =
        fun t : ℝ ↦ paramSecondDeriv r₀ θ α β + t • paramSecondDeriv Δu θ α β :=
      funext fun t ↦ paramSecondDeriv_add_smul hr₀ hΔu t α β
    rw [hfun]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (paramSecondDeriv Δu θ α β)).const_add
      (paramSecondDeriv r₀ θ α β)
  have hgγ := hasDerivAt_shellContravariantBasis hr₀1 hΔu1 hnc γ
  have hinner := h2.inner ℝ hgγ
  have hfn : (fun t : ℝ ↦ inner ℝ (paramSecondDeriv (fun q ↦ r₀ q + t • Δu q) θ α β)
        (shellContravariantBasis (fun q ↦ r₀ q + t • Δu q) θ γ)) =
      fun t : ℝ ↦ christoffelSecond (fun q ↦ r₀ q + t • Δu q) θ γ α β := by
    funext t
    rw [christoffelSecond_def, shellContravariantBasis_def, inner_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [christoffelFirst_def, real_inner_smul_right]
  rw [hfn] at hinner
  refine hinner.congr_deriv ?_
  simp only [zero_smul, add_zero]
  change inner ℝ (paramSecondDeriv r₀ θ α β) _ +
      inner ℝ (paramSecondDeriv Δu θ α β) (shellContravariantBasis r₀ θ γ) = _
  rw [add_comm, real_inner_comm (shellContravariantBasis r₀ θ γ) (paramSecondDeriv Δu θ α β)]
  congr 1
  rw [paramSecondDeriv_eq_sum_christoffel_add_secondFundForm hnc α β, inner_sub_right]
  have hpart1 :
      inner ℝ
        ((∑ k : Fin 2, christoffelSecond r₀ θ k α β • paramTangent r₀ θ k) +
          secondFundFormMat r₀ θ α β • unitNormal r₀ θ)
        (∑ δ : Fin 2, (invFirstFundForm r₀ θ γ δ *
          inner ℝ (unitNormal r₀ θ) (paramTangent Δu θ δ)) • unitNormal r₀ θ) =
      ∑ δ : Fin 2, secondFundFormMat r₀ θ α β * invFirstFundForm r₀ θ γ δ *
        inner ℝ (unitNormal r₀ θ) (paramTangent Δu θ δ) := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    rw [real_inner_smul_right, inner_add_left, sum_inner, real_inner_smul_left,
      inner_self_unitNormal_of_ne_zero hnc]
    have hzero : (∑ k : Fin 2,
        inner ℝ (christoffelSecond r₀ θ k α β • paramTangent r₀ θ k) (unitNormal r₀ θ)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [real_inner_smul_left, inner_paramTangent_unitNormal, mul_zero]
    rw [hzero, zero_add]
    ring
  have hpart2 :
      inner ℝ
        ((∑ k : Fin 2, christoffelSecond r₀ θ k α β • paramTangent r₀ θ k) +
          secondFundFormMat r₀ θ α β • unitNormal r₀ θ)
        (∑ δ : Fin 2, inner ℝ (shellContravariantBasis r₀ θ γ) (paramTangent Δu θ δ) •
          shellContravariantBasis r₀ θ δ) =
      ∑ δ : Fin 2, christoffelSecond r₀ θ δ α β *
        inner ℝ (shellContravariantBasis r₀ θ γ) (paramTangent Δu θ δ) := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    rw [real_inner_smul_right, inner_add_left, sum_inner, real_inner_smul_left,
      inner_unitNormal_shellContravariantBasis, mul_zero, add_zero]
    have hsum : (∑ k : Fin 2,
        inner ℝ (christoffelSecond r₀ θ k α β • paramTangent r₀ θ k)
          (shellContravariantBasis r₀ θ δ)) = christoffelSecond r₀ θ δ α β := by
      have hterm : ∀ k : Fin 2,
          inner ℝ (christoffelSecond r₀ θ k α β • paramTangent r₀ θ k)
            (shellContravariantBasis r₀ θ δ) =
            christoffelSecond r₀ θ k α β * (if k = δ then 1 else 0) := by
        intro k
        rw [real_inner_smul_left, inner_paramTangent_shellContravariantBasis hnc k δ]
      simp_rw [hterm]
      simp
    rw [hsum, mul_comm]
  rw [hpart1, hpart2, ← Finset.sum_sub_distrib]

end KinematicsLinearization

/-! ### Linearization of bending strain variation and exact symmetry -/

section BendingLinearization

/-- Five-term linearized increment `ΔδK_{αβ}(r₀, δu, Δu)` of the bending strain variation. -/
def deltaShellBendingStrain (r₀ δu Δu : ℝ² → ℝ³) (θ : ℝ²) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun α β ↦
    (-∑ δ : Fin 2,
        inner ℝ (paramSecondDeriv δu θ α β) (shellContravariantBasis r₀ θ δ) *
          inner ℝ (unitNormal r₀ θ) (paramTangent Δu θ δ)) -
      (∑ δ : Fin 2,
        inner ℝ (paramTangent δu θ δ) (unitNormal r₀ θ) *
          inner ℝ (shellContravariantBasis r₀ θ δ) (paramSecondDeriv Δu θ α β)) -
      (∑ γ : Fin 2, ∑ δ : Fin 2,
        secondFundFormMat r₀ θ α β * invFirstFundForm r₀ θ γ δ *
          inner ℝ (paramTangent δu θ γ) (unitNormal r₀ θ) *
          inner ℝ (unitNormal r₀ θ) (paramTangent Δu θ δ)) +
      (∑ γ : Fin 2, ∑ δ : Fin 2,
        christoffelSecond r₀ θ γ α β *
          inner ℝ (paramTangent δu θ γ) (shellContravariantBasis r₀ θ δ) *
          inner ℝ (unitNormal r₀ θ) (paramTangent Δu θ δ)) +
      (∑ γ : Fin 2, ∑ δ : Fin 2,
        christoffelSecond r₀ θ δ α β *
          inner ℝ (paramTangent δu θ γ) (unitNormal r₀ θ) *
          inner ℝ (shellContravariantBasis r₀ θ γ) (paramTangent Δu θ δ))

theorem deltaShellBendingStrain_def (r₀ δu Δu : ℝ² → ℝ³) (θ : ℝ²) :
    deltaShellBendingStrain r₀ δu Δu θ =
      Matrix.of fun α β ↦
        (-∑ δ : Fin 2,
            inner ℝ (paramSecondDeriv δu θ α β) (shellContravariantBasis r₀ θ δ) *
              inner ℝ (unitNormal r₀ θ) (paramTangent Δu θ δ)) -
          (∑ δ : Fin 2,
            inner ℝ (paramTangent δu θ δ) (unitNormal r₀ θ) *
              inner ℝ (shellContravariantBasis r₀ θ δ) (paramSecondDeriv Δu θ α β)) -
          (∑ γ : Fin 2, ∑ δ : Fin 2,
            secondFundFormMat r₀ θ α β * invFirstFundForm r₀ θ γ δ *
              inner ℝ (paramTangent δu θ γ) (unitNormal r₀ θ) *
              inner ℝ (unitNormal r₀ θ) (paramTangent Δu θ δ)) +
          (∑ γ : Fin 2, ∑ δ : Fin 2,
            christoffelSecond r₀ θ γ α β *
              inner ℝ (paramTangent δu θ γ) (shellContravariantBasis r₀ θ δ) *
              inner ℝ (unitNormal r₀ θ) (paramTangent Δu θ δ)) +
          (∑ γ : Fin 2, ∑ δ : Fin 2,
            christoffelSecond r₀ θ δ α β *
              inner ℝ (paramTangent δu θ γ) (unitNormal r₀ θ) *
              inner ℝ (shellContravariantBasis r₀ θ γ) (paramTangent Δu θ δ)) := rfl

@[simp, grind =]
theorem deltaShellBendingStrain_apply (r₀ δu Δu : ℝ² → ℝ³) (θ : ℝ²) (α β : Fin 2) :
    deltaShellBendingStrain r₀ δu Δu θ α β =
      (-∑ δ : Fin 2,
          inner ℝ (paramSecondDeriv δu θ α β) (shellContravariantBasis r₀ θ δ) *
            inner ℝ (unitNormal r₀ θ) (paramTangent Δu θ δ)) -
        (∑ δ : Fin 2,
          inner ℝ (paramTangent δu θ δ) (unitNormal r₀ θ) *
            inner ℝ (shellContravariantBasis r₀ θ δ) (paramSecondDeriv Δu θ α β)) -
        (∑ γ : Fin 2, ∑ δ : Fin 2,
          secondFundFormMat r₀ θ α β * invFirstFundForm r₀ θ γ δ *
            inner ℝ (paramTangent δu θ γ) (unitNormal r₀ θ) *
            inner ℝ (unitNormal r₀ θ) (paramTangent Δu θ δ)) +
        (∑ γ : Fin 2, ∑ δ : Fin 2,
          christoffelSecond r₀ θ γ α β *
            inner ℝ (paramTangent δu θ γ) (shellContravariantBasis r₀ θ δ) *
            inner ℝ (unitNormal r₀ θ) (paramTangent Δu θ δ)) +
        (∑ γ : Fin 2, ∑ δ : Fin 2,
          christoffelSecond r₀ θ δ α β *
            inner ℝ (paramTangent δu θ γ) (unitNormal r₀ θ) *
            inner ℝ (shellContravariantBasis r₀ θ γ) (paramTangent Δu θ δ)) := rfl

/-- **Consistent linearization of the bending strain variation (`ΔδK_{αβ}`).**
Along `r(t) = r₀ + t • Δu` at a `C²` regular point `normalCross r₀ θ ≠ 0`, differentiating
`δK_{αβ}(r(t), δu) = ⟪n(t), δu_{,αβ} - ∑_γ Γ^γ_{αβ}(t) • δu_{,γ}⟫` at `t = 0` yields the exact
5-term expression `deltaShellBendingStrain r₀ δu Δu θ α β`. -/
theorem hasDerivAt_deltaShellBendingStrain
    {r₀ δu Δu : ℝ² → ℝ³} {θ : ℝ²}
    (hr₀ : ContDiffAt ℝ 2 r₀ θ) (hΔu : ContDiffAt ℝ 2 Δu θ)
    (hnc : normalCross r₀ θ ≠ 0) (α β : Fin 2) :
    HasDerivAt
      (fun t : ℝ ↦ shellBendingStrainVariation (fun q ↦ r₀ q + t • Δu q) δu θ α β)
      (deltaShellBendingStrain r₀ δu Δu θ α β) (0 : ℝ) := by
  have hr₀1 : DifferentiableAt ℝ r₀ θ := hr₀.differentiableAt (by norm_num)
  have hΔu1 : DifferentiableAt ℝ Δu θ := hΔu.differentiableAt (by norm_num)
  have hN := hasDerivAt_shellUnitNormal_variation hr₀1 hΔu1 hnc
  let dΓ : Fin 2 → ℝ := fun γ ↦
    inner ℝ (shellContravariantBasis r₀ θ γ) (paramSecondDeriv Δu θ α β) +
      ∑ δ : Fin 2,
        (secondFundFormMat r₀ θ α β * invFirstFundForm r₀ θ γ δ *
            inner ℝ (unitNormal r₀ θ) (paramTangent Δu θ δ) -
          christoffelSecond r₀ θ δ α β *
            inner ℝ (shellContravariantBasis r₀ θ γ) (paramTangent Δu θ δ))
  have hΓ : ∀ γ : Fin 2,
      HasDerivAt (fun t : ℝ ↦ christoffelSecond (fun q ↦ r₀ q + t • Δu q) θ γ α β)
        (dΓ γ) (0 : ℝ) :=
    fun γ ↦ hasDerivAt_christoffelSecond hr₀ hΔu hnc γ α β
  have hV : HasDerivAt
      (fun t : ℝ ↦ paramSecondDeriv δu θ α β -
        ∑ γ : Fin 2, christoffelSecond (fun q ↦ r₀ q + t • Δu q) θ γ α β • paramTangent δu θ γ)
      (-∑ γ : Fin 2, dΓ γ • paramTangent δu θ γ) (0 : ℝ) := by
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun γ _ ↦
      (hΓ γ).smul_const (paramTangent δu θ γ)
    exact ((hasDerivAt_const (0 : ℝ) (paramSecondDeriv δu θ α β)).sub hsum).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (zero_sub _)
  have hd := (hN.inner ℝ hV).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine hd.congr_deriv ?_
  simp only [zero_smul, add_zero]
  change inner ℝ (unitNormal r₀ θ) (-∑ γ : Fin 2, dΓ γ • paramTangent δu θ γ) +
      inner ℝ (-∑ δ : Fin 2, inner ℝ (unitNormal r₀ θ) (paramTangent Δu θ δ) •
        shellContravariantBasis r₀ θ δ)
        (paramSecondDeriv δu θ α β -
          ∑ γ : Fin 2, christoffelSecond r₀ θ γ α β • paramTangent δu θ γ) = _
  have hA :
      inner ℝ
        (-∑ δ : Fin 2, inner ℝ (unitNormal r₀ θ) (paramTangent Δu θ δ) •
          shellContravariantBasis r₀ θ δ)
        (paramSecondDeriv δu θ α β -
          ∑ γ : Fin 2, christoffelSecond r₀ θ γ α β • paramTangent δu θ γ) =
      (-∑ δ : Fin 2,
          inner ℝ (paramSecondDeriv δu θ α β) (shellContravariantBasis r₀ θ δ) *
            inner ℝ (unitNormal r₀ θ) (paramTangent Δu θ δ)) +
        ∑ γ : Fin 2, ∑ δ : Fin 2,
          christoffelSecond r₀ θ γ α β *
            inner ℝ (paramTangent δu θ γ) (shellContravariantBasis r₀ θ δ) *
            inner ℝ (unitNormal r₀ θ) (paramTangent Δu θ δ) := by
    rw [inner_neg_left, inner_sub_right, sum_inner, inner_sum]
    simp_rw [sum_inner, real_inner_smul_left, real_inner_smul_right]
    rw [neg_sub, sub_eq_neg_add]
    congr 1
    · rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun δ _ ↦ ?_
      rw [real_inner_comm (paramSecondDeriv δu θ α β) (shellContravariantBasis r₀ θ δ), mul_comm]
    · refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦ ?_
      rw [real_inner_comm (paramTangent δu θ γ) (shellContravariantBasis r₀ θ δ)]
      ring
  have hB :
      inner ℝ (unitNormal r₀ θ) (-∑ γ : Fin 2, dΓ γ • paramTangent δu θ γ) =
      -(∑ δ : Fin 2,
          inner ℝ (paramTangent δu θ δ) (unitNormal r₀ θ) *
            inner ℝ (shellContravariantBasis r₀ θ δ) (paramSecondDeriv Δu θ α β)) -
        (∑ γ : Fin 2, ∑ δ : Fin 2,
          secondFundFormMat r₀ θ α β * invFirstFundForm r₀ θ γ δ *
            inner ℝ (paramTangent δu θ γ) (unitNormal r₀ θ) *
            inner ℝ (unitNormal r₀ θ) (paramTangent Δu θ δ)) +
        ∑ γ : Fin 2, ∑ δ : Fin 2,
          christoffelSecond r₀ θ δ α β *
            inner ℝ (paramTangent δu θ γ) (unitNormal r₀ θ) *
            inner ℝ (shellContravariantBasis r₀ θ γ) (paramTangent Δu θ δ) := by
    rw [inner_neg_right, inner_sum]
    simp_rw [real_inner_smul_right, real_inner_comm (paramTangent δu θ _) (unitNormal r₀ θ), dΓ,
      add_mul, Finset.sum_add_distrib, Finset.sum_mul, sub_mul, Finset.sum_sub_distrib]
    have hmul : ∀ γ : Fin 2,
        (inner ℝ (shellContravariantBasis r₀ θ γ) (paramSecondDeriv Δu θ α β) *
          inner ℝ (paramTangent δu θ γ) (unitNormal r₀ θ)) =
        inner ℝ (paramTangent δu θ γ) (unitNormal r₀ θ) *
          inner ℝ (shellContravariantBasis r₀ θ γ) (paramSecondDeriv Δu θ α β) :=
      fun _ ↦ mul_comm _ _
    simp_rw [hmul, neg_add_rev, neg_sub]
    have hmid : (∑ x : Fin 2, ∑ x_1 : Fin 2,
        secondFundFormMat r₀ θ α β * invFirstFundForm r₀ θ x x_1 *
          inner ℝ (unitNormal r₀ θ) (paramTangent Δu θ x_1) *
          inner ℝ (paramTangent δu θ x) (unitNormal r₀ θ)) =
        ∑ γ : Fin 2, ∑ δ : Fin 2,
          secondFundFormMat r₀ θ α β * invFirstFundForm r₀ θ γ δ *
            inner ℝ (paramTangent δu θ γ) (unitNormal r₀ θ) *
            inner ℝ (unitNormal r₀ θ) (paramTangent Δu θ δ) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hlast : (∑ x : Fin 2, ∑ x_1 : Fin 2,
        christoffelSecond r₀ θ x_1 α β *
          inner ℝ (shellContravariantBasis r₀ θ x) (paramTangent Δu θ x_1) *
          inner ℝ (paramTangent δu θ x) (unitNormal r₀ θ)) =
        ∑ γ : Fin 2, ∑ δ : Fin 2,
          christoffelSecond r₀ θ δ α β *
            inner ℝ (paramTangent δu θ γ) (unitNormal r₀ θ) *
            inner ℝ (shellContravariantBasis r₀ θ γ) (paramTangent Δu θ δ) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmid, hlast]
    ring
  rw [hA, hB, deltaShellBendingStrain_apply]
  ring

/-- **Exact symmetry of `ΔδK_{αβ}`** under exchanging `(δu, Δu)`. -/
theorem deltaShellBendingStrain_symm (r₀ δu Δu : ℝ² → ℝ³) (θ : ℝ²) (α β : Fin 2) :
    deltaShellBendingStrain r₀ δu Δu θ α β = deltaShellBendingStrain r₀ Δu δu θ α β := by
  simp only [deltaShellBendingStrain_apply]
  have h12 :
      (∑ δ : Fin 2,
        inner ℝ (paramSecondDeriv δu θ α β) (shellContravariantBasis r₀ θ δ) *
          inner ℝ (unitNormal r₀ θ) (paramTangent Δu θ δ)) =
      ∑ δ : Fin 2,
        inner ℝ (paramTangent Δu θ δ) (unitNormal r₀ θ) *
          inner ℝ (shellContravariantBasis r₀ θ δ) (paramSecondDeriv δu θ α β) := by
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    rw [real_inner_comm (shellContravariantBasis r₀ θ δ) (paramSecondDeriv δu θ α β),
      real_inner_comm (paramTangent Δu θ δ) (unitNormal r₀ θ), mul_comm]
  have h21 :
      (∑ δ : Fin 2,
        inner ℝ (paramTangent δu θ δ) (unitNormal r₀ θ) *
          inner ℝ (shellContravariantBasis r₀ θ δ) (paramSecondDeriv Δu θ α β)) =
      ∑ δ : Fin 2,
        inner ℝ (paramSecondDeriv Δu θ α β) (shellContravariantBasis r₀ θ δ) *
          inner ℝ (unitNormal r₀ θ) (paramTangent δu θ δ) := by
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    rw [real_inner_comm (unitNormal r₀ θ) (paramTangent δu θ δ),
      real_inner_comm (paramSecondDeriv Δu θ α β) (shellContravariantBasis r₀ θ δ), mul_comm]
  have h3 :
      (∑ γ : Fin 2, ∑ δ : Fin 2,
        secondFundFormMat r₀ θ α β * invFirstFundForm r₀ θ γ δ *
          inner ℝ (paramTangent δu θ γ) (unitNormal r₀ θ) *
          inner ℝ (unitNormal r₀ θ) (paramTangent Δu θ δ)) =
      ∑ γ : Fin 2, ∑ δ : Fin 2,
        secondFundFormMat r₀ θ α β * invFirstFundForm r₀ θ γ δ *
          inner ℝ (paramTangent Δu θ γ) (unitNormal r₀ θ) *
          inner ℝ (unitNormal r₀ θ) (paramTangent δu θ δ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦ ?_
    have hsym : invFirstFundForm r₀ θ δ γ = invFirstFundForm r₀ θ γ δ :=
      (invFirstFundForm_isSymm r₀ θ).apply γ δ
    rw [hsym, real_inner_comm (unitNormal r₀ θ) (paramTangent δu θ δ),
      real_inner_comm (paramTangent Δu θ γ) (unitNormal r₀ θ)]
    ring
  have h45 :
      (∑ γ : Fin 2, ∑ δ : Fin 2,
        christoffelSecond r₀ θ γ α β *
          inner ℝ (paramTangent δu θ γ) (shellContravariantBasis r₀ θ δ) *
          inner ℝ (unitNormal r₀ θ) (paramTangent Δu θ δ)) =
      ∑ γ : Fin 2, ∑ δ : Fin 2,
        christoffelSecond r₀ θ δ α β *
          inner ℝ (paramTangent Δu θ γ) (unitNormal r₀ θ) *
          inner ℝ (shellContravariantBasis r₀ θ γ) (paramTangent δu θ δ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦ ?_
    rw [real_inner_comm (shellContravariantBasis r₀ θ γ) (paramTangent δu θ δ),
      real_inner_comm (paramTangent Δu θ γ) (unitNormal r₀ θ)]
    ring
  have h54 :
      (∑ γ : Fin 2, ∑ δ : Fin 2,
        christoffelSecond r₀ θ δ α β *
          inner ℝ (paramTangent δu θ γ) (unitNormal r₀ θ) *
          inner ℝ (shellContravariantBasis r₀ θ γ) (paramTangent Δu θ δ)) =
      ∑ γ : Fin 2, ∑ δ : Fin 2,
        christoffelSecond r₀ θ γ α β *
          inner ℝ (paramTangent Δu θ γ) (shellContravariantBasis r₀ θ δ) *
          inner ℝ (unitNormal r₀ θ) (paramTangent δu θ δ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦ ?_
    rw [real_inner_comm (unitNormal r₀ θ) (paramTangent δu θ δ),
      real_inner_comm (paramTangent Δu θ γ) (shellContravariantBasis r₀ θ δ)]
    ring
  rw [h12, h21, h3, h45, h54]
  ring

end BendingLinearization

/-! ### Consistent linearization of the shell virtual work and prestressed counterexample -/

section VirtualWorkLinearization

/-- Material (constitutive) stiffness part of the linearized shell virtual work integrand:
`(∑_{α,β,ν,γ} (h C^{αβνγ} ΔE_{νγ} δE_{αβ} + (h³ / 12) C^{αβνγ} ΔK_{νγ} δK_{αβ})) J_S`. -/
def shellMaterialStiffnessIntegrand (h : ℝ) (C : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ)
    (R_S r₀ δu Δu : ℝ² → ℝ³) (θ : ℝ²) : ℝ :=
  (∑ α : Fin 2, ∑ β : Fin 2, ∑ ν : Fin 2, ∑ γ : Fin 2,
    (h * C α β ν γ *
        shellMembraneStrainVariation r₀ Δu θ ν γ *
        shellMembraneStrainVariation r₀ δu θ α β +
      (h ^ 3 / 12 : ℝ) * C α β ν γ *
        shellBendingStrainVariation r₀ Δu θ ν γ *
        shellBendingStrainVariation r₀ δu θ α β)) *
    areaElement R_S θ

theorem shellMaterialStiffnessIntegrand_def (h : ℝ) (C : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ)
    (R_S r₀ δu Δu : ℝ² → ℝ³) (θ : ℝ²) :
    shellMaterialStiffnessIntegrand h C R_S r₀ δu Δu θ =
      (∑ α : Fin 2, ∑ β : Fin 2, ∑ ν : Fin 2, ∑ γ : Fin 2,
        (h * C α β ν γ *
            shellMembraneStrainVariation r₀ Δu θ ν γ *
            shellMembraneStrainVariation r₀ δu θ α β +
          (h ^ 3 / 12 : ℝ) * C α β ν γ *
            shellBendingStrainVariation r₀ Δu θ ν γ *
            shellBendingStrainVariation r₀ δu θ α β)) *
        areaElement R_S θ := rfl

@[simp, grind =]
theorem shellMaterialStiffnessIntegrand_apply (h : ℝ) (C : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ)
    (R_S r₀ δu Δu : ℝ² → ℝ³) (θ : ℝ²) :
    shellMaterialStiffnessIntegrand h C R_S r₀ δu Δu θ =
      (∑ α : Fin 2, ∑ β : Fin 2, ∑ ν : Fin 2, ∑ γ : Fin 2,
        (h * C α β ν γ *
            shellMembraneStrainVariation r₀ Δu θ ν γ *
            shellMembraneStrainVariation r₀ δu θ α β +
          (h ^ 3 / 12 : ℝ) * C α β ν γ *
            shellBendingStrainVariation r₀ Δu θ ν γ *
            shellBendingStrainVariation r₀ δu θ α β)) *
        areaElement R_S θ := rfl

/-- Geometric (initial-stress) stiffness part of the linearized shell virtual work integrand:
`(∑_{α,β} (N^{αβ} ΔδE_{αβ} + M^{αβ} ΔδK_{αβ})) J_S`. -/
def shellGeometricStiffnessIntegrand (h : ℝ) (C : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ)
    (R_S r₀ δu Δu : ℝ² → ℝ³) (θ : ℝ²) : ℝ :=
  (∑ α : Fin 2, ∑ β : Fin 2,
    (shellMembraneForce h C (shellMembraneStrain R_S r₀ θ) α β *
        deltaShellMembraneStrain δu Δu θ α β +
      shellBendingMoment h C (shellBendingStrain R_S r₀ θ) α β *
        deltaShellBendingStrain r₀ δu Δu θ α β)) *
    areaElement R_S θ

theorem shellGeometricStiffnessIntegrand_def (h : ℝ) (C : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ)
    (R_S r₀ δu Δu : ℝ² → ℝ³) (θ : ℝ²) :
    shellGeometricStiffnessIntegrand h C R_S r₀ δu Δu θ =
      (∑ α : Fin 2, ∑ β : Fin 2,
        (shellMembraneForce h C (shellMembraneStrain R_S r₀ θ) α β *
            deltaShellMembraneStrain δu Δu θ α β +
          shellBendingMoment h C (shellBendingStrain R_S r₀ θ) α β *
            deltaShellBendingStrain r₀ δu Δu θ α β)) *
        areaElement R_S θ := rfl

@[simp, grind =]
theorem shellGeometricStiffnessIntegrand_apply (h : ℝ) (C : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ)
    (R_S r₀ δu Δu : ℝ² → ℝ³) (θ : ℝ²) :
    shellGeometricStiffnessIntegrand h C R_S r₀ δu Δu θ =
      (∑ α : Fin 2, ∑ β : Fin 2,
        (shellMembraneForce h C (shellMembraneStrain R_S r₀ θ) α β *
            deltaShellMembraneStrain δu Δu θ α β +
          shellBendingMoment h C (shellBendingStrain R_S r₀ θ) α β *
            deltaShellBendingStrain r₀ δu Δu θ α β)) *
        areaElement R_S θ := rfl

/-- Full consistent tangent stiffness integrand (sum of material and geometric parts). -/
def shellTangentStiffnessIntegrand (h : ℝ) (C : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ)
    (R_S r₀ δu Δu : ℝ² → ℝ³) (θ : ℝ²) : ℝ :=
  shellMaterialStiffnessIntegrand h C R_S r₀ δu Δu θ +
    shellGeometricStiffnessIntegrand h C R_S r₀ δu Δu θ

theorem shellTangentStiffnessIntegrand_def (h : ℝ) (C : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ)
    (R_S r₀ δu Δu : ℝ² → ℝ³) (θ : ℝ²) :
    shellTangentStiffnessIntegrand h C R_S r₀ δu Δu θ =
      shellMaterialStiffnessIntegrand h C R_S r₀ δu Δu θ +
        shellGeometricStiffnessIntegrand h C R_S r₀ δu Δu θ := rfl

@[simp, grind =]
theorem shellTangentStiffnessIntegrand_apply (h : ℝ) (C : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ)
    (R_S r₀ δu Δu : ℝ² → ℝ³) (θ : ℝ²) :
    shellTangentStiffnessIntegrand h C R_S r₀ δu Δu θ =
      shellMaterialStiffnessIntegrand h C R_S r₀ δu Δu θ +
        shellGeometricStiffnessIntegrand h C R_S r₀ δu Δu θ := rfl

/-- **Full consistent linearization of the Kirchhoff–Love shell virtual work integrand.**
Along `r(t) = r₀ + t • Δu` at a `C²` regular point `normalCross r₀ θ ≠ 0`, differentiating
`shellVirtualWorkIntegrand h C R_S (r(t)) δu θ` at `t = 0` via the product rule yields the sum of
`shellMaterialStiffnessIntegrand` and `shellGeometricStiffnessIntegrand`. -/
theorem hasDerivAt_shellVirtualWorkIntegrand
    (h : ℝ) (C : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ)
    (R_S : ℝ² → ℝ³) {r₀ δu Δu : ℝ² → ℝ³} {θ : ℝ²}
    (hr₀ : ContDiffAt ℝ 2 r₀ θ) (hΔu : ContDiffAt ℝ 2 Δu θ)
    (hnc : normalCross r₀ θ ≠ 0) :
    HasDerivAt
      (fun t : ℝ ↦
        shellVirtualWorkIntegrand h C R_S (fun q ↦ r₀ q + t • Δu q) δu θ)
      (shellTangentStiffnessIntegrand h C R_S r₀ δu Δu θ) (0 : ℝ) := by
  have hr₀1 : DifferentiableAt ℝ r₀ θ := hr₀.differentiableAt (by norm_num)
  have hΔu1 : DifferentiableAt ℝ Δu θ := hΔu.differentiableAt (by norm_num)
  have hE : ∀ ν γ : Fin 2,
      HasDerivAt (fun t : ℝ ↦ shellMembraneStrain R_S (fun q ↦ r₀ q + t • Δu q) θ ν γ)
        (shellMembraneStrainVariation r₀ Δu θ ν γ) (0 : ℝ) :=
    fun ν γ ↦ hasDerivAt_shellMembraneStrain hr₀1 hΔu1 ν γ
  have hK : ∀ ν γ : Fin 2,
      HasDerivAt (fun t : ℝ ↦ shellBendingStrain R_S (fun q ↦ r₀ q + t • Δu q) θ ν γ)
        (shellBendingStrainVariation r₀ Δu θ ν γ) (0 : ℝ) :=
    fun ν γ ↦ hasDerivAt_shellBendingStrain hr₀ hΔu hnc ν γ
  have hN : ∀ α β : Fin 2,
      HasDerivAt
        (fun t : ℝ ↦
          shellMembraneForce h C (shellMembraneStrain R_S (fun q ↦ r₀ q + t • Δu q) θ) α β)
        (h * ∑ ν : Fin 2, ∑ γ : Fin 2,
          C α β ν γ * shellMembraneStrainVariation r₀ Δu θ ν γ) (0 : ℝ) := fun α β ↦ by
    simp only [shellMembraneForce_def]
    exact (HasDerivAt.fun_sum (u := Finset.univ) fun ν _ ↦
      HasDerivAt.fun_sum (u := Finset.univ) fun γ _ ↦
        (hE ν γ).const_mul (C α β ν γ)).const_mul h
  have hM : ∀ α β : Fin 2,
      HasDerivAt
        (fun t : ℝ ↦
          shellBendingMoment h C (shellBendingStrain R_S (fun q ↦ r₀ q + t • Δu q) θ) α β)
        ((h ^ 3 / 12 : ℝ) * ∑ ν : Fin 2, ∑ γ : Fin 2,
          C α β ν γ * shellBendingStrainVariation r₀ Δu θ ν γ) (0 : ℝ) := fun α β ↦ by
    simp only [shellBendingMoment_def]
    exact (HasDerivAt.fun_sum (u := Finset.univ) fun ν _ ↦
      HasDerivAt.fun_sum (u := Finset.univ) fun γ _ ↦
        (hK ν γ).const_mul (C α β ν γ)).const_mul (h ^ 3 / 12 : ℝ)
  have hδE : ∀ α β : Fin 2,
      HasDerivAt (fun t : ℝ ↦ shellMembraneStrainVariation (fun q ↦ r₀ q + t • Δu q) δu θ α β)
        (deltaShellMembraneStrain δu Δu θ α β) (0 : ℝ) :=
    fun α β ↦ hasDerivAt_deltaShellMembraneStrain hr₀1 hΔu1 α β
  have hδK : ∀ α β : Fin 2,
      HasDerivAt (fun t : ℝ ↦ shellBendingStrainVariation (fun q ↦ r₀ q + t • Δu q) δu θ α β)
        (deltaShellBendingStrain r₀ δu Δu θ α β) (0 : ℝ) :=
    fun α β ↦ hasDerivAt_deltaShellBendingStrain hr₀ hΔu hnc α β
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun α _ ↦
    HasDerivAt.fun_sum (u := Finset.univ) fun β _ ↦
      ((hN α β).mul (hδE α β)).add ((hM α β).mul (hδK α β))
  have hd : HasDerivAt
      (fun t : ℝ ↦ shellVirtualWorkIntegrand h C R_S (fun q ↦ r₀ q + t • Δu q) δu θ) _ (0 : ℝ) :=
    (hsum.mul_const (areaElement R_S θ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine hd.congr_deriv ?_
  simp only [zero_smul, add_zero, shellTangentStiffnessIntegrand_def,
    shellMaterialStiffnessIntegrand_def, shellGeometricStiffnessIntegrand_def]
  change (∑ α : Fin 2, ∑ β : Fin 2,
      ((h * ∑ ν : Fin 2, ∑ γ : Fin 2, C α β ν γ * shellMembraneStrainVariation r₀ Δu θ ν γ) *
          shellMembraneStrainVariation r₀ δu θ α β +
        shellMembraneForce h C (shellMembraneStrain R_S r₀ θ) α β *
          deltaShellMembraneStrain δu Δu θ α β +
        (((h ^ 3 / 12 : ℝ) *
            ∑ ν : Fin 2, ∑ γ : Fin 2, C α β ν γ * shellBendingStrainVariation r₀ Δu θ ν γ) *
          shellBendingStrainVariation r₀ δu θ α β +
          shellBendingMoment h C (shellBendingStrain R_S r₀ θ) α β *
            deltaShellBendingStrain r₀ δu Δu θ α β))) *
      areaElement R_S θ = _
  rw [← add_mul]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib]
  have h1 :
      (∑ ν : Fin 2, ∑ γ : Fin 2,
        h * (C α β ν γ * shellMembraneStrainVariation r₀ Δu θ ν γ) *
          shellMembraneStrainVariation r₀ δu θ α β) =
      ∑ ν : Fin 2, ∑ γ : Fin 2,
        h * C α β ν γ * shellMembraneStrainVariation r₀ Δu θ ν γ *
          shellMembraneStrainVariation r₀ δu θ α β :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 :
      (∑ ν : Fin 2, ∑ γ : Fin 2,
        (h ^ 3 / 12 : ℝ) * (C α β ν γ * shellBendingStrainVariation r₀ Δu θ ν γ) *
          shellBendingStrainVariation r₀ δu θ α β) =
      ∑ ν : Fin 2, ∑ γ : Fin 2,
        (h ^ 3 / 12 : ℝ) * C α β ν γ * shellBendingStrainVariation r₀ Δu θ ν γ *
          shellBendingStrainVariation r₀ δu θ α β :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2]
  ring

/-- Symmetry of the material stiffness integrand under exchanging `(δu, Δu)` for any
major-symmetric constitutive tensor `C`. -/
theorem shellMaterialStiffnessIntegrand_symm_of_majorSymm
    (h : ℝ) {C : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ}
    (hC : ∀ α β ν γ, C ν γ α β = C α β ν γ)
    (R_S r₀ δu Δu : ℝ² → ℝ³) (θ : ℝ²) :
    shellMaterialStiffnessIntegrand h C R_S r₀ δu Δu θ =
      shellMaterialStiffnessIntegrand h C R_S r₀ Δu δu θ := by
  simp only [shellMaterialStiffnessIntegrand_def]
  congr 1
  trans (∑ ν : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2,
    (h * C α β ν γ *
        shellMembraneStrainVariation r₀ Δu θ ν γ *
        shellMembraneStrainVariation r₀ δu θ α β +
      (h ^ 3 / 12 : ℝ) * C α β ν γ *
        shellBendingStrainVariation r₀ Δu θ ν γ *
        shellBendingStrainVariation r₀ δu θ α β))
  · trans (∑ α : Fin 2, ∑ ν : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2,
      (h * C α β ν γ *
          shellMembraneStrainVariation r₀ Δu θ ν γ *
          shellMembraneStrainVariation r₀ δu θ α β +
        (h ^ 3 / 12 : ℝ) * C α β ν γ *
          shellBendingStrainVariation r₀ Δu θ ν γ *
          shellBendingStrainVariation r₀ δu θ α β))
    · exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_comm
    · exact Finset.sum_comm
  · trans (∑ ν : Fin 2, ∑ γ : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2,
      (h * C α β ν γ *
          shellMembraneStrainVariation r₀ Δu θ ν γ *
          shellMembraneStrainVariation r₀ δu θ α β +
        (h ^ 3 / 12 : ℝ) * C α β ν γ *
          shellBendingStrainVariation r₀ Δu θ ν γ *
          shellBendingStrainVariation r₀ δu θ α β))
    · refine Finset.sum_congr rfl fun ν _ ↦ ?_
      trans (∑ α : Fin 2, ∑ γ : Fin 2, ∑ β : Fin 2,
        (h * C α β ν γ *
            shellMembraneStrainVariation r₀ Δu θ ν γ *
            shellMembraneStrainVariation r₀ δu θ α β +
          (h ^ 3 / 12 : ℝ) * C α β ν γ *
            shellBendingStrainVariation r₀ Δu θ ν γ *
            shellBendingStrainVariation r₀ δu θ α β))
      · exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_comm
      · exact Finset.sum_comm
    · refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
        Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [hC α β ν γ]
      ring

/-- Unconditional symmetry of the geometric stiffness integrand under exchanging `(δu, Δu)`. -/
theorem shellGeometricStiffnessIntegrand_symm
    (h : ℝ) (C : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ)
    (R_S r₀ δu Δu : ℝ² → ℝ³) (θ : ℝ²) :
    shellGeometricStiffnessIntegrand h C R_S r₀ δu Δu θ =
      shellGeometricStiffnessIntegrand h C R_S r₀ Δu δu θ := by
  simp only [shellGeometricStiffnessIntegrand_def]
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  rw [deltaShellMembraneStrain_symm δu Δu θ α β, deltaShellBendingStrain_symm r₀ δu Δu θ α β]

/-- **Exact `(δu, Δu)` symmetry of the full tangent stiffness integrand** for any major-symmetric
constitutive tensor `C`. -/
theorem shellTangentStiffnessIntegrand_symm_of_majorSymm
    (h : ℝ) {C : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ}
    (hC : ∀ α β ν γ, C ν γ α β = C α β ν γ)
    (R_S r₀ δu Δu : ℝ² → ℝ³) (θ : ℝ²) :
    shellTangentStiffnessIntegrand h C R_S r₀ δu Δu θ =
      shellTangentStiffnessIntegrand h C R_S r₀ Δu δu θ := by
  rw [shellTangentStiffnessIntegrand_def, shellTangentStiffnessIntegrand_def,
    shellMaterialStiffnessIntegrand_symm_of_majorSymm h hC,
    shellGeometricStiffnessIntegrand_symm]

/-- **Exact `(δu, Δu)` symmetry of the St. Venant–Kirchhoff shell tangent stiffness integrand.** -/
theorem shellTangentStiffnessIntegrand_symm
    (h μ ν : ℝ) (R_S r₀ δu Δu : ℝ² → ℝ³) (θ : ℝ²) :
    shellTangentStiffnessIntegrand h (shellConstitutiveTensor μ ν (invFirstFundForm R_S θ))
        R_S r₀ δu Δu θ =
      shellTangentStiffnessIntegrand h (shellConstitutiveTensor μ ν (invFirstFundForm R_S θ))
        R_S r₀ Δu δu θ :=
  shellTangentStiffnessIntegrand_symm_of_majorSymm h
    (shellConstitutiveTensor_major_symm μ ν (invFirstFundForm_isSymm R_S θ)) R_S r₀ δu Δu θ

/-- **2D area-integrated full consistent tangent stiffness bilinear form** over `A_S ⊆ ℝ²`. -/
def shellTangentStiffness (h μ ν : ℝ) (A_S : Set ℝ²) (R_S r₀ δu Δu : ℝ² → ℝ³) : ℝ :=
  ∫ θ in A_S,
    shellTangentStiffnessIntegrand h (shellConstitutiveTensor μ ν (invFirstFundForm R_S θ))
      R_S r₀ δu Δu θ

theorem shellTangentStiffness_def (h μ ν : ℝ) (A_S : Set ℝ²) (R_S r₀ δu Δu : ℝ² → ℝ³) :
    shellTangentStiffness h μ ν A_S R_S r₀ δu Δu =
      ∫ θ in A_S,
        shellTangentStiffnessIntegrand h (shellConstitutiveTensor μ ν (invFirstFundForm R_S θ))
          R_S r₀ δu Δu θ := rfl

/-- Exact `(δu, Δu)` symmetry of the area-integrated shell tangent stiffness bilinear form. -/
theorem shellTangentStiffness_symm (h μ ν : ℝ) (A_S : Set ℝ²) (R_S r₀ δu Δu : ℝ² → ℝ³) :
    shellTangentStiffness h μ ν A_S R_S r₀ δu Δu =
      shellTangentStiffness h μ ν A_S R_S r₀ Δu δu := by
  simp only [shellTangentStiffness_def, shellTangentStiffnessIntegrand_symm]

/-- Over a measurable parametric domain `A_S ⊆ ℝ²` on which `r₀, Δu` are `C²` and `r₀` is regular,
integrating the directional derivative of `shellVirtualWorkIntegrand` yields
`shellTangentStiffness`. -/
theorem setIntegral_deriv_shellVirtualWorkIntegrand_eq_shellTangentStiffness
    (h μ ν : ℝ) {A_S : Set ℝ²} (hA : MeasurableSet A_S)
    (R_S : ℝ² → ℝ³) {r₀ δu Δu : ℝ² → ℝ³}
    (hr₀ : ∀ θ ∈ A_S, ContDiffAt ℝ 2 r₀ θ)
    (hΔu : ∀ θ ∈ A_S, ContDiffAt ℝ 2 Δu θ)
    (hnc : ∀ θ ∈ A_S, normalCross r₀ θ ≠ 0) :
    (∫ θ in A_S,
      deriv (fun t : ℝ ↦
        shellVirtualWorkIntegrand h (shellConstitutiveTensor μ ν (invFirstFundForm R_S θ))
          R_S (fun q ↦ r₀ q + t • Δu q) δu θ) (0 : ℝ)) =
      shellTangentStiffness h μ ν A_S R_S r₀ δu Δu := by
  rw [shellTangentStiffness_def]
  exact MeasureTheory.setIntegral_congr_fun hA fun θ hθ ↦
    (hasDerivAt_shellVirtualWorkIntegrand h _ R_S (hr₀ θ hθ) (hΔu θ hθ) (hnc θ hθ)).deriv

/-- **Concrete counterexample on a prestressed stretched flat shell.**
Let `R_S(θ) = (θ₀, θ₁, 0)`, prestressed current midsurface `r₀(θ) = (2 θ₀, θ₁, 0)`, and
out-of-plane transverse perturbation `δu = Δu` given by `Δu(θ) = (0, 0, θ₀ + θ₁)`, so that
`R_S`, `r₀`, `Δu` are `C^∞` with `normalCross R_S 0 ≠ 0`, `normalCross r₀ 0 ≠ 0`, and
`paramTangent Δu 0 α = (0, 0, 1)` for every `α : Fin 2`. At `θ = 0`, for `0 < h`, `0 < μ`, and
`-1 < ν < 1`:
1. Both first-variation strains vanish (`ΔE = 0` and `ΔK = 0`), so the material-only stiffness
   integrand vanishes (`shellMaterialStiffnessIntegrand = 0`).
2. The prestress term `N^{00} ΔδE_{00} = 3 h μ / (1 - ν)` is strictly positive (`≠ 0`).
3. The true curve derivative `d/dt|_{0} shellVirtualWorkIntegrand` equals
   `3 h μ (1 + ν) / (1 - ν) > 0`, hence strictly differs from the material-only formula. -/
theorem erratum_shellLinearization_geometricStiffness_ne_zero
    {h μ ν : ℝ} (hh : 0 < h) (hμ : 0 < μ) (hν1 : -1 < ν) (hν2 : ν < 1) :
    let R_S : ℝ² → ℝ³ := flatPlaneParam
    let r₀ : ℝ² → ℝ³ := fun p ↦ toLp 2 ![2 * p 0, p 1, 0]
    let Δu : ℝ² → ℝ³ := fun p ↦ toLp 2 ![0, 0, p 0 + p 1]
    let C := shellConstitutiveTensor μ ν (invFirstFundForm R_S 0)
    ContDiff ℝ (⊤ : ℕ∞) R_S ∧ ContDiff ℝ (⊤ : ℕ∞) r₀ ∧ ContDiff ℝ (⊤ : ℕ∞) Δu ∧
      normalCross R_S 0 ≠ 0 ∧ normalCross r₀ 0 ≠ 0 ∧
      (∀ α : Fin 2, paramTangent Δu 0 α = toLp 2 ![0, 0, 1]) ∧
      shellMembraneStrainVariation r₀ Δu 0 = 0 ∧
      shellBendingStrainVariation r₀ Δu 0 = 0 ∧
      shellMaterialStiffnessIntegrand h C R_S r₀ Δu Δu 0 = 0 ∧
      shellMembraneForce h C (shellMembraneStrain R_S r₀ 0) 0 0 *
        deltaShellMembraneStrain Δu Δu 0 0 0 ≠ 0 ∧
      deriv (fun t : ℝ ↦
        shellVirtualWorkIntegrand h C R_S (fun q ↦ r₀ q + t • Δu q) Δu 0) (0 : ℝ) ≠
        shellMaterialStiffnessIntegrand h C R_S r₀ Δu Δu 0 := by
  intro R_S r₀ Δu C
  have hreg := erratum_equidistantStrain_witness_regular (ε := 1) one_pos
  have hr₀_eq : r₀ = fun p : ℝ² ↦ toLp 2 ![(1 + (1 : ℝ)) * p 0, p 1, 0] := by
    funext p; ext k; fin_cases k <;> norm_num [r₀]
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  have hR_fun : R_S = fun p ↦ P0 p • e0 + P1 p • e1 := by
    funext p; ext k; fin_cases k <;> simp [R_S, flatPlaneParam_def, P0, P1, e0, e1]
  have hr_fun : r₀ = fun p ↦ (2 * P0 p) • e0 + P1 p • e1 := by
    funext p; ext k; fin_cases k <;> simp [r₀, P0, P1, e0, e1]
  have hΔ_fun : Δu = fun p ↦ (P0 p + P1 p) • e2 := by
    funext p; ext k; fin_cases k <;> simp [Δu, P0, P1, e2]
  have hΔ_smooth : ContDiff ℝ (⊤ : ℕ∞) Δu := by
    rw [hΔ_fun]; exact (P0.contDiff.add P1.contDiff).smul contDiff_const
  have hR_fd : ∀ q : ℝ², fderiv ℝ R_S q = P0.smulRight e0 + P1.smulRight e1 := fun q ↦ by
    rw [hR_fun, ((P0.hasFDerivAt.smul_const e0).fun_add (P1.hasFDerivAt.smul_const e1)).fderiv]
  have hr_fd : ∀ q : ℝ², fderiv ℝ r₀ q = ((2 : ℝ) • P0).smulRight e0 + P1.smulRight e1 := fun q ↦ by
    rw [hr_fun, (((P0.hasFDerivAt.const_mul 2).smul_const e0).fun_add
      (P1.hasFDerivAt.smul_const e1)).fderiv]
  have hΔ_fd : ∀ q : ℝ², fderiv ℝ Δu q = (P0 + P1).smulRight e2 := fun q ↦ by
    rw [hΔ_fun, ((P0.hasFDerivAt.fun_add P1.hasFDerivAt).smul_const e2).fderiv]
  have hR_tang : ∀ q : ℝ², ∀ α : Fin 2,
      paramTangent R_S q α = if α = 0 then e0 else e1 := fun q α ↦ by
    rw [paramTangent_def, hR_fd q]; fin_cases α <;> ext k <;> simp [P0, P1, e0, e1]
  have hr_tang : ∀ q : ℝ², ∀ α : Fin 2,
      paramTangent r₀ q α = if α = 0 then (2 : ℝ) • e0 else e1 := fun q α ↦ by
    rw [paramTangent_def, hr_fd q]; fin_cases α <;> ext k <;> simp [P0, P1, e0, e1]
  have hΔ_tang : ∀ q : ℝ², ∀ α : Fin 2, paramTangent Δu q α = e2 := fun q α ↦ by
    rw [paramTangent_def, hΔ_fd q]; fin_cases α <;> ext k <;> simp [P0, P1, e2]
  have hR_snd : ∀ α β : Fin 2, paramSecondDeriv R_S 0 α β = 0 := fun α β ↦ by
    rw [paramSecondDeriv_def]
    have hc : (fun q ↦ paramTangent R_S q β) = fun _ ↦ if β = 0 then e0 else e1 :=
      funext fun q ↦ hR_tang q β
    rw [hc, (hasFDerivAt_const _ 0).fderiv]; simp
  have hr_snd : ∀ α β : Fin 2, paramSecondDeriv r₀ 0 α β = 0 := fun α β ↦ by
    rw [paramSecondDeriv_def]
    have hc : (fun q ↦ paramTangent r₀ q β) = fun _ ↦ if β = 0 then (2 : ℝ) • e0 else e1 :=
      funext fun q ↦ hr_tang q β
    rw [hc, (hasFDerivAt_const _ 0).fderiv]; simp
  have hΔ_snd : ∀ α β : Fin 2, paramSecondDeriv Δu 0 α β = 0 := fun α β ↦ by
    rw [paramSecondDeriv_def]
    have hc : (fun q ↦ paramTangent Δu q β) = fun _ ↦ e2 := funext fun q ↦ hΔ_tang q β
    rw [hc, (hasFDerivAt_const _ 0).fderiv]; simp
  have hΔE_zero : shellMembraneStrainVariation r₀ Δu 0 = 0 := by
    ext α β
    fin_cases α <;> fin_cases β <;>
      simp [shellMembraneStrainVariation_apply, hr_tang, hΔ_tang, e0, e1, e2,
        real_inner_smul_left, EuclideanSpace.inner_single_left, EuclideanSpace.single]
  have hΔK_zero : shellBendingStrainVariation r₀ Δu 0 = 0 := by
    ext α β
    simp [shellBendingStrainVariation_apply, hΔ_snd, christoffelSecond_def, christoffelFirst_def,
      hr_snd]
  have hMat_zero : shellMaterialStiffnessIntegrand h C R_S r₀ Δu Δu 0 = 0 := by
    rw [shellMaterialStiffnessIntegrand_apply, hΔE_zero, hΔK_zero]; simp
  have hI_R : firstFundForm R_S 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [firstFundForm_apply, hR_tang, e0, e1, EuclideanSpace.inner_single_left,
        EuclideanSpace.single]
  have hG_inv : invFirstFundForm R_S 0 = 1 := by
    simp [invFirstFundForm_def, hI_R]
  have hE_val : ∀ γ δ : Fin 2,
      shellMembraneStrain R_S r₀ 0 γ δ = if γ = 0 ∧ δ = 0 then (3 / 2 : ℝ) else 0 := by
    intro γ δ
    rw [shellMembraneStrain_apply, firstFundForm_apply, firstFundForm_apply,
      hR_tang, hr_tang, hR_tang, hr_tang]
    fin_cases γ <;> fin_cases δ <;>
      simp [e0, e1, norm_smul, real_inner_smul_left,
        EuclideanSpace.inner_single_left, EuclideanSpace.single]; norm_num
  have hK_zero : shellBendingStrain R_S r₀ 0 = 0 := by
    ext α β; simp [shellBendingStrain_apply, secondFundFormMat_apply, hR_snd, hr_snd]
  have hΔδE_one : ∀ α β : Fin 2, deltaShellMembraneStrain Δu Δu 0 α β = 1 := by
    intro α β
    simp [deltaShellMembraneStrain_apply, hΔ_tang, e2, EuclideanSpace.single]
    norm_num
  have h1mν : 0 < 1 - ν := sub_pos.mpr hν2
  have h1pν : 0 < 1 + ν := by linarith
  have hN00 :
      shellMembraneForce h C (shellMembraneStrain R_S r₀ 0) 0 0 =
        3 * h * μ / (1 - ν) := by
    simp only [shellMembraneForce_apply, C, hG_inv, shellConstitutiveTensor_apply,
      Fin.sum_univ_two, hE_val, Matrix.one_apply, ↓reduceIte, Fin.isValue,
      zero_ne_one, one_ne_zero, and_self, and_false, false_and]
    field_simp [h1mν.ne']
    ring
  have hN00_pos :
      0 < shellMembraneForce h C (shellMembraneStrain R_S r₀ 0) 0 0 *
        deltaShellMembraneStrain Δu Δu 0 0 0 := by
    rw [hN00, hΔδE_one 0 0, mul_one]
    positivity
  have hGeo_val :
      shellGeometricStiffnessIntegrand h C R_S r₀ Δu Δu 0 =
        3 * h * μ * (1 + ν) / (1 - ν) := by
    have harea : areaElement R_S 0 = 1 := areaElement_flatPlaneParam 0
    rw [shellGeometricStiffnessIntegrand_apply, hK_zero]
    simp only [shellBendingMoment_apply, Matrix.zero_apply, mul_zero, Finset.sum_const_zero,
      zero_mul, add_zero, harea, mul_one, hΔδE_one, shellMembraneForce_apply, C, hG_inv,
      shellConstitutiveTensor_apply, Fin.sum_univ_two, hE_val, Matrix.one_apply, ↓reduceIte,
      Fin.isValue, zero_ne_one, one_ne_zero, and_self, and_false, false_and]
    field_simp [h1mν.ne']
    ring
  have hnc_r₀ : normalCross r₀ 0 ≠ 0 := by
    rw [hr₀_eq]; exact hreg.2.2.2 0
  have hr₀_c2 : ContDiffAt ℝ 2 r₀ 0 := by
    rw [hr₀_eq]; exact hreg.2.1.contDiffAt.of_le (by simp)
  have hΔ_c2 : ContDiffAt ℝ 2 Δu 0 := hΔ_smooth.contDiffAt.of_le (by simp)
  have hderiv := (hasDerivAt_shellVirtualWorkIntegrand h C R_S hr₀_c2 hΔ_c2 hnc_r₀
    (δu := Δu)).deriv
  refine ⟨hreg.1, hr₀_eq ▸ hreg.2.1, hΔ_smooth, hreg.2.2.1 0, hnc_r₀, ?_, hΔE_zero, hΔK_zero,
    hMat_zero, hN00_pos.ne', ?_⟩
  · intro α; rw [hΔ_tang 0 α]; ext k; fin_cases k <;> simp [e2, EuclideanSpace.single]
  · rw [hderiv, shellTangentStiffnessIntegrand_apply, hMat_zero, zero_add, hGeo_val]
    exact (div_pos (by positivity) h1mν).ne'

end VirtualWorkLinearization
end Papers.arxiv_2602_24076
end
