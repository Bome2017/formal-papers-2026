module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunhui He, Leo Rebholz, "On a blended
   Anderson / NGMRES acceleration for the Navier-Stokes Picard iteration: convergence analysis
   and adaptive depth selection", arXiv:2605.17664, https://arxiv.org/abs/2605.17664. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.SteadyNavierStokes.SaddlePoint
public import Papers.arxiv_2605_17664.NonlinearResidual

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Discrete Stokes Dual-Norm Identity for Blended Anderson Acceleration

Abstract and Galerkin discrete Stokes operators, the linear equivalences `discreteStokesEquiv`
and `velocityDiscreteStokesEquiv`, the discrete Stokes dual-norm identity
`‖φ_h‖_{V'}^2 = (φ_h, A_h⁻¹ φ_h)` (for both `L`-represented functionals and arbitrary dual
functionals via their `L`-Riesz representatives), positive-definiteness corollaries, and the
corresponding bilinear `finiteDimDualForm` identities, all proved under standard Lean axioms.

## Main declarations

- **Abstract discrete Stokes operator & dual-norm identities**:
  `formDiscreteStokesOp_bijective`, `discreteStokesEquiv`, `discreteStokesEquiv_def`,
  `discreteStokesEquiv_apply`, `apply_discreteStokesEquiv_symm`,
  `apply_discreteStokesEquiv_symm_eq`, `dualFormNorm_sq_eq_discreteStokesInv`,
  `dualFormNorm_sq_eq_discreteStokesInv_dual`, `finiteDimDualForm_eq_discreteStokesInv`,
  `finiteDimDualForm_eq_discreteStokesInv_left`, `discreteStokesInv_self_nonneg`,
  `discreteStokesInv_self_eq_zero_iff`.
- **Galerkin discrete Stokes operator on `Vh ≤ H¹₀(Ω; ℝ^d)`**:
  `velocityDiscreteStokesOp_bijective`, `velocityDiscreteStokesEquiv`,
  `velocityDiscreteStokesEquiv_def`, `velocityDiscreteStokesEquiv_apply`,
  `dualFormNorm_galerkinGradForm_sq_eq_velocityDiscreteStokesInv`,
  `dualFormNorm_galerkinGradForm_sq_eq_velocityDiscreteStokesInv_dual`,
  `finiteDimDualForm_galerkinGradForm_eq_velocityDiscreteStokesInv`,
  `finiteDimDualForm_galerkinGradForm_eq_velocityDiscreteStokesInv_left`.

## Source correspondence

- `Modified_AA_NSE.tex` (`arXiv:2605.17664`, Section 4,
  lines 515–519): `\|\phi_h\|_{V'}^2 := (\phi_h, A_h^{-1} \phi_h)`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_17664

open Bornology TopologicalSpace TauCeti.PDE

section AbstractDiscreteStokes

variable {Vh : Type*} [AddCommGroup Vh] [Module ℝ Vh] [FiniteDimensional ℝ Vh]

/-- On a finite-dimensional real vector space `Vh`, the discrete Stokes operator
`formDiscreteStokesOp A L hL` is bijective whenever `A` and `L` are inner-product forms. -/
theorem formDiscreteStokesOp_bijective {A L : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    (hA : IsInnerProductForm A) (hL : IsInnerProductForm L) :
    Function.Bijective (formDiscreteStokesOp A L hL) := by
  have hinj : Function.Injective (formDiscreteStokesOp A L hL) := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    exact (formDiscreteStokesOp_eq_zero_iff hA hL).mp hu
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Linear equivalence `A_h : Vh ≃ₗ[ℝ] Vh` packaged from `formDiscreteStokesOp A L hL`. -/
def discreteStokesEquiv {A L : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    (hA : IsInnerProductForm A) (hL : IsInnerProductForm L) : Vh ≃ₗ[ℝ] Vh :=
  LinearEquiv.ofBijective (formDiscreteStokesOp A L hL) (formDiscreteStokesOp_bijective hA hL)

/-- Explicit formula unfolding `discreteStokesEquiv`. -/
theorem discreteStokesEquiv_def {A L : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    (hA : IsInnerProductForm A) (hL : IsInnerProductForm L) :
    discreteStokesEquiv hA hL =
      LinearEquiv.ofBijective (formDiscreteStokesOp A L hL)
        (formDiscreteStokesOp_bijective hA hL) := by
  rfl

/-- Pointwise evaluation formula for `discreteStokesEquiv`. -/
@[simp, grind =]
theorem discreteStokesEquiv_apply {A L : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    (hA : IsInnerProductForm A) (hL : IsInnerProductForm L) (u : Vh) :
    discreteStokesEquiv hA hL u = formDiscreteStokesOp A L hL u := by
  rfl

/-- Variational characterization of `(discreteStokesEquiv hA hL).symm`:
`A (A_h⁻¹ φ) v = L φ v` for all `φ, v : Vh`. -/
theorem apply_discreteStokesEquiv_symm {A L : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    (hA : IsInnerProductForm A) (hL : IsInnerProductForm L) (φ v : Vh) :
    A ((discreteStokesEquiv hA hL).symm φ) v = L φ v := by
  have hspec := formDiscreteStokesOp_spec A L hL ((discreteStokesEquiv hA hL).symm φ) v
  have heq : formDiscreteStokesOp A L hL ((discreteStokesEquiv hA hL).symm φ) = φ := by
    rw [← discreteStokesEquiv_apply hA hL]
    exact (discreteStokesEquiv hA hL).apply_symm_apply φ
  rw [← hspec, heq]

/-- Functional identity `A (A_h⁻¹ φ) = L φ` in `Vh →ₗ[ℝ] ℝ`. -/
theorem apply_discreteStokesEquiv_symm_eq {A L : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    (hA : IsInnerProductForm A) (hL : IsInnerProductForm L) (φ : Vh) :
    A ((discreteStokesEquiv hA hL).symm φ) = L φ :=
  LinearMap.ext (apply_discreteStokesEquiv_symm hA hL φ)

/-- **Discrete Stokes dual-norm identity** for an `L`-represented functional `L φ`:
`‖L φ‖_{A⁻¹}^2 = L φ (A_h⁻¹ φ)`. -/
theorem dualFormNorm_sq_eq_discreteStokesInv {A L : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    (hA : IsInnerProductForm A) (hL : IsInnerProductForm L) (φ : Vh) :
    dualFormNorm A (L φ) ^ 2 = L φ ((discreteStokesEquiv hA hL).symm φ) := by
  conv_lhs =>
    rw [← apply_discreteStokesEquiv_symm_eq hA hL φ, dualFormNorm_apply_left hA, formNorm_sq hA]
  exact apply_discreteStokesEquiv_symm hA hL φ ((discreteStokesEquiv hA hL).symm φ)

/-- **Discrete Stokes dual-norm identity** for an arbitrary functional `ℓ : Vh →ₗ[ℝ] ℝ` via its
`L`-Riesz representative `φ = L⁻¹ ℓ`. -/
theorem dualFormNorm_sq_eq_discreteStokesInv_dual {A L : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    (hA : IsInnerProductForm A) (hL : IsInnerProductForm L) (ℓ : Vh →ₗ[ℝ] ℝ) :
    let φ := (LinearEquiv.ofBijective L (bijective_of_isInnerProductForm hL)).symm ℓ
    dualFormNorm A ℓ ^ 2 = L φ ((discreteStokesEquiv hA hL).symm φ) := by
  intro φ
  have hℓ : L φ = ℓ :=
    (LinearEquiv.ofBijective L (bijective_of_isInnerProductForm hL)).apply_symm_apply ℓ
  rw [← hℓ]
  exact dualFormNorm_sq_eq_discreteStokesInv hA hL φ

/-- Bilinear discrete Stokes dual-inner-product identity:
`finiteDimDualForm hA (L φ) (L ψ) = L φ (A_h⁻¹ ψ)`. -/
theorem finiteDimDualForm_eq_discreteStokesInv {A L : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    (hA : IsInnerProductForm A) (hL : IsInnerProductForm L) (φ ψ : Vh) :
    finiteDimDualForm hA (L φ) (L ψ) = L φ ((discreteStokesEquiv hA hL).symm ψ) := by
  let eA := LinearEquiv.ofBijective A (bijective_of_isInnerProductForm hA)
  have hrep (x : Vh) : eA.symm (L x) = (discreteStokesEquiv hA hL).symm x :=
    eA.injective ((eA.apply_symm_apply (L x)).trans
      (apply_discreteStokesEquiv_symm_eq hA hL x).symm)
  rw [finiteDimDualForm_apply, hrep φ, hrep ψ]
  exact apply_discreteStokesEquiv_symm hA hL φ ((discreteStokesEquiv hA hL).symm ψ)

/-- Symmetric bilinear discrete Stokes dual-inner-product identity:
`finiteDimDualForm hA (L φ) (L ψ) = L (A_h⁻¹ φ) ψ`. -/
theorem finiteDimDualForm_eq_discreteStokesInv_left {A L : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    (hA : IsInnerProductForm A) (hL : IsInnerProductForm L) (φ ψ : Vh) :
    finiteDimDualForm hA (L φ) (L ψ) = L ((discreteStokesEquiv hA hL).symm φ) ψ := by
  rw [(isInnerProductForm_finiteDimDualForm hA).symm,
    finiteDimDualForm_eq_discreteStokesInv hA hL ψ φ, hL.symm]

/-- Nonnegativity of the discrete Stokes inverse quadratic form `φ ↦ L φ (A_h⁻¹ φ)`. -/
theorem discreteStokesInv_self_nonneg {A L : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    (hA : IsInnerProductForm A) (hL : IsInnerProductForm L) (φ : Vh) :
    0 ≤ L φ ((discreteStokesEquiv hA hL).symm φ) := by
  rw [← dualFormNorm_sq_eq_discreteStokesInv hA hL φ]
  exact sq_nonneg _

/-- Positive-definiteness (nondegeneracy) of the discrete Stokes inverse quadratic form:
`L φ (A_h⁻¹ φ) = 0 ↔ φ = 0`. -/
theorem discreteStokesInv_self_eq_zero_iff {A L : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    (hA : IsInnerProductForm A) (hL : IsInnerProductForm L) (φ : Vh) :
    L φ ((discreteStokesEquiv hA hL).symm φ) = 0 ↔ φ = 0 := by
  rw [← apply_discreteStokesEquiv_symm hA hL φ ((discreteStokesEquiv hA hL).symm φ),
    hA.apply_self_eq_zero_iff, LinearEquiv.map_eq_zero_iff]

end AbstractDiscreteStokes

section GalerkinDiscreteStokes

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Bijectivity of `velocityDiscreteStokesOp Vh` on any finite-dimensional conforming velocity
subspace `Vh ≤ H¹₀(Ω; ℝ^d)` of a bounded open set `Ω`. -/
theorem velocityDiscreteStokesOp_bijective
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Vh : Submodule ℝ (SobolevH10Vec Ω)) [FiniteDimensional ℝ Vh] :
    Function.Bijective (velocityDiscreteStokesOp Vh) := by
  rw [velocityDiscreteStokesOp_def]
  exact formDiscreteStokesOp_bijective
    (isInnerProductForm_galerkinGradForm hb Vh) (isInnerProductForm_galerkinL2Form Vh)

/-- Linear equivalence `A_h : Vh ≃ₗ[ℝ] Vh` packaged from `velocityDiscreteStokesOp Vh`. -/
def velocityDiscreteStokesEquiv
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Vh : Submodule ℝ (SobolevH10Vec Ω)) [FiniteDimensional ℝ Vh] : Vh ≃ₗ[ℝ] Vh :=
  LinearEquiv.ofBijective (velocityDiscreteStokesOp Vh) (velocityDiscreteStokesOp_bijective hb Vh)

/-- Explicit formula unfolding `velocityDiscreteStokesEquiv`. -/
theorem velocityDiscreteStokesEquiv_def
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Vh : Submodule ℝ (SobolevH10Vec Ω)) [FiniteDimensional ℝ Vh] :
    velocityDiscreteStokesEquiv hb Vh =
      LinearEquiv.ofBijective (velocityDiscreteStokesOp Vh)
        (velocityDiscreteStokesOp_bijective hb Vh) := by
  rfl

/-- Pointwise evaluation formula for `velocityDiscreteStokesEquiv`. -/
@[simp, grind =]
theorem velocityDiscreteStokesEquiv_apply
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Vh : Submodule ℝ (SobolevH10Vec Ω)) [FiniteDimensional ℝ Vh] (u : Vh) :
    velocityDiscreteStokesEquiv hb Vh u = velocityDiscreteStokesOp Vh u := by
  rfl

private theorem velocityDiscreteStokesEquiv_symm_eq
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Vh : Submodule ℝ (SobolevH10Vec Ω)) [FiniteDimensional ℝ Vh] (φ : Vh) :
    (velocityDiscreteStokesEquiv hb Vh).symm φ =
      (discreteStokesEquiv (isInnerProductForm_galerkinGradForm hb Vh)
        (isInnerProductForm_galerkinL2Form Vh)).symm φ := by
  rw [LinearEquiv.symm_apply_eq, velocityDiscreteStokesEquiv_apply, velocityDiscreteStokesOp_def]
  exact ((discreteStokesEquiv (isInnerProductForm_galerkinGradForm hb Vh)
    (isInnerProductForm_galerkinL2Form Vh)).apply_symm_apply φ).symm

/-- **Galerkin discrete Stokes dual-norm identity** on `Vh ≤ H¹₀(Ω; ℝ^d)`:
`‖φ_h‖_{V_h'}^2 = (φ_h, A_h⁻¹ φ_h)_{L²}`. -/
theorem dualFormNorm_galerkinGradForm_sq_eq_velocityDiscreteStokesInv
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Vh : Submodule ℝ (SobolevH10Vec Ω)) [FiniteDimensional ℝ Vh] (φ : Vh) :
    dualFormNorm (galerkinGradForm Vh) (galerkinL2Form Vh φ) ^ 2 =
      galerkinL2Form Vh φ ((velocityDiscreteStokesEquiv hb Vh).symm φ) := by
  rw [velocityDiscreteStokesEquiv_symm_eq hb Vh φ]
  exact dualFormNorm_sq_eq_discreteStokesInv
    (isInnerProductForm_galerkinGradForm hb Vh) (isInnerProductForm_galerkinL2Form Vh) φ

/-- **Galerkin discrete Stokes dual-norm identity** for an arbitrary functional `ℓ : Vh →ₗ[ℝ] ℝ`
via its `L²`-Riesz representative `φ_h = L⁻¹ ℓ`. -/
theorem dualFormNorm_galerkinGradForm_sq_eq_velocityDiscreteStokesInv_dual
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Vh : Submodule ℝ (SobolevH10Vec Ω)) [FiniteDimensional ℝ Vh] (ℓ : Vh →ₗ[ℝ] ℝ) :
    let φ := (LinearEquiv.ofBijective (galerkinL2Form Vh)
      (bijective_of_isInnerProductForm (isInnerProductForm_galerkinL2Form Vh))).symm ℓ
    dualFormNorm (galerkinGradForm Vh) ℓ ^ 2 =
      galerkinL2Form Vh φ ((velocityDiscreteStokesEquiv hb Vh).symm φ) := by
  intro φ
  rw [velocityDiscreteStokesEquiv_symm_eq hb Vh φ]
  exact dualFormNorm_sq_eq_discreteStokesInv_dual
    (isInnerProductForm_galerkinGradForm hb Vh) (isInnerProductForm_galerkinL2Form Vh) ℓ

/-- Bilinear Galerkin discrete Stokes dual-inner-product identity:
`finiteDimDualForm (isInnerProductForm_galerkinGradForm hb Vh) (L φ) (L ψ) = L φ (A_h⁻¹ ψ)`.
-/
theorem finiteDimDualForm_galerkinGradForm_eq_velocityDiscreteStokesInv
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Vh : Submodule ℝ (SobolevH10Vec Ω)) [FiniteDimensional ℝ Vh] (φ ψ : Vh) :
    finiteDimDualForm (isInnerProductForm_galerkinGradForm hb Vh)
        (galerkinL2Form Vh φ) (galerkinL2Form Vh ψ) =
      galerkinL2Form Vh φ ((velocityDiscreteStokesEquiv hb Vh).symm ψ) := by
  rw [velocityDiscreteStokesEquiv_symm_eq hb Vh ψ]
  exact finiteDimDualForm_eq_discreteStokesInv
    (isInnerProductForm_galerkinGradForm hb Vh) (isInnerProductForm_galerkinL2Form Vh) φ ψ

/-- Symmetric bilinear Galerkin discrete Stokes dual-inner-product identity:
`finiteDimDualForm (isInnerProductForm_galerkinGradForm hb Vh) (L φ) (L ψ) = L (A_h⁻¹ φ) ψ`.
-/
theorem finiteDimDualForm_galerkinGradForm_eq_velocityDiscreteStokesInv_left
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Vh : Submodule ℝ (SobolevH10Vec Ω)) [FiniteDimensional ℝ Vh] (φ ψ : Vh) :
    finiteDimDualForm (isInnerProductForm_galerkinGradForm hb Vh)
        (galerkinL2Form Vh φ) (galerkinL2Form Vh ψ) =
      galerkinL2Form Vh ((velocityDiscreteStokesEquiv hb Vh).symm φ) ψ := by
  rw [velocityDiscreteStokesEquiv_symm_eq hb Vh φ]
  exact finiteDimDualForm_eq_discreteStokesInv_left
    (isInnerProductForm_galerkinGradForm hb Vh) (isInnerProductForm_galerkinL2Form Vh) φ ψ

end GalerkinDiscreteStokes

end Papers.arxiv_2605_17664

end
