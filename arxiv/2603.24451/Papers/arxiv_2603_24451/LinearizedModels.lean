module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Driscoll, Sigal Gottlieb, Zachary J.
   Grant, César Herrera, Tej Sai Kakumanu, Michael H. Sawicki, Monica Stephens, "Stable
   corrections for perturbed diagonally implicit Runge--Kutta methods", arXiv:2603.24451,
   https://arxiv.org/abs/2603.24451. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2603_24451.GeneralErrorBound
public import Papers.arxiv_2603_24451.StabilizedIterations

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Semi-Discrete Linearized PDE Models and Contractive Stabilization Operators

Resolvent invertibility and non-expansiveness for contractive linear stabilization operators on
finite-dimensional real inner product spaces, Fourier-spectral advection and diffusion
Explicit-Implicit-Null (EIN) operators on `EuclideanSpace ℝ (Fin N)`, and exact multivariable
Fréchet derivatives, Taylor-linearization stage perturbations, quadratic remainder bounds, and
static stabilization pencils for the semi-discrete inviscid Burgers, shallow water, and porous
medium equations under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2603_24451.contractiveStabilizerEquiv`,
  `Papers.arxiv_2603_24451.contractiveStabilizerEquiv_symm_eq`,
  `Papers.arxiv_2603_24451.norm_contractiveStabilizerEquiv_apply_le`,
  `Papers.arxiv_2603_24451.isStabilizedStep_iff_stabilizedStep_of_isContractive`.
- `Papers.arxiv_2603_24451.matrixEuclideanCLM`, `Papers.arxiv_2603_24451.burgersEINCLM`,
  `Papers.arxiv_2603_24451.isContractive_burgersEINCLM`,
  `Papers.arxiv_2603_24451.porousMediumEINCLM`,
  `Papers.arxiv_2603_24451.isContractive_porousMediumEINCLM`.
- `Papers.arxiv_2603_24451.burgersRhs`, `Papers.arxiv_2603_24451.burgersJacobianMatrix`,
  `Papers.arxiv_2603_24451.burgersJacobianCLM`, `Papers.arxiv_2603_24451.burgersLinearized`,
  `Papers.arxiv_2603_24451.hasFDerivAt_burgersRhs`,
  `Papers.arxiv_2603_24451.perturbation_burgersRhs_eq`,
  `Papers.arxiv_2603_24451.perturbation_burgersRhs_eq_sq`,
  `Papers.arxiv_2603_24451.norm_perturbation_burgersRhs_le`.
- `Papers.arxiv_2603_24451.shallowWaterFlux`, `Papers.arxiv_2603_24451.shallowWaterRhs`,
  `Papers.arxiv_2603_24451.shallowWaterJacobianBlock`,
  `Papers.arxiv_2603_24451.shallowWaterJacobianCLM`,
  `Papers.arxiv_2603_24451.shallowWaterLinearized`,
  `Papers.arxiv_2603_24451.hasFDerivAt_shallowWaterRhs`,
  `Papers.arxiv_2603_24451.perturbation_shallowWaterRhs_eq`,
  `Papers.arxiv_2603_24451.norm_perturbation_shallowWaterRhs_le`.
- `Papers.arxiv_2603_24451.porousMediumRhs`,
  `Papers.arxiv_2603_24451.porousMediumJacobianMatrix`,
  `Papers.arxiv_2603_24451.porousMediumJacobianCLM`,
  `Papers.arxiv_2603_24451.porousMediumLinearized`,
  `Papers.arxiv_2603_24451.hasFDerivAt_porousMediumRhs`,
  `Papers.arxiv_2603_24451.perturbation_porousMediumRhs_eq`,
  `Papers.arxiv_2603_24451.norm_perturbation_porousMediumRhs_le`.

## Source correspondence
- `main.tex` (`arXiv:2603.24451`, Sections 3.1, 5.1, and 6):
  - `main.tex:1517-1551`: `contractiveStabilizerEquiv`, `burgersEINCLM`, `porousMediumEINCLM`.
  - `\label{eq:Burgers}`, `\label{linB3}` (`main.tex:871-941`, `1677-1715`): `burgersRhs`,
    `burgersLinearized`, `hasFDerivAt_burgersRhs`, `perturbation_burgersRhs_eq`, Burgers pencils.
  - `\label{sw1}`, `\label{linSW3}` (`main.tex:1820-1861`): `shallowWaterRhs`,
    `shallowWaterJacobianBlock`, `hasFDerivAt_shallowWaterRhs`, `perturbation_shallowWaterRhs_eq`.
  - `\label{eq:PM}`, `\label{eq:PMlinearize}` (`main.tex:1944-2008`): `porousMediumRhs`,
    `porousMediumLinearized`, `hasFDerivAt_porousMediumRhs`, `perturbation_porousMediumRhs_eq`,
    porous medium pencils.

## Formalization Notes
None in this module.
-/

public section
namespace Papers.arxiv_2603_24451
open scoped Matrix

/-! ### Part 1: Contractive Linear Resolvent Invertibility and Spectral EIN Operators -/
section ContractiveResolventAndSpectralOperators
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- Lower norm bound `‖v‖ ≤ ‖(I - (μ * dt) • J) v‖` for contractive `J : H →L[ℝ] H` and
`0 ≤ μ`, `0 ≤ dt`. -/
theorem norm_le_norm_id_sub_smul_of_isContractive {J : H →L[ℝ] H} (hJ : IsContractive ⇑J)
    {μ dt : ℝ} (hμ : 0 ≤ μ) (hdt : 0 ≤ dt) (v : H) :
    ‖v‖ ≤ ‖(ContinuousLinearMap.id ℝ H - (μ * dt) • J) v‖ := by
  have h := prop1_norm_sub_le_of_isContractive hJ (mul_nonneg hμ hdt) 0 v
  change ‖v‖ ≤ ‖v - (μ * dt) • J v‖; simpa [sub_zero, map_zero] using h
/-- Injectivity of `I - (μ * dt) • J` for contractive `J : H →L[ℝ] H` and `0 ≤ μ`, `0 ≤ dt`. -/
theorem injective_id_sub_smul_of_isContractive {J : H →L[ℝ] H} (hJ : IsContractive ⇑J)
    {μ dt : ℝ} (hμ : 0 ≤ μ) (hdt : 0 ≤ dt) :
    Function.Injective (ContinuousLinearMap.id ℝ H - (μ * dt) • J) := by
  intro u v huv
  have hsub : (ContinuousLinearMap.id ℝ H - (μ * dt) • J) (u - v) = 0 := by
    rw [map_sub, huv, sub_self]
  have hle := norm_le_norm_id_sub_smul_of_isContractive hJ hμ hdt (u - v)
  rw [hsub, norm_zero] at hle; exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
/-- Invertible stabilization operator `Φ = (I - (μ * dt) • J)⁻¹ : H ≃L[ℝ] H` induced on a
finite-dimensional real inner product space by a contractive operator `J : H →L[ℝ] H`. -/
noncomputable def contractiveStabilizerEquiv [FiniteDimensional ℝ H] {J : H →L[ℝ] H}
    (hJ : IsContractive ⇑J) {μ dt : ℝ} (hμ : 0 ≤ μ) (hdt : 0 ≤ dt) : H ≃L[ℝ] H :=
  ((LinearEquiv.ofInjectiveEndo (ContinuousLinearMap.id ℝ H - (μ * dt) • J).toLinearMap
    (injective_id_sub_smul_of_isContractive hJ hμ hdt)).toContinuousLinearEquiv).symm
lemma contractiveStabilizerEquiv_def [FiniteDimensional ℝ H] {J : H →L[ℝ] H}
    (hJ : IsContractive ⇑J) {μ dt : ℝ} (hμ : 0 ≤ μ) (hdt : 0 ≤ dt) :
    contractiveStabilizerEquiv hJ hμ hdt =
      ((LinearEquiv.ofInjectiveEndo (ContinuousLinearMap.id ℝ H - (μ * dt) • J).toLinearMap
        (injective_id_sub_smul_of_isContractive hJ hμ hdt)).toContinuousLinearEquiv).symm := by
  rfl
/-- Inverse continuous-linear-map identity `(Φ.symm : H →L[ℝ] H) = I - (μ * dt) • J`. -/
theorem contractiveStabilizerEquiv_symm_eq [FiniteDimensional ℝ H] {J : H →L[ℝ] H}
    (hJ : IsContractive ⇑J) {μ dt : ℝ} (hμ : 0 ≤ μ) (hdt : 0 ≤ dt) :
    ((contractiveStabilizerEquiv hJ hμ hdt).symm : H →L[ℝ] H) =
      ContinuousLinearMap.id ℝ H - (μ * dt) • J := by ext v; rfl
/-- Non-expansiveness `‖Φ w‖ ≤ ‖w‖` of `contractiveStabilizerEquiv` across `H`. -/
theorem norm_contractiveStabilizerEquiv_apply_le [FiniteDimensional ℝ H] {J : H →L[ℝ] H}
    (hJ : IsContractive ⇑J) {μ dt : ℝ} (hμ : 0 ≤ μ) (hdt : 0 ≤ dt) (w : H) :
    ‖contractiveStabilizerEquiv hJ hμ hdt w‖ ≤ ‖w‖ := by
  let Φ := contractiveStabilizerEquiv hJ hμ hdt
  have h1 := norm_le_norm_id_sub_smul_of_isContractive hJ hμ hdt (Φ w)
  have h2 : (ContinuousLinearMap.id ℝ H - (μ * dt) • J) (Φ w) = w := by
    rw [← contractiveStabilizerEquiv_symm_eq hJ hμ hdt]; exact Φ.symm_apply_apply w
  rwa [h2] at h1
/-- Operator-norm bound `‖(contractiveStabilizerEquiv hJ hμ hdt : H →L[ℝ] H)‖ ≤ 1`. -/
theorem norm_contractiveStabilizerEquiv_le_one [FiniteDimensional ℝ H] {J : H →L[ℝ] H}
    (hJ : IsContractive ⇑J) {μ dt : ℝ} (hμ : 0 ≤ μ) (hdt : 0 ≤ dt) :
    ‖(contractiveStabilizerEquiv hJ hμ hdt : H →L[ℝ] H)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
    rw [one_mul]; exact norm_contractiveStabilizerEquiv_apply_le hJ hμ hdt w
/-- Equivalence between `IsStabilizedStep` and `stabilizedStep` via
`contractiveStabilizerEquiv`. -/
theorem isStabilizedStep_iff_stabilizedStep_of_isContractive [FiniteDimensional ℝ H]
    {f : H → H} {J : H →L[ℝ] H} (hJ : IsContractive ⇑J) {yExp : H} {α μ dt : ℝ}
    (hμ : 0 ≤ μ) (hdt : 0 ≤ dt) (w yNext : H) :
    IsStabilizedStep f J yExp α μ dt w yNext ↔
      yNext = stabilizedStep f (contractiveStabilizerEquiv hJ hμ hdt).toContinuousLinearMap
        yExp α dt w :=
  isStabilizedStep_iff_eq (contractiveStabilizerEquiv_symm_eq hJ hμ hdt) w yNext
/-- Continuous linear endomorphism on `EuclideanSpace ℝ (Fin N)` induced by an `N × N` matrix. -/
noncomputable def matrixEuclideanCLM {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  (Matrix.toEuclideanLin M).toContinuousLinearMap
lemma matrixEuclideanCLM_def {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    matrixEuclideanCLM M = (Matrix.toEuclideanLin M).toContinuousLinearMap := by rfl
@[simp, grind =] lemma matrixEuclideanCLM_apply {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (u : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    matrixEuclideanCLM M u i = (M *ᵥ u.ofLp) i := by rfl
private lemma inner_matrixEuclideanCLM_eq_dotProduct {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (u : EuclideanSpace ℝ (Fin N)) :
    @inner ℝ (EuclideanSpace ℝ (Fin N)) _ u (matrixEuclideanCLM M u) =
      dotProduct u.ofLp (M *ᵥ u.ofLp) := by
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, matrixEuclideanCLM_apply,
    dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
/-- Spectral advection EIN operator `-D_x` on `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def burgersEINCLM {N : ℕ} (D_x : Matrix (Fin N) (Fin N) ℝ) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) := matrixEuclideanCLM (-D_x)
lemma burgersEINCLM_def {N : ℕ} (D_x : Matrix (Fin N) (Fin N) ℝ) :
    burgersEINCLM D_x = matrixEuclideanCLM (-D_x) := by rfl
/-- Energy conservation `⟪u, -D_x u⟫_ℝ = 0` for skew-symmetric `D_xᵀ = -D_x`. -/
theorem inner_burgersEINCLM_self_eq_zero {N : ℕ} {D_x : Matrix (Fin N) (Fin N) ℝ}
    (hSkew : D_xᵀ = -D_x) (u : EuclideanSpace ℝ (Fin N)) :
    @inner ℝ (EuclideanSpace ℝ (Fin N)) _ u (burgersEINCLM D_x u) = 0 := by
  rw [burgersEINCLM_def, inner_matrixEuclideanCLM_eq_dotProduct, Matrix.neg_mulVec,
    dotProduct_neg]
  have hself : dotProduct u.ofLp (D_x *ᵥ u.ofLp) = -dotProduct u.ofLp (D_x *ᵥ u.ofLp) := by
    calc dotProduct u.ofLp (D_x *ᵥ u.ofLp)
        = dotProduct (Matrix.vecMul u.ofLp D_x) u.ofLp :=
          Matrix.dotProduct_mulVec u.ofLp D_x u.ofLp
      _ = dotProduct (D_xᵀ *ᵥ u.ofLp) u.ofLp := by rw [Matrix.mulVec_transpose]
      _ = -dotProduct u.ofLp (D_x *ᵥ u.ofLp) := by
        rw [hSkew, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
  linarith
/-- Any skew-symmetric matrix `D_xᵀ = -D_x` induces a contractive operator `burgersEINCLM D_x`. -/
theorem isContractive_burgersEINCLM {N : ℕ} {D_x : Matrix (Fin N) (Fin N) ℝ}
    (hSkew : D_xᵀ = -D_x) : IsContractive ⇑(burgersEINCLM D_x) := by
  rw [isContractive_iff]; intro x y; rw [← map_sub, inner_burgersEINCLM_self_eq_zero hSkew]
/-- Spectral diffusion EIN operator `D_xx` on `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def porousMediumEINCLM {N : ℕ} (D_xx : Matrix (Fin N) (Fin N) ℝ) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) := matrixEuclideanCLM D_xx
lemma porousMediumEINCLM_def {N : ℕ} (D_xx : Matrix (Fin N) (Fin N) ℝ) :
    porousMediumEINCLM D_xx = matrixEuclideanCLM D_xx := by rfl
/-- Dissipativity `⟪u, D_xx u⟫_ℝ ≤ 0` when `-D_xx` is positive semidefinite. -/
theorem inner_porousMediumEINCLM_self_nonpos {N : ℕ} {D_xx : Matrix (Fin N) (Fin N) ℝ}
    (hNegSemidef : (-D_xx).PosSemidef) (u : EuclideanSpace ℝ (Fin N)) :
    @inner ℝ (EuclideanSpace ℝ (Fin N)) _ u (porousMediumEINCLM D_xx u) ≤ 0 := by
  rw [porousMediumEINCLM_def, inner_matrixEuclideanCLM_eq_dotProduct]
  have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hNegSemidef).2 u.ofLp
  simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg] at hpsd; linarith
/-- Whenever `(-D_xx).PosSemidef`, `porousMediumEINCLM D_xx` is contractive on
`EuclideanSpace ℝ (Fin N)`. -/
theorem isContractive_porousMediumEINCLM {N : ℕ} {D_xx : Matrix (Fin N) (Fin N) ℝ}
    (hNegSemidef : (-D_xx).PosSemidef) : IsContractive ⇑(porousMediumEINCLM D_xx) := by
  rw [isContractive_iff]; intro x y; rw [← map_sub]
  exact inner_porousMediumEINCLM_self_nonpos hNegSemidef (x - y)
end ContractiveResolventAndSpectralOperators

/-! ### Part 2: Semi-Discrete Inviscid Burgers' Equation -/
section InviscidBurgers
/-- Semi-discrete inviscid Burgers right-hand side `f(y) = -(1 / 2) • (D_x *ᵥ y^2)`. -/
noncomputable def burgersRhs {N : ℕ} (D_x : Matrix (Fin N) (Fin N) ℝ) (y : Fin N → ℝ) :
    Fin N → ℝ := -(1 / 2 : ℝ) • (D_x *ᵥ fun i ↦ y i ^ 2)
lemma burgersRhs_def {N : ℕ} (D_x : Matrix (Fin N) (Fin N) ℝ) :
    burgersRhs D_x = fun y ↦ -(1 / 2 : ℝ) • (D_x *ᵥ fun i ↦ y i ^ 2) := by rfl
@[simp, grind =] lemma burgersRhs_apply {N : ℕ} (D_x : Matrix (Fin N) (Fin N) ℝ) (y : Fin N → ℝ) :
    burgersRhs D_x y = -(1 / 2 : ℝ) • (D_x *ᵥ fun i ↦ y i ^ 2) := by rfl
/-- Diagonal-matrix representation `burgersRhs D_x y = -(1 / 2) • ((D_x * diag(y)) *ᵥ y)`. -/
theorem burgersRhs_eq_diagonal {N : ℕ} (D_x : Matrix (Fin N) (Fin N) ℝ) (y : Fin N → ℝ) :
    burgersRhs D_x y = -(1 / 2 : ℝ) • ((D_x * Matrix.diagonal y) *ᵥ y) := by
  rw [burgersRhs_apply, ← Matrix.mulVec_mulVec]; congr 2; ext i; rw [Matrix.mulVec_diagonal, sq]
/-- Exact Jacobian matrix `-(D_x * diag(yBar))` of `burgersRhs D_x` at `yBar`. -/
def burgersJacobianMatrix {N : ℕ} (D_x : Matrix (Fin N) (Fin N) ℝ) (yBar : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ := -(D_x * Matrix.diagonal yBar)
lemma burgersJacobianMatrix_def {N : ℕ} (D_x : Matrix (Fin N) (Fin N) ℝ) (yBar : Fin N → ℝ) :
    burgersJacobianMatrix D_x yBar = -(D_x * Matrix.diagonal yBar) := by rfl
@[simp, grind =] lemma burgersJacobianMatrix_apply {N : ℕ} (D_x : Matrix (Fin N) (Fin N) ℝ)
    (yBar : Fin N → ℝ) (i j : Fin N) :
    burgersJacobianMatrix D_x yBar i j = -(D_x i j * yBar j) := by
  simp [burgersJacobianMatrix_def, Matrix.mul_diagonal]
/-- Continuous linear Jacobian map of `burgersRhs D_x` at `yBar` on `Fin N → ℝ`. -/
noncomputable def burgersJacobianCLM {N : ℕ} (D_x : Matrix (Fin N) (Fin N) ℝ)
    (yBar : Fin N → ℝ) : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  (Matrix.toLin' (burgersJacobianMatrix D_x yBar)).toContinuousLinearMap
lemma burgersJacobianCLM_def {N : ℕ} (D_x : Matrix (Fin N) (Fin N) ℝ) (yBar : Fin N → ℝ) :
    burgersJacobianCLM D_x yBar =
      (Matrix.toLin' (burgersJacobianMatrix D_x yBar)).toContinuousLinearMap := by rfl
@[simp, grind =] lemma burgersJacobianCLM_apply {N : ℕ} (D_x : Matrix (Fin N) (Fin N) ℝ)
    (yBar v : Fin N → ℝ) :
    burgersJacobianCLM D_x yBar v = burgersJacobianMatrix D_x yBar *ᵥ v := by rfl
/-- First-order Taylor linearization of `burgersRhs D_x` around `yBar`. -/
noncomputable def burgersLinearized {N : ℕ} (D_x : Matrix (Fin N) (Fin N) ℝ)
    (yBar y : Fin N → ℝ) : Fin N → ℝ :=
  burgersRhs D_x yBar + burgersJacobianMatrix D_x yBar *ᵥ (y - yBar)
lemma burgersLinearized_def {N : ℕ} (D_x : Matrix (Fin N) (Fin N) ℝ) (yBar : Fin N → ℝ) :
    burgersLinearized D_x yBar =
      fun y ↦ burgersRhs D_x yBar + burgersJacobianMatrix D_x yBar *ᵥ (y - yBar) := by rfl
@[simp, grind =] lemma burgersLinearized_apply {N : ℕ} (D_x : Matrix (Fin N) (Fin N) ℝ)
    (yBar y : Fin N → ℝ) : burgersLinearized D_x yBar y =
      burgersRhs D_x yBar + burgersJacobianMatrix D_x yBar *ᵥ (y - yBar) := by rfl
/-- Exact multivariable Fréchet derivative of `burgersRhs D_x` at any state `yBar`. -/
theorem hasFDerivAt_burgersRhs {N : ℕ} (D_x : Matrix (Fin N) (Fin N) ℝ) (yBar : Fin N → ℝ) :
    HasFDerivAt (burgersRhs D_x) (burgersJacobianCLM D_x yBar) yBar := by
  let L : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
    -(1 / 2 : ℝ) • (Matrix.toLin' D_x).toContinuousLinearMap
  let sqDeriv : Fin N → (Fin N → ℝ) →L[ℝ] ℝ := fun i ↦ (2 * yBar i) • ContinuousLinearMap.proj i
  have hsq : HasFDerivAt (fun (y : Fin N → ℝ) (i : Fin N) ↦ y i ^ 2)
      (ContinuousLinearMap.pi sqDeriv) yBar := by
    rw [hasFDerivAt_pi]; intro i
    have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).hasFDerivAt
      (x := yBar)
    exact (hp.pow 2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [sqDeriv, mul_assoc])
  have hcomp := (L.hasFDerivAt (x := fun i ↦ yBar i ^ 2)).comp yBar hsq
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  change -(1 / 2 : ℝ) • (D_x *ᵥ fun i ↦ (2 * yBar i) * v i) = -(D_x * Matrix.diagonal yBar) *ᵥ v
  rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul, ← Matrix.mulVec_neg]
  congr 1; ext i
  simp only [Pi.smul_apply, Pi.neg_apply, Matrix.mulVec_diagonal, smul_eq_mul]; ring
/-- Componentwise square formula for the Burgers Taylor-linearization perturbation. -/
theorem perturbation_burgersRhs_eq_sq {N : ℕ} (D_x : Matrix (Fin N) (Fin N) ℝ)
    (yBar y : Fin N → ℝ) :
    perturbation (burgersRhs D_x) (burgersLinearized D_x yBar) y =
      -(1 / 2 : ℝ) • (D_x *ᵥ fun i ↦ (yBar i - y i) ^ 2) := by
  rw [perturbation_apply, burgersRhs_apply, burgersLinearized_apply, burgersRhs_apply,
    burgersJacobianMatrix_def, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]
  have hvec : (-(1 / 2 : ℝ) • (D_x *ᵥ fun i ↦ y i ^ 2)) -
      (-(1 / 2 : ℝ) • (D_x *ᵥ fun i ↦ yBar i ^ 2) +
        -(D_x *ᵥ (Matrix.diagonal yBar *ᵥ (y - yBar)))) =
      D_x *ᵥ fun i ↦
        -(1 / 2 : ℝ) * y i ^ 2 - (-(1 / 2 : ℝ) * yBar i ^ 2 - yBar i * (y i - yBar i)) := by
    rw [← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_neg, ← Matrix.mulVec_add,
      ← Matrix.mulVec_sub]
    congr 1; ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Matrix.mulVec_diagonal,
      smul_eq_mul]; ring
  rw [hvec, ← Matrix.mulVec_smul]; congr 1; ext i
  simp only [Pi.smul_apply, smul_eq_mul]; ring
/-- Matrix-diagonal perturbation identity using `onesVec N`. -/
theorem perturbation_burgersRhs_eq {N : ℕ} (D_x : Matrix (Fin N) (Fin N) ℝ)
    (yBar y : Fin N → ℝ) :
    perturbation (burgersRhs D_x) (burgersLinearized D_x yBar) y =
      -(1 / 2 : ℝ) • (D_x *ᵥ ((Matrix.diagonal yBar - Matrix.diagonal y) ^ 2 *ᵥ onesVec N)) := by
  rw [perturbation_burgersRhs_eq_sq]
  have hdiag : Matrix.diagonal yBar - Matrix.diagonal y = Matrix.diagonal (yBar - y) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag, Matrix.diagonal_pow]; congr 2; ext i
  rw [Matrix.mulVec_diagonal, onesVec_apply, mul_one, Pi.pow_apply, Pi.sub_apply]
/-- Quadratic sup-norm bound on the Burgers Taylor-linearization perturbation. -/
theorem norm_perturbation_burgersRhs_le {N : ℕ} (D_x : Matrix (Fin N) (Fin N) ℝ)
    (yBar y : Fin N → ℝ) :
    ‖perturbation (burgersRhs D_x) (burgersLinearized D_x yBar) y‖ ≤
      (1 / 2) * ‖(Matrix.toLin' D_x).toContinuousLinearMap‖ * ‖y - yBar‖ ^ 2 := by
  let L : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) := (Matrix.toLin' D_x).toContinuousLinearMap
  have hw : ‖fun i : Fin N ↦ (yBar i - y i) ^ 2‖ ≤ ‖y - yBar‖ ^ 2 := by
    refine (pi_norm_le_iff_of_nonneg (sq_nonneg _)).mpr fun i ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), show (yBar i - y i) ^ 2 = ‖(y - yBar) i‖ ^ 2 by
      rw [Pi.sub_apply, Real.norm_eq_abs, sq_abs]; ring]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (y - yBar) i) 2
  rw [perturbation_burgersRhs_eq_sq, norm_smul, norm_neg,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  have hL : ‖D_x *ᵥ fun i ↦ (yBar i - y i) ^ 2‖ ≤ ‖L‖ * ‖y - yBar‖ ^ 2 :=
    (L.le_opNorm (fun i ↦ (yBar i - y i) ^ 2)).trans
      (mul_le_mul_of_nonneg_left hw (norm_nonneg L))
  simpa [L, mul_assoc] using mul_le_mul_of_nonneg_left hL (by positivity : (0 : ℝ) ≤ 1 / 2)
/-- Static frozen-Jacobian pencil `I + (μ * dt) • (D_x * diag(y₀))` for inviscid Burgers. -/
def burgersFrozenJacobianPencil {N : ℕ} (D_x : Matrix (Fin N) (Fin N) ℝ) (y₀ : Fin N → ℝ)
    (μ dt : ℝ) : Matrix (Fin N) (Fin N) ℝ := 1 + (μ * dt) • (D_x * Matrix.diagonal y₀)
lemma burgersFrozenJacobianPencil_def {N : ℕ} (D_x : Matrix (Fin N) (Fin N) ℝ) (y₀ : Fin N → ℝ)
    (μ dt : ℝ) :
    burgersFrozenJacobianPencil D_x y₀ μ dt = 1 + (μ * dt) • (D_x * Matrix.diagonal y₀) := by rfl
/-- `burgersFrozenJacobianPencil` equals `I - (μ * dt) • burgersJacobianMatrix D_x y₀`. -/
theorem burgersFrozenJacobianPencil_eq_one_sub {N : ℕ} (D_x : Matrix (Fin N) (Fin N) ℝ)
    (y₀ : Fin N → ℝ) (μ dt : ℝ) :
    burgersFrozenJacobianPencil D_x y₀ μ dt = 1 - (μ * dt) • burgersJacobianMatrix D_x y₀ := by
  rw [burgersFrozenJacobianPencil_def, burgersJacobianMatrix_def, smul_neg, sub_neg_eq_add]
/-- Static EIN advection matrix pencil `I + (μ * dt) • D_x` for inviscid Burgers. -/
def burgersEINPencil {N : ℕ} (D_x : Matrix (Fin N) (Fin N) ℝ) (μ dt : ℝ) :
    Matrix (Fin N) (Fin N) ℝ := 1 + (μ * dt) • D_x
lemma burgersEINPencil_def {N : ℕ} (D_x : Matrix (Fin N) (Fin N) ℝ) (μ dt : ℝ) :
    burgersEINPencil D_x μ dt = 1 + (μ * dt) • D_x := by rfl
@[simp, grind =] theorem burgersFrozenJacobianPencil_zero_mu {N : ℕ}
    (D_x : Matrix (Fin N) (Fin N) ℝ) (y₀ : Fin N → ℝ) (dt : ℝ) :
    burgersFrozenJacobianPencil D_x y₀ 0 dt = 1 := by simp [burgersFrozenJacobianPencil_def]
@[simp, grind =] theorem burgersEINPencil_zero_mu {N : ℕ} (D_x : Matrix (Fin N) (Fin N) ℝ)
    (dt : ℝ) : burgersEINPencil D_x 0 dt = 1 := by simp [burgersEINPencil_def]
end InviscidBurgers

/-! ### Part 3: Semi-Discrete Shallow Water Equations -/
section ShallowWater
/-- Momentum-flux vector `(y_μ^2 / y_η) + (1 / 2) y_η^2` of the 1D shallow water system. -/
noncomputable def shallowWaterFlux {N : ℕ} (y_η y_μ : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ y_μ i ^ 2 / y_η i + (1 / 2) * y_η i ^ 2
lemma shallowWaterFlux_def {N : ℕ} (y_η y_μ : Fin N → ℝ) :
    shallowWaterFlux y_η y_μ = fun i ↦ y_μ i ^ 2 / y_η i + (1 / 2) * y_η i ^ 2 := by rfl
@[simp, grind =] lemma shallowWaterFlux_apply {N : ℕ} (y_η y_μ : Fin N → ℝ) (i : Fin N) :
    shallowWaterFlux y_η y_μ i = y_μ i ^ 2 / y_η i + (1 / 2) * y_η i ^ 2 := by rfl
/-- Semi-discrete shallow water right-hand side `(-D_x y_μ, -D_x flux(y_η, y_μ))`. -/
noncomputable def shallowWaterRhs {N : ℕ} (D_x : Matrix (Fin N) (Fin N) ℝ)
    (y : (Fin N → ℝ) × (Fin N → ℝ)) : (Fin N → ℝ) × (Fin N → ℝ) :=
  (-(D_x *ᵥ y.2), -(D_x *ᵥ shallowWaterFlux y.1 y.2))
lemma shallowWaterRhs_def {N : ℕ} (D_x : Matrix (Fin N) (Fin N) ℝ) :
    shallowWaterRhs D_x = fun y ↦ (-(D_x *ᵥ y.2), -(D_x *ᵥ shallowWaterFlux y.1 y.2)) := by rfl
@[simp, grind =] lemma shallowWaterRhs_apply {N : ℕ} (D_x : Matrix (Fin N) (Fin N) ℝ)
    (y : (Fin N → ℝ) × (Fin N → ℝ)) :
    shallowWaterRhs D_x y = (-(D_x *ᵥ y.2), -(D_x *ᵥ shallowWaterFlux y.1 y.2)) := by rfl
/-- `2 × 2` block Jacobian matrix of `shallowWaterRhs D_x` at `yBar` on `Fin N ⊕ Fin N`. -/
noncomputable def shallowWaterJacobianBlock {N : ℕ} (D_x : Matrix (Fin N) (Fin N) ℝ)
    (yBar : (Fin N → ℝ) × (Fin N → ℝ)) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks 0 (-D_x)
    (D_x * ((Matrix.diagonal fun i ↦ yBar.2 i / yBar.1 i) ^ 2 - Matrix.diagonal yBar.1))
    (-(2 : ℝ) • (D_x * Matrix.diagonal fun i ↦ yBar.2 i / yBar.1 i))
lemma shallowWaterJacobianBlock_def {N : ℕ} (D_x : Matrix (Fin N) (Fin N) ℝ)
    (yBar : (Fin N → ℝ) × (Fin N → ℝ)) :
    shallowWaterJacobianBlock D_x yBar =
      Matrix.fromBlocks 0 (-D_x)
        (D_x * ((Matrix.diagonal fun i ↦ yBar.2 i / yBar.1 i) ^ 2 - Matrix.diagonal yBar.1))
        (-(2 : ℝ) • (D_x * Matrix.diagonal fun i ↦ yBar.2 i / yBar.1 i)) := by rfl
/-- Continuous linear Jacobian operator of `shallowWaterRhs D_x` at `yBar`. -/
noncomputable def shallowWaterJacobianCLM {N : ℕ} (D_x : Matrix (Fin N) (Fin N) ℝ)
    (yBar : (Fin N → ℝ) × (Fin N → ℝ)) :
    ((Fin N → ℝ) × (Fin N → ℝ)) →L[ℝ] ((Fin N → ℝ) × (Fin N → ℝ)) :=
  let L12 := -(Matrix.toLin' D_x).toContinuousLinearMap
  let L21 := (Matrix.toLin'
    (D_x * ((Matrix.diagonal fun i ↦ yBar.2 i / yBar.1 i) ^ 2 -
      Matrix.diagonal yBar.1))).toContinuousLinearMap
  let L22 := (Matrix.toLin'
    (-(2 : ℝ) • (D_x * Matrix.diagonal fun i ↦ yBar.2 i / yBar.1 i))).toContinuousLinearMap
  ContinuousLinearMap.prod
    (L12.comp (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ)))
    (L21.comp (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ)) +
      L22.comp (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ)))
@[simp, grind =] lemma shallowWaterJacobianCLM_apply {N : ℕ} (D_x : Matrix (Fin N) (Fin N) ℝ)
    (yBar v : (Fin N → ℝ) × (Fin N → ℝ)) :
    shallowWaterJacobianCLM D_x yBar v =
      (-(D_x *ᵥ v.2),
        (D_x * ((Matrix.diagonal fun i ↦ yBar.2 i / yBar.1 i) ^ 2 -
          Matrix.diagonal yBar.1)) *ᵥ v.1 +
          (-(2 : ℝ) • (D_x * Matrix.diagonal fun i ↦ yBar.2 i / yBar.1 i)) *ᵥ v.2) := by rfl
/-- Block matrix-vector compatibility between `shallowWaterJacobianBlock` and
`shallowWaterJacobianCLM`. -/
theorem shallowWaterJacobianBlock_mulVec_sumElim {N : ℕ} (D_x : Matrix (Fin N) (Fin N) ℝ)
    (yBar v : (Fin N → ℝ) × (Fin N → ℝ)) :
    shallowWaterJacobianBlock D_x yBar *ᵥ Sum.elim v.1 v.2 =
      Sum.elim (shallowWaterJacobianCLM D_x yBar v).1 (shallowWaterJacobianCLM D_x yBar v).2 := by
  rw [shallowWaterJacobianBlock_def, Matrix.fromBlocks_mulVec, shallowWaterJacobianCLM_apply]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, zero_add,
    Matrix.neg_mulVec]
/-- First-order Taylor linearization of `shallowWaterRhs D_x` around `yBar`. -/
noncomputable def shallowWaterLinearized {N : ℕ} (D_x : Matrix (Fin N) (Fin N) ℝ)
    (yBar y : (Fin N → ℝ) × (Fin N → ℝ)) : (Fin N → ℝ) × (Fin N → ℝ) :=
  shallowWaterRhs D_x yBar + shallowWaterJacobianCLM D_x yBar (y - yBar)
lemma shallowWaterLinearized_def {N : ℕ} (D_x : Matrix (Fin N) (Fin N) ℝ)
    (yBar : (Fin N → ℝ) × (Fin N → ℝ)) :
    shallowWaterLinearized D_x yBar =
      fun y ↦ shallowWaterRhs D_x yBar + shallowWaterJacobianCLM D_x yBar (y - yBar) := by rfl
@[simp, grind =] lemma shallowWaterLinearized_apply {N : ℕ} (D_x : Matrix (Fin N) (Fin N) ℝ)
    (yBar y : (Fin N → ℝ) × (Fin N → ℝ)) :
    shallowWaterLinearized D_x yBar y =
      shallowWaterRhs D_x yBar + shallowWaterJacobianCLM D_x yBar (y - yBar) := by rfl
/-- Exact Fréchet derivative of `shallowWaterRhs D_x` whenever `∀ i, yBar.1 i ≠ 0`. -/
theorem hasFDerivAt_shallowWaterRhs {N : ℕ} (D_x : Matrix (Fin N) (Fin N) ℝ)
    {yBar : (Fin N → ℝ) × (Fin N → ℝ)} (hη : ∀ i : Fin N, yBar.1 i ≠ 0) :
    HasFDerivAt (shallowWaterRhs D_x) (shallowWaterJacobianCLM D_x yBar) yBar := by
  let negDx : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) := -(Matrix.toLin' D_x).toContinuousLinearMap
  let pη : Fin N → ((Fin N → ℝ) × (Fin N → ℝ)) →L[ℝ] ℝ := fun i ↦
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ))
  let pμ : Fin N → ((Fin N → ℝ) × (Fin N → ℝ)) →L[ℝ] ℝ := fun i ↦
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ))
  let fluxDeriv : Fin N → ((Fin N → ℝ) × (Fin N → ℝ)) →L[ℝ] ℝ := fun i ↦
    (-((yBar.2 i / yBar.1 i) ^ 2 - yBar.1 i)) • pη i + (2 * (yBar.2 i / yBar.1 i)) • pμ i
  have hflux : HasFDerivAt (fun y : (Fin N → ℝ) × (Fin N → ℝ) ↦ shallowWaterFlux y.1 y.2)
      (ContinuousLinearMap.pi fluxDeriv) yBar := by
    rw [hasFDerivAt_pi]; intro i
    have h1 : HasFDerivAt (fun y : (Fin N → ℝ) × (Fin N → ℝ) ↦ y.2 i ^ 2)
        ((2 * yBar.2 i) • pμ i) yBar :=
      ((pμ i).hasFDerivAt.pow 2).congr_fderiv <| ContinuousLinearMap.ext fun v ↦ by
        change (2 • yBar.2 i ^ 1) * v.2 i = (2 * yBar.2 i) * v.2 i; rw [nsmul_eq_mul]; ring
    have hinv : HasFDerivAt (fun y : (Fin N → ℝ) × (Fin N → ℝ) ↦ (y.1 i)⁻¹)
        (-(yBar.1 i ^ 2)⁻¹ • pη i) yBar :=
      (hasDerivAt_inv (hη i)).comp_hasFDerivAt yBar (pη i).hasFDerivAt
    have hquot := h1.mul hinv
    have h2 : HasFDerivAt (fun y : (Fin N → ℝ) × (Fin N → ℝ) ↦ (1 / 2 : ℝ) * y.1 i ^ 2)
        (yBar.1 i • pη i) yBar := by
      have hp2 : HasFDerivAt (fun y : (Fin N → ℝ) × (Fin N → ℝ) ↦ y.1 i ^ 2)
          ((2 * yBar.1 i) • pη i) yBar :=
        ((pη i).hasFDerivAt.pow 2).congr_fderiv <| ContinuousLinearMap.ext fun v ↦ by
          change (2 • yBar.1 i ^ 1) * v.1 i = (2 * yBar.1 i) * v.1 i; rw [nsmul_eq_mul]; ring
      exact (hp2.const_mul (1 / 2 : ℝ)).congr_fderiv <| ContinuousLinearMap.ext fun v ↦ by
        change (1 / 2 : ℝ) * ((2 * yBar.1 i) * v.1 i) = yBar.1 i * v.1 i; ring
    have hev : (fun y : (Fin N → ℝ) × (Fin N → ℝ) ↦ y.2 i ^ 2 * (y.1 i)⁻¹ + (1 / 2) * y.1 i ^ 2)
        =ᶠ[nhds yBar] (fun y ↦ shallowWaterFlux y.1 y.2 i) :=
      Filter.Eventually.of_forall fun y ↦ show
        y.2 i ^ 2 * (y.1 i)⁻¹ + (1 / 2) * y.1 i ^ 2 = shallowWaterFlux y.1 y.2 i by
          rw [shallowWaterFlux_apply]; ring
    refine ((hquot.add h2).congr_of_eventuallyEq hev.symm).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    change yBar.2 i ^ 2 * (-(yBar.1 i ^ 2)⁻¹ * v.1 i) + (yBar.1 i)⁻¹ * ((2 * yBar.2 i) * v.2 i) +
        yBar.1 i * v.1 i =
      (-((yBar.2 i / yBar.1 i) ^ 2 - yBar.1 i)) * v.1 i + (2 * (yBar.2 i / yBar.1 i)) * v.2 i
    have hηi := hη i; field_simp [hηi]; ring
  have hf1 := (negDx.comp (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ))).hasFDerivAt
    (x := yBar)
  have hf2 := (negDx.hasFDerivAt (x := shallowWaterFlux yBar.1 yBar.2)).comp yBar hflux
  refine (hf1.prodMk hf2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ Prod.ext rfl ?_)
  change -(D_x *ᵥ fun i ↦
      (-((yBar.2 i / yBar.1 i) ^ 2 - yBar.1 i)) * v.1 i + (2 * (yBar.2 i / yBar.1 i)) * v.2 i) =
    (D_x * ((Matrix.diagonal fun i ↦ yBar.2 i / yBar.1 i) ^ 2 - Matrix.diagonal yBar.1)) *ᵥ v.1 +
      (-(2 : ℝ) • (D_x * Matrix.diagonal fun i ↦ yBar.2 i / yBar.1 i)) *ᵥ v.2
  rw [← Matrix.mulVec_neg, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_smul, ← Matrix.mulVec_add]
  congr 1; ext i
  simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, Matrix.sub_mulVec, Matrix.diagonal_pow,
    Matrix.mulVec_diagonal, Pi.pow_apply, Pi.sub_apply, smul_eq_mul]; ring
/-- Exact Taylor-linearization perturbation identity for the shallow water equations whenever
both `yBar.1` and `y.1` are componentwise non-zero. -/
theorem perturbation_shallowWaterRhs_eq {N : ℕ} (D_x : Matrix (Fin N) (Fin N) ℝ)
    {yBar y : (Fin N → ℝ) × (Fin N → ℝ)} (hyBar : ∀ i : Fin N, yBar.1 i ≠ 0)
    (hy : ∀ i : Fin N, y.1 i ≠ 0) :
    perturbation (shallowWaterRhs D_x) (shallowWaterLinearized D_x yBar) y =
      (0, -(D_x *ᵥ fun i ↦
        ((y.2 i - yBar.2 i) - (yBar.2 i / yBar.1 i) * (y.1 i - yBar.1 i)) ^ 2 / y.1 i +
          (1 / 2) * (y.1 i - yBar.1 i) ^ 2)) := by
  rw [perturbation_apply, shallowWaterLinearized_apply, shallowWaterRhs_apply,
    shallowWaterRhs_apply, shallowWaterJacobianCLM_apply]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sub, Prod.fst_add, Prod.snd_sub, Matrix.mulVec_sub]; abel
  · change -(D_x *ᵥ shallowWaterFlux y.1 y.2) -
        (-(D_x *ᵥ shallowWaterFlux yBar.1 yBar.2) +
          ((D_x * ((Matrix.diagonal fun i ↦ yBar.2 i / yBar.1 i) ^ 2 -
            Matrix.diagonal yBar.1)) *ᵥ (y.1 - yBar.1) +
            (-(2 : ℝ) • (D_x * Matrix.diagonal fun i ↦ yBar.2 i / yBar.1 i)) *ᵥ
              (y.2 - yBar.2))) =
      -(D_x *ᵥ fun i ↦
        ((y.2 i - yBar.2 i) - (yBar.2 i / yBar.1 i) * (y.1 i - yBar.1 i)) ^ 2 / y.1 i +
          (1 / 2) * (y.1 i - yBar.1 i) ^ 2)
    rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
    simp_rw [← Matrix.mulVec_neg, ← Matrix.mulVec_add, ← Matrix.mulVec_sub]
    congr 1; ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, shallowWaterFlux_apply,
      Matrix.sub_mulVec, Matrix.diagonal_pow, Matrix.mulVec_diagonal, Pi.pow_apply, smul_eq_mul]
    have hη0 := hyBar i; have hη := hy i; field_simp [hη0, hη]; ring
/-- Quadratic sup-norm bound on the shallow water linearization perturbation under uniform
positive water depth `0 < ηMin ≤ y.1 i` and `yBar.1 i ≠ 0`. -/
theorem norm_perturbation_shallowWaterRhs_le {N : ℕ} (D_x : Matrix (Fin N) (Fin N) ℝ)
    {yBar y : (Fin N → ℝ) × (Fin N → ℝ)} {ηMin : ℝ} (hηMin : 0 < ηMin)
    (hy : ∀ i : Fin N, ηMin ≤ y.1 i) (hyBar : ∀ i : Fin N, yBar.1 i ≠ 0) :
    ‖perturbation (shallowWaterRhs D_x) (shallowWaterLinearized D_x yBar) y‖ ≤
      ‖(Matrix.toLin' D_x).toContinuousLinearMap‖ *
        ((1 + ‖fun j : Fin N ↦ yBar.2 j / yBar.1 j‖) ^ 2 / ηMin + 1 / 2) * ‖y - yBar‖ ^ 2 := by
  have hy_ne : ∀ i : Fin N, y.1 i ≠ 0 := fun i ↦ (hηMin.trans_le (hy i)).ne'
  rw [perturbation_shallowWaterRhs_eq D_x hyBar hy_ne, Prod.norm_def, norm_zero, norm_neg,
    max_eq_right (norm_nonneg _)]
  let L : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) := (Matrix.toLin' D_x).toContinuousLinearMap
  let uBar : Fin N → ℝ := fun j ↦ yBar.2 j / yBar.1 j
  let C : ℝ := (1 + ‖uBar‖) ^ 2 / ηMin + 1 / 2
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let rem : Fin N → ℝ := fun i ↦
    ((y.2 i - yBar.2 i) - uBar i * (y.1 i - yBar.1 i)) ^ 2 / y.1 i +
      (1 / 2) * (y.1 i - yBar.1 i) ^ 2
  have hrem : ‖rem‖ ≤ C * ‖y - yBar‖ ^ 2 := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC (sq_nonneg _))).mpr fun i ↦ ?_
    have hyi_pos : 0 < y.1 i := hηMin.trans_le (hy i)
    rw [Real.norm_of_nonneg (by dsimp only [rem]; positivity)]
    have hd1 : |y.1 i - yBar.1 i| ≤ ‖y - yBar‖ :=
      (norm_le_pi_norm (y.1 - yBar.1) i).trans (norm_fst_le (y - yBar))
    have hd2 : |y.2 i - yBar.2 i| ≤ ‖y - yBar‖ :=
      (norm_le_pi_norm (y.2 - yBar.2) i).trans (norm_snd_le (y - yBar))
    have hlin : |(y.2 i - yBar.2 i) - uBar i * (y.1 i - yBar.1 i)| ≤
        (1 + ‖uBar‖) * ‖y - yBar‖ := by
      calc |(y.2 i - yBar.2 i) - uBar i * (y.1 i - yBar.1 i)|
          ≤ |y.2 i - yBar.2 i| + |uBar i| * |y.1 i - yBar.1 i| := by
            simpa [abs_mul] using abs_sub (y.2 i - yBar.2 i) (uBar i * (y.1 i - yBar.1 i))
        _ ≤ ‖y - yBar‖ + ‖uBar‖ * ‖y - yBar‖ := add_le_add hd2
          (mul_le_mul (norm_le_pi_norm uBar i) hd1 (abs_nonneg _) (norm_nonneg _))
        _ = (1 + ‖uBar‖) * ‖y - yBar‖ := by ring
    have hsq1 : ((y.2 i - yBar.2 i) - uBar i * (y.1 i - yBar.1 i)) ^ 2 ≤
        (1 + ‖uBar‖) ^ 2 * ‖y - yBar‖ ^ 2 := by
      simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hlin 2
    have hdiv : ((y.2 i - yBar.2 i) - uBar i * (y.1 i - yBar.1 i)) ^ 2 / y.1 i ≤
        ((1 + ‖uBar‖) ^ 2 / ηMin) * ‖y - yBar‖ ^ 2 :=
      (div_le_div_of_nonneg_left (sq_nonneg _) hηMin (hy i)).trans
        ((div_le_div_of_nonneg_right hsq1 hηMin.le).trans_eq (by ring))
    have hsq2 : (1 / 2 : ℝ) * (y.1 i - yBar.1 i) ^ 2 ≤ (1 / 2) * ‖y - yBar‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd1 2)
        (by positivity)
    dsimp only [rem, C]; linarith
  have hL : ‖D_x *ᵥ rem‖ ≤ ‖L‖ * (C * ‖y - yBar‖ ^ 2) :=
    (L.le_opNorm rem).trans (mul_le_mul_of_nonneg_left hrem (norm_nonneg L))
  simpa [L, C, uBar, rem, mul_assoc] using hL
end ShallowWater

/-! ### Part 4: Semi-Discrete Porous Medium Equation -/
section PorousMedium
/-- Semi-discrete cubic porous medium right-hand side `f(y) = D_xx *ᵥ y^3`. -/
def porousMediumRhs {N : ℕ} (D_xx : Matrix (Fin N) (Fin N) ℝ) (y : Fin N → ℝ) : Fin N → ℝ :=
  D_xx *ᵥ fun i ↦ y i ^ 3
lemma porousMediumRhs_def {N : ℕ} (D_xx : Matrix (Fin N) (Fin N) ℝ) :
    porousMediumRhs D_xx = fun y ↦ D_xx *ᵥ fun i ↦ y i ^ 3 := by rfl
@[simp, grind =] lemma porousMediumRhs_apply {N : ℕ} (D_xx : Matrix (Fin N) (Fin N) ℝ)
    (y : Fin N → ℝ) : porousMediumRhs D_xx y = D_xx *ᵥ fun i ↦ y i ^ 3 := by rfl
/-- Exact Jacobian matrix `3 • (D_xx * diag(yBar)^2)` of `porousMediumRhs D_xx` at `yBar`. -/
def porousMediumJacobianMatrix {N : ℕ} (D_xx : Matrix (Fin N) (Fin N) ℝ) (yBar : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ := (3 : ℝ) • (D_xx * Matrix.diagonal yBar ^ 2)
lemma porousMediumJacobianMatrix_def {N : ℕ} (D_xx : Matrix (Fin N) (Fin N) ℝ)
    (yBar : Fin N → ℝ) :
    porousMediumJacobianMatrix D_xx yBar = (3 : ℝ) • (D_xx * Matrix.diagonal yBar ^ 2) := by rfl
@[simp, grind =] lemma porousMediumJacobianMatrix_apply {N : ℕ} (D_xx : Matrix (Fin N) (Fin N) ℝ)
    (yBar : Fin N → ℝ) (i j : Fin N) :
    porousMediumJacobianMatrix D_xx yBar i j = 3 * (D_xx i j * yBar j ^ 2) := by
  simp [porousMediumJacobianMatrix_def, Matrix.diagonal_pow, Matrix.mul_diagonal]
/-- Continuous linear Jacobian map of `porousMediumRhs D_xx` at `yBar` on `Fin N → ℝ`. -/
noncomputable def porousMediumJacobianCLM {N : ℕ} (D_xx : Matrix (Fin N) (Fin N) ℝ)
    (yBar : Fin N → ℝ) : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  (Matrix.toLin' (porousMediumJacobianMatrix D_xx yBar)).toContinuousLinearMap
lemma porousMediumJacobianCLM_def {N : ℕ} (D_xx : Matrix (Fin N) (Fin N) ℝ) (yBar : Fin N → ℝ) :
    porousMediumJacobianCLM D_xx yBar =
      (Matrix.toLin' (porousMediumJacobianMatrix D_xx yBar)).toContinuousLinearMap := by rfl
@[simp, grind =] lemma porousMediumJacobianCLM_apply {N : ℕ} (D_xx : Matrix (Fin N) (Fin N) ℝ)
    (yBar v : Fin N → ℝ) :
    porousMediumJacobianCLM D_xx yBar v = porousMediumJacobianMatrix D_xx yBar *ᵥ v := by rfl
/-- First-order Taylor linearization of `porousMediumRhs D_xx` around `yBar`. -/
def porousMediumLinearized {N : ℕ} (D_xx : Matrix (Fin N) (Fin N) ℝ) (yBar y : Fin N → ℝ) :
    Fin N → ℝ :=
  porousMediumRhs D_xx yBar + porousMediumJacobianMatrix D_xx yBar *ᵥ (y - yBar)
lemma porousMediumLinearized_def {N : ℕ} (D_xx : Matrix (Fin N) (Fin N) ℝ) (yBar : Fin N → ℝ) :
    porousMediumLinearized D_xx yBar =
      fun y ↦ porousMediumRhs D_xx yBar + porousMediumJacobianMatrix D_xx yBar *ᵥ (y - yBar) := by
  rfl
@[simp, grind =] lemma porousMediumLinearized_apply {N : ℕ} (D_xx : Matrix (Fin N) (Fin N) ℝ)
    (yBar y : Fin N → ℝ) : porousMediumLinearized D_xx yBar y =
      porousMediumRhs D_xx yBar + porousMediumJacobianMatrix D_xx yBar *ᵥ (y - yBar) := by rfl
/-- Exact multivariable Fréchet derivative of `porousMediumRhs D_xx` at any state `yBar`. -/
theorem hasFDerivAt_porousMediumRhs {N : ℕ} (D_xx : Matrix (Fin N) (Fin N) ℝ)
    (yBar : Fin N → ℝ) :
    HasFDerivAt (porousMediumRhs D_xx) (porousMediumJacobianCLM D_xx yBar) yBar := by
  let L : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) := (Matrix.toLin' D_xx).toContinuousLinearMap
  let cubeDeriv : Fin N → (Fin N → ℝ) →L[ℝ] ℝ := fun i ↦
    (3 * yBar i ^ 2) • ContinuousLinearMap.proj i
  have hcube : HasFDerivAt (fun (y : Fin N → ℝ) (i : Fin N) ↦ y i ^ 3)
      (ContinuousLinearMap.pi cubeDeriv) yBar := by
    rw [hasFDerivAt_pi]; intro i
    have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).hasFDerivAt
      (x := yBar)
    exact (hp.pow 3).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [cubeDeriv, mul_assoc])
  have hcomp := (L.hasFDerivAt (x := fun i ↦ yBar i ^ 3)).comp yBar hcube
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  change D_xx *ᵥ (fun i ↦ (3 * yBar i ^ 2) * v i) =
    ((3 : ℝ) • (D_xx * Matrix.diagonal yBar ^ 2)) *ᵥ v
  rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
  congr 1; ext i
  simp only [Pi.smul_apply, Matrix.diagonal_pow, Matrix.mulVec_diagonal, Pi.pow_apply,
    smul_eq_mul]
  ring
/-- Exact cubic Taylor-perturbation identity for the porous medium equation. -/
theorem perturbation_porousMediumRhs_eq {N : ℕ} (D_xx : Matrix (Fin N) (Fin N) ℝ)
    (yBar y : Fin N → ℝ) :
    perturbation (porousMediumRhs D_xx) (porousMediumLinearized D_xx yBar) y =
      D_xx *ᵥ fun i ↦ (y i - yBar i) ^ 2 * (y i + 2 * yBar i) := by
  rw [perturbation_apply, porousMediumRhs_apply, porousMediumLinearized_apply,
    porousMediumRhs_apply, porousMediumJacobianMatrix_def, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul, ← Matrix.mulVec_add, ← Matrix.mulVec_sub]
  congr 1; ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.diagonal_pow,
    Matrix.mulVec_diagonal, Pi.pow_apply]; ring
/-- Explicit quadratic sup-norm bound on the porous medium Taylor-linearization perturbation. -/
theorem norm_perturbation_porousMediumRhs_le {N : ℕ} (D_xx : Matrix (Fin N) (Fin N) ℝ)
    (yBar y : Fin N → ℝ) :
    ‖perturbation (porousMediumRhs D_xx) (porousMediumLinearized D_xx yBar) y‖ ≤
      ‖(Matrix.toLin' D_xx).toContinuousLinearMap‖ *
        (‖y - yBar‖ ^ 2 * (‖y‖ + 2 * ‖yBar‖)) := by
  let L : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) := (Matrix.toLin' D_xx).toContinuousLinearMap
  let rem : Fin N → ℝ := fun i ↦ (y i - yBar i) ^ 2 * (y i + 2 * yBar i)
  have hrem : ‖rem‖ ≤ ‖y - yBar‖ ^ 2 * (‖y‖ + 2 * ‖yBar‖) := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (sq_nonneg _) (by positivity))).mpr fun i ↦ ?_
    dsimp only [rem]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hd : (y i - yBar i) ^ 2 ≤ ‖y - yBar‖ ^ 2 := by
      simpa [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using
        pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (y - yBar) i) 2
    have hsum : |y i + 2 * yBar i| ≤ ‖y‖ + 2 * ‖yBar‖ := by
      calc |y i + 2 * yBar i| ≤ |y i| + |(2 : ℝ) * yBar i| := abs_add_le _ _
        _ = |y i| + 2 * |yBar i| := by rw [abs_mul]; norm_num
        _ ≤ ‖y‖ + 2 * ‖yBar‖ := add_le_add (norm_le_pi_norm y i)
          (mul_le_mul_of_nonneg_left (norm_le_pi_norm yBar i) (by positivity))
    exact mul_le_mul hd hsum (abs_nonneg _) (sq_nonneg _)
  rw [perturbation_porousMediumRhs_eq]
  exact (L.le_opNorm rem).trans (mul_le_mul_of_nonneg_left hrem (norm_nonneg L))
/-- Static frozen-Jacobian matrix pencil `I - (3 * μ * dt) • (D_xx * diag(y₀)^2)` for the porous
medium equation. -/
def porousMediumFrozenJacobianPencil {N : ℕ} (D_xx : Matrix (Fin N) (Fin N) ℝ) (y₀ : Fin N → ℝ)
    (μ dt : ℝ) : Matrix (Fin N) (Fin N) ℝ := 1 - (3 * μ * dt) • (D_xx * Matrix.diagonal y₀ ^ 2)
lemma porousMediumFrozenJacobianPencil_def {N : ℕ} (D_xx : Matrix (Fin N) (Fin N) ℝ)
    (y₀ : Fin N → ℝ) (μ dt : ℝ) :
    porousMediumFrozenJacobianPencil D_xx y₀ μ dt =
      1 - (3 * μ * dt) • (D_xx * Matrix.diagonal y₀ ^ 2) := by rfl
/-- `porousMediumFrozenJacobianPencil` equals
`I - (μ * dt) • porousMediumJacobianMatrix D_xx y₀`. -/
theorem porousMediumFrozenJacobianPencil_eq_one_sub {N : ℕ} (D_xx : Matrix (Fin N) (Fin N) ℝ)
    (y₀ : Fin N → ℝ) (μ dt : ℝ) :
    porousMediumFrozenJacobianPencil D_xx y₀ μ dt =
      1 - (μ * dt) • porousMediumJacobianMatrix D_xx y₀ := by
  rw [porousMediumFrozenJacobianPencil_def, porousMediumJacobianMatrix_def, smul_smul]
  congr 2; ring
/-- Static EIN diffusion matrix pencil `I - (μ * dt) • D_xx` for the porous medium equation. -/
def porousMediumEINPencil {N : ℕ} (D_xx : Matrix (Fin N) (Fin N) ℝ) (μ dt : ℝ) :
    Matrix (Fin N) (Fin N) ℝ := 1 - (μ * dt) • D_xx
lemma porousMediumEINPencil_def {N : ℕ} (D_xx : Matrix (Fin N) (Fin N) ℝ) (μ dt : ℝ) :
    porousMediumEINPencil D_xx μ dt = 1 - (μ * dt) • D_xx := by rfl
@[simp, grind =] theorem porousMediumFrozenJacobianPencil_zero_mu {N : ℕ}
    (D_xx : Matrix (Fin N) (Fin N) ℝ) (y₀ : Fin N → ℝ) (dt : ℝ) :
    porousMediumFrozenJacobianPencil D_xx y₀ 0 dt = 1 := by
  simp [porousMediumFrozenJacobianPencil_def]
@[simp, grind =] theorem porousMediumEINPencil_zero_mu {N : ℕ} (D_xx : Matrix (Fin N) (Fin N) ℝ)
    (dt : ℝ) : porousMediumEINPencil D_xx 0 dt = 1 := by simp [porousMediumEINPencil_def]
end PorousMedium

end Papers.arxiv_2603_24451
end
