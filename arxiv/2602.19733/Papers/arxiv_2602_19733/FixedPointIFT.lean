module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheheryar Mehmood, Florian Knoll, Peter
   Ochs, "Understanding the Curse of Unrolling", arXiv:2602.19733 (v1),
   https://arxiv.org/abs/2602.19733. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Parametric Fixed-Point Maps, Implicit Differentiation, and Unrolling Recursions

Foundational definitions and preliminary theorems for `arXiv:2602.19733v1` (*Understanding the
Curse of Unrolling*, Section 2), formulated on complete real normed vector spaces `X` and `U`:

1. **Contractivity and partial derivatives** (`ass:FixMap:Contraction`, `rem:FixMap:Contraction`):
   `partialFDerivX`, `partialFDerivU`, `IsC1Contraction`, `IsC1ContractionMap`, uniform partial
   Jacobian bound `‖D_x A(x, u)‖ ≤ ρ(u)`, and Neumann-series invertibility and norm bound for
   `I - B` when `‖B‖ ≤ r < 1`.
2. **Banach fixed-point and implicit function theorem** (`thm:BFPT:IFT`, `eq:IFT`,
   `eq:IFT:FixMap:Derivatives`, `eq:conv:rate`, `itr:FPI`): existence and uniqueness of `x^*(u)`,
   global `C^1`-smoothness, Jacobian formula `D x^*(u) = (I - B(u))⁻¹ C(u)`, fixed-point
   iteration `fpiIter`, and geometric convergence `itrErr k u ≤ ρ(u)^k * itrErr 0 u`.
3. **Derivative smoothness and AD recursions** (`ass:FixMap:Lipschitz:Derivative`,
   `itr:FPI:Forward:Mode`, `eq:reverse-recursion`, `itr:FPI:Forward:Mode:Late:Start`):
   `IsLipschitzDeriv`, `gammaBound`, `fwdJac`, `fwdJacLate`, `revJacVar`, `revJacPrm`, and error
   quantities `fwdErr`, `fwdErrLate`, `revErr`.

## Source correspondence

- `ass:FixMap:Contraction` (`main.tex:142-144`): `IsC1Contraction`, `IsC1ContractionMap`.
- `rem:FixMap:Contraction` (i) (`main.tex:147`): `norm_partialFDerivX_le_of_isC1Contraction`.
- `thm:BFPT:IFT` (`main.tex:163-180`): `fixedPointMap`, `fixedPointMap_eq`,
  `eq_fixedPointMap_of_eq`, `contDiff_fixedPointMap`, `hasStrictFDerivAt_fixedPointMap`,
  `fderiv_fixedPointMap`, `fpiIter`, `itrErr`, `itrErr_le`, `tendsto_fpiIter_fixedPointMap`.
- `ass:FixMap:Lipschitz:Derivative` (`main.tex:256-258`): `IsLipschitzDeriv`.
- `itr:FPI:Forward:Mode`, `eq:reverse-recursion`, `itr:FPI:Forward:Mode:Late:Start`
  (`main.tex:187-211,341`): `fwdJac`, `fwdJacLate`, `revJacVar`, `revJacPrm`, `fwdErr`,
  `fwdErrLate`, `revErr`.

## Formalization notes

None in this foundational module (under standard Lean axioms).
-/

public section

open Filter Topology
open scoped ContDiff

namespace Papers.arxiv_2602_19733

section PartialDerivs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Partial Fréchet derivative of `A : X → U → X` with respect to the first variable `x` at
`(x, u)`. -/
noncomputable def partialFDerivX (A : X → U → X) (x : X) (u : U) : X →L[ℝ] X :=
  fderiv ℝ (fun x' ↦ A x' u) x

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
theorem partialFDerivX_def (A : X → U → X) (x : X) (u : U) :
    partialFDerivX A x u = fderiv ℝ (fun x' ↦ A x' u) x := by rfl

/-- Partial Fréchet derivative of `A : X → U → X` with respect to the second variable `u` at
`(x, u)`. -/
noncomputable def partialFDerivU (A : X → U → X) (x : X) (u : U) : U →L[ℝ] X :=
  fderiv ℝ (fun u' ↦ A x u') u

theorem partialFDerivU_def (A : X → U → X) (x : X) (u : U) :
    partialFDerivU A x u = fderiv ℝ (fun u' ↦ A x u') u := by rfl

/-- Joint `C^1`-smoothness and uniform `x`-contraction with parameter-dependent modulus
`ρ : U → [0, 1)`. -/
def IsC1Contraction (A : X → U → X) (ρ : U → ℝ) : Prop :=
  ContDiff ℝ 1 (Function.uncurry A) ∧
    ∀ u : U, 0 ≤ ρ u ∧ ρ u < 1 ∧ ∀ x y : X, ‖A x u - A y u‖ ≤ ρ u * ‖x - y‖

theorem isC1Contraction_def (A : X → U → X) (ρ : U → ℝ) :
    IsC1Contraction A ρ =
      (ContDiff ℝ 1 (Function.uncurry A) ∧
        ∀ u : U, 0 ≤ ρ u ∧ ρ u < 1 ∧ ∀ x y : X, ‖A x u - A y u‖ ≤ ρ u * ‖x - y‖) := by rfl

@[simp]
theorem isC1Contraction_iff {A : X → U → X} {ρ : U → ℝ} :
    IsC1Contraction A ρ ↔
      ContDiff ℝ 1 (Function.uncurry A) ∧
        ∀ u : U, 0 ≤ ρ u ∧ ρ u < 1 ∧ ∀ x y : X, ‖A x u - A y u‖ ≤ ρ u * ‖x - y‖ := by
  rw [isC1Contraction_def]

/-- Existential contraction assumption asserting existence of a modulus `ρ : U → [0, 1)`. -/
def IsC1ContractionMap (A : X → U → X) : Prop :=
  ∃ ρ : U → ℝ, IsC1Contraction A ρ

theorem isC1ContractionMap_def (A : X → U → X) :
    IsC1ContractionMap A = ∃ ρ : U → ℝ, IsC1Contraction A ρ := by rfl

@[simp]
theorem isC1ContractionMap_iff {A : X → U → X} :
    IsC1ContractionMap A ↔ ∃ ρ : U → ℝ, IsC1Contraction A ρ := by
  rw [isC1ContractionMap_def]

namespace IsC1Contraction

variable {A : X → U → X} {ρ : U → ℝ} (hA : IsC1Contraction A ρ)
include hA

/-- Joint `C^1`-smoothness of `A`. -/
theorem contDiff : ContDiff ℝ 1 (Function.uncurry A) := (isC1Contraction_iff.mp hA).1

/-- Nonnegativity of the contraction modulus `ρ u`. -/
theorem nonneg (u : U) : 0 ≤ ρ u := ((isC1Contraction_iff.mp hA).2 u).1

/-- Strict contraction bound `ρ u < 1`. -/
theorem lt_one (u : U) : ρ u < 1 := ((isC1Contraction_iff.mp hA).2 u).2.1

/-- Positivity of `1 - ρ u`. -/
theorem one_sub_pos (u : U) : 0 < 1 - ρ u := sub_pos.mpr (hA.lt_one u)

/-- Lipschitz bound in the first variable at parameter `u`. -/
theorem lipschitz (u : U) (x y : X) : ‖A x u - A y u‖ ≤ ρ u * ‖x - y‖ :=
  ((isC1Contraction_iff.mp hA).2 u).2.2 x y

/-- `LipschitzWith` witness for `fun x ↦ A x u`. -/
theorem lipschitzWith (u : U) : LipschitzWith (Real.toNNReal (ρ u)) (fun x ↦ A x u) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simpa [dist_eq_norm, Real.coe_toNNReal _ (hA.nonneg u)] using hA.lipschitz u x y

/-- `ContractingWith` witness for `fun x ↦ A x u`. -/
theorem contractingWith (u : U) : ContractingWith (Real.toNNReal (ρ u)) (fun x ↦ A x u) :=
  ⟨(Real.toNNReal_lt_one).mpr (hA.lt_one u), hA.lipschitzWith u⟩

/-- `ContDiff` in the first variable `x` for fixed `u`. -/
theorem contDiff_fst (u : U) : ContDiff ℝ 1 (fun x ↦ A x u) :=
  hA.contDiff.comp (contDiff_id.prodMk contDiff_const)

/-- `ContDiff` in the second variable `u` for fixed `x`. -/
theorem contDiff_snd (x : X) : ContDiff ℝ 1 (fun u ↦ A x u) :=
  hA.contDiff.comp (contDiff_const.prodMk contDiff_id)

end IsC1Contraction

/-- Partial Fréchet derivative of `A` in `x` at `(x, u)` has norm bounded by `ρ u`. -/
theorem norm_partialFDerivX_le_of_isC1Contraction {A : X → U → X} {ρ : U → ℝ}
    (hA : IsC1Contraction A ρ) (x : X) (u : U) :
    ‖partialFDerivX A x u‖ ≤ ρ u := by
  rw [partialFDerivX_def]
  have hle := norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := x) (hA.lipschitzWith u)
  simpa [Real.coe_toNNReal _ (hA.nonneg u)] using hle

end PartialDerivs

section NeumannInverse

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- If `‖B‖ < 1`, then `I - B` is invertible as a continuous linear map on `X`. -/
theorem isInvertible_id_sub_of_norm_lt_one {B : X →L[ℝ] X} (hB : ‖B‖ < 1) :
    (ContinuousLinearMap.id ℝ X - B).IsInvertible := by
  have hu : IsUnit (1 - B) := isUnit_one_sub_of_norm_lt_one hB
  rcases hu with ⟨w, hw⟩
  refine ⟨ContinuousLinearEquiv.unitsEquiv ℝ X w, ?_⟩
  change (w : X →L[ℝ] X) = ContinuousLinearMap.id ℝ X - B
  exact hw

/-- Neumann-series operator norm bound: if `‖B‖ < 1`, then `‖(I - B)⁻¹‖ ≤ (1 - ‖B‖)⁻¹`. -/
theorem norm_inverse_id_sub_le {B : X →L[ℝ] X} (hB : ‖B‖ < 1) :
    ‖(ContinuousLinearMap.id ℝ X - B).inverse‖ ≤ (1 - ‖B‖)⁻¹ := by
  have hinv : (ContinuousLinearMap.id ℝ X - B).IsInvertible :=
    isInvertible_id_sub_of_norm_lt_one hB
  set inv := (ContinuousLinearMap.id ℝ X - B).inverse
  have hcomp : (ContinuousLinearMap.id ℝ X - B).comp inv = ContinuousLinearMap.id ℝ X :=
    hinv.self_comp_inverse
  have hdecomp : inv = ContinuousLinearMap.id ℝ X + B.comp inv := by
    have h1 : (ContinuousLinearMap.id ℝ X - B).comp inv = inv - B.comp inv := by
      ext x
      simp
    rw [h1] at hcomp
    exact eq_add_of_sub_eq hcomp
  have hnorm : ‖inv‖ ≤ 1 + ‖B‖ * ‖inv‖ := by
    calc ‖inv‖ = ‖ContinuousLinearMap.id ℝ X + B.comp inv‖ := by rw [← hdecomp]
      _ ≤ ‖ContinuousLinearMap.id ℝ X‖ + ‖B.comp inv‖ := norm_add_le _ _
      _ ≤ 1 + ‖B‖ * ‖inv‖ :=
        add_le_add ContinuousLinearMap.norm_id_le (ContinuousLinearMap.opNorm_comp_le B inv)
  have h1B : 0 < 1 - ‖B‖ := sub_pos.mpr hB
  rw [inv_eq_one_div, le_div_iff₀ h1B]
  linarith

end NeumannInverse

section FixedPointAndIFT

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Unique fixed point `x^*(u)` of `A(·, u)` given by the Banach fixed-point theorem. -/
noncomputable def fixedPointMap (A : X → U → X) (ρ : U → ℝ) (hA : IsC1Contraction A ρ)
    (u : U) : X :=
  (hA.contractingWith u).fixedPoint (fun x ↦ A x u)

theorem fixedPointMap_def (A : X → U → X) (ρ : U → ℝ) (hA : IsC1Contraction A ρ) (u : U) :
    fixedPointMap A ρ hA u = (hA.contractingWith u).fixedPoint (fun x ↦ A x u) := by rfl

/-- Fixed-point equation `x^*(u) = A(x^*(u), u)`. -/
theorem fixedPointMap_eq {A : X → U → X} {ρ : U → ℝ} (hA : IsC1Contraction A ρ) (u : U) :
    fixedPointMap A ρ hA u = A (fixedPointMap A ρ hA u) u := by
  rw [fixedPointMap_def]
  exact ((hA.contractingWith u).fixedPoint_isFixedPt).symm

/-- Uniqueness of the fixed point: any solution `x = A x u` equals `x^*(u)`. -/
theorem eq_fixedPointMap_of_eq {A : X → U → X} {ρ : U → ℝ} (hA : IsC1Contraction A ρ)
    {u : U} {x : X} (hx : x = A x u) :
    x = fixedPointMap A ρ hA u := by
  rw [fixedPointMap_def]
  exact (hA.contractingWith u).fixedPoint_unique hx.symm

/-- Partial Jacobian `B(u) := D_x A(x^*(u), u)` evaluated at the fixed point. -/
noncomputable def fixedPointJacobianX (A : X → U → X) (ρ : U → ℝ) (hA : IsC1Contraction A ρ)
    (u : U) : X →L[ℝ] X :=
  partialFDerivX A (fixedPointMap A ρ hA u) u

theorem fixedPointJacobianX_def (A : X → U → X) (ρ : U → ℝ) (hA : IsC1Contraction A ρ)
    (u : U) :
    fixedPointJacobianX A ρ hA u = partialFDerivX A (fixedPointMap A ρ hA u) u := by rfl

/-- Partial Jacobian `C(u) := D_u A(x^*(u), u)` evaluated at the fixed point. -/
noncomputable def fixedPointJacobianU (A : X → U → X) (ρ : U → ℝ) (hA : IsC1Contraction A ρ)
    (u : U) : U →L[ℝ] X :=
  partialFDerivU A (fixedPointMap A ρ hA u) u

theorem fixedPointJacobianU_def (A : X → U → X) (ρ : U → ℝ) (hA : IsC1Contraction A ρ)
    (u : U) :
    fixedPointJacobianU A ρ hA u = partialFDerivU A (fixedPointMap A ρ hA u) u := by rfl

omit [CompleteSpace X] in
/-- Fréchet derivative of `Function.uncurry A` at `(x, u)` expressed in terms of partial
derivatives `D_x A(x, u)` and `D_u A(x, u)`. -/
theorem hasFDerivAt_uncurry_of_contDiff {A : X → U → X}
    (hA : ContDiff ℝ 1 (Function.uncurry A)) (x : X) (u : U) :
    HasFDerivAt (Function.uncurry A)
      ((partialFDerivX A x u).comp (ContinuousLinearMap.fst ℝ X U) +
        (partialFDerivU A x u).comp (ContinuousLinearMap.snd ℝ X U))
      (x, u) := by
  have hdiff : DifferentiableAt ℝ (Function.uncurry A) (x, u) :=
    hA.contDiffAt.differentiableAt (by simp)
  have hfx : partialFDerivX A x u =
      (fderiv ℝ (Function.uncurry A) (x, u)).comp (ContinuousLinearMap.inl ℝ X U) := by
    rw [partialFDerivX_def]
    have h1 : HasFDerivAt (Function.uncurry A ∘ fun e : X ↦ (e, u))
        ((fderiv ℝ (Function.uncurry A) (x, u)).comp (ContinuousLinearMap.inl ℝ X U)) x :=
      hdiff.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x u)
    exact h1.fderiv
  have hfu : partialFDerivU A x u =
      (fderiv ℝ (Function.uncurry A) (x, u)).comp (ContinuousLinearMap.inr ℝ X U) := by
    rw [partialFDerivU_def]
    have h2 : HasFDerivAt (Function.uncurry A ∘ fun f : U ↦ (x, f))
        ((fderiv ℝ (Function.uncurry A) (x, u)).comp (ContinuousLinearMap.inr ℝ X U)) u :=
      hdiff.hasFDerivAt.comp u (hasFDerivAt_prodMk_right x u)
    exact h2.fderiv
  have heq : fderiv ℝ (Function.uncurry A) (x, u) =
      (partialFDerivX A x u).comp (ContinuousLinearMap.fst ℝ X U) +
        (partialFDerivU A x u).comp (ContinuousLinearMap.snd ℝ X U) := by
    ext <;> simp only [hfx, hfu, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply, ContinuousLinearMap.add_comp, add_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      show (fderiv ℝ (Function.uncurry A) (x, u)) (0, 0) = 0 from map_zero _,
      add_zero, zero_add]
  rw [← heq]
  exact hdiff.hasFDerivAt

omit [CompleteSpace X] in
private lemma hasStrictFDerivAt_uncurry_of_isC1Contraction {A : X → U → X} {ρ : U → ℝ}
    (hA : IsC1Contraction A ρ) (x : X) (u : U) :
    HasStrictFDerivAt (fun p : U × X ↦ p.2 - A p.2 p.1)
      (ContinuousLinearMap.snd ℝ U X -
        ((partialFDerivX A x u).comp (ContinuousLinearMap.snd ℝ U X) +
          (partialFDerivU A x u).comp (ContinuousLinearMap.fst ℝ U X)))
      (u, x) := by
  let swap : U × X →L[ℝ] X × U :=
    ContinuousLinearMap.prod (ContinuousLinearMap.snd ℝ U X) (ContinuousLinearMap.fst ℝ U X)
  have hAcd : ContDiffAt ℝ 1 (fun p : U × X ↦ A p.2 p.1) (u, x) := by
    change ContDiffAt ℝ 1 (Function.uncurry A ∘ swap) (u, x)
    exact (hA.contDiff.contDiffAt).comp (u, x) swap.contDiff.contDiffAt
  have hAstrict := hAcd.hasStrictFDerivAt_fderiv (by simp)
  have hcd_swap : HasFDerivAt (fun p : U × X ↦ A p.2 p.1)
      (((partialFDerivX A x u).comp (ContinuousLinearMap.fst ℝ X U) +
        (partialFDerivU A x u).comp (ContinuousLinearMap.snd ℝ X U)).comp swap)
      (u, x) := by
    change HasFDerivAt (Function.uncurry A ∘ swap) _ (u, x)
    exact (hasFDerivAt_uncurry_of_contDiff hA.contDiff x u).comp (u, x) swap.hasFDerivAt
  have hA_eq : fderiv ℝ (fun p : U × X ↦ A p.2 p.1) (u, x) =
      (partialFDerivX A x u).comp (ContinuousLinearMap.snd ℝ U X) +
        (partialFDerivU A x u).comp (ContinuousLinearMap.fst ℝ U X) := by
    rw [hcd_swap.fderiv]
    ext <;> simp [swap]
  rw [hA_eq] at hAstrict
  exact (ContinuousLinearMap.snd ℝ U X).hasStrictFDerivAt.sub hAstrict

private lemma isInvertible_sub_fixedPointJacobianX {A : X → U → X} {ρ : U → ℝ}
    (hA : IsC1Contraction A ρ) (u : U) :
    (ContinuousLinearMap.id ℝ X - fixedPointJacobianX A ρ hA u).IsInvertible := by
  apply isInvertible_id_sub_of_norm_lt_one
  rw [fixedPointJacobianX_def]
  exact (norm_partialFDerivX_le_of_isC1Contraction hA _ u).trans_lt (hA.lt_one u)

section CompleteParam

variable [CompleteSpace U]

/-- Local implicit function theorem at `u₀` yielding `C^1` smoothness and strict Fréchet
differentiability of `fixedPointMap` at `u₀` with derivative `(I - B(u₀))⁻¹ ∘ C(u₀)`. -/
private theorem contDiffAt_and_hasStrictFDerivAt_fixedPointMap {A : X → U → X} {ρ : U → ℝ}
    (hA : IsC1Contraction A ρ) (u₀ : U) :
    ContDiffAt ℝ 1 (fixedPointMap A ρ hA) u₀ ∧
      HasStrictFDerivAt (fixedPointMap A ρ hA)
        ((ContinuousLinearMap.id ℝ X - fixedPointJacobianX A ρ hA u₀).inverse.comp
          (fixedPointJacobianU A ρ hA u₀))
        u₀ := by
  let G : U × X → X := fun p ↦ p.2 - A p.2 p.1
  let x₀ := fixedPointMap A ρ hA u₀
  let swap : U × X →L[ℝ] X × U :=
    ContinuousLinearMap.prod (ContinuousLinearMap.snd ℝ U X) (ContinuousLinearMap.fst ℝ U X)
  have hGcd : ContDiffAt ℝ 1 G (u₀, x₀) := by
    have h1 : ContDiffAt ℝ 1 (fun p : U × X ↦ p.2) (u₀, x₀) := contDiffAt_snd
    have h2 : ContDiffAt ℝ 1 (fun p : U × X ↦ A p.2 p.1) (u₀, x₀) := by
      change ContDiffAt ℝ 1 (Function.uncurry A ∘ swap) (u₀, x₀)
      exact (hA.contDiff.contDiffAt).comp (u₀, x₀) swap.contDiff.contDiffAt
    exact h1.sub h2
  have hGstrict : HasStrictFDerivAt G
      (ContinuousLinearMap.snd ℝ U X -
        ((partialFDerivX A x₀ u₀).comp (ContinuousLinearMap.snd ℝ U X) +
          (partialFDerivU A x₀ u₀).comp (ContinuousLinearMap.fst ℝ U X)))
      (u₀, x₀) :=
    hasStrictFDerivAt_uncurry_of_isC1Contraction hA x₀ u₀
  have hGfderiv : fderiv ℝ G (u₀, x₀) =
      ContinuousLinearMap.snd ℝ U X -
        ((fixedPointJacobianX A ρ hA u₀).comp (ContinuousLinearMap.snd ℝ U X) +
          (fixedPointJacobianU A ρ hA u₀).comp (ContinuousLinearMap.fst ℝ U X)) := by
    rw [hGstrict.hasFDerivAt.fderiv, fixedPointJacobianX_def, fixedPointJacobianU_def]
  have hGinr : fderiv ℝ G (u₀, x₀) ∘L ContinuousLinearMap.inr ℝ U X =
      ContinuousLinearMap.id ℝ X - fixedPointJacobianX A ρ hA u₀ := by
    rw [hGfderiv]
    ext dx
    simp
  have hGinl : fderiv ℝ G (u₀, x₀) ∘L ContinuousLinearMap.inl ℝ U X =
      -fixedPointJacobianU A ρ hA u₀ := by
    rw [hGfderiv]
    ext du
    simp
  have hinv2 : (fderiv ℝ G (u₀, x₀) ∘L ContinuousLinearMap.inr ℝ U X).IsInvertible := by
    rw [hGinr]
    exact isInvertible_sub_fixedPointJacobianX hA u₀
  let ψ := hGcd.implicitFunction (n := 1) (by simp) hinv2
  have hψ_cd : ContDiffAt ℝ 1 ψ u₀ := hGcd.contDiffAt_implicitFunction (by simp) hinv2
  have hψ_deriv : HasStrictFDerivAt ψ
      (-(fderiv ℝ G (u₀, x₀) ∘L ContinuousLinearMap.inr ℝ U X).inverse ∘L
        (fderiv ℝ G (u₀, x₀) ∘L ContinuousLinearMap.inl ℝ U X)) u₀ :=
    hGcd.hasStrictFDerivAt_implicitFunction (by simp) hinv2
  have hψ_eq_xStar : ψ =ᶠ[𝓝 u₀] fixedPointMap A ρ hA := by
    have hev := hGcd.eventually_apply_implicitFunction (by simp) hinv2
    filter_upwards [hev] with u hu
    have hGx0 : G (u₀, x₀) = 0 := by
      dsimp [G, x₀]
      rw [sub_eq_zero]
      exact fixedPointMap_eq hA u₀
    rw [hGx0] at hu
    have hfix : ψ u = A (ψ u) u := sub_eq_zero.mp hu
    exact eq_fixedPointMap_of_eq hA hfix
  refine ⟨hψ_cd.congr_of_eventuallyEq hψ_eq_xStar.symm, ?_⟩
  have hderiv_eq :
      (-(fderiv ℝ G (u₀, x₀) ∘L ContinuousLinearMap.inr ℝ U X).inverse ∘L
        (fderiv ℝ G (u₀, x₀) ∘L ContinuousLinearMap.inl ℝ U X)) =
      (ContinuousLinearMap.id ℝ X - fixedPointJacobianX A ρ hA u₀).inverse.comp
        (fixedPointJacobianU A ρ hA u₀) := by
    rw [hGinr, hGinl]
    ext du
    simp
  rw [hderiv_eq] at hψ_deriv
  exact hψ_deriv.congr_of_eventuallyEq hψ_eq_xStar

/-- Global `C^1`-smoothness of the fixed-point solution map `u ↦ x^*(u)`. -/
theorem contDiff_fixedPointMap {A : X → U → X} {ρ : U → ℝ} (hA : IsC1Contraction A ρ) :
    ContDiff ℝ 1 (fixedPointMap A ρ hA) :=
  contDiff_iff_contDiffAt.mpr fun u ↦ (contDiffAt_and_hasStrictFDerivAt_fixedPointMap hA u).1

/-- Strict Fréchet differentiability of `x^*` at `u` with derivative `(I - B(u))⁻¹ C(u)`. -/
theorem hasStrictFDerivAt_fixedPointMap {A : X → U → X} {ρ : U → ℝ}
    (hA : IsC1Contraction A ρ) (u : U) :
    HasStrictFDerivAt (fixedPointMap A ρ hA)
      ((ContinuousLinearMap.id ℝ X - fixedPointJacobianX A ρ hA u).inverse.comp
        (fixedPointJacobianU A ρ hA u))
      u :=
  (contDiffAt_and_hasStrictFDerivAt_fixedPointMap hA u).2

/-- Implicit differentiation Jacobian formula: `D x^*(u) = (I - B(u))⁻¹ C(u)`. -/
theorem fderiv_fixedPointMap {A : X → U → X} {ρ : U → ℝ} (hA : IsC1Contraction A ρ) (u : U) :
    fderiv ℝ (fixedPointMap A ρ hA) u =
      (ContinuousLinearMap.id ℝ X - fixedPointJacobianX A ρ hA u).inverse.comp
        (fixedPointJacobianU A ρ hA u) :=
  (hasStrictFDerivAt_fixedPointMap hA u).hasFDerivAt.fderiv

end CompleteParam

end FixedPointAndIFT

section FixedPointIteration

variable {X : Type*} {U : Type*}

/-- Fixed-point iteration `x^{(k+1)}(u) := A(x^{(k)}(u), u)` starting from `x₀ u`. -/
def fpiIter (A : X → U → X) (x₀ : U → X) : ℕ → U → X
  | 0, u => x₀ u
  | k + 1, u => A (fpiIter A x₀ k u) u

@[simp]
theorem fpiIter_zero (A : X → U → X) (x₀ : U → X) (u : U) : fpiIter A x₀ 0 u = x₀ u := by rfl

@[simp]
theorem fpiIter_succ (A : X → U → X) (x₀ : U → X) (k : ℕ) (u : U) :
    fpiIter A x₀ (k + 1) u = A (fpiIter A x₀ k u) u := by rfl

end FixedPointIteration

section IterateError

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Iterate error `e^{(k)}(u) := ‖x^{(k)}(u) - x^*(u)‖`. -/
noncomputable def itrErr (A : X → U → X) (x₀ : U → X) (ρ : U → ℝ) (hA : IsC1Contraction A ρ)
    (k : ℕ) (u : U) : ℝ :=
  ‖fpiIter A x₀ k u - fixedPointMap A ρ hA u‖

theorem itrErr_def (A : X → U → X) (x₀ : U → X) (ρ : U → ℝ) (hA : IsC1Contraction A ρ)
    (k : ℕ) (u : U) :
    itrErr A x₀ ρ hA k u = ‖fpiIter A x₀ k u - fixedPointMap A ρ hA u‖ := by rfl

theorem itrErr_nonneg (A : X → U → X) (x₀ : U → X) (ρ : U → ℝ) (hA : IsC1Contraction A ρ)
    (k : ℕ) (u : U) :
    0 ≤ itrErr A x₀ ρ hA k u := by
  rw [itrErr_def]
  exact norm_nonneg _

/-- One-step linear contraction of the iterate error: `e^{(k+1)}(u) ≤ ρ(u) e^{(k)}(u)`. -/
theorem itrErr_succ_le {A : X → U → X} (x₀ : U → X) {ρ : U → ℝ} (hA : IsC1Contraction A ρ)
    (k : ℕ) (u : U) :
    itrErr A x₀ ρ hA (k + 1) u ≤ ρ u * itrErr A x₀ ρ hA k u := by
  rw [itrErr_def, itrErr_def, fpiIter_succ]
  calc ‖A (fpiIter A x₀ k u) u - fixedPointMap A ρ hA u‖
      = ‖A (fpiIter A x₀ k u) u - A (fixedPointMap A ρ hA u) u‖ := by
          rw [← fixedPointMap_eq hA u]
    _ ≤ ρ u * ‖fpiIter A x₀ k u - fixedPointMap A ρ hA u‖ :=
        hA.lipschitz u (fpiIter A x₀ k u) (fixedPointMap A ρ hA u)

/-- Geometric linear convergence bound for fixed-point iterates:
`e^{(k)}(u) ≤ ρ(u)^k e^{(0)}(u)`. -/
theorem itrErr_le {A : X → U → X} (x₀ : U → X) {ρ : U → ℝ} (hA : IsC1Contraction A ρ)
    (k : ℕ) (u : U) :
    itrErr A x₀ ρ hA k u ≤ (ρ u) ^ k * itrErr A x₀ ρ hA 0 u := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc itrErr A x₀ ρ hA (k + 1) u
        ≤ ρ u * itrErr A x₀ ρ hA k u := itrErr_succ_le x₀ hA k u
      _ ≤ ρ u * ((ρ u) ^ k * itrErr A x₀ ρ hA 0 u) :=
          mul_le_mul_of_nonneg_left ih (hA.nonneg u)
      _ = (ρ u) ^ (k + 1) * itrErr A x₀ ρ hA 0 u := by ring

/-- Asymptotic convergence `x^{(k)}(u) → x^*(u)` as `k → ∞`. -/
theorem tendsto_fpiIter_fixedPointMap {A : X → U → X} (x₀ : U → X) {ρ : U → ℝ}
    (hA : IsC1Contraction A ρ) (u : U) :
    Tendsto (fun k ↦ fpiIter A x₀ k u) atTop (𝓝 (fixedPointMap A ρ hA u)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ itrErr_le x₀ hA k u) ?_
  have hpow : Tendsto (fun k : ℕ ↦ (ρ u) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (hA.nonneg u) (hA.lt_one u)
  simpa using hpow.mul_const (itrErr A x₀ ρ hA 0 u)

end IterateError

section DerivativeLipschitz

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Global `x`-Lipschitz continuity of partial derivatives `D_x A(·, u)` and `D_u A(·, u)` and
uniform bound `‖D_u A(x, u)‖ ≤ κ(u)`. -/
def IsLipschitzDeriv (A : X → U → X) (Mx Mu κ : U → ℝ) : Prop :=
  ∀ u : U,
    0 ≤ Mx u ∧ 0 ≤ Mu u ∧ 0 ≤ κ u ∧
      (∀ x y : X, ‖partialFDerivX A x u - partialFDerivX A y u‖ ≤ Mx u * ‖x - y‖) ∧
      (∀ x y : X, ‖partialFDerivU A x u - partialFDerivU A y u‖ ≤ Mu u * ‖x - y‖) ∧
      (∀ x : X, ‖partialFDerivU A x u‖ ≤ κ u)

theorem isLipschitzDeriv_def (A : X → U → X) (Mx Mu κ : U → ℝ) :
    IsLipschitzDeriv A Mx Mu κ =
      (∀ u : U,
        0 ≤ Mx u ∧ 0 ≤ Mu u ∧ 0 ≤ κ u ∧
          (∀ x y : X, ‖partialFDerivX A x u - partialFDerivX A y u‖ ≤ Mx u * ‖x - y‖) ∧
          (∀ x y : X, ‖partialFDerivU A x u - partialFDerivU A y u‖ ≤ Mu u * ‖x - y‖) ∧
          (∀ x : X, ‖partialFDerivU A x u‖ ≤ κ u)) := by rfl

@[simp]
theorem isLipschitzDeriv_iff {A : X → U → X} {Mx Mu κ : U → ℝ} :
    IsLipschitzDeriv A Mx Mu κ ↔
      ∀ u : U,
        0 ≤ Mx u ∧ 0 ≤ Mu u ∧ 0 ≤ κ u ∧
          (∀ x y : X, ‖partialFDerivX A x u - partialFDerivX A y u‖ ≤ Mx u * ‖x - y‖) ∧
          (∀ x y : X, ‖partialFDerivU A x u - partialFDerivU A y u‖ ≤ Mu u * ‖x - y‖) ∧
          (∀ x : X, ‖partialFDerivU A x u‖ ≤ κ u) := by
  rw [isLipschitzDeriv_def]

namespace IsLipschitzDeriv

variable {A : X → U → X} {Mx Mu κ : U → ℝ} (hL : IsLipschitzDeriv A Mx Mu κ)
include hL

theorem mx_nonneg (u : U) : 0 ≤ Mx u := (isLipschitzDeriv_iff.mp hL u).1
theorem mu_nonneg (u : U) : 0 ≤ Mu u := (isLipschitzDeriv_iff.mp hL u).2.1
theorem kappa_nonneg (u : U) : 0 ≤ κ u := (isLipschitzDeriv_iff.mp hL u).2.2.1

theorem lip_x (u : U) (x y : X) :
    ‖partialFDerivX A x u - partialFDerivX A y u‖ ≤ Mx u * ‖x - y‖ :=
  (isLipschitzDeriv_iff.mp hL u).2.2.2.1 x y

theorem lip_u (u : U) (x y : X) :
    ‖partialFDerivU A x u - partialFDerivU A y u‖ ≤ Mu u * ‖x - y‖ :=
  (isLipschitzDeriv_iff.mp hL u).2.2.2.2.1 x y

theorem bound_u (u : U) (x : X) :
    ‖partialFDerivU A x u‖ ≤ κ u :=
  (isLipschitzDeriv_iff.mp hL u).2.2.2.2.2 x

end IsLipschitzDeriv

/-- Combined Lipschitz derivative factor `Γ(u) := M_x(u) * κ(u) / (1 - ρ(u)) + M_u(u)`. -/
noncomputable def gammaBound (ρ Mx Mu κ : U → ℝ) (u : U) : ℝ :=
  Mx u * (κ u / (1 - ρ u)) + Mu u

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
theorem gammaBound_def (ρ Mx Mu κ : U → ℝ) (u : U) :
    gammaBound ρ Mx Mu κ u = Mx u * (κ u / (1 - ρ u)) + Mu u := by rfl

theorem gammaBound_nonneg {A : X → U → X} {ρ Mx Mu κ : U → ℝ}
    (hA : IsC1Contraction A ρ) (hL : IsLipschitzDeriv A Mx Mu κ) (u : U) :
    0 ≤ gammaBound ρ Mx Mu κ u := by
  rw [gammaBound_def]
  exact add_nonneg
    (mul_nonneg (hL.mx_nonneg u) (div_nonneg (hL.kappa_nonneg u) (hA.one_sub_pos u).le))
    (hL.mu_nonneg u)

/-- Partial Jacobian `B_k(u) := D_x A(x^{(k)}(u), u)` along fixed-point iterates. -/
noncomputable def iterJacobianX (A : X → U → X) (x₀ : U → X) (k : ℕ) (u : U) : X →L[ℝ] X :=
  partialFDerivX A (fpiIter A x₀ k u) u

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
theorem iterJacobianX_def (A : X → U → X) (x₀ : U → X) (k : ℕ) (u : U) :
    iterJacobianX A x₀ k u = partialFDerivX A (fpiIter A x₀ k u) u := by rfl

/-- Partial Jacobian `C_k(u) := D_u A(x^{(k)}(u), u)` along fixed-point iterates. -/
noncomputable def iterJacobianU (A : X → U → X) (x₀ : U → X) (k : ℕ) (u : U) : U →L[ℝ] X :=
  partialFDerivU A (fpiIter A x₀ k u) u

theorem iterJacobianU_def (A : X → U → X) (x₀ : U → X) (k : ℕ) (u : U) :
    iterJacobianU A x₀ k u = partialFDerivU A (fpiIter A x₀ k u) u := by rfl

/-- Late-started forward-mode AD Jacobian recursion starting after `T'` idle iterations:
`\dot X_{T'}^{(0)}(u) = Xdot₀(u)` and
`\dot X_{T'}^{(k+1)}(u) = B_{k+T'}(u) \dot X_{T'}^{(k)}(u) + C_{k+T'}(u)`. -/
noncomputable def fwdJacLate (A : X → U → X) (x₀ : U → X) (Xdot₀ : U → (U →L[ℝ] X))
    (T' : ℕ) : ℕ → U → (U →L[ℝ] X)
  | 0, u => Xdot₀ u
  | k + 1, u =>
      (iterJacobianX A x₀ (k + T') u).comp (fwdJacLate A x₀ Xdot₀ T' k u) +
        iterJacobianU A x₀ (k + T') u

@[simp]
theorem fwdJacLate_zero (A : X → U → X) (x₀ : U → X) (Xdot₀ : U → (U →L[ℝ] X))
    (T' : ℕ) (u : U) :
    fwdJacLate A x₀ Xdot₀ T' 0 u = Xdot₀ u := by rfl

@[simp]
theorem fwdJacLate_succ (A : X → U → X) (x₀ : U → X) (Xdot₀ : U → (U →L[ℝ] X))
    (T' k : ℕ) (u : U) :
    fwdJacLate A x₀ Xdot₀ T' (k + 1) u =
      (iterJacobianX A x₀ (k + T') u).comp (fwdJacLate A x₀ Xdot₀ T' k u) +
        iterJacobianU A x₀ (k + T') u := by rfl

/-- Standard forward-mode AD Jacobian recursion (`T' = 0`):
`\dot X^{(0)}(u) = Xdot₀(u)`, `\dot X^{(k+1)}(u) = B_k(u) \dot X^{(k)}(u) + C_k(u)`. -/
noncomputable def fwdJac (A : X → U → X) (x₀ : U → X) (Xdot₀ : U → (U →L[ℝ] X))
    (k : ℕ) (u : U) : U →L[ℝ] X :=
  fwdJacLate A x₀ Xdot₀ 0 k u

theorem fwdJac_def (A : X → U → X) (x₀ : U → X) (Xdot₀ : U → (U →L[ℝ] X)) (k : ℕ) (u : U) :
    fwdJac A x₀ Xdot₀ k u = fwdJacLate A x₀ Xdot₀ 0 k u := by rfl

@[simp]
theorem fwdJac_zero (A : X → U → X) (x₀ : U → X) (Xdot₀ : U → (U →L[ℝ] X)) (u : U) :
    fwdJac A x₀ Xdot₀ 0 u = Xdot₀ u := by rfl

@[simp]
theorem fwdJac_succ (A : X → U → X) (x₀ : U → X) (Xdot₀ : U → (U →L[ℝ] X)) (k : ℕ) (u : U) :
    fwdJac A x₀ Xdot₀ (k + 1) u =
      (iterJacobianX A x₀ k u).comp (fwdJac A x₀ Xdot₀ k u) + iterJacobianU A x₀ k u := by
  rw [fwdJac_def, fwdJacLate_succ, Nat.add_zero, fwdJac_def]

private noncomputable def revStepPair (A : X → U → X) (x₀ : U → X) (K : ℕ) (u : U) :
    ℕ → (X →L[ℝ] X) × (U →L[ℝ] X)
  | 0 => (ContinuousLinearMap.id ℝ X, 0)
  | m + 1 =>
      let prev := revStepPair A x₀ K u m
      let idx := K - (m + 1)
      (prev.1.comp (iterJacobianX A x₀ idx u), prev.2 + prev.1.comp (iterJacobianU A x₀ idx u))

/-- Reverse-mode AD state sensitivity `\bar X_K^{(k)}(u)` propagating backward from `k = K`. -/
noncomputable def revJacVar (A : X → U → X) (x₀ : U → X) (K k : ℕ) (u : U) : X →L[ℝ] X :=
  (revStepPair A x₀ K u (K - k)).1

/-- Reverse-mode AD parameter sensitivity `\bar U_K^{(k)}(u)` propagating backward from `k = K`. -/
noncomputable def revJacPrm (A : X → U → X) (x₀ : U → X) (K k : ℕ) (u : U) : U →L[ℝ] X :=
  (revStepPair A x₀ K u (K - k)).2

@[simp]
theorem revJacVar_self (A : X → U → X) (x₀ : U → X) (K : ℕ) (u : U) :
    revJacVar A x₀ K K u = ContinuousLinearMap.id ℝ X := by
  change (revStepPair A x₀ K u (K - K)).1 = ContinuousLinearMap.id ℝ X
  rw [Nat.sub_self, revStepPair]

@[simp]
theorem revJacPrm_self (A : X → U → X) (x₀ : U → X) (K : ℕ) (u : U) :
    revJacPrm A x₀ K K u = 0 := by
  change (revStepPair A x₀ K u (K - K)).2 = 0
  rw [Nat.sub_self, revStepPair]

theorem revJacVar_step {A : X → U → X} {x₀ : U → X} {K k : ℕ} (hk : k < K) (u : U) :
    revJacVar A x₀ K k u =
      (revJacVar A x₀ K (k + 1) u).comp (iterJacobianX A x₀ k u) := by
  have hm : K - k = (K - (k + 1)) + 1 := by omega
  have hidx : K - ((K - (k + 1)) + 1) = k := by omega
  change (revStepPair A x₀ K u (K - k)).1 =
    ((revStepPair A x₀ K u (K - (k + 1))).1).comp (iterJacobianX A x₀ k u)
  rw [hm, revStepPair]
  dsimp only
  rw [hidx]

theorem revJacPrm_step {A : X → U → X} {x₀ : U → X} {K k : ℕ} (hk : k < K) (u : U) :
    revJacPrm A x₀ K k u =
      revJacPrm A x₀ K (k + 1) u +
        (revJacVar A x₀ K (k + 1) u).comp (iterJacobianU A x₀ k u) := by
  have hm : K - k = (K - (k + 1)) + 1 := by omega
  have hidx : K - ((K - (k + 1)) + 1) = k := by omega
  change (revStepPair A x₀ K u (K - k)).2 =
    (revStepPair A x₀ K u (K - (k + 1))).2 +
      ((revStepPair A x₀ K u (K - (k + 1))).1).comp (iterJacobianU A x₀ k u)
  rw [hm, revStepPair]
  dsimp only
  rw [hidx]

end DerivativeLipschitz

section ADErrors

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Late-start forward-mode derivative error `\dot e_{T'}^{(k)}(u)`. -/
noncomputable def fwdErrLate (A : X → U → X) (x₀ : U → X) (Xdot₀ : U → (U →L[ℝ] X))
    (ρ : U → ℝ) (hA : IsC1Contraction A ρ) (T' k : ℕ) (u : U) : ℝ :=
  ‖fwdJacLate A x₀ Xdot₀ T' k u - fderiv ℝ (fixedPointMap A ρ hA) u‖

theorem fwdErrLate_def (A : X → U → X) (x₀ : U → X) (Xdot₀ : U → (U →L[ℝ] X))
    (ρ : U → ℝ) (hA : IsC1Contraction A ρ) (T' k : ℕ) (u : U) :
    fwdErrLate A x₀ Xdot₀ ρ hA T' k u =
      ‖fwdJacLate A x₀ Xdot₀ T' k u - fderiv ℝ (fixedPointMap A ρ hA) u‖ := by rfl

theorem fwdErrLate_nonneg (A : X → U → X) (x₀ : U → X) (Xdot₀ : U → (U →L[ℝ] X))
    (ρ : U → ℝ) (hA : IsC1Contraction A ρ) (T' k : ℕ) (u : U) :
    0 ≤ fwdErrLate A x₀ Xdot₀ ρ hA T' k u := by
  rw [fwdErrLate_def]
  exact norm_nonneg _

/-- Forward-mode derivative error `\dot e^{(k)}(u) := ‖\dot X^{(k)}(u) - D x^*(u)‖`. -/
noncomputable def fwdErr (A : X → U → X) (x₀ : U → X) (Xdot₀ : U → (U →L[ℝ] X))
    (ρ : U → ℝ) (hA : IsC1Contraction A ρ) (k : ℕ) (u : U) : ℝ :=
  fwdErrLate A x₀ Xdot₀ ρ hA 0 k u

theorem fwdErr_def (A : X → U → X) (x₀ : U → X) (Xdot₀ : U → (U →L[ℝ] X))
    (ρ : U → ℝ) (hA : IsC1Contraction A ρ) (k : ℕ) (u : U) :
    fwdErr A x₀ Xdot₀ ρ hA k u =
      ‖fwdJac A x₀ Xdot₀ k u - fderiv ℝ (fixedPointMap A ρ hA) u‖ := by rfl

theorem fwdErr_nonneg (A : X → U → X) (x₀ : U → X) (Xdot₀ : U → (U →L[ℝ] X))
    (ρ : U → ℝ) (hA : IsC1Contraction A ρ) (k : ℕ) (u : U) :
    0 ≤ fwdErr A x₀ Xdot₀ ρ hA k u := by
  rw [fwdErr_def]
  exact norm_nonneg _

@[simp]
theorem fwdErrLate_zero (A : X → U → X) (x₀ : U → X) (Xdot₀ : U → (U →L[ℝ] X))
    (ρ : U → ℝ) (hA : IsC1Contraction A ρ) (T' : ℕ) (u : U) :
    fwdErrLate A x₀ Xdot₀ ρ hA T' 0 u = fwdErr A x₀ Xdot₀ ρ hA 0 u := by
  rw [fwdErrLate_def, fwdErr_def, fwdJacLate_zero, fwdJac_zero]

/-- Reverse-mode derivative error `\bar e^{(k)}(u) := ‖\bar U_K^{(k)}(u) - D x^*(u)‖`. -/
noncomputable def revErr (A : X → U → X) (x₀ : U → X) (ρ : U → ℝ) (hA : IsC1Contraction A ρ)
    (K k : ℕ) (u : U) : ℝ :=
  ‖revJacPrm A x₀ K k u - fderiv ℝ (fixedPointMap A ρ hA) u‖

theorem revErr_def (A : X → U → X) (x₀ : U → X) (ρ : U → ℝ) (hA : IsC1Contraction A ρ)
    (K k : ℕ) (u : U) :
    revErr A x₀ ρ hA K k u = ‖revJacPrm A x₀ K k u - fderiv ℝ (fixedPointMap A ρ hA) u‖ := by rfl

theorem revErr_nonneg (A : X → U → X) (x₀ : U → X) (ρ : U → ℝ) (hA : IsC1Contraction A ρ)
    (K k : ℕ) (u : U) :
    0 ≤ revErr A x₀ ρ hA K k u := by
  rw [revErr_def]
  exact norm_nonneg _

end ADErrors

end Papers.arxiv_2602_19733
