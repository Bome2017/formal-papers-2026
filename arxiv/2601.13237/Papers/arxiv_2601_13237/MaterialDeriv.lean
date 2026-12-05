module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Vladimirov, "Discover the GLM and
   pseudo-Lagrangian equations of fluid dynamics on four pages", arXiv:2601.13237 (v1),
   https://arxiv.org/abs/2601.13237. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_13237/README.md.
-/

public import Papers.arxiv_2601_13237.PseudoLagrangian

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Lagrangian Displacements and Material Derivative Calculus

Formalizes the kinematic displacement split and material derivative calculus of Section 3 of
V. A. Vladimirov, *"Discover the GLM and pseudo-Lagrangian equations of fluid dynamics on four
pages"* (`arXiv:2601.13237v1`):
- Forward and backward Lagrangian displacements `ξ(xHat, t)` and `η(x, t)` splitting `x ↔ xHat`,
  the pullback notation `φ^ξ`, and reciprocity `η^ξ = -ξ`.
- Material derivative relation `D_hat ξ = -(D η)^ξ = u^ξ - uHat`.
- Exact inverse Jacobian formula `η_{ki}^ξ = -ξ_{k,m} J^{-1}_{mi}`.
- Linearity, Leibniz rule, and spatial-derivative commutator for the material derivative `D_u`.

## Main declarations

* `displacementForward`, `displacementBackward`, `actualFromDisp`, `refFromDisp`, `xiPullback`,
  `xiPullbackVec`, `etaMatrixEntry`: Section 3 displacement fields and pullback notation.
* `eta_pullback_eq_neg_xi`, `xi_pullback_eq_neg_eta`: displacement reciprocity (`\eqref{split-1}`).
* `materialDeriv_xi_eq_uPull_sub_uHat`, `neg_materialDeriv_eta_pullback`: material derivatives of
  the forward and backward displacements (`\eqref{mat-der1}`).
* `spatialJacobian_actualFromDisp`, `spatialJacobian_inv_eq_add_eta`, `etaMatrixEntry_pullback_eq`:
  Jacobian and inverse Jacobian relations (`\eqref{cont-A}`).
* `materialDeriv_add`, `materialDeriv_sub`, `materialDeriv_neg`, `materialDeriv_mul`,
  `materialDeriv_finset_sum`, `partialX_materialDeriv`: calculus API for `materialDeriv`.

## Source correspondence

* `main.tex` (`arXiv:2601.13237v1`), Section 3:
  - `\label{split}`, `\label{split-1}`: displacement splits and reciprocity.
  - `\label{mat-der1}`: `materialDeriv_xi_eq_uPull_sub_uHat`, `neg_materialDeriv_eta_pullback`.
  - `\label{cont-A}` (Jacobian identities): `spatialJacobian_actualFromDisp`,
    `spatialJacobian_inv_eq_add_eta`, `etaMatrixEntry_pullback_eq`.

## Formalization Notes

None in the displacement split and material derivative identities (see
`README.md#formalization-notes` for `\eqref{Euler-full}`).
-/

public section

open PaperLib
open scoped Matrix

namespace Papers.arxiv_2601_13237

/-! ### Lagrangian displacement splits and pullback notation (`\eqref{split}`–`\eqref{split-1}`) -/

/-- Forward displacement `ξ(xHat, t) = x(xHat, t) - xHat` (`\eqref{split}`). -/
def displacementForward (xMap : VectorField) (xhat : Coord3) (t : ℝ) : Coord3 :=
  xMap xhat t - xhat

@[simp]
theorem displacementForward_apply (xMap : VectorField) (xhat : Coord3) (t : ℝ) :
    displacementForward xMap xhat t = xMap xhat t - xhat := (rfl)

/-- Backward displacement `η(x, t) = xHat(x, t) - x` (`\eqref{split}`). -/
def displacementBackward (xMapInv : VectorField) (x : Coord3) (t : ℝ) : Coord3 :=
  xMapInv x t - x

@[simp]
theorem displacementBackward_apply (xMapInv : VectorField) (x : Coord3) (t : ℝ) :
    displacementBackward xMapInv x t = xMapInv x t - x := (rfl)

/-- Induced coordinate map `x(xHat, t) = xHat + ξ(xHat, t)` from forward displacement `ξ`. -/
def actualFromDisp (xi : VectorField) (xhat : Coord3) (t : ℝ) : Coord3 :=
  xhat + xi xhat t

@[simp]
theorem actualFromDisp_apply (xi : VectorField) (xhat : Coord3) (t : ℝ) :
    actualFromDisp xi xhat t = xhat + xi xhat t := (rfl)

/-- Induced inverse coordinate map `xHat(x, t) = x + η(x, t)` from backward displacement `η`. -/
def refFromDisp (eta : VectorField) (x : Coord3) (t : ℝ) : Coord3 :=
  x + eta x t

@[simp]
theorem refFromDisp_apply (eta : VectorField) (x : Coord3) (t : ℝ) :
    refFromDisp eta x t = x + eta x t := (rfl)

theorem actualFromDisp_displacementForward (xMap : VectorField) :
    actualFromDisp (displacementForward xMap) = xMap := by
  funext xhat t
  simp

theorem refFromDisp_displacementBackward (xMapInv : VectorField) :
    refFromDisp (displacementBackward xMapInv) = xMapInv := by
  funext x t
  simp

/-- Pullback `φ^ξ(xHat, t) = φ(xHat + ξ(xHat, t), t)` of a scalar field. -/
def xiPullback (xi : VectorField) (φ : ScalarField) (xhat : Coord3) (t : ℝ) : ℝ :=
  pullbackScalar (actualFromDisp xi) φ xhat t

@[simp]
theorem xiPullback_apply (xi : VectorField) (φ : ScalarField) (xhat : Coord3) (t : ℝ) :
    xiPullback xi φ xhat t = φ (xhat + xi xhat t) t := by
  rw [xiPullback, pullbackScalar_apply, actualFromDisp_apply]

/-- Pullback `v^ξ(xHat, t) = v(xHat + ξ(xHat, t), t)` of a vector field. -/
def xiPullbackVec (xi : VectorField) (v : VectorField) (xhat : Coord3) (t : ℝ) : Coord3 :=
  pullbackVector (actualFromDisp xi) v xhat t

@[simp]
theorem xiPullbackVec_apply (xi : VectorField) (v : VectorField) (xhat : Coord3) (t : ℝ) :
    xiPullbackVec xi v xhat t = v (xhat + xi xhat t) t := by
  rw [xiPullbackVec, pullbackVector_apply, actualFromDisp_apply]

theorem xiPullback_eq_pullbackScalar (xi : VectorField) (φ : ScalarField) :
    xiPullback xi φ = pullbackScalar (actualFromDisp xi) φ := (rfl)

theorem xiPullbackVec_eq_pullbackVector (xi : VectorField) (v : VectorField) :
    xiPullbackVec xi v = pullbackVector (actualFromDisp xi) v := (rfl)

theorem differentiableAt_actualFromDisp {xi : VectorField} {xhat : Coord3} {t : ℝ}
    (hxi : DifferentiableAt ℝ (fun y ↦ xi y t) xhat) :
    DifferentiableAt ℝ (fun y ↦ actualFromDisp xi y t) xhat := by
  have hfn : (fun y ↦ actualFromDisp xi y t) = fun y ↦ y + xi y t := by
    funext y
    rw [actualFromDisp_apply]
  rw [hfn]
  exact differentiableAt_id.add hxi

theorem differentiableAt_refFromDisp {eta : VectorField} {x : Coord3} {t : ℝ}
    (heta : DifferentiableAt ℝ (fun y ↦ eta y t) x) :
    DifferentiableAt ℝ (fun y ↦ refFromDisp eta y t) x := by
  have hfn : (fun y ↦ refFromDisp eta y t) = fun y ↦ y + eta y t := by
    funext y
    rw [refFromDisp_apply]
  rw [hfn]
  exact differentiableAt_id.add heta

/-- Displacement reciprocity `η^ξ(xHat, t) = -ξ(xHat, t)` (`\eqref{split-1}`). -/
theorem eta_pullback_eq_neg_xi {xi eta : VectorField} {xhat : Coord3} {t : ℝ}
    (hLeft : refFromDisp eta (actualFromDisp xi xhat t) t = xhat) :
    eta (xhat + xi xhat t) t = -xi xhat t := by
  simp only [refFromDisp_apply, actualFromDisp_apply] at hLeft
  refine eq_neg_iff_add_eq_zero.mpr ?_
  calc
    eta (xhat + xi xhat t) t + xi xhat t
        = (xhat + xi xhat t + eta (xhat + xi xhat t) t) - xhat := by abel
    _ = 0 := sub_eq_zero.mpr hLeft

/-- Reciprocal identity `ξ(x + η(x, t), t) = -η(x, t)` (`\eqref{split-1}`). -/
theorem xi_pullback_eq_neg_eta {xi eta : VectorField} {x : Coord3} {t : ℝ}
    (hRight : actualFromDisp xi (refFromDisp eta x t) t = x) :
    xi (x + eta x t) t = -eta x t := by
  simp only [actualFromDisp_apply, refFromDisp_apply] at hRight
  refine eq_neg_iff_add_eq_zero.mpr ?_
  calc
    xi (x + eta x t) t + eta x t
        = (x + eta x t + xi (x + eta x t) t) - x := by abel
    _ = 0 := sub_eq_zero.mpr hRight

/-! ### Material derivatives of displacements (`\eqref{mat-der1}`) -/

private theorem partialX_coord_scalar (i k : Fin 3) (x : Coord3) (t : ℝ) :
    partialX k (fun y _ ↦ y i) x t = if i = k then 1 else 0 :=
  partialX_coord k i x t

private theorem materialDeriv_coord (u : VectorField) (i : Fin 3) (x : Coord3) (t : ℝ) :
    materialDeriv u (fun y _ ↦ y i) x t = u x t i := by
  rw [materialDeriv_def, partialT_def, deriv_const, zero_add]
  simp_rw [partialX_coord_scalar, mul_boole, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Material derivative of forward displacement: `D_hat ξ_i = u_i^ξ - uHat_i` (`\eqref{mat-der1}`).
-/
theorem materialDeriv_xi_eq_uPull_sub_uHat
    {xAct xRef xRefInv u uHat xi : VectorField} {xhat : Coord3} {t : ℝ}
    (hRef_left : ∀ X s, xRefInv (xRef X s) s = X)
    (hRef_right : ∀ xhat' s, xRef (xRefInv xhat' s) s = xhat')
    (hxi_eq : ∀ y s, xi y s = inducedActualToRef xAct xRefInv y s - y)
    (hxAct_t : DifferentiableAt ℝ (fun s ↦ xAct (xRefInv xhat t) s) t)
    (hxRef_t : DifferentiableAt ℝ (fun s ↦ xRef (xRefInv xhat t) s) t)
    (hxi_diff : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ xi y t i) xhat)
    (hxi_prod : ∀ i : Fin 3,
      DifferentiableAt ℝ (fun q : Coord3 × ℝ ↦ xi q.1 q.2 i) (xhat, t))
    (hu_vel : ∀ X s, u (xAct X s) s = lagrangianVelocity xAct X s)
    (huHat_vel : ∀ X s, uHat (xRef X s) s = lagrangianVelocity xRef X s) (i : Fin 3) :
    materialDeriv uHat (fun y s ↦ xi y s i) xhat t =
      xiPullbackVec xi u xhat t i - uHat xhat t i := by
  let xMap := inducedActualToRef xAct xRefInv
  let X0 := xRefInv xhat t
  have hxMap_eq_actFromDisp : actualFromDisp xi = xMap := by
    funext y s
    simp only [actualFromDisp_apply, hxi_eq y s, xMap]
    abel
  have hxMap_diff : DifferentiableAt ℝ (fun q : Coord3 × ℝ ↦ xMap q.1 q.2 i) (xhat, t) := by
    have hcoord : DifferentiableAt ℝ (fun q : Coord3 × ℝ ↦ q.1 i) (xhat, t) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp (xhat, t) differentiableAt_fst
    have hsum := hcoord.add (hxi_prod i)
    refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ ?_)
    change xMap q.1 q.2 i = q.1 i + xi q.1 q.2 i
    simp only [hxi_eq, xMap, PiLp.sub_apply]
    ring
  have hRel : ∀ s, xMap (xRef X0 s) s = xAct X0 s := fun s ↦ by
    simp only [xMap, inducedActualToRef_apply, hRef_left X0 s]
  have hxRef0 : xRef X0 t = xhat := hRef_right xhat t
  have hcoord_prod : DifferentiableAt ℝ (fun q : Coord3 × ℝ ↦ q.1 i) (xAct X0 t, t) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp (xAct X0 t, t) differentiableAt_fst
  have hmat := materialDeriv_eulerian_eq_ref (Φ := fun y _ ↦ y i)
    (xAct := xAct) (xRef := xRef) (xMap := xMap) (u := u) (uHat := uHat)
    (X := X0) (t := t) hcoord_prod
    (by simpa [hxRef0, pullbackScalar_apply] using hxMap_diff)
    hxAct_t hxRef_t hRel (hu_vel X0 t) (huHat_vel X0 t)
  rw [materialDeriv_coord] at hmat
  have hxMap_split : ∀ y s, xMap y s i = y i + xi y s i := fun y s ↦ by
    simp only [hxi_eq, xMap, PiLp.sub_apply]
    ring
  have hleft : materialDeriv uHat (pullbackScalar xMap (fun y _ ↦ y i)) (xRef X0 t) t =
      uHat xhat t i + materialDeriv uHat (fun y s ↦ xi y s i) xhat t := by
    rw [hxRef0, materialDeriv_def, materialDeriv_def]
    have hpull_eq : pullbackScalar xMap (fun z _ ↦ z i) = fun y s ↦ y i + xi y s i := by
      funext y s
      simp [pullbackScalar_apply, hxMap_split]
    rw [hpull_eq]
    have hpt : partialT (fun y s ↦ y i + xi y s i) xhat t =
        partialT (fun y s ↦ xi y s i) xhat t := by
      rw [partialT_def, partialT_def]
      simp only [deriv_const_add']
    have hpx : ∀ k : Fin 3,
        partialX k (fun y s ↦ y i + xi y s i) xhat t =
          (if i = k then 1 else 0) + partialX k (fun y s ↦ xi y s i) xhat t := by
      intro k
      have hcoord_x : DifferentiableAt ℝ (fun y : Coord3 ↦ y i) xhat :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt
      rw [partialX_add hcoord_x (hxi_diff i) k, partialX_coord_scalar]
    rw [hpt]
    simp_rw [hpx, mul_add, Finset.sum_add_distrib, mul_boole, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    ring
  have hpull_u : xiPullbackVec xi u xhat t i = u (xAct X0 t) t i := by
    rw [xiPullbackVec_apply, show xhat + xi xhat t = actualFromDisp xi xhat t from rfl,
      hxMap_eq_actFromDisp]
    simp only [xMap, inducedActualToRef_apply, X0]
  rw [hpull_u, hmat, hleft]
  ring

/-- Material derivative of backward displacement `-(D η_i)^ξ = u_i^ξ - uHat_i`
(`\eqref{mat-der1}`). -/
theorem neg_materialDeriv_eta_pullback
    {xAct xActInv xRef xRefInv u uHat eta : VectorField} {xhat : Coord3} {t : ℝ}
    (hAct_left : ∀ X s, xActInv (xAct X s) s = X)
    (hRef_right : ∀ xhat' s, xRef (xRefInv xhat' s) s = xhat')
    (heta_eq : ∀ x s, eta x s = inducedActualToRef xRef xActInv x s - x)
    (hxAct_t : DifferentiableAt ℝ (fun s ↦ xAct (xRefInv xhat t) s) t)
    (hxRef_t : DifferentiableAt ℝ (fun s ↦ xRef (xRefInv xhat t) s) t)
    (heta_diff : ∀ i : Fin 3,
      DifferentiableAt ℝ (fun y ↦ eta y t i) (inducedActualToRef xAct xRefInv xhat t))
    (heta_prod : ∀ i : Fin 3,
      DifferentiableAt ℝ (fun q : Coord3 × ℝ ↦ eta q.1 q.2 i)
        (inducedActualToRef xAct xRefInv xhat t, t))
    (hu_vel : ∀ X s, u (xAct X s) s = lagrangianVelocity xAct X s)
    (huHat_vel : ∀ X s, uHat (xRef X s) s = lagrangianVelocity xRef X s) (i : Fin 3) :
    -materialDeriv u (fun y s ↦ eta y s i) (inducedActualToRef xAct xRefInv xhat t) t =
      pullbackVector (inducedActualToRef xAct xRefInv) u xhat t i - uHat xhat t i := by
  let xMap := inducedActualToRef xAct xRefInv
  let xMapInv := inducedActualToRef xRef xActInv
  let X0 := xRefInv xhat t
  have hxMap_eq : xMap xhat t = xAct X0 t := inducedActualToRef_apply xAct xRefInv xhat t
  have hxRef0 : xRef X0 t = xhat := hRef_right xhat t
  have hxMapInv_diff :
      DifferentiableAt ℝ (fun q : Coord3 × ℝ ↦ xMapInv q.1 q.2 i) (xAct X0 t, t) := by
    have hcoord : DifferentiableAt ℝ (fun q : Coord3 × ℝ ↦ q.1 i) (xAct X0 t, t) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp (xAct X0 t, t) differentiableAt_fst
    have hsum := hcoord.add (by simpa [hxMap_eq] using heta_prod i)
    refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ ?_)
    change xMapInv q.1 q.2 i = q.1 i + eta q.1 q.2 i
    simp only [heta_eq, xMapInv, PiLp.sub_apply]
    ring
  have hRel_inv : ∀ s, xMapInv (xAct X0 s) s = xRef X0 s := fun s ↦ by
    simp only [xMapInv, inducedActualToRef_apply, hAct_left X0 s]
  have hcoord_prod : DifferentiableAt ℝ (fun q : Coord3 × ℝ ↦ q.1 i) (xRef X0 t, t) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp (xRef X0 t, t) differentiableAt_fst
  have hmat := materialDeriv_eulerian_eq_ref (Φ := fun y _ ↦ y i)
    (xAct := xRef) (xRef := xAct) (xMap := xMapInv) (u := uHat) (uHat := u)
    (X := X0) (t := t) hcoord_prod
    (by simpa [pullbackScalar_apply] using hxMapInv_diff)
    hxRef_t hxAct_t hRel_inv (huHat_vel X0 t) (hu_vel X0 t)
  rw [materialDeriv_coord, hxRef0] at hmat
  have hxMapInv_split : ∀ y s, xMapInv y s i = y i + eta y s i := fun y s ↦ by
    simp only [heta_eq, xMapInv, PiLp.sub_apply]
    ring
  have hright : materialDeriv u (pullbackScalar xMapInv (fun y _ ↦ y i)) (xAct X0 t) t =
      u (xAct X0 t) t i + materialDeriv u (fun y s ↦ eta y s i) (xMap xhat t) t := by
    rw [← hxMap_eq, materialDeriv_def, materialDeriv_def]
    have hpull_eq : pullbackScalar xMapInv (fun z _ ↦ z i) = fun y s ↦ y i + eta y s i := by
      funext y s
      simp [pullbackScalar_apply, hxMapInv_split]
    rw [hpull_eq]
    have hpt : partialT (fun y s ↦ y i + eta y s i) (xMap xhat t) t =
        partialT (fun y s ↦ eta y s i) (xMap xhat t) t := by
      rw [partialT_def, partialT_def]
      simp only [deriv_const_add']
    have hpx : ∀ k : Fin 3,
        partialX k (fun y s ↦ y i + eta y s i) (xMap xhat t) t =
          (if i = k then 1 else 0) + partialX k (fun y s ↦ eta y s i) (xMap xhat t) t := by
      intro k
      have hcoord_x : DifferentiableAt ℝ (fun y : Coord3 ↦ y i) (xMap xhat t) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt
      rw [partialX_add hcoord_x (heta_diff i) k, partialX_coord_scalar]
    rw [hpt]
    simp_rw [hpx, mul_add, Finset.sum_add_distrib, mul_boole, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    ring
  rw [hright] at hmat
  have h_eq : uHat xhat t i = u (xAct X0 t) t i +
      materialDeriv u (fun y s ↦ eta y s i) (xMap xhat t) t := hmat
  have hpull_u : pullbackVector xMap u xhat t i = u (xAct X0 t) t i := by
    rw [pullbackVector_apply, hxMap_eq]
  rw [hpull_u]
  linarith

/-! ### Jacobian inverse entries and differential calculus for `materialDeriv` -/

/-- Spatial partial derivative `η_{ki}(x, t) = ∂η_k(x, t)/∂x_i`. -/
noncomputable def etaMatrixEntry (eta : VectorField) (k i : Fin 3) : ScalarField :=
  fun x t ↦ partialX i (fun y s ↦ eta y s k) x t

@[simp]
theorem etaMatrixEntry_apply (eta : VectorField) (k i : Fin 3) (x : Coord3) (t : ℝ) :
    etaMatrixEntry eta k i x t = partialX i (fun y s ↦ eta y s k) x t := (rfl)

/-- Jacobian entry `J_{ik} = δ_{ik} + ξ_{i,k}` for `x(xHat, t) = xHat + ξ(xHat, t)`. -/
theorem spatialJacobian_actualFromDisp {xi : VectorField} {xhat : Coord3} {t : ℝ}
    (hxi : DifferentiableAt ℝ (fun y ↦ xi y t) xhat) (i k : Fin 3) :
    spatialJacobian (actualFromDisp xi) xhat t i k =
      (if i = k then 1 else 0) + partialX k (fun y s ↦ xi y s i) xhat t := by
  have hcoord : DifferentiableAt ℝ (fun y : Coord3 ↦ y i) xhat :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt
  have hxi_i : DifferentiableAt ℝ (fun y ↦ xi y t i) xhat :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp xhat hxi
  rw [spatialJacobian_apply]
  have hfn : (fun y s ↦ actualFromDisp xi y s i) = fun y s ↦ y i + xi y s i := by
    funext y s
    simp [actualFromDisp_apply]
  rw [hfn, partialX_add hcoord hxi_i k, partialX_coord_scalar]

/-- Inverse Jacobian entry `J^{-1}_{ki} = δ_{ki} + η_{ki}^ξ`. -/
theorem spatialJacobian_inv_eq_add_eta {xi eta : VectorField} {xhat : Coord3} {t : ℝ}
    (hxi : DifferentiableAt ℝ (fun y ↦ xi y t) xhat)
    (heta : DifferentiableAt ℝ (fun y ↦ eta y t) (xhat + xi xhat t))
    (hLeft : ∀ᶠ y in nhds xhat, refFromDisp eta (actualFromDisp xi y t) t = y) (k i : Fin 3) :
    (spatialJacobian (actualFromDisp xi) xhat t)⁻¹ k i =
      (if k = i then 1 else 0) + xiPullback xi (etaMatrixEntry eta k i) xhat t := by
  have hxMap : DifferentiableAt ℝ (fun y ↦ actualFromDisp xi y t) xhat :=
    differentiableAt_id.add hxi
  have hxMapInv : DifferentiableAt ℝ (fun y ↦ refFromDisp eta y t) (actualFromDisp xi xhat t) :=
    differentiableAt_id.add heta
  have hinv := congrFun (congrFun
    (Curvilinear.jacobianMatrix_inv_eq (Φ := fun y ↦ actualFromDisp xi y t)
      (Ψ := fun y ↦ refFromDisp eta y t) hxMapInv hxMap hLeft) k) i
  rw [spatialJacobian_def, ← hinv, Curvilinear.jacobianMatrix_apply]
  have hcoord : DifferentiableAt ℝ (fun y : Coord3 ↦ y k) (xhat + xi xhat t) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt
  have heta_k : DifferentiableAt ℝ (fun y ↦ eta y t k) (xhat + xi xhat t) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp (xhat + xi xhat t) heta
  have hfn : (fun y ↦ refFromDisp eta y t k) = fun y ↦ y k + eta y t k := by
    funext y
    simp [refFromDisp_apply]
  rw [actualFromDisp_apply, hfn, Curvilinear.partialDeriv_add hcoord heta_k i,
    Curvilinear.partialDeriv_coord, xiPullback_apply, etaMatrixEntry_apply, partialX_def]

/-- Inverse Jacobian relation `η_{ki}^ξ = -∑_m ξ_{k,m} J^{-1}_{mi}` (Section 3). -/
theorem etaMatrixEntry_pullback_eq {xi eta : VectorField} {xhat : Coord3} {t : ℝ}
    (hxi : DifferentiableAt ℝ (fun y ↦ xi y t) xhat)
    (heta : DifferentiableAt ℝ (fun y ↦ eta y t) (xhat + xi xhat t))
    (hLeft : ∀ᶠ y in nhds xhat, refFromDisp eta (actualFromDisp xi y t) t = y) (k i : Fin 3) :
    xiPullback xi (etaMatrixEntry eta k i) xhat t =
      -∑ m : Fin 3,
        partialX m (fun y s ↦ xi y s k) xhat t *
          (spatialJacobian (actualFromDisp xi) xhat t)⁻¹ m i := by
  have hxMap : DifferentiableAt ℝ (fun y ↦ actualFromDisp xi y t) xhat :=
    differentiableAt_id.add hxi
  have hxMapInv : DifferentiableAt ℝ (fun y ↦ refFromDisp eta y t) (actualFromDisp xi xhat t) :=
    differentiableAt_id.add heta
  have hmul : spatialJacobian (actualFromDisp xi) xhat t *
      (spatialJacobian (actualFromDisp xi) xhat t)⁻¹ = 1 := by
    rw [spatialJacobian_def, ← Curvilinear.jacobianMatrix_inv_eq
      (Φ := fun y ↦ actualFromDisp xi y t) (Ψ := fun y ↦ refFromDisp eta y t) hxMapInv hxMap hLeft]
    exact Curvilinear.jacobianMatrix_comp_inv_right hxMapInv hxMap hLeft
  have hki := congrFun (congrFun hmul k) i
  simp only [Matrix.mul_apply, Matrix.one_apply] at hki
  have hsum : ∑ m : Fin 3, ((if k = m then (1 : ℝ) else 0) +
      partialX m (fun y s ↦ xi y s k) xhat t) *
      (spatialJacobian (actualFromDisp xi) xhat t)⁻¹ m i = if k = i then 1 else 0 := by
    refine (Finset.sum_congr rfl fun m _ ↦ ?_).trans hki
    rw [spatialJacobian_actualFromDisp hxi k m]
  simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hsum
  rw [spatialJacobian_inv_eq_add_eta hxi heta hLeft k i] at hsum
  linarith

theorem differentiableAt_space_of_prod {φ : ScalarField} {x : Coord3} {t : ℝ}
    (hφ : DifferentiableAt ℝ (fun q : Coord3 × ℝ ↦ φ q.1 q.2) (x, t)) :
    DifferentiableAt ℝ (fun y ↦ φ y t) x := by
  change DifferentiableAt ℝ ((fun q : Coord3 × ℝ ↦ φ q.1 q.2) ∘ fun y ↦ (y, t)) x
  exact hφ.comp x (differentiableAt_id.prodMk (differentiableAt_const t))

theorem differentiableAt_time_of_prod {φ : ScalarField} {x : Coord3} {t : ℝ}
    (hφ : DifferentiableAt ℝ (fun q : Coord3 × ℝ ↦ φ q.1 q.2) (x, t)) :
    DifferentiableAt ℝ (fun s ↦ φ x s) t := by
  change DifferentiableAt ℝ ((fun q : Coord3 × ℝ ↦ φ q.1 q.2) ∘ fun s ↦ (x, s)) t
  exact hφ.comp t ((differentiableAt_const x).prodMk differentiableAt_id)

theorem contDiffAt_space_of_prod {n : WithTop ℕ∞} {φ : ScalarField} {x : Coord3} {t : ℝ}
    (hφ : ContDiffAt ℝ n (fun q : Coord3 × ℝ ↦ φ q.1 q.2) (x, t)) :
    ContDiffAt ℝ n (fun y ↦ φ y t) x := by
  change ContDiffAt ℝ n ((fun q : Coord3 × ℝ ↦ φ q.1 q.2) ∘ fun y ↦ (y, t)) x
  exact hφ.comp x (contDiffAt_id.prodMk contDiffAt_const)

theorem differentiableAt_coord3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Coord3} {x : E} (hf : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ f y i) x) :
    DifferentiableAt ℝ f x := by
  have heq : f = (EuclideanSpace.equiv (Fin 3) ℝ).symm ∘ fun y i ↦ f y i := by
    funext y
    ext i
    rfl
  rw [heq]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.differentiableAt.comp x (differentiableAt_pi.mpr hf)

private lemma differentiableAt_fderiv_prod_apply {φ : ScalarField} {x : Coord3} {t : ℝ}
    (hφ : ContDiffAt ℝ 2 (fun q : Coord3 × ℝ ↦ φ q.1 q.2) (x, t)) (v : Coord3 × ℝ) :
    DifferentiableAt ℝ (fun q : Coord3 × ℝ ↦ fderiv ℝ (fun p : Coord3 × ℝ ↦ φ p.1 p.2) q v)
      (x, t) :=
  ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
    (differentiableAt_const v)

private lemma partialT_eventuallyEq_fderiv {φ : ScalarField} {x : Coord3} {t : ℝ}
    (hφ : ContDiffAt ℝ 2 (fun q : Coord3 × ℝ ↦ φ q.1 q.2) (x, t)) :
    (fun q : Coord3 × ℝ ↦ partialT φ q.1 q.2) =ᶠ[nhds (x, t)]
      fun q ↦ fderiv ℝ (fun p : Coord3 × ℝ ↦ φ p.1 p.2) q (0, 1) := by
  let F : Coord3 × ℝ → ℝ := fun q ↦ φ q.1 q.2
  have hev : ∀ᶠ q in nhds (x, t), DifferentiableAt ℝ F q :=
    (hφ.eventually (by norm_num)).mono fun _ hq ↦ hq.differentiableAt (by norm_num)
  filter_upwards [hev] with q hq
  have hpair : HasFDerivAt (fun r : ℝ ↦ (q.1, r)) (ContinuousLinearMap.inr ℝ Coord3 ℝ) q.2 :=
    (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
  have hcomp := ((hq.hasFDerivAt.comp q.2 hpair).hasDerivAt).deriv
  rw [partialT_def]
  change deriv (F ∘ fun r : ℝ ↦ (q.1, r)) q.2 = _
  rw [hcomp]
  rfl

private lemma partialX_eventuallyEq_fderiv {φ : ScalarField} {x : Coord3} {t : ℝ}
    (hφ : ContDiffAt ℝ 2 (fun q : Coord3 × ℝ ↦ φ q.1 q.2) (x, t)) (k : Fin 3) :
    (fun q : Coord3 × ℝ ↦ partialX k φ q.1 q.2) =ᶠ[nhds (x, t)]
      fun q ↦ fderiv ℝ (fun p : Coord3 × ℝ ↦ φ p.1 p.2) q (EuclideanSpace.single k 1, 0) := by
  let F : Coord3 × ℝ → ℝ := fun q ↦ φ q.1 q.2
  have hev : ∀ᶠ q in nhds (x, t), DifferentiableAt ℝ F q :=
    (hφ.eventually (by norm_num)).mono fun _ hq ↦ hq.differentiableAt (by norm_num)
  filter_upwards [hev] with q hq
  have hpair : HasFDerivAt (fun z : Coord3 ↦ (z, q.2)) (ContinuousLinearMap.inl ℝ Coord3 ℝ) q.1 :=
    (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)
  have hcomp := (hq.hasFDerivAt.comp q.1 hpair).fderiv
  rw [partialX_def, Curvilinear.partialDeriv_eq_fderiv]
  change fderiv ℝ (F ∘ fun z : Coord3 ↦ (z, q.2)) q.1 (EuclideanSpace.single k 1) = _
  rw [hcomp]
  rfl

theorem differentiableAt_partialT_space {φ : ScalarField} {x : Coord3} {t : ℝ}
    (hφ : ContDiffAt ℝ 2 (fun q : Coord3 × ℝ ↦ φ q.1 q.2) (x, t)) :
    DifferentiableAt ℝ (fun y ↦ partialT φ y t) x := by
  have hx_cont : ContinuousAt (fun y : Coord3 ↦ (y, t)) x :=
    continuousAt_id.prodMk continuousAt_const
  have hd1 := differentiableAt_fderiv_prod_apply hφ (0, 1)
  have hd2 : DifferentiableAt ℝ (fun y : Coord3 ↦ (y, t)) x :=
    differentiableAt_id.prodMk (differentiableAt_const t)
  have hd := hd1.comp x hd2
  exact hd.congr_of_eventuallyEq (hx_cont.eventually (partialT_eventuallyEq_fderiv hφ))

theorem differentiableAt_partialX_space {φ : ScalarField} {x : Coord3} {t : ℝ}
    (hφ : ContDiffAt ℝ 2 (fun q : Coord3 × ℝ ↦ φ q.1 q.2) (x, t)) (k : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ partialX k φ y t) x := by
  have hfun : (fun y ↦ partialX k φ y t) = Curvilinear.partialDeriv k (fun y ↦ φ y t) := by
    funext y
    rw [partialX_def]
  rw [hfun]
  exact Curvilinear.differentiableAt_partialDeriv (contDiffAt_space_of_prod hφ) k

theorem differentiableAt_partialX_prod {φ : ScalarField} {x : Coord3} {t : ℝ}
    (hφ : ContDiffAt ℝ 2 (fun q : Coord3 × ℝ ↦ φ q.1 q.2) (x, t)) (k : Fin 3) :
    DifferentiableAt ℝ (fun q : Coord3 × ℝ ↦ partialX k φ q.1 q.2) (x, t) :=
  (differentiableAt_fderiv_prod_apply hφ (EuclideanSpace.single k 1, 0)).congr_of_eventuallyEq
    (partialX_eventuallyEq_fderiv hφ k)

theorem differentiableAt_partialT_prod {φ : ScalarField} {x : Coord3} {t : ℝ}
    (hφ : ContDiffAt ℝ 2 (fun q : Coord3 × ℝ ↦ φ q.1 q.2) (x, t)) :
    DifferentiableAt ℝ (fun q : Coord3 × ℝ ↦ partialT φ q.1 q.2) (x, t) :=
  (differentiableAt_fderiv_prod_apply hφ (0, 1)).congr_of_eventuallyEq
    (partialT_eventuallyEq_fderiv hφ)

theorem differentiableAt_materialDeriv_prod {u : VectorField} {φ : ScalarField}
    {x : Coord3} {t : ℝ}
    (hu : ∀ k : Fin 3, DifferentiableAt ℝ (fun q : Coord3 × ℝ ↦ u q.1 q.2 k) (x, t))
    (hφ : ContDiffAt ℝ 2 (fun q : Coord3 × ℝ ↦ φ q.1 q.2) (x, t)) :
    DifferentiableAt ℝ (fun q : Coord3 × ℝ ↦ materialDeriv u φ q.1 q.2) (x, t) := by
  have hfun : (fun q : Coord3 × ℝ ↦ materialDeriv u φ q.1 q.2) =
      fun q ↦ partialT φ q.1 q.2 + ∑ k : Fin 3, u q.1 q.2 k * partialX k φ q.1 q.2 := by
    funext q
    rw [materialDeriv_def]
  rw [hfun]
  refine (differentiableAt_partialT_prod hφ).add ?_
  exact DifferentiableAt.fun_sum fun k _ ↦ (hu k).mul (differentiableAt_partialX_prod hφ k)

theorem materialDeriv_add {u : VectorField} {φ ψ : ScalarField} {x : Coord3} {t : ℝ}
    (hφ : DifferentiableAt ℝ (fun q : Coord3 × ℝ ↦ φ q.1 q.2) (x, t))
    (hψ : DifferentiableAt ℝ (fun q : Coord3 × ℝ ↦ ψ q.1 q.2) (x, t)) :
    materialDeriv u (fun y s ↦ φ y s + ψ y s) x t =
      materialDeriv u φ x t + materialDeriv u ψ x t := by
  rw [materialDeriv_def, materialDeriv_def, materialDeriv_def]
  rw [partialT_add (differentiableAt_time_of_prod hφ) (differentiableAt_time_of_prod hψ)]
  have hx : ∀ k : Fin 3,
      partialX k (fun y s ↦ φ y s + ψ y s) x t = partialX k φ x t + partialX k ψ x t :=
    fun k ↦ partialX_add (differentiableAt_space_of_prod hφ) (differentiableAt_space_of_prod hψ) k
  simp_rw [hx, mul_add, Finset.sum_add_distrib]
  ring

theorem materialDeriv_sub {u : VectorField} {φ ψ : ScalarField} {x : Coord3} {t : ℝ}
    (hφ : DifferentiableAt ℝ (fun q : Coord3 × ℝ ↦ φ q.1 q.2) (x, t))
    (hψ : DifferentiableAt ℝ (fun q : Coord3 × ℝ ↦ ψ q.1 q.2) (x, t)) :
    materialDeriv u (fun y s ↦ φ y s - ψ y s) x t =
      materialDeriv u φ x t - materialDeriv u ψ x t := by
  rw [materialDeriv_def, materialDeriv_def, materialDeriv_def]
  rw [partialT_sub (differentiableAt_time_of_prod hφ) (differentiableAt_time_of_prod hψ)]
  have hx : ∀ k : Fin 3,
      partialX k (fun y s ↦ φ y s - ψ y s) x t = partialX k φ x t - partialX k ψ x t :=
    fun k ↦ partialX_sub (differentiableAt_space_of_prod hφ) (differentiableAt_space_of_prod hψ) k
  simp_rw [hx, mul_sub, Finset.sum_sub_distrib]
  ring

theorem materialDeriv_neg (u : VectorField) (φ : ScalarField) (x : Coord3) (t : ℝ) :
    materialDeriv u (fun y s ↦ -φ y s) x t = -materialDeriv u φ x t := by
  rw [materialDeriv_def, materialDeriv_def, partialT_neg]
  simp_rw [partialX_neg, mul_neg, Finset.sum_neg_distrib]
  ring

theorem materialDeriv_mul {u : VectorField} {φ ψ : ScalarField} {x : Coord3} {t : ℝ}
    (hφ : DifferentiableAt ℝ (fun q : Coord3 × ℝ ↦ φ q.1 q.2) (x, t))
    (hψ : DifferentiableAt ℝ (fun q : Coord3 × ℝ ↦ ψ q.1 q.2) (x, t)) :
    materialDeriv u (fun y s ↦ φ y s * ψ y s) x t =
      materialDeriv u φ x t * ψ x t + φ x t * materialDeriv u ψ x t := by
  rw [materialDeriv_def, materialDeriv_def, materialDeriv_def]
  rw [partialT_mul (differentiableAt_time_of_prod hφ) (differentiableAt_time_of_prod hψ)]
  have hx : ∀ k : Fin 3,
      partialX k (fun y s ↦ φ y s * ψ y s) x t =
        partialX k φ x t * ψ x t + φ x t * partialX k ψ x t :=
    fun k ↦ partialX_mul (differentiableAt_space_of_prod hφ) (differentiableAt_space_of_prod hψ) k
  simp_rw [hx]
  have hsum : ∑ k : Fin 3, u x t k * (partialX k φ x t * ψ x t + φ x t * partialX k ψ x t) =
      (∑ k : Fin 3, u x t k * partialX k φ x t) * ψ x t +
        φ x t * ∑ k : Fin 3, u x t k * partialX k ψ x t := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum]
  ring

theorem materialDeriv_finset_sum {ι : Type*} (s : Finset ι) {u : VectorField}
    {φ : ι → ScalarField} {x : Coord3} {t : ℝ}
    (hφ : ∀ a ∈ s, DifferentiableAt ℝ (fun q : Coord3 × ℝ ↦ φ a q.1 q.2) (x, t)) :
    materialDeriv u (fun y r ↦ ∑ a ∈ s, φ a y r) x t =
      ∑ a ∈ s, materialDeriv u (φ a) x t := by
  rw [materialDeriv_def]
  rw [partialT_finset_sum s (fun a ha ↦ differentiableAt_time_of_prod (hφ a ha))]
  have hx : ∀ k : Fin 3,
      partialX k (fun y r ↦ ∑ a ∈ s, φ a y r) x t = ∑ a ∈ s, partialX k (φ a) x t :=
    fun k ↦ partialX_finset_sum s (fun a ha ↦ differentiableAt_space_of_prod (hφ a ha)) k
  simp_rw [hx, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [materialDeriv_def]

/-- Commutator between spatial differentiation `∂_i` and material derivative `D_u`:
`∂_i (D_u φ) = D_u (∂_i φ) + ∑_k (∂_i u_k) (∂_k φ)`. -/
theorem partialX_materialDeriv {u : VectorField} {φ : ScalarField} {x : Coord3} {t : ℝ}
    (hu : ∀ k : Fin 3, DifferentiableAt ℝ (fun y ↦ u y t k) x)
    (hφ : ContDiffAt ℝ 2 (fun q : Coord3 × ℝ ↦ φ q.1 q.2) (x, t)) (i : Fin 3) :
    partialX i (materialDeriv u φ) x t =
      materialDeriv u (partialX i φ) x t +
        ∑ k : Fin 3, partialX i (fun y s ↦ u y s k) x t * partialX k φ x t := by
  have hfun : materialDeriv u φ =
      fun y s ↦ partialT φ y s + ∑ k : Fin 3, u y s k * partialX k φ y s := by
    funext y s
    rw [materialDeriv_def]
  rw [hfun]
  have hdT : DifferentiableAt ℝ (fun y ↦ partialT φ y t) x := differentiableAt_partialT_space hφ
  have hdX : ∀ k : Fin 3, DifferentiableAt ℝ (fun y ↦ partialX k φ y t) x :=
    fun k ↦ differentiableAt_partialX_space hφ k
  have hdProd : ∀ k : Fin 3, DifferentiableAt ℝ (fun y ↦ u y t k * partialX k φ y t) x :=
    fun k ↦ (hu k).mul (hdX k)
  have hdSum : DifferentiableAt ℝ (fun y ↦ ∑ k : Fin 3, u y t k * partialX k φ y t) x :=
    DifferentiableAt.fun_sum fun k _ ↦ hdProd k
  rw [partialX_add hdT hdSum i, partialX_partialT_comm hφ i,
    partialX_finset_sum Finset.univ (fun k _ ↦ hdProd k) i]
  have hterm : ∀ k : Fin 3,
      partialX i (fun y s ↦ u y s k * partialX k φ y s) x t =
        partialX i (fun y s ↦ u y s k) x t * partialX k φ x t +
          u x t k * partialX k (partialX i φ) x t := by
    intro k
    rw [partialX_mul (hu k) (hdX k) i]
    congr 2
    simp only [partialX_def]
    exact Curvilinear.partialDeriv_comm (contDiffAt_space_of_prod hφ) i k
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [materialDeriv_def]
  ring

end Papers.arxiv_2601_13237
