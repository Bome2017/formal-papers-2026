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

public import Papers.arxiv_2601_13237.MaterialDeriv

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Semi-Lagrangian Governing Equations

Formalizes the exact semi-Lagrangian continuity and momentum equations of Section 3 of
V. A. Vladimirov, *"Discover the GLM and pseudo-Lagrangian equations of fluid dynamics on four
pages"* (`arXiv:2601.13237v1`):
- Exact semi-Lagrangian continuity equation `uHat_{i,i} = -D_hat ξ_{i,i} - η_{ki}^ξ D_hat ξ_{i,k}`
  (`\eqref{cont-A}`) and its equivalence with pseudo-Lagrangian incompressibility.
- Pseudomomentum `Π_i = -ξ_{k,i} D_hat ξ_k` and modified pressure `p^* = p^ξ - u_k^ξ u_k^ξ / 2`.
- Exact repaired semi-Lagrangian momentum equation (`\eqref{Euler-full}`) and end-to-end
  equivalence with the Eulerian and pseudo-Lagrangian incompressible Euler equations.

## Main declarations

* `SemiLagrangianContinuityEqs`, `semiLagrangianContinuity_iff_pseudoLagrangianContinuity`: exact
  semi-Lagrangian continuity equation (`\eqref{cont-A}`).
* `pseudomomentum`, `modifiedPressure`, `modifiedPressure_eq_expanded`: pseudomomentum and
  modified pressure definitions and kinetic energy expansion.
* `RepairedSemiLagrangianMomentumEqs`,
  `repairedSemiLagrangianMomentum_iff_pseudoLagrangianMomentum`,
  `repairedSemiLagrangianEqs_iff_incompressibleEulerEqs`: exact repaired semi-Lagrangian momentum
  equation (`\eqref{Euler-full}`) and full equivalence with `IncompressibleEulerEqs`.

## Source correspondence

* `main.tex` (`arXiv:2601.13237v1`), Section 3:
  - `\label{cont-A}`: `SemiLagrangianContinuityEqs`,
    `semiLagrangianContinuity_iff_pseudoLagrangianContinuity`.
  - `\label{Euler-full}`: `pseudomomentum`, `modifiedPressure`,
    `RepairedSemiLagrangianMomentumEqs`,
    `repairedSemiLagrangianMomentum_iff_pseudoLagrangianMomentum`,
    `repairedSemiLagrangianEqs_iff_incompressibleEulerEqs`.

## Formalization Notes

Equation `\eqref{Euler-full}` omits `(uHat_k D_hat ξ_k)_{,i}` on its left-hand side; see
`Papers/arxiv_2601_13237/SemiLagrangianErratum.lean` and `README.md#formalization-notes`.
-/

public section

open PaperLib
open scoped Matrix

namespace Papers.arxiv_2601_13237

/-! ### Exact semi-Lagrangian continuity equation (`\eqref{cont-A}`) -/

/-- Exact semi-Lagrangian continuity equation (`\eqref{cont-A}`):
`uHat_{i,i} = -D_hat ξ_{i,i} - η_{ki}^ξ D_hat ξ_{i,k}`. -/
def SemiLagrangianContinuityEqs (uHat xi eta : VectorField) (xhat : Coord3) (t : ℝ) : Prop :=
  ∑ i : Fin 3, partialX i (fun y s ↦ uHat y s i) xhat t =
    -∑ i : Fin 3,
        materialDeriv uHat (fun y s ↦ partialX i (fun z r ↦ xi z r i) y s) xhat t -
      ∑ k : Fin 3, ∑ i : Fin 3,
        xiPullback xi (etaMatrixEntry eta k i) xhat t *
          materialDeriv uHat (fun y s ↦ partialX k (fun z r ↦ xi z r i) y s) xhat t

theorem semiLagrangianContinuityEqs_iff (uHat xi eta : VectorField) (xhat : Coord3) (t : ℝ) :
    SemiLagrangianContinuityEqs uHat xi eta xhat t ↔
      ∑ i : Fin 3, partialX i (fun y s ↦ uHat y s i) xhat t =
        -∑ i : Fin 3,
            materialDeriv uHat (fun y s ↦ partialX i (fun z r ↦ xi z r i) y s) xhat t -
          ∑ k : Fin 3, ∑ i : Fin 3,
            xiPullback xi (etaMatrixEntry eta k i) xhat t *
              materialDeriv uHat (fun y s ↦ partialX k (fun z r ↦ xi z r i) y s) xhat t :=
  Iff.rfl

/-- Exact equivalence between the pseudo-Lagrangian incompressibility constraint
`∑_{k,i} J^{-1}_{ki} ∂u_i^ξ/∂xHat_k = 0` (`\eqref{Pseudo-Eqn}`) and the semi-Lagrangian
continuity equation `uHat_{i,i} = -D_hat ξ_{i,i} - η_{ki}^ξ D_hat ξ_{i,k}` (`\eqref{cont-A}`). -/
theorem semiLagrangianContinuity_iff_pseudoLagrangianContinuity
    {uHat uPull xi eta : VectorField} {xhat : Coord3} {t : ℝ}
    (hxi : ∀ i : Fin 3, ContDiffAt ℝ 2 (fun q : Coord3 × ℝ ↦ xi q.1 q.2 i) (xhat, t))
    (huHat : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ uHat y t i) xhat)
    (heta : DifferentiableAt ℝ (fun y ↦ eta y t) (xhat + xi xhat t))
    (hLeft : ∀ᶠ y in nhds xhat, refFromDisp eta (actualFromDisp xi y t) t = y)
    (huPull_eq : ∀ i : Fin 3, ∀ᶠ y in nhds xhat,
      uPull y t i = uHat y t i + materialDeriv uHat (fun z r ↦ xi z r i) y t) :
    (∑ k : Fin 3, ∑ i : Fin 3,
      (spatialJacobian (actualFromDisp xi) xhat t)⁻¹ k i *
        partialX k (fun y s ↦ uPull y s i) xhat t = 0) ↔
      SemiLagrangianContinuityEqs uHat xi eta xhat t := by
  have hxi_space : DifferentiableAt ℝ (fun y ↦ xi y t) xhat :=
    differentiableAt_coord3 fun i ↦ differentiableAt_space_of_prod
      (φ := fun q1 q2 ↦ xi q1 q2 i) ((hxi i).differentiableAt (by norm_num))
  have hJinv : ∀ k i : Fin 3,
      (spatialJacobian (actualFromDisp xi) xhat t)⁻¹ k i =
        (if k = i then 1 else 0) + xiPullback xi (etaMatrixEntry eta k i) xhat t :=
    spatialJacobian_inv_eq_add_eta hxi_space heta hLeft
  have hJ_mul_inv : (spatialJacobian (actualFromDisp xi) xhat t)⁻¹ *
      spatialJacobian (actualFromDisp xi) xhat t = 1 := by
    have hxMap : DifferentiableAt ℝ (fun y ↦ actualFromDisp xi y t) xhat :=
      differentiableAt_actualFromDisp hxi_space
    have hxMapInv : DifferentiableAt ℝ (fun y ↦ refFromDisp eta y t) (actualFromDisp xi xhat t) :=
      differentiableAt_refFromDisp (by simpa [actualFromDisp_apply] using heta)
    rw [spatialJacobian_def, ← Curvilinear.jacobianMatrix_inv_eq
      (Φ := fun y ↦ actualFromDisp xi y t) (Ψ := fun y ↦ refFromDisp eta y t) hxMapInv hxMap hLeft]
    exact Curvilinear.jacobianMatrix_comp_inv_left
      (Φ := fun y ↦ actualFromDisp xi y t) (Ψ := fun y ↦ refFromDisp eta y t) hxMapInv hxMap hLeft
  have hJinv_xi : ∀ k m : Fin 3,
      ∑ i : Fin 3, (spatialJacobian (actualFromDisp xi) xhat t)⁻¹ k i *
        partialX m (fun y s ↦ xi y s i) xhat t =
        (if k = m then 1 else 0) - (spatialJacobian (actualFromDisp xi) xhat t)⁻¹ k m := by
    intro k m
    have hkm := congrFun (congrFun hJ_mul_inv k) m
    simp only [Matrix.mul_apply, Matrix.one_apply] at hkm
    have hsum : ∑ i : Fin 3, (spatialJacobian (actualFromDisp xi) xhat t)⁻¹ k i *
        ((if i = m then (1 : ℝ) else 0) + partialX m (fun y s ↦ xi y s i) xhat t) =
        if k = m then 1 else 0 := by
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hkm
      rw [spatialJacobian_actualFromDisp hxi_space i m]
    simp_rw [mul_add, Finset.sum_add_distrib] at hsum
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum
    linarith
  have huPull_dx : ∀ k i : Fin 3,
      partialX k (fun y s ↦ uPull y s i) xhat t =
        partialX k (fun y s ↦ uHat y s i) xhat t +
          materialDeriv uHat (fun y s ↦ partialX k (fun z r ↦ xi z r i) y s) xhat t +
          ∑ m : Fin 3, partialX k (fun y s ↦ uHat y s m) xhat t *
            partialX m (fun y s ↦ xi y s i) xhat t := by
    intro k i
    have hcongr : (fun y ↦ uPull y t i) =ᶠ[nhds xhat]
        fun y ↦ uHat y t i + materialDeriv uHat (fun z r ↦ xi z r i) y t := huPull_eq i
    rw [partialX_def, Curvilinear.partialDeriv_congr_eventuallyEq hcongr k,
      ← partialX_def k (fun y _ ↦ uHat y t i + materialDeriv uHat (fun z r ↦ xi z r i) y t) xhat t]
    have hDxi_diff : DifferentiableAt ℝ
        (fun y ↦ materialDeriv uHat (fun z r ↦ xi z r i) y t) xhat := by
      have hfun : (fun y ↦ materialDeriv uHat (fun z r ↦ xi z r i) y t) =
          fun y ↦ partialT (fun z r ↦ xi z r i) y t +
            ∑ m : Fin 3, uHat y t m * partialX m (fun z r ↦ xi z r i) y t := by
        funext y
        rw [materialDeriv_def]
      rw [hfun]
      refine (differentiableAt_partialT_space (hxi i)).add ?_
      exact DifferentiableAt.fun_sum fun m _ ↦
        (huHat m).mul (differentiableAt_partialX_space (hxi i) m)
    rw [partialX_add (φ := fun y _ ↦ uHat y t i)
      (ψ := fun y _ ↦ materialDeriv uHat (fun z r ↦ xi z r i) y t) (huHat i) hDxi_diff k]
    have hpx_u : partialX k (fun y _ ↦ uHat y t i) xhat t =
        partialX k (fun y s ↦ uHat y s i) xhat t := by
      simp only [partialX_def]
    have hpx_xi : partialX k (fun y _ ↦ materialDeriv uHat (fun z r ↦ xi z r i) y t) xhat t =
        partialX k (materialDeriv uHat (fun z r ↦ xi z r i)) xhat t := by
      simp only [partialX_def]
    rw [hpx_u, hpx_xi, partialX_materialDeriv huHat (hxi i) k]
    ring
  have hLHS : ∑ k : Fin 3, ∑ i : Fin 3,
      (spatialJacobian (actualFromDisp xi) xhat t)⁻¹ k i *
        partialX k (fun y s ↦ uPull y s i) xhat t =
      (∑ i : Fin 3, partialX i (fun y s ↦ uHat y s i) xhat t) +
        (∑ i : Fin 3, materialDeriv uHat (fun y s ↦ partialX i (fun z r ↦ xi z r i) y s) xhat t) +
        (∑ k : Fin 3, ∑ i : Fin 3, xiPullback xi (etaMatrixEntry eta k i) xhat t *
          materialDeriv uHat (fun y s ↦ partialX k (fun z r ↦ xi z r i) y s) xhat t) := by
    simp_rw [huPull_dx, mul_add, Finset.sum_add_distrib]
    have hterm_u :
        ∑ k : Fin 3, ∑ i : Fin 3,
          (spatialJacobian (actualFromDisp xi) xhat t)⁻¹ k i *
            ∑ m : Fin 3, partialX k (fun y s ↦ uHat y s m) xhat t *
              partialX m (fun y s ↦ xi y s i) xhat t =
          (∑ m : Fin 3, partialX m (fun y s ↦ uHat y s m) xhat t) -
            ∑ k : Fin 3, ∑ m : Fin 3,
              (spatialJacobian (actualFromDisp xi) xhat t)⁻¹ k m *
                partialX k (fun y s ↦ uHat y s m) xhat t := by
      have hk : ∀ k : Fin 3,
          ∑ i : Fin 3, (spatialJacobian (actualFromDisp xi) xhat t)⁻¹ k i *
            ∑ m : Fin 3, partialX k (fun y s ↦ uHat y s m) xhat t *
              partialX m (fun y s ↦ xi y s i) xhat t =
            partialX k (fun y s ↦ uHat y s k) xhat t -
              ∑ m : Fin 3, (spatialJacobian (actualFromDisp xi) xhat t)⁻¹ k m *
                partialX k (fun y s ↦ uHat y s m) xhat t := by
        intro k
        calc
          ∑ i : Fin 3, (spatialJacobian (actualFromDisp xi) xhat t)⁻¹ k i *
              ∑ m : Fin 3, partialX k (fun y s ↦ uHat y s m) xhat t *
                partialX m (fun y s ↦ xi y s i) xhat t
              = ∑ m : Fin 3, partialX k (fun y s ↦ uHat y s m) xhat t *
                  ∑ i : Fin 3, (spatialJacobian (actualFromDisp xi) xhat t)⁻¹ k i *
                    partialX m (fun y s ↦ xi y s i) xhat t := by
                simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
          _ = ∑ m : Fin 3, partialX k (fun y s ↦ uHat y s m) xhat t *
                ((if k = m then 1 else 0) -
                  (spatialJacobian (actualFromDisp xi) xhat t)⁻¹ k m) := by
                refine Finset.sum_congr rfl fun m _ ↦ ?_
                rw [hJinv_xi k m]
          _ = partialX k (fun y s ↦ uHat y s k) xhat t -
                ∑ m : Fin 3, (spatialJacobian (actualFromDisp xi) xhat t)⁻¹ k m *
                  partialX k (fun y s ↦ uHat y s m) xhat t := by
                simp_rw [mul_sub, Finset.sum_sub_distrib, mul_boole, Finset.sum_ite_eq,
                  Finset.mem_univ, ite_true]
                congr 1
                refine Finset.sum_congr rfl fun m _ ↦ by ring
      simp_rw [hk, Finset.sum_sub_distrib]
    have hterm_Dxi :
        ∑ k : Fin 3, ∑ i : Fin 3,
          (spatialJacobian (actualFromDisp xi) xhat t)⁻¹ k i *
            materialDeriv uHat (fun y s ↦ partialX k (fun z r ↦ xi z r i) y s) xhat t =
          (∑ i : Fin 3,
              materialDeriv uHat (fun y s ↦ partialX i (fun z r ↦ xi z r i) y s) xhat t) +
            ∑ k : Fin 3, ∑ i : Fin 3,
              xiPullback xi (etaMatrixEntry eta k i) xhat t *
                materialDeriv uHat (fun y s ↦ partialX k (fun z r ↦ xi z r i) y s) xhat t := by
      have hsub : ∀ k i : Fin 3,
          (spatialJacobian (actualFromDisp xi) xhat t)⁻¹ k i *
            materialDeriv uHat (fun y s ↦ partialX k (fun z r ↦ xi z r i) y s) xhat t =
            (if k = i then 1 else 0) *
              materialDeriv uHat (fun y s ↦ partialX k (fun z r ↦ xi z r i) y s) xhat t +
              xiPullback xi (etaMatrixEntry eta k i) xhat t *
                materialDeriv uHat (fun y s ↦ partialX k (fun z r ↦ xi z r i) y s) xhat t := by
        intro k i
        rw [hJinv k i, add_mul]
      simp_rw [hsub, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [hterm_u, hterm_Dxi]
    ring
  rw [hLHS, semiLagrangianContinuityEqs_iff]
  constructor <;> intro h <;> linarith

/-! ### Repaired semi-Lagrangian momentum equations (`\eqref{Euler-full}`) -/

/-- Pseudomomentum vector `Π_i = -∑_k ξ_{k,i} D_hat ξ_k` (Section 3, `\eqref{Euler-full}`). -/
noncomputable def pseudomomentum (uHat xi : VectorField) (xhat : Coord3) (t : ℝ) : Coord3 :=
  WithLp.toLp 2 fun i ↦
    -∑ k : Fin 3, partialX i (fun y s ↦ xi y s k) xhat t *
      materialDeriv uHat (fun y s ↦ xi y s k) xhat t

@[simp]
theorem pseudomomentum_apply (uHat xi : VectorField) (xhat : Coord3) (t : ℝ) (i : Fin 3) :
    pseudomomentum uHat xi xhat t i =
      -∑ k : Fin 3, partialX i (fun y s ↦ xi y s k) xhat t *
        materialDeriv uHat (fun y s ↦ xi y s k) xhat t := (rfl)

/-- Modified pressure `p^* = p^ξ - (1/2) ∑_k (u_k^ξ)^2` (Section 3, `\eqref{Euler-full}`). -/
noncomputable def modifiedPressure (pPull : ScalarField) (uPull : VectorField)
    (xhat : Coord3) (t : ℝ) : ℝ :=
  pPull xhat t - (∑ k : Fin 3, uPull xhat t k * uPull xhat t k) / 2

@[simp]
theorem modifiedPressure_apply (pPull : ScalarField) (uPull : VectorField)
    (xhat : Coord3) (t : ℝ) :
    modifiedPressure pPull uPull xhat t =
      pPull xhat t - (∑ k : Fin 3, uPull xhat t k * uPull xhat t k) / 2 := (rfl)

/-- Expansion of `p^* = p^ξ - (1/2) |uHat + D_hat ξ|^2` when `u^ξ = uHat + D_hat ξ`. -/
theorem modifiedPressure_eq_expanded {pPull : ScalarField} {uHat uPull xi : VectorField}
    {xhat : Coord3} {t : ℝ}
    (huPull : ∀ k : Fin 3,
      uPull xhat t k = uHat xhat t k + materialDeriv uHat (fun y s ↦ xi y s k) xhat t) :
    modifiedPressure pPull uPull xhat t =
      pPull xhat t -
        (∑ k : Fin 3, (uHat xhat t k * uHat xhat t k +
          2 * (uHat xhat t k * materialDeriv uHat (fun y s ↦ xi y s k) xhat t) +
          materialDeriv uHat (fun y s ↦ xi y s k) xhat t *
            materialDeriv uHat (fun y s ↦ xi y s k) xhat t)) / 2 := by
  rw [modifiedPressure_apply]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [huPull k]
  ring

/-- Repaired exact semi-Lagrangian momentum equation corresponding to `\eqref{Euler-full}`,
including the missing spatial gradient `(∑_k uHat_k D_hat ξ_k)_{,i}` on the left-hand side. -/
def RepairedSemiLagrangianMomentumEqs (uHat xi : VectorField) (pStar : ScalarField)
    (xhat : Coord3) (t : ℝ) : Prop :=
  ∀ i : Fin 3,
    materialDeriv uHat (fun y s ↦ materialDeriv uHat (fun z r ↦ xi z r i) y s) xhat t +
      (∑ k : Fin 3, partialX i (fun y s ↦ xi y s k) xhat t *
        materialDeriv uHat (fun y s ↦ uHat y s k) xhat t) +
      materialDeriv uHat (fun y s ↦ uHat y s i - pseudomomentum uHat xi y s i) xhat t +
      (∑ k : Fin 3, partialX i (fun y s ↦ uHat y s k) xhat t *
        (uHat xhat t k - pseudomomentum uHat xi xhat t k)) +
      partialX i (fun y s ↦ ∑ k : Fin 3, uHat y s k *
        materialDeriv uHat (fun z r ↦ xi z r k) y s) xhat t =
      -partialX i pStar xhat t

theorem repairedSemiLagrangianMomentumEqs_iff (uHat xi : VectorField) (pStar : ScalarField)
    (xhat : Coord3) (t : ℝ) :
    RepairedSemiLagrangianMomentumEqs uHat xi pStar xhat t ↔
      ∀ i : Fin 3,
        materialDeriv uHat (fun y s ↦ materialDeriv uHat (fun z r ↦ xi z r i) y s) xhat t +
          (∑ k : Fin 3, partialX i (fun y s ↦ xi y s k) xhat t *
            materialDeriv uHat (fun y s ↦ uHat y s k) xhat t) +
          materialDeriv uHat (fun y s ↦ uHat y s i - pseudomomentum uHat xi y s i) xhat t +
          (∑ k : Fin 3, partialX i (fun y s ↦ uHat y s k) xhat t *
            (uHat xhat t k - pseudomomentum uHat xi xhat t k)) +
          partialX i (fun y s ↦ ∑ k : Fin 3, uHat y s k *
            materialDeriv uHat (fun z r ↦ xi z r k) y s) xhat t =
          -partialX i pStar xhat t :=
  Iff.rfl

/-- Equivalence between the pseudo-Lagrangian momentum equations (`\eqref{Pseudo-Eqn}`) and the
repaired semi-Lagrangian momentum equations (`\eqref{Euler-full}`). -/
theorem repairedSemiLagrangianMomentum_iff_pseudoLagrangianMomentum
    {uHat uPull xi : VectorField} {pPull : ScalarField} {xhat : Coord3} {t : ℝ}
    (hxi : ∀ i : Fin 3, ContDiffAt ℝ 2 (fun q : Coord3 × ℝ ↦ xi q.1 q.2 i) (xhat, t))
    (huHat : ∀ i : Fin 3, ContDiffAt ℝ 1 (fun q : Coord3 × ℝ ↦ uHat q.1 q.2 i) (xhat, t))
    (hpPull : DifferentiableAt ℝ (fun y ↦ pPull y t) xhat)
    (huPull_eq : ∀ i : Fin 3, ∀ᶠ q in nhds (xhat, t),
      uPull q.1 q.2 i = uHat q.1 q.2 i + materialDeriv uHat (fun z r ↦ xi z r i) q.1 q.2) :
    (∀ i : Fin 3,
      ∑ k : Fin 3, spatialJacobian (actualFromDisp xi) xhat t k i *
        materialDeriv uHat (fun y s ↦ uPull y s k) xhat t = -partialX i pPull xhat t) ↔
      RepairedSemiLagrangianMomentumEqs uHat xi (modifiedPressure pPull uPull) xhat t := by
  have huHat_prod : ∀ i : Fin 3,
      DifferentiableAt ℝ (fun q : Coord3 × ℝ ↦ uHat q.1 q.2 i) (xhat, t) :=
    fun i ↦ (huHat i).differentiableAt (by norm_num)
  have huHat_space : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ uHat y t i) xhat :=
    fun i ↦ differentiableAt_space_of_prod (φ := fun q1 q2 ↦ uHat q1 q2 i) (huHat_prod i)
  have hxi_space : DifferentiableAt ℝ (fun y ↦ xi y t) xhat :=
    differentiableAt_coord3 fun i ↦ differentiableAt_space_of_prod (φ := fun q1 q2 ↦ xi q1 q2 i)
      ((hxi i).differentiableAt (by norm_num))
  have hDxi_prod : ∀ k : Fin 3,
      DifferentiableAt ℝ (fun q : Coord3 × ℝ ↦ materialDeriv uHat (fun z r ↦ xi z r k) q.1 q.2)
        (xhat, t) :=
    fun k ↦ differentiableAt_materialDeriv_prod huHat_prod (hxi k)
  have hDxi_space : ∀ k : Fin 3,
      DifferentiableAt ℝ (fun y ↦ materialDeriv uHat (fun z r ↦ xi z r k) y t) xhat :=
    fun k ↦ differentiableAt_space_of_prod
      (φ := fun q1 q2 ↦ materialDeriv uHat (fun z r ↦ xi z r k) q1 q2) (hDxi_prod k)
  have hxi_deriv_prod : ∀ k i : Fin 3,
      DifferentiableAt ℝ (fun q : Coord3 × ℝ ↦ partialX i (fun z r ↦ xi z r k) q.1 q.2)
        (xhat, t) :=
    fun k i ↦ differentiableAt_partialX_prod (hxi k) i
  have hPi_prod : ∀ i : Fin 3,
      DifferentiableAt ℝ (fun q : Coord3 × ℝ ↦ pseudomomentum uHat xi q.1 q.2 i) (xhat, t) := by
    intro i
    have hfun : (fun q : Coord3 × ℝ ↦ pseudomomentum uHat xi q.1 q.2 i) =
        fun q ↦ -∑ k : Fin 3,
          partialX i (fun z r ↦ xi z r k) q.1 q.2 *
            materialDeriv uHat (fun z r ↦ xi z r k) q.1 q.2 := by
      funext q
      rw [pseudomomentum_apply]
    rw [hfun]
    exact (DifferentiableAt.fun_sum fun k _ ↦ (hxi_deriv_prod k i).mul (hDxi_prod k)).neg
  have huPull_prod : ∀ k : Fin 3,
      DifferentiableAt ℝ (fun q : Coord3 × ℝ ↦ uPull q.1 q.2 k) (xhat, t) :=
    fun k ↦ ((huHat_prod k).add (hDxi_prod k)).congr_of_eventuallyEq (huPull_eq k)
  have huPull_space : ∀ k : Fin 3, DifferentiableAt ℝ (fun y ↦ uPull y t k) xhat :=
    fun k ↦ differentiableAt_space_of_prod (φ := fun q1 q2 ↦ uPull q1 q2 k) (huPull_prod k)
  have hMat_uPull : ∀ k : Fin 3,
      materialDeriv uHat (fun y s ↦ uPull y s k) xhat t =
        materialDeriv uHat (fun y s ↦ uHat y s k) xhat t +
          materialDeriv uHat (fun y s ↦ materialDeriv uHat (fun z r ↦ xi z r k) y s) xhat t := by
    intro k
    have hT : partialT (fun y s ↦ uPull y s k) xhat t =
        partialT (fun y s ↦ uHat y s k + materialDeriv uHat (fun z r ↦ xi z r k) y s) xhat t := by
      rw [partialT_def, partialT_def]
      refine Filter.EventuallyEq.deriv_eq ?_
      have ht_cont : ContinuousAt (fun s : ℝ ↦ (xhat, s)) t :=
        continuousAt_const.prodMk continuousAt_id
      exact ht_cont.eventually (huPull_eq k)
    have hX : ∀ m : Fin 3, partialX m (fun y s ↦ uPull y s k) xhat t =
        partialX m (fun y s ↦ uHat y s k + materialDeriv uHat (fun z r ↦ xi z r k) y s)
          xhat t := by
      intro m
      rw [partialX_def, partialX_def]
      refine Curvilinear.partialDeriv_congr_eventuallyEq ?_ m
      have hx_cont : ContinuousAt (fun y : Coord3 ↦ (y, t)) xhat :=
        continuousAt_id.prodMk continuousAt_const
      exact hx_cont.eventually (huPull_eq k)
    rw [materialDeriv_def, hT]
    simp_rw [hX]
    rw [← materialDeriv_def, materialDeriv_add (huHat_prod k) (hDxi_prod k)]
  have hID : ∀ i : Fin 3,
      (∑ k : Fin 3, spatialJacobian (actualFromDisp xi) xhat t k i *
          materialDeriv uHat (fun y s ↦ uPull y s k) xhat t + partialX i pPull xhat t) =
        (materialDeriv uHat (fun y s ↦ materialDeriv uHat (fun z r ↦ xi z r i) y s) xhat t +
          (∑ k : Fin 3, partialX i (fun y s ↦ xi y s k) xhat t *
            materialDeriv uHat (fun y s ↦ uHat y s k) xhat t) +
          materialDeriv uHat (fun y s ↦ uHat y s i - pseudomomentum uHat xi y s i) xhat t +
          (∑ k : Fin 3, partialX i (fun y s ↦ uHat y s k) xhat t *
            (uHat xhat t k - pseudomomentum uHat xi xhat t k)) +
          partialX i (fun y s ↦ ∑ k : Fin 3, uHat y s k *
            materialDeriv uHat (fun z r ↦ xi z r k) y s) xhat t) +
          partialX i (modifiedPressure pPull uPull) xhat t := by
    intro i
    have hPi_mat :
        materialDeriv uHat (fun y s ↦ -pseudomomentum uHat xi y s i) xhat t =
          (∑ k : Fin 3, partialX i (fun y s ↦ xi y s k) xhat t *
            materialDeriv uHat (fun y s ↦ materialDeriv uHat (fun z r ↦ xi z r k) y s) xhat t) +
          (∑ k : Fin 3, partialX i (fun y s ↦ materialDeriv uHat (fun z r ↦ xi z r k) y s) xhat t *
            materialDeriv uHat (fun y s ↦ xi y s k) xhat t) -
          ∑ k : Fin 3, partialX i (fun y s ↦ uHat y s k) xhat t *
            (-pseudomomentum uHat xi xhat t k) := by
      have hneg_Pi : (fun y s ↦ -pseudomomentum uHat xi y s i) =
          fun y s ↦ ∑ k : Fin 3,
            partialX i (fun z r ↦ xi z r k) y s * materialDeriv uHat (fun z r ↦ xi z r k) y s := by
        funext y s
        rw [pseudomomentum_apply, neg_neg]
      rw [hneg_Pi, materialDeriv_finset_sum Finset.univ
        (fun k _ ↦ (hxi_deriv_prod k i).mul (hDxi_prod k))]
      have hterm : ∀ k : Fin 3,
          materialDeriv uHat (fun y s ↦
            partialX i (fun z r ↦ xi z r k) y s * materialDeriv uHat (fun z r ↦ xi z r k) y s)
            xhat t =
            partialX i (fun z r ↦ xi z r k) xhat t *
              materialDeriv uHat (fun y s ↦ materialDeriv uHat (fun z r ↦ xi z r k) y s) xhat t +
              (partialX i (fun y s ↦ materialDeriv uHat (fun z r ↦ xi z r k) y s) xhat t -
                ∑ m : Fin 3, partialX i (fun y s ↦ uHat y s m) xhat t *
                  partialX m (fun z r ↦ xi z r k) xhat t) *
                materialDeriv uHat (fun z r ↦ xi z r k) xhat t := by
        intro k
        rw [materialDeriv_mul (hxi_deriv_prod k i) (hDxi_prod k),
          partialX_materialDeriv huHat_space (hxi k) i]
        ring
      simp_rw [hterm]
      have hcross :
          ∑ k : Fin 3, (∑ m : Fin 3, partialX i (fun y s ↦ uHat y s m) xhat t *
              partialX m (fun z r ↦ xi z r k) xhat t) *
            materialDeriv uHat (fun z r ↦ xi z r k) xhat t =
            ∑ m : Fin 3, partialX i (fun y s ↦ uHat y s m) xhat t *
              (-pseudomomentum uHat xi xhat t m) := by
        calc
          ∑ k : Fin 3, (∑ m : Fin 3, partialX i (fun y s ↦ uHat y s m) xhat t *
              partialX m (fun z r ↦ xi z r k) xhat t) *
              materialDeriv uHat (fun z r ↦ xi z r k) xhat t
              = ∑ m : Fin 3, partialX i (fun y s ↦ uHat y s m) xhat t *
                  ∑ k : Fin 3, partialX m (fun z r ↦ xi z r k) xhat t *
                    materialDeriv uHat (fun z r ↦ xi z r k) xhat t := by
                simp_rw [Finset.sum_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun m _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ = ∑ m : Fin 3, partialX i (fun y s ↦ uHat y s m) xhat t *
                (-pseudomomentum uHat xi xhat t m) := by
                refine Finset.sum_congr rfl fun m _ ↦ ?_
                rw [pseudomomentum_apply, neg_neg]
      simp_rw [sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, hcross]
      ring
    have hPi_split :
        materialDeriv uHat (fun y s ↦ uHat y s i - pseudomomentum uHat xi y s i) xhat t =
          materialDeriv uHat (fun y s ↦ uHat y s i) xhat t +
            materialDeriv uHat (fun y s ↦ -pseudomomentum uHat xi y s i) xhat t := by
      have hsub_eq : (fun y s ↦ uHat y s i - pseudomomentum uHat xi y s i) =
          fun y s ↦ uHat y s i + -pseudomomentum uHat xi y s i := by
        funext y s
        ring
      rw [hsub_eq, materialDeriv_add (huHat_prod i) (hPi_prod i).neg]
    have hpStar_dx :
        partialX i (modifiedPressure pPull uPull) xhat t =
          partialX i pPull xhat t -
            ∑ k : Fin 3, partialX i (fun y s ↦ uPull y s k) xhat t * uPull xhat t k := by
      have hfun : modifiedPressure pPull uPull =
          fun y s ↦ pPull y s - (∑ k : Fin 3, uPull y s k * uPull y s k) / 2 := by
        funext y s
        rw [modifiedPressure_apply]
      have hsq : DifferentiableAt ℝ
          (fun y ↦ (∑ k : Fin 3, uPull y t k * uPull y t k) / 2) xhat := by
        have hsum : DifferentiableAt ℝ (fun y ↦ ∑ k : Fin 3, uPull y t k * uPull y t k) xhat :=
          DifferentiableAt.fun_sum fun k _ ↦ (huPull_space k).mul (huPull_space k)
        have hdiv := hsum.mul_const ((2 : ℝ)⁻¹)
        simpa [div_eq_mul_inv] using hdiv
      rw [hfun, partialX_sub hpPull hsq i]
      have hsum_dx :
          partialX i (fun y s ↦ (∑ k : Fin 3, uPull y s k * uPull y s k) / 2) xhat t =
            ∑ k : Fin 3, partialX i (fun y s ↦ uPull y s k) xhat t * uPull xhat t k := by
        have hhalf : (fun y s ↦ (∑ k : Fin 3, uPull y s k * uPull y s k) / 2) =
            fun y s ↦ (1 / 2 : ℝ) * ∑ k : Fin 3, uPull y s k * uPull y s k := by
          funext y s
          ring
        rw [hhalf, partialX_const_mul]
        have hsum_px :
            partialX i (fun y s ↦ ∑ k : Fin 3, uPull y s k * uPull y s k) xhat t =
              ∑ k : Fin 3, partialX i (fun y s ↦ uPull y s k * uPull y s k) xhat t :=
          partialX_finset_sum Finset.univ (φ := fun k y s ↦ uPull y s k * uPull y s k)
            (fun k _ ↦ (huPull_space k).mul (huPull_space k)) i
        rw [hsum_px]
        have hterm : ∀ k : Fin 3,
            partialX i (fun y s ↦ uPull y s k * uPull y s k) xhat t =
              2 * (partialX i (fun y s ↦ uPull y s k) xhat t * uPull xhat t k) := by
          intro k
          rw [partialX_mul (huPull_space k) (huPull_space k) i]
          ring
        simp_rw [hterm, ← Finset.mul_sum]
        ring
      rw [hsum_dx]
    have huPull_val : ∀ k : Fin 3,
        uPull xhat t k = uHat xhat t k + materialDeriv uHat (fun z r ↦ xi z r k) xhat t :=
      fun k ↦ (huPull_eq k).self_of_nhds
    have huPull_dx : ∀ k : Fin 3,
        partialX i (fun y s ↦ uPull y s k) xhat t =
          partialX i (fun y s ↦ uHat y s k) xhat t +
            partialX i (fun y s ↦ materialDeriv uHat (fun z r ↦ xi z r k) y s) xhat t := by
      intro k
      have hcongr : (fun y ↦ uPull y t k) =ᶠ[nhds xhat]
          fun y ↦ uHat y t k + materialDeriv uHat (fun z r ↦ xi z r k) y t := by
        have hx_cont : ContinuousAt (fun y : Coord3 ↦ (y, t)) xhat :=
          continuousAt_id.prodMk continuousAt_const
        exact hx_cont.eventually (huPull_eq k)
      have h0 : partialX i (fun y s ↦ uPull y s k) xhat t =
          Curvilinear.partialDeriv i (fun y ↦ uPull y t k) xhat :=
        partialX_def i (fun y s ↦ uPull y s k) xhat t
      have h1 : partialX i (fun y s ↦ uHat y s k) xhat t +
          partialX i (fun y s ↦ materialDeriv uHat (fun z r ↦ xi z r k) y s) xhat t =
          Curvilinear.partialDeriv i
            (fun y ↦ uHat y t k + materialDeriv uHat (fun z r ↦ xi z r k) y t) xhat := by
        rw [partialX_def, partialX_def]
        exact (Curvilinear.partialDeriv_add (huHat_space k) (hDxi_space k) i).symm
      rw [h0, h1]
      exact Curvilinear.partialDeriv_congr_eventuallyEq hcongr i
    have hcross_dx :
        partialX i (fun y s ↦ ∑ k : Fin 3, uHat y s k *
            materialDeriv uHat (fun z r ↦ xi z r k) y s) xhat t =
          ∑ k : Fin 3, partialX i (fun y s ↦ uHat y s k) xhat t *
              materialDeriv uHat (fun z r ↦ xi z r k) xhat t +
            ∑ k : Fin 3, uHat xhat t k *
              partialX i (fun y s ↦ materialDeriv uHat (fun z r ↦ xi z r k) y s) xhat t := by
      rw [partialX_finset_sum Finset.univ
        (φ := fun k y s ↦ uHat y s k * materialDeriv uHat (fun z r ↦ xi z r k) y s)
        (fun k _ ↦ (huHat_space k).mul (hDxi_space k)) i]
      have hterm : ∀ k : Fin 3,
          partialX i (fun y s ↦ uHat y s k *
              materialDeriv uHat (fun z r ↦ xi z r k) y s) xhat t =
            partialX i (fun y s ↦ uHat y s k) xhat t *
                materialDeriv uHat (fun z r ↦ xi z r k) xhat t +
              uHat xhat t k *
                partialX i (fun y s ↦ materialDeriv uHat (fun z r ↦ xi z r k) y s) xhat t :=
        fun k ↦ partialX_mul (φ := fun y s ↦ uHat y s k)
          (ψ := fun y s ↦ materialDeriv uHat (fun z r ↦ xi z r k) y s)
          (huHat_space k) (hDxi_space k) i
      simp_rw [hterm, Finset.sum_add_distrib]
    have hJ_expand :
        ∑ k : Fin 3, spatialJacobian (actualFromDisp xi) xhat t k i *
            materialDeriv uHat (fun y s ↦ uPull y s k) xhat t =
          materialDeriv uHat (fun y s ↦ uHat y s i) xhat t +
            materialDeriv uHat (fun y s ↦ materialDeriv uHat (fun z r ↦ xi z r i) y s) xhat t +
            (∑ k : Fin 3, partialX i (fun y s ↦ xi y s k) xhat t *
              materialDeriv uHat (fun y s ↦ uHat y s k) xhat t) +
            ∑ k : Fin 3, partialX i (fun y s ↦ xi y s k) xhat t *
              materialDeriv uHat (fun y s ↦ materialDeriv uHat (fun z r ↦ xi z r k) y s)
                xhat t := by
      have hterm : ∀ k : Fin 3,
          spatialJacobian (actualFromDisp xi) xhat t k i *
            materialDeriv uHat (fun y s ↦ uPull y s k) xhat t =
            (if k = i then 1 else 0) * (materialDeriv uHat (fun y s ↦ uHat y s k) xhat t +
              materialDeriv uHat (fun y s ↦ materialDeriv uHat (fun z r ↦ xi z r k) y s)
                xhat t) +
              (partialX i (fun y s ↦ xi y s k) xhat t *
                materialDeriv uHat (fun y s ↦ uHat y s k) xhat t +
              partialX i (fun y s ↦ xi y s k) xhat t *
                materialDeriv uHat (fun y s ↦ materialDeriv uHat (fun z r ↦ xi z r k) y s)
                  xhat t) := by
        intro k
        rw [spatialJacobian_actualFromDisp hxi_space k i, hMat_uPull k]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    have hkeq :
        ∑ k : Fin 3, partialX i (fun y s ↦ uPull y s k) xhat t * uPull xhat t k =
          (∑ k : Fin 3, partialX i (fun y s ↦ uHat y s k) xhat t * uHat xhat t k) +
          (∑ k : Fin 3, partialX i (fun y s ↦ uHat y s k) xhat t *
            materialDeriv uHat (fun z r ↦ xi z r k) xhat t) +
          (∑ k : Fin 3, uHat xhat t k *
            partialX i (fun y s ↦ materialDeriv uHat (fun z r ↦ xi z r k) y s) xhat t) +
          ∑ k : Fin 3, partialX i (fun y s ↦ materialDeriv uHat (fun z r ↦ xi z r k) y s) xhat t *
            materialDeriv uHat (fun z r ↦ xi z r k) xhat t := by
      have hterm : ∀ k : Fin 3,
          partialX i (fun y s ↦ uPull y s k) xhat t * uPull xhat t k =
            partialX i (fun y s ↦ uHat y s k) xhat t * uHat xhat t k +
            partialX i (fun y s ↦ uHat y s k) xhat t *
              materialDeriv uHat (fun z r ↦ xi z r k) xhat t +
            uHat xhat t k *
              partialX i (fun y s ↦ materialDeriv uHat (fun z r ↦ xi z r k) y s) xhat t +
            partialX i (fun y s ↦ materialDeriv uHat (fun z r ↦ xi z r k) y s) xhat t *
              materialDeriv uHat (fun z r ↦ xi z r k) xhat t := by
        intro k
        rw [huPull_dx k, huPull_val k]
        ring
      simp_rw [hterm, Finset.sum_add_distrib]
    have hprod_sum :
        ∑ k : Fin 3, partialX i (fun y s ↦ uHat y s k) xhat t *
            (uHat xhat t k - pseudomomentum uHat xi xhat t k) =
          (∑ k : Fin 3, partialX i (fun y s ↦ uHat y s k) xhat t * uHat xhat t k) +
            ∑ k : Fin 3, partialX i (fun y s ↦ uHat y s k) xhat t *
              (-pseudomomentum uHat xi xhat t k) := by
      simp_rw [sub_eq_add_neg, mul_add, Finset.sum_add_distrib]
    rw [hJ_expand, hPi_split, hPi_mat, hpStar_dx, hcross_dx, hkeq, hprod_sum]
    ring
  rw [repairedSemiLagrangianMomentumEqs_iff]
  constructor
  · intro h i
    have hi := hID i
    have hmi := h i
    linarith
  · intro h i
    have hi := hID i
    have hmi := h i
    linarith

/-- End-to-end equivalence between the Eulerian incompressible Euler equations (`\eqref{EulerEqn}`)
and the coupled repaired semi-Lagrangian momentum and continuity equations
(`\eqref{Euler-full}`–`\eqref{cont-A}`). -/
theorem repairedSemiLagrangianEqs_iff_incompressibleEulerEqs
    {u uHat xi eta : VectorField} {p : ScalarField} {xhat : Coord3} {t : ℝ}
    (hxi : ∀ i : Fin 3, ContDiffAt ℝ 2 (fun q : Coord3 × ℝ ↦ xi q.1 q.2 i) (xhat, t))
    (huHat : ∀ i : Fin 3, ContDiffAt ℝ 1 (fun q : Coord3 × ℝ ↦ uHat q.1 q.2 i) (xhat, t))
    (heta : DifferentiableAt ℝ (fun y ↦ eta y t) (xhat + xi xhat t))
    (hLeft : ∀ᶠ y in nhds xhat, refFromDisp eta (actualFromDisp xi y t) t = y)
    (hRight : ∀ᶠ z in nhds (actualFromDisp xi xhat t),
      actualFromDisp xi (refFromDisp eta z t) t = z)
    (hp : DifferentiableAt ℝ (fun y ↦ p y t) (actualFromDisp xi xhat t))
    (hu : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ u y t i) (actualFromDisp xi xhat t))
    (hMat : ∀ i : Fin 3,
      materialDeriv uHat (fun y s ↦ xiPullbackVec xi u y s i) xhat t =
        materialDeriv u (fun y s ↦ u y s i) (actualFromDisp xi xhat t) t)
    (huPull_eq : ∀ i : Fin 3, ∀ᶠ q in nhds (xhat, t),
      xiPullbackVec xi u q.1 q.2 i =
        uHat q.1 q.2 i + materialDeriv uHat (fun z r ↦ xi z r i) q.1 q.2) :
    IncompressibleEulerEqs u p (actualFromDisp xi xhat t) t ↔
      RepairedSemiLagrangianMomentumEqs uHat xi
        (modifiedPressure (xiPullback xi p) (xiPullbackVec xi u)) xhat t ∧
      SemiLagrangianContinuityEqs uHat xi eta xhat t := by
  have hxi_space : DifferentiableAt ℝ (fun y ↦ xi y t) xhat :=
    differentiableAt_coord3 fun i ↦ differentiableAt_space_of_prod (φ := fun q1 q2 ↦ xi q1 q2 i)
      ((hxi i).differentiableAt (by norm_num))
  have hxMap : DifferentiableAt ℝ (fun y ↦ actualFromDisp xi y t) xhat :=
    differentiableAt_actualFromDisp hxi_space
  have hxMapInv : DifferentiableAt ℝ (fun y ↦ refFromDisp eta y t) (actualFromDisp xi xhat t) :=
    differentiableAt_refFromDisp (by simpa [actualFromDisp_apply] using heta)
  have huHat_space : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ uHat y t i) xhat :=
    fun i ↦ differentiableAt_space_of_prod (φ := fun q1 q2 ↦ uHat q1 q2 i)
      ((huHat i).differentiableAt (by norm_num))
  have hpPull : DifferentiableAt ℝ (fun y ↦ xiPullback xi p y t) xhat := by
    have hfn : (fun y ↦ xiPullback xi p y t) = (fun y ↦ p y t) ∘ fun y ↦ actualFromDisp xi y t := by
      funext y
      simp [xiPullback_apply, actualFromDisp_apply]
    rw [hfn]
    exact hp.comp xhat hxMap
  have hx_cont : ContinuousAt (fun y : Coord3 ↦ (y, t)) xhat :=
    continuousAt_id.prodMk continuousAt_const
  have huPull_x : ∀ i : Fin 3, ∀ᶠ y in nhds xhat,
      xiPullbackVec xi u y t i = uHat y t i + materialDeriv uHat (fun z r ↦ xi z r i) y t :=
    fun i ↦ hx_cont.eventually (huPull_eq i)
  have hMat' : ∀ i : Fin 3,
      materialDeriv uHat (fun y s ↦ pullbackVector (actualFromDisp xi) u y s i) xhat t =
        materialDeriv u (fun y s ↦ u y s i) (actualFromDisp xi xhat t) t := by
    simpa only [← xiPullbackVec_eq_pullbackVector] using hMat
  calc
    IncompressibleEulerEqs u p (actualFromDisp xi xhat t) t
        ↔ PseudoLagrangianEulerEqs (actualFromDisp xi) uHat
            (pullbackVector (actualFromDisp xi) u) (pullbackScalar (actualFromDisp xi) p) xhat t :=
          eulerEqs_iff_pseudoLagrangianEulerEqs hxMap hxMapInv hLeft hRight hp hu hMat'
    _ ↔ RepairedSemiLagrangianMomentumEqs uHat xi
          (modifiedPressure (xiPullback xi p) (xiPullbackVec xi u)) xhat t ∧
        SemiLagrangianContinuityEqs uHat xi eta xhat t := by
          rw [← xiPullbackVec_eq_pullbackVector, ← xiPullback_eq_pullbackScalar,
            pseudoLagrangianEulerEqs_iff,
            repairedSemiLagrangianMomentum_iff_pseudoLagrangianMomentum hxi huHat hpPull huPull_eq,
            semiLagrangianContinuity_iff_pseudoLagrangianContinuity
              hxi huHat_space heta hLeft huPull_x]

end Papers.arxiv_2601_13237
