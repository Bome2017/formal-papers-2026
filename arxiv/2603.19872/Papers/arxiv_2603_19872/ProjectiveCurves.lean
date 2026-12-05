module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serge Tabachnikov, "On continuous 2-frieze
   patterns", arXiv:2603.19872, https://arxiv.org/abs/2603.19872. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Real.CardanoCubic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Action
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Projectivization.Action
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.Span.Defs
public import Papers.arxiv_2603_19872.Defs

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Order.IsLUB

/-!
# Projective Curves, Dual Lifts, and Tame Continuous $\mathrm{SL}_3$-Tilings

This module formalizes Section 4 (lines 328–427) of Serge Tabachnikov's *On continuous 2-frieze
patterns* (`arXiv:2603.19872`), connecting locally convex curves in $\mathbb{RP}^2$, their
unimodular lifts to $\mathbb{R}^3$, projective dual curves, third-order linear differential
equations, and tame continuous $\mathrm{SL}_3$-tilings. All results are proved unconditionally
under standard Lean axioms.

## Main declarations

* **3D determinants, $\mathrm{SL}_3(\mathbb{R})$ / contragredient dual actions, and unimodular
  lifts**:
  * `det3`, `dualSL3Act`, `dotProduct_sl3_dual`, `crossProduct_sl3`, `det3_sl3_smul`.
  * `IsUnimodularLift3`, `IsUnimodularLift3.sl3_smul`, `IsLocallyConvexLift3`,
    `unimodularNormalize3`, `isUnimodularLift3_unimodularNormalize3`, `proj_unimodularNormalize3`,
    `unimodularLift3_unique`, and `unimodularNormalize3_affine`.
* **Dual curve lift**:
  * `dualLift3`, `dualLift3_dot_self`, `dualLift3_dot_deriv`,
    `IsUnimodularLift3.dualLift3_dot_deriv_deriv`,
    `IsUnimodularLift3.dualLift3_dot_eq_zero_iff_mem_span`, `deriv_dualLift3`,
    `deriv_deriv_dualLift3`, `IsUnimodularLift3.dualLift3`,
    `IsUnimodularLift3.dualLift3_dualLift3`, `dualLift3_sl3_smul`.
* **Third-order linear ODE and uniqueness**:
  * `odeCoeffQ3`, `odeCoeffR3`, `IsUnimodularLift3.ode_eq_zero`, `ode3_unique`.
* **Curve-pair tilings, characterization, diagonal $\mathrm{SL}_3(\mathbb{R})$ uniqueness, and
  partner duality**:
  * `tilingFromCurves`, `tilingFromCurves_sl3_invariant`,
    `isContinuousSL3Tiling_tilingFromCurves`, `isTameContinuousSL3Tiling_tilingFromCurves`,
    `IsContinuousSL3Tiling.exists_tilingFromCurves`,
    `IsTameContinuousSL3Tiling.exists_tilingFromCurves`,
    `existsUnique_sl3_of_tilingFromCurves_eq`, `twoFriezePartner_tilingFromCurves`,
    `isContinuousTwoFrieze_tilingFromCurves`.

## Source correspondence

* `Draft5.tex`, Section 4 (`\label{sect:1stres}`, lines 328–427):
  * Unimodular lifts, affine normalization, and 3rd-order ODE (lines 328–343).
  * First `Lemma` (`\label{lm:dual}`, lines 349–374): `dualLift3`,
    `IsUnimodularLift3.dualLift3`, `IsUnimodularLift3.dualLift3_dualLift3`.
  * `Proposition` (`\label{pr:constr1}`, lines 380–400):
    `isTameContinuousSL3Tiling_tilingFromCurves`, `IsContinuousSL3Tiling.exists_tilingFromCurves`,
    `isTameContinuousSL3Tiling_iff_exists_tilingFromCurves`,
    `existsUnique_sl3_of_tilingFromCurves_eq`.
  * Second `Lemma` (`\label{lm:dual}`, lines 405–426): `twoFriezePartner_tilingFromCurves`,
    `isContinuousTwoFrieze_tilingFromCurves`.

## Formalization notes

None for lines 328–427.
-/

public section

noncomputable section

open Filter Matrix Set
open scoped ContDiff Matrix MatrixGroups Topology

namespace Papers.arxiv_2603_19872

/-! ### 1. 3D Determinants, $\mathrm{SL}_3(\mathbb{R})$ Actions, and Unimodular Lifts -/

/-- The $3 \times 3$ determinant $\det(u, v, w)$ of three vectors in $\mathbb{R}^3$. -/
def det3 (u v w : Fin 3 → ℝ) : ℝ := Matrix.det ![u, v, w]

/-- Definitional unfolding of `det3`. -/
theorem det3_def (u v w : Fin 3 → ℝ) : det3 u v w = Matrix.det ![u, v, w] := by rfl

/-- Evaluation of `det3` as a $3 \times 3$ row matrix determinant. -/
@[simp, grind =]
theorem det3_apply (u v w : Fin 3 → ℝ) : det3 u v w = Matrix.det ![u, v, w] := by rfl

/-- Scalar triple product identity $\det(u, v, w) = u \cdot (v \times w)$. -/
theorem det3_eq_dot_cross (u v w : Fin 3 → ℝ) : det3 u v w = u ⬝ᵥ (v ⨯₃ w) :=
  (triple_product_eq_det u v w).symm

/-- Cyclic permutation invariance of `det3`. -/
theorem det3_cycle (u v w : Fin 3 → ℝ) : det3 u v w = det3 v w u := by
  rw [det3_eq_dot_cross, det3_eq_dot_cross, triple_product_permutation]

/-- Swapping the last two vectors negates `det3`. -/
theorem det3_swap_right (u v w : Fin 3 → ℝ) : det3 u w v = -det3 u v w := by
  rw [det3_eq_dot_cross, det3_eq_dot_cross, ← cross_anticomm, dotProduct_neg]

/-- Swapping the first two vectors negates `det3`. -/
theorem det3_swap_left (u v w : Fin 3 → ℝ) : det3 v u w = -det3 u v w := by
  rw [det3_cycle, det3_swap_right, det3_cycle]

/-- `det3` vanishes when the last two arguments coincide. -/
theorem det3_self_right (u v : Fin 3 → ℝ) : det3 u v v = 0 := by
  rw [det3_eq_dot_cross, cross_self, dotProduct_zero]

/-- `det3` vanishes when the first two arguments coincide. -/
theorem det3_self_left (u w : Fin 3 → ℝ) : det3 u u w = 0 := by
  rw [det3_cycle, det3_cycle, det3_self_right]

/-- `det3` vanishes when the outer arguments coincide. -/
theorem det3_self_outer (u v : Fin 3 → ℝ) : det3 u v u = 0 := by
  rw [det3_cycle, det3_self_right]

/-- Additivity of `det3` in the first argument. -/
theorem det3_add_left (u₁ u₂ v w : Fin 3 → ℝ) :
    det3 (u₁ + u₂) v w = det3 u₁ v w + det3 u₂ v w := by
  simp only [det3_eq_dot_cross, add_dotProduct]

/-- Additivity of `det3` in the second argument. -/
theorem det3_add_mid (u v₁ v₂ w : Fin 3 → ℝ) :
    det3 u (v₁ + v₂) w = det3 u v₁ w + det3 u v₂ w := by
  simp only [det3_eq_dot_cross, map_add, LinearMap.add_apply, dotProduct_add]

/-- Additivity of `det3` in the third argument. -/
theorem det3_add_right (u v w₁ w₂ : Fin 3 → ℝ) :
    det3 u v (w₁ + w₂) = det3 u v w₁ + det3 u v w₂ := by
  simp only [det3_eq_dot_cross, map_add, dotProduct_add]

/-- Scalar homogeneity of `det3` in the first argument. -/
theorem det3_smul_left (c : ℝ) (u v w : Fin 3 → ℝ) :
    det3 (c • u) v w = c * det3 u v w := by
  simp only [det3_eq_dot_cross, smul_dotProduct, smul_eq_mul]

/-- Scalar homogeneity of `det3` in the second argument. -/
theorem det3_smul_mid (c : ℝ) (u v w : Fin 3 → ℝ) :
    det3 u (c • v) w = c * det3 u v w := by
  simp only [det3_eq_dot_cross, map_smul, LinearMap.smul_apply, dotProduct_smul, smul_eq_mul]

/-- Scalar homogeneity of `det3` in the third argument. -/
theorem det3_smul_right (c : ℝ) (u v w : Fin 3 → ℝ) :
    det3 u v (c • w) = c * det3 u v w := by
  simp only [det3_eq_dot_cross, map_smul, dotProduct_smul, smul_eq_mul]

/-- Determinant identity $\det(u \times v, u \times w, v \times w) = \det(u, v, w)^2$. -/
theorem det3_cross_eq (u v w : Fin 3 → ℝ) :
    det3 (u ⨯₃ v) (u ⨯₃ w) (v ⨯₃ w) = det3 u v w ^ 2 := by
  have hcross : (u ⨯₃ w) ⨯₃ (v ⨯₃ w) = det3 u v w • w := by
    rw [cross_cross_eq_smul_sub_smul', dotProduct_comm, dot_cross_self, zero_smul, zero_sub]
    have hcoeff : -(v ⬝ᵥ (u ⨯₃ w)) = det3 u v w := by
      rw [← det3_eq_dot_cross, det3_swap_left]; ring
    rw [← neg_smul, hcoeff]
  rw [det3_eq_dot_cross, hcross, dotProduct_smul, smul_eq_mul, dotProduct_comm,
    ← det3_eq_dot_cross, det3_cycle, det3_cycle, sq]

/-- Vector identity $(u \times v) \times (u \times w) = \det(u, v, w) \, u$. -/
theorem cross_cross_eq_det3_smul (u v w : Fin 3 → ℝ) :
    (u ⨯₃ v) ⨯₃ (u ⨯₃ w) = det3 u v w • u := by
  rw [cross_cross_eq_smul_sub_smul', dot_self_cross, zero_smul, sub_zero, dotProduct_comm,
    ← det3_eq_dot_cross, det3_cycle, det3_cycle]

/-- Four-vector Plücker / Cramer identity in $\mathbb{R}^3$. -/
theorem det3_plucker4 (u v w z : Fin 3 → ℝ) :
    det3 u v w • z - det3 u v z • w + det3 u w z • v - det3 v w z • u = 0 := by
  have hexp : ∀ a b c : Fin 3 → ℝ, det3 a b c =
      a 0 * (b 1 * c 2 - b 2 * c 1) + a 1 * (b 2 * c 0 - b 0 * c 2) +
        a 2 * (b 0 * c 1 - b 1 * c 0) := fun a b c ↦ by
    rw [det3_eq_dot_cross, dotProduct, Fin.sum_univ_three, cross_apply]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  funext i
  match i with
  | 0 | 1 | 2 =>
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, hexp]
    ring

/-- Contragredient (dual) $\mathrm{SL}_3(\mathbb{R})$ element
$g \mapsto (g^{-1})^{\mathsf{T}}$. -/
def dualSL3Act (g : SL(3, ℝ)) : SL(3, ℝ) := (g⁻¹).transpose

/-- Definitional unfolding of `dualSL3Act`. -/
theorem dualSL3Act_def (g : SL(3, ℝ)) : dualSL3Act g = (g⁻¹).transpose := by rfl

/-- `dualSL3Act` preserves the identity element. -/
theorem dualSL3Act_one : dualSL3Act 1 = 1 := by
  apply Matrix.SpecialLinearGroup.coeMonoidHom_injective
  simp only [Matrix.SpecialLinearGroup.coeMonoidHom_apply]
  rw [dualSL3Act_def, inv_one, Matrix.SpecialLinearGroup.coe_transpose,
    Matrix.SpecialLinearGroup.coe_one, transpose_one]

/-- `dualSL3Act` is a group homomorphism on $\mathrm{SL}_3(\mathbb{R})$. -/
theorem dualSL3Act_mul (g h : SL(3, ℝ)) :
    dualSL3Act (g * h) = dualSL3Act g * dualSL3Act h := by
  apply Matrix.SpecialLinearGroup.coeMonoidHom_injective
  simp only [Matrix.SpecialLinearGroup.coeMonoidHom_apply]
  simp only [dualSL3Act_def, _root_.mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_transpose, transpose_mul]

/-- `dualSL3Act` is an involution on $\mathrm{SL}_3(\mathbb{R})$. -/
theorem dualSL3Act_dualSL3Act (g : SL(3, ℝ)) : dualSL3Act (dualSL3Act g) = g := by
  have hmul : (g⁻¹).transpose * g.transpose = 1 := by
    apply Matrix.SpecialLinearGroup.coeMonoidHom_injective
    simp only [Matrix.SpecialLinearGroup.coeMonoidHom_apply]
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_transpose,
      Matrix.SpecialLinearGroup.coe_transpose, ← transpose_mul,
      ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one,
      transpose_one]
  have hinv : ((g⁻¹).transpose)⁻¹ = g.transpose := (eq_inv_of_mul_eq_one_right hmul).symm
  apply Matrix.SpecialLinearGroup.coeMonoidHom_injective
  simp only [Matrix.SpecialLinearGroup.coeMonoidHom_apply]
  rw [dualSL3Act_def, dualSL3Act_def, hinv, Matrix.SpecialLinearGroup.coe_transpose,
    Matrix.SpecialLinearGroup.coe_transpose, transpose_transpose]

/-- Invariance of the Euclidean pairing under $(g, (g^{-1})^{\mathsf{T}})$ in
$\mathrm{SL}_3(\mathbb{R})$. -/
theorem dotProduct_sl3_dual (g : SL(3, ℝ)) (u v : Fin 3 → ℝ) :
    (g • u) ⬝ᵥ (dualSL3Act g • v) = u ⬝ᵥ v := by
  rw [Matrix.SpecialLinearGroup.smul_def, Matrix.SpecialLinearGroup.smul_def,
    Matrix.smul_eq_mulVec, Matrix.smul_eq_mulVec, dualSL3Act_def,
    Matrix.SpecialLinearGroup.coe_transpose, dotProduct_mulVec, vecMul_transpose,
    mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, one_mulVec]

/-- Invariance of `det3` under the diagonal action of $\mathrm{SL}_3(\mathbb{R})$. -/
theorem det3_sl3_smul (g : SL(3, ℝ)) (u v w : Fin 3 → ℝ) :
    det3 (g • u) (g • v) (g • w) = det3 u v w := by
  have hmat : Matrix.of ![g • u, g • v, g • w] =
      Matrix.of ![u, v, w] * (g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by
    ext i j
    fin_cases i <;>
      simp [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec, Matrix.mul_apply, mulVec,
        dotProduct, mul_comm]
  rw [det3_def]
  change (Matrix.of ![g • u, g • v, g • w]).det = (Matrix.of ![u, v, w]).det
  rw [hmat, Matrix.det_mul, Matrix.det_transpose, Matrix.SpecialLinearGroup.det_coe, mul_one]

/-- Equivariance of the 3D cross product under $\mathrm{SL}_3(\mathbb{R})$:
$(g u) \times (g v) = (g^{-1})^{\mathsf{T}} (u \times v)$. -/
theorem crossProduct_sl3 (g : SL(3, ℝ)) (u v : Fin 3 → ℝ) :
    (g • u) ⨯₃ (g • v) = dualSL3Act g • (u ⨯₃ v) := by
  have hdot : ∀ w : Fin 3 → ℝ,
      w ⬝ᵥ ((g • u) ⨯₃ (g • v)) = w ⬝ᵥ (dualSL3Act g • (u ⨯₃ v)) := by
    intro w
    let w' : Fin 3 → ℝ := g⁻¹ • w
    have hw : w = g • w' := by simp [w']
    rw [hw, ← det3_eq_dot_cross, det3_sl3_smul, det3_eq_dot_cross, dotProduct_sl3_dual]
  ext i
  have hi := hdot (Pi.single i 1)
  simpa [dotProduct, Pi.single_apply] using hi

private lemma contDiff_crossProduct {u v : ℝ → Fin 3 → ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (fun t ↦ u t ⨯₃ v t) := by
  have hu' := contDiff_pi.mp hu
  have hv' := contDiff_pi.mp hv
  rw [contDiff_pi]
  intro i
  match i with
  | 0 => simp only [cross_apply]; exact ((hu' 1).mul (hv' 2)).sub ((hu' 2).mul (hv' 1))
  | 1 => simp only [cross_apply]; exact ((hu' 2).mul (hv' 0)).sub ((hu' 0).mul (hv' 2))
  | 2 => simp only [cross_apply]; exact ((hu' 0).mul (hv' 1)).sub ((hu' 1).mul (hv' 0))

private lemma hasDerivAt_dotProduct {u v : ℝ → Fin 3 → ℝ} {u' v' : Fin 3 → ℝ} {x : ℝ}
    (hu : HasDerivAt u u' x) (hv : HasDerivAt v v' x) :
    HasDerivAt (fun t ↦ u t ⬝ᵥ v t) (u' ⬝ᵥ v x + u x ⬝ᵥ v') x := by
  have hui := hasDerivAt_pi.mp hu
  have hvi := hasDerivAt_pi.mp hv
  simpa [dotProduct, Finset.sum_add_distrib] using
    HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ (hui i).fun_mul (hvi i)

private lemma hasDerivAt_crossProduct {u v : ℝ → Fin 3 → ℝ} {u' v' : Fin 3 → ℝ} {x : ℝ}
    (hu : HasDerivAt u u' x) (hv : HasDerivAt v v' x) :
    HasDerivAt (fun t ↦ u t ⨯₃ v t) (u' ⨯₃ v x + u x ⨯₃ v') x := by
  rw [hasDerivAt_pi]
  intro i
  have hui := hasDerivAt_pi.mp hu
  have hvi := hasDerivAt_pi.mp hv
  match i with
  | 0 =>
    rw [show (fun t ↦ (u t ⨯₃ v t) 0) = fun t ↦ u t 1 * v t 2 - u t 2 * v t 1 from
      funext fun t ↦ by simp [cross_apply]]
    rw [show (u' ⨯₃ v x + u x ⨯₃ v') 0 =
        (u' 1 * v x 2 + u x 1 * v' 2) - (u' 2 * v x 1 + u x 2 * v' 1) by
      simp [cross_apply]; ring]
    exact ((hui 1).fun_mul (hvi 2)).fun_sub ((hui 2).fun_mul (hvi 1))
  | 1 =>
    rw [show (fun t ↦ (u t ⨯₃ v t) 1) = fun t ↦ u t 2 * v t 0 - u t 0 * v t 2 from
      funext fun t ↦ by simp [cross_apply]]
    rw [show (u' ⨯₃ v x + u x ⨯₃ v') 1 =
        (u' 2 * v x 0 + u x 2 * v' 0) - (u' 0 * v x 2 + u x 0 * v' 2) by
      simp [cross_apply]; ring]
    exact ((hui 2).fun_mul (hvi 0)).fun_sub ((hui 0).fun_mul (hvi 2))
  | 2 =>
    rw [show (fun t ↦ (u t ⨯₃ v t) 2) = fun t ↦ u t 0 * v t 1 - u t 1 * v t 0 from
      funext fun t ↦ by simp [cross_apply]]
    rw [show (u' ⨯₃ v x + u x ⨯₃ v') 2 =
        (u' 0 * v x 1 + u x 0 * v' 1) - (u' 1 * v x 0 + u x 1 * v' 0) by
      simp [cross_apply]; ring]
    exact ((hui 0).fun_mul (hvi 1)).fun_sub ((hui 1).fun_mul (hvi 0))

private lemma hasDerivAt_det3 {u v w : ℝ → Fin 3 → ℝ} {u' v' w' : Fin 3 → ℝ} {x : ℝ}
    (hu : HasDerivAt u u' x) (hv : HasDerivAt v v' x) (hw : HasDerivAt w w' x) :
    HasDerivAt (fun t ↦ det3 (u t) (v t) (w t))
      (det3 u' (v x) (w x) + det3 (u x) v' (w x) + det3 (u x) (v x) w') x := by
  have heq : (fun t ↦ det3 (u t) (v t) (w t)) = fun t ↦ u t ⬝ᵥ (v t ⨯₃ w t) :=
    funext fun t ↦ det3_eq_dot_cross _ _ _
  rw [heq]
  convert hasDerivAt_dotProduct hu (hasDerivAt_crossProduct hv hw) using 1
  simp only [det3_eq_dot_cross, dotProduct_add]; ring

private lemma contDiff_mulVec_const (A : Matrix (Fin 3) (Fin 3) ℝ) {v : ℝ → Fin 3 → ℝ}
    (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (fun t ↦ A *ᵥ v t) := by
  rw [contDiff_pi]
  intro i
  have hc : (fun t ↦ (A *ᵥ v t) i) = fun t ↦ ∑ j : Fin 3, A i j * v t j := by
    funext t; simp [mulVec, dotProduct]
  rw [hc]
  exact ContDiff.sum fun j _ ↦ contDiff_const.mul ((contDiff_pi.mp hv) j)

private lemma deriv_mulVec_const (A : Matrix (Fin 3) (Fin 3) ℝ) {v : ℝ → Fin 3 → ℝ} {x : ℝ}
    (hv : DifferentiableAt ℝ v x) : deriv (fun t ↦ A *ᵥ v t) x = A *ᵥ deriv v x := by
  have hvi := hasDerivAt_pi.mp hv.hasDerivAt
  have hder : HasDerivAt (fun t ↦ A *ᵥ v t) (A *ᵥ deriv v x) x := by
    rw [hasDerivAt_pi]
    intro i
    have hc : (fun t ↦ (A *ᵥ v t) i) = fun t ↦ ∑ j : Fin 3, A i j * v t j := by
      funext t; simp [mulVec, dotProduct]
    rw [hc]
    simpa [mulVec, dotProduct] using
      HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ (hvi j).const_mul (A i j)
  exact hder.deriv

private lemma iterate_deriv_mulVec_const (A : Matrix (Fin 3) (Fin 3) ℝ) {v : ℝ → Fin 3 → ℝ}
    (hv : ContDiff ℝ ∞ v) (k : ℕ) (x : ℝ) :
    deriv^[k] (fun t ↦ A *ᵥ v t) x = A *ᵥ deriv^[k] v x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', funext ih, Function.iterate_succ_apply']
    exact deriv_mulVec_const A ((hv.iterate_deriv k).differentiable (by simp) x)

private lemma contDiff_sl3_smul (g : SL(3, ℝ)) {Γ : ℝ → Fin 3 → ℝ} (hΓ : ContDiff ℝ ∞ Γ) :
    ContDiff ℝ ∞ (fun t ↦ g • Γ t) := by
  have heq : (fun t ↦ g • Γ t) = fun t ↦ (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Γ t :=
    funext fun t ↦ by rw [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec]
  rw [heq]
  exact contDiff_mulVec_const _ hΓ

private lemma iterate_deriv_sl3_smul (g : SL(3, ℝ)) {Γ : ℝ → Fin 3 → ℝ} (hΓ : ContDiff ℝ ∞ Γ)
    (k : ℕ) (x : ℝ) :
    deriv^[k] (fun t ↦ g • Γ t) x = g • deriv^[k] Γ x := by
  have heq : (fun t ↦ g • Γ t) = fun t ↦ (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Γ t :=
    funext fun t ↦ by rw [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec]
  rw [heq, iterate_deriv_mulVec_const _ hΓ k x, Matrix.SpecialLinearGroup.smul_def,
    Matrix.smul_eq_mulVec]

/-- A unimodular lift of a locally convex projective curve to $\mathbb{R}^3$: a smooth curve
$\Gamma : \mathbb{R} \to \mathbb{R}^3$ satisfying $\det(\Gamma(x), \Gamma'(x), \Gamma''(x)) = 1$
for all $x$. -/
def IsUnimodularLift3 (Γ : ℝ → Fin 3 → ℝ) : Prop :=
  ContDiff ℝ ∞ Γ ∧ ∀ x : ℝ, det3 (Γ x) (deriv Γ x) (deriv (deriv Γ) x) = 1

/-- Unfolding equivalence for `IsUnimodularLift3`. -/
theorem isUnimodularLift3_iff (Γ : ℝ → Fin 3 → ℝ) :
    IsUnimodularLift3 Γ ↔
      ContDiff ℝ ∞ Γ ∧ ∀ x : ℝ, det3 (Γ x) (deriv Γ x) (deriv (deriv Γ) x) = 1 := Iff.rfl

/-- Smoothness projection of `IsUnimodularLift3`. -/
theorem IsUnimodularLift3.contDiff {Γ : ℝ → Fin 3 → ℝ} (hΓ : IsUnimodularLift3 Γ) :
    ContDiff ℝ ∞ Γ := hΓ.1

/-- Unit Wronskian determinant projection of `IsUnimodularLift3`. -/
theorem IsUnimodularLift3.det3_eq_one {Γ : ℝ → Fin 3 → ℝ} (hΓ : IsUnimodularLift3 Γ) (x : ℝ) :
    det3 (Γ x) (deriv Γ x) (deriv (deriv Γ) x) = 1 := hΓ.2 x

/-- Every unimodular lift in $\mathbb{R}^3$ is nowhere vanishing. -/
theorem IsUnimodularLift3.ne_zero {Γ : ℝ → Fin 3 → ℝ} (hΓ : IsUnimodularLift3 Γ) (x : ℝ) :
    Γ x ≠ 0 := by
  intro h0
  have h1 := hΓ.det3_eq_one x
  rw [h0, det3_eq_dot_cross, zero_dotProduct] at h1
  linarith

/-- The first derivative of a unimodular lift in $\mathbb{R}^3$ is nowhere vanishing. -/
theorem IsUnimodularLift3.deriv_ne_zero {Γ : ℝ → Fin 3 → ℝ} (hΓ : IsUnimodularLift3 Γ) (x : ℝ) :
    deriv Γ x ≠ 0 := by
  intro h0
  have h1 := hΓ.det3_eq_one x
  rw [h0, det3_eq_dot_cross, LinearMap.map_zero, LinearMap.zero_apply, dotProduct_zero] at h1
  linarith

/-- The second derivative of a unimodular lift in $\mathbb{R}^3$ is nowhere vanishing. -/
theorem IsUnimodularLift3.deriv_deriv_ne_zero {Γ : ℝ → Fin 3 → ℝ}
    (hΓ : IsUnimodularLift3 Γ) (x : ℝ) : deriv (deriv Γ) x ≠ 0 := by
  intro h0
  have h1 := hΓ.det3_eq_one x
  rw [h0, det3_eq_dot_cross, map_zero, dotProduct_zero] at h1
  linarith

/-- The action of $\mathrm{SL}_3(\mathbb{R})$ preserves `IsUnimodularLift3`. -/
theorem IsUnimodularLift3.sl3_smul (g : SL(3, ℝ)) {Γ : ℝ → Fin 3 → ℝ}
    (hΓ : IsUnimodularLift3 Γ) : IsUnimodularLift3 (fun x ↦ g • Γ x) := by
  refine ⟨contDiff_sl3_smul g hΓ.contDiff, fun x ↦ ?_⟩
  have h1 := iterate_deriv_sl3_smul g hΓ.contDiff 1 x
  have h2 := iterate_deriv_sl3_smul g hΓ.contDiff 2 x
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at h1 h2
  rw [h1, h2, det3_sl3_smul]
  exact hΓ.det3_eq_one x

/-- Differentiating $\det(\Gamma, \Gamma', \Gamma'') = 1$ yields
$\det(\Gamma, \Gamma', \Gamma''') = 0$. -/
theorem IsUnimodularLift3.det3_deriv_three_eq_zero {Γ : ℝ → Fin 3 → ℝ}
    (hΓ : IsUnimodularLift3 Γ) (x : ℝ) :
    det3 (Γ x) (deriv Γ x) (deriv (deriv (deriv Γ)) x) = 0 := by
  have d0 : HasDerivAt Γ (deriv Γ x) x := (hΓ.contDiff.differentiable (by simp) x).hasDerivAt
  have d1 : HasDerivAt (deriv Γ) (deriv (deriv Γ) x) x :=
    ((hΓ.contDiff.iterate_deriv 1).differentiable (by simp) x).hasDerivAt
  have d2 : HasDerivAt (deriv (deriv Γ)) (deriv (deriv (deriv Γ)) x) x :=
    ((hΓ.contDiff.iterate_deriv 2).differentiable (by simp) x).hasDerivAt
  have hdet := hasDerivAt_det3 d0 d1 d2
  have hconst : (fun t ↦ det3 (Γ t) (deriv Γ t) (deriv (deriv Γ) t)) = fun _ ↦ (1 : ℝ) :=
    funext hΓ.det3_eq_one
  rw [hconst] at hdet
  have hzero := (hasDerivAt_const x (1 : ℝ)).unique hdet
  rw [det3_self_left, det3_self_right, zero_add, zero_add] at hzero
  exact hzero.symm

/-- A smooth locally convex curve lift in $\mathbb{R}^3$:
$\sigma : \mathbb{R} \to \mathbb{R}^3$ is $C^\infty$ and has nonvanishing Wronskian determinant
$\det(\sigma, \sigma', \sigma'') \ne 0$. -/
def IsLocallyConvexLift3 (σ : ℝ → Fin 3 → ℝ) : Prop :=
  ContDiff ℝ ∞ σ ∧ ∀ x : ℝ, det3 (σ x) (deriv σ x) (deriv (deriv σ) x) ≠ 0

/-- Unfolding equivalence for `IsLocallyConvexLift3`. -/
theorem isLocallyConvexLift3_iff (σ : ℝ → Fin 3 → ℝ) :
    IsLocallyConvexLift3 σ ↔
      ContDiff ℝ ∞ σ ∧ ∀ x : ℝ, det3 (σ x) (deriv σ x) (deriv (deriv σ) x) ≠ 0 := Iff.rfl

/-- Every unimodular lift is a locally convex lift. -/
theorem IsUnimodularLift3.isLocallyConvexLift3 {Γ : ℝ → Fin 3 → ℝ}
    (hΓ : IsUnimodularLift3 Γ) : IsLocallyConvexLift3 Γ :=
  ⟨hΓ.contDiff, fun x ↦ by rw [hΓ.det3_eq_one x]; exact one_ne_zero⟩

/-- Every locally convex lift is nowhere vanishing. -/
theorem IsLocallyConvexLift3.ne_zero {σ : ℝ → Fin 3 → ℝ} (hσ : IsLocallyConvexLift3 σ) (x : ℝ) :
    σ x ≠ 0 := by
  intro h0
  apply hσ.2 x
  rw [h0, det3_eq_dot_cross, zero_dotProduct]

/-- Normalization of a smooth locally convex curve lift $\sigma$ to a unimodular lift via the
signed cube root of $\det(\sigma, \sigma', \sigma'')^{-1}$. -/
def unimodularNormalize3 (σ : ℝ → Fin 3 → ℝ) (x : ℝ) : Fin 3 → ℝ :=
  Real.signedCbrt (det3 (σ x) (deriv σ x) (deriv (deriv σ) x))⁻¹ • σ x

/-- Definitional unfolding of `unimodularNormalize3`. -/
theorem unimodularNormalize3_def (σ : ℝ → Fin 3 → ℝ) (x : ℝ) :
    unimodularNormalize3 σ x =
      Real.signedCbrt (det3 (σ x) (deriv σ x) (deriv (deriv σ) x))⁻¹ • σ x := by rfl

/-- Evaluation of `unimodularNormalize3`. -/
@[simp, grind =]
theorem unimodularNormalize3_apply (σ : ℝ → Fin 3 → ℝ) (x : ℝ) :
    unimodularNormalize3 σ x =
      Real.signedCbrt (det3 (σ x) (deriv σ x) (deriv (deriv σ) x))⁻¹ • σ x := by rfl

private lemma contDiffAt_signedCbrt {x : ℝ} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ Real.signedCbrt x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hev : Real.signedCbrt =ᶠ[𝓝 x] fun t : ℝ ↦ -((-t) ^ ((1 : ℝ) / 3)) := by
      filter_upwards [Iio_mem_nhds hlt] with t ht
      exact Real.signedCbrt_of_neg ht
    have hpow : ContDiffAt ℝ ∞ (fun t : ℝ ↦ -((-t) ^ ((1 : ℝ) / 3))) x :=
      ((Real.contDiffAt_rpow_const_of_ne (x := -x) (p := (1 : ℝ) / 3)
        (neg_ne_zero.mpr hx)).comp x contDiffAt_id.neg).neg
    exact hpow.congr_of_eventuallyEq hev
  · have hev : Real.signedCbrt =ᶠ[𝓝 x] fun t : ℝ ↦ t ^ ((1 : ℝ) / 3) := by
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      exact Real.signedCbrt_of_nonneg ht.le
    exact (Real.contDiffAt_rpow_const_of_ne (x := x) (p := (1 : ℝ) / 3)
      hx).congr_of_eventuallyEq hev

private lemma det3_smul_fun {φ : ℝ → ℝ} {σ : ℝ → Fin 3 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hσ : ContDiff ℝ ∞ σ) (x : ℝ) :
    det3 (φ x • σ x) (deriv (fun t ↦ φ t • σ t) x) (deriv (deriv (fun t ↦ φ t • σ t)) x) =
      φ x ^ 3 * det3 (σ x) (deriv σ x) (deriv (deriv σ) x) := by
  have dφ : ∀ t, HasDerivAt φ (deriv φ t) t :=
    fun t ↦ (hφ.differentiable (by simp) t).hasDerivAt
  have dσ : ∀ t, HasDerivAt σ (deriv σ t) t :=
    fun t ↦ (hσ.differentiable (by simp) t).hasDerivAt
  have dφ' := ((hφ.iterate_deriv 1).differentiable (by simp) x).hasDerivAt
  have dσ' := ((hσ.iterate_deriv 1).differentiable (by simp) x).hasDerivAt
  have h1 : (fun t ↦ deriv (fun s ↦ φ s • σ s) t) = fun t ↦ deriv φ t • σ t + φ t • deriv σ t :=
    funext fun t ↦ by simpa [add_comm] using ((dφ t).fun_smul (dσ t)).deriv
  have h2 : deriv (fun t ↦ deriv (fun s ↦ φ s • σ s) t) x =
      (deriv (deriv φ) x • σ x + deriv φ x • deriv σ x) +
        (deriv φ x • deriv σ x + φ x • deriv (deriv σ) x) := by
    rw [h1]
    have hd := ((dφ'.fun_smul (dσ x)).fun_add ((dφ x).fun_smul dσ')).deriv
    simpa [add_comm, add_left_comm, add_assoc] using hd
  change det3 (φ x • σ x) (deriv (fun s ↦ φ s • σ s) x)
      (deriv (fun t ↦ deriv (fun s ↦ φ s • σ s) t) x) = _
  rw [h2, congrFun h1 x]
  simp only [det3_add_mid, det3_add_right, det3_smul_left, det3_smul_mid, det3_smul_right,
    det3_self_left, det3_self_right, det3_self_outer, mul_zero, add_zero, zero_add]
  ring

private lemma contDiff_det3_triple {u v w : ℝ → Fin 3 → ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (fun x ↦ det3 (u x) (v x) (w x)) := by
  have heq : (fun x ↦ det3 (u x) (v x) (w x)) = fun x ↦ u x ⬝ᵥ (v x ⨯₃ w x) :=
    funext fun x ↦ det3_eq_dot_cross _ _ _
  rw [heq]
  have hcross := contDiff_crossProduct hv hw
  exact ContDiff.sum fun i _ ↦ ((contDiff_pi.mp hu) i).mul ((contDiff_pi.mp hcross) i)

/-- Normalization of any smooth locally convex curve produces a unimodular lift. -/
theorem isUnimodularLift3_unimodularNormalize3 {σ : ℝ → Fin 3 → ℝ}
    (hσ : IsLocallyConvexLift3 σ) : IsUnimodularLift3 (unimodularNormalize3 σ) := by
  let d : ℝ → ℝ := fun x ↦ det3 (σ x) (deriv σ x) (deriv (deriv σ) x)
  have hd_smooth : ContDiff ℝ ∞ d :=
    contDiff_det3_triple hσ.1 (hσ.1.iterate_deriv 1) (hσ.1.iterate_deriv 2)
  let φ : ℝ → ℝ := fun x ↦ Real.signedCbrt (d x)⁻¹
  have hφ_smooth : ContDiff ℝ ∞ φ := contDiff_iff_contDiffAt.mpr fun x ↦ by
    change ContDiffAt ℝ ∞ (Real.signedCbrt ∘ fun t ↦ (d t)⁻¹) x
    exact (contDiffAt_signedCbrt (inv_ne_zero (hσ.2 x))).comp x
      ((hd_smooth.contDiffAt).inv (hσ.2 x))
  have hnorm_eq : unimodularNormalize3 σ = fun x ↦ φ x • σ x :=
    funext fun x ↦ unimodularNormalize3_def σ x
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [hnorm_eq, contDiff_pi]
    intro i
    exact hφ_smooth.mul ((contDiff_pi.mp hσ.1) i)
  · rw [hnorm_eq, det3_smul_fun hφ_smooth hσ.1 x]
    change Real.signedCbrt (d x)⁻¹ ^ 3 * d x = 1
    rw [Real.signedCbrt_pow_three, inv_mul_cancel₀ (hσ.2 x)]

/-- `unimodularNormalize3 σ` projects to the same curve in $\mathbb{RP}^2$ as `σ`. -/
theorem proj_unimodularNormalize3 {σ : ℝ → Fin 3 → ℝ} (hσ : IsLocallyConvexLift3 σ) (x : ℝ) :
    Projectivization.mk ℝ (unimodularNormalize3 σ x)
        ((isUnimodularLift3_unimodularNormalize3 hσ).ne_zero x) =
      Projectivization.mk ℝ (σ x) (hσ.ne_zero x) := by
  rw [Projectivization.mk_eq_mk_iff']
  exact ⟨Real.signedCbrt (det3 (σ x) (deriv σ x) (deriv (deriv σ) x))⁻¹,
    (unimodularNormalize3_def σ x).symm⟩

/-- `unimodularNormalize3` commutes with the $\mathrm{SL}_3(\mathbb{R})$ action. -/
theorem unimodularNormalize3_sl3_smul (g : SL(3, ℝ)) {σ : ℝ → Fin 3 → ℝ}
    (hσ : ContDiff ℝ ∞ σ) (x : ℝ) :
    unimodularNormalize3 (fun t ↦ g • σ t) x = g • unimodularNormalize3 σ x := by
  have h1 := iterate_deriv_sl3_smul g hσ 1 x
  have h2 := iterate_deriv_sl3_smul g hσ 2 x
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at h1 h2
  rw [unimodularNormalize3_def, unimodularNormalize3_def, h1, h2, det3_sl3_smul]
  exact (smul_comm g _ (σ x)).symm

/-- Uniqueness of the unimodular lift of a projective curve: two unimodular lifts with the same
projection to $\mathbb{RP}^2$ coincide identically. -/
theorem unimodularLift3_unique {Γ₁ Γ₂ : ℝ → Fin 3 → ℝ}
    (hΓ₁ : IsUnimodularLift3 Γ₁) (hΓ₂ : IsUnimodularLift3 Γ₂)
    (hproj : ∀ x : ℝ, Projectivization.mk ℝ (Γ₁ x) (hΓ₁.ne_zero x) =
      Projectivization.mk ℝ (Γ₂ x) (hΓ₂.ne_zero x)) :
    Γ₁ = Γ₂ := by
  let c : ℝ → ℝ := fun x ↦ (Γ₁ x ⬝ᵥ Γ₂ x) / (Γ₂ x ⬝ᵥ Γ₂ x)
  have hden_ne : ∀ x : ℝ, Γ₂ x ⬝ᵥ Γ₂ x ≠ 0 := by
    intro x h0
    apply hΓ₂.ne_zero x
    ext i
    have hsq : ∑ j : Fin 3, Γ₂ x j ^ 2 = 0 := by simpa [dotProduct, sq] using h0
    exact sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hsq i (Finset.mem_univ i))
  have hc_mul : ∀ x : ℝ, Γ₁ x = c x • Γ₂ x := by
    intro x
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℝ (Γ₁ x) (Γ₂ x)
      (hΓ₁.ne_zero x) (hΓ₂.ne_zero x)).mp (hproj x)
    have hdot : Γ₁ x ⬝ᵥ Γ₂ x = a * (Γ₂ x ⬝ᵥ Γ₂ x) := by rw [← ha, smul_dotProduct, smul_eq_mul]
    have hac : a = c x := by dsimp [c]; rw [hdot, mul_div_cancel_right₀ _ (hden_ne x)]
    rw [← ha, hac]
  have hc_smooth : ContDiff ℝ ∞ c := by
    have h2 := contDiff_pi.mp hΓ₂.contDiff
    have h1 := contDiff_pi.mp hΓ₁.contDiff
    exact (ContDiff.sum fun i _ ↦ (h1 i).mul (h2 i)).div
      (ContDiff.sum fun i _ ↦ (h2 i).mul (h2 i)) hden_ne
  funext x
  have hc3 : c x ^ 3 = 1 := by
    have h1 := hΓ₁.det3_eq_one x
    have heq : Γ₁ = fun t ↦ c t • Γ₂ t := funext hc_mul
    rw [heq, det3_smul_fun hc_smooth hΓ₂.contDiff x, hΓ₂.det3_eq_one x, mul_one] at h1
    exact h1
  have hcx : c x = 1 := by
    have hfac : (c x - 1) * ((c x + 1 / 2) ^ 2 + 3 / 4) = 0 := by linarith
    have hpos : 0 < (c x + 1 / 2) ^ 2 + 3 / 4 := by nlinarith [sq_nonneg (c x + 1 / 2)]
    linarith [(mul_eq_zero.mp hfac).resolve_right hpos.ne']
  rw [hc_mul x, hcx, one_smul]

/-- Planar Wronskian determinant of the affine curve lift $x \mapsto (f(x), g(x), 1)$:
$\det(\sigma, \sigma', \sigma'') = f' g'' - g' f''$. -/
theorem det3_affineLift3 {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : ℝ) :
    det3 ![f x, g x, 1] (deriv (fun t ↦ ![f t, g t, 1]) x)
        (deriv (deriv (fun t ↦ ![f t, g t, 1])) x) =
      deriv f x * deriv (deriv g) x - deriv g x * deriv (deriv f) x := by
  have hd1 : (fun t ↦ deriv (fun s ↦ ![f s, g s, 1]) t) = fun t ↦ ![deriv f t, deriv g t, 0] := by
    funext t
    have hpi : HasDerivAt (fun s ↦ ![f s, g s, (1 : ℝ)]) ![deriv f t, deriv g t, 0] t := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · exact (hf.differentiable (by simp) t).hasDerivAt
      · exact (hg.differentiable (by simp) t).hasDerivAt
      · exact hasDerivAt_const t (1 : ℝ)
    exact hpi.deriv
  have hd2 : deriv (fun t ↦ deriv (fun s ↦ ![f s, g s, 1]) t) x =
      ![deriv (deriv f) x, deriv (deriv g) x, 0] := by
    rw [hd1]
    have hpi : HasDerivAt (fun s ↦ ![deriv f s, deriv g s, (0 : ℝ)])
        ![deriv (deriv f) x, deriv (deriv g) x, 0] x := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · exact ((hf.iterate_deriv 1).differentiable (by simp) x).hasDerivAt
      · exact ((hg.iterate_deriv 1).differentiable (by simp) x).hasDerivAt
      · exact hasDerivAt_const x (0 : ℝ)
    exact hpi.deriv
  change det3 ![f x, g x, 1] (deriv (fun s ↦ ![f s, g s, 1]) x)
      (deriv (fun t ↦ deriv (fun s ↦ ![f s, g s, 1]) t) x) = _
  rw [hd2, congrFun hd1 x, det3_eq_dot_cross, cross_apply, dotProduct, Fin.sum_univ_three]
  simp

/-- Explicit affine formula for the unimodular normalization of $x \mapsto (f(x), g(x), 1)$. -/
theorem unimodularNormalize3_affine {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x : ℝ) :
    unimodularNormalize3 (fun t ↦ ![f t, g t, 1]) x =
      (Real.signedCbrt (deriv f x * deriv (deriv g) x - deriv g x * deriv (deriv f) x))⁻¹ •
        ![f x, g x, 1] := by
  rw [unimodularNormalize3_def, det3_affineLift3 hf hg x, Real.signedCbrt_inv]

/-- An affine curve $(f, g)$ with smooth coordinates and nonvanishing planar Wronskian
$f' g'' - g' f'' \ne 0$ normalizes to a unimodular lift in $\mathbb{R}^3$. -/
theorem isUnimodularLift3_unimodularNormalize3_affine {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hW : ∀ x : ℝ, deriv f x * deriv (deriv g) x - deriv g x * deriv (deriv f) x ≠ 0) :
    IsUnimodularLift3 (unimodularNormalize3 (fun t ↦ ![f t, g t, 1])) := by
  refine isUnimodularLift3_unimodularNormalize3 ⟨?_, fun x ↦ ?_⟩
  · rw [contDiff_pi]; intro i; fin_cases i <;> [exact hf; exact hg; exact contDiff_const]
  · rw [det3_affineLift3 hf hg x]; exact hW x

/-! ### 2. Dual Curve Lift (`lm:dual` #1) -/

/-- Dual curve lift $\Gamma^*(x) = \Gamma(x) \times \Gamma'(x)$ in $(\mathbb{R}^3)^* \cong
\mathbb{R}^3$. -/
def dualLift3 (Γ : ℝ → Fin 3 → ℝ) (x : ℝ) : Fin 3 → ℝ := Γ x ⨯₃ deriv Γ x

/-- Definitional unfolding of `dualLift3`. -/
theorem dualLift3_def (Γ : ℝ → Fin 3 → ℝ) (x : ℝ) : dualLift3 Γ x = Γ x ⨯₃ deriv Γ x := by rfl

/-- Evaluation of `dualLift3`. -/
@[simp, grind =]
theorem dualLift3_apply (Γ : ℝ → Fin 3 → ℝ) (x : ℝ) :
    dualLift3 Γ x = Γ x ⨯₃ deriv Γ x := by rfl

/-- Smoothness preservation for `dualLift3`. -/
theorem contDiff_dualLift3 {Γ : ℝ → Fin 3 → ℝ} (hΓ : ContDiff ℝ ∞ Γ) :
    ContDiff ℝ ∞ (dualLift3 Γ) := by
  have heq : dualLift3 Γ = fun x ↦ Γ x ⨯₃ deriv Γ x := funext (dualLift3_def Γ)
  rw [heq]
  exact contDiff_crossProduct hΓ (hΓ.iterate_deriv 1)

/-- Orthogonality of $\Gamma^*(x)$ to $\Gamma(x)$. -/
theorem dualLift3_dot_self (Γ : ℝ → Fin 3 → ℝ) (x : ℝ) :
    dualLift3 Γ x ⬝ᵥ Γ x = 0 := by
  rw [dualLift3_def, dotProduct_comm, dot_self_cross]

/-- Orthogonality of $\Gamma^*(x)$ to $\Gamma'(x)$. -/
theorem dualLift3_dot_deriv (Γ : ℝ → Fin 3 → ℝ) (x : ℝ) :
    dualLift3 Γ x ⬝ᵥ deriv Γ x = 0 := by
  rw [dualLift3_def, dotProduct_comm, dot_cross_self]

/-- Normalization pairing $\Gamma^*(x) \cdot \Gamma''(x) = 1$ for a unimodular lift. -/
theorem IsUnimodularLift3.dualLift3_dot_deriv_deriv {Γ : ℝ → Fin 3 → ℝ}
    (hΓ : IsUnimodularLift3 Γ) (x : ℝ) :
    dualLift3 Γ x ⬝ᵥ deriv (deriv Γ) x = 1 := by
  rw [dualLift3_def, dotProduct_comm, ← det3_eq_dot_cross, det3_cycle]
  exact hΓ.det3_eq_one x

/-- Tangent-line characterization: $\Gamma^*(x) \cdot v = 0$ if and only if $v$ lies in
$\mathrm{Span}(\Gamma(x), \Gamma'(x))$. -/
theorem IsUnimodularLift3.dualLift3_dot_eq_zero_iff_mem_span {Γ : ℝ → Fin 3 → ℝ}
    (hΓ : IsUnimodularLift3 Γ) (x : ℝ) (v : Fin 3 → ℝ) :
    dualLift3 Γ x ⬝ᵥ v = 0 ↔ v ∈ Submodule.span ℝ {Γ x, deriv Γ x} := by
  rw [Submodule.mem_span_pair]
  constructor
  · intro hv
    let U : Matrix (Fin 3) (Fin 3) ℝ := (Matrix.of ![Γ x, deriv Γ x, deriv (deriv Γ) x])ᵀ
    have hUdet : U.det = 1 := by rw [Matrix.det_transpose]; exact hΓ.det3_eq_one x
    have hUv : U *ᵥ (U⁻¹ *ᵥ v) = v := by
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv U (by rw [hUdet]; exact isUnit_one), one_mulVec]
    let c := U⁻¹ *ᵥ v
    have hdecomp : c 0 • Γ x + c 1 • deriv Γ x + c 2 • deriv (deriv Γ) x = v := by
      have hvec : c 0 • Γ x + c 1 • deriv Γ x + c 2 • deriv (deriv Γ) x = U *ᵥ c := by
        ext i; fin_cases i <;> simp [U, mulVec, dotProduct, Fin.sum_univ_three] <;> ring
      rw [hvec]; exact hUv
    have hc2 : c 2 = 0 := by
      have hd := congrArg (fun w ↦ dualLift3 Γ x ⬝ᵥ w) hdecomp
      rw [hv, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul,
        dualLift3_dot_self, dualLift3_dot_deriv, hΓ.dualLift3_dot_deriv_deriv] at hd
      simpa using hd
    refine ⟨c 0, c 1, ?_⟩
    rw [← hdecomp, hc2, zero_smul, add_zero]
  · rintro ⟨a, b, rfl⟩
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, dualLift3_dot_self, dualLift3_dot_deriv]
    simp

/-- First derivative of the dual curve lift:
$(\Gamma \times \Gamma')' = \Gamma \times \Gamma''$. -/
theorem deriv_dualLift3 {Γ : ℝ → Fin 3 → ℝ} (hΓ : ContDiff ℝ ∞ Γ) (x : ℝ) :
    deriv (dualLift3 Γ) x = Γ x ⨯₃ deriv (deriv Γ) x := by
  have heq : dualLift3 Γ = fun t ↦ Γ t ⨯₃ deriv Γ t := funext (dualLift3_def Γ)
  have d0 := (hΓ.differentiable (by simp) x).hasDerivAt
  have d1 := ((hΓ.iterate_deriv 1).differentiable (by simp) x).hasDerivAt
  rw [heq]
  have hd := hasDerivAt_crossProduct d0 d1
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at hd
  rw [cross_self, zero_add] at hd
  exact hd.deriv

/-- Second derivative of the dual curve lift:
$(\Gamma \times \Gamma')'' = \Gamma' \times \Gamma'' + \Gamma \times \Gamma'''$. -/
theorem deriv_deriv_dualLift3 {Γ : ℝ → Fin 3 → ℝ} (hΓ : ContDiff ℝ ∞ Γ) (x : ℝ) :
    deriv (deriv (dualLift3 Γ)) x =
      deriv Γ x ⨯₃ deriv (deriv Γ) x + Γ x ⨯₃ deriv (deriv (deriv Γ)) x := by
  have heq : deriv (dualLift3 Γ) = fun t ↦ Γ t ⨯₃ deriv (deriv Γ) t :=
    funext (deriv_dualLift3 hΓ)
  have d0 := (hΓ.differentiable (by simp) x).hasDerivAt
  have d2 := ((hΓ.iterate_deriv 2).differentiable (by simp) x).hasDerivAt
  rw [heq]
  exact (hasDerivAt_crossProduct d0 d2).deriv

/-- Projective duality is an involution on unimodular lifts: $(\Gamma^*)^* = \Gamma$. -/
theorem IsUnimodularLift3.dualLift3_dualLift3 {Γ : ℝ → Fin 3 → ℝ} (hΓ : IsUnimodularLift3 Γ) :
    dualLift3 (dualLift3 Γ) = Γ := by
  funext x
  rw [dualLift3_def, dualLift3_def, deriv_dualLift3 hΓ.contDiff x, cross_cross_eq_det3_smul,
    hΓ.det3_eq_one x, one_smul]

/-- The dual lift $\Gamma^* = \Gamma \times \Gamma'$ of a unimodular lift is again a unimodular
lift. -/
theorem IsUnimodularLift3.dualLift3 {Γ : ℝ → Fin 3 → ℝ} (hΓ : IsUnimodularLift3 Γ) :
    IsUnimodularLift3 (Papers.arxiv_2603_19872.dualLift3 Γ) := by
  refine ⟨contDiff_dualLift3 hΓ.contDiff, fun x ↦ ?_⟩
  rw [dualLift3_def, deriv_dualLift3 hΓ.contDiff x, deriv_deriv_dualLift3 hΓ.contDiff x,
    det3_add_right, det3_cross_eq, hΓ.det3_eq_one x, one_pow]
  have hvan : det3 (Γ x ⨯₃ deriv Γ x) (Γ x ⨯₃ deriv (deriv Γ) x)
      (Γ x ⨯₃ deriv (deriv (deriv Γ)) x) = 0 := by
    rw [det3_cycle, det3_cycle, det3_eq_dot_cross, cross_cross_eq_det3_smul, dotProduct_smul,
      dotProduct_comm, dot_self_cross, smul_zero]
  linarith

/-- Equivariance of `dualLift3` under $\mathrm{SL}_3(\mathbb{R})$:
$(g \cdot \Gamma)^* = (g^{-1})^{\mathsf{T}} \cdot \Gamma^*$. -/
theorem dualLift3_sl3_smul (g : SL(3, ℝ)) {Γ : ℝ → Fin 3 → ℝ} (hΓ : ContDiff ℝ ∞ Γ) (x : ℝ) :
    dualLift3 (fun t ↦ g • Γ t) x = dualSL3Act g • dualLift3 Γ x := by
  have h1 := iterate_deriv_sl3_smul g hΓ 1 x
  simp only [Function.iterate_one] at h1
  rw [dualLift3_def, dualLift3_def, h1, crossProduct_sl3]

/-! ### 3. Third-Order Linear ODE and Uniqueness -/

/-- First-order coefficient $q(x) = \det(\Gamma, \Gamma'', \Gamma''')$ of the third-order linear
ODE $\Gamma''' + q \Gamma' + r \Gamma = 0$. -/
def odeCoeffQ3 (Γ : ℝ → Fin 3 → ℝ) (x : ℝ) : ℝ :=
  det3 (Γ x) (deriv (deriv Γ) x) (deriv (deriv (deriv Γ)) x)

/-- Zeroth-order coefficient $r(x) = -\det(\Gamma', \Gamma'', \Gamma''')$ of the third-order
linear ODE $\Gamma''' + q \Gamma' + r \Gamma = 0$. -/
def odeCoeffR3 (Γ : ℝ → Fin 3 → ℝ) (x : ℝ) : ℝ :=
  -det3 (deriv Γ x) (deriv (deriv Γ) x) (deriv (deriv (deriv Γ)) x)

/-- Definitional unfolding of `odeCoeffQ3`. -/
theorem odeCoeffQ3_def (Γ : ℝ → Fin 3 → ℝ) (x : ℝ) :
    odeCoeffQ3 Γ x = det3 (Γ x) (deriv (deriv Γ) x) (deriv (deriv (deriv Γ)) x) := by rfl

/-- Definitional unfolding of `odeCoeffR3`. -/
theorem odeCoeffR3_def (Γ : ℝ → Fin 3 → ℝ) (x : ℝ) :
    odeCoeffR3 Γ x = -det3 (deriv Γ x) (deriv (deriv Γ) x) (deriv (deriv (deriv Γ)) x) := by rfl

/-- Smoothness of `odeCoeffQ3 Γ` for smooth `Γ`. -/
theorem contDiff_odeCoeffQ3 {Γ : ℝ → Fin 3 → ℝ} (hΓ : ContDiff ℝ ∞ Γ) :
    ContDiff ℝ ∞ (odeCoeffQ3 Γ) :=
  contDiff_det3_triple hΓ (hΓ.iterate_deriv 2) (hΓ.iterate_deriv 3)

/-- Smoothness of `odeCoeffR3 Γ` for smooth `Γ`. -/
theorem contDiff_odeCoeffR3 {Γ : ℝ → Fin 3 → ℝ} (hΓ : ContDiff ℝ ∞ Γ) :
    ContDiff ℝ ∞ (odeCoeffR3 Γ) :=
  (contDiff_det3_triple (hΓ.iterate_deriv 1) (hΓ.iterate_deriv 2) (hΓ.iterate_deriv 3)).neg

/-- $\mathrm{SL}_3(\mathbb{R})$ invariance of `odeCoeffQ3`. -/
theorem odeCoeffQ3_sl3_smul (g : SL(3, ℝ)) {Γ : ℝ → Fin 3 → ℝ} (hΓ : ContDiff ℝ ∞ Γ) (x : ℝ) :
    odeCoeffQ3 (fun t ↦ g • Γ t) x = odeCoeffQ3 Γ x := by
  have h2 := iterate_deriv_sl3_smul g hΓ 2 x
  have h3 := iterate_deriv_sl3_smul g hΓ 3 x
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at h2 h3
  rw [odeCoeffQ3_def, odeCoeffQ3_def, h2, h3, det3_sl3_smul]

/-- $\mathrm{SL}_3(\mathbb{R})$ invariance of `odeCoeffR3`. -/
theorem odeCoeffR3_sl3_smul (g : SL(3, ℝ)) {Γ : ℝ → Fin 3 → ℝ} (hΓ : ContDiff ℝ ∞ Γ) (x : ℝ) :
    odeCoeffR3 (fun t ↦ g • Γ t) x = odeCoeffR3 Γ x := by
  have h1 := iterate_deriv_sl3_smul g hΓ 1 x
  have h2 := iterate_deriv_sl3_smul g hΓ 2 x
  have h3 := iterate_deriv_sl3_smul g hΓ 3 x
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at h1 h2 h3
  rw [odeCoeffR3_def, odeCoeffR3_def, h1, h2, h3, det3_sl3_smul]

/-- Every unimodular lift satisfies the third-order linear differential equation
$\Gamma'''(x) + q(x)\,\Gamma'(x) + r(x)\,\Gamma(x) = 0$. -/
theorem IsUnimodularLift3.ode_eq_zero {Γ : ℝ → Fin 3 → ℝ} (hΓ : IsUnimodularLift3 Γ) (x : ℝ) :
    deriv (deriv (deriv Γ)) x + odeCoeffQ3 Γ x • deriv Γ x + odeCoeffR3 Γ x • Γ x = 0 := by
  have hp := det3_plucker4 (Γ x) (deriv Γ x) (deriv (deriv Γ) x) (deriv (deriv (deriv Γ)) x)
  rw [hΓ.det3_eq_one x, one_smul, hΓ.det3_deriv_three_eq_zero x, zero_smul, sub_zero] at hp
  rw [odeCoeffQ3_def, odeCoeffR3_def, neg_smul, ← sub_eq_add_neg]
  exact hp

private lemma ode3_unique_ge {u q r : ℝ → ℝ} (hu : ContDiff ℝ 3 u)
    (hq : Continuous q) (hr : Continuous r)
    (hode : ∀ x : ℝ, deriv (deriv (deriv u)) x + q x * deriv u x + r x * u x = 0)
    {x₀ b : ℝ} (h0 : u x₀ = 0) (h1 : deriv u x₀ = 0) (h2 : deriv (deriv u) x₀ = 0) :
    ∀ x ∈ Icc x₀ b, u x = 0 := by
  let V : ℝ → Fin 3 → ℝ := fun t ↦ ![u t, deriv u t, deriv (deriv u) t]
  let V' : ℝ → Fin 3 → ℝ := fun t ↦
    ![deriv u t, deriv (deriv u) t, -(q t * deriv u t + r t * u t)]
  have hu1 : ContDiff ℝ 2 (deriv u) := hu.deriv'
  have hu2 : ContDiff ℝ 1 (deriv (deriv u)) := hu1.deriv'
  have hV_deriv : ∀ t, HasDerivAt V (V' t) t := by
    intro t
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact (hu.differentiable (by norm_num) t).hasDerivAt
    · exact (hu1.differentiable (by norm_num) t).hasDerivAt
    · have hdt := (hu2.differentiable (by norm_num) t).hasDerivAt
      have heq : deriv (deriv (deriv u)) t = -(q t * deriv u t + r t * u t) := by
        linarith [hode t]
      rwa [heq] at hdt
  have hV_cont : ContinuousOn V (Icc x₀ b) := continuousOn_pi.mpr fun i ↦ by
    fin_cases i <;> [exact hu.continuous.continuousOn;
      exact hu1.continuous.continuousOn; exact hu2.continuous.continuousOn]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc x₀ b) (hq.abs.add hr.abs).continuousOn
  let K : ℝ := max 1 M
  have hbound : ∀ t ∈ Ico x₀ b, ‖V' t‖ ≤ K * ‖V t‖ := by
    intro t ht
    have hMt : |q t| + |r t| ≤ M := by
      have hnorm := hM t (Ico_subset_Icc_self ht)
      rwa [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))] at hnorm
    have hK1 : (1 : ℝ) ≤ K := le_max_left _ _
    have hKM : |q t| + |r t| ≤ K := le_trans hMt (le_max_right _ _)
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (le_trans zero_le_one hK1) (norm_nonneg _))]
    intro i
    have hi0 : |u t| ≤ ‖V t‖ := by simpa [V] using norm_le_pi_norm (V t) 0
    have hi1 : |deriv u t| ≤ ‖V t‖ := by simpa [V] using norm_le_pi_norm (V t) 1
    have hi2 : |deriv (deriv u) t| ≤ ‖V t‖ := by simpa [V] using norm_le_pi_norm (V t) 2
    fin_cases i
    · change ‖deriv u t‖ ≤ K * ‖V t‖; rw [Real.norm_eq_abs]
      exact le_trans hi1 (le_mul_of_one_le_left (norm_nonneg _) hK1)
    · change ‖deriv (deriv u) t‖ ≤ K * ‖V t‖; rw [Real.norm_eq_abs]
      exact le_trans hi2 (le_mul_of_one_le_left (norm_nonneg _) hK1)
    · change ‖-(q t * deriv u t + r t * u t)‖ ≤ K * ‖V t‖
      rw [Real.norm_eq_abs, abs_neg]
      calc |q t * deriv u t + r t * u t|
          ≤ |q t| * |deriv u t| + |r t| * |u t| := by
            simpa [abs_mul] using abs_add_le (q t * deriv u t) (r t * u t)
        _ ≤ |q t| * ‖V t‖ + |r t| * ‖V t‖ := by gcongr
        _ = (|q t| + |r t|) * ‖V t‖ := by ring
        _ ≤ K * ‖V t‖ := by gcongr
  have hV0 : V x₀ = 0 := by ext i; fin_cases i <;> simp [V, h0, h1, h2]
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    hV_cont (fun t _ ↦ (hV_deriv t).hasDerivWithinAt) hV0 hbound
  intro x hx
  simpa [V] using congrFun (hzero x hx) 0

/-- Uniqueness of solutions to a linear homogeneous third-order ODE $u''' + q u' + r u = 0$ with
continuous coefficients and vanishing initial jet $(u(x_0), u'(x_0), u''(x_0)) = (0, 0, 0)$. -/
theorem ode3_unique {u q r : ℝ → ℝ} (hu : ContDiff ℝ 3 u)
    (hq : Continuous q) (hr : Continuous r)
    (hode : ∀ x : ℝ, deriv (deriv (deriv u)) x + q x * deriv u x + r x * u x = 0)
    {x₀ : ℝ} (h0 : u x₀ = 0) (h1 : deriv u x₀ = 0) (h2 : deriv (deriv u) x₀ = 0)
    (x : ℝ) : u x = 0 := by
  rcases le_total x₀ x with hle | hge
  · exact ode3_unique_ge hu hq hr hode h0 h1 h2 x ⟨hle, le_rfl⟩
  · let w : ℝ → ℝ := fun t ↦ u (-t)
    have hw : ContDiff ℝ 3 w := hu.comp contDiff_neg
    have hu1 : ContDiff ℝ 2 (deriv u) := hu.deriv'
    have hu2 : ContDiff ℝ 1 (deriv (deriv u)) := hu1.deriv'
    have hw1 : deriv w = fun t ↦ -deriv u (-t) := funext fun t ↦ by
      exact ((hu.differentiable (by norm_num) (-t)).hasDerivAt.comp t
        (hasDerivAt_neg t)).deriv.trans (by ring)
    have hw2 : deriv (deriv w) = fun t ↦ deriv (deriv u) (-t) := funext fun t ↦ by
      rw [hw1]
      exact (((hu1.differentiable (by norm_num) (-t)).hasDerivAt.comp t
        (hasDerivAt_neg t)).neg).deriv.trans (by ring)
    have hw3 : ∀ t, deriv (deriv (deriv w)) t = -deriv (deriv (deriv u)) (-t) := fun t ↦ by
      rw [hw2]
      exact ((hu2.differentiable (by norm_num) (-t)).hasDerivAt.comp t
        (hasDerivAt_neg t)).deriv.trans (by ring)
    have hode_w : ∀ t, deriv (deriv (deriv w)) t + q (-t) * deriv w t + (-r (-t)) * w t = 0 :=
      fun t ↦ by rw [hw3 t, hw1]; dsimp only [w]; linarith [hode (-t)]
    have hw_res := ode3_unique_ge hw (hq.comp continuous_neg) (hr.comp continuous_neg).neg
      hode_w (by simp [w, h0]) (by simp [hw1, h1]) (by simp [hw2, h2])
      (-x) ⟨neg_le_neg hge, le_rfl⟩
    simpa [w] using hw_res

/-! ### 4. Tame Continuous $\mathrm{SL}_3$-Tilings and Curve Pairs (`pr:constr1`, `lm:dual` #2) -/

/-- Bivariate pairing function $F(x, y) = \Gamma(x) \cdot \Delta(y)$ induced by a pair of curves
$\Gamma, \Delta : \mathbb{R} \to \mathbb{R}^3$. -/
def tilingFromCurves (Γ Δ : ℝ → Fin 3 → ℝ) (p : ℝ × ℝ) : ℝ := Γ p.1 ⬝ᵥ Δ p.2

/-- Definitional unfolding of `tilingFromCurves`. -/
theorem tilingFromCurves_def (Γ Δ : ℝ → Fin 3 → ℝ) (p : ℝ × ℝ) :
    tilingFromCurves Γ Δ p = Γ p.1 ⬝ᵥ Δ p.2 := by rfl

/-- Evaluation of `tilingFromCurves`. -/
@[simp, grind =]
theorem tilingFromCurves_apply (Γ Δ : ℝ → Fin 3 → ℝ) (p : ℝ × ℝ) :
    tilingFromCurves Γ Δ p = Γ p.1 ⬝ᵥ Δ p.2 := by rfl

/-- Diagonal $\mathrm{SL}_3(\mathbb{R})$ invariance of `tilingFromCurves`:
$F(x, y) = (g \Gamma(x)) \cdot ((g^{-1})^{\mathsf{T}} \Delta(y))$. -/
theorem tilingFromCurves_sl3_invariant (g : SL(3, ℝ)) (Γ Δ : ℝ → Fin 3 → ℝ) :
    tilingFromCurves (fun x ↦ g • Γ x) (fun y ↦ dualSL3Act g • Δ y) = tilingFromCurves Γ Δ := by
  funext p; simp only [tilingFromCurves_apply]; exact dotProduct_sl3_dual g (Γ p.1) (Δ p.2)

/-- Smoothness of `tilingFromCurves Γ Δ` for smooth curves `Γ` and `Δ`. -/
theorem contDiff_tilingFromCurves {Γ Δ : ℝ → Fin 3 → ℝ}
    (hΓ : ContDiff ℝ ∞ Γ) (hΔ : ContDiff ℝ ∞ Δ) : ContDiff ℝ ∞ (tilingFromCurves Γ Δ) := by
  have heq : tilingFromCurves Γ Δ = fun p ↦ ∑ k : Fin 3, Γ p.1 k * Δ p.2 k :=
    funext fun p ↦ by simp [tilingFromCurves_apply, dotProduct]
  rw [heq]
  exact ContDiff.sum fun k _ ↦
    (((contDiff_pi.mp hΓ) k).comp contDiff_fst).mul (((contDiff_pi.mp hΔ) k).comp contDiff_snd)

private lemma partialX_dot_pair {g₁ g₂ : ℝ → Fin 3 → ℝ} (hg₁ : ContDiff ℝ ∞ g₁) (p : ℝ × ℝ) :
    partialX (fun q ↦ g₁ q.1 ⬝ᵥ g₂ q.2) p = deriv g₁ p.1 ⬝ᵥ g₂ p.2 := by
  rw [partialX_def]
  have h1 := hasDerivAt_pi.mp (hg₁.differentiable (by simp) p.1).hasDerivAt
  exact (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ (h1 k).mul_const (g₂ p.2 k)).deriv

private lemma partialY_dot_pair {g₁ g₂ : ℝ → Fin 3 → ℝ} (hg₂ : ContDiff ℝ ∞ g₂) (p : ℝ × ℝ) :
    partialY (fun q ↦ g₁ q.1 ⬝ᵥ g₂ q.2) p = g₁ p.1 ⬝ᵥ deriv g₂ p.2 := by
  rw [partialY_def]
  have h2 := hasDerivAt_pi.mp (hg₂.differentiable (by simp) p.2).hasDerivAt
  exact (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ (h2 k).const_mul (g₁ p.1 k)).deriv

/-- Mixed partial derivatives of `tilingFromCurves Γ Δ`:
$\partial_x^i \partial_y^j (\Gamma(x) \cdot \Delta(y)) =
\Gamma^{(i)}(x) \cdot \Delta^{(j)}(y)$. -/
theorem iterPartial_tilingFromCurves {Γ Δ : ℝ → Fin 3 → ℝ}
    (hΓ : ContDiff ℝ ∞ Γ) (hΔ : ContDiff ℝ ∞ Δ) (i j : ℕ) (p : ℝ × ℝ) :
    iterPartial i j (tilingFromCurves Γ Δ) p = deriv^[i] Γ p.1 ⬝ᵥ deriv^[j] Δ p.2 := by
  have hy : ∀ k : ℕ, partialY^[k] (tilingFromCurves Γ Δ) =
      fun q ↦ Γ q.1 ⬝ᵥ deriv^[k] Δ q.2 := fun k ↦ by
    induction k with
    | zero => exact funext (tilingFromCurves_apply Γ Δ)
    | succ k ih =>
      funext q; rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      exact partialY_dot_pair (hΔ.iterate_deriv k) q
  have hx : ∀ k : ℕ, partialX^[k] (partialY^[j] (tilingFromCurves Γ Δ)) =
      fun q ↦ deriv^[k] Γ q.1 ⬝ᵥ deriv^[j] Δ q.2 := fun k ↦ by
    induction k with
    | zero => exact hy j
    | succ k ih =>
      funext q; rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      exact partialX_dot_pair (hΓ.iterate_deriv k) q
  rw [iterPartial_def, hx i]

private lemma matrix_tilingFromCurves_cols {Γ Δ : ℝ → Fin 3 → ℝ}
    (hΓ : ContDiff ℝ ∞ Γ) (hΔ : ContDiff ℝ ∞ Δ) (c : Fin 3 → ℕ) (p : ℝ × ℝ) :
    Matrix.of (fun j i : Fin 3 ↦ iterPartial (c i) j (tilingFromCurves Γ Δ) p) =
      Matrix.of (fun j k : Fin 3 ↦ deriv^[j.1] Δ p.2 k) *
        Matrix.of (fun k i : Fin 3 ↦ deriv^[c i] Γ p.1 k) := by
  ext j i
  rw [Matrix.of_apply, iterPartial_tilingFromCurves hΓ hΔ, Matrix.mul_apply, dotProduct]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Matrix factorization $W_2(\Gamma \cdot \Delta)(x, y) = V_{\Delta}(y) U_{\Gamma}(x)$. -/
theorem wronskianMatrix_two_tilingFromCurves {Γ Δ : ℝ → Fin 3 → ℝ}
    (hΓ : ContDiff ℝ ∞ Γ) (hΔ : ContDiff ℝ ∞ Δ) (x y : ℝ) :
    wronskianMatrix 2 (tilingFromCurves Γ Δ) (x, y) =
      Matrix.of (fun j k : Fin 3 ↦ deriv^[j] Δ y k) *
        Matrix.of (fun k i : Fin 3 ↦ deriv^[i] Γ x k) := by
  simpa [wronskianMatrix_def] using matrix_tilingFromCurves_cols hΓ hΔ Fin.val (x, y)

/-- Determinant product formula $W_2(\Gamma \cdot \Delta)(x, y) =
\det(\Delta, \Delta', \Delta'')(y) \det(\Gamma, \Gamma', \Gamma'')(x)$. -/
theorem wronskianDet_two_tilingFromCurves {Γ Δ : ℝ → Fin 3 → ℝ}
    (hΓ : ContDiff ℝ ∞ Γ) (hΔ : ContDiff ℝ ∞ Δ) (x y : ℝ) :
    wronskianDet 2 (tilingFromCurves Γ Δ) (x, y) =
      det3 (Δ y) (deriv Δ y) (deriv (deriv Δ) y) *
        det3 (Γ x) (deriv Γ x) (deriv (deriv Γ) x) := by
  rw [wronskianDet_def, wronskianMatrix_two_tilingFromCurves hΓ hΔ x y, Matrix.det_mul]
  have hV : (Matrix.of fun j k : Fin 3 ↦ deriv^[j] Δ y k).det =
      det3 (Δ y) (deriv Δ y) (deriv (deriv Δ) y) := by
    rw [det3_def]; congr 1; ext j k; fin_cases j <;> simp
  have hU : (Matrix.of fun k i : Fin 3 ↦ deriv^[i] Γ x k).det =
      det3 (Γ x) (deriv Γ x) (deriv (deriv Γ) x) := by
    rw [← Matrix.det_transpose, det3_def]; congr 1; ext i k; fin_cases i <;> simp
  rw [hV, hU]

/-- Forward direction of curve-pair construction: if $\Gamma, \Delta$ are unimodular lifts, then
$F(x, y) = \Gamma(x) \cdot \Delta(y)$ is a continuous $\mathrm{SL}_3$-tiling. -/
theorem isContinuousSL3Tiling_tilingFromCurves {Γ Δ : ℝ → Fin 3 → ℝ}
    (hΓ : IsUnimodularLift3 Γ) (hΔ : IsUnimodularLift3 Δ) :
    IsContinuousSL3Tiling (tilingFromCurves Γ Δ) := by
  rw [isContinuousSL3Tiling_iff]
  refine ⟨contDiff_tilingFromCurves hΓ.contDiff hΔ.contDiff, fun p ↦ ?_⟩
  rw [wronskianDet_two_tilingFromCurves hΓ.contDiff hΔ.contDiff p.1 p.2,
    hΔ.det3_eq_one p.2, hΓ.det3_eq_one p.1, mul_one]

/-- Forward direction of curve-pair construction: if $\Gamma, \Delta$ are unimodular lifts, then
$F(x, y) = \Gamma(x) \cdot \Delta(y)$ is a tame continuous $\mathrm{SL}_3$-tiling. -/
theorem isTameContinuousSL3Tiling_tilingFromCurves {Γ Δ : ℝ → Fin 3 → ℝ}
    (hΓ : IsUnimodularLift3 Γ) (hΔ : IsUnimodularLift3 Δ) :
    IsTameContinuousSL3Tiling (tilingFromCurves Γ Δ) :=
  (isContinuousSL3Tiling_tilingFromCurves hΓ hΔ).isTameContinuousSL3Tiling

/-- Consistency between `sl3TilingCoeffQ` on $F(x, y) = \Gamma(x) \cdot \Delta(y)$ and
`odeCoeffQ3 Γ x`. -/
theorem sl3TilingCoeffQ_tilingFromCurves {Γ Δ : ℝ → Fin 3 → ℝ}
    (hΓ : IsUnimodularLift3 Γ) (hΔ : IsUnimodularLift3 Δ) (p : ℝ × ℝ) :
    sl3TilingCoeffQ (tilingFromCurves Γ Δ) p = odeCoeffQ3 Γ p.1 := by
  rw [sl3TilingCoeffQ_def, matrix_tilingFromCurves_cols hΓ.contDiff hΔ.contDiff ![0, 2, 3] p,
    Matrix.det_mul]
  have hV : (Matrix.of fun j k : Fin 3 ↦ deriv^[j] Δ p.2 k).det = 1 := by
    have heq : (Matrix.of fun j k : Fin 3 ↦ deriv^[j] Δ p.2 k) =
        ![Δ p.2, deriv Δ p.2, deriv (deriv Δ) p.2] := by ext j k; fin_cases j <;> simp
    rw [heq, ← det3_def]; exact hΔ.det3_eq_one p.2
  have hU : (Matrix.of fun k i : Fin 3 ↦ deriv^[![0, 2, 3] i] Γ p.1 k).det =
      odeCoeffQ3 Γ p.1 := by
    rw [← Matrix.det_transpose, odeCoeffQ3_def, det3_def]; congr 1; ext i k; fin_cases i <;> simp
  rw [hV, hU, one_mul]

/-- Consistency between `sl3TilingCoeffR` on $F(x, y) = \Gamma(x) \cdot \Delta(y)$ and
`odeCoeffR3 Γ x`. -/
theorem sl3TilingCoeffR_tilingFromCurves {Γ Δ : ℝ → Fin 3 → ℝ}
    (hΓ : IsUnimodularLift3 Γ) (hΔ : IsUnimodularLift3 Δ) (p : ℝ × ℝ) :
    sl3TilingCoeffR (tilingFromCurves Γ Δ) p = odeCoeffR3 Γ p.1 := by
  rw [sl3TilingCoeffR_def, matrix_tilingFromCurves_cols hΓ.contDiff hΔ.contDiff ![1, 2, 3] p,
    Matrix.det_mul]
  have hV : (Matrix.of fun j k : Fin 3 ↦ deriv^[j] Δ p.2 k).det = 1 := by
    have heq : (Matrix.of fun j k : Fin 3 ↦ deriv^[j] Δ p.2 k) =
        ![Δ p.2, deriv Δ p.2, deriv (deriv Δ) p.2] := by ext j k; fin_cases j <;> simp
    rw [heq, ← det3_def]; exact hΔ.det3_eq_one p.2
  have hU : (Matrix.of fun k i : Fin 3 ↦ deriv^[![1, 2, 3] i] Γ p.1 k).det =
      det3 (deriv Γ p.1) (deriv (deriv Γ) p.1) (deriv (deriv (deriv Γ)) p.1) := by
    rw [← Matrix.det_transpose, det3_def]; congr 1; ext i k; fin_cases i <;> simp
  rw [hV, hU, one_mul, odeCoeffR3_def]

private lemma deriv_iterPartial_fst {F : ℝ × ℝ → ℝ} (i j : ℕ) (y x : ℝ) :
    deriv (fun t ↦ iterPartial i j F (t, y)) x = iterPartial (i + 1) j F (x, y) := by
  rw [← partialX_iterPartial i j F, partialX_def]

private lemma deriv_iterPartial_snd {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (i j : ℕ) (x y : ℝ) :
    deriv (fun t ↦ iterPartial i j F (x, t)) y = iterPartial i (j + 1) F (x, y) := by
  rw [← partialY_iterPartial hF i j, partialY_def]

private lemma iterate_deriv_dotProduct_const {Γ : ℝ → Fin 3 → ℝ} (hΓ : ContDiff ℝ ∞ Γ)
    (c : Fin 3 → ℝ) (k : ℕ) (t : ℝ) :
    deriv^[k] (fun s ↦ Γ s ⬝ᵥ c) t = deriv^[k] Γ t ⬝ᵥ c := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', funext ih, Function.iterate_succ_apply']
    have hd := hasDerivAt_pi.mp ((hΓ.iterate_deriv k).differentiable (by simp) t).hasDerivAt
    exact (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ (hd j).mul_const (c j)).deriv

/-- Converse construction: every continuous $\mathrm{SL}_3$-tiling $F$ splits as
$F(x, y) = \Gamma(x) \cdot \Delta(y)$ for unimodular lifts $\Gamma, \Delta$. -/
theorem IsContinuousSL3Tiling.exists_tilingFromCurves {F : ℝ × ℝ → ℝ}
    (hF : IsContinuousSL3Tiling F) :
    ∃ Γ Δ : ℝ → Fin 3 → ℝ, IsUnimodularLift3 Γ ∧ IsUnimodularLift3 Δ ∧
      F = tilingFromCurves Γ Δ := by
  let Γ : ℝ → Fin 3 → ℝ := fun x j ↦ iterPartial 0 j.1 F (x, 0)
  let M0 : Matrix (Fin 3) (Fin 3) ℝ := wronskianMatrix 2 F (0, 0)
  let Δ : ℝ → Fin 3 → ℝ := fun y ↦ (M0ᵀ)⁻¹ *ᵥ (fun i : Fin 3 ↦ iterPartial i.1 0 F (0, y))
  have hΓ_smooth : ContDiff ℝ ∞ Γ := contDiff_pi.mpr fun j ↦
    (contDiff_iterPartial hF.contDiff 0 j.1).comp (contDiff_id.prodMk contDiff_const)
  have hΓ_der : ∀ (k : ℕ) (x : ℝ),
      deriv^[k] Γ x = fun j : Fin 3 ↦ iterPartial k j.1 F (x, 0) := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x; rw [Function.iterate_succ_apply', funext ih, deriv_pi]
      · ext j; exact deriv_iterPartial_fst k j.1 0 x
      · exact fun j ↦ ((contDiff_iterPartial hF.contDiff k j.1).comp
          (contDiff_id.prodMk contDiff_const)).differentiable (by simp) x
  have hΓ_unim : IsUnimodularLift3 Γ := by
    refine ⟨hΓ_smooth, fun x ↦ ?_⟩
    rw [det3_def]
    have hmat : ![Γ x, deriv Γ x, deriv (deriv Γ) x] = (wronskianMatrix 2 F (x, 0))ᵀ := by
      ext i j
      have h0 := congrFun (hΓ_der 0 x) j
      have h1 := congrFun (hΓ_der 1 x) j
      have h2 := congrFun (hΓ_der 2 x) j
      simp only [Function.iterate_zero, id_eq, Function.iterate_succ_apply'] at h0 h1 h2
      simp only [wronskianMatrix_apply, Matrix.transpose_apply]
      match i with
      | 0 => exact h0
      | 1 => exact h1
      | 2 => exact h2
    rw [hmat, Matrix.det_transpose, ← wronskianDet_def]
    exact hF.wronskianDet_two (x, 0)
  have hM0T_unit : IsUnit M0ᵀ.det := by
    rw [Matrix.det_transpose, ← wronskianDet_def, hF.wronskianDet_two (0, 0)]
    exact isUnit_one
  let Δ₀ : ℝ → Fin 3 → ℝ := fun y i ↦ iterPartial i.1 0 F (0, y)
  have hΔ₀_smooth : ContDiff ℝ ∞ Δ₀ := contDiff_pi.mpr fun i ↦
    (contDiff_iterPartial hF.contDiff i.1 0).comp (contDiff_const.prodMk contDiff_id)
  have hΔ₀_der : ∀ (k : ℕ) (y : ℝ),
      deriv^[k] Δ₀ y = fun i : Fin 3 ↦ iterPartial i.1 k F (0, y) := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih =>
      intro y; rw [Function.iterate_succ_apply', funext ih, deriv_pi]
      · ext i; exact deriv_iterPartial_snd hF.contDiff i.1 k 0 y
      · exact fun i ↦ ((contDiff_iterPartial hF.contDiff i.1 k).comp
          (contDiff_const.prodMk contDiff_id)).differentiable (by simp) y
  have hΔ_smooth : ContDiff ℝ ∞ Δ := contDiff_mulVec_const (M0ᵀ)⁻¹ hΔ₀_smooth
  have hΔ_der : ∀ (k : ℕ) (y : ℝ),
      deriv^[k] Δ y = (M0ᵀ)⁻¹ *ᵥ (fun i : Fin 3 ↦ iterPartial i.1 k F (0, y)) := fun k y ↦ by
    change deriv^[k] (fun t ↦ (M0ᵀ)⁻¹ *ᵥ Δ₀ t) y = _
    rw [iterate_deriv_mulVec_const (M0ᵀ)⁻¹ hΔ₀_smooth k y, hΔ₀_der k y]
  have hΔ_unim : IsUnimodularLift3 Δ := by
    refine ⟨hΔ_smooth, fun y ↦ ?_⟩
    rw [det3_def]
    have hmat : ![Δ y, deriv Δ y, deriv (deriv Δ) y] = wronskianMatrix 2 F (0, y) * M0⁻¹ := by
      ext j k
      have hj : deriv^[j.1] Δ y = (M0ᵀ)⁻¹ *ᵥ (fun i : Fin 3 ↦ iterPartial i.1 j.1 F (0, y)) :=
        hΔ_der j.1 y
      have hrow : ![Δ y, deriv Δ y, deriv (deriv Δ) y] j k = deriv^[j.1] Δ y k := by
        fin_cases j <;> simp
      rw [hrow, hj, mulVec, dotProduct, Matrix.mul_apply, ← Matrix.transpose_nonsing_inv]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.transpose_apply, wronskianMatrix_apply, mul_comm]
    rw [hmat, Matrix.det_mul, Matrix.det_nonsing_inv, ← wronskianDet_def, ← wronskianDet_def,
      hF.wronskianDet_two (0, y), hF.wronskianDet_two (0, 0), Ring.inverse_one, mul_one]
  refine ⟨Γ, Δ, hΓ_unim, hΔ_unim, ?_⟩
  obtain ⟨q, r, hq, hr, -, hode_all⟩ := exists_x_ode_of_isContinuousSL3Tiling hF
  have hΓ_ode : ∀ x : ℝ, deriv (deriv (deriv Γ)) x + q x • deriv Γ x + r x • Γ x = 0 := by
    intro x; ext j
    have h0 := congrFun (hΓ_der 0 x) j
    have h1 := congrFun (hΓ_der 1 x) j
    have h3 := congrFun (hΓ_der 3 x) j
    simp only [Function.iterate_zero, id_eq, Function.iterate_succ_apply'] at h0 h1 h3
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [h0, h1, h3]; exact hode_all j.1 x 0
  funext ⟨x, y⟩
  rw [tilingFromCurves_apply]
  let u : ℝ → ℝ := fun t ↦ Γ t ⬝ᵥ Δ y - F (t, y)
  have hu_smooth : ContDiff ℝ ∞ u :=
    (ContDiff.sum fun j _ ↦ ((contDiff_pi.mp hΓ_smooth) j).mul contDiff_const).sub
      (hF.contDiff.comp (contDiff_id.prodMk contDiff_const))
  have hu_der : ∀ (k : ℕ) (t : ℝ),
      deriv^[k] u t = deriv^[k] Γ t ⬝ᵥ Δ y - iterPartial k 0 F (t, y) := by
    intro k
    induction k with
    | zero => intro t; simp [u]
    | succ k ih =>
      intro t; rw [Function.iterate_succ_apply', funext ih]
      have hd1 : DifferentiableAt ℝ (fun s ↦ deriv^[k] Γ s ⬝ᵥ Δ y) t := by
        rw [← funext (iterate_deriv_dotProduct_const hΓ_smooth (Δ y) k)]
        exact (ContDiff.iterate_deriv k
          (ContDiff.sum fun j _ ↦ ((contDiff_pi.mp hΓ_smooth) j).mul
            contDiff_const)).differentiable (by simp) t
      have hd2 : DifferentiableAt ℝ (fun s ↦ iterPartial k 0 F (s, y)) t :=
        ((contDiff_iterPartial hF.contDiff k 0).comp
          (contDiff_id.prodMk contDiff_const)).differentiable (by simp) t
      rw [deriv_fun_sub hd1 hd2]
      have hleft : deriv (fun s ↦ deriv^[k] Γ s ⬝ᵥ Δ y) t = deriv^[k + 1] Γ t ⬝ᵥ Δ y := by
        rw [← funext (iterate_deriv_dotProduct_const hΓ_smooth (Δ y) k),
          ← Function.iterate_succ_apply' (deriv (𝕜 := ℝ)) k]
        exact iterate_deriv_dotProduct_const hΓ_smooth (Δ y) (k + 1) t
      rw [hleft, deriv_iterPartial_fst k 0 y t]
  have hinit : ∀ i : Fin 3, deriv^[i.1] Γ 0 ⬝ᵥ Δ y = iterPartial i.1 0 F (0, y) := by
    have hmul : M0ᵀ *ᵥ Δ y = fun i : Fin 3 ↦ iterPartial i.1 0 F (0, y) := by
      dsimp [Δ]; rw [mulVec_mulVec, Matrix.mul_nonsing_inv M0ᵀ hM0T_unit, one_mulVec]
    intro i
    have hi := congrFun hmul i
    have hrow : M0ᵀ i = deriv^[i.1] Γ 0 := by
      ext j
      rw [Matrix.transpose_apply]
      change wronskianMatrix 2 F (0, 0) j i = deriv^[i.1] Γ 0 j
      rw [wronskianMatrix_apply, congrFun (hΓ_der i.1 0) j]
    rwa [mulVec, hrow] at hi
  have hu0 : u 0 = 0 := by
    have h := hu_der 0 0; have hi := hinit 0
    simp only [Function.iterate_zero, id_eq, Fin.val_zero] at h hi; linarith
  have hu1 : deriv u 0 = 0 := by
    have h := hu_der 1 0; have hi := hinit 1
    simp only [Function.iterate_one, Fin.val_one] at h hi; linarith
  have hu2 : deriv (deriv u) 0 = 0 := by
    have h := hu_der 2 0; have hi := hinit 2
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, Fin.val_two] at h hi
    linarith
  have hode_u : ∀ t : ℝ, deriv (deriv (deriv u)) t + q t * deriv u t + r t * u t = 0 := by
    intro t
    have d1 := hu_der 1 t
    have d3 := hu_der 3 t
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at d1 d3
    have hΓd : (deriv (deriv (deriv Γ)) t + q t • deriv Γ t + r t • Γ t) ⬝ᵥ Δ y = 0 := by
      rw [hΓ_ode t, zero_dotProduct]
    rw [add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul,
      smul_eq_mul] at hΓd
    have hFt := hode_all 0 t y
    rw [iterPartial_zero_zero] at hFt
    rw [d3, d1]; dsimp only [u]; linear_combination hΓd - hFt
  have huz := ode3_unique (hu_smooth.of_le (by simp)) hq.continuous hr.continuous
    hode_u hu0 hu1 hu2 x
  dsimp only [u] at huz; linarith

/-- Converse construction for tame continuous $\mathrm{SL}_3$-tilings. -/
theorem IsTameContinuousSL3Tiling.exists_tilingFromCurves {F : ℝ × ℝ → ℝ}
    (hF : IsTameContinuousSL3Tiling F) :
    ∃ Γ Δ : ℝ → Fin 3 → ℝ, IsUnimodularLift3 Γ ∧ IsUnimodularLift3 Δ ∧
      F = tilingFromCurves Γ Δ :=
  hF.isContinuousSL3Tiling.exists_tilingFromCurves

/-- Characterization of continuous $\mathrm{SL}_3$-tilings as curve-pair pairings. -/
theorem isContinuousSL3Tiling_iff_exists_tilingFromCurves (F : ℝ × ℝ → ℝ) :
    IsContinuousSL3Tiling F ↔
      ∃ Γ Δ : ℝ → Fin 3 → ℝ, IsUnimodularLift3 Γ ∧ IsUnimodularLift3 Δ ∧
        F = tilingFromCurves Γ Δ :=
  ⟨IsContinuousSL3Tiling.exists_tilingFromCurves,
    fun ⟨_, _, hΓ, hΔ, heq⟩ ↦ heq ▸ isContinuousSL3Tiling_tilingFromCurves hΓ hΔ⟩

/-- Characterization of tame continuous $\mathrm{SL}_3$-tilings as curve-pair pairings. -/
theorem isTameContinuousSL3Tiling_iff_exists_tilingFromCurves (F : ℝ × ℝ → ℝ) :
    IsTameContinuousSL3Tiling F ↔
      ∃ Γ Δ : ℝ → Fin 3 → ℝ, IsUnimodularLift3 Γ ∧ IsUnimodularLift3 Δ ∧
        F = tilingFromCurves Γ Δ :=
  ⟨IsTameContinuousSL3Tiling.exists_tilingFromCurves,
    fun ⟨_, _, hΓ, hΔ, heq⟩ ↦ heq ▸ isTameContinuousSL3Tiling_tilingFromCurves hΓ hΔ⟩

/-- Diagonal $\mathrm{SL}_3(\mathbb{R})$ uniqueness: two unimodular curve pairs generating the
same tiling differ by a unique $g \in \mathrm{SL}_3(\mathbb{R})$ acting by
$(g, (g^{-1})^{\mathsf{T}})$. -/
theorem existsUnique_sl3_of_tilingFromCurves_eq
    {Γ₁ Δ₁ Γ₂ Δ₂ : ℝ → Fin 3 → ℝ}
    (hΓ₁ : IsUnimodularLift3 Γ₁) (hΔ₁ : IsUnimodularLift3 Δ₁)
    (hΓ₂ : IsUnimodularLift3 Γ₂) (hΔ₂ : IsUnimodularLift3 Δ₂)
    (heq : tilingFromCurves Γ₁ Δ₁ = tilingFromCurves Γ₂ Δ₂) :
    ∃! g : SL(3, ℝ), (∀ x : ℝ, Γ₂ x = g • Γ₁ x) ∧ (∀ y : ℝ, Δ₂ y = dualSL3Act g • Δ₁ y) := by
  let U₁ : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun x ↦ Matrix.of fun k i ↦ deriv^[i.1] Γ₁ x k
  let U₂ : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun x ↦ Matrix.of fun k i ↦ deriv^[i.1] Γ₂ x k
  let V₁ : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun y ↦ Matrix.of fun j k ↦ deriv^[j.1] Δ₁ y k
  let V₂ : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun y ↦ Matrix.of fun j k ↦ deriv^[j.1] Δ₂ y k
  have hU₁_det : ∀ x, (U₁ x).det = 1 := fun x ↦ by
    rw [← Matrix.det_transpose]
    have hrow : (U₁ x)ᵀ = ![Γ₁ x, deriv Γ₁ x, deriv (deriv Γ₁) x] := by
      ext i k; fin_cases i <;> simp [U₁]
    rw [hrow, ← det3_def]; exact hΓ₁.det3_eq_one x
  have hU₂_det : ∀ x, (U₂ x).det = 1 := fun x ↦ by
    rw [← Matrix.det_transpose]
    have hrow : (U₂ x)ᵀ = ![Γ₂ x, deriv Γ₂ x, deriv (deriv Γ₂) x] := by
      ext i k; fin_cases i <;> simp [U₂]
    rw [hrow, ← det3_def]; exact hΓ₂.det3_eq_one x
  have hV₁_det : ∀ y, (V₁ y).det = 1 := fun y ↦ by
    have hrow : V₁ y = ![Δ₁ y, deriv Δ₁ y, deriv (deriv Δ₁) y] := by
      ext j k; fin_cases j <;> simp [V₁]
    rw [hrow, ← det3_def]; exact hΔ₁.det3_eq_one y
  have hVU_eq : ∀ x y, V₁ y * U₁ x = V₂ y * U₂ x := fun x y ↦ by
    rw [← wronskianMatrix_two_tilingFromCurves hΓ₁.contDiff hΔ₁.contDiff x y,
      ← wronskianMatrix_two_tilingFromCurves hΓ₂.contDiff hΔ₂.contDiff x y, heq]
  let G : Matrix (Fin 3) (Fin 3) ℝ := U₂ 0 * (U₁ 0)⁻¹
  have hG_det : G.det = 1 := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, hU₂_det 0, hU₁_det 0, Ring.inverse_one, mul_one]
  let g : SL(3, ℝ) := ⟨G, hG_det⟩
  have hU₁_unit : IsUnit (U₁ 0).det := by rw [hU₁_det 0]; exact isUnit_one
  have hU₂_unit : IsUnit (U₂ 0).det := by rw [hU₂_det 0]; exact isUnit_one
  have hV₁_unit : IsUnit (V₁ 0).det := by rw [hV₁_det 0]; exact isUnit_one
  have hG_unit : IsUnit G.det := by rw [hG_det]; exact isUnit_one
  have hG_inv : G⁻¹ = U₁ 0 * (U₂ 0)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    dsimp [G]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (U₁ 0)⁻¹ (U₁ 0) (U₂ 0)⁻¹,
      Matrix.nonsing_inv_mul _ hU₁_unit, Matrix.one_mul, Matrix.mul_nonsing_inv _ hU₂_unit]
  have hVy_eq : ∀ y, V₂ y = V₁ y * G⁻¹ := fun y ↦ by
    rw [hG_inv, ← Matrix.mul_assoc, hVU_eq 0 y, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hU₂_unit, Matrix.mul_one]
  refine ⟨g, ⟨?_, ?_⟩, ?_⟩
  · intro x
    have hmul : V₁ 0 * U₁ x = V₁ 0 * (G⁻¹ * U₂ x) := by
      rw [← Matrix.mul_assoc, ← hVy_eq 0, hVU_eq x 0]
    have hcancel : U₁ x = G⁻¹ * U₂ x := by
      simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hV₁_unit] using
        congrArg (fun M ↦ (V₁ 0)⁻¹ * M) hmul
    have hGU : U₂ x = G * U₁ x := by
      simpa [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hG_unit] using
        (congrArg (fun M ↦ G * M) hcancel).symm
    ext k
    have hcol := congrFun (congrFun hGU k) 0
    simp only [U₂, U₁, Matrix.of_apply, Matrix.mul_apply, Function.iterate_zero, id_eq,
      Fin.val_zero] at hcol
    rw [hcol, Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec, mulVec, dotProduct]
  · intro y
    ext k
    have hrow := congrFun (congrFun (hVy_eq y) 0) k
    have hg_inv : ((g⁻¹ : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) = G⁻¹ :=
      (Matrix.inv_eq_left_inv (by
        change ((g⁻¹ * g : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) = 1
        rw [inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one])).symm
    simp only [V₂, V₁, Matrix.of_apply, Matrix.mul_apply, Function.iterate_zero, id_eq,
      Fin.val_zero] at hrow
    rw [dualSL3Act_def, Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec,
      Matrix.SpecialLinearGroup.coe_transpose, hg_inv, mulVec, dotProduct, hrow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.transpose_apply, mul_comm]
  · rintro g' ⟨hΓ', -⟩
    have hderiv_eq : ∀ i : Fin 3, deriv^[i.1] Γ₂ 0 = g' • deriv^[i.1] Γ₁ 0 := fun i ↦ by
      rw [funext hΓ', iterate_deriv_sl3_smul g' hΓ₁.contDiff i.1 0]
    have hmat_eq : (g' : Matrix (Fin 3) (Fin 3) ℝ) * U₁ 0 = U₂ 0 := by
      ext k i
      rw [Matrix.mul_apply]
      have hk := (congrFun (hderiv_eq i) k).symm
      rw [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec, mulVec, dotProduct] at hk
      exact hk
    have hcoe : (g' : Matrix (Fin 3) (Fin 3) ℝ) = G := by
      calc (g' : Matrix (Fin 3) (Fin 3) ℝ)
          = (g' : Matrix (Fin 3) (Fin 3) ℝ) * (U₁ 0 * (U₁ 0)⁻¹) := by
            rw [Matrix.mul_nonsing_inv _ hU₁_unit, Matrix.mul_one]
        _ = U₂ 0 * (U₁ 0)⁻¹ := by rw [← Matrix.mul_assoc, hmat_eq]
    exact Matrix.SpecialLinearGroup.coeMonoidHom_injective hcoe

/-- Existence of a diagonal $\mathrm{SL}_3(\mathbb{R})$ element relating two unimodular curve
pairs with identical tiling. -/
theorem exists_sl3_of_tilingFromCurves_eq
    {Γ₁ Δ₁ Γ₂ Δ₂ : ℝ → Fin 3 → ℝ}
    (hΓ₁ : IsUnimodularLift3 Γ₁) (hΔ₁ : IsUnimodularLift3 Δ₁)
    (hΓ₂ : IsUnimodularLift3 Γ₂) (hΔ₂ : IsUnimodularLift3 Δ₂)
    (heq : tilingFromCurves Γ₁ Δ₁ = tilingFromCurves Γ₂ Δ₂) :
    ∃ g : SL(3, ℝ), (∀ x : ℝ, Γ₂ x = g • Γ₁ x) ∧ (∀ y : ℝ, Δ₂ y = dualSL3Act g • Δ₁ y) :=
  (existsUnique_sl3_of_tilingFromCurves_eq hΓ₁ hΔ₁ hΓ₂ hΔ₂ heq).exists

/-- Partner formula for general smooth curve pairings:
$(F F_{xy} - F_x F_y)(x, y) = \Gamma^*(x) \cdot \Delta^*(y)$. -/
theorem twoFriezePartner_tilingFromCurves_of_contDiff {Γ Δ : ℝ → Fin 3 → ℝ}
    (hΓ : ContDiff ℝ ∞ Γ) (hΔ : ContDiff ℝ ∞ Δ) :
    twoFriezePartner (tilingFromCurves Γ Δ) =
      tilingFromCurves (dualLift3 Γ) (dualLift3 Δ) := by
  funext p
  rw [twoFriezePartner_def]
  have h00 := iterPartial_tilingFromCurves hΓ hΔ 0 0 p
  have h10 := iterPartial_tilingFromCurves hΓ hΔ 1 0 p
  have h01 := iterPartial_tilingFromCurves hΓ hΔ 0 1 p
  have h11 := iterPartial_tilingFromCurves hΓ hΔ 1 1 p
  simp only [iterPartial_zero_zero, iterPartial_succ_left, iterPartial_zero_succ,
    Function.iterate_zero, id_eq, Function.iterate_one] at h00 h10 h01 h11
  rw [h00, h10, h01, h11, tilingFromCurves_apply, dualLift3_def, dualLift3_def, cross_dot_cross]
  ring

/-- Partner formula for unimodular curve pairs:
$\mathcal{P}(\Gamma \cdot \Delta) = \Gamma^* \cdot \Delta^*$. -/
theorem twoFriezePartner_tilingFromCurves {Γ Δ : ℝ → Fin 3 → ℝ}
    (hΓ : IsUnimodularLift3 Γ) (hΔ : IsUnimodularLift3 Δ) :
    twoFriezePartner (tilingFromCurves Γ Δ) =
      tilingFromCurves (dualLift3 Γ) (dualLift3 Δ) :=
  twoFriezePartner_tilingFromCurves_of_contDiff hΓ.contDiff hΔ.contDiff

/-- Pointwise dual-pairing form $G(x, y) = \Delta^*(y) \cdot \Gamma^*(x)$. -/
theorem twoFriezePartner_tilingFromCurves_apply {Γ Δ : ℝ → Fin 3 → ℝ}
    (hΓ : IsUnimodularLift3 Γ) (hΔ : IsUnimodularLift3 Δ) (x y : ℝ) :
    twoFriezePartner (tilingFromCurves Γ Δ) (x, y) = dualLift3 Δ y ⬝ᵥ dualLift3 Γ x := by
  rw [twoFriezePartner_tilingFromCurves hΓ hΔ, tilingFromCurves_apply, dotProduct_comm]

/-- A unimodular curve pair $(\Gamma, \Delta)$ and its dual pair $(\Gamma^*, \Delta^*)$ form a
continuous 2-frieze. -/
theorem isContinuousTwoFrieze_tilingFromCurves {Γ Δ : ℝ → Fin 3 → ℝ}
    (hΓ : IsUnimodularLift3 Γ) (hΔ : IsUnimodularLift3 Δ) :
    IsContinuousTwoFrieze (tilingFromCurves Γ Δ)
      (tilingFromCurves (dualLift3 Γ) (dualLift3 Δ)) := by
  rw [← twoFriezePartner_tilingFromCurves hΓ hΔ]
  exact (isContinuousSL3Tiling_tilingFromCurves hΓ hΔ).isContinuousTwoFrieze

end Papers.arxiv_2603_19872
