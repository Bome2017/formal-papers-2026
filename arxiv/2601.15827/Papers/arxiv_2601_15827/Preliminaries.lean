module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuntal Banerjee, Anubrato Bhattacharyya,
   Krishnendu Gongopadhyay, Subhamoy Mondal, "Reversibility and symmetry of affine toral
   automorphisms", arXiv:2601.15827 (v2), https://arxiv.org/abs/2601.15827. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Instances.AddCircle
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import TauCeti.Topology.Algebra.Module.Matrix

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Preliminaries for Affine Toral Automorphisms

This module formalizes Section 2 of *Reversibility and symmetry of affine toral automorphisms*
(`arXiv:2601.15827v2`):

- The $2$-torus `Torus2 := UnitAddTorus (Fin 2)` together with the continuous additive action
  `matAct` of integer $2 \times 2$ matrices and the unimodular automorphism action `glTorusMulAut`.
- The affine toral automorphism group
  `AffTorus := Multiplicative Torus2 ⋊[glTorusMulAut] GL (Fin 2) ℤ`, with constructor `mkAff`,
  projections `affLinear` and `affTrans`, group multiplication and inversion formulas, and
  conjugation identities.
- The faithful action of `AffTorus` on `Torus2` by homeomorphisms (`affineTorusMap`,
  `affineTorusHomeomorph`, `affTorus_faithful`).
- The classification of `GL (Fin 2) ℤ` into elliptic (`IsElliptic`), parabolic (`IsParabolic`),
  and hyperbolic (`IsHyperbolic`, `IsDetOneHyperbolic`) matrices, together with determinant
  (`gl2_det_eq_one_or_neg_one`), eigenvalue-$1$, Cayley–Hamilton, and adjugate identities
  (`gl2_add_inv`).

## Main declarations

* `Papers.arxiv_2601_15827.Torus2`
* `Papers.arxiv_2601_15827.glTorusMulAut`, `Papers.arxiv_2601_15827.glAct`,
  `Papers.arxiv_2601_15827.matAct`
* `Papers.arxiv_2601_15827.AffTorus`, `Papers.arxiv_2601_15827.mkAff`,
  `Papers.arxiv_2601_15827.affLinear`, `Papers.arxiv_2601_15827.affTrans`
* `Papers.arxiv_2601_15827.affineTorusMap`, `Papers.arxiv_2601_15827.affineTorusHomeomorph`,
  `Papers.arxiv_2601_15827.affTorus_faithful`
* `Papers.arxiv_2601_15827.IsElliptic`, `Papers.arxiv_2601_15827.IsParabolic`,
  `Papers.arxiv_2601_15827.IsHyperbolic`, `Papers.arxiv_2601_15827.IsDetOneHyperbolic`,
  `Papers.arxiv_2601_15827.cRatio`, `Papers.arxiv_2601_15827.IsPaperElliptic`,
  `Papers.arxiv_2601_15827.IsPaperParabolic`, `Papers.arxiv_2601_15827.IsPaperHyperbolic`
* `Papers.arxiv_2601_15827.gl2_det_eq_one_or_neg_one`,
  `Papers.arxiv_2601_15827.gl2_cayley_hamilton`, `Papers.arxiv_2601_15827.gl2_add_inv`
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2601_15827

/-! ### The 2-torus and linear matrix actions -/

/-- The $2$-dimensional additive torus $\mathbb{T}^2 = (\mathbb{R}/\mathbb{Z})^2$. -/
abbrev Torus2 : Type := UnitAddTorus (Fin 2)

/-- Continuous additive action of an integer $2 \times 2$ matrix on `Torus2`, sending `x` to
`i ↦ ∑ j, M i j • x j`. -/
@[expose] def matAct (M : Matrix (Fin 2) (Fin 2) ℤ) (x : Torus2) : Torus2 :=
  Matrix.smulVecHom M UnitAddCircle x

/-- Definitional unfolding of `matAct`. -/
theorem matAct_def (M : Matrix (Fin 2) (Fin 2) ℤ) (x : Torus2) :
    matAct M x = Matrix.smulVecHom M UnitAddCircle x :=
  rfl

/-- Coordinatewise evaluation of `matAct`. -/
@[simp]
theorem matAct_apply (M : Matrix (Fin 2) (Fin 2) ℤ) (x : Torus2) (i : Fin 2) :
    matAct M x i = ∑ j, M i j • x j :=
  Matrix.smulVecHom_apply M UnitAddCircle x i

/-- The zero matrix sends every point of `Torus2` to `0`. -/
@[simp]
theorem matAct_zero (x : Torus2) : matAct 0 x = 0 := by
  ext i
  simp

/-- The identity matrix acts trivially on `Torus2`. -/
@[simp]
theorem matAct_one (x : Torus2) : matAct 1 x = x :=
  DFunLike.congr_fun (Matrix.smulVecHom_one UnitAddCircle) x

/-- Multiplication of integer matrices corresponds to composition of `matAct`. -/
@[simp]
theorem matAct_mul (M N : Matrix (Fin 2) (Fin 2) ℤ) (x : Torus2) :
    matAct (M * N) x = matAct M (matAct N x) :=
  DFunLike.congr_fun (Matrix.smulVecHom_mul N UnitAddCircle M) x

/-- `matAct M` preserves addition on `Torus2`. -/
@[simp]
theorem matAct_add (M : Matrix (Fin 2) (Fin 2) ℤ) (x y : Torus2) :
    matAct M (x + y) = matAct M x + matAct M y :=
  map_add (Matrix.smulVecHom M UnitAddCircle) x y

/-- `matAct M` preserves negation on `Torus2`. -/
@[simp]
theorem matAct_neg (M : Matrix (Fin 2) (Fin 2) ℤ) (x : Torus2) :
    matAct M (-x) = -matAct M x :=
  map_neg (Matrix.smulVecHom M UnitAddCircle) x

/-- `matAct M` preserves subtraction on `Torus2`. -/
@[simp]
theorem matAct_sub (M : Matrix (Fin 2) (Fin 2) ℤ) (x y : Torus2) :
    matAct M (x - y) = matAct M x - matAct M y :=
  map_sub (Matrix.smulVecHom M UnitAddCircle) x y

/-- `matAct M` maps `0` to `0`. -/
@[simp]
theorem matAct_map_zero (M : Matrix (Fin 2) (Fin 2) ℤ) :
    matAct M 0 = 0 :=
  map_zero (Matrix.smulVecHom M UnitAddCircle)

/-- Addition of integer matrices acts pointwise on `Torus2`. -/
theorem matAct_add_matrix (M N : Matrix (Fin 2) (Fin 2) ℤ) (x : Torus2) :
    matAct (M + N) x = matAct M x + matAct N x := by
  ext i
  simp [add_zsmul, Finset.sum_add_distrib]

/-- Negation of an integer matrix negates its action on `Torus2`. -/
theorem matAct_neg_matrix (M : Matrix (Fin 2) (Fin 2) ℤ) (x : Torus2) :
    matAct (-M) x = -matAct M x := by
  ext i
  simp [Finset.sum_neg_distrib]

/-- Subtraction of integer matrices acts by subtraction on `Torus2`. -/
theorem matAct_sub_matrix (M N : Matrix (Fin 2) (Fin 2) ℤ) (x : Torus2) :
    matAct (M - N) x = matAct M x - matAct N x := by
  rw [sub_eq_add_neg, matAct_add_matrix, matAct_neg_matrix, ← sub_eq_add_neg]

/-- `matAct` of a matrix in `GL (Fin 2) ℤ` agrees with `UnitAddTorus.glContinuousAddEquiv`. -/
theorem matAct_gl (A : GL (Fin 2) ℤ) (x : Torus2) :
    matAct A.val x = UnitAddTorus.glContinuousAddEquiv (Fin 2) A x := by
  ext i
  simp

/-- `matAct M` is continuous on `Torus2`. -/
@[continuity, fun_prop]
theorem matAct_continuous (M : Matrix (Fin 2) (Fin 2) ℤ) : Continuous (matAct M) :=
  map_continuous (Matrix.smulVecHom M UnitAddCircle)

/-- Topological additive group automorphism action of `GL (Fin 2) ℤ` on `Torus2`. -/
@[expose] def glAct (A : GL (Fin 2) ℤ) (x : Torus2) : Torus2 :=
  UnitAddTorus.glContinuousAddEquiv (Fin 2) A x

/-- Definitional unfolding of `glAct`. -/
theorem glAct_def (A : GL (Fin 2) ℤ) (x : Torus2) :
    glAct A x = UnitAddTorus.glContinuousAddEquiv (Fin 2) A x :=
  rfl

/-- `glAct A x` equals `matAct A.val x`. -/
theorem glAct_eq_matAct (A : GL (Fin 2) ℤ) (x : Torus2) :
    glAct A x = matAct A.val x :=
  (matAct_gl A x).symm

/-- `glAct 1` is the identity on `Torus2`. -/
@[simp]
theorem glAct_one (x : Torus2) : glAct 1 x = x := by
  simp [glAct]

/-- `glAct` turns matrix multiplication into composition. -/
@[simp]
theorem glAct_mul (A B : GL (Fin 2) ℤ) (x : Torus2) :
    glAct (A * B) x = glAct A (glAct B x) :=
  UnitAddTorus.glContinuousAddEquiv_mul_apply (Fin 2) A B x

/-- `glAct A⁻¹` is the left inverse of `glAct A`. -/
@[simp]
theorem glAct_inv_apply (A : GL (Fin 2) ℤ) (x : Torus2) :
    glAct A⁻¹ (glAct A x) = x := by
  rw [← glAct_mul, inv_mul_cancel, glAct_one]

/-- `glAct A⁻¹` is the right inverse of `glAct A`. -/
@[simp]
theorem glAct_apply_inv (A : GL (Fin 2) ℤ) (x : Torus2) :
    glAct A (glAct A⁻¹ x) = x := by
  rw [← glAct_mul, mul_inv_cancel, glAct_one]

/-- Group homomorphism `GL (Fin 2) ℤ →* MulAut (Multiplicative Torus2)` induced by
`UnitAddTorus.glContinuousAddAutHom (Fin 2)`. -/
@[expose] def glTorusMulAut : GL (Fin 2) ℤ →* MulAut (Multiplicative Torus2) where
  toFun A :=
    { toFun := fun x ↦
        Multiplicative.ofAdd
          (UnitAddTorus.glContinuousAddAutHom (Fin 2) A (Multiplicative.toAdd x))
      invFun := fun x ↦
        Multiplicative.ofAdd
          ((UnitAddTorus.glContinuousAddAutHom (Fin 2) A).symm (Multiplicative.toAdd x))
      left_inv := fun x ↦ by
        simp only [UnitAddTorus.glContinuousAddAutHom_apply, toAdd_ofAdd]
        rw [ContinuousAddEquiv.symm_apply_apply, ofAdd_toAdd]
      right_inv := fun x ↦ by
        simp only [UnitAddTorus.glContinuousAddAutHom_apply, toAdd_ofAdd]
        rw [ContinuousAddEquiv.apply_symm_apply, ofAdd_toAdd]
      map_mul' := fun x y ↦ by simp }
  map_one' := by
    apply MulEquiv.ext
    intro x
    change Multiplicative.ofAdd
        ((UnitAddTorus.glContinuousAddAutHom (Fin 2) 1) (Multiplicative.toAdd x)) = x
    simp
  map_mul' A B := by
    apply MulEquiv.ext
    intro x
    change Multiplicative.ofAdd
        ((UnitAddTorus.glContinuousAddAutHom (Fin 2) (A * B)) (Multiplicative.toAdd x)) =
      Multiplicative.ofAdd
        ((UnitAddTorus.glContinuousAddAutHom (Fin 2) A)
          ((UnitAddTorus.glContinuousAddAutHom (Fin 2) B) (Multiplicative.toAdd x)))
    simp [UnitAddTorus.glContinuousAddEquiv_mul_apply]

/-- Definitional evaluation of `glTorusMulAut A` on `Multiplicative.ofAdd a`. -/
@[simp]
theorem glTorusMulAut_apply_ofAdd (A : GL (Fin 2) ℤ) (a : Torus2) :
    glTorusMulAut A (Multiplicative.ofAdd a) =
      Multiplicative.ofAdd (UnitAddTorus.glContinuousAddEquiv (Fin 2) A a) := by
  change Multiplicative.ofAdd ((UnitAddTorus.glContinuousAddAutHom (Fin 2) A) a) = _
  simp

/-- Evaluation of `(glTorusMulAut A).symm` on `Multiplicative.ofAdd a`. -/
@[simp]
theorem glTorusMulAut_symm_apply_ofAdd (A : GL (Fin 2) ℤ) (a : Torus2) :
    (glTorusMulAut A).symm (Multiplicative.ofAdd a) =
      Multiplicative.ofAdd ((UnitAddTorus.glContinuousAddEquiv (Fin 2) A).symm a) := by
  change Multiplicative.ofAdd ((UnitAddTorus.glContinuousAddAutHom (Fin 2) A).symm a) = _
  simp

/-- Additive evaluation of `glTorusMulAut A x`. -/
@[simp]
theorem toAdd_glTorusMulAut (A : GL (Fin 2) ℤ) (x : Multiplicative Torus2) :
    Multiplicative.toAdd (glTorusMulAut A x) =
      UnitAddTorus.glContinuousAddEquiv (Fin 2) A (Multiplicative.toAdd x) := by
  change (UnitAddTorus.glContinuousAddAutHom (Fin 2) A) (Multiplicative.toAdd x) = _
  simp

/-- Pointwise evaluation of `glTorusMulAut A x`. -/
theorem glTorusMulAut_apply (A : GL (Fin 2) ℤ) (x : Multiplicative Torus2) :
    glTorusMulAut A x =
      Multiplicative.ofAdd
        (UnitAddTorus.glContinuousAddEquiv (Fin 2) A (Multiplicative.toAdd x)) := by
  change Multiplicative.ofAdd
      ((UnitAddTorus.glContinuousAddAutHom (Fin 2) A) (Multiplicative.toAdd x)) = _
  simp

/-! ### The affine toral automorphism group `AffTorus` -/

/-- The affine toral automorphism group
$\mathrm{Aff}(\mathbb{T}^2) = GL(2, \mathbb{Z}) \ltimes \mathbb{T}^2$,
modeled as `Multiplicative Torus2 ⋊[glTorusMulAut] GL (Fin 2) ℤ`. -/
abbrev AffTorus : Type := Multiplicative Torus2 ⋊[glTorusMulAut] GL (Fin 2) ℤ

/-- Construct an affine toral automorphism `(A, a)` from its linear part `A : GL (Fin 2) ℤ` and
translation part `a : Torus2`. -/
@[expose] def mkAff (A : GL (Fin 2) ℤ) (a : Torus2) : AffTorus :=
  ⟨Multiplicative.ofAdd a, A⟩

/-- The linear part `A ∈ GL (Fin 2) ℤ` of an element `g : AffTorus`. -/
@[expose] def affLinear (g : AffTorus) : GL (Fin 2) ℤ :=
  g.right

/-- The translation part `a ∈ Torus2` of an element `g : AffTorus`. -/
@[expose] def affTrans (g : AffTorus) : Torus2 :=
  Multiplicative.toAdd g.left

/-- Definitional unfolding of `mkAff`. -/
theorem mkAff_def (A : GL (Fin 2) ℤ) (a : Torus2) :
    mkAff A a = ⟨Multiplicative.ofAdd a, A⟩ :=
  rfl

/-- Definitional unfolding of `affLinear`. -/
theorem affLinear_def (g : AffTorus) : affLinear g = g.right :=
  rfl

/-- Definitional unfolding of `affTrans`. -/
theorem affTrans_def (g : AffTorus) : affTrans g = Multiplicative.toAdd g.left :=
  rfl

/-- Extensionality for `AffTorus` in terms of `affLinear` and `affTrans`. -/
@[scoped ext]
theorem affTorus_ext {g h : AffTorus}
    (hL : affLinear g = affLinear h) (hT : affTrans g = affTrans h) : g = h :=
  SemidirectProduct.ext (Multiplicative.toAdd.injective hT) hL

/-- Linear part of `mkAff A a` is `A`. -/
@[simp]
theorem affLinear_mkAff (A : GL (Fin 2) ℤ) (a : Torus2) :
    affLinear (mkAff A a) = A :=
  rfl

/-- Translation part of `mkAff A a` is `a`. -/
@[simp]
theorem affTrans_mkAff (A : GL (Fin 2) ℤ) (a : Torus2) :
    affTrans (mkAff A a) = a :=
  rfl

/-- Reconstructing `g : AffTorus` from `affLinear g` and `affTrans g`. -/
@[simp]
theorem mkAff_affLinear_affTrans (g : AffTorus) :
    mkAff (affLinear g) (affTrans g) = g :=
  rfl

/-- Linear part of the identity element in `AffTorus`. -/
@[simp]
theorem affLinear_one : affLinear (1 : AffTorus) = 1 :=
  rfl

/-- Translation part of the identity element in `AffTorus`. -/
@[simp]
theorem affTrans_one : affTrans (1 : AffTorus) = 0 :=
  rfl

/-- Linear part of a product in `AffTorus`. -/
@[simp]
theorem affLinear_mul (g h : AffTorus) :
    affLinear (g * h) = affLinear g * affLinear h :=
  rfl

/-- Translation part of a product in `AffTorus`. -/
@[simp]
theorem affTrans_mul (g h : AffTorus) :
    affTrans (g * h) = matAct (affLinear g).val (affTrans h) + affTrans g := by
  change Multiplicative.toAdd (g.left * glTorusMulAut g.right h.left) = _
  rw [toAdd_mul, toAdd_glTorusMulAut, ← matAct_gl, add_comm]
  rfl

/-- Linear part of an inverse in `AffTorus`. -/
@[simp]
theorem affLinear_inv (g : AffTorus) :
    affLinear g⁻¹ = (affLinear g)⁻¹ :=
  rfl

/-- Translation part of an inverse in `AffTorus`. -/
@[simp]
theorem affTrans_inv (g : AffTorus) :
    affTrans g⁻¹ = -matAct (affLinear g)⁻¹.val (affTrans g) := by
  change Multiplicative.toAdd (glTorusMulAut g.right⁻¹ g.left⁻¹) = _
  rw [toAdd_glTorusMulAut, toAdd_inv, ← matAct_gl, matAct_neg]
  rfl

/-- The identity element of `AffTorus` is `mkAff 1 0`. -/
@[simp]
theorem mkAff_one : mkAff 1 0 = 1 :=
  rfl

/-- Group multiplication formula in `AffTorus`: `(A, a) * (B, b) = (A * B, A b + a)`. -/
@[simp]
theorem mkAff_mul (A B : GL (Fin 2) ℤ) (a b : Torus2) :
    mkAff A a * mkAff B b = mkAff (A * B) (matAct A.val b + a) := by
  ext <;> simp

/-- Group inversion formula in `AffTorus`: `(A, a)⁻¹ = (A⁻¹, -A⁻¹ a)`. -/
@[simp]
theorem mkAff_inv (A : GL (Fin 2) ℤ) (a : Torus2) :
    (mkAff A a)⁻¹ = mkAff A⁻¹ (-matAct A⁻¹.val a) := by
  ext <;> simp

/-- Conjugation formula `(R, r)(A, a)(R, r)⁻¹` in `AffTorus`. -/
theorem conj_mkAff (R A : GL (Fin 2) ℤ) (r a : Torus2) :
    mkAff R r * mkAff A a * (mkAff R r)⁻¹ =
      mkAff (R * A * R⁻¹) (-(matAct (R * A * R⁻¹).val r) + matAct R.val a + r) := by
  apply affTorus_ext
  · simp [mul_assoc]
  · simp only [affTrans_mul, affLinear_mul, affLinear_mkAff, affTrans_mkAff, affTrans_inv,
      matAct_neg]
    simp_rw [Units.val_mul, matAct_mul]
    abel

/-- Conjugation formula `(B, b)⁻¹(A, a)(B, b)` in `AffTorus`. -/
theorem inv_conj_mkAff (B A : GL (Fin 2) ℤ) (b a : Torus2) :
    (mkAff B b)⁻¹ * mkAff A a * mkAff B b =
      mkAff (B⁻¹ * A * B) (matAct B⁻¹.val (matAct A.val b + a) - matAct B⁻¹.val b) := by
  apply affTorus_ext
  · simp [mul_assoc]
  · simp only [affTrans_mul, affLinear_mul, affLinear_inv, affLinear_mkAff, affTrans_mkAff,
      affTrans_inv, matAct_add]
    rw [Units.val_mul, matAct_mul]
    abel

/-! ### Action of `AffTorus` on `Torus2` by homeomorphisms -/

/-- The affine toral map $f_{A, a}(x) = A x + a \pmod{\mathbb{Z}^2}$ on `Torus2` induced by
`g : AffTorus`. -/
@[expose] def affineTorusMap (g : AffTorus) (x : Torus2) : Torus2 :=
  matAct g.right.val x + Multiplicative.toAdd g.left

/-- Definitional unfolding of `affineTorusMap`. -/
theorem affineTorusMap_def (g : AffTorus) (x : Torus2) :
    affineTorusMap g x = matAct g.right.val x + Multiplicative.toAdd g.left :=
  rfl

/-- Evaluation of `affineTorusMap` on `mkAff A a`. -/
@[simp]
theorem affineTorusMap_mkAff (A : GL (Fin 2) ℤ) (a x : Torus2) :
    affineTorusMap (mkAff A a) x = matAct A.val x + a :=
  rfl

/-- The identity element of `AffTorus` acts as the identity map on `Torus2`. -/
@[simp]
theorem affineTorusMap_one (x : Torus2) :
    affineTorusMap 1 x = x := by
  simp [affineTorusMap]

/-- Multiplication in `AffTorus` corresponds to composition of affine toral maps. -/
@[simp]
theorem affineTorusMap_mul (g h : AffTorus) (x : Torus2) :
    affineTorusMap (g * h) x = affineTorusMap g (affineTorusMap h x) := by
  change matAct (affLinear (g * h)).val x + affTrans (g * h) =
    matAct (affLinear g).val (matAct (affLinear h).val x + affTrans h) + affTrans g
  rw [affLinear_mul, Units.val_mul, matAct_mul, affTrans_mul, matAct_add]
  abel

/-- Left inverse property of `affineTorusMap g⁻¹`. -/
@[simp]
theorem affineTorusMap_inv_apply (g : AffTorus) (x : Torus2) :
    affineTorusMap g⁻¹ (affineTorusMap g x) = x := by
  rw [← affineTorusMap_mul, inv_mul_cancel, affineTorusMap_one]

/-- Right inverse property of `affineTorusMap g⁻¹`. -/
@[simp]
theorem affineTorusMap_apply_inv (g : AffTorus) (x : Torus2) :
    affineTorusMap g (affineTorusMap g⁻¹ x) = x := by
  rw [← affineTorusMap_mul, mul_inv_cancel, affineTorusMap_one]

/-- Explicit formula for `affineTorusMap g⁻¹`. -/
theorem affineTorusMap_inv (g : AffTorus) (x : Torus2) :
    affineTorusMap g⁻¹ x = matAct g.right⁻¹.val x - matAct g.right⁻¹.val (affTrans g) := by
  change matAct (affLinear g⁻¹).val x + affTrans g⁻¹ = _
  rw [affLinear_inv, affTrans_inv, sub_eq_add_neg]
  rfl

/-- Continuity of `affineTorusMap g`. -/
@[continuity, fun_prop]
theorem continuous_affineTorusMap (g : AffTorus) : Continuous (affineTorusMap g) :=
  (matAct_continuous g.right.val).add continuous_const

/-- The affine toral map `affineTorusMap g` bundled as a homeomorphism `Torus2 ≃ₜ Torus2`. -/
@[expose] def affineTorusHomeomorph (g : AffTorus) : Torus2 ≃ₜ Torus2 where
  toFun := affineTorusMap g
  invFun := affineTorusMap g⁻¹
  left_inv := affineTorusMap_inv_apply g
  right_inv := affineTorusMap_apply_inv g
  continuous_toFun := continuous_affineTorusMap g
  continuous_invFun := continuous_affineTorusMap g⁻¹

/-- Underlying function of `affineTorusHomeomorph g` is `affineTorusMap g`. -/
@[simp]
theorem affineTorusHomeomorph_apply (g : AffTorus) (x : Torus2) :
    affineTorusHomeomorph g x = affineTorusMap g x :=
  rfl

/-- The identity element gives `Homeomorph.refl Torus2`. -/
@[simp]
theorem affineTorusHomeomorph_one :
    affineTorusHomeomorph 1 = Homeomorph.refl Torus2 := by
  ext x
  simp

/-- Multiplication in `AffTorus` corresponds to composition of homeomorphisms on `Torus2`. -/
@[simp]
theorem affineTorusHomeomorph_mul (g h : AffTorus) :
    affineTorusHomeomorph (g * h) =
      (affineTorusHomeomorph h).trans (affineTorusHomeomorph g) := by
  ext x
  simp

/-- The inverse homeomorphism of `affineTorusHomeomorph g` is `affineTorusHomeomorph g⁻¹`. -/
@[simp]
theorem affineTorusHomeomorph_symm (g : AffTorus) :
    (affineTorusHomeomorph g).symm = affineTorusHomeomorph g⁻¹ := by
  ext x
  rfl

/-- Faithfulness of the affine action: `affineTorusMap g = affineTorusMap h` implies `g = h`. -/
theorem affTorus_faithful {g h : AffTorus} (hgh : affineTorusMap g = affineTorusMap h) :
    g = h := by
  have hT : affTrans g = affTrans h := by
    have h0 := congr_fun hgh 0
    simpa [affineTorusMap, affTrans] using h0
  have hL : affLinear g = affLinear h := by
    apply UnitAddTorus.glContinuousAddEquiv_injective (Fin 2)
    ext x i
    have hx := congr_fun hgh x
    have hmat : matAct g.right.val x = matAct h.right.val x := by
      rw [affineTorusMap, affineTorusMap] at hx
      change matAct g.right.val x + affTrans g = matAct h.right.val x + affTrans h at hx
      rw [hT] at hx
      exact add_right_cancel hx
    have hmat_i := congr_fun hmat i
    simpa [matAct_gl, affLinear] using hmat_i
  exact affTorus_ext hL hT

/-- `affineTorusMap` is injective as a map from `AffTorus` to `Torus2 → Torus2`. -/
theorem affineTorusMap_injective : Function.Injective affineTorusMap :=
  fun _ _ h ↦ affTorus_faithful h

/-- Equality of affine toral maps is equivalent to equality in `AffTorus`. -/
@[simp]
theorem affineTorusMap_inj {g h : AffTorus} :
    affineTorusMap g = affineTorusMap h ↔ g = h :=
  affineTorusMap_injective.eq_iff

/-- `affineTorusHomeomorph` is injective. -/
theorem affineTorusHomeomorph_injective : Function.Injective affineTorusHomeomorph := by
  intro g h hgh
  apply affTorus_faithful
  funext x
  exact DFunLike.congr_fun hgh x

/-- Equality of affine toral homeomorphisms is equivalent to equality in `AffTorus`. -/
@[simp]
theorem affineTorusHomeomorph_inj {g h : AffTorus} :
    affineTorusHomeomorph g = affineTorusHomeomorph h ↔ g = h :=
  affineTorusHomeomorph_injective.eq_iff

/-! ### Classification of `GL (Fin 2) ℤ` and matrix identities -/

/-- A matrix `A ∈ GL (Fin 2) ℤ` is elliptic if `0 ≤ tr(A)^2 < 4 det(A)`, expressed via Mathlib's
canonical `Matrix.GeneralLinearGroup.IsElliptic`. -/
abbrev IsElliptic (A : GL (Fin 2) ℤ) : Prop :=
  Matrix.GeneralLinearGroup.IsElliptic A

/-- A matrix `A ∈ GL (Fin 2) ℤ` is parabolic if `tr(A)^2 = 4 det(A)`. Following Section 2 of
`arXiv:2601.15827v2`, this includes `±1` alongside non-scalar parabolic matrices
(`Matrix.GeneralLinearGroup.IsParabolic`). -/
@[expose] def IsParabolic (A : GL (Fin 2) ℤ) : Prop :=
  A.val.trace ^ 2 = 4 * A.val.det

/-- A matrix `A ∈ GL (Fin 2) ℤ` is hyperbolic if it is neither elliptic nor parabolic, expressed
via Mathlib's canonical `Matrix.GeneralLinearGroup.IsHyperbolic`. -/
abbrev IsHyperbolic (A : GL (Fin 2) ℤ) : Prop :=
  Matrix.GeneralLinearGroup.IsHyperbolic A

/-- A matrix `A ∈ GL (Fin 2) ℤ` is determinant-one hyperbolic if `det(A) = 1` and `4 < tr(A)^2`. -/
@[expose] def IsDetOneHyperbolic (A : GL (Fin 2) ℤ) : Prop :=
  A.val.det = 1 ∧ 4 < A.val.trace ^ 2

/-- Trace-determinant characterization of `IsElliptic` matching Section 2 of
`arXiv:2601.15827v2`. -/
theorem isElliptic_def (A : GL (Fin 2) ℤ) :
    IsElliptic A ↔ 0 ≤ A.val.trace ^ 2 ∧ A.val.trace ^ 2 < 4 * A.val.det := by
  change A.val.discr < 0 ↔ _
  rw [Matrix.discr_fin_two]
  have hsq : 0 ≤ A.val.trace ^ 2 := sq_nonneg _
  omega

/-- Definitional unfolding of `IsParabolic`. -/
theorem isParabolic_def (A : GL (Fin 2) ℤ) :
    IsParabolic A ↔ A.val.trace ^ 2 = 4 * A.val.det :=
  Iff.rfl

/-- Trichotomy characterization of `IsHyperbolic` matching Section 2 of `arXiv:2601.15827v2`. -/
theorem isHyperbolic_def (A : GL (Fin 2) ℤ) :
    IsHyperbolic A ↔ ¬ IsElliptic A ∧ ¬ IsParabolic A := by
  rw [isElliptic_def, isParabolic_def]
  change 0 < A.val.discr ↔ _
  rw [Matrix.discr_fin_two]
  have hsq : 0 ≤ A.val.trace ^ 2 := sq_nonneg _
  omega

/-- Relation between the paper's `IsParabolic` (`tr(A)^2 = 4 det(A)`) and Mathlib's non-scalar
`Matrix.GeneralLinearGroup.IsParabolic`. -/
theorem isParabolic_iff_mathlib (A : GL (Fin 2) ℤ) :
    IsParabolic A ↔ Matrix.GeneralLinearGroup.IsParabolic A ∨ A = 1 ∨ A = -1 := by
  rw [isParabolic_def]
  change _ ↔ (A.val ∉ Set.range (Matrix.scalar (Fin 2)) ∧ A.val.discr = 0) ∨ A = 1 ∨ A = -1
  rw [Matrix.discr_fin_two]
  constructor
  · intro h
    by_cases hsc : A.val ∈ Set.range (Matrix.scalar (Fin 2))
    · right
      obtain ⟨s, hs⟩ := hsc
      have hdet : A.val.det = s ^ 2 := by
        have h1 : A.val.det = (Matrix.scalar (Fin 2) s).det := congrArg Matrix.det hs.symm
        rw [h1, Matrix.scalar_apply]
        simp [Matrix.det_diagonal, sq]
      have hdet1 : A.val.det = 1 ∨ A.val.det = -1 :=
        Int.isUnit_iff.mp (Matrix.GeneralLinearGroup.det A).isUnit
      have hs2 : s ^ 2 = 1 := by rcases hdet1 with hd | hd <;> nlinarith [sq_nonneg s]
      rcases mul_eq_zero.mp (by linarith : (s - 1) * (s + 1) = 0) with h1 | h1
      · left; ext i j
        have hij := congrFun (congrFun hs i) j
        rw [show s = 1 by omega] at hij
        fin_cases i <;> fin_cases j <;> simpa [Matrix.scalar_apply] using hij.symm
      · right; ext i j
        have hij := congrFun (congrFun hs i) j
        rw [show s = -1 by omega] at hij
        fin_cases i <;> fin_cases j <;> simpa [Matrix.scalar_apply] using hij.symm
    · exact Or.inl ⟨hsc, by omega⟩
  · rintro (⟨_, hd⟩ | rfl | rfl)
    · omega
    · simp
    · simp [Matrix.det_fin_two]

/-- A matrix `A ∈ GL (Fin 2) ℤ` is not hyperbolic if and only if it is elliptic or parabolic
(Section 2 of `arXiv:2601.15827v2`). -/
theorem not_isHyperbolic_iff (A : GL (Fin 2) ℤ) :
    ¬ IsHyperbolic A ↔ IsElliptic A ∨ IsParabolic A := by
  rw [isHyperbolic_def]
  tauto

/-- Definitional unfolding of `IsDetOneHyperbolic`. -/
theorem isDetOneHyperbolic_def (A : GL (Fin 2) ℤ) :
    IsDetOneHyperbolic A ↔ A.val.det = 1 ∧ 4 < A.val.trace ^ 2 :=
  Iff.rfl

/-- Every matrix in `GL (Fin 2) ℤ` has determinant `1` or `-1`. -/
theorem gl2_det_eq_one_or_neg_one (A : GL (Fin 2) ℤ) :
    A.val.det = 1 ∨ A.val.det = -1 :=
  Int.isUnit_iff.mp (Matrix.GeneralLinearGroup.det A).isUnit

/-- Characterization of elliptic matrices in `GL (Fin 2) ℤ`: `det(A) = 1` and `|tr(A)| ≤ 1`. -/
theorem isElliptic_iff (A : GL (Fin 2) ℤ) :
    IsElliptic A ↔ A.val.det = 1 ∧ |A.val.trace| ≤ 1 := by
  rw [isElliptic_def]
  rcases gl2_det_eq_one_or_neg_one A with hdet | hdet
  · rw [hdet]
    constructor
    · rintro ⟨_, hlt⟩
      refine ⟨rfl, ?_⟩
      have hlt2 : |A.val.trace| < 2 := by nlinarith [sq_abs A.val.trace]
      omega
    · rintro ⟨_, habs⟩
      refine ⟨sq_nonneg _, ?_⟩
      have hsq : A.val.trace ^ 2 ≤ 1 := by
        nlinarith [sq_abs A.val.trace, abs_nonneg A.val.trace]
      omega
  · rw [hdet]
    constructor
    · rintro ⟨h0, hlt⟩
      omega
    · rintro ⟨h1, _⟩
      omega

/-- Characterization of parabolic matrices in `GL (Fin 2) ℤ`: `det(A) = 1` and `tr(A) = ±2`. -/
theorem isParabolic_iff (A : GL (Fin 2) ℤ) :
    IsParabolic A ↔ A.val.det = 1 ∧ (A.val.trace = 2 ∨ A.val.trace = -2) := by
  rw [isParabolic_def]
  rcases gl2_det_eq_one_or_neg_one A with hdet | hdet
  · rw [hdet]
    constructor
    · intro hsq
      refine ⟨rfl, ?_⟩
      have hfac : (A.val.trace - 2) * (A.val.trace + 2) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h | h <;> omega
    · rintro ⟨_, htr | htr⟩ <;> rw [htr] <;> norm_num
  · rw [hdet]
    constructor
    · intro hsq
      nlinarith [sq_nonneg A.val.trace]
    · rintro ⟨h1, _⟩
      omega

/-- Characterization of hyperbolic matrices in `GL (Fin 2) ℤ`: either `det(A) = -1`, or
`det(A) = 1` and `4 < tr(A)^2`. -/
theorem isHyperbolic_iff (A : GL (Fin 2) ℤ) :
    IsHyperbolic A ↔ A.val.det = -1 ∨ (A.val.det = 1 ∧ 4 < A.val.trace ^ 2) := by
  rw [isHyperbolic_def, isElliptic_def, isParabolic_def]
  rcases gl2_det_eq_one_or_neg_one A with hdet | hdet
  · rw [hdet]
    have hnonneg : 0 ≤ A.val.trace ^ 2 := sq_nonneg _
    omega
  · rw [hdet]
    have hnonneg : 0 ≤ A.val.trace ^ 2 := sq_nonneg _
    omega

/-- A determinant-one hyperbolic matrix is hyperbolic. -/
theorem IsDetOneHyperbolic.isHyperbolic {A : GL (Fin 2) ℤ} (h : IsDetOneHyperbolic A) :
    IsHyperbolic A :=
  (isHyperbolic_iff A).mpr (Or.inr h)

/-- Negation preserves `IsElliptic` in `GL (Fin 2) ℤ`. -/
theorem isElliptic_neg_iff (A : GL (Fin 2) ℤ) : IsElliptic (-A) ↔ IsElliptic A := by
  rw [isElliptic_def, isElliptic_def, Units.val_neg, Matrix.trace_neg, Matrix.det_neg,
    Fintype.card_fin]
  simp

/-- Negation preserves `IsParabolic` in `GL (Fin 2) ℤ`. -/
theorem isParabolic_neg_iff (A : GL (Fin 2) ℤ) : IsParabolic (-A) ↔ IsParabolic A := by
  rw [isParabolic_def, isParabolic_def, Units.val_neg, Matrix.trace_neg, Matrix.det_neg,
    Fintype.card_fin]
  simp

/-- Negation preserves `IsHyperbolic` in `GL (Fin 2) ℤ`. -/
theorem isHyperbolic_neg_iff (A : GL (Fin 2) ℤ) : IsHyperbolic (-A) ↔ IsHyperbolic A := by
  rw [isHyperbolic_def, isHyperbolic_def, isElliptic_neg_iff, isParabolic_neg_iff]

/-- Conjugation in `GL (Fin 2) ℤ` preserves `IsHyperbolic`. -/
theorem isHyperbolic_conj_iff (C A : GL (Fin 2) ℤ) :
    IsHyperbolic (C * A * C⁻¹) ↔ IsHyperbolic A := by
  have hdet : (C * A * C⁻¹).val.det = A.val.det := by
    rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
      ← Matrix.det_mul, C.mul_inv, Matrix.det_one, one_mul]
  have htr : (C * A * C⁻¹).val.trace = A.val.trace := by
    rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle, C.inv_mul, Matrix.one_mul]
  rw [isHyperbolic_def, isHyperbolic_def, isElliptic_def, isElliptic_def, isParabolic_def,
    isParabolic_def, hdet, htr]

/-- Determinant of `A - I` in terms of `det(A)` and `tr(A)`. -/
theorem det_sub_one_eq (A : GL (Fin 2) ℤ) :
    (A.val - 1).det = A.val.det - A.val.trace + 1 := by
  rw [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp
  ring

/-- A determinant-one hyperbolic matrix in `GL (Fin 2) ℤ` does not have `1` as an eigenvalue. -/
theorem IsDetOneHyperbolic.det_one_sub_ne_zero {A : GL (Fin 2) ℤ} (h : IsDetOneHyperbolic A) :
    (A.val - 1).det ≠ 0 := by
  rw [det_sub_one_eq, h.1]
  intro h0
  have htr : A.val.trace = 2 := by omega
  have hsq : A.val.trace ^ 2 = 4 := by rw [htr]; norm_num
  have hlt := h.2
  omega

/-- An elliptic matrix in `GL (Fin 2) ℤ` does not have `1` as an eigenvalue. -/
theorem IsElliptic.det_one_sub_ne_zero {A : GL (Fin 2) ℤ} (h : IsElliptic A) :
    (A.val - 1).det ≠ 0 := by
  obtain ⟨hdet, habs⟩ := (isElliptic_iff A).mp h
  rw [det_sub_one_eq, hdet]
  have hle : A.val.trace ≤ 1 := (abs_le.mp habs).2
  omega

/-- `1` is a real eigenvalue of `A ∈ GL (Fin 2) ℤ` if and only if `det(A - I) = 0`. -/
theorem one_eigenvalue_iff_det_sub_one_eq_zero (A : GL (Fin 2) ℤ) :
    (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ (A.val.map Int.cast) *ᵥ v = v) ↔ (A.val - 1).det = 0 := by
  have hsub : ∀ v : Fin 2 → ℝ,
      (A.val.map (Int.cast : ℤ → ℝ) - 1) *ᵥ v = 0 ↔
        (A.val.map (Int.cast : ℤ → ℝ)) *ᵥ v = v := fun v ↦ by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
  simp_rw [← hsub, Matrix.exists_mulVec_eq_zero_iff]
  have hmap : A.val.map (Int.cast : ℤ → ℝ) - 1 =
      (Int.castRingHom ℝ).mapMatrix (A.val - 1) := by
    ext i j
    simp [Matrix.one_apply]
  rw [hmap, ← RingHom.map_det]
  exact Int.cast_eq_zero

/-- `1` is an integer eigenvalue of `A ∈ GL (Fin 2) ℤ` if and only if `det(A - I) = 0`. -/
theorem one_eigenvalue_int_iff_det_sub_one_eq_zero (A : GL (Fin 2) ℤ) :
    (∃ v : Fin 2 → ℤ, v ≠ 0 ∧ A.val *ᵥ v = v) ↔ (A.val - 1).det = 0 := by
  have hsub : ∀ v : Fin 2 → ℤ, (A.val - 1) *ᵥ v = 0 ↔ A.val *ᵥ v = v := fun v ↦ by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
  simp_rw [← hsub]
  exact Matrix.exists_mulVec_eq_zero_iff

/-- Cayley–Hamilton identity for `A ∈ GL (Fin 2) ℤ`: `A^2 - tr(A) A + det(A) I = 0`. -/
theorem gl2_cayley_hamilton (A : GL (Fin 2) ℤ) :
    A.val ^ 2 - A.val.trace • A.val + A.val.det • 1 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sq,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two,
      Matrix.one_apply, Matrix.zero_apply] <;>
    norm_num <;>
    ring

/-- Sum of `A` and `det(A) • A⁻¹` equals `tr(A) • 1` for `A ∈ GL (Fin 2) ℤ`. -/
theorem gl2_add_det_mul_inv (A : GL (Fin 2) ℤ) :
    A.val + A.val.det • (A⁻¹).val = A.val.trace • 1 := by
  have hadj : A.val.det • (A⁻¹).val = A.val.adjugate := by
    have hmul : A.val * A.val.adjugate = A.val.det • (1 : Matrix (Fin 2) (Fin 2) ℤ) :=
      Matrix.mul_adjugate A.val
    have hleft := congrArg (fun M ↦ (A⁻¹).val * M) hmul
    rw [← Matrix.mul_assoc, A.inv_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at hleft
    exact hleft.symm
  rw [hadj, Matrix.adjugate_fin_two, Matrix.trace_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [add_comm]

/-- For `A ∈ GL (Fin 2) ℤ` with `det(A) = 1`, `A + A⁻¹ = tr(A) • 1`. -/
theorem gl2_add_inv {A : GL (Fin 2) ℤ} (hdet : A.val.det = 1) :
    A.val + (A⁻¹).val = A.val.trace • 1 := by
  simpa [hdet] using gl2_add_det_mul_inv A

/-! ### Canonical quotient `ℝ² →+ Torus2` and standard parabolic shear -/

/-- Canonical quotient homomorphism `(Fin 2 → ℝ) →+ Torus2` reducing coordinates modulo `ℤ`. -/
@[expose] def toTorus2 : (Fin 2 → ℝ) →+ Torus2 where
  toFun v i := (v i : UnitAddCircle)
  map_zero' := by ext; simp
  map_add' u v := by ext i; simp

/-- Definitional unfolding of `toTorus2`. -/
theorem toTorus2_def (v : Fin 2 → ℝ) : toTorus2 v = fun i ↦ (v i : UnitAddCircle) :=
  rfl

/-- Coordinatewise evaluation of `toTorus2`. -/
@[simp]
theorem toTorus2_apply (v : Fin 2 → ℝ) (i : Fin 2) :
    toTorus2 v i = (v i : UnitAddCircle) :=
  rfl

/-- `toTorus2` is surjective. -/
theorem toTorus2_surjective : Function.Surjective toTorus2 :=
  TauCeti.UnitAddTorus.surjective_coe

/-- `toTorus2` is an open quotient map. -/
theorem toTorus2_isOpenQuotientMap : IsOpenQuotientMap toTorus2 :=
  TauCeti.UnitAddTorus.isOpenQuotientMap_coe

/-- Kernel characterization for `toTorus2`: `toTorus2 v = 0` iff `v` has integer coordinates. -/
theorem toTorus2_eq_zero_iff (v : Fin 2 → ℝ) :
    toTorus2 v = 0 ↔ ∃ k : Fin 2 → ℤ, v = fun i ↦ (k i : ℝ) := by
  have h0 : (0 : Torus2) = fun _ : Fin 2 ↦ ((0 : ℝ) : UnitAddCircle) := by
    ext; simp
  rw [h0]
  change (fun i ↦ (v i : UnitAddCircle)) = (fun _ : Fin 2 ↦ ((0 : ℝ) : UnitAddCircle)) ↔ _
  rw [TauCeti.UnitAddTorus.coe_eq_coe_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨-m, funext fun i ↦ ?_⟩
    have hi := congrFun hm i
    simp only [Pi.add_apply, Pi.neg_apply, Int.cast_neg] at hi ⊢
    linarith
  · rintro ⟨k, rfl⟩
    refine ⟨-k, funext fun i ↦ ?_⟩
    simp

/-- Integer vectors map to `0` under `toTorus2`. -/
theorem toTorus2_int (k : Fin 2 → ℤ) : toTorus2 (fun i ↦ (k i : ℝ)) = 0 :=
  (toTorus2_eq_zero_iff _).mpr ⟨k, rfl⟩

/-- Equivariance of `toTorus2` with respect to integer matrix action. -/
theorem matAct_toTorus2 (M : Matrix (Fin 2) (Fin 2) ℤ) (v : Fin 2 → ℝ) :
    matAct M (toTorus2 v) = toTorus2 ((M.map (Int.cast : ℤ → ℝ)) *ᵥ v) := by
  have hsum : ∀ f : Fin 2 → ℝ,
      ((∑ j : Fin 2, f j : ℝ) : UnitAddCircle) = ∑ j : Fin 2, (f j : UnitAddCircle) :=
    fun f ↦ map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) f Finset.univ
  ext i
  simp only [matAct_apply, toTorus2_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
  simp_rw [← AddCircle.coe_zsmul, zsmul_eq_mul]
  exact (hsum _).symm

/-- Casting an integer matrix with nonzero determinant to `ℝ` preserves nonzero determinant. -/
theorem det_map_intCast_ne_zero {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : M.det ≠ 0) :
    (M.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
  have hmap : M.map (Int.cast : ℤ → ℝ) = (Int.castRingHom ℝ).mapMatrix M := rfl
  rw [hmap, ← RingHom.map_det, Int.coe_castRingHom]
  dsimp only
  exact_mod_cast hM

/-- The standard parabolic shear matrix `!![1, 1; 0, 1]` in `GL (Fin 2) ℤ`. -/
@[expose] def shearMat : GL (Fin 2) ℤ where
  val := !![1, 1; 0, 1]
  inv := !![1, -1; 0, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Definitional unfolding of `shearMat`. -/
theorem shearMat_def : shearMat.val = !![1, 1; 0, 1] :=
  rfl

/-- Underlying matrix of `shearMat`. -/
@[simp]
theorem shearMat_val : shearMat.val = !![1, 1; 0, 1] :=
  rfl

/-- `shearMat` has determinant `1`. -/
theorem shearMat_det : shearMat.val.det = 1 := by
  simp [Matrix.det_fin_two]

/-- `shearMat` is parabolic (`tr = 2`, `det = 1`). -/
theorem shearMat_isParabolic : IsParabolic shearMat := by
  rw [isParabolic_iff]
  refine ⟨shearMat_det, Or.inl ?_⟩
  simp [Matrix.trace_fin_two]

/-- `shearMat` has `1` as an eigenvalue (`(shearMat.val - 1).det = 0`). -/
theorem shearMat_sub_one_det : (shearMat.val - 1).det = 0 := by
  rw [det_sub_one_eq, shearMat_det, Matrix.trace_fin_two]
  simp

/-- `1` is a real eigenvalue of `shearMat`. -/
theorem shearMat_one_eigenvalue :
    ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ (shearMat.val.map Int.cast) *ᵥ v = v :=
  (one_eigenvalue_iff_det_sub_one_eq_zero shearMat).mpr shearMat_sub_one_det

/-! ### Manuscript Definition 2.2 ratio `c(A)` and literal `|c(A)|` classification -/

/-- The trace-determinant ratio `c(A) = tr(A)^2 / det(A)` from Definition 2.2 of
`arXiv:2601.15827v2`. -/
@[expose] def cRatio (A : GL (Fin 2) ℤ) : ℚ :=
  (A.val.trace : ℚ) ^ 2 / (A.val.det : ℚ)

/-- Literal elliptic predicate `|c(A)| < 4` from Definition 2.2 of `arXiv:2601.15827v2`. -/
@[expose] def IsPaperElliptic (A : GL (Fin 2) ℤ) : Prop :=
  |cRatio A| < 4

/-- Literal parabolic predicate `|c(A)| = 4` from Definition 2.2 of `arXiv:2601.15827v2`. -/
@[expose] def IsPaperParabolic (A : GL (Fin 2) ℤ) : Prop :=
  |cRatio A| = 4

/-- Literal hyperbolic predicate (`|c(A)| ≠ 4` and `¬(|c(A)| < 4)`, equivalently `4 < |c(A)|`)
from Definition 2.2 of `arXiv:2601.15827v2`. -/
@[expose] def IsPaperHyperbolic (A : GL (Fin 2) ℤ) : Prop :=
  ¬ IsPaperElliptic A ∧ ¬ IsPaperParabolic A

/-- For every `A : GL (Fin 2) ℤ`, `|cRatio A| = (A.val.trace : ℚ) ^ 2`. -/
theorem abs_cRatio_eq (A : GL (Fin 2) ℤ) :
    |cRatio A| = (A.val.trace : ℚ) ^ 2 := by
  rw [cRatio, abs_div, abs_sq]
  rcases gl2_det_eq_one_or_neg_one A with hdet | hdet <;>
    simp [hdet]

/-- Literal `|c(A)| < 4` holds iff `A.val.trace ^ 2 < 4`. -/
theorem isPaperElliptic_iff (A : GL (Fin 2) ℤ) :
    IsPaperElliptic A ↔ A.val.trace ^ 2 < 4 := by
  rw [IsPaperElliptic, abs_cRatio_eq]
  exact_mod_cast Iff.rfl

/-- Literal `|c(A)| = 4` holds iff `A.val.trace ^ 2 = 4`. -/
theorem isPaperParabolic_iff (A : GL (Fin 2) ℤ) :
    IsPaperParabolic A ↔ A.val.trace ^ 2 = 4 := by
  rw [IsPaperParabolic, abs_cRatio_eq]
  exact_mod_cast Iff.rfl

/-- Literal hyperbolic condition holds iff `4 < A.val.trace ^ 2`. -/
theorem isPaperHyperbolic_iff (A : GL (Fin 2) ℤ) :
    IsPaperHyperbolic A ↔ 4 < A.val.trace ^ 2 := by
  rw [IsPaperHyperbolic, isPaperElliptic_iff, isPaperParabolic_iff]
  omega

/-- Every literally hyperbolic matrix under `arXiv:2601.15827v2` (`|c(A)| > 4`) is hyperbolic in
the canonical `IsHyperbolic` sense (`4 * det(A) < tr(A)^2`). -/
theorem IsPaperHyperbolic.isHyperbolic {A : GL (Fin 2) ℤ} (h : IsPaperHyperbolic A) :
    IsHyperbolic A := by
  rw [isPaperHyperbolic_iff] at h
  rw [isHyperbolic_iff]
  rcases gl2_det_eq_one_or_neg_one A with hdet | hdet
  · exact Or.inr ⟨hdet, h⟩
  · exact Or.inl hdet

/-- Every determinant-one hyperbolic matrix satisfies the literal `|c(A)| > 4` hyperbolic
condition. -/
theorem IsDetOneHyperbolic.isPaperHyperbolic {A : GL (Fin 2) ℤ} (h : IsDetOneHyperbolic A) :
    IsPaperHyperbolic A :=
  (isPaperHyperbolic_iff A).mpr h.2

/-- A literally hyperbolic matrix under `arXiv:2601.15827v2` (`|c(A)| > 4`) does not have `1` as
an eigenvalue. -/
theorem IsPaperHyperbolic.det_sub_one_ne_zero {A : GL (Fin 2) ℤ} (h : IsPaperHyperbolic A) :
    (A.val - 1).det ≠ 0 := by
  rw [isPaperHyperbolic_iff] at h
  have htr : 3 ≤ |A.val.trace| := by
    by_contra hlt
    have : |A.val.trace| ≤ 2 := by omega
    have hsq : A.val.trace ^ 2 ≤ 4 := by nlinarith [sq_abs A.val.trace, abs_nonneg A.val.trace]
    omega
  rw [det_sub_one_eq]
  rcases gl2_det_eq_one_or_neg_one A with hdet | hdet <;>
    rcases abs_cases A.val.trace with ⟨ht, _⟩ | ⟨ht, _⟩ <;> omega

/-- A literally hyperbolic matrix under `arXiv:2601.15827v2` (`|c(A)| > 4`) does not have `-1` as
an eigenvalue. -/
theorem IsPaperHyperbolic.det_add_one_ne_zero {A : GL (Fin 2) ℤ} (h : IsPaperHyperbolic A) :
    (A.val + 1).det ≠ 0 := by
  rw [isPaperHyperbolic_iff] at h
  have htr : 3 ≤ |A.val.trace| := by
    by_contra hlt
    have : |A.val.trace| ≤ 2 := by omega
    have hsq : A.val.trace ^ 2 ≤ 4 := by nlinarith [sq_abs A.val.trace, abs_nonneg A.val.trace]
    omega
  have hdet_add : (A.val + 1).det = A.val.det + A.val.trace + 1 := by
    rw [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp
    ring
  rw [hdet_add]
  rcases gl2_det_eq_one_or_neg_one A with hdet | hdet <;>
    rcases abs_cases A.val.trace with ⟨ht, _⟩ | ⟨ht, _⟩ <;> omega

/-- When `det(A) = 1`, `IsPaperElliptic A` agrees with `IsElliptic A`. -/
theorem isPaperElliptic_iff_isElliptic_of_det_one {A : GL (Fin 2) ℤ} (hdet : A.val.det = 1) :
    IsPaperElliptic A ↔ IsElliptic A := by
  rw [isPaperElliptic_iff, isElliptic_def, hdet]
  have hsq : 0 ≤ A.val.trace ^ 2 := sq_nonneg _
  omega

/-- When `det(A) = 1`, `IsPaperParabolic A` agrees with `IsParabolic A`. -/
theorem isPaperParabolic_iff_isParabolic_of_det_one {A : GL (Fin 2) ℤ} (hdet : A.val.det = 1) :
    IsPaperParabolic A ↔ IsParabolic A := by
  rw [isPaperParabolic_iff, isParabolic_def, hdet]
  omega

/-- When `det(A) = 1`, `IsPaperHyperbolic A` agrees with `IsDetOneHyperbolic A`. -/
theorem isPaperHyperbolic_iff_isDetOneHyperbolic_of_det_one {A : GL (Fin 2) ℤ}
    (hdet : A.val.det = 1) :
    IsPaperHyperbolic A ↔ IsDetOneHyperbolic A := by
  rw [isPaperHyperbolic_iff, isDetOneHyperbolic_def]
  exact ⟨fun h ↦ ⟨hdet, h⟩, fun h ↦ h.2⟩

end Papers.arxiv_2601_15827
