module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "Order-3 pi-formulas,
   Apery-like kernels, and Clausen functoriality for Conservative Matrix Fields",
   arXiv:2604.09723, https://arxiv.org/abs/2604.09723. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.DifferenceRing.Simple
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Conservative Matrix Fields, Affine Trajectories, and Symmetric Squares

This module formalizes Sections 2.1 and 2.3 of Alex Shvets,
*Order-3 $\pi$-formulas, Apéry-like kernels, and Clausen functoriality for Conservative Matrix
Fields* (`arXiv:2604.09723`):

1. **Multivariate shifts and Conservative Matrix Fields (§2.1)**:
   multivariate shift automorphisms `mvPolyShift` and `mvRatShift`, matrix and $\mathrm{GL}_r$
   lifts `matrixMvRatShift` and `glMvRatShift`, the $1$-cocycle structure
   `ConservativeMatrixField d r K`, coboundary gauge transformations
   `ConservativeMatrixField.gauge`, trajectory shifts `trajectoryShift`, affine-line
   specialization `IsRegularOnLine`, `mvRatEvalOnLine`, `trajectoryMatrix`, generator construction
   `ofGenerators`, and non-degenerate witness `betaPochhammerCMF`.
2. **Symmetric square $\mathrm{Sym}^2$ (§2.3)**: `sym2Matrix`,
   `sym2Row`, `sym2GL`, and `ConservativeMatrixField.sym2`.

## Main declarations

- `mvPolyShift`, `mvRatShift`, `matrixMvRatShift`, `glMvRatShift`, `ConservativeMatrixField`,
  `ConservativeMatrixField.gauge`, `ConservativeMatrixField.trajectoryShift`,
  `ConservativeMatrixField.trajectoryMatrix`, `ConservativeMatrixField.ofGenerators`,
  `ConservativeMatrixField.betaPochhammerCMF`.
- `sym2Matrix`, `sym2Row`, `sym2GL`, `ConservativeMatrixField.sym2`.

## Source correspondence

- `\label{eq:cocycle-intro}` (§2.1): `mvRatShift`, `glMvRatShift`, `ConservativeMatrixField`,
  `ConservativeMatrixField.gauge`, `ConservativeMatrixField.trajectoryShift`,
  `ConservativeMatrixField.trajectoryMatrix`, `ConservativeMatrixField.ofGenerators`.
- `\label{eq:sym2formula}` (§2.3): `sym2Matrix`, `sym2Row`, `sym2Row_mul_sym2Matrix`,
  `sym2Matrix_mul`, `det_sym2Matrix`, `sym2GL`, `ConservativeMatrixField.sym2`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_09723

noncomputable section

open Finset Polynomial

/-! ### 1. Multivariate shifts, Conservative Matrix Fields, and trajectories (§2.1) -/

section MvShifts
section CommRing
variable {d : ℕ} {K : Type*} [CommRing K]

/-- Multivariate polynomial shift automorphism $X_i \mapsto X_i + v_i$ on `MvPolynomial (Fin d) K`
for $v \in \mathbb{Z}^d$. -/
def mvPolyShift (v : Fin d → ℤ) : MvPolynomial (Fin d) K ≃+* MvPolynomial (Fin d) K where
  toFun := MvPolynomial.aeval fun i : Fin d ↦ MvPolynomial.X i + MvPolynomial.C (v i : K)
  invFun := MvPolynomial.aeval fun i : Fin d ↦ MvPolynomial.X i - MvPolynomial.C (v i : K)
  left_inv p := AlgHom.congr_fun (by ext i; simp :
    (MvPolynomial.aeval fun i : Fin d ↦ MvPolynomial.X i - MvPolynomial.C (v i : K)).comp
      (MvPolynomial.aeval fun i : Fin d ↦ MvPolynomial.X i + MvPolynomial.C (v i : K)) =
      AlgHom.id K (MvPolynomial (Fin d) K)) p
  right_inv p := AlgHom.congr_fun (by ext i; simp :
    (MvPolynomial.aeval fun i : Fin d ↦ MvPolynomial.X i + MvPolynomial.C (v i : K)).comp
      (MvPolynomial.aeval fun i : Fin d ↦ MvPolynomial.X i - MvPolynomial.C (v i : K)) =
      AlgHom.id K (MvPolynomial (Fin d) K)) p
  map_mul' := map_mul _
  map_add' := map_add _

/-- Definitional expansion of `mvPolyShift`. -/
theorem mvPolyShift_def (v : Fin d → ℤ) (p : MvPolynomial (Fin d) K) :
    mvPolyShift v p =
      MvPolynomial.aeval (fun i : Fin d ↦ MvPolynomial.X i + MvPolynomial.C (v i : K)) p := rfl
/-- Definitional expansion of `(mvPolyShift v).symm`. -/
theorem mvPolyShift_symm_def (v : Fin d → ℤ) (p : MvPolynomial (Fin d) K) :
    (mvPolyShift v).symm p =
      MvPolynomial.aeval (fun i : Fin d ↦ MvPolynomial.X i - MvPolynomial.C (v i : K)) p := rfl
@[simp, grind =] theorem mvPolyShift_X (v : Fin d → ℤ) (i : Fin d) :
    mvPolyShift (K := K) v (MvPolynomial.X i) = MvPolynomial.X i + MvPolynomial.C (v i : K) :=
  MvPolynomial.aeval_X _ i
@[simp, grind =] theorem mvPolyShift_C (v : Fin d → ℤ) (c : K) :
    mvPolyShift v (MvPolynomial.C c) = MvPolynomial.C c := MvPolynomial.aeval_C _ c
theorem mvPolyShift_symm_X (v : Fin d → ℤ) (i : Fin d) :
    (mvPolyShift (K := K) v).symm (MvPolynomial.X i) =
      MvPolynomial.X i - MvPolynomial.C (v i : K) := MvPolynomial.aeval_X _ i
theorem mvPolyShift_symm_C (v : Fin d → ℤ) (c : K) :
    (mvPolyShift v).symm (MvPolynomial.C c) = MvPolynomial.C c := MvPolynomial.aeval_C _ c

@[simp, grind =] theorem mvPolyShift_zero :
    mvPolyShift (0 : Fin d → ℤ) = RingEquiv.refl (MvPolynomial (Fin d) K) := by
  refine RingEquiv.ext fun p ↦ ?_
  have hcomp :
      (MvPolynomial.aeval fun i : Fin d ↦
          MvPolynomial.X i + MvPolynomial.C ((0 : Fin d → ℤ) i : K) :
        MvPolynomial (Fin d) K →ₐ[K] MvPolynomial (Fin d) K) =
      AlgHom.id K (MvPolynomial (Fin d) K) := by ext i; simp
  exact AlgHom.congr_fun hcomp p

@[simp, grind =] theorem mvPolyShift_symm (v : Fin d → ℤ) :
    (mvPolyShift (K := K) v).symm = mvPolyShift (-v) := by
  refine RingEquiv.ext fun p ↦ ?_
  have hcomp :
      (MvPolynomial.aeval fun i : Fin d ↦ MvPolynomial.X i - MvPolynomial.C (v i : K) :
        MvPolynomial (Fin d) K →ₐ[K] MvPolynomial (Fin d) K) =
      MvPolynomial.aeval fun i : Fin d ↦ MvPolynomial.X i + MvPolynomial.C ((-v) i : K) := by
    ext i; simp [sub_eq_add_neg]
  exact AlgHom.congr_fun hcomp p

@[simp, grind =] theorem mvPolyShift_add_apply (v w : Fin d → ℤ) (p : MvPolynomial (Fin d) K) :
    mvPolyShift (v + w) p = mvPolyShift v (mvPolyShift w p) := by
  have hcomp :
      (MvPolynomial.aeval fun i : Fin d ↦ MvPolynomial.X i + MvPolynomial.C ((v + w) i : K) :
        MvPolynomial (Fin d) K →ₐ[K] MvPolynomial (Fin d) K) =
      (MvPolynomial.aeval fun i : Fin d ↦ MvPolynomial.X i + MvPolynomial.C (v i : K)).comp
        (MvPolynomial.aeval fun i : Fin d ↦ MvPolynomial.X i + MvPolynomial.C (w i : K)) := by
    ext i; simp [add_assoc]
  exact AlgHom.congr_fun hcomp p

/-- Pointwise evaluation of a shifted multivariate polynomial. -/
@[simp, grind =] theorem mvPolyShift_eval (v : Fin d → ℤ) (p : MvPolynomial (Fin d) K)
    (x : Fin d → K) :
    MvPolynomial.eval x (mvPolyShift v p) = MvPolynomial.eval (fun i ↦ x i + (v i : K)) p := by
  have hcomp : (MvPolynomial.eval x).comp (mvPolyShift v).toRingHom =
      MvPolynomial.eval (fun i ↦ x i + (v i : K)) :=
    MvPolynomial.ringHom_ext (fun c ↦ by simp) (fun i ↦ by simp)
  exact RingHom.congr_fun hcomp p

end CommRing
section Field
variable {d r : ℕ} {K : Type*} [Field K]

/-- Shift ring automorphism $\sigma_v$ on `FractionRing (MvPolynomial (Fin d) K)` induced by
$X_i \mapsto X_i + v_i$. -/
def mvRatShift (v : Fin d → ℤ) :
    FractionRing (MvPolynomial (Fin d) K) ≃+* FractionRing (MvPolynomial (Fin d) K) :=
  IsFractionRing.ringEquivOfRingEquiv (A := MvPolynomial (Fin d) K) (B := MvPolynomial (Fin d) K)
    (K := FractionRing (MvPolynomial (Fin d) K)) (L := FractionRing (MvPolynomial (Fin d) K))
    (mvPolyShift v)

/-- Definitional expansion of `mvRatShift`. -/
theorem mvRatShift_def (v : Fin d → ℤ) :
    mvRatShift (K := K) v = IsFractionRing.ringEquivOfRingEquiv
      (A := MvPolynomial (Fin d) K) (B := MvPolynomial (Fin d) K)
      (K := FractionRing (MvPolynomial (Fin d) K)) (L := FractionRing (MvPolynomial (Fin d) K))
      (mvPolyShift v) := rfl

/-- `mvRatShift` intertwines `algebraMap` with `mvPolyShift`. -/
theorem mvRatShift_algebraMap (v : Fin d → ℤ) (p : MvPolynomial (Fin d) K) :
    mvRatShift v (algebraMap (MvPolynomial (Fin d) K) (FractionRing (MvPolynomial (Fin d) K)) p) =
      algebraMap (MvPolynomial (Fin d) K) (FractionRing (MvPolynomial (Fin d) K))
        (mvPolyShift v p) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap (A := MvPolynomial (Fin d) K)
    (B := MvPolynomial (Fin d) K) (K := FractionRing (MvPolynomial (Fin d) K))
    (L := FractionRing (MvPolynomial (Fin d) K)) (mvPolyShift v) p
@[simp, grind =] theorem mvRatShift_algebraMap_X (v : Fin d → ℤ) (i : Fin d) :
    mvRatShift v (algebraMap (MvPolynomial (Fin d) K) (FractionRing (MvPolynomial (Fin d) K))
      (MvPolynomial.X i)) =
      algebraMap (MvPolynomial (Fin d) K) (FractionRing (MvPolynomial (Fin d) K))
        (MvPolynomial.X i + MvPolynomial.C (v i : K)) := by
  rw [mvRatShift_algebraMap, mvPolyShift_X]
@[simp, grind =] theorem mvRatShift_algebraMap_C (v : Fin d → ℤ) (c : K) :
    mvRatShift v (algebraMap (MvPolynomial (Fin d) K) (FractionRing (MvPolynomial (Fin d) K))
      (MvPolynomial.C c)) =
      algebraMap (MvPolynomial (Fin d) K) (FractionRing (MvPolynomial (Fin d) K))
        (MvPolynomial.C c) := by rw [mvRatShift_algebraMap, mvPolyShift_C]
@[simp, grind =] theorem mvRatShift_algebraMap_base (v : Fin d → ℤ) (c : K) :
    mvRatShift v (algebraMap K (FractionRing (MvPolynomial (Fin d) K)) c) =
      algebraMap K (FractionRing (MvPolynomial (Fin d) K)) c := by
  rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin d) K)
    (FractionRing (MvPolynomial (Fin d) K)), MvPolynomial.algebraMap_eq, mvRatShift_algebraMap_C]
@[simp, grind =] theorem mvRatShift_zero :
    mvRatShift (0 : Fin d → ℤ) = RingEquiv.refl (FractionRing (MvPolynomial (Fin d) K)) := by
  rw [mvRatShift_def, mvPolyShift_zero, IsFractionRing.ringEquivOfRingEquiv_refl]
@[simp, grind =] theorem mvRatShift_symm (v : Fin d → ℤ) :
    (mvRatShift (K := K) v).symm = mvRatShift (-v) := by
  rw [mvRatShift_def, IsFractionRing.ringEquivOfRingEquiv_symm, mvPolyShift_symm, mvRatShift_def]
@[simp, grind =] theorem mvRatShift_add_apply (v w : Fin d → ℤ)
    (f : FractionRing (MvPolynomial (Fin d) K)) :
    mvRatShift (v + w) f = mvRatShift v (mvRatShift w f) := by
  have hpoly : mvPolyShift (K := K) (v + w) = (mvPolyShift w).trans (mvPolyShift v) :=
    RingEquiv.ext fun p ↦ mvPolyShift_add_apply v w p
  rw [mvRatShift_def, hpoly, IsFractionRing.ringEquivOfRingEquiv_comp
    (FractionRing (MvPolynomial (Fin d) K)) (FractionRing (MvPolynomial (Fin d) K))
    (FractionRing (MvPolynomial (Fin d) K)), RingEquiv.trans_apply, ← mvRatShift_def,
    ← mvRatShift_def]
@[simp, grind =] theorem mvRatShift_neg_apply_self (v : Fin d → ℤ)
    (f : FractionRing (MvPolynomial (Fin d) K)) : mvRatShift (-v) (mvRatShift v f) = f := by
  rw [← mvRatShift_add_apply, neg_add_cancel, mvRatShift_zero, RingEquiv.refl_apply]
@[simp, grind =] theorem mvRatShift_apply_neg_self (v : Fin d → ℤ)
    (f : FractionRing (MvPolynomial (Fin d) K)) : mvRatShift v (mvRatShift (-v) f) = f := by
  rw [← mvRatShift_add_apply, add_neg_cancel, mvRatShift_zero, RingEquiv.refl_apply]

/-- Entrywise action of `mvRatShift v` on matrices over `FractionRing (MvPolynomial (Fin d) K)`. -/
def matrixMvRatShift {m n : Type*} (v : Fin d → ℤ)
    (A : Matrix m n (FractionRing (MvPolynomial (Fin d) K))) :
    Matrix m n (FractionRing (MvPolynomial (Fin d) K)) := A.map (mvRatShift v)

/-- Definitional expansion of `matrixMvRatShift`. -/
theorem matrixMvRatShift_def {m n : Type*} (v : Fin d → ℤ)
    (A : Matrix m n (FractionRing (MvPolynomial (Fin d) K))) :
    matrixMvRatShift v A = A.map (mvRatShift v) := rfl
@[simp, grind =] theorem matrixMvRatShift_apply {m n : Type*} (v : Fin d → ℤ)
    (A : Matrix m n (FractionRing (MvPolynomial (Fin d) K))) (i : m) (j : n) :
    matrixMvRatShift v A i j = mvRatShift v (A i j) := rfl
@[simp, grind =] theorem matrixMvRatShift_zero_matrix {m n : Type*} (v : Fin d → ℤ) :
    matrixMvRatShift v (0 : Matrix m n (FractionRing (MvPolynomial (Fin d) K))) = 0 := by
  ext i j; simp
@[simp, grind =] theorem matrixMvRatShift_add_matrix {m n : Type*} (v : Fin d → ℤ)
    (A B : Matrix m n (FractionRing (MvPolynomial (Fin d) K))) :
    matrixMvRatShift v (A + B) = matrixMvRatShift v A + matrixMvRatShift v B := by ext i j; simp
@[simp, grind =] theorem matrixMvRatShift_neg_matrix {m n : Type*} (v : Fin d → ℤ)
    (A : Matrix m n (FractionRing (MvPolynomial (Fin d) K))) :
    matrixMvRatShift v (-A) = -matrixMvRatShift v A := by ext i j; simp
@[simp, grind =] theorem matrixMvRatShift_sub_matrix {m n : Type*} (v : Fin d → ℤ)
    (A B : Matrix m n (FractionRing (MvPolynomial (Fin d) K))) :
    matrixMvRatShift v (A - B) = matrixMvRatShift v A - matrixMvRatShift v B := by ext i j; simp
@[simp, grind =] theorem matrixMvRatShift_mul {m n p : Type*} [Fintype n] (v : Fin d → ℤ)
    (A : Matrix m n (FractionRing (MvPolynomial (Fin d) K)))
    (B : Matrix n p (FractionRing (MvPolynomial (Fin d) K))) :
    matrixMvRatShift v (A * B) = matrixMvRatShift v A * matrixMvRatShift v B := Matrix.map_mul
@[simp, grind =] theorem matrixMvRatShift_one {m : Type*} [DecidableEq m] (v : Fin d → ℤ) :
    matrixMvRatShift v (1 : Matrix m m (FractionRing (MvPolynomial (Fin d) K))) = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
@[simp, grind =] theorem matrixMvRatShift_det {m : Type*} [Fintype m] [DecidableEq m]
    (v : Fin d → ℤ) (A : Matrix m m (FractionRing (MvPolynomial (Fin d) K))) :
    (matrixMvRatShift v A).det = mvRatShift v A.det := ((mvRatShift v).toRingHom.map_det A).symm
@[simp, grind =] theorem matrixMvRatShift_zero {m n : Type*}
    (A : Matrix m n (FractionRing (MvPolynomial (Fin d) K))) :
    matrixMvRatShift 0 A = A := by ext i j; simp
@[simp, grind =] theorem matrixMvRatShift_add {m n : Type*} (v w : Fin d → ℤ)
    (A : Matrix m n (FractionRing (MvPolynomial (Fin d) K))) :
    matrixMvRatShift (v + w) A = matrixMvRatShift v (matrixMvRatShift w A) := by ext i j; simp
@[simp, grind =] theorem matrixMvRatShift_neg_self {m n : Type*} (v : Fin d → ℤ)
    (A : Matrix m n (FractionRing (MvPolynomial (Fin d) K))) :
    matrixMvRatShift (-v) (matrixMvRatShift v A) = A := by ext i j; simp
@[simp, grind =] theorem matrixMvRatShift_self_neg {m n : Type*} (v : Fin d → ℤ)
    (A : Matrix m n (FractionRing (MvPolynomial (Fin d) K))) :
    matrixMvRatShift v (matrixMvRatShift (-v) A) = A := by ext i j; simp

/-- Entrywise group homomorphism $\sigma_v$ on $\mathrm{GL}_r(K(\mathbf{x}))$. -/
def glMvRatShift (v : Fin d → ℤ) :
    Matrix.GeneralLinearGroup (Fin r) (FractionRing (MvPolynomial (Fin d) K)) →*
      Matrix.GeneralLinearGroup (Fin r) (FractionRing (MvPolynomial (Fin d) K)) :=
  Matrix.GeneralLinearGroup.map (mvRatShift v).toRingHom

/-- Definitional expansion of `glMvRatShift`. -/
theorem glMvRatShift_def (v : Fin d → ℤ) :
    glMvRatShift (d := d) (r := r) (K := K) v =
      Matrix.GeneralLinearGroup.map (mvRatShift v).toRingHom := rfl
@[simp, grind =] theorem val_glMvRatShift (v : Fin d → ℤ)
    (g : Matrix.GeneralLinearGroup (Fin r) (FractionRing (MvPolynomial (Fin d) K))) :
    ((glMvRatShift v g :
        Matrix.GeneralLinearGroup (Fin r) (FractionRing (MvPolynomial (Fin d) K))) :
      Matrix (Fin r) (Fin r) (FractionRing (MvPolynomial (Fin d) K))) =
      matrixMvRatShift v (g : Matrix (Fin r) (Fin r) (FractionRing (MvPolynomial (Fin d) K))) := rfl
@[simp, grind =] theorem glMvRatShift_apply (v : Fin d → ℤ)
    (g : Matrix.GeneralLinearGroup (Fin r) (FractionRing (MvPolynomial (Fin d) K)))
    (i j : Fin r) : glMvRatShift v g i j = mvRatShift v (g i j) := rfl
@[simp, grind =] theorem glMvRatShift_zero :
    glMvRatShift (d := d) (r := r) (K := K) 0 =
      MonoidHom.id (Matrix.GeneralLinearGroup (Fin r) (FractionRing (MvPolynomial (Fin d) K))) := by
  ext g i j; simp
@[simp, grind =] theorem glMvRatShift_add_apply (v w : Fin d → ℤ)
    (g : Matrix.GeneralLinearGroup (Fin r) (FractionRing (MvPolynomial (Fin d) K))) :
    glMvRatShift (v + w) g = glMvRatShift v (glMvRatShift w g) := by ext i j; simp
@[simp, grind =] theorem glMvRatShift_neg_apply_self (v : Fin d → ℤ)
    (g : Matrix.GeneralLinearGroup (Fin r) (FractionRing (MvPolynomial (Fin d) K))) :
    glMvRatShift (-v) (glMvRatShift v g) = g := by ext i j; simp
@[simp, grind =] theorem glMvRatShift_apply_neg_self (v : Fin d → ℤ)
    (g : Matrix.GeneralLinearGroup (Fin r) (FractionRing (MvPolynomial (Fin d) K))) :
    glMvRatShift v (glMvRatShift (-v) g) = g := by ext i j; simp
end Field
end MvShifts

/-- A **Conservative Matrix Field** of dimension $d$ and rank $r$ over a field $K$ is a
$1$-cocycle $\mathcal{M} : \mathbb{Z}^d \to \mathrm{GL}_r(K(\mathbf{x}))$ satisfying
$\mathcal{M}_{v + w} = \mathcal{M}_v \, \sigma_v(\mathcal{M}_w)$ for all $v, w \in \mathbb{Z}^d$. -/
@[ext]
structure ConservativeMatrixField (d r : ℕ) (K : Type*) [Field K] where
  /-- Matrix value $\mathcal{M}_v \in \mathrm{GL}_r(K(\mathbf{x}))$ along $v \in \mathbb{Z}^d$. -/
  matrix : (Fin d → ℤ) → Matrix.GeneralLinearGroup (Fin r) (FractionRing (MvPolynomial (Fin d) K))
  /-- Cocycle identity $\mathcal{M}_{v + w} = \mathcal{M}_v \, \sigma_v(\mathcal{M}_w)$. -/
  cocycle : ∀ v w : Fin d → ℤ, matrix (v + w) = matrix v * glMvRatShift v (matrix w)

namespace ConservativeMatrixField
section Basic
variable {d r : ℕ} {K : Type*} [Field K]

/-- Every Conservative Matrix Field sends $0 \in \mathbb{Z}^d$ to the identity matrix. -/
@[simp, grind =] theorem matrix_zero (M : ConservativeMatrixField d r K) : M.matrix 0 = 1 := by
  have h := M.cocycle 0 0
  rw [zero_add, glMvRatShift_zero, MonoidHom.id_apply] at h
  exact mul_left_cancel (h.symm.trans (mul_one (M.matrix 0)).symm)
/-- Inversion formula $\mathcal{M}_{-v} = \sigma_{-v}(\mathcal{M}_v)^{-1}$ for a CMF. -/
theorem matrix_neg (M : ConservativeMatrixField d r K) (v : Fin d → ℤ) :
    M.matrix (-v) = (glMvRatShift (-v) (M.matrix v))⁻¹ := by
  have h := M.cocycle (-v) v
  rw [neg_add_cancel, M.matrix_zero] at h
  exact eq_inv_of_mul_eq_one_left h.symm
/-- Subtraction formula $\mathcal{M}_{v - w} = \mathcal{M}_v \, \sigma_{v - w}(\mathcal{M}_w)^{-1}$
for a Conservative Matrix Field. -/
theorem matrix_sub (M : ConservativeMatrixField d r K) (v w : Fin d → ℤ) :
    M.matrix (v - w) = M.matrix v * (glMvRatShift (v - w) (M.matrix w))⁻¹ := by
  have h := M.cocycle (v - w) w
  rw [sub_add_cancel] at h
  exact eq_mul_inv_of_mul_eq h.symm

/-- Rational coboundary gauge transformation
$\mathcal{M}_v \mapsto U^{-1} \mathcal{M}_v \sigma_v(U)$ of a Conservative Matrix Field by
$U \in \mathrm{GL}_r(K(\mathbf{x}))$. -/
def gauge (M : ConservativeMatrixField d r K)
    (U : Matrix.GeneralLinearGroup (Fin r) (FractionRing (MvPolynomial (Fin d) K))) :
    ConservativeMatrixField d r K where
  matrix v := U⁻¹ * M.matrix v * glMvRatShift v U
  cocycle v w := by rw [M.cocycle, glMvRatShift_add_apply, map_mul, map_mul, map_inv]; group
/-- Definitional expansion of `ConservativeMatrixField.gauge`. -/
theorem gauge_def (M : ConservativeMatrixField d r K)
    (U : Matrix.GeneralLinearGroup (Fin r) (FractionRing (MvPolynomial (Fin d) K)))
    (v : Fin d → ℤ) : (M.gauge U).matrix v = U⁻¹ * M.matrix v * glMvRatShift v U := rfl
@[simp, grind =] theorem matrix_gauge (M : ConservativeMatrixField d r K)
    (U : Matrix.GeneralLinearGroup (Fin r) (FractionRing (MvPolynomial (Fin d) K)))
    (v : Fin d → ℤ) : (M.gauge U).matrix v = U⁻¹ * M.matrix v * glMvRatShift v U := rfl
@[simp, grind =] theorem gauge_one (M : ConservativeMatrixField d r K) : M.gauge 1 = M := by
  ext v i j; simp
/-- Gauge transformations compose via `(M.gauge U).gauge V = M.gauge (U * V)`. -/
theorem gauge_mul (M : ConservativeMatrixField d r K)
    (U V : Matrix.GeneralLinearGroup (Fin r) (FractionRing (MvPolynomial (Fin d) K))) :
    (M.gauge U).gauge V = M.gauge (U * V) := by ext v : 2; simp [mul_assoc]

/-- Shifted step matrix $\sigma_{n v}(\mathcal{M}_v)$ along direction $v \in \mathbb{Z}^d$ at step
$n \in \mathbb{Z}$. -/
def trajectoryShift (M : ConservativeMatrixField d r K) (v : Fin d → ℤ) (n : ℤ) :
    Matrix.GeneralLinearGroup (Fin r) (FractionRing (MvPolynomial (Fin d) K)) :=
  glMvRatShift (n • v) (M.matrix v)
/-- Definitional expansion of `ConservativeMatrixField.trajectoryShift`. -/
theorem trajectoryShift_def (M : ConservativeMatrixField d r K) (v : Fin d → ℤ) (n : ℤ) :
    M.trajectoryShift v n = glMvRatShift (n • v) (M.matrix v) := rfl
@[simp, grind =] theorem trajectoryShift_zero (M : ConservativeMatrixField d r K) (v : Fin d → ℤ) :
    M.trajectoryShift v 0 = M.matrix v := by simp [trajectoryShift_def]
/-- One-step cocycle recurrence
$\mathcal{M}_{(n + 1) v} = \mathcal{M}_{n v} \, \sigma_{n v}(\mathcal{M}_v)$. -/
theorem matrix_natCast_succ_smul (M : ConservativeMatrixField d r K)
    (v : Fin d → ℤ) (n : ℕ) :
    M.matrix (((n + 1 : ℕ) : ℤ) • v) = M.matrix ((n : ℤ) • v) * M.trajectoryShift v n := by
  rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul, M.cocycle, trajectoryShift_def]
/-- Iterated $1$-dimensional cocycle product law
$\mathcal{M}_{n v} = \prod_{k = 0}^{n - 1} \sigma_{k v}(\mathcal{M}_v)$ for $n \in \mathbb{N}$. -/
theorem matrix_natCast_smul_eq_prod (M : ConservativeMatrixField d r K) (v : Fin d → ℤ) (n : ℕ) :
    M.matrix ((n : ℤ) • v) = ((List.range n).map fun k : ℕ ↦ M.trajectoryShift v k).prod := by
  induction n with
  | zero => simp
  | succ n ih => rw [matrix_natCast_succ_smul, ih, List.range_succ, List.map_append,
      List.prod_append, List.map_singleton, List.prod_singleton]
/-- Effect of a gauge transformation on a trajectory shift matrix. -/
theorem trajectoryShift_gauge (M : ConservativeMatrixField d r K)
    (U : Matrix.GeneralLinearGroup (Fin r) (FractionRing (MvPolynomial (Fin d) K)))
    (v : Fin d → ℤ) (n : ℤ) :
    (M.gauge U).trajectoryShift v n =
      (glMvRatShift (n • v) U)⁻¹ * M.trajectoryShift v n * glMvRatShift ((n + 1) • v) U := by
  rw [trajectoryShift_def, matrix_gauge, map_mul, map_mul, map_inv, ← trajectoryShift_def,
    add_smul, one_smul, glMvRatShift_add_apply]
end Basic
end ConservativeMatrixField

/-! #### Affine-line specialization of rational functions and CMF trajectories -/

section AffineLineSpecialization
section PolyLine
variable {d : ℕ} {K : Type*} [CommRing K]

/-- Polynomial specialization homomorphism $X_i \mapsto x_{0, i} + v_i X \in K[X]$ along the
affine trajectory $x_0 + t v$. -/
def mvPolyTrajectoryHom (x₀ : Fin d → K) (v : Fin d → ℤ) : MvPolynomial (Fin d) K →ₐ[K] K[X] :=
  MvPolynomial.aeval fun i : Fin d ↦ Polynomial.C (x₀ i) + Polynomial.C (v i : K) * Polynomial.X

/-- Definitional expansion of `mvPolyTrajectoryHom`. -/
theorem mvPolyTrajectoryHom_def (x₀ : Fin d → K) (v : Fin d → ℤ) (p : MvPolynomial (Fin d) K) :
    mvPolyTrajectoryHom x₀ v p = MvPolynomial.aeval
      (fun i : Fin d ↦ Polynomial.C (x₀ i) + Polynomial.C (v i : K) * Polynomial.X) p := rfl
@[simp, grind =] theorem mvPolyTrajectoryHom_X (x₀ : Fin d → K) (v : Fin d → ℤ) (i : Fin d) :
    mvPolyTrajectoryHom x₀ v (MvPolynomial.X i) =
      Polynomial.C (x₀ i) + Polynomial.C (v i : K) * Polynomial.X := MvPolynomial.aeval_X _ i
theorem mvPolyTrajectoryHom_C (x₀ : Fin d → K) (v : Fin d → ℤ) (c : K) :
    mvPolyTrajectoryHom x₀ v (MvPolynomial.C c) = Polynomial.C c := MvPolynomial.aeval_C _ c

/-- Shifting by $v$ before specializing along $x_0 + t v$ intertwines with `Polynomial.shiftEquiv`.
-/
theorem mvPolyTrajectoryHom_mvPolyShift (x₀ : Fin d → K) (v : Fin d → ℤ)
    (p : MvPolynomial (Fin d) K) :
    mvPolyTrajectoryHom x₀ v (mvPolyShift v p) =
      Polynomial.shiftEquiv K (mvPolyTrajectoryHom x₀ v p) := by
  have hcomp :
      (mvPolyTrajectoryHom x₀ v).toRingHom.comp (mvPolyShift v).toRingHom =
        (Polynomial.shiftEquiv K).toRingHom.comp (mvPolyTrajectoryHom x₀ v).toRingHom :=
    MvPolynomial.ringHom_ext (fun c ↦ by simp) (fun i ↦ by simp [Polynomial.shiftEquiv_X]; ring)
  exact RingHom.congr_fun hcomp p
end PolyLine

section FieldLine
variable {d r : ℕ} {K : Type*} [Field K]

/-- A rational function $f \in K(\mathbf{x})$ is regular along the affine line $t \mapsto x_0 + t v$
if it admits a fractional representation $p / q$ whose denominator $q$ does not vanish identically
under `mvPolyTrajectoryHom x₀ v`. -/
def IsRegularOnLine (x₀ : Fin d → K) (v : Fin d → ℤ)
    (f : FractionRing (MvPolynomial (Fin d) K)) : Prop :=
  ∃ p q : MvPolynomial (Fin d) K, mvPolyTrajectoryHom x₀ v q ≠ 0 ∧
    f = algebraMap _ _ p / algebraMap _ _ q
/-- Definitional expansion of `IsRegularOnLine`. -/
theorem isRegularOnLine_def (x₀ : Fin d → K) (v : Fin d → ℤ)
    (f : FractionRing (MvPolynomial (Fin d) K)) :
    IsRegularOnLine x₀ v f = (∃ p q : MvPolynomial (Fin d) K, mvPolyTrajectoryHom x₀ v q ≠ 0 ∧
      f = algebraMap _ _ p / algebraMap _ _ q) := rfl
@[simp, grind =] theorem isRegularOnLine_iff {x₀ : Fin d → K} {v : Fin d → ℤ}
    {f : FractionRing (MvPolynomial (Fin d) K)} :
    IsRegularOnLine x₀ v f ↔ ∃ p q : MvPolynomial (Fin d) K, mvPolyTrajectoryHom x₀ v q ≠ 0 ∧
      f = algebraMap _ _ p / algebraMap _ _ q := Iff.rfl
/-- Every polynomial image in `FractionRing (MvPolynomial (Fin d) K)` is regular on any line. -/
theorem isRegularOnLine_algebraMap (x₀ : Fin d → K) (v : Fin d → ℤ)
    (p : MvPolynomial (Fin d) K) :
    IsRegularOnLine x₀ v
      (algebraMap (MvPolynomial (Fin d) K) (FractionRing (MvPolynomial (Fin d) K)) p) :=
  ⟨p, 1, by simp, by simp⟩
/-- Regularity along $t \mapsto x_0 + t v$ is preserved under shifting by $v$. -/
theorem IsRegularOnLine.mvRatShift {x₀ : Fin d → K} {v : Fin d → ℤ}
    {f : FractionRing (MvPolynomial (Fin d) K)} (hf : IsRegularOnLine x₀ v f) :
    IsRegularOnLine x₀ v (mvRatShift v f) := by
  rcases hf with ⟨p, q, hq, rfl⟩
  refine ⟨mvPolyShift v p, mvPolyShift v q, ?_, ?_⟩
  · rw [mvPolyTrajectoryHom_mvPolyShift]
    exact fun h0 ↦ hq ((Polynomial.shiftEquiv K).injective (h0.trans (map_zero _).symm))
  · rw [map_div₀, mvRatShift_algebraMap, mvRatShift_algebraMap]

/-- Specialization of a rational function $f \in K(\mathbf{x})$ regular along $t \mapsto x_0 + t v$
to a univariate rational function in `RatFunc K`. -/
def mvRatEvalOnLine (x₀ : Fin d → K) (v : Fin d → ℤ)
    (f : FractionRing (MvPolynomial (Fin d) K)) (hf : IsRegularOnLine x₀ v f) : RatFunc K :=
  algebraMap K[X] (RatFunc K) (mvPolyTrajectoryHom x₀ v (Exists.choose hf)) /
    algebraMap K[X] (RatFunc K) (mvPolyTrajectoryHom x₀ v (Exists.choose (Exists.choose_spec hf)))
/-- Definitional expansion of `mvRatEvalOnLine`. -/
theorem mvRatEvalOnLine_def (x₀ : Fin d → K) (v : Fin d → ℤ)
    (f : FractionRing (MvPolynomial (Fin d) K)) (hf : IsRegularOnLine x₀ v f) :
    mvRatEvalOnLine x₀ v f hf =
      algebraMap K[X] (RatFunc K) (mvPolyTrajectoryHom x₀ v (Exists.choose hf)) /
        algebraMap K[X] (RatFunc K)
          (mvPolyTrajectoryHom x₀ v (Exists.choose (Exists.choose_spec hf))) := rfl
/-- Representative-independent evaluation formula for `mvRatEvalOnLine`. -/
theorem mvRatEvalOnLine_eq_div (x₀ : Fin d → K) (v : Fin d → ℤ)
    {f : FractionRing (MvPolynomial (Fin d) K)} (hf : IsRegularOnLine x₀ v f)
    (p q : MvPolynomial (Fin d) K) (hq : mvPolyTrajectoryHom x₀ v q ≠ 0)
    (hfq : f = algebraMap _ _ p / algebraMap _ _ q) :
    mvRatEvalOnLine x₀ v f hf =
      algebraMap K[X] (RatFunc K) (mvPolyTrajectoryHom x₀ v p) /
        algebraMap K[X] (RatFunc K) (mvPolyTrajectoryHom x₀ v q) := by
  set p₀ := Exists.choose hf
  set q₀ := Exists.choose (Exists.choose_spec hf)
  have hq₀ : mvPolyTrajectoryHom x₀ v q₀ ≠ 0 := (Exists.choose_spec (Exists.choose_spec hf)).1
  have hfq₀ : f = algebraMap _ _ p₀ / algebraMap _ _ q₀ :=
    (Exists.choose_spec (Exists.choose_spec hf)).2
  have hnz_frac : ∀ s : MvPolynomial (Fin d) K, mvPolyTrajectoryHom x₀ v s ≠ 0 →
      algebraMap (MvPolynomial (Fin d) K) (FractionRing (MvPolynomial (Fin d) K)) s ≠ 0 :=
    fun s hs h0 ↦ hs (by
      have hs0 := IsFractionRing.injective (MvPolynomial (Fin d) K)
        (FractionRing (MvPolynomial (Fin d) K)) (h0.trans (map_zero _).symm)
      simp [hs0])
  have heq_poly : p₀ * q = p * q₀ :=
    IsFractionRing.injective (MvPolynomial (Fin d) K) (FractionRing (MvPolynomial (Fin d) K)) <| by
      rw [map_mul, map_mul]
      exact (div_eq_div_iff (hnz_frac q₀ hq₀) (hnz_frac q hq)).mp (hfq₀.symm.trans hfq)
  have hq₀_rat : algebraMap K[X] (RatFunc K) (mvPolyTrajectoryHom x₀ v q₀) ≠ 0 :=
    fun h ↦ hq₀ (IsFractionRing.injective K[X] (RatFunc K) (h.trans (map_zero _).symm))
  have hq_rat : algebraMap K[X] (RatFunc K) (mvPolyTrajectoryHom x₀ v q) ≠ 0 :=
    fun h ↦ hq (IsFractionRing.injective K[X] (RatFunc K) (h.trans (map_zero _).symm))
  rw [mvRatEvalOnLine_def, div_eq_div_iff hq₀_rat hq_rat, ← map_mul, ← map_mul, ← map_mul,
    ← map_mul, heq_poly]
@[simp, grind =] theorem mvRatEvalOnLine_algebraMap (x₀ : Fin d → K) (v : Fin d → ℤ)
    (p : MvPolynomial (Fin d) K)
    (hp : IsRegularOnLine x₀ v
      (algebraMap (MvPolynomial (Fin d) K) (FractionRing (MvPolynomial (Fin d) K)) p)) :
    mvRatEvalOnLine x₀ v
        (algebraMap (MvPolynomial (Fin d) K) (FractionRing (MvPolynomial (Fin d) K)) p) hp =
      algebraMap K[X] (RatFunc K) (mvPolyTrajectoryHom x₀ v p) := by
  rw [mvRatEvalOnLine_eq_div x₀ v hp p 1 (by simp) (by simp)]; simp

variable (K) in
/-- Univariate shift automorphism $X \mapsto X + 1$ lifted to `RatFunc K`. -/
def ratFuncShift : RatFunc K ≃+* RatFunc K :=
  IsFractionRing.ringEquivOfRingEquiv (A := K[X]) (B := K[X]) (K := RatFunc K) (L := RatFunc K)
    (Polynomial.shiftEquiv K)
variable (K) in
/-- Definitional expansion of `ratFuncShift`. -/
theorem ratFuncShift_def :
    ratFuncShift K = IsFractionRing.ringEquivOfRingEquiv (A := K[X]) (B := K[X]) (K := RatFunc K)
      (L := RatFunc K) (Polynomial.shiftEquiv K) := rfl
@[simp, grind =] theorem ratFuncShift_algebraMap (p : K[X]) :
    ratFuncShift K (algebraMap K[X] (RatFunc K) p) =
      algebraMap K[X] (RatFunc K) (Polynomial.shiftEquiv K p) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap (A := K[X]) (B := K[X]) (K := RatFunc K)
    (L := RatFunc K) (Polynomial.shiftEquiv K) p
/-- Specializing $\sigma_v(f)$ along $t \mapsto x_0 + t v$ equals applying `ratFuncShift K` to the
specialization of $f$. -/
theorem mvRatEvalOnLine_mvRatShift (x₀ : Fin d → K) (v : Fin d → ℤ)
    {f : FractionRing (MvPolynomial (Fin d) K)} (hf : IsRegularOnLine x₀ v f)
    (hf' : IsRegularOnLine x₀ v (mvRatShift v f)) :
    mvRatEvalOnLine x₀ v (mvRatShift v f) hf' = ratFuncShift K (mvRatEvalOnLine x₀ v f hf) := by
  obtain ⟨p, q, hq, hfq⟩ := id hf
  have hqv : mvPolyTrajectoryHom x₀ v (mvPolyShift v q) ≠ 0 := by
    rw [mvPolyTrajectoryHom_mvPolyShift]
    exact fun h0 ↦ hq ((Polynomial.shiftEquiv K).injective (h0.trans (map_zero _).symm))
  have hfqv : mvRatShift v f =
      algebraMap _ _ (mvPolyShift v p) / algebraMap _ _ (mvPolyShift v q) := by
    rw [hfq, map_div₀, mvRatShift_algebraMap, mvRatShift_algebraMap]
  rw [mvRatEvalOnLine_eq_div x₀ v hf p q hq hfq,
    mvRatEvalOnLine_eq_div x₀ v hf' (mvPolyShift v p) (mvPolyShift v q) hqv hfqv,
    map_div₀, ratFuncShift_algebraMap, ratFuncShift_algebraMap,
    mvPolyTrajectoryHom_mvPolyShift, mvPolyTrajectoryHom_mvPolyShift]

namespace ConservativeMatrixField
/-- Affine-line trajectory matrix $T_{x_0, v}(X) = \mathcal{M}_v(x_0 + X v)$ in
`Matrix (Fin r) (Fin r) (RatFunc K)`. -/
def trajectoryMatrix (M : ConservativeMatrixField d r K) (x₀ : Fin d → K) (v : Fin d → ℤ)
    (hreg : ∀ i j : Fin r, IsRegularOnLine x₀ v (M.matrix v i j)) :
    Matrix (Fin r) (Fin r) (RatFunc K) :=
  Matrix.of fun i j ↦ mvRatEvalOnLine x₀ v (M.matrix v i j) (hreg i j)
/-- Definitional expansion of `ConservativeMatrixField.trajectoryMatrix`. -/
theorem trajectoryMatrix_def (M : ConservativeMatrixField d r K) (x₀ : Fin d → K) (v : Fin d → ℤ)
    (hreg : ∀ i j : Fin r, IsRegularOnLine x₀ v (M.matrix v i j)) :
    M.trajectoryMatrix x₀ v hreg =
      Matrix.of fun i j ↦ mvRatEvalOnLine x₀ v (M.matrix v i j) (hreg i j) := rfl
@[simp, grind =] theorem trajectoryMatrix_apply (M : ConservativeMatrixField d r K)
    (x₀ : Fin d → K) (v : Fin d → ℤ)
    (hreg : ∀ i j : Fin r, IsRegularOnLine x₀ v (M.matrix v i j)) (i j : Fin r) :
    M.trajectoryMatrix x₀ v hreg i j = mvRatEvalOnLine x₀ v (M.matrix v i j) (hreg i j) := rfl
/-- Specializing `M.trajectoryShift v 1` along $t \mapsto x_0 + t v$ agrees entrywise with shifting
`M.trajectoryMatrix x₀ v hreg` by `ratFuncShift K`. -/
theorem trajectoryMatrix_shift_one (M : ConservativeMatrixField d r K) (x₀ : Fin d → K)
    (v : Fin d → ℤ) (hreg : ∀ i j : Fin r, IsRegularOnLine x₀ v (M.matrix v i j)) (i j : Fin r) :
    mvRatEvalOnLine x₀ v (M.trajectoryShift v 1 i j)
        (by simpa [trajectoryShift_def] using (hreg i j).mvRatShift) =
      ratFuncShift K (M.trajectoryMatrix x₀ v hreg i j) := by
  simpa [trajectoryShift_def] using
    mvRatEvalOnLine_mvRatShift x₀ v (hreg i j) (hreg i j).mvRatShift
end ConservativeMatrixField
end FieldLine
end AffineLineSpecialization

/-! #### Constructor from commuting elementary generators (`ofGenerators`) and witness -/

namespace ConservativeMatrixField
@[ext] private structure ShiftSemidirect (d r : ℕ) (K : Type*) [Field K] where
  mat : Matrix.GeneralLinearGroup (Fin r) (FractionRing (MvPolynomial (Fin d) K))
  vec : Fin d → ℤ

section Generators
variable {d r : ℕ} {K : Type*} [Field K]
private instance : Group (ShiftSemidirect d r K) where
  one := ⟨1, 0⟩
  mul a b := ⟨a.mat * glMvRatShift a.vec b.mat, a.vec + b.vec⟩
  inv a := ⟨glMvRatShift (-a.vec) a.mat⁻¹, -a.vec⟩
  mul_assoc a b c := by
    ext : 1
    · change (a.mat * glMvRatShift a.vec b.mat) * glMvRatShift (a.vec + b.vec) c.mat =
        a.mat * glMvRatShift a.vec (b.mat * glMvRatShift b.vec c.mat)
      rw [glMvRatShift_add_apply, map_mul, mul_assoc]
    · exact add_assoc a.vec b.vec c.vec
  one_mul a := by
    ext : 1; · (change 1 * glMvRatShift 0 a.mat = a.mat; simp)
    exact zero_add a.vec
  mul_one a := by
    ext : 1; · (change a.mat * glMvRatShift a.vec 1 = a.mat; simp)
    exact add_zero a.vec
  inv_mul_cancel a := by
    ext : 1
    · change glMvRatShift (-a.vec) a.mat⁻¹ * glMvRatShift (-a.vec) a.mat = 1
      rw [← map_mul, inv_mul_cancel, map_one]
    · exact neg_add_cancel a.vec

private lemma shiftSemidirect_vec_zpow (a : ShiftSemidirect d r K) (n : ℤ) :
    (a ^ n).vec = n • a.vec := by
  let vecHom : ShiftSemidirect d r K →* Multiplicative (Fin d → ℤ) :=
    { toFun := fun x ↦ Multiplicative.ofAdd x.vec, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  exact congrArg Multiplicative.toAdd (map_zpow vecHom a n)
private lemma list_prod_map_mul_of_commute {G : Type*} [Group G] {ι : Type*} (l : List ι)
    (a b : ι → G) (hcomm : ∀ i j : ι, Commute (a i) (b j)) :
    (l.map fun i ↦ a i * b i).prod = (l.map a).prod * (l.map b).prod := by
  induction l with
  | nil => simp
  | cons i tl ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
      List.prod_cons, ih]
    have hbi : Commute (b i) (tl.map a).prod :=
      Commute.list_prod_right _ _ fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨j, _, rfl⟩; exact (hcomm j i).symm
    calc a i * b i * ((tl.map a).prod * (tl.map b).prod)
        = a i * (b i * (tl.map a).prod) * (tl.map b).prod := by group
      _ = a i * ((tl.map a).prod * b i) * (tl.map b).prod := by rw [hbi.eq]
      _ = a i * (tl.map a).prod * (b i * (tl.map b).prod) := by group
private lemma list_prod_ite_eq {G : Type*} [Monoid G] {ι : Type*} [DecidableEq ι]
    {l : List ι} (hnodup : l.Nodup) {i : ι} (hmem : i ∈ l) (val : G) :
    (l.map fun j ↦ if j = i then val else 1).prod = val := by
  induction l with
  | nil => cases hmem
  | cons hd tl ih =>
    rw [List.nodup_cons] at hnodup; rw [List.mem_cons] at hmem
    rcases hmem with rfl | htl
    · have htl_one : (tl.map fun j ↦ if j = i then val else 1).prod = 1 :=
        List.prod_eq_one fun x hx ↦ by
          rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
          have hne : j ≠ i := fun h ↦ hnodup.1 (h ▸ hj)
          simp [hne]
      simp [htl_one]
    · have hne : hd ≠ i := fun h ↦ hnodup.1 (h ▸ htl)
      simp [hne, ih hnodup.2 htl]
private lemma shiftSemidirect_vec_list_prod {ι : Type*} (l : List ι)
    (f : ι → ShiftSemidirect d r K) :
    (l.map f).prod.vec = (l.map fun i ↦ (f i).vec).sum := by
  induction l with
  | nil => rfl
  | cons i _ ih => exact congrArg ((f i).vec + ·) ih
private def generatorWord
    (G : Fin d → Matrix.GeneralLinearGroup (Fin r) (FractionRing (MvPolynomial (Fin d) K)))
    (v : Fin d → ℤ) : ShiftSemidirect d r K :=
  ((List.finRange d).map fun i : Fin d ↦
    (⟨G i, Pi.single i 1⟩ : ShiftSemidirect d r K) ^ (v i)).prod
private lemma generatorWord_vec
    (G : Fin d → Matrix.GeneralLinearGroup (Fin r) (FractionRing (MvPolynomial (Fin d) K)))
    (v : Fin d → ℤ) : (generatorWord G v).vec = v := by
  rw [generatorWord, shiftSemidirect_vec_list_prod]
  ext j
  have hsum : ((List.finRange d).map fun i : Fin d ↦
      ((⟨G i, Pi.single i 1⟩ : ShiftSemidirect d r K) ^ (v i)).vec).sum =
      ∑ i : Fin d, v i • (Pi.single i (1 : ℤ) : Fin d → ℤ) := by
    rw [← Fin.sum_univ_def]
    exact Finset.sum_congr rfl fun i _ ↦ shiftSemidirect_vec_zpow _ (v i)
  rw [hsum, Finset.sum_apply]; simp [Pi.single_apply]

/-- Construct a `ConservativeMatrixField` on $\mathbb{Z}^d$ from $d$ elementary shift generators
$G_i \in \mathrm{GL}_r(K(\mathbf{x}))$ satisfying the pairwise compatibility condition
$G_i \, \sigma_{e_i}(G_j) = G_j \, \sigma_{e_j}(G_i)$. -/
@[no_expose] def ofGenerators
    (G : Fin d → Matrix.GeneralLinearGroup (Fin r) (FractionRing (MvPolynomial (Fin d) K)))
    (hcomm : ∀ i j : Fin d,
      G i * glMvRatShift (Pi.single i 1) (G j) = G j * glMvRatShift (Pi.single j 1) (G i)) :
    ConservativeMatrixField d r K where
  matrix v := (generatorWord G v).mat
  cocycle v w := by
    let g : Fin d → ShiftSemidirect d r K := fun i ↦ ⟨G i, Pi.single i 1⟩
    have hg_comm : ∀ i j : Fin d, Commute (g i) (g j) := fun i j ↦ by
      rw [commute_iff_eq]
      ext : 1
      · exact hcomm i j
      · exact add_comm _ _
    have hprod : generatorWord G (v + w) = generatorWord G v * generatorWord G w := by
      simp only [generatorWord]
      have hmap : ((List.finRange d).map fun i : Fin d ↦ (g i) ^ ((v + w) i)) =
          ((List.finRange d).map fun i : Fin d ↦ (g i) ^ (v i) * (g i) ^ (w i)) :=
        List.map_congr_left fun i _ ↦ zpow_add (g i) (v i) (w i)
      rw [hmap, list_prod_map_mul_of_commute _ _ _ fun i j ↦ (hg_comm i j).zpow_zpow (v i) (w j)]
    have hmat := congrArg ShiftSemidirect.mat hprod
    change (generatorWord G (v + w)).mat =
      (generatorWord G v).mat * glMvRatShift (generatorWord G v).vec (generatorWord G w).mat at hmat
    rwa [generatorWord_vec] at hmat

/-- Evaluation of `ConservativeMatrixField.ofGenerators` on the standard basis. -/
@[simp, grind =] theorem matrix_ofGenerators_single
    (G : Fin d → Matrix.GeneralLinearGroup (Fin r) (FractionRing (MvPolynomial (Fin d) K)))
    (hcomm : ∀ i j : Fin d,
      G i * glMvRatShift (Pi.single i 1) (G j) = G j * glMvRatShift (Pi.single j 1) (G i))
    (i : Fin d) : (ofGenerators G hcomm).matrix (Pi.single i 1) = G i := by
  let g : Fin d → ShiftSemidirect d r K := fun j ↦ ⟨G j, Pi.single j 1⟩
  have hmap_eq : ((List.finRange d).map fun j : Fin d ↦
      (g j) ^ ((Pi.single i (1 : ℤ) : Fin d → ℤ) j)) =
      ((List.finRange d).map fun j : Fin d ↦ if j = i then g i else 1) :=
    List.map_congr_left fun j _ ↦ by
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
  have hsingle : generatorWord G (Pi.single i 1) = g i := by
    rw [generatorWord, hmap_eq]
    exact list_prod_ite_eq (List.nodup_finRange d) (List.mem_finRange i) (g i)
  exact congrArg ShiftSemidirect.mat hsingle

/-- Two Conservative Matrix Fields on $\mathbb{Z}^d$ agreeing on all standard basis vectors
$e_i = \mathrm{Pi.single}\ i\ 1$ are equal. -/
theorem ext_single {M₁ M₂ : ConservativeMatrixField d r K}
    (h : ∀ i : Fin d, M₁.matrix (Pi.single i 1) = M₂.matrix (Pi.single i 1)) : M₁ = M₂ := by
  let liftHom (M : ConservativeMatrixField d r K) :
      Multiplicative (Fin d → ℤ) →* ShiftSemidirect d r K :=
    { toFun := fun v ↦ ⟨M.matrix (Multiplicative.toAdd v), Multiplicative.toAdd v⟩
      map_one' := by
        ext : 1
        · exact M.matrix_zero
        · rfl
      map_mul' := fun v w ↦ by
        ext : 1
        · exact M.cocycle (Multiplicative.toAdd v) (Multiplicative.toAdd w)
        · rfl }
  have hsingle_z : ∀ (i : Fin d) (k : ℤ),
      liftHom M₁ (Multiplicative.ofAdd (Pi.single i k)) =
        liftHom M₂ (Multiplicative.ofAdd (Pi.single i k)) := fun i k ↦ by
    have hk : Pi.single i k = k • (Pi.single i (1 : ℤ) : Fin d → ℤ) := by
      ext j; by_cases hji : j = i <;> simp [hji]
    rw [hk, ofAdd_zsmul, map_zpow, map_zpow]
    congr 1
    ext : 1
    · exact h i
    · rfl
  ext v : 2
  have hv : Multiplicative.ofAdd v =
      ((List.finRange d).map fun i : Fin d ↦ Multiplicative.ofAdd (Pi.single i (v i))).prod := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_ofAdd]
    have hlist : Multiplicative.toAdd ((List.finRange d).map fun i : Fin d ↦
        Multiplicative.ofAdd (Pi.single i (v i))).prod =
        ((List.finRange d).map fun i : Fin d ↦ (Pi.single i (v i) : Fin d → ℤ)).sum := by
      induction (List.finRange d) with
      | nil => rfl
      | cons i _ ih => exact congrArg (Pi.single i (v i) + ·) ih
    rw [hlist, ← Fin.sum_univ_def]; ext j; simp [Pi.single_apply]
  have hφ : liftHom M₁ (Multiplicative.ofAdd v) = liftHom M₂ (Multiplicative.ofAdd v) := by
    rw [hv, map_list_prod, map_list_prod, List.map_map, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun i _ ↦ hsingle_z i (v i))
  exact congrArg ShiftSemidirect.mat hφ
end Generators

section Witness
private abbrev betaVar (i : Fin 2) : FractionRing (MvPolynomial (Fin 2) ℚ) :=
  algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X i)
private lemma betaPoly_ne_zero {p : MvPolynomial (Fin 2) ℚ} {pt : Fin 2 → ℚ}
    (hp : MvPolynomial.eval pt p ≠ 0) :
    algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ)) p ≠ 0 :=
  fun h ↦ hp <| by
    rw [IsFractionRing.injective (MvPolynomial (Fin 2) ℚ)
      (FractionRing (MvPolynomial (Fin 2) ℚ)) (h.trans (map_zero _).symm), map_zero]
private lemma betaVar_ne_zero (i : Fin 2) : betaVar i ≠ 0 :=
  betaPoly_ne_zero (pt := fun _ ↦ 1) (by simp)
private lemma betaVar_sum_ne_zero : betaVar 0 + betaVar 1 ≠ 0 := by
  have hp := betaPoly_ne_zero (p := MvPolynomial.X 0 + MvPolynomial.X 1) (pt := fun _ ↦ 1)
    (by norm_num)
  rwa [map_add] at hp
private lemma betaVar_sum_add_one_ne_zero : betaVar 0 + betaVar 1 + 1 ≠ 0 := by
  have hp := betaPoly_ne_zero (p := MvPolynomial.X 0 + MvPolynomial.X 1 + 1) (pt := fun _ ↦ 0)
    (by norm_num)
  rwa [map_add, map_add, map_one] at hp
private def betaGen (i : Fin 2) :
    Matrix.GeneralLinearGroup (Fin 2) (FractionRing (MvPolynomial (Fin 2) ℚ)) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.diagonal fun k : Fin 2 ↦
      if k = 0 then betaVar i / (betaVar 0 + betaVar 1) else betaVar 0 + betaVar 1)
    (by
      rw [Matrix.det_diagonal, Fin.prod_univ_two]
      simp only [Fin.isValue, ↓reduceIte, one_ne_zero, div_mul_cancel₀ _ betaVar_sum_ne_zero]
      exact betaVar_ne_zero i)
private def betaGauge :
    Matrix.GeneralLinearGroup (Fin 2) (FractionRing (MvPolynomial (Fin 2) ℚ)) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.of ![![1, betaVar 0], ![0, 1]]) (by simp [Matrix.det_fin_two_of])
private lemma betaGen_comm_zero_one :
    betaGen 0 * glMvRatShift (Pi.single 0 1) (betaGen 1) =
      betaGen 1 * glMvRatShift (Pi.single 1 1) (betaGen 0) := by
  apply Units.ext
  have hsum := betaVar_sum_ne_zero; have hsum1 := betaVar_sum_add_one_ne_zero
  have hmap : ∀ (v : Fin 2 → ℤ) (d : Fin 2 → FractionRing (MvPolynomial (Fin 2) ℚ)),
      matrixMvRatShift v (Matrix.diagonal d) = Matrix.diagonal (fun k ↦ mvRatShift v (d k)) := by
    intro v d; ext r s; by_cases hrs : r = s <;> simp [hrs, Matrix.diagonal]
  rw [Units.val_mul, Units.val_mul, val_glMvRatShift, val_glMvRatShift, betaGen, betaGen,
    Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Matrix.GeneralLinearGroup.val_mkOfDetNeZero,
    hmap, hmap, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext k
  by_cases hk : k = 0
  · subst hk
    have hs0 : ((Pi.single 0 1 : Fin 2 → ℤ) 0 : ℚ) = 1 := by simp
    have hs01 : ((Pi.single 0 1 : Fin 2 → ℤ) 1 : ℚ) = 0 := by simp
    have hs10 : ((Pi.single 1 1 : Fin 2 → ℤ) 0 : ℚ) = 0 := by simp
    have hs11 : ((Pi.single 1 1 : Fin 2 → ℤ) 1 : ℚ) = 1 := by simp
    simp only [↓reduceIte, map_div₀, map_add, betaVar, mvRatShift_algebraMap_X, hs0, hs01, hs10,
      hs11, MvPolynomial.C_0, add_zero, map_one]
    have hd1 : betaVar 0 + 1 + betaVar 1 = betaVar 0 + betaVar 1 + 1 := by simp [betaVar]; ring
    have hd2 : betaVar 0 + (betaVar 1 + 1) = betaVar 0 + betaVar 1 + 1 := by simp [betaVar]; ring
    change betaVar 0 / (betaVar 0 + betaVar 1) * (betaVar 1 / (betaVar 0 + 1 + betaVar 1)) =
      betaVar 1 / (betaVar 0 + betaVar 1) * (betaVar 0 / (betaVar 0 + (betaVar 1 + 1)))
    rw [hd1, hd2]; field_simp [hsum, hsum1]
  · have hs0 : ((Pi.single 0 1 : Fin 2 → ℤ) 0 : ℚ) = 1 := by simp
    have hs01 : ((Pi.single 0 1 : Fin 2 → ℤ) 1 : ℚ) = 0 := by simp
    have hs10 : ((Pi.single 1 1 : Fin 2 → ℤ) 0 : ℚ) = 0 := by simp
    have hs11 : ((Pi.single 1 1 : Fin 2 → ℤ) 1 : ℚ) = 1 := by simp
    simp only [hk, ↓reduceIte, map_add, betaVar, mvRatShift_algebraMap_X, hs0, hs01, hs10, hs11,
      MvPolynomial.C_0, add_zero, map_one]; ring
private lemma betaGen_comm (i j : Fin 2) :
    betaGen i * glMvRatShift (Pi.single i 1) (betaGen j) =
      betaGen j * glMvRatShift (Pi.single j 1) (betaGen i) := by
  fin_cases i <;> fin_cases j
  · rfl
  · exact betaGen_comm_zero_one
  · exact betaGen_comm_zero_one.symm
  · rfl

/-- Concrete non-degenerate $2$-dimensional rank-$2$ Beta–Pochhammer Conservative Matrix Field over
$\mathbb{Q}$ generated by coupled rational shift matrices in $x_0, x_1$. -/
@[no_expose] def betaPochhammerCMF : ConservativeMatrixField 2 2 ℚ :=
  (ofGenerators betaGen betaGen_comm).gauge betaGauge

/-- The witness `betaPochhammerCMF` is genuinely non-constant (`matrix (e_0) ≠ 1`). -/
theorem betaPochhammerCMF_matrix_ne_one :
    betaPochhammerCMF.matrix (Pi.single 0 1) ≠ 1 := by
  intro h
  have hdet := congrArg
    (fun g : Matrix.GeneralLinearGroup (Fin 2) (FractionRing (MvPolynomial (Fin 2) ℚ)) ↦ g.val.det)
    h
  have hUdet : betaGauge.val.det = 1 := by simp [betaGauge, Matrix.det_fin_two_of]
  have hUinv : (betaGauge⁻¹).val.det = 1 := by
    have hm := Matrix.det_mul (betaGauge⁻¹).val betaGauge.val
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one, hUdet, mul_one] at hm
    exact hm.symm
  simp only [betaPochhammerCMF, matrix_gauge, Units.val_mul, Matrix.det_mul, val_glMvRatShift,
    matrixMvRatShift_det, matrix_ofGenerators_single, hUinv, hUdet, map_one, one_mul, mul_one,
    Units.val_one, Matrix.det_one] at hdet
  rw [betaGen, Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Matrix.det_diagonal,
    Fin.prod_univ_two] at hdet
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, div_mul_cancel₀ _ betaVar_sum_ne_zero] at hdet
  have hx0 := IsFractionRing.injective (MvPolynomial (Fin 2) ℚ)
    (FractionRing (MvPolynomial (Fin 2) ℚ)) (hdet.trans (map_one _).symm)
  have hev := congrArg (MvPolynomial.eval fun _ : Fin 2 ↦ (0 : ℚ)) hx0
  norm_num at hev
end Witness
end ConservativeMatrixField

/-! ### 2. Symmetric square `Sym^2` of matrices, GL_2, and rank-2 CMFs (§2.3) -/

section Sym2
section CommRing
variable {R : Type*} [CommRing R]

/-- Symmetric-square matrix $\mathrm{Sym}^2(M) \in \mathrm{Mat}_{3 \times 3}(R)$ associated to a
$2 \times 2$ matrix $M$ acting on the right of a row basis $(u, v)$, inducing the right action on
$(u^2, u v, v^2)$. -/
def sym2Matrix (M : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of ![![M 0 0 ^ 2, M 0 0 * M 0 1, M 0 1 ^ 2],
    ![2 * M 0 0 * M 1 0, M 0 0 * M 1 1 + M 0 1 * M 1 0, 2 * M 0 1 * M 1 1],
    ![M 1 0 ^ 2, M 1 0 * M 1 1, M 1 1 ^ 2]]

/-- Definitional expansion of `sym2Matrix`. -/
theorem sym2Matrix_def (M : Matrix (Fin 2) (Fin 2) R) :
    sym2Matrix M = Matrix.of ![![M 0 0 ^ 2, M 0 0 * M 0 1, M 0 1 ^ 2],
      ![2 * M 0 0 * M 1 0, M 0 0 * M 1 1 + M 0 1 * M 1 0, 2 * M 0 1 * M 1 1],
      ![M 1 0 ^ 2, M 1 0 * M 1 1, M 1 1 ^ 2]] := rfl
@[simp, grind =] theorem sym2Matrix_zero_zero (M : Matrix (Fin 2) (Fin 2) R) :
    sym2Matrix M 0 0 = M 0 0 ^ 2 := rfl
@[simp, grind =] theorem sym2Matrix_zero_one (M : Matrix (Fin 2) (Fin 2) R) :
    sym2Matrix M 0 1 = M 0 0 * M 0 1 := rfl
@[simp, grind =] theorem sym2Matrix_zero_two (M : Matrix (Fin 2) (Fin 2) R) :
    sym2Matrix M 0 2 = M 0 1 ^ 2 := rfl
@[simp, grind =] theorem sym2Matrix_one_zero (M : Matrix (Fin 2) (Fin 2) R) :
    sym2Matrix M 1 0 = 2 * M 0 0 * M 1 0 := rfl
@[simp, grind =] theorem sym2Matrix_one_one (M : Matrix (Fin 2) (Fin 2) R) :
    sym2Matrix M 1 1 = M 0 0 * M 1 1 + M 0 1 * M 1 0 := rfl
@[simp, grind =] theorem sym2Matrix_one_two (M : Matrix (Fin 2) (Fin 2) R) :
    sym2Matrix M 1 2 = 2 * M 0 1 * M 1 1 := rfl
@[simp, grind =] theorem sym2Matrix_two_zero (M : Matrix (Fin 2) (Fin 2) R) :
    sym2Matrix M 2 0 = M 1 0 ^ 2 := rfl
@[simp, grind =] theorem sym2Matrix_two_one (M : Matrix (Fin 2) (Fin 2) R) :
    sym2Matrix M 2 1 = M 1 0 * M 1 1 := rfl
@[simp, grind =] theorem sym2Matrix_two_two (M : Matrix (Fin 2) (Fin 2) R) :
    sym2Matrix M 2 2 = M 1 1 ^ 2 := rfl

/-- Symmetric-square row vector $(u^2, u v, v^2)$ associated to a $1 \times 2$ row vector
$b = (u, v)$. -/
def sym2Row (b : Matrix Unit (Fin 2) R) : Matrix Unit (Fin 3) R :=
  Matrix.of fun _ ↦ ![b () 0 ^ 2, b () 0 * b () 1, b () 1 ^ 2]
/-- Definitional expansion of `sym2Row`. -/
theorem sym2Row_def (b : Matrix Unit (Fin 2) R) :
    sym2Row b = Matrix.of fun _ ↦ ![b () 0 ^ 2, b () 0 * b () 1, b () 1 ^ 2] := rfl
@[simp, grind =] theorem sym2Row_zero (b : Matrix Unit (Fin 2) R) (u : Unit) :
    sym2Row b u 0 = b u 0 ^ 2 := by cases u; rfl
@[simp, grind =] theorem sym2Row_one (b : Matrix Unit (Fin 2) R) (u : Unit) :
    sym2Row b u 1 = b u 0 * b u 1 := by cases u; rfl
@[simp, grind =] theorem sym2Row_two (b : Matrix Unit (Fin 2) R) (u : Unit) :
    sym2Row b u 2 = b u 1 ^ 2 := by cases u; rfl
@[simp, grind =] theorem sym2Row_smul (c : R) (b : Matrix Unit (Fin 2) R) :
    sym2Row (c • b) = (c ^ 2) • sym2Row b := by ext ⟨⟩ j; fin_cases j <;> simp <;> ring
@[simp, grind =] theorem sym2Row_map {S : Type*} [CommRing S] (f : R →+* S)
    (b : Matrix Unit (Fin 2) R) : (sym2Row b).map f = sym2Row (b.map f) := by
  ext ⟨⟩ j; fin_cases j <;> simp
/-- Right-action equivariance $\mathrm{Sym}^2(b) \, \mathrm{Sym}^2(M) = \mathrm{Sym}^2(b M)$. -/
@[simp, grind =] theorem sym2Row_mul_sym2Matrix (b : Matrix Unit (Fin 2) R)
    (M : Matrix (Fin 2) (Fin 2) R) : sym2Row b * sym2Matrix M = sym2Row (b * M) := by
  ext ⟨⟩ j; fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring
@[simp, grind =] theorem sym2Matrix_one : sym2Matrix (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
/-- Multiplicativity $\mathrm{Sym}^2(M N) = \mathrm{Sym}^2(M) \, \mathrm{Sym}^2(N)$. -/
@[simp, grind =] theorem sym2Matrix_mul (M N : Matrix (Fin 2) (Fin 2) R) :
    sym2Matrix (M * N) = sym2Matrix M * sym2Matrix N := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring
/-- Determinant identity $\det(\mathrm{Sym}^2(M)) = (\det M)^3$. -/
@[simp, grind =] theorem det_sym2Matrix (M : Matrix (Fin 2) (Fin 2) R) :
    (sym2Matrix M).det = M.det ^ 3 := by
  rw [Matrix.det_fin_three, Matrix.det_fin_two]
  simp only [sym2Matrix_zero_zero, sym2Matrix_zero_one, sym2Matrix_zero_two, sym2Matrix_one_zero,
    sym2Matrix_one_one, sym2Matrix_one_two, sym2Matrix_two_zero, sym2Matrix_two_one,
    sym2Matrix_two_two]; ring
@[simp, grind =] theorem sym2Matrix_smul (c : R) (M : Matrix (Fin 2) (Fin 2) R) :
    sym2Matrix (c • M) = (c ^ 2) • sym2Matrix M := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
@[simp, grind =] theorem sym2Matrix_map {S : Type*} [CommRing S] (f : R →+* S)
    (M : Matrix (Fin 2) (Fin 2) R) : (sym2Matrix M).map f = sym2Matrix (M.map f) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [map_ofNat]

/-- Symmetric-square group homomorphism $\mathrm{Sym}^2 : \mathrm{GL}_2(R) \to \mathrm{GL}_3(R)$. -/
def sym2GL : Matrix.GeneralLinearGroup (Fin 2) R →* Matrix.GeneralLinearGroup (Fin 3) R where
  toFun g :=
    { val := sym2Matrix (g : Matrix (Fin 2) (Fin 2) R)
      inv := sym2Matrix (↑g⁻¹ : Matrix (Fin 2) (Fin 2) R)
      val_inv := by rw [← sym2Matrix_mul, Units.mul_inv, sym2Matrix_one]
      inv_val := by rw [← sym2Matrix_mul, Units.inv_mul, sym2Matrix_one] }
  map_one' := Units.ext sym2Matrix_one
  map_mul' _ _ := Units.ext (sym2Matrix_mul _ _)
/-- Definitional expansion of `(sym2GL g : Matrix (Fin 3) (Fin 3) R)`. -/
theorem sym2GL_def (g : Matrix.GeneralLinearGroup (Fin 2) R) :
    ((sym2GL g : Matrix.GeneralLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) =
      sym2Matrix (g : Matrix (Fin 2) (Fin 2) R) := rfl
@[simp, grind =] theorem val_sym2GL (g : Matrix.GeneralLinearGroup (Fin 2) R) :
    ((sym2GL g : Matrix.GeneralLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) =
      sym2Matrix (g : Matrix (Fin 2) (Fin 2) R) := rfl
end CommRing
@[simp, grind =] theorem glMvRatShift_sym2GL {d : ℕ} {K : Type*} [Field K] (v : Fin d → ℤ)
    (g : Matrix.GeneralLinearGroup (Fin 2) (FractionRing (MvPolynomial (Fin d) K))) :
    glMvRatShift v (sym2GL g) = sym2GL (glMvRatShift v g) :=
  Units.ext (sym2Matrix_map (mvRatShift v).toRingHom _)

namespace ConservativeMatrixField
variable {d : ℕ} {K : Type*} [Field K]
/-- Symmetric square $\mathrm{Sym}^2(\mathcal{M})$ of a rank-$2$ Conservative Matrix Field. -/
def sym2 (M : ConservativeMatrixField d 2 K) : ConservativeMatrixField d 3 K where
  matrix v := sym2GL (M.matrix v)
  cocycle v w := by rw [M.cocycle, map_mul, glMvRatShift_sym2GL]
/-- Definitional expansion of `ConservativeMatrixField.sym2`. -/
theorem sym2_def (M : ConservativeMatrixField d 2 K) (v : Fin d → ℤ) :
    M.sym2.matrix v = sym2GL (M.matrix v) := rfl
@[simp, grind =] theorem matrix_sym2 (M : ConservativeMatrixField d 2 K) (v : Fin d → ℤ) :
    M.sym2.matrix v = sym2GL (M.matrix v) := rfl
/-- Compatibility of `ConservativeMatrixField.sym2` with coboundary gauge transformations. -/
theorem sym2_gauge (M : ConservativeMatrixField d 2 K)
    (U : Matrix.GeneralLinearGroup (Fin 2) (FractionRing (MvPolynomial (Fin d) K))) :
    (M.gauge U).sym2 = M.sym2.gauge (sym2GL U) := by ext v : 2; simp [map_mul, map_inv]
end ConservativeMatrixField
end Sym2

end
end Papers.arxiv_2604_09723
