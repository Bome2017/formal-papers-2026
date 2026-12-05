module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gérard Letac, Mauro Piccioni, Jacek
   Wesołowski, "GIG random matrices and a Yang-Baxter extension of the Matsumoto-Yor property",
   arXiv:2602.12713, https://arxiv.org/abs/2602.12713. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Star.Module
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
import PaperLib.Analysis.Matrix.Cholesky
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Shared Definitions and Cone-Invariance Lemmas for Matrix GIG Transformations

This module defines the ambient space of real symmetric `r × r` matrices, its open cone of
symmetric positive definite matrices, and the matrix-variate quadrirational transformations
`phiMap` and `psiMap` studied by Letac, Piccioni, and Wesołowski, together with their
commutation (`mul_one_add_smul_mul`, `mul_inv_one_add_smul_mul`, `det_one_add_smul_mul_comm`),
positivity (`posDef_smul_add`, `psiMap_posDef`, `phiMap_posDef`), conjugation, involution,
determinant, and trace conservation identities proved under standard Lean axioms.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_12713

open Matrix

section SymmetricCone

/-- The real vector space of symmetric `r × r` matrices. -/
abbrev SymMat (r : ℕ) := selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ)

/-- The cone of symmetric positive definite `r × r` matrices. -/
def posDefCone (r : ℕ) : Set (SymMat r) :=
  {x : SymMat r | (x : Matrix (Fin r) (Fin r) ℝ).PosDef}

/-- Definitional unfolding of `posDefCone`. -/
theorem posDefCone_def (r : ℕ) :
    posDefCone r = {x : SymMat r | (x : Matrix (Fin r) (Fin r) ℝ).PosDef} :=
  rfl

/-- Membership in `posDefCone r` is positive definiteness of the underlying matrix. -/
@[simp]
theorem mem_posDefCone_iff {r : ℕ} {x : SymMat r} :
    x ∈ posDefCone r ↔ (x : Matrix (Fin r) (Fin r) ℝ).PosDef :=
  Iff.rfl

/-- The underlying matrix of an element of `SymMat r` equals its transpose. -/
theorem symMat_transpose {r : ℕ} (x : SymMat r) :
    (x : Matrix (Fin r) (Fin r) ℝ)ᵀ = x := by
  have h : star (x : Matrix (Fin r) (Fin r) ℝ) = x := x.prop
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

/-- Every element of `SymMat r` is symmetric as a matrix. -/
theorem symMat_isSymm {r : ℕ} (x : SymMat r) :
    (x : Matrix (Fin r) (Fin r) ℝ).IsSymm :=
  symMat_transpose x

/-- The identity matrix belongs to `posDefCone r`. -/
theorem one_mem_posDefCone (r : ℕ) :
    (⟨1, by
      rw [← Submodule.mem_toAddSubgroup, selfAdjoint.toAddSubgroup_submodule]
      exact IsSelfAdjoint.one _⟩ : SymMat r) ∈ posDefCone r :=
  Matrix.PosDef.one

/-- Orthogonal projection `A ↦ (A + Aᵀ) / 2` onto the symmetric subspace `SymMat r`. -/
def symProj {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) : SymMat r :=
  ⟨(2 : ℝ)⁻¹ • (A + Aᵀ), by
    rw [← Submodule.mem_toAddSubgroup, selfAdjoint.toAddSubgroup_submodule,
      selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul,
      Matrix.transpose_add, Matrix.transpose_transpose, add_comm]⟩

/-- Definitional unfolding of `symProj`. -/
theorem symProj_def {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) :
    (symProj A : Matrix (Fin r) (Fin r) ℝ) = (2 : ℝ)⁻¹ • (A + Aᵀ) :=
  rfl

/-- The symmetric projection of a symmetric matrix recovers the matrix. -/
theorem coe_symProj_of_isSymm {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.IsSymm) :
    (symProj A : Matrix (Fin r) (Fin r) ℝ) = A := by
  rw [symProj_def, hA.eq, ← two_smul ℝ A, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

/-- The symmetric projection of a positive definite matrix recovers the matrix. -/
theorem coe_symProj_of_posDef {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.PosDef) :
    (symProj A : Matrix (Fin r) (Fin r) ℝ) = A :=
  coe_symProj_of_isSymm hA.isHermitian

end SymmetricCone

section Maps

/-- The matrix-variate quadrirational transformation `ϕ^{(α,β)}` on `r × r` matrices. -/
def phiMap {r : ℕ} (α β : ℝ) (x y : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ :=
  (y * (1 + α • (x * y))⁻¹ * (1 + β • (x * y)),
   x * (1 + β • (y * x))⁻¹ * (1 + α • (y * x)))

/-- Definitional unfolding of `phiMap`. -/
theorem phiMap_def {r : ℕ} (α β : ℝ) (x y : Matrix (Fin r) (Fin r) ℝ) :
    phiMap α β x y =
      (y * (1 + α • (x * y))⁻¹ * (1 + β • (x * y)),
       x * (1 + β • (y * x))⁻¹ * (1 + α • (y * x))) :=
  rfl

/-- First coordinate of `phiMap`. -/
theorem phiMap_fst {r : ℕ} (α β : ℝ) (x y : Matrix (Fin r) (Fin r) ℝ) :
    (phiMap α β x y).1 = y * (1 + α • (x * y))⁻¹ * (1 + β • (x * y)) :=
  rfl

/-- Second coordinate of `phiMap`. -/
theorem phiMap_snd {r : ℕ} (α β : ℝ) (x y : Matrix (Fin r) (Fin r) ℝ) :
    (phiMap α β x y).2 = x * (1 + β • (y * x))⁻¹ * (1 + α • (y * x)) :=
  rfl

/-- The conjugate matrix-variate quadrirational transformation `ψ^{(α,β)}` on `r × r` matrices. -/
def psiMap {r : ℕ} (α β : ℝ) (x y : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ :=
  ((α • x + y)⁻¹ * (β • x + y) * y⁻¹,
   (α • x + y)⁻¹ * (β • x + y) * x⁻¹)

/-- Definitional unfolding of `psiMap`. -/
theorem psiMap_def {r : ℕ} (α β : ℝ) (x y : Matrix (Fin r) (Fin r) ℝ) :
    psiMap α β x y =
      ((α • x + y)⁻¹ * (β • x + y) * y⁻¹,
       (α • x + y)⁻¹ * (β • x + y) * x⁻¹) :=
  rfl

/-- First coordinate of `psiMap`. -/
theorem psiMap_fst {r : ℕ} (α β : ℝ) (x y : Matrix (Fin r) (Fin r) ℝ) :
    (psiMap α β x y).1 = (α • x + y)⁻¹ * (β • x + y) * y⁻¹ :=
  rfl

/-- Second coordinate of `psiMap`. -/
theorem psiMap_snd {r : ℕ} (α β : ℝ) (x y : Matrix (Fin r) (Fin r) ℝ) :
    (psiMap α β x y).2 = (α • x + y)⁻¹ * (β • x + y) * x⁻¹ :=
  rfl

/-- Restriction of `phiMap` to `SymMat r × SymMat r` via symmetric projection. -/
def symPhi {r : ℕ} (α β : ℝ) (x y : SymMat r) : SymMat r × SymMat r :=
  (symProj (phiMap α β x y).1, symProj (phiMap α β x y).2)

/-- Restriction of `psiMap` to `SymMat r × SymMat r` via symmetric projection. -/
def symPsi {r : ℕ} (α β : ℝ) (x y : SymMat r) : SymMat r × SymMat r :=
  (symProj (psiMap α β x y).1, symProj (psiMap α β x y).2)

/-- Definitional unfolding of `symPhi`. -/
theorem symPhi_def {r : ℕ} (α β : ℝ) (x y : SymMat r) :
    symPhi α β x y = (symProj (phiMap α β x y).1, symProj (phiMap α β x y).2) :=
  rfl

/-- Definitional unfolding of `symPsi`. -/
theorem symPsi_def {r : ℕ} (α β : ℝ) (x y : SymMat r) :
    symPsi α β x y = (symProj (psiMap α β x y).1, symProj (psiMap α β x y).2) :=
  rfl

end Maps

section Commutation

private theorem isUnit_det_of_isUnit {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} (hA : IsUnit A) :
    IsUnit A.det :=
  (_root_.Matrix.isUnit_iff_isUnit_det A).mp hA

private theorem isUnit_of_isUnit_det {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} (hA : IsUnit A.det) :
    IsUnit A :=
  (_root_.Matrix.isUnit_iff_isUnit_det A).mpr hA

private theorem mul_inv_of_isUnit {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} (hA : IsUnit A) :
    A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A (isUnit_det_of_isUnit hA)

private theorem inv_mul_of_isUnit {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} (hA : IsUnit A) :
    A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A (isUnit_det_of_isUnit hA)

private theorem inv_inv_of_isUnit {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} (hA : IsUnit A) :
    A⁻¹⁻¹ = A := by
  let _ := hA.invertible
  exact Matrix.inv_inv_of_invertible A

/-- Push-through identity `s * (1 + c • (t * s)) = (1 + c • (s * t)) * s`. -/
theorem mul_one_add_smul_mul {n R : Type*} [Fintype n] [DecidableEq n] [CommSemiring R]
    (c : R) (s t : Matrix n n R) :
    s * (1 + c • (t * s)) = (1 + c • (s * t)) * s := by
  rw [mul_add, mul_one, mul_smul_comm, ← mul_assoc, add_mul, one_mul, smul_mul_assoc]

/-- Inverse push-through identity `s * (1 + c • (t * s))⁻¹ = (1 + c • (s * t))⁻¹ * s`. -/
theorem mul_inv_one_add_smul_mul {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {c : R} {s t : Matrix n n R}
    (hts : IsUnit (1 + c • (t * s))) (hst : IsUnit (1 + c • (s * t))) :
    s * (1 + c • (t * s))⁻¹ = (1 + c • (s * t))⁻¹ * s := by
  refine hst.mul_left_cancel (hts.mul_right_cancel ?_)
  calc
    (1 + c • (s * t)) * (s * (1 + c • (t * s))⁻¹) * (1 + c • (t * s))
        = (1 + c • (s * t)) * s * ((1 + c • (t * s))⁻¹ * (1 + c • (t * s))) := by
            simp only [mul_assoc]
    _ = (1 + c • (s * t)) * s := by
            rw [inv_mul_of_isUnit hts, mul_one]
    _ = s * (1 + c • (t * s)) := (mul_one_add_smul_mul c s t).symm
    _ = (1 + c • (s * t)) * ((1 + c • (s * t))⁻¹ * s) * (1 + c • (t * s)) := by
            rw [← mul_assoc (1 + c • (s * t)), mul_inv_of_isUnit hst, one_mul]

/-- Sylvester determinant identity `(1 + c • (x * y)).det = (1 + c • (y * x)).det`. -/
theorem det_one_add_smul_mul_comm {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (c : R) (x y : Matrix n n R) :
    (1 + c • (x * y)).det = (1 + c • (y * x)).det := by
  rw [← smul_mul_assoc, Matrix.det_one_add_mul_comm, mul_smul_comm]

end Commutation

section Positivity

/-- If `x` and `y` are positive definite and `0 ≤ α`, then `α • x + y` is positive definite. -/
theorem posDef_smul_add {n : Type*}
    {x y : Matrix n n ℝ} (hx : x.PosDef) (hy : y.PosDef) {α : ℝ} (hα : 0 ≤ α) :
    (α • x + y).PosDef :=
  Matrix.PosDef.posSemidef_add (hx.posSemidef.smul hα) hy

/-- If `x` and `y` are positive definite and `0 ≤ α`, then `α • x + y` is invertible. -/
theorem isUnit_smul_add {n : Type*} [Fintype n] [DecidableEq n]
    {x y : Matrix n n ℝ} (hx : x.PosDef) (hy : y.PosDef) {α : ℝ} (hα : 0 ≤ α) :
    IsUnit (α • x + y) :=
  (posDef_smul_add hx hy hα).isUnit

/-- If `x` and `y` are positive definite and `0 ≤ c`, then `1 + c • (x * y)` is invertible. -/
theorem isUnit_one_add_smul_mul {r : ℕ} {x y : Matrix (Fin r) (Fin r) ℝ}
    (hx : x.PosDef) (hy : y.PosDef) {c : ℝ} (hc : 0 ≤ c) :
    IsUnit (1 + c • (x * y)) := by
  obtain ⟨L, _, _, rfl⟩ := hx.posSemidef.exists_isLowerTriangular_mul_transpose_self
  have hLLt : IsUnit (L * Lᵀ) := hx.isUnit
  have hLdet : IsUnit L.det := by
    have hdet := isUnit_det_of_isUnit hLLt
    rw [Matrix.det_mul, Matrix.det_transpose] at hdet
    exact isUnit_of_mul_isUnit_left hdet
  have hL : IsUnit L := isUnit_of_isUnit_det hLdet
  have hLtYL : (Lᵀ * y * L).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hy.posSemidef.conjTranspose_mul_mul_same L
  have hM : IsUnit (1 + c • (Lᵀ * y * L)) := by
    rw [add_comm]
    exact (Matrix.PosDef.posSemidef_add (hLtYL.smul hc) Matrix.PosDef.one).isUnit
  have h_eq : 1 + c • (L * Lᵀ * y) = L * (1 + c • (Lᵀ * y * L)) * L⁻¹ := by
    calc
      1 + c • (L * Lᵀ * y)
          = L * L⁻¹ + c • (L * (Lᵀ * y * (L * L⁻¹))) := by
              rw [mul_inv_of_isUnit hL, mul_one]
              simp only [mul_assoc]
      _ = L * (1 + c • (Lᵀ * y * L)) * L⁻¹ := by
              rw [mul_add, add_mul, mul_one]
              simp only [mul_assoc, mul_smul_comm, smul_mul_assoc]
  rw [h_eq]
  exact (hL.mul hM).mul (Matrix.isUnit_nonsing_inv_iff.mpr hL)

/-- Partial-fraction decomposition of `(psiMap α β x y).1` when `α ≠ 0`. -/
theorem psiMap_fst_eq_alt {r : ℕ} {α β : ℝ} {x y : Matrix (Fin r) (Fin r) ℝ}
    (hα : α ≠ 0) (hsum : IsUnit (α • x + y)) (hy : IsUnit y) :
    (psiMap α β x y).1 = (β / α) • y⁻¹ + (1 - β / α) • (α • x + y)⁻¹ := by
  have hlin : β • x + y = (β / α) • (α • x + y) + (1 - β / α) • y := by
    rw [smul_add, smul_smul, div_mul_cancel₀ _ hα, add_assoc, ← add_smul,
      add_sub_cancel, one_smul]
  rw [psiMap_fst, hlin, Matrix.mul_add, Matrix.add_mul, mul_smul_comm,
    smul_mul_assoc, inv_mul_of_isUnit hsum, one_mul,
    mul_smul_comm, smul_mul_assoc, Matrix.mul_assoc, mul_inv_of_isUnit hy, mul_one]

/-- Partial-fraction decomposition of `(psiMap α β x y).2`. -/
theorem psiMap_snd_eq_alt {r : ℕ} {α β : ℝ} {x y : Matrix (Fin r) (Fin r) ℝ}
    (hsum : IsUnit (α • x + y)) (hx : IsUnit x) :
    (psiMap α β x y).2 = x⁻¹ + (β - α) • (α • x + y)⁻¹ := by
  have hlin : β • x + y = (α • x + y) + (β - α) • x := by
    rw [sub_smul]
    abel
  rw [psiMap_snd, hlin, Matrix.mul_add, Matrix.add_mul, inv_mul_of_isUnit hsum,
    one_mul, mul_smul_comm, smul_mul_assoc, Matrix.mul_assoc,
    mul_inv_of_isUnit hx, mul_one]

/-- Formula for `(psiMap 0 β x y).1` when `y` is positive definite. -/
theorem psiMap_fst_eq_zero_left {r : ℕ} {β : ℝ} {x y : Matrix (Fin r) (Fin r) ℝ}
    (hy : y.PosDef) :
    (psiMap 0 β x y).1 = y⁻¹ + β • (y⁻¹ * x * y⁻¹) := by
  rw [psiMap_fst, zero_smul, zero_add, Matrix.mul_add, Matrix.add_mul,
    mul_smul_comm, smul_mul_assoc, inv_mul_of_isUnit hy.isUnit, one_mul, add_comm]

private theorem posDef_inv_add_smul_mul_add_smul {r : ℕ} {α β : ℝ}
    {Z : Matrix (Fin r) (Fin r) ℝ} (hZ : Z.PosDef) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ((α • (1 : Matrix (Fin r) (Fin r) ℝ) + Z)⁻¹ * (β • 1 + Z)).PosDef := by
  have hαZ : (α • (1 : Matrix (Fin r) (Fin r) ℝ) + Z).PosDef :=
    posDef_smul_add Matrix.PosDef.one hZ hα
  have hZsymm : Zᵀ = Z := by
    have h := Matrix.IsHermitian.eq hZ.isHermitian
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hprod_eq :
      (β • (1 : Matrix (Fin r) (Fin r) ℝ) + Z) * (α • 1 + Z) =
        (α * β) • 1 + (α + β) • Z + Z * Zᵀ := by
    rw [hZsymm, mul_add, add_mul, add_mul, smul_mul_assoc, mul_smul_comm,
      smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, one_mul, mul_one,
      mul_comm β α, add_smul]
    abel
  have hZZt : (Z * Zᵀ).PosDef := by
    have hinj : Function.Injective Z.vecMul :=
      Matrix.vecMul_injective_iff_isUnit.mpr hZ.isUnit
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.mul_conjTranspose_self Z hinj
  have hprod_pos : ((β • (1 : Matrix (Fin r) (Fin r) ℝ) + Z) * (α • 1 + Z)).PosDef := by
    rw [hprod_eq]
    exact Matrix.PosDef.add_posSemidef hZZt
      ((Matrix.PosDef.one.posSemidef.smul (mul_nonneg hα hβ)).add
        (hZ.posSemidef.smul (add_nonneg hα hβ))) |>.add_posSemidef
      Matrix.PosSemidef.zero |> fun _ =>
      Matrix.PosDef.posSemidef_add
        ((Matrix.PosDef.one.posSemidef.smul (mul_nonneg hα hβ)).add
          (hZ.posSemidef.smul (add_nonneg hα hβ))) hZZt
  have hinv_symm : (α • (1 : Matrix (Fin r) (Fin r) ℝ) + Z)⁻¹ᵀ =
      (α • (1 : Matrix (Fin r) (Fin r) ℝ) + Z)⁻¹ := by
    have h := Matrix.IsHermitian.eq hαZ.inv.isHermitian
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hconj : ((α • (1 : Matrix (Fin r) (Fin r) ℝ) + Z)⁻¹ *
      ((β • 1 + Z) * (α • 1 + Z)) * (α • 1 + Z)⁻¹).PosDef := by
    have h1 := hprod_pos.mul_mul_conjTranspose_same
      (B := (α • (1 : Matrix (Fin r) (Fin r) ℝ) + Z)⁻¹)
      (Matrix.vecMul_injective_iff_isUnit.mpr hαZ.inv.isUnit)
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, hinv_symm] using h1
  have hcancel :
      (α • (1 : Matrix (Fin r) (Fin r) ℝ) + Z)⁻¹ *
        ((β • 1 + Z) * (α • 1 + Z)) * (α • 1 + Z)⁻¹ =
      (α • 1 + Z)⁻¹ * (β • 1 + Z) := by
    calc
      (α • (1 : Matrix (Fin r) (Fin r) ℝ) + Z)⁻¹ *
          ((β • 1 + Z) * (α • 1 + Z)) * (α • 1 + Z)⁻¹
          = (α • 1 + Z)⁻¹ * (β • 1 + Z) * ((α • 1 + Z) * (α • 1 + Z)⁻¹) := by
              simp only [mul_assoc]
      _ = (α • 1 + Z)⁻¹ * (β • 1 + Z) := by
              rw [mul_inv_of_isUnit hαZ.isUnit, mul_one]
  rwa [hcancel] at hconj

private theorem posDef_psiMap_snd {r : ℕ} {α β : ℝ} {x y : Matrix (Fin r) (Fin r) ℝ}
    (hx : x.PosDef) (hy : y.PosDef) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (psiMap α β x y).2.PosDef := by
  obtain ⟨L, _, _, rfl⟩ := hx.posSemidef.exists_isLowerTriangular_mul_transpose_self
  have hLLt : IsUnit (L * Lᵀ) := hx.isUnit
  have hLdet : IsUnit L.det := by
    have hdet := isUnit_det_of_isUnit hLLt
    rw [Matrix.det_mul, Matrix.det_transpose] at hdet
    exact isUnit_of_mul_isUnit_left hdet
  have hL : IsUnit L := isUnit_of_isUnit_det hLdet
  have hLinv : IsUnit L⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hL
  set Z : Matrix (Fin r) (Fin r) ℝ := L⁻¹ * y * L⁻¹ᵀ
  have hZ : Z.PosDef := by
    simpa [Z, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hy.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff_isUnit.mpr hLinv)
  have hmid : ((α • (1 : Matrix (Fin r) (Fin r) ℝ) + Z)⁻¹ * (β • 1 + Z)).PosDef :=
    posDef_inv_add_smul_mul_add_smul hZ hα hβ
  have hconj :
      (L⁻¹ᵀ * ((α • (1 : Matrix (Fin r) (Fin r) ℝ) + Z)⁻¹ * (β • 1 + Z)) * L⁻¹).PosDef := by
    have h1 := hmid.conjTranspose_mul_mul_same (B := L⁻¹)
      (Matrix.mulVec_injective_iff_isUnit.mpr hLinv)
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h1
  have hL_y_Lt : L * Z * Lᵀ = y := by
    calc
      L * (L⁻¹ * y * L⁻¹ᵀ) * Lᵀ
          = (L * L⁻¹) * y * (L⁻¹ᵀ * Lᵀ) := by simp only [mul_assoc]
      _ = y := by
          rw [mul_inv_of_isUnit hL, one_mul, ← Matrix.transpose_mul,
            mul_inv_of_isUnit hL, Matrix.transpose_one, mul_one]
  have hα_fac : α • (L * Lᵀ) + y = L * (α • (1 : Matrix (Fin r) (Fin r) ℝ) + Z) * Lᵀ := by
    calc
      α • (L * Lᵀ) + y = α • (L * 1 * Lᵀ) + L * Z * Lᵀ := by
        rw [mul_one, hL_y_Lt]
      _ = L * (α • (1 : Matrix (Fin r) (Fin r) ℝ) + Z) * Lᵀ := by
        rw [mul_add, add_mul, ← smul_mul_assoc, ← mul_smul_comm]
  have hβ_fac : β • (L * Lᵀ) + y = L * (β • (1 : Matrix (Fin r) (Fin r) ℝ) + Z) * Lᵀ := by
    calc
      β • (L * Lᵀ) + y = β • (L * 1 * Lᵀ) + L * Z * Lᵀ := by
        rw [mul_one, hL_y_Lt]
      _ = L * (β • (1 : Matrix (Fin r) (Fin r) ℝ) + Z) * Lᵀ := by
        rw [mul_add, add_mul, ← smul_mul_assoc, ← mul_smul_comm]
  have h_eq : (psiMap α β (L * Lᵀ) y).2 =
      L⁻¹ᵀ * ((α • (1 : Matrix (Fin r) (Fin r) ℝ) + Z)⁻¹ * (β • 1 + Z)) * L⁻¹ := by
    rw [psiMap_snd, hα_fac, hβ_fac, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
      Matrix.mul_inv_rev]
    calc
      Lᵀ⁻¹ * ((α • (1 : Matrix (Fin r) (Fin r) ℝ) + Z)⁻¹ * L⁻¹) *
          (L * (β • 1 + Z) * Lᵀ) * (Lᵀ⁻¹ * L⁻¹)
          = L⁻¹ᵀ * ((α • 1 + Z)⁻¹ * (L⁻¹ * L) * (β • 1 + Z) * (Lᵀ * Lᵀ⁻¹) * L⁻¹) := by
              rw [Matrix.transpose_nonsing_inv]
              simp only [mul_assoc]
      _ = L⁻¹ᵀ * ((α • (1 : Matrix (Fin r) (Fin r) ℝ) + Z)⁻¹ * (β • 1 + Z)) * L⁻¹ := by
              have hLt : IsUnit Lᵀ := isUnit_of_isUnit_det
                (by rw [Matrix.det_transpose]; exact hLdet)
              rw [inv_mul_of_isUnit hL, mul_one, mul_inv_of_isUnit hLt, mul_one]
              simp only [mul_assoc]
  rwa [h_eq]

/-- Cone invariance of `psiMap`: if `x, y` are positive definite and `α, β ≥ 0`, then both
components of `psiMap α β x y` are positive definite. -/
theorem psiMap_posDef {r : ℕ} {α β : ℝ} {x y : Matrix (Fin r) (Fin r) ℝ}
    (hx : x.PosDef) (hy : y.PosDef) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (psiMap α β x y).1.PosDef ∧ (psiMap α β x y).2.PosDef := by
  refine ⟨?_, posDef_psiMap_snd hx hy hα hβ⟩
  by_cases hα0 : α = 0
  · subst hα0
    rw [psiMap_fst_eq_zero_left hy]
    have hconj : (y⁻¹ * x * y⁻¹).PosSemidef := by
      have hyinv : y⁻¹ᵀ = y⁻¹ := by
        have h := Matrix.IsHermitian.eq hy.inv.isHermitian
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial, hyinv] using
        hx.posSemidef.conjTranspose_mul_mul_same y⁻¹
    exact Matrix.PosDef.add_posSemidef hy.inv (hconj.smul hβ)
  · by_cases hβ0 : β = 0
    · subst hβ0
      rw [psiMap_fst_eq_alt hα0 (isUnit_smul_add hx hy hα) hy.isUnit]
      simp only [zero_div, zero_smul, sub_zero, one_smul, zero_add]
      exact (posDef_smul_add hx hy hα).inv
    · have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
      have hβ_pos : 0 < β := lt_of_le_of_ne hβ (Ne.symm hβ0)
      have h1 : α • x + y = α • (α⁻¹ • y + x) := by
        rw [smul_add, smul_smul, mul_inv_cancel₀ hα0, one_smul, add_comm]
      have h2 : β • x + y = β • (β⁻¹ • y + x) := by
        rw [smul_add, smul_smul, mul_inv_cancel₀ hβ0, one_smul, add_comm]
      have hsum_pos : (α⁻¹ • y + x).PosDef :=
        posDef_smul_add hy hx (inv_nonneg.mpr hα)
      have h1inv : (α • (α⁻¹ • y + x))⁻¹ = α⁻¹ • (α⁻¹ • y + x)⁻¹ := by
        refine Matrix.inv_eq_left_inv ?_
        rw [smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hα0, one_smul,
          inv_mul_of_isUnit hsum_pos.isUnit]
      have h_swap : (psiMap α β x y).1 = (β / α) • (psiMap α⁻¹ β⁻¹ y x).2 := by
        rw [psiMap_fst, psiMap_snd, h1, h2, h1inv,
          smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
          smul_smul, div_eq_inv_mul]
      rw [h_swap]
      exact (posDef_psiMap_snd hy hx (inv_nonneg.mpr hα) (inv_nonneg.mpr hβ)).smul
        (div_pos hβ_pos hα_pos)

end Positivity

section ConjugationInvolutionInvariants

/-- Conjugation relation `\psi^{(\alpha,\beta)}(x, y) = \theta(\phi^{(\alpha,\beta)}(x, y^{-1}))`
under invertibility assumptions. -/
theorem psiMap_eq_conj_phiMap_of_isUnit {r : ℕ} {α β : ℝ} {x y : Matrix (Fin r) (Fin r) ℝ}
    (hy : IsUnit y) (hβ : IsUnit (β • x + y)) :
    psiMap α β x y = ((phiMap α β x y⁻¹).1, (phiMap α β x y⁻¹).2⁻¹) := by
  have h1 : 1 + α • (x * y⁻¹) = (α • x + y) * y⁻¹ := by
    rw [add_mul, smul_mul_assoc, mul_inv_of_isUnit hy, add_comm]
  have h2 : 1 + β • (x * y⁻¹) = (β • x + y) * y⁻¹ := by
    rw [add_mul, smul_mul_assoc, mul_inv_of_isUnit hy, add_comm]
  have h3 : 1 + β • (y⁻¹ * x) = y⁻¹ * (β • x + y) := by
    rw [mul_add, mul_smul_comm, inv_mul_of_isUnit hy, add_comm]
  have h4 : 1 + α • (y⁻¹ * x) = y⁻¹ * (α • x + y) := by
    rw [mul_add, mul_smul_comm, inv_mul_of_isUnit hy, add_comm]
  ext1
  · simp only [psiMap_fst, phiMap_fst, h1, h2, Matrix.mul_inv_rev, inv_inv_of_isUnit hy]
    calc
      (α • x + y)⁻¹ * (β • x + y) * y⁻¹
          = (y⁻¹ * y) * (α • x + y)⁻¹ * (β • x + y) * y⁻¹ := by
              rw [inv_mul_of_isUnit hy, one_mul]
      _ = y⁻¹ * (y * (α • x + y)⁻¹) * ((β • x + y) * y⁻¹) := by
              simp only [mul_assoc]
  · simp only [psiMap_snd, phiMap_snd, h3, h4, Matrix.mul_inv_rev,
      inv_inv_of_isUnit hy, inv_inv_of_isUnit hβ]
    calc
      (α • x + y)⁻¹ * (β • x + y) * x⁻¹
          = (α • x + y)⁻¹ * (y * y⁻¹) * (β • x + y) * x⁻¹ := by
              rw [mul_inv_of_isUnit hy, mul_one]
      _ = (α • x + y)⁻¹ * y * (y⁻¹ * (β • x + y) * x⁻¹) := by
              simp only [mul_assoc]

/-- Conjugation relation `\psi^{(\alpha,\beta)}(x, y) = \theta(\phi^{(\alpha,\beta)}(x, y^{-1}))`
on the positive definite cone for `β ≥ 0`. -/
theorem psiMap_eq_conj_phiMap {r : ℕ} {α β : ℝ} {x y : Matrix (Fin r) (Fin r) ℝ}
    (hx : x.PosDef) (hy : y.PosDef) (hβ : 0 ≤ β) :
    psiMap α β x y = ((phiMap α β x y⁻¹).1, (phiMap α β x y⁻¹).2⁻¹) :=
  psiMap_eq_conj_phiMap_of_isUnit hy.isUnit (isUnit_smul_add hx hy hβ)

/-- Dual conjugation relation
`\phi^{(\alpha,\beta)}(x, y) = \theta(\psi^{(\alpha,\beta)}(x, y^{-1}))`
under invertibility assumptions. -/
theorem phiMap_eq_conj_psiMap_of_isUnit {r : ℕ} {α β : ℝ} {x y : Matrix (Fin r) (Fin r) ℝ}
    (hx : IsUnit x) (hy : IsUnit y)
    (hα : IsUnit (α • x + y⁻¹)) (hβ : IsUnit (β • x + y⁻¹)) :
    phiMap α β x y = ((psiMap α β x y⁻¹).1, (psiMap α β x y⁻¹).2⁻¹) := by
  have hyinv : IsUnit y⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hy
  have h := psiMap_eq_conj_phiMap_of_isUnit (α := α) hyinv hβ
  rw [inv_inv_of_isUnit hy] at h
  have h2 : (phiMap α β x y).2⁻¹ = (psiMap α β x y⁻¹).2 :=
    (congrArg (·.2) h).symm
  ext1
  · exact (congrArg (·.1) h).symm
  · rw [← h2, inv_inv_of_isUnit]
    have h1y : IsUnit (1 + α • (y * x)) := by
      have : α • x + y⁻¹ = y⁻¹ * (1 + α • (y * x)) := by
        rw [mul_add, mul_smul_comm, mul_one, ← mul_assoc, inv_mul_of_isUnit hy,
          one_mul, add_comm]
      rw [this] at hα
      exact isUnit_of_mul_isUnit_right hα
    have h2y : IsUnit (1 + β • (y * x)) := by
      have : β • x + y⁻¹ = y⁻¹ * (1 + β • (y * x)) := by
        rw [mul_add, mul_smul_comm, mul_one, ← mul_assoc, inv_mul_of_isUnit hy,
          one_mul, add_comm]
      rw [this] at hβ
      exact isUnit_of_mul_isUnit_right hβ
    rw [phiMap_snd]
    exact (hx.mul (Matrix.isUnit_nonsing_inv_iff.mpr h2y)).mul h1y

/-- Dual conjugation relation
`\phi^{(\alpha,\beta)}(x, y) = \theta(\psi^{(\alpha,\beta)}(x, y^{-1}))`
on the positive definite cone for `α, β ≥ 0`. -/
theorem phiMap_eq_conj_psiMap {r : ℕ} {α β : ℝ} {x y : Matrix (Fin r) (Fin r) ℝ}
    (hx : x.PosDef) (hy : y.PosDef) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    phiMap α β x y = ((psiMap α β x y⁻¹).1, (psiMap α β x y⁻¹).2⁻¹) :=
  phiMap_eq_conj_psiMap_of_isUnit hx.isUnit hy.isUnit
    (isUnit_smul_add hx hy.inv hα) (isUnit_smul_add hx hy.inv hβ)

/-- Cone invariance of `phiMap`: if `x, y` are positive definite and `α, β ≥ 0`, then both
components of `phiMap α β x y` are positive definite. -/
theorem phiMap_posDef {r : ℕ} {α β : ℝ} {x y : Matrix (Fin r) (Fin r) ℝ}
    (hx : x.PosDef) (hy : y.PosDef) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (phiMap α β x y).1.PosDef ∧ (phiMap α β x y).2.PosDef := by
  have hconj := phiMap_eq_conj_psiMap hx hy hα hβ
  have hpsi := psiMap_posDef hx hy.inv hα hβ
  rw [hconj]
  exact ⟨hpsi.1, hpsi.2.inv⟩

/-- First coordinate coercion of `symPhi` on `posDefCone r` for `α, β ≥ 0`. -/
@[simp]
theorem coe_symPhi_fst {r : ℕ} {α β : ℝ} {x y : SymMat r}
    (hx : x ∈ posDefCone r) (hy : y ∈ posDefCone r) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ((symPhi α β x y).1 : Matrix (Fin r) (Fin r) ℝ) = (phiMap α β x y).1 :=
  coe_symProj_of_posDef (phiMap_posDef hx hy hα hβ).1

/-- Second coordinate coercion of `symPhi` on `posDefCone r` for `α, β ≥ 0`. -/
@[simp]
theorem coe_symPhi_snd {r : ℕ} {α β : ℝ} {x y : SymMat r}
    (hx : x ∈ posDefCone r) (hy : y ∈ posDefCone r) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ((symPhi α β x y).2 : Matrix (Fin r) (Fin r) ℝ) = (phiMap α β x y).2 :=
  coe_symProj_of_posDef (phiMap_posDef hx hy hα hβ).2

/-- First coordinate coercion of `symPsi` on `posDefCone r` for `α, β ≥ 0`. -/
@[simp]
theorem coe_symPsi_fst {r : ℕ} {α β : ℝ} {x y : SymMat r}
    (hx : x ∈ posDefCone r) (hy : y ∈ posDefCone r) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ((symPsi α β x y).1 : Matrix (Fin r) (Fin r) ℝ) = (psiMap α β x y).1 :=
  coe_symProj_of_posDef (psiMap_posDef hx hy hα hβ).1

/-- Second coordinate coercion of `symPsi` on `posDefCone r` for `α, β ≥ 0`. -/
@[simp]
theorem coe_symPsi_snd {r : ℕ} {α β : ℝ} {x y : SymMat r}
    (hx : x ∈ posDefCone r) (hy : y ∈ posDefCone r) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ((symPsi α β x y).2 : Matrix (Fin r) (Fin r) ℝ) = (psiMap α β x y).2 :=
  coe_symProj_of_posDef (psiMap_posDef hx hy hα hβ).2

/-- Invariance of `posDefCone r` under `symPhi` for `α, β ≥ 0`. -/
theorem symPhi_mem_posDefCone {r : ℕ} {α β : ℝ} {x y : SymMat r}
    (hx : x ∈ posDefCone r) (hy : y ∈ posDefCone r) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (symPhi α β x y).1 ∈ posDefCone r ∧ (symPhi α β x y).2 ∈ posDefCone r := by
  rw [mem_posDefCone_iff, mem_posDefCone_iff, coe_symPhi_fst hx hy hα hβ,
    coe_symPhi_snd hx hy hα hβ]
  exact phiMap_posDef hx hy hα hβ

/-- Invariance of `posDefCone r` under `symPsi` for `α, β ≥ 0`. -/
theorem symPsi_mem_posDefCone {r : ℕ} {α β : ℝ} {x y : SymMat r}
    (hx : x ∈ posDefCone r) (hy : y ∈ posDefCone r) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (symPsi α β x y).1 ∈ posDefCone r ∧ (symPsi α β x y).2 ∈ posDefCone r := by
  rw [mem_posDefCone_iff, mem_posDefCone_iff, coe_symPsi_fst hx hy hα hβ,
    coe_symPsi_snd hx hy hα hβ]
  exact psiMap_posDef hx hy hα hβ

/-- Product swap identity `(phiMap α β x y).1 * (phiMap α β x y).2 = y * x`. -/
theorem phiMap_fst_mul_snd {r : ℕ} {α β : ℝ} {x y : Matrix (Fin r) (Fin r) ℝ}
    (hαxy : IsUnit (1 + α • (x * y))) (hβyx : IsUnit (1 + β • (y * x))) :
    (phiMap α β x y).1 * (phiMap α β x y).2 = y * x := by
  rw [phiMap_fst, phiMap_snd]
  calc
    y * (1 + α • (x * y))⁻¹ * (1 + β • (x * y)) *
        (x * (1 + β • (y * x))⁻¹ * (1 + α • (y * x)))
        = y * (1 + α • (x * y))⁻¹ * ((1 + β • (x * y)) * x) *
            (1 + β • (y * x))⁻¹ * (1 + α • (y * x)) := by
              simp only [mul_assoc]
    _ = y * (1 + α • (x * y))⁻¹ * (x * ((1 + β • (y * x)) * (1 + β • (y * x))⁻¹)) *
          (1 + α • (y * x)) := by
              rw [← mul_one_add_smul_mul β x y]
              simp only [mul_assoc]
    _ = y * ((1 + α • (x * y))⁻¹ * (x * (1 + α • (y * x)))) := by
              rw [mul_inv_of_isUnit hβyx, mul_one]
              simp only [mul_assoc]
    _ = y * (((1 + α • (x * y))⁻¹ * (1 + α • (x * y))) * x) := by
              rw [mul_one_add_smul_mul α x y, ← mul_assoc (1 + α • (x * y))⁻¹]
    _ = y * x := by
              rw [inv_mul_of_isUnit hαxy, one_mul]

/-- Product swap identity `(phiMap α β x y).2 * (phiMap α β x y).1 = x * y`. -/
theorem phiMap_snd_mul_fst {r : ℕ} {α β : ℝ} {x y : Matrix (Fin r) (Fin r) ℝ}
    (hβyx : IsUnit (1 + β • (y * x))) (hαxy : IsUnit (1 + α • (x * y))) :
    (phiMap α β x y).2 * (phiMap α β x y).1 = x * y := by
  have hswap : (phiMap α β x y).2 = (phiMap β α y x).1 := rfl
  have hswap' : (phiMap α β x y).1 = (phiMap β α y x).2 := rfl
  rw [hswap, hswap']
  exact phiMap_fst_mul_snd hβyx hαxy

/-- `phiMap α β` is an involution on invertible pairs with invertible denominators. -/
theorem phiMap_involutive_of_isUnit {r : ℕ} {α β : ℝ} {x y : Matrix (Fin r) (Fin r) ℝ}
    (hαxy : IsUnit (1 + α • (x * y))) (hβyx : IsUnit (1 + β • (y * x))) :
    phiMap α β (phiMap α β x y).1 (phiMap α β x y).2 = (x, y) := by
  have huv : (phiMap α β x y).1 * (phiMap α β x y).2 = y * x :=
    phiMap_fst_mul_snd hαxy hβyx
  have hvu : (phiMap α β x y).2 * (phiMap α β x y).1 = x * y :=
    phiMap_snd_mul_fst hβyx hαxy
  have hαyx : IsUnit (1 + α • (y * x)) :=
    isUnit_of_isUnit_det
      (by rw [← det_one_add_smul_mul_comm]; exact isUnit_det_of_isUnit hαxy)
  have hβxy : IsUnit (1 + β • (x * y)) :=
    isUnit_of_isUnit_det
      (by rw [det_one_add_smul_mul_comm]; exact isUnit_det_of_isUnit hβyx)
  ext1
  · rw [phiMap_fst, huv, phiMap_snd]
    calc
      x * (1 + β • (y * x))⁻¹ * (1 + α • (y * x)) *
          (1 + α • (y * x))⁻¹ * (1 + β • (y * x))
          = x * (1 + β • (y * x))⁻¹ *
              ((1 + α • (y * x)) * (1 + α • (y * x))⁻¹) * (1 + β • (y * x)) := by
                simp only [mul_assoc]
      _ = x * ((1 + β • (y * x))⁻¹ * (1 + β • (y * x))) := by
                rw [mul_inv_of_isUnit hαyx, mul_one, mul_assoc]
      _ = x := by
                rw [inv_mul_of_isUnit hβyx, mul_one]
  · rw [phiMap_snd, hvu, phiMap_fst]
    calc
      y * (1 + α • (x * y))⁻¹ * (1 + β • (x * y)) *
          (1 + β • (x * y))⁻¹ * (1 + α • (x * y))
          = y * (1 + α • (x * y))⁻¹ *
              ((1 + β • (x * y)) * (1 + β • (x * y))⁻¹) * (1 + α • (x * y)) := by
                simp only [mul_assoc]
      _ = y * ((1 + α • (x * y))⁻¹ * (1 + α • (x * y))) := by
                rw [mul_inv_of_isUnit hβxy, mul_one, mul_assoc]
      _ = y := by
                rw [inv_mul_of_isUnit hαxy, mul_one]

/-- `phiMap α β` is an involution on `posDefCone r × posDefCone r` for `α, β ≥ 0`. -/
theorem phiMap_involutive {r : ℕ} {α β : ℝ} {x y : SymMat r}
    (hx : x ∈ posDefCone r) (hy : y ∈ posDefCone r) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    phiMap α β (phiMap α β x y).1 (phiMap α β x y).2 =
      ((x : Matrix (Fin r) (Fin r) ℝ), (y : Matrix (Fin r) (Fin r) ℝ)) :=
  phiMap_involutive_of_isUnit
    (isUnit_one_add_smul_mul hx hy hα) (isUnit_one_add_smul_mul hy hx hβ)

/-- `psiMap α β` is an involution on `posDefCone r × posDefCone r` for `α, β ≥ 0`. -/
theorem psiMap_involutive {r : ℕ} {α β : ℝ} {x y : SymMat r}
    (hx : x ∈ posDefCone r) (hy : y ∈ posDefCone r) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    psiMap α β (psiMap α β x y).1 (psiMap α β x y).2 =
      ((x : Matrix (Fin r) (Fin r) ℝ), (y : Matrix (Fin r) (Fin r) ℝ)) := by
  have hpsi := psiMap_posDef hx hy hα hβ
  have hconj1 := psiMap_eq_conj_phiMap (α := α) hx hy hβ
  have hconj2 := psiMap_eq_conj_phiMap (α := α) hpsi.1 hpsi.2 hβ
  have hu : (psiMap α β x y).1 = (phiMap α β x (y : Matrix (Fin r) (Fin r) ℝ)⁻¹).1 :=
    congrArg (·.1) hconj1
  have hv_inv : (psiMap α β x y).2⁻¹ = (phiMap α β x (y : Matrix (Fin r) (Fin r) ℝ)⁻¹).2 := by
    have hv := congrArg (·.2) hconj1
    rw [hv, inv_inv_of_isUnit (phiMap_posDef hx hy.inv hα hβ).2.isUnit]
  have hinv_phi := phiMap_involutive_of_isUnit
    (isUnit_one_add_smul_mul hx hy.inv hα) (isUnit_one_add_smul_mul hy.inv hx hβ)
  rw [hconj2, hu, hv_inv]
  ext1
  · exact congrArg (·.1) hinv_phi
  · rw [congrArg (·.2) hinv_phi, inv_inv_of_isUnit hy.isUnit]

/-- `symPhi α β` is an involution on `posDefCone r × posDefCone r` for `α, β ≥ 0`. -/
theorem symPhi_involutive {r : ℕ} {α β : ℝ} {x y : SymMat r}
    (hx : x ∈ posDefCone r) (hy : y ∈ posDefCone r) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    symPhi α β (symPhi α β x y).1 (symPhi α β x y).2 = (x, y) := by
  have hmem := symPhi_mem_posDefCone hx hy hα hβ
  have hinv := phiMap_involutive hx hy hα hβ
  ext1
  · apply Subtype.ext
    rw [coe_symPhi_fst hmem.1 hmem.2 hα hβ, coe_symPhi_fst hx hy hα hβ,
      coe_symPhi_snd hx hy hα hβ]
    exact congrArg (·.1) hinv
  · apply Subtype.ext
    rw [coe_symPhi_snd hmem.1 hmem.2 hα hβ, coe_symPhi_fst hx hy hα hβ,
      coe_symPhi_snd hx hy hα hβ]
    exact congrArg (·.2) hinv

/-- `symPsi α β` is an involution on `posDefCone r × posDefCone r` for `α, β ≥ 0`. -/
theorem symPsi_involutive {r : ℕ} {α β : ℝ} {x y : SymMat r}
    (hx : x ∈ posDefCone r) (hy : y ∈ posDefCone r) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    symPsi α β (symPsi α β x y).1 (symPsi α β x y).2 = (x, y) := by
  have hmem := symPsi_mem_posDefCone hx hy hα hβ
  have hinv := psiMap_involutive hx hy hα hβ
  ext1
  · apply Subtype.ext
    rw [coe_symPsi_fst hmem.1 hmem.2 hα hβ, coe_symPsi_fst hx hy hα hβ,
      coe_symPsi_snd hx hy hα hβ]
    exact congrArg (·.1) hinv
  · apply Subtype.ext
    rw [coe_symPsi_snd hmem.1 hmem.2 hα hβ, coe_symPsi_fst hx hy hα hβ,
      coe_symPsi_snd hx hy hα hβ]
    exact congrArg (·.2) hinv

/-- Determinant product conservation `\det u \cdot \det v = \det x \cdot \det y` for
`(u, v) = phiMap α β x y`. -/
theorem det_phiMap_mul {r : ℕ} {α β : ℝ} {x y : Matrix (Fin r) (Fin r) ℝ}
    (hx : x.PosDef) (hy : y.PosDef) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (phiMap α β x y).1.det * (phiMap α β x y).2.det = x.det * y.det := by
  have hαxy : (1 + α • (x * y)).det ≠ 0 :=
    (isUnit_det_of_isUnit (isUnit_one_add_smul_mul hx hy hα)).ne_zero
  have hβyx : (1 + β • (y * x)).det ≠ 0 :=
    (isUnit_det_of_isUnit (isUnit_one_add_smul_mul hy hx hβ)).ne_zero
  rw [phiMap_fst, phiMap_snd, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_nonsing_inv, Matrix.det_nonsing_inv, det_one_add_smul_mul_comm α x y,
    det_one_add_smul_mul_comm β x y]
  simp only [Ring.inverse_eq_inv]
  field_simp [hαxy, hβyx]
  rw [mul_right_comm y.det _ x.det,
    mul_div_cancel_right₀ _ (by rwa [← det_one_add_smul_mul_comm])]

/-- Determinant ratio identity `\det u \cdot \det y = \det v \cdot \det x` for
`(u, v) = psiMap α β x y`. -/
theorem det_psiMap_mul {r : ℕ} {α β : ℝ} {x y : Matrix (Fin r) (Fin r) ℝ}
    (hx : x.PosDef) (hy : y.PosDef) :
    (psiMap α β x y).1.det * y.det = (psiMap α β x y).2.det * x.det := by
  simp only [psiMap_fst, psiMap_snd, Matrix.det_mul, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv]
  have hx0 : x.det ≠ 0 := hx.det_pos.ne'
  have hy0 : y.det ≠ 0 := hy.det_pos.ne'
  field_simp [hx0, hy0]

/-- Linear combination identity `u⁻¹ + β • v⁻¹ = α • x + y` for `(u, v) = psiMap α β x y`. -/
theorem psiMap_inv_add_smul_inv {r : ℕ} {α β : ℝ} {x y : Matrix (Fin r) (Fin r) ℝ}
    (hx : IsUnit x) (hy : IsUnit y)
    (hα : IsUnit (α • x + y)) (hβ : IsUnit (β • x + y)) :
    (psiMap α β x y).1⁻¹ + β • (psiMap α β x y).2⁻¹ = α • x + y := by
  rw [psiMap_fst, psiMap_snd, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_inv_of_isUnit hx, inv_inv_of_isUnit hy,
    inv_inv_of_isUnit hα]
  calc
    y * ((β • x + y)⁻¹ * (α • x + y)) + β • (x * ((β • x + y)⁻¹ * (α • x + y)))
        = (y + β • x) * ((β • x + y)⁻¹ * (α • x + y)) := by
            rw [add_mul, ← smul_mul_assoc]
    _ = (β • x + y) * (β • x + y)⁻¹ * (α • x + y) := by
            rw [add_comm y, mul_assoc]
    _ = α • x + y := by
            rw [mul_inv_of_isUnit hβ, one_mul]

/-- Linear combination identity `α • u + v = x⁻¹ + β • y⁻¹` for `(u, v) = psiMap α β x y`. -/
theorem psiMap_smul_add {r : ℕ} {α β : ℝ} {x y : Matrix (Fin r) (Fin r) ℝ}
    (hx : IsUnit x) (hy : IsUnit y) (hα : IsUnit (α • x + y)) :
    α • (psiMap α β x y).1 + (psiMap α β x y).2 = x⁻¹ + β • y⁻¹ := by
  refine hα.mul_left_cancel ?_
  rw [psiMap_fst, psiMap_snd, mul_add, mul_smul_comm, ← mul_assoc (α • x + y),
    ← mul_assoc (α • x + y), ← mul_assoc (α • x + y), ← mul_assoc (α • x + y),
    mul_inv_of_isUnit hα, one_mul, mul_add, mul_smul_comm,
    add_mul, smul_mul_assoc, mul_inv_of_isUnit hy,
    add_mul, smul_mul_assoc, mul_inv_of_isUnit hx]
  simp only [smul_add, add_mul, smul_mul_assoc, mul_inv_of_isUnit hx,
    mul_inv_of_isUnit hy, smul_smul, mul_comm α β]
  abel

/-- Trace exponent conservation for `psiMap`: for `(u, v) = psiMap α β x y`,
`α tr(bu) + tr(au⁻¹) + tr(bv) + β tr(av⁻¹) = α tr(ax) + tr(bx⁻¹) + tr(ay) + β tr(by⁻¹)`. -/
theorem trace_psiMap_conservation {r : ℕ} {α β : ℝ} {x y : Matrix (Fin r) (Fin r) ℝ}
    (hx : x.PosDef) (hy : y.PosDef) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (a b : Matrix (Fin r) (Fin r) ℝ) :
    α * (b * (psiMap α β x y).1).trace + (a * (psiMap α β x y).1⁻¹).trace +
        (b * (psiMap α β x y).2).trace + β * (a * (psiMap α β x y).2⁻¹).trace =
      α * (a * x).trace + (b * x⁻¹).trace + (a * y).trace + β * (b * y⁻¹).trace := by
  have h1 := psiMap_inv_add_smul_inv hx.isUnit hy.isUnit
    (isUnit_smul_add hx hy hα) (isUnit_smul_add hx hy hβ)
  have h2 := psiMap_smul_add (β := β) hx.isUnit hy.isUnit (isUnit_smul_add hx hy hα)
  have ha : (a * ((psiMap α β x y).1⁻¹ + β • (psiMap α β x y).2⁻¹)).trace =
      (a * (α • x + y)).trace := congrArg Matrix.trace (congrArg (a * ·) h1)
  have hb : (b * (α • (psiMap α β x y).1 + (psiMap α β x y).2)).trace =
      (b * (x⁻¹ + β • y⁻¹)).trace := congrArg Matrix.trace (congrArg (b * ·) h2)
  simp only [Matrix.mul_add, mul_smul_comm, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul] at ha hb
  linarith

/-- Trace exponent conservation for `phiMap`: for `(u, v) = phiMap α β x y`,
`α tr(bu) + tr(au⁻¹) + β tr(av) + β tr(bv⁻¹) = α tr(ax) + tr(bx⁻¹) + β tr(by) + tr(ay⁻¹)`. -/
theorem trace_phiMap_conservation {r : ℕ} {α β : ℝ} {x y : Matrix (Fin r) (Fin r) ℝ}
    (hx : x.PosDef) (hy : y.PosDef) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (a b : Matrix (Fin r) (Fin r) ℝ) :
    α * (b * (phiMap α β x y).1).trace + (a * (phiMap α β x y).1⁻¹).trace +
        β * (a * (phiMap α β x y).2).trace + (b * (phiMap α β x y).2⁻¹).trace =
      α * (a * x).trace + (b * x⁻¹).trace + β * (b * y).trace + (a * y⁻¹).trace := by
  have hconj := phiMap_eq_conj_psiMap hx hy hα hβ
  have hpsi_pos := psiMap_posDef hx hy.inv hα hβ
  have hu : (phiMap α β x y).1 = (psiMap α β x y⁻¹).1 := congrArg (·.1) hconj
  have hv : (phiMap α β x y).2 = (psiMap α β x y⁻¹).2⁻¹ := congrArg (·.2) hconj
  have hvinv : (phiMap α β x y).2⁻¹ = (psiMap α β x y⁻¹).2 := by
    rw [hv, inv_inv_of_isUnit hpsi_pos.2.isUnit]
  have hcons := trace_psiMap_conservation hx hy.inv hα hβ a b
  rw [inv_inv_of_isUnit hy.isUnit] at hcons
  rw [hu, hvinv, hv]
  linarith

end ConjugationInvolutionInvariants

end Papers.arxiv_2602_12713
