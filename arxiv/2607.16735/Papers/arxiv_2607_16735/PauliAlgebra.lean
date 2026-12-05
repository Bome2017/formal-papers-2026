module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathieu Gaudreault, "Approximate
   thermodynamics of the two-dimensional Ising model in an external magnetic field",
   arXiv:2607.16735 (v1), https://arxiv.org/abs/2607.16735v1, DOI:
   https://doi.org/10.1088/1751-8121/adcd32. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Single-Site Pauli Algebra, Rotated Frame, and Involution Matrix Exponentials

This module develops the `Bool`-indexed `2 × 2` complex Pauli algebra, canonical bridges to
`pauliXMat`, `pauliYMat`, `pauliZMat`, and `TauCeti.pauli`, rotated-frame Pauli involutions
`pauliRotX` and `pauliRotZ`, and hyperbolic matrix exponential formulas for involutions
`A * A = 1`, supporting Mathieu Gaudreault, *Approximate thermodynamics of the two-dimensional
Ising model in an external magnetic field* (`arXiv:2607.16735v1`, `manuscript_v6.0.tex`).

## Main declarations

- `Papers.arxiv_2607_16735.boolFinTwoEquiv`: canonical bijection `Bool ≃ Fin 2`.
- `Papers.arxiv_2607_16735.pauliBoolI`, `Papers.arxiv_2607_16735.pauliBoolX`,
  `Papers.arxiv_2607_16735.pauliBoolY`, `Papers.arxiv_2607_16735.pauliBoolZ`:
  `Bool`-indexed `2 × 2` complex Pauli matrices `1, X, Y, Z`, with bridges to
  `pauliXMat`, `pauliYMat`, `pauliZMat`, and `TauCeti.pauli`.
- `Papers.arxiv_2607_16735.pauliRotX`, `Papers.arxiv_2607_16735.pauliRotZ`,
  `Papers.arxiv_2607_16735.pauliBoolY_mul_pauliRotZ`,
  `Papers.arxiv_2607_16735.pauliBoolY_mul_pauliRotX_mul_pauliBoolY`: rotated-frame Pauli
  involutions, anticommutation relations, and `Y`-conjugation identities.
- `Papers.arxiv_2607_16735.matrix_exp_smul_of_sq_eq_one`,
  `Papers.arxiv_2607_16735.matrix_exp_smul_real_of_sq_eq_one`,
  `Papers.arxiv_2607_16735.matrix_exp_real_smul_of_sq_eq_one`,
  `Papers.arxiv_2607_16735.exp_smul_add_of_sq_eq_one`,
  `Papers.arxiv_2607_16735.exp_smul_isHermitian`,
  `Papers.arxiv_2607_16735.exp_smul_posDef`: hyperbolic matrix exponentials for involutions,
  commuting sums, Hermiticity, and positive definiteness.

## Source correspondence

In `manuscript_v6.0.tex`:
- Section III.A (`lines 164–206`) and Supplementary Material (`lines 744–784`):
  - Pauli basis `\label{eq:pauli}` and `\label{eq:pauli_1d}`: `boolFinTwoEquiv`, `pauliBoolI`,
    `pauliBoolX`, `pauliBoolY`, `pauliBoolZ`, `reindex_boolFinTwoEquiv_pauli_combo`.
  - Rotated Pauli frame `\label{eq:rotFrame}`: `pauliRotX`, `pauliRotZ`, `pauliRotX_mul_self`,
    `pauliRotZ_mul_self`, `pauliRotX_mul_pauliRotZ_add`, `pauliRotZ_mul_pauliBoolY_add`,
    `pauliBoolY_mul_pauliRotZ`, `pauliBoolY_mul_pauliRotX_mul_pauliBoolY`.
  - Involution matrix exponentials (`lines 202, 217, 221, 775`): `matrix_exp_smul_of_sq_eq_one`,
    `matrix_exp_smul_real_of_sq_eq_one`, `matrix_exp_real_smul_of_sq_eq_one`,
    `exp_smul_add_of_sq_eq_one`, `exp_smul_isHermitian`, `exp_smul_posDef`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_16735

open QuantumInformation Matrix Complex
open scoped Matrix BigOperators Kronecker ComplexConjugate ComplexOrder

section SingleSitePauli

/-- Canonical equivalence between `Bool` and `Fin 2`, sending `false ↦ 0` and `true ↦ 1`. -/
def boolFinTwoEquiv : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := decide (i = 1)
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Explicit formula for `boolFinTwoEquiv`. -/
lemma boolFinTwoEquiv_def (b : Bool) : boolFinTwoEquiv b = if b then 1 else 0 := rfl

@[simp, grind =] lemma boolFinTwoEquiv_false : boolFinTwoEquiv false = 0 := rfl
@[simp, grind =] lemma boolFinTwoEquiv_true : boolFinTwoEquiv true = 1 := rfl
@[simp, grind =] lemma boolFinTwoEquiv_symm_zero : boolFinTwoEquiv.symm 0 = false := rfl
@[simp, grind =] lemma boolFinTwoEquiv_symm_one : boolFinTwoEquiv.symm 1 = true := rfl

/-- Identification of `boolFinTwoEquiv` with `finTwoEquiv.symm`. -/
lemma boolFinTwoEquiv_eq_finTwoEquiv_symm : boolFinTwoEquiv = finTwoEquiv.symm := by
  ext b; cases b <;> rfl

/-- The `Bool`-indexed `2 × 2` complex identity matrix `1`. -/
def pauliBoolI : Matrix Bool Bool ℂ := 1

/-- Definitional identification of `pauliBoolI` with the identity matrix `1`. -/
lemma pauliBoolI_def : pauliBoolI = (1 : Matrix Bool Bool ℂ) := rfl

/-- Entry formula for `pauliBoolI`. -/
lemma pauliBoolI_apply (a b : Bool) : pauliBoolI a b = if a = b then 1 else 0 := Matrix.one_apply

@[simp, grind =] lemma pauliBoolI_false_false : pauliBoolI false false = 1 := rfl
@[simp, grind =] lemma pauliBoolI_false_true : pauliBoolI false true = 0 := rfl
@[simp, grind =] lemma pauliBoolI_true_false : pauliBoolI true false = 0 := rfl
@[simp, grind =] lemma pauliBoolI_true_true : pauliBoolI true true = 1 := rfl

/-- The `Bool`-indexed `2 × 2` complex Pauli-`X` matrix `[[0, 1], [1, 0]]`. -/
def pauliBoolX : Matrix Bool Bool ℂ := Matrix.of fun a b ↦ if a = !b then 1 else 0

/-- Definitional formula for `pauliBoolX`. -/
lemma pauliBoolX_def : pauliBoolX = Matrix.of fun a b ↦ if a = !b then 1 else 0 := rfl

/-- Entry formula for `pauliBoolX`. -/
lemma pauliBoolX_apply (a b : Bool) : pauliBoolX a b = if a = !b then 1 else 0 := rfl

@[simp, grind =] lemma pauliBoolX_false_false : pauliBoolX false false = 0 := rfl
@[simp, grind =] lemma pauliBoolX_false_true : pauliBoolX false true = 1 := rfl
@[simp, grind =] lemma pauliBoolX_true_false : pauliBoolX true false = 1 := rfl
@[simp, grind =] lemma pauliBoolX_true_true : pauliBoolX true true = 0 := rfl

/-- The `Bool`-indexed `2 × 2` complex Pauli-`Y` matrix `[[0, -i], [i, 0]]`. -/
noncomputable def pauliBoolY : Matrix Bool Bool ℂ :=
  Matrix.of fun a b ↦ if a = !b then -Complex.I * (bitSpin a : ℂ) else 0

/-- Definitional formula for `pauliBoolY`. -/
lemma pauliBoolY_def :
    pauliBoolY = Matrix.of fun a b ↦ if a = !b then -Complex.I * (bitSpin a : ℂ) else 0 := rfl

/-- Entry formula for `pauliBoolY`. -/
lemma pauliBoolY_apply (a b : Bool) :
    pauliBoolY a b = if a = !b then -Complex.I * (bitSpin a : ℂ) else 0 := rfl

@[simp, grind =] lemma pauliBoolY_false_false : pauliBoolY false false = 0 := by
  simp [pauliBoolY_apply]
@[simp, grind =] lemma pauliBoolY_false_true : pauliBoolY false true = -Complex.I := by
  simp [pauliBoolY_apply]
@[simp, grind =] lemma pauliBoolY_true_false : pauliBoolY true false = Complex.I := by
  simp [pauliBoolY_apply]
@[simp, grind =] lemma pauliBoolY_true_true : pauliBoolY true true = 0 := by
  simp [pauliBoolY_apply]

/-- The `Bool`-indexed `2 × 2` complex Pauli-`Z` matrix `[[1, 0], [0, -1]]`. -/
noncomputable def pauliBoolZ : Matrix Bool Bool ℂ :=
  Matrix.of fun a b ↦ if a = b then (bitSpin a : ℂ) else 0

/-- Definitional formula for `pauliBoolZ`. -/
lemma pauliBoolZ_def : pauliBoolZ = Matrix.of fun a b ↦ if a = b then (bitSpin a : ℂ) else 0 := rfl

/-- Entry formula for `pauliBoolZ`. -/
lemma pauliBoolZ_apply (a b : Bool) : pauliBoolZ a b = if a = b then (bitSpin a : ℂ) else 0 := rfl

@[simp, grind =] lemma pauliBoolZ_false_false : pauliBoolZ false false = 1 := by
  simp [pauliBoolZ_apply]
@[simp, grind =] lemma pauliBoolZ_false_true : pauliBoolZ false true = 0 := by
  simp [pauliBoolZ_apply]
@[simp, grind =] lemma pauliBoolZ_true_false : pauliBoolZ true false = 0 := by
  simp [pauliBoolZ_apply]
@[simp, grind =] lemma pauliBoolZ_true_true : pauliBoolZ true true = -1 := by
  simp [pauliBoolZ_apply]

/-- Reindexing `pauliBoolI` along `boolFinTwoEquiv` yields the `Fin 2` identity matrix. -/
lemma reindex_boolFinTwoEquiv_pauliBoolI :
    Matrix.reindex boolFinTwoEquiv boolFinTwoEquiv pauliBoolI = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Reindexing `pauliBoolX` along `boolFinTwoEquiv` matches `pauliXMat` over `ℂ`. -/
lemma reindex_boolFinTwoEquiv_pauliBoolX :
    Matrix.reindex boolFinTwoEquiv boolFinTwoEquiv pauliBoolX = pauliXMat.map Complex.ofReal := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Reindexing `pauliBoolY` along `boolFinTwoEquiv` matches `pauliYMat`. -/
lemma reindex_boolFinTwoEquiv_pauliBoolY :
    Matrix.reindex boolFinTwoEquiv boolFinTwoEquiv pauliBoolY = pauliYMat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Reindexing `pauliBoolZ` along `boolFinTwoEquiv` matches `pauliZMat` over `ℂ`. -/
lemma reindex_boolFinTwoEquiv_pauliBoolZ :
    Matrix.reindex boolFinTwoEquiv boolFinTwoEquiv pauliBoolZ = pauliZMat.map Complex.ofReal := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Reindexing a real linear combination of `pauliBoolX`, `pauliBoolY`, and `pauliBoolZ` along
`boolFinTwoEquiv` recovers the Pauli map `TauCeti.pauli`. -/
lemma reindex_boolFinTwoEquiv_pauli_combo (x : Fin 3 → ℝ) :
    Matrix.reindex boolFinTwoEquiv boolFinTwoEquiv
      ((x 0 : ℂ) • pauliBoolX + (x 1 : ℂ) • pauliBoolY + (x 2 : ℂ) • pauliBoolZ) =
      TauCeti.pauli x := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [TauCeti.pauli_apply]
  · calc
      Matrix.reindex boolFinTwoEquiv boolFinTwoEquiv
          ((x 0 : ℂ) • pauliBoolX + (x 1 : ℂ) • pauliBoolY + (x 2 : ℂ) • pauliBoolZ) 0 1
        = (x 0 : ℂ) * 1 + (x 1 : ℂ) * (-Complex.I) + (x 2 : ℂ) * 0 := by simp
      _ = (x 0 : ℂ) - (x 1 : ℂ) * Complex.I := by ring
      _ = TauCeti.pauli x 0 1 := by simp [TauCeti.pauli_apply]
  · simp [TauCeti.pauli_apply]
  · simp [TauCeti.pauli_apply]

/-- Reindexing `pauliBoolX` along `boolFinTwoEquiv` yields `TauCeti.pauli ![1, 0, 0]`. -/
lemma reindex_boolFinTwoEquiv_pauliBoolX_eq_pauli :
    Matrix.reindex boolFinTwoEquiv boolFinTwoEquiv pauliBoolX = TauCeti.pauli ![1, 0, 0] := by
  simpa using reindex_boolFinTwoEquiv_pauli_combo ![1, 0, 0]

/-- Reindexing `pauliBoolY` along `boolFinTwoEquiv` yields `TauCeti.pauli ![0, 1, 0]`. -/
lemma reindex_boolFinTwoEquiv_pauliBoolY_eq_pauli :
    Matrix.reindex boolFinTwoEquiv boolFinTwoEquiv pauliBoolY = TauCeti.pauli ![0, 1, 0] := by
  simpa using reindex_boolFinTwoEquiv_pauli_combo ![0, 1, 0]

/-- Reindexing `pauliBoolZ` along `boolFinTwoEquiv` yields `TauCeti.pauli ![0, 0, 1]`. -/
lemma reindex_boolFinTwoEquiv_pauliBoolZ_eq_pauli :
    Matrix.reindex boolFinTwoEquiv boolFinTwoEquiv pauliBoolZ = TauCeti.pauli ![0, 0, 1] := by
  simpa using reindex_boolFinTwoEquiv_pauli_combo ![0, 0, 1]

@[simp] lemma pauliBoolI_mul (A : Matrix Bool Bool ℂ) : pauliBoolI * A = A := one_mul A
@[simp] lemma mul_pauliBoolI (A : Matrix Bool Bool ℂ) : A * pauliBoolI = A := mul_one A

/-- `pauliBoolI` is Hermitian. -/
lemma pauliBoolI_isHermitian : pauliBoolI.IsHermitian := Matrix.isHermitian_one
/-- `pauliBoolX` is Hermitian. -/
lemma pauliBoolX_isHermitian : pauliBoolX.IsHermitian := by
  ext a b; cases a <;> cases b <;> simp
/-- `pauliBoolY` is Hermitian. -/
lemma pauliBoolY_isHermitian : pauliBoolY.IsHermitian := by
  ext a b; cases a <;> cases b <;> simp
/-- `pauliBoolZ` is Hermitian. -/
lemma pauliBoolZ_isHermitian : pauliBoolZ.IsHermitian := by
  ext a b; cases a <;> cases b <;> simp

@[simp] lemma pauliBoolI_conjTranspose : pauliBoolIᴴ = pauliBoolI := pauliBoolI_isHermitian
@[simp] lemma pauliBoolX_conjTranspose : pauliBoolXᴴ = pauliBoolX := pauliBoolX_isHermitian
@[simp] lemma pauliBoolY_conjTranspose : pauliBoolYᴴ = pauliBoolY := pauliBoolY_isHermitian
@[simp] lemma pauliBoolZ_conjTranspose : pauliBoolZᴴ = pauliBoolZ := pauliBoolZ_isHermitian

@[simp] lemma pauliBoolI_transpose : pauliBoolIᵀ = pauliBoolI := Matrix.transpose_one
@[simp] lemma pauliBoolX_transpose : pauliBoolXᵀ = pauliBoolX := by
  ext a b; cases a <;> cases b <;> simp
@[simp] lemma pauliBoolY_transpose : pauliBoolYᵀ = -pauliBoolY := by
  ext a b; cases a <;> cases b <;> simp
@[simp] lemma pauliBoolZ_transpose : pauliBoolZᵀ = pauliBoolZ := by
  ext a b; cases a <;> cases b <;> simp

/-- `pauliBoolX` is an involution: `X * X = 1`. -/
@[simp] lemma pauliBoolX_mul_self : pauliBoolX * pauliBoolX = 1 := by
  ext a b; cases a <;> cases b <;> simp [Matrix.mul_apply]
/-- `pauliBoolY` is an involution: `Y * Y = 1`. -/
@[simp] lemma pauliBoolY_mul_self : pauliBoolY * pauliBoolY = 1 := by
  ext a b; cases a <;> cases b <;> simp [Matrix.mul_apply]
/-- `pauliBoolZ` is an involution: `Z * Z = 1`. -/
@[simp] lemma pauliBoolZ_mul_self : pauliBoolZ * pauliBoolZ = 1 := by
  ext a b; cases a <;> cases b <;> simp [Matrix.mul_apply]

lemma pauliBoolI_sq : pauliBoolI ^ 2 = 1 := by rw [pauliBoolI_def, one_pow]
lemma pauliBoolX_sq : pauliBoolX ^ 2 = 1 := by rw [sq, pauliBoolX_mul_self]
lemma pauliBoolY_sq : pauliBoolY ^ 2 = 1 := by rw [sq, pauliBoolY_mul_self]
lemma pauliBoolZ_sq : pauliBoolZ ^ 2 = 1 := by rw [sq, pauliBoolZ_mul_self]

/-- Pauli product `X * Y = i • Z`. -/
lemma pauliBoolX_mul_pauliBoolY : pauliBoolX * pauliBoolY = Complex.I • pauliBoolZ := by
  ext a b; cases a <;> cases b <;> simp [Matrix.mul_apply]
/-- Pauli product `Y * X = (-i) • Z`. -/
lemma pauliBoolY_mul_pauliBoolX : pauliBoolY * pauliBoolX = (-Complex.I) • pauliBoolZ := by
  ext a b; cases a <;> cases b <;> simp [Matrix.mul_apply]
/-- Pauli product `Y * Z = i • X`. -/
lemma pauliBoolY_mul_pauliBoolZ : pauliBoolY * pauliBoolZ = Complex.I • pauliBoolX := by
  ext a b; cases a <;> cases b <;> simp [Matrix.mul_apply]
/-- Pauli product `Z * Y = (-i) • X`. -/
lemma pauliBoolZ_mul_pauliBoolY : pauliBoolZ * pauliBoolY = (-Complex.I) • pauliBoolX := by
  ext a b; cases a <;> cases b <;> simp [Matrix.mul_apply]
/-- Pauli product `Z * X = i • Y`. -/
lemma pauliBoolZ_mul_pauliBoolX : pauliBoolZ * pauliBoolX = Complex.I • pauliBoolY := by
  ext a b; cases a <;> cases b <;> simp [Matrix.mul_apply]
/-- Pauli product `X * Z = (-i) • Y`. -/
lemma pauliBoolX_mul_pauliBoolZ : pauliBoolX * pauliBoolZ = (-Complex.I) • pauliBoolY := by
  ext a b; cases a <;> cases b <;> simp [Matrix.mul_apply]

@[simp] lemma pauliBoolX_mul_pauliBoolY_add_pauliBoolY_mul_pauliBoolX :
    pauliBoolX * pauliBoolY + pauliBoolY * pauliBoolX = 0 := by
  rw [pauliBoolX_mul_pauliBoolY, pauliBoolY_mul_pauliBoolX, neg_smul, add_neg_cancel]
@[simp] lemma pauliBoolY_mul_pauliBoolX_add_pauliBoolX_mul_pauliBoolY :
    pauliBoolY * pauliBoolX + pauliBoolX * pauliBoolY = 0 := by
  rw [add_comm, pauliBoolX_mul_pauliBoolY_add_pauliBoolY_mul_pauliBoolX]
@[simp] lemma pauliBoolY_mul_pauliBoolZ_add_pauliBoolZ_mul_pauliBoolY :
    pauliBoolY * pauliBoolZ + pauliBoolZ * pauliBoolY = 0 := by
  rw [pauliBoolY_mul_pauliBoolZ, pauliBoolZ_mul_pauliBoolY, neg_smul, add_neg_cancel]
@[simp] lemma pauliBoolZ_mul_pauliBoolY_add_pauliBoolY_mul_pauliBoolZ :
    pauliBoolZ * pauliBoolY + pauliBoolY * pauliBoolZ = 0 := by
  rw [add_comm, pauliBoolY_mul_pauliBoolZ_add_pauliBoolZ_mul_pauliBoolY]
@[simp] lemma pauliBoolZ_mul_pauliBoolX_add_pauliBoolX_mul_pauliBoolZ :
    pauliBoolZ * pauliBoolX + pauliBoolX * pauliBoolZ = 0 := by
  rw [pauliBoolZ_mul_pauliBoolX, pauliBoolX_mul_pauliBoolZ, neg_smul, add_neg_cancel]
@[simp] lemma pauliBoolX_mul_pauliBoolZ_add_pauliBoolZ_mul_pauliBoolX :
    pauliBoolX * pauliBoolZ + pauliBoolZ * pauliBoolX = 0 := by
  rw [add_comm, pauliBoolZ_mul_pauliBoolX_add_pauliBoolX_mul_pauliBoolZ]

@[simp] lemma pauliBoolI_trace : pauliBoolI.trace = 2 := by
  norm_num [Matrix.trace, Fintype.sum_bool]
@[simp] lemma pauliBoolX_trace : pauliBoolX.trace = 0 := by simp [Matrix.trace]
@[simp] lemma pauliBoolY_trace : pauliBoolY.trace = 0 := by simp [Matrix.trace]
@[simp] lemma pauliBoolZ_trace : pauliBoolZ.trace = 0 := by simp [Matrix.trace]

@[simp] lemma pauliBoolI_det : pauliBoolI.det = 1 := by rw [pauliBoolI_def, Matrix.det_one]
@[simp] lemma pauliBoolX_det : pauliBoolX.det = -1 := by
  rw [← Matrix.det_reindex_self boolFinTwoEquiv, reindex_boolFinTwoEquiv_pauliBoolX]
  simp [Matrix.det_fin_two]
@[simp] lemma pauliBoolY_det : pauliBoolY.det = -1 := by
  rw [← Matrix.det_reindex_self boolFinTwoEquiv, reindex_boolFinTwoEquiv_pauliBoolY, pauliYMat_det]
@[simp] lemma pauliBoolZ_det : pauliBoolZ.det = -1 := by
  rw [← Matrix.det_reindex_self boolFinTwoEquiv, reindex_boolFinTwoEquiv_pauliBoolZ]
  simp [Matrix.det_fin_two]

/-- The rotated Pauli-`X'` matrix `cos φ · X + sin φ · Z` in the `(X, Z)` plane. -/
noncomputable def pauliRotX (φ : ℝ) : Matrix Bool Bool ℂ :=
  (Real.cos φ : ℂ) • pauliBoolX + (Real.sin φ : ℂ) • pauliBoolZ

/-- Definitional formula for `pauliRotX`. -/
lemma pauliRotX_def (φ : ℝ) :
    pauliRotX φ = (Real.cos φ : ℂ) • pauliBoolX + (Real.sin φ : ℂ) • pauliBoolZ := rfl

/-- The rotated Pauli-`Z'` matrix `-sin φ · X + cos φ · Z` in the `(X, Z)` plane. -/
noncomputable def pauliRotZ (φ : ℝ) : Matrix Bool Bool ℂ :=
  -(Real.sin φ : ℂ) • pauliBoolX + (Real.cos φ : ℂ) • pauliBoolZ

/-- Definitional formula for `pauliRotZ`. -/
lemma pauliRotZ_def (φ : ℝ) :
    pauliRotZ φ = -(Real.sin φ : ℂ) • pauliBoolX + (Real.cos φ : ℂ) • pauliBoolZ := rfl

@[simp] lemma pauliRotX_zero : pauliRotX 0 = pauliBoolX := by simp [pauliRotX_def]
@[simp] lemma pauliRotZ_zero : pauliRotZ 0 = pauliBoolZ := by simp [pauliRotZ_def]

/-- For every real angle `φ`, `pauliRotX φ` is Hermitian. -/
lemma pauliRotX_isHermitian (φ : ℝ) : (pauliRotX φ).IsHermitian := by
  simp [Matrix.IsHermitian, pauliRotX_def, -Complex.ofReal_cos, -Complex.ofReal_sin]

/-- For every real angle `φ`, `pauliRotZ φ` is Hermitian. -/
lemma pauliRotZ_isHermitian (φ : ℝ) : (pauliRotZ φ).IsHermitian := by
  simp [Matrix.IsHermitian, pauliRotZ_def, -Complex.ofReal_cos, -Complex.ofReal_sin]

/-- For every real angle `φ`, `(cos φ · X + sin φ · Z)² = 1`. -/
@[simp] lemma pauliRotX_mul_self (φ : ℝ) : pauliRotX φ * pauliRotX φ = 1 := by
  have htrig : (Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq φ
  ext a b
  cases a <;> cases b <;>
    simp only [pauliRotX_def, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
      Fintype.sum_bool, pauliBoolX_false_false, pauliBoolX_false_true, pauliBoolX_true_false,
      pauliBoolX_true_true, pauliBoolZ_false_false, pauliBoolZ_false_true, pauliBoolZ_true_false,
      pauliBoolZ_true_true, Matrix.one_apply_eq, smul_eq_mul]
  · linear_combination htrig
  · change _ = (0 : ℂ); ring
  · change _ = (0 : ℂ); ring
  · linear_combination htrig

/-- For every real angle `φ`, `(-sin φ · X + cos φ · Z)² = 1`. -/
@[simp] lemma pauliRotZ_mul_self (φ : ℝ) : pauliRotZ φ * pauliRotZ φ = 1 := by
  have htrig : (Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq φ
  ext a b
  cases a <;> cases b <;>
    simp only [pauliRotZ_def, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
      Fintype.sum_bool, pauliBoolX_false_false, pauliBoolX_false_true, pauliBoolX_true_false,
      pauliBoolX_true_true, pauliBoolZ_false_false, pauliBoolZ_false_true, pauliBoolZ_true_false,
      pauliBoolZ_true_true, Matrix.one_apply_eq, smul_eq_mul]
  · linear_combination htrig
  · change _ = (0 : ℂ); ring
  · change _ = (0 : ℂ); ring
  · linear_combination htrig

/-- The rotated Pauli matrices `pauliRotX φ` and `pauliRotZ φ` anticommute. -/
@[simp] lemma pauliRotX_mul_pauliRotZ_add (φ : ℝ) :
    pauliRotX φ * pauliRotZ φ + pauliRotZ φ * pauliRotX φ = 0 := by
  ext a b
  cases a <;> cases b <;>
    simp only [pauliRotX_def, pauliRotZ_def, Matrix.mul_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.zero_apply, Fintype.sum_bool, pauliBoolX_false_false,
      pauliBoolX_false_true, pauliBoolX_true_false, pauliBoolX_true_true, pauliBoolZ_false_false,
      pauliBoolZ_false_true, pauliBoolZ_true_false, pauliBoolZ_true_true, smul_eq_mul] <;>
    ring

/-- `pauliRotZ φ` and `pauliBoolY` anticommute, forming a two-generator Clifford pair `(Z', Y)`. -/
@[simp] lemma pauliRotZ_mul_pauliBoolY_add (φ : ℝ) :
    pauliRotZ φ * pauliBoolY + pauliBoolY * pauliRotZ φ = 0 := by
  rw [pauliRotZ_def, add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
    mul_smul_comm, add_add_add_comm, ← smul_add, ← smul_add,
    pauliBoolX_mul_pauliBoolY_add_pauliBoolY_mul_pauliBoolX,
    pauliBoolZ_mul_pauliBoolY_add_pauliBoolY_mul_pauliBoolZ, smul_zero, smul_zero, add_zero]

/-- Product identity `Y * Z' = i • X'` relating the Clifford generator product `Γ₂ Γ₁ = Y Z'` to the
rotated generator `X'`. -/
lemma pauliBoolY_mul_pauliRotZ (φ : ℝ) :
    pauliBoolY * pauliRotZ φ = Complex.I • pauliRotX φ := by
  rw [pauliRotZ_def, pauliRotX_def, mul_add, mul_smul_comm, mul_smul_comm,
    pauliBoolY_mul_pauliBoolX, pauliBoolY_mul_pauliBoolZ, smul_add, smul_smul, smul_smul,
    smul_smul, smul_smul, add_comm]
  congr 1 <;> congr 1 <;> ring

/-- Conjugating `pauliRotX φ` by `pauliBoolY` negates it:
`pauliBoolY * pauliRotX φ * pauliBoolY = -pauliRotX φ`. -/
lemma pauliBoolY_mul_pauliRotX_mul_pauliBoolY (φ : ℝ) :
    pauliBoolY * pauliRotX φ * pauliBoolY = -pauliRotX φ := by
  have hxy : pauliBoolY * pauliBoolX * pauliBoolY = -pauliBoolX := by
    ext a b; cases a <;> cases b <;> simp [Matrix.mul_apply]
  have hzy : pauliBoolY * pauliBoolZ * pauliBoolY = -pauliBoolZ := by
    ext a b; cases a <;> cases b <;> simp [Matrix.mul_apply]
  rw [pauliRotX_def, mul_add, mul_smul_comm, mul_smul_comm, add_mul, smul_mul_assoc,
    smul_mul_assoc, hxy, hzy, smul_neg, smul_neg, ← neg_add]

end SingleSitePauli

section InvolutionMatrixExponential

private noncomputable def involutionSpectralAlgHom {𝕜 : Type*} [RCLike 𝕜]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι 𝕜} (hA : A * A = 1) :
    (𝕜 × 𝕜) →ₐ[𝕜] Matrix ι ι 𝕜 where
  toFun p := (p.1 / 2) • (1 + A) + (p.2 / 2) • (1 - A)
  map_one' := by
    rw [Prod.fst_one, Prod.snd_one, smul_add, smul_sub, add_add_sub_cancel, ← add_smul,
      add_halves, one_smul]
  map_mul' p q := by
    have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
    have hpp : (1 + A) * (1 + A) = (2 : 𝕜) • (1 + A) := by
      simp only [mul_add, add_mul, one_mul, mul_one, hA, two_smul]; abel
    have hmm : (1 - A) * (1 - A) = (2 : 𝕜) • (1 - A) := by
      simp only [mul_sub, sub_mul, one_mul, mul_one, hA, two_smul]; abel
    have hpm : (1 + A) * (1 - A) = 0 := by
      simp only [mul_sub, add_mul, one_mul, mul_one, hA]; abel
    have hmp : (1 - A) * (1 + A) = 0 := by
      simp only [mul_add, sub_mul, one_mul, mul_one, hA]; abel
    rw [mul_add, add_mul, add_mul]
    simp only [smul_mul_assoc, mul_smul_comm, hpp, hmm, hpm, hmp, smul_zero, add_zero, zero_add,
      smul_smul, Prod.fst_mul, Prod.snd_mul]
    congr 1 <;> congr 1 <;> field_simp
  map_zero' := by simp
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, add_div, add_smul]; abel
  commutes' c := by
    have hc1 : (algebraMap 𝕜 (𝕜 × 𝕜) c).1 = c := by simp [Algebra.algebraMap_eq_smul_one]
    have hc2 : (algebraMap 𝕜 (𝕜 × 𝕜) c).2 = c := by simp [Algebra.algebraMap_eq_smul_one]
    rw [hc1, hc2, Algebra.algebraMap_eq_smul_one, smul_add, smul_sub, add_add_sub_cancel,
      ← add_smul, add_halves]

private lemma matrix_exp_smul_involution {𝕜 : Type*} [RCLike 𝕜]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι 𝕜} (hA : A * A = 1) (b : 𝕜) :
    NormedSpace.exp (b • A) =
      ((NormedSpace.exp b + NormedSpace.exp (-b)) / 2) • 1 +
        ((NormedSpace.exp b - NormedSpace.exp (-b)) / 2) • A := by
  let φ := involutionSpectralAlgHom hA
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hcont : Continuous φ :=
    ((continuous_fst.div_const 2).smul continuous_const).add
      ((continuous_snd.div_const 2).smul continuous_const)
  have harg : φ (b, -b) = b • A := by
    ext i j
    simp only [φ, involutionSpectralAlgHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp; ring
  have hprod : NormedSpace.exp (b, -b) = (NormedSpace.exp b, NormedSpace.exp (-b)) :=
    Prod.ext (Prod.fst_exp (b, -b)) (Prod.snd_exp (b, -b))
  have hexp : NormedSpace.exp (b • A) = φ (NormedSpace.exp (b, -b)) := by
    rw [← harg]
    open scoped Matrix.Norms.Operator in
    exact (NormedSpace.map_exp φ hcont (b, -b)).symm
  rw [hexp, hprod]
  ext i j
  simp only [φ, involutionSpectralAlgHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp; ring

/-- **Hyperbolic Matrix Exponential of a Complex Involution**: for any finite index type `ι`,
complex matrix `A : Matrix ι ι ℂ` satisfying `A * A = 1`, and scalar `b : ℂ`,
`exp(b • A) = cosh b • 1 + sinh b • A`. -/
theorem matrix_exp_smul_of_sq_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A * A = 1) (b : ℂ) :
    NormedSpace.exp (b • A) = Complex.cosh b • 1 + Complex.sinh b • A := by
  rw [matrix_exp_smul_involution hA b, ← Complex.exp_eq_exp_ℂ, Complex.cosh, Complex.sinh]

/-- **Hyperbolic Matrix Exponential of a Real Involution**: for any finite index type `ι`,
real matrix `A : Matrix ι ι ℝ` satisfying `A * A = 1`, and scalar `b : ℝ`,
`exp(b • A) = cosh b • 1 + sinh b • A`. -/
theorem matrix_exp_smul_real_of_sq_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A * A = 1) (b : ℝ) :
    NormedSpace.exp (b • A) = Real.cosh b • 1 + Real.sinh b • A := by
  rw [matrix_exp_smul_involution hA b, ← Real.exp_eq_exp_ℝ, Real.cosh_eq, Real.sinh_eq]

/-- Specialization of `matrix_exp_smul_of_sq_eq_one` to real scalars `b : ℝ` acting on a complex
matrix involution `A : Matrix ι ι ℂ`. -/
lemma matrix_exp_real_smul_of_sq_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A * A = 1) (b : ℝ) :
    NormedSpace.exp (b • A) = Real.cosh b • 1 + Real.sinh b • A := by
  have h := matrix_exp_smul_of_sq_eq_one hA (b : ℂ)
  rwa [Complex.coe_smul, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, Complex.coe_smul,
    Complex.coe_smul] at h

/-- **Matrix Exponential of a Scaled Sum of Commuting Involutions**: if `A * A = 1`, `B * B = 1`,
and `Commute A B`, then
`exp(b • (A + B)) = cosh(b)² • 1 + sinh(b)² • (A * B) + (cosh b * sinh b) • (A + B)`. -/
theorem exp_smul_add_of_sq_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A * A = 1) (hB : B * B = 1) (hAB : Commute A B) (b : ℂ) :
    NormedSpace.exp (b • (A + B)) =
      (Complex.cosh b ^ 2) • 1 + (Complex.sinh b ^ 2) • (A * B) +
        (Complex.cosh b * Complex.sinh b) • (A + B) := by
  rw [smul_add, Matrix.exp_add_of_commute _ _ (hAB.smul_left b |>.smul_right b),
    matrix_exp_smul_of_sq_eq_one hA, matrix_exp_smul_of_sq_eq_one hB, mul_add, add_mul, add_mul]
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, sq]
  rw [smul_add (Complex.cosh b * Complex.sinh b) A B,
    mul_comm (Complex.sinh b) (Complex.cosh b)]
  abel

/-- If `A : Matrix ι ι ℂ` is Hermitian and `b : ℝ`, then `exp((b : ℂ) • A)` is Hermitian. -/
theorem exp_smul_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (b : ℝ) :
    (NormedSpace.exp ((b : ℂ) • A)).IsHermitian := by
  refine Matrix.IsHermitian.exp ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.eq]

/-- If `A : Matrix ι ι ℂ` is Hermitian and `b : ℝ`, then `exp((b : ℂ) • A)` is positive definite. -/
theorem exp_smul_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (b : ℝ) :
    (NormedSpace.exp ((b : ℂ) • A)).PosDef := by
  let M : Matrix ι ι ℂ := NormedSpace.exp (((b / 2 : ℝ) : ℂ) • A)
  have hM_herm : M.IsHermitian := exp_smul_isHermitian hA (b / 2)
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp (Matrix.isUnit_exp _)
  have hM_inj : Function.Injective M.mulVec := fun x y hxy ↦ by
    calc
      x = (M⁻¹ * M) *ᵥ x := by rw [Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]
      _ = M⁻¹ *ᵥ (M *ᵥ y) := by rw [← Matrix.mulVec_mulVec, hxy]
      _ = y := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]
  have hsq : Mᴴ * M = NormedSpace.exp ((b : ℂ) • A) := by
    rw [hM_herm.eq, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
    congr 2; push_cast; ring
  exact hsq ▸ Matrix.PosDef.conjTranspose_mul_self M hM_inj

end InvolutionMatrixExponential

end Papers.arxiv_2607_16735
