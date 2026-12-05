module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Berti, Francesco Ghisoni,
   "Efficient Complex-Valued State Preparation on Bucket Brigade QRAM", arXiv:2604.25644v1,
   https://arxiv.org/abs/2604.25644v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Basis Encoding, Amplitude Encoding, and Cascades of Controlled Rotations

This module formalizes Section 3.1 (`def:basis_encoding`, `def:amplitude_encoding`) and
Section 3.2 (`def:cascade`, `lem:cascade`) of *Efficient Complex-Valued State Preparation on
Bucket Brigade QRAM* (`arXiv:2604.25644v1`) by Alessandro Berti and Francesco Ghisoni.

## Main definitions

* `Papers.arxiv_2604_25644.basisEncoding`: computational basis encoding `|x⟩` of an integer
  `x : Fin (2 ^ t)` into `Cslib.Quantum.Qubits t`.
* `Papers.arxiv_2604_25644.rowMajorIndex`, `Papers.arxiv_2604_25644.rowMajorEntry`:
  row-major flattening `z = i · 2^n + j` of a `2^m × 2^n` matrix.
* `Papers.arxiv_2604_25644.frobeniusNorm`: Frobenius norm `‖A‖_F = √(∑_{i,j} |a_{i,j}|^2)`.
* `Papers.arxiv_2604_25644.amplitudeEncoding`,
  `Papers.arxiv_2604_25644.matrixAmplitudeEncoding`,
  `Papers.arxiv_2604_25644.bipartiteMatrixAmplitudeEncoding`: vector and matrix amplitude
  encodings.
* `Papers.arxiv_2604_25644.ryGate`, `Papers.arxiv_2604_25644.phaseGate`,
  `Papers.arxiv_2604_25644.zGate`, `Papers.arxiv_2604_25644.ctrlGate`: single-qubit `R_y`,
  `P`, and `Z` gates and two-qubit controlled gates in `Cslib.Quantum.Gate`.
* `Papers.arxiv_2604_25644.magnitudeIncrement`, `Papers.arxiv_2604_25644.magnitudeDecode`,
  `Papers.arxiv_2604_25644.phaseIncrement`, `Papers.arxiv_2604_25644.phaseDecode`: unsigned
  fixed-point angle and phase conventions.
* `Papers.arxiv_2604_25644.cascadeCircuit`: cascade of `t` controlled rotations
  `∏_{j=0}^{t-1} C_{a_j} R_{↦ b}(Δ_j)` as a `Cslib.Quantum.Circuit`.

## Main results

* `Papers.arxiv_2604_25644.norm_amplitudeEncoding`,
  `Papers.arxiv_2604_25644.norm_matrixAmplitudeEncoding`: amplitude encodings of nonzero vectors
  and matrices are unit vectors.
* `Papers.arxiv_2604_25644.cascadeCircuit_eval_ket`,
  `Papers.arxiv_2604_25644.cascadeCircuit_ry_eval_ket_false`,
  `Papers.arxiv_2604_25644.cascadeCircuit_phase_eval_ket`,
  `Papers.arxiv_2604_25644.cascadeCircuit_depth_isBigO`: Lemma `lem:cascade` (cascade
  equivalence and `O(t)` depth).
-/

public section

namespace Papers.arxiv_2604_25644

open Cslib Cslib.Quantum Matrix Finset BigOperators

/-! ### Basis encoding, row-major indexing, and Frobenius norm -/

/-- Basis encoding (`def:basis_encoding`): represents an integer `x : Fin (2 ^ t)` as the
computational basis state `|x⟩` in `Qubits t`, where bit `j` has weight `2 ^ j` (so bit `t - 1`
is most significant and bit `0` is least significant). -/
noncomputable def basisEncoding {t : ℕ} (x : Fin (2 ^ t)) : Qubits t :=
  ket ((BitString.equivFin t).symm x)

/-- The `y`-th amplitude of `basisEncoding x` is `1` when `y` decodes to `x`, and `0` otherwise. -/
theorem basisEncoding_apply {t : ℕ} (x : Fin (2 ^ t)) (y : Fin t → Bool) :
    (basisEncoding x).ofLp y = if BitString.equivFin t y = x then 1 else 0 := by
  simp only [basisEncoding, ket_apply]
  exact if_congr (Equiv.eq_symm_apply (BitString.equivFin t)) rfl rfl

/-- Every computational basis encoding has unit norm. -/
@[simp]
theorem norm_basisEncoding {t : ℕ} (x : Fin (2 ^ t)) : ‖basisEncoding x‖ = 1 :=
  norm_ket _

/-- Row-major index `z = i · 2^n + j` for `i : Fin (2 ^ m)` and `j : Fin (2 ^ n)`. -/
def rowMajorIndex {m n : ℕ} (i : Fin (2 ^ m)) (j : Fin (2 ^ n)) : Fin (2 ^ (m + n)) :=
  ⟨i.val * 2 ^ n + j.val, by
    have hi : i.val + 1 ≤ 2 ^ m := i.isLt
    have hj : j.val < 2 ^ n := j.isLt
    calc i.val * 2 ^ n + j.val < i.val * 2 ^ n + 2 ^ n := Nat.add_lt_add_left hj _
      _ = (i.val + 1) * 2 ^ n := by ring
      _ ≤ 2 ^ m * 2 ^ n := Nat.mul_le_mul_right _ hi
      _ = 2 ^ (m + n) := (Nat.pow_add 2 m n).symm⟩

/-- Value of `rowMajorIndex`. -/
@[simp]
theorem val_rowMajorIndex {m n : ℕ} (i : Fin (2 ^ m)) (j : Fin (2 ^ n)) :
    (rowMajorIndex i j : ℕ) = i.val * 2 ^ n + j.val := by
  unfold rowMajorIndex
  rfl

/-- Row-major equivalence `(Fin (2 ^ m) × Fin (2 ^ n)) ≃ Fin (2 ^ (m + n))`. -/
def rowMajorEquiv (m n : ℕ) : Fin (2 ^ m) × Fin (2 ^ n) ≃ Fin (2 ^ (m + n)) where
  toFun p := rowMajorIndex p.1 p.2
  invFun z :=
    (⟨z.val / 2 ^ n, by
        have hz : z.val < 2 ^ m * 2 ^ n := by simpa [Nat.pow_add] using z.isLt
        exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩,
      ⟨z.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩)
  left_inv p := by
    ext
    · simp only [val_rowMajorIndex]
      rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos n), Nat.div_eq_of_lt p.2.isLt,
        Nat.add_zero]
    · simp only [val_rowMajorIndex]
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv z := by
    ext
    simp only [val_rowMajorIndex]
    rw [Nat.mul_comm, Nat.div_add_mod]

/-- Row-major flattened entry `a_z = A_{i,j}` with `z = i · 2^n + j`. -/
def rowMajorEntry {m n : ℕ} (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ)
    (z : Fin (2 ^ (m + n))) : ℂ :=
  A ((rowMajorEquiv m n).symm z).1 ((rowMajorEquiv m n).symm z).2

/-- Looking up a row-major index recovers `A i j`. -/
@[simp]
theorem rowMajorEntry_rowMajorIndex {m n : ℕ} (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ)
    (i : Fin (2 ^ m)) (j : Fin (2 ^ n)) :
    rowMajorEntry A (rowMajorIndex i j) = A i j := by
  change A ((rowMajorEquiv m n).symm (rowMajorEquiv m n (i, j))).1
      ((rowMajorEquiv m n).symm (rowMajorEquiv m n (i, j))).2 = A i j
  rw [Equiv.symm_apply_apply]

/-- A matrix has all row-major entries equal to zero iff the matrix is zero. -/
theorem rowMajorEntry_eq_zero_iff {m n : ℕ} (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) :
    (∀ z, rowMajorEntry A z = 0) ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    simpa [rowMajorEntry_rowMajorIndex] using h (rowMajorIndex i j)
  · intro h z
    simp [rowMajorEntry, h]

/-- The row-major entries of a real matrix lifted to `ℂ` have zero imaginary part. -/
theorem rowMajorEntry_map_ofReal_im {m n : ℕ} (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℝ)
    (z : Fin (2 ^ (m + n))) :
    (rowMajorEntry (A.map Complex.ofReal) z).im = 0 := by
  unfold rowMajorEntry
  simp

/-- Squared Euclidean norm of a finite complex vector. -/
noncomputable def vecNormSq {N : ℕ} (x : Fin N → ℂ) : ℝ :=
  ∑ j : Fin N, ‖x j‖ ^ 2

/-- Euclidean 2-norm `‖x‖_2 = √(∑_j |x_j|^2)`. -/
noncomputable def vecNorm {N : ℕ} (x : Fin N → ℂ) : ℝ :=
  Real.sqrt (vecNormSq x)

/-- Squared Frobenius norm `‖A‖_F^2 = ∑_{i,j} |a_{i,j}|^2`. -/
noncomputable def frobeniusNormSq {m n : ℕ} (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) : ℝ :=
  ∑ i : Fin (2 ^ m), ∑ j : Fin (2 ^ n), ‖A i j‖ ^ 2

/-- Frobenius norm `‖A‖_F = √(∑_{i,j} |a_{i,j}|^2)`. -/
noncomputable def frobeniusNorm {m n : ℕ} (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) : ℝ :=
  Real.sqrt (frobeniusNormSq A)

/-- `frobeniusNorm A` equals the square root of `frobeniusNormSq A`. -/
theorem frobeniusNorm_eq_sqrt {m n : ℕ} (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) :
    frobeniusNorm A = Real.sqrt (frobeniusNormSq A) := by
  unfold frobeniusNorm
  rfl

/-- `frobeniusNorm` agrees with Mathlib's `Matrix.frobeniusNormedAddCommGroup` norm. -/
theorem frobeniusNorm_eq_mathlib {m n : ℕ} (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) :
    frobeniusNorm A =
      @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm A := by
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := Fin (2 ^ m)) (n := Fin (2 ^ n)) (α := ℂ)
  rw [Matrix.frobenius_norm_def, frobeniusNorm, frobeniusNormSq, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  norm_cast

/-- The squared Frobenius norm equals the sum of squared moduli over row-major indices. -/
theorem frobeniusNormSq_eq_sum_rowMajor {m n : ℕ}
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) :
    frobeniusNormSq A = ∑ z : Fin (2 ^ (m + n)), ‖rowMajorEntry A z‖ ^ 2 := by
  rw [frobeniusNormSq, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (rowMajorEquiv m n) _ _ fun ⟨i, j⟩ ↦ by
    simp [rowMajorEquiv]

/-- The squared Frobenius norm is nonnegative. -/
theorem frobeniusNormSq_nonneg {m n : ℕ} (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) :
    0 ≤ frobeniusNormSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The Frobenius norm is nonnegative. -/
theorem frobeniusNorm_nonneg {m n : ℕ} (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) :
    0 ≤ frobeniusNorm A :=
  Real.sqrt_nonneg _

/-- The square of `frobeniusNorm A` equals `frobeniusNormSq A`. -/
@[simp]
theorem sq_frobeniusNorm {m n : ℕ} (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) :
    frobeniusNorm A ^ 2 = frobeniusNormSq A :=
  Real.sq_sqrt (frobeniusNormSq_nonneg A)

/-- A matrix has strictly positive squared Frobenius norm iff it is nonzero. -/
theorem frobeniusNormSq_pos_iff {m n : ℕ} (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) :
    0 < frobeniusNormSq A ↔ A ≠ 0 := by
  rw [lt_iff_le_and_ne]
  constructor
  · rintro ⟨_, hne⟩ h0
    subst h0
    exact hne (by simp [frobeniusNormSq])
  · intro hA
    refine ⟨frobeniusNormSq_nonneg A, fun h0 ↦ hA ?_⟩
    have h0' : frobeniusNormSq A = 0 := h0.symm
    rw [frobeniusNormSq, Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h0'
    ext i j
    have hi := h0' i (Finset.mem_univ i)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hi
    have hj := hi j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)

/-- A nonzero matrix has strictly positive Frobenius norm. -/
theorem frobeniusNorm_pos_of_ne_zero {m n : ℕ}
    {A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ} (hA : A ≠ 0) :
    0 < frobeniusNorm A :=
  Real.sqrt_pos.mpr ((frobeniusNormSq_pos_iff A).mpr hA)

/-- The squared Euclidean norm of a vector is nonnegative. -/
theorem vecNormSq_nonneg {N : ℕ} (x : Fin N → ℂ) : 0 ≤ vecNormSq x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The square of `vecNorm x` equals `vecNormSq x`. -/
@[simp]
theorem sq_vecNorm {N : ℕ} (x : Fin N → ℂ) : vecNorm x ^ 2 = vecNormSq x :=
  Real.sq_sqrt (vecNormSq_nonneg x)

/-- A nonzero vector has strictly positive squared Euclidean norm. -/
theorem vecNormSq_pos_of_ne_zero {N : ℕ} {x : Fin N → ℂ} (hx : x ≠ 0) :
    0 < vecNormSq x := by
  refine lt_of_le_of_ne (vecNormSq_nonneg x) fun h0 ↦ hx ?_
  have h0' : vecNormSq x = 0 := h0.symm
  rw [vecNormSq, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at h0'
  funext j
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (h0' j (Finset.mem_univ j)))

/-- A nonzero vector has strictly positive Euclidean norm. -/
theorem vecNorm_pos_of_ne_zero {N : ℕ} {x : Fin N → ℂ} (hx : x ≠ 0) :
    0 < vecNorm x :=
  Real.sqrt_pos.mpr (vecNormSq_pos_of_ne_zero hx)

/-! ### Amplitude encoding (`def:amplitude_encoding`) -/

/-- Amplitude encoding of a vector `x : Fin (2 ^ n) → ℂ` (`def:amplitude_encoding`):
`|x⟩ = (1 / ‖x‖_2) ∑_j x_j |j⟩^n`. -/
noncomputable def amplitudeEncoding {n : ℕ} (x : Fin (2 ^ n) → ℂ) : Qubits n :=
  (((vecNorm x)⁻¹ : ℝ) : ℂ) • ∑ j : Fin (2 ^ n), x j • basisEncoding j

/-- Entry-wise amplitude of `amplitudeEncoding x`. -/
theorem amplitudeEncoding_apply {n : ℕ} (x : Fin (2 ^ n) → ℂ) (y : Fin n → Bool) :
    (amplitudeEncoding x).ofLp y = (((vecNorm x)⁻¹ : ℝ) : ℂ) * x (BitString.equivFin n y) := by
  simp only [amplitudeEncoding, PiLp.smul_apply, smul_eq_mul]
  congr 1
  have hsum : (∑ j : Fin (2 ^ n), x j • basisEncoding j).ofLp y =
      ∑ j : Fin (2 ^ n), (x j • basisEncoding j).ofLp y := by
    simp
  rw [hsum]
  simp only [PiLp.smul_apply, smul_eq_mul, basisEncoding_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- The amplitude encoding of a nonzero vector is a unit state in `Qubits n`. -/
theorem norm_amplitudeEncoding {n : ℕ} {x : Fin (2 ^ n) → ℂ} (hx : x ≠ 0) :
    ‖amplitudeEncoding x‖ = 1 := by
  have hpos : 0 < vecNorm x := vecNorm_pos_of_ne_zero hx
  have hsq : ‖amplitudeEncoding x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [amplitudeEncoding_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hpos), mul_pow, ← Finset.mul_sum]
    have hsum : ∑ y : Fin n → Bool, ‖x (BitString.equivFin n y)‖ ^ 2 = vecNormSq x :=
      Fintype.sum_equiv (BitString.equivFin n) _ _ fun _ ↦ rfl
    rw [hsum, ← sq_vecNorm x]
    field_simp [hpos.ne']
  nlinarith [norm_nonneg (amplitudeEncoding x)]

/-- Row-major amplitude encoding of a matrix `A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ`:
`|A⟩ = (1 / ‖A‖_F) ∑_{z=0}^{K-1} a_z |z⟩^{m+n}`. -/
noncomputable def matrixAmplitudeEncoding {m n : ℕ}
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) : Qubits (m + n) :=
  (((frobeniusNorm A)⁻¹ : ℝ) : ℂ) •
    ∑ z : Fin (2 ^ (m + n)), rowMajorEntry A z • basisEncoding z

/-- Entry-wise amplitude of `matrixAmplitudeEncoding A`. -/
theorem matrixAmplitudeEncoding_apply {m n : ℕ}
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) (y : Fin (m + n) → Bool) :
    (matrixAmplitudeEncoding A).ofLp y =
      (((frobeniusNorm A)⁻¹ : ℝ) : ℂ) * rowMajorEntry A (BitString.equivFin (m + n) y) := by
  simp only [matrixAmplitudeEncoding, PiLp.smul_apply, smul_eq_mul]
  congr 1
  have hsum : (∑ z : Fin (2 ^ (m + n)), rowMajorEntry A z • basisEncoding z).ofLp y =
      ∑ z : Fin (2 ^ (m + n)), (rowMajorEntry A z • basisEncoding z).ofLp y := by
    simp
  rw [hsum]
  simp only [PiLp.smul_apply, smul_eq_mul, basisEncoding_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- The matrix amplitude encoding agrees with `amplitudeEncoding (rowMajorEntry A)`. -/
theorem matrixAmplitudeEncoding_eq_amplitudeEncoding {m n : ℕ}
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) :
    matrixAmplitudeEncoding A = amplitudeEncoding (rowMajorEntry A) := by
  have hnorm : frobeniusNorm A = vecNorm (rowMajorEntry A) := by
    rw [frobeniusNorm, vecNorm, vecNormSq, frobeniusNormSq_eq_sum_rowMajor]
  rw [matrixAmplitudeEncoding, amplitudeEncoding, hnorm]

/-- The amplitude encoding of a nonzero matrix is a unit state in `Qubits (m + n)`. -/
theorem norm_matrixAmplitudeEncoding {m n : ℕ}
    {A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ} (hA : A ≠ 0) :
    ‖matrixAmplitudeEncoding A‖ = 1 := by
  rw [matrixAmplitudeEncoding_eq_amplitudeEncoding]
  apply norm_amplitudeEncoding
  intro h0
  exact hA ((rowMajorEntry_eq_zero_iff A).mp fun z ↦ congrFun h0 z)

/-- Bipartite amplitude encoding `(1 / ‖A‖_F) ∑_{i,j} a_{i,j} |i⟩^m ⊗ |j⟩^n` in
`EuclideanSpace ℂ (BitString m × BitString n)`. -/
noncomputable def bipartiteMatrixAmplitudeEncoding {m n : ℕ}
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) :
    EuclideanSpace ℂ (BitString m × BitString n) :=
  (((frobeniusNorm A)⁻¹ : ℝ) : ℂ) •
    ∑ i : Fin (2 ^ m), ∑ j : Fin (2 ^ n),
      A i j • prodState (basisEncoding i) (basisEncoding j)

/-- Bit-string splitting `BitString (m + n) ≃ BitString m × BitString n` matching row-major
indexing `z = i · 2^n + j`, where the high `m` bits encode `i` and the low `n` bits encode `j`. -/
def rowMajorBitEquiv (m n : ℕ) : BitString (m + n) ≃ BitString m × BitString n :=
  (BitString.equivFin (m + n)).trans <|
    (rowMajorEquiv m n).symm.trans <|
      Equiv.prodCongr (BitString.equivFin m).symm (BitString.equivFin n).symm

/-- `matrixAmplitudeEncoding A` and `bipartiteMatrixAmplitudeEncoding A` agree identically under
the row-major register splitting `rowMajorBitEquiv m n`. -/
theorem matrixAmplitudeEncoding_eq_bipartite {m n : ℕ}
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) (y : BitString (m + n)) :
    (matrixAmplitudeEncoding A).ofLp y =
      (bipartiteMatrixAmplitudeEncoding A).ofLp (rowMajorBitEquiv m n y) := by
  rw [matrixAmplitudeEncoding_apply, bipartiteMatrixAmplitudeEncoding]
  simp only [PiLp.smul_apply, smul_eq_mul]
  congr 1
  set p := (rowMajorEquiv m n).symm (BitString.equivFin (m + n) y)
  have hrb : rowMajorBitEquiv m n y =
      ((BitString.equivFin m).symm p.1, (BitString.equivFin n).symm p.2) := rfl
  rw [hrb]
  have hsum :
      (∑ i : Fin (2 ^ m), ∑ j : Fin (2 ^ n),
          A i j • prodState (basisEncoding i) (basisEncoding j)).ofLp
        ((BitString.equivFin m).symm p.1, (BitString.equivFin n).symm p.2) =
      ∑ i : Fin (2 ^ m), ∑ j : Fin (2 ^ n),
        A i j * (if i = p.1 then 1 else 0) * (if j = p.2 then 1 else 0) := by
    have h1 : ∀ f : Fin (2 ^ m) → EuclideanSpace ℂ (BitString m × BitString n),
        (∑ i, f i).ofLp ((BitString.equivFin m).symm p.1, (BitString.equivFin n).symm p.2) =
          ∑ i, (f i).ofLp ((BitString.equivFin m).symm p.1, (BitString.equivFin n).symm p.2) := by
      intro f
      simp
    rw [h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h2 : ∀ g : Fin (2 ^ n) → EuclideanSpace ℂ (BitString m × BitString n),
        (∑ j, g j).ofLp ((BitString.equivFin m).symm p.1, (BitString.equivFin n).symm p.2) =
          ∑ j, (g j).ofLp ((BitString.equivFin m).symm p.1, (BitString.equivFin n).symm p.2) := by
      intro g
      simp
    rw [h2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [PiLp.smul_apply, smul_eq_mul, prodState_apply, basisEncoding_apply,
      Equiv.apply_symm_apply, mul_assoc]
    simp only [eq_comm]
  rw [hsum]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rfl

/-- Amplitude encoding of entrywise moduli `|A|` (`thm:magnitude_prep`). -/
noncomputable def magnitudeAmplitudeEncoding {m n : ℕ}
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) : Qubits (m + n) :=
  (((frobeniusNorm A)⁻¹ : ℝ) : ℂ) •
    ∑ z : Fin (2 ^ (m + n)), (‖rowMajorEntry A z‖ : ℂ) • basisEncoding z

/-- Entry-wise amplitude of `magnitudeAmplitudeEncoding A`. -/
theorem magnitudeAmplitudeEncoding_apply {m n : ℕ}
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) (y : Fin (m + n) → Bool) :
    (magnitudeAmplitudeEncoding A).ofLp y =
      (((frobeniusNorm A)⁻¹ : ℝ) : ℂ) * (‖rowMajorEntry A (BitString.equivFin (m + n) y)‖ : ℂ) := by
  simp only [magnitudeAmplitudeEncoding, PiLp.smul_apply, smul_eq_mul]
  congr 1
  have hsum : (∑ z : Fin (2 ^ (m + n)), (‖rowMajorEntry A z‖ : ℂ) • basisEncoding z).ofLp y =
      ∑ z : Fin (2 ^ (m + n)), ((‖rowMajorEntry A z‖ : ℂ) • basisEncoding z).ofLp y := by
    simp
  rw [hsum]
  simp only [PiLp.smul_apply, smul_eq_mul, basisEncoding_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-! ### Single-qubit rotation gates (`R_y`, `P`, `Z`) and controlled gates -/

/-- The single-qubit `R_y(θ)` rotation matrix. -/
noncomputable def ryMatrix (θ : ℝ) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  Matrix.of fun y x ↦
    match y 0, x 0 with
    | false, false => (Real.cos (θ / 2) : ℂ)
    | false, true => -(Real.sin (θ / 2) : ℂ)
    | true, false => (Real.sin (θ / 2) : ℂ)
    | true, true => (Real.cos (θ / 2) : ℂ)

private theorem fin1_eq_iff (y x : Fin 1 → Bool) : y = x ↔ y 0 = x 0 :=
  ⟨fun h ↦ congrFun h 0, fun h ↦ by funext i; fin_cases i; exact h⟩

private theorem sum_fin1_bool {M : Type*} [AddCommMonoid M]
    (f : (Fin 1 → Bool) → M) :
    ∑ b : Fin 1 → Bool, f b = f (fun _ ↦ false) + f (fun _ ↦ true) := by
  let e : Bool ≃ (Fin 1 → Bool) :=
    { toFun := fun b _ ↦ b
      invFun := fun g ↦ g 0
      left_inv := fun _ ↦ rfl
      right_inv := fun g ↦ by funext i; fin_cases i; rfl }
  rw [← e.sum_comp]
  simp [e, add_comm]

private theorem ryMatrix_mul (α β : ℝ) : ryMatrix α * ryMatrix β = ryMatrix (α + β) := by
  ext y x
  simp only [Matrix.mul_apply, sum_fin1_bool, ryMatrix, Matrix.of_apply]
  cases hy : y 0 <;> cases hx : x 0 <;> simp only [add_div, Real.cos_add, Real.sin_add] <;>
    push_cast <;> ring

private theorem ryMatrix_zero : ryMatrix 0 = 1 := by
  ext y x
  simp only [ryMatrix, Matrix.of_apply, zero_div, Real.cos_zero, Real.sin_zero,
    Complex.ofReal_one, Complex.ofReal_zero, neg_zero, Matrix.one_apply, fin1_eq_iff]
  cases y 0 <;> cases x 0 <;> simp

private theorem ryMatrix_conjTranspose (θ : ℝ) : (ryMatrix θ)ᴴ = ryMatrix (-θ) := by
  ext y x
  simp only [Matrix.conjTranspose_apply, ryMatrix, Matrix.of_apply, neg_div, Real.cos_neg,
    Real.sin_neg]
  cases y 0 <;> cases x 0 <;> simp only [Complex.star_def, map_neg, Complex.conj_ofReal,
    Complex.ofReal_neg, neg_neg]

/-- The single-qubit `R_y(θ)` unitary gate in `Cslib.Quantum.Gate 1`. -/
noncomputable def ryGate (θ : ℝ) : Gate 1 :=
  ⟨ryMatrix θ, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      ryMatrix_conjTranspose, ryMatrix_mul, neg_add_cancel, ryMatrix_zero]⟩

/-- Matrix entries of `ryGate θ`. -/
theorem ryGate_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (ryGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      match y 0, x 0 with
      | false, false => (Real.cos (θ / 2) : ℂ)
      | false, true => -(Real.sin (θ / 2) : ℂ)
      | true, false => (Real.sin (θ / 2) : ℂ)
      | true, true => (Real.cos (θ / 2) : ℂ) := by
  unfold ryGate ryMatrix
  rfl

/-- Additivity of `R_y`: `R_y(α + β) = R_y(α) R_y(β)`. -/
theorem ryGate_add (α β : ℝ) : ryGate (α + β) = ryGate α * ryGate β :=
  Subtype.ext (ryMatrix_mul α β).symm

/-- `R_y(0) = I`. -/
@[simp]
theorem ryGate_zero : ryGate 0 = 1 :=
  Subtype.ext ryMatrix_zero

/-- The single-qubit phase matrix `P(φ) = diag(1, e^{i φ})`. -/
noncomputable def phaseMatrix (φ : ℝ) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  Matrix.diagonal fun x ↦ if x 0 then Complex.exp (Complex.I * (φ : ℂ)) else 1

private theorem phaseMatrix_mul (α β : ℝ) :
    phaseMatrix α * phaseMatrix β = phaseMatrix (α + β) := by
  rw [phaseMatrix, phaseMatrix, phaseMatrix, Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  cases hx : x 0
  · simp
  · simp [← Complex.exp_add, mul_add]

private theorem phaseMatrix_zero : phaseMatrix 0 = 1 := by
  ext y x
  simp only [phaseMatrix, Matrix.diagonal_apply, Matrix.one_apply, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, ite_self]

private theorem phaseMatrix_conjTranspose (φ : ℝ) : (phaseMatrix φ)ᴴ = phaseMatrix (-φ) := by
  ext y x
  simp only [Matrix.conjTranspose_apply, phaseMatrix, Matrix.diagonal_apply]
  by_cases hxy : y = x
  · subst hxy
    simp only [↓reduceIte]
    cases hx : y 0
    · simp
    · simp only [↓reduceIte, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
        Complex.conj_ofReal, Complex.ofReal_neg, neg_mul, mul_neg]
  · have hyx : x ≠ y := Ne.symm hxy
    simp [hxy, hyx]

/-- The single-qubit phase gate `P(φ) = diag(1, e^{i φ})` in `Cslib.Quantum.Gate 1`. -/
noncomputable def phaseGate (φ : ℝ) : Gate 1 :=
  ⟨phaseMatrix φ, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      phaseMatrix_conjTranspose, phaseMatrix_mul, neg_add_cancel, phaseMatrix_zero]⟩

/-- Matrix entries of `phaseGate φ`. -/
theorem phaseGate_apply (φ : ℝ) (y x : Fin 1 → Bool) :
    (phaseGate φ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y = x then (if x 0 then Complex.exp (Complex.I * (φ : ℂ)) else 1) else 0 := by
  change phaseMatrix φ y x = _
  simp only [phaseMatrix, Matrix.diagonal_apply]
  by_cases h : y = x
  · subst h; simp
  · simp [h]

/-- Additivity of `P`: `P(α + β) = P(α) P(β)`. -/
theorem phaseGate_add (α β : ℝ) : phaseGate (α + β) = phaseGate α * phaseGate β :=
  Subtype.ext (phaseMatrix_mul α β).symm

/-- `P(0) = I`. -/
@[simp]
theorem phaseGate_zero : phaseGate 0 = 1 :=
  Subtype.ext phaseMatrix_zero

/-- Periodicity of `P`: `P(φ + 2π) = P(φ)`. -/
theorem phaseGate_add_two_pi (φ : ℝ) : phaseGate (φ + 2 * Real.pi) = phaseGate φ := by
  apply Subtype.ext
  ext y x
  simp only [phaseGate_apply]
  by_cases h : y = x
  · subst h
    simp only [↓reduceIte]
    cases y 0
    · simp
    · simp only [↓reduceIte, Complex.ofReal_add, mul_add, Complex.exp_add]
      have h2pi : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
        push_cast
        rw [show Complex.I * (2 * ↑Real.pi) = 2 * ↑Real.pi * Complex.I by ring]
        exact Complex.exp_two_pi_mul_I
      rw [h2pi, mul_one]
  · simp [h]

/-- Single-qubit Pauli-`Z` gate constructed from `Cslib.Quantum.pauliZ`. -/
noncomputable def zGate : Gate 1 :=
  ⟨Matrix.of fun y x ↦ Cslib.Quantum.pauliZ (y 0) (x 0), by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext y x
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, sum_fin1_bool,
      Cslib.Quantum.pauliZ_apply, Matrix.one_apply, fin1_eq_iff]
    cases y 0 <;> cases x 0 <;> simp⟩

/-- `phaseGate π` equals `zGate`. -/
theorem phaseGate_pi_eq_zGate : phaseGate Real.pi = zGate := by
  apply Subtype.ext
  ext y x
  change (phaseGate Real.pi : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
    Cslib.Quantum.pauliZ (y 0) (x 0)
  rw [phaseGate_apply, Cslib.Quantum.pauliZ_apply]
  simp only [fin1_eq_iff]
  cases hy : y 0 <;> cases hx : x 0 <;> simp [mul_comm Complex.I (Real.pi : ℂ)]

/-- Matrix of a two-qubit controlled gate `C U` (wire 0 control, wire 1 target). -/
noncomputable def ctrlMatrix (U : Gate 1) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  Matrix.of fun y x ↦
    if y 0 = x 0 then
      if x 0 then (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y 1) (fun _ ↦ x 1)
      else if y 1 = x 1 then 1 else 0
    else 0

private theorem fin2_eq_iff (y x : Fin 2 → Bool) : y = x ↔ y 0 = x 0 ∧ y 1 = x 1 :=
  ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩, fun ⟨h0, h1⟩ ↦ by
    funext i; fin_cases i <;> assumption⟩

private theorem sum_fin2_bool {M : Type*} [AddCommMonoid M]
    (f : (Fin 2 → Bool) → M) :
    ∑ w : Fin 2 → Bool, f w =
      f (Fin.cons false (fun _ ↦ false)) + f (Fin.cons false (fun _ ↦ true)) +
      (f (Fin.cons true (fun _ ↦ false)) + f (Fin.cons true (fun _ ↦ true))) := by
  let e : Bool × Bool ≃ (Fin 2 → Bool) :=
    { toFun := fun p ↦ Fin.cons p.1 (fun _ ↦ p.2)
      invFun := fun w ↦ (w 0, w 1)
      left_inv := fun _ ↦ rfl
      right_inv := fun w ↦ by
        funext i
        fin_cases i <;> rfl }
  rw [← e.sum_comp]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  change f (Fin.cons true fun _ ↦ true) + f (Fin.cons true fun _ ↦ false) +
      (f (Fin.cons false fun _ ↦ true) + f (Fin.cons false fun _ ↦ false)) = _
  abel

private theorem ctrlMatrix_mul (U V : Gate 1) :
    ctrlMatrix U * ctrlMatrix V = ctrlMatrix (U * V) := by
  ext y x
  simp only [Matrix.mul_apply, sum_fin2_bool, ctrlMatrix, Matrix.of_apply, Fin.cons_zero,
    Fin.cons_one, Submonoid.coe_mul]
  cases hy : y 0 <;> cases hx : x 0 <;> simp [sum_fin1_bool]
  cases hy1 : y 1 <;> cases hx1 : x 1 <;> simp

private theorem ctrlMatrix_one : ctrlMatrix 1 = 1 := by
  ext y x
  simp only [ctrlMatrix, Matrix.of_apply, Submonoid.coe_one, Matrix.one_apply, fin2_eq_iff,
    fin1_eq_iff]
  cases y 0 <;> cases x 0 <;> cases y 1 <;> cases x 1 <;> simp

private theorem ctrlMatrix_conjTranspose (U : Gate 1) :
    (ctrlMatrix U)ᴴ = ctrlMatrix (star U) := by
  ext y x
  simp only [Matrix.conjTranspose_apply, ctrlMatrix, Matrix.of_apply]
  cases hy : y 0 <;> cases hx : x 0 <;> simp
  simp only [eq_comm]

/-- Two-qubit controlled gate `C U` (wire `0` control, wire `1` target) in
`Cslib.Quantum.Gate 2`. -/
noncomputable def ctrlGate (U : Gate 1) : Gate 2 :=
  ⟨ctrlMatrix U, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      ctrlMatrix_conjTranspose, ctrlMatrix_mul]
    have hmul : star U * U = 1 := Subtype.ext (Matrix.mem_unitaryGroup_iff'.mp U.2)
    rw [hmul, ctrlMatrix_one]⟩

/-- Matrix entries of `ctrlGate U`. -/
theorem ctrlGate_apply (U : Gate 1) (y x : Fin 2 → Bool) :
    (ctrlGate U : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      if y 0 = x 0 then
        if x 0 then (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y 1) (fun _ ↦ x 1)
        else if y 1 = x 1 then 1 else 0
      else 0 := by
  unfold ctrlGate ctrlMatrix
  rfl

/-- Wire embedding for a single target wire `w : Fin N`. -/
def singleWireEmb {N : ℕ} (w : Fin N) : Fin 1 ↪ Fin N :=
  ⟨fun _ ↦ w, fun a b _ ↦ Subsingleton.elim a b⟩

/-- Wire embedding for a distinct pair `(c, tWire)` of control and target wires. -/
def pairWireEmb {N : ℕ} (c tWire : Fin N) (hne : c ≠ tWire) : Fin 2 ↪ Fin N :=
  ⟨fun i ↦ if i = 0 then c else tWire, by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all⟩

@[simp]
private theorem singleWireEmb_apply {N : ℕ} (w : Fin N) (i : Fin 1) :
    singleWireEmb w i = w := rfl

@[simp]
private theorem pairWireEmb_zero {N : ℕ} (c tWire : Fin N) (hne : c ≠ tWire) :
    pairWireEmb c tWire hne 0 = c := rfl

@[simp]
private theorem pairWireEmb_one {N : ℕ} (c tWire : Fin N) (hne : c ≠ tWire) :
    pairWireEmb c tWire hne 1 = tWire := rfl

/-- Placing a 1-qubit gate `U` on wire `target` transforms `|x⟩` by combining
`|update x target false⟩` and `|update x target true⟩`. -/
theorem placedSingle_eval_ket {N : ℕ} (U : Gate 1) (target : Fin N) (x : Fin N → Bool) :
    (PlacedGate.mk 1 U (singleWireEmb target)).eval (ket x) =
      (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ x target) •
        ket (Function.update x target false) +
      (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ true) (fun _ ↦ x target) •
        ket (Function.update x target true) := by
  ext y
  rw [PlacedGate.eval_ket_apply]
  change (place (singleWireEmb target) U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y x = _
  rw [place_apply]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ket_apply, singleWireEmb_apply,
    exists_const]
  set uVal : ℂ :=
    (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
      (y ∘ singleWireEmb target) (x ∘ singleWireEmb target)
  by_cases hoff : ∀ j, ¬target = j → y j = x j
  · have heq_f : y = Function.update x target false ↔ y target = false := by
      constructor
      · intro h; simp [h]
      · intro h; funext j; by_cases hj : j = target
        · subst hj; simp [h]
        · rw [Function.update_of_ne hj]; exact hoff j (Ne.symm hj)
    have heq_t : y = Function.update x target true ↔ y target = true := by
      constructor
      · intro h; simp [h]
      · intro h; funext j; by_cases hj : j = target
        · subst hj; simp [h]
        · rw [Function.update_of_ne hj]; exact hoff j (Ne.symm hj)
    rw [ite_eq_left hoff]
    simp only [uVal, heq_f, heq_t]
    cases hy : y target <;> simp [Function.comp_def, hy]
  · rw [ite_eq_right hoff]
    have hnf : y ≠ Function.update x target false := by
      intro h; apply hoff; intro j hj; rw [h, Function.update_of_ne (Ne.symm hj)]
    have hnt : y ≠ Function.update x target true := by
      intro h; apply hoff; intro j hj; rw [h, Function.update_of_ne (Ne.symm hj)]
    simp [hnf, hnt]

/-- A placed controlled gate `C U` on `(c, target)` acts on `|x⟩` as `U` on `target` when
`x c = true`, and as the identity when `x c = false`. -/
theorem placedCtrl_eval_ket {N : ℕ} (U : Gate 1) (c target : Fin N) (hne : c ≠ target)
    (x : Fin N → Bool) :
    (PlacedGate.mk 2 (ctrlGate U) (pairWireEmb c target hne)).eval (ket x) =
      (PlacedGate.mk 1 (if x c then U else 1) (singleWireEmb target)).eval (ket x) := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.eval_ket_apply]
  have hL : ((PlacedGate.mk 2 (ctrlGate U) (pairWireEmb c target hne)).matrix :
      Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y x =
      if ∀ j, c ≠ j ∧ target ≠ j → y j = x j then
        (ctrlGate U : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
          (y ∘ pairWireEmb c target hne) (x ∘ pairWireEmb c target hne)
      else 0 := by
    rw [PlacedGate.matrix, place_apply]
    congr 1
    exact propext <| forall_congr' fun j ↦ imp_congr_left <| by
      constructor
      · intro h
        exact ⟨fun hc ↦ h ⟨0, by simp [hc]⟩, fun ht ↦ h ⟨1, by simp [ht]⟩⟩
      · rintro ⟨hc, ht⟩ ⟨i, hi⟩
        fin_cases i
        · exact hc (by simpa using hi)
        · exact ht (by simpa using hi)
  have hR : ((PlacedGate.mk 1 (if x c then U else 1) (singleWireEmb target)).matrix :
      Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y x =
      if ∀ j, target ≠ j → y j = x j then
        ((if x c then U else 1 : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
          (y ∘ singleWireEmb target) (x ∘ singleWireEmb target)
      else 0 := by
    rw [PlacedGate.matrix, place_apply]
    congr 1
    exact propext <| forall_congr' fun j ↦ imp_congr_left (by simp)
  rw [hL, hR]
  set lhsVal : ℂ :=
    (ctrlGate U : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
      (y ∘ pairWireEmb c target hne) (x ∘ pairWireEmb c target hne)
  set rhsVal : ℂ :=
    ((if x c then U else 1 : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
      (y ∘ singleWireEmb target) (x ∘ singleWireEmb target)
  by_cases hct : ∀ j, target ≠ j → y j = x j
  · have hcc : y c = x c := hct c (Ne.symm hne)
    have hboth : ∀ j, c ≠ j ∧ target ≠ j → y j = x j := fun j ⟨_, ht⟩ ↦ hct j ht
    rw [ite_eq_left hboth, ite_eq_left hct]
    simp only [lhsVal, rhsVal, ctrlGate_apply]
    have h0 : (y ∘ pairWireEmb c target hne) 0 = (x ∘ pairWireEmb c target hne) 0 := hcc
    rw [ite_eq_left h0]
    have hxc : (x ∘ pairWireEmb c target hne) 0 = x c := rfl
    rw [hxc]
    cases hx : x c
    · simp only [Bool.false_eq_true, ↓reduceIte, Submonoid.coe_one, Matrix.one_apply, fin1_eq_iff,
        Function.comp_apply, singleWireEmb_apply, pairWireEmb_one]
      exact if_congr Iff.rfl rfl rfl
    · simp only [↓reduceIte]
      rfl
  · rw [ite_eq_right hct]
    by_cases hboth : ∀ j, c ≠ j ∧ target ≠ j → y j = x j
    · have hne_c : (y ∘ pairWireEmb c target hne) 0 ≠ (x ∘ pairWireEmb c target hne) 0 := by
        intro hc
        apply hct
        intro j hj
        by_cases hcj : c = j
        · subst hcj; exact hc
        · exact hboth j ⟨hcj, hj⟩
      rw [ite_eq_left hboth]
      simp only [lhsVal, ctrlGate_apply]
      rw [ite_eq_right hne_c]
    · rw [ite_eq_right hboth]

/-! ### Fixed-point angle conventions and cascade of controlled rotations (`def:cascade`) -/

/-- Magnitude-angle fixed-point bit increment `Δ_j = 2^{j + 2 - t}` (`def:cascade`).
The MSB (`j = t - 1`) has increment `2^1 = 2` and the LSB (`j = 0`) has increment `2^{2 - t}`. -/
noncomputable def magnitudeIncrement (t : ℕ) (j : Fin t) : ℝ :=
  (2 : ℝ) ^ ((j.val : ℤ) + 2 - (t : ℤ))

/-- Phase-angle fixed-point bit increment `Δ_j = (2π) · 2^{j - t}` (`def:cascade`, modulo `2π`
with spacing `Δ_φ = 2π / 2^t`). -/
noncomputable def phaseIncrement (t : ℕ) (j : Fin t) : ℝ :=
  (2 * Real.pi) * (2 : ℝ) ^ ((j.val : ℤ) - (t : ℤ))

/-- Decoded value `∑_{j=0}^{t-1} a_j Δ_j` of a `t`-bit fixed-point register under increments `Δ`. -/
def fixedPointValue {t : ℕ} (Δ : Fin t → ℝ) (a : BitString t) : ℝ :=
  ∑ j : Fin t, if a j then Δ j else 0

/-- Decoded unsigned magnitude angle `∑_{j=0}^{t-1} a_j 2^{j + 2 - t} ∈ [0, 4)`. -/
noncomputable def magnitudeDecode (t : ℕ) (a : BitString t) : ℝ :=
  fixedPointValue (magnitudeIncrement t) a

/-- Decoded unsigned modulo-`2π` phase `∑_{j=0}^{t-1} a_j (2π · 2^{j - t}) ∈ [0, 2π)`. -/
noncomputable def phaseDecode (t : ℕ) (a : BitString t) : ℝ :=
  fixedPointValue (phaseIncrement t) a

/-- `magnitudeDecode t a` equals `fixedPointValue (magnitudeIncrement t) a`. -/
theorem magnitudeDecode_eq_fixedPointValue (t : ℕ) (a : BitString t) :
    magnitudeDecode t a = fixedPointValue (magnitudeIncrement t) a := by
  unfold magnitudeDecode
  rfl

/-- `phaseDecode t a` equals `fixedPointValue (phaseIncrement t) a`. -/
theorem phaseDecode_eq_fixedPointValue (t : ℕ) (a : BitString t) :
    phaseDecode t a = fixedPointValue (phaseIncrement t) a := by
  unfold phaseDecode
  rfl

/-- `magnitudeDecode t a` equals `(equivFin t a) · 2^{2 - t}`. -/
theorem magnitudeDecode_eq_mul (t : ℕ) (a : BitString t) :
    magnitudeDecode t a = ((BitString.equivFin t a : ℕ) : ℝ) * (2 : ℝ) ^ (2 - (t : ℤ)) := by
  rw [magnitudeDecode, fixedPointValue, BitString.val_equivFin_eq_sum]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases ha : a j
  · simp
  · simp only [↓reduceIte, Bool.toNat_true, Nat.cast_one, one_mul, magnitudeIncrement,
      ← zpow_natCast]
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    ring

/-- `magnitudeDecode t` of the all-zero bitstring is `0`. -/
@[simp]
theorem magnitudeDecode_zero (t : ℕ) : magnitudeDecode t (fun _ ↦ false) = 0 := by
  simp [magnitudeDecode, fixedPointValue]

/-- `magnitudeDecode t a` lies in `[0, 4)`. -/
theorem magnitudeDecode_mem_Ico (t : ℕ) (a : BitString t) :
    magnitudeDecode t a ∈ Set.Ico 0 4 := by
  rw [magnitudeDecode_eq_mul]
  have hlt : ((BitString.equivFin t a : ℕ) : ℝ) < (2 : ℝ) ^ t := by
    exact_mod_cast (BitString.equivFin t a).isLt
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 - (t : ℤ)) := zpow_pos (by norm_num) _
  refine ⟨mul_nonneg (Nat.cast_nonneg _) hpow_pos.le, ?_⟩
  calc ((BitString.equivFin t a : ℕ) : ℝ) * (2 : ℝ) ^ (2 - (t : ℤ))
      < (2 : ℝ) ^ t * (2 : ℝ) ^ (2 - (t : ℤ)) := mul_lt_mul_of_pos_right hlt hpow_pos
    _ = (2 : ℝ) ^ (t : ℤ) * (2 : ℝ) ^ (2 - (t : ℤ)) := by rw [zpow_natCast]
    _ = (2 : ℝ) ^ (2 : ℤ) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
    _ = 4 := by norm_num

/-- `phaseDecode t a` equals `(equivFin t a) · (2π / 2^t)`. -/
theorem phaseDecode_eq_mul (t : ℕ) (a : BitString t) :
    phaseDecode t a = ((BitString.equivFin t a : ℕ) : ℝ) * (2 * Real.pi / (2 : ℝ) ^ t) := by
  rw [phaseDecode, fixedPointValue, BitString.val_equivFin_eq_sum]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases ha : a j
  · simp
  · simp only [↓reduceIte, Bool.toNat_true, Nat.cast_one, one_mul, phaseIncrement]
    rw [show (2 : ℝ) ^ ((j.val : ℤ) - (t : ℤ)) = (2 : ℝ) ^ j.val / (2 : ℝ) ^ t by
      rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]]
    ring

/-- `phaseDecode t` of the all-zero bitstring is `0`. -/
@[simp]
theorem phaseDecode_zero (t : ℕ) : phaseDecode t (fun _ ↦ false) = 0 := by
  simp [phaseDecode, fixedPointValue]

/-- `phaseDecode t a` lies in `[0, 2π)`. -/
theorem phaseDecode_mem_Ico (t : ℕ) (a : BitString t) :
    phaseDecode t a ∈ Set.Ico 0 (2 * Real.pi) := by
  rw [phaseDecode_eq_mul]
  have hlt : ((BitString.equivFin t a : ℕ) : ℝ) < (2 : ℝ) ^ t := by
    exact_mod_cast (BitString.equivFin t a).isLt
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ t := pow_pos (by norm_num) t
  have hstep_pos : 0 < 2 * Real.pi / (2 : ℝ) ^ t := div_pos Real.two_pi_pos hpow_pos
  refine ⟨mul_nonneg (Nat.cast_nonneg _) hstep_pos.le, ?_⟩
  calc ((BitString.equivFin t a : ℕ) : ℝ) * (2 * Real.pi / (2 : ℝ) ^ t)
      < (2 : ℝ) ^ t * (2 * Real.pi / (2 : ℝ) ^ t) := mul_lt_mul_of_pos_right hlt hstep_pos
    _ = 2 * Real.pi := mul_div_cancel₀ _ hpow_pos.ne'

/-- Cascade of controlled rotations (`def:cascade`) over a list of control-register bit indices. -/
noncomputable def cascadeCircuitOfList {t N : ℕ} (R : ℝ → Gate 1) (Δ : Fin t → ℝ)
    (ctrl : Fin t ↪ Fin N) (target : Fin N) (hdisj : ∀ j, ctrl j ≠ target)
    (l : List (Fin t)) : Circuit N :=
  l.map fun j ↦ PlacedGate.mk 2 (ctrlGate (R (Δ j))) (pairWireEmb (ctrl j) target (hdisj j))

/-- Full cascade of `t` controlled rotations (`def:cascade`):
`C_a R_{↦ b}(x) = ∏_{j=0}^{t-1} C_{a_j} R_{↦ b}(Δ_j)`. -/
noncomputable def cascadeCircuit {t N : ℕ} (R : ℝ → Gate 1) (Δ : Fin t → ℝ)
    (ctrl : Fin t ↪ Fin N) (target : Fin N) (hdisj : ∀ j, ctrl j ≠ target) : Circuit N :=
  cascadeCircuitOfList R Δ ctrl target hdisj (List.finRange t)

/-- A cascade over `t` control bits consists of exactly `t` two-qubit controlled rotation gates. -/
@[simp]
theorem cascadeCircuit_length {t N : ℕ} (R : ℝ → Gate 1) (Δ : Fin t → ℝ)
    (ctrl : Fin t ↪ Fin N) (target : Fin N) (hdisj : ∀ j, ctrl j ≠ target) :
    (cascadeCircuit R Δ ctrl target hdisj).length = t := by
  simp [cascadeCircuit, cascadeCircuitOfList]

private theorem additive_gate_zero {R : ℝ → Gate 1} (hR : ∀ α β, R (α + β) = R α * R β) :
    R 0 = 1 := by
  have h : R 0 = R 0 * R 0 := by simpa using hR 0 0
  exact mul_left_cancel (a := R 0) (by simpa using h.symm)

private theorem cascadeCircuitOfList_eval_ket {t N : ℕ} (R : ℝ → Gate 1)
    (hR : ∀ α β, R (α + β) = R α * R β) (Δ : Fin t → ℝ) (ctrl : Fin t ↪ Fin N) (target : Fin N)
    (hdisj : ∀ j, ctrl j ≠ target) (l : List (Fin t)) (x : Fin N → Bool) :
    Circuit.eval (cascadeCircuitOfList R Δ ctrl target hdisj l) (ket x) =
      (PlacedGate.mk 1 (R ((l.map fun j ↦ if x (ctrl j) then Δ j else 0).sum))
        (singleWireEmb target)).eval (ket x) := by
  induction l generalizing x with
  | nil =>
    simp only [cascadeCircuitOfList, List.map_nil, Circuit.eval_nil, List.sum_nil,
      additive_gate_zero hR, PlacedGate.eval, PlacedGate.matrix, map_one, unitaryEquiv_one]
  | cons j rest ih =>
    have hcons : cascadeCircuitOfList R Δ ctrl target hdisj (j :: rest) =
        PlacedGate.mk 2 (ctrlGate (R (Δ j))) (pairWireEmb (ctrl j) target (hdisj j)) ::
          cascadeCircuitOfList R Δ ctrl target hdisj rest := rfl
    rw [hcons, Circuit.eval_cons, List.map_cons, List.sum_cons, placedCtrl_eval_ket]
    have hgate : (if x (ctrl j) then R (Δ j) else 1) = R (if x (ctrl j) then Δ j else 0) := by
      cases x (ctrl j) <;> simp [additive_gate_zero hR]
    rw [hgate, placedSingle_eval_ket, map_add, map_smul, map_smul]
    have hupd_ctrl : ∀ (b : Bool) (j' : Fin t),
        Function.update x target b (ctrl j') = x (ctrl j') := fun b j' ↦
      Function.update_of_ne (hdisj j') b x
    rw [ih (Function.update x target false), ih (Function.update x target true)]
    simp only [hupd_ctrl]
    set θ₁ := if x (ctrl j) then Δ j else 0
    set θ₂ := (rest.map fun j' ↦ if x (ctrl j') then Δ j' else 0).sum
    rw [placedSingle_eval_ket, placedSingle_eval_ket, placedSingle_eval_ket]
    simp only [Function.update_self, Function.update_idem]
    rw [show θ₁ + θ₂ = θ₂ + θ₁ from add_comm θ₁ θ₂, hR θ₂ θ₁]
    ext y
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Submonoid.coe_mul,
      Matrix.mul_apply, sum_fin1_bool]
    ring

/-- **Lemma `lem:cascade` (Cascade equivalence)**: for any additive single-qubit rotation family
`R (α + β) = R α * R β`, the cascade `cascadeCircuit R Δ ctrl target hdisj` applies
`R (fixedPointValue Δ (x ∘ ctrl))` to wire `target`, leaving all other wires unchanged. -/
theorem cascadeCircuit_eval_ket {t N : ℕ} (R : ℝ → Gate 1) (hR : ∀ α β, R (α + β) = R α * R β)
    (Δ : Fin t → ℝ) (ctrl : Fin t ↪ Fin N) (target : Fin N) (hdisj : ∀ j, ctrl j ≠ target)
    (x : Fin N → Bool) :
    Circuit.eval (cascadeCircuit R Δ ctrl target hdisj) (ket x) =
      (PlacedGate.mk 1 (R (fixedPointValue Δ (x ∘ ctrl))) (singleWireEmb target)).eval (ket x) := by
  rw [cascadeCircuit, cascadeCircuitOfList_eval_ket R hR]
  congr 2

/-- Specialization of Lemma `lem:cascade` to controlled `R_y` rotations acting on target `|0⟩_b`:
`|θ⟩_a^t |0⟩_b ↦ |θ⟩_a^t (cos(θ/2)|0⟩_b + sin(θ/2)|1⟩_b)`. -/
theorem cascadeCircuit_ry_eval_ket_false {t N : ℕ} (Δ : Fin t → ℝ) (ctrl : Fin t ↪ Fin N)
    (target : Fin N) (hdisj : ∀ j, ctrl j ≠ target) (x : Fin N → Bool)
    (ht : x target = false) :
    Circuit.eval (cascadeCircuit ryGate Δ ctrl target hdisj) (ket x) =
      (Real.cos (fixedPointValue Δ (x ∘ ctrl) / 2) : ℂ) • ket x +
      (Real.sin (fixedPointValue Δ (x ∘ ctrl) / 2) : ℂ) • ket (Function.update x target true) := by
  rw [cascadeCircuit_eval_ket ryGate ryGate_add, placedSingle_eval_ket]
  have hupdf : Function.update x target false = x := by
    rw [← ht, Function.update_eq_self]
  simp only [ht, ryGate_apply, hupdf]

/-- Specialization of Lemma `lem:cascade` to controlled phase rotations `P` acting on `|x⟩`:
multiplies the amplitude by `e^{i φ}` when `x target = true`, and by `1` when `x target = false`. -/
theorem cascadeCircuit_phase_eval_ket {t N : ℕ} (Δ : Fin t → ℝ) (ctrl : Fin t ↪ Fin N)
    (target : Fin N) (hdisj : ∀ j, ctrl j ≠ target) (x : Fin N → Bool) :
    Circuit.eval (cascadeCircuit phaseGate Δ ctrl target hdisj) (ket x) =
      (if x target then Complex.exp (Complex.I * (fixedPointValue Δ (x ∘ ctrl) : ℂ)) else 1) •
        ket x := by
  rw [cascadeCircuit_eval_ket phaseGate phaseGate_add, placedSingle_eval_ket]
  cases ht : x target
  · have hupdf : Function.update x target false = x := by
      rw [← ht, Function.update_eq_self]
    simp [phaseGate_apply, fin1_eq_iff, hupdf]
  · have hupdt : Function.update x target true = x := by
      rw [← ht, Function.update_eq_self]
    simp [phaseGate_apply, fin1_eq_iff, hupdt]

/-- Depth bound of Lemma `lem:cascade`: a `t`-bit cascade has gate count / depth `O(t)`. -/
theorem cascadeCircuit_depth_isBigO (R : ℝ → Gate 1) (Δ : ∀ t, Fin t → ℝ)
    (N : ℕ → ℕ) (ctrl : ∀ t, Fin t ↪ Fin (N t)) (target : ∀ t, Fin (N t))
    (hdisj : ∀ t j, ctrl t j ≠ target t) :
    (fun t : ℕ ↦ ((cascadeCircuit R (Δ t) (ctrl t) (target t) (hdisj t)).length : ℝ))
      =O[Filter.atTop] (fun t : ℕ ↦ (t : ℝ)) := by
  simpa only [cascadeCircuit_length] using Asymptotics.isBigO_refl (fun t : ℕ ↦ (t : ℝ)) _

end Papers.arxiv_2604_25644
