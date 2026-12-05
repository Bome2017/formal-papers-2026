module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timo Ziegler, "Orkan: Cache-friendly
   simulation of quantum operations on hermitian operators", arXiv:2604.15765,
   https://arxiv.org/abs/2604.15765. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2604_15765.KrausOps
public import TauCeti.LinearAlgebra.Matrix.Pauli
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Native Local Quantum Gates and the Depolarising Channel

This module formalizes Section 2.2 (`main.tex:296-303`) and the single-qubit depolarising channel
from Section 4.1 (`main.tex:590-596`) of Timo Ziegler, *"Orkan: Cache-friendly simulation of
quantum operations on hermitian operators"* (`arXiv:2604.15765`).

## Main definitions

- `pauliX2`, `pauliY2`, `pauliZ2`: single-qubit Pauli matrices on `Fin 2` defined directly from
  `TauCeti.pauli`, with bridges to `Cslib.Quantum.pauliX` and `Cslib.Quantum.pauliZ`.
- `xorBit`: single-qubit bit-flip involution `i ↦ i ⊕ 2^a` on `Fin (2 ^ n)`.
- `permMatrix`: complex permutation matrix associated to `σ : Equiv.Perm ι`.
- `depolarisingKraus`: the four Kraus operators of the single-qubit depolarising channel
  `√(1 - p) I, √(p/3) X, √(p/3) Y, √(p/3) Z` (`main.tex:591-595`).

## Main results

- `pauliX_local_conj_apply`: Pauli-`X` conjugation on qubit `a` reduces to zero-arithmetic
  pairwise XOR swaps `h_{i,j} ↦ h_{i ⊕ 2^a, j ⊕ 2^a}` (`main.tex:299`).
- `pauliY_local_conj_apply`: Pauli-`Y` conjugation swaps amplitudes like Pauli-`X` and negates
  off-diagonal block elements (`main.tex:301`).
- `diagonal_local_conj_apply` / `diagonal_local_conj_same_bit`: diagonal phase gates leave
  diagonal and same-bit entries unchanged (`main.tex:302`).
- `permMatrix_conj_apply` / `embedLocalOp_permMatrix`: pure permutation gates (such as CNOT,
  SWAP, and Toffoli) conjugate solely by permuting matrix entries (`main.tex:300`).
- `depolarisingKraus_eq_formula`, `depolarisingKraus_tp`, `depolarisingKraus_isDensityMatrix`,
  and `depolarisingKraus_transferMatrixRow_eq_col`.
-/

public section

namespace Papers.arxiv_2604_15765

open scoped Matrix Kronecker

/-! ### Pauli matrices and single-qubit bit-flip involution -/

/-- Pauli-`X` matrix on `Fin 2`, defined via `TauCeti.pauli`. -/
noncomputable def pauliX2 : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![1, 0, 0]

/-- Pauli-`Y` matrix on `Fin 2`, defined via `TauCeti.pauli`. -/
noncomputable def pauliY2 : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![0, 1, 0]

/-- Pauli-`Z` matrix on `Fin 2`, defined via `TauCeti.pauli`. -/
noncomputable def pauliZ2 : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![0, 0, 1]

/-- Canonical equivalence `Fin 2 ≃ Bool` (`0 ↦ false`, `1 ↦ true`). -/
def finTwoBoolEquiv : Fin 2 ≃ Bool where
  toFun i := decide (i.val = 1)
  invFun b := if b then 1 else 0
  left_inv i := by fin_cases i <;> rfl
  right_inv b := by cases b <;> rfl

/-- Bridge: `pauliX2` coincides with `Cslib.Quantum.pauliX` under `finTwoBoolEquiv`. -/
theorem pauliX2_eq_cslib :
    pauliX2 = Matrix.reindex finTwoBoolEquiv.symm finTwoBoolEquiv.symm Cslib.Quantum.pauliX := by
  ext i j
  rw [pauliX2, TauCeti.pauli_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.reindex_apply, finTwoBoolEquiv, Cslib.Quantum.pauliX_apply]

/-- Bridge: `pauliZ2` coincides with `Cslib.Quantum.pauliZ` under `finTwoBoolEquiv`. -/
theorem pauliZ2_eq_cslib :
    pauliZ2 = Matrix.reindex finTwoBoolEquiv.symm finTwoBoolEquiv.symm Cslib.Quantum.pauliZ := by
  ext i j
  rw [pauliZ2, TauCeti.pauli_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.reindex_apply, finTwoBoolEquiv, Cslib.Quantum.pauliZ_apply]

/-- Entrywise characterization of `pauliX2`. -/
theorem pauliX2_apply (i j : Fin 2) : pauliX2 i j = if i ≠ j then 1 else 0 := by
  rw [pauliX2, TauCeti.pauli_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- Entrywise characterization of `pauliY2`. -/
theorem pauliY2_apply (i j : Fin 2) :
    pauliY2 i j = if i = j then 0 else if i = 0 then -Complex.I else Complex.I := by
  rw [pauliY2, TauCeti.pauli_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- Entrywise characterization of `pauliZ2`. -/
theorem pauliZ2_apply (i j : Fin 2) :
    pauliZ2 i j = if i = j then (if i = 0 then 1 else -1) else 0 := by
  rw [pauliZ2, TauCeti.pauli_apply]
  fin_cases i <;> fin_cases j <;> simp

lemma pauliX2_isHermitian : pauliX2.IsHermitian := TauCeti.isHermitian_pauli _

lemma pauliY2_isHermitian : pauliY2.IsHermitian := TauCeti.isHermitian_pauli _

lemma pauliZ2_isHermitian : pauliZ2.IsHermitian := TauCeti.isHermitian_pauli _

lemma pauliX2_mul_self : pauliX2 * pauliX2 = 1 := by
  rw [pauliX2, TauCeti.pauli_mul_self]
  simp [dotProduct, Fin.sum_univ_three]

lemma pauliY2_mul_self : pauliY2 * pauliY2 = 1 := by
  rw [pauliY2, TauCeti.pauli_mul_self]
  simp [dotProduct, Fin.sum_univ_three]

lemma pauliZ2_mul_self : pauliZ2 * pauliZ2 = 1 := by
  rw [pauliZ2, TauCeti.pauli_mul_self]
  simp [dotProduct, Fin.sum_univ_three]

private lemma xor_two_pow_lt {n a x : ℕ} (ha : a < n) (hx : x < 2 ^ n) :
    x ^^^ 2 ^ a < 2 ^ n := by
  have h1 : 2 ^ a < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) ha
  exact Nat.xor_lt_two_pow hx h1

/-- Single-qubit bit-flip involution `i ↦ i ⊕ 2^a` on `Fin (2 ^ n)`. -/
def xorBit (n a : ℕ) (ha : a < n) (i : Fin (2 ^ n)) : Fin (2 ^ n) :=
  ⟨i.val ^^^ 2 ^ a, xor_two_pow_lt ha i.isLt⟩

@[simp]
lemma xorBit_val {n a : ℕ} (ha : a < n) (i : Fin (2 ^ n)) :
    (xorBit n a ha i).val = i.val ^^^ 2 ^ a := by
  rfl

lemma xorBit_involutive {n a : ℕ} (ha : a < n) : Function.Involutive (xorBit n a ha) := by
  intro i
  ext
  simp [Nat.xor_assoc]

lemma xorBit_insertBits_zero {n a : ℕ} (ha : a < n) (s : Fin (2 ^ (n - 1))) :
    xorBit n a ha (singleQubitEquiv n a ha (s, 0)) = singleQubitEquiv n a ha (s, 1) := by
  ext
  simp only [xorBit_val, singleQubitEquiv_apply_val, Fin.val_zero, Fin.val_one]
  exact insertBits_single_xor_zero s.val a

lemma xorBit_insertBits_one {n a : ℕ} (ha : a < n) (s : Fin (2 ^ (n - 1))) :
    xorBit n a ha (singleQubitEquiv n a ha (s, 1)) = singleQubitEquiv n a ha (s, 0) := by
  ext
  simp only [xorBit_val, singleQubitEquiv_apply_val, Fin.val_zero, Fin.val_one]
  exact insertBits_single_xor_one s.val a

private lemma xorBit_insertBits {n a : ℕ} (ha : a < n)
    (s : Fin (2 ^ (n - 1))) (b : Fin 2) :
    xorBit n a ha (singleQubitEquiv n a ha (s, b)) =
      singleQubitEquiv n a ha (s, (1 - b : Fin 2)) := by
  fin_cases b
  · simpa using xorBit_insertBits_zero ha s
  · simpa using xorBit_insertBits_one ha s

/-! ### Native local gate conjugation formulas (§2.2, `main.tex:296-303`) -/

/-- Pauli-`X` conjugation (`main.tex:299`): applying `X` to qubit `a` reduces to zero-arithmetic
pairwise entry swaps `(X_a H X_a†)_{i, j} = H_{i ⊕ 2^a, j ⊕ 2^a}`. -/
theorem pauliX_local_conj_apply {n a : ℕ} (ha : a < n)
    (H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (i j : Fin (2 ^ n)) :
    let X_a := embedLocalOp n [a] (validActiveQubits_singleton ha) pauliX2
    (X_a * H * X_aᴴ) i j = H (xorBit n a ha i) (xorBit n a ha j) := by
  intro X_a
  obtain ⟨⟨s, b⟩, rfl⟩ := (singleQubitEquiv n a ha).surjective i
  obtain ⟨⟨s', b'⟩, rfl⟩ := (singleQubitEquiv n a ha).surjective j
  have hentry := singleQubit_krausMap_apply ha (fun _ : Fin 1 ↦ pauliX2) H s s' b b'
  rw [krausMap_fin_one, krausMap_fin_one] at hentry
  rw [show X_a = embedLocalOp n [a] (validActiveQubits_singleton ha) pauliX2 from rfl, hentry]
  rw [xorBit_insertBits ha s b, xorBit_insertBits ha s' b']
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, pauliX2_apply,
    Matrix.of_apply]
  fin_cases b <;> fin_cases b' <;> simp

/-- Explicit block-swap view of Pauli-`X` conjugation (`main.tex:299`):
`h_{i, j} ↔ h_{i ⊕ 2^a, j ⊕ 2^a}` and `h_{i ⊕ 2^a, j} ↔ h_{i, j ⊕ 2^a}`. -/
theorem pauliX_local_conj_swaps {n a : ℕ} (ha : a < n)
    (H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (i j : Fin (2 ^ n)) :
    let X_a := embedLocalOp n [a] (validActiveQubits_singleton ha) pauliX2
    (X_a * H * X_aᴴ) (xorBit n a ha i) (xorBit n a ha j) = H i j ∧
      (X_a * H * X_aᴴ) (xorBit n a ha i) j = H i (xorBit n a ha j) := by
  intro X_a
  constructor
  · rw [pauliX_local_conj_apply ha, xorBit_involutive ha, xorBit_involutive ha]
  · rw [pauliX_local_conj_apply ha, xorBit_involutive ha]

/-- Pauli-`Y` conjugation (`main.tex:301`): applying `Y` to qubit `a` swaps entries just like
Pauli-`X` and negates the off-diagonal block elements (`bit_a(i) ≠ bit_a(j)`). -/
theorem pauliY_local_conj_apply {n a : ℕ} (ha : a < n)
    (H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (i j : Fin (2 ^ n)) :
    let Y_a := embedLocalOp n [a] (validActiveQubits_singleton ha) pauliY2
    (Y_a * H * Y_aᴴ) i j =
      (if i.val.testBit a = j.val.testBit a then (1 : ℂ) else -1) *
        H (xorBit n a ha i) (xorBit n a ha j) := by
  intro Y_a
  obtain ⟨⟨s, b⟩, rfl⟩ := (singleQubitEquiv n a ha).surjective i
  obtain ⟨⟨s', b'⟩, rfl⟩ := (singleQubitEquiv n a ha).surjective j
  have hentry := singleQubit_krausMap_apply ha (fun _ : Fin 1 ↦ pauliY2) H s s' b b'
  rw [krausMap_fin_one, krausMap_fin_one] at hentry
  rw [show Y_a = embedLocalOp n [a] (validActiveQubits_singleton ha) pauliY2 from rfl, hentry]
  rw [xorBit_insertBits ha s b, xorBit_insertBits ha s' b',
    testBit_singleQubitEquiv ha s b, testBit_singleQubitEquiv ha s' b']
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, pauliY2_apply,
    Matrix.of_apply]
  fin_cases b <;> fin_cases b' <;>
    (simp; ring_nf; simp [Complex.I_sq])

/-- Diagonal single-qubit phase gate conjugation (`main.tex:302`, covering Pauli-`Z`, `S`, `T`,
and `RZ`): each entry `(i, j)` is multiplied by `d_{bit_a(i)} * conj(d_{bit_a(j)})`. -/
theorem diagonal_local_conj_apply {n a : ℕ} (ha : a < n) (d : Fin 2 → ℂ)
    (H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (i j : Fin (2 ^ n)) :
    let D_a := embedLocalOp n [a] (validActiveQubits_singleton ha) (Matrix.diagonal d)
    (D_a * H * D_aᴴ) i j =
      d (if i.val.testBit a then 1 else 0) * star (d (if j.val.testBit a then 1 else 0)) *
        H i j := by
  intro D_a
  obtain ⟨⟨s, b⟩, rfl⟩ := (singleQubitEquiv n a ha).surjective i
  obtain ⟨⟨s', b'⟩, rfl⟩ := (singleQubitEquiv n a ha).surjective j
  have hentry := singleQubit_krausMap_apply ha (fun _ : Fin 1 ↦ Matrix.diagonal d) H s s' b b'
  rw [krausMap_fin_one, krausMap_fin_one] at hentry
  refine hentry.trans ?_
  rw [testBit_singleQubitEquiv ha s b, testBit_singleQubitEquiv ha s' b']
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
    Matrix.diagonal_apply, Matrix.of_apply]
  fin_cases b <;> fin_cases b' <;> simp <;> ring

/-- Unitary diagonal phase gates leave diagonal entries (and all same-bit entries
`bit_a(i) = bit_a(j)`) completely unchanged (`main.tex:302`). -/
theorem diagonal_local_conj_same_bit {n a : ℕ} (ha : a < n) (d : Fin 2 → ℂ)
    (hunit : ∀ b : Fin 2, d b * star (d b) = 1)
    (H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) {i j : Fin (2 ^ n)}
    (hbit : i.val.testBit a = j.val.testBit a) :
    let D_a := embedLocalOp n [a] (validActiveQubits_singleton ha) (Matrix.diagonal d)
    (D_a * H * D_aᴴ) i j = H i j := by
  intro D_a
  rw [diagonal_local_conj_apply ha d H i j, hbit, hunit, one_mul]

/-- In particular, every diagonal phase gate leaves all diagonal entries `H i i` invariant
(`main.tex:302`). -/
theorem diagonal_local_conj_diag {n a : ℕ} (ha : a < n) (d : Fin 2 → ℂ)
    (hunit : ∀ b : Fin 2, d b * star (d b) = 1)
    (H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (i : Fin (2 ^ n)) :
    let D_a := embedLocalOp n [a] (validActiveQubits_singleton ha) (Matrix.diagonal d)
    (D_a * H * D_aᴴ) i i = H i i :=
  diagonal_local_conj_same_bit ha d hunit H rfl

/-- Pauli-`Z` conjugation negates off-diagonal block entries and leaves same-bit entries fixed
(`main.tex:302`). -/
theorem pauliZ_local_conj_apply {n a : ℕ} (ha : a < n)
    (H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (i j : Fin (2 ^ n)) :
    let Z_a := embedLocalOp n [a] (validActiveQubits_singleton ha) pauliZ2
    (Z_a * H * Z_aᴴ) i j =
      (if i.val.testBit a = j.val.testBit a then (1 : ℂ) else -1) * H i j := by
  intro Z_a
  have hZ : pauliZ2 = Matrix.diagonal (![1, -1] : Fin 2 → ℂ) := by
    ext x y; fin_cases x <;> fin_cases y <;> simp [pauliZ2_apply]
  have hZ' : Z_a = embedLocalOp n [a] (validActiveQubits_singleton ha)
      (Matrix.diagonal (![1, -1] : Fin 2 → ℂ)) :=
    congrArg (embedLocalOp n [a] (validActiveQubits_singleton ha)) hZ
  rw [hZ', diagonal_local_conj_apply ha (![1, -1] : Fin 2 → ℂ) H i j]
  cases i.val.testBit a <;> cases j.val.testBit a <;> simp

/-- Real/imaginary shuffle for the phase gate `S = diag(1, i)` acting locally on qubit `a`
(`main.tex:302`): off-diagonal block entries `(i, j)` with `testBit a` equal to `(false, true)`
or `(true, false)` transform by swapping and negating real and imaginary parts with zero
multiplications. -/
theorem phaseS_offdiag_shuffle {n a : ℕ} (ha : a < n)
    (H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (i j : Fin (2 ^ n)) :
    let S_a := embedLocalOp n [a] (validActiveQubits_singleton ha)
      (Matrix.diagonal (![1, Complex.I] : Fin 2 → ℂ))
    (i.val.testBit a = false → j.val.testBit a = true →
      ((S_a * H * S_aᴴ) i j).re = (H i j).im ∧ ((S_a * H * S_aᴴ) i j).im = -(H i j).re) ∧
    (i.val.testBit a = true → j.val.testBit a = false →
      ((S_a * H * S_aᴴ) i j).re = -(H i j).im ∧ ((S_a * H * S_aᴴ) i j).im = (H i j).re) := by
  intro S_a
  have hS := diagonal_local_conj_apply ha (![1, Complex.I] : Fin 2 → ℂ) H i j
  refine ⟨fun hi hj ↦ ?_, fun hi hj ↦ ?_⟩
  · rw [hS, hi, hj]
    simp [Complex.mul_re, Complex.mul_im]
  · rw [hS, hi, hj]
    simp [Complex.mul_re, Complex.mul_im]

/-- Complex permutation matrix associated with a bijection `σ : Equiv.Perm ι` (`main.tex:300`). -/
def permMatrix {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ if i = σ j then 1 else 0

/-- Pure permutation gate conjugation (`main.tex:300`, covering CNOT, SWAP, and Toffoli):
conjugating `H` by a permutation matrix `P_σ` simply permutes entries with zero multiplications. -/
theorem permMatrix_conj_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (H : Matrix ι ι ℂ) (i j : ι) :
    (permMatrix σ * H * (permMatrix σ)ᴴ) i j = H (σ.symm i) (σ.symm j) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permMatrix, Matrix.of_apply]
  have hinner : ∀ x : ι,
      (∑ k : ι, (if i = σ k then (1 : ℂ) else 0) * H k x) = H (σ.symm i) x := by
    intro x
    have hiff : ∀ k : ι, (i = σ k) ↔ (k = σ.symm i) := fun k ↦ by
      constructor
      · intro h; rw [h, Equiv.symm_apply_apply]
      · intro h; rw [h, Equiv.apply_symm_apply]
    simp [hiff]
  simp only [hinner]
  have hiff2 : ∀ x : ι, (j = σ x) ↔ (x = σ.symm j) := fun x ↦ by
    constructor
    · intro h; rw [h, Equiv.symm_apply_apply]
    · intro h; rw [h, Equiv.apply_symm_apply]
  simp [hiff2]

/-- Embedding a local `k`-qubit permutation gate `τ` on active qubits `A` yields a global
permutation matrix on `Fin (2 ^ n)`. -/
theorem embedLocalOp_permMatrix {n : ℕ} (A : List ℕ) (hA : ValidActiveQubits n A)
    (τ : Equiv.Perm (Fin (2 ^ A.length))) :
    embedLocalOp n A hA (permMatrix τ) =
      permMatrix ((insertBitsEquiv n A hA).symm.trans
        ((Equiv.prodCongr (Equiv.refl _) τ).trans (insertBitsEquiv n A hA))) := by
  ext i j
  obtain ⟨⟨s, a⟩, rfl⟩ := (insertBitsEquiv n A hA).surjective i
  obtain ⟨⟨s', a'⟩, rfl⟩ := (insertBitsEquiv n A hA).surjective j
  simp only [embedLocalOp_apply, permMatrix, Matrix.of_apply, Equiv.trans_apply,
    Equiv.symm_apply_apply, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply,
    Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  by_cases hs : s = s'
  · simp [hs]
  · simp [hs]

/-! ### Single-qubit depolarising channel (§4.1, `main.tex:590-596`) -/

/-- Kraus operators of the single-qubit depolarising channel (`main.tex:591-595`):
`√(1 - p) I`, `√(p / 3) X`, `√(p / 3) Y`, `√(p / 3) Z`. -/
noncomputable def depolarisingKraus (p : ℝ) : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => ((Real.sqrt (1 - p) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  | ⟨1, _⟩ => ((Real.sqrt (p / 3) : ℝ) : ℂ) • pauliX2
  | ⟨2, _⟩ => ((Real.sqrt (p / 3) : ℝ) : ℂ) • pauliY2
  | ⟨3, _⟩ => ((Real.sqrt (p / 3) : ℝ) : ℂ) • pauliZ2

/-- Explicit formula for the single-qubit depolarising channel (`main.tex:592`):
`ρ ↦ (1 - p) ρ + (p / 3) (X ρ X + Y ρ Y + Z ρ Z)` for `p ∈ [0, 1]`. -/
theorem depolarisingKraus_eq_formula {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    krausMap (depolarisingKraus p) ρ =
      ((1 - p : ℝ) : ℂ) • ρ +
        ((p / 3 : ℝ) : ℂ) •
          (pauliX2 * ρ * pauliX2 + pauliY2 * ρ * pauliY2 + pauliZ2 * ρ * pauliZ2) := by
  have hsq1 : ((Real.sqrt (1 - p) : ℝ) : ℂ) * ((Real.sqrt (1 - p) : ℝ) : ℂ) =
      ((1 - p : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (by linarith)
  have hsq2 : ((Real.sqrt (p / 3) : ℝ) : ℂ) * ((Real.sqrt (p / 3) : ℝ) : ℂ) =
      ((p / 3 : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (by linarith)
  rw [krausMap_eq_sum, Fin.sum_univ_four]
  simp only [depolarisingKraus, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.conjTranspose_one, pauliX2_isHermitian.eq, pauliY2_isHermitian.eq,
    pauliZ2_isHermitian.eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq1, hsq2,
    Matrix.one_mul, Matrix.mul_one, smul_add, add_assoc]

/-- The depolarising Kraus operators satisfy the trace-preserving completeness relation
`∑ K_α† K_α = I` for `p ∈ [0, 1]` (`main.tex:595-597`). -/
theorem depolarisingKraus_tp {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ i, (depolarisingKraus p i)ᴴ * depolarisingKraus p i = 1 := by
  have hsq1 : ((Real.sqrt (1 - p) : ℝ) : ℂ) * ((Real.sqrt (1 - p) : ℝ) : ℂ) =
      ((1 - p : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (by linarith)
  have hsq2 : ((Real.sqrt (p / 3) : ℝ) : ℂ) * ((Real.sqrt (p / 3) : ℝ) : ℂ) =
      ((p / 3 : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (by linarith)
  rw [Fin.sum_univ_four]
  simp only [depolarisingKraus, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.conjTranspose_one, pauliX2_isHermitian.eq, pauliY2_isHermitian.eq,
    pauliZ2_isHermitian.eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq1, hsq2,
    Matrix.one_mul, pauliX2_mul_self, pauliY2_mul_self, pauliZ2_mul_self]
  rw [← add_smul, ← add_smul, ← add_smul]
  have hcoeff : ((1 - p : ℝ) : ℂ) + ((p / 3 : ℝ) : ℂ) + ((p / 3 : ℝ) : ℂ) +
      ((p / 3 : ℝ) : ℂ) = 1 := by
    push_cast; ring
  rw [hcoeff, one_smul]

/-- The single-qubit depolarising channel preserves `Cslib.Quantum.IsDensityMatrix`. -/
theorem depolarisingKraus_isDensityMatrix {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    Cslib.Quantum.IsDensityMatrix (krausMap (depolarisingKraus p) ρ) :=
  isDensityMatrix_krausMap (depolarisingKraus p) (depolarisingKraus_tp hp0 hp1) hρ

/-- For the single-qubit depolarising channel, the row-major and column-major transfer matrices
coincide (`S_row = S_col`) because `I, X, Z` are real and `Ȳ = -Y` gives `Ȳ ⊗ Y = Y ⊗ Ȳ`. -/
theorem depolarisingKraus_transferMatrixRow_eq_col (p : ℝ) :
    transferMatrixRow (depolarisingKraus p) = transferMatrixCol (depolarisingKraus p) := by
  have hYstar : pauliY2.map star = -pauliY2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY2_apply]
  have hXstar : pauliX2.map star = pauliX2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX2_apply]
  have hZstar : pauliZ2.map star = pauliZ2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ2_apply]
  have h1star : (1 : Matrix (Fin 2) (Fin 2) ℂ).map star = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [transferMatrixRow_eq_sum, transferMatrixCol_eq_sum, Fin.sum_univ_four, Fin.sum_univ_four]
  have hterm : ∀ (c : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ),
      M.map star = M ∨ M.map star = -M →
      ((c : ℂ) • M) ⊗ₖ ((c : ℂ) • M).map star = ((c : ℂ) • M).map star ⊗ₖ ((c : ℂ) • M) := by
    intro c M hM
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    rcases hM with hpos | hneg
    · have hmap : ((c : ℂ) • M).map star = (c : ℂ) • M := by
        ext x y
        have hxy : star (M x y) = M x y := congrFun (congrFun hpos x) y
        change star ((c : ℂ) * M x y) = (c : ℂ) * M x y
        rw [star_mul, mul_comm, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, hxy]
      rw [hmap]
    · have hmap : ((c : ℂ) • M).map star = -((c : ℂ) • M) := by
        ext x y
        have hxy : star (M x y) = -M x y := congrFun (congrFun hneg x) y
        change star ((c : ℂ) * M x y) = -((c : ℂ) * M x y)
        rw [star_mul, mul_comm, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, hxy,
          mul_neg]
      rw [hmap]
      simp [Matrix.kroneckerMap_apply]
  simp only [depolarisingKraus]
  rw [hterm _ 1 (Or.inl h1star), hterm _ pauliX2 (Or.inl hXstar),
    hterm _ pauliY2 (Or.inr hYstar), hterm _ pauliZ2 (Or.inl hZstar)]

end Papers.arxiv_2604_15765

end
