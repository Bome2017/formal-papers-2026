module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prajwal Panth, "Secure and Parallel
   Determinant Computation for Large-Scale Matrices in Edge Environments", arXiv:2605.22039,
   https://arxiv.org/abs/2605.22039. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2605_22039.Rotation

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Element-Wise Obfuscation, CED Encryption, Deciphering, and Privacy Analysis

Formalization of Sections 4.1–4.3 (SeedGen, KeyGen, Cipher), Section 4.6.2 (Decipher),
Section 5.1.2 (Determinant Recovery), and Section 5.2 (Input and Output Privacy) of
Prajwal Panth, *Secure and Parallel Determinant Computation for Large-Scale Matrices in Edge
Environments* (`arXiv:2605.22039`).

## Main definitions

- `Papers.arxiv_2605_22039.matrixMean`, `matrixMax`: matrix mean `μ` and maximum entry `M_max`
  used in `SeedGen` (`main.tex:537, 542`).
- `Papers.arxiv_2605_22039.IsBlindingVector`: blinding vector predicate `∏ i, v i = ψ` and
  `∀ i, v i ≠ 1` (`main.tex:567`).
- `Papers.arxiv_2605_22039.ewdMatrix`, `ewmMatrix`: Element-wise Division (EWD) and Element-wise
  Multiplication (EWM) (`main.tex:585, 592`).
- `Papers.arxiv_2605_22039.rotationDegree`: quantized seed rotation index `(ψ' % 3) + 1 ∈ {1,2,3}`
  (`main.tex:618`).
- `Papers.arxiv_2605_22039.cipherEWD`, `cipherEWM`: Composite Element Distortion (CED) combining
  EWO and PRT rotation (`main.tex:573-621`).
- `Papers.arxiv_2605_22039.paperDecipherEWD`, `paperDecipherEWM`: literal decipher formulas from
  `main.tex:1012, 1017, 1058, 1062, 1115, 1119` using sign factor `(-1)^k`.
- `Papers.arxiv_2605_22039.decipherEWD`, `decipherEWM`: repaired decipher formulas using the
  dimension-dependent PRT sign factor `(-1)^(k * (n / 2))`.

## Main results

- `Papers.arxiv_2605_22039.exists_isBlindingVector`: existence of valid blinding vectors for all
  `n ≥ 2` and `ψ ≠ 0`.
- `Papers.arxiv_2605_22039.det_ewdMatrix`, `det_ewmMatrix`, `det_cipherEWD`, `det_cipherEWM`:
  exact determinant scaling laws for EWD, EWM, and CED.
- `Papers.arxiv_2605_22039.decipherEWD_cipherEWD`, `decipherEWM_cipherEWM`: exact determinant
  recovery for all matrix sizes `n` and rotation indices `k`.
- `Papers.arxiv_2605_22039.refute_paper_prt_sign_formula`, `refute_paperDecipherEWD`,
  `refute_paperDecipherEWM`, `paperDecipherEWD_eq_det_iff`, `paperDecipherEWM_eq_det_iff`:
  counterexamples and exact domain characterization for the paper's `(-1)^Rotate(ψ)` sign factor
  (`main.tex:1012, 1017, 1058, 1062, 1103, 1115, 1119`).
- `Papers.arxiv_2605_22039.exists_plaintext_of_det_ne_zero_ewd`,
  `exists_plaintext_of_det_ne_zero_ewm`: algebraic output non-identifiability on nonsingular
  matrices (`n ≥ 2`).
- `Papers.arxiv_2605_22039.det_cipherEWD_eq_zero_iff`, `card_zero_entries_cipherEWD`,
  `ewdMatrix_row_ratio_eq`: exact structural invariants (singularity, zero count, row ratios)
  preserved by CED encryption.
-/

public section

namespace Papers.arxiv_2605_22039

section SeedAndKeyGen

/-- Arithmetic mean `μ = (1 / n^2) ∑_{i,j} M_{ij}` computed in `SeedGen` (`main.tex:537`). -/
noncomputable def matrixMean {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin n, M i j) / (n : ℝ) ^ 2

/-- Maximum entry `M_max = max_{i,j} M_{ij}` of a nonempty square matrix (`main.tex:542`). -/
noncomputable def matrixMax {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (Finset.univ : Finset (Fin n × Fin n)).sup'
    ⟨(0, 0), Finset.mem_univ _⟩ (fun p ↦ M p.1 p.2)

/-- Every entry of `M` is at most `matrixMax M`. -/
theorem le_matrixMax {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    M i j ≤ matrixMax M :=
  Finset.le_sup' (fun p : Fin n × Fin n ↦ M p.1 p.2) (Finset.mem_univ (i, j))

/-- `matrixMax M` is attained by some entry of `M`. -/
theorem exists_eq_matrixMax {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) ℝ) :
    ∃ i j : Fin n, M i j = matrixMax M := by
  obtain ⟨⟨i, j⟩, _, hij⟩ :=
    Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (Fin n × Fin n)))
      ⟨(0, 0), Finset.mem_univ _⟩ (fun p ↦ M p.1 p.2)
  exact ⟨i, j, hij.symm⟩

/-- Valid blinding vector predicate (`main.tex:567`): `∏ i, v i = ψ` and `∀ i, v i ≠ 1`. -/
def IsBlindingVector {n : ℕ} (ψ : ℝ) (v : Fin n → ℝ) : Prop :=
  (∏ i : Fin n, v i = ψ) ∧ (∀ i : Fin n, v i ≠ 1)

/-- Characterization of `IsBlindingVector`. -/
theorem isBlindingVector_iff {n : ℕ} {ψ : ℝ} {v : Fin n → ℝ} :
    IsBlindingVector ψ v ↔ (∏ i : Fin n, v i = ψ) ∧ (∀ i : Fin n, v i ≠ 1) :=
  Iff.rfl

/-- Product equation for a valid blinding vector. -/
theorem IsBlindingVector.prod_eq {n : ℕ} {ψ : ℝ} {v : Fin n → ℝ}
    (hv : IsBlindingVector ψ v) : ∏ i : Fin n, v i = ψ :=
  hv.1

/-- If `v` is a blinding vector for a nonzero seed `ψ`, then every coordinate `v i` is nonzero. -/
theorem IsBlindingVector.ne_zero {n : ℕ} {ψ : ℝ} {v : Fin n → ℝ}
    (hv : IsBlindingVector ψ v) (hψ : ψ ≠ 0) (i : Fin n) : v i ≠ 0 := by
  intro hi
  apply hψ
  rw [← hv.1]
  exact Finset.prod_eq_zero (Finset.mem_univ i) hi

/-- For every `n ≥ 2` and seed `ψ : ℝ`, there exists a valid blinding vector `v : Fin n → ℝ`
satisfying `∏ i, v i = ψ` and `∀ i, v i ≠ 1` (`main.tex:567`). -/
theorem exists_isBlindingVector {n : ℕ} (hn : 2 ≤ n) (ψ : ℝ) :
    ∃ v : Fin n → ℝ, IsBlindingVector ψ v := by
  classical
  let lastIdx : Fin n := ⟨n - 1, by omega⟩
  let prevIdx : Fin n := ⟨0, by omega⟩
  have hne : prevIdx ≠ lastIdx := by
    intro h
    have hv : (0 : ℕ) = n - 1 := congrArg Fin.val h
    omega
  by_cases hcase : ψ = (2 : ℝ) ^ (n - 1)
  · refine ⟨fun i ↦ if i = prevIdx then 4 else if i = lastIdx then (1 : ℝ) / 2 else 2, ?_, ?_⟩
    · have hprod :
          (∏ i : Fin n, if i = prevIdx then (4 : ℝ) else if i = lastIdx then 1 / 2 else 2) =
            (2 : ℝ) ^ (n - 1) := by
        have hsplit1 :
            (∏ i : Fin n, if i = prevIdx then (4 : ℝ) else if i = lastIdx then 1 / 2 else 2) =
              4 * ∏ i ∈ Finset.univ.erase prevIdx,
                (if i = prevIdx then (4 : ℝ) else if i = lastIdx then 1 / 2 else 2) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ prevIdx)]
          simp only [↓reduceIte]
        have hmem_last : lastIdx ∈ Finset.univ.erase prevIdx :=
          Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
        have hsplit2 :
            (∏ i ∈ Finset.univ.erase prevIdx,
              (if i = prevIdx then (4 : ℝ) else if i = lastIdx then 1 / 2 else 2)) =
              (1 / 2 : ℝ) * ∏ i ∈ (Finset.univ.erase prevIdx).erase lastIdx,
                (if i = prevIdx then (4 : ℝ) else if i = lastIdx then 1 / 2 else 2) := by
          rw [← Finset.mul_prod_erase _ _ hmem_last]
          simp only [hne.symm, ↓reduceIte]
        have hrest :
            (∏ i ∈ (Finset.univ.erase prevIdx).erase lastIdx,
              (if i = prevIdx then (4 : ℝ) else if i = lastIdx then 1 / 2 else 2)) =
              (2 : ℝ) ^ (n - 2) := by
          calc
            (∏ i ∈ (Finset.univ.erase prevIdx).erase lastIdx,
                (if i = prevIdx then (4 : ℝ) else if i = lastIdx then 1 / 2 else 2)) =
                ∏ _i ∈ (Finset.univ.erase prevIdx).erase lastIdx, (2 : ℝ) := by
              refine Finset.prod_congr rfl fun i hi ↦ ?_
              have h1 : i ≠ lastIdx := (Finset.mem_erase.mp hi).1
              have h2 : i ≠ prevIdx := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
              simp only [h1, h2, ↓reduceIte]
            _ = (2 : ℝ) ^ ((Finset.univ.erase prevIdx).erase lastIdx).card := by
              rw [Finset.prod_const]
            _ = (2 : ℝ) ^ (n - 2) := by
              have hcard : ((Finset.univ.erase prevIdx).erase lastIdx).card = n - 2 := by
                rw [Finset.card_erase_of_mem hmem_last,
                  Finset.card_erase_of_mem (Finset.mem_univ prevIdx), Finset.card_fin]
                omega
              rw [hcard]
        rw [hsplit1, hsplit2, hrest]
        have hexp : n - 1 = (n - 2) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      rw [hprod, hcase]
    · intro i
      dsimp only
      split_ifs <;> norm_num
  · refine ⟨fun i ↦ if i = lastIdx then ψ / (2 : ℝ) ^ (n - 1) else 2, ?_, ?_⟩
    · have hsplit :
          (∏ i : Fin n, if i = lastIdx then ψ / (2 : ℝ) ^ (n - 1) else 2) =
            (ψ / (2 : ℝ) ^ (n - 1)) *
              ∏ i ∈ Finset.univ.erase lastIdx,
                (if i = lastIdx then ψ / (2 : ℝ) ^ (n - 1) else 2) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ lastIdx)]
        simp only [↓reduceIte]
      have hrest :
          (∏ i ∈ Finset.univ.erase lastIdx,
            (if i = lastIdx then ψ / (2 : ℝ) ^ (n - 1) else 2)) = (2 : ℝ) ^ (n - 1) := by
        calc
          (∏ i ∈ Finset.univ.erase lastIdx,
              (if i = lastIdx then ψ / (2 : ℝ) ^ (n - 1) else 2)) =
              ∏ _i ∈ Finset.univ.erase lastIdx, (2 : ℝ) := by
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            have h1 : i ≠ lastIdx := (Finset.mem_erase.mp hi).1
            simp only [h1, ↓reduceIte]
          _ = (2 : ℝ) ^ (Finset.univ.erase lastIdx).card := by
            rw [Finset.prod_const]
          _ = (2 : ℝ) ^ (n - 1) := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ lastIdx), Finset.card_fin]
      rw [hsplit, hrest]
      have hpow_ne : ((2 : ℝ) ^ (n - 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
      exact div_mul_cancel₀ ψ hpow_ne
    · intro i
      dsimp only
      split_ifs with hi
      · intro hdiv
        have hpow_ne : ((2 : ℝ) ^ (n - 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
        apply hcase
        calc
          ψ = (ψ / (2 : ℝ) ^ (n - 1)) * (2 : ℝ) ^ (n - 1) := (div_mul_cancel₀ ψ hpow_ne).symm
          _ = 1 * (2 : ℝ) ^ (n - 1) := by rw [hdiv]
          _ = (2 : ℝ) ^ (n - 1) := one_mul _
      · norm_num

/-- Rotation index `Rotate(ψ') = (ψ' mod 3) + 1 ∈ {1, 2, 3}` (`main.tex:600-619`). -/
def rotationDegree (ψ' : ℤ) : ℕ :=
  (ψ' % 3).toNat + 1

/-- `rotationDegree 0 = 1` (`90°` rotation). -/
@[simp]
theorem rotationDegree_zero : rotationDegree 0 = 1 := by
  rfl

/-- `rotationDegree ψ'` always lies in `{1, 2, 3}`, corresponding to `90°`, `180°`, `270°`
(`main.tex:600-619`). -/
theorem rotationDegree_mem (ψ' : ℤ) :
    rotationDegree ψ' = 1 ∨ rotationDegree ψ' = 2 ∨ rotationDegree ψ' = 3 := by
  unfold rotationDegree
  have h1 : 0 ≤ ψ' % 3 := Int.emod_nonneg ψ' (by decide)
  have h2 : ψ' % 3 < 3 := Int.emod_lt_of_pos ψ' (by decide)
  omega

end SeedAndKeyGen

section EWOAndCipher

/-- Element-wise Division (EWD) obfuscation: `m'_{ij} = m_{ij} / v_i` (`main.tex:585`). -/
def ewdMatrix {n : ℕ} {K : Type*} [Field K]
    (v : Fin n → K) (M : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦ M i j / v i

/-- Element-wise Multiplication (EWM) obfuscation: `m'_{ij} = m_{ij} * v_i` (`main.tex:592`). -/
def ewmMatrix {n : ℕ} {R : Type*} [Mul R]
    (v : Fin n → R) (M : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ M i j * v i

/-- Entry formula for `ewdMatrix`. -/
theorem ewdMatrix_apply {n : ℕ} {K : Type*} [Field K]
    (v : Fin n → K) (M : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    ewdMatrix v M i j = M i j / v i := by
  rfl

/-- Entry formula for `ewmMatrix`. -/
theorem ewmMatrix_apply {n : ℕ} {R : Type*} [Mul R]
    (v : Fin n → R) (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    ewmMatrix v M i j = M i j * v i := by
  rfl

/-- `ewdMatrix v M` equals left multiplication by `diagonal (fun i ↦ (v i)⁻¹)`. -/
theorem ewdMatrix_eq_diagonal_mul {n : ℕ} {K : Type*} [Field K]
    (v : Fin n → K) (M : Matrix (Fin n) (Fin n) K) :
    ewdMatrix v M = Matrix.diagonal (fun i ↦ (v i)⁻¹) * M := by
  ext i j
  rw [ewdMatrix_apply, Matrix.diagonal_mul, div_eq_inv_mul]

/-- `ewmMatrix v M` equals left multiplication by `diagonal v`. -/
theorem ewmMatrix_eq_diagonal_mul {n : ℕ} {R : Type*} [CommRing R]
    (v : Fin n → R) (M : Matrix (Fin n) (Fin n) R) :
    ewmMatrix v M = Matrix.diagonal v * M := by
  ext i j
  rw [ewmMatrix_apply, Matrix.diagonal_mul, mul_comm]

/-- Determinant scaling law for EWD: `det (ewdMatrix v M) = det M / ∏ i, v i` (`main.tex:585`). -/
theorem det_ewdMatrix {n : ℕ} {K : Type*} [Field K]
    (v : Fin n → K) (M : Matrix (Fin n) (Fin n) K) :
    (ewdMatrix v M).det = M.det / ∏ i : Fin n, v i := by
  rw [ewdMatrix_eq_diagonal_mul, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_inv_distrib,
    div_eq_inv_mul]

/-- Determinant scaling law for EWM: `det (ewmMatrix v M) = det M * ∏ i, v i` (`main.tex:592`). -/
theorem det_ewmMatrix {n : ℕ} {R : Type*} [CommRing R]
    (v : Fin n → R) (M : Matrix (Fin n) (Fin n) R) :
    (ewmMatrix v M).det = M.det * ∏ i : Fin n, v i := by
  rw [ewmMatrix_eq_diagonal_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm]

/-- Composite Element Distortion (CED) with EWD + `k`-fold `90°` PRT rotation
(`main.tex:573-621`). -/
def cipherEWD {n : ℕ} {K : Type*} [Field K]
    (v : Fin n → K) (k : ℕ) (M : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  rotateQuarter k (ewdMatrix v M)

/-- Composite Element Distortion (CED) with EWM + `k`-fold `90°` PRT rotation
(`main.tex:573-621`). -/
def cipherEWM {n : ℕ} {R : Type*} [Mul R]
    (v : Fin n → R) (k : ℕ) (M : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  rotateQuarter k (ewmMatrix v M)

/-- Composition decomposition of `cipherEWD`. -/
theorem cipherEWD_eq {n : ℕ} {K : Type*} [Field K]
    (v : Fin n → K) (k : ℕ) (M : Matrix (Fin n) (Fin n) K) :
    cipherEWD v k M = rotateQuarter k (ewdMatrix v M) := by
  rfl

/-- Exact determinant of `cipherEWD v k M`. -/
theorem det_cipherEWD {n : ℕ} {K : Type*} [Field K]
    (v : Fin n → K) (k : ℕ) (M : Matrix (Fin n) (Fin n) K) :
    (cipherEWD v k M).det = (-1 : K) ^ (k * (n / 2)) * (M.det / ∏ i : Fin n, v i) := by
  rw [cipherEWD, det_rotateQuarter, det_ewdMatrix]

/-- Exact determinant of `cipherEWM v k M`. -/
theorem det_cipherEWM {n : ℕ} {R : Type*} [CommRing R]
    (v : Fin n → R) (k : ℕ) (M : Matrix (Fin n) (Fin n) R) :
    (cipherEWM v k M).det = (-1 : R) ^ (k * (n / 2)) * (M.det * ∏ i : Fin n, v i) := by
  rw [cipherEWM, det_rotateQuarter, det_ewmMatrix]

/-- Applying EWD before or after PRT rotation yields the same determinant. -/
theorem det_cipherEWD_comm {n : ℕ} {K : Type*} [Field K]
    (v : Fin n → K) (k : ℕ) (M : Matrix (Fin n) (Fin n) K) :
    (rotateQuarter k (ewdMatrix v M)).det = (ewdMatrix v (rotateQuarter k M)).det := by
  rw [det_rotateQuarter, det_ewdMatrix, det_ewdMatrix, det_rotateQuarter, mul_div_assoc]

/-- Applying EWM before or after PRT rotation yields the same determinant. -/
theorem det_cipherEWM_comm {n : ℕ} {R : Type*} [CommRing R]
    (v : Fin n → R) (k : ℕ) (M : Matrix (Fin n) (Fin n) R) :
    (rotateQuarter k (ewmMatrix v M)).det = (ewmMatrix v (rotateQuarter k M)).det := by
  rw [det_rotateQuarter, det_ewmMatrix, det_ewmMatrix, det_rotateQuarter, mul_assoc]

end EWOAndCipher

section DecipherAndSignDiscrepancy

/-- Literal EWD determinant recovery formula stated in `main.tex:1012, 1058, 1115`:
`det(X) * (-1)^Rotate(ψ) * ψ`. -/
def paperDecipherEWD (detX ψ : ℝ) (k : ℕ) : ℝ :=
  detX * (-1 : ℝ) ^ k * ψ

/-- Literal EWM determinant recovery formula stated in `main.tex:1017, 1062, 1119`:
`det(X) * (-1)^Rotate(ψ) / ψ`. -/
noncomputable def paperDecipherEWM (detX ψ : ℝ) (k : ℕ) : ℝ :=
  detX * (-1 : ℝ) ^ k / ψ

/-- Repaired EWD determinant recovery formula incorporating the dimension-dependent PRT sign
`(-1)^(k * (n / 2))` from Section 2.1 (`main.tex:264-277, 334, 351, 361`). -/
def decipherEWD (n : ℕ) (detX ψ : ℝ) (k : ℕ) : ℝ :=
  detX * (-1 : ℝ) ^ (k * (n / 2)) * ψ

/-- Repaired EWM determinant recovery formula incorporating the dimension-dependent PRT sign
`(-1)^(k * (n / 2))` from Section 2.1 (`main.tex:264-277, 334, 351, 361`). -/
noncomputable def decipherEWM (n : ℕ) (detX ψ : ℝ) (k : ℕ) : ℝ :=
  detX * (-1 : ℝ) ^ (k * (n / 2)) / ψ

/-- **Repaired EWD + PRT Determinant Recovery Theorem**: for all `n`, all rotation indices `k`,
and any valid blinding vector `v` with `∏ i, v i = ψ ≠ 0`, `decipherEWD` recovers `det M`
exactly. -/
theorem decipherEWD_cipherEWD {n : ℕ} {ψ : ℝ} {v : Fin n → ℝ}
    (hv : IsBlindingVector ψ v) (hψ : ψ ≠ 0) (k : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    decipherEWD n (cipherEWD v k M).det ψ k = M.det := by
  unfold decipherEWD
  rw [det_cipherEWD, hv.1]
  have hsq : ((-1 : ℝ) ^ (k * (n / 2))) * ((-1 : ℝ) ^ (k * (n / 2))) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc
    ((-1 : ℝ) ^ (k * (n / 2)) * (M.det / ψ)) * (-1 : ℝ) ^ (k * (n / 2)) * ψ =
        (((-1 : ℝ) ^ (k * (n / 2))) * ((-1 : ℝ) ^ (k * (n / 2)))) * (M.det / ψ * ψ) := by ring
    _ = 1 * M.det := by rw [hsq, div_mul_cancel₀ M.det hψ]
    _ = M.det := one_mul _

/-- **Repaired EWM + PRT Determinant Recovery Theorem**: for all `n`, all rotation indices `k`,
and any valid blinding vector `v` with `∏ i, v i = ψ ≠ 0`, `decipherEWM` recovers `det M`
exactly. -/
theorem decipherEWM_cipherEWM {n : ℕ} {ψ : ℝ} {v : Fin n → ℝ}
    (hv : IsBlindingVector ψ v) (hψ : ψ ≠ 0) (k : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    decipherEWM n (cipherEWM v k M).det ψ k = M.det := by
  unfold decipherEWM
  rw [det_cipherEWM, hv.1]
  have hsq : ((-1 : ℝ) ^ (k * (n / 2))) * ((-1 : ℝ) ^ (k * (n / 2))) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc
    ((-1 : ℝ) ^ (k * (n / 2)) * (M.det * ψ)) * (-1 : ℝ) ^ (k * (n / 2)) / ψ =
        (((-1 : ℝ) ^ (k * (n / 2))) * ((-1 : ℝ) ^ (k * (n / 2)))) * (M.det * ψ / ψ) := by ring
    _ = 1 * M.det := by rw [hsq, mul_div_cancel_right₀ M.det hψ]
    _ = M.det := one_mul _

private lemma neg_one_pow_mul_eq_one_iff (n k : ℕ) :
    ((-1 : ℝ) ^ (k * (n / 2)) * (-1 : ℝ) ^ k = 1) ↔
      Even k ∨ n % 4 = 2 ∨ n % 4 = 3 := by
  rw [← pow_add, neg_one_pow_eq_pow_mod_two]
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hodd, h2, h3⟩
    have hk_mod : k % 2 = 1 := Nat.odd_iff.mp hodd
    have hn_mod : (n / 2) % 2 = 0 := by omega
    have hsum_mod : (k * (n / 2) + k) % 2 = 1 := by
      rw [Nat.add_mod, Nat.mul_mod, hk_mod, hn_mod]
    rw [hsum_mod, pow_one] at h
    norm_num at h
  · intro h
    have hsum_mod : (k * (n / 2) + k) % 2 = 0 := by
      rcases h with heven | h2 | h3
      · have hk_mod : k % 2 = 0 := Nat.even_iff.mp heven
        rw [Nat.add_mod, Nat.mul_mod, hk_mod]
        omega
      · have hn_mod : (n / 2) % 2 = 1 := by omega
        rw [Nat.add_mod, Nat.mul_mod, hn_mod]
        omega
      · have hn_mod : (n / 2) % 2 = 1 := by omega
        rw [Nat.add_mod, Nat.mul_mod, hn_mod]
        omega
    rw [hsum_mod, pow_zero]

/-- Exact characterization of when the literal paper EWD recovery formula (`main.tex:1012, 1058,
1115`) equals `det M`: it holds iff `det M = 0`, `k` is even (`180°`), or `n ≡ 2, 3 (mod 4)`. -/
theorem paperDecipherEWD_eq_det_iff {n : ℕ} {ψ : ℝ} {v : Fin n → ℝ}
    (hv : IsBlindingVector ψ v) (hψ : ψ ≠ 0) (k : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    paperDecipherEWD (cipherEWD v k M).det ψ k = M.det ↔
      M.det = 0 ∨ Even k ∨ n % 4 = 2 ∨ n % 4 = 3 := by
  unfold paperDecipherEWD
  rw [det_cipherEWD, hv.1]
  have heq :
      ((-1 : ℝ) ^ (k * (n / 2)) * (M.det / ψ)) * (-1 : ℝ) ^ k * ψ =
        ((-1 : ℝ) ^ (k * (n / 2)) * (-1 : ℝ) ^ k) * M.det := by
    calc
      ((-1 : ℝ) ^ (k * (n / 2)) * (M.det / ψ)) * (-1 : ℝ) ^ k * ψ =
          ((-1 : ℝ) ^ (k * (n / 2)) * (-1 : ℝ) ^ k) * (M.det / ψ * ψ) := by ring
      _ = ((-1 : ℝ) ^ (k * (n / 2)) * (-1 : ℝ) ^ k) * M.det := by rw [div_mul_cancel₀ M.det hψ]
  rw [heq]
  constructor
  · intro h
    by_cases hdet : M.det = 0
    · exact Or.inl hdet
    · right
      rw [← neg_one_pow_mul_eq_one_iff]
      have h' : ((-1 : ℝ) ^ (k * (n / 2)) * (-1 : ℝ) ^ k) * M.det = 1 * M.det := by
        simpa only [one_mul] using h
      exact mul_right_cancel₀ hdet h'
  · rintro (hdet | hsign)
    · rw [hdet, mul_zero]
    · rw [(neg_one_pow_mul_eq_one_iff n k).mpr hsign, one_mul]

/-- Exact characterization of when the literal paper EWM recovery formula (`main.tex:1017, 1062,
1119`) equals `det M`: it holds iff `det M = 0`, `k` is even (`180°`), or `n ≡ 2, 3 (mod 4)`. -/
theorem paperDecipherEWM_eq_det_iff {n : ℕ} {ψ : ℝ} {v : Fin n → ℝ}
    (hv : IsBlindingVector ψ v) (hψ : ψ ≠ 0) (k : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    paperDecipherEWM (cipherEWM v k M).det ψ k = M.det ↔
      M.det = 0 ∨ Even k ∨ n % 4 = 2 ∨ n % 4 = 3 := by
  unfold paperDecipherEWM
  rw [det_cipherEWM, hv.1]
  have heq :
      ((-1 : ℝ) ^ (k * (n / 2)) * (M.det * ψ)) * (-1 : ℝ) ^ k / ψ =
        ((-1 : ℝ) ^ (k * (n / 2)) * (-1 : ℝ) ^ k) * M.det := by
    calc
      ((-1 : ℝ) ^ (k * (n / 2)) * (M.det * ψ)) * (-1 : ℝ) ^ k / ψ =
          ((-1 : ℝ) ^ (k * (n / 2)) * (-1 : ℝ) ^ k) * (M.det * ψ / ψ) := by ring
      _ = ((-1 : ℝ) ^ (k * (n / 2)) * (-1 : ℝ) ^ k) * M.det := by
        rw [mul_div_cancel_right₀ M.det hψ]
  rw [heq]
  constructor
  · intro h
    by_cases hdet : M.det = 0
    · exact Or.inl hdet
    · right
      rw [← neg_one_pow_mul_eq_one_iff]
      have h' : ((-1 : ℝ) ^ (k * (n / 2)) * (-1 : ℝ) ^ k) * M.det = 1 * M.det := by
        simpa only [one_mul] using h
      exact mul_right_cancel₀ hdet h'
  · rintro (hdet | hsign)
    · rw [hdet, mul_zero]
    · rw [(neg_one_pow_mul_eq_one_iff n k).mpr hsign, one_mul]

/-- **Counterexample to literal PRT sign identity (`main.tex:1103`)**: for the paper's own
illustrative size `n = 4` (`n ≡ 0 mod 4`) and a `90°` rotation (`k = 1 = rotationDegree 0`),
`det (rotateQuarter 1 M) ≠ det M * (-1)^1`. -/
theorem refute_paper_prt_sign_formula :
    ∃ (M : Matrix (Fin 4) (Fin 4) ℝ) (ψ' : ℤ),
      M.det ≠ 0 ∧ rotationDegree ψ' = 1 ∧
      (rotateQuarter (rotationDegree ψ') M).det ≠ M.det * (-1 : ℝ) ^ (rotationDegree ψ') := by
  refine ⟨(1 : Matrix (Fin 4) (Fin 4) ℝ), 0, ?_, rfl, ?_⟩
  · rw [Matrix.det_one]
    norm_num
  · rw [show rotationDegree 0 = 1 from rfl, rotateQuarter_one,
      det_rotate90_of_mod_four_eq_zero_or_one (Or.inl rfl), Matrix.det_one]
    norm_num

/-- **Counterexample to literal EWD Decipher formula (`main.tex:1012, 1058, 1115`)**: on a
`4 × 4` nonsingular matrix with valid blinding vector `v = (2, 2, 2, 2)` (`ψ = 16 ≠ 0`,
`∀ i, v i ≠ 1`) and `90°` rotation (`k = 1`), `paperDecipherEWD` returns `-det M ≠ det M`. -/
theorem refute_paperDecipherEWD :
    ∃ (M : Matrix (Fin 4) (Fin 4) ℝ) (ψ : ℝ) (v : Fin 4 → ℝ) (k : ℕ),
      M.det ≠ 0 ∧ ψ ≠ 0 ∧ IsBlindingVector ψ v ∧ k = rotationDegree 0 ∧
      paperDecipherEWD (cipherEWD v k M).det ψ k ≠ M.det := by
  have hv : IsBlindingVector (16 : ℝ) (fun _ : Fin 4 ↦ (2 : ℝ)) := by
    refine ⟨?_, fun _ ↦ by norm_num⟩
    simp only [Finset.prod_const, Finset.card_fin]
    norm_num
  refine ⟨(1 : Matrix (Fin 4) (Fin 4) ℝ), 16, fun _ ↦ 2, 1, ?_, by norm_num, hv, rfl, ?_⟩
  · rw [Matrix.det_one]
    norm_num
  · rw [ne_eq, paperDecipherEWD_eq_det_iff hv (by norm_num), Matrix.det_one]
    intro h
    rcases h with h1 | h2 | h3 | h4
    · norm_num at h1
    · exact Nat.not_even_one h2
    · omega
    · omega

/-- **Counterexample to literal EWM Decipher formula (`main.tex:1017, 1062, 1119`)**: on a
`4 × 4` nonsingular matrix with valid blinding vector `v = (2, 2, 2, 2)` (`ψ = 16 ≠ 0`,
`∀ i, v i ≠ 1`) and `90°` rotation (`k = 1`), `paperDecipherEWM` returns `-det M ≠ det M`. -/
theorem refute_paperDecipherEWM :
    ∃ (M : Matrix (Fin 4) (Fin 4) ℝ) (ψ : ℝ) (v : Fin 4 → ℝ) (k : ℕ),
      M.det ≠ 0 ∧ ψ ≠ 0 ∧ IsBlindingVector ψ v ∧ k = rotationDegree 0 ∧
      paperDecipherEWM (cipherEWM v k M).det ψ k ≠ M.det := by
  have hv : IsBlindingVector (16 : ℝ) (fun _ : Fin 4 ↦ (2 : ℝ)) := by
    refine ⟨?_, fun _ ↦ by norm_num⟩
    simp only [Finset.prod_const, Finset.card_fin]
    norm_num
  refine ⟨(1 : Matrix (Fin 4) (Fin 4) ℝ), 16, fun _ ↦ 2, 1, ?_, by norm_num, hv, rfl, ?_⟩
  · rw [Matrix.det_one]
    norm_num
  · rw [ne_eq, paperDecipherEWM_eq_det_iff hv (by norm_num), Matrix.det_one]
    intro h
    rcases h with h1 | h2 | h3 | h4
    · norm_num at h1
    · exact Nat.not_even_one h2
    · omega
    · omega

end DecipherAndSignDiscrepancy

section PrivacyAnalysis

private lemma rotateQuarter_inv_right {n : ℕ} {R : Type*} (k : ℕ)
    (X : Matrix (Fin n) (Fin n) R) :
    rotateQuarter k (rotateQuarter (4 - k % 4) X) = X := by
  rw [← rotateQuarter_add, rotateQuarter_mod_four]
  have hmod : (k + (4 - k % 4)) % 4 = 0 := by omega
  rw [hmod, rotateQuarter_zero]

/-- **Algebraic Output Non-Identifiability (EWD)** (Section 5.2, `main.tex:1109-1127`): for `n ≥ 2`,
any nonsingular ciphertext `X`, any target nonzero determinant `d ≠ 0`, and any rotation index `k`,
there exist a valid blinding vector `v` and plaintext matrix `M` encrypting to `X` under EWD+PRT
with `det M = d`. -/
theorem exists_plaintext_of_det_ne_zero_ewd {n : ℕ} (hn : 2 ≤ n)
    (X : Matrix (Fin n) (Fin n) ℝ) (hX : X.det ≠ 0) (k : ℕ) {d : ℝ} (hd : d ≠ 0) :
    ∃ (ψ : ℝ) (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ),
      ψ ≠ 0 ∧ IsBlindingVector ψ v ∧ cipherEWD v k M = X ∧ M.det = d := by
  let s : ℝ := (-1 : ℝ) ^ (k * (n / 2))
  have hs : s ≠ 0 := pow_ne_zero _ (by norm_num)
  let ψ : ℝ := d / (s * X.det)
  have hψ : ψ ≠ 0 := div_ne_zero hd (mul_ne_zero hs hX)
  obtain ⟨v, hv⟩ := exists_isBlindingVector hn ψ
  let M : Matrix (Fin n) (Fin n) ℝ := ewmMatrix v (rotateQuarter (4 - k % 4) X)
  refine ⟨ψ, v, M, hψ, hv, ?_, ?_⟩
  · have hewd : ewdMatrix v M = rotateQuarter (4 - k % 4) X := by
      ext i j
      rw [ewdMatrix_apply]
      dsimp only [M]
      rw [ewmMatrix_apply]
      exact mul_div_cancel_right₀ _ (hv.ne_zero hψ i)
    rw [cipherEWD, hewd, rotateQuarter_inv_right]
  · have hdet_inv : (rotateQuarter (4 - k % 4) X).det = s * X.det := by
      rw [det_rotateQuarter]
      have hparity : ((4 - k % 4) * (n / 2)) % 2 = (k * (n / 2)) % 2 := by
        have hk : (4 - k % 4) % 2 = k % 2 := by omega
        rw [Nat.mul_mod, Nat.mul_mod k, hk]
      congr 1
      dsimp only [s]
      rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := k * (n / 2)), hparity]
    rw [det_ewmMatrix, hv.1, hdet_inv]
    exact mul_div_cancel₀ d (mul_ne_zero hs hX)

/-- **Algebraic Output Non-Identifiability (EWM)** (Section 5.2, `main.tex:1109-1127`): for `n ≥ 2`,
any nonsingular ciphertext `X`, any target nonzero determinant `d ≠ 0`, and any rotation index `k`,
there exist a valid blinding vector `v` and plaintext matrix `M` encrypting to `X` under EWM+PRT
with `det M = d`. -/
theorem exists_plaintext_of_det_ne_zero_ewm {n : ℕ} (hn : 2 ≤ n)
    (X : Matrix (Fin n) (Fin n) ℝ) (hX : X.det ≠ 0) (k : ℕ) {d : ℝ} (hd : d ≠ 0) :
    ∃ (ψ : ℝ) (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ),
      ψ ≠ 0 ∧ IsBlindingVector ψ v ∧ cipherEWM v k M = X ∧ M.det = d := by
  let s : ℝ := (-1 : ℝ) ^ (k * (n / 2))
  have hs : s ≠ 0 := pow_ne_zero _ (by norm_num)
  let ψ : ℝ := s * X.det / d
  have hψ : ψ ≠ 0 := div_ne_zero (mul_ne_zero hs hX) hd
  obtain ⟨v, hv⟩ := exists_isBlindingVector hn ψ
  let M : Matrix (Fin n) (Fin n) ℝ := ewdMatrix v (rotateQuarter (4 - k % 4) X)
  refine ⟨ψ, v, M, hψ, hv, ?_, ?_⟩
  · have hewm : ewmMatrix v M = rotateQuarter (4 - k % 4) X := by
      ext i j
      rw [ewmMatrix_apply]
      dsimp only [M]
      rw [ewdMatrix_apply]
      exact div_mul_cancel₀ _ (hv.ne_zero hψ i)
    rw [cipherEWM, hewm, rotateQuarter_inv_right]
  · have hdet_inv : (rotateQuarter (4 - k % 4) X).det = s * X.det := by
      rw [det_rotateQuarter]
      have hparity : ((4 - k % 4) * (n / 2)) % 2 = (k * (n / 2)) % 2 := by
        have hk : (4 - k % 4) % 2 = k % 2 := by omega
        rw [Nat.mul_mod, Nat.mul_mod k, hk]
      congr 1
      dsimp only [s]
      rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := k * (n / 2)), hparity]
    rw [det_ewdMatrix, hv.1, hdet_inv]
    dsimp only [ψ]
    field_simp [hs, hX, hd]

/-- **Singularity Leakage (EWD)**: CED with EWD preserves singularity identically:
`det (cipherEWD v k M) = 0 ↔ det M = 0`. Thus on any singular matrix, an adversary given `X`
recovers `det M = 0` deterministically (limiting the unconditional claims of `main.tex:486-490,
1129-1132`). -/
theorem det_cipherEWD_eq_zero_iff {n : ℕ} {v : Fin n → ℝ} (hv : ∀ i, v i ≠ 0)
    (k : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    (cipherEWD v k M).det = 0 ↔ M.det = 0 := by
  rw [det_cipherEWD]
  have hs : ((-1 : ℝ) ^ (k * (n / 2))) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hprod : (∏ i : Fin n, v i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hv i
  simp only [mul_eq_zero, hs, false_or, div_eq_zero_iff, hprod, or_false]

/-- **Singularity Leakage (EWM)**: CED with EWM preserves singularity identically:
`det (cipherEWM v k M) = 0 ↔ det M = 0`. -/
theorem det_cipherEWM_eq_zero_iff {n : ℕ} {v : Fin n → ℝ} (hv : ∀ i, v i ≠ 0)
    (k : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    (cipherEWM v k M).det = 0 ↔ M.det = 0 := by
  rw [det_cipherEWM]
  have hs : ((-1 : ℝ) ^ (k * (n / 2))) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hprod : (∏ i : Fin n, v i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hv i
  simp only [mul_eq_zero, hs, false_or, hprod, or_false]

/-- **Row-Ratio Invariance (EWD)**: EWD preserves ratios between entries in the same row
independently of the secret blinding vector `v` (`main.tex:585, 1072`). -/
theorem ewdMatrix_row_ratio_eq {n : ℕ} {v : Fin n → ℝ} (M : Matrix (Fin n) (Fin n) ℝ)
    {i j₁ j₂ : Fin n} (hvi : v i ≠ 0) :
    ewdMatrix v M i j₁ / ewdMatrix v M i j₂ = M i j₁ / M i j₂ := by
  rw [ewdMatrix_apply, ewdMatrix_apply]
  exact div_div_div_cancel_right₀ hvi (M i j₁) (M i j₂)

/-- **Row-Ratio Invariance (EWM)**: EWM preserves ratios between entries in the same row
independently of the secret blinding vector `v` (`main.tex:592, 1072`). -/
theorem ewmMatrix_row_ratio_eq {n : ℕ} {v : Fin n → ℝ} (M : Matrix (Fin n) (Fin n) ℝ)
    {i j₁ j₂ : Fin n} (hvi : v i ≠ 0) :
    ewmMatrix v M i j₁ / ewmMatrix v M i j₂ = M i j₁ / M i j₂ := by
  rw [ewmMatrix_apply, ewmMatrix_apply]
  exact mul_div_mul_right _ _ hvi

private lemma ncard_zero_entries_rotate90 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    { p : Fin n × Fin n | rotate90 M p.1 p.2 = 0 }.ncard =
      { p : Fin n × Fin n | M p.1 p.2 = 0 }.ncard := by
  let e : Fin n × Fin n ≃ Fin n × Fin n :=
    { toFun := fun p ↦ (Fin.rev p.2, p.1)
      invFun := fun q ↦ (q.2, Fin.rev q.1)
      left_inv := fun p ↦ by simp only [Fin.rev_rev]
      right_inv := fun q ↦ by simp only [Fin.rev_rev] }
  have himg : e '' { p : Fin n × Fin n | rotate90 M p.1 p.2 = 0 } =
      { p : Fin n × Fin n | M p.1 p.2 = 0 } := by
    ext q
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [rotate90_apply] at hp
      exact hp
    · intro hq
      refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
      simpa only [rotate90_apply, e, Equiv.coe_fn_symm_mk, Fin.rev_rev] using hq
  rw [← himg, Set.ncard_image_of_injective _ e.injective]

private lemma ncard_zero_entries_rotateQuarter {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    { p : Fin n × Fin n | rotateQuarter k M p.1 p.2 = 0 }.ncard =
      { p : Fin n × Fin n | M p.1 p.2 = 0 }.ncard := by
  induction k with
  | zero =>
    simp only [rotateQuarter_zero]
  | succ k ih =>
    rw [rotateQuarter_succ, ncard_zero_entries_rotate90, ih]

/-- **Zero-Entry Count Invariance (EWD)**: CED with EWD preserves the exact number of zero entries
of `M` (`main.tex:585, 1072`). -/
theorem card_zero_entries_cipherEWD {n : ℕ} {v : Fin n → ℝ} (hv : ∀ i, v i ≠ 0)
    (k : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    { p : Fin n × Fin n | cipherEWD v k M p.1 p.2 = 0 }.ncard =
      { p : Fin n × Fin n | M p.1 p.2 = 0 }.ncard := by
  have h1 := ncard_zero_entries_rotateQuarter k (ewdMatrix v M)
  have h2 :
      { p : Fin n × Fin n | ewdMatrix v M p.1 p.2 = 0 } =
        { p : Fin n × Fin n | M p.1 p.2 = 0 } := by
    ext p
    simp only [Set.mem_ofPred_eq, ewdMatrix_apply, div_eq_zero_iff, hv p.1, or_false]
  simpa only [cipherEWD, h2] using h1

/-- **Zero-Entry Count Invariance (EWM)**: CED with EWM preserves the exact number of zero entries
of `M` (`main.tex:592, 1072`). -/
theorem card_zero_entries_cipherEWM {n : ℕ} {v : Fin n → ℝ} (hv : ∀ i, v i ≠ 0)
    (k : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    { p : Fin n × Fin n | cipherEWM v k M p.1 p.2 = 0 }.ncard =
      { p : Fin n × Fin n | M p.1 p.2 = 0 }.ncard := by
  have h1 := ncard_zero_entries_rotateQuarter k (ewmMatrix v M)
  have h2 :
      { p : Fin n × Fin n | ewmMatrix v M p.1 p.2 = 0 } =
        { p : Fin n × Fin n | M p.1 p.2 = 0 } := by
    ext p
    simp only [Set.mem_ofPred_eq, ewmMatrix_apply, mul_eq_zero, hv p.1, or_false]
  simpa only [cipherEWM, h2] using h1

end PrivacyAnalysis

end Papers.arxiv_2605_22039
