module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacques Peyrière, "Fast tensor transforms
   and ring-valued orthogonal matrices: an application to cryptography", arXiv:2609.14782,
   https://arxiv.org/abs/2609.14782. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14782.Defs
public import Mathlib.Data.Nat.Log

import TauCeti.Data.ZMod.Two
import TauCeti.Data.ZMod.Units

/-!
# Symmetric Cryptosystem Security, Parameter Table, and CBC Mode

Formalization of Section 4 ("Some symmetric cryptosystems", lines 334–465) of Jacques Peyrière,
*Fast Tensor Transforms and Ring-Valued Orthogonal Matrices: An Application to Cryptography*
(`tensors_cryptosystem.tex`).

We establish the key-space cardinalities and bit-length bounds for `Matrix.TensorKey` and
`Matrix.IteratedTensorKey`, orthogonality and roundtrip encryption/decryption via the Fast Tensor
Product `Matrix.fastTensorSeq`, chosen-plaintext recovery of `R₁` and the first column of
`R₂ ⊗ ⋯ ⊗ R_n` from the first `q` ciphertext columns, full verification of all 55 cells of the
Section 4.1 parameter table (`2 ≤ q ≤ 12`, `2 ≤ n ≤ 6`) including the column-1 rounding and
column-4 multiplication-bound errata, CBC-mode inversion and FTP equivalence, and concrete
non-degenerate instantiations for Implementation Examples 1, 2, and 3.

## Main declarations

* `Matrix.card_tensorKey`, `Matrix.card_tensorKey_le_two_pow_keyBitLength`,
  `Matrix.card_tensorKey_lt_two_pow_keyBitLength`, `Matrix.nonempty_tensorKey`:
  key-space count `(2 * ν(q)) ^ n`, key bit-length bound `< 2 ^ (n * (8 * q - 7))`, and
  nonemptiness for `2 ≤ q`.
* `Matrix.TensorKey.factorMatrix_mem_orthogonalGroup`,
  `Matrix.TensorKey.cipherMatrix_mem_orthogonalGroup`,
  `Matrix.TensorKey.decryptBlock_encryptBlock`, `Matrix.TensorKey.encryptBlock_decryptBlock`,
  `Matrix.TensorKey.encryptBlock_eq_fastTensorSeq_reverse`,
  `Matrix.TensorKey.decryptBlock_eq_fastTensorSeq_reverse`:
  orthogonality, invertibility, and Fast Tensor Product evaluation of the first cryptosystem.
* `Matrix.card_iteratedTensorKey`, `Matrix.card_iteratedTensorKey_lt_two_pow_iteratedKeyBitLength`,
  `Matrix.nonempty_iteratedTensorKey`, `Matrix.IteratedTensorKey.innerMatrix_mem_orthogonalGroup`,
  `Matrix.IteratedTensorKey.factorMatrix_mem_orthogonalGroup`,
  `Matrix.IteratedTensorKey.cipherMatrix_mem_orthogonalGroup`,
  `Matrix.IteratedTensorKey.decryptBlock_encryptBlock`,
  `Matrix.IteratedTensorKey.encryptBlock_decryptBlock`,
  `Matrix.IteratedTensorKey.encryptBlock_eq_fastTensorSeq_reverse`:
  iterated completion key count `(4 * ν(q - 1) * ν(q)) ^ n`, key bit-length bound, orthogonality,
  invertibility, and FTP evaluation.
* `Matrix.tailColZero`, `Matrix.bilinear_recovery_of_first_columns`,
  `Matrix.first_columns_determine_up_to_unit_sq`,
  `Matrix.chosen_plaintext_first_columns_tensorKey`,
  `Matrix.byteOrthogonalMatrix_neg_eq_at_two`, `Matrix.tensorKey_two_first_columns_collision`:
  chosen-plaintext vulnerability analysis for the non-chained block cipher (general `λ^2 = 1`
  identifiability over any commutative ring, exact unique recovery for `TensorKey` when `3 ≤ q`,
  and sign-flip / key-collision sharpness at `q = 2`).
* `Matrix.IsParamTableCell`, `Matrix.paramTable_row_two` through `Matrix.paramTable_row_twelve`,
  `Matrix.paramTable_agree_col1`, `Matrix.paramTable_erratum_col1`,
  `Matrix.paramTable_four_two_col1_erratum`:
  exact evaluation of all 55 parameter-table cells (`2 ≤ q ≤ 12`, `2 ≤ n ≤ 6`) and resolution of
  the printed column-1 and column-4 discrepancies.
* `Matrix.cbcDecrypt_cbcEncrypt`, `Matrix.cbcSingleDecrypt_cbcSingleEncrypt`,
  `Matrix.TensorKey.cbcDecrypt_cbcEncrypt`, `Matrix.TensorKey.cbcSingleDecrypt_cbcSingleEncrypt`,
  `Matrix.TensorKey.cbcEncrypt_eq_fastTensorSeq`, `Matrix.TensorKey.cbcDecrypt_eq_fastTensorSeq`,
  `Matrix.IteratedTensorKey.cbcDecrypt_cbcEncrypt`,
  `Matrix.IteratedTensorKey.cbcSingleDecrypt_cbcSingleEncrypt`:
  CBC encryption/decryption correctness and FTP stage-sequence equivalence.
* `Matrix.example1Key`, `Matrix.example1_params`, `Matrix.example2Key`, `Matrix.example2_params`,
  `Matrix.example3Key`, `Matrix.example3_params`:
  non-degenerate concrete key instances and parameter/complexity proofs for Implementation
  Examples 1, 2, and 3.

## Source correspondence

* Section 4.1 (`lines 336–416`): `Matrix.card_tensorKey` through
  `Matrix.paramTable_four_two_col1_erratum`.
* Section 4.2 (`lines 418–465`): `Matrix.cbcDecrypt_cbcEncrypt` through `Matrix.example3_params`.

-/

@[expose] public section

namespace Papers.arxiv_2609_14782

open Matrix

/-! ### 1. First cryptosystem: key counts, orthogonality, and FTP evaluation -/

section FirstCryptosystemProperties

/-- Exact cardinality of `Matrix.TensorKey q n`: `(2 * admissibleByteCount q) ^ n` when `1 ≤ q`. -/
theorem card_tensorKey {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    Fintype.card (TensorKey q n) = (2 * admissibleByteCount q) ^ n := by
  have hnu : Fintype.card {b : Fin (q - 1) → ZMod 256 // IsAdmissibleByteVec b} =
      admissibleByteCount q := by
    rw [← Nat.sub_add_cancel hq, admissibleByteCount_succ, admissibleByteVecs_def,
      Nat.sub_add_cancel hq, Fintype.card_subtype]
  rw [Fintype.card_congr (tensorKeyEquiv q n), Fintype.card_fun, Fintype.card_prod,
    Fintype.card_bool, hnu, Fintype.card_fin]

private lemma admissibleByteCount_le_pow {q : ℕ} (hq : 1 ≤ q) :
    admissibleByteCount q ≤ 256 ^ (q - 1) := by
  rw [← Nat.sub_add_cancel hq, admissibleByteCount_succ, Nat.sub_add_cancel hq,
    admissibleByteVecs_def]
  calc
    (Finset.univ.filter (IsAdmissibleByteVec (m := q - 1))).card
      ≤ (Finset.univ : Finset (Fin (q - 1) → ZMod 256)).card := Finset.card_filter_le _ _
    _ = 256 ^ (q - 1) := by simp

private lemma admissibleByteCount_lt_pow {q : ℕ} (hq : 2 ≤ q) :
    admissibleByteCount q < 256 ^ (q - 1) := by
  have hq1 : 1 ≤ q := by omega
  have hm1 : 1 ≤ q - 1 := by omega
  rw [← Nat.sub_add_cancel hq1, admissibleByteCount_succ, Nat.sub_add_cancel hq1,
    admissibleByteVecs_def]
  have hnot : (0 : Fin (q - 1) → ZMod 256) ∉
      Finset.univ.filter (IsAdmissibleByteVec (m := q - 1)) := by
    simp [isAdmissibleByteVec_iff]
  have hss : Finset.univ.filter (IsAdmissibleByteVec (m := q - 1)) ⊂
      (Finset.univ : Finset (Fin (q - 1) → ZMod 256)) :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq ↦ by
      have hmem : (0 : Fin (q - 1) → ZMod 256) ∈
          Finset.univ.filter (IsAdmissibleByteVec (m := q - 1)) := by
        rw [heq]; exact Finset.mem_univ _
      exact hnot hmem⟩
  calc
    (Finset.univ.filter (IsAdmissibleByteVec (m := q - 1))).card
      < (Finset.univ : Finset (Fin (q - 1) → ZMod 256)).card := Finset.card_lt_card hss
    _ = 256 ^ (q - 1) := by simp

/-- Every key space `Matrix.TensorKey q n` (`1 ≤ q`) fits in `Matrix.keyBitLength q n` bits. -/
theorem card_tensorKey_le_two_pow_keyBitLength {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    Fintype.card (TensorKey q n) ≤ 2 ^ keyBitLength q n := by
  rw [card_tensorKey hq n, keyBitLength_eq_mul_one_add hq n, mul_comm n (1 + 8 * (q - 1)),
    pow_mul]
  refine Nat.pow_le_pow_left ?_ n
  calc
    2 * admissibleByteCount q ≤ 2 * 256 ^ (q - 1) := Nat.mul_le_mul_left 2
        (admissibleByteCount_le_pow hq)
    _ = 2 ^ (1 + 8 * (q - 1)) := by
        rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul, pow_add, pow_one]

/-- For `2 ≤ q` and `1 ≤ n`, `Fintype.card (TensorKey q n)` is strictly smaller than
`2 ^ keyBitLength q n`. -/
theorem card_tensorKey_lt_two_pow_keyBitLength {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) :
    Fintype.card (TensorKey q n) < 2 ^ keyBitLength q n := by
  have hq1 : 1 ≤ q := by omega
  rw [card_tensorKey hq1 n, keyBitLength_eq_mul_one_add hq1 n, mul_comm n (1 + 8 * (q - 1)),
    pow_mul]
  refine Nat.pow_lt_pow_left ?_ (Nat.ne_of_gt hn)
  calc
    2 * admissibleByteCount q < 2 * 256 ^ (q - 1) := by
        exact Nat.mul_lt_mul_of_pos_left (admissibleByteCount_lt_pow hq) (by decide)
    _ = 2 ^ (1 + 8 * (q - 1)) := by
        rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul, pow_add, pow_one]

private lemma reindex_mem_orthogonalGroup {m k : ℕ} (e : Fin m ≃ Fin k)
    {A : Matrix (Fin m) (Fin m) (ZMod 256)}
    (hA : A ∈ orthogonalGroup (Fin m) (ZMod 256)) :
    A.reindex e e ∈ orthogonalGroup (Fin k) (ZMod 256) := by
  rw [mem_orthogonalGroup_iff, reindex_apply, Matrix.transpose_submatrix,
    submatrix_mul_equiv A Aᵀ e.symm e.symm e.symm]
  have h1 : A * Aᵀ = 1 := (mem_orthogonalGroup_iff (Fin m) (ZMod 256)).mp hA
  rw [h1]
  ext i j
  simp [Matrix.one_apply, e.symm.injective.eq_iff]

private lemma isAdmissibleByteVec_basis0 {m : ℕ} (hm : 0 < m) :
    IsAdmissibleByteVec (fun i : Fin m ↦ if i.1 = 0 then (1 : ZMod 256) else 0) := by
  rw [isAdmissibleByteVec_iff]
  have hsum :
      ∑ i : Fin m, (if i.1 = 0 then (1 : ZMod 256) else 0).val ^ 2 = 1 := by
    rw [Finset.sum_eq_single ⟨0, hm⟩]
    · simp only [↓reduceIte]; decide
    · intro j _ hj
      have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
      simp [hj0]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum]

/-- Every key space `Matrix.TensorKey q n` is nonempty when `2 ≤ q`. -/
theorem nonempty_tensorKey {q : ℕ} (hq : 2 ≤ q) (n : ℕ) : Nonempty (TensorKey q n) :=
  ⟨{ signs := fun _ ↦ true
     bytes := fun _ i ↦ if i.1 = 0 then 1 else 0
     admissible := fun _ ↦ isAdmissibleByteVec_basis0 (by omega) }⟩

/-- Every factor matrix `k.factorMatrix hq j` is orthogonal over `ZMod 256`. -/
theorem TensorKey.factorMatrix_mem_orthogonalGroup {q n : ℕ} (k : TensorKey q n) (hq : 1 ≤ q)
    (j : Fin n) :
    k.factorMatrix hq j ∈ orthogonalGroup (Fin q) (ZMod 256) := by
  rw [factorMatrix_def]
  refine reindex_mem_orthogonalGroup (finCongr (Nat.sub_add_cancel hq)) ?_
  refine byteOrthogonalMatrix_mem_orthogonalGroup (k.admissible j) ?_
  cases k.signs j <;> norm_num

/-- The full tensor-product cipher matrix `k.cipherMatrix hq` is orthogonal over `ZMod 256`. -/
theorem TensorKey.cipherMatrix_mem_orthogonalGroup {q n : ℕ} (k : TensorKey q n) (hq : 1 ≤ q) :
    k.cipherMatrix hq ∈ orthogonalGroup (Fin n → Fin q) (ZMod 256) := by
  rw [cipherMatrix_def]
  exact tensorProductMatrix_mem_orthogonalGroup (k.factorMatrix_mem_orthogonalGroup hq)

/-- Decryption inverts encryption on every plaintext block for `Matrix.TensorKey`. -/
theorem TensorKey.decryptBlock_encryptBlock {q n : ℕ} (k : TensorKey q n) (hq : 1 ≤ q)
    (x : (Fin n → Fin q) → ZMod 256) :
    k.decryptBlock hq (k.encryptBlock hq x) = x := by
  rw [decryptBlock_def, encryptBlock_def, cipherMatrix_def]
  exact tensorProductMatrix_transpose_mulVec_mulVec (k.factorMatrix_mem_orthogonalGroup hq) x

/-- Encryption inverts decryption on every ciphertext block for `Matrix.TensorKey`. -/
theorem TensorKey.encryptBlock_decryptBlock {q n : ℕ} (k : TensorKey q n) (hq : 1 ≤ q)
    (y : (Fin n → Fin q) → ZMod 256) :
    k.encryptBlock hq (k.decryptBlock hq y) = y := by
  rw [encryptBlock_def, decryptBlock_def, cipherMatrix_def]
  exact tensorProductMatrix_mulVec_transpose_mulVec (k.factorMatrix_mem_orthogonalGroup hq) y

/-- Block encryption for `Matrix.TensorKey` agrees with the Fast Tensor Product algorithm up to
word reversal `Fin.rev`. -/
theorem TensorKey.encryptBlock_eq_fastTensorSeq_reverse {q n : ℕ} (k : TensorKey q n)
    (hq : 1 ≤ q) (x : (Fin n → Fin q) → ZMod 256) (w : Fin n → Fin q) :
    k.encryptBlock hq x w = fastTensorSeq (k.factorMatrix hq) x n (w ∘ Fin.rev) := by
  rw [encryptBlock_def, cipherMatrix_def, fastTensorSeq_reverse]

/-- Block decryption for `Matrix.TensorKey` agrees with the Fast Tensor Product algorithm applied
to the transposed factor matrices up to word reversal `Fin.rev`. -/
theorem TensorKey.decryptBlock_eq_fastTensorSeq_reverse {q n : ℕ} (k : TensorKey q n)
    (hq : 1 ≤ q) (y : (Fin n → Fin q) → ZMod 256) (w : Fin n → Fin q) :
    k.decryptBlock hq y w =
      fastTensorSeq (fun j ↦ (k.factorMatrix hq j)ᵀ) y n (w ∘ Fin.rev) := by
  rw [decryptBlock_def, cipherMatrix_def, transpose_tensorProductMatrix, fastTensorSeq_reverse]

end FirstCryptosystemProperties

/-! ### 2. Iterated cryptosystem: key counts, orthogonality, and FTP evaluation -/

section IteratedCryptosystemProperties

/-- Exact cardinality of `Matrix.IteratedTensorKey q n`:
`(4 * admissibleByteCount (q - 1) * admissibleByteCount q) ^ n` when `2 ≤ q`. -/
theorem card_iteratedTensorKey {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    Fintype.card (IteratedTensorKey q n) =
      (4 * admissibleByteCount (q - 1) * admissibleByteCount q) ^ n := by
  have hq1 : 1 ≤ q := by omega
  have hqm1 : 1 ≤ q - 1 := by omega
  have hnuOut : Fintype.card {b : Fin (q - 1) → ZMod 256 // IsAdmissibleByteVec b} =
      admissibleByteCount q := by
    rw [← Nat.sub_add_cancel hq1, admissibleByteCount_succ, admissibleByteVecs_def,
      Nat.sub_add_cancel hq1, Fintype.card_subtype]
  have hnuIn : Fintype.card {b : Fin (q - 2) → ZMod 256 // IsAdmissibleByteVec b} =
      admissibleByteCount (q - 1) := by
    rw [show q - 2 = (q - 1) - 1 by omega, ← Nat.sub_add_cancel hqm1,
      admissibleByteCount_succ, admissibleByteVecs_def, Nat.sub_add_cancel hqm1,
      Fintype.card_subtype]
  rw [Fintype.card_congr (iteratedTensorKeyEquiv q n), Fintype.card_fun, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, hnuOut, hnuIn, Fintype.card_fin]
  congr 1
  ring

/-- Every iterated key space `Matrix.IteratedTensorKey q n` (`3 ≤ q`, `1 ≤ n`) strictly fits in
`Matrix.iteratedKeyBitLength q n` bits. -/
theorem card_iteratedTensorKey_lt_two_pow_iteratedKeyBitLength {q n : ℕ} (hq : 3 ≤ q)
    (hn : 1 ≤ n) :
    Fintype.card (IteratedTensorKey q n) < 2 ^ iteratedKeyBitLength q n := by
  have hq2 : 2 ≤ q := by omega
  have hqm1 : 2 ≤ q - 1 := by omega
  have hexp : iteratedKeyBitLength q n =
      ((1 + 8 * (q - 2)) + (1 + 8 * (q - 1))) * n := by
    rw [iteratedKeyBitLength_def]
    have h8q : 8 * q - 7 = 1 + 8 * (q - 1) := by omega
    have h8qm : 8 * (q - 1) - 7 = 1 + 8 * (q - 2) := by omega
    rw [h8q, h8qm]
    ring
  rw [card_iteratedTensorKey hq2 n, hexp, pow_mul]
  refine Nat.pow_lt_pow_left ?_ (Nat.ne_of_gt hn)
  have h256 : (256 : ℕ) = 2 ^ 8 := by norm_num
  have hA : 2 * admissibleByteCount (q - 1) < 2 ^ (1 + 8 * (q - 2)) := by
    have hlt := admissibleByteCount_lt_pow hqm1
    rw [show (q - 1) - 1 = q - 2 by omega] at hlt
    calc
      2 * admissibleByteCount (q - 1) < 2 * 256 ^ (q - 2) :=
          Nat.mul_lt_mul_of_pos_left hlt (by decide)
      _ = 2 ^ (1 + 8 * (q - 2)) := by rw [h256, ← pow_mul, pow_add, pow_one]
  have hB : 2 * admissibleByteCount q < 2 ^ (1 + 8 * (q - 1)) := by
    calc
      2 * admissibleByteCount q < 2 * 256 ^ (q - 1) :=
          Nat.mul_lt_mul_of_pos_left (admissibleByteCount_lt_pow hq2) (by decide)
      _ = 2 ^ (1 + 8 * (q - 1)) := by rw [h256, ← pow_mul, pow_add, pow_one]
  calc
    4 * admissibleByteCount (q - 1) * admissibleByteCount q
      = (2 * admissibleByteCount (q - 1)) * (2 * admissibleByteCount q) := by ring
    _ < 2 ^ (1 + 8 * (q - 2)) * 2 ^ (1 + 8 * (q - 1)) :=
        Nat.mul_lt_mul'' hA hB
    _ = 2 ^ ((1 + 8 * (q - 2)) + (1 + 8 * (q - 1))) := (pow_add _ _ _).symm

/-- Every iterated key space `Matrix.IteratedTensorKey q n` is nonempty when `3 ≤ q`. -/
theorem nonempty_iteratedTensorKey {q : ℕ} (hq : 3 ≤ q) (n : ℕ) :
    Nonempty (IteratedTensorKey q n) :=
  ⟨{ outerSigns := fun _ ↦ true
     outerBytes := fun _ i ↦ if i.1 = 0 then 1 else 0
     outerAdmissible := fun _ ↦ isAdmissibleByteVec_basis0 (by omega)
     innerSigns := fun _ ↦ true
     innerBytes := fun _ i ↦ if i.1 = 0 then 1 else 0
     innerAdmissible := fun _ ↦ isAdmissibleByteVec_basis0 (by omega) }⟩

/-- Every inner `(q - 1) × (q - 1)` matrix `k.innerMatrix hq j` is orthogonal over `ZMod 256`. -/
theorem IteratedTensorKey.innerMatrix_mem_orthogonalGroup {q n : ℕ} (k : IteratedTensorKey q n)
    (hq : 2 ≤ q) (j : Fin n) :
    k.innerMatrix hq j ∈ orthogonalGroup (Fin (q - 1)) (ZMod 256) := by
  rw [innerMatrix_def]
  refine reindex_mem_orthogonalGroup (finCongr (show q - 2 + 1 = q - 1 by omega)) ?_
  refine byteOrthogonalMatrix_mem_orthogonalGroup (k.innerAdmissible j) ?_
  cases k.innerSigns j <;> norm_num

/-- Every `q × q` iterated factor matrix `k.factorMatrix hq j` is orthogonal over `ZMod 256`. -/
theorem IteratedTensorKey.factorMatrix_mem_orthogonalGroup {q n : ℕ} (k : IteratedTensorKey q n)
    (hq : 2 ≤ q) (j : Fin n) :
    k.factorMatrix hq j ∈ orthogonalGroup (Fin q) (ZMod 256) := by
  rw [factorMatrix_def]
  refine reindex_mem_orthogonalGroup (finCongr (show q - 1 + 1 = q by omega)) ?_
  refine iteratedByteOrthogonalMatrix_mem_orthogonalGroup (k.innerMatrix_mem_orthogonalGroup hq j)
    (k.outerAdmissible j) ?_
  cases k.outerSigns j <;> norm_num

/-- The full tensor-product cipher matrix `k.cipherMatrix hq` of an iterated key is orthogonal. -/
theorem IteratedTensorKey.cipherMatrix_mem_orthogonalGroup {q n : ℕ} (k : IteratedTensorKey q n)
    (hq : 2 ≤ q) :
    k.cipherMatrix hq ∈ orthogonalGroup (Fin n → Fin q) (ZMod 256) := by
  rw [cipherMatrix_def]
  exact tensorProductMatrix_mem_orthogonalGroup (k.factorMatrix_mem_orthogonalGroup hq)

/-- Decryption inverts encryption for `Matrix.IteratedTensorKey`. -/
theorem IteratedTensorKey.decryptBlock_encryptBlock {q n : ℕ} (k : IteratedTensorKey q n)
    (hq : 2 ≤ q) (x : (Fin n → Fin q) → ZMod 256) :
    k.decryptBlock hq (k.encryptBlock hq x) = x := by
  rw [decryptBlock_def, encryptBlock_def, cipherMatrix_def]
  exact tensorProductMatrix_transpose_mulVec_mulVec (k.factorMatrix_mem_orthogonalGroup hq) x

/-- Encryption inverts decryption for `Matrix.IteratedTensorKey`. -/
theorem IteratedTensorKey.encryptBlock_decryptBlock {q n : ℕ} (k : IteratedTensorKey q n)
    (hq : 2 ≤ q) (y : (Fin n → Fin q) → ZMod 256) :
    k.encryptBlock hq (k.decryptBlock hq y) = y := by
  rw [encryptBlock_def, decryptBlock_def, cipherMatrix_def]
  exact tensorProductMatrix_mulVec_transpose_mulVec (k.factorMatrix_mem_orthogonalGroup hq) y

/-- Block encryption for `Matrix.IteratedTensorKey` agrees with `Matrix.fastTensorSeq` up to word
reversal `Fin.rev`. -/
theorem IteratedTensorKey.encryptBlock_eq_fastTensorSeq_reverse {q n : ℕ}
    (k : IteratedTensorKey q n) (hq : 2 ≤ q) (x : (Fin n → Fin q) → ZMod 256)
    (w : Fin n → Fin q) :
    k.encryptBlock hq x w = fastTensorSeq (k.factorMatrix hq) x n (w ∘ Fin.rev) := by
  rw [encryptBlock_def, cipherMatrix_def, fastTensorSeq_reverse]

/-- Block decryption for `Matrix.IteratedTensorKey` agrees with `Matrix.fastTensorSeq` on the
transposed factors up to word reversal `Fin.rev`. -/
theorem IteratedTensorKey.decryptBlock_eq_fastTensorSeq_reverse {q n : ℕ}
    (k : IteratedTensorKey q n) (hq : 2 ≤ q) (y : (Fin n → Fin q) → ZMod 256)
    (w : Fin n → Fin q) :
    k.decryptBlock hq y w =
      fastTensorSeq (fun j ↦ (k.factorMatrix hq j)ᵀ) y n (w ∘ Fin.rev) := by
  rw [decryptBlock_def, cipherMatrix_def, transpose_tensorProductMatrix, fastTensorSeq_reverse]

end IteratedCryptosystemProperties

/-! ### 3. Chosen-plaintext vulnerability of non-chained block encryption -/

section ChosenPlaintextAttack

/-- First column `(R₂ ⊗ ⋯ ⊗ R_{n+1}) u ⟨0, hq⟩ = ∏ k : Fin n, R k.succ (u k) ⟨0, hq⟩` of the
tail tensor product matrix over a commutative ring (`1 ≤ q`). -/
def tailColZero {n q : ℕ} {C : Type*} [CommRing C] (hq : 1 ≤ q)
    (R : Fin (n + 1) → Matrix (Fin q) (Fin q) C) (u : Fin n → Fin q) : C :=
  ∏ k : Fin n, R k.succ (u k) ⟨0, hq⟩

/-- Definitional expansion of `Matrix.tailColZero`. -/
theorem tailColZero_def {n q : ℕ} {C : Type*} [CommRing C] (hq : 1 ≤ q)
    (R : Fin (n + 1) → Matrix (Fin q) (Fin q) C) (u : Fin n → Fin q) :
    tailColZero hq R u = ∏ k : Fin n, R k.succ (u k) ⟨0, hq⟩ := rfl

/-- `Matrix.tailColZero` is literally column `fun _ ↦ ⟨0, hq⟩` of
`tensorProductMatrix (Fin.tail R)`. -/
theorem tailColZero_eq_tensorProductMatrix {n q : ℕ} {C : Type*} [CommRing C] (hq : 1 ≤ q)
    (R : Fin (n + 1) → Matrix (Fin q) (Fin q) C) (u : Fin n → Fin q) :
    tailColZero hq R u = tensorProductMatrix (Fin.tail R) u (fun _ ↦ ⟨0, hq⟩) := by
  rw [tailColZero_def, tensorProductMatrix_apply]
  rfl

/-- Entries of the first `q` columns `Fin.cons j (fun _ ↦ ⟨0, hq⟩)` (`j : Fin q`) of
`R₁ ⊗ ⋯ ⊗ R_{n+1}` factor as `R 0 i j * tailColZero hq R u`. -/
theorem tensorProductMatrix_cons_zero {n q : ℕ} {C : Type*} [CommRing C] (hq : 1 ≤ q)
    (R : Fin (n + 1) → Matrix (Fin q) (Fin q) C) (i j : Fin q) (u : Fin n → Fin q) :
    tensorProductMatrix R (Fin.cons i u) (Fin.cons j (fun _ ↦ ⟨0, hq⟩)) =
      R 0 i j * tailColZero hq R u := by
  rw [tensorProductMatrix_apply, Fin.prod_univ_succ, tailColZero_def]
  simp

/-- When every factor `R k` is orthogonal (`1 ≤ q`), `tailColZero hq R` is a unit vector:
`tailColZero hq R ⬝ᵥ tailColZero hq R = 1`. -/
theorem tailColZero_dotProduct_self {n q : ℕ} {C : Type*} [CommRing C] (hq : 1 ≤ q)
    {R : Fin (n + 1) → Matrix (Fin q) (Fin q) C}
    (hR : ∀ k : Fin (n + 1), R k ∈ orthogonalGroup (Fin q) C) :
    tailColZero hq R ⬝ᵥ tailColZero hq R = 1 := by
  let c0 : Fin n → Fin q := fun _ ↦ ⟨0, hq⟩
  have htail : tensorProductMatrix (Fin.tail R) ∈ orthogonalGroup (Fin n → Fin q) C :=
    tensorProductMatrix_mem_orthogonalGroup fun k ↦ hR k.succ
  have hmul :
      ((tensorProductMatrix (Fin.tail R))ᵀ * tensorProductMatrix (Fin.tail R)) c0 c0 = 1 := by
    rw [(mem_orthogonalGroup_iff' (Fin n → Fin q) C).mp htail]
    simp
  calc
    tailColZero hq R ⬝ᵥ tailColZero hq R
      = ∑ u : Fin n → Fin q,
          tensorProductMatrix (Fin.tail R) u c0 * tensorProductMatrix (Fin.tail R) u c0 := by
          simp only [dotProduct, tailColZero_eq_tensorProductMatrix, c0]
    _ = ((tensorProductMatrix (Fin.tail R))ᵀ * tensorProductMatrix (Fin.tail R)) c0 c0 := by
          simp [Matrix.mul_apply]
    _ = 1 := hmul

/-- Explicit chosen-plaintext bilinear recovery from the first `q` columns
`Fin.cons j (fun _ ↦ ⟨0, hq⟩)` of `T = tensorProductMatrix R` over any commutative ring `C`:
pairwise entry products of `R 0` and of `tailColZero hq R` are directly extracted from those
`q` columns. -/
theorem bilinear_recovery_of_first_columns {n q : ℕ} {C : Type*} [CommRing C] (hq : 1 ≤ q)
    {R : Fin (n + 1) → Matrix (Fin q) (Fin q) C}
    (hR : ∀ k : Fin (n + 1), R k ∈ orthogonalGroup (Fin q) C) :
    (∀ i i' j j' : Fin q,
      ∑ u : Fin n → Fin q,
        tensorProductMatrix R (Fin.cons i u) (Fin.cons j (fun _ ↦ ⟨0, hq⟩)) *
          tensorProductMatrix R (Fin.cons i' u) (Fin.cons j' (fun _ ↦ ⟨0, hq⟩)) =
            R 0 i j * R 0 i' j') ∧
      (∀ (j : Fin q) (u u' : Fin n → Fin q),
        ∑ i : Fin q,
          tensorProductMatrix R (Fin.cons i u) (Fin.cons j (fun _ ↦ ⟨0, hq⟩)) *
            tensorProductMatrix R (Fin.cons i u') (Fin.cons j (fun _ ↦ ⟨0, hq⟩)) =
              tailColZero hq R u * tailColZero hq R u') := by
  constructor
  · intro i i' j j'
    have hdot := tailColZero_dotProduct_self hq hR
    calc
      ∑ u : Fin n → Fin q,
          tensorProductMatrix R (Fin.cons i u) (Fin.cons j (fun _ ↦ ⟨0, hq⟩)) *
            tensorProductMatrix R (Fin.cons i' u) (Fin.cons j' (fun _ ↦ ⟨0, hq⟩))
        = (R 0 i j * R 0 i' j') * (tailColZero hq R ⬝ᵥ tailColZero hq R) := by
            rw [dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [tensorProductMatrix_cons_zero, tensorProductMatrix_cons_zero]
            ring
      _ = R 0 i j * R 0 i' j' := by rw [hdot, mul_one]
  · intro j u u'
    have hmul0 : ((R 0)ᵀ * R 0) j j = 1 := by
      rw [(mem_orthogonalGroup_iff' (Fin q) C).mp (hR 0)]; simp
    have hcol : ∑ i : Fin q, R 0 i j * R 0 i j = 1 := by
      simpa [Matrix.mul_apply] using hmul0
    calc
      ∑ i : Fin q,
          tensorProductMatrix R (Fin.cons i u) (Fin.cons j (fun _ ↦ ⟨0, hq⟩)) *
            tensorProductMatrix R (Fin.cons i u') (Fin.cons j (fun _ ↦ ⟨0, hq⟩))
        = (∑ i : Fin q, R 0 i j * R 0 i j) * (tailColZero hq R u * tailColZero hq R u') := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [tensorProductMatrix_cons_zero, tensorProductMatrix_cons_zero]
            ring
      _ = tailColZero hq R u * tailColZero hq R u' := by rw [hcol, one_mul]

/-- Over any commutative ring `C` (`1 ≤ q`), knowing the first `q` columns
`Fin.cons j (fun _ ↦ ⟨0, hq⟩)` of `R₁ ⊗ ⋯ ⊗ R_{n+1}` uniquely identifies `R₁ = R 0` and
`tailColZero hq R = col₀(R₂ ⊗ ⋯ ⊗ R_{n+1})` up to a simultaneous scalar root of unity `lam` with
`lam ^ 2 = 1`. -/
theorem first_columns_determine_up_to_unit_sq {n q : ℕ} {C : Type*} [CommRing C] (hq : 1 ≤ q)
    {R R' : Fin (n + 1) → Matrix (Fin q) (Fin q) C}
    (hR : ∀ k : Fin (n + 1), R k ∈ orthogonalGroup (Fin q) C)
    (hR' : ∀ k : Fin (n + 1), R' k ∈ orthogonalGroup (Fin q) C)
    (hcols : ∀ (j i : Fin q) (u : Fin n → Fin q),
      tensorProductMatrix R (Fin.cons i u) (Fin.cons j (fun _ ↦ ⟨0, hq⟩)) =
        tensorProductMatrix R' (Fin.cons i u) (Fin.cons j (fun _ ↦ ⟨0, hq⟩))) :
    ∃ lam : C, lam ^ 2 = 1 ∧ R' 0 = lam • R 0 ∧ tailColZero hq R' = lam • tailColZero hq R := by
  let c0 : Fin n → Fin q := fun _ ↦ ⟨0, hq⟩
  let lam : C := tailColZero hq R ⬝ᵥ tailColZero hq R'
  have hdotR' : tailColZero hq R' ⬝ᵥ tailColZero hq R' = 1 :=
    tailColZero_dotProduct_self hq hR'
  have hR0 : R' 0 = lam • R 0 := by
    ext i j
    have hsum : ∑ u : Fin n → Fin q,
        tensorProductMatrix R' (Fin.cons i u) (Fin.cons j c0) * tailColZero hq R' u =
          ∑ u : Fin n → Fin q,
            tensorProductMatrix R (Fin.cons i u) (Fin.cons j c0) * tailColZero hq R' u :=
      Finset.sum_congr rfl fun u _ ↦ by rw [hcols j i u]
    have hL : ∑ u : Fin n → Fin q,
        tensorProductMatrix R' (Fin.cons i u) (Fin.cons j c0) * tailColZero hq R' u =
          R' 0 i j := by
      calc
        ∑ u : Fin n → Fin q,
            tensorProductMatrix R' (Fin.cons i u) (Fin.cons j c0) * tailColZero hq R' u
          = R' 0 i j * (tailColZero hq R' ⬝ᵥ tailColZero hq R') := by
              rw [dotProduct, Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              rw [tensorProductMatrix_cons_zero]
              ring
        _ = R' 0 i j := by rw [hdotR', mul_one]
    have hRhs : ∑ u : Fin n → Fin q,
        tensorProductMatrix R (Fin.cons i u) (Fin.cons j c0) * tailColZero hq R' u =
          lam * R 0 i j := by
      calc
        ∑ u : Fin n → Fin q,
            tensorProductMatrix R (Fin.cons i u) (Fin.cons j c0) * tailColZero hq R' u
          = R 0 i j * (tailColZero hq R ⬝ᵥ tailColZero hq R') := by
              rw [dotProduct, Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              rw [tensorProductMatrix_cons_zero]
              ring
        _ = lam * R 0 i j := by dsimp [lam]; ring
    rw [hL, hRhs] at hsum
    exact hsum
  let z0 : Fin q := ⟨0, hq⟩
  have hcol0 : ∑ i : Fin q, R 0 i z0 * R 0 i z0 = 1 := by
    have hmul : ((R 0)ᵀ * R 0) z0 z0 = 1 := by
      rw [(mem_orthogonalGroup_iff' (Fin q) C).mp (hR 0)]; simp
    simpa [Matrix.mul_apply] using hmul
  have hcol0' : ∑ i : Fin q, R' 0 i z0 * R' 0 i z0 = 1 := by
    have hmul : ((R' 0)ᵀ * R' 0) z0 z0 = 1 := by
      rw [(mem_orthogonalGroup_iff' (Fin q) C).mp (hR' 0)]; simp
    simpa [Matrix.mul_apply] using hmul
  have hlam2 : lam ^ 2 = 1 := by
    have h1 : ∑ i : Fin q, R' 0 i z0 * R' 0 i z0 =
        lam ^ 2 * ∑ i : Fin q, R 0 i z0 * R 0 i z0 := by
      rw [hR0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (lam * R 0 i z0) * (lam * R 0 i z0) = lam ^ 2 * (R 0 i z0 * R 0 i z0)
      ring
    rw [hcol0', hcol0, mul_one] at h1
    exact h1.symm
  have htail : tailColZero hq R' = lam • tailColZero hq R := by
    ext u
    have hsum : ∑ i : Fin q,
        R 0 i z0 * tensorProductMatrix R (Fin.cons i u) (Fin.cons z0 c0) =
          ∑ i : Fin q, R 0 i z0 * tensorProductMatrix R' (Fin.cons i u) (Fin.cons z0 c0) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hcols z0 i u]
    have hL : ∑ i : Fin q,
        R 0 i z0 * tensorProductMatrix R (Fin.cons i u) (Fin.cons z0 c0) =
          tailColZero hq R u := by
      calc
        ∑ i : Fin q, R 0 i z0 * tensorProductMatrix R (Fin.cons i u) (Fin.cons z0 c0)
          = (∑ i : Fin q, R 0 i z0 * R 0 i z0) * tailColZero hq R u := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [tensorProductMatrix_cons_zero]
              ring
        _ = tailColZero hq R u := by rw [hcol0, one_mul]
    have hRhs : ∑ i : Fin q,
        R 0 i z0 * tensorProductMatrix R' (Fin.cons i u) (Fin.cons z0 c0) =
          lam * tailColZero hq R' u := by
      calc
        ∑ i : Fin q, R 0 i z0 * tensorProductMatrix R' (Fin.cons i u) (Fin.cons z0 c0)
          = (lam * ∑ i : Fin q, R 0 i z0 * R 0 i z0) * tailColZero hq R' u := by
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [tensorProductMatrix_cons_zero, hR0]
              change R 0 i z0 * ((lam * R 0 i z0) * tailColZero hq R' u) =
                lam * (R 0 i z0 * R 0 i z0) * tailColZero hq R' u
              ring
        _ = lam * tailColZero hq R' u := by rw [hcol0, mul_one]
    rw [hL, hRhs] at hsum
    calc
      tailColZero hq R' u = (lam * lam) * tailColZero hq R' u := by
          rw [← sq, hlam2, one_mul]
      _ = lam * (lam * tailColZero hq R' u) := mul_assoc _ _ _
      _ = lam * tailColZero hq R u := by rw [← hsum]
  exact ⟨lam, hlam2, hR0, htail⟩

private lemma byteOrthogonalMatrix_eq_smul_implies_one {m : ℕ} (hm : 2 ≤ m)
    {b b' : Fin m → ZMod 256} (hb : IsAdmissibleByteVec b)
    {ε ε' lam : ZMod 256} (hlam : lam ^ 2 = 1)
    (heq : byteOrthogonalMatrix b' ε' = lam • byteOrthogonalMatrix b ε) :
    lam = 1 := by
  let L : Fin m → ZMod 256 := byteStereoVec b
  let L' : Fin m → ZMod 256 := byteStereoVec b'
  let r : ZMod 256 := Ring.inverse (1 + ε * byteStereoA0 b)
  let r' : ZMod 256 := Ring.inverse (1 + ε' * byteStereoA0 b')
  have hL' : ∀ j : Fin m, L' j = lam * L j := fun j ↦ by
    have h0 := congrFun (congrFun heq 0) j.succ
    simpa [L, L', byteOrthogonalMatrix_zero_succ] using h0
  have hblock : ∀ i j : Fin m,
      ((1 : Matrix (Fin m) (Fin m) (ZMod 256)) i j - r' * (L' i * L' j)) =
        lam * ((1 : Matrix (Fin m) (Fin m) (ZMod 256)) i j - r * (L i * L j)) := fun i j ↦ by
    have hij := congrFun (congrFun heq i.succ) j.succ
    simpa [L, L', r, r', byteOrthogonalMatrix_succ_succ] using hij
  let c : ZMod 256 := lam * r - r'
  have hdiag : ∀ i : Fin m, lam - 1 = c * L i * L i := fun i ↦ by
    have hi := hblock i i
    simp only [Matrix.one_apply_eq] at hi
    rw [hL' i, show (lam * L i) * (lam * L i) = lam ^ 2 * (L i * L i) by ring, hlam, one_mul]
      at hi
    dsimp [c]
    linear_combination -hi
  have hoff : ∀ {i j : Fin m}, i ≠ j → 0 = c * L i * L j := fun {i j} hne ↦ by
    have hij := hblock i j
    simp only [Matrix.one_apply_ne hne] at hij
    rw [hL' i, hL' j, show (lam * L i) * (lam * L j) = lam ^ 2 * (L i * L j) by ring, hlam,
      one_mul] at hij
    dsimp [c]
    linear_combination -hij
  have hsq_zero : (lam - 1) ^ 2 = 0 := by
    let i₀ : Fin m := ⟨0, by omega⟩
    let i₁ : Fin m := ⟨1, by omega⟩
    have hne : i₀ ≠ i₁ := fun h ↦ by cases congrArg Fin.val h
    have hoff0 : c * L i₀ * L i₁ = 0 := (hoff hne).symm
    calc
      (lam - 1) ^ 2 = (c * L i₀ * L i₀) * (c * L i₁ * L i₁) := by
          rw [sq, ← hdiag i₀, ← hdiag i₁]
      _ = (c * L i₀ * L i₁) ^ 2 := by ring
      _ = 0 := by rw [hoff0, zero_pow (by decide)]
  rcases (sq_eq_one_zmod256_iff lam).mp hlam with rfl | rfl | rfl | rfl
  · rfl
  · exact absurd hsq_zero (by decide)
  · have h128_mul : ∀ j : Fin m, (128 : ZMod 256) * (L j * L j) = 0 := fun j ↦ by
      let i : Fin m := if j.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hij : i ≠ j := by
        intro h
        have hv := congrArg Fin.val h
        by_cases hj : j.1 = 0
        · simp [i, hj] at hv
        · simp [i, hj] at hv; exact hj hv.symm
      have hsub : (129 : ZMod 256) - 1 = 128 := rfl
      calc
        (128 : ZMod 256) * (L j * L j) = (c * L i * L i) * (L j * L j) := by
            rw [← hsub, hdiag i]
        _ = (c * L i * L j) * (L i * L j) := by ring
        _ = 0 := by rw [(hoff hij).symm, zero_mul]
    have h128_dot : (128 : ZMod 256) * (L ⬝ᵥ L) = 0 := by
      rw [dotProduct, Finset.mul_sum]
      exact Finset.sum_eq_zero fun j _ ↦ h128_mul j
    obtain ⟨a, ha⟩ := two_mul_exists_byteStereoA0 hb
    have hdot_eq : L ⬝ᵥ L = 1 - (2 * a) ^ 2 := by
      dsimp [L]
      rw [← ha]
      exact eq_sub_of_add_eq' (byteStereoA0_sq_add_dotProduct_byteStereoVec hb)
    have hdot_unit : IsUnit (L ⬝ᵥ L) := by
      rw [hdot_eq, show 1 - (2 * a) ^ 2 = 2 * (-2 * a ^ 2) + 1 by ring]
      exact mod_cast ZMod.isUnit_two_mul_add (n := 8) (c := -2 * a ^ 2) isUnit_one
    obtain ⟨u, hu⟩ := hdot_unit
    have h128 : (128 : ZMod 256) = 0 := by
      calc
        (128 : ZMod 256) = ((128 : ZMod 256) * (u : ZMod 256)) *
            ((u⁻¹ : (ZMod 256)ˣ) : ZMod 256) := by
            rw [mul_assoc, Units.mul_inv, mul_one]
        _ = 0 := by rw [hu, h128_dot, zero_mul]
    exact absurd h128 (by decide)
  · exact absurd hsq_zero (by decide)

/-- Chosen-plaintext evaluation on the standard basis vector `Pi.single w 1` extracts column `w`
of `k.cipherMatrix hq`. -/
theorem TensorKey.encryptBlock_piSingle_one {q n : ℕ} (k : TensorKey q n) (hq : 1 ≤ q)
    (w v : Fin n → Fin q) :
    k.encryptBlock hq (Pi.single w 1) v = k.cipherMatrix hq v w := by
  rw [encryptBlock_def, Matrix.mulVec_single]
  simp

/-- Chosen-plaintext vulnerability of the non-chained cryptosystem (`3 ≤ q`): querying the `q`
basis plaintexts `Pi.single (Fin.cons j (fun _ ↦ ⟨0, by omega⟩)) 1` (`j : Fin q`) uniquely
determines the first factor key `(k.signs 0, k.bytes 0)`, the factor matrix `k.factorMatrix hq 0`,
and the first column `tailColZero hq (k.factorMatrix hq)` of `R₂ ⊗ ⋯ ⊗ R_{n+1}`. -/
theorem chosen_plaintext_first_columns_tensorKey {n q : ℕ} (hq : 3 ≤ q)
    (k k' : TensorKey q (n + 1))
    (hcols : ∀ j : Fin q,
      k.encryptBlock (by omega) (Pi.single (Fin.cons j (fun _ ↦ ⟨0, by omega⟩)) 1) =
        k'.encryptBlock (by omega) (Pi.single (Fin.cons j (fun _ ↦ ⟨0, by omega⟩)) 1)) :
    k.factorMatrix (by omega) 0 = k'.factorMatrix (by omega) 0 ∧
      k.bytes 0 = k'.bytes 0 ∧ k.signs 0 = k'.signs 0 ∧
      tailColZero (by omega) (k.factorMatrix (by omega)) =
        tailColZero (by omega) (k'.factorMatrix (by omega)) := by
  have hq1 : 1 ≤ q := by omega
  have hm2 : 2 ≤ q - 1 := by omega
  have hm1 : 1 ≤ q - 1 := by omega
  let c0 : Fin n → Fin q := fun _ ↦ ⟨0, hq1⟩
  have hmat_cols : ∀ (j i : Fin q) (u : Fin n → Fin q),
      tensorProductMatrix (k.factorMatrix hq1) (Fin.cons i u) (Fin.cons j c0) =
        tensorProductMatrix (k'.factorMatrix hq1) (Fin.cons i u) (Fin.cons j c0) := fun j i u ↦ by
    have h0 := congrFun (hcols j) (Fin.cons i u)
    rw [TensorKey.encryptBlock_piSingle_one, TensorKey.encryptBlock_piSingle_one,
      TensorKey.cipherMatrix_def, TensorKey.cipherMatrix_def] at h0
    exact h0
  obtain ⟨lam, hlam, hR0, htail⟩ :=
    first_columns_determine_up_to_unit_sq hq1
      (k.factorMatrix_mem_orthogonalGroup hq1) (k'.factorMatrix_mem_orthogonalGroup hq1) hmat_cols
  have hsmul_orig :
      byteOrthogonalMatrix (k'.bytes 0) (if k'.signs 0 then 1 else -1) =
        lam • byteOrthogonalMatrix (k.bytes 0) (if k.signs 0 then 1 else -1) := by
    ext a b
    let e := finCongr (Nat.sub_add_cancel hq1)
    have h0 := congrFun (congrFun hR0 (e a)) (e b)
    simpa [TensorKey.factorMatrix_apply, e] using h0
  have hlam1 : lam = 1 :=
    byteOrthogonalMatrix_eq_smul_implies_one hm2 (k.admissible 0) hlam hsmul_orig
  subst hlam1
  rw [one_smul] at hR0 htail
  have hbs := byteOrthogonalMatrix_injective hm1 (k'.admissible 0) (k.admissible 0)
    (by simpa only [one_smul] using hsmul_orig)
  exact ⟨hR0.symm, hbs.1.symm, hbs.2.symm, htail.symm⟩

/-- Sharpness of `3 ≤ q` above: at `q = 2`, distinct admissible byte vectors `(1)` and `(255)` give
opposite matrices `byteOrthogonalMatrix ![255] 1 = -byteOrthogonalMatrix ![1] 1`, corresponding to
sign factor `λ = -1`. -/
theorem byteOrthogonalMatrix_neg_eq_at_two :
    byteOrthogonalMatrix (![255] : Fin 1 → ZMod 256) 1 =
      -(byteOrthogonalMatrix (![1] : Fin 1 → ZMod 256) 1) := by
  have hsum_nat255 : ∑ j : Fin 1, ((![255] : Fin 1 → ZMod 256) j).val ^ 2 = 255 ^ 2 := by
    decide
  have hsum_nat1 : ∑ j : Fin 1, ((![1] : Fin 1 → ZMod 256) j).val ^ 2 = 1 := by decide
  have hden255 : byteStereoDen (![255] : Fin 1 → ZMod 256) = 1 := by
    rw [byteStereoDen_def, hsum_nat255]; decide
  have hden1 : byteStereoDen (![1] : Fin 1 → ZMod 256) = 1 := by
    rw [byteStereoDen_def, hsum_nat1]; decide
  have ha255 : byteStereoA0 (![255] : Fin 1 → ZMod 256) = 0 := by
    have hsum_int : (∑ j : Fin 1, (((![255] : Fin 1 → ZMod 256) j).val : ℤ) ^ 2) = 255 ^ 2 := by
      exact_mod_cast hsum_nat255
    have hnum : ((((1 - (∑ j : Fin 1, ((![255] : Fin 1 → ZMod 256) j).val ^ 2 : ℤ)) / 2 : ℤ)) :
        ZMod 256) = 0 := by
      rw [hsum_int]
      have hz : ((1 - (255 : ℤ) ^ 2) / 2 : ℤ) = 256 * (-127) := by norm_num
      rw [hz, Int.cast_mul, show ((256 : ℤ) : ZMod 256) = 0 by rfl, zero_mul]
    rw [byteStereoA0_def, hnum, zero_mul]
  have ha1 : byteStereoA0 (![1] : Fin 1 → ZMod 256) = 0 := by
    have hsum_int : (∑ j : Fin 1, (((![1] : Fin 1 → ZMod 256) j).val : ℤ) ^ 2) = 1 := by
      exact_mod_cast hsum_nat1
    rw [byteStereoA0_def, hden1, hsum_int]; norm_num
  have hv255 : byteStereoVec (![255] : Fin 1 → ZMod 256) 0 = -1 := by
    rw [byteStereoVec_apply, hden255, show (1 : ZMod 256)⁻¹ = 1 by simp]
    decide
  have hv1 : byteStereoVec (![1] : Fin 1 → ZMod 256) 0 = 1 := by
    simp [byteStereoVec_apply, hden1]
  ext i j
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
  · simp only [Matrix.neg_apply, byteOrthogonalMatrix_zero_zero, ha255, ha1, neg_zero]
  · have hj : j = 0 := Fin.eq_zero j
    subst hj
    simp only [Matrix.neg_apply, byteOrthogonalMatrix_zero_succ, hv255, hv1]
  · have hi : i = 0 := Fin.eq_zero i
    subst hi
    simp only [Matrix.neg_apply, byteOrthogonalMatrix_succ_zero, one_mul, hv255, hv1, neg_neg]
  · have hi : i = 0 := Fin.eq_zero i
    have hj : j = 0 := Fin.eq_zero j
    subst hi; subst hj
    simp only [Matrix.neg_apply, byteOrthogonalMatrix_succ_succ, Matrix.one_apply_eq,
      ha255, ha1, hv255, hv1, mul_zero, add_zero, Ring.inverse_one]
    norm_num

/-- Key-level collision sharpness at `q = 2`: there exist distinct keys `k₀, k₁ : TensorKey 2 2`
producing the exact same block encryption map `k₀.encryptBlock = k₁.encryptBlock` (hence agreeing
on all ciphertexts and first columns) while having opposite first factors
`k₁.factorMatrix _ 0 = -(k₀.factorMatrix _ 0)` and distinct byte parameters
`k₀.bytes 0 ≠ k₁.bytes 0`. -/
theorem tensorKey_two_first_columns_collision :
    ∃ k₀ k₁ : TensorKey 2 2,
      k₀.encryptBlock (by decide) = k₁.encryptBlock (by decide) ∧
      k₁.factorMatrix (by decide) 0 = -(k₀.factorMatrix (by decide) 0) ∧
      k₀.bytes 0 ≠ k₁.bytes 0 := by
  have h1 : IsAdmissibleByteVec (![1] : Fin 1 → ZMod 256) := by
    rw [isAdmissibleByteVec_iff]; decide
  have h255 : IsAdmissibleByteVec (![255] : Fin 1 → ZMod 256) := by
    rw [isAdmissibleByteVec_iff]; decide
  let k₀ : TensorKey 2 2 := ⟨fun _ ↦ true, fun _ ↦ ![1], fun _ ↦ h1⟩
  let k₁ : TensorKey 2 2 := ⟨fun _ ↦ true, fun _ ↦ ![255], fun _ ↦ h255⟩
  have hfac : ∀ j : Fin 2, k₁.factorMatrix (by decide) j = -(k₀.factorMatrix (by decide) j) := by
    intro j
    ext a b
    rw [TensorKey.factorMatrix_apply, Matrix.neg_apply, TensorKey.factorMatrix_apply]
    change byteOrthogonalMatrix (![255] : Fin 1 → ZMod 256) 1 _ _ =
      -(byteOrthogonalMatrix (![1] : Fin 1 → ZMod 256) 1 _ _)
    rw [byteOrthogonalMatrix_neg_eq_at_two]
    rfl
  have hmat : k₀.cipherMatrix (by decide) = k₁.cipherMatrix (by decide) := by
    ext u v
    simp only [TensorKey.cipherMatrix_apply, Fin.prod_univ_two, hfac 0, hfac 1, Matrix.neg_apply,
      neg_mul_neg]
  refine ⟨k₀, k₁, ?_, hfac 0, ?_⟩
  · ext x w
    rw [TensorKey.encryptBlock_def, TensorKey.encryptBlock_def, hmat]
  · intro heq
    have h0 : (1 : ZMod 256) = 255 := congrFun heq 0
    exact absurd h0 (by decide)

end ChosenPlaintextAttack

/-! ### 4. Section 4.1 parameter table (`2 ≤ q ≤ 12`, `2 ≤ n ≤ 6`) -/

section ParameterTable

/-- Specification of one cell `(q, n)` of the cryptosystem parameter table:
* `c1True = Nat.log 2 (Fintype.card (TensorKey q n))` (exact `⌊n log₂(2ν(q))⌋`),
* `c1Print = n * Nat.log 2 (2 * admissibleByteCount q)` (printed integer in column 1),
* `c2 = keyBitLength q n = n * (8 * q - 7)`,
* `c3 = Nat.clog 2 (8 * Fintype.card (Fin n → Fin q))` (`⌈log₂(8 q^n)⌉`),
* `c4Print = Nat.clog 2 (n * q ^ n)` (printed `⌈log₂(nq^n)⌉`),
* `c4True = Nat.clog 2 (ftpMulCount q n)` (true `⌈log₂(nq^{n+1})⌉`). -/
def IsParamTableCell (q n c1True c1Print c2 c3 c4Print c4True : ℕ) : Prop :=
  Nat.log 2 (Fintype.card (TensorKey q n)) = c1True ∧
    n * Nat.log 2 (2 * admissibleByteCount q) = c1Print ∧
    keyBitLength q n = c2 ∧
    Nat.clog 2 (8 * Fintype.card (Fin n → Fin q)) = c3 ∧
    Nat.clog 2 (n * q ^ n) = c4Print ∧
    Nat.clog 2 (ftpMulCount q n) = c4True

/-- Definitional expansion of `Matrix.IsParamTableCell`. -/
theorem isParamTableCell_def (q n c1True c1Print c2 c3 c4Print c4True : ℕ) :
    IsParamTableCell q n c1True c1Print c2 c3 c4Print c4True =
      (Nat.log 2 (Fintype.card (TensorKey q n)) = c1True ∧
        n * Nat.log 2 (2 * admissibleByteCount q) = c1Print ∧
        keyBitLength q n = c2 ∧
        Nat.clog 2 (8 * Fintype.card (Fin n → Fin q)) = c3 ∧
        Nat.clog 2 (n * q ^ n) = c4Print ∧
        Nat.clog 2 (ftpMulCount q n) = c4True) := rfl

@[simp, grind =]
theorem isParamTableCell_iff (q n c1True c1Print c2 c3 c4Print c4True : ℕ) :
    IsParamTableCell q n c1True c1Print c2 c3 c4Print c4True ↔
      (Nat.log 2 (Fintype.card (TensorKey q n)) = c1True ∧
        n * Nat.log 2 (2 * admissibleByteCount q) = c1Print ∧
        keyBitLength q n = c2 ∧
        Nat.clog 2 (8 * Fintype.card (Fin n → Fin q)) = c3 ∧
        Nat.clog 2 (n * q ^ n) = c4Print ∧
        Nat.clog 2 (ftpMulCount q n) = c4True) := Iff.rfl

private lemma natLog2_mul_pow_two {c e n k : ℕ} (hlo : 2 ^ k ≤ c ^ n) (hhi : c ^ n < 2 ^ (k + 1)) :
    Nat.log 2 ((c * 2 ^ e) ^ n) = k + e * n := by
  refine Nat.log_eq_of_pow_le_of_lt_pow ?_ ?_
  · rw [pow_add, mul_pow, ← pow_mul]
    exact Nat.mul_le_mul_right (2 ^ (e * n)) hlo
  · rw [add_right_comm, pow_add, mul_pow, ← pow_mul]
    exact Nat.mul_lt_mul_of_pos_right hhi (Nat.pow_pos (by decide))

private lemma natClog2_eq_of_pow_lt_of_le_pow {x k : ℕ} (hk : 1 ≤ k)
    (hlo : 2 ^ (k - 1) < x) (hhi : x ≤ 2 ^ k) : Nat.clog 2 x = k := by
  have h1 : k - 1 < Nat.clog 2 x := (Nat.lt_clog_iff_pow_lt (by decide)).mpr hlo
  have h2 : Nat.clog 2 x ≤ k := (Nat.clog_le_iff_le_pow (by decide)).mpr hhi
  omega

private lemma paramTableCell_prove {q n c1T c1P c2 c3 c4l c4t : ℕ} (c e k1 k : ℕ)
    (hnu : 2 * admissibleByteCount q = c * 2 ^ e)
    (hchk : 1 ≤ q ∧ 2 ^ k1 ≤ c ∧ c < 2 ^ (k1 + 1) ∧ 2 ^ k ≤ c ^ n ∧ c ^ n < 2 ^ (k + 1) ∧
      k + e * n = c1T ∧ n * (k1 + e) = c1P ∧ n * (8 * q - 7) = c2 ∧
      1 ≤ c3 ∧ 2 ^ (c3 - 1) < 8 * q ^ n ∧ 8 * q ^ n ≤ 2 ^ c3 ∧
      1 ≤ c4l ∧ 2 ^ (c4l - 1) < n * q ^ n ∧ n * q ^ n ≤ 2 ^ c4l ∧
      1 ≤ c4t ∧ 2 ^ (c4t - 1) < n * q ^ (n + 1) ∧ n * q ^ (n + 1) ≤ 2 ^ c4t) :
    IsParamTableCell q n c1T c1P c2 c3 c4l c4t := by
  rcases hchk with ⟨hq, h1_lo, h1_hi, hn_lo, hn_hi, rfl, rfl, hc2, hc3p, hc3l, hc3h,
    hc4lp, hc4ll, hc4lh, hc4tp, hc4tl, hc4th⟩
  rw [isParamTableCell_iff, card_tensorKey hq n, hnu]
  refine ⟨natLog2_mul_pow_two hn_lo hn_hi, ?_, by rw [keyBitLength_def, hc2], ?_, ?_, ?_⟩
  · have hsingle : Nat.log 2 (c * 2 ^ e) = k1 + e := by
      simpa only [pow_one, mul_one] using natLog2_mul_pow_two (n := 1) (by simpa using h1_lo)
        (by simpa using h1_hi)
    rw [hsingle]
  · simp only [Fintype.card_fun, Fintype.card_fin]
    exact natClog2_eq_of_pow_lt_of_le_pow hc3p hc3l hc3h
  · exact natClog2_eq_of_pow_lt_of_le_pow hc4lp hc4ll hc4lh
  · rw [ftpMulCount_def]
    exact natClog2_eq_of_pow_lt_of_le_pow hc4tp hc4tl hc4th

/-- Row `q = 2` (`2 ≤ n ≤ 6`) of the cryptosystem parameter table. -/
theorem paramTable_row_two :
    IsParamTableCell 2 2 16 16 18 5 3 4 ∧
    IsParamTableCell 2 3 24 24 27 6 5 6 ∧
    IsParamTableCell 2 4 32 32 36 7 6 7 ∧
    IsParamTableCell 2 5 40 40 45 8 8 9 ∧
    IsParamTableCell 2 6 48 48 54 9 9 10 := by
  have hnu : 2 * admissibleByteCount 2 = 1 * 2 ^ 8 := by rw [admissibleByteCount_two]; ring
  exact ⟨paramTableCell_prove 1 8 0 0 hnu (by norm_num),
    paramTableCell_prove 1 8 0 0 hnu (by norm_num),
    paramTableCell_prove 1 8 0 0 hnu (by norm_num),
    paramTableCell_prove 1 8 0 0 hnu (by norm_num),
    paramTableCell_prove 1 8 0 0 hnu (by norm_num)⟩

/-- Row `q = 3` (`2 ≤ n ≤ 6`) of the cryptosystem parameter table. -/
theorem paramTable_row_three :
    IsParamTableCell 3 2 32 32 34 7 5 6 ∧
    IsParamTableCell 3 3 48 48 51 8 7 8 ∧
    IsParamTableCell 3 4 64 64 68 10 9 10 ∧
    IsParamTableCell 3 5 80 80 85 11 11 12 ∧
    IsParamTableCell 3 6 96 96 102 13 13 14 := by
  have hnu : 2 * admissibleByteCount 3 = 1 * 2 ^ 16 := by rw [admissibleByteCount_three]; ring
  exact ⟨paramTableCell_prove 1 16 0 0 hnu (by norm_num),
    paramTableCell_prove 1 16 0 0 hnu (by norm_num),
    paramTableCell_prove 1 16 0 0 hnu (by norm_num),
    paramTableCell_prove 1 16 0 0 hnu (by norm_num),
    paramTableCell_prove 1 16 0 0 hnu (by norm_num)⟩

/-- Row `q = 4` (`2 ≤ n ≤ 6`) of the cryptosystem parameter table. -/
theorem paramTable_row_four :
    IsParamTableCell 4 2 47 46 50 7 5 7 ∧
    IsParamTableCell 4 3 70 69 75 9 8 10 ∧
    IsParamTableCell 4 4 94 92 100 11 10 12 ∧
    IsParamTableCell 4 5 117 115 125 13 13 15 ∧
    IsParamTableCell 4 6 141 138 150 15 15 17 := by
  have hnu : 2 * admissibleByteCount 4 = 3 * 2 ^ 22 := by rw [admissibleByteCount_four]; ring
  exact ⟨paramTableCell_prove 3 22 1 3 hnu (by norm_num),
    paramTableCell_prove 3 22 1 4 hnu (by norm_num),
    paramTableCell_prove 3 22 1 6 hnu (by norm_num),
    paramTableCell_prove 3 22 1 7 hnu (by norm_num),
    paramTableCell_prove 3 22 1 9 hnu (by norm_num)⟩

/-- Row `q = 5` (`2 ≤ n ≤ 6`) of the cryptosystem parameter table. -/
theorem paramTable_row_five :
    IsParamTableCell 5 2 62 62 66 8 6 8 ∧
    IsParamTableCell 5 3 93 93 99 10 9 11 ∧
    IsParamTableCell 5 4 124 124 132 13 12 14 ∧
    IsParamTableCell 5 5 155 155 165 15 14 17 ∧
    IsParamTableCell 5 6 186 186 198 17 17 19 := by
  have hnu : 2 * admissibleByteCount 5 = 1 * 2 ^ 31 := by rw [admissibleByteCount_five]; ring
  exact ⟨paramTableCell_prove 1 31 0 0 hnu (by norm_num),
    paramTableCell_prove 1 31 0 0 hnu (by norm_num),
    paramTableCell_prove 1 31 0 0 hnu (by norm_num),
    paramTableCell_prove 1 31 0 0 hnu (by norm_num),
    paramTableCell_prove 1 31 0 0 hnu (by norm_num)⟩

/-- Row `q = 6` (`2 ≤ n ≤ 6`) of the cryptosystem parameter table. -/
theorem paramTable_row_six :
    IsParamTableCell 6 2 77 76 82 9 7 9 ∧
    IsParamTableCell 6 3 115 114 123 11 10 12 ∧
    IsParamTableCell 6 4 154 152 164 14 13 15 ∧
    IsParamTableCell 6 5 192 190 205 16 16 18 ∧
    IsParamTableCell 6 6 231 228 246 19 19 21 := by
  have hnu : 2 * admissibleByteCount 6 = 3 * 2 ^ 37 := by rw [admissibleByteCount_six]; ring
  exact ⟨paramTableCell_prove 3 37 1 3 hnu (by norm_num),
    paramTableCell_prove 3 37 1 4 hnu (by norm_num),
    paramTableCell_prove 3 37 1 6 hnu (by norm_num),
    paramTableCell_prove 3 37 1 7 hnu (by norm_num),
    paramTableCell_prove 3 37 1 9 hnu (by norm_num)⟩

/-- Row `q = 7` (`2 ≤ n ≤ 6`) of the cryptosystem parameter table. -/
theorem paramTable_row_seven :
    IsParamTableCell 7 2 93 92 98 9 7 10 ∧
    IsParamTableCell 7 3 139 138 147 12 11 13 ∧
    IsParamTableCell 7 4 186 184 196 15 14 17 ∧
    IsParamTableCell 7 5 232 230 245 18 17 20 ∧
    IsParamTableCell 7 6 279 276 294 20 20 23 := by
  have hnu : 2 * admissibleByteCount 7 = 3 * 2 ^ 45 := by rw [admissibleByteCount_seven]; ring
  exact ⟨paramTableCell_prove 3 45 1 3 hnu (by norm_num),
    paramTableCell_prove 3 45 1 4 hnu (by norm_num),
    paramTableCell_prove 3 45 1 6 hnu (by norm_num),
    paramTableCell_prove 3 45 1 7 hnu (by norm_num),
    paramTableCell_prove 3 45 1 9 hnu (by norm_num)⟩

/-- Row `q = 8` (`2 ≤ n ≤ 6`) of the cryptosystem parameter table. -/
theorem paramTable_row_eight :
    IsParamTableCell 8 2 109 108 114 9 7 10 ∧
    IsParamTableCell 8 3 164 162 171 12 11 14 ∧
    IsParamTableCell 8 4 219 216 228 15 14 17 ∧
    IsParamTableCell 8 5 274 270 285 18 18 21 ∧
    IsParamTableCell 8 6 328 324 342 21 21 24 := by
  have hnu : 2 * admissibleByteCount 8 = 7 * 2 ^ 52 := by rw [admissibleByteCount_eight]; ring
  exact ⟨paramTableCell_prove 7 52 2 5 hnu (by norm_num),
    paramTableCell_prove 7 52 2 8 hnu (by norm_num),
    paramTableCell_prove 7 52 2 11 hnu (by norm_num),
    paramTableCell_prove 7 52 2 14 hnu (by norm_num),
    paramTableCell_prove 7 52 2 16 hnu (by norm_num)⟩

/-- Row `q = 9` (`2 ≤ n ≤ 6`) of the cryptosystem parameter table. -/
theorem paramTable_row_nine :
    IsParamTableCell 9 2 126 126 130 10 8 11 ∧
    IsParamTableCell 9 3 189 189 195 13 12 15 ∧
    IsParamTableCell 9 4 252 252 260 16 15 18 ∧
    IsParamTableCell 9 5 315 315 325 19 19 22 ∧
    IsParamTableCell 9 6 378 378 390 23 22 25 := by
  have hnu : 2 * admissibleByteCount 9 = 1 * 2 ^ 63 := by rw [admissibleByteCount_nine]; ring
  exact ⟨paramTableCell_prove 1 63 0 0 hnu (by norm_num),
    paramTableCell_prove 1 63 0 0 hnu (by norm_num),
    paramTableCell_prove 1 63 0 0 hnu (by norm_num),
    paramTableCell_prove 1 63 0 0 hnu (by norm_num),
    paramTableCell_prove 1 63 0 0 hnu (by norm_num)⟩

/-- Row `q = 10` (`2 ≤ n ≤ 6`) of the cryptosystem parameter table. -/
theorem paramTable_row_ten :
    IsParamTableCell 10 2 142 142 146 10 8 11 ∧
    IsParamTableCell 10 3 213 213 219 13 12 15 ∧
    IsParamTableCell 10 4 284 284 292 17 16 19 ∧
    IsParamTableCell 10 5 355 355 365 20 19 23 ∧
    IsParamTableCell 10 6 426 426 438 23 23 26 := by
  have hnu : 2 * admissibleByteCount 10 = 17 * 2 ^ 67 := by rw [admissibleByteCount_ten]; ring
  exact ⟨paramTableCell_prove 17 67 4 8 hnu (by norm_num),
    paramTableCell_prove 17 67 4 12 hnu (by norm_num),
    paramTableCell_prove 17 67 4 16 hnu (by norm_num),
    paramTableCell_prove 17 67 4 20 hnu (by norm_num),
    paramTableCell_prove 17 67 4 24 hnu (by norm_num)⟩

/-- Row `q = 11` (`2 ≤ n ≤ 6`) of the cryptosystem parameter table. -/
theorem paramTable_row_eleven :
    IsParamTableCell 11 2 158 158 162 10 8 12 ∧
    IsParamTableCell 11 3 237 237 243 14 12 16 ∧
    IsParamTableCell 11 4 316 316 324 17 16 20 ∧
    IsParamTableCell 11 5 395 395 405 21 20 24 ∧
    IsParamTableCell 11 6 474 474 486 24 24 27 := by
  have hnu : 2 * admissibleByteCount 11 = 17 * 2 ^ 75 := by rw [admissibleByteCount_eleven]; ring
  exact ⟨paramTableCell_prove 17 75 4 8 hnu (by norm_num),
    paramTableCell_prove 17 75 4 12 hnu (by norm_num),
    paramTableCell_prove 17 75 4 16 hnu (by norm_num),
    paramTableCell_prove 17 75 4 20 hnu (by norm_num),
    paramTableCell_prove 17 75 4 24 hnu (by norm_num)⟩

/-- Row `q = 12` (`2 ≤ n ≤ 6`) of the cryptosystem parameter table. -/
theorem paramTable_row_twelve :
    IsParamTableCell 12 2 174 174 178 11 9 12 ∧
    IsParamTableCell 12 3 261 261 267 14 13 16 ∧
    IsParamTableCell 12 4 348 348 356 18 17 20 ∧
    IsParamTableCell 12 5 435 435 445 21 21 24 ∧
    IsParamTableCell 12 6 522 522 534 25 25 28 := by
  have hnu : 2 * admissibleByteCount 12 = 33 * 2 ^ 82 := by rw [admissibleByteCount_twelve]; ring
  exact ⟨paramTableCell_prove 33 82 5 10 hnu (by norm_num),
    paramTableCell_prove 33 82 5 15 hnu (by norm_num),
    paramTableCell_prove 33 82 5 20 hnu (by norm_num),
    paramTableCell_prove 33 82 5 25 hnu (by norm_num),
    paramTableCell_prove 33 82 5 30 hnu (by norm_num)⟩

private lemma natLog_col1_lt_of_row {q c1T2 c1P2 c22 c32 c4P2 c4T2 c1T3 c1P3 c23 c33 c4P3 c4T3
    c1T4 c1P4 c24 c34 c4P4 c4T4 c1T5 c1P5 c25 c35 c4P5 c4T5 c1T6 c1P6 c26 c36 c4P6 c4T6 : ℕ}
    (h : IsParamTableCell q 2 c1T2 c1P2 c22 c32 c4P2 c4T2 ∧
      IsParamTableCell q 3 c1T3 c1P3 c23 c33 c4P3 c4T3 ∧
      IsParamTableCell q 4 c1T4 c1P4 c24 c34 c4P4 c4T4 ∧
      IsParamTableCell q 5 c1T5 c1P5 c25 c35 c4P5 c4T5 ∧
      IsParamTableCell q 6 c1T6 c1P6 c26 c36 c4P6 c4T6)
    (h2 : c1P2 < c1T2) (h3 : c1P3 < c1T3) (h4 : c1P4 < c1T4) (h5 : c1P5 < c1T5)
    (h6 : c1P6 < c1T6) {n : ℕ} (hn : n ∈ [2, 3, 4, 5, 6]) :
    n * Nat.log 2 (2 * admissibleByteCount q) < Nat.log 2 (Fintype.card (TensorKey q n)) := by
  rcases h with ⟨r2, r3, r4, r5, r6⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · rw [r2.1, r2.2.1]; exact h2
  · rw [r3.1, r3.2.1]; exact h3
  · rw [r4.1, r4.2.1]; exact h4
  · rw [r5.1, r5.2.1]; exact h5
  · rw [r6.1, r6.2.1]; exact h6

private lemma natLog_col1_eq_of_row {q c12 c22 c32 c4P2 c4T2 c13 c23 c33 c4P3 c4T3
    c14 c24 c34 c4P4 c4T4 c15 c25 c35 c4P5 c4T5 c16 c26 c36 c4P6 c4T6 : ℕ}
    (h : IsParamTableCell q 2 c12 c12 c22 c32 c4P2 c4T2 ∧
      IsParamTableCell q 3 c13 c13 c23 c33 c4P3 c4T3 ∧
      IsParamTableCell q 4 c14 c14 c24 c34 c4P4 c4T4 ∧
      IsParamTableCell q 5 c15 c15 c25 c35 c4P5 c4T5 ∧
      IsParamTableCell q 6 c16 c16 c26 c36 c4P6 c4T6) {n : ℕ} (hn : n ∈ [2, 3, 4, 5, 6]) :
    Nat.log 2 (Fintype.card (TensorKey q n)) = n * Nat.log 2 (2 * admissibleByteCount q) := by
  rcases h with ⟨r2, r3, r4, r5, r6⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · rw [r2.1, r2.2.1]
  · rw [r3.1, r3.2.1]
  · rw [r4.1, r4.2.1]
  · rw [r5.1, r5.2.1]
  · rw [r6.1, r6.2.1]

/-- For all 35 cells with `q ∈ {2, 3, 5, 9, 10, 11, 12}` and `2 ≤ n ≤ 6`, the exact floor
logarithm `⌊log₂((2ν(q))^n)⌋` equals the printed column-1 value `n * ⌊log₂(2ν(q))⌋`. -/
theorem paramTable_agree_col1 {q n : ℕ} (hq : q ∈ [2, 3, 5, 9, 10, 11, 12])
    (hn : n ∈ [2, 3, 4, 5, 6]) :
    Nat.log 2 (Fintype.card (TensorKey q n)) = n * Nat.log 2 (2 * admissibleByteCount q) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact natLog_col1_eq_of_row paramTable_row_two hn
  · exact natLog_col1_eq_of_row paramTable_row_three hn
  · exact natLog_col1_eq_of_row paramTable_row_five hn
  · exact natLog_col1_eq_of_row paramTable_row_nine hn
  · exact natLog_col1_eq_of_row paramTable_row_ten hn
  · exact natLog_col1_eq_of_row paramTable_row_eleven hn
  · exact natLog_col1_eq_of_row paramTable_row_twelve hn

/-- For all 20 cells with `q ∈ {4, 6, 7, 8}` and `2 ≤ n ≤ 6`, the printed column-1 value
`n * ⌊log₂(2ν(q))⌋` is strictly smaller than `⌊log₂((2ν(q))^n)⌋`. -/
theorem paramTable_erratum_col1 {q n : ℕ} (hq : q ∈ [4, 6, 7, 8]) (hn : n ∈ [2, 3, 4, 5, 6]) :
    n * Nat.log 2 (2 * admissibleByteCount q) < Nat.log 2 (Fintype.card (TensorKey q n)) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact natLog_col1_lt_of_row paramTable_row_four (by decide) (by decide) (by decide)
      (by decide) (by decide) hn
  · exact natLog_col1_lt_of_row paramTable_row_six (by decide) (by decide) (by decide)
      (by decide) (by decide) hn
  · exact natLog_col1_lt_of_row paramTable_row_seven (by decide) (by decide) (by decide)
      (by decide) (by decide) hn
  · exact natLog_col1_lt_of_row paramTable_row_eight (by decide) (by decide) (by decide)
      (by decide) (by decide) hn

/-- Concrete column-1 counterexample at `(q, n) = (4, 2)`: the printed entry is `46`, whereas
`⌊log₂((2ν(4))^2)⌋ = 47`. -/
theorem paramTable_four_two_col1_erratum :
    Nat.log 2 (Fintype.card (TensorKey 4 2)) = 47 ∧
      2 * Nat.log 2 (2 * admissibleByteCount 4) = 46 ∧
      Nat.log 2 (Fintype.card (TensorKey 4 2)) ≠ 2 * Nat.log 2 (2 * admissibleByteCount 4) := by
  have h42 := paramTable_row_four.1
  rw [isParamTableCell_iff] at h42
  exact ⟨h42.1, h42.2.1, by rw [h42.1, h42.2.1]; decide⟩

end ParameterTable

/-! ### 5. CBC mode inversion, FTP equivalence, and Implementation Examples 1–3 -/

section CBCAndExamples

/-- Auxiliary CBC decryption inverts auxiliary CBC encryption whenever `dec (enc x) = x`. -/
theorem cbcDecryptAux_cbcEncryptAux {Block : Type*} [AddCommGroup Block] {enc dec : Block → Block}
    (hinv : ∀ x, dec (enc x) = x) (prev : Block) (cs : List Block) :
    cbcDecryptAux dec prev (cbcEncryptAux enc prev cs) = cs := by
  induction cs generalizing prev with
  | nil => simp
  | cons c cs ih =>
    simp only [cbcEncryptAux_cons, cbcDecryptAux_cons, hinv, add_sub_cancel_right]
    rw [ih (enc (c + prev))]

/-- CBC decryption recovers both the initialization vector `c₀` and the plaintext block list `cs`
from `cbcEncrypt enc c₀ cs` whenever `dec (enc x) = x`. -/
theorem cbcDecrypt_cbcEncrypt {Block : Type*} [AddCommGroup Block] {enc dec : Block → Block}
    (hinv : ∀ x, dec (enc x) = x) (c₀ : Block) (cs : List Block) :
    cbcDecrypt dec (cbcEncrypt enc c₀ cs) = some (c₀, cs) := by
  rw [cbcEncrypt_def, cbcDecrypt_cons, hinv, cbcDecryptAux_cbcEncryptAux hinv]

/-- Single-block shared-IV CBC decryption recovers `c₁` from `cbcSingleEncrypt enc c₀ c₁`. -/
theorem cbcSingleDecrypt_cbcSingleEncrypt {Block : Type*} [AddCommGroup Block]
    {enc dec : Block → Block} (hinv : ∀ x, dec (enc x) = x) (c₀ c₁ : Block) :
    cbcSingleDecrypt enc dec c₀ (cbcSingleEncrypt enc c₀ c₁) = c₁ := by
  rw [cbcSingleDecrypt_def, cbcSingleEncrypt_def, hinv, add_sub_cancel_right]

/-- CBC encryption under `k : TensorKey q n` is inverted by `cbcDecrypt (k.decryptBlock hq)`. -/
theorem TensorKey.cbcDecrypt_cbcEncrypt {q n : ℕ} (k : TensorKey q n) (hq : 1 ≤ q)
    (c₀ : (Fin n → Fin q) → ZMod 256) (cs : List ((Fin n → Fin q) → ZMod 256)) :
    cbcDecrypt (k.decryptBlock hq) (cbcEncrypt (k.encryptBlock hq) c₀ cs) = some (c₀, cs) :=
  _root_.Papers.arxiv_2609_14782.cbcDecrypt_cbcEncrypt (k.decryptBlock_encryptBlock hq) c₀ cs

/-- Single-block shared-IV CBC mode under `k : TensorKey q n` recovers the plaintext block. -/
theorem TensorKey.cbcSingleDecrypt_cbcSingleEncrypt {q n : ℕ} (k : TensorKey q n) (hq : 1 ≤ q)
    (c₀ c₁ : (Fin n → Fin q) → ZMod 256) :
    cbcSingleDecrypt (k.encryptBlock hq) (k.decryptBlock hq) c₀
        (cbcSingleEncrypt (k.encryptBlock hq) c₀ c₁) = c₁ :=
  _root_.Papers.arxiv_2609_14782.cbcSingleDecrypt_cbcSingleEncrypt
    (k.decryptBlock_encryptBlock hq) c₀ c₁

/-- CBC encryption for `Matrix.TensorKey` equals CBC encryption computed via
`Matrix.fastTensorSeq`. -/
theorem TensorKey.cbcEncrypt_eq_fastTensorSeq {q n : ℕ} (k : TensorKey q n) (hq : 1 ≤ q)
    (c₀ : (Fin n → Fin q) → ZMod 256) (cs : List ((Fin n → Fin q) → ZMod 256)) :
    cbcEncrypt (k.encryptBlock hq) c₀ cs =
      cbcEncrypt (fun x w ↦ fastTensorSeq (k.factorMatrix hq) x n (w ∘ Fin.rev)) c₀ cs := by
  have henc : k.encryptBlock hq =
      fun x w ↦ fastTensorSeq (k.factorMatrix hq) x n (w ∘ Fin.rev) := by
    ext x w
    exact k.encryptBlock_eq_fastTensorSeq_reverse hq x w
  rw [henc]

/-- CBC decryption for `Matrix.TensorKey` equals CBC decryption computed via
`Matrix.fastTensorSeq`. -/
theorem TensorKey.cbcDecrypt_eq_fastTensorSeq {q n : ℕ} (k : TensorKey q n) (hq : 1 ≤ q)
    (es : List ((Fin n → Fin q) → ZMod 256)) :
    cbcDecrypt (k.decryptBlock hq) es =
      cbcDecrypt (fun y w ↦ fastTensorSeq (fun j ↦ (k.factorMatrix hq j)ᵀ) y n (w ∘ Fin.rev))
        es := by
  have hdec : k.decryptBlock hq =
      fun y w ↦ fastTensorSeq (fun j ↦ (k.factorMatrix hq j)ᵀ) y n (w ∘ Fin.rev) := by
    ext y w
    exact k.decryptBlock_eq_fastTensorSeq_reverse hq y w
  rw [hdec]

/-- CBC encryption under `k : IteratedTensorKey q n` is inverted by
`cbcDecrypt (k.decryptBlock hq)`. -/
theorem IteratedTensorKey.cbcDecrypt_cbcEncrypt {q n : ℕ} (k : IteratedTensorKey q n)
    (hq : 2 ≤ q) (c₀ : (Fin n → Fin q) → ZMod 256) (cs : List ((Fin n → Fin q) → ZMod 256)) :
    cbcDecrypt (k.decryptBlock hq) (cbcEncrypt (k.encryptBlock hq) c₀ cs) = some (c₀, cs) :=
  _root_.Papers.arxiv_2609_14782.cbcDecrypt_cbcEncrypt (k.decryptBlock_encryptBlock hq) c₀ cs

/-- Single-block shared-IV CBC mode under `k : IteratedTensorKey q n` recovers the plaintext
block. -/
theorem IteratedTensorKey.cbcSingleDecrypt_cbcSingleEncrypt {q n : ℕ} (k : IteratedTensorKey q n)
    (hq : 2 ≤ q) (c₀ c₁ : (Fin n → Fin q) → ZMod 256) :
    cbcSingleDecrypt (k.encryptBlock hq) (k.decryptBlock hq) c₀
        (cbcSingleEncrypt (k.encryptBlock hq) c₀ c₁) = c₁ :=
  _root_.Papers.arxiv_2609_14782.cbcSingleDecrypt_cbcSingleEncrypt
    (k.decryptBlock_encryptBlock hq) c₀ c₁

/-- CBC encryption for `Matrix.IteratedTensorKey` equals CBC encryption computed via
`Matrix.fastTensorSeq`. -/
theorem IteratedTensorKey.cbcEncrypt_eq_fastTensorSeq {q n : ℕ} (k : IteratedTensorKey q n)
    (hq : 2 ≤ q) (c₀ : (Fin n → Fin q) → ZMod 256) (cs : List ((Fin n → Fin q) → ZMod 256)) :
    cbcEncrypt (k.encryptBlock hq) c₀ cs =
      cbcEncrypt (fun x w ↦ fastTensorSeq (k.factorMatrix hq) x n (w ∘ Fin.rev)) c₀ cs := by
  have henc : k.encryptBlock hq =
      fun x w ↦ fastTensorSeq (k.factorMatrix hq) x n (w ∘ Fin.rev) := by
    ext x w
    exact k.encryptBlock_eq_fastTensorSeq_reverse hq x w
  rw [henc]

/-- CBC decryption for `Matrix.IteratedTensorKey` equals CBC decryption computed via
`Matrix.fastTensorSeq`. -/
theorem IteratedTensorKey.cbcDecrypt_eq_fastTensorSeq {q n : ℕ} (k : IteratedTensorKey q n)
    (hq : 2 ≤ q) (es : List ((Fin n → Fin q) → ZMod 256)) :
    cbcDecrypt (k.decryptBlock hq) es =
      cbcDecrypt (fun y w ↦ fastTensorSeq (fun j ↦ (k.factorMatrix hq j)ᵀ) y n (w ∘ Fin.rev))
        es := by
  have hdec : k.decryptBlock hq =
      fun y w ↦ fastTensorSeq (fun j ↦ (k.factorMatrix hq j)ᵀ) y n (w ∘ Fin.rev) := by
    ext y w
    exact k.decryptBlock_eq_fastTensorSeq_reverse hq y w
  rw [hdec]

private lemma adm_fin2 {a b : ZMod 256} (hmod : (a.val ^ 2 + b.val ^ 2) % 4 = 1) :
    IsAdmissibleByteVec ![a, b] := by
  rw [isAdmissibleByteVec_iff, Fin.sum_univ_two]
  simpa using hmod

private lemma adm_fin3 {a b c : ZMod 256} (hmod : (a.val ^ 2 + b.val ^ 2 + c.val ^ 2) % 4 = 1) :
    IsAdmissibleByteVec ![a, b, c] := by
  rw [isAdmissibleByteVec_iff, Fin.sum_univ_three]
  simpa [add_assoc] using hmod

/-- Concrete non-degenerate `(q = 4, n = 2)` key over `ZMod 256` using distinct admissible
vectors `![1, 2, 2]` and `![3, 2, 4]`. -/
def example1Key : TensorKey 4 2 where
  signs := ![true, false]
  bytes := ![![1, 2, 2], ![3, 2, 4]]
  admissible j := by
    fin_cases j
    · exact adm_fin3 (by decide)
    · exact adm_fin3 (by decide)

/-- Non-degenerate verification, block roundtrip, CBC inversion, and exact parameters for
`Matrix.example1Key` (`q = 4`, `n = 2`, block size `16`, key length `50` bits, brute-force work
`3^2 * 2^172`, `16 * m` CBC chaining additions, `96 * (m + 1) + 16 * m` total additions, and
`128 * (m + 1) ≠ 32 * (m + 1)` byte multiplications). -/
theorem example1_params (m : ℕ) (c₀ : (Fin 2 → Fin 4) → ZMod 256)
    (cs : List ((Fin 2 → Fin 4) → ZMod 256)) :
    (∀ j : Fin 2, example1Key.factorMatrix (by decide) j ∈ orthogonalGroup (Fin 4) (ZMod 256)) ∧
      cbcDecrypt (example1Key.decryptBlock (by decide))
          (cbcEncrypt (example1Key.encryptBlock (by decide)) c₀ cs) = some (c₀, cs) ∧
      Fintype.card (Fin 2 → Fin 4) = 16 ∧
      keyBitLength 4 2 = 50 ∧
      Fintype.card (TensorKey 4 2) * 256 ^ Fintype.card (Fin 2 → Fin 4) = 3 ^ 2 * 2 ^ 172 ∧
      cbcChainingAddCount 4 2 m = 16 * m ∧
      cbcTotalAddCount 4 2 m = 96 * (m + 1) + 16 * m ∧
      cbcMulCount 4 2 m = 128 * (m + 1) ∧
      cbcMulCount 4 2 m ≠ 32 * (m + 1) := by
  refine ⟨example1Key.factorMatrix_mem_orthogonalGroup (by decide),
    example1Key.cbcDecrypt_cbcEncrypt (by decide) c₀ cs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · rw [keyBitLength_def]
  · rw [card_tensorKey (by decide), admissibleByteCount_four]
    simp only [Fintype.card_fun, Fintype.card_fin]
    have h16 : (4 : ℕ) ^ 2 = 16 := by norm_num
    have h256 : (256 : ℕ) = 2 ^ 8 := by norm_num
    rw [h16, h256, show 2 * (3 * 2 ^ 21) = 3 * 2 ^ 22 by ring, mul_pow, ← pow_mul, ← pow_mul,
      mul_assoc, ← pow_add, show 22 * 2 + 8 * 16 = 172 by norm_num]
  · rw [cbcChainingAddCount_def]; ring
  · rw [cbcTotalAddCount_def, ftpAddCount_def, cbcChainingAddCount_def]; ring
  · rw [cbcMulCount_def, ftpMulCount_def]; ring
  · rw [cbcMulCount_def, ftpMulCount_def, show 2 * 4 ^ (2 + 1) = 128 by norm_num]
    omega

/-- Concrete non-degenerate `(q = 4, n = 2)` iterated-completion key over `ZMod 256` using outer
`![1, 2, 2]`, `![3, 2, 4]` and inner `![1, 2]`, `![3, 2]`. -/
def example2Key : IteratedTensorKey 4 2 where
  outerSigns := ![true, false]
  outerBytes := ![![1, 2, 2], ![3, 2, 4]]
  outerAdmissible j := by
    fin_cases j
    · exact adm_fin3 (by decide)
    · exact adm_fin3 (by decide)
  innerSigns := ![true, false]
  innerBytes := ![![1, 2], ![3, 2]]
  innerAdmissible j := by
    fin_cases j
    · exact adm_fin2 (by decide)
    · exact adm_fin2 (by decide)

/-- Non-degenerate verification, block roundtrip, CBC inversion, and exact parameters for
`Matrix.example2Key` (`q = 4`, `n = 2`, block size `16`, key length `84` bits, and brute-force
work `(4 * ν(3) * ν(4))^2 * 256^16 = 3^2 * 2^204`). -/
theorem example2_params (c₀ : (Fin 2 → Fin 4) → ZMod 256)
    (cs : List ((Fin 2 → Fin 4) → ZMod 256)) :
    (∀ j : Fin 2, example2Key.innerMatrix (by decide) j ∈ orthogonalGroup (Fin 3) (ZMod 256)) ∧
      (∀ j : Fin 2, example2Key.factorMatrix (by decide) j ∈ orthogonalGroup (Fin 4) (ZMod 256)) ∧
      cbcDecrypt (example2Key.decryptBlock (by decide))
          (cbcEncrypt (example2Key.encryptBlock (by decide)) c₀ cs) = some (c₀, cs) ∧
      Fintype.card (Fin 2 → Fin 4) = 16 ∧
      iteratedKeyBitLength 4 2 = 84 ∧
      Fintype.card (IteratedTensorKey 4 2) * 256 ^ Fintype.card (Fin 2 → Fin 4) =
        3 ^ 2 * 2 ^ 204 := by
  refine ⟨example2Key.innerMatrix_mem_orthogonalGroup (by decide),
    example2Key.factorMatrix_mem_orthogonalGroup (by decide),
    example2Key.cbcDecrypt_cbcEncrypt (by decide) c₀ cs, ?_, ?_, ?_⟩
  · simp
  · rw [iteratedKeyBitLength_def]
  · rw [card_iteratedTensorKey (by decide), show (4 - 1 : ℕ) = 3 by rfl,
      admissibleByteCount_three, admissibleByteCount_four]
    simp only [Fintype.card_fun, Fintype.card_fin]
    have h16 : (4 : ℕ) ^ 2 = 16 := by norm_num
    have h256 : (256 : ℕ) = 2 ^ 8 := by norm_num
    have hbase : 4 * 2 ^ 15 * (3 * 2 ^ 21) = 3 * 2 ^ 38 := by norm_num
    rw [h16, h256, hbase, mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add,
      show 38 * 2 + 8 * 16 = 204 by norm_num]

/-- Concrete non-degenerate `(q = 4, n = 3)` key over `ZMod 256` using three admissible vectors
`![1, 2, 2]`, `![3, 2, 4]`, and `![3, 4, 2]`. -/
def example3Key : TensorKey 4 3 where
  signs := ![true, false, true]
  bytes := ![![1, 2, 2], ![3, 2, 4], ![3, 4, 2]]
  admissible j := by
    fin_cases j
    · exact adm_fin3 (by decide)
    · exact adm_fin3 (by decide)
    · exact adm_fin3 (by decide)

/-- Non-degenerate verification, block roundtrip, CBC inversion, and exact parameters for
`Matrix.example3Key` (`q = 4`, `n = 3`, block size `64`, key length `75` bits, brute-force work
`3^3 * 2^578`, `64 * m` CBC chaining additions, `576 * (m + 1) + 64 * m` total additions, and
`768 * (m + 1) ≠ 192 * (m + 1)` byte multiplications). -/
theorem example3_params (m : ℕ) (c₀ : (Fin 3 → Fin 4) → ZMod 256)
    (cs : List ((Fin 3 → Fin 4) → ZMod 256)) :
    (∀ j : Fin 3, example3Key.factorMatrix (by decide) j ∈ orthogonalGroup (Fin 4) (ZMod 256)) ∧
      cbcDecrypt (example3Key.decryptBlock (by decide))
          (cbcEncrypt (example3Key.encryptBlock (by decide)) c₀ cs) = some (c₀, cs) ∧
      Fintype.card (Fin 3 → Fin 4) = 64 ∧
      keyBitLength 4 3 = 75 ∧
      Fintype.card (TensorKey 4 3) * 256 ^ Fintype.card (Fin 3 → Fin 4) = 3 ^ 3 * 2 ^ 578 ∧
      cbcChainingAddCount 4 3 m = 64 * m ∧
      cbcTotalAddCount 4 3 m = 576 * (m + 1) + 64 * m ∧
      cbcMulCount 4 3 m = 768 * (m + 1) ∧
      cbcMulCount 4 3 m ≠ 192 * (m + 1) := by
  refine ⟨example3Key.factorMatrix_mem_orthogonalGroup (by decide),
    example3Key.cbcDecrypt_cbcEncrypt (by decide) c₀ cs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · rw [keyBitLength_def]
  · rw [card_tensorKey (by decide), admissibleByteCount_four]
    simp only [Fintype.card_fun, Fintype.card_fin]
    have h64 : (4 : ℕ) ^ 3 = 64 := by norm_num
    have h256 : (256 : ℕ) = 2 ^ 8 := by norm_num
    rw [h64, h256, show 2 * (3 * 2 ^ 21) = 3 * 2 ^ 22 by ring, mul_pow, ← pow_mul, ← pow_mul,
      mul_assoc, ← pow_add, show 22 * 3 + 8 * 64 = 578 by norm_num]
  · rw [cbcChainingAddCount_def]; ring
  · rw [cbcTotalAddCount_def, ftpAddCount_def, cbcChainingAddCount_def]; ring
  · rw [cbcMulCount_def, ftpMulCount_def]; ring
  · rw [cbcMulCount_def, ftpMulCount_def, show 3 * 4 ^ (3 + 1) = 768 by norm_num]
    omega

end CBCAndExamples

end Papers.arxiv_2609_14782
