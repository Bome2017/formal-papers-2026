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

public import Papers.arxiv_2609_14782.FastTensorProduct
public import Papers.arxiv_2609_14782.ByteOrthogonal

/-!
# Symmetric Tensor-Product Cryptosystem Definitions and CBC Mode

Definitions for the ring-valued orthogonal tensor-product symmetric cryptosystems over
`ZMod 256` from Jacques Peyrière, *Fast Tensor Transforms and Ring-Valued Orthogonal Matrices:
An Application to Cryptography* (`tensors_cryptosystem.tex`,
Section 4, lines 334–465).

## Main declarations

* `Matrix.TensorKey`, `Matrix.tensorKeyEquiv`, `Matrix.instFintypeTensorKey`:
  key type `(signs, bytes)` of signs `Fin n → Bool` and admissible byte vectors
  `Fin n → (Fin (q - 1) → ZMod 256)`, together with its canonical `Fintype` structure.
* `Matrix.keyBitLength`, `Matrix.TensorKey.factorMatrix`, `Matrix.TensorKey.cipherMatrix`,
  `Matrix.TensorKey.encryptBlock`, `Matrix.TensorKey.decryptBlock`:
  key bit-length `n * (8 * q - 7)`, factor matrices `R₁, …, R_n`, tensor cipher matrix
  `R₁ ⊗ ⋯ ⊗ R_n`, and block encryption/decryption over `(Fin n → Fin q) → ZMod 256`.
* `Matrix.IteratedTensorKey`, `Matrix.iteratedTensorKeyEquiv`,
  `Matrix.instFintypeIteratedTensorKey`, `Matrix.iteratedKeyBitLength`,
  `Matrix.IteratedTensorKey.factorMatrix`, `Matrix.IteratedTensorKey.cipherMatrix`,
  `Matrix.IteratedTensorKey.encryptBlock`, `Matrix.IteratedTensorKey.decryptBlock`:
  two-level iterated completion key space (`n * (8 * q - 7) + n * (8 * (q - 1) - 7)` bits)
  and corresponding block cipher over `ZMod 256`.
* `Matrix.cbcEncryptAux`, `Matrix.cbcEncrypt`, `Matrix.cbcDecryptAux`, `Matrix.cbcDecrypt`,
  `Matrix.cbcSingleEncrypt`, `Matrix.cbcSingleDecrypt`, `Matrix.cbcChainingAddCount`,
  `Matrix.cbcMulCount`, `Matrix.cbcTotalAddCount`:
  cipher-block-chaining (CBC) multi-block and shared-IV single-block modes together with exact
  per-message operation counts.

## Source correspondence

* Section 4.1 (`lines 336–416`): `Matrix.TensorKey`, `Matrix.keyBitLength`,
  `Matrix.TensorKey.factorMatrix`, `Matrix.TensorKey.cipherMatrix`,
  `Matrix.TensorKey.encryptBlock`, `Matrix.TensorKey.decryptBlock`.
* Section 4.2 (`lines 418–465`): `Matrix.cbcEncrypt`, `Matrix.cbcDecrypt`,
  `Matrix.cbcSingleEncrypt`, `Matrix.cbcSingleDecrypt`, `Matrix.IteratedTensorKey`, and
  `Matrix.cbcChainingAddCount` / `Matrix.cbcMulCount` / `Matrix.cbcTotalAddCount`.

-/

@[expose] public section

namespace Papers.arxiv_2609_14782

open Matrix

/-! ### 1. First cryptosystem keys and block cipher -/

section FirstCryptosystem

/-- Secret key for the `n`-factor, dimension-`q` tensor-product cryptosystem over `ZMod 256`:
for each tensor factor `j : Fin n`, a sign bit `signs j : Bool` (encoding `ε_j = ±1`) and an
admissible byte vector `bytes j : Fin (q - 1) → ZMod 256`. -/
@[ext]
structure TensorKey (q n : ℕ) where
  /-- Sign bit `ε_j ∈ {0, 1}` selecting `+1` or `-1` in the `j`-th orthogonal matrix. -/
  signs : Fin n → Bool
  /-- Parameter vector `(b₁^j, …, b_{q-1}^j) : Fin (q - 1) → ZMod 256` for the `j`-th factor. -/
  bytes : Fin n → (Fin (q - 1) → ZMod 256)
  /-- Admissibility condition `∑ i, (b_i^j).val ^ 2 ≡ 1 [MOD 4]` for every factor `j`. -/
  admissible : ∀ j : Fin n, IsAdmissibleByteVec (bytes j)

/-- Key bit length `n * (8 * q - 7)` for `n` orthogonal `q × q` matrices over `ZMod 256`. -/
def keyBitLength (q n : ℕ) : ℕ := n * (8 * q - 7)

/-- Definitional expansion of `Matrix.keyBitLength`. -/
theorem keyBitLength_def (q n : ℕ) : keyBitLength q n = n * (8 * q - 7) := rfl

@[simp, grind =]
theorem keyBitLength_zero_right (q : ℕ) : keyBitLength q 0 = 0 := by
  simp [keyBitLength_def]

/-- For `1 ≤ q`, `Matrix.keyBitLength q n` splits as `n * (1 + 8 * (q - 1))` (one sign bit plus
`q - 1` bytes per factor). -/
theorem keyBitLength_eq_mul_one_add {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    keyBitLength q n = n * (1 + 8 * (q - 1)) := by
  rw [keyBitLength_def]
  congr 1
  omega

/-- Canonical equivalence between `TensorKey q n` and
`Fin n → Bool × {b : Fin (q - 1) → ZMod 256 // IsAdmissibleByteVec b}`. -/
def tensorKeyEquiv (q n : ℕ) :
    TensorKey q n ≃ (Fin n → Bool × {b : Fin (q - 1) → ZMod 256 // IsAdmissibleByteVec b}) where
  toFun k j := (k.signs j, ⟨k.bytes j, k.admissible j⟩)
  invFun f :=
    { signs := fun j ↦ (f j).1
      bytes := fun j ↦ (f j).2.1
      admissible := fun j ↦ (f j).2.2 }
  left_inv k := by ext j <;> rfl
  right_inv f := rfl

/-- Definitional expansion of `Matrix.tensorKeyEquiv`. -/
theorem tensorKeyEquiv_def (q n : ℕ) : tensorKeyEquiv q n =
    { toFun := fun k j ↦ (k.signs j, ⟨k.bytes j, k.admissible j⟩)
      invFun := fun f ↦
        { signs := fun j ↦ (f j).1
          bytes := fun j ↦ (f j).2.1
          admissible := fun j ↦ (f j).2.2 }
      left_inv := fun k ↦ by ext j <;> rfl
      right_inv := fun _ ↦ rfl } := rfl

@[simp, grind =]
theorem tensorKeyEquiv_apply {q n : ℕ} (k : TensorKey q n) (j : Fin n) :
    tensorKeyEquiv q n k j = (k.signs j, ⟨k.bytes j, k.admissible j⟩) := rfl

@[simp, grind =]
theorem tensorKeyEquiv_symm_apply_signs {q n : ℕ}
    (f : Fin n → Bool × {b : Fin (q - 1) → ZMod 256 // IsAdmissibleByteVec b}) (j : Fin n) :
    ((tensorKeyEquiv q n).symm f).signs j = (f j).1 := rfl

@[simp, grind =]
theorem tensorKeyEquiv_symm_apply_bytes {q n : ℕ}
    (f : Fin n → Bool × {b : Fin (q - 1) → ZMod 256 // IsAdmissibleByteVec b}) (j : Fin n) :
    ((tensorKeyEquiv q n).symm f).bytes j = (f j).2.1 := rfl

/-- Canonical `Fintype` instance on `Matrix.TensorKey q n`. -/
instance instFintypeTensorKey (q n : ℕ) : Fintype (TensorKey q n) :=
  Fintype.ofEquiv _ (tensorKeyEquiv q n).symm

/-- The `j`-th `q × q` orthogonal factor matrix `R_j` over `ZMod 256` associated to
`k : TensorKey q n` (`1 ≤ q`). -/
noncomputable def TensorKey.factorMatrix {q n : ℕ} (k : TensorKey q n) (hq : 1 ≤ q)
    (j : Fin n) : Matrix (Fin q) (Fin q) (ZMod 256) :=
  (byteOrthogonalMatrix (k.bytes j) (if k.signs j then 1 else -1)).reindex
    (finCongr (Nat.sub_add_cancel hq)) (finCongr (Nat.sub_add_cancel hq))

/-- Definitional expansion of `Matrix.TensorKey.factorMatrix`. -/
theorem TensorKey.factorMatrix_def {q n : ℕ} (k : TensorKey q n) (hq : 1 ≤ q) (j : Fin n) :
    k.factorMatrix hq j =
      (byteOrthogonalMatrix (k.bytes j) (if k.signs j then 1 else -1)).reindex
        (finCongr (Nat.sub_add_cancel hq)) (finCongr (Nat.sub_add_cancel hq)) := rfl

@[simp, grind =]
theorem TensorKey.factorMatrix_apply {q n : ℕ} (k : TensorKey q n) (hq : 1 ≤ q) (j : Fin n)
    (u v : Fin q) :
    k.factorMatrix hq j u v =
      byteOrthogonalMatrix (k.bytes j) (if k.signs j then 1 else -1)
        ((finCongr (Nat.sub_add_cancel hq)).symm u)
        ((finCongr (Nat.sub_add_cancel hq)).symm v) := rfl

/-- Tensor product cipher matrix `R = R₁ ⊗ ⋯ ⊗ R_n` associated to `k : TensorKey q n`. -/
noncomputable def TensorKey.cipherMatrix {q n : ℕ} (k : TensorKey q n) (hq : 1 ≤ q) :
    Matrix (Fin n → Fin q) (Fin n → Fin q) (ZMod 256) :=
  tensorProductMatrix (k.factorMatrix hq)

/-- Definitional expansion of `Matrix.TensorKey.cipherMatrix`. -/
theorem TensorKey.cipherMatrix_def {q n : ℕ} (k : TensorKey q n) (hq : 1 ≤ q) :
    k.cipherMatrix hq = tensorProductMatrix (k.factorMatrix hq) := rfl

@[simp, grind =]
theorem TensorKey.cipherMatrix_apply {q n : ℕ} (k : TensorKey q n) (hq : 1 ≤ q)
    (u v : Fin n → Fin q) :
    k.cipherMatrix hq u v = ∏ j : Fin n, k.factorMatrix hq j (u j) (v j) := by
  rw [cipherMatrix_def, tensorProductMatrix_apply]

/-- Encrypts a plaintext block `x : (Fin n → Fin q) → ZMod 256` by applying `k.cipherMatrix hq`. -/
noncomputable def TensorKey.encryptBlock {q n : ℕ} (k : TensorKey q n) (hq : 1 ≤ q)
    (x : (Fin n → Fin q) → ZMod 256) : (Fin n → Fin q) → ZMod 256 :=
  k.cipherMatrix hq *ᵥ x

/-- Definitional expansion of `Matrix.TensorKey.encryptBlock`. -/
theorem TensorKey.encryptBlock_def {q n : ℕ} (k : TensorKey q n) (hq : 1 ≤ q)
    (x : (Fin n → Fin q) → ZMod 256) :
    k.encryptBlock hq x = k.cipherMatrix hq *ᵥ x := rfl

@[simp, grind =]
theorem TensorKey.encryptBlock_apply {q n : ℕ} (k : TensorKey q n) (hq : 1 ≤ q)
    (x : (Fin n → Fin q) → ZMod 256) (u : Fin n → Fin q) :
    k.encryptBlock hq x u = ∑ v : Fin n → Fin q, k.cipherMatrix hq u v * x v := rfl

/-- Decrypts a ciphertext block `y : (Fin n → Fin q) → ZMod 256` by applying
`(k.cipherMatrix hq)ᵀ`. -/
noncomputable def TensorKey.decryptBlock {q n : ℕ} (k : TensorKey q n) (hq : 1 ≤ q)
    (y : (Fin n → Fin q) → ZMod 256) : (Fin n → Fin q) → ZMod 256 :=
  (k.cipherMatrix hq)ᵀ *ᵥ y

/-- Definitional expansion of `Matrix.TensorKey.decryptBlock`. -/
theorem TensorKey.decryptBlock_def {q n : ℕ} (k : TensorKey q n) (hq : 1 ≤ q)
    (y : (Fin n → Fin q) → ZMod 256) :
    k.decryptBlock hq y = (k.cipherMatrix hq)ᵀ *ᵥ y := rfl

@[simp, grind =]
theorem TensorKey.decryptBlock_apply {q n : ℕ} (k : TensorKey q n) (hq : 1 ≤ q)
    (y : (Fin n → Fin q) → ZMod 256) (u : Fin n → Fin q) :
    k.decryptBlock hq y u = ∑ v : Fin n → Fin q, k.cipherMatrix hq v u * y v := rfl

end FirstCryptosystem

/-! ### 2. Iterated completion keys and block cipher -/

section IteratedCryptosystem

/-- Secret key for the iterated-completion tensor-product cryptosystem over `ZMod 256`: each
`q × q` factor matrix is constructed via `Matrix.iteratedCompletion` from an outer pair
`(outerSigns j, outerBytes j)` of dimension `q` and an inner pair `(innerSigns j, innerBytes j)`
of dimension `q - 1`. -/
@[ext]
structure IteratedTensorKey (q n : ℕ) where
  /-- Outer sign bit selecting `+1` or `-1` in `Matrix.iteratedCompletion`. -/
  outerSigns : Fin n → Bool
  /-- Outer admissible byte vector `(b₁^j, …, b_{q-1}^j)` determining the first row. -/
  outerBytes : Fin n → (Fin (q - 1) → ZMod 256)
  /-- Admissibility of every outer byte vector `outerBytes j`. -/
  outerAdmissible : ∀ j : Fin n, IsAdmissibleByteVec (outerBytes j)
  /-- Inner sign bit selecting `+1` or `-1` for the `(q - 1) × (q - 1)` inner factor `M_j`. -/
  innerSigns : Fin n → Bool
  /-- Inner admissible byte vector determining the `(q - 1) × (q - 1)` inner matrix `M_j`. -/
  innerBytes : Fin n → (Fin (q - 2) → ZMod 256)
  /-- Admissibility of every inner byte vector `innerBytes j`. -/
  innerAdmissible : ∀ j : Fin n, IsAdmissibleByteVec (innerBytes j)

/-- Key bit length `n * (8 * q - 7) + n * (8 * (q - 1) - 7)` for the two-level iterated
completion cryptosystem. -/
def iteratedKeyBitLength (q n : ℕ) : ℕ :=
  n * (8 * q - 7) + n * (8 * (q - 1) - 7)

/-- Definitional expansion of `Matrix.iteratedKeyBitLength`. -/
theorem iteratedKeyBitLength_def (q n : ℕ) :
    iteratedKeyBitLength q n = n * (8 * q - 7) + n * (8 * (q - 1) - 7) := rfl

@[simp, grind =]
theorem iteratedKeyBitLength_zero_right (q : ℕ) : iteratedKeyBitLength q 0 = 0 := by
  simp [iteratedKeyBitLength_def]

/-- Canonical equivalence between `IteratedTensorKey q n` and functions on `Fin n` taking values
in outer/inner admissible pairs. -/
def iteratedTensorKeyEquiv (q n : ℕ) :
    IteratedTensorKey q n ≃
      (Fin n →
        (Bool × {b : Fin (q - 1) → ZMod 256 // IsAdmissibleByteVec b}) ×
          (Bool × {b : Fin (q - 2) → ZMod 256 // IsAdmissibleByteVec b})) where
  toFun k j := ((k.outerSigns j, ⟨k.outerBytes j, k.outerAdmissible j⟩),
    (k.innerSigns j, ⟨k.innerBytes j, k.innerAdmissible j⟩))
  invFun f :=
    { outerSigns := fun j ↦ (f j).1.1
      outerBytes := fun j ↦ (f j).1.2.1
      outerAdmissible := fun j ↦ (f j).1.2.2
      innerSigns := fun j ↦ (f j).2.1
      innerBytes := fun j ↦ (f j).2.2.1
      innerAdmissible := fun j ↦ (f j).2.2.2 }
  left_inv k := by ext j <;> rfl
  right_inv f := rfl

/-- Definitional expansion of `Matrix.iteratedTensorKeyEquiv`. -/
theorem iteratedTensorKeyEquiv_def (q n : ℕ) : iteratedTensorKeyEquiv q n =
    { toFun := fun k j ↦ ((k.outerSigns j, ⟨k.outerBytes j, k.outerAdmissible j⟩),
        (k.innerSigns j, ⟨k.innerBytes j, k.innerAdmissible j⟩))
      invFun := fun f ↦
        { outerSigns := fun j ↦ (f j).1.1
          outerBytes := fun j ↦ (f j).1.2.1
          outerAdmissible := fun j ↦ (f j).1.2.2
          innerSigns := fun j ↦ (f j).2.1
          innerBytes := fun j ↦ (f j).2.2.1
          innerAdmissible := fun j ↦ (f j).2.2.2 }
      left_inv := fun k ↦ by ext j <;> rfl
      right_inv := fun _ ↦ rfl } := rfl

@[simp, grind =]
theorem iteratedTensorKeyEquiv_apply {q n : ℕ} (k : IteratedTensorKey q n) (j : Fin n) :
    iteratedTensorKeyEquiv q n k j =
      ((k.outerSigns j, ⟨k.outerBytes j, k.outerAdmissible j⟩),
        (k.innerSigns j, ⟨k.innerBytes j, k.innerAdmissible j⟩)) := rfl

@[simp, grind =]
theorem iteratedTensorKeyEquiv_symm_apply_outerSigns {q n : ℕ}
    (f : Fin n →
      (Bool × {b : Fin (q - 1) → ZMod 256 // IsAdmissibleByteVec b}) ×
        (Bool × {b : Fin (q - 2) → ZMod 256 // IsAdmissibleByteVec b})) (j : Fin n) :
    ((iteratedTensorKeyEquiv q n).symm f).outerSigns j = (f j).1.1 := rfl

@[simp, grind =]
theorem iteratedTensorKeyEquiv_symm_apply_outerBytes {q n : ℕ}
    (f : Fin n →
      (Bool × {b : Fin (q - 1) → ZMod 256 // IsAdmissibleByteVec b}) ×
        (Bool × {b : Fin (q - 2) → ZMod 256 // IsAdmissibleByteVec b})) (j : Fin n) :
    ((iteratedTensorKeyEquiv q n).symm f).outerBytes j = (f j).1.2.1 := rfl

@[simp, grind =]
theorem iteratedTensorKeyEquiv_symm_apply_innerSigns {q n : ℕ}
    (f : Fin n →
      (Bool × {b : Fin (q - 1) → ZMod 256 // IsAdmissibleByteVec b}) ×
        (Bool × {b : Fin (q - 2) → ZMod 256 // IsAdmissibleByteVec b})) (j : Fin n) :
    ((iteratedTensorKeyEquiv q n).symm f).innerSigns j = (f j).2.1 := rfl

@[simp, grind =]
theorem iteratedTensorKeyEquiv_symm_apply_innerBytes {q n : ℕ}
    (f : Fin n →
      (Bool × {b : Fin (q - 1) → ZMod 256 // IsAdmissibleByteVec b}) ×
        (Bool × {b : Fin (q - 2) → ZMod 256 // IsAdmissibleByteVec b}))
    (j : Fin n) :
    ((iteratedTensorKeyEquiv q n).symm f).innerBytes j = (f j).2.2.1 := rfl

/-- Canonical `Fintype` instance on `Matrix.IteratedTensorKey q n`. -/
instance instFintypeIteratedTensorKey (q n : ℕ) : Fintype (IteratedTensorKey q n) :=
  Fintype.ofEquiv _ (iteratedTensorKeyEquiv q n).symm

/-- Inner `(q - 1) × (q - 1)` orthogonal matrix `M_j` constructed from
`(innerSigns j, innerBytes j)` for `2 ≤ q`. -/
noncomputable def IteratedTensorKey.innerMatrix {q n : ℕ} (k : IteratedTensorKey q n)
    (hq : 2 ≤ q) (j : Fin n) : Matrix (Fin (q - 1)) (Fin (q - 1)) (ZMod 256) :=
  (byteOrthogonalMatrix (k.innerBytes j) (if k.innerSigns j then 1 else -1)).reindex
    (finCongr (show q - 2 + 1 = q - 1 by omega))
    (finCongr (show q - 2 + 1 = q - 1 by omega))

/-- Definitional expansion of `Matrix.IteratedTensorKey.innerMatrix`. -/
theorem IteratedTensorKey.innerMatrix_def {q n : ℕ} (k : IteratedTensorKey q n) (hq : 2 ≤ q)
    (j : Fin n) :
    k.innerMatrix hq j =
      (byteOrthogonalMatrix (k.innerBytes j) (if k.innerSigns j then 1 else -1)).reindex
        (finCongr (show q - 2 + 1 = q - 1 by omega))
        (finCongr (show q - 2 + 1 = q - 1 by omega)) := rfl

/-- The `j`-th `q × q` orthogonal factor matrix determined by `k : IteratedTensorKey q n` via
`Matrix.iteratedCompletion` (`2 ≤ q`). -/
noncomputable def IteratedTensorKey.factorMatrix {q n : ℕ} (k : IteratedTensorKey q n)
    (hq : 2 ≤ q) (j : Fin n) : Matrix (Fin q) (Fin q) (ZMod 256) :=
  (iteratedCompletion (k.innerMatrix hq j) (if k.outerSigns j then 1 else -1)
    (byteStereoA0 (k.outerBytes j)) (byteStereoVec (k.outerBytes j))).reindex
    (finCongr (show q - 1 + 1 = q by omega))
    (finCongr (show q - 1 + 1 = q by omega))

/-- Definitional expansion of `Matrix.IteratedTensorKey.factorMatrix`. -/
theorem IteratedTensorKey.factorMatrix_def {q n : ℕ} (k : IteratedTensorKey q n) (hq : 2 ≤ q)
    (j : Fin n) :
    k.factorMatrix hq j =
      (iteratedCompletion (k.innerMatrix hq j) (if k.outerSigns j then 1 else -1)
        (byteStereoA0 (k.outerBytes j)) (byteStereoVec (k.outerBytes j))).reindex
        (finCongr (show q - 1 + 1 = q by omega))
        (finCongr (show q - 1 + 1 = q by omega)) := rfl

@[simp, grind =]
theorem IteratedTensorKey.factorMatrix_apply {q n : ℕ} (k : IteratedTensorKey q n) (hq : 2 ≤ q)
    (j : Fin n) (u v : Fin q) :
    k.factorMatrix hq j u v =
      iteratedCompletion (k.innerMatrix hq j) (if k.outerSigns j then 1 else -1)
        (byteStereoA0 (k.outerBytes j)) (byteStereoVec (k.outerBytes j))
        ((finCongr (show q - 1 + 1 = q by omega)).symm u)
        ((finCongr (show q - 1 + 1 = q by omega)).symm v) := rfl

/-- Tensor product cipher matrix `R₁ ⊗ ⋯ ⊗ R_n` associated to `k : IteratedTensorKey q n`. -/
noncomputable def IteratedTensorKey.cipherMatrix {q n : ℕ} (k : IteratedTensorKey q n)
    (hq : 2 ≤ q) : Matrix (Fin n → Fin q) (Fin n → Fin q) (ZMod 256) :=
  tensorProductMatrix (k.factorMatrix hq)

/-- Definitional expansion of `Matrix.IteratedTensorKey.cipherMatrix`. -/
theorem IteratedTensorKey.cipherMatrix_def {q n : ℕ} (k : IteratedTensorKey q n) (hq : 2 ≤ q) :
    k.cipherMatrix hq = tensorProductMatrix (k.factorMatrix hq) := rfl

@[simp, grind =]
theorem IteratedTensorKey.cipherMatrix_apply {q n : ℕ} (k : IteratedTensorKey q n) (hq : 2 ≤ q)
    (u v : Fin n → Fin q) :
    k.cipherMatrix hq u v = ∏ j : Fin n, k.factorMatrix hq j (u j) (v j) := by
  rw [cipherMatrix_def, tensorProductMatrix_apply]

/-- Encrypts a plaintext block `x` using `k.cipherMatrix hq`. -/
noncomputable def IteratedTensorKey.encryptBlock {q n : ℕ} (k : IteratedTensorKey q n)
    (hq : 2 ≤ q) (x : (Fin n → Fin q) → ZMod 256) : (Fin n → Fin q) → ZMod 256 :=
  k.cipherMatrix hq *ᵥ x

/-- Definitional expansion of `Matrix.IteratedTensorKey.encryptBlock`. -/
theorem IteratedTensorKey.encryptBlock_def {q n : ℕ} (k : IteratedTensorKey q n) (hq : 2 ≤ q)
    (x : (Fin n → Fin q) → ZMod 256) :
    k.encryptBlock hq x = k.cipherMatrix hq *ᵥ x := rfl

@[simp, grind =]
theorem IteratedTensorKey.encryptBlock_apply {q n : ℕ} (k : IteratedTensorKey q n) (hq : 2 ≤ q)
    (x : (Fin n → Fin q) → ZMod 256) (u : Fin n → Fin q) :
    k.encryptBlock hq x u = ∑ v : Fin n → Fin q, k.cipherMatrix hq u v * x v := rfl

/-- Decrypts a ciphertext block `y` using `(k.cipherMatrix hq)ᵀ`. -/
noncomputable def IteratedTensorKey.decryptBlock {q n : ℕ} (k : IteratedTensorKey q n)
    (hq : 2 ≤ q) (y : (Fin n → Fin q) → ZMod 256) : (Fin n → Fin q) → ZMod 256 :=
  (k.cipherMatrix hq)ᵀ *ᵥ y

/-- Definitional expansion of `Matrix.IteratedTensorKey.decryptBlock`. -/
theorem IteratedTensorKey.decryptBlock_def {q n : ℕ} (k : IteratedTensorKey q n) (hq : 2 ≤ q)
    (y : (Fin n → Fin q) → ZMod 256) :
    k.decryptBlock hq y = (k.cipherMatrix hq)ᵀ *ᵥ y := rfl

@[simp, grind =]
theorem IteratedTensorKey.decryptBlock_apply {q n : ℕ} (k : IteratedTensorKey q n) (hq : 2 ≤ q)
    (y : (Fin n → Fin q) → ZMod 256) (u : Fin n → Fin q) :
    k.decryptBlock hq y u = ∑ v : Fin n → Fin q, k.cipherMatrix hq v u * y v := rfl

end IteratedCryptosystem

/-! ### 3. CBC mode and operation counts -/

section CBCMode

/-- Auxiliary CBC chaining loop computing `[enc (c₁ + prev), enc (c₂ + e₁), …]` from a previous
ciphertext block `prev` and remaining plaintext blocks. -/
def cbcEncryptAux {Block : Type*} [Add Block] (enc : Block → Block) (prev : Block) :
    List Block → List Block
  | [] => []
  | c :: cs =>
    let e := enc (c + prev)
    e :: cbcEncryptAux enc e cs

@[simp, grind =]
theorem cbcEncryptAux_nil {Block : Type*} [Add Block] (enc : Block → Block) (prev : Block) :
    cbcEncryptAux enc prev [] = [] := rfl

@[simp, grind =]
theorem cbcEncryptAux_cons {Block : Type*} [Add Block] (enc : Block → Block) (prev c : Block)
    (cs : List Block) :
    cbcEncryptAux enc prev (c :: cs) =
      enc (c + prev) :: cbcEncryptAux enc (enc (c + prev)) cs := rfl

@[simp, grind =]
theorem cbcEncryptAux_length {Block : Type*} [Add Block] (enc : Block → Block) (prev : Block)
    (cs : List Block) :
    (cbcEncryptAux enc prev cs).length = cs.length := by
  induction cs generalizing prev with
  | nil => simp
  | cons c cs ih => simp [ih]

/-- CBC encryption of plaintext blocks `cs` with initialization vector `c₀` and block cipher
`enc`: outputs `enc c₀ :: cbcEncryptAux enc (enc c₀) cs` (`cs.length + 1` blocks). -/
def cbcEncrypt {Block : Type*} [Add Block] (enc : Block → Block) (c₀ : Block)
    (cs : List Block) : List Block :=
  let e₀ := enc c₀
  e₀ :: cbcEncryptAux enc e₀ cs

/-- Definitional expansion of `Matrix.cbcEncrypt`. -/
theorem cbcEncrypt_def {Block : Type*} [Add Block] (enc : Block → Block) (c₀ : Block)
    (cs : List Block) :
    cbcEncrypt enc c₀ cs = enc c₀ :: cbcEncryptAux enc (enc c₀) cs := rfl

@[simp, grind =]
theorem cbcEncrypt_length {Block : Type*} [Add Block] (enc : Block → Block) (c₀ : Block)
    (cs : List Block) :
    (cbcEncrypt enc c₀ cs).length = cs.length + 1 := by
  simp [cbcEncrypt_def]

/-- Single-block CBC encryption produces the two blocks `[enc c₀, enc (c₁ + enc c₀)]`. -/
theorem cbcEncrypt_singleton {Block : Type*} [Add Block] (enc : Block → Block) (c₀ c₁ : Block) :
    cbcEncrypt enc c₀ [c₁] = [enc c₀, enc (c₁ + enc c₀)] := by
  simp [cbcEncrypt_def]

/-- Auxiliary CBC decryption loop computing `[dec e₁ - prev, dec e₂ - e₁, …]`. -/
def cbcDecryptAux {Block : Type*} [Sub Block] (dec : Block → Block) (prev : Block) :
    List Block → List Block
  | [] => []
  | e :: es => (dec e - prev) :: cbcDecryptAux dec e es

@[simp, grind =]
theorem cbcDecryptAux_nil {Block : Type*} [Sub Block] (dec : Block → Block) (prev : Block) :
    cbcDecryptAux dec prev [] = [] := rfl

@[simp, grind =]
theorem cbcDecryptAux_cons {Block : Type*} [Sub Block] (dec : Block → Block) (prev e : Block)
    (es : List Block) :
    cbcDecryptAux dec prev (e :: es) = (dec e - prev) :: cbcDecryptAux dec e es := rfl

@[simp, grind =]
theorem cbcDecryptAux_length {Block : Type*} [Sub Block] (dec : Block → Block) (prev : Block)
    (es : List Block) :
    (cbcDecryptAux dec prev es).length = es.length := by
  induction es generalizing prev with
  | nil => simp
  | cons e es ih => simp [ih]

/-- CBC decryption of a ciphertext block list `es`: on a nonempty list `e₀ :: tail`, returns
`some (dec e₀, cbcDecryptAux dec e₀ tail)`, and on `[]` returns `none`. -/
def cbcDecrypt {Block : Type*} [Sub Block] (dec : Block → Block) :
    List Block → Option (Block × List Block)
  | [] => none
  | e₀ :: tail => some (dec e₀, cbcDecryptAux dec e₀ tail)

@[simp, grind =]
theorem cbcDecrypt_nil {Block : Type*} [Sub Block] (dec : Block → Block) :
    cbcDecrypt dec [] = none := rfl

@[simp, grind =]
theorem cbcDecrypt_cons {Block : Type*} [Sub Block] (dec : Block → Block) (e₀ : Block)
    (tail : List Block) :
    cbcDecrypt dec (e₀ :: tail) = some (dec e₀, cbcDecryptAux dec e₀ tail) := rfl

/-- Single-block shared-IV CBC encryption: when `c₀` is part of the secret key, only
`enc (c₁ + enc c₀)` is transmitted. -/
def cbcSingleEncrypt {Block : Type*} [Add Block] (enc : Block → Block) (c₀ c₁ : Block) : Block :=
  enc (c₁ + enc c₀)

/-- Definitional expansion of `Matrix.cbcSingleEncrypt`. -/
theorem cbcSingleEncrypt_def {Block : Type*} [Add Block] (enc : Block → Block)
    (c₀ c₁ : Block) :
    cbcSingleEncrypt enc c₀ c₁ = enc (c₁ + enc c₀) := rfl

/-- Decryption for the single-block shared-IV CBC variant: `dec y - enc c₀`. -/
def cbcSingleDecrypt {Block : Type*} [Sub Block] (enc dec : Block → Block)
    (c₀ y : Block) : Block :=
  dec y - enc c₀

/-- Definitional expansion of `Matrix.cbcSingleDecrypt`. -/
theorem cbcSingleDecrypt_def {Block : Type*} [Sub Block] (enc dec : Block → Block)
    (c₀ y : Block) :
    cbcSingleDecrypt enc dec c₀ y = dec y - enc c₀ := rfl

/-- Exact number of inter-block byte additions modulo `256` during `m`-block CBC encryption or
decryption: `m * q ^ n`. -/
def cbcChainingAddCount (q n m : ℕ) : ℕ := m * q ^ n

/-- Definitional expansion of `Matrix.cbcChainingAddCount`. -/
theorem cbcChainingAddCount_def (q n m : ℕ) : cbcChainingAddCount q n m = m * q ^ n := rfl

@[simp, grind =]
theorem cbcChainingAddCount_zero_right (q n : ℕ) : cbcChainingAddCount q n 0 = 0 := by
  simp [cbcChainingAddCount_def]

/-- Exact number of byte multiplications during `m`-block CBC encryption or decryption via FTP:
`(m + 1) * ftpMulCount q n`. -/
def cbcMulCount (q n m : ℕ) : ℕ := (m + 1) * ftpMulCount q n

/-- Definitional expansion of `Matrix.cbcMulCount`. -/
theorem cbcMulCount_def (q n m : ℕ) : cbcMulCount q n m = (m + 1) * ftpMulCount q n := rfl

/-- Total number of byte additions during `m`-block CBC encryption or decryption when both the
`m + 1` FTP transforms and the `m` CBC block chaining additions are counted. -/
def cbcTotalAddCount (q n m : ℕ) : ℕ := (m + 1) * ftpAddCount q n + cbcChainingAddCount q n m

/-- Definitional expansion of `Matrix.cbcTotalAddCount`. -/
theorem cbcTotalAddCount_def (q n m : ℕ) :
    cbcTotalAddCount q n m = (m + 1) * ftpAddCount q n + cbcChainingAddCount q n m := rfl

end CBCMode

end Papers.arxiv_2609_14782
