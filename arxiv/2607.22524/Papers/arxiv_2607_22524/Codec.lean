module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junye Ji, "Machine-Checked Arithmetic Bit
   Complexity of the Kannan-Bachem Smith Normal Form in Lean 4", arXiv:2607.22524,
   https://arxiv.org/abs/2607.22524. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22524.BinarySize

import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Bits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Self-Delimiting Binary Codecs for Integers, Square Matrices, and Smith Outputs

Verified prefix-free binary codecs for Junye Ji, *Machine-Checked Arithmetic Bit Complexity of
the Kannan--Bachem Smith Normal Form in Lean 4* (`arXiv:2607.22524`), Sections 2.2--2.3 and
Section 7.

## Main definitions

* `frame`, `decodeFramePrefix`: pair framing (`0 ↦ 00`, `1 ↦ 11`, terminator `01`, rejecting `10`).
* `encodeNat`, `decodeNatBits`: canonical binary natural-number payload of length `Nat.size n`.
* `encodeInt`, `decodeIntPrefix`: canonical framed integer codec of exact length
  `2 * (integerBitLength z + 2)` rejecting negative zero.
* `matrixPayload`, `matrixBinarySize`, `encodeMatrix`, `decodeMatrixPrefix`: typed square-matrix
  codec (`eq:matrixlen`).
* `encodeOutput`, `decodeOutputPrefix`: five-matrix Smith output codec (`eq:outputcodec`).
* `matrixEncodingBound`, `outputEncodingBound`: closed length bounds `L_mat(n, b)` and
  `L_out(n, b)` (`eq:matrixencodingbound`, `eq:outputencodingbound`).

## Main results

* `encodeInt_length`, `decodeIntPayload_neg_zero`, `decodeIntPrefix_encodeInt_append`.
* `encodeMatrix_length`, `decodeMatrixPrefix_encodeMatrix_append`, `encodeMatrix_prefix_free`.
* `encodeOutput_length`, `decodeOutputPrefix_encodeOutput_append`, `encodeOutput_prefix_free`.
* `encodeMatrix_length_le`, `encodeOutput_length_le`.
* `polyBase_le_two_mul_matrixBinarySize_succ`: payload-size domination for polynomial closure.
-/

public section

namespace Papers.arxiv_2607_22524

/-! ### Pair framing -/

/-- Self-delimiting pair framing: `false ↦ [false, false]`, `true ↦ [true, true]`,
terminator `[false, true]` (Section 2.2). -/
def frame : List Bool → List Bool
  | [] => [false, true]
  | false :: rest => false :: false :: frame rest
  | true :: rest => true :: true :: frame rest

/-- Streaming prefix decoder for pair-framed bitstrings, rejecting `[true, false]`. -/
def decodeFramePrefix : List Bool → Option (List Bool × List Bool)
  | false :: false :: rest =>
      match decodeFramePrefix rest with
      | some (bs, tail) => some (false :: bs, tail)
      | none => none
  | true :: true :: rest =>
      match decodeFramePrefix rest with
      | some (bs, tail) => some (true :: bs, tail)
      | none => none
  | false :: true :: rest => some ([], rest)
  | _ => none

/-- Exact framed bit length: `(frame bs).length = 2 * bs.length + 2`. -/
theorem frame_length (bs : List Bool) : (frame bs).length = 2 * bs.length + 2 := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    cases b <;> simp [frame, ih] <;> omega

/-- Streaming round-trip for pair framing with an arbitrary suffix `t`. -/
theorem decodeFramePrefix_frame_append (bs t : List Bool) :
    decodeFramePrefix (frame bs ++ t) = some (bs, t) := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    cases b <;> simp [frame, decodeFramePrefix, ih]

/-- Pair framing rejects the forbidden `10` (`[true, false]`) prefix. -/
theorem decodeFramePrefix_rejects_one_zero (t : List Bool) :
    decodeFramePrefix (true :: false :: t) = none := by
  rfl

/-! ### Natural-number and canonical integer codecs -/

/-- Canonical LSB-first binary payload of a natural number `n` (`Nat.bits n`). -/
def encodeNat (n : ℕ) : List Bool :=
  n.bits

/-- Evaluate an LSB-first bit list to a natural number. -/
def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: rest => Nat.bit b (bitsToNat rest)

/-- Check that an LSB-first bit list is canonical (empty for `0`, or ending in `true`). -/
def isCanonicalNatBits : List Bool → Bool
  | [] => true
  | bs => bs.getLast? == some true

/-- Decode a canonical LSB-first natural-number bit payload. -/
def decodeNatBits (bs : List Bool) : Option ℕ :=
  if isCanonicalNatBits bs then some (bitsToNat bs) else none

/-- Length of `encodeNat n` equals `Nat.size n`. -/
theorem encodeNat_length (n : ℕ) : (encodeNat n).length = n.size :=
  Nat.size_eq_bits_len n

/-- `bitsToNat` is a left inverse to `Nat.bits`. -/
theorem bitsToNat_bits (n : ℕ) : bitsToNat n.bits = n := by
  induction n using Nat.binaryRec with
  | zero => simp [bitsToNat]
  | bit b k ih =>
    by_cases h : k = 0 ∧ b = false
    · rcases h with ⟨rfl, rfl⟩
      simp [bitsToNat]
    · have hn : k = 0 → b = true := by
        intro hk
        cases b with
        | true => rfl
        | false => exact absurd ⟨hk, rfl⟩ h
      rw [Nat.bits_append_bit k b hn, bitsToNat, ih]

/-- Nonzero naturals have nonempty canonical `Nat.bits` ending in `true`. -/
theorem bits_getLast_eq_some_true {n : ℕ} (hn : n ≠ 0) :
    n.bits.getLast? = some true := by
  induction n using Nat.binaryRec with
  | zero => exact absurd rfl hn
  | bit b k ih =>
    by_cases hk : k = 0
    · subst hk
      cases b with
      | false =>
        simp at hn
      | true =>
        have h1 : Nat.bit true 0 = 1 := rfl
        rw [h1, Nat.one_bits]
        rfl
    · have hne : k = 0 → b = true := fun h ↦ absurd h hk
      rw [Nat.bits_append_bit k b hne]
      have hkb : k.bits ≠ [] := by
        intro hnil
        have hsz : k.size = 0 := by rw [← Nat.size_eq_bits_len, hnil]; rfl
        exact hk (Nat.size_eq_zero.mp hsz)
      rw [List.getLast?_cons_of_ne_nil hkb]
      exact ih hk

/-- `encodeNat n` is always canonical. -/
theorem isCanonicalNatBits_encodeNat (n : ℕ) : isCanonicalNatBits (encodeNat n) = true := by
  unfold encodeNat isCanonicalNatBits
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hne : n.bits ≠ [] := by
      intro hnil
      have hsz : n.size = 0 := by rw [← Nat.size_eq_bits_len, hnil]; rfl
      exact hn (Nat.size_eq_zero.mp hsz)
    cases h : n.bits with
    | nil => exact absurd h hne
    | cons b rest =>
      have hlast : (b :: rest).getLast? = some true := by
        rw [← h]; exact bits_getLast_eq_some_true hn
      simp [hlast]

/-- Round-trip decoding for `encodeNat`. -/
theorem decodeNatBits_encodeNat (n : ℕ) : decodeNatBits (encodeNat n) = some n := by
  unfold decodeNatBits
  rw [isCanonicalNatBits_encodeNat]
  simp [encodeNat, bitsToNat_bits]

/-- Canonical integer payload: one sign/zero bit (`false` for `≥ 0`, `true` for `< 0`) followed
by the positive binary magnitude (Section 2.2). -/
def encodeIntPayload : ℤ → List Bool
  | Int.ofNat 0 => [false]
  | Int.ofNat (k + 1) => false :: (k + 1).bits
  | Int.negSucc k => true :: (k + 1).bits

/-- Framed self-delimiting integer atom `\enc_ℤ(z)` (Section 2.2). -/
def encodeInt (z : ℤ) : List Bool :=
  frame (encodeIntPayload z)

/-- Decode a canonical integer payload, rejecting negative zero (`[true]`). -/
def decodeIntPayload : List Bool → Option ℤ
  | [false] => some 0
  | false :: b :: rest =>
      if (b :: rest).getLast? == some true then
        some (Int.ofNat (bitsToNat (b :: rest)))
      else none
  | true :: b :: rest =>
      if (b :: rest).getLast? == some true then
        some (-(Int.ofNat (bitsToNat (b :: rest))))
      else none
  | _ => none

/-- Streaming prefix decoder for framed integer atoms. -/
def decodeIntPrefix (bs : List Bool) : Option (ℤ × List Bool) :=
  match decodeFramePrefix bs with
  | some (payload, tail) =>
      match decodeIntPayload payload with
      | some z => some (z, tail)
      | none => none
  | none => none

/-- Exact payload length of an integer: `1 + integerBitLength z`. -/
theorem encodeIntPayload_length (z : ℤ) :
    (encodeIntPayload z).length = integerBitLength z + 1 := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => simp [encodeIntPayload]
    | succ k =>
      simp only [encodeIntPayload, List.length_cons, Int.ofNat_eq_natCast, integerBitLength_natCast,
        Nat.size_eq_bits_len]
  | negSucc k =>
    simp only [encodeIntPayload, List.length_cons, integerBitLength_negSucc,
      Nat.size_eq_bits_len]

/-- Exact integer atom length (`eq:intatom`, `main.tex:174`):
`|\enc_ℤ(z)| = 2 * (integerBitLength z + 2)`. -/
theorem encodeInt_length (z : ℤ) :
    (encodeInt z).length = 2 * (integerBitLength z + 2) := by
  unfold encodeInt
  rw [frame_length, encodeIntPayload_length]
  omega

/-- The integer payload decoder rejects the negative-zero payload `[true]` (Section 2.2). -/
theorem decodeIntPayload_neg_zero : decodeIntPayload [true] = none := by
  rfl

/-- Round-trip decoding of `encodeIntPayload`. -/
theorem decodeIntPayload_encodeIntPayload (z : ℤ) :
    decodeIntPayload (encodeIntPayload z) = some z := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ k =>
      have hne : (k + 1).bits ≠ [] := by
        intro hnil
        have hsz : (k + 1).size = 0 := by rw [← Nat.size_eq_bits_len, hnil]; rfl
        exact Nat.succ_ne_zero k (Nat.size_eq_zero.mp hsz)
      have hlast : (k + 1).bits.getLast? = some true :=
        bits_getLast_eq_some_true (Nat.succ_ne_zero k)
      have hval : bitsToNat (k + 1).bits = k + 1 := bitsToNat_bits (k + 1)
      dsimp only [encodeIntPayload]
      cases hb : (k + 1).bits with
      | nil => exact absurd hb hne
      | cons b rest =>
        rw [hb] at hlast hval
        simp [decodeIntPayload, hlast, hval]
  | negSucc k =>
    have hne : (k + 1).bits ≠ [] := by
      intro hnil
      have hsz : (k + 1).size = 0 := by rw [← Nat.size_eq_bits_len, hnil]; rfl
      exact Nat.succ_ne_zero k (Nat.size_eq_zero.mp hsz)
    have hlast : (k + 1).bits.getLast? = some true :=
      bits_getLast_eq_some_true (Nat.succ_ne_zero k)
    have hval : bitsToNat (k + 1).bits = k + 1 := bitsToNat_bits (k + 1)
    dsimp only [encodeIntPayload]
    cases hb : (k + 1).bits with
    | nil => exact absurd hb hne
    | cons b rest =>
      rw [hb] at hlast hval
      simp only [decodeIntPayload, hlast, beq_self_eq_true, ↓reduceIte, hval]
      congr 1

/-- Streaming round-trip for integer atoms with an arbitrary suffix `t`. -/
theorem decodeIntPrefix_encodeInt_append (z : ℤ) (t : List Bool) :
    decodeIntPrefix (encodeInt z ++ t) = some (z, t) := by
  simp [decodeIntPrefix, encodeInt, decodeFramePrefix_frame_append,
    decodeIntPayload_encodeIntPayload]

/-! ### Row-major integer list codec and typed square-matrix codec -/

/-- Row-major flattened list of entries of a square integer matrix. -/
def flattenMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : List ℤ :=
  (List.finRange n).flatMap fun i ↦ (List.finRange n).map fun j ↦ A i j

/-- Length of `flattenMatrix A` is `n * n`. -/
theorem flattenMatrix_length {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    (flattenMatrix A).length = n * n := by
  unfold flattenMatrix
  rw [List.length_flatMap]
  simp [List.length_map, List.length_finRange]

/-- Indexing into `flattenMatrix A` recovers `A i j` at position `i.val * n + j.val`. -/
theorem flattenMatrix_getElem {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n)
    (hlt : i.val * n + j.val < (flattenMatrix A).length) :
    (flattenMatrix A)[i.val * n + j.val]'hlt = A i j := by
  have haux : ∀ (rows : List (Fin n)) (k : ℕ) (hk : k < rows.length) (j : Fin n),
      ∀ (h : k * n + j.val < (rows.flatMap fun r ↦ (List.finRange n).map fun c ↦ A r c).length),
      (rows.flatMap fun r ↦ (List.finRange n).map fun c ↦ A r c)[k * n + j.val]'h =
        A (rows[k]'hk) j := by
    intro rows
    induction rows with
    | nil => intro k hk; cases hk
    | cons r rs ih =>
      intro k hk j h
      cases k with
      | zero =>
        simp only [List.flatMap_cons, Nat.zero_mul, zero_add]
        have hlen : ((List.finRange n).map fun c ↦ A r c).length = n := by
          simp [List.length_finRange]
        have hj' : j.val < ((List.finRange n).map fun c ↦ A r c).length := by
          rw [hlen]; exact j.isLt
        rw [List.getElem_append_left hj']
        simp [List.getElem_finRange]
      | succ k' =>
        simp only [List.flatMap_cons]
        have hlen : ((List.finRange n).map fun c ↦ A r c).length = n := by
          simp [List.length_finRange]
        have hge : ((List.finRange n).map fun c ↦ A r c).length ≤ (k' + 1) * n + j.val := by
          rw [hlen, Nat.succ_mul]; omega
        rw [List.getElem_append_right hge]
        have hidx : (k' + 1) * n + j.val - ((List.finRange n).map fun c ↦ A r c).length =
            k' * n + j.val := by
          rw [hlen, Nat.succ_mul]; omega
        have hk' : k' < rs.length := Nat.lt_of_succ_lt_succ hk
        have htail : k' * n + j.val <
            (rs.flatMap fun r ↦ (List.finRange n).map fun c ↦ A r c).length := by
          have h1 : ((List.finRange n).map fun c ↦ A r c).length +
              (rs.flatMap fun r ↦ (List.finRange n).map fun c ↦ A r c).length =
              (((List.finRange n).map fun c ↦ A r c) ++
                rs.flatMap fun r ↦ (List.finRange n).map fun c ↦ A r c).length :=
            (List.length_append).symm
          rw [hlen] at h1
          have h2 : (k' + 1) * n + j.val <
              n + (rs.flatMap fun r ↦ (List.finRange n).map fun c ↦ A r c).length := by
            rw [h1]; exact h
          rw [Nat.succ_mul] at h2
          omega
        simp only [hidx]
        simpa using ih k' hk' j htail
  have hi : i.val < (List.finRange n).length := by simp [i.isLt]
  have heq := haux (List.finRange n) i.val hi j hlt
  have hcast : (List.finRange n)[i.val]'hi = i := by
    ext; simp [List.getElem_finRange]
  rw [hcast] at heq
  exact heq

/-- Encode a list of integers by concatenating their framed atoms. -/
def encodeIntList (xs : List ℤ) : List Bool :=
  xs.flatMap encodeInt

/-- Streaming decoder reading `k` framed integer atoms from a bit stream. -/
def decodeIntList : ℕ → List Bool → Option (List ℤ × List Bool)
  | 0, bs => some ([], bs)
  | k + 1, bs =>
      match decodeIntPrefix bs with
      | some (z, rest) =>
          match decodeIntList k rest with
          | some (zs, tail) => some (z :: zs, tail)
          | none => none
      | none => none

/-- Streaming round-trip for `encodeIntList` with an arbitrary suffix `t`. -/
theorem decodeIntList_encodeIntList_append (xs : List ℤ) (t : List Bool) :
    decodeIntList xs.length (encodeIntList xs ++ t) = some (xs, t) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.length_cons, encodeIntList, List.flatMap_cons, List.append_assoc, decodeIntList]
    rw [decodeIntPrefix_encodeInt_append]
    change (match decodeIntList rest.length (encodeIntList rest ++ t) with
      | some (zs, tail) => some (x :: zs, tail)
      | none => none) = some (x :: rest, t)
    rw [ih]

/-- Payload of a packed square matrix: framed dimension followed by all `n²` framed entries
in row-major order (Section 2.3). -/
def matrixPayload (M : PackedIntMatrix) : List Bool :=
  frame (encodeNat M.dim) ++ encodeIntList (flattenMatrix M.matrix)

/-- Binary payload size `matrixBinarySize(M) = |matrixPayload(M)|` (Section 2.3). -/
def matrixBinarySize (M : PackedIntMatrix) : ℕ :=
  (matrixPayload M).length

/-- Self-delimiting typed matrix encoding `\enc_mat(M) = frame(matrixPayload(M))` (Section 2.3). -/
def encodeMatrix (M : PackedIntMatrix) : List Bool :=
  frame (matrixPayload M)

/-- Streaming prefix decoder for typed square matrices. -/
def decodeMatrixPrefix (bs : List Bool) : Option (PackedIntMatrix × List Bool) :=
  match decodeFramePrefix bs with
  | some (payload, tail) =>
      match decodeFramePrefix payload with
      | some (dimBits, entryStream) =>
          match decodeNatBits dimBits with
          | some n =>
              match decodeIntList (n * n) entryStream with
              | some (entries, []) =>
                  if hlen : entries.length = n * n then
                    some (⟨n, Matrix.of fun i j ↦
                      entries[i.val * n + j.val]'(by
                        rw [hlen]
                        calc i.val * n + j.val
                            < i.val * n + n := Nat.add_lt_add_left j.isLt _
                          _ = (i.val + 1) * n := by rw [Nat.succ_mul]
                          _ ≤ n * n := Nat.mul_le_mul_right n i.isLt)⟩, tail)
                  else none
              | _ => none
          | none => none
      | none => none
  | none => none

/-- Exact matrix encoding length (`eq:matrixlen`, `main.tex:197-198`):
`|\enc_mat(M)| = 2 * matrixBinarySize(M) + 2`. -/
theorem encodeMatrix_length (M : PackedIntMatrix) :
    (encodeMatrix M).length = 2 * matrixBinarySize M + 2 :=
  frame_length (matrixPayload M)

/-- Streaming round-trip for the square-matrix codec with an arbitrary suffix `t`
(Section 2.3). -/
theorem decodeMatrixPrefix_encodeMatrix_append (M : PackedIntMatrix) (t : List Bool) :
    decodeMatrixPrefix (encodeMatrix M ++ t) = some (M, t) := by
  unfold decodeMatrixPrefix encodeMatrix matrixPayload
  rw [decodeFramePrefix_frame_append]
  simp only
  rw [decodeFramePrefix_frame_append]
  simp only
  rw [decodeNatBits_encodeNat]
  simp only
  have hlen : (flattenMatrix M.matrix).length = M.dim * M.dim := flattenMatrix_length M.matrix
  have hdec := decodeIntList_encodeIntList_append (flattenMatrix M.matrix) []
  rw [hlen, List.append_nil] at hdec
  rw [hdec]
  simp only [hlen, ↓reduceDIte]
  congr 2
  cases M with
  | mk n A =>
    simp only [PackedIntMatrix.mk.injEq, heq_eq_eq, true_and]
    ext i j
    simp only [Matrix.of_apply]
    exact flattenMatrix_getElem A i j _

/-- Prefix-freeness of `encodeMatrix`. -/
theorem encodeMatrix_prefix_free {M₁ M₂ : PackedIntMatrix} {t₁ t₂ : List Bool}
    (h : encodeMatrix M₁ ++ t₁ = encodeMatrix M₂ ++ t₂) :
    M₁ = M₂ ∧ t₁ = t₂ := by
  have h1 := decodeMatrixPrefix_encodeMatrix_append M₁ t₁
  have h2 := decodeMatrixPrefix_encodeMatrix_append M₂ t₂
  rw [h] at h1
  rw [h1] at h2
  exact Prod.mk.inj (Option.some.inj h2)

/-! ### Five-matrix Smith output codec -/

/-- Self-delimiting five-matrix Smith output encoding (`eq:outputcodec`, `main.tex:205-210`). -/
def encodeOutput (r : PackedSmithOutput) : List Bool :=
  frame (encodeMatrix ⟨r.dim, r.smith⟩ ++
    encodeMatrix ⟨r.dim, r.leftMul⟩ ++
    encodeMatrix ⟨r.dim, r.leftInv⟩ ++
    encodeMatrix ⟨r.dim, r.rightMul⟩ ++
    encodeMatrix ⟨r.dim, r.rightInv⟩)

/-- Streaming prefix decoder for five-matrix Smith outputs (Section 2.3). -/
def decodeOutputPrefix (bs : List Bool) : Option (PackedSmithOutput × List Bool) :=
  match decodeFramePrefix bs with
  | some (payload, tail) =>
      match decodeMatrixPrefix payload with
      | some (mS, r1) =>
          match decodeMatrixPrefix r1 with
          | some (mU, r2) =>
              match decodeMatrixPrefix r2 with
              | some (mUi, r3) =>
                  match decodeMatrixPrefix r3 with
                  | some (mV, r4) =>
                      match decodeMatrixPrefix r4 with
                      | some (mVi, []) =>
                          if hU : mU.dim = mS.dim then
                            if hUi : mUi.dim = mS.dim then
                              if hV : mV.dim = mS.dim then
                                if hVi : mVi.dim = mS.dim then
                                  some (⟨mS.dim, mS.matrix,
                                    hU ▸ mU.matrix, hUi ▸ mUi.matrix,
                                    hV ▸ mV.matrix, hVi ▸ mVi.matrix⟩, tail)
                                else none
                              else none
                            else none
                          else none
                      | _ => none
                  | none => none
              | none => none
          | none => none
      | none => none
  | none => none

/-- Exact expanded five-matrix output length (`eq:outputlenexpanded`, `main.tex:217-221`). -/
theorem encodeOutput_length (r : PackedSmithOutput) :
    (encodeOutput r).length =
      2 * ((encodeMatrix ⟨r.dim, r.smith⟩).length +
        (encodeMatrix ⟨r.dim, r.leftMul⟩).length +
        (encodeMatrix ⟨r.dim, r.leftInv⟩).length +
        (encodeMatrix ⟨r.dim, r.rightMul⟩).length +
        (encodeMatrix ⟨r.dim, r.rightInv⟩).length) + 2 := by
  unfold encodeOutput
  rw [frame_length]
  simp only [List.length_append]

/-- Streaming round-trip for the five-matrix Smith output codec with an arbitrary suffix `t`
(Section 2.3). -/
theorem decodeOutputPrefix_encodeOutput_append (r : PackedSmithOutput) (t : List Bool) :
    decodeOutputPrefix (encodeOutput r ++ t) = some (r, t) := by
  unfold decodeOutputPrefix encodeOutput
  rw [decodeFramePrefix_frame_append]
  simp only [List.append_assoc]
  rw [decodeMatrixPrefix_encodeMatrix_append]
  simp only
  rw [decodeMatrixPrefix_encodeMatrix_append]
  simp only
  rw [decodeMatrixPrefix_encodeMatrix_append]
  simp only
  rw [decodeMatrixPrefix_encodeMatrix_append]
  simp only
  have h5 := decodeMatrixPrefix_encodeMatrix_append ⟨r.dim, r.rightInv⟩ []
  rw [List.append_nil] at h5
  rw [h5]
  simp

/-- Prefix-freeness of `encodeOutput`. -/
theorem encodeOutput_prefix_free {r₁ r₂ : PackedSmithOutput} {t₁ t₂ : List Bool}
    (h : encodeOutput r₁ ++ t₁ = encodeOutput r₂ ++ t₂) :
    r₁ = r₂ ∧ t₁ = t₂ := by
  have h1 := decodeOutputPrefix_encodeOutput_append r₁ t₁
  have h2 := decodeOutputPrefix_encodeOutput_append r₂ t₂
  rw [h] at h1
  rw [h1] at h2
  exact Prod.mk.inj (Option.some.inj h2)

/-! ### Closed encoding length bounds and payload domination -/

/-- Verified closed matrix encoding length bound `L_mat(n, b)`
(`eq:matrixencodingbound`, `main.tex:235-236`). -/
@[expose] def matrixEncodingBound (n b : ℕ) : ℕ :=
  2 * (2 * n.size + 2 + n ^ 2 * (2 * (b + 2))) + 2

/-- Verified closed five-matrix output encoding length bound `L_out(n, b)`
(`eq:outputencodingbound`, `main.tex:241`). -/
@[expose] def outputEncodingBound (n b : ℕ) : ℕ :=
  2 * (5 * matrixEncodingBound n b) + 2

/-- Monotonicity of `matrixEncodingBound` in entry width `b`. -/
theorem matrixEncodingBound_mono_right {n b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) :
    matrixEncodingBound n b₁ ≤ matrixEncodingBound n b₂ := by
  unfold matrixEncodingBound
  have h1 : n ^ 2 * (2 * (b₁ + 2)) ≤ n ^ 2 * (2 * (b₂ + 2)) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-- Monotonicity of `outputEncodingBound` in entry width `b`. -/
theorem outputEncodingBound_mono_right {n b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) :
    outputEncodingBound n b₁ ≤ outputEncodingBound n b₂ := by
  unfold outputEncodingBound
  have h1 := matrixEncodingBound_mono_right (n := n) hb
  omega

private theorem encodeIntList_length_le {xs : List ℤ} {b : ℕ}
    (hxs : ∀ x ∈ xs, integerBitLength x ≤ b) :
    (encodeIntList xs).length ≤ xs.length * (2 * (b + 2)) := by
  induction xs with
  | nil => simp [encodeIntList]
  | cons x rest ih =>
    have hcons : (encodeIntList (x :: rest)).length =
        (encodeInt x).length + (encodeIntList rest).length := by
      simp [encodeIntList]
    rw [hcons, List.length_cons, Nat.succ_mul]
    have hx : (encodeInt x).length ≤ 2 * (b + 2) := by
      rw [encodeInt_length]
      have := hxs x (List.mem_cons_self ..)
      omega
    have hrest : (encodeIntList rest).length ≤ rest.length * (2 * (b + 2)) :=
      ih fun y hy ↦ hxs y (List.mem_cons_of_mem x hy)
    omega

/-- Upper bound on `matrixBinarySize M` when every entry has bit length `≤ b`. -/
theorem matrixBinarySize_le {M : PackedIntMatrix} {b : ℕ}
    (hM : matrixBitLength M.matrix ≤ b) :
    matrixBinarySize M ≤ 2 * M.dim.size + 2 + M.dim ^ 2 * (2 * (b + 2)) := by
  unfold matrixBinarySize matrixPayload
  rw [List.length_append, frame_length, encodeNat_length]
  have hflat : ∀ x ∈ flattenMatrix M.matrix, integerBitLength x ≤ b := by
    intro x hx
    unfold flattenMatrix at hx
    rw [List.mem_flatMap] at hx
    rcases hx with ⟨i, _, hi⟩
    rw [List.mem_map] at hi
    rcases hi with ⟨j, _, rfl⟩
    exact le_trans (integerBitLength_entry_le_matrixBitLength M.matrix i j) hM
  have hlen := encodeIntList_length_le hflat
  rw [flattenMatrix_length, ← sq] at hlen
  omega

/-- Verified matrix encoding bound (`eq:matrixencodingbound`):
`|\enc_mat(M)| ≤ L_mat(M.dim, b)` whenever `matrixBitLength M.matrix ≤ b`. -/
theorem encodeMatrix_length_le {M : PackedIntMatrix} {b : ℕ}
    (hM : matrixBitLength M.matrix ≤ b) :
    (encodeMatrix M).length ≤ matrixEncodingBound M.dim b := by
  rw [encodeMatrix_length]
  unfold matrixEncodingBound
  have h1 := matrixBinarySize_le hM
  omega

/-- Verified five-matrix output encoding bound (`eq:outputencodingbound`):
`|\enc_out(r)| ≤ L_out(r.dim, b)` whenever all five matrices have bit length `≤ b`. -/
theorem encodeOutput_length_le {r : PackedSmithOutput} {b : ℕ}
    (hS : matrixBitLength r.smith ≤ b)
    (hU : matrixBitLength r.leftMul ≤ b)
    (hUi : matrixBitLength r.leftInv ≤ b)
    (hV : matrixBitLength r.rightMul ≤ b)
    (hVi : matrixBitLength r.rightInv ≤ b) :
    (encodeOutput r).length ≤ outputEncodingBound r.dim b := by
  rw [encodeOutput_length]
  unfold outputEncodingBound
  have eS : (encodeMatrix ⟨r.dim, r.smith⟩).length ≤ matrixEncodingBound r.dim b :=
    encodeMatrix_length_le (M := ⟨r.dim, r.smith⟩) hS
  have eU : (encodeMatrix ⟨r.dim, r.leftMul⟩).length ≤ matrixEncodingBound r.dim b :=
    encodeMatrix_length_le (M := ⟨r.dim, r.leftMul⟩) hU
  have eUi : (encodeMatrix ⟨r.dim, r.leftInv⟩).length ≤ matrixEncodingBound r.dim b :=
    encodeMatrix_length_le (M := ⟨r.dim, r.leftInv⟩) hUi
  have eV : (encodeMatrix ⟨r.dim, r.rightMul⟩).length ≤ matrixEncodingBound r.dim b :=
    encodeMatrix_length_le (M := ⟨r.dim, r.rightMul⟩) hV
  have eVi : (encodeMatrix ⟨r.dim, r.rightInv⟩).length ≤ matrixEncodingBound r.dim b :=
    encodeMatrix_length_le (M := ⟨r.dim, r.rightInv⟩) hVi
  omega

private theorem encodeIntList_length_ge_entry {xs : List ℤ} {x : ℤ} (hx : x ∈ xs) :
    2 * (integerBitLength x + 2) + 4 * (xs.length - 1) ≤ (encodeIntList xs).length := by
  have hlb : ∀ zs : List ℤ, 4 * zs.length ≤ (encodeIntList zs).length := by
    intro zs
    induction zs with
    | nil => simp [encodeIntList]
    | cons z zs' ihz =>
      have hcons : (encodeIntList (z :: zs')).length =
          (encodeInt z).length + (encodeIntList zs').length := by
        simp [encodeIntList]
      rw [hcons, List.length_cons]
      have hz : 4 ≤ (encodeInt z).length := by rw [encodeInt_length]; omega
      omega
  induction xs with
  | nil => cases hx
  | cons y rest ih =>
    have hcons : (encodeIntList (y :: rest)).length =
        (encodeInt y).length + (encodeIntList rest).length := by
      simp [encodeIntList]
    rw [hcons, List.length_cons, Nat.add_sub_cancel]
    rcases List.mem_cons.mp hx with rfl | hmem
    · rw [encodeInt_length]
      have := hlb rest
      omega
    · have hrec := ih hmem
      have hy : 4 ≤ (encodeInt y).length := by rw [encodeInt_length]; omega
      have hpos : 1 ≤ rest.length := List.length_pos_of_mem hmem
      omega

/-- Payload domination (Section 7, `main.tex:829-830`):
`n + matrixBitLength A + 2 ≤ 2 * (matrixBinarySize ⟨n, A⟩ + 1)` for every `n` and `A`. -/
theorem polyBase_le_two_mul_matrixBinarySize_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    n + matrixBitLength A + 2 ≤ 2 * (matrixBinarySize ⟨n, A⟩ + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [matrixBinarySize, matrixPayload, frame, encodeNat, encodeIntList, flattenMatrix]
  · obtain ⟨i, j, hbit⟩ := exists_entry_integerBitLength_eq_matrixBitLength hn A
    have hmem : A i j ∈ flattenMatrix A := by
      unfold flattenMatrix
      rw [List.mem_flatMap]
      refine ⟨i, List.mem_finRange i, ?_⟩
      rw [List.mem_map]
      exact ⟨j, List.mem_finRange j, rfl⟩
    have hlb := encodeIntList_length_ge_entry hmem
    rw [flattenMatrix_length] at hlb
    have hms : matrixBinarySize ⟨n, A⟩ =
        2 * n.size + 2 + (encodeIntList (flattenMatrix A)).length := by
      unfold matrixBinarySize matrixPayload
      rw [List.length_append, frame_length, encodeNat_length]
    have hnn : n ≤ n * n := Nat.le_mul_self n
    rw [← hbit, hms]
    omega

/-- Payload size is bounded by full matrix encoding length:
`matrixBinarySize M ≤ (encodeMatrix M).length`. -/
theorem matrixBinarySize_le_encodeMatrix_length (M : PackedIntMatrix) :
    matrixBinarySize M ≤ (encodeMatrix M).length := by
  rw [encodeMatrix_length]
  omega

end Papers.arxiv_2607_22524

end
