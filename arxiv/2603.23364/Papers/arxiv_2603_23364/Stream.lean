module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyrylo Riabov, Serhii Kryvyi, "Canonical
   Byte-String Encoding for Finite-Ring Cryptosystems", arXiv:2603.23364 (v2),
   https://arxiv.org/abs/2603.23364. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_23364.Prefix
public import Papers.arxiv_2603_23364.Payload
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Base-m-Len Wire Format, Stream Correctness, and Complexity

This module defines `w`-bit-bounded admissible byte strings, the concatenated base-`m`-len wire
encoder (both structural and imperative loop forms) and staged stream decoder, boundary validators
on plain natural-number inputs, and the general asymptotic payload rate.

## Main declarations

* `ByteString`, `ByteString64`, `ByteString.empty`, `ByteString.empty_val`: finite byte strings of
  length strictly less than `2 ^ w` (together with the `w = 64` specialization) and the empty
  admissible byte string.
* `encode`, `encode_def`, `encodeLoop`, `encodeLoop_def`, `encodeLoop_eq`, `decode`, `decode_def`:
  base-`m`-len wire encoder, imperative loop encoder, their equality, and staged stream decoder at
  word width `w`.
* `forall_mem_encode_lt`, `length_encode`, `length_encode_le`: residue range bound and exact/upper
  wire-length formulas in terms of `prefixWidth w m` and `Nat.clog m 256`.
* `encode_empty`, `decode_of_zero_length_prefix`, `decode_encode_empty_append`,
  `decode_encode_empty`: zero-length wire format and early-return decoding properties.
* `decode_encode_append`, `decode_encode`, `encode_injective`, `encode_eq_of_isPrefix`:
  suffix-tolerant stream roundtrip correctness, exact stream roundtrip, injectivity, and the
  self-delimiting (prefix-free) property of `encode w m hm`.
* `validateByte`, `validateByte_def`, `validateBytesList`, `validateBytesList_def`,
  `validateBytesList_nil`, `validateBytesList_cons`, `validateByteString`,
  `validateByteString_def`, `validateDigit`, `validateDigit_def`, `validateDigits`,
  `validateDigits_def`, `validateDigits_nil`, `validateDigits_cons`, `encodeRaw`, `encodeRaw_def`,
  `decodeRaw`, `decodeRaw_def`, `decodeRaw_encodeRaw_append`: boundary validators and
  suffix-tolerant roundtrip on plain numeric inputs.
* `asymptoticRate`, `asymptoticRate_def`, `asymptoticRate_eq_eight_div`,
  `asymptoticRate_lt_one_of_gt`, `one_le_asymptoticRate_of_le`: general asymptotic payload rate
  `Real.logb m 256` and compression/non-contractive regimes.

## Source correspondence

* `article.tex` (`arXiv:2603.23364v2`):
  * `\label{def:byte-string-bounded}` — `ByteString`, `ByteString64`, `ByteString.empty`,
    `ByteString.empty_val`.
  * `\label{subsec:assumptions}` — `forall_mem_encode_lt`, zero-length decoder branch, and
    boundary validators `validateByte`, `validateBytesList`, `validateByteString`, `validateDigit`,
    `validateDigits`, `encodeRaw`, `decodeRaw`, `decodeRaw_encodeRaw_append`.
  * `\label{def:wire-format}`, `\label{subsec:wire}` — `encode`, `encode_def`, `decode`,
    `decode_def`, `encode_empty`, `decode_of_zero_length_prefix`, `decode_encode_empty_append`,
    `decode_encode_empty`.
  * `\label{alg:encode-alg}`, `\label{alg:decode-alg}` — `encodeLoop`, `encodeLoop_eq`, `decode`.
  * `\label{thm:stream-roundtrip}` — `decode_encode_append`, `decode_encode`, `encode_injective`,
    `encode_eq_of_isPrefix`.
  * `\label{subsec:expansion}` — `length_encode`, `length_encode_le`, `asymptoticRate`,
    `asymptoticRate_def`, `asymptoticRate_eq_eight_div`, `asymptoticRate_lt_one_of_gt`,
    `one_le_asymptoticRate_of_le`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_23364

/-! ### Admissible Byte Strings and Wire Format -/

/-- Finite byte string whose length is strictly less than `2 ^ w`. -/
abbrev ByteString (w : ℕ) : Type :=
  { bytes : List (Fin 256) // bytes.length < 2 ^ w }

/-- Finite byte string whose length is strictly less than `2 ^ 64`. -/
abbrev ByteString64 : Type :=
  ByteString 64

/-- Empty admissible byte string of length `0` at word width `w`. -/
def ByteString.empty (w : ℕ) : ByteString w :=
  ⟨[], Nat.two_pow_pos w⟩

/-- The underlying byte list of `ByteString.empty w` is empty. -/
theorem ByteString.empty_val (w : ℕ) : (ByteString.empty w).val = [] :=
  rfl

/-- Canonical base-`m`-len wire encoder at word width `w`: concatenates the fixed-width length
prefix, the fixed-width final payload state prefix, and the FIFO base-`m` payload digit stream. -/
def encode (w m : ℕ) (hm : IsSupportedModulus w m) (bytes : ByteString w) : List (Fin m) :=
  encodePrefix w m hm ⟨bytes.val.length, bytes.property⟩ ++
    encodePrefix w m hm ⟨payloadState w m hm bytes.val, payloadState_lt_pow w m hm bytes.val⟩ ++
    payloadDigits w m hm bytes.val

/-- Definitional expansion of `encode`. -/
theorem encode_def (w m : ℕ) (hm : IsSupportedModulus w m) (bytes : ByteString w) :
    encode w m hm bytes =
      encodePrefix w m hm ⟨bytes.val.length, bytes.property⟩ ++
        encodePrefix w m hm
          ⟨payloadState w m hm bytes.val, payloadState_lt_pow w m hm bytes.val⟩ ++
        payloadDigits w m hm bytes.val :=
  rfl

/-- Imperative loop form of the base-`m`-len wire encoder at word width `w` using
`encodePayloadLoop` over reversed input bytes. -/
def encodeLoop (w m : ℕ) (hm : IsSupportedModulus w m) (bytes : ByteString w) : List (Fin m) :=
  let res := encodePayloadLoop w m hm bytes.val.reverse (decoderLowerBound w m) []
  have hState : res.1 < 2 ^ w := by
    change (encodePayloadLoop w m hm bytes.val.reverse (decoderLowerBound w m) []).1 < 2 ^ w
    rw [encodePayloadLoop_eq w m hm bytes.val, ← payloadState_def w m hm bytes.val]
    exact payloadState_lt_pow w m hm bytes.val
  encodePrefix w m hm ⟨bytes.val.length, bytes.property⟩ ++
    encodePrefix w m hm ⟨res.1, hState⟩ ++
    res.2

/-- Definitional expansion of `encodeLoop`. -/
theorem encodeLoop_def (w m : ℕ) (hm : IsSupportedModulus w m) (bytes : ByteString w) :
    encodeLoop w m hm bytes =
      let res := encodePayloadLoop w m hm bytes.val.reverse (decoderLowerBound w m) []
      have hState : res.1 < 2 ^ w := by
        change (encodePayloadLoop w m hm bytes.val.reverse (decoderLowerBound w m) []).1 < 2 ^ w
        rw [encodePayloadLoop_eq w m hm bytes.val, ← payloadState_def w m hm bytes.val]
        exact payloadState_lt_pow w m hm bytes.val
      encodePrefix w m hm ⟨bytes.val.length, bytes.property⟩ ++
        encodePrefix w m hm ⟨res.1, hState⟩ ++
        res.2 :=
  rfl

/-- Equivalence between the imperative loop encoder `encodeLoop` and the structural wire encoder
`encode`. -/
theorem encodeLoop_eq (w m : ℕ) (hm : IsSupportedModulus w m) (bytes : ByteString w) :
    encodeLoop w m hm bytes = encode w m hm bytes := by
  have hEq :
      encodePayloadLoop w m hm bytes.val.reverse (decoderLowerBound w m) [] =
        encodePayload w m hm bytes.val :=
    encodePayloadLoop_eq w m hm bytes.val
  have hFst :
      (encodePayloadLoop w m hm bytes.val.reverse (decoderLowerBound w m) []).1 =
        payloadState w m hm bytes.val := by
    rw [hEq, ← payloadState_def w m hm bytes.val]
  have hSnd :
      (encodePayloadLoop w m hm bytes.val.reverse (decoderLowerBound w m) []).2 =
        payloadDigits w m hm bytes.val := by
    rw [hEq, ← payloadDigits_def w m hm bytes.val]
  let p₁ : WordNat w × List (Fin m) :=
    (⟨(encodePayloadLoop w m hm bytes.val.reverse (decoderLowerBound w m) []).1, by
        rw [encodePayloadLoop_eq w m hm bytes.val, ← payloadState_def w m hm bytes.val]
        exact payloadState_lt_pow w m hm bytes.val⟩,
      (encodePayloadLoop w m hm bytes.val.reverse (decoderLowerBound w m) []).2)
  let p₂ : WordNat w × List (Fin m) :=
    (⟨payloadState w m hm bytes.val, payloadState_lt_pow w m hm bytes.val⟩,
      payloadDigits w m hm bytes.val)
  have hPair : p₁ = p₂ := Prod.ext (Subtype.ext hFst) hSnd
  rw [encodeLoop_def, encode_def]
  exact congrArg
    (fun p : WordNat w × List (Fin m) ↦
      encodePrefix w m hm ⟨bytes.val.length, bytes.property⟩ ++ encodePrefix w m hm p.1 ++ p.2)
    hPair

/-- Staged base-`m`-len wire decoder at word width `w`: reads the length prefix, returns
`ByteString.empty w` immediately if the declared length is `0`, otherwise reads the initial
payload state prefix and decodes the declared number of bytes while leaving any trailing suffix
unread. -/
def decode (w m : ℕ) (hm : IsSupportedModulus w m) (digits : List (Fin m)) :
    Except CodecError (ByteString w) :=
  match takePrefix w m hm digits with
  | none => Except.error CodecError.invalidLengthPrefix
  | some (lenVal, afterLen) =>
      if _hZero : lenVal.val = 0 then
        Except.ok (ByteString.empty w)
      else
        match takePrefix w m hm afterLen with
        | none => Except.error CodecError.invalidStatePrefix
        | some (stateVal, payloadStream) =>
            match hDec : decodePayload w m hm lenVal.val stateVal.val payloadStream with
            | Except.error err => Except.error err
            | Except.ok (bs, _, _) =>
                Except.ok ⟨bs, length_decodePayload w m hm hDec ▸ lenVal.property⟩

/-- Definitional expansion of `decode`. -/
theorem decode_def (w m : ℕ) (hm : IsSupportedModulus w m) (digits : List (Fin m)) :
    decode w m hm digits =
      match takePrefix w m hm digits with
      | none => Except.error CodecError.invalidLengthPrefix
      | some (lenVal, afterLen) =>
          if _hZero : lenVal.val = 0 then
            Except.ok (ByteString.empty w)
          else
            match takePrefix w m hm afterLen with
            | none => Except.error CodecError.invalidStatePrefix
            | some (stateVal, payloadStream) =>
                match hDec : decodePayload w m hm lenVal.val stateVal.val payloadStream with
                | Except.error err => Except.error err
                | Except.ok (bs, _, _) =>
                    Except.ok ⟨bs, length_decodePayload w m hm hDec ▸ lenVal.property⟩ :=
  rfl

/-! ### Digit Range and Wire-Length Bounds -/

/-- Every residue digit emitted by `encode w m hm bytes` lies strictly below `m`. -/
theorem forall_mem_encode_lt (w m : ℕ) (hm : IsSupportedModulus w m) (bytes : ByteString w) :
    ∀ d ∈ encode w m hm bytes, d.val < m :=
  fun d _ ↦ d.isLt

/-- Exact wire length of `encode w m hm bytes`: two fixed headers of width `prefixWidth w m` plus
the payload digit stream length. -/
theorem length_encode (w m : ℕ) (hm : IsSupportedModulus w m) (bytes : ByteString w) :
    (encode w m hm bytes).length =
      2 * prefixWidth w m + (payloadDigits w m hm bytes.val).length := by
  rw [encode_def, List.length_append, List.length_append, length_encodePrefix,
    length_encodePrefix, ← Nat.two_mul]

/-- Linear upper bound on the wire length of `encode w m hm bytes`: at most `2 * prefixWidth w m`
header digits plus `bytes.val.length * Nat.clog m 256` payload digits. -/
theorem length_encode_le (w m : ℕ) (hm : IsSupportedModulus w m) (bytes : ByteString w) :
    (encode w m hm bytes).length ≤
      2 * prefixWidth w m + bytes.val.length * Nat.clog m 256 := by
  rw [length_encode]
  exact Nat.add_le_add_left (length_payloadDigits_le w m hm bytes.val) (2 * prefixWidth w m)

/-! ### Zero-Length Stream Lemmas and Stream Correctness -/

/-- Wire encoding of the empty admissible byte string `ByteString.empty w`. -/
theorem encode_empty (w m : ℕ) (hm : IsSupportedModulus w m) :
    encode w m hm (ByteString.empty w) =
      encodePrefix w m hm ⟨0, Nat.two_pow_pos w⟩ ++
        encodePrefix w m hm ⟨decoderLowerBound w m, hm.decoderLowerBound_lt_pow⟩ := by
  rw [encode_def]
  have hLen :
      (⟨(ByteString.empty w).val.length, (ByteString.empty w).property⟩ : WordNat w) =
        ⟨0, Nat.two_pow_pos w⟩ :=
    Subtype.ext (congrArg List.length (ByteString.empty_val w))
  have hState :
      (⟨payloadState w m hm (ByteString.empty w).val,
          payloadState_lt_pow w m hm (ByteString.empty w).val⟩ : WordNat w) =
        ⟨decoderLowerBound w m, hm.decoderLowerBound_lt_pow⟩ :=
    Subtype.ext
      ((congrArg (payloadState w m hm) (ByteString.empty_val w)).trans (payloadState_nil w m hm))
  have hDigits : payloadDigits w m hm (ByteString.empty w).val = [] := by
    rw [ByteString.empty_val, payloadDigits_nil]
  rw [hLen, hState, hDigits, List.append_nil]

/-- Whenever the leading length prefix of `digits` decodes to `0`, `decode w m hm digits` returns
`Except.ok (ByteString.empty w)` immediately. -/
theorem decode_of_zero_length_prefix (w m : ℕ) (hm : IsSupportedModulus w m)
    {digits rest : List (Fin m)}
    (h : takePrefix w m hm digits = some (⟨0, Nat.two_pow_pos w⟩, rest)) :
    decode w m hm digits = Except.ok (ByteString.empty w) := by
  rw [decode_def, h]
  dsimp only
  split_ifs with hZero
  · rfl
  · exact absurd rfl hZero

/-- Suffix-tolerant stream roundtrip for `ByteString.empty w`. -/
theorem decode_encode_empty_append (w m : ℕ) (hm : IsSupportedModulus w m)
    (suffix : List (Fin m)) :
    decode w m hm (encode w m hm (ByteString.empty w) ++ suffix) =
      Except.ok (ByteString.empty w) := by
  rw [encode_empty, List.append_assoc]
  exact decode_of_zero_length_prefix w m hm
    (takePrefix_encodePrefix_append w m hm ⟨0, Nat.two_pow_pos w⟩ _)

/-- Exact stream roundtrip for `ByteString.empty w`. -/
theorem decode_encode_empty (w m : ℕ) (hm : IsSupportedModulus w m) :
    decode w m hm (encode w m hm (ByteString.empty w)) = Except.ok (ByteString.empty w) := by
  rw [← List.append_nil (encode w m hm (ByteString.empty w))]
  exact decode_encode_empty_append w m hm []

/-- Suffix-tolerant stream correctness: for every word width `w`, supported modulus `m`,
admissible byte string `bytes`, and trailing digit stream `suffix`,
`decode w m hm (encode w m hm bytes ++ suffix)` recovers `Except.ok bytes`. -/
theorem decode_encode_append (w m : ℕ) (hm : IsSupportedModulus w m) (bytes : ByteString w)
    (suffix : List (Fin m)) :
    decode w m hm (encode w m hm bytes ++ suffix) = Except.ok bytes := by
  let lenW : WordNat w := ⟨bytes.val.length, bytes.property⟩
  let stateW : WordNat w := ⟨payloadState w m hm bytes.val, payloadState_lt_pow w m hm bytes.val⟩
  have hStream :
      encode w m hm bytes ++ suffix =
        encodePrefix w m hm lenW ++
          (encodePrefix w m hm stateW ++ (payloadDigits w m hm bytes.val ++ suffix)) := by
    rw [encode_def, List.append_assoc, List.append_assoc]
  have hTakeLen :
      takePrefix w m hm (encode w m hm bytes ++ suffix) =
        some (lenW, encodePrefix w m hm stateW ++ (payloadDigits w m hm bytes.val ++ suffix)) := by
    rw [hStream]
    exact takePrefix_encodePrefix_append w m hm lenW _
  have hTakeState :
      takePrefix w m hm
          (encodePrefix w m hm stateW ++ (payloadDigits w m hm bytes.val ++ suffix)) =
        some (stateW, payloadDigits w m hm bytes.val ++ suffix) :=
    takePrefix_encodePrefix_append w m hm stateW _
  rw [decode_def, hTakeLen]
  dsimp only
  split_ifs with hZero
  · have hEmpty : bytes = ByteString.empty w :=
      Subtype.ext (List.length_eq_zero_iff.mp hZero)
    rw [hEmpty]
  · rw [hTakeState]
    dsimp only
    have hPay :
        decodePayload w m hm bytes.val.length (payloadState w m hm bytes.val)
            (payloadDigits w m hm bytes.val ++ suffix) =
          Except.ok (bytes.val, decoderLowerBound w m, suffix) :=
      decodePayload_encodePayload w m hm bytes.val suffix
    split
    · next err hDec =>
        rw [hPay] at hDec
        cases hDec
    · next bs sFinal tail hDec =>
        rw [hPay] at hDec
        cases hDec
        rfl

/-- Exact stream correctness: for every word width `w`, supported modulus `m`, and admissible byte
string `bytes`, `decode w m hm (encode w m hm bytes) = Except.ok bytes`. -/
theorem decode_encode (w m : ℕ) (hm : IsSupportedModulus w m) (bytes : ByteString w) :
    decode w m hm (encode w m hm bytes) = Except.ok bytes := by
  rw [← List.append_nil (encode w m hm bytes)]
  exact decode_encode_append w m hm bytes []

/-- Injectivity of `encode w m hm` for every word width `w` and supported modulus `m`. -/
theorem encode_injective (w m : ℕ) (hm : IsSupportedModulus w m) :
    Function.Injective (encode w m hm) := by
  intro b₁ b₂ hEnc
  have hDec : decode w m hm (encode w m hm b₁) = decode w m hm (encode w m hm b₂) :=
    congrArg (decode w m hm) hEnc
  rw [decode_encode w m hm b₁, decode_encode w m hm b₂] at hDec
  cases hDec
  rfl

/-- Self-delimiting (prefix-free) property of `encode w m hm`: if one encoded stream is a prefix
of another, then the underlying admissible byte strings are equal. -/
theorem encode_eq_of_isPrefix (w m : ℕ) (hm : IsSupportedModulus w m) {b₁ b₂ : ByteString w}
    (h : encode w m hm b₁ <+: encode w m hm b₂) : b₁ = b₂ := by
  rcases h with ⟨suffix, hEq⟩
  have hDec : decode w m hm (encode w m hm b₁ ++ suffix) = decode w m hm (encode w m hm b₂) :=
    congrArg (decode w m hm) hEq
  rw [decode_encode_append w m hm b₁ suffix, decode_encode w m hm b₂] at hDec
  cases hDec
  rfl

/-! ### Boundary Validators on Plain Numeric Inputs -/

/-- Validates a raw natural number as an 8-bit byte in `Fin 256`. -/
def validateByte (b : ℕ) : Option (Fin 256) :=
  if hb : b < 256 then some ⟨b, hb⟩ else none

/-- Definitional expansion of `validateByte`. -/
theorem validateByte_def (b : ℕ) :
    validateByte b = if hb : b < 256 then some ⟨b, hb⟩ else none :=
  rfl

/-- Validates a list of raw natural numbers as a list of bytes in `Fin 256`. -/
def validateBytesList : List ℕ → Option (List (Fin 256))
  | [] => some []
  | b :: bs =>
      match validateByte b, validateBytesList bs with
      | some b', some bs' => some (b' :: bs')
      | _, _ => none

/-- Definitional expansion of `validateBytesList`. -/
theorem validateBytesList_def (bs : List ℕ) :
    validateBytesList bs =
      match bs with
      | [] => some []
      | b :: bs' =>
          match validateByte b, validateBytesList bs' with
          | some b', some rest => some (b' :: rest)
          | _, _ => none := by
  cases bs <;> rfl

/-- Validating the empty list of raw bytes succeeds with `[]`. -/
@[simp]
theorem validateBytesList_nil : validateBytesList [] = some [] :=
  rfl

/-- Cons reduction for `validateBytesList`. -/
@[simp]
theorem validateBytesList_cons (b : ℕ) (bs : List ℕ) :
    validateBytesList (b :: bs) =
      match validateByte b, validateBytesList bs with
      | some b', some bs' => some (b' :: bs')
      | _, _ => none :=
  rfl

/-- Validates a list of raw natural numbers into a `ByteString w`, reporting `invalidByte` if any
entry is `≥ 256` or `invalidLengthPrefix` if the length is `≥ 2 ^ w`. -/
def validateByteString (w : ℕ) (bs : List ℕ) : Except CodecError (ByteString w) :=
  match validateBytesList bs with
  | none => Except.error CodecError.invalidByte
  | some bytes =>
      if hlen : bytes.length < 2 ^ w then
        Except.ok ⟨bytes, hlen⟩
      else
        Except.error CodecError.invalidLengthPrefix

/-- Definitional expansion of `validateByteString`. -/
theorem validateByteString_def (w : ℕ) (bs : List ℕ) :
    validateByteString w bs =
      match validateBytesList bs with
      | none => Except.error CodecError.invalidByte
      | some bytes =>
          if hlen : bytes.length < 2 ^ w then
            Except.ok ⟨bytes, hlen⟩
          else
            Except.error CodecError.invalidLengthPrefix :=
  rfl

/-- Validates a raw natural number as a base-`m` residue digit in `Fin m`. -/
def validateDigit (m : ℕ) (d : ℕ) : Option (Fin m) :=
  if hd : d < m then some ⟨d, hd⟩ else none

/-- Definitional expansion of `validateDigit`. -/
theorem validateDigit_def (m d : ℕ) :
    validateDigit m d = if hd : d < m then some ⟨d, hd⟩ else none :=
  rfl

/-- Validates a list of raw natural numbers as a list of base-`m` digits in `Fin m`. -/
def validateDigits (m : ℕ) : List ℕ → Option (List (Fin m))
  | [] => some []
  | d :: ds =>
      match validateDigit m d, validateDigits m ds with
      | some d', some ds' => some (d' :: ds')
      | _, _ => none

/-- Definitional expansion of `validateDigits`. -/
theorem validateDigits_def (m : ℕ) (ds : List ℕ) :
    validateDigits m ds =
      match ds with
      | [] => some []
      | d :: ds' =>
          match validateDigit m d, validateDigits m ds' with
          | some d', some rest => some (d' :: rest)
          | _, _ => none := by
  cases ds <;> rfl

/-- Validating the empty list of raw digits succeeds with `[]`. -/
@[simp]
theorem validateDigits_nil (m : ℕ) : validateDigits m [] = some [] :=
  rfl

/-- Cons reduction for `validateDigits`. -/
@[simp]
theorem validateDigits_cons (m d : ℕ) (ds : List ℕ) :
    validateDigits m (d :: ds) =
      match validateDigit m d, validateDigits m ds with
      | some d', some ds' => some (d' :: ds')
      | _, _ => none :=
  rfl

/-- Raw natural-number entrypoint for base-`m`-len encoding at word width `w`: checks
`IsSupportedModulus w m` and validates `bs` via `validateByteString w`, returning the emitted
`Fin m` values as `List ℕ`. -/
def encodeRaw (w m : ℕ) (bs : List ℕ) : Except CodecError (List ℕ) :=
  if hm : IsSupportedModulus w m then
    match validateByteString w bs with
    | Except.error err => Except.error err
    | Except.ok bytes => Except.ok ((encode w m hm bytes).map Fin.val)
  else
    Except.error CodecError.unsupportedModulus

/-- Definitional expansion of `encodeRaw`. -/
theorem encodeRaw_def (w m : ℕ) (bs : List ℕ) :
    encodeRaw w m bs =
      if hm : IsSupportedModulus w m then
        match validateByteString w bs with
        | Except.error err => Except.error err
        | Except.ok bytes => Except.ok ((encode w m hm bytes).map Fin.val)
      else
        Except.error CodecError.unsupportedModulus :=
  rfl

/-- Raw natural-number entrypoint for base-`m`-len decoding at word width `w`: checks
`IsSupportedModulus w m`, validates `ds` via `validateDigits m`, and runs `decode w m hm`, returning
decoded bytes as `List ℕ`. -/
def decodeRaw (w m : ℕ) (ds : List ℕ) : Except CodecError (List ℕ) :=
  if hm : IsSupportedModulus w m then
    match validateDigits m ds with
    | none => Except.error CodecError.invalidDigit
    | some digits =>
        match decode w m hm digits with
        | Except.error err => Except.error err
        | Except.ok bytes => Except.ok (bytes.val.map Fin.val)
  else
    Except.error CodecError.unsupportedModulus

/-- Definitional expansion of `decodeRaw`. -/
theorem decodeRaw_def (w m : ℕ) (ds : List ℕ) :
    decodeRaw w m ds =
      if hm : IsSupportedModulus w m then
        match validateDigits m ds with
        | none => Except.error CodecError.invalidDigit
        | some digits =>
            match decode w m hm digits with
            | Except.error err => Except.error err
            | Except.ok bytes => Except.ok (bytes.val.map Fin.val)
      else
        Except.error CodecError.unsupportedModulus :=
  rfl

private theorem validateByte_of_lt {b : ℕ} (hb : b < 256) :
    validateByte b = some ⟨b, hb⟩ := by
  rw [validateByte_def]
  split_ifs
  rfl

private theorem validateBytesList_of_forall_lt :
    ∀ (bs : List ℕ), (∀ b ∈ bs, b < 256) →
      ∃ bytes : List (Fin 256), validateBytesList bs = some bytes ∧ bytes.map Fin.val = bs
  | [], _ => ⟨[], rfl, rfl⟩
  | b :: bs, h => by
      have hb : b < 256 := h b List.mem_cons_self
      obtain ⟨bytes, hList, hMap⟩ :=
        validateBytesList_of_forall_lt bs (fun x hx ↦ h x (List.mem_cons_of_mem b hx))
      refine ⟨⟨b, hb⟩ :: bytes, ?_, ?_⟩
      · rw [validateBytesList_cons, validateByte_of_lt hb, hList]
      · rw [List.map_cons, hMap]

private theorem validateByteString_of_valid {w : ℕ} {bs : List ℕ}
    (hb : ∀ b ∈ bs, b < 256) (hlen : bs.length < 2 ^ w) :
    ∃ bytes : ByteString w,
      validateByteString w bs = Except.ok bytes ∧ bytes.val.map Fin.val = bs := by
  obtain ⟨rawBytes, hList, hMap⟩ := validateBytesList_of_forall_lt bs hb
  have hRawLen : rawBytes.length < 2 ^ w := by
    have hLenEq : rawBytes.length = bs.length := by
      rw [← List.length_map Fin.val, hMap]
    omega
  refine ⟨⟨rawBytes, hRawLen⟩, ?_, hMap⟩
  rw [validateByteString_def, hList]
  dsimp only
  split_ifs
  rfl

private theorem validateDigit_of_lt {m d : ℕ} (hd : d < m) :
    validateDigit m d = some ⟨d, hd⟩ := by
  rw [validateDigit_def]
  split_ifs
  rfl

private theorem validateDigits_map_val (m : ℕ) :
    ∀ (digits : List (Fin m)), validateDigits m (digits.map Fin.val) = some digits
  | [] => rfl
  | d :: ds => by
      rw [List.map_cons, validateDigits_cons, validateDigit_of_lt d.isLt,
        validateDigits_map_val m ds]

private theorem validateDigits_of_forall_lt (m : ℕ) :
    ∀ (ds : List ℕ), (∀ d ∈ ds, d < m) →
      ∃ digits : List (Fin m), validateDigits m ds = some digits
  | [], _ => ⟨[], rfl⟩
  | d :: ds, h => by
      have hd : d < m := h d List.mem_cons_self
      obtain ⟨digits, hList⟩ :=
        validateDigits_of_forall_lt m ds (fun x hx ↦ h x (List.mem_cons_of_mem d hx))
      refine ⟨⟨d, hd⟩ :: digits, ?_⟩
      rw [validateDigits_cons, validateDigit_of_lt hd, hList]

private theorem validateDigits_append (m : ℕ) :
    ∀ {ds₁ ds₂ : List ℕ} {digits₁ digits₂ : List (Fin m)},
      validateDigits m ds₁ = some digits₁ →
      validateDigits m ds₂ = some digits₂ →
      validateDigits m (ds₁ ++ ds₂) = some (digits₁ ++ digits₂)
  | [], ds₂, digits₁, digits₂, h₁, h₂ => by
      rw [validateDigits_nil] at h₁
      cases h₁
      exact h₂
  | d :: ds₁, ds₂, digits₁, digits₂, h₁, h₂ => by
      rw [validateDigits_cons] at h₁
      cases hd : validateDigit m d with
      | none =>
        rw [hd] at h₁
        cases h₁
      | some d' =>
        rw [hd] at h₁
        cases hds : validateDigits m ds₁ with
        | none =>
          rw [hds] at h₁
          cases h₁
        | some ds₁' =>
          rw [hds] at h₁
          cases h₁
          rw [List.cons_append, validateDigits_cons, hd, validateDigits_append m hds h₂]
          rfl

/-- Suffix-tolerant roundtrip theorem for the plain natural-number codec entrypoints `encodeRaw`
and `decodeRaw` at word width `w`. -/
theorem decodeRaw_encodeRaw_append {w m : ℕ} (hm : IsSupportedModulus w m)
    {bs suffix : List ℕ} (hb : ∀ b ∈ bs, b < 256) (hlen : bs.length < 2 ^ w)
    (ht : ∀ d ∈ suffix, d < m) :
    ∃ out, encodeRaw w m bs = Except.ok out ∧ decodeRaw w m (out ++ suffix) = Except.ok bs := by
  obtain ⟨bytes, hValBytes, hMapBytes⟩ := validateByteString_of_valid hb hlen
  obtain ⟨suffixDigits, hValSuffix⟩ := validateDigits_of_forall_lt m suffix ht
  let out : List ℕ := (encode w m hm bytes).map Fin.val
  refine ⟨out, ?_, ?_⟩
  · rw [encodeRaw_def]
    split_ifs
    rw [hValBytes]
  · have hValAll :
        validateDigits m (out ++ suffix) = some (encode w m hm bytes ++ suffixDigits) :=
      validateDigits_append m (validateDigits_map_val m (encode w m hm bytes)) hValSuffix
    rw [decodeRaw_def]
    split_ifs
    rw [hValAll]
    dsimp only
    rw [decode_encode_append w m hm bytes suffixDigits]
    dsimp only
    rw [hMapBytes]

/-! ### Asymptotic Payload Rate -/

/-- Asymptotic payload rate `Real.logb m 256` (in base-`m` digits per byte). -/
noncomputable def asymptoticRate (m : ℝ) : ℝ :=
  Real.logb m 256

/-- Definitional expansion of `asymptoticRate`. -/
theorem asymptoticRate_def (m : ℝ) : asymptoticRate m = Real.logb m 256 :=
  rfl

/-- Change-of-base identity for the asymptotic payload rate: for `1 < m`,
`asymptoticRate m = 8 / Real.logb 2 m`. -/
theorem asymptoticRate_eq_eight_div {m : ℝ} (hm : 1 < m) :
    asymptoticRate m = 8 / Real.logb 2 m := by
  have hm0 : m ≠ 0 := by linarith
  have hm1 : m ≠ 1 := by linarith
  have hmNeg1 : m ≠ -1 := by linarith
  have hlogPos : 0 < Real.logb 2 m := Real.logb_pos (by norm_num) hm
  rw [asymptoticRate_def, eq_div_iff hlogPos.ne', mul_comm, Real.mul_logb hm0 hm1 hmNeg1]
  have h256 : (256 : ℝ) = (2 : ℝ) ^ (8 : ℝ) := by norm_num
  rw [h256, Real.logb_rpow (by norm_num) (by norm_num)]

/-- Strict compression regime: for `256 < m`, the asymptotic payload rate satisfies
`asymptoticRate m < 1`. -/
theorem asymptoticRate_lt_one_of_gt {m : ℝ} (hm : 256 < m) :
    asymptoticRate m < 1 := by
  rw [asymptoticRate_def, Real.logb_lt_iff_lt_rpow (by linarith) (by norm_num), Real.rpow_one]
  exact hm

/-- Non-contractive regime: for `1 < m ≤ 256`, the asymptotic payload rate satisfies
`1 ≤ asymptoticRate m`. -/
theorem one_le_asymptoticRate_of_le {m : ℝ} (hm1 : 1 < m) (hm2 : m ≤ 256) :
    1 ≤ asymptoticRate m := by
  rw [asymptoticRate_def, Real.le_logb_iff_rpow_le hm1 (by norm_num), Real.rpow_one]
  exact hm2

end Papers.arxiv_2603_23364
