module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuma Imamura, "Bootstrapping Mutual
   Attestation with Kleene's Second Recursion Theorem", arXiv:2608.20671 (v1),
   https://arxiv.org/abs/2608.20671v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Notation
public import Mathlib.Tactic.SplitIfs

/-!
# RFC 4648 Base64 and Canonical Record Serialization

This module formalizes the canonical record serialization and Base64 codec underlying the
`PyReflect` and `NixReflect` transpilers in Section 2.2 and Appendix C of Takuma Imamura,
*Bootstrapping Mutual Attestation with Kleene's Second
Recursion Theorem* (`arXiv:2608.20671v1`):

1. **RFC 4648 Base64 codec**: `encodeBase64` and `decodeBase64` with unconditional round-trip
   decodability `decodeBase64_encodeBase64`, exact length formula `encodeBase64_length`, and
   delimiter disjointness `encodeBase64_ne_quote`.
2. **Arbitrary-precision canonical record framing**: unsigned base-128 (`LEB128`) length framing
   (`encodeVarint`, `decodeVarint`), chunk/entry codecs (`encodeChunk`, `decodeChunk`,
   `encodeEntries`, `decodeEntries`), and `CanonicalRecord` serialization (`encodeRecord`,
   `decodeRecord`) with unconditional round-trip decoding `decodeRecord_encodeRecord` and explicit
   linear byte-size bounds `encodeRecord_length_bounds`.

## Main declarations

- `Papers.arxiv_2608_20671.Bytes`
- `Papers.arxiv_2608_20671.base64Char`, `Papers.arxiv_2608_20671.unbase64Char`,
  `Papers.arxiv_2608_20671.encodeBase64`, `Papers.arxiv_2608_20671.decodeBase64`,
  `Papers.arxiv_2608_20671.decodeBase64_encodeBase64`,
  `Papers.arxiv_2608_20671.encodeBase64_length`,
  `Papers.arxiv_2608_20671.encodeBase64_ne_quote`
- `Papers.arxiv_2608_20671.CanonicalRecord`,
  `Papers.arxiv_2608_20671.encodeVarint`, `Papers.arxiv_2608_20671.decodeVarint`,
  `Papers.arxiv_2608_20671.encodeChunk`, `Papers.arxiv_2608_20671.decodeChunk`,
  `Papers.arxiv_2608_20671.encodeEntries`, `Papers.arxiv_2608_20671.decodeEntries`,
  `Papers.arxiv_2608_20671.encodeRecord`, `Papers.arxiv_2608_20671.decodeRecord`,
  `Papers.arxiv_2608_20671.decodeRecord_encodeRecord`,
  `Papers.arxiv_2608_20671.encodeRecord_length_bounds`

## Source correspondence

- `main.tex` (`arXiv:2608.20671v1`):
  - `\label{sec:transpiler}` (lines 291–295) & `\label{app:design}` (lines 1170–1187):
    `CanonicalRecord`, `encodeBase64`, `decodeBase64`, `decodeBase64_encodeBase64`,
    `encodeRecord`, `decodeRecord`, `decodeRecord_encodeRecord`, `encodeRecord_length_bounds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_20671

/-- A raw byte sequence (`List UInt8`) representing source text or serialized data. -/
abbrev Bytes := List UInt8

/-! ### RFC 4648 Base64 Codec -/

/-- RFC 4648 Base64 alphabet character byte for a 6-bit value `n < 64`. -/
def base64Char (n : ℕ) : UInt8 :=
  if n < 26 then UInt8.ofNat (65 + n)
  else if n < 52 then UInt8.ofNat (97 + (n - 26))
  else if n < 62 then UInt8.ofNat (48 + (n - 52))
  else if n = 62 then 43
  else 47

/-- Inverse RFC 4648 Base64 sextet lookup for an ASCII byte. -/
def unbase64Char (b : UInt8) : Option ℕ :=
  if 65 ≤ b.toNat ∧ b.toNat ≤ 90 then some (b.toNat - 65)
  else if 97 ≤ b.toNat ∧ b.toNat ≤ 122 then some (b.toNat - 97 + 26)
  else if 48 ≤ b.toNat ∧ b.toNat ≤ 57 then some (b.toNat - 48 + 52)
  else if b.toNat = 43 then some 62
  else if b.toNat = 47 then some 63
  else none

private lemma unbase64Char_base64Char {n : ℕ} (hn : n < 64) :
    unbase64Char (base64Char n) = some n := by
  by_cases h1 : n < 26
  · have hb : (base64Char n).toNat = 65 + n := by
      simp only [base64Char, h1, ↓reduceIte, UInt8.toNat_ofNat']; omega
    unfold unbase64Char; rw [hb]
    split_ifs <;> first | omega | (congr 1; omega)
  · by_cases h2 : n < 52
    · have hb : (base64Char n).toNat = 97 + (n - 26) := by
        simp only [base64Char, h1, h2, ↓reduceIte, UInt8.toNat_ofNat']; omega
      unfold unbase64Char; rw [hb]
      split_ifs <;> first | omega | (congr 1; omega)
    · by_cases h3 : n < 62
      · have hb : (base64Char n).toNat = 48 + (n - 52) := by
          simp only [base64Char, h1, h2, h3, ↓reduceIte, UInt8.toNat_ofNat']; omega
        unfold unbase64Char; rw [hb]
        split_ifs <;> first | omega | (congr 1; omega)
      · by_cases h4 : n = 62
        · subst h4; rfl
        · have h5 : n = 63 := by omega
          subst h5; rfl

private lemma base64Char_ne_quote (n : ℕ) : base64Char n ≠ 39 := by
  unfold base64Char
  intro h
  have h' := congrArg UInt8.toNat h
  have h39 : (39 : UInt8).toNat = 39 := rfl
  rw [h39] at h'
  split_ifs at h'
  · rw [UInt8.toNat_ofNat'] at h'; omega
  · rw [UInt8.toNat_ofNat'] at h'; omega
  · rw [UInt8.toNat_ofNat'] at h'; omega
  · have h43 : (43 : UInt8).toNat = 43 := rfl
    rw [h43] at h'; omega
  · have h47 : (47 : UInt8).toNat = 47 := rfl
    rw [h47] at h'; omega

private lemma base64Char_ne_pad (n : ℕ) : base64Char n ≠ 61 := by
  unfold base64Char
  intro h
  have h' := congrArg UInt8.toNat h
  have h61 : (61 : UInt8).toNat = 61 := rfl
  rw [h61] at h'
  split_ifs at h'
  · rw [UInt8.toNat_ofNat'] at h'; omega
  · rw [UInt8.toNat_ofNat'] at h'; omega
  · rw [UInt8.toNat_ofNat'] at h'; omega
  · have h43 : (43 : UInt8).toNat = 43 := rfl
    rw [h43] at h'; omega
  · have h47 : (47 : UInt8).toNat = 47 := rfl
    rw [h47] at h'; omega

/-- Encode an arbitrary byte list into an ASCII Base64 byte list (`4 * ⌈len / 3⌉` bytes). -/
def encodeBase64 : Bytes → Bytes
  | [] => []
  | [b0] =>
      let n := b0.toNat
      [base64Char (n / 4), base64Char ((n % 4) * 16), 61, 61]
  | [b0, b1] =>
      let n := b0.toNat * 256 + b1.toNat
      [base64Char (n / 1024), base64Char ((n / 16) % 64), base64Char ((n % 16) * 4), 61]
  | b0 :: b1 :: b2 :: rest =>
      let n := b0.toNat * 65536 + b1.toNat * 256 + b2.toNat
      base64Char (n / 262144) :: base64Char ((n / 4096) % 64) ::
        base64Char ((n / 64) % 64) :: base64Char (n % 64) :: encodeBase64 rest

/-- Decode an ASCII Base64 byte list back to its raw bytes. -/
def decodeBase64 : Bytes → Option Bytes
  | [] => some []
  | [_] => none
  | [_, _] => none
  | [_, _, _] => none
  | c0 :: c1 :: c2 :: c3 :: rest =>
      if rest.isEmpty && c2 == 61 && c3 == 61 then do
        let v0 ← unbase64Char c0
        let v1 ← unbase64Char c1
        some [UInt8.ofNat (v0 * 4 + v1 / 16)]
      else if rest.isEmpty && c3 == 61 then do
        let v0 ← unbase64Char c0
        let v1 ← unbase64Char c1
        let v2 ← unbase64Char c2
        let n := v0 * 1024 + v1 * 16 + v2 / 4
        some [UInt8.ofNat (n / 256), UInt8.ofNat (n % 256)]
      else do
        let v0 ← unbase64Char c0
        let v1 ← unbase64Char c1
        let v2 ← unbase64Char c2
        let v3 ← unbase64Char c3
        let tail ← decodeBase64 rest
        let n := v0 * 262144 + v1 * 4096 + v2 * 64 + v3
        some (UInt8.ofNat (n / 65536) :: UInt8.ofNat ((n / 256) % 256) ::
          UInt8.ofNat (n % 256) :: tail)

private lemma decodeBase64_encodeBase64_one (b0 : UInt8) :
    decodeBase64 (encodeBase64 [b0]) = some [b0] := by
  have hb0 : b0.toNat < 256 := UInt8.toNat_lt b0
  have hc0 : unbase64Char (base64Char (b0.toNat / 4)) = some (b0.toNat / 4) :=
    unbase64Char_base64Char (by omega)
  have hc1 : unbase64Char (base64Char ((b0.toNat % 4) * 16)) = some ((b0.toNat % 4) * 16) :=
    unbase64Char_base64Char (by omega)
  dsimp only [encodeBase64, decodeBase64]
  simp only [List.isEmpty_nil, beq_self_eq_true, Bool.and_self, ↓reduceIte,
    hc0, hc1, Bind.bind, Option.bind]
  congr 1; congr 1
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat']
  omega

private lemma decodeBase64_encodeBase64_two (b0 b1 : UInt8) :
    decodeBase64 (encodeBase64 [b0, b1]) = some [b0, b1] := by
  have hb0 : b0.toNat < 256 := UInt8.toNat_lt b0
  have hb1 : b1.toNat < 256 := UInt8.toNat_lt b1
  let n := b0.toNat * 256 + b1.toNat
  have hc0 : unbase64Char (base64Char (n / 1024)) = some (n / 1024) :=
    unbase64Char_base64Char (by omega)
  have hc1 : unbase64Char (base64Char ((n / 16) % 64)) = some ((n / 16) % 64) :=
    unbase64Char_base64Char (by omega)
  have hc2 : unbase64Char (base64Char ((n % 16) * 4)) = some ((n % 16) * 4) :=
    unbase64Char_base64Char (by omega)
  have hne2 : (base64Char ((n % 16) * 4) == 61) = false :=
    beq_false_of_ne (base64Char_ne_pad _)
  dsimp only [encodeBase64]
  dsimp only [n] at hc0 hc1 hc2 hne2
  dsimp only [decodeBase64]
  simp only [List.isEmpty_nil, hne2, beq_self_eq_true, Bool.and_false,
    Bool.false_and, Bool.and_self, Bool.false_eq_true, ↓reduceIte, hc0, hc1, hc2,
    Bind.bind, Option.bind]
  congr 1
  refine List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, rfl⟩⟩
  · apply UInt8.toNat_inj.mp; rw [UInt8.toNat_ofNat']; omega
  · apply UInt8.toNat_inj.mp; rw [UInt8.toNat_ofNat']; omega

private lemma decodeBase64_encodeBase64_three (b0 b1 b2 : UInt8) (rest : Bytes)
    (ih : decodeBase64 (encodeBase64 rest) = some rest) :
    decodeBase64 (encodeBase64 (b0 :: b1 :: b2 :: rest)) = some (b0 :: b1 :: b2 :: rest) := by
  have hb0 : b0.toNat < 256 := UInt8.toNat_lt b0
  have hb1 : b1.toNat < 256 := UInt8.toNat_lt b1
  have hb2 : b2.toNat < 256 := UInt8.toNat_lt b2
  let n := b0.toNat * 65536 + b1.toNat * 256 + b2.toNat
  have hc0 : unbase64Char (base64Char (n / 262144)) = some (n / 262144) :=
    unbase64Char_base64Char (by omega)
  have hc1 : unbase64Char (base64Char ((n / 4096) % 64)) = some ((n / 4096) % 64) :=
    unbase64Char_base64Char (by omega)
  have hc2 : unbase64Char (base64Char ((n / 64) % 64)) = some ((n / 64) % 64) :=
    unbase64Char_base64Char (by omega)
  have hc3 : unbase64Char (base64Char (n % 64)) = some (n % 64) :=
    unbase64Char_base64Char (by omega)
  have hne3 : (base64Char (n % 64) == 61) = false :=
    beq_false_of_ne (base64Char_ne_pad _)
  dsimp only [encodeBase64]
  dsimp only [n] at hc0 hc1 hc2 hc3 hne3
  dsimp only [decodeBase64]
  simp only [hne3, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    hc0, hc1, hc2, hc3, ih, Bind.bind, Option.bind]
  congr 1
  refine List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, rfl⟩⟩⟩
  · apply UInt8.toNat_inj.mp; rw [UInt8.toNat_ofNat']; omega
  · apply UInt8.toNat_inj.mp; rw [UInt8.toNat_ofNat']; omega
  · apply UInt8.toNat_inj.mp; rw [UInt8.toNat_ofNat']; omega

/-- Exact round-trip decoding for `encodeBase64` / `decodeBase64`. -/
@[simp]
theorem decodeBase64_encodeBase64 : ∀ b : Bytes, decodeBase64 (encodeBase64 b) = some b
  | [] => by rfl
  | [b0] => decodeBase64_encodeBase64_one b0
  | [b0, b1] => decodeBase64_encodeBase64_two b0 b1
  | b0 :: b1 :: b2 :: rest =>
      decodeBase64_encodeBase64_three b0 b1 b2 rest (decodeBase64_encodeBase64 rest)

/-- Exact Base64 output length formula: `|(encodeBase64 b)| = 4 * ((|b| + 2) / 3)`. -/
@[simp]
theorem encodeBase64_length : ∀ b : Bytes, (encodeBase64 b).length = 4 * ((b.length + 2) / 3)
  | [] => by rfl
  | [_] => by simp [encodeBase64]
  | [_, _] => by simp [encodeBase64]
  | _ :: _ :: _ :: rest => by
      dsimp only [encodeBase64, List.length_cons]
      rw [encodeBase64_length rest]
      omega

/-- Every byte emitted by `encodeBase64` is distinct from the ASCII single quote `39` (`'`). -/
theorem encodeBase64_ne_quote : ∀ (b : Bytes) (c : UInt8), c ∈ encodeBase64 b → c ≠ 39
  | [], _, hc => by cases hc
  | [b0], c, hc => by
      have h61 : (61 : UInt8) ≠ 39 := fun h ↦ by
        have := congrArg UInt8.toNat h; change 61 = 39 at this; omega
      dsimp only [encodeBase64] at hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · exact base64Char_ne_quote _
      · exact base64Char_ne_quote _
      · exact h61
      · exact h61
  | [b0, b1], c, hc => by
      have h61 : (61 : UInt8) ≠ 39 := fun h ↦ by
        have := congrArg UInt8.toNat h; change 61 = 39 at this; omega
      dsimp only [encodeBase64] at hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · exact base64Char_ne_quote _
      · exact base64Char_ne_quote _
      · exact base64Char_ne_quote _
      · exact h61
  | b0 :: b1 :: b2 :: rest, c, hc => by
      dsimp only [encodeBase64] at hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | rfl | rfl | rfl | hrest
      · exact base64Char_ne_quote _
      · exact base64Char_ne_quote _
      · exact base64Char_ne_quote _
      · exact base64Char_ne_quote _
      · exact encodeBase64_ne_quote rest c hrest

/-! ### Arbitrary-Precision Canonical Record Framing -/

/-- Canonical record $\mathcal{D} = \langle \mathcal{N}, \{N \mapsto \widehat{P}_N\}, H, F \rangle$
packaged into every emitted node (`\label{app:design}`, line 1174). -/
structure CanonicalRecord where
  /-- Shared header bytes `H`. -/
  header : Bytes
  /-- Shared reconstruction framework bytes `F`. -/
  framework : Bytes
  /-- Association list of `(nodeId, rewrittenBody)` entries. -/
  entries : List (Bytes × Bytes)
  deriving DecidableEq

/-- Unsigned base-128 (`LEB128`) arbitrary-precision byte encoding of a natural number `n`. -/
def encodeVarint (n : ℕ) : Bytes :=
  if n < 128 then
    [UInt8.ofNat n]
  else
    UInt8.ofNat (128 + n % 128) :: encodeVarint (n / 128)
termination_by n

/-- Decode an unsigned base-128 (`LEB128`) integer prefix from a byte stream. -/
def decodeVarint : Bytes → Option (ℕ × Bytes)
  | [] => none
  | b :: rest =>
      if b.toNat < 128 then
        some (b.toNat, rest)
      else do
        let (hi, rest') ← decodeVarint rest
        some ((b.toNat - 128) + 128 * hi, rest')

private lemma decodeVarint_encodeVarint :
    ∀ (n : ℕ) (rest : Bytes), decodeVarint (encodeVarint n ++ rest) = some (n, rest) :=
  fun n rest ↦ by
    rw [encodeVarint]
    split_ifs with h
    · simp only [List.cons_append, List.nil_append, decodeVarint, UInt8.toNat_ofNat']
      have hmod : n % 256 = n := by omega
      rw [hmod]
      simp [h]
    · simp only [List.cons_append, decodeVarint, UInt8.toNat_ofNat']
      have hmod : (128 + n % 128) % 256 = 128 + n % 128 := by omega
      have hge : ¬ (128 + n % 128 < 128) := by omega
      rw [hmod]
      simp only [hge, ↓reduceIte, decodeVarint_encodeVarint (n / 128) rest, Bind.bind, Option.bind]
      congr 1; congr 1; omega
termination_by n => n

private lemma encodeVarint_length_bounds :
    ∀ n : ℕ, 1 ≤ (encodeVarint n).length ∧ (encodeVarint n).length ≤ n + 1 := fun n ↦ by
  rw [encodeVarint]
  split_ifs with h
  · simp
  · simp only [List.length_cons]
    have ih := encodeVarint_length_bounds (n / 128)
    omega
termination_by n => n

/-- Serialize a byte slice with an arbitrary-precision `encodeVarint` length prefix. -/
def encodeChunk (b : Bytes) : Bytes :=
  encodeVarint b.length ++ b

/-- Parse a length-prefixed byte slice. -/
def decodeChunk (buf : Bytes) : Option (Bytes × Bytes) := do
  let (len, rest) ← decodeVarint buf
  if len ≤ rest.length then
    some (rest.take len, rest.drop len)
  else
    none

private lemma decodeChunk_encodeChunk (b r : Bytes) :
    decodeChunk (encodeChunk b ++ r) = some (b, r) := by
  rw [encodeChunk, List.append_assoc, decodeChunk, decodeVarint_encodeVarint]
  simp

private lemma encodeChunk_length_bounds (b : Bytes) :
    b.length + 1 ≤ (encodeChunk b).length ∧ (encodeChunk b).length ≤ 2 * b.length + 1 := by
  rw [encodeChunk, List.length_append]
  have hb := encodeVarint_length_bounds b.length
  omega

/-- Serialize a list of `(nodeId, rewrittenBody)` pairs. -/
def encodeEntries : List (Bytes × Bytes) → Bytes
  | [] => []
  | (k, v) :: rest => encodeChunk k ++ encodeChunk v ++ encodeEntries rest

/-- Parse a given number `count` of `(nodeId, rewrittenBody)` pairs. -/
def decodeEntries : ℕ → Bytes → Option (List (Bytes × Bytes) × Bytes)
  | 0, buf => some ([], buf)
  | count + 1, buf => do
      let (k, r1) ← decodeChunk buf
      let (v, r2) ← decodeChunk r1
      let (tail, r3) ← decodeEntries count r2
      some ((k, v) :: tail, r3)

private lemma decodeEntries_encodeEntries (es : List (Bytes × Bytes)) (rest : Bytes) :
    decodeEntries es.length (encodeEntries es ++ rest) = some (es, rest) := by
  induction es with
  | nil => rfl
  | cons p tail ih =>
    rcases p with ⟨k, v⟩
    rw [List.length_cons, encodeEntries, List.append_assoc, List.append_assoc, decodeEntries,
      decodeChunk_encodeChunk]
    change (do let (v', r2) ← decodeChunk (encodeChunk v ++ (encodeEntries tail ++ rest))
               let (t', r3) ← decodeEntries tail.length r2
               some ((k, v') :: t', r3)) = some ((k, v) :: tail, rest)
    rw [decodeChunk_encodeChunk]
    change (do let (t', r3) ← decodeEntries tail.length (encodeEntries tail ++ rest)
               some ((k, v) :: t', r3)) = some ((k, v) :: tail, rest)
    rw [ih]
    rfl

private lemma encodeEntries_length_bounds (es : List (Bytes × Bytes)) :
    (es.map fun p ↦ p.1.length + p.2.length).sum ≤ (encodeEntries es).length ∧
      (encodeEntries es).length ≤
        2 * es.length + 2 * (es.map fun p ↦ p.1.length + p.2.length).sum := by
  induction es with
  | nil => simp [encodeEntries]
  | cons p tail ih =>
    rcases p with ⟨k, v⟩
    simp only [encodeEntries, List.length_append, List.length_cons, List.map_cons, List.sum_cons]
    have hk := encodeChunk_length_bounds k
    have hv := encodeChunk_length_bounds v
    omega

/-- Canonical Base64-encoded serialization $d$ of a `CanonicalRecord`. -/
def encodeRecord (D : CanonicalRecord) : Bytes :=
  encodeBase64 (encodeChunk D.header ++ encodeChunk D.framework ++
    encodeVarint D.entries.length ++ encodeEntries D.entries)

/-- Decode a `CanonicalRecord` from its Base64-encoded serialization $d$. -/
def decodeRecord (d : Bytes) : Option CanonicalRecord := do
  let raw ← decodeBase64 d
  let (hdr, r1) ← decodeChunk raw
  let (fw, r2) ← decodeChunk r1
  let (cnt, r3) ← decodeVarint r2
  let (es, r4) ← decodeEntries cnt r3
  if r4.isEmpty then
    some { header := hdr, framework := fw, entries := es }
  else
    none

/-- **Exact Round-Trip Decoding** for canonical Base64-encoded records. -/
@[simp]
theorem decodeRecord_encodeRecord (D : CanonicalRecord) :
    decodeRecord (encodeRecord D) = some D := by
  rw [encodeRecord, decodeRecord, List.append_assoc, List.append_assoc]
  change (do let raw ← decodeBase64 (encodeBase64 _)
             let (hdr, r1) ← decodeChunk raw
             let (fw, r2) ← decodeChunk r1
             let (cnt, r3) ← decodeVarint r2
             let (es, r4) ← decodeEntries cnt r3
             if r4.isEmpty then some { header := hdr, framework := fw, entries := es } else none) =
    some D
  rw [decodeBase64_encodeBase64]
  change (do let (hdr, r1) ← decodeChunk (encodeChunk D.header ++
               (encodeChunk D.framework ++
                 (encodeVarint D.entries.length ++ encodeEntries D.entries)))
             let (fw, r2) ← decodeChunk r1
             let (cnt, r3) ← decodeVarint r2
             let (es, r4) ← decodeEntries cnt r3
             if r4.isEmpty then some { header := hdr, framework := fw, entries := es } else none) =
    some D
  rw [decodeChunk_encodeChunk]
  change (do let (fw, r2) ← decodeChunk (encodeChunk D.framework ++
               (encodeVarint D.entries.length ++ encodeEntries D.entries))
             let (cnt, r3) ← decodeVarint r2
             let (es, r4) ← decodeEntries cnt r3
             if r4.isEmpty then
               some { header := D.header, framework := fw, entries := es } else none) = some D
  rw [decodeChunk_encodeChunk]
  change (do let (cnt, r3) ← decodeVarint (encodeVarint D.entries.length ++ encodeEntries D.entries)
             let (es, r4) ← decodeEntries cnt r3
             if r4.isEmpty then
               some { header := D.header, framework := D.framework, entries := es } else none) =
    some D
  rw [decodeVarint_encodeVarint]
  have hnil : encodeEntries D.entries = encodeEntries D.entries ++ [] := (List.append_nil _).symm
  change (do let (es, r4) ← decodeEntries D.entries.length (encodeEntries D.entries)
             if r4.isEmpty then
               some { header := D.header, framework := D.framework, entries := es } else none) =
    some D
  rw [hnil, decodeEntries_encodeEntries D.entries []]
  cases D; rfl

/-- Explicit linear lower and upper bounds on `|(encodeRecord D)|` in terms of the header,
framework, entry count, and entry byte lengths. -/
theorem encodeRecord_length_bounds (D : CanonicalRecord) :
    (D.entries.map fun p ↦ p.1.length + p.2.length).sum ≤ (encodeRecord D).length ∧
      (encodeRecord D).length ≤
        4 * D.header.length + 4 * D.framework.length + 6 * D.entries.length +
          4 * (D.entries.map fun p ↦ p.1.length + p.2.length).sum + 10 := by
  rw [encodeRecord, encodeBase64_length]
  simp only [List.length_append]
  have hh := encodeChunk_length_bounds D.header
  have hf := encodeChunk_length_bounds D.framework
  have hc := encodeVarint_length_bounds D.entries.length
  have he := encodeEntries_length_bounds D.entries
  omega

/-- Every byte in `encodeRecord D` is distinct from the ASCII single quote `39` (`'`). -/
theorem encodeRecord_ne_quote (D : CanonicalRecord) (c : UInt8) (hc : c ∈ encodeRecord D) :
    c ≠ 39 :=
  encodeBase64_ne_quote _ c hc

end Papers.arxiv_2608_20671
