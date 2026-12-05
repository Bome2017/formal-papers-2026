module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmytro Diikun, "CA-less Mutual Co-Signing
   of Documents over a Unidirectional Visual Channel with Transported Hardware Attestation",
   arXiv:2608.25144, https://arxiv.org/abs/2608.25144. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Primitives.ByteString
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Ring

/-!
# Canonical Field Encoding and Separator-Injection Defense

This module formalizes Section 5.1, Section 5.6, Lemma 1 (`lem:inj`), Remark 2 (`rem:domain`),
and Appendix B of Dmytro Diikun, *"CA-less Mutual Co-Signing of Documents over a Unidirectional
Visual Channel with Transported Hardware Attestation"* (`arXiv:2608.25144`).

## Main definitions

* `Papers.arxiv_2608_25144.rsByte`, `usByte`, `colonByte`, `newlineByte`: ASCII control and
  delimiter bytes (`0x1E`, `0x1F`, `0x3A`, `0x0A`).
* `Papers.arxiv_2608_25144.hexEncode`: injective lowercase ASCII hex serialization of byte
  strings, guaranteed free of `:`/`RS`/`US`.
* `Papers.arxiv_2608_25144.SlotKind`, `FieldSchema`, `FieldVector`: fixed-arity schemas of
  simple and two-sub-field compound slots.
* `Papers.arxiv_2608_25144.escapeByte`, `escapeBytes`, `encodeEscaped`, `decodeEscaped`,
  `Admissible`: control-byte-escaped serialization and its admissible domain.
* `Papers.arxiv_2608_25144.encodeTLVField`, `encodeTLV`, `decodeTLV`, `encodeDomainTLV`:
  length-prefixed (`<byte-length>:<value>\n`) serialization.
* `Papers.arxiv_2608_25144.encodeEscapedTrailing`, `CompositeRecord`, `encodeCompositeRecord`:
  the 39-field composite `finalHash` record (31 fields without `B`-block, 39 fields with `B`-block)
  from Section 5.6 and Appendix B.

## Main results

* `Papers.arxiv_2608_25144.bytesToBitsBE_injective`: big-endian byte-to-bit serialization is
  injective.
* `Papers.arxiv_2608_25144.decodeEscaped_encodeEscaped`,
  `Papers.arxiv_2608_25144.encodeEscaped_injective_on_admissible`,
  `Papers.arxiv_2608_25144.lemma1_encoding_injectivity`: Lemma 1 (`lem:inj`), explicit
  decodability and injectivity of `encodeEscaped` on the admissible domain.
* `Papers.arxiv_2608_25144.escapeBytes_collision_outside_admissible`,
  `Papers.arxiv_2608_25144.encodeEscaped_compound_collision_outside_admissible`: sharpness of
  the admissible-domain restriction (Remark 2).
* `Papers.arxiv_2608_25144.decodeTLV_encodeTLV`, `Papers.arxiv_2608_25144.encodeTLV_injective`,
  `Papers.arxiv_2608_25144.encodeDomainTLV_injective`: unconditional injectivity of
  length-prefixed (TLV) serialization (Section 5.1, Remark 2, Appendix A).
* `Papers.arxiv_2608_25144.encodeCompositeRecord_injective`: injectivity of the 39-field
  composite verification record encoding on the admissible domain (Section 5.6, Appendix B).
-/

public section

namespace Papers.arxiv_2608_25144

open Cslib.Crypto

/-! ### Delimiter bytes and ASCII helpers -/

/-- Record separator `RS` (ASCII 30, `0x1E`), separating top-level fields. -/
@[expose] def rsByte : Byte := ⟨30, by decide⟩

/-- Unit separator `US` (ASCII 31, `0x1F`), separating sub-fields inside a compound slot. -/
@[expose] def usByte : Byte := ⟨31, by decide⟩

/-- Colon separator `:` (ASCII 58, `0x3A`), used in signed message templates and TLV headers. -/
@[expose] def colonByte : Byte := ⟨58, by decide⟩

/-- Newline delimiter `\n` (ASCII 10, `0x0A`), terminating length-prefixed (TLV) entries. -/
@[expose] def newlineByte : Byte := ⟨10, by decide⟩

/-- ASCII uppercase `'A'` (65, `0x41`), role prefix for party `A`. -/
@[expose] def asciiAByte : Byte := ⟨65, by decide⟩

/-- ASCII uppercase `'B'` (66, `0x42`), role prefix for party `B`. -/
@[expose] def asciiBByte : Byte := ⟨66, by decide⟩

/-- UTF-8 byte serialization of a Lean `String` as `List Cslib.Crypto.Byte`. -/
@[expose] def utf8Bytes (s : String) : List Byte :=
  s.toUTF8.toList.map fun b => ⟨b.toNat, b.toFin.isLt⟩

theorem rsByte_ne_usByte : rsByte ≠ usByte := by decide
theorem asciiAByte_ne_asciiBByte : asciiAByte ≠ asciiBByte := by decide

/-- Big-endian bit serialization of byte lists is injective. -/
theorem bytesToBitsBE_injective : Function.Injective bytesToBitsBE := by
  intro xs ys h
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have hlen := congrArg List.length h
      simp [length_bytesToBitsBE] at hlen
  | cons x xs ih =>
    cases ys with
    | nil =>
      have hlen := congrArg List.length h
      simp [length_bytesToBitsBE] at hlen
    | cons y ys =>
      simp only [bytesToBitsBE] at h
      have hlenx : (byteBitsBE x).length = 8 := Cslib.BitString.length_binaryWord x.isLt
      have hleny : (byteBitsBE y).length = 8 := Cslib.BitString.length_binaryWord y.isLt
      have ⟨hhead, htail⟩ := List.append_inj h (hlenx.trans hleny.symm)
      have hxy : x = y := by
        have := congrArg byteOfBitsBE hhead
        simpa [byteOfBitsBE_byteBitsBE] using this
      exact congrArg₂ List.cons hxy (ih htail)

/-- Injectivity embedding of byte strings into bit strings via big-endian serialization. -/
@[expose] def bytesToBitsBEEmb : List Byte ↪ List Bool :=
  ⟨bytesToBitsBE, bytesToBitsBE_injective⟩

@[simp] theorem bytesToBitsBEEmb_apply (bs : List Byte) :
    bytesToBitsBEEmb bs = bytesToBitsBE bs := rfl

/-! ### Lowercase ASCII hexadecimal encoding -/

/-- Lowercase ASCII byte of a 4-bit nibble (`'0'..'9'`, `'a'..'f'`). -/
@[expose] def hexNibble (n : Fin 16) : Byte :=
  if h : n.val < 10 then
    ⟨48 + n.val, by omega⟩
  else
    ⟨87 + n.val, by omega⟩

theorem hexNibble_injective : Function.Injective hexNibble := by
  intro a b h
  ext
  simp only [hexNibble] at h
  split_ifs at h with ha hb <;>
    (have hv := congrArg Fin.val h; dsimp only at hv; omega)

theorem hexNibble_ne_colon (n : Fin 16) : hexNibble n ≠ colonByte := by
  intro h
  simp only [hexNibble, colonByte] at h
  split_ifs at h with hn <;> (have hv := congrArg Fin.val h; dsimp only at hv; omega)

theorem hexNibble_ne_rs (n : Fin 16) : hexNibble n ≠ rsByte := by
  intro h
  simp only [hexNibble, rsByte] at h
  split_ifs at h with hn <;> (have hv := congrArg Fin.val h; dsimp only at hv; omega)

theorem hexNibble_ne_us (n : Fin 16) : hexNibble n ≠ usByte := by
  intro h
  simp only [hexNibble, usByte] at h
  split_ifs at h with hn <;> (have hv := congrArg Fin.val h; dsimp only at hv; omega)

/-- Encode one byte as two lowercase ASCII hex bytes (high nibble, then low nibble). -/
@[expose] def hexByte (b : Byte) : List Byte :=
  [hexNibble ⟨b.val / 16, by omega⟩, hexNibble ⟨b.val % 16, by omega⟩]

/-- Encode a byte string as its lowercase ASCII hexadecimal byte string. -/
@[expose] def hexEncode (bs : List Byte) : List Byte :=
  bs.flatMap hexByte

@[simp] theorem hexEncode_nil : hexEncode [] = [] := rfl

@[simp] theorem hexEncode_cons (b : Byte) (bs : List Byte) :
    hexEncode (b :: bs) = hexByte b ++ hexEncode bs := rfl

@[simp] theorem length_hexEncode (bs : List Byte) :
    (hexEncode bs).length = 2 * bs.length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [hexEncode_cons, hexByte, List.length_append, List.length_cons,
      List.length_nil, ih]
    omega

theorem hexByte_injective : Function.Injective hexByte := by
  intro a b h
  simp only [hexByte, List.cons.injEq, and_true] at h
  have hhi := congrArg Fin.val (hexNibble_injective h.1)
  have hlo := congrArg Fin.val (hexNibble_injective h.2)
  dsimp only at hhi hlo
  ext
  omega

/-- Lowercase ASCII hexadecimal encoding is injective on all byte strings. -/
theorem hexEncode_injective : Function.Injective hexEncode := by
  intro xs ys h
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp [hexEncode_cons, hexByte] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [hexEncode_cons, hexByte] at h
    | cons y ys =>
      simp only [hexEncode_cons, hexByte, List.cons_append, List.nil_append,
        List.cons.injEq] at h
      have hxy : x = y := hexByte_injective (by simp [hexByte, h.1, h.2.1])
      exact congrArg₂ List.cons hxy (ih h.2.2)

theorem colonByte_not_mem_hexEncode (bs : List Byte) : colonByte ∉ hexEncode bs := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [hexEncode_cons, hexByte, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false]
    rintro ((h | h) | h)
    · exact hexNibble_ne_colon _ h.symm
    · exact hexNibble_ne_colon _ h.symm
    · exact ih h

theorem rsByte_not_mem_hexEncode (bs : List Byte) : rsByte ∉ hexEncode bs := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [hexEncode_cons, hexByte, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false]
    rintro ((h | h) | h)
    · exact hexNibble_ne_rs _ h.symm
    · exact hexNibble_ne_rs _ h.symm
    · exact ih h

theorem usByte_not_mem_hexEncode (bs : List Byte) : usByte ∉ hexEncode bs := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [hexEncode_cons, hexByte, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false]
    rintro ((h | h) | h)
    · exact hexNibble_ne_us _ h.symm
    · exact hexNibble_ne_us _ h.symm
    · exact ih h

/-! ### Delimiter splitting and joining utilities -/

/-- Split a byte list at the first occurrence of `sep`, returning `(prefix, some suffix)` if `sep`
occurs and `(bytes, none)` otherwise. -/
def splitFirst (sep : Byte) : List Byte → List Byte × Option (List Byte)
  | [] => ([], none)
  | b :: bs =>
    if b = sep then ([], some bs)
    else
      let res := splitFirst sep bs
      (b :: res.1, res.2)

@[simp] theorem splitFirst_nil (sep : Byte) : splitFirst sep [] = ([], none) := by
  unfold splitFirst; rfl

theorem splitFirst_of_not_mem {sep : Byte} {xs : List Byte} (h : sep ∉ xs) :
    splitFirst sep xs = (xs, none) := by
  induction xs with
  | nil => exact splitFirst_nil sep
  | cons b bs ih =>
    have hb : b ≠ sep := fun heq => h (heq ▸ List.mem_cons_self)
    have hbs : sep ∉ bs := fun hmem => h (List.mem_cons_of_mem b hmem)
    simp [splitFirst, hb, ih hbs]

theorem splitFirst_append_sep {sep : Byte} {xs ys : List Byte} (h : sep ∉ xs) :
    splitFirst sep (xs ++ sep :: ys) = (xs, some ys) := by
  induction xs with
  | nil => simp [splitFirst]
  | cons b bs ih =>
    have hb : b ≠ sep := fun heq => h (heq ▸ List.mem_cons_self)
    have hbs : sep ∉ bs := fun hmem => h (List.mem_cons_of_mem b hmem)
    simp [splitFirst, hb, ih hbs]

/-- Join a list of byte tokens with a single delimiter byte `sep` between consecutive tokens. -/
def joinWithByte (sep : Byte) : List (List Byte) → List Byte
  | [] => []
  | [x] => x
  | x :: y :: rest => x ++ sep :: joinWithByte sep (y :: rest)

@[simp] theorem joinWithByte_nil (sep : Byte) : joinWithByte sep [] = [] := by
  unfold joinWithByte; rfl

@[simp] theorem joinWithByte_singleton (sep : Byte) (x : List Byte) :
    joinWithByte sep [x] = x := by
  unfold joinWithByte; rfl

@[simp] theorem joinWithByte_cons_cons (sep : Byte) (x y : List Byte) (rest : List (List Byte)) :
    joinWithByte sep (x :: y :: rest) = x ++ sep :: joinWithByte sep (y :: rest) := by
  rfl

/-- If two delimiter-separated concatenations `x₁ ++ sep :: y₁ = x₂ ++ sep :: y₂` agree and neither
prefix contains `sep`, then both prefixes and both suffixes coincide. -/
theorem append_sep_inj_left {sep : Byte} {x₁ x₂ y₁ y₂ : List Byte}
    (h₁ : sep ∉ x₁) (h₂ : sep ∉ x₂) (heq : x₁ ++ sep :: y₁ = x₂ ++ sep :: y₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have hs := congrArg (splitFirst sep) heq
  rw [splitFirst_append_sep h₁, splitFirst_append_sep h₂] at hs
  simpa using hs

/-- Dual of `append_sep_inj_left` for delimiter-free suffixes:
if `x₁ ++ sep :: y₁ = x₂ ++ sep :: y₂` and neither suffix contains `sep`, then both prefixes and
both suffixes coincide. -/
theorem append_sep_inj_right {sep : Byte} {x₁ x₂ y₁ y₂ : List Byte}
    (h₁ : sep ∉ y₁) (h₂ : sep ∉ y₂) (heq : x₁ ++ sep :: y₁ = x₂ ++ sep :: y₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have hrev : y₁.reverse ++ sep :: x₁.reverse = y₂.reverse ++ sep :: x₂.reverse := by
    have hr := congrArg List.reverse heq
    simpa [List.reverse_append, List.append_assoc] using hr
  have ⟨hy, hx⟩ := append_sep_inj_left
    (by simpa [List.mem_reverse] using h₁)
    (by simpa [List.mem_reverse] using h₂) hrev
  exact ⟨List.reverse_injective hx, List.reverse_injective hy⟩

/-! ### Control-byte-escaped field encoding and Lemma 1 (`lem:inj`) -/

/-- Per-byte escaping map `f` of Section 5.1: rewrites `RS` (`0x1E`) to `US` (`0x1F`) and leaves
every other byte unchanged. -/
@[expose] def escapeByte (b : Byte) : Byte :=
  if b = rsByte then usByte else b

/-- Field-level escaping map `f(·)` of Section 5.1 applied bytewise. -/
@[expose] def escapeBytes (bs : List Byte) : List Byte :=
  bs.map escapeByte

@[simp] theorem escapeBytes_nil : escapeBytes [] = [] := rfl

@[simp] theorem escapeBytes_cons (b : Byte) (bs : List Byte) :
    escapeBytes (b :: bs) = escapeByte b :: escapeBytes bs := rfl

theorem rsByte_not_mem_escapeBytes (bs : List Byte) : rsByte ∉ escapeBytes bs := by
  intro h
  simp only [escapeBytes, List.mem_map] at h
  obtain ⟨b, -, hb⟩ := h
  simp only [escapeByte] at hb
  split_ifs at hb with hEq
  · exact rsByte_ne_usByte hb.symm
  · exact hEq hb

theorem escapeBytes_eq_self {bs : List Byte} (h : rsByte ∉ bs) : escapeBytes bs = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hb : b ≠ rsByte := fun heq => h (heq ▸ List.mem_cons_self)
    have hbs : rsByte ∉ bs := fun hmem => h (List.mem_cons_of_mem b hmem)
    simp only [escapeBytes_cons, escapeByte, hb, ↓reduceIte, ih hbs]

/-- A slot in a fixed field schema (Lemma 1): either a single simple value or a compound slot of
two sub-fields separated by `US`. -/
inductive SlotKind
  | simple
  | compound
  deriving DecidableEq, Repr

/-- A fixed ordered field schema of arity `schema.length` (Lemma 1). -/
abbrev FieldSchema := List SlotKind

/-- A field vector conforming to a fixed `FieldSchema`. -/
inductive FieldVector : FieldSchema → Type
  | nil : FieldVector []
  | consSimple {rest : FieldSchema} (val : List Byte) (tail : FieldVector rest) :
      FieldVector (.simple :: rest)
  | consCompound {rest : FieldSchema} (first second : List Byte) (tail : FieldVector rest) :
      FieldVector (.compound :: rest)
  deriving DecidableEq

/-- Encode each slot of a `FieldVector` into its escaped top-level token (without outer `RS`). -/
def encodeTokens : {schema : FieldSchema} → FieldVector schema → List (List Byte)
  | _, .nil => []
  | _, .consSimple v rest => escapeBytes v :: encodeTokens rest
  | _, .consCompound a b rest =>
      (escapeBytes a ++ [usByte] ++ escapeBytes b) :: encodeTokens rest

@[simp] theorem length_encodeTokens {schema : FieldSchema} (v : FieldVector schema) :
    (encodeTokens v).length = schema.length := by
  induction v with
  | nil => rfl
  | consSimple _ _ ih => simp [encodeTokens, ih]
  | consCompound _ _ _ ih => simp [encodeTokens, ih]

theorem rsByte_not_mem_encodeTokens {schema : FieldSchema} (v : FieldVector schema) :
    ∀ tok ∈ encodeTokens v, rsByte ∉ tok := by
  induction v with
  | nil => simp [encodeTokens]
  | consSimple val rest ih =>
    intro tok htok
    simp only [encodeTokens, List.mem_cons] at htok
    rcases htok with rfl | hmem
    · exact rsByte_not_mem_escapeBytes val
    · exact ih tok hmem
  | consCompound a b rest ih =>
    intro tok htok
    simp only [encodeTokens, List.mem_cons] at htok
    rcases htok with rfl | hmem
    · intro hmemRS
      simp only [List.mem_append, List.mem_singleton] at hmemRS
      rcases hmemRS with (h1 | h2) | h3
      · exact rsByte_not_mem_escapeBytes a h1
      · exact rsByte_ne_usByte h2
      · exact rsByte_not_mem_escapeBytes b h3
    · exact ih tok hmem

/-- Control-byte-escaped serialization `enc(v)` of Lemma 1: apply `escapeBytes` to every field
value, join the two sub-fields of each compound slot with `US`, and join all top-level tokens
with `RS`. -/
def encodeEscaped {schema : FieldSchema} (v : FieldVector schema) : List Byte :=
  joinWithByte rsByte (encodeTokens v)

/-- Admissible domain for control-byte-escaped encoding (Lemma 1 and Remark 2):
simple field values contain no raw `RS` byte (so `escapeBytes` is the identity), and compound
sub-fields contain neither raw `RS` nor `US` (so no sub-field boundary can be forged). -/
def Admissible : {schema : FieldSchema} → FieldVector schema → Prop
  | _, .nil => True
  | _, .consSimple v rest => rsByte ∉ v ∧ Admissible rest
  | _, .consCompound a b rest =>
      rsByte ∉ a ∧ rsByte ∉ b ∧ usByte ∉ a ∧ usByte ∉ b ∧ Admissible rest

theorem Admissible.nil : Admissible FieldVector.nil := trivial

theorem Admissible.consSimple {rest : FieldSchema} {v : List Byte} {tail : FieldVector rest}
    (hv : rsByte ∉ v) (ht : Admissible tail) : Admissible (.consSimple v tail) :=
  ⟨hv, ht⟩

theorem Admissible.consCompound {rest : FieldSchema} {a b : List Byte} {tail : FieldVector rest}
    (haRS : rsByte ∉ a) (hbRS : rsByte ∉ b) (haUS : usByte ∉ a) (hbUS : usByte ∉ b)
    (ht : Admissible tail) : Admissible (.consCompound a b tail) :=
  ⟨haRS, hbRS, haUS, hbUS, ht⟩

/-- Computable Boolean decision procedure for `Admissible`. -/
def admissibleBool : {schema : FieldSchema} → FieldVector schema → Bool
  | _, .nil => true
  | _, .consSimple v rest => !v.contains rsByte && admissibleBool rest
  | _, .consCompound a b rest =>
      !a.contains rsByte && !b.contains rsByte && !a.contains usByte && !b.contains usByte &&
        admissibleBool rest

theorem admissibleBool_eq_true_iff {schema : FieldSchema} (v : FieldVector schema) :
    admissibleBool v = true ↔ Admissible v := by
  induction v with
  | nil => simp [admissibleBool, Admissible]
  | consSimple val rest ih =>
    simp [admissibleBool, Admissible, ih, Bool.and_eq_true]
  | consCompound a b rest ih =>
    simp [admissibleBool, Admissible, ih, Bool.and_eq_true, and_assoc]

instance {schema : FieldSchema} (v : FieldVector schema) : Decidable (Admissible v) :=
  decidable_of_iff (admissibleBool v = true) (admissibleBool_eq_true_iff v)

/-- Explicit decoder inverting `encodeEscaped` on admissible field vectors of a fixed schema
(used directly in the proof of Lemma 1). -/
def decodeEscaped : (schema : FieldSchema) → List Byte → Option (FieldVector schema)
  | [], bytes =>
      if bytes.isEmpty then some .nil else none
  | [.simple], bytes =>
      if rsByte ∈ bytes then none else some (.consSimple bytes .nil)
  | [.compound], bytes =>
      if rsByte ∈ bytes then none
      else
        match splitFirst usByte bytes with
        | (a, some b) => if usByte ∈ b then none else some (.consCompound a b .nil)
        | (_, none) => none
  | .simple :: k :: rest, bytes =>
      match splitFirst rsByte bytes with
      | (tok, some rem) => (decodeEscaped (k :: rest) rem).map (.consSimple tok)
      | (_, none) => none
  | .compound :: k :: rest, bytes =>
      match splitFirst rsByte bytes with
      | (tok, some rem) =>
        match splitFirst usByte tok with
        | (a, some b) =>
          if usByte ∈ b then none
          else (decodeEscaped (k :: rest) rem).map (.consCompound a b)
        | (_, none) => none
      | (_, none) => none

private theorem encodeEscaped_consSimple_cons {k : SlotKind} {rest : FieldSchema}
    (v : List Byte) (tail : FieldVector (k :: rest)) :
    encodeEscaped (.consSimple v tail) = escapeBytes v ++ rsByte :: encodeEscaped tail := by
  cases tail with
  | consSimple v' rest' => rfl
  | consCompound a' b' rest' => rfl

private theorem encodeEscaped_consCompound_cons {k : SlotKind} {rest : FieldSchema}
    (a b : List Byte) (tail : FieldVector (k :: rest)) :
    encodeEscaped (.consCompound a b tail) =
      (escapeBytes a ++ [usByte] ++ escapeBytes b) ++ rsByte :: encodeEscaped tail := by
  cases tail with
  | consSimple v' rest' => rfl
  | consCompound a' b' rest' => rfl

/-- **Decodability of `encodeEscaped` (proof of Lemma 1)**: `decodeEscaped` is a left inverse to
`encodeEscaped` on the admissible domain. -/
theorem decodeEscaped_encodeEscaped {schema : FieldSchema} (v : FieldVector schema)
    (hv : Admissible v) :
    decodeEscaped schema (encodeEscaped v) = some v := by
  induction v with
  | nil => simp [decodeEscaped, encodeEscaped, encodeTokens]
  | @consSimple rest val tail ih =>
    obtain ⟨hval, htail⟩ := hv
    cases rest with
    | nil =>
      cases tail
      simp [decodeEscaped, encodeEscaped, encodeTokens, escapeBytes_eq_self hval, hval]
    | cons k rest' =>
      rw [encodeEscaped_consSimple_cons, escapeBytes_eq_self hval]
      simp only [decodeEscaped, splitFirst_append_sep hval, ih htail, Option.map_some]
  | @consCompound rest a b tail ih =>
    obtain ⟨haRS, hbRS, haUS, hbUS, htail⟩ := hv
    have htokRS : rsByte ∉ (a ++ [usByte] ++ b) := by
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨⟨haRS, rsByte_ne_usByte⟩, hbRS⟩
    have hsplitUS : splitFirst usByte (a ++ [usByte] ++ b) = (a, some b) := by
      simpa [List.append_assoc] using splitFirst_append_sep (sep := usByte) (ys := b) haUS
    cases rest with
    | nil =>
      cases tail
      simp only [decodeEscaped, encodeEscaped, encodeTokens, joinWithByte_singleton,
        escapeBytes_eq_self haRS, escapeBytes_eq_self hbRS, htokRS, ↓reduceIte, hsplitUS, hbUS]
    | cons k rest' =>
      rw [encodeEscaped_consCompound_cons, escapeBytes_eq_self haRS, escapeBytes_eq_self hbRS]
      simp only [decodeEscaped, splitFirst_append_sep htokRS, hsplitUS, hbUS, ↓reduceIte,
        ih htail, Option.map_some]

/-- **Lemma 1 (Encoding injectivity, `lem:inj`)**: on the admissible domain of a fixed field schema,
`encodeEscaped` is injective. -/
theorem encodeEscaped_injective_on_admissible {schema : FieldSchema}
    {v w : FieldVector schema} (hv : Admissible v) (hw : Admissible w)
    (heq : encodeEscaped v = encodeEscaped w) : v = w := by
  have hdec := congrArg (decodeEscaped schema) heq
  rw [decodeEscaped_encodeEscaped v hv, decodeEscaped_encodeEscaped w hw] at hdec
  exact Option.some.inj hdec

/-- Contrapositive phrasing of **Lemma 1 (`lem:inj`)**: distinct admissible field vectors of the
same schema have distinct encodings. -/
theorem lemma1_encoding_injectivity {schema : FieldSchema}
    {v w : FieldVector schema} (hv : Admissible v) (hw : Admissible w) (hne : v ≠ w) :
    encodeEscaped v ≠ encodeEscaped w :=
  fun heq => hne (encodeEscaped_injective_on_admissible hv hw heq)

/-- **Remark 2 (Domain caveat sharpness, simple slot)**: outside the admissible domain, raw `RS`
and `US` bytes collide under `escapeBytes` and hence under `encodeEscaped`. -/
theorem escapeBytes_collision_outside_admissible :
    let v : FieldVector [.simple] := .consSimple [rsByte] .nil
    let w : FieldVector [.simple] := .consSimple [usByte] .nil
    v ≠ w ∧ encodeEscaped v = encodeEscaped w := by
  refine ⟨?_, ?_⟩
  · decide
  · simp [encodeEscaped, encodeTokens, escapeBytes, escapeByte]

/-- **Remark 2 (Domain caveat sharpness, compound slot)**: allowing a raw `US` byte inside a
compound sub-field forges a sub-field boundary and causes an encoding collision. -/
theorem encodeEscaped_compound_collision_outside_admissible :
    let v : FieldVector [.compound] := .consCompound [usByte] [] .nil
    let w : FieldVector [.compound] := .consCompound [] [usByte] .nil
    v ≠ w ∧ encodeEscaped v = encodeEscaped w := by
  refine ⟨?_, ?_⟩
  · decide
  · simp [encodeEscaped, encodeTokens, escapeBytes, escapeByte, rsByte_ne_usByte.symm]

/-! ### Length-prefixed (TLV) encoding (Section 5.1, Remark 2, Appendix A) -/

/-- Canonical base-10 ASCII byte representation of a natural number (`0` encodes as `"0"`). -/
def decimalBytes (n : ℕ) : List Byte :=
  if n = 0 then [⟨48, by decide⟩]
  else
    ((Nat.digits 10 n).reverse).map fun d => ⟨48 + d % 10, by omega⟩

theorem decimalBytes_nonempty (n : ℕ) : decimalBytes n ≠ [] := by
  unfold decimalBytes
  split_ifs with h0
  · simp
  · simp [Nat.digits_eq_nil_iff_eq_zero, h0]

theorem colonByte_not_mem_decimalBytes (n : ℕ) : colonByte ∉ decimalBytes n := by
  unfold decimalBytes
  split_ifs with h0
  · decide
  · simp only [List.mem_map, not_exists, not_and]
    intro d _ heq
    have hv := congrArg Fin.val heq
    simp only [colonByte] at hv
    omega

/-- Parse a nonempty list of ASCII decimal digit bytes (`'0'..'9'`) to a natural number. -/
def parseDecimalBytes : List Byte → Option ℕ
  | [] => none
  | bs =>
      bs.foldlM (fun acc b =>
        if 48 ≤ b.val ∧ b.val < 58 then some (acc * 10 + (b.val - 48))
        else none) 0

private theorem foldlM_decimal_digits (ds : List ℕ) (hds : ∀ d ∈ ds, d < 10) (acc : ℕ) :
    (ds.map fun d => (⟨48 + d % 10, by omega⟩ : Byte)).foldlM
      (fun a b => if 48 ≤ b.val ∧ b.val < 58 then some (a * 10 + (b.val - 48)) else none) acc =
      some (ds.foldl (fun a d => a * 10 + d) acc) := by
  induction ds generalizing acc with
  | nil => rfl
  | cons d ds ih =>
    have hd : d < 10 := hds d List.mem_cons_self
    have htail : ∀ x ∈ ds, x < 10 := fun x hx => hds x (List.mem_cons_of_mem d hx)
    simp only [List.map_cons, List.foldlM_cons, List.foldl_cons]
    have hcond : 48 ≤ (⟨48 + d % 10, by omega⟩ : Byte).val ∧
        (⟨48 + d % 10, by omega⟩ : Byte).val < 58 := by
      dsimp only
      omega
    simp only [hcond, and_self, ↓reduceIte]
    have hsub : (⟨48 + d % 10, by omega⟩ : Byte).val - 48 = d := by
      dsimp only
      omega
    simpa [Option.bind_some, hsub] using ih htail (acc * 10 + d)

private theorem foldl_base10_reverse (ds : List ℕ) (acc : ℕ) :
    ds.reverse.foldl (fun a d => a * 10 + d) acc = acc * 10 ^ ds.length + Nat.ofDigits 10 ds := by
  induction ds generalizing acc with
  | nil => simp [Nat.ofDigits]
  | cons d ds ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.length_cons, Nat.ofDigits_cons, ih]
    ring

private theorem parseDecimalBytes_of_ne_nil {bs : List Byte} (h : bs ≠ []) :
    parseDecimalBytes bs =
      bs.foldlM (fun acc b =>
        if 48 ≤ b.val ∧ b.val < 58 then some (acc * 10 + (b.val - 48)) else none) 0 := by
  cases bs with
  | nil => exact absurd rfl h
  | cons b bs => rfl

/-- Parsing `decimalBytes n` always recovers `n`. -/
theorem parseDecimalBytes_decimalBytes (n : ℕ) : parseDecimalBytes (decimalBytes n) = some n := by
  by_cases h0 : n = 0
  · subst h0
    decide
  · rw [parseDecimalBytes_of_ne_nil (decimalBytes_nonempty n)]
    simp only [decimalBytes, h0, ↓reduceIte]
    have hds : ∀ d ∈ (Nat.digits 10 n).reverse, d < 10 := by
      intro d hd
      exact Nat.digits_lt_base (by decide) (List.mem_reverse.mp hd)
    rw [foldlM_decimal_digits _ hds 0, foldl_base10_reverse]
    simp [Nat.ofDigits_digits]

theorem decimalBytes_injective : Function.Injective decimalBytes := by
  intro m n h
  have := congrArg parseDecimalBytes h
  rw [parseDecimalBytes_decimalBytes, parseDecimalBytes_decimalBytes] at this
  exact Option.some.inj this

/-- Length-prefixed (TLV) encoding of one byte-string field:
`<byte-length>:<value>\n` (Section 5.1 and Appendix A). -/
@[expose] def encodeTLVField (v : List Byte) : List Byte :=
  decimalBytes v.length ++ [colonByte] ++ v ++ [newlineByte]

/-- Length-prefixed (TLV) encoding of an arbitrary list of byte-string fields. -/
@[expose] def encodeTLV (vs : List (List Byte)) : List Byte :=
  vs.flatMap encodeTLVField

@[simp] theorem encodeTLV_nil : encodeTLV [] = [] := rfl

@[simp] theorem encodeTLV_cons (v : List Byte) (vs : List (List Byte)) :
    encodeTLV (v :: vs) = encodeTLVField v ++ encodeTLV vs := rfl

/-- Decode one leading TLV field `<len>:<val>\n` from `bytes`, returning `(val, remainder)`. -/
def decodeTLVStep (bytes : List Byte) : Option (List Byte × List Byte) :=
  match splitFirst colonByte bytes with
  | (lenBytes, some afterColon) =>
    match parseDecimalBytes lenBytes with
    | some len =>
      if len < afterColon.length then
        let val := afterColon.take len
        match afterColon.drop len with
        | nl :: rem => if nl = newlineByte then some (val, rem) else none
        | [] => none
      else none
    | none => none
  | (_, none) => none

theorem decodeTLVStep_encodeTLVField_append (v rem : List Byte) :
    decodeTLVStep (encodeTLVField v ++ rem) = some (v, rem) := by
  have hcat : encodeTLVField v ++ rem =
      decimalBytes v.length ++ colonByte :: (v ++ newlineByte :: rem) := by
    simp [encodeTLVField, List.append_assoc]
  rw [decodeTLVStep, hcat, splitFirst_append_sep (colonByte_not_mem_decimalBytes v.length)]
  dsimp only
  rw [parseDecimalBytes_decimalBytes]
  simp

/-- Total fuel-free recursive decoder for `encodeTLV`, decreasing strictly on byte-list length. -/
def decodeTLV : List Byte → Option (List (List Byte))
  | [] => some []
  | b :: bs =>
    match decodeTLVStep (b :: bs) with
    | none => none
    | some (v, rem) =>
      if _ : rem.length < (b :: bs).length then
        (decodeTLV rem).map (v :: ·)
      else none
termination_by bytes => bytes.length
decreasing_by
  simp_all

/-- **Decodability of length-prefixed (TLV) serialization**: `decodeTLV` recovers every field
vector unconditionally, regardless of embedded control bytes, colons, or newlines. -/
theorem decodeTLV_encodeTLV (vs : List (List Byte)) :
    decodeTLV (encodeTLV vs) = some vs := by
  induction vs with
  | nil =>
    rw [encodeTLV_nil, decodeTLV]
  | cons v vs ih =>
    have hne : encodeTLV (v :: vs) ≠ [] := by
      intro hnil
      have hlen := congrArg List.length hnil
      simp [encodeTLV_cons, encodeTLVField] at hlen
    cases hcons : encodeTLV (v :: vs) with
    | nil => exact absurd hcons hne
    | cons b bs =>
      rw [decodeTLV]
      have hstep : decodeTLVStep (b :: bs) = some (v, encodeTLV vs) := by
        rw [← hcons, encodeTLV_cons]
        exact decodeTLVStep_encodeTLVField_append v (encodeTLV vs)
      have hlt : (encodeTLV vs).length ≤ bs.length := by
        have hlen : (b :: bs).length = (encodeTLV (v :: vs)).length := by rw [hcons]
        simp only [List.length_cons, encodeTLV_cons, encodeTLVField, List.length_append,
          List.length_nil] at hlen
        omega
      simp [hstep, hlt, ih]

/-- **Remark 2 (Unconditional TLV injectivity)**: length-prefixed serialization is injective on
all field vectors of arbitrary arity and arbitrary byte contents. -/
theorem encodeTLV_injective : Function.Injective encodeTLV := by
  intro xs ys h
  have hdec := congrArg decodeTLV h
  rw [decodeTLV_encodeTLV, decodeTLV_encodeTLV] at hdec
  exact Option.some.inj hdec

/-- Domain-separated TLV encoding matching Appendix A:
`<ver>\n` followed by TLV-encoded `[domainLabel] ++ fields`. -/
@[expose] def encodeDomainTLV (ver domainLabel : List Byte) (vs : List (List Byte)) : List Byte :=
  ver ++ [newlineByte] ++ encodeTLV (domainLabel :: vs)

/-- Domain-separated TLV encoding is jointly injective in `(ver, domainLabel, vs)` whenever the
scheme tags `ver` contain no newline byte. -/
theorem encodeDomainTLV_injective {ver₁ ver₂ dom₁ dom₂ : List Byte} {vs₁ vs₂ : List (List Byte)}
    (hver₁ : newlineByte ∉ ver₁) (hver₂ : newlineByte ∉ ver₂)
    (heq : encodeDomainTLV ver₁ dom₁ vs₁ = encodeDomainTLV ver₂ dom₂ vs₂) :
    ver₁ = ver₂ ∧ dom₁ = dom₂ ∧ vs₁ = vs₂ := by
  have heq' : ver₁ ++ newlineByte :: encodeTLV (dom₁ :: vs₁) =
      ver₂ ++ newlineByte :: encodeTLV (dom₂ :: vs₂) := by
    simpa [encodeDomainTLV, List.append_assoc] using heq
  have ⟨hver, htlv⟩ := append_sep_inj_left hver₁ hver₂ heq'
  have hlist := encodeTLV_injective htlv
  simp only [List.cons.injEq] at hlist
  exact ⟨hver, hlist.1, hlist.2⟩

/-! ### Trailing-`RS` escaped encoding and composite `finalHash` record (Section 5.6, Appendix B) -/

/-- Trailing-`RS` escaped serialization `F_0 RS F_1 RS ... RS F_{n-1} RS` used by the composite
verification hash `finalHash` (Section 5.6 and Appendix B). -/
def encodeEscapedTrailing {schema : FieldSchema} (v : FieldVector schema) : List Byte :=
  (encodeTokens v).flatMap (· ++ [rsByte])

private theorem encodeEscapedTrailing_consSimple {rest : FieldSchema}
    (val : List Byte) (tail : FieldVector rest) :
    encodeEscapedTrailing (.consSimple val tail) =
      escapeBytes val ++ rsByte :: encodeEscapedTrailing tail := by
  simp [encodeEscapedTrailing, encodeTokens, List.append_assoc]

private theorem encodeEscapedTrailing_consCompound {rest : FieldSchema}
    (a b : List Byte) (tail : FieldVector rest) :
    encodeEscapedTrailing (.consCompound a b tail) =
      (escapeBytes a ++ [usByte] ++ escapeBytes b) ++ rsByte :: encodeEscapedTrailing tail := by
  simp [encodeEscapedTrailing, encodeTokens, List.append_assoc]

/-- The number of `RS` bytes in `encodeEscapedTrailing v` equals the schema arity. -/
theorem count_rsByte_encodeEscapedTrailing {schema : FieldSchema} (v : FieldVector schema) :
    (encodeEscapedTrailing v).count rsByte = schema.length := by
  induction v with
  | nil => simp [encodeEscapedTrailing, encodeTokens]
  | consSimple val rest ih =>
    rw [encodeEscapedTrailing_consSimple, List.count_append, List.count_cons,
      List.count_eq_zero.mpr (rsByte_not_mem_escapeBytes val)]
    simp [ih]
  | consCompound a b rest ih =>
    have hnot : rsByte ∉ (escapeBytes a ++ [usByte] ++ escapeBytes b) := by
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨⟨rsByte_not_mem_escapeBytes a, rsByte_ne_usByte⟩, rsByte_not_mem_escapeBytes b⟩
    rw [encodeEscapedTrailing_consCompound, List.count_append, List.count_cons,
      List.count_eq_zero.mpr hnot]
    simp [ih]

/-- Trailing-`RS` escaped serialization is injective on admissible vectors of the same schema. -/
theorem encodeEscapedTrailing_injective_on_admissible {schema : FieldSchema}
    {v w : FieldVector schema} (hv : Admissible v) (hw : Admissible w)
    (heq : encodeEscapedTrailing v = encodeEscapedTrailing w) : v = w := by
  induction v with
  | nil =>
    cases w
    rfl
  | consSimple val rest ih =>
    cases w with
    | consSimple val' rest' =>
      obtain ⟨hval, hrest⟩ := hv
      obtain ⟨hval', hrest'⟩ := hw
      rw [encodeEscapedTrailing_consSimple, encodeEscapedTrailing_consSimple,
        escapeBytes_eq_self hval, escapeBytes_eq_self hval'] at heq
      have ⟨h1, h2⟩ := append_sep_inj_left hval hval' heq
      subst h1
      exact congrArg (FieldVector.consSimple val) (ih hrest hrest' h2)
  | consCompound a b rest ih =>
    cases w with
    | consCompound a' b' rest' =>
      obtain ⟨haRS, hbRS, haUS, hbUS, hrest⟩ := hv
      obtain ⟨haRS', hbRS', haUS', hbUS', hrest'⟩ := hw
      have htok : rsByte ∉ (a ++ [usByte] ++ b) := by
        simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨⟨haRS, rsByte_ne_usByte⟩, hbRS⟩
      have htok' : rsByte ∉ (a' ++ [usByte] ++ b') := by
        simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨⟨haRS', rsByte_ne_usByte⟩, hbRS'⟩
      rw [encodeEscapedTrailing_consCompound, encodeEscapedTrailing_consCompound,
        escapeBytes_eq_self haRS, escapeBytes_eq_self hbRS,
        escapeBytes_eq_self haRS', escapeBytes_eq_self hbRS'] at heq
      have ⟨h1, h2⟩ := append_sep_inj_left htok htok' heq
      have h1' : a ++ usByte :: b = a' ++ usByte :: b' := by
        simpa [List.append_assoc] using h1
      have ⟨ha, hb⟩ := append_sep_inj_left haUS haUS' h1'
      subst ha hb
      exact congrArg (FieldVector.consCompound a b) (ih hrest hrest' h2)

/-- Schema of the 31-field single-signed composite record (indices 0--27 and 36--38 of Appendix B,
when `σ_B = ε`, with compound `profileA` and `profileB` at the final two slots). -/
@[expose] def compositeSchemaSingle : FieldSchema :=
  List.replicate 29 .simple ++ [.compound, .compound]

/-- Schema of the full 39-field co-signed composite record (indices 0--38 of Appendix B, when
`σ_B ≠ ε`, with compound `profileA` and `profileB` at indices 37--38). -/
@[expose] def compositeSchemaMutual : FieldSchema :=
  List.replicate 37 .simple ++ [.compound, .compound]

theorem length_compositeSchemaSingle : compositeSchemaSingle.length = 31 := by decide
theorem length_compositeSchemaMutual : compositeSchemaMutual.length = 39 := by decide

/-- A composite verification record (Section 5.6 and Appendix B): either single-signed (31 fields,
omitting the `B`-block when `σ_B = ε`) or mutually co-signed (39 fields, including the `B`-block
indices 28--35 when `σ_B ≠ ε`). -/
inductive CompositeRecord
  | single (fields : FieldVector compositeSchemaSingle)
  | cosigned (fields : FieldVector compositeSchemaMutual)
  deriving DecidableEq

/-- Admissibility of a `CompositeRecord` (every simple slot `RS`-free, compound profile sub-fields
`RS`- and `US`-free). -/
@[expose] def CompositeRecord.Admissible : CompositeRecord → Prop
  | .single v => Papers.arxiv_2608_25144.Admissible v
  | .cosigned v => Papers.arxiv_2608_25144.Admissible v

/-- Canonical preimage of `finalHash` for a `CompositeRecord` (Section 5.6 and Appendix B). -/
def encodeCompositeRecord : CompositeRecord → List Byte
  | .single v => encodeEscapedTrailing v
  | .cosigned v => encodeEscapedTrailing v

/-- The 39-field / 31-field composite `finalHash` preimage encoding is injective on admissible
records, and never collides a single-signed record with a mutually co-signed record. -/
theorem encodeCompositeRecord_injective {r₁ r₂ : CompositeRecord}
    (h₁ : r₁.Admissible) (h₂ : r₂.Admissible)
    (heq : encodeCompositeRecord r₁ = encodeCompositeRecord r₂) : r₁ = r₂ := by
  cases r₁ with
  | single v₁ =>
    cases r₂ with
    | single v₂ =>
      exact congrArg CompositeRecord.single
        (encodeEscapedTrailing_injective_on_admissible h₁ h₂ heq)
    | cosigned v₂ =>
      have hcnt := congrArg (List.count rsByte) heq
      simp only [encodeCompositeRecord, count_rsByte_encodeEscapedTrailing,
        length_compositeSchemaSingle, length_compositeSchemaMutual] at hcnt
      omega
  | cosigned v₁ =>
    cases r₂ with
    | single v₂ =>
      have hcnt := congrArg (List.count rsByte) heq
      simp only [encodeCompositeRecord, count_rsByte_encodeEscapedTrailing,
        length_compositeSchemaSingle, length_compositeSchemaMutual] at hcnt
      omega
    | cosigned v₂ =>
      exact congrArg CompositeRecord.cosigned
        (encodeEscapedTrailing_injective_on_admissible h₁ h₂ heq)

end Papers.arxiv_2608_25144
