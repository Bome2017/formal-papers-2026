module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Ginesin, "Git Hash Chain
   Malleability", arXiv:2607.02820, https://arxiv.org/abs/2607.02820. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Primitives.ByteString
public import Papers.arxiv_2607_02820.Defs
public import Papers.arxiv_2607_02820.ECDSA

import Mathlib.Tactic.Linarith

/-!
# Encoding Malleation of S/MIME CMS Envelopes (ASN.1 BER vs. DER)

This module formalizes Section 3.3 (*Encoding malleation (S/MIME)*, `main.tex:156-163`),
Table 1's local-vs-forge verdict divergence (`main.tex:162, 174`), and the DER canonicalization /
round-trip non-malleability mitigation from Section 7 (`main.tex:316-318`) of Jacob Ginesin,
*"Git Hash Chain Malleability"* (`arXiv:2607.02820`).

## Main definitions

* `Papers.arxiv_2607_02820.encodeDERLength` and `encodeBERLongLength`: X.690 §8.1.3 / §10.1
  canonical DER and definite BER long-form length encoders (`main.tex:158`).
* `Papers.arxiv_2607_02820.parseLength`: X.690 definite-length parser parameterized by
  `strictDER : Bool`.
* `Papers.arxiv_2607_02820.ASN1Value`: inductive ASN.1 TLV tree (`primitive` / `constructed`).
* `Papers.arxiv_2607_02820.encodeDER`, `decodeDER`, `decodeBER`: canonical DER serializer,
  strict DER parser (modeling `libksba` / `gpgsm`), and permissive BER parser (modeling GitHub's
  CMS parser; `main.tex:162`).
* `Papers.arxiv_2607_02820.malleateCMSInterior`: rewrites an interior element of a CMS
  `SignedData` `SEQUENCE` to a non-canonical BER long-form length and propagates the size delta
  outward through the enclosing `SEQUENCE` length field (`main.tex:160`).
* `Papers.arxiv_2607_02820.smimeLocalVerify` and `smimeForgeVerify`: strict local vs.
  permissive server S/MIME verifiers parameterized by an arbitrary underlying signer verifier
  (`main.tex:160-162`).

## Main results

* `der_vs_ber_length_32`: formal verification of the paper's `0x20` vs. `0x81 0x20` example for
  length `32` (`main.tex:158`).
* `decodeDER_isRoundTripNonMalleable`: X.690 §10.1 strict DER parsing is round-trip
  non-malleable (`decodeDER bs = some v → encodeDER v = bs`), precluding encoding malleation
  (`main.tex:316-318`).
* `malleateCMSInterior_ber_accept` and `malleateCMSInterior_der_reject`: non-canonical BER
  re-encoding preserves the decoded CMS tree under BER while causing strict DER rejection
  (`main.tex:160-162`).
* `smime_local_vs_forge_divergence`: algorithm-agnostic local-reject / forge-accept verdict
  divergence and distinct commit serialization/hash (`main.tex:160-162, 174`).
-/

public section

namespace Papers.arxiv_2607_02820

open Cslib.Crypto

/-- ASN.1 universal tag for `SEQUENCE` (`0x30`, constructed). -/
def asn1SequenceTag : Byte := ⟨0x30, by decide⟩

/-- ASN.1 universal tag for `OCTET STRING` (`0x04`, primitive). -/
def asn1OctetStringTag : Byte := ⟨0x04, by decide⟩

/-- X.690 §8.1.2.5 constructed bit (bit 5 of the identifier octet). -/
def isConstructedTag (tag : Byte) : Bool :=
  decide ((tag.val / 32) % 2 = 1)

/-- Big-endian byte representation of `n` in exact width `k` octets. -/
def toFixedBigEndian : ℕ → ℕ → List Byte
  | 0, _ => []
  | k + 1, n => toFixedBigEndian k (n / 256) ++ [⟨n % 256, Nat.mod_lt _ (by decide)⟩]

@[simp]
theorem length_toFixedBigEndian (k n : ℕ) : (toFixedBigEndian k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [toFixedBigEndian, ih]

private theorem fromBigEndianBytes_toFixedBigEndian :
    ∀ (k n : ℕ), n < 256 ^ k → fromBigEndianBytes (toFixedBigEndian k n) = n
  | 0, n, hn => by
    simp only [Nat.pow_zero] at hn
    have : n = 0 := by omega
    subst this; exact fromBigEndianBytes_nil
  | k + 1, n, hn => by
    simp only [toFixedBigEndian]
    rw [fromBigEndianBytes_append_singleton]
    have hdiv : n / 256 < 256 ^ k := by
      rw [Nat.pow_succ] at hn
      exact Nat.div_lt_of_lt_mul (by omega)
    rw [fromBigEndianBytes_toFixedBigEndian k (n / 256) hdiv]
    exact Nat.div_add_mod' n 256

/-- X.690 §10.1 canonical DER length encoding: short form `[n]` for `n < 128`, minimal big-endian
long form `(0x80 + k) :: toBigEndianBytes n` for `128 ≤ n < 256^126` (`main.tex:158`). -/
def encodeDERLength (n : ℕ) : List Byte :=
  if h : n < 128 then
    [⟨n, by omega⟩]
  else
    let mag := toBigEndianBytes n
    ⟨(128 + mag.length) % 256, Nat.mod_lt _ (by decide)⟩ :: mag

/-- X.690 §8.1.3.5 definite BER long-form length encoding using `k` length octets
(`1 ≤ k ≤ 126`, `n < 256^k`; `main.tex:158`). -/
def encodeBERLongLength (k n : ℕ) : List Byte :=
  ⟨(128 + k) % 256, Nat.mod_lt _ (by decide)⟩ :: toFixedBigEndian k n

/-- X.690 definite-length parser parameterized by `strictDER`. When `strictDER = true`, rejects
non-minimal long forms per X.690 §10.1 (`main.tex:158, 162`). -/
def parseLength (strictDER : Bool) : List Byte → Option (ℕ × List Byte)
  | [] => none
  | b₀ :: rest =>
    if b₀.val < 128 then
      some (b₀.val, rest)
    else if b₀.val = 128 ∨ b₀.val = 255 then
      none
    else
      let k := b₀.val - 128
      if k ≤ rest.length then
        let lenBytes := rest.take k
        let val := fromBigEndianBytes lenBytes
        if strictDER then
          match lenBytes with
          | [] => none
          | head :: _ =>
            if 128 ≤ val ∧ head.val ≠ 0 then
              some (val, rest.drop k)
            else
              none
        else
          some (val, rest.drop k)
      else
        none

/-- Both BER and strict DER parse `encodeDERLength n` back to `n` for all `n < 256^126`. -/
theorem parseLength_encodeDERLength (strictDER : Bool) {n : ℕ} (hn : n < 256 ^ 126)
    (rest : List Byte) :
    parseLength strictDER (encodeDERLength n ++ rest) = some (n, rest) := by
  unfold encodeDERLength
  split_ifs with h128
  · simp only [List.cons_append, List.nil_append, parseLength, h128, ↓reduceIte]
  · simp only [List.cons_append, parseLength]
    have hn0 : n ≠ 0 := by omega
    rcases toBigEndianBytes_head_ne_zero hn0 with ⟨b, tail, hmag, hbne⟩
    have hlen_le : (toBigEndianBytes n).length ≤ 126 := toBigEndianBytes_length_le hn
    have hlen_pos : 1 ≤ (toBigEndianBytes n).length := by rw [hmag]; simp
    have hhdr_lt : 128 + (toBigEndianBytes n).length < 256 := by omega
    have hhdr_val : (128 + (toBigEndianBytes n).length) % 256 =
        128 + (toBigEndianBytes n).length := Nat.mod_eq_of_lt hhdr_lt
    have hnot_short : ¬ ((128 + (toBigEndianBytes n).length) % 256 < 128) := by omega
    have hnot_res : ¬ ((128 + (toBigEndianBytes n).length) % 256 = 128 ∨
        (128 + (toBigEndianBytes n).length) % 256 = 255) := by omega
    have hk_eq : (128 + (toBigEndianBytes n).length) % 256 - 128 =
        (toBigEndianBytes n).length := by omega
    simp only [hnot_short, hnot_res, ↓reduceIte, hk_eq, List.length_append,
      Nat.le_add_right, List.take_left, List.drop_left, fromBigEndianBytes_toBigEndianBytes]
    cases strictDER with
    | false => rfl
    | true =>
      have hge128 : 128 ≤ n := by omega
      simp [hmag, hge128, hbne]

private theorem parseLength_encodeBERLongLength_step (strictDER : Bool) {k n : ℕ}
    (hk1 : 1 ≤ k) (hk126 : k ≤ 126) (rest : List Byte) :
    parseLength strictDER (encodeBERLongLength k n ++ rest) =
      if strictDER then
        match toFixedBigEndian k n with
        | [] => none
        | head :: _ =>
          if 128 ≤ fromBigEndianBytes (toFixedBigEndian k n) ∧ head.val ≠ 0 then
            some (fromBigEndianBytes (toFixedBigEndian k n), rest)
          else
            none
      else
        some (fromBigEndianBytes (toFixedBigEndian k n), rest) := by
  simp only [encodeBERLongLength, List.cons_append, parseLength]
  have hhdr : (128 + k) % 256 = 128 + k := Nat.mod_eq_of_lt (by omega)
  have h1 : ¬ ((128 + k) % 256 < 128) := by omega
  have h2 : ¬ ((128 + k) % 256 = 128 ∨ (128 + k) % 256 = 255) := by omega
  have hk_eq : (128 + k) % 256 - 128 = k := by omega
  have htake : (toFixedBigEndian k n ++ rest).take k = toFixedBigEndian k n := by
    rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  have hdrop : (toFixedBigEndian k n ++ rest).drop k = rest := by
    rw [List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp),
      List.nil_append]
  simp only [h1, h2, ↓reduceIte, hk_eq, List.length_append, length_toFixedBigEndian,
    Nat.le_add_right, htake, hdrop]

/-- Permissive BER (`strictDER = false`) parses any valid `k`-octet definite long-form length
(`1 ≤ k ≤ 126`, `n < 256^k`) back to `n` (`main.tex:158`). -/
theorem parseLength_ber_encodeBERLongLength {k n : ℕ} (hk1 : 1 ≤ k) (hk126 : k ≤ 126)
    (hn : n < 256 ^ k) (rest : List Byte) :
    parseLength false (encodeBERLongLength k n ++ rest) = some (n, rest) := by
  rw [parseLength_encodeBERLongLength_step false hk1 hk126 rest]
  simp [fromBigEndianBytes_toFixedBigEndian k n hn]

/-- Strict DER (`strictDER = true`) rejects any `k`-octet BER long-form length encoding of
`n < 128` (`main.tex:158, 162`). -/
theorem parseLength_der_encodeBERLongLength_none_of_lt {k n : ℕ} (hk1 : 1 ≤ k) (hk126 : k ≤ 126)
    (hn128 : n < 128) (rest : List Byte) :
    parseLength true (encodeBERLongLength k n ++ rest) = none := by
  have hn_pow : n < 256 ^ k := by
    have h256 : 256 ≤ 256 ^ k :=
      calc 256 = 256 ^ 1 := (Nat.pow_one 256).symm
        _ ≤ 256 ^ k := Nat.pow_le_pow_right (by decide) hk1
    omega
  rw [parseLength_encodeBERLongLength_step true hk1 hk126 rest]
  simp only [↓reduceIte, fromBigEndianBytes_toFixedBigEndian k n hn_pow]
  cases toFixedBigEndian k n with
  | nil => rfl
  | cons hd _ =>
    dsimp only
    split_ifs with hc
    · omega
    · rfl

/-- **Concrete paper example (`main.tex:158`)**: for length `32`, canonical DER emits `[0x20]`,
BER 1-octet long form emits `[0x81, 0x20]`, BER accepts both as `32`, and strict DER accepts
`[0x20]` while rejecting `[0x81, 0x20]`. -/
theorem der_vs_ber_length_32 :
    encodeDERLength 32 = [⟨0x20, by decide⟩] ∧
      encodeBERLongLength 1 32 = [⟨0x81, by decide⟩, ⟨0x20, by decide⟩] ∧
      parseLength false [⟨0x20, by decide⟩] = some (32, []) ∧
      parseLength false [⟨0x81, by decide⟩, ⟨0x20, by decide⟩] = some (32, []) ∧
      parseLength true [⟨0x20, by decide⟩] = some (32, []) ∧
      parseLength true [⟨0x81, by decide⟩, ⟨0x20, by decide⟩] = none := by
  have hder32 : encodeDERLength 32 = [⟨0x20, by decide⟩] := by decide
  have hber32 : encodeBERLongLength 1 32 = [⟨0x81, by decide⟩, ⟨0x20, by decide⟩] := by decide
  have hlt126 : 32 < 256 ^ 126 :=
    lt_of_lt_of_le (by decide : 32 < 256 ^ 1) (Nat.pow_le_pow_right (by decide) (by decide))
  refine ⟨hder32, hber32, ?_, ?_, ?_, ?_⟩
  · simpa [hder32] using parseLength_encodeDERLength false hlt126 []
  · simpa [hber32] using parseLength_ber_encodeBERLongLength (k := 1) (n := 32)
      (by decide) (by decide) (by decide) []
  · simpa [hder32] using parseLength_encodeDERLength true hlt126 []
  · simpa [hber32] using parseLength_der_encodeBERLongLength_none_of_lt (k := 1) (n := 32)
      (by decide) (by decide) (by decide) []

/-- Strict DER (`strictDER = true`) also rejects any BER long-form length encoding with a
redundant leading zero byte (`2 ≤ k ≤ 126`, `n < 256^(k - 1)`). -/
theorem parseLength_der_encodeBERLongLength_none_of_overlong {k n : ℕ}
    (hk2 : 2 ≤ k) (hk126 : k ≤ 126) (hn : n < 256 ^ (k - 1)) (rest : List Byte) :
    parseLength true (encodeBERLongLength k n ++ rest) = none := by
  have hhead_zero : ∀ (m x : ℕ), 1 ≤ m → x < 256 ^ (m - 1) →
      ∃ tl, toFixedBigEndian m x = ⟨0, by decide⟩ :: tl := by
    intro m
    induction m with
    | zero => intro _ hm; omega
    | succ m ih =>
      intro x _ hx
      cases m with
      | zero =>
        simp only [Nat.add_sub_cancel, Nat.pow_zero] at hx
        have : x = 0 := by omega
        subst this
        exact ⟨[], by rfl⟩
      | succ m' =>
        rw [toFixedBigEndian]
        have hx' : x / 256 < 256 ^ (m' + 1 - 1) := by
          simp only [Nat.add_sub_cancel] at hx ⊢
          rw [Nat.pow_succ] at hx
          exact Nat.div_lt_of_lt_mul (by omega)
        rcases ih (x / 256) (by omega) hx' with ⟨tl, htl⟩
        rw [htl]
        exact ⟨tl ++ [⟨x % 256, Nat.mod_lt _ (by decide)⟩], rfl⟩
  rw [parseLength_encodeBERLongLength_step true (by omega) hk126 rest]
  rcases hhead_zero k n (by omega) hn with ⟨tl, htl⟩
  simp [htl]

/-- **X.690 §10.1 length uniqueness**: any byte stream accepted by strict DER length parsing
equals `encodeDERLength n ++ rest`. -/
theorem parseLength_strictDER_roundTrip {bs rest : List Byte} {n : ℕ}
    (h : parseLength true bs = some (n, rest)) :
    bs = encodeDERLength n ++ rest ∧ n < 256 ^ 126 := by
  cases bs with
  | nil => simp [parseLength] at h
  | cons b₀ bs' =>
    simp only [parseLength] at h
    by_cases h128 : b₀.val < 128
    · simp only [h128, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨?_, ?_⟩
      · simp only [encodeDERLength, h128, ↓reduceDIte, List.cons_append, List.nil_append]
      · have hpow : 128 < 256 ^ 126 :=
          lt_of_lt_of_le (by decide : 128 < 256 ^ 1) (Nat.pow_le_pow_right (by decide) (by decide))
        exact lt_trans h128 hpow
    · simp only [h128, ↓reduceIte] at h
      by_cases hres : b₀.val = 128 ∨ b₀.val = 255
      · simp only [hres, ↓reduceIte, reduceCtorEq] at h
      · simp only [hres, ↓reduceIte] at h
        by_cases hklen : b₀.val - 128 ≤ bs'.length
        · simp only [hklen, ↓reduceIte] at h
          cases htake : bs'.take (b₀.val - 128) with
          | nil => simp [htake] at h
          | cons hd tl =>
            simp only [htake] at h
            by_cases hcond : 128 ≤ fromBigEndianBytes (hd :: tl) ∧ hd.val ≠ 0
            · simp only [hcond.1, hcond.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
                Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              have hmag := toBigEndianBytes_fromBigEndianBytes_of_head_ne_zero (hd :: tl) hd tl rfl
                hcond.2
              have hlen_take : (hd :: tl).length = b₀.val - 128 := by
                rw [← htake, List.length_take]
                exact Nat.min_eq_left hklen
              have hnot128 : ¬ (fromBigEndianBytes (hd :: tl) < 128) := by omega
              have hhdr_eq : (⟨(128 + (hd :: tl).length) % 256,
                  Nat.mod_lt _ (by decide)⟩ : Byte) = b₀ := by
                ext
                change (128 + (hd :: tl).length) % 256 = b₀.val
                have hlt : b₀.val < 256 := b₀.isLt
                have hsum : 128 + (hd :: tl).length = b₀.val := by omega
                rw [hsum, Nat.mod_eq_of_lt hlt]
              have hsplit : bs' = (hd :: tl) ++ bs'.drop (b₀.val - 128) := by
                rw [← htake, List.take_append_drop]
              refine ⟨?_, ?_⟩
              · simp only [encodeDERLength, hnot128, ↓reduceDIte, hmag, hhdr_eq, List.cons_append]
                rw [← List.cons_append, ← hsplit]
              · have hlt_pow := fromBigEndianBytes_lt_pow (hd :: tl)
                have hk_le : (hd :: tl).length ≤ 126 := by
                  have : b₀.val < 256 := b₀.isLt
                  omega
                exact lt_of_lt_of_le hlt_pow (Nat.pow_le_pow_right (by decide) hk_le)
            · simp only [hcond, ↓reduceIte, reduceCtorEq] at h
        · simp only [hklen, ↓reduceIte, reduceCtorEq] at h

/-! ### ASN.1 TLV Trees and BER / DER Parsers -/

/-- An ASN.1 TLV (Tag-Length-Value) logical tree (`main.tex:158-160`). -/
inductive ASN1Value where
  /-- Primitive ASN.1 element (`isConstructedTag tag = false`) carrying raw content octets. -/
  | primitive (tag : Byte) (content : List Byte)
  /-- Constructed ASN.1 element (`isConstructedTag tag = true`, e.g. `SEQUENCE 0x30`) carrying
  ordered child elements. -/
  | constructed (tag : Byte) (children : List ASN1Value)

mutual
/-- Computable decidable equality helper for `ASN1Value`. -/
def asn1DecEq : (a b : ASN1Value) → Decidable (a = b)
  | .primitive t₁ c₁, .primitive t₂ c₂ =>
    if ht : t₁ = t₂ then
      if hc : c₁ = c₂ then isTrue (by subst ht; subst hc; rfl)
      else isFalse (fun h => hc (by cases h; rfl))
    else isFalse (fun h => ht (by cases h; rfl))
  | .constructed t₁ ch₁, .constructed t₂ ch₂ =>
    if ht : t₁ = t₂ then
      match asn1ListDecEq ch₁ ch₂ with
      | isTrue hch => isTrue (by subst ht; subst hch; rfl)
      | isFalse hch => isFalse (fun h => hch (by cases h; rfl))
    else isFalse (fun h => ht (by cases h; rfl))
  | .primitive _ _, .constructed _ _ => isFalse (fun h => by cases h)
  | .constructed _ _, .primitive _ _ => isFalse (fun h => by cases h)

/-- Computable decidable equality helper for lists of `ASN1Value`. -/
def asn1ListDecEq : (l₁ l₂ : List ASN1Value) → Decidable (l₁ = l₂)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (fun h => by cases h)
  | _ :: _, [] => isFalse (fun h => by cases h)
  | x :: xs, y :: ys =>
    match asn1DecEq x y with
    | isFalse hxy => isFalse (fun h => hxy (List.cons.inj h).1)
    | isTrue hxy =>
      match asn1ListDecEq xs ys with
      | isFalse hxs => isFalse (fun h => hxs (List.cons.inj h).2)
      | isTrue hxs => isTrue (congrArg₂ List.cons hxy hxs)
end

/-- Computable decidable equality for `ASN1Value`. -/
instance instDecidableEqASN1Value : DecidableEq ASN1Value := asn1DecEq

mutual
/-- Canonical DER serialization of an `ASN1Value` (`main.tex:158`). -/
def encodeDER : ASN1Value → List Byte
  | .primitive tag content => tag :: encodeDERLength content.length ++ content
  | .constructed tag children =>
    let body := encodeDERList children
    tag :: encodeDERLength body.length ++ body

/-- Canonical DER serialization of a sequence of sibling `ASN1Value` nodes. -/
def encodeDERList : List ASN1Value → List Byte
  | [] => []
  | v :: vs => encodeDER v ++ encodeDERList vs
end

/-- Well-typedness and X.690 definite-length bounds for an `ASN1Value` tree. -/
def ASN1Value.WellFormed : ASN1Value → Prop
  | .primitive tag content => isConstructedTag tag = false ∧ content.length < 256 ^ 126
  | .constructed tag children =>
    isConstructedTag tag = true ∧
      (encodeDERList children).length < 256 ^ 126 ∧
      ∀ v ∈ children, v.WellFormed

mutual
/-- Recursive ASN.1 TLV parser with explicit fuel, parameterized by `strictDER : Bool`. -/
def parseASN1WithFuel (strictDER : Bool) : ℕ → List Byte → Option (ASN1Value × List Byte)
  | 0, _ => none
  | _ + 1, [] => none
  | fuel + 1, tag :: rest =>
    match parseLength strictDER rest with
    | none => none
    | some (len, afterLen) =>
      if len ≤ afterLen.length then
        let content := afterLen.take len
        let rem := afterLen.drop len
        if isConstructedTag tag then
          match parseASN1ListWithFuel strictDER fuel content with
          | none => none
          | some children => some (.constructed tag children, rem)
        else
          some (.primitive tag content, rem)
      else
        none

/-- Parse an exact concatenation of ASN.1 TLV siblings with fuel. -/
def parseASN1ListWithFuel (strictDER : Bool) : ℕ → List Byte → Option (List ASN1Value)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, bs =>
    match parseASN1WithFuel strictDER (fuel + 1) bs with
    | none => none
    | some (v, rest) =>
      match parseASN1ListWithFuel strictDER fuel rest with
      | none => none
      | some vs => some (v :: vs)
end

/-- Permissive ASN.1 BER decoder (`strictDER = false`; models GitHub's CMS parser,
`main.tex:162`). -/
def decodeBER (bs : List Byte) : Option ASN1Value :=
  match parseASN1WithFuel false (bs.length + 1) bs with
  | some (v, []) => some v
  | _ => none

/-- Strict ASN.1 DER decoder (`strictDER = true`; models `libksba` / `gpgsm`, `main.tex:162`). -/
def decodeDER (bs : List Byte) : Option ASN1Value :=
  match parseASN1WithFuel true (bs.length + 1) bs with
  | some (v, []) => some v
  | _ => none

/-! ### Round-trip and X.690 §10.1 non-malleability proofs -/

private theorem parseLength_strictDER_roundTrip_mutual :
    ∀ (fuel : ℕ),
      (∀ bs v rem, parseASN1WithFuel true fuel bs = some (v, rem) →
        bs = encodeDER v ++ rem) ∧
      (∀ bs vs, parseASN1ListWithFuel true fuel bs = some vs →
        bs = encodeDERList vs)
  | 0 => by
    refine ⟨fun bs v rem h => ?_, fun bs vs h => ?_⟩
    · simp [parseASN1WithFuel] at h
    · cases bs with
      | nil =>
        simp only [parseASN1ListWithFuel, Option.some.injEq] at h
        subst h; simp [encodeDERList]
      | cons _ _ => simp [parseASN1ListWithFuel] at h
  | fuel + 1 => by
    have ⟨ihNode, ihList⟩ := parseLength_strictDER_roundTrip_mutual fuel
    have hNode : ∀ bs v rem, parseASN1WithFuel true (fuel + 1) bs = some (v, rem) →
        bs = encodeDER v ++ rem := by
      intro bs v rem h
      cases bs with
      | nil => simp [parseASN1WithFuel] at h
      | cons tag rest =>
        simp only [parseASN1WithFuel] at h
        cases hlen : parseLength true rest with
        | none => simp [hlen] at h
        | some p =>
          rcases p with ⟨len, afterLen⟩
          simp only [hlen] at h
          by_cases hle : len ≤ afterLen.length
          · simp only [hle, ↓reduceIte] at h
            by_cases hcon : isConstructedTag tag = true
            · simp only [hcon, ↓reduceIte] at h
              cases hch : parseASN1ListWithFuel true fuel (afterLen.take len) with
              | none => simp [hch] at h
              | some children =>
                simp only [hch, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                have hrest := (parseLength_strictDER_roundTrip hlen).1
                have hbody := ihList (afterLen.take len) children hch
                have hlen_body : (encodeDERList children).length = len := by
                  rw [← hbody, List.length_take]
                  exact Nat.min_eq_left hle
                simp only [encodeDER, hlen_body, List.cons_append, List.append_assoc]
                rw [hrest, ← hbody, List.take_append_drop]
            · simp only [hcon, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
                Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              have hrest := (parseLength_strictDER_roundTrip hlen).1
              have hlen_c : (afterLen.take len).length = len := by
                rw [List.length_take]; exact Nat.min_eq_left hle
              simp only [encodeDER, hlen_c, List.cons_append, List.append_assoc]
              rw [hrest, List.take_append_drop]
          · simp only [hle, ↓reduceIte, reduceCtorEq] at h
    refine ⟨hNode, ?_⟩
    intro bs vs h
    cases bs with
    | nil =>
      simp only [parseASN1ListWithFuel, Option.some.injEq] at h
      subst h; simp [encodeDERList]
    | cons b bs' =>
      simp only [parseASN1ListWithFuel] at h
      cases h1 : parseASN1WithFuel true (fuel + 1) (b :: bs') with
      | none => simp [h1] at h
      | some p =>
        rcases p with ⟨v, rest⟩
        simp only [h1] at h
        cases h2 : parseASN1ListWithFuel true fuel rest with
        | none => simp [h2] at h
        | some vs' =>
          simp only [h2, Option.some.injEq] at h
          subst h
          have hb1 := hNode (b :: bs') v rest h1
          have hb2 := ihList rest vs' h2
          simp only [encodeDERList]
          rw [hb1, hb2]

/-- **X.690 §10.1 DER Round-Trip Non-Malleability (`main.tex:316-318`)**: strict DER parsing
satisfies `IsRoundTripNonMalleable decodeDER encodeDER`, so every DER-accepted byte string equals
the unique canonical DER serialization of its parsed `ASN1Value`. -/
theorem decodeDER_isRoundTripNonMalleable :
    IsRoundTripNonMalleable decodeDER encodeDER := by
  refine IsRoundTripNonMalleable.mk fun bs v h => ?_
  simp only [decodeDER] at h
  cases hp : parseASN1WithFuel true (bs.length + 1) bs with
  | none => simp [hp] at h
  | some p =>
    rcases p with ⟨v', rem⟩
    cases rem with
    | nil =>
      simp only [hp, Option.some.injEq] at h
      subst h
      have hrt := (parseLength_strictDER_roundTrip_mutual (bs.length + 1)).1 bs v' [] hp
      simpa using hrt.symm
    | cons _ _ => simp [hp] at h

/-- Corollary: strict DER decoding is injective on accepted byte strings (`main.tex:316-318`). -/
theorem decodeDER_injective {bs₁ bs₂ : List Byte} {v : ASN1Value}
    (h₁ : decodeDER bs₁ = some v) (h₂ : decodeDER bs₂ = some v) :
    bs₁ = bs₂ :=
  parse_injective_of_isRoundTripNonMalleable decodeDER_isRoundTripNonMalleable h₁ h₂

private theorem length_encodeDERLength_pos (n : ℕ) : 0 < (encodeDERLength n).length := by
  unfold encodeDERLength
  split_ifs <;> simp

private theorem length_encodeDER_ge_two (v : ASN1Value) : 2 ≤ (encodeDER v).length := by
  cases v with
  | primitive tag content =>
    simp only [encodeDER, List.cons_append, List.length_cons, List.length_append]
    have := length_encodeDERLength_pos content.length
    omega
  | constructed tag children =>
    simp only [encodeDER, List.cons_append, List.length_cons, List.length_append]
    have := length_encodeDERLength_pos (encodeDERList children).length
    omega

private theorem parseASN1ListWithFuel_nil (strictDER : Bool) (fuel : ℕ) :
    parseASN1ListWithFuel strictDER fuel [] = some [] := by
  cases fuel <;> simp [parseASN1ListWithFuel]

private theorem parseASN1ListWithFuel_of_ne_nil (strictDER : Bool) (fuel : ℕ)
    {bs : List Byte} (hne : bs ≠ []) :
    parseASN1ListWithFuel strictDER (fuel + 1) bs =
      match parseASN1WithFuel strictDER (fuel + 1) bs with
      | none => none
      | some (v, rest) =>
        match parseASN1ListWithFuel strictDER fuel rest with
        | none => none
        | some vs => some (v :: vs) := by
  cases bs with
  | nil => exact absurd rfl hne
  | cons b bs' =>
    rw [parseASN1ListWithFuel]
    exact List.cons_ne_nil b bs'

private theorem parseASN1WithFuel_encodeDER_mutual (strictDER : Bool) :
    ∀ (n : ℕ),
      (∀ v, v.WellFormed → (encodeDER v).length ≤ n → ∀ fuel rest, n ≤ fuel →
        parseASN1WithFuel strictDER fuel (encodeDER v ++ rest) = some (v, rest)) ∧
      (∀ vs, (∀ v ∈ vs, v.WellFormed) → (encodeDERList vs).length ≤ n →
        ∀ fuel, n ≤ fuel →
        parseASN1ListWithFuel strictDER fuel (encodeDERList vs) = some vs) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun v _ hlen => ?_, fun vs _ hlen fuel _ => ?_⟩
    · have := length_encodeDER_ge_two v; omega
    · cases vs with
      | nil => simp [encodeDERList, parseASN1ListWithFuel_nil]
      | cons v vs' =>
        have hv := length_encodeDER_ge_two v
        simp only [encodeDERList, List.length_append] at hlen
        omega
  | succ n ih =>
    have ⟨_, ihList⟩ := ih
    have hNode : ∀ v, v.WellFormed → (encodeDER v).length ≤ n + 1 → ∀ fuel rest, n + 1 ≤ fuel →
        parseASN1WithFuel strictDER fuel (encodeDER v ++ rest) = some (v, rest) := by
      intro v hwf hlen fuel rest hfuel
      cases fuel with
      | zero => omega
      | succ fuel' =>
        cases v with
        | primitive tag content =>
          simp only [ASN1Value.WellFormed] at hwf
          rcases hwf with ⟨htag, hlt⟩
          simp only [encodeDER, List.cons_append, List.append_assoc, parseASN1WithFuel]
          rw [parseLength_encodeDERLength strictDER hlt]
          simp [htag]
        | constructed tag children =>
          simp only [ASN1Value.WellFormed] at hwf
          rcases hwf with ⟨htag, hlt, hchWf⟩
          simp only [encodeDER, List.cons_append, List.append_assoc, parseASN1WithFuel]
          rw [parseLength_encodeDERLength strictDER hlt]
          simp only [List.length_append, Nat.le_add_right, ↓reduceIte, List.take_left,
            List.drop_left, htag]
          have hchLen : (encodeDERList children).length ≤ n := by
            simp only [encodeDER, List.cons_append, List.length_cons, List.length_append] at hlen
            have hpos := length_encodeDERLength_pos (encodeDERList children).length
            omega
          rw [ihList children hchWf hchLen fuel' (by omega)]
    refine ⟨hNode, ?_⟩
    intro vs hwf hlen fuel hfuel
    cases vs with
    | nil => simp [encodeDERList, parseASN1ListWithFuel_nil]
    | cons v vs' =>
      have hvLen : 2 ≤ (encodeDER v).length := length_encodeDER_ge_two v
      simp only [encodeDERList] at hlen ⊢
      have hlen_v : (encodeDER v).length ≤ n + 1 := by
        simp only [List.length_append] at hlen; omega
      have hlen_vs' : (encodeDERList vs').length ≤ n := by
        simp only [List.length_append] at hlen; omega
      cases fuel with
      | zero => omega
      | succ fuel' =>
        have hne : encodeDER v ++ encodeDERList vs' ≠ [] := by
          intro h; have := congrArg List.length h
          simp only [List.length_append, List.length_nil] at this; omega
        rw [parseASN1ListWithFuel_of_ne_nil strictDER fuel' hne]
        have hfirst : parseASN1WithFuel strictDER (fuel' + 1)
            (encodeDER v ++ encodeDERList vs') =
            some (v, encodeDERList vs') :=
          hNode v (hwf v List.mem_cons_self) hlen_v (fuel' + 1) _ hfuel
        rw [hfirst]
        dsimp only
        rw [ihList vs' (fun x hx => hwf x (List.mem_cons_of_mem _ hx)) hlen_vs'
          fuel' (by omega)]

/-- Every well-formed `ASN1Value` round-trips under both strict DER (`decodeDER`) and permissive
BER (`decodeBER`). -/
theorem decode_encodeDER (strictDER : Bool) {v : ASN1Value} (hwf : v.WellFormed) :
    (if strictDER then decodeDER (encodeDER v) else decodeBER (encodeDER v)) = some v := by
  have h := (parseASN1WithFuel_encodeDER_mutual strictDER (encodeDER v).length).1
    v hwf (le_refl _) ((encodeDER v).length + 1) [] (Nat.le_succ _)
  simp only [List.append_nil] at h
  cases strictDER <;> simp [decodeDER, decodeBER, h]

/-! ### CMS Interior Encoding Malleation (§3.3, `main.tex:156-163`) -/

/-- The raw content bytes (value field) of an `ASN1Value` under canonical DER encoding. -/
def asn1BodyDER : ASN1Value → List Byte
  | .primitive _ content => content
  | .constructed _ children => encodeDERList children

/-- The identifier (tag) octet of an `ASN1Value`. -/
def asn1Tag : ASN1Value → Byte
  | .primitive tag _ => tag
  | .constructed tag _ => tag

/-- Re-encode a single ASN.1 node using a `k`-octet BER long-form length header while keeping
its tag and DER-encoded body untouched (`main.tex:160`). -/
def encodeNonCanonicalBERNode (v : ASN1Value) (k : ℕ) : List Byte :=
  let body := asn1BodyDER v
  asn1Tag v :: encodeBERLongLength k body.length ++ body

/-- **CMS Interior Encoding Malleation (`main.tex:160`)**: given an outer CMS `SignedData`
`SEQUENCE` (`0x30`) with children `before ++ [target] ++ after`, re-encode the interior element
`target` using a `k`-octet BER long-form length and propagate the resulting byte-length delta
outward to the enclosing `SEQUENCE` length header. -/
def malleateCMSInterior (before : List ASN1Value) (target : ASN1Value)
    (after : List ASN1Value) (k : ℕ) : List Byte :=
  let inner := encodeDERList before ++ encodeNonCanonicalBERNode target k ++
    encodeDERList after
  asn1SequenceTag :: encodeDERLength inner.length ++ inner

/-- **BER Acceptance of Malleated CMS Envelope (`main.tex:160-162`)**: permissive BER decoding
recovers the exact original CMS `SignedData` `ASN1Value` tree (`before ++ [target] ++ after`),
leaving both the signed content and signature value untouched. -/
theorem malleateCMSInterior_ber_accept (before : List ASN1Value) (target : ASN1Value)
    (after : List ASN1Value) (k : ℕ)
    (hbefore : ∀ v ∈ before, v.WellFormed)
    (htarget : target.WellFormed)
    (hafter : ∀ v ∈ after, v.WellFormed)
    (hk1 : 1 ≤ k) (hk126 : k ≤ 126)
    (htfit : (asn1BodyDER target).length < 256 ^ k)
    (houter : (encodeDERList before ++ encodeNonCanonicalBERNode target k ++
      encodeDERList after).length < 256 ^ 126) :
    decodeBER (malleateCMSInterior before target after k) =
      some (.constructed asn1SequenceTag (before ++ target :: after)) := by
  let inner := encodeDERList before ++ encodeNonCanonicalBERNode target k ++
    encodeDERList after
  have htarget_parse : ∀ fuel rest, (asn1BodyDER target).length ≤ fuel →
      parseASN1WithFuel false (fuel + 1) (encodeNonCanonicalBERNode target k ++ rest) =
        some (target, rest) := by
    intro fuel rest hfuel
    cases target with
    | primitive tag content =>
      simp only [ASN1Value.WellFormed] at htarget
      simp only [asn1BodyDER] at htfit hfuel
      rcases htarget with ⟨htag, _⟩
      simp only [encodeNonCanonicalBERNode, asn1BodyDER, asn1Tag, List.cons_append,
        List.append_assoc, parseASN1WithFuel]
      rw [parseLength_ber_encodeBERLongLength hk1 hk126 htfit]
      simp [htag]
    | constructed tag children =>
      simp only [ASN1Value.WellFormed] at htarget
      simp only [asn1BodyDER] at htfit hfuel
      rcases htarget with ⟨htag, _, hchWf⟩
      simp only [encodeNonCanonicalBERNode, asn1BodyDER, asn1Tag, List.cons_append,
        List.append_assoc, parseASN1WithFuel]
      rw [parseLength_ber_encodeBERLongLength hk1 hk126 htfit]
      simp only [List.length_append, Nat.le_add_right, ↓reduceIte, List.take_left,
        List.drop_left, htag]
      rw [(parseASN1WithFuel_encodeDER_mutual false
        (encodeDERList children).length).2 children hchWf (le_refl _) fuel hfuel]
  have hlist_parse : ∀ (pref : List ASN1Value) (fuel : ℕ),
      (∀ v ∈ pref, v.WellFormed) →
      (encodeDERList pref ++ encodeNonCanonicalBERNode target k ++
        encodeDERList after).length ≤ fuel →
      parseASN1ListWithFuel false fuel
        (encodeDERList pref ++ encodeNonCanonicalBERNode target k ++
          encodeDERList after) =
        some (pref ++ target :: after) := by
    intro pref
    induction pref with
    | nil =>
      intro fuel _ hfuel
      simp only [encodeDERList, List.nil_append] at hfuel ⊢
      have hne : encodeNonCanonicalBERNode target k ++ encodeDERList after ≠ [] := by
        simp [encodeNonCanonicalBERNode]
      cases fuel with
      | zero =>
        have : 0 < (encodeNonCanonicalBERNode target k ++ encodeDERList after).length := by
          simp [encodeNonCanonicalBERNode, encodeBERLongLength]
        omega
      | succ fuel' =>
        rw [parseASN1ListWithFuel_of_ne_nil false fuel' hne]
        have hlen_t : (asn1BodyDER target).length ≤ fuel' := by
          simp only [encodeNonCanonicalBERNode, encodeBERLongLength, List.cons_append,
            List.length_cons, List.length_append, length_toFixedBigEndian] at hfuel
          omega
        rw [htarget_parse fuel' (encodeDERList after) hlen_t]
        dsimp only
        have hlen_a : (encodeDERList after).length ≤ fuel' := by
          simp only [encodeNonCanonicalBERNode, encodeBERLongLength, List.cons_append,
            List.length_cons, List.length_append, length_toFixedBigEndian] at hfuel
          omega
        rw [(parseASN1WithFuel_encodeDER_mutual false
          (encodeDERList after).length).2 after hafter (le_refl _) fuel' hlen_a]
    | cons u us ihu =>
      intro fuel hpf hfuel
      simp only [encodeDERList, List.append_assoc] at hfuel ⊢
      have huLen : 2 ≤ (encodeDER u).length := length_encodeDER_ge_two u
      cases fuel with
      | zero =>
        simp only [List.length_append] at hfuel; omega
      | succ fuel' =>
        have hne : encodeDER u ++ (encodeDERList us ++
            (encodeNonCanonicalBERNode target k ++ encodeDERList after)) ≠ [] := by
          intro h; have := congrArg List.length h; simp only [List.length_append,
            List.length_nil] at this; omega
        rw [parseASN1ListWithFuel_of_ne_nil false fuel' hne]
        have hlen_u : (encodeDER u).length ≤ fuel' + 1 := by
          simp only [List.length_append] at hfuel; omega
        have hfirst := (parseASN1WithFuel_encodeDER_mutual false (encodeDER u).length).1
          u (hpf u List.mem_cons_self) (le_refl _) (fuel' + 1)
          (encodeDERList us ++
            (encodeNonCanonicalBERNode target k ++ encodeDERList after)) hlen_u
        rw [hfirst]
        dsimp only
        have hlen_rem : (encodeDERList us ++ encodeNonCanonicalBERNode target k ++
            encodeDERList after).length ≤ fuel' := by
          simp only [List.length_append] at hfuel ⊢; omega
        have hrec := ihu fuel' (fun x hx => hpf x (List.mem_cons_of_mem _ hx)) hlen_rem
        simp only [List.append_assoc] at hrec
        rw [hrec]
        rfl
  simp only [decodeBER]
  have hparseOuter :
      parseASN1WithFuel false ((malleateCMSInterior before target after k).length + 1)
        (malleateCMSInterior before target after k) =
      some (.constructed asn1SequenceTag (before ++ target :: after), []) := by
    have hfuel_inner : inner.length ≤
        (asn1SequenceTag :: (encodeDERLength inner.length ++ inner)).length := by
      simp only [List.length_cons, List.length_append]; omega
    dsimp only [inner] at hfuel_inner
    conv_lhs => rw [malleateCMSInterior]
    simp only [List.cons_append, parseASN1WithFuel]
    rw [parseLength_encodeDERLength false houter]
    have hseq : isConstructedTag asn1SequenceTag = true := by decide
    simp only [le_refl, ↓reduceIte, List.take_length, List.drop_length, hseq]
    rw [hlist_parse before _ hbefore hfuel_inner]
  rw [hparseOuter]

/-- **Strict DER Rejection of Malleated CMS Envelope (`main.tex:160-162`)**: when the interior
element `target` has short-form DER length (`(asn1BodyDER target).length < 128`) and is
re-encoded in `k`-octet BER long form (`1 ≤ k ≤ 126`), strict DER decoding (`decodeDER`)
returns `none` (rejecting the envelope, as `libksba` / `gpgsm` do). -/
theorem malleateCMSInterior_der_reject (before : List ASN1Value) (target : ASN1Value)
    (after : List ASN1Value) (k : ℕ)
    (hbefore : ∀ v ∈ before, v.WellFormed)
    (hk1 : 1 ≤ k) (hk126 : k ≤ 126)
    (ht128 : (asn1BodyDER target).length < 128)
    (houter : (encodeDERList before ++ encodeNonCanonicalBERNode target k ++
      encodeDERList after).length < 256 ^ 126) :
    decodeDER (malleateCMSInterior before target after k) = none := by
  have hcontra : ∀ (pref : List ASN1Value) (fuel : ℕ),
      (∀ u ∈ pref, u.WellFormed) →
      (encodeDERList pref ++ encodeNonCanonicalBERNode target k ++
        encodeDERList after).length ≤ fuel →
      parseASN1ListWithFuel true fuel
        (encodeDERList pref ++ encodeNonCanonicalBERNode target k ++
          encodeDERList after) = none := by
    intro pref
    induction pref with
    | nil =>
      intro fuel _ hfuel
      simp only [encodeDERList, List.nil_append] at hfuel ⊢
      cases fuel with
      | zero =>
        have : 0 < (encodeNonCanonicalBERNode target k ++ encodeDERList after).length := by
          simp [encodeNonCanonicalBERNode, encodeBERLongLength]
        omega
      | succ fuel' =>
        have hne' : encodeNonCanonicalBERNode target k ++ encodeDERList after ≠ [] := by
          simp [encodeNonCanonicalBERNode]
        rw [parseASN1ListWithFuel_of_ne_nil true fuel' hne']
        simp only [encodeNonCanonicalBERNode, List.cons_append, List.append_assoc,
          parseASN1WithFuel]
        rw [parseLength_der_encodeBERLongLength_none_of_lt hk1 hk126 ht128]
    | cons u us ihu =>
      intro fuel hpf hfuel
      simp only [encodeDERList, List.append_assoc] at hfuel ⊢
      have huLen : 2 ≤ (encodeDER u).length := length_encodeDER_ge_two u
      cases fuel with
      | zero => simp only [List.length_append] at hfuel; omega
      | succ fuel' =>
        have hne' : encodeDER u ++ (encodeDERList us ++
            (encodeNonCanonicalBERNode target k ++ encodeDERList after)) ≠ [] := by
          intro h; have := congrArg List.length h
          simp only [List.length_append, List.length_nil] at this; omega
        rw [parseASN1ListWithFuel_of_ne_nil true fuel' hne']
        have hlen_u : (encodeDER u).length ≤ fuel' + 1 := by
          simp only [List.length_append] at hfuel; omega
        have hfirst := (parseASN1WithFuel_encodeDER_mutual true (encodeDER u).length).1
          u (hpf u List.mem_cons_self) (le_refl _) (fuel' + 1)
          (encodeDERList us ++
            (encodeNonCanonicalBERNode target k ++ encodeDERList after)) hlen_u
        rw [hfirst]
        dsimp only
        have hlen_rem : (encodeDERList us ++ encodeNonCanonicalBERNode target k ++
            encodeDERList after).length ≤ fuel' := by
          simp only [List.length_append] at hfuel ⊢; omega
        have hrec := ihu fuel' (fun x hx => hpf x (List.mem_cons_of_mem _ hx))
          hlen_rem
        simp only [List.append_assoc] at hrec
        rw [hrec]
  have hparseOuter :
      parseASN1WithFuel true ((malleateCMSInterior before target after k).length + 1)
        (malleateCMSInterior before target after k) = none := by
    let inner := encodeDERList before ++ encodeNonCanonicalBERNode target k ++
      encodeDERList after
    have hlen_le : inner.length ≤
        (asn1SequenceTag :: (encodeDERLength inner.length ++ inner)).length := by
      simp only [List.length_cons, List.length_append]; omega
    dsimp only [inner] at hlen_le
    conv_lhs => rw [malleateCMSInterior]
    simp only [List.cons_append, parseASN1WithFuel]
    rw [parseLength_encodeDERLength true houter]
    have hseq : isConstructedTag asn1SequenceTag = true := by decide
    simp only [le_refl, ↓reduceIte, List.take_length, List.drop_length, hseq]
    rw [hcontra before _ hbefore hlen_le]
  simp only [decodeDER, hparseOuter]

/-! ### S/MIME Local vs. Server Verdict Divergence (Table 1, `main.tex:160-162, 174`) -/

/-- Strict local S/MIME CMS verifier (`gpgsm` / `libksba`): enforces strict DER parsing before
running the underlying signer verifier `cmsAlgoVerify` (`main.tex:162`). -/
def smimeLocalVerify {PK : Type*}
    (cmsAlgoVerify : PK → List Byte → ASN1Value → Bool)
    (pk : PK) (payload : List Byte) (cmsBytes : List Byte) : Bool :=
  match decodeDER cmsBytes with
  | none => false
  | some env => cmsAlgoVerify pk payload env

/-- Permissive forge S/MIME CMS verifier (GitHub): parses BER without enforcing X.690 §10.1
DER canonical lengths before running `cmsAlgoVerify` (`main.tex:162, 188`). -/
def smimeForgeVerify {PK : Type*}
    (cmsAlgoVerify : PK → List Byte → ASN1Value → Bool)
    (pk : PK) (payload : List Byte) (cmsBytes : List Byte) : Bool :=
  match decodeBER cmsBytes with
  | none => false
  | some env => cmsAlgoVerify pk payload env

/-- Semantic evaluation of `smimeLocalVerify` when `decodeDER` succeeds. -/
theorem smimeLocalVerify_of_decodeDER_some {PK : Type*}
    (cmsAlgoVerify : PK → List Byte → ASN1Value → Bool)
    (pk : PK) (payload cmsBytes : List Byte) {env : ASN1Value}
    (h : decodeDER cmsBytes = some env) :
    smimeLocalVerify cmsAlgoVerify pk payload cmsBytes = cmsAlgoVerify pk payload env := by
  simp [smimeLocalVerify, h]

/-- Semantic evaluation of `smimeLocalVerify` when `decodeDER` rejects the encoding. -/
theorem smimeLocalVerify_of_decodeDER_none {PK : Type*}
    (cmsAlgoVerify : PK → List Byte → ASN1Value → Bool)
    (pk : PK) (payload cmsBytes : List Byte)
    (h : decodeDER cmsBytes = none) :
    smimeLocalVerify cmsAlgoVerify pk payload cmsBytes = false := by
  simp [smimeLocalVerify, h]

/-- Semantic evaluation of `smimeForgeVerify` when `decodeBER` succeeds. -/
theorem smimeForgeVerify_of_decodeBER_some {PK : Type*}
    (cmsAlgoVerify : PK → List Byte → ASN1Value → Bool)
    (pk : PK) (payload cmsBytes : List Byte) {env : ASN1Value}
    (h : decodeBER cmsBytes = some env) :
    smimeForgeVerify cmsAlgoVerify pk payload cmsBytes = cmsAlgoVerify pk payload env := by
  simp [smimeForgeVerify, h]

/-- **S/MIME Encoding Malleation and Local-vs-Forge Divergence (Table 1, `main.tex:158-163, 174`)**:
for any underlying CMS signer algorithm verifier (RSA-2048, RSA-4096, ECDSA P-256, ECDSA P-384),
rewriting an interior short-form length field into a `k`-octet BER long form inside a valid DER
CMS `SignedData` `SEQUENCE` produces a malleated commit that:
1. preserves the commit payload (`tree`, `parents`, `author`, `committer`, `message`),
2. is **rejected** by strict local verification (`smimeLocalVerify = false`),
3. is **accepted** by permissive forge verification (`smimeForgeVerify = true`),
4. has a strictly distinct Git object serialization and commit hash (absent a collision of `H`). -/
theorem smime_local_vs_forge_divergence {PK Digest : Type*}
    (H : List Byte → Digest)
    (cmsAlgoVerify : PK → List Byte → ASN1Value → Bool)
    (pk : PK) (p : CommitPayload)
    (before : List ASN1Value) (target : ASN1Value) (after : List ASN1Value) (k : ℕ)
    (hbefore : ∀ v ∈ before, v.WellFormed)
    (htarget : target.WellFormed)
    (hafter : ∀ v ∈ after, v.WellFormed)
    (hk1 : 1 ≤ k) (hk126 : k ≤ 126)
    (ht128 : (asn1BodyDER target).length < 128)
    (houterDER : (encodeDERList (before ++ target :: after)).length < 256 ^ 126)
    (houterBER : (encodeDERList before ++ encodeNonCanonicalBERNode target k ++
      encodeDERList after).length < 256 ^ 126)
    (hvalid : cmsAlgoVerify pk (serializePayload p)
      (.constructed asn1SequenceTag (before ++ target :: after)) = true)
    (hnc : NoCollisionAt H
      (serializeGitObject (GitCommit.signed p (malleateCMSInterior before target after k)))
      (serializeGitObject (GitCommit.signed p
        (encodeDER (.constructed asn1SequenceTag (before ++ target :: after)))))) :
    let origEnv := ASN1Value.constructed asn1SequenceTag (before ++ target :: after)
    let origSig := encodeDER origEnv
    let malSig := malleateCMSInterior before target after k
    let c := GitCommit.signed p origSig
    let c' := GitCommit.signed p malSig
    c'.payload = c.payload ∧
      smimeLocalVerify cmsAlgoVerify pk (serializePayload p) origSig = true ∧
      smimeForgeVerify cmsAlgoVerify pk (serializePayload p) origSig = true ∧
      smimeLocalVerify cmsAlgoVerify pk (serializePayload p) malSig = false ∧
      smimeForgeVerify cmsAlgoVerify pk (serializePayload p) malSig = true ∧
      serializeGitObject c' ≠ serializeGitObject c ∧
      commitHash H c' ≠ commitHash H c := by
  intro origEnv origSig malSig c c'
  have hwfEnv : origEnv.WellFormed := by
    simp only [origEnv, ASN1Value.WellFormed]
    refine ⟨by decide, houterDER, ?_⟩
    intro v hv
    simp only [List.mem_append, List.mem_cons] at hv
    rcases hv with hb | rfl | ha
    · exact hbefore v hb
    · exact htarget
    · exact hafter v ha
  have hderOrig : decodeDER origSig = some origEnv := by
    simpa using decode_encodeDER true hwfEnv
  have hberOrig : decodeBER origSig = some origEnv := by
    simpa using decode_encodeDER false hwfEnv
  have htfit : (asn1BodyDER target).length < 256 ^ k := by
    have h256 : 256 ≤ 256 ^ k :=
      calc 256 = 256 ^ 1 := (Nat.pow_one 256).symm
        _ ≤ 256 ^ k := Nat.pow_le_pow_right (by decide) hk1
    omega
  have hberMal : decodeBER malSig = some origEnv :=
    malleateCMSInterior_ber_accept before target after k hbefore htarget hafter hk1 hk126
      htfit houterBER
  have hderMal : decodeDER malSig = none :=
    malleateCMSInterior_der_reject before target after k hbefore hk1 hk126
      ht128 houterBER
  have hsigNe : malSig ≠ origSig := by
    intro heq
    rw [heq, hderOrig] at hderMal
    cases hderMal
  have hserNe : serializeGitObject c' ≠ serializeGitObject c :=
    fun h => hsigNe (serializeGitObject_signed_inj_sig h)
  refine ⟨by simp only [c, c', GitCommit.signed_payload], ?_, ?_, ?_, ?_, hserNe,
    commitHash_ne_of_noCollisionAt hnc hserNe⟩
  · rw [smimeLocalVerify_of_decodeDER_some _ _ _ _ hderOrig]; exact hvalid
  · rw [smimeForgeVerify_of_decodeBER_some _ _ _ _ hberOrig]; exact hvalid
  · exact smimeLocalVerify_of_decodeDER_none _ _ _ _ hderMal
  · rw [smimeForgeVerify_of_decodeBER_some _ _ _ _ hberMal]; exact hvalid

/-! ### Concrete Non-Degenerate S/MIME CMS Witness (`main.tex:158-162`) -/

/-- Concrete interior 32-byte `OCTET STRING` (`0x04`, length `32` = `0x20`) matching the paper's
exact length-32 example (`main.tex:158`). -/
def witnessCMSInterior : ASN1Value :=
  ASN1Value.primitive asn1OctetStringTag (List.replicate 32 ⟨0x42, by decide⟩)

/-- Concrete CMS `SignedData` `SEQUENCE` containing an algorithm-identifier octet string, the
32-byte interior `witnessCMSInterior`, and a 64-byte signature octet string. -/
def witnessCMSEnvelope : ASN1Value :=
  ASN1Value.constructed asn1SequenceTag
    [ASN1Value.primitive asn1OctetStringTag [⟨0x01, by decide⟩, ⟨0x02, by decide⟩],
     witnessCMSInterior,
     ASN1Value.primitive asn1OctetStringTag (List.replicate 64 ⟨0x99, by decide⟩)]

/-- **Concrete S/MIME Encoding Malleation Witness**: rewriting the 32-byte interior `OCTET STRING`
length from DER `0x20` to BER `0x81 0x20` and propagating the outer `SEQUENCE` length produces
a byte-distinct CMS envelope rejected by strict DER (`gpgsm`) and accepted by BER (GitHub). -/
theorem smime_concrete_witness :
    let before := [ASN1Value.primitive asn1OctetStringTag [⟨0x01, by decide⟩, ⟨0x02, by decide⟩]]
    let after := [ASN1Value.primitive asn1OctetStringTag (List.replicate 64 ⟨0x99, by decide⟩)]
    let origSig := encodeDER witnessCMSEnvelope
    let malSig := malleateCMSInterior before witnessCMSInterior after 1
    decodeDER origSig = some witnessCMSEnvelope ∧
      decodeBER origSig = some witnessCMSEnvelope ∧
      decodeDER malSig = none ∧
      decodeBER malSig = some witnessCMSEnvelope ∧
      malSig ≠ origSig := by
  intro before after origSig malSig
  have hpow : 256 ≤ 256 ^ 126 :=
    calc 256 = 256 ^ 1 := (Nat.pow_one 256).symm
      _ ≤ 256 ^ 126 := Nat.pow_le_pow_right (by decide) (by decide)
  have hbefore : ∀ v ∈ before, v.WellFormed := by
    intro v hv
    simp only [before, List.mem_singleton] at hv
    subst hv
    simp only [ASN1Value.WellFormed, List.length_cons, List.length_nil]
    exact ⟨by decide, by omega⟩
  have htarget : witnessCMSInterior.WellFormed := by
    simp only [witnessCMSInterior, ASN1Value.WellFormed, List.length_replicate]
    exact ⟨by decide, by omega⟩
  have hafter : ∀ v ∈ after, v.WellFormed := by
    intro v hv
    simp only [after, List.mem_singleton] at hv
    subst hv
    simp only [ASN1Value.WellFormed, List.length_replicate]
    exact ⟨by decide, by omega⟩
  have houterDER : (encodeDERList (before ++ witnessCMSInterior :: after)).length < 256 ^ 126 := by
    have hlen : (encodeDERList (before ++ witnessCMSInterior :: after)).length = 104 := by
      simp [before, after, witnessCMSInterior, encodeDERList, encodeDER, encodeDERLength]
    omega
  have houterBER : (encodeDERList before ++ encodeNonCanonicalBERNode witnessCMSInterior 1 ++
      encodeDERList after).length < 256 ^ 126 := by
    have hlen : (encodeDERList before ++ encodeNonCanonicalBERNode witnessCMSInterior 1 ++
        encodeDERList after).length = 105 := by
      simp [before, after, witnessCMSInterior, encodeDERList, encodeDER, encodeDERLength,
        encodeNonCanonicalBERNode, asn1BodyDER, encodeBERLongLength]
    omega
  have hwfEnv : witnessCMSEnvelope.WellFormed := by
    simp only [witnessCMSEnvelope, ASN1Value.WellFormed]
    refine ⟨by decide, houterDER, ?_⟩
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact hbefore _ List.mem_cons_self
    · exact htarget
    · exact hafter _ List.mem_cons_self
  have hderOrig : decodeDER origSig = some witnessCMSEnvelope := by
    simpa [origSig] using decode_encodeDER true hwfEnv
  have hberOrig : decodeBER origSig = some witnessCMSEnvelope := by
    simpa [origSig] using decode_encodeDER false hwfEnv
  have hderMal : decodeDER malSig = none :=
    malleateCMSInterior_der_reject before witnessCMSInterior after 1
      hbefore (by decide) (by decide)
      (by simp [witnessCMSInterior, asn1BodyDER]) houterBER
  have hberMal : decodeBER malSig = some witnessCMSEnvelope :=
    malleateCMSInterior_ber_accept before witnessCMSInterior after 1
      hbefore htarget hafter (by decide) (by decide)
      (by simp [witnessCMSInterior, asn1BodyDER]) houterBER
  have hne : malSig ≠ origSig := by
    intro heq; rw [heq, hderOrig] at hderMal; cases hderMal
  exact ⟨hderOrig, hberOrig, hderMal, hberMal, hne⟩

end Papers.arxiv_2607_02820
