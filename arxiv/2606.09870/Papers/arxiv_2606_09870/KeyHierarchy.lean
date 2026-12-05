module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Magarshak, "Safecloud: A
   Distributed, Encrypted Storage Cloud for Streaming", arXiv:2606.09870,
   https://arxiv.org/abs/2606.09870. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Primitives.Hash.HMAC
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Safecloud One-Root Key Hierarchy and Derivation Agreement

This module formalizes Section 3.1, Section 3.2 (Theorem 1), and Section 3.4 of Gregory Magarshak,
*Safecloud: A Distributed, Encrypted Storage Cloud for Streaming* (`arXiv:2606.09870`):

- **Definition 1 (`def:derive`, `main.tex:269-276`)**: `deriveHKDF`, instantiating RFC 5869
  HKDF-SHA256 with `IKM = s`, `salt = SHA256(c)`, `info = ℓ`, and output length `L = 32` bytes via
  `Cslib.Crypto.HMAC.hmacSHA256` and `Cslib.Crypto.SHA2.sha256Bytes`, together with 12-byte IV
  truncation `deriveIV12`.
- **Canonical domain-separated label algebra**: `KeyLabel` covering `enc.root`, `access.root`,
  `track.<name>`, `subtree.<S>.<E>`, `chunk.key.<j>`, and `chunk.iv.<j>`, with an unconditionally
  injective exact ASCII byte encoding (`KeyLabel.toBytes`) and big-endian bit encoding
  (`KeyLabel.toBits`), plus the injective absolute-position AAD encoding `chunkAAD`
  (`"safecloud.chunk:" || i`, `main.tex:362`, `397-401`).
- **One-root key hierarchy (`main.tex:278-289`, `500-510`)**: path-indexed top-down derivation
  `derivePath` parameterized over an arbitrary derivation function (and specialized to
  `deriveHKDF`), defining the encryption root `e`, access root `a`, track keys, subtree keys
  `k^{sub}_{[S,E)}`, and chunk keys/IVs `(k_i, v_i)`.
- **Theorem 1 (`thm:agree`, `main.tex:296-314`)**: `derivation_agreement`,
  `derivation_agreement_track`, `derivation_agreement_hkdf`, and `derivation_agreement_path`,
  proving that an owner deriving from root `r` and a grantee deriving from the subtree key
  `k^{sub}_{[S,E)}` obtain identical chunk keys and IVs for every `i ∈ [S, E)`.
- **Owner-scoped convergence (`main.tex:387-396`)**: `owner_convergent_encryption`, showing that
  identical content under the same root yields identical chunk keys, IVs, ciphertexts, and CIDs.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2606_09870

open Cslib.Crypto

/-! ### ASCII and Decimal Byte Encodings -/

/-- Encode an ASCII string literal as a list of `Cslib.Crypto.Byte` values. -/
def asciiBytes (s : String) : List Byte :=
  s.toList.map fun c => ⟨c.toNat % 256, by omega⟩

/-- The byte length of `asciiBytes s` equals `s.toList.length`. -/
theorem length_asciiBytes (s : String) : (asciiBytes s).length = s.toList.length := by
  simp [asciiBytes]

/-- Encode a natural number in canonical base-10 ASCII (`"0"`, `"1"`, `"2"`, …). -/
def natToDecimalBytes (n : ℕ) : List Byte :=
  if n = 0 then
    [⟨0x30, by decide⟩]
  else
    (Nat.digits 10 n).reverse.map fun d =>
      ⟨0x30 + d % 10, by omega⟩

private theorem mem_natToDecimalBytes_range {n : ℕ} {b : Byte}
    (hb : b ∈ natToDecimalBytes n) : 0x30 ≤ b.val ∧ b.val ≤ 0x39 := by
  unfold natToDecimalBytes at hb
  split at hb
  · simp only [List.mem_singleton] at hb
    subst hb
    decide
  · obtain ⟨d, -, rfl⟩ := List.mem_map.mp hb
    dsimp only
    omega

private theorem dot_not_mem_natToDecimalBytes (n : ℕ) :
    (⟨0x2e, by decide⟩ : Byte) ∉ natToDecimalBytes n := by
  intro hmem
  have hr := mem_natToDecimalBytes_range hmem
  dsimp only at hr
  omega

private theorem head_natToDecimalBytes_ne_zero {n : ℕ} (hn : n ≠ 0) :
    (natToDecimalBytes n).head? ≠ some ⟨0x30, by decide⟩ := by
  have hne : Nat.digits 10 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn
  have hlast : (Nat.digits 10 n).getLast hne ≠ 0 := Nat.getLast_digit_ne_zero 10 hn
  have hlt : (Nat.digits 10 n).getLast hne < 10 :=
    Nat.digits_lt_base (by decide) (List.getLast_mem hne)
  unfold natToDecimalBytes
  simp only [hn, ↓reduceIte, List.head?_map, List.head?_reverse, List.getLast?_eq_some_getLast hne,
    Option.map_some, ne_eq, Option.some.injEq, Fin.ext_iff]
  rw [Nat.mod_eq_of_lt hlt]
  omega

/-- Canonical decimal ASCII byte encoding is injective on `ℕ`. -/
theorem natToDecimalBytes_injective : Function.Injective natToDecimalBytes := by
  intro m n h
  by_cases hm : m = 0
  · subst hm
    by_cases hn : n = 0
    · exact hn.symm
    · exfalso
      have hhead := congrArg List.head? h
      simp only [natToDecimalBytes, ↓reduceIte, List.head?_cons] at hhead
      exact head_natToDecimalBytes_ne_zero hn hhead.symm
  · by_cases hn : n = 0
    · subst hn
      exfalso
      have hhead := congrArg List.head? h
      simp only [natToDecimalBytes, ↓reduceIte, List.head?_cons] at hhead
      exact head_natToDecimalBytes_ne_zero hm hhead
    · unfold natToDecimalBytes at h
      simp only [hm, hn, ↓reduceIte] at h
      have hlen : (Nat.digits 10 m).reverse.length = (Nat.digits 10 n).reverse.length := by
        simpa only [List.length_map] using congrArg List.length h
      have hrev : (Nat.digits 10 m).reverse = (Nat.digits 10 n).reverse := by
        refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
        have hget := congrArg (fun l => l[i]?) h
        simp only [List.getElem?_map, List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂,
          Option.map_some, Option.some.injEq, Fin.ext_iff] at hget
        have hd₁ : (Nat.digits 10 m).reverse[i] < 10 :=
          Nat.digits_lt_base (by decide) (List.mem_reverse.mp (List.getElem_mem hi₁))
        have hd₂ : (Nat.digits 10 n).reverse[i] < 10 :=
          Nat.digits_lt_base (by decide) (List.mem_reverse.mp (List.getElem_mem hi₂))
        rw [Nat.mod_eq_of_lt hd₁, Nat.mod_eq_of_lt hd₂] at hget
        omega
      have hdig : Nat.digits 10 m = Nat.digits 10 n := List.reverse_injective hrev
      calc
        m = Nat.ofDigits 10 (Nat.digits 10 m) := (Nat.ofDigits_digits 10 m).symm
        _ = Nat.ofDigits 10 (Nat.digits 10 n) := congrArg (Nat.ofDigits 10) hdig
        _ = n := Nat.ofDigits_digits 10 n

/-- Big-endian bit serialization `Cslib.Crypto.bytesToBitsBE` is injective on byte lists. -/
theorem bytesToBitsBE_injective : Function.Injective bytesToBitsBE := by
  intro xs ys h
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have hlen := congrArg List.length h
      simp only [bytesToBitsBE, List.length_nil, List.length_append, length_bytesToBitsBE,
        byteBitsBE, Cslib.BitString.length_binaryWord y.isLt] at hlen
      omega
  | cons x xs ih =>
    cases ys with
    | nil =>
      have hlen := congrArg List.length h
      simp only [bytesToBitsBE, List.length_nil, List.length_append, length_bytesToBitsBE,
        byteBitsBE, Cslib.BitString.length_binaryWord x.isLt] at hlen
      omega
    | cons y ys =>
      simp only [bytesToBitsBE] at h
      have hblen : (byteBitsBE x).length = (byteBitsBE y).length := by
        simp only [byteBitsBE, Cslib.BitString.length_binaryWord x.isLt,
          Cslib.BitString.length_binaryWord y.isLt]
      obtain ⟨hxy, htail⟩ := List.append_inj h hblen
      have hbyte : x = y := by
        have := congrArg byteOfBitsBE hxy
        simpa only [byteOfBitsBE_byteBitsBE] using this
      rw [hbyte, ih htail]

/-! ### Definition 1: RFC 5869 HKDF-SHA256 Derivation Primitive (`def:derive`) -/

/-- RFC 5869 `HKDF-Extract` instantiated with `HMAC-SHA256`:
`PRK = HMAC-SHA256(salt, IKM)`. -/
def hkdfSHA256Extract (salt ikm : List Byte) : FixedBytes 32 :=
  HMAC.hmacSHA256 salt ikm

/-- RFC 5869 `HKDF-Expand` for `L = 32 = HashLen` bytes instantiated with `HMAC-SHA256`:
`OKM = T(1) = HMAC-SHA256(PRK, info || 0x01)`. -/
def hkdfSHA256Expand32 (prk info : List Byte) : FixedBytes 32 :=
  HMAC.hmacSHA256 prk (info ++ [⟨0x01, by decide⟩])

/-- **Definition 1 (Derivation, `main.tex:269-276`):**
`derive(s, ℓ, c) = HKDF-SHA256(IKM = s, salt = H(c), info = ℓ, L = 32)`, where `H` is SHA-256
(`Cslib.Crypto.SHA2.sha256Bytes`), `s` is the binary seed, `ℓ` is the domain-separation label,
and `c` is the context string (default empty `[]`). -/
def deriveHKDF (seed label : List Byte) (context : List Byte := []) : FixedBytes 32 :=
  hkdfSHA256Expand32 (hkdfSHA256Extract (SHA2.sha256Bytes context) seed).toList label

/-- Extract the 12-byte AES-256-GCM initialization vector from a 32-byte derived key block
(`main.tex:285-287`). -/
def truncateIV12 (block : FixedBytes 32) : FixedBytes 12 :=
  fun i => block (Fin.castLE (by decide) i)

/-- Derive a 12-byte AES-256-GCM IV via `deriveHKDF` followed by 12-byte prefix truncation. -/
def deriveIV12 (seed label : List Byte) (context : List Byte := []) : FixedBytes 12 :=
  truncateIV12 (deriveHKDF seed label context)

/-- Determinism of `deriveHKDF`: equal inputs always produce identical 32-byte keys. -/
theorem deriveHKDF_deterministic {s₁ s₂ l₁ l₂ c₁ c₂ : List Byte}
    (hs : s₁ = s₂) (hl : l₁ = l₂) (hc : c₁ = c₂) :
    deriveHKDF s₁ l₁ c₁ = deriveHKDF s₂ l₂ c₂ := by
  subst hs hl hc
  rfl

/-! ### Domain-Separated Safecloud Key Labels and Absolute-Index AAD -/

/-- Domain-separated derivation labels in the Safecloud one-root key hierarchy
(`main.tex:280-286`, `500-510`). -/
inductive KeyLabel where
  /-- Encryption root label `enc.root`. -/
  | encRoot
  /-- Access root label `access.root`. -/
  | accessRoot
  /-- Track subtree label `track.<name>`. -/
  | track (name : List Byte)
  /-- Contiguous chunk range subtree label `subtree.<S>.<E>`. -/
  | subtree (startIdx endIdx : ℕ)
  /-- Relative chunk encryption key label `chunk.key.<j>`. -/
  | chunkKey (relIdx : ℕ)
  /-- Relative chunk IV label `chunk.iv.<j>`. -/
  | chunkIV (relIdx : ℕ)
  deriving DecidableEq, Repr

/-- Exact ASCII byte-string rendering of Safecloud derivation labels (`main.tex:281-286`). -/
def KeyLabel.toBytes : KeyLabel → List Byte
  | .encRoot => asciiBytes "enc.root"
  | .accessRoot => asciiBytes "access.root"
  | .track name => asciiBytes "track." ++ name
  | .subtree s e =>
      asciiBytes "subtree." ++ natToDecimalBytes s ++ [⟨0x2e, by decide⟩] ++ natToDecimalBytes e
  | .chunkKey j => asciiBytes "chunk.key." ++ natToDecimalBytes j
  | .chunkIV j => asciiBytes "chunk.iv." ++ natToDecimalBytes j

/-- Big-endian bit-string encoding of Safecloud derivation labels for bit-level cryptographic
games (`Cslib.Crypto.PseudorandomFunctionOn`). -/
def KeyLabel.toBits (l : KeyLabel) : List Bool :=
  bytesToBitsBE l.toBytes

private theorem split_at_unique_dot {a₁ b₁ a₂ b₂ : List Byte}
    (ha₁ : (⟨0x2e, by decide⟩ : Byte) ∉ a₁) (ha₂ : (⟨0x2e, by decide⟩ : Byte) ∉ a₂)
    (h : a₁ ++ ⟨0x2e, by decide⟩ :: b₁ = a₂ ++ ⟨0x2e, by decide⟩ :: b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  induction a₁ generalizing a₂ with
  | nil =>
    cases a₂ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, true_and] at h
      exact ⟨rfl, h⟩
    | cons x xs =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact False.elim (ha₂ (h.1 ▸ List.mem_cons_self))
  | cons x xs ih =>
    cases a₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact False.elim (ha₁ (h.1.symm ▸ List.mem_cons_self))
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at h
      have hrec := ih (fun hm => ha₁ (List.mem_cons_of_mem _ hm))
        (fun hm => ha₂ (List.mem_cons_of_mem _ hm)) h.2
      exact ⟨by rw [h.1, hrec.1], hrec.2⟩

/-- Domain separation of Safecloud derivation labels: distinct `KeyLabel` values render to
distinct byte strings. -/
theorem KeyLabel.toBytes_injective : Function.Injective KeyLabel.toBytes := by
  intro l₁ l₂ h
  cases l₁ <;> cases l₂ <;> simp only [KeyLabel.toBytes, asciiBytes, List.append_assoc] at h
  · rfl
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · rfl
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · exact congrArg KeyLabel.track (by simpa using h)
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · rename_i s₁ e₁ s₂ e₂
    have hrest :
        natToDecimalBytes s₁ ++ ⟨0x2e, by decide⟩ :: natToDecimalBytes e₁ =
          natToDecimalBytes s₂ ++ ⟨0x2e, by decide⟩ :: natToDecimalBytes e₂ := by
      simpa [List.singleton_append] using h
    obtain ⟨hs, he⟩ := split_at_unique_dot (dot_not_mem_natToDecimalBytes s₁)
      (dot_not_mem_natToDecimalBytes s₂) hrest
    rw [natToDecimalBytes_injective hs, natToDecimalBytes_injective he]
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · exact congrArg KeyLabel.chunkKey (natToDecimalBytes_injective (by simpa using h))
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · exact congrArg KeyLabel.chunkIV (natToDecimalBytes_injective (by simpa using h))

/-- Domain separation on bit strings: distinct `KeyLabel` values render to distinct bit lists. -/
theorem KeyLabel.toBits_injective : Function.Injective KeyLabel.toBits :=
  bytesToBitsBE_injective.comp KeyLabel.toBytes_injective

/-- Canonical byte-string embedding of `KeyLabel`. -/
def KeyLabel.toBytesEmb : KeyLabel ↪ List Byte :=
  ⟨KeyLabel.toBytes, KeyLabel.toBytes_injective⟩

/-- Canonical bit-string embedding of `KeyLabel`. -/
def KeyLabel.toBitsEmb : KeyLabel ↪ List Bool :=
  ⟨KeyLabel.toBits, KeyLabel.toBits_injective⟩

/-- Additional authenticated data binding chunk `i` to its absolute index
(`main.tex:362`, `397-401`): `AAD_i = "safecloud.chunk:" || i`. -/
def chunkAAD (i : ℕ) : List Byte :=
  asciiBytes "safecloud.chunk:" ++ natToDecimalBytes i

/-- Bit-string encoding of the absolute-index chunk AAD `AAD_i`. -/
def chunkAADBits (i : ℕ) : List Bool :=
  bytesToBitsBE (chunkAAD i)

/-- **Position-binding injectivity (`main.tex:397-401`)**: distinct absolute chunk indices produce
distinct associated-data strings `AAD_i`. -/
theorem chunkAAD_injective : Function.Injective chunkAAD := by
  intro i j h
  exact natToDecimalBytes_injective (List.append_cancel_left h)

/-- Bit-level injectivity of `chunkAADBits`. -/
theorem chunkAADBits_injective : Function.Injective chunkAADBits :=
  bytesToBitsBE_injective.comp chunkAAD_injective

/-! ### Top-Down Key Hierarchy (`main.tex:278-289`, `500-510`) -/

/-- Iterative top-down key derivation along a path of labels starting from `seed`. -/
def derivePath {K L : Type*} (derive : K → L → K) (seed : K) (path : List L) : K :=
  path.foldl derive seed

/-- Derivation along the empty path returns the seed unchanged. -/
@[simp]
theorem derivePath_nil {K L : Type*} (derive : K → L → K) (seed : K) :
    derivePath derive seed [] = seed := by
  rfl

/-- Single-step path derivation. -/
@[simp]
theorem derivePath_cons {K L : Type*} (derive : K → L → K) (seed : K) (l : L) (rest : List L) :
    derivePath derive seed (l :: rest) = derivePath derive (derive seed l) rest := by
  rfl

/-- Top-down composition identity: deriving along `p ++ q` equals first deriving `p` and then
continuing from the intermediate node along `q`. -/
theorem derivePath_append {K L : Type*} (derive : K → L → K) (seed : K) (p q : List L) :
    derivePath derive seed (p ++ q) = derivePath derive (derivePath derive seed p) q := by
  exact List.foldl_append

/-- Path of the file root `r`. -/
def fileRootPath : List KeyLabel := []

/-- Path of the encryption root `e = derive(r, enc.root)`. -/
def encRootPath : List KeyLabel := [.encRoot]

/-- Path of the access root `a = derive(r, access.root)`. -/
def accessRootPath : List KeyLabel := [.accessRoot]

/-- Path of the subtree key `k^{sub}_{[S,E)} = derive(e, subtree.S.E)` (single-track form,
`main.tex:283`). -/
def subtreePath (S E : ℕ) : List KeyLabel := [.encRoot, .subtree S E]

/-- Path of a chunk key `k_i` within range `[S, E)` using relative index `j = i - S`
(`main.tex:284`). -/
def chunkKeyPath (S E i : ℕ) : List KeyLabel := [.encRoot, .subtree S E, .chunkKey (i - S)]

/-- Path of a chunk IV `v_i` within range `[S, E)` using relative index `j = i - S`
(`main.tex:285`). -/
def chunkIVPath (S E i : ℕ) : List KeyLabel := [.encRoot, .subtree S E, .chunkIV (i - S)]

/-- Path of a track root under the encryption root (`main.tex:500-509`). -/
def trackPath (trackName : List Byte) : List KeyLabel := [.encRoot, .track trackName]

/-- Path of a segment subtree `[S, E)` inside track `trackName` (`main.tex:511-523`). -/
def trackSubtreePath (trackName : List Byte) (S E : ℕ) : List KeyLabel :=
  [.encRoot, .track trackName, .subtree S E]

/-- Path of chunk key `k_i` inside track `trackName` and segment `[S, E)`. -/
def trackChunkKeyPath (trackName : List Byte) (S E i : ℕ) : List KeyLabel :=
  [.encRoot, .track trackName, .subtree S E, .chunkKey (i - S)]

/-- Path of chunk IV `v_i` inside track `trackName` and segment `[S, E)`. -/
def trackChunkIVPath (trackName : List Byte) (S E i : ℕ) : List KeyLabel :=
  [.encRoot, .track trackName, .subtree S E, .chunkIV (i - S)]

/-! ### Prefix Relations in the Safecloud Derivation DAG -/

/-- Distinct range subtrees are incomparable: `subtreePath S E` is not a prefix of
`subtreePath S' E'` when `(S, E) ≠ (S', E')`. -/
theorem not_subtreePath_prefix_subtreePath {S E S' E' : ℕ} (hne : (S, E) ≠ (S', E')) :
    ¬ subtreePath S E <+: subtreePath S' E' := by
  rintro ⟨t, ht⟩
  simp only [subtreePath, List.cons_append, List.cons.injEq, KeyLabel.subtree.injEq] at ht
  exact hne (Prod.ext ht.2.1.1 ht.2.1.2)

/-- `subtreePath S E` is not a prefix of `chunkKeyPath S' E' i'` when `(S, E) ≠ (S', E')`. -/
theorem not_subtreePath_prefix_chunkKeyPath {S E S' E' i' : ℕ} (hne : (S, E) ≠ (S', E')) :
    ¬ subtreePath S E <+: chunkKeyPath S' E' i' := by
  rintro ⟨t, ht⟩
  simp only [subtreePath, chunkKeyPath, List.cons_append, List.cons.injEq,
    KeyLabel.subtree.injEq] at ht
  exact hne (Prod.ext ht.2.1.1 ht.2.1.2)

/-- `chunkKeyPath S' E' i'` is not a prefix of `subtreePath S E`. -/
theorem not_chunkKeyPath_prefix_subtreePath (S E S' E' i' : ℕ) :
    ¬ chunkKeyPath S' E' i' <+: subtreePath S E := by
  intro hpre
  have hlen := hpre.length_le
  simp [chunkKeyPath, subtreePath] at hlen

/-- `subtreePath S E` is not a prefix of `chunkIVPath S' E' i'` when `(S, E) ≠ (S', E')`. -/
theorem not_subtreePath_prefix_chunkIVPath {S E S' E' i' : ℕ} (hne : (S, E) ≠ (S', E')) :
    ¬ subtreePath S E <+: chunkIVPath S' E' i' := by
  rintro ⟨t, ht⟩
  simp only [subtreePath, chunkIVPath, List.cons_append, List.cons.injEq,
    KeyLabel.subtree.injEq] at ht
  exact hne (Prod.ext ht.2.1.1 ht.2.1.2)

/-- `chunkIVPath S' E' i'` is not a prefix of `subtreePath S E`. -/
theorem not_chunkIVPath_prefix_subtreePath (S E S' E' i' : ℕ) :
    ¬ chunkIVPath S' E' i' <+: subtreePath S E := by
  intro hpre
  have hlen := hpre.length_le
  simp [chunkIVPath, subtreePath] at hlen

/-- `subtreePath S E` is not a prefix of `trackPath trackName`. -/
theorem not_subtreePath_prefix_trackPath (S E : ℕ) (trackName : List Byte) :
    ¬ subtreePath S E <+: trackPath trackName := by
  rintro ⟨t, ht⟩
  simp [subtreePath, trackPath] at ht

/-- `subtreePath S E` is not a prefix of `encRootPath`. -/
theorem not_subtreePath_prefix_encRootPath (S E : ℕ) :
    ¬ subtreePath S E <+: encRootPath := by
  intro hpre
  have hlen := hpre.length_le
  simp [subtreePath, encRootPath] at hlen

/-- `subtreePath S E` is not a prefix of `fileRootPath`. -/
theorem not_subtreePath_prefix_fileRootPath (S E : ℕ) :
    ¬ subtreePath S E <+: fileRootPath := by
  intro hpre
  have hlen := hpre.length_le
  simp [subtreePath, fileRootPath] at hlen

/-- `subtreePath S E` is not a prefix of `accessRootPath`. -/
theorem not_subtreePath_prefix_accessRootPath (S E : ℕ) :
    ¬ subtreePath S E <+: accessRootPath := by
  rintro ⟨t, ht⟩
  simp [subtreePath, accessRootPath] at ht

/-- `trackSubtreePath τ S E` is not a prefix of `trackChunkKeyPath τ S' E' i'` when
`(S, E) ≠ (S', E')`. -/
theorem not_trackSubtreePath_prefix_trackChunkKeyPath (trackName : List Byte)
    {S E S' E' i' : ℕ} (hne : (S, E) ≠ (S', E')) :
    ¬ trackSubtreePath trackName S E <+: trackChunkKeyPath trackName S' E' i' := by
  rintro ⟨t, ht⟩
  simp only [trackSubtreePath, trackChunkKeyPath, List.cons_append, List.cons.injEq,
    KeyLabel.subtree.injEq] at ht
  exact hne (Prod.ext ht.2.2.1.1 ht.2.2.1.2)

/-- `trackSubtreePath τ S E` is not a prefix of `trackPath τ'` when `τ' ≠ τ`. -/
theorem not_trackSubtreePath_prefix_other_trackPath {trackName otherTrack : List Byte}
    (hne : otherTrack ≠ trackName) (S E : ℕ) :
    ¬ trackSubtreePath trackName S E <+: trackPath otherTrack := by
  rintro ⟨t, ht⟩
  simp only [trackSubtreePath, trackPath, List.cons_append, List.cons.injEq,
    KeyLabel.track.injEq] at ht
  exact hne ht.2.1.symm

/-- `trackSubtreePath τ S E` is not a prefix of `trackSubtreePath τ' S' E'` when `τ' ≠ τ`. -/
theorem not_trackSubtreePath_prefix_other_trackSubtreePath {trackName otherTrack : List Byte}
    (hne : otherTrack ≠ trackName) (S E S' E' : ℕ) :
    ¬ trackSubtreePath trackName S E <+: trackSubtreePath otherTrack S' E' := by
  rintro ⟨t, ht⟩
  simp only [trackSubtreePath, List.cons_append, List.cons.injEq, KeyLabel.track.injEq] at ht
  exact hne ht.2.1.symm

/-- `trackSubtreePath τ S E` is not a prefix of `trackChunkKeyPath τ' S' E' i'` when `τ' ≠ τ`. -/
theorem not_trackSubtreePath_prefix_other_trackChunkKeyPath {trackName otherTrack : List Byte}
    (hne : otherTrack ≠ trackName) (S E S' E' i' : ℕ) :
    ¬ trackSubtreePath trackName S E <+: trackChunkKeyPath otherTrack S' E' i' := by
  rintro ⟨t, ht⟩
  simp only [trackSubtreePath, trackChunkKeyPath, List.cons_append, List.cons.injEq,
    KeyLabel.track.injEq] at ht
  exact hne ht.2.1.symm

/-- `trackChunkKeyPath τ' S' E' i'` is not a prefix of `trackSubtreePath τ S E`. -/
theorem not_trackChunkKeyPath_prefix_trackSubtreePath (trackName otherTrack : List Byte)
    (S E S' E' i' : ℕ) :
    ¬ trackChunkKeyPath otherTrack S' E' i' <+: trackSubtreePath trackName S E := by
  intro hpre
  have hlen := hpre.length_le
  simp [trackChunkKeyPath, trackSubtreePath] at hlen

/-- `trackSubtreePath τ S E` is not a prefix of its ancestor `trackPath τ`. -/
theorem not_trackSubtreePath_prefix_trackPath (trackName : List Byte) (S E : ℕ) :
    ¬ trackSubtreePath trackName S E <+: trackPath trackName := by
  intro hpre
  have hlen := hpre.length_le
  simp [trackSubtreePath, trackPath] at hlen

/-- `trackSubtreePath τ S E` is not a prefix of `encRootPath`. -/
theorem not_trackSubtreePath_prefix_encRootPath (trackName : List Byte) (S E : ℕ) :
    ¬ trackSubtreePath trackName S E <+: encRootPath := by
  intro hpre
  have hlen := hpre.length_le
  simp [trackSubtreePath, encRootPath] at hlen

/-- `trackSubtreePath τ S E` is not a prefix of `fileRootPath`. -/
theorem not_trackSubtreePath_prefix_fileRootPath (trackName : List Byte) (S E : ℕ) :
    ¬ trackSubtreePath trackName S E <+: fileRootPath := by
  intro hpre
  have hlen := hpre.length_le
  simp [trackSubtreePath, fileRootPath] at hlen

/-- Distinct tracks have incomparable `trackPath`s. -/
theorem not_trackPath_prefix_trackPath {track₁ track₂ : List Byte} (hne : track₁ ≠ track₂) :
    ¬ trackPath track₁ <+: trackPath track₂ := by
  rintro ⟨t, ht⟩
  simp only [trackPath, List.cons_append, List.cons.injEq, KeyLabel.track.injEq] at ht
  exact hne ht.2.1

/-- `trackPath track₁` is not a prefix of `trackSubtreePath track₂ S E` when `track₁ ≠ track₂`. -/
theorem not_trackPath_prefix_trackSubtreePath {track₁ track₂ : List Byte} (hne : track₁ ≠ track₂)
    (S E : ℕ) : ¬ trackPath track₁ <+: trackSubtreePath track₂ S E := by
  rintro ⟨t, ht⟩
  simp only [trackPath, trackSubtreePath, List.cons_append, List.cons.injEq,
    KeyLabel.track.injEq] at ht
  exact hne ht.2.1

/-- `trackPath track₁` is not a prefix of `trackChunkKeyPath track₂ S E i` when
`track₁ ≠ track₂`. -/
theorem not_trackPath_prefix_trackChunkKeyPath {track₁ track₂ : List Byte} (hne : track₁ ≠ track₂)
    (S E i : ℕ) : ¬ trackPath track₁ <+: trackChunkKeyPath track₂ S E i := by
  rintro ⟨t, ht⟩
  simp only [trackPath, trackChunkKeyPath, List.cons_append, List.cons.injEq,
    KeyLabel.track.injEq] at ht
  exact hne ht.2.1

/-- `trackChunkKeyPath track₂ S E i` is not a prefix of `trackPath track₁`. -/
theorem not_trackChunkKeyPath_prefix_trackPath (track₁ track₂ : List Byte) (S E i : ℕ) :
    ¬ trackChunkKeyPath track₂ S E i <+: trackPath track₁ := by
  intro hpre
  have hlen := hpre.length_le
  simp [trackChunkKeyPath, trackPath] at hlen

/-- `trackPath track₁` is not a prefix of `trackChunkIVPath track₂ S E i` when
`track₁ ≠ track₂`. -/
theorem not_trackPath_prefix_trackChunkIVPath {track₁ track₂ : List Byte} (hne : track₁ ≠ track₂)
    (S E i : ℕ) : ¬ trackPath track₁ <+: trackChunkIVPath track₂ S E i := by
  rintro ⟨t, ht⟩
  simp only [trackPath, trackChunkIVPath, List.cons_append, List.cons.injEq,
    KeyLabel.track.injEq] at ht
  exact hne ht.2.1

/-- `trackChunkIVPath track₂ S E i` is not a prefix of `trackPath track₁`. -/
theorem not_trackChunkIVPath_prefix_trackPath (track₁ track₂ : List Byte) (S E i : ℕ) :
    ¬ trackChunkIVPath track₂ S E i <+: trackPath track₁ := by
  intro hpre
  have hlen := hpre.length_le
  simp [trackChunkIVPath, trackPath] at hlen

section GenericHierarchy

variable {K : Type*} (derive : K → KeyLabel → K)

/-- Encryption root `e = derive(r, enc.root)` (`main.tex:281`). -/
def ownerEncRoot (r : K) : K := derive r .encRoot

/-- Access root `a = derive(r, access.root)` (`main.tex:282`). -/
def ownerAccessRoot (r : K) : K := derive r .accessRoot

/-- Subtree key `k^{sub}_{[S,E)} = derive(e, subtree.S.E)` (`main.tex:283`). -/
def ownerSubtreeKey (r : K) (S E : ℕ) : K :=
  derive (ownerEncRoot derive r) (.subtree S E)

/-- Owner-derived chunk key `k_i` for absolute index `i` in range `[S, E)` (`main.tex:284`). -/
def ownerChunkKey (r : K) (S E i : ℕ) : K :=
  derive (ownerSubtreeKey derive r S E) (.chunkKey (i - S))

/-- Owner-derived chunk IV seed `v_i` for absolute index `i` in range `[S, E)`
(`main.tex:285`). -/
def ownerChunkIV (r : K) (S E i : ℕ) : K :=
  derive (ownerSubtreeKey derive r S E) (.chunkIV (i - S))

/-- Grantee-derived chunk key from the delegated subtree key `kSub` for absolute index `i` in
`[S, E)` (`main.tex:308-309`). -/
def granteeChunkKey (kSub : K) (S i : ℕ) : K :=
  derive kSub (.chunkKey (i - S))

/-- Grantee-derived chunk IV seed from the delegated subtree key `kSub` for absolute index `i` in
`[S, E)` (`main.tex:312-313`). -/
def granteeChunkIV (kSub : K) (S i : ℕ) : K :=
  derive kSub (.chunkIV (i - S))

/-- Semantic characterization of `granteeChunkKey` as a single `derive` step at relative index
`i - S`. -/
theorem granteeChunkKey_eq_derive (kSub : K) (S i : ℕ) :
    granteeChunkKey derive kSub S i = derive kSub (.chunkKey (i - S)) := by
  rfl

/-- Semantic characterization of `granteeChunkIV` as a single `derive` step at relative index
`i - S`. -/
theorem granteeChunkIV_eq_derive (kSub : K) (S i : ℕ) :
    granteeChunkIV derive kSub S i = derive kSub (.chunkIV (i - S)) := by
  rfl

/-- Track-root key `k^{track}_{τ} = derive(e, track.τ)` (`main.tex:500-509`). -/
def ownerTrackKey (r : K) (trackName : List Byte) : K :=
  derive (ownerEncRoot derive r) (.track trackName)

/-- Track-scoped subtree key `k^{sub}_{τ,[S,E)} = derive(k^{track}_τ, subtree.S.E)`
(`main.tex:511-523`). -/
def ownerTrackSubtreeKey (r : K) (trackName : List Byte) (S E : ℕ) : K :=
  derive (ownerTrackKey derive r trackName) (.subtree S E)

/-- Owner-derived chunk key inside track `trackName` and segment `[S, E)`. -/
def ownerTrackChunkKey (r : K) (trackName : List Byte) (S E i : ℕ) : K :=
  derive (ownerTrackSubtreeKey derive r trackName S E) (.chunkKey (i - S))

/-- Owner-derived chunk IV seed inside track `trackName` and segment `[S, E)`. -/
def ownerTrackChunkIV (r : K) (trackName : List Byte) (S E i : ℕ) : K :=
  derive (ownerTrackSubtreeKey derive r trackName S E) (.chunkIV (i - S))

/-- `ownerEncRoot` matches `derivePath` along `encRootPath`. -/
theorem ownerEncRoot_eq_derivePath (r : K) :
    ownerEncRoot derive r = derivePath derive r encRootPath := by
  rfl

/-- `ownerAccessRoot` matches `derivePath` along `accessRootPath`. -/
theorem ownerAccessRoot_eq_derivePath (r : K) :
    ownerAccessRoot derive r = derivePath derive r accessRootPath := by
  rfl

/-- `ownerSubtreeKey` matches `derivePath` along `subtreePath S E`. -/
theorem ownerSubtreeKey_eq_derivePath (r : K) (S E : ℕ) :
    ownerSubtreeKey derive r S E = derivePath derive r (subtreePath S E) := by
  rfl

/-- `ownerChunkKey` matches `derivePath` along `chunkKeyPath S E i`. -/
theorem ownerChunkKey_eq_derivePath (r : K) (S E i : ℕ) :
    ownerChunkKey derive r S E i = derivePath derive r (chunkKeyPath S E i) := by
  rfl

/-- `ownerChunkIV` matches `derivePath` along `chunkIVPath S E i`. -/
theorem ownerChunkIV_eq_derivePath (r : K) (S E i : ℕ) :
    ownerChunkIV derive r S E i = derivePath derive r (chunkIVPath S E i) := by
  rfl

/-- `ownerTrackKey` matches `derivePath` along `trackPath trackName`. -/
theorem ownerTrackKey_eq_derivePath (r : K) (trackName : List Byte) :
    ownerTrackKey derive r trackName = derivePath derive r (trackPath trackName) := by
  rfl

/-- `ownerTrackSubtreeKey` matches `derivePath` along `trackSubtreePath trackName S E`. -/
theorem ownerTrackSubtreeKey_eq_derivePath (r : K) (trackName : List Byte) (S E : ℕ) :
    ownerTrackSubtreeKey derive r trackName S E =
      derivePath derive r (trackSubtreePath trackName S E) := by
  rfl

/-- `ownerTrackChunkKey` matches `derivePath` along `trackChunkKeyPath trackName S E i`. -/
theorem ownerTrackChunkKey_eq_derivePath (r : K) (trackName : List Byte) (S E i : ℕ) :
    ownerTrackChunkKey derive r trackName S E i =
      derivePath derive r (trackChunkKeyPath trackName S E i) := by
  rfl

/-- `ownerTrackChunkIV` matches `derivePath` along `trackChunkIVPath trackName S E i`. -/
theorem ownerTrackChunkIV_eq_derivePath (r : K) (trackName : List Byte) (S E i : ℕ) :
    ownerTrackChunkIV derive r trackName S E i =
      derivePath derive r (trackChunkIVPath trackName S E i) := by
  rfl

/-! ### Theorem 1: Derivation Agreement (`thm:agree`, `main.tex:296-314`) -/

/-- **Theorem 1 (Derivation agreement, `main.tex:296-314`):**
Let an owner hold root `r` and a grantee receive the subtree key `kSub = k^{sub}_{[S,E)}` for a
granted range `[S, E)`. For every absolute chunk index `i ∈ [S, E)`, the relative index `j = i - S`
satisfies `S + j = i` and `j < E - S` (guarding `ℕ` subtraction), and the chunk key and IV derived
by the owner from `r` and by the grantee from `kSub` are identical. -/
theorem derivation_agreement (r : K) (S E i : ℕ) (hiS : S ≤ i) (hiE : i < E) :
    let kSub := ownerSubtreeKey derive r S E
    S + (i - S) = i ∧ i - S < E - S ∧
      ownerChunkKey derive r S E i = granteeChunkKey derive kSub S i ∧
      ownerChunkIV derive r S E i = granteeChunkIV derive kSub S i := by
  exact ⟨Nat.add_sub_of_le hiS, Nat.sub_lt_sub_right hiS hiE, rfl, rfl⟩

/-- Track-qualified form of **Theorem 1 (`thm:agree`)**: an owner holding `r` and a grantee
holding the track-segment subtree key `k^{sub}_{τ,[S,E)}` derive identical chunk keys and IVs for
every `i ∈ [S, E)`, with relative index `i - S < E - S` satisfying `S + (i - S) = i`. -/
theorem derivation_agreement_track (r : K) (trackName : List Byte) (S E i : ℕ)
    (hiS : S ≤ i) (hiE : i < E) :
    let kSub := ownerTrackSubtreeKey derive r trackName S E
    S + (i - S) = i ∧ i - S < E - S ∧
      ownerTrackChunkKey derive r trackName S E i = granteeChunkKey derive kSub S i ∧
      ownerTrackChunkIV derive r trackName S E i = granteeChunkIV derive kSub S i := by
  exact ⟨Nat.add_sub_of_le hiS, Nat.sub_lt_sub_right hiS hiE, rfl, rfl⟩

/-- General top-down derivation agreement along any delegated node path `p` and downward suffix `q`:
deriving `p ++ q` from the root `r` coincides with deriving `q` from the delegated key at `p`. -/
theorem derivation_agreement_path (r : K) (p q : List KeyLabel) :
    derivePath derive r (p ++ q) = derivePath derive (derivePath derive r p) q :=
  derivePath_append derive r p q

/-! ### Convergence and Owner-Scoped Deduplication (`main.tex:387-396`) -/

/-- **Owner-scoped convergent encryption (`main.tex:389-392`)**: because key and IV derivation are
deterministic, encrypting identical plaintext chunks under the same root `r`, range `[S, E)`, and
chunk index `i` with a deterministic AEAD encryption function `enc` and deterministic CID map
`cidFn` produces identical chunk keys, IVs, ciphertexts, and content identifiers. -/
theorem owner_convergent_encryption {M C CID : Type*}
    (enc : K → K → List Byte → M → C) (cidFn : C → CID)
    (r : K) (S E i : ℕ) {m₁ m₂ : M} (hm : m₁ = m₂) :
    let k := ownerChunkKey derive r S E i
    let v := ownerChunkIV derive r S E i
    enc k v (chunkAAD i) m₁ = enc k v (chunkAAD i) m₂ ∧
      cidFn (enc k v (chunkAAD i) m₁) = cidFn (enc k v (chunkAAD i) m₂) := by
  subst hm
  exact ⟨rfl, rfl⟩

end GenericHierarchy

/-! ### Concrete RFC 5869 HKDF-SHA256 Instantiation -/

/-- Concrete Safecloud derivation step on 32-byte keys via `deriveHKDF` with empty context. -/
def deriveHKDFStep (seed : FixedBytes 32) (label : KeyLabel) : FixedBytes 32 :=
  deriveHKDF seed.toList label.toBytes []

/-- **Theorem 1 instantiated with concrete RFC 5869 HKDF-SHA256 (`def:derive`, `thm:agree`)**:
for any 32-byte owner root `r`, granted range `[S, E)`, and chunk index `i ∈ [S, E)`, the relative
index `i - S` satisfies `S + (i - S) = i` and `i - S < E - S`, and the 32-byte AES-256 chunk key
and truncated 12-byte GCM IV derived by the owner from `r` coincide with those derived by a grantee
holding only the 32-byte subtree key `kSub`. -/
theorem derivation_agreement_hkdf (r : FixedBytes 32) (S E i : ℕ) (hiS : S ≤ i) (hiE : i < E) :
    let kSub := ownerSubtreeKey deriveHKDFStep r S E
    S + (i - S) = i ∧ i - S < E - S ∧
      ownerChunkKey deriveHKDFStep r S E i = granteeChunkKey deriveHKDFStep kSub S i ∧
      truncateIV12 (ownerChunkIV deriveHKDFStep r S E i) =
        truncateIV12 (granteeChunkIV deriveHKDFStep kSub S i) := by
  obtain ⟨hadd, hrel, hk, hv⟩ := derivation_agreement deriveHKDFStep r S E i hiS hiE
  exact ⟨hadd, hrel, hk, congrArg truncateIV12 hv⟩

/-- Non-degenerate executable witness for Definition 1 (`deriveHKDF`) and Theorem 1
(`derivation_agreement_hkdf`) on a non-zero 32-byte root, range `[10, 25)`, and chunk index
`i = 17` (relative index `j = 7`), together with distinctness of `chunkAAD 17` and `chunkAAD 18`. -/
theorem derivation_agreement_hkdf_witness :
    let r : FixedBytes 32 := fun idx => ⟨(idx.val + 1) % 256, by omega⟩
    let kSub := ownerSubtreeKey deriveHKDFStep r 10 25
    ownerChunkKey deriveHKDFStep r 10 25 17 = granteeChunkKey deriveHKDFStep kSub 10 17 ∧
      truncateIV12 (ownerChunkIV deriveHKDFStep r 10 25 17) =
        truncateIV12 (granteeChunkIV deriveHKDFStep kSub 10 17) ∧
      chunkAAD 17 ≠ chunkAAD 18 := by
  refine ⟨rfl, rfl, fun h => ?_⟩
  exact absurd (chunkAAD_injective h) (by decide)

end Papers.arxiv_2606_09870
