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

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.UInt
public import Papers.arxiv_2603_23364.Params

/-!
# Base-m-Len Fixed-Width Prefixes

This module defines little-endian fixed-width base-`m` digit encoding, decoding, and
stream-prefix consumption, together with the `w`-bit fixed-width header encoder/decoder, header
correctness theorems, and equivalences with Mathlib's `Nat.ofDigits`, `Nat.digits`, `BitVec`,
`UInt64`, and `UInt8`.

## Main declarations

* `encodeFixedDigits`, `encodeFixedDigits_def`, `encodeFixedDigits_zero`,
  `encodeFixedDigits_succ`, `length_encodeFixedDigits`, `encodeFixedDigits_zero_val`:
  little-endian fixed-width base-`m` digit encoding and its length and zero-value properties.
* `decodeFixedDigits`, `decodeFixedDigits_def`, `decodeFixedDigits_nil`,
  `decodeFixedDigits_cons`, `decodeFixedDigits_append`, `decodeFixedDigits_lt_pow`,
  `decodeFixedDigits_encodeFixedDigits`, `decodeFixedDigits_encodeFixedDigits_of_lt`,
  `encodeFixedDigits_decodeFixedDigits`: little-endian fixed-width base-`m` digit decoding,
  concatenation identity, upper bound `decodeFixedDigits m ds < m ^ ds.length`, and roundtrip
  identities.
* `takeFixedDigits`, `takeFixedDigits_def`, `takeFixedDigits_zero`,
  `takeFixedDigits_succ_nil`, `takeFixedDigits_succ_cons`,
  `takeFixedDigits_encodeFixedDigits_append`, `takeFixedDigits_eq_some_iff`,
  `takeFixedDigits_append_right`: stream prefix consumer for fixed-width base-`m` digits,
  exact prefix inversion with arbitrary trailing suffix, and suffix-preservation under append.
* `WordNat`, `UInt64Nat`, `encodePrefix`, `encodePrefix_def`, `length_encodePrefix`,
  `encodePrefix_zero`, `decodePrefix`, `decodePrefix_def`, `takePrefix`, `takePrefix_def`,
  `decodePrefix_encodePrefix`, `takePrefix_encodePrefix_append`, `takePrefix_append_right`,
  `takePrefix_eq_some_iff`, `decodePrefix_eq_some_iff`, `header_correctness`: `w`-bit
  fixed-width header encoder, decoder, stream prefix consumer, prefix inversion, and header
  correctness.
* `decodeFixedDigits_eq_ofDigits`, `map_val_encodeFixedDigits_of_lt`, `bitVecEquivWordNat`,
  `bitVecEquivWordNat_apply`, `bitVecEquivWordNat_symm_apply`, `uint64EquivUInt64Nat`,
  `uint64EquivUInt64Nat_apply`, `uint64EquivUInt64Nat_symm_apply`, `uint8EquivFin256`,
  `uint8EquivFin256_apply`, `uint8EquivFin256_symm_apply`: canonical Mathlib carrier connections
  relating `decodeFixedDigits` and `encodeFixedDigits` to `Nat.ofDigits` and `Nat.digits`, and
  identifying `BitVec w` with `WordNat w`, `UInt64` with `UInt64Nat`, and `UInt8` with `Fin 256`.

## Source correspondence

* `article.tex` (`arXiv:2603.23364v2`):
  * `\label{def:prefix-width}` — `WordNat`, `UInt64Nat`, `encodePrefix`, `encodePrefix_def`,
    `length_encodePrefix`, `encodePrefix_zero`, `decodePrefix`, `takePrefix`,
    `bitVecEquivWordNat`, `uint64EquivUInt64Nat`, `uint8EquivFin256`.
  * `\label{thm:k-minimal}` — `decodePrefix_encodePrefix`, `takePrefix_encodePrefix_append`,
    `header_correctness` (combining `pow_prefixWidth_ge`, `pow_lt_of_lt_prefixWidth`, and
    `decodePrefix_encodePrefix`), `decodeFixedDigits_eq_ofDigits`,
    `map_val_encodeFixedDigits_of_lt`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_23364

/-! ### General Fixed-Width Base-`m` Digit Encoding and Decoding -/

/-- Little-endian fixed-width base-`m` digit encoder: represents `x` as `k` residues modulo `m`,
least-significant digit first. -/
def encodeFixedDigits (m : ℕ) (hm : 0 < m) : ℕ → ℕ → List (Fin m)
  | 0, _ => []
  | k + 1, x => ⟨x % m, Nat.mod_lt x hm⟩ :: encodeFixedDigits m hm k (x / m)

/-- Definitional expansion of `encodeFixedDigits`. -/
theorem encodeFixedDigits_def (m : ℕ) (hm : 0 < m) (k x : ℕ) :
    encodeFixedDigits m hm k x =
      match k with
      | 0 => []
      | k' + 1 => ⟨x % m, Nat.mod_lt x hm⟩ :: encodeFixedDigits m hm k' (x / m) := by
  cases k <;> rfl

/-- Encoding at width `0` produces the empty digit list. -/
@[simp]
theorem encodeFixedDigits_zero (m : ℕ) (hm : 0 < m) (x : ℕ) :
    encodeFixedDigits m hm 0 x = [] :=
  rfl

/-- Encoding at width `k + 1` emits `x % m` followed by the `k`-digit encoding of `x / m`. -/
@[simp]
theorem encodeFixedDigits_succ (m : ℕ) (hm : 0 < m) (k x : ℕ) :
    encodeFixedDigits m hm (k + 1) x =
      ⟨x % m, Nat.mod_lt x hm⟩ :: encodeFixedDigits m hm k (x / m) :=
  rfl

/-- Fixed-width base-`m` encoding at width `k` always produces a list of length `k`. -/
@[simp]
theorem length_encodeFixedDigits (m : ℕ) (hm : 0 < m) (k x : ℕ) :
    (encodeFixedDigits m hm k x).length = k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [ih]

/-- Encoding `0` at width `k` produces `k` copies of the zero residue. -/
theorem encodeFixedDigits_zero_val (m : ℕ) (hm : 0 < m) (k : ℕ) :
    encodeFixedDigits m hm k 0 = List.replicate k ⟨0, hm⟩ := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Nat.zero_mod, Nat.zero_div, List.replicate_succ, ih]

/-- Little-endian base-`m` digit decoder: evaluates a list of residues modulo `m` into a natural
number, least-significant digit first. -/
def decodeFixedDigits (m : ℕ) : List (Fin m) → ℕ
  | [] => 0
  | d :: ds => d.val + m * decodeFixedDigits m ds

/-- Definitional expansion of `decodeFixedDigits`. -/
theorem decodeFixedDigits_def (m : ℕ) (ds : List (Fin m)) :
    decodeFixedDigits m ds =
      match ds with
      | [] => 0
      | d :: ds' => d.val + m * decodeFixedDigits m ds' := by
  cases ds <;> rfl

/-- Decoding the empty digit list yields `0`. -/
@[simp]
theorem decodeFixedDigits_nil (m : ℕ) : decodeFixedDigits m [] = 0 :=
  rfl

/-- Decoding `d :: ds` yields `d.val + m * decodeFixedDigits m ds`. -/
@[simp]
theorem decodeFixedDigits_cons (m : ℕ) (d : Fin m) (ds : List (Fin m)) :
    decodeFixedDigits m (d :: ds) = d.val + m * decodeFixedDigits m ds :=
  rfl

/-- Decoding a concatenation of digit lists splits into the low-order digits plus `m ^ ds₁.length`
times the high-order digits. -/
theorem decodeFixedDigits_append (m : ℕ) (ds₁ ds₂ : List (Fin m)) :
    decodeFixedDigits m (ds₁ ++ ds₂) =
      decodeFixedDigits m ds₁ + m ^ ds₁.length * decodeFixedDigits m ds₂ := by
  induction ds₁ with
  | nil => simp
  | cons d ds₁ ih =>
    calc
      decodeFixedDigits m ((d :: ds₁) ++ ds₂)
          = d.val + m * (decodeFixedDigits m ds₁ + m ^ ds₁.length * decodeFixedDigits m ds₂) := by
              simp [ih]
      _ = (d.val + m * decodeFixedDigits m ds₁) +
            (m * m ^ ds₁.length) * decodeFixedDigits m ds₂ := by
          rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
      _ = decodeFixedDigits m (d :: ds₁) + m ^ (d :: ds₁).length * decodeFixedDigits m ds₂ := by
          rw [decodeFixedDigits_cons, List.length_cons, pow_succ']

/-- Every list `ds` of base-`m` digits decodes to a natural number strictly less than
`m ^ ds.length`. -/
theorem decodeFixedDigits_lt_pow (m : ℕ) (hm : 0 < m) (ds : List (Fin m)) :
    decodeFixedDigits m ds < m ^ ds.length := by
  induction ds with
  | nil => exact Nat.pow_pos hm
  | cons d ds ih =>
    calc
      decodeFixedDigits m (d :: ds)
          = d.val + m * decodeFixedDigits m ds := rfl
      _ < m + m * decodeFixedDigits m ds :=
          Nat.add_lt_add_right d.isLt (m * decodeFixedDigits m ds)
      _ = m * (decodeFixedDigits m ds + 1) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      _ ≤ m * m ^ ds.length := Nat.mul_le_mul_left m ih
      _ = m ^ (d :: ds).length := by
          rw [List.length_cons, pow_succ']

/-- Decoding the `k`-digit base-`m` encoding of `x` recovers `x % m ^ k`. -/
theorem decodeFixedDigits_encodeFixedDigits (m : ℕ) (hm : 0 < m) (k x : ℕ) :
    decodeFixedDigits m (encodeFixedDigits m hm k x) = x % m ^ k := by
  induction k generalizing x with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [encodeFixedDigits_succ, decodeFixedDigits_cons, ih (x / m), pow_succ']
    exact Nat.mod_mul.symm

/-- Decoding the `k`-digit base-`m` encoding of any `x < m ^ k` recovers `x` exactly. -/
theorem decodeFixedDigits_encodeFixedDigits_of_lt {m : ℕ} (hm : 0 < m) {k x : ℕ}
    (hx : x < m ^ k) : decodeFixedDigits m (encodeFixedDigits m hm k x) = x := by
  rw [decodeFixedDigits_encodeFixedDigits m hm k x, Nat.mod_eq_of_lt hx]

/-- Re-encoding `decodeFixedDigits m ds` at width `ds.length` recovers the original digit list
`ds`. -/
theorem encodeFixedDigits_decodeFixedDigits {m : ℕ} (hm : 0 < m) (ds : List (Fin m)) :
    encodeFixedDigits m hm ds.length (decodeFixedDigits m ds) = ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have hmod : (d.val + m * decodeFixedDigits m ds) % m = d.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt d.isLt]
    have hdiv : (d.val + m * decodeFixedDigits m ds) / m = decodeFixedDigits m ds := by
      rw [Nat.add_mul_div_left d.val (decodeFixedDigits m ds) hm, Nat.div_eq_of_lt d.isLt,
        Nat.zero_add]
    rw [List.length_cons, encodeFixedDigits_succ, decodeFixedDigits_cons]
    congr 1
    · exact Fin.ext hmod
    · rw [hdiv, ih]

/-! ### Stream Prefix Consumer -/

/-- Consumes `k` little-endian base-`m` digits from the front of `ds`, returning `some (v, rest)`
with the decoded value `v` and unconsumed suffix `rest`, or `none` if fewer than `k` digits are
available. -/
def takeFixedDigits (m : ℕ) : ℕ → List (Fin m) → Option (ℕ × List (Fin m))
  | 0, ds => some (0, ds)
  | _ + 1, [] => none
  | k + 1, d :: ds =>
      (takeFixedDigits m k ds).map fun (v, rest) ↦ (d.val + m * v, rest)

/-- Definitional expansion of `takeFixedDigits`. -/
theorem takeFixedDigits_def (m k : ℕ) (ds : List (Fin m)) :
    takeFixedDigits m k ds =
      match k, ds with
      | 0, ds => some (0, ds)
      | _ + 1, [] => none
      | k' + 1, d :: ds' =>
          (takeFixedDigits m k' ds').map fun (v, rest) ↦ (d.val + m * v, rest) := by
  cases k <;> cases ds <;> rfl

/-- Consuming `0` digits succeeds immediately with value `0` and the full stream. -/
@[simp]
theorem takeFixedDigits_zero (m : ℕ) (ds : List (Fin m)) :
    takeFixedDigits m 0 ds = some (0, ds) :=
  rfl

/-- Consuming `k + 1` digits from an empty stream returns `none`. -/
@[simp]
theorem takeFixedDigits_succ_nil (m k : ℕ) :
    takeFixedDigits m (k + 1) [] = none :=
  rfl

/-- Consuming `k + 1` digits from `d :: ds` consumes `k` digits from `ds` and combines `d` as the
least-significant digit. -/
@[simp]
theorem takeFixedDigits_succ_cons (m k : ℕ) (d : Fin m) (ds : List (Fin m)) :
    takeFixedDigits m (k + 1) (d :: ds) =
      (takeFixedDigits m k ds).map fun (v, rest) ↦ (d.val + m * v, rest) :=
  rfl

/-- Consuming `k` digits from `encodeFixedDigits m hm k x ++ rest` recovers `x` and leaves `rest`
untouched whenever `x < m ^ k`. -/
theorem takeFixedDigits_encodeFixedDigits_append {m : ℕ} (hm : 0 < m) {k x : ℕ}
    (hx : x < m ^ k) (rest : List (Fin m)) :
    takeFixedDigits m k (encodeFixedDigits m hm k x ++ rest) = some (x, rest) := by
  induction k generalizing x with
  | zero =>
    have hx0 : x = 0 := by simpa using hx
    subst hx0
    rfl
  | succ k ih =>
    have hx_div : x / m < m ^ k :=
      (Nat.div_lt_iff_lt_mul hm).mpr (by simpa [pow_succ] using hx)
    rw [encodeFixedDigits_succ, List.cons_append, takeFixedDigits_succ_cons, ih hx_div]
    simp [Nat.mod_add_div]

/-- Exact characterization of successful stream prefix consumption: `takeFixedDigits m k ds`
returns `some (v, rest)` if and only if `ds` decomposes as `encodeFixedDigits m hm k v ++ rest`
with `v < m ^ k`. -/
theorem takeFixedDigits_eq_some_iff {m : ℕ} (hm : 0 < m) {k : ℕ}
    {ds rest : List (Fin m)} {v : ℕ} :
    takeFixedDigits m k ds = some (v, rest) ↔
      ds = encodeFixedDigits m hm k v ++ rest ∧ v < m ^ k := by
  constructor
  · intro h
    induction k generalizing ds v with
    | zero =>
      rw [takeFixedDigits_zero] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨rfl, Nat.pow_pos hm⟩
    | succ k ih =>
      cases ds with
      | nil =>
        rw [takeFixedDigits_succ_nil] at h
        cases h
      | cons d ds' =>
        rw [takeFixedDigits_succ_cons, Option.map_eq_some_iff] at h
        rcases h with ⟨⟨v', rest'⟩, htake, hp⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
        obtain ⟨rfl, hv'⟩ := ih htake
        have hmod : (d.val + m * v') % m = d.val := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt d.isLt]
        have hdiv : (d.val + m * v') / m = v' := by
          rw [Nat.add_mul_div_left d.val v' hm, Nat.div_eq_of_lt d.isLt, Nat.zero_add]
        refine ⟨?_, ?_⟩
        · rw [encodeFixedDigits_succ, List.cons_append]
          congr 1
          · exact (Fin.ext hmod).symm
          · rw [hdiv]
        · calc
            d.val + m * v' < m + m * v' := Nat.add_lt_add_right d.isLt (m * v')
            _ = m * (v' + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
            _ ≤ m * m ^ k := Nat.mul_le_mul_left m hv'
            _ = m ^ (k + 1) := (pow_succ' m k).symm
  · rintro ⟨rfl, hv⟩
    exact takeFixedDigits_encodeFixedDigits_append hm hv rest

/-- Appending an arbitrary suffix to the input stream preserves a successful `takeFixedDigits`
result and appends the same suffix to the unconsumed remainder. -/
theorem takeFixedDigits_append_right {m k : ℕ} {ds rest : List (Fin m)} {v : ℕ}
    (h : takeFixedDigits m k ds = some (v, rest)) (suffix : List (Fin m)) :
    takeFixedDigits m k (ds ++ suffix) = some (v, rest ++ suffix) := by
  induction k generalizing ds v with
  | zero =>
    rw [takeFixedDigits_zero] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rfl
  | succ k ih =>
    cases ds with
    | nil =>
      rw [takeFixedDigits_succ_nil] at h
      cases h
    | cons d ds' =>
      rw [takeFixedDigits_succ_cons, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨v', rest'⟩, htake, hp⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      rw [List.cons_append, takeFixedDigits_succ_cons, ih htake]
      rfl

/-! ### Fixed-Width Header Encoder and Decoder -/

/-- Natural numbers strictly less than `2 ^ w`, representing `w`-bit unsigned lengths and
payload states. -/
abbrev WordNat (w : ℕ) : Type :=
  { x : ℕ // x < 2 ^ w }

/-- Natural numbers strictly less than `2 ^ 64`, representing 64-bit unsigned lengths and
payload states. -/
abbrev UInt64Nat : Type :=
  WordNat 64

/-- Fixed-width base-`m` header encoder: encodes a `w`-bit natural number `x < 2 ^ w` into
`prefixWidth w m` little-endian base-`m` digits. -/
def encodePrefix (w m : ℕ) (hm : IsSupportedModulus w m) (x : WordNat w) : List (Fin m) :=
  encodeFixedDigits m hm.pos (prefixWidth w m) x.val

/-- Definitional expansion of `encodePrefix`. -/
theorem encodePrefix_def (w m : ℕ) (hm : IsSupportedModulus w m) (x : WordNat w) :
    encodePrefix w m hm x = encodeFixedDigits m hm.pos (prefixWidth w m) x.val :=
  rfl

/-- Every encoded `w`-bit prefix has exact length `prefixWidth w m`. -/
@[simp]
theorem length_encodePrefix (w m : ℕ) (hm : IsSupportedModulus w m) (x : WordNat w) :
    (encodePrefix w m hm x).length = prefixWidth w m :=
  length_encodeFixedDigits m hm.pos (prefixWidth w m) x.val

/-- Encoding `0` as a `w`-bit prefix yields `prefixWidth w m` copies of the zero residue. -/
theorem encodePrefix_zero (w m : ℕ) (hm : IsSupportedModulus w m) :
    encodePrefix w m hm ⟨0, Nat.two_pow_pos w⟩ = List.replicate (prefixWidth w m) ⟨0, hm.pos⟩ :=
  encodeFixedDigits_zero_val m hm.pos (prefixWidth w m)

/-- Fixed-width base-`m` header decoder: checks that `ds` has length `prefixWidth w m` and
decodes to a value strictly below `2 ^ w`, returning `none` otherwise. -/
def decodePrefix (w m : ℕ) (_hm : IsSupportedModulus w m) (ds : List (Fin m)) :
    Option (WordNat w) :=
  if _hlen : ds.length = prefixWidth w m then
    if hv : decodeFixedDigits m ds < 2 ^ w then
      some ⟨decodeFixedDigits m ds, hv⟩
    else
      none
  else
    none

/-- Definitional expansion of `decodePrefix`. -/
theorem decodePrefix_def (w m : ℕ) (hm : IsSupportedModulus w m) (ds : List (Fin m)) :
    decodePrefix w m hm ds =
      if _hlen : ds.length = prefixWidth w m then
        if hv : decodeFixedDigits m ds < 2 ^ w then
          some ⟨decodeFixedDigits m ds, hv⟩
        else
          none
      else
        none :=
  rfl

/-- Stream prefix consumer for `w`-bit headers: reads `prefixWidth w m` digits from the front of
`ds` and returns `some (x, rest)` if enough digits are available and the decoded value is strictly
below `2 ^ w`, or `none` otherwise. -/
def takePrefix (w m : ℕ) (_hm : IsSupportedModulus w m) (ds : List (Fin m)) :
    Option (WordNat w × List (Fin m)) :=
  match takeFixedDigits m (prefixWidth w m) ds with
  | none => none
  | some (v, rest) =>
      if hv : v < 2 ^ w then some (⟨v, hv⟩, rest) else none

/-- Definitional expansion of `takePrefix`. -/
theorem takePrefix_def (w m : ℕ) (hm : IsSupportedModulus w m) (ds : List (Fin m)) :
    takePrefix w m hm ds =
      match takeFixedDigits m (prefixWidth w m) ds with
      | none => none
      | some (v, rest) =>
          if hv : v < 2 ^ w then some (⟨v, hv⟩, rest) else none :=
  rfl

/-- Fixed-width prefix inversion: for every supported modulus `m` at word width `w` and every
`w`-bit natural number `x < 2 ^ w`, decoding `encodePrefix w m hm x` returns `some x`. -/
theorem decodePrefix_encodePrefix (w m : ℕ) (hm : IsSupportedModulus w m) (x : WordNat w) :
    decodePrefix w m hm (encodePrefix w m hm x) = some x := by
  have hlen : (encodePrefix w m hm x).length = prefixWidth w m :=
    length_encodePrefix w m hm x
  have hx_pow : x.val < m ^ prefixWidth w m :=
    lt_of_lt_of_le x.property (pow_prefixWidth_ge w m hm)
  have hdec : decodeFixedDigits m (encodePrefix w m hm x) = x.val :=
    decodeFixedDigits_encodeFixedDigits_of_lt hm.pos hx_pow
  have hlt : decodeFixedDigits m (encodePrefix w m hm x) < 2 ^ w :=
    hdec ▸ x.property
  rw [decodePrefix_def]
  split_ifs
  exact congrArg some (Subtype.ext hdec)

/-- Stream prefix inversion with trailing suffix: consuming a `w`-bit header from
`encodePrefix w m hm x ++ rest` returns `some (x, rest)`. -/
theorem takePrefix_encodePrefix_append (w m : ℕ) (hm : IsSupportedModulus w m) (x : WordNat w)
    (rest : List (Fin m)) :
    takePrefix w m hm (encodePrefix w m hm x ++ rest) = some (x, rest) := by
  have hx_pow : x.val < m ^ prefixWidth w m :=
    lt_of_lt_of_le x.property (pow_prefixWidth_ge w m hm)
  have htake :
      takeFixedDigits m (prefixWidth w m) (encodePrefix w m hm x ++ rest) = some (x.val, rest) :=
    takeFixedDigits_encodeFixedDigits_append hm.pos hx_pow rest
  rw [takePrefix_def, htake]
  dsimp only
  split_ifs with hv
  · rfl
  · exact False.elim (hv x.property)

/-- Exact characterization of successful `w`-bit prefix consumption: `takePrefix w m hm ds`
returns `some (x, rest)` if and only if `ds = encodePrefix w m hm x ++ rest`. -/
theorem takePrefix_eq_some_iff {w m : ℕ} {hm : IsSupportedModulus w m} {ds rest : List (Fin m)}
    {x : WordNat w} :
    takePrefix w m hm ds = some (x, rest) ↔ ds = encodePrefix w m hm x ++ rest := by
  constructor
  · intro h
    rw [takePrefix_def] at h
    cases htake : takeFixedDigits m (prefixWidth w m) ds with
    | none =>
      rw [htake] at h
      cases h
    | some p =>
      rcases p with ⟨v, rest'⟩
      rw [htake] at h
      dsimp only at h
      split_ifs at h with hv
      · cases h
        exact ((takeFixedDigits_eq_some_iff hm.pos).mp htake).1
  · rintro rfl
    exact takePrefix_encodePrefix_append w m hm x rest

/-- Appending an arbitrary suffix to the input stream preserves a successful `takePrefix` result
and appends the same suffix to the remaining stream. -/
theorem takePrefix_append_right {w m : ℕ} {hm : IsSupportedModulus w m} {ds rest : List (Fin m)}
    {x : WordNat w} (h : takePrefix w m hm ds = some (x, rest)) (suffix : List (Fin m)) :
    takePrefix w m hm (ds ++ suffix) = some (x, rest ++ suffix) := by
  rw [takePrefix_eq_some_iff] at h ⊢
  rw [h, List.append_assoc]

/-- Exact characterization of successful `w`-bit prefix decoding: `decodePrefix w m hm ds`
returns `some x` if and only if `ds = encodePrefix w m hm x`. -/
theorem decodePrefix_eq_some_iff {w m : ℕ} {hm : IsSupportedModulus w m} {ds : List (Fin m)}
    {x : WordNat w} :
    decodePrefix w m hm ds = some x ↔ ds = encodePrefix w m hm x := by
  constructor
  · intro h
    rw [decodePrefix_def] at h
    split_ifs at h with hlen hv
    · cases h
      have hrec := encodeFixedDigits_decodeFixedDigits hm.pos ds
      rw [hlen] at hrec
      exact hrec.symm
  · rintro rfl
    exact decodePrefix_encodePrefix w m hm x

/-- Header correctness for the base-`m`-len codec: for every supported modulus `m` at word width
`w`, `prefixWidth w m` satisfies `2 ^ w ≤ m ^ prefixWidth w m`, every strictly smaller exponent
`j < prefixWidth w m` satisfies `m ^ j < 2 ^ w`, and `decodePrefix` is a left inverse to
`encodePrefix` on all `w`-bit natural numbers. -/
theorem header_correctness (w m : ℕ) (hm : IsSupportedModulus w m) :
    2 ^ w ≤ m ^ prefixWidth w m ∧
      (∀ j < prefixWidth w m, m ^ j < 2 ^ w) ∧
      (∀ x : WordNat w, decodePrefix w m hm (encodePrefix w m hm x) = some x) :=
  ⟨pow_prefixWidth_ge w m hm, fun _ hj ↦ pow_lt_of_lt_prefixWidth w m hm hj,
    decodePrefix_encodePrefix w m hm⟩

/-! ### Mathlib Canonical Carrier Connections -/

/-- `decodeFixedDigits` agrees with Mathlib's little-endian `Nat.ofDigits` on the underlying
natural-number digits `ds.map Fin.val`. -/
theorem decodeFixedDigits_eq_ofDigits (m : ℕ) (ds : List (Fin m)) :
    decodeFixedDigits m ds = Nat.ofDigits m (ds.map Fin.val) := by
  induction ds with
  | nil => simp
  | cons d ds ih => simp [Nat.ofDigits_cons, ih]

/-- For `1 < m` and `x < m ^ k`, mapping `Fin.val` over `encodeFixedDigits` yields Mathlib's
`Nat.digits m x` padded on the right with trailing zeros to width `k`. -/
theorem map_val_encodeFixedDigits_of_lt {m : ℕ} (hm : 1 < m) {k x : ℕ} (hx : x < m ^ k) :
    (encodeFixedDigits m (zero_lt_one.trans hm) k x).map Fin.val =
      Nat.digits m x ++ List.replicate (k - (Nat.digits m x).length) 0 := by
  have hm0 : 0 < m := zero_lt_one.trans hm
  induction k generalizing x with
  | zero =>
    have hx0 : x = 0 := by simpa using hx
    subst hx0
    simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos x with rfl | hx_pos
    · simp [encodeFixedDigits_zero_val, List.replicate_succ]
    · have hx_div : x / m < m ^ k :=
        (Nat.div_lt_iff_lt_mul hm0).mpr (by simpa [pow_succ] using hx)
      rw [encodeFixedDigits_succ, List.map_cons, ih hx_div,
        Nat.digits_def' hm hx_pos, List.length_cons, Nat.succ_sub_succ, List.cons_append]

/-- Canonical equivalence between Lean's `BitVec w` and the bounded-natural subtype
`WordNat w`. -/
def bitVecEquivWordNat (w : ℕ) : BitVec w ≃ WordNat w where
  toFun x := ⟨x.toNat, x.isLt⟩
  invFun x := BitVec.ofNat w x.val
  left_inv x := BitVec.eq_of_toNat_eq (by
    dsimp only
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])
  right_inv x := Subtype.ext (by
    dsimp only
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.property])

/-- Evaluating `bitVecEquivWordNat w` on `x : BitVec w` yields `⟨x.toNat, x.isLt⟩`. -/
@[simp]
theorem bitVecEquivWordNat_apply (w : ℕ) (x : BitVec w) :
    bitVecEquivWordNat w x = ⟨x.toNat, x.isLt⟩ :=
  rfl

/-- Evaluating `(bitVecEquivWordNat w).symm` on `x : WordNat w` yields
`BitVec.ofNat w x.val`. -/
@[simp]
theorem bitVecEquivWordNat_symm_apply (w : ℕ) (x : WordNat w) :
    (bitVecEquivWordNat w).symm x = BitVec.ofNat w x.val :=
  rfl

/-- Canonical equivalence between Lean's `UInt64` and the bounded-natural subtype `UInt64Nat`. -/
def uint64EquivUInt64Nat : UInt64 ≃ UInt64Nat where
  toFun x := ⟨x.toNat, x.toNat_lt⟩
  invFun x := UInt64.ofNat x.val
  left_inv _ := UInt64.ofNat_toNat
  right_inv x := Subtype.ext (by
    dsimp only
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt x.property])

/-- Evaluating `uint64EquivUInt64Nat` on `x : UInt64` yields `⟨x.toNat, x.toNat_lt⟩`. -/
@[simp]
theorem uint64EquivUInt64Nat_apply (x : UInt64) :
    uint64EquivUInt64Nat x = ⟨x.toNat, x.toNat_lt⟩ :=
  rfl

/-- Evaluating `uint64EquivUInt64Nat.symm` on `x : UInt64Nat` yields `UInt64.ofNat x.val`. -/
@[simp]
theorem uint64EquivUInt64Nat_symm_apply (x : UInt64Nat) :
    uint64EquivUInt64Nat.symm x = UInt64.ofNat x.val :=
  rfl

/-- Canonical equivalence between Lean's `UInt8` and `Fin 256`. -/
def uint8EquivFin256 : UInt8 ≃ Fin 256 where
  toFun x := ⟨x.toNat, x.toNat_lt⟩
  invFun x := UInt8.ofFin x
  left_inv x := UInt8.ofFin_toFin x
  right_inv x := UInt8.toFin_ofFin x

/-- Evaluating `uint8EquivFin256` on `x : UInt8` yields `⟨x.toNat, x.toNat_lt⟩`. -/
@[simp]
theorem uint8EquivFin256_apply (x : UInt8) :
    uint8EquivFin256 x = ⟨x.toNat, x.toNat_lt⟩ :=
  rfl

/-- Evaluating `uint8EquivFin256.symm` on `x : Fin 256` yields `UInt8.ofFin x`. -/
@[simp]
theorem uint8EquivFin256_symm_apply (x : Fin 256) :
    uint8EquivFin256.symm x = UInt8.ofFin x :=
  rfl

end Papers.arxiv_2603_23364
