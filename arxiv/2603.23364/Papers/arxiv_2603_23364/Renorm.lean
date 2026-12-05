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

public import Papers.arxiv_2603_23364.Params

import Mathlib.Data.List.Infix

/-!
# Base-m-Len Renormalization

This module defines the codec error type, base-`m` digit Horner accumulation, encoder-side
renormalization (both FIFO output and imperative trace form) at word width `w : ℕ`, and
decoder-side renormalization for the base-`m`-len byte-to-residue codec, together with state
invariants, per-step digit count bounds, and the suffix-preserving renormalization roundtrip
theorem.

## Main declarations

* `CodecError`: error cases reported by base-`m`-len decoders and boundary validators.
* `applyDigits`, `applyDigits_nil`, `applyDigits_cons`, `applyDigits_append`: Horner-style
  base-`m` digit accumulation `x ↦ x * m + d` over `List (Fin m)`.
* `encodeRenorm`, `encodeRenormTrace`, `encodeRenormTrace_eq`: recursive FIFO encoder
  renormalization and its equivalence with the imperative emission loop.
* `encodeRenorm_of_le`, `encodeRenorm_of_gt`, `encodeRenorm_le_threshold`,
  `encodeRenorm_lt_mul_div_256`, `div_256_le_encodeRenorm`, `encodeRenorm_le_self`,
  `applyDigits_encodeRenorm`, `applyDigits_prefix_lt_of_lt`, `length_encodeRenorm_le`:
  state-window invariants, Horner inversion, strict prefix bounds below `decoderLowerBound w m`,
  and the `Nat.clog m 256` per-step digit count bound.
* `decodeRenorm`, `decodeRenorm_of_le`, `decodeRenorm_nil_of_lt`, `decodeRenorm_cons_of_lt`,
  `decodeRenorm_applyDigits_append`, `decodeRenorm_encodeRenorm`: decoder-side renormalization and
  the suffix-preserving renormalization roundtrip theorem.

## Source correspondence

* `article.tex` (`arXiv:2603.23364v2`):
  * `\label{subsec:assumptions}` — `CodecError` (decoder error outcomes).
  * `\label{subsec:payload}`, `\label{alg:encode-alg}` — `applyDigits`, `encodeRenorm`,
    `encodeRenormTrace`, `encodeRenormTrace_eq`, and encoder renormalization invariants.
  * `\label{alg:decode-alg}` — `decodeRenorm` and decoder renormalization step equations.
  * `\label{subsec:proof-skeleton}` — `decodeRenorm_applyDigits_append` and
    `decodeRenorm_encodeRenorm` (suffix-preserving renormalization block roundtrip).
  * `\label{subsec:expansion}` — `length_encodeRenorm_le` (per-step renormalization digit bound).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_23364

/-! ### Codec Errors and Digit Accumulation -/

/-- Error cases returned by base-`m`-len decoding and input validation. -/
inductive CodecError where
  /-- Input digit stream ended before reaching the decoder lower bound or declared byte count. -/
  | unexpectedEof
  /-- Declared byte-length prefix is malformed or exceeds supported bounds. -/
  | invalidLengthPrefix
  /-- Encoded payload state prefix lies outside the valid renormalization window. -/
  | invalidStatePrefix
  /-- Raw numeric byte input exceeds `255`. -/
  | invalidByte
  /-- Raw numeric residue digit is not strictly below the modulus `m`. -/
  | invalidDigit
  /-- Modulus `m` fails `IsSupportedModulus m`. -/
  | unsupportedModulus
  deriving DecidableEq, Repr

/-- Accumulate a list of base-`m` digits `ds` onto state `x` from left to right via
`x ↦ x * m + d.val`. -/
def applyDigits (m : ℕ) : ℕ → List (Fin m) → ℕ
  | x, [] => x
  | x, d :: ds => applyDigits m (x * m + d.val) ds

/-- Applying the empty list of digits leaves the state unchanged. -/
@[simp]
theorem applyDigits_nil (m x : ℕ) : applyDigits m x [] = x :=
  rfl

/-- Applying a cons list `d :: ds` updates the state by `x * m + d.val` and recurses on `ds`. -/
@[simp]
theorem applyDigits_cons (m x : ℕ) (d : Fin m) (ds : List (Fin m)) :
    applyDigits m x (d :: ds) = applyDigits m (x * m + d.val) ds :=
  rfl

/-- Applying concatenated digit lists associates over `applyDigits`. -/
theorem applyDigits_append (m x : ℕ) (ds₁ ds₂ : List (Fin m)) :
    applyDigits m x (ds₁ ++ ds₂) = applyDigits m (applyDigits m x ds₁) ds₂ := by
  induction ds₁ generalizing x with
  | nil => rfl
  | cons d ds₁ ih => simp [ih]

private theorem self_le_applyDigits {m : ℕ} (hm : 0 < m) (y : ℕ) (q : List (Fin m)) :
    y ≤ applyDigits m y q := by
  induction q generalizing y with
  | nil => exact le_rfl
  | cons d q ih =>
      simp only [applyDigits_cons]
      calc
        y = y * 1 := (Nat.mul_one y).symm
        _ ≤ y * m := Nat.mul_le_mul_left y hm
        _ ≤ y * m + d.val := Nat.le_add_right _ _
        _ ≤ applyDigits m (y * m + d.val) q := ih (y * m + d.val)

private theorem applyDigits_le_of_prefix {m : ℕ} (hm : 0 < m) (s : ℕ) {p ds : List (Fin m)}
    (hp : p <+: ds) : applyDigits m s p ≤ applyDigits m s ds := by
  rcases hp with ⟨q, rfl⟩
  rw [applyDigits_append]
  exact self_le_applyDigits hm (applyDigits m s p) q

/-! ### Encoder Renormalization -/

/-- Encoder-side renormalization for supported modulus `m` at word width `w`: repeatedly divides
`x` by `m` while `encoderThreshold w m < x`, returning `(finalState, fifoDigits)` with emitted
digits ordered for left-to-right consumption by the decoder. -/
def encodeRenorm (w m : ℕ) (hm : IsSupportedModulus w m) (x : ℕ) : ℕ × List (Fin m) :=
  if hx : encoderThreshold w m < x then
    let recRes := encodeRenorm w m hm (x / m)
    (recRes.1, recRes.2 ++ [⟨x % m, Nat.mod_lt x hm.pos⟩])
  else
    (x, [])
termination_by x
decreasing_by exact Nat.div_lt_self (Nat.zero_lt_of_lt hx) hm.one_lt

/-- Imperative trace version of encoder renormalization at word width `w`: appends each emitted
residue `x % m` to `acc` in emission order while `encoderThreshold w m < x`. -/
def encodeRenormTrace (w m : ℕ) (hm : IsSupportedModulus w m) (x : ℕ)
    (acc : List (Fin m)) : ℕ × List (Fin m) :=
  if hx : encoderThreshold w m < x then
    encodeRenormTrace w m hm (x / m) (acc ++ [⟨x % m, Nat.mod_lt x hm.pos⟩])
  else
    (x, acc)
termination_by x
decreasing_by exact Nat.div_lt_self (Nat.zero_lt_of_lt hx) hm.one_lt

/-- When `x ≤ encoderThreshold w m`, `encodeRenorm w m hm x` performs no steps and returns
`(x, [])`. -/
theorem encodeRenorm_of_le (w m : ℕ) (hm : IsSupportedModulus w m) {x : ℕ}
    (hx : x ≤ encoderThreshold w m) :
    encodeRenorm w m hm x = (x, []) := by
  conv_lhs => rw [encodeRenorm]
  split_ifs with h
  · exact absurd hx (Nat.not_le_of_gt h)
  · rfl

/-- When `encoderThreshold w m < x`, `encodeRenorm w m hm x` recurses on `x / m` and appends the
digit `x % m` to the FIFO output list. -/
theorem encodeRenorm_of_gt (w m : ℕ) (hm : IsSupportedModulus w m) {x : ℕ}
    (hx : encoderThreshold w m < x) :
    encodeRenorm w m hm x =
      let r := encodeRenorm w m hm (x / m)
      (r.1, r.2 ++ [⟨x % m, Nat.mod_lt x hm.pos⟩]) := by
  conv_lhs => rw [encodeRenorm]
  split_ifs
  rfl

/-- Equivalence between `encodeRenormTrace` and `encodeRenorm`: the trace accumulator collects the
reverse of the FIFO digit list returned by `encodeRenorm`. -/
theorem encodeRenormTrace_eq (w m : ℕ) (hm : IsSupportedModulus w m) (x : ℕ)
    (acc : List (Fin m)) :
    encodeRenormTrace w m hm x acc =
      let res := encodeRenorm w m hm x
      (res.1, acc ++ res.2.reverse) := by
  induction x using Nat.strong_induction_on generalizing acc with
  | ind x ih =>
      conv_lhs => rw [encodeRenormTrace]
      split_ifs with hx
      · let d : Fin m := ⟨x % m, Nat.mod_lt x hm.pos⟩
        have hlt : x / m < x := Nat.div_lt_self (Nat.zero_lt_of_lt hx) hm.one_lt
        rw [ih (x / m) hlt (acc ++ [d]), encodeRenorm_of_gt w m hm hx]
        simp [d, List.append_assoc]
      · have hle : x ≤ encoderThreshold w m := Nat.le_of_not_lt hx
        rw [encodeRenorm_of_le w m hm hle]
        simp

/-- The final state returned by `encodeRenorm` never exceeds `encoderThreshold w m`. -/
theorem encodeRenorm_le_threshold (w m : ℕ) (hm : IsSupportedModulus w m) (x : ℕ) :
    (encodeRenorm w m hm x).1 ≤ encoderThreshold w m := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
      by_cases hx : encoderThreshold w m < x
      · rw [encodeRenorm_of_gt w m hm hx]
        exact ih (x / m) (Nat.div_lt_self (Nat.zero_lt_of_lt hx) hm.one_lt)
      · have hle : x ≤ encoderThreshold w m := Nat.le_of_not_lt hx
        rw [encodeRenorm_of_le w m hm hle]
        exact hle

/-- The final state returned by `encodeRenorm` lies strictly below
`(decoderLowerBound w m / 256) * m`. -/
theorem encodeRenorm_lt_mul_div_256 (w m : ℕ) (hm : IsSupportedModulus w m) (x : ℕ) :
    (encodeRenorm w m hm x).1 < (decoderLowerBound w m / 256) * m :=
  hm.le_encoderThreshold_iff.mp (encodeRenorm_le_threshold w m hm x)

/-- If the initial state `x` satisfies `decoderLowerBound w m / 256 ≤ x`, then the final state
returned by `encodeRenorm w m hm x` also satisfies `decoderLowerBound w m / 256 ≤ _`. -/
theorem div_256_le_encodeRenorm (w m : ℕ) (hm : IsSupportedModulus w m) {x : ℕ}
    (hx : decoderLowerBound w m / 256 ≤ x) :
    decoderLowerBound w m / 256 ≤ (encodeRenorm w m hm x).1 := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
      by_cases hgt : encoderThreshold w m < x
      · have hmul : (decoderLowerBound w m / 256) * m ≤ x := hm.gt_encoderThreshold_iff.mp hgt
        have hdiv : decoderLowerBound w m / 256 ≤ x / m :=
          (Nat.le_div_iff_mul_le hm.pos).mpr hmul
        have hlt : x / m < x := Nat.div_lt_self (Nat.zero_lt_of_lt hgt) hm.one_lt
        rw [encodeRenorm_of_gt w m hm hgt]
        exact ih (x / m) hlt hdiv
      · have hle : x ≤ encoderThreshold w m := Nat.le_of_not_lt hgt
        rw [encodeRenorm_of_le w m hm hle]
        exact hx

/-- Encoder renormalization never increases the state: `(encodeRenorm w m hm x).1 ≤ x`. -/
theorem encodeRenorm_le_self (w m : ℕ) (hm : IsSupportedModulus w m) (x : ℕ) :
    (encodeRenorm w m hm x).1 ≤ x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
      by_cases hgt : encoderThreshold w m < x
      · have hlt : x / m < x := Nat.div_lt_self (Nat.zero_lt_of_lt hgt) hm.one_lt
        rw [encodeRenorm_of_gt w m hm hgt]
        exact le_trans (ih (x / m) hlt) (Nat.div_le_self x m)
      · have hle : x ≤ encoderThreshold w m := Nat.le_of_not_lt hgt
        rw [encodeRenorm_of_le w m hm hle]

/-- Accumulating the emitted FIFO digits of `encodeRenorm w m hm x` onto its final state
reconstructs the original state `x`. -/
theorem applyDigits_encodeRenorm (w m : ℕ) (hm : IsSupportedModulus w m) (x : ℕ) :
    applyDigits m (encodeRenorm w m hm x).1 (encodeRenorm w m hm x).2 = x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
      by_cases hgt : encoderThreshold w m < x
      · have hlt : x / m < x := Nat.div_lt_self (Nat.zero_lt_of_lt hgt) hm.one_lt
        rw [encodeRenorm_of_gt w m hm hgt, applyDigits_append]
        simp only [applyDigits_cons, applyDigits_nil]
        rw [ih (x / m) hlt, Nat.mul_comm, Nat.div_add_mod]
      · have hle : x ≤ encoderThreshold w m := Nat.le_of_not_lt hgt
        rw [encodeRenorm_of_le w m hm hle, applyDigits_nil]

/-- If `x < decoderLowerBound w m`, then accumulating any prefix `p` of
`(encodeRenorm w m hm x).2` onto the final state stays strictly below `decoderLowerBound w m`. -/
theorem applyDigits_prefix_lt_of_lt (w m : ℕ) (hm : IsSupportedModulus w m) {x : ℕ}
    (hx : x < decoderLowerBound w m) :
    ∀ p, p <+: (encodeRenorm w m hm x).2 →
      applyDigits m (encodeRenorm w m hm x).1 p < decoderLowerBound w m := by
  intro p hp
  calc
    applyDigits m (encodeRenorm w m hm x).1 p
        ≤ applyDigits m (encodeRenorm w m hm x).1 (encodeRenorm w m hm x).2 :=
          applyDigits_le_of_prefix hm.pos (encodeRenorm w m hm x).1 hp
    _ = x := applyDigits_encodeRenorm w m hm x
    _ < decoderLowerBound w m := hx

private theorem pow_length_mul_encodeRenorm_le (w m : ℕ) (hm : IsSupportedModulus w m) (x : ℕ) :
    m ^ (encodeRenorm w m hm x).2.length * (encodeRenorm w m hm x).1 ≤ x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
      by_cases hgt : encoderThreshold w m < x
      · have hlt : x / m < x := Nat.div_lt_self (Nat.zero_lt_of_lt hgt) hm.one_lt
        rw [encodeRenorm_of_gt w m hm hgt]
        simp only [List.length_append, List.length_singleton]
        calc
          m ^ ((encodeRenorm w m hm (x / m)).2.length + 1) * (encodeRenorm w m hm (x / m)).1
              = (m ^ (encodeRenorm w m hm (x / m)).2.length *
                  (encodeRenorm w m hm (x / m)).1) * m := by
                  rw [pow_succ]
                  ac_rfl
          _ ≤ (x / m) * m := Nat.mul_le_mul_right m (ih (x / m) hlt)
          _ ≤ x := Nat.div_mul_le_self x m
      · have hle : x ≤ encoderThreshold w m := Nat.le_of_not_lt hgt
        rw [encodeRenorm_of_le w m hm hle]
        simp

/-- For every state `x < decoderLowerBound w m * m`, the number of digits emitted by
`encodeRenorm w m hm x` is at most `Nat.clog m 256`. -/
theorem length_encodeRenorm_le (w m : ℕ) (hm : IsSupportedModulus w m) {x : ℕ}
    (hx : x < decoderLowerBound w m * m) :
    (encodeRenorm w m hm x).2.length ≤ Nat.clog m 256 := by
  by_cases hgt : encoderThreshold w m < x
  · have hx_div : decoderLowerBound w m / 256 ≤ x := by
      calc
        decoderLowerBound w m / 256
            = (decoderLowerBound w m / 256) * 1 := (Nat.mul_one _).symm
        _ ≤ (decoderLowerBound w m / 256) * m := Nat.mul_le_mul_left _ hm.pos
        _ ≤ x := hm.gt_encoderThreshold_iff.mp hgt
    have hlow : decoderLowerBound w m / 256 ≤ (encodeRenorm w m hm x).1 :=
      div_256_le_encodeRenorm w m hm hx_div
    have hLen :
        (encodeRenorm w m hm x).2.length = (encodeRenorm w m hm (x / m)).2.length + 1 := by
      rw [encodeRenorm_of_gt w m hm hgt]
      simp
    set r : ℕ := (encodeRenorm w m hm (x / m)).2.length
    have h1 : (m ^ r * (decoderLowerBound w m / 256)) * m ≤ x := by
      calc
        (m ^ r * (decoderLowerBound w m / 256)) * m
            = m ^ (r + 1) * (decoderLowerBound w m / 256) := by
                rw [pow_succ]
                ac_rfl
        _ = m ^ (encodeRenorm w m hm x).2.length * (decoderLowerBound w m / 256) := by rw [hLen]
        _ ≤ m ^ (encodeRenorm w m hm x).2.length * (encodeRenorm w m hm x).1 :=
            Nat.mul_le_mul_left _ hlow
        _ ≤ x := pow_length_mul_encodeRenorm_le w m hm x
    have h2 : x < (256 * (decoderLowerBound w m / 256)) * m := by
      calc
        x < decoderLowerBound w m * m := hx
        _ = ((decoderLowerBound w m / 256) * 256) * m := by rw [hm.div_256_mul_eq]
        _ = (256 * (decoderLowerBound w m / 256)) * m := by
            rw [Nat.mul_comm (decoderLowerBound w m / 256) 256]
    have h3 : m ^ r * (decoderLowerBound w m / 256) < 256 * (decoderLowerBound w m / 256) :=
      Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 h2)
    have hpow : m ^ r < 256 := Nat.lt_of_mul_lt_mul_right h3
    have hr_lt : r < Nat.clog m 256 := by
      by_contra! hle
      have h256 : 256 ≤ m ^ r := (Nat.clog_le_iff_le_pow hm.one_lt).mp hle
      exact Nat.not_le_of_gt hpow h256
    rw [hLen]
    exact Nat.succ_le_of_lt hr_lt
  · have hle : x ≤ encoderThreshold w m := Nat.le_of_not_lt hgt
    rw [encodeRenorm_of_le w m hm hle]
    simp

/-! ### Decoder Renormalization and Roundtrip -/

/-- Decoder-side renormalization with lower bound `L`: while `x < L`, consumes base-`m` digits `d`
from `stream` and updates `x ↦ x * m + d.val`, failing with `CodecError.unexpectedEof` if the
stream ends before `L ≤ x` is reached. -/
def decodeRenorm (m L : ℕ) (x : ℕ) (stream : List (Fin m)) :
    Except CodecError (ℕ × List (Fin m)) :=
  if L ≤ x then
    Except.ok (x, stream)
  else
    match stream with
    | [] => Except.error CodecError.unexpectedEof
    | d :: rest => decodeRenorm m L (x * m + d.val) rest
termination_by stream.length

/-- When `L ≤ x`, `decodeRenorm m L x stream` terminates immediately with
`Except.ok (x, stream)`. -/
theorem decodeRenorm_of_le (m L : ℕ) {x : ℕ} (hx : L ≤ x) (stream : List (Fin m)) :
    decodeRenorm m L x stream = Except.ok (x, stream) := by
  conv_lhs => rw [decodeRenorm.eq_def]
  split_ifs
  rfl

/-- When `x < L` and the input stream is empty, `decodeRenorm m L x []` fails with
`CodecError.unexpectedEof`. -/
theorem decodeRenorm_nil_of_lt (m L : ℕ) {x : ℕ} (hx : x < L) :
    decodeRenorm m L x [] = Except.error CodecError.unexpectedEof := by
  conv_lhs => rw [decodeRenorm.eq_def]
  split_ifs with h
  · exact absurd hx (Nat.not_lt_of_ge h)
  · rfl

/-- When `x < L`, `decodeRenorm m L x (d :: rest)` consumes `d` and continues from
`x * m + d.val`. -/
theorem decodeRenorm_cons_of_lt (m L : ℕ) {x : ℕ} (hx : x < L) (d : Fin m)
    (rest : List (Fin m)) :
    decodeRenorm m L x (d :: rest) = decodeRenorm m L (x * m + d.val) rest := by
  conv_lhs => rw [decodeRenorm.eq_def]
  split_ifs with h
  · exact absurd hx (Nat.not_lt_of_ge h)
  · rfl

/-- If every proper prefix `p` of `ds ++ [d]` satisfies `applyDigits m x p < L` and
`L ≤ applyDigits m x (ds ++ [d])`, then `decodeRenorm m L x` consumes `ds ++ [d]` and returns
`applyDigits m x (ds ++ [d])` while leaving `suffix` untouched. -/
theorem decodeRenorm_applyDigits_append (m L x : ℕ) (ds : List (Fin m)) (d : Fin m)
    (hPrefix : ∀ p, p <+: ds ++ [d] → p ≠ ds ++ [d] → applyDigits m x p < L)
    (hReach : L ≤ applyDigits m x (ds ++ [d])) (suffix : List (Fin m)) :
    decodeRenorm m L x (ds ++ [d] ++ suffix) =
      Except.ok (applyDigits m x (ds ++ [d]), suffix) := by
  induction ds generalizing x with
  | nil =>
      have hx : x < L := hPrefix [] (List.nil_prefix) (by simp)
      simp only [List.nil_append, List.singleton_append] at hReach ⊢
      rw [decodeRenorm_cons_of_lt m L hx d suffix]
      simp only [applyDigits_cons, applyDigits_nil] at hReach ⊢
      exact decodeRenorm_of_le m L hReach suffix
  | cons d₀ ds ih =>
      have hx : x < L := hPrefix [] (List.nil_prefix) (by simp)
      have hPrefix' : ∀ p, p <+: ds ++ [d] → p ≠ ds ++ [d] →
          applyDigits m (x * m + d₀.val) p < L := by
        intro p hp hne
        have hp' : d₀ :: p <+: (d₀ :: ds) ++ [d] := List.cons_prefix_cons.mpr ⟨rfl, hp⟩
        have hne' : d₀ :: p ≠ (d₀ :: ds) ++ [d] := by
          intro heq
          exact hne (List.cons.inj heq).2
        simpa [applyDigits_cons] using hPrefix (d₀ :: p) hp' hne'
      have hReach' : L ≤ applyDigits m (x * m + d₀.val) (ds ++ [d]) := by
        simpa [applyDigits_cons] using hReach
      simp only [List.cons_append]
      rw [decodeRenorm_cons_of_lt m L hx d₀ (ds ++ [d] ++ suffix)]
      simpa [applyDigits_cons] using ih (x * m + d₀.val) hPrefix' hReach'

private theorem isPrefix_of_isPrefix_append_singleton {α : Type*} {p ds : List α} {d : α}
    (hp : p <+: ds ++ [d]) (hne : p ≠ ds ++ [d]) : p <+: ds := by
  rcases hp with ⟨q, hq⟩
  cases q with
  | nil =>
      rw [List.append_nil] at hq
      exact absurd hq hne
  | cons q₀ q' =>
      have hlen : p.length ≤ ds.length := by
        have hlenEq := congrArg List.length hq
        simp only [List.length_append, List.length_cons, List.length_nil] at hlenEq
        omega
      exact (List.isPrefix_append_of_length hlen).mp ⟨q₀ :: q', hq⟩

/-- Main renormalization roundtrip theorem: for every supported modulus `m` at word width `w` and
every state `x` in the normalization window
`decoderLowerBound w m ≤ x < decoderLowerBound w m * m`, decoding the output of
`encodeRenorm w m hm x` followed by any `suffix` starting from `(encodeRenorm w m hm x).1`
recovers `x` and leaves `suffix` untouched. -/
theorem decodeRenorm_encodeRenorm (w m : ℕ) (hm : IsSupportedModulus w m) {x : ℕ}
    (hxL : decoderLowerBound w m ≤ x) (hxm : x < decoderLowerBound w m * m)
    (suffix : List (Fin m)) :
    decodeRenorm m (decoderLowerBound w m) (encodeRenorm w m hm x).1
        ((encodeRenorm w m hm x).2 ++ suffix) =
      Except.ok (x, suffix) := by
  by_cases hgt : encoderThreshold w m < x
  · set r := encodeRenorm w m hm (x / m)
    let d : Fin m := ⟨x % m, Nat.mod_lt x hm.pos⟩
    have hEnc : encodeRenorm w m hm x = (r.1, r.2 ++ [d]) := encodeRenorm_of_gt w m hm hgt
    have hApply : applyDigits m r.1 (r.2 ++ [d]) = x := by
      simpa [hEnc] using applyDigits_encodeRenorm w m hm x
    have hx_div : x / m < decoderLowerBound w m := (Nat.div_lt_iff_lt_mul hm.pos).mpr hxm
    have hPrefix : ∀ p, p <+: r.2 ++ [d] → p ≠ r.2 ++ [d] →
        applyDigits m r.1 p < decoderLowerBound w m := by
      intro p hp hne
      exact applyDigits_prefix_lt_of_lt w m hm hx_div p
        (isPrefix_of_isPrefix_append_singleton hp hne)
    have hReach : decoderLowerBound w m ≤ applyDigits m r.1 (r.2 ++ [d]) := by
      rw [hApply]
      exact hxL
    rw [hEnc, List.append_assoc]
    simpa [hApply] using
      decodeRenorm_applyDigits_append m (decoderLowerBound w m) r.1 r.2 d hPrefix hReach suffix
  · have hle : x ≤ encoderThreshold w m := Nat.le_of_not_lt hgt
    rw [encodeRenorm_of_le w m hm hle]
    simpa using decodeRenorm_of_le m (decoderLowerBound w m) hxL suffix

end Papers.arxiv_2603_23364
