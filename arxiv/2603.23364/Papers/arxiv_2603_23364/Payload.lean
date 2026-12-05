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

public import Papers.arxiv_2603_23364.Renorm

/-!
# Base-m-Len Payload Transducer

This module defines the uniform base-`m` payload encoder (both structural recursive form and
imperative reverse-scan loop form) and payload decoder for the base-`m`-len byte-to-residue codec
parameterized by a word width `w : ℕ`, together with their equivalence, payload-state normalization
window invariants, suffix-preserving payload roundtrip theorem, and linear per-byte digit count
bound.

## Main declarations

* `encodePayload`, `encodePayload_def`, `encodePayload_nil`, `encodePayload_cons`, `payloadState`,
  `payloadState_def`, `payloadState_nil`, `payloadState_cons`, `payloadDigits`, `payloadDigits_def`,
  `payloadDigits_nil`, `payloadDigits_cons`: structural right-to-left payload transducer producing
  the final `w`-bit-bounded state and FIFO base-`m` digit stream.
* `encodePayloadLoop`, `encodePayloadLoop_def`, `encodePayloadLoop_nil`, `encodePayloadLoop_cons`,
  `encodePayloadLoop_eq`: imperative reverse-scan loop over bytes using `encodeRenormTrace` and
  its equivalence with `encodePayload`.
* `decoderLowerBound_le_payloadState`, `payloadState_lt_mul`, `payloadState_lt_pow`,
  `payloadState_window`: inductive invariant placing `payloadState w m hm bytes` inside
  `[decoderLowerBound w m, decoderLowerBound w m * m)` and strictly below `2 ^ w`.
* `decodePayload`, `decodePayload_def`, `decodePayload_zero`, `decodePayload_succ`,
  `length_decodePayload`: sequential byte-by-byte payload decoder and decoded byte-count invariant.
* `decodePayload_encodePayload`: suffix-preserving payload roundtrip theorem recovering `bytes`,
  the initial state `decoderLowerBound w m`, and any untouched trailing `suffix`.
* `length_payloadDigits_le`: linear payload expansion bound
  `(payloadDigits w m hm bytes).length ≤ bytes.length * Nat.clog m 256`.

## Source correspondence

* `article.tex` (`arXiv:2603.23364v2`):
  * `\label{subsec:payload}` — `encodePayload`, `payloadState`, `payloadDigits`.
  * `\label{alg:encode-alg}` — `encodePayloadLoop` and `encodePayloadLoop_eq`.
  * `\label{alg:decode-alg}` — `decodePayload` and `length_decodePayload`.
  * `\label{prop:state-window}` — `decoderLowerBound_le_payloadState`, `payloadState_lt_mul`,
    `payloadState_lt_pow`, and `payloadState_window`.
  * `\label{subsec:proof-skeleton}` — `decodePayload_encodePayload` (byte-level payload roundtrip).
  * `\label{subsec:expansion}` — `length_payloadDigits_le` (linear payload digit bound).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_23364

/-! ### Structural and Imperative Payload Encoders -/

/-- Structural payload encoder for supported modulus `m` at word width `w`: processes `bytes` from
right to left starting at `decoderLowerBound w m`, renormalizing the state via `encodeRenorm`
before each uniform byte update `x ↦ 256 * x + b.val` and prepending the emitted FIFO digits. -/
def encodePayload (w m : ℕ) (hm : IsSupportedModulus w m) :
    List (Fin 256) → ℕ × List (Fin m)
  | [] => (decoderLowerBound w m, [])
  | b :: bs =>
      let prev := encodePayload w m hm bs
      let ren := encodeRenorm w m hm prev.1
      (256 * ren.1 + b.val, ren.2 ++ prev.2)

/-- Definitional expansion of `encodePayload`. -/
theorem encodePayload_def (w m : ℕ) (hm : IsSupportedModulus w m)
    (bytes : List (Fin 256)) :
    encodePayload w m hm bytes =
      match bytes with
      | [] => (decoderLowerBound w m, [])
      | b :: bs =>
          let prev := encodePayload w m hm bs
          let ren := encodeRenorm w m hm prev.1
          (256 * ren.1 + b.val, ren.2 ++ prev.2) := by
  cases bytes <;> rfl

/-- Encoding an empty byte list leaves the state at `decoderLowerBound w m` and emits no digits. -/
@[simp]
theorem encodePayload_nil (w m : ℕ) (hm : IsSupportedModulus w m) :
    encodePayload w m hm [] = (decoderLowerBound w m, []) :=
  rfl

/-- Encoding `b :: bs` renormalizes the state from `bs`, emits those renormalization digits ahead
of the digits from `bs`, and updates the state by `256 * ren.1 + b.val`. -/
@[simp]
theorem encodePayload_cons (w m : ℕ) (hm : IsSupportedModulus w m)
    (b : Fin 256) (bs : List (Fin 256)) :
    encodePayload w m hm (b :: bs) =
      (256 * (encodeRenorm w m hm (encodePayload w m hm bs).1).1 + b.val,
        (encodeRenorm w m hm (encodePayload w m hm bs).1).2 ++
          (encodePayload w m hm bs).2) :=
  rfl

/-- Final payload state produced by `encodePayload w m hm bytes`. -/
def payloadState (w m : ℕ) (hm : IsSupportedModulus w m) (bytes : List (Fin 256)) : ℕ :=
  (encodePayload w m hm bytes).1

/-- Definitional expansion of `payloadState`. -/
theorem payloadState_def (w m : ℕ) (hm : IsSupportedModulus w m)
    (bytes : List (Fin 256)) :
    payloadState w m hm bytes = (encodePayload w m hm bytes).1 :=
  rfl

/-- The payload state of the empty byte list is `decoderLowerBound w m`. -/
@[simp]
theorem payloadState_nil (w m : ℕ) (hm : IsSupportedModulus w m) :
    payloadState w m hm [] = decoderLowerBound w m :=
  rfl

/-- Payload state recurrence on `b :: bs`. -/
@[simp]
theorem payloadState_cons (w m : ℕ) (hm : IsSupportedModulus w m)
    (b : Fin 256) (bs : List (Fin 256)) :
    payloadState w m hm (b :: bs) =
      256 * (encodeRenorm w m hm (payloadState w m hm bs)).1 + b.val :=
  rfl

/-- Emitted FIFO base-`m` payload digit stream produced by `encodePayload w m hm bytes`. -/
def payloadDigits (w m : ℕ) (hm : IsSupportedModulus w m)
    (bytes : List (Fin 256)) : List (Fin m) :=
  (encodePayload w m hm bytes).2

/-- Definitional expansion of `payloadDigits`. -/
theorem payloadDigits_def (w m : ℕ) (hm : IsSupportedModulus w m)
    (bytes : List (Fin 256)) :
    payloadDigits w m hm bytes = (encodePayload w m hm bytes).2 :=
  rfl

/-- The payload digit stream of the empty byte list is empty. -/
@[simp]
theorem payloadDigits_nil (w m : ℕ) (hm : IsSupportedModulus w m) :
    payloadDigits w m hm [] = [] :=
  rfl

/-- Payload digit stream recurrence on `b :: bs`. -/
@[simp]
theorem payloadDigits_cons (w m : ℕ) (hm : IsSupportedModulus w m)
    (b : Fin 256) (bs : List (Fin 256)) :
    payloadDigits w m hm (b :: bs) =
      (encodeRenorm w m hm (payloadState w m hm bs)).2 ++ payloadDigits w m hm bs :=
  rfl

/-- Imperative reverse-scan loop for payload encoding: consumes reversed input bytes left-to-right,
accumulating emitted base-`m` residues via `encodeRenormTrace` and reversing `acc` at termination
to produce the FIFO payload stream. -/
def encodePayloadLoop (w m : ℕ) (hm : IsSupportedModulus w m) :
    List (Fin 256) → ℕ → List (Fin m) → ℕ × List (Fin m)
  | [], x, acc => (x, acc.reverse)
  | b :: bs, x, acc =>
      let tr := encodeRenormTrace w m hm x acc
      encodePayloadLoop w m hm bs (256 * tr.1 + b.val) tr.2

/-- Definitional expansion of `encodePayloadLoop`. -/
theorem encodePayloadLoop_def (w m : ℕ) (hm : IsSupportedModulus w m)
    (revBytes : List (Fin 256)) (x : ℕ) (acc : List (Fin m)) :
    encodePayloadLoop w m hm revBytes x acc =
      match revBytes with
      | [] => (x, acc.reverse)
      | b :: bs =>
          let tr := encodeRenormTrace w m hm x acc
          encodePayloadLoop w m hm bs (256 * tr.1 + b.val) tr.2 := by
  cases revBytes <;> rfl

/-- Termination step of `encodePayloadLoop` when no reversed input bytes remain. -/
@[simp]
theorem encodePayloadLoop_nil (w m : ℕ) (hm : IsSupportedModulus w m)
    (x : ℕ) (acc : List (Fin m)) :
    encodePayloadLoop w m hm [] x acc = (x, acc.reverse) :=
  rfl

/-- Single byte-processing step of `encodePayloadLoop`. -/
@[simp]
theorem encodePayloadLoop_cons (w m : ℕ) (hm : IsSupportedModulus w m)
    (b : Fin 256) (bs : List (Fin 256)) (x : ℕ) (acc : List (Fin m)) :
    encodePayloadLoop w m hm (b :: bs) x acc =
      encodePayloadLoop w m hm bs
        (256 * (encodeRenormTrace w m hm x acc).1 + b.val)
        (encodeRenormTrace w m hm x acc).2 :=
  rfl

private theorem encodePayloadLoop_append (w m : ℕ) (hm : IsSupportedModulus w m)
    (pfx sfx : List (Fin 256)) :
    encodePayloadLoop w m hm pfx.reverse
        (encodePayload w m hm sfx).1 (encodePayload w m hm sfx).2.reverse =
      encodePayload w m hm (pfx ++ sfx) := by
  induction pfx using List.reverseRecOn generalizing sfx with
  | nil =>
      simp only [List.reverse_nil, encodePayloadLoop_nil, List.reverse_reverse, List.nil_append]
  | append_singleton p b ih =>
      rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
        encodePayloadLoop_cons, encodeRenormTrace_eq]
      dsimp only
      have hState :
          256 * (encodeRenorm w m hm (encodePayload w m hm sfx).1).1 + b.val =
            (encodePayload w m hm (b :: sfx)).1 :=
        rfl
      have hAcc :
          (encodePayload w m hm sfx).2.reverse ++
              (encodeRenorm w m hm (encodePayload w m hm sfx).1).2.reverse =
            (encodePayload w m hm (b :: sfx)).2.reverse := by
        simp only [encodePayload_cons, List.reverse_append]
      rw [hState, hAcc, ih (b :: sfx), List.append_assoc, List.singleton_append]

/-- Equivalence between the imperative reverse-scan loop `encodePayloadLoop` and the structural
payload encoder `encodePayload`. -/
theorem encodePayloadLoop_eq (w m : ℕ) (hm : IsSupportedModulus w m)
    (bytes : List (Fin 256)) :
    encodePayloadLoop w m hm bytes.reverse (decoderLowerBound w m) [] =
      encodePayload w m hm bytes := by
  simpa using encodePayloadLoop_append w m hm bytes []

/-! ### Payload-State Normalization Window -/

/-- Lower bound of the payload-state window: for every word width `w`, supported modulus `m`, and
byte string `bytes`, `decoderLowerBound w m ≤ payloadState w m hm bytes`. -/
theorem decoderLowerBound_le_payloadState (w m : ℕ) (hm : IsSupportedModulus w m)
    (bytes : List (Fin 256)) :
    decoderLowerBound w m ≤ payloadState w m hm bytes := by
  induction bytes with
  | nil =>
      rw [payloadState_nil]
  | cons b bs ih =>
      rw [payloadState_cons]
      have hdiv : decoderLowerBound w m / 256 ≤ payloadState w m hm bs :=
        le_trans (Nat.div_le_self (decoderLowerBound w m) 256) ih
      have hren :
          decoderLowerBound w m / 256 ≤ (encodeRenorm w m hm (payloadState w m hm bs)).1 :=
        div_256_le_encodeRenorm w m hm hdiv
      calc
        decoderLowerBound w m
            = (decoderLowerBound w m / 256) * 256 := hm.div_256_mul_eq.symm
        _ = 256 * (decoderLowerBound w m / 256) := Nat.mul_comm _ 256
        _ ≤ 256 * (encodeRenorm w m hm (payloadState w m hm bs)).1 :=
            Nat.mul_le_mul_left 256 hren
        _ ≤ 256 * (encodeRenorm w m hm (payloadState w m hm bs)).1 + b.val :=
            Nat.le_add_right _ _

/-- Upper bound of the payload-state window: for every word width `w`, supported modulus `m`, and
byte string `bytes`, `payloadState w m hm bytes < decoderLowerBound w m * m`. -/
theorem payloadState_lt_mul (w m : ℕ) (hm : IsSupportedModulus w m)
    (bytes : List (Fin 256)) :
    payloadState w m hm bytes < decoderLowerBound w m * m := by
  cases bytes with
  | nil =>
      rw [payloadState_nil]
      exact hm.decoderLowerBound_lt_mul
  | cons b bs =>
      rw [payloadState_cons]
      have hren :
          (encodeRenorm w m hm (payloadState w m hm bs)).1 <
            (decoderLowerBound w m / 256) * m :=
        encodeRenorm_lt_mul_div_256 w m hm (payloadState w m hm bs)
      have hrenSucc :
          (encodeRenorm w m hm (payloadState w m hm bs)).1 + 1 ≤
            (decoderLowerBound w m / 256) * m :=
        hren
      calc
        256 * (encodeRenorm w m hm (payloadState w m hm bs)).1 + b.val
            < 256 * (encodeRenorm w m hm (payloadState w m hm bs)).1 + 256 :=
              Nat.add_lt_add_left b.isLt _
        _ = 256 * ((encodeRenorm w m hm (payloadState w m hm bs)).1 + 1) :=
              (Nat.mul_succ 256 _).symm
        _ ≤ 256 * ((decoderLowerBound w m / 256) * m) :=
              Nat.mul_le_mul_left 256 hrenSucc
        _ = (256 * (decoderLowerBound w m / 256)) * m :=
              (Nat.mul_assoc 256 (decoderLowerBound w m / 256) m).symm
        _ = ((decoderLowerBound w m / 256) * 256) * m := by
              rw [Nat.mul_comm 256 (decoderLowerBound w m / 256)]
        _ = decoderLowerBound w m * m := by
              rw [hm.div_256_mul_eq]

/-- Strict `w`-bit upper bound on the payload state: for every word width `w`, supported modulus
`m`, and byte string `bytes`, `payloadState w m hm bytes < 2 ^ w`. -/
theorem payloadState_lt_pow (w m : ℕ) (hm : IsSupportedModulus w m)
    (bytes : List (Fin 256)) :
    payloadState w m hm bytes < 2 ^ w :=
  lt_trans (payloadState_lt_mul w m hm bytes) (decoderLowerBound_mul_lt w m)

/-- Combined payload-state normalization window invariant: for every word width `w`, supported
modulus `m`, and byte string `bytes`,
`decoderLowerBound w m ≤ payloadState w m hm bytes < decoderLowerBound w m * m < 2 ^ w`. -/
theorem payloadState_window (w m : ℕ) (hm : IsSupportedModulus w m)
    (bytes : List (Fin 256)) :
    decoderLowerBound w m ≤ payloadState w m hm bytes ∧
      payloadState w m hm bytes < decoderLowerBound w m * m ∧
      payloadState w m hm bytes < 2 ^ w :=
  ⟨decoderLowerBound_le_payloadState w m hm bytes,
   payloadState_lt_mul w m hm bytes,
   payloadState_lt_pow w m hm bytes⟩

/-! ### Payload Decoder, Roundtrip, and Linear Expansion Bound -/

/-- Payload decoder for supported modulus `m` at word width `w`: given declared byte count `n`,
initial payload state `x`, and base-`m` residue stream `stream`, extracts `n` bytes `x % 256` from
least-significant to most-significant position while renormalizing `x / 256` up to
`decoderLowerBound w m` via `decodeRenorm`. Returns `(bytes, finalState, unreadTail)` on success. -/
def decodePayload (w m : ℕ) (hm : IsSupportedModulus w m) :
    ℕ → ℕ → List (Fin m) → Except CodecError (List (Fin 256) × ℕ × List (Fin m))
  | 0, x, stream => Except.ok ([], x, stream)
  | n + 1, x, stream =>
      let b : Fin 256 := ⟨x % 256, Nat.mod_lt x (by decide)⟩
      match decodeRenorm m (decoderLowerBound w m) (x / 256) stream with
      | Except.error err => Except.error err
      | Except.ok (x', rest) =>
          match decodePayload w m hm n x' rest with
          | Except.error err => Except.error err
          | Except.ok (bs, xFinal, tail) => Except.ok (b :: bs, xFinal, tail)

/-- Definitional expansion of `decodePayload`. -/
theorem decodePayload_def (w m : ℕ) (hm : IsSupportedModulus w m)
    (n x : ℕ) (stream : List (Fin m)) :
    decodePayload w m hm n x stream =
      match n with
      | 0 => Except.ok ([], x, stream)
      | n' + 1 =>
          let b : Fin 256 := ⟨x % 256, Nat.mod_lt x (by decide)⟩
          match decodeRenorm m (decoderLowerBound w m) (x / 256) stream with
          | Except.error err => Except.error err
          | Except.ok (x', rest) =>
              match decodePayload w m hm n' x' rest with
              | Except.error err => Except.error err
              | Except.ok (bs, xFinal, tail) => Except.ok (b :: bs, xFinal, tail) := by
  cases n <;> rfl

/-- Decoding `0` payload bytes succeeds immediately without consuming from `stream`. -/
@[simp]
theorem decodePayload_zero (w m : ℕ) (hm : IsSupportedModulus w m)
    (x : ℕ) (stream : List (Fin m)) :
    decodePayload w m hm 0 x stream = Except.ok ([], x, stream) :=
  rfl

/-- Single byte-extraction and renormalization step of `decodePayload` for `n + 1` bytes. -/
theorem decodePayload_succ (w m : ℕ) (hm : IsSupportedModulus w m)
    (n x : ℕ) (stream : List (Fin m)) :
    decodePayload w m hm (n + 1) x stream =
      match decodeRenorm m (decoderLowerBound w m) (x / 256) stream with
      | Except.error err => Except.error err
      | Except.ok (x', rest) =>
          match decodePayload w m hm n x' rest with
          | Except.error err => Except.error err
          | Except.ok (bs, xFinal, tail) =>
              Except.ok (⟨x % 256, Nat.mod_lt x (by decide)⟩ :: bs, xFinal, tail) :=
  rfl

/-- Every successful call to `decodePayload w m hm n x stream` returns a byte list of length `n`.
-/
theorem length_decodePayload (w m : ℕ) (hm : IsSupportedModulus w m) :
    ∀ {n x stream bs xFinal tail},
      decodePayload w m hm n x stream = Except.ok (bs, xFinal, tail) → bs.length = n
  | 0, x, stream, bs, xFinal, tail, h => by
      rw [decodePayload_zero] at h
      cases h
      rfl
  | n + 1, x, stream, bs, xFinal, tail, h => by
      rw [decodePayload_succ] at h
      cases hRen : decodeRenorm m (decoderLowerBound w m) (x / 256) stream with
      | error err =>
          rw [hRen] at h
          cases h
      | ok res =>
          rcases res with ⟨x', rest⟩
          rw [hRen] at h
          dsimp only at h
          cases hDec : decodePayload w m hm n x' rest with
          | error err =>
              rw [hDec] at h
              cases h
          | ok res2 =>
              rcases res2 with ⟨bs', xFinal', tail'⟩
              rw [hDec] at h
              cases h
              simp [length_decodePayload w m hm hDec]

/-- Suffix-preserving payload roundtrip theorem: for every word width `w`, supported modulus `m`,
byte string `bytes`, and trailing digit stream `suffix`, decoding `bytes.length` bytes from
`payloadState w m hm bytes` and `payloadDigits w m hm bytes ++ suffix` recovers `bytes`, the
initial state `decoderLowerBound w m`, and `suffix`. -/
theorem decodePayload_encodePayload (w m : ℕ) (hm : IsSupportedModulus w m)
    (bytes : List (Fin 256)) (suffix : List (Fin m)) :
    decodePayload w m hm bytes.length (payloadState w m hm bytes)
        (payloadDigits w m hm bytes ++ suffix) =
      Except.ok (bytes, decoderLowerBound w m, suffix) := by
  induction bytes generalizing suffix with
  | nil =>
      simp [decodePayload_zero]
  | cons b bs ih =>
      set s := payloadState w m hm bs
      set ren := encodeRenorm w m hm s
      have hDiv : (256 * ren.1 + b.val) / 256 = ren.1 := by
        rw [Nat.mul_add_div (by decide : 0 < 256), Nat.div_eq_of_lt b.isLt, Nat.add_zero]
      have hMod : (⟨(256 * ren.1 + b.val) % 256,
          Nat.mod_lt (256 * ren.1 + b.val) (by decide)⟩ : Fin 256) = b := by
        ext
        change (256 * ren.1 + b.val) % 256 = b.val
        rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt b.isLt]
      have hRen :
          decodeRenorm m (decoderLowerBound w m) ren.1
              (ren.2 ++ (payloadDigits w m hm bs ++ suffix)) =
            Except.ok (s, payloadDigits w m hm bs ++ suffix) :=
        decodeRenorm_encodeRenorm w m hm
          (decoderLowerBound_le_payloadState w m hm bs)
          (payloadState_lt_mul w m hm bs)
          (payloadDigits w m hm bs ++ suffix)
      rw [List.length_cons, payloadState_cons, payloadDigits_cons, List.append_assoc,
        decodePayload_succ, hDiv, hRen]
      dsimp only
      rw [ih suffix]
      dsimp only
      rw [hMod]

/-- Linear payload digit bound: for every word width `w`, supported modulus `m`, and byte string
`bytes`, `encodePayload` emits at most `bytes.length * Nat.clog m 256` base-`m` digits. -/
theorem length_payloadDigits_le (w m : ℕ) (hm : IsSupportedModulus w m)
    (bytes : List (Fin 256)) :
    (payloadDigits w m hm bytes).length ≤ bytes.length * Nat.clog m 256 := by
  induction bytes with
  | nil =>
      simp
  | cons b bs ih =>
      rw [payloadDigits_cons, List.length_append, List.length_cons, Nat.succ_mul,
        Nat.add_comm (bs.length * Nat.clog m 256)]
      have hRenLen :
          (encodeRenorm w m hm (payloadState w m hm bs)).2.length ≤ Nat.clog m 256 :=
        length_encodeRenorm_le w m hm (payloadState_lt_mul w m hm bs)
      exact Nat.add_le_add hRenLen ih

end Papers.arxiv_2603_23364
