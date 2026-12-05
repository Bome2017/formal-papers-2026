module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditi Gandhi, Aakankshya Das, Aswani Kumar
   Cherukuri, "On Implementing Hybrid Post-Quantum End-to-End Encryption", arXiv:2601.14926,
   https://arxiv.org/abs/2601.14926. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_14926.ForwardSecrecy
public import Papers.arxiv_2601_14926.PerformanceModel
public import Papers.arxiv_2601_14926.RelayAndIntegrity
import CslibFrontier.Languages.Probabilistic.BitString
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Unconditional Non-Degenerate Joint-Hypothesis Witnesses

Provides concrete, unconditional, non-degenerate witnesses establishing joint satisfiability of
the protocol definitions, security hypotheses, forward-secrecy/key-rotation games, malleability
counterexample, and analytical cost model across `Papers.arxiv_2601_14926`.

## Main results

- `Papers.arxiv_2601_14926.witness_hybridE2EE_256bit_correct`: a concrete 256-bit KEM +
  FIPS 180-4 SHA-256 KDF + 256-bit XOR DEM instantiation satisfying end-to-end correctness and
  key-substitution forgery without digital signatures.
- `Papers.arxiv_2601_14926.witness_threeSession_forwardSecrecy_and_staticFailure`: concrete
  3-session witness (`T = 3`, `BitString 256` plaintexts with `m₀ ≠ m₁`) inhabiting both ephemeral
  forward secrecy and static-key compromise failure (`advantage = 1`).
- `Papers.arxiv_2601_14926.witness_wordKEM_otp_not_indcca2`: concrete non-degenerate word-level
  KEM witness showing joint satisfiability of `not_hybridE2EE_indcca2_of_otp_dem`.
- `Papers.arxiv_2601_14926.witness_kyberAesCostModel`: concrete positive `SessionCostModel`
  instantiation verifying the crossover payload, strict amortization gain, and latency savings.
-/

public section

namespace Papers.arxiv_2601_14926

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Concrete 256-Bit Hybrid E2EE Witness Using FIPS 180-4 SHA-256 -/

/-- Bitwise XOR on 256-bit strings (`Cslib.BitString 256`). -/
@[expose]
def xor256 (a b : Cslib.BitString 256) : Cslib.BitString 256 :=
  fun i => xor (a i) (b i)

private theorem xor256_self_cancel (a b : Cslib.BitString 256) :
    xor256 a (xor256 a b) = b := by
  funext i
  simp only [xor256]
  cases a i <;> cases b i <;> rfl

/-- Concrete 256-bit symmetric cipher operating on `Cslib.BitString 256` keys, plaintexts, and
ciphertexts (`2^256` elements). -/
@[expose, simps]
def bit256Cipher : Cipher (Cslib.BitString 256) (Cslib.BitString 256) (Cslib.BitString 256) where
  encrypt k m := pure (xor256 k m)
  decrypt k c := some (xor256 k c)

/-- `bit256Cipher` is correct on all `2^256` keys and `2^256` plaintexts. -/
theorem bit256Cipher_correct : bit256Cipher.Correct := by
  intro k m c hc
  simp only [bit256Cipher_encrypt, ProbComp.eval_pure, PMF.support_pure,
    Set.mem_singleton_iff] at hc
  subst hc
  simp only [bit256Cipher_decrypt, xor256_self_cancel]

/-- Concrete 32-byte-to-256-bit KDF built directly on NIST FIPS 180-4 SHA-256 (`sha256KeyBits`). -/
@[expose]
def sha256BitStringKdf (ss : FixedBytes 32) : Cslib.BitString 256 :=
  fun i => (sha256KeyBits ss.toList).getD i.val false

/-- Concrete non-degenerate 256-bit KEM on `FixedBytes 32` shared secrets (`2^256` possible keys
and shared secrets): key generation samples a uniform 256-bit mask, encapsulation samples a
uniform 32-byte shared secret and masks its big-endian bit representation, and decapsulation
unmasks and recovers the exact 32-byte shared secret. -/
@[expose]
noncomputable def mask256KEM :
    KEM (Cslib.BitString 256) (Cslib.BitString 256) (Cslib.BitString 256) (FixedBytes 32) where
  keyGen := do
    let k ← ProbComp.uniform (Cslib.BitString 256)
    return (k, k)
  encaps pk := do
    let ss ← ProbComp.uniform (FixedBytes 32)
    let ssBits : Cslib.BitString 256 := fun i => (bytesToBitsBE ss.toList).getD i.val false
    return (xor256 pk ssBits, ss)
  decaps sk ct :=
    let rawBits : List Bool := List.ofFn (xor256 sk ct)
    some (bitsToFixedBytesBE 32 rawBits)

private theorem mask256KEM_roundtrip (ss : FixedBytes 32) :
    bitsToFixedBytesBE 32
      (List.ofFn fun i : Fin 256 => (bytesToBitsBE ss.toList).getD i.val false) = ss := by
  have hlen : (bytesToBitsBE ss.toList).length = 256 := by
    simp [length_bytesToBitsBE, FixedBytes.length_toList]
  have hlist :
      (List.ofFn fun i : Fin 256 => (bytesToBitsBE ss.toList).getD i.val false) =
        bytesToBitsBE ss.toList := by
    refine List.ext_getElem (by rw [List.length_ofFn, hlen]) fun i hi _ => ?_
    have hi' : i < (bytesToBitsBE ss.toList).length := by
      rw [List.length_ofFn] at hi; omega
    simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
      Option.getD_some]
  rw [hlist]
  have hrt := bytesToBitsBE_bitsToFixedBytesBE 32 (bytesToBitsBE ss.toList)
    (by simp only [length_bytesToBitsBE, FixedBytes.length_toList])
  have hlen2 : (bitsToFixedBytesBE 32 (bytesToBitsBE ss.toList)).toList.length =
      ss.toList.length := by
    simp [FixedBytes.length_toList]
  have htoList : (bitsToFixedBytesBE 32 (bytesToBitsBE ss.toList)).toList = ss.toList := by
    rcases lt_trichotomy (bitsToFixedBytesBE 32 (bytesToBitsBE ss.toList)).toList ss.toList with
      hlt | heq | hgt
    · exfalso
      exact lt_irrefl _ (hrt ▸ (bytesToBitsBE_lt_iff_lt hlen2).mpr hlt)
    · exact heq
    · exfalso
      exact lt_irrefl _ (hrt ▸ (bytesToBitsBE_lt_iff_lt hlen2.symm).mpr hgt)
  funext i
  have hget := congrArg (fun l => l[i.val]?) htoList
  simpa only [FixedBytes.toList, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq]
    using hget

/-- `mask256KEM` is perfectly correct on all `2^256` keys and `2^256` shared secrets. -/
theorem mask256KEM_correct : mask256KEM.Correct := by
  intro keys hkeys ck hck
  simp only [mask256KEM, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hkeys hck ⊢
  obtain ⟨k, _, rfl⟩ := hkeys
  obtain ⟨ss, _, rfl⟩ := hck
  simp only [xor256_self_cancel, mask256KEM_roundtrip]

/-- **Unconditional non-degenerate 256-bit hybrid E2EE witness**: instantiating `hybridE2EE` with
`mask256KEM`, NIST FIPS 180-4 `sha256BitStringKdf`, and `bit256Cipher` simultaneously satisfies
end-to-end correctness and demonstrates the active-relay key-substitution forgery on a concrete
non-constant 256-bit plaintext. -/
theorem witness_hybridE2EE_256bit_correct :
    (hybridE2EE mask256KEM sha256BitStringKdf bit256Cipher).Correct ∧
      ProbComp.eval (do
        let keys ← mask256KEM.keyGen
        let m : Cslib.BitString 256 := fun i => decide (i.val % 2 = 0)
        let ct ← (hybridE2EE mask256KEM sha256BitStringKdf bit256Cipher).encrypt keys.1 m
        return decide
          ((hybridE2EE mask256KEM sha256BitStringKdf bit256Cipher).decrypt keys.2 ct = some m)) =
        PMF.pure true :=
  ⟨hybridE2EE_correct sha256BitStringKdf mask256KEM_correct bit256Cipher_correct,
    activeRelay_keySubstitution_forgery mask256KEM sha256BitStringKdf bit256Cipher
      mask256KEM_correct bit256Cipher_correct (fun i => decide (i.val % 2 = 0))⟩

/-! ### Three-Session Forward-Secrecy & Static-Key Separation Witness -/

/-- **Unconditional non-degenerate three-session witness**: on `T = 3` sessions over `BitString
256` plaintexts, establishes `m₀ ≠ m₁`, ephemeral forward secrecy
(`target = 0 < compromise = 2`), and static-key compromise failure (`advantage = 1`) for the
256-bit SHA-256 hybrid E2EE scheme. -/
theorem witness_threeSession_forwardSecrecy_and_staticFailure :
    let P := hybridE2EE mask256KEM sha256BitStringKdf bit256Cipher
    let m₀ : Cslib.BitString 256 := fun _ => false
    let m₁ : Cslib.BitString 256 := fun _ => true
    m₀ ≠ m₁ ∧
      (∀ (A : TwoStage ((Fin 3 → Cslib.BitString 256) ×
          ({j : Fin 3 // (⟨2, by decide⟩ : Fin 3) ≤ j} → Cslib.BitString 256))
          (MessagePair (Cslib.BitString 256)) (Cslib.BitString 256 × Cslib.BitString 256)
          Bool Unit),
        Experiment.advantage
            (ephemeralForwardSecrecyExperiment P (fun _ _ _ => true) 3
              ⟨0, by decide⟩ ⟨2, by decide⟩ A false)
            (ephemeralForwardSecrecyExperiment P (fun _ _ _ => true) 3
              ⟨0, by decide⟩ ⟨2, by decide⟩ A true) =
          Experiment.advantage
            (P.cpaExperiment (fun _ _ _ => true)
              (forwardSecrecyToSingle P 3 ⟨0, by decide⟩ ⟨2, by decide⟩ A) false)
            (P.cpaExperiment (fun _ _ _ => true)
              (forwardSecrecyToSingle P 3 ⟨0, by decide⟩ ⟨2, by decide⟩ A) true)) ∧
      Experiment.advantage
          (staticKeyCompromiseExperiment P (fun _ _ _ => true)
            (staticKeyDecryptAdversary P m₀ m₁) false)
          (staticKeyCompromiseExperiment P (fun _ _ _ => true)
            (staticKeyDecryptAdversary P m₀ m₁) true) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun h ⟨0, by decide⟩
    exact Bool.false_ne_true h0
  · intro A
    exact ephemeralForwardSecrecy_advantage_eq _ (fun _ _ _ => true) 3 (by decide) A
  · exact staticKey_hybridE2EE_compromise_advantage_eq_one mask256KEM sha256BitStringKdf
      bit256Cipher (fun _ _ _ => true) mask256KEM_correct bit256Cipher_correct
      (fun h => Bool.false_ne_true (congrFun h ⟨0, by decide⟩)) (fun _ _ => rfl)

/-! ### Concrete Word-Level KEM Witness for Malleability Counterexample -/

/-- Concrete word-level KEM family on `n`-bit keys and `n`-bit shared secrets, inhabiting the
correctness hypothesis of `not_hybridE2EE_indcca2_of_otp_dem` unconditionally. -/
@[expose]
noncomputable def wordMaskKeyGen (n : ℕ) : ProbComp (List Bool × List Bool) := do
  let k ← BitString.sampleList n
  return (k, k)

/-- Encapsulation for the concrete word-level KEM witness (`(ss, pk ⊕ ss)`). -/
@[expose]
noncomputable def wordMaskEncaps (n : ℕ) (pk : List Bool) : ProbComp (List Bool × List Bool) := do
  let ss ← BitString.sampleList n
  return (ss, BitString.listXor n [pk, ss])

/-- Decapsulation for the concrete word-level KEM witness (`some (sk ⊕ ct)`). -/
@[expose]
def wordMaskDecaps (n : ℕ) (sk ct : List Bool) : Option (List Bool) :=
  some (BitString.listXor n [sk, ct])

/-- **Unconditional witness for `not_hybridE2EE_indcca2_of_otp_dem`**: the non-degenerate word
KEM `(wordMaskKeyGen, wordMaskEncaps, wordMaskDecaps)` is correct at every security parameter `n`,
and its hybrid composition with the unconditionally one-time IND-CPA word one-time pad fails
`INDCCA2On secParamLenValid`. -/
theorem witness_wordKEM_otp_not_indcca2 :
    ¬ Encryption.INDCCA2On secParamLenValid encBits encBits wordMaskKeyGen
        (Encryption.hybridEncrypt (kdfEncaps (fun _ ss => ss) wordMaskEncaps)
          Encryption.otpWordEncrypt)
        (Encryption.hybridDecrypt (kdfDecaps (fun _ ss => ss) wordMaskDecaps)
          (fun n k ct => some (Encryption.otpWordDecrypt n k ct))) := by
  apply not_hybridE2EE_indcca2_of_otp_dem
  intro n keys hkeys kc hkc
  simp only [wordMaskKeyGen, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hkeys
  obtain ⟨k, _, rfl⟩ := hkeys
  simp only [wordMaskEncaps, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hkc
  obtain ⟨ss, hss, rfl⟩ := hkc
  have hlen : ss.length = n := BitString.length_of_mem_support_uniformList hss
  simp only [wordMaskDecaps, BitString.listXor_pair_self_left_of_length k hlen]

/-! ### Concrete Cost & Session Amortization Witness (§4 Table 2) -/

/-- Realistic positive `SessionCostModel` matching §4 Table 2 of `arXiv:2601.14926` (`cFixed = 5`
ms for Kyber handshake + SHA-256 KDF, `cVar = 0.1` ms/KB for AES-256-GCM). -/
@[expose]
noncomputable def kyberAesCostWitness : SessionCostModel :=
  ⟨5, 1 / 10⟩

/-- **Unconditional non-degenerate performance-model witness**: for `kyberAesCostWitness` over a
10-message session of 1 KB payloads, the crossover threshold is `50` KB, amortized total latency
is strictly less than ephemeral total latency (`6 < 51` ms), and per-message cost strictly
decreases from `1` to `10` messages. -/
theorem witness_kyberAesCostModel :
    0 < kyberAesCostWitness.cFixed ∧
      0 < kyberAesCostWitness.cVar ∧
      kyberAesCostWitness.crossoverPayload = 50 ∧
      kyberAesCostWitness.amortizedTotalCost (List.replicate 10 1) <
        kyberAesCostWitness.ephemeralTotalCost (List.replicate 10 1) ∧
      kyberAesCostWitness.amortizedPerMsgCost 10 1 <
        kyberAesCostWitness.amortizedPerMsgCost 1 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [kyberAesCostWitness]
  · norm_num [kyberAesCostWitness]
  · have hmul := kyberAesCostWitness.cVar_mul_crossoverPayload (by norm_num [kyberAesCostWitness])
    change (1 / 10 : ℝ) * kyberAesCostWitness.crossoverPayload = 5 at hmul
    linarith
  · exact kyberAesCostWitness.amortizedTotalCost_lt_ephemeralTotalCost (List.replicate 10 1)
      (by simp) (by norm_num [kyberAesCostWitness])
  · exact kyberAesCostWitness.amortizedPerMsgCost_strictAnti 1
      (by norm_num [kyberAesCostWitness]) Nat.one_pos (by decide)

end Papers.arxiv_2601_14926
