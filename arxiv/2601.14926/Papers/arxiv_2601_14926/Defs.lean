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

public import CslibFrontier.Crypto.Computational.Encryption.Authenticated
public import CslibFrontier.Crypto.Computational.Encryption.Hybrid.CCA
public import CslibFrontier.Crypto.Computational.Encryption.KEMDEM
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime

/-!
# Hybrid Post-Quantum End-to-End Encryption: Core Protocol Definitions

Core typed and asymptotic word-level protocol definitions for *On Implementing Hybrid Post-Quantum
End-to-End Encryption* (`arXiv:2601.14926`) by Aditi Gandhi, Aakankshya Das, and Aswani Kumar
Cherukuri, together with abstraction-preserving semantic API and complexity certificates.

## Main definitions

- `Papers.arxiv_2601_14926.kdfKEM`, `Papers.arxiv_2601_14926.hybridE2EE`: typed KEM+KDF+DEM
  hybrid public-key end-to-end encryption on `Cslib.Crypto.KEM` and `Cslib.Crypto.Cipher`.
- `Papers.arxiv_2601_14926.kdfEncaps`, `Papers.arxiv_2601_14926.kdfDecaps`,
  `Papers.arxiv_2601_14926.e2eeEncrypt`, `Papers.arxiv_2601_14926.e2eeDecrypt`,
  `Papers.arxiv_2601_14926.secParamLenValid`, `Papers.arxiv_2601_14926.KEMINDCCA`:
  word-level asymptotic hybrid E2EE scheme on `Cslib.Crypto.SymmetricCipher` and
  `Cslib.Crypto.Encryption`.

## Main results

- Semantic evaluation, support, and complexity certificates (`hybridE2EE_encrypt`, `eval_kdfEncaps`,
  `kdfDecaps_eq_some_of_eq`, `secParamLenValid_of_length`, `isPPTOn_kdfEncaps`,
  `computableInPolyTime_kdfDecaps`, `computableInPolyTime_secParamLenValid`).
-/

public section

namespace Papers.arxiv_2601_14926

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Typed KEM + KDF + DEM Hybrid E2EE Construction (§3.1, Algorithmic Outline) -/

section TypedHybrid

variable {PK SK CT SS K M C : Type}

/-- Composing a key encapsulation mechanism `E` with a deterministic key-derivation function
`kdf : SS → K` (§3.1 items ii–iii, SHA-256 session key derivation from Kyber shared secret). -/
@[expose, simps]
def kdfKEM (E : KEM PK SK CT SS) (kdf : SS → K) : KEM PK SK CT K where
  keyGen := E.keyGen
  encaps pk := (fun ck => (ck.1, kdf ck.2)) <$> E.encaps pk
  decaps sk ct := (E.decaps sk ct).map kdf

/-- The typed hybrid end-to-end encryption scheme (§3.1 items i–vi): encapsulate a shared secret
with `E`, derive a symmetric session key with `kdf`, and encrypt/decrypt payloads with `D`. -/
@[expose]
def hybridE2EE (E : KEM PK SK CT SS) (kdf : SS → K) (D : Cipher K M C) :
    PKE PK SK M (CT × C) :=
  (kdfKEM E kdf).hybrid D

/-- Projection equation relating `hybridE2EE` to `KEM.hybrid` of `kdfKEM`. -/
theorem hybridE2EE_eq_hybrid (E : KEM PK SK CT SS) (kdf : SS → K) (D : Cipher K M C) :
    hybridE2EE E kdf D = (kdfKEM E kdf).hybrid D := rfl

/-- Key generation of `hybridE2EE` is the KEM key generation. -/
@[simp]
theorem hybridE2EE_keyGen (E : KEM PK SK CT SS) (kdf : SS → K) (D : Cipher K M C) :
    (hybridE2EE E kdf D).keyGen = E.keyGen := rfl

/-- Encryption law of `hybridE2EE`: encapsulate `(ctK, ss) ← E.encaps pk`, derive `kdf ss`,
and encrypt `m` with `D`. -/
theorem eval_hybridE2EE_encrypt (E : KEM PK SK CT SS) (kdf : SS → K) (D : Cipher K M C)
    (pk : PK) (m : M) :
    ProbComp.eval ((hybridE2EE E kdf D).encrypt pk m) =
      (ProbComp.eval (E.encaps pk)).bind fun ck =>
        (ProbComp.eval (D.encrypt (kdf ck.2) m)).map fun c => (ck.1, c) := by
  simp only [hybridE2EE, KEM.hybrid, kdfKEM, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_pure, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

/-- Decryption of `hybridE2EE` decapsulates the shared secret, applies `kdf`, and decrypts. -/
@[simp]
theorem hybridE2EE_decrypt (E : KEM PK SK CT SS) (kdf : SS → K) (D : Cipher K M C)
    (sk : SK) (ct : CT × C) :
    (hybridE2EE E kdf D).decrypt sk ct =
      ((E.decaps sk ct.1).map kdf).bind fun k => D.decrypt k ct.2 := rfl

end TypedHybrid

/-! ### Asymptotic Word-Level Hybrid E2EE Scheme (§1, §3.1) -/

section WordHybrid

/-- Word-level KEM encapsulation postprocessed by a deterministic key-derivation function `F`
(returning `(derivedKey, kemCiphertext)` in the `Cslib.Crypto.Encryption` convention). -/
@[expose]
def kdfEncaps (F : ℕ → List Bool → List Bool)
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)) :
    ℕ → List Bool → ProbComp (List Bool × List Bool) :=
  fun n pk => (fun kc => (F n kc.1, kc.2)) <$> encaps n pk

/-- Word-level KEM decapsulation postprocessed by a deterministic key-derivation function `F`. -/
@[expose]
def kdfDecaps (F : ℕ → List Bool → List Bool)
    (decaps : ℕ → List Bool → List Bool → Option (List Bool)) :
    ℕ → List Bool → List Bool → Option (List Bool) :=
  fun n sk ct => (decaps n sk ct).map (F n)

/-- Word-level hybrid E2EE encryption composing a KEM encapsulation algorithm, key derivation `F`,
and a symmetric cipher `E` (§3.1, sender side). -/
@[expose]
def e2eeEncrypt (F : ℕ → List Bool → List Bool)
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)) (E : SymmetricCipher) :
    ℕ → List Bool → List Bool → ProbComp (List Bool) :=
  Encryption.hybridEncrypt (kdfEncaps F encaps) E.encrypt

/-- Word-level hybrid E2EE decryption composing a KEM decapsulation algorithm, key derivation `F`,
and a symmetric cipher `E` (§3.1, receiver side). -/
@[expose]
def e2eeDecrypt (F : ℕ → List Bool → List Bool)
    (decaps : ℕ → List Bool → List Bool → Option (List Bool)) (E : SymmetricCipher) :
    ℕ → List Bool → List Bool → Option (List Bool) :=
  Encryption.hybridDecrypt (kdfDecaps F decaps) E.decrypt

/-- Admissibility predicate requiring both challenge messages to have length equal to the security
parameter `n`, matching `SymmetricCipher` and `Cslib.Crypto.Encryption.hybrid_indcca2On`. -/
@[expose]
def secParamLenValid : ℕ → List Bool → List Bool → List Bool → Bool :=
  fun n _ m0 m1 => (m0.length == n) && (m1.length == n)

/-- Adaptive chosen-ciphertext indistinguishability (`IND-CCA2`) for a word-level KEM family in
the `CslibFrontier` adaptive decapsulation experiment (`kemCCARealGame` vs. `kemCCAIdealGame`). -/
@[expose]
def KEMINDCCA (keyLen : ℕ → ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (decaps : ℕ → List Bool → List Bool → Option (List Bool)) : Prop :=
  Game.Indistinguishable
    (fun B n => ProbComp.eval (Encryption.kemCCARealGame keyGen encaps decaps B n))
    (fun B n => ProbComp.eval (Encryption.kemCCAIdealGame keyLen keyGen encaps decaps B n))
    (IsOraclePPT encBool)

/-- Distribution law of `kdfEncaps`: pushforward of `encaps` applying `F n` to the shared secret. -/
theorem eval_kdfEncaps (F : ℕ → List Bool → List Bool)
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)) (n : ℕ) (pk : List Bool) :
    ProbComp.eval (kdfEncaps F encaps n pk) =
      (ProbComp.eval (encaps n pk)).map fun kc => (F n kc.1, kc.2) := by
  simp only [kdfEncaps, ProbComp.eval_map]

/-- Support characterization of `kdfEncaps`. -/
theorem mem_support_kdfEncaps_iff {F : ℕ → List Bool → List Bool}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)} {n : ℕ} {pk : List Bool}
    {pair : List Bool × List Bool} :
    pair ∈ (ProbComp.eval (kdfEncaps F encaps n pk)).support ↔
      ∃ kc ∈ (ProbComp.eval (encaps n pk)).support, (F n kc.1, kc.2) = pair := by
  rw [eval_kdfEncaps, PMF.mem_support_map_iff]

/-- Semantic decapsulation rule for `kdfDecaps` when underlying decapsulation succeeds. -/
theorem kdfDecaps_eq_some_of_eq {F : ℕ → List Bool → List Bool}
    {decaps : ℕ → List Bool → List Bool → Option (List Bool)} {n : ℕ} {sk ct ss : List Bool}
    (h : decaps n sk ct = some ss) :
    kdfDecaps F decaps n sk ct = some (F n ss) := by
  simp only [kdfDecaps, h, Option.map_some]

/-- Semantic admissibility characterization for `secParamLenValid`. -/
theorem secParamLenValid_of_length {n : ℕ} {pk m₀ m₁ : List Bool}
    (h₀ : m₀.length = n) (h₁ : m₁.length = n) :
    secParamLenValid n pk m₀ m₁ = true := by
  simp only [secParamLenValid, h₀, h₁, beq_self_eq_true, Bool.and_self]

/-- Polynomial-time certificate for `kdfEncaps`. -/
theorem isPPTOn_kdfEncaps {F : ℕ → List Bool → List Bool}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    (hF : ComputableInPolyTime (fun p : ℕ × List Bool => F p.1 p.2)
      (encPair encUnary encBits) encBits)
    (hencaps : IsPPTOn (encPair encUnary encBits) (encPair encBits encBits)
      (fun p => encaps p.1 p.2)) :
    IsPPTOn (encPair encUnary encBits) (encPair encBits encBits)
      (fun p => kdfEncaps F encaps p.1 p.2) := by
  ppt [kdfEncaps]

/-- Polynomial-time certificate for `kdfDecaps`. -/
theorem computableInPolyTime_kdfDecaps {F : ℕ → List Bool → List Bool}
    {decaps : ℕ → List Bool → List Bool → Option (List Bool)}
    (hF : ComputableInPolyTime (fun p : ℕ × List Bool => F p.1 p.2)
      (encPair encUnary encBits) encBits)
    (hdecaps : ComputableInPolyTime (fun ⟨n, sk, ct⟩ => decaps n sk ct)
      (encKeyedInput encBits) (encOption encBits)) :
    ComputableInPolyTime (fun ⟨n, sk, ct⟩ => kdfDecaps F decaps n sk ct)
      (encKeyedInput encBits) (encOption encBits) := by
  polytime [kdfDecaps]

/-- Polynomial-time certificate for `secParamLenValid`. -/
theorem computableInPolyTime_secParamLenValid :
    ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => secParamLenValid n pk m₀ m₁)
      (Encryption.encChallengePairInput encBits) encBool := by
  polytime [secParamLenValid]

end WordHybrid

end Papers.arxiv_2601_14926
