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

public import CslibFrontier.Crypto.Computational.Encryption.Hybrid.CompositionCCA
public import CslibFrontier.Crypto.Computational.SIS.MLKEM.Asymptotic
public import CslibFrontier.Crypto.Primitives.Hash.SHA2
public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.WordSecurity
public import CslibFrontier.Crypto.Protocols.MAC.GHASH
public import Papers.arxiv_2601_14926.Defs

/-!
# End-to-End Correctness and Cryptographic Primitive Guarantees

Functional decryption correctness of the hybrid KEM + KDF + DEM end-to-end encryption protocol
(§3.1 items i–vi, Algorithmic Outline, and §4 Figs. 9, 11, 12 of `arXiv:2601.14926`), together with
formal connections to the standardized upstream primitives in `CslibFrontier`:
- NIST FIPS 203 ML-KEM-768 (CRYSTALS-Kyber-768) parameters and Module-LWE security,
- Fujisaki–Okamoto CCA2 KEM transformation,
- NIST FIPS 180-4 SHA-256 256-bit key derivation length and collision-equivalence, and
- AES-GCM GHASH delta-universal authentication hash bound.

## Main definitions

- `Papers.arxiv_2601_14926.kyber768Params`: NIST FIPS 203 ML-KEM-768 parameters.
- `Papers.arxiv_2601_14926.sha256KeyBytes`, `Papers.arxiv_2601_14926.sha256KeyBits`: FIPS 180-4
  SHA-256 32-byte / 256-bit session key derivation.

## Main results

- `Papers.arxiv_2601_14926.kdfKEM_correct`, `Papers.arxiv_2601_14926.hybridE2EE_correct`,
  `Papers.arxiv_2601_14926.e2eeDecrypt_e2eeEncrypt`: typed and asymptotic hybrid E2EE
  decryption correctness.
- `Papers.arxiv_2601_14926.kyber768_isStandard`,
  `Papers.arxiv_2601_14926.kyber768_kpke_cpaAdvantage_le`,
  `Papers.arxiv_2601_14926.kyber_kpke_indcpa_of_mlwe`,
  `Papers.arxiv_2601_14926.fo_kem_romINDCCA_of_kpke_indcpa`: ML-KEM-768 and FO-KEM guarantees.
- `Papers.arxiv_2601_14926.sha256KeyBytes_length`,
  `Papers.arxiv_2601_14926.sha256KeyBits_length`,
  `Papers.arxiv_2601_14926.sha256KeyBits_eq_iff_sha256_eq`: SHA-256 key-derivation properties.
- `Papers.arxiv_2601_14926.gcm_ghash_xor_duf`: AES-GCM GHASH authentication hash bound.
-/

public section

namespace Papers.arxiv_2601_14926

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Typed & Asymptotic Hybrid E2EE Correctness (§3.1 items i–vi) -/

/-- Applying any deterministic key-derivation function `kdf` to a correct KEM yields a correct
postprocessed KEM (§3.1 items ii–iii and vi). -/
theorem kdfKEM_correct {PK SK CT SS K : Type} {E : KEM PK SK CT SS} (kdf : SS → K)
    (hE : E.Correct) : (kdfKEM E kdf).Correct := by
  intro keys hkeys ck hck
  simp only [kdfKEM_encaps, ProbComp.eval_map, PMF.mem_support_map_iff] at hck
  obtain ⟨ck₀, hck₀, rfl⟩ := hck
  simp only [kdfKEM_decaps, hE keys hkeys ck₀ hck₀, Option.map_some]

/-- Typed end-to-end decryption correctness (§3.1, Algorithmic Outline): if the KEM and symmetric
cipher are correct and both endpoints apply the same deterministic key-derivation function `kdf`,
the recipient recovers every honestly encrypted message. -/
theorem hybridE2EE_correct {PK SK CT SS K M C : Type} {E : KEM PK SK CT SS}
    {D : Cipher K M C} (kdf : SS → K) (hE : E.Correct) (hD : D.Correct) :
    (hybridE2EE E kdf D).Correct :=
  KEM.hybrid_correct (kdfKEM_correct kdf hE) hD

/-- Word-level asymptotic end-to-end decryption correctness (§3.1, §4 Figs. 9, 11, 12): whenever
KEM decapsulation recovers every encapsulated shared secret and the KDF `F` maps supported shared
secrets into the symmetric cipher's key support, hybrid decryption recovers every honestly
encrypted `n`-bit plaintext. -/
theorem e2eeDecrypt_e2eeEncrypt (E : SymmetricCipher)
    {F : ℕ → List Bool → List Bool}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {decaps : ℕ → List Bool → List Bool → Option (List Bool)}
    {n : ℕ} {pk sk ct msg : List Bool}
    (hcorrect : ∀ kc ∈ (ProbComp.eval (encaps n pk)).support, decaps n sk kc.2 = some kc.1)
    (hsupport : ∀ kc ∈ (ProbComp.eval (encaps n pk)).support,
      F n kc.1 ∈ (ProbComp.eval (E.keyGen n)).support)
    (hmsg : msg.length = n)
    (hct : ct ∈ (ProbComp.eval (e2eeEncrypt F encaps E n pk msg)).support) :
    e2eeDecrypt F decaps E n sk ct = some msg :=
  Encryption.hybridDecrypt_postprocessed_hybridEncrypt E hcorrect hsupport hmsg hct

/-! ### Post-Quantum ML-KEM-768 (CRYSTALS-Kyber-768) & FO Transform (§1, §2, §3) -/

/-- NIST FIPS 203 ML-KEM-768 (CRYSTALS-Kyber-768) parameter set specified in §1 of
`arXiv:2601.14926` (`n = 256`, `q = 3329`, `k = 3`, `du = 10`, `dv = 4`). -/
@[expose]
def kyber768Params : MLKEM.Params := MLKEM.mlkem768

/-- NIST FIPS 203 ML-KEM-768 is a standard ML-KEM parameter set (§1). -/
theorem kyber768_isStandard : kyber768Params.IsStandard := by
  decide

/-- Explicit NIST FIPS 203 parameter values for CRYSTALS-Kyber-768 / ML-KEM-768: ring dimension
`n = 256`, modulus `q = 3329`, module rank `k = 3`, and compression widths `d_u = 10`, `d_v = 4`. -/
theorem kyber768_params_spec :
    kyber768Params.n = 256 ∧ kyber768Params.q = 3329 ∧ kyber768Params.k = 3 ∧
      kyber768Params.du = 10 ∧ kyber768Params.dv = 4 := by
  decide

local instance instNeZeroKyber768Q : NeZero kyber768Params.q := ⟨by decide⟩

/-- Concrete two-stage IND-CPA advantage bound for the ML-KEM-768 K-PKE core from decision
Module-LWE (`Cslib.Crypto.MLKEM.cpaAdvantage_le`). -/
theorem kyber768_kpke_cpaAdvantage_le {σ : Type} (A : MLKEM.CpaAdversary kyber768Params σ) :
    (MLKEM.toExplicitCoinPKE kyber768Params).cpaAdvantage A ≤
      (ModuleLWE.advantage
          (ProbComp.eval (MLKEM.sampleVecCBD kyber768Params.k kyber768Params.n
            kyber768Params.q kyber768Params.η₁))
          (ProbComp.eval (MLKEM.sampleVecCBD kyber768Params.k kyber768Params.n
            kyber768Params.q kyber768Params.η₁))
          (MLKEM.mlweKeyReduction kyber768Params A false) +
        ModuleLWE.advantage
          (ProbComp.eval (MLKEM.sampleVecCBD kyber768Params.k kyber768Params.n
            kyber768Params.q kyber768Params.η₁))
          (ProbComp.eval (MLKEM.sampleVecCBD (kyber768Params.k + 1) kyber768Params.n
            kyber768Params.q kyber768Params.η₂))
          (MLKEM.mlweReduction kyber768Params A false)) +
      (ModuleLWE.advantage
          (ProbComp.eval (MLKEM.sampleVecCBD kyber768Params.k kyber768Params.n
            kyber768Params.q kyber768Params.η₁))
          (ProbComp.eval (MLKEM.sampleVecCBD kyber768Params.k kyber768Params.n
            kyber768Params.q kyber768Params.η₁))
          (MLKEM.mlweKeyReduction kyber768Params A true) +
        ModuleLWE.advantage
          (ProbComp.eval (MLKEM.sampleVecCBD kyber768Params.k kyber768Params.n
            kyber768Params.q kyber768Params.η₁))
          (ProbComp.eval (MLKEM.sampleVecCBD (kyber768Params.k + 1) kyber768Params.n
            kyber768Params.q kyber768Params.η₂))
          (MLKEM.mlweReduction kyber768Params A true)) :=
  MLKEM.cpaAdvantage_le kyber768Params A

/-- Asymptotic IND-CPA security of the ML-KEM K-PKE core with ideal coin expansion from decision
Module-LWE (`Cslib.Crypto.MLKEM.indCPA_kpkeIdealCoins_of_decisionModuleLWEWith`). -/
theorem kyber_kpke_indcpa_of_mlwe {P : ℕ → MLKEM.Params} [∀ κ, NeZero (P κ).q]
    (hP : ComputableInPolyTime P encUnary MLKEM.encParams)
    (hkey : DecisionModuleLWEWith (fun κ => (P κ).k) (fun κ => (P κ).k) (fun κ => (P κ).n)
      (fun κ => (P κ).q) (fun κ => MLKEM.cbdLaw (P κ).k (P κ).n (P κ).q (P κ).η₁)
      (fun κ => MLKEM.cbdLaw (P κ).k (P κ).n (P κ).q (P κ).η₁))
    (hct : DecisionModuleLWEWith (fun κ => (P κ).k + 1) (fun κ => (P κ).k) (fun κ => (P κ).n)
      (fun κ => (P κ).q) (fun κ => MLKEM.cbdLaw (P κ).k (P κ).n (P κ).q (P κ).η₁)
      (fun κ => MLKEM.cbdLaw ((P κ).k + 1) (P κ).n (P κ).q (P κ).η₂)) :
    (MLKEM.kpke P).INDCPA :=
  MLKEM.indCPA_kpkeIdealCoins_of_decisionModuleLWEWith hP hkey hct

/-- Fujisaki–Okamoto CCA2 KEM transformation: an efficient, negligibly-failing IND-CPA PKE family
with super-logarithmic message length yields a random-oracle IND-CCA2 implicit-rejection KEM
(`Cslib.Crypto.Protocols.FujisakiOkamoto.WordPKE.INDCPA.romINDCCA`). -/
theorem fo_kem_romINDCCA_of_kpke_indcpa
    {P : Protocols.FujisakiOkamoto.WordPKE} {keyLen : ℕ → ℕ}
    (hcpa : P.INDCPA) (hP : P.IsEfficient)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hfit : P.CiphertextFits) {δ : ℕ → ℝ≥0} (hδ : P.DeltaCorrect δ) (hδneg : Negligible δ)
    (hmsg : Negligible fun n => ((2 : ℝ≥0) ^ P.msgLen n)⁻¹) :
    P.ROMINDCCA keyLen :=
  hcpa.romINDCCA hP hkeyLen hfit hδ hδneg hmsg

/-! ### SHA-256 256-Bit Key Derivation & AES-GCM GHASH Guarantees (§2, §3.1) -/

/-- Deterministic 32-byte (256-bit) session key derivation using NIST FIPS 180-4 SHA-256
(§2, §3.1 item iii). -/
@[expose]
def sha256KeyBytes (sharedSecret : List Byte) : List Byte :=
  SHA2.sha256Bytes sharedSecret

/-- Big-endian 256-bit key representation of `sha256KeyBytes` for bit-string ciphers. -/
@[expose]
def sha256KeyBits (sharedSecret : List Byte) : List Bool :=
  bytesToBitsBE (sha256KeyBytes sharedSecret)

/-- SHA-256 key derivation always produces a uniform-length 32-byte output (§2, §3.1 item iii). -/
@[simp]
theorem sha256KeyBytes_length (sharedSecret : List Byte) :
    (sha256KeyBytes sharedSecret).length = 32 := by
  rw [sha256KeyBytes, SHA2.sha256Bytes_eq_toList, FixedBytes.length_toList]

/-- SHA-256 key derivation always produces a 256-bit AES-256 session key (§2, §3.1 item iii). -/
@[simp]
theorem sha256KeyBits_length (sharedSecret : List Byte) :
    (sha256KeyBits sharedSecret).length = 256 := by
  rw [sha256KeyBits, length_bytesToBitsBE, sha256KeyBytes_length]

/-- Two shared secrets yield identical 256-bit derived session keys if and only if their FIPS 180-4
SHA-256 digests coincide (§2, §3.1: any altered shared secret yields a distinct session key unless
it produces a SHA-256 collision). -/
theorem sha256KeyBits_eq_iff_sha256_eq (ss₁ ss₂ : List Byte) :
    sha256KeyBits ss₁ = sha256KeyBits ss₂ ↔ SHA2.sha256 ss₁ = SHA2.sha256 ss₂ := by
  constructor
  · intro h
    have hlen : (sha256KeyBytes ss₁).length = (sha256KeyBytes ss₂).length := by
      simp only [sha256KeyBytes_length]
    have hbytes : sha256KeyBytes ss₁ = sha256KeyBytes ss₂ := by
      rw [sha256KeyBits, sha256KeyBits] at h
      rcases lt_trichotomy (sha256KeyBytes ss₁) (sha256KeyBytes ss₂) with hlt | heq | hgt
      · exfalso
        have hbitlt := (bytesToBitsBE_lt_iff_lt hlen).mpr hlt
        exact lt_irrefl _ (h ▸ hbitlt)
      · exact heq
      · exfalso
        have hbitgt := (bytesToBitsBE_lt_iff_lt hlen.symm).mpr hgt
        exact lt_irrefl _ (h ▸ hbitgt)
    rw [sha256KeyBytes, sha256KeyBytes, SHA2.sha256Bytes_eq_toList,
      SHA2.sha256Bytes_eq_toList] at hbytes
    funext i
    have hget := congrArg (fun l => l[i.val]?) hbytes
    simpa only [FixedBytes.toList, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq]
      using hget
  · intro h
    simp only [sha256KeyBits, sha256KeyBytes, SHA2.sha256Bytes_eq_toList, h]

/-- AES-GCM GHASH authentication component guarantee: with GCM's 128-bit padding and length block,
GHASH is an `ℓ / 2 ^ 128`-XOR-delta-universal hash family
(`Cslib.Crypto.isDeltaUniversalHash_ghashBits_gcmHashInput`). -/
theorem gcm_ghash_xor_duf {F : Type*} [Field F] {ℓ : ℕ}
    (e : F ≃+ Cslib.BitString 128) {X : Type*}
    (d c : X → List Bool) (hinj : ∀ x x', d x = d x' → c x = c x' → x = x')
    (hd : ∀ x, (d x).length < 2 ^ 64) (hc : ∀ x, (c x).length < 2 ^ 64)
    (hlen : ∀ x, (gcmHashInput (d x) (c x)).length ≤ ℓ) :
    IsDeltaUniversalHash (PMF.uniformOfFintype (Cslib.BitString 128))
      (fun k x => ghashBits e k (gcmHashInput (d x) (c x))) (ℓ / 2 ^ 128) :=
  isDeltaUniversalHash_ghashBits_gcmHashInput e d c hinj hd hc hlen

end Papers.arxiv_2601_14926
