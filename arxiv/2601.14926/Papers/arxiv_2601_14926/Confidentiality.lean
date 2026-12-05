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
public import Papers.arxiv_2601_14926.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Crypto.Computational.Encryption.CCA.Malleability
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith

/-!
# Confidentiality, IND-CCA2 Composition, and Sharpness Counterexamples

Formalizes the confidentiality security theorems claimed in Section 1 and Section 3–4 of
`arXiv:2601.14926`, together with two exact sharpness counterexamples clarifying the hypotheses
required on the key-derivation function (`SHA-256`) and symmetric encryption primitive
(`AES-256-GCM`):

1. **Typed concrete KEM+KDF+DEM reduction** (`advantage_hybridE2EE_le_two_mul`,
   `advantage_hybridE2EE_le`): hybrid IND-CPA advantage is bounded by `2 * Adv_KEM + Adv_DEM`
   whenever the KDF pushes the ideal KEM key law forward to the DEM key distribution.
2. **Asymptotic IND-CPA from IND-CPA KEM + KDF + DEM** (`kdfKEM_indcpa`,
   `hybridE2EE_indcpa_of_kem_indcpa`).
3. **Asymptotic IND-CCA2 & IND-CPA from IND-CCA2 KEM + KDF + Authenticated Encryption**
   (`ae_implies_oneTimeINDCCA`, `hybridE2EE_indcca2_of_kem_ae`, `hybridE2EE_indcpa_of_kem_ae`,
   `exists_hybridE2EE_cca_reductions`, `advantage_hybridE2EE_cca_le_ae`): composing an IND-CCA2
   KEM (e.g. CRYSTALS-Kyber), a key-distribution-preserving poly-time KDF, and an authenticated
   symmetric cipher (`INDCPA ∧ CiphertextIntegrity`, e.g. AES-256-GCM) yields full adaptive
   IND-CCA2 security (and hence IND-CPA confidentiality), with an explicit 3-term quantitative
   bound decomposing into KEM CCA, DEM 1-CPA, and DEM 1-CI advantages.
4. **Sharpness counterexamples** (logged in `README.md` `## Formalization Notes`):
   - `constKdf_hybridE2EE_advantage_eq_one`: mere determinism of `kdf` without uniformity
     breaks confidentiality with advantage `1` for every KEM, even with a perfectly secret DEM.
   - `not_hybridE2EE_indcca2_of_otp_dem`: IND-CCA2 KEM + IND-CPA-only malleable DEM (such as the
     unconditionally one-time IND-CPA word one-time pad) fails hybrid IND-CCA2 for every correct
     KEM, proving why AES-GCM's ciphertext integrity is mathematically essential for active CCA2
     security.

## Main results

- `Papers.arxiv_2601_14926.advantage_hybridE2EE_le_two_mul`
- `Papers.arxiv_2601_14926.kdfKEM_indcpa`
- `Papers.arxiv_2601_14926.hybridE2EE_indcpa_of_kem_indcpa`
- `Papers.arxiv_2601_14926.ae_implies_oneTimeINDCCA`
- `Papers.arxiv_2601_14926.hybridE2EE_indcca2_of_kem_ae`
- `Papers.arxiv_2601_14926.hybridE2EE_indcpa_of_kem_ae`
- `Papers.arxiv_2601_14926.advantage_hybridE2EE_cca_le_ae`
- `Papers.arxiv_2601_14926.constKdf_hybridE2EE_advantage_eq_one`
- `Papers.arxiv_2601_14926.not_hybridE2EE_indcca2_of_otp_dem`
-/

public section

namespace Papers.arxiv_2601_14926

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Typed Concrete KEM + KDF + DEM Reduction -/

section TypedReduction

variable {PK SK CT SS K M C σ : Type}

/-- Pullback of a KEM distinguisher along a deterministic key-derivation function `kdf : SS → K`:
given a raw KEM challenge `(pk, ct, ss)`, apply `kdf` to `ss` and forward to `B`. -/
@[expose]
def kdfKEMDistinguisher (kdf : SS → K) (B : KEM.Challenge PK CT K → ProbComp Bool)
    (ch : KEM.Challenge PK CT SS) : ProbComp Bool :=
  B ⟨ch.pk, ch.ct, kdf ch.key⟩

/-- In the real world (`b = false`), the CPA experiment of `kdfKEM E kdf` against `B` has the
exact same output law as `E`'s CPA experiment against `kdfKEMDistinguisher kdf B`. -/
theorem eval_cpaExperiment_kdfKEM_false (E : KEM PK SK CT SS) (kdf : SS → K)
    (sampleSS : ProbComp SS) (sampleKey : ProbComp K)
    (B : KEM.Challenge PK CT K → ProbComp Bool) :
    ProbComp.eval ((kdfKEM E kdf).cpaExperiment sampleKey B false) =
      ProbComp.eval (E.cpaExperiment sampleSS (kdfKEMDistinguisher kdf B) false) := by
  simp only [KEM.cpaExperiment, kdfKEM_keyGen, kdfKEM_encaps, kdfKEMDistinguisher,
    Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
    PMF.bind_map, PMF.pure_bind, Function.comp_def]

/-- In the ideal world (`b = true`), whenever `kdf` pushes `sampleSS` forward to `sampleKey`,
the CPA experiment of `kdfKEM E kdf` against `B` has the exact same output law as `E`'s CPA
experiment against `kdfKEMDistinguisher kdf B`. -/
theorem eval_cpaExperiment_kdfKEM_true (E : KEM PK SK CT SS) (kdf : SS → K)
    (sampleSS : ProbComp SS) (sampleKey : ProbComp K)
    (hlaw : (ProbComp.eval sampleSS).map kdf = ProbComp.eval sampleKey)
    (B : KEM.Challenge PK CT K → ProbComp Bool) :
    ProbComp.eval ((kdfKEM E kdf).cpaExperiment sampleKey B true) =
      ProbComp.eval (E.cpaExperiment sampleSS (kdfKEMDistinguisher kdf B) true) := by
  simp only [KEM.cpaExperiment, kdfKEM_keyGen, kdfKEM_encaps, kdfKEMDistinguisher, ↓reduceIte,
    ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map, ← hlaw, Function.comp_def]

/-- **Concrete single-distinguisher confidentiality bound for typed hybrid E2EE**: when `kdf`
maps the ideal KEM shared-secret law `sampleSS` to the DEM key law `sampleKey`, the IND-CPA
advantage of `hybridE2EE E kdf D` against any two-stage adversary `A` is at most twice the KEM
advantage of `kdfKEMDistinguisher kdf (KEM.hybridHiddenBitDistinguisher D valid A)` plus the
one-time symmetric advantage of `KEM.hybridCipherAdversary (kdfKEM E kdf) A`. -/
theorem advantage_hybridE2EE_le_two_mul (E : KEM PK SK CT SS) (kdf : SS → K)
    (sampleSS : ProbComp SS) (sampleKey : ProbComp K)
    (hlaw : (ProbComp.eval sampleSS).map kdf = ProbComp.eval sampleKey)
    (D : Cipher K M C) (valid : M → M → Bool)
    (A : TwoStage PK (MessagePair M) (CT × C) Bool σ) :
    Experiment.advantage ((hybridE2EE E kdf D).cpaExperiment (fun _ => valid) A false)
        ((hybridE2EE E kdf D).cpaExperiment (fun _ => valid) A true) ≤
      2 * Experiment.advantage
          (E.cpaExperiment sampleSS
            (kdfKEMDistinguisher kdf (KEM.hybridHiddenBitDistinguisher D valid A)) false)
          (E.cpaExperiment sampleSS
            (kdfKEMDistinguisher kdf (KEM.hybridHiddenBitDistinguisher D valid A)) true) +
        Experiment.advantage
          (D.oneTimeExperiment sampleKey valid (KEM.hybridCipherAdversary (kdfKEM E kdf) A) false)
          (D.oneTimeExperiment sampleKey valid (KEM.hybridCipherAdversary (kdfKEM E kdf) A)
            true) := by
  have h := KEM.advantage_hybrid_le_two_mul (kdfKEM E kdf) sampleKey D valid A
  simpa only [hybridE2EE_eq_hybrid, Experiment.advantage,
    eval_cpaExperiment_kdfKEM_false E kdf sampleSS sampleKey,
    eval_cpaExperiment_kdfKEM_true E kdf sampleSS sampleKey hlaw] using h

/-- **Concrete two-distinguisher confidentiality bound for typed hybrid E2EE**. -/
theorem advantage_hybridE2EE_le (E : KEM PK SK CT SS) (kdf : SS → K)
    (sampleSS : ProbComp SS) (sampleKey : ProbComp K)
    (hlaw : (ProbComp.eval sampleSS).map kdf = ProbComp.eval sampleKey)
    (D : Cipher K M C) (valid : M → M → Bool)
    (A : TwoStage PK (MessagePair M) (CT × C) Bool σ) :
    Experiment.advantage ((hybridE2EE E kdf D).cpaExperiment (fun _ => valid) A false)
        ((hybridE2EE E kdf D).cpaExperiment (fun _ => valid) A true) ≤
      Experiment.advantage
          (E.cpaExperiment sampleSS
            (kdfKEMDistinguisher kdf (KEM.hybridDistinguisher D valid A false)) false)
          (E.cpaExperiment sampleSS
            (kdfKEMDistinguisher kdf (KEM.hybridDistinguisher D valid A false)) true) +
        Experiment.advantage
          (E.cpaExperiment sampleSS
            (kdfKEMDistinguisher kdf (KEM.hybridDistinguisher D valid A true)) false)
          (E.cpaExperiment sampleSS
            (kdfKEMDistinguisher kdf (KEM.hybridDistinguisher D valid A true)) true) +
        Experiment.advantage
          (D.oneTimeExperiment sampleKey valid (KEM.hybridCipherAdversary (kdfKEM E kdf) A) false)
          (D.oneTimeExperiment sampleKey valid (KEM.hybridCipherAdversary (kdfKEM E kdf) A)
            true) := by
  have h := KEM.advantage_hybrid_le (kdfKEM E kdf) sampleKey D valid A
  simpa only [hybridE2EE_eq_hybrid, Experiment.advantage,
    eval_cpaExperiment_kdfKEM_false E kdf sampleSS sampleKey,
    eval_cpaExperiment_kdfKEM_true E kdf sampleSS sampleKey hlaw] using h

end TypedReduction

/-! ### Asymptotic IND-CPA Composition with KDF -/

section AsymptoticCPA

/-- Pullback of a word-level KEM distinguisher along a deterministic key-derivation function `F`:
unpack `(pk, (k, ct))`, apply `F n` to `k`, and repack into `encKEMChallenge`. -/
@[expose]
def kdfWordDistinguisher (F : ℕ → List Bool → List Bool) (D : Distinguisher) : Distinguisher :=
  fun n input =>
    D n (Encryption.encKEMChallenge
      (unframe input, (F n (unframe (dropFrame input)), dropFrame (dropFrame input))))

private theorem isPPT_kdfWordDistinguisher {F : ℕ → List Bool → List Bool}
    (hF : ComputableInPolyTime (fun p : ℕ × List Bool => F p.1 p.2)
      (encPair encUnary encBits) encBits)
    {D : Distinguisher} (hD : IsPPT encBool D) :
    IsPPT encBool (kdfWordDistinguisher F D) := by
  ppt [kdfWordDistinguisher, Encryption.encKEMChallenge]

private theorem eval_kemRealGame_kdfEncaps (F : ℕ → List Bool → List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (D : Distinguisher) (n : ℕ) :
    ProbComp.eval (Encryption.kemRealGame keyGen (kdfEncaps F encaps) D n) =
      ProbComp.eval (Encryption.kemRealGame keyGen encaps (kdfWordDistinguisher F D) n) := by
  simp only [Encryption.kemRealGame, Encryption.kemRealGameWith, kdfWordDistinguisher,
    Encryption.encKEMChallenge, encPair_apply, encBits_apply, unframe_frame_append,
    dropFrame_frame_append, ProbComp.eval_bind, eval_kdfEncaps, PMF.bind_map,
    Function.comp_def]

private theorem eval_kemIdealGame_kdfEncaps (keyLen outKeyLen : ℕ → ℕ)
    (F : ℕ → List Bool → List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (hlaw : ∀ n, (BitString.uniformList (keyLen n)).map (F n) =
      BitString.uniformList (outKeyLen n))
    (D : Distinguisher) (n : ℕ) :
    ProbComp.eval (Encryption.kemIdealGame outKeyLen keyGen (kdfEncaps F encaps) D n) =
      ProbComp.eval
        (Encryption.kemIdealGame keyLen keyGen encaps (kdfWordDistinguisher F D) n) := by
  simp only [Encryption.kemIdealGame, Encryption.kemIdealGameWith, Encryption.kemRealGameWith,
    kdfWordDistinguisher, Encryption.encKEMChallenge, encPair_apply, encBits_apply,
    unframe_frame_append, dropFrame_frame_append, ProbComp.eval_bind, eval_kdfEncaps,
    BitString.eval_sampleList, ← hlaw n, PMF.bind_map, Function.comp_def]

/-- **KDF preservation of KEM IND-CPA security**: postprocessing an IND-CPA KEM with a
polynomial-time key-derivation function `F` that maps uniform `keyLen n`-bit shared secrets to
uniform `outKeyLen n`-bit session keys yields an IND-CPA KEM at key length `outKeyLen`. -/
theorem kdfKEM_indcpa {keyLen outKeyLen : ℕ → ℕ} {F : ℕ → List Bool → List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    (hkem : Encryption.KEMINDCPA keyLen keyGen encaps)
    (hF : ComputableInPolyTime (fun p : ℕ × List Bool => F p.1 p.2)
      (encPair encUnary encBits) encBits)
    (hlaw : ∀ n, (BitString.uniformList (keyLen n)).map (F n) =
      BitString.uniformList (outKeyLen n)) :
    Encryption.KEMINDCPA outKeyLen keyGen (kdfEncaps F encaps) := by
  intro D hD
  have h := hkem (kdfWordDistinguisher F D) (isPPT_kdfWordDistinguisher hF hD)
  refine h.congr fun n => ?_
  dsimp only
  rw [eval_kemRealGame_kdfEncaps, eval_kemIdealGame_kdfEncaps keyLen outKeyLen F keyGen encaps hlaw]

/-- **Asymptotic IND-CPA confidentiality of hybrid E2EE** from IND-CPA KEM, uniformity-preserving
polynomial-time KDF `F`, and one-time IND-CPA symmetric DEM under any public-key-independent
polynomial-time admissibility predicate `valid`. -/
theorem hybridE2EE_indcpa_of_kem_indcpa {keyLen outKeyLen : ℕ → ℕ} {Msg : Type}
    {encMsg : Msg ↪ List Bool} {valid : ℕ → List Bool → Msg → Msg → Bool}
    {F : ℕ → List Bool → List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hkem : Encryption.KEMINDCPA keyLen keyGen encaps)
    (hdem : Encryption.DEMOneTimeKeyINDCPAOn valid encMsg outKeyLen encryptSym)
    (hF : ComputableInPolyTime (fun p : ℕ × List Bool => F p.1 p.2)
      (encPair encUnary encBits) encBits)
    (hlaw : ∀ n, (BitString.uniformList (keyLen n)).map (F n) =
      BitString.uniformList (outKeyLen n))
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (Encryption.encChallengePairInput encMsg) encBool)
    (hpk : ∀ n pk m₀ m₁, valid n pk m₀ m₁ = valid n [] m₀ m₁)
    (hkeyGen : IsPPTOn encUnary (encPair encBits encBits) keyGen)
    (hencaps : IsPPTOn (encPair encUnary encBits) (encPair encBits encBits)
      (fun p => encaps p.1 p.2))
    (hencryptSym : IsPPTOn (encKeyedInput encMsg) encBits
      (fun ⟨n, k, msg⟩ => encryptSym n k msg)) :
    Encryption.INDCPAOn valid encMsg keyGen
      (Encryption.hybridEncrypt (kdfEncaps F encaps) encryptSym) :=
  (kdfKEM_indcpa hkem hF hlaw).hybrid_indcpaOn hdem hvalid hpk hkeyGen
    (isPPTOn_kdfEncaps hF hencaps) hencryptSym

end AsymptoticCPA

/-! ### Asymptotic IND-CCA2 & IND-CPA from IND-CCA2 KEM + KDF + Authenticated Encryption (§1) -/

section AsymptoticCCA2

/-- Authenticated symmetric encryption (`INDCPA ∧ CiphertextIntegrity`, e.g. AES-256-GCM) implies
one-time adaptive chosen-ciphertext security (`OneTimeINDCCA`). -/
theorem ae_implies_oneTimeINDCCA {E : SymmetricCipher} (hAE : E.AuthenticatedEncryption) :
    E.OneTimeINDCCA :=
  hAE.oneTimeAuthenticatedEncryption.oneTimeINDCCA

/-- **Headline Hybrid E2EE IND-CCA2 Theorem (§1)**: combining an adaptive IND-CCA2 KEM (e.g.
CRYSTALS-Kyber / ML-KEM-768), a polynomial-time KDF `F` whose pushforward of uniform KEM keys
matches `E.keyGen`, and an authenticated symmetric cipher `E` (`E.AuthenticatedEncryption`, e.g.
AES-256-GCM) yields adaptive IND-CCA2 security for the hybrid end-to-end encryption scheme. -/
theorem hybridE2EE_indcca2_of_kem_ae (E : SymmetricCipher)
    {keyLen : ℕ → ℕ} {F : ℕ → List Bool → List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {decaps : ℕ → List Bool → List Bool → Option (List Bool)}
    (hkem : KEMINDCCA keyLen keyGen encaps decaps)
    (hAE : E.AuthenticatedEncryption)
    (hkeyGen : IsPPTOn encUnary (encPair encBits encBits) keyGen)
    (hencaps : IsPPTOn (encPair encUnary encBits) (encPair encBits encBits)
      (fun p => encaps p.1 p.2))
    (hdecaps : ComputableInPolyTime (fun ⟨n, sk, ct⟩ => decaps n sk ct)
      (encKeyedInput encBits) (encOption encBits))
    (hF : ComputableInPolyTime (fun p : ℕ × List Bool => F p.1 p.2)
      (encPair encUnary encBits) encBits)
    (hlaw : ∀ n, (BitString.uniformList (keyLen n)).map (F n) = ProbComp.eval (E.keyGen n))
    (hcorrect : ∀ n keys, keys ∈ (ProbComp.eval (keyGen n)).support →
      ∀ kc ∈ (ProbComp.eval (encaps n keys.1)).support, decaps n keys.2 kc.2 = some kc.1) :
    Encryption.INDCCA2On secParamLenValid encBits encBits keyGen
      (e2eeEncrypt F encaps E) (e2eeDecrypt F decaps E) :=
  Encryption.hybrid_indcca2On E hkem (ae_implies_oneTimeINDCCA hAE) hkeyGen hencaps hdecaps hF
    hlaw hcorrect

/-- **Hybrid E2EE IND-CPA Confidentiality Corollary (§1)**: under the same IND-CCA2 KEM, KDF,
and authenticated symmetric encryption assumptions, the hybrid E2EE scheme is IND-CPA secure. -/
theorem hybridE2EE_indcpa_of_kem_ae (E : SymmetricCipher)
    {keyLen : ℕ → ℕ} {F : ℕ → List Bool → List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {decaps : ℕ → List Bool → List Bool → Option (List Bool)}
    (hkem : KEMINDCCA keyLen keyGen encaps decaps)
    (hAE : E.AuthenticatedEncryption)
    (hkeyGen : IsPPTOn encUnary (encPair encBits encBits) keyGen)
    (hencaps : IsPPTOn (encPair encUnary encBits) (encPair encBits encBits)
      (fun p => encaps p.1 p.2))
    (hdecaps : ComputableInPolyTime (fun ⟨n, sk, ct⟩ => decaps n sk ct)
      (encKeyedInput encBits) (encOption encBits))
    (hF : ComputableInPolyTime (fun p : ℕ × List Bool => F p.1 p.2)
      (encPair encUnary encBits) encBits)
    (hlaw : ∀ n, (BitString.uniformList (keyLen n)).map (F n) = ProbComp.eval (E.keyGen n))
    (hcorrect : ∀ n keys, keys ∈ (ProbComp.eval (keyGen n)).support →
      ∀ kc ∈ (ProbComp.eval (encaps n keys.1)).support, decaps n keys.2 kc.2 = some kc.1) :
    Encryption.INDCPAOn secParamLenValid encBits keyGen (e2eeEncrypt F encaps E) :=
  (hybridE2EE_indcca2_of_kem_ae E hkem hAE hkeyGen hencaps hdecaps hF hlaw hcorrect).indcpaOn

/-- Existence of native oracle-PPT KEM CCA and one-time symmetric CCA reductions for every PPT
CCA2 adversary against the hybrid E2EE scheme. -/
theorem exists_hybridE2EE_cca_reductions (E : SymmetricCipher)
    {keyLen : ℕ → ℕ} {F : ℕ → List Bool → List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {decaps : ℕ → List Bool → List Bool → Option (List Bool)}
    (hkeyGen : IsPPTOn encUnary (encPair encBits encBits) keyGen)
    (hencaps : IsPPTOn (encPair encUnary encBits) (encPair encBits encBits)
      (fun p => encaps p.1 p.2))
    (hdecaps : ComputableInPolyTime (fun ⟨n, sk, ct⟩ => decaps n sk ct)
      (encKeyedInput encBits) (encOption encBits))
    (hF : ComputableInPolyTime (fun p : ℕ × List Bool => F p.1 p.2)
      (encPair encUnary encBits) encBits)
    (hlaw : ∀ n, (BitString.uniformList (keyLen n)).map (F n) = ProbComp.eval (E.keyGen n))
    (hcorrect : ∀ n keys, keys ∈ (ProbComp.eval (keyGen n)).support →
      ∀ kc ∈ (ProbComp.eval (encaps n keys.1)).support, decaps n keys.2 kc.2 = some kc.1)
    (adversary : Encryption.WordCCA2Adversary) (hA : adversary.IsPPT) :
    Nonempty (Encryption.HybridCCAReductions E keyLen F keyGen encaps decaps adversary) :=
  Encryption.exists_hybridCCA_reductions E hkeyGen hencaps hdecaps hF hlaw hcorrect adversary hA

/-- **Explicit three-term quantitative CCA2 bound for hybrid E2EE**: decomposing the one-time
symmetric CCA leg via `SymmetricCipher.advantage_ccaOneTimeGame_le_two_mul` bounds the hybrid
E2EE CCA2 advantage explicitly by `2 * Adv_KEM_CCA + Adv_DEM_1CPA + 2 * dyadicSize(Qd - 1) *
Adv_DEM_1CI`. -/
theorem advantage_hybridE2EE_cca_le_ae (E : SymmetricCipher)
    {keyLen : ℕ → ℕ} {F : ℕ → List Bool → List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {decaps : ℕ → List Bool → List Bool → Option (List Bool)}
    {adversary : Encryption.WordCCA2Adversary}
    (red : Encryption.HybridCCAReductions E keyLen F keyGen encaps decaps adversary)
    (ctBound Qd : ℕ → ℕ) (n : ℕ)
    (hq : SymmetricCipher.IsDecryptionQueryBounded (red.dem n []) (Qd n))
    (hctBound : E.CiphertextLengthLE n (ctBound n)) :
    (Game.advantage
        (ProbComp.eval (Encryption.cca2GameOn secParamLenValid encBits keyGen
          (e2eeEncrypt F encaps E) (e2eeDecrypt F decaps E) adversary false n))
        (ProbComp.eval (Encryption.cca2GameOn secParamLenValid encBits keyGen
          (e2eeEncrypt F encaps E) (e2eeDecrypt F decaps E) adversary true n)) : ℝ) ≤
      2 * (Game.advantage
            (ProbComp.eval (Encryption.kemCCARealGame keyGen encaps decaps red.kem n))
            (ProbComp.eval (Encryption.kemCCAIdealGame keyLen keyGen encaps decaps red.kem n)) :
            ℝ) +
        (Game.advantage
          (ProbComp.eval
            (E.cpaOneTimeGame (SymmetricCipher.ccaToCPAAdversary ctBound red.dem) false n))
          (ProbComp.eval
            (E.cpaOneTimeGame (SymmetricCipher.ccaToCPAAdversary ctBound red.dem) true n)) : ℝ) +
        2 * (dyadicSize (Qd n - 1) : ℝ) *
          (Game.succProbability
            (ProbComp.eval (E.ciOneTimeGame
              (SymmetricCipher.ccaToCIHiddenBitAdversary ctBound Qd red.dem) n)) : ℝ) := by
  have h1 : (Game.advantage
      (ProbComp.eval (Encryption.cca2GameOn secParamLenValid encBits keyGen
        (e2eeEncrypt F encaps E) (e2eeDecrypt F decaps E) adversary false n))
      (ProbComp.eval (Encryption.cca2GameOn secParamLenValid encBits keyGen
        (e2eeEncrypt F encaps E) (e2eeDecrypt F decaps E) adversary true n)) : ℝ) ≤
      2 * (Game.advantage
            (ProbComp.eval (Encryption.kemCCARealGame keyGen encaps decaps red.kem n))
            (ProbComp.eval (Encryption.kemCCAIdealGame keyLen keyGen encaps decaps red.kem n)) :
            ℝ) +
        (Game.advantage
          (ProbComp.eval (E.ccaOneTimeGame red.dem false n))
          (ProbComp.eval (E.ccaOneTimeGame red.dem true n)) : ℝ) := by
    exact_mod_cast red.advantage_le n
  have h2 := E.advantage_ccaOneTimeGame_le_two_mul ctBound Qd red.dem n hq hctBound
  linarith

end AsymptoticCCA2

/-! ### Sharpness Counterexamples (Necessity of KDF Uniformity & DEM Integrity) -/

section SharpnessCounterexamples

/-- One-bit XOR one-time pad symmetric cipher, used as a perfectly secret DEM in sharpness
counterexamples. -/
@[expose, simps]
def boolOTPCipher : Cipher Bool Bool Bool where
  encrypt k m := pure (xor k m)
  decrypt k c := some (xor k c)

/-- `boolOTPCipher` is perfectly correct. -/
theorem boolOTPCipher_correct : boolOTPCipher.Correct := by
  intro k m c hc
  simp only [boolOTPCipher_encrypt, ProbComp.eval_pure, PMF.support_pure,
    Set.mem_singleton_iff] at hc
  subst hc
  cases k <;> cases m <;> rfl

/-- Under a uniform 1-bit key, `boolOTPCipher` has exact one-time advantage `0` against every
two-stage adversary (perfect secrecy). -/
theorem boolOTPCipher_perfect_secrecy {σ : Type} (valid : Bool → Bool → Bool)
    (A : TwoStage Unit (MessagePair Bool) Bool Bool σ) :
    Experiment.advantage
      (boolOTPCipher.oneTimeExperiment (ProbComp.uniform Bool) valid A false)
      (boolOTPCipher.oneTimeExperiment (ProbComp.uniform Bool) valid A true) = 0 := by
  have heval :
      ProbComp.eval (boolOTPCipher.oneTimeExperiment (ProbComp.uniform Bool) valid A false) =
        ProbComp.eval (boolOTPCipher.oneTimeExperiment (ProbComp.uniform Bool) valid A true) := by
    simp only [Cipher.oneTimeExperiment, boolOTPCipher_encrypt, eval_lrExperiment,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind]
    rw [PMF.bind_comm]
    symm
    rw [PMF.bind_comm]
    refine congrArg (ProbComp.eval (A.choose ())).bind (funext fun choice => ?_)
    by_cases hv : valid choice.1.msg₀ choice.1.msg₁ = true
    · simp only [hv, ↓reduceIte]
      have hmask (m : Bool) :
          (PMF.uniformOfFintype Bool).bind
              (fun k => ProbComp.eval (A.guess choice.2 (xor k m))) =
            (PMF.uniformOfFintype Bool).bind
              (fun c => ProbComp.eval (A.guess choice.2 c)) := by
        let e : Bool ≃ Bool :=
          { toFun := fun k => xor k m
            invFun := fun k => xor k m
            left_inv := fun k => by cases k <;> cases m <;> rfl
            right_inv := fun k => by cases k <;> cases m <;> rfl }
        conv_rhs => rw [← PMF.uniformOfFintype_map_equiv e, PMF.bind_map]
        rfl
      exact (hmask choice.1.msg₁).trans (hmask choice.1.msg₀).symm
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
  simp only [Experiment.advantage, heval, Game.advantage_self]

/-- Explicit adversary breaking `hybridE2EE E (fun _ => false) boolOTPCipher` with advantage `1`:
chooses `(false, true)` and outputs the DEM ciphertext bit directly. -/
@[expose]
def constKdfAdversary (PK CT : Type) :
    TwoStage PK (MessagePair Bool) (CT × Bool) Bool Unit where
  choose _ := pure (⟨false, true⟩, ())
  guess _ ct := pure ct.2

/-- **Sharpness counterexample (necessity of KDF uniformity)**: for *every* KEM `E` (regardless
of how secure `E` is), pairing `E` with a deterministic but non-uniform constant KDF
`fun _ => false` and the perfectly secret one-time pad `boolOTPCipher` completely breaks hybrid
confidentiality (`advantage = 1`). Thus determinism of the KDF alone is insufficient; key
uniformity (`hlaw`) is mathematically necessary. -/
theorem constKdf_hybridE2EE_advantage_eq_one {PK SK CT SS : Type} (E : KEM PK SK CT SS) :
    Experiment.advantage
      ((hybridE2EE E (fun _ => false) boolOTPCipher).cpaExperiment
        (fun _ _ _ => true) (constKdfAdversary PK CT) false)
      ((hybridE2EE E (fun _ => false) boolOTPCipher).cpaExperiment
        (fun _ _ _ => true) (constKdfAdversary PK CT) true) = 1 := by
  have heval (b : Bool) :
      ProbComp.eval ((hybridE2EE E (fun _ => false) boolOTPCipher).cpaExperiment
        (fun _ _ _ => true) (constKdfAdversary PK CT) b) = PMF.pure b := by
    simp only [PKE.cpaExperiment, hybridE2EE_keyGen, eval_hybridE2EE_encrypt, boolOTPCipher,
      constKdfAdversary, eval_lrExperiment, MessagePair.select, ↓reduceIte, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, PMF.bind_map, PMF.bind_bind, Function.comp_def,
      Bool.false_xor]
    cases b <;> simp only [Bool.cond_false, Bool.cond_true, PMF.bind_const]
  simp only [Experiment.advantage, heval, Game.advantage_pure_false_left, Game.succProbability]
  simp

private def flipHybridDemWord (n : ℕ) (_ ct : List Bool) : List Bool :=
  encPair encBits encBits (unframe ct, BitString.listXor n [dropFrame ct, List.replicate n true])

private theorem computableInPolyTime_flipHybridDemWord :
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => flipHybridDemWord p.1 p.2.1 p.2.2)
      Encryption.encGuessInput encBits := by
  polytime [flipHybridDemWord]

private theorem listXor_flip_mask {n : ℕ} (k m : List Bool) (hm : m.length = n) :
    BitString.listXor n [BitString.listXor n [k, m], List.replicate n true] =
      BitString.listXor n [k, m.map (!·)] := by
  refine List.ext_getElem (by simp [BitString.listXor]) fun i hi _ => ?_
  have hin : i < n := by simpa [BitString.listXor] using hi
  have him : i < m.length := hm ▸ hin
  simp only [BitString.listXor, List.getElem_map, List.getElem_range, List.map_cons, List.map_nil,
    List.foldl_cons, List.foldl_nil, Bool.false_xor, List.getElem?_map, List.getElem?_range,
    List.getElem?_replicate, hin, ↓reduceIte, List.getElem?_eq_getElem him, Option.map_some,
    Option.getD_some]
  cases k[i]?.getD false <;> cases m[i] <;> rfl

/-- **Sharpness counterexample (necessity of DEM ciphertext integrity for hybrid IND-CCA2)**:
composing *any* correct KEM `(keyGen, encaps, decaps)` and *any* deterministic KDF `F` with the
unconditionally one-time IND-CPA word one-time pad `Encryption.otpWordEncrypt` /
`Encryption.otpWordDecrypt` fails `INDCCA2On secParamLenValid`! An active CCA2 adversary flips
all bits of the DEM ciphertext component while keeping the KEM encapsulation intact and queries
the Phase-2 decryption oracle, achieving advantage `1` at every `n ≥ 1`. This proves that
IND-CCA2 KEM + IND-CPA-only DEM does not suffice for hybrid IND-CCA2; authenticated encryption
(`CiphertextIntegrity`, as in AES-256-GCM) is mathematically necessary. -/
theorem not_hybridE2EE_indcca2_of_otp_dem {F : ℕ → List Bool → List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {decaps : ℕ → List Bool → List Bool → Option (List Bool)}
    (hcorrect : ∀ n keys, keys ∈ (ProbComp.eval (keyGen n)).support →
      ∀ kc ∈ (ProbComp.eval (encaps n keys.1)).support, decaps n keys.2 kc.2 = some kc.1) :
    ¬ Encryption.INDCCA2On secParamLenValid encBits encBits keyGen
        (Encryption.hybridEncrypt (kdfEncaps F encaps) Encryption.otpWordEncrypt)
        (Encryption.hybridDecrypt (kdfDecaps F decaps)
          (fun n k ct => some (Encryption.otpWordDecrypt n k ct))) := by
  let msg₀ : ℕ → List Bool → List Bool := fun n _ => List.replicate n false
  let msg₁ : ℕ → List Bool → List Bool := fun n _ => List.replicate n true
  let target : ℕ → List Bool → List Bool :=
    fun n _ => encOption encBits (some (List.replicate n false))
  have hmsg₀ : ComputableInPolyTime (fun p : ℕ × List Bool => msg₀ p.1 p.2)
      (encPair encUnary encBits) encBits := by
    polytime [msg₀]
  have hmsg₁ : ComputableInPolyTime (fun p : ℕ × List Bool => msg₁ p.1 p.2)
      (encPair encUnary encBits) encBits := by
    polytime [msg₁]
  have htarget : ComputableInPolyTime (fun p : ℕ × List Bool => target p.1 p.2)
      (encPair encUnary encBits) encBits := by
    polytime [target]
  have hA : (Encryption.maulAdversary msg₀ msg₁ flipHybridDemWord target).IsPPT encBits :=
    Encryption.isPPT_maulAdversary hmsg₀ hmsg₁ computableInPolyTime_flipHybridDemWord htarget
  intro hcca
  have hneg := hcca _ hA
  have hadv : ∀ n, 1 ≤ n →
      Game.advantage
        (ProbComp.eval (Encryption.cca2GameOn secParamLenValid encBits keyGen
          (Encryption.hybridEncrypt (kdfEncaps F encaps) Encryption.otpWordEncrypt)
          (Encryption.hybridDecrypt (kdfDecaps F decaps)
            (fun n k ct => some (Encryption.otpWordDecrypt n k ct)))
          (Encryption.maulAdversary msg₀ msg₁ flipHybridDemWord target) false n))
        (ProbComp.eval (Encryption.cca2GameOn secParamLenValid encBits keyGen
          (Encryption.hybridEncrypt (kdfEncaps F encaps) Encryption.otpWordEncrypt)
          (Encryption.hybridDecrypt (kdfDecaps F decaps)
            (fun n k ct => some (Encryption.otpWordDecrypt n k ct)))
          (Encryption.maulAdversary msg₀ msg₁ flipHybridDemWord target) true n)) = 1 := by
    intro n hn
    apply Encryption.advantage_cca2GameOn_maulAdversary
    · intro keys _
      exact secParamLenValid_of_length (List.length_replicate) (List.length_replicate)
    · intro bit keys hkeys ct hct
      simp only [Encryption.hybridEncrypt, Encryption.otpWordEncrypt,
        Encryption.otpKeyWordEncrypt, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, mem_support_kdfEncaps_iff, PMF.support_pure,
        Set.mem_singleton_iff] at hct
      obtain ⟨_, ⟨kc, hkc, rfl⟩, _, rfl, rfl⟩ := hct
      let mSel := if bit then msg₁ n keys.1 else msg₀ n keys.1
      let ctD := BitString.listXor n [F n kc.1, mSel]
      have hlen : ctD.length = n := by
        simp [ctD, BitString.listXor]
      have hne :
          flipHybridDemWord n keys.1 (encPair encBits encBits (kc.2, ctD)) ≠
            encPair encBits encBits (kc.2, ctD) := by
        intro heq
        have hpair := (encPair encBits encBits).injective heq
        have hdem : BitString.listXor n [ctD, List.replicate n true] = ctD := by
          simpa [flipHybridDemWord, encPair_apply, encBits_apply, unframe_frame_append,
            dropFrame_frame_append] using congrArg Prod.snd hpair
        have h0 : 0 < n := by omega
        have h0ct : 0 < ctD.length := by omega
        have hhead := congrArg (fun l => l[0]?) hdem
        rw [List.getElem?_eq_getElem (by simp [BitString.listXor, h0]),
          List.getElem?_eq_getElem h0ct] at hhead
        simp only [BitString.listXor, List.getElem_map, List.getElem_range, List.map_cons,
          List.map_nil, List.foldl_cons, List.foldl_nil, Bool.false_xor,
          List.getElem?_eq_getElem h0ct, Option.getD_some, List.getElem?_replicate, h0, ↓reduceIte,
          Option.some.injEq] at hhead
        cases hval : ctD[0] <;> simp [hval] at hhead
      refine ⟨hne, ?_⟩
      have hdec :
          Encryption.hybridDecrypt (kdfDecaps F decaps)
              (fun n k ct => some (Encryption.otpWordDecrypt n k ct)) n keys.2
              (flipHybridDemWord n keys.1 (encPair encBits encBits (kc.2, ctD))) =
            some (List.replicate n (!bit)) := by
        have hflip :
            flipHybridDemWord n keys.1 (encPair encBits encBits (kc.2, ctD)) =
              encPair encBits encBits (kc.2, BitString.listXor n [ctD, List.replicate n true]) := by
          simp [flipHybridDemWord, encPair_apply, encBits_apply, unframe_frame_append,
            dropFrame_frame_append]
        rw [hflip, Encryption.hybridDecrypt_encPair,
          kdfDecaps_eq_some_of_eq (hcorrect n keys hkeys kc hkc)]
        simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq]
        cases bit
        · simp only [ctD, mSel, Bool.false_eq_true, ↓reduceIte, msg₀, Bool.not_false]
          rw [listXor_flip_mask (F n kc.1) (List.replicate n false) (List.length_replicate),
            List.map_replicate, Bool.not_false]
          exact Encryption.otpWordDecrypt_otpWordEncrypt (F n kc.1) (List.length_replicate)
        · simp only [ctD, mSel, ↓reduceIte, msg₁, Bool.not_true]
          rw [listXor_flip_mask (F n kc.1) (List.replicate n true) (List.length_replicate),
            List.map_replicate, Bool.not_true]
          exact Encryption.otpWordDecrypt_otpWordEncrypt (F n kc.1) (List.length_replicate)
      rw [hdec]
      simp only [target, (encOption encBits).injective.eq_iff, Option.some.injEq]
      cases bit
      · simp only [Bool.not_false, Bool.false_eq_true, iff_false]
        intro hrep
        have h0 := congrArg (fun l => l[0]?) hrep
        simp [show 0 < n by omega] at h0
      · simp
  have hzero : Filter.Tendsto (fun n =>
      Game.advantage
        (ProbComp.eval (Encryption.cca2GameOn secParamLenValid encBits keyGen
          (Encryption.hybridEncrypt (kdfEncaps F encaps) Encryption.otpWordEncrypt)
          (Encryption.hybridDecrypt (kdfDecaps F decaps)
            (fun n k ct => some (Encryption.otpWordDecrypt n k ct)))
          (Encryption.maulAdversary msg₀ msg₁ flipHybridDemWord target) false n))
        (ProbComp.eval (Encryption.cca2GameOn secParamLenValid encBits keyGen
          (Encryption.hybridEncrypt (kdfEncaps F encaps) Encryption.otpWordEncrypt)
          (Encryption.hybridDecrypt (kdfDecaps F decaps)
            (fun n k ct => some (Encryption.otpWordDecrypt n k ct)))
          (Encryption.maulAdversary msg₀ msg₁ flipHybridDemWord target) true n)))
      Filter.atTop (nhds 0) := by
    simpa only [pow_zero, one_mul] using hneg 0
  have hone : Filter.Tendsto (fun n =>
      Game.advantage
        (ProbComp.eval (Encryption.cca2GameOn secParamLenValid encBits keyGen
          (Encryption.hybridEncrypt (kdfEncaps F encaps) Encryption.otpWordEncrypt)
          (Encryption.hybridDecrypt (kdfDecaps F decaps)
            (fun n k ct => some (Encryption.otpWordDecrypt n k ct)))
          (Encryption.maulAdversary msg₀ msg₁ flipHybridDemWord target) false n))
        (ProbComp.eval (Encryption.cca2GameOn secParamLenValid encBits keyGen
          (Encryption.hybridEncrypt (kdfEncaps F encaps) Encryption.otpWordEncrypt)
          (Encryption.hybridDecrypt (kdfDecaps F decaps)
            (fun n k ct => some (Encryption.otpWordDecrypt n k ct)))
          (Encryption.maulAdversary msg₀ msg₁ flipHybridDemWord target) true n)))
      Filter.atTop (nhds 1) :=
    tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn => (hadv n hn).symm⟩)
  exact zero_ne_one (tendsto_nhds_unique hzero hone)

end SharpnessCounterexamples

end Papers.arxiv_2601_14926
