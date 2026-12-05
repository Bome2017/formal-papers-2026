module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saee Desai, Tom Shimoni, Eddie Cameron,
   David Akamine, Aniketh Chunduri, "Towards Post-Quantum Secure Pharmacovigilance with ML-KEM
   and ML-DSA", arXiv:2606.09412, https://arxiv.org/abs/2606.09412. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09412.Integrity
public import CslibFrontier.Crypto.Computational.SIS.MLKEM.KPKE
public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto
public import CslibFrontier.Crypto.Computational.MLDSA.Basic

/-!
# NIST PQC Parameter Instantiations (ML-KEM-768, ML-DSA-65) and Non-Vacuity Witnesses

This module connects the pharmacovigilance pipeline formalization (`arXiv:2606.09412`, Abstract
`main.tex:43` and Section 5.1 `main.tex:182`) directly to the canonical NIST FIPS 203 ML-KEM-768
and NIST FIPS 204 ML-DSA-65 parameter sets and theorems in `CslibFrontier.Crypto`, and constructs
unconditional, non-degenerate joint-hypothesis witnesses for all main pipeline theorems.

## Main definitions

* `Papers.arxiv_2606_09412.mlkem768Params`: canonical alias to `Cslib.Crypto.MLKEM.mlkem768`
  (NIST Security Category 3, `main.tex:43,182`).
* `Papers.arxiv_2606_09412.mldsa65Params`: canonical alias to `Cslib.Crypto.MLDSA.Params.mldsa65`
  (NIST Security Category 3, `main.tex:43,182`).
* `Papers.arxiv_2606_09412.mlkem768FOScheme`, `Papers.arxiv_2606_09412.mlkem768KEM`:
  Fujisaki–Okamoto implicit-rejection KEM instantiation over `MLKEM.toExplicitCoinPKE mlkem768`.
* `Papers.arxiv_2606_09412.witnessPipeline`, `Papers.arxiv_2606_09412.witnessAuthPipeline`:
  concrete non-degenerate byte-stream `Pipeline` and `AuthPipeline` instances on `List Bool` and
  `StandardMetadata`.

## Main results

* `Papers.arxiv_2606_09412.mlkem768_isStandard`, `Papers.arxiv_2606_09412.mlkem768_spec`:
  FIPS 203 ML-KEM-768 parameter verification.
* `Papers.arxiv_2606_09412.mldsa65_valid`, `Papers.arxiv_2606_09412.mldsa65_spec`:
  FIPS 204 ML-DSA-65 parameter verification.
* `Papers.arxiv_2606_09412.mlkem768KEM_decaps_encaps_of_noise_le`: bounded-noise decapsulation
  recovery for ML-KEM-768 under the Fujisaki–Okamoto transform.
* `Papers.arxiv_2606_09412.mldsa65_verify_sign`: ML-DSA-65 signing correctness.
* `Papers.arxiv_2606_09412.witnessPipeline_components_correct`,
  `Papers.arxiv_2606_09412.witnessPipeline_metadata_attack_prob_one`,
  `Papers.arxiv_2606_09412.witnessAuthPipeline_rejects_metadata_tampering`,
  `Papers.arxiv_2606_09412.witnessPipeline_cpa_bound_nonvacuous`: unconditional non-degenerate
  witnesses inhabiting every main theorem.
-/

public section

namespace Papers.arxiv_2606_09412

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Probability

/-! ### NIST FIPS 203 ML-KEM-768 and FIPS 204 ML-DSA-65 Parameter Instantiations -/

/-- Canonical NIST FIPS 203 ML-KEM-768 parameters (`main.tex:43,182`), directly reusing
`Cslib.Crypto.MLKEM.mlkem768`. -/
abbrev mlkem768Params : MLKEM.Params := MLKEM.mlkem768

/-- Canonical NIST FIPS 204 ML-DSA-65 parameters (`main.tex:43,182`), directly reusing
`Cslib.Crypto.MLDSA.Params.mldsa65`. -/
abbrev mldsa65Params : MLDSA.Params := MLDSA.Params.mldsa65

local instance instNeZeroMlkem768Q : NeZero mlkem768Params.q := ⟨by decide⟩

/-- ML-KEM-768 is a FIPS 203 approved standard parameter set (`main.tex:58,182`). -/
theorem mlkem768_isStandard : mlkem768Params.IsStandard :=
  Or.inr (Or.inl rfl)

/-- Exact FIPS 203 parameter values and compression-width bounds for ML-KEM-768. -/
theorem mlkem768_spec :
    mlkem768Params.n = 256 ∧ mlkem768Params.q = 3329 ∧ mlkem768Params.k = 3 ∧
      mlkem768Params.η₁ = 2 ∧ mlkem768Params.η₂ = 2 ∧
      mlkem768Params.du = 10 ∧ mlkem768Params.dv = 4 ∧
      2 ^ mlkem768Params.du < mlkem768Params.q ∧
      2 ^ mlkem768Params.dv < mlkem768Params.q := by
  have hb := mlkem768_isStandard.bounds
  refine ⟨hb.1, hb.2.1, rfl, rfl, rfl, rfl, rfl, hb.2.2.1, hb.2.2.2⟩

/-- ML-DSA-65 satisfies all FIPS 204 algebraic validity side conditions (`main.tex:58,182`),
directly reusing `Cslib.Crypto.MLDSA.Params.valid_mldsa65`. -/
theorem mldsa65_valid : mldsa65Params.Valid :=
  MLDSA.Params.valid_mldsa65

/-- Exact FIPS 204 parameter values for ML-DSA-65. -/
theorem mldsa65_spec :
    mldsa65Params.n = 256 ∧ mldsa65Params.q = 8380417 ∧ mldsa65Params.k = 6 ∧
      mldsa65Params.ℓ = 5 ∧ mldsa65Params.η = 4 ∧ mldsa65Params.γ₁ = 2 ^ 19 ∧
      mldsa65Params.γ₂ = (8380417 - 1) / 32 ∧ mldsa65Params.τ = 49 ∧
      mldsa65Params.β = 196 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Fujisaki–Okamoto scheme underlying ML-KEM-768 (`main.tex:43,58,182`), constructed from
`Cslib.Crypto.MLKEM.toExplicitCoinPKE`. -/
noncomputable def mlkem768FOScheme {SS : Type} (sampleMsg : ProbComp (Fin 256 → Bool))
    (sampleSS : ProbComp SS) :
    FujisakiOkamoto.Scheme (MLKEM.PublicKey mlkem768Params) (MLKEM.SecretKey mlkem768Params)
      (Fin 256 → Bool) (MLKEM.Coins mlkem768Params) (MLKEM.Ciphertext mlkem768Params) SS where
  pke := MLKEM.toExplicitCoinPKE mlkem768Params
  sampleMsg := sampleMsg
  sampleKey := sampleSS

/-- Implicit-rejection ML-KEM-768 `Cslib.Crypto.KEM` constructed via the Fujisaki–Okamoto
`FO^⊥̸` transform over `Cslib.Crypto.MLKEM.toExplicitCoinPKE mlkem768Params`. -/
noncomputable def mlkem768KEM {SS : Type}
    (sampleMsg : ProbComp (Fin 256 → Bool)) (sampleSS : ProbComp SS)
    (G : (Fin 256 → Bool) → MLKEM.Coins mlkem768Params)
    (H : (Fin 256 → Bool) × MLKEM.Ciphertext mlkem768Params → SS) :
    KEM (MLKEM.PublicKey mlkem768Params)
      (FujisakiOkamoto.ImplicitSK (MLKEM.PublicKey mlkem768Params)
        (MLKEM.SecretKey mlkem768Params) (Fin 256 → Bool))
      (MLKEM.Ciphertext mlkem768Params) SS where
  keyGen := (mlkem768FOScheme sampleMsg sampleSS).keyGenNotBot
  encaps := (mlkem768FOScheme sampleMsg sampleSS).encapsNotBot G H
  decaps dk ct := some ((mlkem768FOScheme sampleMsg sampleSS).decapsNotBot G H dk ct)

/-- **ML-KEM-768 Bounded-Noise Decapsulation Correctness**: whenever the Module-LWE decryption
noise under `(A, s, e, G m)` is bounded by `B` with `4 * B + 2 < 3329`, decapsulating the
Fujisaki–Okamoto encapsulation of `m` under `mlkem768KEM` recovers the exact shared secret
`H (m, ct)`. -/
theorem mlkem768KEM_decaps_encaps_of_noise_le {SS : Type}
    (sampleMsg : ProbComp (Fin 256 → Bool)) (sampleSS : ProbComp SS)
    (G : (Fin 256 → Bool) → MLKEM.Coins mlkem768Params)
    (H : (Fin 256 → Bool) × MLKEM.Ciphertext mlkem768Params → SS)
    {B : ℕ} (hB : 4 * B + 2 < mlkem768Params.q)
    (A : Matrix (Fin mlkem768Params.k) (Fin mlkem768Params.k)
      (Fin mlkem768Params.n → ZMod mlkem768Params.q))
    (s e : Fin mlkem768Params.k → Fin mlkem768Params.n → ZMod mlkem768Params.q)
    (fallback m : Fin 256 → Bool)
    (hnoise : ∀ i, (MLKEM.decryptionNoise mlkem768Params A s e (G m).1 (G m).2.1 (G m).2.2 m
      i).valMinAbs.natAbs ≤ B) :
    let pk := moduleLWEKeyGen A s e
    let dk : FujisakiOkamoto.ImplicitSK (MLKEM.PublicKey mlkem768Params)
      (MLKEM.SecretKey mlkem768Params) (Fin 256 → Bool) := ⟨s, pk, fallback⟩
    let ct := FujisakiOkamoto.encT (MLKEM.toExplicitCoinPKE mlkem768Params) G pk m
    (mlkem768KEM sampleMsg sampleSS G H).decaps dk ct = some (H (m, ct)) := by
  intro pk dk ct
  have hdec : (mlkem768FOScheme sampleMsg sampleSS).pke.dec dk.sk ct = some m := by
    change some (MLKEM.decrypt mlkem768Params s
      (MLKEM.encrypt mlkem768Params (moduleLWEKeyGen A s e) m (G m))) = some m
    rw [MLKEM.decrypt_encrypt_eq_of_noise_le mlkem768Params hB A s e
      (G m).1 (G m).2.1 (G m).2.2 m hnoise]
    rfl
  simp only [mlkem768KEM]
  exact congrArg some
    ((mlkem768FOScheme sampleMsg sampleSS).decapsNotBot_encT_eq G H dk m hdec)

/-- **ML-DSA-65 Signing Verification Correctness** (`main.tex:43,182`): every signature produced
by `Cslib.Crypto.MLDSA.sign` for `mldsa65Params` verifies under `sk.publicKey`, directly
instantiating `Cslib.Crypto.MLDSA.verify_sign`. -/
theorem mldsa65_verify_sign {H : MLDSA.Hash mldsa65Params}
    (hH : ∀ x, MLDSA.InBall mldsa65Params.τ (H x))
    {sk : MLDSA.SecretKey mldsa65Params}
    (hs₂ : ∀ i j, |(sk.s₂ i j).valMinAbs| ≤ mldsa65Params.η)
    (mask : ProbComp (Fin mldsa65Params.ℓ → Fin mldsa65Params.n → ZMod mldsa65Params.q))
    (msg : List Bool) (K : ℕ) {σ : MLDSA.Signature mldsa65Params}
    (h : some σ ∈ (ProbComp.eval (MLDSA.sign mldsa65Params H sk mask msg K)).support) :
    MLDSA.verify mldsa65Params H sk.publicKey msg σ = true :=
  MLDSA.verify_sign mldsa65_valid hH hs₂ mask msg K h

/-! ### Unconditional Non-Degenerate Pipeline Witnesses and Attack Demonstrations -/

/-- Non-degenerate concrete KEM over `Fin 4` with distinct public/secret keys (`pk = sk + 1`) and
explicit ciphertext tag rejection. -/
noncomputable def witnessKEM : KEM (Fin 4) (Fin 4) (Fin 4 × Fin 4) (Fin 4) where
  keyGen := do
    let sk ← ProbComp.uniform (Fin 4)
    return (sk + 1, sk)
  encaps pk := do
    let ss ← ProbComp.uniform (Fin 4)
    return ((pk + ss, pk), ss)
  decaps sk ct := if ct.2 == sk + 1 then some (ct.1 - ct.2) else none

/-- Injective 2-bit key derivation function on `Fin 4`. -/
def witnessKDF (ss : Fin 4) : List Bool :=
  [decide (ss.val % 2 = 1), decide ((ss.val / 2) % 2 = 1)]

/-- Stream-masking helper for `witnessCipher`. -/
def witnessXorMask (k m : List Bool) : List Bool :=
  m.map fun b => b ^^ k.headD false

private theorem witnessXorMask_involutive (k m : List Bool) :
    witnessXorMask k (witnessXorMask k m) = m := by
  simp only [witnessXorMask, List.map_map]
  induction m with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, Function.comp_apply, Bool.xor_assoc, Bool.xor_self,
      Bool.xor_false, ih]

/-- Concrete authenticated symmetric cipher on arbitrary-length raw bit streams `List Bool` that
rejects any ciphertext modification or truncation via tag comparison. -/
def witnessCipher : Cipher (List Bool) (List Bool) (List Bool × List Bool) where
  encrypt k m := pure (witnessXorMask k m, k ++ witnessXorMask k m)
  decrypt k ct := if ct.2 == k ++ ct.1 then some (witnessXorMask k ct.1) else none

/-- Concrete signature scheme over `Fin 4` key pairs and arbitrary bit-stream ciphertexts. -/
noncomputable def witnessSig :
    Signature.Scheme (Fin 4) (Fin 4) (List Bool × List Bool)
      (Fin 4 × List Bool × List Bool) where
  keyGen := do
    let sk ← ProbComp.uniform (Fin 4)
    return (sk + 1, sk)
  sign sk m := pure (sk + 1, m)
  verify pk m σ := (σ.1 == pk) && (σ.2 == m)

/-- Concrete authenticated-packet signature scheme signing `(ctKem, ctAes, metadata)`. -/
noncomputable def witnessAuthSig :
    Signature.Scheme (Fin 4) (Fin 4)
      ((Fin 4 × Fin 4) × (List Bool × List Bool) × StandardMetadata)
      (Fin 4 × (Fin 4 × Fin 4) × (List Bool × List Bool) × StandardMetadata) where
  keyGen := do
    let sk ← ProbComp.uniform (Fin 4)
    return (sk + 1, sk)
  sign sk m := pure (sk + 1, m)
  verify pk m σ := (σ.1 == pk) && (σ.2 == m)

/-- Concrete non-degenerate Algorithm 1 `Pipeline` operating on raw bit streams `List Bool` and
`StandardMetadata`. -/
noncomputable def witnessPipeline :
    Pipeline (Fin 4) (Fin 4) (Fin 4 × Fin 4) (Fin 4) (List Bool) (List Bool)
      (List Bool × List Bool) (Fin 4) (Fin 4) (Fin 4 × List Bool × List Bool)
      StandardMetadata where
  kem := witnessKEM
  kdf := witnessKDF
  cipher := witnessCipher
  sig := witnessSig

/-- Concrete non-degenerate remediated `AuthPipeline` signing `(ctKem, ctAes, metadata)`. -/
noncomputable def witnessAuthPipeline :
    AuthPipeline (Fin 4) (Fin 4) (Fin 4 × Fin 4) (Fin 4) (List Bool) (List Bool)
      (List Bool × List Bool) (Fin 4) (Fin 4)
      (Fin 4 × (Fin 4 × Fin 4) × (List Bool × List Bool) × StandardMetadata)
      StandardMetadata where
  kem := witnessKEM
  kdf := witnessKDF
  cipher := witnessCipher
  sig := witnessAuthSig

/-- Sample hospital pharmacovigilance metadata (`CSV` format). -/
def sampleMetadataCSV : StandardMetadata where
  filename := "adr_report_001.csv"
  format := .csv
  source := "UniversityHospital"
  timestamp := 1700000000
  byteSize := 1024

/-- Tampered metadata with altered filename, source, timestamp, and byte size. -/
def tamperedMetadataCSV : StandardMetadata where
  filename := "altered_report.csv"
  format := .csv
  source := "UntrustedRelay"
  timestamp := 1700000001
  byteSize := 9999

/-- Joint unconditional correctness witness for all three primitives of `witnessPipeline`. -/
theorem witnessPipeline_components_correct :
    witnessPipeline.kem.Correct ∧ witnessPipeline.cipher.Correct ∧ witnessPipeline.sig.Correct := by
  refine ⟨?_, ?_, ?_⟩
  · intro keys hkeys ck hck
    simp only [witnessPipeline, witnessKEM, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hkeys hck
    obtain ⟨sk, _, rfl⟩ := hkeys
    obtain ⟨ss, _, rfl⟩ := hck
    simp [witnessPipeline, witnessKEM]
  · intro k m c hc
    simp only [witnessPipeline, witnessCipher, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hc
    subst hc
    simp [witnessPipeline, witnessCipher, witnessXorMask_involutive]
  · intro keys hkeys m σ hσ
    simp only [witnessPipeline, witnessSig, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hkeys hσ
    obtain ⟨sk, _, rfl⟩ := hkeys
    subst hσ
    simp [witnessPipeline, witnessSig]

/-- Unconditional end-to-end correctness witness for Algorithm 1 on `witnessPipeline`. -/
theorem witnessPipeline_correct :
    ∀ kemKeys ∈ (ProbComp.eval witnessPipeline.kem.keyGen).support,
      ∀ sigKeys ∈ (ProbComp.eval witnessPipeline.sig.keyGen).support,
        ∀ file md,
          ∀ pkt ∈ (ProbComp.eval (witnessPipeline.send kemKeys.1 sigKeys.2 file md)).support,
            witnessPipeline.receive kemKeys.2 sigKeys.1 pkt = some (file, md) :=
  witnessPipeline.correct witnessPipeline_components_correct.1
    witnessPipeline_components_correct.2.1 witnessPipeline_components_correct.2.2

/-- Concrete witness demonstrating that ciphertext tampering on a non-empty payload is rejected by
`witnessPipeline.receive` (`main.tex:287–288`). -/
theorem witnessPipeline_tampered_ciphertext_rejected :
    let payload : List Bool := [true, false, true, true]
    let k := witnessKDF 2
    let ct : List Bool × List Bool := (witnessXorMask k payload, k ++ witnessXorMask k payload)
    let tamperedCt : List Bool × List Bool := ([false, false, true, true], ct.2)
    let pkt : Packet (Fin 4 × Fin 4) (List Bool × List Bool)
      (Fin 4 × List Bool × List Bool) StandardMetadata :=
      ⟨(3, 1), tamperedCt, (2, ct), sampleMetadataCSV⟩
    witnessPipeline.receive 0 2 pkt = none := by
  refine witnessPipeline.receive_eq_none_of_verify_false 0 2 _ ?_
  decide

/-- Concrete witness demonstrating that ciphertext truncation fails AEAD tag verification in
`witnessCipher.decrypt` and is rejected (`main.tex:293–294`). -/
theorem witnessPipeline_truncated_ciphertext_rejected :
    let payload : List Bool := [true, false, true, true]
    let k := witnessKDF 2
    let ct := witnessXorMask k payload
    witnessCipher.decrypt k (ct.take 2, k ++ ct) = none := by
  decide

/-- Unconditional non-vacuity witness for the probability-`1` metadata manipulation attack
(`main.tex:299–300,444–446`) on concrete distinct `StandardMetadata` values. -/
theorem witnessPipeline_metadata_attack_prob_one :
    (witnessPipeline.fullPacketIntegrityExperiment
      (Pipeline.metadataTamperingAttacker [true, false, true, true]
        sampleMetadataCSV tamperedMetadataCSV)).succProbability = 1 := by
  have hne : sampleMetadataCSV ≠ tamperedMetadataCSV := by
    intro h
    have ht := congrArg StandardMetadata.timestamp h
    simp [sampleMetadataCSV, tamperedMetadataCSV] at ht
  exact witnessPipeline.succProbability_fullPacketIntegrity_metadataAttacker_eq_one
    witnessPipeline_components_correct.1 witnessPipeline_components_correct.2.1
    witnessPipeline_components_correct.2.2 [true, false, true, true] hne

/-- Joint unconditional correctness witness for all three primitives of `witnessAuthPipeline`. -/
theorem witnessAuthPipeline_components_correct :
    witnessAuthPipeline.kem.Correct ∧ witnessAuthPipeline.cipher.Correct ∧
      witnessAuthPipeline.sig.Correct := by
  refine ⟨witnessPipeline_components_correct.1, witnessPipeline_components_correct.2.1, ?_⟩
  intro keys hkeys m σ hσ
  simp only [witnessAuthPipeline, witnessAuthSig, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hkeys hσ
  obtain ⟨sk, _, rfl⟩ := hkeys
  subst hσ
  simp [witnessAuthPipeline, witnessAuthSig]

/-- Concrete witness demonstrating that `witnessAuthPipeline` rejects the metadata-tampered packet
that `witnessPipeline` accepts (`main.tex:325,473`). -/
theorem witnessAuthPipeline_rejects_metadata_tampering :
    let payload : List Bool := [true, false, true, true]
    let k := witnessKDF 2
    let ct : List Bool × List Bool := (witnessXorMask k payload, k ++ witnessXorMask k payload)
    let honestPkt : Packet (Fin 4 × Fin 4) (List Bool × List Bool)
      (Fin 4 × (Fin 4 × Fin 4) × (List Bool × List Bool) × StandardMetadata) StandardMetadata :=
      ⟨(3, 1), ct, (2, ((3, 1), ct, sampleMetadataCSV)), sampleMetadataCSV⟩
    witnessAuthPipeline.receive 0 2 honestPkt = some (payload, sampleMetadataCSV) ∧
      witnessAuthPipeline.receive 0 2 (honestPkt.withMetadata tamperedMetadataCSV) = none := by
  dsimp only
  constructor
  · refine witnessAuthPipeline.receive_eq_some_of_valid 0 2 _ (ss := 2) ?_ ?_ ?_
    · simp [witnessAuthPipeline, witnessAuthSig]
    · decide
    · decide
  · refine witnessAuthPipeline.receive_eq_none_of_verify_false 0 2 _ ?_
    have hne : sampleMetadataCSV ≠ tamperedMetadataCSV := by
      intro h
      have ht := congrArg StandardMetadata.timestamp h
      simp [sampleMetadataCSV, tamperedMetadataCSV] at ht
    simp [witnessAuthPipeline, witnessAuthSig, hne]

/-- Concrete non-degenerate two-stage IND-CPA adversary choosing distinct equal-length payloads
and inspecting the first encrypted payload bit. -/
def witnessCpaAdversary :
    TwoStage (Fin 4 × Fin 4) (MessagePair (List Bool))
      (Packet (Fin 4 × Fin 4) (List Bool × List Bool)
        (Fin 4 × List Bool × List Bool) StandardMetadata) Bool Unit where
  choose _ := pure (⟨[true, false, true, true], [false, true, false, false]⟩, ())
  guess _ pkt := pure (pkt.ctAes.1.headD false)

/-- Unconditional non-vacuity witness instantiating `Pipeline.advantage_cpa_le_two_mul` on
`witnessPipeline`, `sampleMetadataCSV`, and `witnessCpaAdversary`. -/
theorem witnessPipeline_cpa_bound_nonvacuous :
    let sampleSS : ProbComp (Fin 4) := ProbComp.uniform (Fin 4)
    let sampleKey : ProbComp (List Bool) := witnessKDF <$> ProbComp.uniform (Fin 4)
    let valid : List Bool → List Bool → Bool := fun m₀ m₁ => m₀.length == m₁.length
    let hybAdv := pipelineToHybridAdversary witnessPipeline.sig sampleMetadataCSV
      witnessCpaAdversary
    let hybDist := KEM.hybridHiddenBitDistinguisher witnessPipeline.cipher valid hybAdv
    let kdfDist := kemToKdfDistinguisher witnessPipeline.kem hybDist
    Experiment.advantage
        (witnessPipeline.cpaExperiment valid sampleMetadataCSV witnessCpaAdversary false)
        (witnessPipeline.cpaExperiment valid sampleMetadataCSV witnessCpaAdversary true) ≤
      2 * Experiment.advantage
            (witnessPipeline.kem.cpaExperiment sampleSS
              (kdfComposeDistinguisher witnessPipeline.kdf hybDist) false)
            (witnessPipeline.kem.cpaExperiment sampleSS
              (kdfComposeDistinguisher witnessPipeline.kdf hybDist) true) +
        2 * Experiment.advantage
              (kdfExperiment sampleSS witnessPipeline.kdf sampleKey kdfDist false)
              (kdfExperiment sampleSS witnessPipeline.kdf sampleKey kdfDist true) +
        Experiment.advantage
          (witnessPipeline.cipher.oneTimeExperiment sampleKey valid
            (KEM.hybridCipherAdversary (deriveKEM witnessPipeline.kem witnessPipeline.kdf)
              hybAdv) false)
          (witnessPipeline.cipher.oneTimeExperiment sampleKey valid
            (KEM.hybridCipherAdversary (deriveKEM witnessPipeline.kem witnessPipeline.kdf)
              hybAdv) true) :=
  witnessPipeline.advantage_cpa_le_two_mul (ProbComp.uniform (Fin 4))
    (witnessKDF <$> ProbComp.uniform (Fin 4)) (fun m₀ m₁ => m₀.length == m₁.length)
    sampleMetadataCSV witnessCpaAdversary

end Papers.arxiv_2606_09412
