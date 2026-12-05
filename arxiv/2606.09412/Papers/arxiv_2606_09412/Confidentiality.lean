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

public import Papers.arxiv_2606_09412.Defs
import CslibFrontier.Tactic.PMFSwap

/-!
# Confidentiality (IND-CPA) Reduction for the Post-Quantum Pharmacovigilance Pipeline

This module proves concrete chosen-plaintext confidentiality bounds for Algorithm 1 of
`arXiv:2606.09412` (Section 6.3 "Confidentiality" and "Post-Quantum Security",
`main.tex:308–309,317–318`).

Because the hospital signs only the encrypted symmetric ciphertext `ctAes` (`main.tex:242–243`)
after KEM encapsulation (`ML-KEM`), key derivation (`HKDF`), and symmetric encryption
(`AES-256-GCM`), the digital signature is a pure post-processing step on the ciphertext and leaks
no information about the plaintext beyond the underlying KEM–KDF–DEM hybrid encryption core.

Using `Cslib.Crypto.KEM.advantage_hybrid_le` and `Cslib.Crypto.KEM.advantage_hybrid_le_two_mul`
from `CslibFrontier.Crypto.Computational.Encryption.KEMDEM`, together with an explicit KDF game
hop (`advantage_deriveKEM_cpa_le`), we bound the concrete IND-CPA advantage of any two-stage
adversary against the full signed pipeline by:
* twice the KEM IND-CPA advantage (`ML-KEM`), plus
* twice the KDF pseudorandomness advantage (`HKDF`), plus
* the one-time confidentiality advantage of the symmetric cipher (`AES-256-GCM`).

## Main definitions

* `Papers.arxiv_2606_09412.kdfExperiment`: pseudorandomness distinguishing experiment for a
  key derivation function `kdf : SS → K`.
* `Papers.arxiv_2606_09412.kdfComposeDistinguisher`,
  `Papers.arxiv_2606_09412.kemToKdfDistinguisher`: explicit black-box KEM and KDF
  distinguishers decomposing `deriveKEM`.
* `Papers.arxiv_2606_09412.Pipeline.cpaExperiment`: chosen-plaintext confidentiality experiment
  for the full signed pharmacovigilance pipeline.
* `Papers.arxiv_2606_09412.pipelineToHybridAdversary`: black-box reduction from the signed
  pipeline to its underlying KEM–KDF–DEM hybrid PKE scheme.

## Main results

* `Papers.arxiv_2606_09412.advantage_deriveKEM_cpa_le`: KDF-composed KEM IND-CPA bound.
* `Papers.arxiv_2606_09412.Pipeline.eval_cpaExperiment_eq_hybrid`: exact distribution equality
  between the signed pipeline IND-CPA game and the underlying KEM–KDF–DEM hybrid IND-CPA game.
* `Papers.arxiv_2606_09412.Pipeline.advantage_cpa_le_two_mul` and
  `Papers.arxiv_2606_09412.Pipeline.advantage_cpa_le`: full concrete IND-CPA bounds reducing
  pipeline confidentiality to KEM IND-CPA, KDF pseudorandomness, and one-time symmetric cipher
  security.
-/

public section

namespace Papers.arxiv_2606_09412

open Cslib Cslib.Crypto Cslib.Probability

/-! ### Key Derivation Function (HKDF) Security Reduction for `deriveKEM` -/

section KDFSecurity

variable {PK SK CT SS K : Type}

/-- The pseudorandomness distinguishing experiment for a key derivation function `kdf : SS → K`:
on `b = false` the distinguisher receives `kdf ss` for `ss ← sampleSS`; on `b = true` it receives
an independent random symmetric key `k ← sampleKey` (`main.tex:134–135,184,236–237`). -/
def kdfExperiment (sampleSS : ProbComp SS) (kdf : SS → K) (sampleKey : ProbComp K)
    (D : K → ProbComp Bool) (b : Bool) : Experiment := do
  let k ← if b then sampleKey else (do
    let ss ← sampleSS
    return kdf ss)
  D k

/-- Wrapper turning a distinguisher for `deriveKEM E kdf` into a distinguisher for the underlying
KEM `E` by applying `kdf` to the challenge shared secret. -/
def kdfComposeDistinguisher (kdf : SS → K) (D : KEM.Challenge PK CT K → ProbComp Bool)
    (ch : KEM.Challenge PK CT SS) : ProbComp Bool :=
  D ⟨ch.pk, ch.ct, kdf ch.key⟩

/-- Wrapper turning a distinguisher for `deriveKEM E kdf` into a distinguisher for `kdf` by
independently generating a KEM key pair and ciphertext. -/
def kemToKdfDistinguisher (E : KEM PK SK CT SS) (D : KEM.Challenge PK CT K → ProbComp Bool)
    (k : K) : ProbComp Bool := do
  let keys ← E.keyGen
  let encapsulated ← E.encaps keys.1
  D ⟨keys.1, encapsulated.1, k⟩

/-- On the real side (`b = false`), `deriveKEM E kdf` matches `E` under
`kdfComposeDistinguisher kdf D`. -/
theorem eval_deriveKEM_cpaExperiment_false (E : KEM PK SK CT SS) (kdf : SS → K)
    (sampleSS : ProbComp SS) (sampleKey : ProbComp K)
    (D : KEM.Challenge PK CT K → ProbComp Bool) :
    ProbComp.eval ((deriveKEM E kdf).cpaExperiment sampleKey D false) =
      ProbComp.eval (E.cpaExperiment sampleSS (kdfComposeDistinguisher kdf D) false) := by
  simp only [KEM.cpaExperiment, kdfComposeDistinguisher, deriveKEM_keyGen, deriveKEM_encaps,
    Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
    PMF.bind_bind]

/-- On the ideal KEM side (`b = true`), `E` under `kdfComposeDistinguisher kdf D` matches the
real KDF experiment (`b = false`) for `kemToKdfDistinguisher E D`. -/
theorem eval_kdfExperiment_kemToKdf_false (E : KEM PK SK CT SS) (kdf : SS → K)
    (sampleSS : ProbComp SS) (sampleKey : ProbComp K)
    (D : KEM.Challenge PK CT K → ProbComp Bool) :
    ProbComp.eval (kdfExperiment sampleSS kdf sampleKey (kemToKdfDistinguisher E D) false) =
      ProbComp.eval (E.cpaExperiment sampleSS (kdfComposeDistinguisher kdf D) true) := by
  simp only [kdfExperiment, kemToKdfDistinguisher, KEM.cpaExperiment, kdfComposeDistinguisher,
    Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
    PMF.bind_bind]
  pmf_swap

/-- On the ideal KDF side (`b = true`), `kemToKdfDistinguisher E D` matches the ideal side of
`deriveKEM E kdf`. -/
theorem eval_kdfExperiment_kemToKdf_true (E : KEM PK SK CT SS) (kdf : SS → K)
    (sampleSS : ProbComp SS) (sampleKey : ProbComp K)
    (D : KEM.Challenge PK CT K → ProbComp Bool) :
    ProbComp.eval (kdfExperiment sampleSS kdf sampleKey (kemToKdfDistinguisher E D) true) =
      ProbComp.eval ((deriveKEM E kdf).cpaExperiment sampleKey D true) := by
  simp only [kdfExperiment, kemToKdfDistinguisher, KEM.cpaExperiment, deriveKEM_keyGen,
    deriveKEM_encaps, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
    PMF.bind_bind]
  pmf_swap

/-- **KDF-Composed KEM Confidentiality Bound**: the IND-CPA distinguishing advantage of
`deriveKEM E kdf` is at most the IND-CPA advantage of `E` plus the pseudorandomness advantage of
`kdf` (`main.tex:131–135,184,308–309`). -/
theorem advantage_deriveKEM_cpa_le (E : KEM PK SK CT SS) (kdf : SS → K)
    (sampleSS : ProbComp SS) (sampleKey : ProbComp K)
    (D : KEM.Challenge PK CT K → ProbComp Bool) :
    Experiment.advantage ((deriveKEM E kdf).cpaExperiment sampleKey D false)
        ((deriveKEM E kdf).cpaExperiment sampleKey D true) ≤
      Experiment.advantage
          (E.cpaExperiment sampleSS (kdfComposeDistinguisher kdf D) false)
          (E.cpaExperiment sampleSS (kdfComposeDistinguisher kdf D) true) +
        Experiment.advantage
          (kdfExperiment sampleSS kdf sampleKey (kemToKdfDistinguisher E D) false)
          (kdfExperiment sampleSS kdf sampleKey (kemToKdfDistinguisher E D) true) := by
  simp only [Experiment.advantage,
    eval_deriveKEM_cpaExperiment_false (sampleSS := sampleSS),
    ← eval_kdfExperiment_kemToKdf_true (sampleSS := sampleSS)]
  refine (Game.advantage_triangle _
    (ProbComp.eval (E.cpaExperiment sampleSS (kdfComposeDistinguisher kdf D) true)) _).trans_eq ?_
  rw [← eval_kdfExperiment_kemToKdf_false]

end KDFSecurity

/-! ### Confidentiality of the Signed Pharmacovigilance Pipeline -/

section PipelineConfidentiality

variable {PK_kem SK_kem CT_kem SS K M C PK_sig SK_sig Sig Meta : Type}

/-- Black-box reduction transforming a two-stage IND-CPA adversary `A` against the signed
pharmacovigilance pipeline into a two-stage IND-CPA adversary against the underlying KEM–KDF–DEM
hybrid encryption scheme `P.hybridPKE`: the reduction generates the hospital's signing key pair
itself and signs the challenge ciphertext `ctAes` before invoking `A.guess`. -/
def pipelineToHybridAdversary {σ : Type} (S : Signature.Scheme PK_sig SK_sig C Sig) (md : Meta)
    (A : TwoStage (PK_kem × PK_sig) (MessagePair M) (Packet CT_kem C Sig Meta) Bool σ) :
    TwoStage PK_kem (MessagePair M) (CT_kem × C) Bool (SK_sig × σ) where
  choose pkKem := do
    let sigKeys ← S.keyGen
    let choice ← A.choose (pkKem, sigKeys.1)
    return (choice.1, (sigKeys.2, choice.2))
  guess state ct := do
    let σ ← S.sign state.1 ct.2
    A.guess state.2 ⟨ct.1, ct.2, σ, md⟩

namespace Pipeline

variable (P : Pipeline PK_kem SK_kem CT_kem SS K M C PK_sig SK_sig Sig Meta)

/-- Chosen-plaintext confidentiality experiment for the full signed pharmacovigilance pipeline
(`main.tex:276–280,308–309`): generate gateway KEM keys and hospital signing keys, give the
adversary both public keys `(pkKem, pkSig)`, and encrypt-and-sign the message selected by `b`
together with `md`. -/
def cpaExperiment {σ : Type} (valid : M → M → Bool) (md : Meta)
    (A : TwoStage (PK_kem × PK_sig) (MessagePair M) (Packet CT_kem C Sig Meta) Bool σ)
    (b : Bool) : Experiment := do
  let kemKeys ← P.kem.keyGen
  let sigKeys ← P.sig.keyGen
  lrExperiment (fun _ => valid) (fun _ m => P.send kemKeys.1 sigKeys.2 m md) A b
    (kemKeys.1, sigKeys.1)

/-- The signed pipeline IND-CPA experiment has the exact same output distribution as the
KEM–KDF–DEM hybrid IND-CPA experiment against `pipelineToHybridAdversary P.sig md A`. -/
theorem eval_cpaExperiment_eq_hybrid {σ : Type} (valid : M → M → Bool) (md : Meta)
    (A : TwoStage (PK_kem × PK_sig) (MessagePair M) (Packet CT_kem C Sig Meta) Bool σ)
    (b : Bool) :
    ProbComp.eval (P.cpaExperiment valid md A b) =
      ProbComp.eval (P.hybridPKE.cpaExperiment (fun _ => valid)
        (pipelineToHybridAdversary P.sig md A) b) := by
  simp only [cpaExperiment, PKE.cpaExperiment, pipelineToHybridAdversary, hybridPKE_keyGen,
    hybridPKE_encrypt, deriveKEM_encaps, eval_lrExperiment, eval_send, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind]
  congr 1 with kemKeys : 1
  congr 1 with sigKeys : 1
  congr 1 with choice : 1
  split <;> simp only [PMF.bind_map, Function.comp_def]

/-- **Pipeline Confidentiality Bound (Single KEM Distinguisher)** (`main.tex:308–309,317–318`):
for any two-stage IND-CPA adversary `A` against the full Algorithm 1 pipeline, the confidentiality
advantage is bounded by twice the KEM IND-CPA advantage, plus twice the KDF pseudorandomness
advantage, plus the one-time confidentiality advantage of the symmetric cipher. -/
theorem advantage_cpa_le_two_mul {σ : Type} (sampleSS : ProbComp SS) (sampleKey : ProbComp K)
    (valid : M → M → Bool) (md : Meta)
    (A : TwoStage (PK_kem × PK_sig) (MessagePair M) (Packet CT_kem C Sig Meta) Bool σ) :
    let hybAdv := pipelineToHybridAdversary P.sig md A
    let hybDist := KEM.hybridHiddenBitDistinguisher P.cipher valid hybAdv
    let kdfDist := kemToKdfDistinguisher P.kem hybDist
    Experiment.advantage (P.cpaExperiment valid md A false)
        (P.cpaExperiment valid md A true) ≤
      2 * Experiment.advantage
            (P.kem.cpaExperiment sampleSS (kdfComposeDistinguisher P.kdf hybDist) false)
            (P.kem.cpaExperiment sampleSS (kdfComposeDistinguisher P.kdf hybDist) true) +
        2 * Experiment.advantage
              (kdfExperiment sampleSS P.kdf sampleKey kdfDist false)
              (kdfExperiment sampleSS P.kdf sampleKey kdfDist true) +
        Experiment.advantage
          (P.cipher.oneTimeExperiment sampleKey valid
            (KEM.hybridCipherAdversary (deriveKEM P.kem P.kdf) hybAdv) false)
          (P.cipher.oneTimeExperiment sampleKey valid
            (KEM.hybridCipherAdversary (deriveKEM P.kem P.kdf) hybAdv) true) := by
  intro hybAdv hybDist kdfDist
  have hEq :
      Experiment.advantage (P.cpaExperiment valid md A false)
          (P.cpaExperiment valid md A true) =
        Experiment.advantage
          (((deriveKEM P.kem P.kdf).hybrid P.cipher).cpaExperiment
            (fun _ => valid) hybAdv false)
          (((deriveKEM P.kem P.kdf).hybrid P.cipher).cpaExperiment
            (fun _ => valid) hybAdv true) := by
    simp only [Experiment.advantage, eval_cpaExperiment_eq_hybrid, hybridPKE_eq, hybAdv]
  rw [hEq]
  refine (KEM.advantage_hybrid_le_two_mul (deriveKEM P.kem P.kdf) sampleKey P.cipher valid
    hybAdv).trans ?_
  have hKdf := advantage_deriveKEM_cpa_le P.kem P.kdf sampleSS sampleKey hybDist
  calc
    2 * Experiment.advantage ((deriveKEM P.kem P.kdf).cpaExperiment sampleKey hybDist false)
          ((deriveKEM P.kem P.kdf).cpaExperiment sampleKey hybDist true) +
        Experiment.advantage
          (P.cipher.oneTimeExperiment sampleKey valid
            (KEM.hybridCipherAdversary (deriveKEM P.kem P.kdf) hybAdv) false)
          (P.cipher.oneTimeExperiment sampleKey valid
            (KEM.hybridCipherAdversary (deriveKEM P.kem P.kdf) hybAdv) true)
      ≤ 2 * (Experiment.advantage
              (P.kem.cpaExperiment sampleSS (kdfComposeDistinguisher P.kdf hybDist) false)
              (P.kem.cpaExperiment sampleSS (kdfComposeDistinguisher P.kdf hybDist) true) +
            Experiment.advantage
              (kdfExperiment sampleSS P.kdf sampleKey kdfDist false)
              (kdfExperiment sampleSS P.kdf sampleKey kdfDist true)) +
        Experiment.advantage
          (P.cipher.oneTimeExperiment sampleKey valid
            (KEM.hybridCipherAdversary (deriveKEM P.kem P.kdf) hybAdv) false)
          (P.cipher.oneTimeExperiment sampleKey valid
            (KEM.hybridCipherAdversary (deriveKEM P.kem P.kdf) hybAdv) true) := by
        gcongr
    _ = _ := by rw [mul_add]

/-- **Pipeline Confidentiality Bound (Per-Bit KEM Distinguishers)** (`main.tex:308–309,317–318`):
two-distinguisher variant decomposing the confidentiality advantage via
`Cslib.Crypto.KEM.advantage_hybrid_le` and `advantage_deriveKEM_cpa_le`. -/
theorem advantage_cpa_le {σ : Type} (sampleSS : ProbComp SS) (sampleKey : ProbComp K)
    (valid : M → M → Bool) (md : Meta)
    (A : TwoStage (PK_kem × PK_sig) (MessagePair M) (Packet CT_kem C Sig Meta) Bool σ) :
    let hybAdv := pipelineToHybridAdversary P.sig md A
    let dist₀ := KEM.hybridDistinguisher P.cipher valid hybAdv false
    let dist₁ := KEM.hybridDistinguisher P.cipher valid hybAdv true
    Experiment.advantage (P.cpaExperiment valid md A false)
        (P.cpaExperiment valid md A true) ≤
      (Experiment.advantage
          (P.kem.cpaExperiment sampleSS (kdfComposeDistinguisher P.kdf dist₀) false)
          (P.kem.cpaExperiment sampleSS (kdfComposeDistinguisher P.kdf dist₀) true) +
        Experiment.advantage
          (kdfExperiment sampleSS P.kdf sampleKey (kemToKdfDistinguisher P.kem dist₀) false)
          (kdfExperiment sampleSS P.kdf sampleKey (kemToKdfDistinguisher P.kem dist₀) true)) +
      (Experiment.advantage
          (P.kem.cpaExperiment sampleSS (kdfComposeDistinguisher P.kdf dist₁) false)
          (P.kem.cpaExperiment sampleSS (kdfComposeDistinguisher P.kdf dist₁) true) +
        Experiment.advantage
          (kdfExperiment sampleSS P.kdf sampleKey (kemToKdfDistinguisher P.kem dist₁) false)
          (kdfExperiment sampleSS P.kdf sampleKey (kemToKdfDistinguisher P.kem dist₁) true)) +
      Experiment.advantage
        (P.cipher.oneTimeExperiment sampleKey valid
          (KEM.hybridCipherAdversary (deriveKEM P.kem P.kdf) hybAdv) false)
        (P.cipher.oneTimeExperiment sampleKey valid
          (KEM.hybridCipherAdversary (deriveKEM P.kem P.kdf) hybAdv) true) := by
  intro hybAdv dist₀ dist₁
  have hEq :
      Experiment.advantage (P.cpaExperiment valid md A false)
          (P.cpaExperiment valid md A true) =
        Experiment.advantage
          (((deriveKEM P.kem P.kdf).hybrid P.cipher).cpaExperiment
            (fun _ => valid) hybAdv false)
          (((deriveKEM P.kem P.kdf).hybrid P.cipher).cpaExperiment
            (fun _ => valid) hybAdv true) := by
    simp only [Experiment.advantage, eval_cpaExperiment_eq_hybrid, hybridPKE_eq, hybAdv]
  rw [hEq]
  refine (KEM.advantage_hybrid_le (deriveKEM P.kem P.kdf) sampleKey P.cipher valid hybAdv).trans ?_
  have h₀ := advantage_deriveKEM_cpa_le P.kem P.kdf sampleSS sampleKey dist₀
  have h₁ := advantage_deriveKEM_cpa_le P.kem P.kdf sampleSS sampleKey dist₁
  gcongr

end Pipeline

end PipelineConfidentiality

end Papers.arxiv_2606_09412
