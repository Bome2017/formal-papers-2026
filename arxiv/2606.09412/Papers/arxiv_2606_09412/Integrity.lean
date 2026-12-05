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

public import Papers.arxiv_2606_09412.Confidentiality
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap

/-!
# Integrity, Authenticity, Tampering Detection, and Metadata Remediation

This module formalizes the active network-attacker security analysis, the metadata manipulation
limitation, and the authenticated-metadata remediation of `arXiv:2606.09412`
(Sections 6.1–6.4, 8.4, and 10, `main.tex:274–328,444–446,473`).

1. **Ciphertext Tampering, Random Corruption, Truncation, and Replay-Based Modification**
   (`main.tex:282–298,311–315`): We define an active network attacker (`NetworkAttacker`) that
   adaptively observes honestly transmitted packets and submits a tampered packet. Any accepted
   packet whose encrypted payload `ctAes` was not emitted by the hospital reduces black-box to an
   EUF-CMA forgery against the signature scheme (`Pipeline.succProbability_tampering_le_eufCma`).
2. **Metadata Manipulation Limitation** (`main.tex:299–300,325,444–446`): Because Algorithm 1
   signs only `ctAes` and excludes `metadata`, an explicit one-query attacker
   (`metadataTamperingAttacker`) modifies metadata on an intercepted honest packet and breaks
   full-packet integrity with exact probability `1`
   (`Pipeline.succProbability_fullPacketIntegrity_metadataAttacker_eq_one`).
3. **Authenticated-Packet Remediation** (`main.tex:325,473`): Signing the complete tuple
   `(ctKem, ctAes, metadata)` (`AuthPipeline`) preserves end-to-end correctness
   (`AuthPipeline.correct`) and the exact IND-CPA confidentiality bound
   (`AuthPipeline.advantage_cpa_le_two_mul`), while reducing tampering of any packet component
   (`ctKem`, `ctAes`, or `metadata`) to EUF-CMA
   (`AuthPipeline.succProbability_tampering_le_eufCma`).

## Main definitions

* `Papers.arxiv_2606_09412.NetworkAttacker`: active network attacker with adaptive send-oracle
  access (`main.tex:276–280`).
* `Papers.arxiv_2606_09412.Pipeline.ciphertextTamperingExperiment`,
  `Papers.arxiv_2606_09412.tamperingToForger`: active ciphertext-tampering experiment and its
  black-box EUF-CMA reduction.
* `Papers.arxiv_2606_09412.Pipeline.fullPacketIntegrityExperiment`,
  `Papers.arxiv_2606_09412.metadataTamperingAttacker`: full-packet integrity game and explicit
  one-query metadata-tampering attacker.
* `Papers.arxiv_2606_09412.AuthPipeline`: remediated pipeline authenticating `(ctKem, ctAes, md)`.

## Main results

* `Papers.arxiv_2606_09412.Pipeline.succProbability_tampering_le_eufCma`: active tampering of
  `ctAes` (ciphertext tampering, random corruption, truncation, replay-based modification) succeeds
  with probability at most the signature scheme's EUF-CMA forgery probability.
* `Papers.arxiv_2606_09412.Pipeline.succProbability_fullPacketIntegrity_metadataAttacker_eq_one`:
  metadata-only manipulation succeeds with probability `1` on any correct Algorithm 1 pipeline
  when two distinct metadata values exist.
* `Papers.arxiv_2606_09412.AuthPipeline.correct`,
  `Papers.arxiv_2606_09412.AuthPipeline.succProbability_tampering_le_eufCma`,
  `Papers.arxiv_2606_09412.AuthPipeline.advantage_cpa_le_two_mul`: correctness, full-packet
  integrity, and confidentiality of the authenticated-metadata remediation.
-/

public section

namespace Papers.arxiv_2606_09412

open Cslib Cslib.Crypto Cslib.Probability

/-! ### Active Network Attacker Model (Section 6.1–6.2) -/

/-- A network-level attacker (`main.tex:276–280`) receives the public keys `(pkKem, pkSig)`, may
adaptively observe honestly transmitted packets by querying the hospital send oracle on
`(file, metadata)`, and outputs a candidate tampered packet. -/
abbrev NetworkAttacker (PK_kem PK_sig M Meta CT_kem C Sig : Type) :=
  (PK_kem × PK_sig) →
    ProbOracleComp (fun _ : M × Meta => Packet CT_kem C Sig Meta) (Packet CT_kem C Sig Meta)

section PipelineIntegrity

variable {PK_kem SK_kem CT_kem SS K M C PK_sig SK_sig Sig Meta : Type}

/-- Black-box reduction transforming a network attacker `A` against Algorithm 1 into an EUF-CMA
forger against the digital signature scheme `S` (`main.tex:287–298,311–315`): the reduction
generates a gateway KEM key pair locally, answers each send-oracle query by running KEM
encapsulation and symmetric encryption locally and querying the external signing oracle on
`ctAes`, and outputs `(pkt'.ctAes, pkt'.sig)`. -/
def tamperingToForger (E : KEM PK_kem SK_kem CT_kem SS) (kdf : SS → K)
    (D : Cipher K M C) (A : NetworkAttacker PK_kem PK_sig M Meta CT_kem C Sig) :
    Signature.Forger PK_sig C Sig := fun pkSig => do
  let kemKeys ← ProbOracleComp.sample E.keyGen
  let res ← (OracleComp.interpret
    (OracleComp.sumHandler
      (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
      (fun q : M × Meta =>
        StateT.lift (m := ProbOracleComp (fun _ : C => Sig)) (σ := Unit) do
          let ck ← ProbOracleComp.sample (E.encaps kemKeys.1)
          let ctAes ← ProbOracleComp.sample (D.encrypt (kdf ck.2) q.1)
          let σ ← ProbOracleComp.query ctAes
          return ⟨ck.1, ctAes, σ, q.2⟩))
    (A (kemKeys.1, pkSig))).run ()
  return (res.1.ctAes, res.1.sig)

namespace Pipeline

variable (P : Pipeline PK_kem SK_kem CT_kem SS K M C PK_sig SK_sig Sig Meta)

/-- Active ciphertext-tampering experiment (`main.tex:282–298,311–315`): the attacker wins iff
the receiver accepts a packet whose encrypted payload `ctAes` was never produced by an honest
send query (capturing ciphertext tampering, random corruption, truncation, and replay-based
modification). -/
def ciphertextTamperingExperiment [DecidableEq C]
    (A : NetworkAttacker PK_kem PK_sig M Meta CT_kem C Sig) : Experiment := do
  let kemKeys ← P.kem.keyGen
  let sigKeys ← P.sig.keyGen
  let (pkt, log) ← (A (kemKeys.1, sigKeys.1)).runLog
    fun q => P.send kemKeys.1 sigKeys.2 q.1 q.2
  return (P.receive kemKeys.2 sigKeys.1 pkt).isSome &&
    decide (pkt.ctAes ∉ log.map fun entry => entry.2.ctAes)

private theorem runWith_tamperingToForger_step (pkKem : PK_kem) (skSig : SK_sig)
    (q : M × Meta) (log : List ((M × Meta) × Packet CT_kem C Sig Meta)) :
    ((ProbComp.eval (P.send pkKem skSig q.1 q.2)).map
        fun pkt => (pkt, log ++ [(q, pkt)])).map
      (fun p => (p.1, ((), p.2.map fun entry => (entry.2.ctAes, entry.2.sig)))) =
    (ProbOracleComp.runWith
      (fun (m : C) (s : List (C × Sig)) =>
        (ProbComp.eval (P.sig.sign skSig m)).map fun σ => (σ, s ++ [(m, σ)]))
      ((StateT.lift (m := ProbOracleComp (fun _ : C => Sig)) (σ := Unit) do
        let ck ← ProbOracleComp.sample (P.kem.encaps pkKem)
        let ctAes ← ProbOracleComp.sample (P.cipher.encrypt (P.kdf ck.2) q.1)
        let σ ← ProbOracleComp.query ctAes
        return (⟨ck.1, ctAes, σ, q.2⟩ : Packet CT_kem C Sig Meta)).run ())
      (log.map fun entry => (entry.2.ctAes, entry.2.sig))).map
      fun ⟨⟨a, b⟩, c⟩ => (a, b, c) := by
  let O : (m : C) → StateT (List (C × Sig)) ProbComp Sig :=
    fun m s => (fun σ => (σ, s ++ [(m, σ)])) <$> P.sig.sign skSig m
  have hO : (fun (m : C) (s : List (C × Sig)) =>
      (ProbComp.eval (P.sig.sign skSig m)).map fun σ => (σ, s ++ [(m, σ)])) =
      fun m s => ProbComp.eval (O m s) := by
    funext m s
    simp [O, ProbComp.eval_map]
  rw [hO, ← ProbOracleComp.eval_runState]
  simp only [StateT.run_lift, ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
    ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure]
  simp only [O, StateT.run, eval_send, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map,
    PMF.map_bind, PMF.bind_map, PMF.map_comp, PMF.bind_bind, PMF.pure_bind, PMF.pure_map,
    Function.comp_def, List.map_append, List.map_cons, List.map_nil]
  rfl

private theorem eval_eufCma_tamperingToForger [Inhabited Sig] [DecidableEq C]
    (A : NetworkAttacker PK_kem PK_sig M Meta CT_kem C Sig) :
    ProbComp.eval (P.sig.eufCmaExperiment (tamperingToForger P.kem P.kdf P.cipher A)) =
      (ProbComp.eval P.kem.keyGen).bind fun kemKeys =>
        (ProbComp.eval P.sig.keyGen).bind fun sigKeys =>
          (ProbComp.eval ((A (kemKeys.1, sigKeys.1)).runLog
            fun q => P.send kemKeys.1 sigKeys.2 q.1 q.2)).map fun ⟨pkt, log⟩ =>
              P.sig.verify sigKeys.1 pkt.ctAes pkt.sig &&
                decide (pkt.ctAes ∉ log.map fun entry => entry.2.ctAes) := by
  rw [Signature.Scheme.eufCmaExperiment, eval_forgeExperiment_eq]
  have hSwap :
      (ProbComp.eval P.sig.keyGen).bind (fun sigKeys =>
        (ProbComp.eval P.kem.keyGen).bind (fun kemKeys =>
          (ProbComp.eval ((A (kemKeys.1, sigKeys.1)).runLog
            fun q => P.send kemKeys.1 sigKeys.2 q.1 q.2)).map fun p =>
              P.sig.verify sigKeys.1 p.1.ctAes p.1.sig &&
                decide (p.1.ctAes ∉ p.2.map fun entry => entry.2.ctAes))) =
      (ProbComp.eval P.kem.keyGen).bind (fun kemKeys =>
        (ProbComp.eval P.sig.keyGen).bind (fun sigKeys =>
          (ProbComp.eval ((A (kemKeys.1, sigKeys.1)).runLog
            fun q => P.send kemKeys.1 sigKeys.2 q.1 q.2)).map fun p =>
              P.sig.verify sigKeys.1 p.1.ctAes p.1.sig &&
                decide (p.1.ctAes ∉ p.2.map fun entry => entry.2.ctAes))) :=
    PMF.bind_comm _ _ _
  rw [← hSwap]
  congr 1
  funext ⟨pkSig, skSig⟩
  dsimp only
  have hLog :
      (tamperingToForger P.kem P.kdf P.cipher A pkSig).runLogWith
          (Signer.ofSign P.sig.sign skSig) =
        (tamperingToForger P.kem P.kdf P.cipher A pkSig).runLog (P.sig.sign skSig) :=
    ProbOracleComp.runLogWith_some _ _
  rw [hLog]
  simp only [tamperingToForger, ProbOracleComp.runLog, ProbOracleComp.runState_bind,
    ProbOracleComp.runState_sample, ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_lift,
    StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.bind_bind,
    PMF.pure_bind]
  congr 1
  funext ⟨pkKem, skKem⟩
  have hRun :=
    ProbOracleComp.eval_runState
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
          (fun q : M × Meta =>
            StateT.lift (m := ProbOracleComp (fun _ : C => Sig)) (σ := Unit) do
              let ck ← ProbOracleComp.sample (P.kem.encaps pkKem)
              let ctAes ← ProbOracleComp.sample (P.cipher.encrypt (P.kdf ck.2) q.1)
              let σ ← ProbOracleComp.query ctAes
              return (⟨ck.1, ctAes, σ, q.2⟩ : Packet CT_kem C Sig Meta)))
        (A (pkKem, pkSig))).run ())
      (fun (m : C) (log : List (C × Sig)) =>
        (fun σ => (σ, log ++ [(m, σ)])) <$> P.sig.sign skSig m)
      []
  have hLHS :
      ProbComp.eval
        (((OracleComp.interpret
          (OracleComp.sumHandler
            (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
            (fun q : M × Meta =>
              StateT.lift (m := ProbOracleComp (fun _ : C => Sig)) (σ := Unit) do
                let ck ← ProbOracleComp.sample (P.kem.encaps pkKem)
                let ctAes ← ProbOracleComp.sample (P.cipher.encrypt (P.kdf ck.2) q.1)
                let σ ← ProbOracleComp.query ctAes
                return (⟨ck.1, ctAes, σ, q.2⟩ : Packet CT_kem C Sig Meta)))
          (A (pkKem, pkSig))).run ()).runState
          (fun m log => (fun σ => (σ, log ++ [(m, σ)])) <$> P.sig.sign skSig m) |>.run []) =
      (ProbOracleComp.runWith
        (fun (q : M × Meta) (log : List ((M × Meta) × Packet CT_kem C Sig Meta)) =>
          (ProbComp.eval (P.send pkKem skSig q.1 q.2)).map fun pkt => (pkt, log ++ [(q, pkt)]))
        (A (pkKem, pkSig)) []).map
        (fun ⟨pkt, log⟩ => ((pkt, ()), log.map fun entry => (entry.2.ctAes, entry.2.sig))) := by
    rw [hRun]
    simp only [ProbComp.eval_map]
    rw [ProbOracleComp.runWith_run_interpret]
    have hMap :=
      ProbOracleComp.runWith_map_state
        (fun (q : M × Meta) (log : List ((M × Meta) × Packet CT_kem C Sig Meta)) =>
          (ProbComp.eval (P.send pkKem skSig q.1 q.2)).map fun pkt => (pkt, log ++ [(q, pkt)]))
        (fun q state =>
          (ProbOracleComp.runWith
            (fun (m : C) (s : List (C × Sig)) =>
              (ProbComp.eval (P.sig.sign skSig m)).map fun σ => (σ, s ++ [(m, σ)]))
            ((StateT.lift (m := ProbOracleComp (fun _ : C => Sig)) (σ := Unit) do
              let ck ← ProbOracleComp.sample (P.kem.encaps pkKem)
              let ctAes ← ProbOracleComp.sample (P.cipher.encrypt (P.kdf ck.2) q.1)
              let σ ← ProbOracleComp.query ctAes
              return (⟨ck.1, ctAes, σ, q.2⟩ : Packet CT_kem C Sig Meta)).run ())
            state.2).map fun ⟨⟨a, b⟩, c⟩ => (a, b, c))
        (fun log => ((), log.map fun entry => (entry.2.ctAes, entry.2.sig)))
        (fun q log => P.runWith_tamperingToForger_step pkKem skSig q log)
        (A (pkKem, pkSig)) []
    simp only [List.map_nil] at hMap
    rw [← hMap, PMF.map_comp]
    rfl
  rw [hLHS]
  have hRHS :=
    ProbOracleComp.eval_runState (A (pkKem, pkSig))
      (fun (q : M × Meta) (log : List ((M × Meta) × Packet CT_kem C Sig Meta)) =>
        (fun pkt => (pkt, log ++ [(q, pkt)])) <$> P.send pkKem skSig q.1 q.2)
      []
  simp only [ProbComp.eval_map] at hRHS ⊢
  rw [hRHS]
  simp only [PMF.bind_map, freshMessage, Function.comp_def, List.map_map, PMF.pure_map]
  rfl

/-- **Ciphertext Integrity and Authenticity Reduction (Section 6.2–6.3)**
(`main.tex:282–298,311–315`): the probability that any active network attacker produces an
accepted packet with a modified encrypted payload `ctAes` (ciphertext tampering, random
corruption, truncation, or replay-based modification) is at most the EUF-CMA forgery probability
of `tamperingToForger` against `P.sig`. -/
theorem succProbability_tampering_le_eufCma [Inhabited Sig] [DecidableEq C]
    (A : NetworkAttacker PK_kem PK_sig M Meta CT_kem C Sig) :
    (P.ciphertextTamperingExperiment A).succProbability ≤
      (P.sig.eufCmaExperiment (tamperingToForger P.kem P.kdf P.cipher A)).succProbability := by
  apply Game.succProbability_mono
  rw [P.eval_eufCma_tamperingToForger A]
  simp only [ciphertextTamperingExperiment, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map]
  refine PMF.bind_apply_mono_on_support _ _ fun kemKeys _ =>
    PMF.bind_apply_mono_on_support _ _ fun sigKeys _ =>
      PMF.bind_apply_mono_on_support _ _ fun ⟨pkt, log⟩ _ => ?_
  cases hrec : (P.receive kemKeys.2 sigKeys.1 pkt).isSome with
  | false => simp
  | true =>
    have hv := P.verify_eq_true_of_receive_isSome hrec
    simp [hv]

/-! ### Metadata Manipulation Limitation (Sections 6.2, 6.4, 8.4) -/

/-- Full-packet integrity experiment (`main.tex:299–300,325,444–446`): the attacker wins iff the
receiver accepts a packet whose `(ctAes, metadata)` pair was never emitted by an honest send
query. -/
def fullPacketIntegrityExperiment [DecidableEq C] [DecidableEq Meta]
    (A : NetworkAttacker PK_kem PK_sig M Meta CT_kem C Sig) : Experiment := do
  let kemKeys ← P.kem.keyGen
  let sigKeys ← P.sig.keyGen
  let (pkt, log) ← (A (kemKeys.1, sigKeys.1)).runLog
    fun q => P.send kemKeys.1 sigKeys.2 q.1 q.2
  return (P.receive kemKeys.2 sigKeys.1 pkt).isSome &&
    decide ((pkt.ctAes, pkt.metadata) ∉ log.map fun entry => (entry.2.ctAes, entry.2.metadata))

/-- Explicit one-query metadata manipulation attacker (`main.tex:299–300,446`): intercept a single
honest packet for `(file, md₀)` and replace its metadata with `md₁` without altering `ctAes` or
`sig`. -/
def metadataTamperingAttacker (file : M) (md₀ md₁ : Meta) :
    NetworkAttacker PK_kem PK_sig M Meta CT_kem C Sig := fun _ => do
  let pkt ← ProbOracleComp.query (file, md₀)
  return pkt.withMetadata md₁

/-- **Metadata Manipulation Succeeds Deterministically** (`main.tex:299–300,325,444–446`): on any
correct Algorithm 1 pipeline and any two distinct metadata values `md₀ ≠ md₁`, the one-query
attacker `metadataTamperingAttacker file md₀ md₁` breaks full-packet integrity with probability
`1`. -/
theorem eval_fullPacketIntegrity_metadataAttacker [DecidableEq C] [DecidableEq Meta]
    (hKem : P.kem.Correct) (hCipher : P.cipher.Correct) (hSig : P.sig.Correct)
    (file : M) {md₀ md₁ : Meta} (hne : md₀ ≠ md₁) :
    ProbComp.eval (P.fullPacketIntegrityExperiment (metadataTamperingAttacker file md₀ md₁)) =
      PMF.pure true := by
  have hStep : ∀ kemKeys ∈ (ProbComp.eval P.kem.keyGen).support,
      ∀ sigKeys ∈ (ProbComp.eval P.sig.keyGen).support,
        ∀ pkt ∈ (ProbComp.eval (P.send kemKeys.1 sigKeys.2 file md₀)).support,
          ((P.receive kemKeys.2 sigKeys.1 (pkt.withMetadata md₁)).isSome &&
            decide ((pkt.ctAes, md₁) ∉ [(pkt.ctAes, pkt.metadata)])) = true := by
    intro kemKeys hKemKeys sigKeys hSigKeys pkt hpkt
    have hRec := P.correct hKem hCipher hSig kemKeys hKemKeys sigKeys hSigKeys file md₀ pkt hpkt
    have hMeta : pkt.metadata = md₀ := (P.exists_decaps_decrypt_of_receive_eq_some hRec).2.1
    rw [P.receive_withMetadata, hRec, Option.map_some, Option.isSome_some, Bool.true_and, hMeta]
    simp [hne.symm]
  simp only [fullPacketIntegrityExperiment, metadataTamperingAttacker, ProbOracleComp.runLog,
    ProbOracleComp.runState_bind, ProbOracleComp.runState_query, ProbOracleComp.runState_pure,
    StateT.run_bind, StateT.run_pure]
  simp only [StateT.run, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map,
    PMF.bind_bind, PMF.bind_map, PMF.pure_bind, List.nil_append, List.map_cons,
    List.map_nil, Packet.withMetadata_ctAes, Packet.withMetadata_metadata, Function.comp_def]
  have hCon : ∀ {α : Type} (p : PMF α) (f : α → PMF Bool),
      (∀ a ∈ p.support, f a = PMF.pure true) → p.bind f = PMF.pure true := by
    intro α p f hf
    calc
      p.bind f = p.bind (fun _ => PMF.pure true) := PMF.bind_congr_on_support p f _ hf
      _ = PMF.pure true := PMF.bind_const p (PMF.pure true)
  refine hCon _ _ fun kemKeys hKemKeys =>
    hCon _ _ fun sigKeys hSigKeys =>
      hCon _ _ fun pkt hpkt => ?_
  rw [hStep kemKeys hKemKeys sigKeys hSigKeys pkt hpkt]

/-- Exact probability-`1` metadata manipulation attack corollary (`main.tex:299–300,444–446`). -/
theorem succProbability_fullPacketIntegrity_metadataAttacker_eq_one
    [DecidableEq C] [DecidableEq Meta]
    (hKem : P.kem.Correct) (hCipher : P.cipher.Correct) (hSig : P.sig.Correct)
    (file : M) {md₀ md₁ : Meta} (hne : md₀ ≠ md₁) :
    (P.fullPacketIntegrityExperiment (metadataTamperingAttacker file md₀ md₁)).succProbability =
      1 := by
  simp [Experiment.succProbability, Game.succProbability,
    P.eval_fullPacketIntegrity_metadataAttacker hKem hCipher hSig file hne]

end Pipeline

end PipelineIntegrity

/-! ### Authenticated-Packet Remediation (Section 6.4 & Section 10 Future Work) -/

section AuthenticatedMetadataRemediation

/-- Remediated pharmacovigilance pipeline (`main.tex:325,473`) in which the digital signature
covers the full packet body `(ctKem, ctAes, metadata)` rather than `ctAes` alone, preventing
both metadata manipulation and KEM-ciphertext substitution while preserving confidentiality. -/
@[ext]
structure AuthPipeline (PK_kem SK_kem CT_kem SS K M C PK_sig SK_sig Sig Meta : Type) where
  /-- Post-quantum key encapsulation mechanism (ML-KEM-768). -/
  kem : KEM PK_kem SK_kem CT_kem SS
  /-- Key derivation function (HKDF-SHA-256). -/
  kdf : SS → K
  /-- Symmetric authenticated cipher (AES-256-GCM). -/
  cipher : Cipher K M C
  /-- Digital signature scheme authenticating `(ctKem, ctAes, metadata)` (ML-DSA-65). -/
  sig : Signature.Scheme PK_sig SK_sig (CT_kem × C × Meta) Sig

namespace AuthPipeline

variable {PK_kem SK_kem CT_kem SS K M C PK_sig SK_sig Sig Meta : Type}
variable (P : AuthPipeline PK_kem SK_kem CT_kem SS K M C PK_sig SK_sig Sig Meta)

/-- Underlying KEM–KDF–DEM hybrid PKE scheme of `AuthPipeline`. -/
def hybridPKE : PKE PK_kem SK_kem M (CT_kem × C) :=
  (deriveKEM P.kem P.kdf).hybrid P.cipher

theorem hybridPKE_eq : P.hybridPKE = (deriveKEM P.kem P.kdf).hybrid P.cipher := by rfl

/-- Sender side of `AuthPipeline` (`main.tex:325,473`): signs `(ctKem, ctAes, md)`. -/
def send (pkKem : PK_kem) (skSig : SK_sig) (file : M) (md : Meta) :
    ProbComp (Packet CT_kem C Sig Meta) := do
  let (ctKem, ss) ← P.kem.encaps pkKem
  let ctAes ← P.cipher.encrypt (P.kdf ss) file
  let σ ← P.sig.sign skSig (ctKem, ctAes, md)
  return ⟨ctKem, ctAes, σ, md⟩

/-- Receiver side of `AuthPipeline` (`main.tex:325,473`): verifies the signature on
`(pkt.ctKem, pkt.ctAes, pkt.metadata)` before decapsulating and decrypting. -/
def receive (skKem : SK_kem) (pkSig : PK_sig) (pkt : Packet CT_kem C Sig Meta) :
    Option (M × Meta) :=
  if P.sig.verify pkSig (pkt.ctKem, pkt.ctAes, pkt.metadata) pkt.sig then
    (P.kem.decaps skKem pkt.ctKem).bind fun ss =>
      (P.cipher.decrypt (P.kdf ss) pkt.ctAes).map fun file => (file, pkt.metadata)
  else
    none

/-- Signature verification failure rejects a packet in `AuthPipeline`. -/
theorem receive_eq_none_of_verify_false (skKem : SK_kem) (pkSig : PK_sig)
    (pkt : Packet CT_kem C Sig Meta)
    (h : P.sig.verify pkSig (pkt.ctKem, pkt.ctAes, pkt.metadata) pkt.sig = false) :
    P.receive skKem pkSig pkt = none := by
  simp [receive, h]

/-- Valid signature, KEM decapsulation, and symmetric decryption recover `(file, pkt.metadata)`
in `AuthPipeline`. -/
theorem receive_eq_some_of_valid (skKem : SK_kem) (pkSig : PK_sig)
    (pkt : Packet CT_kem C Sig Meta) {ss : SS} {file : M}
    (hVer : P.sig.verify pkSig (pkt.ctKem, pkt.ctAes, pkt.metadata) pkt.sig = true)
    (hDec : P.kem.decaps skKem pkt.ctKem = some ss)
    (hPlain : P.cipher.decrypt (P.kdf ss) pkt.ctAes = some file) :
    P.receive skKem pkSig pkt = some (file, pkt.metadata) := by
  simp [receive, hVer, hDec, hPlain]

/-- Any accepted packet in `AuthPipeline` passes signature verification on the full authenticated
tuple `(pkt.ctKem, pkt.ctAes, pkt.metadata)`. -/
theorem verify_eq_true_of_receive_isSome {skKem : SK_kem} {pkSig : PK_sig}
    {pkt : Packet CT_kem C Sig Meta} (h : (P.receive skKem pkSig pkt).isSome = true) :
    P.sig.verify pkSig (pkt.ctKem, pkt.ctAes, pkt.metadata) pkt.sig = true := by
  cases hv : P.sig.verify pkSig (pkt.ctKem, pkt.ctAes, pkt.metadata) pkt.sig with
  | true => rfl
  | false => simp [receive, hv] at h

/-- **End-to-End Correctness of `AuthPipeline`** (`main.tex:325,473`). -/
theorem correct (hKem : P.kem.Correct) (hCipher : P.cipher.Correct) (hSig : P.sig.Correct) :
    ∀ kemKeys ∈ (ProbComp.eval P.kem.keyGen).support,
      ∀ sigKeys ∈ (ProbComp.eval P.sig.keyGen).support,
        ∀ file md,
          ∀ pkt ∈ (ProbComp.eval (P.send kemKeys.1 sigKeys.2 file md)).support,
            P.receive kemKeys.2 sigKeys.1 pkt = some (file, md) := by
  intro kemKeys hKemKeys sigKeys hSigKeys file md pkt hpkt
  simp only [send, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.support_pure, Set.mem_singleton_iff] at hpkt
  obtain ⟨⟨ctKem, ss⟩, hEnc, ctAes, hCt, σ, hSig', rfl⟩ := hpkt
  have hDec : P.kem.decaps kemKeys.2 ctKem = some ss := hKem kemKeys hKemKeys (ctKem, ss) hEnc
  have hPlain : P.cipher.decrypt (P.kdf ss) ctAes = some file := hCipher (P.kdf ss) file ctAes hCt
  have hVer : P.sig.verify sigKeys.1 (ctKem, ctAes, md) σ = true :=
    hSig sigKeys hSigKeys (ctKem, ctAes, md) σ hSig'
  simp only [receive, hVer, ↓reduceIte, hDec, Option.bind_some, hPlain, Option.map_some]

/-- Full-packet tampering experiment for `AuthPipeline`: the attacker wins iff the receiver accepts
a packet whose `(ctKem, ctAes, metadata)` tuple was never emitted by an honest send query. -/
def packetTamperingExperiment [DecidableEq CT_kem] [DecidableEq C] [DecidableEq Meta]
    (A : NetworkAttacker PK_kem PK_sig M Meta CT_kem C Sig) : Experiment := do
  let kemKeys ← P.kem.keyGen
  let sigKeys ← P.sig.keyGen
  let (pkt, log) ← (A (kemKeys.1, sigKeys.1)).runLog
    fun q => P.send kemKeys.1 sigKeys.2 q.1 q.2
  return (P.receive kemKeys.2 sigKeys.1 pkt).isSome &&
    decide ((pkt.ctKem, pkt.ctAes, pkt.metadata) ∉
      log.map fun entry => (entry.2.ctKem, entry.2.ctAes, entry.2.metadata))

/-- Black-box EUF-CMA reduction for `AuthPipeline`: maps any tampering of `ctKem`, `ctAes`, or
`metadata` to a signature forgery on `(CT_kem × C × Meta)`. -/
def tamperingToForger (E : KEM PK_kem SK_kem CT_kem SS) (kdf : SS → K)
    (D : Cipher K M C) (A : NetworkAttacker PK_kem PK_sig M Meta CT_kem C Sig) :
    Signature.Forger PK_sig (CT_kem × C × Meta) Sig := fun pkSig => do
  let kemKeys ← ProbOracleComp.sample E.keyGen
  let res ← (OracleComp.interpret
    (OracleComp.sumHandler
      (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
      (fun q : M × Meta =>
        StateT.lift (m := ProbOracleComp (fun _ : CT_kem × C × Meta => Sig)) (σ := Unit) do
          let ck ← ProbOracleComp.sample (E.encaps kemKeys.1)
          let ctAes ← ProbOracleComp.sample (D.encrypt (kdf ck.2) q.1)
          let σ ← ProbOracleComp.query (ck.1, ctAes, q.2)
          return ⟨ck.1, ctAes, σ, q.2⟩))
    (A (kemKeys.1, pkSig))).run ()
  return ((res.1.ctKem, res.1.ctAes, res.1.metadata), res.1.sig)

private theorem runWith_authTamperingToForger_step (pkKem : PK_kem) (skSig : SK_sig)
    (q : M × Meta) (log : List ((M × Meta) × Packet CT_kem C Sig Meta)) :
    ((ProbComp.eval (P.send pkKem skSig q.1 q.2)).map
        fun pkt => (pkt, log ++ [(q, pkt)])).map
      (fun p => (p.1, ((),
        p.2.map fun entry => ((entry.2.ctKem, entry.2.ctAes, entry.2.metadata), entry.2.sig)))) =
    (ProbOracleComp.runWith
      (fun (m : CT_kem × C × Meta) (s : List ((CT_kem × C × Meta) × Sig)) =>
        (ProbComp.eval (P.sig.sign skSig m)).map fun σ => (σ, s ++ [(m, σ)]))
      ((StateT.lift (m := ProbOracleComp (fun _ : CT_kem × C × Meta => Sig)) (σ := Unit) do
        let ck ← ProbOracleComp.sample (P.kem.encaps pkKem)
        let ctAes ← ProbOracleComp.sample (P.cipher.encrypt (P.kdf ck.2) q.1)
        let σ ← ProbOracleComp.query (ck.1, ctAes, q.2)
        return (⟨ck.1, ctAes, σ, q.2⟩ : Packet CT_kem C Sig Meta)).run ())
      (log.map fun entry => ((entry.2.ctKem, entry.2.ctAes, entry.2.metadata), entry.2.sig))).map
      fun ⟨⟨a, b⟩, c⟩ => (a, b, c) := by
  let O : (m : CT_kem × C × Meta) → StateT (List ((CT_kem × C × Meta) × Sig)) ProbComp Sig :=
    fun m s => (fun σ => (σ, s ++ [(m, σ)])) <$> P.sig.sign skSig m
  have hO : (fun (m : CT_kem × C × Meta) (s : List ((CT_kem × C × Meta) × Sig)) =>
      (ProbComp.eval (P.sig.sign skSig m)).map fun σ => (σ, s ++ [(m, σ)])) =
      fun m s => ProbComp.eval (O m s) := by
    funext m s
    simp [O, ProbComp.eval_map]
  rw [hO, ← ProbOracleComp.eval_runState]
  simp only [StateT.run_lift, ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
    ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure]
  simp only [O, StateT.run, send, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map,
    PMF.map_bind, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, PMF.pure_map,
    Function.comp_def, List.map_append, List.map_cons, List.map_nil]

/-- **Full-Packet Integrity Reduction for `AuthPipeline`** (`main.tex:325,473`): modifying any
component (`ctKem`, `ctAes`, or `metadata`) of a transmitted packet reduces black-box to an
EUF-CMA forgery against `P.sig`. -/
theorem succProbability_tampering_le_eufCma
    [Inhabited Sig] [DecidableEq CT_kem] [DecidableEq C] [DecidableEq Meta]
    (A : NetworkAttacker PK_kem PK_sig M Meta CT_kem C Sig) :
    (P.packetTamperingExperiment A).succProbability ≤
      (P.sig.eufCmaExperiment (tamperingToForger P.kem P.kdf P.cipher A)).succProbability := by
  have hEval :
      ProbComp.eval (P.sig.eufCmaExperiment (tamperingToForger P.kem P.kdf P.cipher A)) =
        (ProbComp.eval P.kem.keyGen).bind fun kemKeys =>
          (ProbComp.eval P.sig.keyGen).bind fun sigKeys =>
            (ProbComp.eval ((A (kemKeys.1, sigKeys.1)).runLog
              fun q => P.send kemKeys.1 sigKeys.2 q.1 q.2)).map fun ⟨pkt, log⟩ =>
                P.sig.verify sigKeys.1 (pkt.ctKem, pkt.ctAes, pkt.metadata) pkt.sig &&
                  decide ((pkt.ctKem, pkt.ctAes, pkt.metadata) ∉
                    log.map fun entry => (entry.2.ctKem, entry.2.ctAes, entry.2.metadata)) := by
    rw [Signature.Scheme.eufCmaExperiment, eval_forgeExperiment_eq]
    have hSwap :
        (ProbComp.eval P.sig.keyGen).bind (fun sigKeys =>
          (ProbComp.eval P.kem.keyGen).bind (fun kemKeys =>
            (ProbComp.eval ((A (kemKeys.1, sigKeys.1)).runLog
              fun q => P.send kemKeys.1 sigKeys.2 q.1 q.2)).map fun p =>
                P.sig.verify sigKeys.1 (p.1.ctKem, p.1.ctAes, p.1.metadata) p.1.sig &&
                  decide ((p.1.ctKem, p.1.ctAes, p.1.metadata) ∉
                    p.2.map fun entry => (entry.2.ctKem, entry.2.ctAes, entry.2.metadata)))) =
        (ProbComp.eval P.kem.keyGen).bind (fun kemKeys =>
          (ProbComp.eval P.sig.keyGen).bind (fun sigKeys =>
            (ProbComp.eval ((A (kemKeys.1, sigKeys.1)).runLog
              fun q => P.send kemKeys.1 sigKeys.2 q.1 q.2)).map fun p =>
                P.sig.verify sigKeys.1 (p.1.ctKem, p.1.ctAes, p.1.metadata) p.1.sig &&
                  decide ((p.1.ctKem, p.1.ctAes, p.1.metadata) ∉
                    p.2.map fun entry => (entry.2.ctKem, entry.2.ctAes, entry.2.metadata)))) :=
      PMF.bind_comm _ _ _
    rw [← hSwap]
    congr 1
    funext ⟨pkSig, skSig⟩
    dsimp only
    have hLog :
        (tamperingToForger P.kem P.kdf P.cipher A pkSig).runLogWith
            (Signer.ofSign P.sig.sign skSig) =
          (tamperingToForger P.kem P.kdf P.cipher A pkSig).runLog (P.sig.sign skSig) :=
      ProbOracleComp.runLogWith_some _ _
    rw [hLog]
    simp only [tamperingToForger, ProbOracleComp.runLog, ProbOracleComp.runState_bind,
      ProbOracleComp.runState_sample, ProbOracleComp.runState_pure, StateT.run_bind,
      StateT.run_lift, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
      PMF.bind_bind, PMF.pure_bind]
    congr 1
    funext ⟨pkKem, skKem⟩
    have hRun :=
      ProbOracleComp.eval_runState
        ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
            (fun q : M × Meta =>
              StateT.lift (m := ProbOracleComp (fun _ : CT_kem × C × Meta => Sig)) (σ := Unit) do
                let ck ← ProbOracleComp.sample (P.kem.encaps pkKem)
                let ctAes ← ProbOracleComp.sample (P.cipher.encrypt (P.kdf ck.2) q.1)
                let σ ← ProbOracleComp.query (ck.1, ctAes, q.2)
                return (⟨ck.1, ctAes, σ, q.2⟩ : Packet CT_kem C Sig Meta)))
          (A (pkKem, pkSig))).run ())
        (fun (m : CT_kem × C × Meta) (log : List ((CT_kem × C × Meta) × Sig)) =>
          (fun σ => (σ, log ++ [(m, σ)])) <$> P.sig.sign skSig m)
        []
    have hLHS :
        ProbComp.eval
          (((OracleComp.interpret
            (OracleComp.sumHandler
              (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
              (fun q : M × Meta =>
                StateT.lift (m := ProbOracleComp (fun _ : CT_kem × C × Meta => Sig)) (σ := Unit) do
                  let ck ← ProbOracleComp.sample (P.kem.encaps pkKem)
                  let ctAes ← ProbOracleComp.sample (P.cipher.encrypt (P.kdf ck.2) q.1)
                  let σ ← ProbOracleComp.query (ck.1, ctAes, q.2)
                  return (⟨ck.1, ctAes, σ, q.2⟩ : Packet CT_kem C Sig Meta)))
            (A (pkKem, pkSig))).run ()).runState
            (fun m log => (fun σ => (σ, log ++ [(m, σ)])) <$> P.sig.sign skSig m) |>.run []) =
        (ProbOracleComp.runWith
          (fun (q : M × Meta) (log : List ((M × Meta) × Packet CT_kem C Sig Meta)) =>
            (ProbComp.eval (P.send pkKem skSig q.1 q.2)).map fun pkt => (pkt, log ++ [(q, pkt)]))
          (A (pkKem, pkSig)) []).map
          (fun ⟨pkt, log⟩ => ((pkt, ()),
            log.map fun entry =>
              ((entry.2.ctKem, entry.2.ctAes, entry.2.metadata), entry.2.sig))) := by
      rw [hRun]
      simp only [ProbComp.eval_map]
      rw [ProbOracleComp.runWith_run_interpret]
      have hMap :=
        ProbOracleComp.runWith_map_state
          (fun (q : M × Meta) (log : List ((M × Meta) × Packet CT_kem C Sig Meta)) =>
            (ProbComp.eval (P.send pkKem skSig q.1 q.2)).map fun pkt => (pkt, log ++ [(q, pkt)]))
          (fun q state =>
            (ProbOracleComp.runWith
              (fun (m : CT_kem × C × Meta) (s : List ((CT_kem × C × Meta) × Sig)) =>
                (ProbComp.eval (P.sig.sign skSig m)).map fun σ => (σ, s ++ [(m, σ)]))
              ((StateT.lift (m := ProbOracleComp (fun _ : CT_kem × C × Meta => Sig)) (σ := Unit) do
                let ck ← ProbOracleComp.sample (P.kem.encaps pkKem)
                let ctAes ← ProbOracleComp.sample (P.cipher.encrypt (P.kdf ck.2) q.1)
                let σ ← ProbOracleComp.query (ck.1, ctAes, q.2)
                return (⟨ck.1, ctAes, σ, q.2⟩ : Packet CT_kem C Sig Meta)).run ())
              state.2).map fun ⟨⟨a, b⟩, c⟩ => (a, b, c))
          (fun log => ((), log.map fun entry =>
            ((entry.2.ctKem, entry.2.ctAes, entry.2.metadata), entry.2.sig)))
          (fun q log => P.runWith_authTamperingToForger_step pkKem skSig q log)
          (A (pkKem, pkSig)) []
      simp only [List.map_nil] at hMap
      rw [← hMap, PMF.map_comp]
      rfl
    rw [hLHS]
    have hRHS :=
      ProbOracleComp.eval_runState (A (pkKem, pkSig))
        (fun (q : M × Meta) (log : List ((M × Meta) × Packet CT_kem C Sig Meta)) =>
          (fun pkt => (pkt, log ++ [(q, pkt)])) <$> P.send pkKem skSig q.1 q.2)
        []
    simp only [ProbComp.eval_map] at hRHS ⊢
    rw [hRHS]
    simp only [PMF.bind_map, freshMessage, Function.comp_def, List.map_map, PMF.pure_map]
    rfl
  apply Game.succProbability_mono
  rw [hEval]
  simp only [packetTamperingExperiment, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map]
  refine PMF.bind_apply_mono_on_support _ _ fun kemKeys _ =>
    PMF.bind_apply_mono_on_support _ _ fun sigKeys _ =>
      PMF.bind_apply_mono_on_support _ _ fun ⟨pkt, log⟩ _ => ?_
  cases hrec : (P.receive kemKeys.2 sigKeys.1 pkt).isSome with
  | false => simp
  | true =>
    have hv := P.verify_eq_true_of_receive_isSome hrec
    simp [hv]

/-- Chosen-plaintext confidentiality experiment for `AuthPipeline`. -/
def cpaExperiment {σ : Type} (valid : M → M → Bool) (md : Meta)
    (A : TwoStage (PK_kem × PK_sig) (MessagePair M) (Packet CT_kem C Sig Meta) Bool σ)
    (b : Bool) : Experiment := do
  let kemKeys ← P.kem.keyGen
  let sigKeys ← P.sig.keyGen
  lrExperiment (fun _ => valid) (fun _ m => P.send kemKeys.1 sigKeys.2 m md) A b
    (kemKeys.1, sigKeys.1)

/-- Reduction from `AuthPipeline.cpaExperiment` to `hybridPKE.cpaExperiment`. -/
def toHybridAdversary {σ : Type} (S : Signature.Scheme PK_sig SK_sig (CT_kem × C × Meta) Sig)
    (md : Meta)
    (A : TwoStage (PK_kem × PK_sig) (MessagePair M) (Packet CT_kem C Sig Meta) Bool σ) :
    TwoStage PK_kem (MessagePair M) (CT_kem × C) Bool (SK_sig × σ) where
  choose pkKem := do
    let sigKeys ← S.keyGen
    let choice ← A.choose (pkKem, sigKeys.1)
    return (choice.1, (sigKeys.2, choice.2))
  guess state ct := do
    let σ ← S.sign state.1 (ct.1, ct.2, md)
    A.guess state.2 ⟨ct.1, ct.2, σ, md⟩

/-- **Confidentiality Preservation under Authenticated Metadata** (`main.tex:308–309,325,473`):
authenticating `(ctKem, ctAes, md)` with the signature preserves the exact same IND-CPA security
reduction to KEM IND-CPA, KDF pseudorandomness, and one-time symmetric cipher security. -/
theorem advantage_cpa_le_two_mul {σ : Type} (sampleSS : ProbComp SS) (sampleKey : ProbComp K)
    (valid : M → M → Bool) (md : Meta)
    (A : TwoStage (PK_kem × PK_sig) (MessagePair M) (Packet CT_kem C Sig Meta) Bool σ) :
    let hybAdv := toHybridAdversary P.sig md A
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
  have hEval : ∀ b : Bool,
      ProbComp.eval (P.cpaExperiment valid md A b) =
        ProbComp.eval (((deriveKEM P.kem P.kdf).hybrid P.cipher).cpaExperiment
          (fun _ => valid) hybAdv b) := by
    intro b
    simp only [cpaExperiment, PKE.cpaExperiment, toHybridAdversary, KEM.hybrid, deriveKEM_keyGen,
      deriveKEM_encaps, eval_lrExperiment, send, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, PMF.bind_bind, hybAdv]
  have hEq :
      Experiment.advantage (P.cpaExperiment valid md A false)
          (P.cpaExperiment valid md A true) =
        Experiment.advantage
          (((deriveKEM P.kem P.kdf).hybrid P.cipher).cpaExperiment
            (fun _ => valid) hybAdv false)
          (((deriveKEM P.kem P.kdf).hybrid P.cipher).cpaExperiment
            (fun _ => valid) hybAdv true) := by
    simp only [Experiment.advantage, hEval]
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

end AuthPipeline

end AuthenticatedMetadataRemediation

end Papers.arxiv_2606_09412
