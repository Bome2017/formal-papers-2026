/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Sheng Wang, "VA-DAR: A PQC-Ready,
   Vendor-Agnostic Deterministic Artifact Resolution for Serverless, Enumeration-Resistant
   Wallet Recovery", arXiv:2603.02690, https://arxiv.org/abs/2603.02690. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_02690.MappingIntegrityDerived

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryComparison
import CslibFrontier.Computability.Probabilistic.Memoize
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Languages.Probabilistic.QueryCount
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PolyTime

/-!
# Argon2id Inverter PPT Certificate and Monitor Bridge (Theorem 2, Model D)

This module certifies the Model (D) Argon2id inverter `mapDToArgonInverter` as a strict uniform
oracle-PPT reduction (`isOraclePPT_mapDToArgonInverter`) and proves exact distributional equality
between `mapDMonitorHandler` and the master KDF-decoupling monitor `kdfMonitorHandler` on
`mapRStoppedHandler` (`runMapDMonitor_eq_runKdfMonitor`).

## Main results

* `Papers.arxiv_2603_02690.isOraclePPT_mapDToArgonInverter`
* `Papers.arxiv_2603_02690.isQueryBounded_sample_bind`
* `Papers.arxiv_2603_02690.eval_runState_interpret_sample_bind`
* `Papers.arxiv_2603_02690.runMapDMonitor_eq_runKdfMonitor`
-/

public section

namespace Papers.arxiv_2603_02690

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Strict Uniform Oracle-PPT Certificate for `mapDToArgonInverter` -/

private lemma length_encMState_pair (found : Option (List Bool)) (cH : KdfCache) :
    (encPair (encOption encBits) (encMemoCache encBits encBits) (found, cH)).length =
      2 * (encOption encBits found).length + 1 + (encMemoCache encBits encBits cH).length :=
  length_encPair (found, cH)

private theorem isOraclePPTOn_mapDMonitorHandler (S : ExplicitCoinWordSignature)
    {verCap : ℕ → ℕ} {inLen : ℕ → ℕ} {hmac : List Bool → List Bool → List Bool}
    {saltLookup : ℕ → List Bool} {paramsLookup : ℕ → Argon2Params}
    {ctxDid normId : ℕ → List Bool}
    (hverCap : ComputableInPolyTime verCap encUnary encUnary)
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (hhmac : ComputableInPolyTime (fun p : List Bool × List Bool => hmac p.1 p.2)
      (encPair encBits encBits) encBits)
    (hsalt : ComputableInPolyTime saltLookup encUnary encBits)
    (hparams : ComputableInPolyTime paramsLookup encUnary encArgon2Params)
    (hctx : ComputableInPolyTime ctxDid encUnary encBits)
    (hnorm : ComputableInPolyTime normId encUnary encBits) :
    let E0 := encPair encUnary encBits
    let E1 := encPair E0 encBits
    let E2 := encPair E1 encBits
    let Caller := (((ℕ × List Bool) × List Bool) × List Bool) × List Bool
    let encCaller : Caller ↪ List Bool := encPair E2 encBits
    let MState := Option (List Bool) × KdfCache
    let encMState : MState ↪ List Bool :=
      encPair (encOption encBits) (encMemoCache encBits encBits)
    let State := MState × MapState
    let encState : State ↪ List Bool := encPair encMState encMapState
    IsOraclePPTOn (Operation := Unit)
      (encHandlerCall encCaller (encSum encBool encBool) encState)
      (encPair encBits encState)
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State =>
        mapDMonitorHandler S.toWordSignatureScheme verCap p.1.1.1.1.1
          (saltLookup p.1.1.1.1.1) (paramsLookup p.1.1.1.1.1) p.1.1.1.1.2
          (didFromKey inLen hmac ctxDid normId p.1.1.1.1.1 p.1.1.1.2)
          (S.detKeyGen p.1.1.1.1.1 p.1.1.2).2 p.2.1 p.2.2) := by
  intro E0 E1 E2 Caller encCaller MState encMState State encState
  let ECall := encHandlerCall encCaller (encSum encBool encBool) encState
  have hcall_c : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State => p.1) ECall encCaller :=
    ComputableInPolyTime.fst _ _
  have hcall_e2 : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State => p.1.1) ECall E2 :=
    (ComputableInPolyTime.fst _ _).comp hcall_c
  have hcall_e1 : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State => p.1.1.1) ECall E1 :=
    (ComputableInPolyTime.fst _ _).comp hcall_e2
  have hcall_e0 : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State => p.1.1.1.1) ECall E0 :=
    (ComputableInPolyTime.fst _ _).comp hcall_e1
  have hcall_n : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State => p.1.1.1.1.1) ECall encUnary :=
    (ComputableInPolyTime.fst _ _).comp hcall_e0
  have hcall_t : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State => p.1.1.1.1.2) ECall encBits :=
    (ComputableInPolyTime.snd _ _).comp hcall_e0
  have hcall_kIdx : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State => p.1.1.1.2) ECall encBits :=
    (ComputableInPolyTime.snd _ _).comp hcall_e1
  have hcall_kReg : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State => p.1.1.2) ECall encBits :=
    (ComputableInPolyTime.snd _ _).comp hcall_e2
  have hcall_op : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State => p.2.1.1)
      ECall (encSum encBool encBool) :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have hcall_arg : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State => p.2.1.2) ECall encBits :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have hcall_mSt : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State => p.2.2.1) ECall encMState :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have hcall_found : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State => p.2.2.1.1)
      ECall (encOption encBits) :=
    (ComputableInPolyTime.fst _ _).comp hcall_mSt
  have hcall_cH : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State => p.2.2.1.2)
      ECall (encMemoCache encBits encBits) :=
    (ComputableInPolyTime.snd _ _).comp hcall_mSt
  have hcall_mapSt : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State => p.2.2.2) ECall encMapState :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have hcall_reg : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State => p.2.2.2.1)
      ECall encRegistryState :=
    (ComputableInPolyTime.fst _ _).comp hcall_mapSt
  have hcall_forg : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State => p.2.2.2.2)
      ECall (encOption (encPair encBits encBits)) :=
    (ComputableInPolyTime.snd _ _).comp hcall_mapSt
  have hdidInput : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State =>
        didInput ctxDid normId p.1.1.1.1.1) ECall encBits :=
    ((hctx.comp hcall_n).prod (hnorm.comp hcall_n)).of_enc_eq fun _ => rfl
  have hcall_did : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State =>
        didFromKey inLen hmac ctxDid normId p.1.1.1.1.1 p.1.1.1.2) ECall encBits :=
    computableInPolyTime_prfOracle_comp hhmac (hinLen.comp hcall_n) hcall_kIdx hdidInput
  have hcall_sk : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State =>
        (S.detKeyGen p.1.1.1.1.1 p.1.1.2).2) ECall encBits :=
    (ComputableInPolyTime.snd _ _).comp (S.detKeyGen_polyTime.comp (hcall_n.prod hcall_kReg))
  have hisLeft : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State => p.2.1.1.isLeft) ECall encBool :=
    (ComputableInPolyTime.sumElim (encA := encBool) (encB := encBool) (encC := encBool)
      (.const true) (.const false)).comp hcall_op |>.of_enc_eq fun p => by
        rcases p with ⟨_, ⟨op, _⟩, _⟩
        cases op <;> rfl
  have hkdfCh : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State =>
        p.2.1.1.elim id (fun _ => false)) ECall encBool :=
    (ComputableInPolyTime.sumElim (encA := encBool) (encB := encBool) (encC := encBool)
      .id' (.const false)).comp hcall_op
  have hregCh : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State =>
        p.2.1.1.elim (fun _ => false) id) ECall encBool :=
    (ComputableInPolyTime.sumElim (encA := encBool) (encB := encBool) (encC := encBool)
      (.const false) .id').comp hcall_op
  have hArgonBranch : IsOraclePPTOn ECall (encPair encBits encState)
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State =>
        (fun v =>
          let decoded := decArgonQuery.decode p.2.1.2
          let hit :=
            (encArgonQuery (decoded.1, saltLookup p.1.1.1.1.1, paramsLookup p.1.1.1.1.1) ==
              p.2.1.2) && (v == p.1.1.1.1.2)
          let found' := if hit then some decoded.1 else p.2.2.1.1
          (v, ((found', p.2.2.1.2), p.2.2.2))) <$>
          (List.take p.1.1.1.1.1 <$> ProbOracleComp.query ((), p.2.1.2))) := by
    have hq : IsOraclePPTOn ECall encBits
        (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State =>
          List.take p.1.1.1.1.1 <$> ProbOracleComp.query ((), p.2.1.2)) :=
      IsOraclePPTOn.query_take () hcall_arg hcall_n
    have hf1 := ComputableInPolyTime.fst ECall encBits
    have hv := ComputableInPolyTime.snd ECall encBits
    have hdec := (ComputableInPolyTime.fst _ _).comp
      (decArgonQuery.computableInPolyTime.comp (hcall_arg.comp hf1))
    have hreenc : ComputableInPolyTime
        (fun pv : (Caller × ((Bool ⊕ Bool) × List Bool) × State) × List Bool =>
          encArgonQuery ((decArgonQuery.decode pv.1.2.1.2).1,
            saltLookup pv.1.1.1.1.1.1, paramsLookup pv.1.1.1.1.1.1))
        (encPair ECall encBits) encBits :=
      (hdec.prod ((hsalt.comp (hcall_n.comp hf1)).prod
        (hparams.comp (hcall_n.comp hf1)))).of_enc_eq fun _ => rfl
    have hhit := (ComputableInPolyTime.beq hreenc (hcall_arg.comp hf1)).bool_and'
      (ComputableInPolyTime.beq hv (hcall_t.comp hf1))
    have hpost : ComputableInPolyTime
        (fun pv : (Caller × ((Bool ⊕ Bool) × List Bool) × State) × List Bool =>
          let decoded := decArgonQuery.decode pv.1.2.1.2
          let hit :=
            (encArgonQuery (decoded.1, saltLookup pv.1.1.1.1.1.1, paramsLookup pv.1.1.1.1.1.1) ==
              pv.1.2.1.2) && (pv.2 == pv.1.1.1.1.1.2)
          let found' := if hit then some decoded.1 else pv.1.2.2.1.1
          (pv.2, ((found', pv.1.2.2.1.2), pv.1.2.2.2)))
        (encPair ECall encBits) (encPair encBits encState) :=
      hv.prod
        (((ComputableInPolyTime.ite' hhit
          ((ComputableInPolyTime.optionSome encBits).comp hdec)
          (hcall_found.comp hf1)).prod (hcall_cH.comp hf1)).prod (hcall_mapSt.comp hf1))
    exact hq.map_with hpost
  have hHkdfBranch : IsOraclePPTOn (Operation := Unit) ECall (encPair encBits encState)
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State =>
        ProbOracleComp.sample
          ((fun r => (r.1, ((p.2.2.1.1, r.2), p.2.2.2))) <$>
            memoize (fun _ => BitString.sampleList p.1.1.1.1.1) p.2.1.2 p.2.2.1.2)) := by
    have hm : IsPPTOn ECall (encPair encBits (encMemoCache encBits encBits))
        (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State =>
          memoize (fun _ => BitString.sampleList p.1.1.1.1.1) p.2.1.2 p.2.2.1.2) :=
      IsPPTOn.memoize (ComputableInPolyTime.sampleList hcall_n) hcall_arg hcall_cH
    have hf1 := ComputableInPolyTime.fst ECall (encPair encBits (encMemoCache encBits encBits))
    have hf2 := ComputableInPolyTime.snd ECall (encPair encBits (encMemoCache encBits encBits))
    have hpost : ComputableInPolyTime
        (fun pr : (Caller × ((Bool ⊕ Bool) × List Bool) × State) × (List Bool × KdfCache) =>
          (pr.2.1, ((pr.1.2.2.1.1, pr.2.2), pr.1.2.2.2)))
        (encPair ECall (encPair encBits (encMemoCache encBits encBits)))
        (encPair encBits encState) :=
      ((ComputableInPolyTime.fst _ _).comp hf2).prod
        (((hcall_found.comp hf1).prod ((ComputableInPolyTime.snd _ _).comp hf2)).prod
          (hcall_mapSt.comp hf1))
    exact (hm.map_with hpost).isOraclePPTOn (Operation := Unit)
  have hForgedBranch : IsOraclePPTOn (Operation := Unit) ECall (encPair encBits encState)
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State => pure ([], p.2.2)) :=
    ((ComputableInPolyTime.const []).prod (hcall_mSt.prod hcall_mapSt)).isPPTOn.isOraclePPTOn
      (Operation := Unit)
  have hWriteBranch : IsOraclePPTOn (Operation := Unit) ECall (encPair encBits encState)
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State =>
        let did := didFromKey inLen hmac ctxDid normId p.1.1.1.1.1 p.1.1.1.2
        let op := decodeRegistryOp p.2.1.2
        let res := applyRegistryOpCompact S.verify p.2.2.2.1 op
        let forged' :=
          if (op.targetDid == did) && res.1 then some (op.authPayload, op.authProof) else none
        pure (encBool res.1, (p.2.2.1, res.2, forged'))) := by
    have happ := computableInPolyTime_applyDecodedOp (verify := fun _ => S.verify)
      (fun hpk hmsg hauth => S.computableInPolyTime_verify_comp hpk hmsg hauth)
      hcall_reg hcall_arg
    have hacc := (ComputableInPolyTime.fst _ _).comp happ
    have hreg' := (ComputableInPolyTime.snd _ _).comp happ
    obtain ⟨htarget, hpay, hproof⟩ := computableInPolyTime_decodedOpMeta hcall_arg
    have hcond := (ComputableInPolyTime.beq htarget hcall_did).bool_and' hacc
    have hnoneF : ComputableInPolyTime
        (fun _ : Caller × ((Bool ⊕ Bool) × List Bool) × State =>
          (none : Option (List Bool × List Bool)))
        ECall (encOption (encPair encBits encBits)) := .const none
    have hforg' := ComputableInPolyTime.ite' hcond
      ((ComputableInPolyTime.optionSome (encPair encBits encBits)).comp (hpay.prod hproof))
      hnoneF
    have hreply : ComputableInPolyTime
        (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State =>
          encBool (applyRegistryOpCompact S.verify p.2.2.2.1 (decodeRegistryOp p.2.1.2)).1)
        ECall encBits := hacc.of_enc_eq fun _ => rfl
    exact (hreply.prod (hcall_mSt.prod (hreg'.prod hforg'))).isPPTOn.isOraclePPTOn
      (Operation := Unit)
  have hUpdBranch : IsOraclePPTOn (Operation := Unit) ECall (encPair encBits encState)
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State =>
        ProbOracleComp.sample
          ((fun r => (r.1, (p.2.2.1, r.2))) <$>
            (let did := didFromKey inLen hmac ctxDid normId p.1.1.1.1.1 p.1.1.1.2
             let sk := (S.detKeyGen p.1.1.1.1.1 p.1.1.2).2
             let (cid, commit) := (Decoder.pair Decoder.bits Decoder.bits).decode p.2.1.2
             match registryLookup p.2.2.2.1 did with
             | some old =>
                 if !old.tombstoned && decide (old.ver < 2 + verCap p.1.1.1.1.1) then do
                   let newVer := old.ver + 1
                   let msg := authMessage did cid newVer commit
                   let sig ← S.sign sk msg
                   let reg' := (applyRegistryOpCompact S.verify p.2.2.2.1
                     (.update did cid newVer commit sig)).2
                   return (encPair encNat encBits (newVer, sig), reg', none)
                 else pure ([], p.2.2.2.1, none)
             | none => pure ([], p.2.2.2.1, none)))) := by
    have hdec := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime.comp hcall_arg
    have hcid := (ComputableInPolyTime.fst _ _).comp hdec
    have hcom := (ComputableInPolyTime.snd _ _).comp hdec
    have hlook := computableInPolyTime_registryLookup hcall_reg hcall_did
    let defaultRec : RegistryRecord := RegistryRecord.mk [] 0 [] [] [] false none
    have hold := ComputableInPolyTime.optionGetDWithInput hlook (.const defaultRec)
    have hisSome := ComputableInPolyTime.optionIsSome hlook
    obtain ⟨_, hfver, _, hfpk, _, hftomb, _⟩ := computableInPolyTime_registryRecord_fields
    have hcapBin : ComputableInPolyTime
        (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State => 2 + verCap p.1.1.1.1.1)
        ECall encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.const 2).prod (hverCap.comp hcall_n)))
    have hguard := (hisSome.bool_and'
      (ComputableInPolyTime.bool_not.comp (hftomb.comp hold))).bool_and'
      (ComputableInDegree.natLt.computableInPolyTime.comp ((hfver.comp hold).prod hcapBin))
    have hnewVer := ComputableInDegree.natSucc.computableInPolyTime.comp (hfver.comp hold)
    have hmsg := computableInPolyTime_authMessage hcall_did hcid hnewVer hcom
    have hsign : IsPPTOn ECall encBits
        (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State =>
          let did := didFromKey inLen hmac ctxDid normId p.1.1.1.1.1 p.1.1.1.2
          let old := (registryLookup p.2.2.2.1 did).getD defaultRec
          let cc := (Decoder.pair Decoder.bits Decoder.bits).decode p.2.1.2
          S.sign (S.detKeyGen p.1.1.1.1.1 p.1.1.2).2 (authMessage did cc.1 (old.ver + 1) cc.2)) :=
      S.sign_ppt.preprocess (hcall_sk.prod hmsg)
    have hf1 := ComputableInPolyTime.fst ECall encBits
    have hsig := ComputableInPolyTime.snd ECall encBits
    have hreply : ComputableInPolyTime
        (fun pv : (Caller × ((Bool ⊕ Bool) × List Bool) × State) × List Bool =>
          let did := didFromKey inLen hmac ctxDid normId pv.1.1.1.1.1.1 pv.1.1.1.1.2
          let old := (registryLookup pv.1.2.2.2.1 did).getD defaultRec
          encPair encNat encBits (old.ver + 1, pv.2))
        (encPair ECall encBits) encBits :=
      ((hnewVer.comp hf1).prod hsig).of_enc_eq fun _ => rfl
    have hupdRec := computableInPolyTime_mkRegistryRecord
      (hcid.comp hf1) (hnewVer.comp hf1) (hcom.comp hf1)
      ((hfpk.comp hold).comp hf1) hsig (.const false) (.const none)
    have hupdOk :=
      (((hisSome.comp hf1).bool_and'
        (ComputableInPolyTime.bool_not.comp ((hftomb.comp hold).comp hf1))).bool_and'
        (ComputableInDegree.natLt.computableInPolyTime.comp
          (((hfver.comp hold).comp hf1).prod (hnewVer.comp hf1)))).bool_and'
      (S.computableInPolyTime_verify_comp ((hfpk.comp hold).comp hf1) (hmsg.comp hf1) hsig)
    have hreg' := ComputableInPolyTime.ite' hupdOk
      (computableInPolyTime_registryReplace (hcall_reg.comp hf1) (hcall_did.comp hf1) hupdRec)
      (hcall_reg.comp hf1)
    have hnoneEP : ComputableInPolyTime
        (fun _ : (Caller × ((Bool ⊕ Bool) × List Bool) × State) × List Bool =>
          (none : Option (List Bool × List Bool)))
        (encPair ECall encBits) (encOption (encPair encBits encBits)) := .const none
    let postFn (p : Caller × ((Bool ⊕ Bool) × List Bool) × State) (sig : List Bool) :
        List Bool × State :=
      let did := didFromKey inLen hmac ctxDid normId p.1.1.1.1.1 p.1.1.1.2
      let old := (registryLookup p.2.2.2.1 did).getD defaultRec
      let cc := (Decoder.pair Decoder.bits Decoder.bits).decode p.2.1.2
      let reg' := (applyRegistryOpCompact S.verify p.2.2.2.1
        (.update did cc.1 (old.ver + 1) cc.2 sig)).2
      (encPair encNat encBits (old.ver + 1, sig), (p.2.2.1, reg', none))
    have hpost : ComputableInPolyTime (fun pv => postFn pv.1 pv.2)
        (encPair ECall encBits) (encPair encBits encState) := by
      refine (hreply.prod ((hcall_mSt.comp hf1).prod (hreg'.prod hnoneEP))).of_enc_eq fun pv => ?_
      apply congrArg (encPair encBits encState)
      dsimp only [postFn]
      rw [applyRegistryOpCompact_update]
      cases hl : registryLookup pv.1.2.2.2.1
          (didFromKey inLen hmac ctxDid normId pv.1.1.1.1.1.1 pv.1.1.1.1.2) with
      | none => simp [hl]
      | some old =>
          by_cases ht : old.tombstoned = false
          · by_cases hv : S.verify old.pkOwner
                (authMessage (didFromKey inLen hmac ctxDid normId pv.1.1.1.1.1.1 pv.1.1.1.1.2)
                  ((Decoder.pair Decoder.bits Decoder.bits).decode pv.1.2.1.2).1 (old.ver + 1)
                  ((Decoder.pair Decoder.bits Decoder.bits).decode pv.1.2.1.2).2) pv.2 = true
            · simp [hl, ht, hv]
            · simp [hl, ht, hv]
          · simp [hl, ht]
    have hActive := (hsign.map_with (f := postFn) hpost).isOraclePPTOn (Operation := Unit)
    have hnoneEC : ComputableInPolyTime
        (fun _ : Caller × ((Bool ⊕ Bool) × List Bool) × State =>
          (none : Option (List Bool × List Bool)))
        ECall (encOption (encPair encBits encBits)) := .const none
    have hIdle : IsOraclePPTOn (Operation := Unit) ECall (encPair encBits encState)
        (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State =>
          pure ([], (p.2.2.1, p.2.2.2.1, none))) :=
      ((ComputableInPolyTime.const []).prod
        (hcall_mSt.prod (hcall_reg.prod hnoneEC))).isPPTOn.isOraclePPTOn (Operation := Unit)
    refine (IsOraclePPTOn.cond hguard hActive hIdle).congr fun p _ _ _ => ?_
    cases hl : registryLookup p.2.2.2.1
        (didFromKey inLen hmac ctxDid normId p.1.1.1.1.1 p.1.1.1.2) with
    | none => simp [hl]
    | some old =>
        by_cases hok : (!old.tombstoned && decide (old.ver < 2 + verCap p.1.1.1.1.1)) = true
        · simp [hl, hok, postFn, PMF.map_comp, Function.comp_def]
        · simp [hl, Bool.eq_false_iff.mpr hok]
  have hRegBranch := IsOraclePPTOn.cond (ComputableInPolyTime.optionIsSome hcall_forg)
    hForgedBranch (IsOraclePPTOn.cond hregCh hWriteBranch hUpdBranch)
  have hKdfBranch := IsOraclePPTOn.cond hkdfCh hHkdfBranch hArgonBranch
  refine (IsOraclePPTOn.cond hisLeft hKdfBranch hRegBranch).congr fun p _ _ _ => ?_
  rcases p with ⟨c, ⟨op, arg⟩, ⟨⟨found, cH⟩, ⟨reg, forged⟩⟩⟩
  cases op with
  | inl b =>
      cases b with
      | false => rw [mapDMonitorHandler_argon]; simp
      | true => rw [mapDMonitorHandler_hkdf]; simp
  | inr b =>
      cases forged with
      | some f =>
          cases b <;>
            · rw [mapDMonitorHandler_extra, mapRStoppedHandler_of_forged _ _ _ _ _ _ _ rfl]
              simp
      | none =>
          cases b with
          | true => rw [mapDMonitorHandler_extra, mapRStoppedHandler_true_none]; simp
          | false =>
              rw [mapDMonitorHandler_extra, mapRStoppedHandler_false_none]
              simp only [Sum.isLeft_inr, Bool.false_eq_true, ↓reduceIte, Option.isSome_none,
                Sum.elim_inr, id_eq]
              rfl

/-- `mapDToArgonInverter` preserves strict uniform oracle-PPT admissibility (`IsOraclePPT`). -/
theorem isOraclePPT_mapDToArgonInverter (S : ExplicitCoinWordSignature)
    {verCap : ℕ → ℕ} {inLen : ℕ → ℕ} {hmac : List Bool → List Bool → List Bool}
    {saltLookup : ℕ → List Bool} {paramsLookup : ℕ → Argon2Params}
    {ctxDid normId initCid initCommit : ℕ → List Bool}
    (hverCap : ComputableInPolyTime verCap encUnary encUnary)
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (hhmac : ComputableInPolyTime (fun p : List Bool × List Bool => hmac p.1 p.2)
      (encPair encBits encBits) encBits)
    (hsalt : ComputableInPolyTime saltLookup encUnary encBits)
    (hparams : ComputableInPolyTime paramsLookup encUnary encArgon2Params)
    (hctx : ComputableInPolyTime ctxDid encUnary encBits)
    (hnorm : ComputableInPolyTime normId encUnary encBits)
    (hinitCid : ComputableInPolyTime initCid encUnary encBits)
    (hinitCommit : ComputableInPolyTime initCommit encUnary encBits)
    {A : MapDAdversary} (hA : IsOraclePPT (encFinEnum Unit) A) :
    IsOraclePPT encBits
      (mapDToArgonInverter S verCap inLen hmac saltLookup paramsLookup
        ctxDid normId initCid initCommit A) := by
  let E0 := encPair encUnary encBits
  let E1 := encPair E0 encBits
  let E2 := encPair E1 encBits
  let Caller := (((ℕ × List Bool) × List Bool) × List Bool) × List Bool
  let encCaller : Caller ↪ List Bool := encPair E2 encBits
  let MState := Option (List Bool) × KdfCache
  let encMState : MState ↪ List Bool := encPair (encOption encBits) (encMemoCache encBits encBits)
  let State := MState × MapState
  let encState : State ↪ List Bool := encPair encMState encMapState
  have hsamp1 : IsOraclePPTOn (Operation := Unit) E0 encBits
      (fun p : ℕ × List Bool => ProbOracleComp.sample (BitString.sampleList p.1)) :=
    (ComputableInPolyTime.sampleList (ComputableInPolyTime.fst encUnary encBits)).isOraclePPTOn
      (Operation := Unit)
  have hsamp2 : IsOraclePPTOn (Operation := Unit) E1 encBits
      (fun p : (ℕ × List Bool) × List Bool => ProbOracleComp.sample (BitString.sampleList p.1.1)) :=
    (ComputableInPolyTime.sampleList
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))).isOraclePPTOn
      (Operation := Unit)
  have h2n : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool) × List Bool => p.1.1.1) E2 encUnary :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have h2kIdx : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool) × List Bool => p.1.2) E2 encBits :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have h2kReg : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool) × List Bool => p.2) E2 encBits :=
    ComputableInPolyTime.snd _ _
  have h2did : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool) × List Bool =>
        didFromKey inLen hmac ctxDid normId p.1.1.1 p.1.2) E2 encBits :=
    computableInPolyTime_prfOracle_comp hhmac (hinLen.comp h2n) h2kIdx
      (((hctx.comp h2n).prod (hnorm.comp h2n)).of_enc_eq fun _ => rfl)
  have h2sk : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool) × List Bool => (S.detKeyGen p.1.1.1 p.2).2)
      E2 encBits :=
    (ComputableInPolyTime.snd _ _).comp (S.detKeyGen_polyTime.comp (h2n.prod h2kReg))
  have h2m1 := computableInPolyTime_authMessage h2did (hinitCid.comp h2n) (.const 1)
    (hinitCommit.comp h2n)
  have hsign1 : IsOraclePPTOn (Operation := Unit) E2 encBits
      (fun p : ((ℕ × List Bool) × List Bool) × List Bool =>
        let did := didFromKey inLen hmac ctxDid normId p.1.1.1 p.1.2
        let keys := S.detKeyGen p.1.1.1 p.2
        ProbOracleComp.sample
          (S.sign keys.2 (authMessage did (initCid p.1.1.1) 1 (initCommit p.1.1.1)))) :=
    (S.sign_ppt.preprocess (h2sk.prod h2m1)).isOraclePPTOn (Operation := Unit)
  have hcn : ComputableInPolyTime (fun c : Caller => c.1.1.1.1) encCaller encUnary :=
    h2n.comp (ComputableInPolyTime.fst _ _)
  have hckIdx : ComputableInPolyTime (fun c : Caller => c.1.1.2) encCaller encBits :=
    h2kIdx.comp (ComputableInPolyTime.fst _ _)
  have hckReg : ComputableInPolyTime (fun c : Caller => c.1.2) encCaller encBits :=
    h2kReg.comp (ComputableInPolyTime.fst _ _)
  have hcsig : ComputableInPolyTime (fun c : Caller => c.2) encCaller encBits :=
    ComputableInPolyTime.snd _ _
  have hcdid : ComputableInPolyTime
      (fun c : Caller => didFromKey inLen hmac ctxDid normId c.1.1.1.1 c.1.1.2)
      encCaller encBits :=
    h2did.comp (ComputableInPolyTime.fst _ _)
  have hckeys := S.detKeyGen_polyTime.comp (hcn.prod hckReg)
  have hcpk : ComputableInPolyTime (fun c : Caller => (S.detKeyGen c.1.1.1.1 c.1.2).1)
      encCaller encBits :=
    (ComputableInPolyTime.fst _ _).comp hckeys
  have hcsk : ComputableInPolyTime (fun c : Caller => (S.detKeyGen c.1.1.1.1 c.1.2).2)
      encCaller encBits :=
    (ComputableInPolyTime.snd _ _).comp hckeys
  have hcview : ComputableInPolyTime
      (fun c : Caller => encMapView
        (didFromKey inLen hmac ctxDid normId c.1.1.1.1 c.1.1.2,
          (S.detKeyGen c.1.1.1.1 c.1.2).1, initCid c.1.1.1.1, initCommit c.1.1.1.1, c.2))
      encCaller encBits :=
    (hcdid.prod (hcpk.prod ((hinitCid.comp hcn).prod
      ((hinitCommit.comp hcn).prod hcsig)))).of_enc_eq fun _ => rfl
  have hprep : ComputableInPolyTime
      (fun c : Caller => (c.1.1.1.1, encMapView
        (didFromKey inLen hmac ctxDid normId c.1.1.1.1 c.1.1.2,
          (S.detKeyGen c.1.1.1.1 c.1.2).1, initCid c.1.1.1.1, initCommit c.1.1.1.1, c.2)))
      encCaller (encPair encUnary encBits) := hcn.prod hcview
  have hinitSt : ComputableInPolyTime
      (fun c : Caller =>
        (((none : Option (List Bool)), ([] : KdfCache)),
          (mapDInitReg (didFromKey inLen hmac ctxDid normId c.1.1.1.1 c.1.1.2)
            (initCid c.1.1.1.1) (initCommit c.1.1.1.1) (S.detKeyGen c.1.1.1.1 c.1.2).1,
            (none : Option (List Bool × List Bool)))))
      encCaller encState := by
    have hrec := computableInPolyTime_mkRegistryRecord (hinitCid.comp hcn) (.const 1)
      (hinitCommit.comp hcn) hcpk (.const []) (.const false) (.const none)
    have hreg : ComputableInPolyTime
        (fun c : Caller =>
          mapDInitReg (didFromKey inLen hmac ctxDid normId c.1.1.1.1 c.1.1.2)
            (initCid c.1.1.1.1) (initCommit c.1.1.1.1) (S.detKeyGen c.1.1.1.1 c.1.2).1)
        encCaller encRegistryState :=
      ComputableInPolyTime.cons' (hcdid.prod hrec) (.const [])
    have hnilM : ComputableInPolyTime
        (fun _ : Caller => ((none : Option (List Bool)), ([] : KdfCache)))
        encCaller encMState := .const (none, [])
    have hnoneF : ComputableInPolyTime
        (fun _ : Caller => (none : Option (List Bool × List Bool)))
        encCaller (encOption (encPair encBits encBits)) := .const none
    exact hnilM.prod (hreg.prod hnoneF)
  obtain ⟨cd, dd, hdecBound⟩ := decRegistryOpTuple.computableInPolyTime.polyBounded_length.exists_le
  obtain ⟨cs, ds, hsignLen⟩ := S.sign_ppt.length_le
  let msgB (c : Caller) (wLen : ℕ) : ℕ :=
    2 * (didFromKey inLen hmac ctxDid normId c.1.1.1.1 c.1.1.2).length +
      4 * wLen + 2 * (2 + verCap c.1.1.1.1) + 20
  let sB (c : Caller) (wLen : ℕ) : ℕ :=
    cs * (2 * (S.detKeyGen c.1.1.1.1 c.1.2).2.length + msgB c wLen + 2) ^ ds
  let decP (wLen : ℕ) : ℕ := cd * (wLen + 1) ^ dd
  let resources (c : Caller) (w : List Bool) : ℕ :=
    80 * decP w.length + 32 * w.length + 16 * c.1.1.1.1 + 16 * (2 + verCap c.1.1.1.1) +
      16 * sB c w.length + 220
  have hresPoly : ComputableInPolyTime (fun p : Caller × List Bool => resources p.1 p.2)
      (encPair encCaller encBits) encUnary := by
    have hp1 : ComputableInPolyTime (fun p : Caller × List Bool => p.1)
        (encPair encCaller encBits) encCaller := ComputableInPolyTime.fst _ _
    have hpn : ComputableInPolyTime (fun p : Caller × List Bool => p.1.1.1.1.1)
        (encPair encCaller encBits) encUnary := hcn.comp hp1
    have hpDidLen : ComputableInPolyTime
        (fun p : Caller × List Bool =>
          (didFromKey inLen hmac ctxDid normId p.1.1.1.1.1 p.1.1.1.2).length)
        (encPair encCaller encBits) encUnary :=
      (ComputableInPolyTime.length_bits.comp hcdid).comp hp1
    have hpSkLen : ComputableInPolyTime
        (fun p : Caller × List Bool => (S.detKeyGen p.1.1.1.1.1 p.1.1.2).2.length)
        (encPair encCaller encBits) encUnary :=
      (ComputableInPolyTime.length_bits.comp hcsk).comp hp1
    have hpVerCap : ComputableInPolyTime (fun p : Caller × List Bool => verCap p.1.1.1.1.1)
        (encPair encCaller encBits) encUnary := (hverCap.comp hcn).comp hp1
    have hpWLen : ComputableInPolyTime (fun p : Caller × List Bool => p.2.length)
        (encPair encCaller encBits) encUnary :=
      ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd _ _)
    have hmsgB : ComputableInPolyTime (fun p : Caller × List Bool => msgB p.1 p.2.length)
        (encPair encCaller encBits) encUnary := by
      dsimp only [msgB]; polytime
    have hsB : ComputableInPolyTime (fun p : Caller × List Bool => sB p.1 p.2.length)
        (encPair encCaller encBits) encUnary := by
      dsimp only [sB]; polytime
    have hdecP : ComputableInPolyTime (fun p : Caller × List Bool => decP p.2.length)
        (encPair encCaller encBits) encUnary := by
      dsimp only [decP]; polytime
    dsimp only [resources]
    polytime
  have hrun : IsOraclePPTOn encCaller (encPair (encFinEnum Unit) encState)
      (fun c : Caller =>
        let did := didFromKey inLen hmac ctxDid normId c.1.1.1.1 c.1.1.2
        let keys := S.detKeyGen c.1.1.1.1 c.1.2
        let view := encMapView (did, keys.1, initCid c.1.1.1.1, initCommit c.1.1.1.1, c.2)
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (mapDMonitorHandler S.toWordSignatureScheme verCap c.1.1.1.1
              (saltLookup c.1.1.1.1) (paramsLookup c.1.1.1.1) c.1.1.1.2 did keys.2))
          (A c.1.1.1.1 view)).run
          ((none, []),
            (mapDInitReg did (initCid c.1.1.1.1) (initCommit c.1.1.1.1) keys.1, none))) := by
    apply hA.run_interpret_preprocess_open
      (operationEncoding := encSum encBool encBool) (stateEncoding := encState)
      (handler := fun c =>
        mapDMonitorHandler S.toWordSignatureScheme verCap c.1.1.1.1
          (saltLookup c.1.1.1.1) (paramsLookup c.1.1.1.1) c.1.1.1.2
          (didFromKey inLen hmac ctxDid normId c.1.1.1.1 c.1.1.2)
          (S.detKeyGen c.1.1.1.1 c.1.2).2)
      (prepare := fun c : Caller =>
        (c.1.1.1.1, encMapView (didFromKey inLen hmac ctxDid normId c.1.1.1.1 c.1.1.2,
          (S.detKeyGen c.1.1.1.1 c.1.2).1, initCid c.1.1.1.1, initCommit c.1.1.1.1, c.2)))
      (initial := fun c : Caller =>
        ((none, []),
          (mapDInitReg (didFromKey inLen hmac ctxDid normId c.1.1.1.1 c.1.1.2)
            (initCid c.1.1.1.1) (initCommit c.1.1.1.1) (S.detKeyGen c.1.1.1.1 c.1.2).1, none)))
      (resources := resources)
      hprep (isOraclePPTOn_mapDMonitorHandler S hverCap hinLen hhmac hsalt hparams hctx hnorm)
      hinitSt
      (fun c st => ∀ e ∈ st.1.2, e.2.length ≤ c.1.1.1.1)
      (fun _ _ h => nomatch h)
      hresPoly
    intro c req st hinv res hres
    rcases req with ⟨op, arg⟩
    rcases st with ⟨⟨found, cH⟩, ⟨reg, forged⟩⟩
    cases op with
    | inl b =>
        cases b with
        | false =>
            rw [mapDMonitorHandler_argon] at hres
            simp only [OracleComp.mem_supportWith_map_iff] at hres
            obtain ⟨v, hv, rfl⟩ := hres
            obtain ⟨w, _, rfl⟩ := hv
            have hvl : (List.take c.1.1.1.1 w).length ≤ c.1.1.1.1 := List.length_take_le _ _
            set found' : Option (List Bool) :=
              if ((encArgonQuery ((decArgonQuery.decode arg).1, saltLookup c.1.1.1.1,
                    paramsLookup c.1.1.1.1) == arg) && (List.take c.1.1.1.1 w == c.1.1.1.2))
              then some (decArgonQuery.decode arg).1 else found
            have hoptL : (encOption encBits found').length ≤
                (encOption encBits found).length + arg.length + 1 := by
              dsimp only [found']
              by_cases hhit :
                  ((encArgonQuery ((decArgonQuery.decode arg).1, saltLookup c.1.1.1.1,
                    paramsLookup c.1.1.1.1) == arg) &&
                    (List.take c.1.1.1.1 w == c.1.1.1.2)) = true
              · simp only [hhit, ↓reduceIte, encOption_some, List.length_cons, encBits_apply]
                have heq : encArgonQuery ((decArgonQuery.decode arg).1,
                    saltLookup c.1.1.1.1, paramsLookup c.1.1.1.1) = arg := by
                  simp only [Bool.and_eq_true, beq_iff_eq] at hhit
                  exact hhit.1
                have hdecL : (decArgonQuery.decode arg).1.length ≤ arg.length := by
                  have hu := unframe_encPair_encBits (encPair encBits encArgon2Params)
                    (decArgonQuery.decode arg).1 (saltLookup c.1.1.1.1, paramsLookup c.1.1.1.1)
                  change unframe (encArgonQuery ((decArgonQuery.decode arg).1,
                    saltLookup c.1.1.1.1, paramsLookup c.1.1.1.1)) =
                    (decArgonQuery.decode arg).1 at hu
                  rw [heq] at hu
                  rw [← hu]
                  exact length_unframe_le arg
                omega
              · simp only [Bool.eq_false_iff.mpr hhit, Bool.false_eq_true, ↓reduceIte]
                omega
            have hs1 : (encState ((found', cH), (reg, forged))).length =
                2 * (encMState (found', cH)).length + 1 + (encMapState (reg, forged)).length :=
              length_encPair ((found', cH), (reg, forged))
            have hs0 : (encState ((found, cH), (reg, forged))).length =
                2 * (encMState (found, cH)).length + 1 + (encMapState (reg, forged)).length :=
              length_encPair ((found, cH), (reg, forged))
            have hm1 := length_encMState_pair found' cH
            have hm0 := length_encMState_pair found cH
            dsimp only [resources, encMState] at *
            exact ⟨hinv, by omega, by omega⟩
        | true =>
            rw [mapDMonitorHandler_hkdf] at hres
            simp only [ProbOracleComp.support_sample, ProbComp.eval_map,
              ProbComp.eval_memoize, BitString.eval_sampleList, PMF.mem_support_map_iff] at hres
            obtain ⟨r, hr, rfl⟩ := hres
            have hcall := memoize_call_size_le encBits encBits
              (fun _ => BitString.uniformList c.1.1.1.1) arg cH c.1.1.1.1
              (by simpa [encBits_apply] using hinv)
              (fun _ hv => le_of_eq (BitString.length_of_mem_support_uniformList hv)) r hr
            simp only [encBits_apply] at hcall
            rcases hcall with ⟨hr1, hr2, hgrow⟩
            have hs1 : (encState ((found, r.2), (reg, forged))).length =
                2 * (encMState (found, r.2)).length + 1 + (encMapState (reg, forged)).length :=
              length_encPair ((found, r.2), (reg, forged))
            have hs0 : (encState ((found, cH), (reg, forged))).length =
                2 * (encMState (found, cH)).length + 1 + (encMapState (reg, forged)).length :=
              length_encPair ((found, cH), (reg, forged))
            have hm1 := length_encMState_pair found r.2
            have hm0 := length_encMState_pair found cH
            dsimp only [resources, encMState] at *
            exact ⟨hr2, by omega, by omega⟩
    | inr ch =>
        rw [mapDMonitorHandler_extra] at hres
        simp only [ProbOracleComp.support_sample, ProbComp.eval_map,
          PMF.mem_support_map_iff] at hres
        obtain ⟨r, hr, rfl⟩ := hres
        have hs1 : (encState ((found, cH), r.2)).length =
            2 * (encMState (found, cH)).length + 1 + (encMapState r.2).length :=
          length_encPair ((found, cH), r.2)
        have hs0 : (encState ((found, cH), (reg, forged))).length =
            2 * (encMState (found, cH)).length + 1 + (encMapState (reg, forged)).length :=
          length_encPair ((found, cH), (reg, forged))
        suffices hsub : r.1.length ≤ resources c arg ∧
            (encMapState r.2).length ≤ (encMapState (reg, forged)).length + resources c arg by
          dsimp only
          exact ⟨hinv, hsub.1, by omega⟩
        set did := didFromKey inLen hmac ctxDid normId c.1.1.1.1 c.1.1.2
        set sk := (S.detKeyGen c.1.1.1.1 c.1.2).2
        by_cases hforg : forged.isSome = true
        · rw [mapRStoppedHandler_of_forged _ _ _ _ _ _ _ hforg] at hr
          simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
          subst hr
          exact ⟨by simp, by dsimp only; omega⟩
        · have hforgF : forged.isSome = false := Bool.eq_false_iff.mpr hforg
          have hfn : forged = none :=
            Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hforgF)
          subst hfn
          cases ch with
          | true =>
              rw [mapRStoppedHandler_true_none] at hr
              simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
              subst hr
              have hdecL : (encRegistryOpTuple (decRegistryOpTuple.decode arg)).length ≤
                  decP arg.length := by simpa [decP, encBits_apply] using hdecBound arg
              set opD := decodeRegistryOp arg
              set app := applyRegistryOpCompact S.verify reg opD
              set forged' : Option (List Bool × List Bool) :=
                if (opD.targetDid == did) && app.1 then some (opD.authPayload, opD.authProof)
                else none
              change (encBool app.1).length ≤ resources c arg ∧
                (encMapState (app.2, forged')).length ≤
                  (encMapState (reg, none)).length + resources c arg
              refine ⟨by simp only [encBool_apply, List.length_singleton, resources]; omega, ?_⟩
              have hopt : (encOption (encPair encBits encBits) forged').length ≤
                  24 * decP arg.length + 40 := by
                dsimp only [forged']
                split_ifs
                · simp only [encOption_some, List.length_cons, length_encPair, encBits_apply]
                  have hpayL : opD.authPayload.length ≤ 8 * decP arg.length + 16 :=
                    (length_decodedOp_authPayload_le arg).trans (by omega)
                  have hproofL : opD.authProof.length ≤ decP arg.length :=
                    (length_decodedOp_authProof_le arg).trans hdecL
                  omega
                · simp
              have hregL : (encRegistryState app.2).length ≤
                  (encRegistryState reg).length + 24 * decP arg.length + 30 := by
                have hrr := length_applyRegistryOpCompact_decode_le S.verify reg arg
                dsimp only at hrr
                exact hrr.trans (by omega)
              have hm1 : (encMapState (app.2, forged')).length =
                  2 * (encRegistryState app.2).length + 1 +
                  (encOption (encPair encBits encBits) forged').length :=
                length_encPair (app.2, forged')
              have hm0 : (encMapState (reg, none)).length =
                  2 * (encRegistryState reg).length + 1 +
                  (encOption (encPair encBits encBits) none).length :=
                length_encPair (reg, none)
              dsimp only [resources]
              omega
          | false =>
              rw [mapRStoppedHandler_false_none] at hr
              dsimp only at hr
              cases hl : registryLookup reg did with
              | none =>
                  rw [hl] at hr
                  simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
                  subst hr
                  exact ⟨by simp, by dsimp only; omega⟩
              | some old =>
                  rw [hl] at hr
                  dsimp only at hr
                  by_cases hok :
                      (!old.tombstoned && decide (old.ver < 2 + verCap c.1.1.1.1)) = true
                  · simp only [hok, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
                      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
                    obtain ⟨sig, hsig, rfl⟩ := hr
                    dsimp only
                    have hlt : old.ver < 2 + verCap c.1.1.1.1 := by
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok; exact hok.2
                    have hnatLen : (encNat (old.ver + 1)).length ≤ 2 + verCap c.1.1.1.1 := by
                      have hsz : (encNat (old.ver + 1)).length ≤ old.ver + 1 := by
                        rw [encNat_apply, Nat.size_eq_bits_len]
                        exact Nat.size_le.mpr Nat.lt_two_pow_self
                      omega
                    have hpair := length_unframe_add_dropFrame_le arg
                    set cid := ((Decoder.pair Decoder.bits Decoder.bits).decode arg).1
                    set com := ((Decoder.pair Decoder.bits Decoder.bits).decode arg).2
                    have hcidL : cid.length ≤ arg.length := by
                      change (unframe arg).length ≤ arg.length; omega
                    have hcomL : com.length ≤ arg.length := by
                      change (dropFrame arg).length ≤ arg.length; omega
                    set msg := authMessage did cid (old.ver + 1) com
                    have hmsgL : msg.length ≤ msgB c arg.length := by
                      dsimp only [msg, msgB, did]
                      simp only [authMessage_eq_encPair, length_encPair, encBits_apply,
                        encBool_apply, List.length_singleton]
                      omega
                    have hsigL : sig.length ≤ sB c arg.length := by
                      have hp := hsignLen (sk, msg) sig hsig
                      simp only [length_encPair, encBits_apply] at hp
                      have hskEq : sk.length = (S.detKeyGen c.1.1.1.1 c.1.2).2.length := rfl
                      dsimp only [sB]
                      exact hp.trans (Nat.mul_le_mul_left cs
                        (Nat.pow_le_pow_left (by omega) ds))
                    have hreplyL : (encPair encNat encBits (old.ver + 1, sig)).length ≤
                        2 * (2 + verCap c.1.1.1.1) + sB c arg.length + 1 := by
                      rw [length_encPair]; simp only [encBits_apply]; omega
                    set reg' := (applyRegistryOpCompact S.verify reg
                      (.update did cid (old.ver + 1) com sig)).2
                    have hregL : (encRegistryState reg').length ≤
                        (encRegistryState reg).length + 8 * arg.length +
                          4 * (2 + verCap c.1.1.1.1) + 4 * sB c arg.length + 16 := by
                      dsimp only [reg']
                      rw [applyRegistryOpCompact_update, hl]; dsimp only
                      split_ifs
                      · dsimp only
                        have hrr := length_registryReplace_of_lookup_some reg hl
                          (RegistryRecord.mk cid (old.ver + 1) com old.pkOwner sig false none)
                        rw [length_encRegistryRecord, length_encRegistryRecord] at hrr
                        have hnone : (encOption encBits none).length = 0 := by simp
                        simp only [hnone] at hrr
                        omega
                      · dsimp only; omega
                    have hm1 : (encMapState (reg', none)).length =
                        2 * (encRegistryState reg').length + 1 := by
                      rw [length_encPair (reg', none)]; simp
                    have hm0 : (encMapState (reg, none)).length =
                        2 * (encRegistryState reg).length + 1 := by
                      rw [length_encPair (reg, none)]; simp
                    dsimp only [resources]
                    exact ⟨by omega, by omega⟩
                  · simp only [Bool.eq_false_iff.mpr hok, Bool.false_eq_true, ↓reduceIte,
                      ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
                    subst hr
                    exact ⟨by simp, by dsimp only; omega⟩
  have hpost : ComputableInPolyTime
      (fun out : Unit × (Option (List Bool) × KdfCache) × MapState => out.2.1.1.getD [])
      (encPair (encFinEnum Unit) encState) encBits :=
    ComputableInPolyTime.optionGetDWithInput
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.snd _ _)))
      (.const [])
  have hstep3 : IsOraclePPTOn encCaller encBits
      (fun c : Caller => do
        let did := didFromKey inLen hmac ctxDid normId c.1.1.1.1 c.1.1.2
        let keys := S.detKeyGen c.1.1.1.1 c.1.2
        let view := encMapView (did, keys.1, initCid c.1.1.1.1, initCommit c.1.1.1.1, c.2)
        let out ← (OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (mapDMonitorHandler S.toWordSignatureScheme verCap c.1.1.1.1
              (saltLookup c.1.1.1.1) (paramsLookup c.1.1.1.1) c.1.1.1.2 did keys.2))
          (A c.1.1.1.1 view)).run
          ((none, []), (mapDInitReg did (initCid c.1.1.1.1) (initCommit c.1.1.1.1) keys.1, none))
        return out.2.1.1.getD []) :=
    (hrun.map hpost).congr fun _ _ _ _ => by simp [ProbOracleComp.runWith_map]
  exact (hsamp1.bind_with (hsamp2.bind_with (hsign1.bind_with hstep3))).isOraclePPT

/-! ### Query-Bound & Monitor Equivalence Bridges -/

/-- Prepending a pure `ProbComp` sample does not increase the oracle query bound. -/
theorem isQueryBounded_sample_bind {Op α β : Type} {Q : ℕ}
    (p : ProbComp α) {f : α → WordOracleComp Op β}
    (hf : ∀ a ∈ (ProbComp.eval p).support, (f a).IsQueryBounded Q) :
    (ProbOracleComp.sample p >>= f).IsQueryBounded Q := by
  induction p using OracleComp.induction with
  | pure a =>
      have ha : a ∈ (ProbComp.eval (pure a)).support := by simp
      simpa [ProbOracleComp.sample] using hf a ha
  | query_bind k cont ih =>
      have hq' : (OracleComp.query k : ProbComp (Fin (k + 1))) = ProbComp.unifFin k := rfl
      simp only [PFunctor.FreeM.bind_eq_bind, hq', ProbOracleComp.sample_bind,
        ProbOracleComp.sample_unifFin, bind_assoc]
      have hstep : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1))
          (OracleComp.query (Sum.inl k) >>=
            fun x => ProbOracleComp.sample (cont x) >>= f) (Q + 0) :=
        OracleComp.IsCostBounded.liftBind (Sum.inl k)
          (fun x => ProbOracleComp.sample (cont x) >>= f) Q fun x => by
            have hx : x ∈ (ProbComp.eval (ProbComp.unifFin k)).support := by
              simp [ProbComp.eval_unifFin]
            have hfx : ∀ a ∈ (ProbComp.eval (cont x)).support, (f a).IsQueryBounded Q :=
              fun a ha => by
                refine hf a ?_
                simp only [PFunctor.FreeM.bind_eq_bind, hq', ProbComp.eval_bind,
                  PMF.mem_support_bind_iff]
                exact ⟨x, hx, ha⟩
            exact ih x hfx
      simpa only [ProbOracleComp.IsQueryBounded, Nat.add_zero] using hstep

/-- Evaluating a two-layer `runState` ∘ `interpret` on `ProbOracleComp.sample p >>= f` pulls `p`
outside as a `PMF.bind`. -/
theorem eval_runState_interpret_sample_bind {Op S₁ S₂ α β γ : Type}
    (h1 : Op × List Bool → StateT S₁ (WordOracleComp Unit) (List Bool))
    (h2 : Unit × List Bool → StateT S₂ ProbComp (List Bool))
    (p : ProbComp α) (f : α → WordOracleComp Op β) (s1 : S₁) (s2 : S₂)
    (post : ((β × S₁) × S₂) → γ) :
    (ProbComp.eval
      ((((OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))) h1)
        (ProbOracleComp.sample p >>= f)).run s1).runState h2).run s2)).map post =
    (ProbComp.eval p).bind fun a =>
      (ProbComp.eval
        ((((OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))) h1)
          (f a)).run s1).runState h2).run s2)).map post := by
  induction p using OracleComp.induction with
  | pure a =>
      simp [ProbOracleComp.sample]
  | query_bind k cont ih =>
      have hq' : (OracleComp.query k : ProbComp (Fin (k + 1))) = ProbComp.unifFin k := rfl
      rw [PFunctor.FreeM.bind_eq_bind, hq', ProbOracleComp.sample_bind,
        ProbOracleComp.sample_unifFin, bind_assoc]
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
        StateT.run_bind, StateT.run_lift, ProbOracleComp.runState_bind,
        ProbOracleComp.runState_sample, ProbOracleComp.runState_pure, StateT.run_pure,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
      refine PMF.bind_congr_on_support _ _ _ fun x _ => ?_
      simpa only [OracleComp.interpret_bind, StateT.run_bind, ProbOracleComp.runState_bind,
        ProbComp.eval_bind, PMF.map_bind] using ih x

private lemma mapDMonitorHandler_inl_false_run (S : WordSignatureScheme)
    (verCap : ℕ → ℕ) (n : ℕ) (salt : List Bool) (params : Argon2Params)
    (targetKey didStar skStar arg : List Bool) (found : Option (List Bool)) (cH : KdfCache)
    (st : MapState) :
    (mapDMonitorHandler S verCap n salt params targetKey didStar skStar (Sum.inl false, arg)).run
      ((found, cH), st) =
    (fun v =>
      let decoded := decArgonQuery.decode arg
      let hit := (encArgonQuery (decoded.1, salt, params) == arg) && (v == targetKey)
      let found' := if hit then some decoded.1 else found
      (v, ((found', cH), st))) <$> (List.take n <$> ProbOracleComp.query ((), arg)) := rfl

private lemma mapDMonitorHandler_inl_true_run (S : WordSignatureScheme)
    (verCap : ℕ → ℕ) (n : ℕ) (salt : List Bool) (params : Argon2Params)
    (targetKey didStar skStar arg : List Bool) (found : Option (List Bool)) (cH : KdfCache)
    (st : MapState) :
    (mapDMonitorHandler S verCap n salt params targetKey didStar skStar (Sum.inl true, arg)).run
      ((found, cH), st) =
    ProbOracleComp.sample
      ((fun r => (r.1, ((found, r.2), st))) <$>
        memoize (fun _ => BitString.sampleList n) arg cH) := rfl

private lemma mapDMonitorHandler_inr_run (S : WordSignatureScheme)
    (verCap : ℕ → ℕ) (n : ℕ) (salt : List Bool) (params : Argon2Params)
    (targetKey didStar skStar : List Bool) (ch : Bool) (arg : List Bool)
    (found : Option (List Bool)) (cH : KdfCache) (st : MapState) :
    (mapDMonitorHandler S verCap n salt params targetKey didStar skStar (Sum.inr ch, arg)).run
      ((found, cH), st) =
    ProbOracleComp.sample
      ((fun r => (r.1, ((found, cH), r.2))) <$>
        mapRStoppedHandler S verCap n didStar skStar (ch, arg) st) := rfl

private lemma kdfMonitorHandler_map_inl_false_run (S : WordSignatureScheme)
    (verCap : ℕ → ℕ) (n : ℕ) (salt : List Bool) (params : Argon2Params)
    (targetKey didStar skStar arg : List Bool) (found : Option (List Bool)) (cH : KdfCache)
    (st : MapState) :
    (kdfMonitorHandler n salt params targetKey (mapRStoppedHandler S verCap n didStar skStar)
      (Sum.inl false, arg)).run (found, cH, st) =
    (do
      let v ← ProbOracleComp.query ((), arg)
      let decoded := decArgonQuery.decode arg
      let hit := (encArgonQuery (decoded.1, salt, params) == arg) && (v == targetKey)
      let found' := if hit then some decoded.1 else found
      return (v, found', cH, st)) := rfl

private lemma kdfMonitorHandler_map_inl_true_run (S : WordSignatureScheme)
    (verCap : ℕ → ℕ) (n : ℕ) (salt : List Bool) (params : Argon2Params)
    (targetKey didStar skStar arg : List Bool) (found : Option (List Bool)) (cH : KdfCache)
    (st : MapState) :
    (kdfMonitorHandler n salt params targetKey (mapRStoppedHandler S verCap n didStar skStar)
      (Sum.inl true, arg)).run (found, cH, st) =
    (do
      let (v, cH') ← ProbOracleComp.sample (memoize (fun _ => BitString.sampleList n) arg cH)
      return (v, found, cH', st)) := rfl

private lemma kdfMonitorHandler_map_inr_run (S : WordSignatureScheme)
    (verCap : ℕ → ℕ) (n : ℕ) (salt : List Bool) (params : Argon2Params)
    (targetKey didStar skStar : List Bool) (ch : Bool) (arg : List Bool)
    (found : Option (List Bool)) (cH : KdfCache) (st : MapState) :
    (kdfMonitorHandler n salt params targetKey (mapRStoppedHandler S verCap n didStar skStar)
      (Sum.inr ch, arg)).run (found, cH, st) =
    (do
      let (v, st') ← ProbOracleComp.sample
        (mapRStoppedHandler S verCap n didStar skStar (ch, arg) st)
      return (v, found, cH, st')) := rfl

/-- Exact distributional equality between `mapDMonitorHandler` (which truncates Argon2id replies
via `List.take n`) and `kdfMonitorHandler` on `mapRStoppedHandler` whenever all entries in the
Argon2id cache have length `n`. -/
theorem runMapDMonitor_eq_runKdfMonitor (S : WordSignatureScheme)
    (verCap : ℕ → ℕ) (n : ℕ) (salt : List Bool) (params : Argon2Params)
    (targetKey didStar skStar : List Bool) {α : Type}
    (prog : WordOracleComp (Bool ⊕ Bool) α)
    (found : Option (List Bool)) (cH : KdfCache) (st : MapState) (cA : KdfCache)
    (hcA : ∀ e ∈ cA, e.2.length = n) :
    (ProbComp.eval
      ((((OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (mapDMonitorHandler S verCap n salt params targetKey didStar skStar))
        prog).run ((found, cH), st)).runState
        (fun req : Unit × List Bool => memoize (fun _ => BitString.sampleList n) req.2)).run
        cA)).map (fun r => (r.1.2.1.1.getD [], r.2)) =
    (ProbComp.eval
      ((((OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (kdfMonitorHandler n salt params targetKey
            (mapRStoppedHandler S verCap n didStar skStar)))
        prog).run (found, cH, st)).runState
        (fun req : Unit × List Bool => memoize (fun _ => BitString.sampleList n) req.2)).run
        cA)).map (fun r => (r.1.2.1.getD [], r.2)) := by
  induction prog using OracleComp.induction generalizing found cH st cA with
  | pure a =>
      simp [ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure]
  | query_bind q cont ih =>
      cases q with
      | inl k =>
          simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
            OracleComp.interpret_query, OracleComp.sumHandler,
            ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
            ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_lift, StateT.run_pure,
            ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
          exact PMF.bind_congr_on_support _ _ _ fun x _ => ih x found cH st cA hcA
      | inr req =>
          rcases req with ⟨ch, arg⟩
          cases ch with
          | inl kdfCh =>
              cases kdfCh with
              | true =>
                  simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
                    OracleComp.interpret_query, OracleComp.sumHandler,
                    StateT.run_bind, ProbOracleComp.runState_bind,
                    mapDMonitorHandler_inl_true_run, kdfMonitorHandler_map_inl_true_run,
                    ProbOracleComp.runState_sample, ProbOracleComp.runState_pure,
                    StateT.run_lift, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_map,
                    ProbComp.eval_pure, PMF.map_bind, PMF.bind_map, PMF.bind_bind, PMF.pure_bind,
                    Function.comp_def]
                  exact PMF.bind_congr_on_support _ _ _ fun r _ => ih r.1 found r.2 st cA hcA
              | false =>
                  simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
                    OracleComp.interpret_query, OracleComp.sumHandler,
                    StateT.run_bind, ProbOracleComp.runState_bind,
                    mapDMonitorHandler_inl_false_run, kdfMonitorHandler_map_inl_false_run,
                    ProbOracleComp.runState_map, ProbOracleComp.runState_query,
                    ProbOracleComp.runState_pure, StateT.run_map, StateT.run_pure,
                    ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
                    PMF.map_bind, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
                  simp only [StateT.run, ProbComp.eval_memoize, BitString.eval_sampleList]
                  refine PMF.bind_congr_on_support _ _ _ fun r hr => ?_
                  have hinv := RandomOracle.memoize_invariant (fun _ => BitString.uniformList n)
                    (fun _ v => v.length = n) arg cA hcA
                    (fun _ hv => BitString.length_of_mem_support_uniformList hv) r hr
                  have htake : r.1.take n = r.1 := List.take_of_length_le (le_of_eq hinv.1)
                  rw [htake]
                  simpa only [StateT.run] using ih r.1 _ cH st r.2 hinv.2
          | inr regCh =>
              simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
                OracleComp.interpret_query, OracleComp.sumHandler,
                StateT.run_bind, ProbOracleComp.runState_bind,
                mapDMonitorHandler_inr_run, kdfMonitorHandler_map_inr_run,
                ProbOracleComp.runState_sample, ProbOracleComp.runState_pure,
                StateT.run_lift, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_map,
                ProbComp.eval_pure, PMF.map_bind, PMF.bind_map, PMF.bind_bind, PMF.pure_bind,
                Function.comp_def]
              exact PMF.bind_congr_on_support _ _ _ fun r _ => ih r.1 found cH r.2 cA hcA

end Papers.arxiv_2603_02690
