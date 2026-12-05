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

public import Papers.arxiv_2603_02690.RegistryPolyTime
public import CslibFrontier.Crypto.Computational.WordSignature
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryComparison
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Languages.Probabilistic.QueryCount
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PolyTime

/-!
# Mapping Integrity — Random-Key Model (Definition 2 and Theorem 2(R))

This module formalizes the Mapping-Integrity security game `G_map` (Definition 2,
`main.tex:599-614`) and proves Theorem 2 in the primary random-key model (Model (R),
`thm:map`, `main.tex:670-712`) for VA-DAR:

* **Definition 2 (`mapRGame`, `mapRAdvantage`)**:
  The challenger samples `(pkStar, skStar) ← S.keyGen n`, signs the initial version-1
  registration for `DID*`, initializes the registry atomically via `applyRegistryOp`, and gives
  the adversary `(DID*, pkStar, initCid, initCommit, initSig)` together with adaptive access to:
  (i) an honest update oracle on `DID*` (returning fresh `(ver, sig)` pairs for attacker-chosen
  `(cid, commit)` tuples) and (ii) an arbitrary registry write oracle executing `applyRegistryOp`
  on arbitrary `create`/`update`/`delete` operations for any `DID`. The adversary wins if any
  adversarial registry write on `DID*` is accepted.
* **Theorem 2(R) (`theorem_mapping_integrity_random_key`,
  `theorem_mapping_integrity_random_key_negligible`)**:
  Constructs an explicit uniform strict oracle-PPT EUF-CMA forger `mapRToForger` (`IsOraclePPT`)
  satisfying `mapRAdvantage S didStar initCid initCommit A n ≤ Adv^euf-cma_S(mapRToForger, n)`
  for every query-bounded adversary, yielding `Negligible (mapRAdvantage ...)` under `S.EUFCMA`.

## Main definitions

* `Papers.arxiv_2603_02690.MapRAdversary`
* `Papers.arxiv_2603_02690.mapRHandler`, `mapRGame`, `mapRAdvantage`
* `Papers.arxiv_2603_02690.mapRForgerHandler`, `mapRToForger`

## Main results

* `Papers.arxiv_2603_02690.isOraclePPT_mapRToForger`
* `Papers.arxiv_2603_02690.theorem_mapping_integrity_random_key`
* `Papers.arxiv_2603_02690.theorem_mapping_integrity_random_key_negligible`
-/

public section

namespace Papers.arxiv_2603_02690

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Definition 2 (`G_map`) — Random-Key Model (Model R) -/

/-- An adversary in `G_map` (Model R, Definition 2) receives `(n, view)` with adaptive access to
two oracles:
* `false` — Honest Update Oracle on `didStar` (takes `encPair encBits encBits (cid, commit)`,
  returns `encPair encNat encBits (newVer, sig)`),
* `true` — Arbitrary Registry Write Oracle (takes an encoded `RegistryOp` for any `DID`,
  executes `applyRegistryOp`, returns `encBool accepted`). -/
abbrev MapRAdversary := ℕ → List Bool → WordOracleComp Bool Unit

/-- Stateful oracle handler for `G_map` (Model R), using the exact `applyRegistryOp` semantics
of `Protocol.lean`. -/
@[expose] noncomputable def mapRHandler (S : WordSignatureScheme)
    (didStar skStar : List Bool) (req : Bool × List Bool) :
    StateT MapState ProbComp (List Bool) :=
  fun ⟨reg, forged⟩ =>
    if req.1 then
      let op := decodeRegistryOp req.2
      let (acc, reg') := applyRegistryOp S.verify reg op
      let forged' :=
        match forged with
        | some f => some f
        | none =>
            if (op.targetDid == didStar) && acc then
              some (op.authPayload, op.authProof)
            else
              none
      pure (encBool acc, reg', forged')
    else
      let (cid, commit) := (Decoder.pair Decoder.bits Decoder.bits).decode req.2
      match registryLookup reg didStar with
      | some old =>
          if !old.tombstoned then do
            let newVer := old.ver + 1
            let msg := authMessage didStar cid newVer commit
            let sig ← S.sign skStar msg
            let reg' :=
              (applyRegistryOp S.verify reg (.update didStar cid newVer commit sig)).2
            return (encPair encNat encBits (newVer, sig), reg', forged)
          else
            pure ([], reg, forged)
      | none => pure ([], reg, forged)

/-- Action of `mapRHandler` on a write-oracle query `(true, arg)`. -/
theorem mapRHandler_true (S : WordSignatureScheme) (didStar skStar arg : List Bool)
    (reg : RegistryState) (forged : Option (List Bool × List Bool)) :
    mapRHandler S didStar skStar (true, arg) (reg, forged) =
      let op := decodeRegistryOp arg
      let (acc, reg') := applyRegistryOp S.verify reg op
      let forged' :=
        match forged with
        | some f => some f
        | none =>
            if (op.targetDid == didStar) && acc then
              some (op.authPayload, op.authProof)
            else
              none
      pure (encBool acc, reg', forged') := rfl

/-- Action of `mapRHandler` on an honest-update oracle query `(false, arg)`. -/
theorem mapRHandler_false (S : WordSignatureScheme) (didStar skStar arg : List Bool)
    (reg : RegistryState) (forged : Option (List Bool × List Bool)) :
    mapRHandler S didStar skStar (false, arg) (reg, forged) =
      let (cid, commit) := (Decoder.pair Decoder.bits Decoder.bits).decode arg
      match registryLookup reg didStar with
      | some old =>
          if !old.tombstoned then do
            let newVer := old.ver + 1
            let msg := authMessage didStar cid newVer commit
            let sig ← S.sign skStar msg
            let reg' :=
              (applyRegistryOp S.verify reg (.update didStar cid newVer commit sig)).2
            return (encPair encNat encBits (newVer, sig), reg', forged)
          else
            pure ([], reg, forged)
      | none => pure ([], reg, forged) := rfl

/-- **Definition 2 (`def:map`, Model R)**: The Mapping-Integrity security experiment `G_map`
under the random-key owner provisioning model (`main.tex:599-614`, `thm:map` Model R). -/
@[expose] noncomputable def mapRGame (S : WordSignatureScheme)
    (didStar initCid initCommit : ℕ → List Bool) (A : MapRAdversary) (n : ℕ) :
    ProbComp Bool := do
  let (pkStar, skStar) ← S.keyGen n
  let m₁ := authMessage (didStar n) (initCid n) 1 (initCommit n)
  let initSig ← S.sign skStar m₁
  let initReg :=
    (applyRegistryOp S.verify []
      (.create (didStar n) (initCid n) (initCommit n) pkStar initSig)).2
  let view := encMapView (didStar n, pkStar, initCid n, initCommit n, initSig)
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (mapRHandler S (didStar n) skStar))
    (A n view)).run (initReg, none)
  return out.2.2.isSome

/-- Expansion of `mapRGame` into key generation, initial registration, and adversary execution. -/
theorem mapRGame_eq (S : WordSignatureScheme)
    (didStar initCid initCommit : ℕ → List Bool) (A : MapRAdversary) (n : ℕ) :
    mapRGame S didStar initCid initCommit A n = do
      let (pkStar, skStar) ← S.keyGen n
      let m₁ := authMessage (didStar n) (initCid n) 1 (initCommit n)
      let initSig ← S.sign skStar m₁
      let initReg :=
        (applyRegistryOp S.verify []
          (.create (didStar n) (initCid n) (initCommit n) pkStar initSig)).2
      let view := encMapView (didStar n, pkStar, initCid n, initCommit n, initSig)
      let out ← (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (mapRHandler S (didStar n) skStar))
        (A n view)).run (initReg, none)
      return out.2.2.isSome := rfl

/-- Mapping-integrity advantage `Adv^map_A(n)` in Model (R). -/
@[expose] noncomputable def mapRAdvantage (S : WordSignatureScheme)
    (didStar initCid initCommit : ℕ → List Bool) (A : MapRAdversary) (n : ℕ) : ℝ≥0 :=
  Game.succProbability (ProbComp.eval (mapRGame S didStar initCid initCommit A n))

/-- `mapRAdvantage` equals the success probability of `mapRGame`. -/
theorem mapRAdvantage_eq (S : WordSignatureScheme)
    (didStar initCid initCommit : ℕ → List Bool) (A : MapRAdversary) (n : ℕ) :
    mapRAdvantage S didStar initCid initCommit A n =
      Game.succProbability (ProbComp.eval (mapRGame S didStar initCid initCommit A n)) := rfl

/-! ### Explicit EUF-CMA Forger Reduction (`mapRToForger`) -/

/-- Open stateful handler simulating `mapRHandler` using an external signing oracle (`Unit`
channel) with signature-length truncation `sigBound`, version cap `verCap`, and compact
registry updates (`applyRegistryOpCompact`). Once a valid forgery is recorded (`forged.isSome`),
all further queries return `[]` without querying the signing oracle. -/
@[expose] noncomputable def mapRForgerHandler (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) (verCap : ℕ → ℕ) (n : ℕ) (didStar : List Bool)
    (req : Bool × List Bool) :
    StateT MapState (WordOracleComp Unit) (List Bool) :=
  fun ⟨reg, forged⟩ =>
    if forged.isSome then
      pure ([], reg, forged)
    else if req.1 then
      let op := decodeRegistryOp req.2
      let (acc, reg') := applyRegistryOpCompact S.verify reg op
      let forged' :=
        if (op.targetDid == didStar) && acc then
          some (op.authPayload, op.authProof)
        else
          none
      pure (encBool acc, reg', forged')
    else
      let (cid, commit) := (Decoder.pair Decoder.bits Decoder.bits).decode req.2
      match registryLookup reg didStar with
      | some old =>
          if !old.tombstoned && decide (old.ver < 2 + verCap n) then
            let newVer := old.ver + 1
            let msg := authMessage didStar cid newVer commit
            (fun sig =>
              let reg' :=
                (applyRegistryOpCompact S.verify reg
                  (.update didStar cid newVer commit sig)).2
              (encPair encNat encBits (newVer, sig), reg', none)) <$>
              (List.take (sigBound n msg.length) <$> ProbOracleComp.query ((), msg))
          else
            pure ([], reg, none)
      | none => pure ([], reg, none)

/-- Once a forgery is recorded, `mapRForgerHandler` stops and returns `[]` unchanged. -/
theorem mapRForgerHandler_of_forged (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) (verCap : ℕ → ℕ) (n : ℕ) (didStar : List Bool)
    (req : Bool × List Bool) (reg : RegistryState) {forged : Option (List Bool × List Bool)}
    (hf : forged.isSome = true) :
    mapRForgerHandler S sigBound verCap n didStar req (reg, forged) =
      pure ([], reg, forged) := by
  simp [mapRForgerHandler, hf]

/-- Action of `mapRForgerHandler` on a write query `(true, arg)` before forgery. -/
theorem mapRForgerHandler_true_none (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) (verCap : ℕ → ℕ) (n : ℕ) (didStar arg : List Bool)
    (reg : RegistryState) :
    mapRForgerHandler S sigBound verCap n didStar (true, arg) (reg, none) =
      let op := decodeRegistryOp arg
      let (acc, reg') := applyRegistryOpCompact S.verify reg op
      let forged' :=
        if (op.targetDid == didStar) && acc then
          some (op.authPayload, op.authProof)
        else
          none
      pure (encBool acc, reg', forged') := rfl

/-- Action of `mapRForgerHandler` on an update query `(false, arg)` before forgery. -/
theorem mapRForgerHandler_false_none (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) (verCap : ℕ → ℕ) (n : ℕ) (didStar arg : List Bool)
    (reg : RegistryState) :
    mapRForgerHandler S sigBound verCap n didStar (false, arg) (reg, none) =
      let (cid, commit) := (Decoder.pair Decoder.bits Decoder.bits).decode arg
      match registryLookup reg didStar with
      | some old =>
          if !old.tombstoned && decide (old.ver < 2 + verCap n) then
            let newVer := old.ver + 1
            let msg := authMessage didStar cid newVer commit
            (fun sig =>
              let reg' :=
                (applyRegistryOpCompact S.verify reg
                  (.update didStar cid newVer commit sig)).2
              (encPair encNat encBits (newVer, sig), reg', none)) <$>
              (List.take (sigBound n msg.length) <$> ProbOracleComp.query ((), msg))
          else
            pure ([], reg, none)
      | none => pure ([], reg, none) := rfl

/-- Explicit EUF-CMA forger `F_A` reducing `G_map` (Model R) to `S.eufCmaGame` (`thm:map`
Model R, `main.tex:670-712`). -/
@[expose] noncomputable def mapRToForger (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) (verCap : ℕ → ℕ)
    (didStar initCid initCommit : ℕ → List Bool) (A : MapRAdversary) : Forger :=
  fun n pkStar => do
    let m₁ := authMessage (didStar n) (initCid n) 1 (initCommit n)
    let initSig ← List.take (sigBound n m₁.length) <$> ProbOracleComp.query ((), m₁)
    let initReg :=
      (applyRegistryOpCompact S.verify []
        (.create (didStar n) (initCid n) (initCommit n) pkStar initSig)).2
    let view := encMapView (didStar n, pkStar, initCid n, initCommit n, initSig)
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (mapRForgerHandler S sigBound verCap n (didStar n)))
      (A n view)).run (initReg, none)
    return out.2.2.getD ([], [])

/-! ### Strict Uniform Oracle-PPT Certificate for `mapRToForger` -/

private theorem isOraclePPTOn_mapRForgerHandler (S : WordSignatureScheme)
    {sigBound : ℕ → ℕ → ℕ} {verCap : ℕ → ℕ} {didStar : ℕ → List Bool}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      (encPair encUnary encUnary) encUnary)
    (hverCap : ComputableInPolyTime verCap encUnary encUnary)
    (hdidStar : ComputableInPolyTime didStar encUnary encBits) :
    IsOraclePPTOn
      (encHandlerCall (encPair (encPair encUnary encBits) encBits) encBool encMapState)
      (encPair encBits encMapState)
      (fun ⟨caller, req, st⟩ =>
        mapRForgerHandler S sigBound verCap caller.1.1 (didStar caller.1.1) req st) := by
  let Caller := (ℕ × List Bool) × List Bool
  let encCaller : Caller ↪ List Bool := encPair (encPair encUnary encBits) encBits
  let ECall := encHandlerCall encCaller encBool encMapState
  have hcall_n : ComputableInPolyTime (fun p : Caller × (Bool × List Bool) × MapState => p.1.1.1)
      ECall encUnary :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hcall_ch : ComputableInPolyTime (fun p : Caller × (Bool × List Bool) × MapState => p.2.1.1)
      ECall encBool :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have hcall_arg : ComputableInPolyTime (fun p : Caller × (Bool × List Bool) × MapState => p.2.1.2)
      ECall encBits :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have hcall_reg : ComputableInPolyTime
      (fun p : Caller × (Bool × List Bool) × MapState => p.2.2.1) ECall encRegistryState :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have hcall_forg : ComputableInPolyTime
      (fun p : Caller × (Bool × List Bool) × MapState => p.2.2.2)
      ECall (encOption (encPair encBits encBits)) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have hcall_did := hdidStar.comp hcall_n
  have hForgedBranch : IsOraclePPTOn (Operation := Unit) ECall (encPair encBits encMapState)
      (fun p : Caller × (Bool × List Bool) × MapState =>
        pure ([], p.2.2.1, p.2.2.2)) :=
    ((ComputableInPolyTime.const []).prod (hcall_reg.prod hcall_forg)).isPPTOn.isOraclePPTOn
      (Operation := Unit)
  have hWriteBranch : IsOraclePPTOn (Operation := Unit) ECall (encPair encBits encMapState)
      (fun p : Caller × (Bool × List Bool) × MapState =>
        let op := decodeRegistryOp p.2.1.2
        let res := applyRegistryOpCompact S.verify p.2.2.1 op
        let forged' :=
          if (op.targetDid == didStar p.1.1.1) && res.1 then
            some (op.authPayload, op.authProof)
          else
            none
        pure (encBool res.1, res.2, forged')) := by
    have happ := computableInPolyTime_applyDecodedOp
      (verify := fun _ => S.verify)
      (fun hpk hmsg hauth => S.computableInPolyTime_verify_comp hpk hmsg hauth)
      hcall_reg hcall_arg
    have hacc := (ComputableInPolyTime.fst _ _).comp happ
    have hreg' := (ComputableInPolyTime.snd _ _).comp happ
    obtain ⟨htarget, hpay, hproof⟩ := computableInPolyTime_decodedOpMeta hcall_arg
    have hcond := (ComputableInPolyTime.beq htarget hcall_did).bool_and' hacc
    have hnoneF : ComputableInPolyTime
        (fun _ : Caller × (Bool × List Bool) × MapState => (none : Option (List Bool × List Bool)))
        ECall (encOption (encPair encBits encBits)) := .const none
    have hforg' := ComputableInPolyTime.ite' hcond
      ((ComputableInPolyTime.optionSome (encPair encBits encBits)).comp (hpay.prod hproof))
      hnoneF
    have hreply : ComputableInPolyTime
        (fun p : Caller × (Bool × List Bool) × MapState =>
          encBool (applyRegistryOpCompact S.verify p.2.2.1 (decodeRegistryOp p.2.1.2)).1)
        ECall encBits :=
      hacc.of_enc_eq fun _ => rfl
    exact (hreply.prod (hreg'.prod hforg')).isPPTOn.isOraclePPTOn (Operation := Unit)
  have hUpdBranch : IsOraclePPTOn ECall (encPair encBits encMapState)
      (fun p : Caller × (Bool × List Bool) × MapState =>
        let (cid, commit) := (Decoder.pair Decoder.bits Decoder.bits).decode p.2.1.2
        match registryLookup p.2.2.1 (didStar p.1.1.1) with
        | some old =>
            if !old.tombstoned && decide (old.ver < 2 + verCap p.1.1.1) then
              let newVer := old.ver + 1
              let msg := authMessage (didStar p.1.1.1) cid newVer commit
              (fun sig =>
                let reg' :=
                  (applyRegistryOpCompact S.verify p.2.2.1
                    (.update (didStar p.1.1.1) cid newVer commit sig)).2
                (encPair encNat encBits (newVer, sig), reg', none)) <$>
                (List.take (sigBound p.1.1.1 msg.length) <$> ProbOracleComp.query ((), msg))
            else
              pure ([], p.2.2.1, none)
        | none => pure ([], p.2.2.1, none)) := by
    have hdec := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime.comp hcall_arg
    have hcid := (ComputableInPolyTime.fst _ _).comp hdec
    have hcom := (ComputableInPolyTime.snd _ _).comp hdec
    have hlook := computableInPolyTime_registryLookup hcall_reg hcall_did
    let defaultRec : RegistryRecord :=
      { cid := [], ver := 0, commit := [], pkOwner := [], auth := [] }
    have hold := ComputableInPolyTime.optionGetDWithInput hlook (.const defaultRec)
    have hisSome := ComputableInPolyTime.optionIsSome hlook
    obtain ⟨_, hfver, _, hfpk, _, hftomb, _⟩ := computableInPolyTime_registryRecord_fields
    have hcapBin : ComputableInPolyTime (fun p : Caller × (Bool × List Bool) × MapState =>
        2 + verCap p.1.1.1) ECall encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.const 2).prod (hverCap.comp hcall_n)))
    have hguard := (hisSome.bool_and'
      (ComputableInPolyTime.bool_not.comp (hftomb.comp hold))).bool_and'
      (ComputableInDegree.natLt.computableInPolyTime.comp ((hfver.comp hold).prod hcapBin))
    have hnewVer := ComputableInDegree.natSucc.computableInPolyTime.comp (hfver.comp hold)
    have hmsg := computableInPolyTime_authMessage hcall_did hcid hnewVer hcom
    have hbound := hsigBound.comp
      (hcall_n.prod (ComputableInPolyTime.length_bits.comp hmsg))
    have hq : IsOraclePPTOn ECall encBits
        (fun p : Caller × (Bool × List Bool) × MapState =>
          let old := (registryLookup p.2.2.1 (didStar p.1.1.1)).getD defaultRec
          let cc := (Decoder.pair Decoder.bits Decoder.bits).decode p.2.1.2
          let msg := authMessage (didStar p.1.1.1) cc.1 (old.ver + 1) cc.2
          List.take (sigBound p.1.1.1 msg.length) <$> ProbOracleComp.query ((), msg)) :=
      IsOraclePPTOn.query_take () hmsg hbound
    let EP := encPair ECall encBits
    have hf1 := ComputableInPolyTime.fst ECall encBits
    have hsig := ComputableInPolyTime.snd ECall encBits
    have hreply : ComputableInPolyTime
        (fun pv : (Caller × (Bool × List Bool) × MapState) × List Bool =>
          let old := (registryLookup pv.1.2.2.1 (didStar pv.1.1.1.1)).getD defaultRec
          encPair encNat encBits (old.ver + 1, pv.2)) EP encBits :=
      ((hnewVer.comp hf1).prod hsig).of_enc_eq fun _ => rfl
    have hupdRec := computableInPolyTime_mkRegistryRecord
      (hcid.comp hf1) (hnewVer.comp hf1) (hcom.comp hf1)
      ((hfpk.comp hold).comp hf1) hsig (.const false) (.const none)
    have hupdOk :=
      (((hisSome.comp hf1).bool_and'
        (ComputableInPolyTime.bool_not.comp ((hftomb.comp hold).comp hf1))).bool_and'
        (ComputableInDegree.natLt.computableInPolyTime.comp
          (((hfver.comp hold).comp hf1).prod (hnewVer.comp hf1)))).bool_and'
      (S.computableInPolyTime_verify_comp
        ((hfpk.comp hold).comp hf1) (hmsg.comp hf1) hsig)
    have hreg' := ComputableInPolyTime.ite' hupdOk
      (computableInPolyTime_registryReplace (hcall_reg.comp hf1) (hcall_did.comp hf1) hupdRec)
      (hcall_reg.comp hf1)
    have hnoneEP : ComputableInPolyTime
        (fun _ : (Caller × (Bool × List Bool) × MapState) × List Bool =>
          (none : Option (List Bool × List Bool)))
        EP (encOption (encPair encBits encBits)) := .const none
    let postFn (p : Caller × (Bool × List Bool) × MapState) (sig : List Bool) :
        List Bool × MapState :=
      let old := (registryLookup p.2.2.1 (didStar p.1.1.1)).getD defaultRec
      let cc := (Decoder.pair Decoder.bits Decoder.bits).decode p.2.1.2
      let reg' :=
        (applyRegistryOpCompact S.verify p.2.2.1
          (.update (didStar p.1.1.1) cc.1 (old.ver + 1) cc.2 sig)).2
      (encPair encNat encBits (old.ver + 1, sig), reg', none)
    have hpost : ComputableInPolyTime (fun pv => postFn pv.1 pv.2)
        (encPair ECall encBits) (encPair encBits encMapState) := by
      refine (hreply.prod (hreg'.prod hnoneEP)).of_enc_eq fun pv => ?_
      dsimp only [postFn]
      rw [applyRegistryOpCompact_update]
      cases hl : registryLookup pv.1.2.2.1 (didStar pv.1.1.1.1) with
      | none => simp [hl]
      | some old =>
          by_cases ht : old.tombstoned = false
          · by_cases hv : S.verify old.pkOwner
                (authMessage (didStar pv.1.1.1.1)
                  ((Decoder.pair Decoder.bits Decoder.bits).decode pv.1.2.1.2).1 (old.ver + 1)
                  ((Decoder.pair Decoder.bits Decoder.bits).decode pv.1.2.1.2).2) pv.2 = true
            · simp [hl, ht, hv]
            · simp [hl, ht, hv]
          · simp [hl, ht]
    have hActive := hq.map_with (f := postFn) hpost
    have hnoneEC : ComputableInPolyTime
        (fun _ : Caller × (Bool × List Bool) × MapState =>
          (none : Option (List Bool × List Bool)))
        ECall (encOption (encPair encBits encBits)) := .const none
    have hIdle : IsOraclePPTOn (Operation := Unit) ECall (encPair encBits encMapState)
        (fun p : Caller × (Bool × List Bool) × MapState =>
          pure ([], p.2.2.1, none)) :=
      ((ComputableInPolyTime.const []).prod
        (hcall_reg.prod hnoneEC)).isPPTOn.isOraclePPTOn (Operation := Unit)
    refine (IsOraclePPTOn.cond hguard hActive hIdle).congr fun p _ _ _ => ?_
    cases hl : registryLookup p.2.2.1 (didStar p.1.1.1) with
    | none => simp [hl]
    | some old =>
        by_cases hok : (!old.tombstoned && decide (old.ver < 2 + verCap p.1.1.1)) = true
        · simp [hl, hok, postFn]
        · simp [hl, Bool.eq_false_iff.mpr hok]
  have hNotForged := IsOraclePPTOn.cond hcall_ch hWriteBranch hUpdBranch
  refine (IsOraclePPTOn.cond (ComputableInPolyTime.optionIsSome hcall_forg)
    hForgedBranch hNotForged).congr fun p _ _ _ => ?_
  rcases p with ⟨c, ⟨ch, arg⟩, ⟨reg, forged⟩⟩
  cases forged <;> cases ch <;> simp [mapRForgerHandler]

private theorem exists_mapRForgerHandler_resources (S : WordSignatureScheme)
    {sigBound : ℕ → ℕ → ℕ} {verCap : ℕ → ℕ} {didStar : ℕ → List Bool}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      (encPair encUnary encUnary) encUnary)
    (hverCap : ComputableInPolyTime verCap encUnary encUnary)
    (hdidStar : ComputableInPolyTime didStar encUnary encBits) :
    ∃ resources : ((ℕ × List Bool) × List Bool) → List Bool → ℕ,
      ComputableInPolyTime (fun p => resources p.1 p.2)
        (encPair (encPair (encPair encUnary encBits) encBits) encBits) encUnary ∧
      ∀ (c : (ℕ × List Bool) × List Bool) (req : Bool × List Bool) (st : MapState)
        (res : List Bool × MapState),
        res ∈ OracleComp.support
          (mapRForgerHandler S sigBound verCap c.1.1 (didStar c.1.1) req st) →
        res.1.length ≤ resources c req.2 ∧
        (encMapState res.2).length ≤ (encMapState st).length + resources c req.2 := by
  obtain ⟨cd, dd, hdecBound⟩ := decRegistryOpTuple.computableInPolyTime.polyBounded_length.exists_le
  obtain ⟨cs, ds, hsigPoly⟩ := hsigBound.polyBounded_length.exists_le
  let msgBound (n wLen : ℕ) : ℕ :=
    2 * (didStar n).length + 4 * wLen + 2 * (2 + verCap n) + 20
  let sBound (n wLen : ℕ) : ℕ :=
    cs * (2 * n + msgBound n wLen + 2) ^ ds
  let decPoly (wLen : ℕ) : ℕ :=
    cd * (wLen + 1) ^ dd
  let resources (c : (ℕ × List Bool) × List Bool) (w : List Bool) : ℕ :=
    80 * decPoly w.length + 16 * w.length + 16 * (2 + verCap c.1.1) +
      16 * sBound c.1.1 w.length + 200
  have hresPoly : ComputableInPolyTime (fun p : ((ℕ × List Bool) × List Bool) × List Bool =>
      resources p.1 p.2)
      (encPair (encPair (encPair encUnary encBits) encBits) encBits) encUnary := by
    have hdidLen : ComputableInPolyTime (fun n : ℕ => (didStar n).length) encUnary encUnary :=
      ComputableInPolyTime.length_bits.comp hdidStar
    have _ := hdidLen
    have _ := hverCap
    dsimp only [resources, decPoly, sBound, msgBound]
    polytime
  refine ⟨resources, hresPoly, fun c req st res hres => ?_⟩
  rcases req with ⟨ch, arg⟩
  rcases st with ⟨reg, forged⟩
  by_cases hforg : forged.isSome = true
  · simp only [mapRForgerHandler, hforg, ↓reduceIte] at hres
    have heq := OracleComp.eq_of_mem_supportWith_pure hres
    subst heq
    exact ⟨by simp, by dsimp only; omega⟩
  · have hforgF : forged.isSome = false := Bool.eq_false_iff.mpr hforg
    cases ch with
    | true =>
        simp only [mapRForgerHandler, hforgF, Bool.false_eq_true, ↓reduceIte] at hres
        have heq := OracleComp.eq_of_mem_supportWith_pure hres
        subst heq
        dsimp only
        have hdecL : (encRegistryOpTuple (decRegistryOpTuple.decode arg)).length ≤
            decPoly arg.length := by
          simpa [decPoly, encBits_apply] using hdecBound arg
        have hfields := length_encRegistryOpTuple_fields (decRegistryOpTuple.decode arg)
        set op := decodeRegistryOp arg
        set app := applyRegistryOpCompact S.verify reg op
        set forged' : Option (List Bool × List Bool) :=
          if (op.targetDid == didStar c.1.1) && app.1 then
            some (op.authPayload, op.authProof)
          else none
        have hreplyL : (encBool app.1).length ≤ 1 := by simp
        have hforg'L : (encOption (encPair encBits encBits) forged').length ≤
            17 * decPoly arg.length + 50 := by
          dsimp only [forged']
          split_ifs
          · rw [encOption_some, List.length_cons, length_encPair]
            simp only [encBits_apply]
            have hpayL : op.authPayload.length ≤ 8 * decPoly arg.length + 20 := by
              have hpure : ∀ (t : ℕ × List Bool × List Bool × ℕ ×
                  List Bool × List Bool × List Bool × Option (List Bool)),
                  let L := (encRegistryOpTuple t).length
                  (if (t.1 == 0) = true then
                    RegistryOp.create t.2.1 t.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2.1
                  else if (t.1 == 1) = true then
                    RegistryOp.update t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.2.1
                  else
                    RegistryOp.delete t.2.1 t.2.2.2.1 t.2.2.2.2.2.2.2
                      t.2.2.2.2.2.2.1).authPayload.length ≤ 8 * L + 20 := by
                intro t
                have hf := length_encRegistryOpTuple_fields t
                rcases t with ⟨tag, did, cid, ver, commit, pkOwner, auth, redirect⟩
                dsimp only at hf ⊢
                obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hf
                have hone : (encNat 1).length ≤ 1 := by decide
                split_ifs <;>
                  simp only [RegistryOp.authPayload_create, RegistryOp.authPayload_update,
                    RegistryOp.authPayload_delete, authMessage_eq_encPair,
                    deleteMessage_eq_encPair, length_encPair, encBits_apply, encBool_apply,
                    List.length_singleton] <;>
                  omega
              exact (hpure (decRegistryOpTuple.decode arg)).trans (by omega)
            have hprL : op.authProof.length ≤ decPoly arg.length := by
              have hpure : ∀ (t : ℕ × List Bool × List Bool × ℕ ×
                  List Bool × List Bool × List Bool × Option (List Bool)),
                  (if (t.1 == 0) = true then
                    RegistryOp.create t.2.1 t.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2.1
                  else if (t.1 == 1) = true then
                    RegistryOp.update t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.2.1
                  else
                    RegistryOp.delete t.2.1 t.2.2.2.1 t.2.2.2.2.2.2.2
                      t.2.2.2.2.2.2.1).authProof.length ≤ (encRegistryOpTuple t).length := by
                intro t
                have hf := length_encRegistryOpTuple_fields t
                rcases t with ⟨tag, did, cid, ver, commit, pkOwner, auth, redirect⟩
                dsimp only at hf ⊢
                split_ifs <;> simp only [RegistryOp.authProof_create, RegistryOp.authProof_update,
                  RegistryOp.authProof_delete] <;> omega
              exact (hpure (decRegistryOpTuple.decode arg)).trans hdecL
            omega
          · simp
        have hregL : (encRegistryState app.2).length ≤
            (encRegistryState reg).length + 24 * decPoly arg.length + 30 := by
          have hr := length_applyRegistryOpCompact_decode_le S.verify reg arg
          dsimp only at hr
          exact hr.trans (by omega)
        have hst1 : (encMapState (app.2, forged')).length =
            2 * (encRegistryState app.2).length + 1 +
            (encOption (encPair encBits encBits) forged').length :=
          length_encPair (app.2, forged')
        have hst0 : (encMapState (reg, forged)).length =
            2 * (encRegistryState reg).length + 1 +
            (encOption (encPair encBits encBits) forged).length :=
          length_encPair (reg, forged)
        dsimp only [resources]
        omega
    | false =>
        have hforged_none : forged = none :=
          Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hforgF)
        subst hforged_none
        simp only [mapRForgerHandler, hforgF, Bool.false_eq_true, ↓reduceIte] at hres
        cases hl : registryLookup reg (didStar c.1.1) with
        | none =>
            rw [hl] at hres
            have heq := OracleComp.eq_of_mem_supportWith_pure hres
            subst heq
            exact ⟨by simp, by dsimp only; omega⟩
        | some old =>
            rw [hl] at hres
            by_cases hok : (!old.tombstoned && decide (old.ver < 2 + verCap c.1.1)) = true
            · simp only [hok, ↓reduceIte, OracleComp.mem_supportWith_map_iff] at hres
              obtain ⟨sig, hsig, rfl⟩ := hres
              obtain ⟨rawSig, _, rfl⟩ := hsig
              dsimp only
              have hlt : old.ver < 2 + verCap c.1.1 := by
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
                exact hok.2
              have hnatLen : (encNat (old.ver + 1)).length ≤ 2 + verCap c.1.1 := by
                have hsz : (encNat (old.ver + 1)).length ≤ old.ver + 1 := by
                  rw [encNat_apply, Nat.size_eq_bits_len]
                  exact Nat.size_le.mpr Nat.lt_two_pow_self
                omega
              have hpair : 2 * (unframe arg).length + (dropFrame arg).length ≤ arg.length :=
                length_unframe_add_dropFrame_le arg
              have hcidL : ((Decoder.pair Decoder.bits Decoder.bits).decode arg).1.length ≤
                  arg.length := by
                change (unframe arg).length ≤ arg.length
                omega
              have hcomL : ((Decoder.pair Decoder.bits Decoder.bits).decode arg).2.length ≤
                  arg.length := by
                change (dropFrame arg).length ≤ arg.length
                omega
              set cid := ((Decoder.pair Decoder.bits Decoder.bits).decode arg).1
              set com := ((Decoder.pair Decoder.bits Decoder.bits).decode arg).2
              set msg := authMessage (didStar c.1.1) cid (old.ver + 1) com
              have hmsgL : msg.length ≤ msgBound c.1.1 arg.length := by
                dsimp only [msg, msgBound]
                simp only [authMessage_eq_encPair, length_encPair, encBits_apply, encBool_apply,
                  List.length_singleton]
                omega
              have hsigBound_le : sigBound c.1.1 msg.length ≤ sBound c.1.1 arg.length := by
                have hp := hsigPoly (c.1.1, msg.length)
                simp only [length_encPair, encUnary_apply, List.length_replicate] at hp
                dsimp only [sBound]
                exact hp.trans (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (by omega) ds))
              have hsigL : (List.take (sigBound c.1.1 msg.length) rawSig).length ≤
                  sBound c.1.1 arg.length :=
                (List.length_take_le _ _).trans hsigBound_le
              have hreplyL : (encPair encNat encBits
                  (old.ver + 1, List.take (sigBound c.1.1 msg.length) rawSig)).length ≤
                  2 * (2 + verCap c.1.1) + sBound c.1.1 arg.length + 1 := by
                rw [length_encPair]
                simp only [encBits_apply]
                omega
              set reg' := (applyRegistryOpCompact S.verify reg
                (.update (didStar c.1.1) cid (old.ver + 1) com
                  (List.take (sigBound c.1.1 msg.length) rawSig))).2
              have hregL : (encRegistryState reg').length ≤
                  (encRegistryState reg).length + 8 * arg.length + 4 * (2 + verCap c.1.1) +
                    4 * sBound c.1.1 arg.length + 16 := by
                dsimp only [reg']
                rw [applyRegistryOpCompact_update, hl]
                dsimp only
                split_ifs
                · dsimp only
                  have hr := length_registryReplace_of_lookup_some reg hl
                    { cid := cid, ver := old.ver + 1, commit := com, pkOwner := old.pkOwner,
                      auth := List.take (sigBound c.1.1 msg.length) rawSig,
                      tombstoned := false, redirect := none }
                  rw [length_encRegistryRecord, length_encRegistryRecord] at hr
                  have hnone : (encOption encBits none).length = 0 := by simp
                  simp only [hnone] at hr
                  omega
                · dsimp only; omega
              have hst1 : (encMapState (reg', none)).length =
                  2 * (encRegistryState reg').length + 1 := by
                rw [length_encPair (reg', none)]
                simp
              have hst0 : (encMapState (reg, none)).length =
                  2 * (encRegistryState reg).length + 1 := by
                rw [length_encPair (reg, none)]
                simp
              dsimp only [resources]
              exact ⟨by omega, by omega⟩
            · simp only [Bool.eq_false_iff.mpr hok, Bool.false_eq_true, ↓reduceIte] at hres
              have heq := OracleComp.eq_of_mem_supportWith_pure hres
              subst heq
              exact ⟨by simp, by dsimp only; omega⟩

/-- `mapRToForger` preserves strict uniform oracle-PPT admissibility (`IsOraclePPT`). -/
theorem isOraclePPT_mapRToForger (S : WordSignatureScheme)
    {sigBound : ℕ → ℕ → ℕ} {verCap : ℕ → ℕ}
    {didStar initCid initCommit : ℕ → List Bool}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      (encPair encUnary encUnary) encUnary)
    (hverCap : ComputableInPolyTime verCap encUnary encUnary)
    (hdidStar : ComputableInPolyTime didStar encUnary encBits)
    (hinitCid : ComputableInPolyTime initCid encUnary encBits)
    (hinitCommit : ComputableInPolyTime initCommit encUnary encBits)
    {A : MapRAdversary} (hA : IsOraclePPT (encFinEnum Unit) A) :
    IsOraclePPT (encPair encBits encBits)
      (mapRToForger S sigBound verCap didStar initCid initCommit A) := by
  let encCaller : ((ℕ × List Bool) × List Bool) ↪ List Bool :=
    encPair (encPair encUnary encBits) encBits
  have hn0 : ComputableInPolyTime (fun p : ℕ × List Bool => p.1)
      (encPair encUnary encBits) encUnary :=
    ComputableInPolyTime.fst _ _
  have hm1 : ComputableInPolyTime
      (fun p : ℕ × List Bool => authMessage (didStar p.1) (initCid p.1) 1 (initCommit p.1))
      (encPair encUnary encBits) encBits :=
    computableInPolyTime_authMessage (hdidStar.comp hn0) (hinitCid.comp hn0) (.const 1)
      (hinitCommit.comp hn0)
  have hsb1 : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        sigBound p.1 (authMessage (didStar p.1) (initCid p.1) 1 (initCommit p.1)).length)
      (encPair encUnary encBits) encUnary :=
    hsigBound.comp (hn0.prod (ComputableInPolyTime.length_bits.comp hm1))
  have hq1 : IsOraclePPTOn (encPair encUnary encBits) encBits
      (fun p : ℕ × List Bool =>
        let m₁ := authMessage (didStar p.1) (initCid p.1) 1 (initCommit p.1)
        List.take (sigBound p.1 m₁.length) <$> ProbOracleComp.query ((), m₁)) :=
    IsOraclePPTOn.query_take () hm1 hsb1
  have hcn : ComputableInPolyTime (fun c : (ℕ × List Bool) × List Bool => c.1.1)
      encCaller encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hcpk : ComputableInPolyTime (fun c : (ℕ × List Bool) × List Bool => c.1.2)
      encCaller encBits :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hcsig : ComputableInPolyTime (fun c : (ℕ × List Bool) × List Bool => c.2)
      encCaller encBits :=
    ComputableInPolyTime.snd _ _
  have hview : ComputableInPolyTime
      (fun c : (ℕ × List Bool) × List Bool =>
        encMapView (didStar c.1.1, c.1.2, initCid c.1.1, initCommit c.1.1, c.2))
      encCaller encBits :=
    ((hdidStar.comp hcn).prod (hcpk.prod ((hinitCid.comp hcn).prod
      ((hinitCommit.comp hcn).prod hcsig)))).of_enc_eq fun _ => rfl
  have hprep : ComputableInPolyTime
      (fun c : (ℕ × List Bool) × List Bool =>
        (c.1.1, encMapView (didStar c.1.1, c.1.2, initCid c.1.1, initCommit c.1.1, c.2)))
      encCaller (encPair encUnary encBits) :=
    hcn.prod hview
  have hinitReg : ComputableInPolyTime
      (fun c : (ℕ × List Bool) × List Bool =>
        ((applyRegistryOpCompact S.verify []
          (.create (didStar c.1.1) (initCid c.1.1) (initCommit c.1.1) c.1.2 c.2)).2,
          (none : Option (List Bool × List Bool))))
      encCaller encMapState := by
    have hcreateMsg := computableInPolyTime_authMessage (hdidStar.comp hcn) (hinitCid.comp hcn)
      (.const 1) (hinitCommit.comp hcn)
    have hverOk := S.computableInPolyTime_verify_comp hcpk hcreateMsg hcsig
    have hrec := computableInPolyTime_mkRegistryRecord (hinitCid.comp hcn) (.const 1)
      (hinitCommit.comp hcn) hcpk hcsig (.const false) (.const none)
    have hst : ComputableInPolyTime
        (fun c : (ℕ × List Bool) × List Bool =>
          if S.verify c.1.2 (authMessage (didStar c.1.1) (initCid c.1.1) 1 (initCommit c.1.1)) c.2
          then [(didStar c.1.1, RegistryRecord.mk (initCid c.1.1) 1 (initCommit c.1.1)
            c.1.2 c.2 false none)]
          else ([] : RegistryState))
        encCaller encRegistryState :=
      ComputableInPolyTime.ite' hverOk
        (ComputableInPolyTime.cons' ((hdidStar.comp hcn).prod hrec) (.const []))
        (.const [])
    exact (hst.of_enc_eq fun c => by
      simp only [applyRegistryOpCompact_create, registryLookup_nil, registryReplace_eq,
        List.filter_nil]
      split_ifs <;> rfl).prod (.const none)
  obtain ⟨resources, hresPoly, hresBound⟩ :=
    exists_mapRForgerHandler_resources S hsigBound hverCap hdidStar
  have hrun : IsOraclePPTOn encCaller (encPair (encFinEnum Unit) encMapState)
      (fun c : (ℕ × List Bool) × List Bool =>
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (mapRForgerHandler S sigBound verCap c.1.1 (didStar c.1.1)))
          (A c.1.1 (encMapView (didStar c.1.1, c.1.2, initCid c.1.1, initCommit c.1.1, c.2)))).run
            ((applyRegistryOpCompact S.verify []
              (.create (didStar c.1.1) (initCid c.1.1) (initCommit c.1.1) c.1.2 c.2)).2,
              none)) := by
    apply hA.run_interpret_preprocess_open
      (operationEncoding := encBool) (stateEncoding := encMapState)
      (handler := fun c => mapRForgerHandler S sigBound verCap c.1.1 (didStar c.1.1))
      (prepare := fun c : (ℕ × List Bool) × List Bool =>
        (c.1.1, encMapView (didStar c.1.1, c.1.2, initCid c.1.1, initCommit c.1.1, c.2)))
      (initial := fun c : (ℕ × List Bool) × List Bool =>
        ((applyRegistryOpCompact S.verify []
          (.create (didStar c.1.1) (initCid c.1.1) (initCommit c.1.1) c.1.2 c.2)).2, none))
      (resources := resources)
      hprep (isOraclePPTOn_mapRForgerHandler S hsigBound hverCap hdidStar)
      hinitReg (fun _ _ => True) (fun _ => trivial) hresPoly
    intro c req st _ res hres
    exact ⟨trivial, hresBound c req st res hres⟩
  have hpost : ComputableInPolyTime
      (fun out : Unit × MapState => out.2.2.getD ([], []))
      (encPair (encFinEnum Unit) encMapState) (encPair encBits encBits) :=
    ComputableInPolyTime.optionGetDWithInput
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
      (.const ([], []))
  have hstep : IsOraclePPTOn encCaller (encPair encBits encBits)
      (fun c : (ℕ × List Bool) × List Bool => do
        let initReg := (applyRegistryOpCompact S.verify []
          (.create (didStar c.1.1) (initCid c.1.1) (initCommit c.1.1) c.1.2 c.2)).2
        let view := encMapView (didStar c.1.1, c.1.2, initCid c.1.1, initCommit c.1.1, c.2)
        let out ← (OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (mapRForgerHandler S sigBound verCap c.1.1 (didStar c.1.1)))
          (A c.1.1 view)).run (initReg, none)
        return out.2.2.getD ([], [])) :=
    (hrun.map hpost).congr fun _ _ _ _ => by
      simp [ProbOracleComp.runWith_map]
  exact (hq1.bind_with hstep).isOraclePPT

/-! ### Exact Simulation & Theorem 2(R): Mapping Integrity in Model (R) -/

private def MapSimRel (S : WordSignatureScheme) (verCap : ℕ → ℕ) (n : ℕ)
    (didStar pkStar : List Bool) (Q : ℕ)
    (st₁ st₂ : MapState) (queried : List (List Bool)) : Prop :=
  match st₁.2 with
  | some _ =>
      ∃ m σ, st₂.2 = some (m, σ) ∧ queried.contains m = false ∧ S.verify pkStar m σ = true
  | none =>
      st₂.2 = none ∧
      (∀ d, registryLookup st₁.1 d = registryLookup st₂.1 d) ∧
      ∃ rec, registryLookup st₁.1 didStar = some rec ∧
        rec.pkOwner = pkStar ∧ rec.tombstoned = false ∧
        rec.ver + Q ≤ 1 + verCap n ∧
        ∀ m ∈ queried, ∃ c v h, m = authMessage didStar c v h ∧ v ≤ rec.ver

private noncomputable def runForgerBody (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) (verCap : ℕ → ℕ) (n : ℕ) (didStar skStar : List Bool)
    {α : Type} (prog : WordOracleComp Bool α) (st : MapState) (queried : List (List Bool)) :
    ProbComp ((α × MapState) × List (List Bool)) :=
  (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k)) (S.signingOracle skStar))
    ((OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (mapRForgerHandler S sigBound verCap n didStar))
      prog).run st)).run queried

private lemma eval_interpret_sample_unifFin {St Op : Type}
    (h : Op × List Bool → StateT St ProbComp (List Bool)) (k : ℕ) (s : St) :
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m)) h)
      (ProbOracleComp.sample (ProbComp.unifFin k))).run s) =
    (ProbComp.eval (ProbComp.unifFin k)).map (fun x => (x, s)) := by
  have hs : ProbOracleComp.sample (spec := fun _ : Op × List Bool => List Bool)
      (ProbComp.unifFin k) = OracleComp.query (Sum.inl k) := by
    simp [ProbOracleComp.sample, ProbComp.unifFin, OracleComp.substitute,
      OracleComp.query, bind_pure]
  rw [hs]
  simp [OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_lift, ProbComp.eval_map]

private lemma signingOracle_run (S : WordSignatureScheme) (sk msg : List Bool)
    (queried : List (List Bool)) :
    (S.signingOracle sk ((), msg)).run queried =
      (fun sig => (sig, msg :: queried)) <$> S.sign sk msg := by
  simp [WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
    SignatureScheme.signingOracleOn, StateT.run, map_eq_bind_pure_comp]

private lemma mapRHandler_true_run (S : WordSignatureScheme) (didStar skStar arg : List Bool)
    (reg : RegistryState) :
    (mapRHandler S didStar skStar (true, arg)).run (reg, none) =
      let op := decodeRegistryOp arg
      let (acc, reg') := applyRegistryOp S.verify reg op
      pure (encBool acc, reg',
        if (op.targetDid == didStar) && acc then some (op.authPayload, op.authProof) else none) :=
  rfl

private lemma mapRHandler_false_run (S : WordSignatureScheme) (didStar skStar arg : List Bool)
    (reg : RegistryState) {rec : RegistryRecord}
    (hrec : registryLookup reg didStar = some rec) (htomb : rec.tombstoned = false) :
    (mapRHandler S didStar skStar (false, arg)).run (reg, none) =
      let cc := (Decoder.pair Decoder.bits Decoder.bits).decode arg
      let newVer := rec.ver + 1
      let msg := authMessage didStar cc.1 newVer cc.2
      do
        let sig ← S.sign skStar msg
        let reg' := (applyRegistryOp S.verify reg (.update didStar cc.1 newVer cc.2 sig)).2
        return (encPair encNat encBits (newVer, sig), reg', none) := by
  change (match registryLookup reg didStar with
    | some old =>
        if !old.tombstoned then do
          let newVer := old.ver + 1
          let msg := authMessage didStar
            ((Decoder.pair Decoder.bits Decoder.bits).decode arg).1 newVer
            ((Decoder.pair Decoder.bits Decoder.bits).decode arg).2
          let sig ← S.sign skStar msg
          let reg' := (applyRegistryOp S.verify reg
            (.update didStar ((Decoder.pair Decoder.bits Decoder.bits).decode arg).1
              newVer ((Decoder.pair Decoder.bits Decoder.bits).decode arg).2 sig)).2
          return (encPair encNat encBits (newVer, sig), reg', none)
        else pure ([], reg, none)
    | none => pure ([], reg, none)) = _
  simp [hrec, htomb]

private lemma mapRForgerHandler_some_run (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) (verCap : ℕ → ℕ) (n : ℕ) (didStar : List Bool)
    (req : Bool × List Bool) (reg : RegistryState) (f : List Bool × List Bool) :
    (mapRForgerHandler S sigBound verCap n didStar req).run (reg, some f) =
      pure ([], reg, some f) :=
  rfl

private lemma mapRForgerHandler_true_run (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) (verCap : ℕ → ℕ) (n : ℕ) (didStar arg : List Bool)
    (reg : RegistryState) :
    (mapRForgerHandler S sigBound verCap n didStar (true, arg)).run (reg, none) =
      let op := decodeRegistryOp arg
      let (acc, reg') := applyRegistryOpCompact S.verify reg op
      pure (encBool acc, reg',
        if (op.targetDid == didStar) && acc then some (op.authPayload, op.authProof) else none) :=
  rfl

private lemma mapRForgerHandler_false_run (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) (verCap : ℕ → ℕ) (n : ℕ) (didStar arg : List Bool)
    (reg : RegistryState) {rec : RegistryRecord}
    (hrec : registryLookup reg didStar = some rec)
    (htomb : rec.tombstoned = false) (hcap : decide (rec.ver < 2 + verCap n) = true) :
    (mapRForgerHandler S sigBound verCap n didStar (false, arg)).run (reg, none) =
      let cc := (Decoder.pair Decoder.bits Decoder.bits).decode arg
      let newVer := rec.ver + 1
      let msg := authMessage didStar cc.1 newVer cc.2
      (fun sig =>
        let reg' := (applyRegistryOpCompact S.verify reg
          (.update didStar cc.1 newVer cc.2 sig)).2
        (encPair encNat encBits (newVer, sig), reg', none)) <$>
        (List.take (sigBound n msg.length) <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), msg)) := by
  change (match registryLookup reg didStar with
    | some old =>
        if !old.tombstoned && decide (old.ver < 2 + verCap n) then
          let cc := (Decoder.pair Decoder.bits Decoder.bits).decode arg
          let newVer := old.ver + 1
          let msg := authMessage didStar cc.1 newVer cc.2
          (fun sig =>
            let reg' := (applyRegistryOpCompact S.verify reg
              (.update didStar cc.1 newVer cc.2 sig)).2
            (encPair encNat encBits (newVer, sig), reg', none)) <$>
            (List.take (sigBound n msg.length) <$>
              ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), msg))
        else pure ([], reg, none)
    | none => pure ([], reg, none)) = _
  simp [hrec, htomb, hcap]

private lemma eval_runForgerBody_of_some (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) (verCap : ℕ → ℕ) (n : ℕ) (didStar pkStar skStar : List Bool)
    {α : Type} (prog : WordOracleComp Bool α)
    (reg : RegistryState) {m σ : List Bool} {queried : List (List Bool)}
    (hfresh : queried.contains m = false) (hver : S.verify pkStar m σ = true) :
    ((ProbComp.eval (runForgerBody S sigBound verCap n didStar skStar prog (reg, some (m, σ))
      queried)).map (fun r =>
        !r.2.contains (r.1.2.2.getD ([], [])).1 &&
          S.verify pkStar (r.1.2.2.getD ([], [])).1 (r.1.2.2.getD ([], [])).2)) true = 1 := by
  induction prog using OracleComp.induction with
  | pure a =>
      have hnm : m ∉ queried := by simpa [List.contains_iff_mem] using hfresh
      simp [runForgerBody, StateT.run_pure, ProbComp.eval_pure, hnm, hver]
  | query_bind q cont ih =>
      cases q with
      | inl k =>
          have hstep :
              ProbComp.eval (runForgerBody S sigBound verCap n didStar skStar
                (PFunctor.FreeM.bind (OracleComp.query (Sum.inl k)) cont)
                (reg, some (m, σ)) queried) =
              (ProbComp.eval (ProbComp.unifFin k)).bind fun x =>
                ProbComp.eval (runForgerBody S sigBound verCap n didStar skStar (cont x)
                  (reg, some (m, σ)) queried) := by
            simp only [runForgerBody, PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
              OracleComp.interpret_query, OracleComp.interpret_pure, OracleComp.sumHandler,
              StateT.run_bind, StateT.run_lift, StateT.run_pure,
              ProbComp.eval_bind, ProbComp.eval_pure, eval_interpret_sample_unifFin,
              PMF.bind_map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
          rw [hstep, PMF.map_bind, PMF.bind_apply]
          simp_rw [ih, mul_one]
          exact PMF.tsum_coe _
      | inr req =>
          have hstep :
              ProbComp.eval (runForgerBody S sigBound verCap n didStar skStar
                (PFunctor.FreeM.bind (OracleComp.query (Sum.inr req)) cont)
                (reg, some (m, σ)) queried) =
              ProbComp.eval (runForgerBody S sigBound verCap n didStar skStar (cont [])
                (reg, some (m, σ)) queried) := by
            simp only [runForgerBody, PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
              OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_bind,
              mapRForgerHandler_some_run, pure_bind]
          rw [hstep]
          exact ih []

private lemma runMapR_le_runForgerBody (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) (verCap : ℕ → ℕ) (n : ℕ)
    (didStar pkStar skStar : List Bool)
    (hkeys : (pkStar, skStar) ∈ (ProbComp.eval (S.keyGen n)).support)
    (hsigBound : ∀ msg sig, sig ∈ (ProbComp.eval (S.sign skStar msg)).support →
      sig.length ≤ sigBound n msg.length)
    {α : Type} (prog : WordOracleComp Bool α) {Q : ℕ}
    (hq : prog.IsQueryBounded Q)
    (st₁ st₂ : MapState) (queried : List (List Bool))
    (hrel : MapSimRel S verCap n didStar pkStar Q st₁ st₂ queried) :
    ((ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (mapRHandler S didStar skStar)) prog).run st₁)).map (fun r => r.2.2.isSome)) true ≤
    ((ProbComp.eval (runForgerBody S sigBound verCap n didStar skStar prog st₂ queried)).map
      (fun r =>
        !r.2.contains (r.1.2.2.getD ([], [])).1 &&
          S.verify pkStar (r.1.2.2.getD ([], [])).1 (r.1.2.2.getD ([], [])).2)) true := by
  induction prog using OracleComp.induction generalizing Q st₁ st₂ queried with
  | pure a =>
      simp only [OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_pure,
        runForgerBody, PMF.pure_map]
      cases hf1 : st₁.2 with
      | none => simp
      | some f =>
          rw [MapSimRel, hf1] at hrel
          obtain ⟨m, σ, hf2, hfresh, hver⟩ := hrel
          have hnm : m ∉ queried := by simpa [List.contains_iff_mem] using hfresh
          simp [hf2, hnm, hver]
  | query_bind q cont ih =>
      rcases st₁ with ⟨reg₁, forg₁⟩
      rcases st₂ with ⟨reg₂, forg₂⟩
      cases forg₁ with
      | some f =>
          rw [MapSimRel] at hrel
          obtain ⟨m, σ, rfl, hfresh, hver⟩ := hrel
          rw [eval_runForgerBody_of_some S sigBound verCap n didStar pkStar skStar _ _ hfresh hver]
          exact PMF.coe_le_one _ true
      | none =>
          rw [MapSimRel] at hrel
          rcases hrel with ⟨rfl, hlook, rec, hrec, hpk, htomb, hverQ, hqueried⟩
          have hql := OracleComp.IsCostBounded.liftBind_iff.mp hq
          cases q with
          | inl k =>
              have hqk : ∀ x, ProbOracleComp.IsQueryBounded (cont x) Q := fun x => by
                simpa [ProbOracleComp.IsQueryBounded] using hql.2 x
              have hlhs :
                  ProbComp.eval ((OracleComp.interpret
                    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
                      (mapRHandler S didStar skStar))
                    (PFunctor.FreeM.bind (OracleComp.query (Sum.inl k)) cont)).run (reg₁, none)) =
                  (ProbComp.eval (ProbComp.unifFin k)).bind fun x =>
                    ProbComp.eval ((OracleComp.interpret
                      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
                        (mapRHandler S didStar skStar)) (cont x)).run (reg₁, none)) := by
                simp [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
                  OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_bind,
                  StateT.run_lift, ProbComp.eval_bind]
              have hrhs :
                  ProbComp.eval (runForgerBody S sigBound verCap n didStar skStar
                    (PFunctor.FreeM.bind (OracleComp.query (Sum.inl k)) cont)
                    (reg₂, none) queried) =
                  (ProbComp.eval (ProbComp.unifFin k)).bind fun x =>
                    ProbComp.eval (runForgerBody S sigBound verCap n didStar skStar
                      (cont x) (reg₂, none) queried) := by
                simp only [runForgerBody, PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
                  OracleComp.interpret_query, OracleComp.interpret_pure, OracleComp.sumHandler,
                  StateT.run_bind, StateT.run_lift, StateT.run_pure,
                  ProbComp.eval_bind, ProbComp.eval_pure, eval_interpret_sample_unifFin,
                  PMF.bind_map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
              rw [hlhs, hrhs, PMF.map_bind, PMF.map_bind]
              refine Probability.PMF.bind_apply_mono_on_support _ true fun x _ => ?_
              exact ih x (hqk x) (reg₁, none) (reg₂, none) queried
                ⟨rfl, hlook, rec, hrec, hpk, htomb, hverQ, hqueried⟩
          | inr req =>
              rcases Q with _ | Q'
              · exact False.elim (by simpa using hql.1)
              have hqr : ∀ x, ProbOracleComp.IsQueryBounded (cont x) Q' := fun x => by
                simpa [ProbOracleComp.IsQueryBounded] using hql.2 x
              rcases req with ⟨ch, arg⟩
              cases ch with
              | true =>
                  set op := decodeRegistryOp arg
                  set app₁ := applyRegistryOp S.verify reg₁ op
                  set app₂ := applyRegistryOpCompact S.verify reg₂ op
                  have happ := applyRegistryOpCompact_eq_of_lookup_eq S.verify hlook op
                  have hacc_eq : app₂.1 = app₁.1 := happ.1
                  have hlook' : ∀ d, registryLookup app₁.2 d = registryLookup app₂.2 d :=
                    fun d => (happ.2 d).symm
                  set forg' : Option (List Bool × List Bool) :=
                    if (op.targetDid == didStar) && app₁.1 then
                      some (op.authPayload, op.authProof)
                    else none
                  have hlhs :
                      ProbComp.eval ((OracleComp.interpret
                        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
                          (mapRHandler S didStar skStar))
                        (PFunctor.FreeM.bind (OracleComp.query (Sum.inr (true, arg))) cont)).run
                        (reg₁, none)) =
                      ProbComp.eval ((OracleComp.interpret
                        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
                          (mapRHandler S didStar skStar)) (cont (encBool app₁.1))).run
                        (app₁.2, forg')) := by
                    simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
                      OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_bind,
                      mapRHandler_true_run, pure_bind, op, app₁, forg']
                  have hrhs :
                      ProbComp.eval (runForgerBody S sigBound verCap n didStar skStar
                        (PFunctor.FreeM.bind (OracleComp.query (Sum.inr (true, arg))) cont)
                        (reg₂, none) queried) =
                      ProbComp.eval (runForgerBody S sigBound verCap n didStar skStar
                        (cont (encBool app₁.1)) (app₂.2, forg') queried) := by
                    simp only [runForgerBody, PFunctor.FreeM.bind_eq_bind,
                      OracleComp.interpret_bind, OracleComp.interpret_query,
                      OracleComp.sumHandler, StateT.run_bind,
                      mapRForgerHandler_true_run, pure_bind, op, app₂, hacc_eq, forg']
                  rw [hlhs, hrhs]
                  by_cases hhit : ((op.targetDid == didStar) && app₁.1) = true
                  · have hhit_parts : op.targetDid = didStar ∧ app₁.1 = true := by
                      simpa [Bool.and_eq_true, beq_iff_eq] using hhit
                    obtain ⟨htarget, haccT⟩ := hhit_parts
                    obtain ⟨hltVer, hvalAuth⟩ :=
                      registry_accept_registered_implies_valid_auth S.verify reg₁ hrec
                        htarget haccT
                    rw [hpk] at hvalAuth
                    have hnotmem : op.authPayload ∉ queried := by
                      intro hmem
                      obtain ⟨c, v, h, heq, hvle⟩ := hqueried op.authPayload hmem
                      cases hop : op with
                      | create d cid commit pkOwner auth =>
                          rw [hop] at htarget
                          simp only [RegistryOp.targetDid_create] at htarget
                          subst htarget
                          have hrej := registry_reject_overwrite S.verify reg₁ hrec cid commit
                            pkOwner auth
                          dsimp only [app₁] at haccT
                          rw [hop, hrej] at haccT
                          simp at haccT
                      | update d cid ver commit auth =>
                          rw [hop] at heq hltVer
                          simp only [RegistryOp.authPayload_update,
                            RegistryOp.version_update] at heq hltVer
                          have hinj := authMessage_injective heq
                          omega
                      | delete d ver redirect auth =>
                          rw [hop] at heq
                          simp only [RegistryOp.authPayload_delete] at heq
                          exact authMessage_ne_deleteMessage _ _ _ _ _ _ _ heq.symm
                    have hfresh : queried.contains op.authPayload = false := by
                      simpa [List.contains_iff_mem] using hnotmem
                    have hforgEq : forg' = some (op.authPayload, op.authProof) := by
                      simp [forg', hhit]
                    rw [hforgEq]
                    exact ih (encBool app₁.1) (hqr _) (app₁.2, some (op.authPayload, op.authProof))
                      (app₂.2, some (op.authPayload, op.authProof)) queried
                      ⟨op.authPayload, op.authProof, rfl, hfresh, hvalAuth⟩
                  · have hforgEq : forg' = none := by simp [forg', Bool.eq_false_iff.mpr hhit]
                    rw [hforgEq]
                    have hrec' : registryLookup app₁.2 didStar = some rec := by
                      by_cases ht : op.targetDid = didStar
                      · have haccF : app₁.1 = false := by
                          by_contra hne
                          have hT : app₁.1 = true := Bool.eq_true_of_not_eq_false hne
                          exact hhit (by simp [ht, hT])
                        rw [applyRegistryOp_snd_of_false haccF, hrec]
                      · rw [registryLookup_applyRegistryOp_of_ne S.verify reg₁ op ht, hrec]
                    exact ih (encBool app₁.1) (hqr _) (app₁.2, none) (app₂.2, none) queried
                      ⟨rfl, hlook', rec, hrec', hpk, htomb, by omega, hqueried⟩
              | false =>
                  set cc := (Decoder.pair Decoder.bits Decoder.bits).decode arg
                  set newVer := rec.ver + 1
                  set msg := authMessage didStar cc.1 newVer cc.2
                  have hrec₂ : registryLookup reg₂ didStar = some rec :=
                    (hlook didStar).symm.trans hrec
                  have hcap : decide (rec.ver < 2 + verCap n) = true := decide_eq_true (by omega)
                  have hlhs :
                      ProbComp.eval ((OracleComp.interpret
                        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
                          (mapRHandler S didStar skStar))
                        (PFunctor.FreeM.bind (OracleComp.query (Sum.inr (false, arg))) cont)).run
                        (reg₁, none)) =
                      (ProbComp.eval (S.sign skStar msg)).bind fun sig =>
                        ProbComp.eval ((OracleComp.interpret
                          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
                            (mapRHandler S didStar skStar))
                          (cont (encPair encNat encBits (newVer, sig)))).run
                          ((applyRegistryOp S.verify reg₁
                            (.update didStar cc.1 newVer cc.2 sig)).2, none)) := by
                    simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
                      OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_bind,
                      mapRHandler_false_run S didStar skStar arg reg₁ hrec htomb,
                      cc, newVer, msg, bind_assoc, pure_bind, ProbComp.eval_bind]
                  have hrhs :
                      ProbComp.eval (runForgerBody S sigBound verCap n didStar skStar
                        (PFunctor.FreeM.bind (OracleComp.query (Sum.inr (false, arg))) cont)
                        (reg₂, none) queried) =
                      (ProbComp.eval (S.sign skStar msg)).bind fun sig =>
                        let sig' := List.take (sigBound n msg.length) sig
                        ProbComp.eval (runForgerBody S sigBound verCap n didStar skStar
                          (cont (encPair encNat encBits (newVer, sig')))
                          ((applyRegistryOpCompact S.verify reg₂
                            (.update didStar cc.1 newVer cc.2 sig')).2, none)
                          (msg :: queried)) := by
                    simp only [runForgerBody, PFunctor.FreeM.bind_eq_bind,
                      OracleComp.interpret_bind, OracleComp.interpret_map,
                      OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_bind,
                      mapRForgerHandler_false_run S sigBound verCap n didStar arg reg₂
                        hrec₂ htomb hcap,
                      cc, newVer, msg, ProbOracleComp.query, signingOracle_run,
                      StateT.run_map, ProbComp.eval_bind, ProbComp.eval_map,
                      PMF.bind_map, Function.comp_def]
                  rw [hlhs, hrhs, PMF.map_bind, PMF.map_bind]
                  refine Probability.PMF.bind_apply_mono_on_support _ true fun sig hsig => ?_
                  have htake : List.take (sigBound n msg.length) sig = sig :=
                    List.take_of_length_le (hsigBound msg sig hsig)
                  dsimp only
                  rw [htake]
                  have hverSig : S.verify pkStar msg sig = true :=
                    S.verify_sign n pkStar skStar hkeys msg sig hsig
                  have happ := applyRegistryOpCompact_eq_of_lookup_eq S.verify hlook
                    (.update didStar cc.1 newVer cc.2 sig)
                  set newRec : RegistryRecord :=
                    { cid := cc.1, ver := newVer, commit := cc.2, pkOwner := pkStar,
                      auth := sig, tombstoned := false, redirect := none }
                  have hrec' :
                      registryLookup (applyRegistryOp S.verify reg₁
                        (.update didStar cc.1 newVer cc.2 sig)).2 didStar = some newRec := by
                    simp only [applyRegistryOp_update, hrec, htomb, hpk, newVer, Bool.not_false,
                      show decide (rec.ver < rec.ver + 1) = true from
                        decide_eq_true (Nat.lt_succ_self _),
                      show S.verify pkStar (authMessage didStar cc.1 (rec.ver + 1) cc.2) sig = true
                        from hverSig,
                      Bool.and_self, ↓reduceIte, registryLookup_registrySet_self]
                    rfl
                  have hq' : ∀ m ∈ msg :: queried,
                      ∃ c v h, m = authMessage didStar c v h ∧ v ≤ newRec.ver := by
                    intro m hm
                    rcases List.mem_cons.mp hm with rfl | htl
                    · exact ⟨cc.1, newVer, cc.2, rfl, le_rfl⟩
                    · obtain ⟨c, v, h, heq, hvle⟩ := hqueried m htl
                      exact ⟨c, v, h, heq, Nat.le_succ_of_le hvle⟩
                  exact ih (encPair encNat encBits (newVer, sig)) (hqr _)
                    ((applyRegistryOp S.verify reg₁ (.update didStar cc.1 newVer cc.2 sig)).2, none)
                    ((applyRegistryOpCompact S.verify reg₂
                      (.update didStar cc.1 newVer cc.2 sig)).2, none)
                    (msg :: queried)
                    ⟨rfl, fun d => (happ.2 d).symm, newRec, hrec', rfl, rfl,
                      by dsimp only [newRec, newVer]; omega, hq'⟩

/-- **Theorem 2(R) (Mapping Integrity — Random-Key Model)** (`thm:map` Model R,
`main.tex:670-712`). For any adversary making at most `verCap n` oracle queries and any
signature-length bound `sigBound` for `S`, the mapping-integrity advantage of `A` in `G_map`
is bounded directly by the EUF-CMA forgery advantage of the explicit reduction `mapRToForger`:
`Adv^map_A(n) ≤ Adv^euf-cma_S(mapRToForger, n)`. -/
theorem theorem_mapping_integrity_random_key (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) (verCap : ℕ → ℕ)
    (didStar initCid initCommit : ℕ → List Bool)
    (A : MapRAdversary) (n : ℕ)
    (hsigBound : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support → sig.length ≤ sigBound n msg.length)
    (hq : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      ∀ initSig ∈ (ProbComp.eval (S.sign keys.2
        (authMessage (didStar n) (initCid n) 1 (initCommit n)))).support,
      (A n (encMapView (didStar n, keys.1, initCid n, initCommit n, initSig))).IsQueryBounded
        (verCap n)) :
    mapRAdvantage S didStar initCid initCommit A n ≤
      Game.succProbability
        (ProbComp.eval (S.eufCmaGame
          (mapRToForger S sigBound verCap didStar initCid initCommit A) n)) := by
  apply Game.succProbability_mono
  simp only [mapRGame, WordSignatureScheme.eufCmaGame, mapRToForger,
    OracleComp.interpret_bind, OracleComp.interpret_map, OracleComp.interpret_query,
    OracleComp.interpret_pure, OracleComp.sumHandler, ProbOracleComp.query, signingOracle_run,
    StateT.run_bind, StateT.run_map, StateT.run_pure,
    ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
    PMF.bind_map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun keys hkeys => ?_
  rcases keys with ⟨pkStar, skStar⟩
  refine Probability.PMF.bind_apply_mono_on_support _ true fun initSig hinitSig => ?_
  set m₁ := authMessage (didStar n) (initCid n) 1 (initCommit n)
  have htake : List.take (sigBound n m₁.length) initSig = initSig :=
    List.take_of_length_le (hsigBound (pkStar, skStar) hkeys m₁ initSig hinitSig)
  dsimp only
  rw [htake]
  have hver₁ : S.verify pkStar m₁ initSig = true :=
    S.verify_sign n pkStar skStar hkeys m₁ initSig hinitSig
  set initReg₁ := (applyRegistryOp S.verify []
    (.create (didStar n) (initCid n) (initCommit n) pkStar initSig)).2
  set initReg₂ := (applyRegistryOpCompact S.verify []
    (.create (didStar n) (initCid n) (initCommit n) pkStar initSig)).2
  have hlook₀ : ∀ d, registryLookup initReg₁ d = registryLookup initReg₂ d := by
    intro d
    exact ((applyRegistryOpCompact_eq_of_lookup_eq S.verify (fun _ => rfl)
      (.create (didStar n) (initCid n) (initCommit n) pkStar initSig)).2 d).symm
  set rec₀ : RegistryRecord :=
    { cid := initCid n, ver := 1, commit := initCommit n, pkOwner := pkStar, auth := initSig }
  have hrec₀ : registryLookup initReg₁ (didStar n) = some rec₀ := by
    simp [initReg₁, applyRegistryOp_create, registryLookup_nil, hver₁, m₁, rec₀]
  have hrel₀ : MapSimRel S verCap n (didStar n) pkStar (verCap n)
      (initReg₁, none) (initReg₂, none) [m₁] := by
    refine ⟨rfl, hlook₀, rec₀, hrec₀, rfl, rfl, by dsimp only [rec₀]; omega, fun m hm => ?_⟩
    rw [List.mem_singleton.mp hm]
    exact ⟨initCid n, 1, initCommit n, rfl, le_rfl⟩
  have hbound := runMapR_le_runForgerBody S sigBound verCap n (didStar n) pkStar skStar hkeys
    (hsigBound (pkStar, skStar) hkeys)
    (A n (encMapView (didStar n, pkStar, initCid n, initCommit n, initSig)))
    (hq (pkStar, skStar) hkeys initSig hinitSig)
    (initReg₁, none) (initReg₂, none) [m₁] hrel₀
  simpa only [runForgerBody, PMF.map, Function.comp_def] using hbound

/-- **Theorem 2(R) — Asymptotic Security** (`thm:map` Model R, `main.tex:670-712`).
Under `S.EUFCMA`, every uniform strict oracle-PPT adversary playing `G_map` in Model (R)
has negligible mapping-integrity advantage. -/
theorem theorem_mapping_integrity_random_key_negligible (S : WordSignatureScheme)
    (hEUF : S.EUFCMA)
    {didStar initCid initCommit : ℕ → List Bool}
    (hdidStar : ComputableInPolyTime didStar encUnary encBits)
    (hinitCid : ComputableInPolyTime initCid encUnary encBits)
    (hinitCommit : ComputableInPolyTime initCommit encUnary encBits)
    {A : MapRAdversary} (hA : IsOraclePPT (encFinEnum Unit) A) :
    Negligible (mapRAdvantage S didStar initCid initCommit A) := by
  obtain ⟨sigBound, hsigPoly, hsigBound⟩ := S.toSignatureScheme.exists_sign_length_bound
  obtain ⟨ca, da, hqA⟩ := hA.query_bounds
  obtain ⟨ck, dk, hlenK⟩ := S.keyGen_ppt.length_le
  obtain ⟨cd, dd, hlenD⟩ := hdidStar.polyBounded_length.exists_le
  obtain ⟨cc, dc, hlenC⟩ := hinitCid.polyBounded_length.exists_le
  obtain ⟨cm, dm, hlenM⟩ := hinitCommit.polyBounded_length.exists_le
  obtain ⟨cs, ds, hlenS⟩ := hsigPoly.polyBounded_length.exists_le
  let dB (n : ℕ) := cd * (n + 1) ^ dd
  let cB (n : ℕ) := cc * (n + 1) ^ dc
  let mB (n : ℕ) := cm * (n + 1) ^ dm
  let pkB (n : ℕ) := ck * (n + 1) ^ dk
  let m1B (n : ℕ) := 2 * dB n + 2 * cB n + mB n + 15
  let sB (n : ℕ) := cs * (2 * n + m1B n + 2) ^ ds
  let viewB (n : ℕ) := 2 * dB n + 2 * pkB n + 2 * cB n + 2 * mB n + sB n + 10
  let verCap (n : ℕ) := ca * (n + viewB n + 2) ^ da
  have hverCapPoly : ComputableInPolyTime verCap encUnary encUnary := by
    dsimp only [verCap, viewB, sB, m1B, pkB, mB, cB, dB]
    polytime
  have hForgerPPT : IsOraclePPT (encPair encBits encBits)
      (mapRToForger S sigBound verCap didStar initCid initCommit A) :=
    isOraclePPT_mapRToForger S hsigPoly hverCapPoly hdidStar hinitCid hinitCommit hA
  have hneg : Negligible (fun n => Game.succProbability
      (ProbComp.eval (S.eufCmaGame
        (mapRToForger S sigBound verCap didStar initCid initCommit A) n))) :=
    hEUF.negligible _ hForgerPPT
  refine negligible_of_le hneg fun n => ?_
  refine theorem_mapping_integrity_random_key S sigBound verCap didStar initCid initCommit A n
    (fun keys hkeys msg sig hsig => hsigBound n keys hkeys msg sig hsig) ?_
  intro keys hkeys initSig hinitSig
  have hq0 := (hqA n (encMapView (didStar n, keys.1, initCid n, initCommit n, initSig))).1
  have hdl : (didStar n).length ≤ dB n := by
    simpa [dB, encUnary_apply, List.length_replicate, encBits_apply] using hlenD n
  have hcl : (initCid n).length ≤ cB n := by
    simpa [cB, encUnary_apply, List.length_replicate, encBits_apply] using hlenC n
  have hml : (initCommit n).length ≤ mB n := by
    simpa [mB, encUnary_apply, List.length_replicate, encBits_apply] using hlenM n
  have hpkl : keys.1.length ≤ pkB n := by
    have hk := hlenK n keys hkeys
    simp only [encUnary_apply, List.length_replicate, length_encPair, encBits_apply] at hk
    dsimp only [pkB]
    omega
  have hm1l : (authMessage (didStar n) (initCid n) 1 (initCommit n)).length ≤ m1B n := by
    dsimp only [m1B]
    simp only [authMessage_eq_encPair, length_encPair, encBits_apply, encBool_apply,
      List.length_singleton]
    have h1 : (encNat 1).length ≤ 1 := by decide
    omega
  have hsl : initSig.length ≤ sB n := by
    have hs1 := hsigBound n keys hkeys _ initSig hinitSig
    have hs2 := hlenS (n, (authMessage (didStar n) (initCid n) 1 (initCommit n)).length)
    simp only [length_encPair, encUnary_apply, List.length_replicate] at hs2
    dsimp only [sB]
    exact hs1.trans (hs2.trans (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (by omega) ds)))
  have hvl : (encMapView (didStar n, keys.1, initCid n, initCommit n, initSig)).length ≤
      viewB n := by
    dsimp only [viewB]
    simp only [encMapView_apply, length_encPair, encBits_apply]
    omega
  exact hq0.mono (Nat.mul_le_mul_left ca (Nat.pow_le_pow_left (by omega) da))

end Papers.arxiv_2603_02690
