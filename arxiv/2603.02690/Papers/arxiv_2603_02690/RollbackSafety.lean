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

public import Papers.arxiv_2603_02690.MappingIntegrity
public import CslibFrontier.Crypto.Computational.CollisionResistant

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryComparison
import CslibFrontier.Computability.Probabilistic.Adaptive
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PolyTime

/-!
# Rollback and Tamper Safety Under Fresh Finalized Reads (Definition 3 and Reductions)

This module formalizes the Rollback-Safety security game `G_roll` (Definition 3,
`main.tex:616-628`) and certifies the explicit PPT reductions used in Theorem 3 (`thm:roll`,
`main.tex:722-770`) for VA-DAR:

* **Definition 3 (`RollbackAdversary`, `rollGame`, `rollAdvantage`)**:
  The challenger samples a public hash key `hk ← {0, 1}^n` and owner signing key pair
  `(pk*, sk*) ← S.keyGen n`, initializes `DID*` at version `1`, and performs `numUpdates n ≥ 1`
  honest monotonic-version updates committing to `H hk (encBackupArtifact (sa2Seq n k))` through
  version `V = numUpdates n + 1`. The adversary receives `(hk, DID*, pk*, initSig, replies)` with
  adaptive registry-write oracle access and outputs candidate backup artifact bytes `delivered`.
  The recovering client reads a registry record `viewed ← clientView n hk finalReg` (subject to
  freshness error `ε_fresh n`) and accepts iff `!rec.tombstoned` and
  `H hk delivered == rec.commit`. The adversary wins iff the client accepts any
  `delivered ≠ encBackupArtifact (sa2Seq n (numUpdates n - 1))`, capturing both stale CID replay
  (any distinct earlier artifact `SA2_j` by injectivity of `encBackupArtifact`) and artifact
  tampering.
* **Explicit PPT reductions (`rollToMapAdversary`, `rollToCollisionFinder`)**:
  Certified via `isOraclePPT_rollToMapAdversary` and `isPPT_rollToCollisionFinder`.
  The finite-security and asymptotic rollback-safety bounds (Theorem 3) are proved in
  `Papers.arxiv_2603_02690.RollbackSafetySecurity`.

## Main definitions

* `Papers.arxiv_2603_02690.RollbackAdversary`
* `Papers.arxiv_2603_02690.clientAccepts`, `rollWin`, `rollGame`, `rollAdvantage`
* `Papers.arxiv_2603_02690.rollToMapAdversary`, `rollToCollisionFinder`

## Main results

* `Papers.arxiv_2603_02690.isOraclePPT_rollToMapAdversary`
* `Papers.arxiv_2603_02690.isPPT_rollToCollisionFinder`
-/

public section

namespace Papers.arxiv_2603_02690

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Definition 3 (`G_roll`): Rollback / Tamper Safety Game -/

/-- An adversary in `G_roll` (Definition 3, `main.tex:616-628`): receives `(n, view)` with
adaptive registry-write oracle access (`Unit` channel) and outputs candidate artifact bytes
delivered to the recovering client. -/
abbrev RollbackAdversary := ℕ → List Bool → WordOracleComp Unit (List Bool)

/-- Canonical encoding of the public view handed to a rollback adversary:
`(hk, DID*, pk*, initSig, honestUpdateReplies)`. -/
@[expose] def encRollView :
    (List Bool × List Bool × List Bool × List Bool × List (List Bool)) ↪ List Bool :=
  encPair encBits (encPair encBits (encPair encBits (encPair encBits (encList encBits))))

/-- Decoder for `encMapView` (`(didStar, pkStar, initCid, initCommit, initSig)`). -/
def decMapView : Decoder encMapView :=
  Decoder.pair Decoder.bits (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits
    (Decoder.pair Decoder.bits Decoder.bits)))

/-- Client recovery acceptance predicate against an observed registry record `viewed`:
accepts `deliveredBytes` iff `viewed = some rec`, `!rec.tombstoned`, and
`H hk deliveredBytes = rec.commit` (`main.tex:530, 624-627, 725`). -/
@[expose] def clientAccepts (H : List Bool → List Bool → List Bool) (hk : List Bool)
    (viewed : Option RegistryRecord) (deliveredBytes : List Bool) : Bool :=
  match viewed with
  | none => false
  | some rec => !rec.tombstoned && (H hk deliveredBytes == rec.commit)

@[simp] theorem clientAccepts_none (H : List Bool → List Bool → List Bool)
    (hk deliveredBytes : List Bool) :
    clientAccepts H hk none deliveredBytes = false := rfl

@[simp] theorem clientAccepts_some (H : List Bool → List Bool → List Bool)
    (hk : List Bool) (rec : RegistryRecord) (deliveredBytes : List Bool) :
    clientAccepts H hk (some rec) deliveredBytes =
      (!rec.tombstoned && (H hk deliveredBytes == rec.commit)) := rfl

/-- Winning condition for `G_roll`: the client accepts `deliveredBytes` while
`deliveredBytes ≠ targetBytes` (covering both stale CID replay of any distinct earlier `SA2_j`
and artifact tampering). -/
@[expose] def rollWin (H : List Bool → List Bool → List Bool) (hk targetBytes : List Bool)
    (viewed : Option RegistryRecord) (deliveredBytes : List Bool) : Bool :=
  clientAccepts H hk viewed deliveredBytes && (deliveredBytes != targetBytes)

/-- Expansion of `rollWin` into `clientAccepts` and inequality with `targetBytes`. -/
theorem rollWin_eq (H : List Bool → List Bool → List Bool) (hk targetBytes : List Bool)
    (viewed : Option RegistryRecord) (deliveredBytes : List Bool) :
    rollWin H hk targetBytes viewed deliveredBytes =
      (clientAccepts H hk viewed deliveredBytes && (deliveredBytes != targetBytes)) := rfl

/-- Execute a list of honest monotonic-version updates on `didStar` using `mapRHandler` channel
`false`, returning the list of `(newVer, sig)` replies and final registry state. -/
@[expose] noncomputable def runHonestUpdates (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (didStar skStar hk : List Bool)
    (cidSeq : ℕ → List Bool) (sa2Seq : ℕ → BackupArtifact) :
    List ℕ → RegistryState → ProbComp (List (List Bool) × RegistryState)
  | [], reg => pure ([], reg)
  | k :: ks, reg => do
      let commit := H hk (encBackupArtifact (sa2Seq k))
      let (reply, reg', _) ←
        mapRHandler S didStar skStar (false, encPair encBits encBits (cidSeq k, commit)) (reg, none)
      let (rest, regFinal) ← runHonestUpdates S H didStar skStar hk cidSeq sa2Seq ks reg'
      return (reply :: rest, regFinal)

@[simp] theorem runHonestUpdates_nil (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (didStar skStar hk : List Bool)
    (cidSeq : ℕ → List Bool) (sa2Seq : ℕ → BackupArtifact) (reg : RegistryState) :
    runHonestUpdates S H didStar skStar hk cidSeq sa2Seq [] reg = pure ([], reg) := rfl

theorem runHonestUpdates_cons (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (didStar skStar hk : List Bool)
    (cidSeq : ℕ → List Bool) (sa2Seq : ℕ → BackupArtifact)
    (k : ℕ) (ks : List ℕ) (reg : RegistryState) :
    runHonestUpdates S H didStar skStar hk cidSeq sa2Seq (k :: ks) reg = do
      let commit := H hk (encBackupArtifact (sa2Seq k))
      let (reply, reg', _) ←
        mapRHandler S didStar skStar (false, encPair encBits encBits (cidSeq k, commit)) (reg, none)
      let (rest, regFinal) ← runHonestUpdates S H didStar skStar hk cidSeq sa2Seq ks reg'
      return (reply :: rest, regFinal) := rfl

/-- Registry write oracle handler for `G_roll`: executes `applyRegistryOp S.verify` and records
whether any adversarial write targeting `didStar` was accepted. -/
@[expose] noncomputable def rollWriteHandler (S : WordSignatureScheme) (didStar : List Bool)
    (req : Unit × List Bool) : StateT MapState ProbComp (List Bool) :=
  mapRHandler S didStar [] (true, req.2)

/-- **Definition 3 (`def:roll`)**: The Rollback-Safety experiment `G_roll` (`main.tex:616-628`).
The challenger runs initial registration (version `1`) followed by `numUpdates n` honest updates
(versions `2..numUpdates n + 1`), runs `A` with adaptive registry-write oracle access, samples the
client's registry view from `clientView n hk finalReg`, and checks `rollWin`. -/
@[expose] noncomputable def rollGame (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool)
    (didStar initCid initCommit : ℕ → List Bool)
    (numUpdates : ℕ → ℕ) (cidSeq : ℕ → ℕ → List Bool) (sa2Seq : ℕ → ℕ → BackupArtifact)
    (clientView : ℕ → List Bool → RegistryState → ProbComp (Option RegistryRecord))
    (A : RollbackAdversary) (n : ℕ) : ProbComp Bool := do
  let hk ← BitString.sampleList n
  let (pkStar, skStar) ← S.keyGen n
  let m₁ := authMessage (didStar n) (initCid n) 1 (initCommit n)
  let initSig ← S.sign skStar m₁
  let initReg :=
    (applyRegistryOp S.verify []
      (.create (didStar n) (initCid n) (initCommit n) pkStar initSig)).2
  let (replies, regAfter) ←
    runHonestUpdates S H (didStar n) skStar hk (cidSeq n) (sa2Seq n)
      (List.range (numUpdates n)) initReg
  let view := encRollView (hk, didStar n, pkStar, initSig, replies)
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (rollWriteHandler S (didStar n)))
    (A n view)).run (regAfter, none)
  let viewed ← clientView n hk out.2.1
  return rollWin H hk (encBackupArtifact (sa2Seq n (numUpdates n - 1))) viewed out.1

/-- Expansion of `rollGame` into setup, honest updates, adversary writes, and client check. -/
theorem rollGame_eq (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool)
    (didStar initCid initCommit : ℕ → List Bool)
    (numUpdates : ℕ → ℕ) (cidSeq : ℕ → ℕ → List Bool) (sa2Seq : ℕ → ℕ → BackupArtifact)
    (clientView : ℕ → List Bool → RegistryState → ProbComp (Option RegistryRecord))
    (A : RollbackAdversary) (n : ℕ) :
    rollGame S H didStar initCid initCommit numUpdates cidSeq sa2Seq clientView A n = do
      let hk ← BitString.sampleList n
      let (pkStar, skStar) ← S.keyGen n
      let m₁ := authMessage (didStar n) (initCid n) 1 (initCommit n)
      let initSig ← S.sign skStar m₁
      let initReg :=
        (applyRegistryOp S.verify []
          (.create (didStar n) (initCid n) (initCommit n) pkStar initSig)).2
      let (replies, regAfter) ←
        runHonestUpdates S H (didStar n) skStar hk (cidSeq n) (sa2Seq n)
          (List.range (numUpdates n)) initReg
      let view := encRollView (hk, didStar n, pkStar, initSig, replies)
      let out ← (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (rollWriteHandler S (didStar n)))
        (A n view)).run (regAfter, none)
      let viewed ← clientView n hk out.2.1
      return rollWin H hk (encBackupArtifact (sa2Seq n (numUpdates n - 1))) viewed out.1 := rfl

/-- Rollback-safety advantage `Adv^roll_A(n)`. -/
@[expose] noncomputable def rollAdvantage (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool)
    (didStar initCid initCommit : ℕ → List Bool)
    (numUpdates : ℕ → ℕ) (cidSeq : ℕ → ℕ → List Bool) (sa2Seq : ℕ → ℕ → BackupArtifact)
    (clientView : ℕ → List Bool → RegistryState → ProbComp (Option RegistryRecord))
    (A : RollbackAdversary) (n : ℕ) : ℝ≥0 :=
  Game.succProbability (ProbComp.eval
    (rollGame S H didStar initCid initCommit numUpdates cidSeq sa2Seq clientView A n))

/-- `rollAdvantage` equals the success probability of `rollGame`. -/
theorem rollAdvantage_eq (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool)
    (didStar initCid initCommit : ℕ → List Bool)
    (numUpdates : ℕ → ℕ) (cidSeq : ℕ → ℕ → List Bool) (sa2Seq : ℕ → ℕ → BackupArtifact)
    (clientView : ℕ → List Bool → RegistryState → ProbComp (Option RegistryRecord))
    (A : RollbackAdversary) (n : ℕ) :
    rollAdvantage S H didStar initCid initCommit numUpdates cidSeq sa2Seq clientView A n =
      Game.succProbability (ProbComp.eval
        (rollGame S H didStar initCid initCommit numUpdates cidSeq sa2Seq clientView A n)) := rfl

/-! ### Explicit PPT Reductions (`rollToMapAdversary` and `rollToCollisionFinder`) -/

/-- Explicit `MapRAdversary` reduction `B` for Theorem 3 (`main.tex:729-764`):
samples `hk ← {0, 1}^n`, invokes `G_map`'s Honest Update oracle for each of the `numUpdates n`
versions, and runs `A` forwarding all of `A`'s registry writes to `G_map`'s Write oracle. -/
@[expose] noncomputable def rollToMapAdversary (H : List Bool → List Bool → List Bool)
    (numUpdates replyBound : ℕ → ℕ)
    (cidSeq : ℕ → ℕ → List Bool) (sa2Seq : ℕ → ℕ → BackupArtifact)
    (A : RollbackAdversary) : MapRAdversary :=
  fun n view => do
    let decoded := decMapView.decode view
    let didStar := decoded.1
    let pkStar := decoded.2.1
    let initSig := decoded.2.2.2.2
    let hk ← ProbOracleComp.sample (BitString.sampleList n)
    let queries := (List.range (numUpdates n)).map fun k =>
      encPair encBits encBits (cidSeq n k, H hk (encBackupArtifact (sa2Seq n k)))
    let replies ← queries.mapM fun q =>
      List.take (replyBound n) <$>
        ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (false, q)
    let rview := encRollView (hk, didStar, pkStar, initSig, replies)
    let _ ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (fun (req : Unit × List Bool) (_ : Unit) =>
          (fun ans => (ans, ())) <$> (List.take 1 <$>
            ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool)
              (true, req.2))))
      (A n rview)).run ()
    return ()

/-- Expansion of `rollToMapAdversary` into key sampling, update queries, and forwarded writes. -/
theorem rollToMapAdversary_eq (H : List Bool → List Bool → List Bool)
    (numUpdates replyBound : ℕ → ℕ)
    (cidSeq : ℕ → ℕ → List Bool) (sa2Seq : ℕ → ℕ → BackupArtifact)
    (A : RollbackAdversary) (n : ℕ) (view : List Bool) :
    rollToMapAdversary H numUpdates replyBound cidSeq sa2Seq A n view = do
      let decoded := decMapView.decode view
      let didStar := decoded.1
      let pkStar := decoded.2.1
      let initSig := decoded.2.2.2.2
      let hk ← ProbOracleComp.sample (BitString.sampleList n)
      let queries := (List.range (numUpdates n)).map fun k =>
        encPair encBits encBits (cidSeq n k, H hk (encBackupArtifact (sa2Seq n k)))
      let replies ← queries.mapM fun q =>
        List.take (replyBound n) <$>
          ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (false, q)
      let rview := encRollView (hk, didStar, pkStar, initSig, replies)
      let _ ← (OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (fun (req : Unit × List Bool) (_ : Unit) =>
            (fun ans => (ans, ())) <$> (List.take 1 <$>
              ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool)
                (true, req.2))))
        (A n rview)).run ()
      return () := rfl

/-- One bounded compact honest-update step for `rollToCollisionFinder`. -/
@[expose] noncomputable def rollHonestCompactStep (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (didStar skStar hk : List Bool)
    (limit : ℕ) (cidSeq : ℕ → List Bool) (sa2Seq : ℕ → BackupArtifact)
    (st : ℕ × List (List Bool) × RegistryState) :
    ProbComp (ℕ × List (List Bool) × RegistryState) :=
  let (k, replies, reg) := st
  if decide (k < limit) then
    match registryLookup reg didStar with
    | some old =>
        if !old.tombstoned && decide (old.ver < 2 + limit) then do
          let newVer := old.ver + 1
          let commit := H hk (encBackupArtifact (sa2Seq k))
          let msg := authMessage didStar (cidSeq k) newVer commit
          let sig ← S.sign skStar msg
          let reg' := (applyRegistryOpCompact S.verify reg
            (.update didStar (cidSeq k) newVer commit sig)).2
          return (k + 1, replies ++ [encPair encNat encBits (newVer, sig)], reg')
        else pure (k, replies, reg)
    | none => pure (k, replies, reg)
  else pure (k, replies, reg)

/-- Expansion of `rollHonestCompactStep` on an explicit state tuple `(k, replies, reg)`. -/
theorem rollHonestCompactStep_eq (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (didStar skStar hk : List Bool)
    (limit : ℕ) (cidSeq : ℕ → List Bool) (sa2Seq : ℕ → BackupArtifact)
    (k : ℕ) (replies : List (List Bool)) (reg : RegistryState) :
    rollHonestCompactStep S H didStar skStar hk limit cidSeq sa2Seq (k, replies, reg) =
      if decide (k < limit) then
        match registryLookup reg didStar with
        | some old =>
            if !old.tombstoned && decide (old.ver < 2 + limit) then do
              let newVer := old.ver + 1
              let commit := H hk (encBackupArtifact (sa2Seq k))
              let msg := authMessage didStar (cidSeq k) newVer commit
              let sig ← S.sign skStar msg
              let reg' := (applyRegistryOpCompact S.verify reg
                (.update didStar (cidSeq k) newVer commit sig)).2
              return (k + 1, replies ++ [encPair encNat encBits (newVer, sig)], reg')
            else pure (k, replies, reg)
        | none => pure (k, replies, reg)
      else pure (k, replies, reg) := rfl

/-- Compact closed write handler for `rollToCollisionFinder` (returns `(encBool acc, reg')`). -/
@[expose] noncomputable def rollWriteCompactHandler (S : WordSignatureScheme)
    (req : Unit × List Bool) (reg : RegistryState) : ProbComp (List Bool × RegistryState) :=
  let (acc, reg') := applyRegistryOpCompact S.verify reg (decodeRegistryOp req.2)
  pure (encBool acc, reg')

/-- Explicit `CollisionFinder` reduction `C` for Theorem 3 (`main.tex:734, 765-770`):
given `(n, hk)`, runs `S.keyGen n` and the `numUpdates n` honest updates locally, simulates `A`
against the compact registry write handler to obtain `deliveredBytes`, and outputs
`(encBackupArtifact (sa2Seq n (numUpdates n - 1)), deliveredBytes)`. -/
@[expose] noncomputable def rollToCollisionFinder (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool)
    (didStar initCid initCommit : ℕ → List Bool)
    (numUpdates : ℕ → ℕ) (cidSeq : ℕ → ℕ → List Bool) (sa2Seq : ℕ → ℕ → BackupArtifact)
    (A : RollbackAdversary) : CollisionFinder :=
  fun n hk => do
    let (pkStar, skStar) ← S.keyGen n
    let m₁ := authMessage (didStar n) (initCid n) 1 (initCommit n)
    let initSig ← S.sign skStar m₁
    let initReg :=
      (applyRegistryOpCompact S.verify []
        (.create (didStar n) (initCid n) (initCommit n) pkStar initSig)).2
    let (_, replies, regAfter) ← OracleComp.iterate (numUpdates n)
      (rollHonestCompactStep S H (didStar n) skStar hk (numUpdates n) (cidSeq n) (sa2Seq n))
      (0, [], initReg)
    let view := encRollView (hk, didStar n, pkStar, initSig, replies)
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (rollWriteCompactHandler S))
      (A n view)).run regAfter
    return (encBackupArtifact (sa2Seq n (numUpdates n - 1)), out.1)

/-- Expansion of `rollToCollisionFinder` into key generation, compact updates, and `A`. -/
theorem rollToCollisionFinder_eq (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool)
    (didStar initCid initCommit : ℕ → List Bool)
    (numUpdates : ℕ → ℕ) (cidSeq : ℕ → ℕ → List Bool) (sa2Seq : ℕ → ℕ → BackupArtifact)
    (A : RollbackAdversary) (n : ℕ) (hk : List Bool) :
    rollToCollisionFinder S H didStar initCid initCommit numUpdates cidSeq sa2Seq A n hk = do
      let (pkStar, skStar) ← S.keyGen n
      let m₁ := authMessage (didStar n) (initCid n) 1 (initCommit n)
      let initSig ← S.sign skStar m₁
      let initReg :=
        (applyRegistryOpCompact S.verify []
          (.create (didStar n) (initCid n) (initCommit n) pkStar initSig)).2
      let (_, replies, regAfter) ← OracleComp.iterate (numUpdates n)
        (rollHonestCompactStep S H (didStar n) skStar hk (numUpdates n) (cidSeq n) (sa2Seq n))
        (0, [], initReg)
      let view := encRollView (hk, didStar n, pkStar, initSig, replies)
      let out ← (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (rollWriteCompactHandler S))
        (A n view)).run regAfter
      return (encBackupArtifact (sa2Seq n (numUpdates n - 1)), out.1) := rfl

/-! ### Strict Uniform PPT Certificates (`rollToMapAdversary` and `rollToCollisionFinder`) -/

/-- `rollToMapAdversary` preserves strict uniform oracle-PPT admissibility (`IsOraclePPT`). -/
theorem isOraclePPT_rollToMapAdversary {H : List Bool → List Bool → List Bool}
    {numUpdates replyBound : ℕ → ℕ}
    {cidSeq : ℕ → ℕ → List Bool} {sa2Seq : ℕ → ℕ → BackupArtifact}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encPair encBits encBits) encBits)
    (hnum : ComputableInPolyTime numUpdates encUnary encUnary)
    (hrep : ComputableInPolyTime replyBound encUnary encUnary)
    (hcid : ComputableInPolyTime (fun p : ℕ × ℕ => cidSeq p.1 p.2)
      (encPair encUnary encUnary) encBits)
    (hsa2 : ComputableInPolyTime (fun p : ℕ × ℕ => sa2Seq p.1 p.2)
      (encPair encUnary encUnary) encBackupArtifact)
    {A : RollbackAdversary} (hA : IsOraclePPT encBits A) :
    IsOraclePPT (encFinEnum Unit)
      (rollToMapAdversary H numUpdates replyBound cidSeq sa2Seq A) := by
  let E0 := encPair encUnary encBits
  let E1 := encPair E0 encBits
  let E2 := encPair E1 (encList encBits)
  have hsamp : IsOraclePPTOn (Operation := Bool) E0 encBits
      (fun p : ℕ × List Bool => ProbOracleComp.sample (BitString.sampleList p.1)) :=
    (ComputableInPolyTime.sampleList (ComputableInPolyTime.fst encUnary encBits)).isOraclePPTOn
      (Operation := Bool)
  have h1n : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.1) E1 encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have h1v : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.2) E1 encBits :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have h1hk : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.2) E1 encBits :=
    ComputableInPolyTime.snd _ _
  have hrange : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => List.range (numUpdates p.1.1))
      E1 (encList encUnary) :=
    ComputableInPolyTime.range.comp (hnum.comp h1n)
  have hqueries : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool =>
        (List.range (numUpdates p.1.1)).map fun k =>
          encPair encBits encBits (cidSeq p.1.1 k, H p.2 (encBackupArtifact (sa2Seq p.1.1 k))))
      E1 (encList encBits) := by
    refine ComputableInPolyTime.mapWith
      (encP := encPair encUnary encBits) (par := fun p => (p.1.1, p.2))
      (f := fun q : (ℕ × List Bool) × ℕ =>
        encPair encBits encBits (cidSeq q.1.1 q.2, H q.1.2 (encBackupArtifact (sa2Seq q.1.1 q.2))))
      ?_ (h1n.prod h1hk) hrange
    have hqn : ComputableInPolyTime (fun q : (ℕ × List Bool) × ℕ => q.1.1)
        (encPair (encPair encUnary encBits) encUnary) encUnary :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hqhk : ComputableInPolyTime (fun q : (ℕ × List Bool) × ℕ => q.1.2)
        (encPair (encPair encUnary encBits) encUnary) encBits :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hqk : ComputableInPolyTime (fun q : (ℕ × List Bool) × ℕ => q.2)
        (encPair (encPair encUnary encBits) encUnary) encUnary :=
      ComputableInPolyTime.snd _ _
    have hqcid := hcid.comp (hqn.prod hqk)
    have hqsa : ComputableInPolyTime (fun q : (ℕ × List Bool) × ℕ =>
        encBackupArtifact (sa2Seq q.1.1 q.2))
        (encPair (encPair encUnary encBits) encUnary) encBits :=
      (hsa2.comp (hqn.prod hqk)).of_enc_eq fun _ => rfl
    have hqcom := hH.comp (hqhk.prod hqsa)
    exact (hqcid.prod hqcom).of_enc_eq fun _ => rfl
  have hmapM : IsOraclePPTOn E1 (encList encBits)
      (fun p : (ℕ × List Bool) × List Bool =>
        ((List.range (numUpdates p.1.1)).map fun k =>
          encPair encBits encBits
            (cidSeq p.1.1 k, H p.2 (encBackupArtifact (sa2Seq p.1.1 k)))).mapM fun q =>
          List.take (replyBound p.1.1) <$>
            ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (false, q)) :=
    IsOraclePPTOn.mapM_query_take false hqueries (hrep.comp h1n)
  have h2p : ComputableInPolyTime (fun p : ((ℕ × List Bool) × List Bool) × List (List Bool) => p.1)
      E2 E1 := ComputableInPolyTime.fst _ _
  have h2n := h1n.comp h2p
  have h2v := h1v.comp h2p
  have h2hk := h1hk.comp h2p
  have h2rep : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool) × List (List Bool) => p.2)
      E2 (encList encBits) := ComputableInPolyTime.snd _ _
  have hdec := decMapView.computableInPolyTime.comp h2v
  have hdid := (ComputableInPolyTime.fst _ _).comp hdec
  have hpk := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hdec)
  have hsig := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hdec)))
  have hrview : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool) × List (List Bool) =>
        let decoded := decMapView.decode p.1.1.2
        encRollView (p.1.2, decoded.1, decoded.2.1, decoded.2.2.2.2, p.2))
      E2 encBits :=
    (h2hk.prod (hdid.prod (hpk.prod (hsig.prod h2rep)))).of_enc_eq fun _ => rfl
  have hprep := h2n.prod hrview
  let ECall := encHandlerCall E2 (encFinEnum Unit) (encFinEnum Unit)
  have hhand : IsOraclePPTOn (Operation := Bool) ECall (encPair encBits (encFinEnum Unit))
      (fun p : (((ℕ × List Bool) × List Bool) × List (List Bool)) × (Unit × List Bool) × Unit =>
        (fun ans => (ans, ())) <$> (List.take 1 <$>
          ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool)
            (true, p.2.1.2))) := by
    have harg : ComputableInPolyTime
        (fun p : (((ℕ × List Bool) × List Bool) × List (List Bool)) × (Unit × List Bool) × Unit =>
          p.2.1.2) ECall encBits :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.snd _ _))
    have hq := IsOraclePPTOn.query_take (Operation := Bool) true harg (.const 1)
    exact (hq.map (ComputableInPolyTime.id'.prod (.const (encOut := encFinEnum Unit) ()))).congr
      fun _ _ _ _ => by simp [ProbOracleComp.runWith_map]
  have hrunA : IsOraclePPTOn (Operation := Bool) E2 (encPair encBits (encFinEnum Unit))
      (fun p : ((ℕ × List Bool) × List Bool) × List (List Bool) =>
        let decoded := decMapView.decode p.1.1.2
        let rview := encRollView (p.1.2, decoded.1, decoded.2.1, decoded.2.2.2.2, p.2)
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (fun (req : Unit × List Bool) (_ : Unit) =>
              (fun ans => (ans, ())) <$> (List.take 1 <$>
                ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool)
                  (true, req.2))))
          (A p.1.1.1 rview)).run ()) := by
    apply hA.run_interpret_preprocess_open
      (operationEncoding := encFinEnum Unit) (stateEncoding := encFinEnum Unit)
      (handler := fun _ (req : Unit × List Bool) (_ : Unit) =>
        (fun ans => (ans, ())) <$> (List.take 1 <$>
          ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (true, req.2)))
      (prepare := fun p => (p.1.1.1,
        let decoded := decMapView.decode p.1.1.2
        encRollView (p.1.2, decoded.1, decoded.2.1, decoded.2.2.2.2, p.2)))
      (initial := fun _ => ()) (resources := fun _ _ => 1)
      hprep hhand (.const ()) (fun _ _ => True) (fun _ => trivial) (.const 1)
    intro _ req _ _ res hres
    simp only [OracleComp.mem_supportWith_map_iff] at hres
    obtain ⟨ans, hans, rfl⟩ := hres
    obtain ⟨raw, _, rfl⟩ := hans
    exact ⟨trivial, List.length_take_le 1 raw, by simp⟩
  have hrunUnit : IsOraclePPTOn (Operation := Bool) E2 (encFinEnum Unit)
      (fun p : ((ℕ × List Bool) × List Bool) × List (List Bool) => do
        let decoded := decMapView.decode p.1.1.2
        let rview := encRollView (p.1.2, decoded.1, decoded.2.1, decoded.2.2.2.2, p.2)
        let _ ← (OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (fun (req : Unit × List Bool) (_ : Unit) =>
              (fun ans => (ans, ())) <$> (List.take 1 <$>
                ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool)
                  (true, req.2))))
          (A p.1.1.1 rview)).run ()
        return ()) :=
    (hrunA.map (.const (encOut := encFinEnum Unit) ())).congr fun _ _ _ _ => by
      simp [ProbOracleComp.runWith_map, PMF.map]
  have hstep1 := hmapM.keep_input.bind hrunUnit
  have hfull := hsamp.keep_input.bind hstep1
  refine (hfull.congr fun p _ _ _ => ?_).isOraclePPT
  dsimp only [rollToMapAdversary]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, PMF.bind_map,
    Function.comp_def]
  rfl

/-- `rollToCollisionFinder` is a strict uniform PPT collision finder (`IsPPT`). -/
theorem isPPT_rollToCollisionFinder (S : WordSignatureScheme)
    {H : List Bool → List Bool → List Bool}
    {didStar initCid initCommit : ℕ → List Bool}
    {numUpdates : ℕ → ℕ} {cidSeq : ℕ → ℕ → List Bool} {sa2Seq : ℕ → ℕ → BackupArtifact}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encPair encBits encBits) encBits)
    (hdid : ComputableInPolyTime didStar encUnary encBits)
    (hinitCid : ComputableInPolyTime initCid encUnary encBits)
    (hinitCommit : ComputableInPolyTime initCommit encUnary encBits)
    (hnum : ComputableInPolyTime numUpdates encUnary encUnary)
    (hcid : ComputableInPolyTime (fun p : ℕ × ℕ => cidSeq p.1 p.2)
      (encPair encUnary encUnary) encBits)
    (hsa2 : ComputableInPolyTime (fun p : ℕ × ℕ => sa2Seq p.1 p.2)
      (encPair encUnary encUnary) encBackupArtifact)
    {A : RollbackAdversary} (hA : IsOraclePPT encBits A) :
    IsPPT (encPair encBits encBits)
      (rollToCollisionFinder S H didStar initCid initCommit numUpdates cidSeq sa2Seq A) := by
  let E0 := encPair encUnary encBits
  let E1 := encPair E0 (encPair encBits encBits)
  let Caller := ((ℕ × List Bool) × (List Bool × List Bool)) × List Bool
  let encCaller : Caller ↪ List Bool := encPair E1 encBits
  let HState := ℕ × List (List Bool) × RegistryState
  let encHState : HState ↪ List Bool :=
    encPair encUnary (encPair (encList encBits) encRegistryState)
  have hkg : IsPPTOn E0 (encPair encBits encBits) (fun p : ℕ × List Bool => S.keyGen p.1) :=
    S.keyGen_ppt.preprocess (ComputableInPolyTime.fst _ _)
  have h1n : ComputableInPolyTime (fun p : (ℕ × List Bool) × (List Bool × List Bool) => p.1.1)
      E1 encUnary := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have h1sk : ComputableInPolyTime (fun p : (ℕ × List Bool) × (List Bool × List Bool) => p.2.2)
      E1 encBits := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have h1m1 := computableInPolyTime_authMessage (hdid.comp h1n) (hinitCid.comp h1n) (.const 1)
    (hinitCommit.comp h1n)
  have hsig1 : IsPPTOn E1 encBits
      (fun p : (ℕ × List Bool) × (List Bool × List Bool) =>
        S.sign p.2.2 (authMessage (didStar p.1.1) (initCid p.1.1) 1 (initCommit p.1.1))) :=
    S.sign_ppt.preprocess (h1sk.prod h1m1)
  have hcn : ComputableInPolyTime (fun c : Caller => c.1.1.1) encCaller encUnary :=
    h1n.comp (ComputableInPolyTime.fst _ _)
  have hchk : ComputableInPolyTime (fun c : Caller => c.1.1.2) encCaller encBits :=
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).comp
      (ComputableInPolyTime.fst _ _)
  have hcpk : ComputableInPolyTime (fun c : Caller => c.1.2.1) encCaller encBits :=
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).comp
      (ComputableInPolyTime.fst _ _)
  have hcsk : ComputableInPolyTime (fun c : Caller => c.1.2.2) encCaller encBits :=
    h1sk.comp (ComputableInPolyTime.fst _ _)
  have hcsig : ComputableInPolyTime (fun c : Caller => c.2) encCaller encBits :=
    ComputableInPolyTime.snd _ _
  have hcinitReg : ComputableInPolyTime
      (fun c : Caller =>
        (applyRegistryOpCompact S.verify []
          (.create (didStar c.1.1.1) (initCid c.1.1.1) (initCommit c.1.1.1)
            c.1.2.1 c.2)).2)
      encCaller encRegistryState := by
    have hcm1 := computableInPolyTime_authMessage (hdid.comp hcn) (hinitCid.comp hcn) (.const 1)
      (hinitCommit.comp hcn)
    have hv := S.verify_polyTime.comp (hcpk.prod (hcm1.prod hcsig))
    have hrec := computableInPolyTime_mkRegistryRecord (hinitCid.comp hcn) (.const 1)
      (hinitCommit.comp hcn) hcpk hcsig (.const false) (.const none)
    exact (ComputableInPolyTime.ite' hv (ComputableInPolyTime.cons'
      ((hdid.comp hcn).prod hrec) (.const [])) (.const [])).of_enc_eq fun c => by
        by_cases hvc : S.verify c.1.2.1 (authMessage (didStar c.1.1.1) (initCid c.1.1.1) 1
            (initCommit c.1.1.1)) c.2 = true <;>
          simp [applyRegistryOpCompact_create, registryLookup_nil, registryReplace_eq, hvc]
  have hinitSt : ComputableInPolyTime
      (fun c : Caller =>
        ((0, [], (applyRegistryOpCompact S.verify []
          (.create (didStar c.1.1.1) (initCid c.1.1.1) (initCommit c.1.1.1)
            c.1.2.1 c.2)).2) : HState))
      encCaller encHState :=
    (ComputableInPolyTime.const 0).prod ((ComputableInPolyTime.const []).prod hcinitReg)
  let EStep := encPair encCaller encHState
  have hstepPPT : IsPPTOn EStep encHState
      (fun p : Caller × HState =>
        rollHonestCompactStep S H (didStar p.1.1.1.1) p.1.1.2.2 p.1.1.1.2
          (numUpdates p.1.1.1.1) (cidSeq p.1.1.1.1) (sa2Seq p.1.1.1.1) p.2) := by
    have hsp1 := ComputableInPolyTime.fst encCaller encHState
    have hsp2 := ComputableInPolyTime.snd encCaller encHState
    have hsn := hcn.comp hsp1
    have hshk := hchk.comp hsp1
    have hssk := hcsk.comp hsp1
    have hsk := (ComputableInPolyTime.fst _ _).comp hsp2
    have hsrep := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hsp2)
    have hsreg := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hsp2)
    have hslim := hnum.comp hsn
    have hsLtK := ComputableInDegree.natLt.computableInPolyTime.comp
      ((ComputableInPolyTime.unary_to_binary.comp hsk).prod
        (ComputableInPolyTime.unary_to_binary.comp hslim))
    have hsdid := hdid.comp hsn
    have hslook := computableInPolyTime_registryLookup hsreg hsdid
    let defaultRec : RegistryRecord := RegistryRecord.mk [] 0 [] [] [] false none
    have hsold := ComputableInPolyTime.optionGetDWithInput hslook (.const defaultRec)
    have hsisSome := ComputableInPolyTime.optionIsSome hslook
    obtain ⟨_, hfver, _, hfpk, _, hftomb, _⟩ := computableInPolyTime_registryRecord_fields
    have hslim2 : ComputableInPolyTime (fun p : Caller × HState => 2 + numUpdates p.1.1.1.1)
        EStep encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add.comp ((ComputableInPolyTime.const 2).prod hslim))
    have hsguard := hsLtK.bool_and'
      ((hsisSome.bool_and' (ComputableInPolyTime.bool_not.comp (hftomb.comp hsold))).bool_and'
        (ComputableInDegree.natLt.computableInPolyTime.comp ((hfver.comp hsold).prod hslim2)))
    have hsnewVer := ComputableInDegree.natSucc.computableInPolyTime.comp (hfver.comp hsold)
    have hscid := hcid.comp (hsn.prod hsk)
    have hssa : ComputableInPolyTime
        (fun p : Caller × HState => encBackupArtifact (sa2Seq p.1.1.1.1 p.2.1)) EStep encBits :=
      (hsa2.comp (hsn.prod hsk)).of_enc_eq fun _ => rfl
    have hscom := hH.comp (hshk.prod hssa)
    have hsmsg := computableInPolyTime_authMessage hsdid hscid hsnewVer hscom
    have hssign : IsPPTOn EStep encBits
        (fun p : Caller × HState =>
          let old := (registryLookup p.2.2.2 (didStar p.1.1.1.1)).getD defaultRec
          let commit := H p.1.1.1.2 (encBackupArtifact (sa2Seq p.1.1.1.1 p.2.1))
          S.sign p.1.1.2.2 (authMessage (didStar p.1.1.1.1) (cidSeq p.1.1.1.1 p.2.1)
            (old.ver + 1) commit)) :=
      S.sign_ppt.preprocess (hssk.prod hsmsg)
    have hf1 := ComputableInPolyTime.fst EStep encBits
    have hfsig := ComputableInPolyTime.snd EStep encBits
    have hpostK := ComputableInPolyTime.unary_add.comp ((hsk.comp hf1).prod (.const 1))
    have hpostEntry : ComputableInPolyTime
        (fun q : (Caller × HState) × List Bool =>
          let old := (registryLookup q.1.2.2.2 (didStar q.1.1.1.1.1)).getD defaultRec
          encPair encNat encBits (old.ver + 1, q.2)) (encPair EStep encBits) encBits :=
      ((hsnewVer.comp hf1).prod hfsig).of_enc_eq fun _ => rfl
    have hpostRep := (ComputableInPolyTime.listAppend encBits).comp
      ((hsrep.comp hf1).prod (ComputableInPolyTime.cons' hpostEntry (.const [])))
    have hpostRec := computableInPolyTime_mkRegistryRecord (hscid.comp hf1) (hsnewVer.comp hf1)
      (hscom.comp hf1) ((hfpk.comp hsold).comp hf1) hfsig (.const false) (.const none)
    have hpostVer := S.verify_polyTime.comp (((hfpk.comp hsold).comp hf1).prod
      ((hsmsg.comp hf1).prod hfsig))
    have hpostOk := (((hsisSome.comp hf1).bool_and'
      (ComputableInPolyTime.bool_not.comp ((hftomb.comp hsold).comp hf1))).bool_and'
      (ComputableInDegree.natLt.computableInPolyTime.comp
        (((hfver.comp hsold).comp hf1).prod (hsnewVer.comp hf1)))).bool_and' hpostVer
    have hpostReg := ComputableInPolyTime.ite' hpostOk
      (computableInPolyTime_registryReplace (hsreg.comp hf1) (hsdid.comp hf1) hpostRec)
      (hsreg.comp hf1)
    have hActive := hssign.keep_input.map (hpostK.prod (hpostRep.prod hpostReg))
    refine (IsPPTOn.cond hsguard hActive hsp2.isPPTOn).congr fun p => ?_
    rcases p with ⟨c, k, reps, reg⟩
    dsimp only [rollHonestCompactStep]
    by_cases hlt : k < numUpdates c.1.1.1
    · cases hl : registryLookup reg (didStar c.1.1.1) with
      | none => simp [hlt, hl, Function.comp_def]
      | some old =>
          by_cases hok : (!old.tombstoned && decide (old.ver < 2 + numUpdates c.1.1.1)) = true
          · have hok' := hok
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok'
            rcases hok' with ⟨ht, hlv⟩
            simp only [Function.comp_def, hlt, decide_true, hl, Option.isSome_some,
              Option.getD_some, ht, hlv, Bool.not_false, Bool.and_self, ↓reduceIte,
              ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.map, PMF.bind_bind,
              PMF.pure_bind]
            refine PMF.bind_congr_on_support _ _ _ fun sig _ => ?_
            rw [applyRegistryOpCompact_update, hl]
            by_cases hv : S.verify old.pkOwner (authMessage (didStar c.1.1.1)
                (cidSeq c.1.1.1 k) (old.ver + 1)
                (H c.1.1.2 (encBackupArtifact (sa2Seq c.1.1.1 k)))) sig = true <;>
              simp [ht, hv]
          · simp [hlt, hl, Bool.eq_false_iff.mpr hok, Function.comp_def]
    · simp [hlt, Function.comp_def]
  obtain ⟨cnum, dnum, hnumB⟩ := hnum.polyBounded_length.exists_le
  obtain ⟨cdid, ddid, hdidB⟩ := hdid.polyBounded_length.exists_le
  obtain ⟨ccid, dcid, hcidB⟩ := hcid.polyBounded_length.exists_le
  obtain ⟨csa, dsa, hsaB⟩ := hsa2.polyBounded_length.exists_le
  obtain ⟨cH, dH, hHB⟩ := hH.polyBounded_length.exists_le
  obtain ⟨csig, dsig, hsigB⟩ := S.sign_ppt.length_le
  let limB (n : ℕ) := cnum * (n + 1) ^ dnum
  let cidB (n : ℕ) := ccid * (2 * n + 1 + limB n + 1) ^ dcid
  let saB (n : ℕ) := csa * (2 * n + 1 + limB n + 1) ^ dsa
  let comB (c : Caller) := cH * (2 * c.1.1.2.length + 1 + saB c.1.1.1 + 1) ^ dH
  let didB (n : ℕ) := cdid * (n + 1) ^ ddid
  let msgB (c : Caller) :=
    2 * didB c.1.1.1 + 2 * cidB c.1.1.1 + 2 * (2 + limB c.1.1.1) + comB c + 20
  let sigB (c : Caller) := csig * (2 * c.1.2.2.length + 1 + msgB c + 1) ^ dsig
  let growth (c : Caller) :=
    16 * cidB c.1.1.1 + 16 * (2 + limB c.1.1.1) + 16 * comB c + 16 * sigB c + 64
  have hgrowthPoly : PolyBounded (fun c : Caller => (encCaller c).length) growth := by
    have hgc : ComputableInPolyTime growth encCaller encUnary := by
      have hhkL := ComputableInPolyTime.length_bits.comp hchk
      have hskL := ComputableInPolyTime.length_bits.comp hcsk
      dsimp only [growth, sigB, msgB, didB, comB, saB, cidB, limB]
      polytime
    simpa only [encUnary_apply, List.length_replicate] using hgc.polyBounded_length
  have hiter : IsPPTOn encCaller encHState
      (fun c : Caller =>
        OracleComp.iterate (numUpdates c.1.1.1)
          (rollHonestCompactStep S H (didStar c.1.1.1) c.1.2.2 c.1.1.2
            (numUpdates c.1.1.1) (cidSeq c.1.1.1) (sa2Seq c.1.1.1))
          (0, [], (applyRegistryOpCompact S.verify []
            (.create (didStar c.1.1.1) (initCid c.1.1.1) (initCommit c.1.1.1)
              c.1.2.1 c.2)).2)) := by
    refine IsPPTOn.iterateWith_of_bounded_growth (hnum.comp hcn) hinitSt hstepPPT hgrowthPoly ?_
    intro c st next hnext
    rcases st with ⟨k, reps, reg⟩
    dsimp only [rollHonestCompactStep] at hnext
    by_cases hlt : k < numUpdates c.1.1.1
    · simp only [hlt, decide_true, ↓reduceIte] at hnext
      cases hl : registryLookup reg (didStar c.1.1.1) with
      | none =>
          rw [hl] at hnext; simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hnext
          subst hnext; omega
      | some old =>
          rw [hl] at hnext; dsimp only at hnext
          by_cases hok : (!old.tombstoned && decide (old.ver < 2 + numUpdates c.1.1.1)) = true
          · simp only [hok, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
              PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hnext
            obtain ⟨sig, hsig, rfl⟩ := hnext
            have hlv : old.ver < 2 + numUpdates c.1.1.1 := by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hok; exact hok.2
            have hlimL : numUpdates c.1.1.1 ≤ limB c.1.1.1 := by
              simpa [limB, encUnary_apply, List.length_replicate] using hnumB c.1.1.1
            have hnatL : (encNat (old.ver + 1)).length ≤ 2 + limB c.1.1.1 := by
              have hsz : (encNat (old.ver + 1)).length ≤ old.ver + 1 := by
                rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
              omega
            have hcidL : (cidSeq c.1.1.1 k).length ≤ cidB c.1.1.1 := by
              have h1 := hcidB (c.1.1.1, k)
              simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply] at h1
              exact h1.trans (Nat.mul_le_mul_left ccid (Nat.pow_le_pow_left (by omega) dcid))
            have hsaL : (encBackupArtifact (sa2Seq c.1.1.1 k)).length ≤ saB c.1.1.1 := by
              have h1 := hsaB (c.1.1.1, k)
              simp only [length_encPair, encUnary_apply, List.length_replicate] at h1
              exact h1.trans (Nat.mul_le_mul_left csa (Nat.pow_le_pow_left (by omega) dsa))
            have hcomL : (H c.1.1.2 (encBackupArtifact (sa2Seq c.1.1.1 k))).length ≤ comB c := by
              have h1 := hHB (c.1.1.2, encBackupArtifact (sa2Seq c.1.1.1 k))
              simp only [length_encPair, encBits_apply] at h1
              exact h1.trans (Nat.mul_le_mul_left cH (Nat.pow_le_pow_left (by omega) dH))
            have hdidL : (didStar c.1.1.1).length ≤ didB c.1.1.1 := by
              simpa [didB, encUnary_apply, List.length_replicate, encBits_apply] using hdidB c.1.1.1
            have hmsgL : (authMessage (didStar c.1.1.1) (cidSeq c.1.1.1 k) (old.ver + 1)
                (H c.1.1.2 (encBackupArtifact (sa2Seq c.1.1.1 k)))).length ≤ msgB c := by
              dsimp only [msgB]
              simp only [authMessage_eq_encPair, length_encPair, encBits_apply, encBool_apply,
                List.length_singleton]
              omega
            have hsigL : sig.length ≤ sigB c := by
              have h1 := hsigB (c.1.2.2, authMessage (didStar c.1.1.1) (cidSeq c.1.1.1 k)
                (old.ver + 1) (H c.1.1.2 (encBackupArtifact (sa2Seq c.1.1.1 k)))) sig hsig
              simp only [length_encPair, encBits_apply] at h1
              exact h1.trans (Nat.mul_le_mul_left csig (Nat.pow_le_pow_left (by omega) dsig))
            set reg' := (applyRegistryOpCompact S.verify reg
              (.update (didStar c.1.1.1) (cidSeq c.1.1.1 k) (old.ver + 1)
                (H c.1.1.2 (encBackupArtifact (sa2Seq c.1.1.1 k))) sig)).2
            have hregL : (encRegistryState reg').length ≤
                (encRegistryState reg).length + 4 * cidB c.1.1.1 + 4 * (2 + limB c.1.1.1) +
                  4 * comB c + 4 * sigB c + 16 := by
              dsimp only [reg']
              rw [applyRegistryOpCompact_update, hl]; dsimp only
              split_ifs
              · dsimp only
                have hrr := length_registryReplace_of_lookup_some reg hl
                  (RegistryRecord.mk (cidSeq c.1.1.1 k) (old.ver + 1)
                    (H c.1.1.2 (encBackupArtifact (sa2Seq c.1.1.1 k))) old.pkOwner sig false none)
                rw [length_encRegistryRecord, length_encRegistryRecord] at hrr
                have hnone : (encOption encBits none).length = 0 := by simp
                simp only [hnone] at hrr; omega
              · dsimp only; omega
            have hrepL : (encList encBits
                (reps ++ [encPair encNat encBits (old.ver + 1, sig)])).length =
                (encList encBits reps).length +
                  2 * (2 * (encNat (old.ver + 1)).length + 1 + sig.length) + 1 := by
              simp only [encList_append, encList_cons, encList_nil, List.append_nil,
                List.length_append, length_frame, length_encPair, encBits_apply]; omega
            have h1 := length_encPair (enc₁ := encUnary)
              (enc₂ := encPair (encList encBits) encRegistryState)
              (k + 1, reps ++ [encPair encNat encBits (old.ver + 1, sig)], reg')
            have h2 := length_encPair (enc₁ := encList encBits) (enc₂ := encRegistryState)
              (reps ++ [encPair encNat encBits (old.ver + 1, sig)], reg')
            have h01 := length_encPair (enc₁ := encUnary)
              (enc₂ := encPair (encList encBits) encRegistryState) (k, reps, reg)
            have h02 := length_encPair (enc₁ := encList encBits) (enc₂ := encRegistryState)
              (reps, reg)
            have hu1 : (encUnary (k + 1)).length = (encUnary k).length + 1 := by
              simp [encUnary_apply]
            dsimp only [encHState, growth] at h1 h2 h01 h02 ⊢; omega
          · simp only [Bool.eq_false_iff.mpr hok, Bool.false_eq_true, ↓reduceIte,
              ProbComp.eval_pure, PMF.mem_support_pure_iff] at hnext
            subst hnext; omega
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte,
        ProbComp.eval_pure, PMF.mem_support_pure_iff] at hnext
      subst hnext; omega
  let EAfter := encPair encCaller encHState
  have hap1 := ComputableInPolyTime.fst encCaller encHState
  have hap2 := ComputableInPolyTime.snd encCaller encHState
  have han := hcn.comp hap1
  have hah := hchk.comp hap1
  have hapk := hcpk.comp hap1
  have hasig := hcsig.comp hap1
  have harep := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hap2)
  have hareg := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hap2)
  have haview : ComputableInPolyTime
      (fun p : Caller × HState =>
        encRollView (p.1.1.1.2, didStar p.1.1.1.1, p.1.1.2.1, p.1.2, p.2.2.1))
      EAfter encBits :=
    (hah.prod ((hdid.comp han).prod (hapk.prod (hasig.prod harep)))).of_enc_eq fun _ => rfl
  let ECall := encHandlerCall EAfter (encFinEnum Unit) encRegistryState
  have hwriteHand : IsPPTOn ECall (encPair encBits encRegistryState)
      (fun p : (Caller × HState) × (Unit × List Bool) × RegistryState =>
        rollWriteCompactHandler S p.2.1 p.2.2) := by
    have hwreg : ComputableInPolyTime
        (fun p : (Caller × HState) × (Unit × List Bool) × RegistryState => p.2.2)
        ECall encRegistryState :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    have hwarg : ComputableInPolyTime
        (fun p : (Caller × HState) × (Unit × List Bool) × RegistryState => p.2.1.2)
        ECall encBits :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.snd _ _))
    have happ := computableInPolyTime_applyDecodedOp (verify := fun _ => S.verify)
      (fun hpk hmsg hauth => S.verify_polyTime.comp (hpk.prod (hmsg.prod hauth))) hwreg hwarg
    have hacc : ComputableInPolyTime
        (fun p : (Caller × HState) × (Unit × List Bool) × RegistryState =>
          encBool (applyRegistryOpCompact S.verify p.2.2 (decodeRegistryOp p.2.1.2)).1)
        ECall encBits := ((ComputableInPolyTime.fst _ _).comp happ).of_enc_eq fun _ => rfl
    exact (hacc.prod ((ComputableInPolyTime.snd _ _).comp happ)).isPPTOn
  obtain ⟨cd, dd, hdecB⟩ := decRegistryOpTuple.computableInPolyTime.polyBounded_length.exists_le
  let resA (_ : Caller × HState) (w : List Bool) : ℕ := 24 * (cd * (w.length + 1) ^ dd) + 40
  have hresAPoly : ComputableInPolyTime (fun p : (Caller × HState) × List Bool => resA p.1 p.2)
      (encPair EAfter encBits) encUnary := by
    have hwL := ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd EAfter encBits)
    dsimp only [resA]; polytime
  have hrunA : IsPPTOn EAfter (encPair encBits encRegistryState)
      (fun p : Caller × HState =>
        let view := encRollView (p.1.1.1.2, didStar p.1.1.1.1, p.1.1.2.1, p.1.2, p.2.2.1)
        (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (rollWriteCompactHandler S))
          (A p.1.1.1.1 view)).run p.2.2.2) := by
    apply hA.run_interpret_preprocess (operationEncoding := encFinEnum Unit)
      (stateEncoding := encRegistryState) (handler := fun _ => rollWriteCompactHandler S)
      (prepare := fun p => (p.1.1.1.1,
        encRollView (p.1.1.1.2, didStar p.1.1.1.1, p.1.1.2.1, p.1.2, p.2.2.1)))
      (initial := fun p => p.2.2.2) (resources := resA)
      (han.prod haview) hwriteHand hareg (fun _ _ => True) (fun _ => trivial) hresAPoly
    intro _ req reg _ res hres
    simp only [rollWriteCompactHandler, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
    subst hres
    have hdecL : (encRegistryOpTuple (decRegistryOpTuple.decode req.2)).length ≤
        cd * (req.2.length + 1) ^ dd := by simpa [encBits_apply] using hdecB req.2
    have hregL := length_applyRegistryOpCompact_decode_le S.verify reg req.2
    exact ⟨trivial, by simp [resA], by dsimp only [resA]; omega⟩
  have hpost : ComputableInPolyTime
      (fun q : (Caller × HState) × (List Bool × RegistryState) =>
        (encBackupArtifact (sa2Seq q.1.1.1.1.1 (numUpdates q.1.1.1.1.1 - 1)), q.2.1))
      (encPair EAfter (encPair encBits encRegistryState)) (encPair encBits encBits) := by
    have hq1 := ComputableInPolyTime.fst EAfter (encPair encBits encRegistryState)
    have hq2 := ComputableInPolyTime.snd EAfter (encPair encBits encRegistryState)
    have hqn := han.comp hq1
    have hqlast := ComputableInPolyTime.unary_sub.comp ((hnum.comp hqn).prod (.const 1))
    have hqtgt : ComputableInPolyTime
        (fun q : (Caller × HState) × (List Bool × RegistryState) =>
          encBackupArtifact (sa2Seq q.1.1.1.1.1 (numUpdates q.1.1.1.1.1 - 1)))
        (encPair EAfter (encPair encBits encRegistryState)) encBits :=
      (hsa2.comp (hqn.prod hqlast)).of_enc_eq fun _ => rfl
    exact hqtgt.prod ((ComputableInPolyTime.fst _ _).comp hq2)
  have hstep3 := hrunA.keep_input.map hpost
  have hstep2 := hiter.keep_input.bind hstep3
  have hstep1 := hsig1.keep_input.bind hstep2
  have hfull := hkg.keep_input.bind hstep1
  refine (hfull.congr fun p => ?_).isPPT
  dsimp only [rollToCollisionFinder]
  simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_bind,
    PMF.pure_bind, PMF.map, Function.comp_def]
  rfl

end Papers.arxiv_2603_02690
