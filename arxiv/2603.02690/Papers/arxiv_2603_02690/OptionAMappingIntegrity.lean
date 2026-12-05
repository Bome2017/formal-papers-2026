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

public import Papers.arxiv_2603_02690.MappingIntegrityDerivedInverter

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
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
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Tactic.PolyTime

/-!
# Extended Instantiation Option A: HMAC-Based Mapping Integrity (Remark 3)

This module defines the Option A (HMAC-based registry authorization under passphrase-derived key
`K_reg`, Remark 3, `main.tex:714-720`) mapping-integrity experiment and its explicit uniform
strict oracle-PPT reductions to Argon2id one-wayness and HMAC PRF security:

* **Injective fixed-width `10*` padding (`optAPad`)**:
  Maps any variable-length registry authorization payload `w` with `w.length < inLen n`
  injectively to an `inLen n`-bit PRF input word.
* **Sound HMAC registry verifier (`optAVerify`, `optARegVerify`)**:
  Models a sound verifier (e.g., ZK validity proof) validating HMAC tags under `K_reg` on `DID*`
  without exposing `K_reg` to the adversary.
* **Option A game (`mapOptAGame`, `mapOptAAdvantage`)**:
  Parallel to Model (D) (`mapDGame`), deriving `(K_lookup, K_idx, K_reg)` via `(O_Argon, O_HKDF)`
  and giving the adversary `(DID*, initCid, initCommit, initTag)` without `K_reg`.
* **Explicit Argon2id inversion reduction (`mapOptAToArgonInverter`)**:
  Certified via `isOraclePPT_mapOptAToArgonInverter`. The PRF distinguisher lives in
  `OptionAMappingIntegrityPrf.lean`, and the security bounds live in
  `OptionAMappingIntegritySecurity.lean`.

## Main definitions

* `Papers.arxiv_2603_02690.optAPad`
* `Papers.arxiv_2603_02690.optAVerify`, `optARegVerify`
* `Papers.arxiv_2603_02690.mapOptAGame`, `mapOptAAdvantage`
* `Papers.arxiv_2603_02690.mapOptAToArgonInverter`

## Main results

* `Papers.arxiv_2603_02690.optAPad_length`, `optAPad_injective`
* `Papers.arxiv_2603_02690.isOraclePPT_mapOptAToArgonInverter`
-/

public section

namespace Papers.arxiv_2603_02690

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Injective Fixed-Width `01*` Padding and Sound Option A Verifier -/

/-- Injective `01*` bit-padding mapping any bit string `w` of length `< L` to a bit string of
exact length `L`. -/
@[expose] def optAPad (L : ℕ) (w : List Bool) : List Bool :=
  w ++ false :: List.replicate (L - w.length - 1) true

/-- `optAPad L w` has exact length `L` whenever `w.length < L`. -/
theorem optAPad_length {L : ℕ} {w : List Bool} (hw : w.length < L) :
    (optAPad L w).length = L := by
  simp only [optAPad, List.length_append, List.length_cons, List.length_replicate]
  omega

/-- `optAPad L` is injective on bit strings of length `< L`. -/
theorem optAPad_injective {L : ℕ} {w₁ w₂ : List Bool}
    (h₁ : w₁.length < L) (h₂ : w₂.length < L) (heq : optAPad L w₁ = optAPad L w₂) :
    w₁ = w₂ := by
  have hlen : w₁.length = w₂.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hget2 := congrArg (fun l : List Bool => l[w₂.length]?) heq
      have hr2 : (optAPad L w₂)[w₂.length]? = some false := by simp [optAPad]
      have hl2 : (optAPad L w₁)[w₂.length]? = some true := by
        have hltRep : w₂.length - (w₁.length + 1) < L - w₁.length - 1 := by omega
        have : optAPad L w₁ = (w₁ ++ [false]) ++ List.replicate (L - w₁.length - 1) true := by
          simp [optAPad]
        rw [this, List.getElem?_append_right (by simp; omega)]
        simp [hltRep]
      rw [hl2, hr2] at hget2
      cases hget2
    · have hget2 := congrArg (fun l : List Bool => l[w₁.length]?) heq
      have hl2 : (optAPad L w₁)[w₁.length]? = some false := by simp [optAPad]
      have hr2 : (optAPad L w₂)[w₁.length]? = some true := by
        have hltRep : w₁.length - (w₂.length + 1) < L - w₂.length - 1 := by omega
        have : optAPad L w₂ = (w₂ ++ [false]) ++ List.replicate (L - w₂.length - 1) true := by
          simp [optAPad]
        rw [this, List.getElem?_append_right (by simp; omega)]
        simp [hltRep]
      rw [hl2, hr2] at hget2
      cases hget2
  have htake := congrArg (List.take w₁.length) heq
  simpa [optAPad, hlen] using htake

/-- `optAPad` is uniformly computable in polynomial time when `L` is given in unary. -/
theorem computableInPolyTime_optAPad {γ : Type} {encIn : γ ↪ List Bool}
    {L : γ → ℕ} {w : γ → List Bool}
    (hL : ComputableInPolyTime L encIn encUnary)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun x => optAPad (L x) (w x)) encIn encBits := by
  have hcnt : ComputableInPolyTime (fun x => L x - (w x).length - 1) encIn encUnary := by
    have hwl := ComputableInPolyTime.length_bits.comp hw
    exact ComputableInPolyTime.unary_sub.comp
      ((ComputableInPolyTime.unary_sub.comp (hL.prod hwl)).prod (.const 1))
  have hrep : ComputableInPolyTime
      (fun x => List.replicate (L x - (w x).length - 1) true) encIn encBits :=
    hcnt.of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.bitsAppend hw
    (ComputableInPolyTime.bitsAppend (.const [false]) hrep)).of_enc_eq fun x => by
      simp [optAPad]

/-- Extract the target DID embedded in any `authMessage` or `deleteMessage` payload. -/
@[expose] def payloadTargetDid (payload : List Bool) : List Bool :=
  unframe (dropFrame payload)

/-- `payloadTargetDid` recovers `did` on `authMessage`. -/
@[simp] theorem payloadTargetDid_authMessage (did cid : List Bool) (ver : ℕ) (commit : List Bool) :
    payloadTargetDid (authMessage did cid ver commit) = did := by
  simp only [payloadTargetDid, authMessage_eq_encPair, dropFrame_encPair, unframe_encPair,
    encBits_apply]

/-- `payloadTargetDid` recovers `did` on `deleteMessage`. -/
@[simp] theorem payloadTargetDid_deleteMessage (did : List Bool) (ver : ℕ)
    (redirect : Option (List Bool)) :
    payloadTargetDid (deleteMessage did ver redirect) = did := by
  simp only [payloadTargetDid, deleteMessage_eq_encPair, dropFrame_encPair, unframe_encPair,
    encBits_apply]

/-- `payloadTargetDid` recovers `op.targetDid` on every `RegistryOp`. -/
@[simp] theorem payloadTargetDid_authPayload (op : RegistryOp) :
    payloadTargetDid op.authPayload = op.targetDid := by
  cases op <;> simp

/-- Sound Option A HMAC tag generator on `payload` under key `kReg`. -/
@[expose] def optATag (inLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (n : ℕ) (kReg payload : List Bool) : List Bool :=
  if payload.length < inLen n then prfOracle hmac (inLen n) kReg (optAPad (inLen n) payload) else []

/-- Expansion of `optATag` via `prfOracle` and `optAPad`. -/
theorem optATag_eq (inLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (n : ℕ) (kReg payload : List Bool) :
    optATag inLen hmac n kReg payload =
      if payload.length < inLen n then prfOracle hmac (inLen n) kReg (optAPad (inLen n) payload)
      else [] := rfl

/-- Sound Option A HMAC verifier under key `kReg` (never exposing `kReg`): accepts `(payload, auth)`
iff `payload.length < inLen n` and `auth = hmac(kReg, optAPad(inLen n, payload))`. -/
@[expose] def optAVerify (inLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (n : ℕ) (kReg payload auth : List Bool) : Bool :=
  decide (payload.length < inLen n) &&
    (prfOracle hmac (inLen n) kReg (optAPad (inLen n) payload) == auth)

/-- Expansion of `optAVerify` into its length guard and padded-PRF equality test. -/
theorem optAVerify_eq (inLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (n : ℕ) (kReg payload auth : List Bool) :
    optAVerify inLen hmac n kReg payload auth =
      (decide (payload.length < inLen n) &&
        (prfOracle hmac (inLen n) kReg (optAPad (inLen n) payload) == auth)) := rfl

/-- Registry verification predicate for Option A: enforces `optAVerify` under `kReg` on all
operations targeting `didStar`, and permits adversary-controlled operations on `did ≠ didStar`. -/
@[expose] def optARegVerify (inLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (n : ℕ) (didStar kReg : List Bool) (_pk payload auth : List Bool) : Bool :=
  if payloadTargetDid payload == didStar then optAVerify inLen hmac n kReg payload auth else true

/-- Expansion of `optARegVerify` branching on `payloadTargetDid payload == didStar`. -/
theorem optARegVerify_eq (inLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (n : ℕ) (didStar kReg pk payload auth : List Bool) :
    optARegVerify inLen hmac n didStar kReg pk payload auth =
      if payloadTargetDid payload == didStar then optAVerify inLen hmac n kReg payload auth
      else true := rfl

/-- Public view handed to the Option A mapping-integrity adversary:
`(DID*, initCid, initCommit, initTag)` — note that `K_reg` is never exposed. -/
@[expose] def encOptAView : List Bool × List Bool × List Bool × List Bool ↪ List Bool :=
  encPair encBits (encPair encBits (encPair encBits encBits))

/-- `encOptAView` encodes the 4-tuple Option A view via nested framed bit pairs. -/
theorem encOptAView_apply (t : List Bool × List Bool × List Bool × List Bool) :
    encOptAView t = encPair encBits (encPair encBits (encPair encBits encBits)) t := rfl

/-- Initial version-1 Option A registry entry for `didStar` (no secret key stored in the record). -/
@[expose] def mapOptAInitReg (didStar cid commit : List Bool) : RegistryState :=
  registrySet [] didStar (RegistryRecord.mk cid 1 commit [] [] false none)

/-- `mapOptAInitReg` installs the version-1 Option A record for `didStar` in the empty registry. -/
theorem mapOptAInitReg_eq (didStar cid commit : List Bool) :
    mapOptAInitReg didStar cid commit =
      registrySet [] didStar (RegistryRecord.mk cid 1 commit [] [] false none) := rfl

/-- Full Option A registry oracle handler (channel `true` = arbitrary registry write verified via
`optARegVerify`, channel `false` = honest versioned update on `DID*` tagged with `optATag`). -/
@[expose] noncomputable def mapOptAHandler
    (inLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool) (n : ℕ)
    (didStar kReg : List Bool) (req : Bool × List Bool) :
    StateT MapState ProbComp (List Bool) :=
  fun ⟨reg, forged⟩ =>
    if req.1 then
      let op := decodeRegistryOp req.2
      let (acc, reg') := applyRegistryOp (optARegVerify inLen hmac n didStar kReg) reg op
      let forged' :=
        match forged with
        | some f => some f
        | none =>
            if (op.targetDid == didStar) && acc then some (op.authPayload, op.authProof) else none
      pure (encBool acc, reg', forged')
    else
      let (cid, commit) := (Decoder.pair Decoder.bits Decoder.bits).decode req.2
      match registryLookup reg didStar with
      | some old =>
          if !old.tombstoned then
            let newVer := old.ver + 1
            let msg := authMessage didStar cid newVer commit
            let tag := optATag inLen hmac n kReg msg
            let reg' := (applyRegistryOp (optARegVerify inLen hmac n didStar kReg) reg
              (.update didStar cid newVer commit tag)).2
            pure (encPair encNat encBits (newVer, tag), reg', forged)
          else pure ([], reg, forged)
      | none => pure ([], reg, forged)

/-- Action of `mapOptAHandler` on a write-oracle query `(true, arg)`. -/
theorem mapOptAHandler_true (inLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool) (n : ℕ)
    (didStar kReg arg : List Bool) (reg : RegistryState) (forged : Option (List Bool × List Bool)) :
    mapOptAHandler inLen hmac n didStar kReg (true, arg) (reg, forged) =
      let op := decodeRegistryOp arg
      let (acc, reg') := applyRegistryOp (optARegVerify inLen hmac n didStar kReg) reg op
      let forged' :=
        match forged with
        | some f => some f
        | none =>
            if (op.targetDid == didStar) && acc then some (op.authPayload, op.authProof) else none
      pure (encBool acc, reg', forged') := rfl

/-- Action of `mapOptAHandler` on an honest-update oracle query `(false, arg)`. -/
theorem mapOptAHandler_false (inLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool) (n : ℕ)
    (didStar kReg arg : List Bool) (reg : RegistryState) (forged : Option (List Bool × List Bool)) :
    mapOptAHandler inLen hmac n didStar kReg (false, arg) (reg, forged) =
      let (cid, commit) := (Decoder.pair Decoder.bits Decoder.bits).decode arg
      match registryLookup reg didStar with
      | some old =>
          if !old.tombstoned then
            let newVer := old.ver + 1
            let msg := authMessage didStar cid newVer commit
            let tag := optATag inLen hmac n kReg msg
            let reg' := (applyRegistryOp (optARegVerify inLen hmac n didStar kReg) reg
              (.update didStar cid newVer commit tag)).2
            pure (encPair encNat encBits (newVer, tag), reg', forged)
          else pure ([], reg, forged)
      | none => pure ([], reg, forged) := rfl

/-- Option A protocol wrapper computing `DID*` and the initial HMAC tag `initTag` without exposing
`K_reg`, then running `A` on `(DID*, initCid, initCommit, initTag)`. -/
@[expose] def mapOptAProg
    (inLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (ctxDid normId initCid initCommit : ℕ → List Bool)
    (A : MapDAdversary) (n : ℕ) (kIdx kReg : List Bool) :
    WordOracleComp (Bool ⊕ Bool) Unit :=
  let did := didFromKey inLen hmac ctxDid normId n kIdx
  let m₁ := authMessage did (initCid n) 1 (initCommit n)
  let initTag := optATag inLen hmac n kReg m₁
  A n (encOptAView (did, initCid n, initCommit n, initTag))

/-- Expansion of `mapOptAProg` in terms of `didFromKey`, `optATag`, and `A`. -/
theorem mapOptAProg_eq (inLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (ctxDid normId initCid initCommit : ℕ → List Bool)
    (A : MapDAdversary) (n : ℕ) (kIdx kReg : List Bool) :
    mapOptAProg inLen hmac ctxDid normId initCid initCommit A n kIdx kReg =
      let did := didFromKey inLen hmac ctxDid normId n kIdx
      let m₁ := authMessage did (initCid n) 1 (initCommit n)
      let initTag := optATag inLen hmac n kReg m₁
      A n (encOptAView (did, initCid n, initCommit n, initTag)) := rfl

/-- **Remark 3 (Extended Instantiation: Option A)**: The Mapping-Integrity experiment `G_map` with
passphrase-derived `(K_idx, K_reg)` and sound HMAC verification under `K_reg`
(`main.tex:714-720`). -/
@[expose] noncomputable def mapOptAGame
    (inLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (passphraseDist : ℕ → ProbComp (List Bool))
    (saltLookup : ℕ → List Bool) (paramsLookup : ℕ → Argon2Params)
    (ctxDid normId initCid initCommit : ℕ → List Bool)
    (A : MapDAdversary) (n : ℕ) : ProbComp Bool := do
  let passphrase ← passphraseDist n
  let kLookup ← BitString.sampleList n
  let kIdx ← BitString.sampleList n
  let kReg ← BitString.sampleList n
  let qStar := encArgonQuery (passphrase, saltLookup n, paramsLookup n)
  let did := didFromKey inLen hmac ctxDid normId n kIdx
  let res ← runKdf n (mapOptAHandler inLen hmac n did kReg)
    (mapOptAProg inLen hmac ctxDid normId initCid initCommit A n kIdx kReg)
    [(qStar, kLookup)] (hkdfTargetCache kLookup kIdx kReg)
    (mapOptAInitReg did (initCid n) (initCommit n), none)
  return res.2.2.2.2.isSome

/-- Expansion of `mapOptAGame` into key-schedule sampling and `runKdf` execution. -/
theorem mapOptAGame_eq (inLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (passphraseDist : ℕ → ProbComp (List Bool))
    (saltLookup : ℕ → List Bool) (paramsLookup : ℕ → Argon2Params)
    (ctxDid normId initCid initCommit : ℕ → List Bool)
    (A : MapDAdversary) (n : ℕ) :
    mapOptAGame inLen hmac passphraseDist saltLookup paramsLookup
        ctxDid normId initCid initCommit A n = do
      let passphrase ← passphraseDist n
      let kLookup ← BitString.sampleList n
      let kIdx ← BitString.sampleList n
      let kReg ← BitString.sampleList n
      let qStar := encArgonQuery (passphrase, saltLookup n, paramsLookup n)
      let did := didFromKey inLen hmac ctxDid normId n kIdx
      let res ← runKdf n (mapOptAHandler inLen hmac n did kReg)
        (mapOptAProg inLen hmac ctxDid normId initCid initCommit A n kIdx kReg)
        [(qStar, kLookup)] (hkdfTargetCache kLookup kIdx kReg)
        (mapOptAInitReg did (initCid n) (initCommit n), none)
      return res.2.2.2.2.isSome := rfl

/-- Option A mapping-integrity advantage `Adv^map_OptA(A, n)`. -/
@[expose] noncomputable def mapOptAAdvantage
    (inLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (passphraseDist : ℕ → ProbComp (List Bool))
    (saltLookup : ℕ → List Bool) (paramsLookup : ℕ → Argon2Params)
    (ctxDid normId initCid initCommit : ℕ → List Bool)
    (A : MapDAdversary) (n : ℕ) : ℝ≥0 :=
  Game.succProbability (ProbComp.eval
    (mapOptAGame inLen hmac passphraseDist saltLookup paramsLookup
      ctxDid normId initCid initCommit A n))

/-- `mapOptAAdvantage` equals the success probability of `mapOptAGame`. -/
theorem mapOptAAdvantage_eq (inLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (passphraseDist : ℕ → ProbComp (List Bool))
    (saltLookup : ℕ → List Bool) (paramsLookup : ℕ → Argon2Params)
    (ctxDid normId initCid initCommit : ℕ → List Bool)
    (A : MapDAdversary) (n : ℕ) :
    mapOptAAdvantage inLen hmac passphraseDist saltLookup paramsLookup
        ctxDid normId initCid initCommit A n =
      Game.succProbability (ProbComp.eval
        (mapOptAGame inLen hmac passphraseDist saltLookup paramsLookup
          ctxDid normId initCid initCommit A n)) := rfl

/-! ### Compact Absorbing Handler and Explicit PPT Reductions -/

/-- Compact absorbing Option A registry handler (stops once `forged.isSome`, caps honest updates at
`old.ver < 2 + verCap n`, uses `applyRegistryOpCompact`). -/
@[expose] noncomputable def mapOptAStoppedHandler
    (inLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (verCap : ℕ → ℕ) (n : ℕ) (didStar kReg : List Bool) (req : Bool × List Bool) :
    StateT MapState ProbComp (List Bool) :=
  fun ⟨reg, forged⟩ =>
    if forged.isSome then
      pure ([], reg, forged)
    else if req.1 then
      let op := decodeRegistryOp req.2
      let (acc, reg') := applyRegistryOpCompact (optARegVerify inLen hmac n didStar kReg) reg op
      let forged' :=
        if (op.targetDid == didStar) && acc then some (op.authPayload, op.authProof) else none
      pure (encBool acc, reg', forged')
    else
      let (cid, commit) := (Decoder.pair Decoder.bits Decoder.bits).decode req.2
      match registryLookup reg didStar with
      | some old =>
          if !old.tombstoned && decide (old.ver < 2 + verCap n) then
            let newVer := old.ver + 1
            let msg := authMessage didStar cid newVer commit
            let tag := optATag inLen hmac n kReg msg
            let reg' := (applyRegistryOpCompact (optARegVerify inLen hmac n didStar kReg) reg
              (.update didStar cid newVer commit tag)).2
            pure (encPair encNat encBits (newVer, tag), reg', none)
          else pure ([], reg, none)
      | none => pure ([], reg, none)

/-- Once a forgery is recorded, `mapOptAStoppedHandler` returns `[]` with unchanged state. -/
theorem mapOptAStoppedHandler_of_forged (inLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (verCap : ℕ → ℕ) (n : ℕ) (didStar kReg : List Bool) (req : Bool × List Bool)
    (reg : RegistryState) {forged : Option (List Bool × List Bool)} (hf : forged.isSome = true) :
    mapOptAStoppedHandler inLen hmac verCap n didStar kReg req (reg, forged) =
      pure ([], reg, forged) := by
  simp [mapOptAStoppedHandler, hf]

/-- Action of `mapOptAStoppedHandler` on a write query `(true, arg)` before forgery. -/
theorem mapOptAStoppedHandler_true_none (inLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (verCap : ℕ → ℕ) (n : ℕ) (didStar kReg arg : List Bool) (reg : RegistryState) :
    mapOptAStoppedHandler inLen hmac verCap n didStar kReg (true, arg) (reg, none) =
      let op := decodeRegistryOp arg
      let (acc, reg') := applyRegistryOpCompact (optARegVerify inLen hmac n didStar kReg) reg op
      let forged' :=
        if (op.targetDid == didStar) && acc then some (op.authPayload, op.authProof) else none
      pure (encBool acc, reg', forged') := rfl

/-- Action of `mapOptAStoppedHandler` on an update query `(false, arg)` before forgery. -/
theorem mapOptAStoppedHandler_false_none (inLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (verCap : ℕ → ℕ) (n : ℕ) (didStar kReg arg : List Bool) (reg : RegistryState) :
    mapOptAStoppedHandler inLen hmac verCap n didStar kReg (false, arg) (reg, none) =
      let (cid, commit) := (Decoder.pair Decoder.bits Decoder.bits).decode arg
      match registryLookup reg didStar with
      | some old =>
          if !old.tombstoned && decide (old.ver < 2 + verCap n) then
            let newVer := old.ver + 1
            let msg := authMessage didStar cid newVer commit
            let tag := optATag inLen hmac n kReg msg
            let reg' := (applyRegistryOpCompact (optARegVerify inLen hmac n didStar kReg) reg
              (.update didStar cid newVer commit tag)).2
            pure (encPair encNat encBits (newVer, tag), reg', none)
          else pure ([], reg, none)
      | none => pure ([], reg, none) := rfl

/-- Open handler for `mapOptAToArgonInverter`. -/
@[expose] noncomputable def mapOptAMonitorHandler
    (inLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (verCap : ℕ → ℕ) (n : ℕ) (salt : List Bool) (params : Argon2Params)
    (targetKey didStar kReg : List Bool) (req : (Bool ⊕ Bool) × List Bool) :
    StateT ((Option (List Bool) × KdfCache) × MapState) (WordOracleComp Unit) (List Bool) :=
  fun ⟨⟨found, cH⟩, st⟩ =>
    match req.1 with
    | Sum.inl false =>
        (fun v =>
          let decoded := decArgonQuery.decode req.2
          let hit := (encArgonQuery (decoded.1, salt, params) == req.2) && (v == targetKey)
          let found' := if hit then some decoded.1 else found
          (v, ((found', cH), st))) <$> (List.take n <$> ProbOracleComp.query ((), req.2))
    | Sum.inl true =>
        ProbOracleComp.sample
          ((fun r => (r.1, ((found, r.2), st))) <$>
            memoize (fun _ => BitString.sampleList n) req.2 cH)
    | Sum.inr ch =>
        ProbOracleComp.sample
          ((fun r => (r.1, ((found, cH), r.2))) <$>
            mapOptAStoppedHandler inLen hmac verCap n didStar kReg (ch, req.2) st)

/-- Explicit Argon2id one-wayness inverter `I_A` extracted from an Option A adversary. -/
@[expose] noncomputable def mapOptAToArgonInverter
    (inLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (verCap : ℕ → ℕ) (saltLookup : ℕ → List Bool) (paramsLookup : ℕ → Argon2Params)
    (ctxDid normId initCid initCommit : ℕ → List Bool)
    (A : MapDAdversary) : ArgonInverter :=
  fun n targetKey => do
    let kIdx ← ProbOracleComp.sample (BitString.sampleList n)
    let kReg ← ProbOracleComp.sample (BitString.sampleList n)
    let did := didFromKey inLen hmac ctxDid normId n kIdx
    let m₁ := authMessage did (initCid n) 1 (initCommit n)
    let initTag := optATag inLen hmac n kReg m₁
    let view := encOptAView (did, initCid n, initCommit n, initTag)
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (mapOptAMonitorHandler inLen hmac verCap n (saltLookup n) (paramsLookup n)
          targetKey did kReg))
      (A n view)).run ((none, []), (mapOptAInitReg did (initCid n) (initCommit n), none))
    return out.2.1.1.getD []

/-- Expansion of `mapOptAToArgonInverter` into key sampling and monitored adversary execution. -/
theorem mapOptAToArgonInverter_eq (inLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (verCap : ℕ → ℕ) (saltLookup : ℕ → List Bool) (paramsLookup : ℕ → Argon2Params)
    (ctxDid normId initCid initCommit : ℕ → List Bool) (A : MapDAdversary)
    (n : ℕ) (targetKey : List Bool) :
    mapOptAToArgonInverter inLen hmac verCap saltLookup paramsLookup
        ctxDid normId initCid initCommit A n targetKey = do
      let kIdx ← ProbOracleComp.sample (BitString.sampleList n)
      let kReg ← ProbOracleComp.sample (BitString.sampleList n)
      let did := didFromKey inLen hmac ctxDid normId n kIdx
      let m₁ := authMessage did (initCid n) 1 (initCommit n)
      let initTag := optATag inLen hmac n kReg m₁
      let view := encOptAView (did, initCid n, initCommit n, initTag)
      let out ← (OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (mapOptAMonitorHandler inLen hmac verCap n (saltLookup n) (paramsLookup n)
            targetKey did kReg))
        (A n view)).run ((none, []), (mapOptAInitReg did (initCid n) (initCommit n), none))
      return out.2.1.1.getD [] := rfl

/-- Structural admissibility check for an adversarial write `op` targeting `didStar` in Option A:
must be an `update` (on a non-tombstoned record) or `delete` with strictly increasing version and
payload strictly shorter than `inLen n`. -/
@[expose] def optAIsStructValidWrite (inLen : ℕ) (didStar : List Bool)
    (reg : RegistryState) (op : RegistryOp) : Bool :=
  (op.targetDid == didStar) &&
  decide (op.authPayload.length < inLen) &&
  match registryLookup reg didStar with
  | none => false
  | some old =>
      match op with
      | .create _ _ _ _ _ => false
      | .update _ _ ver _ _ => !old.tombstoned && decide (old.ver < ver)
      | .delete _ ver _ _ => decide (old.ver < ver)

/-- Expansion of `optAIsStructValidWrite` in terms of target DID, payload length, and lookup. -/
theorem optAIsStructValidWrite_eq (inLen : ℕ) (didStar : List Bool)
    (reg : RegistryState) (op : RegistryOp) :
    optAIsStructValidWrite inLen didStar reg op =
      ((op.targetDid == didStar) && decide (op.authPayload.length < inLen) &&
        match registryLookup reg didStar with
        | none => false
        | some old =>
            match op with
            | .create _ _ _ _ _ => false
            | .update _ _ ver _ _ => !old.tombstoned && decide (old.ver < ver)
            | .delete _ ver _ _ => decide (old.ver < ver)) := rfl

/-! ### Polynomial-Time Helpers for Option A Primitives -/

private lemma computableInPolyTime_payloadTargetDid {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → List Bool} (hf : ComputableInPolyTime f encIn encBits) :
    ComputableInPolyTime (fun x => payloadTargetDid (f x)) encIn encBits := by
  have hd := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime
  have hstep := (ComputableInPolyTime.fst _ _).comp (hd.comp ((ComputableInPolyTime.snd _ _).comp
    (hd.comp hf)))
  exact hstep.of_enc_eq fun _ => rfl

private lemma computableInPolyTime_optATag {γ : Type} {encIn : γ ↪ List Bool}
    {inLen : ℕ → ℕ} {hmac : List Bool → List Bool → List Bool}
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (hhmac : ComputableInPolyTime (fun p : List Bool × List Bool => hmac p.1 p.2)
      (encPair encBits encBits) encBits)
    {hnf : γ → ℕ} {hkf hpf : γ → List Bool}
    (hn : ComputableInPolyTime hnf encIn encUnary)
    (hk : ComputableInPolyTime hkf encIn encBits)
    (hp : ComputableInPolyTime hpf encIn encBits) :
    ComputableInPolyTime (fun x => optATag inLen hmac (hnf x) (hkf x) (hpf x)) encIn encBits := by
  have hL := hinLen.comp hn
  have hlt := ComputableInDegree.natLt.computableInPolyTime.comp
    ((ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.length_bits.comp hp)).prod
      (ComputableInPolyTime.unary_to_binary.comp hL))
  have hpad := computableInPolyTime_optAPad hL hp
  have hprf := computableInPolyTime_prfOracle_comp hhmac hL hk hpad
  exact (ComputableInPolyTime.ite' hlt hprf (.const [])).of_enc_eq fun x => by
    simp [optATag]

private lemma computableInPolyTime_optARegVerify {γ : Type} {encIn : γ ↪ List Bool}
    {inLen : ℕ → ℕ} {hmac : List Bool → List Bool → List Bool}
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (hhmac : ComputableInPolyTime (fun p : List Bool × List Bool => hmac p.1 p.2)
      (encPair encBits encBits) encBits)
    {hnf : γ → ℕ} {hdid hk hpk hpay hauth : γ → List Bool}
    (hn : ComputableInPolyTime hnf encIn encUnary)
    (hDid : ComputableInPolyTime hdid encIn encBits)
    (hK : ComputableInPolyTime hk encIn encBits)
    (hPay : ComputableInPolyTime hpay encIn encBits)
    (hAuth : ComputableInPolyTime hauth encIn encBits) :
    ComputableInPolyTime
      (fun x => optARegVerify inLen hmac (hnf x) (hdid x) (hk x) (hpk x) (hpay x) (hauth x))
      encIn encBool := by
  have hL := hinLen.comp hn
  have hcond := ComputableInPolyTime.beq (computableInPolyTime_payloadTargetDid hPay) hDid
  have hlt := ComputableInDegree.natLt.computableInPolyTime.comp
    ((ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.length_bits.comp hPay)).prod
      (ComputableInPolyTime.unary_to_binary.comp hL))
  have hpad := computableInPolyTime_optAPad hL hPay
  have hprf := computableInPolyTime_prfOracle_comp hhmac hL hK hpad
  have hver := hlt.bool_and' (ComputableInPolyTime.beq hprf hAuth)
  exact (ComputableInPolyTime.ite' hcond hver (.const true)).of_enc_eq fun x => by
    simp [optARegVerify, optAVerify]

private lemma computableInPolyTime_applyDecodedOp_optA {γ : Type} {encIn : γ ↪ List Bool}
    {inLen : ℕ → ℕ} {hmac : List Bool → List Bool → List Bool}
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (hhmac : ComputableInPolyTime (fun p : List Bool × List Bool => hmac p.1 p.2)
      (encPair encBits encBits) encBits)
    {hnf : γ → ℕ} {hdid hk : γ → List Bool} {hreg : γ → RegistryState} {harg : γ → List Bool}
    (hn : ComputableInPolyTime hnf encIn encUnary)
    (hDid : ComputableInPolyTime hdid encIn encBits)
    (hK : ComputableInPolyTime hk encIn encBits)
    (hReg : ComputableInPolyTime hreg encIn encRegistryState)
    (hArg : ComputableInPolyTime harg encIn encBits) :
    ComputableInPolyTime
      (fun x => applyRegistryOpCompact
        (optARegVerify inLen hmac (hnf x) (hdid x) (hk x)) (hreg x) (decodeRegistryOp (harg x)))
      encIn (encPair encBool encRegistryState) :=
  computableInPolyTime_applyDecodedOp
    (verify := fun x pk msg auth => optARegVerify inLen hmac (hnf x) (hdid x) (hk x) pk msg auth)
    (fun {pk msg auth} _hpk hmsg hauth =>
      computableInPolyTime_optARegVerify hinLen hhmac
        (hnf := hnf) (hdid := hdid) (hk := hk) (hpk := pk) (hpay := msg) (hauth := auth)
        hn hDid hK hmsg hauth)
    hReg hArg

/-- `optAIsStructValidWrite` on a decoded registry operation is uniformly computable in polynomial
time. -/
theorem computableInPolyTime_optAIsStructValidWrite {γ : Type} {encIn : γ ↪ List Bool}
    {hL : γ → ℕ} {hdid : γ → List Bool} {hreg : γ → RegistryState} {harg : γ → List Bool}
    (hLc : ComputableInPolyTime hL encIn encUnary)
    (hDid : ComputableInPolyTime hdid encIn encBits)
    (hReg : ComputableInPolyTime hreg encIn encRegistryState)
    (hArg : ComputableInPolyTime harg encIn encBits) :
    ComputableInPolyTime
      (fun x => optAIsStructValidWrite (hL x) (hdid x) (hreg x) (decodeRegistryOp (harg x)))
      encIn encBool := by
  have hdec := decRegistryOpTuple.computableInPolyTime.comp hArg
  have htag := (ComputableInPolyTime.fst _ _).comp hdec
  have hver := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hdec)))
  obtain ⟨htarget, hpay, _⟩ := computableInPolyTime_decodedOpMeta hArg
  have hlook := computableInPolyTime_registryLookup hReg hDid
  let defaultRec : RegistryRecord := RegistryRecord.mk [] 0 [] [] [] false none
  have hold := ComputableInPolyTime.optionGetDWithInput hlook (.const defaultRec)
  have hisSome := ComputableInPolyTime.optionIsSome hlook
  obtain ⟨_, hfver, _, _, _, hftomb, _⟩ := computableInPolyTime_registryRecord_fields
  have htEq := ComputableInPolyTime.beq htarget hDid
  have hltLen := ComputableInDegree.natLt.computableInPolyTime.comp
    ((ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.length_bits.comp hpay)).prod
      (ComputableInPolyTime.unary_to_binary.comp hLc))
  have hltVer := ComputableInDegree.natLt.computableInPolyTime.comp ((hfver.comp hold).prod hver)
  have hisCreate := ComputableInPolyTime.beq htag (.const 0)
  have hisUpdate := ComputableInPolyTime.beq htag (.const 1)
  have hnotTomb := ComputableInPolyTime.bool_not.comp (hftomb.comp hold)
  have hopOk := ComputableInPolyTime.ite' hisCreate (.const false)
    (ComputableInPolyTime.ite' hisUpdate (hnotTomb.bool_and' hltVer) hltVer)
  have hrecOk := ComputableInPolyTime.ite' hisSome hopOk (.const false)
  refine ((htEq.bool_and' hltLen).bool_and' hrecOk).of_enc_eq fun x => ?_
  apply congrArg encBool
  have hpure : ∀ (t : ℕ × List Bool × List Bool × ℕ × List Bool × List Bool ×
      List Bool × Option (List Bool)),
      let op :=
        if t.1 == 0 then
          RegistryOp.create t.2.1 t.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2.1
        else if t.1 == 1 then
          RegistryOp.update t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.2.1
        else
          RegistryOp.delete t.2.1 t.2.2.2.1 t.2.2.2.2.2.2.2 t.2.2.2.2.2.2.1
      (((op.targetDid == hdid x) && decide (op.authPayload.length < hL x)) &&
        if (registryLookup (hreg x) (hdid x)).isSome then
          if t.1 == 0 then false
          else if t.1 == 1 then
            !((registryLookup (hreg x) (hdid x)).getD defaultRec).tombstoned &&
              decide (((registryLookup (hreg x) (hdid x)).getD defaultRec).ver < t.2.2.2.1)
          else decide (((registryLookup (hreg x) (hdid x)).getD defaultRec).ver < t.2.2.2.1)
        else false) =
      optAIsStructValidWrite (hL x) (hdid x) (hreg x) op := by
    intro t
    rcases t with ⟨tag, d0, c0, v0, m0, p0, a0, rd0⟩
    dsimp only [optAIsStructValidWrite]
    cases hl : registryLookup (hreg x) (hdid x) with
    | none => simp
    | some old =>
        dsimp only
        by_cases h0 : (tag == 0) = true
        · simp [h0]
        · have h0F : (tag == 0) = false := Bool.eq_false_iff.mpr h0
          by_cases h1 : (tag == 1) = true
          · simp [h0F, h1]
          · have h1F : (tag == 1) = false := Bool.eq_false_iff.mpr h1
            simp [h0F, h1F]
  exact (hpure (decRegistryOpTuple.decode (harg x))).symm

private lemma length_encMState_optA (found : Option (List Bool)) (cH : KdfCache) :
    (encPair (encOption encBits) (encMemoCache encBits encBits) (found, cH)).length =
      2 * (encOption encBits found).length + 1 + (encMemoCache encBits encBits cH).length :=
  length_encPair (found, cH)

/-! ### Strict Uniform Oracle-PPT Certificates for Option A Reductions -/

private theorem isOraclePPTOn_mapOptAMonitorHandler
    {inLen verCap : ℕ → ℕ} {hmac : List Bool → List Bool → List Bool}
    {saltLookup : ℕ → List Bool} {paramsLookup : ℕ → Argon2Params}
    {ctxDid normId : ℕ → List Bool}
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (hverCap : ComputableInPolyTime verCap encUnary encUnary)
    (hhmac : ComputableInPolyTime (fun p : List Bool × List Bool => hmac p.1 p.2)
      (encPair encBits encBits) encBits)
    (hsalt : ComputableInPolyTime saltLookup encUnary encBits)
    (hparams : ComputableInPolyTime paramsLookup encUnary encArgon2Params)
    (hctx : ComputableInPolyTime ctxDid encUnary encBits)
    (hnorm : ComputableInPolyTime normId encUnary encBits) :
    let E0 := encPair encUnary encBits
    let E1 := encPair E0 encBits
    let Caller := ((ℕ × List Bool) × List Bool) × List Bool
    let encCaller : Caller ↪ List Bool := encPair E1 encBits
    let MState := Option (List Bool) × KdfCache
    let encMState : MState ↪ List Bool :=
      encPair (encOption encBits) (encMemoCache encBits encBits)
    let State := MState × MapState
    let encState : State ↪ List Bool := encPair encMState encMapState
    IsOraclePPTOn (Operation := Unit)
      (encHandlerCall encCaller (encSum encBool encBool) encState)
      (encPair encBits encState)
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State =>
        mapOptAMonitorHandler inLen hmac verCap p.1.1.1.1
          (saltLookup p.1.1.1.1) (paramsLookup p.1.1.1.1) p.1.1.1.2
          (didFromKey inLen hmac ctxDid normId p.1.1.1.1 p.1.1.2) p.1.2 p.2.1 p.2.2) := by
  intro E0 E1 Caller encCaller MState encMState State encState
  let ECall := encHandlerCall encCaller (encSum encBool encBool) encState
  have hcall_c : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State => p.1) ECall encCaller :=
    ComputableInPolyTime.fst _ _
  have hcall_e1 : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State => p.1.1) ECall E1 :=
    (ComputableInPolyTime.fst _ _).comp hcall_c
  have hcall_e0 : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State => p.1.1.1) ECall E0 :=
    (ComputableInPolyTime.fst _ _).comp hcall_e1
  have hcall_n : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State => p.1.1.1.1) ECall encUnary :=
    (ComputableInPolyTime.fst _ _).comp hcall_e0
  have hcall_t : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State => p.1.1.1.2) ECall encBits :=
    (ComputableInPolyTime.snd _ _).comp hcall_e0
  have hcall_kIdx : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State => p.1.1.2) ECall encBits :=
    (ComputableInPolyTime.snd _ _).comp hcall_e1
  have hcall_kReg : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State => p.1.2) ECall encBits :=
    (ComputableInPolyTime.snd _ _).comp hcall_c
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
  have hcall_did : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State =>
        didFromKey inLen hmac ctxDid normId p.1.1.1.1 p.1.1.2) ECall encBits :=
    computableInPolyTime_prfOracle_comp hhmac (hinLen.comp hcall_n) hcall_kIdx
      (((hctx.comp hcall_n).prod (hnorm.comp hcall_n)).of_enc_eq fun _ => rfl)
  have hisLeft : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State => p.2.1.1.isLeft) ECall encBool :=
    (ComputableInPolyTime.sumElim (encA := encBool) (encB := encBool) (encC := encBool)
      (.const true) (.const false)).comp hcall_op |>.of_enc_eq fun p => by
        rcases p with ⟨_, ⟨op, _⟩, _⟩; cases op <;> rfl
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
            (encArgonQuery (decoded.1, saltLookup p.1.1.1.1, paramsLookup p.1.1.1.1) == p.2.1.2) &&
            (v == p.1.1.1.2)
          let found' := if hit then some decoded.1 else p.2.2.1.1
          (v, ((found', p.2.2.1.2), p.2.2.2))) <$>
          (List.take p.1.1.1.1 <$> ProbOracleComp.query ((), p.2.1.2))) := by
    have hq : IsOraclePPTOn ECall encBits
        (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State =>
          List.take p.1.1.1.1 <$> ProbOracleComp.query ((), p.2.1.2)) :=
      IsOraclePPTOn.query_take () hcall_arg hcall_n
    have hf1 := ComputableInPolyTime.fst ECall encBits
    have hv := ComputableInPolyTime.snd ECall encBits
    have hdec := (ComputableInPolyTime.fst _ _).comp
      (decArgonQuery.computableInPolyTime.comp (hcall_arg.comp hf1))
    have hreenc : ComputableInPolyTime
        (fun pv : (Caller × ((Bool ⊕ Bool) × List Bool) × State) × List Bool =>
          encArgonQuery ((decArgonQuery.decode pv.1.2.1.2).1,
            saltLookup pv.1.1.1.1.1, paramsLookup pv.1.1.1.1.1))
        (encPair ECall encBits) encBits :=
      (hdec.prod ((hsalt.comp (hcall_n.comp hf1)).prod
        (hparams.comp (hcall_n.comp hf1)))).of_enc_eq fun _ => rfl
    have hhit := (ComputableInPolyTime.beq hreenc (hcall_arg.comp hf1)).bool_and'
      (ComputableInPolyTime.beq hv (hcall_t.comp hf1))
    have hpost : ComputableInPolyTime
        (fun pv : (Caller × ((Bool ⊕ Bool) × List Bool) × State) × List Bool =>
          let decoded := decArgonQuery.decode pv.1.2.1.2
          let hit :=
            (encArgonQuery (decoded.1, saltLookup pv.1.1.1.1.1, paramsLookup pv.1.1.1.1.1) ==
              pv.1.2.1.2) && (pv.2 == pv.1.1.1.1.2)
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
            memoize (fun _ => BitString.sampleList p.1.1.1.1) p.2.1.2 p.2.2.1.2)) := by
    have hm : IsPPTOn ECall (encPair encBits (encMemoCache encBits encBits))
        (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State =>
          memoize (fun _ => BitString.sampleList p.1.1.1.1) p.2.1.2 p.2.2.1.2) :=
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
        let did := didFromKey inLen hmac ctxDid normId p.1.1.1.1 p.1.1.2
        let op := decodeRegistryOp p.2.1.2
        let res := applyRegistryOpCompact (optARegVerify inLen hmac p.1.1.1.1 did p.1.2)
          p.2.2.2.1 op
        let forged' :=
          if (op.targetDid == did) && res.1 then some (op.authPayload, op.authProof) else none
        pure (encBool res.1, (p.2.2.1, res.2, forged'))) := by
    have happ := computableInPolyTime_applyDecodedOp_optA hinLen hhmac
      hcall_n hcall_did hcall_kReg hcall_reg hcall_arg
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
          encBool (applyRegistryOpCompact
            (optARegVerify inLen hmac p.1.1.1.1
              (didFromKey inLen hmac ctxDid normId p.1.1.1.1 p.1.1.2) p.1.2)
            p.2.2.2.1 (decodeRegistryOp p.2.1.2)).1)
        ECall encBits := hacc.of_enc_eq fun _ => rfl
    exact (hreply.prod (hcall_mSt.prod (hreg'.prod hforg'))).isPPTOn.isOraclePPTOn
      (Operation := Unit)
  have hUpdBranch : IsOraclePPTOn (Operation := Unit) ECall (encPair encBits encState)
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State =>
        let did := didFromKey inLen hmac ctxDid normId p.1.1.1.1 p.1.1.2
        let (cid, commit) := (Decoder.pair Decoder.bits Decoder.bits).decode p.2.1.2
        match registryLookup p.2.2.2.1 did with
        | some old =>
            if !old.tombstoned && decide (old.ver < 2 + verCap p.1.1.1.1) then
              let newVer := old.ver + 1
              let msg := authMessage did cid newVer commit
              let tag := optATag inLen hmac p.1.1.1.1 p.1.2 msg
              let reg' := (applyRegistryOpCompact
                (optARegVerify inLen hmac p.1.1.1.1 did p.1.2) p.2.2.2.1
                (.update did cid newVer commit tag)).2
              pure (encPair encNat encBits (newVer, tag), (p.2.2.1, reg', none))
            else pure ([], (p.2.2.1, p.2.2.2.1, none))
        | none => pure ([], (p.2.2.1, p.2.2.2.1, none))) := by
    have hdec := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime.comp hcall_arg
    have hcid := (ComputableInPolyTime.fst _ _).comp hdec
    have hcom := (ComputableInPolyTime.snd _ _).comp hdec
    have hlook := computableInPolyTime_registryLookup hcall_reg hcall_did
    let defaultRec : RegistryRecord := RegistryRecord.mk [] 0 [] [] [] false none
    have hold := ComputableInPolyTime.optionGetDWithInput hlook (.const defaultRec)
    have hisSome := ComputableInPolyTime.optionIsSome hlook
    obtain ⟨_, hfver, _, hfpk, _, hftomb, _⟩ := computableInPolyTime_registryRecord_fields
    have hcapBin : ComputableInPolyTime
        (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State => 2 + verCap p.1.1.1.1)
        ECall encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.const 2).prod (hverCap.comp hcall_n)))
    have hguard := (hisSome.bool_and'
      (ComputableInPolyTime.bool_not.comp (hftomb.comp hold))).bool_and'
      (ComputableInDegree.natLt.computableInPolyTime.comp ((hfver.comp hold).prod hcapBin))
    have hnewVer := ComputableInDegree.natSucc.computableInPolyTime.comp (hfver.comp hold)
    have hmsg := computableInPolyTime_authMessage hcall_did hcid hnewVer hcom
    have htag := computableInPolyTime_optATag hinLen hhmac hcall_n hcall_kReg hmsg
    have hreply : ComputableInPolyTime
        (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State =>
          let did := didFromKey inLen hmac ctxDid normId p.1.1.1.1 p.1.1.2
          let old := (registryLookup p.2.2.2.1 did).getD defaultRec
          let cc := (Decoder.pair Decoder.bits Decoder.bits).decode p.2.1.2
          encPair encNat encBits (old.ver + 1,
            optATag inLen hmac p.1.1.1.1 p.1.2 (authMessage did cc.1 (old.ver + 1) cc.2)))
        ECall encBits := (hnewVer.prod htag).of_enc_eq fun _ => rfl
    have hupdRec := computableInPolyTime_mkRegistryRecord hcid hnewVer hcom (hfpk.comp hold)
      htag (.const false) (.const none)
    have hupdLt :=
      ComputableInDegree.natLt.computableInPolyTime.comp ((hfver.comp hold).prod hnewVer)
    have hupdOk :=
      ((hisSome.bool_and' (ComputableInPolyTime.bool_not.comp (hftomb.comp hold))).bool_and'
        hupdLt).bool_and'
      (computableInPolyTime_optARegVerify hinLen hhmac hcall_n hcall_did hcall_kReg
        (hpk := fun p => (registryLookup p.2.2.2.1
          (didFromKey inLen hmac ctxDid normId p.1.1.1.1 p.1.1.2) |>.getD defaultRec).pkOwner)
        hmsg htag)
    have hreg' := ComputableInPolyTime.ite' hupdOk
      (computableInPolyTime_registryReplace hcall_reg hcall_did hupdRec) hcall_reg
    have hnoneEC : ComputableInPolyTime
        (fun _ : Caller × ((Bool ⊕ Bool) × List Bool) × State =>
          (none : Option (List Bool × List Bool)))
        ECall (encOption (encPair encBits encBits)) := .const none
    have hActive := ComputableInPolyTime.ite' hguard
      (hreply.prod (hcall_mSt.prod (hreg'.prod hnoneEC)))
      ((ComputableInPolyTime.const []).prod (hcall_mSt.prod (hcall_reg.prod hnoneEC)))
    refine (hActive.isPPTOn.isOraclePPTOn (Operation := Unit)).congr fun p _ _ _ => ?_
    cases hl : registryLookup p.2.2.2.1
        (didFromKey inLen hmac ctxDid normId p.1.1.1.1 p.1.1.2) with
    | none => simp [hl]
    | some old =>
        by_cases hok : (!old.tombstoned && decide (old.ver < 2 + verCap p.1.1.1.1)) = true
        · have hok' := hok
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok'
          rcases hok' with ⟨ht, hlt⟩
          by_cases hv : optARegVerify inLen hmac p.1.1.1.1
              (didFromKey inLen hmac ctxDid normId p.1.1.1.1 p.1.1.2) p.1.2 old.pkOwner
              (authMessage (didFromKey inLen hmac ctxDid normId p.1.1.1.1 p.1.1.2)
                ((Decoder.pair Decoder.bits Decoder.bits).decode p.2.1.2).1 (old.ver + 1)
                ((Decoder.pair Decoder.bits Decoder.bits).decode p.2.1.2).2)
              (optATag inLen hmac p.1.1.1.1 p.1.2
                (authMessage (didFromKey inLen hmac ctxDid normId p.1.1.1.1 p.1.1.2)
                  ((Decoder.pair Decoder.bits Decoder.bits).decode p.2.1.2).1 (old.ver + 1)
                  ((Decoder.pair Decoder.bits Decoder.bits).decode p.2.1.2).2)) = true
          · simp [hl, ht, hlt, applyRegistryOpCompact_update, hv]
          · simp [hl, ht, hlt, applyRegistryOpCompact_update, hv]
        · simp [hl, Bool.eq_false_iff.mpr hok]
  have hRegBranch := IsOraclePPTOn.cond (ComputableInPolyTime.optionIsSome hcall_forg)
    hForgedBranch (IsOraclePPTOn.cond hregCh hWriteBranch hUpdBranch)
  have hKdfBranch := IsOraclePPTOn.cond hkdfCh hHkdfBranch hArgonBranch
  refine (IsOraclePPTOn.cond hisLeft hKdfBranch hRegBranch).congr fun p _ _ _ => ?_
  rcases p with ⟨c, ⟨op, arg⟩, ⟨⟨found, cH⟩, ⟨reg, forged⟩⟩⟩
  cases op with
  | inl b => cases b <;> simp [mapOptAMonitorHandler]
  | inr b =>
      cases forged with
      | some f => cases b <;> simp [mapOptAMonitorHandler, mapOptAStoppedHandler]
      | none =>
          cases b with
          | true => simp [mapOptAMonitorHandler, mapOptAStoppedHandler]
          | false =>
              simp only [Sum.isLeft_inr, Bool.false_eq_true, ↓reduceIte, Option.isSome_none,
                Sum.elim_inr, id_eq, mapOptAMonitorHandler, mapOptAStoppedHandler]
              cases registryLookup reg (didFromKey inLen hmac ctxDid normId c.1.1.1 c.1.2) with
              | none => simp
              | some old =>
                  dsimp only
                  split_ifs <;> simp

/-- `mapOptAToArgonInverter` preserves strict uniform oracle-PPT admissibility (`IsOraclePPT`). -/
theorem isOraclePPT_mapOptAToArgonInverter
    {inLen verCap : ℕ → ℕ} {hmac : List Bool → List Bool → List Bool}
    {saltLookup : ℕ → List Bool} {paramsLookup : ℕ → Argon2Params}
    {ctxDid normId initCid initCommit : ℕ → List Bool}
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (hverCap : ComputableInPolyTime verCap encUnary encUnary)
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
      (mapOptAToArgonInverter inLen hmac verCap saltLookup paramsLookup
        ctxDid normId initCid initCommit A) := by
  let E0 := encPair encUnary encBits
  let E1 := encPair E0 encBits
  let Caller := ((ℕ × List Bool) × List Bool) × List Bool
  let encCaller : Caller ↪ List Bool := encPair E1 encBits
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
  have hcn : ComputableInPolyTime (fun c : Caller => c.1.1.1) encCaller encUnary :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hckIdx : ComputableInPolyTime (fun c : Caller => c.1.2) encCaller encBits :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hckReg : ComputableInPolyTime (fun c : Caller => c.2) encCaller encBits :=
    ComputableInPolyTime.snd _ _
  have hcdid : ComputableInPolyTime
      (fun c : Caller => didFromKey inLen hmac ctxDid normId c.1.1.1 c.1.2) encCaller encBits :=
    computableInPolyTime_prfOracle_comp hhmac (hinLen.comp hcn) hckIdx
      (((hctx.comp hcn).prod (hnorm.comp hcn)).of_enc_eq fun _ => rfl)
  have hcm1 := computableInPolyTime_authMessage hcdid (hinitCid.comp hcn) (.const 1)
    (hinitCommit.comp hcn)
  have hctag := computableInPolyTime_optATag hinLen hhmac hcn hckReg hcm1
  have hcview : ComputableInPolyTime
      (fun c : Caller => encOptAView
        (didFromKey inLen hmac ctxDid normId c.1.1.1 c.1.2, initCid c.1.1.1, initCommit c.1.1.1,
          optATag inLen hmac c.1.1.1 c.2 (authMessage
            (didFromKey inLen hmac ctxDid normId c.1.1.1 c.1.2)
            (initCid c.1.1.1) 1 (initCommit c.1.1.1))))
      encCaller encBits :=
    (hcdid.prod ((hinitCid.comp hcn).prod ((hinitCommit.comp hcn).prod hctag))).of_enc_eq
      fun _ => rfl
  have hprep : ComputableInPolyTime
      (fun c : Caller => (c.1.1.1, encOptAView
        (didFromKey inLen hmac ctxDid normId c.1.1.1 c.1.2, initCid c.1.1.1, initCommit c.1.1.1,
          optATag inLen hmac c.1.1.1 c.2 (authMessage
            (didFromKey inLen hmac ctxDid normId c.1.1.1 c.1.2)
            (initCid c.1.1.1) 1 (initCommit c.1.1.1)))))
      encCaller (encPair encUnary encBits) := hcn.prod hcview
  have hinitSt : ComputableInPolyTime
      (fun c : Caller =>
        (((none : Option (List Bool)), ([] : KdfCache)),
          (mapOptAInitReg (didFromKey inLen hmac ctxDid normId c.1.1.1 c.1.2)
            (initCid c.1.1.1) (initCommit c.1.1.1),
            (none : Option (List Bool × List Bool)))))
      encCaller encState := by
    have hrec := computableInPolyTime_mkRegistryRecord (hinitCid.comp hcn) (.const 1)
      (hinitCommit.comp hcn) (.const []) (.const []) (.const false) (.const none)
    have hreg : ComputableInPolyTime
        (fun c : Caller =>
          mapOptAInitReg (didFromKey inLen hmac ctxDid normId c.1.1.1 c.1.2)
            (initCid c.1.1.1) (initCommit c.1.1.1))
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
  obtain ⟨ch, dh, hhmacBound⟩ := hhmac.polyBounded_length.exists_le
  let tagB (c : Caller) : ℕ := ch * (2 * c.2.length + inLen c.1.1.1 + 2) ^ dh
  let decP (wLen : ℕ) : ℕ := cd * (wLen + 1) ^ dd
  let resources (c : Caller) (w : List Bool) : ℕ :=
    80 * decP w.length + 32 * w.length + 16 * c.1.1.1 + 16 * (2 + verCap c.1.1.1) +
      16 * tagB c + 220
  have hresPoly : ComputableInPolyTime (fun p : Caller × List Bool => resources p.1 p.2)
      (encPair encCaller encBits) encUnary := by
    have hp1 : ComputableInPolyTime (fun p : Caller × List Bool => p.1)
        (encPair encCaller encBits) encCaller := ComputableInPolyTime.fst _ _
    have hpn : ComputableInPolyTime (fun p : Caller × List Bool => p.1.1.1.1)
        (encPair encCaller encBits) encUnary := hcn.comp hp1
    have hpKRegL : ComputableInPolyTime (fun p : Caller × List Bool => p.1.2.length)
        (encPair encCaller encBits) encUnary :=
      (ComputableInPolyTime.length_bits.comp hckReg).comp hp1
    have hpInL : ComputableInPolyTime (fun p : Caller × List Bool => inLen p.1.1.1.1)
        (encPair encCaller encBits) encUnary := (hinLen.comp hcn).comp hp1
    have hpVerCap : ComputableInPolyTime (fun p : Caller × List Bool => verCap p.1.1.1.1)
        (encPair encCaller encBits) encUnary := (hverCap.comp hcn).comp hp1
    have hpWLen : ComputableInPolyTime (fun p : Caller × List Bool => p.2.length)
        (encPair encCaller encBits) encUnary :=
      ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd _ _)
    have htagB : ComputableInPolyTime (fun p : Caller × List Bool => tagB p.1)
        (encPair encCaller encBits) encUnary := by dsimp only [tagB]; polytime
    have hdecP : ComputableInPolyTime (fun p : Caller × List Bool => decP p.2.length)
        (encPair encCaller encBits) encUnary := by dsimp only [decP]; polytime
    dsimp only [resources]
    polytime
  have hrun : IsOraclePPTOn encCaller (encPair (encFinEnum Unit) encState)
      (fun c : Caller =>
        let did := didFromKey inLen hmac ctxDid normId c.1.1.1 c.1.2
        let m₁ := authMessage did (initCid c.1.1.1) 1 (initCommit c.1.1.1)
        let view := encOptAView (did, initCid c.1.1.1, initCommit c.1.1.1,
          optATag inLen hmac c.1.1.1 c.2 m₁)
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (mapOptAMonitorHandler inLen hmac verCap c.1.1.1
              (saltLookup c.1.1.1) (paramsLookup c.1.1.1) c.1.1.2 did c.2))
          (A c.1.1.1 view)).run
          ((none, []), (mapOptAInitReg did (initCid c.1.1.1) (initCommit c.1.1.1), none))) := by
    apply hA.run_interpret_preprocess_open
      (operationEncoding := encSum encBool encBool) (stateEncoding := encState)
      (handler := fun c =>
        mapOptAMonitorHandler inLen hmac verCap c.1.1.1
          (saltLookup c.1.1.1) (paramsLookup c.1.1.1) c.1.1.2
          (didFromKey inLen hmac ctxDid normId c.1.1.1 c.1.2) c.2)
      (prepare := fun c : Caller =>
        (c.1.1.1, encOptAView (didFromKey inLen hmac ctxDid normId c.1.1.1 c.1.2,
          initCid c.1.1.1, initCommit c.1.1.1,
          optATag inLen hmac c.1.1.1 c.2 (authMessage
            (didFromKey inLen hmac ctxDid normId c.1.1.1 c.1.2)
            (initCid c.1.1.1) 1 (initCommit c.1.1.1)))))
      (initial := fun c : Caller =>
        ((none, []),
          (mapOptAInitReg (didFromKey inLen hmac ctxDid normId c.1.1.1 c.1.2)
            (initCid c.1.1.1) (initCommit c.1.1.1), none)))
      (resources := resources)
      hprep (isOraclePPTOn_mapOptAMonitorHandler hinLen hverCap hhmac hsalt hparams hctx hnorm)
      hinitSt
      (fun c st => ∀ e ∈ st.1.2, e.2.length ≤ c.1.1.1)
      (fun _ _ h => nomatch h)
      hresPoly
    intro c req st hinv res hres
    rcases req with ⟨op, arg⟩
    rcases st with ⟨⟨found, cH⟩, ⟨reg, forged⟩⟩
    cases op with
    | inl b =>
        cases b with
        | false =>
            simp only [mapOptAMonitorHandler, OracleComp.mem_supportWith_map_iff] at hres
            obtain ⟨v, hv, rfl⟩ := hres
            obtain ⟨w, _, rfl⟩ := hv
            have hvl : (List.take c.1.1.1 w).length ≤ c.1.1.1 := List.length_take_le _ _
            set found' : Option (List Bool) :=
              if ((encArgonQuery ((decArgonQuery.decode arg).1, saltLookup c.1.1.1,
                    paramsLookup c.1.1.1) == arg) && (List.take c.1.1.1 w == c.1.1.2))
              then some (decArgonQuery.decode arg).1 else found
            have hoptL : (encOption encBits found').length ≤
                (encOption encBits found).length + arg.length + 1 := by
              dsimp only [found']
              by_cases hhit :
                  ((encArgonQuery ((decArgonQuery.decode arg).1, saltLookup c.1.1.1,
                    paramsLookup c.1.1.1) == arg) && (List.take c.1.1.1 w == c.1.1.2)) = true
              · simp only [hhit, ↓reduceIte, encOption_some, List.length_cons, encBits_apply]
                have heq : encArgonQuery ((decArgonQuery.decode arg).1,
                    saltLookup c.1.1.1, paramsLookup c.1.1.1) = arg := by
                  simp only [Bool.and_eq_true, beq_iff_eq] at hhit; exact hhit.1
                have hdecL : (decArgonQuery.decode arg).1.length ≤ arg.length := by
                  have hu := unframe_encPair_encBits (encPair encBits encArgon2Params)
                    (decArgonQuery.decode arg).1 (saltLookup c.1.1.1, paramsLookup c.1.1.1)
                  change unframe (encArgonQuery ((decArgonQuery.decode arg).1,
                    saltLookup c.1.1.1, paramsLookup c.1.1.1)) =
                    (decArgonQuery.decode arg).1 at hu
                  rw [heq] at hu; rw [← hu]; exact length_unframe_le arg
                omega
              · simp only [Bool.eq_false_iff.mpr hhit, Bool.false_eq_true, ↓reduceIte]; omega
            have hs1 : (encState ((found', cH), (reg, forged))).length =
                2 * (encMState (found', cH)).length + 1 + (encMapState (reg, forged)).length :=
              length_encPair ((found', cH), (reg, forged))
            have hs0 : (encState ((found, cH), (reg, forged))).length =
                2 * (encMState (found, cH)).length + 1 + (encMapState (reg, forged)).length :=
              length_encPair ((found, cH), (reg, forged))
            have hm1 := length_encMState_optA found' cH
            have hm0 := length_encMState_optA found cH
            dsimp only [resources, encMState] at *
            exact ⟨hinv, by omega, by omega⟩
        | true =>
            simp only [mapOptAMonitorHandler, ProbOracleComp.support_sample, ProbComp.eval_map,
              ProbComp.eval_memoize, BitString.eval_sampleList, PMF.mem_support_map_iff] at hres
            obtain ⟨r, hr, rfl⟩ := hres
            have hcall := memoize_call_size_le encBits encBits
              (fun _ => BitString.uniformList c.1.1.1) arg cH c.1.1.1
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
            have hm1 := length_encMState_optA found r.2
            have hm0 := length_encMState_optA found cH
            dsimp only [resources, encMState] at *
            exact ⟨hr2, by omega, by omega⟩
    | inr ch =>
        simp only [mapOptAMonitorHandler, ProbOracleComp.support_sample, ProbComp.eval_map,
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
          dsimp only; exact ⟨hinv, hsub.1, by omega⟩
        set did := didFromKey inLen hmac ctxDid normId c.1.1.1 c.1.2
        by_cases hforg : forged.isSome = true
        · simp only [mapOptAStoppedHandler, hforg, ↓reduceIte, ProbComp.eval_pure,
            PMF.mem_support_pure_iff] at hr
          subst hr; exact ⟨by simp, by dsimp only; omega⟩
        · have hforgF : forged.isSome = false := Bool.eq_false_iff.mpr hforg
          cases ch with
          | true =>
              simp only [mapOptAStoppedHandler, hforgF, Bool.false_eq_true, ↓reduceIte,
                ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
              subst hr; dsimp only
              have hdecL : (encRegistryOpTuple (decRegistryOpTuple.decode arg)).length ≤
                  decP arg.length := by simpa [decP, encBits_apply] using hdecBound arg
              set opD := decodeRegistryOp arg
              set app := applyRegistryOpCompact (optARegVerify inLen hmac c.1.1.1 did c.2) reg opD
              set forged' : Option (List Bool × List Bool) :=
                if (opD.targetDid == did) && app.1 then some (opD.authPayload, opD.authProof)
                else none
              refine ⟨by simp only [encBool_apply, List.length_singleton, resources]; omega, ?_⟩
              have hopt : (encOption (encPair encBits encBits) forged').length ≤
                  24 * decP arg.length + 40 := by
                dsimp only [forged']; split_ifs
                · simp only [encOption_some, List.length_cons, length_encPair, encBits_apply]
                  have hpayL : opD.authPayload.length ≤ 8 * decP arg.length + 16 :=
                    (length_decodedOp_authPayload_le arg).trans (by omega)
                  have hproofL : opD.authProof.length ≤ decP arg.length :=
                    (length_decodedOp_authProof_le arg).trans hdecL
                  omega
                · simp
              have hregL : (encRegistryState app.2).length ≤
                  (encRegistryState reg).length + 24 * decP arg.length + 30 :=
                (length_applyRegistryOpCompact_decode_le _ reg arg).trans (by omega)
              have hm1 : (encMapState (app.2, forged')).length =
                  2 * (encRegistryState app.2).length + 1 +
                  (encOption (encPair encBits encBits) forged').length :=
                length_encPair (app.2, forged')
              have hm0 : (encMapState (reg, forged)).length =
                  2 * (encRegistryState reg).length + 1 +
                  (encOption (encPair encBits encBits) forged).length :=
                length_encPair (reg, forged)
              dsimp only [resources]; omega
          | false =>
              have hfn : forged = none :=
                Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hforgF)
              subst hfn
              simp only [mapOptAStoppedHandler, hforgF, Bool.false_eq_true, ↓reduceIte] at hr
              cases hl : registryLookup reg did with
              | none =>
                  rw [hl] at hr; simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
                  subst hr; exact ⟨by simp, by dsimp only; omega⟩
              | some old =>
                  rw [hl] at hr; dsimp only at hr
                  by_cases hok : (!old.tombstoned && decide (old.ver < 2 + verCap c.1.1.1)) = true
                  · simp only [hok, ↓reduceIte, ProbComp.eval_pure,
                      PMF.mem_support_pure_iff] at hr
                    subst hr; dsimp only
                    have hlt : old.ver < 2 + verCap c.1.1.1 := by
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok; exact hok.2
                    have hnatLen : (encNat (old.ver + 1)).length ≤ 2 + verCap c.1.1.1 := by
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
                    set tag := optATag inLen hmac c.1.1.1 c.2 msg
                    have htagL : tag.length ≤ tagB c := by
                      dsimp only [tag, optATag, prfOracle, tagB]
                      split_ifs with hltm hpadm
                      · have hh := hhmacBound (c.2, optAPad (inLen c.1.1.1) msg)
                        simp only [length_encPair, encBits_apply, optAPad_length hltm] at hh
                        exact hh.trans (Nat.mul_le_mul_left ch (Nat.pow_le_pow_left (by omega) dh))
                      · simp
                      · simp
                    have hreplyL : (encPair encNat encBits (old.ver + 1, tag)).length ≤
                        2 * (2 + verCap c.1.1.1) + tagB c + 1 := by
                      rw [length_encPair]; simp only [encBits_apply]; omega
                    set reg' := (applyRegistryOpCompact
                      (optARegVerify inLen hmac c.1.1.1 did c.2) reg
                      (.update did cid (old.ver + 1) com tag)).2
                    have hregL : (encRegistryState reg').length ≤
                        (encRegistryState reg).length + 8 * arg.length +
                          4 * (2 + verCap c.1.1.1) + 4 * tagB c + 16 := by
                      dsimp only [reg']
                      rw [applyRegistryOpCompact_update, hl]; dsimp only
                      split_ifs
                      · dsimp only
                        have hrr := length_registryReplace_of_lookup_some reg hl
                          (RegistryRecord.mk cid (old.ver + 1) com old.pkOwner tag false none)
                        rw [length_encRegistryRecord, length_encRegistryRecord] at hrr
                        have hnone : (encOption encBits none).length = 0 := by simp
                        simp only [hnone] at hrr; omega
                      · dsimp only; omega
                    have hm1 : (encMapState (reg', none)).length =
                        2 * (encRegistryState reg').length + 1 := by
                      rw [length_encPair (reg', none)]; simp
                    have hm0 : (encMapState (reg, none)).length =
                        2 * (encRegistryState reg).length + 1 := by
                      rw [length_encPair (reg, none)]; simp
                    dsimp only [resources]; exact ⟨by omega, by omega⟩
                  · simp only [Bool.eq_false_iff.mpr hok, Bool.false_eq_true, ↓reduceIte,
                      ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
                    subst hr; exact ⟨by simp, by dsimp only; omega⟩
  have hpost : ComputableInPolyTime
      (fun out : Unit × (Option (List Bool) × KdfCache) × MapState => out.2.1.1.getD [])
      (encPair (encFinEnum Unit) encState) encBits :=
    ComputableInPolyTime.optionGetDWithInput
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.snd _ _)))
      (.const [])
  have hstep2 : IsOraclePPTOn encCaller encBits
      (fun c : Caller => do
        let did := didFromKey inLen hmac ctxDid normId c.1.1.1 c.1.2
        let m₁ := authMessage did (initCid c.1.1.1) 1 (initCommit c.1.1.1)
        let view := encOptAView (did, initCid c.1.1.1, initCommit c.1.1.1,
          optATag inLen hmac c.1.1.1 c.2 m₁)
        let out ← (OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (mapOptAMonitorHandler inLen hmac verCap c.1.1.1
              (saltLookup c.1.1.1) (paramsLookup c.1.1.1) c.1.1.2 did c.2))
          (A c.1.1.1 view)).run
          ((none, []), (mapOptAInitReg did (initCid c.1.1.1) (initCommit c.1.1.1), none))
        return out.2.1.1.getD []) :=
    (hrun.map hpost).congr fun _ _ _ _ => by simp [ProbOracleComp.runWith_map]
  exact (hsamp1.bind_with (hsamp2.bind_with hstep2)).isOraclePPT


end Papers.arxiv_2603_02690
