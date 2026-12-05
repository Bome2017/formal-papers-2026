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
public import Papers.arxiv_2603_02690.KDFDecoupling
public import Papers.arxiv_2603_02690.EnumerationResistance
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryComparison
import CslibFrontier.Computability.Probabilistic.Memoize
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Languages.Probabilistic.QueryCount
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime

/-!
# Mapping Integrity — Passphrase-Derived Owner Key (Theorem 2, Model D)

This module formalizes Theorem 2 (`thm:map`, `main.tex:670-712`) in the passphrase-derived
owner-key provisioning model (Model (D)), where the owner signing keypair
`(pk_owner, sk_owner) = detKeyGen(n, K_reg)` and discovery identifier
`DID* = HMAC(K_idx, ctx_did || Norm(I*))` are derived through VA-DAR's two-stage KDF pipeline
(`K_lookup = O_Argon(P, salt_lookup, params_lookup)`,
`K_idx = O_HKDF(K_lookup, "va-dar:discovery:index")`,
`K_reg = O_HKDF(K_lookup, "va-dar:registry:auth")`):

* **Explicit-coin signature scheme (`ExplicitCoinWordSignature`)**:
  Extends `WordSignatureScheme` with a uniform deterministic polynomial-time key derivation
  algorithm `detKeyGen : ℕ → List Bool → List Bool × List Bool` whose output distribution on
  uniform `n`-bit seeds equals `keyGen n`.
* **Model (D) game (`mapDGame`, `mapDAdvantage`)**:
  The adversary receives `(DID*, pk_owner*, initCid, initCommit, initSig)` and adaptive access to
  four oracle channels (`Bool ⊕ Bool`): `O_Argon`, `O_HKDF`, Honest Update on `DID*`, and
  Arbitrary Registry Write (`applyRegistryOp`).
* **Reductions & absorbing-game equivalence (`mapDToForger`, `mapDToArgonInverter`,
  `eval_runKdf_mapRHandler_eq_stopped`)**:
  Defines the explicit uniform strict oracle-PPT EUF-CMA forger `mapDToForger` (certified via
  `isOraclePPT_mapDToForger`) and the Argon2id inverter `mapDToArgonInverter`, and proves exact
  PMF equality between `mapRHandler` and the compact absorbing handler `mapRStoppedHandler`.
  The final Model (D) security theorems (`theorem_mapping_integrity_passphrase_derived`,
  `_minEntropy`, `_negligible`) live in `MappingIntegrityDerivedSecurity.lean`.

## Main definitions

* `Papers.arxiv_2603_02690.ExplicitCoinWordSignature`
* `Papers.arxiv_2603_02690.MapDAdversary`
* `Papers.arxiv_2603_02690.mapDGame`, `mapDAdvantage`
* `Papers.arxiv_2603_02690.mapDToForger`, `mapDToArgonInverter`

## Main results

* `Papers.arxiv_2603_02690.eval_runKdf_mapRHandler_eq_stopped`
* `Papers.arxiv_2603_02690.isOraclePPT_mapDToForger`
-/

public section

namespace Papers.arxiv_2603_02690

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Explicit-Coin Signature Scheme and Model (D) Game -/

/-- A `WordSignatureScheme` whose key generation admits an explicit uniform deterministic
polynomial-time seed-to-keypair derivation `detKeyGen`, capturing Model (D) of Theorem 2
(`main.tex:679`: `sk_owner` deterministically derived from passphrase-derived key material
`K_reg`). -/
structure ExplicitCoinWordSignature extends WordSignatureScheme where
  /-- Deterministic keypair derivation from security parameter `n` and `n`-bit seed `kReg`. -/
  detKeyGen : ℕ → List Bool → List Bool × List Bool
  /-- `detKeyGen` is uniformly computable in polynomial time. -/
  detKeyGen_polyTime : ComputableInPolyTime (fun p : ℕ × List Bool => detKeyGen p.1 p.2)
    (encPair encUnary encBits) (encPair encBits encBits)
  /-- On a uniform `n`-bit seed, `detKeyGen n` reproduces the exact key-generation law. -/
  eval_detKeyGen_eq_keyGen :
    ∀ n, (BitString.uniformList n).map (detKeyGen n) = ProbComp.eval (keyGen n)

/-- An adversary in `G_map` Model (D) has adaptive access to four oracle channels:
* `Sum.inl false` — `O_Argon` (memory-hard KDF random oracle),
* `Sum.inl true` — `O_HKDF` (domain-separation KDF random oracle),
* `Sum.inr false` — Honest Update Oracle on `DID*`,
* `Sum.inr true` — Arbitrary Registry Write Oracle (`applyRegistryOp`). -/
abbrev MapDAdversary := ℕ → List Bool → WordOracleComp (Bool ⊕ Bool) Unit

/-- Keyed discovery identifier `DID* = HMAC(K_idx, ctx_did || Norm(I*))` computed via `prfOracle`
(Eq. `eq:did`, `main.tex:335-339`). -/
@[expose] def didFromKey (inLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (ctxDid normId : ℕ → List Bool) (n : ℕ) (kIdx : List Bool) : List Bool :=
  prfOracle hmac (inLen n) kIdx (didInput ctxDid normId n)

/-- `didFromKey` evaluates `prfOracle hmac (inLen n) kIdx (didInput ctxDid normId n)`. -/
theorem didFromKey_eq (inLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (ctxDid normId : ℕ → List Bool) (n : ℕ) (kIdx : List Bool) :
    didFromKey inLen hmac ctxDid normId n kIdx =
      prfOracle hmac (inLen n) kIdx (didInput ctxDid normId n) := rfl

/-- Initial version-1 registry entry for `didStar` bound to `pkOwner` (note that `applyRegistryOp`
depends only on `(cid, ver, commit, pkOwner, tombstoned)` and never inspects `old.auth`). -/
@[expose] def mapDInitReg (didStar cid commit pkOwner : List Bool) : RegistryState :=
  registrySet [] didStar (RegistryRecord.mk cid 1 commit pkOwner [] false none)

/-- `mapDInitReg` installs the version-1 initial record for `didStar` in the empty registry. -/
theorem mapDInitReg_eq (didStar cid commit pkOwner : List Bool) :
    mapDInitReg didStar cid commit pkOwner =
      registrySet [] didStar (RegistryRecord.mk cid 1 commit pkOwner [] false none) := rfl

/-- Model (D) protocol wrapper sampling the initial registration signature `initSig` under
`skStar = (S.detKeyGen n kReg).2` and invoking `A` on the public view
`(DID*, pkStar, initCid, initCommit, initSig)`. -/
@[expose] noncomputable def mapDProg (S : ExplicitCoinWordSignature)
    (inLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (ctxDid normId initCid initCommit : ℕ → List Bool)
    (A : MapDAdversary) (n : ℕ) (kIdx kReg : List Bool) :
    WordOracleComp (Bool ⊕ Bool) Unit := do
  let did := didFromKey inLen hmac ctxDid normId n kIdx
  let keys := S.detKeyGen n kReg
  let m₁ := authMessage did (initCid n) 1 (initCommit n)
  let initSig ← ProbOracleComp.sample (S.sign keys.2 m₁)
  let view := encMapView (did, keys.1, initCid n, initCommit n, initSig)
  A n view

/-- Expansion of `mapDProg` into initial signature sampling and adversary execution. -/
theorem mapDProg_eq (S : ExplicitCoinWordSignature)
    (inLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (ctxDid normId initCid initCommit : ℕ → List Bool)
    (A : MapDAdversary) (n : ℕ) (kIdx kReg : List Bool) :
    mapDProg S inLen hmac ctxDid normId initCid initCommit A n kIdx kReg = (do
      let did := didFromKey inLen hmac ctxDid normId n kIdx
      let keys := S.detKeyGen n kReg
      let m₁ := authMessage did (initCid n) 1 (initCommit n)
      let initSig ← ProbOracleComp.sample (S.sign keys.2 m₁)
      let view := encMapView (did, keys.1, initCid n, initCommit n, initSig)
      A n view) := rfl

/-- **Definition 2 / Theorem 2 (Model D)**: The Mapping-Integrity experiment `G_map` with
passphrase-derived discovery key `K_idx` and owner signing key `(pk_owner, sk_owner) =
detKeyGen(n, K_reg)` derived via `(O_Argon, O_HKDF)` (`main.tex:679-694`). -/
@[expose] noncomputable def mapDGame (S : ExplicitCoinWordSignature)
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
  let keys := S.detKeyGen n kReg
  let res ← runKdf n (mapRHandler S.toWordSignatureScheme did keys.2)
    (mapDProg S inLen hmac ctxDid normId initCid initCommit A n kIdx kReg)
    [(qStar, kLookup)] (hkdfTargetCache kLookup kIdx kReg)
    (mapDInitReg did (initCid n) (initCommit n) keys.1, none)
  return res.2.2.2.2.isSome

/-- Expansion of `mapDGame` into key-schedule sampling and `runKdf` execution. -/
theorem mapDGame_eq (S : ExplicitCoinWordSignature)
    (inLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (passphraseDist : ℕ → ProbComp (List Bool))
    (saltLookup : ℕ → List Bool) (paramsLookup : ℕ → Argon2Params)
    (ctxDid normId initCid initCommit : ℕ → List Bool)
    (A : MapDAdversary) (n : ℕ) :
    mapDGame S inLen hmac passphraseDist saltLookup paramsLookup
        ctxDid normId initCid initCommit A n = do
      let passphrase ← passphraseDist n
      let kLookup ← BitString.sampleList n
      let kIdx ← BitString.sampleList n
      let kReg ← BitString.sampleList n
      let qStar := encArgonQuery (passphrase, saltLookup n, paramsLookup n)
      let did := didFromKey inLen hmac ctxDid normId n kIdx
      let keys := S.detKeyGen n kReg
      let res ← runKdf n (mapRHandler S.toWordSignatureScheme did keys.2)
        (mapDProg S inLen hmac ctxDid normId initCid initCommit A n kIdx kReg)
        [(qStar, kLookup)] (hkdfTargetCache kLookup kIdx kReg)
        (mapDInitReg did (initCid n) (initCommit n) keys.1, none)
      return res.2.2.2.2.isSome := rfl

/-- Mapping-integrity advantage `Adv^map_A(n)` in Model (D). -/
@[expose] noncomputable def mapDAdvantage (S : ExplicitCoinWordSignature)
    (inLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (passphraseDist : ℕ → ProbComp (List Bool))
    (saltLookup : ℕ → List Bool) (paramsLookup : ℕ → Argon2Params)
    (ctxDid normId initCid initCommit : ℕ → List Bool)
    (A : MapDAdversary) (n : ℕ) : ℝ≥0 :=
  Game.succProbability (ProbComp.eval
    (mapDGame S inLen hmac passphraseDist saltLookup paramsLookup
      ctxDid normId initCid initCommit A n))

/-! ### Compact Absorbing Registry Handler and Explicit PPT Reductions -/

/-- Closed compact absorbing registry handler used inside the Model (D) decoupling and
Argon2id-inversion reductions: stops answering once `forged.isSome`, caps honest updates at
`old.ver < 2 + verCap n`, and uses `applyRegistryOpCompact`. -/
@[expose] noncomputable def mapRStoppedHandler (S : WordSignatureScheme)
    (verCap : ℕ → ℕ) (n : ℕ) (didStar skStar : List Bool) (req : Bool × List Bool) :
    StateT MapState ProbComp (List Bool) :=
  fun ⟨reg, forged⟩ =>
    if forged.isSome then
      pure ([], reg, forged)
    else if req.1 then
      let op := decodeRegistryOp req.2
      let (acc, reg') := applyRegistryOpCompact S.verify reg op
      let forged' :=
        if (op.targetDid == didStar) && acc then some (op.authPayload, op.authProof) else none
      pure (encBool acc, reg', forged')
    else
      let (cid, commit) := (Decoder.pair Decoder.bits Decoder.bits).decode req.2
      match registryLookup reg didStar with
      | some old =>
          if !old.tombstoned && decide (old.ver < 2 + verCap n) then do
            let newVer := old.ver + 1
            let msg := authMessage didStar cid newVer commit
            let sig ← S.sign skStar msg
            let reg' :=
              (applyRegistryOpCompact S.verify reg (.update didStar cid newVer commit sig)).2
            return (encPair encNat encBits (newVer, sig), reg', none)
          else
            pure ([], reg, none)
      | none => pure ([], reg, none)

/-- Once a forgery is recorded, `mapRStoppedHandler` returns `[]` with unchanged state. -/
theorem mapRStoppedHandler_of_forged (S : WordSignatureScheme) (verCap : ℕ → ℕ) (n : ℕ)
    (didStar skStar : List Bool) (req : Bool × List Bool) (reg : RegistryState)
    {forged : Option (List Bool × List Bool)} (hf : forged.isSome = true) :
    mapRStoppedHandler S verCap n didStar skStar req (reg, forged) = pure ([], reg, forged) := by
  simp [mapRStoppedHandler, hf]

/-- Action of `mapRStoppedHandler` on a write query `(true, arg)` before forgery. -/
theorem mapRStoppedHandler_true_none (S : WordSignatureScheme) (verCap : ℕ → ℕ) (n : ℕ)
    (didStar skStar arg : List Bool) (reg : RegistryState) :
    mapRStoppedHandler S verCap n didStar skStar (true, arg) (reg, none) =
      let op := decodeRegistryOp arg
      let (acc, reg') := applyRegistryOpCompact S.verify reg op
      let forged' :=
        if (op.targetDid == didStar) && acc then some (op.authPayload, op.authProof) else none
      pure (encBool acc, reg', forged') := rfl

/-- Action of `mapRStoppedHandler` on an update query `(false, arg)` before forgery. -/
theorem mapRStoppedHandler_false_none (S : WordSignatureScheme) (verCap : ℕ → ℕ) (n : ℕ)
    (didStar skStar arg : List Bool) (reg : RegistryState) :
    mapRStoppedHandler S verCap n didStar skStar (false, arg) (reg, none) =
      let (cid, commit) := (Decoder.pair Decoder.bits Decoder.bits).decode arg
      match registryLookup reg didStar with
      | some old =>
          if !old.tombstoned && decide (old.ver < 2 + verCap n) then do
            let newVer := old.ver + 1
            let msg := authMessage didStar cid newVer commit
            let sig ← S.sign skStar msg
            let reg' :=
              (applyRegistryOpCompact S.verify reg (.update didStar cid newVer commit sig)).2
            return (encPair encNat encBits (newVer, sig), reg', none)
          else pure ([], reg, none)
      | none => pure ([], reg, none) := rfl

/-- Open handler for `mapDToForger`: simulates `(O_Argon, O_HKDF)` lazily via `memoize` and
forwards honest-update signing requests on `DID*` to the external EUF-CMA signing oracle. -/
@[expose] noncomputable def mapDForgerHandler (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) (verCap : ℕ → ℕ) (n : ℕ) (didStar : List Bool)
    (req : (Bool ⊕ Bool) × List Bool) :
    StateT ((KdfCache × KdfCache) × MapState) (WordOracleComp Unit) (List Bool) :=
  fun ⟨⟨cA, cH⟩, st⟩ =>
    match req.1 with
    | Sum.inl false =>
        ProbOracleComp.sample
          ((fun r => (r.1, ((r.2, cH), st))) <$>
            memoize (fun _ => BitString.sampleList n) req.2 cA)
    | Sum.inl true =>
        ProbOracleComp.sample
          ((fun r => (r.1, ((cA, r.2), st))) <$>
            memoize (fun _ => BitString.sampleList n) req.2 cH)
    | Sum.inr ch =>
        (fun r => (r.1, ((cA, cH), r.2))) <$>
          mapRForgerHandler S sigBound verCap n didStar (ch, req.2) st

/-- Explicit EUF-CMA forger `F_A` reducing decoupled `G_map` (Model D) to `S.eufCmaGame`
(`thm:map` Model D, `main.tex:689-712`). -/
@[expose] noncomputable def mapDToForger (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) (verCap : ℕ → ℕ)
    (inLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (ctxDid normId initCid initCommit : ℕ → List Bool)
    (A : MapDAdversary) : Forger :=
  fun n pkStar => do
    let kIdx ← ProbOracleComp.sample (BitString.sampleList n)
    let did := didFromKey inLen hmac ctxDid normId n kIdx
    let m₁ := authMessage did (initCid n) 1 (initCommit n)
    let initSig ← List.take (sigBound n m₁.length) <$> ProbOracleComp.query ((), m₁)
    let initReg :=
      (applyRegistryOpCompact S.verify []
        (.create did (initCid n) (initCommit n) pkStar initSig)).2
    let view := encMapView (did, pkStar, initCid n, initCommit n, initSig)
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (mapDForgerHandler S sigBound verCap n did))
      (A n view)).run (([], []), (initReg, none))
    return out.2.2.2.getD ([], [])

/-- Expansion of `mapDToForger` into key sampling, initial signature query, and simulation. -/
theorem mapDToForger_eq (S : WordSignatureScheme) (sigBound : ℕ → ℕ → ℕ) (verCap : ℕ → ℕ)
    (inLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (ctxDid normId initCid initCommit : ℕ → List Bool) (A : MapDAdversary)
    (n : ℕ) (pkStar : List Bool) :
    mapDToForger S sigBound verCap inLen hmac ctxDid normId initCid initCommit A n pkStar = do
      let kIdx ← ProbOracleComp.sample (BitString.sampleList n)
      let did := didFromKey inLen hmac ctxDid normId n kIdx
      let m₁ := authMessage did (initCid n) 1 (initCommit n)
      let initSig ← List.take (sigBound n m₁.length) <$> ProbOracleComp.query ((), m₁)
      let initReg :=
        (applyRegistryOpCompact S.verify []
          (.create did (initCid n) (initCommit n) pkStar initSig)).2
      let view := encMapView (did, pkStar, initCid n, initCommit n, initSig)
      let out ← (OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (mapDForgerHandler S sigBound verCap n did))
        (A n view)).run (([], []), (initReg, none))
      return out.2.2.2.getD ([], []) := rfl

/-- Open handler for `mapDToArgonInverter`: forwards `O_Argon` queries to the external Argon2id
oracle (reading `n` bits) while monitoring for a preimage of `targetKey`, simulates `O_HKDF`
lazily, and simulates the Model (D) registry with `mapRStoppedHandler`. -/
@[expose] noncomputable def mapDMonitorHandler (S : WordSignatureScheme)
    (verCap : ℕ → ℕ) (n : ℕ) (salt : List Bool) (params : Argon2Params)
    (targetKey didStar skStar : List Bool) (req : (Bool ⊕ Bool) × List Bool) :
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
            mapRStoppedHandler S verCap n didStar skStar (ch, req.2) st)

/-- Action of `mapDMonitorHandler` on an `Argon2id` query `(.inl false, arg)`. -/
theorem mapDMonitorHandler_argon (S : WordSignatureScheme) (verCap : ℕ → ℕ) (n : ℕ)
    (salt : List Bool) (params : Argon2Params) (targetKey didStar skStar arg : List Bool)
    (found : Option (List Bool)) (cH : KdfCache) (st : MapState) :
    mapDMonitorHandler S verCap n salt params targetKey didStar skStar (.inl false, arg)
        ((found, cH), st) =
      (fun v =>
        let decoded := decArgonQuery.decode arg
        let hit := (encArgonQuery (decoded.1, salt, params) == arg) && (v == targetKey)
        let found' := if hit then some decoded.1 else found
        (v, ((found', cH), st))) <$> (List.take n <$> ProbOracleComp.query ((), arg)) := rfl

/-- Action of `mapDMonitorHandler` on an `HKDF` query `(.inl true, arg)`. -/
theorem mapDMonitorHandler_hkdf (S : WordSignatureScheme) (verCap : ℕ → ℕ) (n : ℕ)
    (salt : List Bool) (params : Argon2Params) (targetKey didStar skStar arg : List Bool)
    (found : Option (List Bool)) (cH : KdfCache) (st : MapState) :
    mapDMonitorHandler S verCap n salt params targetKey didStar skStar (.inl true, arg)
        ((found, cH), st) =
      ProbOracleComp.sample ((fun r => (r.1, ((found, r.2), st))) <$>
        memoize (fun _ => BitString.sampleList n) arg cH) := rfl

/-- Action of `mapDMonitorHandler` on a registry query `(.inr ch, arg)`. -/
theorem mapDMonitorHandler_extra (S : WordSignatureScheme) (verCap : ℕ → ℕ) (n : ℕ)
    (salt : List Bool) (params : Argon2Params) (targetKey didStar skStar : List Bool)
    (ch : Bool) (arg : List Bool) (found : Option (List Bool)) (cH : KdfCache) (st : MapState) :
    mapDMonitorHandler S verCap n salt params targetKey didStar skStar (.inr ch, arg)
        ((found, cH), st) =
      ProbOracleComp.sample ((fun r => (r.1, ((found, cH), r.2))) <$>
        mapRStoppedHandler S verCap n didStar skStar (ch, arg) st) := rfl

/-- Explicit Argon2id one-wayness inverter `I_A` extracted from a Model (D) mapping-integrity
adversary (`thm:map` Model D, `main.tex:689-708`). -/
@[expose] noncomputable def mapDToArgonInverter (S : ExplicitCoinWordSignature)
    (verCap : ℕ → ℕ)
    (inLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (saltLookup : ℕ → List Bool) (paramsLookup : ℕ → Argon2Params)
    (ctxDid normId initCid initCommit : ℕ → List Bool)
    (A : MapDAdversary) : ArgonInverter :=
  fun n targetKey => do
    let kIdx ← ProbOracleComp.sample (BitString.sampleList n)
    let kReg ← ProbOracleComp.sample (BitString.sampleList n)
    let did := didFromKey inLen hmac ctxDid normId n kIdx
    let keys := S.detKeyGen n kReg
    let m₁ := authMessage did (initCid n) 1 (initCommit n)
    let initSig ← ProbOracleComp.sample (S.sign keys.2 m₁)
    let view := encMapView (did, keys.1, initCid n, initCommit n, initSig)
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (mapDMonitorHandler S.toWordSignatureScheme verCap n (saltLookup n) (paramsLookup n)
          targetKey did keys.2))
      (A n view)).run ((none, []), (mapDInitReg did (initCid n) (initCommit n) keys.1, none))
    return out.2.1.1.getD []

/-- Expansion of `mapDToArgonInverter` into key sampling and monitored adversary execution. -/
theorem mapDToArgonInverter_eq (S : ExplicitCoinWordSignature) (verCap : ℕ → ℕ)
    (inLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (saltLookup : ℕ → List Bool) (paramsLookup : ℕ → Argon2Params)
    (ctxDid normId initCid initCommit : ℕ → List Bool) (A : MapDAdversary)
    (n : ℕ) (targetKey : List Bool) :
    mapDToArgonInverter S verCap inLen hmac saltLookup paramsLookup
        ctxDid normId initCid initCommit A n targetKey = do
      let kIdx ← ProbOracleComp.sample (BitString.sampleList n)
      let kReg ← ProbOracleComp.sample (BitString.sampleList n)
      let did := didFromKey inLen hmac ctxDid normId n kIdx
      let keys := S.detKeyGen n kReg
      let m₁ := authMessage did (initCid n) 1 (initCommit n)
      let initSig ← ProbOracleComp.sample (S.sign keys.2 m₁)
      let view := encMapView (did, keys.1, initCid n, initCommit n, initSig)
      let out ← (OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (mapDMonitorHandler S.toWordSignatureScheme verCap n (saltLookup n) (paramsLookup n)
            targetKey did keys.2))
        (A n view)).run ((none, []), (mapDInitReg did (initCid n) (initCommit n) keys.1, none))
      return out.2.1.1.getD [] := rfl

/-! ### Lookup Equivalence & Absorbing-Game Equality (`mapDGame` = `mapDGameStopped`) -/

/-- Two registry records are behaviorally equivalent for `applyRegistryOp` when they agree on
every field read by the registry verifier (all fields except the historical `auth` proof). -/
@[expose] def RecObsEq (r₁ r₂ : RegistryRecord) : Prop :=
  r₁.cid = r₂.cid ∧ r₁.ver = r₂.ver ∧ r₁.commit = r₂.commit ∧
  r₁.pkOwner = r₂.pkOwner ∧ r₁.tombstoned = r₂.tombstoned

/-- Pointwise observational equivalence of two registry states across all DIDs. -/
@[expose] def RegObsEq (s₁ s₂ : RegistryState) : Prop :=
  ∀ d, match registryLookup s₁ d, registryLookup s₂ d with
    | none, none => True
    | some r₁, some r₂ => RecObsEq r₁ r₂
    | _, _ => False

/-- `RecObsEq` is reflexive. -/
theorem recObsEq_refl (r : RegistryRecord) : RecObsEq r r :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `applyRegistryOp` and `applyRegistryOpCompact` preserve `RegObsEq` and return identical
acceptance booleans. -/
theorem applyRegistryOp_obsEq (verify : List Bool → List Bool → List Bool → Bool)
    {s₁ s₂ : RegistryState} (hobs : RegObsEq s₁ s₂) (op : RegistryOp) :
    (applyRegistryOpCompact verify s₂ op).1 = (applyRegistryOp verify s₁ op).1 ∧
    RegObsEq (applyRegistryOp verify s₁ op).2 (applyRegistryOpCompact verify s₂ op).2 := by
  have hd_eq : ∀ d, (registryLookup s₁ d = none ↔ registryLookup s₂ d = none) := by
    intro d
    have h := hobs d
    cases h1 : registryLookup s₁ d <;> cases h2 : registryLookup s₂ d <;> simp [h1, h2] at h ⊢
  cases op with
  | create did cid commit pkOwner auth =>
      simp only [applyRegistryOp_create, applyRegistryOpCompact_create]
      cases h1 : registryLookup s₁ did with
      | none =>
          have h2 : registryLookup s₂ did = none := (hd_eq did).mp h1
          rw [h2]
          by_cases hv : verify pkOwner (authMessage did cid 1 commit) auth = true
          · simp only [hv, ↓reduceIte, true_and]
            intro d
            rw [registryLookup_registryReplace_eq]
            by_cases hd : d = did
            · subst hd; simp [recObsEq_refl]
            · rw [registryLookup_registrySet_of_ne s₁ (Ne.symm hd),
                registryLookup_registrySet_of_ne s₂ (Ne.symm hd)]
              exact hobs d
          · simp [hv, hobs]
      | some r₁ =>
          cases h2 : registryLookup s₂ did with
          | none => exact False.elim (by have := (hd_eq did).mpr h2; simp [h1] at this)
          | some r₂ => exact ⟨rfl, hobs⟩
  | update did cid ver commit auth =>
      simp only [applyRegistryOp_update, applyRegistryOpCompact_update]
      cases h1 : registryLookup s₁ did with
      | none =>
          have h2 : registryLookup s₂ did = none := (hd_eq did).mp h1
          rw [h2]; exact ⟨rfl, hobs⟩
      | some r₁ =>
          cases h2 : registryLookup s₂ did with
          | none => exact False.elim (by have := (hd_eq did).mpr h2; simp [h1] at this)
          | some r₂ =>
              have hr := hobs did
              rw [h1, h2] at hr
              rcases hr with ⟨_, hver, _, hpk, htomb⟩
              dsimp only
              rw [hver, hpk, htomb]
              by_cases hv : (!r₂.tombstoned && decide (r₂.ver < ver) &&
                  verify r₂.pkOwner (authMessage did cid ver commit) auth) = true
              · simp only [hv, ↓reduceIte, true_and]
                intro d
                rw [registryLookup_registryReplace_eq]
                by_cases hd : d = did
                · subst hd; simp [recObsEq_refl]
                · rw [registryLookup_registrySet_of_ne s₁ (Ne.symm hd),
                    registryLookup_registrySet_of_ne s₂ (Ne.symm hd)]
                  exact hobs d
              · simp [hv, hobs]
  | delete did ver redirect auth =>
      simp only [applyRegistryOp_delete, applyRegistryOpCompact_delete]
      cases h1 : registryLookup s₁ did with
      | none =>
          have h2 : registryLookup s₂ did = none := (hd_eq did).mp h1
          rw [h2]; exact ⟨rfl, hobs⟩
      | some r₁ =>
          cases h2 : registryLookup s₂ did with
          | none => exact False.elim (by have := (hd_eq did).mpr h2; simp [h1] at this)
          | some r₂ =>
              have hr := hobs did
              rw [h1, h2] at hr
              rcases hr with ⟨hcid, hver, hcom, hpk, _⟩
              dsimp only
              rw [hcid, hver, hcom, hpk]
              by_cases hv : (decide (r₂.ver < ver) &&
                  verify r₂.pkOwner (deleteMessage did ver redirect) auth) = true
              · simp only [hv, ↓reduceIte, true_and]
                intro d
                rw [registryLookup_registryReplace_eq]
                by_cases hd : d = did
                · subst hd; simp [recObsEq_refl]
                · rw [registryLookup_registrySet_of_ne s₁ (Ne.symm hd),
                    registryLookup_registrySet_of_ne s₂ (Ne.symm hd)]
                  exact hobs d
              · simp [hv, hobs]

private theorem eval_runKdf_as_interpret {ExtraOp ExtraState α : Type} (n : ℕ)
    (extra : ExtraOp × List Bool → StateT ExtraState ProbComp (List Bool))
    (prog : WordOracleComp (Bool ⊕ ExtraOp) α) (cA cH : KdfCache) (e0 : ExtraState) :
    ProbComp.eval (runKdf n extra prog cA cH e0) =
      (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
          (fun req s => ProbComp.eval (kdfHandler n extra req s))) prog).run (cA, cH, e0) := by
  rw [runKdf_eq, ProbOracleComp.eval_runState, ProbOracleComp.runWith_eq_run_interpret]

private theorem runKdf_forged_stays_some {ExtraOp : Type} (n : ℕ)
    (extra : ExtraOp × List Bool → StateT MapState ProbComp (List Bool))
    (hpres : ∀ req reg f r, r ∈ (ProbComp.eval (extra req (reg, some f))).support →
      ∃ f', r.2.2 = some f')
    {α : Type} (prog : WordOracleComp (Bool ⊕ ExtraOp) α) (cA cH : KdfCache)
    (reg : RegistryState) (f : List Bool × List Bool) :
    (ProbComp.eval (runKdf n extra prog cA cH (reg, some f))).map
      (fun r => r.2.2.2.2.isSome) = PMF.pure true := by
  rw [eval_runKdf_as_interpret]
  induction prog using OracleComp.induction generalizing cA cH reg f with
  | pure a => simp
  | query_bind q cont ih =>
      cases q with
      | inl k =>
          simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
            OracleComp.run_interpret_query, OracleComp.sumHandler, StateT.lift,
            Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
            PMF.bind_bind, PMF.pure_bind, PMF.map_bind]
          exact (PMF.bind_congr_on_support _ _ _ fun x _ => ih x cA cH reg f).trans
            (PMF.bind_const _ _)
      | inr req =>
          rcases req with ⟨ch, arg⟩
          cases ch with
          | inl kdfCh =>
              simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
                OracleComp.run_interpret_query, OracleComp.sumHandler, eval_kdfHandler_inl,
                Probability.PMF.monad_bind_eq_bind, PMF.map_bind, PMF.bind_map,
                Function.comp_def]
              exact (PMF.bind_congr_on_support _ _ _ fun r _ => ih r.1 _ _ reg f).trans
                (PMF.bind_const _ _)
          | inr op =>
              simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
                OracleComp.run_interpret_query, OracleComp.sumHandler, eval_kdfHandler_extra,
                Probability.PMF.monad_bind_eq_bind, PMF.map_bind, PMF.bind_map,
                Function.comp_def]
              refine (PMF.bind_congr_on_support _ _ _ fun r hr => ?_).trans (PMF.bind_const _ _)
              obtain ⟨f', hf'⟩ := hpres (op, arg) reg f r hr
              rcases r with ⟨rep, reg', f''⟩
              dsimp only at hf'; subst hf'
              exact ih rep cA cH reg' f'

/-- Once `forged = some f` in `mapRHandler`, `forged.isSome` remains `true` with probability `1`. -/
theorem mapRHandler_forged_stays_some (S : WordSignatureScheme)
    (didStar skStar : List Bool) {α : Type} (n : ℕ)
    (prog : WordOracleComp (Bool ⊕ Bool) α) (cA cH : KdfCache)
    (reg : RegistryState) (f : List Bool × List Bool) :
    (ProbComp.eval (runKdf n (mapRHandler S didStar skStar) prog cA cH (reg, some f))).map
      (fun r => r.2.2.2.2.isSome) = PMF.pure true :=
  runKdf_forged_stays_some n (mapRHandler S didStar skStar) (fun req reg f r hr => by
    rcases req with ⟨b, arg⟩
    cases b with
    | true =>
        rw [mapRHandler_true] at hr
        simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
        exact ⟨f, by rw [hr]⟩
    | false =>
        rw [mapRHandler_false] at hr; dsimp only at hr
        cases hl : registryLookup reg didStar with
        | none =>
            rw [hl] at hr; simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
            exact ⟨f, by rw [hr]⟩
        | some old =>
            rw [hl] at hr; dsimp only at hr; split_ifs at hr
            · simp only [ProbComp.eval_bind, ProbComp.eval_pure,
                PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
              obtain ⟨_, _, hEq⟩ := hr; exact ⟨f, by rw [hEq]⟩
            · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
              exact ⟨f, by rw [hr]⟩) prog cA cH reg f

/-- Once `forged = some f` in `mapRStoppedHandler`, `forged.isSome` stays `true` with prob `1`. -/
theorem mapRStoppedHandler_forged_stays_some (S : WordSignatureScheme)
    (verCap : ℕ → ℕ) (n : ℕ) (didStar skStar : List Bool) {α : Type}
    (prog : WordOracleComp (Bool ⊕ Bool) α) (cA cH : KdfCache)
    (reg : RegistryState) (f : List Bool × List Bool) :
    (ProbComp.eval (runKdf n (mapRStoppedHandler S verCap n didStar skStar)
      prog cA cH (reg, some f))).map (fun r => r.2.2.2.2.isSome) = PMF.pure true :=
  runKdf_forged_stays_some n (mapRStoppedHandler S verCap n didStar skStar)
    (fun req reg f r hr => by
      rw [mapRStoppedHandler_of_forged _ _ _ _ _ _ _ rfl] at hr
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
      exact ⟨f, by rw [hr]⟩) prog cA cH reg f

/-- Exact PMF equality between `runKdf` with `mapRHandler` and `runKdf` with `mapRStoppedHandler`
on any `Q`-query-bounded program whenever `rec.ver + Q ≤ 1 + verCap n`.
Also bridges `mapDInitReg` (empty historical `auth`) and `applyRegistryOpCompact` via `RegObsEq`. -/
theorem eval_runKdf_mapRHandler_eq_stopped (S : WordSignatureScheme)
    (verCap : ℕ → ℕ) (n : ℕ) (didStar pkStar skStar : List Bool)
    (hkeys : (pkStar, skStar) ∈ (ProbComp.eval (S.keyGen n)).support)
    {α : Type} (prog : WordOracleComp (Bool ⊕ Bool) α) {Q : ℕ}
    (hq : prog.IsQueryBounded Q) (cA cH : KdfCache)
    (reg₁ reg₂ : RegistryState) (hobs : RegObsEq reg₁ reg₂)
    {rec : RegistryRecord} (hrec : registryLookup reg₁ didStar = some rec)
    (hpk : rec.pkOwner = pkStar) (htomb : rec.tombstoned = false)
    (hverQ : rec.ver + Q ≤ 1 + verCap n) :
    (ProbComp.eval (runKdf n (mapRHandler S didStar skStar) prog cA cH (reg₁, none))).map
      (fun r => r.2.2.2.2.isSome) =
    (ProbComp.eval (runKdf n (mapRStoppedHandler S verCap n didStar skStar)
      prog cA cH (reg₂, none))).map (fun r => r.2.2.2.2.isSome) := by
  rw [eval_runKdf_as_interpret, eval_runKdf_as_interpret]
  induction prog using OracleComp.induction generalizing Q cA cH reg₁ reg₂ rec with
  | pure a => simp
  | query_bind q cont ih =>
      have hql := OracleComp.IsCostBounded.liftBind_iff.mp hq
      cases q with
      | inl k =>
          have hqk : ∀ x, ProbOracleComp.IsQueryBounded (cont x) Q := fun x => by
            simpa [ProbOracleComp.IsQueryBounded] using hql.2 x
          simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
            OracleComp.run_interpret_query, OracleComp.sumHandler, StateT.lift,
            Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
            PMF.bind_bind, PMF.pure_bind, PMF.map_bind]
          refine PMF.bind_congr_on_support _ _ _ fun x _ => ?_
          exact ih x (hqk x) cA cH reg₁ reg₂ hobs hrec hpk htomb hverQ
      | inr req =>
          rcases Q with _ | Q'
          · exact False.elim (by simpa using hql.1)
          have hqr : ∀ x, ProbOracleComp.IsQueryBounded (cont x) Q' := fun x => by
            simpa [ProbOracleComp.IsQueryBounded] using hql.2 x
          rcases req with ⟨ch, arg⟩
          cases ch with
          | inl kdfCh =>
              simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
                OracleComp.run_interpret_query, OracleComp.sumHandler, eval_kdfHandler_inl,
                Probability.PMF.monad_bind_eq_bind, PMF.map_bind, PMF.bind_map, Function.comp_def]
              refine PMF.bind_congr_on_support _ _ _ fun r _ => ?_
              exact ih r.1 (hqr r.1) _ _ reg₁ reg₂ hobs hrec hpk htomb (by omega)
          | inr regCh =>
              cases regCh with
              | true =>
                  set op := decodeRegistryOp arg
                  set app₁ := applyRegistryOp S.verify reg₁ op
                  set app₂ := applyRegistryOpCompact S.verify reg₂ op
                  obtain ⟨hacc, hobs'⟩ := applyRegistryOp_obsEq S.verify hobs op
                  set forg' : Option (List Bool × List Bool) :=
                    if (op.targetDid == didStar) && app₁.1 then
                      some (op.authPayload, op.authProof)
                    else none
                  have hstep₁ :
                      ProbComp.eval (kdfHandler n (mapRHandler S didStar skStar)
                        (Sum.inr true, arg) (cA, cH, reg₁, none)) =
                      PMF.pure (encBool app₁.1, cA, cH, app₁.2, forg') := by
                    simp [kdfHandler_extra, mapRHandler_true, op, app₁, forg']
                  have hstep₂ :
                      ProbComp.eval (kdfHandler n (mapRStoppedHandler S verCap n didStar skStar)
                        (Sum.inr true, arg) (cA, cH, reg₂, none)) =
                      PMF.pure (encBool app₁.1, cA, cH, app₂.2, forg') := by
                    simp [kdfHandler_extra, mapRStoppedHandler, Option.isSome_none, op, app₁, app₂,
                      hacc, forg']
                  simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
                    OracleComp.run_interpret_query, OracleComp.sumHandler, hstep₁, hstep₂,
                    Probability.PMF.monad_bind_eq_bind, PMF.pure_bind]
                  by_cases hhit : ((op.targetDid == didStar) && app₁.1) = true
                  · have hfEq : forg' = some (op.authPayload, op.authProof) := by
                      simp [forg', hhit]
                    rw [hfEq]
                    rw [← eval_runKdf_as_interpret, ← eval_runKdf_as_interpret,
                      mapRHandler_forged_stays_some, mapRStoppedHandler_forged_stays_some]
                  · have hfEq : forg' = none := by simp [forg', Bool.eq_false_iff.mpr hhit]
                    rw [hfEq]
                    have hrec' : registryLookup app₁.2 didStar = some rec := by
                      by_cases ht : op.targetDid = didStar
                      · have haccF : app₁.1 = false := by
                          by_contra hne
                          exact hhit (by simp [ht, Bool.eq_true_of_not_eq_false hne])
                        rw [applyRegistryOp_snd_of_false haccF, hrec]
                      · rw [registryLookup_applyRegistryOp_of_ne S.verify reg₁ op ht, hrec]
                    exact ih (encBool app₁.1) (hqr _) cA cH app₁.2 app₂.2 hobs' hrec'
                      hpk htomb (by omega)
              | false =>
                  have hrec₂_ex : ∃ rec₂, registryLookup reg₂ didStar = some rec₂ ∧
                      RecObsEq rec rec₂ := by
                    have h := hobs didStar
                    rw [hrec] at h
                    cases hl₂ : registryLookup reg₂ didStar with
                    | none => rw [hl₂] at h; cases h
                    | some r₂ => rw [hl₂] at h; exact ⟨r₂, rfl, h⟩
                  obtain ⟨rec₂, hrec₂, ⟨_, hverEq, _, _, htombEq⟩⟩ := hrec₂_ex
                  set cc := (Decoder.pair Decoder.bits Decoder.bits).decode arg
                  set newVer := rec.ver + 1
                  set msg := authMessage didStar cc.1 newVer cc.2
                  have hcap : decide (rec.ver < 2 + verCap n) = true :=
                    decide_eq_true (by omega)
                  have htomb₂ : rec₂.tombstoned = false := htombEq.symm.trans htomb
                  have hstep₁ :
                      ProbComp.eval (kdfHandler n (mapRHandler S didStar skStar)
                        (Sum.inr false, arg) (cA, cH, reg₁, none)) =
                      (ProbComp.eval (S.sign skStar msg)).map fun sig =>
                        (encPair encNat encBits (newVer, sig), cA, cH,
                          (applyRegistryOp S.verify reg₁
                            (.update didStar cc.1 newVer cc.2 sig)).2, none) := by
                    simp [kdfHandler_extra, mapRHandler_false, hrec, htomb, cc, newVer, msg,
                      PMF.map]
                  have hstep₂ :
                      ProbComp.eval (kdfHandler n (mapRStoppedHandler S verCap n didStar skStar)
                        (Sum.inr false, arg) (cA, cH, reg₂, none)) =
                      (ProbComp.eval (S.sign skStar msg)).map fun sig =>
                        (encPair encNat encBits (newVer, sig), cA, cH,
                          (applyRegistryOpCompact S.verify reg₂
                            (.update didStar cc.1 newVer cc.2 sig)).2, none) := by
                    simp [kdfHandler_extra, mapRStoppedHandler, Option.isSome_none, hrec₂, htomb₂,
                      ← hverEq, hcap, cc, newVer, msg, PMF.map]
                  simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
                    OracleComp.run_interpret_query, OracleComp.sumHandler, hstep₁, hstep₂,
                    Probability.PMF.monad_bind_eq_bind, PMF.map_bind, PMF.bind_map,
                    Function.comp_def]
                  refine PMF.bind_congr_on_support _ _ _ fun sig hsig => ?_
                  have hverSig : S.verify pkStar msg sig = true :=
                    S.verify_sign n pkStar skStar hkeys msg sig hsig
                  obtain ⟨_, hobs'⟩ := applyRegistryOp_obsEq S.verify hobs
                    (.update didStar cc.1 newVer cc.2 sig)
                  set newRec : RegistryRecord :=
                    RegistryRecord.mk cc.1 newVer cc.2 pkStar sig false none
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
                  exact ih (encPair encNat encBits (newVer, sig)) (hqr _) cA cH _ _ hobs'
                    hrec' rfl rfl (by dsimp only [newRec, newVer]; omega)

/-! ### Strict Uniform Oracle-PPT Certificates for `mapDToForger` and `mapDToArgonInverter` -/

private lemma length_encMemoCache_pair_fst_snd (cA cH : KdfCache) :
    (encPair (encMemoCache encBits encBits) (encMemoCache encBits encBits) (cA, cH)).length =
      2 * (encMemoCache encBits encBits cA).length + 1 +
        (encMemoCache encBits encBits cH).length :=
  length_encPair (cA, cH)

private theorem isOraclePPTOn_mapDForgerHandler (S : WordSignatureScheme)
    {sigBound : ℕ → ℕ → ℕ} {verCap : ℕ → ℕ}
    {inLen : ℕ → ℕ} {hmac : List Bool → List Bool → List Bool}
    {ctxDid normId : ℕ → List Bool}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      (encPair encUnary encUnary) encUnary)
    (hverCap : ComputableInPolyTime verCap encUnary encUnary)
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (hhmac : ComputableInPolyTime (fun p : List Bool × List Bool => hmac p.1 p.2)
      (encPair encBits encBits) encBits)
    (hctx : ComputableInPolyTime ctxDid encUnary encBits)
    (hnorm : ComputableInPolyTime normId encUnary encBits) :
    let encCaller := encPair (encPair (encPair encUnary encBits) encBits) encBits
    let encState :=
      encPair (encPair (encMemoCache encBits encBits) (encMemoCache encBits encBits)) encMapState
    IsOraclePPTOn (encHandlerCall encCaller (encSum encBool encBool) encState)
      (encPair encBits encState)
      (fun ⟨caller, req, st⟩ =>
        let did := didFromKey inLen hmac ctxDid normId caller.1.1.1 caller.1.2
        mapDForgerHandler S sigBound verCap caller.1.1.1 did req st) := by
  let Caller := ((ℕ × List Bool) × List Bool) × List Bool
  let encCaller : Caller ↪ List Bool :=
    encPair (encPair (encPair encUnary encBits) encBits) encBits
  let KState := KdfCache × KdfCache
  let encKState : KState ↪ List Bool :=
    encPair (encMemoCache encBits encBits) (encMemoCache encBits encBits)
  let State := KState × MapState
  let encState : State ↪ List Bool := encPair encKState encMapState
  let ECall := encHandlerCall encCaller (encSum encBool encBool) encState
  have hcall_n : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State => p.1.1.1.1) ECall encUnary :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
  have hcall_kIdx : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State => p.1.1.2) ECall encBits :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst _ _))
  have hcall_op : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State => p.2.1.1)
      ECall (encSum encBool encBool) :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.snd _ _))
  have hcall_arg : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State => p.2.1.2) ECall encBits :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.snd _ _))
  have hcall_cA : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State => p.2.2.1.1)
      ECall (encMemoCache encBits encBits) :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
  have hcall_cH : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State => p.2.2.1.2)
      ECall (encMemoCache encBits encBits) :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
  have hcall_kSt : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State => p.2.2.1) ECall encKState :=
    hcall_cA.prod hcall_cH
  have hcall_reg : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State => p.2.2.2.1)
      ECall encRegistryState :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
  have hcall_forg : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State => p.2.2.2.2)
      ECall (encOption (encPair encBits encBits)) :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
  have hcall_mapSt : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State => p.2.2.2) ECall encMapState :=
    hcall_reg.prod hcall_forg
  have hdidInput : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State =>
        didInput ctxDid normId p.1.1.1.1) ECall encBits :=
    ((hctx.comp hcall_n).prod (hnorm.comp hcall_n)).of_enc_eq fun _ => rfl
  have hcall_did : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State =>
        didFromKey inLen hmac ctxDid normId p.1.1.1.1 p.1.1.2) ECall encBits :=
    computableInPolyTime_prfOracle_comp hhmac (hinLen.comp hcall_n) hcall_kIdx hdidInput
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
  have hArgonBranch : IsOraclePPTOn (Operation := Unit) ECall (encPair encBits encState)
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State =>
        ProbOracleComp.sample
          ((fun r => (r.1, ((r.2, p.2.2.1.2), p.2.2.2))) <$>
            memoize (fun _ => BitString.sampleList p.1.1.1.1) p.2.1.2 p.2.2.1.1)) := by
    have hm : IsPPTOn ECall (encPair encBits (encMemoCache encBits encBits))
        (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State =>
          memoize (fun _ => BitString.sampleList p.1.1.1.1) p.2.1.2 p.2.2.1.1) :=
      IsPPTOn.memoize (ComputableInPolyTime.sampleList hcall_n) hcall_arg hcall_cA
    have hf1 := ComputableInPolyTime.fst ECall (encPair encBits (encMemoCache encBits encBits))
    have hf2 := ComputableInPolyTime.snd ECall (encPair encBits (encMemoCache encBits encBits))
    have hpost : ComputableInPolyTime
        (fun pr : (Caller × ((Bool ⊕ Bool) × List Bool) × State) × (List Bool × KdfCache) =>
          (pr.2.1, ((pr.2.2, pr.1.2.2.1.2), pr.1.2.2.2)))
        (encPair ECall (encPair encBits (encMemoCache encBits encBits)))
        (encPair encBits encState) :=
      ((ComputableInPolyTime.fst _ _).comp hf2).prod
        ((((ComputableInPolyTime.snd _ _).comp hf2).prod (hcall_cH.comp hf1)).prod
          (hcall_mapSt.comp hf1))
    exact (IsPPTOn.map_with hm hpost).isOraclePPTOn (Operation := Unit)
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
        (((hcall_cA.comp hf1).prod ((ComputableInPolyTime.snd _ _).comp hf2)).prod
          (hcall_mapSt.comp hf1))
    exact (IsPPTOn.map_with hm hpost).isOraclePPTOn (Operation := Unit)
  have hForgedBranch : IsOraclePPTOn (Operation := Unit) ECall (encPair encBits encState)
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State =>
        pure ([], p.2.2)) :=
    ((ComputableInPolyTime.const []).prod (hcall_kSt.prod hcall_mapSt)).isPPTOn.isOraclePPTOn
      (Operation := Unit)
  have hWriteBranch : IsOraclePPTOn (Operation := Unit) ECall (encPair encBits encState)
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State =>
        let did := didFromKey inLen hmac ctxDid normId p.1.1.1.1 p.1.1.2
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
    exact (hreply.prod (hcall_kSt.prod (hreg'.prod hforg'))).isPPTOn.isOraclePPTOn
      (Operation := Unit)
  have hUpdBranch : IsOraclePPTOn ECall (encPair encBits encState)
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State =>
        let did := didFromKey inLen hmac ctxDid normId p.1.1.1.1 p.1.1.2
        let (cid, commit) := (Decoder.pair Decoder.bits Decoder.bits).decode p.2.1.2
        match registryLookup p.2.2.2.1 did with
        | some old =>
            if !old.tombstoned && decide (old.ver < 2 + verCap p.1.1.1.1) then
              let newVer := old.ver + 1
              let msg := authMessage did cid newVer commit
              (fun sig =>
                let reg' := (applyRegistryOpCompact S.verify p.2.2.2.1
                  (.update did cid newVer commit sig)).2
                (encPair encNat encBits (newVer, sig), (p.2.2.1, reg', none))) <$>
                (List.take (sigBound p.1.1.1.1 msg.length) <$> ProbOracleComp.query ((), msg))
            else
              pure ([], (p.2.2.1, p.2.2.2.1, none))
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
    have hbound := hsigBound.comp
      (hcall_n.prod (ComputableInPolyTime.length_bits.comp hmsg))
    have hq : IsOraclePPTOn ECall encBits
        (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State =>
          let did := didFromKey inLen hmac ctxDid normId p.1.1.1.1 p.1.1.2
          let old := (registryLookup p.2.2.2.1 did).getD defaultRec
          let cc := (Decoder.pair Decoder.bits Decoder.bits).decode p.2.1.2
          let msg := authMessage did cc.1 (old.ver + 1) cc.2
          List.take (sigBound p.1.1.1.1 msg.length) <$> ProbOracleComp.query ((), msg)) :=
      IsOraclePPTOn.query_take () hmsg hbound
    have hf1 := ComputableInPolyTime.fst ECall encBits
    have hsig := ComputableInPolyTime.snd ECall encBits
    have hreply : ComputableInPolyTime
        (fun pv : (Caller × ((Bool ⊕ Bool) × List Bool) × State) × List Bool =>
          let did := didFromKey inLen hmac ctxDid normId pv.1.1.1.1.1 pv.1.1.1.2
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
      let did := didFromKey inLen hmac ctxDid normId p.1.1.1.1 p.1.1.2
      let old := (registryLookup p.2.2.2.1 did).getD defaultRec
      let cc := (Decoder.pair Decoder.bits Decoder.bits).decode p.2.1.2
      let reg' := (applyRegistryOpCompact S.verify p.2.2.2.1
        (.update did cc.1 (old.ver + 1) cc.2 sig)).2
      (encPair encNat encBits (old.ver + 1, sig), (p.2.2.1, reg', none))
    have hpost : ComputableInPolyTime (fun pv => postFn pv.1 pv.2)
        (encPair ECall encBits) (encPair encBits encState) := by
      refine (hreply.prod ((hcall_kSt.comp hf1).prod (hreg'.prod hnoneEP))).of_enc_eq fun pv => ?_
      apply congrArg (encPair encBits encState)
      dsimp only [postFn]
      rw [applyRegistryOpCompact_update]
      cases hl : registryLookup pv.1.2.2.2.1
          (didFromKey inLen hmac ctxDid normId pv.1.1.1.1.1 pv.1.1.1.2) with
      | none => simp [hl]
      | some old =>
          by_cases ht : old.tombstoned = false
          · by_cases hv : S.verify old.pkOwner
                (authMessage (didFromKey inLen hmac ctxDid normId pv.1.1.1.1.1 pv.1.1.1.2)
                  ((Decoder.pair Decoder.bits Decoder.bits).decode pv.1.2.1.2).1 (old.ver + 1)
                  ((Decoder.pair Decoder.bits Decoder.bits).decode pv.1.2.1.2).2) pv.2 = true
            · simp [hl, ht, hv]
            · simp [hl, ht, hv]
          · simp [hl, ht]
    have hActive := hq.map_with (f := postFn) hpost
    have hnoneEC : ComputableInPolyTime
        (fun _ : Caller × ((Bool ⊕ Bool) × List Bool) × State =>
          (none : Option (List Bool × List Bool)))
        ECall (encOption (encPair encBits encBits)) := .const none
    have hIdle : IsOraclePPTOn (Operation := Unit) ECall (encPair encBits encState)
        (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × State =>
          pure ([], (p.2.2.1, p.2.2.2.1, none))) :=
      ((ComputableInPolyTime.const []).prod
        (hcall_kSt.prod (hcall_reg.prod hnoneEC))).isPPTOn.isOraclePPTOn (Operation := Unit)
    refine (IsOraclePPTOn.cond hguard hActive hIdle).congr fun p _ _ _ => ?_
    cases hl : registryLookup p.2.2.2.1
        (didFromKey inLen hmac ctxDid normId p.1.1.1.1 p.1.1.2) with
    | none => simp [hl]
    | some old =>
        by_cases hok : (!old.tombstoned && decide (old.ver < 2 + verCap p.1.1.1.1)) = true
        · simp [hl, hok, postFn]
        · simp [hl, Bool.eq_false_iff.mpr hok]
  have hRegBranch := IsOraclePPTOn.cond (ComputableInPolyTime.optionIsSome hcall_forg)
    hForgedBranch (IsOraclePPTOn.cond hregCh hWriteBranch hUpdBranch)
  have hKdfBranch := IsOraclePPTOn.cond hkdfCh hHkdfBranch hArgonBranch
  refine (IsOraclePPTOn.cond hisLeft hKdfBranch hRegBranch).congr fun p _ _ _ => ?_
  rcases p with ⟨c, ⟨op, arg⟩, ⟨⟨cA, cH⟩, ⟨reg, forged⟩⟩⟩
  cases op with
  | inl b => cases b <;> simp [mapDForgerHandler]
  | inr b =>
      cases forged with
      | some f => cases b <;> simp [mapDForgerHandler, mapRForgerHandler_of_forged]
      | none =>
          cases b with
          | true => simp [mapDForgerHandler, mapRForgerHandler_true_none]
          | false =>
              simp only [Sum.isLeft_inr, Bool.false_eq_true, ↓reduceIte, Option.isSome_none,
                Sum.elim_inr, id_eq, mapDForgerHandler, mapRForgerHandler_false_none]
              cases registryLookup reg (didFromKey inLen hmac ctxDid normId c.1.1.1 c.1.2) with
              | none => simp
              | some old =>
                  dsimp only
                  split_ifs <;> simp [Functor.map_map]

/-- `mapDToForger` preserves strict uniform oracle-PPT admissibility (`IsOraclePPT`). -/
theorem isOraclePPT_mapDToForger (S : WordSignatureScheme)
    {sigBound : ℕ → ℕ → ℕ} {verCap : ℕ → ℕ}
    {inLen : ℕ → ℕ} {hmac : List Bool → List Bool → List Bool}
    {ctxDid normId initCid initCommit : ℕ → List Bool}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      (encPair encUnary encUnary) encUnary)
    (hverCap : ComputableInPolyTime verCap encUnary encUnary)
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (hhmac : ComputableInPolyTime (fun p : List Bool × List Bool => hmac p.1 p.2)
      (encPair encBits encBits) encBits)
    (hctx : ComputableInPolyTime ctxDid encUnary encBits)
    (hnorm : ComputableInPolyTime normId encUnary encBits)
    (hinitCid : ComputableInPolyTime initCid encUnary encBits)
    (hinitCommit : ComputableInPolyTime initCommit encUnary encBits)
    {A : MapDAdversary} (hA : IsOraclePPT (encFinEnum Unit) A) :
    IsOraclePPT (encPair encBits encBits)
      (mapDToForger S sigBound verCap inLen hmac ctxDid normId initCid initCommit A) := by
  let E0 := encPair encUnary encBits
  let E1 := encPair E0 encBits
  let Caller := ((ℕ × List Bool) × List Bool) × List Bool
  let encCaller : Caller ↪ List Bool := encPair E1 encBits
  let encKState : (KdfCache × KdfCache) ↪ List Bool :=
    encPair (encMemoCache encBits encBits) (encMemoCache encBits encBits)
  let encState : ((KdfCache × KdfCache) × MapState) ↪ List Bool := encPair encKState encMapState
  have hsamp : IsOraclePPTOn E0 encBits
      (fun p : ℕ × List Bool => ProbOracleComp.sample (BitString.sampleList p.1)) :=
    (ComputableInPolyTime.sampleList (ComputableInPolyTime.fst _ _)).isOraclePPTOn
      (Operation := Unit)
  have h1n : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.1) E1 encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have h1k : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.2) E1 encBits :=
    ComputableInPolyTime.snd _ _
  have h1did : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => didFromKey inLen hmac ctxDid normId p.1.1 p.2)
      E1 encBits :=
    computableInPolyTime_prfOracle_comp hhmac (hinLen.comp h1n) h1k
      (((hctx.comp h1n).prod (hnorm.comp h1n)).of_enc_eq fun _ => rfl)
  have h1m1 := computableInPolyTime_authMessage h1did (hinitCid.comp h1n) (.const 1)
    (hinitCommit.comp h1n)
  have h1sb := hsigBound.comp (h1n.prod (ComputableInPolyTime.length_bits.comp h1m1))
  have hq1 : IsOraclePPTOn E1 encBits
      (fun p : (ℕ × List Bool) × List Bool =>
        let did := didFromKey inLen hmac ctxDid normId p.1.1 p.2
        let m₁ := authMessage did (initCid p.1.1) 1 (initCommit p.1.1)
        List.take (sigBound p.1.1 m₁.length) <$> ProbOracleComp.query ((), m₁)) :=
    IsOraclePPTOn.query_take () h1m1 h1sb
  have hcn : ComputableInPolyTime (fun c : Caller => c.1.1.1) encCaller encUnary :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst _ _))
  have hcpk : ComputableInPolyTime (fun c : Caller => c.1.1.2) encCaller encBits :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst _ _))
  have hck : ComputableInPolyTime (fun c : Caller => c.1.2) encCaller encBits :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hcsig : ComputableInPolyTime (fun c : Caller => c.2) encCaller encBits :=
    ComputableInPolyTime.snd _ _
  have hcdid : ComputableInPolyTime
      (fun c : Caller => didFromKey inLen hmac ctxDid normId c.1.1.1 c.1.2)
      encCaller encBits :=
    computableInPolyTime_prfOracle_comp hhmac (hinLen.comp hcn) hck
      (((hctx.comp hcn).prod (hnorm.comp hcn)).of_enc_eq fun _ => rfl)
  have hview : ComputableInPolyTime
      (fun c : Caller => encMapView (didFromKey inLen hmac ctxDid normId c.1.1.1 c.1.2,
        c.1.1.2, initCid c.1.1.1, initCommit c.1.1.1, c.2)) encCaller encBits :=
    (hcdid.prod (hcpk.prod ((hinitCid.comp hcn).prod
      ((hinitCommit.comp hcn).prod hcsig)))).of_enc_eq fun _ => rfl
  have hprep : ComputableInPolyTime
      (fun c : Caller => (c.1.1.1, encMapView (didFromKey inLen hmac ctxDid normId c.1.1.1 c.1.2,
        c.1.1.2, initCid c.1.1.1, initCommit c.1.1.1, c.2)))
      encCaller (encPair encUnary encBits) := hcn.prod hview
  have hinitSt : ComputableInPolyTime
      (fun c : Caller =>
        ((([] : KdfCache), ([] : KdfCache)),
          ((applyRegistryOpCompact S.verify []
            (.create (didFromKey inLen hmac ctxDid normId c.1.1.1 c.1.2)
              (initCid c.1.1.1) (initCommit c.1.1.1) c.1.1.2 c.2)).2,
            (none : Option (List Bool × List Bool)))))
      encCaller encState := by
    have hcm1 := computableInPolyTime_authMessage hcdid (hinitCid.comp hcn) (.const 1)
      (hinitCommit.comp hcn)
    have hverOk := S.computableInPolyTime_verify_comp hcpk hcm1 hcsig
    have hrec := computableInPolyTime_mkRegistryRecord (hinitCid.comp hcn) (.const 1)
      (hinitCommit.comp hcn) hcpk hcsig (.const false) (.const none)
    have hreg : ComputableInPolyTime
        (fun c : Caller =>
          if S.verify c.1.1.2 (authMessage (didFromKey inLen hmac ctxDid normId c.1.1.1 c.1.2)
              (initCid c.1.1.1) 1 (initCommit c.1.1.1)) c.2
          then [(didFromKey inLen hmac ctxDid normId c.1.1.1 c.1.2,
            RegistryRecord.mk (initCid c.1.1.1) 1 (initCommit c.1.1.1)
              c.1.1.2 c.2 false none)]
          else ([] : RegistryState)) encCaller encRegistryState :=
      ComputableInPolyTime.ite' hverOk
        (ComputableInPolyTime.cons' (hcdid.prod hrec) (.const [])) (.const [])
    have hnoneM : ComputableInPolyTime
        (fun _ : Caller => (none : Option (List Bool × List Bool)))
        encCaller (encOption (encPair encBits encBits)) := .const none
    have hnilK : ComputableInPolyTime
        (fun _ : Caller => (([], []) : KdfCache × KdfCache))
        encCaller encKState := .const ([], [])
    exact hnilK.prod ((hreg.of_enc_eq fun c => by
      simp only [applyRegistryOpCompact_create, registryLookup_nil, registryReplace_eq,
        List.filter_nil]
      split_ifs <;> rfl).prod hnoneM)
  obtain ⟨cd, dd, hdecBound⟩ := decRegistryOpTuple.computableInPolyTime.polyBounded_length.exists_le
  obtain ⟨cs, ds, hsigPoly⟩ := hsigBound.polyBounded_length.exists_le
  let msgB (c : Caller) (wLen : ℕ) : ℕ :=
    2 * (didFromKey inLen hmac ctxDid normId c.1.1.1 c.1.2).length +
      4 * wLen + 2 * (2 + verCap c.1.1.1) + 20
  let sB (c : Caller) (wLen : ℕ) : ℕ := cs * (2 * c.1.1.1 + msgB c wLen + 2) ^ ds
  let decP (wLen : ℕ) : ℕ := cd * (wLen + 1) ^ dd
  let resources (c : Caller) (w : List Bool) : ℕ :=
    80 * decP w.length + 32 * w.length + 16 * c.1.1.1 + 16 * (2 + verCap c.1.1.1) +
      16 * sB c w.length + 220
  have hresPoly : ComputableInPolyTime (fun p : Caller × List Bool => resources p.1 p.2)
      (encPair encCaller encBits) encUnary := by
    have hp1 : ComputableInPolyTime (fun p : Caller × List Bool => p.1)
        (encPair encCaller encBits) encCaller := ComputableInPolyTime.fst _ _
    have hpn : ComputableInPolyTime (fun p : Caller × List Bool => p.1.1.1.1)
        (encPair encCaller encBits) encUnary := hcn.comp hp1
    have hpDidLen : ComputableInPolyTime
        (fun p : Caller × List Bool =>
          (didFromKey inLen hmac ctxDid normId p.1.1.1.1 p.1.1.2).length)
        (encPair encCaller encBits) encUnary :=
      (ComputableInPolyTime.length_bits.comp hcdid).comp hp1
    have hpVerCap : ComputableInPolyTime (fun p : Caller × List Bool => verCap p.1.1.1.1)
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
        let did := didFromKey inLen hmac ctxDid normId c.1.1.1 c.1.2
        let initReg := (applyRegistryOpCompact S.verify []
          (.create did (initCid c.1.1.1) (initCommit c.1.1.1) c.1.1.2 c.2)).2
        let view := encMapView (did, c.1.1.2, initCid c.1.1.1, initCommit c.1.1.1, c.2)
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (mapDForgerHandler S sigBound verCap c.1.1.1 did))
          (A c.1.1.1 view)).run (([], []), (initReg, none))) := by
    apply hA.run_interpret_preprocess_open
      (operationEncoding := encSum encBool encBool) (stateEncoding := encState)
      (handler := fun c =>
        mapDForgerHandler S sigBound verCap c.1.1.1
          (didFromKey inLen hmac ctxDid normId c.1.1.1 c.1.2))
      (prepare := fun c : Caller =>
        (c.1.1.1, encMapView (didFromKey inLen hmac ctxDid normId c.1.1.1 c.1.2,
          c.1.1.2, initCid c.1.1.1, initCommit c.1.1.1, c.2)))
      (initial := fun c : Caller =>
        (([], []),
          ((applyRegistryOpCompact S.verify []
            (.create (didFromKey inLen hmac ctxDid normId c.1.1.1 c.1.2)
              (initCid c.1.1.1) (initCommit c.1.1.1) c.1.1.2 c.2)).2, none)))
      (resources := resources)
      hprep (isOraclePPTOn_mapDForgerHandler S hsigBound hverCap hinLen hhmac hctx hnorm)
      hinitSt
      (fun c st =>
        (∀ e ∈ st.1.1, e.2.length ≤ c.1.1.1) ∧ (∀ e ∈ st.1.2, e.2.length ≤ c.1.1.1))
      (fun _ => ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩)
      hresPoly
    intro c req st hinv res hres
    rcases req with ⟨op, arg⟩
    rcases st with ⟨⟨cA, cH⟩, ⟨reg, forged⟩⟩
    rcases hinv with ⟨hinvA, hinvH⟩
    cases op with
    | inl b =>
        cases b with
        | false =>
            simp only [mapDForgerHandler, ProbOracleComp.support_sample, ProbComp.eval_map,
              ProbComp.eval_memoize, BitString.eval_sampleList, PMF.mem_support_map_iff] at hres
            obtain ⟨r, hr, rfl⟩ := hres
            have hcall := memoize_call_size_le encBits encBits
              (fun _ => BitString.uniformList c.1.1.1) arg cA c.1.1.1
              (by simpa [encBits_apply] using hinvA)
              (fun _ hv => le_of_eq (BitString.length_of_mem_support_uniformList hv)) r hr
            simp only [encBits_apply] at hcall
            rcases hcall with ⟨hr1, hr2, hgrow⟩
            have hs1 : (encState ((r.2, cH), (reg, forged))).length =
                2 * (encKState (r.2, cH)).length + 1 + (encMapState (reg, forged)).length :=
              length_encPair ((r.2, cH), (reg, forged))
            have hs0 : (encState ((cA, cH), (reg, forged))).length =
                2 * (encKState (cA, cH)).length + 1 + (encMapState (reg, forged)).length :=
              length_encPair ((cA, cH), (reg, forged))
            have hk1 := length_encMemoCache_pair_fst_snd r.2 cH
            have hk0 := length_encMemoCache_pair_fst_snd cA cH
            dsimp only [resources, encKState] at *
            exact ⟨⟨hr2, hinvH⟩, by omega, by omega⟩
        | true =>
            simp only [mapDForgerHandler, ProbOracleComp.support_sample, ProbComp.eval_map,
              ProbComp.eval_memoize, BitString.eval_sampleList, PMF.mem_support_map_iff] at hres
            obtain ⟨r, hr, rfl⟩ := hres
            have hcall := memoize_call_size_le encBits encBits
              (fun _ => BitString.uniformList c.1.1.1) arg cH c.1.1.1
              (by simpa [encBits_apply] using hinvH)
              (fun _ hv => le_of_eq (BitString.length_of_mem_support_uniformList hv)) r hr
            simp only [encBits_apply] at hcall
            rcases hcall with ⟨hr1, hr2, hgrow⟩
            have hs1 : (encState ((cA, r.2), (reg, forged))).length =
                2 * (encKState (cA, r.2)).length + 1 + (encMapState (reg, forged)).length :=
              length_encPair ((cA, r.2), (reg, forged))
            have hs0 : (encState ((cA, cH), (reg, forged))).length =
                2 * (encKState (cA, cH)).length + 1 + (encMapState (reg, forged)).length :=
              length_encPair ((cA, cH), (reg, forged))
            have hk1 := length_encMemoCache_pair_fst_snd cA r.2
            have hk0 := length_encMemoCache_pair_fst_snd cA cH
            dsimp only [resources, encKState] at *
            exact ⟨⟨hinvA, hr2⟩, by omega, by omega⟩
    | inr ch =>
        simp only [mapDForgerHandler, OracleComp.mem_supportWith_map_iff] at hres
        obtain ⟨r, hr, rfl⟩ := hres
        have hs1 : (encState ((cA, cH), r.2)).length =
            2 * (encKState (cA, cH)).length + 1 + (encMapState r.2).length :=
          length_encPair ((cA, cH), r.2)
        have hs0 : (encState ((cA, cH), (reg, forged))).length =
            2 * (encKState (cA, cH)).length + 1 + (encMapState (reg, forged)).length :=
          length_encPair ((cA, cH), (reg, forged))
        suffices hsub : r.1.length ≤ resources c arg ∧
            (encMapState r.2).length ≤ (encMapState (reg, forged)).length + resources c arg by
          dsimp only
          exact ⟨⟨hinvA, hinvH⟩, hsub.1, by omega⟩
        set did := didFromKey inLen hmac ctxDid normId c.1.1.1 c.1.2
        by_cases hforg : forged.isSome = true
        · rw [mapRForgerHandler_of_forged _ _ _ _ _ _ _ hforg] at hr
          have heq := OracleComp.eq_of_mem_supportWith_pure hr
          subst heq
          exact ⟨by simp, by dsimp only; omega⟩
        · have hforgF : forged.isSome = false := Bool.eq_false_iff.mpr hforg
          have hfn : forged = none :=
            Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hforgF)
          subst hfn
          cases ch with
          | true =>
              rw [mapRForgerHandler_true_none] at hr
              have heq := OracleComp.eq_of_mem_supportWith_pure hr
              subst heq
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
              have hreplyL : (encBool app.1).length ≤ 1 := by simp
              have hforg'L : (encOption (encPair encBits encBits) forged').length ≤
                  17 * decP arg.length + 50 := by
                dsimp only [forged']
                split_ifs
                · rw [encOption_some, List.length_cons, length_encPair]
                  simp only [encBits_apply]
                  have hpayL : opD.authPayload.length ≤ 8 * decP arg.length + 20 :=
                    (length_decodedOp_authPayload_le arg).trans (by omega)
                  have hprL : opD.authProof.length ≤ decP arg.length :=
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
              rw [mapRForgerHandler_false_none] at hr
              dsimp only at hr
              cases hl : registryLookup reg did with
              | none =>
                  rw [hl] at hr
                  have heq := OracleComp.eq_of_mem_supportWith_pure hr
                  subst heq
                  exact ⟨by simp, by dsimp only; omega⟩
              | some old =>
                  rw [hl] at hr
                  by_cases hok : (!old.tombstoned && decide (old.ver < 2 + verCap c.1.1.1)) = true
                  · simp only [hok, ↓reduceIte, OracleComp.mem_supportWith_map_iff] at hr
                    obtain ⟨sig, hsig, rfl⟩ := hr
                    obtain ⟨rawSig, _, rfl⟩ := hsig
                    dsimp only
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
                    have hmsgL : msg.length ≤ msgB c arg.length := by
                      dsimp only [msg, msgB, did]
                      simp only [authMessage_eq_encPair, length_encPair, encBits_apply,
                        encBool_apply, List.length_singleton]
                      omega
                    have hsigBound_le : sigBound c.1.1.1 msg.length ≤ sB c arg.length := by
                      have hp := hsigPoly (c.1.1.1, msg.length)
                      simp only [length_encPair, encUnary_apply, List.length_replicate] at hp
                      dsimp only [sB]
                      exact hp.trans (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (by omega) ds))
                    have hsigL : (List.take (sigBound c.1.1.1 msg.length) rawSig).length ≤
                        sB c arg.length := (List.length_take_le _ _).trans hsigBound_le
                    have hreplyL : (encPair encNat encBits
                        (old.ver + 1, List.take (sigBound c.1.1.1 msg.length) rawSig)).length ≤
                        2 * (2 + verCap c.1.1.1) + sB c arg.length + 1 := by
                      rw [length_encPair]; simp only [encBits_apply]; omega
                    set reg' := (applyRegistryOpCompact S.verify reg
                      (.update did cid (old.ver + 1) com
                        (List.take (sigBound c.1.1.1 msg.length) rawSig))).2
                    have hregL : (encRegistryState reg').length ≤
                        (encRegistryState reg).length + 8 * arg.length + 4 * (2 + verCap c.1.1.1) +
                          4 * sB c arg.length + 16 := by
                      dsimp only [reg']
                      rw [applyRegistryOpCompact_update, hl]; dsimp only
                      split_ifs
                      · dsimp only
                        have hrr := length_registryReplace_of_lookup_some reg hl
                          (RegistryRecord.mk cid (old.ver + 1) com old.pkOwner
                            (List.take (sigBound c.1.1.1 msg.length) rawSig) false none)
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
                  · simp only [Bool.eq_false_iff.mpr hok, Bool.false_eq_true, ↓reduceIte] at hr
                    have heq := OracleComp.eq_of_mem_supportWith_pure hr
                    subst heq
                    exact ⟨by simp, by dsimp only; omega⟩
  have hpost : ComputableInPolyTime
      (fun out : Unit × (KdfCache × KdfCache) × MapState => out.2.2.2.getD ([], []))
      (encPair (encFinEnum Unit) encState) (encPair encBits encBits) :=
    ComputableInPolyTime.optionGetDWithInput
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        (ComputableInPolyTime.snd _ _)))
      (.const ([], []))
  have hstep2 : IsOraclePPTOn encCaller (encPair encBits encBits)
      (fun c : Caller => do
        let did := didFromKey inLen hmac ctxDid normId c.1.1.1 c.1.2
        let initReg := (applyRegistryOpCompact S.verify []
          (.create did (initCid c.1.1.1) (initCommit c.1.1.1) c.1.1.2 c.2)).2
        let view := encMapView (did, c.1.1.2, initCid c.1.1.1, initCommit c.1.1.1, c.2)
        let out ← (OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (mapDForgerHandler S sigBound verCap c.1.1.1 did))
          (A c.1.1.1 view)).run (([], []), (initReg, none))
        return out.2.2.2.getD ([], [])) :=
    (hrun.map hpost).congr fun _ _ _ _ => by simp [ProbOracleComp.runWith_map]
  exact (hsamp.bind_with (hq1.bind_with hstep2)).isOraclePPT

end Papers.arxiv_2603_02690
