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

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Probabilistic.Memoize
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Languages.Probabilistic.QueryCount
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime

/-!
# Mapping Integrity Security Proofs — Passphrase-Derived Owner Key (Theorem 2, Model D)

This module completes Theorem 2 (`thm:map`, `main.tex:670-712`) in the passphrase-derived
owner-key provisioning model (Model (D)):

* Reduces the decoupled Model (D) game to `S.eufCmaGame` on `mapDToForger`.
* Combines KDF decoupling (`kdf_decoupling_advantage_le` / `_minEntropy`) with the Argon2id
  inverter bridge (`runMapDMonitor_eq_runKdfMonitor`) and the EUF-CMA reduction to prove:
  - `theorem_mapping_integrity_passphrase_derived`
  - `theorem_mapping_integrity_passphrase_derived_minEntropy`
  - `theorem_mapping_integrity_passphrase_derived_negligible`

## Main results

* `Papers.arxiv_2603_02690.theorem_mapping_integrity_passphrase_derived`
* `Papers.arxiv_2603_02690.theorem_mapping_integrity_passphrase_derived_minEntropy`
* `Papers.arxiv_2603_02690.theorem_mapping_integrity_passphrase_derived_negligible`
-/

public section

namespace Papers.arxiv_2603_02690

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Decoupled Model (D) Reduction to EUF-CMA (`mapDToForger`) -/

private noncomputable def runMapDForgerBody (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) (verCap : ℕ → ℕ) (n : ℕ)
    (didStar skStar : List Bool) {α : Type}
    (prog : WordOracleComp (Bool ⊕ Bool) α)
    (cA cH : KdfCache) (st : MapState) (queried : List (List Bool)) :
    ProbComp ((α × ((KdfCache × KdfCache) × MapState)) × List (List Bool)) :=
  (OracleComp.interpret
    (OracleComp.sumHandler
      (fun k => StateT.lift (ProbComp.unifFin k))
      (S.signingOracle skStar))
    ((OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (mapDForgerHandler S sigBound verCap n didStar))
      prog).run ((cA, cH), st))).run queried

private lemma eval_interpret_sample_unifFin_D {SState : Type}
    (h : Unit × List Bool → StateT SState ProbComp (List Bool)) (k : ℕ) :
    OracleComp.interpret
      (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j)) h)
      (ProbOracleComp.sample (ProbComp.unifFin k)) =
    StateT.lift (ProbComp.unifFin k) := by
  have hq : ProbOracleComp.sample (ProbComp.unifFin k) =
      (OracleComp.query (Sum.inl k) : WordOracleComp Unit (Fin (k + 1))) := by
    simp [ProbOracleComp.sample, ProbComp.unifFin, OracleComp.substitute, OracleComp.query,
      bind_pure]
  rw [hq, OracleComp.interpret_query, OracleComp.sumHandler]

private lemma signingOracle_run_D (S : WordSignatureScheme) (sk msg : List Bool)
    (queried : List (List Bool)) :
    (S.signingOracle sk ((), msg)).run queried =
      (fun sig => (sig, msg :: queried)) <$> S.sign sk msg := by
  simp [WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
    SignatureScheme.signingOracleOn, StateT.run, map_eq_bind_pure_comp]

private lemma eval_interpret_sample_prob_D {SState α : Type}
    (h : Unit × List Bool → StateT SState ProbComp (List Bool))
    (p : ProbComp α) (s : SState) :
    (OracleComp.interpret
      (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j)) h)
      (ProbOracleComp.sample p)).run s =
    (fun a => (a, s)) <$> p := by
  induction p using OracleComp.induction with
  | pure a => simp [ProbOracleComp.sample]
  | query_bind k cont ih =>
      have hq' : (OracleComp.query k : ProbComp (Fin (k + 1))) = ProbComp.unifFin k := rfl
      simp only [PFunctor.FreeM.bind_eq_bind, hq', ProbOracleComp.sample_bind,
        OracleComp.interpret_bind, StateT.run_bind, eval_interpret_sample_unifFin_D,
        StateT.run_lift, bind_assoc, pure_bind, map_eq_bind_pure_comp]
      congr 1; funext x; simpa only [map_eq_bind_pure_comp] using ih x

private lemma mapDForgerHandler_inl_false_run (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) (verCap : ℕ → ℕ) (n : ℕ) (didStar arg : List Bool)
    (cA cH : KdfCache) (st : MapState) :
    (mapDForgerHandler S sigBound verCap n didStar (Sum.inl false, arg)).run ((cA, cH), st) =
      ProbOracleComp.sample
        ((fun r => (r.1, ((r.2, cH), st))) <$>
          memoize (fun _ => BitString.sampleList n) arg cA) := rfl

private lemma mapDForgerHandler_inl_true_run (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) (verCap : ℕ → ℕ) (n : ℕ) (didStar arg : List Bool)
    (cA cH : KdfCache) (st : MapState) :
    (mapDForgerHandler S sigBound verCap n didStar (Sum.inl true, arg)).run ((cA, cH), st) =
      ProbOracleComp.sample
        ((fun r => (r.1, ((cA, r.2), st))) <$>
          memoize (fun _ => BitString.sampleList n) arg cH) := rfl

private lemma mapDForgerHandler_inr_some_run (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) (verCap : ℕ → ℕ) (n : ℕ) (didStar : List Bool)
    (ch : Bool) (arg : List Bool) (cA cH : KdfCache) (reg : RegistryState)
    (f : List Bool × List Bool) :
    (mapDForgerHandler S sigBound verCap n didStar (Sum.inr ch, arg)).run
        ((cA, cH), reg, some f) =
      pure ([], ((cA, cH), reg, some f)) := rfl

private lemma mapDForgerHandler_inr_true_run (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) (verCap : ℕ → ℕ) (n : ℕ) (didStar arg : List Bool)
    (cA cH : KdfCache) (reg : RegistryState) :
    (mapDForgerHandler S sigBound verCap n didStar (Sum.inr true, arg)).run ((cA, cH), reg, none) =
      let op := decodeRegistryOp arg
      let (acc, reg') := applyRegistryOpCompact S.verify reg op
      pure (encBool acc, ((cA, cH), reg',
        if (op.targetDid == didStar) && acc then some (op.authPayload, op.authProof) else none)) :=
  rfl

private lemma mapDForgerHandler_inr_false_run (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) (verCap : ℕ → ℕ) (n : ℕ) (didStar arg : List Bool)
    (cA cH : KdfCache) (reg : RegistryState) {rec : RegistryRecord}
    (hrec : registryLookup reg didStar = some rec)
    (htomb : rec.tombstoned = false) (hcap : decide (rec.ver < 2 + verCap n) = true) :
    (mapDForgerHandler S sigBound verCap n didStar (Sum.inr false, arg)).run ((cA, cH), reg, none) =
      let cc := (Decoder.pair Decoder.bits Decoder.bits).decode arg
      let newVer := rec.ver + 1
      let msg := authMessage didStar cc.1 newVer cc.2
      (fun sig =>
        let reg' := (applyRegistryOpCompact S.verify reg
          (.update didStar cc.1 newVer cc.2 sig)).2
        (encPair encNat encBits (newVer, sig), ((cA, cH), reg', none))) <$>
        (List.take (sigBound n msg.length) <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), msg)) := by
  change (fun r => (r.1, ((cA, cH), r.2))) <$>
    (match registryLookup reg didStar with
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
  simp [hrec, htomb, hcap, Functor.map_map]

private lemma eval_runMapDForgerBody_of_some (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) (verCap : ℕ → ℕ) (n : ℕ)
    (didStar pkStar skStar : List Bool) {α : Type}
    (prog : WordOracleComp (Bool ⊕ Bool) α) (cA cH : KdfCache)
    (reg : RegistryState) {m σ : List Bool} {queried : List (List Bool)}
    (hfresh : queried.contains m = false) (hver : S.verify pkStar m σ = true) :
    ((ProbComp.eval (runMapDForgerBody S sigBound verCap n didStar skStar prog cA cH
      (reg, some (m, σ)) queried)).map (fun r =>
        !r.2.contains (r.1.2.2.2.getD ([], [])).1 &&
          S.verify pkStar (r.1.2.2.2.getD ([], [])).1 (r.1.2.2.2.getD ([], [])).2)) true = 1 := by
  induction prog using OracleComp.induction generalizing cA cH reg with
  | pure a =>
      have hnm : m ∉ queried := by simpa [List.contains_iff_mem] using hfresh
      simp [runMapDForgerBody, hnm, hver]
  | query_bind q cont ih =>
      cases q with
      | inl k =>
          have hstep :
              ProbComp.eval (runMapDForgerBody S sigBound verCap n didStar skStar
                (PFunctor.FreeM.bind (OracleComp.query (Sum.inl k)) cont) cA cH
                (reg, some (m, σ)) queried) =
              (ProbComp.eval (ProbComp.unifFin k)).bind fun x =>
                ProbComp.eval (runMapDForgerBody S sigBound verCap n didStar skStar
                  (cont x) cA cH (reg, some (m, σ)) queried) := by
            simp only [runMapDForgerBody, PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
              OracleComp.interpret_query, OracleComp.interpret_pure, OracleComp.sumHandler,
              StateT.run_bind, StateT.run_lift, StateT.run_pure,
              ProbComp.eval_bind, ProbComp.eval_pure, eval_interpret_sample_unifFin_D,
              PMF.bind_bind, PMF.pure_bind]
          rw [hstep, PMF.map_bind, PMF.bind_apply]
          simp_rw [ih _ cA cH reg, mul_one]
          exact PMF.tsum_coe _
      | inr req =>
          rcases req with ⟨ch, arg⟩
          cases ch with
          | inl kdfCh =>
              have hstep :
                  ProbComp.eval (runMapDForgerBody S sigBound verCap n didStar skStar
                    (PFunctor.FreeM.bind (OracleComp.query (Sum.inr (Sum.inl kdfCh, arg))) cont)
                    cA cH (reg, some (m, σ)) queried) =
                  (ProbComp.eval (memoize (fun _ => BitString.sampleList n) arg
                    (if kdfCh then cH else cA))).bind fun r =>
                    ProbComp.eval (runMapDForgerBody S sigBound verCap n didStar skStar
                      (cont r.1) (if kdfCh then cA else r.2) (if kdfCh then r.2 else cH)
                      (reg, some (m, σ)) queried) := by
                cases kdfCh with
                | false =>
                    simp only [runMapDForgerBody, PFunctor.FreeM.bind_eq_bind,
                      OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
                      StateT.run_bind, mapDForgerHandler_inl_false_run,
                      eval_interpret_sample_prob_D, ProbComp.eval_bind, ProbComp.eval_map,
                      PMF.bind_map, Function.comp_def, Bool.false_eq_true, ↓reduceIte]
                | true =>
                    simp only [runMapDForgerBody, PFunctor.FreeM.bind_eq_bind,
                      OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
                      StateT.run_bind, mapDForgerHandler_inl_true_run,
                      eval_interpret_sample_prob_D, ProbComp.eval_bind, ProbComp.eval_map,
                      PMF.bind_map, Function.comp_def, ↓reduceIte]
              rw [hstep, PMF.map_bind, PMF.bind_apply]
              simp_rw [ih _ _ _ reg, mul_one]
              exact PMF.tsum_coe _
          | inr regCh =>
              have hstep :
                  runMapDForgerBody S sigBound verCap n didStar skStar
                    (PFunctor.FreeM.bind (OracleComp.query (Sum.inr (Sum.inr regCh, arg))) cont)
                    cA cH (reg, some (m, σ)) queried =
                  runMapDForgerBody S sigBound verCap n didStar skStar
                    (cont []) cA cH (reg, some (m, σ)) queried := by
                simp only [runMapDForgerBody, PFunctor.FreeM.bind_eq_bind,
                  OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
                  StateT.run_bind, mapDForgerHandler_inr_some_run, pure_bind]
              rw [hstep]
              exact ih [] cA cH reg

private lemma regObsEq_refl (s : RegistryState) : RegObsEq s s := fun d => by
  cases registryLookup s d with
  | none => trivial
  | some r => exact recObsEq_refl r

private lemma regObsEq_symm {s₁ s₂ : RegistryState} (h : RegObsEq s₁ s₂) : RegObsEq s₂ s₁ := by
  intro d
  have hd := h d
  cases h1 : registryLookup s₁ d with
  | none =>
      cases h2 : registryLookup s₂ d with
      | none => trivial
      | some _ => simp [h1, h2] at hd
  | some r₁ =>
      cases h2 : registryLookup s₂ d with
      | none => simp [h1, h2] at hd
      | some r₂ =>
          simp only [h1, h2] at hd
          exact ⟨hd.1.symm, hd.2.1.symm, hd.2.2.1.symm, hd.2.2.2.1.symm, hd.2.2.2.2.symm⟩

private lemma regObsEq_trans {s₁ s₂ s₃ : RegistryState}
    (h12 : RegObsEq s₁ s₂) (h23 : RegObsEq s₂ s₃) : RegObsEq s₁ s₃ := by
  intro d
  have h1 := h12 d; have h2 := h23 d
  cases ha : registryLookup s₁ d with
  | none =>
      cases hb : registryLookup s₂ d with
      | none =>
          cases hc : registryLookup s₃ d with
          | none => trivial
          | some _ => simp [hb, hc] at h2
      | some _ => simp [ha, hb] at h1
  | some r₁ =>
      cases hb : registryLookup s₂ d with
      | none => simp [ha, hb] at h1
      | some r₂ =>
          cases hc : registryLookup s₃ d with
          | none => simp [hb, hc] at h2
          | some r₃ =>
              simp only [ha, hb] at h1
              simp only [hb, hc] at h2
              exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1,
                h1.2.2.2.1.trans h2.2.2.2.1, h1.2.2.2.2.trans h2.2.2.2.2⟩

private def MapDSimRel (S : WordSignatureScheme) (verCap : ℕ → ℕ) (n : ℕ)
    (didStar pkStar : List Bool) (Q : ℕ)
    (st₁ st₂ : MapState) (queried : List (List Bool)) : Prop :=
  match st₁.2 with
  | some _ =>
      ∃ m σ, st₂.2 = some (m, σ) ∧
        queried.contains m = false ∧ S.verify pkStar m σ = true
  | none =>
      st₂.2 = none ∧
      RegObsEq st₁.1 st₂.1 ∧
      (∃ rec : RegistryRecord,
        registryLookup st₁.1 didStar = some rec ∧
        rec.pkOwner = pkStar ∧
        rec.tombstoned = false ∧
        rec.ver + Q ≤ 1 + verCap n ∧
        (∀ m ∈ queried, ∃ c v h, m = authMessage didStar c v h ∧ v ≤ rec.ver))

private lemma runKdfStopped_le_runMapDForgerBody (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) (verCap : ℕ → ℕ) (n : ℕ)
    (didStar pkStar skStar : List Bool)
    (hkeys : (pkStar, skStar) ∈ (ProbComp.eval (S.keyGen n)).support)
    (hsigBound : ∀ msg sig, sig ∈ (ProbComp.eval (S.sign skStar msg)).support →
      sig.length ≤ sigBound n msg.length)
    {α : Type} (prog : WordOracleComp (Bool ⊕ Bool) α) {Q : ℕ}
    (hq : prog.IsQueryBounded Q) (cA cH : KdfCache)
    (st₁ st₂ : MapState) (queried : List (List Bool))
    (hrel : MapDSimRel S verCap n didStar pkStar Q st₁ st₂ queried) :
    ((ProbComp.eval (runKdf n (mapRStoppedHandler S verCap n didStar skStar)
      prog cA cH st₁)).map (fun r => r.2.2.2.2.isSome)) true ≤
    ((ProbComp.eval (runMapDForgerBody S sigBound verCap n didStar skStar
      prog cA cH st₂ queried)).map (fun r =>
        !r.2.contains (r.1.2.2.2.getD ([], [])).1 &&
          S.verify pkStar (r.1.2.2.2.getD ([], [])).1 (r.1.2.2.2.getD ([], [])).2)) true := by
  have heval : ∀ (p : WordOracleComp (Bool ⊕ Bool) α) (a h : KdfCache) (s : MapState),
      ProbComp.eval (runKdf n (mapRStoppedHandler S verCap n didStar skStar) p a h s) =
      (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
          (fun req st => ProbComp.eval (kdfHandler n (mapRStoppedHandler S verCap n didStar skStar)
            req st))) p).run (a, h, s) := fun p a h s => by
    rw [runKdf_eq, ProbOracleComp.eval_runState, ProbOracleComp.runWith_eq_run_interpret]
  rw [heval]
  induction prog using OracleComp.induction generalizing Q cA cH st₁ st₂ queried with
  | pure a =>
      simp only [runMapDForgerBody, OracleComp.interpret_pure,
        StateT.run_pure, ProbComp.eval_pure, PMF.pure_map]
      cases hf1 : st₁.2 with
      | none => simp [hf1, PMF.pure_apply]
      | some f =>
          rw [MapDSimRel, hf1] at hrel
          obtain ⟨m, σ, hf2, hfresh, hver⟩ := hrel
          have hnm : m ∉ queried := by simpa [List.contains_iff_mem] using hfresh
          simp [hf1, hf2, hnm, hver, PMF.pure_apply]
  | query_bind q cont ih =>
      rcases st₁ with ⟨reg₁, forg₁⟩
      rcases st₂ with ⟨reg₂, forg₂⟩
      cases forg₁ with
      | some f =>
          rw [MapDSimRel] at hrel
          obtain ⟨m, σ, rfl, hfresh, hver⟩ := hrel
          rw [eval_runMapDForgerBody_of_some S sigBound verCap n didStar pkStar skStar _ cA cH _
            hfresh hver]
          exact PMF.coe_le_one _ true
      | none =>
          rw [MapDSimRel] at hrel
          rcases hrel with ⟨rfl, hobs, rec, hrec, hpk, htomb, hverQ, hqueried⟩
          have hql := OracleComp.IsCostBounded.liftBind_iff.mp hq
          cases q with
          | inl k =>
              have hqk : ∀ x, ProbOracleComp.IsQueryBounded (cont x) Q := fun x => by
                simpa [ProbOracleComp.IsQueryBounded] using hql.2 x
              have hrhs :
                  ProbComp.eval (runMapDForgerBody S sigBound verCap n didStar skStar
                    (PFunctor.FreeM.bind (OracleComp.query (Sum.inl k)) cont)
                    cA cH (reg₂, none) queried) =
                  (ProbComp.eval (ProbComp.unifFin k)).bind fun x =>
                    ProbComp.eval (runMapDForgerBody S sigBound verCap n didStar skStar
                      (cont x) cA cH (reg₂, none) queried) := by
                simp only [runMapDForgerBody, PFunctor.FreeM.bind_eq_bind,
                  OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure,
                  OracleComp.sumHandler, StateT.run_bind, StateT.run_lift, StateT.run_pure,
                  ProbComp.eval_bind, ProbComp.eval_pure, eval_interpret_sample_unifFin_D,
                  PMF.bind_bind, PMF.pure_bind]
              rw [hrhs, ProbComp.eval_unifFin]
              simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
                OracleComp.run_interpret_query, OracleComp.sumHandler, StateT.lift,
                Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
                PMF.bind_bind, PMF.pure_bind, PMF.map_bind]
              refine Probability.PMF.bind_apply_mono_on_support _ true fun x _ => ?_
              exact ih x (hqk x) cA cH (reg₁, none) (reg₂, none) queried
                ⟨rfl, hobs, rec, hrec, hpk, htomb, hverQ, hqueried⟩
          | inr req =>
              rcases Q with _ | Q'
              · exact False.elim (by simpa using hql.1)
              have hqr : ∀ x, ProbOracleComp.IsQueryBounded (cont x) Q' := fun x => by
                simpa [ProbOracleComp.IsQueryBounded] using hql.2 x
              rcases req with ⟨ch, arg⟩
              cases ch with
              | inl kdfCh =>
                  have hrhs :
                      ProbComp.eval (runMapDForgerBody S sigBound verCap n didStar skStar
                        (PFunctor.FreeM.bind (OracleComp.query (Sum.inr (Sum.inl kdfCh, arg))) cont)
                        cA cH (reg₂, none) queried) =
                      (ProbComp.eval (memoize (fun _ => BitString.sampleList n) arg
                        (if kdfCh then cH else cA))).bind fun r =>
                        ProbComp.eval (runMapDForgerBody S sigBound verCap n didStar skStar
                          (cont r.1) (if kdfCh then cA else r.2) (if kdfCh then r.2 else cH)
                          (reg₂, none) queried) := by
                    cases kdfCh with
                    | false =>
                        simp only [runMapDForgerBody, PFunctor.FreeM.bind_eq_bind,
                          OracleComp.interpret_bind, OracleComp.interpret_query,
                          OracleComp.sumHandler, StateT.run_bind, mapDForgerHandler_inl_false_run,
                          eval_interpret_sample_prob_D, ProbComp.eval_bind, ProbComp.eval_map,
                          PMF.bind_map, Function.comp_def, Bool.false_eq_true, ↓reduceIte]
                    | true =>
                        simp only [runMapDForgerBody, PFunctor.FreeM.bind_eq_bind,
                          OracleComp.interpret_bind, OracleComp.interpret_query,
                          OracleComp.sumHandler, StateT.run_bind, mapDForgerHandler_inl_true_run,
                          eval_interpret_sample_prob_D, ProbComp.eval_bind, ProbComp.eval_map,
                          PMF.bind_map, Function.comp_def, ↓reduceIte]
                  rw [hrhs]
                  simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
                    OracleComp.run_interpret_query, OracleComp.sumHandler, eval_kdfHandler_inl,
                    Probability.PMF.monad_bind_eq_bind, PMF.map_bind, PMF.bind_map,
                    Function.comp_def]
                  refine Probability.PMF.bind_apply_mono_on_support _ true fun r _ => ?_
                  exact ih r.1 (hqr r.1) _ _ (reg₁, none) (reg₂, none) queried
                    ⟨rfl, hobs, rec, hrec, hpk, htomb, by omega, hqueried⟩
              | inr regCh =>
                  cases regCh with
                  | true =>
                      set op := decodeRegistryOp arg
                      set app₁ := applyRegistryOpCompact S.verify reg₁ op
                      set app₂ := applyRegistryOpCompact S.verify reg₂ op
                      obtain ⟨hacc1, hobs1⟩ :=
                        applyRegistryOp_obsEq S.verify (regObsEq_refl reg₁) op
                      obtain ⟨hacc2, hobs2⟩ := applyRegistryOp_obsEq S.verify hobs op
                      have hacc_eq : app₂.1 = app₁.1 := hacc2.trans hacc1.symm
                      have hobs' : RegObsEq app₁.2 app₂.2 :=
                        regObsEq_trans (regObsEq_symm hobs1) hobs2
                      set forg' : Option (List Bool × List Bool) :=
                        if (op.targetDid == didStar) && app₁.1 then
                          some (op.authPayload, op.authProof)
                        else none
                      have hstep₁ :
                          ProbComp.eval (kdfHandler n (mapRStoppedHandler S verCap n didStar skStar)
                            (Sum.inr true, arg) (cA, cH, reg₁, none)) =
                          PMF.pure (encBool app₁.1, cA, cH, app₁.2, forg') := by
                        simp [kdfHandler_extra, mapRStoppedHandler_true_none, op, app₁, forg']
                      have hrhs :
                          runMapDForgerBody S sigBound verCap n didStar skStar
                            (PFunctor.FreeM.bind (OracleComp.query (Sum.inr (Sum.inr true, arg)))
                              cont) cA cH (reg₂, none) queried =
                          runMapDForgerBody S sigBound verCap n didStar skStar
                            (cont (encBool app₁.1)) cA cH (app₂.2, forg') queried := by
                        simp only [runMapDForgerBody, PFunctor.FreeM.bind_eq_bind,
                          OracleComp.interpret_bind, OracleComp.interpret_query,
                          OracleComp.sumHandler, StateT.run_bind, mapDForgerHandler_inr_true_run,
                          pure_bind, op, app₂, hacc_eq, forg']
                      rw [hrhs]
                      simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
                        OracleComp.run_interpret_query, OracleComp.sumHandler, hstep₁,
                        Probability.PMF.monad_bind_eq_bind, PMF.pure_bind]
                      by_cases hhit : ((op.targetDid == didStar) && app₁.1) = true
                      · have hhit_parts : op.targetDid = didStar ∧ app₁.1 = true := by
                          simpa [Bool.and_eq_true, beq_iff_eq] using hhit
                        obtain ⟨htarget, haccT⟩ := hhit_parts
                        have haccReg : (applyRegistryOp S.verify reg₁ op).1 = true :=
                          hacc1.symm.trans haccT
                        obtain ⟨hltVer, hvalAuth⟩ :=
                          registry_accept_registered_implies_valid_auth S.verify reg₁ hrec
                            htarget haccReg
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
                              rw [hop, hrej] at haccReg
                              simp at haccReg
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
                        exact ih (encBool app₁.1) (hqr _) cA cH
                          (app₁.2, some (op.authPayload, op.authProof))
                          (app₂.2, some (op.authPayload, op.authProof)) queried
                          ⟨op.authPayload, op.authProof, rfl, hfresh, hvalAuth⟩
                      · have hforgEq : forg' = none := by
                          simp [forg', Bool.eq_false_iff.mpr hhit]
                        rw [hforgEq]
                        have hlook1 : ∀ d, registryLookup app₁.2 d =
                            registryLookup (applyRegistryOp S.verify reg₁ op).2 d :=
                          (applyRegistryOpCompact_eq_of_lookup_eq S.verify (fun _ => rfl) op).2
                        have hrec' : registryLookup app₁.2 didStar = some rec := by
                          rw [hlook1 didStar]
                          by_cases ht : op.targetDid = didStar
                          · have haccF : (applyRegistryOp S.verify reg₁ op).1 = false := by
                              rw [← hacc1]
                              by_contra hne
                              have hne' : app₁.1 ≠ false := hne
                              exact hhit (by simp [ht, Bool.eq_true_of_not_eq_false hne'])
                            rw [applyRegistryOp_snd_of_false haccF, hrec]
                          · rw [registryLookup_applyRegistryOp_of_ne S.verify reg₁ op ht, hrec]
                        exact ih (encBool app₁.1) (hqr _) cA cH (app₁.2, none) (app₂.2, none)
                          queried ⟨rfl, hobs', rec, hrec', hpk, htomb, by omega, hqueried⟩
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
                      have hcap₂ : decide (rec₂.ver < 2 + verCap n) = true := by
                        rw [← hverEq]; exact hcap
                      have htomb₂ : rec₂.tombstoned = false := htombEq.symm.trans htomb
                      have hstep₁ :
                          ProbComp.eval (kdfHandler n (mapRStoppedHandler S verCap n didStar skStar)
                            (Sum.inr false, arg) (cA, cH, reg₁, none)) =
                          (ProbComp.eval (S.sign skStar msg)).map fun sig =>
                            (encPair encNat encBits (newVer, sig), cA, cH,
                              (applyRegistryOpCompact S.verify reg₁
                                (.update didStar cc.1 newVer cc.2 sig)).2, none) := by
                        simp [kdfHandler_extra, mapRStoppedHandler_false_none, hrec, htomb,
                          hcap, cc, newVer, msg, PMF.map]
                      have hrhs :
                          ProbComp.eval (runMapDForgerBody S sigBound verCap n didStar skStar
                            (PFunctor.FreeM.bind (OracleComp.query (Sum.inr (Sum.inr false, arg)))
                              cont) cA cH (reg₂, none) queried) =
                          (ProbComp.eval (S.sign skStar msg)).bind fun sig =>
                            let sig' := List.take (sigBound n msg.length) sig
                            ProbComp.eval (runMapDForgerBody S sigBound verCap n didStar skStar
                              (cont (encPair encNat encBits (newVer, sig'))) cA cH
                              ((applyRegistryOpCompact S.verify reg₂
                                (.update didStar cc.1 newVer cc.2 sig')).2, none)
                              (msg :: queried)) := by
                        simp only [runMapDForgerBody, PFunctor.FreeM.bind_eq_bind,
                          OracleComp.interpret_bind, OracleComp.interpret_map,
                          OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_bind,
                          mapDForgerHandler_inr_false_run S sigBound verCap n didStar arg cA cH reg₂
                            hrec₂ htomb₂ hcap₂,
                          ← hverEq, cc, newVer, msg, ProbOracleComp.query, signingOracle_run_D,
                          StateT.run_map, ProbComp.eval_bind, ProbComp.eval_map,
                          PMF.bind_map, Function.comp_def]
                      rw [hrhs]
                      simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
                        OracleComp.run_interpret_query, OracleComp.sumHandler, hstep₁,
                        Probability.PMF.monad_bind_eq_bind, PMF.map_bind, PMF.bind_map,
                        Function.comp_def]
                      refine Probability.PMF.bind_apply_mono_on_support _ true fun sig hsig => ?_
                      have htake : List.take (sigBound n msg.length) sig = sig :=
                        List.take_of_length_le (hsigBound msg sig hsig)
                      rw [htake]
                      have hverSig : S.verify pkStar msg sig = true :=
                        S.verify_sign n pkStar skStar hkeys msg sig hsig
                      obtain ⟨_, hobs1⟩ := applyRegistryOp_obsEq S.verify (regObsEq_refl reg₁)
                        (.update didStar cc.1 newVer cc.2 sig)
                      obtain ⟨_, hobs2⟩ := applyRegistryOp_obsEq S.verify hobs
                        (.update didStar cc.1 newVer cc.2 sig)
                      have hobs' : RegObsEq
                          (applyRegistryOpCompact S.verify reg₁
                            (.update didStar cc.1 newVer cc.2 sig)).2
                          (applyRegistryOpCompact S.verify reg₂
                            (.update didStar cc.1 newVer cc.2 sig)).2 :=
                        regObsEq_trans (regObsEq_symm hobs1) hobs2
                      set newRec : RegistryRecord :=
                        RegistryRecord.mk cc.1 newVer cc.2 pkStar sig false none
                      have hrec' :
                          registryLookup (applyRegistryOpCompact S.verify reg₁
                            (.update didStar cc.1 newVer cc.2 sig)).2 didStar = some newRec := by
                        simp only [applyRegistryOpCompact_update, hrec, htomb, hpk, newVer,
                          Bool.not_false,
                          show decide (rec.ver < rec.ver + 1) = true from
                            decide_eq_true (Nat.lt_succ_self _),
                          show S.verify pkStar (authMessage didStar cc.1 (rec.ver + 1) cc.2) sig =
                            true from hverSig,
                          Bool.and_self, ↓reduceIte, registryLookup_registryReplace_eq,
                          registryLookup_registrySet_self]
                        rfl
                      have hq' : ∀ m ∈ msg :: queried,
                          ∃ c v h, m = authMessage didStar c v h ∧ v ≤ newRec.ver := by
                        intro m hm
                        rcases List.mem_cons.mp hm with rfl | htl
                        · exact ⟨cc.1, newVer, cc.2, rfl, le_rfl⟩
                        · obtain ⟨c, v, h, heq, hvle⟩ := hqueried m htl
                          exact ⟨c, v, h, heq, Nat.le_succ_of_le hvle⟩
                      exact ih (encPair encNat encBits (newVer, sig)) (hqr _) cA cH
                        ((applyRegistryOpCompact S.verify reg₁
                          (.update didStar cc.1 newVer cc.2 sig)).2, none)
                        ((applyRegistryOpCompact S.verify reg₂
                          (.update didStar cc.1 newVer cc.2 sig)).2, none)
                        (msg :: queried)
                        ⟨rfl, hobs', newRec, hrec', rfl, rfl,
                          by dsimp only [newRec, newVer]; omega, hq'⟩

/-! ### Shared Model (D) Game Bridges -/

private lemma detKeyGen_mem_support (S : ExplicitCoinWordSignature) (n : ℕ)
    {kReg : List Bool} (hkReg : kReg ∈ (BitString.uniformList n).support) :
    S.detKeyGen n kReg ∈ (ProbComp.eval (S.keyGen n)).support := by
  rw [← S.eval_detKeyGen_eq_keyGen n, PMF.mem_support_map_iff]
  exact ⟨kReg, hkReg, rfl⟩

private lemma isQueryBounded_guardedMapDProg (S : ExplicitCoinWordSignature)
    (inLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (ctxDid normId initCid initCommit : ℕ → List Bool)
    (A : MapDAdversary) (n Q : ℕ)
    (hq : ∀ kIdx : List Bool, kIdx.length = n →
      ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      ∀ initSig ∈ (ProbComp.eval (S.sign keys.2
        (authMessage (didFromKey inLen hmac ctxDid normId n kIdx)
          (initCid n) 1 (initCommit n)))).support,
      (A n (encMapView (didFromKey inLen hmac ctxDid normId n kIdx,
        keys.1, initCid n, initCommit n, initSig))).IsQueryBounded Q)
    (kIdx kReg : List Bool) :
    (if (kIdx.length == n) && (kReg.length == n) then
      mapDProg S inLen hmac ctxDid normId initCid initCommit A n kIdx kReg
    else pure ()).IsQueryBounded Q := by
  by_cases hlen : kIdx.length = n ∧ kReg.length = n
  · simp only [hlen.1, hlen.2, beq_self_eq_true, Bool.and_self, ↓reduceIte, mapDProg_eq]
    refine isQueryBounded_sample_bind _ fun initSig hinitSig => ?_
    have hkRegMem : kReg ∈ (BitString.uniformList n).support :=
      BitString.mem_support_uniformList_iff.mpr hlen.2
    exact hq kIdx hlen.1 (S.detKeyGen n kReg) (detKeyGen_mem_support S n hkRegMem)
      initSig hinitSig
  · have hcond : ((kIdx.length == n) && (kReg.length == n)) = false := by
      simp [beq_eq_false_iff_ne]; tauto
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    exact OracleComp.IsCostBounded.pure () Q

private noncomputable def mapDExtra (S : ExplicitCoinWordSignature) (verCap : ℕ → ℕ)
    (inLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (ctxDid normId : ℕ → List Bool) (n : ℕ) (kIdx kReg : List Bool) :
    Bool × List Bool → StateT MapState ProbComp (List Bool) :=
  mapRStoppedHandler S.toWordSignatureScheme verCap n
    (didFromKey inLen hmac ctxDid normId n kIdx) (S.detKeyGen n kReg).2

private noncomputable def mapDGuardedProg (S : ExplicitCoinWordSignature)
    (inLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (ctxDid normId initCid initCommit : ℕ → List Bool)
    (A : MapDAdversary) (n : ℕ) (kIdx kReg : List Bool) :
    WordOracleComp (Bool ⊕ Bool) Unit :=
  if (kIdx.length == n) && (kReg.length == n) then
    mapDProg S inLen hmac ctxDid normId initCid initCommit A n kIdx kReg
  else pure ()

private def mapDInitState (S : ExplicitCoinWordSignature)
    (inLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (ctxDid normId initCid initCommit : ℕ → List Bool) (n : ℕ)
    (kIdx kReg : List Bool) : MapState :=
  (mapDInitReg (didFromKey inLen hmac ctxDid normId n kIdx) (initCid n) (initCommit n)
    (S.detKeyGen n kReg).1, none)

private lemma eval_mapDGame_eq_stopped (S : ExplicitCoinWordSignature)
    (verCap : ℕ → ℕ) (inLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (passphraseDist : ℕ → ProbComp (List Bool))
    (saltLookup : ℕ → List Bool) (paramsLookup : ℕ → Argon2Params)
    (ctxDid normId initCid initCommit : ℕ → List Bool)
    (A : MapDAdversary) (n Q : ℕ) (hQcap : Q ≤ verCap n)
    (hq : ∀ kIdx : List Bool, kIdx.length = n →
      ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      ∀ initSig ∈ (ProbComp.eval (S.sign keys.2
        (authMessage (didFromKey inLen hmac ctxDid normId n kIdx)
          (initCid n) 1 (initCommit n)))).support,
      (A n (encMapView (didFromKey inLen hmac ctxDid normId n kIdx,
        keys.1, initCid n, initCommit n, initSig))).IsQueryBounded Q) :
    let extra := mapDExtra S verCap inLen hmac ctxDid normId n
    let prog := mapDGuardedProg S inLen hmac ctxDid normId initCid initCommit A n
    let e0 := mapDInitState S inLen hmac ctxDid normId initCid initCommit n
    ProbComp.eval
      (mapDGame S inLen hmac passphraseDist saltLookup paramsLookup
        ctxDid normId initCid initCommit A n) =
    ProbComp.eval (do
      let passphrase ← passphraseDist n
      let kLookup ← BitString.sampleList n
      let kIdx ← BitString.sampleList n
      let kReg ← BitString.sampleList n
      let qStar := encArgonQuery (passphrase, saltLookup n, paramsLookup n)
      let res ← runKdf n (extra kIdx kReg) (prog kIdx kReg)
        [(qStar, kLookup)] (hkdfTargetCache kLookup kIdx kReg) (e0 kIdx kReg)
      return res.2.2.2.2.isSome) := by
  intro extra prog e0
  simp only [mapDGame_eq, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList]
  refine PMF.bind_congr_on_support _ _ _ fun passphrase _ => ?_
  refine PMF.bind_congr_on_support _ _ _ fun kLookup _ => ?_
  refine PMF.bind_congr_on_support _ _ _ fun kIdx hkIdx => ?_
  refine PMF.bind_congr_on_support _ _ _ fun kReg hkReg => ?_
  have hkIdxLen : kIdx.length = n := BitString.length_of_mem_support_uniformList hkIdx
  have hkRegLen : kReg.length = n := BitString.length_of_mem_support_uniformList hkReg
  have hkeys := detKeyGen_mem_support S n hkReg
  set did := didFromKey inLen hmac ctxDid normId n kIdx
  set keys := S.detKeyGen n kReg
  set reg0 := mapDInitReg did (initCid n) (initCommit n) keys.1
  set rec0 := RegistryRecord.mk (initCid n) 1 (initCommit n) keys.1 [] false none
  have hrec0 : registryLookup reg0 did = some rec0 := by
    simp [reg0, rec0, mapDInitReg_eq, registryLookup_registrySet_self]
  have hq_prog :
      (mapDProg S inLen hmac ctxDid normId initCid initCommit A n kIdx kReg).IsQueryBounded Q := by
    have h0 := isQueryBounded_guardedMapDProg S inLen hmac ctxDid normId initCid initCommit A n Q
      hq kIdx kReg
    simpa only [hkIdxLen, hkRegLen, beq_self_eq_true, Bool.and_self, ↓reduceIte] using h0
  have heq := eval_runKdf_mapRHandler_eq_stopped S.toWordSignatureScheme verCap n
    did keys.1 keys.2 hkeys
    (mapDProg S inLen hmac ctxDid normId initCid initCommit A n kIdx kReg) hq_prog
    [(encArgonQuery (passphrase, saltLookup n, paramsLookup n), kLookup)]
    (hkdfTargetCache kLookup kIdx kReg) reg0 reg0 (regObsEq_refl reg0) hrec0 rfl rfl
    (by dsimp only [rec0]; omega)
  simpa only [prog, extra, e0, mapDGuardedProg, mapDExtra, mapDInitState, did, keys, reg0,
    hkIdxLen, hkRegLen, beq_self_eq_true, Bool.and_self, ↓reduceIte, PMF.map,
    Function.comp_def] using heq

private lemma eval_runKdf_sample_bind {α β : Type} (n : ℕ)
    (h : Bool × List Bool → StateT MapState ProbComp (List Bool))
    (p : ProbComp α) (f : α → WordOracleComp (Bool ⊕ Bool) β) (s0 : MapState) :
    (ProbComp.eval (runKdf n h (ProbOracleComp.sample p >>= f) [] [] s0)).bind
      (fun res => PMF.pure res.2.2.2.2.isSome) =
    (ProbComp.eval p).bind fun a =>
      (ProbComp.eval (runKdf n h (f a) [] [] s0)).map (fun r => r.2.2.2.2.isSome) := by
  simp only [runKdf_eq, ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
    StateT.run_bind, StateT.run_lift, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind, PMF.map, Function.comp_def]

private lemma decoupledMapD_le_eufCma (S : ExplicitCoinWordSignature)
    (sigBound : ℕ → ℕ → ℕ) (verCap : ℕ → ℕ)
    (inLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (ctxDid normId initCid initCommit : ℕ → List Bool)
    (A : MapDAdversary) (n Q : ℕ) (hQcap : Q ≤ verCap n)
    (hsigBound : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support → sig.length ≤ sigBound n msg.length)
    (hq : ∀ kIdx : List Bool, kIdx.length = n →
      ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      ∀ initSig ∈ (ProbComp.eval (S.sign keys.2
        (authMessage (didFromKey inLen hmac ctxDid normId n kIdx)
          (initCid n) 1 (initCommit n)))).support,
      (A n (encMapView (didFromKey inLen hmac ctxDid normId n kIdx,
        keys.1, initCid n, initCommit n, initSig))).IsQueryBounded Q) :
    let extra := mapDExtra S verCap inLen hmac ctxDid normId n
    let prog := mapDGuardedProg S inLen hmac ctxDid normId initCid initCommit A n
    let e0 := mapDInitState S inLen hmac ctxDid normId initCid initCommit n
    Game.succProbability (ProbComp.eval (do
      let kIdx ← BitString.sampleList n
      let kReg ← BitString.sampleList n
      let res ← runKdf n (extra kIdx kReg) (prog kIdx kReg) [] [] (e0 kIdx kReg)
      return res.2.2.2.2.isSome)) ≤
    Game.succProbability
      (ProbComp.eval (S.eufCmaGame
        (mapDToForger S.toWordSignatureScheme sigBound verCap inLen hmac
          ctxDid normId initCid initCommit A) n)) := by
  intro extra prog e0
  apply Game.succProbability_mono
  have hlhs :
      ProbComp.eval (do
        let kIdx ← BitString.sampleList n
        let kReg ← BitString.sampleList n
        let res ← runKdf n (extra kIdx kReg) (prog kIdx kReg) [] [] (e0 kIdx kReg)
        return res.2.2.2.2.isSome) =
      (ProbComp.eval (S.keyGen n)).bind fun keys =>
        (BitString.uniformList n).bind fun kIdx =>
          let did := didFromKey inLen hmac ctxDid normId n kIdx
          let m₁ := authMessage did (initCid n) 1 (initCommit n)
          (ProbComp.eval (S.sign keys.2 m₁)).bind fun initSig =>
            (ProbComp.eval (runKdf n
              (mapRStoppedHandler S.toWordSignatureScheme verCap n did keys.2)
              (A n (encMapView (did, keys.1, initCid n, initCommit n, initSig)))
              [] [] (mapDInitReg did (initCid n) (initCommit n) keys.1, none))).map
              (fun r => r.2.2.2.2.isSome) := by
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList]
    rw [PMF.bind_comm, ← S.eval_detKeyGen_eq_keyGen n, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun kReg hkReg => ?_
    refine PMF.bind_congr_on_support _ _ _ fun kIdx hkIdx => ?_
    have hkIdxLen : kIdx.length = n := BitString.length_of_mem_support_uniformList hkIdx
    have hkRegLen : kReg.length = n := BitString.length_of_mem_support_uniformList hkReg
    simp only [prog, extra, e0, mapDGuardedProg, mapDExtra, mapDInitState,
      hkIdxLen, hkRegLen, beq_self_eq_true, Bool.and_self, ↓reduceIte, mapDProg_eq]
    exact eval_runKdf_sample_bind n _ _ _ _
  have hrhs :
      ProbComp.eval (S.eufCmaGame
        (mapDToForger S.toWordSignatureScheme sigBound verCap inLen hmac
          ctxDid normId initCid initCommit A) n) =
      (ProbComp.eval (S.keyGen n)).bind fun keys =>
        (BitString.uniformList n).bind fun kIdx =>
          let did := didFromKey inLen hmac ctxDid normId n kIdx
          let m₁ := authMessage did (initCid n) 1 (initCommit n)
          (ProbComp.eval (S.sign keys.2 m₁)).bind fun initSig =>
            let sig' := List.take (sigBound n m₁.length) initSig
            let initReg := (applyRegistryOpCompact S.verify []
              (.create did (initCid n) (initCommit n) keys.1 sig')).2
            (ProbComp.eval (runMapDForgerBody S.toWordSignatureScheme sigBound verCap n did keys.2
              (A n (encMapView (did, keys.1, initCid n, initCommit n, sig')))
              [] [] (initReg, none) [m₁])).map (fun r =>
                !r.2.contains (r.1.2.2.2.getD ([], [])).1 &&
                  S.verify keys.1 (r.1.2.2.2.getD ([], [])).1
                    (r.1.2.2.2.getD ([], [])).2) := by
    simp only [WordSignatureScheme.eufCmaGame, mapDToForger_eq, runMapDForgerBody,
      OracleComp.interpret_bind, OracleComp.interpret_map, OracleComp.interpret_query,
      OracleComp.interpret_pure, OracleComp.sumHandler, eval_interpret_sample_prob_D,
      ProbOracleComp.query, signingOracle_run_D,
      StateT.run_bind, StateT.run_map, StateT.run_pure,
      ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, BitString.eval_sampleList,
      PMF.bind_bind, PMF.pure_bind, PMF.map, Function.comp_def]
  rw [hlhs, hrhs]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun keys hkeys => ?_
  rcases keys with ⟨pkStar, skStar⟩
  refine Probability.PMF.bind_apply_mono_on_support _ true fun kIdx hkIdx => ?_
  have hkIdxLen : kIdx.length = n := BitString.length_of_mem_support_uniformList hkIdx
  refine Probability.PMF.bind_apply_mono_on_support _ true fun initSig hinitSig => ?_
  set did := didFromKey inLen hmac ctxDid normId n kIdx
  set m₁ := authMessage did (initCid n) 1 (initCommit n)
  have htake : List.take (sigBound n m₁.length) initSig = initSig :=
    List.take_of_length_le (hsigBound (pkStar, skStar) hkeys m₁ initSig hinitSig)
  dsimp only
  rw [htake]
  have hver₁ : S.verify pkStar m₁ initSig = true :=
    S.verify_sign n pkStar skStar hkeys m₁ initSig hinitSig
  set reg₁ := mapDInitReg did (initCid n) (initCommit n) pkStar
  set reg₂ := (applyRegistryOpCompact S.verify []
    (.create did (initCid n) (initCommit n) pkStar initSig)).2
  have hobs0 : RegObsEq reg₁ reg₂ := by
    intro d
    simp only [reg₁, reg₂, mapDInitReg_eq, applyRegistryOpCompact_create, registryLookup_nil,
      show S.verify pkStar (authMessage did (initCid n) 1 (initCommit n)) initSig = true from
        hver₁, ↓reduceIte, registryReplace_eq, List.filter_nil, registrySet_eq_cons,
      registryLookup_cons]
    cases d == did
    · trivial
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  set rec₀ : RegistryRecord :=
    RegistryRecord.mk (initCid n) 1 (initCommit n) pkStar [] false none
  have hrec0 : registryLookup reg₁ did = some rec₀ := by
    simp [reg₁, mapDInitReg_eq, registryLookup_registrySet_self, rec₀]
  have hrel0 : MapDSimRel S.toWordSignatureScheme verCap n did pkStar Q
      (reg₁, none) (reg₂, none) [m₁] := by
    refine ⟨rfl, hobs0, rec₀, hrec0, rfl, rfl, by dsimp only [rec₀]; omega, fun m hm => ?_⟩
    rw [List.mem_singleton.mp hm]
    exact ⟨initCid n, 1, initCommit n, rfl, le_rfl⟩
  exact runKdfStopped_le_runMapDForgerBody S.toWordSignatureScheme sigBound verCap n
    did pkStar skStar hkeys (hsigBound (pkStar, skStar) hkeys)
    (A n (encMapView (did, pkStar, initCid n, initCommit n, initSig)))
    (hq kIdx hkIdxLen (pkStar, skStar) hkeys initSig hinitSig)
    [] [] (reg₁, none) (reg₂, none) [m₁] hrel0

private lemma succProbability_le_advantage_add (μ ν : PMF Bool) :
    Game.succProbability μ ≤ Game.advantage μ ν + Game.succProbability ν := by
  have h : (Game.succProbability μ : ℝ) ≤
      (Game.advantage μ ν : ℝ) + (Game.succProbability ν : ℝ) := by
    rw [Game.advantage, coe_nndist, NNReal.dist_eq]
    have h1 := le_abs_self ((Game.succProbability μ : ℝ) - (Game.succProbability ν : ℝ))
    linarith
  exact_mod_cast h

/-! ### Theorem 2(D): Passphrase-Derived Mapping Integrity (`thm:map` Model D) -/

/-- **Theorem 2(D) (Mapping Integrity — Passphrase-Derived Model, Concrete Bound)**
(`thm:map` Model D, `main.tex:670-712`). For any adversary `A` making at most `Q ≤ verCap n`
queries on valid Model (D) views,
`Adv^map_A(n) ≤ Adv^euf-cma_S(F_A, n) + Adv^ow_Argon2id(I_A, n) + Q / 2^n`,
with explicit uniform strict oracle-PPT reductions `F_A = mapDToForger ...` and
`I_A = mapDToArgonInverter ...`. -/
theorem theorem_mapping_integrity_passphrase_derived (S : ExplicitCoinWordSignature)
    (sigBound : ℕ → ℕ → ℕ) (verCap : ℕ → ℕ)
    (inLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (passphraseDist : ℕ → ProbComp (List Bool))
    (saltLookup : ℕ → List Bool) (paramsLookup : ℕ → Argon2Params)
    (ctxDid normId initCid initCommit : ℕ → List Bool)
    (A : MapDAdversary) (n Q : ℕ) (hQcap : Q ≤ verCap n)
    (hsigBound : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support → sig.length ≤ sigBound n msg.length)
    (hq : ∀ kIdx : List Bool, kIdx.length = n →
      ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      ∀ initSig ∈ (ProbComp.eval (S.sign keys.2
        (authMessage (didFromKey inLen hmac ctxDid normId n kIdx)
          (initCid n) 1 (initCommit n)))).support,
      (A n (encMapView (didFromKey inLen hmac ctxDid normId n kIdx,
        keys.1, initCid n, initCommit n, initSig))).IsQueryBounded Q) :
    mapDAdvantage S inLen hmac passphraseDist saltLookup paramsLookup
      ctxDid normId initCid initCommit A n ≤
      Game.succProbability
        (ProbComp.eval (S.eufCmaGame
          (mapDToForger S.toWordSignatureScheme sigBound verCap inLen hmac
            ctxDid normId initCid initCommit A) n)) +
      argon2idOwAdvantage passphraseDist saltLookup paramsLookup
        (mapDToArgonInverter S verCap inLen hmac saltLookup paramsLookup
          ctxDid normId initCid initCommit A) n +
      (Q : ℝ≥0) / 2 ^ n := by
  let extra := mapDExtra S verCap inLen hmac ctxDid normId n
  let prog := mapDGuardedProg S inLen hmac ctxDid normId initCid initCommit A n
  let e0 := mapDInitState S inLen hmac ctxDid normId initCid initCommit n
  have hdec := kdf_decoupling_advantage_le n Q passphraseDist saltLookup paramsLookup
    extra prog e0 (fun _ _ r => r.2.2.isSome)
    (isQueryBounded_guardedMapDProg S inLen hmac ctxDid normId initCid initCommit A n Q hq)
  dsimp only at hdec
  have hreal_eq := eval_mapDGame_eq_stopped S verCap inLen hmac passphraseDist saltLookup
    paramsLookup ctxDid normId initCid initCommit A n Q hQcap hq
  dsimp only at hreal_eq
  have hinv_eq :
      argon2idOwAdvantage passphraseDist saltLookup paramsLookup
        (fun _ targetKey => do
          let kIdx ← ProbOracleComp.sample (BitString.sampleList n)
          let kReg ← ProbOracleComp.sample (BitString.sampleList n)
          runKdfMonitor n (saltLookup n) (paramsLookup n) targetKey
            (extra kIdx kReg) (prog kIdx kReg) (e0 kIdx kReg)) n =
      argon2idOwAdvantage passphraseDist saltLookup paramsLookup
        (mapDToArgonInverter S verCap inLen hmac saltLookup paramsLookup
          ctxDid normId initCid initCommit A) n := by
    rw [argon2idOwAdvantage_eq, argon2idOwAdvantage_eq]
    congr 1
    simp only [argon2idInversionGame_eq, mapDToArgonInverter_eq, runKdfMonitor_eq,
      ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, ProbOracleComp.runState_pure,
      StateT.run_bind, StateT.run_lift, StateT.run_pure,
      ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
      PMF.bind_bind, PMF.pure_bind]
    refine PMF.bind_congr_on_support _ _ _ fun passphrase _ => ?_
    refine PMF.bind_congr_on_support _ _ _ fun targetKey htKey => ?_
    refine PMF.bind_congr_on_support _ _ _ fun kIdx hkIdx => ?_
    refine PMF.bind_congr_on_support _ _ _ fun kReg hkReg => ?_
    have hkIdxLen : kIdx.length = n := BitString.length_of_mem_support_uniformList hkIdx
    have hkRegLen : kReg.length = n := BitString.length_of_mem_support_uniformList hkReg
    have htlen : targetKey.length = n := BitString.length_of_mem_support_uniformList htKey
    simp only [prog, mapDGuardedProg, hkIdxLen, hkRegLen, beq_self_eq_true, Bool.and_self,
      ↓reduceIte, mapDProg_eq]
    have hsamp_kdf := eval_runState_interpret_sample_bind
      (kdfMonitorHandler n (saltLookup n) (paramsLookup n) targetKey (extra kIdx kReg))
      (fun req : Unit × List Bool => memoize (fun _ => BitString.sampleList n) req.2)
      (S.sign (S.detKeyGen n kReg).2
        (authMessage (didFromKey inLen hmac ctxDid normId n kIdx) (initCid n) 1 (initCommit n)))
      (fun initSig => A n (encMapView
        (didFromKey inLen hmac ctxDid normId n kIdx, (S.detKeyGen n kReg).1,
          initCid n, initCommit n, initSig)))
      (none, [], e0 kIdx kReg)
      [(encArgonQuery (passphrase, saltLookup n, paramsLookup n), targetKey)]
      (fun r => (r.1.2.1.getD [], r.2))
    have hbind_kdf := congrArg (fun ν => ν.bind fun out =>
      (ProbComp.eval (memoize (fun _ => BitString.sampleList n)
        (encArgonQuery (out.1, saltLookup n, paramsLookup n)) out.2)).bind
        fun check => PMF.pure (check.1 == targetKey)) hsamp_kdf
    simp only [PMF.bind_map, PMF.bind_bind, Function.comp_def] at hbind_kdf
    rw [hbind_kdf]
    refine PMF.bind_congr_on_support _ _ _ fun initSig _ => ?_
    have hmon := runMapDMonitor_eq_runKdfMonitor S.toWordSignatureScheme verCap n
      (saltLookup n) (paramsLookup n) targetKey
      (didFromKey inLen hmac ctxDid normId n kIdx) (S.detKeyGen n kReg).2
      (A n (encMapView (didFromKey inLen hmac ctxDid normId n kIdx,
        (S.detKeyGen n kReg).1, initCid n, initCommit n, initSig)))
      none [] (e0 kIdx kReg)
      [(encArgonQuery (passphrase, saltLookup n, paramsLookup n), targetKey)]
      (by intro e he; simp only [List.mem_singleton] at he; rw [he]; exact htlen)
    have hbind := congrArg (fun ν => ν.bind fun out =>
      (ProbComp.eval (memoize (fun _ => BitString.sampleList n)
        (encArgonQuery (out.1, saltLookup n, paramsLookup n)) out.2)).bind
        fun check => PMF.pure (check.1 == targetKey)) hmon.symm
    simpa only [extra, e0, mapDExtra, mapDInitState, PMF.bind_map, Function.comp_def] using hbind
  set decoupledGame : ProbComp Bool := do
    let kIdx ← BitString.sampleList n
    let kReg ← BitString.sampleList n
    let res ← runKdf n (extra kIdx kReg) (prog kIdx kReg) [] [] (e0 kIdx kReg)
    return res.2.2.2.2.isSome
  have hdec_le_euf := decoupledMapD_le_eufCma S sigBound verCap inLen hmac ctxDid normId
    initCid initCommit A n Q hQcap hsigBound hq
  rw [← hreal_eq, hinv_eq] at hdec
  calc mapDAdvantage S inLen hmac passphraseDist saltLookup paramsLookup
          ctxDid normId initCid initCommit A n
      ≤ Game.advantage
          (ProbComp.eval (mapDGame S inLen hmac passphraseDist saltLookup paramsLookup
            ctxDid normId initCid initCommit A n))
          (ProbComp.eval decoupledGame) +
        Game.succProbability (ProbComp.eval decoupledGame) :=
          succProbability_le_advantage_add _ _
    _ ≤ (argon2idOwAdvantage passphraseDist saltLookup paramsLookup
          (mapDToArgonInverter S verCap inLen hmac saltLookup paramsLookup
            ctxDid normId initCid initCommit A) n + (Q : ℝ≥0) / 2 ^ n) +
        Game.succProbability
          (ProbComp.eval (S.eufCmaGame
            (mapDToForger S.toWordSignatureScheme sigBound verCap inLen hmac
              ctxDid normId initCid initCommit A) n)) := add_le_add hdec hdec_le_euf
    _ = _ := by ring

/-- **Theorem 2(D) — Min-Entropy Passphrase-Guessing Form** (`thm:map` Model D,
`main.tex:670-712`). When the passphrase distribution has min-entropy `H_∞(P) ≥ μ`,
`Adv^map_A(n) ≤ Adv^euf-cma_S(F_A, n) + Q · 2^(-μ) + Q / 2^n`. -/
theorem theorem_mapping_integrity_passphrase_derived_minEntropy (S : ExplicitCoinWordSignature)
    (sigBound : ℕ → ℕ → ℕ) (verCap : ℕ → ℕ)
    (inLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (passphraseDist : ℕ → ProbComp (List Bool))
    (saltLookup : ℕ → List Bool) (paramsLookup : ℕ → Argon2Params)
    (ctxDid normId initCid initCommit : ℕ → List Bool)
    (A : MapDAdversary) (n Q : ℕ) (hQcap : Q ≤ verCap n)
    (hsigBound : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support → sig.length ≤ sigBound n msg.length)
    (hq : ∀ kIdx : List Bool, kIdx.length = n →
      ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      ∀ initSig ∈ (ProbComp.eval (S.sign keys.2
        (authMessage (didFromKey inLen hmac ctxDid normId n kIdx)
          (initCid n) 1 (initCommit n)))).support,
      (A n (encMapView (didFromKey inLen hmac ctxDid normId n kIdx,
        keys.1, initCid n, initCommit n, initSig))).IsQueryBounded Q)
    {μ : ℝ} (hμ : μ ≤ Cslib.Probability.PMF.minEntropy (ProbComp.eval (passphraseDist n))) :
    (mapDAdvantage S inLen hmac passphraseDist saltLookup paramsLookup
      ctxDid normId initCid initCommit A n : ℝ) ≤
      (Game.succProbability
        (ProbComp.eval (S.eufCmaGame
          (mapDToForger S.toWordSignatureScheme sigBound verCap inLen hmac
            ctxDid normId initCid initCommit A) n)) : ℝ) +
      (Q : ℝ) * 2 ^ (-μ) + (Q : ℝ) / 2 ^ n := by
  let extra := mapDExtra S verCap inLen hmac ctxDid normId n
  let prog := mapDGuardedProg S inLen hmac ctxDid normId initCid initCommit A n
  let e0 := mapDInitState S inLen hmac ctxDid normId initCid initCommit n
  have hdec := kdf_decoupling_advantage_le_minEntropy n Q passphraseDist saltLookup paramsLookup
    extra prog e0 (fun _ _ r => r.2.2.isSome)
    (isQueryBounded_guardedMapDProg S inLen hmac ctxDid normId initCid initCommit A n Q hq) hμ
  dsimp only at hdec
  have hreal_eq := eval_mapDGame_eq_stopped S verCap inLen hmac passphraseDist saltLookup
    paramsLookup ctxDid normId initCid initCommit A n Q hQcap hq
  dsimp only at hreal_eq
  set decoupledGame : ProbComp Bool := do
    let kIdx ← BitString.sampleList n
    let kReg ← BitString.sampleList n
    let res ← runKdf n (extra kIdx kReg) (prog kIdx kReg) [] [] (e0 kIdx kReg)
    return res.2.2.2.2.isSome
  have hdec_le_euf :
      (Game.succProbability (ProbComp.eval decoupledGame) : ℝ) ≤
      (Game.succProbability
        (ProbComp.eval (S.eufCmaGame
          (mapDToForger S.toWordSignatureScheme sigBound verCap inLen hmac
            ctxDid normId initCid initCommit A) n)) : ℝ) := by
    exact_mod_cast decoupledMapD_le_eufCma S sigBound verCap inLen hmac ctxDid normId
      initCid initCommit A n Q hQcap hsigBound hq
  have hdiff : (mapDAdvantage S inLen hmac passphraseDist saltLookup paramsLookup
      ctxDid normId initCid initCommit A n : ℝ) ≤
      (Game.advantage
        (ProbComp.eval (mapDGame S inLen hmac passphraseDist saltLookup paramsLookup
          ctxDid normId initCid initCommit A n))
        (ProbComp.eval decoupledGame) : ℝ) +
      (Game.succProbability (ProbComp.eval decoupledGame) : ℝ) := by
    exact_mod_cast succProbability_le_advantage_add
      (ProbComp.eval (mapDGame S inLen hmac passphraseDist saltLookup paramsLookup
        ctxDid normId initCid initCommit A n))
      (ProbComp.eval decoupledGame)
  rw [← hreal_eq] at hdec
  linarith

/-- **Theorem 2(D) — Asymptotic Mapping Integrity (Passphrase-Derived Model)**
(`thm:map` Model D, `main.tex:670-712`). Under `S.EUFCMA` and `Argon2idOneWay`, every uniform
strict oracle-PPT adversary playing `G_map` in Model (D) has negligible mapping-integrity
advantage. -/
theorem theorem_mapping_integrity_passphrase_derived_negligible (S : ExplicitCoinWordSignature)
    (hEUF : S.EUFCMA)
    (inLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (passphraseDist : ℕ → ProbComp (List Bool))
    (saltLookup : ℕ → List Bool) (paramsLookup : ℕ → Argon2Params)
    (ctxDid normId initCid initCommit : ℕ → List Bool)
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (hhmac : ComputableInPolyTime (fun p : List Bool × List Bool => hmac p.1 p.2)
      (encPair encBits encBits) encBits)
    (hsalt : ComputableInPolyTime saltLookup encUnary encBits)
    (hparams : ComputableInPolyTime paramsLookup encUnary encArgon2Params)
    (hctx : ComputableInPolyTime ctxDid encUnary encBits)
    (hnorm : ComputableInPolyTime normId encUnary encBits)
    (hinitCid : ComputableInPolyTime initCid encUnary encBits)
    (hinitCommit : ComputableInPolyTime initCommit encUnary encBits)
    (hOW : Argon2idOneWay passphraseDist saltLookup paramsLookup)
    {A : MapDAdversary} (hA : IsOraclePPT (encFinEnum Unit) A) :
    Negligible (mapDAdvantage S inLen hmac passphraseDist saltLookup paramsLookup
      ctxDid normId initCid initCommit A) := by
  obtain ⟨sigBound, hsigPoly, hsigBound⟩ := S.toSignatureScheme.exists_sign_length_bound
  obtain ⟨ca, da, hqA⟩ := hA.query_bounds
  obtain ⟨ck, dk, hlenK⟩ := S.keyGen_ppt.length_le
  obtain ⟨ch, dh, hlenH⟩ := hhmac.polyBounded_length.exists_le
  obtain ⟨cctx, dctx, hlenCtx⟩ := hctx.polyBounded_length.exists_le
  obtain ⟨cnorm, dnorm, hlenNorm⟩ := hnorm.polyBounded_length.exists_le
  obtain ⟨cc, dc, hlenC⟩ := hinitCid.polyBounded_length.exists_le
  obtain ⟨cm, dm, hlenM⟩ := hinitCommit.polyBounded_length.exists_le
  obtain ⟨cs, ds, hlenS⟩ := hsigPoly.polyBounded_length.exists_le
  let dinB (n : ℕ) := 2 * (cctx * (n + 1) ^ dctx) + 1 + cnorm * (n + 1) ^ dnorm
  let dB (n : ℕ) := ch * (2 * n + 1 + dinB n + 1) ^ dh
  let cB (n : ℕ) := cc * (n + 1) ^ dc
  let mB (n : ℕ) := cm * (n + 1) ^ dm
  let pkB (n : ℕ) := ck * (n + 1) ^ dk
  let m1B (n : ℕ) := 2 * dB n + 2 * cB n + mB n + 15
  let sB (n : ℕ) := cs * (2 * n + m1B n + 2) ^ ds
  let viewB (n : ℕ) := 2 * dB n + 2 * pkB n + 2 * cB n + 2 * mB n + sB n + 10
  let verCap (n : ℕ) := ca * (n + viewB n + 2) ^ da
  have hverCapPoly : ComputableInPolyTime verCap encUnary encUnary := by
    dsimp only [verCap, viewB, sB, m1B, pkB, mB, cB, dB, dinB]
    polytime
  have hverCapPB : PolynomiallyBounded verCap := by
    obtain ⟨cq, dq, hqpb⟩ := hverCapPoly.polyBounded_length.exists_le
    refine PolynomiallyBounded.of_forall_le cq dq fun n => ?_
    simpa only [encUnary_apply, List.length_replicate] using hqpb n
  have hForgerPPT : IsOraclePPT (encPair encBits encBits)
      (mapDToForger S.toWordSignatureScheme sigBound verCap inLen hmac
        ctxDid normId initCid initCommit A) :=
    isOraclePPT_mapDToForger S.toWordSignatureScheme hsigPoly hverCapPoly hinLen hhmac
      hctx hnorm hinitCid hinitCommit hA
  have hInvPPT : IsOraclePPT encBits
      (mapDToArgonInverter S verCap inLen hmac saltLookup paramsLookup
        ctxDid normId initCid initCommit A) :=
    isOraclePPT_mapDToArgonInverter S hverCapPoly hinLen hhmac hsalt hparams
      hctx hnorm hinitCid hinitCommit hA
  have hEUF_neg : Negligible (fun n => Game.succProbability
      (ProbComp.eval (S.eufCmaGame
        (mapDToForger S.toWordSignatureScheme sigBound verCap inLen hmac
          ctxDid normId initCid initCommit A) n))) :=
    hEUF.negligible _ hForgerPPT
  have hOW_neg := hOW _ hInvPPT
  have herr_neg : Negligible (fun n => (verCap n : ℝ≥0) / 2 ^ n) :=
    negligible_poly_div_two_pow hverCapPB
  have hsum_neg := (hEUF_neg.add_fun hOW_neg).add_fun herr_neg
  refine negligible_of_le hsum_neg fun n => ?_
  refine theorem_mapping_integrity_passphrase_derived S sigBound verCap inLen hmac
    passphraseDist saltLookup paramsLookup ctxDid normId initCid initCommit A n (verCap n)
    le_rfl (fun keys hkeys msg sig hsig => hsigBound n keys hkeys msg sig hsig) ?_
  intro kIdx hkIdx keys hkeys initSig hinitSig
  have hq0 := (hqA n (encMapView (didFromKey inLen hmac ctxDid normId n kIdx,
    keys.1, initCid n, initCommit n, initSig))).1
  have hctxL : (ctxDid n).length ≤ cctx * (n + 1) ^ dctx := by
    simpa [encUnary_apply, List.length_replicate, encBits_apply] using hlenCtx n
  have hnormL : (normId n).length ≤ cnorm * (n + 1) ^ dnorm := by
    simpa [encUnary_apply, List.length_replicate, encBits_apply] using hlenNorm n
  have hdinL : (didInput ctxDid normId n).length ≤ dinB n := by
    dsimp only [dinB]
    rw [didInput_eq_discoveryIdInput, discoveryIdInput_eq_encPair, length_encPair]
    simp only [encBits_apply]
    omega
  have hdl : (didFromKey inLen hmac ctxDid normId n kIdx).length ≤ dB n := by
    dsimp only [dB]
    rw [didFromKey_eq]
    dsimp only [prfOracle]
    split_ifs
    · have hh := hlenH (kIdx, didInput ctxDid normId n)
      simp only [length_encPair, encBits_apply] at hh
      exact hh.trans (Nat.mul_le_mul_left ch (Nat.pow_le_pow_left (by omega) dh))
    · simp
  have hcl : (initCid n).length ≤ cB n := by
    simpa [cB, encUnary_apply, List.length_replicate, encBits_apply] using hlenC n
  have hml : (initCommit n).length ≤ mB n := by
    simpa [mB, encUnary_apply, List.length_replicate, encBits_apply] using hlenM n
  have hpkl : keys.1.length ≤ pkB n := by
    have hk := hlenK n keys hkeys
    simp only [encUnary_apply, List.length_replicate, length_encPair, encBits_apply] at hk
    dsimp only [pkB]
    omega
  have hm1l : (authMessage (didFromKey inLen hmac ctxDid normId n kIdx)
      (initCid n) 1 (initCommit n)).length ≤ m1B n := by
    dsimp only [m1B]
    simp only [authMessage_eq_encPair, length_encPair, encBits_apply, encBool_apply,
      List.length_singleton]
    have h1 : (encNat 1).length ≤ 1 := by decide
    omega
  have hsl : initSig.length ≤ sB n := by
    have hs1 := hsigBound n keys hkeys _ initSig hinitSig
    have hs2 := hlenS (n, (authMessage (didFromKey inLen hmac ctxDid normId n kIdx)
      (initCid n) 1 (initCommit n)).length)
    simp only [length_encPair, encUnary_apply, List.length_replicate] at hs2
    dsimp only [sB]
    exact hs1.trans (hs2.trans (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (by omega) ds)))
  have hvl : (encMapView (didFromKey inLen hmac ctxDid normId n kIdx,
      keys.1, initCid n, initCommit n, initSig)).length ≤ viewB n := by
    dsimp only [viewB]
    simp only [encMapView_apply, length_encPair, encBits_apply]
    omega
  exact hq0.mono (Nat.mul_le_mul_left ca (Nat.pow_le_pow_left (by omega) da))

end Papers.arxiv_2603_02690
