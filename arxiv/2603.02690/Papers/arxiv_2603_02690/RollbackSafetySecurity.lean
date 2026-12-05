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

public import Papers.arxiv_2603_02690.RollbackSafety

import Papers.arxiv_2603_02690.MappingIntegrityDerived
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime

/-!
# Rollback and Tamper Safety Security Proof (Theorem 3)

This module proves Theorem 3 (`thm:roll`, `main.tex:722-770`) for VA-DAR:

* **Finite-security reduction (`theorem_rollback_safety`)**:
  For any rollback adversary `A`, any `numUpdates n ≥ 1`, any `replyBound n` covering the honest
  update replies, and any client registry-view distribution with freshness error at most
  `ε_fresh n`,
  `Adv^roll_A(n) ≤ Adv^cr_H(rollToCollisionFinder, n) + Adv^map(rollToMapAdversary, n) + ε_fresh n`.
* **Existential PPT reduction (`theorem_rollback_safety_exists`)**:
  Computes a uniform polynomial `replyBound` from `S.toSignatureScheme.exists_sign_length_bound` and
  exhibits uniform PPT reductions `B : MapRAdversary` and `C : CollisionFinder` satisfying the
  Theorem 3 inequality for every `n`.
* **Asymptotic rollback and tamper safety (`theorem_rollback_safety_negligible`)**:
  Under `CollisionResistant H`, `S.EUFCMA`, and `Negligible ε_fresh`, every uniform strict
  oracle-PPT rollback adversary has negligible advantage in `G_roll`.

## Main results

* `Papers.arxiv_2603_02690.theorem_rollback_safety`
* `Papers.arxiv_2603_02690.theorem_rollback_safety_exists`
* `Papers.arxiv_2603_02690.theorem_rollback_safety_negligible`
-/

public section

namespace Papers.arxiv_2603_02690

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Private Coupling Helpers -/

private lemma pmf_map_pure_roll {α β : Type} (f : α → β) (a : α) :
    (PMF.pure a).map f = PMF.pure (f a) := by
  simp [PMF.map]

private lemma rollWriteHandler_run (S : WordSignatureScheme) (didStar : List Bool)
    (req : Unit × List Bool) (reg : RegistryState) (forged : Option (List Bool × List Bool)) :
    (rollWriteHandler S didStar req).run (reg, forged) =
    let op := decodeRegistryOp req.2
    let (acc, reg') := applyRegistryOp S.verify reg op
    let forged' :=
      match forged with
      | some f => some f
      | none =>
          if (op.targetDid == didStar) && acc then
            some (op.authPayload, op.authProof)
          else none
    pure (encBool acc, reg', forged') := rfl

private lemma rollWriteCompactHandler_run (S : WordSignatureScheme)
    (req : Unit × List Bool) (reg : RegistryState) :
    StateT.run (rollWriteCompactHandler S req) reg =
    let (acc, reg') := applyRegistryOpCompact S.verify reg (decodeRegistryOp req.2)
    pure (encBool acc, reg') := rfl

private lemma mapRHandler_true_run (S : WordSignatureScheme) (didStar skStar arg : List Bool)
    (reg : RegistryState) (forged : Option (List Bool × List Bool)) :
    (mapRHandler S didStar skStar (true, arg)).run (reg, forged) =
    let op := decodeRegistryOp arg
    let (acc, reg') := applyRegistryOp S.verify reg op
    let forged' :=
      match forged with
      | some f => some f
      | none =>
          if (op.targetDid == didStar) && acc then
            some (op.authPayload, op.authProof)
          else none
    pure (encBool acc, reg', forged') := rfl

private lemma mapRHandler_false_apply (S : WordSignatureScheme) (didStar skStar arg : List Bool)
    (reg : RegistryState) (forged : Option (List Bool × List Bool)) :
    mapRHandler S didStar skStar (false, arg) (reg, forged) =
    let (cid, commit) := (Decoder.pair Decoder.bits Decoder.bits).decode arg
    match registryLookup reg didStar with
    | some old =>
        if !old.tombstoned then
          let newVer := old.ver + 1
          let msg := authMessage didStar cid newVer commit
          do
            let sig ← S.sign skStar msg
            let reg' := (applyRegistryOp S.verify reg
              (.update didStar cid newVer commit sig)).2
            pure (encPair encNat encBits (newVer, sig), reg', forged)
        else pure ([], reg, forged)
    | none => pure ([], reg, forged) := rfl

private lemma mapRHandler_false_run (S : WordSignatureScheme) (didStar skStar arg : List Bool)
    (reg : RegistryState) (forged : Option (List Bool × List Bool)) :
    (mapRHandler S didStar skStar (false, arg)).run (reg, forged) =
    mapRHandler S didStar skStar (false, arg) (reg, forged) := rfl

private lemma forwardWriteHandler_run (req : Unit × List Bool) :
    StateT.run
      (fun (_ : Unit) => (fun ans => (ans, ())) <$> (List.take 1 <$>
        (OracleComp.query (Sum.inr (true, req.2)) : WordOracleComp Bool (List Bool)))) () =
    (fun ans => (ans, ())) <$> (List.take 1 <$>
      (OracleComp.query (Sum.inr (true, req.2)) : WordOracleComp Bool (List Bool))) := rfl

private lemma regObsEq_refl_roll (s : RegistryState) : RegObsEq s s := by
  intro d; cases registryLookup s d <;> simp [recObsEq_refl]

private lemma regObsEq_symm_roll {s₁ s₂ : RegistryState} (h : RegObsEq s₁ s₂) : RegObsEq s₂ s₁ := by
  intro d
  have hd := h d
  cases h1 : registryLookup s₁ d with
  | none =>
      rw [h1] at hd
      cases h2 : registryLookup s₂ d with
      | none => trivial
      | some _ => rw [h2] at hd; exact hd.elim
  | some _ =>
      rw [h1] at hd
      cases h2 : registryLookup s₂ d with
      | none => rw [h2] at hd; exact hd.elim
      | some _ =>
          rw [h2] at hd
          rcases hd with ⟨a1, a2, a3, a4, a5⟩
          exact ⟨a1.symm, a2.symm, a3.symm, a4.symm, a5.symm⟩

private lemma regObsEq_trans_roll {s₁ s₂ s₃ : RegistryState}
    (h12 : RegObsEq s₁ s₂) (h23 : RegObsEq s₂ s₃) : RegObsEq s₁ s₃ := by
  intro d
  have ha := h12 d; have hb := h23 d
  cases h1 : registryLookup s₁ d with
  | none =>
      rw [h1] at ha
      cases h2 : registryLookup s₂ d with
      | none =>
          rw [h2] at hb
          cases h3 : registryLookup s₃ d with
          | none => trivial
          | some _ => rw [h3] at hb; exact hb.elim
      | some _ => rw [h2] at ha; exact ha.elim
  | some _ =>
      rw [h1] at ha
      cases h2 : registryLookup s₂ d with
      | none => rw [h2] at ha; exact ha.elim
      | some _ =>
          rw [h2] at ha hb
          cases h3 : registryLookup s₃ d with
          | none => rw [h3] at hb; exact hb.elim
          | some _ =>
              rw [h3] at hb
              rcases ha with ⟨a1, a2, a3, a4, a5⟩; rcases hb with ⟨b1, b2, b3, b4, b5⟩
              exact ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5⟩

private lemma runHonestUpdates_append (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (didStar skStar hk : List Bool)
    (cidSeq : ℕ → List Bool) (sa2Seq : ℕ → BackupArtifact)
    (ks₁ ks₂ : List ℕ) (reg : RegistryState) :
    ProbComp.eval (runHonestUpdates S H didStar skStar hk cidSeq sa2Seq (ks₁ ++ ks₂) reg) =
    (ProbComp.eval (runHonestUpdates S H didStar skStar hk cidSeq sa2Seq ks₁ reg)).bind fun r₁ =>
      (ProbComp.eval (runHonestUpdates S H didStar skStar hk cidSeq sa2Seq ks₂ r₁.2)).map fun r₂ =>
        (r₁.1 ++ r₂.1, r₂.2) := by
  induction ks₁ generalizing reg with
  | nil =>
      simp [runHonestUpdates_nil, ProbComp.eval_pure, PMF.pure_bind, PMF.map, Function.comp_def,
        PMF.bind_pure]
  | cons k tl ih =>
      simp only [List.cons_append, runHonestUpdates_cons, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.bind_bind, PMF.pure_bind]
      refine PMF.bind_congr_on_support _ _ _ fun r _ => ?_
      rw [ih r.2.1, PMF.bind_bind]
      refine PMF.bind_congr_on_support _ _ _ fun r₁ _ => ?_
      simp [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

private lemma runHonestUpdates_mem_support_range (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (n : ℕ) (didStar pkStar skStar hk : List Bool)
    (hkeys : (pkStar, skStar) ∈ (ProbComp.eval (S.keyGen n)).support)
    (cidSeq : ℕ → List Bool) (sa2Seq : ℕ → BackupArtifact) :
    ∀ (m : ℕ) (reg : RegistryState) (old : RegistryRecord),
      registryLookup reg didStar = some old → old.pkOwner = pkStar → old.tombstoned = false →
      ∀ r ∈ (ProbComp.eval (runHonestUpdates S H didStar skStar hk cidSeq sa2Seq
        (List.range m) reg)).support,
      ∃ rec, registryLookup r.2 didStar = some rec ∧ rec.pkOwner = pkStar ∧
        rec.tombstoned = false ∧ rec.ver = old.ver + m ∧
        (0 < m → rec.commit = H hk (encBackupArtifact (sa2Seq (m - 1)))) := by
  intro m
  induction m with
  | zero =>
      intro reg old hlook hpk htomb r hr
      simp only [List.range_zero, runHonestUpdates_nil, ProbComp.eval_pure,
        PMF.mem_support_pure_iff] at hr
      subst hr
      exact ⟨old, hlook, hpk, htomb, by simp, fun h => by omega⟩
  | succ m ih =>
      intro reg old hlook hpk htomb r hr
      rw [List.range_succ, runHonestUpdates_append, PMF.mem_support_bind_iff] at hr
      obtain ⟨r₁, hr₁, hr₂⟩ := hr
      obtain ⟨rec₁, hlook₁, hpk₁, htomb₁, hver₁, _⟩ := ih reg old hlook hpk htomb r₁ hr₁
      simp only [PMF.mem_support_map_iff, runHonestUpdates_cons, runHonestUpdates_nil,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at hr₂
      obtain ⟨r₂, ⟨step, hstep, rest, hrest, rfl⟩, rfl⟩ := hr₂
      subst hrest
      simp only [mapRHandler_false_apply, Decoder.decode_enc, hlook₁,
        htomb₁, Bool.not_false, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hstep
      obtain ⟨sig, hsig, rfl⟩ := hstep
      have hvs := S.verify_sign n pkStar skStar hkeys _ sig hsig
      have hupd : registryLookup (applyRegistryOp S.verify r₁.2
          (.update didStar (cidSeq m) (rec₁.ver + 1) (H hk (encBackupArtifact (sa2Seq m))) sig)).2
          didStar = some (RegistryRecord.mk (cidSeq m) (rec₁.ver + 1)
            (H hk (encBackupArtifact (sa2Seq m))) pkStar sig false none) := by
        rw [applyRegistryOp_update, hlook₁]; dsimp only
        simp [htomb₁, hpk₁, hvs, registryLookup_registrySet_self]
      refine ⟨_, hupd, rfl, rfl, by dsimp only; omega, fun _ => rfl⟩

private lemma rollWriteHandler_preserves_didStar_of_none (S : WordSignatureScheme)
    (didStar : List Bool) {α : Type} (prog : WordOracleComp Unit α)
    (reg : RegistryState) (res : α × MapState)
    (hres : res ∈ (ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (rollWriteHandler S didStar)) prog).run (reg, none))).support)
    (hnone : res.2.2 = none) :
    registryLookup res.2.1 didStar = registryLookup reg didStar := by
  induction prog using OracleComp.induction generalizing reg with
  | pure a =>
      simp only [OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_pure,
        PMF.mem_support_pure_iff] at hres
      subst hres; rfl
  | query_bind q cont ih =>
      cases q with
      | inl k =>
          simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
            OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_bind, StateT.run_lift,
            ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
            PMF.mem_support_bind_iff] at hres
          obtain ⟨x, _, hcont⟩ := hres
          exact ih x reg hcont
      | inr req =>
          simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
            OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_bind,
            rollWriteHandler_run, ProbComp.eval_bind, ProbComp.eval_pure,
            PMF.pure_bind] at hres
          set op := decodeRegistryOp req.2
          set app := applyRegistryOp S.verify reg op
          by_cases hhit : ((op.targetDid == didStar) && app.1) = true
          · simp only [hhit, ↓reduceIte] at hres
            have hstays : ∀ {β : Type} (p : WordOracleComp Unit β) (r0 : RegistryState)
                (f : List Bool × List Bool) (out : β × MapState),
                out ∈ (ProbComp.eval ((OracleComp.interpret
                  (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
                    (rollWriteHandler S didStar)) p).run (r0, some f))).support →
                out.2.2.isSome = true := by
              intro β p
              induction p using OracleComp.induction with
              | pure _ =>
                  intro r0 f out ho
                  simp only [OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_pure,
                    PMF.mem_support_pure_iff] at ho
                  subst ho; rfl
              | query_bind q' c' ih' =>
                  intro r0 f out ho
                  cases q' with
                  | inl k' =>
                      simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
                        OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_bind,
                        StateT.run_lift, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
                        PMF.pure_bind, PMF.mem_support_bind_iff] at ho
                      obtain ⟨x, _, hc⟩ := ho; exact ih' x r0 f out hc
                  | inr r' =>
                      simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
                        OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_bind,
                        rollWriteHandler_run, ProbComp.eval_bind,
                        ProbComp.eval_pure, PMF.pure_bind] at ho
                      exact ih' _ _ f out ho
            have hs := hstays (cont (encBool app.1)) app.2 (op.authPayload, op.authProof) res hres
            rw [hnone] at hs; simp at hs
          · simp only [Bool.eq_false_iff.mpr hhit, Bool.false_eq_true, ↓reduceIte] at hres
            have hsame : registryLookup app.2 didStar = registryLookup reg didStar := by
              by_cases htd : op.targetDid = didStar
              · have haccF : app.1 = false := by
                  simp only [htd, beq_self_eq_true, Bool.true_and] at hhit
                  exact Bool.eq_false_iff.mpr hhit
                rw [applyRegistryOp_snd_of_false haccF]
              · exact registryLookup_applyRegistryOp_of_ne S.verify reg op htd
            exact (ih (encBool app.1) app.2 hres).trans hsame

private lemma eval_rollWrite_obsEq (S : WordSignatureScheme) (didStar : List Bool) {α : Type}
    (prog : WordOracleComp Unit α) (reg₁ reg₂ : RegistryState) (hobs : RegObsEq reg₁ reg₂) :
    (ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (rollWriteHandler S didStar)) prog).run (reg₁, none))).map Prod.fst =
    (ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (rollWriteCompactHandler S)) prog).run reg₂)).map Prod.fst := by
  have hgen : ∀ (forged : Option (List Bool × List Bool)),
      (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (rollWriteHandler S didStar)) prog).run (reg₁, forged))).map Prod.fst =
      (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (rollWriteCompactHandler S)) prog).run reg₂)).map Prod.fst := by
    induction prog using OracleComp.induction generalizing reg₁ reg₂ with
    | pure a => intro _; simp [OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_pure]
    | query_bind q cont ih =>
        intro forged
        cases q with
        | inl k =>
            simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
              OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_bind, StateT.run_lift,
              ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.map_bind]
            exact PMF.bind_congr_on_support _ _ _ fun x _ => ih x reg₁ reg₂ hobs forged
        | inr req =>
            set op := decodeRegistryOp req.2
            obtain ⟨hacc, hobs'⟩ := applyRegistryOp_obsEq S.verify hobs op
            simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
              OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_bind,
              rollWriteHandler_run, rollWriteCompactHandler_run,
              ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
            rw [← hacc]
            exact ih _ _ _ hobs' _
  exact hgen none

private lemma eval_honestCompact_couples_roll (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (n : ℕ) (didStar pkStar skStar hk : List Bool)
    (hkeys : (pkStar, skStar) ∈ (ProbComp.eval (S.keyGen n)).support)
    (cidSeq : ℕ → List Bool) (sa2Seq : ℕ → BackupArtifact) (limit : ℕ) :
    ∀ (m : ℕ) (_hm : m ≤ limit) (acc : List (List Bool)) (reg₁ reg₂ : RegistryState)
      (old : RegistryRecord),
      RegObsEq reg₁ reg₂ → registryLookup reg₁ didStar = some old →
      old.pkOwner = pkStar → old.tombstoned = false → old.ver = 1 →
      ∀ (f : List (List Bool) → RegistryState → PMF (List Bool)),
      (∀ reps r₁ r₂, RegObsEq r₁ r₂ → f reps r₁ = f reps r₂) →
      (ProbComp.eval (runHonestUpdates S H didStar skStar hk cidSeq sa2Seq
        (List.range m) reg₁)).bind (fun r => f (acc ++ r.1) r.2) =
      (ProbComp.eval (OracleComp.iterate m
        (rollHonestCompactStep S H didStar skStar hk limit cidSeq sa2Seq)
        (0, acc, reg₂))).bind (fun st => f st.2.1 st.2.2) := by
  intro m
  induction m with
  | zero =>
      intro _ acc reg₁ reg₂ _ hobs _ _ _ _ f hf
      simp only [List.range_zero, runHonestUpdates_nil, OracleComp.iterate_zero,
        ProbComp.eval_pure, PMF.pure_bind, List.append_nil]
      exact hf acc reg₁ reg₂ hobs
  | succ m ih =>
      intro hm acc reg₁ reg₂ old hobs hlook hpk htomb hver f hf
      rw [List.range_succ, runHonestUpdates_append, OracleComp.iterate_succ,
        ProbComp.eval_bind, PMF.bind_bind]
      have hih := ih (by omega) acc reg₁ reg₂ old hobs hlook hpk htomb hver
        (fun reps r => (ProbComp.eval (runHonestUpdates S H didStar skStar hk cidSeq sa2Seq
          [m] r)).bind fun r₂ => f (reps ++ r₂.1) r₂.2)
        (by
          intro reps r₁ r₂ hobsR
          simp only [runHonestUpdates_cons, runHonestUpdates_nil, mapRHandler_false_apply,
            Decoder.decode_enc, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
            PMF.pure_bind]
          have hlk := hobsR didStar
          cases h1 : registryLookup r₁ didStar with
          | none =>
              rw [h1] at hlk
              cases h2 : registryLookup r₂ didStar with
              | none => simp [hf _ r₁ r₂ hobsR]
              | some _ => rw [h2] at hlk; cases hlk
          | some o₁ =>
              rw [h1] at hlk
              cases h2 : registryLookup r₂ didStar with
              | none => rw [h2] at hlk; cases hlk
              | some o₂ =>
                  rw [h2] at hlk
                  rcases hlk with ⟨_, hvEq, _, _, htEq⟩
                  by_cases ht : o₁.tombstoned = false
                  · have ht₂ : o₂.tombstoned = false := htEq ▸ ht
                    simp only [ht, ht₂, Bool.not_false, ↓reduceIte, ← hvEq, ProbComp.eval_bind,
                      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
                    refine PMF.bind_congr_on_support _ _ _ fun sig _ => ?_
                    obtain ⟨_, hobsA⟩ := applyRegistryOp_obsEq S.verify hobsR
                      (.update didStar (cidSeq m) (o₁.ver + 1)
                        (H hk (encBackupArtifact (sa2Seq m))) sig)
                    obtain ⟨_, hobsB⟩ := applyRegistryOp_obsEq S.verify (regObsEq_refl_roll r₂)
                      (.update didStar (cidSeq m) (o₁.ver + 1)
                        (H hk (encBackupArtifact (sa2Seq m))) sig)
                    exact hf _ _ _ (regObsEq_trans_roll hobsA (regObsEq_symm_roll hobsB))
                  · have ht₁ : o₁.tombstoned = true := Bool.eq_true_of_not_eq_false ht
                    have ht₂ : o₂.tombstoned = true := htEq ▸ ht₁
                    simp [ht₁, ht₂, hf _ r₁ r₂ hobsR])
      have hlhsEq :
          (ProbComp.eval (runHonestUpdates S H didStar skStar hk cidSeq sa2Seq
            (List.range m) reg₁)).bind
            (fun r₁ => ((ProbComp.eval (runHonestUpdates S H didStar skStar hk cidSeq sa2Seq
              [m] r₁.2)).map
              fun r₂ => (r₁.1 ++ r₂.1, r₂.2)).bind fun r => f (acc ++ r.1) r.2) =
          (ProbComp.eval (runHonestUpdates S H didStar skStar hk cidSeq sa2Seq
            (List.range m) reg₁)).bind
            (fun r₁ => (ProbComp.eval (runHonestUpdates S H didStar skStar hk cidSeq sa2Seq
              [m] r₁.2)).bind
              fun r₂ => f ((acc ++ r₁.1) ++ r₂.1) r₂.2) := by
        refine PMF.bind_congr_on_support _ _ _ fun r₁ _ => ?_
        simp only [PMF.bind_map, Function.comp_def, List.append_assoc]
      rw [hlhsEq, hih]
      have hstInv : ∀ j ≤ limit, ∀ st ∈ (ProbComp.eval (OracleComp.iterate j
          (rollHonestCompactStep S H didStar skStar hk limit cidSeq sa2Seq)
          (0, acc, reg₂))).support,
          st.1 = j ∧ ∃ rec, registryLookup st.2.2 didStar = some rec ∧
            rec.pkOwner = pkStar ∧ rec.tombstoned = false ∧ rec.ver = 1 + j := by
        intro j
        induction j with
        | zero =>
            intro _ st hst
            simp only [OracleComp.iterate_zero, ProbComp.eval_pure,
              PMF.mem_support_pure_iff] at hst
            subst hst
            have hlk := hobs didStar; rw [hlook] at hlk
            cases h2 : registryLookup reg₂ didStar with
            | none => rw [h2] at hlk; cases hlk
            | some o₂ =>
                rw [h2] at hlk
                rcases hlk with ⟨_, hvEq, _, hpkEq, htEq⟩
                exact ⟨rfl, o₂, rfl, hpkEq.symm.trans hpk, htEq.symm.trans htomb,
                  hvEq.symm.trans hver⟩
        | succ k ihk =>
            intro hkLim st hst
            rw [OracleComp.iterate_succ, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hst
            obtain ⟨st0, hst0, hstep⟩ := hst
            obtain ⟨hk0, rec0, hlook0, hpk0, htomb0, hver0⟩ := ihk (by omega) st0 hst0
            rcases st0 with ⟨k0, reps0, reg0⟩
            dsimp only at hk0 hlook0 hpk0 htomb0 hver0
            rw [hk0] at hstep
            have hlt : k < limit := by omega
            have hlv : rec0.ver < 2 + limit := by omega
            simp only [rollHonestCompactStep_eq, hlt, decide_true, ↓reduceIte, hlook0, htomb0,
              Bool.not_false, hlv, Bool.and_self, ProbComp.eval_bind, ProbComp.eval_pure,
              PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hstep
            obtain ⟨sig, hsig, rfl⟩ := hstep
            have hvs := S.verify_sign n pkStar skStar hkeys _ sig hsig
            have hupd : registryLookup (applyRegistryOpCompact S.verify reg0
                (.update didStar (cidSeq k) (rec0.ver + 1)
                  (H hk (encBackupArtifact (sa2Seq k))) sig)).2 didStar =
                some (RegistryRecord.mk (cidSeq k) (rec0.ver + 1)
                  (H hk (encBackupArtifact (sa2Seq k))) pkStar sig false none) := by
              rw [applyRegistryOpCompact_update, hlook0]; dsimp only
              simp [htomb0, hpk0, hvs, registryLookup_registryReplace_eq,
                registryLookup_registrySet_self]
            exact ⟨rfl, _, hupd, rfl, rfl, by dsimp only; omega⟩
      rw [PMF.bind_bind]
      refine PMF.bind_congr_on_support _ _ _ fun st hst => ?_
      obtain ⟨hkm, rec, hlookS, hpkS, htombS, hverS⟩ := hstInv m (by omega) st hst
      rcases st with ⟨kS, repsS, regS⟩
      dsimp only at hkm hlookS hpkS htombS hverS
      rw [hkm]
      have hlt : m < limit := by omega
      have hlv : rec.ver < 2 + limit := by omega
      simp only [runHonestUpdates_cons, runHonestUpdates_nil, mapRHandler_false_apply,
        Decoder.decode_enc, rollHonestCompactStep_eq, hlt, decide_true, ↓reduceIte, hlookS,
        htombS, Bool.not_false, hlv, Bool.and_self, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.bind_bind, PMF.pure_bind]
      refine PMF.bind_congr_on_support _ _ _ fun sig _ => ?_
      obtain ⟨_, hobsStep⟩ := applyRegistryOp_obsEq S.verify (regObsEq_refl_roll regS)
        (.update didStar (cidSeq m) (rec.ver + 1) (H hk (encBackupArtifact (sa2Seq m))) sig)
      exact hf _ _ _ hobsStep

private lemma eval_mapM_honestUpdates_eq (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (n : ℕ) (didStar pkStar skStar hk : List Bool)
    (hkeys : (pkStar, skStar) ∈ (ProbComp.eval (S.keyGen n)).support)
    (cidSeq : ℕ → List Bool) (sa2Seq : ℕ → BackupArtifact)
    (limit replyBound : ℕ)
    (hrepB : ∀ k < limit, ∀ oldVer ≤ 1 + k, ∀ sig,
      sig ∈ (ProbComp.eval (S.sign skStar (authMessage didStar (cidSeq k) (oldVer + 1)
        (H hk (encBackupArtifact (sa2Seq k)))))).support →
      (encPair encNat encBits (oldVer + 1, sig)).length ≤ replyBound) :
    ∀ (ks : List ℕ) (reg : RegistryState) (old : RegistryRecord),
      registryLookup reg didStar = some old → old.pkOwner = pkStar → old.tombstoned = false →
      (∀ k ∈ ks, k < limit) →
      (∀ (i : ℕ) (hi : i < ks.length), old.ver + i ≤ 1 + ks[i]) →
      ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (mapRHandler S didStar skStar))
        ((ks.map fun k => encPair encBits encBits
          (cidSeq k, H hk (encBackupArtifact (sa2Seq k)))).mapM fun q =>
          List.take replyBound <$> ProbOracleComp.query
            (spec := fun _ : Bool × List Bool => List Bool) (false, q))).run (reg, none)) =
      (ProbComp.eval (runHonestUpdates S H didStar skStar hk cidSeq sa2Seq ks reg)).map
        fun r => (r.1, r.2, none) := by
  intro ks
  induction ks with
  | nil =>
      intro reg _ _ _ _ _ _
      simp [runHonestUpdates_nil, OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_pure]
  | cons k tl ih =>
      intro reg old hlook hpk htomb hks hidx
      have hkLim : k < limit := hks k (List.mem_cons_self ..)
      have hk0 : old.ver ≤ 1 + k := by
        have h0 := hidx 0 (by simp)
        simpa using h0
      simp only [List.map_cons, List.mapM_cons, ProbOracleComp.query, OracleComp.interpret_bind,
        OracleComp.interpret_map, OracleComp.interpret_query, OracleComp.interpret_pure,
        OracleComp.sumHandler, StateT.run_bind, StateT.run_map, StateT.run_pure,
        runHonestUpdates_cons, mapRHandler_false_run, mapRHandler_false_apply, Decoder.decode_enc,
        hlook, htomb, Bool.not_false, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_map,
        ProbComp.eval_pure, PMF.bind_bind, PMF.map_bind, PMF.pure_bind, pmf_map_pure_roll]
      refine PMF.bind_congr_on_support _ _ _ fun sig hsig => ?_
      have htake : List.take replyBound (encPair encNat encBits (old.ver + 1, sig)) =
          encPair encNat encBits (old.ver + 1, sig) :=
        List.take_of_length_le (hrepB k hkLim old.ver hk0 sig hsig)
      rw [htake]
      have hvs := S.verify_sign n pkStar skStar hkeys _ sig hsig
      set reg' := (applyRegistryOp S.verify reg
        (.update didStar (cidSeq k) (old.ver + 1)
          (H hk (encBackupArtifact (sa2Seq k))) sig)).2
      have hlook' : registryLookup reg' didStar =
          some (RegistryRecord.mk (cidSeq k) (old.ver + 1)
            (H hk (encBackupArtifact (sa2Seq k))) pkStar sig false none) := by
        dsimp only [reg']; rw [applyRegistryOp_update, hlook]; dsimp only
        simp [htomb, hpk, hvs, registryLookup_registrySet_self]
      have hih := ih reg' _ hlook' rfl rfl (fun x hx => hks x (List.mem_cons_of_mem _ hx))
        (fun i hi => by
          have := hidx (i + 1) (by simp; omega)
          simp only [List.getElem_cons_succ] at this
          dsimp only; omega)
      simp only [ProbOracleComp.query] at hih
      rw [hih, PMF.bind_map]
      rfl

private lemma eval_forwardA_eq_rollWrite (S : WordSignatureScheme) (didStar skStar : List Bool)
    {α : Type} (prog : WordOracleComp Unit α) (st : MapState) :
    (ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (mapRHandler S didStar skStar))
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (fun (req : Unit × List Bool) (_ : Unit) =>
            (fun ans => (ans, ())) <$> (List.take 1 <$>
              ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool)
                (true, req.2))))
        prog).run ())).run st)).map (fun r => (r.1.1, r.2)) =
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (rollWriteHandler S didStar)) prog).run st) := by
  induction prog using OracleComp.induction generalizing st with
  | pure a =>
      simp [OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_pure]
  | query_bind q cont ih =>
      cases q with
      | inl k =>
          have hsq : ProbOracleComp.sample (ProbComp.unifFin k) =
              (OracleComp.query (Sum.inl k) : WordOracleComp Bool (Fin (k + 1))) := by
            simp [ProbOracleComp.sample, ProbComp.unifFin, OracleComp.substitute,
              OracleComp.query, bind_pure]
          simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
            OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_bind, StateT.run_lift,
            hsq, OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_bind,
            ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.map_bind]
          exact PMF.bind_congr_on_support _ _ _ fun x _ => ih x st
      | inr req =>
          rcases st with ⟨reg, forged⟩
          simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
            OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_bind,
            ProbOracleComp.query, forwardWriteHandler_run, OracleComp.interpret_map,
            StateT.run_map, rollWriteHandler_run, mapRHandler_true_run,
            ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
            PMF.bind_map, PMF.pure_bind, Function.comp_def]
          have htake : List.take 1 (encBool (applyRegistryOp S.verify reg
              (decodeRegistryOp req.2)).1) =
              encBool (applyRegistryOp S.verify reg (decodeRegistryOp req.2)).1 := by
            simp [encBool_apply]
          rw [htake]
          exact ih _ _

private lemma pmf_map_bool_true_eq_tsum {α : Type} (p : PMF α) (f : α → Bool) :
    (p.map f) true = ∑' a : α, p a * if f a = true then 1 else 0 := by
  rw [PMF.map, PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases hf : f a = true
  · simp [hf]
  · have hff : f a = false := Bool.eq_false_iff.mpr hf
    simp [hff]

private lemma pmf_tsum_const_mul {α : Type} (p : PMF α) (c : ℝ≥0∞) :
    (∑' a : α, p a * c) = c := by
  rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

/-! ### Theorem 3 (`thm:roll`): Rollback / Tamper Safety -/

/-- **Theorem 3 — Finite-Security Rollback / Tamper Safety (`thm:roll`, `main.tex:722-770`)**.
For any rollback adversary `A`, any `numUpdates n ≥ 1`, any `replyBound n` covering the honest
update replies, and any client registry-view distribution with freshness error at most `ε_fresh n`,
the rollback/tamper advantage is bounded by
`Adv^cr_H(rollToCollisionFinder, n) + Adv^map(rollToMapAdversary, n) + ε_fresh n`. -/
theorem theorem_rollback_safety (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool)
    (didStar initCid initCommit : ℕ → List Bool)
    (numUpdates replyBound : ℕ → ℕ)
    (cidSeq : ℕ → ℕ → List Bool) (sa2Seq : ℕ → ℕ → BackupArtifact)
    (clientView : ℕ → List Bool → RegistryState → ProbComp (Option RegistryRecord))
    (ε_fresh : ℕ → ℝ≥0)
    (A : RollbackAdversary) (n : ℕ)
    (hPos : 1 ≤ numUpdates n)
    (hrepB : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      ∀ hk, hk.length = n → ∀ k < numUpdates n, ∀ oldVer ≤ 1 + k,
      ∀ sig ∈ (ProbComp.eval (S.sign keys.2 (authMessage (didStar n) (cidSeq n k) (oldVer + 1)
        (H hk (encBackupArtifact (sa2Seq n k)))))).support,
      (encPair encNat encBits (oldVer + 1, sig)).length ≤ replyBound n)
    (hFresh : ∀ hk, hk.length = n → ∀ reg : RegistryState,
      ((ProbComp.eval (clientView n hk reg)).map
        fun v => decide (v ≠ registryLookup reg (didStar n))) true ≤ (ε_fresh n : ℝ≥0∞)) :
    rollAdvantage S H didStar initCid initCommit numUpdates cidSeq sa2Seq clientView A n ≤
    Game.succProbability (ProbComp.eval (collisionGame H (fun _ _ => true)
      (rollToCollisionFinder S H didStar initCid initCommit numUpdates cidSeq sa2Seq A) n)) +
    mapRAdvantage S didStar initCid initCommit
      (rollToMapAdversary H numUpdates replyBound cidSeq sa2Seq A) n +
    ε_fresh n := by
  let targetBytes := encBackupArtifact (sa2Seq n (numUpdates n - 1))
  let jointRun (hk pkStar skStar initSig : List Bool) :
      ProbComp (List Bool × MapState) := do
    let initReg :=
      (applyRegistryOp S.verify []
        (.create (didStar n) (initCid n) (initCommit n) pkStar initSig)).2
    let (replies, regAfter) ←
      runHonestUpdates S H (didStar n) skStar hk (cidSeq n) (sa2Seq n)
        (List.range (numUpdates n)) initReg
    let view := encRollView (hk, didStar n, pkStar, initSig, replies)
    (OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (rollWriteHandler S (didStar n)))
      (A n view)).run (regAfter, none)
  -- Step 1: Express `mapRGame` on `rollToMapAdversary` over `jointRun`.
  have hmapEq :
      ProbComp.eval (mapRGame S didStar initCid initCommit
        (rollToMapAdversary H numUpdates replyBound cidSeq sa2Seq A) n) =
      (ProbComp.eval (BitString.sampleList n)).bind fun hk =>
        (ProbComp.eval (S.keyGen n)).bind fun keys =>
          (ProbComp.eval (S.sign keys.2
            (authMessage (didStar n) (initCid n) 1 (initCommit n)))).bind fun initSig =>
            (ProbComp.eval (jointRun hk keys.1 keys.2 initSig)).map fun out => out.2.2.isSome := by
    simp only [mapRGame_eq, rollToMapAdversary_eq, ProbComp.eval_bind, ProbComp.eval_pure]
    symm
    rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
    rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun initSig hinitSig => ?_
    have hvs0 := S.verify_sign n keys.1 keys.2 hkeys _ initSig hinitSig
    set initReg := (applyRegistryOp S.verify []
      (.create (didStar n) (initCid n) (initCommit n) keys.1 initSig)).2
    have hlook0 : registryLookup initReg (didStar n) =
        some (RegistryRecord.mk (initCid n) 1 (initCommit n) keys.1 initSig false none) := by
      have hnil : registryLookup [] (didStar n) = none := rfl
      dsimp only [initReg]; rw [applyRegistryOp_create, hnil]
      simp [hvs0, registryLookup_registrySet_self]
    simp only [Decoder.decode_enc, OracleComp.interpret_bind, OracleComp.interpret_pure,
      StateT.run_bind, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
      PMF.pure_bind]
    have hsamp : ∀ (p : ProbComp (List Bool)),
        (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (mapRHandler S (didStar n) keys.2))
          (ProbOracleComp.sample p)).run (initReg, none) =
        (fun x => (x, initReg, none)) <$> p := by
      intro p
      induction p using OracleComp.induction with
      | pure a => simp [ProbOracleComp.sample]
      | query_bind k cont ih =>
          have hq : ProbOracleComp.sample (ProbComp.unifFin k) =
              (OracleComp.query (Sum.inl k) : WordOracleComp Bool (Fin (k + 1))) := by
            simp [ProbOracleComp.sample, ProbComp.unifFin, OracleComp.substitute,
              OracleComp.query, bind_pure]
          have hq' : (OracleComp.query k : ProbComp (Fin (k + 1))) = ProbComp.unifFin k := rfl
          simp only [PFunctor.FreeM.bind_eq_bind, hq', ProbOracleComp.sample_bind,
            OracleComp.interpret_bind, StateT.run_bind, hq, OracleComp.interpret_query,
            OracleComp.sumHandler, StateT.run_lift, bind_assoc, pure_bind, map_eq_bind_pure_comp]
          congr 1; funext x; simpa only [map_eq_bind_pure_comp] using ih x
    rw [hsamp, ProbComp.eval_map, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun hk hhk => ?_
    have hhkL : hk.length = n := BitString.length_of_mem_support_uniformList
      (BitString.eval_sampleList n ▸ hhk)
    dsimp only [Function.comp_def, jointRun]
    rw [eval_mapM_honestUpdates_eq S H n (didStar n) keys.1 keys.2 hk hkeys (cidSeq n) (sa2Seq n)
      (numUpdates n) (replyBound n)
      (fun k hkLim oldVer hle sig hsig => hrepB keys hkeys hk hhkL k hkLim oldVer hle sig hsig)
      (List.range (numUpdates n)) initReg _ hlook0 rfl rfl
      (fun k hkM => List.mem_range.mp hkM) (fun i hi => by simp [List.getElem_range])]
    simp only [ProbComp.eval_bind, PMF.map_bind, PMF.bind_map, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun r _ => ?_
    have hfwd := congrArg (PMF.map fun x : List Bool × MapState => x.2.2.isSome)
      (eval_forwardA_eq_rollWrite S (didStar n) keys.2
        (A n (encRollView (hk, didStar n, keys.1, initSig, r.1))) (r.2, none))
    simpa only [PMF.map_comp, PMF.map, PMF.bind_bind, PMF.pure_bind,
      Function.comp_def] using hfwd.symm
  -- Step 2: Express `collisionGame` on `rollToCollisionFinder` over `jointRun`.
  have hcolEq :
      ProbComp.eval (collisionGame H (fun _ _ => true)
        (rollToCollisionFinder S H didStar initCid initCommit numUpdates cidSeq sa2Seq A) n) =
      (ProbComp.eval (BitString.sampleList n)).bind fun hk =>
        (ProbComp.eval (S.keyGen n)).bind fun keys =>
          (ProbComp.eval (S.sign keys.2
            (authMessage (didStar n) (initCid n) 1 (initCommit n)))).bind fun initSig =>
            (ProbComp.eval (jointRun hk keys.1 keys.2 initSig)).map fun out =>
              isCollision H (fun _ _ => true) n hk targetBytes out.1 := by
    simp only [collisionGame, rollToCollisionFinder_eq, jointRun, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.map_bind]
    refine PMF.bind_congr_on_support _ _ _ fun hk _ => ?_
    refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
    refine PMF.bind_congr_on_support _ _ _ fun initSig hinitSig => ?_
    have hvs0 := S.verify_sign n keys.1 keys.2 hkeys _ initSig hinitSig
    set initReg₁ := (applyRegistryOp S.verify []
      (.create (didStar n) (initCid n) (initCommit n) keys.1 initSig)).2
    set initReg₂ := (applyRegistryOpCompact S.verify []
      (.create (didStar n) (initCid n) (initCommit n) keys.1 initSig)).2
    obtain ⟨_, hobs0⟩ := applyRegistryOp_obsEq S.verify (regObsEq_refl_roll [])
      (.create (didStar n) (initCid n) (initCommit n) keys.1 initSig)
    have hlook0 : registryLookup initReg₁ (didStar n) =
        some (RegistryRecord.mk (initCid n) 1 (initCommit n) keys.1 initSig false none) := by
      have hnil : registryLookup [] (didStar n) = none := rfl
      dsimp only [initReg₁]; rw [applyRegistryOp_create, hnil]
      simp [hvs0, registryLookup_registrySet_self]
    let runDelivered (reps : List (List Bool)) (reg : RegistryState) : PMF (List Bool) :=
      (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (rollWriteHandler S (didStar n)))
        (A n (encRollView (hk, didStar n, keys.1, initSig, reps)))).run (reg, none))).map Prod.fst
    have hrunObs : ∀ reps r₁ r₂, RegObsEq r₁ r₂ → runDelivered reps r₁ = runDelivered reps r₂ := by
      intro reps r₁ r₂ hobsR
      exact (eval_rollWrite_obsEq S (didStar n) _ r₁ r₂ hobsR).trans
        (eval_rollWrite_obsEq S (didStar n) _ r₂ r₂ (regObsEq_refl_roll r₂)).symm
    have hcoup := eval_honestCompact_couples_roll S H n (didStar n) keys.1 keys.2 hk hkeys
      (cidSeq n) (sa2Seq n) (numUpdates n) (numUpdates n) le_rfl [] initReg₁ initReg₂ _ hobs0
      hlook0 rfl rfl rfl runDelivered hrunObs
    have hmapCoup := congrArg (PMF.map (isCollision H (fun _ _ => true) n hk targetBytes)) hcoup
    simp only [List.nil_append, PMF.map_bind] at hmapCoup
    have hEqL :
        ((ProbComp.eval (runHonestUpdates S H (didStar n) keys.2 hk (cidSeq n) (sa2Seq n)
          (List.range (numUpdates n)) initReg₁)).bind fun r =>
          (runDelivered r.1 r.2).map (isCollision H (fun _ _ => true) n hk targetBytes)) =
        ((ProbComp.eval (runHonestUpdates S H (didStar n) keys.2 hk (cidSeq n) (sa2Seq n)
          (List.range (numUpdates n)) initReg₁)).bind fun r =>
          (ProbComp.eval ((OracleComp.interpret
            (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
              (rollWriteHandler S (didStar n)))
            (A n (encRollView (hk, didStar n, keys.1, initSig, r.1)))).run (r.2, none))).map
            fun out => isCollision H (fun _ _ => true) n hk targetBytes out.1) := by
      refine PMF.bind_congr_on_support _ _ _ fun r _ => ?_
      simp [runDelivered, PMF.map_comp, Function.comp_def]
    have hEqR :
        ((ProbComp.eval (OracleComp.iterate (numUpdates n)
          (rollHonestCompactStep S H (didStar n) keys.2 hk (numUpdates n) (cidSeq n) (sa2Seq n))
          (0, [], initReg₂))).bind fun st =>
          (runDelivered st.2.1 st.2.2).map (isCollision H (fun _ _ => true) n hk targetBytes)) =
        ((ProbComp.eval (OracleComp.iterate (numUpdates n)
          (rollHonestCompactStep S H (didStar n) keys.2 hk (numUpdates n) (cidSeq n) (sa2Seq n))
          (0, [], initReg₂))).bind fun st =>
          (ProbComp.eval ((OracleComp.interpret
            (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
              (rollWriteCompactHandler S))
            (A n (encRollView (hk, didStar n, keys.1, initSig, st.2.1)))).run st.2.2)).bind
            fun out => PMF.pure (isCollision H (fun _ _ => true) n hk targetBytes out.1)) := by
      refine PMF.bind_congr_on_support _ _ _ fun st _ => ?_
      dsimp only [runDelivered]
      rw [eval_rollWrite_obsEq S (didStar n) _ st.2.2 st.2.2 (regObsEq_refl_roll st.2.2),
        PMF.map_comp, PMF.map]
      rfl
    exact hEqR.symm.trans (hmapCoup.symm.trans hEqL)
  -- Step 3: 3-way union bound over the shared `jointRun` distribution.
  rw [← ENNReal.coe_le_coe]
  simp only [rollAdvantage_eq, mapRAdvantage_eq, Game.succProbability, ENNReal.coe_add,
    ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
  rw [hmapEq, hcolEq]
  have hrollEq :
      ProbComp.eval (rollGame S H didStar initCid initCommit numUpdates cidSeq sa2Seq
        clientView A n) =
      (ProbComp.eval (BitString.sampleList n)).bind fun hk =>
        (ProbComp.eval (S.keyGen n)).bind fun keys =>
          (ProbComp.eval (S.sign keys.2
            (authMessage (didStar n) (initCid n) 1 (initCommit n)))).bind fun initSig =>
            (ProbComp.eval (jointRun hk keys.1 keys.2 initSig)).bind fun out =>
              (ProbComp.eval (clientView n hk out.2.1)).map fun v =>
                rollWin H hk targetBytes v out.1 := by
    simp only [rollGame_eq, jointRun, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
      PMF.map, Function.comp_def]
    rfl
  rw [hrollEq]
  have hboundInner : ∀ hk ∈ (ProbComp.eval (BitString.sampleList n)).support,
      ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      ∀ initSig ∈ (ProbComp.eval (S.sign keys.2
        (authMessage (didStar n) (initCid n) 1 (initCommit n)))).support,
      ((ProbComp.eval (jointRun hk keys.1 keys.2 initSig)).bind fun out =>
        (ProbComp.eval (clientView n hk out.2.1)).map fun v =>
          rollWin H hk targetBytes v out.1) true ≤
      ((ProbComp.eval (jointRun hk keys.1 keys.2 initSig)).map fun out =>
        isCollision H (fun _ _ => true) n hk targetBytes out.1) true +
      ((ProbComp.eval (jointRun hk keys.1 keys.2 initSig)).map fun out =>
        out.2.2.isSome) true +
      (ε_fresh n : ℝ≥0∞) := by
    intro hk hhk keys hkeys initSig hinitSig
    have hhkL : hk.length = n := BitString.length_of_mem_support_uniformList
      (BitString.eval_sampleList n ▸ hhk)
    have hvs0 := S.verify_sign n keys.1 keys.2 hkeys _ initSig hinitSig
    set μ := ProbComp.eval (jointRun hk keys.1 keys.2 initSig)
    rw [PMF.bind_apply, pmf_map_bool_true_eq_tsum, pmf_map_bool_true_eq_tsum,
      ← pmf_tsum_const_mul μ (ε_fresh n : ℝ≥0∞), ← tsum_add, ← tsum_add]
    refine tsum_le_tsum fun out => ?_
    by_cases hmem : out ∈ μ.support
    · rw [← mul_add, ← mul_add]
      refine mul_le_mul_right ?_ (μ out)
      cases hf : out.2.2 with
      | some f =>
          simp only [Option.isSome_some, ↓reduceIte]
          calc ((ProbComp.eval (clientView n hk out.2.1)).map
                fun v => rollWin H hk targetBytes v out.1) true
              ≤ 1 := PMF.coe_le_one _ true
            _ ≤ (if isCollision H (fun _ _ => true) n hk targetBytes out.1 = true then 1 else 0) +
                1 + (ε_fresh n : ℝ≥0∞) := by
                calc (1 : ℝ≥0∞) ≤ 0 + 1 := by simp
                  _ ≤ (if isCollision H (fun _ _ => true) n hk targetBytes out.1 = true
                        then 1 else 0) + 1 := add_le_add_left (zero_le : (0 : ℝ≥0∞) ≤ _) 1
                  _ ≤ _ := le_self_add
      | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, add_zero]
          -- Recover the honest final record at `didStar n`.
          have hmem' : out ∈ (ProbComp.eval (jointRun hk keys.1 keys.2 initSig)).support := hmem
          dsimp only [jointRun] at hmem'
          rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hmem'
          obtain ⟨r, hr, houtA⟩ := hmem'
          set initReg := (applyRegistryOp S.verify []
            (.create (didStar n) (initCid n) (initCommit n) keys.1 initSig)).2
          have hlook0 : registryLookup initReg (didStar n) =
              some (RegistryRecord.mk (initCid n) 1 (initCommit n) keys.1 initSig false none) := by
            have hnil : registryLookup [] (didStar n) = none := rfl
            dsimp only [initReg]; rw [applyRegistryOp_create, hnil]
            simp [hvs0, registryLookup_registrySet_self]
          obtain ⟨recAfter, hlookA, _, htombA, _, hcomA⟩ :=
            runHonestUpdates_mem_support_range S H n (didStar n) keys.1 keys.2 hk hkeys
              (cidSeq n) (sa2Seq n) (numUpdates n) initReg _ hlook0 rfl rfl r hr
          have hcomTgt : recAfter.commit = H hk targetBytes := hcomA (by omega)
          have hpres := rollWriteHandler_preserves_didStar_of_none S (didStar n) _ r.2 out houtA hf
          have hlookFinal : registryLookup out.2.1 (didStar n) = some recAfter :=
            hpres.trans hlookA
          set ν := ProbComp.eval (clientView n hk out.2.1)
          have hfresh := hFresh hk hhkL out.2.1
          rw [pmf_map_bool_true_eq_tsum]
          have hstep :
              (∑' v : Option RegistryRecord,
                ν v * if rollWin H hk targetBytes v out.1 = true then 1 else 0) ≤
              (if isCollision H (fun _ _ => true) n hk targetBytes out.1 = true then 1 else 0) +
              ((ν.map fun v => decide (v ≠ registryLookup out.2.1 (didStar n))) true) := by
            rw [pmf_map_bool_true_eq_tsum,
              ← pmf_tsum_const_mul ν
                (if isCollision H (fun _ _ => true) n hk targetBytes out.1 = true then 1 else 0),
              ← tsum_add]
            refine tsum_le_tsum fun v => ?_
            rw [← mul_add]
            refine mul_le_mul_right ?_ (ν v)
            by_cases hwin : rollWin H hk targetBytes v out.1 = true
            · simp only [hwin, ↓reduceIte]
              by_cases hv : v = registryLookup out.2.1 (didStar n)
              · subst hv
                rw [hlookFinal] at hwin
                simp only [rollWin_eq, clientAccepts_some, htombA, Bool.not_false, Bool.true_and,
                  Bool.and_eq_true, beq_iff_eq, bne_iff_ne, hcomTgt] at hwin
                have hcol : isCollision H (fun _ _ => true) n hk targetBytes out.1 = true := by
                  rw [isCollision_eq_true_iff]
                  exact ⟨rfl, rfl, hwin.2.symm, hwin.1.symm⟩
                simp [hcol]
              · simp [hv]
            · simp [hwin]
          exact hstep.trans (add_le_add_right hfresh _)
    · have hzero : μ out = 0 := by simpa [PMF.mem_support_iff] using hmem
      simp [hzero]
  -- Integrate `hboundInner` over `hk`, `keys`, `initSig`.
  have hint3 : ∀ hk ∈ (ProbComp.eval (BitString.sampleList n)).support,
      ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      ((ProbComp.eval (S.sign keys.2
        (authMessage (didStar n) (initCid n) 1 (initCommit n)))).bind fun initSig =>
          (ProbComp.eval (jointRun hk keys.1 keys.2 initSig)).bind fun out =>
            (ProbComp.eval (clientView n hk out.2.1)).map fun v =>
              rollWin H hk targetBytes v out.1) true ≤
      ((ProbComp.eval (S.sign keys.2
        (authMessage (didStar n) (initCid n) 1 (initCommit n)))).bind fun initSig =>
          (ProbComp.eval (jointRun hk keys.1 keys.2 initSig)).map fun out =>
            isCollision H (fun _ _ => true) n hk targetBytes out.1) true +
      ((ProbComp.eval (S.sign keys.2
        (authMessage (didStar n) (initCid n) 1 (initCommit n)))).bind fun initSig =>
          (ProbComp.eval (jointRun hk keys.1 keys.2 initSig)).map fun out =>
            out.2.2.isSome) true +
      (ε_fresh n : ℝ≥0∞) := by
    intro hk hhk keys hkeys
    set p₃ := ProbComp.eval (S.sign keys.2 (authMessage (didStar n) (initCid n) 1 (initCommit n)))
    rw [PMF.bind_apply, PMF.bind_apply, PMF.bind_apply,
      ← pmf_tsum_const_mul p₃ (ε_fresh n : ℝ≥0∞), ← tsum_add, ← tsum_add]
    refine tsum_le_tsum fun initSig => ?_
    by_cases hmem : initSig ∈ p₃.support
    · rw [← mul_add, ← mul_add]
      exact mul_le_mul_right (hboundInner hk hhk keys hkeys initSig hmem) (p₃ initSig)
    · have hzero : p₃ initSig = 0 := by simpa [PMF.mem_support_iff] using hmem
      simp [hzero]
  have hint2 : ∀ hk ∈ (ProbComp.eval (BitString.sampleList n)).support,
      ((ProbComp.eval (S.keyGen n)).bind fun keys =>
        (ProbComp.eval (S.sign keys.2
          (authMessage (didStar n) (initCid n) 1 (initCommit n)))).bind fun initSig =>
            (ProbComp.eval (jointRun hk keys.1 keys.2 initSig)).bind fun out =>
              (ProbComp.eval (clientView n hk out.2.1)).map fun v =>
                rollWin H hk targetBytes v out.1) true ≤
      ((ProbComp.eval (S.keyGen n)).bind fun keys =>
        (ProbComp.eval (S.sign keys.2
          (authMessage (didStar n) (initCid n) 1 (initCommit n)))).bind fun initSig =>
            (ProbComp.eval (jointRun hk keys.1 keys.2 initSig)).map fun out =>
              isCollision H (fun _ _ => true) n hk targetBytes out.1) true +
      ((ProbComp.eval (S.keyGen n)).bind fun keys =>
        (ProbComp.eval (S.sign keys.2
          (authMessage (didStar n) (initCid n) 1 (initCommit n)))).bind fun initSig =>
            (ProbComp.eval (jointRun hk keys.1 keys.2 initSig)).map fun out =>
              out.2.2.isSome) true +
      (ε_fresh n : ℝ≥0∞) := by
    intro hk hhk
    set p₂ := ProbComp.eval (S.keyGen n)
    rw [PMF.bind_apply, PMF.bind_apply, PMF.bind_apply,
      ← pmf_tsum_const_mul p₂ (ε_fresh n : ℝ≥0∞), ← tsum_add, ← tsum_add]
    refine tsum_le_tsum fun keys => ?_
    by_cases hmem : keys ∈ p₂.support
    · rw [← mul_add, ← mul_add]
      exact mul_le_mul_right (hint3 hk hhk keys hmem) (p₂ keys)
    · have hzero : p₂ keys = 0 := by simpa [PMF.mem_support_iff] using hmem
      simp [hzero]
  set p₁ := ProbComp.eval (BitString.sampleList n)
  rw [PMF.bind_apply, PMF.bind_apply, PMF.bind_apply,
    ← pmf_tsum_const_mul p₁ (ε_fresh n : ℝ≥0∞), ← tsum_add, ← tsum_add]
  refine tsum_le_tsum fun hk => ?_
  by_cases hmem : hk ∈ p₁.support
  · rw [← mul_add, ← mul_add]
    exact mul_le_mul_right (hint2 hk hmem) (p₁ hk)
  · have hzero : p₁ hk = 0 := by simpa [PMF.mem_support_iff] using hmem
    simp [hzero]

/-- **Theorem 3 — Existential PPT Reduction (`thm:roll`, `main.tex:722-770`)**.
For every uniform strict oracle-PPT rollback adversary `A`, there exist a uniform strict
oracle-PPT mapping-integrity adversary `B` and a uniform strict PPT collision finder `C` such that
for all `n`,
`Adv^roll_A(n) ≤ Adv^cr_H(C, n) + Adv^map_B(n) + ε_fresh n`. -/
theorem theorem_rollback_safety_exists (S : WordSignatureScheme)
    {H : List Bool → List Bool → List Bool}
    {didStar initCid initCommit : ℕ → List Bool}
    {numUpdates : ℕ → ℕ} {cidSeq : ℕ → ℕ → List Bool} {sa2Seq : ℕ → ℕ → BackupArtifact}
    (clientView : ℕ → List Bool → RegistryState → ProbComp (Option RegistryRecord))
    (ε_fresh : ℕ → ℝ≥0)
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
    {A : RollbackAdversary} (hA : IsOraclePPT encBits A)
    (hPos : ∀ n, 1 ≤ numUpdates n)
    (hFresh : ∀ n hk, hk.length = n → ∀ reg : RegistryState,
      ((ProbComp.eval (clientView n hk reg)).map
        fun v => decide (v ≠ registryLookup reg (didStar n))) true ≤ (ε_fresh n : ℝ≥0∞)) :
    ∃ (B : MapRAdversary), IsOraclePPT (encFinEnum Unit) B ∧
      ∃ (C : CollisionFinder), IsPPT (encPair encBits encBits) C ∧
        ∀ n, rollAdvantage S H didStar initCid initCommit numUpdates cidSeq sa2Seq clientView A n ≤
          Game.succProbability (ProbComp.eval (collisionGame H (fun _ _ => true) C n)) +
          mapRAdvantage S didStar initCid initCommit B n +
          ε_fresh n := by
  obtain ⟨sigBound, hsigPoly, hsigBound⟩ := S.toSignatureScheme.exists_sign_length_bound
  obtain ⟨cs, ds, hlenS⟩ := hsigPoly.polyBounded_length.exists_le
  obtain ⟨cnum, dnum, hlenNum⟩ := hnum.polyBounded_length.exists_le
  obtain ⟨cdid, ddid, hlenDid⟩ := hdid.polyBounded_length.exists_le
  obtain ⟨ccid, dcid, hlenCid⟩ := hcid.polyBounded_length.exists_le
  obtain ⟨csa, dsa, hlenSa⟩ := hsa2.polyBounded_length.exists_le
  obtain ⟨cH, dH, hlenH⟩ := hH.polyBounded_length.exists_le
  let numB (n : ℕ) := cnum * (n + 1) ^ dnum
  let didB (n : ℕ) := cdid * (n + 1) ^ ddid
  let cidB (n : ℕ) := ccid * (2 * n + 1 + numB n + 1) ^ dcid
  let saB (n : ℕ) := csa * (2 * n + 1 + numB n + 1) ^ dsa
  let comB (n : ℕ) := cH * (2 * n + 1 + saB n + 1) ^ dH
  let msgB (n : ℕ) := 2 * didB n + 2 * cidB n + 2 * (2 + numB n) + comB n + 20
  let sB (n : ℕ) := cs * (2 * n + 1 + msgB n + 1) ^ ds
  let replyBound (n : ℕ) := 2 * (2 + numB n) + 1 + sB n
  have hrepPoly : ComputableInPolyTime replyBound encUnary encUnary := by
    dsimp only [replyBound, sB, msgB, comB, saB, cidB, didB, numB]
    polytime
  refine ⟨rollToMapAdversary H numUpdates replyBound cidSeq sa2Seq A,
    isOraclePPT_rollToMapAdversary hH hnum hrepPoly hcid hsa2 hA,
    rollToCollisionFinder S H didStar initCid initCommit numUpdates cidSeq sa2Seq A,
    isPPT_rollToCollisionFinder S hH hdid hinitCid hinitCommit hnum hcid hsa2 hA, fun n => ?_⟩
  refine theorem_rollback_safety S H didStar initCid initCommit numUpdates replyBound cidSeq sa2Seq
    clientView ε_fresh A n (hPos n) ?_ (hFresh n)
  intro keys hkeys hk hhkL k hkLt oldVer holdLe sig hsig
  have hnumL : numUpdates n ≤ numB n := by
    simpa [numB, encUnary_apply, List.length_replicate] using hlenNum n
  have hdidL : (didStar n).length ≤ didB n := by
    simpa [didB, encUnary_apply, List.length_replicate, encBits_apply] using hlenDid n
  have hcidL : (cidSeq n k).length ≤ cidB n := by
    have h1 := hlenCid (n, k)
    simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply] at h1
    exact h1.trans (Nat.mul_le_mul_left ccid (Nat.pow_le_pow_left (by omega) dcid))
  have hsaL : (encBackupArtifact (sa2Seq n k)).length ≤ saB n := by
    have h1 := hlenSa (n, k)
    simp only [length_encPair, encUnary_apply, List.length_replicate] at h1
    exact h1.trans (Nat.mul_le_mul_left csa (Nat.pow_le_pow_left (by omega) dsa))
  have hcomL : (H hk (encBackupArtifact (sa2Seq n k))).length ≤ comB n := by
    have h1 := hlenH (hk, encBackupArtifact (sa2Seq n k))
    simp only [length_encPair, encBits_apply] at h1
    exact h1.trans (Nat.mul_le_mul_left cH (Nat.pow_le_pow_left (by omega) dH))
  have hnatL : (encNat (oldVer + 1)).length ≤ 2 + numB n := by
    have hsz : (encNat (oldVer + 1)).length ≤ oldVer + 1 := by
      rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
    omega
  have hmsgL : (authMessage (didStar n) (cidSeq n k) (oldVer + 1)
      (H hk (encBackupArtifact (sa2Seq n k)))).length ≤ msgB n := by
    rw [authMessage_eq_encPair]
    dsimp only [msgB]
    simp only [length_encPair, encBits_apply, encBool_apply, List.length_singleton]
    omega
  have hsigL : sig.length ≤ sB n := by
    have hs1 := hsigBound n keys hkeys _ sig hsig
    have hs2 := hlenS (n, (authMessage (didStar n) (cidSeq n k) (oldVer + 1)
      (H hk (encBackupArtifact (sa2Seq n k)))).length)
    simp only [length_encPair, encUnary_apply, List.length_replicate] at hs2
    exact hs1.trans (hs2.trans (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (by omega) ds)))
  simp only [length_encPair, encBits_apply]
  dsimp only [replyBound]
  omega

/-- **Theorem 3 — Asymptotic Rollback and Tamper Safety (`thm:roll`, `main.tex:722-770`)**.
If `H` is collision-resistant, `S` is EUF-CMA secure, and the client's registry-read freshness
error `ε_fresh` is negligible, then every uniform strict oracle-PPT adversary has negligible
rollback/tamper advantage in `G_roll`. -/
theorem theorem_rollback_safety_negligible (S : WordSignatureScheme)
    {H : List Bool → List Bool → List Bool}
    (hCR : CollisionResistant H) (hEUF : S.EUFCMA)
    {didStar initCid initCommit : ℕ → List Bool}
    {numUpdates : ℕ → ℕ} {cidSeq : ℕ → ℕ → List Bool} {sa2Seq : ℕ → ℕ → BackupArtifact}
    (clientView : ℕ → List Bool → RegistryState → ProbComp (Option RegistryRecord))
    {ε_fresh : ℕ → ℝ≥0} (hFreshNeg : Negligible ε_fresh)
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
    {A : RollbackAdversary} (hA : IsOraclePPT encBits A)
    (hPos : ∀ n, 1 ≤ numUpdates n)
    (hFresh : ∀ n hk, hk.length = n → ∀ reg : RegistryState,
      ((ProbComp.eval (clientView n hk reg)).map
        fun v => decide (v ≠ registryLookup reg (didStar n))) true ≤ (ε_fresh n : ℝ≥0∞)) :
    Negligible (rollAdvantage S H didStar initCid initCommit numUpdates cidSeq sa2Seq
      clientView A) := by
  obtain ⟨B, hBPPT, C, hCPPT, hle⟩ := theorem_rollback_safety_exists S clientView ε_fresh
    hH hdid hinitCid hinitCommit hnum hcid hsa2 hA hPos hFresh
  have hColNeg : Negligible (fun n => Game.succProbability
      (ProbComp.eval (collisionGame H (fun _ _ => true) C n))) :=
    hCR.negligible C hCPPT
  have hMapNeg : Negligible (mapRAdvantage S didStar initCid initCommit B) :=
    theorem_mapping_integrity_random_key_negligible S hEUF hdid hinitCid hinitCommit hBPPT
  exact negligible_of_le ((hColNeg.add hMapNeg).add hFreshNeg) hle

end Papers.arxiv_2603_02690
