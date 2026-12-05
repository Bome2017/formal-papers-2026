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

public import Papers.arxiv_2603_02690.OptionAMappingIntegrityPrf

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Probabilistic.Memoize
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Languages.Probabilistic.QueryCount
import CslibFrontier.Probability.PMF.Bind

/-!
# Option A Real-Game Coupling and Inverter Equivalence (Remark 3)

This module proves the three real-game bridge lemmas for the Option A HMAC-based mapping-integrity
instantiation (Remark 3, `main.tex:714-720`):

* `eval_mapOptAGame_eq_stopped`: absorbing-stopped equivalence between `mapOptAHandler` and
  `mapOptAStoppedHandler`.
* `runMapOptAMonitor_eq_runKdfMonitor`: exact distributional agreement between
  `mapOptAMonitorHandler` and `kdfMonitorHandler`.
* `decoupledOptA_le_prfRealGame`: domination of the decoupled Option A game by `prfRealGame` on
  `mapOptAToPrfDistinguisher`.

## Main results

* `Papers.arxiv_2603_02690.eval_mapOptAGame_eq_stopped`
* `Papers.arxiv_2603_02690.runMapOptAMonitor_eq_runKdfMonitor`
* `Papers.arxiv_2603_02690.decoupledOptA_le_prfRealGame`
-/

public section

namespace Papers.arxiv_2603_02690

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

private lemma pmf_map_pure {α β : Type} (f : α → β) (a : α) :
    (PMF.pure a).map f = PMF.pure (f a) := by
  simp [PMF.map]

private lemma regObsEq_refl_optA (s : RegistryState) : RegObsEq s s := by
  intro d; cases registryLookup s d <;> simp [recObsEq_refl]

private lemma regObsEq_symm_optA {s₁ s₂ : RegistryState} (h : RegObsEq s₁ s₂) : RegObsEq s₂ s₁ := by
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

private lemma regObsEq_trans_optA {s₁ s₂ s₃ : RegistryState}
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

private lemma applyRegistryOpCompact_snd_of_false
    (verify : List Bool → List Bool → List Bool → Bool) (reg : RegistryState) (op : RegistryOp)
    (h : (applyRegistryOpCompact verify reg op).1 = false) :
    (applyRegistryOpCompact verify reg op).2 = reg := by
  cases op with
  | create d c m p a =>
      rw [applyRegistryOpCompact_create] at h ⊢
      cases hl : registryLookup reg d with
      | none => rw [hl] at h; dsimp only at h ⊢; split_ifs at h ⊢; simp_all
      | some _ => rfl
  | update d c v m a =>
      rw [applyRegistryOpCompact_update] at h ⊢
      cases hl : registryLookup reg d with
      | none => rfl
      | some _ => rw [hl] at h; dsimp only at h ⊢; split_ifs at h ⊢; simp_all
  | delete d v rd a =>
      rw [applyRegistryOpCompact_delete] at h ⊢
      cases hl : registryLookup reg d with
      | none => rfl
      | some _ => rw [hl] at h; dsimp only at h ⊢; split_ifs at h ⊢; simp_all

private lemma stateT_run_eval {σ α : Type} (f : σ → ProbComp (α × σ)) (s : σ) :
    StateT.run (fun x => ProbComp.eval (f x)) s = ProbComp.eval (f s) := rfl

/-! ### Absorbing-Stopped Equivalence for Option A -/

private lemma eval_runKdf_as_interpret_optA {E α : Type} (n : ℕ)
    (extra : Bool × List Bool → StateT E ProbComp (List Bool))
    (prog : WordOracleComp (Bool ⊕ Bool) α) (cA cH : KdfCache) (e : E) :
    ProbComp.eval (runKdf n extra prog cA cH e) =
      (OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbComp.unifOracle k))
          (fun req s => ProbComp.eval (kdfHandler n extra req s)))
        prog).run (cA, cH, e) := by
  rw [runKdf_eq, ProbOracleComp.eval_runState, ProbOracleComp.runWith_eq_run_interpret]

private lemma runKdf_forged_stays_some_optA (n : ℕ)
    (extra : Bool × List Bool → StateT MapState ProbComp (List Bool))
    (hpres : ∀ req reg f r, r ∈ (ProbComp.eval (extra req (reg, some f))).support →
      ∃ f', r.2.2 = some f')
    {α : Type} (prog : WordOracleComp (Bool ⊕ Bool) α) (cA cH : KdfCache)
    (reg : RegistryState) (f : List Bool × List Bool) :
    (ProbComp.eval (runKdf n extra prog cA cH (reg, some f))).map
      (fun r => r.2.2.2.2.isSome) = PMF.pure true := by
  rw [eval_runKdf_as_interpret_optA]
  induction prog using OracleComp.induction generalizing cA cH reg f with
  | pure a => simp
  | query_bind q cont ih =>
      cases q with
      | inl k =>
          simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
            OracleComp.run_interpret_query, OracleComp.sumHandler, StateT.lift,
            PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
            PMF.map_bind]
          exact (PMF.bind_congr_on_support _ _ _ fun x _ => ih x cA cH reg f).trans
            (PMF.bind_const _ _)
      | inr req =>
          rcases req with ⟨ch, arg⟩
          cases ch with
          | inl kdfCh =>
              simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
                OracleComp.run_interpret_query, OracleComp.sumHandler, eval_kdfHandler_inl,
                PMF.monad_bind_eq_bind, PMF.map_bind, PMF.bind_map, Function.comp_def]
              exact (PMF.bind_congr_on_support _ _ _ fun r _ => ih r.1 _ _ reg f).trans
                (PMF.bind_const _ _)
          | inr regCh =>
              simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
                OracleComp.run_interpret_query, OracleComp.sumHandler, eval_kdfHandler_extra,
                PMF.monad_bind_eq_bind, PMF.map_bind, PMF.bind_map, Function.comp_def]
              refine (PMF.bind_congr_on_support _ _ _ fun r hr => ?_).trans (PMF.bind_const _ _)
              obtain ⟨f', hf'⟩ := hpres (regCh, arg) reg f r hr
              rcases r with ⟨rep, reg', f''⟩
              dsimp only at hf'; subst hf'
              exact ih rep cA cH reg' f'

private lemma mapOptAHandler_forged_stays_some (inLen : ℕ → ℕ)
    (hmac : List Bool → List Bool → List Bool) (n : ℕ) (didStar kReg : List Bool) {α : Type}
    (prog : WordOracleComp (Bool ⊕ Bool) α) (cA cH : KdfCache)
    (reg : RegistryState) (f : List Bool × List Bool) :
    (ProbComp.eval (runKdf n (mapOptAHandler inLen hmac n didStar kReg) prog cA cH
      (reg, some f))).map (fun r => r.2.2.2.2.isSome) = PMF.pure true :=
  runKdf_forged_stays_some_optA n (mapOptAHandler inLen hmac n didStar kReg)
    (fun req reg f r hr => by
    rcases req with ⟨b, arg⟩
    cases b with
    | true =>
        rw [mapOptAHandler_true] at hr
        simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
        exact ⟨f, by rw [hr]⟩
    | false =>
        rw [mapOptAHandler_false] at hr; dsimp only at hr
        cases hl : registryLookup reg didStar with
        | none =>
            rw [hl] at hr; simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
            exact ⟨f, by rw [hr]⟩
        | some old =>
            rw [hl] at hr; dsimp only at hr; split_ifs at hr <;>
            · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
              exact ⟨f, by rw [hr]⟩) prog cA cH reg f

private lemma mapOptAStoppedHandler_forged_stays_some (inLen verCap : ℕ → ℕ)
    (hmac : List Bool → List Bool → List Bool) (n : ℕ) (didStar kReg : List Bool) {α : Type}
    (prog : WordOracleComp (Bool ⊕ Bool) α) (cA cH : KdfCache)
    (reg : RegistryState) (f : List Bool × List Bool) :
    (ProbComp.eval (runKdf n (mapOptAStoppedHandler inLen hmac verCap n didStar kReg) prog cA cH
      (reg, some f))).map (fun r => r.2.2.2.2.isSome) = PMF.pure true :=
  runKdf_forged_stays_some_optA n (mapOptAStoppedHandler inLen hmac verCap n didStar kReg)
    (fun req reg f r hr => by
      rw [mapOptAStoppedHandler_of_forged _ _ _ _ _ _ _ _ rfl] at hr
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
      exact ⟨f, by rw [hr]⟩) prog cA cH reg f

private lemma eval_runKdf_mapOptAHandler_eq_stopped (inLen verCap : ℕ → ℕ)
    (hmac : List Bool → List Bool → List Bool) (n Q : ℕ) (didStar kReg : List Bool) {α : Type}
    (prog : WordOracleComp (Bool ⊕ Bool) α)
    (hq : ProbOracleComp.IsQueryBounded prog Q)
    (cA cH : KdfCache) (reg₁ reg₂ : RegistryState) (forged : Option (List Bool × List Bool))
    (hobs : RegObsEq reg₁ reg₂)
    (hver : ∀ rec, registryLookup reg₁ didStar = some rec → rec.ver + Q ≤ 2 + verCap n) :
    (ProbComp.eval (runKdf n (mapOptAHandler inLen hmac n didStar kReg) prog cA cH
      (reg₁, forged))).map (fun r => r.2.2.2.2.isSome) =
    (ProbComp.eval (runKdf n (mapOptAStoppedHandler inLen hmac verCap n didStar kReg) prog cA cH
      (reg₂, forged))).map (fun r => r.2.2.2.2.isSome) := by
  induction prog using OracleComp.induction generalizing Q cA cH reg₁ reg₂ forged with
  | pure a => simp [runKdf_eq]
  | query_bind q cont ih =>
      cases forged with
      | some f =>
          rw [mapOptAHandler_forged_stays_some, mapOptAStoppedHandler_forged_stays_some]
      | none =>
          have hql := OracleComp.IsCostBounded.liftBind_iff.mp hq
          rw [eval_runKdf_as_interpret_optA, eval_runKdf_as_interpret_optA]
          cases q with
          | inl k =>
              have hqk : ∀ x, ProbOracleComp.IsQueryBounded (cont x) Q := fun x => by
                simpa [ProbOracleComp.IsQueryBounded] using hql.2 x
              simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
                OracleComp.run_interpret_query, OracleComp.sumHandler, StateT.lift,
                PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
                PMF.map_bind]
              exact PMF.bind_congr_on_support _ _ _ fun x _ => by
                simpa only [eval_runKdf_as_interpret_optA] using
                  ih x Q (hqk x) cA cH reg₁ reg₂ none hobs hver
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
                    PMF.monad_bind_eq_bind, PMF.map_bind, PMF.bind_map, Function.comp_def]
                  exact PMF.bind_congr_on_support _ _ _ fun r _ => by
                    simpa only [eval_runKdf_as_interpret_optA] using
                      ih r.1 Q' (hqr r.1) _ _ reg₁ reg₂ none hobs
                        (fun rec hrec => by have := hver rec hrec; omega)
              | inr regCh =>
                  cases regCh with
                  | true =>
                      set op := decodeRegistryOp arg
                      set app₁ := applyRegistryOp (optARegVerify inLen hmac n didStar kReg) reg₁ op
                      set app₂ :=
                        applyRegistryOpCompact (optARegVerify inLen hmac n didStar kReg) reg₂ op
                      obtain ⟨hacc, hobs'⟩ :=
                        applyRegistryOp_obsEq (optARegVerify inLen hmac n didStar kReg) hobs op
                      set forg' : Option (List Bool × List Bool) :=
                        if (op.targetDid == didStar) && app₁.1 then
                          some (op.authPayload, op.authProof)
                        else none
                      have hstep₁ :
                          ProbComp.eval (kdfHandler n (mapOptAHandler inLen hmac n didStar kReg)
                            (Sum.inr true, arg) (cA, cH, reg₁, none)) =
                          PMF.pure (encBool app₁.1, cA, cH, app₁.2, forg') := by
                        simp [kdfHandler_extra, mapOptAHandler_true, app₁, op, forg']
                      have hstep₂ :
                          ProbComp.eval (kdfHandler n
                            (mapOptAStoppedHandler inLen hmac verCap n didStar kReg)
                            (Sum.inr true, arg) (cA, cH, reg₂, none)) =
                          PMF.pure (encBool app₁.1, cA, cH, app₂.2, forg') := by
                        have hraw : ProbComp.eval (kdfHandler n
                            (mapOptAStoppedHandler inLen hmac verCap n didStar kReg)
                            (Sum.inr true, arg) (cA, cH, reg₂, none)) =
                            PMF.pure (encBool app₂.1, cA, cH, app₂.2,
                              if (op.targetDid == didStar) && app₂.1 then
                                some (op.authPayload, op.authProof)
                              else none) := by
                          simp [kdfHandler_extra, mapOptAStoppedHandler_true_none, app₂, op]
                        rw [hraw, hacc]
                      simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
                        OracleComp.run_interpret_query, OracleComp.sumHandler, hstep₁, hstep₂,
                        PMF.monad_bind_eq_bind, PMF.pure_bind]
                      by_cases hf : ((op.targetDid == didStar) && app₁.1) = true
                      · have hfs : forg' = some (op.authPayload, op.authProof) := by
                          simp [forg', hf]
                        rw [hfs]
                        simpa only [← eval_runKdf_as_interpret_optA] using
                          (mapOptAHandler_forged_stays_some inLen hmac n didStar kReg _ cA cH
                            app₁.2 (op.authPayload, op.authProof)).trans
                          (mapOptAStoppedHandler_forged_stays_some inLen verCap hmac n didStar kReg
                            _ cA cH app₂.2 (op.authPayload, op.authProof)).symm
                      · have hfn : forg' = none := by simp [forg', hf]
                        rw [hfn]
                        have hver' : ∀ rec, registryLookup app₁.2 didStar = some rec →
                            rec.ver + Q' ≤ 2 + verCap n := by
                          intro rec hrec
                          have hsame : registryLookup app₁.2 didStar =
                              registryLookup reg₁ didStar := by
                            by_cases htd : op.targetDid = didStar
                            · have haccF : app₁.1 = false := by
                                simp only [htd, beq_self_eq_true, Bool.true_and] at hf
                                exact Bool.eq_false_iff.mpr hf
                              rw [applyRegistryOp_snd_of_false haccF]
                            · exact registryLookup_applyRegistryOp_of_ne _ reg₁ op htd
                          rw [hsame] at hrec
                          have := hver rec hrec; omega
                        simpa only [eval_runKdf_as_interpret_optA] using
                          ih (encBool app₁.1) Q' (hqr _) cA cH app₁.2 app₂.2 none hobs' hver'
                  | false =>
                      have hlook := hobs didStar
                      cases hl₁ : registryLookup reg₁ didStar with
                      | none =>
                          rw [hl₁] at hlook
                          have hl₂ : registryLookup reg₂ didStar = none := by
                            cases h2 : registryLookup reg₂ didStar with
                            | none => rfl
                            | some _ => rw [h2] at hlook; cases hlook
                          have hstep₁ :
                              ProbComp.eval (kdfHandler n
                                (mapOptAHandler inLen hmac n didStar kReg)
                                (Sum.inr false, arg) (cA, cH, reg₁, none)) =
                              PMF.pure ([], cA, cH, reg₁, none) := by
                            simp [kdfHandler_extra, mapOptAHandler_false, hl₁]
                          have hstep₂ :
                              ProbComp.eval (kdfHandler n
                                (mapOptAStoppedHandler inLen hmac verCap n didStar kReg)
                                (Sum.inr false, arg) (cA, cH, reg₂, none)) =
                              PMF.pure ([], cA, cH, reg₂, none) := by
                            simp [kdfHandler_extra, mapOptAStoppedHandler_false_none, hl₂]
                          simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
                            OracleComp.run_interpret_query, OracleComp.sumHandler, hstep₁, hstep₂,
                            PMF.monad_bind_eq_bind, PMF.pure_bind]
                          simpa only [eval_runKdf_as_interpret_optA] using
                            ih [] Q' (hqr _) cA cH reg₁ reg₂ none hobs
                              (fun rec hrec => by rw [hl₁] at hrec; cases hrec)
                      | some old₁ =>
                          rw [hl₁] at hlook
                          cases hl₂ : registryLookup reg₂ didStar with
                          | none => rw [hl₂] at hlook; cases hlook
                          | some old₂ =>
                              rw [hl₂] at hlook
                              rcases hlook with ⟨_, hvEq, _, _, htEq⟩
                              by_cases ht : old₁.tombstoned = false
                              · have ht₂ : old₂.tombstoned = false := htEq ▸ ht
                                have hcap : old₁.ver < 2 + verCap n := by
                                  have := hver old₁ hl₁; omega
                                have hcap₂ : old₂.ver < 2 + verCap n := hvEq ▸ hcap
                                set cc := (Decoder.pair Decoder.bits Decoder.bits).decode arg
                                set newVer := old₁.ver + 1
                                set msg := authMessage didStar cc.1 newVer cc.2
                                set tag := optATag inLen hmac n kReg msg
                                set opU : RegistryOp := .update didStar cc.1 newVer cc.2 tag
                                set reg₁' :=
                                  (applyRegistryOp (optARegVerify inLen hmac n didStar kReg)
                                    reg₁ opU).2
                                set reg₂' :=
                                  (applyRegistryOpCompact (optARegVerify inLen hmac n didStar kReg)
                                    reg₂ opU).2
                                obtain ⟨_, hobs'⟩ := applyRegistryOp_obsEq
                                  (optARegVerify inLen hmac n didStar kReg) hobs opU
                                have hstep₁ :
                                    ProbComp.eval (kdfHandler n
                                      (mapOptAHandler inLen hmac n didStar kReg)
                                      (Sum.inr false, arg) (cA, cH, reg₁, none)) =
                                    PMF.pure (encPair encNat encBits (newVer, tag),
                                      cA, cH, reg₁', none) := by
                                  simp [kdfHandler_extra, mapOptAHandler_false, hl₁, ht, cc, newVer,
                                    msg, tag, reg₁', opU]
                                have hstep₂ :
                                    ProbComp.eval (kdfHandler n
                                      (mapOptAStoppedHandler inLen hmac verCap n didStar kReg)
                                      (Sum.inr false, arg) (cA, cH, reg₂, none)) =
                                    PMF.pure (encPair encNat encBits (newVer, tag),
                                      cA, cH, reg₂', none) := by
                                  simp [kdfHandler_extra, mapOptAStoppedHandler_false_none, hl₂,
                                    ht₂, hcap, ← hvEq, cc, newVer, msg, tag, reg₂', opU]
                                simp only [PFunctor.FreeM.bind_eq_bind,
                                  OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
                                  OracleComp.sumHandler, hstep₁, hstep₂, PMF.monad_bind_eq_bind,
                                  PMF.pure_bind]
                                have hver' : ∀ rec, registryLookup reg₁' didStar = some rec →
                                    rec.ver + Q' ≤ 2 + verCap n := by
                                  intro rec hrec
                                  have hbase := hver old₁ hl₁
                                  dsimp only [reg₁', opU] at hrec
                                  rw [applyRegistryOp_update, hl₁] at hrec; dsimp only at hrec
                                  split_ifs at hrec
                                  · rw [registryLookup_registrySet_self] at hrec
                                    cases hrec; dsimp only [newVer]; omega
                                  · rw [hl₁] at hrec; cases hrec; omega
                                simpa only [eval_runKdf_as_interpret_optA] using
                                  ih _ Q' (hqr _) cA cH reg₁' reg₂' none hobs' hver'
                              · have ht₁ : old₁.tombstoned = true :=
                                  Bool.eq_true_of_not_eq_false ht
                                have ht₂ : old₂.tombstoned = true := htEq ▸ ht₁
                                have hstep₁ :
                                    ProbComp.eval (kdfHandler n
                                      (mapOptAHandler inLen hmac n didStar kReg)
                                      (Sum.inr false, arg) (cA, cH, reg₁, none)) =
                                    PMF.pure ([], cA, cH, reg₁, none) := by
                                  simp [kdfHandler_extra, mapOptAHandler_false, hl₁, ht₁]
                                have hstep₂ :
                                    ProbComp.eval (kdfHandler n
                                      (mapOptAStoppedHandler inLen hmac verCap n didStar kReg)
                                      (Sum.inr false, arg) (cA, cH, reg₂, none)) =
                                    PMF.pure ([], cA, cH, reg₂, none) := by
                                  simp [kdfHandler_extra, mapOptAStoppedHandler_false_none, hl₂,
                                    ht₂]
                                simp only [PFunctor.FreeM.bind_eq_bind,
                                  OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
                                  OracleComp.sumHandler, hstep₁, hstep₂, PMF.monad_bind_eq_bind,
                                  PMF.pure_bind]
                                simpa only [eval_runKdf_as_interpret_optA] using
                                  ih [] Q' (hqr _) cA cH reg₁ reg₂ none hobs
                                    (fun rec hrec => by have := hver rec hrec; omega)

/-- Exact equivalence between `mapOptAGame` and its absorbing-stopped version when
`Q ≤ verCap n`. -/
theorem eval_mapOptAGame_eq_stopped (inLen verCap : ℕ → ℕ)
    (hmac : List Bool → List Bool → List Bool)
    (passphraseDist : ℕ → ProbComp (List Bool))
    (saltLookup : ℕ → List Bool) (paramsLookup : ℕ → Argon2Params)
    (ctxDid normId initCid initCommit : ℕ → List Bool)
    (A : MapDAdversary) (n Q : ℕ) (hQcap : Q ≤ verCap n)
    (hq : ∀ kIdx kReg, kIdx.length = n → kReg.length = n →
      ProbOracleComp.IsQueryBounded
        (mapOptAProg inLen hmac ctxDid normId initCid initCommit A n kIdx kReg) Q) :
    ProbComp.eval (mapOptAGame inLen hmac passphraseDist saltLookup paramsLookup
      ctxDid normId initCid initCommit A n) =
    ProbComp.eval (do
      let passphrase ← passphraseDist n
      let kLookup ← BitString.sampleList n
      let kIdx ← BitString.sampleList n
      let kReg ← BitString.sampleList n
      let qStar := encArgonQuery (passphrase, saltLookup n, paramsLookup n)
      let did := didFromKey inLen hmac ctxDid normId n kIdx
      let res ← runKdf n (mapOptAStoppedHandler inLen hmac verCap n did kReg)
        (mapOptAProg inLen hmac ctxDid normId initCid initCommit A n kIdx kReg)
        [(qStar, kLookup)] (hkdfTargetCache kLookup kIdx kReg)
        (mapOptAInitReg did (initCid n) (initCommit n), none)
      return res.2.2.2.2.isSome) := by
  simp only [mapOptAGame_eq, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList]
  refine PMF.bind_congr_on_support _ _ _ fun passphrase _ => ?_
  refine PMF.bind_congr_on_support _ _ _ fun kLookup _ => ?_
  refine PMF.bind_congr_on_support _ _ _ fun kIdx hkIdx => ?_
  refine PMF.bind_congr_on_support _ _ _ fun kReg hkReg => ?_
  have hkIdxL : kIdx.length = n := BitString.length_of_mem_support_uniformList hkIdx
  have hkRegL : kReg.length = n := BitString.length_of_mem_support_uniformList hkReg
  simpa only [PMF.map, Function.comp_def] using
    eval_runKdf_mapOptAHandler_eq_stopped inLen verCap hmac n Q _ kReg _
      (hq kIdx kReg hkIdxL hkRegL) _ _ _ _ none (regObsEq_refl_optA _) fun rec hrec => by
        rw [mapOptAInitReg_eq, registryLookup_registrySet_self] at hrec
        cases hrec; dsimp only; omega

/-! ### Exact Argon2id Inverter Equivalence for Option A -/

private lemma mapOptAMonitorHandler_inl_false_run (inLen verCap : ℕ → ℕ)
    (hmac : List Bool → List Bool → List Bool) (n : ℕ) (salt : List Bool) (params : Argon2Params)
    (targetKey didStar kReg arg : List Bool) (found : Option (List Bool)) (cH : KdfCache)
    (st : MapState) :
    (mapOptAMonitorHandler inLen hmac verCap n salt params targetKey didStar kReg
      (Sum.inl false, arg)).run ((found, cH), st) =
    (fun v =>
      let decoded := decArgonQuery.decode arg
      let hit := (encArgonQuery (decoded.1, salt, params) == arg) && (v == targetKey)
      let found' := if hit then some decoded.1 else found
      (v, ((found', cH), st))) <$> (List.take n <$> ProbOracleComp.query ((), arg)) := rfl

private lemma mapOptAMonitorHandler_inl_true_run (inLen verCap : ℕ → ℕ)
    (hmac : List Bool → List Bool → List Bool) (n : ℕ) (salt : List Bool) (params : Argon2Params)
    (targetKey didStar kReg arg : List Bool) (found : Option (List Bool)) (cH : KdfCache)
    (st : MapState) :
    (mapOptAMonitorHandler inLen hmac verCap n salt params targetKey didStar kReg
      (Sum.inl true, arg)).run ((found, cH), st) =
    ProbOracleComp.sample
      ((fun r => (r.1, ((found, r.2), st))) <$>
        memoize (fun _ => BitString.sampleList n) arg cH) := rfl

private lemma mapOptAMonitorHandler_inr_run (inLen verCap : ℕ → ℕ)
    (hmac : List Bool → List Bool → List Bool) (n : ℕ) (salt : List Bool) (params : Argon2Params)
    (targetKey didStar kReg : List Bool) (ch : Bool) (arg : List Bool)
    (found : Option (List Bool)) (cH : KdfCache) (st : MapState) :
    (mapOptAMonitorHandler inLen hmac verCap n salt params targetKey didStar kReg
      (Sum.inr ch, arg)).run ((found, cH), st) =
    ProbOracleComp.sample
      ((fun r => (r.1, ((found, cH), r.2))) <$>
        mapOptAStoppedHandler inLen hmac verCap n didStar kReg (ch, arg) st) := rfl

private lemma kdfMonitorHandler_optA_inl_false_run (inLen verCap : ℕ → ℕ)
    (hmac : List Bool → List Bool → List Bool) (n : ℕ) (salt : List Bool) (params : Argon2Params)
    (targetKey didStar kReg arg : List Bool) (found : Option (List Bool)) (cH : KdfCache)
    (st : MapState) :
    (kdfMonitorHandler n salt params targetKey
      (mapOptAStoppedHandler inLen hmac verCap n didStar kReg)
      (Sum.inl false, arg)).run (found, cH, st) =
    (do
      let v ← ProbOracleComp.query ((), arg)
      let decoded := decArgonQuery.decode arg
      let hit := (encArgonQuery (decoded.1, salt, params) == arg) && (v == targetKey)
      let found' := if hit then some decoded.1 else found
      return (v, found', cH, st)) := rfl

private lemma kdfMonitorHandler_optA_inl_true_run (inLen verCap : ℕ → ℕ)
    (hmac : List Bool → List Bool → List Bool) (n : ℕ) (salt : List Bool) (params : Argon2Params)
    (targetKey didStar kReg arg : List Bool) (found : Option (List Bool)) (cH : KdfCache)
    (st : MapState) :
    (kdfMonitorHandler n salt params targetKey
      (mapOptAStoppedHandler inLen hmac verCap n didStar kReg)
      (Sum.inl true, arg)).run (found, cH, st) =
    (do
      let (v, cH') ← ProbOracleComp.sample (memoize (fun _ => BitString.sampleList n) arg cH)
      return (v, found, cH', st)) := rfl

private lemma kdfMonitorHandler_optA_inr_run (inLen verCap : ℕ → ℕ)
    (hmac : List Bool → List Bool → List Bool) (n : ℕ) (salt : List Bool) (params : Argon2Params)
    (targetKey didStar kReg : List Bool) (ch : Bool) (arg : List Bool)
    (found : Option (List Bool)) (cH : KdfCache) (st : MapState) :
    (kdfMonitorHandler n salt params targetKey
      (mapOptAStoppedHandler inLen hmac verCap n didStar kReg)
      (Sum.inr ch, arg)).run (found, cH, st) =
    (do
      let (v, st') ← ProbOracleComp.sample
        (mapOptAStoppedHandler inLen hmac verCap n didStar kReg (ch, arg) st)
      return (v, found, cH, st')) := rfl

/-- Exact distributional equality between `mapOptAMonitorHandler` (truncating Argon2id replies via
`List.take n`) and `kdfMonitorHandler` on `mapOptAStoppedHandler`. -/
theorem runMapOptAMonitor_eq_runKdfMonitor (inLen verCap : ℕ → ℕ)
    (hmac : List Bool → List Bool → List Bool) (n : ℕ) (salt : List Bool) (params : Argon2Params)
    (targetKey didStar kReg : List Bool) {α : Type}
    (prog : WordOracleComp (Bool ⊕ Bool) α)
    (found : Option (List Bool)) (cH : KdfCache) (st : MapState) (cA : KdfCache)
    (hcA : ∀ e ∈ cA, e.2.length = n) :
    (ProbComp.eval
      ((((OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (mapOptAMonitorHandler inLen hmac verCap n salt params targetKey didStar kReg))
        prog).run ((found, cH), st)).runState
        (fun req : Unit × List Bool => memoize (fun _ => BitString.sampleList n) req.2)).run
        cA)).map (fun r => (r.1.2.1.1.getD [], r.2)) =
    (ProbComp.eval
      ((((OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (kdfMonitorHandler n salt params targetKey
            (mapOptAStoppedHandler inLen hmac verCap n didStar kReg)))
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
                    mapOptAMonitorHandler_inl_true_run, kdfMonitorHandler_optA_inl_true_run,
                    ProbOracleComp.runState_sample, ProbOracleComp.runState_pure,
                    StateT.run_lift, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_map,
                    ProbComp.eval_pure, PMF.map_bind, PMF.bind_map, PMF.bind_bind, PMF.pure_bind,
                    Function.comp_def]
                  exact PMF.bind_congr_on_support _ _ _ fun r _ => ih r.1 found r.2 st cA hcA
              | false =>
                  simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
                    OracleComp.interpret_query, OracleComp.sumHandler,
                    StateT.run_bind, ProbOracleComp.runState_bind,
                    mapOptAMonitorHandler_inl_false_run, kdfMonitorHandler_optA_inl_false_run,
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
                mapOptAMonitorHandler_inr_run, kdfMonitorHandler_optA_inr_run,
                ProbOracleComp.runState_sample, ProbOracleComp.runState_pure,
                StateT.run_lift, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_map,
                ProbComp.eval_pure, PMF.map_bind, PMF.bind_map, PMF.bind_bind, PMF.pure_bind,
                Function.comp_def]
              exact PMF.bind_congr_on_support _ _ _ fun r _ => ih r.1 found cH r.2 cA hcA

/-! ### Decoupled Option A Game Dominated by `prfRealGame` -/

private lemma beq_eq_decide_eq_optA :
    (fun a b : List Bool => a == b) = (fun a b : List Bool => decide (a = b)) := by
  funext a b; by_cases h : a = b <;> simp [h]

private lemma mem_eraseDupsBy_beq_optA {l : List (List Bool)} {x : List Bool} :
    x ∈ l.eraseDupsBy (fun a b => a == b) ↔ x ∈ l := by
  rw [beq_eq_decide_eq_optA]; exact List.mem_eraseDupsBy_eq

private def optAPostCheckReal (inLen outLen : ℕ → ℕ)
    (hmac : List Bool → List Bool → List Bool) (n : ℕ) (kReg : List Bool)
    (cands : List (List Bool × List Bool)) (won : Bool) : Bool :=
  let uniqueMsgs := (cands.map Prod.fst).eraseDupsBy (fun a b => a == b)
  let tags := uniqueMsgs.map fun x => List.take (outLen n) (prfOracle hmac (inLen n) kReg x)
  won || (uniqueMsgs.zip tags).any fun pair =>
    cands.any fun c => (c.1 == pair.1) && (c.2 == pair.2)

private lemma optAPostCheckReal_eq_true_of_hit (inLen outLen : ℕ → ℕ)
    (hmac : List Bool → List Bool → List Bool) (n : ℕ) (kReg : List Bool)
    (hLen : ∀ key query, query.length = inLen key.length →
      (hmac key query).length = outLen key.length)
    (hkLen : kReg.length = n)
    (cands : List (List Bool × List Bool)) (won : Bool)
    (hhit : won = true ∨ ∃ c ∈ cands, c.1.length = inLen n ∧
      prfOracle hmac (inLen n) kReg c.1 = c.2) :
    optAPostCheckReal inLen outLen hmac n kReg cands won = true := by
  dsimp only [optAPostCheckReal]
  rcases hhit with rfl | ⟨c, hc, hcLen, hcPrf⟩
  · simp
  · rw [Bool.or_eq_true]; right
    rw [List.any_eq_true]
    set uniqueMsgs := (cands.map Prod.fst).eraseDupsBy (fun a b => a == b)
    have hmem : c.1 ∈ uniqueMsgs :=
      mem_eraseDupsBy_beq_optA.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩)
    have htagEq : List.take (outLen n) (prfOracle hmac (inLen n) kReg c.1) = c.2 := by
      have hlen : (prfOracle hmac (inLen n) kReg c.1).length = outLen n := by
        simp only [prfOracle, hcLen, ↓reduceIte]
        simpa [hkLen] using hLen kReg c.1 (by simpa [hkLen] using hcLen)
      rw [List.take_of_length_le (le_of_eq hlen), hcPrf]
    refine ⟨(c.1, c.2), ?_, ?_⟩
    · rw [← htagEq]
      have hzip : ∀ (f : List Bool → List Bool) (l : List (List Bool)) (x : List Bool),
          x ∈ l → (x, f x) ∈ l.zip (l.map f) := by
        intro f l x hx
        induction l with
        | nil => cases hx
        | cons a tl ih =>
            rcases List.mem_cons.mp hx with rfl | hx'
            · simp
            · exact List.mem_cons_of_mem _ (ih hx')
      exact hzip _ uniqueMsgs c.1 hmem
    · rw [List.any_eq_true]
      exact ⟨c, hc, by simp⟩

private lemma eval_run_mapM_query_take_det (f : List Bool → List Bool) (w : ℕ)
    (xs : List (List Bool)) :
    ProbComp.eval ((xs.mapM fun x =>
      List.take w <$> ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
        ((), x)).run fun req => pure (f req.2)) =
    PMF.pure (xs.map fun x => List.take w (f x)) := by
  induction xs with
  | nil => simp [ProbOracleComp.run_pure, ProbComp.eval_pure]
  | cons x tl ih =>
      simp only [List.mapM_cons, ProbOracleComp.run_bind, ProbOracleComp.run_map,
        ProbOracleComp.run_query, ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_map,
        ProbComp.eval_pure, PMF.pure_bind, pmf_map_pure, List.map_cons]
      rw [ih]; simp [PMF.pure_bind]

private noncomputable def runOptAPrfRealBody (inLen outLen verCap : ℕ → ℕ)
    (hmac : List Bool → List Bool → List Bool) (n : ℕ) (didStar kReg : List Bool) {α : Type}
    (prog : WordOracleComp (Bool ⊕ Bool) α) (st : OptAPrfState) :
    ProbComp (α × OptAPrfState) :=
  ((OracleComp.interpret
    (OracleComp.sumHandler
      (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (mapOptAPrfHandler inLen outLen verCap n didStar))
    prog).run st).run fun req => pure (prfOracle hmac (inLen n) kReg req.2)

private lemma mapOptAPrfHandler_inl_false_run (inLen outLen verCap : ℕ → ℕ) (n : ℕ)
    (didStar arg : List Bool) (cA cH : KdfCache) (reg : RegistryState)
    (cands : List (List Bool × List Bool)) (won : Bool) :
    (mapOptAPrfHandler inLen outLen verCap n didStar (Sum.inl false, arg)).run
      ((cA, cH), (reg, (cands, won))) =
    ProbOracleComp.sample
      ((fun r => (r.1, ((r.2, cH), (reg, (cands, won))))) <$>
        memoize (fun _ => BitString.sampleList n) arg cA) := rfl

private lemma mapOptAPrfHandler_inl_true_run (inLen outLen verCap : ℕ → ℕ) (n : ℕ)
    (didStar arg : List Bool) (cA cH : KdfCache) (reg : RegistryState)
    (cands : List (List Bool × List Bool)) (won : Bool) :
    (mapOptAPrfHandler inLen outLen verCap n didStar (Sum.inl true, arg)).run
      ((cA, cH), (reg, (cands, won))) =
    ProbOracleComp.sample
      ((fun r => (r.1, ((cA, r.2), (reg, (cands, won))))) <$>
        memoize (fun _ => BitString.sampleList n) arg cH) := rfl

private lemma mapOptAPrfHandler_inr_true_run (inLen outLen verCap : ℕ → ℕ) (n : ℕ)
    (didStar arg : List Bool) (cA cH : KdfCache) (reg : RegistryState)
    (cands : List (List Bool × List Bool)) (won : Bool) :
    (mapOptAPrfHandler inLen outLen verCap n didStar (Sum.inr true, arg)).run
      ((cA, cH), (reg, (cands, won))) =
    let op := decodeRegistryOp arg
    if op.targetDid == didStar then
      let cands' :=
        if optAIsStructValidWrite (inLen n) didStar reg op then
          (optAPad (inLen n) op.authPayload, op.authProof) :: cands
        else cands
      pure (encBool false, ((cA, cH), (reg, (cands', won))))
    else
      let (acc, reg') := applyRegistryOpCompact (fun _ _ _ => true) reg op
      pure (encBool acc, ((cA, cH), (reg', (cands, won)))) := rfl

private lemma mapOptAPrfHandler_inr_false_run (inLen outLen verCap : ℕ → ℕ) (n : ℕ)
    (didStar arg : List Bool) (cA cH : KdfCache) (reg : RegistryState)
    (cands : List (List Bool × List Bool)) (won : Bool) :
    (mapOptAPrfHandler inLen outLen verCap n didStar (Sum.inr false, arg)).run
      ((cA, cH), (reg, (cands, won))) =
    let cc := (Decoder.pair Decoder.bits Decoder.bits).decode arg
    match registryLookup reg didStar with
    | some old =>
        if !old.tombstoned && decide (old.ver < 2 + verCap n) then
          let newVer := old.ver + 1
          let msg := authMessage didStar cc.1 newVer cc.2
          if decide (msg.length < inLen n) then
            let padded := optAPad (inLen n) msg
            (fun tag =>
              let hit := cands.any fun c => (c.1 == padded) && (c.2 == tag)
              let cands' := cands.filter fun c => c.1 != padded
              let reg' := registryReplace reg didStar
                (RegistryRecord.mk cc.1 newVer cc.2 old.pkOwner tag false none)
              (encPair encNat encBits (newVer, tag),
                ((cA, cH), (reg', (cands', won || hit))))) <$>
              (List.take (outLen n) <$> ProbOracleComp.query ((), padded))
          else pure (encPair encNat encBits (newVer, []), ((cA, cH), (reg, (cands, won))))
        else pure ([], ((cA, cH), (reg, (cands, won))))
    | none => pure ([], ((cA, cH), (reg, (cands, won)))) := rfl

private lemma eval_runOptAPrfRealBody_of_hit (inLen outLen verCap : ℕ → ℕ)
    (hmac : List Bool → List Bool → List Bool) (n : ℕ) (didStar kReg : List Bool)
    (hLen : ∀ key query, query.length = inLen key.length →
      (hmac key query).length = outLen key.length)
    (hkLen : kReg.length = n) {α : Type}
    (prog : WordOracleComp (Bool ⊕ Bool) α) (cA cH : KdfCache) (reg : RegistryState)
    (cands : List (List Bool × List Bool)) (won : Bool)
    (hhit : won = true ∨ ∃ c ∈ cands, c.1.length = inLen n ∧
      prfOracle hmac (inLen n) kReg c.1 = c.2) :
    (ProbComp.eval (runOptAPrfRealBody inLen outLen verCap hmac n didStar kReg prog
      ((cA, cH), (reg, (cands, won))))).map
      (fun r => optAPostCheckReal inLen outLen hmac n kReg r.2.2.2.1 r.2.2.2.2) =
    PMF.pure true := by
  induction prog using OracleComp.induction generalizing cA cH reg cands won with
  | pure a =>
      simp only [runOptAPrfRealBody, OracleComp.interpret_pure, StateT.run_pure,
        ProbOracleComp.run_pure, ProbComp.eval_pure, pmf_map_pure]
      rw [optAPostCheckReal_eq_true_of_hit inLen outLen hmac n kReg hLen hkLen cands won hhit]
  | query_bind q cont ih =>
      cases q with
      | inl k =>
          simp only [runOptAPrfRealBody, PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
            OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_bind, StateT.run_lift,
            ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pure,
            ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.map_bind]
          trans ((ProbComp.eval (ProbComp.unifFin k)).bind fun _ => PMF.pure true)
          · exact PMF.bind_congr_on_support _ _ _ fun x _ =>
              ih x cA cH reg cands won hhit
          · simp
      | inr req =>
          rcases req with ⟨ch, arg⟩
          cases ch with
          | inl kdfCh =>
              cases kdfCh with
              | false =>
                  simp only [runOptAPrfRealBody, PFunctor.FreeM.bind_eq_bind,
                    OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
                    StateT.run_bind, mapOptAPrfHandler_inl_false_run, ProbOracleComp.run_bind,
                    ProbOracleComp.run_sample, ProbComp.eval_bind, ProbComp.eval_map,
                    PMF.map_bind, PMF.bind_map, Function.comp_def]
                  trans ((ProbComp.eval (memoize (fun _ => BitString.sampleList n) arg cA)).bind
                    fun _ => PMF.pure true)
                  · exact PMF.bind_congr_on_support _ _ _ fun r _ =>
                      ih r.1 r.2 cH reg cands won hhit
                  · simp
              | true =>
                  simp only [runOptAPrfRealBody, PFunctor.FreeM.bind_eq_bind,
                    OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
                    StateT.run_bind, mapOptAPrfHandler_inl_true_run, ProbOracleComp.run_bind,
                    ProbOracleComp.run_sample, ProbComp.eval_bind, ProbComp.eval_map,
                    PMF.map_bind, PMF.bind_map, Function.comp_def]
                  trans ((ProbComp.eval (memoize (fun _ => BitString.sampleList n) arg cH)).bind
                    fun _ => PMF.pure true)
                  · exact PMF.bind_congr_on_support _ _ _ fun r _ =>
                      ih r.1 cA r.2 reg cands won hhit
                  · simp
          | inr regCh =>
              cases regCh with
              | true =>
                  simp only [runOptAPrfRealBody, PFunctor.FreeM.bind_eq_bind,
                    OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
                    StateT.run_bind, mapOptAPrfHandler_inr_true_run]
                  set op := decodeRegistryOp arg
                  by_cases htEq : (op.targetDid == didStar) = true
                  · simp only [htEq, ↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_pure,
                      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
                    refine ih (encBool false) cA cH reg _ won ?_
                    rcases hhit with rfl | ⟨c, hc, h1, h2⟩
                    · exact Or.inl rfl
                    · right
                      split_ifs
                      · exact ⟨c, List.mem_cons_of_mem _ hc, h1, h2⟩
                      · exact ⟨c, hc, h1, h2⟩
                  · simp only [Bool.eq_false_iff.mpr htEq, Bool.false_eq_true, ↓reduceIte,
                      ProbOracleComp.run_bind, ProbOracleComp.run_pure, ProbComp.eval_bind,
                      ProbComp.eval_pure, PMF.pure_bind]
                    exact ih _ cA cH _ cands won hhit
              | false =>
                  simp only [runOptAPrfRealBody, PFunctor.FreeM.bind_eq_bind,
                    OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
                    StateT.run_bind, mapOptAPrfHandler_inr_false_run]
                  cases hl : registryLookup reg didStar with
                  | none =>
                      simp only [ProbOracleComp.run_bind, ProbOracleComp.run_pure,
                        ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
                      exact ih [] cA cH reg cands won hhit
                  | some old =>
                      dsimp only
                      by_cases hok : (!old.tombstoned && decide (old.ver < 2 + verCap n)) = true
                      · simp only [hok, ↓reduceIte]
                        set cc := (Decoder.pair Decoder.bits Decoder.bits).decode arg
                        set newVer := old.ver + 1
                        set msg := authMessage didStar cc.1 newVer cc.2
                        by_cases hltm : msg.length < inLen n
                        · simp only [hltm, decide_true, ↓reduceIte, ProbOracleComp.run_bind,
                            ProbOracleComp.run_map, ProbOracleComp.run_query,
                            ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
                            pmf_map_pure, PMF.pure_bind]
                          set padded := optAPad (inLen n) msg
                          have hpadLen : padded.length = inLen n := optAPad_length hltm
                          have htagEq :
                              List.take (outLen n) (prfOracle hmac (inLen n) kReg padded) =
                              prfOracle hmac (inLen n) kReg padded := by
                            have hl' :
                                (prfOracle hmac (inLen n) kReg padded).length = outLen n := by
                              simp only [prfOracle, hpadLen, ↓reduceIte]
                              simpa [hkLen] using
                                hLen kReg padded (by simpa [hkLen] using hpadLen)
                            exact List.take_of_length_le (le_of_eq hl')
                          rw [htagEq]
                          refine ih _ cA cH _ _ _ ?_
                          rcases hhit with rfl | ⟨c, hc, hcLen, hcPrf⟩
                          · exact Or.inl (by simp)
                          · by_cases hce : c.1 = padded
                            · left
                              rw [Bool.or_eq_true]; right
                              rw [List.any_eq_true]
                              exact ⟨c, hc, by simp [hce, ← hcPrf]⟩
                            · right
                              refine ⟨c, List.mem_filter.mpr ⟨hc, ?_⟩, hcLen, hcPrf⟩
                              simp [bne_iff_ne, hce]
                        · simp only [hltm, decide_false, Bool.false_eq_true, ↓reduceIte,
                            ProbOracleComp.run_bind, ProbOracleComp.run_pure, ProbComp.eval_bind,
                            ProbComp.eval_pure, PMF.pure_bind]
                          exact ih _ cA cH reg cands won hhit
                      · simp only [Bool.eq_false_iff.mpr hok, Bool.false_eq_true, ↓reduceIte,
                          ProbOracleComp.run_bind, ProbOracleComp.run_pure, ProbComp.eval_bind,
                          ProbComp.eval_pure, PMF.pure_bind]
                        exact ih [] cA cH reg cands won hhit

private lemma optAIsStructValidWrite_of_apply_true (inLen : ℕ → ℕ)
    (hmac : List Bool → List Bool → List Bool) (n : ℕ) (didStar kReg : List Bool)
    (reg₁ reg₂ : RegistryState) (op : RegistryOp)
    (hobs : RegObsEq reg₁ reg₂)
    (hpres : (registryLookup reg₁ didStar).isSome = true)
    (htd : op.targetDid = didStar)
    (hacc : (applyRegistryOpCompact (optARegVerify inLen hmac n didStar kReg) reg₁ op).1 = true) :
    optAIsStructValidWrite (inLen n) didStar reg₂ op = true ∧
    op.authPayload.length < inLen n ∧
    prfOracle hmac (inLen n) kReg (optAPad (inLen n) op.authPayload) = op.authProof := by
  cases hl₁ : registryLookup reg₁ didStar with
  | none => rw [hl₁] at hpres; simp at hpres
  | some old₁ =>
      have hlook := hobs didStar
      rw [hl₁] at hlook
      cases hl₂ : registryLookup reg₂ didStar with
      | none => rw [hl₂] at hlook; cases hlook
      | some old₂ =>
          rw [hl₂] at hlook
          rcases hlook with ⟨_, hvEq, _, _, htEq⟩
          cases op with
          | create d c m p a =>
              simp only [RegistryOp.targetDid_create] at htd; subst htd
              rw [applyRegistryOpCompact_create, hl₁] at hacc; simp at hacc
          | update d c v m a =>
              simp only [RegistryOp.targetDid_update] at htd; subst htd
              rw [applyRegistryOpCompact_update, hl₁] at hacc
              simp only [optARegVerify_eq, payloadTargetDid_authMessage, beq_self_eq_true,
                ↓reduceIte, optAVerify_eq, Bool.and_eq_true, Bool.not_eq_true',
                decide_eq_true_eq, beq_iff_eq] at hacc
              split_ifs at hacc with hcond
              rcases hcond with ⟨⟨ht, hltv⟩, ⟨hltl, hprf⟩⟩
              refine ⟨?_, hltl, hprf⟩
              simp [optAIsStructValidWrite_eq, hl₂, ← htEq, ht, ← hvEq, hltv, hltl]
          | delete d v rd a =>
              simp only [RegistryOp.targetDid_delete] at htd; subst htd
              rw [applyRegistryOpCompact_delete, hl₁] at hacc
              simp only [optARegVerify_eq, payloadTargetDid_deleteMessage, beq_self_eq_true,
                ↓reduceIte, optAVerify_eq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hacc
              split_ifs at hacc with hcond
              rcases hcond with ⟨hltv, ⟨hltl, hprf⟩⟩
              refine ⟨?_, hltl, hprf⟩
              simp [optAIsStructValidWrite_eq, hl₂, ← hvEq, hltv, hltl]

private lemma eval_mapOptAStopped_le_runOptAPrfRealBody (inLen outLen verCap : ℕ → ℕ)
    (hmac : List Bool → List Bool → List Bool) (n : ℕ) (didStar kReg : List Bool)
    (hLen : ∀ key query, query.length = inLen key.length →
      (hmac key query).length = outLen key.length)
    (hkLen : kReg.length = n) {α : Type}
    (prog : WordOracleComp (Bool ⊕ Bool) α) (cA cH : KdfCache)
    (reg₁ reg₂ : RegistryState) (forged : Option (List Bool × List Bool))
    (cands : List (List Bool × List Bool)) (won : Bool)
    (hrel : match forged with
      | none => RegObsEq reg₁ reg₂ ∧ (registryLookup reg₁ didStar).isSome = true
      | some _ => won = true ∨ ∃ c ∈ cands, c.1.length = inLen n ∧
          prfOracle hmac (inLen n) kReg c.1 = c.2) :
    ((ProbComp.eval (runKdf n (mapOptAStoppedHandler inLen hmac verCap n didStar kReg) prog cA cH
      (reg₁, forged))).map (fun r => r.2.2.2.2.isSome)) true ≤
    ((ProbComp.eval (runOptAPrfRealBody inLen outLen verCap hmac n didStar kReg prog
      ((cA, cH), (reg₂, (cands, won))))).map
      (fun r => optAPostCheckReal inLen outLen hmac n kReg r.2.2.2.1 r.2.2.2.2)) true := by
  induction prog using OracleComp.induction generalizing cA cH reg₁ reg₂ forged cands won with
  | pure a =>
      cases forged with
      | none => simp [runKdf_eq]
      | some f =>
          simp only [runKdf_eq, runOptAPrfRealBody, ProbOracleComp.runState_pure,
            OracleComp.interpret_pure, StateT.run_pure, ProbOracleComp.run_pure, ProbComp.eval_pure,
            pmf_map_pure, Option.isSome_some]
          rw [optAPostCheckReal_eq_true_of_hit inLen outLen hmac n kReg hLen hkLen cands won hrel]
  | query_bind q cont ih =>
      cases forged with
      | some f =>
          rw [eval_runOptAPrfRealBody_of_hit inLen outLen verCap hmac n didStar kReg hLen hkLen
            _ cA cH reg₂ cands won hrel, PMF.pure_apply_self]
          exact PMF.coe_le_one _ true
      | none =>
          rcases hrel with ⟨hobs, hpres⟩
          rw [eval_runKdf_as_interpret_optA]
          cases q with
          | inl k =>
              simp only [runOptAPrfRealBody, PFunctor.FreeM.bind_eq_bind,
                OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
                StateT.run_bind, StateT.run_lift, ProbOracleComp.run_bind,
                ProbOracleComp.run_sample, ProbOracleComp.run_pure, ProbComp.eval_bind,
                ProbComp.eval_pure, ProbComp.eval_unifFin, PMF.monad_bind_eq_bind,
                PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, PMF.map_bind]
              refine Probability.PMF.bind_apply_mono_on_support _ true fun x _ => ?_
              simpa only [eval_runKdf_as_interpret_optA, runOptAPrfRealBody] using
                ih x cA cH reg₁ reg₂ none cands won ⟨hobs, hpres⟩
          | inr req =>
              rcases req with ⟨ch, arg⟩
              cases ch with
              | inl kdfCh =>
                  cases kdfCh with
                  | false =>
                      simp only [runOptAPrfRealBody, PFunctor.FreeM.bind_eq_bind,
                        OracleComp.interpret_bind, OracleComp.interpret_query,
                        OracleComp.sumHandler, StateT.run_bind, stateT_run_eval,
                        eval_kdfHandler_inl, mapOptAPrfHandler_inl_false_run,
                        ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind,
                        ProbComp.eval_map, PMF.monad_bind_eq_bind, PMF.map_bind, PMF.bind_map,
                        Function.comp_def, Bool.false_eq_true, ↓reduceIte]
                      refine Probability.PMF.bind_apply_mono_on_support _ true fun r _ => ?_
                      simpa only [eval_runKdf_as_interpret_optA, runOptAPrfRealBody] using
                        ih r.1 r.2 cH reg₁ reg₂ none cands won ⟨hobs, hpres⟩
                  | true =>
                      simp only [runOptAPrfRealBody, PFunctor.FreeM.bind_eq_bind,
                        OracleComp.interpret_bind, OracleComp.interpret_query,
                        OracleComp.sumHandler, StateT.run_bind, stateT_run_eval,
                        eval_kdfHandler_inl, mapOptAPrfHandler_inl_true_run,
                        ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind,
                        ProbComp.eval_map, PMF.monad_bind_eq_bind, PMF.map_bind, PMF.bind_map,
                        Function.comp_def, ↓reduceIte]
                      refine Probability.PMF.bind_apply_mono_on_support _ true fun r _ => ?_
                      simpa only [eval_runKdf_as_interpret_optA, runOptAPrfRealBody] using
                        ih r.1 cA r.2 reg₁ reg₂ none cands won ⟨hobs, hpres⟩
              | inr regCh =>
                  cases regCh with
                  | true =>
                      set op := decodeRegistryOp arg
                      set app₁ :=
                        applyRegistryOpCompact (optARegVerify inLen hmac n didStar kReg) reg₁ op
                      set forg' : Option (List Bool × List Bool) :=
                        if (op.targetDid == didStar) && app₁.1 then
                          some (op.authPayload, op.authProof)
                        else none
                      have hstep₁ :
                          ProbComp.eval (kdfHandler n
                            (mapOptAStoppedHandler inLen hmac verCap n didStar kReg)
                            (Sum.inr true, arg) (cA, cH, reg₁, none)) =
                          PMF.pure (encBool app₁.1, cA, cH, app₁.2, forg') := by
                        simp [kdfHandler_extra, mapOptAStoppedHandler_true_none, app₁, op, forg']
                      simp only [runOptAPrfRealBody, PFunctor.FreeM.bind_eq_bind,
                        OracleComp.interpret_bind, OracleComp.interpret_query,
                        OracleComp.sumHandler, StateT.run_bind, stateT_run_eval, hstep₁,
                        mapOptAPrfHandler_inr_true_run, PMF.monad_bind_eq_bind, PMF.pure_bind]
                      by_cases htd : op.targetDid = didStar
                      · simp only [op, htd, beq_self_eq_true, ↓reduceIte, ProbOracleComp.run_bind,
                          ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_pure,
                          PMF.pure_bind]
                        by_cases hacc : app₁.1 = true
                        · have hvalid := optAIsStructValidWrite_of_apply_true inLen hmac n
                            didStar kReg reg₁ reg₂ op hobs hpres htd hacc
                          have hval' : optAIsStructValidWrite (inLen n) didStar reg₂
                              (decodeRegistryOp arg) = true := hvalid.1
                          simp only [hval', ↓reduceIte]
                          have hhit' : won = true ∨ ∃ c ∈
                              ((optAPad (inLen n) op.authPayload, op.authProof) :: cands),
                              c.1.length = inLen n ∧ prfOracle hmac (inLen n) kReg c.1 = c.2 :=
                            Or.inr ⟨(optAPad (inLen n) op.authPayload, op.authProof),
                              List.mem_cons_self .., optAPad_length hvalid.2.1, hvalid.2.2⟩
                          have h1 := eval_runOptAPrfRealBody_of_hit inLen outLen verCap hmac n
                            didStar kReg hLen hkLen (cont (encBool false)) cA cH reg₂ _ won hhit'
                          rw [runOptAPrfRealBody] at h1
                          rw [h1, PMF.pure_apply_self]
                          exact PMF.coe_le_one _ true
                        · have haccF : app₁.1 = false := Bool.eq_false_iff.mpr hacc
                          have hfn : forg' = none := by simp [forg', haccF]
                          have hregEq : app₁.2 = reg₁ :=
                            applyRegistryOpCompact_snd_of_false _ reg₁ op haccF
                          rw [haccF, hfn, hregEq]
                          simpa only [eval_runKdf_as_interpret_optA, runOptAPrfRealBody] using
                            ih (encBool false) cA cH reg₁ reg₂ none _ won ⟨hobs, hpres⟩
                      · have htdB : (op.targetDid == didStar) = false :=
                          beq_eq_false_iff_ne.mpr htd
                        simp only [op, htdB, Bool.false_eq_true, ↓reduceIte,
                          ProbOracleComp.run_bind, ProbOracleComp.run_pure, ProbComp.eval_bind,
                          ProbComp.eval_pure, PMF.pure_bind]
                        have hsameVer : applyRegistryOpCompact
                            (optARegVerify inLen hmac n didStar kReg) reg₁ op =
                            applyRegistryOpCompact (fun _ _ _ => true) reg₁ op := by
                          cases hop : op with
                          | create d c m p a =>
                              rw [hop] at htd; simp only [RegistryOp.targetDid_create] at htd
                              simp [applyRegistryOpCompact_create, optARegVerify_eq,
                                beq_eq_false_iff_ne.mpr htd]
                          | update d c v m a =>
                              rw [hop] at htd; simp only [RegistryOp.targetDid_update] at htd
                              simp [applyRegistryOpCompact_update, optARegVerify_eq,
                                beq_eq_false_iff_ne.mpr htd]
                          | delete d v rd a =>
                              rw [hop] at htd; simp only [RegistryOp.targetDid_delete] at htd
                              simp [applyRegistryOpCompact_delete, optARegVerify_eq,
                                beq_eq_false_iff_ne.mpr htd]
                        obtain ⟨hacc1, hobs1⟩ :=
                          applyRegistryOp_obsEq (fun _ _ _ => true) (regObsEq_refl_optA reg₁) op
                        obtain ⟨hacc2, hobs2⟩ :=
                          applyRegistryOp_obsEq (fun _ _ _ => true) hobs op
                        have haccEq : (applyRegistryOpCompact (fun _ _ _ => true) reg₂ op).1 =
                            app₁.1 := by
                          rw [hacc2, ← hacc1]; exact congrArg Prod.fst hsameVer.symm
                        have hobs' : RegObsEq app₁.2
                            (applyRegistryOpCompact (fun _ _ _ => true) reg₂ op).2 := by
                          rw [show app₁.2 = (applyRegistryOpCompact (fun _ _ _ => true) reg₁ op).2
                            from congrArg Prod.snd hsameVer]
                          exact regObsEq_trans_optA (regObsEq_symm_optA hobs1) hobs2
                        have hfn : forg' = none := by simp [forg', htdB]
                        have hpres' : (registryLookup app₁.2 didStar).isSome = true := by
                          have h1 := registryLookup_applyRegistryOp_of_ne (fun _ _ _ => true) reg₁
                            op htd
                          rw [← h1] at hpres
                          cases hL : registryLookup
                              (applyRegistryOp (fun _ _ _ => true) reg₁ op).2 didStar with
                          | none => rw [hL] at hpres; simp at hpres
                          | some _ =>
                              have := hobs1 didStar; rw [hL] at this
                              cases hR : registryLookup
                                  (applyRegistryOpCompact (fun _ _ _ => true) reg₁ op).2 didStar
                                with
                              | none => rw [hR] at this; cases this
                              | some _ =>
                                  rw [show app₁.2 =
                                    (applyRegistryOpCompact (fun _ _ _ => true) reg₁ op).2
                                    from congrArg Prod.snd hsameVer, hR]
                                  rfl
                        rw [haccEq, hfn]
                        simpa only [eval_runKdf_as_interpret_optA, runOptAPrfRealBody] using
                          ih (encBool app₁.1) cA cH app₁.2 _ none cands won ⟨hobs', hpres'⟩
                  | false =>
                      have hlook := hobs didStar
                      cases hl₁ : registryLookup reg₁ didStar with
                      | none => rw [hl₁] at hpres; simp at hpres
                      | some old₁ =>
                          rw [hl₁] at hlook
                          cases hl₂ : registryLookup reg₂ didStar with
                          | none => rw [hl₂] at hlook; cases hlook
                          | some old₂ =>
                              rw [hl₂] at hlook
                              rcases hlook with ⟨_, hvEq, _, hpkEq, htEq⟩
                              by_cases hok : (!old₁.tombstoned &&
                                  decide (old₁.ver < 2 + verCap n)) = true
                              · have ht₁ : old₁.tombstoned = false := by
                                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
                                  exact hok.1
                                set cc := (Decoder.pair Decoder.bits Decoder.bits).decode arg
                                set newVer := old₁.ver + 1
                                set msg := authMessage didStar cc.1 newVer cc.2
                                by_cases hltm : msg.length < inLen n
                                · set padded := optAPad (inLen n) msg
                                  set tag := prfOracle hmac (inLen n) kReg padded
                                  have htagEq : optATag inLen hmac n kReg msg = tag := by
                                    simp [optATag_eq, hltm, tag, padded]
                                  have htakeEq : List.take (outLen n) tag = tag := by
                                    have hpl := optAPad_length hltm
                                    have hl' : tag.length = outLen n := by
                                      simp only [tag, prfOracle, padded, hpl, ↓reduceIte]
                                      simpa [hkLen] using hLen kReg padded (by
                                        simpa [hkLen] using hpl)
                                    exact List.take_of_length_le (le_of_eq hl')
                                  have hreg₁' : (applyRegistryOpCompact
                                      (optARegVerify inLen hmac n didStar kReg) reg₁
                                      (.update didStar cc.1 newVer cc.2 tag)).2 =
                                      registryReplace reg₁ didStar
                                        (RegistryRecord.mk cc.1 newVer cc.2 old₁.pkOwner
                                          tag false none) := by
                                    rw [applyRegistryOpCompact_update, hl₁]
                                    simp [ht₁, newVer, optARegVerify_eq, optAVerify_eq, msg, hltm,
                                      tag, padded]
                                  have hstep₁ :
                                      ProbComp.eval (kdfHandler n
                                        (mapOptAStoppedHandler inLen hmac verCap n didStar kReg)
                                        (Sum.inr false, arg) (cA, cH, reg₁, none)) =
                                      PMF.pure (encPair encNat encBits (newVer, tag), cA, cH,
                                        registryReplace reg₁ didStar
                                          (RegistryRecord.mk cc.1 newVer cc.2 old₁.pkOwner
                                            tag false none), none) := by
                                    have hraw : ProbComp.eval (kdfHandler n
                                        (mapOptAStoppedHandler inLen hmac verCap n didStar kReg)
                                        (Sum.inr false, arg) (cA, cH, reg₁, none)) =
                                        PMF.pure (encPair encNat encBits
                                            (newVer, optATag inLen hmac n kReg msg), cA, cH,
                                          (applyRegistryOpCompact
                                            (optARegVerify inLen hmac n didStar kReg) reg₁
                                            (.update didStar cc.1 newVer cc.2
                                              (optATag inLen hmac n kReg msg))).2, none) := by
                                      simp [kdfHandler_extra, mapOptAStoppedHandler_false_none,
                                        hl₁, hok, cc, newVer, msg]
                                    rw [hraw, htagEq, hreg₁']
                                  have hltm' := hltm
                                  dsimp only [msg, newVer, cc] at hltm'
                                  have htakeEq' :
                                      List.take (outLen n)
                                        (prfOracle hmac (inLen n) kReg (optAPad (inLen n)
                                          (authMessage didStar
                                            ((Decoder.pair Decoder.bits Decoder.bits).decode arg).1
                                            (old₁.ver + 1)
                                            ((Decoder.pair Decoder.bits Decoder.bits).decode arg).2
                                          ))) = tag := htakeEq
                                  simp only [runOptAPrfRealBody, PFunctor.FreeM.bind_eq_bind,
                                    OracleComp.interpret_bind, OracleComp.interpret_query,
                                    OracleComp.sumHandler, StateT.run_bind, stateT_run_eval, hstep₁,
                                    mapOptAPrfHandler_inr_false_run, hl₂, ← htEq, ← hvEq, hok,
                                    hltm', decide_true, ↓reduceIte, ProbOracleComp.run_bind,
                                    ProbOracleComp.run_map, ProbOracleComp.run_query,
                                    ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
                                    PMF.monad_bind_eq_bind, pmf_map_pure, PMF.pure_bind, htakeEq']
                                  have hobs' : RegObsEq
                                      (registryReplace reg₁ didStar
                                        (RegistryRecord.mk cc.1 newVer cc.2 old₁.pkOwner
                                          tag false none))
                                      (registryReplace reg₂ didStar
                                        (RegistryRecord.mk cc.1 newVer cc.2 old₂.pkOwner
                                          tag false none)) := by
                                    intro d
                                    rw [registryLookup_registryReplace_eq,
                                      registryLookup_registryReplace_eq]
                                    by_cases hd : d = didStar
                                    · subst hd
                                      rw [registryLookup_registrySet_self,
                                        registryLookup_registrySet_self]
                                      exact ⟨rfl, rfl, rfl, hpkEq, rfl⟩
                                    · rw [registryLookup_registrySet_of_ne reg₁ (Ne.symm hd),
                                        registryLookup_registrySet_of_ne reg₂ (Ne.symm hd)]
                                      exact hobs d
                                  have hpres' : (registryLookup
                                      (registryReplace reg₁ didStar
                                        (RegistryRecord.mk cc.1 newVer cc.2 old₁.pkOwner
                                          tag false none)) didStar).isSome = true := by
                                    rw [registryLookup_registryReplace_eq,
                                      registryLookup_registrySet_self]; rfl
                                  simpa only [eval_runKdf_as_interpret_optA, runOptAPrfRealBody]
                                    using ih (encPair encNat encBits (newVer, tag)) cA cH _ _ none
                                      _ _ ⟨hobs', hpres'⟩
                                · have htagEq : optATag inLen hmac n kReg msg = [] := by
                                    simp [optATag_eq, hltm]
                                  have hreg₁' : (applyRegistryOpCompact
                                      (optARegVerify inLen hmac n didStar kReg) reg₁
                                      (.update didStar cc.1 newVer cc.2 [])).2 = reg₁ := by
                                    rw [applyRegistryOpCompact_update, hl₁]
                                    simp [optARegVerify_eq, optAVerify_eq, msg, hltm]
                                  have hstep₁ :
                                      ProbComp.eval (kdfHandler n
                                        (mapOptAStoppedHandler inLen hmac verCap n didStar kReg)
                                        (Sum.inr false, arg) (cA, cH, reg₁, none)) =
                                      PMF.pure (encPair encNat encBits (newVer, []),
                                        cA, cH, reg₁, none) := by
                                    have hraw : ProbComp.eval (kdfHandler n
                                        (mapOptAStoppedHandler inLen hmac verCap n didStar kReg)
                                        (Sum.inr false, arg) (cA, cH, reg₁, none)) =
                                        PMF.pure (encPair encNat encBits
                                            (newVer, optATag inLen hmac n kReg msg), cA, cH,
                                          (applyRegistryOpCompact
                                            (optARegVerify inLen hmac n didStar kReg) reg₁
                                            (.update didStar cc.1 newVer cc.2
                                              (optATag inLen hmac n kReg msg))).2, none) := by
                                      simp [kdfHandler_extra, mapOptAStoppedHandler_false_none,
                                        hl₁, hok, cc, newVer, msg]
                                    rw [hraw, htagEq, hreg₁']
                                  have hltm' := hltm
                                  dsimp only [msg, newVer, cc] at hltm'
                                  simp only [runOptAPrfRealBody, PFunctor.FreeM.bind_eq_bind,
                                    OracleComp.interpret_bind, OracleComp.interpret_query,
                                    OracleComp.sumHandler, StateT.run_bind, stateT_run_eval, hstep₁,
                                    mapOptAPrfHandler_inr_false_run, hl₂, ← htEq, ← hvEq, hok,
                                    hltm', decide_false, Bool.false_eq_true, ↓reduceIte,
                                    ProbOracleComp.run_bind, ProbOracleComp.run_pure,
                                    ProbComp.eval_bind, ProbComp.eval_pure,
                                    PMF.monad_bind_eq_bind, PMF.pure_bind]
                                  simpa only [eval_runKdf_as_interpret_optA, runOptAPrfRealBody]
                                    using ih (encPair encNat encBits (newVer, [])) cA cH reg₁ reg₂
                                      none cands won ⟨hobs, hpres⟩
                              · have hokF : (!old₁.tombstoned &&
                                    decide (old₁.ver < 2 + verCap n)) = false :=
                                  Bool.eq_false_iff.mpr hok
                                have hok₂F : (!old₂.tombstoned &&
                                    decide (old₂.ver < 2 + verCap n)) = false := by
                                  rw [← htEq, ← hvEq]; exact hokF
                                have hstep₁ :
                                    ProbComp.eval (kdfHandler n
                                      (mapOptAStoppedHandler inLen hmac verCap n didStar kReg)
                                      (Sum.inr false, arg) (cA, cH, reg₁, none)) =
                                    PMF.pure ([], cA, cH, reg₁, none) := by
                                  simp [kdfHandler_extra, mapOptAStoppedHandler_false_none,
                                    hl₁, hokF]
                                simp only [runOptAPrfRealBody, PFunctor.FreeM.bind_eq_bind,
                                  OracleComp.interpret_bind, OracleComp.interpret_query,
                                  OracleComp.sumHandler, StateT.run_bind, stateT_run_eval, hstep₁,
                                  mapOptAPrfHandler_inr_false_run, hl₂, hok₂F, Bool.false_eq_true,
                                  ↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_pure,
                                  ProbComp.eval_bind, ProbComp.eval_pure,
                                  PMF.monad_bind_eq_bind, PMF.pure_bind]
                                simpa only [eval_runKdf_as_interpret_optA, runOptAPrfRealBody] using
                                  ih [] cA cH reg₁ reg₂ none cands won ⟨hobs, hpres⟩

/-- The decoupled Option A mapping-integrity game has success probability at most that of
`prfRealGame` on `mapOptAToPrfDistinguisher`. -/
theorem decoupledOptA_le_prfRealGame (inLen outLen verCap : ℕ → ℕ)
    (hmac : List Bool → List Bool → List Bool)
    (ctxDid normId initCid initCommit : ℕ → List Bool)
    (hLen : ∀ key query, query.length = inLen key.length →
      (hmac key query).length = outLen key.length)
    (A : MapDAdversary) (n : ℕ) :
    Game.succProbability (ProbComp.eval (do
      let kIdx ← BitString.sampleList n
      let kReg ← BitString.sampleList n
      let did := didFromKey inLen hmac ctxDid normId n kIdx
      let res ← runKdf n (mapOptAStoppedHandler inLen hmac verCap n did kReg)
        (mapOptAProg inLen hmac ctxDid normId initCid initCommit A n kIdx kReg)
        [] [] (mapOptAInitReg did (initCid n) (initCommit n), none)
      return res.2.2.2.2.isSome)) ≤
    Game.succProbability (ProbComp.eval (prfRealGame inLen hmac
      (mapOptAToPrfDistinguisher inLen outLen verCap hmac ctxDid normId initCid initCommit A)
      n)) := by
  apply Game.succProbability_mono
  simp only [prfRealGame, mapOptAToPrfDistinguisher_eq, ProbOracleComp.run_bind,
    ProbOracleComp.run_sample, ProbComp.eval_bind, ProbComp.eval_pure,
    BitString.eval_sampleList]
  rw [PMF.bind_comm]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun kReg hkReg => ?_
  have hkRegL : kReg.length = n := BitString.length_of_mem_support_uniformList hkReg
  refine Probability.PMF.bind_apply_mono_on_support _ true fun kIdx _ => ?_
  set did := didFromKey inLen hmac ctxDid normId n kIdx
  set m₁ := authMessage did (initCid n) 1 (initCommit n)
  have htagEq : ∀ (hlt : m₁.length < inLen n),
      List.take (outLen n) (prfOracle hmac (inLen n) kReg (optAPad (inLen n) m₁)) =
      optATag inLen hmac n kReg m₁ := by
    intro hlt
    have hpl := optAPad_length hlt
    have hl' : (prfOracle hmac (inLen n) kReg (optAPad (inLen n) m₁)).length = outLen n := by
      simp only [prfOracle, hpl, ↓reduceIte]
      simpa [hkRegL] using hLen kReg (optAPad (inLen n) m₁) (by simpa [hkRegL] using hpl)
    simp only [optATag_eq, hlt, ↓reduceIte]
    exact List.take_of_length_le (le_of_eq hl')
  have htail :
      ((ProbComp.eval (runKdf n (mapOptAStoppedHandler inLen hmac verCap n did kReg)
        (A n (encOptAView (did, initCid n, initCommit n, optATag inLen hmac n kReg m₁)))
        [] [] (mapOptAInitReg did (initCid n) (initCommit n), none))).bind
        fun r => PMF.pure r.2.2.2.2.isSome) true ≤
      ((ProbComp.eval (runOptAPrfRealBody inLen outLen verCap hmac n did kReg
        (A n (encOptAView (did, initCid n, initCommit n, optATag inLen hmac n kReg m₁)))
        (([], []), (mapOptAInitReg did (initCid n) (initCommit n), ([], false))))).bind
        fun out =>
          (ProbComp.eval ((((out.2.2.2.1.map Prod.fst).eraseDupsBy (fun a b => a == b)).mapM
            fun x => List.take (outLen n) <$> ProbOracleComp.query
              (spec := fun _ : Unit × List Bool => List Bool) ((), x)) |>.run
            fun req => pure (prfOracle hmac (inLen n) kReg req.2))).bind fun tags =>
            PMF.pure (out.2.2.2.2 || (((out.2.2.2.1.map Prod.fst).eraseDupsBy
              (fun a b => a == b)).zip tags).any fun pair =>
                out.2.2.2.1.any fun c => (c.1 == pair.1) && (c.2 == pair.2))) true := by
    have hrhs :
        ((ProbComp.eval (runOptAPrfRealBody inLen outLen verCap hmac n did kReg
          (A n (encOptAView (did, initCid n, initCommit n, optATag inLen hmac n kReg m₁)))
          (([], []), (mapOptAInitReg did (initCid n) (initCommit n), ([], false))))).bind
          fun out =>
            (ProbComp.eval ((((out.2.2.2.1.map Prod.fst).eraseDupsBy (fun a b => a == b)).mapM
              fun x => List.take (outLen n) <$> ProbOracleComp.query
                (spec := fun _ : Unit × List Bool => List Bool) ((), x)) |>.run
              fun req => pure (prfOracle hmac (inLen n) kReg req.2))).bind fun tags =>
              PMF.pure (out.2.2.2.2 || (((out.2.2.2.1.map Prod.fst).eraseDupsBy
                (fun a b => a == b)).zip tags).any fun pair =>
                  out.2.2.2.1.any fun c => (c.1 == pair.1) && (c.2 == pair.2))) =
        (ProbComp.eval (runOptAPrfRealBody inLen outLen verCap hmac n did kReg
          (A n (encOptAView (did, initCid n, initCommit n, optATag inLen hmac n kReg m₁)))
          (([], []), (mapOptAInitReg did (initCid n) (initCommit n), ([], false))))).map
          (fun r => optAPostCheckReal inLen outLen hmac n kReg r.2.2.2.1 r.2.2.2.2) := by
      rw [PMF.map]
      refine PMF.bind_congr_on_support _ _ _ fun out _ => ?_
      rw [eval_run_mapM_query_take_det, PMF.pure_bind]; rfl
    rw [hrhs]
    simpa only [PMF.map, Function.comp_def] using
      eval_mapOptAStopped_le_runOptAPrfRealBody inLen outLen verCap hmac n did kReg hLen hkRegL
        (A n (encOptAView (did, initCid n, initCommit n, optATag inLen hmac n kReg m₁)))
        [] [] _ _ none [] false
        ⟨regObsEq_refl_optA _, by simp [mapOptAInitReg_eq, registryLookup_registrySet_self]⟩
  by_cases hlt : m₁.length < inLen n
  · simp only [hlt, decide_true, ↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_map,
      ProbOracleComp.run_query, ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_map,
      ProbComp.eval_pure, pmf_map_pure, PMF.pure_bind, htagEq hlt]
    simpa only [mapOptAProg_eq, runOptAPrfRealBody] using htail
  · have htagNil : optATag inLen hmac n kReg m₁ = [] := by simp [optATag_eq, hlt]
    simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_bind,
      ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    have htail' := htail
    rw [htagNil] at htail'
    simpa only [mapOptAProg_eq, runOptAPrfRealBody, did, m₁, htagNil] using htail'

end Papers.arxiv_2603_02690
