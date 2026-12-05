module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Duarte Melo, "Symfrog-512:
   High-Capacity Sponge-Based AEAD Cipher (1024-bit State)", arXiv:2602.17900,
   https://arxiv.org/abs/2602.17900, DOI: https://doi.org/10.5281/zenodo.18705686. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2602_17900.StepCoupling
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.Product
import Mathlib.Tactic.Linarith

/-!
# Deferred-Sampling Coupling Engine for SymFrog-512

This module proves the continuation-passing sub-probability coupling between the decoupled ideal
transcript execution (`idealTranscriptRun` + `sampleVals`) and the real forgetful execution
(`compileRealLogged` / `realForgetfulDetRun`) for SymFrog-512 (`arXiv:2602.17900`, Section 8).

## Main definitions

* `Papers.arxiv_2602_17900.shadowRun`: joint distribution `(key, output, transcript, vals)`
  coupling `realForgetfulDetRun` and `idealForgetfulDetRun`.

## Main results

* `Papers.arxiv_2602_17900.coupling_compileRealLogged`: master continuation-passing coupling
  between `idealTranscriptRun` + `sampleVals` and `compileRealLogged` under `forgetfulAnswer`.
* `Papers.arxiv_2602_17900.shadowRun_map_ideal`,
  `Papers.arxiv_2602_17900.shadowRun_good_le_realForgetful`,
  `Papers.arxiv_2602_17900.shadowRun_bad_le_budget`: IND-CPA marginal, good-event domination,
  and deferred-sampling collision budget bound `≤ (q - 1).choose 2 / 2^512 + q.choose 2 / 2^1024`.
-/

public section

namespace Papers.arxiv_2602_17900

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.PMF Cslib.RandomPermutation
open scoped ENNReal

private theorem toOuterMeasure_bind_eq_zero {α β : Type*} (p : PMF α) (f : α → PMF β)
    (s : Set β) (h : ∀ a ∈ p.support, (f a).toOuterMeasure s = 0) :
    (p.bind f).toOuterMeasure s = 0 := by
  rw [PMF.toOuterMeasure_bind_apply]
  have hz : ∀ a, p a * (f a).toOuterMeasure s = 0 := fun a ↦ by
    by_cases ha : a ∈ p.support
    · rw [h a ha, mul_zero]
    · rw [(PMF.apply_eq_zero_iff _ _).mpr ha, zero_mul]
  simp only [hz, tsum_zero]

/-! ### Master continuation-passing coupling theorem -/

/-- Guard a shadow continuation against a raw schedule collision, returning `PMF.pure none` when
`HasRawCollision` holds and `p` otherwise. -/
noncomputable def guardRawCollision {β : Type} (iv : IV) (k : Key)
    (directs : List DirectLogEntry) (raws : List RawCallSpec) (vals : List State)
    (p : PMF (Option β)) : PMF (Option β) := by
  classical
  exact if HasRawCollision iv k directs raws vals then PMF.pure none else p

/-- When `HasRawCollision` holds, `guardRawCollision` returns `PMF.pure none`. -/
theorem guardRawCollision_of_pos {β : Type} {iv : IV} {k : Key}
    {directs : List DirectLogEntry} {raws : List RawCallSpec} {vals : List State}
    (h : HasRawCollision iv k directs raws vals) (p : PMF (Option β)) :
    guardRawCollision iv k directs raws vals p = PMF.pure none := by
  classical
  simp [guardRawCollision, h]

/-- When `¬ HasRawCollision` holds, `guardRawCollision` returns `p`. -/
theorem guardRawCollision_of_neg {β : Type} {iv : IV} {k : Key}
    {directs : List DirectLogEntry} {raws : List RawCallSpec} {vals : List State}
    (h : ¬ HasRawCollision iv k directs raws vals) (p : PMF (Option β)) :
    guardRawCollision iv k directs raws vals p = p := by
  classical
  simp [guardRawCollision, h]

private theorem coupling_compileRealLogged_aux {α β : Type} (iv : IV) (k : Key)
    (D : OracleComp IdealAEADSpec α)
    (K_shadow : (α × List EncLogEntry) → TranscriptState → List State → PMF (Option β))
    (K_real : (α × List EncLogEntry × List State) → Cache State → PMF β)
    (P : β → Prop)
    (hK : ∀ a log st vals realCache,
      TransStateInv log st →
      CacheMatches iv k realCache st vals →
      ¬ HasRawCollision iv k st.directs st.rawCalls vals →
      (K_shadow (a, log) st vals).toOuterMeasure {x | ∃ b, x = some b ∧ P b} ≤
        (K_real (a, log, vals) realCache).toOuterMeasure {b | P b}) :
    ∀ (log : List EncLogEntry) (st : TranscriptState) (vals : List State)
      (realCache : Cache State),
      TransStateInv log st →
      CacheMatches iv k realCache st vals →
      ¬ HasRawCollision iv k st.directs st.rawCalls vals →
      ((OracleComp.runWith idealTranscriptOracle D (log, st)).bind fun (a, (log', st')) ↦
        (sampleVals (st'.rawCalls.drop st.rawCalls.length)).bind fun newVals ↦
          guardRawCollision iv k st'.directs st'.rawCalls (vals ++ newVals)
            (K_shadow (a, log') st' (vals ++ newVals))).toOuterMeasure
        {x | ∃ b, x = some b ∧ P b} ≤
      (((OracleComp.interpret forgetfulAnswer
          (compileRealLogged iv k D log vals)).run realCache).bind fun (out, c') ↦
        K_real out c').toOuterMeasure {b | P b} := by
  induction D with
  | pure a =>
    intro log st vals realCache hinv hmatch hgood
    have hrun : OracleComp.runWith idealTranscriptOracle (.pure a) (log, st) =
        PMF.pure (a, (log, st)) := OracleComp.runWith_pure _ _ _
    rw [hrun]
    simp only [compileRealLogged_pure, OracleComp.interpret_pure, StateT.run_pure,
      monad_pure_eq_pure, PMF.pure_bind, List.drop_length, sampleVals_nil, List.append_nil,
      guardRawCollision_of_neg hgood]
    exact hK a log st vals realCache hinv hmatch hgood
  | liftBind qu cont ih =>
    intro log st vals realCache hinv hmatch hgood
    have hbind : PFunctor.FreeM.liftBind qu cont = (OracleComp.query qu >>= cont) := rfl
    cases qu with
    | perm pq =>
      have hlhs :
          ((OracleComp.runWith idealTranscriptOracle
              (PFunctor.FreeM.liftBind (.perm pq) cont) (log, st)).bind fun (a, (log', st')) ↦
            (sampleVals (st'.rawCalls.drop st.rawCalls.length)).bind fun newVals ↦
              guardRawCollision iv k st'.directs st'.rawCalls (vals ++ newVals)
                (K_shadow (a, log') st' (vals ++ newVals))) =
          (forgetfulAnswer pq st.dirCache).bind fun (ans, dirCache') ↦
            let d : DirectLogEntry := ⟨st.rawCalls.length, pq, PermQuery.toCacheEntry ⟨pq, ans⟩⟩
            let st₁ : TranscriptState := ⟨d :: st.directs, dirCache', st.rawCalls, st.encStarts⟩
            (OracleComp.runWith idealTranscriptOracle (cont ans) (log, st₁)).bind
              fun (a, (log', st')) ↦
                (sampleVals (st'.rawCalls.drop st₁.rawCalls.length)).bind fun newVals ↦
                  guardRawCollision iv k st'.directs st'.rawCalls (vals ++ newVals)
                    (K_shadow (a, log') st' (vals ++ newVals)) := by
        rw [hbind, OracleComp.runWith_bind, OracleComp.runWith_query]
        simp only [idealTranscriptOracle_perm, PMF.bind_bind, PMF.bind_map, Function.comp_def]
      have hrhs :
          (((OracleComp.interpret forgetfulAnswer
              (compileRealLogged iv k (PFunctor.FreeM.liftBind (.perm pq) cont) log vals)).run
                realCache).bind fun (out, c') ↦ K_real out c') =
          (forgetfulAnswer pq realCache).bind fun (ans, c₁) ↦
            ((OracleComp.interpret forgetfulAnswer
                (compileRealLogged iv k (cont ans) log vals)).run c₁).bind
              fun (out, c') ↦ K_real out c' := by
        simp only [compileRealLogged_perm, OracleComp.interpret_bind, OracleComp.interpret_query,
          StateT.run_bind, monad_bind_eq_bind, PMF.bind_bind]
        rfl
      rw [hlhs, hrhs]
      have hinv_step : ∀ ans dirCache',
          TransStateInv log
            ⟨⟨st.rawCalls.length, pq, PermQuery.toCacheEntry ⟨pq, ans⟩⟩ :: st.directs,
              dirCache', st.rawCalls, st.encStarts⟩ := fun ans dirCache' ↦
        { closed := hinv.closed
          dirBounded := fun d hd ↦ by
            simp only [List.mem_cons] at hd
            rcases hd with rfl | hd'
            · exact le_rfl
            · exact hinv.dirBounded d hd'
          encStarts_log := hinv.encStarts_log
          init_props := hinv.init_props
          init_distinct := hinv.init_distinct
          chain_pred_unique := hinv.chain_pred_unique
          enc_slices := hinv.enc_slices
          head_init := hinv.head_init }
      have hzero_of_coll : ∀ ans dirCache',
          HasRawCollision iv k
            (⟨st.rawCalls.length, pq, PermQuery.toCacheEntry ⟨pq, ans⟩⟩ :: st.directs)
            st.rawCalls vals →
          let st₁ : TranscriptState :=
            ⟨⟨st.rawCalls.length, pq, PermQuery.toCacheEntry ⟨pq, ans⟩⟩ :: st.directs,
              dirCache', st.rawCalls, st.encStarts⟩
          ((OracleComp.runWith idealTranscriptOracle (cont ans) (log, st₁)).bind
            fun (a, (log', st')) ↦
              (sampleVals (st'.rawCalls.drop st₁.rawCalls.length)).bind fun newVals ↦
                guardRawCollision iv k st'.directs st'.rawCalls (vals ++ newVals)
                  (K_shadow (a, log') st' (vals ++ newVals))).toOuterMeasure
            {x | ∃ b, x = some b ∧ P b} = 0 := by
        intro ans dirCache' hcoll st₁
        refine toOuterMeasure_bind_eq_zero _ _ _ fun ⟨a, log', st'⟩ hr ↦
          toOuterMeasure_bind_eq_zero _ _ _ fun newVals _ ↦ ?_
        obtain ⟨hdir', ⟨extra, hraw'⟩, _⟩ :=
          runWith_idealTranscriptOracle_extends (cont ans) (hinv_step ans dirCache') hr
        have hc' : HasRawCollision iv k st'.directs st'.rawCalls (vals ++ newVals) := by
          rw [hraw']
          exact hasRawCollision_of_extends iv k hinv.closed hmatch.len_eq hdir' hcoll
        rw [guardRawCollision_of_pos hc', PMF.toOuterMeasure_pure_apply]
        simp
      cases pq with
      | forward x =>
        by_cases hhit : ∃ (a : ℕ) (ha : a < st.rawCalls.length),
            evalInputRaw iv k vals (st.rawCalls[a]'ha).input = x
        · rcases hhit with ⟨a, ha, heq⟩
          have hzero_lhs :
              ((forgetfulAnswer (.forward x) st.dirCache).bind fun (ans, dirCache') ↦
                let d : DirectLogEntry :=
                  ⟨st.rawCalls.length, .forward x, PermQuery.toCacheEntry ⟨.forward x, ans⟩⟩
                let st₁ : TranscriptState :=
                  ⟨d :: st.directs, dirCache', st.rawCalls, st.encStarts⟩
                (OracleComp.runWith idealTranscriptOracle (cont ans) (log, st₁)).bind
                  fun (a, (log', st')) ↦
                    (sampleVals (st'.rawCalls.drop st₁.rawCalls.length)).bind fun newVals ↦
                      guardRawCollision iv k st'.directs st'.rawCalls (vals ++ newVals)
                        (K_shadow (a, log') st' (vals ++ newVals))).toOuterMeasure
                {x | ∃ b, x = some b ∧ P b} = 0 :=
            toOuterMeasure_bind_eq_zero _ _ _ fun p _ ↦ by
              have hc : HasRawCollision iv k
                  (⟨st.rawCalls.length, .forward x, PermQuery.toCacheEntry ⟨.forward x, p.1⟩⟩ ::
                    st.directs) st.rawCalls vals := by
                refine Or.inl ⟨_, List.mem_cons_self, a, ha, ?_⟩
                rw [directPairRaw_iff]
                simp only [ha, ↓reduceIte]
                exact heq
              exact hzero_of_coll p.1 p.2 hc
          rw [hzero_lhs]
          exact zero_le
        · push Not at hhit
          have hlook : realCache.lookup x = st.dirCache.lookup x := hmatch.lookup_eq x hhit
          cases hl : st.dirCache.lookup x with
          | some ans =>
            rw [forgetfulAnswer_forward_of_some hl,
              forgetfulAnswer_forward_of_some (hlook.trans hl), PMF.pure_bind, PMF.pure_bind]
            have hgood1 : ¬ HasRawCollision iv k
                (⟨st.rawCalls.length, .forward x, (x, ans)⟩ :: st.directs) st.rawCalls vals := by
              rintro (⟨d, hd, a, ha, hpair⟩ | h2)
              · simp only [List.mem_cons] at hd
                rcases hd with rfl | hd'
                · rw [directPairRaw_iff] at hpair
                  simp only [ha, ↓reduceIte] at hpair
                  exact hhit a ha hpair
                · exact hgood (Or.inl ⟨d, hd', a, ha, hpair⟩)
              · exact hgood (Or.inr h2)
            exact ih ans log _ vals realCache (hinv_step ans st.dirCache)
              (cacheMatches_cons_direct_hit hmatch _) hgood1
          | none =>
            rw [forgetfulAnswer_forward_of_none hl,
              forgetfulAnswer_forward_of_none (hlook.trans hl), PMF.bind_map, PMF.bind_map,
              PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
            refine tsum_le_tsum fun ans ↦ ?_
            gcongr
            have hgood1 : ¬ HasRawCollision iv k
                (⟨st.rawCalls.length, .forward x, (x, ans)⟩ :: st.directs) st.rawCalls vals := by
              rintro (⟨d, hd, a, ha, hpair⟩ | h2)
              · simp only [List.mem_cons] at hd
                rcases hd with rfl | hd'
                · rw [directPairRaw_iff] at hpair
                  simp only [ha, ↓reduceIte] at hpair
                  exact hhit a ha hpair
                · exact hgood (Or.inl ⟨d, hd', a, ha, hpair⟩)
              · exact hgood (Or.inr h2)
            exact ih ans log _ vals ((x, ans) :: realCache)
              (hinv_step ans ((x, ans) :: st.dirCache))
              (cacheMatches_cons_direct_miss hmatch (.forward x) ans) hgood1
      | inverse y =>
        by_cases hhit : ∃ (a : ℕ) (ha : a < st.rawCalls.length),
            vals.getD a (zeroBytes 64, zeroBytes 64) = y
        · rcases hhit with ⟨a, ha, heq⟩
          have hzero_lhs :
              ((forgetfulAnswer (.inverse y) st.dirCache).bind fun (ans, dirCache') ↦
                let d : DirectLogEntry :=
                  ⟨st.rawCalls.length, .inverse y, PermQuery.toCacheEntry ⟨.inverse y, ans⟩⟩
                let st₁ : TranscriptState :=
                  ⟨d :: st.directs, dirCache', st.rawCalls, st.encStarts⟩
                (OracleComp.runWith idealTranscriptOracle (cont ans) (log, st₁)).bind
                  fun (a, (log', st')) ↦
                    (sampleVals (st'.rawCalls.drop st₁.rawCalls.length)).bind fun newVals ↦
                      guardRawCollision iv k st'.directs st'.rawCalls (vals ++ newVals)
                        (K_shadow (a, log') st' (vals ++ newVals))).toOuterMeasure
                {x | ∃ b, x = some b ∧ P b} = 0 :=
            toOuterMeasure_bind_eq_zero _ _ _ fun p _ ↦ by
              have hc : HasRawCollision iv k
                  (⟨st.rawCalls.length, .inverse y, PermQuery.toCacheEntry ⟨.inverse y, p.1⟩⟩ ::
                    st.directs) st.rawCalls vals := by
                refine Or.inl ⟨_, List.mem_cons_self, a, ha, ?_⟩
                rw [directPairRaw_iff]
                simp only [ha, ↓reduceIte]
                exact heq
              exact hzero_of_coll p.1 p.2 hc
          rw [hzero_lhs]
          exact zero_le
        · push Not at hhit
          have hlook : invLookup realCache y = invLookup st.dirCache y :=
            hmatch.invLookup_eq y hhit
          cases hl : invLookup st.dirCache y with
          | some ans =>
            rw [forgetfulAnswer_inverse_of_some hl,
              forgetfulAnswer_inverse_of_some (hlook.trans hl), PMF.pure_bind, PMF.pure_bind]
            have hgood1 : ¬ HasRawCollision iv k
                (⟨st.rawCalls.length, .inverse y, (ans, y)⟩ :: st.directs) st.rawCalls vals := by
              rintro (⟨d, hd, a, ha, hpair⟩ | h2)
              · simp only [List.mem_cons] at hd
                rcases hd with rfl | hd'
                · rw [directPairRaw_iff] at hpair
                  simp only [ha, ↓reduceIte] at hpair
                  exact hhit a ha hpair
                · exact hgood (Or.inl ⟨d, hd', a, ha, hpair⟩)
              · exact hgood (Or.inr h2)
            exact ih ans log _ vals realCache (hinv_step ans st.dirCache)
              (cacheMatches_cons_direct_hit hmatch _) hgood1
          | none =>
            rw [forgetfulAnswer_inverse_of_none hl,
              forgetfulAnswer_inverse_of_none (hlook.trans hl), PMF.bind_map, PMF.bind_map,
              PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
            refine tsum_le_tsum fun ans ↦ ?_
            gcongr
            have hgood1 : ¬ HasRawCollision iv k
                (⟨st.rawCalls.length, .inverse y, (ans, y)⟩ :: st.directs) st.rawCalls vals := by
              rintro (⟨d, hd, a, ha, hpair⟩ | h2)
              · simp only [List.mem_cons] at hd
                rcases hd with rfl | hd'
                · rw [directPairRaw_iff] at hpair
                  simp only [ha, ↓reduceIte] at hpair
                  exact hhit a ha hpair
                · exact hgood (Or.inl ⟨d, hd', a, ha, hpair⟩)
              · exact hgood (Or.inr h2)
            exact ih ans log _ vals ((ans, y) :: realCache)
              (hinv_step ans ((ans, y) :: st.dirCache))
              (cacheMatches_cons_direct_miss hmatch (.inverse y) ans) hgood1
    | enc n ad pt =>
      by_cases hseen : n ∈ log.map Prod.fst
      · have hlhs :
            OracleComp.runWith idealTranscriptOracle
              (PFunctor.FreeM.liftBind (.enc n ad pt) cont) (log, st) =
            OracleComp.runWith idealTranscriptOracle (cont none) (log, st) := by
          rw [hbind, OracleComp.runWith_bind, OracleComp.runWith_query,
            idealTranscriptOracle_enc_of_mem _ _ _ _ hseen, PMF.pure_bind]
        have hrhs :
            compileRealLogged iv k (PFunctor.FreeM.liftBind (.enc n ad pt) cont) log vals =
            compileRealLogged iv k (cont none) log vals :=
          compileRealLogged_enc_of_mem iv k n ad pt cont vals hseen
        rw [hlhs, hrhs]
        exact ih none log st vals realCache hinv hmatch hgood
      · have hlhs :
            ((OracleComp.runWith idealTranscriptOracle
                (PFunctor.FreeM.liftBind (.enc n ad pt) cont) (log, st)).bind fun (a, (log', st')) ↦
              (sampleVals (st'.rawCalls.drop st.rawCalls.length)).bind fun newVals ↦
                guardRawCollision iv k st'.directs st'.rawCalls (vals ++ newVals)
                  (K_shadow (a, log') st' (vals ++ newVals))) =
            (shadowSymfrogEncrypt st.rawCalls.length n ad pt).bind fun (res, specs) ↦
              (sampleVals specs).bind fun vs ↦
                let entry : EncLogEntry := (n, ad, res.1.toList, res.2)
                let st₁ : TranscriptState :=
                  ⟨st.directs, st.dirCache, st.rawCalls ++ specs,
                    (entry, st.rawCalls.length) :: st.encStarts⟩
                (OracleComp.runWith idealTranscriptOracle (cont (some res))
                    (entry :: log, st₁)).bind fun (a, (log', st')) ↦
                  (sampleVals (st'.rawCalls.drop st₁.rawCalls.length)).bind fun restVs ↦
                    guardRawCollision iv k st'.directs st'.rawCalls ((vals ++ vs) ++ restVs)
                      (K_shadow (a, log') st' ((vals ++ vs) ++ restVs)) := by
          rw [hbind, OracleComp.runWith_bind, OracleComp.runWith_query,
            idealTranscriptOracle_enc_of_not_mem _ _ _ _ hseen]
          simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
          ext x
          simp only [PMF.bind_apply]
          refine tsum_congr fun (res, specs) ↦ ?_
          by_cases hsh : (res, specs) ∈ (shadowSymfrogEncrypt st.rawCalls.length n ad pt).support
          · congr 1
            let entry : EncLogEntry := (n, ad, res.1.toList, res.2)
            let st₁ : TranscriptState :=
              ⟨st.directs, st.dirCache, st.rawCalls ++ specs,
                (entry, st.rawCalls.length) :: st.encStarts⟩
            have hinv₁ := transStateInv_step_enc hinv hseen hsh
            have hinner :
                ((OracleComp.runWith idealTranscriptOracle (cont (some res))
                    (entry :: log, st₁)).bind fun (a, (log', st')) ↦
                  (sampleVals (st'.rawCalls.drop st.rawCalls.length)).bind fun newVals ↦
                    guardRawCollision iv k st'.directs st'.rawCalls (vals ++ newVals)
                      (K_shadow (a, log') st' (vals ++ newVals))) =
                ((OracleComp.runWith idealTranscriptOracle (cont (some res))
                    (entry :: log, st₁)).bind fun (a, (log', st')) ↦
                  (sampleVals specs).bind fun vs ↦
                    (sampleVals (st'.rawCalls.drop st₁.rawCalls.length)).bind fun restVs ↦
                      guardRawCollision iv k st'.directs st'.rawCalls ((vals ++ vs) ++ restVs)
                        (K_shadow (a, log') st' ((vals ++ vs) ++ restVs))) := by
              ext y
              simp only [PMF.bind_apply]
              refine tsum_congr fun r ↦ ?_
              by_cases hr : r ∈
                  (OracleComp.runWith idealTranscriptOracle (cont (some res))
                    (entry :: log, st₁)).support
              · congr 1
                obtain ⟨_, ⟨extra, hraw'⟩, _⟩ :=
                  runWith_idealTranscriptOracle_extends (cont (some res)) hinv₁ hr
                have hdrop1 : r.2.2.rawCalls.drop st.rawCalls.length = specs ++ extra := by
                  rw [hraw', show st₁.rawCalls = st.rawCalls ++ specs from rfl, List.append_assoc,
                    List.drop_left]
                have hdrop2 : r.2.2.rawCalls.drop st₁.rawCalls.length = extra := by
                  rw [hraw', List.drop_left]
                have hpmf :
                    ((sampleVals (r.2.2.rawCalls.drop st.rawCalls.length)).bind fun newVals ↦
                      guardRawCollision iv k r.2.2.directs r.2.2.rawCalls (vals ++ newVals)
                        (K_shadow (r.1, r.2.1) r.2.2 (vals ++ newVals))) =
                    ((sampleVals specs).bind fun vs ↦
                      (sampleVals (r.2.2.rawCalls.drop st₁.rawCalls.length)).bind fun restVs ↦
                        guardRawCollision iv k r.2.2.directs r.2.2.rawCalls
                            ((vals ++ vs) ++ restVs)
                          (K_shadow (r.1, r.2.1) r.2.2 ((vals ++ vs) ++ restVs))) := by
                  rw [hdrop1, hdrop2, sampleVals_append, PMF.bind_bind]
                  simp only [PMF.bind_map, Function.comp_def, List.append_assoc]
                exact congrFun (congrArg DFunLike.coe hpmf) y
              · simp [(PMF.apply_eq_zero_iff _ _).mpr hr]
            have hpmf := hinner.trans (PMF.bind_comm _ _ _)
            simpa only [PMF.bind_apply] using congrFun (congrArg DFunLike.coe hpmf) x
          · simp [(PMF.apply_eq_zero_iff _ _).mpr hsh]
        have hrhs :
            (((OracleComp.interpret forgetfulAnswer
                (compileRealLogged iv k (PFunctor.FreeM.liftBind (.enc n ad pt) cont) log vals)).run
                  realCache).bind fun (out, c') ↦ K_real out c') =
            (((OracleComp.interpret forgetfulAnswer
                (querySymfrogEncryptLogged iv k n ad pt)).run realCache).bind fun ((res, vs), c1) ↦
              ((OracleComp.interpret forgetfulAnswer
                  (compileRealLogged iv k (cont (some res))
                    ((n, ad, res.1.toList, res.2) :: log) (vals ++ vs))).run c1).bind
                fun (out, c') ↦ K_real out c') := by
          rw [compileRealLogged_enc_of_not_mem _ _ _ _ _ _ _ hseen]
          simp only [OracleComp.interpret_bind, StateT.run_bind, monad_bind_eq_bind, PMF.bind_bind]
        rw [hlhs, hrhs]
        refine step_symfrogEncrypt iv k n ad pt st vals realCache hinv.closed hinv.dirBounded
          hmatch hgood
          (fun res specs vs ↦
            let entry : EncLogEntry := (n, ad, res.1.toList, res.2)
            let st₁ : TranscriptState :=
              ⟨st.directs, st.dirCache, st.rawCalls ++ specs,
                (entry, st.rawCalls.length) :: st.encStarts⟩
            (OracleComp.runWith idealTranscriptOracle (cont (some res))
                (entry :: log, st₁)).bind fun (a, (log', st')) ↦
              (sampleVals (st'.rawCalls.drop st₁.rawCalls.length)).bind fun restVs ↦
                guardRawCollision iv k st'.directs st'.rawCalls ((vals ++ vs) ++ restVs)
                  (K_shadow (a, log') st' ((vals ++ vs) ++ restVs)))
          (fun res vs c1 ↦
            ((OracleComp.interpret forgetfulAnswer
                (compileRealLogged iv k (cont (some res))
                  ((n, ad, res.1.toList, res.2) :: log) (vals ++ vs))).run c1).bind
              fun (out, c') ↦ K_real out c') P ?_ ?_
        · intro res specs vs hsh hlen_vs hc
          let entry : EncLogEntry := (n, ad, res.1.toList, res.2)
          let st₁ : TranscriptState :=
            ⟨st.directs, st.dirCache, st.rawCalls ++ specs,
              (entry, st.rawCalls.length) :: st.encStarts⟩
          have hinv₁ := transStateInv_step_enc hinv hseen hsh
          refine toOuterMeasure_bind_eq_zero _ _ _ fun ⟨a, log', st'⟩ hr ↦
            toOuterMeasure_bind_eq_zero _ _ _ fun restVs _ ↦ ?_
          obtain ⟨hdir', ⟨extra, hraw'⟩, _⟩ :=
            runWith_idealTranscriptOracle_extends (cont (some res)) hinv₁ hr
          have hc' : HasRawCollision iv k st'.directs st'.rawCalls
              ((vals ++ vs) ++ restVs) := by
            rw [hraw']
            exact hasRawCollision_of_extends iv k hinv₁.closed
              (by simp [hmatch.len_eq, hlen_vs]) hdir' hc
          rw [guardRawCollision_of_pos hc', PMF.toOuterMeasure_pure_apply]
          simp
        · intro res specs vs c1 hsh _ hmatch1 hgood1
          let entry : EncLogEntry := (n, ad, res.1.toList, res.2)
          let st₁ : TranscriptState :=
            ⟨st.directs, st.dirCache, st.rawCalls ++ specs,
              (entry, st.rawCalls.length) :: st.encStarts⟩
          have hmatch1' : CacheMatches iv k c1 st₁ (vals ++ vs) :=
            { len_eq := hmatch1.len_eq
              lookup_eq := hmatch1.lookup_eq
              invLookup_eq := hmatch1.invLookup_eq
              dom_cover := hmatch1.dom_cover }
          exact ih (some res) (entry :: log) st₁ (vals ++ vs) c1
            (transStateInv_step_enc hinv hseen hsh) hmatch1' hgood1

/-- Master continuation-passing coupling theorem between `idealTranscriptRun D` + `sampleVals` and
`compileRealLogged iv k D` under `forgetfulAnswer`. -/
theorem coupling_compileRealLogged {α β : Type} (iv : IV) (k : Key)
    (D : OracleComp IdealAEADSpec α)
    (K_shadow : (α × List EncLogEntry) → TranscriptState → List State → PMF (Option β))
    (K_real : (α × List EncLogEntry × List State) → Cache State → PMF β)
    (P : β → Prop)
    (hK : ∀ a log st vals realCache,
      TransStateInv log st →
      CacheMatches iv k realCache st vals →
      ¬ HasRawCollision iv k st.directs st.rawCalls vals →
      (K_shadow (a, log) st vals).toOuterMeasure {x | ∃ b, x = some b ∧ P b} ≤
        (K_real (a, log, vals) realCache).toOuterMeasure {b | P b}) :
    ((idealTranscriptRun D).bind fun (res, st) ↦
      (sampleVals st.rawCalls).bind fun vals ↦
        guardRawCollision iv k st.directs st.rawCalls vals
          (K_shadow res st vals)).toOuterMeasure {x | ∃ b, x = some b ∧ P b} ≤
    (((OracleComp.interpret forgetfulAnswer (compileRealLogged iv k D [] [])).run []).bind
      fun (out, realCache) ↦ K_real out realCache).toOuterMeasure {b | P b} := by
  have hlhs :
      ((idealTranscriptRun D).bind fun (res, st) ↦
        (sampleVals st.rawCalls).bind fun vals ↦
          guardRawCollision iv k st.directs st.rawCalls vals
            (K_shadow res st vals)) =
      ((OracleComp.runWith idealTranscriptOracle D ([], emptyTranscriptState)).bind
        fun (a, (log', st')) ↦
          (sampleVals (st'.rawCalls.drop emptyTranscriptState.rawCalls.length)).bind
            fun newVals ↦
              guardRawCollision iv k st'.directs st'.rawCalls ([] ++ newVals)
                (K_shadow (a, log') st' ([] ++ newVals))) := by
    simp only [idealTranscriptRun_eq_map, emptyTranscriptState_rawCalls, PMF.bind_map,
      Function.comp_def, List.length_nil, List.drop_zero, List.nil_append]
  rw [hlhs]
  exact coupling_compileRealLogged_aux iv k D K_shadow K_real P hK [] emptyTranscriptState [] []
    transStateInv_empty (cacheMatches_empty iv k) (by
      rintro (⟨_, _, _, ha, _⟩ | ⟨_, _, ha, _, _, _⟩) <;>
        exact Nat.not_lt_zero _ ha)

/-! ### IND-CPA shadow distribution, domination, and deferred collision budget -/

/-- Joint shadow distribution `(k, (a, log), st, vals)` coupling `realForgetfulDetRun` and
`idealForgetfulDetRun`. -/
@[expose] noncomputable def shadowRun {α : Type} (D : OracleComp IdealAEADSpec α) :
    PMF (Key × (α × List EncLogEntry) × TranscriptState × List State) :=
  (PMF.uniformOfFintype Key).bind fun k ↦
    (idealTranscriptRun D).bind fun (res, st) ↦
      (sampleVals st.rawCalls).map fun vals ↦ (k, res, st, vals)

/-- The `(α × List EncLogEntry)` marginal of `shadowRun D` equals `idealForgetfulDetRun D`. -/
theorem shadowRun_map_ideal {α : Type} (D : OracleComp IdealAEADSpec α) :
    (shadowRun D).map (fun r ↦ r.2.1) = idealForgetfulDetRun D := by
  simp only [shadowRun, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hinner : ∀ k : Key,
      ((idealTranscriptRun D).bind fun x ↦
        (sampleVals x.2.rawCalls).map fun _ ↦ x.1) = idealForgetfulDetRun D := fun _ ↦ by
    have hconst : ∀ x : (α × List EncLogEntry) × TranscriptState,
        (sampleVals x.2.rawCalls).map (fun _ ↦ x.1) = PMF.pure x.1 := fun x ↦ by
      rw [← PMF.bind_pure_comp]
      exact PMF.bind_const _ _
    simp_rw [hconst]
    change (idealTranscriptRun D).bind (PMF.pure ∘ Prod.fst) = idealForgetfulDetRun D
    rw [PMF.bind_pure_comp, idealTranscriptRun_map_fst]
  exact (congrArg (PMF.bind _) (funext hinner)).trans (PMF.bind_const _ _)

/-- Good-event domination for IND-CPA: for any predicate `Q` on `α × List EncLogEntry`,
`shadowRun D {Q ∧ ¬ HasRawCollision} ≤ (realForgetfulDetRun iv D) {Q}`. -/
theorem shadowRun_good_le_realForgetful {α : Type} (iv : IV) (D : OracleComp IdealAEADSpec α)
    (Q : α × List EncLogEntry → Prop) :
    (shadowRun D).toOuterMeasure
        {r | Q r.2.1 ∧ ¬ HasRawCollision iv r.1 r.2.2.1.directs r.2.2.1.rawCalls r.2.2.2} ≤
      (realForgetfulDetRun iv D).toOuterMeasure {y | Q y} := by
  classical
  rw [realForgetfulDetRun_eq]
  unfold shadowRun
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  refine tsum_le_tsum fun k ↦ ?_
  gcongr
  have hlhs_eq :
      ((idealTranscriptRun D).bind fun (res, st) ↦
        (sampleVals st.rawCalls).map fun vals ↦ (k, res, st, vals)).toOuterMeasure
        {r | Q r.2.1 ∧ ¬ HasRawCollision iv r.1 r.2.2.1.directs r.2.2.1.rawCalls r.2.2.2} =
      ((idealTranscriptRun D).bind fun (res, st) ↦
        (sampleVals st.rawCalls).bind fun vals ↦
          guardRawCollision iv k st.directs st.rawCalls vals
            (PMF.pure (some res))).toOuterMeasure {x | ∃ b, x = some b ∧ Q b} := by
    simp only [PMF.toOuterMeasure_bind_apply]
    refine tsum_congr fun (⟨a, log⟩, st) ↦ ?_
    congr 1
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun vals ↦ ?_
    by_cases hc : HasRawCollision iv k st.directs st.rawCalls vals
    · rw [guardRawCollision_of_pos hc, PMF.toOuterMeasure_pure_apply]
      simp [hc]
    · rw [guardRawCollision_of_neg hc, PMF.toOuterMeasure_pure_apply]
      by_cases hq : Q (a, log) <;> simp [hc, hq]
  have hrhs_eq :
      (((OracleComp.interpret forgetfulAnswer (compileReal iv k D [])).run []).map
          Prod.fst).toOuterMeasure {y | Q y} =
      (((OracleComp.interpret forgetfulAnswer (compileRealLogged iv k D [] [])).run []).bind
        fun (out, _) ↦ PMF.pure (out.1, out.2.1)).toOuterMeasure {b | Q b} := by
    rw [← run_forgetful_compileRealLogged_map iv k D [] [] [], ← PMF.bind_pure_comp]
    rfl
  rw [hlhs_eq, hrhs_eq]
  exact coupling_compileRealLogged iv k D (fun res _ _ ↦ PMF.pure (some res))
    (fun out _ ↦ PMF.pure (out.1, out.2.1)) Q fun a log _ _ _ _ _ _ ↦ by
      rw [PMF.toOuterMeasure_pure_apply, PMF.toOuterMeasure_pure_apply]
      by_cases hq : Q (a, log) <;> simp [hq]

/-- Deferred-sampling collision budget bound for `shadowRun D`:
`Pr[HasRawCollision] ≤ (q - 1).choose 2 / 2^512 + q.choose 2 / 2^1024`. -/
theorem shadowRun_bad_le_budget {α : Type} (iv : IV) {D : OracleComp IdealAEADSpec α} {q : ℕ}
    (hcost : OracleComp.IsCostBounded aeadPermCost D q) :
    (shadowRun D).toOuterMeasure
        {r | HasRawCollision iv r.1 r.2.2.1.directs r.2.2.1.rawCalls r.2.2.2} ≤
      ((q - 1).choose 2 : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹ +
        (q.choose 2 : ℝ≥0∞) * (2 ^ 1024 : ℝ≥0∞)⁻¹ := by
  have hcomm :
      shadowRun D =
        (idealTranscriptRun D).bind fun (res, st) ↦
          (PMF.uniformOfFintype (Key × (Fin st.rawCalls.length → State))).map fun ω ↦
            (ω.1, res, st, List.ofFn fun a : Fin st.rawCalls.length ↦
              evalOutputRaw (st.rawCalls[a.val]'a.isLt) (ω.2 a)) := by
    unfold shadowRun
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun (res, st) ↦ ?_)
    simp_rw [sampleVals_eq_map_uniform, PMF.map_comp]
    simp only [Function.comp_def]
    exact uniformOfFintype_bind_map (fun (k : Key) (U : Fin st.rawCalls.length → State) ↦
      (k, res, st, List.ofFn fun a : Fin st.rawCalls.length ↦
        evalOutputRaw (st.rawCalls[a.val]'a.isLt) (U a)))
  rw [hcomm, PMF.toOuterMeasure_bind_apply]
  let B : ℝ≥0∞ :=
    ((q - 1).choose 2 : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹ +
      (q.choose 2 : ℝ≥0∞) * (2 ^ 1024 : ℝ≥0∞)⁻¹
  calc
    ∑' x : (α × List EncLogEntry) × TranscriptState,
        (idealTranscriptRun D x) *
          ((PMF.uniformOfFintype (Key × (Fin x.2.rawCalls.length → State))).map _).toOuterMeasure _
      ≤ ∑' x : (α × List EncLogEntry) × TranscriptState, (idealTranscriptRun D x) * B := by
        refine tsum_le_tsum fun (res, st) ↦ ?_
        by_cases hmem : (res, st) ∈ (idealTranscriptRun D).support
        · gcongr
          obtain ⟨hinv, hbudget⟩ := mem_support_idealTranscriptRun_inv hcost hmem
          rw [PMF.toOuterMeasure_map_apply]
          by_cases hpos : 0 < st.rawCalls.length
          · have hset :
                (fun ω : Key × (Fin st.rawCalls.length → State) ↦
                  (ω.1, res, st, List.ofFn fun a : Fin st.rawCalls.length ↦
                    evalOutputRaw (st.rawCalls[a.val]'a.isLt) (ω.2 a))) ⁻¹'
                  {r | HasRawCollision iv r.1 r.2.2.1.directs r.2.2.1.rawCalls r.2.2.2} =
                {ω : Key × (Fin st.rawCalls.length → State) |
                  HasScheduleCollision iv (toCallSchedule st.rawCalls hinv.closed)
                    st.directs ω.1 ω.2} := by
              ext ω
              exact hasRawCollision_iff_hasScheduleCollision iv st.rawCalls hinv.closed
                st.directs ω.1 ω.2
            rw [hset]
            have hvalid := transStateInv_validCallSchedule hinv
            obtain ⟨n0, hn0⟩ := hinv.head_init hpos
            have hi_pos : st.rawCalls.length = 0 ∨
                ∃ a : Fin st.rawCalls.length,
                  ((toCallSchedule st.rawCalls hinv.closed a).input).isInit = true := by
              refine Or.inr ⟨⟨0, hpos⟩, ?_⟩
              rw [(toCallSchedule_input_eq_init_iff st.rawCalls hinv.closed ⟨0, hpos⟩ n0).mpr hn0]
              rfl
            exact prob_scheduleCollision_le_budget iv hvalid st.directs hbudget hi_pos
          · have hlen0 : st.rawCalls.length = 0 := by omega
            have hemp :
                (fun ω : Key × (Fin st.rawCalls.length → State) ↦
                  (ω.1, res, st, List.ofFn fun a : Fin st.rawCalls.length ↦
                    evalOutputRaw (st.rawCalls[a.val]'a.isLt) (ω.2 a))) ⁻¹'
                  {r | HasRawCollision iv r.1 r.2.2.1.directs r.2.2.1.rawCalls r.2.2.2} = ∅ := by
              ext ω
              simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
              rintro (⟨_, _, _, ha, _⟩ | ⟨_, _, ha, _, _, _⟩) <;> omega
            rw [hemp, MeasureTheory.measure_empty]
            exact zero_le
        · rw [(PMF.apply_eq_zero_iff _ _).mpr hmem, zero_mul, zero_mul]
    _ = (∑' x, idealTranscriptRun D x) * B := ENNReal.tsum_mul_right
    _ = B := by rw [PMF.tsum_coe, one_mul]

end Papers.arxiv_2602_17900
