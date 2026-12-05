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


public import Papers.arxiv_2602_17900.ForgeSchedule
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.Product
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unified Deferred-Sampling Forgery Bound

This module couples `shadowForgeRun` to `compileForgeSmart` under `forgetfulAnswer` and proves
`forge_transcript_det_bound`, the unified deterministic forgery probability bound
`≤ q(q - 1) / 2^(c + 1) + 2^(-t)` used by `INTCTXT.lean` for both Theorem 2 (`main.tex:321–331`)
and the Section 8.4 header-tag forgery bound (`main.tex:333–335`).

## Main results

* `Papers.arxiv_2602_17900.forge_transcript_det_bound`: unified deterministic forgery probability
  bound `≤ q(q - 1) / 2^(c + 1) + 2^(-t)` for any transcript-based forgery game whose total
  permutation-call budget `q` includes verification.
-/

public section

namespace Papers.arxiv_2602_17900

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.PMF Cslib.RandomPermutation
open scoped ENNReal

private theorem toOuterMeasure_bind_eq_zero_local {α β : Type*} (p : PMF α) (f : α → PMF β)
    (s : Set β) (h : ∀ a ∈ p.support, (f a).toOuterMeasure s = 0) :
    (p.bind f).toOuterMeasure s = 0 := by
  rw [PMF.toOuterMeasure_bind_apply]
  have hz : ∀ a, p a * (f a).toOuterMeasure s = 0 := fun a ↦ by
    by_cases ha : a ∈ p.support
    · rw [h a ha, mul_zero]
    · rw [(PMF.apply_eq_zero_iff _ _).mpr ha, zero_mul]
  simp only [hz, tsum_zero]

private theorem toOuterMeasure_pure_some_le {β : Type*} (b : β) (Q : β → Prop) :
    (PMF.pure (some b)).toOuterMeasure {x | ∃ y, x = some y ∧ Q y} ≤
      (PMF.pure b).toOuterMeasure {y | Q y} := by
  rw [PMF.toOuterMeasure_pure_apply, PMF.toOuterMeasure_pure_apply]
  by_cases hq : Q b <;> simp [hq]

private theorem mem_support_idealTranscriptRun_total {α : Type} {outCost : α → ℕ}
    {D : OracleComp IdealAEADSpec α} {q : ℕ}
    (hcost : IsTotalCostBounded aeadPermCost outCost D q)
    {a : α} {log : List EncLogEntry} {st : TranscriptState}
    (hmem : ((a, log), st) ∈ (idealTranscriptRun D).support) :
    TransStateInv log st ∧ EncStartsSumInv log st ∧
      st.directs.length + st.rawCalls.length + outCost a ≤ q := by
  have hmem' : (a, (log, st)) ∈
      (OracleComp.runWith idealTranscriptOracle D ([], emptyTranscriptState)).support := by
    rw [idealTranscriptRun_eq_map, PMF.mem_support_map_iff] at hmem
    rcases hmem with ⟨⟨a', log', st'⟩, hsup, hEq⟩
    cases hEq
    exact hsup
  obtain ⟨hinv, hsum, hbud⟩ := runWith_idealTranscriptOracle_total hcost [] emptyTranscriptState
    a log st transStateInv_empty ⟨rfl, fun _ _ _ h ↦ by simp at h⟩ hmem'
  simp only [emptyTranscriptState_directs, emptyTranscriptState_rawCalls, List.length_nil,
    Nat.sub_zero] at hbud
  exact ⟨hinv, hsum, hbud⟩

private theorem shadowForgeRun_good_le_forgetful {α : Type} (iv : IV)
    (getNonce : α → Nonce) (getSteps : α → List TranscriptStep) (getTag : α → Tag)
    (isFresh : α → List EncLogEntry → Bool)
    (hne : ∀ a, getSteps a ≠ [])
    {D : OracleComp IdealAEADSpec α} {q : ℕ}
    (hcost : IsTotalCostBounded aeadPermCost (fun a ↦ 1 + (getSteps a).length) D q)
    (Q : Bool → Prop) :
    (shadowForgeRun getNonce getSteps isFresh D).toOuterMeasure
      {r | Q (forgePred getNonce getSteps getTag isFresh r.2.1.1 r.2.1.2 r.2.2.1 r.2.2.2) ∧
        ¬ HasRawCollision iv r.1 r.2.2.1.directs
          (r.2.2.1.rawCalls ++ extSpecs getNonce getSteps isFresh r.2.1.1 r.2.1.2 r.2.2.1)
          r.2.2.2} ≤
    ((PMF.uniformOfFintype Key).bind fun k ↦
      ((OracleComp.interpret forgetfulAnswer
        (compileForgeSmart iv k getNonce getSteps getTag isFresh D)).run []).map
          Prod.fst).toOuterMeasure {b | Q b} := by
  classical
  rw [shadowForgeRun_eq, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  refine tsum_le_tsum fun k ↦ ?_
  gcongr
  let K_shadow : (α × List EncLogEntry) → TranscriptState → List State → PMF (Option Bool) :=
    fun (a, log) st vals ↦
      if EncStartsSumInv log st then
        let ext := extSpecs getNonce getSteps isFresh a log st
        (sampleVals ext).bind fun extVals ↦
          if HasRawCollision iv k st.directs (st.rawCalls ++ ext) (vals ++ extVals) then
            PMF.pure none
          else
            PMF.pure (some (forgePred getNonce getSteps getTag isFresh a log st (vals ++ extVals)))
      else
        PMF.pure none
  let K_real : (α × List EncLogEntry × List State) → Cache State → PMF Bool :=
    fun (a, log, vals) realCache ↦
      ((OracleComp.interpret forgetfulAnswer
        (verifySmart iv k getNonce getSteps getTag isFresh a log vals)).run realCache).map Prod.fst
  have hlhs_eq :
      ((idealTranscriptRun D).bind fun ((a, log), st) ↦
        (sampleVals (st.rawCalls ++ extSpecs getNonce getSteps isFresh a log st)).map fun allVals ↦
          (k, (a, log), st, allVals)).toOuterMeasure
        {r | Q (forgePred getNonce getSteps getTag isFresh r.2.1.1 r.2.1.2 r.2.2.1 r.2.2.2) ∧
          ¬ HasRawCollision iv r.1 r.2.2.1.directs
            (r.2.2.1.rawCalls ++ extSpecs getNonce getSteps isFresh r.2.1.1 r.2.1.2 r.2.2.1)
            r.2.2.2} =
      ((idealTranscriptRun D).bind fun (res, st) ↦
        (sampleVals st.rawCalls).bind fun vals ↦
          guardRawCollision iv k st.directs st.rawCalls vals
            (K_shadow res st vals)).toOuterMeasure {x | ∃ b, x = some b ∧ Q b} := by
    simp only [PMF.toOuterMeasure_bind_apply]
    refine tsum_congr fun (⟨a, log⟩, st) ↦ ?_
    by_cases hmem : ((a, log), st) ∈ (idealTranscriptRun D).support
    · congr 1
      obtain ⟨hinv, hsum, _⟩ := mem_support_idealTranscriptRun_total hcost hmem
      rw [sampleVals_append, PMF.map_bind, PMF.toOuterMeasure_bind_apply]
      refine tsum_congr fun vals ↦ ?_
      by_cases hvs : vals ∈ (sampleVals st.rawCalls).support
      · congr 1
        have hlen_vals := length_of_mem_support_sampleVals hvs
        by_cases hc0 : HasRawCollision iv k st.directs st.rawCalls vals
        · rw [guardRawCollision_of_pos hc0]
          have h0_rhs : (PMF.pure (none : Option Bool)).toOuterMeasure
              {x | ∃ b, x = some b ∧ Q b} = 0 := by
            rw [PMF.toOuterMeasure_pure_apply]
            simp
          rw [h0_rhs, PMF.map_comp, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
          exact tsum_eq_zero_iff.mpr fun extVals ↦ by
            have hc1 : HasRawCollision iv k st.directs
                (st.rawCalls ++ extSpecs getNonce getSteps isFresh a log st) (vals ++ extVals) :=
              hasRawCollision_append_raw iv k st.directs st.rawCalls _ vals extVals
                hinv.closed hlen_vals hc0
            simp [hc1]
        · rw [guardRawCollision_of_neg hc0]
          simp only [K_shadow, hsum, ↓reduceIte]
          rw [PMF.map_comp, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply,
            PMF.toOuterMeasure_bind_apply]
          refine tsum_congr fun extVals ↦ ?_
          by_cases hc1 : HasRawCollision iv k st.directs
              (st.rawCalls ++ extSpecs getNonce getSteps isFresh a log st) (vals ++ extVals)
          · simp only [hc1, ↓reduceIte, PMF.toOuterMeasure_pure_apply]
            simp [hc1]
          · simp only [hc1, ↓reduceIte, PMF.toOuterMeasure_pure_apply]
            cases hfp : forgePred getNonce getSteps getTag isFresh a log st (vals ++ extVals)
            · by_cases hq : Q false <;> simp [hc1, hfp, hq]
            · by_cases hq : Q true <;> simp [hc1, hfp, hq]
      · simp [(PMF.apply_eq_zero_iff _ _).mpr hvs]
    · simp [(PMF.apply_eq_zero_iff _ _).mpr hmem]
  have hrhs_eq :
      (((OracleComp.interpret forgetfulAnswer
          (compileForgeSmart iv k getNonce getSteps getTag isFresh D)).run []).map
            Prod.fst).toOuterMeasure {b | Q b} =
      (((OracleComp.interpret forgetfulAnswer (compileRealLogged iv k D [] [])).run []).bind
        fun (out, realCache) ↦ K_real out realCache).toOuterMeasure {b | Q b} := by
    have hpmf :
        ((OracleComp.interpret forgetfulAnswer
          (compileForgeSmart iv k getNonce getSteps getTag isFresh D)).run []).map Prod.fst =
        ((OracleComp.interpret forgetfulAnswer (compileRealLogged iv k D [] [])).run []).bind
          fun (out, realCache) ↦ K_real out realCache := by
      simp only [compileForgeSmart_eq, OracleComp.interpret_bind, StateT.run_bind,
        monad_bind_eq_bind, PMF.map_bind, K_real]
    rw [hpmf]
  rw [hlhs_eq, hrhs_eq]
  refine coupling_compileRealLogged iv k D K_shadow K_real Q fun a log st vals realCache
    hinv hmatch hgood ↦ ?_
  dsimp only [K_shadow, K_real]
  by_cases hsum : EncStartsSumInv log st
  · simp only [hsum, ↓reduceIte]
    by_cases hfr : isFresh a log = true
    · cases hlook : logStartIdx log (getNonce a) with
      | none =>
        rw [verifySmart_of_fresh_none _ _ _ _ _ _ vals hfr hlook]
        let specInit : RawCallSpec := ⟨.init (getNonce a), none⟩
        let steps := getSteps a
        let restSpecs := chainTranscriptSpecs st.rawCalls.length (st.rawCalls.length + 1) steps
        have hext_eq : extSpecs getNonce getSteps isFresh a log st = specInit :: restSpecs :=
          extSpecs_of_fresh_none getNonce getSteps isFresh st hfr hlook
        rw [hext_eq]
        have hne_steps : steps ≠ [] := hne a
        have hinp0 : ∀ p blk ds, specInit.input = .chain p blk ds → p < st.rawCalls.length := by
          intro _ _ _ h; cases h
        have hclosed1 : CallsClosed (st.rawCalls ++ [specInit]) :=
          callsClosed_append_singleton hinv.closed hinp0
        have hdir1 : DirectsBounded st.directs (st.rawCalls ++ [specInit]).length :=
          fun d hd ↦ (hinv.dirBounded d hd).trans (by simp)
        have hlhs_step :
            ((sampleVals (specInit :: restSpecs)).bind fun extVals ↦
              if HasRawCollision iv k st.directs (st.rawCalls ++ specInit :: restSpecs)
                  (vals ++ extVals) then
                PMF.pure none
              else
                PMF.pure (some (forgePred getNonce getSteps getTag isFresh a log st
                  (vals ++ extVals)))) =
            (PMF.uniformOfFintype State).bind fun s₁ ↦
              (sampleVals restSpecs).bind fun tailVals ↦
                if HasRawCollision iv k st.directs (st.rawCalls ++ specInit :: restSpecs)
                    (vals ++ s₁ :: tailVals) then
                  PMF.pure none
                else
                  PMF.pure (some (forgePred getNonce getSteps getTag isFresh a log st
                    (vals ++ s₁ :: tailVals))) := by
          simp only [sampleVals_cons, specInit, evalOutputRaw_none, PMF.bind_bind,
            PMF.bind_map, Function.comp_def]
        have hrhs_step :
            (((OracleComp.interpret forgetfulAnswer
                (queryPerm (initInput iv k (getNonce a)) >>= fun s₁ ↦
                  queryTranscript s₁ steps >>= fun sFin ↦
                    pure (decide (tagFromRate (outputTransform sFin) = getTag a)))).run
                realCache).map Prod.fst) =
            (forgetfulAnswer (.forward (evalInputRaw iv k vals specInit.input)) realCache).bind
              fun (s₁, c₁) ↦
                ((OracleComp.interpret forgetfulAnswer (queryTranscript s₁ steps)).run c₁).bind
                  fun (sFin, _) ↦
                    PMF.pure (decide (tagFromRate (outputTransform sFin) = getTag a)) := by
          simp only [queryPerm_eq, OracleComp.interpret_bind, OracleComp.interpret_query,
            OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure, monad_bind_eq_bind,
            monad_pure_eq_pure, PMF.map_bind, PMF.pure_map, specInit, evalInputRaw_init]
          rfl
        rw [hlhs_step, hrhs_step]
        refine step_internal_unobserved iv k st vals realCache specInit.input hinv.closed
          hinv.dirBounded hinp0 hmatch hgood
          (fun s₁ ↦ (sampleVals restSpecs).bind fun tailVals ↦
            if HasRawCollision iv k st.directs (st.rawCalls ++ specInit :: restSpecs)
                (vals ++ s₁ :: tailVals) then
              PMF.pure none
            else
              PMF.pure (some (forgePred getNonce getSteps getTag isFresh a log st
                (vals ++ s₁ :: tailVals))))
          (fun s₁ c₁ ↦
            ((OracleComp.interpret forgetfulAnswer (queryTranscript s₁ steps)).run c₁).bind
              fun (sFin, _) ↦
                PMF.pure (decide (tagFromRate (outputTransform sFin) = getTag a))) Q ?_ ?_
        · intro s₁ hc1
          refine toOuterMeasure_bind_eq_zero_local _ _ _ fun tailVals _ ↦ ?_
          have hc_all : HasRawCollision iv k st.directs (st.rawCalls ++ specInit :: restSpecs)
              (vals ++ s₁ :: tailVals) := by
            have h1 := hasRawCollision_append_raw iv k st.directs (st.rawCalls ++ [specInit])
              restSpecs (vals ++ [s₁]) tailVals hclosed1 (by simp [hmatch.len_eq]) hc1
            simpa [List.append_assoc] using h1
          simp [hc_all]
        · intro s₁ hmatch1 hgood1
          have hs1_get :
              (vals ++ [s₁]).getD st.rawCalls.length (zeroBytes 64, zeroBytes 64) = s₁ := by
            rw [list_getD_eq_getElem _ _ _ (by simp [hmatch.len_eq]),
              List.getElem_append_right (by rw [hmatch.len_eq])]
            simp [hmatch.len_eq]
          have hlen1 : (st.appendRaw specInit).rawCalls.length = st.rawCalls.length + 1 := by
            simp
          have hspecs_eq :
              chainTranscriptSpecs st.rawCalls.length
                (st.appendRaw specInit).rawCalls.length steps = restSpecs := by
            rw [hlen1]
          have hstep := step_internal_unobserved_transcript iv k steps st.rawCalls.length
            (st.appendRaw specInit) (vals ++ [s₁])
            ((evalInputRaw iv k vals specInit.input, s₁) :: realCache)
            hclosed1 hdir1 (by simp) hmatch1 hgood1
            (fun tailVals ↦
              if HasRawCollision iv k st.directs (st.rawCalls ++ specInit :: restSpecs)
                  (vals ++ s₁ :: tailVals) then
                PMF.pure none
              else
                PMF.pure (some (forgePred getNonce getSteps getTag isFresh a log st
                  (vals ++ s₁ :: tailVals))))
            (fun sFin _ ↦ PMF.pure (decide (tagFromRate (outputTransform sFin) = getTag a))) Q
            (fun tailVals _ hc ↦ by
              have hc' : HasRawCollision iv k st.directs (st.rawCalls ++ specInit :: restSpecs)
                  (vals ++ s₁ :: tailVals) := by
                simpa [hspecs_eq, List.append_assoc] using hc
              simp [hc'])
            (fun tailVals _ _ _ hgood_fin ↦ by
              have hgood_fin' : ¬ HasRawCollision iv k st.directs
                  (st.rawCalls ++ specInit :: restSpecs) (vals ++ s₁ :: tailVals) := by
                simpa [hspecs_eq, List.append_assoc] using hgood_fin
              have hpred_eq :
                  forgePred getNonce getSteps getTag isFresh a log st (vals ++ s₁ :: tailVals) =
                    decide (tagFromRate (outputTransform
                      (((vals ++ [s₁]) ++ tailVals).getD
                        (if steps.isEmpty then st.rawCalls.length
                          else (st.appendRaw specInit).rawCalls.length + steps.length - 1)
                        (zeroBytes 64, zeroBytes 64))) = getTag a) := by
                have hne_b : steps.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne_steps
                have hidx_eq :
                    st.rawCalls.length + (specInit :: restSpecs).length - 1 =
                      (st.appendRaw specInit).rawCalls.length + steps.length - 1 := by
                  simp only [TranscriptState.appendRaw_rawCalls, List.length_append,
                    List.length_cons, List.length_nil, restSpecs, length_chainTranscriptSpecs]
                  omega
                rw [forgePred_of_not_isEmpty _ _ _ _ _ (by rw [hext_eq]; rfl)]
                simp only [hext_eq, hne_b, Bool.false_eq_true, ↓reduceIte, List.append_assoc,
                  List.singleton_append, hidx_eq]
              rw [hpred_eq]
              simp only [hgood_fin', ↓reduceIte]
              exact toOuterMeasure_pure_some_le _ Q)
          rw [hspecs_eq, hs1_get] at hstep
          exact hstep
      | some p =>
        rcases p with ⟨e, baseIdx⟩
        have hmem_es : (e, baseIdx) ∈ st.encStarts := hsum.lookup_mem (getNonce a) e baseIdx hlook
        obtain ⟨hlen_sl, _, _⟩ := hinv.enc_slices (e, baseIdx) hmem_es
        cases hdiff : firstDiffIdx (getSteps a) (aeadTranscript e.2.1 e.2.2.1) with
        | none =>
          rw [verifySmart_of_fresh_some_none _ _ _ _ _ _ vals hfr hlook hdiff]
          have hext_eq : extSpecs getNonce getSteps isFresh a log st = [] :=
            extSpecs_of_fresh_some_none getNonce getSteps isFresh st hfr hlook hdiff
          rw [hext_eq]
          simp only [sampleVals_nil, List.append_nil, hgood, ↓reduceIte, OracleComp.interpret_pure,
            StateT.run_pure, monad_pure_eq_pure, PMF.pure_bind, PMF.pure_map]
          have hfp : forgePred getNonce getSteps getTag isFresh a log st vals = false :=
            forgePred_of_isEmpty _ _ _ _ _ (by rw [hext_eq]; rfl)
          rw [hfp]
          exact toOuterMeasure_pure_some_le false Q
        | some idx =>
          rw [verifySmart_of_fresh_some_some _ _ _ _ _ _ vals hfr hlook hdiff]
          obtain ⟨hidx1, hidx2, _, _⟩ := firstDiffIdx_eq_some hdiff
          have hpred_lt : baseIdx + idx < st.rawCalls.length := by
            simp only [symfrogPermCalls_eq_one_add_length] at hlen_sl
            omega
          let suf := (getSteps a).drop idx
          have hext_eq : extSpecs getNonce getSteps isFresh a log st =
              chainTranscriptSpecs (baseIdx + idx) st.rawCalls.length suf :=
            extSpecs_of_fresh_some_some getNonce getSteps isFresh st hfr hlook hdiff
          rw [hext_eq]
          have hne_suf : suf ≠ [] := by
            intro h
            have := congrArg List.length h
            simp only [suf, List.length_drop, List.length_nil] at this
            omega
          have hrhs_step :
              (((OracleComp.interpret forgetfulAnswer
                  (queryTranscript (vals.getD (baseIdx + idx) (zeroBytes 64, zeroBytes 64))
                      suf >>= fun sFin ↦
                    pure (decide (tagFromRate (outputTransform sFin) = getTag a)))).run
                  realCache).map Prod.fst) =
              ((OracleComp.interpret forgetfulAnswer
                  (queryTranscript (vals.getD (baseIdx + idx) (zeroBytes 64, zeroBytes 64))
                    suf)).run realCache).bind fun (sFin, _) ↦
                PMF.pure (decide (tagFromRate (outputTransform sFin) = getTag a)) := by
            simp only [OracleComp.interpret_bind, OracleComp.interpret_pure, StateT.run_bind,
              StateT.run_pure, monad_bind_eq_bind, monad_pure_eq_pure, PMF.map_bind, PMF.pure_map]
          rw [hrhs_step]
          exact step_internal_unobserved_transcript iv k suf (baseIdx + idx) st vals realCache
            hinv.closed hinv.dirBounded hpred_lt hmatch hgood
            (fun extVals ↦
              if HasRawCollision iv k st.directs
                  (st.rawCalls ++ chainTranscriptSpecs (baseIdx + idx) st.rawCalls.length suf)
                  (vals ++ extVals) then
                PMF.pure none
              else
                PMF.pure (some (forgePred getNonce getSteps getTag isFresh a log st
                  (vals ++ extVals))))
            (fun sFin _ ↦ PMF.pure (decide (tagFromRate (outputTransform sFin) = getTag a))) Q
            (fun extVals _ hc ↦ by simp [hc])
            (fun extVals _ _ _ hgood_fin ↦ by
              have hne_b : suf.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne_suf
              have hne_ext :
                  (chainTranscriptSpecs (baseIdx + idx) st.rawCalls.length suf).isEmpty =
                    false := by
                rw [List.isEmpty_eq_false_iff]
                intro h
                have := congrArg List.length h
                rw [length_chainTranscriptSpecs] at this
                exact hne_suf (List.eq_nil_of_length_eq_zero this)
              have hpred_eq :
                  forgePred getNonce getSteps getTag isFresh a log st (vals ++ extVals) =
                    decide (tagFromRate (outputTransform
                      ((vals ++ extVals).getD
                        (if suf.isEmpty then baseIdx + idx
                          else st.rawCalls.length + suf.length - 1)
                        (zeroBytes 64, zeroBytes 64))) = getTag a) := by
                rw [forgePred_of_not_isEmpty _ _ _ _ _ (by rw [hext_eq]; exact hne_ext)]
                simp only [hext_eq, hne_b, Bool.false_eq_true, ↓reduceIte,
                  length_chainTranscriptSpecs]
              rw [hpred_eq]
              simp only [hgood_fin, ↓reduceIte]
              exact toOuterMeasure_pure_some_le _ Q)
    · have hfr' : isFresh a log = false := Bool.eq_false_iff.mpr hfr
      rw [verifySmart_of_not_fresh _ _ _ _ _ _ vals hfr']
      have hext_eq : extSpecs getNonce getSteps isFresh a log st = [] :=
        extSpecs_of_not_fresh getNonce getSteps isFresh st hfr'
      rw [hext_eq]
      simp only [sampleVals_nil, List.append_nil, hgood, ↓reduceIte, OracleComp.interpret_pure,
        StateT.run_pure, monad_pure_eq_pure, PMF.pure_bind, PMF.pure_map]
      have hfp : forgePred getNonce getSteps getTag isFresh a log st vals = false :=
        forgePred_of_isEmpty _ _ _ _ _ (by rw [hext_eq]; rfl)
      rw [hfp]
      exact toOuterMeasure_pure_some_le false Q
  · simp only [hsum, ↓reduceIte]
    have h0 : (PMF.pure (none : Option Bool)).toOuterMeasure {x | ∃ b, x = some b ∧ Q b} = 0 := by
      simp
    rw [h0]
    exact zero_le

private theorem shadowForgeRun_comm {α : Type}
    (getNonce : α → Nonce) (getSteps : α → List TranscriptStep)
    (isFresh : α → List EncLogEntry → Bool)
    (D : OracleComp IdealAEADSpec α) :
    shadowForgeRun getNonce getSteps isFresh D =
      (idealTranscriptRun D).bind fun ((a, log), st) ↦
        let allRaw := st.rawCalls ++ extSpecs getNonce getSteps isFresh a log st
        (PMF.uniformOfFintype (Key × (Fin allRaw.length → State))).map fun ω ↦
          (ω.1, (a, log), st, List.ofFn fun i : Fin allRaw.length ↦
            evalOutputRaw (allRaw[i.val]'i.isLt) (ω.2 i)) := by
  rw [shadowForgeRun_eq, PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun (⟨a, log⟩, st) ↦ ?_)
  simp_rw [sampleVals_eq_map_uniform, PMF.map_comp]
  simp only [Function.comp_def]
  exact uniformOfFintype_bind_map (fun (k : Key)
      (U : Fin (st.rawCalls ++ extSpecs getNonce getSteps isFresh a log st).length → State) ↦
    (k, (a, log), st, List.ofFn fun i :
        Fin (st.rawCalls ++ extSpecs getNonce getSteps isFresh a log st).length ↦
      evalOutputRaw
        ((st.rawCalls ++ extSpecs getNonce getSteps isFresh a log st)[i.val]'i.isLt) (U i)))

private theorem shadowForgeRun_good_le_tag {α : Type} (iv : IV)
    (getNonce : α → Nonce) (getSteps : α → List TranscriptStep) (getTag : α → Tag)
    (isFresh : α → List EncLogEntry → Bool)
    {D : OracleComp IdealAEADSpec α} {q : ℕ}
    (hcost : IsTotalCostBounded aeadPermCost (fun a ↦ 1 + (getSteps a).length) D q) :
    (shadowForgeRun getNonce getSteps isFresh D).toOuterMeasure
      {r | forgePred getNonce getSteps getTag isFresh r.2.1.1 r.2.1.2 r.2.2.1 r.2.2.2 = true ∧
        ¬ HasRawCollision iv r.1 r.2.2.1.directs
          (r.2.2.1.rawCalls ++ extSpecs getNonce getSteps isFresh r.2.1.1 r.2.1.2 r.2.2.1)
          r.2.2.2} ≤ (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  rw [shadowForgeRun_comm, PMF.toOuterMeasure_bind_apply]
  calc
    ∑' x : (α × List EncLogEntry) × TranscriptState,
        (idealTranscriptRun D x) * _
      ≤ ∑' x : (α × List EncLogEntry) × TranscriptState,
          (idealTranscriptRun D x) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
        refine tsum_le_tsum fun (⟨a, log⟩, st) ↦ ?_
        by_cases hmem : ((a, log), st) ∈ (idealTranscriptRun D).support
        · gcongr
          obtain ⟨hinv, hsum, _⟩ := mem_support_idealTranscriptRun_total hcost hmem
          obtain ⟨_, _, _, hobs, _⟩ :=
            validCallSchedule_extSpecs getNonce getSteps isFresh hinv hsum
          let ext := extSpecs getNonce getSteps isFresh a log st
          let allRaw := st.rawCalls ++ ext
          rw [PMF.toOuterMeasure_map_apply]
          by_cases hemp : ext.isEmpty = true
          · have hsub :
                (fun ω : Key × (Fin allRaw.length → State) ↦
                  (ω.1, (a, log), st, List.ofFn fun i : Fin allRaw.length ↦
                    evalOutputRaw (allRaw[i.val]'i.isLt) (ω.2 i))) ⁻¹'
                  {r | forgePred getNonce getSteps getTag isFresh r.2.1.1 r.2.1.2 r.2.2.1 r.2.2.2 =
                      true ∧
                    ¬ HasRawCollision iv r.1 r.2.2.1.directs
                      (r.2.2.1.rawCalls ++
                        extSpecs getNonce getSteps isFresh r.2.1.1 r.2.1.2 r.2.2.1) r.2.2.2} =
                ∅ := by
              ext ω
              simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
              rintro ⟨hfp, _⟩
              rw [forgePred_of_isEmpty _ _ _ _ _ hemp] at hfp
              cases hfp
            rw [hsub, MeasureTheory.measure_empty]
            exact zero_le
          · have hpos_ext : 0 < ext.length := by
              cases h : ext with
              | nil => simp [h] at hemp
              | cons _ _ => simp
            let lastIdx := st.rawCalls.length + ext.length - 1
            have hlast_lt : lastIdx < allRaw.length := by
              simp only [allRaw, List.length_append, lastIdx]
              omega
            have hobs_last : (allRaw[lastIdx]'hlast_lt).observedOut = none := by
              simp only [allRaw]
              rw [List.getElem_append_right (by dsimp only [lastIdx]; omega)]
              have hlt : lastIdx - st.rawCalls.length < ext.length := by
                dsimp only [lastIdx]
                omega
              exact hobs (lastIdx - st.rawCalls.length) hlt
            have hsub :
                (fun ω : Key × (Fin allRaw.length → State) ↦
                  (ω.1, (a, log), st, List.ofFn fun i : Fin allRaw.length ↦
                    evalOutputRaw (allRaw[i.val]'i.isLt) (ω.2 i))) ⁻¹'
                  {r | forgePred getNonce getSteps getTag isFresh r.2.1.1 r.2.1.2 r.2.2.1 r.2.2.2 =
                      true ∧
                    ¬ HasRawCollision iv r.1 r.2.2.1.directs
                      (r.2.2.1.rawCalls ++
                        extSpecs getNonce getSteps isFresh r.2.1.1 r.2.1.2 r.2.2.1) r.2.2.2} ⊆
                {ω : Key × (Fin allRaw.length → State) |
                  tagFromRate (outputTransform (ω.2 ⟨lastIdx, hlast_lt⟩)) = getTag a} := by
              intro ω hω
              simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hω ⊢
              have hfp := hω.1
              have hemp_f : ext.isEmpty = false := Bool.eq_false_iff.mpr hemp
              rw [forgePred_of_not_isEmpty _ _ _ _ _ hemp_f, decide_eq_true_eq] at hfp
              have hget : (List.ofFn fun i : Fin allRaw.length ↦
                  evalOutputRaw (allRaw[i.val]'i.isLt) (ω.2 i)).getD lastIdx
                    (zeroBytes 64, zeroBytes 64) = ω.2 ⟨lastIdx, hlast_lt⟩ := by
                rw [list_getD_eq_getElem _ _ _ (by simp [hlast_lt]), List.getElem_ofFn,
                  evalOutputRaw_of_none hobs_last]
              rw [hget] at hfp
              exact hfp
            exact (MeasureTheory.measure_mono hsub).trans
              (le_of_eq (prob_coord_tag_eq ⟨lastIdx, hlast_lt⟩ (getTag a)))
        · rw [(PMF.apply_eq_zero_iff _ _).mpr hmem, zero_mul, zero_mul]
    _ = (∑' x, idealTranscriptRun D x) * (2 ^ 256 : ℝ≥0∞)⁻¹ := ENNReal.tsum_mul_right
    _ = (2 ^ 256 : ℝ≥0∞)⁻¹ := by rw [PMF.tsum_coe, one_mul]

private theorem shadowForgeRun_bad_le_budget {α : Type} (iv : IV)
    (getNonce : α → Nonce) (getSteps : α → List TranscriptStep)
    (isFresh : α → List EncLogEntry → Bool)
    {D : OracleComp IdealAEADSpec α} {q : ℕ}
    (hcost : IsTotalCostBounded aeadPermCost (fun a ↦ 1 + (getSteps a).length) D q) :
    (shadowForgeRun getNonce getSteps isFresh D).toOuterMeasure
      {r | HasRawCollision iv r.1 r.2.2.1.directs
        (r.2.2.1.rawCalls ++ extSpecs getNonce getSteps isFresh r.2.1.1 r.2.1.2 r.2.2.1)
        r.2.2.2} ≤
    ((q - 1).choose 2 : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹ +
      (q.choose 2 : ℝ≥0∞) * (2 ^ 1024 : ℝ≥0∞)⁻¹ := by
  rw [shadowForgeRun_comm, PMF.toOuterMeasure_bind_apply]
  let B : ℝ≥0∞ :=
    ((q - 1).choose 2 : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹ +
      (q.choose 2 : ℝ≥0∞) * (2 ^ 1024 : ℝ≥0∞)⁻¹
  calc
    ∑' x : (α × List EncLogEntry) × TranscriptState,
        (idealTranscriptRun D x) * _
      ≤ ∑' x : (α × List EncLogEntry) × TranscriptState, (idealTranscriptRun D x) * B := by
        refine tsum_le_tsum fun (⟨a, log⟩, st) ↦ ?_
        by_cases hmem : ((a, log), st) ∈ (idealTranscriptRun D).support
        · gcongr
          obtain ⟨hinv, hsum, hbud⟩ := mem_support_idealTranscriptRun_total hcost hmem
          obtain ⟨hclosed, hvalid, hlen_ext, _, hinit⟩ :=
            validCallSchedule_extSpecs getNonce getSteps isFresh hinv hsum
          let allRaw := st.rawCalls ++ extSpecs getNonce getSteps isFresh a log st
          rw [PMF.toOuterMeasure_map_apply]
          have hset :
              (fun ω : Key × (Fin allRaw.length → State) ↦
                (ω.1, (a, log), st, List.ofFn fun i : Fin allRaw.length ↦
                  evalOutputRaw (allRaw[i.val]'i.isLt) (ω.2 i))) ⁻¹'
                {r | HasRawCollision iv r.1 r.2.2.1.directs
                  (r.2.2.1.rawCalls ++
                    extSpecs getNonce getSteps isFresh r.2.1.1 r.2.1.2 r.2.2.1) r.2.2.2} =
              {ω : Key × (Fin allRaw.length → State) |
                HasScheduleCollision iv (toCallSchedule allRaw hclosed) st.directs ω.1 ω.2} := by
            ext ω
            exact hasRawCollision_iff_hasScheduleCollision iv allRaw hclosed st.directs ω.1 ω.2
          rw [hset]
          have htot : st.directs.length + allRaw.length ≤ q := by
            simp only [allRaw, List.length_append]
            omega
          exact prob_scheduleCollision_le_budget iv hvalid st.directs htot hinit
        · rw [(PMF.apply_eq_zero_iff _ _).mpr hmem, zero_mul, zero_mul]
    _ = (∑' x, idealTranscriptRun D x) * B := ENNReal.tsum_mul_right
    _ = B := by rw [PMF.tsum_coe, one_mul]

private theorem birthday_margin_any_small {q : ℕ} (hq : q < 2 ^ 257) :
    ((q - 1).choose 2 : ℝ) / (2 : ℝ) ^ 512 + 2 * (q.choose 2 : ℝ) / (2 : ℝ) ^ 1024 ≤
      (q : ℝ) * ((q : ℝ) - 1) / (2 : ℝ) ^ 513 := by
  by_cases h4 : 4 ≤ q
  · have h3 := birthday_margin_small h4 hq
    have hnonneg : (0 : ℝ) ≤ (q.choose 2 : ℝ) / (2 : ℝ) ^ 1024 := by positivity
    have hsplit :
        3 * (q.choose 2 : ℝ) / (2 : ℝ) ^ 1024 =
          2 * (q.choose 2 : ℝ) / (2 : ℝ) ^ 1024 + (q.choose 2 : ℝ) / (2 : ℝ) ^ 1024 := by
      have : ∀ x D : ℝ, 3 * x / D = 2 * x / D + x / D := fun _ _ ↦ by ring
      exact this _ _
    rw [hsplit] at h3
    revert h3 hnonneg
    generalize (2 : ℝ) ^ 512 = A
    generalize (2 : ℝ) ^ 513 = B
    generalize (2 : ℝ) ^ 1024 = C
    intro h3 hnonneg
    linarith
  · have hcases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · simp
    · simp
    · have hpow : (2 : ℝ) ^ 1024 = (2 : ℝ) ^ 512 * (2 : ℝ) ^ 512 := by rw [← pow_add]
      have hpow513 : (2 : ℝ) ^ 513 = 2 * (2 : ℝ) ^ 512 := by rw [← pow_succ']
      have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ 512 :=
        le_trans (by norm_num : (2 : ℝ) ≤ (2 : ℝ) ^ 1)
          (pow_le_pow_right₀ (by norm_num) (by decide))
      have hA_pos : (0 : ℝ) < (2 : ℝ) ^ 512 := by positivity
      have hc1 : (1 : ℕ).choose 2 = 0 := by decide
      simp only [Nat.reduceSub, hc1, Nat.cast_zero, zero_div, zero_add,
        Nat.choose_self, Nat.cast_one, mul_one, Nat.cast_ofNat]
      rw [hpow, hpow513]
      revert h2le hA_pos
      generalize (2 : ℝ) ^ 512 = A
      intro h2le hA_pos
      have hdiff :
          2 * ((2 : ℝ) - 1) / (2 * A) - 2 / (A * A) = (A - 2) / (A * A) := by
        field_simp
        ring
      have hnonneg : (0 : ℝ) ≤ (A - 2) / (A * A) :=
        div_nonneg (sub_nonneg.mpr h2le) (by positivity)
      linarith
    · have hpow : (2 : ℝ) ^ 1024 = (2 : ℝ) ^ 512 * (2 : ℝ) ^ 512 := by rw [← pow_add]
      have hpow513 : (2 : ℝ) ^ 513 = 2 * (2 : ℝ) ^ 512 := by rw [← pow_succ']
      have h3le : (3 : ℝ) ≤ (2 : ℝ) ^ 512 :=
        le_trans (by norm_num : (3 : ℝ) ≤ (2 : ℝ) ^ 2)
          (pow_le_pow_right₀ (by norm_num) (by decide))
      have hA_pos : (0 : ℝ) < (2 : ℝ) ^ 512 := by positivity
      have hc3 : (3 : ℕ).choose 2 = 3 := by decide
      simp only [Nat.reduceSub, Nat.choose_self, Nat.cast_one, hc3, Nat.cast_ofNat]
      rw [hpow, hpow513]
      revert h3le hA_pos
      generalize (2 : ℝ) ^ 512 = A
      intro h3le hA_pos
      have hdiff :
          3 * ((3 : ℝ) - 1) / (2 * A) - (1 / A + 2 * 3 / (A * A)) =
            (2 * A - 6) / (A * A) := by
        field_simp
        ring
      have hnonneg : (0 : ℝ) ≤ (2 * A - 6) / (A * A) :=
        div_nonneg (by linarith) (by positivity)
      linarith

/-- Unified deterministic forgery probability bound: for any transcript-based forgery game
(AEAD INT-CTXT or Section 8.4 header-tag forgery) with total budget `q` including verification,
the adversary succeeds with probability at most `q(q - 1) / 2^(c + 1) + 2^(-t)`. -/
theorem forge_transcript_det_bound {α : Type} (iv : IV)
    (getNonce : α → Nonce) (getSteps : α → List TranscriptStep) (getTag : α → Tag)
    (isFresh : α → List EncLogEntry → Bool)
    (hne : ∀ a, getSteps a ≠ [])
    (hnone_false : ∀ (π : Equiv.Perm State) (k : Key) a log e baseIdx,
      isFresh a log = true →
      logStartIdx log (getNonce a) = some (e, baseIdx) →
      firstDiffIdx (getSteps a) (aeadTranscript e.2.1 e.2.2.1) = none →
      e.2.2.2 = symfrogTag π iv k e.1 e.2.1 e.2.2.1 →
      tagFromRate
        (outputTransform (runTranscript π (initState π iv k (getNonce a)) (getSteps a))) ≠
        getTag a)
    {D : OracleComp IdealAEADSpec α} {q : ℕ}
    (hcost : IsTotalCostBounded aeadPermCost (fun a ↦ 1 + (getSteps a).length) D q) :
    (Game.succProbability
      ((PMF.uniformOfFintype Key).bind fun k ↦
        (PMF.uniformOfFintype (Equiv.Perm State)).bind fun π ↦
          (OracleComp.runWith (realAEADOracle iv k π) D []).map fun (a, log) ↦
            isFresh a log &&
              decide (tagFromRate
                (outputTransform
                  (runTranscript π (initState π iv k (getNonce a)) (getSteps a))) =
                getTag a)) : ℝ) ≤
    (q : ℝ) * ((q : ℝ) - 1) / (2 : ℝ) ^ (capacityBits + 1) + (2 : ℝ) ^ (-(tagBits : ℤ)) := by
  let realForge : Game :=
    (PMF.uniformOfFintype Key).bind fun k ↦
      (PMF.uniformOfFintype (Equiv.Perm State)).bind fun π ↦
        (OracleComp.runWith (realAEADOracle iv k π) D []).map fun (a, log) ↦
          isFresh a log &&
            decide (tagFromRate
              (outputTransform
                (runTranscript π (initState π iv k (getNonce a)) (getSteps a))) =
              getTag a)
  change (Game.succProbability realForge : ℝ) ≤ _
  by_cases hge : 2 ^ 257 ≤ q
  · have hle1 : (Game.succProbability realForge : ℝ) ≤ 1 := by
      exact_mod_cast Game.succProbability_le_one _
    have hbd : (1 : ℝ) ≤ (q : ℝ) * ((q : ℝ) - 1) / (2 : ℝ) ^ (capacityBits + 1) := by
      simpa [capacityBits_eq] using one_le_birthday_bound_of_ge hge
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-(tagBits : ℤ)) := by positivity
    linarith
  · have hqlt : q < 2 ^ 257 := by omega
    let forgetfulForge : Game :=
      (PMF.uniformOfFintype Key).bind fun k ↦
        ((OracleComp.interpret forgetfulAnswer
          (compileForgeSmart iv k getNonce getSteps getTag isFresh D)).run []).map Prod.fst
    have hsw :
        (Game.advantage realForge forgetfulForge : ℝ) ≤ (q.choose 2 : ℝ) / (2 : ℝ) ^ 1024 := by
      have hreal_eq :
          realForge =
            (PMF.uniformOfFintype Key).bind fun k ↦
              ((PMF.uniformOfFintype (Equiv.Perm State)).bind fun π ↦
                OracleComp.interpret (fun pq ↦ PMF.pure (evalPerm π pq))
                  (compileForgeSmart iv k getNonce getSteps getTag isFresh D)).bind PMF.pure := by
        refine congrArg (PMF.bind _) (funext fun k ↦ ?_)
        rw [PMF.bind_pure]
        refine congrArg (PMF.bind _) (funext fun π ↦ ?_)
        exact (interpret_evalPerm_compileForgeSmart π iv k getNonce getSteps getTag isFresh
          (hnone_false π k) D).symm
      have hfg_eq :
          forgetfulForge =
            (PMF.uniformOfFintype Key).bind fun k ↦
              (((OracleComp.interpret forgetfulAnswer
                (compileForgeSmart iv k getNonce getSteps getTag isFresh D)).run []).map
                  Prod.fst).bind PMF.pure := by
        refine congrArg (PMF.bind _) (funext fun k ↦ ?_)
        exact (PMF.bind_pure _).symm
      rw [hreal_eq, hfg_eq]
      refine Game.advantage_bind_le _ _ _ fun k ↦ ?_
      rw [Game.coe_advantage, div_eq_mul_inv]
      have h := abs_sub_uniformPerm_forgetful_le
        (isQueryBounded_compileForgeSmart iv k getNonce getSteps getTag isFresh hcost)
        PMF.pure true
      rw [card_state, Nat.cast_pow, Nat.cast_ofNat] at h
      simpa only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal, monad_bind_eq_bind] using h
    have hfg_enn :
        forgetfulForge.toOuterMeasure {b | b = true} ≤
          (2 ^ 256 : ℝ≥0∞)⁻¹ +
            (((q - 1).choose 2 : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹ +
              (q.choose 2 : ℝ≥0∞) * (2 ^ 1024 : ℝ≥0∞)⁻¹) := by
      have hc := toOuterMeasure_le_good_add_bad forgetfulForge
        (shadowForgeRun getNonce getSteps isFresh D)
        (fun r ↦ forgePred getNonce getSteps getTag isFresh r.2.1.1 r.2.1.2 r.2.2.1 r.2.2.2)
        (fun r ↦ HasRawCollision iv r.1 r.2.2.1.directs
          (r.2.2.1.rawCalls ++ extSpecs getNonce getSteps isFresh r.2.1.1 r.2.1.2 r.2.2.1)
          r.2.2.2)
        (shadowForgeRun_good_le_forgetful iv getNonce getSteps getTag isFresh hne hcost)
        (fun b ↦ b = true)
      exact hc.trans (add_le_add
        (shadowForgeRun_good_le_tag iv getNonce getSteps getTag isFresh hcost)
        (shadowForgeRun_bad_le_budget iv getNonce getSteps isFresh hcost))
    have hfin0 : (2 ^ 256 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by positivity)
    have hfin1 : ((q - 1).choose 2 : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹ ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.inv_ne_top.mpr (by positivity))
    have hfin2 : (q.choose 2 : ℝ≥0∞) * (2 ^ 1024 : ℝ≥0∞)⁻¹ ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.inv_ne_top.mpr (by positivity))
    have hfg_real :
        (Game.succProbability forgetfulForge : ℝ) ≤
          (2 : ℝ) ^ (-(tagBits : ℤ)) +
            ((q - 1).choose 2 : ℝ) / (2 : ℝ) ^ 512 + (q.choose 2 : ℝ) / (2 : ℝ) ^ 1024 := by
      have hmono := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨hfin0, ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩⟩) hfg_enn
      rw [show {b : Bool | b = true} = ({true} : Set Bool) from rfl,
        PMF.toOuterMeasure_apply_singleton, ← Game.coe_succProbability] at hmono
      rw [ENNReal.toReal_add hfin0 (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩),
        ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_inv,
        ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_pow,
        ENNReal.toReal_ofNat] at hmono
      have htag : ((2 : ℝ) ^ 256)⁻¹ = (2 : ℝ) ^ (-(tagBits : ℤ)) := by
        simp only [tagBits, zpow_neg, zpow_natCast]
      rw [htag, ← div_eq_mul_inv, ← div_eq_mul_inv, ← add_assoc] at hmono
      exact hmono
    rw [Game.coe_advantage] at hsw
    have hle_sum :
        (Game.succProbability realForge : ℝ) ≤
          (Game.succProbability forgetfulForge : ℝ) + (q.choose 2 : ℝ) / (2 : ℝ) ^ 1024 := by
      have h := (abs_le.mp hsw).2
      revert h
      generalize (2 : ℝ) ^ 1024 = C
      intro h
      linarith
    have hmarg := birthday_margin_any_small hqlt
    have h2 : ∀ x D : ℝ, x / D + x / D = 2 * x / D := fun _ _ ↦ by ring
    have htot :
        (Game.succProbability realForge : ℝ) ≤
          ((q - 1).choose 2 : ℝ) / (2 : ℝ) ^ 512 + 2 * (q.choose 2 : ℝ) / (2 : ℝ) ^ 1024 +
            (2 : ℝ) ^ (-(tagBits : ℤ)) := by
      have h := hle_sum.trans (add_le_add hfg_real le_rfl)
      rw [← h2 (q.choose 2 : ℝ) ((2 : ℝ) ^ 1024)]
      revert h
      generalize (2 : ℝ) ^ 512 = A
      generalize (2 : ℝ) ^ 1024 = B
      generalize (2 : ℝ) ^ (-(tagBits : ℤ)) = T
      intro h
      linarith
    have hfin := htot.trans (add_le_add hmarg le_rfl)
    simpa only [capacityBits_eq] using hfin

end Papers.arxiv_2602_17900
