module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liyan Xie, Martina Cardone, "Quickest
   Change Detection in Parametric Models With 1-Bit Measurements", arXiv:2608.18391 (v1),
   https://arxiv.org/abs/2608.18391. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18391.WorstCaseBridge

import Papers.arxiv_2608_18391.AQuTeBounds
import all Papers.arxiv_2608_18391.WorstCaseBridge
import all Papers.arxiv_2608_18391.WorstCaseCounterexample
import all Papers.arxiv_2608_18391.Method
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Process.Stopping
import TauCeti.Probability.Independence.InfinitePi

/-!
# Markov-Chain Automaton Recursion and Tail Integrals for `lem:worst-case`

This module establishes the step-conditional bit transition identity, stopping-time criteria for
`w = 2`, the 20-state Markov-chain invariant `inState` and Bellman recursion `valN`/`vInf`, and
the exact truncated remainder integral `remTail` used to bound deterministic `w = 2` prefixes
and the `init1` conditional delay at `κ = 1`.

## Main declarations

- `Papers.arxiv_2608_18391.aquteStop_lt_iff_of_w2`,
  `Papers.arxiv_2608_18391.aquteStop_gt_two`,
  `Papers.arxiv_2608_18391.aquteStop_step_lt`,
  `Papers.arxiv_2608_18391.aquteStop_step_not_lt`: stopping-time characterization and step
  induction lemmas for `cexFamily` with `w = 2`.

## Source correspondence

From `ITW_Final_Final.tex` (`arXiv:2608.18391v1`):

- Section `sec:MainResult`, Lemma `lem:worst-case` (`ITW_Final_Final.tex:514-522`): internal
  Markov-chain stopping-time recursion for `WorstCasePrefixBound.lean` and
  `WorstCaseCounterexampleProof.lean`.
-/

namespace Papers.arxiv_2608_18391

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

private lemma aquteEst_eq (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max)
    (n : ℕ) (ω : ℕ → ℝ) :
    aquteEst P_X Θ₁ θ₀ w hle init n ω =
      aquteMLE P_X Θ₁ w
        (fun i ↦ threshSeq (aqutePolicy P_X Θ₁ θ₀ w hle init) (n - w + i.1) ω)
        (fun i ↦ bitSeq (aqutePolicy P_X Θ₁ θ₀ w hle init) (n - w + i.1) ω) :=
  rfl

private lemma aquteLLR_eq (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max)
    (n : ℕ) (ω : ℕ → ℝ) :
    aquteLLR P_X Θ₁ θ₀ w hle init n ω =
      Real.log (bitProb P_X (bitSeq (aqutePolicy P_X Θ₁ θ₀ w hle init) n ω)
          (aquteEst P_X Θ₁ θ₀ w hle init n ω)
          (threshSeq (aqutePolicy P_X Θ₁ θ₀ w hle init) n ω) /
        bitProb P_X (bitSeq (aqutePolicy P_X Θ₁ θ₀ w hle init) n ω) θ₀
          (threshSeq (aqutePolicy P_X Θ₁ θ₀ w hle init) n ω)) :=
  rfl

private lemma aquteStop_eq (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max)
    (ν : ℝ) (ω : ℕ → ℝ) :
    aquteStop P_X Θ₁ θ₀ w hle init ν ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) ''
        {t : ℕ | w < t ∧ ν ≤ aquteStat P_X Θ₁ θ₀ w hle init t ω}) :=
  rfl

/-! ### 2. Conditional Step Probability, Stopping-Time Helpers, and State Automaton -/

lemma measureReal_inter_bitSeq_eq (P_X : ℝ → Measure ℝ)
    [∀ θ, IsProbabilityMeasure (P_X θ)] {τ_min τ_max : ℝ} (π : QuantizationPolicy τ_min τ_max)
    {θ₀ θ₁ : ℝ} {κ m : ℕ} (hκm : κ ≤ m)
    {A : Set (ℕ → ℝ)} (hA : MeasurableSet[bitFiltration π m] A)
    {c : ℝ} (hc : ∀ ω ∈ A, threshSeq π m ω = c) (b : Bool) :
    let P := changeMeasure P_X θ₀ θ₁ κ
    P.real (A ∩ {ω | bitSeq π m ω = boolToBit b}) =
      bitProb P_X (boolToBit b) θ₁ c * P.real A := by
  intro P
  let μs : ℕ → Measure ℝ := fun n ↦ if n < κ then P_X θ₀ else P_X θ₁
  let _ : ∀ n, IsProbabilityMeasure (μs n) := fun n ↦ by dsimp [μs]; split_ifs <;> infer_instance
  have hP_eq : P = Measure.infinitePi μs := changeMeasure_def P_X θ₀ θ₁ κ
  let φ : ℝ → ℤ → ℝ := fun _ z ↦ if z = boolToBit b then 1 else 0
  have hint_φ : Integrable (fun ω ↦ φ (threshSeq π m ω) (bitSeq π m ω)) P := by
    refine Integrable.of_bound (Measurable.ite
      ((measurable_bitSeq π m) (measurableSet_singleton _))
      measurable_const measurable_const).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by dsimp [φ]; split_ifs <;> norm_num)
  have hmcdf : Measurable (fun τ ↦ cdf (μs m) τ) := (monotone_cdf (μs m)).measurable
  have hint_g : Integrable (fun ω ↦
      cdf (μs m) (threshSeq π m ω) * φ (threshSeq π m ω) 1 +
        (1 - cdf (μs m) (threshSeq π m ω)) * φ (threshSeq π m ω) (-1)) P := by
    refine Integrable.of_bound (((hmcdf.comp (measurable_threshSeq π m)).mul measurable_const).add
      ((measurable_const.sub (hmcdf.comp (measurable_threshSeq π m))).mul
        measurable_const)).aestronglyMeasurable 2
      (Eventually.of_forall fun ω ↦ by
        have hc0 := cdf_nonneg (μs m) (threshSeq π m ω)
        have hc1 := cdf_le_one (μs m) (threshSeq π m ω)
        rw [Real.norm_eq_abs, abs_le]
        cases b <;> simp [φ, boolToBit_def] <;> constructor <;> linarith)
  have hce := condExp_bitSeq_fn_infinitePi μs π m φ measurable_const measurable_const
    (hP_eq ▸ hint_φ) (hP_eq ▸ hint_g)
  rw [← hP_eq] at hce
  let B : Set (ℕ → ℝ) := {ω | bitSeq π m ω = boolToBit b}
  have hB_meas : MeasurableSet B := (measurable_bitSeq π m) (measurableSet_singleton _)
  have hA_amb : MeasurableSet A := (bitFiltration π).le m A hA
  have hL : ∫ ω in A, φ (threshSeq π m ω) (bitSeq π m ω) ∂P = P.real (A ∩ B) := by
    have hind :
        (fun ω ↦ φ (threshSeq π m ω) (bitSeq π m ω)) = B.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; simp [φ, B, Set.indicator_apply]
    rw [hind, setIntegral_indicator hB_meas, setIntegral_const, smul_eq_mul, mul_one]
  have hR : ∫ ω in A, φ (threshSeq π m ω) (bitSeq π m ω) ∂P =
      bitProb P_X (boolToBit b) θ₁ c * P.real A := by
    rw [← setIntegral_condExp ((bitFiltration π).le m) hint_φ hA,
      setIntegral_congr_ae hA_amb (hce.mono fun ω hω _ ↦ hω)]
    have hconst : ∀ ω ∈ A,
        cdf (μs m) (threshSeq π m ω) * φ (threshSeq π m ω) 1 +
          (1 - cdf (μs m) (threshSeq π m ω)) * φ (threshSeq π m ω) (-1) =
          bitProb P_X (boolToBit b) θ₁ c := fun ω hω ↦ by
      have hμm : μs m = P_X θ₁ := ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hκm)
      rw [hμm, hc ω hω]
      cases b <;> simp [φ, boolToBit_def, bitProb_one, bitProb_neg_one]
    rw [setIntegral_congr_fun hA_amb hconst, setIntegral_const, smul_eq_mul, mul_comm]
  exact hL.symm.trans hR

/-- Characterization of `t < aquteStop ... ω` for `cexFamily` with `w = 2`. -/
public theorem aquteStop_lt_iff_of_w2 (init : QuantizationPolicy 0 1) (ν : ℝ)
    {t : ℕ} (ω : ℕ → ℝ) :
    ((t : ℕ) : WithTop ℕ) <
        aquteStop cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init ν ω ↔
      ∀ s : ℕ, 2 < s → s ≤ t →
        aquteStat cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init s ω < ν := by
  let S : Set ℕ := {s : ℕ | 2 < s ∧
    ν ≤ aquteStat cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init s ω}
  rw [aquteStop_eq]
  change (t : WithTop ℕ) < sInf ((Nat.cast : ℕ → WithTop ℕ) '' S) ↔ _
  constructor
  · intro hlt s hs2 hst
    by_contra hge; push Not at hge
    have hle : sInf ((Nat.cast : ℕ → WithTop ℕ) '' S) ≤ (s : WithTop ℕ) :=
      sInf_le (Set.mem_image_of_mem Nat.cast ⟨hs2, hge⟩)
    have : (t : WithTop ℕ) < (s : WithTop ℕ) := hlt.trans_le hle
    exact absurd (Nat.cast_lt.mp this) (not_lt.mpr hst)
  · intro hlt
    have hle : ((t + 1 : ℕ) : WithTop ℕ) ≤ sInf ((Nat.cast : ℕ → WithTop ℕ) '' S) := by
      refine le_sInf ?_
      rintro _ ⟨s, ⟨hs2, hs_ge⟩, rfl⟩
      exact Nat.cast_le.mpr (by
        by_contra hnot
        have hst : s ≤ t := by omega
        exact (hlt s hs2 hst).not_ge hs_ge)
    exact lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self t)) hle

/-- Every path satisfies `2 < aquteStop ... ω` for `cexFamily` with `w = 2`. -/
public theorem aquteStop_gt_two (init : QuantizationPolicy 0 1) (ν : ℝ) (ω : ℕ → ℝ) :
    ((2 : ℕ) : WithTop ℕ) <
      aquteStop cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init ν ω :=
  (aquteStop_lt_iff_of_w2 init ν ω).mpr fun s hs2 hsle ↦ by omega

/-- Step persistence for `aquteStop` when the `(m + 1)`-st statistic stays below `ν`. -/
public theorem aquteStop_step_lt (init : QuantizationPolicy 0 1) (ν : ℝ) {m : ℕ}
    (_hm : 2 ≤ m) {ω : ℕ → ℝ}
    (hTm : ((m : ℕ) : WithTop ℕ) <
      aquteStop cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init ν ω)
    (hstat : aquteStat cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init (m + 1) ω < ν) :
    ((m + 1 : ℕ) : WithTop ℕ) <
      aquteStop cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init ν ω := by
  rw [aquteStop_lt_iff_of_w2] at hTm ⊢
  intro s hs2 hsle
  rcases eq_or_lt_of_le hsle with rfl | hlt
  · exact hstat
  · exact hTm s hs2 (Nat.lt_succ_iff.mp hlt)

/-- Step termination for `aquteStop` once the `(m + 1)`-st statistic reaches `ν`. -/
public theorem aquteStop_step_not_lt (init : QuantizationPolicy 0 1) (ν : ℝ) {m : ℕ}
    (hm : 2 ≤ m) {ω : ℕ → ℝ}
    (hstat : ν ≤ aquteStat cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init (m + 1) ω) :
    ¬ (((m + 1 : ℕ) : WithTop ℕ) <
      aquteStop cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init ν ω) := by
  intro hlt
  exact absurd ((aquteStop_lt_iff_of_w2 init ν ω).mp hlt (m + 1) (by omega) le_rfl)
    (not_lt_of_ge hstat)

lemma stateSpec_es_pos (s : Fin 20) :
    0 < (stateSpec s).2.2.2.2 ∧ 1 ≤ qReal (stateSpec s).2.2.2.2 := by
  fin_cases s <;> norm_num [stateSpec_def, qReal_def]

lemma rUb_den_pos (s : Fin 20) : 0 < (rUb s).2 := by
  fin_cases s <;> decide

lemma rLb_den_pos (s : Fin 20) : 0 < (rLb s).2 := by
  fin_cases s <;> decide

def inState (init : QuantizationPolicy 0 1) (m : ℕ) (s : Fin 20) (ω : ℕ → ℝ) : Prop :=
  let π := aqutePolicy cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init
  let T := aquteStop cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init (Real.log (5 / 2))
  3 ≤ m ∧ ((m : ℕ) : WithTop ℕ) < T ω ∧
    threshSeq π (m - 1) ω = ((stateSpec s).1.1 : ℝ) ∧
    bitSeq π (m - 1) ω = boolToBit (stateSpec s).2.1 ∧
    aquteEst cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init m ω =
      fin3Theta (stateSpec s).2.2.1 ∧
    Real.exp (max (aquteStat cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init m ω) 0) =
      qReal (stateSpec s).2.2.2

lemma inState_def (init : QuantizationPolicy 0 1) (m : ℕ) (s : Fin 20) (ω : ℕ → ℝ) :
    inState init m s ω ↔
      let π := aqutePolicy cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init
      let T := aquteStop cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init (Real.log (5 / 2))
      3 ≤ m ∧ ((m : ℕ) : WithTop ℕ) < T ω ∧
        threshSeq π (m - 1) ω = ((stateSpec s).1.1 : ℝ) ∧
        bitSeq π (m - 1) ω = boolToBit (stateSpec s).2.1 ∧
        aquteEst cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init m ω =
          fin3Theta (stateSpec s).2.2.1 ∧
        Real.exp (max (aquteStat cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init m ω) 0) =
          qReal (stateSpec s).2.2.2 :=
  Iff.rfl

lemma inState_thresh {init : QuantizationPolicy 0 1} {m : ℕ} {s : Fin 20} {ω : ℕ → ℝ}
    (hs : inState init m s ω) :
    threshSeq (aqutePolicy cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init) m ω =
      ((tauStarQ (stateSpec s).2.2.1).1 : ℝ) := by
  rcases hs with ⟨hm3, _, _, _, hest, _⟩
  rw [aqutePolicy_threshSeq_of_ge cexFamily ({1, 2, 3} : Set ℝ) 0 (by norm_num) (by norm_num) init
    (by omega : 2 ≤ m), hest, aquteOptThresh_cexFamily_fin3]

lemma inState_step {init : QuantizationPolicy 0 1} {m : ℕ} {s : Fin 20} {ω : ℕ → ℝ}
    (hs : inState init m s ω) (bnew : Bool)
    (hb : bitSeq (aqutePolicy cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init) m ω =
      boolToBit bnew) :
    (∀ s', nextState s bnew = some s' → inState init (m + 1) s' ω) ∧
      (nextState s bnew = none →
        ¬ (((m + 1 : ℕ) : WithTop ℕ) <
          aquteStop cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init
            (Real.log (5 / 2)) ω)) := by
  let π := aqutePolicy cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init
  rcases hs with ⟨hm3, hTm, htp, hbp, hest, hes⟩
  set tp := (stateSpec s).1; set bp := (stateSpec s).2.1
  set k := (stateSpec s).2.2.1; set es := (stateSpec s).2.2.2
  have hes_pos := stateSpec_es_pos s
  have hτm : threshSeq π m ω = ((tauStarQ k).1 : ℝ) := by
    rw [aqutePolicy_threshSeq_of_ge cexFamily ({1, 2, 3} : Set ℝ) 0 (by norm_num) (by norm_num)
      init (by omega : 2 ≤ m), hest, aquteOptThresh_cexFamily_fin3]
  have hlr : aquteLLR cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init m ω =
      Real.log (qReal (lrN k bnew)) := by
    rw [aquteLLR_eq]; rw [hb, hest, hτm, qReal_lrN]
  have hlr_pos : 0 < qReal (lrN k bnew) := by
    rw [qReal_def]
    exact div_pos (Nat.cast_pos.mpr (lrN_valid k bnew).1) (Nat.cast_pos.mpr (lrN_valid k bnew).2)
  have hstat_succ : aquteStat cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init (m + 1) ω =
      max (aquteStat cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init m ω) 0 +
        Real.log (qReal (lrN k bnew)) := by
    rw [aquteStat_succ_of_ge cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init
      (by omega : 2 ≤ m), hlr]
  have hexp_succ : Real.exp
      (aquteStat cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init (m + 1) ω) =
      qReal (qMul es (lrN k bnew)) := by
    rw [hstat_succ, Real.exp_add, hes, Real.exp_log hlr_pos, qReal_mul]
  have hsound : (let esNew := qMul es (lrN k bnew)
      if qLt esNew (5, 2) then
        match nextState s bnew with
        | some s' =>
          let st := stateSpec s'
          st.1 == tauStarQ k && st.2.1 == bnew &&
            st.2.2.1 == mleTable tp bp (tauStarQ k) bnew &&
            qEq st.2.2.2 (qMax esNew (1, 1))
        | none => false
      else nextState s bnew == none) = true := by
    have h0 := (List.all_eq_true.mp state_next_sound) s (List.mem_finRange s)
    exact (List.all_eq_true.mp h0) bnew (by cases bnew <;> simp)
  dsimp only at hsound
  set esNew := qMul es (lrN k bnew)
  have hesNew_den : 0 < esNew.2 := by
    dsimp [esNew]; rw [qMul_def]; exact Nat.mul_pos hes_pos.1 (lrN_valid k bnew).2
  by_cases hlt : qLt esNew (5, 2) = true
  · simp only [hlt, ↓reduceIte] at hsound
    have hltR : qReal esNew < 5 / 2 := by
      simpa [qReal_def] using (qLt_iff hesNew_den (by norm_num)).mp hlt
    have hstat_lt : aquteStat cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init (m + 1) ω <
        Real.log (5 / 2) := by
      rw [← Real.exp_lt_exp, hexp_succ, Real.exp_log (by norm_num)]; exact hltR
    have hTm1 := aquteStop_step_lt init (Real.log (5 / 2)) (by omega : 2 ≤ m) hTm hstat_lt
    cases hnx : nextState s bnew with
    | none => rw [hnx] at hsound; simp at hsound
    | some s0 =>
      rw [hnx] at hsound
      simp only [Bool.and_eq_true, beq_iff_eq] at hsound
      rcases hsound with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      refine ⟨fun s' hs' ↦ ?_, fun hno ↦ by simp at hno⟩
      have hs_eq : s0 = s' := Option.some.inj hs'
      subst hs_eq
      refine ⟨by omega, hTm1, ?_, ?_, ?_, ?_⟩
      · rw [Nat.add_sub_cancel]; change threshSeq π m ω = _; rw [hτm, h1]
      · rw [Nat.add_sub_cancel]; change bitSeq π m ω = _; rw [hb, h2]
      · rw [aquteEst_eq]
        have hwinτ : (fun i : Fin 2 ↦ threshSeq π (m + 1 - 2 + i.1) ω) =
            fun i : Fin 2 ↦ if i = 0 then (tp.1 : ℝ) else ((tauStarQ k).1 : ℝ) := by
          ext i; fin_cases i
          · change threshSeq π (m + 1 - 2 + 0) ω = (tp.1 : ℝ)
            rwa [show m + 1 - 2 + 0 = m - 1 by omega]
          · change threshSeq π (m + 1 - 2 + 1) ω = ((tauStarQ k).1 : ℝ)
            rwa [show m + 1 - 2 + 1 = m by omega]
        have hwinb : (fun i : Fin 2 ↦ bitSeq π (m + 1 - 2 + i.1) ω) =
            fun i : Fin 2 ↦ if i = 0 then boolToBit bp else boolToBit bnew := by
          ext i; fin_cases i
          · change bitSeq π (m + 1 - 2 + 0) ω = boolToBit bp
            rwa [show m + 1 - 2 + 0 = m - 1 by omega]
          · change bitSeq π (m + 1 - 2 + 1) ω = boolToBit bnew
            rwa [show m + 1 - 2 + 1 = m by omega]
        change aquteMLE cexFamily ({1, 2, 3} : Set ℝ) 2 _ _ = fin3Theta (stateSpec s0).2.2.1
        rw [hwinτ, hwinb, cex_mle_bit_table tp bp (tauStarQ k) bnew, h3]
      · have hes0_pos := stateSpec_es_pos s0
        have hmax_den : 0 < (qMax esNew (1, 1)).2 := by
          rw [qMax_def]; split_ifs <;> first | decide | exact hesNew_den
        have heq_R := (qEq_iff hes0_pos.1 hmax_den).mp h4
        rw [qReal_max hesNew_den (by decide)] at heq_R
        have hmax_exp : Real.exp (max (aquteStat cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num)
            init (m + 1) ω) 0) = max (qReal esNew) (qReal (1, 1)) := by
          rw [Real.exp_monotone.map_max, hexp_succ, Real.exp_zero]; norm_num [qReal_def]
        exact hmax_exp.trans heq_R.symm
  · have hlt_f : qLt esNew (5, 2) = false := Bool.eq_false_iff.mpr hlt
    simp only [hlt_f, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hsound
    have hgeR : 5 / 2 ≤ qReal esNew := not_lt.mp fun hl ↦
      hlt ((qLt_iff hesNew_den (by norm_num)).mpr (by simpa [qReal_def] using hl))
    have hstat_ge : Real.log (5 / 2) ≤
        aquteStat cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init (m + 1) ω := by
      rw [← Real.exp_le_exp, hexp_succ, Real.exp_log (by norm_num)]; exact hgeR
    refine ⟨fun s' hs' ↦ by rw [hsound] at hs'; simp at hs', fun _ ↦ ?_⟩
    exact aquteStop_step_not_lt init (Real.log (5 / 2)) (by omega : 2 ≤ m) hstat_ge

/-! ### 3. Exact Truncated Markov-Chain Recursion `valN` and Lower/Upper Bounds -/

private lemma qReal_pbN_nonneg (b : Bool) (tc : QN) : 0 ≤ qReal (pbN b 3 tc) := by
  rw [qReal_def]; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma match_nextState_le (s : Fin 20) (b : Bool) (tc : QN) {f g : Fin 20 → ℝ}
    (hfg : ∀ s', f s' ≤ g s') :
    (match nextState s b with | some s' => qReal (pbN b 3 tc) * f s' | none => 0) ≤
      (match nextState s b with | some s' => qReal (pbN b 3 tc) * g s' | none => 0) := by
  cases nextState s b with
  | none => exact le_rfl
  | some s' => exact mul_le_mul_of_nonneg_left (hfg s') (qReal_pbN_nonneg b tc)

noncomputable def valN : ℕ → Fin 20 → ℝ
  | 0, _ => 0
  | N + 1, s =>
    let tc := bitQN (tauStarQ (stateSpec s).2.2.1)
    1 +
      (match nextState s true with
        | some s' => qReal (pbN true 3 tc) * valN N s'
        | none => 0) +
      (match nextState s false with
        | some s' => qReal (pbN false 3 tc) * valN N s'
        | none => 0)

lemma valN_zero (s : Fin 20) : valN 0 s = 0 := (rfl)

lemma valN_succ (N : ℕ) (s : Fin 20) :
    valN (N + 1) s =
      let tc := bitQN (tauStarQ (stateSpec s).2.2.1)
      1 +
        (match nextState s true with
          | some s' => qReal (pbN true 3 tc) * valN N s'
          | none => 0) +
        (match nextState s false with
          | some s' => qReal (pbN false 3 tc) * valN N s'
          | none => 0) :=
  (rfl)

lemma valN_nonneg : ∀ (N : ℕ) (s : Fin 20), 0 ≤ valN N s
  | 0, _ => le_rfl
  | N + 1, s => by
    rw [valN_succ]; dsimp only
    have hb : ∀ b : Bool, 0 ≤ match nextState s b with
        | some s' => qReal (pbN b 3 (bitQN (tauStarQ (stateSpec s).2.2.1))) * valN N s'
        | none => 0 := fun b ↦ by
      cases nextState s b with
      | none => exact le_rfl
      | some s' => exact mul_nonneg (qReal_pbN_nonneg b _) (valN_nonneg N s')
    linarith [hb true, hb false]

lemma valN_mono : ∀ (N : ℕ) (s : Fin 20), valN N s ≤ valN (N + 1) s
  | 0, s => valN_nonneg 1 s
  | N + 1, s => by
    rw [valN_succ, valN_succ]; dsimp only
    have ht := match_nextState_le s true (bitQN (tauStarQ (stateSpec s).2.2.1)) (valN_mono N)
    have hf := match_nextState_le s false (bitQN (tauStarQ (stateSpec s).2.2.1)) (valN_mono N)
    linarith

lemma qReal_stepSumN (R : Fin 20 → QN) (hR : ∀ s, 0 < (R s).2) (s : Fin 20) :
    0 < (stepSumN R s).2 ∧
      qReal (stepSumN R s) =
        (match nextState s true with
          | some s' => qReal (pbN true 3 (bitQN (tauStarQ (stateSpec s).2.2.1))) * qReal (R s')
          | none => 0) +
        (match nextState s false with
          | some s' => qReal (pbN false 3 (bitQN (tauStarQ (stateSpec s).2.2.1))) * qReal (R s')
          | none => 0) := by
  let tc := bitQN (tauStarQ (stateSpec s).2.2.1)
  have htc := bitQN_valid (tauStarQ (stateSpec s).2.2.1)
  have hb_den : ∀ b : Bool, 0 < (match nextState s b with
      | some s' => qMul (pbN b 3 tc) (R s') | none => (0, 1)).2 := fun b ↦ by
    cases hnx : nextState s b with
    | none => simp
    | some s' =>
      dsimp only; rw [qMul_def]
      exact Nat.mul_pos (pbN_valid b (k := 3) htc.1 htc.2).2.2 (hR s')
  have hden : 0 < (stepSumN R s).2 := by
    rw [stepSumN_def]; dsimp only; rw [qAdd_def]
    exact Nat.mul_pos (hb_den true) (hb_den false)
  refine ⟨hden, ?_⟩
  rw [stepSumN_def]; dsimp only
  have ht := pbN_valid true (k := 3) htc.1 htc.2
  have hf := pbN_valid false (k := 3) htc.1 htc.2
  cases hnt : nextState s true <;> cases hnf : nextState s false <;> dsimp only
  · rw [qReal_add (by decide) (by decide)]; simp [qReal_def]
  · next s2 =>
    have h2 : (qMul (pbN false 3 (bitQN (tauStarQ (stateSpec s).2.2.1))) (R s2)).2 ≠ 0 := by
      rw [qMul_def]; exact (Nat.mul_pos hf.2.2 (hR s2)).ne'
    rw [qReal_add (by decide) h2, qReal_mul]; simp [qReal_def]
  · next s1 =>
    have h1 : (qMul (pbN true 3 (bitQN (tauStarQ (stateSpec s).2.2.1))) (R s1)).2 ≠ 0 := by
      rw [qMul_def]; exact (Nat.mul_pos ht.2.2 (hR s1)).ne'
    rw [qReal_add h1 (by decide), qReal_mul]; simp [qReal_def]
  · rw [qReal_add (by rw [qMul_def]; exact (Nat.mul_pos ht.2.2 (hR _)).ne')
      (by rw [qMul_def]; exact (Nat.mul_pos hf.2.2 (hR _)).ne'), qReal_mul, qReal_mul]

lemma valN_le_rUb : ∀ (N : ℕ) (s : Fin 20), valN N s ≤ qReal (rUb s)
  | 0, s => by rw [valN_zero, qReal_def]; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  | N + 1, s => by
    have h0 := (List.all_eq_true.mp rUb_valid) s (List.mem_finRange s)
    have hss := qReal_stepSumN rUb rUb_den_pos s
    have hle := (qLe_iff (Nat.mul_pos (by decide) hss.1) (rUb_den_pos s)).mp h0
    rw [qReal_add (by decide) hss.1.ne', hss.2] at hle
    have h1 : qReal (1, 1) = (1 : ℝ) := by simp [qReal_def]
    have ht := match_nextState_le s true (bitQN (tauStarQ (stateSpec s).2.2.1)) (valN_le_rUb N)
    have hf := match_nextState_le s false (bitQN (tauStarQ (stateSpec s).2.2.1)) (valN_le_rUb N)
    rw [valN_succ]; dsimp only; linarith

lemma rUb_le_ten (s : Fin 20) : qReal (rUb s) ≤ 10 := by
  have h0 := (List.all_eq_true.mp rLb_valid) s (List.mem_finRange s)
  simp only [Bool.and_eq_true] at h0
  simpa [qReal_def] using (qLe_iff (rUb_den_pos s) (by decide)).mp h0.1.2

lemma rLb_le_stepSumN (s : Fin 20) :
    qReal (rLb s) ≤ 1 +
      (match nextState s true with
        | some s' => qReal (pbN true 3 (bitQN (tauStarQ (stateSpec s).2.2.1))) * qReal (rLb s')
        | none => 0) +
      (match nextState s false with
        | some s' => qReal (pbN false 3 (bitQN (tauStarQ (stateSpec s).2.2.1))) * qReal (rLb s')
        | none => 0) := by
  have h0 := (List.all_eq_true.mp rLb_valid) s (List.mem_finRange s)
  simp only [Bool.and_eq_true] at h0
  have hss := qReal_stepSumN rLb rLb_den_pos s
  have hle := (qLe_iff (rLb_den_pos s) (Nat.mul_pos (by decide) hss.1)).mp h0.1.1
  rw [qReal_add (by decide) hss.1.ne', hss.2] at hle
  have h1 : qReal (1, 1) = (1 : ℝ) := by simp [qReal_def]
  linarith

noncomputable def vInf (s : Fin 20) : ℝ := ⨆ N : ℕ, valN N s

lemma vInf_def (s : Fin 20) : vInf s = ⨆ N : ℕ, valN N s := (rfl)

lemma valN_bddAbove (s : Fin 20) : BddAbove (Set.range (fun N : ℕ ↦ valN N s)) :=
  ⟨10, by rintro _ ⟨N, rfl⟩; exact (valN_le_rUb N s).trans (rUb_le_ten s)⟩

lemma valN_le_vInf (N : ℕ) (s : Fin 20) : valN N s ≤ vInf s :=
  le_ciSup (valN_bddAbove s) N

lemma vInf_le_ten (s : Fin 20) : vInf s ≤ 10 :=
  ciSup_le fun N ↦ (valN_le_rUb N s).trans (rUb_le_ten s)

lemma vInf_eq_bellman (s : Fin 20) :
    vInf s = 1 +
      (match nextState s true with
        | some s' => qReal (pbN true 3 (bitQN (tauStarQ (stateSpec s).2.2.1))) * vInf s'
        | none => 0) +
      (match nextState s false with
        | some s' => qReal (pbN false 3 (bitQN (tauStarQ (stateSpec s).2.2.1))) * vInf s'
        | none => 0) := by
  let tc := bitQN (tauStarQ (stateSpec s).2.2.1)
  have htc := bitQN_valid (tauStarQ (stateSpec s).2.2.1)
  have h_le_rhs : vInf s ≤ 1 +
      (match nextState s true with | some s' => qReal (pbN true 3 tc) * vInf s' | none => 0) +
      (match nextState s false with
        | some s' => qReal (pbN false 3 tc) * vInf s' | none => 0) := by
    refine ciSup_le fun N ↦ (valN_mono N s).trans ?_
    rw [valN_succ]; dsimp only
    have ht := match_nextState_le s true tc (valN_le_vInf N)
    have hf := match_nextState_le s false tc (valN_le_vInf N)
    linarith
  have h_rhs_le : 1 +
      (match nextState s true with | some s' => qReal (pbN true 3 tc) * vInf s' | none => 0) +
      (match nextState s false with
        | some s' => qReal (pbN false 3 tc) * vInf s' | none => 0) ≤ vInf s := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hε2 : 0 < ε / 2 := by positivity
    have hbranch : ∀ b : Bool, ∃ Nb : ℕ,
        (match nextState s b with | some s' => qReal (pbN b 3 tc) * vInf s' | none => 0) <
        (match nextState s b with | some s' => qReal (pbN b 3 tc) * valN Nb s' | none => 0) +
          ε / 2 := fun b ↦ by
      cases nextState s b with
      | none => exact ⟨0, by simp [hε2]⟩
      | some s' =>
        have hpos : 0 < qReal (pbN b 3 tc) := by
          rw [qReal_def]
          exact div_pos (Nat.cast_pos.mpr (pbN_valid b htc.1 htc.2).1)
            (Nat.cast_pos.mpr (pbN_valid b htc.1 htc.2).2.2)
        obtain ⟨Nb, hNb⟩ := (lt_ciSup_iff (valN_bddAbove s')).mp
          (sub_lt_self _ (div_pos hε2 hpos))
        have hm := mul_lt_mul_of_pos_left hNb hpos
        rw [mul_sub, mul_div_cancel₀ _ hpos.ne', ← vInf_def] at hm
        exact ⟨Nb, by linarith⟩
    obtain ⟨Nt, hNt⟩ := hbranch true; obtain ⟨Nf, hNf⟩ := hbranch false
    let N := max Nt Nf
    have hmono : ∀ a b s0, a ≤ b → valN a s0 ≤ valN b s0 := fun a b s0 hab ↦ by
      induction hab with
      | refl => exact le_rfl
      | step _ ih => exact ih.trans (valN_mono _ s0)
    have htN := match_nextState_le s true tc fun s' ↦ hmono Nt N s' (le_max_left _ _)
    have hfN := match_nextState_le s false tc fun s' ↦ hmono Nf N s' (le_max_right _ _)
    have hval_le := valN_le_vInf (N + 1) s
    rw [valN_succ] at hval_le; dsimp only at hval_le
    linarith
  exact le_antisymm h_le_rhs h_rhs_le

lemma qReal_rLb_le_vInf (s : Fin 20) : qReal (rLb s) ≤ vInf s := by
  let diff : Fin 20 → ℝ := fun u ↦ qReal (rLb u) - vInf u
  obtain ⟨s₀, _, hs₀_max⟩ := Finset.univ.exists_max_image diff Finset.univ_nonempty
  set M : ℝ := diff s₀
  by_contra hlt
  have hM_pos : 0 < M :=
    lt_of_lt_of_le (sub_pos.mpr (not_le.mp hlt)) (hs₀_max s (Finset.mem_univ s))
  have hclosed : ∀ u : Fin 20, diff u = M →
      (∃ u₁, nextState u true = some u₁ ∧ diff u₁ = M) ∧
      (∃ u₀, nextState u false = some u₀ ∧ diff u₀ = M) := by
    intro u hu
    let tc := bitQN (tauStarQ (stateSpec u).2.2.1)
    have htc := bitQN_valid (tauStarQ (stateSpec u).2.2.1)
    have hp1_pos : 0 < qReal (pbN true 3 tc) := by
      rw [qReal_def]; exact div_pos (Nat.cast_pos.mpr (pbN_valid true htc.1 htc.2).1)
        (Nat.cast_pos.mpr (pbN_valid true htc.1 htc.2).2.2)
    have hp0_pos : 0 < qReal (pbN false 3 tc) := by
      rw [qReal_def]; exact div_pos (Nat.cast_pos.mpr (pbN_valid false htc.1 htc.2).1)
        (Nat.cast_pos.mpr (pbN_valid false htc.1 htc.2).2.2)
    have hsum1 : qReal (pbN true 3 tc) + qReal (pbN false 3 tc) = 1 := by
      rw [qReal_pbN true htc.1 htc.2, qReal_pbN false htc.1 htc.2,
        bitProb_boolToBit_cex, bitProb_boolToBit_cex]; simp
    have hdiff_le : diff u ≤
        (match nextState u true with | some s' => qReal (pbN true 3 tc) * diff s' | none => 0) +
        (match nextState u false with
          | some s' => qReal (pbN false 3 tc) * diff s' | none => 0) := by
      have h1 := rLb_le_stepSumN u
      have h2 := vInf_eq_bellman u
      have hsub : ∀ b : Bool,
          (match nextState u b with | some s' => qReal (pbN b 3 tc) * qReal (rLb s') | none => 0) -
          (match nextState u b with | some s' => qReal (pbN b 3 tc) * vInf s' | none => 0) =
          (match nextState u b with | some s' => qReal (pbN b 3 tc) * diff s' | none => 0) :=
        fun b ↦ by cases nextState u b <;> simp [diff, mul_sub]
      have ht := hsub true; have hf := hsub false
      dsimp only [diff]; linarith
    rw [hu] at hdiff_le
    cases hnt : nextState u true with
    | none =>
      have hle_f : (match nextState u false with
          | some s' => qReal (pbN false 3 tc) * diff s' | none => 0) ≤
          qReal (pbN false 3 tc) * M := by
        cases nextState u false with
        | none => exact mul_nonneg hp0_pos.le hM_pos.le
        | some s' => exact mul_le_mul_of_nonneg_left (hs₀_max s' (Finset.mem_univ s')) hp0_pos.le
      simp only [hnt] at hdiff_le
      nlinarith
    | some u₁ =>
      cases hnf : nextState u false with
      | none =>
        have hle_t : qReal (pbN true 3 tc) * diff u₁ ≤ qReal (pbN true 3 tc) * M :=
          mul_le_mul_of_nonneg_left (hs₀_max u₁ (Finset.mem_univ u₁)) hp1_pos.le
        simp only [hnt, hnf] at hdiff_le
        nlinarith
      | some u₀ =>
        simp only [hnt, hnf] at hdiff_le
        have hm1 := hs₀_max u₁ (Finset.mem_univ u₁)
        have hm0 := hs₀_max u₀ (Finset.mem_univ u₀)
        exact ⟨⟨u₁, rfl, by nlinarith⟩, ⟨u₀, rfl, by nlinarith⟩⟩
  have hval_eq : ∀ N : ℕ, ∀ u : Fin 20, diff u = M → valN N u = (N : ℝ) := by
    intro N
    induction N with
    | zero => intro u _; rw [valN_zero, Nat.cast_zero]
    | succ N ih =>
      intro u hu
      obtain ⟨⟨u₁, h1, hd1⟩, ⟨u₀, h0, hd0⟩⟩ := hclosed u hu
      let tc := bitQN (tauStarQ (stateSpec u).2.2.1)
      have htc := bitQN_valid (tauStarQ (stateSpec u).2.2.1)
      have hsum1 : qReal (pbN true 3 tc) + qReal (pbN false 3 tc) = 1 := by
        rw [qReal_pbN true htc.1 htc.2, qReal_pbN false htc.1 htc.2,
          bitProb_boolToBit_cex, bitProb_boolToBit_cex]; simp
      rw [valN_succ]; dsimp only
      rw [h1, h0]; dsimp only
      rw [ih u₁ hd1, ih u₀ hd0]; push_cast
      linear_combination (N : ℝ) * hsum1
  have h11 : valN 11 s₀ = 11 := hval_eq 11 s₀ rfl
  have hle10 := (valN_le_rUb 11 s₀).trans (rUb_le_ten s₀)
  linarith

noncomputable def remTail (init : QuantizationPolicy 0 1) (m N : ℕ) (ω : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.range N,
    if ((m + n : ℕ) : WithTop ℕ) <
      aquteStop cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init (Real.log (5 / 2)) ω
    then (1 : ℝ) else 0

lemma remTail_def (init : QuantizationPolicy 0 1) (m N : ℕ) (ω : ℕ → ℝ) :
    remTail init m N ω =
      ∑ n ∈ Finset.range N,
        if ((m + n : ℕ) : WithTop ℕ) <
          aquteStop cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init (Real.log (5 / 2)) ω
        then (1 : ℝ) else 0 :=
  (rfl)

lemma measurable_remTail (init : QuantizationPolicy 0 1) (m N : ℕ) :
    Measurable (remTail init m N) := by
  let π := aqutePolicy cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init
  let T := aquteStop cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init (Real.log (5 / 2))
  have heq : remTail init m N = fun ω ↦
      ∑ n ∈ Finset.range N, if ((m + n : ℕ) : WithTop ℕ) < T ω then (1 : ℝ) else 0 :=
    funext (remTail_def init m N)
  rw [heq]
  refine Finset.measurable_sum (Finset.range N) fun n _ ↦ ?_
  have hm : MeasurableSet {ω | ((m + n : ℕ) : WithTop ℕ) < T ω} := by
    rw [show {ω | ((m + n : ℕ) : WithTop ℕ) < T ω} =
      {ω | T ω ≤ ((m + n : ℕ) : WithTop ℕ)}ᶜ by ext ω; simp]
    exact ((bitFiltration π).le _ _
      (isStoppingTime_aquteStop cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init
        (Real.log (5 / 2)) (m + n))).compl
  exact Measurable.ite hm measurable_const measurable_const

lemma integral_remTail_eq_valN (init : QuantizationPolicy 0 1) {κ : ℕ} :
    ∀ (N m : ℕ), κ ≤ m → ∀ (s : Fin 20) (A : Set (ℕ → ℝ)),
      MeasurableSet[bitFiltration (aqutePolicy cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num)
        init) m] A →
      (∀ ω ∈ A, inState init m s ω) →
      ∫ ω in A, remTail init m N ω ∂(changeMeasure cexFamily 0 3 κ) =
        (changeMeasure cexFamily 0 3 κ).real A * valN N s
  | 0, m, _, s, A, _, _ => by simp [remTail_def, valN_zero]
  | N + 1, m, hκm, s, A, hA, hA_in => by
    let π := aqutePolicy cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init
    let T := aquteStop cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init (Real.log (5 / 2))
    let P := changeMeasure cexFamily 0 3 κ
    let _ : IsProbabilityMeasure P := isProbabilityMeasure_changeMeasure cexFamily 0 3 κ
    have hA_amb : MeasurableSet A := (bitFiltration π).le m A hA
    have hrem_split : ∀ ω ∈ A, remTail init m (N + 1) ω = 1 + remTail init (m + 1) N ω := by
      intro ω hω
      rw [remTail_def, Finset.sum_range_succ', remTail_def]
      have h0 : ((m : ℕ) : WithTop ℕ) <
          aquteStop cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init (Real.log (5 / 2)) ω :=
        by simpa using ((inState_def init m s ω).mp (hA_in ω hω)).2.1
      rw [Nat.add_zero, ite_eq_left_iff.mpr fun hn ↦ absurd h0 hn, add_comm (1 : ℝ)]
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [show m + (n + 1) = (m + 1) + n by omega]
    have hint_rem : IntegrableOn (remTail init (m + 1) N) A P :=
      (Integrable.of_bound (measurable_remTail init (m + 1) N).aestronglyMeasurable (N : ℝ)
        (Eventually.of_forall fun ω ↦ by
          rw [remTail_def, Real.norm_eq_abs,
            abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)]
          have hle : (∑ n ∈ Finset.range N,
              if ((m + 1 + n : ℕ) : WithTop ℕ) < T ω then (1 : ℝ) else 0) ≤
              ∑ _ ∈ Finset.range N, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
          simpa using hle)).integrableOn
    rw [setIntegral_congr_fun hA_amb hrem_split,
      integral_add (integrableOn_const (C := (1 : ℝ))) hint_rem,
      setIntegral_const, smul_eq_mul, mul_one]
    let Ab : Bool → Set (ℕ → ℝ) := fun b ↦ A ∩ {ω | bitSeq π m ω = boolToBit b}
    have hAb_meas : ∀ b, MeasurableSet[bitFiltration π (m + 1)] (Ab b) := fun b ↦ by
      let _ : MeasurableSpace (ℕ → ℝ) := bitFiltration π (m + 1)
      exact ((bitFiltration π).mono (Nat.le_succ m) A hA).inter
        ((measurable_bitSeq_succ π m) (measurableSet_singleton _))
    have hAb_amb : ∀ b, MeasurableSet (Ab b) := fun b ↦ (bitFiltration π).le (m + 1) _ (hAb_meas b)
    have hdisj : Disjoint (Ab true) (Ab false) := Set.disjoint_left.mpr fun ω ⟨_, h1⟩ ⟨_, h2⟩ ↦ by
      have : (1 : ℤ) = -1 := by simpa [boolToBit_def] using h1.symm.trans h2
      norm_num at this
    have hunion : A = Ab true ∪ Ab false := by
      ext ω; constructor
      · intro hω
        rcases bitSeq_eq_one_or_neg_one π m ω with h1 | h2
        · exact Or.inl ⟨hω, by simpa [boolToBit_def] using h1⟩
        · exact Or.inr ⟨hω, by simpa [boolToBit_def] using h2⟩
      · rintro (⟨hω, _⟩ | ⟨hω, _⟩) <;> exact hω
    have hsplit_int : ∫ ω in A, remTail init (m + 1) N ω ∂P =
        ∫ ω in Ab true, remTail init (m + 1) N ω ∂P +
          ∫ ω in Ab false, remTail init (m + 1) N ω ∂P := by
      rw [hunion, setIntegral_union hdisj (hAb_amb false)
        (hint_rem.mono_set (hunion ▸ Set.subset_union_left))
        (hint_rem.mono_set (hunion ▸ Set.subset_union_right))]
    have hthresh : ∀ ω ∈ A, threshSeq π m ω = ((tauStarQ (stateSpec s).2.2.1).1 : ℝ) :=
      fun ω hω ↦ inState_thresh (hA_in ω hω)
    have hPb : ∀ b : Bool, P.real (Ab b) =
        qReal (pbN b 3 (bitQN (tauStarQ (stateSpec s).2.2.1))) * P.real A := fun b ↦ by
      have h1 := measureReal_inter_bitSeq_eq cexFamily π (θ₀ := 0) (θ₁ := 3) hκm hA hthresh b
      have hvt := bitQN_valid (tauStarQ (stateSpec s).2.2.1)
      have h2 := qReal_pbN b (k := 3) hvt.1 hvt.2
      rw [qReal_bitQN] at h2
      norm_num at h2
      simpa [Ab, P, h2] using h1
    have hIb : ∀ b : Bool, ∫ ω in Ab b, remTail init (m + 1) N ω ∂P = P.real A *
        (match nextState s b with
          | some s' => qReal (pbN b 3 (bitQN (tauStarQ (stateSpec s).2.2.1))) * valN N s'
          | none => 0) := fun b ↦ by
      cases hnx : nextState s b with
      | none =>
        have hzero : ∀ ω ∈ Ab b, remTail init (m + 1) N ω = 0 := fun ω ⟨hωA, hωb⟩ ↦ by
          have hstop := (inState_step (hA_in ω hωA) b hωb).2 hnx
          rw [remTail_def]; refine Finset.sum_eq_zero fun n _ ↦ ?_
          have hnlt : ¬ (((m + 1 + n : ℕ) : WithTop ℕ) < T ω) := fun hlt ↦ hstop
            (lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_add_right (m + 1) n)) hlt)
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hnlt
        rw [setIntegral_congr_fun (hAb_amb b) hzero]; simp
      | some s' =>
        have hsub : ∀ ω ∈ Ab b, inState init (m + 1) s' ω := fun ω ⟨hωA, hωb⟩ ↦
          (inState_step (hA_in ω hωA) b hωb).1 s' hnx
        rw [integral_remTail_eq_valN init N (m + 1) (hκm.trans (Nat.le_succ m)) s' (Ab b)
          (hAb_meas b) hsub, hPb b]
        ring
    rw [hsplit_int, hIb true, hIb false, valN_succ]; dsimp only; ring

end Papers.arxiv_2608_18391
