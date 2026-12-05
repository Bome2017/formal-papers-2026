module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanne van Kempen, Jaron Sanders, Fiona
   Sloothaak, Maarten G. Wolf, "Learning Adaptive SED for heterogeneous load balancing",
   arXiv:2609.06881 (v1), https://arxiv.org/abs/2609.06881v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06881.LASEDEpisodes

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Episode Filtration, Joint Measurability, and Regenerative Conditional Expectation

Establishes joint measurability of single-episode observables on `LasedSummary × SystemSample`,
measurability of the multi-episode state `lasedEpisodePair` and stopped shift sample, constructs the
regenerative episode filtration $\mathcal{F}_m = \mathcal{G}_{\eta_{m+1}}$ via stopping-time
prefix invariance, and proves almost sure finiteness of episode start epochs together with the
regenerative conditional expectation bridge `condExp_singleEpisode_eq_integral` for
`arXiv:2609.06881v1`, verified under standard Lean axioms.

## Main declarations

`measurable_singleEpisodeEndEpoch_uncurry`, `measurable_singleEpisodeArrivals_uncurry`,
`measurable_episodeBusyTime_uncurry`, `measurableSet_singleEpisode_overflow_uncurry`,
`measurableSet_singleEpisode_bothDepartures_uncurry`, `measurable_lasedEpisodePair`,
`measurable_episodeStartEpoch`, `measurable_lasedSummaryAt`,
`measurable_shiftSample_episodeStartEpoch`, `isStoppingTime_episodeStartEpoch`,
`episodeFiltration`, `episodeFiltration_def`,
`measurableSet_episodeStartEpoch_ne_top_episodeFiltration`,
`measurable_lasedSummaryAt_episodeFiltration`, `ae_episodeStartEpoch_ne_top_of_sedEpochEntrance`,
`condExp_singleEpisode_eq_integral`.

## Source correspondence

* `\label{sec:exploration}` (`ProofOutline.tex`): `episodeFiltration`,
  `measurable_lasedSummaryAt_episodeFiltration`, `condExp_singleEpisode_eq_integral`.
* `\label{lem:overflow}`–`\label{lem:bnd_arrivals_episode}` (`Appendix.tex`):
  `measurable_singleEpisodeArrivals_uncurry`, `measurable_episodeBusyTime_uncurry`,
  `measurableSet_singleEpisode_overflow_uncurry`,
  `measurableSet_singleEpisode_bothDepartures_uncurry`,
  `ae_episodeStartEpoch_ne_top_of_sedEpochEntrance`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_06881

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Joint measurability of single-episode observables -/

/-- Joint measurability of `(st, ω) ↦ singleEpisodeEndEpoch st α_k ω` on
`LasedSummary × SystemSample`. -/
lemma measurable_singleEpisodeEndEpoch_uncurry (α_k : ℕ) :
    Measurable fun p : LasedSummary × SystemSample ↦ singleEpisodeEndEpoch p.1 α_k p.2 := by
  intro S _
  rw [show (fun p : LasedSummary × SystemSample ↦ singleEpisodeEndEpoch p.1 α_k p.2) ⁻¹' S =
    ⋃ e ∈ S, {p | singleEpisodeEndEpoch p.1 α_k p.2 = e} by ext p; simp]
  refine MeasurableSet.iUnion fun e ↦ MeasurableSet.iUnion fun _ ↦ ?_
  cases e using WithTop.recTopCoe with
  | top =>
    simpa only [Set.compl_ofPred, not_ne_iff] using
      (measurableSet_singleEpisodeEndEpoch_ne_top α_k).compl
  | coe n => exact measurableSet_singleEpisodeEndEpoch_eq α_k n

/-- Joint measurability of `(st, ω) ↦ singleEpisodeArrivals st α_k ω` on
`LasedSummary × SystemSample`. -/
theorem measurable_singleEpisodeArrivals_uncurry (α_k : ℕ) :
    Measurable fun p : LasedSummary × SystemSample ↦ singleEpisodeArrivals p.1 α_k p.2 := by
  have heq : (fun p : LasedSummary × SystemSample ↦ singleEpisodeArrivals p.1 α_k p.2) =
      fun p ↦ if singleEpisodeEndEpoch p.1 α_k p.2 = ⊤ then 0
        else epochArrivals ((singleEpisodeEndEpoch p.1 α_k p.2).untopD 0) p.2 :=
    funext fun p ↦ singleEpisodeArrivals_def p.1 α_k p.2
  rw [heq]
  have hm_top : MeasurableSet {p : LasedSummary × SystemSample |
      singleEpisodeEndEpoch p.1 α_k p.2 = ⊤} :=
    (measurable_singleEpisodeEndEpoch_uncurry α_k) (measurableSet_singleton ⊤)
  have hm_arr : Measurable fun p : LasedSummary × SystemSample ↦
      epochArrivals ((singleEpisodeEndEpoch p.1 α_k p.2).untopD 0) p.2 := fun S _ ↦ by
    rw [show (fun p : LasedSummary × SystemSample ↦
        epochArrivals ((singleEpisodeEndEpoch p.1 α_k p.2).untopD 0) p.2) ⁻¹' S =
      ⋃ m : ℕ, {p | (singleEpisodeEndEpoch p.1 α_k p.2).untopD 0 = m} ∩
        (fun p : LasedSummary × SystemSample ↦ epochArrivals m p.2) ⁻¹' S by ext p; simp]
    exact MeasurableSet.iUnion fun m ↦
      (measurable_singleEpisodeEndEpoch_untopD α_k (measurableSet_singleton m)).inter
        (((measurable_epochArrivals m).comp measurable_snd) MeasurableSet.of_discrete)
  exact Measurable.ite hm_top measurable_const hm_arr

/-- Joint measurability of `(st, ω) ↦ episodeBusyTime st α_k i ω` on
`LasedSummary × SystemSample`. -/
lemma measurable_episodeBusyTime_uncurry (α_k : ℕ) (i : Server) :
    Measurable fun p : LasedSummary × SystemSample ↦ episodeBusyTime p.1 α_k i p.2 := by
  have hm_acc : ∀ m : ℕ, Measurable fun p : LasedSummary × SystemSample ↦
      ((singleEpisodeRun p.1 α_k m p.2).acc i).busy := fun m ↦ by
    induction m with
    | zero =>
      have h0 : (fun p : LasedSummary × SystemSample ↦
          ((singleEpisodeRun p.1 α_k 0 p.2).acc i).busy) = fun _ ↦ 0 := by
        ext p; simp [singleEpisodeRun_zero, initSingleEpState_acc, initServerEpAcc_busy]
      rw [h0]; exact measurable_const
    | succ m ih =>
      have heq : (fun p : LasedSummary × SystemSample ↦
          ((singleEpisodeRun p.1 α_k (m + 1) p.2).acc i).busy) =
          fun p ↦ if (singleEpisodeRun p.1 α_k m p.2).phase = .done then
              ((singleEpisodeRun p.1 α_k m p.2).acc i).busy
            else if 0 < queueCoord i (singleEpisodeRun p.1 α_k m p.2).q then
              ((singleEpisodeRun p.1 α_k m p.2).acc i).busy + (epochDelta m p.2 : ℝ)
            else ((singleEpisodeRun p.1 α_k m p.2).acc i).busy := by
        ext p; rw [singleEpisodeRun_succ]
        cases hph : (singleEpisodeRun p.1 α_k m p.2).phase with
        | done => rw [singleEpisodeStep_of_done hph]; simp
        | active ph => rw [singleEpisodeStep_acc_of_active hph, stepServerEpAcc_busy]; simp
      rw [heq]
      have hm_ph : MeasurableSet {p : LasedSummary × SystemSample |
          (singleEpisodeRun p.1 α_k m p.2).phase = .done} :=
        (measurable_fst.comp (measurable_singleEpisodeRun_discrete α_k m))
          (measurableSet_singleton _)
      have hm_q : MeasurableSet {p : LasedSummary × SystemSample |
          0 < queueCoord i (singleEpisodeRun p.1 α_k m p.2).q} :=
        (measurable_fst.comp (measurable_snd.comp (measurable_singleEpisodeRun_discrete α_k m)))
          (MeasurableSet.of_discrete (s := {q : ℕ × ℕ | 0 < queueCoord i q}))
      have hm_add : Measurable fun p : LasedSummary × SystemSample ↦
          ((singleEpisodeRun p.1 α_k m p.2).acc i).busy + (epochDelta m p.2 : ℝ) :=
        ih.add ((measurable_epochDelta m).comp measurable_snd).coe_nnreal_real
      exact Measurable.ite hm_ph ih (Measurable.ite hm_q hm_add ih)
  intro S hS
  rw [show (fun p : LasedSummary × SystemSample ↦ episodeBusyTime p.1 α_k i p.2) ⁻¹' S =
    ⋃ m : ℕ, {p | (singleEpisodeEndEpoch p.1 α_k p.2).untopD 0 = m} ∩
      (fun p : LasedSummary × SystemSample ↦
        ((singleEpisodeRun p.1 α_k m p.2).acc i).busy) ⁻¹' S by
    ext p; simp [episodeBusyTime_def]]
  exact MeasurableSet.iUnion fun m ↦
    (measurable_singleEpisodeEndEpoch_untopD α_k (measurableSet_singleton m)).inter (hm_acc m hS)

/-- Joint measurability of single-episode overflow
`{(st, ω) | ∃ m ≤ endEpoch, R < max q₁ q₂}` on `LasedSummary × SystemSample`. -/
lemma measurableSet_singleEpisode_overflow_uncurry (α_k R : ℕ) :
    MeasurableSet {p : LasedSummary × SystemSample |
      ∃ m : ℕ, (m : WithTop ℕ) ≤ singleEpisodeEndEpoch p.1 α_k p.2 ∧
        R < max (singleEpisodeRun p.1 α_k m p.2).q.1 (singleEpisodeRun p.1 α_k m p.2).q.2} := by
  rw [show {p : LasedSummary × SystemSample |
      ∃ m : ℕ, (m : WithTop ℕ) ≤ singleEpisodeEndEpoch p.1 α_k p.2 ∧
        R < max (singleEpisodeRun p.1 α_k m p.2).q.1 (singleEpisodeRun p.1 α_k m p.2).q.2} =
    ⋃ m : ℕ, {p | (m : WithTop ℕ) ≤ singleEpisodeEndEpoch p.1 α_k p.2} ∩
      {p | R < max (singleEpisodeRun p.1 α_k m p.2).q.1
        (singleEpisodeRun p.1 α_k m p.2).q.2} by ext p; simp]
  refine MeasurableSet.iUnion fun m ↦ ?_
  have hm1 : MeasurableSet {p : LasedSummary × SystemSample |
      (m : WithTop ℕ) ≤ singleEpisodeEndEpoch p.1 α_k p.2} :=
    (measurable_singleEpisodeEndEpoch_uncurry α_k) (MeasurableSet.of_discrete (s := Set.Ici _))
  have hm2 : MeasurableSet {p : LasedSummary × SystemSample |
      R < max (singleEpisodeRun p.1 α_k m p.2).q.1 (singleEpisodeRun p.1 α_k m p.2).q.2} :=
    (measurable_fst.comp (measurable_snd.comp (measurable_singleEpisodeRun_discrete α_k m)))
      (MeasurableSet.of_discrete (s := {q : ℕ × ℕ | R < max q.1 q.2}))
  exact hm1.inter hm2

/-- Joint measurability of `{(st, ω) | episodeDepartures st α_k .one ω ≥ 1 ∧
episodeDepartures st α_k .two ω ≥ 1}` on `LasedSummary × SystemSample`. -/
lemma measurableSet_singleEpisode_bothDepartures_uncurry (α_k : ℕ) :
    MeasurableSet {p : LasedSummary × SystemSample |
      1 ≤ episodeDepartures p.1 α_k .one p.2 ∧ 1 ≤ episodeDepartures p.1 α_k .two p.2} :=
  ((measurable_episodeDepartures_uncurry α_k .one)
      (MeasurableSet.of_discrete (s := Set.Ici 1))).inter
    ((measurable_episodeDepartures_uncurry α_k .two) (MeasurableSet.of_discrete (s := Set.Ici 1)))

/-! ### 2. Prefix invariance, multi-episode measurability, and episode filtration -/

private lemma singleEpisodeRun_prefix_eq_of_eq (st : LasedSummary) (α_k m : ℕ)
    {ω₁ ω₂ : SystemSample} (hprefix : epochPrefix m ω₁ = epochPrefix m ω₂) :
    singleEpisodeRun st α_k m ω₁ = singleEpisodeRun st α_k m ω₂ := by
  induction m with
  | zero => simp only [singleEpisodeRun_zero]
  | succ m ih =>
    have hpre_m : epochPrefix m ω₁ = epochPrefix m ω₂ := by
      ext i : 1
      simpa only [epochPrefix_apply] using congrArg (fun f ↦ f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) hprefix
    have hm_last := congrArg (fun f ↦ f ⟨m, Nat.lt_succ_self m⟩) hprefix
    simp only [epochPrefix_apply, Prod.mk.injEq] at hm_last
    rw [singleEpisodeRun_succ, singleEpisodeRun_succ, ih hpre_m, hm_last.1, hm_last.2]

private lemma epochPrefix_shiftSample_eq_of_add {n d : ℕ} {ω₁ ω₂ : SystemSample}
    (hpre : epochPrefix (n + d) ω₁ = epochPrefix (n + d) ω₂) :
    epochPrefix d (shiftSample n ω₁) = epochPrefix d (shiftSample n ω₂) := by
  ext i : 1
  have hi := congrArg (fun f ↦ f ⟨n + i.1, by omega⟩) hpre
  simp only [epochPrefix_apply] at hi
  simpa only [epochPrefix_apply, epochDelta_shiftSample, epochMark_shiftSample] using hi

private lemma lasedEpisodePair_prefix_invariant (μMin μMax : ℝ) (α : ℕ → ℕ) (k n : ℕ)
    {ω₁ ω₂ : SystemSample} (hpre : epochPrefix n ω₁ = epochPrefix n ω₂)
    (hle : episodeStartEpoch μMin μMax α k ω₁ ≤ (n : WithTop ℕ)) :
    lasedEpisodePair μMin μMax α k ω₁ = lasedEpisodePair μMin μMax α k ω₂ := by
  induction k generalizing n with
  | zero => simp only [lasedEpisodePair_zero]
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · change lasedEpisodePair μMin μMax α 1 ω₁ = lasedEpisodePair μMin μMax α 1 ω₂
      simp only [lasedEpisodePair_one]
    · have hle_k : episodeStartEpoch μMin μMax α k ω₁ ≤ (n : WithTop ℕ) :=
        (episodeStartEpoch_mono μMin μMax α k ω₁).trans hle
      have heq_k : lasedEpisodePair μMin μMax α k ω₁ = lasedEpisodePair μMin μMax α k ω₂ :=
        ih n hpre hle_k
      have hk_fin : episodeStartEpoch μMin μMax α k ω₁ ≠ ⊤ := by
        intro htop; rw [htop] at hle_k; exact WithTop.not_top_le_coe n hle_k
      obtain ⟨n_k, hn_k⟩ := WithTop.ne_top_iff_exists.mp hk_fin
      have hsucc_fin : episodeStartEpoch μMin μMax α (k + 1) ω₁ ≠ ⊤ := by
        intro htop; rw [htop] at hle; exact WithTop.not_top_le_coe n hle
      have hend_fin : singleEpisodeEndEpoch (lasedSummaryAt μMin μMax α k ω₁) (α k)
          (shiftSample n_k ω₁) ≠ ⊤ := by
        have h := ((episodeStartEpoch_add_one_ne_top_iff hk).mp hsucc_fin).2
        rwa [← hn_k, WithTop.untopD_coe] at h
      obtain ⟨d_k, hd_k⟩ := WithTop.ne_top_iff_exists.mp hend_fin
      have hn_sum : n_k + d_k ≤ n := by
        have h1 := episodeStartEpoch_succ_of_pos μMin μMax α hk ω₁
        rw [← hn_k] at h1; dsimp only at h1
        rw [← hd_k] at h1; dsimp only at h1
        have h2 : ((n_k + d_k : ℕ) : WithTop ℕ) ≤ (n : WithTop ℕ) := h1 ▸ hle
        exact WithTop.coe_le_coe.mp h2
      have hpre_sub : epochPrefix (n_k + d_k) ω₁ = epochPrefix (n_k + d_k) ω₂ := by
        ext i : 1
        have hi := congrArg (fun f ↦ f ⟨i.1, Nat.lt_of_lt_of_le i.2 hn_sum⟩) hpre
        simpa only [epochPrefix_apply] using hi
      have hsh_pre : epochPrefix d_k (shiftSample n_k ω₁) =
          epochPrefix d_k (shiftSample n_k ω₂) :=
        epochPrefix_shiftSample_eq_of_add hpre_sub
      set st := lasedSummaryAt μMin μMax α k ω₁
      have hrun_eq : ∀ j ≤ d_k,
          singleEpisodeRun st (α k) j (shiftSample n_k ω₁) =
            singleEpisodeRun st (α k) j (shiftSample n_k ω₂) := fun j hj ↦ by
        refine singleEpisodeRun_prefix_eq_of_eq st (α k) j ?_
        ext i : 1
        have hi := congrArg (fun f ↦ f ⟨i.1, Nat.lt_of_lt_of_le i.2 hj⟩) hsh_pre
        simpa only [epochPrefix_apply] using hi
      have hend_eq : singleEpisodeEndEpoch st (α k) (shiftSample n_k ω₂) =
          WithTop.some d_k := by
        have hd1 := singleEpisodeRun_phase_at_endEpoch hend_fin
        rw [← hd_k, WithTop.untopD_coe] at hd1
        have hle2 : singleEpisodeEndEpoch st (α k) (shiftSample n_k ω₂) ≤
            WithTop.some d_k := by
          rw [singleEpisodeEndEpoch_def]
          exact hittingAfter_le_of_mem (u := fun m ω ↦ (singleEpisodeRun st (α k) m ω).phase)
            (s := {SingleEpPhase.done}) (Nat.zero_le d_k)
            (Set.mem_singleton_iff.mpr (hrun_eq d_k le_rfl ▸ hd1))
        refine le_antisymm hle2 ?_
        by_contra hlt
        rw [not_le, singleEpisodeEndEpoch_def, hittingAfter_lt_iff] at hlt
        obtain ⟨j, ⟨_, hj_lt⟩, hj_done⟩ := hlt
        have hj_done1 : (singleEpisodeRun st (α k) j (shiftSample n_k ω₁)).phase = .done := by
          simpa only [hrun_eq j hj_lt.le] using Set.mem_singleton_iff.mp hj_done
        have hle1 : singleEpisodeEndEpoch st (α k) (shiftSample n_k ω₁) ≤
            WithTop.some j := by
          rw [singleEpisodeEndEpoch_def]
          exact hittingAfter_le_of_mem (u := fun m ω ↦ (singleEpisodeRun st (α k) m ω).phase)
            (s := {SingleEpPhase.done}) (Nat.zero_le j) (Set.mem_singleton_iff.mpr hj_done1)
        rw [← hd_k] at hle1
        have : d_k ≤ j := WithTop.coe_le_coe.mp hle1
        omega
      have hp1_1 : (lasedEpisodePair μMin μMax α k ω₁).1 = WithTop.some n_k :=
        (episodeStartEpoch_def _ _ _ _ _).symm.trans hn_k.symm
      have hp1_2 : (lasedEpisodePair μMin μMax α k ω₂).1 = WithTop.some n_k :=
        (congrArg Prod.fst heq_k).symm.trans hp1_1
      have hp2_1 : (lasedEpisodePair μMin μMax α k ω₁).2 = st :=
        (lasedSummaryAt_def _ _ _ _ _).symm
      have hp2_2 : (lasedEpisodePair μMin μMax α k ω₂).2 = st :=
        (congrArg Prod.snd heq_k).symm.trans hp2_1
      have hrun_d : singleEpisodeRun st (α k) d_k (shiftSample n_k ω₁) =
          singleEpisodeRun st (α k) d_k (shiftSample n_k ω₂) := hrun_eq d_k le_rfl
      have hdep : ∀ i, episodeDepartures st (α k) i (shiftSample n_k ω₁) =
          episodeDepartures st (α k) i (shiftSample n_k ω₂) := fun i ↦ by
        simp only [episodeDepartures_def, ← hd_k, hend_eq, WithTop.untopD_coe, hrun_d]
      have hbusy : ∀ i, episodeBusyTime st (α k) i (shiftSample n_k ω₁) =
          episodeBusyTime st (α k) i (shiftSample n_k ω₂) := fun i ↦ by
        simp only [episodeBusyTime_def, ← hd_k, hend_eq, WithTop.untopD_coe, hrun_d]
      rw [lasedEpisodePair_succ_of_pos μMin μMax α hk ω₁,
        lasedEpisodePair_succ_of_pos μMin μMax α hk ω₂, episodeStepPair_def, episodeStepPair_def,
        hp1_1, hp1_2, hp2_1, hp2_2]
      simp only [WithTop.coe_ne_top, ↓reduceIte, WithTop.untopD_coe, ← hd_k, hend_eq, hdep, hbusy]

private def padPrefix (n : ℕ) (w : Fin n → ℝ≥0 × EventMark) : SystemSample :=
  (fun m ↦ if h : m < n then (w ⟨m, h⟩).1 else 0,
   fun m ↦ if h : m < n then (w ⟨m, h⟩).2 else .arrival)

private lemma epochPrefix_padPrefix (n : ℕ) (w : Fin n → ℝ≥0 × EventMark) :
    epochPrefix n (padPrefix n w) = w := by
  ext i <;> simp [epochPrefix_apply, padPrefix, i.2]

private lemma measurable_padPrefix (n : ℕ) : Measurable (padPrefix n) := by
  refine (Measurable.of_eval fun m ↦ ?_).prodMk (Measurable.of_eval fun m ↦ ?_)
  · by_cases hm : m < n
    · simp only [hm, ↓reduceDIte]
      exact measurable_fst.comp (measurable_pi_apply (⟨m, hm⟩ : Fin n))
    · simp only [hm, ↓reduceDIte]; exact measurable_const
  · by_cases hm : m < n
    · simp only [hm, ↓reduceDIte]
      exact measurable_snd.comp (measurable_pi_apply (⟨m, hm⟩ : Fin n))
    · simp only [hm, ↓reduceDIte]; exact measurable_const

private lemma measurable_shiftSample_comp {X : Type*} [MeasurableSpace X]
    {τ : X → WithTop ℕ} (hτ : Measurable τ) {f : X → SystemSample} (hf : Measurable f) :
    Measurable fun x ↦ shiftSample ((τ x).untopD 0) (f x) := fun S hS ↦ by
  rw [show (fun x ↦ shiftSample ((τ x).untopD 0) (f x)) ⁻¹' S =
    ⋃ n : ℕ, {x | (τ x).untopD 0 = n} ∩ (fun x ↦ shiftSample n (f x)) ⁻¹' S by ext x; simp]
  exact MeasurableSet.iUnion fun n ↦
    (((measurable_of_countable (fun w : WithTop ℕ ↦ w.untopD 0)).comp hτ)
      (measurableSet_singleton n)).inter (((measurable_shiftSample n).comp hf) hS)

/-- Measurability of the multi-episode `(episodeStartEpoch, lasedSummaryAt)` state pair
`lasedEpisodePair μMin μMax α k` on `SystemSample`. -/
lemma measurable_lasedEpisodePair (μMin μMax : ℝ) (α : ℕ → ℕ) (k : ℕ) :
    Measurable (lasedEpisodePair μMin μMax α k) := by
  induction k with
  | zero =>
    rw [show lasedEpisodePair μMin μMax α 0 = fun _ ↦ (0, initLasedSummary μMin μMax) from
      funext (lasedEpisodePair_zero μMin μMax α)]
    exact measurable_const
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [show lasedEpisodePair μMin μMax α 1 = fun _ ↦ (0, initLasedSummary μMin μMax) from
        funext (lasedEpisodePair_one μMin μMax α)]
      exact measurable_const
    · rw [show lasedEpisodePair μMin μMax α (k + 1) =
          fun ω ↦ episodeStepPair μMin μMax α k (lasedEpisodePair μMin μMax α k ω) ω from
        funext (lasedEpisodePair_succ_of_pos μMin μMax α hk)]
      let P0 := (WithTop ℕ × LasedSummary) × SystemSample
      have hm_n : Measurable (fun p : P0 ↦ p.1.1) := measurable_fst.comp measurable_fst
      have hm_st : Measurable (fun p : P0 ↦ p.1.2) := measurable_snd.comp measurable_fst
      have hm_ω : Measurable (fun p : P0 ↦ p.2) := measurable_snd
      have hm_shift : Measurable fun p : P0 ↦ shiftSample (p.1.1.untopD 0) p.2 :=
        measurable_shiftSample_comp hm_n hm_ω
      have hm_arg : Measurable fun p : P0 ↦ (p.1.2, shiftSample (p.1.1.untopD 0) p.2) :=
        hm_st.prodMk hm_shift
      have hm_end := (measurable_singleEpisodeEndEpoch_uncurry (α k)).comp hm_arg
      have hm_dep1 := (measurable_episodeDepartures_uncurry (α k) .one).comp hm_arg
      have hm_dep2 := (measurable_episodeDepartures_uncurry (α k) .two).comp hm_arg
      have hm_b1 := (measurable_episodeBusyTime_uncurry (α k) .one).comp hm_arg
      have hm_b2 := (measurable_episodeBusyTime_uncurry (α k) .two).comp hm_arg
      have hm_top1 : MeasurableSet {p : P0 | p.1.1 = ⊤} := hm_n (measurableSet_singleton ⊤)
      have hm_top2 : MeasurableSet {p : P0 |
          singleEpisodeEndEpoch p.1.2 (α k) (shiftSample (p.1.1.untopD 0) p.2) = ⊤} :=
        hm_end (measurableSet_singleton ⊤)
      have hm_upd : Measurable fun p : P0 ↦ updateLasedSummary μMin μMax p.1.2
          (episodeDepartures p.1.2 (α k) .one (shiftSample (p.1.1.untopD 0) p.2))
          (episodeDepartures p.1.2 (α k) .two (shiftSample (p.1.1.untopD 0) p.2))
          (episodeBusyTime p.1.2 (α k) .one (shiftSample (p.1.1.untopD 0) p.2))
          (episodeBusyTime p.1.2 (α k) .two (shiftSample (p.1.1.untopD 0) p.2)) := by
        rw [measurable_into_lasedSummary_iff]
        have hn1 := (measurable_lasedSummary_N₁.comp hm_st).add hm_dep1
        have hn2 := (measurable_lasedSummary_N₂.comp hm_st).add hm_dep2
        have hs1 := (measurable_lasedSummary_S₁.comp hm_st).add hm_b1
        have hs2 := (measurable_lasedSummary_S₂.comp hm_st).add hm_b2
        have hmu1 := ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hn1).div hs1
        have hmu2 := ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hn2).div hs2
        have hrhat := hmu2.div hmu1
        have hrbar : Measurable fun p : P0 ↦ min (rMaxParam μMin μMax)
            (max (rMinParam μMin μMax) ((((p.1.2).N₂ + episodeDepartures p.1.2 (α k) .two
              (shiftSample (p.1.1.untopD 0) p.2) : ℕ) : ℝ) / ((p.1.2).S₂ + episodeBusyTime
              p.1.2 (α k) .two (shiftSample (p.1.1.untopD 0) p.2)) / ((((p.1.2).N₁ +
              episodeDepartures p.1.2 (α k) .one (shiftSample (p.1.1.untopD 0) p.2) : ℕ) : ℝ) /
              ((p.1.2).S₁ + episodeBusyTime p.1.2 (α k) .one
              (shiftSample (p.1.1.untopD 0) p.2))))) :=
          measurable_const.min (measurable_const.max hrhat)
        exact ⟨hn1, hn2, hs1, hs2, hmu1, hmu2, hrhat, hrbar⟩
      have hm_sum_epoch : Measurable fun p : P0 ↦
          ((p.1.1.untopD 0 + (singleEpisodeEndEpoch p.1.2 (α k)
            (shiftSample (p.1.1.untopD 0) p.2)).untopD 0 : ℕ) : WithTop ℕ) :=
        (measurable_of_countable (Nat.cast : ℕ → WithTop ℕ)).comp
          (((measurable_of_countable (fun w : WithTop ℕ ↦ w.untopD 0)).comp hm_n).add
            ((measurable_of_countable (fun w : WithTop ℕ ↦ w.untopD 0)).comp hm_end))
      have hstep_m : Measurable fun p : P0 ↦ episodeStepPair μMin μMax α k p.1 p.2 := by
        have h1 : Measurable fun p : P0 ↦ (episodeStepPair μMin μMax α k p.1 p.2).1 := by
          have heq1 : (fun p : P0 ↦ (episodeStepPair μMin μMax α k p.1 p.2).1) = fun p ↦
              if p.1.1 = ⊤ then (⊤ : WithTop ℕ)
              else if singleEpisodeEndEpoch p.1.2 (α k) (shiftSample (p.1.1.untopD 0) p.2) = ⊤
              then (⊤ : WithTop ℕ)
              else ((p.1.1.untopD 0 + (singleEpisodeEndEpoch p.1.2 (α k)
                (shiftSample (p.1.1.untopD 0) p.2)).untopD 0 : ℕ) : WithTop ℕ) := by
            ext p; rw [episodeStepPair_def]; dsimp only; split_ifs <;> rfl
          rw [heq1]
          exact Measurable.ite hm_top1 measurable_const
            (Measurable.ite hm_top2 measurable_const hm_sum_epoch)
        have h2 : Measurable fun p : P0 ↦ (episodeStepPair μMin μMax α k p.1 p.2).2 := by
          have heq2 : (fun p : P0 ↦ (episodeStepPair μMin μMax α k p.1 p.2).2) = fun p ↦
              if p.1.1 = ⊤ then p.1.2
              else if singleEpisodeEndEpoch p.1.2 (α k) (shiftSample (p.1.1.untopD 0) p.2) = ⊤
              then p.1.2
              else updateLasedSummary μMin μMax p.1.2
                (episodeDepartures p.1.2 (α k) .one (shiftSample (p.1.1.untopD 0) p.2))
                (episodeDepartures p.1.2 (α k) .two (shiftSample (p.1.1.untopD 0) p.2))
                (episodeBusyTime p.1.2 (α k) .one (shiftSample (p.1.1.untopD 0) p.2))
                (episodeBusyTime p.1.2 (α k) .two (shiftSample (p.1.1.untopD 0) p.2)) := by
            ext p; rw [episodeStepPair_def]; dsimp only; split_ifs <;> rfl
          rw [heq2]
          exact Measurable.ite hm_top1 hm_st (Measurable.ite hm_top2 hm_st hm_upd)
        exact h1.prodMk h2
      exact hstep_m.comp (ih.prodMk measurable_id)

/-- Measurability of the episode start epoch `episodeStartEpoch μMin μMax α k` on
`SystemSample`. -/
lemma measurable_episodeStartEpoch (μMin μMax : ℝ) (α : ℕ → ℕ) (k : ℕ) :
    Measurable (episodeStartEpoch μMin μMax α k) := by
  rw [show episodeStartEpoch μMin μMax α k = Prod.fst ∘ lasedEpisodePair μMin μMax α k from
    funext (episodeStartEpoch_def μMin μMax α k)]
  exact measurable_fst.comp (measurable_lasedEpisodePair μMin μMax α k)

/-- Measurability of the pre-episode summary `lasedSummaryAt μMin μMax α k` on `SystemSample`. -/
lemma measurable_lasedSummaryAt (μMin μMax : ℝ) (α : ℕ → ℕ) (k : ℕ) :
    Measurable (lasedSummaryAt μMin μMax α k) := by
  rw [show lasedSummaryAt μMin μMax α k = Prod.snd ∘ lasedEpisodePair μMin μMax α k from
    funext (lasedSummaryAt_def μMin μMax α k)]
  exact measurable_snd.comp (measurable_lasedEpisodePair μMin μMax α k)

/-- Measurability of the episode-shifted future sample
`ω ↦ shiftSample ((episodeStartEpoch μMin μMax α k ω).untopD 0) ω` on `SystemSample`. -/
lemma measurable_shiftSample_episodeStartEpoch (μMin μMax : ℝ) (α : ℕ → ℕ) (k : ℕ) :
    Measurable fun ω ↦ shiftSample ((episodeStartEpoch μMin μMax α k ω).untopD 0) ω :=
  measurable_shiftSample_comp (measurable_episodeStartEpoch μMin μMax α k) measurable_id

private lemma measurableSet_epochFiltration_of_prefix_invariant {n : ℕ} {E : Set SystemSample}
    (hE_m : MeasurableSet E)
    (hinv : ∀ ω₁ ω₂, epochPrefix n ω₁ = epochPrefix n ω₂ → (ω₁ ∈ E ↔ ω₂ ∈ E)) :
    MeasurableSet[epochFiltration n] E := by
  rw [epochFiltration_def]
  refine ⟨padPrefix n ⁻¹' E, measurable_padPrefix n hE_m, ?_⟩
  ext ω; simp only [Set.mem_preimage]
  exact hinv (padPrefix n (epochPrefix n ω)) ω (epochPrefix_padPrefix n (epochPrefix n ω))

private lemma iSup_epochFiltration_eq :
    (⨆ n : ℕ, epochFiltration n) = (inferInstance : MeasurableSpace SystemSample) := by
  refine le_antisymm (iSup_le epochFiltration.le) ?_
  have h1 : Measurable[⨆ n : ℕ, epochFiltration n] (Prod.fst : SystemSample → ℕ → ℝ≥0) := by
    rw [show (Prod.fst : SystemSample → ℕ → ℝ≥0) = fun ω n ↦ epochDelta n ω from
      funext fun ω ↦ funext fun n ↦ (epochDelta_apply n ω).symm]
    exact (@measurable_pi_iff SystemSample ℕ (fun _ ↦ ℝ≥0)
      (⨆ n : ℕ, epochFiltration n) _ _).mpr fun n ↦
        (measurable_epochDelta_epochFiltration n).mono (le_iSup epochFiltration (n + 1)) le_rfl
  have h2 : Measurable[⨆ n : ℕ, epochFiltration n] (Prod.snd : SystemSample → ℕ → EventMark) := by
    rw [show (Prod.snd : SystemSample → ℕ → EventMark) = fun ω n ↦ epochMark n ω from
      funext fun ω ↦ funext fun n ↦ (epochMark_apply n ω).symm]
    exact (@measurable_pi_iff SystemSample ℕ (fun _ ↦ EventMark)
      (⨆ n : ℕ, epochFiltration n) _ _).mpr fun n ↦
        (measurable_epochMark_epochFiltration n).mono (le_iSup epochFiltration (n + 1)) le_rfl
  have hid : Measurable[⨆ n : ℕ, epochFiltration n,
      (inferInstance : MeasurableSpace SystemSample)] id := h1.prodMk h2
  simpa only [MeasurableSpace.comap_id] using hid.comap_le

/-- For every $k \ge 0$, `episodeStartEpoch μMin μMax α k` is a stopping time with respect to
`epochFiltration`. -/
theorem isStoppingTime_episodeStartEpoch (μMin μMax : ℝ) (α : ℕ → ℕ) (k : ℕ) :
    IsStoppingTime epochFiltration (episodeStartEpoch μMin μMax α k) := fun n ↦ by
  refine measurableSet_epochFiltration_of_prefix_invariant ?_ fun ω₁ ω₂ hpre ↦ ?_
  · exact (measurable_episodeStartEpoch μMin μMax α k)
      (MeasurableSet.of_discrete (s := Set.Iic (n : WithTop ℕ)))
  · have himp : ∀ ωa ωb, epochPrefix n ωa = epochPrefix n ωb →
        episodeStartEpoch μMin μMax α k ωa ≤ (n : WithTop ℕ) →
        episodeStartEpoch μMin μMax α k ωb ≤ (n : WithTop ℕ) := fun ωa ωb h h1 ↦ by
      have heq := lasedEpisodePair_prefix_invariant μMin μMax α k n h h1
      simpa only [episodeStartEpoch_def, heq] using h1
    exact ⟨himp ω₁ ω₂ hpre, himp ω₂ ω₁ hpre.symm⟩

/-- The $\sigma$-algebra of all arrivals, departures, waiting times, and routing decisions prior to
episode $m + 1$ ($\mathcal{F}_m := \mathcal{G}_{\eta_{m+1}}$). -/
noncomputable def episodeFiltration (μMin μMax : ℝ) (α : ℕ → ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace SystemSample) where
  seq m := (isStoppingTime_episodeStartEpoch μMin μMax α (m + 1)).measurableSpace
  mono' _ _ hmn := (isStoppingTime_episodeStartEpoch μMin μMax α _).measurableSpace_mono
    (isStoppingTime_episodeStartEpoch μMin μMax α _)
    (fun ω ↦ episodeStartEpoch_mono' μMin μMax α ω (Nat.add_le_add_right hmn 1))
  le' m := (isStoppingTime_episodeStartEpoch μMin μMax α (m + 1)).measurableSpace_le

lemma episodeFiltration_def (μMin μMax : ℝ) (α : ℕ → ℕ) (m : ℕ) :
    episodeFiltration μMin μMax α m =
      (isStoppingTime_episodeStartEpoch μMin μMax α (m + 1)).measurableSpace := by rfl

/-- For every $k \ge 1$, the start epoch finiteness event `{episodeStartEpoch ... k ≠ ⊤}` is
$\mathcal{F}_{k-1}$-measurable. -/
lemma measurableSet_episodeStartEpoch_ne_top_episodeFiltration (μMin μMax : ℝ) (α : ℕ → ℕ)
    {k : ℕ} (hk : 1 ≤ k) :
    MeasurableSet[episodeFiltration μMin μMax α (k - 1)]
      {ω | episodeStartEpoch μMin μMax α k ω ≠ ⊤} := by
  have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk
  rw [episodeFiltration_def]
  rw [show {ω | episodeStartEpoch μMin μMax α k ω ≠ ⊤} =
      ⋃ n : ℕ, {ω | episodeStartEpoch μMin μMax α k ω = WithTop.some n} by
    ext ω; simp only [mem_ofPred_eq, mem_iUnion]
    exact WithTop.ne_top_iff_exists.trans (exists_congr fun _ ↦ eq_comm)]
  rw [hk_eq]
  exact MeasurableSet.iUnion fun n ↦
    (isStoppingTime_episodeStartEpoch μMin μMax α k).measurableSet_eq_of_countable' n

/-- For every $k \ge 1$, the pre-episode summary `lasedSummaryAt μMin μMax α k` is
$\mathcal{F}_{k-1}$-measurable. -/
theorem measurable_lasedSummaryAt_episodeFiltration (μMin μMax : ℝ) (α : ℕ → ℕ)
    {k : ℕ} (hk : 1 ≤ k) :
    Measurable[episodeFiltration μMin μMax α (k - 1)] (lasedSummaryAt μMin μMax α k) := by
  have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk
  rw [episodeFiltration_def, hk_eq]
  intro S hS
  rw [IsStoppingTime.measurableSet, iSup_epochFiltration_eq]
  refine ⟨(measurable_lasedSummaryAt μMin μMax α k) hS, fun n ↦ ?_⟩
  refine measurableSet_epochFiltration_of_prefix_invariant ?_ fun ω₁ ω₂ hpre ↦ ?_
  · exact ((measurable_lasedSummaryAt μMin μMax α k) hS).inter
      ((measurable_episodeStartEpoch μMin μMax α k)
        (MeasurableSet.of_discrete (s := Set.Iic (n : WithTop ℕ))))
  · have himp : ∀ ωa ωb, epochPrefix n ωa = epochPrefix n ωb →
        ωa ∈ lasedSummaryAt μMin μMax α k ⁻¹' S ∩
          {ω | episodeStartEpoch μMin μMax α k ω ≤ (n : WithTop ℕ)} →
        ωb ∈ lasedSummaryAt μMin μMax α k ⁻¹' S ∩
          {ω | episodeStartEpoch μMin μMax α k ω ≤ (n : WithTop ℕ)} :=
      fun ωa ωb h ⟨hS1, hle1⟩ ↦ by
        have heq := lasedEpisodePair_prefix_invariant μMin μMax α k n h hle1
        simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, lasedSummaryAt_def,
          episodeStartEpoch_def] at hS1 hle1 ⊢
        rw [← heq]; exact ⟨hS1, hle1⟩
    exact ⟨himp ω₁ ω₂ hpre, himp ω₂ ω₁ hpre.symm⟩

/-! ### 3. Almost sure finiteness and regenerative conditional expectation -/

private lemma ae_tendsto_epochArrivals_atTop {lam μ₁ μ₂ : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (N : ℕ) :
    ∀ᵐ ω ∂(systemMeasure lam μ₁ μ₂), ∃ m : ℕ, N ≤ epochArrivals m ω := by
  let P := systemMeasure lam μ₁ μ₂
  induction N with
  | zero => exact Eventually.of_forall fun _ ↦ ⟨0, Nat.zero_le _⟩
  | succ N ih =>
    let τ : SystemSample → WithTop ℕ := hittingAfter epochArrivals (Set.Ici N) 0
    have hτ : IsStoppingTime epochFiltration τ :=
      Adapted.isStoppingTime_hittingAfter measurable_epochArrivals_epochFiltration .of_discrete
    have hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤ := by
      filter_upwards [ih] with ω ⟨m, hm⟩
      exact ne_of_lt ((hittingAfter_le_of_mem (u := epochArrivals) (s := Set.Ici N)
        (Nat.zero_le m) hm).trans_lt (WithTop.coe_lt_top m))
    have hmp := measurePreserving_stoppedShiftSample hlam hμ₁ hμ₂ hτ hτ_fin
    have hsh : ∀ᵐ ω ∂P, sedFirstArrivalEpoch (shiftSample ((τ ω).untopD 0) ω) ≠ ⊤ :=
      hmp.quasiMeasurePreserving.ae (ae_sedFirstArrivalEpoch_ne_top hlam hμ₁ hμ₂)
    filter_upwards [hτ_fin, hsh] with ω hω_τ hω_sh
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hω_τ
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hω_sh
    have hm_mem : N ≤ epochArrivals m ω := by
      have hmem := hittingAfter_mem_set_of_ne_top (u := epochArrivals) (s := Set.Ici N)
        (n := 0) hω_τ
      have ha_eq : (hittingAfter epochArrivals (Set.Ici N) 0 ω).untopA = m := by
        change (τ ω).untopA = m; rw [← hm]; rfl
      rwa [ha_eq] at hmem
    have ha_mark : epochMark a (shiftSample ((τ ω).untopD 0) ω) = .arrival := by
      have hmem := hittingAfter_mem_set_of_ne_top (u := epochMark) (s := {EventMark.arrival})
        (n := 0) (by rw [← sedFirstArrivalEpoch_apply]; exact hω_sh)
      have ha_eq : (hittingAfter epochMark {EventMark.arrival} 0
          (shiftSample ((τ ω).untopD 0) ω)).untopA = a := by
        rw [← sedFirstArrivalEpoch_apply, ← ha]; rfl
      rw [ha_eq] at hmem; exact Set.mem_singleton_iff.mp hmem
    rw [← hm, WithTop.untopD_coe, epochMark_shiftSample] at ha_mark
    refine ⟨m + a + 1, ?_⟩
    rw [Nat.add_assoc m a 1, epochArrivals_add, epochArrivals_succ, epochMark_shiftSample,
      ha_mark]
    simp only [↓reduceIte]
    omega

private lemma ae_singleEpisodeEndEpoch_ne_top {lam μ₁ μ₂ : ℝ}
    (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hfin : ∀ r > 0, ∀ q : ℕ × ℕ,
      ∀ᵐ ω ∂(systemMeasure lam μ₁ μ₂), sedEpochEntrance r q {(0, 0)} ω ≠ ⊤)
    (st : LasedSummary) (hr : 0 < st.rBar) (a : ℕ) :
    ∀ᵐ ω ∂(systemMeasure lam μ₁ μ₂), singleEpisodeEndEpoch st a ω ≠ ⊤ := by
  let P := systemMeasure lam μ₁ μ₂
  have hind_null : ∀ (m₀ : ℕ) (A : Set SystemSample) (q : ℕ × ℕ),
      MeasurableSet[epochFiltration m₀] A →
      P (A ∩ shiftSample m₀ ⁻¹' {ω' | sedEpochEntrance st.rBar q {(0, 0)} ω' = ⊤}) = 0 :=
    fun m₀ A q hA_m ↦ by
      let B : Set SystemSample := {ω' | sedEpochEntrance st.rBar q {(0, 0)} ω' = ⊤}
      have hB_m : MeasurableSet B :=
        (isStoppingTime_sedEpochEntrance st.rBar q {(0, 0)}).measurableSet_eq_top
      have hind := (Indep_iff _ _ P).mp (indep_epochFiltration_shiftSample hlam hμ₁ hμ₂ m₀)
        A (shiftSample m₀ ⁻¹' B) hA_m ⟨B, hB_m, rfl⟩
      have hPB : P B = 0 := by simpa [B, P] using ae_iff.mp (hfin st.rBar hr q)
      have hPB' : P (shiftSample m₀ ⁻¹' B) = 0 := by
        rw [← Measure.map_apply (measurable_shiftSample m₀) hB_m,
          (measurePreserving_shiftSample hlam hμ₁ hμ₂ m₀).map_eq, hPB]
      rw [hind, hPB', mul_zero]
  by_cases hfor : min st.N₁ st.N₂ < a
  · let e₁ := max (a - st.N₁) 1; let e₂ := max (a - st.N₂) 1
    have harr_fin : ∀ᵐ ω ∂P, forcedExplEndEpoch st a ω ≠ ⊤ := by
      filter_upwards [ae_tendsto_epochArrivals_atTop hlam hμ₁ hμ₂ (e₁ + e₂)] with ω ⟨m, hm⟩
      rw [forcedExplEndEpoch_def]
      exact ne_of_lt ((hittingAfter_le_of_mem (u := epochArrivals) (s := Set.Ici (e₁ + e₂))
        (Nat.zero_le m) hm).trans_lt (WithTop.coe_lt_top m))
    have h_m0_q : ∀ (m₀ : ℕ) (q : ℕ × ℕ),
        P {ω | forcedExplEndEpoch st a ω = (m₀ : WithTop ℕ) ∧
          (singleEpisodeRun st a m₀ ω).q = q ∧ singleEpisodeEndEpoch st a ω = ⊤} = 0 := by
      intro m₀ q
      let A : Set SystemSample :=
        {ω | forcedExplEndEpoch st a ω = (m₀ : WithTop ℕ) ∧ (singleEpisodeRun st a m₀ ω).q = q}
      have hA_m : MeasurableSet[epochFiltration m₀] A :=
        ((isStoppingTime_forcedExplEndEpoch st a).measurableSet_eq_of_countable m₀).inter
          ((measurable_fst.comp (measurable_snd.comp
            (adapted_singleEpisodeRun_discrete st a m₀))) (measurableSet_singleton q))
      have hsub : {ω | forcedExplEndEpoch st a ω = (m₀ : WithTop ℕ) ∧
          (singleEpisodeRun st a m₀ ω).q = q ∧ singleEpisodeEndEpoch st a ω = ⊤} ⊆
          A ∩ shiftSample m₀ ⁻¹' {ω' | sedEpochEntrance st.rBar q {(0, 0)} ω' = ⊤} := by
        intro ω ⟨hm₀, hq, hend⟩
        refine ⟨⟨hm₀, hq⟩, ?_⟩
        have hdec := (singleEpisodeRun_of_forcedExploration hfor ω).2 m₀ hm₀
        rw [hq] at hdec
        have htop_exp : hittingAfter (exploitChain st.rBar q) {(0, 0)} 0
            (shiftSample m₀ ω) = ⊤ := by
          have heq := hdec.2.2.2.2.2.2
          rw [hend] at heq
          cases hc : hittingAfter (exploitChain st.rBar q) {(0, 0)} 0 (shiftSample m₀ ω) with
          | top => rfl
          | coe u => rw [hc] at heq; exact absurd heq.symm WithTop.coe_ne_top
        have hch : sedEpochChain st.rBar q = exploitChain st.rBar q := by
          ext n ω' : 2; exact (exploitChain_eq_sedEpochChain st.rBar q n ω').symm
        simpa [sedEpochEntrance_apply, hch] using htop_exp
      exact measure_mono_null hsub (hind_null m₀ A q hA_m)
    rw [ae_iff]; simp_rw [not_not]
    have hsub : {ω | singleEpisodeEndEpoch st a ω = ⊤} ⊆
        {ω | forcedExplEndEpoch st a ω = ⊤} ∪
          ⋃ (m₀ : ℕ) (q : ℕ × ℕ),
            {ω | forcedExplEndEpoch st a ω = (m₀ : WithTop ℕ) ∧
              (singleEpisodeRun st a m₀ ω).q = q ∧ singleEpisodeEndEpoch st a ω = ⊤} := by
      intro ω hω
      by_cases htop : forcedExplEndEpoch st a ω = ⊤
      · exact Or.inl htop
      · obtain ⟨m₀, hm₀⟩ := WithTop.ne_top_iff_exists.mp htop
        exact Or.inr (mem_iUnion.mpr ⟨m₀, mem_iUnion.mpr
          ⟨(singleEpisodeRun st a m₀ ω).q, ⟨hm₀.symm, rfl, hω⟩⟩⟩)
    refine measure_mono_null hsub (measure_union_null (by
      have h := ae_iff.mp harr_fin; simpa [P] using h) ?_)
    exact measure_iUnion_null fun m₀ ↦ measure_iUnion_null fun q ↦ h_m0_q m₀ q
  · have hle : a ≤ min st.N₁ st.N₂ := not_lt.mp hfor
    have harr_fin : ∀ᵐ ω ∂P, sedFirstArrivalEpoch ω ≠ ⊤ :=
      ae_sedFirstArrivalEpoch_ne_top hlam hμ₁ hμ₂
    let q₁ := routeArrival (sedDecision st.rBar (0, 0)) (0, 0)
    have h_m0 : ∀ m₀ : ℕ,
        P {ω | sedFirstArrivalEpoch ω = (m₀ : WithTop ℕ) ∧
          singleEpisodeEndEpoch st a ω = ⊤} = 0 := fun m₀ ↦ by
      let A : Set SystemSample := {ω | sedFirstArrivalEpoch ω + 1 = WithTop.some (m₀ + 1)}
      have hA_m : MeasurableSet[epochFiltration (m₀ + 1)] A :=
        isStoppingTime_sedFirstArrivalEpoch_add_one.measurableSet_eq_of_countable (m₀ + 1)
      have hsub : {ω | sedFirstArrivalEpoch ω = (m₀ : WithTop ℕ) ∧
          singleEpisodeEndEpoch st a ω = ⊤} ⊆
          A ∩ shiftSample (m₀ + 1) ⁻¹' {ω' | sedEpochEntrance st.rBar q₁ {(0, 0)} ω' = ⊤} := by
        intro ω ⟨hm₀, hend⟩
        refine ⟨?_, ?_⟩
        · simp only [A, mem_ofPred_eq, hm₀, ENat.some_eq_natCast, Nat.cast_add, Nat.cast_one]
        · have hm₀' : hittingAfter epochMark {EventMark.arrival} 0 ω = (m₀ : WithTop ℕ) := by
            simpa only [sedFirstArrivalEpoch_apply] using hm₀
          have hdec := (singleEpisodeRun_after_firstArrival_of_exploitOnly hle ω).2 m₀ hm₀'
          have heq := hdec.2.2
          rw [hend] at heq
          have htop_exp : hittingAfter (exploitChain st.rBar q₁) {(0, 0)} 0
              (shiftSample (m₀ + 1) ω) = ⊤ := by
            cases hc : hittingAfter (exploitChain st.rBar q₁) {(0, 0)} 0
                (shiftSample (m₀ + 1) ω) with
            | top => rfl
            | coe u => rw [hc] at heq; exact absurd heq.symm WithTop.coe_ne_top
          have hch : sedEpochChain st.rBar q₁ = exploitChain st.rBar q₁ := by
            ext n ω' : 2; exact (exploitChain_eq_sedEpochChain st.rBar q₁ n ω').symm
          simpa [sedEpochEntrance_apply, hch, q₁] using htop_exp
      exact measure_mono_null hsub (hind_null (m₀ + 1) A q₁ hA_m)
    rw [ae_iff]; simp_rw [not_not]
    have hsub : {ω | singleEpisodeEndEpoch st a ω = ⊤} ⊆
        {ω | sedFirstArrivalEpoch ω = ⊤} ∪
          ⋃ m₀ : ℕ, {ω | sedFirstArrivalEpoch ω = (m₀ : WithTop ℕ) ∧
            singleEpisodeEndEpoch st a ω = ⊤} := by
      intro ω hω
      by_cases htop : sedFirstArrivalEpoch ω = ⊤
      · exact Or.inl htop
      · obtain ⟨m₀, hm₀⟩ := WithTop.ne_top_iff_exists.mp htop
        exact Or.inr (mem_iUnion.mpr ⟨m₀, hm₀.symm, hω⟩)
    refine measure_mono_null hsub (measure_union_null (by
      have h := ae_iff.mp harr_fin; simpa [P] using h) ?_)
    exact measure_iUnion_null h_m0

/-- Under $0 < \lambda$, $0 < \mu_{\min} < \mu_{\max}$, and finite return to $(0, 0)$ for every
`sedEpochEntrance r q {(0, 0)}` ($r > 0$), every episode start epoch $H_k^{\mathrm{ep}}$ is finite
almost surely under `systemMeasure lam μ₁ μ₂`. -/
theorem ae_episodeStartEpoch_ne_top_of_sedEpochEntrance {lam μ₁ μ₂ μMin μMax : ℝ}
    (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hMin : 0 < μMin) (hMinMax : μMin < μMax)
    (α : ℕ → ℕ)
    (hfin : ∀ r > 0, ∀ q : ℕ × ℕ,
      ∀ᵐ ω ∂(systemMeasure lam μ₁ μ₂), sedEpochEntrance r q {(0, 0)} ω ≠ ⊤) :
    ∀ k ≥ 1, ∀ᵐ ω ∂(systemMeasure lam μ₁ μ₂), episodeStartEpoch μMin μMax α k ω ≠ ⊤ := by
  let P := systemMeasure lam μ₁ μ₂
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · exact Eventually.of_forall fun ω ↦ by simp
    · have ih_k := ih hk1
      let τ := episodeStartEpoch μMin μMax α k
      have hτ := isStoppingTime_episodeStartEpoch μMin μMax α k
      let Z := lasedSummaryAt μMin μMax α k
      have hZ : Measurable[hτ.measurableSpace] Z := by
        have hm := measurable_lasedSummaryAt_episodeFiltration μMin μMax α hk1
        rwa [episodeFiltration_def, Nat.sub_add_cancel hk1] at hm
      let E_bad : Set (LasedSummary × SystemSample) :=
        {p | singleEpisodeEndEpoch p.1 (α k) p.2 = ⊤}
      have hE_m : MeasurableSet E_bad :=
        (measurable_singleEpisodeEndEpoch_uncurry (α k)) (measurableSet_singleton ⊤)
      let F : LasedSummary × SystemSample → ℝ := E_bad.indicator (fun _ ↦ 1)
      have hF_m : StronglyMeasurable F :=
        (measurable_const.indicator hE_m).stronglyMeasurable
      have hF_bdd : ∀ p, |F p| ≤ 1 := fun p ↦ by
        dsimp only [F, Set.indicator]; split_ifs <;> norm_num
      have hce := condExp_stoppedShiftSample_ae_eq_integral_of_bound
        hlam hμ₁ hμ₂ hτ ih_k hZ hF_m hF_bdd
      have hzero_int : ∀ ω, ∫ ω', F (Z ω, ω') ∂P = 0 := fun ω ↦ by
        have hpos_r : 0 < (Z ω).rBar := by
          rw [← lasedRBar_def μMin μMax α k ω]
          exact lasedRBar_pos hMin hMinMax α k ω
        have hnull : P {ω' | singleEpisodeEndEpoch (Z ω) (α k) ω' = ⊤} = 0 := by
          have h := ae_iff.mp (ae_singleEpisodeEndEpoch_ne_top hlam hμ₁ hμ₂ hfin (Z ω) hpos_r (α k))
          simpa [P] using h
        have heq : (fun ω' ↦ F (Z ω, ω')) =
            ({ω' | singleEpisodeEndEpoch (Z ω) (α k) ω' = ⊤}).indicator (fun _ ↦ (1 : ℝ)) := by
          ext ω'; simp [F, E_bad, Set.indicator]
        have hm_slice : MeasurableSet {ω' | singleEpisodeEndEpoch (Z ω) (α k) ω' = ⊤} :=
          ((measurable_singleEpisodeEndEpoch_uncurry (α k)).comp
            (measurable_const.prodMk measurable_id)) (measurableSet_singleton ⊤)
        rw [heq, integral_indicator_const (1 : ℝ) hm_slice, measureReal_def, hnull,
          ENNReal.toReal_zero, zero_smul]
      have hint_F : Integrable (fun ω ↦ F (Z ω, shiftSample ((τ ω).untopD 0) ω)) P :=
        Integrable.of_bound
          (hF_m.comp_measurable ((hZ.mono hτ.measurableSpace_le le_rfl).prodMk
            (measurable_shiftSample_episodeStartEpoch μMin μMax α k))).aestronglyMeasurable 1
          (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hF_bdd _)
      have hset_int := setIntegral_condExp hτ.measurableSpace_le hint_F MeasurableSet.univ
      have hce_zero : ∫ ω, F (Z ω, shiftSample ((τ ω).untopD 0) ω) ∂P = 0 := by
        rw [← setIntegral_univ, ← hset_int, setIntegral_congr_ae MeasurableSet.univ
          (hce.mono fun ω hω _ ↦ hω.trans (hzero_int ω))]
        simp
      have heq_ind : (fun ω ↦ F (Z ω, shiftSample ((τ ω).untopD 0) ω)) =
          {ω | singleEpisodeEndEpoch (Z ω) (α k)
            (shiftSample ((τ ω).untopD 0) ω) = ⊤}.indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; simp [F, E_bad, Set.indicator]
      have hbad_m : MeasurableSet {ω | singleEpisodeEndEpoch (Z ω) (α k)
          (shiftSample ((τ ω).untopD 0) ω) = ⊤} :=
        ((hZ.mono hτ.measurableSpace_le le_rfl).prodMk
          (measurable_shiftSample_episodeStartEpoch μMin μMax α k)) hE_m
      rw [heq_ind, integral_indicator_const (1 : ℝ) hbad_m, smul_eq_mul, mul_one, measureReal_def,
        ENNReal.toReal_eq_zero_iff] at hce_zero
      have hbad_ae : ∀ᵐ ω ∂P, singleEpisodeEndEpoch (Z ω) (α k)
          (shiftSample ((τ ω).untopD 0) ω) ≠ ⊤ := by
        rw [ae_iff]; simpa using hce_zero.resolve_right (measure_ne_top P _)
      filter_upwards [ih_k, hbad_ae] with ω h1 h2
      exact (episodeStartEpoch_add_one_ne_top_iff hk1).mpr ⟨h1, h2⟩

/-- **Regenerative Conditional Expectation Bridge**: for any bounded jointly measurable
single-episode observable $g : \mathrm{LasedSummary} \times \Omega \to \mathbb{R}$, conditioning
on $\mathcal{F}_{k-1}$ freezes the pre-episode summary `lasedSummaryAt ... k` and integrates out
the future shifted sample under `systemMeasure lam μ₁ μ₂`. -/
theorem condExp_singleEpisode_eq_integral {lam μ₁ μ₂ μMin μMax : ℝ}
    (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (α : ℕ → ℕ) {k : ℕ} (hk : 1 ≤ k)
    (hfin : ∀ᵐ ω ∂(systemMeasure lam μ₁ μ₂), episodeStartEpoch μMin μMax α k ω ≠ ⊤)
    {g : LasedSummary × SystemSample → ℝ} (hg : StronglyMeasurable g)
    {B : ℝ} (hbdd : ∀ p, |g p| ≤ B) :
    (systemMeasure lam μ₁ μ₂)[fun ω ↦
        if episodeStartEpoch μMin μMax α k ω ≠ ⊤ then
          g (lasedSummaryAt μMin μMax α k ω,
            shiftSample ((episodeStartEpoch μMin μMax α k ω).untopD 0) ω)
        else 0 | episodeFiltration μMin μMax α (k - 1)]
      =ᵐ[systemMeasure lam μ₁ μ₂]
    fun ω ↦ if episodeStartEpoch μMin μMax α k ω ≠ ⊤ then
      ∫ ω', g (lasedSummaryAt μMin μMax α k ω, ω') ∂(systemMeasure lam μ₁ μ₂)
    else 0 := by
  let P := systemMeasure lam μ₁ μ₂
  let τ := episodeStartEpoch μMin μMax α k
  have hτ := isStoppingTime_episodeStartEpoch μMin μMax α k
  let Z := lasedSummaryAt μMin μMax α k
  have hZ : Measurable[hτ.measurableSpace] Z := by
    have hm := measurable_lasedSummaryAt_episodeFiltration μMin μMax α hk
    rwa [episodeFiltration_def, Nat.sub_add_cancel hk] at hm
  rw [show episodeFiltration μMin μMax α (k - 1) = hτ.measurableSpace by
    rw [episodeFiltration_def, Nat.sub_add_cancel hk]]
  refine (condExp_congr_ae (hfin.mono fun _ hω ↦
    ite_eq_left_iff.mpr fun hn ↦ absurd hω hn)).trans
    ((condExp_stoppedShiftSample_ae_eq_integral_of_bound
      hlam hμ₁ hμ₂ hτ hfin hZ hg hbdd).trans
      (hfin.mono fun _ hω ↦ (ite_eq_left_iff.mpr fun hn ↦ absurd hω hn).symm))

end Papers.arxiv_2609_06881
end
