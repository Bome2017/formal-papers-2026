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

public import Papers.arxiv_2609_06881.LASEDFiltration

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# LASED Regret Decomposition, Trajectory Equivalence, and Event Measurability

Defines per-episode and cumulative $\mathrm{LASED}$ routing regret against $\mathrm{SED}(r)$,
the continuous-time $\mathrm{LASED}$ queue trajectory $Q(t)$, and the exploration,
misestimation, and within-episode overflow events from `arXiv:2609.06881v1`. Proves the
continuous-time equivalence for the overflow event, measurability of the episodic regret and bad
events, the pathwise regret decomposition `\eqref{eq:regret_split}`, and the Cauchy--Schwarz
expected regret decomposition `\eqref{eq:E_regret_split}`, verified under standard Lean axioms.

## Main declarations

`episodeRegret`, `lasedRegret`, `lasedQueueProcess`, `explrEvent`, `misEvent`, `ovfEvent`,
`ovfEvent_iff_continuous_queue`, `measurable_episodeArrivals`, `measurable_episodeRegret`,
`measurableSet_explrEvent`, `measurableSet_misEvent`, `measurableSet_ovfEvent`,
`lasedRegret_le_sum_events`, `integral_lasedRegret_le`.

## Source correspondence

* `\label{eq:regret_split}`, `\label{eq:E_regret_split}` (`RegretBound.tex`, `ProofOutline.tex`):
  `episodeRegret`, `lasedRegret`, `lasedQueueProcess`, `explrEvent`, `misEvent`, `ovfEvent`,
  `ovfEvent_iff_continuous_queue`, `lasedRegret_le_sum_events`, `integral_lasedRegret_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_06881

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Regret, continuous queue process, and good/bad episode events -/

/-- Number of customer arrivals during episode $k \ge 1$ whose $\mathrm{LASED}$ routing decision
lies outside the $\mathrm{SED}(r)$ optimal decision set $\mathcal{D}_{\mathrm{SED}(r)}(q)$. -/
noncomputable def episodeRegret (μMin μMax : ℝ) (α : ℕ → ℕ) (r : ℝ) (k : ℕ)
    (ω : SystemSample) : ℕ := by
  classical
  exact if episodeStartEpoch μMin μMax α (k + 1) ω = ⊤ then 0
  else
    let st := lasedSummaryAt μMin μMax α k ω
    let ω' := shiftSample ((episodeStartEpoch μMin μMax α k ω).untopD 0) ω
    let M := (singleEpisodeEndEpoch st (α k) ω').untopD 0
    ∑ m ∈ Finset.range M,
      match (singleEpisodeRun st (α k) m ω').phase with
      | .done => 0
      | .active ph =>
        if epochMark m ω' = EventMark.arrival ∧
            phaseDecision st.rBar ph (singleEpisodeRun st (α k) m ω').q ∉
              sedOptimalSet r (singleEpisodeRun st (α k) m ω').q
        then 1 else 0

/-- Cumulative regret $R_r^{\mathrm{LASED}}(n)$ of $\mathrm{LASED}$ against $\mathrm{SED}(r)$
over the first $n$ episodes $k \in \{1, \dots, n\}$. -/
noncomputable def lasedRegret (μMin μMax : ℝ) (α : ℕ → ℕ) (r : ℝ) (n : ℕ)
    (ω : SystemSample) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, episodeRegret μMin μMax α r k ω

lemma lasedRegret_def (μMin μMax : ℝ) (α : ℕ → ℕ) (r : ℝ) (n : ℕ) (ω : SystemSample) :
    lasedRegret μMin μMax α r n ω =
      ∑ k ∈ Finset.Icc 1 n, episodeRegret μMin μMax α r k ω := by rfl

/-- Continuous-time queue-length trajectory $Q(t)$ of $\mathrm{LASED}$ on non-explosive paths,
evaluating `singleEpisodeRun` at the active episode $k$ containing $t \in [H_k, H_{k+1})$. -/
noncomputable def lasedQueueProcess (μMin μMax : ℝ) (α : ℕ → ℕ) (t : ℝ≥0)
    (ω : SystemSample) : ℕ × ℕ := by
  classical
  exact if h : ∃ k ≥ 1, episodeStartEpoch μMin μMax α k ω ≠ ⊤ ∧
      episodeStartEpoch μMin μMax α (k + 1) ω ≠ ⊤ ∧
      epochTime ((episodeStartEpoch μMin μMax α k ω).untopD 0) ω ≤ t ∧
      t < epochTime ((episodeStartEpoch μMin μMax α (k + 1) ω).untopD 0) ω then
    let k := Nat.find h
    let n_k := (episodeStartEpoch μMin μMax α k ω).untopD 0
    (singleEpisodeRun (lasedSummaryAt μMin μMax α k ω) (α k)
      (epochCount t ω - n_k) (shiftSample n_k ω)).q
  else (0, 0)

/-- Exploration event $\mathcal{E}_{\mathrm{explr}}^{(k)} = \{N_1^{(k)} \wedge N_2^{(k)} <
\alpha(k)\}$. -/
def explrEvent (μMin μMax : ℝ) (α : ℕ → ℕ) (k : ℕ) : Set SystemSample :=
  {ω | min (lasedCumDepartures μMin μMax α k .one ω)
    (lasedCumDepartures μMin μMax α k .two ω) < α k}

lemma explrEvent_def (μMin μMax : ℝ) (α : ℕ → ℕ) (k : ℕ) :
    explrEvent μMin μMax α k =
      {ω | min (lasedCumDepartures μMin μMax α k .one ω)
        (lasedCumDepartures μMin μMax α k .two ω) < α k} := by rfl

/-- Misestimation event $\mathcal{E}_{\mathrm{est}}^{(k)} = \{\hat{r}_k \notin
[r_{\min}, r_{\max}]\} \cup \{|\hat{r}_k - r^*| \ge u_{r^*}(m(k))\}$. -/
def misEvent (μMin μMax μ₁ μ₂ c₁ : ℝ) (α : ℕ → ℕ) (k : ℕ) : Set SystemSample :=
  {ω | lasedRHat μMin μMax α k ω ∉ Set.Icc (rMinParam μMin μMax) (rMaxParam μMin μMax)} ∪
  {ω | uVal (rStar μ₁ μ₂) (safetyRadius c₁ k) ≤ |lasedRHat μMin μMax α k ω - rStar μ₁ μ₂|}

lemma misEvent_def (μMin μMax μ₁ μ₂ c₁ : ℝ) (α : ℕ → ℕ) (k : ℕ) :
    misEvent μMin μMax μ₁ μ₂ c₁ α k =
      {ω | lasedRHat μMin μMax α k ω ∉ Set.Icc (rMinParam μMin μMax) (rMaxParam μMin μMax)} ∪
      {ω | uVal (rStar μ₁ μ₂) (safetyRadius c₁ k) ≤
        |lasedRHat μMin μMax α k ω - rStar μ₁ μ₂|} := by rfl

/-- Within-episode overflow event $\mathcal{E}_{\mathrm{ovf}}^{(k)}$ that some server queue
exceeds $m(k)$ during episode $k$. -/
def ovfEvent (μMin μMax c₁ : ℝ) (α : ℕ → ℕ) (k : ℕ) : Set SystemSample :=
  {ω | ∃ m : ℕ, (m : WithTop ℕ) ≤ singleEpisodeEndEpoch (lasedSummaryAt μMin μMax α k ω) (α k)
      (shiftSample ((episodeStartEpoch μMin μMax α k ω).untopD 0) ω) ∧
    safetyRadius c₁ k < max
      (singleEpisodeRun (lasedSummaryAt μMin μMax α k ω) (α k) m
        (shiftSample ((episodeStartEpoch μMin μMax α k ω).untopD 0) ω)).q.1
      (singleEpisodeRun (lasedSummaryAt μMin μMax α k ω) (α k) m
        (shiftSample ((episodeStartEpoch μMin μMax α k ω).untopD 0) ω)).q.2}

lemma ovfEvent_def (μMin μMax c₁ : ℝ) (α : ℕ → ℕ) (k : ℕ) :
    ovfEvent μMin μMax c₁ α k =
      {ω | ∃ m : ℕ, (m : WithTop ℕ) ≤ singleEpisodeEndEpoch (lasedSummaryAt μMin μMax α k ω)
          (α k) (shiftSample ((episodeStartEpoch μMin μMax α k ω).untopD 0) ω) ∧
        safetyRadius c₁ k < max
          (singleEpisodeRun (lasedSummaryAt μMin μMax α k ω) (α k) m
            (shiftSample ((episodeStartEpoch μMin μMax α k ω).untopD 0) ω)).q.1
          (singleEpisodeRun (lasedSummaryAt μMin μMax α k ω) (α k) m
            (shiftSample ((episodeStartEpoch μMin μMax α k ω).untopD 0) ω)).q.2} := by rfl

/-! ### 2. Continuous-time overflow trajectory equivalence -/

private lemma lasedQueueProcess_eq_of_in_interval {μMin μMax : ℝ} {α : ℕ → ℕ} {k : ℕ}
    (hk : 1 ≤ k) {t : ℝ≥0} {ω : SystemSample}
    (hfin : episodeStartEpoch μMin μMax α (k + 1) ω ≠ ⊤)
    (ht1 : epochTime ((episodeStartEpoch μMin μMax α k ω).untopD 0) ω ≤ t)
    (ht2 : t < epochTime ((episodeStartEpoch μMin μMax α (k + 1) ω).untopD 0) ω) :
    lasedQueueProcess μMin μMax α t ω =
      (singleEpisodeRun (lasedSummaryAt μMin μMax α k ω) (α k)
        (epochCount t ω - (episodeStartEpoch μMin μMax α k ω).untopD 0)
        (shiftSample ((episodeStartEpoch μMin μMax α k ω).untopD 0) ω)).q := by
  have hk_fin : episodeStartEpoch μMin μMax α k ω ≠ ⊤ :=
    ((episodeStartEpoch_add_one_ne_top_iff hk).mp hfin).1
  dsimp only [lasedQueueProcess]
  split_ifs with hex
  · have huniq : Nat.find hex = k := by
      set j := Nat.find hex
      rcases Nat.find_spec hex with ⟨_, _, hj_sfin, hj_t1, hj_t2⟩
      have hlt_false : ∀ a b, a < b → episodeStartEpoch μMin μMax α (a + 1) ω ≠ ⊤ →
          episodeStartEpoch μMin μMax α b ω ≠ ⊤ →
          epochTime ((episodeStartEpoch μMin μMax α (a + 1) ω).untopD 0) ω ≤
            epochTime ((episodeStartEpoch μMin μMax α b ω).untopD 0) ω := by
        intro a b hab ha hb
        obtain ⟨n1, hn1⟩ := WithTop.ne_top_iff_exists.mp ha
        obtain ⟨n2, hn2⟩ := WithTop.ne_top_iff_exists.mp hb
        have hle := episodeStartEpoch_mono' μMin μMax α ω (Nat.succ_le_of_lt hab)
        dsimp only at hle
        rw [← hn1, ← hn2, WithTop.coe_le_coe] at hle
        rw [← hn1, ← hn2, WithTop.untopD_coe, WithTop.untopD_coe]
        exact monotone_epochTime ω hle
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact not_lt_of_ge ((hlt_false j k hlt hj_sfin hk_fin).trans ht1) hj_t2
      · exact not_lt_of_ge ((hlt_false k j hgt hfin
          (Nat.find_spec hex).2.1).trans hj_t1) ht2
    rw [huniq]
  · exact absurd ⟨k, hk, hk_fin, hfin, ht1, ht2⟩ hex

private lemma lasedQueueProcess_at_episodeStartTime {μMin μMax : ℝ} {α : ℕ → ℕ} {k : ℕ}
    (hk : 1 ≤ k) {ω : SystemSample} (hpos : ∀ m, 0 < epochDelta m ω)
    (hω : Tendsto (fun m ↦ epochTime m ω) atTop atTop)
    (hfin : episodeStartEpoch μMin μMax α k ω ≠ ⊤) :
    lasedQueueProcess μMin μMax α (epochTime ((episodeStartEpoch μMin μMax α k ω).untopD 0) ω) ω =
      (0, 0) := by
  set t := epochTime ((episodeStartEpoch μMin μMax α k ω).untopD 0) ω
  dsimp only [lasedQueueProcess]
  split_ifs with h
  · set j := Nat.find h
    rcases Nat.find_spec h with ⟨_, hj_fin, hj_sfin, hj_t1, hj_t2⟩
    have hstrict : StrictMono (fun u ↦ epochTime u ω) := strictMono_nat_of_lt_succ fun u ↦ by
      rw [epochTime_succ]; exact lt_add_of_pos_right _ (hpos u)
    have hmono : ∀ a b, a ≤ b → episodeStartEpoch μMin μMax α a ω ≠ ⊤ →
        episodeStartEpoch μMin μMax α b ω ≠ ⊤ →
        (episodeStartEpoch μMin μMax α a ω).untopD 0 ≤
          (episodeStartEpoch μMin μMax α b ω).untopD 0 := fun a b hab ha hb ↦ by
      obtain ⟨na, hna⟩ := WithTop.ne_top_iff_exists.mp ha
      obtain ⟨nb, hnb⟩ := WithTop.ne_top_iff_exists.mp hb
      have hle := episodeStartEpoch_mono' μMin μMax α ω hab
      dsimp only at hle
      rw [← hna, ← hnb, WithTop.coe_le_coe] at hle
      rw [← hna, ← hnb, WithTop.untopD_coe, WithTop.untopD_coe]; exact hle
    have hjk : j = k := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle := hmono (j + 1) k hlt hj_sfin hfin
        exact not_lt_of_ge (hstrict.monotone hle) hj_t2
      · have hle := hmono k j hgt.le hfin hj_fin
        have heq_t : epochTime ((episodeStartEpoch μMin μMax α j ω).untopD 0) ω = t :=
          le_antisymm hj_t1 (hstrict.monotone hle)
        have hlt_n : (episodeStartEpoch μMin μMax α k ω).untopD 0 <
            (episodeStartEpoch μMin μMax α j ω).untopD 0 := by
          have hfin_k1 : episodeStartEpoch μMin μMax α (k + 1) ω ≠ ⊤ := fun ht ↦ by
            have := episodeStartEpoch_mono' μMin μMax α ω hgt
            dsimp only at this
            rw [ht] at this; exact hj_fin (top_le_iff.mp this)
          rcases (episodeStartEpoch_add_one_ne_top_iff hk).mp hfin_k1 with ⟨_, hend_fin⟩
          obtain ⟨nk, hnk⟩ := WithTop.ne_top_iff_exists.mp hfin
          obtain ⟨dk, hdk⟩ := WithTop.ne_top_iff_exists.mp hend_fin
          have hdk_pos : 1 ≤ dk := by
            have := singleEpisodeEndEpoch_pos (lasedSummaryAt μMin μMax α k ω) (α k)
              (shiftSample ((episodeStartEpoch μMin μMax α k ω).untopD 0) ω)
            rw [← hdk] at this; exact WithTop.coe_le_coe.mp this
          have hadd : episodeStartEpoch μMin μMax α (k + 1) ω = ((nk + dk : ℕ) : WithTop ℕ) := by
            rw [episodeStartEpoch_succ_of_pos μMin μMax α hk, ← hnk]; dsimp only
            rw [← hnk, WithTop.untopD_coe] at hdk; rw [← hdk]
          have hle_kj := episodeStartEpoch_mono' μMin μMax α ω hgt
          dsimp only at hle_kj
          obtain ⟨nj, hnj⟩ := WithTop.ne_top_iff_exists.mp hj_fin
          rw [hadd, ← hnj] at hle_kj
          simp only [Nat.cast_withTop, WithTop.coe_le_coe] at hle_kj
          rw [← hnk, ← hnj, WithTop.untopD_coe, WithTop.untopD_coe]; omega
        exact absurd (hstrict hlt_n).ne (by simpa [t] using heq_t.symm)
    rw [hjk]
    have hcnt : epochCount t ω = (episodeStartEpoch μMin μMax α k ω).untopD 0 :=
      (epochCount_eq_iff hω).mpr
        ⟨le_rfl, by rw [epochTime_succ]; exact lt_add_of_pos_right _ (hpos _)⟩
    rw [hcnt, Nat.sub_self, singleEpisodeRun_zero, initSingleEpState_q]
  · rfl

/-- On non-explosive positive-holding-time paths with finite episode-$k$ and $(k+1)$ start
epochs, `ovfEvent` coincides with `∃ t ∈ [H_k, H_{k+1}], max (Q_1(t)) (Q_2(t)) > m(k)`. -/
theorem ovfEvent_iff_continuous_queue {μMin μMax c₁ : ℝ} {α : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k)
    {ω : SystemSample} (hpos : ∀ m, 0 < epochDelta m ω)
    (hω : Tendsto (fun m ↦ epochTime m ω) atTop atTop)
    (hfin : episodeStartEpoch μMin μMax α (k + 1) ω ≠ ⊤) :
    ω ∈ ovfEvent μMin μMax c₁ α k ↔
      ∃ t : ℝ≥0,
        (episodeStartTime μMin μMax α k ω ≤ (t : WithTop ℝ≥0) ∧
          (t : WithTop ℝ≥0) ≤ episodeStartTime μMin μMax α (k + 1) ω) ∧
        safetyRadius c₁ k < max (lasedQueueProcess μMin μMax α t ω).1
          (lasedQueueProcess μMin μMax α t ω).2 := by
  rcases (episodeStartEpoch_add_one_ne_top_iff hk).mp hfin with ⟨hk_fin, hend_fin⟩
  obtain ⟨n_k, hn_k⟩ := WithTop.ne_top_iff_exists.mp hk_fin
  obtain ⟨d_k, hd_k⟩ := WithTop.ne_top_iff_exists.mp hend_fin
  rw [← hn_k, WithTop.untopD_coe] at hd_k
  have hs_eq : episodeStartEpoch μMin μMax α (k + 1) ω = ((n_k + d_k : ℕ) : WithTop ℕ) := by
    rw [episodeStartEpoch_succ_of_pos μMin μMax α hk, ← hn_k]; dsimp only; rw [← hd_k]
  have hH_k : episodeStartTime μMin μMax α k ω = (epochTime n_k ω : WithTop ℝ≥0) := by
    rw [episodeStartTime_def, ← hn_k]
  have hH_s : episodeStartTime μMin μMax α (k + 1) ω =
      (epochTime (n_k + d_k) ω : WithTop ℝ≥0) := by
    rw [episodeStartTime_def, hs_eq]; rfl
  set st := lasedSummaryAt μMin μMax α k ω
  have hdone_q : (singleEpisodeRun st (α k) d_k (shiftSample n_k ω)).q = (0, 0) := by
    have hp := singleEpisodeRun_phase_at_endEpoch hend_fin
    rw [← hn_k, WithTop.untopD_coe, ← hd_k, WithTop.untopD_coe] at hp
    exact (singleEpisodeRun_fcfs_invariants st (α k) d_k (shiftSample n_k ω)).2 hp
  have hstrict : StrictMono (fun u ↦ epochTime u ω) := strictMono_nat_of_lt_succ fun u ↦ by
    rw [epochTime_succ]; exact lt_add_of_pos_right _ (hpos u)
  refine ⟨fun ⟨m, hm_le, hmax⟩ ↦ ?_, fun ⟨t, ⟨ht1, ht2⟩, hmax⟩ ↦ ?_⟩
  · have hm_le' : m ≤ d_k := by
      rw [← hn_k, WithTop.untopD_coe, ← hd_k] at hm_le
      simpa only [Nat.cast_withTop, WithTop.coe_le_coe] using hm_le
    have hm_lt : m < d_k := by
      rcases eq_or_lt_of_le hm_le' with rfl | hlt
      · exfalso
        have hmax0 : safetyRadius c₁ k < max
            (singleEpisodeRun st (α k) m (shiftSample n_k ω)).q.1
            (singleEpisodeRun st (α k) m (shiftSample n_k ω)).q.2 := by
          simpa only [st, ← hn_k, WithTop.untopD_coe] using hmax
        rw [hdone_q] at hmax0; simp at hmax0
      · exact hlt
    refine ⟨epochTime (n_k + m) ω, ?_, ?_⟩
    · rw [hH_k, hH_s, WithTop.coe_le_coe, WithTop.coe_le_coe]
      exact ⟨monotone_epochTime ω (Nat.le_add_right n_k m), monotone_epochTime ω (by omega)⟩
    · have ht_lo : epochTime ((episodeStartEpoch μMin μMax α k ω).untopD 0) ω ≤
          epochTime (n_k + m) ω := by
        rw [← hn_k, WithTop.untopD_coe]; exact monotone_epochTime ω (Nat.le_add_right _ _)
      have ht_hi : epochTime (n_k + m) ω <
          epochTime ((episodeStartEpoch μMin μMax α (k + 1) ω).untopD 0) ω := by
        rw [hs_eq, Nat.cast_withTop, WithTop.untopD_coe]; exact hstrict (by omega)
      rw [lasedQueueProcess_eq_of_in_interval hk hfin ht_lo ht_hi]
      have hcnt : epochCount (epochTime (n_k + m) ω) ω = n_k + m :=
        (epochCount_eq_iff hω).mpr
          ⟨le_rfl, by rw [epochTime_succ]; exact lt_add_of_pos_right _ (hpos _)⟩
      rw [← hn_k, WithTop.untopD_coe, hcnt, Nat.add_sub_cancel_left]
      simpa only [← hn_k, WithTop.untopD_coe] using hmax
  · rw [hH_k] at ht1; rw [hH_s] at ht2
    rw [WithTop.coe_le_coe] at ht1 ht2
    rcases eq_or_lt_of_le ht2 with rfl | ht_lt
    · exfalso
      have h0 := lasedQueueProcess_at_episodeStartTime (k := k + 1) (by omega) hpos hω hfin
      rw [hs_eq, Nat.cast_withTop, WithTop.untopD_coe] at h0
      rw [h0] at hmax; simp at hmax
    · have ht_lo : epochTime ((episodeStartEpoch μMin μMax α k ω).untopD 0) ω ≤ t := by
        rw [← hn_k, WithTop.untopD_coe]; exact ht1
      have ht_hi : t < epochTime ((episodeStartEpoch μMin μMax α (k + 1) ω).untopD 0) ω := by
        rw [hs_eq, Nat.cast_withTop, WithTop.untopD_coe]; exact ht_lt
      rw [lasedQueueProcess_eq_of_in_interval hk hfin ht_lo ht_hi] at hmax
      have hcnt_ge : n_k ≤ epochCount t ω := (le_epochCount_iff hω).mpr ht1
      have hcnt_lt : epochCount t ω < n_k + d_k := by
        by_contra hnot; exact not_lt_of_ge ((le_epochCount_iff hω).mp (not_lt.mp hnot)) ht_lt
      refine ⟨epochCount t ω - n_k, ?_, ?_⟩
      · rw [← hn_k, WithTop.untopD_coe, ← hd_k]
        simp only [Nat.cast_withTop, WithTop.coe_le_coe]; omega
      · simpa only [← hn_k, WithTop.untopD_coe] using hmax

/-! ### 3. Pathwise regret decomposition (Eq. 13) -/

private lemma episodeRegret_le_episodeArrivals {μMin μMax : ℝ} {α : ℕ → ℕ} {r : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (ω : SystemSample) :
    episodeRegret μMin μMax α r k ω ≤ episodeArrivals μMin μMax α k ω := by
  dsimp only [episodeRegret]
  split_ifs with hfin
  · exact Nat.zero_le _
  · rw [episodeArrivals_eq_of_ne_top hk hfin, epochArrivals_def]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    cases (singleEpisodeRun (lasedSummaryAt μMin μMax α k ω) (α k) m
        (shiftSample ((episodeStartEpoch μMin μMax α k ω).untopD 0) ω)).phase with
    | done => exact Nat.zero_le _
    | active ph =>
      dsimp only
      by_cases hm : epochMark m
          (shiftSample ((episodeStartEpoch μMin μMax α k ω).untopD 0) ω) = EventMark.arrival
      · simp only [hm, true_and, ↓reduceIte]; split_ifs <;> omega
      · simp only [hm, false_and, ↓reduceIte, le_refl]

/-- **Pathwise Regret Decomposition `\eqref{eq:regret_split}`**: when $0 < \mu_{\min} < \mu_{\max}$,
$0 < \mu_1, \mu_2$, and $\alpha(1) \ge 1$, the cumulative regret up to episode $n$ is bounded
pathwise by the sum over $k \in \{1, \dots, n\}$ of $\mathcal{A}^{(k)}
(\mathbf{1}_{\mathcal{E}_{\mathrm{explr}}^{(k)}} + \mathbf{1}_{\mathcal{E}_{\mathrm{est}}^{(k)}} +
\mathbf{1}_{\mathcal{E}_{\mathrm{ovf}}^{(k)}})$. -/
theorem lasedRegret_le_sum_events (μMin μMax μ₁ μ₂ c₁ : ℝ) (hMin : 0 < μMin)
    (hMinMax : μMin < μMax) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (α : ℕ → ℕ) (hα1 : 1 ≤ α 1)
    (n : ℕ) (ω : SystemSample) :
    (lasedRegret μMin μMax α (rStar μ₁ μ₂) n ω : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 n, (episodeArrivals μMin μMax α k ω : ℝ) *
        ((explrEvent μMin μMax α k).indicator (1 : SystemSample → ℝ) ω +
         (misEvent μMin μMax μ₁ μ₂ c₁ α k).indicator (1 : SystemSample → ℝ) ω +
         (ovfEvent μMin μMax c₁ α k).indicator (1 : SystemSample → ℝ) ω) := by
  classical
  rw [lasedRegret]; push_cast
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  by_cases hgood : ω ∉ explrEvent μMin μMax α k ∧ ω ∉ misEvent μMin μMax μ₁ μ₂ c₁ α k ∧
      ω ∉ ovfEvent μMin μMax c₁ α k
  · rcases hgood with ⟨hno_explr, hno_mis, hno_ovf⟩
    have hreg0 : episodeRegret μMin μMax α (rStar μ₁ μ₂) k ω = 0 := by
      dsimp only [episodeRegret]
      split_ifs with hfin
      · rfl
      · have hα_le : α k ≤ min (lasedSummaryAt μMin μMax α k ω).N₁
            (lasedSummaryAt μMin μMax α k ω).N₂ := by
          simpa [explrEvent, lasedCumDepartures_one, lasedCumDepartures_two] using hno_explr
        rcases eq_or_lt_of_le hk1 with rfl | hk2
        · exfalso
          simp only [lasedSummaryAt_one, initLasedSummary_N₁, initLasedSummary_N₂,
            min_self] at hα_le
          omega
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk2
          have hj1 : 1 ≤ j + 1 := by omega
          have hk_fin : episodeStartEpoch μMin μMax α (j + 1 + 1) ω ≠ ⊤ :=
            ((episodeStartEpoch_add_one_ne_top_iff hk1).mp hfin).1
          have hrHat_mem : lasedRHat μMin μMax α (j + 1 + 1) ω ∈
              Set.Icc (rMinParam μMin μMax) (rMaxParam μMin μMax) := by
            by_contra hnot; exact hno_mis (Or.inl hnot)
          have hrHat_lt : |lasedRHat μMin μMax α (j + 1 + 1) ω - rStar μ₁ μ₂| <
              uVal (rStar μ₁ μ₂) (safetyRadius c₁ (j + 1 + 1)) := by
            by_contra hnot; exact hno_mis (Or.inr (not_lt.mp hnot))
          have hrBar_eq : (lasedSummaryAt μMin μMax α (j + 1 + 1) ω).rBar =
              (lasedSummaryAt μMin μMax α (j + 1 + 1) ω).rHat := by
            rw [lasedSummaryAt_succ_of_ne_top hj1 hk_fin, updateLasedSummary_rBar,
              updateLasedSummary_rHat]
            rw [lasedRHat_def, lasedSummaryAt_succ_of_ne_top hj1 hk_fin,
              updateLasedSummary_rHat] at hrHat_mem
            rw [max_eq_right hrHat_mem.1, min_eq_right hrHat_mem.2]
          have hrBar_pos : 0 < (lasedSummaryAt μMin μMax α (j + 1 + 1) ω).rBar := by
            rw [← lasedRBar_def]; exact lasedRBar_pos hMin hMinMax α (j + 1 + 1) ω
          have hdist : |rStar μ₁ μ₂ - (lasedSummaryAt μMin μMax α (j + 1 + 1) ω).rBar| <
              uVal (rStar μ₁ μ₂) (safetyRadius c₁ (j + 1 + 1)) := by
            rw [hrBar_eq, abs_sub_comm]; rwa [← lasedRHat_def]
          set st := lasedSummaryAt μMin μMax α (j + 1 + 1) ω
          set ω' := shiftSample ((episodeStartEpoch μMin μMax α (j + 1 + 1) ω).untopD 0) ω
          have hend_fin : singleEpisodeEndEpoch st (α (j + 1 + 1)) ω' ≠ ⊤ :=
            ((episodeStartEpoch_add_one_ne_top_iff hk1).mp hfin).2
          have hexpl := singleEpisodeRun_of_exploitOnly hα_le ω'
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          have hm_lt : (m : WithTop ℕ) < singleEpisodeEndEpoch st (α (j + 1 + 1)) ω' := by
            obtain ⟨M, hM⟩ := WithTop.ne_top_iff_exists.mp hend_fin
            rw [← hM, WithTop.untopD_coe] at hm
            rw [← hM]; simp only [Nat.cast_withTop, WithTop.coe_lt_coe]
            exact Finset.mem_range.mp hm
          rcases hexpl.2 m hm_lt with ⟨ph, hph, hdec⟩
          rw [hph]; dsimp only
          have hq_le : max (singleEpisodeRun st (α (j + 1 + 1)) m ω').q.1
              (singleEpisodeRun st (α (j + 1 + 1)) m ω').q.2 ≤
              safetyRadius c₁ (j + 1 + 1) := by
            by_contra hgt; exact hno_ovf ⟨m, hm_lt.le, not_le.mp hgt⟩
          have hq1 : (singleEpisodeRun st (α (j + 1 + 1)) m ω').q.1 ≤
              safetyRadius c₁ (j + 1 + 1) := (le_max_left _ _).trans hq_le
          have hq2 : (singleEpisodeRun st (α (j + 1 + 1)) m ω').q.2 ≤
              safetyRadius c₁ (j + 1 + 1) := (le_max_right _ _).trans hq_le
          have hagree : phaseDecision st.rBar ph (singleEpisodeRun st (α (j + 1 + 1)) m ω').q ∈
              sedOptimalSet (rStar μ₁ μ₂) (singleEpisodeRun st (α (j + 1 + 1)) m ω').q := by
            rw [hdec]
            exact lem_sed_agrees (rStar_pos hμ₁ hμ₂) hrBar_pos hdist hq1 hq2
          split_ifs with hcond
          · exact absurd hagree hcond.2
          · rfl
    rw [hreg0]; simp only [Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (add_nonneg
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
  · have hle : (episodeRegret μMin μMax α (rStar μ₁ μ₂) k ω : ℝ) ≤
        (episodeArrivals μMin μMax α k ω : ℝ) := by
      exact_mod_cast episodeRegret_le_episodeArrivals hk1 ω
    have hnn1 : 0 ≤ (explrEvent μMin μMax α k).indicator (1 : SystemSample → ℝ) ω :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
    have hnn2 : 0 ≤ (misEvent μMin μMax μ₁ μ₂ c₁ α k).indicator (1 : SystemSample → ℝ) ω :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
    have hnn3 : 0 ≤ (ovfEvent μMin μMax c₁ α k).indicator (1 : SystemSample → ℝ) ω :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
    have hind : (1 : ℝ) ≤ (explrEvent μMin μMax α k).indicator (1 : SystemSample → ℝ) ω +
        (misEvent μMin μMax μ₁ μ₂ c₁ α k).indicator (1 : SystemSample → ℝ) ω +
        (ovfEvent μMin μMax c₁ α k).indicator (1 : SystemSample → ℝ) ω := by
      by_cases h1 : ω ∈ explrEvent μMin μMax α k
      · rw [Set.indicator_of_mem h1, Pi.one_apply]; linarith
      · by_cases h2 : ω ∈ misEvent μMin μMax μ₁ μ₂ c₁ α k
        · rw [Set.indicator_of_mem h2, Pi.one_apply]; linarith
        · have h3 : ω ∈ ovfEvent μMin μMax c₁ α k := by tauto
          rw [Set.indicator_of_mem h3, Pi.one_apply]; linarith
    exact hle.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hind)

/-! ### 4. Measurability of regret and bad episode events, and expected bound (Eq. 14) -/

private lemma integral_mul_indicator_le_sqrt_mul_sqrt {f : SystemSample → ℝ} {E : Set SystemSample}
    {P : Measure SystemSample} [IsProbabilityMeasure P] (hf_m : Measurable f)
    (hf_nn : ∀ ω, 0 ≤ f ω) (hf2 : Integrable (fun ω ↦ f ω ^ 2) P) (hE : MeasurableSet E) :
    Integrable (fun ω ↦ f ω * E.indicator (1 : SystemSample → ℝ) ω) P ∧
      ∫ ω, f ω * E.indicator (1 : SystemSample → ℝ) ω ∂P ≤
        Real.sqrt (∫ ω, f ω ^ 2 ∂P) * Real.sqrt (P.real E) := by
  have hint : Integrable (fun ω ↦ f ω * E.indicator (1 : SystemSample → ℝ) ω) P := by
    have h1 : Integrable (fun ω ↦ (1 : ℝ) + f ω ^ 2) P := (integrable_const 1).add hf2
    refine h1.mono' ((hf_m.mul (measurable_const.indicator hE)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hfi : 0 ≤ f ω * E.indicator (1 : SystemSample → ℝ) ω :=
      mul_nonneg (hf_nn ω) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
    rw [Real.norm_of_nonneg hfi]
    by_cases hω : ω ∈ E
    · simp only [Set.indicator_of_mem hω, Pi.one_apply, mul_one]; nlinarith [sq_nonneg (f ω - 1)]
    · simp only [Set.indicator_of_notMem hω, mul_zero]; positivity
  refine ⟨hint, ?_⟩
  set A := ∫ ω, f ω ^ 2 ∂P
  set B := P.real E
  have hA : 0 ≤ A := integral_nonneg fun ω ↦ sq_nonneg (f ω)
  have hB : 0 ≤ B := measureReal_nonneg
  by_cases hAB : A = 0 ∨ B = 0
  · rcases hAB with hA0 | hB0
    · have hae : ∀ᵐ ω ∂P, f ω = 0 := by
        have h := (integral_eq_zero_iff_of_nonneg_ae
          (Filter.Eventually.of_forall fun ω ↦ sq_nonneg (f ω)) hf2).mp (by simpa [A] using hA0)
        filter_upwards [h] with ω hω
        exact sq_eq_zero_iff.mp hω
      have heq0 : (fun ω ↦ f ω * E.indicator (1 : SystemSample → ℝ) ω) =ᵐ[P] 0 := by
        filter_upwards [hae] with ω hω; simp [hω]
      rw [integral_congr_ae heq0]; simp [hA0]
    · have hE_null : P E = 0 := by
        dsimp only [B] at hB0
        rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hB0
        exact hB0.resolve_right (measure_ne_top P E)
      have hae : ∀ᵐ ω ∂P, ω ∉ E := ae_iff.mpr (by simpa using hE_null)
      have heq0 : (fun ω ↦ f ω * E.indicator (1 : SystemSample → ℝ) ω) =ᵐ[P] 0 := by
        filter_upwards [hae] with ω hω; simp [Set.indicator_of_notMem hω]
      rw [integral_congr_ae heq0]; simp [hB0]
  · push Not at hAB
    have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hAB.1)
    have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hAB.2)
    set s := Real.sqrt A / Real.sqrt B
    have hs_pos : 0 < s := div_pos (Real.sqrt_pos.mpr hA_pos) (Real.sqrt_pos.mpr hB_pos)
    have hind_int : Integrable (E.indicator (1 : SystemSample → ℝ)) P :=
      (integrable_const (1 : ℝ)).indicator hE
    have h_ind_eq : ∀ ω, (E.indicator (1 : SystemSample → ℝ) ω) ^ 2 =
        E.indicator (1 : SystemSample → ℝ) ω := fun ω ↦ by
      by_cases hω : ω ∈ E <;> simp [hω]
    have h_amgm : ∀ ω, f ω * E.indicator (1 : SystemSample → ℝ) ω ≤
        (f ω ^ 2 / s + s * E.indicator (1 : SystemSample → ℝ) ω) / 2 := fun ω ↦ by
      have hsq : 0 ≤ (f ω / Real.sqrt s - Real.sqrt s * E.indicator (1 : SystemSample → ℝ) ω) ^ 2 :=
        sq_nonneg _
      have hs_ne : (Real.sqrt s) ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
      have h1 : (f ω / Real.sqrt s) ^ 2 = f ω ^ 2 / s := by rw [div_pow, Real.sq_sqrt hs_pos.le]
      have h2 : (Real.sqrt s * E.indicator (1 : SystemSample → ℝ) ω) ^ 2 =
          s * E.indicator (1 : SystemSample → ℝ) ω := by
        rw [mul_pow, Real.sq_sqrt hs_pos.le, h_ind_eq]
      have h3 : 2 * (f ω / Real.sqrt s) * (Real.sqrt s * E.indicator (1 : SystemSample → ℝ) ω) =
          2 * (f ω * E.indicator (1 : SystemSample → ℝ) ω) := by
        field_simp
      linarith [show (f ω / Real.sqrt s - Real.sqrt s * E.indicator (1 : SystemSample → ℝ) ω) ^ 2 =
        (f ω / Real.sqrt s) ^ 2 -
          2 * (f ω / Real.sqrt s) * (Real.sqrt s * E.indicator (1 : SystemSample → ℝ) ω) +
          (Real.sqrt s * E.indicator (1 : SystemSample → ℝ) ω) ^ 2 by ring]
    have hrhs_int : Integrable (fun ω ↦
        (f ω ^ 2 / s + s * E.indicator (1 : SystemSample → ℝ) ω) / 2) P :=
      ((hf2.div_const s).add (hind_int.const_mul s)).div_const 2
    refine (integral_mono hint hrhs_int h_amgm).trans_eq ?_
    rw [integral_div, integral_add (hf2.div_const s) (hind_int.const_mul s), integral_div,
      integral_const_mul,
      show (E.indicator (1 : SystemSample → ℝ)) = E.indicator (fun _ ↦ (1 : ℝ)) from rfl,
      integral_indicator_const (1 : ℝ) hE, smul_eq_mul, mul_one]
    change (A / s + s * B) / 2 = Real.sqrt A * Real.sqrt B
    have hsqA : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA
    have hsqB : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hB
    have hsqrtA_ne : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
    have hsqrtB_ne : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB_pos).ne'
    dsimp only [s]
    field_simp
    nlinarith [hsqA, hsqB]

private lemma sqrt_add_sqrt_add_sqrt_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Real.sqrt a + Real.sqrt b + Real.sqrt c ≤ Real.sqrt (3 * (a + b + c)) := by
  rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt a + Real.sqrt b + Real.sqrt c)]
  refine Real.sqrt_le_sqrt ?_
  have h1 := two_mul_le_add_sq (Real.sqrt a) (Real.sqrt b)
  have h2 := two_mul_le_add_sq (Real.sqrt b) (Real.sqrt c)
  have h3 := two_mul_le_add_sq (Real.sqrt c) (Real.sqrt a)
  rw [Real.sq_sqrt ha, Real.sq_sqrt hb] at h1
  rw [Real.sq_sqrt hb, Real.sq_sqrt hc] at h2
  rw [Real.sq_sqrt hc, Real.sq_sqrt ha] at h3
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt hc]

/-- Measurability of the per-episode arrival count `episodeArrivals μMin μMax α k` on
`SystemSample`. -/
lemma measurable_episodeArrivals (μMin μMax : ℝ) (α : ℕ → ℕ) (k : ℕ) :
    Measurable (episodeArrivals μMin μMax α k) := by
  have hm_top : MeasurableSet {ω | episodeStartEpoch μMin μMax α k ω = ⊤} :=
    (measurable_episodeStartEpoch μMin μMax α k) (measurableSet_singleton ⊤)
  have hm_arg : Measurable fun ω ↦ (lasedSummaryAt μMin μMax α k ω,
      shiftSample ((episodeStartEpoch μMin μMax α k ω).untopD 0) ω) :=
    (measurable_lasedSummaryAt μMin μMax α k).prodMk
      (measurable_shiftSample_episodeStartEpoch μMin μMax α k)
  rw [show episodeArrivals μMin μMax α k = fun ω ↦
      if episodeStartEpoch μMin μMax α k ω = ⊤ then 0
      else singleEpisodeArrivals (lasedSummaryAt μMin μMax α k ω) (α k)
        (shiftSample ((episodeStartEpoch μMin μMax α k ω).untopD 0) ω) from
    funext (episodeArrivals_def μMin μMax α k)]
  exact Measurable.ite hm_top measurable_const
    ((measurable_singleEpisodeArrivals_uncurry (α k)).comp hm_arg)

/-- Measurability of the per-episode regret `episodeRegret μMin μMax α r k` on `SystemSample`. -/
lemma measurable_episodeRegret (μMin μMax : ℝ) (α : ℕ → ℕ) (r : ℝ) (k : ℕ) :
    Measurable (episodeRegret μMin μMax α r k) := by
  classical
  let P0 := LasedSummary × SystemSample
  have hm_arg : Measurable fun ω ↦ (lasedSummaryAt μMin μMax α k ω,
      shiftSample ((episodeStartEpoch μMin μMax α k ω).untopD 0) ω) :=
    (measurable_lasedSummaryAt μMin μMax α k).prodMk
      (measurable_shiftSample_episodeStartEpoch μMin μMax α k)
  have hm_single_reg : Measurable fun p : P0 ↦
      ∑ m ∈ Finset.range ((singleEpisodeEndEpoch p.1 (α k) p.2).untopD 0),
        match (singleEpisodeRun p.1 (α k) m p.2).phase with
        | .done => 0
        | .active ph =>
          if epochMark m p.2 = EventMark.arrival ∧
              phaseDecision p.1.rBar ph (singleEpisodeRun p.1 (α k) m p.2).q ∉
                sedOptimalSet r (singleEpisodeRun p.1 (α k) m p.2).q
          then 1 else 0 := by
    have hm_term : ∀ m : ℕ, Measurable fun p : P0 ↦
        match (singleEpisodeRun p.1 (α k) m p.2).phase with
        | .done => 0
        | .active ph =>
          if epochMark m p.2 = EventMark.arrival ∧
              phaseDecision p.1.rBar ph (singleEpisodeRun p.1 (α k) m p.2).q ∉
                sedOptimalSet r (singleEpisodeRun p.1 (α k) m p.2).q
          then 1 else 0 := fun m ↦ by
      have hm_phq : Measurable fun p : P0 ↦
          ((singleEpisodeRun p.1 (α k) m p.2).phase, (singleEpisodeRun p.1 (α k) m p.2).q) :=
        (measurable_fst.comp (measurable_singleEpisodeRun_discrete (α k) m)).prodMk
          (measurable_fst.comp (measurable_snd.comp (measurable_singleEpisodeRun_discrete (α k) m)))
      have hm_comb : Measurable fun p : P0 ↦
          (p.1.rBar, epochMark m p.2,
            ((singleEpisodeRun p.1 (α k) m p.2).phase, (singleEpisodeRun p.1 (α k) m p.2).q)) :=
        (measurable_lasedSummary_rBar.comp measurable_fst).prodMk
          (((measurable_epochMark m).comp measurable_snd).prodMk hm_phq)
      have hm_fn : Measurable fun x : ℝ × EventMark × SingleEpPhase × (ℕ × ℕ) ↦
          match x.2.2.1 with
          | .done => 0
          | .active ph =>
            if x.2.1 = EventMark.arrival ∧
                phaseDecision x.1 ph x.2.2.2 ∉ sedOptimalSet r x.2.2.2
            then 1 else 0 := by
        intro S _
        have hfix : ∀ (mk : EventMark) (sph : SingleEpPhase) (q : ℕ × ℕ),
            Measurable fun rBar : ℝ ↦ match sph with
              | .done => 0
              | .active ph =>
                if mk = EventMark.arrival ∧ phaseDecision rBar ph q ∉ sedOptimalSet r q
                then 1 else 0 := fun mk sph q ↦ by
          cases sph with
          | done => exact measurable_const
          | active ph =>
            have hdec : Measurable fun rBar : ℝ ↦ phaseDecision rBar ph q := by
              cases ph
              · exact measurable_const
              · exact measurable_const
              · simp only [phaseDecision_waitFirstArrival, sedDecision_def]
                exact Measurable.ite measurableSet_Iic measurable_const measurable_const
              · simp only [phaseDecision_exploit, sedDecision_def]
                exact Measurable.ite measurableSet_Iic measurable_const measurable_const
            have hm_not : MeasurableSet {rBar : ℝ |
                mk = EventMark.arrival ∧ phaseDecision rBar ph q ∉ sedOptimalSet r q} := by
              by_cases hmk : mk = EventMark.arrival
              · simp only [hmk, true_and]
                exact (hdec (MeasurableSet.of_discrete :
                  MeasurableSet (sedOptimalSet r q))).compl
              · simp [hmk]
            exact Measurable.ite hm_not measurable_const measurable_const
        have heq : (fun x : ℝ × EventMark × SingleEpPhase × (ℕ × ℕ) ↦
            match x.2.2.1 with
            | .done => 0
            | .active ph =>
              if x.2.1 = EventMark.arrival ∧
                  phaseDecision x.1 ph x.2.2.2 ∉ sedOptimalSet r x.2.2.2
              then 1 else 0) =
            (fun y : (EventMark × SingleEpPhase × (ℕ × ℕ)) × ℝ ↦
              match y.1.2.1 with
              | .done => 0
              | .active ph =>
                if y.1.1 = EventMark.arrival ∧
                    phaseDecision y.2 ph y.1.2.2 ∉ sedOptimalSet r y.1.2.2
                then 1 else 0) ∘ fun x ↦ (x.2, x.1) := rfl
        rw [heq]
        refine ((?_ : Measurable fun y : (EventMark × SingleEpPhase × (ℕ × ℕ)) × ℝ ↦
            match y.1.2.1 with
            | .done => 0
            | .active ph =>
              if y.1.1 = EventMark.arrival ∧
                  phaseDecision y.2 ph y.1.2.2 ∉ sedOptimalSet r y.1.2.2
              then 1 else 0).comp (measurable_snd.prodMk measurable_fst)) MeasurableSet.of_discrete
        intro T _
        rw [show (fun y : (EventMark × SingleEpPhase × (ℕ × ℕ)) × ℝ ↦
            match y.1.2.1 with
            | .done => 0
            | .active ph =>
              if y.1.1 = EventMark.arrival ∧
                  phaseDecision y.2 ph y.1.2.2 ∉ sedOptimalSet r y.1.2.2
              then 1 else 0) ⁻¹' T =
          ⋃ t : EventMark × SingleEpPhase × (ℕ × ℕ), ({t} : Set _) ×ˢ
            ((fun rBar : ℝ ↦ match t.2.1 with
              | .done => 0
              | .active ph =>
                if t.1 = EventMark.arrival ∧ phaseDecision rBar ph t.2.2 ∉ sedOptimalSet r t.2.2
                then 1 else 0) ⁻¹' T) by ext ⟨t, rBar⟩; simp]
        exact MeasurableSet.iUnion fun t ↦
          (measurableSet_singleton _).prod (hfix t.1 t.2.1 t.2.2 MeasurableSet.of_discrete)
      exact hm_fn.comp hm_comb
    intro S _
    rw [show (fun p : P0 ↦
        ∑ m ∈ Finset.range ((singleEpisodeEndEpoch p.1 (α k) p.2).untopD 0),
          match (singleEpisodeRun p.1 (α k) m p.2).phase with
          | .done => 0
          | .active ph =>
            if epochMark m p.2 = EventMark.arrival ∧
                phaseDecision p.1.rBar ph (singleEpisodeRun p.1 (α k) m p.2).q ∉
                  sedOptimalSet r (singleEpisodeRun p.1 (α k) m p.2).q
            then 1 else 0) ⁻¹' S =
      ⋃ N : ℕ, {p : P0 | (singleEpisodeEndEpoch p.1 (α k) p.2).untopD 0 = N} ∩
        (fun p : P0 ↦ ∑ m ∈ Finset.range N,
          match (singleEpisodeRun p.1 (α k) m p.2).phase with
          | .done => 0
          | .active ph =>
            if epochMark m p.2 = EventMark.arrival ∧
                phaseDecision p.1.rBar ph (singleEpisodeRun p.1 (α k) m p.2).q ∉
                  sedOptimalSet r (singleEpisodeRun p.1 (α k) m p.2).q
            then 1 else 0) ⁻¹' S by ext p; simp]
    exact MeasurableSet.iUnion fun N ↦
      (measurable_singleEpisodeEndEpoch_untopD (α k) (measurableSet_singleton N)).inter
        ((Finset.measurable_sum _ fun m _ ↦ hm_term m) MeasurableSet.of_discrete)
  have hm_top : MeasurableSet {ω | episodeStartEpoch μMin μMax α (k + 1) ω = ⊤} :=
    (measurable_episodeStartEpoch μMin μMax α (k + 1)) (measurableSet_singleton ⊤)
  exact Measurable.ite hm_top measurable_const (hm_single_reg.comp hm_arg)

/-- Measurability of the exploration event `explrEvent μMin μMax α k` on `SystemSample`. -/
lemma measurableSet_explrEvent (μMin μMax : ℝ) (α : ℕ → ℕ) (k : ℕ) :
    MeasurableSet (explrEvent μMin μMax α k) := by
  rw [explrEvent_def]
  simp only [lasedCumDepartures_one, lasedCumDepartures_two]
  exact ((measurable_lasedSummary_N₁.comp (measurable_lasedSummaryAt μMin μMax α k)).min
    (measurable_lasedSummary_N₂.comp (measurable_lasedSummaryAt μMin μMax α k)))
    (MeasurableSet.of_discrete : MeasurableSet (Set.Iio (α k)))

/-- Measurability of the misestimation event `misEvent μMin μMax μ₁ μ₂ c₁ α k` on
`SystemSample`. -/
lemma measurableSet_misEvent (μMin μMax μ₁ μ₂ c₁ : ℝ) (α : ℕ → ℕ) (k : ℕ) :
    MeasurableSet (misEvent μMin μMax μ₁ μ₂ c₁ α k) := by
  have hm_r : Measurable (lasedRHat μMin μMax α k) := by
    rw [show lasedRHat μMin μMax α k = fun ω ↦ (lasedSummaryAt μMin μMax α k ω).rHat from
      funext (lasedRHat_def μMin μMax α k)]
    exact measurable_lasedSummary_rHat.comp (measurable_lasedSummaryAt μMin μMax α k)
  exact (hm_r measurableSet_Icc.compl).union
    ((continuous_abs.measurable.comp (hm_r.sub_const (rStar μ₁ μ₂))) measurableSet_Ici)

/-- Measurability of the overflow event `ovfEvent μMin μMax c₁ α k` on `SystemSample`. -/
lemma measurableSet_ovfEvent (μMin μMax c₁ : ℝ) (α : ℕ → ℕ) (k : ℕ) :
    MeasurableSet (ovfEvent μMin μMax c₁ α k) :=
  ((measurable_lasedSummaryAt μMin μMax α k).prodMk
    (measurable_shiftSample_episodeStartEpoch μMin μMax α k))
    (measurableSet_singleEpisode_overflow_uncurry (α k) (safetyRadius c₁ k))

/-- **Expected Regret Decomposition `\eqref{eq:E_regret_split}`**: under
$0 < \mu_{\min} < \mu_{\max}$, $0 < \mu_1, \mu_2$, $\alpha(1) \ge 1$, and square-integrable
per-episode arrival counts $\mathcal{A}^{(k)}$, cumulative regret up to episode $n$ is integrable
and satisfies the Cauchy--Schwarz upper bound `\eqref{eq:E_regret_split}`. -/
theorem integral_lasedRegret_le {P : Measure SystemSample} [IsProbabilityMeasure P]
    (μMin μMax μ₁ μ₂ c₁ : ℝ) (hMin : 0 < μMin) (hMinMax : μMin < μMax)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (α : ℕ → ℕ) (hα1 : 1 ≤ α 1) (n : ℕ)
    (harr2 : ∀ k ∈ Finset.Icc 1 n,
      Integrable (fun ω ↦ (episodeArrivals μMin μMax α k ω : ℝ) ^ 2) P) :
    Integrable (fun ω ↦ (lasedRegret μMin μMax α (rStar μ₁ μ₂) n ω : ℝ)) P ∧
      ∫ ω, (lasedRegret μMin μMax α (rStar μ₁ μ₂) n ω : ℝ) ∂P ≤
        ∑ k ∈ Finset.Icc 1 n, Real.sqrt
          (3 * (∫ ω, (episodeArrivals μMin μMax α k ω : ℝ) ^ 2 ∂P) *
            (P.real (explrEvent μMin μMax α k) + P.real (misEvent μMin μMax μ₁ μ₂ c₁ α k) +
             P.real (ovfEvent μMin μMax c₁ α k))) := by
  have hk_int : ∀ k ∈ Finset.Icc 1 n,
      Integrable (fun ω ↦ (episodeRegret μMin μMax α (rStar μ₁ μ₂) k ω : ℝ)) P := fun k hk ↦ by
    have h1 : Integrable (fun ω ↦ (1 : ℝ) + (episodeArrivals μMin μMax α k ω : ℝ) ^ 2) P :=
      (integrable_const 1).add (harr2 k hk)
    refine h1.mono'
      ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
        (measurable_episodeRegret μMin μMax α (rStar μ₁ μ₂) k)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hle : (episodeRegret μMin μMax α (rStar μ₁ μ₂) k ω : ℝ) ≤
        (episodeArrivals μMin μMax α k ω : ℝ) := by
      exact_mod_cast episodeRegret_le_episodeArrivals hk1 ω
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    nlinarith [sq_nonneg ((episodeArrivals μMin μMax α k ω : ℝ) - 1)]
  have hreg_int : Integrable (fun ω ↦ (lasedRegret μMin μMax α (rStar μ₁ μ₂) n ω : ℝ)) P := by
    have heq : (fun ω ↦ (lasedRegret μMin μMax α (rStar μ₁ μ₂) n ω : ℝ)) =
        fun ω ↦ ∑ k ∈ Finset.Icc 1 n, (episodeRegret μMin μMax α (rStar μ₁ μ₂) k ω : ℝ) := by
      ext ω; simp [lasedRegret]
    rw [heq]; exact integrable_finsetSum _ hk_int
  refine ⟨hreg_int, ?_⟩
  let g : ℕ → SystemSample → ℝ := fun k ω ↦ (episodeArrivals μMin μMax α k ω : ℝ) *
    ((explrEvent μMin μMax α k).indicator (1 : SystemSample → ℝ) ω +
     (misEvent μMin μMax μ₁ μ₂ c₁ α k).indicator (1 : SystemSample → ℝ) ω +
     (ovfEvent μMin μMax c₁ α k).indicator (1 : SystemSample → ℝ) ω)
  have hg_int : ∀ k ∈ Finset.Icc 1 n, Integrable (g k) P := fun k hk ↦ by
    have hf_m : Measurable fun ω ↦ (episodeArrivals μMin μMax α k ω : ℝ) :=
      (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_episodeArrivals μMin μMax α k)
    have h1 := (integral_mul_indicator_le_sqrt_mul_sqrt hf_m (fun _ ↦ Nat.cast_nonneg _)
      (harr2 k hk) (measurableSet_explrEvent μMin μMax α k)).1
    have h2 := (integral_mul_indicator_le_sqrt_mul_sqrt hf_m (fun _ ↦ Nat.cast_nonneg _)
      (harr2 k hk) (measurableSet_misEvent μMin μMax μ₁ μ₂ c₁ α k)).1
    have h3 := (integral_mul_indicator_le_sqrt_mul_sqrt hf_m (fun _ ↦ Nat.cast_nonneg _)
      (harr2 k hk) (measurableSet_ovfEvent μMin μMax c₁ α k)).1
    exact ((h1.add h2).add h3).congr (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [g, Pi.add_apply]; ring)
  have hsum_int : Integrable (fun ω ↦ ∑ k ∈ Finset.Icc 1 n, g k ω) P :=
    integrable_finsetSum _ hg_int
  have hmono := integral_mono hreg_int hsum_int (fun ω ↦
    lasedRegret_le_sum_events μMin μMax μ₁ μ₂ c₁ hMin hMinMax hμ₁ hμ₂ α hα1 n ω)
  rw [integral_finsetSum _ hg_int] at hmono
  refine hmono.trans (Finset.sum_le_sum fun k hk ↦ ?_)
  have hf_m : Measurable fun ω ↦ (episodeArrivals μMin μMax α k ω : ℝ) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_episodeArrivals μMin μMax α k)
  rcases integral_mul_indicator_le_sqrt_mul_sqrt hf_m (fun _ ↦ Nat.cast_nonneg _)
    (harr2 k hk) (measurableSet_explrEvent μMin μMax α k) with ⟨hi1, hcs1⟩
  rcases integral_mul_indicator_le_sqrt_mul_sqrt hf_m (fun _ ↦ Nat.cast_nonneg _)
    (harr2 k hk) (measurableSet_misEvent μMin μMax μ₁ μ₂ c₁ α k) with ⟨hi2, hcs2⟩
  rcases integral_mul_indicator_le_sqrt_mul_sqrt hf_m (fun _ ↦ Nat.cast_nonneg _)
    (harr2 k hk) (measurableSet_ovfEvent μMin μMax c₁ α k) with ⟨hi3, hcs3⟩
  have hsplit : ∫ ω, g k ω ∂P =
      (∫ ω, (episodeArrivals μMin μMax α k ω : ℝ) *
        (explrEvent μMin μMax α k).indicator 1 ω ∂P) +
      (∫ ω, (episodeArrivals μMin μMax α k ω : ℝ) *
        (misEvent μMin μMax μ₁ μ₂ c₁ α k).indicator 1 ω ∂P) +
      (∫ ω, (episodeArrivals μMin μMax α k ω : ℝ) *
        (ovfEvent μMin μMax c₁ α k).indicator 1 ω ∂P) := by
    have hi12 : Integrable (fun ω ↦ (episodeArrivals μMin μMax α k ω : ℝ) *
        (explrEvent μMin μMax α k).indicator 1 ω +
        (episodeArrivals μMin μMax α k ω : ℝ) *
        (misEvent μMin μMax μ₁ μ₂ c₁ α k).indicator 1 ω) P := hi1.add hi2
    have heq : g k = fun ω ↦ ((episodeArrivals μMin μMax α k ω : ℝ) *
        (explrEvent μMin μMax α k).indicator 1 ω +
        (episodeArrivals μMin μMax α k ω : ℝ) *
        (misEvent μMin μMax μ₁ μ₂ c₁ α k).indicator 1 ω) +
        (episodeArrivals μMin μMax α k ω : ℝ) *
        (ovfEvent μMin μMax c₁ α k).indicator 1 ω := by
      ext ω; dsimp only [g]; ring
    rw [heq, integral_add hi12 hi3, integral_add hi1 hi2]
  rw [hsplit]
  set E2 := ∫ ω, (episodeArrivals μMin μMax α k ω : ℝ) ^ 2 ∂P
  have hE2 : 0 ≤ E2 := integral_nonneg fun _ ↦ sq_nonneg _
  set p1 := P.real (explrEvent μMin μMax α k)
  set p2 := P.real (misEvent μMin μMax μ₁ μ₂ c₁ α k)
  set p3 := P.real (ovfEvent μMin μMax c₁ α k)
  have hcomb : Real.sqrt E2 * Real.sqrt p1 + Real.sqrt E2 * Real.sqrt p2 +
      Real.sqrt E2 * Real.sqrt p3 ≤ Real.sqrt (3 * E2 * (p1 + p2 + p3)) := by
    rw [← mul_add, ← mul_add,
      show 3 * E2 * (p1 + p2 + p3) = E2 * (3 * (p1 + p2 + p3)) by ring, Real.sqrt_mul hE2]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    exact sqrt_add_sqrt_add_sqrt_le measureReal_nonneg measureReal_nonneg measureReal_nonneg
  exact (add_le_add (add_le_add hcs1 hcs2) hcs3).trans hcomb

end Papers.arxiv_2609_06881
end
