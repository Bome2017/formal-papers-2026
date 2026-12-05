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

public import Papers.arxiv_2609_06881.EpisodeExcursion
public import Papers.arxiv_2609_06881.EpisodeTermination
public import Papers.arxiv_2609_06881.EstimationConcentration

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Moments.Azuma

/-!
# Per-Episode Departure Lower Bound and Exploration Probability Bound

Establishes the uniform conditional good-episode probability lower bound
`\label{lem:at_least_one_departure}` via $M/M/1$ harmonic-scale hitting analysis
(`EpisodeExcursion`) and the polynomially decaying exploration probability bound
`\label{lem:exploration}` combining `\label{lem:copulas}` with Azuma--Hoeffding for
`arXiv:2609.06881v1`, verified under standard Lean axioms.

## Main declarations

`lem_at_least_one_departure`, `lem_exploration`.

## Source correspondence

* `\label{sec:exploration}`, `\label{lem:exploration}`
  (`ProofOutline.tex`, `Appendix.tex`): `lem_at_least_one_departure`, `lem_exploration`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_06881

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

private lemma singleEpisode_exploit_good_prob_ge {lam μ₁ μ₂ : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) {st : LasedSummary} {α_k : ℕ}
    (hexpl : α_k ≤ min st.N₁ st.N₂)
    (hclose : |st.rBar - rStar μ₁ μ₂| < rStar μ₁ μ₂ / 2) :
    vStar lam μ₁ μ₂ ≤
      (systemMeasure lam μ₁ μ₂).real
        {ω | singleEpisodeEndEpoch st α_k ω ≠ ⊤ ∧
          1 ≤ episodeDepartures st α_k .one ω ∧ 1 ≤ episodeDepartures st α_k .two ω} := by
  let P := systemMeasure lam μ₁ μ₂
  have hr_pos : 0 < rStar μ₁ μ₂ := rStar_pos hμ₁ hμ₂
  have hrBar_pos : 0 < st.rBar := by linarith [(abs_lt.mp hclose).1]
  let τ_arr : SystemSample → WithTop ℕ := fun ω ↦ sedFirstArrivalEpoch ω + 1
  have hτ_arr : IsStoppingTime epochFiltration τ_arr := isStoppingTime_sedFirstArrivalEpoch_add_one
  have hae_arr : ∀ᵐ ω ∂P, τ_arr ω ≠ ⊤ := by
    filter_upwards [ae_sedFirstArrivalEpoch_ne_top hlam hμ₁ hμ₂] with ω hfin
    obtain ⟨a₀, ha₀⟩ := WithTop.ne_top_iff_exists.mp hfin
    change sedFirstArrivalEpoch ω + 1 ≠ ⊤
    rw [← ha₀]; exact WithTop.coe_ne_top
  have hmp := measurePreserving_stoppedShiftSample hlam hμ₁ hμ₂ hτ_arr hae_arr
  let q₁ := sedFirstArrivalState st.rBar
  let B : Set SystemSample :=
    {ω₁ | hittingAfter (sedEpochChain st.rBar q₁) {(0, 0)} 0 ω₁ ≠ ⊤ ∧
      ∃ u : ℕ, (u : WithTop ℕ) ≤ hittingAfter (sedEpochChain st.rBar q₁) {(0, 0)} 0 ω₁ ∧
        1 ≤ (sedEpochChain st.rBar q₁ u ω₁).1 ∧ 1 ≤ (sedEpochChain st.rBar q₁ u ω₁).2}
  have hB_m : MeasurableSet B := by
    have hm1 : MeasurableSet {ω₁ | hittingAfter (sedEpochChain st.rBar q₁) {(0, 0)} 0 ω₁ ≠ ⊤} := by
      have h := (isStoppingTime_sedEpochEntrance st.rBar q₁ {(0, 0)}).measurableSet_eq_top.compl
      simpa only [sedEpochEntrance_apply, Set.compl_ofPred, ne_eq] using h
    have hm2 : MeasurableSet {ω₁ | ∃ u : ℕ,
        (u : WithTop ℕ) ≤ hittingAfter (sedEpochChain st.rBar q₁) {(0, 0)} 0 ω₁ ∧
          1 ≤ (sedEpochChain st.rBar q₁ u ω₁).1 ∧
          1 ≤ (sedEpochChain st.rBar q₁ u ω₁).2} := by
      rw [show {ω₁ | ∃ u : ℕ, (u : WithTop ℕ) ≤ hittingAfter (sedEpochChain st.rBar q₁)
            {(0, 0)} 0 ω₁ ∧ 1 ≤ (sedEpochChain st.rBar q₁ u ω₁).1 ∧
            1 ≤ (sedEpochChain st.rBar q₁ u ω₁).2} =
          ⋃ u : ℕ, {ω₁ | (u : WithTop ℕ) ≤ hittingAfter (sedEpochChain st.rBar q₁) {(0, 0)} 0 ω₁} ∩
            {ω₁ | 1 ≤ (sedEpochChain st.rBar q₁ u ω₁).1 ∧
              1 ≤ (sedEpochChain st.rBar q₁ u ω₁).2} by ext ω₁; simp]
      refine MeasurableSet.iUnion fun u ↦ ?_
      have htau_u : MeasurableSet
          {ω₁ | (u : WithTop ℕ) ≤ hittingAfter (sedEpochChain st.rBar q₁) {(0, 0)} 0 ω₁} := by
        rcases Nat.eq_zero_or_pos u with rfl | hu
        · convert MeasurableSet.univ using 1; ext ω₁; simp
        · let v : ℕ := u - 1
          convert (epochFiltration.le v _
            ((isStoppingTime_sedEpochEntrance st.rBar q₁ {(0, 0)}).measurableSet_le v)).compl
            using 1
          ext ω₁
          simp only [mem_ofPred_eq, mem_compl_iff, not_le, sedEpochEntrance_apply]
          cases hittingAfter (sedEpochChain st.rBar q₁) {(0, 0)} 0 ω₁ with
          | top => simp
          | coe w =>
            simp only [Nat.cast_withTop, WithTop.coe_le_coe, WithTop.coe_lt_coe]
            omega
      exact htau_u.inter ((measurable_sedEpochChain st.rBar q₁ u)
        (MeasurableSet.of_discrete (s := {q : ℕ × ℕ | 1 ≤ q.1 ∧ 1 ≤ q.2})))
    exact hm1.inter hm2
  have hae_sub : (fun ω ↦ shiftSample ((τ_arr ω).untopD 0) ω) ⁻¹' B ≤ᵐ[P]
      {ω | singleEpisodeEndEpoch st α_k ω ≠ ⊤ ∧
        1 ≤ episodeDepartures st α_k .one ω ∧ 1 ≤ episodeDepartures st α_k .two ω} := by
    filter_upwards [ae_sedFirstArrivalEpoch_ne_top hlam hμ₁ hμ₂] with ω hfin ⟨hret, u, hu, h1, h2⟩
    obtain ⟨a₀, ha₀⟩ := WithTop.ne_top_iff_exists.mp hfin
    have hshift : shiftSample ((τ_arr ω).untopD 0) ω = shiftSample (a₀ + 1) ω := by
      dsimp only [τ_arr]; rw [← ha₀]; rfl
    dsimp only at hret hu h1 h2
    rw [hshift] at hret hu h1 h2
    have hdec := (singleEpisodeRun_after_firstArrival_of_exploitOnly hexpl ω).2 a₀
      (by simpa [sedFirstArrivalEpoch_apply] using ha₀.symm)
    have hq₁_eq : routeArrival (sedDecision st.rBar (0, 0)) (0, 0) = q₁ := by
      dsimp only [q₁]; rw [sedFirstArrivalState_def]; cases sedDecision st.rBar (0, 0) <;> rfl
    have hch : sedEpochChain st.rBar q₁ = exploitChain st.rBar q₁ := by
      ext n ω' : 2; exact (exploitChain_eq_sedEpochChain st.rBar q₁ n ω').symm
    rw [hq₁_eq, ← hch] at hdec
    have hend_fin : singleEpisodeEndEpoch st α_k ω ≠ ⊤ := by
      rw [hdec.2.2]
      obtain ⟨U, hU⟩ := WithTop.ne_top_iff_exists.mp hret
      rw [← hU]; exact WithTop.coe_ne_top
    have hm_le : ((a₀ + 1 + u : ℕ) : WithTop ℕ) ≤ singleEpisodeEndEpoch st α_k ω := by
      rw [hdec.2.2, Nat.cast_add]
      exact add_le_add_right hu ((a₀ + 1 : ℕ) : WithTop ℕ)
    have hdep1 := queueCoord_le_episodeDepartures (st := st) (α_k := α_k) (m := a₀ + 1 + u) .one
      hend_fin hm_le
    have hdep2 := queueCoord_le_episodeDepartures (st := st) (α_k := α_k) (m := a₀ + 1 + u) .two
      hend_fin hm_le
    rw [hdec.2.1 u hu] at hdep1 hdep2
    exact ⟨hend_fin, h1.trans hdep1, h2.trans hdep2⟩
  have hP_pre : P.real B ≤ P.real {ω | singleEpisodeEndEpoch st α_k ω ≠ ⊤ ∧
      1 ≤ episodeDepartures st α_k .one ω ∧ 1 ≤ episodeDepartures st α_k .two ω} := by
    rw [← hmp.measureReal_preimage hB_m.nullMeasurableSet, measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hae_sub)
  refine le_trans ?_ hP_pre
  dsimp only [B]
  rcases lt_or_ge 1 st.rBar with hr1 | hr1
  · have hq₁ : q₁ = (0, 1) := by simp [q₁, not_le.mpr hr1]
    rw [hq₁]
    set H₂ : ℕ := ⌈st.rBar⌉₊
    have hH₂ : 2 ≤ H₂ := Nat.lt_ceil.mpr (by exact_mod_cast hr1)
    set K₂ : ℕ := H₂ - 1
    have hK₂ : 1 ≤ K₂ := by omega
    have hK₂_lt : (K₂ : ℝ) < st.rBar := Nat.lt_ceil.mp (by omega)
    have hH₂_ge : st.rBar ≤ (H₂ : ℝ) := Nat.le_ceil st.rBar
    have hstep_arr : ∀ j, 1 ≤ j → j < K₂ →
        sedMarkStep st.rBar (0, j) .arrival = (0, j + 1) := fun j _ hjK ↦ by
      have hjr : (j : ℝ) + 1 < st.rBar := by
        have hj1 : (j + 1 : ℕ) ≤ K₂ := hjK
        exact lt_of_le_of_lt (by exact_mod_cast hj1) hK₂_lt
      have hdec : sedDecision st.rBar (0, j) = .two := by
        rw [sedDecision_eq_two_iff]; simpa using hjr
      simp [sedMarkStep_arrival, hdec]
    have hstep_srv : ∀ j, 1 ≤ j → j < K₂ →
        (EventMark.serviceOne = EventMark.serviceOne →
          sedMarkStep st.rBar (0, j) .serviceTwo = (0, j - 1)) ∧
        (EventMark.serviceOne = EventMark.serviceTwo →
          sedMarkStep st.rBar (0, j) .serviceOne = (0, j - 1)) :=
      fun j _ _ ↦ ⟨fun _ ↦ by simp, fun h ↦ absurd h (by simp)⟩
    have hstep_idle : ∀ j, 1 ≤ j → j ≤ K₂ →
        sedMarkStep st.rBar (0, j) .serviceOne = (0, j) := fun j _ _ ↦ by simp
    have hdec_K : sedDecision st.rBar (0, K₂) = .one := by
      rw [sedDecision_eq_one_iff]
      have hcast : ((K₂ : ℝ) + 1) = (H₂ : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ H₂)
      simpa [hcast] using hH₂_ge
    have hK_arr : sedMarkStep st.rBar (0, K₂) .arrival = (1, K₂) := by
      simp [sedMarkStep_arrival, hdec_K]
    have hex := probReal_sed_excursion_ge hlam hμ₁ hμ₂ hstab hrBar_pos
      (fun j ↦ (0, j)) Prod.snd .serviceOne (by simp) (μActive := μ₂) (μIdle := μ₁)
      (by rw [totalRate_apply]; ring)
      (by simp [eventMarkWeight_serviceOne, totalRate_apply])
      hμ₁ hμ₂ K₂ hK₂ rfl (fun _ ↦ rfl)
      (fun _ _ h ↦ (Prod.mk.inj h).2) hstep_arr hstep_srv hstep_idle
      (fun q hq ↦ by rw [hq, hK_arr]; exact ⟨le_rfl, hK₂⟩)
    refine (vStar_le_excursion_gt_one hlam hμ₁ hμ₂ hr1 hclose).trans (le_trans ?_ hex)
    rw [mul_comm (lam / (lam + μ₂))]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact mm1ReachProb_antitone (div_pos hlam hμ₂) hK₂ (by change 1 ≤ H₂; omega)
      (Nat.sub_le _ 1 : K₂ ≤ H₂)
  · have hq₁ : q₁ = (1, 0) := by simp [q₁, hr1]
    rw [hq₁]
    set H₁ : ℕ := ⌈1 / st.rBar⌉₊
    set K₁ : ℕ := ⌊1 / st.rBar⌋₊
    have hinv_ge : 1 ≤ 1 / st.rBar := (one_le_div hrBar_pos).mpr hr1
    have hK₁ : 1 ≤ K₁ := Nat.le_floor (by exact_mod_cast hinv_ge)
    have hK₁_le : (K₁ : ℝ) ≤ 1 / st.rBar := Nat.floor_le (by positivity)
    have hinv_lt : 1 / st.rBar < (K₁ : ℝ) + 1 := Nat.lt_floor_add_one (1 / st.rBar)
    have hK₁_le_H₁ : K₁ ≤ H₁ := Nat.floor_le_ceil (1 / st.rBar)
    have hstep_arr : ∀ j, 1 ≤ j → j < K₁ →
        sedMarkStep st.rBar (j, 0) .arrival = (j + 1, 0) := fun j _ hjK ↦ by
      have hjr : st.rBar ≤ 1 / ((j : ℝ) + 1) := by
        have hj1 : ((j : ℝ) + 1) ≤ (K₁ : ℝ) := by exact_mod_cast (hjK : j + 1 ≤ K₁)
        rw [le_div_iff₀ (by positivity)]
        calc
          st.rBar * ((j : ℝ) + 1) ≤ st.rBar * (1 / st.rBar) :=
            mul_le_mul_of_nonneg_left (hj1.trans hK₁_le) hrBar_pos.le
          _ = 1 := mul_div_cancel₀ 1 hrBar_pos.ne'
      have hdec : sedDecision st.rBar (j, 0) = .one := by
        rw [sedDecision_eq_one_iff]; simpa using hjr
      simp [sedMarkStep_arrival, hdec]
    have hstep_srv : ∀ j, 1 ≤ j → j < K₁ →
        (EventMark.serviceTwo = EventMark.serviceOne →
          sedMarkStep st.rBar (j, 0) .serviceTwo = (j - 1, 0)) ∧
        (EventMark.serviceTwo = EventMark.serviceTwo →
          sedMarkStep st.rBar (j, 0) .serviceOne = (j - 1, 0)) :=
      fun j _ _ ↦ ⟨fun h ↦ absurd h (by simp), fun _ ↦ by simp⟩
    have hstep_idle : ∀ j, 1 ≤ j → j ≤ K₁ →
        sedMarkStep st.rBar (j, 0) .serviceTwo = (j, 0) := fun j _ _ ↦ by simp
    have hdec_K : sedDecision st.rBar (K₁, 0) = .two := by
      rw [sedDecision_eq_two_iff]
      simp only [Nat.cast_zero, zero_add, div_lt_iff₀ (by positivity : (0 : ℝ) < (K₁ : ℝ) + 1)]
      have hmul := (div_lt_iff₀ hrBar_pos).mp hinv_lt
      linarith
    have hK_arr : sedMarkStep st.rBar (K₁, 0) .arrival = (K₁, 1) := by
      simp [sedMarkStep_arrival, hdec_K]
    have hex := probReal_sed_excursion_ge hlam hμ₁ hμ₂ hstab hrBar_pos
      (fun j ↦ (j, 0)) Prod.fst .serviceTwo (by simp) (μActive := μ₁) (μIdle := μ₂)
      (totalRate_apply lam μ₁ μ₂).symm
      (by simp [eventMarkWeight_serviceTwo, totalRate_apply])
      hμ₂ hμ₁ K₁ hK₁ rfl (fun _ ↦ rfl)
      (fun _ _ h ↦ (Prod.mk.inj h).1) hstep_arr hstep_srv hstep_idle
      (fun q hq ↦ by rw [hq, hK_arr]; exact ⟨hK₁, le_rfl⟩)
    refine (vStar_le_excursion_le_one hlam hμ₁ hμ₂ hclose).trans (le_trans ?_ hex)
    rw [mul_comm (lam / (lam + μ₁))]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact mm1ReachProb_antitone (div_pos hlam hμ₁) hK₁ (hK₁.trans hK₁_le_H₁) hK₁_le_H₁

/-- **Conditional good-episode departure lower bound**:
for every $k \ge 1$, conditionally on $\mathcal{F}_{k-1}$, both servers generate at least one
departure in episode $k$ with probability at least $v^* \mathbf{1}_{\{|\bar{r}_k - r^*| < r^*/2\}}$
almost surely. -/
theorem lem_at_least_one_departure {lam μ₁ μ₂ μMin μMax : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hMin : 0 < μMin) (hMinMax : μMin < μMax)
    (α : ℕ → ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᵐ ω ∂(systemMeasure lam μ₁ μ₂),
      ({ω' | |lasedRBar μMin μMax α k ω' - rStar μ₁ μ₂| < rStar μ₁ μ₂ / 2}).indicator
        (fun _ ↦ vStar lam μ₁ μ₂) ω ≤
        (systemMeasure lam μ₁ μ₂)[
          (goodEpisodeEvent μMin μMax α k).indicator (fun _ ↦ (1 : ℝ)) |
          episodeFiltration μMin μMax α (k - 1)] ω := by
  let P := systemMeasure lam μ₁ μ₂
  let E_sing : Set (LasedSummary × SystemSample) :=
    {p | singleEpisodeEndEpoch p.1 (α k) p.2 ≠ ⊤ ∧
      1 ≤ episodeDepartures p.1 (α k) .one p.2 ∧
      1 ≤ episodeDepartures p.1 (α k) .two p.2}
  have hE_sing_m : MeasurableSet E_sing :=
    ((measurable_singleEpisodeEndEpoch_uncurry (α k))
        (measurableSet_singleton ⊤).compl).inter
      (measurableSet_singleEpisode_bothDepartures_uncurry (α k))
  let g : LasedSummary × SystemSample → ℝ := E_sing.indicator (fun _ ↦ 1)
  have hg_m : StronglyMeasurable g := (measurable_const.indicator hE_sing_m).stronglyMeasurable
  have hg_bdd : ∀ p, |g p| ≤ 1 := fun p ↦ by
    dsimp only [g, Set.indicator]; split_ifs <;> norm_num
  have hfin_k := ae_episodeStartEpoch_ne_top hlam hμ₁ hμ₂ hstab hMin hMinMax α k hk
  have hce := condExp_singleEpisode_eq_integral hlam hμ₁ hμ₂ α hk hfin_k hg_m hg_bdd
  have hpt_eq : (goodEpisodeEvent μMin μMax α k).indicator (fun _ ↦ (1 : ℝ)) =
      fun ω ↦ if episodeStartEpoch μMin μMax α k ω ≠ ⊤ then
        g (lasedSummaryAt μMin μMax α k ω,
          shiftSample ((episodeStartEpoch μMin μMax α k ω).untopD 0) ω)
      else 0 := by
    ext ω
    by_cases hfk : episodeStartEpoch μMin μMax α k ω = ⊤
    · have hfk1 : episodeStartEpoch μMin μMax α (k + 1) ω = ⊤ :=
        top_le_iff.mp (hfk ▸ episodeStartEpoch_mono μMin μMax α k ω)
      have hn : ω ∉ goodEpisodeEvent μMin μMax α k := by
        simp [goodEpisodeEvent_def, lasedEpDepartures_def, hfk1]
      rw [Set.indicator_of_notMem hn, ite_eq_right_iff.mpr fun h ↦ absurd hfk h]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hfk h]
      set st := lasedSummaryAt μMin μMax α k ω
      set ω' := shiftSample ((episodeStartEpoch μMin μMax α k ω).untopD 0) ω
      by_cases hend : singleEpisodeEndEpoch st (α k) ω' = ⊤
      · have hfk1 : episodeStartEpoch μMin μMax α (k + 1) ω = ⊤ := by
          by_contra h
          exact ((episodeStartEpoch_add_one_ne_top_iff hk).mp h).2 hend
        have hn1 : ω ∉ goodEpisodeEvent μMin μMax α k := by
          simp [goodEpisodeEvent_def, lasedEpDepartures_def, hfk1]
        have hn2 : (st, ω') ∉ E_sing := fun h ↦ h.1 hend
        rw [Set.indicator_of_notMem hn1]
        exact (Set.indicator_of_notMem hn2 (fun _ ↦ (1 : ℝ))).symm
      · have hfk1 : episodeStartEpoch μMin μMax α (k + 1) ω ≠ ⊤ :=
          (episodeStartEpoch_add_one_ne_top_iff hk).mpr ⟨hfk, hend⟩
        have hd1 :
            lasedEpDepartures μMin μMax α k .one ω = episodeDepartures st (α k) .one ω' := by
          simp [lasedEpDepartures_def, hfk1, st, ω']
        have hd2 :
            lasedEpDepartures μMin μMax α k .two ω = episodeDepartures st (α k) .two ω' := by
          simp [lasedEpDepartures_def, hfk1, st, ω']
        by_cases hgood : 1 ≤ episodeDepartures st (α k) .one ω' ∧
            1 ≤ episodeDepartures st (α k) .two ω'
        · have h1 : ω ∈ goodEpisodeEvent μMin μMax α k := by
            simp [goodEpisodeEvent_def, hd1, hd2, hgood]
          have h2 : (st, ω') ∈ E_sing := ⟨hend, hgood⟩
          dsimp only [g]
          rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
        · have h1 : ω ∉ goodEpisodeEvent μMin μMax α k := by
            simp [goodEpisodeEvent_def, hd1, hd2, hgood]
          have h2 : (st, ω') ∉ E_sing := fun h ↦ hgood h.2
          dsimp only [g]
          rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  rw [hpt_eq]
  filter_upwards [hfin_k, hce] with ω hω_fin hω_ce
  rw [hω_ce, ite_eq_left_iff.mpr fun h ↦ absurd hω_fin h]
  set st := lasedSummaryAt μMin μMax α k ω
  have hint_eq : ∫ ω', g (st, ω') ∂P =
      P.real {ω' | singleEpisodeEndEpoch st (α k) ω' ≠ ⊤ ∧
        1 ≤ episodeDepartures st (α k) .one ω' ∧ 1 ≤ episodeDepartures st (α k) .two ω'} := by
    let S_st : Set SystemSample :=
      {ω' | singleEpisodeEndEpoch st (α k) ω' ≠ ⊤ ∧
        1 ≤ episodeDepartures st (α k) .one ω' ∧ 1 ≤ episodeDepartures st (α k) .two ω'}
    have hS_m : MeasurableSet S_st :=
      (measurable_const.prodMk measurable_id : Measurable fun ω' ↦ (st, ω')) hE_sing_m
    have hfun : (fun ω' ↦ g (st, ω')) = S_st.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω'; simp [g, S_st, E_sing, Set.indicator]
    rw [hfun, integral_indicator_const 1 hS_m, smul_eq_mul, mul_one]
  rw [hint_eq]
  by_cases hclose : |lasedRBar μMin μMax α k ω - rStar μ₁ μ₂| < rStar μ₁ μ₂ / 2
  · rw [Set.indicator_of_mem hclose]
    have hclose' : |st.rBar - rStar μ₁ μ₂| < rStar μ₁ μ₂ / 2 := by
      simpa only [st, ← lasedRBar_def] using hclose
    by_cases hfor : min st.N₁ st.N₂ < α k
    · have hr_pos : 0 < st.rBar := by
        dsimp only [st]
        rw [← lasedRBar_def]
        exact lasedRBar_pos hMin hMinMax α k ω
      have hae_good : P {ω' | singleEpisodeEndEpoch st (α k) ω' ≠ ⊤ ∧
          1 ≤ episodeDepartures st (α k) .one ω' ∧
          1 ≤ episodeDepartures st (α k) .two ω'} = 1 := by
        have hae1 : ∀ᵐ ω' ∂P, singleEpisodeEndEpoch st (α k) ω' ≠ ⊤ :=
          ae_singleEpisodeEndEpoch_ne_top hlam hμ₁ hμ₂ hstab st hr_pos (α k)
        have hae2 : ∀ᵐ ω' ∂P, singleEpisodeEndEpoch st (α k) ω' ≠ ⊤ ∧
            1 ≤ episodeDepartures st (α k) .one ω' ∧
            1 ≤ episodeDepartures st (α k) .two ω' := hae1.mono fun ω' hfin ↦
          ⟨hfin, (forcedExploration_departures_ge hfor hfin).2.2.1,
            (forcedExploration_departures_ge hfor hfin).2.2.2.1⟩
        have hS_m' : MeasurableSet {ω' | singleEpisodeEndEpoch st (α k) ω' ≠ ⊤ ∧
            1 ≤ episodeDepartures st (α k) .one ω' ∧
            1 ≤ episodeDepartures st (α k) .two ω'} :=
          (measurable_const.prodMk measurable_id) hE_sing_m
        have hcompl0 : P {ω' | singleEpisodeEndEpoch st (α k) ω' ≠ ⊤ ∧
            1 ≤ episodeDepartures st (α k) .one ω' ∧
            1 ≤ episodeDepartures st (α k) .two ω'}ᶜ = 0 :=
          ae_iff.mp hae2
        have hsum1 := measure_add_measure_compl (μ := P) hS_m'
        rw [hcompl0, add_zero, measure_univ] at hsum1
        exact hsum1
      rw [measureReal_def, hae_good, ENNReal.toReal_one]
      exact (vStar_lt_one hlam hμ₁ hμ₂).le
    · exact singleEpisode_exploit_good_prob_ge hlam hμ₁ hμ₂ hstab (not_lt.mp hfor) hclose'
  · rw [Set.indicator_of_notMem hclose]
    exact measureReal_nonneg

private lemma abs_clip_sub_le {a b x y : ℝ} (hxa : a ≤ x) (hxb : x ≤ b) :
    |min b (max a y) - x| ≤ |y - x| := by
  rcases lt_or_ge y a with h1 | h1
  · rw [max_eq_left h1.le, min_eq_right (hxa.trans hxb), abs_of_nonpos (sub_nonpos.mpr hxa),
      abs_of_nonpos (by linarith)]
    linarith
  · rcases le_or_gt y b with h2 | h2
    · rw [max_eq_right h1, min_eq_right h2]
    · rw [max_eq_right h1, min_eq_left h2.le, abs_of_nonneg (sub_nonneg.mpr hxb),
        abs_of_nonneg (by linarith)]
      linarith

private lemma lasedCumDepartures_eq_sum {μMin μMax : ℝ} (α : ℕ → ℕ) (i : Server) :
    ∀ {k : ℕ}, 1 ≤ k → ∀ {ω : SystemSample}, episodeStartEpoch μMin μMax α k ω ≠ ⊤ →
      lasedCumDepartures μMin μMax α k i ω =
        ∑ m ∈ Finset.Icc 1 (k - 1), lasedEpDepartures μMin μMax α m i ω := by
  intro k hk ω hfin
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hk with heq | hlt
    · have hk0 : k = 0 := by omega
      subst hk0
      simp only [Nat.zero_add, Nat.sub_self, Finset.Icc_eq_empty (by omega : ¬ (1 ≤ 0)),
        Finset.sum_empty]
      cases i <;> simp
    · have hk1 : 1 ≤ k := by omega
      have hfin_k : episodeStartEpoch μMin μMax α k ω ≠ ⊤ :=
        ((episodeStartEpoch_add_one_ne_top_iff hk1).mp hfin).1
      have ih_k := ih hk1 hfin_k
      have hsub : k + 1 - 1 = k := by omega
      have hsum_s := Finset.sum_Icc_succ_top (a := 1) (b := k - 1) (by omega)
        (fun m ↦ lasedEpDepartures μMin μMax α m i ω)
      rw [Nat.sub_add_cancel hk1] at hsum_s
      rw [hsub, hsum_s, ← ih_k, lasedCumDepartures_def,
        lasedSummaryAt_succ_of_ne_top hk1 hfin]
      cases i <;> simp

private lemma probReal_rBar_bad_le {lam μ₁ μ₂ μMin μMax : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hMin : 0 < μMin) (h₁Min : μMin < μ₁)
    (h₁Max : μ₁ < μMax) (h₂Min : μMin < μ₂) (h₂Max : μ₂ < μMax) {m : ℕ} (hm : 1 ≤ m) :
    (systemMeasure lam μ₁ μ₂).real
      {ω | rStar μ₁ μ₂ / 2 ≤ |lasedRBar μMin μMax alphaThresh m ω - rStar μ₁ μ₂|} ≤
      4 * Real.exp 17 * (m : ℝ) ^ (-3 : ℝ) := by
  let P := systemMeasure lam μ₁ μ₂
  have hMinMax : μMin < μMax := h₁Min.trans h₁Max
  have hfin_m := ae_episodeStartEpoch_ne_top hlam hμ₁ hμ₂ hstab hMin hMinMax alphaThresh m hm
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have h1 : P.real {ω | rStar μ₁ μ₂ / 2 ≤
        |lasedRBar μMin μMax alphaThresh 1 ω - rStar μ₁ μ₂|} ≤ 1 :=
      (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    have hexp : (1 : ℝ) ≤ Real.exp 17 := Real.one_le_exp (by norm_num)
    simpa using h1.trans (by linarith)
  · rcases rMinParam_lt_rStar_and_rStar_lt_rMaxParam hMin h₁Min h₁Max h₂Min h₂Max with
      ⟨hrMin_lt, hrMax_gt⟩
    have hae_sub : {ω | rStar μ₁ μ₂ / 2 ≤ |lasedRBar μMin μMax alphaThresh m ω - rStar μ₁ μ₂|} ≤ᵐ[P]
        {ω | rStar μ₁ μ₂ / 2 ≤ |lasedRHat μMin μMax alphaThresh m ω - rStar μ₁ μ₂|} := by
      filter_upwards [hfin_m] with ω hω_fin hdiff
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm2
      have hj1 : 1 ≤ j + 1 := by omega
      have hbar_eq : lasedRBar μMin μMax alphaThresh (j + 1 + 1) ω =
          min (rMaxParam μMin μMax) (max (rMinParam μMin μMax)
            (lasedRHat μMin μMax alphaThresh (j + 1 + 1) ω)) := by
        rw [lasedRBar_def, lasedRHat_def, lasedSummaryAt_succ_of_ne_top hj1 hω_fin,
          updateLasedSummary_rBar, updateLasedSummary_rHat]
      rw [hbar_eq] at hdiff
      exact hdiff.trans (abs_clip_sub_le hrMin_lt.le hrMax_gt.le)
    have hmono : P.real {ω | rStar μ₁ μ₂ / 2 ≤
          |lasedRBar μMin μMax alphaThresh m ω - rStar μ₁ μ₂|} ≤
        P.real {ω | rStar μ₁ μ₂ / 2 ≤
          |lasedRHat μMin μMax alphaThresh m ω - rStar μ₁ μ₂|} :=
      ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hae_sub)
    exact hmono.trans (probReal_abs_rHat_sub_ge_half_le hlam hμ₁ hμ₂ hstab hMin hMinMax hm)

/-- **Exploration Probability Bound**: under subcritical load
$\lambda < \mu_1 + \mu_2$, $\mu_1, \mu_2 \in (\mu_{\min}, \mu_{\max})$, and the schedule
$\alpha(k) = \lceil \ln(k + 1)^4 \rceil$, for every $k \ge 1$ satisfying $k \ge 4\alpha(k)/v^* + 1$,
$\mathbb{P}(\mathcal{E}_{\mathrm{explr}}^{(k)}) \le
2 \exp(-(v^*)^2 k / 64) + 2^{10} \exp(17) (k - 1)^{-3}$. -/
theorem lem_exploration {lam μ₁ μ₂ μMin μMax : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hMin : 0 < μMin) (h₁Min : μMin < μ₁)
    (h₁Max : μ₁ < μMax) (h₂Min : μMin < μ₂) (h₂Max : μ₂ < μMax) {k : ℕ} (hk1 : 1 ≤ k)
    (hk_thresh : 4 * (alphaThresh k : ℝ) / vStar lam μ₁ μ₂ + 1 ≤ (k : ℝ)) :
    (systemMeasure lam μ₁ μ₂).real (explrEvent μMin μMax alphaThresh k) ≤
      2 * Real.exp (-(vStar lam μ₁ μ₂ ^ 2 * (k : ℝ)) / 64) +
        (2 : ℝ) ^ 10 * Real.exp 17 * ((k : ℝ) - 1) ^ (-3 : ℝ) := by
  let P := systemMeasure lam μ₁ μ₂
  have hMinMax : μMin < μMax := h₁Min.trans h₁Max
  have hk9 : 9 ≤ k := nine_le_of_alphaThresh_le hlam hμ₁ hμ₂ hk1 hk_thresh
  have hkm1 : 8 ≤ k - 1 := by omega
  have hv_pos : 0 < vStar lam μ₁ μ₂ := vStar_pos hlam hμ₁ hμ₂
  let n := k - 1
  have hn_real : (n : ℝ) = (k : ℝ) - 1 := by
    simp only [n, Nat.cast_sub hk1, Nat.cast_one]
  have hα_le : (alphaThresh k : ℝ) ≤ vStar lam μ₁ μ₂ * (n : ℝ) / 4 := by
    rw [show (n : ℝ) = (k : ℝ) - 1 from hn_real]
    have h1 := (div_le_iff₀ hv_pos).mp
      (by linarith : 4 * (alphaThresh k : ℝ) / vStar lam μ₁ μ₂ ≤ (k : ℝ) - 1)
    linarith
  let Itilde : ℕ → SystemSample → ℝ := fun m ω ↦
    if |lasedRBar μMin μMax alphaThresh m ω - rStar μ₁ μ₂| < rStar μ₁ μ₂ / 2 then 1 else 0
  let IG : ℕ → SystemSample → ℝ := fun m ↦
    (goodEpisodeEvent μMin μMax alphaThresh m).indicator (fun _ ↦ 1)
  have hItilde_m : ∀ m ≥ 1,
      StronglyMeasurable[episodeFiltration μMin μMax alphaThresh (m - 1)] (Itilde m) := by
    intro m hm
    have hrbar : Measurable[episodeFiltration μMin μMax alphaThresh (m - 1)]
        (lasedRBar μMin μMax alphaThresh m) := by
      rw [show lasedRBar μMin μMax alphaThresh m =
        LasedSummary.rBar ∘ lasedSummaryAt μMin μMax alphaThresh m from
          funext (lasedRBar_def μMin μMax alphaThresh m)]
      exact measurable_lasedSummary_rBar.comp
        (measurable_lasedSummaryAt_episodeFiltration μMin μMax alphaThresh hm)
    have hset : MeasurableSet[episodeFiltration μMin μMax alphaThresh (m - 1)]
        {ω | |lasedRBar μMin μMax alphaThresh m ω - rStar μ₁ μ₂| < rStar μ₁ μ₂ / 2} :=
      ((continuous_abs.measurable.comp (hrbar.sub_const _)) measurableSet_Iio)
    exact (StronglyMeasurable.ite hset stronglyMeasurable_const stronglyMeasurable_const)
  have hIG_m : ∀ m ≥ 1,
      StronglyMeasurable[episodeFiltration μMin μMax alphaThresh m] (IG m) := fun m hm ↦
    (measurable_const.indicator
      (measurableSet_goodEpisodeEvent_episodeFiltration
        μMin μMax alphaThresh hm)).stronglyMeasurable
  have hcop : P.real {ω | ∑ m ∈ Finset.Icc 1 n, Itilde m ω < (n : ℝ) / 2} ≤
      (2 : ℝ) ^ 9 * Real.exp 17 * ((k : ℝ) - 1) ^ (-3 : ℝ) := by
    have hprob : ∀ m ∈ Finset.Icc 1 n,
        1 - (4 * Real.exp 17) * (m : ℝ) ^ (-(3 : ℕ) : ℝ) ≤ P.real {ω | Itilde m ω = 1} := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hset_eq : {ω | Itilde m ω = 1} =
          {ω | rStar μ₁ μ₂ / 2 ≤ |lasedRBar μMin μMax alphaThresh m ω - rStar μ₁ μ₂|}ᶜ := by
        ext ω
        dsimp only [Itilde]
        simp only [mem_ofPred_eq, mem_compl_iff, not_le]
        split_ifs with h
        · exact iff_of_true rfl h
        · exact iff_of_false one_ne_zero.symm h
      have hm_amb : MeasurableSet
          {ω | rStar μ₁ μ₂ / 2 ≤ |lasedRBar μMin μMax alphaThresh m ω - rStar μ₁ μ₂|} := by
        have hrbar_m : Measurable (lasedRBar μMin μMax alphaThresh m) := by
          rw [show lasedRBar μMin μMax alphaThresh m =
            LasedSummary.rBar ∘ lasedSummaryAt μMin μMax alphaThresh m from
              funext (lasedRBar_def μMin μMax alphaThresh m)]
          exact measurable_lasedSummary_rBar.comp
            (measurable_lasedSummaryAt μMin μMax alphaThresh m)
        exact (continuous_abs.measurable.comp (hrbar_m.sub_const _)) measurableSet_Ici
      rw [hset_eq, probReal_compl_eq_one_sub hm_amb]
      have hbad := probReal_rBar_bad_le hlam hμ₁ hμ₂ hstab hMin h₁Min h₁Max h₂Min h₂Max hm1
      norm_num at hbad ⊢
      linarith
    have hc := lem_copulas (P := P) (c := 4 * Real.exp 17) (by positivity) (d := 3) (k := n)
      (by omega) hkm1
      (fun m hm ↦ ((hItilde_m m (Finset.mem_Icc.mp hm).1).mono
        ((episodeFiltration μMin μMax alphaThresh).le (m - 1))).measurable)
      (fun m _ ω ↦ by dsimp only [Itilde]; split_ifs <;> simp) hprob
    refine hc.trans_eq ?_
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (9 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk9
      linarith
    rw [show (n : ℝ) = (k : ℝ) - 1 from hn_real, Real.rpow_neg hk1_pos.le]
    norm_num
    field_simp [hk1_pos.ne']
    ring
  let D : ℕ → SystemSample → ℝ := fun t ω ↦
    Itilde (t + 1) ω * IG (t + 1) ω -
      P[fun ω' ↦ Itilde (t + 1) ω' * IG (t + 1) ω' | episodeFiltration μMin μMax alphaThresh t] ω
  let Y : ℕ → SystemSample → ℝ := fun i ω ↦ match i with | 0 => 0 | t + 1 => -D t ω
  let b : ℕ → ℝ≥0 := fun i ↦ match i with | 0 => 0 | _ + 1 => 1
  have hXY_prod_m : ∀ t, StronglyMeasurable[episodeFiltration μMin μMax alphaThresh (t + 1)]
      (fun ω ↦ Itilde (t + 1) ω * IG (t + 1) ω) := fun t ↦
    ((hItilde_m (t + 1) (by omega)).mono
      ((episodeFiltration μMin μMax alphaThresh).mono (Nat.le_succ t))).mul
      (hIG_m (t + 1) (by omega))
  have hXY_bdd : ∀ t ω, 0 ≤ Itilde (t + 1) ω * IG (t + 1) ω ∧
      Itilde (t + 1) ω * IG (t + 1) ω ≤ 1 := fun t ω ↦ by
    dsimp only [Itilde, IG, Set.indicator]
    split_ifs <;> norm_num
  have hXY_int : ∀ t, Integrable (fun ω ↦ Itilde (t + 1) ω * IG (t + 1) ω) P := fun t ↦
    Integrable.of_bound
      ((hXY_prod_m t).mono
        ((episodeFiltration μMin μMax alphaThresh).le (t + 1))).aestronglyMeasurable
      1 (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hXY_bdd t ω).1]; exact (hXY_bdd t ω).2)
  have hY_adp : StronglyAdapted (episodeFiltration μMin μMax alphaThresh) Y := by
    intro i
    cases i with
    | zero => exact stronglyMeasurable_const
    | succ t =>
      refine ((hXY_prod_m t).sub (stronglyMeasurable_condExp.mono
        ((episodeFiltration μMin μMax alphaThresh).mono (Nat.le_succ t)))).neg
  have hY_bdd : ∀ i < n + 1, ∀ᵐ ω ∂P, |Y i ω| ≤ (b i : ℝ) := by
    intro i _
    cases i with
    | zero => exact Eventually.of_forall fun ω ↦ by simp [Y, b]
    | succ t =>
      have hce0 : (0 : SystemSample → ℝ) ≤ᵐ[P] P[fun ω' ↦ Itilde (t + 1) ω' * IG (t + 1) ω' |
          episodeFiltration μMin μMax alphaThresh t] :=
        condExp_nonneg (Eventually.of_forall fun ω ↦ (hXY_bdd t ω).1)
      have hce1 : P[fun ω' ↦ Itilde (t + 1) ω' * IG (t + 1) ω' |
            episodeFiltration μMin μMax alphaThresh t] ≤ᵐ[P]
          P[fun _ ↦ (1 : ℝ) | episodeFiltration μMin μMax alphaThresh t] :=
        condExp_mono (hXY_int t) (integrable_const 1)
          (Eventually.of_forall fun ω ↦ (hXY_bdd t ω).2)
      rw [condExp_const ((episodeFiltration μMin μMax alphaThresh).le t) (1 : ℝ)] at hce1
      filter_upwards [hce0, hce1] with ω h0 h1
      rw [Pi.zero_apply] at h0
      dsimp only [Y, D, b]
      rw [NNReal.coe_one, abs_neg, abs_le]
      exact ⟨by linarith [(hXY_bdd t ω).1], by linarith [(hXY_bdd t ω).2]⟩
  have hY_mean0 : ∫ ω, Y 0 ω ∂P = 0 := by simp [Y]
  have hY_mean : ∀ i < n + 1 - 1,
      P[Y (i + 1) | episodeFiltration μMin μMax alphaThresh i] =ᵐ[P] 0 := by
    intro i _
    change P[fun ω ↦ -D i ω | episodeFiltration μMin μMax alphaThresh i] =ᵐ[P] 0
    have hD_int : Integrable (D i) P := (hXY_int i).sub integrable_condExp
    have hneg : P[fun ω ↦ -D i ω | episodeFiltration μMin μMax alphaThresh i] =ᵐ[P]
        -P[D i | episodeFiltration μMin μMax alphaThresh i] := condExp_neg (D i) _
    have hD0 : P[D i | episodeFiltration μMin μMax alphaThresh i] =ᵐ[P] 0 := by
      have hsub : P[D i | episodeFiltration μMin μMax alphaThresh i] =ᵐ[P]
          P[fun ω' ↦ Itilde (i + 1) ω' * IG (i + 1) ω' |
            episodeFiltration μMin μMax alphaThresh i] -
          P[P[fun ω' ↦ Itilde (i + 1) ω' * IG (i + 1) ω' |
              episodeFiltration μMin μMax alphaThresh i] |
            episodeFiltration μMin μMax alphaThresh i] :=
        condExp_sub (hXY_int i) integrable_condExp _
      have hce_id : P[P[fun ω' ↦ Itilde (i + 1) ω' * IG (i + 1) ω' |
            episodeFiltration μMin μMax alphaThresh i] |
          episodeFiltration μMin μMax alphaThresh i] =ᵐ[P]
          P[fun ω' ↦ Itilde (i + 1) ω' * IG (i + 1) ω' |
            episodeFiltration μMin μMax alphaThresh i] :=
        EventuallyEq.of_eq (condExp_of_stronglyMeasurable
          ((episodeFiltration μMin μMax alphaThresh).le i) stronglyMeasurable_condExp
          integrable_condExp)
      refine hsub.trans ?_
      filter_upwards [hce_id] with ω hω
      simp only [Pi.sub_apply, hω, sub_self, Pi.zero_apply]
    filter_upwards [hneg, hD0] with ω h1 h2
    simp only [Pi.neg_apply, Pi.zero_apply] at h1 h2 ⊢
    rw [h1, h2, neg_zero]
  set ε : ℝ := vStar lam μ₁ μ₂ * (n : ℝ) / 4
  have hε0 : 0 ≤ ε := by positivity
  have hazuma := TauCeti.Probability.measureReal_sum_range_ge_le_of_bounded_martingale_differences
    (μ := P) (ℱ := episodeFiltration μMin μMax alphaThresh) hY_adp (n + 1) hY_bdd hY_mean0
    hY_mean hε0
  have hsum_Y_eq : ∀ ω, ∑ i ∈ Finset.range (n + 1), Y i ω =
      -∑ t ∈ Finset.range n, D t ω := fun ω ↦ by
    rw [Finset.sum_range_succ']
    simp [Y, Finset.sum_neg_distrib]
  have hsum_b_eq : ∑ i ∈ Finset.range (n + 1), (b i : ℝ) ^ 2 = (n : ℝ) := by
    rw [Finset.sum_range_succ']
    simp [b]
  have hce_lower_ae : ∀ᵐ ω ∂P, ∀ t ∈ Finset.range n,
      Itilde (t + 1) ω * vStar lam μ₁ μ₂ ≤
        P[fun ω' ↦ Itilde (t + 1) ω' * IG (t + 1) ω' |
          episodeFiltration μMin μMax alphaThresh t] ω := by
    refine (ae_all_iff.mpr fun t ↦ ?_).mono fun ω h t _ ↦ h t
    have hmul_ce : P[fun ω' ↦ Itilde (t + 1) ω' * IG (t + 1) ω' |
          episodeFiltration μMin μMax alphaThresh t] =ᵐ[P]
        fun ω ↦ Itilde (t + 1) ω *
          P[IG (t + 1) | episodeFiltration μMin μMax alphaThresh t] ω := by
      refine condExp_mul_of_stronglyMeasurable_left (hItilde_m (t + 1) (by omega))
        (hXY_int t) ?_
      exact Integrable.of_bound
        ((hIG_m (t + 1) (by omega)).mono
          ((episodeFiltration μMin μMax alphaThresh).le (t + 1))).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ by
          dsimp only [IG, Set.indicator]; split_ifs <;> norm_num)
    have hdep := lem_at_least_one_departure hlam hμ₁ hμ₂ hstab hMin hMinMax alphaThresh (k := t + 1)
      (by omega)
    filter_upwards [hmul_ce, hdep] with ω h1 h2
    simp only [Nat.add_sub_cancel] at h1 h2
    rw [h1]
    have hIt_nn : 0 ≤ Itilde (t + 1) ω := by dsimp only [Itilde]; split_ifs <;> norm_num
    have hprod_eq : Itilde (t + 1) ω * vStar lam μ₁ μ₂ =
        Itilde (t + 1) ω * ({ω' | |lasedRBar μMin μMax alphaThresh (t + 1) ω' - rStar μ₁ μ₂| <
          rStar μ₁ μ₂ / 2}).indicator (fun _ ↦ vStar lam μ₁ μ₂) ω := by
      by_cases h : |lasedRBar μMin μMax alphaThresh (t + 1) ω - rStar μ₁ μ₂| < rStar μ₁ μ₂ / 2
      · rw [Set.indicator_of_mem h]
      · dsimp only [Itilde]
        rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h,
          Set.indicator_of_notMem (by simpa only [Set.mem_ofPred_eq] using h),
          zero_mul, mul_zero]
    rw [hprod_eq]
    exact mul_le_mul_of_nonneg_left h2 hIt_nn
  have hIcc_map : Finset.Icc 1 n = (Finset.range n).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk,
      Nat.succ_eq_add_one]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨m - 1, by omega, by omega⟩, fun ⟨x, hx, hm⟩ ↦ ⟨by omega, by omega⟩⟩
  have hae_azuma_sub : {ω | ∑ m ∈ Finset.Icc 1 n, IG m ω < (alphaThresh k : ℝ) ∧
        (n : ℝ) / 2 ≤ ∑ m ∈ Finset.Icc 1 n, Itilde m ω} ≤ᵐ[P]
      {ω | ε ≤ ∑ i ∈ Finset.range (n + 1), Y i ω} := by
    filter_upwards [hce_lower_ae] with ω hce ⟨hIG_lt, hIt_ge⟩
    simp only [hsum_Y_eq, le_neg]
    have hsum_IG : ∑ t ∈ Finset.range n, Itilde (t + 1) ω * IG (t + 1) ω ≤
        ∑ m ∈ Finset.Icc 1 n, IG m ω := by
      rw [hIcc_map, Finset.sum_map]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      dsimp only [Itilde, IG, Set.indicator, Function.Embedding.coeFn_mk]
      split_ifs <;> norm_num
    have hsum_ce : ∑ t ∈ Finset.range n, Itilde (t + 1) ω * vStar lam μ₁ μ₂ ≤
        ∑ t ∈ Finset.range n,
          P[fun ω' ↦ Itilde (t + 1) ω' * IG (t + 1) ω' |
            episodeFiltration μMin μMax alphaThresh t] ω :=
      Finset.sum_le_sum fun t ht ↦ hce t ht
    have hsum_It : vStar lam μ₁ μ₂ * ((n : ℝ) / 2) ≤
        ∑ t ∈ Finset.range n, Itilde (t + 1) ω * vStar lam μ₁ μ₂ := by
      rw [← Finset.sum_mul, mul_comm (vStar lam μ₁ μ₂)]
      refine mul_le_mul_of_nonneg_right ?_ hv_pos.le
      rwa [hIcc_map, Finset.sum_map] at hIt_ge
    have hD_sum : ∑ t ∈ Finset.range n, D t ω =
        ∑ t ∈ Finset.range n, Itilde (t + 1) ω * IG (t + 1) ω -
          ∑ t ∈ Finset.range n,
            P[fun ω' ↦ Itilde (t + 1) ω' * IG (t + 1) ω' |
              episodeFiltration μMin μMax alphaThresh t] ω := by
      simp only [D, Finset.sum_sub_distrib]
    have h2ε : vStar lam μ₁ μ₂ * ((n : ℝ) / 2) = 2 * ε := by dsimp only [ε]; ring
    linarith
  have hP_azuma : P.real {ω | ∑ m ∈ Finset.Icc 1 n, IG m ω < (alphaThresh k : ℝ) ∧
        (n : ℝ) / 2 ≤ ∑ m ∈ Finset.Icc 1 n, Itilde m ω} ≤
      Real.exp (-(vStar lam μ₁ μ₂ ^ 2 * (k : ℝ)) / 64) := by
    have hmono : P.real {ω | ∑ m ∈ Finset.Icc 1 n, IG m ω < (alphaThresh k : ℝ) ∧
          (n : ℝ) / 2 ≤ ∑ m ∈ Finset.Icc 1 n, Itilde m ω} ≤
        P.real {ω | ε ≤ ∑ i ∈ Finset.range (n + 1), Y i ω} :=
      ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hae_azuma_sub)
    refine hmono.trans (hazuma.trans ?_)
    rw [hsum_b_eq]
    refine Real.exp_le_exp.mpr ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hhalf : (k : ℝ) / 2 ≤ (n : ℝ) := by
      rw [show (n : ℝ) = (k : ℝ) - 1 from hn_real]
      have : (9 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk9
      linarith
    have heq_exp : -ε ^ 2 / (2 * (n : ℝ)) = -(vStar lam μ₁ μ₂ ^ 2 * (n : ℝ)) / 32 := by
      dsimp only [ε]
      field_simp [hn_pos.ne']
      ring
    rw [heq_exp]
    nlinarith [sq_nonneg (vStar lam μ₁ μ₂)]
  have hP_sum_IG : P.real {ω | ∑ m ∈ Finset.Icc 1 n, IG m ω < (alphaThresh k : ℝ)} ≤
      Real.exp (-(vStar lam μ₁ μ₂ ^ 2 * (k : ℝ)) / 64) +
        (2 : ℝ) ^ 9 * Real.exp 17 * ((k : ℝ) - 1) ^ (-3 : ℝ) := by
    have hsub : {ω | ∑ m ∈ Finset.Icc 1 n, IG m ω < (alphaThresh k : ℝ)} ⊆
        {ω | ∑ m ∈ Finset.Icc 1 n, IG m ω < (alphaThresh k : ℝ) ∧
          (n : ℝ) / 2 ≤ ∑ m ∈ Finset.Icc 1 n, Itilde m ω} ∪
        {ω | ∑ m ∈ Finset.Icc 1 n, Itilde m ω < (n : ℝ) / 2} := fun ω hω ↦ by
      by_cases hIt : (n : ℝ) / 2 ≤ ∑ m ∈ Finset.Icc 1 n, Itilde m ω
      · exact Or.inl ⟨hω, hIt⟩
      · exact Or.inr (not_le.mp hIt)
    exact (measureReal_mono hsub).trans
      ((measureReal_union_le _ _).trans (add_le_add hP_azuma hcop))
  have hfin_k := ae_episodeStartEpoch_ne_top hlam hμ₁ hμ₂ hstab hMin hMinMax alphaThresh k hk1
  have hP_Ni : ∀ i : Server,
      P.real {ω | lasedCumDepartures μMin μMax alphaThresh k i ω < alphaThresh k} ≤
        P.real {ω | ∑ m ∈ Finset.Icc 1 n, IG m ω < (alphaThresh k : ℝ)} := fun i ↦ by
    have hae_i : {ω | lasedCumDepartures μMin μMax alphaThresh k i ω < alphaThresh k} ≤ᵐ[P]
        {ω | ∑ m ∈ Finset.Icc 1 n, IG m ω < (alphaThresh k : ℝ)} := by
      filter_upwards [hfin_k] with ω hω_fin hlt
      have hsum_eq := lasedCumDepartures_eq_sum (μMin := μMin) (μMax := μMax) alphaThresh i hk1
        hω_fin
      have hle_sum : ∑ m ∈ Finset.Icc 1 n, IG m ω ≤
          (lasedCumDepartures μMin μMax alphaThresh k i ω : ℝ) := by
        rw [hsum_eq]; push_cast
        refine Finset.sum_le_sum fun m _ ↦ ?_
        dsimp only [IG, Set.indicator]
        split_ifs with hm
        · rw [goodEpisodeEvent_def, Set.mem_ofPred_eq] at hm
          have : 1 ≤ lasedEpDepartures μMin μMax alphaThresh m i ω := by
            cases i <;> [exact hm.1; exact hm.2]
          exact_mod_cast this
        · exact Nat.cast_nonneg _
      have hlt' : (lasedCumDepartures μMin μMax alphaThresh k i ω : ℝ) < (alphaThresh k : ℝ) := by
        exact_mod_cast hlt
      linarith
    exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hae_i)
  have hsplit_explr : explrEvent μMin μMax alphaThresh k ⊆
      {ω | lasedCumDepartures μMin μMax alphaThresh k .one ω < alphaThresh k} ∪
      {ω | lasedCumDepartures μMin μMax alphaThresh k .two ω < alphaThresh k} := fun ω hω ↦ by
    simpa [explrEvent_def, min_lt_iff] using hω
  refine (measureReal_mono hsplit_explr).trans ((measureReal_union_le _ _).trans ?_)
  linarith [hP_Ni .one, hP_Ni .two, hP_sum_IG]

end Papers.arxiv_2609_06881

end
