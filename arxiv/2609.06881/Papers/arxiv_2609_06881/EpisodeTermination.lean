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

public import Papers.arxiv_2609_06881.LASEDRegretSplit
public import Papers.arxiv_2609_06881.SEDBusyReturnMoments

/-!
# Single-Episode Termination and Good-Episode Event Measurability

Establishes almost-sure termination of forced-exploration phases (`ae_forcedExplEndEpoch_ne_top`)
and single $\mathrm{LASED}$ episodes (`ae_singleEpisodeEndEpoch_ne_top`), defines the good-episode
event $\mathcal{G}^{(k)} = \{Z_1^{(k)} \wedge Z_2^{(k)} \ge 1\}$,
and proves its measurability with respect to the episode filtration $\mathcal{F}_k$ for
`arXiv:2609.06881v1`, verified under standard Lean axioms.

## Main declarations

`ae_forcedExplEndEpoch_ne_top`, `ae_singleEpisodeEndEpoch_ne_top`, `goodEpisodeEvent`,
`goodEpisodeEvent_def`, `measurableSet_goodEpisodeEvent_episodeFiltration`.

## Source correspondence

* `\label{sec:exploration}`, `\label{eq:def_good_episode}` (`ProofOutline.tex`):
  `ae_singleEpisodeEndEpoch_ne_top`, `goodEpisodeEvent`,
  `measurableSet_goodEpisodeEvent_episodeFiltration`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_06881

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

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

/-- Under positive rates, the forced-exploration arrival stopping epoch `forcedExplEndEpoch st a`
is almost surely finite for every summary `st` and threshold `a`. -/
theorem ae_forcedExplEndEpoch_ne_top {lam μ₁ μ₂ : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (st : LasedSummary) (a : ℕ) :
    ∀ᵐ ω ∂(systemMeasure lam μ₁ μ₂), forcedExplEndEpoch st a ω ≠ ⊤ := by
  let e₁ := max (a - st.N₁) 1
  let e₂ := max (a - st.N₂) 1
  filter_upwards [ae_tendsto_epochArrivals_atTop hlam hμ₁ hμ₂ (e₁ + e₂)] with ω ⟨m, hm⟩
  rw [forcedExplEndEpoch_def]
  exact ne_of_lt ((hittingAfter_le_of_mem (u := epochArrivals) (s := Set.Ici (e₁ + e₂))
    (Nat.zero_le m) hm).trans_lt (WithTop.coe_lt_top m))

/-- Under positive rates, $\lambda < \mu_1 + \mu_2$, and $0 < \mathrm{st}.\bar{r}$, every
single episode terminates at a finite epoch `singleEpisodeEndEpoch st a ω ≠ ⊤` almost surely. -/
theorem ae_singleEpisodeEndEpoch_ne_top {lam μ₁ μ₂ : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (st : LasedSummary) (hr : 0 < st.rBar) (a : ℕ) :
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
      have hPB : P B = 0 := by
        simpa [B, P] using ae_iff.mp (ae_sedEpochEntrance_zero_ne_top hlam hμ₁ hμ₂ hstab hr q)
      have hPB' : P (shiftSample m₀ ⁻¹' B) = 0 := by
        rw [← Measure.map_apply (measurable_shiftSample m₀) hB_m,
          (measurePreserving_shiftSample hlam hμ₁ hμ₂ m₀).map_eq, hPB]
      rw [hind, hPB', mul_zero]
  by_cases hfor : min st.N₁ st.N₂ < a
  · have harr_fin : ∀ᵐ ω ∂P, forcedExplEndEpoch st a ω ≠ ⊤ :=
      ae_forcedExplEndEpoch_ne_top hlam hμ₁ hμ₂ st a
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

/-- Event $\mathcal{G}^{(k)} = \{Z_1^{(k)} \wedge Z_2^{(k)} \ge 1\}$ that both servers record at
least one departure during episode $k$. -/
def goodEpisodeEvent (μMin μMax : ℝ) (α : ℕ → ℕ) (k : ℕ) : Set SystemSample :=
  {ω | 1 ≤ lasedEpDepartures μMin μMax α k .one ω ∧
    1 ≤ lasedEpDepartures μMin μMax α k .two ω}

lemma goodEpisodeEvent_def (μMin μMax : ℝ) (α : ℕ → ℕ) (k : ℕ) :
    goodEpisodeEvent μMin μMax α k =
      {ω | 1 ≤ lasedEpDepartures μMin μMax α k .one ω ∧
        1 ≤ lasedEpDepartures μMin μMax α k .two ω} := by rfl

/-- For $m \ge 1$, the per-episode departure indicator event $\mathcal{G}^{(m)}$ belongs to the
episode filtration $\mathcal{F}_m = \mathcal{G}_{\eta_{m+1}}$. -/
theorem measurableSet_goodEpisodeEvent_episodeFiltration (μMin μMax : ℝ) (α : ℕ → ℕ) {m : ℕ}
    (hm : 1 ≤ m) :
    MeasurableSet[episodeFiltration μMin μMax α m] (goodEpisodeEvent μMin μMax α m) := by
  have hfin_m : MeasurableSet[episodeFiltration μMin μMax α m]
      {ω | episodeStartEpoch μMin μMax α (m + 1) ω ≠ ⊤} := by
    simpa only [Nat.add_sub_cancel] using
      measurableSet_episodeStartEpoch_ne_top_episodeFiltration μMin μMax α (k := m + 1) (by omega)
  have hm_curr : Measurable[episodeFiltration μMin μMax α m] (lasedSummaryAt μMin μMax α m) :=
    (measurable_lasedSummaryAt_episodeFiltration μMin μMax α hm).mono
      ((episodeFiltration μMin μMax α).mono (Nat.sub_le m 1)) le_rfl
  have hm_next :
      Measurable[episodeFiltration μMin μMax α m] (lasedSummaryAt μMin μMax α (m + 1)) := by
    simpa only [Nat.add_sub_cancel] using
      measurable_lasedSummaryAt_episodeFiltration μMin μMax α (k := m + 1) (by omega)
  have hm_pair : Measurable[episodeFiltration μMin μMax α m]
      (fun ω ↦ (lasedSummaryAt μMin μMax α m ω, lasedSummaryAt μMin μMax α (m + 1) ω)) :=
    hm_curr.prodMk hm_next
  have hm_n1 : MeasurableSet[episodeFiltration μMin μMax α m]
      {ω | (lasedSummaryAt μMin μMax α m ω).N₁ + 1 ≤
        (lasedSummaryAt μMin μMax α (m + 1) ω).N₁} := by
    let S : Set (LasedSummary × LasedSummary) := {p | p.1.N₁ + 1 ≤ p.2.N₁}
    have hS : MeasurableSet S := by
      have h1 : Measurable (fun p : LasedSummary × LasedSummary ↦ p.1.N₁ + 1) :=
        (measurable_lasedSummary_N₁.comp measurable_fst).add_const 1
      have h2 : Measurable (fun p : LasedSummary × LasedSummary ↦ p.2.N₁) :=
        measurable_lasedSummary_N₁.comp measurable_snd
      exact measurableSet_le h1 h2
    exact hm_pair hS
  have hm_n2 : MeasurableSet[episodeFiltration μMin μMax α m]
      {ω | (lasedSummaryAt μMin μMax α m ω).N₂ + 1 ≤
        (lasedSummaryAt μMin μMax α (m + 1) ω).N₂} := by
    let S : Set (LasedSummary × LasedSummary) := {p | p.1.N₂ + 1 ≤ p.2.N₂}
    have hS : MeasurableSet S := by
      have h1 : Measurable (fun p : LasedSummary × LasedSummary ↦ p.1.N₂ + 1) :=
        (measurable_lasedSummary_N₂.comp measurable_fst).add_const 1
      have h2 : Measurable (fun p : LasedSummary × LasedSummary ↦ p.2.N₂) :=
        measurable_lasedSummary_N₂.comp measurable_snd
      exact measurableSet_le h1 h2
    exact hm_pair hS
  have heq : goodEpisodeEvent μMin μMax α m =
      {ω | episodeStartEpoch μMin μMax α (m + 1) ω ≠ ⊤} ∩
        ({ω | (lasedSummaryAt μMin μMax α m ω).N₁ + 1 ≤
            (lasedSummaryAt μMin μMax α (m + 1) ω).N₁} ∩
          {ω | (lasedSummaryAt μMin μMax α m ω).N₂ + 1 ≤
            (lasedSummaryAt μMin μMax α (m + 1) ω).N₂}) := by
    ext ω
    simp only [goodEpisodeEvent_def, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro ⟨h1, h2⟩
      by_cases htop : episodeStartEpoch μMin μMax α (m + 1) ω = ⊤
      · simp [lasedEpDepartures_def, htop] at h1
      · have hst := lasedSummaryAt_succ_of_ne_top hm htop
        rw [hst, updateLasedSummary_N₁, updateLasedSummary_N₂]
        exact ⟨htop, Nat.add_le_add_left h1 _, Nat.add_le_add_left h2 _⟩
    · intro ⟨htop, h1, h2⟩
      have hst := lasedSummaryAt_succ_of_ne_top hm htop
      rw [hst] at h1 h2
      rw [updateLasedSummary_N₁] at h1
      rw [updateLasedSummary_N₂] at h2
      exact ⟨by omega, by omega⟩
  rw [heq]
  exact hfin_m.inter (hm_n1.inter hm_n2)

end Papers.arxiv_2609_06881

end
