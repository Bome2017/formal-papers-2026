module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Rascoussier, Romain Billot, Lina
   Fahed, and Christine Solnon, "Anytime Solver Evaluation with a Normalized Signed Primal
   Integral and Explicit Reference Policies - Extended Version", arXiv:2608.18288 (v3),
   https://arxiv.org/abs/2608.18288. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or licensors is implied. See README.md.
-/

public import Papers.arxiv_2608_18288.PrimalIntegral

/-!
# Reference Policies, Hierarchical Aggregation, and Companion Views (`arXiv:2608.18288v3`)

Formalizes panel-equal hierarchical aggregation, post-campaign folded analysis-time vs. frozen
snapshot reference policies, companion interpretation views (final gaps, mean and weighted
convergence curves, goal-attainment curves), the linearity area identity (together with its failure
for medians), complementarity witnesses, and threshold-grid monotonicity from Sections 3.5, 4, 5,
and Appendices A.2 and B of Florian Rascoussier, Romain Billot, Lina Fahed, and Christine Solnon,
*Anytime Solver Evaluation with a Normalized Signed Primal Integral and Explicit Reference Policies
--- Extended Version* (`arXiv:2608.18288v3`, `main.tex`).

## Main declarations

* Hierarchical panel-equal and run-equal aggregation (`§3.5`, `\label{eq:panel-equal}`):
  `Papers.arxiv_2608_18288.panelEqualMean`, `Papers.arxiv_2608_18288.runEqualMean`,
  `panelEqualMean_mem_Ioc`, `panelEqualMean_mono`, `panelEqualMean_lt_of_le_of_lt`,
  `panelEqualMean_const`, `panelEqualMean_eq_runEqualMean_of_balanced`,
  `exists_panelEqualMean_ne_runEqualMean`.
* Analysis-time (post-fold) vs. frozen reference policies (`§4.1`, `§4.2`, `§5.2`, `B.1`):
  `Papers.arxiv_2608_18288.postFoldRef`, `postFoldRef_pos`, `postFoldRef_le_frozen`,
  `postFoldRef_le_trajectory`, `ascore_postFoldRef_nonneg`, `ascoreMax_postFoldRef_nonneg`,
  `ascoreMax_postFoldRef_eq_bertholdScore`, `ascore_frozen_le_postFoldRef`,
  `ascoreMax_frozen_le_postFoldRef`, `ascore_frozen_lt_postFoldRef`,
  `ascoreMax_frozen_lt_postFoldRef`, `panelEqualMean_ascore_le_of_ref_le`,
  `panelEqualMean_ascore_lt_of_ref_lt`, `panelEqualMean_ascore_frozen_le_postFoldRef`,
  `panelEqualMean_ascore_frozen_lt_postFoldRef`, `workedRuns_two_regime_demo`.
* Companion views (`§4.3`, `\label{subsec:kit-views}`, `\label{eq:attainment}`):
  `Papers.arxiv_2608_18288.rawFinalGap?`, `Papers.arxiv_2608_18288.squeezedFinalGap`,
  `Papers.arxiv_2608_18288.meanConvergenceCurve`,
  `Papers.arxiv_2608_18288.weightedConvergenceCurve`,
  `Papers.arxiv_2608_18288.attainsRawGoal`,
  `Papers.arxiv_2608_18288.goalAttainmentCurve`, `meanConvergenceCurve_mem_Ioc`,
  `meanConvergenceCurve_antitone`, `weightedConvergenceCurve_antitone`,
  `weightedConvergenceCurve_mem_Ioc`, `goalAttainmentCurve_mem_Icc`,
  `goalAttainmentCurve_monotone_time`, `goalAttainmentCurve_monotone_goal`,
  `attainsRawGoal_eq_one_iff_exists`, `attainsRawGoal_eq_one_iff_rawExcessGap`,
  `attainsRawGoal_eq_ite_squeezed`.
* Area identity and median non-commutation (`§4.3`, `\label{eq:area-identity}`, `A.2`, `§6.1`):
  `intervalIntegrable_meanConvergenceCurve`, `intervalIntegrable_weightedConvergenceCurve`,
  `weighted_area_identity`, `mean_area_identity`, `Papers.arxiv_2608_18288.median3`,
  `exists_median3_area_identity_counterexample`.
* Complementarity and RQ3 threshold-grid monotonicity (`§4.3`, `§5.3`, `B.3`):
  `exists_equal_ascore_distinct_endpoint_and_attainment`,
  `Papers.arxiv_2608_18288.IsComplementarityContrast`,
  `Papers.arxiv_2608_18288.complementarityContrastCount`, `IsComplementarityContrast.mono`,
  `complementarityContrastCount_mono`, `complementarityContrastCount_mono_score`,
  `complementarityContrastCount_anti_gap`, `complementarityContrastCount_anti_attain`.

## Source correspondence

* `0-core-content.tex`, Section 3.5 (`\label{eq:panel-equal}`): `panelEqualMean`,
  `runEqualMean`, `panelEqualMean_eq_runEqualMean_of_balanced`,
  `exists_panelEqualMean_ne_runEqualMean`.
* `0-core-content.tex`, Sections 4.1--4.2 (`\label{subsec:metric-classic}`,
  `\label{subsec:metric-frozen}`, `\label{fig:two-regime-campaign}`) and Section 5.2 / Appendix B.1:
  `postFoldRef`, `ascore_postFoldRef_nonneg`, `ascoreMax_postFoldRef_eq_bertholdScore`,
  `ascore_frozen_lt_postFoldRef`, `workedRuns_two_regime_demo`.
* `0-core-content.tex`, Section 4.3 (`\label{subsec:kit-views}`, `\label{eq:attainment}`,
  `\label{eq:area-identity}`, `\label{fig:kit-companion}`) and Appendix A.2: `rawFinalGap?`,
  `squeezedFinalGap`, `meanConvergenceCurve`, `weightedConvergenceCurve`, `attainsRawGoal`,
  `goalAttainmentCurve`, `weighted_area_identity`, `mean_area_identity`, `median3`,
  `exists_median3_area_identity_counterexample`,
  `exists_equal_ascore_distinct_endpoint_and_attainment`.
* `0-core-content.tex`, Section 5.3 and `1-appendices.tex`, Appendix B.3
  (`\label{tab:rq3-threshold-sensitivity}`): `IsComplementarityContrast`,
  `complementarityContrastCount`, `complementarityContrastCount_mono`.
-/

public section

namespace Papers.arxiv_2608_18288

/-! ### Private Helpers -/

private lemma lt_sum_div_card {α : Type*} {s : Finset α} (hs : s.Nonempty) {f : α → ℝ}
    {a : ℝ} (h : ∀ x ∈ s, a < f x) : a < (∑ x ∈ s, f x) / s.card := by
  have hcard : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  rw [lt_div_iff₀ hcard]
  have ha : a * (s.card : ℝ) = ∑ _ ∈ s, a := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [ha]
  obtain ⟨x₀, hx₀⟩ := hs
  exact Finset.sum_lt_sum (fun x hx ↦ (h x hx).le) ⟨x₀, hx₀, h x₀ hx₀⟩

private lemma sum_div_card_le {α : Type*} {s : Finset α} (hs : s.Nonempty) {f : α → ℝ}
    {b : ℝ} (h : ∀ x ∈ s, f x ≤ b) : (∑ x ∈ s, f x) / s.card ≤ b := by
  have hcard : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  rw [div_le_iff₀ hcard]
  have hb : b * (s.card : ℝ) = ∑ _ ∈ s, b := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hb]
  exact Finset.sum_le_sum h

private lemma le_sum_div_card {α : Type*} {s : Finset α} (hs : s.Nonempty) {f : α → ℝ}
    {a : ℝ} (h : ∀ x ∈ s, a ≤ f x) : a ≤ (∑ x ∈ s, f x) / s.card := by
  have hcard : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  rw [le_div_iff₀ hcard]
  have ha : a * (s.card : ℝ) = ∑ _ ∈ s, a := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [ha]
  exact Finset.sum_le_sum h

private lemma sum_div_card_lt_of_le {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {f g : α → ℝ} (hle : ∀ x ∈ s, f x ≤ g x) {x₀ : α} (hx₀ : x₀ ∈ s) (hlt : f x₀ < g x₀) :
    (∑ x ∈ s, f x) / s.card < (∑ x ∈ s, g x) / s.card := by
  have hcard : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  exact div_lt_div_of_pos_right (Finset.sum_lt_sum hle ⟨x₀, hx₀, hlt⟩) hcard

private lemma sum_div_card_const {α : Type*} {s : Finset α} (hs : s.Nonempty) (c : ℝ) :
    (∑ _ ∈ s, c) / s.card = c := by
  have hne : (s.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hs.card_pos).ne'
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _ hne]

private lemma ascore_delayed_eq (Γ t₁ z₁ zRef : ℝ) (hΓ : 0 < Γ) (ht₁ : 0 ≤ t₁)
    (ht₁Γ : t₁ ≤ Γ) (hz₁ : 0 < z₁) :
    ascore (IncumbentTrace.delayed Γ t₁ z₁ hΓ ht₁ ht₁Γ hz₁) zRef =
      (1 * t₁ + squeezedGap z₁ zRef * (Γ - t₁)) / Γ := by
  let tr := IncumbentTrace.delayed Γ t₁ z₁ hΓ ht₁ ht₁Γ hz₁
  rw [ascore_def, tr.integral_comp_trajectory (fun z ↦ extSqueezedGap z zRef)]
  have hlen : tr.events.length = 1 := by
    dsimp [tr]
    rw [IncumbentTrace.delayed_events, List.length_singleton]
  rw [IncumbentTrace.delayed_horizon, hlen, Finset.sum_range_succ, Finset.sum_range_one]
  have hs0 : tr.stateAt 0 = ⊤ := tr.stateAt_zero
  have hs1 : tr.stateAt 1 = (z₁ : WithTop ℝ) := by
    have hlt : 0 < tr.events.length := by rw [hlen]; exact Nat.zero_lt_one
    rw [tr.stateAt_succ_of_lt hlt]
    dsimp [tr]
    simp [IncumbentTrace.delayed_events]
  have ht0 : tr.timeAt 0 = 0 := tr.timeAt_zero
  have ht1' : tr.timeAt 1 = t₁ := by
    have hlt : 0 < tr.events.length := by rw [hlen]; exact Nat.zero_lt_one
    rw [tr.timeAt_succ_of_lt hlt]
    dsimp [tr]
    simp [IncumbentTrace.delayed_events]
  have ht2 : tr.timeAt 2 = Γ := by
    have h2 : (2 : ℕ) = tr.events.length + 1 := by rw [hlen]
    rw [h2, tr.timeAt_length_add_one]
    exact IncumbentTrace.delayed_horizon Γ t₁ z₁ hΓ ht₁ ht₁Γ hz₁
  rw [hs0, hs1, ht0, ht1', ht2, sub_zero, extSqueezedGap_top, extSqueezedGap_coe]

/-! ### Section 1: Panel-Equal Hierarchical Aggregation (§3.5) -/

/-- Panel-equal hierarchical arithmetic mean over panels `J`, per-panel instances `I j`, and
per-instance seed runs `R j i`, assigning equal headline weight to each panel, equal weight to
each instance within a panel, and equal weight to each run within an instance. -/
noncomputable def panelEqualMean {PJ PI PS : Type*} (J : Finset PJ) (I : PJ → Finset PI)
    (R : PJ → PI → Finset PS) (score : PJ → PI → PS → ℝ) : ℝ :=
  (∑ j ∈ J, (∑ i ∈ I j, (∑ s ∈ R j i, score j i s) / (R j i).card) / (I j).card) / J.card

theorem panelEqualMean_def {PJ PI PS : Type*} (J : Finset PJ) (I : PJ → Finset PI)
    (R : PJ → PI → Finset PS) (score : PJ → PI → PS → ℝ) :
    panelEqualMean J I R score =
      (∑ j ∈ J, (∑ i ∈ I j, (∑ s ∈ R j i, score j i s) / (R j i).card) / (I j).card) /
        J.card := by
  rfl

/-- Uniform run-equal arithmetic mean across all run triples `(j, i, s)` with `j ∈ J`,
`i ∈ I j`, and `s ∈ R j i`. -/
noncomputable def runEqualMean {PJ PI PS : Type*} (J : Finset PJ) (I : PJ → Finset PI)
    (R : PJ → PI → Finset PS) (score : PJ → PI → PS → ℝ) : ℝ :=
  (∑ j ∈ J, ∑ i ∈ I j, ∑ s ∈ R j i, score j i s) /
    ((∑ j ∈ J, ∑ i ∈ I j, (R j i).card : ℕ) : ℝ)

theorem runEqualMean_def {PJ PI PS : Type*} (J : Finset PJ) (I : PJ → Finset PI)
    (R : PJ → PI → Finset PS) (score : PJ → PI → PS → ℝ) :
    runEqualMean J I R score =
      (∑ j ∈ J, ∑ i ∈ I j, ∑ s ∈ R j i, score j i s) /
        ((∑ j ∈ J, ∑ i ∈ I j, (R j i).card : ℕ) : ℝ) := by
  rfl

/-- Range preservation for `panelEqualMean`: if every run score lies in `(-1, 1]`, then the
panel-equal mean also lies in `(-1, 1]`. -/
theorem panelEqualMean_mem_Ioc {PJ PI PS : Type*} {J : Finset PJ} {I : PJ → Finset PI}
    {R : PJ → PI → Finset PS} {score : PJ → PI → PS → ℝ}
    (hJ : J.Nonempty) (hI : ∀ j ∈ J, (I j).Nonempty)
    (hR : ∀ j ∈ J, ∀ i ∈ I j, (R j i).Nonempty)
    (hmem : ∀ j ∈ J, ∀ i ∈ I j, ∀ s ∈ R j i, score j i s ∈ Set.Ioc (-1) 1) :
    panelEqualMean J I R score ∈ Set.Ioc (-1) 1 := by
  rw [panelEqualMean_def]
  refine ⟨?_, ?_⟩
  · refine lt_sum_div_card hJ fun j hj ↦ ?_
    refine lt_sum_div_card (hI j hj) fun i hi ↦ ?_
    exact lt_sum_div_card (hR j hj i hi) fun s hs ↦ (hmem j hj i hi s hs).1
  · refine sum_div_card_le hJ fun j hj ↦ ?_
    refine sum_div_card_le (hI j hj) fun i hi ↦ ?_
    exact sum_div_card_le (hR j hj i hi) fun s hs ↦ (hmem j hj i hi s hs).2

/-- Monotonicity of `panelEqualMean` with respect to pointwise ordering of run scores. -/
theorem panelEqualMean_mono {PJ PI PS : Type*} {J : Finset PJ} {I : PJ → Finset PI}
    {R : PJ → PI → Finset PS} {score₁ score₂ : PJ → PI → PS → ℝ}
    (hJ : J.Nonempty) (hI : ∀ j ∈ J, (I j).Nonempty)
    (hR : ∀ j ∈ J, ∀ i ∈ I j, (R j i).Nonempty)
    (hle : ∀ j ∈ J, ∀ i ∈ I j, ∀ s ∈ R j i, score₁ j i s ≤ score₂ j i s) :
    panelEqualMean J I R score₁ ≤ panelEqualMean J I R score₂ := by
  rw [panelEqualMean_def, panelEqualMean_def]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun j hj ↦ ?_)
    (Nat.cast_pos.mpr hJ.card_pos).le
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i hi ↦ ?_)
    (Nat.cast_pos.mpr (hI j hj).card_pos).le
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun s hs ↦ hle j hj i hi s hs)
    (Nat.cast_pos.mpr (hR j hj i hi).card_pos).le

/-- Strict monotonicity of `panelEqualMean`: if `score₁ ≤ score₂` pointwise across all runs and
`score₁ j₀ i₀ s₀ < score₂ j₀ i₀ s₀` for at least one run `(j₀, i₀, s₀)`, then
`panelEqualMean J I R score₁ < panelEqualMean J I R score₂`. -/
theorem panelEqualMean_lt_of_le_of_lt {PJ PI PS : Type*} {J : Finset PJ} {I : PJ → Finset PI}
    {R : PJ → PI → Finset PS} {score₁ score₂ : PJ → PI → PS → ℝ}
    (hJ : J.Nonempty) (hI : ∀ j ∈ J, (I j).Nonempty)
    (hR : ∀ j ∈ J, ∀ i ∈ I j, (R j i).Nonempty)
    (hle : ∀ j ∈ J, ∀ i ∈ I j, ∀ s ∈ R j i, score₁ j i s ≤ score₂ j i s)
    {j₀ : PJ} {i₀ : PI} {s₀ : PS} (hj₀ : j₀ ∈ J) (hi₀ : i₀ ∈ I j₀) (hs₀ : s₀ ∈ R j₀ i₀)
    (hlt : score₁ j₀ i₀ s₀ < score₂ j₀ i₀ s₀) :
    panelEqualMean J I R score₁ < panelEqualMean J I R score₂ := by
  rw [panelEqualMean_def, panelEqualMean_def]
  refine sum_div_card_lt_of_le hJ (fun j hj ↦ ?_) hj₀ ?_
  · refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i hi ↦ ?_)
      (Nat.cast_pos.mpr (hI j hj).card_pos).le
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun s hs ↦ hle j hj i hi s hs)
      (Nat.cast_pos.mpr (hR j hj i hi).card_pos).le
  · refine sum_div_card_lt_of_le (hI j₀ hj₀) (fun i hi ↦ ?_) hi₀ ?_
    · exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun s hs ↦ hle j₀ hj₀ i hi s hs)
        (Nat.cast_pos.mpr (hR j₀ hj₀ i hi).card_pos).le
    · exact sum_div_card_lt_of_le (hR j₀ hj₀ i₀ hi₀) (fun s hs ↦ hle j₀ hj₀ i₀ hi₀ s hs) hs₀ hlt

/-- A constant run-level score `c` evaluates to `c` under `panelEqualMean`. -/
theorem panelEqualMean_const {PJ PI PS : Type*} (J : Finset PJ) (I : PJ → Finset PI)
    (R : PJ → PI → Finset PS) (c : ℝ)
    (hJ : J.Nonempty) (hI : ∀ j ∈ J, (I j).Nonempty)
    (hR : ∀ j ∈ J, ∀ i ∈ I j, (R j i).Nonempty) :
    panelEqualMean J I R (fun _ _ _ ↦ c) = c := by
  rw [panelEqualMean_def]
  have hinner : ∀ j ∈ J,
      (∑ i ∈ I j, (∑ _ ∈ R j i, c) / (R j i).card) / (I j).card = c := by
    intro j hj
    have hinst :
        (∑ i ∈ I j, (∑ _ ∈ R j i, c) / (R j i).card) = ∑ _ ∈ I j, c :=
      Finset.sum_congr rfl fun i hi ↦ sum_div_card_const (hR j hj i hi) c
    rw [hinst]
    exact sum_div_card_const (hI j hj) c
  rw [Finset.sum_congr rfl hinner]
  exact sum_div_card_const hJ c

/-- Balanced design equivalence: when every panel has the same positive number `m` of instances
and every instance has the same positive number `k` of runs, `panelEqualMean` equals
`runEqualMean`. -/
theorem panelEqualMean_eq_runEqualMean_of_balanced {PJ PI PS : Type*}
    (J : Finset PJ) (I : PJ → Finset PI) (R : PJ → PI → Finset PS)
    (score : PJ → PI → PS → ℝ) {m k : ℕ}
    (hJ : J.Nonempty) (hm : 0 < m) (hk : 0 < k)
    (hI : ∀ j ∈ J, (I j).card = m) (hR : ∀ j ∈ J, ∀ i ∈ I j, (R j i).card = k) :
    panelEqualMean J I R score = runEqualMean J I R score := by
  rw [panelEqualMean_def, runEqualMean_def]
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  have hJ_ne : (J.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hJ.card_pos).ne'
  have hnum :
      (∑ j ∈ J, (∑ i ∈ I j, (∑ s ∈ R j i, score j i s) / (R j i).card) / (I j).card) /
          J.card =
        (∑ j ∈ J, ∑ i ∈ I j, ∑ s ∈ R j i, score j i s) / ((J.card : ℝ) * m * k) := by
    have hinner : ∀ j ∈ J,
        (∑ i ∈ I j, (∑ s ∈ R j i, score j i s) / (R j i).card) / (I j).card =
          (∑ i ∈ I j, ∑ s ∈ R j i, score j i s) / ((m : ℝ) * k) := by
      intro j hj
      have hsub :
          (∑ i ∈ I j, (∑ s ∈ R j i, score j i s) / (R j i).card) =
            (∑ i ∈ I j, ∑ s ∈ R j i, score j i s) / k := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [hR j hj i hi]
      rw [hsub, hI j hj, div_div, mul_comm (k : ℝ) (m : ℝ)]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_div, div_div, mul_comm ((m : ℝ) * k) J.card,
      mul_assoc]
  have hden : ((∑ j ∈ J, ∑ i ∈ I j, (R j i).card : ℕ) : ℝ) = (J.card : ℝ) * m * k := by
    have hcount : (∑ j ∈ J, ∑ i ∈ I j, (R j i).card) = J.card * m * k := by
      have h1 : ∀ j ∈ J, (∑ i ∈ I j, (R j i).card) = m * k := by
        intro j hj
        rw [Finset.sum_congr rfl fun i hi ↦ hR j hj i hi, Finset.sum_const, hI j hj, smul_eq_mul]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_comm J.card (m * k),
        mul_assoc]
      ring
    rw [hcount]
    push_cast
    rfl
  rw [hnum, hden]

/-- Non-equivalence under unbalanced panels: when panels have different instance counts,
`panelEqualMean` and `runEqualMean` need not coincide, witnessed even by constant-`zRef` and empty
runs under `ascore`. -/
theorem exists_panelEqualMean_ne_runEqualMean :
    ∃ (J : Finset (Fin 2)) (I : Fin 2 → Finset (Fin 2)) (R : Fin 2 → Fin 2 → Finset Unit)
      (score : Fin 2 → Fin 2 → Unit → ℝ),
      J.Nonempty ∧ (∀ j ∈ J, (I j).Nonempty) ∧ (∀ j ∈ J, ∀ i ∈ I j, (R j i).Nonempty) ∧
        panelEqualMean J I R score ≠ runEqualMean J I R score := by
  let J : Finset (Fin 2) := Finset.univ
  let I : Fin 2 → Finset (Fin 2) := fun j ↦ if j = 0 then {0} else Finset.univ
  let R : Fin 2 → Fin 2 → Finset Unit := fun _ _ ↦ {()}
  let tr0 := IncumbentTrace.const 1 one_pos 1 one_pos
  let tr1 := IncumbentTrace.empty 1 one_pos
  let score : Fin 2 → Fin 2 → Unit → ℝ :=
    fun j _ _ ↦ if j = 0 then ascore tr0 1 else ascore tr1 1
  refine ⟨J, I, R, score, Finset.univ_nonempty, ?_, ?_, ?_⟩
  · intro j _
    by_cases hj : j = 0 <;> simp [I, hj]
  · intro _ _ _ _
    exact Finset.singleton_nonempty ()
  · have hs0 : ascore tr0 1 = 0 := ascore_const_self 1 one_pos 1 one_pos
    have hs1 : ascore tr1 1 = 1 := ascore_empty 1 one_pos 1
    have hp : panelEqualMean J I R score = 1 / 2 := by
      rw [panelEqualMean_def]
      simp [J, I, R, score, hs0, hs1, Fin.sum_univ_two]
    have hr : runEqualMean J I R score = 2 / 3 := by
      rw [runEqualMean_def]
      simp [J, I, R, score, hs0, hs1, Fin.sum_univ_two]
    rw [hp, hr]
    norm_num

/-! ### Section 2: Analysis-Time (Post-Fold) vs. Frozen Reference Policies (§4.1, §4.2, §5.2) -/

private lemma le_foldr_min_withTop_iff {l : List IncumbentEvent} {w : ℝ} :
    (w : WithTop ℝ) ≤ l.foldr (fun e acc ↦ min (e.obj : WithTop ℝ) acc) ⊤ ↔
      ∀ e ∈ l, w ≤ e.obj := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, le_min_iff, WithTop.coe_le_coe, List.mem_cons, forall_eq_or_imp,
      ih]

private lemma foldr_min_withTop_eq_top_or_exists (l : List IncumbentEvent) :
    l.foldr (fun e acc ↦ min (e.obj : WithTop ℝ) acc) ⊤ = ⊤ ∨
      ∃ e ∈ l, l.foldr (fun e acc ↦ min (e.obj : WithTop ℝ) acc) ⊤ = (e.obj : WithTop ℝ) := by
  induction l with
  | nil => left; rfl
  | cons x xs ih =>
    simp only [List.foldr_cons]
    rcases ih with htop | ⟨e, he, hval⟩
    · right
      refine ⟨x, List.mem_cons_self, ?_⟩
      rw [htop, min_top_right]
    · rcases le_total (x.obj : WithTop ℝ) (xs.foldr (fun e acc ↦ min (e.obj : WithTop ℝ) acc) ⊤)
        with hle | hge
      · right
        exact ⟨x, List.mem_cons_self, min_eq_left hle⟩
      · right
        exact ⟨e, List.mem_cons_of_mem _ he, (min_eq_right hge).trans hval⟩

private lemma finset_inf_eq_top_or_exists {ι : Type*} (S : Finset ι) (f : ι → WithTop ℝ) :
    S.inf f = ⊤ ∨ ∃ r ∈ S, S.inf f = f r := by
  induction S using Finset.cons_induction with
  | empty => left; rfl
  | cons a s ha ih =>
    rw [Finset.inf_cons]
    rcases ih with htop | ⟨r, hr, hval⟩
    · right
      refine ⟨a, Finset.mem_cons_self _ _, ?_⟩
      rw [htop, inf_top_eq]
    · rcases le_total (f a) (s.inf f) with hle | hge
      · right
        exact ⟨a, Finset.mem_cons_self _ _, inf_of_le_left hle⟩
      · right
        exact ⟨r, Finset.mem_cons_of_mem hr, (inf_of_le_right hge).trans hval⟩

/-- Post-campaign folded analysis-time reference `postFoldRef zFrozen S runs`: the minimum of
the frozen prior reference `zFrozen` and every retained incumbent objective `e.obj` across all
runs `r ∈ S` (`e ∈ (runs r).events`). -/
noncomputable def postFoldRef {ι : Type*} (zFrozen : ℝ) (S : Finset ι)
    (runs : ι → IncumbentTrace) : ℝ :=
  min zFrozen
    ((S.inf fun r ↦
      (runs r).events.foldr (fun e acc ↦ min (e.obj : WithTop ℝ) acc) ⊤).untopD zFrozen)

theorem postFoldRef_def {ι : Type*} (zFrozen : ℝ) (S : Finset ι)
    (runs : ι → IncumbentTrace) :
    postFoldRef zFrozen S runs =
      min zFrozen
        ((S.inf fun r ↦
          (runs r).events.foldr (fun e acc ↦ min (e.obj : WithTop ℝ) acc) ⊤).untopD zFrozen) := by
  rfl

/-- The post-fold reference never exceeds the frozen prior reference `zFrozen`. -/
theorem postFoldRef_le_frozen {ι : Type*} (zFrozen : ℝ) (S : Finset ι)
    (runs : ι → IncumbentTrace) :
    postFoldRef zFrozen S runs ≤ zFrozen := by
  rw [postFoldRef_def]
  exact min_le_left _ _

/-- Order characterization of `postFoldRef`: `w ≤ postFoldRef zFrozen S runs` iff `w ≤ zFrozen`
and `w ≤ e.obj` for every retained event `e` in every run `r ∈ S`. -/
theorem le_postFoldRef_iff {ι : Type*} {w zFrozen : ℝ} {S : Finset ι}
    {runs : ι → IncumbentTrace} :
    w ≤ postFoldRef zFrozen S runs ↔
      w ≤ zFrozen ∧ ∀ r ∈ S, ∀ e ∈ (runs r).events, w ≤ e.obj := by
  rw [postFoldRef_def, le_min_iff]
  constructor
  · rintro ⟨hwz, hwu⟩
    refine ⟨hwz, fun r hr e he ↦ ?_⟩
    rw [WithTop.le_untopD_iff (fun _ ↦ hwz), Finset.le_inf_iff] at hwu
    exact (le_foldr_min_withTop_iff.mp (hwu r hr)) e he
  · rintro ⟨hwz, hall⟩
    refine ⟨hwz, ?_⟩
    rw [WithTop.le_untopD_iff (fun _ ↦ hwz), Finset.le_inf_iff]
    intro r hr
    exact le_foldr_min_withTop_iff.mpr (hall r hr)

/-- Every retained incumbent objective `e.obj` in any run `r ∈ S` is bounded below by
`postFoldRef zFrozen S runs`. -/
theorem postFoldRef_le_obj {ι : Type*} (zFrozen : ℝ) (S : Finset ι)
    (runs : ι → IncumbentTrace) {r : ι} (hr : r ∈ S) {e : IncumbentEvent}
    (he : e ∈ (runs r).events) :
    postFoldRef zFrozen S runs ≤ e.obj :=
  (le_postFoldRef_iff.mp le_rfl).2 r hr e he

/-- Either `postFoldRef zFrozen S runs` equals `zFrozen`, or it is attained by a retained
incumbent objective `e.obj` of some run `r ∈ S`. -/
theorem postFoldRef_eq_frozen_or_exists {ι : Type*} (zFrozen : ℝ) (S : Finset ι)
    (runs : ι → IncumbentTrace) :
    postFoldRef zFrozen S runs = zFrozen ∨
      ∃ r ∈ S, ∃ e ∈ (runs r).events, postFoldRef zFrozen S runs = e.obj := by
  rw [postFoldRef_def]
  let V : WithTop ℝ :=
    S.inf fun r ↦ (runs r).events.foldr (fun e acc ↦ min (e.obj : WithTop ℝ) acc) ⊤
  change min zFrozen (V.untopD zFrozen) = zFrozen ∨
    ∃ r ∈ S, ∃ e ∈ (runs r).events, min zFrozen (V.untopD zFrozen) = e.obj
  rcases finset_inf_eq_top_or_exists S
      (fun r ↦ (runs r).events.foldr (fun e acc ↦ min (e.obj : WithTop ℝ) acc) ⊤)
    with htop | ⟨r, hr, hVr⟩
  · left
    change V = ⊤ at htop
    rw [htop, WithTop.untopD_top, min_self]
  · rcases foldr_min_withTop_eq_top_or_exists (runs r).events with hrun_top | ⟨e, he, hrun_eq⟩
    · left
      have hVtop : V = ⊤ := hVr.trans hrun_top
      rw [hVtop, WithTop.untopD_top, min_self]
    · have hVeq : V = (e.obj : WithTop ℝ) := hVr.trans hrun_eq
      have hVu : V.untopD zFrozen = e.obj := by
        rw [hVeq, WithTop.untopD_coe]
      rw [hVu]
      rcases le_total zFrozen e.obj with hle | hge
      · exact Or.inl (min_eq_left hle)
      · exact Or.inr ⟨r, hr, e, he, min_eq_right hge⟩

/-- `postFoldRef zFrozen S runs < zFrozen` iff at least one run `r ∈ S` produced a retained
incumbent strictly better than `zFrozen`. -/
theorem postFoldRef_lt_frozen_iff {ι : Type*} {zFrozen : ℝ} {S : Finset ι}
    {runs : ι → IncumbentTrace} :
    postFoldRef zFrozen S runs < zFrozen ↔
      ∃ r ∈ S, ∃ e ∈ (runs r).events, e.obj < zFrozen := by
  constructor
  · intro hlt
    rcases postFoldRef_eq_frozen_or_exists zFrozen S runs with heq | ⟨r, hr, e, he, heq⟩
    · exact absurd heq hlt.ne
    · exact ⟨r, hr, e, he, heq ▸ hlt⟩
  · rintro ⟨r, hr, e, he, hlt⟩
    exact lt_of_le_of_lt (postFoldRef_le_obj zFrozen S runs hr he) hlt

/-- Strict positivity of `postFoldRef` whenever the prior frozen reference `zFrozen` is strictly
positive. -/
theorem postFoldRef_pos {ι : Type*} {zFrozen : ℝ} (hz : 0 < zFrozen) (S : Finset ι)
    (runs : ι → IncumbentTrace) :
    0 < postFoldRef zFrozen S runs := by
  rcases postFoldRef_eq_frozen_or_exists zFrozen S runs with heq | ⟨r, _, e, he, heq⟩
  · rw [heq]; exact hz
  · rw [heq]; exact (runs r).objs_pos e he

/-- Within the analyzed campaign `S`, no trajectory ever beats `postFoldRef zFrozen S runs` at any
time `t : ℝ`. -/
theorem postFoldRef_le_trajectory {ι : Type*} (zFrozen : ℝ) (S : Finset ι)
    (runs : ι → IncumbentTrace) {r : ι} (hr : r ∈ S) (t : ℝ) :
    ((postFoldRef zFrozen S runs : ℝ) : WithTop ℝ) ≤ (runs r).trajectory t := by
  rw [(runs r).le_trajectory_iff]
  intro e he _
  exact WithTop.coe_le_coe.mpr (postFoldRef_le_obj zFrozen S runs hr he)

/-- Elimination of negative scores under the post-fold analysis-time reference: for every run
`r ∈ S`, `0 ≤ ascore (runs r) (postFoldRef zFrozen S runs)`. -/
theorem ascore_postFoldRef_nonneg {ι : Type*} {zFrozen : ℝ} (hz : 0 < zFrozen)
    {S : Finset ι} {runs : ι → IncumbentTrace} {r : ι} (hr : r ∈ S) :
    0 ≤ ascore (runs r) (postFoldRef zFrozen S runs) :=
  ascore_nonneg_of_le (runs r) (postFoldRef_pos hz S runs) fun t _ ↦
    postFoldRef_le_trajectory zFrozen S runs hr t

/-- Nonnegativity of `ascoreMax` under the post-fold analysis-time reference. -/
theorem ascoreMax_postFoldRef_nonneg {ι : Type*} {zFrozen : ℝ} (hz : 0 < zFrozen)
    {S : Finset ι} {runs : ι → IncumbentTrace} {r : ι} (hr : r ∈ S) :
    0 ≤ ascoreMax (runs r) (postFoldRef zFrozen S runs) :=
  ascoreMax_nonneg_of_le (runs r) (postFoldRef_pos hz S runs) fun t _ ↦
    postFoldRef_le_trajectory zFrozen S runs hr t

/-- Exact Berthold reproduction under the post-fold analysis-time reference: every run `r ∈ S`
stays above or at the folded reference, so `ascoreMax` equals `bertholdScore`. -/
theorem ascoreMax_postFoldRef_eq_bertholdScore {ι : Type*} {zFrozen : ℝ} (hz : 0 < zFrozen)
    {S : Finset ι} {runs : ι → IncumbentTrace} {r : ι} (hr : r ∈ S) :
    ascoreMax (runs r) (postFoldRef zFrozen S runs) =
      bertholdScore (runs r) (postFoldRef zFrozen S runs) :=
  ascoreMax_eq_bertholdScore_of_le (runs r) (postFoldRef_pos hz S runs) fun t _ ↦
    postFoldRef_le_trajectory zFrozen S runs hr t

/-- Folding campaign improvements into the reference can only raise `ascore`. -/
theorem ascore_frozen_le_postFoldRef {ι : Type*} {zFrozen : ℝ} (hz : 0 < zFrozen)
    (S : Finset ι) (runs : ι → IncumbentTrace) (r : ι) :
    ascore (runs r) zFrozen ≤ ascore (runs r) (postFoldRef zFrozen S runs) :=
  ascore_anti_ref (runs r) (postFoldRef_pos hz S runs) (postFoldRef_le_frozen zFrozen S runs)

/-- Folding campaign improvements into the reference can only raise `ascoreMax`. -/
theorem ascoreMax_frozen_le_postFoldRef {ι : Type*} {zFrozen : ℝ} (hz : 0 < zFrozen)
    (S : Finset ι) (runs : ι → IncumbentTrace) (r : ι) :
    ascoreMax (runs r) zFrozen ≤ ascoreMax (runs r) (postFoldRef zFrozen S runs) :=
  ascoreMax_anti_ref (runs r) (postFoldRef_pos hz S runs) (postFoldRef_le_frozen zFrozen S runs)

/-- Strict `ascore` increase under reference strengthening: if `postFoldRef` strictly improves
`zFrozen` and run `r` has a valid incumbent strictly before its horizon, then rescoring strictly
raises `ascore (runs r)`. -/
theorem ascore_frozen_lt_postFoldRef {ι : Type*} {zFrozen : ℝ} (hz : 0 < zFrozen)
    {S : Finset ι} {runs : ι → IncumbentTrace}
    (hlt : postFoldRef zFrozen S runs < zFrozen) (r : ι)
    (hne : ∃ e ∈ (runs r).events, e.time < (runs r).horizon) :
    ascore (runs r) zFrozen < ascore (runs r) (postFoldRef zFrozen S runs) :=
  ascore_lt_of_ref_lt (runs r) (postFoldRef_pos hz S runs) hlt hne

/-- Strict `ascoreMax` increase under reference strengthening whenever run `r` has a valid
incumbent strictly before its horizon. -/
theorem ascoreMax_frozen_lt_postFoldRef {ι : Type*} {zFrozen : ℝ} (hz : 0 < zFrozen)
    {S : Finset ι} {runs : ι → IncumbentTrace}
    (hlt : postFoldRef zFrozen S runs < zFrozen) (r : ι)
    (hne : ∃ e ∈ (runs r).events, e.time < (runs r).horizon) :
    ascoreMax (runs r) zFrozen < ascoreMax (runs r) (postFoldRef zFrozen S runs) :=
  ascoreMax_lt_of_ref_lt (runs r) (postFoldRef_pos hz S runs) hlt hne

/-- Hierarchical monotonicity under reference strengthening: strengthening per-instance references
from `zFrozen j i` to `zPost j i` (`0 < zPost j i ≤ zFrozen j i`) raises `panelEqualMean` of
`ascore`. -/
theorem panelEqualMean_ascore_le_of_ref_le {PJ PI PS : Type*} {J : Finset PJ}
    {I : PJ → Finset PI} {R : PJ → PI → Finset PS} (runs : PJ → PI → PS → IncumbentTrace)
    {zFrozen zPost : PJ → PI → ℝ}
    (hJ : J.Nonempty) (hI : ∀ j ∈ J, (I j).Nonempty)
    (hR : ∀ j ∈ J, ∀ i ∈ I j, (R j i).Nonempty)
    (hzPos : ∀ j ∈ J, ∀ i ∈ I j, 0 < zPost j i)
    (hzLe : ∀ j ∈ J, ∀ i ∈ I j, zPost j i ≤ zFrozen j i) :
    panelEqualMean J I R (fun j i s ↦ ascore (runs j i s) (zFrozen j i)) ≤
      panelEqualMean J I R (fun j i s ↦ ascore (runs j i s) (zPost j i)) :=
  panelEqualMean_mono hJ hI hR fun j hj i hi s _ ↦
    ascore_anti_ref (runs j i s) (hzPos j hj i hi) (hzLe j hj i hi)

/-- Strict hierarchical increase under reference strengthening: if `0 < zPost j i ≤ zFrozen j i`
across all instances, and some instance `(j₀, i₀)` has its reference strictly strengthened
(`zPost j₀ i₀ < zFrozen j₀ i₀`) with at least one run `s₀ ∈ R j₀ i₀` emitting a valid incumbent
strictly before its horizon, then `panelEqualMean` strictly increases. -/
theorem panelEqualMean_ascore_lt_of_ref_lt {PJ PI PS : Type*} {J : Finset PJ}
    {I : PJ → Finset PI} {R : PJ → PI → Finset PS} (runs : PJ → PI → PS → IncumbentTrace)
    {zFrozen zPost : PJ → PI → ℝ}
    (hJ : J.Nonempty) (hI : ∀ j ∈ J, (I j).Nonempty)
    (hR : ∀ j ∈ J, ∀ i ∈ I j, (R j i).Nonempty)
    (hzPos : ∀ j ∈ J, ∀ i ∈ I j, 0 < zPost j i)
    (hzLe : ∀ j ∈ J, ∀ i ∈ I j, zPost j i ≤ zFrozen j i)
    {j₀ : PJ} {i₀ : PI} {s₀ : PS} (hj₀ : j₀ ∈ J) (hi₀ : i₀ ∈ I j₀) (hs₀ : s₀ ∈ R j₀ i₀)
    (hzLt : zPost j₀ i₀ < zFrozen j₀ i₀)
    (hne : ∃ e ∈ (runs j₀ i₀ s₀).events, e.time < (runs j₀ i₀ s₀).horizon) :
    panelEqualMean J I R (fun j i s ↦ ascore (runs j i s) (zFrozen j i)) <
      panelEqualMean J I R (fun j i s ↦ ascore (runs j i s) (zPost j i)) :=
  panelEqualMean_lt_of_le_of_lt hJ hI hR
    (fun j hj i hi s _ ↦ ascore_anti_ref (runs j i s) (hzPos j hj i hi) (hzLe j hj i hi))
    hj₀ hi₀ hs₀ (ascore_lt_of_ref_lt (runs j₀ i₀ s₀) (hzPos j₀ hj₀ i₀ hi₀) hzLt hne)

/-- Specialization of `panelEqualMean_ascore_le_of_ref_le` to post-fold per-instance references
`postFoldRef (zFrozen j i) (R j i) (runs j i)`. -/
theorem panelEqualMean_ascore_frozen_le_postFoldRef {PJ PI PS : Type*} {J : Finset PJ}
    {I : PJ → Finset PI} {R : PJ → PI → Finset PS} (runs : PJ → PI → PS → IncumbentTrace)
    {zFrozen : PJ → PI → ℝ}
    (hJ : J.Nonempty) (hI : ∀ j ∈ J, (I j).Nonempty)
    (hR : ∀ j ∈ J, ∀ i ∈ I j, (R j i).Nonempty)
    (hzPos : ∀ j ∈ J, ∀ i ∈ I j, 0 < zFrozen j i) :
    panelEqualMean J I R (fun j i s ↦ ascore (runs j i s) (zFrozen j i)) ≤
      panelEqualMean J I R
        (fun j i s ↦ ascore (runs j i s) (postFoldRef (zFrozen j i) (R j i) (runs j i))) :=
  panelEqualMean_ascore_le_of_ref_le runs hJ hI hR
    (fun j hj i hi ↦ postFoldRef_pos (hzPos j hj i hi) (R j i) (runs j i))
    (fun j _ i _ ↦ postFoldRef_le_frozen (zFrozen j i) (R j i) (runs j i))

/-- Specialization of `panelEqualMean_ascore_lt_of_ref_lt` to post-fold per-instance references
`postFoldRef (zFrozen j i) (R j i) (runs j i)`. -/
theorem panelEqualMean_ascore_frozen_lt_postFoldRef {PJ PI PS : Type*} {J : Finset PJ}
    {I : PJ → Finset PI} {R : PJ → PI → Finset PS} (runs : PJ → PI → PS → IncumbentTrace)
    {zFrozen : PJ → PI → ℝ}
    (hJ : J.Nonempty) (hI : ∀ j ∈ J, (I j).Nonempty)
    (hR : ∀ j ∈ J, ∀ i ∈ I j, (R j i).Nonempty)
    (hzPos : ∀ j ∈ J, ∀ i ∈ I j, 0 < zFrozen j i)
    {j₀ : PJ} {i₀ : PI} {s₀ : PS} (hj₀ : j₀ ∈ J) (hi₀ : i₀ ∈ I j₀) (hs₀ : s₀ ∈ R j₀ i₀)
    (hzLt : postFoldRef (zFrozen j₀ i₀) (R j₀ i₀) (runs j₀ i₀) < zFrozen j₀ i₀)
    (hne : ∃ e ∈ (runs j₀ i₀ s₀).events, e.time < (runs j₀ i₀ s₀).horizon) :
    panelEqualMean J I R (fun j i s ↦ ascore (runs j i s) (zFrozen j i)) <
      panelEqualMean J I R
        (fun j i s ↦ ascore (runs j i s) (postFoldRef (zFrozen j i) (R j i) (runs j i))) :=
  panelEqualMean_ascore_lt_of_ref_lt runs hJ hI hR
    (fun j hj i hi ↦ postFoldRef_pos (hzPos j hj i hi) (R j i) (runs j i))
    (fun j _ i _ ↦ postFoldRef_le_frozen (zFrozen j i) (R j i) (runs j i))
    hj₀ hi₀ hs₀ hzLt hne

/-- Evaluation of `postFoldRef` on `{workedRun2, workedRun3}` against `zFrozen = 10` gives `5`. -/
theorem postFoldRef_workedRuns_eq_five :
    postFoldRef 10 (Finset.univ : Finset (Fin 2))
      (fun i ↦ if i = 0 then workedRun2 else workedRun3) = 5 := by
  let runs : Fin 2 → IncumbentTrace := fun i ↦ if i = 0 then workedRun2 else workedRun3
  have h0 : runs (0 : Fin 2) = workedRun2 := by simp [runs]
  have h1 : runs (1 : Fin 2) = workedRun3 := by simp [runs]
  refine le_antisymm ?_ ?_
  · have he : (⟨26, 5⟩ : IncumbentEvent) ∈ (runs (1 : Fin 2)).events := by
      rw [h1, workedRun3_events]
      simp
    exact postFoldRef_le_obj 10 (Finset.univ : Finset (Fin 2)) runs (Finset.mem_univ (1 : Fin 2)) he
  · rw [le_postFoldRef_iff]
    refine ⟨by norm_num, Fin.forall_fin_two.mpr ⟨fun _ e he ↦ ?_, fun _ e he ↦ ?_⟩⟩
    · change e ∈ (runs (0 : Fin 2)).events at he
      rw [h0, workedRun2_events] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · change e ∈ (runs (1 : Fin 2)).events at he
      rw [h1, workedRun3_events] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- Concrete two-regime trajectory demonstration: against the frozen snapshot `zFrozen = 10`,
`workedRun3` scores strictly negative, whereas after folding the campaign (`postFoldRef = 5`),
both `workedRun2` and `workedRun3` become nonnegative, `ascoreMax` matches `bertholdScore`, and
`workedRun3`'s score strictly increases. -/
theorem workedRuns_two_regime_demo :
    let runs : Fin 2 → IncumbentTrace := fun i ↦ if i = 0 then workedRun2 else workedRun3
    let zPost := postFoldRef 10 (Finset.univ : Finset (Fin 2)) runs
    zPost = 5 ∧
      ascore workedRun3 10 < 0 ∧
      0 ≤ ascore workedRun3 zPost ∧
      0 ≤ ascore workedRun2 zPost ∧
      ascore workedRun3 10 < ascore workedRun3 zPost ∧
      ascoreMax workedRun3 zPost = bertholdScore workedRun3 zPost ∧
      ascoreMax workedRun2 zPost = bertholdScore workedRun2 zPost := by
  dsimp only
  let runs : Fin 2 → IncumbentTrace := fun i ↦ if i = 0 then workedRun2 else workedRun3
  have h0 : runs (0 : Fin 2) = workedRun2 := by simp [runs]
  have h1 : runs (1 : Fin 2) = workedRun3 := by simp [runs]
  have hz : postFoldRef 10 (Finset.univ : Finset (Fin 2)) runs = 5 :=
    postFoldRef_workedRuns_eq_five
  refine ⟨hz, ascore_workedRun3_neg, ?_, ?_, ?_, ?_, ?_⟩
  · have h := ascore_postFoldRef_nonneg (zFrozen := 10) (by norm_num)
      (S := (Finset.univ : Finset (Fin 2))) (runs := runs) (Finset.mem_univ (1 : Fin 2))
    rwa [h1] at h
  · have h := ascore_postFoldRef_nonneg (zFrozen := 10) (by norm_num)
      (S := (Finset.univ : Finset (Fin 2))) (runs := runs) (Finset.mem_univ (0 : Fin 2))
    rwa [h0] at h
  · have hlt : postFoldRef 10 (Finset.univ : Finset (Fin 2)) runs < 10 := by
      rw [hz]; norm_num
    have he : ∃ e ∈ (runs (1 : Fin 2)).events, e.time < (runs (1 : Fin 2)).horizon := by
      rw [h1]
      exact ⟨⟨0, 14⟩, by simp [workedRun3_events], by rw [workedRun3_horizon]; norm_num⟩
    have h := ascore_frozen_lt_postFoldRef (zFrozen := 10) (by norm_num) hlt (1 : Fin 2) he
    rwa [h1] at h
  · have h := ascoreMax_postFoldRef_eq_bertholdScore (zFrozen := 10) (by norm_num)
      (S := (Finset.univ : Finset (Fin 2))) (runs := runs) (Finset.mem_univ (1 : Fin 2))
    rwa [h1] at h
  · have h := ascoreMax_postFoldRef_eq_bertholdScore (zFrozen := 10) (by norm_num)
      (S := (Finset.univ : Finset (Fin 2))) (runs := runs) (Finset.mem_univ (0 : Fin 2))
    rwa [h0] at h

/-! ### Section 3: Companion Views and the Area Identity (§4.3, Appendix A.2) -/

/-- Raw final relative excess gap `rawFinalGap? tr zRef : Option ℝ`: returns `none` when `tr` is
still empty at `tr.horizon` and `some (rawExcessGap z zRef)` when `tr.trajectory tr.horizon = z`.
-/
noncomputable def rawFinalGap? (tr : IncumbentTrace) (zRef : ℝ) : Option ℝ :=
  match tr.trajectory tr.horizon with
  | ⊤ => none
  | (z : ℝ) => some (rawExcessGap z zRef)

theorem rawFinalGap?_def (tr : IncumbentTrace) (zRef : ℝ) :
    rawFinalGap? tr zRef =
      match tr.trajectory tr.horizon with
      | ⊤ => none
      | (z : ℝ) => some (rawExcessGap z zRef) := by
  rfl

@[simp, grind =]
theorem rawFinalGap?_empty (Γ : ℝ) (hΓ : 0 < Γ) (zRef : ℝ) :
    rawFinalGap? (IncumbentTrace.empty Γ hΓ) zRef = none := by
  rw [rawFinalGap?_def, IncumbentTrace.trajectory_empty]

@[simp, grind =]
theorem rawFinalGap?_workedRun1 (zRef : ℝ) : rawFinalGap? workedRun1 zRef = none := by
  rw [rawFinalGap?_def, workedRun1_trajectory]

@[simp, grind =]
theorem rawFinalGap?_const (Γ : ℝ) (hΓ : 0 < Γ) (z₀ : ℝ) (hz₀ : 0 < z₀) (zRef : ℝ) :
    rawFinalGap? (IncumbentTrace.const Γ hΓ z₀ hz₀) zRef = some (rawExcessGap z₀ zRef) := by
  rw [rawFinalGap?_def, IncumbentTrace.const_horizon, IncumbentTrace.trajectory_const]
  simp [hΓ.le]

@[simp, grind =]
theorem rawFinalGap?_workedRun3 : rawFinalGap? workedRun3 10 = some (-1 / 2) := by
  rw [rawFinalGap?_def, workedRun3_horizon, workedRun3_trajectory_thirty]
  exact congrArg some workedRun3_final_rawExcessGap

/-- An empty trace at the horizon has no finite raw final gap (`rawFinalGap? tr zRef = none`). -/
theorem rawFinalGap?_eq_none_iff (tr : IncumbentTrace) (zRef : ℝ) :
    rawFinalGap? tr zRef = none ↔ tr.trajectory tr.horizon = ⊤ := by
  rw [rawFinalGap?_def]
  cases tr.trajectory tr.horizon <;> simp

/-- Signed squeezed final gap at `tr.horizon`, assigning `1` when `tr` remains empty at the
horizon. -/
noncomputable def squeezedFinalGap (tr : IncumbentTrace) (zRef : ℝ) : ℝ :=
  extSqueezedGap (tr.trajectory tr.horizon) zRef

theorem squeezedFinalGap_def (tr : IncumbentTrace) (zRef : ℝ) :
    squeezedFinalGap tr zRef = extSqueezedGap (tr.trajectory tr.horizon) zRef := by
  rfl

/-- Range of `squeezedFinalGap`: for `0 < zRef`, `squeezedFinalGap tr zRef ∈ Set.Ioc (-1) 1`. -/
theorem squeezedFinalGap_mem_Ioc (tr : IncumbentTrace) {zRef : ℝ} (hRef : 0 < zRef) :
    squeezedFinalGap tr zRef ∈ Set.Ioc (-1) 1 := by
  rw [squeezedFinalGap_def]
  exact extSqueezedGap_mem_Ioc (tr.trajectory_pos tr.horizon) hRef

@[simp, grind =]
theorem squeezedFinalGap_empty (Γ : ℝ) (hΓ : 0 < Γ) (zRef : ℝ) :
    squeezedFinalGap (IncumbentTrace.empty Γ hΓ) zRef = 1 := by
  rw [squeezedFinalGap_def, IncumbentTrace.trajectory_empty, extSqueezedGap_top]

@[simp, grind =]
theorem squeezedFinalGap_const (Γ : ℝ) (hΓ : 0 < Γ) (z₀ : ℝ) (hz₀ : 0 < z₀) (zRef : ℝ) :
    squeezedFinalGap (IncumbentTrace.const Γ hΓ z₀ hz₀) zRef = squeezedGap z₀ zRef := by
  rw [squeezedFinalGap_def, IncumbentTrace.const_horizon, IncumbentTrace.trajectory_const]
  simp [hΓ.le, extSqueezedGap_coe]

/-- Mean convergence curve across runs `S` with per-run positive references `zRef`: averages the
instantaneous squeezed gap at time `t`, remaining finite even before all runs become feasible. -/
noncomputable def meanConvergenceCurve {ι : Type*} (S : Finset ι) (runs : ι → IncumbentTrace)
    (zRef : ι → ℝ) (t : ℝ) : ℝ :=
  (∑ r ∈ S, extSqueezedGap ((runs r).trajectory t) (zRef r)) / S.card

theorem meanConvergenceCurve_def {ι : Type*} (S : Finset ι) (runs : ι → IncumbentTrace)
    (zRef : ι → ℝ) (t : ℝ) :
    meanConvergenceCurve S runs zRef t =
      (∑ r ∈ S, extSqueezedGap ((runs r).trajectory t) (zRef r)) / S.card := by
  rfl

/-- Weighted convergence curve across runs `S` with run weights `α` and per-run references
`zRef`. -/
noncomputable def weightedConvergenceCurve {ι : Type*} (S : Finset ι) (α : ι → ℝ)
    (runs : ι → IncumbentTrace) (zRef : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ r ∈ S, α r * extSqueezedGap ((runs r).trajectory t) (zRef r)

theorem weightedConvergenceCurve_def {ι : Type*} (S : Finset ι) (α : ι → ℝ)
    (runs : ι → IncumbentTrace) (zRef : ι → ℝ) (t : ℝ) :
    weightedConvergenceCurve S α runs zRef t =
      ∑ r ∈ S, α r * extSqueezedGap ((runs r).trajectory t) (zRef r) := by
  rfl

/-- At every time `t : ℝ`, `meanConvergenceCurve S runs zRef t ∈ Set.Ioc (-1) 1` whenever `S` is
nonempty and all references `zRef r` are strictly positive. -/
theorem meanConvergenceCurve_mem_Ioc {ι : Type*} {S : Finset ι} (runs : ι → IncumbentTrace)
    {zRef : ι → ℝ} (hS : S.Nonempty) (hz : ∀ r ∈ S, 0 < zRef r) (t : ℝ) :
    meanConvergenceCurve S runs zRef t ∈ Set.Ioc (-1) 1 := by
  rw [meanConvergenceCurve_def]
  exact ⟨lt_sum_div_card hS fun r hr ↦
      neg_one_lt_extSqueezedGap ((runs r).trajectory_pos t) (hz r hr),
    sum_div_card_le hS fun r hr ↦
      extSqueezedGap_le_one ((runs r).trajectory_pos t) (hz r hr)⟩

/-- `meanConvergenceCurve S runs zRef` is nonincreasing (`Antitone`) in time whenever `S` is
nonempty and all references `zRef r` are strictly positive. -/
theorem meanConvergenceCurve_antitone {ι : Type*} {S : Finset ι} (runs : ι → IncumbentTrace)
    {zRef : ι → ℝ} (hS : S.Nonempty) (hz : ∀ r ∈ S, 0 < zRef r) :
    Antitone (meanConvergenceCurve S runs zRef) := by
  intro t₁ t₂ ht₁₂
  rw [meanConvergenceCurve_def, meanConvergenceCurve_def]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun r hr ↦ ?_)
    (Nat.cast_pos.mpr hS.card_pos).le
  exact extSqueezedGap_mono_left (hz r hr) ((runs r).trajectory_pos t₂)
    ((runs r).trajectory_antitone ht₁₂)

/-- `weightedConvergenceCurve S α runs zRef` is nonincreasing (`Antitone`) in time whenever all
weights `α r` are nonnegative and all references `zRef r` are strictly positive. -/
theorem weightedConvergenceCurve_antitone {ι : Type*} {S : Finset ι} {α : ι → ℝ}
    (runs : ι → IncumbentTrace) {zRef : ι → ℝ}
    (hα : ∀ r ∈ S, 0 ≤ α r) (hz : ∀ r ∈ S, 0 < zRef r) :
    Antitone (weightedConvergenceCurve S α runs zRef) := by
  intro t₁ t₂ ht₁₂
  rw [weightedConvergenceCurve_def, weightedConvergenceCurve_def]
  refine Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left ?_ (hα r hr)
  exact extSqueezedGap_mono_left (hz r hr) ((runs r).trajectory_pos t₂)
    ((runs r).trajectory_antitone ht₁₂)

/-- For convex weights (`0 ≤ α r` and `∑ r ∈ S, α r = 1`) and strictly positive references
`zRef r`, `weightedConvergenceCurve S α runs zRef t ∈ Set.Ioc (-1) 1` at every `t : ℝ`. -/
theorem weightedConvergenceCurve_mem_Ioc {ι : Type*} {S : Finset ι} {α : ι → ℝ}
    (runs : ι → IncumbentTrace) {zRef : ι → ℝ}
    (hα_nonneg : ∀ r ∈ S, 0 ≤ α r) (hα_sum : ∑ r ∈ S, α r = 1)
    (hz : ∀ r ∈ S, 0 < zRef r) (t : ℝ) :
    weightedConvergenceCurve S α runs zRef t ∈ Set.Ioc (-1) 1 := by
  rw [weightedConvergenceCurve_def]
  have hex : ∃ r₀ ∈ S, 0 < α r₀ := by
    by_contra hnone
    have hzero : ∀ r ∈ S, α r = 0 := fun r hr ↦ by
      have hle : α r ≤ 0 := not_lt.mp fun hpos ↦ hnone ⟨r, hr, hpos⟩
      exact le_antisymm hle (hα_nonneg r hr)
    have hsum0 : ∑ r ∈ S, α r = 0 := Finset.sum_eq_zero hzero
    linarith
  obtain ⟨r₀, hr₀, hα₀⟩ := hex
  refine ⟨?_, ?_⟩
  · have hsum_neg : (-1 : ℝ) = ∑ r ∈ S, -(α r) := by
      rw [Finset.sum_neg_distrib, hα_sum]
    rw [hsum_neg]
    refine Finset.sum_lt_sum (fun r hr ↦ ?_) ⟨r₀, hr₀, ?_⟩
    · have hlt := neg_one_lt_extSqueezedGap ((runs r).trajectory_pos t) (hz r hr)
      nlinarith [hα_nonneg r hr]
    · have hlt := neg_one_lt_extSqueezedGap ((runs r₀).trajectory_pos t) (hz r₀ hr₀)
      nlinarith
  · calc
      ∑ r ∈ S, α r * extSqueezedGap ((runs r).trajectory t) (zRef r)
        ≤ ∑ r ∈ S, α r * 1 := by
          refine Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left
            (extSqueezedGap_le_one ((runs r).trajectory_pos t) (hz r hr)) (hα_nonneg r hr)
      _ = 1 := by simpa using hα_sum

/-- Single-run raw-gap goal-attainment indicator: equals `1` if
`tr.trajectory t ≤ (1 + gHat) * zRef` and `0` otherwise. -/
noncomputable def attainsRawGoal (tr : IncumbentTrace) (zRef gHat t : ℝ) : ℝ :=
  by classical exact if tr.trajectory t ≤ (((1 + gHat) * zRef : ℝ) : WithTop ℝ) then 1 else 0

theorem attainsRawGoal_def (tr : IncumbentTrace) (zRef gHat t : ℝ) :
    attainsRawGoal tr zRef gHat t =
      by classical exact
        if tr.trajectory t ≤ (((1 + gHat) * zRef : ℝ) : WithTop ℝ) then 1 else 0 := by
  rfl

/-- When `tr.trajectory t = ⊤`, no finite goal is attained (`attainsRawGoal = 0`). -/
theorem attainsRawGoal_of_trajectory_eq_top {tr : IncumbentTrace} {zRef gHat t : ℝ}
    (htop : tr.trajectory t = ⊤) :
    attainsRawGoal tr zRef gHat t = 0 := by
  rw [attainsRawGoal_def, htop]
  classical
  have hnot : ¬ ((⊤ : WithTop ℝ) ≤ (((1 + gHat) * zRef : ℝ) : WithTop ℝ)) := by
    rw [top_le_iff]
    exact WithTop.coe_ne_top
  rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]

@[simp, grind =]
theorem attainsRawGoal_empty (Γ : ℝ) (hΓ : 0 < Γ) (zRef gHat t : ℝ) :
    attainsRawGoal (IncumbentTrace.empty Γ hΓ) zRef gHat t = 0 :=
  attainsRawGoal_of_trajectory_eq_top (IncumbentTrace.trajectory_empty Γ hΓ t)

/-- Prefix-infimum equivalence: because `tr.trajectory` is antitone,
`tr.trajectory t ≤ (1 + gHat) * zRef` iff `tr.trajectory u ≤ (1 + gHat) * zRef` at some
`u ∈ [0, t]`. -/
theorem trajectory_le_iff_exists_le (tr : IncumbentTrace) (zRef gHat : ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    tr.trajectory t ≤ (((1 + gHat) * zRef : ℝ) : WithTop ℝ) ↔
      ∃ u ∈ Set.Icc 0 t, tr.trajectory u ≤ (((1 + gHat) * zRef : ℝ) : WithTop ℝ) := by
  constructor
  · intro h
    exact ⟨t, ⟨ht, le_rfl⟩, h⟩
  · rintro ⟨u, hu, hle⟩
    exact (tr.trajectory_antitone hu.2).trans hle

/-- Attainment indicator equivalence with prefix hitting on `[0, t]`. -/
theorem attainsRawGoal_eq_one_iff_exists (tr : IncumbentTrace) (zRef gHat : ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    attainsRawGoal tr zRef gHat t = 1 ↔
      ∃ u ∈ Set.Icc 0 t, tr.trajectory u ≤ (((1 + gHat) * zRef : ℝ) : WithTop ℝ) := by
  rw [attainsRawGoal_def, ← trajectory_le_iff_exists_le tr zRef gHat ht]
  classical
  by_cases h : tr.trajectory t ≤ (((1 + gHat) * zRef : ℝ) : WithTop ℝ)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    exact ⟨fun h01 ↦ by norm_num at h01, fun hn ↦ absurd hn h⟩

/-- Characterization of `attainsRawGoal` directly in terms of `rawExcessGap`: for `0 < zRef` and
`0 ≤ t`, `attainsRawGoal tr zRef gHat t = 1` iff at some timestamp `u ∈ [0, t]` the trajectory holds
a finite objective `x : ℝ` with `rawExcessGap x zRef ≤ gHat`. -/
theorem attainsRawGoal_eq_one_iff_rawExcessGap (tr : IncumbentTrace) {zRef : ℝ} (hRef : 0 < zRef)
    (gHat : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    attainsRawGoal tr zRef gHat t = 1 ↔
      ∃ u ∈ Set.Icc 0 t, ∃ x : ℝ,
        tr.trajectory u = (x : WithTop ℝ) ∧ rawExcessGap x zRef ≤ gHat := by
  rw [attainsRawGoal_eq_one_iff_exists tr zRef gHat ht]
  refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
  cases hval : tr.trajectory u with
  | top =>
    simp only [top_le_iff, WithTop.coe_ne_top, WithTop.top_ne_coe, false_and, exists_false]
  | coe x =>
    simp only [WithTop.coe_inj, exists_eq_left', WithTop.coe_le_coe, rawExcessGap_def,
      div_le_iff₀ hRef]
    constructor <;> intro h <;> linarith

/-- Internal evaluator equivalence: for `0 < zRef` and `-1 < gHat`, evaluating the raw goal `gHat`
is equivalent to testing `extSqueezedGap (tr.trajectory t) zRef ≤ squeezedOfRaw gHat`. -/
theorem attainsRawGoal_eq_ite_squeezed (tr : IncumbentTrace) {zRef gHat : ℝ}
    (hRef : 0 < zRef) (hg : -1 < gHat) (t : ℝ) :
    attainsRawGoal tr zRef gHat t =
      by classical exact
        if extSqueezedGap (tr.trajectory t) zRef ≤ squeezedOfRaw gHat then 1 else 0 := by
  rw [attainsRawGoal_def]
  have hiff := extSqueezedGap_le_squeezedOfRaw_iff (tr.trajectory_pos t) hRef hg
  classical
  by_cases h : tr.trajectory t ≤ (((1 + gHat) * zRef : ℝ) : WithTop ℝ)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h),
      ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr h))]
  · have hnot : ¬ extSqueezedGap (tr.trajectory t) zRef ≤ squeezedOfRaw gHat :=
      fun hs ↦ h (hiff.mp hs)
    rw [ite_eq_right_of_eq_false _ _ (eq_false h),
      ite_eq_right_of_eq_false _ _ (eq_false hnot)]

/-- Goal-attainment curve across runs `S` with per-run positive references `zRef` and raw relative
gap goal `gHat`. -/
noncomputable def goalAttainmentCurve {ι : Type*} (S : Finset ι) (runs : ι → IncumbentTrace)
    (zRef : ι → ℝ) (gHat t : ℝ) : ℝ :=
  (∑ r ∈ S, attainsRawGoal (runs r) (zRef r) gHat t) / S.card

theorem goalAttainmentCurve_def {ι : Type*} (S : Finset ι) (runs : ι → IncumbentTrace)
    (zRef : ι → ℝ) (gHat t : ℝ) :
    goalAttainmentCurve S runs zRef gHat t =
      (∑ r ∈ S, attainsRawGoal (runs r) (zRef r) gHat t) / S.card := by
  rfl

private lemma attainsRawGoal_mem_Icc (tr : IncumbentTrace) (zRef gHat t : ℝ) :
    attainsRawGoal tr zRef gHat t ∈ Set.Icc 0 1 := by
  rw [attainsRawGoal_def]
  classical
  split_ifs <;> norm_num

/-- At every time `t`, `goalAttainmentCurve S runs zRef gHat t ∈ [0, 1]` whenever `S` is
nonempty. -/
theorem goalAttainmentCurve_mem_Icc {ι : Type*} {S : Finset ι} (runs : ι → IncumbentTrace)
    (zRef : ι → ℝ) (hS : S.Nonempty) (gHat t : ℝ) :
    goalAttainmentCurve S runs zRef gHat t ∈ Set.Icc 0 1 := by
  rw [goalAttainmentCurve_def]
  exact ⟨le_sum_div_card hS fun r _ ↦ (attainsRawGoal_mem_Icc (runs r) (zRef r) gHat t).1,
    sum_div_card_le hS fun r _ ↦ (attainsRawGoal_mem_Icc (runs r) (zRef r) gHat t).2⟩

/-- `goalAttainmentCurve S runs zRef gHat` is nondecreasing (`Monotone`) in time `t`. -/
theorem goalAttainmentCurve_monotone_time {ι : Type*} {S : Finset ι}
    (runs : ι → IncumbentTrace) (zRef : ι → ℝ) (hS : S.Nonempty) (gHat : ℝ) :
    Monotone (goalAttainmentCurve S runs zRef gHat) := by
  intro t₁ t₂ ht₁₂
  rw [goalAttainmentCurve_def, goalAttainmentCurve_def]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ ↦ ?_)
    (Nat.cast_pos.mpr hS.card_pos).le
  rw [attainsRawGoal_def, attainsRawGoal_def]
  classical
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (((runs r).trajectory_antitone ht₁₂).trans h1) h2
  · norm_num
  · exact le_rfl

/-- `goalAttainmentCurve S runs zRef gHat t` is nondecreasing in the raw gap goal `gHat` when
every reference `zRef r` is strictly positive. -/
theorem goalAttainmentCurve_monotone_goal {ι : Type*} {S : Finset ι}
    (runs : ι → IncumbentTrace) {zRef : ι → ℝ} (hS : S.Nonempty)
    (hz : ∀ r ∈ S, 0 < zRef r) {g₁ g₂ : ℝ} (hg : g₁ ≤ g₂) (t : ℝ) :
    goalAttainmentCurve S runs zRef g₁ t ≤ goalAttainmentCurve S runs zRef g₂ t := by
  rw [goalAttainmentCurve_def, goalAttainmentCurve_def]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun r hr ↦ ?_)
    (Nat.cast_pos.mpr hS.card_pos).le
  rw [attainsRawGoal_def, attainsRawGoal_def]
  have hbound : (((1 + g₁) * zRef r : ℝ) : WithTop ℝ) ≤
      (((1 + g₂) * zRef r : ℝ) : WithTop ℝ) := by
    rw [WithTop.coe_le_coe]
    exact mul_le_mul_of_nonneg_right (by linarith) (hz r hr).le
  classical
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans hbound) h2
  · norm_num
  · exact le_rfl

/-- Interval integrability of `weightedConvergenceCurve S α runs zRef` on `0..Γ` when all runs
in `S` share horizon `Γ`. -/
theorem intervalIntegrable_weightedConvergenceCurve {ι : Type*} (S : Finset ι) (α : ι → ℝ)
    (runs : ι → IncumbentTrace) (zRef : ι → ℝ) {Γ : ℝ}
    (hΓ : ∀ r ∈ S, (runs r).horizon = Γ) :
    IntervalIntegrable (weightedConvergenceCurve S α runs zRef) MeasureTheory.volume 0 Γ := by
  have hsum :
      weightedConvergenceCurve S α runs zRef =
        ∑ r ∈ S, fun t ↦ α r * extSqueezedGap ((runs r).trajectory t) (zRef r) := by
    ext t
    simp [weightedConvergenceCurve_def]
  rw [hsum]
  refine IntervalIntegrable.sum S fun r hr ↦ ?_
  have hint := (runs r).intervalIntegrable_comp_horizon (fun z ↦ extSqueezedGap z (zRef r))
  rw [hΓ r hr] at hint
  exact hint.const_mul (α r)

/-- Interval integrability of `meanConvergenceCurve S runs zRef` on `0..Γ` when all runs in `S`
share horizon `Γ`. -/
theorem intervalIntegrable_meanConvergenceCurve {ι : Type*} (S : Finset ι)
    (runs : ι → IncumbentTrace) (zRef : ι → ℝ) {Γ : ℝ}
    (hΓ : ∀ r ∈ S, (runs r).horizon = Γ) :
    IntervalIntegrable (meanConvergenceCurve S runs zRef) MeasureTheory.volume 0 Γ := by
  have hmul :
      meanConvergenceCurve S runs zRef =
        fun t ↦ (S.card : ℝ)⁻¹ * weightedConvergenceCurve S (fun _ ↦ 1) runs zRef t := by
    ext t
    simp [meanConvergenceCurve_def, weightedConvergenceCurve_def, div_eq_mul_inv, mul_comm]
  rw [hmul]
  exact (intervalIntegrable_weightedConvergenceCurve S (fun _ ↦ 1) runs zRef hΓ).const_mul _

/-- Weighted area identity: for runs sharing positive horizon `Γ`, the weighted sum of per-run
`ascore` values equals the normalized integral of `weightedConvergenceCurve` over `0..Γ`. -/
theorem weighted_area_identity {ι : Type*} (S : Finset ι) (α : ι → ℝ)
    (runs : ι → IncumbentTrace) (zRef : ι → ℝ) {Γ : ℝ}
    (hΓ_pos : 0 < Γ) (hΓ : ∀ r ∈ S, (runs r).horizon = Γ) :
    ∑ r ∈ S, α r * ascore (runs r) (zRef r) =
      (∫ t in (0 : ℝ)..Γ, weightedConvergenceCurve S α runs zRef t) / Γ := by
  have hint : ∀ r ∈ S,
      IntervalIntegrable (fun t ↦ α r * extSqueezedGap ((runs r).trajectory t) (zRef r))
        MeasureTheory.volume 0 Γ := by
    intro r hr
    have h0 := (runs r).intervalIntegrable_comp_horizon (fun z ↦ extSqueezedGap z (zRef r))
    rw [hΓ r hr] at h0
    exact h0.const_mul (α r)
  have hterm :
      (∑ r ∈ S, α r * ascore (runs r) (zRef r)) =
        (∑ r ∈ S, ∫ t in (0 : ℝ)..Γ, α r * extSqueezedGap ((runs r).trajectory t) (zRef r)) /
          Γ := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [ascore_def, hΓ r hr, mul_div_assoc', intervalIntegral.integral_const_mul]
  rw [hterm]
  refine (div_left_inj₀ hΓ_pos.ne').mpr ?_
  rw [← intervalIntegral.integral_finsetSum hint]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [weightedConvergenceCurve_def]

/-- Area identity: for runs sharing positive horizon `Γ`, the arithmetic mean of `ascore` equals
the horizon-normalized integral of `meanConvergenceCurve` over `0..Γ`. -/
theorem mean_area_identity {ι : Type*} (S : Finset ι) (runs : ι → IncumbentTrace)
    (zRef : ι → ℝ) {Γ : ℝ} (hΓ_pos : 0 < Γ) (hΓ : ∀ r ∈ S, (runs r).horizon = Γ) :
    (∑ r ∈ S, ascore (runs r) (zRef r)) / S.card =
      (∫ t in (0 : ℝ)..Γ, meanConvergenceCurve S runs zRef t) / Γ := by
  have hw := weighted_area_identity S (fun _ ↦ 1) runs zRef hΓ_pos hΓ
  have hsum : (∑ r ∈ S, (1 : ℝ) * ascore (runs r) (zRef r)) = ∑ r ∈ S, ascore (runs r) (zRef r) :=
    Finset.sum_congr rfl fun _ _ ↦ one_mul _
  rw [hsum] at hw
  have hint :
      (∫ t in (0 : ℝ)..Γ, meanConvergenceCurve S runs zRef t) =
        (∫ t in (0 : ℝ)..Γ, weightedConvergenceCurve S (fun _ ↦ 1) runs zRef t) / S.card := by
    have hfun :
        meanConvergenceCurve S runs zRef =
          fun t ↦ weightedConvergenceCurve S (fun _ ↦ 1) runs zRef t / S.card := by
      ext t
      simp [meanConvergenceCurve_def, weightedConvergenceCurve_def]
    rw [hfun, intervalIntegral.integral_div]
  rw [hw, hint, div_right_comm]

/-- Three-element real median `median3 a b c = max (min a b) (min (max a b) c)`. -/
def median3 (a b c : ℝ) : ℝ :=
  max (min a b) (min (max a b) c)

theorem median3_def (a b c : ℝ) : median3 a b c = max (min a b) (min (max a b) c) := by
  rfl

@[simp, grind =]
theorem median3_self_left (a b : ℝ) : median3 a a b = a := by
  rw [median3_def, min_self, max_self]
  exact max_eq_left (min_le_left a b)

@[simp, grind =]
theorem median3_self_right (a b : ℝ) : median3 a b b = b := by
  rw [median3_def]
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h, min_self, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, min_eq_right h, max_self]

@[simp, grind =]
theorem median3_self_mid (a b : ℝ) : median3 a b a = a := by
  rw [median3_def]
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h, min_eq_right h, max_self]
  · rw [min_eq_right h, max_eq_left h, min_self, max_eq_right h]

/-- Swapping the first two arguments leaves `median3` unchanged. -/
theorem median3_comm_left (a b c : ℝ) : median3 a b c = median3 b a c := by
  rw [median3_def, median3_def, min_comm a b, max_comm a b]

/-- Swapping the last two arguments leaves `median3` unchanged. -/
theorem median3_comm_right (a b c : ℝ) : median3 a b c = median3 a c b := by
  rw [median3_def, median3_def]
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-- Cyclic permutation of arguments leaves `median3` unchanged. -/
theorem median3_rotate (a b c : ℝ) : median3 a b c = median3 b c a :=
  (median3_comm_left a b c).trans (median3_comm_right b a c)

/-- Monotonicity of `median3` in all three arguments. -/
theorem median3_mono {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂) :
    median3 a₁ b₁ c₁ ≤ median3 a₂ b₂ c₂ := by
  rw [median3_def, median3_def]
  exact max_le_max (min_le_min ha hb) (min_le_min (max_le_max ha hb) hc)

/-- When `a ≤ b ≤ c`, `median3 a b c = b`. -/
theorem median3_of_le {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) : median3 a b c = b := by
  rw [median3_def, min_eq_left hab, max_eq_right hab, min_eq_left hbc, max_eq_right hab]

/-- Failure of the area identity for medians: three valid `IncumbentTrace`s with common
`horizon = 3` and `zRef = 1` for which the median of per-run `ascore` values differs from the
normalized integral of the pointwise median convergence curve. -/
theorem exists_median3_area_identity_counterexample :
    ∃ tr₁ tr₂ tr₃ : IncumbentTrace,
      tr₁.horizon = 3 ∧ tr₂.horizon = 3 ∧ tr₃.horizon = 3 ∧
        median3 (ascore tr₁ 1) (ascore tr₂ 1) (ascore tr₃ 1) ≠
          (∫ t in (0 : ℝ)..3,
            median3 (extSqueezedGap (tr₁.trajectory t) 1)
              (extSqueezedGap (tr₂.trajectory t) 1)
              (extSqueezedGap (tr₃.trajectory t) 1)) / 3 := by
  let tr₁ := IncumbentTrace.const 3 (by norm_num) 1 (by norm_num)
  let tr₂ := IncumbentTrace.delayed 3 1 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  let tr₃ := IncumbentTrace.const 3 (by norm_num) 3 (by norm_num)
  refine ⟨tr₁, tr₂, tr₃, IncumbentTrace.const_horizon _ _ _ _,
    IncumbentTrace.delayed_horizon _ _ _ _ _ _ _, IncumbentTrace.const_horizon _ _ _ _, ?_⟩
  have hs1 : ascore tr₁ 1 = 0 := ascore_const_self 3 (by norm_num) 1 (by norm_num)
  have hs2 : ascore tr₂ 1 = 1 / 9 := by
    dsimp [tr₂]
    rw [ascore_delayed_eq 3 1 (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      squeezedGap_def]
    norm_num
  have hs3 : ascore tr₃ 1 = 1 / 2 := by
    dsimp [tr₃]
    rw [ascore_const, squeezedGap_def]
    norm_num
  have hmed_score : median3 (ascore tr₁ 1) (ascore tr₂ 1) (ascore tr₃ 1) = 1 / 9 := by
    rw [hs1, hs2, hs3]
    exact median3_of_le (by norm_num) (by norm_num)
  let f : ℝ → ℝ := fun t ↦
    median3 (extSqueezedGap (tr₁.trajectory t) 1)
      (extSqueezedGap (tr₂.trajectory t) 1)
      (extSqueezedGap (tr₃.trajectory t) 1)
  have hf1 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, f t = 1 / 2 := by
    intro t ht
    have ht0 : (0 : ℝ) ≤ t := ht.1.le
    have hnot : ¬ ((1 : ℝ) ≤ t) := ht.2.not_ge
    dsimp [f, tr₁, tr₂, tr₃]
    rw [IncumbentTrace.trajectory_const, IncumbentTrace.trajectory_delayed,
      IncumbentTrace.trajectory_const]
    simp only [ite_eq_left_of_eq_true _ _ (eq_true ht0),
      ite_eq_right_of_eq_false _ _ (eq_false hnot), extSqueezedGap_coe, extSqueezedGap_top,
      squeezedGap_self, squeezedGap_def]
    norm_num
    rw [median3_comm_right]
    exact median3_of_le (by norm_num) (by norm_num)
  have hf2 : ∀ t ∈ Set.Ioo (1 : ℝ) 3, f t = 0 := by
    intro t ht
    have ht0 : (0 : ℝ) ≤ t := by linarith [ht.1]
    have ht1 : (1 : ℝ) ≤ t := ht.1.le
    dsimp [f, tr₁, tr₂, tr₃]
    rw [IncumbentTrace.trajectory_const, IncumbentTrace.trajectory_delayed,
      IncumbentTrace.trajectory_const]
    simp only [ite_eq_left_of_eq_true _ _ (eq_true ht0),
      ite_eq_left_of_eq_true _ _ (eq_true ht1), extSqueezedGap_coe, squeezedGap_self,
      squeezedGap_def]
    norm_num
    rw [median3_comm_left]
    exact median3_of_le (by norm_num) (by norm_num)
  have hint1 : IntervalIntegrable f MeasureTheory.volume 0 1 := by
    refine (intervalIntegrable_const (c := (1 / 2 : ℝ))).congr_uIoo ?_
    rw [Set.uIoo_of_le (by norm_num)]
    exact fun t ht ↦ (hf1 t ht).symm
  have hint2 : IntervalIntegrable f MeasureTheory.volume 1 3 := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr_uIoo ?_
    rw [Set.uIoo_of_le (by norm_num)]
    exact fun t ht ↦ (hf2 t ht).symm
  have hI1 : (∫ t in (0 : ℝ)..1, f t) = 1 / 2 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le (by norm_num) hf1,
      intervalIntegral.integral_const]
    norm_num
  have hI2 : (∫ t in (1 : ℝ)..3, f t) = 0 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le (by norm_num) hf2,
      intervalIntegral.integral_const]
    norm_num
  have hI : (∫ t in (0 : ℝ)..3, f t) = 1 / 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hI1, hI2, add_zero]
  change median3 (ascore tr₁ 1) (ascore tr₂ 1) (ascore tr₃ 1) ≠ (∫ t in (0 : ℝ)..3, f t) / 3
  rw [hmed_score, hI]
  norm_num

/-! ### Section 4: Complementarity Witness and RQ3 Threshold-Grid Monotonicity (§4.3, §5.3, B.3) -/

/-- Companion complementarity witness: two traces with equal horizon and equal `ascore` can still
have distinct raw final gaps and distinct target-attainment outcomes. -/
theorem exists_equal_ascore_distinct_endpoint_and_attainment :
    ∃ trA trB : IncumbentTrace,
      trA.horizon = trB.horizon ∧
      ascore trA 1 = ascore trB 1 ∧
      rawFinalGap? trA 1 ≠ rawFinalGap? trB 1 ∧
      attainsRawGoal trA 1 (1 / 10) trA.horizon ≠ attainsRawGoal trB 1 (1 / 10) trB.horizon := by
  let trA := IncumbentTrace.const 5 (by norm_num) (3 / 2) (by norm_num)
  let trB := IncumbentTrace.delayed 5 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsA : ascore trA 1 = 1 / 5 := by
    dsimp [trA]
    rw [ascore_const, squeezedGap_def]
    norm_num
  have hsB : ascore trB 1 = 1 / 5 := by
    dsimp [trB]
    rw [ascore_delayed_eq 5 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      squeezedGap_self]
    norm_num
  have hgA : rawFinalGap? trA 1 = some (1 / 2) := by
    dsimp [trA]
    rw [rawFinalGap?_const, rawExcessGap_def]
    norm_num
  have hgB : rawFinalGap? trB 1 = some 0 := by
    dsimp [trB]
    rw [rawFinalGap?_def, IncumbentTrace.delayed_horizon, IncumbentTrace.trajectory_delayed]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by norm_num : (1 : ℝ) ≤ 5))]
    simp [rawExcessGap_self]
  have haA : attainsRawGoal trA 1 (1 / 10) trA.horizon = 0 := by
    dsimp [trA]
    rw [attainsRawGoal_def, IncumbentTrace.const_horizon, IncumbentTrace.trajectory_const,
      ite_eq_left_of_eq_true _ _ (eq_true (by norm_num : (0 : ℝ) ≤ 5))]
    have hnot : ¬ (((3 / 2 : ℝ) : WithTop ℝ) ≤ (((1 + 1 / 10) * 1 : ℝ) : WithTop ℝ)) := by
      rw [WithTop.coe_le_coe]
      norm_num
    classical
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
  have haB : attainsRawGoal trB 1 (1 / 10) trB.horizon = 1 := by
    dsimp [trB]
    rw [attainsRawGoal_def, IncumbentTrace.delayed_horizon, IncumbentTrace.trajectory_delayed,
      ite_eq_left_of_eq_true _ _ (eq_true (by norm_num : (1 : ℝ) ≤ 5))]
    have hle : (((1 : ℝ) : WithTop ℝ) ≤ (((1 + 1 / 10) * 1 : ℝ) : WithTop ℝ)) := by
      rw [WithTop.coe_le_coe]
      norm_num
    classical
    rw [ite_eq_left_of_eq_true _ _ (eq_true hle)]
  refine ⟨trA, trB, (IncumbentTrace.const_horizon _ _ _ _).trans
      (IncumbentTrace.delayed_horizon _ _ _ _ _ _ _).symm, hsA.trans hsB.symm, ?_, ?_⟩
  · rw [hgA, hgB]
    simp
  · rw [haA, haB]
    norm_num

/-- Exploratory complementarity selection predicate: a pair with score difference `ΔScore`,
final-gap difference `ΔGap`, and attainment difference `ΔAttain` is selected under thresholds
`(τScore, τGap, τAttain)` iff `|ΔScore| ≤ τScore` and either `τGap ≤ |ΔGap|` or
`τAttain ≤ |ΔAttain|`. -/
def IsComplementarityContrast (τScore τGap τAttain ΔScore ΔGap ΔAttain : ℝ) : Prop :=
  |ΔScore| ≤ τScore ∧ (τGap ≤ |ΔGap| ∨ τAttain ≤ |ΔAttain|)

theorem isComplementarityContrast_def (τScore τGap τAttain ΔScore ΔGap ΔAttain : ℝ) :
    IsComplementarityContrast τScore τGap τAttain ΔScore ΔGap ΔAttain =
      (|ΔScore| ≤ τScore ∧ (τGap ≤ |ΔGap| ∨ τAttain ≤ |ΔAttain|)) := by
  rfl

@[simp, grind =]
theorem isComplementarityContrast_iff (τScore τGap τAttain ΔScore ΔGap ΔAttain : ℝ) :
    IsComplementarityContrast τScore τGap τAttain ΔScore ΔGap ΔAttain ↔
      |ΔScore| ≤ τScore ∧ (τGap ≤ |ΔGap| ∨ τAttain ≤ |ΔAttain|) := by
  rw [isComplementarityContrast_def]

/-- Threshold monotonicity of `IsComplementarityContrast`: loosening the maximum score cutoff
(`τScore₁ ≤ τScore₂`) and lowering the minimum endpoint/attainment cutoffs (`τGap₂ ≤ τGap₁` and
`τAttain₂ ≤ τAttain₁`) preserves contrast selection. -/
theorem IsComplementarityContrast.mono
    {τScore₁ τScore₂ τGap₁ τGap₂ τAttain₁ τAttain₂ ΔScore ΔGap ΔAttain : ℝ}
    (hScore : τScore₁ ≤ τScore₂) (hGap : τGap₂ ≤ τGap₁) (hAttain : τAttain₂ ≤ τAttain₁)
    (h : IsComplementarityContrast τScore₁ τGap₁ τAttain₁ ΔScore ΔGap ΔAttain) :
    IsComplementarityContrast τScore₂ τGap₂ τAttain₂ ΔScore ΔGap ΔAttain := by
  rw [isComplementarityContrast_iff] at h ⊢
  refine ⟨h.1.trans hScore, ?_⟩
  rcases h.2 with hg | ha
  · exact Or.inl (hGap.trans hg)
  · exact Or.inr (hAttain.trans ha)

/-- Number of candidate pairs in `pairs` selected by `IsComplementarityContrast` at thresholds
`(τScore, τGap, τAttain)`. -/
noncomputable def complementarityContrastCount {α : Type*} (pairs : Finset α)
    (ΔScore ΔGap ΔAttain : α → ℝ) (τScore τGap τAttain : ℝ) : ℕ :=
  by classical exact
    (pairs.filter (fun p ↦
      IsComplementarityContrast τScore τGap τAttain (ΔScore p) (ΔGap p) (ΔAttain p))).card

theorem complementarityContrastCount_def {α : Type*} (pairs : Finset α)
    (ΔScore ΔGap ΔAttain : α → ℝ) (τScore τGap τAttain : ℝ) :
    complementarityContrastCount pairs ΔScore ΔGap ΔAttain τScore τGap τAttain =
      by classical exact
        (pairs.filter (fun p ↦
          IsComplementarityContrast τScore τGap τAttain
            (ΔScore p) (ΔGap p) (ΔAttain p))).card := by
  rfl

/-- Joint threshold-grid monotonicity: across any finite family of candidate pairs,
`complementarityContrastCount` is nondecreasing in `τScore` and nonincreasing in `τGap` and
`τAttain`. -/
theorem complementarityContrastCount_mono {α : Type*} (pairs : Finset α)
    (ΔScore ΔGap ΔAttain : α → ℝ) {τScore₁ τScore₂ τGap₁ τGap₂ τAttain₁ τAttain₂ : ℝ}
    (hScore : τScore₁ ≤ τScore₂) (hGap : τGap₂ ≤ τGap₁) (hAttain : τAttain₂ ≤ τAttain₁) :
    complementarityContrastCount pairs ΔScore ΔGap ΔAttain τScore₁ τGap₁ τAttain₁ ≤
      complementarityContrastCount pairs ΔScore ΔGap ΔAttain τScore₂ τGap₂ τAttain₂ := by
  rw [complementarityContrastCount_def, complementarityContrastCount_def]
  classical
  refine Finset.card_le_card ?_
  intro p hp
  rw [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.mono hScore hGap hAttain⟩

/-- `complementarityContrastCount` is monotone (`Monotone`) in the score similarity cutoff
`τScore`. -/
theorem complementarityContrastCount_mono_score {α : Type*} (pairs : Finset α)
    (ΔScore ΔGap ΔAttain : α → ℝ) (τGap τAttain : ℝ) :
    Monotone (fun τScore ↦
      complementarityContrastCount pairs ΔScore ΔGap ΔAttain τScore τGap τAttain) :=
  fun _ _ h ↦ complementarityContrastCount_mono pairs ΔScore ΔGap ΔAttain h le_rfl le_rfl

/-- `complementarityContrastCount` is antitone (`Antitone`) in the raw-final-gap threshold
`τGap`. -/
theorem complementarityContrastCount_anti_gap {α : Type*} (pairs : Finset α)
    (ΔScore ΔGap ΔAttain : α → ℝ) (τScore τAttain : ℝ) :
    Antitone (fun τGap ↦
      complementarityContrastCount pairs ΔScore ΔGap ΔAttain τScore τGap τAttain) :=
  fun _ _ h ↦ complementarityContrastCount_mono pairs ΔScore ΔGap ΔAttain le_rfl h le_rfl

/-- `complementarityContrastCount` is antitone (`Antitone`) in the attainment-rate threshold
`τAttain`. -/
theorem complementarityContrastCount_anti_attain {α : Type*} (pairs : Finset α)
    (ΔScore ΔGap ΔAttain : α → ℝ) (τScore τGap : ℝ) :
    Antitone (fun τAttain ↦
      complementarityContrastCount pairs ΔScore ΔGap ΔAttain τScore τGap τAttain) :=
  fun _ _ h ↦ complementarityContrastCount_mono pairs ΔScore ΔGap ΔAttain le_rfl le_rfl h

end Papers.arxiv_2608_18288

end
