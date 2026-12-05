module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chia-Yu Hsu, Shubhanshu Shekhar,
   "Classifier-Based Nonparametric Sequential Hypothesis Testing", arXiv:2603.20135 (v1),
   https://arxiv.org/abs/2603.20135v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_20135.RoundIdentification
public import Papers.arxiv_2603_20135.SequentialTest

import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Stopping-Time Class Identification, Distribution-Shift Robustness, and Classifier Mixtures

Stopping-time modal class identification as $\alpha \to 0^+$, training–testing distribution
mismatch robustness under Kullback–Leibler and total-variation neighborhoods (together with a
concrete distribution-shift acceleration witness), and constant-weight two-classifier mixture
sequential guarantees under standard Lean axioms from Section 3.1.2 (Corollary 3.4), Section 4.1
(Proposition 4.1), Section 5.4, and Appendix C of Chia-Yu Hsu and Shubhanshu Shekhar,
*Classifier-Based Nonparametric Sequential Hypothesis Testing* (`arXiv:2603.20135v1`).

## Main declarations

* Stopping-time modal class identification:
  `Papers.arxiv_2603_20135.predictedClassAtStoppingTime`,
  `Papers.arxiv_2603_20135.identifiedAtStopEvent`,
  `Papers.arxiv_2603_20135.setOf_predictedClassAtStoppingTime_eq_of_ne_zero`,
  `Papers.arxiv_2603_20135.onlineMeasure_predictedClassAtStoppingTime_ne_le_add_sum_integral`,
  `Papers.arxiv_2603_20135.onlineMeasure_predictedClassAtStoppingTime_ne_le_add_two_pow`,
  `Papers.arxiv_2603_20135.tendsto_onlineMeasure_predictedClassAtStoppingTime_eq_one`,
  `Papers.arxiv_2603_20135.tendsto_onlineMeasure_identifiedAtStopEvent_one`.
* Training–testing distribution mismatch robustness and shift-acceleration witness:
  `Papers.arxiv_2603_20135.abs_confusionPairGap_sub_le_two_mul_probTvDist`,
  `Papers.arxiv_2603_20135.klMismatchSet_subset_tvMismatchSet`,
  `Papers.arxiv_2603_20135.abs_confusionPairGap_sub_le_sqrt_two_mul_of_mem_klMismatchSet`,
  `Papers.arxiv_2603_20135.isSeparableClassifier_of_mem_klMismatchSet`,
  `Papers.arxiv_2603_20135.proposition_4_1_kl_mismatch_robustness`,
  `Papers.arxiv_2603_20135.exists_toReal_lintegral_le_of_mem_klMismatchSet`,
  `Papers.arxiv_2603_20135.isSeparableClassifier_of_mem_tvMismatchSet`,
  `Papers.arxiv_2603_20135.tv_mismatch_robustness`,
  `Papers.arxiv_2603_20135.exists_klMismatch_strictly_larger_gap`.
* Constant-weight two-classifier mixture sequential test:
  `Papers.arxiv_2603_20135.twoClassifierMixtureWealth_const_ge_left`,
  `Papers.arxiv_2603_20135.twoClassifierMixtureWealth_const_ge_right`,
  `Papers.arxiv_2603_20135.wealthStoppingTime_twoClassifierMixtureWealth_const_le_left`,
  `Papers.arxiv_2603_20135.wealthStoppingTime_twoClassifierMixtureWealth_const_le_right`,
  `Papers.arxiv_2603_20135.twoClassifierMixtureWealth_const_levelAlpha_powerOne_and_expected`,
  `Papers.arxiv_2603_20135.twoClassifierMixtureWealth_const_toReal_lintegral_le_min`.

## Source correspondence

* Section 3.1.2 Corollary 3.4 and Appendix C: `predictedClassAtStoppingTime`,
  `identifiedAtStopEvent`,
  `onlineMeasure_predictedClassAtStoppingTime_ne_le_add_sum_integral`,
  `onlineMeasure_predictedClassAtStoppingTime_ne_le_add_two_pow`,
  `tendsto_onlineMeasure_predictedClassAtStoppingTime_eq_one`,
  `tendsto_onlineMeasure_identifiedAtStopEvent_one`.
* Section 4.1 Proposition 4.1, the
  total-variation mismatch remark, and the shift-acceleration observation:
  `abs_confusionPairGap_sub_le_two_mul_probTvDist`,
  `abs_confusionPairGap_sub_le_sqrt_two_mul_of_mem_klMismatchSet`,
  `isSeparableClassifier_of_mem_klMismatchSet`, `proposition_4_1_kl_mismatch_robustness`,
  `isSeparableClassifier_of_mem_tvMismatchSet`, `tv_mismatch_robustness`,
  `exists_klMismatch_strictly_larger_gap`.
* Section 5.4: `twoClassifierMixtureWealth_const_ge_left`,
  `twoClassifierMixtureWealth_const_ge_right`,
  `wealthStoppingTime_twoClassifierMixtureWealth_const_le_left`,
  `wealthStoppingTime_twoClassifierMixtureWealth_const_le_right`,
  `twoClassifierMixtureWealth_const_levelAlpha_powerOne_and_expected`,
  `twoClassifierMixtureWealth_const_toReal_lintegral_le_min`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_20135

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Stopping-time modal class identification -/

section StoppingTimeIdentification

/-- Plug-in modal class estimate $\hat{j}_\tau$ evaluated at a `WithTop ℕ`-valued stopping time
`τ`, defaulting to `0` on `{X | τ X = ⊤}`. -/
noncomputable def predictedClassAtStoppingTime {𝒳 : Type*} {L : ℕ} (g : 𝒳 → Fin (L + 1))
    (τ : (ℕ → 𝒳) → WithTop ℕ) (X : ℕ → 𝒳) : Fin (L + 1) :=
  match τ X with
  | ⊤ => 0
  | (n : ℕ) => predictedClassAtRound g X n

theorem predictedClassAtStoppingTime_def {𝒳 : Type*} {L : ℕ} (g : 𝒳 → Fin (L + 1))
    (τ : (ℕ → 𝒳) → WithTop ℕ) (X : ℕ → 𝒳) :
    predictedClassAtStoppingTime g τ X =
      match τ X with
      | ⊤ => 0
      | (n : ℕ) => predictedClassAtRound g X n := rfl

@[simp, grind =]
theorem predictedClassAtStoppingTime_top {𝒳 : Type*} {L : ℕ} (g : 𝒳 → Fin (L + 1))
    (X : ℕ → 𝒳) : predictedClassAtStoppingTime g (fun _ ↦ ⊤) X = 0 := rfl

@[simp]
theorem predictedClassAtStoppingTime_coe {𝒳 : Type*} {L : ℕ} (g : 𝒳 → Fin (L + 1)) (n : ℕ)
    (X : ℕ → 𝒳) :
    predictedClassAtStoppingTime g (fun _ ↦ (n : WithTop ℕ)) X = predictedClassAtRound g X n := rfl

/-- Evaluation of `predictedClassAtStoppingTime` on a trajectory with `τ X = ⊤`. -/
theorem predictedClassAtStoppingTime_of_eq_top {𝒳 : Type*} {L : ℕ} {g : 𝒳 → Fin (L + 1)}
    {τ : (ℕ → 𝒳) → WithTop ℕ} {X : ℕ → 𝒳} (h : τ X = ⊤) :
    predictedClassAtStoppingTime g τ X = 0 := by
  simp [predictedClassAtStoppingTime_def, h]

/-- Evaluation of `predictedClassAtStoppingTime` on a trajectory stopping at finite round `n`. -/
theorem predictedClassAtStoppingTime_of_eq_coe {𝒳 : Type*} {L : ℕ} {g : 𝒳 → Fin (L + 1)}
    {τ : (ℕ → 𝒳) → WithTop ℕ} {X : ℕ → 𝒳} {n : ℕ} (h : τ X = n) :
    predictedClassAtStoppingTime g τ X = predictedClassAtRound g X n := by
  simp [predictedClassAtStoppingTime_def, h]

/-- Joint event of finite-time stopping and identifying class `θ` at the stopping time `τ`. -/
def identifiedAtStopEvent {𝒳 : Type*} {L : ℕ} (g : 𝒳 → Fin (L + 1))
    (τ : (ℕ → 𝒳) → WithTop ℕ) (θ : Fin (L + 1)) : Set (ℕ → 𝒳) :=
  {X | τ X < ⊤ ∧ predictedClassAtStoppingTime g τ X = θ}

theorem identifiedAtStopEvent_def {𝒳 : Type*} {L : ℕ} (g : 𝒳 → Fin (L + 1))
    (τ : (ℕ → 𝒳) → WithTop ℕ) (θ : Fin (L + 1)) :
    identifiedAtStopEvent g τ θ = {X | τ X < ⊤ ∧ predictedClassAtStoppingTime g τ X = θ} := rfl

@[simp, grind =]
theorem mem_identifiedAtStopEvent_iff {𝒳 : Type*} {L : ℕ} {g : 𝒳 → Fin (L + 1)}
    {τ : (ℕ → 𝒳) → WithTop ℕ} {θ : Fin (L + 1)} {X : ℕ → 𝒳} :
    X ∈ identifiedAtStopEvent g τ θ ↔ τ X < ⊤ ∧ predictedClassAtStoppingTime g τ X = θ := Iff.rfl

/-- For every non-null alternative `θ ≠ 0`, `{X | predictedClassAtStoppingTime g τ X = θ}`
coincides with `identifiedAtStopEvent g τ θ`. -/
theorem setOf_predictedClassAtStoppingTime_eq_of_ne_zero {𝒳 : Type*} {L : ℕ}
    (g : 𝒳 → Fin (L + 1)) (τ : (ℕ → 𝒳) → WithTop ℕ) {θ : Fin (L + 1)} (hθ : θ ≠ 0) :
    {X | predictedClassAtStoppingTime g τ X = θ} = identifiedAtStopEvent g τ θ := by
  ext X
  rw [mem_ofPred_eq, mem_identifiedAtStopEvent_iff]
  refine ⟨fun h ↦ ⟨?_, h⟩, And.right⟩
  by_contra htop
  rw [not_lt_top_iff] at htop
  exact hθ (h.symm.trans (predictedClassAtStoppingTime_of_eq_top htop))

/-- Measurability of `predictedClassAtStoppingTime g τ` for measurable `g` and `τ`. -/
theorem measurable_predictedClassAtStoppingTime {𝒳 : Type*} [MeasurableSpace 𝒳] {L : ℕ}
    {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) {τ : (ℕ → 𝒳) → WithTop ℕ} (hτ : Measurable τ) :
    Measurable (predictedClassAtStoppingTime g τ) := by
  have hsingle (j : Fin (L + 1)) :
      MeasurableSet (predictedClassAtStoppingTime g τ ⁻¹' {j}) := by
    have hset : predictedClassAtStoppingTime g τ ⁻¹' {j} =
        {X | j = 0 ∧ τ X = ⊤} ∪
          ⋃ n : ℕ, ({X | τ X = (n : WithTop ℕ)} ∩ {X | predictedClassAtRound g X n = j}) := by
      ext X
      simp only [mem_preimage, mem_singleton_iff, mem_union, mem_iUnion, mem_inter_iff,
        mem_ofPred_eq]
      cases hτX : τ X with
      | top =>
        rw [predictedClassAtStoppingTime_of_eq_top hτX]
        exact ⟨fun h ↦ Or.inl ⟨h.symm, rfl⟩, fun h ↦ h.elim (fun ⟨hj, _⟩ ↦ hj.symm)
          fun ⟨_, hn, _⟩ ↦ absurd hn.symm WithTop.coe_ne_top⟩
      | coe n =>
        rw [predictedClassAtStoppingTime_of_eq_coe hτX]
        exact ⟨fun h ↦ Or.inr ⟨n, rfl, h⟩, fun h ↦ h.elim
          (fun ⟨_, htop⟩ ↦ absurd htop WithTop.coe_ne_top)
          fun ⟨_, hm, hpred⟩ ↦ WithTop.coe_inj.mp hm ▸ hpred⟩
    rw [hset]
    have htop_m : MeasurableSet {X | j = 0 ∧ τ X = ⊤} := by
      by_cases hj : j = 0
      · simp only [hj, true_and]; exact hτ (measurableSet_singleton ⊤)
      · simp [hj]
    exact htop_m.union (MeasurableSet.iUnion fun n ↦
      (hτ (measurableSet_singleton (n : WithTop ℕ))).inter
        ((measurable_predictedClassAtRound hg n) (measurableSet_singleton j)))
  intro s _
  classical
  have hs : predictedClassAtStoppingTime g τ ⁻¹' s =
      ⋃ j ∈ (Finset.univ : Finset (Fin (L + 1))),
        if j ∈ s then predictedClassAtStoppingTime g τ ⁻¹' {j} else ∅ := by
    ext X; simp
  rw [hs]
  refine Finset.measurableSet_biUnion _ fun j _ ↦ ?_
  split_ifs
  · exact hsingle j
  · exact MeasurableSet.empty

private lemma sum_Ico_two_pow_le (K : ℕ) :
    (∑ n ∈ Finset.Ico 1 K, (2 : ℝ) ^ n) ≤ (2 : ℝ) ^ K := by
  have hrange : ∀ m : ℕ, (∑ n ∈ Finset.range m, (2 : ℝ) ^ n) = (2 : ℝ) ^ m - 1 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  have hsub : Finset.Ico 1 K ⊆ Finset.range K :=
    fun n hn ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hn).2
  have hle : (∑ n ∈ Finset.Ico 1 K, (2 : ℝ) ^ n) ≤ ∑ n ∈ Finset.range K, (2 : ℝ) ^ n :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ pow_nonneg zero_le_two i
  linarith [hrange K]

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {L : ℕ} {P : Fin (L + 1) → Measure 𝒳}
  {g : 𝒳 → Fin (L + 1)}

/-- Finite-time misidentification decomposition at cutoff `K ≥ 1` via union and Markov bounds on
`classifierWealthProcess`. -/
theorem onlineMeasure_lt_top_and_predictedClassAtStoppingTime_ne_le_add_sum_integral
    (hg : Measurable g) (hsep : IsSeparableClassifier P g) (θ : Fin (L + 1))
    [IsProbabilityMeasure (P θ)] {K : ℕ} (hK : 1 ≤ K) {α : ℝ} (hα : 0 < α) :
    (onlineMeasure P θ).real {X | classifierStoppingTime g α X < ⊤ ∧
        predictedClassAtStoppingTime g (classifierStoppingTime g α) X ≠ θ} ≤
      (∑' n : ℕ, (onlineMeasure P θ).real {X | predictedClassAtRound g X (K + n) ≠ θ}) +
        α * ∑ n ∈ Finset.Ico 1 K, ∫ X, classifierWealthProcess g n X ∂(onlineMeasure P θ) := by
  let τ := classifierStoppingTime g α
  have hsub : {X | τ X < ⊤ ∧ predictedClassAtStoppingTime g τ X ≠ θ} ⊆
      {X | ∃ n ≥ K, predictedClassAtRound g X n ≠ θ} ∪
        ⋃ n ∈ Finset.Ico 1 K, {X | 1 / α ≤ classifierWealthProcess g n X} := by
    rintro X ⟨hlt, hne⟩
    obtain ⟨n, hn_eq⟩ := WithTop.ne_top_iff_exists.mp (lt_top_iff_ne_top.mp hlt)
    have hτn : τ X = (n : WithTop ℕ) := hn_eq.symm
    obtain ⟨hn1, hw⟩ :=
      wealth_ge_of_wealthStoppingTime_eq_coe (by rwa [← classifierStoppingTime_def])
    rw [predictedClassAtStoppingTime_of_eq_coe hτn] at hne
    rcases le_or_gt K n with hKn | hnK
    · exact Or.inl ⟨n, hKn, hne⟩
    · exact Or.inr (mem_biUnion (Finset.mem_Ico.mpr ⟨hn1, hnK⟩) hw)
  have h1 := onlineMeasure_exists_ge_predictedClassAtRound_ne_le_tsum hg hsep θ hK
  have h2 : (onlineMeasure P θ).real
        (⋃ n ∈ Finset.Ico 1 K, {X | 1 / α ≤ classifierWealthProcess g n X}) ≤
      α * ∑ n ∈ Finset.Ico 1 K, ∫ X, classifierWealthProcess g n X ∂(onlineMeasure P θ) :=
    ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun n _ ↦
      measureReal_one_div_le_classifierWealthProcess_le_mul_integral P θ hg n hα)).trans_eq
      (Finset.mul_sum _ _ _).symm
  exact ((measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)).trans
    (add_le_add h1 h2)

/-- Non-asymptotic misidentification bound at `classifierStoppingTime g α` for an alternative
`θ ≠ 0` and `α ∈ (0, 1)` in terms of the tail misidentification series and wealth expectations. -/
theorem onlineMeasure_predictedClassAtStoppingTime_ne_le_add_sum_integral (hg : Measurable g)
    (hsep : IsSeparableClassifier P g) {θ : Fin (L + 1)} (hθ : θ ≠ 0) [IsProbabilityMeasure (P θ)]
    {K : ℕ} (hK : 1 ≤ K) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    (onlineMeasure P θ).real
        {X | predictedClassAtStoppingTime g (classifierStoppingTime g α) X ≠ θ} ≤
      (∑' n : ℕ, (onlineMeasure P θ).real {X | predictedClassAtRound g X (K + n) ≠ θ}) +
        α * ∑ n ∈ Finset.Ico 1 K, ∫ X, classifierWealthProcess g n X ∂(onlineMeasure P θ) := by
  let τ := classifierStoppingTime g α
  let S : Set (ℕ → 𝒳) := {X | τ X < ⊤}
  have hmS : MeasurableSet S :=
    (isStoppingTime_classifierStoppingTime hg α).measurable' measurableSet_Iio
  have hS1 : (onlineMeasure P θ).real S = 1 := classifierStoppingTime_alt_eq_one P hg hsep hθ hα
  have hSc0 : (onlineMeasure P θ).real Sᶜ = 0 := by
    have hu := (measureReal_union (μ := onlineMeasure P θ) disjoint_compl_right hmS.compl).symm
    rw [union_compl_self, probReal_univ, hS1] at hu
    linarith
  have hsub : {X | predictedClassAtStoppingTime g τ X ≠ θ} ⊆
      {X | τ X < ⊤ ∧ predictedClassAtStoppingTime g τ X ≠ θ} ∪ Sᶜ := fun X hX ↦
    if hlt : τ X < ⊤ then Or.inl ⟨hlt, hX⟩ else Or.inr hlt
  have hle : (onlineMeasure P θ).real {X | predictedClassAtStoppingTime g τ X ≠ θ} ≤
      (onlineMeasure P θ).real {X | τ X < ⊤ ∧ predictedClassAtStoppingTime g τ X ≠ θ} := by
    have hmono := (measureReal_mono (μ := onlineMeasure P θ) hsub).trans (measureReal_union_le _ _)
    linarith [hmono, hSc0]
  exact hle.trans
    (onlineMeasure_lt_top_and_predictedClassAtStoppingTime_ne_le_add_sum_integral hg hsep θ hK hα.1)

/-- Non-asymptotic misidentification bound replacing the early-stopping expectation sum by
`α * (2 : ℝ) ^ K`. -/
theorem onlineMeasure_predictedClassAtStoppingTime_ne_le_add_two_pow (hg : Measurable g)
    (hsep : IsSeparableClassifier P g) {θ : Fin (L + 1)} (hθ : θ ≠ 0) [IsProbabilityMeasure (P θ)]
    {K : ℕ} (hK : 1 ≤ K) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    (onlineMeasure P θ).real
        {X | predictedClassAtStoppingTime g (classifierStoppingTime g α) X ≠ θ} ≤
      (∑' n : ℕ, (onlineMeasure P θ).real {X | predictedClassAtRound g X (K + n) ≠ θ}) +
        α * (2 : ℝ) ^ K := by
  refine (onlineMeasure_predictedClassAtStoppingTime_ne_le_add_sum_integral hg hsep hθ hK hα).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hα.1.le))
  exact (Finset.sum_le_sum fun n _ ↦ integral_classifierWealthProcess_le_two_pow P θ hg n).trans
    (sum_Ico_two_pow_le K)

/-- For every non-null alternative `θ ≠ 0`, the probability that `predictedClassAtStoppingTime`
equals `θ` at `classifierStoppingTime g α` converges to `1` as `α → 0⁺`. -/
theorem tendsto_onlineMeasure_predictedClassAtStoppingTime_eq_one (hg : Measurable g)
    (hsep : IsSeparableClassifier P g) {θ : Fin (L + 1)} (hθ : θ ≠ 0)
    [IsProbabilityMeasure (P θ)] :
    Tendsto (fun α : ℝ ↦ (onlineMeasure P θ).real
      {X | predictedClassAtStoppingTime g (classifierStoppingTime g α) X = θ})
      (𝓝[>] 0) (𝓝 1) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have htend := tendsto_tsum_onlineMeasure_predictedClassAtRound_ne_from_atTop_zero hg hsep θ
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp htend (ε / 2) (half_pos hε)
  let K : ℕ := max 1 K₀
  have hK1 : 1 ≤ K := le_max_left 1 K₀
  have htail_lt :
      (∑' n : ℕ, (onlineMeasure P θ).real {X | predictedClassAtRound g X (K + n) ≠ θ}) < ε / 2 := by
    have hd := hK₀ K (le_max_right 1 K₀)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ measureReal_nonneg)] at hd
  let δ : ℝ := min 1 ((ε / 2) / (2 : ℝ) ^ K)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos (half_pos hε) (by positivity))
  refine ⟨δ, hδ_pos, fun α hα_gt hα_dist ↦ ?_⟩
  have hα0 : 0 < α := mem_Ioi.mp hα_gt
  rw [Real.dist_eq, sub_zero, abs_of_pos hα0] at hα_dist
  have hα1 : α < 1 := hα_dist.trans_le (min_le_left _ _)
  have hα_pow : α * (2 : ℝ) ^ K < ε / 2 :=
    (mul_lt_mul_of_pos_right (hα_dist.trans_le (min_le_right _ _)) (by positivity)).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  let E : Set (ℕ → 𝒳) := {X | predictedClassAtStoppingTime g (classifierStoppingTime g α) X = θ}
  have hmE : MeasurableSet E :=
    (measurable_predictedClassAtStoppingTime hg
      (isStoppingTime_classifierStoppingTime hg α).measurable') (measurableSet_singleton θ)
  have hsum1 : (onlineMeasure P θ).real E + (onlineMeasure P θ).real Eᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right hmE.compl, union_compl_self, probReal_univ]
  have hEc_le : (onlineMeasure P θ).real Eᶜ ≤
      (∑' n : ℕ, (onlineMeasure P θ).real {X | predictedClassAtRound g X (K + n) ≠ θ}) +
        α * (2 : ℝ) ^ K :=
    onlineMeasure_predictedClassAtStoppingTime_ne_le_add_two_pow hg hsep hθ hK1 ⟨hα0, hα1⟩
  rw [Real.dist_eq, show (onlineMeasure P θ).real E - 1 = -(onlineMeasure P θ).real Eᶜ by linarith,
    abs_neg, abs_of_nonneg measureReal_nonneg]
  linarith

/-- Joint finite-stopping and modal identification event `identifiedAtStopEvent` has probability
converging to `1` as `α → 0⁺` for every `θ ≠ 0`. -/
theorem tendsto_onlineMeasure_identifiedAtStopEvent_one (hg : Measurable g)
    (hsep : IsSeparableClassifier P g) {θ : Fin (L + 1)} (hθ : θ ≠ 0)
    [IsProbabilityMeasure (P θ)] :
    Tendsto (fun α : ℝ ↦
      (onlineMeasure P θ).real (identifiedAtStopEvent g (classifierStoppingTime g α) θ))
      (𝓝[>] 0) (𝓝 1) := by
  simp_rw [← setOf_predictedClassAtStoppingTime_eq_of_ne_zero g _ hθ]
  exact tendsto_onlineMeasure_predictedClassAtStoppingTime_eq_one hg hsep hθ

end StoppingTimeIdentification

/-! ### Training–testing distribution mismatch robustness -/

section MismatchRobustness

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {L : ℕ}

/-- Pairwise confusion-margin perturbation is at most twice the pushforward normalized total
variation distance `probTvDist (confusionMeasure P g θ) (confusionMeasure Q g θ)`. -/
theorem abs_confusionPairGap_sub_le_two_mul_probTvDist (P Q : Fin (L + 1) → Measure 𝒳)
    {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) (θ : Fin (L + 1)) [IsProbabilityMeasure (P θ)]
    [IsProbabilityMeasure (Q θ)] {m : Fin (L + 1)} (hm : m ≠ θ) :
    |confusionPairGap Q g θ m - confusionPairGap P g θ m| ≤
      2 * probTvDist (confusionMeasure P g θ) (confusionMeasure Q g θ) := by
  let μP := confusionMeasure P g θ
  let μQ := confusionMeasure Q g θ
  have htri : |confusionPairGap Q g θ m - confusionPairGap P g θ m| ≤
      |μP.real {θ} - μQ.real {θ}| + |μP.real {m} - μQ.real {m}| := by
    rw [confusionPairGap_def, confusionPairGap_def,
      ← confusionMeasure_real_singleton P hg θ θ, ← confusionMeasure_real_singleton P hg θ m,
      ← confusionMeasure_real_singleton Q hg θ θ, ← confusionMeasure_real_singleton Q hg θ m]
    have heq : (μQ.real {θ} - μQ.real {m}) - (μP.real {θ} - μP.real {m}) =
        (μQ.real {θ} - μP.real {θ}) - (μQ.real {m} - μP.real {m}) := by ring
    rw [heq, abs_sub_comm (μP.real {θ}) (μQ.real {θ}), abs_sub_comm (μP.real {m}) (μQ.real {m})]
    exact abs_sub _ _
  have hpair : |μP.real {θ} - μQ.real {θ}| + |μP.real {m} - μQ.real {m}| ≤
      ∑ j : Fin (L + 1), |μP.real {j} - μQ.real {j}| := by
    let f : Fin (L + 1) → ℝ := fun j ↦ |μP.real {j} - μQ.real {j}|
    change f θ + f m ≤ ∑ j : Fin (L + 1), f j
    rw [← Finset.sum_pair hm.symm]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _
  have htv := probTvDist_eq_half_sum_abs μP μQ
  linarith

/-- By Pinsker's inequality, every `ε`-KL mismatch tuple belongs to `tvMismatchSet P g (√(ε / 2))`.
-/
theorem klMismatchSet_subset_tvMismatchSet (P : Fin (L + 1) → Measure 𝒳)
    [∀ θ, IsProbabilityMeasure (P θ)] (g : 𝒳 → Fin (L + 1)) (ε : ℝ) :
    klMismatchSet P g ε ⊆ tvMismatchSet P g (√(ε / 2)) := by
  rintro Q ⟨hQprob, hQkl⟩
  refine ⟨hQprob, fun θ ↦ ?_⟩
  have : IsProbabilityMeasure (Q θ) := hQprob θ
  exact (probTvDist_le_sqrt_half_klDiv (hQkl θ).1).trans
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (hQkl θ).2 zero_le_two))

/-- Under `Q ∈ tvMismatchSet P g ε`, every off-diagonal pairwise gap shifts by at most `2 * ε`. -/
theorem abs_confusionPairGap_sub_le_of_mem_tvMismatchSet {P Q : Fin (L + 1) → Measure 𝒳}
    {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) {θ : Fin (L + 1)} [IsProbabilityMeasure (P θ)]
    {ε : ℝ} (hQ : Q ∈ tvMismatchSet P g ε) {m : Fin (L + 1)} (hm : m ≠ θ) :
    |confusionPairGap Q g θ m - confusionPairGap P g θ m| ≤ 2 * ε := by
  have : IsProbabilityMeasure (Q θ) := hQ.1 θ
  exact (abs_confusionPairGap_sub_le_two_mul_probTvDist P Q hg θ hm).trans
    (mul_le_mul_of_nonneg_left (hQ.2 θ) zero_le_two)

/-- Under `Q ∈ klMismatchSet P g ε`, every off-diagonal pairwise gap shifts by at most `√(2 * ε)`.
-/
theorem abs_confusionPairGap_sub_le_sqrt_two_mul_of_mem_klMismatchSet
    {P Q : Fin (L + 1) → Measure 𝒳} {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) {θ : Fin (L + 1)}
    [IsProbabilityMeasure (P θ)] {ε : ℝ} (hQ : Q ∈ klMismatchSet P g ε) {m : Fin (L + 1)}
    (hm : m ≠ θ) :
    |confusionPairGap Q g θ m - confusionPairGap P g θ m| ≤ √(2 * ε) := by
  have : IsProbabilityMeasure (Q θ) := hQ.1 θ
  have htv : probTvDist (confusionMeasure P g θ) (confusionMeasure Q g θ) ≤ √(ε / 2) :=
    (probTvDist_le_sqrt_half_klDiv (hQ.2 θ).1).trans
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (hQ.2 θ).2 zero_le_two))
  have hmul : 2 * √(ε / 2) = √(2 * ε) := calc
    2 * √(ε / 2) = √4 * √(ε / 2) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    _ = √(4 * (ε / 2)) := (Real.sqrt_mul (by norm_num) _).symm
    _ = √(2 * ε) := by congr 1; ring
  exact (abs_confusionPairGap_sub_le_two_mul_probTvDist P Q hg θ hm).trans
    ((mul_le_mul_of_nonneg_left htv zero_le_two).trans_eq hmul)

/-- Separability preservation on `klMismatchSet P g ε` whenever
`ε < (1 / 2) * minSeparabilityGap P g ^ 2`. -/
theorem isSeparableClassifier_of_mem_klMismatchSet (hL : 1 ≤ L) {P Q : Fin (L + 1) → Measure 𝒳}
    [∀ θ, IsProbabilityMeasure (P θ)] {g : 𝒳 → Fin (L + 1)} (hg : Measurable g)
    (hsep : IsSeparableClassifier P g) {ε : ℝ} (hε : ε < (1 / 2) * minSeparabilityGap P g ^ 2)
    (hQ : Q ∈ klMismatchSet P g ε) :
    IsSeparableClassifier Q g := by
  have hmin_pos : 0 < minSeparabilityGap P g :=
    (isSeparableClassifier_iff_minSeparabilityGap_pos hL P g).mp hsep
  have hsqrt_lt : √(2 * ε) < minSeparabilityGap P g :=
    (Real.sqrt_lt_sqrt (mul_nonneg zero_le_two (ENNReal.toReal_nonneg.trans (hQ.2 0).2))
      (by linarith)).trans_eq (Real.sqrt_sq hmin_pos.le)
  rw [isSeparableClassifier_iff]
  intro θ m hm
  have hmin_le := minSeparabilityGap_le_confusionPairGap P g hm
  have habs := abs_le.mp (abs_confusionPairGap_sub_le_sqrt_two_mul_of_mem_klMismatchSet hg hQ hm)
  have hpos : 0 < confusionPairGap Q g θ m := by linarith
  rwa [confusionPairGap_def, sub_pos] at hpos

/-- Full Kullback–Leibler distribution-shift robustness guarantee: under
`ε < (1 / 2) * minSeparabilityGap P g ^ 2` and `Q ∈ klMismatchSet P g ε`, `g` remains separable for
`Q` with `Δ_θ - √(2 ε) ≤ Δ̃_θ ≤ Δ_θ + √(2 ε)` and level-`α`, power-one, and non-asymptotic expected
stopping time guarantees on `Q`. -/
theorem proposition_4_1_kl_mismatch_robustness (hL : 1 ≤ L) {P Q : Fin (L + 1) → Measure 𝒳}
    [∀ θ, IsProbabilityMeasure (P θ)] {g : 𝒳 → Fin (L + 1)} (hg : Measurable g)
    (hsep : IsSeparableClassifier P g) {ε : ℝ} (hε : ε < (1 / 2) * minSeparabilityGap P g ^ 2)
    (hQ : Q ∈ klMismatchSet P g ε) :
    IsSeparableClassifier Q g ∧
      (∀ θ : Fin (L + 1), θ ≠ 0 →
        0 < confusionNullGap Q g θ ∧
          confusionNullGap P g θ - √(2 * ε) ≤ confusionNullGap Q g θ ∧
          confusionNullGap Q g θ ≤ confusionNullGap P g θ + √(2 * ε)) ∧
      (∀ α ∈ Set.Ioo 0 1,
        (onlineMeasure Q 0).real {X | classifierStoppingTime g α X < ⊤} ≤ α ∧
          ∀ θ : Fin (L + 1), θ ≠ 0 →
            (onlineMeasure Q θ).real {X | classifierStoppingTime g α X < ⊤} = 1 ∧
              ∫⁻ X, ENat.toENNReal (classifierStoppingTime g α X) ∂(onlineMeasure Q θ) ≠ ⊤ ∧
              (∫⁻ X, ENat.toENNReal (classifierStoppingTime g α X) ∂(onlineMeasure Q θ)).toReal ≤
                4324 * (Real.log (2 / (α * confusionNullGap Q g θ)) /
                  confusionNullGap Q g θ ^ 2) + ((L : ℝ) + 2) * Real.pi ^ 2 / 6) := by
  have hsepQ := isSeparableClassifier_of_mem_klMismatchSet hL hg hsep hε hQ
  have : ∀ θ, IsProbabilityMeasure (Q θ) := hQ.1
  refine ⟨hsepQ, fun θ hθ ↦ ?_,
    fun α hα ↦ classifierStoppingTime_levelAlpha_powerOne_and_expected Q hg hsepQ hα⟩
  have habs := abs_le.mp
    (abs_confusionPairGap_sub_le_sqrt_two_mul_of_mem_klMismatchSet hg hQ hθ.symm)
  rw [← confusionNullGap_eq_confusionPairGap_zero Q g θ,
    ← confusionNullGap_eq_confusionPairGap_zero P g θ] at habs
  exact ⟨hsepQ.confusionNullGap_pos hθ, by linarith, by linarith⟩

/-- Asymptotic-form `O(log(1 / (α Δ̃_θ)) / Δ̃_θ^2)` expected stopping time bound under
`klMismatchSet` for `α ∈ (0, 1 / 2]`. -/
theorem exists_toReal_lintegral_le_of_mem_klMismatchSet (hL : 1 ≤ L)
    {P Q : Fin (L + 1) → Measure 𝒳} [∀ θ, IsProbabilityMeasure (P θ)] {g : 𝒳 → Fin (L + 1)}
    (hg : Measurable g) (hsep : IsSeparableClassifier P g) {ε : ℝ}
    (hε : ε < (1 / 2) * minSeparabilityGap P g ^ 2) (hQ : Q ∈ klMismatchSet P g ε)
    {θ : Fin (L + 1)} (hθ : θ ≠ 0) :
    ∃ C > 0, (∀ α ∈ Set.Ioo 0 1,
        (∫⁻ X, ENat.toENNReal (classifierStoppingTime g α X) ∂(onlineMeasure Q θ)).toReal ≤
          C * (Real.log (2 / (α * confusionNullGap Q g θ)) / confusionNullGap Q g θ ^ 2)) ∧
      (∀ α ∈ Set.Ioc 0 (1 / 2),
        (∫⁻ X, ENat.toENNReal (classifierStoppingTime g α X) ∂(onlineMeasure Q θ)).toReal ≤
          C * (Real.log (1 / (α * confusionNullGap Q g θ)) / confusionNullGap Q g θ ^ 2)) := by
  have hsepQ := isSeparableClassifier_of_mem_klMismatchSet hL hg hsep hε hQ
  have : IsProbabilityMeasure (Q θ) := hQ.1 θ
  exact exists_toReal_lintegral_classifierStoppingTime_le Q hg hsepQ hθ

/-- Separability preservation on `tvMismatchSet P g ε` whenever
`ε < (1 / 2) * minSeparabilityGap P g`. -/
theorem isSeparableClassifier_of_mem_tvMismatchSet {P Q : Fin (L + 1) → Measure 𝒳}
    [∀ θ, IsProbabilityMeasure (P θ)] {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) {ε : ℝ}
    (hε : ε < (1 / 2) * minSeparabilityGap P g) (hQ : Q ∈ tvMismatchSet P g ε) :
    IsSeparableClassifier Q g := by
  rw [isSeparableClassifier_iff]
  intro θ m hm
  have hmin_le := minSeparabilityGap_le_confusionPairGap P g hm
  have habs := abs_le.mp (abs_confusionPairGap_sub_le_of_mem_tvMismatchSet hg hQ hm)
  have hpos : 0 < confusionPairGap Q g θ m := by linarith
  rwa [confusionPairGap_def, sub_pos] at hpos

/-- Total-variation distribution-shift robustness guarantee: under
`ε < (1 / 2) * minSeparabilityGap P g` and `Q ∈ tvMismatchSet P g ε`, `g` remains separable for `Q`
with `Δ_θ - 2 ε ≤ Δ̃_θ ≤ Δ_θ + 2 ε` and full sequential guarantees on `Q`. -/
theorem tv_mismatch_robustness {P Q : Fin (L + 1) → Measure 𝒳}
    [∀ θ, IsProbabilityMeasure (P θ)] {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) {ε : ℝ}
    (hε : ε < (1 / 2) * minSeparabilityGap P g) (hQ : Q ∈ tvMismatchSet P g ε) :
    IsSeparableClassifier Q g ∧
      (∀ θ : Fin (L + 1), θ ≠ 0 →
        0 < confusionNullGap Q g θ ∧
          confusionNullGap P g θ - 2 * ε ≤ confusionNullGap Q g θ ∧
          confusionNullGap Q g θ ≤ confusionNullGap P g θ + 2 * ε) ∧
      (∀ α ∈ Set.Ioo 0 1,
        (onlineMeasure Q 0).real {X | classifierStoppingTime g α X < ⊤} ≤ α ∧
          ∀ θ : Fin (L + 1), θ ≠ 0 →
            (onlineMeasure Q θ).real {X | classifierStoppingTime g α X < ⊤} = 1 ∧
              ∫⁻ X, ENat.toENNReal (classifierStoppingTime g α X) ∂(onlineMeasure Q θ) ≠ ⊤ ∧
              (∫⁻ X, ENat.toENNReal (classifierStoppingTime g α X) ∂(onlineMeasure Q θ)).toReal ≤
                4324 * (Real.log (2 / (α * confusionNullGap Q g θ)) /
                  confusionNullGap Q g θ ^ 2) + ((L : ℝ) + 2) * Real.pi ^ 2 / 6) := by
  have hsepQ := isSeparableClassifier_of_mem_tvMismatchSet hg hε hQ
  have : ∀ θ, IsProbabilityMeasure (Q θ) := hQ.1
  refine ⟨hsepQ, fun θ hθ ↦ ?_,
    fun α hα ↦ classifierStoppingTime_levelAlpha_powerOne_and_expected Q hg hsepQ hα⟩
  have habs := abs_le.mp (abs_confusionPairGap_sub_le_of_mem_tvMismatchSet hg hQ hθ.symm)
  rw [← confusionNullGap_eq_confusionPairGap_zero Q g θ,
    ← confusionNullGap_eq_confusionPairGap_zero P g θ] at habs
  exact ⟨hsepQ.confusionNullGap_pos hθ, by linarith, by linarith⟩

private lemma bernoulliFin2_real_zero (p : unitInterval) :
    (bernoulliMeasure (0 : Fin 2) 1 p).real {0} = (p : ℝ) :=
  bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton 0) rfl (by decide)

private lemma bernoulliFin2_real_one (p : unitInterval) :
    (bernoulliMeasure (0 : Fin 2) 1 p).real {1} = 1 - (p : ℝ) :=
  bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton 1) (by decide) rfl

/-- Concrete witness showing that a distribution shift inside `klMismatchSet` (and `tvMismatchSet`)
within the robustness radius `(1 / 2) * minSeparabilityGap P id ^ 2` can strictly increase
`confusionNullGap` and strictly decrease the theoretical stopping-time upper bound. -/
theorem exists_klMismatch_strictly_larger_gap :
    ∃ (P Q : Fin 2 → Measure (Fin 2)) (ε : ℝ),
      (∀ θ, IsProbabilityMeasure (P θ)) ∧ 0 < ε ∧ IsSeparableClassifier P id ∧
        ε < (1 / 2) * minSeparabilityGap P id ^ 2 ∧
        Q ∈ klMismatchSet P id ε ∧ Q ∈ tvMismatchSet P id (√(ε / 2)) ∧
        confusionNullGap P id 1 < confusionNullGap Q id 1 := by
  let p0 : unitInterval := ⟨3 / 4, by norm_num⟩
  let p1 : unitInterval := ⟨1 / 4, by norm_num⟩
  let q1 : unitInterval := ⟨1 / 5, by norm_num⟩
  let P : Fin 2 → Measure (Fin 2) := ![bernoulliMeasure 0 1 p0, bernoulliMeasure 0 1 p1]
  let Q : Fin 2 → Measure (Fin 2) := ![bernoulliMeasure 0 1 p0, bernoulliMeasure 0 1 q1]
  have hPprob : ∀ θ, IsProbabilityMeasure (P θ) := fun θ ↦ by
    fin_cases θ <;> dsimp [P] <;> infer_instance
  have hQprob : ∀ θ, IsProbabilityMeasure (Q θ) := fun θ ↦ by
    fin_cases θ <;> dsimp [Q] <;> infer_instance
  have hcmP (θ : Fin 2) : confusionMeasure P id θ = P θ := by
    rw [confusionMeasure_def, Measure.map_id]
  have hcmQ (θ : Fin 2) : confusionMeasure Q id θ = Q θ := by
    rw [confusionMeasure_def, Measure.map_id]
  have hcP (θ m : Fin 2) : confusionProb P id θ m = (P θ).real {m} := by
    rw [← confusionMeasure_real_singleton P measurable_id θ m, hcmP]
  have hcQ (θ m : Fin 2) : confusionProb Q id θ m = (Q θ).real {m} := by
    rw [← confusionMeasure_real_singleton Q measurable_id θ m, hcmQ]
  have hgapP : ∀ θ m : Fin 2, m ≠ θ → confusionPairGap P id θ m = 1 / 2 := by
    intro θ m hm
    rw [confusionPairGap_def, hcP, hcP]
    fin_cases θ <;> fin_cases m
    · exact absurd rfl hm
    · dsimp [P, p0]; rw [bernoulliFin2_real_zero, bernoulliFin2_real_one]; norm_num
    · dsimp [P, p1]; rw [bernoulliFin2_real_one, bernoulliFin2_real_zero]; norm_num
    · exact absurd rfl hm
  have hsepP : IsSeparableClassifier P id := by
    rw [isSeparableClassifier_iff]
    intro θ m hm
    have h := hgapP θ m hm
    rw [confusionPairGap_def] at h
    linarith
  have hminP : minSeparabilityGap P id = 1 / 2 := by
    refine le_antisymm ?_ ((le_minSeparabilityGap_iff le_rfl).mpr fun θ m hm ↦ (hgapP θ m hm).ge)
    exact (minSeparabilityGap_le_confusionPairGap P id (θ := 1) (m := 0) (by decide)).trans_eq
      (hgapP 1 0 (by decide))
  have hQ_kl : Q ∈ klMismatchSet P id (1 / 16) := by
    rw [mem_klMismatchSet_iff_ofReal (by norm_num)]
    refine ⟨hQprob, fun θ ↦ ?_⟩
    rw [hcmP, hcmQ]
    fin_cases θ
    · dsimp [P, Q]; simp
    · dsimp [P, Q]
      have hQ1_ne : ∀ x : Fin 2, bernoulliMeasure (0 : Fin 2) 1 q1 {x} ≠ 0 := by
        intro x hx
        have hr : (bernoulliMeasure (0 : Fin 2) 1 q1).real {x} = 0 := by simp [measureReal_def, hx]
        fin_cases x
        · change (bernoulliMeasure (0 : Fin 2) 1 q1).real {0} = 0 at hr
          rw [bernoulliFin2_real_zero] at hr; dsimp [q1] at hr; norm_num at hr
        · change (bernoulliMeasure (0 : Fin 2) 1 q1).real {1} = 0 at hr
          rw [bernoulliFin2_real_one] at hr; dsimp [q1] at hr; norm_num at hr
      rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hQ1_ne, Fin.sum_univ_two,
        bernoulliFin2_real_zero, bernoulliFin2_real_zero,
        bernoulliFin2_real_one, bernoulliFin2_real_one, probReal_univ, probReal_univ]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp [p1, q1]
      have hl1 := Real.log_le_sub_one_of_pos (x := (1 / 4 : ℝ) / (1 / 5)) (by norm_num)
      have hl2 := Real.log_le_sub_one_of_pos (x := (1 - 1 / 4 : ℝ) / (1 - 1 / 5)) (by norm_num)
      linarith
  have hQ_tv : Q ∈ tvMismatchSet P id (√((1 / 16 : ℝ) / 2)) :=
    klMismatchSet_subset_tvMismatchSet P id (1 / 16) hQ_kl
  have hnull_lt : confusionNullGap P id 1 < confusionNullGap Q id 1 := by
    rw [confusionNullGap_eq_confusionPairGap_zero, hgapP 1 0 (by decide),
      confusionNullGap_def, hcQ, hcQ]
    dsimp [Q, q1]
    rw [bernoulliFin2_real_one, bernoulliFin2_real_zero]
    dsimp [q1]; norm_num
  exact ⟨P, Q, 1 / 16, hPprob, by norm_num, hsepP, by rw [hminP]; norm_num, hQ_kl, hQ_tv, hnull_lt⟩

end MismatchRobustness

/-! ### Constant-weight two-classifier mixture sequential guarantees -/

section TwoClassifierMixture

variable {𝒳 : Type*} {L : ℕ}

/-- Pointwise lower bound on constant-weight `twoClassifierMixtureWealth` via its first component.
-/
theorem twoClassifierMixtureWealth_const_ge_left (g₁ g₂ : 𝒳 → Fin (L + 1)) (w₁ : ℝ) {w₂ : ℝ}
    (hw₂ : 0 ≤ w₂) (n : ℕ) (X : ℕ → 𝒳) :
    w₁ * classifierWealthProcess g₁ n X ≤
      twoClassifierMixtureWealth g₁ g₂ (fun _ _ ↦ w₁) (fun _ _ ↦ w₂) n X := by
  rw [twoClassifierMixtureWealth_def]
  linarith [mul_nonneg hw₂ (classifierWealthProcess_nonneg g₂ n X)]

/-- Pointwise lower bound on constant-weight `twoClassifierMixtureWealth` via its second component.
-/
theorem twoClassifierMixtureWealth_const_ge_right (g₁ g₂ : 𝒳 → Fin (L + 1)) {w₁ : ℝ}
    (hw₁ : 0 ≤ w₁) (w₂ : ℝ) (n : ℕ) (X : ℕ → 𝒳) :
    w₂ * classifierWealthProcess g₂ n X ≤
      twoClassifierMixtureWealth g₁ g₂ (fun _ _ ↦ w₁) (fun _ _ ↦ w₂) n X := by
  rw [twoClassifierMixtureWealth_def]
  linarith [mul_nonneg hw₁ (classifierWealthProcess_nonneg g₁ n X)]

/-- Stopping time of constant-weight `twoClassifierMixtureWealth` at level `α` never exceeds
`classifierStoppingTime g₁ (α * w₁)`. -/
theorem wealthStoppingTime_twoClassifierMixtureWealth_const_le_left (g₁ g₂ : 𝒳 → Fin (L + 1))
    {α w₁ w₂ : ℝ} (hα : 0 < α) (hw₁ : 0 < w₁) (hw₂ : 0 ≤ w₂) (X : ℕ → 𝒳) :
    wealthStoppingTime (twoClassifierMixtureWealth g₁ g₂ (fun _ _ ↦ w₁) (fun _ _ ↦ w₂)) α X ≤
      classifierStoppingTime g₁ (α * w₁) X := by
  rw [classifierStoppingTime_def, wealthStoppingTime_def, wealthStoppingTime_def]
  refine sInf_le_sInf (image_mono fun n ⟨hn1, hge⟩ ↦ ⟨hn1, ?_⟩)
  have hmul : 1 / α ≤ w₁ * classifierWealthProcess g₁ n X :=
    (show 1 / α = w₁ * (1 / (α * w₁)) by field_simp [hα.ne', hw₁.ne']).trans_le
      (mul_le_mul_of_nonneg_left hge hw₁.le)
  exact hmul.trans (twoClassifierMixtureWealth_const_ge_left g₁ g₂ w₁ hw₂ n X)

/-- Stopping time of constant-weight `twoClassifierMixtureWealth` at level `α` never exceeds
`classifierStoppingTime g₂ (α * w₂)`. -/
theorem wealthStoppingTime_twoClassifierMixtureWealth_const_le_right (g₁ g₂ : 𝒳 → Fin (L + 1))
    {α w₁ w₂ : ℝ} (hα : 0 < α) (hw₁ : 0 ≤ w₁) (hw₂ : 0 < w₂) (X : ℕ → 𝒳) :
    wealthStoppingTime (twoClassifierMixtureWealth g₁ g₂ (fun _ _ ↦ w₁) (fun _ _ ↦ w₂)) α X ≤
      classifierStoppingTime g₂ (α * w₂) X := by
  rw [classifierStoppingTime_def, wealthStoppingTime_def, wealthStoppingTime_def]
  refine sInf_le_sInf (image_mono fun n ⟨hn1, hge⟩ ↦ ⟨hn1, ?_⟩)
  have hmul : 1 / α ≤ w₂ * classifierWealthProcess g₂ n X :=
    (show 1 / α = w₂ * (1 / (α * w₂)) by field_simp [hα.ne', hw₂.ne']).trans_le
      (mul_le_mul_of_nonneg_left hge hw₂.le)
  exact hmul.trans (twoClassifierMixtureWealth_const_ge_right g₁ g₂ hw₁ w₂ n X)

section MeasurableMixture

variable [MeasurableSpace 𝒳] (P : Fin (L + 1) → Measure 𝒳)

/-- Stopping rule of constant-weight `twoClassifierMixtureWealth` is an `onlineFiltration` stopping
time whenever both classifiers are measurable. -/
theorem isStoppingTime_wealthStoppingTime_twoClassifierMixtureWealth_const
    {g₁ g₂ : 𝒳 → Fin (L + 1)} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) (w₁ w₂ α : ℝ) :
    IsStoppingTime (onlineFiltration 𝒳)
      (wealthStoppingTime (twoClassifierMixtureWealth g₁ g₂ (fun _ _ ↦ w₁) (fun _ _ ↦ w₂)) α) := by
  refine isStoppingTime_wealthStoppingTime (fun n ↦ ?_) α
  change StronglyMeasurable[onlineFiltration 𝒳 n]
    (fun X ↦ w₁ * classifierWealthProcess g₁ n X + w₂ * classifierWealthProcess g₂ n X)
  exact ((stronglyAdapted_classifierWealthProcess hg₁ n).const_mul w₁).add
    ((stronglyAdapted_classifierWealthProcess hg₂ n).const_mul w₂)

/-- Level-`α`, power-one, and non-asymptotic expected stopping time guarantee for the
constant-weight two-classifier mixture wealth test when `0 ≤ w₁`, `0 < w₂`, and `w₁ + w₂ ≤ 1`. -/
theorem twoClassifierMixtureWealth_const_levelAlpha_powerOne_and_expected
    [∀ θ, IsProbabilityMeasure (P θ)] {g₁ g₂ : 𝒳 → Fin (L + 1)} (hg₁ : Measurable g₁)
    (hg₂ : Measurable g₂) (hsep₁ : IsSeparableClassifier P g₁)
    (hsep₂ : IsSeparableClassifier P g₂) {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 < w₂)
    (hw : w₁ + w₂ ≤ 1) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    let τmix := wealthStoppingTime
      (twoClassifierMixtureWealth g₁ g₂ (fun _ _ ↦ w₁) (fun _ _ ↦ w₂)) α
    (onlineMeasure P 0).real {X | τmix X < ⊤} ≤ α ∧
      ∀ θ : Fin (L + 1), θ ≠ 0 →
        (onlineMeasure P θ).real {X | τmix X < ⊤} = 1 ∧
          ∫⁻ X, ENat.toENNReal (τmix X) ∂(onlineMeasure P θ) ≠ ⊤ ∧
          (∫⁻ X, ENat.toENNReal (τmix X) ∂(onlineMeasure P θ)).toReal ≤
            4324 * (Real.log (2 / (α * w₂ * confusionNullGap P g₂ θ)) /
              confusionNullGap P g₂ θ ^ 2) + ((L : ℝ) + 2) * Real.pi ^ 2 / 6 := by
  intro τmix
  have hαw₂ : α * w₂ ∈ Set.Ioo 0 1 :=
    ⟨mul_pos hα.1 hw₂, (mul_le_of_le_one_right hα.1.le (by linarith)).trans_lt hα.2⟩
  refine ⟨twoClassifierMixtureWealth_const_null_le P hg₁ hg₂ hsep₁ hsep₂ hw₁ hw₂.le hw hα.1,
    fun θ hθ ↦ ?_⟩
  have hdom (X : ℕ → 𝒳) : τmix X ≤ classifierStoppingTime g₂ (α * w₂) X :=
    wealthStoppingTime_twoClassifierMixtureWealth_const_le_right g₁ g₂ hα.1 hw₁ hw₂ X
  have hsub : {X | classifierStoppingTime g₂ (α * w₂) X < ⊤} ⊆ {X | τmix X < ⊤} :=
    fun X hX ↦ (hdom X).trans_lt hX
  have hp1 : (onlineMeasure P θ).real {X | τmix X < ⊤} = 1 :=
    le_antisymm ((measureReal_mono (subset_univ _)).trans_eq probReal_univ)
      ((classifierStoppingTime_alt_eq_one P hg₂ hsep₂ hθ hαw₂).symm.trans_le
        (measureReal_mono hsub (measure_ne_top _ _)))
  have hlint_le : ∫⁻ X, ENat.toENNReal (τmix X) ∂(onlineMeasure P θ) ≤
      ∫⁻ X, ENat.toENNReal (classifierStoppingTime g₂ (α * w₂) X) ∂(onlineMeasure P θ) :=
    lintegral_mono fun X ↦ ENat.toENNReal_mono (hdom X)
  have hfin₂ := lintegral_classifierStoppingTime_ne_top P hg₂ hsep₂ hθ hαw₂
  have hfin : ∫⁻ X, ENat.toENNReal (τmix X) ∂(onlineMeasure P θ) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin₂ hlint_le
  have htr : (∫⁻ X, ENat.toENNReal (τmix X) ∂(onlineMeasure P θ)).toReal ≤
      4324 * (Real.log (2 / (α * w₂ * confusionNullGap P g₂ θ)) /
        confusionNullGap P g₂ θ ^ 2) + ((L : ℝ) + 2) * Real.pi ^ 2 / 6 :=
    (ENNReal.toReal_mono hfin₂ hlint_le).trans
      (by simpa only [mul_assoc] using
        toReal_lintegral_classifierStoppingTime_le_log_add P hg₂ hsep₂ hθ hαw₂)
  exact ⟨hp1, hfin, htr⟩

/-- When both mixture weights are strictly positive with `w₁ + w₂ ≤ 1`, the expected stopping time
of `twoClassifierMixtureWealth` achieves the minimum of the two weighted single-classifier bounds.
-/
theorem twoClassifierMixtureWealth_const_toReal_lintegral_le_min
    [∀ θ, IsProbabilityMeasure (P θ)] {g₁ g₂ : 𝒳 → Fin (L + 1)} (hg₁ : Measurable g₁)
    (hg₂ : Measurable g₂) (hsep₁ : IsSeparableClassifier P g₁)
    (hsep₂ : IsSeparableClassifier P g₂) {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hw : w₁ + w₂ ≤ 1) {θ : Fin (L + 1)} (hθ : θ ≠ 0) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    (∫⁻ X, ENat.toENNReal
        (wealthStoppingTime (twoClassifierMixtureWealth g₁ g₂ (fun _ _ ↦ w₁) (fun _ _ ↦ w₂)) α X)
        ∂(onlineMeasure P θ)).toReal ≤
      min (4324 * (Real.log (2 / (α * w₁ * confusionNullGap P g₁ θ)) /
            confusionNullGap P g₁ θ ^ 2))
          (4324 * (Real.log (2 / (α * w₂ * confusionNullGap P g₂ θ)) /
            confusionNullGap P g₂ θ ^ 2)) +
        ((L : ℝ) + 2) * Real.pi ^ 2 / 6 := by
  have h₂ := (twoClassifierMixtureWealth_const_levelAlpha_powerOne_and_expected P hg₁ hg₂ hsep₁
    hsep₂ hw₁.le hw₂ hw hα).2 θ hθ
  have hcomm : twoClassifierMixtureWealth g₁ g₂ (fun _ _ ↦ w₁) (fun _ _ ↦ w₂) =
      twoClassifierMixtureWealth g₂ g₁ (fun _ _ ↦ w₂) (fun _ _ ↦ w₁) := by
    ext n X; simp [twoClassifierMixtureWealth_def, add_comm]
  have h₁ := (twoClassifierMixtureWealth_const_levelAlpha_powerOne_and_expected P hg₂ hg₁ hsep₂
    hsep₁ hw₂.le hw₁ (by linarith) hα).2 θ hθ
  exact (le_min (hcomm ▸ h₁.2.2) h₂.2.2).trans_eq (min_add_add_right _ _ _)

end MeasurableMixture

end TwoClassifierMixture

end Papers.arxiv_2603_20135
