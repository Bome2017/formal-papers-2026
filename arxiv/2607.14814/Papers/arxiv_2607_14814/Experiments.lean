module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhia-Elhaq Ouerfelli, Sylvain Arlot, Kevin
   Bleakley, Patrick Pamphile, "Post Hoc Inference for Component Attribution in Multivariate
   Change-Point Detection", arXiv:2607.14814 (v1), https://arxiv.org/abs/2607.14814. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14814.Holdout

/-!
# Block-Wise Post Hoc Attribution, FWER Control, and Benchmark Procedures

This module formalizes Section 3.3 (Block-wise post hoc attribution, Remarks on joint
distributional changes and extension to multiple blocks) and Section 4.1 (Benchmark procedures:
Oracle test and Naive test) of Dhia-Elhaq Ouerfelli, Sylvain Arlot, Kevin Bleakley, and Patrick
Pamphile, *"Post Hoc Inference for Component Attribution in Multivariate Change-Point Detection"*
(`arXiv:2607.14814v1`).

## Main declarations

- `Papers.arxiv_2607_14814.sharedLocalization_fwer_le_nullCard`,
  `Papers.arxiv_2607_14814.sharedLocalization_fwer_le`,
  `Papers.arxiv_2607_14814.sharedLocalization_fwer_biUnion_le`,
  `Papers.arxiv_2607_14814.sharedLocalization_fwer_bonferroni_le`,
  `Papers.arxiv_2607_14814.sharedLocalization_twoBlock_fwer_le`: shared-localization family-wise
  error rate (FWER) union bounds across `L` blocks (`\alpha_0 + L \alpha_1`), Bonferroni scaling
  (`\alpha_0 + \alpha_1`), and the two-block specialization (`\alpha_0 + 2 \alpha_1`).
- `Papers.arxiv_2607_14814.gtst_multiBlock_fwer_le`,
  `Papers.arxiv_2607_14814.gtst_twoBlock_fwer_le`,
  `Papers.arxiv_2607_14814.gtst_computable_multiBlock_fwer_le`,
  `Papers.arxiv_2607_14814.gtst_computable_twoBlock_fwer_le`,
  `Papers.arxiv_2607_14814.holdout_multiBlock_fwer_le`,
  `Papers.arxiv_2607_14814.holdout_twoBlock_fwer_le`: concrete FWER guarantees for exact GTST,
  computable GTST, and Hold-out block-wise attribution under a shared detection step.
- `Papers.arxiv_2607_14814.jointShiftTimeSeries`,
  `Papers.arxiv_2607_14814.jointShiftTimeSeries_segLaw_ne`,
  `Papers.arxiv_2607_14814.jointShiftTimeSeries_localNull_fst_and_snd`,
  `Papers.arxiv_2607_14814.exists_jointShift_localNull_both_blocks`: explicit multivariate
  segmented time series exhibiting a genuine global change-point driven purely by inter-block
  dependence while both marginal block distributions remain invariant.
- `Papers.arxiv_2607_14814.oracleStat`,
  `Papers.arxiv_2607_14814.oracleStat_typeI_error_le`: oracle two-sample benchmark procedure
  `T_{\alpha_1}^{\mathcal Z, \mathrm{oracle}}` and its exact level-`\alpha_1` Type I error bound.
- `Papers.arxiv_2607_14814.naiveStat`,
  `Papers.arxiv_2607_14814.firstElemDiffTest`,
  `Papers.arxiv_2607_14814.isLevelTwoSampleTest_firstElemDiffTest`,
  `Papers.arxiv_2607_14814.naiveCounterexampleTimeSeries`,
  `Papers.arxiv_2607_14814.naiveEstSeg`,
  `Papers.arxiv_2607_14814.naiveStat_counterexample_prob_eq`,
  `Papers.arxiv_2607_14814.exists_naiveStat_typeI_error_gt`: naive plug-in benchmark procedure
  `T_{\alpha_1}^{\mathcal Z, \mathrm{naive}}` and an explicit counterexample on a concrete
  probability space showing failure of nominal Type I error control (`7 / 16 > 1 / 4`).

## Source correspondence

- `03_methodes_noproof.tex`: Section 3.3 (Block-wise post hoc
  attribution, Remark on joint distributional changes, Remark on extension to multiple blocks).
- `04_experiments.tex`: , Section 4.1
  (Benchmark procedures: Oracle test and Naive test).

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

namespace Papers.arxiv_2607_14814

/-! ### 1. Block-Wise Post Hoc Attribution and Shared-Localization FWER Control -/

section SharedLocalizationFWER

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Shared-localization FWER bound in terms of the number of true null blocks: if a single
detection event `E` satisfies `\mathbb{P}(E^c) \le \alpha_0` and each null block `b \in L`
satisfies `\mathbb{P}(E \cap R_b) \le \alpha_1`, then the probability of rejecting at least one
null block is at most `\alpha_0 + |L_0| \alpha_1`, where `L_0 = \{b \in L : \mathrm{IsNull}(b)\}`.
-/
theorem sharedLocalization_fwer_le_nullCard [IsFiniteMeasure μ]
    {E : Set Ω} {α₀ α₁ : ℝ} (hE : μ.real Eᶜ ≤ α₀)
    (L : Finset ι) (IsNull : ι → Prop) [DecidablePred IsNull]
    (R : ι → Set Ω)
    (hR : ∀ b ∈ L, IsNull b → μ.real (E ∩ R b) ≤ α₁) :
    μ.real (⋃ b ∈ L.filter IsNull, R b) ≤ α₀ + ((L.filter IsNull).card : ℝ) * α₁ := by
  let S : Finset ι := L.filter IsNull
  have hcover : (⋃ b ∈ S, R b) ⊆ Eᶜ ∪ ⋃ b ∈ S, (E ∩ R b) := by
    intro ω hω
    by_cases hωE : ω ∈ E
    · rcases Set.mem_iUnion₂.mp hω with ⟨b, hb, hωR⟩
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨b, hb, hωE, hωR⟩)
    · exact Or.inl hωE
  have hsum_le : ∑ b ∈ S, μ.real (E ∩ R b) ≤ ∑ _b ∈ S, α₁ := by
    refine Finset.sum_le_sum fun b hb ↦ ?_
    rcases Finset.mem_filter.mp hb with ⟨hbL, hbNull⟩
    exact hR b hbL hbNull
  calc
    μ.real (⋃ b ∈ S, R b)
      ≤ μ.real (Eᶜ ∪ ⋃ b ∈ S, (E ∩ R b)) := measureReal_mono hcover
    _ ≤ μ.real Eᶜ + μ.real (⋃ b ∈ S, (E ∩ R b)) := measureReal_union_le _ _
    _ ≤ μ.real Eᶜ + ∑ b ∈ S, μ.real (E ∩ R b) :=
      add_le_add le_rfl (measureReal_biUnion_finset_le S (fun b ↦ E ∩ R b))
    _ ≤ α₀ + ∑ _b ∈ S, α₁ := add_le_add hE hsum_le
    _ = α₀ + (S.card : ℝ) * α₁ := by simp

/-- Shared-localization FWER bound across `L` tested blocks: under a shared detection event `E`
with `\mathbb{P}(E^c) \le \alpha_0` and per-block conditional error `\alpha_1 \ge 0`, the
family-wise error rate satisfies `\mathrm{FWER} \le \alpha_0 + |L| \alpha_1`. -/
theorem sharedLocalization_fwer_le [IsFiniteMeasure μ]
    {E : Set Ω} {α₀ α₁ : ℝ} (hα₁ : 0 ≤ α₁) (hE : μ.real Eᶜ ≤ α₀)
    (L : Finset ι) (IsNull : ι → Prop) [DecidablePred IsNull]
    (R : ι → Set Ω)
    (hR : ∀ b ∈ L, IsNull b → μ.real (E ∩ R b) ≤ α₁) :
    μ.real (⋃ b ∈ L.filter IsNull, R b) ≤ α₀ + (L.card : ℝ) * α₁ := by
  have hcard : ((L.filter IsNull).card : ℝ) ≤ (L.card : ℝ) := by
    exact_mod_cast Finset.card_filter_le L IsNull
  exact (sharedLocalization_fwer_le_nullCard hE L IsNull R hR).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hcard hα₁))

/-- Decidability-free shared-localization FWER bound across `L` tested blocks using an indexed
union over null blocks: `\mathbb{P}(\bigcup_{b \in L, \, \mathrm{IsNull}(b)} R_b) \le
\alpha_0 + |L| \alpha_1`. -/
theorem sharedLocalization_fwer_biUnion_le [IsFiniteMeasure μ]
    {E : Set Ω} {α₀ α₁ : ℝ} (hα₁ : 0 ≤ α₁) (hE : μ.real Eᶜ ≤ α₀)
    (L : Finset ι) (IsNull : ι → Prop)
    (R : ι → Set Ω)
    (hR : ∀ b ∈ L, IsNull b → μ.real (E ∩ R b) ≤ α₁) :
    μ.real (⋃ (b ∈ L) (_ : IsNull b), R b) ≤ α₀ + (L.card : ℝ) * α₁ := by
  classical
  have hEq : (⋃ (b ∈ L) (_ : IsNull b), R b) = ⋃ b ∈ L.filter IsNull, R b := by
    ext ω
    simp only [Set.mem_iUnion, Finset.mem_filter, exists_prop]
    exact ⟨fun ⟨b, hbL, hbn, hR⟩ ↦ ⟨b, ⟨hbL, hbn⟩, hR⟩,
      fun ⟨b, ⟨hbL, hbn⟩, hR⟩ ↦ ⟨b, hbL, hbn, hR⟩⟩
  rw [hEq]
  exact sharedLocalization_fwer_le hα₁ hE L IsNull R hR

/-- Bonferroni-corrected shared-localization FWER bound: testing `L` nonempty blocks each at
conditional level `\alpha_1 / |L|` controls the FWER at `\alpha_0 + \alpha_1`. -/
theorem sharedLocalization_fwer_bonferroni_le [IsFiniteMeasure μ]
    {E : Set Ω} {α₀ α₁ : ℝ} (hα₁ : 0 ≤ α₁) (hE : μ.real Eᶜ ≤ α₀)
    (L : Finset ι) (hL : L.Nonempty) (IsNull : ι → Prop) [DecidablePred IsNull]
    (R : ι → Set Ω)
    (hR : ∀ b ∈ L, IsNull b → μ.real (E ∩ R b) ≤ α₁ / (L.card : ℝ)) :
    μ.real (⋃ b ∈ L.filter IsNull, R b) ≤ α₀ + α₁ := by
  have hLpos : (0 : ℝ) < (L.card : ℝ) := by exact_mod_cast hL.card_pos
  have hbound := sharedLocalization_fwer_le (div_nonneg hα₁ hLpos.le) hE L IsNull R hR
  rwa [mul_div_cancel₀ α₁ hLpos.ne'] at hbound

/-- Two-block specialization of the shared-localization FWER bound: regardless of whether 0, 1, or
2 blocks satisfy the local null hypothesis, the probability of a false positive in Block 1 or
Block 2 is at most `\alpha_0 + 2 \alpha_1`. -/
theorem sharedLocalization_twoBlock_fwer_le [IsFiniteMeasure μ]
    {E : Set Ω} {α₀ α₁ : ℝ} (hα₁ : 0 ≤ α₁) (hE : μ.real Eᶜ ≤ α₀)
    (IsNull₁ IsNull₂ : Prop) (R₁ R₂ : Set Ω)
    (hR₁ : IsNull₁ → μ.real (E ∩ R₁) ≤ α₁)
    (hR₂ : IsNull₂ → μ.real (E ∩ R₂) ≤ α₁) :
    μ.real {ω | (IsNull₁ ∧ ω ∈ R₁) ∨ (IsNull₂ ∧ ω ∈ R₂)} ≤ α₀ + 2 * α₁ := by
  let IsNull : Fin 2 → Prop := fun k ↦ if k = 0 then IsNull₁ else IsNull₂
  let R : Fin 2 → Set Ω := fun k ↦ if k = 0 then R₁ else R₂
  have hEq : {ω | (IsNull₁ ∧ ω ∈ R₁) ∨ (IsNull₂ ∧ ω ∈ R₂)} =
      ⋃ (k ∈ (Finset.univ : Finset (Fin 2))) (_ : IsNull k), R k := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, true_and, exists_prop]
    constructor
    · rintro (⟨h1, hR⟩ | ⟨h2, hR⟩)
      · exact ⟨0, by simpa [IsNull] using h1, by simpa [R] using hR⟩
      · exact ⟨1, by simpa [IsNull] using h2, by simpa [R] using hR⟩
    · rintro ⟨k, hk, hRk⟩
      fin_cases k
      · exact Or.inl ⟨by simpa [IsNull] using hk, by simpa [R] using hRk⟩
      · exact Or.inr ⟨by simpa [IsNull] using hk, by simpa [R] using hRk⟩
  have hbound := sharedLocalization_fwer_biUnion_le hα₁ hE (Finset.univ : Finset (Fin 2)) IsNull R
    (fun k _ hk ↦ by
      fin_cases k
      · exact hR₁ (by simpa [IsNull] using hk)
      · exact hR₂ (by simpa [IsNull] using hk))
  rw [hEq]
  simpa using hbound

end SharedLocalizationFWER

section ConcreteMethodFWER

variable {Ω XSpace : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [MeasurableSpace XSpace] {n : ℤ} {κ : ℕ}

/-- Multi-block FWER control for the exact GTST procedure under a shared localization event:
when `L` blocks are tested at conditional level `\alpha_1` after a single global detection step
with error probability at most `\alpha_0`, the FWER is at most `\alpha_0 + |L| \alpha_1`. -/
theorem gtst_multiBlock_fwer_le [IsProbabilityMeasure μ]
    (M : SegmentedTimeSeries Ω μ XSpace n κ)
    {ι : Type*} (L : Finset ι)
    {ZSpace : ι → Type*} [∀ b, MeasurableSpace (ZSpace b)]
    {ϕ : ∀ b, XSpace → ZSpace b} (hϕ : ∀ b ∈ L, Measurable (ϕ b))
    {T : ∀ b, Finset ℤ → Finset ℤ → (ℤ → ZSpace b) → ℕ} {α₀ α₁ : ℝ}
    (hT : ∀ b ∈ L, IsLevelTwoSampleTest Ω (ZSpace b) (T b) α₁)
    {δ_n η : ℤ} (hη : 1 ≤ η)
    (det : DetectionEvent μ M.trueSeg α₀ δ_n)
    (hspace : HasMinimalSpacing M.trueSeg δ_n)
    {i₀ : ℕ} (hi₀₁ : 1 ≤ i₀) (hi₀₂ : i₀ ≤ κ - 1) :
    μ.real (⋃ (b ∈ L) (_ : M.LocalNull (ϕ b) i₀),
      {ω | gtstStat (T b)
        (restrictedGridCandidateSet M.trueSeg (det.estSeg ω) δ_n η i₀)
        (fun t ↦ M.projObs (ϕ b) t ω) = 1}) ≤
      α₀ + (L.card : ℝ) * α₁ := by
  rcases L.eq_empty_or_nonempty with rfl | ⟨b₀, hb₀⟩
  · have hα₀ : 0 ≤ α₀ := measureReal_nonneg.trans det.prob_compl_le
    simp [hα₀]
  · have hα₁ : 0 ≤ α₁ := (hT b₀ hb₀).level_nonneg M (hϕ b₀ hb₀)
    exact sharedLocalization_fwer_biUnion_le hα₁ det.prob_compl_le L
      (fun b ↦ M.LocalNull (ϕ b) i₀)
      (fun b ↦ {ω | gtstStat (T b)
        (restrictedGridCandidateSet M.trueSeg (det.estSeg ω) δ_n η i₀)
        (fun t ↦ M.projObs (ϕ b) t ω) = 1})
      (fun b hb hnull ↦
        gtst_event_inter_reject_le M hη det hspace (hϕ b hb) (hT b hb) hi₀₁ hi₀₂ hnull)

/-- Two-block FWER control for the exact GTST procedure: testing two predefined blocks of
coordinates with a shared change-point localization step controls the FWER at
`\alpha_0 + 2 \alpha_1`. -/
theorem gtst_twoBlock_fwer_le [IsProbabilityMeasure μ]
    (M : SegmentedTimeSeries Ω μ XSpace n κ)
    {ZSpace₁ ZSpace₂ : Type*} [MeasurableSpace ZSpace₁] [MeasurableSpace ZSpace₂]
    {ϕ₁ : XSpace → ZSpace₁} (hϕ₁ : Measurable ϕ₁)
    {ϕ₂ : XSpace → ZSpace₂} (hϕ₂ : Measurable ϕ₂)
    {T₁ : Finset ℤ → Finset ℤ → (ℤ → ZSpace₁) → ℕ}
    {T₂ : Finset ℤ → Finset ℤ → (ℤ → ZSpace₂) → ℕ} {α₀ α₁ : ℝ}
    (hT₁ : IsLevelTwoSampleTest Ω ZSpace₁ T₁ α₁)
    (hT₂ : IsLevelTwoSampleTest Ω ZSpace₂ T₂ α₁)
    {δ_n η : ℤ} (hη : 1 ≤ η)
    (det : DetectionEvent μ M.trueSeg α₀ δ_n)
    (hspace : HasMinimalSpacing M.trueSeg δ_n)
    {i₀ : ℕ} (hi₀₁ : 1 ≤ i₀) (hi₀₂ : i₀ ≤ κ - 1) :
    μ.real {ω |
      (M.LocalNull ϕ₁ i₀ ∧
        gtstStat T₁ (restrictedGridCandidateSet M.trueSeg (det.estSeg ω) δ_n η i₀)
          (fun t ↦ M.projObs ϕ₁ t ω) = 1) ∨
      (M.LocalNull ϕ₂ i₀ ∧
        gtstStat T₂ (restrictedGridCandidateSet M.trueSeg (det.estSeg ω) δ_n η i₀)
          (fun t ↦ M.projObs ϕ₂ t ω) = 1)} ≤
      α₀ + 2 * α₁ :=
  sharedLocalization_twoBlock_fwer_le (hT₁.level_nonneg M hϕ₁) det.prob_compl_le
    (M.LocalNull ϕ₁ i₀) (M.LocalNull ϕ₂ i₀)
    {ω | gtstStat T₁ (restrictedGridCandidateSet M.trueSeg (det.estSeg ω) δ_n η i₀)
      (fun t ↦ M.projObs ϕ₁ t ω) = 1}
    {ω | gtstStat T₂ (restrictedGridCandidateSet M.trueSeg (det.estSeg ω) δ_n η i₀)
      (fun t ↦ M.projObs ϕ₂ t ω) = 1}
    (fun hnull₁ ↦ gtst_event_inter_reject_le M hη det hspace hϕ₁ hT₁ hi₀₁ hi₀₂ hnull₁)
    (fun hnull₂ ↦ gtst_event_inter_reject_le M hη det hspace hϕ₂ hT₂ hi₀₁ hi₀₂ hnull₂)

/-- Multi-block FWER control for the computable GTST procedure using observable length thresholds
`\widetilde\ell_\eta` under a shared localization event: `\mathrm{FWER} \le
\alpha_0 + |L| \alpha_1`. -/
theorem gtst_computable_multiBlock_fwer_le [IsProbabilityMeasure μ]
    (M : SegmentedTimeSeries Ω μ XSpace n κ)
    {ι : Type*} (L : Finset ι)
    {ZSpace : ι → Type*} [∀ b, MeasurableSpace (ZSpace b)]
    {ϕ : ∀ b, XSpace → ZSpace b} (hϕ : ∀ b ∈ L, Measurable (ϕ b))
    {T : ∀ b, Finset ℤ → Finset ℤ → (ℤ → ZSpace b) → ℕ} {α₀ α₁ : ℝ}
    (hT : ∀ b ∈ L, IsLevelTwoSampleTest Ω (ZSpace b) (T b) α₁)
    {δ_n η : ℤ} (hη : 1 ≤ η)
    (det : DetectionEvent μ M.trueSeg α₀ δ_n)
    (hspace : HasMinimalSpacing M.trueSeg δ_n)
    {i₀ : ℕ} (hi₀₁ : 1 ≤ i₀) (hi₀₂ : i₀ ≤ κ - 1) :
    μ.real (⋃ (b ∈ L) (_ : M.LocalNull (ϕ b) i₀),
      {ω | gtstStat (T b)
        (computableGridCandidateSet (det.estSeg ω) δ_n η i₀)
        (fun t ↦ M.projObs (ϕ b) t ω) = 1}) ≤
      α₀ + (L.card : ℝ) * α₁ := by
  rcases L.eq_empty_or_nonempty with rfl | ⟨b₀, hb₀⟩
  · have hα₀ : 0 ≤ α₀ := measureReal_nonneg.trans det.prob_compl_le
    simp [hα₀]
  · have hα₁ : 0 ≤ α₁ := (hT b₀ hb₀).level_nonneg M (hϕ b₀ hb₀)
    exact sharedLocalization_fwer_biUnion_le hα₁ det.prob_compl_le L
      (fun b ↦ M.LocalNull (ϕ b) i₀)
      (fun b ↦ {ω | gtstStat (T b)
        (computableGridCandidateSet (det.estSeg ω) δ_n η i₀)
        (fun t ↦ M.projObs (ϕ b) t ω) = 1})
      (fun b hb hnull ↦
        gtst_computable_event_inter_reject_le M hη det hspace (hϕ b hb) (hT b hb) hi₀₁ hi₀₂ hnull)

/-- Two-block FWER control for the computable GTST procedure using observable length thresholds:
`\mathrm{FWER} \le \alpha_0 + 2 \alpha_1`. -/
theorem gtst_computable_twoBlock_fwer_le [IsProbabilityMeasure μ]
    (M : SegmentedTimeSeries Ω μ XSpace n κ)
    {ZSpace₁ ZSpace₂ : Type*} [MeasurableSpace ZSpace₁] [MeasurableSpace ZSpace₂]
    {ϕ₁ : XSpace → ZSpace₁} (hϕ₁ : Measurable ϕ₁)
    {ϕ₂ : XSpace → ZSpace₂} (hϕ₂ : Measurable ϕ₂)
    {T₁ : Finset ℤ → Finset ℤ → (ℤ → ZSpace₁) → ℕ}
    {T₂ : Finset ℤ → Finset ℤ → (ℤ → ZSpace₂) → ℕ} {α₀ α₁ : ℝ}
    (hT₁ : IsLevelTwoSampleTest Ω ZSpace₁ T₁ α₁)
    (hT₂ : IsLevelTwoSampleTest Ω ZSpace₂ T₂ α₁)
    {δ_n η : ℤ} (hη : 1 ≤ η)
    (det : DetectionEvent μ M.trueSeg α₀ δ_n)
    (hspace : HasMinimalSpacing M.trueSeg δ_n)
    {i₀ : ℕ} (hi₀₁ : 1 ≤ i₀) (hi₀₂ : i₀ ≤ κ - 1) :
    μ.real {ω |
      (M.LocalNull ϕ₁ i₀ ∧
        gtstStat T₁ (computableGridCandidateSet (det.estSeg ω) δ_n η i₀)
          (fun t ↦ M.projObs ϕ₁ t ω) = 1) ∨
      (M.LocalNull ϕ₂ i₀ ∧
        gtstStat T₂ (computableGridCandidateSet (det.estSeg ω) δ_n η i₀)
          (fun t ↦ M.projObs ϕ₂ t ω) = 1)} ≤
      α₀ + 2 * α₁ :=
  sharedLocalization_twoBlock_fwer_le (hT₁.level_nonneg M hϕ₁) det.prob_compl_le
    (M.LocalNull ϕ₁ i₀) (M.LocalNull ϕ₂ i₀)
    {ω | gtstStat T₁ (computableGridCandidateSet (det.estSeg ω) δ_n η i₀)
      (fun t ↦ M.projObs ϕ₁ t ω) = 1}
    {ω | gtstStat T₂ (computableGridCandidateSet (det.estSeg ω) δ_n η i₀)
      (fun t ↦ M.projObs ϕ₂ t ω) = 1}
    (fun hnull₁ ↦ gtst_computable_event_inter_reject_le M hη det hspace hϕ₁ hT₁ hi₀₁ hi₀₂ hnull₁)
    (fun hnull₂ ↦ gtst_computable_event_inter_reject_le M hη det hspace hϕ₂ hT₂ hi₀₁ hi₀₂ hnull₂)

/-- Multi-block FWER control for the Hold-out procedure under a shared detection step on
`I_{\mathrm{det}}`: testing `L` blocks at conditional level `\alpha_1` controls the FWER at
`\alpha_0 + |L| \alpha_1`. -/
theorem holdout_multiBlock_fwer_le [IsProbabilityMeasure μ]
    {n_det : ℕ}
    (M : SegmentedTimeSeries Ω μ XSpace n κ)
    (H : HoldoutSplit n n_det) (hcov : H.HasMinimalCoverage M.trueSeg)
    {α₀ α₁ : ℝ} {δ_det : ℤ}
    (det : HoldoutDetection M H hcov α₀ δ_det)
    (hspace : HasMinimalSpacing (H.projTrueSeg M.trueSeg hcov) δ_det)
    {ι : Type*} (L : Finset ι)
    {ZSpace : ι → Type*} [∀ b, MeasurableSpace (ZSpace b)]
    {ϕ : ∀ b, XSpace → ZSpace b} (hϕ : ∀ b ∈ L, Measurable (ϕ b))
    {T : ∀ b, Finset ℤ → Finset ℤ → (ℤ → ZSpace b) → ℕ}
    (hT : ∀ b ∈ L, IsLevelTwoSampleTest Ω (ZSpace b) (T b) α₁)
    {i₀ : ℕ} (hi₀₁ : 1 ≤ i₀) (hi₀₂ : i₀ ≤ κ - 1) :
    μ.real (⋃ (b ∈ L) (_ : M.LocalNull (ϕ b) i₀),
      {ω | holdoutStat (T b) H (det.estSeg ω) δ_det i₀
        (fun t ↦ M.projObs (ϕ b) t ω) = 1}) ≤
      α₀ + (L.card : ℝ) * α₁ := by
  rcases L.eq_empty_or_nonempty with rfl | ⟨b₀, hb₀⟩
  · have hα₀ : 0 ≤ α₀ := measureReal_nonneg.trans det.prob_compl_le
    simp [hα₀]
  · have hα₁ : 0 ≤ α₁ := (hT b₀ hb₀).level_nonneg M (hϕ b₀ hb₀)
    exact sharedLocalization_fwer_biUnion_le hα₁ det.prob_compl_le L
      (fun b ↦ M.LocalNull (ϕ b) i₀)
      (fun b ↦ {ω | holdoutStat (T b) H (det.estSeg ω) δ_det i₀
        (fun t ↦ M.projObs (ϕ b) t ω) = 1})
      (fun b hb hnull ↦
        holdout_event_inter_reject_le M H hcov det hspace (hϕ b hb) (hT b hb) hi₀₁ hi₀₂ hnull)

/-- Two-block FWER control for the Hold-out procedure under a shared detection step on
`I_{\mathrm{det}}`: `\mathrm{FWER} \le \alpha_0 + 2 \alpha_1`. -/
theorem holdout_twoBlock_fwer_le [IsProbabilityMeasure μ]
    {n_det : ℕ}
    (M : SegmentedTimeSeries Ω μ XSpace n κ)
    (H : HoldoutSplit n n_det) (hcov : H.HasMinimalCoverage M.trueSeg)
    {α₀ α₁ : ℝ} {δ_det : ℤ}
    (det : HoldoutDetection M H hcov α₀ δ_det)
    (hspace : HasMinimalSpacing (H.projTrueSeg M.trueSeg hcov) δ_det)
    {ZSpace₁ ZSpace₂ : Type*} [MeasurableSpace ZSpace₁] [MeasurableSpace ZSpace₂]
    {ϕ₁ : XSpace → ZSpace₁} (hϕ₁ : Measurable ϕ₁)
    {ϕ₂ : XSpace → ZSpace₂} (hϕ₂ : Measurable ϕ₂)
    {T₁ : Finset ℤ → Finset ℤ → (ℤ → ZSpace₁) → ℕ}
    {T₂ : Finset ℤ → Finset ℤ → (ℤ → ZSpace₂) → ℕ}
    (hT₁ : IsLevelTwoSampleTest Ω ZSpace₁ T₁ α₁)
    (hT₂ : IsLevelTwoSampleTest Ω ZSpace₂ T₂ α₁)
    {i₀ : ℕ} (hi₀₁ : 1 ≤ i₀) (hi₀₂ : i₀ ≤ κ - 1) :
    μ.real {ω |
      (M.LocalNull ϕ₁ i₀ ∧
        holdoutStat T₁ H (det.estSeg ω) δ_det i₀ (fun t ↦ M.projObs ϕ₁ t ω) = 1) ∨
      (M.LocalNull ϕ₂ i₀ ∧
        holdoutStat T₂ H (det.estSeg ω) δ_det i₀ (fun t ↦ M.projObs ϕ₂ t ω) = 1)} ≤
      α₀ + 2 * α₁ :=
  sharedLocalization_twoBlock_fwer_le (hT₁.level_nonneg M hϕ₁) det.prob_compl_le
    (M.LocalNull ϕ₁ i₀) (M.LocalNull ϕ₂ i₀)
    {ω | holdoutStat T₁ H (det.estSeg ω) δ_det i₀ (fun t ↦ M.projObs ϕ₁ t ω) = 1}
    {ω | holdoutStat T₂ H (det.estSeg ω) δ_det i₀ (fun t ↦ M.projObs ϕ₂ t ω) = 1}
    (fun hnull₁ ↦ holdout_event_inter_reject_le M H hcov det hspace hϕ₁ hT₁ hi₀₁ hi₀₂ hnull₁)
    (fun hnull₂ ↦ holdout_event_inter_reject_le M H hcov det hspace hϕ₂ hT₂ hi₀₁ hi₀₂ hnull₂)

end ConcreteMethodFWER

/-! ### 2. Concrete Product Probability Space and Joint Distributional Shift Witness -/

section ConcreteBaseSpace

/-- Fair Bernoulli distribution `\frac{1}{2} \delta_{\mathrm{false}} +
\frac{1}{2} \delta_{\mathrm{true}}` on `Bool`. -/
noncomputable def uniformBool : Measure Bool :=
  (1 / 2 : ENNReal) • Measure.dirac false + (1 / 2 : ENNReal) • Measure.dirac true

theorem uniformBool_def :
    uniformBool =
      (1 / 2 : ENNReal) • Measure.dirac false + (1 / 2 : ENNReal) • Measure.dirac true :=
  rfl

instance isProbabilityMeasure_uniformBool : IsProbabilityMeasure uniformBool := by
  refine ⟨?_⟩
  rw [uniformBool_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  exact ENNReal.add_halves 1

@[simp]
theorem uniformBool_singleton_false : uniformBool {false} = 1 / 2 := by
  rw [uniformBool_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton false),
    Measure.dirac_apply' _ (measurableSet_singleton false)]
  simp

@[simp]
theorem uniformBool_singleton_true : uniformBool {true} = 1 / 2 := by
  rw [uniformBool_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton true),
    Measure.dirac_apply' _ (measurableSet_singleton true)]
  simp

/-- Pushforward of `uniformBool` along any measurable map `f : Bool → α`. -/
private lemma map_uniformBool {α : Type*} [MeasurableSpace α]
    {f : Bool → α} (hf : Measurable f) :
    Measure.map f uniformBool =
      (1 / 2 : ENNReal) • Measure.dirac (f false) +
        (1 / 2 : ENNReal) • Measure.dirac (f true) := by
  ext s hs
  rw [Measure.map_apply hf hs, uniformBool_def, add_apply, add_apply, smul_apply, smul_apply,
    smul_apply, smul_apply, Measure.dirac_apply' _ (hf hs), Measure.dirac_apply' _ (hf hs),
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]
  rfl

/-- Boolean negation preserves the fair Bernoulli distribution `uniformBool`. -/
theorem map_not_uniformBool : Measure.map Bool.not uniformBool = uniformBool := by
  rw [map_uniformBool (measurable_of_countable _), Bool.not_false, Bool.not_true, add_comm,
    ← uniformBool_def]

/-- Uniform product probability measure on `Fin 4 → Bool` with independent fair Bernoulli
coordinates. -/
noncomputable def fourBitMeasure : Measure (Fin 4 → Bool) :=
  Measure.pi (fun _ : Fin 4 ↦ uniformBool)

theorem fourBitMeasure_def :
    fourBitMeasure = Measure.pi (fun _ : Fin 4 ↦ uniformBool) :=
  rfl

instance isProbabilityMeasure_fourBitMeasure : IsProbabilityMeasure fourBitMeasure := by
  rw [fourBitMeasure_def]
  infer_instance

/-- Each coordinate evaluation on `(Fin 4 → Bool, fourBitMeasure)` has law `uniformBool`. -/
theorem map_eval_fourBitMeasure (k : Fin 4) :
    Measure.map (Function.eval k) fourBitMeasure = uniformBool := by
  rw [fourBitMeasure_def]
  exact (measurePreserving_eval (fun _ : Fin 4 ↦ uniformBool) k).map_eq

/-- Symmetric segmentation `\tau^\star = (0, 2, 4)` of `⟦1, 4⟧` into two segments of length `2`.
-/
def midSplitSeg4 : Segmentation 4 2 where
  pts := fun i ↦ 2 * (i : ℤ)
  pts_zero := rfl
  pts_last := rfl
  strictMonoOn := by
    intro i j hij _
    omega

@[simp, grind =]
theorem midSplitSeg4_pts (i : ℕ) : midSplitSeg4.pts i = 2 * (i : ℤ) :=
  rfl

/-- Mutual independence of four observations on `⟦1, 4⟧` depending on the four distinct
coordinates of `(Fin 4 → Bool, fourBitMeasure)`. -/
private lemma iIndepFun_fin4_coords {α : Type*} [MeasurableSpace α]
    (f : Fin 4 → Bool → α) (hf : ∀ k, Measurable (f k))
    (obs : ℤ → (Fin 4 → Bool) → α)
    (h1 : ∀ ω, obs 1 ω = f 0 (ω 0))
    (h2 : ∀ ω, obs 2 ω = f 1 (ω 1))
    (h3 : ∀ ω, obs 3 ω = f 2 (ω 2))
    (h4 : ∀ ω, obs 4 ω = f 3 (ω 3)) :
    iIndepFun (fun t : ↥(Finset.Icc (1 : ℤ) 4) ↦ obs t.1) fourBitMeasure := by
  have hind_pi : iIndepFun (fun k : Fin 4 ↦ fun ω : Fin 4 → Bool ↦ f k (ω k)) fourBitMeasure := by
    rw [fourBitMeasure_def]
    exact iIndepFun_pi (μ := fun _ : Fin 4 ↦ uniformBool) (X := f)
      (fun k ↦ (hf k).aemeasurable)
  let emb : ↥(Finset.Icc (1 : ℤ) 4) → Fin 4 := fun t ↦
    ⟨(t.1 - 1).toNat, by
      have ht := Finset.mem_Icc.mp t.2
      omega⟩
  have hemb_inj : Function.Injective emb := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    have ha' := Finset.mem_Icc.mp ha
    have hb' := Finset.mem_Icc.mp hb
    have hval : (a - 1).toNat = (b - 1).toNat := congrArg Fin.val hab
    have hcast : ((a - 1).toNat : ℤ) = ((b - 1).toNat : ℤ) := congrArg Nat.cast hval
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at hcast
    exact Subtype.ext (show a = b by omega)
  have hpre := hind_pi.precomp hemb_inj
  have hfun_eq :
      (fun t : ↥(Finset.Icc (1 : ℤ) 4) ↦ fun ω : Fin 4 → Bool ↦ f (emb t) (ω (emb t))) =
        (fun t : ↥(Finset.Icc (1 : ℤ) 4) ↦ obs t.1) := by
    funext ⟨t, ht⟩ ω
    have ht' := Finset.mem_Icc.mp ht
    have hcases : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact (h1 ω).symm
    · exact (h2 ω).symm
    · exact (h3 ω).symm
    · exact (h4 ω).symm
  rwa [hfun_eq] at hpre

end ConcreteBaseSpace

section JointDistributionalShift

/-- Observations of the joint-shift time series on `Bool × Bool`: perfectly positively correlated
bits `(b, b)` on segment `1` (`t \in \{1, 2\}`) and perfectly negatively correlated bits
`(b, \neg b)` on segment `2` (`t \in \{3, 4\}`). -/
def jointShiftObs (t : ℤ) (ω : Fin 4 → Bool) : Bool × Bool :=
  if t = 1 then (ω 0, ω 0)
  else if t = 2 then (ω 1, ω 1)
  else if t = 3 then (ω 2, !(ω 2))
  else if t = 4 then (ω 3, !(ω 3))
  else (false, false)

/-- Segment laws of the joint-shift witness: uniform on `\{(false, false), (true, true)\}` on
segment `1` and uniform on `\{(false, true), (true, false)\}` on segment `2`. -/
noncomputable def jointShiftSegLaw (i : ℕ) : Measure (Bool × Bool) :=
  if i = 1 then Measure.map (fun b : Bool ↦ (b, b)) uniformBool
  else Measure.map (fun b : Bool ↦ (b, !b)) uniformBool

/-- Segment `1` law is explicitly `\frac{1}{2} \delta_{(\mathrm{false}, \mathrm{false})} +
\frac{1}{2} \delta_{(\mathrm{true}, \mathrm{true})}`. -/
theorem jointShiftSegLaw_one_eq :
    jointShiftSegLaw 1 =
      (1 / 2 : ENNReal) • Measure.dirac (false, false) +
        (1 / 2 : ENNReal) • Measure.dirac (true, true) := by
  simp only [jointShiftSegLaw, ↓reduceIte]
  exact map_uniformBool (measurable_of_countable _)

/-- Segment `2` law is explicitly `\frac{1}{2} \delta_{(\mathrm{false}, \mathrm{true})} +
\frac{1}{2} \delta_{(\mathrm{true}, \mathrm{false})}`. -/
theorem jointShiftSegLaw_two_eq :
    jointShiftSegLaw 2 =
      (1 / 2 : ENNReal) • Measure.dirac (false, true) +
        (1 / 2 : ENNReal) • Measure.dirac (true, false) := by
  simp only [jointShiftSegLaw, OfNat.ofNat_ne_one, ↓reduceIte]
  simpa using map_uniformBool (f := fun b : Bool ↦ (b, !b)) (measurable_of_countable _)

/-- Concrete multivariate `SegmentedTimeSeries` on `Bool × Bool` with `n = 4`, `\kappa = 2`, and
`\tau^\star = (0, 2, 4)` exhibiting a pure inter-block dependence change. -/
noncomputable def jointShiftTimeSeries :
    SegmentedTimeSeries (Fin 4 → Bool) fourBitMeasure (Bool × Bool) 4 2 where
  two_le_n := by omega
  two_le_κ := le_rfl
  trueSeg := midSplitSeg4
  obs := jointShiftObs
  segLaw := jointShiftSegLaw
  isProb_segLaw := by
    intro i
    dsimp only [jointShiftSegLaw]
    split_ifs
    · exact ⟨by
        rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ, Set.preimage_univ,
          measure_univ]⟩
    · exact ⟨by
        rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ, Set.preimage_univ,
          measure_univ]⟩
  measurable_obs := by
    intro _
    exact measurable_of_countable _
  indep_obs := by
    exact iIndepFun_fin4_coords
      (fun k b ↦ if k.1 < 2 then (b, b) else (b, !b))
      (fun _ ↦ measurable_of_countable _)
      jointShiftObs
      (fun _ ↦ by simp [jointShiftObs])
      (fun _ ↦ by simp [jointShiftObs])
      (fun _ ↦ by simp [jointShiftObs])
      (fun _ ↦ by simp [jointShiftObs])
  map_obs_eq := by
    intro i hi t ht
    rw [Finset.mem_Icc] at hi
    rw [Segmentation.mem_segment_iff] at ht
    have hi_cases : i = 1 ∨ i = 2 := by omega
    rcases hi_cases with rfl | rfl
    · have ht_cases : t = 1 ∨ t = 2 := by
        simp only [midSplitSeg4_pts] at ht; omega
      have hmeas : Measurable (fun b : Bool ↦ (b, b)) := measurable_of_countable _
      rcases ht_cases with rfl | rfl
      · have hobs : jointShiftObs 1 = (fun b : Bool ↦ (b, b)) ∘ Function.eval (0 : Fin 4) := by
          ext ω <;> simp [jointShiftObs]
        rw [hobs, ← Measure.map_map hmeas (measurable_pi_apply 0), map_eval_fourBitMeasure]
        simp [jointShiftSegLaw]
      · have hobs : jointShiftObs 2 = (fun b : Bool ↦ (b, b)) ∘ Function.eval (1 : Fin 4) := by
          ext ω <;> simp [jointShiftObs]
        rw [hobs, ← Measure.map_map hmeas (measurable_pi_apply 1), map_eval_fourBitMeasure]
        simp [jointShiftSegLaw]
    · have ht_cases : t = 3 ∨ t = 4 := by
        simp only [midSplitSeg4_pts] at ht; omega
      have hmeas : Measurable (fun b : Bool ↦ (b, !b)) := measurable_of_countable _
      rcases ht_cases with rfl | rfl
      · have hobs : jointShiftObs 3 = (fun b : Bool ↦ (b, !b)) ∘ Function.eval (2 : Fin 4) := by
          ext ω <;> simp [jointShiftObs]
        rw [hobs, ← Measure.map_map hmeas (measurable_pi_apply 2), map_eval_fourBitMeasure]
        simp [jointShiftSegLaw]
      · have hobs : jointShiftObs 4 = (fun b : Bool ↦ (b, !b)) ∘ Function.eval (3 : Fin 4) := by
          ext ω <;> simp [jointShiftObs]
        rw [hobs, ← Measure.map_map hmeas (measurable_pi_apply 3), map_eval_fourBitMeasure]
        simp [jointShiftSegLaw]
  segLaw_ne_succ := by
    intro i hi hEq
    rw [Finset.mem_Icc] at hi
    have hi1 : i = 1 := by omega
    subst hi1
    have hval := congrArg (fun ν : Measure (Bool × Bool) ↦ ν {(false, false)}) hEq
    change jointShiftSegLaw 1 {(false, false)} = jointShiftSegLaw 2 {(false, false)} at hval
    rw [jointShiftSegLaw_one_eq, jointShiftSegLaw_two_eq] at hval
    simp only [add_apply, smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton (false, false)),
      Set.indicator_singleton, smul_eq_mul] at hval
    norm_num at hval

/-- The joint-shift time series has a genuine global distributional change between segments `1`
and `2`. -/
theorem jointShiftTimeSeries_segLaw_ne :
    jointShiftTimeSeries.segLaw 1 ≠ jointShiftTimeSeries.segLaw 2 :=
  jointShiftTimeSeries.segLaw_ne_succ 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)

/-- Despite the global distributional change, BOTH marginal block distributions (`Prod.fst` and
`Prod.snd`) of `jointShiftTimeSeries` are invariant across the change-point. -/
theorem jointShiftTimeSeries_localNull_fst_and_snd :
    jointShiftTimeSeries.LocalNull Prod.fst 1 ∧ jointShiftTimeSeries.LocalNull Prod.snd 1 := by
  have hmeas_pos : Measurable (fun b : Bool ↦ (b, b)) := measurable_of_countable _
  have hmeas_neg : Measurable (fun b : Bool ↦ (b, !b)) := measurable_of_countable _
  constructor
  · rw [SegmentedTimeSeries.localNull_iff, SegmentedTimeSeries.projLaw_def,
      SegmentedTimeSeries.projLaw_def]
    change Measure.map Prod.fst (jointShiftSegLaw 1) = Measure.map Prod.fst (jointShiftSegLaw 2)
    simp only [jointShiftSegLaw, ↓reduceIte, OfNat.ofNat_ne_one]
    rw [Measure.map_map measurable_fst hmeas_pos, Measure.map_map measurable_fst hmeas_neg]
    rfl
  · rw [SegmentedTimeSeries.localNull_iff, SegmentedTimeSeries.projLaw_def,
      SegmentedTimeSeries.projLaw_def]
    change Measure.map Prod.snd (jointShiftSegLaw 1) = Measure.map Prod.snd (jointShiftSegLaw 2)
    simp only [jointShiftSegLaw, ↓reduceIte, OfNat.ofNat_ne_one]
    rw [Measure.map_map measurable_snd hmeas_pos, Measure.map_map measurable_snd hmeas_neg]
    change Measure.map id uniformBool = Measure.map Bool.not uniformBool
    rw [Measure.map_id, map_not_uniformBool]

/-- Existence of a genuine multivariate segmented time series with a global change-point
(`P_{(1)} \ne P_{(2)}`) for which both coordinate blocks satisfy the local null hypothesis. -/
theorem exists_jointShift_localNull_both_blocks :
    ∃ M : SegmentedTimeSeries (Fin 4 → Bool) fourBitMeasure (Bool × Bool) 4 2,
      M.segLaw 1 ≠ M.segLaw 2 ∧ M.LocalNull Prod.fst 1 ∧ M.LocalNull Prod.snd 1 :=
  ⟨jointShiftTimeSeries, jointShiftTimeSeries_segLaw_ne,
    jointShiftTimeSeries_localNull_fst_and_snd⟩

end JointDistributionalShift

/-! ### 3. Benchmark Procedures: Oracle Test and Naive Test -/

section BenchmarkProcedures

section BenchmarkDefs

variable {ZSpace : Type*} {n : ℤ} {κ : ℕ}

/-- Oracle benchmark test statistic `T_{\alpha_1}^{\mathcal Z, \mathrm{oracle}}`: applies the
two-sample test `T` directly to the deterministic true segments
`(S^{\star -}_{i_0}, S^{\star +}_{i_0})` around the true change-point `\tau^\star_{i_0}`. -/
def oracleStat (T : Finset ℤ → Finset ℤ → (ℤ → ZSpace) → ℕ)
    (τ_star : Segmentation n κ) (i₀ : ℕ) (z : ℤ → ZSpace) : ℕ :=
  T (τ_star.oracleLeftSegment i₀) (τ_star.oracleRightSegment i₀) z

theorem oracleStat_def (T : Finset ℤ → Finset ℤ → (ℤ → ZSpace) → ℕ)
    (τ_star : Segmentation n κ) (i₀ : ℕ) (z : ℤ → ZSpace) :
    oracleStat T τ_star i₀ z =
      T (τ_star.oracleLeftSegment i₀) (τ_star.oracleRightSegment i₀) z :=
  rfl

/-- Naive plug-in benchmark test statistic `T_{\alpha_1}^{\mathcal Z, \mathrm{naive}}`: applies the
two-sample test `T` directly to the data-dependent estimated adjacent segments
`(\widehat S^-_{i_0}, \widehat S^+_{i_0})`. -/
def naiveStat (T : Finset ℤ → Finset ℤ → (ℤ → ZSpace) → ℕ)
    (hat_τ : Segmentation n κ) (i₀ : ℕ) (z : ℤ → ZSpace) : ℕ :=
  T (hat_τ.oracleLeftSegment i₀) (hat_τ.oracleRightSegment i₀) z

theorem naiveStat_def (T : Finset ℤ → Finset ℤ → (ℤ → ZSpace) → ℕ)
    (hat_τ : Segmentation n κ) (i₀ : ℕ) (z : ℤ → ZSpace) :
    naiveStat T hat_τ i₀ z =
      T (hat_τ.oracleLeftSegment i₀) (hat_τ.oracleRightSegment i₀) z :=
  rfl

end BenchmarkDefs

section OracleGuarantee

variable {Ω XSpace ZSpace : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [MeasurableSpace XSpace] [MeasurableSpace ZSpace] {n : ℤ} {κ : ℕ}

/-- Exact Type I error control for the oracle benchmark procedure: under the local null hypothesis
`H_0^\phi : P_{(i_0)}^\phi = P_{(i_0 + 1)}^\phi`, the oracle test rejects with probability at most
`\alpha_1`. -/
theorem oracleStat_typeI_error_le [IsProbabilityMeasure μ]
    (M : SegmentedTimeSeries Ω μ XSpace n κ)
    {ϕ : XSpace → ZSpace} (hϕ : Measurable ϕ)
    {T : Finset ℤ → Finset ℤ → (ℤ → ZSpace) → ℕ} {α₁ : ℝ}
    (hT : IsLevelTwoSampleTest Ω ZSpace T α₁)
    {i₀ : ℕ} (hi₀₁ : 1 ≤ i₀) (hi₀₂ : i₀ ≤ κ - 1)
    (hnull : M.LocalNull ϕ i₀) :
    μ.real {ω | oracleStat T M.trueSeg i₀ (fun t ↦ M.projObs ϕ t ω) = 1} ≤ α₁ := by
  have hi₀_lt : i₀ < κ := by omega
  have h_window := M.trueSeg.oracleLeft_union_oracleRight hi₀₁ hi₀_lt
  have hS₁ : M.trueSeg.oracleLeftSegment i₀ ⊆
      Finset.Icc (M.trueSeg.pts (i₀ - 1) + 1) (M.trueSeg.pts (i₀ + 1)) := by
    rw [← h_window]
    exact Finset.subset_union_left
  have hS₂ : M.trueSeg.oracleRightSegment i₀ ⊆
      Finset.Icc (M.trueSeg.pts (i₀ - 1) + 1) (M.trueSeg.pts (i₀ + 1)) := by
    rw [← h_window]
    exact Finset.subset_union_right
  simp only [oracleStat_def]
  exact M.prob_twoSampleTest_le_of_localNull hϕ hT hi₀₁ hi₀₂ hnull
    (M.trueSeg.disjoint_oracleLeft_oracleRight i₀) hS₁ hS₂

end OracleGuarantee

end BenchmarkProcedures

/-! ### 4. Counterexample Showing Failure of Naive Type I Error Control -/

section NaiveFailureCounterexample

/-- Local two-sample test on `Bool`-valued time series that compares the earliest observation in
`S_1` with the earliest observation in `S_2`, rejecting iff the former is `true` and the latter is
`false` (and retaining `H_0` if either segment is empty). -/
def firstElemDiffTest (S₁ S₂ : Finset ℤ) (z : ℤ → Bool) : ℕ :=
  if h : S₁.Nonempty ∧ S₂.Nonempty then
    if z (S₁.min' h.1) = true ∧ z (S₂.min' h.2) = false then 1 else 0
  else 0

theorem firstElemDiffTest_def (S₁ S₂ : Finset ℤ) (z : ℤ → Bool) :
    firstElemDiffTest S₁ S₂ z =
      if h : S₁.Nonempty ∧ S₂.Nonempty then
        if z (S₁.min' h.1) = true ∧ z (S₂.min' h.2) = false then 1 else 0
      else 0 :=
  rfl

/-- `firstElemDiffTest` is a valid level-`1/4` local two-sample test on `Bool` for every
underlying probability measure `P_0` on `Bool`, since `p(1 - p) \le 1/4` for all `p \in [0, 1]`.
-/
theorem isLevelTwoSampleTest_firstElemDiffTest (Ω : Type*) [MeasurableSpace Ω] :
    IsLevelTwoSampleTest Ω Bool firstElemDiffTest (1 / 4) where
  val_zero_or_one := fun S₁ S₂ z ↦ by
    rw [firstElemDiffTest_def]
    split_ifs <;> simp
  eq_zero_of_empty_left := fun S₂ z ↦ by
    simp [firstElemDiffTest_def]
  eq_zero_of_empty_right := fun S₁ z ↦ by
    simp [firstElemDiffTest_def]
  congr_on := fun S₁ S₂ z₁ z₂ hcongr ↦ by
    rw [firstElemDiffTest_def, firstElemDiffTest_def]
    by_cases hne : S₁.Nonempty ∧ S₂.Nonempty
    · rw [dite_eq_left_of_eq_true (eq_true hne), dite_eq_left_of_eq_true (eq_true hne)]
      have h1 : z₁ (S₁.min' hne.1) = z₂ (S₁.min' hne.1) :=
        hcongr _ (Finset.mem_union_left S₂ (Finset.min'_mem S₁ hne.1))
      have h2 : z₁ (S₂.min' hne.2) = z₂ (S₂.min' hne.2) :=
        hcongr _ (Finset.mem_union_right S₁ (Finset.min'_mem S₂ hne.2))
      rw [h1, h2]
    · rw [dite_eq_right_of_eq_false (eq_false hne), dite_eq_right_of_eq_false (eq_false hne)]
  measurable_reject := fun S₁ S₂ ↦ by
    by_cases hne : S₁.Nonempty ∧ S₂.Nonempty
    · have hEq : {z : ℤ → Bool | firstElemDiffTest S₁ S₂ z = 1} =
          ((fun z : ℤ → Bool ↦ z (S₁.min' hne.1)) ⁻¹' ({true} : Set Bool)) ∩
            ((fun z : ℤ → Bool ↦ z (S₂.min' hne.2)) ⁻¹' ({false} : Set Bool)) := by
        ext z
        simp [firstElemDiffTest_def, hne]
      rw [hEq]
      have hm₁ : Measurable (fun z : ℤ → Bool ↦ z (S₁.min' hne.1)) :=
        measurable_pi_apply (S₁.min' hne.1)
      have hm₂ : Measurable (fun z : ℤ → Bool ↦ z (S₂.min' hne.2)) :=
        measurable_pi_apply (S₂.min' hne.2)
      exact (hm₁ (measurableSet_singleton true)).inter (hm₂ (measurableSet_singleton false))
    · have hEq : {z : ℤ → Bool | firstElemDiffTest S₁ S₂ z = 1} = ∅ := by
        ext z
        simp [firstElemDiffTest_def, hne]
      rw [hEq]
      exact MeasurableSet.empty
  level_bound := by
    intro ν _ Z P₀ _ S₁ S₂ hdisj hmeas hindep hmap
    by_cases hne : S₁.Nonempty ∧ S₂.Nonempty
    · let t₁ : ℤ := S₁.min' hne.1
      let t₂ : ℤ := S₂.min' hne.2
      have ht₁ : t₁ ∈ S₁ := Finset.min'_mem S₁ hne.1
      have ht₂ : t₂ ∈ S₂ := Finset.min'_mem S₂ hne.2
      have ht₁_u : t₁ ∈ S₁ ∪ S₂ := Finset.mem_union_left S₂ ht₁
      have ht₂_u : t₂ ∈ S₁ ∪ S₂ := Finset.mem_union_right S₁ ht₂
      have ht_ne : t₁ ≠ t₂ := fun heq ↦ Finset.disjoint_left.mp hdisj ht₁ (heq ▸ ht₂)
      have hsub_ne : (⟨t₁, ht₁_u⟩ : ↥(S₁ ∪ S₂)) ≠ ⟨t₂, ht₂_u⟩ :=
        fun h ↦ ht_ne (congrArg Subtype.val h)
      have hind₁₂ : IndepFun (Z t₁) (Z t₂) ν := hindep.indepFun hsub_ne
      have hev : {ω | firstElemDiffTest S₁ S₂ (fun t ↦ Z t ω) = 1} =
          (Z t₁ ⁻¹' {true}) ∩ (Z t₂ ⁻¹' {false}) := by
        ext ω
        simp [firstElemDiffTest_def, hne, t₁, t₂]
      have hmul := hind₁₂.measure_inter_preimage_eq_mul {true} {false}
        (measurableSet_singleton true) (measurableSet_singleton false)
      have h1 : ν (Z t₁ ⁻¹' {true}) = P₀ {true} := by
        rw [← Measure.map_apply (hmeas t₁ ht₁_u) (measurableSet_singleton true), hmap t₁ ht₁_u]
      have h2 : ν (Z t₂ ⁻¹' {false}) = P₀ {false} := by
        rw [← Measure.map_apply (hmeas t₂ ht₂_u) (measurableSet_singleton false), hmap t₂ ht₂_u]
      have hreal : ν.real {ω | firstElemDiffTest S₁ S₂ (fun t ↦ Z t ω) = 1} =
          P₀.real {true} * P₀.real {false} := by
        rw [hev, Measure.real, hmul, h1, h2, ENNReal.toReal_mul, Measure.real, Measure.real]
      have hcompl : ({false} : Set Bool) = ({true} : Set Bool)ᶜ := by
        ext b
        cases b <;> simp
      have hsum : P₀.real {false} = 1 - P₀.real {true} := by
        rw [hcompl, measureReal_compl (measurableSet_singleton true), probReal_univ]
      rw [hreal, hsum]
      nlinarith [sq_nonneg (P₀.real {true} - 1 / 2)]
    · have hemp : {ω | firstElemDiffTest S₁ S₂ (fun t ↦ Z t ω) = 1} = ∅ := by
        ext ω
        simp [firstElemDiffTest_def, hne]
      rw [hemp, measureReal_empty]
      norm_num

/-- Observations of the naive-test counterexample on `Bool × Bool`: Block 1 (`Prod.fst`) changes
deterministically from `false` on `\{1, 2\}` to `true` on `\{3, 4\}`, while Block 2 (`Prod.snd`)
consists of i.i.d. fair Bernoulli bits across `\{1, 2, 3, 4\}`. -/
def naiveCounterexampleObs (t : ℤ) (ω : Fin 4 → Bool) : Bool × Bool :=
  if t = 1 then (false, ω 0)
  else if t = 2 then (false, ω 1)
  else if t = 3 then (true, ω 2)
  else if t = 4 then (true, ω 3)
  else (false, false)

/-- Segment laws of the naive-test counterexample: `\delta_{\mathrm{false}} \times \mathrm{Unif}`
on segment `1` and `\delta_{\mathrm{true}} \times \mathrm{Unif}` on segment `2`. -/
noncomputable def naiveCounterexampleSegLaw (i : ℕ) : Measure (Bool × Bool) :=
  if i = 1 then Measure.map (fun b : Bool ↦ (false, b)) uniformBool
  else Measure.map (fun b : Bool ↦ (true, b)) uniformBool

/-- Concrete `SegmentedTimeSeries` on `(Fin 4 → Bool, fourBitMeasure)` with `n = 4`, `\kappa = 2`,
and `\tau^\star = (0, 2, 4)` in which Block 1 shifts deterministically while Block 2 satisfies the
local null hypothesis. -/
noncomputable def naiveCounterexampleTimeSeries :
    SegmentedTimeSeries (Fin 4 → Bool) fourBitMeasure (Bool × Bool) 4 2 where
  two_le_n := by omega
  two_le_κ := le_rfl
  trueSeg := midSplitSeg4
  obs := naiveCounterexampleObs
  segLaw := naiveCounterexampleSegLaw
  isProb_segLaw := by
    intro i
    dsimp only [naiveCounterexampleSegLaw]
    split_ifs
    · exact ⟨by
        rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ, Set.preimage_univ,
          measure_univ]⟩
    · exact ⟨by
        rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ, Set.preimage_univ,
          measure_univ]⟩
  measurable_obs := by
    intro _
    exact measurable_of_countable _
  indep_obs := by
    exact iIndepFun_fin4_coords
      (fun k b ↦ if k.1 < 2 then (false, b) else (true, b))
      (fun _ ↦ measurable_of_countable _)
      naiveCounterexampleObs
      (fun _ ↦ by simp [naiveCounterexampleObs])
      (fun _ ↦ by simp [naiveCounterexampleObs])
      (fun _ ↦ by simp [naiveCounterexampleObs])
      (fun _ ↦ by simp [naiveCounterexampleObs])
  map_obs_eq := by
    intro i hi t ht
    rw [Finset.mem_Icc] at hi
    rw [Segmentation.mem_segment_iff] at ht
    have hi_cases : i = 1 ∨ i = 2 := by omega
    rcases hi_cases with rfl | rfl
    · have ht_cases : t = 1 ∨ t = 2 := by
        simp only [midSplitSeg4_pts] at ht; omega
      have hmeas : Measurable (fun b : Bool ↦ (false, b)) := measurable_of_countable _
      rcases ht_cases with rfl | rfl
      · have hobs : naiveCounterexampleObs 1 =
            (fun b : Bool ↦ (false, b)) ∘ Function.eval (0 : Fin 4) := by
          ext ω <;> simp [naiveCounterexampleObs]
        rw [hobs, ← Measure.map_map hmeas (measurable_pi_apply 0), map_eval_fourBitMeasure]
        simp [naiveCounterexampleSegLaw]
      · have hobs : naiveCounterexampleObs 2 =
            (fun b : Bool ↦ (false, b)) ∘ Function.eval (1 : Fin 4) := by
          ext ω <;> simp [naiveCounterexampleObs]
        rw [hobs, ← Measure.map_map hmeas (measurable_pi_apply 1), map_eval_fourBitMeasure]
        simp [naiveCounterexampleSegLaw]
    · have ht_cases : t = 3 ∨ t = 4 := by
        simp only [midSplitSeg4_pts] at ht; omega
      have hmeas : Measurable (fun b : Bool ↦ (true, b)) := measurable_of_countable _
      rcases ht_cases with rfl | rfl
      · have hobs : naiveCounterexampleObs 3 =
            (fun b : Bool ↦ (true, b)) ∘ Function.eval (2 : Fin 4) := by
          ext ω <;> simp [naiveCounterexampleObs]
        rw [hobs, ← Measure.map_map hmeas (measurable_pi_apply 2), map_eval_fourBitMeasure]
        simp [naiveCounterexampleSegLaw]
      · have hobs : naiveCounterexampleObs 4 =
            (fun b : Bool ↦ (true, b)) ∘ Function.eval (3 : Fin 4) := by
          ext ω <;> simp [naiveCounterexampleObs]
        rw [hobs, ← Measure.map_map hmeas (measurable_pi_apply 3), map_eval_fourBitMeasure]
        simp [naiveCounterexampleSegLaw]
  segLaw_ne_succ := by
    intro i hi hEq
    rw [Finset.mem_Icc] at hi
    have hi1 : i = 1 := by omega
    subst hi1
    have hval := congrArg (fun ν : Measure (Bool × Bool) ↦ ν {(false, false)}) hEq
    change naiveCounterexampleSegLaw 1 {(false, false)} =
      naiveCounterexampleSegLaw 2 {(false, false)} at hval
    have hmeas₁ : Measurable (fun b : Bool ↦ (false, b)) := measurable_of_countable _
    have hmeas₂ : Measurable (fun b : Bool ↦ (true, b)) := measurable_of_countable _
    simp only [naiveCounterexampleSegLaw, ↓reduceIte, OfNat.ofNat_ne_one] at hval
    rw [Measure.map_apply hmeas₁ (measurableSet_singleton (false, false)),
      Measure.map_apply hmeas₂ (measurableSet_singleton (false, false))] at hval
    have hpre₁ : (fun b : Bool ↦ (false, b)) ⁻¹' {(false, false)} = {false} := by
      ext b; simp
    have hpre₂ : (fun b : Bool ↦ (true, b)) ⁻¹' {(false, false)} = ∅ := by
      ext b; simp
    rw [hpre₁, hpre₂, uniformBool_singleton_false, measure_empty] at hval
    norm_num at hval

/-- Block 2 (`Prod.snd`) of `naiveCounterexampleTimeSeries` satisfies the local null hypothesis. -/
theorem naiveCounterexampleTimeSeries_localNull_snd :
    naiveCounterexampleTimeSeries.LocalNull Prod.snd 1 := by
  have hmeas₁ : Measurable (fun b : Bool ↦ (false, b)) := measurable_of_countable _
  have hmeas₂ : Measurable (fun b : Bool ↦ (true, b)) := measurable_of_countable _
  rw [SegmentedTimeSeries.localNull_iff, SegmentedTimeSeries.projLaw_def,
    SegmentedTimeSeries.projLaw_def]
  change Measure.map Prod.snd (naiveCounterexampleSegLaw 1) =
    Measure.map Prod.snd (naiveCounterexampleSegLaw 2)
  simp only [naiveCounterexampleSegLaw, ↓reduceIte, OfNat.ofNat_ne_one]
  rw [Measure.map_map measurable_snd hmeas₁, Measure.map_map measurable_snd hmeas₂]
  rfl

/-- Two-segment segmentation `(0, k, 4)` of `⟦1, 4⟧` with interior change-point `k \in \{1, 2, 3\}`.
-/
def seg4At (k : ℤ) (hk₁ : 1 ≤ k) (hk₂ : k ≤ 3) : Segmentation 4 2 where
  pts := fun i ↦ if i = 0 then 0 else if i = 1 then k else 4
  pts_zero := rfl
  pts_last := rfl
  strictMonoOn := by
    intro i j hij hj
    have hi : i = 0 ∨ i = 1 := by omega
    have hj' : j = 1 ∨ j = 2 := by omega
    rcases hi with rfl | rfl <;> rcases hj' with rfl | rfl <;> simp <;> omega

@[simp, grind =]
theorem seg4At_pts (k : ℤ) (hk₁ : 1 ≤ k) (hk₂ : k ≤ 3) (i : ℕ) :
    (seg4At k hk₁ hk₂).pts i = if i = 0 then 0 else if i = 1 then k else 4 :=
  rfl

theorem seg4At_oracleLeftSegment_one (k : ℤ) (hk₁ : 1 ≤ k) (hk₂ : k ≤ 3) :
    (seg4At k hk₁ hk₂).oracleLeftSegment 1 = Finset.Icc 1 k := by
  ext t
  simp only [Segmentation.mem_oracleLeftSegment_iff, seg4At_pts, Finset.mem_Icc]
  simp

theorem seg4At_oracleRightSegment_one (k : ℤ) (hk₁ : 1 ≤ k) (hk₂ : k ≤ 3) :
    (seg4At k hk₁ hk₂).oracleRightSegment 1 = Finset.Icc (k + 1) 4 := by
  ext t
  simp only [Segmentation.mem_oracleRightSegment_iff, seg4At_pts, Finset.mem_Icc]
  simp

/-- Helper evaluating `naiveStat firstElemDiffTest` on `(0, k, 4)`: it rejects iff `z 1 = true`
and `z (k + 1) = false`. -/
private lemma naiveStat_firstElemDiffTest_seg4At_iff (k : ℤ) (hk₁ : 1 ≤ k) (hk₂ : k ≤ 3)
    (z : ℤ → Bool) :
    naiveStat firstElemDiffTest (seg4At k hk₁ hk₂) 1 z = 1 ↔
      z 1 = true ∧ z (k + 1) = false := by
  rw [naiveStat_def, seg4At_oracleLeftSegment_one, seg4At_oracleRightSegment_one,
    firstElemDiffTest_def]
  have hne₁ : (Finset.Icc (1 : ℤ) k).Nonempty := Finset.nonempty_Icc.mpr hk₁
  have hne₂ : (Finset.Icc (k + 1) 4).Nonempty := Finset.nonempty_Icc.mpr (by omega)
  have hne : (Finset.Icc (1 : ℤ) k).Nonempty ∧ (Finset.Icc (k + 1) 4).Nonempty := ⟨hne₁, hne₂⟩
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  have hmin₁ : (Finset.Icc (1 : ℤ) k).min' hne₁ = 1 := by
    refine le_antisymm (Finset.min'_le _ 1 (Finset.mem_Icc.mpr ⟨le_rfl, hk₁⟩)) ?_
    exact (Finset.mem_Icc.mp (Finset.min'_mem _ hne₁)).1
  have hmin₂ : (Finset.Icc (k + 1) 4).min' hne₂ = k + 1 := by
    refine le_antisymm (Finset.min'_le _ (k + 1) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)) ?_
    exact (Finset.mem_Icc.mp (Finset.min'_mem _ hne₂)).1
  rw [hmin₁, hmin₂]
  split_ifs with hcond <;> simp [hcond]

/-- Data-dependent estimated segmentation `\hat\tau(\omega) \in \{(0, 1, 4), (0, 2, 4), (0, 3, 4)\}`
selecting `\hat\tau_1(\omega)` so that `Z_{\hat\tau_1 + 1}(\omega) = \mathrm{false}` whenever at
least one of `Z_2, Z_3, Z_4` equals `false`, and defaulting to `2` otherwise. -/
def naiveEstSeg (ω : Fin 4 → Bool) : Segmentation 4 2 :=
  if ω 1 = false then seg4At 1 (by omega) (by omega)
  else if ω 2 = false then seg4At 2 (by omega) (by omega)
  else if ω 3 = false then seg4At 3 (by omega) (by omega)
  else seg4At 2 (by omega) (by omega)

/-- The data-dependent estimator `naiveEstSeg` always lies within distance `1` of the true
change-point `\tau^\star_1 = 2`. -/
theorem naiveEstSeg_dist_le_one (ω : Fin 4 → Bool) :
    oneSidedSegDist midSplitSeg4 (naiveEstSeg ω) ≤ 1 := by
  rw [oneSidedSegDist_le_iff _ _ le_rfl le_rfl 1]
  intro i hi
  rw [Finset.mem_Icc] at hi
  have hi1 : i = 1 := by omega
  subst hi1
  refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, ?_⟩
  dsimp only [naiveEstSeg]
  split_ifs <;> simp [midSplitSeg4_pts, seg4At_pts]

/-- Exact characterization of the naive-test rejection event in the counterexample: rejection occurs
iff `\omega_0 = \mathrm{true}` and not all four bits equal `true`. -/
theorem naiveStat_counterexample_reject_set :
    {ω : Fin 4 → Bool |
      naiveStat firstElemDiffTest (naiveEstSeg ω) 1
        (fun t ↦ naiveCounterexampleTimeSeries.projObs Prod.snd t ω) = 1} =
      {ω : Fin 4 → Bool | ω 0 = true} \ {fun _ ↦ true} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
  have hproj : ∀ t, naiveCounterexampleTimeSeries.projObs Prod.snd t ω =
      (naiveCounterexampleObs t ω).2 :=
    fun t ↦ SegmentedTimeSeries.projObs_apply naiveCounterexampleTimeSeries Prod.snd t ω
  have hp1 : (naiveCounterexampleObs 1 ω).2 = ω 0 := rfl
  have hp2 : (naiveCounterexampleObs (1 + 1) ω).2 = ω 1 := rfl
  have hp3 : (naiveCounterexampleObs (2 + 1) ω).2 = ω 2 := rfl
  have hp4 : (naiveCounterexampleObs (3 + 1) ω).2 = ω 3 := rfl
  simp only [hproj]
  by_cases h1 : ω 1 = false
  · simp only [naiveEstSeg, h1, ↓reduceIte, naiveStat_firstElemDiffTest_seg4At_iff, hp1, hp2]
    refine ⟨fun h ↦ ⟨h.1, fun heq ↦ ?_⟩, fun h ↦ ⟨h.1, trivial⟩⟩
    have := congrFun heq 1
    rw [h1] at this
    exact Bool.false_ne_true this
  · by_cases h2 : ω 2 = false
    · simp only [naiveEstSeg, h1, h2, Bool.true_eq_false, ↓reduceIte,
        naiveStat_firstElemDiffTest_seg4At_iff, hp1, hp3]
      refine ⟨fun h ↦ ⟨h.1, fun heq ↦ ?_⟩, fun h ↦ ⟨h.1, trivial⟩⟩
      have := congrFun heq 2
      rw [h2] at this
      exact Bool.false_ne_true this
    · by_cases h3 : ω 3 = false
      · simp only [naiveEstSeg, h1, h2, h3, Bool.true_eq_false, ↓reduceIte,
          naiveStat_firstElemDiffTest_seg4At_iff, hp1, hp4]
        refine ⟨fun h ↦ ⟨h.1, fun heq ↦ ?_⟩, fun h ↦ ⟨h.1, trivial⟩⟩
        have := congrFun heq 3
        rw [h3] at this
        exact Bool.false_ne_true this
      · simp only [naiveEstSeg, h1, h2, h3, Bool.true_eq_false, ↓reduceIte,
          naiveStat_firstElemDiffTest_seg4At_iff, hp1, hp3]
        refine ⟨fun h ↦ h.2.elim, fun ⟨h0, hne⟩ ↦ ?_⟩
        exfalso
        apply hne
        funext k
        fin_cases k
        · exact h0
        · cases hk : ω 1
          · exact (h1 hk).elim
          · exact hk
        · cases hk : ω 2
          · exact (h2 hk).elim
          · exact hk
        · cases hk : ω 3
          · exact (h3 hk).elim
          · exact hk

/-- Exact rejection probability of the naive plug-in test in the counterexample: `7 / 16`. -/
theorem naiveStat_counterexample_prob_eq :
    fourBitMeasure.real {ω : Fin 4 → Bool |
      naiveStat firstElemDiffTest (naiveEstSeg ω) 1
        (fun t ↦ naiveCounterexampleTimeSeries.projObs Prod.snd t ω) = 1} = 7 / 16 := by
  rw [naiveStat_counterexample_reject_set]
  let A : Set (Fin 4 → Bool) := {ω | ω 0 = true}
  let s : Set (Fin 4 → Bool) := {fun _ ↦ true}
  have hs_sub : s ⊆ A := by
    intro ω hω
    rw [Set.mem_singleton_iff] at hω
    subst hω
    rfl
  have hinter : A ∩ s = s := Set.inter_eq_right.mpr hs_sub
  have hadd := measureReal_inter_add_sdiff (μ := fourBitMeasure) (s := A) (t := s)
    (measurableSet_singleton _)
  rw [hinter] at hadd
  have hA : fourBitMeasure.real A = 1 / 2 := by
    have hA_pre : A = (fun ω : Fin 4 → Bool ↦ ω 0) ⁻¹' ({true} : Set Bool) := rfl
    have hmeas0 : Measurable (fun ω : Fin 4 → Bool ↦ ω 0) := measurable_pi_apply (0 : Fin 4)
    rw [hA_pre, Measure.real,
      ← Measure.map_apply hmeas0 (measurableSet_singleton true),
      show Measure.map (fun ω : Fin 4 → Bool ↦ ω 0) fourBitMeasure = uniformBool from
        map_eval_fourBitMeasure 0,
      uniformBool_singleton_true]
    norm_num
  have hs : fourBitMeasure.real s = 1 / 16 := by
    change (fourBitMeasure {fun _ : Fin 4 ↦ true}).toReal = 1 / 16
    rw [fourBitMeasure_def, Measure.pi_singleton]
    simp only [uniformBool_singleton_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  linarith

/-- Failure of Type I error control for the naive plug-in test: there exists a valid multivariate
segmented time series `M`, a level-`\alpha_1` local two-sample test `T`, and a data-dependent
estimated segmentation `\hat\tau` such that Block 2 satisfies the local null hypothesis `H_0^\phi`,
yet `\mathbb{P}(T_{\alpha_1}^{\mathcal Z, \mathrm{naive}} = 1) > \alpha_1`. -/
theorem exists_naiveStat_typeI_error_gt :
    ∃ (M : SegmentedTimeSeries (Fin 4 → Bool) fourBitMeasure (Bool × Bool) 4 2)
      (T : Finset ℤ → Finset ℤ → (ℤ → Bool) → ℕ)
      (estSeg : (Fin 4 → Bool) → Segmentation 4 2)
      (α₁ : ℝ),
      IsLevelTwoSampleTest (Fin 4 → Bool) Bool T α₁ ∧
      M.LocalNull Prod.snd 1 ∧
      α₁ < fourBitMeasure.real
        {ω | naiveStat T (estSeg ω) 1 (fun t ↦ M.projObs Prod.snd t ω) = 1} :=
  ⟨naiveCounterexampleTimeSeries, firstElemDiffTest, naiveEstSeg, 1 / 4,
    isLevelTwoSampleTest_firstElemDiffTest _,
    naiveCounterexampleTimeSeries_localNull_snd,
    by rw [naiveStat_counterexample_prob_eq]; norm_num⟩

end NaiveFailureCounterexample

end Papers.arxiv_2607_14814
