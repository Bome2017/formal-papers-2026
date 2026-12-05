module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Kilby, Sevvandi Kandanaarachchi,
   Matthew J. Morgan, Amy M. Paten, Mariana Velasque, Andrew C. Warden, Juan P. Molina Ortiz, "A
   Combinatorial Optimisation Approach to Multi-factorial Gap-filling in Genome-scale Metabolic
   Models (GEMs)", arXiv:2604.25233v1, https://arxiv.org/abs/2604.25233v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25233.GapFillFormulations
public import Papers.arxiv_2604_25233.ObjectivesAndPareto

/-!
# Multi-Factorial Metabolic Gap-Filling: MultiFac ALNS and Tabu Metaheuristic

Formalization of the outer-level Adaptive Large Neighbourhood Search (ALNS) and Tabu Search
algorithm (`\multifac`, Algorithm 1, Sections 6.1–6.2, Table 1) for Kilby, Kandanaarachchi,
Morgan, Paten, Velasque, Warden, and Molina Ortiz, *A Combinatorial Optimisation Approach to
Multi-factorial Gap-filling in Genome-scale Metabolic Models (GEMs)* (`arXiv:2604.25233`).

## Main declarations

- **Reaction eligibility & flux summaries**:
  `Papers.arxiv_2604_25233.MetabolicGapFill.IsExcludeEligible`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.IsAddEligible`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.IsMakeUnitEligible`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.totalReactionFlux`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.overTargetUsedMedia`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.underTargetUsedMedia`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.overMinusUnderWeight`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.overMinusUnderWeight_eq_zero_iff`.
- **Runaway detection & selection**:
  `Papers.arxiv_2604_25233.MetabolicGapFill.carbonSupplyLimit`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.IsRunawayMediaLimit`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.IsRunawayChoice`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.exists_isRunawayChoice`.
- **Operator weights, roulette sampling & reaction moves**:
  `Papers.arxiv_2604_25233.MetabolicGapFill.rouletteProb`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.rouletteProb_mem_Icc`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.sum_rouletteProb_eq_one`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.opReactionWeight`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.opReactionWeight_nonneg`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.applyReactionMove`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.costPfbaOptVal_le_of_excludeMove`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.pfbaMaxBiomass_le_of_excludeMove`.
- **Preprocessing & initial incumbent scan**:
  `Papers.arxiv_2604_25233.MetabolicGapFill.baselineCost`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.baselineCost_pos`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.totalBiomass`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.geneIndicatedSel`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.IsInitialScanStep`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.IsInitialScanTrace`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.IsInitialScanTrace.geneIndicated_preserved`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.IsInitialScanTrace.totalBiomass_mono`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.IsInitialScanTrace.no_runaway_preserved`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.exists_isInitialScanTrace_of_stoich_neg`.
- **Operator enforcement, acceptance, tabu & adaptive ALNS updates**:
  `Papers.arxiv_2604_25233.MetabolicGapFill.hasApplicableReaction`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.enforcedOperator?`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.IsBestUpdate`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.IsIncumbentAccepted`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.moveTabuTenure`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.updateTabuList`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.adaptiveReward`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.opSuccessMeasure`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.opRawUpdatedProb`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.opDampedProb`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.updatedOpProbs`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.updatedOpProbs_mem_Icc`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.sum_updatedOpProbs_eq_one`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.updatedOpProbs_eq_opDampedProb`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.updatedOpProbs_costErrorConfig_isProbDist`.
- **Concrete intended-domain witnesses**:
  `Papers.arxiv_2604_25233.MetabolicGapFill.runawayCycleStoich`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.runawayCycleNet`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.runawayCycleMed`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.runawaySol`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.exists_runawayCycle_eliminated`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.sampleMetNet_initialScan_witness`.

## Source correspondence (`main.tex`)

- Sec. 6 (`\label{sec:alg}`, Algorithm 1): `IsInitialScanTrace`, `enforcedOperator?`,
  `applyReactionMove`, `IsBestUpdate`, `IsIncumbentAccepted`, `moveTabuTenure`, `updateTabuList`,
  `updatedOpProbs`.
- Sec. 6.1 (`\label{sec:ops}`): `IsExcludeEligible`, `IsAddEligible`, `IsMakeUnitEligible`,
  `totalReactionFlux`, `overTargetUsedMedia`, `underTargetUsedMedia`, `overMinusUnderWeight`,
  `IsRunawayMediaLimit`, `IsRunawayChoice`, `rouletteProb`, `opReactionWeight`,
  `exists_runawayCycle_eliminated`.
- Sec. 6.2 & Table 1 (`\label{sec:components}`, `\label{tab:params}`): `baselineCost`,
  `geneIndicatedSel`, `IsInitialScanStep`, `IsInitialScanTrace`,
  `exists_isInitialScanTrace_of_stoich_neg`, `enforcedOperator?`, `IsBestUpdate`,
  `IsIncumbentAccepted`, `moveTabuTenure`, `updateTabuList`, `adaptiveReward`,
  `opSuccessMeasure`, `opRawUpdatedProb`, `opDampedProb`, `updatedOpProbs`,
  `sum_updatedOpProbs_eq_one`.
-/

@[expose] public section

namespace Papers.arxiv_2604_25233

namespace MetabolicGapFill

/-! ### Reaction eligibility, media target comparisons, and flux summaries -/

section EligibilityAndFlux
variable {κ M R : Type*}

/-- Reaction `i` is eligible for an exclusion operator when it carries positive flux in at least
one medium (`i \in usedReactions`), is not gene-indicated, and is currently non-tabu. -/
def IsExcludeEligible [Fintype R] (net : MetabolicNetwork M R) (media : Finset κ)
    (xs : κ → Option R → ℝ) (tabu : R → ℕ) (i : R) : Prop :=
  i ∈ usedReactions media xs ∧ ¬ net.geneIndicated i ∧ tabu i = 0

lemma isExcludeEligible_def [Fintype R] (net : MetabolicNetwork M R) (media : Finset κ)
    (xs : κ → Option R → ℝ) (tabu : R → ℕ) (i : R) :
    IsExcludeEligible net media xs tabu i =
      (i ∈ usedReactions media xs ∧ ¬ net.geneIndicated i ∧ tabu i = 0) := rfl

@[simp, grind =] lemma isExcludeEligible_iff [Fintype R] {net : MetabolicNetwork M R}
    {media : Finset κ} {xs : κ → Option R → ℝ} {tabu : R → ℕ} {i : R} :
    IsExcludeEligible net media xs tabu i ↔
      i ∈ usedReactions media xs ∧ ¬ net.geneIndicated i ∧ tabu i = 0 := Iff.rfl

/-- An exclusion-eligible reaction belongs to `usedReactions media xs`. -/
theorem IsExcludeEligible.mem_usedReactions [Fintype R] {net : MetabolicNetwork M R}
    {media : Finset κ} {xs : κ → Option R → ℝ} {tabu : R → ℕ} {i : R}
    (h : IsExcludeEligible net media xs tabu i) : i ∈ usedReactions media xs := h.1

/-- An exclusion-eligible reaction is never gene-indicated. -/
theorem IsExcludeEligible.not_geneIndicated [Fintype R] {net : MetabolicNetwork M R}
    {media : Finset κ} {xs : κ → Option R → ℝ} {tabu : R → ℕ} {i : R}
    (h : IsExcludeEligible net media xs tabu i) : ¬ net.geneIndicated i := h.2.1

/-- An exclusion-eligible reaction has zero remaining tabu tenure. -/
theorem IsExcludeEligible.tabu_eq_zero [Fintype R] {net : MetabolicNetwork M R}
    {media : Finset κ} {xs : κ → Option R → ℝ} {tabu : R → ℕ} {i : R}
    (h : IsExcludeEligible net media xs tabu i) : tabu i = 0 := h.2.2

/-- Gene-indicated reactions are never eligible for exclusion. -/
theorem not_isExcludeEligible_of_geneIndicated [Fintype R] {net : MetabolicNetwork M R}
    (media : Finset κ) (xs : κ → Option R → ℝ) (tabu : R → ℕ) {i : R}
    (hg : net.geneIndicated i) : ¬ IsExcludeEligible net media xs tabu i :=
  fun h ↦ h.not_geneIndicated hg

/-- Reaction `i` is eligible for re-introduction (`addByCost`, `addRandom`) when it is
currently excluded (`yHat i = false`) and non-tabu (`tabu i = 0`). -/
def IsAddEligible (yHat : R → Bool) (tabu : R → ℕ) (i : R) : Prop :=
  yHat i = false ∧ tabu i = 0

lemma isAddEligible_def (yHat : R → Bool) (tabu : R → ℕ) (i : R) :
    IsAddEligible yHat tabu i = (yHat i = false ∧ tabu i = 0) := rfl

@[simp, grind =] lemma isAddEligible_iff {yHat : R → Bool} {tabu : R → ℕ} {i : R} :
    IsAddEligible yHat tabu i ↔ yHat i = false ∧ tabu i = 0 := Iff.rfl

/-- Reaction `i` is eligible for `makeUnit` when it is used (`i \in usedReactions`), has
strictly non-unit evaluation cost `1 < cost i`, and is non-tabu. -/
def IsMakeUnitEligible [Fintype R] (media : Finset κ) (xs : κ → Option R → ℝ)
    (cost : R → ℝ) (tabu : R → ℕ) (i : R) : Prop :=
  i ∈ usedReactions media xs ∧ 1 < cost i ∧ tabu i = 0

lemma isMakeUnitEligible_def [Fintype R] (media : Finset κ) (xs : κ → Option R → ℝ)
    (cost : R → ℝ) (tabu : R → ℕ) (i : R) :
    IsMakeUnitEligible media xs cost tabu i =
      (i ∈ usedReactions media xs ∧ 1 < cost i ∧ tabu i = 0) := rfl

@[simp, grind =] lemma isMakeUnitEligible_iff [Fintype R] {media : Finset κ}
    {xs : κ → Option R → ℝ} {cost : R → ℝ} {tabu : R → ℕ} {i : R} :
    IsMakeUnitEligible media xs cost tabu i ↔
      i ∈ usedReactions media xs ∧ 1 < cost i ∧ tabu i = 0 := Iff.rfl

/-- Total metabolic flux `\sum_{k \in media} x_i^k` carried by reaction `i` across `media`. -/
def totalReactionFlux (media : Finset κ) (xs : κ → Option R → ℝ) (i : R) : ℝ :=
  ∑ k ∈ media, xs k (some i)

lemma totalReactionFlux_def (media : Finset κ) (xs : κ → Option R → ℝ) (i : R) :
    totalReactionFlux media xs i = ∑ k ∈ media, xs k (some i) := rfl

@[simp, grind =] lemma totalReactionFlux_apply (media : Finset κ) (xs : κ → Option R → ℝ)
    (i : R) : totalReactionFlux media xs i = ∑ k ∈ media, xs k (some i) := rfl

/-- Total reaction flux is nonnegative when every medium reaction flux is nonnegative. -/
theorem totalReactionFlux_nonneg_of_nonneg {media : Finset κ} {xs : κ → Option R → ℝ} {i : R}
    (hnn : ∀ k ∈ media, 0 ≤ xs k (some i)) : 0 ≤ totalReactionFlux media xs i :=
  Finset.sum_nonneg hnn

/-- Any used reaction under nonnegative fluxes has strictly positive `totalReactionFlux`. -/
theorem totalReactionFlux_pos_of_mem_usedReactions [Fintype R] {media : Finset κ}
    {xs : κ → Option R → ℝ} {i : R} (hnn : ∀ k ∈ media, 0 ≤ xs k (some i))
    (hmem : i ∈ usedReactions media xs) : 0 < totalReactionFlux media xs i := by
  obtain ⟨k₀, hk₀, hpos⟩ := mem_usedReactions_iff.mp hmem
  rw [totalReactionFlux_apply]
  exact Finset.sum_pos' (fun k hk ↦ hnn k hk) ⟨k₀, hk₀, hpos⟩

/-- Input media where reaction `i` carries positive flux and predicted biomass exceeds the
calibrated target `\hat{x}_0^k`. -/
noncomputable def overTargetUsedMedia (refBiomass refGrowth : ℝ) (media : Finset κ)
    (meds : κ → MediumCondition M) (xs : κ → Option R → ℝ) (i : R) : Finset κ :=
  @Finset.filter κ
    (fun k ↦ 0 < xs k (some i) ∧
      calibratedTargetFlux refBiomass refGrowth (meds k).growthScore < xs k none)
    (Classical.decPred _) media

lemma overTargetUsedMedia_def (refBiomass refGrowth : ℝ) (media : Finset κ)
    (meds : κ → MediumCondition M) (xs : κ → Option R → ℝ) (i : R) :
    overTargetUsedMedia refBiomass refGrowth media meds xs i =
      @Finset.filter κ
        (fun k ↦ 0 < xs k (some i) ∧
          calibratedTargetFlux refBiomass refGrowth (meds k).growthScore < xs k none)
        (Classical.decPred _) media := rfl

@[simp, grind =] lemma mem_overTargetUsedMedia_iff {refBiomass refGrowth : ℝ} {media : Finset κ}
    {meds : κ → MediumCondition M} {xs : κ → Option R → ℝ} {i : R} {k : κ} :
    k ∈ overTargetUsedMedia refBiomass refGrowth media meds xs i ↔
      k ∈ media ∧ 0 < xs k (some i) ∧
        calibratedTargetFlux refBiomass refGrowth (meds k).growthScore < xs k none := by
  rw [overTargetUsedMedia_def]
  exact @Finset.mem_filter κ _ (Classical.decPred _) media k

/-- Input media where reaction `i` carries positive flux and predicted biomass falls strictly
below the calibrated target `\hat{x}_0^k`. -/
noncomputable def underTargetUsedMedia (refBiomass refGrowth : ℝ) (media : Finset κ)
    (meds : κ → MediumCondition M) (xs : κ → Option R → ℝ) (i : R) : Finset κ :=
  @Finset.filter κ
    (fun k ↦ 0 < xs k (some i) ∧
      xs k none < calibratedTargetFlux refBiomass refGrowth (meds k).growthScore)
    (Classical.decPred _) media

lemma underTargetUsedMedia_def (refBiomass refGrowth : ℝ) (media : Finset κ)
    (meds : κ → MediumCondition M) (xs : κ → Option R → ℝ) (i : R) :
    underTargetUsedMedia refBiomass refGrowth media meds xs i =
      @Finset.filter κ
        (fun k ↦ 0 < xs k (some i) ∧
          xs k none < calibratedTargetFlux refBiomass refGrowth (meds k).growthScore)
        (Classical.decPred _) media := rfl

@[simp, grind =] lemma mem_underTargetUsedMedia_iff {refBiomass refGrowth : ℝ}
    {media : Finset κ} {meds : κ → MediumCondition M} {xs : κ → Option R → ℝ} {i : R} {k : κ} :
    k ∈ underTargetUsedMedia refBiomass refGrowth media meds xs i ↔
      k ∈ media ∧ 0 < xs k (some i) ∧
        xs k none < calibratedTargetFlux refBiomass refGrowth (meds k).growthScore := by
  rw [underTargetUsedMedia_def]
  exact @Finset.mem_filter κ _ (Classical.decPred _) media k

/-- If reaction `i` is unused (`i ∉ usedReactions`), `overTargetUsedMedia` is empty. -/
theorem overTargetUsedMedia_eq_empty_of_not_mem_usedReactions [Fintype R]
    {refBiomass refGrowth : ℝ} {media : Finset κ} {meds : κ → MediumCondition M}
    {xs : κ → Option R → ℝ} {i : R} (hi : i ∉ usedReactions media xs) :
    overTargetUsedMedia refBiomass refGrowth media meds xs i = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro k hk
  rw [mem_overTargetUsedMedia_iff] at hk
  exact hi (mem_usedReactions_iff.mpr ⟨k, hk.1, hk.2.1⟩)

/-- Selection weight for `excludeOversVsUnders`: excess of over-target used media count over
under-target used media count, clamped to `0` when under-target count is at least over-target
count. -/
noncomputable def overMinusUnderWeight (refBiomass refGrowth : ℝ) (media : Finset κ)
    (meds : κ → MediumCondition M) (xs : κ → Option R → ℝ) (i : R) : ℝ :=
  (((overTargetUsedMedia refBiomass refGrowth media meds xs i).card -
    (underTargetUsedMedia refBiomass refGrowth media meds xs i).card : ℕ) : ℝ)

lemma overMinusUnderWeight_def (refBiomass refGrowth : ℝ) (media : Finset κ)
    (meds : κ → MediumCondition M) (xs : κ → Option R → ℝ) (i : R) :
    overMinusUnderWeight refBiomass refGrowth media meds xs i =
      (((overTargetUsedMedia refBiomass refGrowth media meds xs i).card -
        (underTargetUsedMedia refBiomass refGrowth media meds xs i).card : ℕ) : ℝ) := rfl

/-- `overMinusUnderWeight` is always nonnegative. -/
theorem overMinusUnderWeight_nonneg (refBiomass refGrowth : ℝ) (media : Finset κ)
    (meds : κ → MediumCondition M) (xs : κ → Option R → ℝ) (i : R) :
    0 ≤ overMinusUnderWeight refBiomass refGrowth media meds xs i :=
  Nat.cast_nonneg _

/-- `overMinusUnderWeight` equals `0` if and only if under-target media count is at least
over-target media count (excluding reactions with more "unders" than "overs"). -/
theorem overMinusUnderWeight_eq_zero_iff (refBiomass refGrowth : ℝ) (media : Finset κ)
    (meds : κ → MediumCondition M) (xs : κ → Option R → ℝ) (i : R) :
    overMinusUnderWeight refBiomass refGrowth media meds xs i = 0 ↔
      (overTargetUsedMedia refBiomass refGrowth media meds xs i).card ≤
        (underTargetUsedMedia refBiomass refGrowth media meds xs i).card := by
  rw [overMinusUnderWeight_def, Nat.cast_eq_zero, Nat.sub_eq_zero_iff_le]

/-- When over-target count is at least under-target count, `overMinusUnderWeight` equals the exact
real difference of counts. -/
theorem overMinusUnderWeight_eq_sub {refBiomass refGrowth : ℝ} {media : Finset κ}
    {meds : κ → MediumCondition M} {xs : κ → Option R → ℝ} {i : R}
    (hle : (underTargetUsedMedia refBiomass refGrowth media meds xs i).card ≤
      (overTargetUsedMedia refBiomass refGrowth media meds xs i).card) :
    overMinusUnderWeight refBiomass refGrowth media meds xs i =
      ((overTargetUsedMedia refBiomass refGrowth media meds xs i).card : ℝ) -
        ((underTargetUsedMedia refBiomass refGrowth media meds xs i).card : ℝ) := by
  rw [overMinusUnderWeight_def, Nat.cast_sub hle]

end EligibilityAndFlux

/-! ### Runaway cycle detection and selection (`excludeRunaway`) -/

section RunawayDetection
variable {κ M R : Type*}

/-- Total supply limit contributed by designated carbon-source metabolites for medium `k`. -/
def carbonSupplyLimit (carbonSources : κ → Finset M) (meds : κ → MediumCondition M) (k : κ) : ℝ :=
  ∑ j ∈ carbonSources k, (meds k).supply j

lemma carbonSupplyLimit_def (carbonSources : κ → Finset M) (meds : κ → MediumCondition M)
    (k : κ) :
    carbonSupplyLimit carbonSources meds k = ∑ j ∈ carbonSources k, (meds k).supply j := rfl

@[simp, grind =] lemma carbonSupplyLimit_apply (carbonSources : κ → Finset M)
    (meds : κ → MediumCondition M) (k : κ) :
    carbonSupplyLimit carbonSources meds k = ∑ j ∈ carbonSources k, (meds k).supply j := rfl

/-- Runaway detection predicate: predicted biomass flux strictly exceeds the medium supply limit
`limit k` for at least one medium `k \in media`. -/
def IsRunawayMediaLimit (limit : κ → ℝ) (media : Finset κ) (xs : κ → Option R → ℝ) : Prop :=
  ∃ k ∈ media, limit k < xs k none

lemma isRunawayMediaLimit_def (limit : κ → ℝ) (media : Finset κ) (xs : κ → Option R → ℝ) :
    IsRunawayMediaLimit limit media xs = (∃ k ∈ media, limit k < xs k none) := rfl

@[simp, grind =] lemma isRunawayMediaLimit_iff {limit : κ → ℝ} {media : Finset κ}
    {xs : κ → Option R → ℝ} :
    IsRunawayMediaLimit limit media xs ↔ ∃ k ∈ media, limit k < xs k none := Iff.rfl

/-- Candidate `i \in cand` satisfies the `excludeRunaway` selection criterion when it attains
maximum flux among `cand` and maximum cost among those attaining maximum flux. -/
def IsRunawayChoice (cand : Finset R) (flux cost : R → ℝ) (i : R) : Prop :=
  i ∈ cand ∧ (∀ j ∈ cand, flux j ≤ flux i) ∧ ∀ j ∈ cand, flux j = flux i → cost j ≤ cost i

lemma isRunawayChoice_def (cand : Finset R) (flux cost : R → ℝ) (i : R) :
    IsRunawayChoice cand flux cost i =
      (i ∈ cand ∧ (∀ j ∈ cand, flux j ≤ flux i) ∧
        ∀ j ∈ cand, flux j = flux i → cost j ≤ cost i) := rfl

@[simp, grind =] lemma isRunawayChoice_iff {cand : Finset R} {flux cost : R → ℝ} {i : R} :
    IsRunawayChoice cand flux cost i ↔
      i ∈ cand ∧ (∀ j ∈ cand, flux j ≤ flux i) ∧
        ∀ j ∈ cand, flux j = flux i → cost j ≤ cost i := Iff.rfl

/-- Every nonempty finite candidate set has a reaction satisfying `IsRunawayChoice`. -/
theorem exists_isRunawayChoice {cand : Finset R} (hcand : cand.Nonempty) (flux cost : R → ℝ) :
    ∃ i, IsRunawayChoice cand flux cost i := by
  classical
  obtain ⟨m, hmMem, hmMax⟩ := Finset.exists_max_image cand flux hcand
  let ties : Finset R := cand.filter fun j ↦ flux j = flux m
  have hties : ties.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨hmMem, rfl⟩⟩
  obtain ⟨i, hiTies, hiCost⟩ := Finset.exists_max_image ties cost hties
  rw [Finset.mem_filter] at hiTies
  refine ⟨i, hiTies.1, fun j hj ↦ ?_, fun j hj hfeq ↦ ?_⟩
  · simpa [hiTies.2] using hmMax j hj
  · exact hiCost j (Finset.mem_filter.mpr ⟨hj, hfeq.trans hiTies.2⟩)

end RunawayDetection

/-! ### Roulette sampling, per-operator weights, and reaction moves -/

section OperatorsAndMoves
variable {κ M R : Type*}

/-- Biased roulette-wheel sampling probability `w i / \sum_j w j`, returning `0` when the total
weight is nonpositive. -/
noncomputable def rouletteProb {α : Type*} [Fintype α] (w : α → ℝ) (i : α) : ℝ :=
  if 0 < ∑ j : α, w j then w i / ∑ j : α, w j else 0

lemma rouletteProb_def {α : Type*} [Fintype α] (w : α → ℝ) (i : α) :
    rouletteProb w i = if 0 < ∑ j : α, w j then w i / ∑ j : α, w j else 0 := rfl

/-- When total weight is strictly positive, `rouletteProb w i = w i / \sum_j w j`. -/
@[simp, grind =] lemma rouletteProb_of_pos {α : Type*} [Fintype α] {w : α → ℝ}
    (hpos : 0 < ∑ j : α, w j) (i : α) :
    rouletteProb w i = w i / ∑ j : α, w j := by
  simp [rouletteProb_def, hpos]

/-- When total weight is nonpositive, `rouletteProb w i = 0`. -/
@[simp, grind =] lemma rouletteProb_of_nonpos {α : Type*} [Fintype α] {w : α → ℝ}
    (hle : ∑ j : α, w j ≤ 0) (i : α) :
    rouletteProb w i = 0 := by
  simp [rouletteProb_def, not_lt.mpr hle]

/-- Any item with zero weight receives zero roulette-wheel selection probability. -/
theorem rouletteProb_eq_zero_of_eq_zero {α : Type*} [Fintype α] {w : α → ℝ} {i : α}
    (hz : w i = 0) : rouletteProb w i = 0 := by
  rw [rouletteProb_def]
  split_ifs <;> simp [hz]

/-- Roulette probabilities are always nonnegative when all weights are nonnegative. -/
theorem rouletteProb_nonneg {α : Type*} [Fintype α] {w : α → ℝ} (hnn : ∀ j, 0 ≤ w j) (i : α) :
    0 ≤ rouletteProb w i := by
  rw [rouletteProb_def]
  split_ifs with hpos
  · exact div_nonneg (hnn i) hpos.le
  · exact le_rfl

/-- Roulette probabilities are at most `1` when all weights are nonnegative. -/
theorem rouletteProb_le_one {α : Type*} [Fintype α] {w : α → ℝ} (hnn : ∀ j, 0 ≤ w j) (i : α) :
    rouletteProb w i ≤ 1 := by
  rw [rouletteProb_def]
  split_ifs with hpos
  · rw [div_le_one hpos]
    exact Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)
  · exact zero_le_one

/-- Every roulette probability lies in `[0, 1]` under nonnegative weights. -/
theorem rouletteProb_mem_Icc {α : Type*} [Fintype α] {w : α → ℝ} (hnn : ∀ j, 0 ≤ w j) (i : α) :
    rouletteProb w i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨rouletteProb_nonneg hnn i, rouletteProb_le_one hnn i⟩

/-- Whenever total weight is strictly positive, `rouletteProb w` sums to `1`. -/
theorem sum_rouletteProb_eq_one {α : Type*} [Fintype α] {w : α → ℝ} (hpos : 0 < ∑ j : α, w j) :
    ∑ i : α, rouletteProb w i = 1 := by
  simp only [rouletteProb_of_pos hpos, ← Finset.sum_div]
  exact div_self hpos.ne'

/-- When weights already sum to `1`, `rouletteProb w` is the identity on `w`. -/
theorem rouletteProb_of_sum_eq_one {α : Type*} [Fintype α] {w : α → ℝ} (hsum : ∑ j : α, w j = 1)
    (i : α) : rouletteProb w i = w i := by
  rw [rouletteProb_of_pos (by linarith), hsum, div_one]

/-- Reaction selection weight `w_i` assigned by search operator `op` under current network `net`,
media `media`/`meds`, binary selection `yHat`, costs `cost`, pFBA fluxes `xs`, and tabu `tabu`.
Inverse-cost weighting guards `0 < net.taxCost i`, and ineligible reactions receive weight `0`. -/
noncomputable def opReactionWeight [Fintype R] (refBiomass refGrowth : ℝ)
    (net : MetabolicNetwork M R) (media : Finset κ) (meds : κ → MediumCondition M)
    (yHat : R → Bool) (cost : R → ℝ) (xs : κ → Option R → ℝ) (tabu : R → ℕ)
    (op : SearchOperator) (i : R) : ℝ :=
  match op with
  | .excludeByCost =>
      @ite ℝ (IsExcludeEligible net media xs tabu i) (Classical.propDecidable _)
        (net.taxCost i) 0
  | .excludeByFlux =>
      @ite ℝ (IsExcludeEligible net media xs tabu i) (Classical.propDecidable _)
        (totalReactionFlux media xs i) 0
  | .excludeByCostFlux =>
      @ite ℝ (IsExcludeEligible net media xs tabu i) (Classical.propDecidable _)
        (net.taxCost i * totalReactionFlux media xs i) 0
  | .excludeOversVsUnders =>
      @ite ℝ (IsExcludeEligible net media xs tabu i) (Classical.propDecidable _)
        (overMinusUnderWeight refBiomass refGrowth media meds xs i) 0
  | .excludeRandom =>
      @ite ℝ (IsExcludeEligible net media xs tabu i) (Classical.propDecidable _) 1 0
  | .addByCost =>
      @ite ℝ (IsAddEligible yHat tabu i ∧ 0 < net.taxCost i) (Classical.propDecidable _)
        (1 / net.taxCost i) 0
  | .addRandom =>
      @ite ℝ (IsAddEligible yHat tabu i) (Classical.propDecidable _) 1 0
  | .makeUnit =>
      @ite ℝ (IsMakeUnitEligible media xs cost tabu i) (Classical.propDecidable _)
        (net.taxCost i) 0
  | .excludeRunaway =>
      let cand := @Finset.filter R (IsExcludeEligible net media xs tabu) (Classical.decPred _)
        Finset.univ
      @ite ℝ (IsRunawayChoice cand (totalReactionFlux media xs) net.taxCost i)
        (Classical.propDecidable _) 1 0

lemma opReactionWeight_def [Fintype R] (refBiomass refGrowth : ℝ) (net : MetabolicNetwork M R)
    (media : Finset κ) (meds : κ → MediumCondition M) (yHat : R → Bool) (cost : R → ℝ)
    (xs : κ → Option R → ℝ) (tabu : R → ℕ) (op : SearchOperator) (i : R) :
    opReactionWeight refBiomass refGrowth net media meds yHat cost xs tabu op i =
      match op with
      | .excludeByCost =>
          @ite ℝ (IsExcludeEligible net media xs tabu i) (Classical.propDecidable _)
            (net.taxCost i) 0
      | .excludeByFlux =>
          @ite ℝ (IsExcludeEligible net media xs tabu i) (Classical.propDecidable _)
            (totalReactionFlux media xs i) 0
      | .excludeByCostFlux =>
          @ite ℝ (IsExcludeEligible net media xs tabu i) (Classical.propDecidable _)
            (net.taxCost i * totalReactionFlux media xs i) 0
      | .excludeOversVsUnders =>
          @ite ℝ (IsExcludeEligible net media xs tabu i) (Classical.propDecidable _)
            (overMinusUnderWeight refBiomass refGrowth media meds xs i) 0
      | .excludeRandom =>
          @ite ℝ (IsExcludeEligible net media xs tabu i) (Classical.propDecidable _) 1 0
      | .addByCost =>
          @ite ℝ (IsAddEligible yHat tabu i ∧ 0 < net.taxCost i) (Classical.propDecidable _)
            (1 / net.taxCost i) 0
      | .addRandom =>
          @ite ℝ (IsAddEligible yHat tabu i) (Classical.propDecidable _) 1 0
      | .makeUnit =>
          @ite ℝ (IsMakeUnitEligible media xs cost tabu i) (Classical.propDecidable _)
            (net.taxCost i) 0
      | .excludeRunaway =>
          let cand := @Finset.filter R (IsExcludeEligible net media xs tabu) (Classical.decPred _)
            Finset.univ
          @ite ℝ (IsRunawayChoice cand (totalReactionFlux media xs) net.taxCost i)
            (Classical.propDecidable _) 1 0 := rfl

/-- All nine operator reaction weights are nonnegative whenever taxonomic costs and reaction
fluxes across `media` are nonnegative. -/
theorem opReactionWeight_nonneg [Fintype R] (refBiomass refGrowth : ℝ)
    {net : MetabolicNetwork M R} {media : Finset κ} (meds : κ → MediumCondition M)
    (yHat : R → Bool) (cost : R → ℝ) {xs : κ → Option R → ℝ} (tabu : R → ℕ)
    (htax : ∀ i, 0 ≤ net.taxCost i) (hxs : ∀ k ∈ media, ∀ i, 0 ≤ xs k (some i))
    (op : SearchOperator) (i : R) :
    0 ≤ opReactionWeight refBiomass refGrowth net media meds yHat cost xs tabu op i := by
  classical
  cases op <;> dsimp only [opReactionWeight] <;> split_ifs with h
  · exact htax i
  · exact le_rfl
  · exact totalReactionFlux_nonneg_of_nonneg fun k hk ↦ hxs k hk i
  · exact le_rfl
  · exact mul_nonneg (htax i) (totalReactionFlux_nonneg_of_nonneg fun k hk ↦ hxs k hk i)
  · exact le_rfl
  · exact overMinusUnderWeight_nonneg refBiomass refGrowth media meds xs i
  · exact le_rfl
  · exact zero_le_one
  · exact le_rfl
  · exact div_nonneg zero_le_one h.2.le
  · exact le_rfl
  · exact zero_le_one
  · exact le_rfl
  · exact htax i
  · exact le_rfl
  · exact zero_le_one
  · exact le_rfl

/-- Gene-indicated reactions receive weight `0` under every exclusion operator (and `rouletteProb`
assigns them probability `0`). -/
theorem opReactionWeight_eq_zero_of_isExclusion_of_geneIndicated [Fintype R]
    (refBiomass refGrowth : ℝ) {net : MetabolicNetwork M R} (media : Finset κ)
    (meds : κ → MediumCondition M) (yHat : R → Bool) (cost : R → ℝ) (xs : κ → Option R → ℝ)
    (tabu : R → ℕ) {op : SearchOperator} (hex : op.isExclusion = true) {i : R}
    (hg : net.geneIndicated i) :
    opReactionWeight refBiomass refGrowth net media meds yHat cost xs tabu op i = 0 := by
  classical
  have hnot := not_isExcludeEligible_of_geneIndicated media xs tabu hg
  cases op <;> simp at hex <;> simp only [opReactionWeight_def, hnot, ↓reduceIte]
  split_ifs with hchoice
  · exfalso
    rw [isRunawayChoice_iff, @Finset.mem_filter R _ (Classical.decPred _)] at hchoice
    exact hnot hchoice.1.2
  · rfl

/-- Applying an operator `op` to reaction `i` updates either the pFBA cost vector (`makeUnit`,
`c_i \leftarrow 1`) or the binary availability vector (`\hat{y}_i \leftarrow 0` for exclusion
operators, `\hat{y}_i \leftarrow 1` for addition operators). -/
noncomputable def applyReactionMove [DecidableEq R] (op : SearchOperator) (yHat : R → Bool)
    (cost : R → ℝ) (i : R) : (R → Bool) × (R → ℝ) :=
  match op with
  | .makeUnit => (yHat, Function.update cost i 1)
  | _ => (Function.update yHat i (!op.isExclusion), cost)

lemma applyReactionMove_def [DecidableEq R] (op : SearchOperator) (yHat : R → Bool)
    (cost : R → ℝ) (i : R) :
    applyReactionMove op yHat cost i =
      match op with
      | .makeUnit => (yHat, Function.update cost i 1)
      | _ => (Function.update yHat i (!op.isExclusion), cost) := rfl

/-- An exclusion move disables reaction `i` (`yHat' i = false`) and preserves costs. -/
theorem applyReactionMove_of_isExclusion [DecidableEq R] {op : SearchOperator}
    (hex : op.isExclusion = true) (yHat : R → Bool) (cost : R → ℝ) (i : R) :
    applyReactionMove op yHat cost i = (Function.update yHat i false, cost) := by
  cases op <;> simp [applyReactionMove_def] at hex ⊢

/-- `addByCost` and `addRandom` enable reaction `i` (`yHat' i = true`) and preserve costs. -/
theorem applyReactionMove_of_add [DecidableEq R] {op : SearchOperator}
    (hadd : op = .addByCost ∨ op = .addRandom) (yHat : R → Bool) (cost : R → ℝ) (i : R) :
    applyReactionMove op yHat cost i = (Function.update yHat i true, cost) := by
  rcases hadd with rfl | rfl <;> simp [applyReactionMove_def]

/-- `makeUnit` leaves availability `yHat` unchanged and sets `cost' = Function.update cost i 1`. -/
@[simp, grind =] lemma applyReactionMove_makeUnit [DecidableEq R] (yHat : R → Bool) (cost : R → ℝ)
    (i : R) :
    applyReactionMove .makeUnit yHat cost i = (yHat, Function.update cost i 1) := rfl

/-- Disabling a reaction via an exclusion move cannot increase achievable biomass `pfbaMaxBiomass`
when upper bounds are nonnegative and biomass consumes a metabolite. -/
theorem pfbaMaxBiomass_le_of_excludeMove [Fintype R] [DecidableEq R] {net : MetabolicNetwork M R}
    {med : MediumCondition M} {op : SearchOperator} (hex : op.isExclusion = true)
    (yHat : R → Bool) (cost : R → ℝ) (i : R) (hU : ∀ j, 0 ≤ net.upperBound j)
    (hfeas : ∃ x, IsPfbaFeasible
      (gatedNetwork net (applyReactionMove op yHat cost i).1) med x)
    (hneg : ∃ j₀, net.stoich j₀ none < 0) :
    pfbaMaxBiomass (gatedNetwork net (applyReactionMove op yHat cost i).1) med ≤
      pfbaMaxBiomass (gatedNetwork net yHat) med := by
  have hmov : (applyReactionMove op yHat cost i).1 = Function.update yHat i false :=
    congrArg Prod.fst (applyReactionMove_of_isExclusion hex yHat cost i)
  rw [hmov] at hfeas ⊢
  refine pfbaMaxBiomass_mono_upperBound_of_stoich_neg (by simp [gatedNetwork_stoich])
    (fun j ↦ ?_) hfeas (by simpa [gatedNetwork_stoich] using hneg)
  simp only [gatedNetwork_upperBound]
  by_cases hj : j = i
  · subst hj; simpa using mul_nonneg (boolVec_nonneg yHat j) (hU j)
  · simp [Function.update, hj]

/-- Disabling a reaction via an exclusion move cannot decrease the optimal inner pFBA cost
`costPfbaOptVal` when the excluded network is feasible and the unexcluded problem is bounded
below. -/
theorem costPfbaOptVal_le_of_excludeMove [Fintype R] [DecidableEq R] {net : MetabolicNetwork M R}
    {med : MediumCondition M} {c : R → ℝ} {alpha : ℝ} {op : SearchOperator}
    (hex : op.isExclusion = true) (yHat : R → Bool) (cost : R → ℝ) (i : R)
    (hU : ∀ j, 0 ≤ net.upperBound j)
    (hfeas : ∃ x, IsPfbaFeasible
      (gatedNetwork net (applyReactionMove op yHat cost i).1) med x)
    (hbdd : BddBelow
      ((costPfbaObj c alpha) '' {x | IsPfbaFeasible (gatedNetwork net yHat) med x})) :
    costPfbaOptVal (gatedNetwork net yHat) med c alpha ≤
      costPfbaOptVal (gatedNetwork net (applyReactionMove op yHat cost i).1) med c alpha := by
  have hmov : (applyReactionMove op yHat cost i).1 = Function.update yHat i false :=
    congrArg Prod.fst (applyReactionMove_of_isExclusion hex yHat cost i)
  rw [hmov] at hfeas ⊢
  refine costPfbaOptVal_antitone_upperBound (by simp [gatedNetwork_stoich]) (fun j ↦ ?_) hfeas hbdd
  simp only [gatedNetwork_upperBound]
  by_cases hj : j = i
  · subst hj; simpa using mul_nonneg (boolVec_nonneg yHat j) (hU j)
  · simp [Function.update, hj]

end OperatorsAndMoves

/-! ### Preprocessing baseline cost and initial incumbent scan -/

section PreprocessingAndInit
variable {κ M R : Type*}

/-- Baseline taxonomic cost `C_0` obtained by summing taxonomic costs of all reactions used in
the preprocessing full-network pFBA solve. -/
noncomputable def baselineCost [Fintype R] (media : Finset κ) (net : MetabolicNetwork M R)
    (xs₀ : κ → Option R → ℝ) : ℝ :=
  unnormCost media net.taxCost xs₀

lemma baselineCost_def [Fintype R] (media : Finset κ) (net : MetabolicNetwork M R)
    (xs₀ : κ → Option R → ℝ) :
    baselineCost media net xs₀ = unnormCost media net.taxCost xs₀ := rfl

/-- Baseline cost `C_0` is strictly positive whenever all taxonomic costs are nonnegative and
at least one used reaction has strictly positive taxonomic cost. -/
theorem baselineCost_pos [Fintype R] {media : Finset κ} {net : MetabolicNetwork M R}
    {xs₀ : κ → Option R → ℝ} (htax : ∀ i, 0 ≤ net.taxCost i)
    (hpos : ∃ i ∈ usedReactions media xs₀, 0 < net.taxCost i) :
    0 < baselineCost media net xs₀ := by
  obtain ⟨i₀, hi₀, hc₀⟩ := hpos
  rw [baselineCost_def, unnormCost_apply]
  exact Finset.sum_pos' (fun i _ ↦ htax i) ⟨i₀, hi₀, hc₀⟩

/-- Total predicted biomass `\sum_{k \in media} x_0^k` across all active media. -/
def totalBiomass (media : Finset κ) (xs : κ → Option R → ℝ) : ℝ :=
  ∑ k ∈ media, xs k none

lemma totalBiomass_def (media : Finset κ) (xs : κ → Option R → ℝ) :
    totalBiomass media xs = ∑ k ∈ media, xs k none := rfl

@[simp, grind =] lemma totalBiomass_apply (media : Finset κ) (xs : κ → Option R → ℝ) :
    totalBiomass media xs = ∑ k ∈ media, xs k none := rfl

/-- Initial Boolean reaction selection enabling exactly the gene-indicated reactions of `net`. -/
noncomputable def geneIndicatedSel (net : MetabolicNetwork M R) : R → Bool :=
  fun i ↦ @decide (net.geneIndicated i) (Classical.propDecidable _)

lemma geneIndicatedSel_def (net : MetabolicNetwork M R) (i : R) :
    geneIndicatedSel net i = @decide (net.geneIndicated i) (Classical.propDecidable _) := rfl

@[simp, grind =] lemma geneIndicatedSel_eq_true_iff {net : MetabolicNetwork M R} {i : R} :
    geneIndicatedSel net i = true ↔ net.geneIndicated i := by
  classical
  simp [geneIndicatedSel_def]

@[simp, grind =] lemma geneIndicatedSel_eq_false_iff {net : MetabolicNetwork M R} {i : R} :
    geneIndicatedSel net i = false ↔ ¬ net.geneIndicated i := by
  classical
  simp [geneIndicatedSel_def]

/-- Ordering invariant for candidate reactions scanned during initial incumbent construction:
non-gene-indicated reactions listed in nondecreasing `net.taxCost` order. -/
def IsSortedNonGeneOrder (net : MetabolicNetwork M R) (ord : List R) : Prop :=
  (∀ i ∈ ord, ¬ net.geneIndicated i) ∧ ord.Pairwise fun a b ↦ net.taxCost a ≤ net.taxCost b

lemma isSortedNonGeneOrder_def (net : MetabolicNetwork M R) (ord : List R) :
    IsSortedNonGeneOrder net ord =
      ((∀ i ∈ ord, ¬ net.geneIndicated i) ∧
        ord.Pairwise fun a b ↦ net.taxCost a ≤ net.taxCost b) := rfl

/-- Single relational step of the initial incumbent scan: temporarily enable reaction `i` with
`c_i \leftarrow 1` and resolve multi-medium pFBA; keep `(yTrial, costTrial, xsTrial)` if total
biomass does not decrease and no runaway is introduced, otherwise disable `i`. -/
def IsInitialScanStep [Fintype R] [DecidableEq R] (net : MetabolicNetwork M R)
    (media : Finset κ) (meds : κ → MediumCondition M) (limit : κ → ℝ) (i : R)
    (s s' : (R → Bool) × (R → ℝ) × (κ → Option R → ℝ)) : Prop :=
  let yTrial := Function.update s.1 i true
  let costTrial := Function.update s.2.1 i 1
  ∃ xsTrial : κ → Option R → ℝ,
    IsMultiMediumOptimal net media meds yTrial costTrial xsTrial ∧
    ((totalBiomass media s.2.2 ≤ totalBiomass media xsTrial ∧
        ¬ IsRunawayMediaLimit limit media xsTrial ∧
        s' = (yTrial, costTrial, xsTrial)) ∨
      ((totalBiomass media xsTrial < totalBiomass media s.2.2 ∨
          IsRunawayMediaLimit limit media xsTrial) ∧
        s' = (Function.update s.1 i false, s.2.1, s.2.2)))

lemma isInitialScanStep_def [Fintype R] [DecidableEq R] (net : MetabolicNetwork M R)
    (media : Finset κ) (meds : κ → MediumCondition M) (limit : κ → ℝ) (i : R)
    (s s' : (R → Bool) × (R → ℝ) × (κ → Option R → ℝ)) :
    IsInitialScanStep net media meds limit i s s' =
      (let yTrial := Function.update s.1 i true
      let costTrial := Function.update s.2.1 i 1
      ∃ xsTrial : κ → Option R → ℝ,
        IsMultiMediumOptimal net media meds yTrial costTrial xsTrial ∧
        ((totalBiomass media s.2.2 ≤ totalBiomass media xsTrial ∧
            ¬ IsRunawayMediaLimit limit media xsTrial ∧
            s' = (yTrial, costTrial, xsTrial)) ∨
          ((totalBiomass media xsTrial < totalBiomass media s.2.2 ∨
              IsRunawayMediaLimit limit media xsTrial) ∧
            s' = (Function.update s.1 i false, s.2.1, s.2.2)))) := rfl

/-- Multi-step trace of the initial incumbent construction along a candidate reaction list `ord`. -/
def IsInitialScanTrace [Fintype R] [DecidableEq R] (net : MetabolicNetwork M R)
    (media : Finset κ) (meds : κ → MediumCondition M) (limit : κ → ℝ) :
    List R → (R → Bool) × (R → ℝ) × (κ → Option R → ℝ) →
      (R → Bool) × (R → ℝ) × (κ → Option R → ℝ) → Prop
  | [], s₀, s₁ => s₁ = s₀
  | i :: rest, s₀, s₂ =>
      ∃ s₁, IsInitialScanStep net media meds limit i s₀ s₁ ∧
        IsInitialScanTrace net media meds limit rest s₁ s₂

@[simp, grind =] lemma isInitialScanTrace_nil [Fintype R] [DecidableEq R]
    (net : MetabolicNetwork M R) (media : Finset κ) (meds : κ → MediumCondition M)
    (limit : κ → ℝ) (s₀ s₁ : (R → Bool) × (R → ℝ) × (κ → Option R → ℝ)) :
    IsInitialScanTrace net media meds limit [] s₀ s₁ ↔ s₁ = s₀ := Iff.rfl

@[simp, grind =] lemma isInitialScanTrace_cons [Fintype R] [DecidableEq R]
    (net : MetabolicNetwork M R) (media : Finset κ) (meds : κ → MediumCondition M)
    (limit : κ → ℝ) (i : R) (rest : List R) (s₀ s₂ : (R → Bool) × (R → ℝ) × (κ → Option R → ℝ)) :
    IsInitialScanTrace net media meds limit (i :: rest) s₀ s₂ ↔
      ∃ s₁, IsInitialScanStep net media meds limit i s₀ s₁ ∧
        IsInitialScanTrace net media meds limit rest s₁ s₂ := Iff.rfl

/-- Testing candidate `i` (`¬ net.geneIndicated i`) preserves all gene-indicated reactions. -/
theorem IsInitialScanStep.geneIndicated_preserved [Fintype R] [DecidableEq R]
    {net : MetabolicNetwork M R} {media : Finset κ} {meds : κ → MediumCondition M}
    {limit : κ → ℝ} {i : R} {s s' : (R → Bool) × (R → ℝ) × (κ → Option R → ℝ)}
    (hstep : IsInitialScanStep net media meds limit i s s') (hng : ¬ net.geneIndicated i)
    (hg : ∀ g, net.geneIndicated g → s.1 g = true) (g : R) (hgg : net.geneIndicated g) :
    s'.1 g = true := by
  obtain ⟨_, _, ⟨_, _, rfl⟩ | ⟨_, rfl⟩⟩ := hstep
  · by_cases hgi : g = i
    · subst hgi; simp
    · simpa [Function.update, hgi] using hg g hgg
  · have hgi : g ≠ i := fun heq ↦ hng (heq ▸ hgg)
    simpa [Function.update, hgi] using hg g hgg

/-- Scanning a list of non-gene-indicated candidates preserves every gene-indicated reaction. -/
theorem IsInitialScanTrace.geneIndicated_preserved [Fintype R] [DecidableEq R]
    {net : MetabolicNetwork M R} {media : Finset κ} {meds : κ → MediumCondition M}
    {limit : κ → ℝ} :
    ∀ {ord : List R} {s₀ sN : (R → Bool) × (R → ℝ) × (κ → Option R → ℝ)},
      IsInitialScanTrace net media meds limit ord s₀ sN →
      (∀ i ∈ ord, ¬ net.geneIndicated i) →
      (∀ g, net.geneIndicated g → s₀.1 g = true) →
      ∀ g, net.geneIndicated g → sN.1 g = true
  | [], _, _, rfl, _, hg, g, hgg => hg g hgg
  | i :: rest, _, _, htr, hng, hg, g, hgg => by
      obtain ⟨s₁, hstep, hrest⟩ := htr
      exact IsInitialScanTrace.geneIndicated_preserved hrest
        (fun j hj ↦ hng j (List.mem_cons_of_mem i hj))
        (hstep.geneIndicated_preserved (hng i List.mem_cons_self) hg) g hgg

/-- Every initial scan step leaves total predicted biomass nondecreasing. -/
theorem IsInitialScanStep.totalBiomass_mono [Fintype R] [DecidableEq R]
    {net : MetabolicNetwork M R} {media : Finset κ} {meds : κ → MediumCondition M}
    {limit : κ → ℝ} {i : R} {s s' : (R → Bool) × (R → ℝ) × (κ → Option R → ℝ)}
    (hstep : IsInitialScanStep net media meds limit i s s') :
    totalBiomass media s.2.2 ≤ totalBiomass media s'.2.2 := by
  obtain ⟨_, _, ⟨hbio, _, rfl⟩ | ⟨_, rfl⟩⟩ := hstep
  · exact hbio
  · exact le_rfl

/-- Total predicted biomass cannot decrease along any initial incumbent scan trace. -/
theorem IsInitialScanTrace.totalBiomass_mono [Fintype R] [DecidableEq R]
    {net : MetabolicNetwork M R} {media : Finset κ} {meds : κ → MediumCondition M}
    {limit : κ → ℝ} :
    ∀ {ord : List R} {s₀ sN : (R → Bool) × (R → ℝ) × (κ → Option R → ℝ)},
      IsInitialScanTrace net media meds limit ord s₀ sN →
      totalBiomass media s₀.2.2 ≤ totalBiomass media sN.2.2
  | [], _, _, rfl => le_rfl
  | _ :: _, _, _, ⟨_, hstep, hrest⟩ =>
      hstep.totalBiomass_mono.trans (IsInitialScanTrace.totalBiomass_mono hrest)

/-- No initial scan step introduces a runaway condition. -/
theorem IsInitialScanStep.no_runaway_preserved [Fintype R] [DecidableEq R]
    {net : MetabolicNetwork M R} {media : Finset κ} {meds : κ → MediumCondition M}
    {limit : κ → ℝ} {i : R} {s s' : (R → Bool) × (R → ℝ) × (κ → Option R → ℝ)}
    (hstep : IsInitialScanStep net media meds limit i s s')
    (hno : ¬ IsRunawayMediaLimit limit media s.2.2) :
    ¬ IsRunawayMediaLimit limit media s'.2.2 := by
  obtain ⟨_, _, ⟨_, hno', rfl⟩ | ⟨_, rfl⟩⟩ := hstep
  · exact hno'
  · exact hno

/-- Runaway-freeness is preserved across any initial incumbent scan trace. -/
theorem IsInitialScanTrace.no_runaway_preserved [Fintype R] [DecidableEq R]
    {net : MetabolicNetwork M R} {media : Finset κ} {meds : κ → MediumCondition M}
    {limit : κ → ℝ} :
    ∀ {ord : List R} {s₀ sN : (R → Bool) × (R → ℝ) × (κ → Option R → ℝ)},
      IsInitialScanTrace net media meds limit ord s₀ sN →
      ¬ IsRunawayMediaLimit limit media s₀.2.2 →
      ¬ IsRunawayMediaLimit limit media sN.2.2
  | [], _, _, rfl, hno => hno
  | _ :: _, _, _, ⟨_, hstep, hrest⟩, hno =>
      IsInitialScanTrace.no_runaway_preserved hrest (hstep.no_runaway_preserved hno)

/-- Existence of a complete initial incumbent scan trace from any feasible, nonnegative-cost initial
state `s₀` satisfying `s₀.1 i = false` on a duplicate-free list `ord`, assuming
`0 \le net.upperBound`, `\alpha^k \ge 0`, and biomass metabolite consumption. -/
theorem exists_isInitialScanTrace_of_stoich_neg [Finite M] [Fintype R] [DecidableEq R]
    {net : MetabolicNetwork M R} {media : Finset κ} {meds : κ → MediumCondition M}
    (limit : κ → ℝ) (hU : ∀ j, 0 ≤ net.upperBound j)
    (halpha : ∀ k ∈ media, 0 ≤ (meds k).tradeoffAlpha)
    (hneg : ∃ j₀, net.stoich j₀ none < 0) :
    ∀ (ord : List R) (s₀ : (R → Bool) × (R → ℝ) × (κ → Option R → ℝ)),
      ord.Nodup → (∀ i ∈ ord, s₀.1 i = false) → (∀ j, 0 ≤ s₀.2.1 j) →
      IsMultiMediumOptimal net media meds s₀.1 s₀.2.1 s₀.2.2 →
      ∃ sN, IsInitialScanTrace net media meds limit ord s₀ sN ∧
        (∀ j, 0 ≤ sN.2.1 j) ∧ IsMultiMediumOptimal net media meds sN.1 sN.2.1 sN.2.2
  | [], s₀, _, _, hc₀, hopt₀ => ⟨s₀, rfl, hc₀, hopt₀⟩
  | i :: rest, s₀, hnodup, hfalse, hc₀, hopt₀ => by
      have hiFalse : s₀.1 i = false := hfalse i List.mem_cons_self
      let yTrial := Function.update s₀.1 i true
      let costTrial := Function.update s₀.2.1 i 1
      have hcTrial : ∀ j, 0 ≤ costTrial j := fun j ↦ by
        by_cases hj : j = i
        · subst hj; simp [costTrial]
        · simp [costTrial, hj, hc₀ j]
      have hfeasTrial : ∀ k ∈ media,
          ∃ x, IsPfbaFeasible (gatedNetwork net yTrial) (meds k) x := fun k hk ↦ by
        refine ⟨s₀.2.2 k, (hopt₀ k hk).isPfbaFeasible.mono_upperBound (by simp) fun j ↦ ?_⟩
        simp only [gatedNetwork_upperBound]
        by_cases hj : j = i
        · subst hj; simp [yTrial, hiFalse, hU j]
        · simp [yTrial, Function.update, hj]
      obtain ⟨xsTrial, hoptTrial⟩ :=
        exists_isMultiMediumOptimal_of_stoich_neg hfeasTrial hcTrial halpha hneg
      have hndRest : rest.Nodup := (List.nodup_cons.mp hnodup).2
      have hiNotMem : i ∉ rest := (List.nodup_cons.mp hnodup).1
      by_cases hcond : totalBiomass media s₀.2.2 ≤ totalBiomass media xsTrial ∧
          ¬ IsRunawayMediaLimit limit media xsTrial
      · have hstep : IsInitialScanStep net media meds limit i s₀ (yTrial, costTrial, xsTrial) :=
          ⟨xsTrial, hoptTrial, Or.inl ⟨hcond.1, hcond.2, rfl⟩⟩
        have hfalseRest : ∀ j ∈ rest, yTrial j = false := fun j hj ↦ by
          have hji : j ≠ i := fun heq ↦ hiNotMem (heq ▸ hj)
          simpa [yTrial, Function.update, hji] using hfalse j (List.mem_cons_of_mem i hj)
        obtain ⟨sN, hrest, hcN, hoptN⟩ := exists_isInitialScanTrace_of_stoich_neg limit hU
          halpha hneg rest (yTrial, costTrial, xsTrial) hndRest hfalseRest hcTrial hoptTrial
        exact ⟨sN, ⟨_, hstep, hrest⟩, hcN, hoptN⟩
      · have hbad : totalBiomass media xsTrial < totalBiomass media s₀.2.2 ∨
            IsRunawayMediaLimit limit media xsTrial := by
          rw [not_and_or, not_le, not_not] at hcond; exact hcond
        have hyEq : Function.update s₀.1 i false = s₀.1 := by
          ext j; by_cases hj : j = i <;> simp [Function.update, hj, hiFalse]
        have hstep : IsInitialScanStep net media meds limit i s₀
            (Function.update s₀.1 i false, s₀.2.1, s₀.2.2) :=
          ⟨xsTrial, hoptTrial, Or.inr ⟨hbad, rfl⟩⟩
        have hfalseRest : ∀ j ∈ rest, (Function.update s₀.1 i false) j = false := by
          rw [hyEq]; exact fun j hj ↦ hfalse j (List.mem_cons_of_mem i hj)
        have hoptDis : IsMultiMediumOptimal net media meds
            (Function.update s₀.1 i false) s₀.2.1 s₀.2.2 := by
          simpa [hyEq] using hopt₀
        obtain ⟨sN, hrest, hcN, hoptN⟩ := exists_isInitialScanTrace_of_stoich_neg limit hU
          halpha hneg rest (Function.update s₀.1 i false, s₀.2.1, s₀.2.2)
          hndRest hfalseRest hc₀ hoptDis
        exact ⟨sN, ⟨_, hstep, hrest⟩, hcN, hoptN⟩

end PreprocessingAndInit

/-! ### Operator enforcement, best/incumbent acceptance, and tabu updates -/

section ControlAndTabu
variable {κ M R : Type*}

/-- An operator weight vector `w` has at least one applicable reaction when `∃ i, 0 < w i`. -/
def hasApplicableReaction (w : R → ℝ) : Prop :=
  ∃ i : R, 0 < w i

lemma hasApplicableReaction_def (w : R → ℝ) :
    hasApplicableReaction w = (∃ i : R, 0 < w i) := rfl

@[simp, grind =] lemma hasApplicableReaction_iff {w : R → ℝ} :
    hasApplicableReaction w ↔ ∃ i : R, 0 < w i := Iff.rfl

/-- Forced search operator selection rule: enforce `.excludeRunaway` when a runaway is detected
and an exclusion-eligible max-flux reaction exists; otherwise enforce `.makeUnit` when an eligible
non-unit reaction (`1 < cost i`) remains; otherwise `none` (sample adaptively). -/
noncomputable def enforcedOperator? [Fintype R] (refBiomass refGrowth : ℝ)
    (net : MetabolicNetwork M R) (media : Finset κ) (meds : κ → MediumCondition M)
    (yHat : R → Bool) (cost : R → ℝ) (xs : κ → Option R → ℝ) (tabu : R → ℕ)
    (limit : κ → ℝ) : Option SearchOperator :=
  @ite (Option SearchOperator)
    (IsRunawayMediaLimit limit media xs ∧
      hasApplicableReaction
        (opReactionWeight refBiomass refGrowth net media meds yHat cost xs tabu .excludeRunaway))
    (Classical.propDecidable _) (some .excludeRunaway)
    (@ite (Option SearchOperator)
      (hasApplicableReaction
        (opReactionWeight refBiomass refGrowth net media meds yHat cost xs tabu .makeUnit))
      (Classical.propDecidable _) (some .makeUnit) none)

lemma enforcedOperator?_def [Fintype R] (refBiomass refGrowth : ℝ) (net : MetabolicNetwork M R)
    (media : Finset κ) (meds : κ → MediumCondition M) (yHat : R → Bool) (cost : R → ℝ)
    (xs : κ → Option R → ℝ) (tabu : R → ℕ) (limit : κ → ℝ) :
    enforcedOperator? refBiomass refGrowth net media meds yHat cost xs tabu limit =
      @ite (Option SearchOperator)
        (IsRunawayMediaLimit limit media xs ∧
          hasApplicableReaction (opReactionWeight refBiomass refGrowth net media meds yHat cost xs
            tabu .excludeRunaway))
        (Classical.propDecidable _) (some .excludeRunaway)
        (@ite (Option SearchOperator)
          (hasApplicableReaction (opReactionWeight refBiomass refGrowth net media meds yHat cost xs
            tabu .makeUnit))
          (Classical.propDecidable _) (some .makeUnit) none) := rfl

/-- When a runaway exists with at least one applicable exclusion-eligible candidate,
`enforcedOperator?` enforces `.excludeRunaway`. -/
theorem enforcedOperator?_eq_excludeRunaway [Fintype R]
    {refBiomass refGrowth : ℝ} {net : MetabolicNetwork M R} {media : Finset κ}
    {meds : κ → MediumCondition M} {yHat : R → Bool} {cost : R → ℝ} {xs : κ → Option R → ℝ}
    {tabu : R → ℕ} {limit : κ → ℝ} (hrun : IsRunawayMediaLimit limit media xs)
    (happ : hasApplicableReaction
      (opReactionWeight refBiomass refGrowth net media meds yHat cost xs tabu .excludeRunaway)) :
    enforcedOperator? refBiomass refGrowth net media meds yHat cost xs tabu limit =
      some .excludeRunaway := by
  rw [enforcedOperator?_def, ite_eq_left_of_eq_true _ _ (eq_true ⟨hrun, happ⟩)]

/-- When no runaway exclusion applies and a `makeUnit` reaction is eligible,
`enforcedOperator?` enforces `.makeUnit`. -/
theorem enforcedOperator?_eq_makeUnit [Fintype R] {refBiomass refGrowth : ℝ}
    {net : MetabolicNetwork M R} {media : Finset κ} {meds : κ → MediumCondition M}
    {yHat : R → Bool} {cost : R → ℝ} {xs : κ → Option R → ℝ} {tabu : R → ℕ} {limit : κ → ℝ}
    (hno : ¬ (IsRunawayMediaLimit limit media xs ∧ hasApplicableReaction
      (opReactionWeight refBiomass refGrowth net media meds yHat cost xs tabu .excludeRunaway)))
    (hmu : hasApplicableReaction
      (opReactionWeight refBiomass refGrowth net media meds yHat cost xs tabu .makeUnit)) :
    enforcedOperator? refBiomass refGrowth net media meds yHat cost xs tabu limit =
      some .makeUnit := by
  rw [enforcedOperator?_def, ite_eq_right_of_eq_false _ _ (eq_false hno),
    ite_eq_left_of_eq_true _ _ (eq_true hmu)]

/-- Best-so-far replacement predicate: candidate strictly improves `objBest`. -/
def IsBestUpdate (objNew objBest : ℝ) : Prop :=
  objNew < objBest

lemma isBestUpdate_def (objNew objBest : ℝ) :
    IsBestUpdate objNew objBest = (objNew < objBest) := rfl

@[simp, grind =] lemma isBestUpdate_iff {objNew objBest : ℝ} :
    IsBestUpdate objNew objBest ↔ objNew < objBest := Iff.rfl

/-- Best-so-far objective value `min objNew objBest` is bounded above by both arguments. -/
theorem bestObjUpdate_le (objNew objBest : ℝ) :
    min objNew objBest ≤ objNew ∧ min objNew objBest ≤ objBest :=
  ⟨min_le_left _ _, min_le_right _ _⟩

/-- Incumbent acceptance predicate: accepted when (i) `objNew < objBest` (new best),
(ii) `objNew < objInc` (improves incumbent), (iii) fewer exclusions with objective within `saTol`
of `objInc`, or (iv) accepted by simulated annealing (`saAccept = true`). -/
def IsIncumbentAccepted (exclNew exclInc : ℕ) (objNew objInc objBest saTol : ℝ)
    (saAccept : Bool) : Prop :=
  IsBestUpdate objNew objBest ∨ objNew < objInc ∨
    (exclNew < exclInc ∧ objNew ≤ objInc + saTol) ∨ saAccept = true

lemma isIncumbentAccepted_def (exclNew exclInc : ℕ) (objNew objInc objBest saTol : ℝ)
    (saAccept : Bool) :
    IsIncumbentAccepted exclNew exclInc objNew objInc objBest saTol saAccept =
      (IsBestUpdate objNew objBest ∨ objNew < objInc ∨
        (exclNew < exclInc ∧ objNew ≤ objInc + saTol) ∨ saAccept = true) := rfl

/-- Outcome-dependent tabu tenure rule: `tenureFail` if GME strictly increases, `tenureWorse` if
overall objective worsens without incumbent acceptance, `tenureIncumb` if accepted as incumbent,
and `0` otherwise. -/
noncomputable def moveTabuTenure (cfg : MultiFacConfig) (gmeNew gmeInc : ℕ) (objNew objInc : ℝ)
    (incAccepted : Bool) : ℕ :=
  if gmeInc < gmeNew then cfg.tenureFail
  else if objInc < objNew ∧ incAccepted = false then cfg.tenureWorse
  else if incAccepted = true then cfg.tenureIncumb
  else 0

lemma moveTabuTenure_def (cfg : MultiFacConfig) (gmeNew gmeInc : ℕ) (objNew objInc : ℝ)
    (incAccepted : Bool) :
    moveTabuTenure cfg gmeNew gmeInc objNew objInc incAccepted =
      if gmeInc < gmeNew then cfg.tenureFail
      else if objInc < objNew ∧ incAccepted = false then cfg.tenureWorse
      else if incAccepted = true then cfg.tenureIncumb
      else 0 := rfl

/-- When GME strictly increases, `moveTabuTenure` assigns `cfg.tenureFail`. -/
@[simp, grind =] theorem moveTabuTenure_of_gme_gt {cfg : MultiFacConfig} {gmeNew gmeInc : ℕ}
    (hgme : gmeInc < gmeNew) (objNew objInc : ℝ) (incAccepted : Bool) :
    moveTabuTenure cfg gmeNew gmeInc objNew objInc incAccepted = cfg.tenureFail := by
  simp [moveTabuTenure_def, hgme]

/-- When GME does not increase and objective strictly worsens without incumbent acceptance,
`moveTabuTenure` assigns `cfg.tenureWorse`. -/
theorem moveTabuTenure_of_obj_worse {cfg : MultiFacConfig} {gmeNew gmeInc : ℕ}
    (hgme : gmeNew ≤ gmeInc) {objNew objInc : ℝ} (hobj : objInc < objNew) :
    moveTabuTenure cfg gmeNew gmeInc objNew objInc false = cfg.tenureWorse := by
  simp [moveTabuTenure_def, not_lt.mpr hgme, hobj]

/-- When GME does not increase, objective does not worsen, and solution is accepted as incumbent,
`moveTabuTenure` assigns `cfg.tenureIncumb`. -/
theorem moveTabuTenure_of_incumbent {cfg : MultiFacConfig} {gmeNew gmeInc : ℕ}
    (hgme : gmeNew ≤ gmeInc) (objNew objInc : ℝ) :
    moveTabuTenure cfg gmeNew gmeInc objNew objInc true = cfg.tenureIncumb := by
  simp [moveTabuTenure_def, not_lt.mpr hgme]

/-- Under `mkMultiFacConfig`, tabu tenures satisfy `tenureWorse < tenureFail < tenureIncumb`. -/
theorem mkMultiFacConfig_tenures_lt (bC bE : ℝ) :
    (mkMultiFacConfig bC bE).tenureWorse < (mkMultiFacConfig bC bE).tenureFail ∧
      (mkMultiFacConfig bC bE).tenureFail < (mkMultiFacConfig bC bE).tenureIncumb := by
  simp

/-- Tabu list transition after modifying reaction `modified`: sets `modified` to `tenure` and
decrements every other reaction's remaining tenure by `1` (clamped at `0`). -/
def updateTabuList [DecidableEq R] (tabu : R → ℕ) (modified : R) (tenure : ℕ) (i : R) : ℕ :=
  if i = modified then tenure else tabu i - 1

lemma updateTabuList_def [DecidableEq R] (tabu : R → ℕ) (modified : R) (tenure : ℕ) (i : R) :
    updateTabuList tabu modified tenure i = if i = modified then tenure else tabu i - 1 := rfl

@[simp, grind =] lemma updateTabuList_self [DecidableEq R] (tabu : R → ℕ) (modified : R)
    (tenure : ℕ) :
    updateTabuList tabu modified tenure modified = tenure := by
  simp [updateTabuList_def]

@[simp, grind =] lemma updateTabuList_of_ne [DecidableEq R] (tabu : R → ℕ) {modified i : R}
    (hne : i ≠ modified) (tenure : ℕ) :
    updateTabuList tabu modified tenure i = tabu i - 1 := by
  simp [updateTabuList_def, hne]

/-- Every non-modified reaction's tabu tenure does not increase under `updateTabuList`. -/
theorem updateTabuList_le_of_ne [DecidableEq R] (tabu : R → ℕ) {modified i : R}
    (hne : i ≠ modified) (tenure : ℕ) :
    updateTabuList tabu modified tenure i ≤ tabu i := by
  rw [updateTabuList_of_ne tabu hne tenure]
  exact Nat.sub_le (tabu i) 1

end ControlAndTabu

/-! ### Adaptive ALNS scores and Ropke–Pisinger probability update -/

section AdaptiveScores
/-- Adaptive score increment accumulated by the selected search operator on an iteration:
`\gamma_1` for a new-best solution, `\gamma_2` for incumbent acceptance, and `\gamma_3` for
Pareto-front membership. -/
def adaptiveReward (cfg : MultiFacConfig) (isBest isIncumb inPareto : Bool) : ℝ :=
  (if isBest then cfg.gamma1 else 0) + (if isIncumb then cfg.gamma2 else 0) +
    (if inPareto then cfg.gamma3 else 0)

lemma adaptiveReward_def (cfg : MultiFacConfig) (isBest isIncumb inPareto : Bool) :
    adaptiveReward cfg isBest isIncumb inPareto =
      (if isBest then cfg.gamma1 else 0) + (if isIncumb then cfg.gamma2 else 0) +
        (if inPareto then cfg.gamma3 else 0) := rfl

@[simp, grind =] lemma adaptiveReward_false_false_false (cfg : MultiFacConfig) :
    adaptiveReward cfg false false false = 0 := by
  simp [adaptiveReward_def]

/-- `adaptiveReward` is nonnegative whenever `\gamma_1, \gamma_2, \gamma_3 \ge 0`. -/
theorem adaptiveReward_nonneg {cfg : MultiFacConfig} (hg1 : 0 ≤ cfg.gamma1) (hg2 : 0 ≤ cfg.gamma2)
    (hg3 : 0 ≤ cfg.gamma3) (isBest isIncumb inPareto : Bool) :
    0 ≤ adaptiveReward cfg isBest isIncumb inPareto := by
  rw [adaptiveReward_def]
  refine add_nonneg (add_nonneg ?_ ?_) ?_ <;> split_ifs <;> simp [*]

/-- Under `mkMultiFacConfig`, reward tiers satisfy `0 < \gamma_3 < \gamma_2 < \gamma_1`. -/
theorem mkMultiFacConfig_gammas_lt (bC bE : ℝ) :
    0 < (mkMultiFacConfig bC bE).gamma3 ∧
      (mkMultiFacConfig bC bE).gamma3 < (mkMultiFacConfig bC bE).gamma2 ∧
      (mkMultiFacConfig bC bE).gamma2 < (mkMultiFacConfig bC bE).gamma1 := by
  simp; norm_num

/-- Average operator success measure `m_k = s_k / n_k` when `0 < n_k`, and `0` when `n_k = 0`. -/
noncomputable def opSuccessMeasure (scores : SearchOperator → ℝ) (uses : SearchOperator → ℕ)
    (op : SearchOperator) : ℝ :=
  if 0 < uses op then scores op / (uses op : ℝ) else 0

lemma opSuccessMeasure_def (scores : SearchOperator → ℝ) (uses : SearchOperator → ℕ)
    (op : SearchOperator) :
    opSuccessMeasure scores uses op = if 0 < uses op then scores op / (uses op : ℝ) else 0 := rfl

/-- `opSuccessMeasure` is nonnegative whenever accumulated scores are nonnegative. -/
theorem opSuccessMeasure_nonneg {scores : SearchOperator → ℝ} (hnn : ∀ op, 0 ≤ scores op)
    (uses : SearchOperator → ℕ) (op : SearchOperator) :
    0 ≤ opSuccessMeasure scores uses op := by
  rw [opSuccessMeasure_def]
  split_ifs
  · exact div_nonneg (hnn op) (Nat.cast_nonneg _)
  · exact le_rfl

/-- Pre-damping target operator probability `p'_k`: `m_k / \sum_i m_i` when `0 < n_k`
(or `0` if total success measure is nonpositive), and `p_k` when `n_k = 0`. -/
noncomputable def opRawUpdatedProb (prevProb scores : SearchOperator → ℝ)
    (uses : SearchOperator → ℕ) (op : SearchOperator) : ℝ :=
  if 0 < uses op then rouletteProb (opSuccessMeasure scores uses) op else prevProb op

lemma opRawUpdatedProb_def (prevProb scores : SearchOperator → ℝ) (uses : SearchOperator → ℕ)
    (op : SearchOperator) :
    opRawUpdatedProb prevProb scores uses op =
      if 0 < uses op then rouletteProb (opSuccessMeasure scores uses) op else prevProb op := rfl

/-- `opRawUpdatedProb` lies in `[0, 1]` whenever previous probabilities lie in `[0, 1]` and
scores are nonnegative. -/
theorem opRawUpdatedProb_mem_Icc {prevProb scores : SearchOperator → ℝ}
    (hp : ∀ op, prevProb op ∈ Set.Icc (0 : ℝ) 1) (hs : ∀ op, 0 ≤ scores op)
    (uses : SearchOperator → ℕ) (op : SearchOperator) :
    opRawUpdatedProb prevProb scores uses op ∈ Set.Icc (0 : ℝ) 1 := by
  rw [opRawUpdatedProb_def]
  split_ifs
  · exact rouletteProb_mem_Icc (opSuccessMeasure_nonneg hs uses) op
  · exact hp op

/-- Damped operator weight `p''_k = \sigma p'_k + (1 - \sigma) p_k`. -/
noncomputable def opDampedProb (sigma : ℝ) (prevProb scores : SearchOperator → ℝ)
    (uses : SearchOperator → ℕ) (op : SearchOperator) : ℝ :=
  sigma * opRawUpdatedProb prevProb scores uses op + (1 - sigma) * prevProb op

lemma opDampedProb_def (sigma : ℝ) (prevProb scores : SearchOperator → ℝ)
    (uses : SearchOperator → ℕ) (op : SearchOperator) :
    opDampedProb sigma prevProb scores uses op =
      sigma * opRawUpdatedProb prevProb scores uses op + (1 - sigma) * prevProb op := rfl

/-- `opDampedProb` is nonnegative under `0 \le \sigma \le 1`, nonnegative previous probabilities
in `[0, 1]`, and nonnegative scores. -/
theorem opDampedProb_nonneg {sigma : ℝ} (hsigma0 : 0 ≤ sigma) (hsigma1 : sigma ≤ 1)
    {prevProb scores : SearchOperator → ℝ} (hp : ∀ op, prevProb op ∈ Set.Icc (0 : ℝ) 1)
    (hs : ∀ op, 0 ≤ scores op) (uses : SearchOperator → ℕ) (op : SearchOperator) :
    0 ≤ opDampedProb sigma prevProb scores uses op := by
  rw [opDampedProb_def]
  exact add_nonneg (mul_nonneg hsigma0 (opRawUpdatedProb_mem_Icc hp hs uses op).1)
    (mul_nonneg (sub_nonneg.mpr hsigma1) (hp op).1)

/-- Under `0 \le \sigma`, probability normalization `\sum p_k = 1`, and nonnegative scores,
the damped weight sum `\sum_k p''_k` is bounded below by `1 - \sigma`. -/
theorem one_sub_sigma_le_sum_opDampedProb {sigma : ℝ} (hsigma0 : 0 ≤ sigma)
    {prevProb scores : SearchOperator → ℝ} (hp : ∀ op, prevProb op ∈ Set.Icc (0 : ℝ) 1)
    (hpsum : ∑ op : SearchOperator, prevProb op = 1) (hs : ∀ op, 0 ≤ scores op)
    (uses : SearchOperator → ℕ) :
    1 - sigma ≤ ∑ op : SearchOperator, opDampedProb sigma prevProb scores uses op := by
  have hterm : ∀ op : SearchOperator,
      (1 - sigma) * prevProb op ≤ opDampedProb sigma prevProb scores uses op := fun op ↦ by
    rw [opDampedProb_def]
    exact le_add_of_nonneg_left (mul_nonneg hsigma0 (opRawUpdatedProb_mem_Icc hp hs uses op).1)
  have hsum_le := Finset.sum_le_sum fun op (_ : op ∈ Finset.univ) ↦ hterm op
  rw [← Finset.mul_sum, hpsum, mul_one] at hsum_le
  exact hsum_le

/-- Renormalized Ropke–Pisinger updated operator probabilities `p''_k / \sum_j p''_j`. -/
noncomputable def updatedOpProbs (sigma : ℝ) (prevProb scores : SearchOperator → ℝ)
    (uses : SearchOperator → ℕ) (op : SearchOperator) : ℝ :=
  rouletteProb (opDampedProb sigma prevProb scores uses) op

lemma updatedOpProbs_def (sigma : ℝ) (prevProb scores : SearchOperator → ℝ)
    (uses : SearchOperator → ℕ) (op : SearchOperator) :
    updatedOpProbs sigma prevProb scores uses op =
      rouletteProb (opDampedProb sigma prevProb scores uses) op := rfl

/-- Updated operator probabilities always lie in `[0, 1]` for `0 \le \sigma \le 1`, valid prior
probabilities, and nonnegative scores. -/
theorem updatedOpProbs_mem_Icc {sigma : ℝ} (hsigma0 : 0 ≤ sigma) (hsigma1 : sigma ≤ 1)
    {prevProb scores : SearchOperator → ℝ} (hp : ∀ op, prevProb op ∈ Set.Icc (0 : ℝ) 1)
    (hs : ∀ op, 0 ≤ scores op) (uses : SearchOperator → ℕ) (op : SearchOperator) :
    updatedOpProbs sigma prevProb scores uses op ∈ Set.Icc (0 : ℝ) 1 :=
  rouletteProb_mem_Icc (opDampedProb_nonneg hsigma0 hsigma1 hp hs uses) op

/-- Unconditionally, for any `0 \le \sigma < 1`, any valid prior operator distribution, and any
nonnegative accumulated scores (regardless of whether all operators were used or scored positive),
the renormalized updated probabilities sum to `1`. -/
theorem sum_updatedOpProbs_eq_one {sigma : ℝ} (hsigma0 : 0 ≤ sigma) (hsigma1 : sigma < 1)
    {prevProb scores : SearchOperator → ℝ} (hp : ∀ op, prevProb op ∈ Set.Icc (0 : ℝ) 1)
    (hpsum : ∑ op : SearchOperator, prevProb op = 1) (hs : ∀ op, 0 ≤ scores op)
    (uses : SearchOperator → ℕ) :
    ∑ op : SearchOperator, updatedOpProbs sigma prevProb scores uses op = 1 := by
  have hpos : 0 < ∑ op : SearchOperator, opDampedProb sigma prevProb scores uses op :=
    lt_of_lt_of_le (sub_pos.mpr hsigma1)
      (one_sub_sigma_le_sum_opDampedProb hsigma0 hp hpsum hs uses)
  exact sum_rouletteProb_eq_one hpos

/-- When every operator was used (`0 < uses op`) and total success measure is strictly positive,
`\sum_k p''_k = 1`, so `updatedOpProbs` equals `opDampedProb` without rescaling. -/
theorem updatedOpProbs_eq_opDampedProb (sigma : ℝ) {prevProb scores : SearchOperator → ℝ}
    (hpsum : ∑ op : SearchOperator, prevProb op = 1) {uses : SearchOperator → ℕ}
    (huses : ∀ op, 0 < uses op)
    (hmpos : 0 < ∑ op : SearchOperator, opSuccessMeasure scores uses op) (op : SearchOperator) :
    updatedOpProbs sigma prevProb scores uses op =
      opDampedProb sigma prevProb scores uses op := by
  have hraw : ∑ i : SearchOperator, opRawUpdatedProb prevProb scores uses i = 1 := by
    have hcongr : ∀ i ∈ (Finset.univ : Finset SearchOperator),
        opRawUpdatedProb prevProb scores uses i = rouletteProb (opSuccessMeasure scores uses) i :=
      fun i _ ↦ by simp [opRawUpdatedProb_def, huses i]
    rw [Finset.sum_congr rfl hcongr, sum_rouletteProb_eq_one hmpos]
  have hdsum : ∑ i : SearchOperator, opDampedProb sigma prevProb scores uses i = 1 := by
    simp only [opDampedProb_def, Finset.sum_add_distrib, ← Finset.mul_sum, hraw, hpsum, mul_one]
    ring
  exact rouletteProb_of_sum_eq_one hdsum op

/-- Instantiation for `costErrorConfig` (`\sigma = 0.3`): the Ropke–Pisinger probability update
always produces a valid probability distribution on `SearchOperator`. -/
theorem updatedOpProbs_costErrorConfig_isProbDist {prevProb scores : SearchOperator → ℝ}
    (hp : ∀ op, prevProb op ∈ Set.Icc (0 : ℝ) 1)
    (hpsum : ∑ op : SearchOperator, prevProb op = 1) (hs : ∀ op, 0 ≤ scores op)
    (uses : SearchOperator → ℕ) :
    (∀ op, updatedOpProbs costErrorConfig.sigma prevProb scores uses op ∈ Set.Icc (0 : ℝ) 1) ∧
      ∑ op : SearchOperator, updatedOpProbs costErrorConfig.sigma prevProb scores uses op = 1 :=
  ⟨fun op ↦ updatedOpProbs_mem_Icc costErrorConfig_sigma_mem_Ico.1
      costErrorConfig_sigma_mem_Ico.2.le hp hs uses op,
    sum_updatedOpProbs_eq_one costErrorConfig_sigma_mem_Ico.1 costErrorConfig_sigma_mem_Ico.2
      hp hpsum hs uses⟩

end AdaptiveScores

/-! ### Concrete intended-domain runaway-cycle and initial-scan witnesses -/

section ConcreteWitnesses

/-- Two-metabolite (`0: A`, `1: B`), three-reaction network exhibiting a runaway cycle:
`R0: A \to B` (`RC_0 = 2`, flux cap `1`), `R1: B \to 2 B` (`RC_1 = 10`, flux cap `2`, max flux),
and `R2: B \to 2 B` (`RC_2 = 5`, flux cap `2`), with biomass `B \to \emptyset`. -/
noncomputable def runawayCycleStoich (j : Fin 2) (r : Option (Fin 3)) : ℝ :=
  match r, j with
  | none, 1 => -1 | some 0, 0 => -1 | some 0, 1 => 1
  | some 1, 1 => 1 | some 2, 1 => 1 | _, _ => 0

@[simp, grind =] lemma runawayCycleStoich_none (j : Fin 2) :
    runawayCycleStoich j none = ![0, -1] j := by fin_cases j <;> rfl
@[simp, grind =] lemma runawayCycleStoich_zero (j : Fin 2) :
    runawayCycleStoich j (some 0) = ![-1, 1] j := by fin_cases j <;> rfl
@[simp, grind =] lemma runawayCycleStoich_one (j : Fin 2) :
    runawayCycleStoich j (some 1) = ![0, 1] j := by fin_cases j <;> rfl
@[simp, grind =] lemma runawayCycleStoich_two (j : Fin 2) :
    runawayCycleStoich j (some 2) = ![0, 1] j := by fin_cases j <;> rfl

/-- Concrete metabolic network with one gene-indicated reaction (`0`) and two runaway cycle
reactions (`1` with higher cost `10`, `2` with lower cost `5`). -/
noncomputable def runawayCycleNet : MetabolicNetwork (Fin 2) (Fin 3) :=
  ⟨runawayCycleStoich, ![1, 2, 2], ![2, 10, 5], fun i ↦ i = 0⟩

@[simp, grind =] lemma runawayCycleNet_stoich (j : Fin 2) (r : Option (Fin 3)) :
    runawayCycleNet.stoich j r = runawayCycleStoich j r := rfl
@[simp, grind =] lemma runawayCycleNet_upperBound :
    runawayCycleNet.upperBound = ![1, 2, 2] := rfl
@[simp, grind =] lemma runawayCycleNet_taxCost :
    runawayCycleNet.taxCost = ![2, 10, 5] := rfl
@[simp, grind =] lemma runawayCycleNet_geneIndicated (i : Fin 3) :
    runawayCycleNet.geneIndicated i ↔ i = 0 := Iff.rfl

/-- Carbon-source medium for `runawayCycleNet` supplying at most `S_A = 1` unit of carbon `A`. -/
def runawayCycleMed : MediumCondition (Fin 2) :=
  ⟨![1, 0], ![1, 0], 1, 20⟩

@[simp, grind =] lemma runawayCycleMed_supply : runawayCycleMed.supply = ![1, 0] := rfl
@[simp, grind =] lemma runawayCycleMed_demand : runawayCycleMed.demand = ![1, 0] := rfl

private lemma runawayCycleNet_stoichFluxSum (u : Fin 3 → ℝ) (x : Option (Fin 3) → ℝ) (j : Fin 2) :
    stoichFluxSum (runawayCycleNet.withUpperBound u) x j =
      ![-x (some 0), x (some 0) + x (some 1) + x (some 2) - x none] j := by
  fin_cases j
  · simp [stoichFluxSum_apply, Fintype.sum_option, Fin.sum_univ_three]
  · simp [stoichFluxSum_apply, Fintype.sum_option, Fin.sum_univ_three]; ring

/-- Parametric feasible flux vector for `runawayCycleNet` determined by reaction gate vector `b`. -/
noncomputable def runawaySol (b : Fin 3 → Bool) : Option (Fin 3) → ℝ :=
  fun r ↦ match r with
  | none => (if b 0 then 1 else 0) + (if b 1 then 2 else 0) + (if b 2 then 2 else 0)
  | some 0 => if b 0 then 1 else 0
  | some 1 => if b 1 then 2 else 0
  | some 2 => if b 2 then 2 else 0

private lemma runawaySol_isPfbaFeasible (b : Fin 3 → Bool) :
    IsPfbaFeasible (gatedNetwork runawayCycleNet b) runawayCycleMed (runawaySol b) := by
  refine ⟨⟨fun j ↦ ?_, fun i ↦ ?_⟩, fun r ↦ ?_⟩
  · rw [gatedNetwork_def, runawayCycleNet_stoichFluxSum]
    fin_cases j
    · simp only [runawayCycleMed_supply, runawayCycleMed_demand, runawaySol]
      cases b 0 <;> simp
    · simp only [runawayCycleMed_supply, runawayCycleMed_demand, runawaySol]
      cases b 0 <;> cases b 1 <;> cases b 2 <;> simp
  · simp only [gatedNetwork_upperBound, boolVec_apply, runawayCycleNet_upperBound]
    fin_cases i
    · cases hb0 : b 0 <;> simp [runawaySol, hb0]
    · cases hb1 : b 1 <;> simp [runawaySol, hb1]
    · cases hb2 : b 2 <;> simp [runawaySol, hb2]
  · cases r with
    | none => simp only [runawaySol]; split_ifs <;> norm_num
    | some i => fin_cases i <;> simp only [runawaySol] <;> split_ifs <;> norm_num

/-- Runaway-elimination witness on a genuine pFBA-feasible network: with all reactions enabled,
biomass `5` exceeds carbon supply `1` (`IsRunawayMediaLimit`), `IsRunawayChoice` selects
highest-cost max-flux reaction `1` (even over tied reaction `2` of equal flux `2` and lower cost
`5 < 10`), and after successively excluding `1` and `2`, every pFBA-feasible flux respects the
carbon supply limit `x none \le 1`. -/
theorem exists_runawayCycle_eliminated :
    let xs : Fin 1 → Option (Fin 3) → ℝ := fun _ ↦ runawaySol (boolAllAvailable (Fin 3))
    let limit : Fin 1 → ℝ := fun _ ↦ carbonSupplyLimit (fun _ ↦ ({0} : Finset (Fin 2)))
      (fun _ ↦ runawayCycleMed) 0
    (∀ k, IsPfbaFeasible (gatedNetwork runawayCycleNet (boolAllAvailable (Fin 3)))
      runawayCycleMed (xs k)) ∧
      IsRunawayMediaLimit limit Finset.univ xs ∧
      IsRunawayChoice
        (@Finset.filter (Fin 3) (IsExcludeEligible runawayCycleNet Finset.univ xs (fun _ ↦ 0))
          (Classical.decPred _) Finset.univ)
        (totalReactionFlux Finset.univ xs) runawayCycleNet.taxCost 1 ∧
      ∀ x, IsPfbaFeasible (gatedNetwork runawayCycleNet ![true, false, false])
        runawayCycleMed x → ¬ IsRunawayMediaLimit limit Finset.univ (fun _ ↦ x) := by
  intro xs limit
  have hlimit : limit 0 = 1 := by simp [limit, carbonSupplyLimit_apply, runawayCycleMed_supply]
  have hfeas : ∀ k, IsPfbaFeasible (gatedNetwork runawayCycleNet (boolAllAvailable (Fin 3)))
      runawayCycleMed (xs k) := fun _ ↦ runawaySol_isPfbaFeasible (boolAllAvailable (Fin 3))
  have hrun : IsRunawayMediaLimit limit Finset.univ xs := by
    refine ⟨0, Finset.mem_univ 0, ?_⟩
    rw [hlimit]
    simp [xs, runawaySol]
    norm_num
  have hchoice : IsRunawayChoice
      (@Finset.filter (Fin 3) (IsExcludeEligible runawayCycleNet Finset.univ xs (fun _ ↦ 0))
        (Classical.decPred _) Finset.univ)
      (totalReactionFlux Finset.univ xs) runawayCycleNet.taxCost 1 := by
    have hmem : ∀ i : Fin 3, i ∈ @Finset.filter (Fin 3)
        (IsExcludeEligible runawayCycleNet Finset.univ xs (fun _ ↦ 0))
        (Classical.decPred _) Finset.univ ↔ i = 1 ∨ i = 2 := by
      intro i
      rw [@Finset.mem_filter (Fin 3) _ (Classical.decPred _) Finset.univ i, isExcludeEligible_iff]
      fin_cases i <;> simp [mem_usedReactions_iff, xs, runawaySol]
    refine isRunawayChoice_iff.mpr ⟨(hmem 1).mpr (Or.inl rfl), fun j hj ↦ ?_, fun j hj _ ↦ ?_⟩
    · rcases (hmem j).mp hj with rfl | rfl <;>
        simp [totalReactionFlux_apply, xs, runawaySol]
    · rcases (hmem j).mp hj with rfl | rfl <;> norm_num
  refine ⟨hfeas, hrun, hchoice, fun x hx ⟨k, _, hlt⟩ ↦ ?_⟩
  rw [show k = 0 from Subsingleton.elim k 0, hlimit] at hlt
  have hS1 := hx.neg_supply_le 1
  have hu1 := hx.le_upperBound 1
  have hu2 := hx.le_upperBound 2
  simp only [gatedNetwork_upperBound, boolVec_apply, runawayCycleNet_upperBound,
    Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte, zero_mul] at hu1 hu2
  have hx1z : x (some 1) = 0 := le_antisymm hu1 (hx.nonneg (some 1))
  have hx2z : x (some 2) = 0 := le_antisymm hu2 (hx.nonneg (some 2))
  have hS0 := hx.neg_supply_le 0
  rw [gatedNetwork_def, runawayCycleNet_stoichFluxSum] at hS0 hS1
  simp only [runawayCycleMed_supply, Matrix.cons_val_zero, Matrix.cons_val_one] at hS0 hS1
  linarith

/-- Intended-domain non-vacuity sanity check on `sampleMetNet 3 3 3`: gene-indicated scan,
uniform ALNS probability update under `costErrorConfig`, and tabu tenures are simultaneously
inhabited on the concrete seven-metabolite metabolic network and standard parameter values. -/
theorem sampleMetNet_initialScan_witness :
    let net := sampleMetNet 3 3 3
    let med := sampleMetNetMedium 2 2 2 2 1 10
    let media : Finset (Fin 1) := Finset.univ
    let meds : Fin 1 → MediumCondition (Fin 7) := fun _ ↦ med
    let prev : SearchOperator → ℝ := fun _ ↦ 1 / 9
    (∃ sN, IsInitialScanTrace net media meds (fun _ ↦ 10) [0, 1, 2]
      (fun _ ↦ false, net.taxCost, fun _ _ ↦ 0) sN) ∧
    (∑ op : SearchOperator,
      updatedOpProbs costErrorConfig.sigma prev (fun _ ↦ 0) (fun _ ↦ 0) op = 1) ∧
    moveTabuTenure costErrorConfig 1 0 1 1 false = 200 := by
  intro net med media meds prev
  have hopt0 : IsMultiMediumOptimal net media meds (fun _ ↦ false) net.taxCost (fun _ _ ↦ 0) := by
    intro k _
    refine isCostPfbaOptimal_iff.mpr ⟨zero_isPfbaFeasible ?_ ?_ ?_, fun x' hx' ↦ ?_⟩
    · intro j; fin_cases j <;> simp [meds, med]
    · intro j; fin_cases j <;> simp [meds, med]
    · intro i; simp [net]
    · have hu : ∀ i : Fin 3, x' (some i) = 0 := fun i ↦ by
        have hle := hx'.le_upperBound i
        simp only [gatedNetwork_upperBound, boolVec_apply, Bool.false_eq_true, ↓reduceIte,
          zero_mul] at hle
        exact le_antisymm hle (hx'.nonneg (some i))
      have hb : x' none = 0 := by
        have hcons := sampleMetNet_feasible_conservation
          (hx'.mono_upperBound (net := sampleMetNet 3 3 3) (by simp [net]) fun i ↦ by
            fin_cases i <;> simp [net])
        have h00 := hu 0
        exact le_antisymm (by linarith [hcons.2.2.1]) (hx'.nonneg none)
      simp only [costPfbaObj_apply, mul_zero, sub_zero, Finset.sum_const_zero]
      simp [hu, hb]
  obtain ⟨sN, htr, _⟩ := exists_isInitialScanTrace_of_stoich_neg (M := Fin 7) (R := Fin 3)
    (net := net) (media := media) (meds := meds) (fun _ ↦ 10)
    (fun i ↦ by fin_cases i <;> simp [net]) (fun k _ ↦ by simp [meds, med]) ⟨5, by simp [net]⟩
    [0, 1, 2] (fun _ ↦ false, net.taxCost, fun _ _ ↦ 0) (by decide)
    (fun i _ ↦ rfl) (fun i ↦ by simp [net]) hopt0
  have hp : ∀ op : SearchOperator, prev op ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ by
    dsimp only [prev]; constructor <;> norm_num
  have hpsum : ∑ op : SearchOperator, prev op = 1 := by
    rw [Finset.sum_const, Finset.card_univ, SearchOperator.card_searchOperator, nsmul_eq_mul]
    norm_num
  refine ⟨⟨sN, htr⟩, ?_, by simp⟩
  exact (updatedOpProbs_costErrorConfig_isProbDist hp hpsum (fun _ ↦ le_rfl) (fun _ ↦ 0)).2

end ConcreteWitnesses

end MetabolicGapFill

end Papers.arxiv_2604_25233
