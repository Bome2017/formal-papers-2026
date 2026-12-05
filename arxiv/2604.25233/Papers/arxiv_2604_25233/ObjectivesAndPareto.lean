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

public import Mathlib.Data.Real.Sqrt
public import PaperLib.Optimization.Multiobjective.Basic
public import PaperLib.Statistics.Dependence.Concordance.Kendall
public import Papers.arxiv_2604_25233.Pfba

/-!
# Multi-Factorial Metabolic Gap-Filling: Outer Objectives and Pareto Efficiency

Formalization of the four outer-level gap-filling objective components, MAPE evaluation metric,
weighted outer objective scalarization, Pareto efficiency across parameter regimes, inner pFBA
tie sensitivity, and Pareto archive updates for Kilby, Kandanaarachchi, Morgan, Paten, Velasque,
Warden, and Molina Ortiz, *A Combinatorial Optimisation Approach to Multi-factorial Gap-filling
in Genome-scale Metabolic Models (GEMs)* (`arXiv:2604.25233`).

## Main declarations

- **Reaction usage & taxonomic cost (`C_u(x)`, `C(x)`)**:
  `Papers.arxiv_2604_25233.MetabolicGapFill.reactionMaxFlux`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.usedReactions`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.mem_usedReactions_iff`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.usedReactions_iff_exists_ne_zero`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.unnormCost`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.normCost`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.exists_usedReactions_neg_flux_mismatch`.
- **Growth match error (`GME(x)`)**: `Papers.arxiv_2604_25233.MetabolicGapFill.IsPredGrowth`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.IsObsGrowth`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.growthMismatchMedia`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.growthMatchError`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.growthMatchError_le_card`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.growthMatchError_eq_zero_iff`.
- **Kendall rank correlation & loss (`\tau(x)`, `\tau'(x)`)**:
  `Papers.arxiv_2604_25233.MetabolicGapFill.kendallTauOn`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.kendallTauOn_univ_fin_eq_kendallUStat`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.abs_kendallTauOn_le_one`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.kendallLoss`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.kendallLoss_mem_Icc`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.kendallLoss_eq_zero_of_strictOrderPreserving`.
- **Calibrated targets, RMS error `E(x)`, and `MAPE`**:
  `Papers.arxiv_2604_25233.MetabolicGapFill.calibratedTargetFlux`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.rmsBiomassError`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.rmsBiomassError_zero_iff`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.mapeBiomassError`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.mapeBiomassError_zero_iff`.
- **Outer objective, Pareto efficiency & archive**:
  `Papers.arxiv_2604_25233.MetabolicGapFill.multiFacObjectiveVec`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.configWeights`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.outerObj`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.outerObj_min_isEfficient`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.costErrorConfig_min_isEfficient`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.errorCostConfig_min_isEfficient`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.costPlusErrorConfig_min_isEfficient`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.isEfficient_comp_normCost_rescale`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.exists_innerPfbaTie_different_outerObj`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.IsParetoArchive`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.paretoArchiveInsert`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.isParetoArchive_paretoArchiveInsert`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.exists_singleComponentImprovement_paretoDominated`.

## Source correspondence (`main.tex`)

- Sec. 4, 5.1 (`\label{sec:mfgf}`, `\label{sec:obj}`): outer-level multi-factorial gap-filling
  problem, `multiFacObjectiveVec`, `configWeights`.
- `\label{sec:cost}`: `reactionMaxFlux`, `usedReactions`, `unnormCost`, `normCost`,
  `exists_usedReactions_neg_flux_mismatch`.
- `\label{sec:gme}`: `IsPredGrowth`, `IsObsGrowth`, `growthMismatchMedia`, `growthMatchError`.
- Sec. 5.1 (`\tau'` from L302): `kendallTauOn`, `kendallLoss`,
  `kendallTauOn_univ_fin_eq_kendallUStat`, `kendallLoss_mem_Icc`.
- `\label{sec:RMS}`, `\label{eq:targflux}`, and `MAPE` (L250, L552): `calibratedTargetFlux`,
  `rmsBiomassError`, `mapeBiomassError`.
- `\label{eq:outerobj}`, `\label{sec:highlev}`, `\label{sec:runenv}`: `outerObj`, `outerObj_eq`,
  `outerObj_min_isEfficient`, `costErrorConfig_min_isEfficient`,
  `errorCostConfig_min_isEfficient`, `costPlusErrorConfig_min_isEfficient`,
  `isEfficient_comp_normCost_rescale`, `exists_innerPfbaTie_different_outerObj`.
- `\label{sec:components}`: `IsParetoArchive`, `paretoArchiveInsert`,
  `isParetoArchive_paretoArchiveInsert`, `exists_singleComponentImprovement_paretoDominated`.
-/

@[expose] public section

namespace Papers.arxiv_2604_25233

namespace MetabolicGapFill

/-! ### Reaction usage and taxonomic cost (`C_u(x)`, `C(x)`) -/

section CostObjective
variable {κ R : Type*}

/-- Maximum flux `\max_k x_i^k` of metabolic reaction `i` across `media`, returning `0` when
`media` is empty. -/
noncomputable def reactionMaxFlux (media : Finset κ) (xs : κ → Option R → ℝ) (i : R) : ℝ :=
  if h : media.Nonempty then (media.image fun k ↦ xs k (some i)).max' (h.image _) else 0

lemma reactionMaxFlux_def (media : Finset κ) (xs : κ → Option R → ℝ) (i : R) :
    reactionMaxFlux media xs i =
      if h : media.Nonempty then (media.image fun k ↦ xs k (some i)).max' (h.image _) else 0 :=
  rfl

@[simp, grind =] lemma reactionMaxFlux_of_nonempty {media : Finset κ} (h : media.Nonempty)
    (xs : κ → Option R → ℝ) (i : R) :
    reactionMaxFlux media xs i = (media.image fun k ↦ xs k (some i)).max' (h.image _) := by
  simp [reactionMaxFlux_def, h]

@[simp, grind =] lemma reactionMaxFlux_of_not_nonempty {media : Finset κ} (h : ¬ media.Nonempty)
    (xs : κ → Option R → ℝ) (i : R) :
    reactionMaxFlux media xs i = 0 := by
  simp [reactionMaxFlux_def, h]

/-- On an empty media set, `reactionMaxFlux` vanishes. -/
theorem reactionMaxFlux_of_empty (xs : κ → Option R → ℝ) (i : R) :
    reactionMaxFlux (∅ : Finset κ) xs i = 0 := by
  simp

/-- Every medium's reaction flux `xs k (some i)` is bounded above by `reactionMaxFlux`. -/
theorem le_reactionMaxFlux {media : Finset κ} {k : κ} (hk : k ∈ media)
    (xs : κ → Option R → ℝ) (i : R) :
    xs k (some i) ≤ reactionMaxFlux media xs i := by
  rw [reactionMaxFlux_of_nonempty ⟨k, hk⟩]
  exact Finset.le_max' (media.image fun k ↦ xs k (some i)) _ (Finset.mem_image_of_mem _ hk)

/-- On nonempty `media`, `reactionMaxFlux media xs i ≤ b` iff `xs k (some i) ≤ b` for all
`k ∈ media`. -/
theorem reactionMaxFlux_le_iff {media : Finset κ} (h : media.Nonempty)
    (xs : κ → Option R → ℝ) (i : R) {b : ℝ} :
    reactionMaxFlux media xs i ≤ b ↔ ∀ k ∈ media, xs k (some i) ≤ b := by
  rw [reactionMaxFlux_of_nonempty h, Finset.max'_le_iff]
  exact ⟨fun hm k hk ↦ hm _ (Finset.mem_image_of_mem _ hk),
    fun hm _ hy ↦ by rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩; exact hm k hk⟩

/-- On nonempty `media`, `b < reactionMaxFlux media xs i` iff `b < xs k (some i)` for some
`k ∈ media`. -/
theorem lt_reactionMaxFlux_iff {media : Finset κ} (h : media.Nonempty)
    (xs : κ → Option R → ℝ) (i : R) {b : ℝ} :
    b < reactionMaxFlux media xs i ↔ ∃ k ∈ media, b < xs k (some i) := by
  constructor
  · intro hlt
    rw [reactionMaxFlux_of_nonempty h] at hlt
    have hmem := Finset.max'_mem (media.image fun k ↦ xs k (some i)) (h.image _)
    rcases Finset.mem_image.mp hmem with ⟨k, hk, hkeq⟩
    exact ⟨k, hk, hkeq ▸ hlt⟩
  · rintro ⟨k, hk, hlt⟩
    exact lt_of_lt_of_le hlt (le_reactionMaxFlux hk xs i)

/-- For arbitrary `media`, `0 < reactionMaxFlux media xs i` iff `0 < xs k (some i)` for some
`k ∈ media`. -/
theorem reactionMaxFlux_pos_iff (media : Finset κ) (xs : κ → Option R → ℝ) (i : R) :
    0 < reactionMaxFlux media xs i ↔ ∃ k ∈ media, 0 < xs k (some i) := by
  rcases media.eq_empty_or_nonempty with rfl | hne
  · simp
  · exact lt_reactionMaxFlux_iff hne xs i

/-- If all fluxes `xs k (some i)` across `media` are nonnegative, then `0 ≤ reactionMaxFlux`. -/
theorem reactionMaxFlux_nonneg_of_nonneg {media : Finset κ} {xs : κ → Option R → ℝ} {i : R}
    (h : ∀ k ∈ media, 0 ≤ xs k (some i)) :
    0 ≤ reactionMaxFlux media xs i := by
  rcases media.eq_empty_or_nonempty with rfl | ⟨k, hk⟩
  · simp
  · exact (h k hk).trans (le_reactionMaxFlux hk xs i)

section FintypeR
variable [Fintype R]

/-- Finset of metabolic reactions whose maximum flux across `media` is strictly positive. -/
noncomputable def usedReactions (media : Finset κ) (xs : κ → Option R → ℝ) : Finset R :=
  Finset.univ.filter fun i ↦ 0 < reactionMaxFlux media xs i

lemma usedReactions_def (media : Finset κ) (xs : κ → Option R → ℝ) :
    usedReactions media xs = Finset.univ.filter fun i ↦ 0 < reactionMaxFlux media xs i := rfl

@[simp, grind =] lemma mem_usedReactions_iff {media : Finset κ} {xs : κ → Option R → ℝ} {i : R} :
    i ∈ usedReactions media xs ↔ ∃ k ∈ media, 0 < xs k (some i) := by
  rw [usedReactions_def, Finset.mem_filter]
  simp [reactionMaxFlux_pos_iff]

/-- On an empty media set, no reactions are used. -/
theorem usedReactions_empty (xs : κ → Option R → ℝ) :
    usedReactions (∅ : Finset κ) xs = ∅ := by
  ext i; simp

/-- Under flux nonnegativity `0 ≤ xs k (some i)`, `i ∈ usedReactions` coincides with carrying
nonzero flux `xs k (some i) ≠ 0` in at least one medium. -/
theorem usedReactions_iff_exists_ne_zero {media : Finset κ} {xs : κ → Option R → ℝ} {i : R}
    (hnn : ∀ k ∈ media, 0 ≤ xs k (some i)) :
    i ∈ usedReactions media xs ↔ ∃ k ∈ media, xs k (some i) ≠ 0 := by
  rw [mem_usedReactions_iff]
  exact ⟨fun ⟨k, hk, hpos⟩ ↦ ⟨k, hk, hpos.ne'⟩,
    fun ⟨k, hk, hne⟩ ↦ ⟨k, hk, lt_of_le_of_ne (hnn k hk) hne.symm⟩⟩

/-- Unnormalized taxonomic cost `C_u(x) = \sum_{i \in \text{used}} RC_i`. -/
noncomputable def unnormCost (media : Finset κ) (rc : R → ℝ) (xs : κ → Option R → ℝ) : ℝ :=
  ∑ i ∈ usedReactions media xs, rc i

lemma unnormCost_def (media : Finset κ) (rc : R → ℝ) (xs : κ → Option R → ℝ) :
    unnormCost media rc xs = ∑ i ∈ usedReactions media xs, rc i := rfl

@[simp, grind =] lemma unnormCost_apply (media : Finset κ) (rc : R → ℝ)
    (xs : κ → Option R → ℝ) :
    unnormCost media rc xs = ∑ i ∈ usedReactions media xs, rc i := rfl

/-- On an empty media set, `unnormCost` vanishes. -/
theorem unnormCost_empty (rc : R → ℝ) (xs : κ → Option R → ℝ) :
    unnormCost (∅ : Finset κ) rc xs = 0 := by
  simp [usedReactions_empty]

/-- Unnormalized taxonomic cost is nonnegative whenever reaction costs `rc` are nonnegative. -/
theorem unnormCost_nonneg (media : Finset κ) {rc : R → ℝ} (hrc : ∀ i, 0 ≤ rc i)
    (xs : κ → Option R → ℝ) :
    0 ≤ unnormCost media rc xs := by
  rw [unnormCost_apply]
  exact Finset.sum_nonneg fun i _ ↦ hrc i

/-- Under nonnegative reaction costs, `unnormCost` is monotone with respect to `usedReactions`. -/
theorem unnormCost_mono_usedReactions {κ₁ κ₂ : Type*} {media₁ : Finset κ₁} {media₂ : Finset κ₂}
    {rc : R → ℝ} (hrc : ∀ i, 0 ≤ rc i) {xs₁ : κ₁ → Option R → ℝ} {xs₂ : κ₂ → Option R → ℝ}
    (hsub : usedReactions media₁ xs₁ ⊆ usedReactions media₂ xs₂) :
    unnormCost media₁ rc xs₁ ≤ unnormCost media₂ rc xs₂ := by
  rw [unnormCost_apply, unnormCost_apply]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hrc i

/-- Normalized taxonomic cost `C(x) = C_u(x) / C_0`, guarded to return `0` when `C_0 = 0`. -/
noncomputable def normCost (c0 : ℝ) (media : Finset κ) (rc : R → ℝ)
    (xs : κ → Option R → ℝ) : ℝ :=
  if c0 = 0 then 0 else unnormCost media rc xs / c0

lemma normCost_def (c0 : ℝ) (media : Finset κ) (rc : R → ℝ) (xs : κ → Option R → ℝ) :
    normCost c0 media rc xs = if c0 = 0 then 0 else unnormCost media rc xs / c0 := rfl

@[simp, grind =] lemma normCost_of_ne_zero {c0 : ℝ} (hc0 : c0 ≠ 0) (media : Finset κ)
    (rc : R → ℝ) (xs : κ → Option R → ℝ) :
    normCost c0 media rc xs = unnormCost media rc xs / c0 := by
  simp [normCost_def, hc0]

@[simp, grind =] lemma normCost_zero (media : Finset κ) (rc : R → ℝ) (xs : κ → Option R → ℝ) :
    normCost 0 media rc xs = 0 := by
  simp [normCost_def]

/-- When `c0 = 1`, `normCost` equals `unnormCost`. -/
theorem normCost_one (media : Finset κ) (rc : R → ℝ) (xs : κ → Option R → ℝ) :
    normCost 1 media rc xs = unnormCost media rc xs := by
  simp

/-- Normalized taxonomic cost is nonnegative whenever `0 ≤ c0` and `∀ i, 0 ≤ rc i`. -/
theorem normCost_nonneg {c0 : ℝ} (hc0 : 0 ≤ c0) (media : Finset κ) {rc : R → ℝ}
    (hrc : ∀ i, 0 ≤ rc i) (xs : κ → Option R → ℝ) :
    0 ≤ normCost c0 media rc xs := by
  rcases eq_or_ne c0 0 with rfl | hne
  · simp
  · rw [normCost_of_ne_zero hne]
    exact div_nonneg (unnormCost_nonneg media hrc xs) hc0

end FintypeR

/-- Without nonnegativity `0 ≤ x_r`, a literally pFBA-feasible flux vector on `futileCycleNet` and
`futileCycleMedium` can carry nonzero negative flux `xs k (some 0) = -1 ≠ 0` (with positive
taxonomic cost `taxCost 0 = 1`) while `0 ∉ usedReactions` and `unnormCost = 0`. -/
theorem exists_usedReactions_neg_flux_mismatch :
    ∃ (xs : Fin 1 → Option (Fin 2) → ℝ),
      (∀ k, IsPfbaLiteralFeasible futileCycleNet futileCycleMedium (xs k)) ∧
      (∀ k, xs k (some 0) = -1 ∧ xs k (some 0) ≠ 0) ∧
      futileCycleNet.taxCost 0 = 1 ∧
      (0 : Fin 2) ∉ usedReactions (Finset.univ : Finset (Fin 1)) xs ∧
      unnormCost (Finset.univ : Finset (Fin 1)) futileCycleNet.taxCost xs = 0 := by
  let x : Option (Fin 2) → ℝ := fun r ↦ match r with | none => 0 | some _ => -1
  let xs : Fin 1 → Option (Fin 2) → ℝ := fun _ ↦ x
  refine ⟨xs, fun _ ↦ ⟨fun j ↦ ?_, fun i ↦ ?_⟩, fun _ ↦ ⟨rfl, by norm_num⟩, rfl, ?_, ?_⟩
  · fin_cases j <;>
      simp only [stoichFluxSum_apply, Fintype.sum_option, Fin.sum_univ_two, futileCycleNet_stoich,
        futileCycleStoich_none, futileCycleStoich_zero, futileCycleStoich_one,
        futileCycleMedium_supply, futileCycleMedium_demand, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, xs, x] <;>
      constructor <;> norm_num
  · fin_cases i <;>
      simp only [futileCycleNet_upperBound, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, xs, x] <;>
      norm_num
  · simp only [mem_usedReactions_iff, xs, x, not_exists, not_and]
    intro _ _; norm_num
  · have hemp : usedReactions (Finset.univ : Finset (Fin 1)) xs = ∅ := by
      ext i
      simp only [mem_usedReactions_iff, Finset.notMem_empty, iff_false, not_exists, not_and,
        xs, x]
      intro _ _; norm_num
    rw [unnormCost_apply, hemp, Finset.sum_empty]

end CostObjective

/-! ### Growth match error (`GME(x)`) -/

section GrowthMatchError
variable {κ M R : Type*}

/-- Predicted growth predicate: biomass flux `x none` strictly exceeds `thresh`. -/
def IsPredGrowth (thresh : ℝ) (x : Option R → ℝ) : Prop := thresh < x none

lemma isPredGrowth_def (thresh : ℝ) (x : Option R → ℝ) :
    IsPredGrowth thresh x = (thresh < x none) := rfl

@[simp, grind =] lemma isPredGrowth_iff {thresh : ℝ} {x : Option R → ℝ} :
    IsPredGrowth thresh x ↔ thresh < x none := Iff.rfl

/-- Observed growth predicate: empirical `med.growthScore` strictly exceeds `obsThresh`. -/
def IsObsGrowth (obsThresh : ℝ) (med : MediumCondition M) : Prop := obsThresh < med.growthScore

lemma isObsGrowth_def (obsThresh : ℝ) (med : MediumCondition M) :
    IsObsGrowth obsThresh med = (obsThresh < med.growthScore) := rfl

@[simp, grind =] lemma isObsGrowth_iff {obsThresh : ℝ} {med : MediumCondition M} :
    IsObsGrowth obsThresh med ↔ obsThresh < med.growthScore := Iff.rfl

/-- Finset of media `k ∈ media` where predicted growth disagrees with observed growth. -/
noncomputable def growthMismatchMedia (cfg : MultiFacConfig) (media : Finset κ)
    (meds : κ → MediumCondition M) (xs : κ → Option R → ℝ) : Finset κ :=
  @Finset.filter κ
    (fun k ↦ ¬ (IsPredGrowth cfg.growthThresh (xs k) ↔ IsObsGrowth cfg.obsGrowthThresh (meds k)))
    (Classical.decPred _) media

lemma growthMismatchMedia_def (cfg : MultiFacConfig) (media : Finset κ)
    (meds : κ → MediumCondition M) (xs : κ → Option R → ℝ) :
    growthMismatchMedia cfg media meds xs =
      @Finset.filter κ
        (fun k ↦
          ¬ (IsPredGrowth cfg.growthThresh (xs k) ↔ IsObsGrowth cfg.obsGrowthThresh (meds k)))
        (Classical.decPred _) media := rfl

@[simp, grind =] lemma mem_growthMismatchMedia_iff {cfg : MultiFacConfig} {media : Finset κ}
    {meds : κ → MediumCondition M} {xs : κ → Option R → ℝ} {k : κ} :
    k ∈ growthMismatchMedia cfg media meds xs ↔
      k ∈ media ∧
        ¬ (IsPredGrowth cfg.growthThresh (xs k) ↔ IsObsGrowth cfg.obsGrowthThresh (meds k)) := by
  rw [growthMismatchMedia_def]
  exact @Finset.mem_filter κ _ (Classical.decPred _) media k

/-- Growth match error `GME(x)`: number of media in `media` with predicted/observed growth
mismatch. -/
noncomputable def growthMatchError (cfg : MultiFacConfig) (media : Finset κ)
    (meds : κ → MediumCondition M) (xs : κ → Option R → ℝ) : ℕ :=
  (growthMismatchMedia cfg media meds xs).card

lemma growthMatchError_def (cfg : MultiFacConfig) (media : Finset κ)
    (meds : κ → MediumCondition M) (xs : κ → Option R → ℝ) :
    growthMatchError cfg media meds xs = (growthMismatchMedia cfg media meds xs).card := rfl

@[simp, grind =] lemma growthMatchError_apply (cfg : MultiFacConfig) (media : Finset κ)
    (meds : κ → MediumCondition M) (xs : κ → Option R → ℝ) :
    growthMatchError cfg media meds xs = (growthMismatchMedia cfg media meds xs).card := rfl

/-- On an empty media set, `growthMatchError` is `0`. -/
theorem growthMatchError_empty (cfg : MultiFacConfig) (meds : κ → MediumCondition M)
    (xs : κ → Option R → ℝ) :
    growthMatchError cfg (∅ : Finset κ) meds xs = 0 := by
  rw [growthMatchError_apply, growthMismatchMedia_def, Finset.filter_empty, Finset.card_empty]

/-- `GME(x) ≤ |media|`. -/
theorem growthMatchError_le_card (cfg : MultiFacConfig) (media : Finset κ)
    (meds : κ → MediumCondition M) (xs : κ → Option R → ℝ) :
    growthMatchError cfg media meds xs ≤ media.card := by
  rw [growthMatchError_apply, growthMismatchMedia_def]
  exact @Finset.card_filter_le κ media _ (Classical.decPred _)

/-- `GME(x) = 0` if and only if predicted growth agrees with observed growth on every medium
`k ∈ media`. -/
theorem growthMatchError_eq_zero_iff {cfg : MultiFacConfig} {media : Finset κ}
    {meds : κ → MediumCondition M} {xs : κ → Option R → ℝ} :
    growthMatchError cfg media meds xs = 0 ↔
      ∀ k ∈ media, IsPredGrowth cfg.growthThresh (xs k) ↔
        IsObsGrowth cfg.obsGrowthThresh (meds k) := by
  rw [growthMatchError_apply, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  simp only [mem_growthMismatchMedia_iff, not_and, not_not]

end GrowthMatchError

/-! ### Kendall rank correlation `\tau(x)` and rank loss `\tau'(x)` -/

section KendallCorrelation
variable {κ M R : Type*}

/-- Empirical Kendall rank correlation `\tau` between `f` and `g` over `media`, using the
second-order concordance U-statistic normalization `(|media| * (|media| - 1))⁻¹`. -/
noncomputable def kendallTauOn (media : Finset κ) (f g : κ → ℝ) : ℝ :=
  ((media.card : ℝ) * ((media.card : ℝ) - 1))⁻¹ *
    ∑ p ∈ @Finset.filter (κ × κ) (fun p ↦ p.1 ≠ p.2) (Classical.decPred _) (media ×ˢ media),
      ProbabilityTheory.concordanceKernel (f p.1, g p.1) (f p.2, g p.2)

lemma kendallTauOn_def (media : Finset κ) (f g : κ → ℝ) :
    kendallTauOn media f g =
      ((media.card : ℝ) * ((media.card : ℝ) - 1))⁻¹ *
        ∑ p ∈ @Finset.filter (κ × κ) (fun p ↦ p.1 ≠ p.2) (Classical.decPred _) (media ×ˢ media),
          ProbabilityTheory.concordanceKernel (f p.1, g p.1) (f p.2, g p.2) := rfl

@[simp, grind =] lemma kendallTauOn_apply (media : Finset κ) (f g : κ → ℝ) :
    kendallTauOn media f g =
      ((media.card : ℝ) * ((media.card : ℝ) - 1))⁻¹ *
        ∑ p ∈ @Finset.filter (κ × κ) (fun p ↦ p.1 ≠ p.2) (Classical.decPred _) (media ×ˢ media),
          ProbabilityTheory.concordanceKernel (f p.1, g p.1) (f p.2, g p.2) := rfl

private lemma offDiagFilter_card {media : Finset κ} :
    ((@Finset.filter (κ × κ) (fun p ↦ p.1 ≠ p.2) (Classical.decPred _)
        (media ×ˢ media)).card : ℝ) =
      (media.card : ℝ) * ((media.card : ℝ) - 1) := by
  classical
  have hdiag : ((media ×ˢ media).filter fun p : κ × κ ↦ p.1 = p.2) =
      media.image fun k ↦ (k, k) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
    exact ⟨fun ⟨⟨ha, _⟩, hab⟩ ↦ ⟨a, ha, rfl, hab⟩,
      fun ⟨k, hk, h1, h2⟩ ↦ ⟨⟨h1 ▸ hk, h2 ▸ hk⟩, h1.symm.trans h2⟩⟩
  have hcardDiag : ((media ×ˢ media).filter fun p : κ × κ ↦ p.1 = p.2).card = media.card := by
    rw [hdiag, Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1]
  have htot := Finset.card_filter_add_card_filter_not (s := media ×ˢ media)
    (fun p : κ × κ ↦ p.1 ≠ p.2)
  have hfc : ((media ×ˢ media).filter fun p : κ × κ ↦ p.1 ≠ p.2) =
      @Finset.filter (κ × κ) (fun p ↦ p.1 ≠ p.2) (Classical.decPred _) (media ×ˢ media) :=
    (Finset.filter_congr_decidable (media ×ˢ media) _ (Classical.decPred _)).symm
  rw [hfc] at htot
  simp only [not_ne_iff, Finset.card_product] at htot
  rw [hcardDiag] at htot
  have hcast :
      ((@Finset.filter (κ × κ) (fun p ↦ p.1 ≠ p.2) (Classical.decPred _)
          (media ×ˢ media)).card : ℝ) + (media.card : ℝ) =
        (media.card : ℝ) * (media.card : ℝ) := by
    exact_mod_cast htot
  linarith

/-- When `media.card ≤ 1`, `kendallTauOn` vanishes. -/
theorem kendallTauOn_eq_zero_of_card_le_one {media : Finset κ} (hcard : media.card ≤ 1)
    (f g : κ → ℝ) :
    kendallTauOn media f g = 0 := by
  rw [kendallTauOn_apply]
  have hden : (media.card : ℝ) * ((media.card : ℝ) - 1) = 0 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h | h <;> simp [h]
  rw [hden, inv_zero, zero_mul]

/-- Direct bridge identifying `kendallTauOn Finset.univ f g` on `Fin n` with
`ProbabilityTheory.kendallUStat`. -/
theorem kendallTauOn_univ_fin_eq_kendallUStat {n : ℕ} (f g : Fin n → ℝ) :
    kendallTauOn (Finset.univ : Finset (Fin n)) f g =
      ProbabilityTheory.kendallUStat fun k ↦ (f k, g k) := by
  classical
  rw [kendallTauOn_apply, ProbabilityTheory.kendallUStat_def, Finset.card_univ, Fintype.card_fin]
  congr 2
  rw [Finset.univ_product_univ,
    Finset.filter_congr_decidable Finset.univ (fun p : Fin n × Fin n ↦ p.1 ≠ p.2)
      (Classical.decPred _)]

/-- Uniform unit-interval absolute bound `|kendallTauOn media f g| ≤ 1`. -/
theorem abs_kendallTauOn_le_one (media : Finset κ) (f g : κ → ℝ) :
    |kendallTauOn media f g| ≤ 1 := by
  by_cases hcard : media.card ≤ 1
  · rw [kendallTauOn_eq_zero_of_card_le_one hcard]; norm_num
  · have h2 : (2 : ℝ) ≤ (media.card : ℝ) := by
      have : 2 ≤ media.card := Nat.lt_of_not_ge hcard
      exact_mod_cast this
    have hden : 0 < (media.card : ℝ) * ((media.card : ℝ) - 1) := by nlinarith
    rw [kendallTauOn_apply, abs_mul, abs_of_pos (inv_pos.mpr hden)]
    calc
      ((media.card : ℝ) * ((media.card : ℝ) - 1))⁻¹ *
          |∑ p ∈ @Finset.filter (κ × κ) (fun p ↦ p.1 ≠ p.2) (Classical.decPred _)
              (media ×ˢ media),
            ProbabilityTheory.concordanceKernel (f p.1, g p.1) (f p.2, g p.2)|
        ≤ ((media.card : ℝ) * ((media.card : ℝ) - 1))⁻¹ *
            ∑ p ∈ @Finset.filter (κ × κ) (fun p ↦ p.1 ≠ p.2) (Classical.decPred _)
                (media ×ˢ media),
              |ProbabilityTheory.concordanceKernel (f p.1, g p.1) (f p.2, g p.2)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_pos.mpr hden).le
      _ ≤ ((media.card : ℝ) * ((media.card : ℝ) - 1))⁻¹ *
            ∑ _p ∈ @Finset.filter (κ × κ) (fun p ↦ p.1 ≠ p.2) (Classical.decPred _)
                (media ×ˢ media), (1 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun _ _ ↦ ProbabilityTheory.abs_concordanceKernel_le_one _ _)
            (inv_pos.mpr hden).le
      _ = ((media.card : ℝ) * ((media.card : ℝ) - 1))⁻¹ *
            ((media.card : ℝ) * ((media.card : ℝ) - 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, offDiagFilter_card]
      _ = 1 := inv_mul_cancel₀ hden.ne'

/-- `kendallTauOn media f g` lies in `[-1, 1]`. -/
theorem kendallTauOn_mem_Icc (media : Finset κ) (f g : κ → ℝ) :
    kendallTauOn media f g ∈ Set.Icc (-1 : ℝ) 1 :=
  abs_le.mp (abs_kendallTauOn_le_one media f g)

/-- On `media` with `2 ≤ media.card`, strict pairwise order preservation between `f` and `g`
yields `kendallTauOn media f g = 1`. -/
theorem kendallTauOn_eq_one_of_strictOrderPreserving {media : Finset κ} (hcard : 2 ≤ media.card)
    {f g : κ → ℝ} (hord : ∀ a ∈ media, ∀ b ∈ media, a ≠ b → 0 < (f a - f b) * (g a - g b)) :
    kendallTauOn media f g = 1 := by
  have h2 : (2 : ℝ) ≤ (media.card : ℝ) := by exact_mod_cast hcard
  have hden : 0 < (media.card : ℝ) * ((media.card : ℝ) - 1) := by nlinarith
  rw [kendallTauOn_apply]
  have hsum : (∑ p ∈ @Finset.filter (κ × κ) (fun p ↦ p.1 ≠ p.2) (Classical.decPred _)
        (media ×ˢ media),
      ProbabilityTheory.concordanceKernel (f p.1, g p.1) (f p.2, g p.2)) =
      (media.card : ℝ) * ((media.card : ℝ) - 1) := by
    have hterm : ∀ p ∈ @Finset.filter (κ × κ) (fun p ↦ p.1 ≠ p.2) (Classical.decPred _)
          (media ×ˢ media),
        ProbabilityTheory.concordanceKernel (f p.1, g p.1) (f p.2, g p.2) = 1 := by
      intro p hp
      rw [@Finset.mem_filter (κ × κ) _ (Classical.decPred _), Finset.mem_product] at hp
      rw [ProbabilityTheory.concordanceKernel_def,
        Real.sign_of_pos (hord p.1 hp.1.1 p.2 hp.1.2 hp.2)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, offDiagFilter_card]
  rw [hsum, inv_mul_cancel₀ hden.ne']

/-- Transformed Kendall rank loss `\tau'(x) = 1 - \tau(x)` comparing predicted biomass fluxes
`xs k none` with empirical growth scores `(meds k).growthScore`. -/
noncomputable def kendallLoss (media : Finset κ) (meds : κ → MediumCondition M)
    (xs : κ → Option R → ℝ) : ℝ :=
  1 - kendallTauOn media (fun k ↦ xs k none) (fun k ↦ (meds k).growthScore)

lemma kendallLoss_def (media : Finset κ) (meds : κ → MediumCondition M)
    (xs : κ → Option R → ℝ) :
    kendallLoss media meds xs =
      1 - kendallTauOn media (fun k ↦ xs k none) (fun k ↦ (meds k).growthScore) := rfl

@[simp, grind =] lemma kendallLoss_apply (media : Finset κ) (meds : κ → MediumCondition M)
    (xs : κ → Option R → ℝ) :
    kendallLoss media meds xs =
      1 - kendallTauOn media (fun k ↦ xs k none) (fun k ↦ (meds k).growthScore) := rfl

/-- `kendallLoss` always lies in `[0, 2]`. -/
theorem kendallLoss_mem_Icc (media : Finset κ) (meds : κ → MediumCondition M)
    (xs : κ → Option R → ℝ) :
    kendallLoss media meds xs ∈ Set.Icc (0 : ℝ) 2 := by
  have h := kendallTauOn_mem_Icc media (fun k ↦ xs k none) (fun k ↦ (meds k).growthScore)
  rw [Set.mem_Icc] at h ⊢
  rw [kendallLoss_apply]
  constructor <;> linarith

/-- `kendallLoss` is nonnegative. -/
theorem kendallLoss_nonneg (media : Finset κ) (meds : κ → MediumCondition M)
    (xs : κ → Option R → ℝ) :
    0 ≤ kendallLoss media meds xs :=
  (kendallLoss_mem_Icc media meds xs).1

/-- When `2 ≤ media.card` and predicted biomass strictly preserves the order of empirical
growth scores on distinct media, `kendallLoss` vanishes. -/
theorem kendallLoss_eq_zero_of_strictOrderPreserving {media : Finset κ} (hcard : 2 ≤ media.card)
    {meds : κ → MediumCondition M} {xs : κ → Option R → ℝ}
    (hord : ∀ a ∈ media, ∀ b ∈ media, a ≠ b →
      0 < (xs a none - xs b none) * ((meds a).growthScore - (meds b).growthScore)) :
    kendallLoss media meds xs = 0 := by
  rw [kendallLoss_apply, kendallTauOn_eq_one_of_strictOrderPreserving hcard hord, sub_self]

/-- Corollary: when `2 ≤ media.card`, growth scores on `media` are strictly separated, and
predicted biomass is strictly comonotone with `growthScore`, `kendallLoss` vanishes. -/
theorem kendallLoss_eq_zero_of_strictComonotone {media : Finset κ} (hcard : 2 ≤ media.card)
    {meds : κ → MediumCondition M} {xs : κ → Option R → ℝ}
    (hsep : ∀ a ∈ media, ∀ b ∈ media, a ≠ b → (meds a).growthScore ≠ (meds b).growthScore)
    (hmono : ∀ a ∈ media, ∀ b ∈ media,
      (meds a).growthScore < (meds b).growthScore → xs a none < xs b none) :
    kendallLoss media meds xs = 0 := by
  refine kendallLoss_eq_zero_of_strictOrderPreserving hcard fun a ha b hb hab ↦ ?_
  rcases lt_or_gt_of_ne (hsep a ha b hb hab) with hlt | hgt
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hmono a ha b hb hlt)) (sub_neg.mpr hlt)
  · exact mul_pos (sub_pos.mpr (hmono b hb a ha hgt)) (sub_pos.mpr hgt)

end KendallCorrelation

/-! ### Calibrated biomass targets, RMS error `E(x)`, and `MAPE` -/

section CalibratedErrorAndMape
variable {κ : Type*}

/-- Calibrated heuristic target biomass `\hat{x}_0^k = G^k \cdot (x_0^l / G^l)`, guarded to
return `0` when `refGrowth = 0`. -/
noncomputable def calibratedTargetFlux (refBiomass refGrowth g : ℝ) : ℝ :=
  if refGrowth = 0 then 0 else g * (refBiomass / refGrowth)

lemma calibratedTargetFlux_def (refBiomass refGrowth g : ℝ) :
    calibratedTargetFlux refBiomass refGrowth g =
      if refGrowth = 0 then 0 else g * (refBiomass / refGrowth) := rfl

@[simp, grind =] lemma calibratedTargetFlux_of_ne_zero {refBiomass refGrowth : ℝ}
    (hg : refGrowth ≠ 0) (g : ℝ) :
    calibratedTargetFlux refBiomass refGrowth g = g * (refBiomass / refGrowth) := by
  simp [calibratedTargetFlux_def, hg]

@[simp, grind =] lemma calibratedTargetFlux_zero (refBiomass g : ℝ) :
    calibratedTargetFlux refBiomass 0 g = 0 := by
  simp [calibratedTargetFlux_def]

/-- At the reference growth score `g = refGrowth ≠ 0`, `calibratedTargetFlux` recovers
`refBiomass`. -/
theorem calibratedTargetFlux_self (refBiomass : ℝ) {refGrowth : ℝ} (hg : refGrowth ≠ 0) :
    calibratedTargetFlux refBiomass refGrowth refGrowth = refBiomass := by
  rw [calibratedTargetFlux_of_ne_zero hg, mul_div_cancel₀ _ hg]

/-- `calibratedTargetFlux` is nonnegative when `refBiomass`, `refGrowth`, and `g` are
nonnegative. -/
theorem calibratedTargetFlux_nonneg {refBiomass refGrowth g : ℝ} (hb : 0 ≤ refBiomass)
    (hr : 0 ≤ refGrowth) (hg : 0 ≤ g) :
    0 ≤ calibratedTargetFlux refBiomass refGrowth g := by
  rcases eq_or_ne refGrowth 0 with rfl | hne
  · simp
  · rw [calibratedTargetFlux_of_ne_zero hne]
    exact mul_nonneg hg (div_nonneg hb hr)

/-- Root mean square biomass error `E(x)` between predicted and target biomass fluxes over
`media`. -/
noncomputable def rmsBiomassError (media : Finset κ) (target flux : κ → ℝ) : ℝ :=
  √((∑ k ∈ media, (flux k - target k) ^ 2) / (media.card : ℝ))

lemma rmsBiomassError_def (media : Finset κ) (target flux : κ → ℝ) :
    rmsBiomassError media target flux =
      √((∑ k ∈ media, (flux k - target k) ^ 2) / (media.card : ℝ)) := rfl

@[simp, grind =] lemma rmsBiomassError_apply (media : Finset κ) (target flux : κ → ℝ) :
    rmsBiomassError media target flux =
      √((∑ k ∈ media, (flux k - target k) ^ 2) / (media.card : ℝ)) := rfl

/-- On an empty media set, `rmsBiomassError` is `0`. -/
theorem rmsBiomassError_empty (target flux : κ → ℝ) :
    rmsBiomassError (∅ : Finset κ) target flux = 0 := by
  rw [rmsBiomassError_apply, Finset.sum_empty, zero_div, Real.sqrt_zero]

/-- `rmsBiomassError` is always nonnegative. -/
theorem rmsBiomassError_nonneg (media : Finset κ) (target flux : κ → ℝ) :
    0 ≤ rmsBiomassError media target flux := by
  rw [rmsBiomassError_apply]
  exact Real.sqrt_nonneg _

/-- Squared `rmsBiomassError` equals the mean squared residual over `media`. -/
theorem rmsBiomassError_sq (media : Finset κ) (target flux : κ → ℝ) :
    (rmsBiomassError media target flux) ^ 2 =
      (∑ k ∈ media, (flux k - target k) ^ 2) / (media.card : ℝ) := by
  rw [rmsBiomassError_apply, Real.sq_sqrt]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- On a nonempty media set, `rmsBiomassError` vanishes if and only if predicted flux matches
target flux on every `k ∈ media`. -/
theorem rmsBiomassError_zero_iff {media : Finset κ} (h : media.Nonempty) (target flux : κ → ℝ) :
    rmsBiomassError media target flux = 0 ↔ ∀ k ∈ media, flux k = target k := by
  have hsq : ∀ k ∈ media, 0 ≤ (flux k - target k) ^ 2 := fun _ _ ↦ sq_nonneg _
  have hnn : 0 ≤ (∑ k ∈ media, (flux k - target k) ^ 2) / (media.card : ℝ) :=
    div_nonneg (Finset.sum_nonneg hsq) (Nat.cast_nonneg _)
  have hpos : (0 : ℝ) < (media.card : ℝ) := Nat.cast_pos.mpr h.card_pos
  rw [rmsBiomassError_apply, Real.sqrt_eq_zero hnn, div_eq_zero_iff, or_iff_left hpos.ne',
    Finset.sum_eq_zero_iff_of_nonneg hsq]
  simp only [sq_eq_zero_iff, sub_eq_zero]

/-- Mean absolute percentage error (MAPE) over media with nonzero target flux `target k ≠ 0`,
guarded to return `0` when no medium in `media` has nonzero target flux. -/
noncomputable def mapeBiomassError (media : Finset κ) (target flux : κ → ℝ) : ℝ :=
  let nz := @Finset.filter κ (fun k ↦ target k ≠ 0) (Classical.decPred _) media
  if nz.card = 0 then 0
  else (∑ k ∈ nz, |flux k - target k| / |target k|) / (nz.card : ℝ)

lemma mapeBiomassError_def (media : Finset κ) (target flux : κ → ℝ) :
    mapeBiomassError media target flux =
      let nz := @Finset.filter κ (fun k ↦ target k ≠ 0) (Classical.decPred _) media
      if nz.card = 0 then 0
      else (∑ k ∈ nz, |flux k - target k| / |target k|) / (nz.card : ℝ) := rfl

/-- On an empty media set, `mapeBiomassError` is `0`. -/
theorem mapeBiomassError_empty (target flux : κ → ℝ) :
    mapeBiomassError (∅ : Finset κ) target flux = 0 := by
  classical
  simp [mapeBiomassError_def]

/-- `mapeBiomassError` is always nonnegative. -/
theorem mapeBiomassError_nonneg (media : Finset κ) (target flux : κ → ℝ) :
    0 ≤ mapeBiomassError media target flux := by
  rw [mapeBiomassError_def]
  dsimp only
  split_ifs
  · exact le_rfl
  · exact div_nonneg (Finset.sum_nonneg fun k _ ↦ div_nonneg (abs_nonneg _) (abs_nonneg _))
      (Nat.cast_nonneg _)

/-- `mapeBiomassError` vanishes if and only if `flux k = target k` on every medium `k ∈ media`
having `target k ≠ 0`. -/
theorem mapeBiomassError_zero_iff (media : Finset κ) (target flux : κ → ℝ) :
    mapeBiomassError media target flux = 0 ↔
      ∀ k ∈ media, target k ≠ 0 → flux k = target k := by
  rw [mapeBiomassError_def]
  dsimp only
  set nz := @Finset.filter κ (fun k ↦ target k ≠ 0) (Classical.decPred _) media
  by_cases hcard : nz.card = 0
  · simp only [hcard, ↓reduceIte, true_iff]
    intro k hk htarg
    have hmem : k ∈ nz := (@Finset.mem_filter κ _ (Classical.decPred _) media k).mpr ⟨hk, htarg⟩
    rw [Finset.card_eq_zero.mp hcard] at hmem
    exact absurd hmem (Finset.notMem_empty k)
  · have hpos : (0 : ℝ) < (nz.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    have hnn : ∀ k ∈ nz, 0 ≤ |flux k - target k| / |target k| := fun k _ ↦
      div_nonneg (abs_nonneg _) (abs_nonneg _)
    simp only [hcard, ↓reduceIte, div_eq_zero_iff, or_iff_left hpos.ne',
      Finset.sum_eq_zero_iff_of_nonneg hnn]
    constructor
    · intro hz k hk htarg
      have hdiv := hz k ((@Finset.mem_filter κ _ (Classical.decPred _) media k).mpr ⟨hk, htarg⟩)
      rcases hdiv with hnum | hden
      · rwa [abs_eq_zero, sub_eq_zero] at hnum
      · rw [abs_eq_zero] at hden
        exact absurd hden htarg
    · intro heq k hk
      rw [@Finset.mem_filter κ _ (Classical.decPred _) media k] at hk
      simp [heq k hk.1 hk.2]

/-- When every medium in `media` has nonzero target flux, `mapeBiomassError = 0` iff
`flux k = target k` for all `k ∈ media`. -/
theorem mapeBiomassError_eq_zero_iff_of_ne_zero {media : Finset κ} {target flux : κ → ℝ}
    (htarg : ∀ k ∈ media, target k ≠ 0) :
    mapeBiomassError media target flux = 0 ↔ ∀ k ∈ media, flux k = target k := by
  rw [mapeBiomassError_zero_iff]
  exact ⟨fun h k hk ↦ h k hk (htarg k hk), fun h k hk _ ↦ h k hk⟩

end CalibratedErrorAndMape

/-! ### Combined outer objective, Pareto efficiency, and archive dynamics -/

section OuterObjectiveAndPareto
variable {κ M R : Type*}

/-- Four-component outer-level objective vector
`![C(x), GME(x), \tau'(x), E(x)] : Fin 4 → ℝ`. -/
noncomputable def multiFacObjectiveVec [Fintype R] (cfg : MultiFacConfig)
    (c0 refBiomass refGrowth : ℝ) (net : MetabolicNetwork M R) (media : Finset κ)
    (meds : κ → MediumCondition M) (xs : κ → Option R → ℝ) : Fin 4 → ℝ :=
  ![normCost c0 media net.taxCost xs,
    (growthMatchError cfg media meds xs : ℝ),
    kendallLoss media meds xs,
    rmsBiomassError media
      (fun k ↦ calibratedTargetFlux refBiomass refGrowth (meds k).growthScore)
      (fun k ↦ xs k none)]

lemma multiFacObjectiveVec_def [Fintype R] (cfg : MultiFacConfig)
    (c0 refBiomass refGrowth : ℝ) (net : MetabolicNetwork M R) (media : Finset κ)
    (meds : κ → MediumCondition M) (xs : κ → Option R → ℝ) :
    multiFacObjectiveVec cfg c0 refBiomass refGrowth net media meds xs =
      ![normCost c0 media net.taxCost xs,
        (growthMatchError cfg media meds xs : ℝ),
        kendallLoss media meds xs,
        rmsBiomassError media
          (fun k ↦ calibratedTargetFlux refBiomass refGrowth (meds k).growthScore)
          (fun k ↦ xs k none)] := rfl

lemma multiFacObjectiveVec_apply [Fintype R] (cfg : MultiFacConfig)
    (c0 refBiomass refGrowth : ℝ) (net : MetabolicNetwork M R) (media : Finset κ)
    (meds : κ → MediumCondition M) (xs : κ → Option R → ℝ) (i : Fin 4) :
    multiFacObjectiveVec cfg c0 refBiomass refGrowth net media meds xs i =
      ![normCost c0 media net.taxCost xs,
        (growthMatchError cfg media meds xs : ℝ),
        kendallLoss media meds xs,
        rmsBiomassError media
          (fun k ↦ calibratedTargetFlux refBiomass refGrowth (meds k).growthScore)
          (fun k ↦ xs k none)] i := rfl

section
variable [Fintype R] (cfg : MultiFacConfig) (c0 refBiomass refGrowth : ℝ)
  (net : MetabolicNetwork M R) (media : Finset κ) (meds : κ → MediumCondition M)
  (xs : κ → Option R → ℝ)
@[simp, grind =] lemma multiFacObjectiveVec_zero :
    multiFacObjectiveVec cfg c0 refBiomass refGrowth net media meds xs 0 =
      normCost c0 media net.taxCost xs := rfl
@[simp, grind =] lemma multiFacObjectiveVec_one :
    multiFacObjectiveVec cfg c0 refBiomass refGrowth net media meds xs 1 =
      (growthMatchError cfg media meds xs : ℝ) := rfl
@[simp, grind =] lemma multiFacObjectiveVec_two :
    multiFacObjectiveVec cfg c0 refBiomass refGrowth net media meds xs 2 =
      kendallLoss media meds xs := rfl
@[simp, grind =] lemma multiFacObjectiveVec_three :
    multiFacObjectiveVec cfg c0 refBiomass refGrowth net media meds xs 3 =
      rmsBiomassError media
        (fun k ↦ calibratedTargetFlux refBiomass refGrowth (meds k).growthScore)
        (fun k ↦ xs k none) := rfl
end

/-- Four-component weight vector `![\beta_C, \beta_{GME}, \beta_\tau, \beta_E]` extracted from
`MultiFacConfig`. -/
def configWeights (cfg : MultiFacConfig) : Fin 4 → ℝ :=
  ![cfg.betaC, cfg.betaGME, cfg.betaTau, cfg.betaE]

lemma configWeights_def (cfg : MultiFacConfig) :
    configWeights cfg = ![cfg.betaC, cfg.betaGME, cfg.betaTau, cfg.betaE] := rfl

lemma configWeights_apply (cfg : MultiFacConfig) (i : Fin 4) :
    configWeights cfg i = ![cfg.betaC, cfg.betaGME, cfg.betaTau, cfg.betaE] i := rfl

@[simp, grind =] lemma configWeights_zero (cfg : MultiFacConfig) :
    configWeights cfg 0 = cfg.betaC := rfl
@[simp, grind =] lemma configWeights_one (cfg : MultiFacConfig) :
    configWeights cfg 1 = cfg.betaGME := rfl
@[simp, grind =] lemma configWeights_two (cfg : MultiFacConfig) :
    configWeights cfg 2 = cfg.betaTau := rfl
@[simp, grind =] lemma configWeights_three (cfg : MultiFacConfig) :
    configWeights cfg 3 = cfg.betaE := rfl

/-- Weighted outer-level objective `\mathrm{Obj}(x)` defined as
`Multiobjective.weightedObj (configWeights cfg) (multiFacObjectiveVec ...) xs`. -/
noncomputable def outerObj [Fintype R] (cfg : MultiFacConfig)
    (c0 refBiomass refGrowth : ℝ) (net : MetabolicNetwork M R) (media : Finset κ)
    (meds : κ → MediumCondition M) (xs : κ → Option R → ℝ) : ℝ :=
  Multiobjective.weightedObj (configWeights cfg)
    (multiFacObjectiveVec cfg c0 refBiomass refGrowth net media meds) xs

lemma outerObj_def [Fintype R] (cfg : MultiFacConfig)
    (c0 refBiomass refGrowth : ℝ) (net : MetabolicNetwork M R) (media : Finset κ)
    (meds : κ → MediumCondition M) (xs : κ → Option R → ℝ) :
    outerObj cfg c0 refBiomass refGrowth net media meds xs =
      Multiobjective.weightedObj (configWeights cfg)
        (multiFacObjectiveVec cfg c0 refBiomass refGrowth net media meds) xs := rfl

@[simp, grind =] lemma outerObj_apply [Fintype R] (cfg : MultiFacConfig)
    (c0 refBiomass refGrowth : ℝ) (net : MetabolicNetwork M R) (media : Finset κ)
    (meds : κ → MediumCondition M) (xs : κ → Option R → ℝ) :
    outerObj cfg c0 refBiomass refGrowth net media meds xs =
      Multiobjective.weightedObj (configWeights cfg)
        (multiFacObjectiveVec cfg c0 refBiomass refGrowth net media meds) xs := rfl

/-- Exact 4-term expansion of `outerObj`. -/
theorem outerObj_eq [Fintype R] (cfg : MultiFacConfig)
    (c0 refBiomass refGrowth : ℝ) (net : MetabolicNetwork M R) (media : Finset κ)
    (meds : κ → MediumCondition M) (xs : κ → Option R → ℝ) :
    outerObj cfg c0 refBiomass refGrowth net media meds xs =
      cfg.betaC * normCost c0 media net.taxCost xs +
        cfg.betaGME * (growthMatchError cfg media meds xs : ℝ) +
        cfg.betaTau * kendallLoss media meds xs +
        cfg.betaE * rmsBiomassError media
          (fun k ↦ calibratedTargetFlux refBiomass refGrowth (meds k).growthScore)
          (fun k ↦ xs k none) := by
  rw [outerObj_apply, Multiobjective.weightedObj_apply, Fin.sum_univ_four]
  simp only [configWeights_zero, configWeights_one, configWeights_two, configWeights_three,
    multiFacObjectiveVec_zero, multiFacObjectiveVec_one, multiFacObjectiveVec_two,
    multiFacObjectiveVec_three]

/-- Whenever all four weights `\beta_C, \beta_{GME}, \beta_\tau, \beta_E` are strictly positive,
any minimizer of `outerObj` over `S` is Pareto efficient for `multiFacObjectiveVec`. -/
theorem outerObj_min_isEfficient [Fintype R] {cfg : MultiFacConfig}
    (hC : 0 < cfg.betaC) (hGME : 0 < cfg.betaGME) (hTau : 0 < cfg.betaTau) (hE : 0 < cfg.betaE)
    (c0 refBiomass refGrowth : ℝ) (net : MetabolicNetwork M R) (media : Finset κ)
    (meds : κ → MediumCondition M) {S : Set (κ → Option R → ℝ)} {xsStar : κ → Option R → ℝ}
    (hmem : xsStar ∈ S)
    (hmin : IsMinOn (outerObj cfg c0 refBiomass refGrowth net media meds) S xsStar) :
    Multiobjective.IsEfficient S
      (multiFacObjectiveVec cfg c0 refBiomass refGrowth net media meds) xsStar := by
  have hw : ∀ i : Fin 4, 0 < configWeights cfg i := fun i ↦ by fin_cases i <;> simpa
  have hmin' : IsMinOn (Multiobjective.weightedObj (configWeights cfg)
      (multiFacObjectiveVec cfg c0 refBiomass refGrowth net media meds)) S xsStar := by
    simpa [isMinOn_iff, outerObj_apply] using hmin
  exact Multiobjective.isEfficient_of_isMinOn_weightedObj hmem hw hmin'

/-- Any minimizer of `outerObj` under `costErrorConfig` (`\beta_C = 100, \beta_E = 1`) is Pareto
efficient. -/
theorem costErrorConfig_min_isEfficient [Fintype R]
    (c0 refBiomass refGrowth : ℝ) (net : MetabolicNetwork M R) (media : Finset κ)
    (meds : κ → MediumCondition M) {S : Set (κ → Option R → ℝ)} {xsStar : κ → Option R → ℝ}
    (hmem : xsStar ∈ S)
    (hmin : IsMinOn (outerObj costErrorConfig c0 refBiomass refGrowth net media meds) S xsStar) :
    Multiobjective.IsEfficient S
      (multiFacObjectiveVec costErrorConfig c0 refBiomass refGrowth net media meds) xsStar :=
  outerObj_min_isEfficient costErrorConfig_beta_pos.1 costErrorConfig_beta_pos.2.1
    costErrorConfig_beta_pos.2.2.1 costErrorConfig_beta_pos.2.2.2
    c0 refBiomass refGrowth net media meds hmem hmin

/-- Any minimizer of `outerObj` under `errorCostConfig` (`\beta_C = 1, \beta_E = 100`) is Pareto
efficient. -/
theorem errorCostConfig_min_isEfficient [Fintype R]
    (c0 refBiomass refGrowth : ℝ) (net : MetabolicNetwork M R) (media : Finset κ)
    (meds : κ → MediumCondition M) {S : Set (κ → Option R → ℝ)} {xsStar : κ → Option R → ℝ}
    (hmem : xsStar ∈ S)
    (hmin : IsMinOn (outerObj errorCostConfig c0 refBiomass refGrowth net media meds) S xsStar) :
    Multiobjective.IsEfficient S
      (multiFacObjectiveVec errorCostConfig c0 refBiomass refGrowth net media meds) xsStar :=
  outerObj_min_isEfficient errorCostConfig_beta_pos.1 errorCostConfig_beta_pos.2.1
    errorCostConfig_beta_pos.2.2.1 errorCostConfig_beta_pos.2.2.2
    c0 refBiomass refGrowth net media meds hmem hmin

/-- Any minimizer of `outerObj` under `costPlusErrorConfig` (`\beta_C = 1, \beta_E = 1`) is Pareto
efficient. -/
theorem costPlusErrorConfig_min_isEfficient [Fintype R]
    (c0 refBiomass refGrowth : ℝ) (net : MetabolicNetwork M R) (media : Finset κ)
    (meds : κ → MediumCondition M) {S : Set (κ → Option R → ℝ)} {xsStar : κ → Option R → ℝ}
    (hmem : xsStar ∈ S)
    (hmin :
      IsMinOn (outerObj costPlusErrorConfig c0 refBiomass refGrowth net media meds) S xsStar) :
    Multiobjective.IsEfficient S
      (multiFacObjectiveVec costPlusErrorConfig c0 refBiomass refGrowth net media meds) xsStar :=
  outerObj_min_isEfficient costPlusErrorConfig_beta_pos.1 costPlusErrorConfig_beta_pos.2.1
    costPlusErrorConfig_beta_pos.2.2.1 costPlusErrorConfig_beta_pos.2.2.2
    c0 refBiomass refGrowth net media meds hmem hmin

/-- Positive baseline cost scaling (`0 < c0` vs. `c0' = 1`) preserves Pareto efficiency of
`multiFacObjectiveVec`. -/
theorem isEfficient_comp_normCost_rescale [Fintype R] (cfg : MultiFacConfig) {c0 : ℝ}
    (hc0 : 0 < c0) (refBiomass refGrowth : ℝ) (net : MetabolicNetwork M R) (media : Finset κ)
    (meds : κ → MediumCondition M) (S : Set (κ → Option R → ℝ)) (xsStar : κ → Option R → ℝ) :
    Multiobjective.IsEfficient S
        (multiFacObjectiveVec cfg c0 refBiomass refGrowth net media meds) xsStar ↔
      Multiobjective.IsEfficient S
        (multiFacObjectiveVec cfg 1 refBiomass refGrowth net media meds) xsStar := by
  have hscale : ∀ xs i,
      multiFacObjectiveVec cfg c0 refBiomass refGrowth net media meds xs i =
        (if i = 0 then c0⁻¹ else 1) *
          multiFacObjectiveVec cfg 1 refBiomass refGrowth net media meds xs i := by
    intro xs i
    fin_cases i
    · simp [normCost_of_ne_zero hc0.ne', div_eq_mul_inv, mul_comm]
    · simp
    · simp
    · simp
  have hwPos : ∀ i : Fin 4, (0 : ℝ) < if i = 0 then c0⁻¹ else 1 := fun i ↦ by
    fin_cases i <;> simp [hc0]
  simp only [Multiobjective.isEfficient_iff_forall_lt]
  refine and_congr Iff.rfl (forall₂_congr fun xs _ ↦ ?_)
  have hle : (∀ i, multiFacObjectiveVec cfg c0 refBiomass refGrowth net media meds xs i ≤
        multiFacObjectiveVec cfg c0 refBiomass refGrowth net media meds xsStar i) ↔
      (∀ i, multiFacObjectiveVec cfg 1 refBiomass refGrowth net media meds xs i ≤
        multiFacObjectiveVec cfg 1 refBiomass refGrowth net media meds xsStar i) :=
    forall_congr' fun i ↦ by
      rw [hscale xs i, hscale xsStar i, mul_le_mul_iff_right₀ (hwPos i)]
  have hlt : ∀ i, (multiFacObjectiveVec cfg c0 refBiomass refGrowth net media meds xs i <
        multiFacObjectiveVec cfg c0 refBiomass refGrowth net media meds xsStar i) ↔
      (multiFacObjectiveVec cfg 1 refBiomass refGrowth net media meds xs i <
        multiFacObjectiveVec cfg 1 refBiomass refGrowth net media meds xsStar i) := fun i ↦ by
    rw [hscale xs i, hscale xsStar i, mul_lt_mul_iff_right₀ (hwPos i)]
  exact ⟨fun h h1 i hlt1 ↦ h (hle.mpr h1) i ((hlt i).mpr hlt1),
    fun h hc i hltc ↦ h (hle.mp hc) i ((hlt i).mp hltc)⟩

private def tieStoich (j : Fin 2) (r : Option (Fin 2)) : ℝ :=
  match r, j with
  | none, 0 => 0 | none, 1 => -1
  | some _, 0 => -1 | some _, 1 => 1

private def tieNet : MetabolicNetwork (Fin 2) (Fin 2) :=
  ⟨tieStoich, ![1, 1], ![1, 10], fun _ ↦ False⟩

private def tieMed : MediumCondition (Fin 2) :=
  ⟨![1, 0], ![0, 0], 1, 2⟩

private def tieX (r₀ : Fin 2) : Option (Fin 2) → ℝ
  | none => 1
  | some i => if i = r₀ then 1 else 0

private lemma tieNet_stoichFluxSum0 (z : Option (Fin 2) → ℝ) :
    stoichFluxSum tieNet z 0 = -(z (some 0) + z (some 1)) := by
  rw [stoichFluxSum_apply, Fintype.sum_option, Fin.sum_univ_two]
  change 0 * z none + (-1 * z (some 0) + -1 * z (some 1)) = _
  ring

private lemma tieNet_stoichFluxSum1 (z : Option (Fin 2) → ℝ) :
    stoichFluxSum tieNet z 1 = z (some 0) + z (some 1) - z none := by
  rw [stoichFluxSum_apply, Fintype.sum_option, Fin.sum_univ_two]
  change -1 * z none + (1 * z (some 0) + 1 * z (some 1)) = _
  ring

private lemma tieNet_feasible {x : Option (Fin 2) → ℝ} (hx : IsPfbaFeasible tieNet tieMed x) :
    x none = x (some 0) + x (some 1) ∧ x (some 0) + x (some 1) ≤ 1 := by
  have hS0 := hx.neg_supply_le 0
  have hS1 := hx.neg_supply_le 1
  have hD1 := hx.le_demand 1
  rw [tieNet_stoichFluxSum0] at hS0
  rw [tieNet_stoichFluxSum1] at hS1 hD1
  have hsup0 : tieMed.supply 0 = 1 := rfl
  have hsup1 : tieMed.supply 1 = 0 := rfl
  have hdem1 : tieMed.demand 1 = 0 := rfl
  rw [hsup0] at hS0; rw [hsup1] at hS1; rw [hdem1] at hD1
  exact ⟨by linarith, by linarith⟩

private lemma tieNet_mk_optimal (r₀ : Fin 2) :
    IsCostPfbaOptimal tieNet tieMed (fun _ ↦ 1) tieMed.tradeoffAlpha (tieX r₀) := by
  have hsumx : tieX r₀ (some 0) + tieX r₀ (some 1) = 1 := by fin_cases r₀ <;> norm_num [tieX]
  refine isCostPfbaOptimal_iff.mpr ⟨⟨⟨fun j ↦ ?_, fun i ↦ ?_⟩, fun r ↦ ?_⟩, fun z hz ↦ ?_⟩
  · fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one]
    · rw [tieNet_stoichFluxSum0, hsumx]
      change -(1 : ℝ) ≤ -1 ∧ (-1 : ℝ) ≤ 0; norm_num
    · rw [tieNet_stoichFluxSum1, hsumx]
      have hxnone : tieX r₀ none = 1 := rfl
      rw [hxnone, sub_self]
      change -(0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0; norm_num
  · fin_cases i <;> fin_cases r₀ <;> change _ ≤ (1 : ℝ) <;> norm_num [tieX]
  · rcases r with _ | i
    · change (0 : ℝ) ≤ 1; norm_num
    · fin_cases i <;> fin_cases r₀ <;> norm_num [tieX]
  · obtain ⟨hbio, hcap⟩ := tieNet_feasible hz
    rw [costPfbaObj_apply, costPfbaObj_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    have ha : tieMed.tradeoffAlpha = 2 := rfl
    have hxnone : tieX r₀ none = 1 := rfl
    rw [ha, hxnone, hbio]
    simp only [one_mul]
    linarith [hsumx, hcap]

/-- Concrete 2-reaction network (`R0, R1 : A → B`, `taxCost = ![1, 10]`) showing that two distinct
uniform-cost (`c ≡ 1`) inner pFBA-optimal solutions can have identical inner objective value and
biomass yet strictly different `normCost` and strictly different `outerObj`. -/
theorem exists_innerPfbaTie_different_outerObj :
    ∃ (net : MetabolicNetwork (Fin 2) (Fin 2)) (med : MediumCondition (Fin 2))
      (xs₁ xs₂ : Fin 1 → Option (Fin 2) → ℝ),
      net.taxCost = ![1, 10] ∧ xs₁ ≠ xs₂ ∧
      (∀ k, IsCostPfbaOptimal net med (fun _ ↦ 1) med.tradeoffAlpha (xs₁ k)) ∧
      (∀ k, IsCostPfbaOptimal net med (fun _ ↦ 1) med.tradeoffAlpha (xs₂ k)) ∧
      (∀ k, costPfbaObj (fun _ ↦ 1) med.tradeoffAlpha (xs₁ k) =
        costPfbaObj (fun _ ↦ 1) med.tradeoffAlpha (xs₂ k)) ∧
      (∀ k, xs₁ k none = xs₂ k none) ∧
      normCost 1 (Finset.univ : Finset (Fin 1)) net.taxCost xs₁ <
        normCost 1 (Finset.univ : Finset (Fin 1)) net.taxCost xs₂ ∧
      outerObj costPlusErrorConfig 1 1 1 net (Finset.univ : Finset (Fin 1)) (fun _ ↦ med) xs₁ <
        outerObj costPlusErrorConfig 1 1 1 net (Finset.univ : Finset (Fin 1)) (fun _ ↦ med)
          xs₂ := by
  let xs₁ : Fin 1 → Option (Fin 2) → ℝ := fun _ ↦ tieX 0
  let xs₂ : Fin 1 → Option (Fin 2) → ℝ := fun _ ↦ tieX 1
  have hne : xs₁ ≠ xs₂ := fun h ↦ by
    have h0 := congrArg (fun f ↦ f 0 (some 0)) h
    norm_num [xs₁, xs₂, tieX] at h0
  have hcost1 : normCost 1 (Finset.univ : Finset (Fin 1)) tieNet.taxCost xs₁ = 1 := by
    have hu : usedReactions (Finset.univ : Finset (Fin 1)) xs₁ = {0} := by
      ext i; fin_cases i <;> simp [mem_usedReactions_iff, xs₁, tieX]
    rw [normCost_one, unnormCost_apply, hu, Finset.sum_singleton]; rfl
  have hcost2 : normCost 1 (Finset.univ : Finset (Fin 1)) tieNet.taxCost xs₂ = 10 := by
    have hu : usedReactions (Finset.univ : Finset (Fin 1)) xs₂ = {1} := by
      ext i; fin_cases i <;> simp [mem_usedReactions_iff, xs₂, tieX]
    rw [normCost_one, unnormCost_apply, hu, Finset.sum_singleton]; rfl
  have hobj : ∀ r₀ : Fin 2, costPfbaObj (fun _ ↦ 1) tieMed.tradeoffAlpha (tieX r₀) = -1 :=
    fun r₀ ↦ by
      rw [costPfbaObj_apply, Fin.sum_univ_two]
      have ha : tieMed.tradeoffAlpha = 2 := rfl
      rw [ha]
      fin_cases r₀ <;> norm_num [tieX]
  have hbio : ∀ k : Fin 1, xs₁ k none = xs₂ k none := fun _ ↦ rfl
  have houter : outerObj costPlusErrorConfig 1 1 1 tieNet (Finset.univ : Finset (Fin 1))
      (fun _ ↦ tieMed) xs₁ <
      outerObj costPlusErrorConfig 1 1 1 tieNet (Finset.univ : Finset (Fin 1))
      (fun _ ↦ tieMed) xs₂ := by
    rw [outerObj_eq, outerObj_eq, hcost1, hcost2]
    have hgme : growthMatchError costPlusErrorConfig (Finset.univ : Finset (Fin 1))
        (fun _ ↦ tieMed) xs₁ =
        growthMatchError costPlusErrorConfig (Finset.univ : Finset (Fin 1))
        (fun _ ↦ tieMed) xs₂ := by
      simp only [growthMatchError_apply, growthMismatchMedia_def, isPredGrowth_iff]
      congr 2
    have htau : kendallLoss (Finset.univ : Finset (Fin 1)) (fun _ ↦ tieMed) xs₁ =
        kendallLoss (Finset.univ : Finset (Fin 1)) (fun _ ↦ tieMed) xs₂ := by
      simp only [kendallLoss_apply, hbio]
    have hrms : rmsBiomassError (Finset.univ : Finset (Fin 1))
          (fun _ ↦ calibratedTargetFlux 1 1 tieMed.growthScore) (fun k ↦ xs₁ k none) =
        rmsBiomassError (Finset.univ : Finset (Fin 1))
          (fun _ ↦ calibratedTargetFlux 1 1 tieMed.growthScore) (fun k ↦ xs₂ k none) := by
      simp only [rmsBiomassError_apply, hbio]
    rw [hgme, htau, hrms]
    simp only [costPlusErrorConfig_eq, mkMultiFacConfig_betaC]
    linarith
  exact ⟨tieNet, tieMed, xs₁, xs₂, rfl, hne, fun _ ↦ tieNet_mk_optimal 0,
    fun _ ↦ tieNet_mk_optimal 1, fun _ ↦ (hobj 0).trans (hobj 1).symm, hbio,
    by linarith [hcost1, hcost2], houter⟩

/-- A finite archive `A` is a valid Pareto archive for `J` when every member `u ∈ A` is
Pareto efficient on `A`. -/
def IsParetoArchive {U : Type*} (A : Finset U) (J : U → Fin 4 → ℝ) : Prop :=
  ∀ u ∈ A, Multiobjective.IsEfficient (A : Set U) J u

lemma isParetoArchive_def {U : Type*} (A : Finset U) (J : U → Fin 4 → ℝ) :
    IsParetoArchive A J = (∀ u ∈ A, Multiobjective.IsEfficient (A : Set U) J u) := rfl

@[simp, grind =] lemma isParetoArchive_iff {U : Type*} {A : Finset U} {J : U → Fin 4 → ℝ} :
    IsParetoArchive A J ↔ ∀ u ∈ A, Multiobjective.IsEfficient (A : Set U) J u := Iff.rfl

/-- Standard non-dominance Pareto archive insertion: if some `a ∈ A` strictly Pareto-dominates `u`
(`J a < J u`), keep `A`; otherwise insert `u` and remove any archive members strictly dominated
by `u`. -/
noncomputable def paretoArchiveInsert {U : Type*} [DecidableEq U]
    (J : U → Fin 4 → ℝ) (A : Finset U) (u : U) : Finset U :=
  @ite _ (∃ a ∈ A, J a < J u) (Classical.propDecidable _) A
    (insert u (@Finset.filter U (fun a ↦ ¬ J u < J a) (Classical.decPred _) A))

lemma paretoArchiveInsert_def {U : Type*} [DecidableEq U]
    (J : U → Fin 4 → ℝ) (A : Finset U) (u : U) :
    paretoArchiveInsert J A u =
      @ite _ (∃ a ∈ A, J a < J u) (Classical.propDecidable _) A
        (insert u (@Finset.filter U (fun a ↦ ¬ J u < J a) (Classical.decPred _) A)) := rfl

/-- When some `a ∈ A` strictly Pareto-dominates `u`, `paretoArchiveInsert` returns `A`
unchanged. -/
theorem paretoArchiveInsert_of_dominated {U : Type*} [DecidableEq U]
    {J : U → Fin 4 → ℝ} {A : Finset U} {u : U} (h : ∃ a ∈ A, J a < J u) :
    paretoArchiveInsert J A u = A := by
  simp only [paretoArchiveInsert_def, h, ↓reduceIte]

/-- When no `a ∈ A` strictly Pareto-dominates `u`, `paretoArchiveInsert` inserts `u` and removes
any `a ∈ A` dominated by `u`. -/
theorem paretoArchiveInsert_of_not_dominated {U : Type*} [DecidableEq U]
    {J : U → Fin 4 → ℝ} {A : Finset U} {u : U} (h : ¬ ∃ a ∈ A, J a < J u) :
    paretoArchiveInsert J A u =
      insert u (@Finset.filter U (fun a ↦ ¬ J u < J a) (Classical.decPred _) A) := by
  simp only [paretoArchiveInsert_def, h, ↓reduceIte]

/-- Non-dominance insertion preserves `IsParetoArchive`. -/
theorem isParetoArchive_paretoArchiveInsert {U : Type*} [DecidableEq U]
    {J : U → Fin 4 → ℝ} {A : Finset U} (hA : IsParetoArchive A J) (u : U) :
    IsParetoArchive (paretoArchiveInsert J A u) J := by
  by_cases hdom : ∃ a ∈ A, J a < J u
  · rwa [paretoArchiveInsert_of_dominated hdom]
  · rw [paretoArchiveInsert_of_not_dominated hdom, isParetoArchive_iff]
    intro v hv
    rw [Multiobjective.isEfficient_iff]
    refine ⟨hv, fun w hw ↦ ?_⟩
    rw [Finset.mem_coe, Finset.mem_insert, @Finset.mem_filter U _ (Classical.decPred _) A] at hw
    rw [Finset.mem_insert, @Finset.mem_filter U _ (Classical.decPred _) A] at hv
    rcases hv with rfl | ⟨hvA, hnv⟩
    · rcases hw with rfl | ⟨hwA, _⟩
      · exact lt_irrefl _
      · exact fun hlt ↦ hdom ⟨w, hwA, hlt⟩
    · rcases hw with rfl | ⟨hwA, _⟩
      · exact hnv
      · exact (Multiobjective.isEfficient_iff.mp (hA v hvA)).2 w hwA

/-- In a valid Pareto archive `A`, `u` enters `paretoArchiveInsert J A u` if and only if no member
`a ∈ A` strictly Pareto-dominates `u`. -/
theorem mem_paretoArchiveInsert_self {U : Type*} [DecidableEq U]
    {J : U → Fin 4 → ℝ} {A : Finset U} (hA : IsParetoArchive A J) (u : U) :
    u ∈ paretoArchiveInsert J A u ↔ ∀ a ∈ A, ¬ J a < J u := by
  by_cases hdom : ∃ a ∈ A, J a < J u
  · rw [paretoArchiveInsert_of_dominated hdom]
    exact ⟨fun hu a ha ↦ (Multiobjective.isEfficient_iff.mp (hA u hu)).2 a ha,
      fun hno ↦ let ⟨a, ha, hlt⟩ := hdom; absurd hlt (hno a ha)⟩
  · rw [paretoArchiveInsert_of_not_dominated hdom]
    simp only [Finset.mem_insert, true_or, true_iff]
    exact fun a ha hlt ↦ hdom ⟨a, ha, hlt⟩

private def erratumStoich (j : Fin 2) (r : Option (Fin 3)) : ℝ :=
  match r, j with
  | none, 0 => 0 | none, 1 => -1
  | some _, 0 => -1 | some _, 1 => 1

private def erratumNet : MetabolicNetwork (Fin 2) (Fin 3) :=
  ⟨erratumStoich, ![1, 2, 1], ![2, 5, 3], fun _ ↦ False⟩

private def erratumMed (S : ℝ) : MediumCondition (Fin 2) :=
  ⟨![S, 0], ![0, 0], S, 10⟩

private def erratumMeds : Fin 2 → MediumCondition (Fin 2)
  | 0 => erratumMed 2
  | 1 => erratumMed 1

private def erratumSel (r₀ : Fin 3) : Fin 3 → Bool := fun i ↦ decide (i = r₀)

private def erratumFlux (r₀ : Fin 3) (k : Fin 2) : Option (Fin 3) → ℝ
  | none => min (erratumMeds k).growthScore (erratumNet.upperBound r₀)
  | some i => if i = r₀ then min (erratumMeds k).growthScore (erratumNet.upperBound r₀) else 0

@[simp] private lemma erratumFlux_some (r₀ : Fin 3) (k : Fin 2) (i : Fin 3) :
    erratumFlux r₀ k (some i) =
      if i = r₀ then min (erratumMeds k).growthScore (erratumNet.upperBound r₀) else 0 := rfl

private lemma erratumNet_stoichFluxSum0 (u : Fin 3 → ℝ) (z : Option (Fin 3) → ℝ) :
    stoichFluxSum (erratumNet.withUpperBound u) z 0 = -(∑ i : Fin 3, z (some i)) := by
  rw [stoichFluxSum_apply, Fintype.sum_option, Fin.sum_univ_three, Fin.sum_univ_three]
  change 0 * z none + (-1 * z (some 0) + -1 * z (some 1) + -1 * z (some 2)) = _
  ring

private lemma erratumNet_stoichFluxSum1 (u : Fin 3 → ℝ) (z : Option (Fin 3) → ℝ) :
    stoichFluxSum (erratumNet.withUpperBound u) z 1 = (∑ i : Fin 3, z (some i)) - z none := by
  rw [stoichFluxSum_apply, Fintype.sum_option, Fin.sum_univ_three, Fin.sum_univ_three]
  change -1 * z none + (1 * z (some 0) + 1 * z (some 1) + 1 * z (some 2)) = _
  ring

private lemma erratumFlux_optimal (r₀ : Fin 3) (k : Fin 2) :
    IsCostPfbaOptimal
      (erratumNet.withUpperBound fun i ↦ boolVec (erratumSel r₀) i * erratumNet.upperBound i)
      (erratumMeds k) erratumNet.taxCost (erratumMeds k).tradeoffAlpha (erratumFlux r₀ k) := by
  have hS : 0 ≤ (erratumMeds k).growthScore := by
    fin_cases k <;> norm_num [erratumMeds, erratumMed]
  set S := (erratumMeds k).growthScore
  set U := min S (erratumNet.upperBound r₀)
  have hsup0 : (erratumMeds k).supply 0 = S := by fin_cases k <;> rfl
  have hsup1 : (erratumMeds k).supply 1 = 0 := by fin_cases k <;> rfl
  have hdem0 : (erratumMeds k).demand 0 = 0 := by fin_cases k <;> rfl
  have hdem1 : (erratumMeds k).demand 1 = 0 := by fin_cases k <;> rfl
  have ha : (erratumMeds k).tradeoffAlpha = 10 := by fin_cases k <;> rfl
  have hU0 : 0 ≤ erratumNet.upperBound r₀ := by fin_cases r₀ <;> norm_num [erratumNet]
  have hU : 0 ≤ U := le_min hS hU0
  have hUS : U ≤ S := min_le_left _ _
  have hc_lt : erratumNet.taxCost r₀ < 10 := by fin_cases r₀ <;> norm_num [erratumNet]
  have hsum_x : (∑ i : Fin 3, erratumFlux r₀ k (some i)) = U := by
    fin_cases r₀ <;> simp [erratumFlux, U, S]
  refine isCostPfbaOptimal_iff.mpr ⟨⟨⟨fun j ↦ ?_, fun i ↦ ?_⟩, fun r ↦ ?_⟩, fun z hz ↦ ?_⟩
  · fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one]
    · rw [erratumNet_stoichFluxSum0, hsum_x, hsup0, hdem0]; exact ⟨by linarith, by linarith⟩
    · rw [erratumNet_stoichFluxSum1, hsum_x, hsup1, hdem1]
      have hxnone : erratumFlux r₀ k none = U := rfl
      rw [hxnone, sub_self]; norm_num
  · rw [MetabolicNetwork.withUpperBound_upperBound]
    by_cases hi : i = r₀
    · subst hi
      simp only [show erratumSel i i = true from decide_eq_true rfl, boolVec_true, one_mul,
        erratumFlux, ↓reduceIte]
      exact min_le_right _ _
    · simp only [show erratumSel r₀ i = false from decide_eq_false hi, boolVec_false, zero_mul,
        erratumFlux, hi, ↓reduceIte, le_rfl]
  · rcases r with _ | i
    · exact hU
    · dsimp only [erratumFlux]; split_ifs <;> [exact hU; exact le_rfl]
  · have hS0 := hz.neg_supply_le 0
    have hS1 := hz.neg_supply_le 1
    rw [erratumNet_stoichFluxSum0, hsup0] at hS0
    rw [erratumNet_stoichFluxSum1, hsup1] at hS1
    have hzero : ∀ i : Fin 3, i ≠ r₀ → z (some i) = 0 := fun i hi ↦ by
      have hle := hz.le_upperBound i
      rw [MetabolicNetwork.withUpperBound_upperBound,
        boolVec_false (yHat := erratumSel r₀) (decide_eq_false hi), zero_mul] at hle
      exact le_antisymm hle (hz.nonneg (some i))
    have hsum_z : (∑ i : Fin 3, z (some i)) = z (some r₀) :=
      Finset.sum_eq_single r₀ (fun i _ hi ↦ hzero i hi) (fun h ↦ absurd (Finset.mem_univ r₀) h)
    have hzr_le : z (some r₀) ≤ U := by
      refine le_min (by linarith) ?_
      have hle := hz.le_upperBound r₀
      rw [MetabolicNetwork.withUpperBound_upperBound,
        boolVec_true (yHat := erratumSel r₀) (decide_eq_true rfl), one_mul] at hle
      exact hle
    have hcost_z : (∑ i : Fin 3, erratumNet.taxCost i * z (some i)) =
        erratumNet.taxCost r₀ * z (some r₀) :=
      Finset.sum_eq_single r₀ (fun i _ hi ↦ by rw [hzero i hi, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ r₀) h)
    have hx_self : erratumFlux r₀ k (some r₀) = U := by
      simp only [erratumFlux_some, ↓reduceIte, U, S]
    have hcost_x : (∑ i : Fin 3, erratumNet.taxCost i * erratumFlux r₀ k (some i)) =
        erratumNet.taxCost r₀ * U := by
      rw [← hx_self]
      exact Finset.sum_eq_single r₀
        (fun i _ hi ↦ by simp only [erratumFlux_some, hi, ↓reduceIte, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ r₀) h)
    rw [costPfbaObj_apply, costPfbaObj_apply, hcost_x, hcost_z, ha]
    have hxnone : erratumFlux r₀ k none = U := rfl
    rw [hxnone]
    have hznone : z none ≤ z (some r₀) := by linarith
    nlinarith

private lemma erratumFlux_usedReactions (r₀ : Fin 3) :
    usedReactions (Finset.univ : Finset (Fin 2)) (erratumFlux r₀) = {r₀} := by
  have h1 : (erratumMeds 1).growthScore = 1 := rfl
  have hU1 : 0 < min (erratumMeds 1).growthScore (erratumNet.upperBound r₀) := by
    rw [h1]; fin_cases r₀ <;> norm_num [erratumNet]
  ext i
  rw [mem_usedReactions_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨k, _, hpos⟩
    by_contra hi
    simp [erratumFlux, hi] at hpos
  · rintro rfl
    exact ⟨1, Finset.mem_univ 1, by simpa [erratumFlux] using hU1⟩

private lemma erratumFlux_normCost (r₀ : Fin 3) :
    normCost 1 (Finset.univ : Finset (Fin 2)) erratumNet.taxCost (erratumFlux r₀) =
      erratumNet.taxCost r₀ := by
  rw [normCost_one, unnormCost_apply, erratumFlux_usedReactions, Finset.sum_singleton]

private lemma erratumFlux_gme_zero (r₀ : Fin 3) :
    growthMatchError costPlusErrorConfig (Finset.univ : Finset (Fin 2)) erratumMeds
      (erratumFlux r₀) = 0 := by
  rw [growthMatchError_eq_zero_iff]
  intro k _
  simp only [isPredGrowth_iff, isObsGrowth_iff, costPlusErrorConfig_eq,
    mkMultiFacConfig_growthThresh, mkMultiFacConfig_obsGrowthThresh]
  fin_cases k <;> fin_cases r₀ <;>
    change (0 : ℝ) < min _ _ ↔ (0 : ℝ) < _ <;> norm_num [erratumMeds, erratumMed, erratumNet]

private lemma erratumFlux_const_kendall {r₀ : Fin 3} (hb : erratumNet.upperBound r₀ = 1) :
    kendallLoss (Finset.univ : Finset (Fin 2)) erratumMeds (erratumFlux r₀) = 1 := by
  rw [kendallLoss_apply, kendallTauOn_apply]
  have hconst : ∀ k : Fin 2, erratumFlux r₀ k none = 1 := fun k ↦ by
    fin_cases k <;> change min _ (erratumNet.upperBound r₀) = 1 <;> rw [hb] <;>
      norm_num [erratumMeds, erratumMed]
  have hsum0 : (∑ p ∈ @Finset.filter (Fin 2 × Fin 2) (fun p ↦ p.1 ≠ p.2) (Classical.decPred _)
        (Finset.univ ×ˢ Finset.univ),
      ProbabilityTheory.concordanceKernel
        (erratumFlux r₀ p.1 none, (erratumMeds p.1).growthScore)
        (erratumFlux r₀ p.2 none, (erratumMeds p.2).growthScore)) = 0 := by
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [ProbabilityTheory.concordanceKernel_def, hconst p.1, hconst p.2, sub_self, zero_mul,
      Real.sign_zero]
  rw [hsum0, mul_zero, sub_zero]

private lemma erratumFlux_const_rms {r₀ : Fin 3} (hb : erratumNet.upperBound r₀ = 1) :
    rmsBiomassError (Finset.univ : Finset (Fin 2))
        (fun k ↦ calibratedTargetFlux 2 2 (erratumMeds k).growthScore)
        (fun k ↦ erratumFlux r₀ k none) = √(1 / 2) := by
  have ht0 : calibratedTargetFlux 2 2 (erratumMeds 0).growthScore = 2 := by
    have h : (erratumMeds 0).growthScore = 2 := rfl
    rw [h, calibratedTargetFlux_self 2 (by norm_num)]
  have ht1 : calibratedTargetFlux 2 2 (erratumMeds 1).growthScore = 1 := by
    have h : (erratumMeds 1).growthScore = 1 := rfl
    rw [h, calibratedTargetFlux_of_ne_zero (by norm_num)]; norm_num
  have hconst : ∀ k : Fin 2, erratumFlux r₀ k none = 1 := fun k ↦ by
    fin_cases k <;> change min _ (erratumNet.upperBound r₀) = 1 <;> rw [hb] <;>
      norm_num [erratumMeds, erratumMed]
  rw [rmsBiomassError_apply, Fin.sum_univ_two, ht0, ht1,
    hconst 0, hconst 1, Finset.card_univ, Fintype.card_fin]
  norm_num

/-- On genuine multi-medium cost-weighted pFBA-optimal GEMs (`IsCostPfbaOptimal` on
`gatedNetwork`), strictly improving a single archive member on one objective component does not
guarantee Pareto non-dominance: candidate `u` strictly improves `a` in normalized cost (`3 < 5`)
yet is strictly Pareto-dominated by `b` (`J b < J u`), so neither `{a, b, u}` nor `{b, u}` is a
valid `IsParetoArchive`. -/
theorem exists_singleComponentImprovement_paretoDominated :
    ∃ (net : MetabolicNetwork (Fin 2) (Fin 3))
      (meds : Fin 2 → MediumCondition (Fin 2))
      (a b u : (Fin 3 → Bool) × (Fin 2 → Option (Fin 3) → ℝ)),
      let J : (Fin 3 → Bool) × (Fin 2 → Option (Fin 3) → ℝ) → Fin 4 → ℝ :=
        fun sol ↦ multiFacObjectiveVec costPlusErrorConfig 1 2 2 net Finset.univ meds sol.2
      a ≠ b ∧ a ≠ u ∧ b ≠ u ∧
      (∀ k, IsCostPfbaOptimal
        (net.withUpperBound fun i ↦ boolVec a.1 i * net.upperBound i)
        (meds k) net.taxCost (meds k).tradeoffAlpha (a.2 k)) ∧
      (∀ k, IsCostPfbaOptimal
        (net.withUpperBound fun i ↦ boolVec b.1 i * net.upperBound i)
        (meds k) net.taxCost (meds k).tradeoffAlpha (b.2 k)) ∧
      (∀ k, IsCostPfbaOptimal
        (net.withUpperBound fun i ↦ boolVec u.1 i * net.upperBound i)
        (meds k) net.taxCost (meds k).tradeoffAlpha (u.2 k)) ∧
      IsParetoArchive ({a, b} : Finset _) J ∧
      J u 0 < J a 0 ∧ J b < J u ∧
      ¬ IsParetoArchive ({a, b, u} : Finset _) J ∧
      ¬ IsParetoArchive ({b, u} : Finset _) J ∧
      paretoArchiveInsert J {a, b} u = {a, b} := by
  let a := (erratumSel 1, erratumFlux 1)
  let b := (erratumSel 0, erratumFlux 0)
  let u := (erratumSel 2, erratumFlux 2)
  let J : (Fin 3 → Bool) × (Fin 2 → Option (Fin 3) → ℝ) → Fin 4 → ℝ :=
    fun sol ↦ multiFacObjectiveVec costPlusErrorConfig 1 2 2 erratumNet Finset.univ erratumMeds
      sol.2
  have hab : a ≠ b := fun h ↦ by
    have h0 := congrArg (fun s ↦ s.1 0) h; simp [a, b, erratumSel] at h0
  have hau : a ≠ u := fun h ↦ by
    have h1 := congrArg (fun s ↦ s.1 1) h; simp [a, u, erratumSel] at h1
  have hbu : b ≠ u := fun h ↦ by
    have h0 := congrArg (fun s ↦ s.1 0) h; simp [b, u, erratumSel] at h0
  have hcA : J a 0 = 5 := by
    dsimp only [J]; rw [multiFacObjectiveVec_zero, erratumFlux_normCost]; rfl
  have hcB : J b 0 = 2 := by
    dsimp only [J]; rw [multiFacObjectiveVec_zero, erratumFlux_normCost]; rfl
  have hcU : J u 0 = 3 := by
    dsimp only [J]; rw [multiFacObjectiveVec_zero, erratumFlux_normCost]; rfl
  have hgme : ∀ r₀, growthMatchError costPlusErrorConfig Finset.univ erratumMeds
      (erratumFlux r₀) = 0 := erratumFlux_gme_zero
  have htauA : J a 2 = 0 := by
    dsimp only [J]; rw [multiFacObjectiveVec_two]
    refine kendallLoss_eq_zero_of_strictOrderPreserving (by simp) fun p _ q _ hpq ↦ ?_
    fin_cases p <;> fin_cases q
    · exact absurd rfl hpq
    · change 0 < (min (2 : ℝ) 2 - min (1 : ℝ) 2) * (2 - 1); norm_num
    · change 0 < (min (1 : ℝ) 2 - min (2 : ℝ) 2) * (1 - 2); norm_num
    · exact absurd rfl hpq
  have htauB : J b 2 = 1 := by
    dsimp only [J]; rw [multiFacObjectiveVec_two]; exact erratumFlux_const_kendall rfl
  have htauU : J u 2 = 1 := by
    dsimp only [J]; rw [multiFacObjectiveVec_two]; exact erratumFlux_const_kendall rfl
  have hrmsB : J b 3 = √(1 / 2) := by
    dsimp only [J]; rw [multiFacObjectiveVec_three]; exact erratumFlux_const_rms rfl
  have hrmsU : J u 3 = √(1 / 2) := by
    dsimp only [J]; rw [multiFacObjectiveVec_three]; exact erratumFlux_const_rms rfl
  have hbu_lt : J b < J u := by
    refine Pi.lt_def.mpr ⟨fun i ↦ ?_, 0, by linarith [hcB, hcU]⟩
    fin_cases i
    · change J b 0 ≤ J u 0; linarith [hcB, hcU]
    · change J b 1 ≤ J u 1
      dsimp only [J, b, u]; simp only [multiFacObjectiveVec_one, hgme, Nat.cast_zero, le_rfl]
    · change J b 2 ≤ J u 2; linarith [htauB, htauU]
    · change J b 3 ≤ J u 3; linarith [hrmsB, hrmsU]
  have harcAB : IsParetoArchive ({a, b} : Finset _) J := by
    rw [isParetoArchive_iff]
    intro v hv
    rw [Multiobjective.isEfficient_iff]
    refine ⟨hv, fun w hw hlt ↦ ?_⟩
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hw
    rw [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
    · exact lt_irrefl _ hlt
    · have h2 := (Pi.lt_def.mp hlt).1 2; linarith [htauA, htauB]
    · have h0 := (Pi.lt_def.mp hlt).1 0; linarith [hcA, hcB]
    · exact lt_irrefl _ hlt
  refine ⟨erratumNet, erratumMeds, a, b, u, hab, hau, hbu,
    erratumFlux_optimal 1, erratumFlux_optimal 0, erratumFlux_optimal 2,
    harcAB, by linarith [hcU, hcA], hbu_lt, ?_, ?_, ?_⟩
  · exact fun h ↦ (Multiobjective.isEfficient_iff.mp (h u (by simp))).2 b (by simp) hbu_lt
  · exact fun h ↦ (Multiobjective.isEfficient_iff.mp (h u (by simp))).2 b (by simp) hbu_lt
  · exact paretoArchiveInsert_of_dominated ⟨b, by simp, hbu_lt⟩

end OuterObjectiveAndPareto

end MetabolicGapFill

end Papers.arxiv_2604_25233
