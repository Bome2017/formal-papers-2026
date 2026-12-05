module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zetai Cen, Jin Zhu, Xinwei Shen, Chengchun
   Shi, "Perturbation is All You Need for Extrapolating Language Models", arXiv:2605.04344 (v2),
   https://arxiv.org/abs/2605.04344. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04344.Defs

/-!
# Core Theorems for Extrapolability of Perturbed Language Models

Complete formalization of the main theoretical results from Section 3 and Appendix S2 of
Cen–Zhu–Shen–Shi (`arXiv:2605.04344v2`, `main_v3_arxiv.tex`) over
arbitrary measurable pseudo-metric spaces `𝓧` and measurable outcome spaces `𝓥`, built on the
canonical definitions in `Papers/arxiv_2605_04344/Defs.lean`.

## Main declarations (`Papers.arxiv_2605_04344`)

- `isExtrapolable_iff_forall_nonneg`, `globalExtrapUncertainty_nonneg`,
  `globalExtrapUncertainty_le_one`, `globalExtrapUncertainty_le_of_forall`,
  `extrapUncertainty_le_globalExtrapUncertainty`, `tvMetric_le_globalExtrapUncertainty`:
  basic global-extrapolation and nonneg-radius extrapolability API.
- `prop_basic_extrap_part_i`, `prop_basic_extrap_part_i_finite`, `prop_basic_extrap_part_ii`,
  `prop_basic_extrap_part_iii`, `prop_basic_extrap_rightContinuous`,
  `globalExtrapUncertainty_eq_iSup_extrapUncertainty`, `prop_basic_extrap_part_iv`,
  `prop_basic_extrap`: interpolation, monotonicity, right-continuity, and limit existence of
  extrapolation uncertainty.
- `lemma_perturbation_inference`: hierarchical kernel representation via `Kernel.id`.
- `perturbationCost_eq_zero_of_assumpUI`, `lemma_ui_imply_zero_cost`: unique identifiability
  forces vanishing perturbation cost (`AssumpZeroSCE`).
- `thm_extrap_perturb_part_i`: repaired base-agnostic robustness bound
  `extrapUncertainty (perturbedClass P T) 𝒳 δ ≤ 2 * etaT T 𝒳 δ` (with the factor of `2`).
- `thm_extrap_perturb_part_ii`, `thm_extrap_perturb_part_ii_real`: perturbation-error
  decomposition via `rhoTE` and `perturbationCost`.
- `thm_extrap_of_zero_sce`, `thm_simple_extrap_feature_map`: adaptivity under `AssumpUI`.
- `dobrushinCoeff_nonneg`, `tvMetric_le_dobrushinCoeff`, `dobrushinCoeff_le_of_forall`,
  `thm_contraction_global_extrap`: Dobrushin bridges and global extrapolation contraction bound
  `globalExtrapUncertainty (perturbedClass P T) 𝒳 ≤
  2 * ProbabilityTheory.dobrushinCoeff T * globalExtrapUncertainty (baseClass P) 𝒳`.
- `robustnessConst`, `robustnessConst_def`, `robustnessConst_nonneg`, `thm_just_perturb`,
  `thm_just_perturb_le`: base-independent robustness bound `≤ 2 * C` with `C = etaT T 𝒳 δ`.
- `thm_extrap_class_charac`, `extrapUncertainty_perturbedClass_eq_zero_of_assumpSPPerturb`,
  `thm_extrap_class_charac_perturb`, `coro_dr`: extrapolability under sufficient perturbation
  and double robustness.
- `assumpSPPerturb_of_partition`, `extrapolable_perturbedClass_of_partition`: source-domain
  partition example.
- `rem_relaxed_support_extrap`, `rem_gen_extrap_of_assumpSP`, `rem_gen_extrap_of_assumpSPPerturb`,
  `rem_gen_extrap_of_assumpUI`: relaxed-support and general-discrepancy extensions.

## Source correspondence

From `main_v3_arxiv.tex` (`arXiv:2605.04344v2`):
- `prop: basic_extrap` (lines 763–779, proof 2359–2381): `prop_basic_extrap_part_i`,
  `prop_basic_extrap_part_i_finite`, `prop_basic_extrap_part_ii`, `prop_basic_extrap_part_iii`,
  `prop_basic_extrap_rightContinuous`, `prop_basic_extrap_part_iv`, `prop_basic_extrap`.
- `thm: simple_extrap_feature_map` (lines 808–812, proof 1954–1985):
  `thm_simple_extrap_feature_map`.
- `thm: contraction_global_extrap` (lines 825–831, proof 1990–2037):
  `thm_contraction_global_extrap`.
- `thm: just_perturb` (lines 840–851, proof 2043–2046): `robustnessConst`, `thm_just_perturb`,
  `thm_just_perturb_le`.
- `thm: extrap_class_charac_perturb` (lines 873–880, proof 2052–2054) and
  `thm: extrap_class_charac` (lines 1808–1810, proof 2284–2305):
  `thm_extrap_class_charac_perturb`, `thm_extrap_class_charac`.
- `coro:dr` (lines 892–894, proof 2056–2058): `coro_dr`.
- `lemma: perturbation_inference` (lines 1593–1601, proof 1926–1929):
  `lemma_perturbation_inference`.
- `lemma: UI_imply_zero_cost` (lines 1605–1607, proof 1932–1935): `lemma_ui_imply_zero_cost`.
- `thm: extrap_perturb` (lines 1669–1781, proof 2067–2235): `thm_extrap_perturb_part_i`,
  `thm_extrap_perturb_part_ii`, `thm_extrap_perturb_part_ii_real`.
- Partition example (lines 897–899), relaxed-support remark (lines 927–932), and
  `remark: extension` (lines 935–947, 1896–1900): `extrapolable_perturbedClass_of_partition`,
  `rem_relaxed_support_extrap`, `rem_gen_extrap_of_assumpSP`,
  `rem_gen_extrap_of_assumpSPPerturb`, `rem_gen_extrap_of_assumpUI`.

All definitions and theorems hold under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2605_04344

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory

section BasicExtrapolationProperties

/-- Extrapolability over `𝒳` is equivalent to vanishing of `extrapUncertainty cP 𝒳 δ` for all
nonnegative radii `δ ≥ 0` on classes of Markov kernels. -/
theorem isExtrapolable_iff_forall_nonneg {𝓧 𝓥 : Type*} [MeasurableSpace 𝓧]
    [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓥] {cP : Set (Kernel 𝓧 𝓥)}
    (hM : ∀ P ∈ cP, IsMarkovKernel P) (𝒳 : Set 𝓧) :
    IsExtrapolable cP 𝒳 ↔ ∀ δ ≥ 0, extrapUncertainty cP 𝒳 δ = 0 := by
  constructor
  · intro hextrap δ _
    rw [extrapUncertainty_def]
    exact hextrap.extrapUncertaintyE_eq_zero hM (ENNReal.ofReal δ)
  · intro h
    rw [isExtrapolable_def]
    intro δ hδ
    exact h δ hδ.le

/-- Nonnegativity of `globalExtrapUncertainty`. -/
lemma globalExtrapUncertainty_nonneg {𝓧 𝓥 : Type*} [MeasurableSpace 𝓧]
    [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓥] (cP : Set (Kernel 𝓧 𝓥)) (𝒳 : Set 𝓧) :
    0 ≤ globalExtrapUncertainty cP 𝒳 := by
  rw [globalExtrapUncertainty_def]
  exact extrapUncertaintyE_nonneg cP 𝒳 ⊤

/-- Unit upper bound `globalExtrapUncertainty cP 𝒳 ≤ 1` for classes of Markov kernels. -/
theorem globalExtrapUncertainty_le_one {𝓧 𝓥 : Type*} [MeasurableSpace 𝓧]
    [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓥] {cP : Set (Kernel 𝓧 𝓥)}
    (hM : ∀ P ∈ cP, IsMarkovKernel P) (𝒳 : Set 𝓧) :
    globalExtrapUncertainty cP 𝒳 ≤ 1 := by
  rw [globalExtrapUncertainty_def]
  exact extrapUncertaintyE_le_one hM 𝒳 ⊤

/-- Upper bound for `globalExtrapUncertainty` from uniform pairwise TV control. -/
theorem globalExtrapUncertainty_le_of_forall {𝓧 𝓥 : Type*} [MeasurableSpace 𝓧]
    [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓥] {cP : Set (Kernel 𝓧 𝓥)} {𝒳 : Set 𝓧}
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x', ∀ P ∈ cP, ∀ P' ∈ cP, (∀ x ∈ 𝒳, tvMetric (P x) (P' x) = 0) →
      tvMetric (P x') (P' x') ≤ C) :
    globalExtrapUncertainty cP 𝒳 ≤ C := by
  rw [globalExtrapUncertainty_def]
  exact extrapUncertaintyE_le_of_forall hC fun x' _ P hP P' hP' hEq ↦ h x' P hP P' hP' hEq

/-- Local extrapolation uncertainty at any radius `δ` is bounded by `globalExtrapUncertainty`. -/
theorem extrapUncertainty_le_globalExtrapUncertainty {𝓧 𝓥 : Type*} [MeasurableSpace 𝓧]
    [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓥] {cP : Set (Kernel 𝓧 𝓥)}
    (hM : ∀ P ∈ cP, IsMarkovKernel P) (𝒳 : Set 𝓧) (δ : ℝ) :
    extrapUncertainty cP 𝒳 δ ≤ globalExtrapUncertainty cP 𝒳 := by
  rw [extrapUncertainty_def, globalExtrapUncertainty_def]
  exact extrapUncertaintyE_mono hM 𝒳 le_top

/-- Pointwise evaluation bound `tvMetric (P x') (P' x') ≤ globalExtrapUncertainty cP 𝒳`. -/
theorem tvMetric_le_globalExtrapUncertainty {𝓧 𝓥 : Type*} [MeasurableSpace 𝓧]
    [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓥] {cP : Set (Kernel 𝓧 𝓥)}
    (hM : ∀ P ∈ cP, IsMarkovKernel P) {𝒳 : Set 𝓧} {x' : 𝓧} {P P' : Kernel 𝓧 𝓥}
    (hP : P ∈ cP) (hP' : P' ∈ cP) (hEq : ∀ x ∈ 𝒳, tvMetric (P x) (P' x) = 0) :
    tvMetric (P x') (P' x') ≤ globalExtrapUncertainty cP 𝒳 := by
  rw [globalExtrapUncertainty_def]
  exact tvMetric_le_extrapUncertaintyE hM le_top hP hP' hEq

/-- Interpolation property of extrapolation uncertainty: when `𝒳` is closed and nonempty,
`extrapUncertainty cP 𝒳 0 = 0` for any model class `cP`. -/
theorem prop_basic_extrap_part_i {𝓧 𝓥 : Type*} [MeasurableSpace 𝓧]
    [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓥] (cP : Set (Kernel 𝓧 𝓥))
    {𝒳 : Set 𝓧} (hclosed : IsClosed 𝒳) (h𝒳 : 𝒳.Nonempty) :
    extrapUncertainty cP 𝒳 0 = 0 := by
  refine le_antisymm ?_ (extrapUncertainty_nonneg cP 𝒳 0)
  refine extrapUncertainty_le_of_forall le_rfl le_rfl fun x' hx' P _ P' _ hEq ↦ ?_
  have hzero : Metric.infDist x' 𝒳 = 0 := by
    rw [← supportDist_def]
    exact le_antisymm hx' (supportDist_nonneg x' 𝒳)
  have hx'_mem : x' ∈ 𝒳 := (hclosed.mem_iff_infDist_zero h𝒳).mpr hzero
  exact (hEq x' hx'_mem).le

/-- Interpolation property of extrapolation uncertainty on finite metric spaces: for any nonempty
support `𝒳`, `extrapUncertainty cP 𝒳 0 = 0`. -/
theorem prop_basic_extrap_part_i_finite {𝓧 𝓥 : Type*} [MeasurableSpace 𝓧] [Finite 𝓧]
    [MetricSpace 𝓧] [MeasurableSpace 𝓥] (cP : Set (Kernel 𝓧 𝓥))
    {𝒳 : Set 𝓧} (h𝒳 : 𝒳.Nonempty) :
    extrapUncertainty cP 𝒳 0 = 0 :=
  prop_basic_extrap_part_i cP (Set.toFinite 𝒳).isClosed h𝒳

/-- Monotonicity of extrapolation uncertainty in the radius `δ` for `0 ≤ δ₁ ≤ δ₂`. -/
theorem prop_basic_extrap_part_ii {𝓧 𝓥 : Type*} [MeasurableSpace 𝓧]
    [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓥] {cP : Set (Kernel 𝓧 𝓥)}
    (hM : ∀ P ∈ cP, IsMarkovKernel P) (𝒳 : Set 𝓧) {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 ≤ δ₁) (hδ : δ₁ ≤ δ₂) :
    extrapUncertainty cP 𝒳 δ₁ ≤ extrapUncertainty cP 𝒳 δ₂ := by
  refine extrapUncertainty_le_of_forall hδ₁ (extrapUncertainty_nonneg cP 𝒳 δ₂)
    fun x' hx' P hP P' hP' hEq ↦ ?_
  exact tvMetric_le_extrapUncertainty hM (hδ₁.trans hδ) (hx'.trans hδ) hP hP' hEq

/-- Local right-constancy of extrapolation uncertainty on finite spaces: for every `δ₀ ≥ 0`,
there exists `ε > 0` such that `extrapUncertainty cP 𝒳 δ = extrapUncertainty cP 𝒳 δ₀` on
`Set.Ico δ₀ (δ₀ + ε)`. -/
theorem prop_basic_extrap_part_iii {𝓧 𝓥 : Type*} [MeasurableSpace 𝓧] [Finite 𝓧]
    [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓥] (cP : Set (Kernel 𝓧 𝓥))
    (𝒳 : Set 𝓧) {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀) :
    ∃ ε > 0, ∀ δ ∈ Set.Ico δ₀ (δ₀ + ε),
      extrapUncertainty cP 𝒳 δ = extrapUncertainty cP 𝒳 δ₀ := by
  let S : Set ℝ := {d : ℝ | ∃ x : 𝓧, supportDist x 𝒳 = d ∧ δ₀ < d}
  have hS_fin : S.Finite :=
    (Set.finite_range fun x : 𝓧 ↦ supportDist x 𝒳).subset fun d ⟨x, hx, _⟩ ↦ ⟨x, hx⟩
  have hEqOfIff : ∀ δ : ℝ, 0 ≤ δ →
      (∀ x' : 𝓧, supportDist x' 𝒳 ≤ δ ↔ supportDist x' 𝒳 ≤ δ₀) →
      extrapUncertainty cP 𝒳 δ = extrapUncertainty cP 𝒳 δ₀ := by
    intro δ hδ hiff
    simp only [extrapUncertainty_def, extrapUncertaintyE_def, genExtrapUncertaintyE_def]
    congr 1 with x'
    have heiff : eSupportDist x' 𝒳 ≤ ENNReal.ofReal δ ↔ eSupportDist x' 𝒳 ≤ ENNReal.ofReal δ₀ := by
      rw [eSupportDist_le_ofReal_iff hδ, eSupportDist_le_ofReal_iff hδ₀]
      exact hiff x'
    simp only [heiff]
  by_cases hne : S.Nonempty
  · have hne' : hS_fin.toFinset.Nonempty := by
      obtain ⟨d, hd⟩ := hne
      exact ⟨d, hS_fin.mem_toFinset.mpr hd⟩
    let m : ℝ := hS_fin.toFinset.min' hne'
    have hm_mem : m ∈ S := hS_fin.mem_toFinset.mp (Finset.min'_mem _ hne')
    obtain ⟨_, _, hm_gt⟩ := hm_mem
    refine ⟨m - δ₀, sub_pos.mpr hm_gt, fun δ hδ ↦ ?_⟩
    have hδ_lt : δ < m := by linarith [hδ.2]
    refine hEqOfIff δ (hδ₀.trans hδ.1) fun x' ↦ ⟨fun hx' ↦ ?_, fun hx' ↦ hx'.trans hδ.1⟩
    by_contra hnot
    push Not at hnot
    have hmem : supportDist x' 𝒳 ∈ hS_fin.toFinset :=
      hS_fin.mem_toFinset.mpr ⟨x', rfl, hnot⟩
    have hm_le : m ≤ supportDist x' 𝒳 := Finset.min'_le _ _ hmem
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, zero_lt_one, fun δ hδ ↦ hEqOfIff δ (hδ₀.trans hδ.1) fun x' ↦ ?_⟩
    have hle₀ : supportDist x' 𝒳 ≤ δ₀ := by
      by_contra hnot
      push Not at hnot
      have hmem : supportDist x' 𝒳 ∈ S := ⟨x', rfl, hnot⟩
      rw [hne] at hmem
      exact hmem
    exact ⟨fun _ ↦ hle₀, fun hx' ↦ hx'.trans hδ.1⟩

/-- Right-continuity of `extrapUncertainty cP 𝒳` at every `δ₀ ≥ 0` on finite spaces. -/
theorem prop_basic_extrap_rightContinuous {𝓧 𝓥 : Type*} [MeasurableSpace 𝓧] [Finite 𝓧]
    [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓥] (cP : Set (Kernel 𝓧 𝓥))
    (𝒳 : Set 𝓧) {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀) :
    ContinuousWithinAt (extrapUncertainty cP 𝒳) (Set.Ici δ₀) δ₀ := by
  obtain ⟨ε, hε, hconst⟩ := prop_basic_extrap_part_iii cP 𝒳 hδ₀
  have hev : extrapUncertainty cP 𝒳 =ᶠ[nhdsWithin δ₀ (Set.Ici δ₀)]
      fun _ ↦ extrapUncertainty cP 𝒳 δ₀ :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Set.Ico δ₀ (δ₀ + ε), Ico_mem_nhdsGE (lt_add_of_pos_right δ₀ hε), fun δ hδ ↦ hconst δ hδ⟩
  exact continuousWithinAt_const.congr_of_eventuallyEq hev rfl

/-- Characterization of `globalExtrapUncertainty` as the supremum of `extrapUncertainty` over all
real radii `δ : ℝ`. -/
theorem globalExtrapUncertainty_eq_iSup_extrapUncertainty {𝓧 𝓥 : Type*}
    [MeasurableSpace 𝓧] [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓥]
    {cP : Set (Kernel 𝓧 𝓥)} (hM : ∀ P ∈ cP, IsMarkovKernel P) (𝒳 : Set 𝓧) :
    globalExtrapUncertainty cP 𝒳 = ⨆ δ : ℝ, extrapUncertainty cP 𝒳 δ := by
  refine le_antisymm ?_ ?_
  · refine globalExtrapUncertainty_le_of_forall
      (Real.iSup_nonneg fun δ ↦ extrapUncertainty_nonneg cP 𝒳 δ) fun x' P hP P' hP' hEq ↦ ?_
    have hbdd : BddAbove (Set.range fun δ : ℝ ↦ extrapUncertainty cP 𝒳 δ) :=
      ⟨1, by rintro _ ⟨δ, rfl⟩; exact extrapUncertainty_le_one hM 𝒳 δ⟩
    refine le_trans ?_ (le_ciSup hbdd (supportDist x' 𝒳))
    exact tvMetric_le_extrapUncertainty hM (supportDist_nonneg x' 𝒳) le_rfl hP hP' hEq
  · exact Real.iSup_le (fun δ ↦ extrapUncertainty_le_globalExtrapUncertainty hM 𝒳 δ)
      (globalExtrapUncertainty_nonneg cP 𝒳)

/-- Well-definedness of global extrapolation uncertainty as the limit of `extrapUncertainty cP 𝒳 δ`
as `δ → ∞`. -/
theorem prop_basic_extrap_part_iv {𝓧 𝓥 : Type*} [MeasurableSpace 𝓧]
    [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓥] {cP : Set (Kernel 𝓧 𝓥)}
    (hM : ∀ P ∈ cP, IsMarkovKernel P) (𝒳 : Set 𝓧) :
    Filter.Tendsto (extrapUncertainty cP 𝒳) Filter.atTop
      (nhds (globalExtrapUncertainty cP 𝒳)) := by
  have hmono : Monotone (extrapUncertainty cP 𝒳) := fun δ₁ δ₂ hδ ↦ by
    rw [extrapUncertainty_def, extrapUncertainty_def]
    exact extrapUncertaintyE_mono hM 𝒳 (ENNReal.ofReal_le_ofReal hδ)
  have hbdd : BddAbove (Set.range (extrapUncertainty cP 𝒳)) :=
    ⟨1, by rintro _ ⟨δ, rfl⟩; exact extrapUncertainty_le_one hM 𝒳 δ⟩
  rw [globalExtrapUncertainty_eq_iSup_extrapUncertainty hM 𝒳]
  exact tendsto_atTop_ciSup hmono hbdd

/-- Basic properties of extrapolation uncertainty on a finite metric space with nonempty training
support `𝒳`: interpolation at `δ = 0`, monotonicity, right-continuity, and convergence as
`δ → ∞` to `globalExtrapUncertainty cP 𝒳`. -/
theorem prop_basic_extrap {𝓧 𝓥 : Type*} [MeasurableSpace 𝓧] [Finite 𝓧] [MetricSpace 𝓧]
    [MeasurableSpace 𝓥] {cP : Set (Kernel 𝓧 𝓥)} (hM : ∀ P ∈ cP, IsMarkovKernel P)
    {𝒳 : Set 𝓧} (h𝒳 : 𝒳.Nonempty) :
    extrapUncertainty cP 𝒳 0 = 0 ∧
      (∀ ⦃δ₁ δ₂ : ℝ⦄, 0 ≤ δ₁ → δ₁ ≤ δ₂ →
        extrapUncertainty cP 𝒳 δ₁ ≤ extrapUncertainty cP 𝒳 δ₂) ∧
      (∀ δ₀ : ℝ, 0 ≤ δ₀ → ContinuousWithinAt (extrapUncertainty cP 𝒳) (Set.Ici δ₀) δ₀) ∧
      Filter.Tendsto (extrapUncertainty cP 𝒳) Filter.atTop
        (nhds (globalExtrapUncertainty cP 𝒳)) :=
  ⟨prop_basic_extrap_part_i_finite cP h𝒳,
    fun _ _ hδ₁ hδ ↦ prop_basic_extrap_part_ii hM 𝒳 hδ₁ hδ,
    fun _ hδ₀ ↦ prop_basic_extrap_rightContinuous cP 𝒳 hδ₀,
    prop_basic_extrap_part_iv hM 𝒳⟩

end BasicExtrapolationProperties

section HierarchicalRepresentationAndZeroCost

/-- Every kernel class `cP` is represented by composing with the identity kernel `Kernel.id`,
and any class closed under right composition with a family `𝒯` containing `Kernel.id` coincides
with `{ g ∘ₖ T | g ∈ cP, T ∈ 𝒯 }`. -/
theorem lemma_perturbation_inference {𝓧 𝓥 : Type*} [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓥] (cP : Set (Kernel 𝓧 𝓥)) :
    cP = { Q : Kernel 𝓧 𝓥 | ∃ g ∈ cP, Q = g ∘ₖ Kernel.id } ∧
      ∀ 𝒯 : Set (Kernel 𝓧 𝓧), Kernel.id ∈ 𝒯 →
        (∀ g ∈ cP, ∀ T ∈ 𝒯, g ∘ₖ T ∈ cP) →
        cP = { Q : Kernel 𝓧 𝓥 | ∃ g ∈ cP, ∃ T ∈ 𝒯, Q = g ∘ₖ T } := by
  refine ⟨?_, ?_⟩
  · ext Q
    constructor
    · intro hQ
      exact ⟨Q, hQ, (Kernel.comp_id Q).symm⟩
    · rintro ⟨g, hg, rfl⟩
      rwa [Kernel.comp_id]
  · intro 𝒯 hid hclosed
    ext Q
    constructor
    · intro hQ
      exact ⟨Q, hQ, Kernel.id, hid, (Kernel.comp_id Q).symm⟩
    · rintro ⟨g, hg, T, hT, rfl⟩
      exact hclosed g hg T hT

/-- Under `AssumpUI P T 𝒳`, the pointwise inner perturbation cost vanishes everywhere. -/
private lemma perturbationCostPoint_eq_zero_of_assumpUI {𝓧 𝓥 Θ : Type*}
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓥] (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧)
    [∀ θ, IsMarkovKernel (P θ)] {𝒳 : Set 𝓧} (hUI : AssumpUI P T 𝒳) (y : 𝓧) :
    perturbationCostPoint P T 𝒳 y = 0 := by
  refine le_antisymm ?_ (perturbationCostPoint_nonneg P T 𝒳 y)
  rw [perturbationCostPoint_def]
  refine Real.iSup_le (fun θ ↦ Real.iSup_le (fun θ' ↦ ?_) le_rfl) le_rfl
  by_cases hEq : ∀ x ∈ 𝒳, tvMetric (perturbedKernel P T θ x) (perturbedKernel P T θ' x) = 0
  · rw [ciSup_pos hEq]
    have hBase : ∀ x ∈ 𝒳, tvMetric (P θ x) (P θ' x) = 0 :=
      (assumpUI_iff P T 𝒳).mp hUI θ θ' hEq
    have hbdd :
        BddBelow (Set.range fun p : {p : Θ × Θ // ∀ x ∈ 𝒳, tvMetric (P p.1 x) (P p.2 x) = 0} ↦
          signedTvDist ((P θ y).toSignedMeasure - (P p.1.1 y).toSignedMeasure)
            ((P θ' y).toSignedMeasure - (P p.1.2 y).toSignedMeasure)) :=
      ⟨0, by rintro _ ⟨p, rfl⟩; exact signedTvDist_nonneg _ _⟩
    let p₀ : {p : Θ × Θ // ∀ x ∈ 𝒳, tvMetric (P p.1 x) (P p.2 x) = 0} :=
      ⟨(θ, θ'), hBase⟩
    have hle := ciInf_le hbdd p₀
    simpa [p₀, sub_self, signedTvDist_self] using hle
  · simp [-perturbedKernel_apply, hEq]

/-- Under `AssumpUI P T 𝒳`, `perturbationCost P T 𝒳 δ = 0` for every `δ : ℝ`. -/
theorem perturbationCost_eq_zero_of_assumpUI {𝓧 𝓥 Θ : Type*} [MeasurableSpace 𝓧]
    [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓥] (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧)
    [∀ θ, IsMarkovKernel (P θ)] (𝒳 : Set 𝓧) (hUI : AssumpUI P T 𝒳) (δ : ℝ) :
    perturbationCost P T 𝒳 δ = 0 :=
  perturbationCost_eq_zero_of_forall (perturbationCostPoint_eq_zero_of_assumpUI P T hUI) δ

/-- `AssumpUI P T 𝒳` implies `AssumpZeroSCE P T 𝒳`. -/
theorem lemma_ui_imply_zero_cost {𝓧 𝓥 Θ : Type*} [MeasurableSpace 𝓧]
    [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓥] (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧)
    [∀ θ, IsMarkovKernel (P θ)] (𝒳 : Set 𝓧) (hUI : AssumpUI P T 𝒳) :
    AssumpZeroSCE P T 𝒳 :=
  (assumpZeroSCE_iff P T 𝒳).mpr fun δ _ ↦ perturbationCost_eq_zero_of_assumpUI P T 𝒳 hUI δ

end HierarchicalRepresentationAndZeroCost

section GeneralPerturbationBounds

/-- Base-independent robustness bound on the extrapolation uncertainty of `perturbedClass P T`:
`extrapUncertainty (perturbedClass P T) 𝒳 δ ≤ 2 * etaT T 𝒳 δ` for any nonempty `𝒳` and `0 ≤ δ`
over arbitrary measurable pseudo-metric spaces. -/
theorem thm_extrap_perturb_part_i {𝓧 𝓥 Θ : Type*} [MeasurableSpace 𝓧]
    [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓥] (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧)
    [∀ θ, IsMarkovKernel (P θ)] [IsMarkovKernel T] {𝒳 : Set 𝓧} (h𝒳 : 𝒳.Nonempty)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    extrapUncertainty (perturbedClass P T) 𝒳 δ ≤ 2 * etaT T 𝒳 δ := by
  refine extrapUncertainty_le_of_forall hδ
    (mul_nonneg (by norm_num) (etaT_nonneg T 𝒳 δ)) fun x' hx' Q hQ Q' hQ' hEq ↦ ?_
  obtain ⟨θ, rfl⟩ := (mem_perturbedClass_iff P T Q).mp hQ
  obtain ⟨θ', rfl⟩ := (mem_perturbedClass_iff P T Q').mp hQ'
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hinf : (⨅ x : 𝒳, tvMetric (T x.1) (T x')) < etaT T 𝒳 δ + ε / 2 :=
    lt_of_le_of_lt (iInf_tvMetric_le_etaT T h𝒳 hx') (lt_add_of_pos_right _ (half_pos hε))
  have hbdd : BddBelow (Set.range fun x : 𝒳 ↦ tvMetric (T x.1) (T x')) :=
    ⟨0, by rintro _ ⟨x, rfl⟩; exact tvMetric_nonneg _ _⟩
  have hne : (Set.range fun x : 𝒳 ↦ tvMetric (T x.1) (T x')).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := h𝒳
    exact ⟨_, Set.mem_range_self ⟨x₀, hx₀⟩⟩
  obtain ⟨_, ⟨⟨x₀, hx₀⟩, rfl⟩, hx₀_lt⟩ := (csInf_lt_iff hbdd hne).mp hinf
  have hEq₀ := hEq x₀ hx₀
  rw [perturbedKernel_def, perturbedKernel_def] at hEq₀ ⊢
  have htv := tvMetric_comp_right_le (P₁ := P θ) (P₂ := P θ') (T := T) (x' := x') hEq₀
  rw [tvMetric_comm (T x') (T x₀)] at htv
  linarith

/-- Perturbation-error decomposition for `extrapUncertainty (perturbedClass P T) 𝒳 δ` in terms of
`extrapUncertaintyE (baseClass P) 𝒳 (rhoTE T 𝒳 δ)` and `perturbationCost P T 𝒳 δ`. -/
theorem thm_extrap_perturb_part_ii {𝓧 𝓥 Θ : Type*} [MeasurableSpace 𝓧]
    [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓥] (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧)
    [∀ θ, IsMarkovKernel (P θ)] [IsMarkovKernel T] (𝒳 : Set 𝓧) {δ : ℝ} (hδ : 0 ≤ δ) :
    extrapUncertainty (perturbedClass P T) 𝒳 δ ≤
      extrapUncertaintyE (baseClass P) 𝒳 (rhoTE T 𝒳 δ) + perturbationCost P T 𝒳 δ := by
  have hC : 0 ≤ extrapUncertaintyE (baseClass P) 𝒳 (rhoTE T 𝒳 δ) + perturbationCost P T 𝒳 δ :=
    add_nonneg (extrapUncertaintyE_nonneg _ _ _) (perturbationCost_nonneg P T 𝒳 δ)
  refine extrapUncertainty_le_of_forall hδ hC fun x' hx' Q hQ Q' hQ' hEq ↦ ?_
  obtain ⟨θ, rfl⟩ := (mem_perturbedClass_iff P T Q).mp hQ
  obtain ⟨θ', rfl⟩ := (mem_perturbedClass_iff P T Q').mp hQ'
  obtain ⟨S₁, hS₁_null, hS₁_le⟩ := exists_ae_full_le_rhoTE T 𝒳 hx'
  obtain ⟨S₂, hS₂_null, hS₂_le⟩ := exists_ae_full_le_perturbationCost P T 𝒳 hx'
  have hS_null : T x' (S₁ ∩ S₂)ᶜ = 0 := by
    rw [Set.compl_inter]
    exact measure_union_null hS₁_null hS₂_null
  rw [perturbedKernel_def, perturbedKernel_def]
  refine tvMetric_comp_left_le_of_ae hS_null hC fun y hy ↦ ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hcost_pt :
      (⨅ p : {p : Θ × Θ // ∀ x ∈ 𝒳, tvMetric (P p.1 x) (P p.2 x) = 0},
        signedTvDist ((P θ y).toSignedMeasure - (P p.1.1 y).toSignedMeasure)
          ((P θ' y).toSignedMeasure - (P p.1.2 y).toSignedMeasure)) <
        perturbationCost P T 𝒳 δ + ε := by
    have h1 := iInf_signedTvDist_le_perturbationCostPoint P T 𝒳 y hEq
    have h2 := hS₂_le y hy.2
    linarith
  have hbdd :
      BddBelow (Set.range fun p : {p : Θ × Θ // ∀ x ∈ 𝒳, tvMetric (P p.1 x) (P p.2 x) = 0} ↦
        signedTvDist ((P θ y).toSignedMeasure - (P p.1.1 y).toSignedMeasure)
          ((P θ' y).toSignedMeasure - (P p.1.2 y).toSignedMeasure)) :=
    ⟨0, by rintro _ ⟨p, rfl⟩; exact signedTvDist_nonneg _ _⟩
  let pInit : {p : Θ × Θ // ∀ x ∈ 𝒳, tvMetric (P p.1 x) (P p.2 x) = 0} :=
    ⟨(θ, θ), fun x _ ↦ tvMetric_self _⟩
  have hne :
      (Set.range fun p : {p : Θ × Θ // ∀ x ∈ 𝒳, tvMetric (P p.1 x) (P p.2 x) = 0} ↦
        signedTvDist ((P θ y).toSignedMeasure - (P p.1.1 y).toSignedMeasure)
          ((P θ' y).toSignedMeasure - (P p.1.2 y).toSignedMeasure)).Nonempty :=
    ⟨_, Set.mem_range_self pInit⟩
  obtain ⟨_, ⟨⟨⟨θ₀, θ₀'⟩, hBaseEq⟩, rfl⟩, hsigned_lt⟩ := (csInf_lt_iff hbdd hne).mp hcost_pt
  have hsplit := tvMetric_le_add_signedTvDist (P θ y) (P θ' y) (P θ₀ y) (P θ₀' y)
  have hbase_le :
      tvMetric (P θ₀ y) (P θ₀' y) ≤ extrapUncertaintyE (baseClass P) 𝒳 (rhoTE T 𝒳 δ) :=
    tvMetric_le_extrapUncertaintyE (fun _ hM ↦ isMarkovKernel_of_mem_baseClass hM)
      (hS₁_le y hy.1) ((mem_baseClass_iff P _).mpr ⟨θ₀, rfl⟩)
      ((mem_baseClass_iff P _).mpr ⟨θ₀', rfl⟩) hBaseEq
  linarith

/-- Finite-radius real-valued specialization of `thm_extrap_perturb_part_ii` when
`rhoTE T 𝒳 δ < ⊤`. -/
theorem thm_extrap_perturb_part_ii_real {𝓧 𝓥 Θ : Type*} [MeasurableSpace 𝓧]
    [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓥] (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧)
    [∀ θ, IsMarkovKernel (P θ)] [IsMarkovKernel T] (𝒳 : Set 𝓧) {δ : ℝ} (hδ : 0 ≤ δ)
    (hrho : rhoTE T 𝒳 δ < ⊤) :
    extrapUncertainty (perturbedClass P T) 𝒳 δ ≤
      extrapUncertainty (baseClass P) 𝒳 (rhoT T 𝒳 δ) + perturbationCost P T 𝒳 δ := by
  have hle := thm_extrap_perturb_part_ii P T 𝒳 hδ
  rwa [extrapUncertainty_def (baseClass P), rhoT_def, ENNReal.ofReal_toReal hrho.ne]

end GeneralPerturbationBounds

section AdaptivityRobustnessExtrapolability

/-- Adaptivity under `AssumpZeroSCE`: if `perturbationCost P T 𝒳 δ = 0` for all `δ > 0` and
`baseClass P` is extrapolable over `𝒳`, then `perturbedClass P T` is extrapolable over `𝒳`. -/
theorem thm_extrap_of_zero_sce {𝓧 𝓥 Θ : Type*} [MeasurableSpace 𝓧]
    [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓥] (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧)
    [∀ θ, IsMarkovKernel (P θ)] [IsMarkovKernel T] {𝒳 : Set 𝓧}
    (hSCE : AssumpZeroSCE P T 𝒳) (hextrap : IsExtrapolable (baseClass P) 𝒳) :
    IsExtrapolable (perturbedClass P T) 𝒳 := by
  rw [isExtrapolable_def]
  intro δ hδ
  refine le_antisymm ?_ (extrapUncertainty_nonneg _ _ _)
  have hle := thm_extrap_perturb_part_ii P T 𝒳 hδ.le
  have hbase : extrapUncertaintyE (baseClass P) 𝒳 (rhoTE T 𝒳 δ) = 0 :=
    hextrap.extrapUncertaintyE_eq_zero (fun _ hM ↦ isMarkovKernel_of_mem_baseClass hM) _
  have hcost : perturbationCost P T 𝒳 δ = 0 := (assumpZeroSCE_iff P T 𝒳).mp hSCE δ hδ
  linarith

/-- Adaptivity under unique identifiability: if `AssumpUI P T 𝒳` holds and `baseClass P` is
extrapolable over `𝒳`, then `perturbedClass P T` is extrapolable over `𝒳`. -/
theorem thm_simple_extrap_feature_map {𝓧 𝓥 Θ : Type*} [MeasurableSpace 𝓧]
    [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓥] (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧)
    [∀ θ, IsMarkovKernel (P θ)] [IsMarkovKernel T] {𝒳 : Set 𝓧} (hUI : AssumpUI P T 𝒳)
    (hextrap : IsExtrapolable (baseClass P) 𝒳) :
    IsExtrapolable (perturbedClass P T) 𝒳 :=
  thm_extrap_of_zero_sce P T (lemma_ui_imply_zero_cost P T 𝒳 hUI) hextrap

/-- Nonnegativity of the Dobrushin coefficient `ProbabilityTheory.dobrushinCoeff T`. -/
lemma dobrushinCoeff_nonneg {𝓧 𝓨 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    (T : Kernel 𝓧 𝓨) : 0 ≤ ProbabilityTheory.dobrushinCoeff T :=
  ProbabilityTheory.dobrushinCoeff_nonneg T

/-- Pairwise normalized total-variation bound by the Dobrushin coefficient. -/
theorem tvMetric_le_dobrushinCoeff {𝓧 𝓨 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    (T : Kernel 𝓧 𝓨) [IsMarkovKernel T] (x x' : 𝓧) :
    tvMetric (T x) (T x') ≤ ProbabilityTheory.dobrushinCoeff T := by
  rw [tvMetric_def, MeasureTheory.normTvDist_apply]
  linarith [ProbabilityTheory.tvDist_le_two_mul_dobrushinCoeff T x x']

/-- Upper bound on the Dobrushin coefficient from a uniform pairwise `tvMetric` bound. -/
theorem dobrushinCoeff_le_of_forall {𝓧 𝓨 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    {T : Kernel 𝓧 𝓨} [IsMarkovKernel T] {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x x' : 𝓧, tvMetric (T x) (T x') ≤ c) :
    ProbabilityTheory.dobrushinCoeff T ≤ c := by
  refine (ProbabilityTheory.dobrushinCoeff_le_iff hc).mpr fun x x' ↦ ?_
  have htv := h x x'
  rw [tvMetric_def, MeasureTheory.normTvDist_apply] at htv
  linarith

/-- Global extrapolation contraction bound: under unique identifiability `AssumpUI P T 𝒳` and
nonempty training support `𝒳`, the global extrapolation uncertainty of `perturbedClass P T` is
bounded by `2 * ProbabilityTheory.dobrushinCoeff T * globalExtrapUncertainty (baseClass P) 𝒳`. -/
theorem thm_contraction_global_extrap {𝓧 𝓥 Θ : Type*} [MeasurableSpace 𝓧]
    [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓥] (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧)
    [∀ θ, IsMarkovKernel (P θ)] [IsMarkovKernel T] {𝒳 : Set 𝓧} (h𝒳 : 𝒳.Nonempty)
    (hUI : AssumpUI P T 𝒳) :
    globalExtrapUncertainty (perturbedClass P T) 𝒳 ≤
      2 * ProbabilityTheory.dobrushinCoeff T * globalExtrapUncertainty (baseClass P) 𝒳 := by
  set M : ℝ := globalExtrapUncertainty (baseClass P) 𝒳
  have hM_nonneg : 0 ≤ M := globalExtrapUncertainty_nonneg (baseClass P) 𝒳
  have hα_nonneg : 0 ≤ ProbabilityTheory.dobrushinCoeff T :=
    ProbabilityTheory.dobrushinCoeff_nonneg T
  have hC : 0 ≤ 2 * ProbabilityTheory.dobrushinCoeff T * M :=
    mul_nonneg (mul_nonneg (by norm_num) hα_nonneg) hM_nonneg
  refine globalExtrapUncertainty_le_of_forall hC fun x' Q hQ Q' hQ' hEq ↦ ?_
  obtain ⟨θ, rfl⟩ := (mem_perturbedClass_iff P T Q).mp hQ
  obtain ⟨θ', rfl⟩ := (mem_perturbedClass_iff P T Q').mp hQ'
  obtain ⟨x₀, hx₀⟩ := h𝒳
  have hBaseEq : ∀ x ∈ 𝒳, tvMetric (P θ x) (P θ' x) = 0 :=
    (assumpUI_iff P T 𝒳).mp hUI θ θ' hEq
  have hbound : ∀ y : 𝓧, tvMetric (P θ y) (P θ' y) ≤ M := fun y ↦
    tvMetric_le_globalExtrapUncertainty (fun _ h ↦ isMarkovKernel_of_mem_baseClass h)
      ((mem_baseClass_iff P _).mpr ⟨θ, rfl⟩) ((mem_baseClass_iff P _).mpr ⟨θ', rfl⟩) hBaseEq
  have hEq₀ := hEq x₀ hx₀
  rw [perturbedKernel_def, perturbedKernel_def] at hEq₀ ⊢
  calc
    tvMetric ((P θ ∘ₖ T) x') ((P θ' ∘ₖ T) x')
      ≤ 2 * M * tvMetric (T x') (T x₀) := tvMetric_comp_right_le_mul hM_nonneg hbound hEq₀
    _ ≤ 2 * M * ProbabilityTheory.dobrushinCoeff T :=
        mul_le_mul_of_nonneg_left (tvMetric_le_dobrushinCoeff T x' x₀)
          (mul_nonneg (by norm_num) hM_nonneg)
    _ = 2 * ProbabilityTheory.dobrushinCoeff T * M := by ring

/-- Base-independent robustness constant `etaT T 𝒳 δ` depending only on the perturber `T`,
support `𝒳`, and radius `δ`. -/
noncomputable def robustnessConst {𝓧 : Type*} [MeasurableSpace 𝓧] [PseudoMetricSpace 𝓧]
    (T : Kernel 𝓧 𝓧) (𝒳 : Set 𝓧) (δ : ℝ) : ℝ :=
  etaT T 𝒳 δ

/-- Definitional unfolding of `robustnessConst`. -/
lemma robustnessConst_def {𝓧 : Type*} [MeasurableSpace 𝓧] [PseudoMetricSpace 𝓧]
    (T : Kernel 𝓧 𝓧) (𝒳 : Set 𝓧) (δ : ℝ) :
    robustnessConst T 𝒳 δ = etaT T 𝒳 δ := by
  rfl

/-- Nonnegativity of `robustnessConst`. -/
lemma robustnessConst_nonneg {𝓧 : Type*} [MeasurableSpace 𝓧] [PseudoMetricSpace 𝓧]
    (T : Kernel 𝓧 𝓧) (𝒳 : Set 𝓧) (δ : ℝ) :
    0 ≤ robustnessConst T 𝒳 δ := by
  rw [robustnessConst_def]
  exact etaT_nonneg T 𝒳 δ

/-- Base-independent robustness: there exists a constant `C` equal to `robustnessConst T 𝒳 δ`
(independent of any base model family `P`) such that
`extrapUncertainty (perturbedClass P T) 𝒳 δ ≤ 2 * C` for every family `P` of Markov kernels. -/
theorem thm_just_perturb {𝓧 𝓥 Θ : Type*} [MeasurableSpace 𝓧] [PseudoMetricSpace 𝓧]
    [MeasurableSpace 𝓥] (T : Kernel 𝓧 𝓧) [IsMarkovKernel T] {𝒳 : Set 𝓧}
    (h𝒳 : 𝒳.Nonempty) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ C : ℝ, C = robustnessConst T 𝒳 δ ∧
      ∀ (P : Θ → Kernel 𝓧 𝓥) [∀ θ, IsMarkovKernel (P θ)],
        extrapUncertainty (perturbedClass P T) 𝒳 δ ≤ 2 * C := by
  refine ⟨robustnessConst T 𝒳 δ, rfl, fun P _ ↦ ?_⟩
  rw [robustnessConst_def]
  exact thm_extrap_perturb_part_i P T h𝒳 hδ

/-- Explicit robustness upper bound
`extrapUncertainty (perturbedClass P T) 𝒳 δ ≤ 2 * robustnessConst T 𝒳 δ`. -/
theorem thm_just_perturb_le {𝓧 𝓥 Θ : Type*} [MeasurableSpace 𝓧] [PseudoMetricSpace 𝓧]
    [MeasurableSpace 𝓥] (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧)
    [∀ θ, IsMarkovKernel (P θ)] [IsMarkovKernel T] {𝒳 : Set 𝓧} (h𝒳 : 𝒳.Nonempty)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    extrapUncertainty (perturbedClass P T) 𝒳 δ ≤ 2 * robustnessConst T 𝒳 δ := by
  rw [robustnessConst_def]
  exact thm_extrap_perturb_part_i P T h𝒳 hδ

/-- Extrapolability under shared-witness sufficient perturbation for hierarchically factored
models `P θ = g θ ∘ₖ T θ`. -/
theorem thm_extrap_class_charac {𝓧 𝓥 Θ : Type*} [MeasurableSpace 𝓧]
    [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓥] (P g : Θ → Kernel 𝓧 𝓥)
    (T : Θ → Kernel 𝓧 𝓧) (hP : ∀ θ, P θ = g θ ∘ₖ T θ) {𝒳 : Set 𝓧}
    (hSP : AssumpSPShared T 𝒳) :
    IsExtrapolable (Set.range P) 𝒳 := by
  rw [isExtrapolable_def]
  intro δ hδ
  refine le_antisymm ?_ (extrapUncertainty_nonneg _ _ _)
  rw [extrapUncertainty_def]
  refine extrapUncertaintyE_le_of_forall le_rfl fun x' hx' Q hQ Q' hQ' hEq ↦ ?_
  obtain ⟨θ, rfl⟩ := hQ
  obtain ⟨θ', rfl⟩ := hQ'
  have hx'_real : supportDist x' 𝒳 ≤ δ := (eSupportDist_le_ofReal_iff hδ.le).mp hx'
  obtain ⟨x₀, hx₀, hT⟩ := (assumpSPShared_iff T 𝒳).mp hSP δ hδ x' hx'_real
  have h1 : P θ x' = P θ x₀ := by
    rw [hP θ, Kernel.comp_apply, Kernel.comp_apply, hT θ]
  have h2 : P θ' x' = P θ' x₀ := by
    rw [hP θ', Kernel.comp_apply, Kernel.comp_apply, hT θ']
  rw [h1, h2, hEq x₀ hx₀]

/-- Fixed-radius vanishing of `extrapUncertainty (perturbedClass P T) 𝒳 δ` under
`AssumpSPPerturb T 𝒳 δ`. -/
theorem extrapUncertainty_perturbedClass_eq_zero_of_assumpSPPerturb {𝓧 𝓥 Θ : Type*}
    [MeasurableSpace 𝓧] [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓥]
    (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧) {𝒳 : Set 𝓧} {δ : ℝ} (hδ : 0 ≤ δ)
    (hSP : AssumpSPPerturb T 𝒳 δ) :
    extrapUncertainty (perturbedClass P T) 𝒳 δ = 0 := by
  refine le_antisymm ?_ (extrapUncertainty_nonneg _ _ _)
  rw [extrapUncertainty_def]
  refine extrapUncertaintyE_le_of_forall le_rfl fun x' hx' Q hQ Q' hQ' hEq ↦ ?_
  obtain ⟨θ, rfl⟩ := (mem_perturbedClass_iff P T Q).mp hQ
  obtain ⟨θ', rfl⟩ := (mem_perturbedClass_iff P T Q').mp hQ'
  have hx'_real : supportDist x' 𝒳 ≤ δ := (eSupportDist_le_ofReal_iff hδ).mp hx'
  obtain ⟨x₀, hx₀, hT⟩ := (assumpSPPerturb_iff T 𝒳 δ).mp hSP x' hx'_real
  have h1 : perturbedKernel P T θ x' = perturbedKernel P T θ x₀ := by
    rw [perturbedKernel_apply, perturbedKernel_apply, hT]
  have h2 : perturbedKernel P T θ' x' = perturbedKernel P T θ' x₀ := by
    rw [perturbedKernel_apply, perturbedKernel_apply, hT]
  rw [h1, h2, hEq x₀ hx₀]

/-- Extrapolability of `perturbedClass P T` when `T` satisfies sufficient perturbation at every
positive radius. -/
theorem thm_extrap_class_charac_perturb {𝓧 𝓥 Θ : Type*} [MeasurableSpace 𝓧]
    [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓥] (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧)
    {𝒳 : Set 𝓧} (hSP : ∀ δ > 0, AssumpSPPerturb T 𝒳 δ) :
    IsExtrapolable (perturbedClass P T) 𝒳 := by
  have hSPShared : AssumpSPShared (fun _ : Θ ↦ T) 𝒳 :=
    (assumpSPShared_iff _ 𝒳).mpr fun δ hδ x' hx' ↦ by
      obtain ⟨x₀, hx₀, hT⟩ := (assumpSPPerturb_iff T 𝒳 δ).mp (hSP δ hδ) x' hx'
      exact ⟨x₀, hx₀, fun _ ↦ hT⟩
  rw [perturbedClass_def]
  exact thm_extrap_class_charac (perturbedKernel P T) P (fun _ ↦ T)
    (fun θ ↦ perturbedKernel_def P T θ) hSPShared

/-- Double robustness: `perturbedClass P T` is extrapolable over `𝒳` whenever either
unique identifiability holds and `baseClass P` is extrapolable, or `T` satisfies sufficient
perturbation at every positive radius. -/
theorem coro_dr {𝓧 𝓥 Θ : Type*} [MeasurableSpace 𝓧] [PseudoMetricSpace 𝓧]
    [MeasurableSpace 𝓥] (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧)
    [∀ θ, IsMarkovKernel (P θ)] [IsMarkovKernel T] {𝒳 : Set 𝓧}
    (h : (AssumpUI P T 𝒳 ∧ IsExtrapolable (baseClass P) 𝒳) ∨
      (∀ δ > 0, AssumpSPPerturb T 𝒳 δ)) :
    IsExtrapolable (perturbedClass P T) 𝒳 := by
  rcases h with ⟨hUI, hextrap⟩ | hSP
  · exact thm_simple_extrap_feature_map P T hUI hextrap
  · exact thm_extrap_class_charac_perturb P T hSP

end AdaptivityRobustnessExtrapolability

section PartitionAndExtensions

/-- A covering family of source domains `{D i}` on each of which `T` is constant and which each
intersect `𝒳` nonemptily satisfies `AssumpSPPerturb T 𝒳 δ` for all `δ : ℝ`. -/
theorem assumpSPPerturb_of_partition {𝓧 I : Type*} [MeasurableSpace 𝓧]
    [PseudoMetricSpace 𝓧] (T : Kernel 𝓧 𝓧) {𝒳 : Set 𝓧} (D : I → Set 𝓧)
    (hcover : ∀ x, ∃ i, x ∈ D i) (hconst : ∀ i x y, x ∈ D i → y ∈ D i → T x = T y)
    (hne : ∀ i, (𝒳 ∩ D i).Nonempty) (δ : ℝ) :
    AssumpSPPerturb T 𝒳 δ := by
  rw [assumpSPPerturb_iff]
  intro x' _
  obtain ⟨i, hi⟩ := hcover x'
  obtain ⟨x₀, hx₀𝒳, hx₀D⟩ := hne i
  exact ⟨x₀, hx₀𝒳, hconst i x' x₀ hi hx₀D⟩

/-- Source-domain partition criterion for extrapolability of `perturbedClass P T`. -/
theorem extrapolable_perturbedClass_of_partition {𝓧 𝓥 Θ I : Type*} [MeasurableSpace 𝓧]
    [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓥] (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧)
    {𝒳 : Set 𝓧} (D : I → Set 𝓧) (hcover : ∀ x, ∃ i, x ∈ D i)
    (hconst : ∀ i x y, x ∈ D i → y ∈ D i → T x = T y)
    (hne : ∀ i, (𝒳 ∩ D i).Nonempty) :
    IsExtrapolable (perturbedClass P T) 𝒳 :=
  thm_extrap_class_charac_perturb P T fun δ _ ↦
    assumpSPPerturb_of_partition T D hcover hconst hne δ

/-- Relaxed-support sufficient perturbation over a nonempty subset `𝒮 ⊆ 𝒳` forces vanishing
extrapolation uncertainty `extrapUncertainty (perturbedClass P T) 𝒮 δ = 0`. -/
theorem rem_relaxed_support_extrap {𝓧 𝓥 Θ : Type*} [MeasurableSpace 𝓧]
    [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓥] (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧)
    {𝒮 𝒳 : Set 𝓧} (hsub : 𝒮 ⊆ 𝒳) (h𝒮 : 𝒮.Nonempty) {δ : ℝ} (hδ : 0 ≤ δ)
    (hrelax : ∀ x', supportDist x' 𝒳 ≤ δ → ∃ x₀ ∈ 𝒮, T x' = T x₀) :
    extrapUncertainty (perturbedClass P T) 𝒮 δ = 0 := by
  have hSP : AssumpSPPerturb T 𝒮 δ := (assumpSPPerturb_iff T 𝒮 δ).mpr fun x' hx' ↦ by
    have hle : supportDist x' 𝒳 ≤ supportDist x' 𝒮 := by
      rw [supportDist_def, supportDist_def]
      exact Metric.infDist_le_infDist_of_subset hsub h𝒮
    exact hrelax x' (hle.trans hx')
  exact extrapUncertainty_perturbedClass_eq_zero_of_assumpSPPerturb P T hδ hSP

/-- Generalized extrapolability under shared-witness sufficient perturbation with respect to any
nonnegative measure discrepancy `D : Measure 𝓥 → Measure 𝓥 → ℝ`. -/
theorem rem_gen_extrap_of_assumpSP {𝓧 𝓥 Θ : Type*} [MeasurableSpace 𝓧]
    [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓥] (D : Measure 𝓥 → Measure 𝓥 → ℝ)
    (hD_nonneg : ∀ μ ν, 0 ≤ D μ ν) (P g : Θ → Kernel 𝓧 𝓥) (T : Θ → Kernel 𝓧 𝓧)
    (hP : ∀ θ, P θ = g θ ∘ₖ T θ) {𝒳 : Set 𝓧} (hSP : AssumpSPShared T 𝒳) :
    IsGenExtrapolable D (Set.range P) 𝒳 := by
  rw [isGenExtrapolable_iff]
  intro δ hδ
  rw [genExtrapUncertainty_def]
  refine le_antisymm ?_ (genExtrapUncertaintyE_nonneg hD_nonneg (Set.range P) 𝒳 _)
  refine genExtrapUncertaintyE_le_of_forall le_rfl fun x' hx' Q hQ Q' hQ' hEq ↦ ?_
  obtain ⟨θ, rfl⟩ := hQ
  obtain ⟨θ', rfl⟩ := hQ'
  have hx'_real : supportDist x' 𝒳 ≤ δ := (eSupportDist_le_ofReal_iff hδ.le).mp hx'
  obtain ⟨x₀, hx₀, hT⟩ := (assumpSPShared_iff T 𝒳).mp hSP δ hδ x' hx'_real
  have h1 : P θ x' = P θ x₀ := by
    rw [hP θ, Kernel.comp_apply, Kernel.comp_apply, hT θ]
  have h2 : P θ' x' = P θ' x₀ := by
    rw [hP θ', Kernel.comp_apply, Kernel.comp_apply, hT θ']
  rw [h1, h2, hEq x₀ hx₀]

/-- Generalized extrapolability of `perturbedClass P T` under `AssumpSPPerturb` with respect to
any nonnegative measure discrepancy `D`. -/
theorem rem_gen_extrap_of_assumpSPPerturb {𝓧 𝓥 Θ : Type*} [MeasurableSpace 𝓧]
    [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓥] (D : Measure 𝓥 → Measure 𝓥 → ℝ)
    (hD_nonneg : ∀ μ ν, 0 ≤ D μ ν) (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧)
    {𝒳 : Set 𝓧} (hSP : ∀ δ > 0, AssumpSPPerturb T 𝒳 δ) :
    IsGenExtrapolable D (perturbedClass P T) 𝒳 := by
  have hSPShared : AssumpSPShared (fun _ : Θ ↦ T) 𝒳 :=
    (assumpSPShared_iff _ 𝒳).mpr fun δ hδ x' hx' ↦ by
      obtain ⟨x₀, hx₀, hT⟩ := (assumpSPPerturb_iff T 𝒳 δ).mp (hSP δ hδ) x' hx'
      exact ⟨x₀, hx₀, fun _ ↦ hT⟩
  rw [perturbedClass_def]
  exact rem_gen_extrap_of_assumpSP D hD_nonneg (perturbedKernel P T) P (fun _ ↦ T)
    (fun θ ↦ perturbedKernel_def P T θ) hSPShared

/-- Generalized adaptivity under `AssumpUI` for any bounded, definite nonnegative measure
discrepancy `D : Measure 𝓥 → Measure 𝓥 → ℝ`. -/
theorem rem_gen_extrap_of_assumpUI {𝓧 𝓥 Θ : Type*} [MeasurableSpace 𝓧]
    [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓥] (D : Measure 𝓥 → Measure 𝓥 → ℝ)
    (hD_nonneg : ∀ μ ν, 0 ≤ D μ ν)
    (hD_eq_zero : ∀ μ ν : Measure 𝓥,
      IsProbabilityMeasure μ → IsProbabilityMeasure ν → (D μ ν = 0 ↔ μ = ν))
    (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧) [∀ θ, IsMarkovKernel (P θ)]
    [IsMarkovKernel T] {𝒳 : Set 𝓧} {B : ℝ}
    (hB : ∀ θ θ' x', D (P θ x') (P θ' x') ≤ B)
    (hUI : ∀ θ θ',
      (∀ x ∈ 𝒳, D (perturbedKernel P T θ x) (perturbedKernel P T θ' x) = 0) →
        ∀ x ∈ 𝒳, D (P θ x) (P θ' x) = 0)
    (hextrap : IsGenExtrapolable D (baseClass P) 𝒳) :
    IsGenExtrapolable D (perturbedClass P T) 𝒳 := by
  rw [isGenExtrapolable_iff]
  intro δ _
  rw [genExtrapUncertainty_def]
  refine le_antisymm ?_ (genExtrapUncertaintyE_nonneg hD_nonneg (perturbedClass P T) 𝒳 _)
  refine genExtrapUncertaintyE_le_of_forall le_rfl fun x' _ Q hQ Q' hQ' hEq ↦ ?_
  obtain ⟨θ, rfl⟩ := (mem_perturbedClass_iff P T Q).mp hQ
  obtain ⟨θ', rfl⟩ := (mem_perturbedClass_iff P T Q').mp hQ'
  have hBaseEq : ∀ x ∈ 𝒳, D (P θ x) (P θ' x) = 0 := hUI θ θ' hEq
  have hPt : ∀ y, P θ y = P θ' y := fun y ↦ by
    let δ' : ℝ := max 1 (supportDist y 𝒳)
    have hδ'_pos : 0 < δ' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hy' : eSupportDist y 𝒳 ≤ ENNReal.ofReal δ' :=
      (eSupportDist_le_ofReal_iff hδ'_pos.le).mpr (le_max_right _ _)
    have hB_base : ∀ Q₁ ∈ baseClass P, ∀ Q₂ ∈ baseClass P, ∀ z, D (Q₁ z) (Q₂ z) ≤ B := by
      intro Q₁ hQ₁ Q₂ hQ₂ z
      obtain ⟨γ₁, rfl⟩ := (mem_baseClass_iff P Q₁).mp hQ₁
      obtain ⟨γ₂, rfl⟩ := (mem_baseClass_iff P Q₂).mp hQ₂
      exact hB γ₁ γ₂ z
    have hle := metric_le_genExtrapUncertaintyE hB_base hy'
      ((mem_baseClass_iff P _).mpr ⟨θ, rfl⟩) ((mem_baseClass_iff P _).mpr ⟨θ', rfl⟩)
      hBaseEq
    have hex : genExtrapUncertaintyE D (baseClass P) 𝒳 (ENNReal.ofReal δ') = 0 := by
      rw [← genExtrapUncertainty_def]
      exact (isGenExtrapolable_iff D (baseClass P) 𝒳).mp hextrap δ' hδ'_pos
    rw [hex] at hle
    have hzero : D (P θ y) (P θ' y) = 0 := le_antisymm hle (hD_nonneg _ _)
    exact (hD_eq_zero (P θ y) (P θ' y) inferInstance inferInstance).mp hzero
  have hKer : P θ = P θ' := Kernel.ext hPt
  have hPertEq : perturbedKernel P T θ x' = perturbedKernel P T θ' x' := by
    rw [perturbedKernel_def, perturbedKernel_def, hKer]
  rw [hPertEq]
  exact ((hD_eq_zero _ _ inferInstance inferInstance).mpr rfl).le

end PartitionAndExtensions

end Papers.arxiv_2605_04344
