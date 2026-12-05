module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. J. Font, S. Macario, M. Sanchis, "A
   general framework for level continuous fuzzy-valued functions", arXiv:2603.26854 (v1),
   https://arxiv.org/abs/2603.26854, DOI: https://doi.org/10.22111/ijfs.2026.52126.9197.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_26854.FuzzyNumber
public import Papers.arxiv_2603_26854.Topologies
public import Papers.arxiv_2603_26854.LeftContCont
public import Papers.arxiv_2603_26854.RightLimits

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Parametric Representation and Isometric Cone Embedding of $C(K, \mathbb{E}^1_\ell)$

This module formalizes Section 3 and the main embedding theorem of Section 4 (Theorem 4.7) of
Font, Macario, and Sanchis:

1. The Fang–Huang example `fangHuangFuzzyFun : [0, 1] → 𝔼¹` (Example 3.1),
   verifying both its membership formulas and its endpoint formulas, showing that it is
   level-continuous on `[0, 1]` (`∈ C([0, 1], 𝔼¹_ℓ)`) while failing `d_∞`-continuity at `t = 0`
   (`∉ C([0, 1], 𝔼¹_∞)`).
2. The parametric representation `(f₁, f₂)` on `[0, 1] × K` associated to any fuzzy-valued
   function `f : K → 𝔼¹` (Definition 3.2), proving that for every
   `f ∈ C(K, 𝔼¹_ℓ)` both `f₁` and `f₂` belong to `C̄([0, 1] × K)` and satisfy the Goetschel–Voxman
   and cross-section continuity conditions (i)–(v).
3. The supremum metric `D(f, g) = sup_{t ∈ K} d_∞(f(t), g(t))` and cone structure on
   `C(K, 𝔼¹_ℓ)` for compact `K`, and the main embedding theorem (Theorem 4.7): the map `Φ(f) =
   (f₁, f₂)` embeds `(C(K, 𝔼¹_ℓ), D)` isometrically and
   cone-isomorphically onto a closed convex cone of
   `(C̄([0, 1] × K) × C̄([0, 1] × K), D_∞)` inside `B([0, 1] × K) × B([0, 1] × K)`, hence
   `(C(K, 𝔼¹_ℓ), D)` is a complete metric space.

## Main declarations

- `Papers.arxiv_2603_26854.fuzzyLowerRep`, `Papers.arxiv_2603_26854.fuzzyUpperRep`,
  `Papers.arxiv_2603_26854.isLeftContCont_lower_of_continuous_level`,
  `Papers.arxiv_2603_26854.isLeftContCont_upper_of_continuous_level`,
  `Papers.arxiv_2603_26854.continuous_ofGoetschelVoxmanPair_of_isLeftContCont`:
  parametric representation `(f₁, f₂)` of level-continuous functions and its characterization.
- `Papers.arxiv_2603_26854.fangHuangFuzzyFun`,
  `Papers.arxiv_2603_26854.continuous_toFuzzyNumberLevel_fangHuangFuzzyFun`,
  `Papers.arxiv_2603_26854.not_continuousAt_fangHuangFuzzyFun_zero`,
  `Papers.arxiv_2603_26854.exists_levelContinuous_not_distSupContinuous`: Example 3.1.
- `Papers.arxiv_2603_26854.fuzzyLevelFunDist`,
  `Papers.arxiv_2603_26854.instMetricSpaceContinuousMapFuzzyNumberLevel`,
  `Papers.arxiv_2603_26854.fuzzyLevelEmbedding`,
  `Papers.arxiv_2603_26854.fuzzyLevelAmbientEmbedding`,
  `Papers.arxiv_2603_26854.isometry_fuzzyLevelEmbedding`,
  `Papers.arxiv_2603_26854.fuzzyLevelEmbedding_linear_comb`,
  `Papers.arxiv_2603_26854.isClosed_range_fuzzyLevelEmbedding`,
  `Papers.arxiv_2603_26854.convex_range_fuzzyLevelEmbedding`,
  `Papers.arxiv_2603_26854.completeSpace_continuousMapFuzzyNumberLevel`: Theorem 4.7.

## Source correspondence

All references are to `IJFS_postprint.tex` (`arXiv:2603.26854v1`):

- Section 3, Example 3.1 (`\label{ex:levelcont1}`, lines 285–315): `fangHuangFuzzyFun`,
  `fangHuangFuzzyFun_lower`, `fangHuangFuzzyFun_upper`, `fangHuangFuzzyFun_membership_of_pos`,
  `fangHuangFuzzyFun_membership_zero`, `continuous_toFuzzyNumberLevel_fangHuangFuzzyFun`,
  `not_continuousAt_fangHuangFuzzyFun_zero`, `exists_levelContinuous_not_distSupContinuous`.
- Section 3, Definition 3.2 (`\label{f1f2}`, lines 332–341) and properties (i)–(v) (lines 418–444):
  `fuzzyLowerRep`, `fuzzyUpperRep`, `isGoetschelVoxmanPair_fuzzyRep`,
  `continuous_lower_second_of_continuous_level`, `continuous_upper_second_of_continuous_level`,
  `isLeftContCont_lower_of_continuous_level`, `isLeftContCont_upper_of_continuous_level`,
  `continuous_ofGoetschelVoxmanPair_of_isLeftContCont`.
- Section 4, metric `D` (lines 721–729) and Theorem 4.7 (`\label{th:embedding}`, lines 733–782):
  `fuzzyLevelFunDist`, `fuzzyLevelFunDist_eq_iSup_iSup`,
  `instMetricSpaceContinuousMapFuzzyNumberLevel`, `fuzzyLevelEmbedding`,
  `fuzzyLevelAmbientEmbedding`, `isometry_fuzzyLevelEmbedding`,
  `fuzzyLevelEmbedding_injective`, `fuzzyLevelEmbedding_add`,
  `fuzzyLevelEmbedding_smul_nonneg`, `fuzzyLevelEmbedding_linear_comb`,
  `mem_range_fuzzyLevelAmbientEmbedding_iff`, `isClosed_range_fuzzyLevelAmbientEmbedding`,
  `isClosed_range_fuzzyLevelEmbedding`, `convex_range_fuzzyLevelAmbientEmbedding`,
  `convex_range_fuzzyLevelEmbedding`, `completeSpace_continuousMapFuzzyNumberLevel`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_26854

open scoped unitInterval NNReal
open Filter Topology

/-! ### Definition 3.2: Parametric Representation `(f₁, f₂)` of Fuzzy-Valued Functions -/

/-- The lower endpoint representation `f₁(λ, t) = [f(t)^-](λ)` on `[0, 1] × K` associated to a
fuzzy-valued function `f : K → 𝔼¹` (Definition 3.2). -/
@[expose] noncomputable def fuzzyLowerRep {K : Type*} (f : K → FuzzyNumber) (p : I × K) : ℝ :=
  (f p.2).lower p.1

/-- The upper endpoint representation `f₂(λ, t) = [f(t)^+](λ)` on `[0, 1] × K` associated to a
fuzzy-valued function `f : K → 𝔼¹` (Definition 3.2). -/
@[expose] noncomputable def fuzzyUpperRep {K : Type*} (f : K → FuzzyNumber) (p : I × K) : ℝ :=
  (f p.2).upper p.1

/-- Evaluation of `fuzzyLowerRep`. -/
@[simp]
theorem fuzzyLowerRep_apply {K : Type*} (f : K → FuzzyNumber) (lam : I) (t : K) :
    fuzzyLowerRep f (lam, t) = (f t).lower lam :=
  rfl

/-- Evaluation of `fuzzyUpperRep`. -/
@[simp]
theorem fuzzyUpperRep_apply {K : Type*} (f : K → FuzzyNumber) (lam : I) (t : K) :
    fuzzyUpperRep f (lam, t) = (f t).upper lam :=
  rfl

/-- For every `f : K → 𝔼¹` and `t : K`, `(f₁(·, t), f₂(·, t))` satisfies Goetschel–Voxman
conditions (i)–(iv) (Section 3, lines 422–433). -/
theorem isGoetschelVoxmanPair_fuzzyRep {K : Type*} (f : K → FuzzyNumber) (t : K) :
    IsGoetschelVoxmanPair (fun lam : I ↦ fuzzyLowerRep f (lam, t))
      (fun lam : I ↦ fuzzyUpperRep f (lam, t)) :=
  (f t).isGoetschelVoxmanPair_lower_upper

/-- For every level-continuous `f : K → 𝔼¹_ℓ` and every `λ ∈ [0, 1]`, the cross-section
`t ↦ (f t)^-(λ)` is continuous on `K` (Section 3, property (v)). -/
theorem continuous_lower_second_of_continuous_level {K : Type*} [TopologicalSpace K]
    {f : K → FuzzyNumberLevel} (hf : Continuous f) (lam : I) :
    Continuous (fun t : K ↦ (ofFuzzyNumberLevel (f t)).lower lam) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  exact (tendsto_fuzzyNumberLevel_iff.mp hf.continuousAt lam).1

/-- For every level-continuous `f : K → 𝔼¹_ℓ` and every `λ ∈ [0, 1]`, the cross-section
`t ↦ (f t)^+(λ)` is continuous on `K` (Section 3, property (v)). -/
theorem continuous_upper_second_of_continuous_level {K : Type*} [TopologicalSpace K]
    {f : K → FuzzyNumberLevel} (hf : Continuous f) (lam : I) :
    Continuous (fun t : K ↦ (ofFuzzyNumberLevel (f t)).upper lam) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  exact (tendsto_fuzzyNumberLevel_iff.mp hf.continuousAt lam).2

private theorem isJointlyRightContContAt_zero_of_monotone {K : Type*} [TopologicalSpace K]
    {g : I × K → ℝ} (hmono : ∀ s : K, Monotone (fun α : I ↦ g (α, s)))
    (hright0 : ∀ t : K, ContinuousAt (fun α : I ↦ g (α, t)) 0)
    (hcont2 : ∀ lam : I, Continuous (fun s : K ↦ g (lam, s))) (t₀ : K) :
    IsJointlyRightContContAt g 0 t₀ := by
  rw [isJointlyRightContContAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hr0⟩ := Metric.continuousAt_iff.mp (hright0 t₀) (ε / 2) (half_pos hε)
  set d : ℝ := min (δ₁ / 2) (1 / 2)
  have hd_pos : 0 < d := lt_min (half_pos hδ₁) (by norm_num)
  have hd_lt_δ₁ : d < δ₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁)
  have hd_lt_one : d < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let α₀ : I := ⟨d, ⟨le_of_lt hd_pos, le_of_lt hd_lt_one⟩⟩
  have hdist_α₀ : dist α₀ (0 : I) < δ₁ := by
    rw [Subtype.dist_eq, Real.dist_eq]
    have h0 : ((0 : I) : ℝ) = 0 := rfl
    rw [h0, sub_zero, abs_of_pos hd_pos]
    exact hd_lt_δ₁
  have hα₀_close : |g (α₀, t₀) - g (0, t₀)| < ε / 2 := by
    simpa [Real.dist_eq] using hr0 hdist_α₀
  have hV0_open : IsOpen {s : K | |g (0, s) - g (0, t₀)| < ε / 2} :=
    isOpen_lt ((hcont2 0).sub continuous_const).abs continuous_const
  have hV1_open : IsOpen {s : K | |g (α₀, s) - g (α₀, t₀)| < ε / 2} :=
    isOpen_lt ((hcont2 α₀).sub continuous_const).abs continuous_const
  refine ⟨d, hd_pos, {s : K | |g (0, s) - g (0, t₀)| < ε / 2} ∩
      {s : K | |g (α₀, s) - g (α₀, t₀)| < ε / 2},
    hV0_open.inter hV1_open, ⟨by simp [half_pos hε], by simp [half_pos hε]⟩,
    fun α s _ hα_lt ⟨hs0, hs1⟩ ↦ ?_⟩
  have hα_le_α₀ : α ≤ α₀ := by
    change (α : ℝ) ≤ (α₀ : ℝ)
    have h0 : ((0 : I) : ℝ) = 0 := rfl
    dsimp [α₀]
    linarith
  have hlo : g (0, s) ≤ g (α, s) := hmono s (unitInterval.nonneg α)
  have hhi : g (α, s) ≤ g (α₀, s) := hmono s hα_le_α₀
  change |g (0, s) - g (0, t₀)| < ε / 2 at hs0
  change |g (α₀, s) - g (α₀, t₀)| < ε / 2 at hs1
  rcases abs_lt.mp hs0 with ⟨hs0_lo, _⟩
  rcases abs_lt.mp hs1 with ⟨_, hs1_hi⟩
  rcases abs_lt.mp hα₀_close with ⟨_, hα₀_hi⟩
  rw [abs_lt]
  constructor <;> linarith

private theorem isJointlyRightContContAt_zero_of_antitone {K : Type*} [TopologicalSpace K]
    {g : I × K → ℝ} (hanti : ∀ s : K, Antitone (fun α : I ↦ g (α, s)))
    (hright0 : ∀ t : K, ContinuousAt (fun α : I ↦ g (α, t)) 0)
    (hcont2 : ∀ lam : I, Continuous (fun s : K ↦ g (lam, s))) (t₀ : K) :
    IsJointlyRightContContAt g 0 t₀ := by
  rw [isJointlyRightContContAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hr0⟩ := Metric.continuousAt_iff.mp (hright0 t₀) (ε / 2) (half_pos hε)
  set d : ℝ := min (δ₁ / 2) (1 / 2)
  have hd_pos : 0 < d := lt_min (half_pos hδ₁) (by norm_num)
  have hd_lt_δ₁ : d < δ₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁)
  have hd_lt_one : d < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let α₀ : I := ⟨d, ⟨le_of_lt hd_pos, le_of_lt hd_lt_one⟩⟩
  have hdist_α₀ : dist α₀ (0 : I) < δ₁ := by
    rw [Subtype.dist_eq, Real.dist_eq]
    have h0 : ((0 : I) : ℝ) = 0 := rfl
    rw [h0, sub_zero, abs_of_pos hd_pos]
    exact hd_lt_δ₁
  have hα₀_close : |g (α₀, t₀) - g (0, t₀)| < ε / 2 := by
    simpa [Real.dist_eq] using hr0 hdist_α₀
  have hV0_open : IsOpen {s : K | |g (0, s) - g (0, t₀)| < ε / 2} :=
    isOpen_lt ((hcont2 0).sub continuous_const).abs continuous_const
  have hV1_open : IsOpen {s : K | |g (α₀, s) - g (α₀, t₀)| < ε / 2} :=
    isOpen_lt ((hcont2 α₀).sub continuous_const).abs continuous_const
  refine ⟨d, hd_pos, {s : K | |g (0, s) - g (0, t₀)| < ε / 2} ∩
      {s : K | |g (α₀, s) - g (α₀, t₀)| < ε / 2},
    hV0_open.inter hV1_open, ⟨by simp [half_pos hε], by simp [half_pos hε]⟩,
    fun α s _ hα_lt ⟨hs0, hs1⟩ ↦ ?_⟩
  have hα_le_α₀ : α ≤ α₀ := by
    change (α : ℝ) ≤ (α₀ : ℝ)
    have h0 : ((0 : I) : ℝ) = 0 := rfl
    dsimp [α₀]
    linarith
  have hhi : g (α, s) ≤ g (0, s) := hanti s (unitInterval.nonneg α)
  have hlo : g (α₀, s) ≤ g (α, s) := hanti s hα_le_α₀
  change |g (0, s) - g (0, t₀)| < ε / 2 at hs0
  change |g (α₀, s) - g (α₀, t₀)| < ε / 2 at hs1
  rcases abs_lt.mp hs0 with ⟨_, hs0_hi⟩
  rcases abs_lt.mp hs1 with ⟨hs1_lo, _⟩
  rcases abs_lt.mp hα₀_close with ⟨hα₀_lo, _⟩
  rw [abs_lt]
  constructor <;> linarith

/-- For every level-continuous `f : K → 𝔼¹_ℓ`, the lower endpoint representation
`f₁(λ, t) = (f t)^-(λ)` belongs to `C̄([0, 1] × K)` (Section 4, lines 524–531). -/
theorem isLeftContCont_lower_of_continuous_level {K : Type*} [TopologicalSpace K]
    {f : K → FuzzyNumberLevel} (hf : Continuous f) :
    IsLeftContCont (fun p : I × K ↦ (ofFuzzyNumberLevel (f p.2)).lower p.1) := by
  have hmono : MonotoneInFirst (fun p : I × K ↦ (ofFuzzyNumberLevel (f p.2)).lower p.1) :=
    monotoneInFirst_iff.mpr fun t ↦ Or.inl (ofFuzzyNumberLevel (f t)).monotone_lower
  have hsep : IsSeparatelyLeftContCont
      (fun p : I × K ↦ (ofFuzzyNumberLevel (f p.2)).lower p.1) :=
    isSeparatelyLeftContCont_iff.mpr
      ⟨fun t lam hlam ↦ (ofFuzzyNumberLevel (f t)).continuousWithinAt_lower_Iic hlam,
       fun lam _ ↦ continuous_lower_second_of_continuous_level hf lam⟩
  rw [isLeftContCont_iff]
  refine ⟨fun lam t hlam ↦ jointlyLeftContContAt_of_separately hsep hmono hlam t, ?_, hmono⟩
  exact isJointlyRightContContAt_zero_of_monotone
    (fun s ↦ (ofFuzzyNumberLevel (f s)).monotone_lower)
    (fun t ↦ (ofFuzzyNumberLevel (f t)).continuousAt_lower_zero)
    (continuous_lower_second_of_continuous_level hf)

/-- For every level-continuous `f : K → 𝔼¹_ℓ`, the upper endpoint representation
`f₂(λ, t) = (f t)^+(λ)` belongs to `C̄([0, 1] × K)` (Section 4, lines 524–531). -/
theorem isLeftContCont_upper_of_continuous_level {K : Type*} [TopologicalSpace K]
    {f : K → FuzzyNumberLevel} (hf : Continuous f) :
    IsLeftContCont (fun p : I × K ↦ (ofFuzzyNumberLevel (f p.2)).upper p.1) := by
  have hmono : MonotoneInFirst (fun p : I × K ↦ (ofFuzzyNumberLevel (f p.2)).upper p.1) :=
    monotoneInFirst_iff.mpr fun t ↦ Or.inr (ofFuzzyNumberLevel (f t)).antitone_upper
  have hsep : IsSeparatelyLeftContCont
      (fun p : I × K ↦ (ofFuzzyNumberLevel (f p.2)).upper p.1) :=
    isSeparatelyLeftContCont_iff.mpr
      ⟨fun t lam hlam ↦ (ofFuzzyNumberLevel (f t)).continuousWithinAt_upper_Iic hlam,
       fun lam _ ↦ continuous_upper_second_of_continuous_level hf lam⟩
  rw [isLeftContCont_iff]
  refine ⟨fun lam t hlam ↦ jointlyLeftContContAt_of_separately hsep hmono hlam t, ?_, hmono⟩
  exact isJointlyRightContContAt_zero_of_antitone
    (fun s ↦ (ofFuzzyNumberLevel (f s)).antitone_upper)
    (fun t ↦ (ofFuzzyNumberLevel (f t)).continuousAt_upper_zero)
    (continuous_upper_second_of_continuous_level hf)

/-- Converse reconstruction: any pair `(u, v)` of functions in `C̄([0, 1] × K)` whose vertical
sections `(u(·, t), v(·, t))` satisfy Goetschel–Voxman conditions for every `t : K` defines a
level-continuous fuzzy-valued function `K → 𝔼¹_ℓ`. -/
theorem continuous_ofGoetschelVoxmanPair_of_isLeftContCont {K : Type*} [TopologicalSpace K]
    {u v : I × K → ℝ} (hu : IsLeftContCont u) (hv : IsLeftContCont v)
    (hgv : ∀ t : K, IsGoetschelVoxmanPair (fun lam : I ↦ u (lam, t)) (fun lam : I ↦ v (lam, t))) :
    Continuous (fun t : K ↦ toFuzzyNumberLevel (ofGoetschelVoxmanPair (hgv t))) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [ContinuousAt, tendsto_fuzzyNumberLevel_iff]
  intro lam
  constructor
  · have heq : (fun t : K ↦
        (ofFuzzyNumberLevel (toFuzzyNumberLevel (ofGoetschelVoxmanPair (hgv t)))).lower lam) =
        fun t : K ↦ u (lam, t) := by
      ext t
      rw [ofFuzzyNumberLevel_toFuzzyNumberLevel, ofGoetschelVoxmanPair_lower]
    rw [heq, ofFuzzyNumberLevel_toFuzzyNumberLevel, ofGoetschelVoxmanPair_lower]
    exact (hu.continuous_second lam).tendsto t₀
  · have heq : (fun t : K ↦
        (ofFuzzyNumberLevel (toFuzzyNumberLevel (ofGoetschelVoxmanPair (hgv t)))).upper lam) =
        fun t : K ↦ v (lam, t) := by
      ext t
      rw [ofFuzzyNumberLevel_toFuzzyNumberLevel, ofGoetschelVoxmanPair_upper]
    rw [heq, ofFuzzyNumberLevel_toFuzzyNumberLevel, ofGoetschelVoxmanPair_upper]
    exact (hv.continuous_second lam).tendsto t₀

/-! ### Example 3.1: Fang–Huang Level-Continuous Function Not $d_\infty$-Continuous -/

private theorem isGoetschelVoxmanPair_fangHuang (t : I) :
    IsGoetschelVoxmanPair (fun lam : I ↦ fangHuangLowerGrid (lam, t)) (fun _ : I ↦ (1 : ℝ)) where
  monotone_lower lam₁ lam₂ hle := by
    dsimp only
    by_cases h1 : (lam₁ : ℝ) ≤ 1 / 2
    · rw [fangHuangLowerGrid_of_le_half h1 t]
      by_cases h2 : (lam₂ : ℝ) ≤ 1 / 2
      · rw [fangHuangLowerGrid_of_le_half h2 t]
      · push Not at h2
        by_cases ht0 : (t : ℝ) = 0
        · have ht_eq : t = 0 := Subtype.ext ht0
          subst ht_eq
          rw [fangHuangLowerGrid_of_gt_zero h2]
          exact zero_le_one
        · have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
          rw [fangHuangLowerGrid_of_gt_pos h2 ht_pos]
          exact Real.rpow_nonneg (by linarith) _
    · push Not at h1
      have h2 : (1 : ℝ) / 2 < (lam₂ : ℝ) := lt_of_lt_of_le h1 (Subtype.coe_le_coe.mpr hle)
      by_cases ht0 : (t : ℝ) = 0
      · have ht_eq : t = 0 := Subtype.ext ht0
        subst ht_eq
        rw [fangHuangLowerGrid_of_gt_zero h1, fangHuangLowerGrid_of_gt_zero h2]
      · have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
        rw [fangHuangLowerGrid_of_gt_pos h1 ht_pos, fangHuangLowerGrid_of_gt_pos h2 ht_pos]
        exact Real.rpow_le_rpow (by linarith) (by linarith [Subtype.coe_le_coe.mpr hle]) t.2.1
  antitone_upper _ _ _ := le_rfl
  leftCont_lower {lam} _ := by
    by_cases hle : (lam : ℝ) ≤ 1 / 2
    · have hev : (fun α : I ↦ fangHuangLowerGrid (α, t)) =ᶠ[nhdsWithin lam (Set.Iic lam)]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with α hα
        exact fangHuangLowerGrid_of_le_half (le_trans (Subtype.coe_le_coe.mpr hα) hle) t
      exact continuousWithinAt_const.congr_of_eventuallyEq hev
        (fangHuangLowerGrid_of_le_half hle t)
    · push Not at hle
      have hopen : IsOpen {α : I | (1 : ℝ) / 2 < (α : ℝ)} :=
        isOpen_lt continuous_const continuous_subtype_val
      by_cases ht0 : (t : ℝ) = 0
      · have ht_eq : t = 0 := Subtype.ext ht0
        subst ht_eq
        have hev : (fun α : I ↦ fangHuangLowerGrid (α, (0 : I))) =ᶠ[nhds lam]
            fun _ ↦ (1 : ℝ) := by
          filter_upwards [hopen.mem_nhds hle] with α hα
          exact fangHuangLowerGrid_of_gt_zero hα
        exact (continuousAt_const.congr_of_eventuallyEq hev).continuousWithinAt
      · have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
        have hev : (fun α : I ↦ fangHuangLowerGrid (α, t)) =ᶠ[nhds lam]
            fun α : I ↦ ((α : ℝ) - 1 / 2) ^ (t : ℝ) := by
          filter_upwards [hopen.mem_nhds hle] with α hα
          exact fangHuangLowerGrid_of_gt_pos hα ht_pos
        have hcont : ContinuousAt (fun α : I ↦ ((α : ℝ) - 1 / 2) ^ (t : ℝ)) lam :=
          ((continuous_subtype_val.sub continuous_const).rpow_const
            (fun _ ↦ Or.inr t.2.1)).continuousAt
        exact (hcont.congr_of_eventuallyEq hev).continuousWithinAt
  leftCont_upper _ := continuousWithinAt_const
  rightCont_lower_zero := by
    have hopen : IsOpen {α : I | (α : ℝ) < 1 / 2} :=
      isOpen_lt continuous_subtype_val continuous_const
    have h0 : ((0 : I) : ℝ) < 1 / 2 := by norm_num
    have hev : (fun α : I ↦ fangHuangLowerGrid (α, t)) =ᶠ[nhds (0 : I)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds h0] with α hα
      exact fangHuangLowerGrid_of_le_half (le_of_lt hα) t
    exact continuousAt_const.congr_of_eventuallyEq hev
  rightCont_upper_zero := continuousAt_const
  lower_one_le_upper_one := by
    have h1 : (1 : ℝ) / 2 < ((1 : I) : ℝ) := by norm_num
    by_cases ht0 : (t : ℝ) = 0
    · have ht_eq : t = 0 := Subtype.ext ht0
      subst ht_eq
      rw [fangHuangLowerGrid_of_gt_zero h1]
    · have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
      rw [fangHuangLowerGrid_of_gt_pos h1 ht_pos]
      have hsub : ((1 : I) : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [hsub]
      exact Real.rpow_le_one (by norm_num) (by norm_num) t.2.1

/-- The fuzzy-valued function `f : [0, 1] → 𝔼¹` of Fang and Huang (Example 3.1). -/
noncomputable def fangHuangFuzzyFun (t : I) : FuzzyNumber :=
  ofGoetschelVoxmanPair (isGoetschelVoxmanPair_fangHuang t)

/-- Lower endpoint formula for `fangHuangFuzzyFun`: `f(t)^-(λ) = fangHuangLowerGrid (λ, t)`. -/
@[simp]
theorem fangHuangFuzzyFun_lower (t lam : I) :
    (fangHuangFuzzyFun t).lower lam = fangHuangLowerGrid (lam, t) :=
  congr_fun (ofGoetschelVoxmanPair_lower (isGoetschelVoxmanPair_fangHuang t)) lam

/-- Upper endpoint formula for `fangHuangFuzzyFun`: `f(t)^+(λ) = 1`. -/
@[simp]
theorem fangHuangFuzzyFun_upper (t lam : I) :
    (fangHuangFuzzyFun t).upper lam = 1 :=
  congr_fun (ofGoetschelVoxmanPair_upper (isGoetschelVoxmanPair_fangHuang t)) lam

/-- Membership function formula for `fangHuangFuzzyFun t` when `t ∈ (0, 1]` (Example 3.1,
lines 288–292). -/
theorem fangHuangFuzzyFun_membership_of_pos {t : I} (ht : (0 : ℝ) < (t : ℝ)) (x : ℝ) :
    ((fangHuangFuzzyFun t) x : ℝ) =
      if 0 ≤ x ∧ x ≤ (1 / 2 : ℝ) ^ (t : ℝ) then 1 / 2 + x ^ (1 / (t : ℝ))
      else if (1 / 2 : ℝ) ^ (t : ℝ) < x ∧ x ≤ 1 then 1
      else 0 := by
  have ht0 : (t : ℝ) ≠ 0 := ne_of_gt ht
  let α : I → ℝ := fun lam ↦ fangHuangLowerGrid (lam, t)
  let β : I → ℝ := fun _ ↦ (1 : ℝ)
  change gvMembershipVal α β x = _
  split_ifs with h1 h2
  · have hle_one : (1 / 2 : ℝ) + x ^ (1 / (t : ℝ)) ≤ 1 := by
      have hx_le : x ^ (1 / (t : ℝ)) ≤ ((1 / 2 : ℝ) ^ (t : ℝ)) ^ (1 / (t : ℝ)) :=
        Real.rpow_le_rpow h1.1 h1.2 (by positivity)
      rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel ht0, Real.rpow_one] at hx_le
      linarith
    have hge_half : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) + x ^ (1 / (t : ℝ)) :=
      le_add_of_nonneg_right (Real.rpow_nonneg h1.1 _)
    let lam₀ : I := ⟨1 / 2 + x ^ (1 / (t : ℝ)), ⟨by linarith, hle_one⟩⟩
    refine le_antisymm (csSup_le ⟨0, Set.mem_insert 0 _⟩ ?_) ?_
    · rintro r (rfl | ⟨lam, rfl, hlo, _⟩)
      · linarith
      · by_cases hlam : (lam : ℝ) ≤ 1 / 2
        · linarith
        · push Not at hlam
          have hrpow : ((lam : ℝ) - 1 / 2) ^ (t : ℝ) ≤ x := by
            dsimp [α] at hlo
            rwa [fangHuangLowerGrid_of_gt_pos hlam ht] at hlo
          have hbase : (lam : ℝ) - 1 / 2 ≤ x ^ (1 / (t : ℝ)) := by
            calc (lam : ℝ) - 1 / 2
                = (((lam : ℝ) - 1 / 2) ^ (t : ℝ)) ^ (1 / (t : ℝ)) := by
                    rw [← Real.rpow_mul (by linarith), mul_one_div_cancel ht0, Real.rpow_one]
              _ ≤ x ^ (1 / (t : ℝ)) := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _)
                    hrpow (by positivity)
          linarith
    · refine le_csSup ⟨1, by rintro r (rfl | ⟨lam, rfl, _, _⟩); exacts [zero_le_one, lam.2.2]⟩
        (Set.mem_insert_of_mem _ ⟨lam₀, rfl, ?_, ?_⟩)
      · by_cases hlam : (lam₀ : ℝ) ≤ 1 / 2
        · dsimp [α]
          rw [fangHuangLowerGrid_of_le_half hlam t]
          exact h1.1
        · push Not at hlam
          dsimp [α]
          rw [fangHuangLowerGrid_of_gt_pos hlam ht]
          have hsub : (lam₀ : ℝ) - 1 / 2 = x ^ (1 / (t : ℝ)) := by dsimp [lam₀]; ring
          rw [hsub, ← Real.rpow_mul h1.1, one_div_mul_cancel ht0, Real.rpow_one]
      · dsimp [β]
        exact le_trans h1.2 (Real.rpow_le_one (by norm_num) (by norm_num) t.2.1)
  · refine le_antisymm (gvMembershipVal_le_one α β x) ?_
    refine le_csSup ⟨1, by rintro r (rfl | ⟨lam, rfl, _, _⟩); exacts [zero_le_one, lam.2.2]⟩
      (Set.mem_insert_of_mem _ ⟨1, rfl, ?_, show x ≤ β 1 from h2.2⟩)
    have hgt : (1 : ℝ) / 2 < ((1 : I) : ℝ) := by norm_num
    have hsub : ((1 : I) : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    dsimp [α]
    rw [fangHuangLowerGrid_of_gt_pos hgt ht, hsub]
    exact le_of_lt h2.1
  · have hnot : ¬ (0 ≤ x ∧ x ≤ 1) := by
      intro hx
      by_cases hx_mid : x ≤ (1 / 2 : ℝ) ^ (t : ℝ)
      · exact h1 ⟨hx.1, hx_mid⟩
      · exact h2 ⟨not_le.mp hx_mid, hx.2⟩
    refine le_antisymm (csSup_le ⟨0, Set.mem_insert 0 _⟩ ?_) (gvMembershipVal_nonneg α β x)
    rintro r (rfl | ⟨lam, rfl, hlo, hhi⟩)
    · exact le_rfl
    · exfalso
      apply hnot
      refine ⟨le_trans ?_ hlo, hhi⟩
      by_cases hlam : (lam : ℝ) ≤ 1 / 2
      · dsimp [α]
        rw [fangHuangLowerGrid_of_le_half hlam t]
      · push Not at hlam
        dsimp [α]
        rw [fangHuangLowerGrid_of_gt_pos hlam ht]
        exact Real.rpow_nonneg (by linarith) _

/-- Membership function formula for `fangHuangFuzzyFun 0` (Example 3.1, lines 293–297). -/
theorem fangHuangFuzzyFun_membership_zero (x : ℝ) :
    ((fangHuangFuzzyFun 0) x : ℝ) =
      if 0 ≤ x ∧ x < 1 then 1 / 2
      else if x = 1 then 1
      else 0 := by
  let α : I → ℝ := fun lam ↦ fangHuangLowerGrid (lam, (0 : I))
  let β : I → ℝ := fun _ ↦ (1 : ℝ)
  change gvMembershipVal α β x = _
  split_ifs with h1 h2
  · let lam₀ : I := ⟨1 / 2, by norm_num⟩
    refine le_antisymm (csSup_le ⟨0, Set.mem_insert 0 _⟩ ?_) ?_
    · rintro r (rfl | ⟨lam, rfl, hlo, _⟩)
      · norm_num
      · by_cases hlam : (lam : ℝ) ≤ 1 / 2
        · exact hlam
        · exfalso
          push Not at hlam
          dsimp [α] at hlo
          rw [fangHuangLowerGrid_of_gt_zero hlam] at hlo
          linarith [h1.2]
    · refine le_csSup ⟨1, by rintro r (rfl | ⟨lam, rfl, _, _⟩); exacts [zero_le_one, lam.2.2]⟩
        (Set.mem_insert_of_mem _ ⟨lam₀, rfl, ?_, le_of_lt h1.2⟩)
      have hlam : (lam₀ : ℝ) ≤ 1 / 2 := by norm_num
      dsimp [α]
      rw [fangHuangLowerGrid_of_le_half hlam (0 : I)]
      exact h1.1
  · subst h2
    refine le_antisymm (gvMembershipVal_le_one α β 1) ?_
    refine le_csSup ⟨1, by rintro r (rfl | ⟨lam, rfl, _, _⟩); exacts [zero_le_one, lam.2.2]⟩
      (Set.mem_insert_of_mem _ ⟨1, rfl, ?_, le_rfl⟩)
    have hgt : (1 : ℝ) / 2 < ((1 : I) : ℝ) := by norm_num
    dsimp [α]
    rw [fangHuangLowerGrid_of_gt_zero hgt]
  · have hnot : ¬ (0 ≤ x ∧ x ≤ 1) := by
      intro hx
      rcases eq_or_lt_of_le hx.2 with rfl | hlt
      · exact h2 rfl
      · exact h1 ⟨hx.1, hlt⟩
    refine le_antisymm (csSup_le ⟨0, Set.mem_insert 0 _⟩ ?_) (gvMembershipVal_nonneg α β x)
    rintro r (rfl | ⟨lam, rfl, hlo, hhi⟩)
    · exact le_rfl
    · exfalso
      apply hnot
      refine ⟨le_trans ?_ hlo, hhi⟩
      by_cases hlam : (lam : ℝ) ≤ 1 / 2
      · dsimp [α]
        rw [fangHuangLowerGrid_of_le_half hlam (0 : I)]
      · push Not at hlam
        dsimp [α]
        rw [fangHuangLowerGrid_of_gt_zero hlam]
        exact zero_le_one

/-- Example 3.1: `fangHuangFuzzyFun` is level-continuous on `[0, 1]`. -/
theorem continuous_toFuzzyNumberLevel_fangHuangFuzzyFun :
    Continuous (fun t : I ↦ toFuzzyNumberLevel (fangHuangFuzzyFun t)) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [ContinuousAt, tendsto_fuzzyNumberLevel_iff]
  intro lam
  constructor
  · have heq : (fun t : I ↦
        (ofFuzzyNumberLevel (toFuzzyNumberLevel (fangHuangFuzzyFun t))).lower lam) =
        fun t : I ↦ fangHuangLowerGrid (lam, t) := by
      ext t
      rw [ofFuzzyNumberLevel_toFuzzyNumberLevel, fangHuangFuzzyFun_lower]
    rw [heq, ofFuzzyNumberLevel_toFuzzyNumberLevel, fangHuangFuzzyFun_lower]
    exact (isLeftContCont_fangHuangLowerGrid.continuous_second lam).tendsto t₀
  · have heq : (fun t : I ↦
        (ofFuzzyNumberLevel (toFuzzyNumberLevel (fangHuangFuzzyFun t))).upper lam) =
        fun _ : I ↦ (1 : ℝ) := by
      ext t
      rw [ofFuzzyNumberLevel_toFuzzyNumberLevel, fangHuangFuzzyFun_upper]
    rw [heq, ofFuzzyNumberLevel_toFuzzyNumberLevel, fangHuangFuzzyFun_upper]
    exact tendsto_const_nhds

/-- Example 3.1: `fangHuangFuzzyFun` is not `d_∞`-continuous at `t = 0`. -/
theorem not_continuousAt_fangHuangFuzzyFun_zero :
    ¬ ContinuousAt fangHuangFuzzyFun 0 := by
  intro hc
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hc (1 / 4) (by norm_num)
  set d : ℝ := min (δ / 2) (1 / 2)
  have hd_pos : 0 < d := lt_min (half_pos hδ) (by norm_num)
  have hd_ne : d ≠ 0 := ne_of_gt hd_pos
  have hd_lt_δ : d < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hd_le_half : d ≤ 1 / 2 := min_le_right _ _
  let t : I := ⟨d, ⟨le_of_lt hd_pos, by linarith⟩⟩
  have hdist : dist t (0 : I) < δ := by
    rw [Subtype.dist_eq, Real.dist_eq]
    have h0 : ((0 : I) : ℝ) = 0 := rfl
    rw [h0, sub_zero, abs_of_pos hd_pos]
    exact hd_lt_δ
  have hlt := hball hdist
  set r : ℝ := (1 / 4 : ℝ) ^ (1 / d)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr_le : r ≤ 1 / 4 := by
    have h_exp : 1 ≤ 1 / d := one_le_one_div hd_pos (by linarith)
    calc r = (1 / 4 : ℝ) ^ (1 / d) := rfl
      _ ≤ (1 / 4 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h_exp
      _ = 1 / 4 := Real.rpow_one _
  let lam : I := ⟨1 / 2 + r, ⟨by linarith, by linarith⟩⟩
  have hlam_gt : (1 : ℝ) / 2 < (lam : ℝ) := by
    change (1 : ℝ) / 2 < 1 / 2 + r
    linarith
  have hsub : (lam : ℝ) - 1 / 2 = r := by
    change (1 / 2 + r) - 1 / 2 = r
    ring
  have hlo_t : (fangHuangFuzzyFun t).lower lam = 1 / 4 := by
    rw [fangHuangFuzzyFun_lower, fangHuangLowerGrid_of_gt_pos hlam_gt hd_pos, hsub]
    dsimp [r]
    rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hd_ne, Real.rpow_one]
  have hlo_0 : (fangHuangFuzzyFun 0).lower lam = 1 := by
    rw [fangHuangFuzzyFun_lower, fangHuangLowerGrid_of_gt_zero hlam_gt]
  have hdist1 : |(fangHuangFuzzyFun t).lower lam - (fangHuangFuzzyFun 0).lower lam| < 1 / 4 :=
    lt_of_le_of_lt (FuzzyNumber.abs_lower_sub_le_dist _ _ lam) hlt
  rw [hlo_t, hlo_0] at hdist1
  norm_num at hdist1

/-- Strict inclusion `C(K, 𝔼¹_∞) ⊂neq C(K, 𝔼¹_ℓ)` for `K = [0, 1]` (Section 3, line 281). -/
theorem exists_levelContinuous_not_distSupContinuous :
    ∃ f : I → FuzzyNumber,
      Continuous (fun t : I ↦ toFuzzyNumberLevel (f t)) ∧ ¬ Continuous f :=
  ⟨fangHuangFuzzyFun, continuous_toFuzzyNumberLevel_fangHuangFuzzyFun,
    fun hc ↦ not_continuousAt_fangHuangFuzzyFun_zero hc.continuousAt⟩

/-! ### Metric `D` and Cone Operations on `C(K, 𝔼¹_ℓ)` -/

section ContinuousMapFuzzyLevel

/-- The supremum metric `D(f, g) = sup_{t ∈ K} d_∞(f(t), g(t))` on `C(K, 𝔼¹_ℓ)` for compact `K`
(Section 4, lines 721–728). -/
@[expose] noncomputable def fuzzyLevelFunDist {K : Type*} [TopologicalSpace K]
    (f g : C(K, FuzzyNumberLevel)) : ℝ :=
  ⨆ t : K, dist (ofFuzzyNumberLevel (f t)) (ofFuzzyNumberLevel (g t))

/-- Definitional unfolding of `fuzzyLevelFunDist`. -/
theorem fuzzyLevelFunDist_def {K : Type*} [TopologicalSpace K]
    (f g : C(K, FuzzyNumberLevel)) :
    fuzzyLevelFunDist f g =
      ⨆ t : K, dist (ofFuzzyNumberLevel (f t)) (ofFuzzyNumberLevel (g t)) :=
  rfl

/-- Double-supremum expression `D(f, g) = sup_{t ∈ K} sup_{λ ∈ [0, 1]} max {|f₁ - g₁|, |f₂ - g₂|}`
(Section 4, line 723). -/
theorem fuzzyLevelFunDist_eq_iSup_iSup {K : Type*} [TopologicalSpace K]
    (f g : C(K, FuzzyNumberLevel)) :
    fuzzyLevelFunDist f g =
      ⨆ t : K, ⨆ lam : I,
        max |(ofFuzzyNumberLevel (f t)).lower lam - (ofFuzzyNumberLevel (g t)).lower lam|
          |(ofFuzzyNumberLevel (f t)).upper lam - (ofFuzzyNumberLevel (g t)).upper lam| :=
  rfl

/-- Boundedness above of `t ↦ d_∞(f(t), g(t))` for compact `K` and `f, g ∈ C(K, 𝔼¹_ℓ)`. -/
theorem fuzzyLevelFunDist_bddAbove {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (f g : C(K, FuzzyNumberLevel)) :
    BddAbove
      (Set.range fun t : K ↦ dist (ofFuzzyNumberLevel (f t)) (ofFuzzyNumberLevel (g t))) := by
  obtain ⟨C₁, hC₁, h1⟩ :=
    exists_bound_of_isLeftContCont (isLeftContCont_lower_of_continuous_level f.continuous)
  obtain ⟨C₂, hC₂, h2⟩ :=
    exists_bound_of_isLeftContCont (isLeftContCont_upper_of_continuous_level f.continuous)
  obtain ⟨C₃, hC₃, h3⟩ :=
    exists_bound_of_isLeftContCont (isLeftContCont_lower_of_continuous_level g.continuous)
  obtain ⟨C₄, hC₄, h4⟩ :=
    exists_bound_of_isLeftContCont (isLeftContCont_upper_of_continuous_level g.continuous)
  refine ⟨(C₁ + C₃) + (C₂ + C₄), ?_⟩
  rintro _ ⟨t, rfl⟩
  refine FuzzyNumber.dist_le_of_forall fun lam ↦ max_le ?_ ?_
  · calc |(ofFuzzyNumberLevel (f t)).lower lam - (ofFuzzyNumberLevel (g t)).lower lam|
        ≤ |(ofFuzzyNumberLevel (f t)).lower lam| + |(ofFuzzyNumberLevel (g t)).lower lam| :=
          abs_sub _ _
      _ ≤ C₁ + C₃ := add_le_add (h1 (lam, t)) (h3 (lam, t))
      _ ≤ (C₁ + C₃) + (C₂ + C₄) := by linarith
  · calc |(ofFuzzyNumberLevel (f t)).upper lam - (ofFuzzyNumberLevel (g t)).upper lam|
        ≤ |(ofFuzzyNumberLevel (f t)).upper lam| + |(ofFuzzyNumberLevel (g t)).upper lam| :=
          abs_sub _ _
      _ ≤ C₂ + C₄ := add_le_add (h2 (lam, t)) (h4 (lam, t))
      _ ≤ (C₁ + C₃) + (C₂ + C₄) := by linarith

/-- Pointwise bound `d_∞(f(t), g(t)) ≤ D(f, g)`. -/
theorem dist_le_fuzzyLevelFunDist {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (f g : C(K, FuzzyNumberLevel)) (t : K) :
    dist (ofFuzzyNumberLevel (f t)) (ofFuzzyNumberLevel (g t)) ≤ fuzzyLevelFunDist f g :=
  le_ciSup (fuzzyLevelFunDist_bddAbove f g) t

/-- Upper bound for `fuzzyLevelFunDist f g` from a uniform nonnegative bound over `t : K`. -/
theorem fuzzyLevelFunDist_le_of_forall {K : Type*} [TopologicalSpace K]
    {f g : C(K, FuzzyNumberLevel)} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t : K, dist (ofFuzzyNumberLevel (f t)) (ofFuzzyNumberLevel (g t)) ≤ c) :
    fuzzyLevelFunDist f g ≤ c := by
  by_cases hne : Nonempty K
  · exact ciSup_le h
  · have hemp : IsEmpty K := not_nonempty_iff.mp hne
    rw [fuzzyLevelFunDist_def, iSup_of_empty', Real.sSup_empty]
    exact hc

/-- Nonnegativity of `fuzzyLevelFunDist`. -/
theorem fuzzyLevelFunDist_nonneg {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (f g : C(K, FuzzyNumberLevel)) :
    0 ≤ fuzzyLevelFunDist f g := by
  by_cases hne : Nonempty K
  · obtain ⟨t⟩ := hne
    exact le_trans dist_nonneg (dist_le_fuzzyLevelFunDist f g t)
  · have hemp : IsEmpty K := not_nonempty_iff.mp hne
    rw [fuzzyLevelFunDist_def, iSup_of_empty', Real.sSup_empty]

/-- Metric space structure `(C(K, 𝔼¹_ℓ), D)` for compact `K` (Section 4, lines 721–738). -/
noncomputable instance instMetricSpaceContinuousMapFuzzyNumberLevel
    {K : Type*} [TopologicalSpace K] [CompactSpace K] :
    MetricSpace C(K, FuzzyNumberLevel) where
  dist := fuzzyLevelFunDist
  dist_self f := le_antisymm
    (fuzzyLevelFunDist_le_of_forall le_rfl fun t ↦ by simp)
    (fuzzyLevelFunDist_nonneg f f)
  dist_comm f g := by
    simp only [fuzzyLevelFunDist_def, dist_comm]
  dist_triangle f g h := by
    refine fuzzyLevelFunDist_le_of_forall
      (add_nonneg (fuzzyLevelFunDist_nonneg f g) (fuzzyLevelFunDist_nonneg g h)) fun t ↦ ?_
    exact le_trans (dist_triangle _ (ofFuzzyNumberLevel (g t)) _)
      (add_le_add (dist_le_fuzzyLevelFunDist f g t) (dist_le_fuzzyLevelFunDist g h t))
  eq_of_dist_eq_zero {f g} h := by
    ext t
    apply ofFuzzyNumberLevel_injective
    apply dist_eq_zero.mp
    refine le_antisymm ?_ dist_nonneg
    have hle := dist_le_fuzzyLevelFunDist f g t
    rwa [h] at hle

/-- Rewriting `dist f g` on `C(K, 𝔼¹_ℓ)` to `fuzzyLevelFunDist f g`. -/
@[simp]
theorem dist_continuousMapFuzzyNumberLevel_eq {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (f g : C(K, FuzzyNumberLevel)) :
    dist f g = fuzzyLevelFunDist f g :=
  rfl

/-- Pointwise addition of level-continuous fuzzy-valued functions. -/
noncomputable instance instAddContinuousMapFuzzyNumberLevel
    {K : Type*} [TopologicalSpace K] :
    Add C(K, FuzzyNumberLevel) where
  add f g :=
    ⟨fun t ↦ toFuzzyNumberLevel (ofFuzzyNumberLevel (f t) + ofFuzzyNumberLevel (g t)), by
      rw [continuous_iff_continuousAt]
      intro t₀
      rw [ContinuousAt, tendsto_fuzzyNumberLevel_iff]
      intro lam
      have h1 := tendsto_fuzzyNumberLevel_iff.mp (f.continuous.tendsto t₀) lam
      have h2 := tendsto_fuzzyNumberLevel_iff.mp (g.continuous.tendsto t₀) lam
      simp only [ofFuzzyNumberLevel_toFuzzyNumberLevel, FuzzyNumber.add_lower,
        FuzzyNumber.add_upper]
      exact ⟨h1.1.add h2.1, h1.2.add h2.2⟩⟩

/-- Pointwise zero map in `C(K, 𝔼¹_ℓ)`. -/
noncomputable instance instZeroContinuousMapFuzzyNumberLevel
    {K : Type*} [TopologicalSpace K] :
    Zero C(K, FuzzyNumberLevel) where
  zero := ⟨fun _ ↦ toFuzzyNumberLevel 0, continuous_const⟩

/-- Evaluation of `f + g` in `C(K, 𝔼¹_ℓ)`. -/
@[simp]
theorem continuousMapFuzzyNumberLevel_add_apply {K : Type*} [TopologicalSpace K]
    (f g : C(K, FuzzyNumberLevel)) (t : K) :
    (f + g) t = toFuzzyNumberLevel (ofFuzzyNumberLevel (f t) + ofFuzzyNumberLevel (g t)) :=
  rfl

/-- Evaluation of `0` in `C(K, 𝔼¹_ℓ)`. -/
@[simp]
theorem continuousMapFuzzyNumberLevel_zero_apply {K : Type*} [TopologicalSpace K] (t : K) :
    (0 : C(K, FuzzyNumberLevel)) t = toFuzzyNumberLevel 0 :=
  rfl

/-- Nonnegative scalar multiplication `(c, f) ↦ c • f` on `C(K, 𝔼¹_ℓ)` for `0 ≤ c`. -/
@[expose] noncomputable def smulNonnegFun {K : Type*} [TopologicalSpace K]
    (c : ℝ) (hc : 0 ≤ c) (f : C(K, FuzzyNumberLevel)) : C(K, FuzzyNumberLevel) :=
  ⟨fun t ↦ toFuzzyNumberLevel (c • ofFuzzyNumberLevel (f t)), by
    rw [continuous_iff_continuousAt]
    intro t₀
    rw [ContinuousAt, tendsto_fuzzyNumberLevel_iff]
    intro lam
    have h1 := tendsto_fuzzyNumberLevel_iff.mp (f.continuous.tendsto t₀) lam
    simp only [ofFuzzyNumberLevel_toFuzzyNumberLevel, FuzzyNumber.smul_lower_of_nonneg hc,
      FuzzyNumber.smul_upper_of_nonneg hc]
    exact ⟨tendsto_const_nhds.mul h1.1, tendsto_const_nhds.mul h1.2⟩⟩

/-- Evaluation of `smulNonnegFun c hc f`. -/
@[simp]
theorem smulNonnegFun_apply {K : Type*} [TopologicalSpace K]
    (c : ℝ) (hc : 0 ≤ c) (f : C(K, FuzzyNumberLevel)) (t : K) :
    smulNonnegFun c hc f t = toFuzzyNumberLevel (c • ofFuzzyNumberLevel (f t)) :=
  rfl

/-- `ℝ≥0`-scalar multiplication on `C(K, 𝔼¹_ℓ)`. -/
noncomputable instance instSMulNNRealContinuousMapFuzzyNumberLevel
    {K : Type*} [TopologicalSpace K] :
    SMul ℝ≥0 C(K, FuzzyNumberLevel) where
  smul c f := smulNonnegFun (c : ℝ) c.2 f

/-- Evaluation of `(c : ℝ≥0) • f` in `C(K, 𝔼¹_ℓ)`. -/
@[simp]
theorem continuousMapFuzzyNumberLevel_smul_apply {K : Type*} [TopologicalSpace K]
    (c : ℝ≥0) (f : C(K, FuzzyNumberLevel)) (t : K) :
    (c • f) t = toFuzzyNumberLevel ((c : ℝ) • ofFuzzyNumberLevel (f t)) :=
  rfl

/-! ### Theorem 4.7: Isometric and Cone-Isomorphic Embedding of `C(K, 𝔼¹_ℓ)` -/

/-- First coordinate map `f ↦ f₁ ∈ B([0, 1] × K)` of the representation of `f ∈ C(K, 𝔼¹_ℓ)`. -/
@[expose] noncomputable def fuzzyLevelLowerMap {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (f : C(K, FuzzyNumberLevel)) : BoundedProductFun K :=
  toBoundedProductFun ⟨fun p ↦ (ofFuzzyNumberLevel (f p.2)).lower p.1,
    isLeftContCont_lower_of_continuous_level f.continuous⟩

/-- Second coordinate map `f ↦ f₂ ∈ B([0, 1] × K)` of the representation of `f ∈ C(K, 𝔼¹_ℓ)`. -/
@[expose] noncomputable def fuzzyLevelUpperMap {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (f : C(K, FuzzyNumberLevel)) : BoundedProductFun K :=
  toBoundedProductFun ⟨fun p ↦ (ofFuzzyNumberLevel (f p.2)).upper p.1,
    isLeftContCont_upper_of_continuous_level f.continuous⟩

/-- Pointwise evaluation of `fuzzyLevelLowerMap f`. -/
@[simp]
theorem fuzzyLevelLowerMap_apply {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (f : C(K, FuzzyNumberLevel)) (p : I × K) :
    fuzzyLevelLowerMap f p = (ofFuzzyNumberLevel (f p.2)).lower p.1 :=
  rfl

/-- Pointwise evaluation of `fuzzyLevelUpperMap f`. -/
@[simp]
theorem fuzzyLevelUpperMap_apply {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (f : C(K, FuzzyNumberLevel)) (p : I × K) :
    fuzzyLevelUpperMap f p = (ofFuzzyNumberLevel (f p.2)).upper p.1 :=
  rfl

/-- The ambient embedding `Φ : C(K, 𝔼¹_ℓ) → B([0, 1] × K) × B([0, 1] × K)`,
`Φ(f) = (f₁, f₂)` (Theorem 4.7). -/
@[expose] noncomputable def fuzzyLevelAmbientEmbedding
    (K : Type*) [TopologicalSpace K] [CompactSpace K]
    (f : C(K, FuzzyNumberLevel)) : BoundedProductFun K × BoundedProductFun K :=
  (fuzzyLevelLowerMap f, fuzzyLevelUpperMap f)

/-- The embedding `Φ : C(K, 𝔼¹_ℓ) → C̄([0, 1] × K) × C̄([0, 1] × K)` into the product of
left-continuous–continuous function spaces (Theorem 4.7). -/
@[expose] noncomputable def fuzzyLevelEmbedding
    (K : Type*) [TopologicalSpace K] [CompactSpace K]
    (f : C(K, FuzzyNumberLevel)) : leftContContSubspace K × leftContContSubspace K :=
  (⟨fuzzyLevelLowerMap f, mem_leftContContSubspace_iff.mpr
      (isLeftContCont_lower_of_continuous_level f.continuous)⟩,
   ⟨fuzzyLevelUpperMap f, mem_leftContContSubspace_iff.mpr
      (isLeftContCont_upper_of_continuous_level f.continuous)⟩)

/-- Theorem 4.7 (iii): `fuzzyLevelAmbientEmbedding K` preserves distances, i.e.,
`D_∞(Φ(f), Φ(g)) = D(f, g)`. -/
theorem dist_fuzzyLevelAmbientEmbedding {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (f g : C(K, FuzzyNumberLevel)) :
    dist (fuzzyLevelAmbientEmbedding K f) (fuzzyLevelAmbientEmbedding K g) = dist f g := by
  have hle : dist (fuzzyLevelAmbientEmbedding K f) (fuzzyLevelAmbientEmbedding K g) ≤ dist f g := by
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    refine max_le ?_ ?_
    · refine lp.norm_le_of_forall_le (fuzzyLevelFunDist_nonneg f g) fun p ↦ ?_
      rcases p with ⟨lam, t⟩
      simp only [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs]
      exact le_trans (FuzzyNumber.abs_lower_sub_le_dist _ _ lam) (dist_le_fuzzyLevelFunDist f g t)
    · refine lp.norm_le_of_forall_le (fuzzyLevelFunDist_nonneg f g) fun p ↦ ?_
      rcases p with ⟨lam, t⟩
      simp only [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs]
      exact le_trans (FuzzyNumber.abs_upper_sub_le_dist _ _ lam) (dist_le_fuzzyLevelFunDist f g t)
  have hge : dist f g ≤ dist (fuzzyLevelAmbientEmbedding K f) (fuzzyLevelAmbientEmbedding K g) := by
    rw [dist_continuousMapFuzzyNumberLevel_eq]
    refine fuzzyLevelFunDist_le_of_forall dist_nonneg fun t ↦ ?_
    have hprod :
        max ‖fuzzyLevelLowerMap f - fuzzyLevelLowerMap g‖
          ‖fuzzyLevelUpperMap f - fuzzyLevelUpperMap g‖ =
        dist (fuzzyLevelAmbientEmbedding K f) (fuzzyLevelAmbientEmbedding K g) := by
      rw [fuzzyLevelAmbientEmbedding, Prod.dist_eq, dist_eq_norm, dist_eq_norm]
      rfl
    refine FuzzyNumber.dist_le_of_forall fun lam ↦ max_le ?_ ?_
    · have h1 := lp.norm_apply_le_norm ENNReal.top_ne_zero
        (fuzzyLevelLowerMap f - fuzzyLevelLowerMap g) (lam, t)
      simp only [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs] at h1
      exact le_trans h1 (le_trans (le_max_left _ _) hprod.le)
    · have h2 := lp.norm_apply_le_norm ENNReal.top_ne_zero
        (fuzzyLevelUpperMap f - fuzzyLevelUpperMap g) (lam, t)
      simp only [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs] at h2
      exact le_trans h2 (le_trans (le_max_right _ _) hprod.le)
  exact le_antisymm hle hge

/-- Theorem 4.7 (iii): `fuzzyLevelAmbientEmbedding K` is an isometry. -/
theorem isometry_fuzzyLevelAmbientEmbedding (K : Type*) [TopologicalSpace K] [CompactSpace K] :
    Isometry (fuzzyLevelAmbientEmbedding K) :=
  Isometry.of_dist_eq dist_fuzzyLevelAmbientEmbedding

/-- Theorem 4.7 (iii): `fuzzyLevelEmbedding K` is an isometry onto its image in
`C̄([0, 1] × K) × C̄([0, 1] × K)`. -/
theorem isometry_fuzzyLevelEmbedding (K : Type*) [TopologicalSpace K] [CompactSpace K] :
    Isometry (fuzzyLevelEmbedding K) :=
  Isometry.of_dist_eq fun f g ↦ dist_fuzzyLevelAmbientEmbedding f g

/-- Theorem 4.7 (i): `fuzzyLevelEmbedding K` is injective. -/
theorem fuzzyLevelEmbedding_injective (K : Type*) [TopologicalSpace K] [CompactSpace K] :
    Function.Injective (fuzzyLevelEmbedding K) :=
  (isometry_fuzzyLevelEmbedding K).injective

/-- Theorem 4.7 (ii), additivity: `Φ(f + g) = Φ(f) + Φ(g)`. -/
theorem fuzzyLevelAmbientEmbedding_add {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (f g : C(K, FuzzyNumberLevel)) :
    fuzzyLevelAmbientEmbedding K (f + g) =
      fuzzyLevelAmbientEmbedding K f + fuzzyLevelAmbientEmbedding K g := by
  ext p
  · simp [fuzzyLevelAmbientEmbedding]
  · simp [fuzzyLevelAmbientEmbedding]

/-- Theorem 4.7 (ii), zero preservation: `Φ(0) = 0`. -/
theorem fuzzyLevelAmbientEmbedding_zero (K : Type*) [TopologicalSpace K] [CompactSpace K] :
    fuzzyLevelAmbientEmbedding K 0 = 0 := by
  ext p <;> simp [fuzzyLevelAmbientEmbedding]

/-- Theorem 4.7 (ii), nonnegative scalar homogeneity: `Φ(c • f) = c • Φ(f)` for `0 ≤ c`. -/
theorem fuzzyLevelAmbientEmbedding_smul_nonneg {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (c : ℝ) (hc : 0 ≤ c) (f : C(K, FuzzyNumberLevel)) :
    fuzzyLevelAmbientEmbedding K (smulNonnegFun c hc f) = c • fuzzyLevelAmbientEmbedding K f := by
  ext p
  · simp [fuzzyLevelAmbientEmbedding, lp.coeFn_smul, FuzzyNumber.smul_lower_of_nonneg hc]
  · simp [fuzzyLevelAmbientEmbedding, lp.coeFn_smul, FuzzyNumber.smul_upper_of_nonneg hc]

/-- Theorem 4.7 (ii), cone linearity: `Φ(μ • f + η • g) = μ • Φ(f) + η • Φ(g)` for `μ, η ≥ 0`
(Section 4, line 750). -/
theorem fuzzyLevelAmbientEmbedding_linear_comb {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {μ η : ℝ} (hμ : 0 ≤ μ) (hη : 0 ≤ η) (f g : C(K, FuzzyNumberLevel)) :
    fuzzyLevelAmbientEmbedding K (smulNonnegFun μ hμ f + smulNonnegFun η hη g) =
      μ • fuzzyLevelAmbientEmbedding K f + η • fuzzyLevelAmbientEmbedding K g := by
  rw [fuzzyLevelAmbientEmbedding_add, fuzzyLevelAmbientEmbedding_smul_nonneg μ hμ f,
    fuzzyLevelAmbientEmbedding_smul_nonneg η hη g]

/-- Exact characterization of the image `Φ(C(K, 𝔼¹_ℓ))` inside
`B([0, 1] × K) × B([0, 1] × K)`. -/
theorem mem_range_fuzzyLevelAmbientEmbedding_iff {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (w : BoundedProductFun K × BoundedProductFun K) :
    w ∈ Set.range (fuzzyLevelAmbientEmbedding K) ↔
      w.1 ∈ leftContContSubspace K ∧
      w.2 ∈ leftContContSubspace K ∧
      ∀ t : K, IsGoetschelVoxmanPair (fun lam : I ↦ w.1 (lam, t)) (fun lam : I ↦ w.2 (lam, t)) := by
  rcases w with ⟨u, v⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hf_eq⟩
    have hf1 := congr_arg Prod.fst hf_eq
    have hf2 := congr_arg Prod.snd hf_eq
    subst hf1
    subst hf2
    refine ⟨mem_leftContContSubspace_iff.mpr
        (isLeftContCont_lower_of_continuous_level f.continuous),
      mem_leftContContSubspace_iff.mpr
        (isLeftContCont_upper_of_continuous_level f.continuous), fun t ↦ ?_⟩
    exact (ofFuzzyNumberLevel (f t)).isGoetschelVoxmanPair_lower_upper
  · rintro ⟨hu, hv, hgv⟩
    let f : C(K, FuzzyNumberLevel) :=
      ⟨fun t ↦ toFuzzyNumberLevel (ofGoetschelVoxmanPair (hgv t)),
       continuous_ofGoetschelVoxmanPair_of_isLeftContCont
         (mem_leftContContSubspace_iff.mp hu) (mem_leftContContSubspace_iff.mp hv) hgv⟩
    refine ⟨f, ?_⟩
    ext p
    · simp only [fuzzyLevelAmbientEmbedding, fuzzyLevelLowerMap_apply, f, ContinuousMap.coe_mk,
        ofFuzzyNumberLevel_toFuzzyNumberLevel]
      exact congr_fun (ofGoetschelVoxmanPair_lower (hgv p.2)) p.1
    · simp only [fuzzyLevelAmbientEmbedding, fuzzyLevelUpperMap_apply, f, ContinuousMap.coe_mk,
        ofFuzzyNumberLevel_toFuzzyNumberLevel]
      exact congr_fun (ofGoetschelVoxmanPair_upper (hgv p.2)) p.1

/-- Theorem 4.7 (ii), closedness in `B([0, 1] × K) × B([0, 1] × K)`: `Φ(C(K, 𝔼¹_ℓ))` is closed
in the supremum-norm product space. -/
theorem isClosed_range_fuzzyLevelAmbientEmbedding
    (K : Type*) [TopologicalSpace K] [CompactSpace K] :
    IsClosed (Set.range (fuzzyLevelAmbientEmbedding K)) := by
  refine IsSeqClosed.isClosed fun seq w hseq hlim ↦ ?_
  rw [mem_range_fuzzyLevelAmbientEmbedding_iff]
  have hlim1 : Tendsto (fun n ↦ (seq n).1) atTop (nhds w.1) :=
    continuous_fst.continuousAt.tendsto.comp hlim
  have hlim2 : Tendsto (fun n ↦ (seq n).2) atTop (nhds w.2) :=
    continuous_snd.continuousAt.tendsto.comp hlim
  have h1 : ∀ n, (seq n).1 ∈ leftContContSubspace K :=
    fun n ↦ ((mem_range_fuzzyLevelAmbientEmbedding_iff (seq n)).mp (hseq n)).1
  have h2 : ∀ n, (seq n).2 ∈ leftContContSubspace K :=
    fun n ↦ ((mem_range_fuzzyLevelAmbientEmbedding_iff (seq n)).mp (hseq n)).2.1
  have hgv_n : ∀ n t, IsGoetschelVoxmanPair (fun lam : I ↦ (seq n).1 (lam, t))
      (fun lam : I ↦ (seq n).2 (lam, t)) :=
    fun n t ↦ ((mem_range_fuzzyLevelAmbientEmbedding_iff (seq n)).mp (hseq n)).2.2 t
  refine ⟨(isClosed_leftContContSubspace K).mem_of_tendsto hlim1 (Eventually.of_forall h1),
    (isClosed_leftContContSubspace K).mem_of_tendsto hlim2 (Eventually.of_forall h2), fun t ↦ ?_⟩
  let u_seq : ℕ → FuzzyNumber := fun n ↦ ofGoetschelVoxmanPair (hgv_n n t)
  have hcauchy : CauchySeq u_seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hmn := hN m hm n hn
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, max_lt_iff] at hmn
    refine lt_of_le_of_lt
      (FuzzyNumber.dist_le_of_forall fun lam ↦ max_le ?_ ?_) (max_lt hmn.1 hmn.2)
    · have hlo_m : (u_seq m).lower lam = (seq m).1 (lam, t) :=
        congr_fun (ofGoetschelVoxmanPair_lower (hgv_n m t)) lam
      have hlo_n : (u_seq n).lower lam = (seq n).1 (lam, t) :=
        congr_fun (ofGoetschelVoxmanPair_lower (hgv_n n t)) lam
      rw [hlo_m, hlo_n]
      have hnorm := lp.norm_apply_le_norm ENNReal.top_ne_zero ((seq m).1 - (seq n).1) (lam, t)
      simp only [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs] at hnorm
      exact le_trans hnorm (le_max_left _ _)
    · have hhi_m : (u_seq m).upper lam = (seq m).2 (lam, t) :=
        congr_fun (ofGoetschelVoxmanPair_upper (hgv_n m t)) lam
      have hhi_n : (u_seq n).upper lam = (seq n).2 (lam, t) :=
        congr_fun (ofGoetschelVoxmanPair_upper (hgv_n n t)) lam
      rw [hhi_m, hhi_n]
      have hnorm := lp.norm_apply_le_norm ENNReal.top_ne_zero ((seq m).2 - (seq n).2) (lam, t)
      simp only [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs] at hnorm
      exact le_trans hnorm (le_max_right _ _)
  obtain ⟨uStar, huStar⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hlo_eq : (fun lam : I ↦ w.1 (lam, t)) = uStar.lower := by
    ext lam
    have hlim_w : Tendsto (fun n ↦ (seq n).1 (lam, t)) atTop (nhds (w.1 (lam, t))) :=
      Metric.tendsto_nhds.mpr fun ε hε ↦ (Metric.tendsto_nhds.mp hlim1 ε hε).mono fun n hn ↦
        lt_of_le_of_lt (lp.norm_apply_le_norm ENNReal.top_ne_zero ((seq n).1 - w.1) (lam, t))
          (dist_eq_norm (seq n).1 w.1 ▸ hn)
    have hlim_u : Tendsto (fun n ↦ (seq n).1 (lam, t)) atTop (nhds (uStar.lower lam)) := by
      have ht := (tendsto_fuzzyNumberLevel_iff.mp
        (continuous_toFuzzyNumberLevel.continuousAt.tendsto.comp huStar) lam).1
      refine ht.congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      rw [ofFuzzyNumberLevel_toFuzzyNumberLevel]
      exact congr_fun (ofGoetschelVoxmanPair_lower (hgv_n n t)) lam
    exact tendsto_nhds_unique hlim_w hlim_u
  have hhi_eq : (fun lam : I ↦ w.2 (lam, t)) = uStar.upper := by
    ext lam
    have hlim_w : Tendsto (fun n ↦ (seq n).2 (lam, t)) atTop (nhds (w.2 (lam, t))) :=
      Metric.tendsto_nhds.mpr fun ε hε ↦ (Metric.tendsto_nhds.mp hlim2 ε hε).mono fun n hn ↦
        lt_of_le_of_lt (lp.norm_apply_le_norm ENNReal.top_ne_zero ((seq n).2 - w.2) (lam, t))
          (dist_eq_norm (seq n).2 w.2 ▸ hn)
    have hlim_u : Tendsto (fun n ↦ (seq n).2 (lam, t)) atTop (nhds (uStar.upper lam)) := by
      have ht := (tendsto_fuzzyNumberLevel_iff.mp
        (continuous_toFuzzyNumberLevel.continuousAt.tendsto.comp huStar) lam).2
      refine ht.congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      rw [ofFuzzyNumberLevel_toFuzzyNumberLevel]
      exact congr_fun (ofGoetschelVoxmanPair_upper (hgv_n n t)) lam
    exact tendsto_nhds_unique hlim_w hlim_u
  rw [hlo_eq, hhi_eq]
  exact uStar.isGoetschelVoxmanPair_lower_upper

/-- Theorem 4.7 (ii), closedness in `C̄([0, 1] × K) × C̄([0, 1] × K)`: `Φ(C(K, 𝔼¹_ℓ))` is closed
in `leftContContSubspace K × leftContContSubspace K`. -/
theorem isClosed_range_fuzzyLevelEmbedding (K : Type*) [TopologicalSpace K] [CompactSpace K] :
    IsClosed (Set.range (fuzzyLevelEmbedding K)) := by
  have heq : Set.range (fuzzyLevelEmbedding K) =
      (fun p : leftContContSubspace K × leftContContSubspace K ↦ (p.1.1, p.2.1)) ⁻¹'
        Set.range (fuzzyLevelAmbientEmbedding K) := by
    ext ⟨u, v⟩
    simp only [Set.mem_range, Set.mem_preimage, fuzzyLevelEmbedding, fuzzyLevelAmbientEmbedding,
      Prod.mk.injEq, Subtype.ext_iff]
  rw [heq]
  exact (isClosed_range_fuzzyLevelAmbientEmbedding K).preimage
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))

/-- Theorem 4.7 (ii), convexity in `B([0, 1] × K) × B([0, 1] × K)`: `Φ(C(K, 𝔼¹_ℓ))` is a
convex cone (the corestriction `fuzzyLevelEmbedding K` maps into
`leftContContSubspace K × leftContContSubspace K`). -/
theorem convex_range_fuzzyLevelAmbientEmbedding (K : Type*) [TopologicalSpace K] [CompactSpace K] :
    Convex ℝ (Set.range (fuzzyLevelAmbientEmbedding K)) := by
  refine convex_iff_add_mem.mpr ?_
  rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩ a b ha hb _
  refine ⟨smulNonnegFun a ha f + smulNonnegFun b hb g, ?_⟩
  exact fuzzyLevelAmbientEmbedding_linear_comb ha hb f g

/-- Corollary of Theorem 4.7: `(C(K, 𝔼¹_ℓ), D)` is a complete metric space for every compact
space `K`, since it embeds isometrically onto a closed subset of the Banach space
`B([0, 1] × K) × B([0, 1] × K)`. -/
noncomputable instance completeSpace_continuousMapFuzzyNumberLevel
    {K : Type*} [TopologicalSpace K] [CompactSpace K] :
    CompleteSpace C(K, FuzzyNumberLevel) := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  have hf' : CauchySeq (fun n ↦ fuzzyLevelAmbientEmbedding K (f n)) := by
    rw [Metric.cauchySeq_iff] at hf ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hf ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_fuzzyLevelAmbientEmbedding]
    exact hN m hm n hn
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hf'
  have hw_mem : w ∈ Set.range (fuzzyLevelAmbientEmbedding K) :=
    (isClosed_range_fuzzyLevelAmbientEmbedding K).mem_of_tendsto hw
      (Eventually.of_forall fun n ↦ ⟨f n, rfl⟩)
  obtain ⟨fStar, rfl⟩ := hw_mem
  refine ⟨fStar, ?_⟩
  rw [Metric.tendsto_nhds] at hw ⊢
  intro ε hε
  filter_upwards [hw ε hε] with n hn
  rwa [dist_fuzzyLevelAmbientEmbedding] at hn

end ContinuousMapFuzzyLevel

end Papers.arxiv_2603_26854
