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

public import Papers.arxiv_2603_26854.Topologies
public import Papers.arxiv_2603_26854.LeftContCont

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Right-Sided Limits and $C(K, \mathbb{E}^1_\ell)$ vs. $C(K, \mathbb{E}^1_\infty)$

This module formalizes Section 5 of Font, Macario, and Sanchis, comparing the spaces
$C(K, \mathbb{E}^1_\ell)$ and $C(K, \mathbb{E}^1_\infty)$ through the right-sided limit
behaviour of the Goetschel–Voxman parametric representations $(f_1, f_2)$:

1. Constant fuzzy-valued functions taking a discontinuous fuzzy number value belong to
   $C(K, \mathbb{E}^1_\infty)$ without taking values in $\mathbb{E}^1_c$ (Example 5.1).
2. For every $f \in \overline{C}([0, 1] \times K)$ and $t_0 \in K$, the right-sided limit map
   $\lambda_0 \mapsto f(\lambda_0+, t_0)$ is right-continuous on $[0, 1)$ (Lemma 5.2).
3. Under uniform convergence $f(\lambda, t) \to f(\lambda, t_0)$ uniformly in $\lambda \in [0, 1]$,
   the right-sided limit $t \mapsto f(\lambda_0+, t)$ is continuous at $t_0$ uniformly in
   $\lambda_0 \in [0, 1)$ (Lemma 5.3). This holds for every $f \in C(K, \mathbb{E}^1_\infty)$
   (Remark 5.5), whereas the Fang–Huang level-continuous example fails continuity of
   $t \mapsto g(\frac{1}{2}+, t)$ at $t = 0$ (Example 5.4).
4. Under the same uniform convergence hypothesis, $f$ satisfies the jointly right-limit–continuous
   property at every $(\lambda_0, t_0) \in [0, 1) \times K$ (Lemma 5.6 and Remark 5.7), whereas
   the Fang–Huang level-continuous example fails this property at $(\frac{1}{2}, 0)$
   (Example 5.8).

## Main declarations

- `Papers.arxiv_2603_26854.nonContinuousFuzzyNumber`,
  `Papers.arxiv_2603_26854.not_isContinuousFuzzyNumber_nonContinuousFuzzyNumber`,
  `Papers.arxiv_2603_26854.exists_continuous_forall_not_isContinuousFuzzyNumber`: Example 5.1.
- `Papers.arxiv_2603_26854.rightLimFirst_rightContinuous_eps`,
  `Papers.arxiv_2603_26854.tendsto_rightLimFirst_nhdsGT`: Lemma 5.2.
- `Papers.arxiv_2603_26854.TendstoUniformlyFirstAt`,
  `Papers.arxiv_2603_26854.rightLimFirst_uniform_nhds`,
  `Papers.arxiv_2603_26854.continuousAt_rightLimFirst`: uniform convergence in the first
  coordinate and Lemma 5.3.
- `Papers.arxiv_2603_26854.fangHuangLowerGrid`,
  `Papers.arxiv_2603_26854.isLeftContCont_fangHuangLowerGrid`,
  `Papers.arxiv_2603_26854.not_continuousAt_rightLimFirst_fangHuangLowerGrid`: Example 5.4.
- `Papers.arxiv_2603_26854.tendstoUniformlyFirstAt_lower_of_continuous`,
  `Papers.arxiv_2603_26854.tendstoUniformlyFirstAt_upper_of_continuous`,
  `Papers.arxiv_2603_26854.continuousAt_rightLimFirst_of_continuous`: Remark 5.5.
- `Papers.arxiv_2603_26854.IsJointlyRightLimContAt`,
  `Papers.arxiv_2603_26854.isJointlyRightLimContAt_of_tendstoUniformlyFirstAt`,
  `Papers.arxiv_2603_26854.isJointlyRightLimContAt_of_continuous`,
  `not_isJointlyRightLimContAt_fangHuangLowerGrid`: Lemma 5.6, Remark 5.7, and Example 5.8.

## Source correspondence

All references are to `IJFS_postprint.tex` (`arXiv:2603.26854v1`):

- Section 5, Example 5.1 (lines 798–818): `nonContinuousFuzzyNumber`,
  `not_isContinuousFuzzyNumber_nonContinuousFuzzyNumber`,
  `continuous_const_nonContinuousFuzzyNumber`,
  `exists_continuous_forall_not_isContinuousFuzzyNumber`.
- Section 5, Lemma 5.2 (`\label{lem:rightL1}`, lines 822–844):
  `rightLimFirst_rightContinuous_eps`, `tendsto_rightLimFirst_nhdsGT`.
- Section 3 (`\eqref{eq:uniformLambda}`, line 360) and Section 5, Lemma 5.3 (`\label{lem:rightL2}`,
  lines 845–872): `TendstoUniformlyFirstAt`, `tendstoUniformlyFirstAt_iff`,
  `rightLimFirst_uniform_nhds`, `continuousAt_rightLimFirst`.
- Section 5, Example 5.4 (`\label{ex:levelcont2}`, lines 875–886): `fangHuangLowerGrid`,
  `isLeftContCont_fangHuangLowerGrid`, `rightLimFirst_fangHuangLowerGrid_of_pos`,
  `rightLimFirst_fangHuangLowerGrid_zero`, `not_continuousAt_rightLimFirst_fangHuangLowerGrid`.
- Section 5, Remark 5.5 (lines 887–889): `isLeftContCont_lower_of_continuous`,
  `isLeftContCont_upper_of_continuous`, `tendstoUniformlyFirstAt_lower_of_continuous`,
  `tendstoUniformlyFirstAt_upper_of_continuous`, `continuousAt_rightLimFirst_lower_of_continuous`,
  `continuousAt_rightLimFirst_upper_of_continuous`, `continuousAt_rightLimFirst_of_continuous`.
- Section 5, Lemma 5.6 (`\label{lem:jointRL}`, equation `\eqref{eq:RLCP}`, lines 893–925):
  `IsJointlyRightLimContAt`, `isJointlyRightLimContAt_iff`,
  `isJointlyRightLimContAt_of_tendstoUniformlyFirstAt`.
- Section 5, Remark 5.7 (lines 927–931): `isJointlyRightLimContAt_lower_of_continuous`,
  `isJointlyRightLimContAt_upper_of_continuous`, `isJointlyRightLimContAt_of_continuous`.
- Section 5, Example 5.8 (lines 933–964): `not_isJointlyRightLimContAt_fangHuangLowerGrid`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_26854

open scoped unitInterval
open Filter Topology

/-! ### Example 5.1: Constant $d_\infty$-continuous functions with discontinuous values -/

private noncomputable def stepLowerFn (lam : I) : ℝ :=
  if (lam : ℝ) ≤ 1 / 2 then 0 else 1

private theorem isGoetschelVoxmanPair_stepLowerFn :
    IsGoetschelVoxmanPair stepLowerFn (fun _ : I ↦ (1 : ℝ)) where
  monotone_lower lam₁ lam₂ hle := by
    simp only [stepLowerFn]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact zero_le_one
    · exfalso
      exact not_le.mpr (lt_of_lt_of_le (not_le.mp h1) (Subtype.coe_le_coe.mpr hle)) h2
    · exact le_rfl
  antitone_upper _ _ _ := le_rfl
  leftCont_lower {lam} _ := by
    by_cases hle : (lam : ℝ) ≤ 1 / 2
    · have hev : stepLowerFn =ᶠ[nhdsWithin lam (Set.Iic lam)] fun _ ↦ (0 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        have hx' : (x : ℝ) ≤ 1 / 2 := le_trans (Subtype.coe_le_coe.mpr hx) hle
        exact ite_eq_left hx'
      exact continuousWithinAt_const.congr_of_eventuallyEq hev (ite_eq_left hle)
    · push Not at hle
      have hopen : IsOpen {x : I | (1 : ℝ) / 2 < (x : ℝ)} :=
        isOpen_lt continuous_const continuous_subtype_val
      have hev : stepLowerFn =ᶠ[nhds lam] fun _ ↦ (1 : ℝ) := by
        filter_upwards [hopen.mem_nhds hle] with x hx
        exact ite_eq_right (not_le.mpr hx)
      exact (continuousAt_const.congr_of_eventuallyEq hev).continuousWithinAt
  leftCont_upper _ := continuousWithinAt_const
  rightCont_lower_zero := by
    have hopen : IsOpen {x : I | (x : ℝ) < 1 / 2} :=
      isOpen_lt continuous_subtype_val continuous_const
    have h0 : ((0 : I) : ℝ) < 1 / 2 := by norm_num
    have hev : stepLowerFn =ᶠ[nhds (0 : I)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds h0] with x hx
      exact ite_eq_left (le_of_lt hx)
    exact continuousAt_const.congr_of_eventuallyEq hev
  rightCont_upper_zero := continuousAt_const
  lower_one_le_upper_one := by
    have h1 : ¬ ((1 : I) : ℝ) ≤ 1 / 2 := by norm_num
    change (if ((1 : I) : ℝ) ≤ 1 / 2 then (0 : ℝ) else 1) ≤ 1
    rw [ite_eq_right h1]

/-- A concrete discontinuous fuzzy number `u ∈ 𝔼¹ \ 𝔼¹_c` with `u^-(λ) = 0` for `λ ≤ 1/2`,
`u^-(λ) = 1` for `λ > 1/2`, and `u^+(λ) = 1` for all `λ ∈ [0, 1]` (Example 5.1). -/
noncomputable def nonContinuousFuzzyNumber : FuzzyNumber :=
  ofGoetschelVoxmanPair isGoetschelVoxmanPair_stepLowerFn

/-- Lower endpoint formula for `nonContinuousFuzzyNumber`. -/
@[simp]
theorem nonContinuousFuzzyNumber_lower (lam : I) :
    nonContinuousFuzzyNumber.lower lam = if (lam : ℝ) ≤ 1 / 2 then 0 else 1 :=
  congr_fun (ofGoetschelVoxmanPair_lower isGoetschelVoxmanPair_stepLowerFn) lam

/-- Upper endpoint formula for `nonContinuousFuzzyNumber`. -/
@[simp]
theorem nonContinuousFuzzyNumber_upper (lam : I) :
    nonContinuousFuzzyNumber.upper lam = 1 :=
  congr_fun (ofGoetschelVoxmanPair_upper isGoetschelVoxmanPair_stepLowerFn) lam

/-- The fuzzy number `nonContinuousFuzzyNumber` is not continuous (`∉ 𝔼¹_c`). -/
theorem not_isContinuousFuzzyNumber_nonContinuousFuzzyNumber :
    ¬ nonContinuousFuzzyNumber.IsContinuousFuzzyNumber := by
  intro hcont
  let lam₀ : I := ⟨1 / 2, by norm_num⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont.1.continuousAt (1 / 2) (by norm_num)
  set d : ℝ := min (δ / 2) (1 / 4)
  have hd_pos : 0 < d := lt_min (half_pos hδ) (by norm_num)
  have hd_lt_δ : d < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hd_le_quarter : d ≤ 1 / 4 := min_le_right _ _
  let lam : I := ⟨1 / 2 + d, ⟨by linarith, by linarith⟩⟩
  have hdist : dist lam lam₀ < δ := by
    rw [Subtype.dist_eq, Real.dist_eq]
    have habs : |(lam : ℝ) - (lam₀ : ℝ)| = d := by
      simp [lam, lam₀, abs_of_pos hd_pos]
    linarith
  have hval := hball hdist
  have hlam_gt : ¬ (lam : ℝ) ≤ 1 / 2 := by simp [lam]; linarith
  have hlam₀_le : (lam₀ : ℝ) ≤ 1 / 2 := by simp [lam₀]
  rw [Real.dist_eq, nonContinuousFuzzyNumber_lower, nonContinuousFuzzyNumber_lower,
    ite_eq_right hlam_gt, ite_eq_left hlam₀_le] at hval
  norm_num at hval

/-- Any constant map `t ↦ nonContinuousFuzzyNumber` is continuous into `(𝔼¹, d_∞)`
(Example 5.1). -/
theorem continuous_const_nonContinuousFuzzyNumber (K : Type*) [TopologicalSpace K] :
    Continuous (fun _ : K ↦ nonContinuousFuzzyNumber) :=
  continuous_const

/-- Example 5.1: for every topological space `K`, there exists a continuous function
`f : K → (𝔼¹, d_∞)` such that `f t` is not a continuous fuzzy number for any `t : K`. -/
theorem exists_continuous_forall_not_isContinuousFuzzyNumber
    (K : Type*) [TopologicalSpace K] :
    ∃ f : K → FuzzyNumber, Continuous f ∧ ∀ t : K, ¬ (f t).IsContinuousFuzzyNumber :=
  ⟨fun _ ↦ nonContinuousFuzzyNumber, continuous_const,
    fun _ ↦ not_isContinuousFuzzyNumber_nonContinuousFuzzyNumber⟩

private theorem nhdsWithin_Ioi_Icc_neBot {lam₀ : I} (hlam₀ : (lam₀ : ℝ) < 1) :
    (nhdsWithin lam₀ (Set.Ioi lam₀)).NeBot := by
  refine nhdsWithin_neBot.mpr fun U hU ↦ ?_
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  set d : ℝ := min (r / 2) ((1 - (lam₀ : ℝ)) / 2)
  have hd_pos : 0 < d := lt_min (half_pos hr) (half_pos (sub_pos.mpr hlam₀))
  have hd_lt_r : d < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
  have hd_lt_rem : d < 1 - (lam₀ : ℝ) :=
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self (sub_pos.mpr hlam₀))
  let α : I := ⟨(lam₀ : ℝ) + d, ⟨by linarith [lam₀.2.1], by linarith⟩⟩
  refine ⟨α, hrU ?_, ?_⟩
  · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    have habs : |(α : ℝ) - (lam₀ : ℝ)| = d := by simp [α, abs_of_pos hd_pos]
    linarith
  · change (lam₀ : ℝ) < (α : ℝ)
    simp [α]; linarith

/-! ### Lemma 5.2: Right-continuity of `λ₀ ↦ f(λ₀+, t₀)` on `[0, 1)` -/

/-- Lemma 5.2 (`\label{lem:rightL1}`, `ε`-`δ` form): for `f ∈ C̄([0, 1] × K)`, `t₀ : K`, and
`lam₀ ∈ [0, 1)`, the right-sided limit function `lam ↦ rightLimFirst f lam t₀` is
right-continuous at `lam₀`. -/
theorem rightLimFirst_rightContinuous_eps {K : Type*} [TopologicalSpace K] {f : I × K → ℝ}
    (hf : IsLeftContCont f) (t₀ : K) {lam₀ : I} (hlam₀ : (lam₀ : ℝ) < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, (lam₀ : ℝ) + δ ≤ 1 ∧
      ∀ lam : I, (lam₀ : ℝ) < (lam : ℝ) → (lam : ℝ) < (lam₀ : ℝ) + δ →
        |rightLimFirst f lam t₀ - rightLimFirst f lam₀ t₀| < ε := by
  have hmono : MonotoneInFirst f := (isLeftContCont_iff.mp hf).2.2
  have hne₀ : (nhdsWithin lam₀ (Set.Ioi lam₀)).NeBot := nhdsWithin_Ioi_Icc_neBot hlam₀
  obtain ⟨δ₁, hδ₁, hrl₀⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_rightLimFirst hmono hlam₀ t₀) ε hε
  set δ : ℝ := min δ₁ (1 - (lam₀ : ℝ))
  have hδ_pos : 0 < δ := lt_min hδ₁ (sub_pos.mpr hlam₀)
  have hδ_le_δ₁ : δ ≤ δ₁ := min_le_left _ _
  have hδ_le_rem : δ ≤ 1 - (lam₀ : ℝ) := min_le_right _ _
  refine ⟨δ, hδ_pos, by linarith, fun lam hlam_gt hlam_lt ↦ ?_⟩
  have hlam_lt1 : (lam : ℝ) < 1 := by linarith
  have hne_lam : (nhdsWithin lam (Set.Ioi lam)).NeBot := nhdsWithin_Ioi_Icc_neBot hlam_lt1
  let β_real : ℝ := ((lam : ℝ) + ((lam₀ : ℝ) + δ)) / 2
  have hlam_lt_β : (lam : ℝ) < β_real := by dsimp [β_real]; linarith
  have hβ_lt_end : β_real < (lam₀ : ℝ) + δ := by dsimp [β_real]; linarith
  let β : I := ⟨β_real, ⟨le_trans lam.2.1 (le_of_lt hlam_lt_β), by linarith⟩⟩
  have hβ_gt_lam₀ : lam₀ < β := by
    change (lam₀ : ℝ) < (β : ℝ)
    dsimp [β]; linarith
  have hdist_β : dist β lam₀ < δ₁ := by
    rw [Subtype.dist_eq, Real.dist_eq]
    have habs : |(β : ℝ) - (lam₀ : ℝ)| = (β : ℝ) - (lam₀ : ℝ) :=
      abs_of_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr hβ_gt_lam₀))
    dsimp [β] at habs ⊢
    linarith
  have hβ_close : |f (β, t₀) - rightLimFirst f lam₀ t₀| < ε := by
    simpa [Real.dist_eq] using hrl₀ hβ_gt_lam₀ hdist_β
  rcases monotoneInFirst_iff.mp hmono t₀ with hm | ha
  · have hlo₁ : rightLimFirst f lam₀ t₀ ≤ f (lam, t₀) := by
      refine le_of_tendsto (tendsto_rightLimFirst hmono hlam₀ t₀) ?_
      have hopen : IsOpen (Set.Iio lam) := isOpen_Iio
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hlam_gt)] with α hα
      exact hm (le_of_lt hα)
    have hlo₂ : f (lam, t₀) ≤ rightLimFirst f lam t₀ := by
      refine ge_of_tendsto (tendsto_rightLimFirst hmono hlam_lt1 t₀) ?_
      filter_upwards [self_mem_nhdsWithin] with α hα
      exact hm (le_of_lt hα)
    have hhi : rightLimFirst f lam t₀ ≤ f (β, t₀) := by
      refine le_of_tendsto (tendsto_rightLimFirst hmono hlam_lt1 t₀) ?_
      have hopen : IsOpen (Set.Iio β) := isOpen_Iio
      have hlam_lt_β' : lam < β := Subtype.coe_lt_coe.mp hlam_lt_β
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hlam_lt_β')] with α hα
      exact hm (le_of_lt hα)
    rw [abs_lt] at hβ_close ⊢
    constructor <;> linarith
  · have hhi₁ : f (lam, t₀) ≤ rightLimFirst f lam₀ t₀ := by
      refine ge_of_tendsto (tendsto_rightLimFirst hmono hlam₀ t₀) ?_
      have hopen : IsOpen (Set.Iio lam) := isOpen_Iio
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hlam_gt)] with α hα
      exact ha (le_of_lt hα)
    have hhi₂ : rightLimFirst f lam t₀ ≤ f (lam, t₀) := by
      refine le_of_tendsto (tendsto_rightLimFirst hmono hlam_lt1 t₀) ?_
      filter_upwards [self_mem_nhdsWithin] with α hα
      exact ha (le_of_lt hα)
    have hlo : f (β, t₀) ≤ rightLimFirst f lam t₀ := by
      refine ge_of_tendsto (tendsto_rightLimFirst hmono hlam_lt1 t₀) ?_
      have hopen : IsOpen (Set.Iio β) := isOpen_Iio
      have hlam_lt_β' : lam < β := Subtype.coe_lt_coe.mp hlam_lt_β
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hlam_lt_β')] with α hα
      exact ha (le_of_lt hα)
    rw [abs_lt] at hβ_close ⊢
    constructor <;> linarith

/-- Lemma 5.2 (`\label{lem:rightL1}`, filter form): for `f ∈ C̄([0, 1] × K)`, `t₀ : K`, and
`lam₀ ∈ [0, 1)`, `rightLimFirst f lam t₀ → rightLimFirst f lam₀ t₀` as `lam → lam₀⁺`. -/
theorem tendsto_rightLimFirst_nhdsGT {K : Type*} [TopologicalSpace K] {f : I × K → ℝ}
    (hf : IsLeftContCont f) (t₀ : K) {lam₀ : I} (hlam₀ : (lam₀ : ℝ) < 1) :
    Tendsto (fun lam : I ↦ rightLimFirst f lam t₀) (nhdsWithin lam₀ (Set.Ioi lam₀))
      (nhds (rightLimFirst f lam₀ t₀)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, _, hbound⟩ := rightLimFirst_rightContinuous_eps hf t₀ hlam₀ hε
  refine ⟨δ, hδ, fun {lam} hlam_gt hdist ↦ ?_⟩
  have hgt' : (lam₀ : ℝ) < (lam : ℝ) := Subtype.coe_lt_coe.mp hlam_gt
  rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hgt')] at hdist
  rw [Real.dist_eq]
  exact hbound lam hgt' (by linarith)

/-! ### Uniform Convergence on `[0, 1]` and Lemma 5.3 -/

/-- Uniform convergence of `f (lam, t)` to `f (lam, t₀)` across all `lam ∈ [0, 1]` as
`t → t₀` (`\eqref{eq:uniformLambda}`). -/
def TendstoUniformlyFirstAt {K : Type*} [TopologicalSpace K] (f : I × K → ℝ) (t₀ : K) : Prop :=
  ∀ ε > 0, ∃ V : Set K, IsOpen V ∧ t₀ ∈ V ∧
    ∀ t ∈ V, ∀ lam : I, |f (lam, t) - f (lam, t₀)| < ε

/-- Unfolding characterization of `TendstoUniformlyFirstAt`. -/
@[simp]
theorem tendstoUniformlyFirstAt_iff {K : Type*} [TopologicalSpace K] {f : I × K → ℝ} {t₀ : K} :
    TendstoUniformlyFirstAt f t₀ ↔
      ∀ ε > 0, ∃ V : Set K, IsOpen V ∧ t₀ ∈ V ∧
        ∀ t ∈ V, ∀ lam : I, |f (lam, t) - f (lam, t₀)| < ε :=
  Iff.rfl

/-- Lemma 5.3 (`\label{lem:rightL2}`, uniform neighborhood form): if `f ∈ C̄([0, 1] × K)` and
`f (lam, t) → f (lam, t₀)` uniformly in `lam ∈ [0, 1]`, then for every `ε > 0` there is an open
neighborhood `V` of `t₀` on which `|rightLimFirst f lam₀ t - rightLimFirst f lam₀ t₀| < ε`
simultaneously for all `lam₀ ∈ [0, 1)`. -/
theorem rightLimFirst_uniform_nhds {K : Type*} [TopologicalSpace K] {f : I × K → ℝ}
    (hf : IsLeftContCont f) {t₀ : K} (hunif : TendstoUniformlyFirstAt f t₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Set K, IsOpen V ∧ t₀ ∈ V ∧
      ∀ t ∈ V, ∀ lam₀ : I, (lam₀ : ℝ) < 1 →
        |rightLimFirst f lam₀ t - rightLimFirst f lam₀ t₀| < ε := by
  have hmono : MonotoneInFirst f := (isLeftContCont_iff.mp hf).2.2
  obtain ⟨V, hV_open, ht₀V, hV⟩ := tendstoUniformlyFirstAt_iff.mp hunif (ε / 3) (by linarith)
  refine ⟨V, hV_open, ht₀V, fun t htV lam₀ hlam₀ ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, hrl_t⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_rightLimFirst hmono hlam₀ t) (ε / 3) (by linarith)
  obtain ⟨δ₂, hδ₂, hrl_t₀⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_rightLimFirst hmono hlam₀ t₀) (ε / 3) (by linarith)
  set d : ℝ := min (min (δ₁ / 2) (δ₂ / 2)) ((1 - (lam₀ : ℝ)) / 2)
  have hd_pos : 0 < d :=
    lt_min (lt_min (half_pos hδ₁) (half_pos hδ₂)) (half_pos (sub_pos.mpr hlam₀))
  have hd_lt_δ₁ : d < δ₁ :=
    lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (half_lt_self hδ₁)
  have hd_lt_δ₂ : d < δ₂ :=
    lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (half_lt_self hδ₂)
  have hd_lt_rem : d < 1 - (lam₀ : ℝ) :=
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self (sub_pos.mpr hlam₀))
  let α : I := ⟨(lam₀ : ℝ) + d, ⟨by linarith [lam₀.2.1], by linarith⟩⟩
  have hα_gt : lam₀ < α := by
    change (lam₀ : ℝ) < (α : ℝ)
    simp [α]; linarith
  have hdist_α : dist α lam₀ = d := by
    rw [Subtype.dist_eq, Real.dist_eq]
    simp [α, abs_of_pos hd_pos]
  have h1 : |f (α, t) - rightLimFirst f lam₀ t| < ε / 3 := by
    simpa [Real.dist_eq] using hrl_t hα_gt (by linarith)
  have h2 : |f (α, t) - f (α, t₀)| < ε / 3 := hV t htV α
  have h3 : |f (α, t₀) - rightLimFirst f lam₀ t₀| < ε / 3 := by
    simpa [Real.dist_eq] using hrl_t₀ hα_gt (by linarith)
  have h1' : |rightLimFirst f lam₀ t - f (α, t)| < ε / 3 := by
    rwa [abs_sub_comm]
  calc |rightLimFirst f lam₀ t - rightLimFirst f lam₀ t₀|
      = |(rightLimFirst f lam₀ t - f (α, t)) +
          ((f (α, t) - f (α, t₀)) + (f (α, t₀) - rightLimFirst f lam₀ t₀))| := by ring_nf
    _ ≤ |rightLimFirst f lam₀ t - f (α, t)| +
          |(f (α, t) - f (α, t₀)) + (f (α, t₀) - rightLimFirst f lam₀ t₀)| := abs_add_le _ _
    _ ≤ |rightLimFirst f lam₀ t - f (α, t)| +
          (|f (α, t) - f (α, t₀)| + |f (α, t₀) - rightLimFirst f lam₀ t₀|) := by
        gcongr
        exact abs_add_le _ _
    _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add h1' (add_lt_add h2 h3)
    _ = ε := by ring

/-- Lemma 5.3 (`\label{lem:rightL2}`, continuity form): if `f ∈ C̄([0, 1] × K)` and
`f (lam, t) → f (lam, t₀)` uniformly in `lam ∈ [0, 1]`, then `t ↦ rightLimFirst f lam₀ t` is
continuous at `t₀` for every `lam₀ ∈ [0, 1)`. -/
theorem continuousAt_rightLimFirst {K : Type*} [TopologicalSpace K] {f : I × K → ℝ}
    (hf : IsLeftContCont f) {t₀ : K} (hunif : TendstoUniformlyFirstAt f t₀)
    {lam₀ : I} (hlam₀ : (lam₀ : ℝ) < 1) :
    ContinuousAt (fun t : K ↦ rightLimFirst f lam₀ t) t₀ := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨V, hV_open, ht₀V, hV⟩ := rightLimFirst_uniform_nhds hf hunif hε
  refine eventually_nhds_iff.mpr ⟨V, fun t htV ↦ ?_, hV_open, ht₀V⟩
  rw [Real.dist_eq]
  exact hV t htV lam₀ hlam₀

/-! ### Example 5.4 and Remark 5.5 -/

/-- The lower endpoint representation `g(λ, t) = f(t)^-(λ)` on `[0, 1] × [0, 1]` from the
Fang–Huang example (Examples 3.1, 5.4, and 5.8). -/
@[expose] noncomputable def fangHuangLowerGrid (p : I × I) : ℝ :=
  if (p.1 : ℝ) ≤ 1 / 2 then 0
  else if (p.2 : ℝ) = 0 then 1
  else ((p.1 : ℝ) - 1 / 2) ^ (p.2 : ℝ)

/-- Definitional unfolding of `fangHuangLowerGrid`. -/
theorem fangHuangLowerGrid_def (lam t : I) :
    fangHuangLowerGrid (lam, t) =
      if (lam : ℝ) ≤ 1 / 2 then 0
      else if (t : ℝ) = 0 then 1
      else ((lam : ℝ) - 1 / 2) ^ (t : ℝ) :=
  rfl

/-- For `lam ≤ 1 / 2`, `fangHuangLowerGrid (lam, t) = 0`. -/
theorem fangHuangLowerGrid_of_le_half {lam : I} (hlam : (lam : ℝ) ≤ 1 / 2) (t : I) :
    fangHuangLowerGrid (lam, t) = 0 :=
  ite_eq_left hlam

/-- For `1 / 2 < lam` and `t = 0`, `fangHuangLowerGrid (lam, 0) = 1`. -/
theorem fangHuangLowerGrid_of_gt_zero {lam : I} (hlam : 1 / 2 < (lam : ℝ)) :
    fangHuangLowerGrid (lam, (0 : I)) = 1 := by
  have hnot : ¬ (lam : ℝ) ≤ 1 / 2 := not_le.mpr hlam
  have h0 : ((0 : I) : ℝ) = 0 := rfl
  rw [fangHuangLowerGrid_def, ite_eq_right hnot, ite_eq_left h0]

/-- For `1 / 2 < lam` and `0 < t`, `fangHuangLowerGrid (lam, t) = (lam - 1 / 2) ^ t`. -/
theorem fangHuangLowerGrid_of_gt_pos {lam t : I} (hlam : 1 / 2 < (lam : ℝ))
    (ht : (0 : ℝ) < (t : ℝ)) :
    fangHuangLowerGrid (lam, t) = ((lam : ℝ) - 1 / 2) ^ (t : ℝ) := by
  have hnot : ¬ (lam : ℝ) ≤ 1 / 2 := not_le.mpr hlam
  have ht0 : (t : ℝ) ≠ 0 := ne_of_gt ht
  rw [fangHuangLowerGrid_def, ite_eq_right hnot, ite_eq_right ht0]

private theorem monotoneInFirst_fangHuangLowerGrid : MonotoneInFirst fangHuangLowerGrid := by
  rw [monotoneInFirst_iff]
  intro t
  left
  intro α₁ α₂ hle
  dsimp only
  by_cases h1 : (α₁ : ℝ) ≤ 1 / 2
  · rw [fangHuangLowerGrid_of_le_half h1 t]
    by_cases h2 : (α₂ : ℝ) ≤ 1 / 2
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
    have h2 : (1 : ℝ) / 2 < (α₂ : ℝ) := lt_of_lt_of_le h1 (Subtype.coe_le_coe.mpr hle)
    by_cases ht0 : (t : ℝ) = 0
    · have ht_eq : t = 0 := Subtype.ext ht0
      subst ht_eq
      rw [fangHuangLowerGrid_of_gt_zero h1, fangHuangLowerGrid_of_gt_zero h2]
    · have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
      rw [fangHuangLowerGrid_of_gt_pos h1 ht_pos, fangHuangLowerGrid_of_gt_pos h2 ht_pos]
      exact Real.rpow_le_rpow (by linarith) (by linarith [Subtype.coe_le_coe.mpr hle]) t.2.1

private theorem isSeparatelyLeftContCont_fangHuangLowerGrid :
    IsSeparatelyLeftContCont fangHuangLowerGrid := by
  rw [isSeparatelyLeftContCont_iff]
  refine ⟨fun t lam _ ↦ ?_, fun lam _ ↦ ?_⟩
  · by_cases hle : (lam : ℝ) ≤ 1 / 2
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
  · by_cases hle : (lam : ℝ) ≤ 1 / 2
    · have heq : (fun t : I ↦ fangHuangLowerGrid (lam, t)) = fun _ ↦ (0 : ℝ) := by
        ext t
        exact fangHuangLowerGrid_of_le_half hle t
      rw [heq]
      exact continuous_const
    · push Not at hle
      have heq : (fun t : I ↦ fangHuangLowerGrid (lam, t)) =
          fun t : I ↦ ((lam : ℝ) - 1 / 2) ^ (t : ℝ) := by
        ext t
        by_cases ht0 : (t : ℝ) = 0
        · have ht_eq : t = 0 := Subtype.ext ht0
          subst ht_eq
          rw [fangHuangLowerGrid_of_gt_zero hle]
          simp
        · have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
          exact fangHuangLowerGrid_of_gt_pos hle ht_pos
      rw [heq]
      exact (Real.continuous_const_rpow (ne_of_gt (by linarith))).comp continuous_subtype_val

/-- The Fang–Huang lower endpoint grid belongs to `C̄([0, 1] × [0, 1])`. -/
theorem isLeftContCont_fangHuangLowerGrid : IsLeftContCont fangHuangLowerGrid := by
  rw [isLeftContCont_iff]
  refine ⟨?_, ?_, monotoneInFirst_fangHuangLowerGrid⟩
  · intro lam t hlam
    exact jointlyLeftContContAt_of_separately isSeparatelyLeftContCont_fangHuangLowerGrid
      monotoneInFirst_fangHuangLowerGrid hlam t
  · intro t
    rw [isJointlyRightContContAt_iff]
    intro ε hε
    refine ⟨1 / 2, by norm_num, Set.univ, isOpen_univ, trivial, fun α s _ hα _ ↦ ?_⟩
    have hα_le : (α : ℝ) ≤ 1 / 2 := by
      have h0 : ((0 : I) : ℝ) = 0 := rfl
      linarith
    have h0_le : ((0 : I) : ℝ) ≤ 1 / 2 := by norm_num
    rw [fangHuangLowerGrid_of_le_half hα_le s, fangHuangLowerGrid_of_le_half h0_le t]
    simpa using hε

/-- In Example 5.4, at `lam₀ = 1 / 2` and `t > 0`, `rightLimFirst fangHuangLowerGrid lam₀ t = 0`. -/
theorem rightLimFirst_fangHuangLowerGrid_of_pos {t : I} (ht : (0 : ℝ) < (t : ℝ)) :
    rightLimFirst fangHuangLowerGrid ⟨1 / 2, by norm_num⟩ t = 0 := by
  let lam₀ : I := ⟨1 / 2, by norm_num⟩
  have hlam₀ : (lam₀ : ℝ) < 1 := by dsimp [lam₀]; norm_num
  have hne : (nhdsWithin lam₀ (Set.Ioi lam₀)).NeBot := nhdsWithin_Ioi_Icc_neBot hlam₀
  have ht0 : (t : ℝ) ≠ 0 := ne_of_gt ht
  have hev : (fun α : I ↦ fangHuangLowerGrid (α, t)) =ᶠ[nhdsWithin lam₀ (Set.Ioi lam₀)]
      fun α : I ↦ ((α : ℝ) - 1 / 2) ^ (t : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with α hα
    have hα_gt : (1 : ℝ) / 2 < (α : ℝ) := hα
    exact fangHuangLowerGrid_of_gt_pos hα_gt ht
  have hcont : Continuous (fun α : I ↦ ((α : ℝ) - 1 / 2) ^ (t : ℝ)) :=
    (continuous_subtype_val.sub continuous_const).rpow_const (fun _ ↦ Or.inr (le_of_lt ht))
  have htend : Tendsto (fun α : I ↦ ((α : ℝ) - 1 / 2) ^ (t : ℝ))
      (nhdsWithin lam₀ (Set.Ioi lam₀)) (nhds (0 : ℝ)) := by
    have hval : ((lam₀ : ℝ) - 1 / 2) ^ (t : ℝ) = 0 := by
      simp [lam₀, Real.zero_rpow ht0]
    rw [← hval]
    exact (hcont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  exact (htend.congr' hev.symm).limUnder_eq

/-- In Example 5.4, at `lam₀ = 1 / 2` and `t = 0`, `rightLimFirst fangHuangLowerGrid lam₀ 0 = 1`. -/
theorem rightLimFirst_fangHuangLowerGrid_zero :
    rightLimFirst fangHuangLowerGrid ⟨1 / 2, by norm_num⟩ 0 = 1 := by
  let lam₀ : I := ⟨1 / 2, by norm_num⟩
  have hlam₀ : (lam₀ : ℝ) < 1 := by dsimp [lam₀]; norm_num
  have hne : (nhdsWithin lam₀ (Set.Ioi lam₀)).NeBot := nhdsWithin_Ioi_Icc_neBot hlam₀
  have hev : (fun α : I ↦ fangHuangLowerGrid (α, (0 : I))) =ᶠ[nhdsWithin lam₀ (Set.Ioi lam₀)]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with α hα
    have hα_gt : (1 : ℝ) / 2 < (α : ℝ) := hα
    exact fangHuangLowerGrid_of_gt_zero hα_gt
  exact (tendsto_const_nhds.congr' hev.symm).limUnder_eq

/-- Example 5.4: for the Fang–Huang lower grid, the right-sided limit
function `t ↦ rightLimFirst fangHuangLowerGrid (1 / 2) t` is discontinuous at `t = 0`. -/
theorem not_continuousAt_rightLimFirst_fangHuangLowerGrid :
    ¬ ContinuousAt (fun t : I ↦ rightLimFirst fangHuangLowerGrid ⟨1 / 2, by norm_num⟩ t) 0 := by
  intro hc
  let lam₀ : I := ⟨1 / 2, by norm_num⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hc (1 / 2) (by norm_num)
  set d : ℝ := min (δ / 2) (1 / 2)
  have hd_pos : 0 < d := lt_min (half_pos hδ) (by norm_num)
  have hd_lt_δ : d < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hd_le_half : d ≤ 1 / 2 := min_le_right _ _
  let t : I := ⟨d, ⟨le_of_lt hd_pos, by linarith⟩⟩
  have hdist : dist t (0 : I) < δ := by
    rw [Subtype.dist_eq, Real.dist_eq]
    have habs : |(t : ℝ) - ((0 : I) : ℝ)| = d := by
      simp [t, abs_of_pos hd_pos]
    linarith
  have hval := hball hdist
  have ht_pos : (0 : ℝ) < (t : ℝ) := hd_pos
  rw [Real.dist_eq, rightLimFirst_fangHuangLowerGrid_of_pos ht_pos,
    rightLimFirst_fangHuangLowerGrid_zero] at hval
  norm_num at hval

/-- Remark 5.5 (lower endpoint): for every continuous `f : K → (𝔼¹, d_∞)`, the lower endpoint
representation `(lam, t) ↦ (f t)^-(lam)` belongs to `C̄([0, 1] × K)`. -/
theorem isLeftContCont_lower_of_continuous {K : Type*} [TopologicalSpace K]
    {f : K → FuzzyNumber} (hf : Continuous f) :
    IsLeftContCont (fun p : I × K ↦ (f p.2).lower p.1) := by
  have hmono : MonotoneInFirst (fun p : I × K ↦ (f p.2).lower p.1) :=
    monotoneInFirst_iff.mpr fun t ↦ Or.inl (f t).monotone_lower
  have hsep : IsSeparatelyLeftContCont (fun p : I × K ↦ (f p.2).lower p.1) := by
    rw [isSeparatelyLeftContCont_iff]
    refine ⟨fun t lam hlam ↦ (f t).continuousWithinAt_lower_Iic hlam, fun lam _ ↦ ?_⟩
    rw [continuous_iff_continuousAt]
    intro t₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    refine eventually_nhds_iff.mpr ⟨f ⁻¹' Metric.ball (f t₀) ε, fun s hs ↦ ?_,
      hf.isOpen_preimage _ Metric.isOpen_ball, Metric.mem_ball_self hε⟩
    rw [Real.dist_eq]
    have hdist : dist (f s) (f t₀) < ε := by simpa [Metric.mem_ball] using hs
    exact lt_of_le_of_lt (FuzzyNumber.abs_lower_sub_le_dist (f s) (f t₀) lam) hdist
  rw [isLeftContCont_iff]
  refine ⟨fun lam t hlam ↦ jointlyLeftContContAt_of_separately hsep hmono hlam t, ?_, hmono⟩
  intro t₀
  rw [isJointlyRightContContAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hright⟩ := Metric.continuousAt_iff.mp (f t₀).continuousAt_lower_zero
    (ε / 2) (half_pos hε)
  refine ⟨δ₁, hδ₁, f ⁻¹' Metric.ball (f t₀) (ε / 2),
    hf.isOpen_preimage _ Metric.isOpen_ball, Metric.mem_ball_self (half_pos hε),
    fun α s hα_pos hα_lt hs ↦ ?_⟩
  have hdist_α : dist α (0 : I) < δ₁ := by
    rw [Subtype.dist_eq, Real.dist_eq]
    have h0 : ((0 : I) : ℝ) = 0 := rfl
    rw [h0, sub_zero, abs_of_pos hα_pos]
    linarith
  have hdist : dist (f s) (f t₀) < ε / 2 := by simpa [Metric.mem_ball] using hs
  have h1 : |(f s).lower α - (f t₀).lower α| < ε / 2 :=
    lt_of_le_of_lt (FuzzyNumber.abs_lower_sub_le_dist (f s) (f t₀) α) hdist
  have h2 : |(f t₀).lower α - (f t₀).lower 0| < ε / 2 := by
    simpa [Real.dist_eq] using hright hdist_α
  calc |(f s).lower α - (f t₀).lower 0|
      = |((f s).lower α - (f t₀).lower α) + ((f t₀).lower α - (f t₀).lower 0)| := by ring_nf
    _ ≤ |(f s).lower α - (f t₀).lower α| + |(f t₀).lower α - (f t₀).lower 0| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- Remark 5.5 (upper endpoint): for every continuous `f : K → (𝔼¹, d_∞)`, the upper endpoint
representation `(lam, t) ↦ (f t)^+(lam)` belongs to `C̄([0, 1] × K)`. -/
theorem isLeftContCont_upper_of_continuous {K : Type*} [TopologicalSpace K]
    {f : K → FuzzyNumber} (hf : Continuous f) :
    IsLeftContCont (fun p : I × K ↦ (f p.2).upper p.1) := by
  have hmono : MonotoneInFirst (fun p : I × K ↦ (f p.2).upper p.1) :=
    monotoneInFirst_iff.mpr fun t ↦ Or.inr (f t).antitone_upper
  have hsep : IsSeparatelyLeftContCont (fun p : I × K ↦ (f p.2).upper p.1) := by
    rw [isSeparatelyLeftContCont_iff]
    refine ⟨fun t lam hlam ↦ (f t).continuousWithinAt_upper_Iic hlam, fun lam _ ↦ ?_⟩
    rw [continuous_iff_continuousAt]
    intro t₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    refine eventually_nhds_iff.mpr ⟨f ⁻¹' Metric.ball (f t₀) ε, fun s hs ↦ ?_,
      hf.isOpen_preimage _ Metric.isOpen_ball, Metric.mem_ball_self hε⟩
    rw [Real.dist_eq]
    have hdist : dist (f s) (f t₀) < ε := by simpa [Metric.mem_ball] using hs
    exact lt_of_le_of_lt (FuzzyNumber.abs_upper_sub_le_dist (f s) (f t₀) lam) hdist
  rw [isLeftContCont_iff]
  refine ⟨fun lam t hlam ↦ jointlyLeftContContAt_of_separately hsep hmono hlam t, ?_, hmono⟩
  intro t₀
  rw [isJointlyRightContContAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hright⟩ := Metric.continuousAt_iff.mp (f t₀).continuousAt_upper_zero
    (ε / 2) (half_pos hε)
  refine ⟨δ₁, hδ₁, f ⁻¹' Metric.ball (f t₀) (ε / 2),
    hf.isOpen_preimage _ Metric.isOpen_ball, Metric.mem_ball_self (half_pos hε),
    fun α s hα_pos hα_lt hs ↦ ?_⟩
  have hdist_α : dist α (0 : I) < δ₁ := by
    rw [Subtype.dist_eq, Real.dist_eq]
    have h0 : ((0 : I) : ℝ) = 0 := rfl
    rw [h0, sub_zero, abs_of_pos hα_pos]
    linarith
  have hdist : dist (f s) (f t₀) < ε / 2 := by simpa [Metric.mem_ball] using hs
  have h1 : |(f s).upper α - (f t₀).upper α| < ε / 2 :=
    lt_of_le_of_lt (FuzzyNumber.abs_upper_sub_le_dist (f s) (f t₀) α) hdist
  have h2 : |(f t₀).upper α - (f t₀).upper 0| < ε / 2 := by
    simpa [Real.dist_eq] using hright hdist_α
  calc |(f s).upper α - (f t₀).upper 0|
      = |((f s).upper α - (f t₀).upper α) + ((f t₀).upper α - (f t₀).upper 0)| := by ring_nf
    _ ≤ |(f s).upper α - (f t₀).upper α| + |(f t₀).upper α - (f t₀).upper 0| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- Remark 5.5 (uniform convergence of lower endpoints): for every continuous `f : K → (𝔼¹, d_∞)`
and `t₀ : K`, `(f t)^-(lam) → (f t₀)^-(lam)` uniformly in `lam ∈ [0, 1]` as `t → t₀`. -/
theorem tendstoUniformlyFirstAt_lower_of_continuous {K : Type*} [TopologicalSpace K]
    {f : K → FuzzyNumber} (hf : Continuous f) (t₀ : K) :
    TendstoUniformlyFirstAt (fun p : I × K ↦ (f p.2).lower p.1) t₀ := by
  intro ε hε
  refine ⟨f ⁻¹' Metric.ball (f t₀) ε, hf.isOpen_preimage _ Metric.isOpen_ball,
    Metric.mem_ball_self hε, fun t ht lam ↦ ?_⟩
  have hdist : dist (f t) (f t₀) < ε := by simpa [Metric.mem_ball] using ht
  exact lt_of_le_of_lt (FuzzyNumber.abs_lower_sub_le_dist (f t) (f t₀) lam) hdist

/-- Remark 5.5 (uniform convergence of upper endpoints): for every continuous `f : K → (𝔼¹, d_∞)`
and `t₀ : K`, `(f t)^+(lam) → (f t₀)^+(lam)` uniformly in `lam ∈ [0, 1]` as `t → t₀`. -/
theorem tendstoUniformlyFirstAt_upper_of_continuous {K : Type*} [TopologicalSpace K]
    {f : K → FuzzyNumber} (hf : Continuous f) (t₀ : K) :
    TendstoUniformlyFirstAt (fun p : I × K ↦ (f p.2).upper p.1) t₀ := by
  intro ε hε
  refine ⟨f ⁻¹' Metric.ball (f t₀) ε, hf.isOpen_preimage _ Metric.isOpen_ball,
    Metric.mem_ball_self hε, fun t ht lam ↦ ?_⟩
  have hdist : dist (f t) (f t₀) < ε := by simpa [Metric.mem_ball] using ht
  exact lt_of_le_of_lt (FuzzyNumber.abs_upper_sub_le_dist (f t) (f t₀) lam) hdist

/-- Remark 5.5 (lower right-limit continuity): for every continuous `f : K → (𝔼¹, d_∞)`,
`t₀ : K`, and `lam₀ ∈ [0, 1)`, `t ↦ rightLimFirst (fun p ↦ (f p.2).lower p.1) lam₀ t` is
continuous at `t₀`. -/
theorem continuousAt_rightLimFirst_lower_of_continuous {K : Type*} [TopologicalSpace K]
    {f : K → FuzzyNumber} (hf : Continuous f) (t₀ : K) {lam₀ : I} (hlam₀ : (lam₀ : ℝ) < 1) :
    ContinuousAt (fun t : K ↦ rightLimFirst (fun p : I × K ↦ (f p.2).lower p.1) lam₀ t) t₀ :=
  continuousAt_rightLimFirst (isLeftContCont_lower_of_continuous hf)
    (tendstoUniformlyFirstAt_lower_of_continuous hf t₀) hlam₀

/-- Remark 5.5 (upper right-limit continuity): for every continuous `f : K → (𝔼¹, d_∞)`,
`t₀ : K`, and `lam₀ ∈ [0, 1)`, `t ↦ rightLimFirst (fun p ↦ (f p.2).upper p.1) lam₀ t` is
continuous at `t₀`. -/
theorem continuousAt_rightLimFirst_upper_of_continuous {K : Type*} [TopologicalSpace K]
    {f : K → FuzzyNumber} (hf : Continuous f) (t₀ : K) {lam₀ : I} (hlam₀ : (lam₀ : ℝ) < 1) :
    ContinuousAt (fun t : K ↦ rightLimFirst (fun p : I × K ↦ (f p.2).upper p.1) lam₀ t) t₀ :=
  continuousAt_rightLimFirst (isLeftContCont_upper_of_continuous hf)
    (tendstoUniformlyFirstAt_upper_of_continuous hf t₀) hlam₀

/-- Remark 5.5: for every continuous `f : K → (𝔼¹, d_∞)`, `t₀ : K`, and `lam₀ ∈ [0, 1)`, both
right-sided limit functions `t ↦ f_i(lam₀+, t)` (`i = 1, 2`) are continuous at `t₀`. -/
theorem continuousAt_rightLimFirst_of_continuous {K : Type*} [TopologicalSpace K]
    {f : K → FuzzyNumber} (hf : Continuous f) (t₀ : K) {lam₀ : I} (hlam₀ : (lam₀ : ℝ) < 1) :
    ContinuousAt (fun t : K ↦ rightLimFirst (fun p : I × K ↦ (f p.2).lower p.1) lam₀ t) t₀ ∧
    ContinuousAt (fun t : K ↦ rightLimFirst (fun p : I × K ↦ (f p.2).upper p.1) lam₀ t) t₀ :=
  ⟨continuousAt_rightLimFirst_lower_of_continuous hf t₀ hlam₀,
    continuousAt_rightLimFirst_upper_of_continuous hf t₀ hlam₀⟩

/-! ### Lemma 5.6, Remark 5.7, and Example 5.8: Jointly Right-Limit–Continuous Property -/

/-- A function `f : [0, 1] × K → ℝ` satisfies the jointly right-limit–continuous property at
`(lam₀, t₀) ∈ [0, 1) × K` (`\eqref{eq:RLCP}`) if `f (lam, t) → f(lam₀+, t₀)` as `lam ↓ lam₀`
and `t → t₀`. -/
def IsJointlyRightLimContAt {K : Type*} [TopologicalSpace K] (f : I × K → ℝ)
    (lam₀ : I) (t₀ : K) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∃ V : Set K, IsOpen V ∧ t₀ ∈ V ∧
    ∀ (lam : I) (t : K), (lam₀ : ℝ) < (lam : ℝ) → (lam : ℝ) < (lam₀ : ℝ) + δ → t ∈ V →
      |f (lam, t) - rightLimFirst f lam₀ t₀| < ε

/-- Unfolding characterization of `IsJointlyRightLimContAt`. -/
@[simp]
theorem isJointlyRightLimContAt_iff {K : Type*} [TopologicalSpace K] {f : I × K → ℝ}
    {lam₀ : I} {t₀ : K} :
    IsJointlyRightLimContAt f lam₀ t₀ ↔
      ∀ ε > 0, ∃ δ > 0, ∃ V : Set K, IsOpen V ∧ t₀ ∈ V ∧
        ∀ (lam : I) (t : K), (lam₀ : ℝ) < (lam : ℝ) → (lam : ℝ) < (lam₀ : ℝ) + δ → t ∈ V →
          |f (lam, t) - rightLimFirst f lam₀ t₀| < ε :=
  Iff.rfl

/-- Lemma 5.6: if `f ∈ C̄([0, 1] × K)` and `f (lam, t) → f (lam, t₀)`
uniformly in `lam ∈ [0, 1]`, then `f` is jointly right-limit–continuous at `(lam₀, t₀)` for
every `lam₀ ∈ [0, 1)`. -/
theorem isJointlyRightLimContAt_of_tendstoUniformlyFirstAt {K : Type*} [TopologicalSpace K]
    {f : I × K → ℝ} (hf : IsLeftContCont f) {t₀ : K} (hunif : TendstoUniformlyFirstAt f t₀)
    {lam₀ : I} (hlam₀ : (lam₀ : ℝ) < 1) :
    IsJointlyRightLimContAt f lam₀ t₀ := by
  have hmono : MonotoneInFirst f := (isLeftContCont_iff.mp hf).2.2
  intro ε hε
  obtain ⟨δ, hδ, hrl⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_rightLimFirst hmono hlam₀ t₀) (ε / 2) (half_pos hε)
  obtain ⟨V, hV_open, ht₀V, hV⟩ := tendstoUniformlyFirstAt_iff.mp hunif (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, V, hV_open, ht₀V, fun lam t hlam_gt hlam_lt htV ↦ ?_⟩
  have hlam_gt' : lam₀ < lam := Subtype.coe_lt_coe.mpr hlam_gt
  have hdist : dist lam lam₀ < δ := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hlam_gt)]
    linarith
  have h1 : |f (lam, t) - f (lam, t₀)| < ε / 2 := hV t htV lam
  have h2 : |f (lam, t₀) - rightLimFirst f lam₀ t₀| < ε / 2 := by
    simpa [Real.dist_eq] using hrl hlam_gt' hdist
  calc |f (lam, t) - rightLimFirst f lam₀ t₀|
      = |(f (lam, t) - f (lam, t₀)) + (f (lam, t₀) - rightLimFirst f lam₀ t₀)| := by ring_nf
    _ ≤ |f (lam, t) - f (lam, t₀)| + |f (lam, t₀) - rightLimFirst f lam₀ t₀| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- Remark 5.7 (lower endpoint): for every continuous `f : K → (𝔼¹, d_∞)`, `t₀ : K`, and
`lam₀ ∈ [0, 1)`, the lower endpoint representation `(lam, t) ↦ (f t)^-(lam)` is jointly
right-limit–continuous at `(lam₀, t₀)`. -/
theorem isJointlyRightLimContAt_lower_of_continuous {K : Type*} [TopologicalSpace K]
    {f : K → FuzzyNumber} (hf : Continuous f) (t₀ : K) {lam₀ : I} (hlam₀ : (lam₀ : ℝ) < 1) :
    IsJointlyRightLimContAt (fun p : I × K ↦ (f p.2).lower p.1) lam₀ t₀ :=
  isJointlyRightLimContAt_of_tendstoUniformlyFirstAt (isLeftContCont_lower_of_continuous hf)
    (tendstoUniformlyFirstAt_lower_of_continuous hf t₀) hlam₀

/-- Remark 5.7 (upper endpoint): for every continuous `f : K → (𝔼¹, d_∞)`, `t₀ : K`, and
`lam₀ ∈ [0, 1)`, the upper endpoint representation `(lam, t) ↦ (f t)^+(lam)` is jointly
right-limit–continuous at `(lam₀, t₀)`. -/
theorem isJointlyRightLimContAt_upper_of_continuous {K : Type*} [TopologicalSpace K]
    {f : K → FuzzyNumber} (hf : Continuous f) (t₀ : K) {lam₀ : I} (hlam₀ : (lam₀ : ℝ) < 1) :
    IsJointlyRightLimContAt (fun p : I × K ↦ (f p.2).upper p.1) lam₀ t₀ :=
  isJointlyRightLimContAt_of_tendstoUniformlyFirstAt (isLeftContCont_upper_of_continuous hf)
    (tendstoUniformlyFirstAt_upper_of_continuous hf t₀) hlam₀

/-- Remark 5.7: for every continuous `f : K → (𝔼¹, d_∞)`, `t₀ : K`, and `lam₀ ∈ [0, 1)`, both
endpoint representations `f_1` and `f_2` satisfy the jointly right-limit–continuous property at
`(lam₀, t₀)`. -/
theorem isJointlyRightLimContAt_of_continuous {K : Type*} [TopologicalSpace K]
    {f : K → FuzzyNumber} (hf : Continuous f) (t₀ : K) {lam₀ : I} (hlam₀ : (lam₀ : ℝ) < 1) :
    IsJointlyRightLimContAt (fun p : I × K ↦ (f p.2).lower p.1) lam₀ t₀ ∧
    IsJointlyRightLimContAt (fun p : I × K ↦ (f p.2).upper p.1) lam₀ t₀ :=
  ⟨isJointlyRightLimContAt_lower_of_continuous hf t₀ hlam₀,
    isJointlyRightLimContAt_upper_of_continuous hf t₀ hlam₀⟩

/-- Example 5.8: the Fang–Huang lower endpoint grid `g(lam, t) = f(t)^-(lam)` fails the jointly
right-limit–continuous property at `(1 / 2, 0)`. -/
theorem not_isJointlyRightLimContAt_fangHuangLowerGrid :
    ¬ IsJointlyRightLimContAt fangHuangLowerGrid ⟨1 / 2, by norm_num⟩ 0 := by
  intro hjoint
  let lam₀ : I := ⟨1 / 2, by norm_num⟩
  obtain ⟨δ, hδ, V, hV_open, h0V, hbound⟩ :=
    isJointlyRightLimContAt_iff.mp hjoint (1 / 4) (by norm_num)
  obtain ⟨η, hη, hηV⟩ := Metric.isOpen_iff.mp hV_open (0 : I) h0V
  set t_real : ℝ := min (η / 2) (1 / 2)
  have ht_pos : 0 < t_real := lt_min (half_pos hη) (by norm_num)
  have ht_lt_η : t_real < η := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη)
  have ht_le_half : t_real ≤ 1 / 2 := min_le_right _ _
  let t : I := ⟨t_real, ⟨le_of_lt ht_pos, by linarith⟩⟩
  have htV : t ∈ V := by
    refine hηV ?_
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    have h0 : ((0 : I) : ℝ) = 0 := rfl
    rw [h0, sub_zero, abs_of_pos ht_pos]
    exact ht_lt_η
  have ht_ne : (t : ℝ) ≠ 0 := ne_of_gt ht_pos
  set r : ℝ := (1 / 2 : ℝ) ^ (1 / (t : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  set d : ℝ := min (min (δ / 2) (1 / 4)) (r / 2)
  have hd_pos : 0 < d := lt_min (lt_min (half_pos hδ) (by norm_num)) (half_pos hr_pos)
  have hd_lt_δ : d < δ :=
    lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (half_lt_self hδ)
  have hd_le_quarter : d ≤ 1 / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hd_lt_r : d < r := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_pos)
  let lam : I := ⟨1 / 2 + d, ⟨by linarith, by linarith⟩⟩
  have hlam_gt : (lam₀ : ℝ) < (lam : ℝ) := by simp [lam₀, lam]; linarith
  have hlam_lt : (lam : ℝ) < (lam₀ : ℝ) + δ := by simp [lam₀, lam]; linarith
  have hval := hbound lam t hlam_gt hlam_lt htV
  have hlam_gt_half : (1 : ℝ) / 2 < (lam : ℝ) := by simp [lam]; linarith
  have hg_eq : fangHuangLowerGrid (lam, t) = d ^ (t : ℝ) := by
    rw [fangHuangLowerGrid_of_gt_pos hlam_gt_half ht_pos]
    have hsub : (lam : ℝ) - 1 / 2 = d := by simp [lam]
    rw [hsub]
  have hd_rpow_nonneg : 0 ≤ d ^ (t : ℝ) := Real.rpow_nonneg (le_of_lt hd_pos) _
  have hd_rpow_lt : d ^ (t : ℝ) < 1 / 2 := by
    calc d ^ (t : ℝ)
        < r ^ (t : ℝ) := Real.rpow_lt_rpow (le_of_lt hd_pos) hd_lt_r ht_pos
      _ = (1 / 2 : ℝ) ^ ((1 / (t : ℝ)) * (t : ℝ)) := by
          dsimp [r]
          rw [← Real.rpow_mul (by norm_num)]
      _ = 1 / 2 := by rw [one_div_mul_cancel ht_ne, Real.rpow_one]
  have hrl0 : rightLimFirst fangHuangLowerGrid ⟨1 / 2, by norm_num⟩ 0 = 1 :=
    rightLimFirst_fangHuangLowerGrid_zero
  rw [hg_eq, hrl0] at hval
  rcases abs_lt.mp hval with ⟨hlo, _⟩
  linarith

end Papers.arxiv_2603_26854
