module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hien Duy Nguyen, Kei Hirose, "Consistency
   of the Bayesian Information Criterion for Model Selection in Exploratory Factor Analysis",
   arXiv:2604.07998, https://arxiv.org/abs/2604.07998. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_07998.Defs
public import Papers.arxiv_2604_07998.LikelihoodComparisons

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Strong Model-Selection Consistency for Misspecified Factor Analysis

This module formalizes Section 3 and Appendix A.3 of Nguyen and Hirose (`arXiv:2604.07998`):
- Theorem `thm:main` (Appendix A.3.1): under Assumption `ass:miss` and penalty conditions
  `(P1)`–`(P3)`, the penalized selector eventually belongs to `K_0` almost surely and the
  selected factor order `q̂_n` converges almost surely to the pseudo-true order `q_*`.
- Invariance of order selection under adding a common mean complexity penalty `(1 / 2) p log n`
  (Section 2.3).
- Corollary `cor:bic` and Remark `rem:Kstarstar` (Appendix A.3.2): strong consistency of BIC for
  `q_*` and eventual model-index membership in the minimal-complexity optimal class `K_{**}`.
- Corollary `cor:dense`: automatic strict monotonicity of conventional dense exploratory
  complexity weights on `q = 0, …, q_max ≤ p - 1` and strong consistency of BIC.
- Corollary `cor:sparse`: strong consistency of BIC for sparse exploratory and confirmatory
  factor-analysis families with order-separating complexity assignments.
- Corollary `cor:separable` and Section 3.3: strong consistency for separable penalty systems
  `a_{k,n} = b_n c_k`, including CAIC, HBIC, Sclove's adjusted BIC, and power-logarithmic
  penalties `(log n)^α` (`α > 0`).

## Main declarations

- `Papers.arxiv_2604_07998.selectedModel_mem_minimalOptimalModelSet_ae_eventually`,
  `Papers.arxiv_2604_07998.selectedOrder_eq_pseudoTrueOrder_ae_eventually`,
  `Papers.arxiv_2604_07998.tendsto_selectedOrder_ae`: Theorem `thm:main`.
- `Papers.arxiv_2604_07998.selectedModels_add_common_penalty`,
  `Papers.arxiv_2604_07998.selectedModel_add_common_penalty`,
  `Papers.arxiv_2604_07998.selectedOrder_add_common_penalty`: invariance under common mean
  penalties (Section 2.3).
- `Papers.arxiv_2604_07998.minComplexity`,
  `Papers.arxiv_2604_07998.minComplexityOptimalSet`,
  `Papers.arxiv_2604_07998.OrderSeparatingComplexity`,
  `Papers.arxiv_2604_07998.penaltyConditions_bicPenalty`,
  `Papers.arxiv_2604_07998.bic_selectedOrder_eq_pseudoTrueOrder_ae_eventually`,
  `Papers.arxiv_2604_07998.bic_selectedModel_mem_minComplexityOptimalSet_ae_eventually`,
  `Papers.arxiv_2604_07998.bic_selectedModel_eq_of_minComplexityOptimalSet_eq_singleton`:
  Corollary `cor:bic` and Remark `rem:Kstarstar`.
- `Papers.arxiv_2604_07998.denseFactorModels`,
  `Papers.arxiv_2604_07998.denseComplexity_pos`,
  `Papers.arxiv_2604_07998.denseComplexity_succ_sub`,
  `Papers.arxiv_2604_07998.strictMonoOn_denseComplexity`,
  `Papers.arxiv_2604_07998.orderSeparatingComplexity_denseFactorModels`,
  `Papers.arxiv_2604_07998.dense_bic_selectedOrder_eq_pseudoTrueOrder_ae_eventually`:
  Corollary `cor:dense`.
- `Papers.arxiv_2604_07998.rawSupportComplexity_pos`,
  `Papers.arxiv_2604_07998.sparse_bic_consistency`: Corollary `cor:sparse`.
- `Papers.arxiv_2604_07998.penaltyConditions_separable`,
  `Papers.arxiv_2604_07998.separable_selectedOrder_eq_pseudoTrueOrder_ae_eventually`,
  `Papers.arxiv_2604_07998.caic_selectedOrder_eq_pseudoTrueOrder_ae_eventually`,
  `Papers.arxiv_2604_07998.hbic_selectedOrder_eq_pseudoTrueOrder_ae_eventually`,
  `Papers.arxiv_2604_07998.scloveBic_selectedOrder_eq_pseudoTrueOrder_ae_eventually`,
  `Papers.arxiv_2604_07998.powerLog_selectedOrder_eq_pseudoTrueOrder_ae_eventually`,
  `Papers.arxiv_2604_07998.tendsto_bic_selectedOrder_ae`,
  `Papers.arxiv_2604_07998.tendsto_dense_bic_selectedOrder_ae`,
  `Papers.arxiv_2604_07998.tendsto_separable_selectedOrder_ae`,
  `Papers.arxiv_2604_07998.not_penaltyConditions_aicPenalty_of_exists_exactOverfit`,
  `Papers.arxiv_2604_07998.not_penaltyConditions_hqPenalty_of_exists_exactOverfit`:
  Corollary `cor:separable`, Section 3.3 admissible penalties, and AIC/Hannan–Quinn failure.

## Source correspondence

- Section 2.3: `selectedModels_add_common_penalty`, `selectedModel_add_common_penalty`,
  `selectedOrder_add_common_penalty`.
- Section 3 (`thm:main`), Appendix A.3.1: `selectedModel_mem_minimalOptimalModelSet_ae_eventually`,
  `selectedOrder_eq_pseudoTrueOrder_ae_eventually`, `tendsto_selectedOrder_ae`.
- Section 3.1 (`cor:bic`, `rem:Kstarstar`), Appendix A.3.2: `minComplexity`,
  `minComplexityOptimalSet`, `OrderSeparatingComplexity`, `penaltyConditions_bicPenalty`,
  `bic_selectedOrder_eq_pseudoTrueOrder_ae_eventually`, `tendsto_bic_selectedOrder_ae`,
  `bic_selectedModel_mem_minComplexityOptimalSet_ae_eventually`,
  `bic_selectedModel_eq_of_minComplexityOptimalSet_eq_singleton`.
- Section 3.2 (`cor:dense`, `cor:sparse`): `denseFactorModels`, `denseComplexity_pos`,
  `denseComplexity_succ_sub`, `strictMonoOn_denseComplexity`,
  `orderSeparatingComplexity_denseFactorModels`,
  `dense_bic_selectedOrder_eq_pseudoTrueOrder_ae_eventually`, `tendsto_dense_bic_selectedOrder_ae`,
  `rawSupportComplexity_pos`, `sparse_bic_consistency`.
- Section 3.3 (`subsec:penalties`, `cor:separable`) & Section 4.5:
  `penaltyConditions_separable`, `separable_selectedOrder_eq_pseudoTrueOrder_ae_eventually`,
  `tendsto_separable_selectedOrder_ae`, `caic_selectedOrder_eq_pseudoTrueOrder_ae_eventually`,
  `hbic_selectedOrder_eq_pseudoTrueOrder_ae_eventually`,
  `scloveBic_selectedOrder_eq_pseudoTrueOrder_ae_eventually`,
  `powerLog_selectedOrder_eq_pseudoTrueOrder_ae_eventually`,
  `not_penaltyConditions_aicPenalty_of_exists_exactOverfit`,
  `not_penaltyConditions_hqPenalty_of_exists_exactOverfit`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set

namespace Papers.arxiv_2604_07998

/-! ### 1. Common-Penalty Invariance (Section 2.3) -/

section CommonPenaltyInvariance

variable {Ω : Type*} {p q_max m : ℕ} [NeZero m]

/-- Adding a model-independent offset `f n` (such as the unknown-mean BIC contribution
`(1 / 2) p log n`) to all model penalties leaves the maximizing model set unchanged. -/
theorem selectedModels_add_common_penalty
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (a : Fin m → ℕ → ℝ) (f : ℕ → ℝ)
    (n : ℕ) (ω : Ω) :
    selectedModels params models X (fun k n' ↦ a k n' + f n') n ω =
      selectedModels params models X a n ω := by
  ext k
  rw [mem_selectedModels_iff, mem_selectedModels_iff]
  have hscore : ∀ j : Fin m,
      penalizedScore params models X (fun k' n' ↦ a k' n' + f n') j n ω =
        penalizedScore params models X a j n ω - f n := by
    intro j
    rw [penalizedScore_def, penalizedScore_def]
    ring
  simp_rw [hscore]
  have hsup :
      Finset.univ.sup' Finset.univ_nonempty
          (fun j ↦ penalizedScore params models X a j n ω - f n) =
        Finset.univ.sup' Finset.univ_nonempty
          (fun j ↦ penalizedScore params models X a j n ω) - f n := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
      have hj := Finset.le_sup' (fun i ↦ penalizedScore params models X a i n ω) (Finset.mem_univ j)
      linarith
    · obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun j ↦ penalizedScore params models X a j n ω)
      have hj₀' := Finset.le_sup'
        (fun j ↦ penalizedScore params models X a j n ω - f n) (Finset.mem_univ j₀)
      linarith
  rw [hsup]
  constructor <;> intro h <;> linarith

/-- Adding a model-independent offset `f n` leaves the selected model index `K̂_n` unchanged. -/
theorem selectedModel_add_common_penalty
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (a : Fin m → ℕ → ℝ) (f : ℕ → ℝ)
    (n : ℕ) (ω : Ω) :
    selectedModel params models X (fun k n' ↦ a k n' + f n') n ω =
      selectedModel params models X a n ω := by
  have h1 := selectedModel_mem_selectedModels params models X (fun k n' ↦ a k n' + f n') n ω
  have h2 := selectedModel_mem_selectedModels params models X a n ω
  rw [selectedModels_add_common_penalty] at h1
  refine le_antisymm ?_ ?_
  · exact selectedModel_le_of_mem_selectedModels params models X (fun k n' ↦ a k n' + f n') n ω
      ((selectedModels_add_common_penalty params models X a f n ω).symm ▸ h2)
  · exact selectedModel_le_of_mem_selectedModels params models X a n ω h1

/-- Adding a model-independent offset `f n` leaves the selected factor order `q̂_n` unchanged. -/
theorem selectedOrder_add_common_penalty
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (a : Fin m → ℕ → ℝ) (f : ℕ → ℝ)
    (n : ℕ) (ω : Ω) :
    selectedOrder params models X (fun k n' ↦ a k n' + f n') n ω =
      selectedOrder params models X a n ω := by
  rw [selectedOrder_def, selectedOrder_def, selectedModel_add_common_penalty]

end CommonPenaltyInvariance

/-! ### 2. Main Strong Consistency Theorem (`thm:main`, Appendix A.3.1) -/

section MainConsistency

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p q_max m : ℕ} [NeZero m]
  [MeasurableSpace (EuclideanSpace ℝ (Fin p))]
  [OpensMeasurableSpace (EuclideanSpace ℝ (Fin p))]

private lemma optimalBenchmark_sub_minOptimalPenalty_le_selectedScore
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {μ₀ : EuclideanSpace ℝ (Fin p)}
    {S₀ : Matrix (Fin p) (Fin p) ℝ}
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    {Gstar : Set (Matrix (Fin p) (Fin p) ℝ)}
    (hass : MisspecAssumptions P X μ₀ S₀ params models Gstar)
    (a : Fin m → ℕ → ℝ) (n : ℕ) (ω : Ω) :
    optimalBenchmark X Gstar n ω - minOptimalPenalty params models S₀ a n ≤
      penalizedScore params models X a (selectedModel params models X a n ω) n ω := by
  obtain ⟨j₀, hj₀_mem, hj₀_eq⟩ :=
    exists_mem_minimalOptimalModelSet_eq_minOptimalPenalty params models S₀ a n
  have hj₀_opt : j₀ ∈ optimalModelSet params models S₀ :=
    (mem_minimalOptimalModelSet_iff.mp hj₀_mem).1
  have hG_sub : Gstar ⊆ covClass params (models j₀) := by
    intro S hS
    have hmem : S ∈ pseudoTrueSet params models S₀ j₀ := (hass.commonSet_eq j₀ hj₀_opt).symm ▸ hS
    exact (mem_pseudoTrueSet_iff.mp hmem).1
  have hU_le : optimalBenchmark X Gstar n ω ≤ maxProfiledLogLik params models X j₀ n ω :=
    optimalBenchmark_le_maxProfiledLogLik params models X hass.commonSet_nonempty hG_sub n ω
  have hsel := mem_selectedModels_iff.mp
    (selectedModel_mem_selectedModels params models X a n ω)
  have hle_sup : penalizedScore params models X a j₀ n ω ≤
      penalizedScore params models X a (selectedModel params models X a n ω) n ω := by
    rw [hsel]
    exact Finset.le_sup' (fun j ↦ penalizedScore params models X a j n ω) (Finset.mem_univ j₀)
  rw [penalizedScore_def] at hle_sup
  rw [← hj₀_eq]
  linarith

omit [MeasurableSpace (EuclideanSpace ℝ (Fin p))]
  [OpensMeasurableSpace (EuclideanSpace ℝ (Fin p))] in
private lemma tendsto_minOptimalPenalty_div_nat
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    (S₀ : Matrix (Fin p) (Fin p) ℝ) {a : Fin m → ℕ → ℝ}
    (hsub : ∀ k : Fin m, Tendsto (fun n : ℕ ↦ a k n / (n : ℝ)) atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦ minOptimalPenalty params models S₀ a n / (n : ℝ)) atTop (nhds 0) := by
  classical
  obtain ⟨j_fix, hj_fix⟩ := minimalOptimalModelSet_nonempty params models S₀
  let K₀_fin : Finset (Fin m) :=
    Finset.univ.filter (fun j ↦ j ∈ minimalOptimalModelSet params models S₀)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hall : ∀ j ∈ K₀_fin, ∀ᶠ n in Filter.atTop, |a j n / (n : ℝ)| < ε := by
    intro j _
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hsub j) ε hε
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 := hN n hn
    rw [Real.dist_eq, sub_zero] at h1
    exact h1
  have hev_all : ∀ᶠ n in Filter.atTop, ∀ j ∈ K₀_fin, |a j n / (n : ℝ)| < ε :=
    Filter.eventually_all_finset K₀_fin |>.mpr hall
  rw [Filter.eventually_atTop] at hev_all
  obtain ⟨N₀, hN₀⟩ := hev_all
  refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
  obtain ⟨j_min, hj_min_mem, hj_min_eq⟩ :=
    exists_mem_minimalOptimalModelSet_eq_minOptimalPenalty params models S₀ a n
  have hj_min_fin : j_min ∈ K₀_fin := Finset.mem_filter.mpr ⟨Finset.mem_univ j_min, hj_min_mem⟩
  rw [Real.dist_eq, sub_zero, ← hj_min_eq]
  exact hN₀ n (le_trans (le_max_left N₀ 1) hn) j_min hj_min_fin

private lemma suboptimal_penalizedScore_ae_eventually_lt
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {μ₀ : EuclideanSpace ℝ (Fin p)}
    {S₀ : Matrix (Fin p) (Fin p) ℝ}
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    {Gstar : Set (Matrix (Fin p) (Fin p) ℝ)}
    (hass : MisspecAssumptions P X μ₀ S₀ params models Gstar)
    {a : Fin m → ℕ → ℝ} (hpen : PenaltyConditions params models S₀ a)
    {k : Fin m} (hk : k ∉ optimalModelSet params models S₀) :
    ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
      penalizedScore params models X a k n ω <
        optimalBenchmark X Gstar n ω - minOptimalPenalty params models S₀ a n := by
  have hgap_pos : 0 < maxPseudoTrueValue params models S₀ - pseudoTrueValue params models S₀ k :=
    sub_pos.mpr (pseudoTrueValue_lt_maxPseudoTrueValue_of_not_mem params models S₀ hk)
  let δ : ℝ := (maxPseudoTrueValue params models S₀ - pseudoTrueValue params models S₀ k) / 2
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < maxPseudoTrueValue params models S₀ - pseudoTrueValue params models S₀ k := by
    dsimp only [δ]; linarith
  have hdiff_tendsto :
      Tendsto (fun n : ℕ ↦ (a k n - minOptimalPenalty params models S₀ a n) / (n : ℝ))
        atTop (nhds 0) := by
    have h1 := (hpen.sublinear k).sub
      (tendsto_minOptimalPenalty_div_nat params models S₀ hpen.sublinear)
    have hfun : (fun n : ℕ ↦ (a k n - minOptimalPenalty params models S₀ a n) / (n : ℝ)) =
        fun n : ℕ ↦ a k n / (n : ℝ) - minOptimalPenalty params models S₀ a n / (n : ℝ) := by
      ext n; ring
    rw [hfun, show (0 : ℝ) = 0 - 0 by ring]
    exact h1
  have hev_pen : ∀ᶠ n in Filter.atTop,
      -(δ / 2) < (a k n - minOptimalPenalty params models S₀ a n) / (n : ℝ) := by
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hdiff_tendsto (δ / 2) (by positivity)
    rw [Filter.eventually_atTop]
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have h2 := hN₀ n hn
    rw [Real.dist_eq, sub_zero, abs_lt] at h2
    exact h2.1
  filter_upwards [suboptimal_sub_optimalBenchmark_ae_eventually_le params models hass hk hδ_lt]
    with ω hlik
  filter_upwards [hlik, hev_pen, eventually_ge_atTop 1] with n hlik_n hpen_n hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hpen_mul : -(δ / 2) * (n : ℝ) < a k n - minOptimalPenalty params models S₀ a n := by
    have hmul := mul_lt_mul_of_pos_left hpen_n hn_pos
    have hcancel : (n : ℝ) * ((a k n - minOptimalPenalty params models S₀ a n) / (n : ℝ)) =
        a k n - minOptimalPenalty params models S₀ a n := by
      field_simp [hn_pos.ne']
    linarith
  have hδn_pos : 0 < δ * (n : ℝ) := mul_pos hδ_pos hn_pos
  rw [penalizedScore_def]
  linarith

private lemma exactoverfit_penalizedScore_ae_eventually_lt
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {μ₀ : EuclideanSpace ℝ (Fin p)}
    {S₀ : Matrix (Fin p) (Fin p) ℝ}
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    {Gstar : Set (Matrix (Fin p) (Fin p) ℝ)}
    (hass : MisspecAssumptions P X μ₀ S₀ params models Gstar)
    {a : Fin m → ℕ → ℝ} (hpen : PenaltyConditions params models S₀ a)
    {k : Fin m} (hk_opt : k ∈ optimalModelSet params models S₀)
    (hk_not_min : k ∉ minimalOptimalModelSet params models S₀) :
    ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
      penalizedScore params models X a k n ω <
        optimalBenchmark X Gstar n ω - minOptimalPenalty params models S₀ a n := by
  have hq_le : pseudoTrueOrder params models S₀ ≤ (models k).q :=
    pseudoTrueOrder_le_of_mem_optimalModelSet params models S₀ hk_opt
  have hq_ne : (models k).q ≠ pseudoTrueOrder params models S₀ := by
    intro heq
    exact hk_not_min (mem_minimalOptimalModelSet_iff.mpr ⟨hk_opt, heq⟩)
  have hq_lt : pseudoTrueOrder params models S₀ < (models k).q := lt_of_le_of_ne hq_le hq_ne.symm
  obtain ⟨Ck, hCk_pos, hae_over⟩ :=
    maxProfiledLogLik_sub_optimalBenchmark_ae_eventually_le_log_log params models hass hk_opt
  have hgap_atTop := hpen.gapTendstoAtTop k hk_opt hq_lt
  have hdom_zero := hpen.logLogDominated k hk_opt hq_lt
  have hev_gap : ∀ᶠ n in Filter.atTop, 0 < a k n - minOptimalPenalty params models S₀ a n :=
    hgap_atTop.eventually (Filter.eventually_gt_atTop 0)
  have hev_dom : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log (Real.log (n : ℝ)) / (a k n - minOptimalPenalty params models S₀ a n) <
        1 / (2 * Ck) :=
    hdom_zero.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hae_over] with ω hover
  filter_upwards [hover, hev_gap, hev_dom] with n hover_n hgap_n hdom_n
  have hll_lt : Ck * Real.log (Real.log (n : ℝ)) <
      (1 / 2) * (a k n - minOptimalPenalty params models S₀ a n) := by
    have hmul := (div_lt_iff₀ hgap_n).mp hdom_n
    have hmul' := mul_lt_mul_of_pos_left hmul hCk_pos
    have hcancel : Ck * ((1 / (2 * Ck)) * (a k n - minOptimalPenalty params models S₀ a n)) =
        (1 / 2) * (a k n - minOptimalPenalty params models S₀ a n) := by
      field_simp [hCk_pos.ne']
    linarith
  rw [penalizedScore_def]
  linarith [hover_n.2]

/-- **Theorem `thm:main` (model-class selection)**: under Assumption `ass:miss` and penalty
conditions `(P1)`–`(P3)`, almost surely `K̂_n ∈ K_0` for all sufficiently large `n`. -/
theorem selectedModel_mem_minimalOptimalModelSet_ae_eventually
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {μ₀ : EuclideanSpace ℝ (Fin p)}
    {S₀ : Matrix (Fin p) (Fin p) ℝ}
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    {Gstar : Set (Matrix (Fin p) (Fin p) ℝ)}
    (hass : MisspecAssumptions P X μ₀ S₀ params models Gstar)
    {a : Fin m → ℕ → ℝ} (hpen : PenaltyConditions params models S₀ a) :
    ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
      selectedModel params models X a n ω ∈ minimalOptimalModelSet params models S₀ := by
  have : IsProbabilityMeasure P := hass.isProb
  have houtside : ∀ k : Fin m, ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
      k ∉ minimalOptimalModelSet params models S₀ →
        penalizedScore params models X a k n ω <
          optimalBenchmark X Gstar n ω - minOptimalPenalty params models S₀ a n := by
    intro k
    by_cases hk_min : k ∈ minimalOptimalModelSet params models S₀
    · exact ae_of_all _ fun _ ↦ Eventually.of_forall fun _ hnot ↦ False.elim (hnot hk_min)
    · by_cases hk_opt : k ∈ optimalModelSet params models S₀
      · filter_upwards [exactoverfit_penalizedScore_ae_eventually_lt
            params models hass hpen hk_opt hk_min] with ω hω
        filter_upwards [hω] with n hn _
        exact hn
      · filter_upwards [suboptimal_penalizedScore_ae_eventually_lt
            params models hass hpen hk_opt] with ω hω
        filter_upwards [hω] with n hn _
        exact hn
  filter_upwards [ae_all_iff.mpr houtside] with ω hω
  rw [← eventually_all] at hω
  filter_upwards [hω] with n hn
  by_contra hnot_min
  have hlt := hn (selectedModel params models X a n ω) hnot_min
  have hge := optimalBenchmark_sub_minOptimalPenalty_le_selectedScore params models hass a n ω
  linarith

/-- **Theorem `thm:main` (eventual equality of selected order)**: under Assumption `ass:miss` and
penalty conditions `(P1)`–`(P3)`, almost surely `q̂_n = q_*` for all sufficiently large `n`. -/
theorem selectedOrder_eq_pseudoTrueOrder_ae_eventually
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {μ₀ : EuclideanSpace ℝ (Fin p)}
    {S₀ : Matrix (Fin p) (Fin p) ℝ}
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    {Gstar : Set (Matrix (Fin p) (Fin p) ℝ)}
    (hass : MisspecAssumptions P X μ₀ S₀ params models Gstar)
    {a : Fin m → ℕ → ℝ} (hpen : PenaltyConditions params models S₀ a) :
    ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
      selectedOrder params models X a n ω = pseudoTrueOrder params models S₀ := by
  filter_upwards [selectedModel_mem_minimalOptimalModelSet_ae_eventually params models hass hpen]
    with ω hω
  filter_upwards [hω] with n hn
  rw [selectedOrder_def]
  exact (mem_minimalOptimalModelSet_iff.mp hn).2

/-- **Theorem `thm:main` (strong order consistency)**: under Assumption `ass:miss` and penalty
conditions `(P1)`–`(P3)`, `q̂_n → q_*` almost surely as `n → ∞`. -/
theorem tendsto_selectedOrder_ae
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {μ₀ : EuclideanSpace ℝ (Fin p)}
    {S₀ : Matrix (Fin p) (Fin p) ℝ}
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    {Gstar : Set (Matrix (Fin p) (Fin p) ℝ)}
    (hass : MisspecAssumptions P X μ₀ S₀ params models Gstar)
    {a : Fin m → ℕ → ℝ} (hpen : PenaltyConditions params models S₀ a) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ selectedOrder params models X a n ω)
      atTop (nhds (pseudoTrueOrder params models S₀)) := by
  filter_upwards [selectedOrder_eq_pseudoTrueOrder_ae_eventually params models hass hpen] with ω hω
  exact tendsto_const_nhds.congr' (hω.mono fun _ h ↦ h.symm)

end MainConsistency

/-! ### 3. Separable Penalties and BIC Consistency (`cor:bic`, `rem:Kstarstar`, `cor:separable`) -/

section BicAndSeparable

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p q_max m : ℕ} [NeZero m]

/-- Minimal complexity score `d_* = min_{k ∈ K_0} d_k` among minimal-order optimal models. -/
noncomputable def minComplexity
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    (S₀ : Matrix (Fin p) (Fin p) ℝ) (d : Fin m → ℝ) : ℝ := by
  classical
  have hne : (Finset.univ.filter
      (fun k ↦ k ∈ minimalOptimalModelSet params models S₀)).Nonempty := by
    obtain ⟨k, hk⟩ := minimalOptimalModelSet_nonempty params models S₀
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  exact (Finset.univ.filter (fun k ↦ k ∈ minimalOptimalModelSet params models S₀)).inf' hne d

/-- Minimal-complexity optimal model class `K_{**} = {k ∈ K_0 : d_k = d_*}` from Remark
`rem:Kstarstar`. -/
def minComplexityOptimalSet
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    (S₀ : Matrix (Fin p) (Fin p) ℝ) (d : Fin m → ℝ) : Set (Fin m) :=
  {k ∈ minimalOptimalModelSet params models S₀ | d k = minComplexity params models S₀ d}

@[simp]
lemma mem_minComplexityOptimalSet_iff
    {params : FactorClassParams} {models : Fin m → FactorModelSpec p q_max}
    {S₀ : Matrix (Fin p) (Fin p) ℝ} {d : Fin m → ℝ} {k : Fin m} :
    k ∈ minComplexityOptimalSet params models S₀ d ↔
      k ∈ minimalOptimalModelSet params models S₀ ∧
        d k = minComplexity params models S₀ d := by
  unfold minComplexityOptimalSet
  rfl

lemma minComplexity_le_of_mem
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    (S₀ : Matrix (Fin p) (Fin p) ℝ) (d : Fin m → ℝ) {k : Fin m}
    (hk : k ∈ minimalOptimalModelSet params models S₀) :
    minComplexity params models S₀ d ≤ d k := by
  classical
  unfold minComplexity
  exact Finset.inf'_le d (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)

lemma exists_mem_minimalOptimalModelSet_eq_minComplexity
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    (S₀ : Matrix (Fin p) (Fin p) ℝ) (d : Fin m → ℝ) :
    ∃ k ∈ minimalOptimalModelSet params models S₀,
      d k = minComplexity params models S₀ d := by
  classical
  have hne : (Finset.univ.filter
      (fun k ↦ k ∈ minimalOptimalModelSet params models S₀)).Nonempty := by
    obtain ⟨k, hk⟩ := minimalOptimalModelSet_nonempty params models S₀
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  obtain ⟨k, hk, hmin⟩ := Finset.exists_mem_eq_inf' hne d
  rw [Finset.mem_filter] at hk
  refine ⟨k, hk.2, ?_⟩
  simpa [minComplexity] using hmin.symm

lemma minComplexityOptimalSet_nonempty
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    (S₀ : Matrix (Fin p) (Fin p) ℝ) (d : Fin m → ℝ) :
    (minComplexityOptimalSet params models S₀ d).Nonempty := by
  obtain ⟨k, hk, hmin⟩ := exists_mem_minimalOptimalModelSet_eq_minComplexity params models S₀ d
  exact ⟨k, mem_minComplexityOptimalSet_iff.mpr ⟨hk, hmin⟩⟩

/-- Order-separation of a complexity assignment `d : Fin m → ℝ` at the pseudo-true order `q_*`:
every exact overfit `k ∈ K_*` with `q_* < q_k` satisfies `d_* < d_k`. -/
def OrderSeparatingComplexity
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    (S₀ : Matrix (Fin p) (Fin p) ℝ) (d : Fin m → ℝ) : Prop :=
  ∀ k ∈ optimalModelSet params models S₀,
    pseudoTrueOrder params models S₀ < (models k).q →
      minComplexity params models S₀ d < d k

/-- **Corollary `cor:separable` (verification of `(P1)`–`(P3)`)**: if `a_{k,n} = b_n c_k` where
`c_k > 0`, `(b_n)` satisfies `SeparablePenaltyRates`, and `c` is order-separating at `q_*`, then
`PenaltyConditions` holds. -/
theorem penaltyConditions_separable
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    (S₀ : Matrix (Fin p) (Fin p) ℝ) {b : ℕ → ℝ} {c : Fin m → ℝ}
    (hb : SeparablePenaltyRates b) (hc_pos : ∀ k : Fin m, 0 < c k)
    (hsep : OrderSeparatingComplexity params models S₀ c) :
    PenaltyConditions params models S₀ (fun k n ↦ b n * c k) := by
  have hmin_eq : ∀ᶠ n in Filter.atTop,
      minOptimalPenalty params models S₀ (fun k n' ↦ b n' * c k) n =
        b n * minComplexity params models S₀ c := by
    have hev_b : ∀ᶠ n in Filter.atTop, 0 < b n :=
      hb.tendstoAtTop.eventually (Filter.eventually_gt_atTop 0)
    filter_upwards [hev_b] with n hbn
    refine le_antisymm ?_ ?_
    · obtain ⟨j, hj, hcj⟩ := exists_mem_minimalOptimalModelSet_eq_minComplexity params models S₀ c
      calc
        minOptimalPenalty params models S₀ (fun k n' ↦ b n' * c k) n
            ≤ b n * c j := minOptimalPenalty_le_of_mem params models S₀ _ n hj
        _ = b n * minComplexity params models S₀ c := by rw [hcj]
    · obtain ⟨j, hj, hminj⟩ :=
        exists_mem_minimalOptimalModelSet_eq_minOptimalPenalty params models S₀
          (fun k n' ↦ b n' * c k) n
      rw [← hminj]
      exact mul_le_mul_of_nonneg_left (minComplexity_le_of_mem params models S₀ c hj) hbn.le
  refine
    { sublinear := fun k ↦ ?_
      gapTendstoAtTop := fun k hk hq ↦ ?_
      logLogDominated := fun k hk hq ↦ ?_ }
  · have hev_b : ∀ᶠ n in Filter.atTop, 0 < b n :=
      hb.tendstoAtTop.eventually (Filter.eventually_gt_atTop 0)
    have h1 := hb.sublinear.mul_const (c k)
    rw [zero_mul] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · filter_upwards [hev_b] with n hbn
      exact div_nonneg (mul_nonneg hbn.le (hc_pos k).le) (Nat.cast_nonneg n)
    · filter_upwards with n
      exact le_of_eq (by ring)
  · have hgap_pos : 0 < c k - minComplexity params models S₀ c :=
      sub_pos.mpr (hsep k hk hq)
    have h1 := hb.tendstoAtTop.atTop_mul_const hgap_pos
    refine h1.congr' ?_
    filter_upwards [hmin_eq] with n hn
    rw [hn]
    ring
  · have hgap_pos : 0 < c k - minComplexity params models S₀ c :=
      sub_pos.mpr (hsep k hk hq)
    have h1 := hb.logLogDominated.div_const (c k - minComplexity params models S₀ c)
    have h0 : 0 / (c k - minComplexity params models S₀ c) = 0 := zero_div _
    rw [h0] at h1
    refine h1.congr' ?_
    filter_upwards [hmin_eq] with n hn
    rw [hn, show b n * c k - b n * minComplexity params models S₀ c =
        b n * (c k - minComplexity params models S₀ c) by ring, div_div]

/-- **Corollary `cor:separable`**: under Assumption `ass:miss`, any separable penalty system
`a_{k,n} = b_n c_k` with positive order-separating scores `c_k` and `SeparablePenaltyRates b`
achieves strong consistency `q̂_n → q_*` almost surely. -/
theorem separable_selectedOrder_eq_pseudoTrueOrder_ae_eventually
    [MeasurableSpace (EuclideanSpace ℝ (Fin p))]
    [OpensMeasurableSpace (EuclideanSpace ℝ (Fin p))]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {μ₀ : EuclideanSpace ℝ (Fin p)}
    {S₀ : Matrix (Fin p) (Fin p) ℝ}
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    {Gstar : Set (Matrix (Fin p) (Fin p) ℝ)}
    (hass : MisspecAssumptions P X μ₀ S₀ params models Gstar)
    {b : ℕ → ℝ} {c : Fin m → ℝ}
    (hb : SeparablePenaltyRates b) (hc_pos : ∀ k : Fin m, 0 < c k)
    (hsep : OrderSeparatingComplexity params models S₀ c) :
    ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
      selectedOrder params models X (fun k n' ↦ b n' * c k) n ω =
        pseudoTrueOrder params models S₀ :=
  selectedOrder_eq_pseudoTrueOrder_ae_eventually params models hass
    (penaltyConditions_separable params models S₀ hb hc_pos hsep)

private lemma tendsto_log_log_div_log_nat :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (nhds 0) := by
  have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simp only [pow_one, one_mul, add_zero] at h1
  exact h1.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma separablePenaltyRates_half_log :
    SeparablePenaltyRates (fun n : ℕ ↦ (1 / 2) * Real.log (n : ℝ)) := by
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_div_n : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simp only [pow_one, one_mul, add_zero] at h1
    exact h1.comp tendsto_natCast_atTop_atTop
  refine
    { tendstoAtTop := hlog_atTop.const_mul_atTop (by positivity)
      sublinear := ?_
      logLogDominated := ?_ }
  · have hfun : (fun n : ℕ ↦ (1 / 2) * Real.log (n : ℝ) / (n : ℝ)) =
        fun n : ℕ ↦ (1 / 2) * (Real.log (n : ℝ) / (n : ℝ)) := by ext n; ring
    rw [hfun, show (0 : ℝ) = (1 / 2) * 0 by ring]
    exact hlog_div_n.const_mul (1 / 2)
  · have hfun : (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / ((1 / 2) * Real.log (n : ℝ))) =
        fun n : ℕ ↦ 2 * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) := by ext n; ring
    rw [hfun, show (0 : ℝ) = 2 * 0 by ring]
    exact tendsto_log_log_div_log_nat.const_mul 2

/-- **Corollary `cor:bic` (verification of `(P1)`–`(P3)` for BIC)**: for any positive
order-separating complexity assignment `d : Fin m → ℝ`, `bicPenalty d` satisfies
`PenaltyConditions`. -/
theorem penaltyConditions_bicPenalty
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    (S₀ : Matrix (Fin p) (Fin p) ℝ) {d : Fin m → ℝ}
    (hd_pos : ∀ k : Fin m, 0 < d k)
    (hsep : OrderSeparatingComplexity params models S₀ d) :
    PenaltyConditions params models S₀ (bicPenalty d) := by
  have heq : bicPenalty d = fun (k : Fin m) (n : ℕ) ↦ ((1 / 2) * Real.log (n : ℝ)) * d k := by
    ext k n
    rw [bicPenalty_def]
    ring
  rw [heq]
  exact penaltyConditions_separable params models S₀ separablePenaltyRates_half_log hd_pos hsep

/-- **Corollary `cor:bic`**: under Assumption `ass:miss` and an order-separating positive
complexity assignment `d`, the BIC-selected factor order equals `q_*` eventually almost surely. -/
theorem bic_selectedOrder_eq_pseudoTrueOrder_ae_eventually
    [MeasurableSpace (EuclideanSpace ℝ (Fin p))]
    [OpensMeasurableSpace (EuclideanSpace ℝ (Fin p))]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {μ₀ : EuclideanSpace ℝ (Fin p)}
    {S₀ : Matrix (Fin p) (Fin p) ℝ}
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    {Gstar : Set (Matrix (Fin p) (Fin p) ℝ)}
    (hass : MisspecAssumptions P X μ₀ S₀ params models Gstar)
    {d : Fin m → ℝ} (hd_pos : ∀ k : Fin m, 0 < d k)
    (hsep : OrderSeparatingComplexity params models S₀ d) :
    ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
      selectedOrder params models X (bicPenalty d) n ω =
        pseudoTrueOrder params models S₀ :=
  selectedOrder_eq_pseudoTrueOrder_ae_eventually params models hass
    (penaltyConditions_bicPenalty params models S₀ hd_pos hsep)

/-- **Remark `rem:Kstarstar` (model-index selection in `K_{**}`)**: under Assumption `ass:miss`
and an order-separating positive complexity assignment `d`, the BIC-selected model index
`K̂_n^{BIC}` eventually belongs almost surely to `K_{**} = {k ∈ K_0 : d_k = d_*}`. -/
theorem bic_selectedModel_mem_minComplexityOptimalSet_ae_eventually
    [MeasurableSpace (EuclideanSpace ℝ (Fin p))]
    [OpensMeasurableSpace (EuclideanSpace ℝ (Fin p))]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {μ₀ : EuclideanSpace ℝ (Fin p)}
    {S₀ : Matrix (Fin p) (Fin p) ℝ}
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    {Gstar : Set (Matrix (Fin p) (Fin p) ℝ)}
    (hass : MisspecAssumptions P X μ₀ S₀ params models Gstar)
    {d : Fin m → ℝ} (hd_pos : ∀ k : Fin m, 0 < d k)
    (hsep : OrderSeparatingComplexity params models S₀ d) :
    ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
      selectedModel params models X (bicPenalty d) n ω ∈
        minComplexityOptimalSet params models S₀ d := by
  have : IsProbabilityMeasure P := hass.isProb
  have hpen := penaltyConditions_bicPenalty params models S₀ hd_pos hsep
  have hae_K₀ := selectedModel_mem_minimalOptimalModelSet_ae_eventually params models hass hpen
  have hnot_Kstarstar : ∀ k : Fin m, ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
      k ∈ minimalOptimalModelSet params models S₀ →
        k ∉ minComplexityOptimalSet params models S₀ d →
          penalizedScore params models X (bicPenalty d) k n ω <
            optimalBenchmark X Gstar n ω -
              minOptimalPenalty params models S₀ (bicPenalty d) n := by
    intro k
    by_cases hk_K₀ : k ∈ minimalOptimalModelSet params models S₀
    · by_cases hk_Kss : k ∈ minComplexityOptimalSet params models S₀ d
      · exact ae_of_all _ fun _ ↦ Eventually.of_forall fun _ _ hnot ↦ False.elim (hnot hk_Kss)
      · have hk_opt : k ∈ optimalModelSet params models S₀ :=
          (mem_minimalOptimalModelSet_iff.mp hk_K₀).1
        have hd_le : minComplexity params models S₀ d ≤ d k :=
          minComplexity_le_of_mem params models S₀ d hk_K₀
        have hd_ne : d k ≠ minComplexity params models S₀ d := fun heq ↦
          hk_Kss (mem_minComplexityOptimalSet_iff.mpr ⟨hk_K₀, heq⟩)
        have hd_lt : minComplexity params models S₀ d < d k := lt_of_le_of_ne hd_le hd_ne.symm
        obtain ⟨Ck, hCk_pos, hae_over⟩ :=
          maxProfiledLogLik_sub_optimalBenchmark_ae_eventually_le_log_log
            params models hass hk_opt
        have hgap_pos : 0 < d k - minComplexity params models S₀ d := sub_pos.mpr hd_lt
        have hev_log : ∀ᶠ n : ℕ in Filter.atTop, 0 < Real.log (n : ℝ) :=
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
            (Filter.eventually_gt_atTop 0)
        have hev_dom : ∀ᶠ n : ℕ in Filter.atTop,
            Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) <
              (d k - minComplexity params models S₀ d) / (4 * Ck) :=
          tendsto_log_log_div_log_nat.eventually (gt_mem_nhds (by positivity))
        filter_upwards [hae_over] with ω hover
        filter_upwards [hover, hev_log, hev_dom] with n hover_n hlog_n hdom_n _ _
        obtain ⟨j₀, hj₀, hdj₀⟩ :=
          exists_mem_minimalOptimalModelSet_eq_minComplexity params models S₀ d
        have hmin_le : minOptimalPenalty params models S₀ (bicPenalty d) n ≤
            (1 / 2) * minComplexity params models S₀ d * Real.log (n : ℝ) := by
          calc
            minOptimalPenalty params models S₀ (bicPenalty d) n
                ≤ bicPenalty d j₀ n :=
                  minOptimalPenalty_le_of_mem params models S₀ (bicPenalty d) n hj₀
            _ = (1 / 2) * minComplexity params models S₀ d * Real.log (n : ℝ) := by
                  rw [bicPenalty_def, hdj₀]
        have hll_lt : Ck * Real.log (Real.log (n : ℝ)) <
            (1 / 2) * (d k - minComplexity params models S₀ d) * Real.log (n : ℝ) := by
          have h1 := (div_lt_iff₀ hlog_n).mp hdom_n
          have h2 := mul_lt_mul_of_pos_left h1 hCk_pos
          have hcancel : Ck * (((d k - minComplexity params models S₀ d) / (4 * Ck)) *
              Real.log (n : ℝ)) =
              (1 / 4) * (d k - minComplexity params models S₀ d) * Real.log (n : ℝ) := by
            field_simp [hCk_pos.ne']
          have hpos_term : 0 < (1 / 4) * (d k - minComplexity params models S₀ d) *
              Real.log (n : ℝ) := by positivity
          linarith
        rw [penalizedScore_def, bicPenalty_def]
        linarith [hover_n.2]
    · exact ae_of_all _ fun _ ↦ Eventually.of_forall fun _ hnot ↦ False.elim (hk_K₀ hnot)
  filter_upwards [hae_K₀, ae_all_iff.mpr hnot_Kstarstar] with ω hK₀ hnot
  rw [← eventually_all] at hnot
  filter_upwards [hK₀, hnot] with n hn_K₀ hn_not
  by_contra hnot_Kss
  have hlt := hn_not (selectedModel params models X (bicPenalty d) n ω) hn_K₀ hnot_Kss
  have hge := optimalBenchmark_sub_minOptimalPenalty_le_selectedScore
    params models hass (bicPenalty d) n ω
  linarith

/-- **Remark `rem:Kstarstar` (unique model-index consistency when `K_{**} = {k_*}`)**: if the
minimal-complexity optimal set is a singleton `{k_*}`, then `K̂_n^{BIC} = k_*` eventually
almost surely. -/
theorem bic_selectedModel_eq_of_minComplexityOptimalSet_eq_singleton
    [MeasurableSpace (EuclideanSpace ℝ (Fin p))]
    [OpensMeasurableSpace (EuclideanSpace ℝ (Fin p))]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {μ₀ : EuclideanSpace ℝ (Fin p)}
    {S₀ : Matrix (Fin p) (Fin p) ℝ}
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    {Gstar : Set (Matrix (Fin p) (Fin p) ℝ)}
    (hass : MisspecAssumptions P X μ₀ S₀ params models Gstar)
    {d : Fin m → ℝ} (hd_pos : ∀ k : Fin m, 0 < d k)
    (hsep : OrderSeparatingComplexity params models S₀ d)
    {kstar : Fin m} (hsing : minComplexityOptimalSet params models S₀ d = {kstar}) :
    ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
      selectedModel params models X (bicPenalty d) n ω = kstar := by
  filter_upwards [bic_selectedModel_mem_minComplexityOptimalSet_ae_eventually
      params models hass hd_pos hsep] with ω hω
  filter_upwards [hω] with n hn
  rw [hsing, Set.mem_singleton_iff] at hn
  exact hn

end BicAndSeparable

/-! ### 4. Dense and Sparse Structured Factor Families (`cor:dense`, `cor:sparse`) -/

section DenseAndSparse

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p q_max : ℕ}

/-- Dense exploratory factor-analysis family of orders `q = 0, 1, …, q_max` with full
support `Set.univ` and fixed error-covariance structure `τ ∈ {diag, sph}`. -/
def denseFactorModels (p q_max : ℕ) (τ : ErrorCovType) :
    Fin (q_max + 1) → FactorModelSpec p q_max :=
  fun k ↦
    { q := k.val
      hq := Nat.lt_succ_iff.mp k.isLt
      support := Set.univ
      errType := τ }

@[simp]
theorem denseFactorModels_q (p q_max : ℕ) (τ : ErrorCovType) (k : Fin (q_max + 1)) :
    (denseFactorModels p q_max τ k).q = k.val := by rfl

@[simp]
theorem denseFactorModels_errType (p q_max : ℕ) (τ : ErrorCovType) (k : Fin (q_max + 1)) :
    (denseFactorModels p q_max τ k).errType = τ := by rfl

/-- Conventional dense exploratory complexity weight `d_{q,full,τ}` is strictly positive whenever
`1 ≤ p` and `q ≤ p - 1`. -/
theorem denseComplexity_pos {p q : ℕ} (hp : 1 ≤ p) (hq : q ≤ p - 1) (τ : ErrorCovType) :
    0 < denseComplexity p q τ := by
  have h1 : q * (q - 1) ≤ 2 * (p * q) := by
    have hq_le_p : q ≤ p := by omega
    have hsub_le : q - 1 ≤ p := by omega
    nlinarith
  have hdiv : ((q * (q - 1) : ℕ) : ℝ) / 2 ≤ (p * q : ℝ) := by
    have hcast : ((q * (q - 1) : ℕ) : ℝ) ≤ 2 * (p * q : ℝ) := by exact_mod_cast h1
    linarith
  cases τ with
  | diag =>
    rw [denseComplexity_diag]
    have hp_pos : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  | sph =>
    rw [denseComplexity_sph]
    linarith

/-- Adjacent-order complexity gap `d_{q+1,full,τ} - d_{q,full,τ} = p - q`. -/
theorem denseComplexity_succ_sub (p q : ℕ) (τ : ErrorCovType) :
    denseComplexity p (q + 1) τ - denseComplexity p q τ = (p : ℝ) - (q : ℝ) := by
  have hnat : (q + 1) * q = q * (q - 1) + 2 * q := by
    cases q with
    | zero => simp
    | succ q' =>
      simp only [Nat.add_sub_cancel]
      ring
  have hcast : (((q + 1) * q : ℕ) : ℝ) = ((q * (q - 1) : ℕ) : ℝ) + 2 * (q : ℝ) := by
    exact_mod_cast hnat
  cases τ with
  | diag =>
    rw [denseComplexity_diag, denseComplexity_diag]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    linarith
  | sph =>
    rw [denseComplexity_sph, denseComplexity_sph]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    linarith

/-- On `{0, …, p - 1}`, the dense exploratory complexity weight `q ↦ denseComplexity p q τ` is
strictly increasing. -/
theorem strictMonoOn_denseComplexity (p : ℕ) (τ : ErrorCovType) :
    StrictMonoOn (fun q : ℕ ↦ denseComplexity p q τ) (Set.Iic (p - 1)) := by
  intro a ha b hb hab
  rw [Set.mem_Iic] at ha hb
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab
  induction k with
  | zero =>
    have hlt : (a : ℝ) < (p : ℝ) := by exact_mod_cast (show a < p by omega)
    have hstep := denseComplexity_succ_sub p a τ
    linarith
  | succ k ih =>
    have hmid_le : a + k + 1 ≤ p - 1 := by omega
    have h1 := ih hmid_le (by omega)
    have hlt : ((a + k + 1 : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast (show a + k + 1 < p by omega)
    have hstep := denseComplexity_succ_sub p (a + k + 1) τ
    have heq : a + (k + 1) + 1 = (a + k + 1) + 1 := by omega
    rw [heq]
    linarith

/-- For a dense exploratory family with `q_max ≤ p - 1` and fixed error-covariance type `τ`, the
conventional complexity weights are automatically order-separating at `q_*`. -/
theorem orderSeparatingComplexity_denseFactorModels
    (params : FactorClassParams) {p q_max : ℕ} (hq_max : q_max ≤ p - 1)
    (τ : ErrorCovType) (S₀ : Matrix (Fin p) (Fin p) ℝ) :
    OrderSeparatingComplexity params (denseFactorModels p q_max τ) S₀
      (fun k ↦ denseComplexity p (denseFactorModels p q_max τ k).q τ) := by
  intro k _ hq
  obtain ⟨j₀, hj₀, hmin⟩ := exists_mem_minimalOptimalModelSet_eq_minComplexity
    params (denseFactorModels p q_max τ) S₀
    (fun k' ↦ denseComplexity p (denseFactorModels p q_max τ k').q τ)
  have hqj₀ : (denseFactorModels p q_max τ j₀).q =
      pseudoTrueOrder params (denseFactorModels p q_max τ) S₀ :=
    (mem_minimalOptimalModelSet_iff.mp hj₀).2
  have hq_lt : (denseFactorModels p q_max τ j₀).q <
      (denseFactorModels p q_max τ k).q := hqj₀.symm ▸ hq
  have hj₀_mem : (denseFactorModels p q_max τ j₀).q ∈ Set.Iic (p - 1) :=
    Set.mem_Iic.mpr ((denseFactorModels p q_max τ j₀).hq.trans hq_max)
  have hk_mem : (denseFactorModels p q_max τ k).q ∈ Set.Iic (p - 1) :=
    Set.mem_Iic.mpr ((denseFactorModels p q_max τ k).hq.trans hq_max)
  rw [← hmin]
  exact strictMonoOn_denseComplexity p τ hj₀_mem hk_mem hq_lt

/-- **Corollary `cor:dense`**: for a dense exploratory family of orders `q = 0, …, q_max ≤ p - 1`
with fixed error-covariance type `τ ∈ {diag, sph}` and conventional complexity weights
`denseComplexity p q τ`, Assumption `ass:miss` implies `q̂_n^{BIC} = q_*` eventually almost
surely. -/
theorem dense_bic_selectedOrder_eq_pseudoTrueOrder_ae_eventually
    [MeasurableSpace (EuclideanSpace ℝ (Fin p))]
    [OpensMeasurableSpace (EuclideanSpace ℝ (Fin p))]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {μ₀ : EuclideanSpace ℝ (Fin p)}
    {S₀ : Matrix (Fin p) (Fin p) ℝ}
    (params : FactorClassParams) (hp : 1 ≤ p) {q_max : ℕ} (hq_max : q_max ≤ p - 1)
    (τ : ErrorCovType)
    {Gstar : Set (Matrix (Fin p) (Fin p) ℝ)}
    (hass : MisspecAssumptions P X μ₀ S₀ params (denseFactorModels p q_max τ) Gstar) :
    ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
      selectedOrder params (denseFactorModels p q_max τ) X
        (bicPenalty (fun k ↦ denseComplexity p (denseFactorModels p q_max τ k).q τ)) n ω =
        pseudoTrueOrder params (denseFactorModels p q_max τ) S₀ := by
  have hd_pos : ∀ k : Fin (q_max + 1),
      0 < denseComplexity p (denseFactorModels p q_max τ k).q τ := fun k ↦
    denseComplexity_pos hp ((denseFactorModels p q_max τ k).hq.trans hq_max) τ
  exact bic_selectedOrder_eq_pseudoTrueOrder_ae_eventually params
    (denseFactorModels p q_max τ) hass hd_pos
    (orderSeparatingComplexity_denseFactorModels params hq_max τ S₀)

/-- Raw support-count complexity `rawSupportComplexity p supportCard τ` is strictly positive
whenever `1 ≤ p` or `1 ≤ supportCard`. -/
theorem rawSupportComplexity_pos {p supportCard : ℕ} (hp : 1 ≤ p ∨ 1 ≤ supportCard)
    (τ : ErrorCovType) :
    0 < rawSupportComplexity p supportCard τ := by
  cases τ with
  | diag =>
    rw [rawSupportComplexity_diag]
    rcases hp with hp1 | hs1
    · have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp1
      have hs_nn : (0 : ℝ) ≤ (supportCard : ℝ) := Nat.cast_nonneg _
      linarith
    · have hs_pos : (0 : ℝ) < (supportCard : ℝ) := Nat.cast_pos.mpr hs1
      have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg _
      linarith
  | sph =>
    rw [rawSupportComplexity_sph]
    have hs_nn : (0 : ℝ) ≤ (supportCard : ℝ) := Nat.cast_nonneg _
    linarith

/-- **Corollary `cor:sparse`**: for any finite family of sparse exploratory or confirmatory
factor-analysis covariance models and any positive order-separating complexity assignment `d`
(such as an identified-chart dimension count or a raw support count `rawSupportComplexity`),
Assumption `ass:miss` implies both `q̂_n^{BIC} = q_*` and `K̂_n^{BIC} ∈ K_{**}` eventually
almost surely. -/
theorem sparse_bic_consistency {m : ℕ} [NeZero m]
    [MeasurableSpace (EuclideanSpace ℝ (Fin p))]
    [OpensMeasurableSpace (EuclideanSpace ℝ (Fin p))]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {μ₀ : EuclideanSpace ℝ (Fin p)}
    {S₀ : Matrix (Fin p) (Fin p) ℝ}
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    {Gstar : Set (Matrix (Fin p) (Fin p) ℝ)}
    (hass : MisspecAssumptions P X μ₀ S₀ params models Gstar)
    {d : Fin m → ℝ} (hd_pos : ∀ k : Fin m, 0 < d k)
    (hsep : OrderSeparatingComplexity params models S₀ d) :
    (∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
      selectedOrder params models X (bicPenalty d) n ω = pseudoTrueOrder params models S₀) ∧
    (∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
      selectedModel params models X (bicPenalty d) n ω ∈
        minComplexityOptimalSet params models S₀ d) :=
  ⟨bic_selectedOrder_eq_pseudoTrueOrder_ae_eventually params models hass hd_pos hsep,
   bic_selectedModel_mem_minComplexityOptimalSet_ae_eventually params models hass hd_pos hsep⟩

end DenseAndSparse

/-! ### 5. Admissible BIC Modifications and Power-Logarithmic Penalties (Section 3.3) -/

section AdmissiblePenalties

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p q_max m : ℕ} [NeZero m]
  [MeasurableSpace (EuclideanSpace ℝ (Fin p))]
  [OpensMeasurableSpace (EuclideanSpace ℝ (Fin p))]

private lemma separablePenaltyRates_caic :
    SeparablePenaltyRates (fun n : ℕ ↦ (1 / 2) * (Real.log (n : ℝ) + 1)) := by
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_div_n : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simp only [pow_one, one_mul, add_zero] at h1
    exact h1.comp tendsto_natCast_atTop_atTop
  have hinv_n : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  refine
    { tendstoAtTop := (hlog_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by positivity)
      sublinear := ?_
      logLogDominated := ?_ }
  · have hfun : (fun n : ℕ ↦ (1 / 2) * (Real.log (n : ℝ) + 1) / (n : ℝ)) =
        fun n : ℕ ↦ (1 / 2) * (Real.log (n : ℝ) / (n : ℝ) + 1 / (n : ℝ)) := by ext n; ring
    rw [hfun, show (0 : ℝ) = (1 / 2) * (0 + 0) by ring]
    exact (hlog_div_n.add hinv_n).const_mul (1 / 2)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using tendsto_log_log_div_log_nat.const_mul 2) ?_ ?_
    · filter_upwards [eventually_ge_atTop 16] with n hn16
      have hexp1 : Real.exp 1 < (16 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hn16' : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
      have hlog1 : 1 < Real.log (n : ℝ) :=
        (Real.lt_log_iff_exp_lt (by positivity)).mpr (hexp1.trans_le hn16')
      have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlog1
      exact div_nonneg hll_pos.le (by positivity)
    · filter_upwards [eventually_ge_atTop 16] with n hn16
      have hexp1 : Real.exp 1 < (16 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hn16' : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
      have hlog1 : 1 < Real.log (n : ℝ) :=
        (Real.lt_log_iff_exp_lt (by positivity)).mpr (hexp1.trans_le hn16')
      have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlog1
      have hden_le : (1 / 2) * Real.log (n : ℝ) ≤ (1 / 2) * (Real.log (n : ℝ) + 1) := by linarith
      calc
        Real.log (Real.log (n : ℝ)) / ((1 / 2) * (Real.log (n : ℝ) + 1))
            ≤ Real.log (Real.log (n : ℝ)) / ((1 / 2) * Real.log (n : ℝ)) :=
              div_le_div_of_nonneg_left hll_pos.le (by positivity) hden_le
        _ = 2 * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) := by ring

private lemma separablePenaltyRates_log_div_const {c : ℝ} (hc : 0 < c) :
    SeparablePenaltyRates (fun n : ℕ ↦ (1 / 2) * Real.log ((n : ℝ) / c)) := by
  have hdiv_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) / c) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const hc
  have hlog_div_atTop : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) / c)) atTop atTop :=
    Real.tendsto_log_atTop.comp hdiv_atTop
  have hlog_div_n : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simp only [pow_one, one_mul, add_zero] at h1
    exact h1.comp tendsto_natCast_atTop_atTop
  have hconst_div_n : Tendsto (fun n : ℕ ↦ Real.log c / (n : ℝ)) atTop (nhds 0) := by
    have h1 := tendsto_one_div_atTop_nhds_zero_nat.const_mul (Real.log c)
    simpa [div_eq_mul_inv] using h1
  have hquot_one : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) / c) / Real.log (n : ℝ))
      atTop (nhds 1) := by
    have hlogc_div : Tendsto (fun n : ℕ ↦ Real.log c / Real.log (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have h1 : Tendsto (fun n : ℕ ↦ 1 - Real.log c / Real.log (n : ℝ)) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hlogc_div
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogn_ne : Real.log (n : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).ne'
    rw [Real.log_div hn_pos.ne' hc.ne']
    field_simp [hlogn_ne]
  refine
    { tendstoAtTop := hlog_div_atTop.const_mul_atTop (by positivity)
      sublinear := ?_
      logLogDominated := ?_ }
  · have hsub : Tendsto
        (fun n : ℕ ↦ (1 / 2) * (Real.log (n : ℝ) / (n : ℝ) - Real.log c / (n : ℝ)))
        atTop (nhds ((1 / 2) * (0 - 0))) := (hlog_div_n.sub hconst_div_n).const_mul (1 / 2)
    rw [sub_self, mul_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    rw [Real.log_div hn_pos.ne' hc.ne']
    ring
  · have hprod : Tendsto
        (fun n : ℕ ↦ 2 * ((Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) /
          (Real.log ((n : ℝ) / c) / Real.log (n : ℝ))))
        atTop (nhds (2 * (0 / 1))) :=
      (tendsto_log_log_div_log_nat.div hquot_one one_ne_zero).const_mul 2
    rw [zero_div, mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hlogn_ne : Real.log (n : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).ne'
    field_simp [hlogn_ne]

private lemma separablePenaltyRates_sclove :
    SeparablePenaltyRates (fun n : ℕ ↦ (1 / 2) * Real.log (((n : ℝ) + 2) / 24)) := by
  have hshift_atTop : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) / 24) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const (by norm_num)
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (((n : ℝ) + 2) / 24)) atTop atTop :=
    Real.tendsto_log_atTop.comp hshift_atTop
  have hlog_div_n : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simp only [pow_one, one_mul, add_zero] at h1
    exact h1.comp tendsto_natCast_atTop_atTop
  refine
    { tendstoAtTop := hlog_atTop.const_mul_atTop (by positivity)
      sublinear := ?_
      logLogDominated := ?_ }
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using hlog_div_n.const_mul (1 / 2)) ?_ ?_
    · filter_upwards [eventually_ge_atTop 48] with n hn48
      have hn48' : (48 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn48
      have harg : (1 : ℝ) ≤ ((n : ℝ) + 2) / 24 := by linarith
      exact div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg harg)) (Nat.cast_nonneg n)
    · filter_upwards [eventually_ge_atTop 48] with n hn48
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn48' : (48 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn48
      have harg_pos : 0 < ((n : ℝ) + 2) / 24 := by positivity
      have harg_le : ((n : ℝ) + 2) / 24 ≤ (n : ℝ) := by linarith
      have hlog_le : Real.log (((n : ℝ) + 2) / 24) ≤ Real.log (n : ℝ) :=
        Real.log_le_log harg_pos harg_le
      calc
        (1 / 2) * Real.log (((n : ℝ) + 2) / 24) / (n : ℝ)
            ≤ (1 / 2) * Real.log (n : ℝ) / (n : ℝ) := by gcongr
        _ = (1 / 2) * (Real.log (n : ℝ) / (n : ℝ)) := by ring
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using tendsto_log_log_div_log_nat.const_mul 4) ?_ ?_
    · filter_upwards [eventually_ge_atTop 48] with n hn48
      have hexp1 : Real.exp 1 < (48 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hn48' : (48 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn48
      have hlog1 : 1 < Real.log (n : ℝ) :=
        (Real.lt_log_iff_exp_lt (by positivity)).mpr (hexp1.trans_le hn48')
      have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlog1
      have harg : (2 : ℝ) ≤ ((n : ℝ) + 2) / 24 := by linarith
      have hlog_arg : 0 < Real.log (((n : ℝ) + 2) / 24) :=
        Real.log_pos (lt_of_lt_of_le one_lt_two harg)
      exact div_nonneg hll_pos.le (by positivity)
    · filter_upwards [eventually_ge_atTop 576] with n hn576
      have hexp1 : Real.exp 1 < (576 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hn576' : (576 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn576
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      have hlog1 : 1 < Real.log (n : ℝ) :=
        (Real.lt_log_iff_exp_lt (by positivity)).mpr (hexp1.trans_le hn576')
      have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlog1
      have hsqrt_le : Real.sqrt (n : ℝ) ≤ ((n : ℝ) + 2) / 24 := by
        have hsq : Real.sqrt (n : ℝ) ^ 2 ≤ (((n : ℝ) + 2) / 24) ^ 2 := by
          rw [Real.sq_sqrt hn_pos.le]
          nlinarith
        exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp hsq
      have hlog_half : (1 / 2) * Real.log (n : ℝ) ≤ Real.log (((n : ℝ) + 2) / 24) := by
        have h1 : Real.log (Real.sqrt (n : ℝ)) ≤ Real.log (((n : ℝ) + 2) / 24) :=
          Real.log_le_log (Real.sqrt_pos.mpr hn_pos) hsqrt_le
        rw [Real.log_sqrt hn_pos.le] at h1
        linarith
      calc
        Real.log (Real.log (n : ℝ)) / ((1 / 2) * Real.log (((n : ℝ) + 2) / 24))
            ≤ Real.log (Real.log (n : ℝ)) / ((1 / 4) * Real.log (n : ℝ)) :=
              div_le_div_of_nonneg_left hll_pos.le (by positivity) (by linarith)
        _ = 4 * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) := by ring

private lemma separablePenaltyRates_power_log {α : ℝ} (hα : 0 < α) :
    SeparablePenaltyRates (fun n : ℕ ↦ Real.log (n : ℝ) ^ α) := by
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα).comp hlog_atTop
  have hpow_div_n : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) ^ α / (n : ℝ)) atTop (nhds 0) := by
    let m : ℕ := ⌈α⌉₊ + 1
    have hm_ge : α ≤ (m : ℝ) :=
      (Nat.le_ceil α).trans (by exact_mod_cast Nat.le_succ ⌈α⌉₊)
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 m one_ne_zero
    simp only [one_mul, add_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h1.comp tendsto_natCast_atTop_atTop) ?_ ?_
    · filter_upwards [eventually_ge_atTop 3] with n hn3
      have hlog_pos : 0 < Real.log (n : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      exact div_nonneg (Real.rpow_nonneg hlog_pos.le α) (Nat.cast_nonneg n)
    · filter_upwards [eventually_ge_atTop 3] with n hn3
      have hexp1 : Real.exp 1 < (3 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hn3' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      have hlog1 : 1 ≤ Real.log (n : ℝ) :=
        ((Real.lt_log_iff_exp_lt (by positivity)).mpr (hexp1.trans_le hn3')).le
      have hpow_le : Real.log (n : ℝ) ^ α ≤ Real.log (n : ℝ) ^ m := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hlog1 hm_ge
      exact div_le_div_of_nonneg_right hpow_le (Nat.cast_nonneg n)
  have hll_div_pow :
      Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) ^ α)
        atTop (nhds 0) := by
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simp only [pow_one, one_mul, add_zero] at h1
    have hcomp : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ) ^ α) / Real.log (n : ℝ) ^ α)
        atTop (nhds 0) := h1.comp hpow_atTop
    have hdiv_α : Tendsto
        (fun n : ℕ ↦ (1 / α) * (Real.log (Real.log (n : ℝ) ^ α) / Real.log (n : ℝ) ^ α))
        atTop (nhds ((1 / α) * 0)) := hcomp.const_mul (1 / α)
    rw [mul_zero] at hdiv_α
    refine hdiv_α.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n hn3
    have hlog_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    rw [Real.log_rpow hlog_pos]
    field_simp [hα.ne']
  exact
    { tendstoAtTop := hpow_atTop
      sublinear := hpow_div_n
      logLogDominated := hll_div_pow }

/-- **Section 3.3 (Bozdogan's CAIC consistency)**: under Assumption `ass:miss` and an
order-separating positive complexity assignment `d`, CAIC (`a_{k,n} = (1 / 2) d_k (log n + 1)`)
achieves strong consistency `q̂_n → q_*` almost surely. -/
theorem caic_selectedOrder_eq_pseudoTrueOrder_ae_eventually
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {μ₀ : EuclideanSpace ℝ (Fin p)}
    {S₀ : Matrix (Fin p) (Fin p) ℝ}
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    {Gstar : Set (Matrix (Fin p) (Fin p) ℝ)}
    (hass : MisspecAssumptions P X μ₀ S₀ params models Gstar)
    {d : Fin m → ℝ} (hd_pos : ∀ k : Fin m, 0 < d k)
    (hsep : OrderSeparatingComplexity params models S₀ d) :
    ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
      selectedOrder params models X (caicPenalty d) n ω =
        pseudoTrueOrder params models S₀ := by
  have heq : caicPenalty d =
      fun (k : Fin m) (n : ℕ) ↦ ((1 / 2) * (Real.log (n : ℝ) + 1)) * d k := by
    ext k n; rw [caicPenalty_def]; ring
  rw [heq]
  exact separable_selectedOrder_eq_pseudoTrueOrder_ae_eventually
    params models hass separablePenaltyRates_caic hd_pos hsep

/-- **Section 3.3 (Haughton's HBIC consistency)**: under Assumption `ass:miss` and an
order-separating positive complexity assignment `d`, HBIC (`a_{k,n} = (1 / 2) d_k log(n / (2π))`)
achieves strong consistency `q̂_n → q_*` almost surely. -/
theorem hbic_selectedOrder_eq_pseudoTrueOrder_ae_eventually
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {μ₀ : EuclideanSpace ℝ (Fin p)}
    {S₀ : Matrix (Fin p) (Fin p) ℝ}
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    {Gstar : Set (Matrix (Fin p) (Fin p) ℝ)}
    (hass : MisspecAssumptions P X μ₀ S₀ params models Gstar)
    {d : Fin m → ℝ} (hd_pos : ∀ k : Fin m, 0 < d k)
    (hsep : OrderSeparatingComplexity params models S₀ d) :
    ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
      selectedOrder params models X (hbicPenalty d) n ω =
        pseudoTrueOrder params models S₀ := by
  have heq : hbicPenalty d =
      fun (k : Fin m) (n : ℕ) ↦ ((1 / 2) * Real.log ((n : ℝ) / (2 * Real.pi))) * d k := by
    ext k n; rw [hbicPenalty_def]; ring
  rw [heq]
  exact separable_selectedOrder_eq_pseudoTrueOrder_ae_eventually
    params models hass (separablePenaltyRates_log_div_const (by positivity)) hd_pos hsep

/-- **Section 3.3 (Sclove's sample-size adjusted BIC consistency)**: under Assumption `ass:miss`
and an order-separating positive complexity assignment `d`, Sclove's adjusted BIC
(`a_{k,n} = (1 / 2) d_k log((n + 2) / 24)`) achieves strong consistency `q̂_n → q_*` almost
surely. -/
theorem scloveBic_selectedOrder_eq_pseudoTrueOrder_ae_eventually
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {μ₀ : EuclideanSpace ℝ (Fin p)}
    {S₀ : Matrix (Fin p) (Fin p) ℝ}
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    {Gstar : Set (Matrix (Fin p) (Fin p) ℝ)}
    (hass : MisspecAssumptions P X μ₀ S₀ params models Gstar)
    {d : Fin m → ℝ} (hd_pos : ∀ k : Fin m, 0 < d k)
    (hsep : OrderSeparatingComplexity params models S₀ d) :
    ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
      selectedOrder params models X (scloveBicPenalty d) n ω =
        pseudoTrueOrder params models S₀ := by
  have heq : scloveBicPenalty d =
      fun (k : Fin m) (n : ℕ) ↦ ((1 / 2) * Real.log (((n : ℝ) + 2) / 24)) * d k := by
    ext k n; rw [scloveBicPenalty_def]; ring
  rw [heq]
  exact separable_selectedOrder_eq_pseudoTrueOrder_ae_eventually
    params models hass separablePenaltyRates_sclove hd_pos hsep

/-- **Section 3.3 (power-logarithmic penalty consistency)**: under Assumption `ass:miss` and an
order-separating positive complexity assignment `d`, any power-logarithmic penalty
`a_{k,n} = d_k (log n)^α` with `α > 0` achieves strong consistency `q̂_n → q_*` almost
surely. -/
theorem powerLog_selectedOrder_eq_pseudoTrueOrder_ae_eventually
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {μ₀ : EuclideanSpace ℝ (Fin p)}
    {S₀ : Matrix (Fin p) (Fin p) ℝ}
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    {Gstar : Set (Matrix (Fin p) (Fin p) ℝ)}
    (hass : MisspecAssumptions P X μ₀ S₀ params models Gstar)
    {d : Fin m → ℝ} (hd_pos : ∀ k : Fin m, 0 < d k)
    (hsep : OrderSeparatingComplexity params models S₀ d)
    {α : ℝ} (hα : 0 < α) :
    ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
      selectedOrder params models X (powerLogPenalty d α) n ω =
        pseudoTrueOrder params models S₀ := by
  have heq : powerLogPenalty d α = fun (k : Fin m) (n : ℕ) ↦ (Real.log (n : ℝ) ^ α) * d k := by
    ext k n; rw [powerLogPenalty_def]; ring
  rw [heq]
  exact separable_selectedOrder_eq_pseudoTrueOrder_ae_eventually
    params models hass (separablePenaltyRates_power_log hα) hd_pos hsep

/-- **Corollary `cor:bic` (`Tendsto` form)**: `q̂_n^{BIC} → q_*` almost surely. -/
theorem tendsto_bic_selectedOrder_ae
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {μ₀ : EuclideanSpace ℝ (Fin p)}
    {S₀ : Matrix (Fin p) (Fin p) ℝ}
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    {Gstar : Set (Matrix (Fin p) (Fin p) ℝ)}
    (hass : MisspecAssumptions P X μ₀ S₀ params models Gstar)
    {d : Fin m → ℝ} (hd_pos : ∀ k : Fin m, 0 < d k)
    (hsep : OrderSeparatingComplexity params models S₀ d) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ selectedOrder params models X (bicPenalty d) n ω)
      atTop (nhds (pseudoTrueOrder params models S₀)) :=
  tendsto_selectedOrder_ae params models hass
    (penaltyConditions_bicPenalty params models S₀ hd_pos hsep)

/-- **Corollary `cor:dense` (`Tendsto` form)**: `q̂_n → q_*` almost surely for dense families. -/
theorem tendsto_dense_bic_selectedOrder_ae
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {μ₀ : EuclideanSpace ℝ (Fin p)}
    {S₀ : Matrix (Fin p) (Fin p) ℝ}
    (params : FactorClassParams) (hp : 1 ≤ p) {q_max : ℕ} (hq_max : q_max ≤ p - 1)
    (τ : ErrorCovType)
    {Gstar : Set (Matrix (Fin p) (Fin p) ℝ)}
    (hass : MisspecAssumptions P X μ₀ S₀ params (denseFactorModels p q_max τ) Gstar) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ selectedOrder params (denseFactorModels p q_max τ) X
        (bicPenalty (fun k ↦ denseComplexity p (denseFactorModels p q_max τ k).q τ)) n ω)
      atTop (nhds (pseudoTrueOrder params (denseFactorModels p q_max τ) S₀)) := by
  filter_upwards [dense_bic_selectedOrder_eq_pseudoTrueOrder_ae_eventually
      params hp hq_max τ hass] with ω hω
  exact tendsto_const_nhds.congr' (hω.mono fun _ h ↦ h.symm)

/-- **Corollary `cor:separable` (`Tendsto` form)**: `q̂_n → q_*` almost surely for separable
penalties. -/
theorem tendsto_separable_selectedOrder_ae
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {μ₀ : EuclideanSpace ℝ (Fin p)}
    {S₀ : Matrix (Fin p) (Fin p) ℝ}
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    {Gstar : Set (Matrix (Fin p) (Fin p) ℝ)}
    (hass : MisspecAssumptions P X μ₀ S₀ params models Gstar)
    {b : ℕ → ℝ} {c : Fin m → ℝ}
    (hb : SeparablePenaltyRates b) (hc_pos : ∀ k : Fin m, 0 < c k)
    (hsep : OrderSeparatingComplexity params models S₀ c) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ selectedOrder params models X (fun k n' ↦ b n' * c k) n ω)
      atTop (nhds (pseudoTrueOrder params models S₀)) :=
  tendsto_selectedOrder_ae params models hass
    (penaltyConditions_separable params models S₀ hb hc_pos hsep)

omit [MeasurableSpace (EuclideanSpace ℝ (Fin p))]
  [OpensMeasurableSpace (EuclideanSpace ℝ (Fin p))] in
/-- **Sections 3.3 and 4.5 (AIC fails `(P2)` and `(P3)`)**: whenever there exists an exact
overfit `k ∈ K_*` with `q_* < q_k` and `d_* < d_k`, the constant AIC penalty `a_{k,n} = d_k`
does not satisfy `PenaltyConditions` (its gap `d_k - d_*` is constant in `n`). -/
theorem not_penaltyConditions_aicPenalty_of_exists_exactOverfit
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    (S₀ : Matrix (Fin p) (Fin p) ℝ) (d : Fin m → ℝ)
    (hex : ∃ k ∈ optimalModelSet params models S₀,
      pseudoTrueOrder params models S₀ < (models k).q ∧
      minComplexity params models S₀ d < d k) :
    ¬ PenaltyConditions params models S₀ (aicPenalty d) := by
  intro hpen
  obtain ⟨k, hk, hq, hd⟩ := hex
  have hmin_eq : ∀ n : ℕ,
      minOptimalPenalty params models S₀ (aicPenalty d) n = minComplexity params models S₀ d := by
    intro n
    refine le_antisymm ?_ ?_
    · obtain ⟨j, hj, hdj⟩ := exists_mem_minimalOptimalModelSet_eq_minComplexity params models S₀ d
      calc
        minOptimalPenalty params models S₀ (aicPenalty d) n
            ≤ aicPenalty d j n := minOptimalPenalty_le_of_mem params models S₀ _ n hj
        _ = minComplexity params models S₀ d := by rw [aicPenalty_def, hdj]
    · obtain ⟨j, hj, hminj⟩ :=
        exists_mem_minimalOptimalModelSet_eq_minOptimalPenalty params models S₀ (aicPenalty d) n
      rw [← hminj, aicPenalty_def]
      exact minComplexity_le_of_mem params models S₀ d hj
  have hgap_const : ∀ n : ℕ,
      aicPenalty d k n - minOptimalPenalty params models S₀ (aicPenalty d) n =
        d k - minComplexity params models S₀ d := fun n ↦ by
    rw [aicPenalty_def, hmin_eq n]
  have hev := (hpen.gapTendstoAtTop k hk hq).eventually
    (Filter.eventually_gt_atTop (d k - minComplexity params models S₀ d))
  obtain ⟨n, hn⟩ := hev.exists
  rw [hgap_const n] at hn
  exact lt_irrefl _ hn

omit [MeasurableSpace (EuclideanSpace ℝ (Fin p))]
  [OpensMeasurableSpace (EuclideanSpace ℝ (Fin p))] in
/-- **Section 3.3 (Hannan–Quinn boundary failure of `(P3)`)**: whenever there exists an exact
overfit `k ∈ K_*` with `q_* < q_k` and `d_* < d_k`, the Hannan–Quinn-type penalty
`a_{k,n} = d_k log(log n)` violates `(P3)` because `log(log n) / (a_{k,n} - a_n^*) =
1 / (d_k - d_*) ≠ 0` for all `n ≥ 16`. -/
theorem not_penaltyConditions_hqPenalty_of_exists_exactOverfit
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    (S₀ : Matrix (Fin p) (Fin p) ℝ) (d : Fin m → ℝ)
    (hex : ∃ k ∈ optimalModelSet params models S₀,
      pseudoTrueOrder params models S₀ < (models k).q ∧
      minComplexity params models S₀ d < d k) :
    ¬ PenaltyConditions params models S₀ (hqPenalty d) := by
  intro hpen
  obtain ⟨k, hk, hq, hd⟩ := hex
  have hd_pos : 0 < d k - minComplexity params models S₀ d := sub_pos.mpr hd
  have hdom := hpen.logLogDominated k hk hq
  have hev_lt := hdom.eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * (d k - minComplexity params models S₀ d)) by positivity))
  obtain ⟨n, hn_lt, hn16⟩ := (hev_lt.and (eventually_ge_atTop 16)).exists
  have hexp1 : Real.exp 1 < (16 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hn16' : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
  have hlog1 : 1 < Real.log (n : ℝ) :=
    (Real.lt_log_iff_exp_lt (by positivity)).mpr (hexp1.trans_le hn16')
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlog1
  have hmin_eq : minOptimalPenalty params models S₀ (hqPenalty d) n =
      minComplexity params models S₀ d * Real.log (Real.log (n : ℝ)) := by
    refine le_antisymm ?_ ?_
    · obtain ⟨j, hj, hdj⟩ := exists_mem_minimalOptimalModelSet_eq_minComplexity params models S₀ d
      calc
        minOptimalPenalty params models S₀ (hqPenalty d) n
            ≤ hqPenalty d j n := minOptimalPenalty_le_of_mem params models S₀ _ n hj
        _ = minComplexity params models S₀ d * Real.log (Real.log (n : ℝ)) := by
              rw [hqPenalty_def, hdj]
    · obtain ⟨j, hj, hminj⟩ :=
        exists_mem_minimalOptimalModelSet_eq_minOptimalPenalty params models S₀ (hqPenalty d) n
      rw [← hminj, hqPenalty_def]
      exact mul_le_mul_of_nonneg_right (minComplexity_le_of_mem params models S₀ d hj) hll_pos.le
  have hquot :
      Real.log (Real.log (n : ℝ)) /
        (hqPenalty d k n - minOptimalPenalty params models S₀ (hqPenalty d) n) =
      1 / (d k - minComplexity params models S₀ d) := by
    rw [hqPenalty_def, hmin_eq, ← sub_mul]
    field_simp [hll_pos.ne', hd_pos.ne']
  rw [hquot] at hn_lt
  have hhalf_lt : 1 / (d k - minComplexity params models S₀ d) <
      1 / (2 * (d k - minComplexity params models S₀ d)) := hn_lt
  have hmul := (div_lt_div_iff₀ hd_pos (by positivity)).mp hhalf_lt
  linarith

end AdmissiblePenalties

end Papers.arxiv_2604_07998
