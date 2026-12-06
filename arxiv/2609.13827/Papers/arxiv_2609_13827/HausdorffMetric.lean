module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad ja'afari kalvan, Ehsan Shahoseini,
   "One-Point Metrizable Coarsenings: Gauges and Local Metric Preservation", arXiv:2609.13827,
   https://arxiv.org/abs/2609.13827v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13827.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Hausdorff Gauge Metrics, Local Metric Preservation, and Metric Quotients

This module constructs one-point localized metrizable coarsenings via Hausdorff's gauge metric
`p_g(x, y) = min (dist x y) (g x + g y)`, establishes existence of strict localized metrizable
coarsenings that preserve a given compatible metric locally away from the distinguished point
and satisfy prescribed distance bounds on a countably infinite closed discrete sequence, proves
pointwise maximality among all metrics satisfying those bounds, and realizes both the sequence
construction and general gauge metrics as classical Hausdorff--Ishiki metric quotients.

## Main declarations

* `Papers.arxiv_2609_13827.hausdorffGaugeDist`,
  `Papers.arxiv_2609_13827.hausdorffGaugeMetric`: the gauge metric `p_g(x, y) = min (d(x, y))
  (g(x) + g(y))` induced by a `1`-Lipschitz nonnegative gauge `g` with `g ⁻¹' {0} = {a}`.
* `Papers.arxiv_2609_13827.hausdorffGaugeMetric_ball_eq`,
  `Papers.arxiv_2609_13827.hausdorffGaugeMetric_dist_eq_on_ball`: common open balls
  `Metric.ball x (g x / 2)` for `x ≠ a` on which `p_g` coincides with `d`.
* `Papers.arxiv_2609_13827.hausdorffGaugeMetric_isLocalized`,
  `Papers.arxiv_2609_13827.hausdorffGaugeMetric_isOpen_iff`,
  `Papers.arxiv_2609_13827.hausdorffGaugeMetric_completeSpace`: membership of `τ_{p_g}` in
  `ℒ^m_a(τ_d)`, characterization of `τ_{p_g}`-open sets, and completeness preservation.
* `Papers.arxiv_2609_13827.existenceInfFn`, `Papers.arxiv_2609_13827.existenceGauge`,
  `Papers.arxiv_2609_13827.existenceMetric`: explicit gauge and metric for a countably infinite
  closed discrete sequence `(x_n)` in `X \ {a}` and positive null sequence `(λ_n)`.
* `Papers.arxiv_2609_13827.exists_strictLocalizedMetrizableCoarsening_local_isometry`: existence
  of a strict localized metrizable coarsening with local metric preservation away from `a`,
  prescribed bounds `p(a, x_n) ≤ λ_n`, and completeness preservation.
* `Papers.arxiv_2609_13827.existenceMetric_maximal`: pointwise maximality of `p` among all
  metrics `r ≤ d` satisfying `r(a, x_n) ≤ λ_n`.
* `Papers.arxiv_2609_13827.l1ProdMetricSpace`, `Papers.arxiv_2609_13827.CollapseQuotient`,
  `Papers.arxiv_2609_13827.hausdorffQuotientMetric`,
  `Papers.arxiv_2609_13827.quotientEmbedEquiv`: classical Hausdorff--Ishiki metric quotient
  realization on `X × [0, ∞)` collapsing `F = {(a, 0)} ∪ {(x_n, λ_n) : n ∈ ℕ}` (and the
  general gauge graph `F_g = {(y, g(y)) : y ∈ X}`).

## Source correspondence

* Formula (1.2) and Theorem 1.1 (Section 1 &
  Section 2):
  `Papers.arxiv_2609_13827.existenceInfFn`, `Papers.arxiv_2609_13827.existenceGauge`,
  `Papers.arxiv_2609_13827.existenceMetric`,
  `Papers.arxiv_2609_13827.existenceMetric_spec`,
  `Papers.arxiv_2609_13827.exists_strictLocalizedMetrizableCoarsening_local_isometry`.
* Lemma 2.2, Equations (2.1), (2.2), and (2.3) (Section 2):
  `Papers.arxiv_2609_13827.hausdorffGaugeDist`,
  `Papers.arxiv_2609_13827.hausdorffGaugeMetric`,
  `Papers.arxiv_2609_13827.hausdorffGaugeMetric_ball_eq`,
  `Papers.arxiv_2609_13827.hausdorffGaugeMetric_dist_eq_on_ball`,
  `Papers.arxiv_2609_13827.hausdorffGaugeMetric_isLocalized`,
  `Papers.arxiv_2609_13827.hausdorffGaugeMetric_isOpen_iff`,
  `Papers.arxiv_2609_13827.hausdorffGaugeMetric_completeSpace`.
* Proposition 2.3 (Section 2):
  `Papers.arxiv_2609_13827.existenceMetric_maximal`.
* Remark 2.4 (Section 2):
  `Papers.arxiv_2609_13827.l1ProdMetricSpace`,
  `Papers.arxiv_2609_13827.quotientCollapseSet`, `Papers.arxiv_2609_13827.quotientTotalSet`,
  `Papers.arxiv_2609_13827.CollapseQuotient`, `Papers.arxiv_2609_13827.hausdorffQuotientMetric`,
  `Papers.arxiv_2609_13827.quotientEmbedEquiv`,
  `Papers.arxiv_2609_13827.quotientEmbedEquiv_dist_eq`,
  `Papers.arxiv_2609_13827.infDist_gaugeGraph_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_13827

open Filter Set Topology TopologicalSpace

/-! ### Auxiliary metrizability and completeness helpers -/

private lemma metricSpace_metrizableSpace {X : Type*} (p : MetricSpace X) :
    @MetrizableSpace X p.toUniformSpace.toTopologicalSpace := by
  let := p
  infer_instance

private lemma metricSpace_completeSpace_of_cauchySeq {X : Type*} (p : MetricSpace X)
    (h : ∀ y : ℕ → X, @CauchySeq X ℕ p.toUniformSpace inferInstance y →
      ∃ z : X, Tendsto y atTop (@nhds X p.toUniformSpace.toTopologicalSpace z)) :
    @CompleteSpace X p.toUniformSpace := by
  let := p
  exact UniformSpace.complete_of_cauchySeq_tendsto h

/-! ### Gauge form of Hausdorff's construction -/

/-- The Hausdorff gauge distance `p_g(x, y) = min (dist x y) (g x + g y)` associated to a gauge
function `g : X → ℝ`. -/
@[expose, nolint defsWithUnderscore]
def hausdorffGaugeDist {X : Type*} [Dist X] (g : X → ℝ) (x y : X) : ℝ :=
  min (dist x y) (g x + g y)

/-- Function-level unfolding of `hausdorffGaugeDist`. -/
lemma hausdorffGaugeDist_def {X : Type*} [Dist X] (g : X → ℝ) :
    hausdorffGaugeDist g = fun x y ↦ min (dist x y) (g x + g y) :=
  rfl

/-- Pointwise evaluation of `hausdorffGaugeDist`. -/
@[simp, grind =]
theorem hausdorffGaugeDist_apply {X : Type*} [Dist X] (g : X → ℝ) (x y : X) :
    hausdorffGaugeDist g x y = min (dist x y) (g x + g y) :=
  rfl

private lemma gauge_apply_zero_pt {X : Type*} {a : X} {g : X → ℝ} (hg_zero : g ⁻¹' {0} = {a}) :
    g a = 0 := by
  have ha : a ∈ g ⁻¹' {0} := hg_zero.symm ▸ mem_singleton a
  simpa using ha

private lemma gauge_eq_zero_iff {X : Type*} {a : X} {g : X → ℝ} (hg_zero : g ⁻¹' {0} = {a})
    (x : X) : g x = 0 ↔ x = a := by
  have hx := Set.ext_iff.mp hg_zero x
  simpa using hx

private lemma gauge_pos_iff {X : Type*} {a : X} {g : X → ℝ} (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_zero : g ⁻¹' {0} = {a}) (x : X) : 0 < g x ↔ x ≠ a := by
  rw [ne_eq, ← gauge_eq_zero_iff hg_zero x]
  exact ⟨fun h ↦ h.ne', fun h ↦ lt_of_le_of_ne (hg_nonneg x) (Ne.symm h)⟩

private lemma gauge_abs_sub_le_dist {X : Type*} [PseudoMetricSpace X] {g : X → ℝ}
    (hg_lip : LipschitzWith 1 g) (x y : X) : |g x - g y| ≤ dist x y := by
  have h := hg_lip.dist_le_mul x y
  rw [NNReal.coe_one, one_mul, Real.dist_eq] at h
  exact h

private lemma gauge_sub_le_dist {X : Type*} [PseudoMetricSpace X] {g : X → ℝ}
    (hg_lip : LipschitzWith 1 g) (x y : X) : g x - g y ≤ dist x y :=
  (le_abs_self _).trans (gauge_abs_sub_le_dist hg_lip x y)

private lemma gauge_le_dist_center {X : Type*} [PseudoMetricSpace X] {a : X} {g : X → ℝ}
    (hg_lip : LipschitzWith 1 g) (hg_zero : g ⁻¹' {0} = {a}) (x : X) : g x ≤ dist a x := by
  have h := gauge_sub_le_dist hg_lip x a
  rw [gauge_apply_zero_pt hg_zero, sub_zero, dist_comm] at h
  exact h

/-- Triangle inequality for `hausdorffGaugeDist`. -/
theorem hausdorffGaugeDist_triangle {X : Type*} [PseudoMetricSpace X] {g : X → ℝ}
    (hg_lip : LipschitzWith 1 g) (hg_nonneg : ∀ x, 0 ≤ g x) (x y z : X) :
    hausdorffGaugeDist g x z ≤ hausdorffGaugeDist g x y + hausdorffGaugeDist g y z := by
  simp only [hausdorffGaugeDist_apply]
  have hxy : g x ≤ dist x y + g y := by linarith [gauge_sub_le_dist hg_lip x y]
  have hzy : g z ≤ g y + dist y z := by
    have := gauge_sub_le_dist hg_lip z y
    rw [dist_comm] at this
    linarith
  have hy : 0 ≤ g y := hg_nonneg y
  have htri : dist x z ≤ dist x y + dist y z := dist_triangle x y z
  rcases le_total (dist x y) (g x + g y) with h1 | h1 <;>
    rcases le_total (dist y z) (g y + g z) with h2 | h2
  · rw [min_eq_left h1, min_eq_left h2]
    exact (min_le_left _ _).trans htri
  · rw [min_eq_left h1, min_eq_right h2]
    exact (min_le_right _ _).trans (by linarith)
  · rw [min_eq_right h1, min_eq_left h2]
    exact (min_le_right _ _).trans (by linarith)
  · rw [min_eq_right h1, min_eq_right h2]
    exact (min_le_right _ _).trans (by linarith)

/-- The Hausdorff gauge metric `p_g(x, y) = min (dist x y) (g x + g y)` on `X` induced by a
`1`-Lipschitz nonnegative gauge `g : X → ℝ` vanishing precisely at `a`. -/
@[expose, instance_reducible, nolint defsWithUnderscore]
def hausdorffGaugeMetric {X : Type*} [MetricSpace X] {a : X} (g : X → ℝ)
    (hg_lip : LipschitzWith 1 g) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_zero : g ⁻¹' {0} = {a}) : MetricSpace X where
  dist := hausdorffGaugeDist g
  dist_self x := by
    simp only [hausdorffGaugeDist_apply, dist_self]
    exact min_eq_left (add_nonneg (hg_nonneg x) (hg_nonneg x))
  dist_comm x y := by
    simp only [hausdorffGaugeDist_apply, dist_comm, add_comm]
  dist_triangle x y z := hausdorffGaugeDist_triangle hg_lip hg_nonneg x y z
  eq_of_dist_eq_zero {x y} h := by
    simp only [hausdorffGaugeDist_apply, min_eq_iff] at h
    rcases h with ⟨hd, -⟩ | ⟨hg, -⟩
    · exact eq_of_dist_eq_zero hd
    · have hx : g x = 0 := by linarith [hg_nonneg x, hg_nonneg y]
      have hy : g y = 0 := by linarith [hg_nonneg x, hg_nonneg y]
      rw [gauge_eq_zero_iff hg_zero x] at hx
      rw [gauge_eq_zero_iff hg_zero y] at hy
      exact hx.trans hy.symm

/-- Distance formula for `hausdorffGaugeMetric`. -/
theorem hausdorffGaugeMetric_dist_eq {X : Type*} [MetricSpace X] {a : X} (g : X → ℝ)
    (hg_lip : LipschitzWith 1 g) (hg_nonneg : ∀ x, 0 ≤ g x) (hg_zero : g ⁻¹' {0} = {a})
    (x y : X) :
    @dist X (hausdorffGaugeMetric g hg_lip hg_nonneg hg_zero).toDist x y =
      min (dist x y) (g x + g y) :=
  rfl

/-- The Hausdorff gauge metric is pointwise bounded above by the original metric `d`. -/
theorem hausdorffGaugeMetric_dist_le {X : Type*} [MetricSpace X] {a : X} (g : X → ℝ)
    (hg_lip : LipschitzWith 1 g) (hg_nonneg : ∀ x, 0 ≤ g x) (hg_zero : g ⁻¹' {0} = {a})
    (x y : X) :
    @dist X (hausdorffGaugeMetric g hg_lip hg_nonneg hg_zero).toDist x y ≤ dist x y :=
  min_le_left _ _

/-- Distance from the distinguished point `a` in `hausdorffGaugeMetric` equals the gauge `g`. -/
theorem hausdorffGaugeMetric_dist_center {X : Type*} [MetricSpace X] {a : X} (g : X → ℝ)
    (hg_lip : LipschitzWith 1 g) (hg_nonneg : ∀ x, 0 ≤ g x) (hg_zero : g ⁻¹' {0} = {a})
    (x : X) :
    @dist X (hausdorffGaugeMetric g hg_lip hg_nonneg hg_zero).toDist a x = g x := by
  rw [hausdorffGaugeMetric_dist_eq, gauge_apply_zero_pt hg_zero, zero_add]
  exact min_eq_right (gauge_le_dist_center hg_lip hg_zero x)

/-- For every `x ≠ a`, the open ball `Metric.ball x (g x / 2)` coincides in `d` and in `p_g`. -/
theorem hausdorffGaugeMetric_ball_eq {X : Type*} [MetricSpace X] {a : X} (g : X → ℝ)
    (hg_lip : LipschitzWith 1 g) (hg_nonneg : ∀ x, 0 ≤ g x) (hg_zero : g ⁻¹' {0} = {a})
    {x : X} (hx : x ≠ a) :
    Metric.ball x (g x / 2) =
      @Metric.ball X (hausdorffGaugeMetric g hg_lip hg_nonneg hg_zero).toPseudoMetricSpace x
        (g x / 2) := by
  have hgx : 0 < g x := (gauge_pos_iff hg_nonneg hg_zero x).mpr hx
  ext y
  simp only [Metric.mem_ball, hausdorffGaugeMetric_dist_eq, min_lt_iff]
  refine ⟨fun h ↦ Or.inl h, fun h ↦ h.elim id fun hsum ↦ False.elim ?_⟩
  linarith [hg_nonneg y]

/-- For every `x ≠ a`, the common ball `Metric.ball x (g x / 2)` is open in both `τ_d` and
`τ_{p_g}`. -/
theorem hausdorffGaugeMetric_isOpen_ball {X : Type*} [MetricSpace X] {a : X} (g : X → ℝ)
    (hg_lip : LipschitzWith 1 g) (hg_nonneg : ∀ x, 0 ≤ g x) (hg_zero : g ⁻¹' {0} = {a})
    {x : X} (hx : x ≠ a) :
    IsOpen (Metric.ball x (g x / 2)) ∧
      IsOpen[(hausdorffGaugeMetric g hg_lip hg_nonneg hg_zero).toUniformSpace.toTopologicalSpace]
        (Metric.ball x (g x / 2)) := by
  refine ⟨Metric.isOpen_ball, ?_⟩
  rw [hausdorffGaugeMetric_ball_eq g hg_lip hg_nonneg hg_zero hx]
  exact @Metric.isOpen_ball X
    (hausdorffGaugeMetric g hg_lip hg_nonneg hg_zero).toPseudoMetricSpace x (g x / 2)

/-- On the common ball `Metric.ball x (g x / 2)` around any `x ≠ a`, the Hausdorff gauge metric
`p_g` coincides identically with the original metric `d`. -/
theorem hausdorffGaugeMetric_dist_eq_on_ball {X : Type*} [MetricSpace X] {a : X} (g : X → ℝ)
    (hg_lip : LipschitzWith 1 g) (hg_nonneg : ∀ x, 0 ≤ g x) (hg_zero : g ⁻¹' {0} = {a})
    {x : X} (_hx : x ≠ a) {y z : X} (hy : y ∈ Metric.ball x (g x / 2))
    (hz : z ∈ Metric.ball x (g x / 2)) :
    @dist X (hausdorffGaugeMetric g hg_lip hg_nonneg hg_zero).toDist y z = dist y z := by
  rw [Metric.mem_ball] at hy hz
  have hgy : g x / 2 < g y := by
    have h := gauge_sub_le_dist hg_lip x y
    rw [dist_comm] at h
    linarith
  have hgz : g x / 2 < g z := by
    have h := gauge_sub_le_dist hg_lip x z
    rw [dist_comm] at h
    linarith
  have hyz : dist y z < g x := by
    calc
      dist y z ≤ dist y x + dist x z := dist_triangle y x z
      _ = dist y x + dist z x := by rw [dist_comm x z]
      _ < g x / 2 + g x / 2 := add_lt_add hy hz
      _ = g x := add_halves (g x)
  rw [hausdorffGaugeMetric_dist_eq]
  exact min_eq_left (by linarith)

/-- The topology induced by `hausdorffGaugeMetric` is a one-point localized metrizable
coarsening of the ambient metric topology at `a`. -/
theorem hausdorffGaugeMetric_isLocalized {X : Type*} [m : MetricSpace X] {a : X} (g : X → ℝ)
    (hg_lip : LipschitzWith 1 g) (hg_nonneg : ∀ x, 0 ≤ g x) (hg_zero : g ⁻¹' {0} = {a}) :
    IsLocalizedMetrizableCoarsening inferInstance a
      (hausdorffGaugeMetric g hg_lip hg_nonneg hg_zero).toUniformSpace.toTopologicalSpace := by
  have hmet : @MetrizableSpace X
      (hausdorffGaugeMetric g hg_lip hg_nonneg hg_zero).toUniformSpace.toTopologicalSpace :=
    metricSpace_metrizableSpace (hausdorffGaugeMetric g hg_lip hg_nonneg hg_zero)
  have hle : m.toUniformSpace.toTopologicalSpace ≤
      (hausdorffGaugeMetric g hg_lip hg_nonneg hg_zero).toUniformSpace.toTopologicalSpace := by
    rw [← @continuous_id_iff_le X m.toUniformSpace.toTopologicalSpace
      (hausdorffGaugeMetric g hg_lip hg_nonneg hg_zero).toUniformSpace.toTopologicalSpace]
    rw [@Metric.continuous_iff X X m.toPseudoMetricSpace
      (hausdorffGaugeMetric g hg_lip hg_nonneg hg_zero).toPseudoMetricSpace]
    intro x ε hε
    refine ⟨ε, hε, fun y hy ↦ ?_⟩
    exact (hausdorffGaugeMetric_dist_le g hg_lip hg_nonneg hg_zero y x).trans_lt hy
  refine ⟨hmet, hle, le_antisymm ?_ (induced_mono (g := Subtype.val) hle)⟩
  rw [TopologicalSpace.le_def]
  rintro S ⟨U, hU, rfl⟩
  have hU_compl : IsOpen[(hausdorffGaugeMetric g hg_lip hg_nonneg hg_zero
      ).toUniformSpace.toTopologicalSpace] (U ∩ {a}ᶜ) := by
    rw [@Metric.isOpen_iff X
      (hausdorffGaugeMetric g hg_lip hg_nonneg hg_zero).toPseudoMetricSpace]
    rintro x ⟨hxU, hxa⟩
    rw [@Metric.isOpen_iff X m.toPseudoMetricSpace] at hU
    rcases hU x hxU with ⟨ε, hε, hball⟩
    have hgx : 0 < g x := (gauge_pos_iff hg_nonneg hg_zero x).mpr hxa
    refine ⟨min ε (g x / 2), lt_min hε (half_pos hgx), fun y hy ↦ ?_⟩
    rw [@Metric.mem_ball X
      (hausdorffGaugeMetric g hg_lip hg_nonneg hg_zero).toPseudoMetricSpace] at hy
    have hy_ball_half : y ∈ @Metric.ball X m.toPseudoMetricSpace x (g x / 2) := by
      rw [hausdorffGaugeMetric_ball_eq g hg_lip hg_nonneg hg_zero hxa,
        @Metric.mem_ball X
          (hausdorffGaugeMetric g hg_lip hg_nonneg hg_zero).toPseudoMetricSpace]
      exact hy.trans_le (min_le_right _ _)
    have hdist_yx : @dist X m.toDist y x < min ε (g x / 2) := by
      have heq := hausdorffGaugeMetric_dist_eq_on_ball g hg_lip hg_nonneg hg_zero hxa
        hy_ball_half (@Metric.mem_ball_self X m.toPseudoMetricSpace x _ (half_pos hgx))
      rwa [heq] at hy
    refine ⟨hball ((@Metric.mem_ball X m.toPseudoMetricSpace).mpr
      (hdist_yx.trans_le (min_le_left _ _))), fun hya ↦ ?_⟩
    rw [mem_singleton_iff] at hya
    have hga : g x - g a ≤ @dist X m.toDist x a := gauge_sub_le_dist hg_lip x a
    rw [gauge_apply_zero_pt hg_zero, sub_zero, @dist_comm X m.toPseudoMetricSpace x a, ← hya] at hga
    have := hdist_yx.trans_le (min_le_right _ _)
    linarith
  refine ⟨U ∩ {a}ᶜ, hU_compl, ?_⟩
  ext ⟨x, _⟩
  simp

/-- Characterization of open sets in the Hausdorff gauge metric topology `τ_{p_g}`: a set `U` is
`τ_{p_g}`-open if and only if it is `τ_d`-open and either `a ∉ U`, or `a ∈ U` and `U` contains
some sublevel set `{y | g y < ε}` with `ε > 0`. -/
theorem hausdorffGaugeMetric_isOpen_iff {X : Type*} [m : MetricSpace X] {a : X} (g : X → ℝ)
    (hg_lip : LipschitzWith 1 g) (hg_nonneg : ∀ x, 0 ≤ g x) (hg_zero : g ⁻¹' {0} = {a})
    (U : Set X) :
    IsOpen[(hausdorffGaugeMetric g hg_lip hg_nonneg hg_zero).toUniformSpace.toTopologicalSpace] U ↔
      IsOpen U ∧ (a ∉ U ∨ (a ∈ U ∧ ∃ ε > 0, {y | g y < ε} ⊆ U)) := by
  have hloc := hausdorffGaugeMetric_isLocalized g hg_lip hg_nonneg hg_zero
  constructor
  · intro hU
    refine ⟨hloc.isOpen_of_isOpen hU, ?_⟩
    by_cases ha : a ∈ U
    · right
      refine ⟨ha, ?_⟩
      rw [@Metric.isOpen_iff X
        (hausdorffGaugeMetric g hg_lip hg_nonneg hg_zero).toPseudoMetricSpace] at hU
      rcases hU a ha with ⟨ε, hε, hball⟩
      refine ⟨ε, hε, fun y hy ↦ hball ?_⟩
      rw [@Metric.mem_ball X
          (hausdorffGaugeMetric g hg_lip hg_nonneg hg_zero).toPseudoMetricSpace,
        @dist_comm X (hausdorffGaugeMetric g hg_lip hg_nonneg hg_zero).toPseudoMetricSpace,
        hausdorffGaugeMetric_dist_center]
      exact hy
    · exact Or.inl ha
  · rintro ⟨hU, ha | ⟨ha, ε, hε, hsub⟩⟩
    · exact (hloc.isOpen_iff_of_notMem ha).mpr hU
    · have hU_eq : U = (U ∩ {a}ᶜ) ∪ {y | g y < ε} := by
        ext y
        simp only [mem_union, mem_inter_iff, mem_compl_iff, mem_singleton_iff, mem_ofPred_eq]
        constructor
        · intro hyU
          by_cases hya : y = a
          · subst hya
            right
            rw [gauge_apply_zero_pt hg_zero]
            exact hε
          · exact Or.inl ⟨hyU, hya⟩
        · rintro (⟨hyU, -⟩ | hy_sub)
          · exact hyU
          · exact hsub hy_sub
      have hcompl_open : IsOpen[m.toUniformSpace.toTopologicalSpace] ({a}ᶜ : Set X) := by
        rw [@Metric.isOpen_iff X m.toPseudoMetricSpace]
        intro z hz
        rw [mem_compl_iff, mem_singleton_iff] at hz
        refine ⟨@dist X m.toDist z a, (@dist_pos X m z a).mpr hz, fun w hw ↦ ?_⟩
        rw [@Metric.mem_ball X m.toPseudoMetricSpace] at hw
        intro hwa
        rw [mem_singleton_iff] at hwa
        rw [hwa, @dist_comm X m.toPseudoMetricSpace a z] at hw
        exact lt_irrefl _ hw
      have ha_not : a ∉ U ∩ {a}ᶜ := fun h ↦ h.2 rfl
      have h1 : IsOpen[(hausdorffGaugeMetric g hg_lip hg_nonneg hg_zero
          ).toUniformSpace.toTopologicalSpace] (U ∩ {a}ᶜ) :=
        (hloc.isOpen_iff_of_notMem ha_not).mpr
          (@IsOpen.inter X m.toUniformSpace.toTopologicalSpace U ({a}ᶜ) hU hcompl_open)
      have h2_eq : {y | g y < ε} = @Metric.ball X
          (hausdorffGaugeMetric g hg_lip hg_nonneg hg_zero).toPseudoMetricSpace a ε := by
        ext y
        simp only [mem_ofPred_eq, @Metric.mem_ball X
            (hausdorffGaugeMetric g hg_lip hg_nonneg hg_zero).toPseudoMetricSpace,
          @dist_comm X (hausdorffGaugeMetric g hg_lip hg_nonneg hg_zero).toPseudoMetricSpace,
          hausdorffGaugeMetric_dist_center]
      have h2 : IsOpen[(hausdorffGaugeMetric g hg_lip hg_nonneg hg_zero
          ).toUniformSpace.toTopologicalSpace] {y | g y < ε} := by
        rw [h2_eq]
        exact @Metric.isOpen_ball X
          (hausdorffGaugeMetric g hg_lip hg_nonneg hg_zero).toPseudoMetricSpace a ε
      rw [hU_eq]
      exact @IsOpen.union X (U ∩ {a}ᶜ) {y | g y < ε}
        (hausdorffGaugeMetric g hg_lip hg_nonneg hg_zero).toUniformSpace.toTopologicalSpace h1 h2

/-- If `d` is complete, then the Hausdorff gauge metric `p_g` is complete. -/
theorem hausdorffGaugeMetric_completeSpace {X : Type*} [m : MetricSpace X] {a : X} (g : X → ℝ)
    (hg_lip : LipschitzWith 1 g) (hg_nonneg : ∀ x, 0 ≤ g x) (hg_zero : g ⁻¹' {0} = {a})
    [CompleteSpace X] :
    @CompleteSpace X (hausdorffGaugeMetric g hg_lip hg_nonneg hg_zero).toUniformSpace := by
  refine metricSpace_completeSpace_of_cauchySeq
    (hausdorffGaugeMetric g hg_lip hg_nonneg hg_zero) fun y hy ↦ ?_
  have hg_lip_p : ∀ u v : X, |g u - g v| ≤
      @dist X (hausdorffGaugeMetric g hg_lip hg_nonneg hg_zero).toDist u v := by
    intro u v
    rw [hausdorffGaugeMetric_dist_eq]
    refine le_min (gauge_abs_sub_le_dist hg_lip u v) ?_
    calc
      |g u - g v| ≤ |g u| + |g v| := abs_sub (g u) (g v)
      _ = g u + g v := by rw [abs_of_nonneg (hg_nonneg u), abs_of_nonneg (hg_nonneg v)]
  have hgy_cauchy : CauchySeq (fun n ↦ g (y n)) := by
    rw [@Metric.cauchySeq_iff X ℕ
      (hausdorffGaugeMetric g hg_lip hg_nonneg hg_zero).toPseudoMetricSpace inferInstance] at hy
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rcases hy ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq]
    exact (hg_lip_p (y m) (y n)).trans_lt (hN m hm n hn)
  rcases cauchySeq_tendsto_of_complete hgy_cauchy with ⟨L, hL⟩
  have hL_nonneg : 0 ≤ L := ge_of_tendsto' hL fun n ↦ hg_nonneg (y n)
  rcases eq_or_lt_of_le hL_nonneg with rfl | hL_pos
  · refine ⟨a, ?_⟩
    rw [@tendsto_iff_dist_tendsto_zero X _
      (hausdorffGaugeMetric g hg_lip hg_nonneg hg_zero).toPseudoMetricSpace]
    have hdist_eq : (fun n ↦
        @dist X (hausdorffGaugeMetric g hg_lip hg_nonneg hg_zero).toDist (y n) a) =
        fun n ↦ g (y n) := by
      ext n
      rw [@dist_comm X (hausdorffGaugeMetric g hg_lip hg_nonneg hg_zero).toPseudoMetricSpace,
        hausdorffGaugeMetric_dist_center]
    rw [hdist_eq]
    exact hL
  · have hev : ∀ᶠ n in atTop, L / 2 < g (y n) :=
      (tendsto_order.mp hL).1 (L / 2) (half_lt_self hL_pos)
    rw [eventually_atTop] at hev
    rcases hev with ⟨N₁, hN₁⟩
    have hy_cauchy_d : CauchySeq y := by
      rw [@Metric.cauchySeq_iff X ℕ
        (hausdorffGaugeMetric g hg_lip hg_nonneg hg_zero).toPseudoMetricSpace inferInstance] at hy
      rw [@Metric.cauchySeq_iff X ℕ m.toPseudoMetricSpace inferInstance]
      intro ε hε
      rcases hy (min L ε) (lt_min hL_pos hε) with ⟨N₂, hN₂⟩
      refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
      have hm₁ : N₁ ≤ m := (le_max_left N₁ N₂).trans hm
      have hn₁ : N₁ ≤ n := (le_max_left N₁ N₂).trans hn
      have hm₂ : N₂ ≤ m := (le_max_right N₁ N₂).trans hm
      have hn₂ : N₂ ≤ n := (le_max_right N₁ N₂).trans hn
      have hp_lt := hN₂ m hm₂ n hn₂
      rw [hausdorffGaugeMetric_dist_eq] at hp_lt
      have hsum : L < g (y m) + g (y n) := by linarith [hN₁ m hm₁, hN₁ n hn₁]
      have hlt : min (dist (y m) (y n)) (g (y m) + g (y n)) < L :=
        hp_lt.trans_le (min_le_left L ε)
      rw [min_lt_iff] at hlt
      have hmin_eq : min (dist (y m) (y n)) (g (y m) + g (y n)) = dist (y m) (y n) :=
        min_eq_left (by rcases hlt with h | h <;> linarith)
      rw [hmin_eq] at hp_lt
      exact hp_lt.trans_le (min_le_right L ε)
    rcases cauchySeq_tendsto_of_complete hy_cauchy_d with ⟨z, hz⟩
    have hloc := hausdorffGaugeMetric_isLocalized g hg_lip hg_nonneg hg_zero
    exact ⟨z, (@Continuous.tendsto X X m.toUniformSpace.toTopologicalSpace
      (hausdorffGaugeMetric g hg_lip hg_nonneg hg_zero).toUniformSpace.toTopologicalSpace
      id hloc.continuous_id z).comp hz⟩

/-! ### Existence of strict localized coarsenings with local metric preservation -/

/-- The auxiliary infimum function `h(z) = ⨅ n : ℕ, (λ_n + d(z, x_n))` associated to a sequence
`(x_n)` and weights `(λ_n)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def existenceInfFn {X : Type*} [PseudoMetricSpace X] (x : ℕ → X) (lam : ℕ → ℝ)
    (z : X) : ℝ :=
  ⨅ n : ℕ, (lam n + dist z (x n))

/-- Function-level unfolding of `existenceInfFn`. -/
lemma existenceInfFn_def {X : Type*} [PseudoMetricSpace X] (x : ℕ → X) (lam : ℕ → ℝ) :
    existenceInfFn x lam = fun z ↦ ⨅ n : ℕ, (lam n + dist z (x n)) :=
  rfl

/-- Pointwise evaluation of `existenceInfFn`. -/
@[simp, grind =]
theorem existenceInfFn_apply {X : Type*} [PseudoMetricSpace X] (x : ℕ → X) (lam : ℕ → ℝ)
    (z : X) :
    existenceInfFn x lam z = ⨅ n : ℕ, (lam n + dist z (x n)) :=
  rfl

private lemma existenceInfFn_bddBelow {X : Type*} [PseudoMetricSpace X] (x : ℕ → X)
    (lam : ℕ → ℝ) (hlam_pos : ∀ n, 0 < lam n) (z : X) :
    BddBelow (Set.range fun n : ℕ ↦ lam n + dist z (x n)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact add_nonneg (hlam_pos n).le dist_nonneg

/-- Nonnegativity of `existenceInfFn`. -/
theorem existenceInfFn_nonneg {X : Type*} [PseudoMetricSpace X] (x : ℕ → X) (lam : ℕ → ℝ)
    (hlam_pos : ∀ n, 0 < lam n) (z : X) :
    0 ≤ existenceInfFn x lam z := by
  rw [existenceInfFn_apply]
  exact le_ciInf fun n ↦ add_nonneg (hlam_pos n).le dist_nonneg

/-- Upper bound `h(z) ≤ λ_n + d(z, x_n)` for each index `n`. -/
theorem existenceInfFn_le {X : Type*} [PseudoMetricSpace X] (x : ℕ → X) (lam : ℕ → ℝ)
    (hlam_pos : ∀ n, 0 < lam n) (z : X) (n : ℕ) :
    existenceInfFn x lam z ≤ lam n + dist z (x n) := by
  rw [existenceInfFn_apply]
  exact ciInf_le (existenceInfFn_bddBelow x lam hlam_pos z) n

/-- Evaluation bound `h(x_n) ≤ λ_n` at each sequence term `x_n`. -/
theorem existenceInfFn_le_self {X : Type*} [PseudoMetricSpace X] (x : ℕ → X) (lam : ℕ → ℝ)
    (hlam_pos : ∀ n, 0 < lam n) (n : ℕ) :
    existenceInfFn x lam (x n) ≤ lam n := by
  have h := existenceInfFn_le x lam hlam_pos (x n) n
  rwa [dist_self, add_zero] at h

/-- The auxiliary infimum function `existenceInfFn` is `1`-Lipschitz. -/
theorem lipschitzWith_existenceInfFn {X : Type*} [PseudoMetricSpace X] (x : ℕ → X) (lam : ℕ → ℝ)
    (hlam_pos : ∀ n, 0 < lam n) :
    LipschitzWith 1 (existenceInfFn x lam) := by
  refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff]
  have h_one : ∀ u v : X, existenceInfFn x lam u - existenceInfFn x lam v ≤ dist u v := by
    intro u v
    suffices h : existenceInfFn x lam u - dist u v ≤ existenceInfFn x lam v by linarith
    rw [existenceInfFn_apply]
    refine le_ciInf fun n ↦ ?_
    calc
      existenceInfFn x lam u - dist u v ≤ (lam n + dist u (x n)) - dist u v :=
        sub_le_sub_right (existenceInfFn_le x lam hlam_pos u n) _
      _ ≤ lam n + dist v (x n) := by
        linarith [dist_triangle u v (x n)]
  exact ⟨h_one y z, by rw [dist_comm]; exact h_one z y⟩

/-- When `(x_n)` is an injective sequence whose range is closed and discrete, `existenceInfFn` is
strictly positive everywhere on `X`. -/
theorem existenceInfFn_pos {X : Type*} [MetricSpace X] (x : ℕ → X)
    (hx_inj : Function.Injective x) (hx_closed : IsClosed (Set.range x))
    (hx_disc : DiscreteTopology (Set.range x)) (lam : ℕ → ℝ) (hlam_pos : ∀ n, 0 < lam n)
    (z : X) :
    0 < existenceInfFn x lam z := by
  by_cases hz : z ∈ Set.range x
  · rcases hz with ⟨m, rfl⟩
    let xm : Set.range x := ⟨x m, ⟨m, rfl⟩⟩
    have hopen : IsOpen ({xm} : Set (Set.range x)) := isOpen_discrete _
    rw [Metric.isOpen_iff] at hopen
    rcases hopen xm rfl with ⟨η, hη, hball⟩
    have hle : min (lam m) η ≤ existenceInfFn x lam (x m) := by
      rw [existenceInfFn_apply]
      refine le_ciInf fun n ↦ ?_
      by_cases hnm : n = m
      · subst hnm
        exact (min_le_left _ _).trans (le_add_of_nonneg_right dist_nonneg)
      · have hnot : (⟨x n, ⟨n, rfl⟩⟩ : Set.range x) ∉ Metric.ball xm η := by
          intro hmem
          have heq : (⟨x n, ⟨n, rfl⟩⟩ : Set.range x) = xm := hball hmem
          exact hnm (hx_inj (congrArg Subtype.val heq))
        rw [Metric.mem_ball, Subtype.dist_eq, dist_comm, not_lt] at hnot
        exact (min_le_right _ _).trans (hnot.trans (le_add_of_nonneg_left (hlam_pos n).le))
    exact (lt_min (hlam_pos m) hη).trans_le hle
  · have hne : (Set.range x).Nonempty := ⟨x 0, 0, rfl⟩
    have hnot_cl : z ∉ closure (Set.range x) := by
      rwa [hx_closed.closure_eq]
    have hinf_pos : 0 < Metric.infDist z (Set.range x) :=
      (Metric.infDist_pos_iff_notMem_closure hne).mp hnot_cl
    have hle : Metric.infDist z (Set.range x) ≤ existenceInfFn x lam z := by
      rw [existenceInfFn_apply]
      refine le_ciInf fun n ↦ ?_
      have hmem : x n ∈ Set.range x := ⟨n, rfl⟩
      exact (Metric.infDist_le_dist_of_mem hmem).trans (le_add_of_nonneg_left (hlam_pos n).le)
    exact hinf_pos.trans_le hle

/-- The existence gauge `g(z) = min (dist z a) (existenceInfFn x lam z)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def existenceGauge {X : Type*} [PseudoMetricSpace X] (a : X) (x : ℕ → X)
    (lam : ℕ → ℝ) (z : X) : ℝ :=
  min (dist z a) (existenceInfFn x lam z)

/-- Function-level unfolding of `existenceGauge`. -/
lemma existenceGauge_def {X : Type*} [PseudoMetricSpace X] (a : X) (x : ℕ → X) (lam : ℕ → ℝ) :
    existenceGauge a x lam = fun z ↦ min (dist z a) (existenceInfFn x lam z) :=
  rfl

/-- Pointwise evaluation of `existenceGauge`. -/
@[simp, grind =]
theorem existenceGauge_apply {X : Type*} [PseudoMetricSpace X] (a : X) (x : ℕ → X)
    (lam : ℕ → ℝ) (z : X) :
    existenceGauge a x lam z = min (dist z a) (existenceInfFn x lam z) :=
  rfl

/-- The existence gauge `existenceGauge` is `1`-Lipschitz. -/
theorem lipschitzWith_existenceGauge {X : Type*} [PseudoMetricSpace X] (a : X) (x : ℕ → X)
    (lam : ℕ → ℝ) (hlam_pos : ∀ n, 0 < lam n) :
    LipschitzWith 1 (existenceGauge a x lam) := by
  simpa only [existenceGauge_def, max_self] using
    (LipschitzWith.dist_left a).min (lipschitzWith_existenceInfFn x lam hlam_pos)

/-- Nonnegativity of `existenceGauge`. -/
theorem existenceGauge_nonneg {X : Type*} [PseudoMetricSpace X] (a : X) (x : ℕ → X)
    (lam : ℕ → ℝ) (hlam_pos : ∀ n, 0 < lam n) (z : X) :
    0 ≤ existenceGauge a x lam z :=
  le_min dist_nonneg (existenceInfFn_nonneg x lam hlam_pos z)

/-- The zero locus of `existenceGauge` is the singleton `{a}`. -/
theorem existenceGauge_preimage_zero {X : Type*} [MetricSpace X] (a : X) (x : ℕ → X)
    (hx_inj : Function.Injective x) (hx_closed : IsClosed (Set.range x))
    (hx_disc : DiscreteTopology (Set.range x)) (lam : ℕ → ℝ) (hlam_pos : ∀ n, 0 < lam n) :
    (existenceGauge a x lam) ⁻¹' {0} = {a} := by
  ext z
  simp only [mem_preimage, mem_singleton_iff, existenceGauge_apply, min_eq_iff, dist_eq_zero]
  have hpos := existenceInfFn_pos x hx_inj hx_closed hx_disc lam hlam_pos z
  refine ⟨?_, fun h ↦ Or.inl ⟨h, ?_⟩⟩
  · rintro (⟨hza, -⟩ | ⟨hzero, -⟩)
    · exact hza
    · exact False.elim (hpos.ne' hzero)
  · subst h
    rw [dist_self]
    exact hpos.le

/-- Upper bound `g(x_n) ≤ λ_n` at each sequence term `x_n`. -/
theorem existenceGauge_le {X : Type*} [PseudoMetricSpace X] (a : X) (x : ℕ → X) (lam : ℕ → ℝ)
    (hlam_pos : ∀ n, 0 < lam n) (n : ℕ) :
    existenceGauge a x lam (x n) ≤ lam n :=
  (min_le_right _ _).trans (existenceInfFn_le_self x lam hlam_pos n)

/-- The explicit Hausdorff gauge metric `p` associated to an injective sequence `(x_n)` with
closed discrete range in `X \ {a}` and positive weights `(λ_n)`. -/
@[expose, instance_reducible, nolint defsWithUnderscore]
noncomputable def existenceMetric {X : Type*} [MetricSpace X] (a : X) (x : ℕ → X)
    (hx_inj : Function.Injective x) (_hx_ne : ∀ n, x n ≠ a)
    (hx_closed : IsClosed (Set.range x)) (hx_disc : DiscreteTopology (Set.range x))
    (lam : ℕ → ℝ) (hlam_pos : ∀ n, 0 < lam n) : MetricSpace X :=
  hausdorffGaugeMetric (existenceGauge a x lam)
    (lipschitzWith_existenceGauge a x lam hlam_pos)
    (existenceGauge_nonneg a x lam hlam_pos)
    (existenceGauge_preimage_zero a x hx_inj hx_closed hx_disc lam hlam_pos)

/-- Distance formula for `existenceMetric`. -/
theorem existenceMetric_dist_eq {X : Type*} [MetricSpace X] (a : X) (x : ℕ → X)
    (hx_inj : Function.Injective x) (hx_ne : ∀ n, x n ≠ a)
    (hx_closed : IsClosed (Set.range x)) (hx_disc : DiscreteTopology (Set.range x))
    (lam : ℕ → ℝ) (hlam_pos : ∀ n, 0 < lam n) (y z : X) :
    @dist X (existenceMetric a x hx_inj hx_ne hx_closed hx_disc lam hlam_pos).toDist y z =
      min (dist y z) (existenceGauge a x lam y + existenceGauge a x lam z) :=
  rfl

/-- Distance bound `p(a, x_n) ≤ λ_n` in `existenceMetric`. -/
theorem existenceMetric_dist_center_le {X : Type*} [MetricSpace X] (a : X) (x : ℕ → X)
    (hx_inj : Function.Injective x) (hx_ne : ∀ n, x n ≠ a)
    (hx_closed : IsClosed (Set.range x)) (hx_disc : DiscreteTopology (Set.range x))
    (lam : ℕ → ℝ) (hlam_pos : ∀ n, 0 < lam n) (n : ℕ) :
    @dist X (existenceMetric a x hx_inj hx_ne hx_closed hx_disc lam hlam_pos).toDist a (x n) ≤
      lam n := by
  rw [existenceMetric, hausdorffGaugeMetric_dist_center]
  exact existenceGauge_le a x lam hlam_pos n

/-- When `λ_n → 0`, the sequence `(x_n)` converges to `a` in the topology induced by
`existenceMetric`. -/
theorem existenceMetric_tendsto {X : Type*} [MetricSpace X] (a : X) (x : ℕ → X)
    (hx_inj : Function.Injective x) (hx_ne : ∀ n, x n ≠ a)
    (hx_closed : IsClosed (Set.range x)) (hx_disc : DiscreteTopology (Set.range x))
    (lam : ℕ → ℝ) (hlam_pos : ∀ n, 0 < lam n) (hlam_tendsto : Tendsto lam atTop (𝓝 0)) :
    Tendsto x atTop
      (@nhds X (existenceMetric a x hx_inj hx_ne hx_closed hx_disc lam hlam_pos
        ).toUniformSpace.toTopologicalSpace a) := by
  rw [@tendsto_iff_dist_tendsto_zero X _
    (existenceMetric a x hx_inj hx_ne hx_closed hx_disc lam hlam_pos).toPseudoMetricSpace]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlam_tendsto
    (fun _ ↦ @dist_nonneg X
      (existenceMetric a x hx_inj hx_ne hx_closed hx_disc lam hlam_pos).toPseudoMetricSpace _ _)
    (fun n ↦ ?_)
  rw [@dist_comm X
    (existenceMetric a x hx_inj hx_ne hx_closed hx_disc lam hlam_pos).toPseudoMetricSpace]
  exact existenceMetric_dist_center_le a x hx_inj hx_ne hx_closed hx_disc lam hlam_pos n

/-- When `λ_n → 0`, the topology induced by `existenceMetric` is a strict one-point localized
metrizable coarsening of the ambient metric topology at `a`. -/
theorem existenceMetric_isStrictLocalized {X : Type*} [MetricSpace X] (a : X) (x : ℕ → X)
    (hx_inj : Function.Injective x) (hx_ne : ∀ n, x n ≠ a)
    (hx_closed : IsClosed (Set.range x)) (hx_disc : DiscreteTopology (Set.range x))
    (lam : ℕ → ℝ) (hlam_pos : ∀ n, 0 < lam n) (hlam_tendsto : Tendsto lam atTop (𝓝 0)) :
    IsStrictLocalizedMetrizableCoarsening inferInstance a
      (existenceMetric a x hx_inj hx_ne hx_closed hx_disc lam hlam_pos
        ).toUniformSpace.toTopologicalSpace := by
  have hloc := hausdorffGaugeMetric_isLocalized (existenceGauge a x lam)
    (lipschitzWith_existenceGauge a x lam hlam_pos)
    (existenceGauge_nonneg a x lam hlam_pos)
    (existenceGauge_preimage_zero a x hx_inj hx_closed hx_disc lam hlam_pos)
  refine ⟨hloc, fun h_eq ↦ ?_⟩
  have ht := existenceMetric_tendsto a x hx_inj hx_ne hx_closed hx_disc lam hlam_pos hlam_tendsto
  rw [h_eq] at ht
  have ha_mem : a ∈ (Set.range x)ᶜ := by
    rintro ⟨n, hn⟩
    exact hx_ne n hn
  have hopen : IsOpen (Set.range x)ᶜ := hx_closed.isOpen_compl
  have hev : ∀ᶠ n in atTop, x n ∈ (Set.range x)ᶜ := ht (hopen.mem_nhds ha_mem)
  rw [eventually_atTop] at hev
  rcases hev with ⟨N, hN⟩
  exact hN N le_rfl ⟨N, rfl⟩

/-- Complete specification of `existenceMetric` for a fixed closed discrete sequence `(x_n)` in
`X \ {a}` and positive null sequence `(λ_n)`: domination by `d`, strict localized metrizable
coarsening, local metric equality away from `a`, distance bounds and convergence `x_n → a`, and
completeness preservation. -/
theorem existenceMetric_spec {X : Type*} [MetricSpace X] (a : X) (x : ℕ → X)
    (hx_inj : Function.Injective x) (hx_ne : ∀ n, x n ≠ a)
    (hx_closed : IsClosed (Set.range x)) (hx_disc : DiscreteTopology (Set.range x))
    (lam : ℕ → ℝ) (hlam_pos : ∀ n, 0 < lam n) (hlam_tendsto : Tendsto lam atTop (𝓝 0)) :
    (∀ y z : X,
      @dist X (existenceMetric a x hx_inj hx_ne hx_closed hx_disc lam hlam_pos).toDist y z ≤
        dist y z) ∧
      IsStrictLocalizedMetrizableCoarsening inferInstance a
        (existenceMetric a x hx_inj hx_ne hx_closed hx_disc lam hlam_pos
          ).toUniformSpace.toTopologicalSpace ∧
      (∀ y ≠ a, ∃ U : Set X, IsOpen U ∧
        IsOpen[(existenceMetric a x hx_inj hx_ne hx_closed hx_disc lam hlam_pos
          ).toUniformSpace.toTopologicalSpace] U ∧ y ∈ U ∧
        ∀ u ∈ U, ∀ v ∈ U,
          @dist X (existenceMetric a x hx_inj hx_ne hx_closed hx_disc lam hlam_pos).toDist u v =
            dist u v) ∧
      ((∀ n,
        @dist X (existenceMetric a x hx_inj hx_ne hx_closed hx_disc lam hlam_pos).toDist a (x n) ≤
          lam n) ∧
        Tendsto x atTop
          (@nhds X (existenceMetric a x hx_inj hx_ne hx_closed hx_disc lam hlam_pos
            ).toUniformSpace.toTopologicalSpace a)) ∧
      (@CompleteSpace X inferInstance →
        @CompleteSpace X (existenceMetric a x hx_inj hx_ne hx_closed hx_disc lam hlam_pos
          ).toUniformSpace) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y z
    exact hausdorffGaugeMetric_dist_le (existenceGauge a x lam)
      (lipschitzWith_existenceGauge a x lam hlam_pos)
      (existenceGauge_nonneg a x lam hlam_pos)
      (existenceGauge_preimage_zero a x hx_inj hx_closed hx_disc lam hlam_pos) y z
  · exact existenceMetric_isStrictLocalized a x hx_inj hx_ne hx_closed hx_disc lam hlam_pos
      hlam_tendsto
  · intro y hy
    let g := existenceGauge a x lam
    have hgy : 0 < g y :=
      (gauge_pos_iff (existenceGauge_nonneg a x lam hlam_pos)
        (existenceGauge_preimage_zero a x hx_inj hx_closed hx_disc lam hlam_pos) y).mpr hy
    rcases hausdorffGaugeMetric_isOpen_ball g
      (lipschitzWith_existenceGauge a x lam hlam_pos)
      (existenceGauge_nonneg a x lam hlam_pos)
      (existenceGauge_preimage_zero a x hx_inj hx_closed hx_disc lam hlam_pos) hy with
      ⟨hopen_d, hopen_p⟩
    refine ⟨Metric.ball y (g y / 2), hopen_d, hopen_p, Metric.mem_ball_self (half_pos hgy), ?_⟩
    intro u hu v hv
    exact hausdorffGaugeMetric_dist_eq_on_ball g
      (lipschitzWith_existenceGauge a x lam hlam_pos)
      (existenceGauge_nonneg a x lam hlam_pos)
      (existenceGauge_preimage_zero a x hx_inj hx_closed hx_disc lam hlam_pos) hy hu hv
  · exact ⟨existenceMetric_dist_center_le a x hx_inj hx_ne hx_closed hx_disc lam hlam_pos,
      existenceMetric_tendsto a x hx_inj hx_ne hx_closed hx_disc lam hlam_pos hlam_tendsto⟩
  · intro hcomp
    exact @hausdorffGaugeMetric_completeSpace X _ a (existenceGauge a x lam)
      (lipschitzWith_existenceGauge a x lam hlam_pos)
      (existenceGauge_nonneg a x lam hlam_pos)
      (existenceGauge_preimage_zero a x hx_inj hx_closed hx_disc lam hlam_pos) hcomp

/-- For every noncompact metrizable space `(X, τ)`, point `a : X`, and compatible metric `d`,
there exists a countably infinite `τ`-closed discrete set `D = Set.range x ⊆ {a}ᶜ` (and the
construction works for every such sequence `x` fixed in advance) such that for every positive
null sequence `lam`, there exists a metric `p` satisfying all four properties of local metric
preservation, strict localized coarsening, distance bounds `p(a, x_n) ≤ λ_n`, and completeness
preservation. -/
theorem exists_strictLocalizedMetrizableCoarsening_local_isometry {X : Type*}
    [τ : TopologicalSpace X] [MetrizableSpace X] (hnc : ¬ CompactSpace X) (a : X)
    (d : MetricSpace X) (hd : d.toUniformSpace.toTopologicalSpace = τ) :
    ∃ x : ℕ → X, Function.Injective x ∧ (∀ n, x n ≠ a) ∧
      IsClosed (Set.range x) ∧ DiscreteTopology (Set.range x) ∧
      ∀ lam : ℕ → ℝ, (∀ n, 0 < lam n) → Tendsto lam atTop (𝓝 0) →
        ∃ p : MetricSpace X,
          (∀ y z : X, @dist X p.toDist y z ≤ @dist X d.toDist y z) ∧
          IsStrictLocalizedMetrizableCoarsening τ a p.toUniformSpace.toTopologicalSpace ∧
          (∀ y ≠ a, ∃ U : Set X, IsOpen U ∧ IsOpen[p.toUniformSpace.toTopologicalSpace] U ∧
            y ∈ U ∧ ∀ u ∈ U, ∀ v ∈ U, @dist X p.toDist u v = @dist X d.toDist u v) ∧
          ((∀ n, @dist X p.toDist a (x n) ≤ lam n) ∧
            Tendsto x atTop (@nhds X p.toUniformSpace.toTopologicalSpace a)) ∧
          (@CompleteSpace X d.toUniformSpace → @CompleteSpace X p.toUniformSpace) := by
  rcases exists_injective_seq_isClosed_discrete_compl_singleton hnc a with
    ⟨x, hx_inj, hx_ne, hx_closed, hx_disc⟩
  cases hd
  refine ⟨x, hx_inj, hx_ne, hx_closed, hx_disc, fun lam hlam_pos hlam_tendsto ↦ ?_⟩
  refine ⟨@existenceMetric X d a x hx_inj hx_ne hx_closed hx_disc lam hlam_pos, ?_⟩
  exact @existenceMetric_spec X d a x hx_inj hx_ne hx_closed hx_disc lam hlam_pos hlam_tendsto

/-! ### Pointwise maximality under distance bounds -/

/-- The metric `existenceMetric` is the greatest, in pointwise order, among all metrics `r` on `X`
satisfying `r ≤ d` and `r(a, x_n) ≤ λ_n` for all `n`. -/
theorem existenceMetric_maximal {X : Type*} [m : MetricSpace X] (a : X) (x : ℕ → X)
    (hx_inj : Function.Injective x) (hx_ne : ∀ n, x n ≠ a)
    (hx_closed : IsClosed (Set.range x)) (hx_disc : DiscreteTopology (Set.range x))
    (lam : ℕ → ℝ) (hlam_pos : ∀ n, 0 < lam n)
    (r : MetricSpace X) (hr_le : ∀ y z : X, @dist X r.toDist y z ≤ @dist X m.toDist y z)
    (hr_bound : ∀ n : ℕ, @dist X r.toDist a (x n) ≤ lam n) (y z : X) :
    @dist X r.toDist y z ≤
      @dist X (@existenceMetric X m a x hx_inj hx_ne hx_closed hx_disc lam hlam_pos).toDist
        y z := by
  have hg_bound : ∀ w : X,
      @dist X r.toDist a w ≤ @existenceGauge X m.toPseudoMetricSpace a x lam w := by
    intro w
    rw [@existenceGauge_apply X m.toPseudoMetricSpace]
    refine le_min ?_ ?_
    · rw [@dist_comm X m.toPseudoMetricSpace w a]
      exact hr_le a w
    · rw [@existenceInfFn_apply X m.toPseudoMetricSpace]
      refine le_ciInf fun n ↦ ?_
      have h1 : @dist X r.toDist a w ≤ @dist X r.toDist a (x n) + @dist X r.toDist (x n) w :=
        @dist_triangle X r.toPseudoMetricSpace a (x n) w
      have h2 : @dist X r.toDist (x n) w ≤ @dist X m.toDist (x n) w := hr_le (x n) w
      have h3 : @dist X m.toDist (x n) w = @dist X m.toDist w (x n) :=
        @dist_comm X m.toPseudoMetricSpace (x n) w
      linarith [hr_bound n]
  rw [@existenceMetric_dist_eq X m]
  refine le_min (hr_le y z) ?_
  have h1 : @dist X r.toDist y z ≤ @dist X r.toDist y a + @dist X r.toDist a z :=
    @dist_triangle X r.toPseudoMetricSpace y a z
  have h2 : @dist X r.toDist y a = @dist X r.toDist a y :=
    @dist_comm X r.toPseudoMetricSpace y a
  linarith [hg_bound y, hg_bound z]

/-! ### Realization as a classical Hausdorff--Ishiki metric quotient -/

/-- The product `ℓ¹` metric `m((y, r), (z, t)) = d(y, z) + |r - t|` on `X × {r : ℝ // 0 ≤ r}`. -/
@[expose, instance_reducible, nolint defsWithUnderscore]
def l1ProdMetricSpace (X : Type*) [MetricSpace X] : MetricSpace (X × {r : ℝ // 0 ≤ r}) where
  dist u v := dist u.1 v.1 + |u.2.1 - v.2.1|
  dist_self u := by simp
  dist_comm u v := by
    simp only [dist_comm u.1 v.1, abs_sub_comm u.2.1 v.2.1]
  dist_triangle u v w := by
    have h1 : dist u.1 w.1 ≤ dist u.1 v.1 + dist v.1 w.1 := dist_triangle u.1 v.1 w.1
    have h2 : |u.2.1 - w.2.1| ≤ |u.2.1 - v.2.1| + |v.2.1 - w.2.1| :=
      abs_sub_le u.2.1 v.2.1 w.2.1
    linarith
  eq_of_dist_eq_zero {u v} h := by
    have h1 : 0 ≤ dist u.1 v.1 := dist_nonneg
    have h2 : 0 ≤ |u.2.1 - v.2.1| := abs_nonneg _
    have hd : dist u.1 v.1 = 0 := by linarith
    have hr : |u.2.1 - v.2.1| = 0 := by linarith
    rw [abs_eq_zero, sub_eq_zero] at hr
    exact Prod.ext (eq_of_dist_eq_zero hd) (Subtype.ext hr)

/-- Distance formula for `l1ProdMetricSpace`. -/
theorem l1ProdMetricSpace_dist_eq {X : Type*} [MetricSpace X]
    (u v : X × {r : ℝ // 0 ≤ r}) :
    @dist (X × {r : ℝ // 0 ≤ r}) (l1ProdMetricSpace X).toDist u v =
      dist u.1 v.1 + |u.2.1 - v.2.1| :=
  rfl

/-- The base point `(a, 0)` in `X × {r : ℝ // 0 ≤ r}`. -/
@[expose, nolint defsWithUnderscore]
def quotientBasePt {X : Type*} (a : X) : X × {r : ℝ // 0 ≤ r} :=
  (a, ⟨0, le_rfl⟩)

/-- The `n`-th sequence point `(x_n, λ_n)` in `X × {r : ℝ // 0 ≤ r}`. -/
@[expose, nolint defsWithUnderscore]
def quotientSeqPt {X : Type*} (x : ℕ → X) (lam : ℕ → ℝ) (hlam_pos : ∀ n, 0 < lam n) (n : ℕ) :
    X × {r : ℝ // 0 ≤ r} :=
  (x n, ⟨lam n, (hlam_pos n).le⟩)

/-- The collapsed closed set `F = {(a, 0)} ∪ {(x_n, λ_n) : n ∈ ℕ}` in `X × {r : ℝ // 0 ≤ r}`. -/
@[expose, nolint defsWithUnderscore]
def quotientCollapseSet {X : Type*} (a : X) (x : ℕ → X) (lam : ℕ → ℝ)
    (hlam_pos : ∀ n, 0 < lam n) : Set (X × {r : ℝ // 0 ≤ r}) :=
  {quotientBasePt a} ∪ Set.range (quotientSeqPt x lam hlam_pos)

/-- Unfolding of `quotientCollapseSet`. -/
lemma quotientCollapseSet_def {X : Type*} (a : X) (x : ℕ → X) (lam : ℕ → ℝ)
    (hlam_pos : ∀ n, 0 < lam n) :
    quotientCollapseSet a x lam hlam_pos =
      {quotientBasePt a} ∪ Set.range (quotientSeqPt x lam hlam_pos) :=
  rfl

/-- The ambient subspace `Z = (X × {0}) ∪ F` in `X × {r : ℝ // 0 ≤ r}`. -/
@[expose, nolint defsWithUnderscore]
def quotientTotalSet {X : Type*} (a : X) (x : ℕ → X) (lam : ℕ → ℝ)
    (hlam_pos : ∀ n, 0 < lam n) : Set (X × {r : ℝ // 0 ≤ r}) :=
  (Set.range fun y : X ↦ (y, (⟨0, le_rfl⟩ : {r : ℝ // 0 ≤ r}))) ∪
    quotientCollapseSet a x lam hlam_pos

/-- Unfolding of `quotientTotalSet`. -/
lemma quotientTotalSet_def {X : Type*} (a : X) (x : ℕ → X) (lam : ℕ → ℝ)
    (hlam_pos : ∀ n, 0 < lam n) :
    quotientTotalSet a x lam hlam_pos =
      (Set.range fun y : X ↦ (y, (⟨0, le_rfl⟩ : {r : ℝ // 0 ≤ r}))) ∪
        quotientCollapseSet a x lam hlam_pos :=
  rfl

/-- Intersection of `F` with the zero slice `X × {0}` is the singleton `{(a, 0)}`. -/
theorem quotientCollapseSet_inter_zeroSlice {X : Type*} (a : X) (x : ℕ → X) (lam : ℕ → ℝ)
    (hlam_pos : ∀ n, 0 < lam n) :
    quotientCollapseSet a x lam hlam_pos ∩
      (Set.range fun y : X ↦ (y, (⟨0, le_rfl⟩ : {r : ℝ // 0 ≤ r}))) = {quotientBasePt a} := by
  ext u
  simp only [mem_inter_iff, quotientCollapseSet_def, mem_union, mem_singleton_iff, mem_range,
    quotientBasePt, quotientSeqPt]
  constructor
  · rintro ⟨hu | ⟨n, rfl⟩, ⟨y, hy⟩⟩
    · exact hu
    · have h0 : lam n = 0 := congrArg (fun p : X × {r : ℝ // 0 ≤ r} ↦ p.2.1) hy.symm
      exact False.elim ((hlam_pos n).ne' h0)
  · rintro rfl
    exact ⟨Or.inl rfl, ⟨a, rfl⟩⟩

private lemma isClosed_of_seqClosed_metric {α : Type*} (m : MetricSpace α) (s : Set α)
    (hs : ∀ u : ℕ → α, ∀ w : α, (∀ k, u k ∈ s) →
      Tendsto u atTop (@nhds α m.toUniformSpace.toTopologicalSpace w) → w ∈ s) :
    @IsClosed α m.toUniformSpace.toTopologicalSpace s := by
  let := m
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro w hw
  by_contra hno
  push Not at hno
  have hex : ∀ k : ℕ, ∃ y ∈ s, dist w y < 1 / ((k : ℝ) + 1) := by
    intro k
    have hnot_sub : ¬ Metric.ball w (1 / ((k : ℝ) + 1)) ⊆ sᶜ := hno _ (by positivity)
    rw [not_subset] at hnot_sub
    rcases hnot_sub with ⟨y, hy_ball, hy_not⟩
    rw [Metric.mem_ball, dist_comm] at hy_ball
    rw [mem_compl_iff, not_not] at hy_not
    exact ⟨y, hy_not, hy_ball⟩
  choose u hu_mem hu_dist using hex
  have ht : Tendsto u atTop (𝓝 w) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
    rw [dist_comm]
    exact (hu_dist k).le
  exact hw (hs u w hu_mem ht)

private lemma metric_tendsto_unique_of_eventually_eq {α : Type*} (m : MetricSpace α)
    {u : ℕ → α} {w c : α} (hw : Tendsto u atTop (@nhds α m.toUniformSpace.toTopologicalSpace w))
    (hev : ∀ᶠ k in atTop, u k = c) : w = c := by
  let := m
  rw [tendsto_iff_dist_tendsto_zero] at hw
  have h0 : dist c w = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) dist_nonneg
    rw [zero_add]
    rcases (Metric.tendsto_atTop.mp hw) ε hε with ⟨N₁, hN₁⟩
    rcases eventually_atTop.mp hev with ⟨N₂, hN₂⟩
    have hk_dist := hN₁ (max N₁ N₂) (le_max_left N₁ N₂)
    have hk_eq := hN₂ (max N₁ N₂) (le_max_right N₁ N₂)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, hk_eq] at hk_dist
    exact hk_dist.le
  exact (dist_eq_zero.mp h0).symm

/-- The collapsed set `F = {(a, 0)} ∪ {(x_n, λ_n) : n ∈ ℕ}` is closed in `X × {r : ℝ // 0 ≤ r}`
under `l1ProdMetricSpace`. -/
theorem isClosed_quotientCollapseSet {X : Type*} [MetricSpace X] (a : X) (x : ℕ → X)
    (hx_inj : Function.Injective x) (hx_ne : ∀ n, x n ≠ a)
    (hx_closed : IsClosed (Set.range x)) (hx_disc : DiscreteTopology (Set.range x))
    (lam : ℕ → ℝ) (hlam_pos : ∀ n, 0 < lam n) :
    @IsClosed (X × {r : ℝ // 0 ≤ r}) (l1ProdMetricSpace X).toUniformSpace.toTopologicalSpace
      (quotientCollapseSet a x lam hlam_pos) := by
  let m := l1ProdMetricSpace X
  refine isClosed_of_seqClosed_metric m _ fun u w hu hw ↦ ?_
  have hw_fst : Tendsto (fun k ↦ (u k).1) atTop (𝓝 w.1) := by
    rw [@tendsto_iff_dist_tendsto_zero _ _ m.toPseudoMetricSpace] at hw
    rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw
      (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
    rw [l1ProdMetricSpace_dist_eq]
    exact le_add_of_nonneg_right (abs_nonneg _)
  have hu_fst : ∀ k, (u k).1 ∈ insert a (Set.range x) := by
    intro k
    rcases hu k with hbase | ⟨n, hn⟩
    · left
      exact congrArg Prod.fst hbase
    · right
      exact ⟨n, congrArg Prod.fst hn⟩
  have hw_mem : w.1 ∈ insert a (Set.range x) :=
    (isClosed_singleton.union hx_closed).mem_of_tendsto hw_fst (Eventually.of_forall hu_fst)
  rcases hw_mem with hwa | ⟨idx, hwm⟩
  · have ha_compl : (Set.range x)ᶜ ∈ 𝓝 w.1 := by
      rw [hwa]
      exact hx_closed.isOpen_compl.mem_nhds fun ⟨n, hn⟩ ↦ hx_ne n hn
    have hev : ∀ᶠ k in atTop, u k = quotientBasePt a := by
      filter_upwards [hw_fst ha_compl] with k hk
      rcases hu k with hbase | ⟨n, hn⟩
      · exact hbase
      · exact False.elim (hk ⟨n, congrArg Prod.fst hn⟩)
    rw [metric_tendsto_unique_of_eventually_eq m hw hev]
    exact Or.inl rfl
  · have hopen_m : IsOpen ({(⟨x idx, ⟨idx, rfl⟩⟩ : Set.range x)} : Set (Set.range x)) :=
      isOpen_discrete _
    rcases isOpen_induced_iff.mp hopen_m with ⟨V, hV, hV_eq⟩
    have hxm_V : x idx ∈ V := by
      have : (⟨x idx, ⟨idx, rfl⟩⟩ : Set.range x) ∈ ((↑) : Set.range x → X) ⁻¹' V := by
        rw [hV_eq]; rfl
      exact this
    have hV_nhds : V ∩ {a}ᶜ ∈ 𝓝 w.1 := by
      rw [← hwm]
      exact (hV.inter isOpen_compl_singleton).mem_nhds ⟨hxm_V, hx_ne idx⟩
    have hev : ∀ᶠ k in atTop, u k = quotientSeqPt x lam hlam_pos idx := by
      filter_upwards [hw_fst hV_nhds] with k hk
      rcases hu k with hbase | ⟨n, hn⟩
      · exact False.elim (hk.2 (congrArg Prod.fst hbase))
      · have hxn_V : (⟨x n, ⟨n, rfl⟩⟩ : Set.range x) ∈ ((↑) : Set.range x → X) ⁻¹' V := by
          have hfst : (u k).1 = x n := congrArg Prod.fst hn.symm
          simpa [hfst] using hk.1
        rw [hV_eq, mem_singleton_iff] at hxn_V
        have hnm : n = idx := hx_inj (congrArg Subtype.val hxn_V)
        subst hnm
        exact hn.symm
    rw [metric_tendsto_unique_of_eventually_eq m hw hev]
    exact Or.inr ⟨idx, rfl⟩

/-- The ambient subspace `Z = (X × {0}) ∪ F` is closed in `X × {r : ℝ // 0 ≤ r}` under
`l1ProdMetricSpace`. -/
theorem isClosed_quotientTotalSet {X : Type*} [MetricSpace X] (a : X) (x : ℕ → X)
    (hx_inj : Function.Injective x) (hx_ne : ∀ n, x n ≠ a)
    (hx_closed : IsClosed (Set.range x)) (hx_disc : DiscreteTopology (Set.range x))
    (lam : ℕ → ℝ) (hlam_pos : ∀ n, 0 < lam n) :
    @IsClosed (X × {r : ℝ // 0 ≤ r}) (l1ProdMetricSpace X).toUniformSpace.toTopologicalSpace
      (quotientTotalSet a x lam hlam_pos) := by
  let m := l1ProdMetricSpace X
  have hcollapse := isClosed_quotientCollapseSet a x hx_inj hx_ne hx_closed hx_disc lam hlam_pos
  have hslice : @IsClosed (X × {r : ℝ // 0 ≤ r}) m.toUniformSpace.toTopologicalSpace
      (Set.range fun y : X ↦ (y, (⟨0, le_rfl⟩ : {r : ℝ // 0 ≤ r}))) := by
    have heq : (Set.range fun y : X ↦ (y, (⟨0, le_rfl⟩ : {r : ℝ // 0 ≤ r}))) =
        {u : X × {r : ℝ // 0 ≤ r} | u.2.1 = 0} := by
      ext u
      simp only [mem_range, mem_ofPred_eq]
      constructor
      · rintro ⟨y, rfl⟩; rfl
      · intro hu
        exact ⟨u.1, Prod.ext rfl (Subtype.ext hu.symm)⟩
    rw [heq]
    have hcont : @Continuous (X × {r : ℝ // 0 ≤ r}) ℝ
        m.toUniformSpace.toTopologicalSpace inferInstance (fun u ↦ u.2.1) := by
      rw [@Metric.continuous_iff _ _ m.toPseudoMetricSpace inferInstance]
      intro u ε hε
      refine ⟨ε, hε, fun v hv ↦ ?_⟩
      rw [Real.dist_eq]
      rw [l1ProdMetricSpace_dist_eq] at hv
      linarith [dist_nonneg (x := v.1) (y := u.1)]
    exact @IsClosed.preimage (X × {r : ℝ // 0 ≤ r}) ℝ
      m.toUniformSpace.toTopologicalSpace inferInstance (fun u ↦ u.2.1)
      hcont ({0} : Set ℝ) isClosed_singleton
  exact @IsClosed.union (X × {r : ℝ // 0 ≤ r}) _ _ m.toUniformSpace.toTopologicalSpace
    hslice hcollapse

/-- Under the `ℓ¹` product metric `m`, the distance from `(y, 0)` to `F` equals the gauge
`existenceGauge a x lam y`. -/
theorem infDist_quotientCollapseSet_eq_existenceGauge {X : Type*} [MetricSpace X] (a : X)
    (x : ℕ → X) (lam : ℕ → ℝ) (hlam_pos : ∀ n, 0 < lam n) (y : X) :
    @Metric.infDist (X × {r : ℝ // 0 ≤ r}) (l1ProdMetricSpace X).toPseudoMetricSpace
        (y, ⟨0, le_rfl⟩) (quotientCollapseSet a x lam hlam_pos) =
      existenceGauge a x lam y := by
  let m := l1ProdMetricSpace X
  have hne : (quotientCollapseSet a x lam hlam_pos).Nonempty := ⟨quotientBasePt a, Or.inl rfl⟩
  apply le_antisymm
  · rw [existenceGauge_apply]
    refine le_min ?_ ?_
    · have h := @Metric.infDist_le_dist_of_mem (X × {r : ℝ // 0 ≤ r}) m.toPseudoMetricSpace
        (quotientCollapseSet a x lam hlam_pos)
        (y, (⟨0, le_rfl⟩ : {r : ℝ // 0 ≤ r})) (quotientBasePt a) (Or.inl rfl)
      have hdist : @dist _ m.toDist (y, (⟨0, le_rfl⟩ : {r : ℝ // 0 ≤ r})) (quotientBasePt a) =
          dist y a := by
        simp [quotientBasePt, l1ProdMetricSpace_dist_eq]
      rwa [hdist] at h
    · rw [existenceInfFn_apply]
      refine le_ciInf fun n ↦ ?_
      have h := @Metric.infDist_le_dist_of_mem (X × {r : ℝ // 0 ≤ r}) m.toPseudoMetricSpace
        (quotientCollapseSet a x lam hlam_pos)
        (y, (⟨0, le_rfl⟩ : {r : ℝ // 0 ≤ r})) (quotientSeqPt x lam hlam_pos n) (Or.inr ⟨n, rfl⟩)
      have hdist : @dist _ m.toDist (y, (⟨0, le_rfl⟩ : {r : ℝ // 0 ≤ r}))
          (quotientSeqPt x lam hlam_pos n) = lam n + dist y (x n) := by
        simp only [quotientSeqPt, l1ProdMetricSpace_dist_eq, zero_sub, abs_neg,
          abs_of_pos (hlam_pos n), add_comm]
      rwa [hdist] at h
  · rw [@Metric.le_infDist (X × {r : ℝ // 0 ≤ r}) m.toPseudoMetricSpace
      (quotientCollapseSet a x lam hlam_pos) (y, ⟨0, le_rfl⟩) _ hne]
    rintro u (rfl | ⟨n, rfl⟩)
    · have hdist : @dist _ m.toDist (y, (⟨0, le_rfl⟩ : {r : ℝ // 0 ≤ r})) (quotientBasePt a) =
          dist y a := by
        simp [quotientBasePt, l1ProdMetricSpace_dist_eq]
      rw [hdist, existenceGauge_apply]
      exact min_le_left _ _
    · have hdist : @dist _ m.toDist (y, (⟨0, le_rfl⟩ : {r : ℝ // 0 ≤ r}))
          (quotientSeqPt x lam hlam_pos n) = lam n + dist y (x n) := by
        simp only [quotientSeqPt, l1ProdMetricSpace_dist_eq, zero_sub, abs_neg,
          abs_of_pos (hlam_pos n), add_comm]
      rw [hdist, existenceGauge_apply]
      exact (min_le_right _ _).trans (existenceInfFn_le x lam hlam_pos y n)

/-- Equivalence relation on a subset `Z` identifying all points of `F` to a single equivalence
class. -/
@[expose, nolint defsWithUnderscore]
def collapseSetoid {α : Type*} (Z F : Set α) : Setoid Z where
  r u v := u = v ∨ (u.1 ∈ F ∧ v.1 ∈ F)
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := fun h ↦ h.elim (fun h ↦ Or.inl h.symm) (fun ⟨hu, hv⟩ ↦ Or.inr ⟨hv, hu⟩)
      trans := by
        rintro u v w (rfl | ⟨hu, hv⟩) (rfl | ⟨hv', hw⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨hv', hw⟩
        · exact Or.inr ⟨hu, hv⟩
        · exact Or.inr ⟨hu, hw⟩ }

/-- The quotient `Z / F` obtained by collapsing `F` to a single point. -/
@[expose, nolint defsWithUnderscore]
def CollapseQuotient {α : Type*} (Z F : Set α) : Type _ :=
  Quotient (collapseSetoid Z F)

/-- Pre-distance on `Z` inducing the Hausdorff--Ishiki quotient metric on `Z / F`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def hausdorffQuotientPreDist {α : Type*} [PseudoMetricSpace α]
    {Z : Set α} (F : Set α) (u v : Z) : ℝ :=
  min (dist u.1 v.1) (Metric.infDist u.1 F + Metric.infDist v.1 F)

/-- Well-definedness of `hausdorffQuotientPreDist` under the collapse equivalence relation. -/
theorem hausdorffQuotientPreDist_congr {α : Type*} [PseudoMetricSpace α]
    {Z : Set α} (F : Set α) {u u' v v' : Z} (hu : (collapseSetoid Z F).r u u')
    (hv : (collapseSetoid Z F).r v v') :
    hausdorffQuotientPreDist F u v = hausdorffQuotientPreDist F u' v' := by
  have hleft : ∀ a a' b : Z, (collapseSetoid Z F).r a a' →
      hausdorffQuotientPreDist F a b = hausdorffQuotientPreDist F a' b := by
    rintro a a' b (rfl | ⟨ha, ha'⟩)
    · rfl
    · simp only [hausdorffQuotientPreDist, Metric.infDist_zero_of_mem ha,
        Metric.infDist_zero_of_mem ha', zero_add]
      have h1 : Metric.infDist b.1 F ≤ dist a.1 b.1 := by
        rw [dist_comm]
        exact Metric.infDist_le_dist_of_mem ha
      have h2 : Metric.infDist b.1 F ≤ dist a'.1 b.1 := by
        rw [dist_comm]
        exact Metric.infDist_le_dist_of_mem ha'
      rw [min_eq_right h1, min_eq_right h2]
  have hcomm : ∀ a b : Z, hausdorffQuotientPreDist F a b = hausdorffQuotientPreDist F b a := by
    intro a b
    simp only [hausdorffQuotientPreDist, dist_comm, add_comm]
  calc
    hausdorffQuotientPreDist F u v = hausdorffQuotientPreDist F u' v := hleft u u' v hu
    _ = hausdorffQuotientPreDist F v u' := hcomm u' v
    _ = hausdorffQuotientPreDist F v' u' := hleft v v' u' hv
    _ = hausdorffQuotientPreDist F u' v' := hcomm v' u'

/-- The Hausdorff--Ishiki quotient metric on `Z / F` for a nonempty closed subset `F`. -/
@[expose, instance_reducible, nolint defsWithUnderscore]
noncomputable def hausdorffQuotientMetric {α : Type*} [MetricSpace α] (Z F : Set α)
    (hF_ne : F.Nonempty) (hF_closed : IsClosed F) : MetricSpace (CollapseQuotient Z F) where
  dist := Quotient.lift₂ (hausdorffQuotientPreDist F) fun _ _ _ _ hu hv ↦
    hausdorffQuotientPreDist_congr F hu hv
  dist_self q := Quotient.inductionOn q fun u ↦ by
    change min (dist u.1 u.1) (Metric.infDist u.1 F + Metric.infDist u.1 F) = 0
    rw [dist_self]
    exact min_eq_left (add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg)
  dist_comm q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun u v ↦ by
    change min (dist u.1 v.1) (Metric.infDist u.1 F + Metric.infDist v.1 F) =
      min (dist v.1 u.1) (Metric.infDist v.1 F + Metric.infDist u.1 F)
    rw [dist_comm, add_comm]
  dist_triangle q₁ q₂ q₃ := Quotient.inductionOn₃ q₁ q₂ q₃ fun u v w ↦ by
    change min (dist u.1 w.1) (Metric.infDist u.1 F + Metric.infDist w.1 F) ≤
      min (dist u.1 v.1) (Metric.infDist u.1 F + Metric.infDist v.1 F) +
        min (dist v.1 w.1) (Metric.infDist v.1 F + Metric.infDist w.1 F)
    have htri : dist u.1 w.1 ≤ dist u.1 v.1 + dist v.1 w.1 := dist_triangle u.1 v.1 w.1
    have huv : Metric.infDist u.1 F ≤ dist u.1 v.1 + Metric.infDist v.1 F := by
      linarith [Metric.infDist_le_infDist_add_dist (x := u.1) (y := v.1) (s := F)]
    have hwv : Metric.infDist w.1 F ≤ Metric.infDist v.1 F + dist v.1 w.1 := by
      have := Metric.infDist_le_infDist_add_dist (x := w.1) (y := v.1) (s := F)
      rw [dist_comm w.1 v.1] at this
      linarith
    have hv : 0 ≤ Metric.infDist v.1 F := Metric.infDist_nonneg
    rcases le_total (dist u.1 v.1) (Metric.infDist u.1 F + Metric.infDist v.1 F) with h1 | h1 <;>
      rcases le_total (dist v.1 w.1) (Metric.infDist v.1 F + Metric.infDist w.1 F) with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2]
      exact (min_le_left _ _).trans htri
    · rw [min_eq_left h1, min_eq_right h2]
      exact (min_le_right _ _).trans (by linarith)
    · rw [min_eq_right h1, min_eq_left h2]
      exact (min_le_right _ _).trans (by linarith)
    · rw [min_eq_right h1, min_eq_right h2]
      exact (min_le_right _ _).trans (by linarith)
  eq_of_dist_eq_zero {q₁ q₂} := Quotient.inductionOn₂ q₁ q₂ fun u v h ↦ by
    change min (dist u.1 v.1) (Metric.infDist u.1 F + Metric.infDist v.1 F) = 0 at h
    rw [min_eq_iff] at h
    rcases h with ⟨hd, -⟩ | ⟨hinf, -⟩
    · exact Quotient.sound (Or.inl (Subtype.ext (eq_of_dist_eq_zero hd)))
    · have hu0 : Metric.infDist u.1 F = 0 := by
        linarith [Metric.infDist_nonneg (x := u.1) (s := F),
          Metric.infDist_nonneg (x := v.1) (s := F)]
      have hv0 : Metric.infDist v.1 F = 0 := by
        linarith [Metric.infDist_nonneg (x := u.1) (s := F),
          Metric.infDist_nonneg (x := v.1) (s := F)]
      have huF : u.1 ∈ F := by
        by_contra hnot
        have hpos : 0 < Metric.infDist u.1 F :=
          (Metric.infDist_pos_iff_notMem_closure hF_ne).mp (by rwa [hF_closed.closure_eq])
        linarith
      have hvF : v.1 ∈ F := by
        by_contra hnot
        have hpos : 0 < Metric.infDist v.1 F :=
          (Metric.infDist_pos_iff_notMem_closure hF_ne).mp (by rwa [hF_closed.closure_eq])
        linarith
      exact Quotient.sound (Or.inr ⟨huF, hvF⟩)

/-- Distance formula on quotient representatives for `hausdorffQuotientMetric`. -/
theorem hausdorffQuotientMetric_dist_mk {α : Type*} [MetricSpace α] (Z F : Set α)
    (hF_ne : F.Nonempty) (hF_closed : IsClosed F) (u v : Z) :
    @dist (CollapseQuotient Z F) (hausdorffQuotientMetric Z F hF_ne hF_closed).toDist
        (@Quotient.mk Z (collapseSetoid Z F) u) (@Quotient.mk Z (collapseSetoid Z F) v) =
      min (dist u.1 v.1) (Metric.infDist u.1 F + Metric.infDist v.1 F) :=
  rfl

/-- The canonical bijection `y ↦ [(y, 0)]` from `X` onto `Z / F`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def quotientEmbedEquiv {X : Type*} (a : X) (x : ℕ → X) (lam : ℕ → ℝ)
    (hlam_pos : ∀ n, 0 < lam n) :
    X ≃ CollapseQuotient (quotientTotalSet a x lam hlam_pos)
      (quotientCollapseSet a x lam hlam_pos) where
  toFun y := Quotient.mk _ ⟨(y, ⟨0, le_rfl⟩), Or.inl ⟨y, rfl⟩⟩
  invFun q := by
    classical
    exact Quotient.liftOn q
      (fun u ↦ if u.1 ∈ quotientCollapseSet a x lam hlam_pos then a else u.1.1)
      (by
        rintro u v (rfl | ⟨hu, hv⟩)
        · rfl
        · simp [hu, hv])
  left_inv y := by
    classical
    dsimp only
    rw [Quotient.liftOn_mk]
    split_ifs with hy
    · have hmem : (y, (⟨0, le_rfl⟩ : {r : ℝ // 0 ≤ r})) ∈
          quotientCollapseSet a x lam hlam_pos ∩
            (Set.range fun z : X ↦ (z, (⟨0, le_rfl⟩ : {r : ℝ // 0 ≤ r}))) :=
        ⟨hy, ⟨y, rfl⟩⟩
      rw [quotientCollapseSet_inter_zeroSlice, mem_singleton_iff] at hmem
      exact (congrArg Prod.fst hmem).symm
    · rfl
  right_inv q := by
    classical
    refine Quotient.inductionOn q fun u ↦ ?_
    dsimp only
    rw [Quotient.liftOn_mk]
    split_ifs with huF
    · apply Quotient.sound
      exact Or.inr ⟨Or.inl rfl, huF⟩
    · rcases u with ⟨pt, ⟨y, rfl⟩ | hmem⟩
      · rfl
      · exact False.elim (huF hmem)

/-- Pulling back the Hausdorff--Ishiki quotient metric on `Z / F` along `y ↦ [(y, 0)]` recovers
the exact metric `existenceMetric`. -/
theorem quotientEmbedEquiv_dist_eq {X : Type*} [MetricSpace X] (a : X) (x : ℕ → X)
    (hx_inj : Function.Injective x) (hx_ne : ∀ n, x n ≠ a)
    (hx_closed : IsClosed (Set.range x)) (hx_disc : DiscreteTopology (Set.range x))
    (lam : ℕ → ℝ) (hlam_pos : ∀ n, 0 < lam n) (y z : X) :
    @dist (CollapseQuotient (quotientTotalSet a x lam hlam_pos)
          (quotientCollapseSet a x lam hlam_pos))
        (@hausdorffQuotientMetric (X × {r : ℝ // 0 ≤ r}) (l1ProdMetricSpace X)
          (quotientTotalSet a x lam hlam_pos) (quotientCollapseSet a x lam hlam_pos)
          ⟨quotientBasePt a, (Or.inl rfl : quotientBasePt a ∈
            {quotientBasePt a} ∪ Set.range (quotientSeqPt x lam hlam_pos))⟩
          (isClosed_quotientCollapseSet a x hx_inj hx_ne hx_closed hx_disc lam hlam_pos)).toDist
        (quotientEmbedEquiv a x lam hlam_pos y) (quotientEmbedEquiv a x lam hlam_pos z) =
      @dist X (existenceMetric a x hx_inj hx_ne hx_closed hx_disc lam hlam_pos).toDist y z := by
  change min (@dist _ (l1ProdMetricSpace X).toDist
        (y, (⟨0, le_rfl⟩ : {r : ℝ // 0 ≤ r})) (z, (⟨0, le_rfl⟩ : {r : ℝ // 0 ≤ r})))
      (@Metric.infDist (X × {r : ℝ // 0 ≤ r}) (l1ProdMetricSpace X).toPseudoMetricSpace
        (y, ⟨0, le_rfl⟩) (quotientCollapseSet a x lam hlam_pos) +
       @Metric.infDist (X × {r : ℝ // 0 ≤ r}) (l1ProdMetricSpace X).toPseudoMetricSpace
        (z, ⟨0, le_rfl⟩) (quotientCollapseSet a x lam hlam_pos)) =
    @dist X (existenceMetric a x hx_inj hx_ne hx_closed hx_disc lam hlam_pos).toDist y z
  rw [infDist_quotientCollapseSet_eq_existenceGauge a x lam hlam_pos y,
    infDist_quotientCollapseSet_eq_existenceGauge a x lam hlam_pos z,
    existenceMetric_dist_eq]
  have hd : @dist _ (l1ProdMetricSpace X).toDist
      (y, (⟨0, le_rfl⟩ : {r : ℝ // 0 ≤ r})) (z, (⟨0, le_rfl⟩ : {r : ℝ // 0 ≤ r})) =
      dist y z := by
    simp [l1ProdMetricSpace_dist_eq]
  rw [hd]

/-- For any `1`-Lipschitz nonnegative gauge `g : X → ℝ`, the `ℓ¹` product distance from `(y, 0)`
to the gauge graph `F_g = {(z, g(z)) : z ∈ X}` equals `g(y)`. -/
theorem infDist_gaugeGraph_eq {X : Type*} [MetricSpace X] (g : X → ℝ)
    (hg_lip : LipschitzWith 1 g) (hg_nonneg : ∀ z, 0 ≤ g z) (y : X) :
    @Metric.infDist (X × {r : ℝ // 0 ≤ r}) (l1ProdMetricSpace X).toPseudoMetricSpace
        (y, ⟨0, le_rfl⟩) (Set.range fun z : X ↦ (z, ⟨g z, hg_nonneg z⟩)) =
      g y := by
  let m := l1ProdMetricSpace X
  have hne : (Set.range fun z : X ↦ (z, (⟨g z, hg_nonneg z⟩ : {r : ℝ // 0 ≤ r}))).Nonempty :=
    ⟨(y, ⟨g y, hg_nonneg y⟩), y, rfl⟩
  apply le_antisymm
  · have h := @Metric.infDist_le_dist_of_mem (X × {r : ℝ // 0 ≤ r}) m.toPseudoMetricSpace
      (Set.range fun z : X ↦ (z, ⟨g z, hg_nonneg z⟩))
      (y, (⟨0, le_rfl⟩ : {r : ℝ // 0 ≤ r})) (y, ⟨g y, hg_nonneg y⟩) ⟨y, rfl⟩
    have hdist : @dist _ m.toDist (y, (⟨0, le_rfl⟩ : {r : ℝ // 0 ≤ r}))
        (y, ⟨g y, hg_nonneg y⟩) = g y := by
      simp [l1ProdMetricSpace_dist_eq, abs_of_nonneg (hg_nonneg y)]
    rwa [hdist] at h
  · rw [@Metric.le_infDist (X × {r : ℝ // 0 ≤ r}) m.toPseudoMetricSpace
      (Set.range fun z : X ↦ (z, ⟨g z, hg_nonneg z⟩)) (y, ⟨0, le_rfl⟩) _ hne]
    rintro _ ⟨z, rfl⟩
    have hdist : @dist _ m.toDist (y, (⟨0, le_rfl⟩ : {r : ℝ // 0 ≤ r}))
        (z, ⟨g z, hg_nonneg z⟩) = dist y z + g z := by
      simp [l1ProdMetricSpace_dist_eq, abs_of_nonneg (hg_nonneg z)]
    rw [hdist]
    linarith [gauge_sub_le_dist hg_lip y z]

/-! ### Non-vacuity sanity check on `ℝ` -/

private lemma real_nat_seq_inj : Function.Injective (fun n : ℕ ↦ (n + 1 : ℝ)) := by
  intro m n h
  exact Nat.cast_injective (add_right_cancel h)

private lemma real_nat_seq_ne_zero (n : ℕ) : (n + 1 : ℝ) ≠ 0 := by
  positivity

private lemma real_nat_seq_isClosed : IsClosed (Set.range fun n : ℕ ↦ (n + 1 : ℝ)) := by
  refine isClosed_of_seqClosed_metric inferInstance _ fun u w hu hw ↦ ?_
  choose idx hidx using hu
  dsimp only at hidx
  have hw_tendsto := hw
  rw [Metric.tendsto_atTop] at hw
  rcases hw (1 / 2) (by norm_num) with ⟨N, hN⟩
  have hconst : ∀ k ≥ N, idx k = idx N := by
    intro k hk
    have hdist : dist ((idx k : ℝ) + 1) ((idx N : ℝ) + 1) < 1 := by
      calc
        dist ((idx k : ℝ) + 1) ((idx N : ℝ) + 1) = dist (u k) (u N) := by rw [hidx k, hidx N]
        _ ≤ dist (u k) w + dist w (u N) := dist_triangle _ _ _
        _ = dist (u k) w + dist (u N) w := by rw [dist_comm w (u N)]
        _ < 1 / 2 + 1 / 2 := add_lt_add (hN k hk) (hN N le_rfl)
        _ = 1 := by norm_num
    rw [Real.dist_eq] at hdist
    have hdiff : |(idx k : ℝ) - (idx N : ℝ)| < 1 := by
      have : ((idx k : ℝ) + 1) - ((idx N : ℝ) + 1) = (idx k : ℝ) - (idx N : ℝ) := by ring
      rwa [this] at hdist
    have hlt1 : (idx k : ℝ) < (idx N : ℝ) + 1 := by linarith [(abs_lt.mp hdiff).2]
    have hlt2 : (idx N : ℝ) < (idx k : ℝ) + 1 := by linarith [(abs_lt.mp hdiff).1]
    have h1 : idx k < idx N + 1 := by exact_mod_cast hlt1
    have h2 : idx N < idx k + 1 := by exact_mod_cast hlt2
    omega
  have hev : ∀ᶠ k in atTop, u k = (idx N : ℝ) + 1 := by
    rw [eventually_atTop]
    exact ⟨N, fun k hk ↦ by rw [← hidx k, hconst k hk]⟩
  have hw_eq : w = (idx N : ℝ) + 1 :=
    tendsto_nhds_unique hw_tendsto (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  exact ⟨idx N, hw_eq.symm⟩

private lemma real_nat_seq_discrete :
    DiscreteTopology (Set.range fun n : ℕ ↦ (n + 1 : ℝ)) := by
  rw [discreteTopology_iff_isOpen_singleton]
  rintro ⟨_, n, rfl⟩
  rw [Metric.isOpen_iff]
  rintro _ rfl
  refine ⟨1 / 2, by norm_num, ?_⟩
  rintro ⟨_, m, rfl⟩ hm
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hm
  have hdiff : |(m : ℝ) - (n : ℝ)| < 1 / 2 := by
    have : (m + 1 : ℝ) - (n + 1 : ℝ) = (m : ℝ) - (n : ℝ) := by ring
    rwa [this] at hm
  have hlt1 : (m : ℝ) < (n : ℝ) + 1 := by linarith [(abs_lt.mp hdiff).2]
  have hlt2 : (n : ℝ) < (m : ℝ) + 1 := by linarith [(abs_lt.mp hdiff).1]
  have h1 : m < n + 1 := by exact_mod_cast hlt1
  have h2 : n < m + 1 := by exact_mod_cast hlt2
  have hmn : m = n := by omega
  subst hmn
  rfl

/-- Concrete non-vacuity witness on `ℝ` at `a = 0` with `x_n = n + 1` and `λ_n = 1 / (n + 1)`:
`existenceMetric` produces a complete strict one-point localized metrizable coarsening of the
Euclidean topology at `0`. -/
theorem existenceMetric_real_witness :
    ∃ p : MetricSpace ℝ,
      IsStrictLocalizedMetrizableCoarsening inferInstance (0 : ℝ)
        p.toUniformSpace.toTopologicalSpace ∧
      @CompleteSpace ℝ p.toUniformSpace := by
  refine ⟨existenceMetric (0 : ℝ) (fun n : ℕ ↦ (n + 1 : ℝ)) real_nat_seq_inj
    real_nat_seq_ne_zero real_nat_seq_isClosed real_nat_seq_discrete
    (fun n : ℕ ↦ 1 / (n + 1 : ℝ)) (fun _ ↦ by positivity), ?_, ?_⟩
  · exact existenceMetric_isStrictLocalized (0 : ℝ) (fun n : ℕ ↦ (n + 1 : ℝ)) real_nat_seq_inj
      real_nat_seq_ne_zero real_nat_seq_isClosed real_nat_seq_discrete
      (fun n : ℕ ↦ 1 / (n + 1 : ℝ)) (fun _ ↦ by positivity)
      tendsto_one_div_add_atTop_nhds_zero_nat
  · exact hausdorffGaugeMetric_completeSpace _
      (lipschitzWith_existenceGauge (0 : ℝ) (fun n : ℕ ↦ (n + 1 : ℝ))
        (fun n : ℕ ↦ 1 / (n + 1 : ℝ)) (fun _ ↦ by positivity))
      (existenceGauge_nonneg (0 : ℝ) (fun n : ℕ ↦ (n + 1 : ℝ))
        (fun n : ℕ ↦ 1 / (n + 1 : ℝ)) (fun _ ↦ by positivity))
      (existenceGauge_preimage_zero (0 : ℝ) (fun n : ℕ ↦ (n + 1 : ℝ)) real_nat_seq_inj
        real_nat_seq_isClosed real_nat_seq_discrete
        (fun n : ℕ ↦ 1 / (n + 1 : ℝ)) (fun _ ↦ by positivity))

end Papers.arxiv_2609_13827
