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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Papers.arxiv_2609_13827.Basic

import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Continuous Gauges, Standard Cone Metric, and Lattice Order of One-Point Coarsenings

This module formalizes the scalar gauge representation of one-point localized metrizable
coarsenings `ℒ^m_a(τ)` on a metrizable space `(X, τ)`:

1. Continuous gauges `ContinuousGauge τ a` (`𝒢_a(τ)`): continuous functions `s : X → [0, ∞)`
   with `s⁻¹' {0} = {a}`, closed under pointwise `max` and `min`.
2. Bounded metric normalization `unitBoundMetric`: `d₀ / (1 + d₀) ≤ 1` preserves the uniformity,
   topology, and completeness of any metric `d₀`.
3. Standard cone metric `coneMetricSpace` on `MetricCone X = (X × [0, ∞)) / (X × {0})` for a
   metric `d ≤ 1`, and its pullback `gaugeMetric hd hd1 s` along `x ↦ [x, s x]`.
4. Gauge localization `gaugeTop_isLocalized`, open-set characterization `gaugeTop_isOpen_iff`,
   metric independence `gaugeTop_indep_metric`, completeness preservation
   `gaugeMetric_completeSpace`, and surjectivity `gaugeCoarsening_gaugeOfMetric_eq`.
5. Cofinal preorder `gaugePreorder` (`s ≼ t`), order isomorphism `gaugeQuotientOrderIso` from
   `𝒢_a(τ) / ≍` onto `ℒ^m_a(τ)`, distributive lattice structure on `ℒ^m_a(τ)` realized by
   pointwise `max` and `min`, the bundled main theorem `gauge_representation_main`, and the
   two-sequence lattice example on `Unit ⊕ (ℕ ⊕ ℕ)`.

## Main declarations

* `Papers.arxiv_2609_13827.IsContinuousGauge`, `Papers.arxiv_2609_13827.ContinuousGauge`:
  unbundled and bundled continuous gauges vanishing precisely at `a`.
* `Papers.arxiv_2609_13827.unitBoundMetric`: normalized metric `d₀ / (1 + d₀) ≤ 1`.
* `Papers.arxiv_2609_13827.MetricCone`, `Papers.arxiv_2609_13827.coneMetricSpace`:
  standard cone quotient and metric `|r - t| + min r t * d(x, y)` for `d ≤ 1`.
* `Papers.arxiv_2609_13827.gaugeMetric`, `Papers.arxiv_2609_13827.gaugeTop`,
  `Papers.arxiv_2609_13827.gaugeCoarsening`: pullback gauge metric `ρ_s`, topology `τ_s`, and
  bundled coarsening in `LocalizedMetrizableCoarsening τ a`.
* `Papers.arxiv_2609_13827.gaugeMetric_completeSpace`: completeness of `ρ_s` for complete `d ≤ 1`.
* `Papers.arxiv_2609_13827.gaugeOfMetric`, `Papers.arxiv_2609_13827.gaugeTop_gaugeOfMetric_eq`:
  every `σ ∈ ℒ^m_a(τ)` arises from the distance gauge `x ↦ q(x, a)`.
* `Papers.arxiv_2609_13827.gaugePreorder`, `Papers.arxiv_2609_13827.gaugeTop_le_iff`,
  `Papers.arxiv_2609_13827.gaugeQuotientOrderIso`: cofinal order and order isomorphism
  `𝒢_a(τ) / ≍ ≃o ℒ^m_a(τ)`.
* `Papers.arxiv_2609_13827.gaugeCoarsening_maxGauge`,
  `Papers.arxiv_2609_13827.gaugeCoarsening_minGauge`: distributive lattice operations on
  `LocalizedMetrizableCoarsening τ a`.
* `Papers.arxiv_2609_13827.gauge_representation_main`: main gauge representation theorem.
* `Papers.arxiv_2609_13827.TwoSeqSpace`, `Papers.arxiv_2609_13827.twoSeq_incomparable`,
  `Papers.arxiv_2609_13827.twoSeq_sup_eq_top`,
  `Papers.arxiv_2609_13827.twoSeq_inf_homeomorph_onePoint`: example of two incomparable
  localized coarsenings whose join is discrete and whose meet is the one-point compactification.

## Source correspondence

* Theorem 1.2, Equations (1.3)–(1.4)
  (Section 1): `Papers.arxiv_2609_13827.gauge_representation_main`,
  `Papers.arxiv_2609_13827.gaugeMetric_dist`, `Papers.arxiv_2609_13827.gaugeTop_le_iff`.
* Bounded metric normalization remark (Section 3): `Papers.arxiv_2609_13827.unitBoundMetric`,
  `Papers.arxiv_2609_13827.unitBoundMetric_uniformSpace_eq`,
  `Papers.arxiv_2609_13827.unitBoundMetric_completeSpace`.
* Lemma 3.1 and Equation (3.1) (Section 3.1):
  `Papers.arxiv_2609_13827.MetricCone`, `Papers.arxiv_2609_13827.coneDist`,
  `Papers.arxiv_2609_13827.coneMetricSpace`.
* Proposition 3.2,
  Equations (3.2)–(3.3) (Section 3.1): `Papers.arxiv_2609_13827.gaugeMetric_ball_self`,
  `Papers.arxiv_2609_13827.gaugeMetric_local_lower`,
  `Papers.arxiv_2609_13827.gaugeTop_isLocalized`, `Papers.arxiv_2609_13827.gaugeTop_isOpen_iff`,
  `Papers.arxiv_2609_13827.gaugeTop_indep_metric`.
* Proposition 3.3 (Section 3.1):
  `Papers.arxiv_2609_13827.gaugeMetric_completeSpace`.
* Proposition 3.4 (Section 3.1):
  `Papers.arxiv_2609_13827.gaugeOfMetric`,
  `Papers.arxiv_2609_13827.gaugeTop_gaugeOfMetric_eq`,
  `Papers.arxiv_2609_13827.gaugeCoarsening_gaugeOfMetric_eq`.
* Equation (3.4) and Theorem 3.5 (Section 3.2):
  `Papers.arxiv_2609_13827.gaugePreorder`, `Papers.arxiv_2609_13827.gaugeTop_le_iff`,
  `Papers.arxiv_2609_13827.gaugeQuotientOrderIso`.
* Corollary 3.6 and Equation (3.5) (Section 3.2):
  `Papers.arxiv_2609_13827.gaugeCoarsening_maxGauge`,
  `Papers.arxiv_2609_13827.gaugeCoarsening_minGauge`,
  `Papers.arxiv_2609_13827.gaugeCoarsening_distGauge_eq_top`.
* Example 3.7 (Section 3.2):
  `Papers.arxiv_2609_13827.TwoSeqSpace`, `Papers.arxiv_2609_13827.twoSeqGaugeS`,
  `Papers.arxiv_2609_13827.twoSeqGaugeT`, `Papers.arxiv_2609_13827.twoSeq_incomparable`,
  `Papers.arxiv_2609_13827.twoSeq_sup_eq_top`,
  `Papers.arxiv_2609_13827.twoSeq_inf_mem_nhds_iff`,
  `Papers.arxiv_2609_13827.twoSeq_inf_homeomorph_onePoint`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_13827

open Filter Set Topology TopologicalSpace

/-! ### Continuous Gauges (`𝒢_a(τ)`) -/

/-- Unbundled predicate expressing that `s : X → ℝ` is a continuous gauge for `(X, τ)` at `a`:
`s` is `τ`-continuous, takes values in `[0, ∞)`, and satisfies `s⁻¹' {0} = {a}`. -/
@[expose, nolint defsWithUnderscore]
def IsContinuousGauge {X : Type*} (τ : TopologicalSpace X) (a : X) (s : X → ℝ) : Prop :=
  @Continuous X ℝ τ _ s ∧ (∀ x, 0 ≤ s x) ∧ s ⁻¹' {0} = {a}

lemma isContinuousGauge_def {X : Type*} (τ : TopologicalSpace X) (a : X) (s : X → ℝ) :
    IsContinuousGauge τ a s ↔
      @Continuous X ℝ τ _ s ∧ (∀ x, 0 ≤ s x) ∧ s ⁻¹' {0} = {a} := Iff.rfl

@[simp, grind =]
theorem isContinuousGauge_iff {X : Type*} {τ : TopologicalSpace X} {a : X} {s : X → ℝ} :
    IsContinuousGauge τ a s ↔
      @Continuous X ℝ τ _ s ∧ (∀ x, 0 ≤ s x) ∧ s ⁻¹' {0} = {a} := Iff.rfl

/-- Bundled continuous gauge `s ∈ 𝒢_a(τ)` on `(X, τ)` at the distinguished point `a : X`. -/
@[ext] structure ContinuousGauge {X : Type*} (τ : TopologicalSpace X) (a : X) where
  /-- The underlying real-valued function. -/
  toFun : X → ℝ
  /-- Continuity with respect to `τ`. -/
  continuous_toFun : @Continuous X ℝ τ _ toFun
  /-- Nonnegativity everywhere. -/
  nonneg : ∀ x, 0 ≤ toFun x
  /-- Vanishing locus is the singleton `{a}`. -/
  zero_set : toFun ⁻¹' {0} = {a}

attribute [nolint defsWithUnderscore] ContinuousGauge.toFun

namespace ContinuousGauge

@[nolint defsWithUnderscore]
instance {X : Type*} {τ : TopologicalSpace X} {a : X} : FunLike (ContinuousGauge τ a) X ℝ where
  coe s := s.toFun; coe_injective _ _ h := ContinuousGauge.ext h

@[simp, grind =] theorem toFun_eq_coe {X : Type*} {τ : TopologicalSpace X} {a : X}
    (s : ContinuousGauge τ a) (x : X) : s.toFun x = s x := rfl

@[simp] theorem coe_mk {X : Type*} {τ : TopologicalSpace X} {a : X} (f : X → ℝ)
    (hcont : @Continuous X ℝ τ _ f) (hnonneg : ∀ x, 0 ≤ f x) (hzero : f ⁻¹' {0} = {a}) (x : X) :
    (⟨f, hcont, hnonneg, hzero⟩ : ContinuousGauge τ a) x = f x := rfl

theorem isContinuousGauge {X : Type*} {τ : TopologicalSpace X} {a : X}
    (s : ContinuousGauge τ a) : IsContinuousGauge τ a s :=
  ⟨s.continuous_toFun, s.nonneg, s.zero_set⟩

theorem continuous {X : Type*} {τ : TopologicalSpace X} {a : X}
    (s : ContinuousGauge τ a) : @Continuous X ℝ τ _ s := s.continuous_toFun

@[simp, grind =] theorem zero_iff {X : Type*} {τ : TopologicalSpace X} {a : X}
    (s : ContinuousGauge τ a) (x : X) : s x = 0 ↔ x = a := by
  change x ∈ s.toFun ⁻¹' {0} ↔ x = a; rw [s.zero_set]; exact mem_singleton_iff

@[simp, grind =] theorem at_self {X : Type*} {τ : TopologicalSpace X} {a : X}
    (s : ContinuousGauge τ a) : s a = 0 := (s.zero_iff a).mpr rfl

theorem pos_of_ne {X : Type*} {τ : TopologicalSpace X} {a : X}
    (s : ContinuousGauge τ a) {x : X} (hx : x ≠ a) : 0 < s x :=
  lt_of_le_of_ne (s.nonneg x) (fun h ↦ hx ((s.zero_iff x).mp h.symm))

@[simp, grind =] theorem pos_iff_ne {X : Type*} {τ : TopologicalSpace X} {a : X}
    (s : ContinuousGauge τ a) (x : X) : 0 < s x ↔ x ≠ a :=
  ⟨fun h hxa ↦ by subst hxa; simp at h, s.pos_of_ne⟩

end ContinuousGauge

/-- Pointwise maximum of two continuous gauges in `𝒢_a(τ)`. -/
@[expose, nolint defsWithUnderscore] def maxGauge {X : Type*} {τ : TopologicalSpace X} {a : X}
    (s t : ContinuousGauge τ a) : ContinuousGauge τ a where
  toFun x := max (s x) (t x)
  continuous_toFun := by let : TopologicalSpace X := τ; exact s.continuous.max t.continuous
  nonneg x := le_max_of_le_left (s.nonneg x)
  zero_set := by
    ext x; simp only [mem_preimage, mem_singleton_iff]
    refine ⟨fun h ↦ (s.zero_iff x).mp (le_antisymm (h ▸ le_max_left _ _) (s.nonneg x)), ?_⟩
    rintro rfl; simp

lemma maxGauge_def {X : Type*} {τ : TopologicalSpace X} {a : X}
    (s t : ContinuousGauge τ a) : (maxGauge s t : X → ℝ) = fun x ↦ max (s x) (t x) := rfl

@[simp, grind =] theorem maxGauge_apply {X : Type*} {τ : TopologicalSpace X} {a : X}
    (s t : ContinuousGauge τ a) (x : X) : maxGauge s t x = max (s x) (t x) := rfl

/-- Pointwise minimum of two continuous gauges in `𝒢_a(τ)`. -/
@[expose, nolint defsWithUnderscore] def minGauge {X : Type*} {τ : TopologicalSpace X} {a : X}
    (s t : ContinuousGauge τ a) : ContinuousGauge τ a where
  toFun x := min (s x) (t x)
  continuous_toFun := by let : TopologicalSpace X := τ; exact s.continuous.min t.continuous
  nonneg x := le_min (s.nonneg x) (t.nonneg x)
  zero_set := by
    ext x; simp only [mem_preimage, mem_singleton_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
    rcases le_total (s x) (t x) with hle | hle
    · rw [min_eq_left hle] at h; exact (s.zero_iff x).mp h
    · rw [min_eq_right hle] at h; exact (t.zero_iff x).mp h

lemma minGauge_def {X : Type*} {τ : TopologicalSpace X} {a : X}
    (s t : ContinuousGauge τ a) : (minGauge s t : X → ℝ) = fun x ↦ min (s x) (t x) := rfl

@[simp, grind =] theorem minGauge_apply {X : Type*} {τ : TopologicalSpace X} {a : X}
    (s t : ContinuousGauge τ a) (x : X) : minGauge s t x = min (s x) (t x) := rfl

@[nolint defsWithUnderscore]
instance {X : Type*} {τ : TopologicalSpace X} {a : X} : Max (ContinuousGauge τ a) where
  max := maxGauge
@[nolint defsWithUnderscore]
instance {X : Type*} {τ : TopologicalSpace X} {a : X} : Min (ContinuousGauge τ a) where
  min := minGauge

@[simp, grind =] theorem ContinuousGauge.max_apply {X : Type*} {τ : TopologicalSpace X} {a : X}
    (s t : ContinuousGauge τ a) (x : X) : (max s t) x = max (s x) (t x) := rfl

@[simp, grind =] theorem ContinuousGauge.min_apply {X : Type*} {τ : TopologicalSpace X} {a : X}
    (s t : ContinuousGauge τ a) (x : X) : (min s t) x = min (s x) (t x) := rfl

private lemma sublevel_max_eq {X : Type*} {τ : TopologicalSpace X} {a : X}
    (s t : ContinuousGauge τ a) (ε : ℝ) :
    {x | maxGauge s t x < ε} = {x | s x < ε} ∩ {x | t x < ε} := by
  ext x; simp only [mem_ofPred_eq, mem_inter_iff, maxGauge_apply, max_lt_iff]

private lemma sublevel_min_eq {X : Type*} {τ : TopologicalSpace X} {a : X}
    (s t : ContinuousGauge τ a) (ε : ℝ) :
    {x | minGauge s t x < ε} = {x | s x < ε} ∪ {x | t x < ε} := by
  ext x; simp only [mem_ofPred_eq, mem_union, minGauge_apply, min_lt_iff]

/-! ### Bounded Metric Normalization (`d₀ / (1 + d₀) ≤ 1`) -/

/-- Normalization `d₀ / (1 + d₀)` of any metric `d₀` on `X`, yielding a metric bounded by `1`
with the exact same uniformity (and hence the same topology and completeness). -/
@[expose, instance_reducible, nolint defsWithUnderscore]
noncomputable def unitBoundMetric {X : Type*} (d₀ : MetricSpace X) : MetricSpace X where
  dist x y := @dist X d₀.toDist x y / (1 + @dist X d₀.toDist x y)
  dist_self x := by let : MetricSpace X := d₀; simp
  dist_comm x y := by let : MetricSpace X := d₀; simp [dist_comm]
  dist_triangle x y z := by
    let : MetricSpace X := d₀
    have h1 : dist x z / (1 + dist x z) ≤ (dist x y + dist y z) / (1 + (dist x y + dist y z)) := by
      rw [div_le_div_iff₀ (by linarith [dist_nonneg (x := x) (y := z)])
        (by linarith [dist_nonneg (x := x) (y := y), dist_nonneg (x := y) (y := z)])]
      nlinarith [dist_triangle x y z]
    rw [add_div] at h1
    exact h1.trans (add_le_add
      (div_le_div_of_nonneg_left dist_nonneg (by linarith [dist_nonneg (x := x) (y := y)])
        (by linarith [dist_nonneg (x := y) (y := z)]))
      (div_le_div_of_nonneg_left dist_nonneg (by linarith [dist_nonneg (x := y) (y := z)])
        (by linarith [dist_nonneg (x := x) (y := y)])))
  eq_of_dist_eq_zero {x y} h := by
    let : MetricSpace X := d₀
    exact eq_of_dist_eq_zero
      ((div_eq_zero_iff.mp h).resolve_right (by linarith [dist_nonneg (x := x) (y := y)]))
  edist_dist x y := by
    let : MetricSpace X := d₀
    rw [ENNReal.ofReal_eq_coe_nnreal
      (div_nonneg dist_nonneg (by linarith [dist_nonneg (x := x) (y := y)]))]

@[simp, grind =] theorem unitBoundMetric_dist {X : Type*} (d₀ : MetricSpace X) (x y : X) :
    @dist X (unitBoundMetric d₀).toDist x y =
      @dist X d₀.toDist x y / (1 + @dist X d₀.toDist x y) := rfl

theorem unitBoundMetric_le_one {X : Type*} (d₀ : MetricSpace X) (x y : X) :
    @dist X (unitBoundMetric d₀).toDist x y ≤ 1 := by
  let : MetricSpace X := d₀
  rw [unitBoundMetric_dist, div_le_one (by linarith [dist_nonneg (x := x) (y := y)])]; linarith

theorem unitBoundMetric_uniformSpace_eq {X : Type*} (d₀ : MetricSpace X) :
    (unitBoundMetric d₀).toUniformSpace = d₀.toUniformSpace := by
  refine UniformSpace.ext (Filter.ext fun U ↦ ?_)
  rw [@Metric.mem_uniformity_dist X (unitBoundMetric d₀).toPseudoMetricSpace,
    @Metric.mem_uniformity_dist X d₀.toPseudoMetricSpace]
  let : MetricSpace X := d₀; constructor
  · rintro ⟨ε, hε, hU⟩
    refine ⟨min ε (1 / 2), lt_min hε (by norm_num), fun {x y} hxy ↦ hU ?_⟩
    exact lt_of_le_of_lt (div_le_self dist_nonneg (by linarith [dist_nonneg (x := x) (y := y)]))
      (lt_of_lt_of_le hxy (min_le_left _ _))
  · rintro ⟨ε, hε, hU⟩
    refine ⟨ε / (1 + ε), div_pos hε (by linarith), fun {x y} hxy ↦ hU ?_⟩
    rw [unitBoundMetric_dist] at hxy
    rw [div_lt_div_iff₀ (by linarith [dist_nonneg (x := x) (y := y)]) (by linarith)] at hxy
    nlinarith

theorem unitBoundMetric_top_eq {X : Type*} (d₀ : MetricSpace X) :
    (unitBoundMetric d₀).toUniformSpace.toTopologicalSpace =
      d₀.toUniformSpace.toTopologicalSpace := by rw [unitBoundMetric_uniformSpace_eq d₀]

theorem unitBoundMetric_completeSpace {X : Type*} (d₀ : MetricSpace X)
    [@CompleteSpace X d₀.toUniformSpace] :
    @CompleteSpace X (unitBoundMetric d₀).toUniformSpace := by
  rw [unitBoundMetric_uniformSpace_eq d₀]; infer_instance

theorem exists_compatible_metric_le_one {X : Type*} {τ : TopologicalSpace X}
    [@MetrizableSpace X τ] :
    ∃ d : MetricSpace X,
      d.toUniformSpace.toTopologicalSpace = τ ∧ ∀ x y : X, @dist X d.toDist x y ≤ 1 := by
  let : TopologicalSpace X := τ
  exact ⟨unitBoundMetric (metrizableSpaceMetric X), unitBoundMetric_top_eq _,
    unitBoundMetric_le_one _⟩

theorem exists_complete_compatible_metric_le_one {X : Type*} {τ : TopologicalSpace X}
    (d₀ : MetricSpace X) (hd₀ : d₀.toUniformSpace.toTopologicalSpace = τ)
    [@CompleteSpace X d₀.toUniformSpace] :
    ∃ d : MetricSpace X,
      d.toUniformSpace.toTopologicalSpace = τ ∧
        (∀ x y : X, @dist X d.toDist x y ≤ 1) ∧ @CompleteSpace X d.toUniformSpace :=
  ⟨unitBoundMetric d₀, (unitBoundMetric_top_eq d₀).trans hd₀, unitBoundMetric_le_one d₀,
    unitBoundMetric_completeSpace d₀⟩

/-! ### Standard Cone Metric (`Lemma 3.1`) -/

/-- Equivalence relation on `X × [0, ∞)` collapsing `X × {0}` to a single cone vertex. -/
@[expose, nolint defsWithUnderscore] def coneRel (X : Type*) (p q : X × {r : ℝ // 0 ≤ r}) : Prop :=
  (p.2.1 = 0 ∧ q.2.1 = 0) ∨ (p.1 = q.1 ∧ p.2 = q.2)

/-- Setoid on `X × [0, ∞)` defining the metric cone `C(X) = (X × [0, ∞)) / (X × {0})`. -/
@[expose, nolint defsWithUnderscore]
def coneSetoid (X : Type*) : Setoid (X × {r : ℝ // 0 ≤ r}) where
  r := coneRel X
  iseqv :=
    { refl := fun _ ↦ Or.inr ⟨rfl, rfl⟩
      symm := fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)
        (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1.symm, h2.symm⟩)
      trans := by
        rintro p q r (⟨hp0, hq0⟩ | ⟨hpq1, hpq2⟩) (⟨hq0', hr0⟩ | ⟨hqr1, hqr2⟩)
        · exact Or.inl ⟨hp0, hr0⟩
        · exact Or.inl ⟨hp0, (congrArg Subtype.val hqr2).symm.trans hq0⟩
        · exact Or.inl ⟨(congrArg Subtype.val hpq2).trans hq0', hr0⟩
        · exact Or.inr ⟨hpq1.trans hqr1, hpq2.trans hqr2⟩ }

/-- The metric cone `C(X) = (X × [0, ∞)) / (X × {0})`. -/
@[nolint defsWithUnderscore]
abbrev MetricCone (X : Type*) : Type _ := @Quotient (X × {r : ℝ // 0 ≤ r}) (coneSetoid X)

/-- Class `[x, r]` in `MetricCone X` for `x : X` and `r : {r : ℝ // 0 ≤ r}`. -/
@[expose, nolint defsWithUnderscore]
def MetricCone.mk {X : Type*} (x : X) (r : {r : ℝ // 0 ≤ r}) : MetricCone X :=
  Quotient.mk (coneSetoid X) (x, r)

/-- Raw cone distance `|r - t| + min r t * d(x, y)` on representatives in `X × [0, ∞)`. -/
@[expose, nolint defsWithUnderscore]
def coneDistRaw {X : Type*} [MetricSpace X] (p q : X × {r : ℝ // 0 ≤ r}) : ℝ :=
  |p.2.1 - q.2.1| + min p.2.1 q.2.1 * dist p.1 q.1

lemma coneDistRaw_self {X : Type*} [MetricSpace X] (p : X × {r : ℝ // 0 ≤ r}) :
    coneDistRaw p p = 0 := by simp [coneDistRaw]

lemma coneDistRaw_comm {X : Type*} [MetricSpace X] (p q : X × {r : ℝ // 0 ≤ r}) :
    coneDistRaw p q = coneDistRaw q p := by
  simp [coneDistRaw, abs_sub_comm, min_comm, dist_comm]

lemma coneDistRaw_zero_left {X : Type*} [MetricSpace X]
    {p q : X × {r : ℝ // 0 ≤ r}} (hp : p.2.1 = 0) : coneDistRaw p q = q.2.1 := by
  simp [coneDistRaw, hp, min_eq_left q.2.2, abs_of_nonneg q.2.2]

lemma coneDistRaw_zero_right {X : Type*} [MetricSpace X]
    {p q : X × {r : ℝ // 0 ≤ r}} (hq : q.2.1 = 0) : coneDistRaw p q = p.2.1 := by
  rw [coneDistRaw_comm, coneDistRaw_zero_left hq]

lemma coneDistRaw_congr {X : Type*} [MetricSpace X]
    {p₁ p₂ q₁ q₂ : X × {r : ℝ // 0 ≤ r}} (hp : coneRel X p₁ p₂) (hq : coneRel X q₁ q₂) :
    coneDistRaw p₁ q₁ = coneDistRaw p₂ q₂ := by
  have h1 : coneDistRaw p₁ q₁ = coneDistRaw p₂ q₁ := by
    rcases hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
    · rw [coneDistRaw_zero_left hp1, coneDistRaw_zero_left hp2]
    · obtain ⟨_, _⟩ := p₁; obtain ⟨_, _⟩ := p₂; cases hp1; cases hp2; rfl
  have h2 : coneDistRaw p₂ q₁ = coneDistRaw p₂ q₂ := by
    rcases hq with ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩
    · rw [coneDistRaw_zero_right hq1, coneDistRaw_zero_right hq2]
    · obtain ⟨_, _⟩ := q₁; obtain ⟨_, _⟩ := q₂; cases hq1; cases hq2; rfl
  exact h1.trans h2

lemma coneDistRaw_triangle {X : Type*} [MetricSpace X]
    (hd1 : ∀ x y : X, dist x y ≤ 1) (p q s : X × {r : ℝ // 0 ≤ r}) :
    coneDistRaw p s ≤ coneDistRaw p q + coneDistRaw q s := by
  set r := p.2.1; set t := q.2.1; set u := s.2.1; set m := min r u
  have hm_nn : 0 ≤ m := le_min p.2.2 s.2.2
  have hdtri : dist p.1 s.1 ≤ dist p.1 q.1 + dist q.1 s.1 := dist_triangle p.1 q.1 s.1
  by_cases htm : m ≤ t
  · have hmul : m * dist p.1 s.1 ≤ min r t * dist p.1 q.1 + min t u * dist q.1 s.1 :=
      (mul_le_mul_of_nonneg_left hdtri hm_nn).trans ((mul_add m _ _).le.trans (add_le_add
        (mul_le_mul_of_nonneg_right (le_min (min_le_left r u) htm) dist_nonneg)
        (mul_le_mul_of_nonneg_right (le_min htm (min_le_right r u)) dist_nonneg)))
    have habs : |r - u| ≤ |r - t| + |t - u| := abs_sub_le r t u
    dsimp only [coneDistRaw]; linarith
  · push Not at htm
    have htr : t < r := lt_of_lt_of_le htm (min_le_left r u)
    have htu : t < u := lt_of_lt_of_le htm (min_le_right r u)
    have hdsum_le : dist p.1 q.1 + dist q.1 s.1 ≤ 2 := by linarith [hd1 p.1 q.1, hd1 q.1 s.1]
    have hmul : m * dist p.1 s.1 ≤ t * (dist p.1 q.1 + dist q.1 s.1) + 2 * (m - t) := by
      calc m * dist p.1 s.1 ≤ m * (dist p.1 q.1 + dist q.1 s.1) :=
            mul_le_mul_of_nonneg_left hdtri hm_nn
        _ = t * (dist p.1 q.1 + dist q.1 s.1) + (m - t) * (dist p.1 q.1 + dist q.1 s.1) := by ring
        _ ≤ t * (dist p.1 q.1 + dist q.1 s.1) + (m - t) * 2 := by gcongr
        _ = t * (dist p.1 q.1 + dist q.1 s.1) + 2 * (m - t) := by ring
    have habs_id : |r - t| + |t - u| - |r - u| = 2 * (m - t) := by
      rw [abs_of_pos (sub_pos.mpr htr), abs_of_neg (sub_neg.mpr htu), neg_sub]
      rcases le_total r u with hru | hur
      · rw [abs_of_nonpos (sub_nonpos.mpr hru), neg_sub]; have : m = r := min_eq_left hru; linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr hur)]; have : m = u := min_eq_right hur; linarith
    dsimp only [coneDistRaw]; rw [min_eq_right htr.le, min_eq_left htu.le]; linarith

/-- Standard cone distance `δ([x, r], [y, t]) = |r - t| + min r t * d(x, y)` on `MetricCone X`
when `d ≤ 1` (`Lemma 3.1`). -/
@[expose, nolint defsWithUnderscore]
def coneDist {X : Type*} [MetricSpace X] (_hd1 : ∀ x y : X, dist x y ≤ 1) :
    MetricCone X → MetricCone X → ℝ :=
  Quotient.lift₂ coneDistRaw fun _ _ _ _ (hp : coneRel _ _ _) (hq : coneRel _ _ _) ↦
    coneDistRaw_congr hp hq

@[simp, grind =] theorem coneDist_mk {X : Type*} [MetricSpace X] (hd1 : ∀ x y : X, dist x y ≤ 1)
    (x y : X) (r t : {r : ℝ // 0 ≤ r}) :
    coneDist hd1 (MetricCone.mk x r) (MetricCone.mk y t) = |r.1 - t.1| + min r.1 t.1 * dist x y :=
  rfl

/-- Standard cone metric structure on `MetricCone X` for a metric `d ≤ 1` (`Lemma 3.1`). -/
@[expose, instance_reducible, nolint defsWithUnderscore]
def coneMetricSpace {X : Type*} [MetricSpace X] (hd1 : ∀ x y : X, dist x y ≤ 1) :
    MetricSpace (MetricCone X) where
  dist := coneDist hd1
  dist_self u := Quotient.inductionOn (s := coneSetoid X) u coneDistRaw_self
  dist_comm u v :=
    Quotient.inductionOn₂ (s₁ := coneSetoid X) (s₂ := coneSetoid X) u v coneDistRaw_comm
  dist_triangle u v w :=
    Quotient.inductionOn₃ (s₁ := coneSetoid X) (s₂ := coneSetoid X) (s₃ := coneSetoid X)
      u v w (coneDistRaw_triangle hd1)
  eq_of_dist_eq_zero {u v} :=
    Quotient.inductionOn₂ (s₁ := coneSetoid X) (s₂ := coneSetoid X) u v fun p q h ↦ by
      apply Quotient.sound
      change |p.2.1 - q.2.1| + min p.2.1 q.2.1 * dist p.1 q.1 = 0 at h
      have hmul_nn : 0 ≤ min p.2.1 q.2.1 * dist p.1 q.1 :=
        mul_nonneg (le_min p.2.2 q.2.2) (dist_nonneg (x := p.1) (y := q.1))
      have habs0 : |p.2.1 - q.2.1| = 0 := by linarith [abs_nonneg (p.2.1 - q.2.1)]
      have hmul0 : min p.2.1 q.2.1 * dist p.1 q.1 = 0 := by linarith [abs_nonneg (p.2.1 - q.2.1)]
      have hrq : p.2.1 = q.2.1 := sub_eq_zero.mp (abs_eq_zero.mp habs0)
      rcases mul_eq_zero.mp hmul0 with hmin0 | hd0
      · rw [hrq, min_self] at hmin0; exact Or.inl ⟨hrq.trans hmin0, hmin0⟩
      · exact Or.inr ⟨dist_eq_zero.mp hd0, Subtype.ext hrq⟩
  edist_dist u v := by
    have hnonneg : 0 ≤ coneDist hd1 u v :=
      Quotient.inductionOn₂ (s₁ := coneSetoid X) (s₂ := coneSetoid X) u v fun p q ↦
        add_nonneg (abs_nonneg _)
          (mul_nonneg (le_min p.2.2 q.2.2) (dist_nonneg (x := p.1) (y := q.1)))
    rw [ENNReal.ofReal_eq_coe_nnreal hnonneg]

/-! ### Pullback Gauge Metric and Gauge Localization (`Proposition 3.2`) -/

/-- Canonical embedding `x ↦ [x, s x]` of `X` into `MetricCone X` induced by a gauge `s`. -/
@[expose, nolint defsWithUnderscore] def coneEmbed {X : Type*} {τ : TopologicalSpace X} {a : X}
    (s : ContinuousGauge τ a) (x : X) : MetricCone X :=
  MetricCone.mk x ⟨s x, s.nonneg x⟩

theorem coneEmbed_injective {X : Type*} {τ : TopologicalSpace X} {a : X}
    (s : ContinuousGauge τ a) : Function.Injective (coneEmbed s) := by
  intro x y hxy
  rcases Quotient.exact (s := coneSetoid X) hxy with ⟨hx0, hy0⟩ | ⟨hxy', _⟩
  · exact ((s.zero_iff x).mp hx0).trans ((s.zero_iff y).mp hy0).symm
  · exact hxy'

/-- The pullback metric `ρ_s(x, y) = |s x - s y| + min (s x) (s y) * d(x, y)` on `X` induced by a
continuous gauge `s ∈ 𝒢_a(τ)` and a compatible metric `d ≤ 1`. -/
@[expose, instance_reducible, nolint defsWithUnderscore]
def gaugeMetric {X : Type*} {τ : TopologicalSpace X} {a : X} {d : MetricSpace X}
    (_hd : d.toUniformSpace.toTopologicalSpace = τ)
    (hd1 : ∀ x y : X, @dist X d.toDist x y ≤ 1) (s : ContinuousGauge τ a) : MetricSpace X :=
  @MetricSpace.induced X (MetricCone X) (coneEmbed s) (coneEmbed_injective s)
    (@coneMetricSpace X d hd1)

theorem gaugeMetric_dist {X : Type*} {τ : TopologicalSpace X} {a : X} {d : MetricSpace X}
    (hd : d.toUniformSpace.toTopologicalSpace = τ)
    (hd1 : ∀ x y : X, @dist X d.toDist x y ≤ 1) (s : ContinuousGauge τ a) (x y : X) :
    @dist X (gaugeMetric hd hd1 s).toDist x y =
      |s x - s y| + min (s x) (s y) * @dist X d.toDist x y := rfl

/-- The topology `τ_s` induced by the pullback gauge metric `ρ_s`. -/
@[expose, instance_reducible, nolint defsWithUnderscore]
def gaugeTop {X : Type*} {τ : TopologicalSpace X} {a : X} {d : MetricSpace X}
    (hd : d.toUniformSpace.toTopologicalSpace = τ)
    (hd1 : ∀ x y : X, @dist X d.toDist x y ≤ 1) (s : ContinuousGauge τ a) : TopologicalSpace X :=
  (gaugeMetric hd hd1 s).toUniformSpace.toTopologicalSpace

theorem gaugeMetric_dist_self {X : Type*} {τ : TopologicalSpace X} {a : X} {d : MetricSpace X}
    (hd : d.toUniformSpace.toTopologicalSpace = τ)
    (hd1 : ∀ x y : X, @dist X d.toDist x y ≤ 1) (s : ContinuousGauge τ a) (x : X) :
    @dist X (gaugeMetric hd hd1 s).toDist a x = s x := by
  have hsx : 0 ≤ s x := s.nonneg x
  rw [gaugeMetric_dist, s.at_self, zero_sub, abs_neg, abs_of_nonneg hsx,
    min_eq_left hsx, zero_mul, add_zero]

theorem gaugeMetric_dist_self_right {X : Type*} {τ : TopologicalSpace X} {a : X}
    {d : MetricSpace X} (hd : d.toUniformSpace.toTopologicalSpace = τ)
    (hd1 : ∀ x y : X, @dist X d.toDist x y ≤ 1) (s : ContinuousGauge τ a) (x : X) :
    @dist X (gaugeMetric hd hd1 s).toDist x a = s x := by
  rw [@dist_comm X (gaugeMetric hd hd1 s).toPseudoMetricSpace x a, gaugeMetric_dist_self]

/-- Open balls centered at `a` in `ρ_s` are the sublevel sets `{x | s x < ε}`. -/
theorem gaugeMetric_ball_self {X : Type*} {τ : TopologicalSpace X} {a : X} {d : MetricSpace X}
    (hd : d.toUniformSpace.toTopologicalSpace = τ)
    (hd1 : ∀ x y : X, @dist X d.toDist x y ≤ 1) (s : ContinuousGauge τ a) (ε : ℝ) :
    @Metric.ball X (gaugeMetric hd hd1 s).toPseudoMetricSpace a ε = {x | s x < ε} := by
  ext x; let : MetricSpace X := gaugeMetric hd hd1 s
  rw [Metric.mem_ball, gaugeMetric_dist_self_right]; rfl

theorem gaugeMetric_dist_le_add_mul {X : Type*} {τ : TopologicalSpace X} {a : X}
    {d : MetricSpace X} (hd : d.toUniformSpace.toTopologicalSpace = τ)
    (hd1 : ∀ x y : X, @dist X d.toDist x y ≤ 1) (s : ContinuousGauge τ a) (x y : X) :
    @dist X (gaugeMetric hd hd1 s).toDist x y ≤ |s x - s y| + s x * @dist X d.toDist x y := by
  rw [gaugeMetric_dist]
  have hd_nn : 0 ≤ @dist X d.toDist x y := @dist_nonneg X d.toPseudoMetricSpace x y
  linarith [mul_le_mul_of_nonneg_right (min_le_left (s x) (s y)) hd_nn]

/-- Local lower comparison away from `a`: if
`ρ_s(x, y) < s x / 2`, then `(s x / 2) * d(x, y) ≤ ρ_s(x, y)`. -/
theorem gaugeMetric_local_lower {X : Type*} {τ : TopologicalSpace X} {a : X}
    {d : MetricSpace X} (hd : d.toUniformSpace.toTopologicalSpace = τ)
    (hd1 : ∀ x y : X, @dist X d.toDist x y ≤ 1) (s : ContinuousGauge τ a) {x y : X}
    (hlt : @dist X (gaugeMetric hd hd1 s).toDist x y < s x / 2) :
    s x / 2 * @dist X d.toDist x y ≤ @dist X (gaugeMetric hd hd1 s).toDist x y := by
  rw [gaugeMetric_dist] at hlt ⊢
  have hd_nn : 0 ≤ @dist X d.toDist x y := @dist_nonneg X d.toPseudoMetricSpace x y
  have hmin_nn : 0 ≤ min (s x) (s y) := le_min (s.nonneg x) (s.nonneg y)
  have habs_lt : |s x - s y| < s x / 2 := by nlinarith [mul_nonneg hmin_nn hd_nn]
  have hsy_gt : s x / 2 < s y := by linarith [le_abs_self (s x - s y)]
  have hmin_ge : s x / 2 ≤ min (s x) (s y) := le_min (half_le_self (s.nonneg x)) hsy_gt.le
  nlinarith [abs_nonneg (s x - s y), mul_le_mul_of_nonneg_right hmin_ge hd_nn]

/-- The pullback gauge topology `τ_s` is coarser than `τ` (`τ ≤ τ_s`). -/
theorem gaugeTop_le {X : Type*} {τ : TopologicalSpace X} {a : X} {d : MetricSpace X}
    (hd : d.toUniformSpace.toTopologicalSpace = τ)
    (hd1 : ∀ x y : X, @dist X d.toDist x y ≤ 1) (s : ContinuousGauge τ a) :
    τ ≤ gaugeTop hd hd1 s := by
  rw [← @continuous_id_iff_le X τ (gaugeTop hd hd1 s),
    @continuous_iff_continuousAt X X τ (gaugeTop hd hd1 s)]
  intro x
  suffices Tendsto id (@nhds X d.toUniformSpace.toTopologicalSpace x)
      (@nhds X (gaugeTop hd hd1 s) x) by rwa [hd] at this
  let : MetricSpace X := d
  rw [@Metric.tendsto_nhds_nhds X X d.toPseudoMetricSpace
    (gaugeMetric hd hd1 s).toPseudoMetricSpace id x]
  intro ε hε
  have hs_cont : @ContinuousAt X ℝ d.toUniformSpace.toTopologicalSpace _ s x :=
    hd ▸ @Continuous.continuousAt X ℝ τ _ s x s.continuous
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := (Metric.continuousAt_iff.mp hs_cont) (ε / 2) (half_pos hε)
  by_cases hsx : s x = 0
  · refine ⟨δ₁, hδ₁, fun {y} hy ↦ ?_⟩
    change @dist X (gaugeMetric hd hd1 s).toDist y x < ε
    rw [@dist_comm X (gaugeMetric hd hd1 s).toPseudoMetricSpace y x]
    rw [dist_comm] at hy
    have h1 := gaugeMetric_dist_le_add_mul hd hd1 s x y
    rw [hsx, zero_mul, add_zero] at h1
    have h2 : |s x - s y| < ε / 2 := by rw [abs_sub_comm]; exact hδ₁_spec (dist_comm x y ▸ hy)
    rw [hsx] at h2; linarith
  · have hsx_pos : 0 < s x := lt_of_le_of_ne (s.nonneg x) (Ne.symm hsx)
    refine ⟨min δ₁ (ε / (2 * s x)), lt_min hδ₁ (div_pos hε (by positivity)), fun {y} hy ↦ ?_⟩
    change @dist X (gaugeMetric hd hd1 s).toDist y x < ε
    rw [@dist_comm X (gaugeMetric hd hd1 s).toPseudoMetricSpace y x]
    rw [dist_comm] at hy
    have h1 := gaugeMetric_dist_le_add_mul hd hd1 s x y
    have h2 : |s x - s y| < ε / 2 := by
      rw [abs_sub_comm]; exact hδ₁_spec (dist_comm x y ▸ lt_of_lt_of_le hy (min_le_left _ _))
    have h3 : s x * dist x y < ε / 2 := by
      have hy2 : dist x y < ε / (2 * s x) := lt_of_lt_of_le hy (min_le_right _ _)
      rw [lt_div_iff₀ (by positivity)] at hy2; linarith
    linarith

/-- The pullback gauge topology `τ_s` agrees with `τ` on the punctured subspace `X \ {a}`. -/
theorem gaugeTop_induced_compl_eq {X : Type*} {τ : TopologicalSpace X} {a : X}
    {d : MetricSpace X} (hd : d.toUniformSpace.toTopologicalSpace = τ)
    (hd1 : ∀ x y : X, @dist X d.toDist x y ≤ 1) (s : ContinuousGauge τ a) :
    (gaugeTop hd hd1 s).induced ((↑) : ({a}ᶜ : Set X) → X) =
      τ.induced ((↑) : ({a}ᶜ : Set X) → X) := by
  refine le_antisymm ?_ (induced_mono (gaugeTop_le hd hd1 s))
  rw [← @continuous_id_iff_le ({a}ᶜ : Set X)
      ((gaugeTop hd hd1 s).induced ((↑) : ({a}ᶜ : Set X) → X))
      (τ.induced ((↑) : ({a}ᶜ : Set X) → X)),
    @continuous_iff_continuousAt ({a}ᶜ : Set X) ({a}ᶜ : Set X)
      ((gaugeTop hd hd1 s).induced ((↑) : ({a}ᶜ : Set X) → X))
      (τ.induced ((↑) : ({a}ᶜ : Set X) → X))]
  intro ⟨x, hx⟩
  have h1 : @nhds ({a}ᶜ : Set X) ((@gaugeTop X τ a d hd hd1 s).induced Subtype.val) ⟨x, hx⟩ =
      Filter.comap Subtype.val (@nhds X (@gaugeTop X τ a d hd hd1 s) x) := by
    let : TopologicalSpace X := gaugeTop hd hd1 s; exact nhds_induced _ _
  have h2 : @nhds ({a}ᶜ : Set X) (τ.induced Subtype.val) ⟨x, hx⟩ =
      Filter.comap Subtype.val (@nhds X τ x) := by
    let : TopologicalSpace X := τ; exact nhds_induced _ _
  change Tendsto id (@nhds ({a}ᶜ : Set X)
      ((@gaugeTop X τ a d hd hd1 s).induced Subtype.val) ⟨x, hx⟩)
    (@nhds ({a}ᶜ : Set X) (τ.induced Subtype.val) ⟨x, hx⟩)
  rw [h1, h2, tendsto_comap_iff]
  have hcomp : @Tendsto X X id (@nhds X (@gaugeTop X τ a d hd hd1 s) x) (@nhds X τ x) := by
    have heq : @nhds X τ x = @nhds X d.toUniformSpace.toTopologicalSpace x := by rw [hd]
    rw [heq, @Metric.tendsto_nhds_nhds X X (gaugeMetric hd hd1 s).toPseudoMetricSpace
      d.toPseudoMetricSpace id x]
    intro ε hε; have hsx_pos : 0 < s x := s.pos_of_ne hx
    refine ⟨min (s x / 2) ((s x / 2) * ε), lt_min (half_pos hsx_pos) (by positivity),
      fun {y} hy ↦ ?_⟩
    have hy1 : @dist X (gaugeMetric hd hd1 s).toDist x y < s x / 2 := by
      rw [@dist_comm X (gaugeMetric hd hd1 s).toPseudoMetricSpace x y]
      exact lt_of_lt_of_le hy (min_le_left _ _)
    have hy2 : @dist X (gaugeMetric hd hd1 s).toDist x y < (s x / 2) * ε := by
      rw [@dist_comm X (gaugeMetric hd hd1 s).toPseudoMetricSpace x y]
      exact lt_of_lt_of_le hy (min_le_right _ _)
    change @dist X d.toDist y x < ε
    rw [@dist_comm X d.toPseudoMetricSpace y x]
    exact lt_of_mul_lt_mul_left
      (lt_of_le_of_lt (@gaugeMetric_local_lower X τ a d hd hd1 s x y hy1) hy2) (by positivity)
  exact hcomp.comp tendsto_comap

/-- For every continuous gauge `s ∈ 𝒢_a(τ)`, the pullback topology `τ_s` is a one-point localized
metrizable coarsening of `τ` at `a` (`Proposition 3.2`). -/
theorem gaugeTop_isLocalized {X : Type*} {τ : TopologicalSpace X} {a : X} {d : MetricSpace X}
    (hd : d.toUniformSpace.toTopologicalSpace = τ)
    (hd1 : ∀ x y : X, @dist X d.toDist x y ≤ 1)
    (s : ContinuousGauge τ a) :
    IsLocalizedMetrizableCoarsening τ a (gaugeTop hd hd1 s) := by
  have hmet : @MetrizableSpace X (gaugeTop hd hd1 s) := by
    let : MetricSpace X := gaugeMetric hd hd1 s; infer_instance
  exact ⟨hmet, gaugeTop_le hd hd1 s, gaugeTop_induced_compl_eq hd hd1 s⟩

/-- Bundled one-point localized metrizable coarsening `τ_s ∈ ℒ^m_a(τ)` induced by `s ∈ 𝒢_a(τ)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def gaugeCoarsening {X : Type*} {τ : TopologicalSpace X} {a : X} {d : MetricSpace X}
    (hd : d.toUniformSpace.toTopologicalSpace = τ)
    (hd1 : ∀ x y : X, @dist X d.toDist x y ≤ 1)
    (s : ContinuousGauge τ a) : LocalizedMetrizableCoarsening τ a where
  top := gaugeTop hd hd1 s
  isLocalized := gaugeTop_isLocalized hd hd1 s

@[simp, grind =]
theorem gaugeCoarsening_top {X : Type*} {τ : TopologicalSpace X} {a : X} {d : MetricSpace X}
    (hd : d.toUniformSpace.toTopologicalSpace = τ)
    (hd1 : ∀ x y : X, @dist X d.toDist x y ≤ 1)
    (s : ContinuousGauge τ a) :
    (gaugeCoarsening hd hd1 s).top = gaugeTop hd hd1 s := rfl

/-- Explicit description of `τ_s`-open sets (`Proposition 3.2`). -/
theorem gaugeTop_isOpen_iff {X : Type*} {τ : TopologicalSpace X} {a : X} {d : MetricSpace X}
    (hd : d.toUniformSpace.toTopologicalSpace = τ)
    (hd1 : ∀ x y : X, @dist X d.toDist x y ≤ 1)
    (s : ContinuousGauge τ a) (U : Set X) :
    IsOpen[gaugeTop hd hd1 s] U ↔
      IsOpen[τ] U ∧ (a ∉ U ∨ (a ∈ U ∧ ∃ ε > 0, {x | s x < ε} ⊆ U)) := by
  have hloc := gaugeTop_isLocalized hd hd1 s; constructor
  · intro hU; refine ⟨hloc.isOpen_of_isOpen hU, ?_⟩
    by_cases ha : a ∈ U
    · right; refine ⟨ha, ?_⟩
      have hmem : U ∈ @nhds X (gaugeTop hd hd1 s) a :=
        @IsOpen.mem_nhds X (gaugeTop hd hd1 s) a U hU ha
      let : MetricSpace X := gaugeMetric hd hd1 s; rw [Metric.mem_nhds_iff] at hmem
      simpa only [gaugeMetric_ball_self hd hd1 s] using hmem
    · exact Or.inl ha
  · rintro ⟨hU_tau, ha | ⟨ha, ε, hε, hsub⟩⟩
    · exact (hloc.isOpen_iff_of_notMem ha).mpr hU_tau
    · rw [@isOpen_iff_mem_nhds X (gaugeTop hd hd1 s)]; intro x hxU
      rcases eq_or_ne x a with rfl | hxa
      · let : MetricSpace X := gaugeMetric hd hd1 s; rw [Metric.mem_nhds_iff]
        exact ⟨ε, hε, by rwa [gaugeMetric_ball_self hd hd1 s ε]⟩
      · rw [hloc.nhds_eq_of_ne hxa]; exact @IsOpen.mem_nhds X τ x U hU_tau hxU

/-- Neighborhood characterization at `a` in `τ_s`. -/
theorem gaugeTop_mem_nhds_self_iff {X : Type*} {τ : TopologicalSpace X} {a : X}
    {d : MetricSpace X} (hd : d.toUniformSpace.toTopologicalSpace = τ)
    (hd1 : ∀ x y : X, @dist X d.toDist x y ≤ 1)
    (s : ContinuousGauge τ a) (U : Set X) :
    U ∈ @nhds X (gaugeTop hd hd1 s) a ↔ ∃ ε > 0, {x | s x < ε} ⊆ U := by
  let : MetricSpace X := gaugeMetric hd hd1 s
  rw [Metric.mem_nhds_iff]; simp only [gaugeMetric_ball_self hd hd1 s]

/-- Independence of `τ_s` from the choice of compatible metric `d ≤ 1` (`Proposition 3.2`). -/
theorem gaugeTop_indep_metric {X : Type*} {τ : TopologicalSpace X} {a : X}
    {d₁ d₂ : MetricSpace X}
    (hd₁ : d₁.toUniformSpace.toTopologicalSpace = τ)
    (hd1₁ : ∀ x y : X, @dist X d₁.toDist x y ≤ 1)
    (hd₂ : d₂.toUniformSpace.toTopologicalSpace = τ)
    (hd1₂ : ∀ x y : X, @dist X d₂.toDist x y ≤ 1)
    (s : ContinuousGauge τ a) :
    gaugeTop hd₁ hd1₁ s = gaugeTop hd₂ hd1₂ s := by
  ext U; rw [gaugeTop_isOpen_iff hd₁ hd1₁ s U, gaugeTop_isOpen_iff hd₂ hd1₂ s U]

theorem gaugeCoarsening_indep_metric {X : Type*} {τ : TopologicalSpace X} {a : X}
    {d₁ d₂ : MetricSpace X}
    (hd₁ : d₁.toUniformSpace.toTopologicalSpace = τ)
    (hd1₁ : ∀ x y : X, @dist X d₁.toDist x y ≤ 1)
    (hd₂ : d₂.toUniformSpace.toTopologicalSpace = τ)
    (hd1₂ : ∀ x y : X, @dist X d₂.toDist x y ≤ 1)
    (s : ContinuousGauge τ a) :
    gaugeCoarsening hd₁ hd1₁ s = gaugeCoarsening hd₂ hd1₂ s :=
  LocalizedMetrizableCoarsening.ext (gaugeTop_indep_metric hd₁ hd1₁ hd₂ hd1₂ s)

/-- The canonical distance gauge `x ↦ d(x, a)` associated with a compatible metric `d`. -/
@[expose, nolint defsWithUnderscore] def distGauge {X : Type*} {τ : TopologicalSpace X} (a : X)
    {d : MetricSpace X} (hd : d.toUniformSpace.toTopologicalSpace = τ) :
    ContinuousGauge τ a where
  toFun x := @dist X d.toDist x a
  continuous_toFun := by
    have hcont : @Continuous X ℝ d.toUniformSpace.toTopologicalSpace _
        (fun x ↦ @dist X d.toDist x a) :=
      @Continuous.dist X X d.toPseudoMetricSpace d.toUniformSpace.toTopologicalSpace
        id (fun _ ↦ a) (@continuous_id X d.toUniformSpace.toTopologicalSpace)
        (@continuous_const X X d.toUniformSpace.toTopologicalSpace
          d.toUniformSpace.toTopologicalSpace a)
    rwa [hd] at hcont
  nonneg x := @dist_nonneg X d.toPseudoMetricSpace x a
  zero_set := by ext x; simp [@dist_eq_zero X d x a]

@[simp, grind =] theorem distGauge_apply {X : Type*} {τ : TopologicalSpace X} (a : X)
    {d : MetricSpace X} (hd : d.toUniformSpace.toTopologicalSpace = τ) (x : X) :
    distGauge a hd x = @dist X d.toDist x a := rfl

/-- The distance gauge `x ↦ d(x, a)` recovers the ambient topology `τ` itself (`Corollary 3.6`). -/
theorem gaugeTop_distGauge_eq {X : Type*} {τ : TopologicalSpace X} {a : X}
    {d : MetricSpace X} (hd : d.toUniformSpace.toTopologicalSpace = τ)
    (hd1 : ∀ x y : X, @dist X d.toDist x y ≤ 1) :
    gaugeTop hd hd1 (distGauge a hd) = τ := by
  ext U; rw [gaugeTop_isOpen_iff hd hd1 (distGauge a hd) U]
  refine ⟨fun h ↦ h.1, fun hU ↦ ⟨hU, ?_⟩⟩
  by_cases ha : a ∈ U
  · right; refine ⟨ha, ?_⟩
    have hmem : U ∈ @nhds X d.toUniformSpace.toTopologicalSpace a := by
      rw [hd]; exact @IsOpen.mem_nhds X τ a U hU ha
    let : MetricSpace X := d; rw [Metric.mem_nhds_iff] at hmem
    obtain ⟨ε, hε, hsub⟩ := hmem; exact ⟨ε, hε, fun x hx ↦ hsub (Metric.mem_ball.mpr hx)⟩
  · exact Or.inl ha

theorem gaugeCoarsening_distGauge_eq_top {X : Type*} {τ : TopologicalSpace X} [@MetrizableSpace X τ]
    {a : X} {d : MetricSpace X} (hd : d.toUniformSpace.toTopologicalSpace = τ)
    (hd1 : ∀ x y : X, @dist X d.toDist x y ≤ 1) :
    gaugeCoarsening hd hd1 (distGauge a hd) = (⊤ : LocalizedMetrizableCoarsening τ a) :=
  LocalizedMetrizableCoarsening.ext (gaugeTop_distGauge_eq hd hd1)

/-! ### Completeness of the Specified Cone Metric (`Proposition 3.3`) -/

/-- If `d ≤ 1` is complete and `s ∈ 𝒢_a(τ)`, then the pullback cone metric `ρ_s` is complete
(`Proposition 3.3`). -/
theorem gaugeMetric_completeSpace {X : Type*} {τ : TopologicalSpace X} {a : X}
    {d : MetricSpace X} (hd : d.toUniformSpace.toTopologicalSpace = τ)
    (hd1 : ∀ x y : X, @dist X d.toDist x y ≤ 1)
    (s : ContinuousGauge τ a) [@CompleteSpace X d.toUniformSpace] :
    @CompleteSpace X (gaugeMetric hd hd1 s).toUniformSpace := by
  let : MetricSpace X := gaugeMetric hd hd1 s
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hs_cauchy : CauchySeq (fun k ↦ s (u k)) := by
    rw [Metric.cauchySeq_iff] at hu ⊢; intro ε hε; obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdist := hN m hm n hn; rw [gaugeMetric_dist] at hdist
    have hmul_nn : 0 ≤ min (s (u m)) (s (u n)) * @dist X d.toDist (u m) (u n) :=
      mul_nonneg (le_min (s.nonneg _) (s.nonneg _)) (@dist_nonneg X d.toPseudoMetricSpace _ _)
    rw [Real.dist_eq]; linarith
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hs_cauchy
  have hL_nn : 0 ≤ L := ge_of_tendsto' hL fun k ↦ s.nonneg (u k)
  rcases eq_or_lt_of_le hL_nn with rfl | hL_pos
  · refine ⟨a, ?_⟩; rw [tendsto_iff_dist_tendsto_zero]
    have heq : (fun k ↦ dist (u k) a) = fun k ↦ s (u k) :=
      funext fun k ↦ gaugeMetric_dist_self_right hd hd1 s (u k)
    rwa [heq]
  · have hev : ∀ᶠ k in atTop, L / 2 ≤ s (u k) := hL.eventually (Ici_mem_nhds (half_lt_self hL_pos))
    have hd_cauchy : @CauchySeq X ℕ d.toUniformSpace _ u := by
      rw [@Metric.cauchySeq_iff X ℕ d.toPseudoMetricSpace _ _ u]; intro ε hε
      rw [Metric.cauchySeq_iff] at hu
      obtain ⟨N₁, hN₁⟩ := hu ((L / 2) * ε) (by positivity)
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hev
      refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
      have hdist := hN₁ m (le_trans (le_max_left _ _) hm) n (le_trans (le_max_left _ _) hn)
      rw [gaugeMetric_dist] at hdist
      have hmin : L / 2 ≤ min (s (u m)) (s (u n)) :=
        le_min (hN₂ m (le_trans (le_max_right _ _) hm)) (hN₂ n (le_trans (le_max_right _ _) hn))
      have hd_nn : 0 ≤ @dist X d.toDist (u m) (u n) := @dist_nonneg X d.toPseudoMetricSpace _ _
      have hmul : (L / 2) * @dist X d.toDist (u m) (u n) < (L / 2) * ε := by
        nlinarith [abs_nonneg (s (u m) - s (u n)), mul_le_mul_of_nonneg_right hmin hd_nn]
      exact lt_of_mul_lt_mul_left hmul (by positivity)
    obtain ⟨y, hy⟩ := @cauchySeq_tendsto_of_complete X ℕ d.toUniformSpace _ _ u hd_cauchy
    have hy_tau : Tendsto u atTop (@nhds X τ y) := hd ▸ hy
    exact ⟨y, hy_tau.mono_right (nhds_mono (gaugeTop_le hd hd1 s))⟩

/-! ### Representation of Localized Coarsenings by Gauges (`Proposition 3.4`) -/

/-- Distance-to-`a` continuous gauge `x ↦ q(x, a)` associated with any compatible metric `q`
for a localized metrizable coarsening `σ ∈ ℒ^m_a(τ)` (`Proposition 3.4`). -/
@[expose, nolint defsWithUnderscore] def gaugeOfMetric {X : Type*} {τ : TopologicalSpace X} {a : X}
    (σ : LocalizedMetrizableCoarsening τ a) (q : MetricSpace X)
    (hq : q.toUniformSpace.toTopologicalSpace = σ.top) : ContinuousGauge τ a where
  toFun x := @dist X q.toDist x a
  continuous_toFun := by
    have hcont_q : @Continuous X ℝ q.toUniformSpace.toTopologicalSpace _
        (fun x ↦ @dist X q.toDist x a) :=
      @Continuous.dist X X q.toPseudoMetricSpace q.toUniformSpace.toTopologicalSpace
        id (fun _ ↦ a) (@continuous_id X q.toUniformSpace.toTopologicalSpace)
        (@continuous_const X X q.toUniformSpace.toTopologicalSpace
          q.toUniformSpace.toTopologicalSpace a)
    rw [hq] at hcont_q
    exact ⟨fun U hU ↦ σ.isLocalized.isOpen_of_isOpen
      (@Continuous.isOpen_preimage X ℝ σ.top _ (fun x ↦ @dist X q.toDist x a) hcont_q U hU)⟩
  nonneg x := @dist_nonneg X q.toPseudoMetricSpace x a
  zero_set := by ext x; simp [@dist_eq_zero X q x a]

@[simp, grind =] theorem gaugeOfMetric_apply {X : Type*} {τ : TopologicalSpace X} {a : X}
    (σ : LocalizedMetrizableCoarsening τ a) (q : MetricSpace X)
    (hq : q.toUniformSpace.toTopologicalSpace = σ.top) (x : X) :
    gaugeOfMetric σ q hq x = @dist X q.toDist x a := rfl

/-- Every localized metrizable coarsening `σ ∈ ℒ^m_a(τ)` coincides with `τ_{q(·, a)}` for any
compatible metric `q` of `σ` (`Proposition 3.4`). -/
theorem gaugeTop_gaugeOfMetric_eq {X : Type*} {τ : TopologicalSpace X} {a : X}
    {d : MetricSpace X} (hd : d.toUniformSpace.toTopologicalSpace = τ)
    (hd1 : ∀ x y : X, @dist X d.toDist x y ≤ 1)
    (σ : LocalizedMetrizableCoarsening τ a) (q : MetricSpace X)
    (hq : q.toUniformSpace.toTopologicalSpace = σ.top) :
    gaugeTop hd hd1 (gaugeOfMetric σ q hq) = σ.top := by
  ext U; rw [gaugeTop_isOpen_iff hd hd1 (gaugeOfMetric σ q hq) U]; constructor
  · rintro ⟨hU_tau, ha | ⟨ha, ε, hε, hsub⟩⟩
    · exact (σ.isLocalized.isOpen_iff_of_notMem ha).mpr hU_tau
    · rw [@isOpen_iff_mem_nhds X σ.top]; intro x hxU
      rcases eq_or_ne x a with rfl | hxa
      · have hnhds : U ∈ @nhds X q.toUniformSpace.toTopologicalSpace x := by
          let : MetricSpace X := q; rw [Metric.mem_nhds_iff]
          exact ⟨ε, hε, fun y hy ↦ hsub (Metric.mem_ball.mp hy)⟩
        rwa [hq] at hnhds
      · rw [σ.isLocalized.nhds_eq_of_ne hxa]; exact @IsOpen.mem_nhds X τ x U hU_tau hxU
  · intro hU_sig; refine ⟨σ.isLocalized.isOpen_of_isOpen hU_sig, ?_⟩
    by_cases ha : a ∈ U
    · right; refine ⟨ha, ?_⟩
      have hmem : U ∈ @nhds X q.toUniformSpace.toTopologicalSpace a := by
        rw [hq]; exact @IsOpen.mem_nhds X σ.top a U hU_sig ha
      let : MetricSpace X := q; rw [Metric.mem_nhds_iff] at hmem
      obtain ⟨ε, hε, hsub⟩ := hmem; exact ⟨ε, hε, fun x hx ↦ hsub (Metric.mem_ball.mpr hx)⟩
    · exact Or.inl ha

theorem gaugeCoarsening_gaugeOfMetric_eq {X : Type*} {τ : TopologicalSpace X} {a : X}
    {d : MetricSpace X} (hd : d.toUniformSpace.toTopologicalSpace = τ)
    (hd1 : ∀ x y : X, @dist X d.toDist x y ≤ 1)
    (σ : LocalizedMetrizableCoarsening τ a) (q : MetricSpace X)
    (hq : q.toUniformSpace.toTopologicalSpace = σ.top) :
    gaugeCoarsening hd hd1 (gaugeOfMetric σ q hq) = σ :=
  LocalizedMetrizableCoarsening.ext (gaugeTop_gaugeOfMetric_eq hd hd1 σ q hq)

theorem exists_gauge_eq {X : Type*} {τ : TopologicalSpace X} {a : X}
    {d : MetricSpace X} (hd : d.toUniformSpace.toTopologicalSpace = τ)
    (hd1 : ∀ x y : X, @dist X d.toDist x y ≤ 1)
    (σ : LocalizedMetrizableCoarsening τ a) :
    ∃ s : ContinuousGauge τ a, gaugeCoarsening hd hd1 s = σ := by
  let : TopologicalSpace X := σ.top; have : MetrizableSpace X := σ.metrizableSpace
  exact ⟨gaugeOfMetric σ (metrizableSpaceMetric X) rfl,
    gaugeCoarsening_gaugeOfMetric_eq hd hd1 σ (metrizableSpaceMetric X) rfl⟩

/-! ### Cofinal Preorder, Order Isomorphism, and Distributive Lattice -/

/-- Cofinal sublevel preorder `s ≼ t` on `𝒢_a(τ)`. -/
@[expose, nolint defsWithUnderscore] def gaugePreorder {X : Type*} {τ : TopologicalSpace X} {a : X}
    (s t : ContinuousGauge τ a) : Prop :=
  ∀ ε > 0, ∃ δ > 0, {x | t x < δ} ⊆ {x | s x < ε}

lemma gaugePreorder_def {X : Type*} {τ : TopologicalSpace X} {a : X}
    (s t : ContinuousGauge τ a) :
    gaugePreorder s t ↔ ∀ ε > 0, ∃ δ > 0, {x | t x < δ} ⊆ {x | s x < ε} := Iff.rfl

lemma gaugePreorder_refl {X : Type*} {τ : TopologicalSpace X} {a : X}
    (s : ContinuousGauge τ a) : gaugePreorder s s := fun ε hε ↦ ⟨ε, hε, Subset.rfl⟩

lemma gaugePreorder_trans {X : Type*} {τ : TopologicalSpace X} {a : X}
    {s t u : ContinuousGauge τ a} (hst : gaugePreorder s t) (htu : gaugePreorder t u) :
    gaugePreorder s u := fun ε hε ↦ by
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := hst ε hε; obtain ⟨δ₂, hδ₂, hsub₂⟩ := htu δ₁ hδ₁
  exact ⟨δ₂, hδ₂, hsub₂.trans hsub₁⟩

@[nolint defsWithUnderscore]
instance {X : Type*} {τ : TopologicalSpace X} {a : X} : Preorder (ContinuousGauge τ a) where
  le := gaugePreorder; le_refl := gaugePreorder_refl; le_trans _ _ _ := gaugePreorder_trans

/-- Mutual cofinality equivalence `s ≍ t` on `ContinuousGauge τ a`. -/
@[expose, nolint defsWithUnderscore] def gaugeEquiv {X : Type*} {τ : TopologicalSpace X} {a : X}
    (s t : ContinuousGauge τ a) : Prop :=
  gaugePreorder s t ∧ gaugePreorder t s

/-- Setoid on `ContinuousGauge τ a` induced by mutual cofinality `s ≍ t`. -/
@[expose, nolint defsWithUnderscore]
def gaugeSetoid {X : Type*} (τ : TopologicalSpace X) (a : X) : Setoid (ContinuousGauge τ a) where
  r := gaugeEquiv
  iseqv :=
    { refl := fun s ↦ ⟨gaugePreorder_refl s, gaugePreorder_refl s⟩
      symm := fun h ↦ ⟨h.2, h.1⟩
      trans := fun h₁₂ h₂₃ ↦ ⟨gaugePreorder_trans h₁₂.1 h₂₃.1, gaugePreorder_trans h₂₃.2 h₁₂.2⟩ }

/-- Order characterization (Equation (1.4), `Theorem 3.5`): `τ_s ⊆ τ_t` if and only if
`s ≼ t`. -/
theorem gaugeTop_le_iff {X : Type*} {τ : TopologicalSpace X} {a : X}
    {d : MetricSpace X} (hd : d.toUniformSpace.toTopologicalSpace = τ)
    (hd1 : ∀ x y : X, @dist X d.toDist x y ≤ 1) (s t : ContinuousGauge τ a) :
    gaugeTop hd hd1 t ≤ gaugeTop hd hd1 s ↔ gaugePreorder s t := by
  constructor
  · intro hle ε hε
    have hopen : IsOpen[gaugeTop hd hd1 s] {x | s x < ε} := by
      rw [← gaugeMetric_ball_self hd hd1 s ε]
      exact @Metric.isOpen_ball X (gaugeMetric hd hd1 s).toPseudoMetricSpace a ε
    exact (gaugeTop_mem_nhds_self_iff hd hd1 t _).mp
      (@IsOpen.mem_nhds X (gaugeTop hd hd1 t) a _ (hle _ hopen) (by simp [hε]))
  · intro hpre U hU; rw [gaugeTop_isOpen_iff hd hd1 s U] at hU; rw [gaugeTop_isOpen_iff hd hd1 t U]
    rcases hU with ⟨hU_tau, ha | ⟨ha, ε, hε, hsub⟩⟩
    · exact ⟨hU_tau, Or.inl ha⟩
    · obtain ⟨δ, hδ, hsub_δ⟩ := hpre ε hε
      exact ⟨hU_tau, Or.inr ⟨ha, δ, hδ, hsub_δ.trans hsub⟩⟩

theorem gaugeCoarsening_le_iff {X : Type*} {τ : TopologicalSpace X} {a : X}
    {d : MetricSpace X} (hd : d.toUniformSpace.toTopologicalSpace = τ)
    (hd1 : ∀ x y : X, @dist X d.toDist x y ≤ 1) (s t : ContinuousGauge τ a) :
    gaugeCoarsening hd hd1 s ≤ gaugeCoarsening hd hd1 t ↔ gaugePreorder s t :=
  gaugeTop_le_iff hd hd1 s t

theorem gaugeCoarsening_eq_iff {X : Type*} {τ : TopologicalSpace X} {a : X}
    {d : MetricSpace X} (hd : d.toUniformSpace.toTopologicalSpace = τ)
    (hd1 : ∀ x y : X, @dist X d.toDist x y ≤ 1) (s t : ContinuousGauge τ a) :
    gaugeCoarsening hd hd1 s = gaugeCoarsening hd hd1 t ↔ gaugeEquiv s t := by
  rw [le_antisymm_iff, gaugeCoarsening_le_iff, gaugeCoarsening_le_iff]; rfl

/-- Induced partial order on the quotient `𝒢_a(τ) / ≍`. -/
@[expose, reducible, nolint defsWithUnderscore]
def gaugeQuotientLE {X : Type*} {τ : TopologicalSpace X} {a : X} :
    Quotient (gaugeSetoid τ a) → Quotient (gaugeSetoid τ a) → Prop :=
  Quotient.lift₂ gaugePreorder fun _ _ _ _ (h₁ : gaugeEquiv _ _) (h₂ : gaugeEquiv _ _) ↦
    propext ⟨fun h ↦ gaugePreorder_trans h₁.2 (gaugePreorder_trans h h₂.1),
      fun h ↦ gaugePreorder_trans h₁.1 (gaugePreorder_trans h h₂.2)⟩

@[nolint defsWithUnderscore] instance {X : Type*} (τ : TopologicalSpace X) (a : X) :
    PartialOrder (Quotient (gaugeSetoid τ a)) where
  le := gaugeQuotientLE
  le_refl u := Quotient.inductionOn (s := gaugeSetoid τ a) u gaugePreorder_refl
  le_trans u v w := Quotient.inductionOn₃ (s₁ := gaugeSetoid τ a) (s₂ := gaugeSetoid τ a)
    (s₃ := gaugeSetoid τ a) u v w fun _ _ _ ↦ gaugePreorder_trans
  le_antisymm u v := Quotient.inductionOn₂ (s₁ := gaugeSetoid τ a) (s₂ := gaugeSetoid τ a)
    u v fun _ _ h₁ h₂ ↦ Quotient.sound (show gaugeEquiv _ _ from ⟨h₁, h₂⟩)

theorem maxGauge_le_iff {X : Type*} {τ : TopologicalSpace X} {a : X}
    (s t u : ContinuousGauge τ a) :
    gaugePreorder (maxGauge s t) u ↔ gaugePreorder s u ∧ gaugePreorder t u := by
  simp only [gaugePreorder, sublevel_max_eq, subset_inter_iff]
  refine ⟨fun h ↦ ⟨fun ε hε ↦ let ⟨δ, hδ, hs, _⟩ := h ε hε; ⟨δ, hδ, hs⟩,
      fun ε hε ↦ let ⟨δ, hδ, _, ht⟩ := h ε hε; ⟨δ, hδ, ht⟩⟩, fun ⟨hs, ht⟩ ε hε ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := hs ε hε; obtain ⟨δ₂, hδ₂, hsub₂⟩ := ht ε hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_, ?_⟩
  · intro x hx; rw [mem_ofPred_eq] at hx; exact hsub₁ (lt_of_lt_of_le hx (min_le_left _ _))
  · intro x hx; rw [mem_ofPred_eq] at hx; exact hsub₂ (lt_of_lt_of_le hx (min_le_right _ _))

theorem le_minGauge_iff {X : Type*} {τ : TopologicalSpace X} {a : X}
    (u s t : ContinuousGauge τ a) :
    gaugePreorder u (minGauge s t) ↔ gaugePreorder u s ∧ gaugePreorder u t := by
  simp only [gaugePreorder, sublevel_min_eq, union_subset_iff]
  refine ⟨fun h ↦ ⟨fun ε hε ↦ let ⟨δ, hδ, hs, _⟩ := h ε hε; ⟨δ, hδ, hs⟩,
      fun ε hε ↦ let ⟨δ, hδ, _, ht⟩ := h ε hε; ⟨δ, hδ, ht⟩⟩, fun ⟨hs, ht⟩ ε hε ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := hs ε hε; obtain ⟨δ₂, hδ₂, hsub₂⟩ := ht ε hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_, ?_⟩
  · intro x hx; rw [mem_ofPred_eq] at hx; exact hsub₁ (lt_of_lt_of_le hx (min_le_left _ _))
  · intro x hx; rw [mem_ofPred_eq] at hx; exact hsub₂ (lt_of_lt_of_le hx (min_le_right _ _))

/-- Join operation on `𝒢_a(τ) / ≍` induced by pointwise maximum of gauges. -/
@[expose, reducible, nolint defsWithUnderscore]
def gaugeQuotientSup {X : Type*} {τ : TopologicalSpace X} {a : X} :
    Quotient (gaugeSetoid τ a) → Quotient (gaugeSetoid τ a) → Quotient (gaugeSetoid τ a) :=
  Quotient.lift₂ (fun s t ↦ Quotient.mk (gaugeSetoid τ a) (maxGauge s t))
    fun s₁ t₁ s₂ t₂ (hs : gaugeEquiv _ _) (ht : gaugeEquiv _ _) ↦ by
      apply Quotient.sound
      have h₂ := (maxGauge_le_iff s₂ t₂ (maxGauge s₂ t₂)).mp (gaugePreorder_refl _)
      have h₁ := (maxGauge_le_iff s₁ t₁ (maxGauge s₁ t₁)).mp (gaugePreorder_refl _)
      exact show gaugeEquiv _ _ from
        ⟨(maxGauge_le_iff _ _ _).mpr ⟨gaugePreorder_trans hs.1 h₂.1, gaugePreorder_trans ht.1 h₂.2⟩,
         (maxGauge_le_iff _ _ _).mpr ⟨gaugePreorder_trans hs.2 h₁.1, gaugePreorder_trans ht.2 h₁.2⟩⟩

/-- Meet operation on `𝒢_a(τ) / ≍` induced by pointwise minimum of gauges. -/
@[expose, reducible, nolint defsWithUnderscore]
def gaugeQuotientInf {X : Type*} {τ : TopologicalSpace X} {a : X} :
    Quotient (gaugeSetoid τ a) → Quotient (gaugeSetoid τ a) → Quotient (gaugeSetoid τ a) :=
  Quotient.lift₂ (fun s t ↦ Quotient.mk (gaugeSetoid τ a) (minGauge s t))
    fun s₁ t₁ s₂ t₂ (hs : gaugeEquiv _ _) (ht : gaugeEquiv _ _) ↦ by
      apply Quotient.sound
      have h₁ := (le_minGauge_iff (minGauge s₁ t₁) s₁ t₁).mp (gaugePreorder_refl _)
      have h₂ := (le_minGauge_iff (minGauge s₂ t₂) s₂ t₂).mp (gaugePreorder_refl _)
      exact show gaugeEquiv _ _ from
        ⟨(le_minGauge_iff _ _ _).mpr ⟨gaugePreorder_trans h₁.1 hs.1, gaugePreorder_trans h₁.2 ht.1⟩,
         (le_minGauge_iff _ _ _).mpr ⟨gaugePreorder_trans h₂.1 hs.2, gaugePreorder_trans h₂.2 ht.2⟩⟩

@[nolint defsWithUnderscore] instance {X : Type*} (τ : TopologicalSpace X) (a : X) :
    DistribLattice (Quotient (gaugeSetoid τ a)) where
  toPartialOrder := inferInstance; sup := gaugeQuotientSup; inf := gaugeQuotientInf
  le_sup_left u v := Quotient.inductionOn₂ (s₁ := gaugeSetoid τ a) (s₂ := gaugeSetoid τ a)
    u v fun s t ↦ ((maxGauge_le_iff s t (maxGauge s t)).mp (gaugePreorder_refl _)).1
  le_sup_right u v := Quotient.inductionOn₂ (s₁ := gaugeSetoid τ a) (s₂ := gaugeSetoid τ a)
    u v fun s t ↦ ((maxGauge_le_iff s t (maxGauge s t)).mp (gaugePreorder_refl _)).2
  sup_le u v w := Quotient.inductionOn₃ (s₁ := gaugeSetoid τ a) (s₂ := gaugeSetoid τ a)
    (s₃ := gaugeSetoid τ a) u v w fun s t r hsr htr ↦ (maxGauge_le_iff s t r).mpr ⟨hsr, htr⟩
  inf_le_left u v := Quotient.inductionOn₂ (s₁ := gaugeSetoid τ a) (s₂ := gaugeSetoid τ a)
    u v fun s t ↦ ((le_minGauge_iff (minGauge s t) s t).mp (gaugePreorder_refl _)).1
  inf_le_right u v := Quotient.inductionOn₂ (s₁ := gaugeSetoid τ a) (s₂ := gaugeSetoid τ a)
    u v fun s t ↦ ((le_minGauge_iff (minGauge s t) s t).mp (gaugePreorder_refl _)).2
  le_inf u v w := Quotient.inductionOn₃ (s₁ := gaugeSetoid τ a) (s₂ := gaugeSetoid τ a)
    (s₃ := gaugeSetoid τ a) u v w fun r s t hrs hrt ↦ (le_minGauge_iff r s t).mpr ⟨hrs, hrt⟩
  le_sup_inf u v w := Quotient.inductionOn₃ (s₁ := gaugeSetoid τ a) (s₂ := gaugeSetoid τ a)
    (s₃ := gaugeSetoid τ a) u v w fun s t r ↦ by
      change gaugePreorder (minGauge (maxGauge s t) (maxGauge s r)) (maxGauge s (minGauge t r))
      have heq : minGauge (maxGauge s t) (maxGauge s r) = maxGauge s (minGauge t r) := by
        ext x; exact (max_min_distrib_left (s x) (t x) (r x)).symm
      rw [heq]; exact gaugePreorder_refl _

/-- Order isomorphism `[s] ↦ τ_s` from `𝒢_a(τ) / ≍` onto `ℒ^m_a(τ)` (`Theorem 3.5`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def gaugeQuotientOrderIso {X : Type*} {τ : TopologicalSpace X} {a : X}
    {d : MetricSpace X} (hd : d.toUniformSpace.toTopologicalSpace = τ)
    (hd1 : ∀ x y : X, @dist X d.toDist x y ≤ 1) :
    Quotient (gaugeSetoid τ a) ≃o LocalizedMetrizableCoarsening τ a where
  toFun := Quotient.lift (gaugeCoarsening hd hd1) fun _ _ (h : gaugeEquiv _ _) ↦
    (gaugeCoarsening_eq_iff hd hd1 _ _).mpr h
  invFun σ := Quotient.mk (gaugeSetoid τ a) (exists_gauge_eq hd hd1 σ).choose
  left_inv u := Quotient.inductionOn (s := gaugeSetoid τ a) u fun s ↦
    Quotient.sound (show gaugeEquiv _ _ from (gaugeCoarsening_eq_iff hd hd1 _ _).mp
      (exists_gauge_eq hd hd1 (gaugeCoarsening hd hd1 s)).choose_spec)
  right_inv σ := (exists_gauge_eq hd hd1 σ).choose_spec
  map_rel_iff' {u v} := Quotient.inductionOn₂ (s₁ := gaugeSetoid τ a) (s₂ := gaugeSetoid τ a)
    u v fun s t ↦ gaugeCoarsening_le_iff hd hd1 s t

@[simp, grind =] theorem gaugeQuotientOrderIso_mk {X : Type*} {τ : TopologicalSpace X} {a : X}
    {d : MetricSpace X} (hd : d.toUniformSpace.toTopologicalSpace = τ)
    (hd1 : ∀ x y : X, @dist X d.toDist x y ≤ 1) (s : ContinuousGauge τ a) :
    gaugeQuotientOrderIso hd hd1 (Quotient.mk (gaugeSetoid τ a) s) = gaugeCoarsening hd hd1 s := rfl

/-- Canonical order isomorphism `𝒢_a(τ) / ≍ ≃o ℒ^m_a(τ)` via a bounded compatible metric. -/
@[expose, nolint defsWithUnderscore]
noncomputable def localizedOrderIso {X : Type*} {τ : TopologicalSpace X} [@MetrizableSpace X τ]
    {a : X} : Quotient (gaugeSetoid τ a) ≃o LocalizedMetrizableCoarsening τ a :=
  let h := exists_compatible_metric_le_one (τ := τ)
  gaugeQuotientOrderIso h.choose_spec.1 h.choose_spec.2

private lemma localized_symm_le_symm {X : Type*} {τ : TopologicalSpace X} [@MetrizableSpace X τ]
    {a : X} {σ₁ σ₂ : LocalizedMetrizableCoarsening τ a} (h : σ₁ ≤ σ₂) :
    (localizedOrderIso (X := X) (τ := τ) (a := a)).symm σ₁ ≤
      (localizedOrderIso (X := X) (τ := τ) (a := a)).symm σ₂ := by
  let e := localizedOrderIso (X := X) (τ := τ) (a := a)
  refine e.map_rel_iff.mp ?_; rwa [e.apply_symm_apply, e.apply_symm_apply]

/-- Lattice structure on `LocalizedMetrizableCoarsening τ a` (`Corollary 3.6`). -/
@[nolint defsWithUnderscore] noncomputable instance instLatticeLocalizedMetrizableCoarsening
    {X : Type*} {τ : TopologicalSpace X} [@MetrizableSpace X τ] {a : X} :
    Lattice (LocalizedMetrizableCoarsening τ a) where
  toPartialOrder := inferInstance
  sup σ₁ σ₂ := localizedOrderIso (X := X) (τ := τ) (a := a)
    ((localizedOrderIso (X := X) (τ := τ) (a := a)).symm σ₁ ⊔
      (localizedOrderIso (X := X) (τ := τ) (a := a)).symm σ₂)
  le_sup_left σ₁ σ₂ := by
    let e := localizedOrderIso (X := X) (τ := τ) (a := a)
    have h := e.map_rel_iff.mpr (le_sup_left (a := e.symm σ₁) (b := e.symm σ₂))
    rwa [e.apply_symm_apply] at h
  le_sup_right σ₁ σ₂ := by
    let e := localizedOrderIso (X := X) (τ := τ) (a := a)
    have h := e.map_rel_iff.mpr (le_sup_right (a := e.symm σ₁) (b := e.symm σ₂))
    rwa [e.apply_symm_apply] at h
  sup_le _ _ _ h₁ h₂ := by
    let e := localizedOrderIso (X := X) (τ := τ) (a := a)
    have h := e.map_rel_iff.mpr (sup_le (localized_symm_le_symm h₁) (localized_symm_le_symm h₂))
    rwa [e.apply_symm_apply] at h
  inf σ₁ σ₂ := localizedOrderIso (X := X) (τ := τ) (a := a)
    ((localizedOrderIso (X := X) (τ := τ) (a := a)).symm σ₁ ⊓
      (localizedOrderIso (X := X) (τ := τ) (a := a)).symm σ₂)
  inf_le_left σ₁ σ₂ := by
    let e := localizedOrderIso (X := X) (τ := τ) (a := a)
    have h := e.map_rel_iff.mpr (inf_le_left (a := e.symm σ₁) (b := e.symm σ₂))
    rwa [e.apply_symm_apply] at h
  inf_le_right σ₁ σ₂ := by
    let e := localizedOrderIso (X := X) (τ := τ) (a := a)
    have h := e.map_rel_iff.mpr (inf_le_right (a := e.symm σ₁) (b := e.symm σ₂))
    rwa [e.apply_symm_apply] at h
  le_inf _ _ _ h₁ h₂ := by
    let e := localizedOrderIso (X := X) (τ := τ) (a := a)
    have h := e.map_rel_iff.mpr (le_inf (localized_symm_le_symm h₁) (localized_symm_le_symm h₂))
    rwa [e.apply_symm_apply] at h

private lemma localized_sup_def {X : Type*} {τ : TopologicalSpace X} [@MetrizableSpace X τ]
    {a : X} (σ₁ σ₂ : LocalizedMetrizableCoarsening τ a) :
    σ₁ ⊔ σ₂ = localizedOrderIso (X := X) (τ := τ) (a := a)
      ((localizedOrderIso (X := X) (τ := τ) (a := a)).symm σ₁ ⊔
        (localizedOrderIso (X := X) (τ := τ) (a := a)).symm σ₂) := rfl

private lemma localized_inf_def {X : Type*} {τ : TopologicalSpace X} [@MetrizableSpace X τ]
    {a : X} (σ₁ σ₂ : LocalizedMetrizableCoarsening τ a) :
    σ₁ ⊓ σ₂ = localizedOrderIso (X := X) (τ := τ) (a := a)
      ((localizedOrderIso (X := X) (τ := τ) (a := a)).symm σ₁ ⊓
        (localizedOrderIso (X := X) (τ := τ) (a := a)).symm σ₂) := rfl

/-- Distributive lattice structure on `LocalizedMetrizableCoarsening τ a` (`Corollary 3.6`). -/
@[nolint defsWithUnderscore]
noncomputable instance {X : Type*} {τ : TopologicalSpace X} [@MetrizableSpace X τ] {a : X} :
    DistribLattice (LocalizedMetrizableCoarsening τ a) where
  toLattice := instLatticeLocalizedMetrizableCoarsening
  le_sup_inf σ₁ σ₂ σ₃ := by
    let : Lattice (LocalizedMetrizableCoarsening τ a) := instLatticeLocalizedMetrizableCoarsening
    rw [localized_sup_def, localized_sup_def, localized_inf_def,
      OrderIso.symm_apply_apply, OrderIso.symm_apply_apply,
      localized_inf_def, localized_sup_def, OrderIso.symm_apply_apply]
    exact (localizedOrderIso (X := X) (τ := τ) (a := a)).le_iff_le.mpr le_sup_inf

/-- Finite joins in `ℒ^m_a(τ)` are realized by pointwise maximum of gauges (`Corollary 3.6`). -/
theorem gaugeCoarsening_maxGauge {X : Type*} {τ : TopologicalSpace X} [@MetrizableSpace X τ]
    {a : X} {d : MetricSpace X} (hd : d.toUniformSpace.toTopologicalSpace = τ)
    (hd1 : ∀ x y : X, @dist X d.toDist x y ≤ 1) (s t : ContinuousGauge τ a) :
    gaugeCoarsening hd hd1 (maxGauge s t) = gaugeCoarsening hd hd1 s ⊔ gaugeCoarsening hd hd1 t :=
  OrderIso.map_sup (gaugeQuotientOrderIso hd hd1)
    (Quotient.mk (gaugeSetoid τ a) s) (Quotient.mk (gaugeSetoid τ a) t)

/-- Finite meets in `ℒ^m_a(τ)` are realized by pointwise minimum of gauges (`Corollary 3.6`). -/
theorem gaugeCoarsening_minGauge {X : Type*} {τ : TopologicalSpace X} [@MetrizableSpace X τ]
    {a : X} {d : MetricSpace X} (hd : d.toUniformSpace.toTopologicalSpace = τ)
    (hd1 : ∀ x y : X, @dist X d.toDist x y ≤ 1) (s t : ContinuousGauge τ a) :
    gaugeCoarsening hd hd1 (minGauge s t) = gaugeCoarsening hd hd1 s ⊓ gaugeCoarsening hd hd1 t :=
  OrderIso.map_inf (gaugeQuotientOrderIso hd hd1)
    (Quotient.mk (gaugeSetoid τ a) s) (Quotient.mk (gaugeSetoid τ a) t)

/-- Underlying topology of a finite join in `ℒ^m_a(τ)` is `σ₁.top ⊓ σ₂.top`. -/
theorem LocalizedMetrizableCoarsening.sup_top {X : Type*} {τ : TopologicalSpace X}
    [@MetrizableSpace X τ] {a : X} (σ₁ σ₂ : LocalizedMetrizableCoarsening τ a) :
    (σ₁ ⊔ σ₂).top = σ₁.top ⊓ σ₂.top := by
  refine le_antisymm (le_inf (LocalizedMetrizableCoarsening.le_iff.mp le_sup_left)
    (LocalizedMetrizableCoarsening.le_iff.mp le_sup_right)) ?_
  obtain ⟨d, hd, hd1⟩ := exists_compatible_metric_le_one (τ := τ)
  obtain ⟨s, rfl⟩ := exists_gauge_eq hd hd1 σ₁; obtain ⟨t, rfl⟩ := exists_gauge_eq hd hd1 σ₂
  rw [← gaugeCoarsening_maxGauge hd hd1 s t, gaugeCoarsening_top, gaugeCoarsening_top,
    gaugeCoarsening_top]
  have hle_s : gaugeTop hd hd1 s ⊓ gaugeTop hd hd1 t ≤ gaugeTop hd hd1 s := inf_le_left
  have hle_t : gaugeTop hd hd1 s ⊓ gaugeTop hd hd1 t ≤ gaugeTop hd hd1 t := inf_le_right
  intro U hU; rw [gaugeTop_isOpen_iff hd hd1 (maxGauge s t) U] at hU
  rcases hU with ⟨hU_tau, ha | ⟨ha, ε, hε, hsub⟩⟩
  · exact hle_s U ((gaugeTop_isOpen_iff hd hd1 s U).mpr ⟨hU_tau, Or.inl ha⟩)
  · have hs_open : IsOpen[gaugeTop hd hd1 s] {x | s x < ε} := by
      rw [← gaugeMetric_ball_self hd hd1 s ε]
      exact @Metric.isOpen_ball X (gaugeMetric hd hd1 s).toPseudoMetricSpace a ε
    have ht_open : IsOpen[gaugeTop hd hd1 t] {x | t x < ε} := by
      rw [← gaugeMetric_ball_self hd hd1 t ε]
      exact @Metric.isOpen_ball X (gaugeMetric hd hd1 t).toPseudoMetricSpace a ε
    have hdiff_open : IsOpen[gaugeTop hd hd1 s ⊓ gaugeTop hd hd1 t] (U ∩ {a}ᶜ) :=
      hle_s _ ((gaugeTop_isOpen_iff hd hd1 s (U ∩ {a}ᶜ)).mpr
        ⟨@IsOpen.inter X τ U {a}ᶜ hU_tau ((gaugeTop_isLocalized hd hd1 s).isOpen_of_isOpen
          (gaugeTop_isLocalized hd hd1 s).isClosed_singleton.isOpen_compl), Or.inl fun h ↦ h.2 rfl⟩)
    have hU_eq : U = ({x | s x < ε} ∩ {x | t x < ε}) ∪ (U ∩ {a}ᶜ) := by
      ext x; rcases eq_or_ne x a with rfl | hxa
      · simp [ha, hε]
      · refine ⟨fun hx ↦ Or.inr ⟨hx, hxa⟩, fun h ↦ h.elim (fun h1 ↦ hsub ?_) (fun h2 ↦ h2.1)⟩
        rw [sublevel_max_eq]; exact h1
    rw [hU_eq]
    let : TopologicalSpace X := gaugeTop hd hd1 s ⊓ gaugeTop hd hd1 t
    exact ((hle_s _ hs_open).inter (hle_t _ ht_open)).union hdiff_open

/-- Underlying topology of a finite meet in `ℒ^m_a(τ)` is `σ₁.top ⊔ σ₂.top`. -/
theorem LocalizedMetrizableCoarsening.inf_top {X : Type*} {τ : TopologicalSpace X}
    [@MetrizableSpace X τ] {a : X} (σ₁ σ₂ : LocalizedMetrizableCoarsening τ a) :
    (σ₁ ⊓ σ₂).top = σ₁.top ⊔ σ₂.top := by
  refine le_antisymm ?_ (sup_le (LocalizedMetrizableCoarsening.le_iff.mp inf_le_left)
    (LocalizedMetrizableCoarsening.le_iff.mp inf_le_right))
  obtain ⟨d, hd, hd1⟩ := exists_compatible_metric_le_one (τ := τ)
  obtain ⟨s, rfl⟩ := exists_gauge_eq hd hd1 σ₁; obtain ⟨t, rfl⟩ := exists_gauge_eq hd hd1 σ₂
  rw [← gaugeCoarsening_minGauge hd hd1 s t, gaugeCoarsening_top, gaugeCoarsening_top,
    gaugeCoarsening_top]
  intro U hU
  obtain ⟨hU_s, hU_t⟩ : IsOpen[gaugeTop hd hd1 s] U ∧ IsOpen[gaugeTop hd hd1 t] U := hU
  rw [gaugeTop_isOpen_iff hd hd1 s U] at hU_s; rw [gaugeTop_isOpen_iff hd hd1 t U] at hU_t
  rw [gaugeTop_isOpen_iff hd hd1 (minGauge s t) U]
  rcases hU_s with ⟨hU_tau, ha | ⟨ha, ε₁, hε₁, hsub₁⟩⟩
  · exact ⟨hU_tau, Or.inl ha⟩
  · rcases hU_t with ⟨_, ha' | ⟨_, ε₂, hε₂, hsub₂⟩⟩
    · exact ⟨hU_tau, Or.inl ha'⟩
    · refine ⟨hU_tau, Or.inr ⟨ha, min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩⟩
      rw [sublevel_min_eq]
      exact union_subset
        (fun x hx ↦ hsub₁ (lt_of_lt_of_le (by rw [mem_ofPred_eq] at hx; exact hx)
          (min_le_left _ _)))
        (fun x hx ↦ hsub₂ (lt_of_lt_of_le (by rw [mem_ofPred_eq] at hx; exact hx)
          (min_le_right _ _)))

theorem gaugeTop_maxGauge {X : Type*} {τ : TopologicalSpace X} [@MetrizableSpace X τ]
    {a : X} {d : MetricSpace X} (hd : d.toUniformSpace.toTopologicalSpace = τ)
    (hd1 : ∀ x y : X, @dist X d.toDist x y ≤ 1) (s t : ContinuousGauge τ a) :
    gaugeTop hd hd1 (maxGauge s t) = gaugeTop hd hd1 s ⊓ gaugeTop hd hd1 t := by
  simpa [LocalizedMetrizableCoarsening.sup_top] using
    congrArg LocalizedMetrizableCoarsening.top (gaugeCoarsening_maxGauge hd hd1 s t)

theorem gaugeTop_minGauge {X : Type*} {τ : TopologicalSpace X} [@MetrizableSpace X τ]
    {a : X} {d : MetricSpace X} (hd : d.toUniformSpace.toTopologicalSpace = τ)
    (hd1 : ∀ x y : X, @dist X d.toDist x y ≤ 1) (s t : ContinuousGauge τ a) :
    gaugeTop hd hd1 (minGauge s t) = gaugeTop hd hd1 s ⊔ gaugeTop hd hd1 t := by
  simpa [LocalizedMetrizableCoarsening.inf_top] using
    congrArg LocalizedMetrizableCoarsening.top (gaugeCoarsening_minGauge hd hd1 s t)

/-! ### Main Gauge Representation Theorem (`Theorem 1.2`) -/

/-- `Theorem 1.2`: bundled scalar gauge representation of `ℒ^m_a(τ)`. -/
theorem gauge_representation_main {X : Type*} {τ : TopologicalSpace X} {a : X}
    {d : MetricSpace X} (hd : d.toUniformSpace.toTopologicalSpace = τ)
    (hd1 : ∀ x y : X, @dist X d.toDist x y ≤ 1) :
    (∀ s : ContinuousGauge τ a,
        IsLocalizedMetrizableCoarsening τ a (gaugeTop hd hd1 s) ∧
        (∀ ε : ℝ, @Metric.ball X (gaugeMetric hd hd1 s).toPseudoMetricSpace a ε = {x | s x < ε})) ∧
    (∀ σ : LocalizedMetrizableCoarsening τ a,
        ∃ s : ContinuousGauge τ a, gaugeCoarsening hd hd1 s = σ) ∧
    (∀ s t : ContinuousGauge τ a,
        gaugeTop hd hd1 t ≤ gaugeTop hd hd1 s ↔
          ∀ ε > 0, ∃ δ > 0, {x | t x < δ} ⊆ {x | s x < ε}) ∧
    (∀ {d₂ : MetricSpace X} (hd₂ : d₂.toUniformSpace.toTopologicalSpace = τ)
        (hd1₂ : ∀ x y : X, @dist X d₂.toDist x y ≤ 1) (s : ContinuousGauge τ a),
        gaugeTop hd hd1 s = gaugeTop hd₂ hd1₂ s) ∧
    (@CompleteSpace X d.toUniformSpace →
        ∀ s : ContinuousGauge τ a, @CompleteSpace X (gaugeMetric hd hd1 s).toUniformSpace) :=
  ⟨fun s ↦ ⟨gaugeTop_isLocalized hd hd1 s, gaugeMetric_ball_self hd hd1 s⟩,
   exists_gauge_eq hd hd1, gaugeTop_le_iff hd hd1,
   fun hd₂ hd1₂ s ↦ gaugeTop_indep_metric hd hd1 hd₂ hd1₂ s,
   fun hcomp s ↦ @gaugeMetric_completeSpace X τ a d hd hd1 s hcomp⟩

/-! ### Example of Two Incomparable Coarsenings (`Example 3.7`) -/

/-- Underlying space `X = {a} ∪ {u_n : n ∈ ℕ} ∪ {v_n : n ∈ ℕ}` of `Example 3.7` equipped with its
canonical discrete topology. -/
@[nolint defsWithUnderscore] abbrev TwoSeqSpace : Type := Unit ⊕ (ℕ ⊕ ℕ)

/-- Distinguished basepoint `a` of `TwoSeqSpace`. -/
@[expose, nolint defsWithUnderscore] def twoSeqBase : TwoSeqSpace := Sum.inl ()
/-- First sequence `u_n` in `TwoSeqSpace`. -/
@[expose, nolint defsWithUnderscore] def twoSeqU (n : ℕ) : TwoSeqSpace := Sum.inr (Sum.inl n)
/-- Second sequence `v_n` in `TwoSeqSpace`. -/
@[expose, nolint defsWithUnderscore] def twoSeqV (n : ℕ) : TwoSeqSpace := Sum.inr (Sum.inr n)

/-- Standard `{0, 1}`-valued discrete metric on `TwoSeqSpace`. -/
@[instance_reducible, nolint defsWithUnderscore]
noncomputable def twoSeqMetric : MetricSpace TwoSeqSpace where
  dist x y := if x = y then 0 else 1
  dist_self x := by simp
  dist_comm x y := by by_cases h : x = y <;> simp [h, Ne.symm]
  dist_triangle x y z := by by_cases hxy : x = y <;> by_cases hyz : y = z <;>
    by_cases hxz : x = z <;> simp_all
  eq_of_dist_eq_zero {x y} h := by by_contra hne; simp [hne] at h
  edist_dist x y := by rw [ENNReal.ofReal_eq_coe_nnreal (by split_ifs <;> norm_num)]

theorem twoSeqMetric_le_one (x y : TwoSeqSpace) :
    @dist TwoSeqSpace twoSeqMetric.toDist x y ≤ 1 := by
  change (if x = y then (0 : ℝ) else 1) ≤ 1; split_ifs <;> norm_num

theorem twoSeqMetric_top :
    twoSeqMetric.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace TwoSeqSpace) := by
  ext U; refine ⟨fun _ ↦ isOpen_discrete U, fun _ ↦ ?_⟩
  rw [@Metric.isOpen_iff TwoSeqSpace twoSeqMetric.toPseudoMetricSpace]
  intro x _; refine ⟨1 / 2, by norm_num, fun y hy ↦ ?_⟩
  by_cases hxy : y = x
  · rwa [hxy]
  · change (if y = x then (0 : ℝ) else 1) < 1 / 2 at hy
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxy] at hy; linarith

/-- Underlying real-valued function for gauge `s` in `Example 3.7`. -/
@[expose, nolint defsWithUnderscore] noncomputable def twoSeqFunS : TwoSeqSpace → ℝ
  | Sum.inl () => 0 | Sum.inr (Sum.inl n) => 1 / ((n : ℝ) + 1) | Sum.inr (Sum.inr _) => 1

/-- Underlying real-valued function for gauge `t` in `Example 3.7`. -/
@[expose, nolint defsWithUnderscore] noncomputable def twoSeqFunT : TwoSeqSpace → ℝ
  | Sum.inl () => 0 | Sum.inr (Sum.inl _) => 1 | Sum.inr (Sum.inr n) => 1 / ((n : ℝ) + 1)

/-- Gauge `s` in `Example 3.7`: `s(a) = 0`, `s(u_n) = 1 / (n + 1)`, `s(v_n) = 1`. -/
@[expose, nolint defsWithUnderscore] noncomputable def twoSeqGaugeS :
    ContinuousGauge (inferInstance : TopologicalSpace TwoSeqSpace) twoSeqBase where
  toFun := twoSeqFunS
  continuous_toFun := continuous_of_discreteTopology
  nonneg x := by
    rcases x with u | (n | n); { cases u; simp [twoSeqFunS] }
    { simp only [twoSeqFunS]; positivity }; simp [twoSeqFunS]
  zero_set := by
    ext x; rcases x with u | (n | n); { cases u; simp [twoSeqFunS, twoSeqBase] };
    · simp only [mem_preimage, mem_singleton_iff, twoSeqFunS, one_div, inv_eq_zero,
        twoSeqBase, reduceCtorEq, iff_false]; positivity
    · simp [twoSeqFunS, twoSeqBase]

/-- Gauge `t` in `Example 3.7`: `t(a) = 0`, `t(u_n) = 1`, `t(v_n) = 1 / (n + 1)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def twoSeqGaugeT :
    ContinuousGauge (inferInstance : TopologicalSpace TwoSeqSpace) twoSeqBase where
  toFun := twoSeqFunT
  continuous_toFun := continuous_of_discreteTopology
  nonneg x := by
    rcases x with u | (n | n); { cases u; simp [twoSeqFunT] }; { simp [twoSeqFunT] };
    simp only [twoSeqFunT]; positivity
  zero_set := by
    ext x; rcases x with u | (n | n); { cases u; simp [twoSeqFunT, twoSeqBase] };
    · simp [twoSeqFunT, twoSeqBase]
    · simp only [mem_preimage, mem_singleton_iff, twoSeqFunT, one_div, inv_eq_zero,
        twoSeqBase, reduceCtorEq, iff_false]; positivity

@[simp, grind =] theorem twoSeqGaugeS_base : twoSeqGaugeS twoSeqBase = 0 := rfl
@[simp, grind =]
theorem twoSeqGaugeS_u (n : ℕ) : twoSeqGaugeS (twoSeqU n) = 1 / ((n : ℝ) + 1) := rfl
@[simp, grind =] theorem twoSeqGaugeS_v (n : ℕ) : twoSeqGaugeS (twoSeqV n) = 1 := rfl
@[simp, grind =] theorem twoSeqGaugeT_base : twoSeqGaugeT twoSeqBase = 0 := rfl
@[simp, grind =] theorem twoSeqGaugeT_u (n : ℕ) : twoSeqGaugeT (twoSeqU n) = 1 := rfl
@[simp, grind =]
theorem twoSeqGaugeT_v (n : ℕ) : twoSeqGaugeT (twoSeqV n) = 1 / ((n : ℝ) + 1) := rfl

/-- Localized coarsening `τ_s` in `Example 3.7`. -/
@[nolint defsWithUnderscore] noncomputable def twoSeqCoarseningS :
    LocalizedMetrizableCoarsening (inferInstance : TopologicalSpace TwoSeqSpace) twoSeqBase :=
  gaugeCoarsening twoSeqMetric_top twoSeqMetric_le_one twoSeqGaugeS

/-- Localized coarsening `τ_t` in `Example 3.7`. -/
@[nolint defsWithUnderscore] noncomputable def twoSeqCoarseningT :
    LocalizedMetrizableCoarsening (inferInstance : TopologicalSpace TwoSeqSpace) twoSeqBase :=
  gaugeCoarsening twoSeqMetric_top twoSeqMetric_le_one twoSeqGaugeT

private lemma inv_nat_add_one_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 / ((n : ℝ) + 1) < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε); refine ⟨N, fun n hn ↦ ?_⟩
  have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  rw [div_lt_iff₀ (by positivity)]; rw [div_lt_iff₀ hε] at hN; nlinarith

private lemma twoSeq_tendsto_of_gauge_eq
    (g : ContinuousGauge (inferInstance : TopologicalSpace TwoSeqSpace) twoSeqBase)
    (seq : ℕ → TwoSeqSpace) (hg : ∀ n, g (seq n) = 1 / ((n : ℝ) + 1)) :
    Tendsto seq atTop
      (@nhds TwoSeqSpace
        (gaugeCoarsening twoSeqMetric_top twoSeqMetric_le_one g).top twoSeqBase) := by
  rw [gaugeCoarsening_top, gaugeTop]
  let : MetricSpace TwoSeqSpace := gaugeMetric twoSeqMetric_top twoSeqMetric_le_one g
  rw [Metric.tendsto_nhds]; intro ε hε; obtain ⟨N, hN⟩ := inv_nat_add_one_lt hε
  rw [eventually_atTop]
  exact ⟨N, fun n hn ↦ by rw [gaugeMetric_dist_self_right, hg]; exact hN n hn⟩

private lemma twoSeq_not_tendsto_of_gauge_eq
    (g : ContinuousGauge (inferInstance : TopologicalSpace TwoSeqSpace) twoSeqBase)
    (seq : ℕ → TwoSeqSpace) (hg : ∀ n, g (seq n) = 1) :
    ¬ Tendsto seq atTop
      (@nhds TwoSeqSpace
        (gaugeCoarsening twoSeqMetric_top twoSeqMetric_le_one g).top twoSeqBase) := by
  rw [gaugeCoarsening_top, gaugeTop]
  let : MetricSpace TwoSeqSpace := gaugeMetric twoSeqMetric_top twoSeqMetric_le_one g
  rw [Metric.tendsto_nhds]; intro ht
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht 1 zero_lt_one)
  have h1 := hN N le_rfl; rw [gaugeMetric_dist_self_right, hg] at h1; linarith

theorem twoSeqU_tendsto_s :
    Tendsto twoSeqU atTop (@nhds TwoSeqSpace twoSeqCoarseningS.top twoSeqBase) :=
  twoSeq_tendsto_of_gauge_eq twoSeqGaugeS twoSeqU twoSeqGaugeS_u
theorem twoSeqU_not_tendsto_t :
    ¬ Tendsto twoSeqU atTop (@nhds TwoSeqSpace twoSeqCoarseningT.top twoSeqBase) :=
  twoSeq_not_tendsto_of_gauge_eq twoSeqGaugeT twoSeqU twoSeqGaugeT_u
theorem twoSeqV_tendsto_t :
    Tendsto twoSeqV atTop (@nhds TwoSeqSpace twoSeqCoarseningT.top twoSeqBase) :=
  twoSeq_tendsto_of_gauge_eq twoSeqGaugeT twoSeqV twoSeqGaugeT_v
theorem twoSeqV_not_tendsto_s :
    ¬ Tendsto twoSeqV atTop (@nhds TwoSeqSpace twoSeqCoarseningS.top twoSeqBase) :=
  twoSeq_not_tendsto_of_gauge_eq twoSeqGaugeS twoSeqV twoSeqGaugeS_v

/-- The two coarsenings `τ_s` and `τ_t` in `Example 3.7` are incomparable. -/
theorem twoSeq_incomparable :
    ¬ (twoSeqCoarseningS ≤ twoSeqCoarseningT) ∧ ¬ (twoSeqCoarseningT ≤ twoSeqCoarseningS) :=
  ⟨fun hle ↦ twoSeqV_not_tendsto_s
      (twoSeqV_tendsto_t.mono_right (nhds_mono (LocalizedMetrizableCoarsening.le_iff.mp hle))),
   fun hle ↦ twoSeqU_not_tendsto_t
      (twoSeqU_tendsto_s.mono_right (nhds_mono (LocalizedMetrizableCoarsening.le_iff.mp hle)))⟩

/-- In `Example 3.7`, the join `τ_s ∨ τ_t` is the discrete topology `⊤`. -/
theorem twoSeq_sup_eq_top :
    twoSeqCoarseningS ⊔ twoSeqCoarseningT =
      (⊤ : LocalizedMetrizableCoarsening
        (inferInstance : TopologicalSpace TwoSeqSpace) twoSeqBase) := by
  apply LocalizedMetrizableCoarsening.ext
  rw [LocalizedMetrizableCoarsening.top_top, twoSeqCoarseningS, twoSeqCoarseningT,
    ← gaugeCoarsening_maxGauge twoSeqMetric_top twoSeqMetric_le_one twoSeqGaugeS twoSeqGaugeT,
    gaugeCoarsening_top]
  ext U
  rw [gaugeTop_isOpen_iff twoSeqMetric_top twoSeqMetric_le_one
    (maxGauge twoSeqGaugeS twoSeqGaugeT) U]
  refine ⟨fun _ ↦ isOpen_discrete U, fun _ ↦ ⟨isOpen_discrete U, ?_⟩⟩
  by_cases ha : twoSeqBase ∈ U
  · right; refine ⟨ha, 1 / 2, by norm_num, fun x hx ↦ ?_⟩
    rw [mem_ofPred_eq, maxGauge_apply] at hx
    rcases x with u | (n | n)
    · cases u; exact ha
    · have : (1 : ℝ) < 1 / 2 := lt_of_le_of_lt (le_max_right _ _) hx; linarith
    · have : (1 : ℝ) < 1 / 2 := lt_of_le_of_lt (le_max_left _ _) hx; linarith
  · exact Or.inl ha

/-- Neighborhoods of `a` in the meet `τ_s ∧ τ_t` of `Example 3.7` are precisely the cofinite sets
containing `a`. -/
theorem twoSeq_inf_mem_nhds_iff (U : Set TwoSeqSpace) :
    U ∈ @nhds TwoSeqSpace (twoSeqCoarseningS ⊓ twoSeqCoarseningT).top twoSeqBase ↔
      twoSeqBase ∈ U ∧ Uᶜ.Finite := by
  rw [twoSeqCoarseningS, twoSeqCoarseningT,
    ← gaugeCoarsening_minGauge twoSeqMetric_top twoSeqMetric_le_one twoSeqGaugeS twoSeqGaugeT,
    gaugeCoarsening_top,
    gaugeTop_mem_nhds_self_iff twoSeqMetric_top twoSeqMetric_le_one
      (minGauge twoSeqGaugeS twoSeqGaugeT) U]
  constructor
  · rintro ⟨ε, hε, hsub⟩
    refine ⟨hsub (by rw [mem_ofPred_eq, minGauge_apply]; simp [hε]), ?_⟩
    obtain ⟨N, hN⟩ := inv_nat_add_one_lt hε
    refine (((Set.finite_Iic N).image twoSeqU).union ((Set.finite_Iic N).image twoSeqV)).subset
      fun x hxU ↦ ?_
    rcases x with u | (n | n)
    · cases u; exact False.elim (hxU (hsub (by
        rw [mem_ofPred_eq, minGauge_apply]
        change min (twoSeqGaugeS twoSeqBase) (twoSeqGaugeT twoSeqBase) < ε; simp [hε])))
    · by_cases hn : n ≤ N
      · exact Or.inl ⟨n, hn, rfl⟩
      · refine False.elim (hxU (hsub ?_)); rw [mem_ofPred_eq, minGauge_apply]
        exact lt_of_le_of_lt (min_le_left _ _) (hN n (le_of_not_ge hn))
    · by_cases hn : n ≤ N
      · exact Or.inr ⟨n, hn, rfl⟩
      · refine False.elim (hxU (hsub ?_)); rw [mem_ofPred_eq, minGauge_apply]
        exact lt_of_le_of_lt (min_le_right _ _) (hN n (le_of_not_ge hn))
  · rintro ⟨ha, hfin⟩
    have hFu_fin : (twoSeqU ⁻¹' Uᶜ).Finite :=
      hfin.preimage fun _ _ _ _ h ↦ by injection h with h'; injection h'
    have hFv_fin : (twoSeqV ⁻¹' Uᶜ).Finite :=
      hfin.preimage fun _ _ _ _ h ↦ by injection h with h'; injection h'
    let N : ℕ := max (hFu_fin.toFinset.sup id) (hFv_fin.toFinset.sup id)
    refine ⟨1 / ((N : ℝ) + 2), by positivity, fun x hx ↦ ?_⟩
    rw [mem_ofPred_eq, minGauge_apply] at hx; by_contra hxU
    rcases x with u | (n | n)
    · cases u; exact hxU ha
    · have hn_le : n ≤ N :=
        le_trans (Finset.le_sup (f := id) (hFu_fin.mem_toFinset.mpr hxU)) (le_max_left _ _)
      change min (twoSeqGaugeS (twoSeqU n)) (twoSeqGaugeT (twoSeqU n)) < 1 / ((N : ℝ) + 2) at hx
      rw [twoSeqGaugeS_u, twoSeqGaugeT_u,
        min_eq_left (div_le_one (by positivity) |>.mpr (by linarith))] at hx
      have hn' : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hn_le
      rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hx; linarith
    · have hn_le : n ≤ N :=
        le_trans (Finset.le_sup (f := id) (hFv_fin.mem_toFinset.mpr hxU)) (le_max_right _ _)
      change min (twoSeqGaugeS (twoSeqV n)) (twoSeqGaugeT (twoSeqV n)) < 1 / ((N : ℝ) + 2) at hx
      rw [twoSeqGaugeS_v, twoSeqGaugeT_v,
        min_eq_right (div_le_one (by positivity) |>.mpr (by linarith))] at hx
      have hn' : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hn_le
      rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hx; linarith

/-- In `Example 3.7`, `(TwoSeqSpace, τ_s ∧ τ_t)` is homeomorphic to the one-point
compactification `OnePoint (ℕ ⊕ ℕ)` of the countable discrete space `ℕ ⊕ ℕ`, identifying `a`
with `∞`. -/
@[nolint defsWithUnderscore] noncomputable def twoSeq_inf_homeomorph_onePoint :
    @Homeomorph TwoSeqSpace (OnePoint (ℕ ⊕ ℕ))
      (twoSeqCoarseningS ⊓ twoSeqCoarseningT).top OnePoint.instTopologicalSpace :=
  @Homeomorph.mk TwoSeqSpace (OnePoint (ℕ ⊕ ℕ))
    (twoSeqCoarseningS ⊓ twoSeqCoarseningT).top OnePoint.instTopologicalSpace
    ⟨fun | Sum.inl () => OnePoint.infty | Sum.inr y => (y : OnePoint (ℕ ⊕ ℕ)),
     fun | Option.none => twoSeqBase | Option.some y => Sum.inr y,
     fun x ↦ by rcases x with u | y; { cases u; rfl }; rfl,
     fun z ↦ by rcases z with _ | y <;> rfl⟩
    ((@continuous_def TwoSeqSpace (OnePoint (ℕ ⊕ ℕ))
        (twoSeqCoarseningS ⊓ twoSeqCoarseningT).top OnePoint.instTopologicalSpace _).mpr
      fun V hV ↦ by
        rw [@isOpen_iff_mem_nhds TwoSeqSpace (twoSeqCoarseningS ⊓ twoSeqCoarseningT).top]
        intro x hx; rcases x with u | y
        · cases u; have hinf : (OnePoint.infty : OnePoint (ℕ ⊕ ℕ)) ∈ V := hx
          rw [OnePoint.isOpen_iff_of_mem hinf] at hV
          change _ ∈ @nhds TwoSeqSpace (twoSeqCoarseningS ⊓ twoSeqCoarseningT).top twoSeqBase
          rw [twoSeq_inf_mem_nhds_iff]
          refine ⟨hx, ((isCompact_iff_finite.mp hV.2).image Sum.inr).subset fun z hz ↦ ?_⟩
          rcases z with w | y; { cases w; exact False.elim (hz hinf) }; exact ⟨y, hz, rfl⟩
        · have hnot : (Sum.inr y : TwoSeqSpace) ≠ twoSeqBase := by simp [twoSeqBase]
          rw [(twoSeqCoarseningS ⊓ twoSeqCoarseningT).isLocalized.nhds_eq_of_ne hnot,
            nhds_discrete]; exact mem_pure.mpr hx)
    ((@continuous_def (OnePoint (ℕ ⊕ ℕ)) TwoSeqSpace
        OnePoint.instTopologicalSpace (twoSeqCoarseningS ⊓ twoSeqCoarseningT).top _).mpr
      fun U hU ↦ by
        by_cases ha : twoSeqBase ∈ U
        · have hmem := (@twoSeq_inf_mem_nhds_iff U).mp
            (@IsOpen.mem_nhds TwoSeqSpace (twoSeqCoarseningS ⊓ twoSeqCoarseningT).top
              twoSeqBase U hU ha)
          have hinf : (OnePoint.infty : OnePoint (ℕ ⊕ ℕ)) ∈
              (fun | Option.none => twoSeqBase | Option.some y => Sum.inr y) ⁻¹' U := ha
          rw [OnePoint.isOpen_iff_of_mem hinf]
          exact ⟨isClosed_discrete _,
            isCompact_iff_finite.mpr (hmem.2.preimage Sum.inr_injective.injOn)⟩
        · have hnot : (OnePoint.infty : OnePoint (ℕ ⊕ ℕ)) ∉
              (fun | Option.none => twoSeqBase | Option.some y => Sum.inr y) ⁻¹' U := ha
          rw [OnePoint.isOpen_iff_of_notMem hnot]; exact isOpen_discrete _)

end Papers.arxiv_2609_13827
