module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Owen Shen, Hung-po Chao, Haihao Lu, Patrick
   Jaillet, "End-to-End Learning of Correlated Operating Reserve Requirements in
   Security-Constrained Economic Dispatch", arXiv:2604.05167, https://arxiv.org/abs/2604.05167.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.DualCurvature.Aleksandrov
public import PaperLib.Geometry.Convex.LpMinkowski.Basic
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import TauCeti.Analysis.Convex.Gauge.Basic
public import TauCeti.Data.EReal.Operations

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.EReal.Operations
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.AtTopBotIxx

/-!
# End-to-End Learning of Correlated Operating Reserve Requirements: Problem Formulation

This module formalizes the mathematical problem formulation and supporting convex-analytic
foundations for end-to-end learning of correlated operating reserve requirements in
security-constrained economic dispatch (SCED) in Lean with standard axioms:

1. **Score-based uncertainty sets and gauge regularity**: origin convex body unit uncertainty sets
   (`Convex.IsOriginConvexBody`), their Minkowski gauge functions (`unitGauge`), and scaled
   uncertainty sets (`uncertaintySet`) together with their dilate identity, compactness, convexity,
   interiority, and measurability properties.
2. **Support functions and robust constraints**: extended-real and real support functions
   (`VariationalAnalysis.supportFun`, `Convex.supportFun`), positive homogeneity under set scaling
   and radius dilation, central symmetry, continuity on compact nonempty sets, and exact
   reformulations of robust absolute-value constraints.
3. **Robust dispatch value function and Slater duality**: the robust feasible region
   (`robustFeasible`), optimal value function (`robustValue` in `EReal`), Lagrange dual functions
   (`lagrangeDualBase`, `lagrangeDual`), dual optimizer set (`dualOptimizerSet`), Slater's
   condition (`HasSlaterCondition`), weak duality (`weak_duality`), strong duality with dual
   attainment (`strong_duality_and_dual_attainment`) proved via geometric Hahn–Banach separation,
   and monotonicity of the robust value with respect to the uncertainty radius
   (`robustValue_mono_radius`).
4. **Bilevel reserve-learning problem and radius profiling**: the gauge-score cumulative
   distribution function (`scoreCdf`), the target-coverage quantile radius (`quantileRadius`),
   monotone and right-continuous CDF properties, strict positivity of the quantile radius when the
   origin has mass below target coverage (`quantileRadius_pos_of_measure_singleton_zero_lt`),
   and reduction of the coverage-constrained bilevel problem to the single-stage profiled problem
   (`radius_profiling`).

## Main declarations

- `Papers.arxiv_2604_05167.unitGauge`,
  `Papers.arxiv_2604_05167.uncertaintySet`,
  `Papers.arxiv_2604_05167.uncertaintySet_eq_smul`,
  `Papers.arxiv_2604_05167.isOriginConvexBody_uncertaintySet`
- `Papers.arxiv_2604_05167.coe_supportFun_eq_variationalSupportFun`,
  `Papers.arxiv_2604_05167.variationalSupportFun_smul`,
  `Papers.arxiv_2604_05167.supportFun_uncertaintySet_eq_mul`,
  `Papers.arxiv_2604_05167.forall_abs_inner_le_iff`,
  `Papers.arxiv_2604_05167.supportFun_robust_abs_iff`,
  `Papers.arxiv_2604_05167.forall_abs_inner_le_iff_of_centrallySymmetric`
- `Papers.arxiv_2604_05167.robustFeasible`,
  `Papers.arxiv_2604_05167.robustValue`,
  `Papers.arxiv_2604_05167.lagrangeDualBase`,
  `Papers.arxiv_2604_05167.lagrangeDual`,
  `Papers.arxiv_2604_05167.dualOptimizerSet`,
  `Papers.arxiv_2604_05167.HasSlaterCondition`,
  `Papers.arxiv_2604_05167.weak_duality`,
  `Papers.arxiv_2604_05167.strong_duality_and_dual_attainment`,
  `Papers.arxiv_2604_05167.robustValue_mono_radius`
- `Papers.arxiv_2604_05167.scoreCdf`,
  `Papers.arxiv_2604_05167.quantileRadius`,
  `Papers.arxiv_2604_05167.scoreCdf_mono`,
  `Papers.arxiv_2604_05167.tendsto_scoreCdf_atTop`,
  `Papers.arxiv_2604_05167.tendsto_scoreCdf_nhdsWithin_right`,
  `Papers.arxiv_2604_05167.scoreCdf_quantileRadius_ge`,
  `Papers.arxiv_2604_05167.quantileRadius_pos_of_measure_singleton_zero_lt`,
  `Papers.arxiv_2604_05167.le_scoreCdf_iff_quantileRadius_le`,
  `Papers.arxiv_2604_05167.radius_profiling`

## Source correspondence

- `Pre-print-2.tex`:
  - Section II.A: parameterized uncertainty sets,
    gauge regularity, and support functions.
  - Section II.B: robust optimization value function and local Slater / dual
    attainment condition.
  - Section II.C: coverage-constrained bilevel learning problem, profiled
    objective, and radius profiling.
  - Appendix A: support function scaling, strong duality, proof of
    radius profiling, and robust absolute-value constraints.

## Formalization Notes

* **Omitted `P.real {0} < τ` hypothesis in Proposition `prop:profiling` (`radius_profiling`)**:
  The bilevel problem `(eq:bilevel)` restricts to `ρ > 0`, whereas `ρ_P(θ) = 0` when
  `P {0} ≥ τ`, which violates `ρ > 0` and can give `V(θ, 0) < inf_{ρ > 0, F_θ(ρ) ≥ τ} V(θ, ρ)`
  even with closed convex `X` and continuous bounded-below `f` (witnessed by
  `radius_profiling_counterexample_atom_at_zero` in `ProfiledGradient.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2604_05167

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

noncomputable section

/-! ### Section 1: Score-Based Uncertainty Sets and Gauge Regularity -/

/-- The Minkowski gauge function of a unit uncertainty set `C` evaluated at `u`. -/
def unitGauge {d : ℕ} (C : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  gauge C u

/-- Definitional characterization of `unitGauge`. -/
theorem unitGauge_def {d : ℕ} (C : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d)) :
    unitGauge C u = gauge C u := rfl

/-- Unfolding lemma for `unitGauge`. -/
@[simp]
theorem unitGauge_apply {d : ℕ} (C : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d)) : unitGauge C u = gauge C u := rfl

/-- The unit gauge is everywhere nonnegative. -/
theorem unitGauge_nonneg {d : ℕ} (C : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d)) : 0 ≤ unitGauge C u := gauge_nonneg u

/-- The unit gauge vanishes at the origin. -/
theorem unitGauge_zero {d : ℕ} (C : Set (EuclideanSpace ℝ (Fin d))) : unitGauge C 0 = 0 :=
  gauge_zero

/-- Nonnegative homogeneity of the unit gauge. -/
theorem unitGauge_smul_of_nonneg {d : ℕ} (C : Set (EuclideanSpace ℝ (Fin d)))
    {a : ℝ} (ha : 0 ≤ a) (u : EuclideanSpace ℝ (Fin d)) :
    unitGauge C (a • u) = a * unitGauge C u := gauge_smul_of_nonneg ha u

/-- For an origin convex body, the gauge is strictly positive away from the origin. -/
theorem unitGauge_pos_iff {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : Convex.IsOriginConvexBody C) {u : EuclideanSpace ℝ (Fin d)} :
    0 < unitGauge C u ↔ u ≠ 0 :=
  hC.toConvexBody.gauge_pos_iff hC.zero_mem_interior

/-- For an origin convex body, the gauge vanishes if and only if the vector is zero. -/
theorem unitGauge_eq_zero_iff {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : Convex.IsOriginConvexBody C) {u : EuclideanSpace ℝ (Fin d)} :
    unitGauge C u = 0 ↔ u = 0 :=
  gauge_eq_zero (absorbent_nhds_zero (mem_interior_iff_mem_nhds.1 hC.zero_mem_interior))
    ((NormedSpace.isVonNBounded_iff ℝ).2 hC.isBounded)

/-- The unit gauge of an origin convex body is continuous. -/
theorem continuous_unitGauge {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : Convex.IsOriginConvexBody C) : Continuous (unitGauge C) :=
  continuous_gauge hC.convex (mem_interior_iff_mem_nhds.1 hC.zero_mem_interior)

/-- The unit gauge of an origin convex body is Borel measurable. -/
theorem measurable_unitGauge {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : Convex.IsOriginConvexBody C) : Measurable (unitGauge C) :=
  (continuous_unitGauge hC).measurable

/-- The parameterized uncertainty set of radius `ρ` generated by unit set `C`. -/
def uncertaintySet {d : ℕ} (C : Set (EuclideanSpace ℝ (Fin d))) (ρ : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) := {u | unitGauge C u ≤ ρ}

/-- Definitional characterization of `uncertaintySet`. -/
theorem uncertaintySet_def {d : ℕ} (C : Set (EuclideanSpace ℝ (Fin d))) (ρ : ℝ) :
    uncertaintySet C ρ = {u | unitGauge C u ≤ ρ} := rfl

/-- Membership characterization for `uncertaintySet`. -/
@[simp, grind =]
theorem mem_uncertaintySet_iff {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    {ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} :
    u ∈ uncertaintySet C ρ ↔ unitGauge C u ≤ ρ := Iff.rfl

/-- For an origin convex body `C` and positive radius `ρ > 0`, the uncertainty set equals the
dilate `ρ • C`. -/
theorem uncertaintySet_eq_smul {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : Convex.IsOriginConvexBody C) {ρ : ℝ} (hρ : 0 < ρ) :
    uncertaintySet C ρ = ρ • C := by
  ext u
  exact hC.toConvexBody.gauge_le_iff_mem_smul hC.zero_mem_interior hρ

/-- At radius zero, the uncertainty set of an origin convex body is `{0}`. -/
theorem uncertaintySet_zero {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : Convex.IsOriginConvexBody C) : uncertaintySet C 0 = {0} := by
  ext u
  simp only [mem_uncertaintySet_iff, mem_singleton_iff]
  exact ⟨fun hu => (unitGauge_eq_zero_iff hC).1 (le_antisymm hu (unitGauge_nonneg C u)),
    fun hu => hu ▸ (unitGauge_zero C).le⟩

/-- For an origin convex body `C` and nonnegative radius `ρ ≥ 0`, `uncertaintySet C ρ = ρ • C`. -/
theorem uncertaintySet_eq_smul_of_nonneg {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : Convex.IsOriginConvexBody C) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    uncertaintySet C ρ = ρ • C := by
  rcases hρ.eq_or_lt with rfl | hρ_pos
  · rw [uncertaintySet_zero hC, zero_smul_set hC.nonempty, Set.singleton_zero]
  · exact uncertaintySet_eq_smul hC hρ_pos

/-- Monotonicity of `uncertaintySet` with respect to the radius `ρ`. -/
theorem uncertaintySet_mono {d : ℕ} (C : Set (EuclideanSpace ℝ (Fin d)))
    {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) : uncertaintySet C ρ₁ ⊆ uncertaintySet C ρ₂ :=
  fun _ hu => hu.trans h

/-- The uncertainty set of an origin convex body is compact for every radius. -/
theorem isCompact_uncertaintySet {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : Convex.IsOriginConvexBody C) (ρ : ℝ) : IsCompact (uncertaintySet C ρ) := by
  rcases lt_trichotomy ρ 0 with hρ | rfl | hρ
  · have h_empty : uncertaintySet C ρ = ∅ := by
      ext u
      simp only [mem_uncertaintySet_iff, mem_empty_iff_false, iff_false, not_le]
      exact hρ.trans_le (unitGauge_nonneg C u)
    rw [h_empty]
    exact isCompact_empty
  · rw [uncertaintySet_zero hC]
    exact isCompact_singleton
  · rw [uncertaintySet_eq_smul hC hρ]
    exact hC.isCompact.smul ρ

/-- The uncertainty set of an origin convex body is convex for every radius. -/
theorem convex_uncertaintySet {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : Convex.IsOriginConvexBody C) (ρ : ℝ) : Convex ℝ (uncertaintySet C ρ) :=
  hC.convex.setOfPred_gauge_le hC.zero_mem
    (absorbent_nhds_zero (mem_interior_iff_mem_nhds.1 hC.zero_mem_interior)) ρ

/-- For a positive radius, the origin lies in the interior of the uncertainty set. -/
theorem zero_mem_interior_uncertaintySet {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : Convex.IsOriginConvexBody C) {ρ : ℝ} (hρ : 0 < ρ) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (uncertaintySet C ρ) := by
  have h_open : IsOpen {u : EuclideanSpace ℝ (Fin d) | unitGauge C u < ρ} :=
    isOpen_lt (continuous_unitGauge hC) continuous_const
  have h_nhds : {u : EuclideanSpace ℝ (Fin d) | unitGauge C u < ρ} ∈
      𝓝 (0 : EuclideanSpace ℝ (Fin d)) :=
    h_open.mem_nhds (by simpa [unitGauge_zero] using hρ)
  have h_sub : {u : EuclideanSpace ℝ (Fin d) | unitGauge C u < ρ} ⊆ uncertaintySet C ρ :=
    fun _ hu => mem_uncertaintySet_iff.2 (le_of_lt hu)
  exact interior_mono h_sub (mem_interior_iff_mem_nhds.2 h_nhds)

/-- The uncertainty set of an origin convex body is Borel measurable for every radius. -/
theorem measurableSet_uncertaintySet {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : Convex.IsOriginConvexBody C) (ρ : ℝ) : MeasurableSet (uncertaintySet C ρ) :=
  measurableSet_le (measurable_unitGauge hC) measurable_const

/-- For positive radius `ρ > 0`, the uncertainty set `uncertaintySet C ρ` is itself an origin
convex body. -/
theorem isOriginConvexBody_uncertaintySet {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : Convex.IsOriginConvexBody C) {ρ : ℝ} (hρ : 0 < ρ) :
    Convex.IsOriginConvexBody (uncertaintySet C ρ) :=
  ⟨isCompact_uncertaintySet hC ρ, convex_uncertaintySet hC ρ,
    zero_mem_interior_uncertaintySet hC hρ⟩

/-! ### Section 2: Support Function, Scaling, and Robust Absolute-Value Constraints -/

/-- For a nonempty set whose directional inner-product image is bounded above, `Convex.supportFun`
and `VariationalAnalysis.supportFun (innerₗ _)` agree. -/
theorem coe_supportFun_eq_variationalSupportFun_of_bddAbove {d : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin d))} (hne : C.Nonempty)
    (w : EuclideanSpace ℝ (Fin d)) (hbdd : BddAbove ((fun u ↦ ⟪u, w⟫) '' C)) :
    (Convex.supportFun C w : EReal) =
      VariationalAnalysis.supportFun (innerₗ (EuclideanSpace ℝ (Fin d))) C w := by
  rw [Convex.supportFun_def, VariationalAnalysis.supportFun_apply]
  refine le_antisymm ?_ ?_
  · obtain ⟨u₀, hu₀⟩ := hne
    have h_ne_bot : (⨆ u ∈ C, ((innerₗ (EuclideanSpace ℝ (Fin d)) u w : ℝ) : EReal)) ≠ ⊥ :=
      fun hbot => EReal.coe_ne_bot _ (le_bot_iff.1 (hbot ▸
        le_iSup₂ (f := fun u (_ : u ∈ C) => (innerₗ _ u w : EReal)) u₀ hu₀))
    cases hsup : (⨆ u ∈ C, ((innerₗ (EuclideanSpace ℝ (Fin d)) u w : ℝ) : EReal)) with
    | bot => exact absurd hsup h_ne_bot
    | top => exact le_top
    | coe r =>
      rw [EReal.coe_le_coe_iff]
      refine csSup_le ⟨⟪u₀, w⟫, u₀, hu₀, rfl⟩ ?_
      rintro _ ⟨u, hu, rfl⟩
      exact EReal.coe_le_coe_iff.1 (hsup ▸ (le_iSup₂
        (f := fun u (_ : u ∈ C) => (innerₗ (EuclideanSpace ℝ (Fin d)) u w : EReal)) u hu).trans_eq'
        (by rw [innerₗ_apply_apply]))
  · refine iSup₂_le fun u hu => ?_
    rw [innerₗ_apply_apply, EReal.coe_le_coe_iff]
    exact le_csSup hbdd (mem_image_of_mem _ hu)

/-- For a nonempty bounded set, `Convex.supportFun` and `VariationalAnalysis.supportFun (innerₗ _)`
agree. -/
theorem coe_supportFun_eq_variationalSupportFun {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hne : C.Nonempty) (hbdd : Bornology.IsBounded C) (w : EuclideanSpace ℝ (Fin d)) :
    (Convex.supportFun C w : EReal) =
      VariationalAnalysis.supportFun (innerₗ (EuclideanSpace ℝ (Fin d))) C w :=
  coe_supportFun_eq_variationalSupportFun_of_bddAbove hne w (Convex.bddAbove_inner_image hbdd w)

/-- Helper lemma: if `C` is nonempty and its directional image is not bounded above, then the
extended-real support function equals `⊤`. -/
private theorem variationalSupportFun_eq_top_of_not_bddAbove {d : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin d))} (hne : C.Nonempty)
    (w : EuclideanSpace ℝ (Fin d)) (hnbdd : ¬ BddAbove ((fun u ↦ ⟪u, w⟫) '' C)) :
    VariationalAnalysis.supportFun (innerₗ (EuclideanSpace ℝ (Fin d))) C w = ⊤ := by
  rw [VariationalAnalysis.supportFun_apply]
  refine top_le_iff.1 ?_
  by_contra h_ne_top
  obtain ⟨u₀, hu₀⟩ := hne
  have h_ne_bot : (⨆ u ∈ C, ((innerₗ (EuclideanSpace ℝ (Fin d)) u w : ℝ) : EReal)) ≠ ⊥ :=
    fun hbot => EReal.coe_ne_bot _ (le_bot_iff.1 (hbot ▸
      le_iSup₂ (f := fun u (_ : u ∈ C) => (innerₗ _ u w : EReal)) u₀ hu₀))
  cases hsup : (⨆ u ∈ C, ((innerₗ (EuclideanSpace ℝ (Fin d)) u w : ℝ) : EReal)) with
  | bot => exact absurd hsup h_ne_bot
  | top => exact absurd (le_of_eq hsup.symm) h_ne_top
  | coe M =>
    apply hnbdd
    refine ⟨M, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact EReal.coe_le_coe_iff.1 (hsup ▸ (le_iSup₂
      (f := fun u (_ : u ∈ C) => (innerₗ (EuclideanSpace ℝ (Fin d)) u w : EReal)) u hu).trans_eq'
      (by rw [innerₗ_apply_apply]))

/-- Helper lemma: directional inner-product image commutes with scalar dilation of `C`. -/
private theorem inner_image_smul {d : ℕ} (C : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    (fun u ↦ ⟪u, w⟫) '' (ρ • C) = ρ • ((fun u ↦ ⟪u, w⟫) '' C) := by
  ext t
  simp only [mem_image, mem_smul_set, smul_eq_mul]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨⟪u, w⟫, ⟨u, hu, rfl⟩, (real_inner_smul_left u w ρ).symm⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, h⟩
    exact ⟨ρ • u, ⟨u, hu, rfl⟩, by rw [real_inner_smul_left, h]⟩

/-- Positive scaling of the extended-real support function under set dilation
(`lem:support-scaling`). -/
theorem variationalSupportFun_smul {d : ℕ} (C : Set (EuclideanSpace ℝ (Fin d)))
    {ρ : ℝ} (hρ : 0 < ρ) (w : EuclideanSpace ℝ (Fin d)) :
    VariationalAnalysis.supportFun (innerₗ (EuclideanSpace ℝ (Fin d))) (ρ • C) w =
      (ρ : EReal) * VariationalAnalysis.supportFun (innerₗ (EuclideanSpace ℝ (Fin d))) C w := by
  obtain rfl | hne := C.eq_empty_or_nonempty
  · simp [smul_set_empty, EReal.coe_mul_bot_of_pos hρ]
  · have h_img := inner_image_smul C ρ w
    by_cases hbdd : BddAbove ((fun u ↦ ⟪u, w⟫) '' C)
    · have hbdd_smul : BddAbove ((fun u ↦ ⟪u, w⟫) '' (ρ • C)) := by
        rw [h_img]
        exact hbdd.smul_of_nonneg hρ.le
      rw [← coe_supportFun_eq_variationalSupportFun_of_bddAbove hne w hbdd,
        ← coe_supportFun_eq_variationalSupportFun_of_bddAbove hne.smul_set w hbdd_smul,
        ← EReal.coe_mul, Convex.supportFun_def, Convex.supportFun_def, h_img,
        Real.sSup_smul_of_nonneg hρ.le, smul_eq_mul]
    · have hbdd_smul : ¬ BddAbove ((fun u ↦ ⟪u, w⟫) '' (ρ • C)) := by
        intro ⟨M, hM⟩
        apply hbdd
        refine ⟨M / ρ, ?_⟩
        rintro _ ⟨u, hu, rfl⟩
        have hle : ρ * ⟪u, w⟫ ≤ M := by
          rw [← real_inner_smul_left]
          exact hM (mem_image_of_mem _ (smul_mem_smul_set hu))
        exact (le_div_iff₀' hρ).2 hle
      rw [variationalSupportFun_eq_top_of_not_bddAbove hne w hbdd,
        variationalSupportFun_eq_top_of_not_bddAbove hne.smul_set w hbdd_smul,
        EReal.coe_mul_top_of_pos hρ]

/-- For an origin convex body and positive radius `ρ > 0`, the support function of the uncertainty
set equals `ρ * Convex.supportFun C w`. -/
theorem supportFun_uncertaintySet_eq_mul {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : Convex.IsOriginConvexBody C) {ρ : ℝ} (hρ : 0 < ρ) (w : EuclideanSpace ℝ (Fin d)) :
    Convex.supportFun (uncertaintySet C ρ) w = ρ * Convex.supportFun C w := by
  rw [uncertaintySet_eq_smul hC hρ,
    Convex.supportFun_smul_set_of_nonneg hC.nonempty hC.isBounded hρ.le w]

/-- For an origin convex body and nonnegative radius `ρ ≥ 0`, the support function of the
uncertainty set equals `ρ * Convex.supportFun C w`. -/
theorem supportFun_uncertaintySet_eq_mul_of_nonneg {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : Convex.IsOriginConvexBody C) {ρ : ℝ} (hρ : 0 ≤ ρ) (w : EuclideanSpace ℝ (Fin d)) :
    Convex.supportFun (uncertaintySet C ρ) w = ρ * Convex.supportFun C w := by
  rw [uncertaintySet_eq_smul_of_nonneg hC hρ,
    Convex.supportFun_smul_set_of_nonneg hC.nonempty hC.isBounded hρ w]

/-- For a centrally symmetric set `C`, the support function is even:
`Convex.supportFun C (-w) = Convex.supportFun C w`. -/
theorem supportFun_neg_eq_of_centrallySymmetric {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hsymm : ∀ u ∈ C, -u ∈ C) (w : EuclideanSpace ℝ (Fin d)) :
    Convex.supportFun C (-w) = Convex.supportFun C w := by
  have hneg : -C = C := by
    ext u
    exact ⟨fun hu => by simpa using hsymm (-u) hu, fun hu => by simpa using hsymm u hu⟩
  rw [← Convex.supportFun_neg, hneg]

/-- The support function of a nonempty compact set is continuous (in fact Lipschitz). -/
theorem continuous_supportFun {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hne : C.Nonempty) (hcpt : IsCompact C) :
    Continuous (Convex.supportFun C) := by
  obtain ⟨R, hRpos, hR⟩ := hcpt.isBounded.exists_pos_norm_le
  let K : ℝ≥0 := ⟨R, hRpos.le⟩
  have h_lip : LipschitzWith K (Convex.supportFun C) := by
    refine LipschitzWith.of_le_add_mul K fun w₁ w₂ => ?_
    rw [dist_eq_norm, Convex.supportFun_def]
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have h1 : ⟪u, w₁⟫ = ⟪u, w₂⟫ + ⟪u, w₁ - w₂⟫ := by
      rw [← inner_add_right, add_sub_cancel]
    have h2 : ⟪u, w₂⟫ ≤ Convex.supportFun C w₂ :=
      Convex.inner_le_supportFun hcpt.isBounded hu w₂
    have h3 : ⟪u, w₁ - w₂⟫ ≤ (K : ℝ) * ‖w₁ - w₂‖ := by
      calc ⟪u, w₁ - w₂⟫ ≤ ‖u‖ * ‖w₁ - w₂‖ := real_inner_le_norm _ _
        _ ≤ R * ‖w₁ - w₂‖ := mul_le_mul_of_nonneg_right (hR u hu) (norm_nonneg _)
        _ = (K : ℝ) * ‖w₁ - w₂‖ := rfl
    linarith
  exact h_lip.continuous

/-- Helper lemma: shifting a finite real summand across an inequality in `EReal`. -/
private theorem ereal_coe_add_le_coe_iff {f b : ℝ} {x : EReal} :
    (f : EReal) + x ≤ (b : EReal) ↔ x ≤ ((b - f : ℝ) : EReal) := by
  induction x using EReal.rec with
  | bot => simp
  | coe r =>
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  | top =>
    rw [EReal.coe_add_top]
    exact ⟨fun h => absurd (top_le_iff.1 h) (EReal.coe_ne_top b),
      fun h => absurd (top_le_iff.1 h) (EReal.coe_ne_top (b - f))⟩

/-- Extended-real equivalence for robust absolute-value constraints. -/
theorem variationalSupportFun_robust_abs_iff {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d)))
    (f : ℝ) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    (⨆ u ∈ U, ((|f + ⟪w, u⟫| : ℝ) : EReal)) ≤ (b : EReal) ↔
      (f : EReal) + VariationalAnalysis.supportFun (innerₗ (EuclideanSpace ℝ (Fin d))) U w ≤
          (b : EReal) ∧
        (-f : EReal) + VariationalAnalysis.supportFun (innerₗ (EuclideanSpace ℝ (Fin d))) U (-w) ≤
          (b : EReal) := by
  have h1 : (⨆ u ∈ U, ((innerₗ (EuclideanSpace ℝ (Fin d)) u w : ℝ) : EReal)) ≤
      ((b - f : ℝ) : EReal) ↔ ∀ u ∈ U, f + ⟪w, u⟫ ≤ b := by
    simp only [iSup_le_iff, innerₗ_apply_apply, EReal.coe_le_coe_iff]
    exact forall₂_congr fun u _ =>
      ⟨fun h => by linarith [real_inner_comm u w], fun h => by linarith [real_inner_comm u w]⟩
  have h2 : (⨆ u ∈ U, ((innerₗ (EuclideanSpace ℝ (Fin d)) u (-w) : ℝ) : EReal)) ≤
      ((b - (-f : ℝ) : ℝ) : EReal) ↔ ∀ u ∈ U, -(f + ⟪w, u⟫) ≤ b := by
    simp only [iSup_le_iff, innerₗ_apply_apply, EReal.coe_le_coe_iff, inner_neg_right]
    exact forall₂_congr fun u _ =>
      ⟨fun h => by linarith [real_inner_comm u w], fun h => by linarith [real_inner_comm u w]⟩
  have h0 : (⨆ u ∈ U, ((|f + ⟪w, u⟫| : ℝ) : EReal)) ≤ (b : EReal) ↔
      (∀ u ∈ U, f + ⟪w, u⟫ ≤ b) ∧ (∀ u ∈ U, -(f + ⟪w, u⟫) ≤ b) := by
    simp only [iSup_le_iff, EReal.coe_le_coe_iff, abs_le']
    exact forall₂_and
  rw [VariationalAnalysis.supportFun_apply, VariationalAnalysis.supportFun_apply,
    ereal_coe_add_le_coe_iff, ← EReal.coe_neg f, ereal_coe_add_le_coe_iff, h0, h1, h2]

/-- Deterministic reformulation of a robust absolute-value constraint over a nonempty bounded
uncertainty set into two support-function inequalities. -/
theorem forall_abs_inner_le_iff {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hne : U.Nonempty) (hbdd : Bornology.IsBounded U)
    (f : ℝ) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    (∀ u ∈ U, |f + ⟪w, u⟫| ≤ b) ↔
      f + Convex.supportFun U w ≤ b ∧ -f + Convex.supportFun U (-w) ≤ b := by
  have h_ereal := variationalSupportFun_robust_abs_iff U f w b
  rw [← coe_supportFun_eq_variationalSupportFun hne hbdd w,
    ← coe_supportFun_eq_variationalSupportFun hne hbdd (-w)] at h_ereal
  simp only [iSup_le_iff, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_le_coe_iff] at h_ereal
  exact h_ereal

/-- Supremum form of the robust absolute-value constraint reformulation. -/
theorem supportFun_robust_abs_iff {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hne : U.Nonempty) (hbdd : Bornology.IsBounded U)
    (f : ℝ) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    sSup ((fun u ↦ |f + ⟪w, u⟫|) '' U) ≤ b ↔
      f + Convex.supportFun U w ≤ b ∧ -f + Convex.supportFun U (-w) ≤ b := by
  have h_bdd_abs : BddAbove ((fun u ↦ |f + ⟪w, u⟫|) '' U) := by
    obtain ⟨R, hR⟩ := hbdd.exists_norm_le
    refine ⟨|f| + ‖w‖ * R, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    calc |f + ⟪w, u⟫| ≤ |f| + |⟪w, u⟫| := abs_add_le _ _
      _ ≤ |f| + ‖w‖ * ‖u‖ := add_le_add_right (abs_real_inner_le_norm w u) _
      _ ≤ |f| + ‖w‖ * R :=
        add_le_add_right (mul_le_mul_of_nonneg_left (hR u hu) (norm_nonneg w)) _
  have h_sup : sSup ((fun u ↦ |f + ⟪w, u⟫|) '' U) ≤ b ↔ ∀ u ∈ U, |f + ⟪w, u⟫| ≤ b := by
    refine ⟨fun h u hu => (le_csSup h_bdd_abs (mem_image_of_mem _ hu)).trans h,
      fun h => csSup_le (hne.image _) ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact h u hu
  exact h_sup.trans (forall_abs_inner_le_iff hne hbdd f w b)

/-- For a centrally symmetric nonempty bounded uncertainty set, a robust absolute-value
constraint simplifies to `|f| + Convex.supportFun U w ≤ b`. -/
theorem forall_abs_inner_le_iff_of_centrallySymmetric {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hne : U.Nonempty) (hbdd : Bornology.IsBounded U)
    (hsymm : ∀ u ∈ U, -u ∈ U) (f : ℝ) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    (∀ u ∈ U, |f + ⟪w, u⟫| ≤ b) ↔ |f| + Convex.supportFun U w ≤ b := by
  rw [forall_abs_inner_le_iff hne hbdd f w b, supportFun_neg_eq_of_centrallySymmetric hsymm w]
  rcases le_total 0 f with hf | hf
  · rw [abs_of_nonneg hf]
    exact ⟨fun h => h.1, fun h => ⟨h, by linarith⟩⟩
  · rw [abs_of_nonpos hf]
    exact ⟨fun h => h.2, fun h => ⟨by linarith, h⟩⟩

/-! ### Section 3: Robust Optimization Value Function and Slater Strong Duality -/

/-- The robust feasible set of decisions `x ∈ X` satisfying `a j x + Convex.supportFun
(uncertaintySet C ρ) (w j) ≤ b j` for every constraint index `j`. -/
def robustFeasible {d n_x m : ℕ} (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (a : Fin m → EuclideanSpace ℝ (Fin n_x) → ℝ) (w : Fin m → EuclideanSpace ℝ (Fin d))
    (b : Fin m → ℝ) (C : Set (EuclideanSpace ℝ (Fin d))) (ρ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n_x)) :=
  {x ∈ X | ∀ j, a j x + Convex.supportFun (uncertaintySet C ρ) (w j) ≤ b j}

/-- Definitional characterization of `robustFeasible`. -/
theorem robustFeasible_def {d n_x m : ℕ} (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (a : Fin m → EuclideanSpace ℝ (Fin n_x) → ℝ) (w : Fin m → EuclideanSpace ℝ (Fin d))
    (b : Fin m → ℝ) (C : Set (EuclideanSpace ℝ (Fin d))) (ρ : ℝ) :
    robustFeasible X a w b C ρ =
      {x ∈ X | ∀ j, a j x + Convex.supportFun (uncertaintySet C ρ) (w j) ≤ b j} := rfl

/-- Membership characterization for `robustFeasible`. -/
@[simp, grind =]
theorem mem_robustFeasible_iff {d n_x m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n_x))}
    {a : Fin m → EuclideanSpace ℝ (Fin n_x) → ℝ} {w : Fin m → EuclideanSpace ℝ (Fin d)}
    {b : Fin m → ℝ} {C : Set (EuclideanSpace ℝ (Fin d))} {ρ : ℝ}
    {x : EuclideanSpace ℝ (Fin n_x)} :
    x ∈ robustFeasible X a w b C ρ ↔
      x ∈ X ∧ ∀ j, a j x + Convex.supportFun (uncertaintySet C ρ) (w j) ≤ b j := Iff.rfl

/-- The robust optimization value function `V(C, ρ)` in `EReal`, taking value `⊤` when
infeasible and `⊥` when unbounded below. -/
def robustValue {d n_x m : ℕ} (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (f : EuclideanSpace ℝ (Fin n_x) → WithTop ℝ) (a : Fin m → EuclideanSpace ℝ (Fin n_x) → ℝ)
    (w : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d))) (ρ : ℝ) : EReal :=
  sInf ((fun x ↦ (f x).toEReal) '' robustFeasible X a w b C ρ)

/-- Definitional characterization of `robustValue`. -/
theorem robustValue_def {d n_x m : ℕ} (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (f : EuclideanSpace ℝ (Fin n_x) → WithTop ℝ) (a : Fin m → EuclideanSpace ℝ (Fin n_x) → ℝ)
    (w : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d))) (ρ : ℝ) :
    robustValue X f a w b C ρ =
      sInf ((fun x ↦ (f x).toEReal) '' robustFeasible X a w b C ρ) := rfl

/-- Parameter-independent core of the Lagrange dual function:
`q̃(μ) = ⨅ x ∈ X, (f x + ∑ j, μ j * a j x)`. -/
def lagrangeDualBase {n_x m : ℕ} (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (f : EuclideanSpace ℝ (Fin n_x) → WithTop ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin n_x) → ℝ) (μ : Fin m → ℝ) : EReal :=
  ⨅ x ∈ X, ((f x).toEReal + ((∑ j, μ j * a j x : ℝ) : EReal))

/-- Definitional characterization of `lagrangeDualBase`. -/
theorem lagrangeDualBase_def {n_x m : ℕ} (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (f : EuclideanSpace ℝ (Fin n_x) → WithTop ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin n_x) → ℝ) (μ : Fin m → ℝ) :
    lagrangeDualBase X f a μ =
      ⨅ x ∈ X, ((f x).toEReal + ((∑ j, μ j * a j x : ℝ) : EReal)) := rfl

/-- The Lagrange dual function `q(μ; C, ρ)` for the robust optimization problem. -/
def lagrangeDual {d n_x m : ℕ} (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (f : EuclideanSpace ℝ (Fin n_x) → WithTop ℝ) (a : Fin m → EuclideanSpace ℝ (Fin n_x) → ℝ)
    (w : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d))) (ρ : ℝ) (μ : Fin m → ℝ) : EReal :=
  lagrangeDualBase X f a μ +
    ((∑ j, μ j * (Convex.supportFun (uncertaintySet C ρ) (w j) - b j) : ℝ) : EReal)

/-- Definitional characterization of `lagrangeDual`. -/
theorem lagrangeDual_def {d n_x m : ℕ} (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (f : EuclideanSpace ℝ (Fin n_x) → WithTop ℝ) (a : Fin m → EuclideanSpace ℝ (Fin n_x) → ℝ)
    (w : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d))) (ρ : ℝ) (μ : Fin m → ℝ) :
    lagrangeDual X f a w b C ρ μ =
      lagrangeDualBase X f a μ +
        ((∑ j, μ j * (Convex.supportFun (uncertaintySet C ρ) (w j) - b j) : ℝ) : EReal) := rfl

/-- Helper lemma: adding a finite real constant commutes with an indexed infimum in `EReal`. -/
private theorem ereal_iInf_add_coe {ι : Sort*} (g : ι → EReal) (c : ℝ) :
    (⨅ i, g i) + (c : EReal) = ⨅ i, (g i + (c : EReal)) := by
  have h1 : ∀ z : EReal, z + (c : EReal) = z - ((-c : ℝ) : EReal) := fun z => by
    rw [sub_eq_add_neg, ← EReal.coe_neg, neg_neg]
  simp_rw [h1]
  exact (EReal.iInf_sub_coe g (-c)).symm

/-- Unsplit infimum formula for `lagrangeDual`. -/
theorem lagrangeDual_eq_iInf {d n_x m : ℕ} (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (f : EuclideanSpace ℝ (Fin n_x) → WithTop ℝ) (a : Fin m → EuclideanSpace ℝ (Fin n_x) → ℝ)
    (w : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d))) (ρ : ℝ) (μ : Fin m → ℝ) :
    lagrangeDual X f a w b C ρ μ =
      ⨅ x ∈ X, ((f x).toEReal +
        ((∑ j, μ j * (a j x + Convex.supportFun (uncertaintySet C ρ) (w j) - b j) : ℝ) :
          EReal)) := by
  rw [lagrangeDual_def, lagrangeDualBase_def]
  set c : ℝ := ∑ j, μ j * (Convex.supportFun (uncertaintySet C ρ) (w j) - b j)
  have h_outer :
      (⨅ x, ⨅ (_ : x ∈ X), ((f x).toEReal + ((∑ j, μ j * a j x : ℝ) : EReal))) + (c : EReal) =
      ⨅ x, ((⨅ (_ : x ∈ X), ((f x).toEReal + ((∑ j, μ j * a j x : ℝ) : EReal))) +
        (c : EReal)) :=
    ereal_iInf_add_coe _ c
  rw [h_outer]
  refine iInf_congr fun x => ?_
  rw [ereal_iInf_add_coe]
  refine iInf_congr fun _ => ?_
  rw [add_assoc, ← EReal.coe_add]
  congr 2
  simp only [c, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The set of optimal nonnegative Lagrange multipliers `argmax_{μ ≥ 0} q(μ; C, ρ)`. -/
def dualOptimizerSet {d n_x m : ℕ} (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (f : EuclideanSpace ℝ (Fin n_x) → WithTop ℝ) (a : Fin m → EuclideanSpace ℝ (Fin n_x) → ℝ)
    (w : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d))) (ρ : ℝ) : Set (Fin m → ℝ) :=
  {μ | (∀ j, 0 ≤ μ j) ∧
    ∀ ν, (∀ j, 0 ≤ ν j) → lagrangeDual X f a w b C ρ ν ≤ lagrangeDual X f a w b C ρ μ}

/-- Definitional characterization of `dualOptimizerSet`. -/
theorem dualOptimizerSet_def {d n_x m : ℕ} (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (f : EuclideanSpace ℝ (Fin n_x) → WithTop ℝ) (a : Fin m → EuclideanSpace ℝ (Fin n_x) → ℝ)
    (w : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d))) (ρ : ℝ) :
    dualOptimizerSet X f a w b C ρ =
      {μ | (∀ j, 0 ≤ μ j) ∧
        ∀ ν, (∀ j, 0 ≤ ν j) → lagrangeDual X f a w b C ρ ν ≤ lagrangeDual X f a w b C ρ μ} := rfl

/-- Membership characterization for `dualOptimizerSet`. -/
@[simp, grind =]
theorem mem_dualOptimizerSet_iff {d n_x m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n_x))}
    {f : EuclideanSpace ℝ (Fin n_x) → WithTop ℝ} {a : Fin m → EuclideanSpace ℝ (Fin n_x) → ℝ}
    {w : Fin m → EuclideanSpace ℝ (Fin d)} {b : Fin m → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin d))} {ρ : ℝ} {μ : Fin m → ℝ} :
    μ ∈ dualOptimizerSet X f a w b C ρ ↔
      (∀ j, 0 ≤ μ j) ∧
        ∀ ν, (∀ j, 0 ≤ ν j) → lagrangeDual X f a w b C ρ ν ≤ lagrangeDual X f a w b C ρ μ :=
  Iff.rfl

/-- Supremum characterization of membership in `dualOptimizerSet`. -/
theorem mem_dualOptimizerSet_iff_eq_iSup {d n_x m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n_x))}
    {f : EuclideanSpace ℝ (Fin n_x) → WithTop ℝ} {a : Fin m → EuclideanSpace ℝ (Fin n_x) → ℝ}
    {w : Fin m → EuclideanSpace ℝ (Fin d)} {b : Fin m → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin d))} {ρ : ℝ} {μ : Fin m → ℝ} :
    μ ∈ dualOptimizerSet X f a w b C ρ ↔
      (∀ j, 0 ≤ μ j) ∧
        lagrangeDual X f a w b C ρ μ =
          ⨆ ν ∈ {ν : Fin m → ℝ | ∀ j, 0 ≤ ν j}, lagrangeDual X f a w b C ρ ν := by
  rw [mem_dualOptimizerSet_iff]
  refine and_congr_right fun hμ => ⟨fun h => ?_, fun h ν hν => ?_⟩
  · exact le_antisymm (le_iSup₂ (f := fun ν (_ : ν ∈ {ν | ∀ j, 0 ≤ ν j}) =>
      lagrangeDual X f a w b C ρ ν) μ hμ) (iSup₂_le h)
  · rw [h]
    exact le_iSup₂ (f := fun ν (_ : ν ∈ {ν | ∀ j, 0 ≤ ν j}) =>
      lagrangeDual X f a w b C ρ ν) ν hν

/-- Slater's strict feasibility and lower-boundedness condition for the robust convex program. -/
def HasSlaterCondition {d n_x m : ℕ} (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (f : EuclideanSpace ℝ (Fin n_x) → WithTop ℝ) (a : Fin m → EuclideanSpace ℝ (Fin n_x) → ℝ)
    (w : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d))) (ρ : ℝ) : Prop :=
  (∃ M : ℝ, ∀ x ∈ X, (M : WithTop ℝ) ≤ f x) ∧
    ∃ xbar ∈ intrinsicInterior ℝ X, f xbar < ⊤ ∧
      ∀ j, a j xbar + Convex.supportFun (uncertaintySet C ρ) (w j) < b j

/-- Definitional characterization of `HasSlaterCondition`. -/
theorem hasSlaterCondition_def {d n_x m : ℕ} (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (f : EuclideanSpace ℝ (Fin n_x) → WithTop ℝ) (a : Fin m → EuclideanSpace ℝ (Fin n_x) → ℝ)
    (w : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d))) (ρ : ℝ) :
    HasSlaterCondition X f a w b C ρ ↔
      (∃ M : ℝ, ∀ x ∈ X, (M : WithTop ℝ) ≤ f x) ∧
        ∃ xbar ∈ intrinsicInterior ℝ X, f xbar < ⊤ ∧
          ∀ j, a j xbar + Convex.supportFun (uncertaintySet C ρ) (w j) < b j := Iff.rfl

/-- **Weak duality**: for every nonnegative multiplier vector `μ ≥ 0`, the Lagrange dual value
bounds the robust primal optimal value from below. -/
theorem weak_duality {d n_x m : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (f : EuclideanSpace ℝ (Fin n_x) → WithTop ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin n_x) → ℝ)
    (w : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d))) (ρ : ℝ)
    (μ : Fin m → ℝ) (hμ : ∀ j, 0 ≤ μ j) :
    lagrangeDual X f a w b C ρ μ ≤ robustValue X f a w b C ρ := by
  rw [lagrangeDual_eq_iInf, robustValue_def]
  set q : EReal := ⨅ x ∈ X, ((f x).toEReal +
    ((∑ j, μ j * (a j x + Convex.supportFun (uncertaintySet C ρ) (w j) - b j) : ℝ) : EReal))
  refine le_sInf ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_robustFeasible_iff] at hx
  have h_sum_nonpos :
      ∑ j, μ j * (a j x + Convex.supportFun (uncertaintySet C ρ) (w j) - b j) ≤ 0 :=
    Finset.sum_nonpos fun j _ =>
      mul_nonpos_of_nonneg_of_nonpos (hμ j) (sub_nonpos.2 (hx.2 j))
  calc q ≤ (f x).toEReal +
        ((∑ j, μ j * (a j x + Convex.supportFun (uncertaintySet C ρ) (w j) - b j) : ℝ) :
          EReal) :=
        iInf₂_le x hx.1
    _ ≤ (f x).toEReal + (0 : EReal) :=
        add_le_add_right (EReal.coe_le_coe_iff.2 h_sum_nonpos) _
    _ = (f x).toEReal := add_zero _

/-- Helper lemma for ray separation: if `c₀ < c₁ + t * d` for all `t > 0`, then `0 ≤ d`. -/
private theorem nonneg_of_forall_pos_lt_add_mul {c₀ c₁ d : ℝ}
    (h : ∀ t : ℝ, 0 < t → c₀ < c₁ + t * d) : 0 ≤ d := by
  by_contra hd
  rw [not_le] at hd
  set t : ℝ := max 1 ((c₀ - c₁) / d + 1)
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have ht_le : (c₀ - c₁) / d + 1 ≤ t := le_max_right _ _
  have hmul : t * d ≤ ((c₀ - c₁) / d + 1) * d := mul_le_mul_of_nonpos_right ht_le hd.le
  have heq : ((c₀ - c₁) / d + 1) * d = (c₀ - c₁) + d := by
    rw [add_mul, div_mul_cancel₀ _ hd.ne, one_mul]
  linarith [h t ht_pos]

/-- **Strong duality and dual attainment**: under convexity of `X`, `f`, and `a`, and Slater's
condition, the robust optimal value is finite, the set of optimal nonnegative dual multipliers is
nonempty, and strong duality holds with zero duality gap. -/
theorem strong_duality_and_dual_attainment {d n_x m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))}
    {f : EuclideanSpace ℝ (Fin n_x) → WithTop ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin n_x) → ℝ}
    {w : Fin m → EuclideanSpace ℝ (Fin d)} {b : Fin m → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin d))} {ρ : ℝ}
    (hX : Convex ℝ X)
    (hf : Convex ℝ {p : EuclideanSpace ℝ (Fin n_x) × ℝ | f p.1 ≤ (p.2 : WithTop ℝ)})
    (ha : ∀ j, ConvexOn ℝ X (a j))
    (hslater : HasSlaterCondition X f a w b C ρ) :
    (⊥ < robustValue X f a w b C ρ ∧ robustValue X f a w b C ρ < ⊤) ∧
      (dualOptimizerSet X f a w b C ρ).Nonempty ∧
      (⨆ μ ∈ {μ : Fin m → ℝ | ∀ j, 0 ≤ μ j},
        lagrangeDual X f a w b C ρ μ) = robustValue X f a w b C ρ := by
  obtain ⟨⟨M, hM⟩, xbar, hxbar_ri, hxbar_top, hxbar_strict⟩ := hslater
  have hxbar_X : xbar ∈ X := intrinsicInterior_subset hxbar_ri
  have hxbar_feas : xbar ∈ robustFeasible X a w b C ρ :=
    ⟨hxbar_X, fun j => le_of_lt (hxbar_strict j)⟩
  obtain ⟨ybar, hybar⟩ : ∃ ybar : ℝ, f xbar = (ybar : WithTop ℝ) := by
    cases hfx : f xbar with
    | top => simp [hfx] at hxbar_top
    | coe y => exact ⟨y, rfl⟩
  have h_M_le_val : (M : EReal) ≤ robustValue X f a w b C ρ := by
    rw [robustValue_def]
    refine le_sInf ?_
    rintro _ ⟨x, hx, rfl⟩
    simpa [WithTop.toEReal_coe] using WithTop.toEReal_le_toEReal_iff.2 (hM x hx.1)
  have h_bot_lt_val : ⊥ < robustValue X f a w b C ρ :=
    (EReal.bot_lt_coe M).trans_le h_M_le_val
  have h_val_le : robustValue X f a w b C ρ ≤ (ybar : EReal) := by
    rw [robustValue_def, ← WithTop.toEReal_coe ybar, ← hybar]
    exact sInf_le ⟨xbar, hxbar_feas, rfl⟩
  have h_val_lt_top : robustValue X f a w b C ρ < ⊤ :=
    h_val_le.trans_lt (EReal.coe_lt_top ybar)
  obtain ⟨vStar, hvStar⟩ : ∃ vStar : ℝ, robustValue X f a w b C ρ = (vStar : EReal) := by
    cases hval : robustValue X f a w b C ρ with
    | bot => simp [hval] at h_bot_lt_val
    | top => simp [hval] at h_val_lt_top
    | coe v => exact ⟨v, rfl⟩
  let g : Fin m → EuclideanSpace ℝ (Fin n_x) → ℝ :=
    fun j x => a j x + Convex.supportFun (uncertaintySet C ρ) (w j) - b j
  let S : Set ((Fin m → ℝ) × ℝ) :=
    {p | ∃ x ∈ X, ∃ y : ℝ, f x = (y : WithTop ℝ) ∧ y < p.2 ∧ ∀ j, g j x < p.1 j}
  have hS_open : IsOpen S := by
    have h_eq : S = ⋃ (x : EuclideanSpace ℝ (Fin n_x)), ⋃ (_ : x ∈ X),
        ⋃ (y : ℝ), ⋃ (_ : f x = (y : WithTop ℝ)),
        ((Set.pi Set.univ fun j => Set.Ioi (g j x)) ×ˢ Set.Ioi y) := by
      ext ⟨u, r⟩
      simp only [S, mem_iUnion, mem_prod, Set.mem_pi, mem_Ioi, mem_ofPred_eq]
      constructor
      · rintro ⟨x, hx, y, hfx, hr, hu⟩
        exact ⟨x, hx, y, hfx, ⟨fun j _ => hu j, hr⟩⟩
      · rintro ⟨x, hx, y, hfx, ⟨hu, hr⟩⟩
        exact ⟨x, hx, y, hfx, hr, fun j => hu j (mem_univ j)⟩
    rw [h_eq]
    refine isOpen_iUnion fun x => isOpen_iUnion fun _ => isOpen_iUnion fun y =>
      isOpen_iUnion fun _ => ?_
    exact (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi).prod isOpen_Ioi
  have hS_convex : Convex ℝ S := by
    rintro ⟨u₁, r₁⟩ ⟨x₁, hx₁, y₁, hfx₁, hr₁, hu₁⟩
      ⟨u₂, r₂⟩ ⟨x₂, hx₂, y₂, hfx₂, hr₂, hu₂⟩ t₁ t₂ ht₁ ht₂ ht
    have h_pos_or : 0 < t₁ ∨ 0 < t₂ := by
      by_contra h_not
      simp only [not_or, not_lt] at h_not
      linarith
    have hx_comb : t₁ • x₁ + t₂ • x₂ ∈ X := hX hx₁ hx₂ ht₁ ht₂ ht
    have hf_comb : f (t₁ • x₁ + t₂ • x₂) ≤ ((t₁ * y₁ + t₂ * y₂ : ℝ) : WithTop ℝ) := by
      have hp₁ : (x₁, y₁) ∈ {p : EuclideanSpace ℝ (Fin n_x) × ℝ | f p.1 ≤ (p.2 : WithTop ℝ)} :=
        le_of_eq hfx₁
      have hp₂ : (x₂, y₂) ∈ {p : EuclideanSpace ℝ (Fin n_x) × ℝ | f p.1 ≤ (p.2 : WithTop ℝ)} :=
        le_of_eq hfx₂
      simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using hf hp₁ hp₂ ht₁ ht₂ ht
    obtain ⟨y, hy⟩ : ∃ y : ℝ, f (t₁ • x₁ + t₂ • x₂) = (y : WithTop ℝ) := by
      have hf_lt_top : f (t₁ • x₁ + t₂ • x₂) < ⊤ := hf_comb.trans_lt (WithTop.coe_lt_top _)
      cases hfx : f (t₁ • x₁ + t₂ • x₂) with
      | top => simp [hfx] at hf_lt_top
      | coe y => exact ⟨y, rfl⟩
    have hy_le : y ≤ t₁ * y₁ + t₂ * y₂ := by
      rw [hy] at hf_comb
      exact WithTop.coe_le_coe.1 hf_comb
    have hr_lt : y < t₁ * r₁ + t₂ * r₂ := by
      refine hy_le.trans_lt ?_
      rcases h_pos_or with ht₁_pos | ht₂_pos
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hr₁ ht₁_pos)
          (mul_le_mul_of_nonneg_left hr₂.le ht₂)
      · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hr₁.le ht₁)
          (mul_lt_mul_of_pos_left hr₂ ht₂_pos)
    refine ⟨t₁ • x₁ + t₂ • x₂, hx_comb, y, hy, hr_lt, fun j => ?_⟩
    have ha_le : a j (t₁ • x₁ + t₂ • x₂) ≤ t₁ * a j x₁ + t₂ * a j x₂ := by
      simpa [smul_eq_mul] using (ha j).2 hx₁ hx₂ ht₁ ht₂ ht
    set c_j : ℝ := Convex.supportFun (uncertaintySet C ρ) (w j) - b j
    have h_const : c_j = t₁ * c_j + t₂ * c_j := by
      calc c_j = (t₁ + t₂) * c_j := by rw [ht, one_mul]
        _ = t₁ * c_j + t₂ * c_j := add_mul t₁ t₂ c_j
    have hg_le : g j (t₁ • x₁ + t₂ • x₂) ≤ t₁ * g j x₁ + t₂ * g j x₂ := by
      dsimp only [g]
      linarith
    refine hg_le.trans_lt ?_
    rcases h_pos_or with ht₁_pos | ht₂_pos
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hu₁ j) ht₁_pos)
        (mul_le_mul_of_nonneg_left (hu₂ j).le ht₂)
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hu₁ j).le ht₁)
        (mul_lt_mul_of_pos_left (hu₂ j) ht₂_pos)
  have h_not_mem : ((0 : Fin m → ℝ), vStar) ∉ S := by
    rintro ⟨x, hx, y, hfx, hy_lt, hg_lt⟩
    have hx_feas : x ∈ robustFeasible X a w b C ρ :=
      ⟨hx, fun j => le_of_lt (sub_neg.1 (hg_lt j))⟩
    have hv_le : (vStar : EReal) ≤ (y : EReal) := by
      rw [← hvStar, ← WithTop.toEReal_coe y, ← hfx, robustValue_def]
      exact sInf_le ⟨x, hx_feas, rfl⟩
    exact (EReal.coe_le_coe_iff.1 hv_le).not_gt hy_lt
  obtain ⟨φ, hφ⟩ := geometric_hahn_banach_point_open hS_convex hS_open h_not_mem
  let lam : Fin m → ℝ := fun j => φ (Pi.single j 1, 0)
  let alpha : ℝ := φ (0, 1)
  have hφ_eval : ∀ (u : Fin m → ℝ) (r : ℝ),
      φ (u, r) = (∑ j : Fin m, lam j * u j) + alpha * r := by
    intro u r
    have h_decomp : ((u, r) : (Fin m → ℝ) × ℝ) =
        (∑ j : Fin m, u j • (Pi.single j (1 : ℝ), (0 : ℝ))) +
          r • ((0 : Fin m → ℝ), (1 : ℝ)) := by
      ext j
      · rw [Prod.fst_add, Prod.fst_sum]
        simp [Pi.single_apply]
      · rw [Prod.snd_add, Prod.snd_sum]
        simp
    conv_lhs => rw [h_decomp]
    rw [map_add, map_sum, map_smul, smul_eq_mul, mul_comm r alpha]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have h_alpha_nonneg : 0 ≤ alpha := by
    refine nonneg_of_forall_pos_lt_add_mul (c₀ := alpha * vStar) (c₁ := alpha * (ybar + 1))
      fun t ht => ?_
    have ht_mem : ((0 : Fin m → ℝ), ybar + 1 + t) ∈ S :=
      ⟨xbar, hxbar_X, ybar, hybar, by linarith, fun j => sub_neg.2 (hxbar_strict j)⟩
    have h_sep := hφ (0, ybar + 1 + t) ht_mem
    rw [hφ_eval, hφ_eval] at h_sep
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] at h_sep
    linarith
  have h_lam_nonneg : ∀ j, 0 ≤ lam j := by
    intro j
    refine nonneg_of_forall_pos_lt_add_mul (c₀ := alpha * vStar) (c₁ := alpha * (ybar + 1))
      fun t ht => ?_
    have ht_mem : (Pi.single j t, ybar + 1) ∈ S := by
      refine ⟨xbar, hxbar_X, ybar, hybar, lt_add_one ybar, fun k => ?_⟩
      by_cases hkj : k = j
      · subst hkj
        simp only [Pi.single_eq_same]
        linarith [sub_neg.2 (hxbar_strict k)]
      · simp only [Pi.single_eq_of_ne hkj]
        exact sub_neg.2 (hxbar_strict k)
    have h_sep := hφ (Pi.single j t, ybar + 1) ht_mem
    rw [hφ_eval, hφ_eval] at h_sep
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] at h_sep
    have h_sum_single : (∑ k : Fin m, lam k * (Pi.single j t : Fin m → ℝ) k) = lam j * t := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        simp [Pi.single_eq_of_ne hkj]
      · simp
    rw [h_sum_single] at h_sep
    linarith
  have h_alpha_pos : 0 < alpha := by
    refine lt_of_le_of_ne h_alpha_nonneg ?_
    intro h_zero
    have h_half_mem : ((fun j => g j xbar / 2), ybar + 1) ∈ S := by
      refine ⟨xbar, hxbar_X, ybar, hybar, lt_add_one ybar, fun j => ?_⟩
      have hgj : g j xbar < 0 := sub_neg.2 (hxbar_strict j)
      linarith
    have h_sep := hφ ((fun j => g j xbar / 2), ybar + 1) h_half_mem
    rw [hφ_eval, hφ_eval, ← h_zero] at h_sep
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] at h_sep
    have h_sum_nonpos : ∑ j : Fin m, lam j * (g j xbar / 2) ≤ 0 :=
      Finset.sum_nonpos fun j _ =>
        mul_nonpos_of_nonneg_of_nonpos (h_lam_nonneg j) (by linarith [sub_neg.2 (hxbar_strict j)])
    linarith
  let muStar : Fin m → ℝ := fun j => lam j / alpha
  have h_muStar_nonneg : ∀ j, 0 ≤ muStar j := fun j => div_nonneg (h_lam_nonneg j) h_alpha_pos.le
  have h_dual_ge : (vStar : EReal) ≤ lagrangeDual X f a w b C ρ muStar := by
    rw [lagrangeDual_eq_iInf]
    refine le_iInf₂ fun x hx => ?_
    cases hfx : f x with
    | top =>
      rw [WithTop.toEReal_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
    | coe y =>
      rw [WithTop.toEReal_coe, ← EReal.coe_add, EReal.coe_le_coe_iff]
      refine le_of_forall_pos_lt_add fun eps heps => ?_
      have h_c_pos : 0 < 1 + ∑ j : Fin m, muStar j := by
        have h_sum_nonneg : 0 ≤ ∑ j : Fin m, muStar j :=
          Finset.sum_nonneg fun j _ => h_muStar_nonneg j
        linarith
      set delta : ℝ := eps / (1 + ∑ j : Fin m, muStar j)
      have h_delta_pos : 0 < delta := div_pos heps h_c_pos
      have h_mem : ((fun j => g j x + delta), y + delta) ∈ S :=
        ⟨x, hx, y, hfx, lt_add_of_pos_right y h_delta_pos,
          fun j => lt_add_of_pos_right (g j x) h_delta_pos⟩
      have h_sep := hφ ((fun j => g j x + delta), y + delta) h_mem
      rw [hφ_eval, hφ_eval] at h_sep
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] at h_sep
      have h_div : vStar <
          (∑ j : Fin m, muStar j * (g j x + delta)) + (y + delta) := by
        have h_eq : alpha * ((∑ j : Fin m, muStar j * (g j x + delta)) + (y + delta)) =
            (∑ j : Fin m, lam j * (g j x + delta)) + alpha * (y + delta) := by
          rw [mul_add, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [muStar]
          field_simp [h_alpha_pos.ne']
        exact lt_of_mul_lt_mul_left (h_eq ▸ h_sep) h_alpha_pos.le
      have h_expand : (∑ j : Fin m, muStar j * (g j x + delta)) + (y + delta) =
          (y + ∑ j : Fin m, muStar j * g j x) + delta * (1 + ∑ j : Fin m, muStar j) := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        ring
      rw [h_expand, div_mul_cancel₀ eps h_c_pos.ne'] at h_div
      exact h_div
  have h_dual_le : lagrangeDual X f a w b C ρ muStar ≤ (vStar : EReal) := by
    rw [← hvStar]
    exact weak_duality X f a w b C ρ muStar h_muStar_nonneg
  have h_dual_eq : lagrangeDual X f a w b C ρ muStar = (vStar : EReal) :=
    le_antisymm h_dual_le h_dual_ge
  have h_opt : muStar ∈ dualOptimizerSet X f a w b C ρ := by
    refine ⟨h_muStar_nonneg, fun ν hν => ?_⟩
    rw [h_dual_eq, ← hvStar]
    exact weak_duality X f a w b C ρ ν hν
  have h_iSup_eq : (⨆ μ ∈ {μ : Fin m → ℝ | ∀ j, 0 ≤ μ j},
      lagrangeDual X f a w b C ρ μ) = robustValue X f a w b C ρ := by
    rw [hvStar, ← h_dual_eq]
    exact (mem_dualOptimizerSet_iff_eq_iSup.1 h_opt).2.symm
  exact ⟨⟨h_bot_lt_val, h_val_lt_top⟩, ⟨muStar, h_opt⟩, h_iSup_eq⟩

/-- Unconditional monotonicity of `robustValue` with respect to the uncertainty radius `ρ`. -/
theorem robustValue_mono_radius {d n_x m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))}
    {f : EuclideanSpace ℝ (Fin n_x) → WithTop ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin n_x) → ℝ}
    {w : Fin m → EuclideanSpace ℝ (Fin d)} {b : Fin m → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : Convex.IsOriginConvexBody C)
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ : ρ₁ ≤ ρ₂) :
    robustValue X f a w b C ρ₁ ≤ robustValue X f a w b C ρ₂ := by
  have h_sub : robustFeasible X a w b C ρ₂ ⊆ robustFeasible X a w b C ρ₁ := by
    intro x hx
    refine ⟨hx.1, fun j => ?_⟩
    have h_ne : (uncertaintySet C ρ₁).Nonempty := ⟨0, by simp [hρ₁]⟩
    have h_bdd : Bornology.IsBounded (uncertaintySet C ρ₂) :=
      (isCompact_uncertaintySet hC ρ₂).isBounded
    have h_sup : Convex.supportFun (uncertaintySet C ρ₁) (w j) ≤
        Convex.supportFun (uncertaintySet C ρ₂) (w j) :=
      Convex.supportFun_mono h_ne h_bdd (uncertaintySet_mono C hρ) (w j)
    linarith [hx.2 j]
  rw [robustValue_def, robustValue_def]
  exact sInf_le_sInf (image_mono h_sub)

/-! ### Section 4: Bilevel Problem and Radius Profiling -/

/-- The gauge score cumulative distribution function `F_C(r) = P(unitGauge C u ≤ r)`. -/
def scoreCdf {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (C : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ) : ℝ :=
  P.real {u | unitGauge C u ≤ r}

/-- Definitional characterization of `scoreCdf`. -/
theorem scoreCdf_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (C : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    scoreCdf P C r = P.real {u | unitGauge C u ≤ r} := rfl

/-- The `τ`-quantile radius `ρ_P(C) = inf {r > 0 | τ ≤ F_C(r)}`. -/
def quantileRadius {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (C : Set (EuclideanSpace ℝ (Fin d))) (τ : ℝ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ τ ≤ scoreCdf P C r}

/-- Definitional characterization of `quantileRadius`. -/
theorem quantileRadius_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (C : Set (EuclideanSpace ℝ (Fin d))) (τ : ℝ) :
    quantileRadius P C τ = sInf {r : ℝ | 0 < r ∧ τ ≤ scoreCdf P C r} := rfl

/-- The gauge score CDF is monotone nondecreasing. -/
theorem scoreCdf_mono {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P]
    (C : Set (EuclideanSpace ℝ (Fin d))) {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    scoreCdf P C r₁ ≤ scoreCdf P C r₂ :=
  MeasureTheory.measureReal_mono (fun _ hu => hu.trans h)

/-- The gauge score CDF of a probability measure converges to `1` as `r → +∞`. -/
theorem tendsto_scoreCdf_atTop {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] (C : Set (EuclideanSpace ℝ (Fin d))) :
    Tendsto (scoreCdf P C) atTop (𝓝 1) := by
  let s : ℝ → Set (EuclideanSpace ℝ (Fin d)) := fun r => {u | unitGauge C u ≤ r}
  have hm : Monotone s := fun _ _ h _ hu => hu.trans h
  have h_univ : (⋃ r : ℝ, s r) = Set.univ := by
    ext u
    simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨unitGauge C u, show unitGauge C u ≤ unitGauge C u from le_rfl⟩
  have h_meas : Tendsto (fun r => P (s r)) atTop (𝓝 1) := by
    have ht := tendsto_measure_iUnion_atTop (μ := P) hm
    rwa [h_univ, measure_univ] at ht
  have h_real : Tendsto (fun r => (P (s r)).toReal) atTop (𝓝 (1 : ℝ≥0∞).toReal) :=
    (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h_meas
  rw [ENNReal.toReal_one] at h_real
  exact h_real

/-- The gauge score CDF of a finite measure with respect to a regular unit set is
right-continuous everywhere. -/
theorem tendsto_scoreCdf_nhdsWithin_right {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : Convex.IsOriginConvexBody C) (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P]
    (r : ℝ) :
    Tendsto (scoreCdf P C) (𝓝[>] r) (𝓝 (scoreCdf P C r)) := by
  let s : ℝ → Set (EuclideanSpace ℝ (Fin d)) := fun t => {u | unitGauge C u ≤ t}
  have hs : ∀ t > r, NullMeasurableSet (s t) P := fun t _ =>
    (measurableSet_uncertaintySet hC t).nullMeasurableSet
  have hm : ∀ i j, r < i → i ≤ j → s i ⊆ s j := fun _ _ _ hij _ hu => hu.trans hij
  have hf : ∃ t > r, P (s t) ≠ ∞ := ⟨r + 1, lt_add_one r, measure_ne_top P _⟩
  have h_inter : (⋂ t > r, s t) = s r := by
    ext u
    simp only [mem_iInter, mem_ofPred_eq, s]
    exact ⟨fun h => le_of_forall_gt_imp_ge_of_dense h, fun h t ht => h.trans ht.le⟩
  have h_meas : Tendsto (fun t => P (s t)) (𝓝[>] r) (𝓝 (P (s r))) := by
    have ht := tendsto_measure_biInter_gt (μ := P) hs hm hf
    rwa [h_inter] at ht
  exact (ENNReal.tendsto_toReal (measure_ne_top P (s r))).comp h_meas

/-- Helper lemma: for `τ < 1` and a probability measure `P`, the upper-level radius set
`{r > 0 | τ ≤ scoreCdf P C r}` is nonempty. -/
private theorem quantileRadius_set_nonempty {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] (C : Set (EuclideanSpace ℝ (Fin d))) {τ : ℝ} (hτ : τ < 1) :
    {r : ℝ | 0 < r ∧ τ ≤ scoreCdf P C r}.Nonempty := by
  have h_ev : ∀ᶠ r in atTop, τ < scoreCdf P C r :=
    (tendsto_scoreCdf_atTop P C) (Ioi_mem_nhds hτ)
  obtain ⟨R, hR⟩ := (h_ev.and (eventually_gt_atTop (0 : ℝ))).exists
  exact ⟨R, hR.2, hR.1.le⟩

/-- Helper lemma: `{r > 0 | τ ≤ scoreCdf P C r}` is bounded below by `0`. -/
private theorem quantileRadius_set_bddBelow {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (C : Set (EuclideanSpace ℝ (Fin d))) (τ : ℝ) :
    BddBelow {r : ℝ | 0 < r ∧ τ ≤ scoreCdf P C r} :=
  ⟨0, fun _ hr => hr.1.le⟩

/-- The quantile radius is always nonnegative. -/
theorem quantileRadius_nonneg {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (C : Set (EuclideanSpace ℝ (Fin d))) (τ : ℝ) :
    0 ≤ quantileRadius P C τ :=
  Real.sInf_nonneg fun _ hr => hr.1.le

/-- By right-continuity of the score CDF, the quantile radius achieves coverage at least `τ`. -/
theorem scoreCdf_quantileRadius_ge {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : Convex.IsOriginConvexBody C) (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] {τ : ℝ} (hτ : τ < 1) :
    τ ≤ scoreCdf P C (quantileRadius P C τ) := by
  set E : Set ℝ := {r : ℝ | 0 < r ∧ τ ≤ scoreCdf P C r}
  set ρ : ℝ := quantileRadius P C τ
  have hE_ne : E.Nonempty := quantileRadius_set_nonempty P C hτ
  by_cases h_direct : ∃ r ∈ E, r ≤ ρ
  · obtain ⟨r, hrE, hrρ⟩ := h_direct
    exact hrE.2.trans (scoreCdf_mono P C hrρ)
  · push Not at h_direct
    have h_seq : ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝[>] ρ) ∧ ∀ n, r n ∈ E := by
      have h_mem : ∀ n : ℕ, ∃ x ∈ E, x < ρ + 1 / ((n : ℝ) + 1) := fun n =>
        exists_lt_of_csInf_lt hE_ne (lt_add_of_pos_right ρ (by positivity))
      choose r hrE hr_lt using h_mem
      refine ⟨r, tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_, hrE⟩
      · refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
        refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h_gt : ρ < r n := h_direct (r n) (hrE n)
        rw [Real.norm_of_nonneg (sub_nonneg.2 h_gt.le)]
        linarith [hr_lt n]
      · exact Eventually.of_forall fun n => h_direct (r n) (hrE n)
    obtain ⟨r, hr_tendsto, hrE⟩ := h_seq
    have h_cdf_tendsto : Tendsto (fun n => scoreCdf P C (r n)) atTop (𝓝 (scoreCdf P C ρ)) :=
      (tendsto_scoreCdf_nhdsWithin_right hC P ρ).comp hr_tendsto
    exact ge_of_tendsto h_cdf_tendsto (Eventually.of_forall fun n => (hrE n).2)

/-- If the origin has measure strictly less than `τ`, then the `τ`-quantile radius is strictly
positive. -/
theorem quantileRadius_pos_of_measure_singleton_zero_lt {d : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : Convex.IsOriginConvexBody C)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {τ : ℝ} (hτ : τ < 1) (h0 : P.real {0} < τ) :
    0 < quantileRadius P C τ := by
  have h_zero_set : {u : EuclideanSpace ℝ (Fin d) | unitGauge C u ≤ 0} = {0} := by
    ext u
    simp only [mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun hu => (unitGauge_eq_zero_iff hC).1 (le_antisymm hu (unitGauge_nonneg C u)),
      fun hu => hu ▸ (unitGauge_zero C).le⟩
  have h_cdf_zero : scoreCdf P C 0 < τ := by rwa [scoreCdf_def, h_zero_set]
  have h_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), scoreCdf P C r < τ :=
    (tendsto_scoreCdf_nhdsWithin_right hC P 0) (Iio_mem_nhds h_cdf_zero)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h_ev
  refine lt_of_lt_of_le hδ_pos ?_
  refine le_csInf (quantileRadius_set_nonempty P C hτ) ?_
  rintro r ⟨hr_pos, hr_tau⟩
  by_contra hr_lt
  rw [not_le] at hr_lt
  exact (hδ_sub ⟨hr_pos, hr_lt⟩).not_ge hr_tau

/-- Quantile-CDF equivalence: for `τ ∈ (0, 1)`, `τ ≤ scoreCdf P C r ↔ quantileRadius P C τ ≤ r`
for all `r : ℝ`. -/
theorem le_scoreCdf_iff_quantileRadius_le {d : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : Convex.IsOriginConvexBody C)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (r : ℝ) :
    τ ≤ scoreCdf P C r ↔ quantileRadius P C τ ≤ r := by
  constructor
  · intro hr
    rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
    · have h_empty : {u : EuclideanSpace ℝ (Fin d) | unitGauge C u ≤ r} = ∅ := by
        ext u
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
        exact hr_neg.trans_le (unitGauge_nonneg C u)
      have h_zero : scoreCdf P C r = 0 := by rw [scoreCdf_def, h_empty, measureReal_empty]
      linarith
    · have h_sub : Set.Ioi (0 : ℝ) ⊆ {s : ℝ | 0 < s ∧ τ ≤ scoreCdf P C s} := fun s hs =>
        ⟨hs, hr.trans (scoreCdf_mono P C hs.le)⟩
      have h_le : quantileRadius P C τ ≤ sInf (Set.Ioi (0 : ℝ)) :=
        csInf_le_csInf (quantileRadius_set_bddBelow P C τ) nonempty_Ioi h_sub
      simpa [csInf_Ioi] using h_le
    · exact csInf_le (quantileRadius_set_bddBelow P C τ) ⟨hr_pos, hr⟩
  · intro h_le
    exact (scoreCdf_quantileRadius_ge hC P hτ₁).trans (scoreCdf_mono P C h_le)

/-- Inner radius-profiling equality for a fixed origin convex body `C`: minimizing `robustValue`
over all positive radii `ρ > 0` satisfying the target coverage `τ ≤ scoreCdf P C ρ` equals
`robustValue` evaluated at `quantileRadius P C τ`. -/
theorem radius_profiling_inner {d n_x m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))}
    {f : EuclideanSpace ℝ (Fin n_x) → WithTop ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin n_x) → ℝ}
    {w : Fin m → EuclideanSpace ℝ (Fin d)} {b : Fin m → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : Convex.IsOriginConvexBody C)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (hP0 : P.real {0} < τ) :
    sInf ((fun ρ => robustValue X f a w b C ρ) ''
        {ρ : ℝ | 0 < ρ ∧ τ ≤ scoreCdf P C ρ}) =
      robustValue X f a w b C (quantileRadius P C τ) := by
  set ρStar : ℝ := quantileRadius P C τ
  have hρStar_pos : 0 < ρStar := quantileRadius_pos_of_measure_singleton_zero_lt hC P hτ₁ hP0
  have hρStar_mem : ρStar ∈ {ρ : ℝ | 0 < ρ ∧ τ ≤ scoreCdf P C ρ} :=
    ⟨hρStar_pos, scoreCdf_quantileRadius_ge hC P hτ₁⟩
  refine le_antisymm ?_ ?_
  · exact sInf_le ⟨ρStar, hρStar_mem, rfl⟩
  · refine le_sInf ?_
    rintro _ ⟨ρ, ⟨_, hρ_cov⟩, rfl⟩
    have h_le : ρStar ≤ ρ := (le_scoreCdf_iff_quantileRadius_le hC P hτ₀ hτ₁ ρ).1 hρ_cov
    exact robustValue_mono_radius hC hρStar_pos.le h_le

/-- **Radius profiling**: under gauge regularity, the coverage-constrained bilevel optimization
problem over `(θ, ρ)` with `θ ∈ Θ` and `ρ > 0` reduces to the single-stage optimization problem
over `θ ∈ Θ` evaluated at the quantile radius `quantileRadius P (C θ) τ`. Both the inner
profiling equality for each `θ ∈ Θ` and the outer bilevel equivalence hold. -/
theorem radius_profiling {ι : Type*} {d n_x m : ℕ}
    {Θ : Set ι} {C : ι → Set (EuclideanSpace ℝ (Fin d))}
    {X : Set (EuclideanSpace ℝ (Fin n_x))}
    {f : EuclideanSpace ℝ (Fin n_x) → WithTop ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin n_x) → ℝ}
    {w : Fin m → EuclideanSpace ℝ (Fin d)} {b : Fin m → ℝ}
    (hC : ∀ θ ∈ Θ, Convex.IsOriginConvexBody (C θ))
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (hP0 : ∀ θ ∈ Θ, P.real {0} < τ) :
    (∀ θ ∈ Θ,
      sInf ((fun ρ => robustValue X f a w b (C θ) ρ) ''
          {ρ : ℝ | 0 < ρ ∧ τ ≤ scoreCdf P (C θ) ρ}) =
        robustValue X f a w b (C θ) (quantileRadius P (C θ) τ)) ∧
    sInf ((fun p : ι × ℝ => robustValue X f a w b (C p.1) p.2) ''
        {p : ι × ℝ | p.1 ∈ Θ ∧ 0 < p.2 ∧ τ ≤ scoreCdf P (C p.1) p.2}) =
      sInf ((fun θ => robustValue X f a w b (C θ) (quantileRadius P (C θ) τ)) '' Θ) := by
  refine ⟨fun θ hθ => radius_profiling_inner (hC θ hθ) P hτ₀ hτ₁ (hP0 θ hθ), ?_⟩
  set S_bi : Set (ι × ℝ) := {p : ι × ℝ | p.1 ∈ Θ ∧ 0 < p.2 ∧ τ ≤ scoreCdf P (C p.1) p.2}
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨θ, hθ, rfl⟩
    have hp : (θ, quantileRadius P (C θ) τ) ∈ S_bi :=
      ⟨hθ, quantileRadius_pos_of_measure_singleton_zero_lt (hC θ hθ) P hτ₁ (hP0 θ hθ),
        scoreCdf_quantileRadius_ge (hC θ hθ) P hτ₁⟩
    exact sInf_le ⟨(θ, quantileRadius P (C θ) τ), hp, rfl⟩
  · refine le_sInf ?_
    rintro _ ⟨⟨θ, ρ⟩, ⟨hθ, _, hρ_cov⟩, rfl⟩
    have hρStar_pos : 0 < quantileRadius P (C θ) τ :=
      quantileRadius_pos_of_measure_singleton_zero_lt (hC θ hθ) P hτ₁ (hP0 θ hθ)
    have hρStar_le : quantileRadius P (C θ) τ ≤ ρ :=
      (le_scoreCdf_iff_quantileRadius_le (hC θ hθ) P hτ₀ hτ₁ ρ).1 hρ_cov
    calc sInf ((fun θ => robustValue X f a w b (C θ) (quantileRadius P (C θ) τ)) '' Θ)
        ≤ robustValue X f a w b (C θ) (quantileRadius P (C θ) τ) :=
          sInf_le ⟨θ, hθ, rfl⟩
      _ ≤ robustValue X f a w b (C θ) ρ :=
          robustValue_mono_radius (hC θ hθ) hρStar_pos.le hρStar_le

/-! ### Section 5: Canonical Non-Vacuity Witnesses -/

/-- Joint satisfiability witness for Slater's condition and strong duality in dimension `2`. -/
theorem exists_slater_and_strong_duality_witness :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 2)))
      (f : EuclideanSpace ℝ (Fin 2) → WithTop ℝ)
      (a : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (w : Fin 1 → EuclideanSpace ℝ (Fin 2)) (b : Fin 1 → ℝ)
      (C : Set (EuclideanSpace ℝ (Fin 2))) (ρ : ℝ),
      Convex.IsOriginConvexBody C ∧ 0 < ρ ∧ Convex ℝ X ∧
        Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | f p.1 ≤ (p.2 : WithTop ℝ)} ∧
        (∀ j, ConvexOn ℝ X (a j)) ∧
        HasSlaterCondition X f a w b C ρ ∧
        (dualOptimizerSet X f a w b C ρ).Nonempty := by
  let f : EuclideanSpace ℝ (Fin 2) → WithTop ℝ := fun x => (‖x‖ : WithTop ℝ)
  have hf_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | f p.1 ≤ (p.2 : WithTop ℝ)} := by
    rintro ⟨x₁, r₁⟩ hr₁ ⟨x₂, r₂⟩ hr₂ t₁ t₂ ht₁ ht₂ _
    simp only [f, mem_ofPred_eq, WithTop.coe_le_coe] at hr₁ hr₂ ⊢
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    calc ‖t₁ • x₁ + t₂ • x₂‖ ≤ ‖t₁ • x₁‖ + ‖t₂ • x₂‖ := norm_add_le _ _
      _ = t₁ * ‖x₁‖ + t₂ * ‖x₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ht₁, Real.norm_of_nonneg ht₂]
      _ ≤ t₁ * r₁ + t₂ * r₂ :=
        add_le_add (mul_le_mul_of_nonneg_left hr₁ ht₁) (mul_le_mul_of_nonneg_left hr₂ ht₂)
  let C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  have hC : Convex.IsOriginConvexBody C := Convex.isOriginConvexBody_closedBall zero_lt_one
  let a : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ => 0
  let w : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ => 0
  let b : Fin 1 → ℝ := fun _ => 1
  have h_sup : Convex.supportFun (uncertaintySet C 1) 0 = 0 := by
    rw [supportFun_uncertaintySet_eq_mul hC zero_lt_one 0,
      Convex.supportFun_closedBall zero_le_one 0, norm_zero, mul_zero, mul_zero]
  have hslater : HasSlaterCondition (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) f a w b C 1 := by
    refine ⟨⟨0, fun x _ => WithTop.coe_le_coe.2 (norm_nonneg x)⟩, 0,
      interior_subset_intrinsicInterior (by simp), ?_, fun _ => by simp [a, w, b, h_sup]⟩
    change (‖(0 : EuclideanSpace ℝ (Fin 2))‖ : WithTop ℝ) < ⊤
    exact WithTop.coe_lt_top _
  exact ⟨Set.univ, f, a, w, b, C, 1, hC, zero_lt_one, convex_univ,
    hf_conv, fun _ => convexOn_const 0 convex_univ, hslater,
    (strong_duality_and_dual_attainment convex_univ hf_conv
      (fun _ => convexOn_const 0 convex_univ) hslater).2.1⟩

/-- Joint satisfiability witness for the coverage-constrained bilevel radius-profiling theorem in
dimension `2`. -/
theorem exists_radius_profiling_witness :
    ∃ (Θ : Set ℝ) (C : ℝ → Set (EuclideanSpace ℝ (Fin 2)))
      (X : Set (EuclideanSpace ℝ (Fin 2)))
      (f : EuclideanSpace ℝ (Fin 2) → WithTop ℝ)
      (a : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (w : Fin 1 → EuclideanSpace ℝ (Fin 2)) (b : Fin 1 → ℝ)
      (P : Measure (EuclideanSpace ℝ (Fin 2))) (_ : IsProbabilityMeasure P) (τ : ℝ),
      (∀ θ ∈ Θ, Convex.IsOriginConvexBody (C θ)) ∧
        0 < τ ∧ τ < 1 ∧ (∀ θ ∈ Θ, P.real {0} < τ) ∧
        sInf ((fun p : ℝ × ℝ => robustValue X f a w b (C p.1) p.2) ''
            {p : ℝ × ℝ | p.1 ∈ Θ ∧ 0 < p.2 ∧ τ ≤ scoreCdf P (C p.1) p.2}) =
          sInf ((fun θ => robustValue X f a w b (C θ) (quantileRadius P (C θ) τ)) '' Θ) := by
  let u₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
  have hu₀_ne : u₀ ≠ 0 := by
    intro h
    have h0 := congrArg (fun x => (WithLp.equiv 2 (Fin 2 → ℝ)) x 0) h
    simp [u₀] at h0
  let P : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac u₀
  have hP0 : P.real {0} < (1 / 2 : ℝ) := by
    have hnot : u₀ ∉ ({0} : Set (EuclideanSpace ℝ (Fin 2))) := by
      simpa [mem_singleton_iff] using hu₀_ne
    have hdirac : P {0} = 0 := by
      rw [Measure.dirac_apply' u₀ (measurableSet_singleton 0), Set.indicator_of_notMem hnot]
    simp [Measure.real, hdirac]
  let C : ℝ → Set (EuclideanSpace ℝ (Fin 2)) := fun _ => Metric.closedBall 0 1
  let f : EuclideanSpace ℝ (Fin 2) → WithTop ℝ := fun x => (‖x‖ : WithTop ℝ)
  have hC : ∀ θ ∈ ({1} : Set ℝ), Convex.IsOriginConvexBody (C θ) :=
    fun _ _ => Convex.isOriginConvexBody_closedBall zero_lt_one
  refine ⟨{1}, C, Set.univ, f, fun _ _ => 0, fun _ => 0, fun _ => 1, P, inferInstance, 1 / 2,
    hC, by norm_num, by norm_num, fun _ _ => hP0, ?_⟩
  exact (radius_profiling hC P (by norm_num) (by norm_num) (fun _ _ => hP0)).2

end

end Papers.arxiv_2604_05167
