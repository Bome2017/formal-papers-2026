module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato Loureiro, Torbjørn Cunis,
   "Worst-Case Probability Bounds for Finite-Horizon Safety under Moment Uncertainty",
   arXiv:2608.20121, https://arxiv.org/abs/2608.20121. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Papers.arxiv_2608_20121.OccupationLiouville

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Infinite-Dimensional Measure Program, Upper Bound, and Attainment

This module formalizes (in Lean with standard axioms) the infinite-dimensional linear program over
nonnegative measures for finite-horizon probabilistic safety under moment uncertainty:
- the spatial projection-pushforward operator `projX` sending space-time measures on
  `ℝ × StateSpace n` to their spatial marginals on `StateSpace n`;
- the chance-upper measure linear program `IsChanceUpperFeasible`, `chanceUpperSet`, and
  `chanceUpperOpt` together with attainment `chanceUpperOpt_eq`;
- the weak Liouville constraint `IsWeakLiouville` on global `C^1` test functions (and its
  localization `IsWeakLiouville.eq_of_contDiffOn` to open neighborhoods of `[0, T] × X`) and the
  full infinite-dimensional measure program (`IsMeasureProgramFeasible`, `measureProgramSet`,
  `measureProgramOpt`, `measureProgramOptEReal`);
- total-mass bounds `measureProgram_tv_bounds`, the relaxation upper bound
  `worstCaseFixedTimeProb_le_measureProgramOpt`, a weak-convergence domination criterion
  `measure_le_of_forall_integral_bcf_le`, and attainment `measureProgramOpt_attained`.

## Main declarations

- `Papers.arxiv_2608_20121.projX`, `Papers.arxiv_2608_20121.supportedOn_projX`,
  `Papers.arxiv_2608_20121.integral_projX`: spatial marginalization of space-time measures.
- `Papers.arxiv_2608_20121.IsChanceUpperFeasible`, `Papers.arxiv_2608_20121.chanceUpperSet`,
  `Papers.arxiv_2608_20121.chanceUpperOpt`, `Papers.arxiv_2608_20121.chanceUpperOpt_eq`:
  measure-domination formulation of set probability.
- `Papers.arxiv_2608_20121.IsWeakLiouville`,
  `Papers.arxiv_2608_20121.IsMeasureProgramFeasible`,
  `Papers.arxiv_2608_20121.measureProgramOpt`: infinite-dimensional measure program.
- `Papers.arxiv_2608_20121.measureProgram_tv_bounds`: uniform mass bounds on feasible tuples.
- `Papers.arxiv_2608_20121.worstCaseFixedTimeProb_le_measureProgramOpt`,
  `Papers.arxiv_2608_20121.worstCaseFixedTimeProbEReal_le_measureProgramOptEReal`: relaxation
  upper bound on the worst-case fixed-time unsafe probability.
- `Papers.arxiv_2608_20121.measure_le_of_forall_integral_bcf_le`,
  `Papers.arxiv_2608_20121.measureProgramOpt_attained`: weak-star closedness of domination and
  existence of an optimal measure tuple.

## Source correspondence

- `sn-article.tex`: `\label{sec:measure_program}`,
  `\label{theorem:inf_min}`.

## Formalization Notes

None in this module.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal

namespace Papers.arxiv_2608_20121

noncomputable section

/-! ### 1. Spatial Projection-Pushforward -/

/-- The spatial projection-pushforward (marginalization) `π_#^x η` of a space-time measure `η`
along `Prod.snd`. -/
def projX {n : ℕ} (η : Measure (ℝ × StateSpace n)) : Measure (StateSpace n) :=
  η.map Prod.snd

/-- Defining equality for `projX`. -/
theorem projX_def {n : ℕ} (η : Measure (ℝ × StateSpace n)) :
    projX η = η.map Prod.snd := rfl

/-- Pushing forward a finite space-time measure along `Prod.snd` yields a finite spatial
measure. -/
instance isFiniteMeasure_projX {n : ℕ} (η : Measure (ℝ × StateSpace n)) [IsFiniteMeasure η] :
    IsFiniteMeasure (projX η) := by
  rw [projX_def]
  infer_instance

/-- If `η` is supported on `[0, T] × X` with `X` measurable, then `projX η` is supported on
`X`. -/
theorem supportedOn_projX {n : ℕ} {T : ℝ} {X : Set (StateSpace n)}
    {η : Measure (ℝ × StateSpace n)} (hη : SupportedOn (Icc 0 T ×ˢ X) η) (hX : MeasurableSet X) :
    SupportedOn X (projX η) := by
  rw [projX_def]
  exact supportedOn_map hη measurable_snd.aemeasurable hX fun _ hp ↦ hp.2

/-- Evaluating `projX η` on a measurable spatial set `B` equals `η (Set.univ ×ˢ B)`. -/
theorem projX_apply {n : ℕ} (η : Measure (ℝ × StateSpace n)) {B : Set (StateSpace n)}
    (hB : MeasurableSet B) :
    projX η B = η (Set.univ ×ˢ B) := by
  rw [projX_def, Measure.map_apply measurable_snd hB]
  congr 1
  ext ⟨t, x⟩
  simp

/-- Real-valued mass assigned by `projX η` to a measurable spatial set `B`. -/
theorem projX_real_apply {n : ℕ} (η : Measure (ℝ × StateSpace n)) {B : Set (StateSpace n)}
    (hB : MeasurableSet B) :
    (projX η).real B = η.real (Set.univ ×ˢ B) := by
  simp [Measure.real, projX_apply η hB]

/-- Total real-valued mass is preserved under `projX`. -/
theorem projX_real_univ {n : ℕ} (η : Measure (ℝ × StateSpace n)) :
    (projX η).real Set.univ = η.real Set.univ := by
  simp [Measure.real, projX_apply η MeasurableSet.univ]

/-- Integrating a function continuous on compact `X` against `projX η` equals integrating its
spatial pullback against `η`. -/
theorem integral_projX {n : ℕ} {T : ℝ} {X : Set (StateSpace n)}
    {η : Measure (ℝ × StateSpace n)} (hη : SupportedOn (Icc 0 T ×ˢ X) η) (hX : IsCompact X)
    {g : StateSpace n → ℝ} (hg : ContinuousOn g X) :
    ∫ x, g x ∂(projX η) = ∫ z, g z.2 ∂η := by
  have hproj : SupportedOn X (projX η) := supportedOn_projX hη hX.isClosed.measurableSet
  have hg_int : Integrable g (projX η) := hproj.integrable_of_continuousOn hX hg
  rw [projX_def, MeasureTheory.integral_map measurable_snd.aemeasurable hg_int.aestronglyMeasurable]

/-- Integrating a bounded continuous function against `projX η` equals integrating its spatial
pullback against `η` for any finite space-time measure `η`. -/
theorem integral_projX_bcf {n : ℕ} (η : Measure (ℝ × StateSpace n)) [IsFiniteMeasure η]
    (g : StateSpace n →ᵇ ℝ) :
    ∫ x, g x ∂(projX η) = ∫ z, g z.2 ∂η := by
  have hg_int : Integrable g (projX η) := g.integrable (projX η)
  rw [projX_def, MeasureTheory.integral_map measurable_snd.aemeasurable hg_int.aestronglyMeasurable]

/-! ### 2. Chance-Upper Linear Program -/

/-- Feasibility predicate for the chance-upper measure linear program: `μ₁` is supported on `K`
and dominated by `μ₂`. -/
def IsChanceUpperFeasible {E : Type*} [MeasurableSpace E] (K : Set E) (μ₂ μ₁ : Measure E) :
    Prop :=
  SupportedOn K μ₁ ∧ μ₁ ≤ μ₂

/-- Defining equality for `IsChanceUpperFeasible`. -/
theorem isChanceUpperFeasible_def {E : Type*} [MeasurableSpace E] (K : Set E)
    (μ₂ μ₁ : Measure E) :
    IsChanceUpperFeasible K μ₂ μ₁ = (SupportedOn K μ₁ ∧ μ₁ ≤ μ₂) := rfl

/-- Characterization of `IsChanceUpperFeasible`. -/
@[simp, grind =]
theorem isChanceUpperFeasible_iff {E : Type*} [MeasurableSpace E] (K : Set E)
    (μ₂ μ₁ : Measure E) :
    IsChanceUpperFeasible K μ₂ μ₁ ↔ SupportedOn K μ₁ ∧ μ₁ ≤ μ₂ := Iff.rfl

/-- Domination by a measure supported on `X` is equivalent to the existence of a nonnegative
slack measure supported on `X`. -/
theorem measure_le_iff_exists_add_supportedOn {E : Type*} [MeasurableSpace E] {X : Set E}
    {μ₂ μ₁ : Measure E} (hμ₂ : SupportedOn X μ₂) :
    μ₁ ≤ μ₂ ↔ ∃ μ_z : Measure E, SupportedOn X μ_z ∧ μ₁ + μ_z = μ₂ := by
  constructor
  · intro hle
    have : IsFiniteMeasure μ₂ := hμ₂.1
    have : IsFiniteMeasure μ₁ := isFiniteMeasure_of_le μ₂ hle
    refine ⟨μ₂ - μ₁, ⟨inferInstance, le_antisymm ((Measure.sub_le Xᶜ).trans_eq hμ₂.2) zero_le⟩,
      ?_⟩
    rw [add_comm, Measure.sub_add_cancel_of_le hle]
  · rintro ⟨μ_z, _, rfl⟩
    exact Measure.le_add_right le_rfl

/-- Equivalence between the domination constraint in `IsChanceUpperFeasible` and the explicit
slack-measure formulation on `X`. -/
theorem isChanceUpperFeasible_iff_exists_add {E : Type*} [MeasurableSpace E] {X K : Set E}
    {μ₂ μ₁ : Measure E} (hμ₂ : SupportedOn X μ₂) :
    IsChanceUpperFeasible K μ₂ μ₁ ↔
      SupportedOn K μ₁ ∧ ∃ μ_z : Measure E, SupportedOn X μ_z ∧ μ₁ + μ_z = μ₂ := by
  rw [isChanceUpperFeasible_iff, measure_le_iff_exists_add_supportedOn hμ₂]

/-- The set of feasible objective values `μ₁.real Set.univ` in the chance-upper measure linear
program. -/
def chanceUpperSet {E : Type*} [MeasurableSpace E] (K : Set E) (μ₂ : Measure E) : Set ℝ :=
  {r | ∃ μ₁, IsChanceUpperFeasible K μ₂ μ₁ ∧ r = μ₁.real Set.univ}

/-- Defining equality for `chanceUpperSet`. -/
theorem chanceUpperSet_def {E : Type*} [MeasurableSpace E] (K : Set E) (μ₂ : Measure E) :
    chanceUpperSet K μ₂ =
      {r | ∃ μ₁, IsChanceUpperFeasible K μ₂ μ₁ ∧ r = μ₁.real Set.univ} := rfl

/-- Membership characterization for `chanceUpperSet`. -/
@[simp, grind =]
theorem mem_chanceUpperSet_iff {E : Type*} [MeasurableSpace E] {K : Set E} {μ₂ : Measure E}
    {r : ℝ} :
    r ∈ chanceUpperSet K μ₂ ↔ ∃ μ₁, IsChanceUpperFeasible K μ₂ μ₁ ∧ r = μ₁.real Set.univ :=
  Iff.rfl

/-- Optimal value of the chance-upper measure linear program. -/
def chanceUpperOpt {E : Type*} [MeasurableSpace E] (K : Set E) (μ₂ : Measure E) : ℝ :=
  sSup (chanceUpperSet K μ₂)

/-- Defining equality for `chanceUpperOpt`. -/
theorem chanceUpperOpt_def {E : Type*} [MeasurableSpace E] (K : Set E) (μ₂ : Measure E) :
    chanceUpperOpt K μ₂ = sSup (chanceUpperSet K μ₂) := rfl

/-- For any finite measure `μ₂` and measurable set `K`, the supremum of `chanceUpperSet K μ₂` is
attained at `μ₂.restrict K` with value `μ₂.real K`. -/
theorem isGreatest_chanceUpperSet {E : Type*} [MeasurableSpace E] {K : Set E}
    {μ₂ : Measure E} [IsFiniteMeasure μ₂] (hK : MeasurableSet K) :
    IsGreatest (chanceUpperSet K μ₂) (μ₂.real K) := by
  refine ⟨⟨μ₂.restrict K, ⟨supportedOn_restrict hK, Measure.restrict_le_self⟩, ?_⟩, ?_⟩
  · simp [Measure.real]
  · rintro r ⟨μ₁, ⟨hK₁, hle⟩, rfl⟩
    calc μ₁.real Set.univ
        = μ₁.real K := hK₁.measureReal_self.symm
      _ ≤ μ₂.real K := ENNReal.toReal_mono (measure_ne_top μ₂ K) (hle K)

/-- The optimal value of the chance-upper measure linear program equals `μ₂.real K`. -/
theorem chanceUpperOpt_eq {E : Type*} [MeasurableSpace E] (K : Set E) (μ₂ : Measure E)
    [IsFiniteMeasure μ₂] (hK : MeasurableSet K) :
    chanceUpperOpt K μ₂ = μ₂.real K :=
  (isGreatest_chanceUpperSet hK).csSup_eq

/-! ### 3. Weak Liouville Predicate and Measure Program -/

/-- Weak (integral) Liouville equation linking initial measure `μ₀`, occupation measure `μ`, and
augmented space-time terminal measure `μ_T` against all globally `C^1` test functions. -/
def IsWeakLiouville {n : ℕ} (_T : ℝ) (_X : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (μ₀ : Measure (StateSpace n))
    (μ μ_T : Measure (ℝ × StateSpace n)) : Prop :=
  ∀ v : ℝ × StateSpace n → ℝ, ContDiff ℝ 1 v →
    ∫ z, v z ∂μ_T - ∫ x, v (0, x) ∂μ₀ = ∫ z, lieDeriv f v z.1 z.2 ∂μ

/-- Defining equality for `IsWeakLiouville`. -/
theorem isWeakLiouville_def {n : ℕ} (T : ℝ) (X : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (μ₀ : Measure (StateSpace n))
    (μ μ_T : Measure (ℝ × StateSpace n)) :
    IsWeakLiouville T X f μ₀ μ μ_T =
      (∀ v : ℝ × StateSpace n → ℝ, ContDiff ℝ 1 v →
        ∫ z, v z ∂μ_T - ∫ x, v (0, x) ∂μ₀ = ∫ z, lieDeriv f v z.1 z.2 ∂μ) := rfl

/-- Characterization of `IsWeakLiouville`. -/
@[simp, grind =]
theorem isWeakLiouville_iff {n : ℕ} (T : ℝ) (X : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (μ₀ : Measure (StateSpace n))
    (μ μ_T : Measure (ℝ × StateSpace n)) :
    IsWeakLiouville T X f μ₀ μ μ_T ↔
      ∀ v : ℝ × StateSpace n → ℝ, ContDiff ℝ 1 v →
        ∫ z, v z ∂μ_T - ∫ x, v (0, x) ∂μ₀ = ∫ z, lieDeriv f v z.1 z.2 ∂μ := Iff.rfl

/-- Localization of `IsWeakLiouville`: when `μ₀`, `μ`, and `μ_T` are supported on `X₀ ⊆ X` and
`[0, T] × X`, the weak Liouville identity extends to any function `C^1` on an open neighborhood `U`
of `[0, T] × X`. -/
theorem IsWeakLiouville.eq_of_contDiffOn {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ : Set (StateSpace n)} (hX : IsCompact X) (hX₀X : X₀ ⊆ X)
    {f : ℝ → StateSpace n → StateSpace n}
    {μ₀ : Measure (StateSpace n)} {μ μ_T : Measure (ℝ × StateSpace n)}
    (hμ₀ : SupportedOn X₀ μ₀) (hμ : SupportedOn (Icc 0 T ×ˢ X) μ)
    (hμ_T : SupportedOn (Icc 0 T ×ˢ X) μ_T)
    (hliouv : IsWeakLiouville T X f μ₀ μ μ_T)
    {U : Set (ℝ × StateSpace n)} (hU : IsOpen U) (hKU : Icc 0 T ×ˢ X ⊆ U)
    {v : ℝ × StateSpace n → ℝ} (hv : ContDiffOn ℝ 1 v U) :
    ∫ z, v z ∂μ_T - ∫ x, v (0, x) ∂μ₀ = ∫ z, lieDeriv f v z.1 z.2 ∂μ := by
  obtain ⟨χ, hχ_smooth, _, hχ_one, _, hχ_ts⟩ :=
    (isCompact_Icc.prod hX).exists_contDiff_cutoff hU hKU
  let vtilde : ℝ × StateSpace n → ℝ := fun z ↦ χ z * v z
  have hvtilde_cd : ContDiff ℝ 1 vtilde := by
    simpa [vtilde, smul_eq_mul] using
      hv.contDiff_smul_of_tsupport_subset hU (hχ_smooth.of_le (by simp)).contDiffOn hχ_ts
  have hχ_nhds : ∀ z ∈ Icc 0 T ×ˢ X, vtilde =ᶠ[𝓝 z] v := fun z hz ↦ by
    filter_upwards [isOpen_interior.mem_nhds (hχ_one hz)] with y hy
    have hy1 : χ y = 1 := interior_subset hy
    simp [vtilde, hy1]
  have hterm : ∫ z, vtilde z ∂μ_T = ∫ z, v z ∂μ_T := by
    refine integral_congr_ae ?_
    filter_upwards [ae_iff.mpr hμ_T.2] with z hz
    exact (hχ_nhds z hz).eq_of_nhds
  have hinit : ∫ x, vtilde (0, x) ∂μ₀ = ∫ x, v (0, x) ∂μ₀ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_iff.mpr hμ₀.2] with x hx
    exact (hχ_nhds (0, x) ⟨⟨le_rfl, hT⟩, hX₀X hx⟩).eq_of_nhds
  have hocc : ∫ z, lieDeriv f vtilde z.1 z.2 ∂μ = ∫ z, lieDeriv f v z.1 z.2 ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_iff.mpr hμ.2] with z hz
    exact lieDeriv_congr_nhds f (hχ_nhds z hz)
  rw [← hterm, ← hinit, ← hocc]
  exact hliouv vtilde hvtilde_cd

/-- Feasibility predicate for the infinite-dimensional measure program. -/
def IsMeasureProgramFeasible {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → ℝ) (μ₀ : Measure (StateSpace n))
    (μ μ_T : Measure (ℝ × StateSpace n)) (μ_a : Measure (StateSpace n)) : Prop :=
  IsFeasibleInitMeasure X₀ A b μ₀ ∧
    SupportedOn (Icc 0 T ×ˢ X) μ ∧
    SupportedOn (Icc 0 T ×ˢ X) μ_T ∧
    SupportedOn K μ_a ∧
    IsWeakLiouville T X f μ₀ μ μ_T ∧
    μ_a ≤ projX μ_T

/-- Defining equality for `IsMeasureProgramFeasible`. -/
theorem isMeasureProgramFeasible_def {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → ℝ) (μ₀ : Measure (StateSpace n))
    (μ μ_T : Measure (ℝ × StateSpace n)) (μ_a : Measure (StateSpace n)) :
    IsMeasureProgramFeasible T X X₀ K f A b μ₀ μ μ_T μ_a =
      (IsFeasibleInitMeasure X₀ A b μ₀ ∧
        SupportedOn (Icc 0 T ×ˢ X) μ ∧
        SupportedOn (Icc 0 T ×ˢ X) μ_T ∧
        SupportedOn K μ_a ∧
        IsWeakLiouville T X f μ₀ μ μ_T ∧
        μ_a ≤ projX μ_T) := rfl

/-- Characterization of `IsMeasureProgramFeasible`. -/
@[simp, grind =]
theorem isMeasureProgramFeasible_iff {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → ℝ) (μ₀ : Measure (StateSpace n))
    (μ μ_T : Measure (ℝ × StateSpace n)) (μ_a : Measure (StateSpace n)) :
    IsMeasureProgramFeasible T X X₀ K f A b μ₀ μ μ_T μ_a ↔
      IsFeasibleInitMeasure X₀ A b μ₀ ∧
        SupportedOn (Icc 0 T ×ˢ X) μ ∧
        SupportedOn (Icc 0 T ×ˢ X) μ_T ∧
        SupportedOn K μ_a ∧
        IsWeakLiouville T X f μ₀ μ μ_T ∧
        μ_a ≤ projX μ_T := Iff.rfl

/-- Equivalence between `IsMeasureProgramFeasible` and the slack-measure form introducing
`μ_z` supported on `X` with `μ_a + μ_z = projX μ_T`. -/
theorem isMeasureProgramFeasible_iff_slack {n : ℕ} {T : ℝ} {X X₀ K : Set (StateSpace n)}
    {f : ℝ → StateSpace n → StateSpace n} {A : Finset (Fin n →₀ ℕ)}
    {b : (Fin n →₀ ℕ) → ℝ} {μ₀ : Measure (StateSpace n)}
    {μ μ_T : Measure (ℝ × StateSpace n)} {μ_a : Measure (StateSpace n)}
    (hX : MeasurableSet X) :
    IsMeasureProgramFeasible T X X₀ K f A b μ₀ μ μ_T μ_a ↔
      IsFeasibleInitMeasure X₀ A b μ₀ ∧
        SupportedOn (Icc 0 T ×ˢ X) μ ∧
        SupportedOn (Icc 0 T ×ˢ X) μ_T ∧
        SupportedOn K μ_a ∧
        IsWeakLiouville T X f μ₀ μ μ_T ∧
        ∃ μ_z : Measure (StateSpace n), SupportedOn X μ_z ∧ μ_a + μ_z = projX μ_T := by
  constructor
  · intro h
    have hproj : SupportedOn X (projX μ_T) := supportedOn_projX h.2.2.1 hX
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
      (measure_le_iff_exists_add_supportedOn hproj).mp h.2.2.2.2.2⟩
  · intro h
    have hproj : SupportedOn X (projX μ_T) := supportedOn_projX h.2.2.1 hX
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
      (measure_le_iff_exists_add_supportedOn hproj).mpr h.2.2.2.2.2⟩

/-- The set of achievable objective values `μ_a.real Set.univ` in the measure program. -/
def measureProgramSet {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → ℝ) : Set ℝ :=
  {p | ∃ μ₀ μ μ_T μ_a, IsMeasureProgramFeasible T X X₀ K f A b μ₀ μ μ_T μ_a ∧
    p = μ_a.real Set.univ}

/-- Defining equality for `measureProgramSet`. -/
theorem measureProgramSet_def {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → ℝ) :
    measureProgramSet T X X₀ K f A b =
      {p | ∃ μ₀ μ μ_T μ_a, IsMeasureProgramFeasible T X X₀ K f A b μ₀ μ μ_T μ_a ∧
        p = μ_a.real Set.univ} := rfl

/-- Membership characterization for `measureProgramSet`. -/
@[simp, grind =]
theorem mem_measureProgramSet_iff {n : ℕ} {T : ℝ} {X X₀ K : Set (StateSpace n)}
    {f : ℝ → StateSpace n → StateSpace n} {A : Finset (Fin n →₀ ℕ)}
    {b : (Fin n →₀ ℕ) → ℝ} {p : ℝ} :
    p ∈ measureProgramSet T X X₀ K f A b ↔
      ∃ μ₀ μ μ_T μ_a, IsMeasureProgramFeasible T X X₀ K f A b μ₀ μ μ_T μ_a ∧
        p = μ_a.real Set.univ := Iff.rfl

/-- Real-valued supremum of the infinite-dimensional measure program. -/
def measureProgramOpt {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → ℝ) : ℝ :=
  sSup (measureProgramSet T X X₀ K f A b)

/-- Defining equality for `measureProgramOpt`. -/
theorem measureProgramOpt_def {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → ℝ) :
    measureProgramOpt T X X₀ K f A b = sSup (measureProgramSet T X X₀ K f A b) := rfl

/-- `EReal`-valued supremum of the infinite-dimensional measure program (`⊥` when infeasible). -/
def measureProgramOptEReal {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → ℝ) : EReal :=
  sSup ((fun p : ℝ ↦ (p : EReal)) '' measureProgramSet T X X₀ K f A b)

/-- Defining equality for `measureProgramOptEReal`. -/
theorem measureProgramOptEReal_def {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → ℝ) :
    measureProgramOptEReal T X X₀ K f A b =
      sSup ((fun p : ℝ ↦ (p : EReal)) '' measureProgramSet T X X₀ K f A b) := rfl

/-! ### 4. Total Variation Mass Bounds -/

/-- Every feasible initial measure in the measure program has total mass `1`. -/
theorem IsMeasureProgramFeasible.measureReal_init {n : ℕ} {T : ℝ}
    {X X₀ K : Set (StateSpace n)} {f : ℝ → StateSpace n → StateSpace n}
    {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}
    {μ₀ : Measure (StateSpace n)} {μ μ_T : Measure (ℝ × StateSpace n)}
    {μ_a : Measure (StateSpace n)}
    (h : IsMeasureProgramFeasible T X X₀ K f A b μ₀ μ μ_T μ_a) :
    μ₀.real Set.univ = 1 :=
  h.1.measureReal_univ

/-- Every feasible terminal measure in the measure program has total mass `1`. -/
theorem IsMeasureProgramFeasible.measureReal_terminal {n : ℕ} {T : ℝ}
    {X X₀ K : Set (StateSpace n)} {f : ℝ → StateSpace n → StateSpace n}
    {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}
    {μ₀ : Measure (StateSpace n)} {μ μ_T : Measure (ℝ × StateSpace n)}
    {μ_a : Measure (StateSpace n)}
    (h : IsMeasureProgramFeasible T X X₀ K f A b μ₀ μ μ_T μ_a) :
    μ_T.real Set.univ = 1 := by
  have h1 := h.2.2.2.2.1 (fun _ ↦ 1) contDiff_const
  simp only [lieDeriv_const, integral_zero, integral_const, smul_eq_mul, mul_one,
    h.measureReal_init, sub_eq_zero] at h1
  exact h1

/-- The total mass of the occupation measure in a feasible tuple equals the `μ_T`-expectation
of the time coordinate. -/
theorem IsMeasureProgramFeasible.measureReal_occupation_eq {n : ℕ} {T : ℝ}
    {X X₀ K : Set (StateSpace n)} {f : ℝ → StateSpace n → StateSpace n}
    {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}
    {μ₀ : Measure (StateSpace n)} {μ μ_T : Measure (ℝ × StateSpace n)}
    {μ_a : Measure (StateSpace n)}
    (h : IsMeasureProgramFeasible T X X₀ K f A b μ₀ μ μ_T μ_a) :
    μ.real Set.univ = ∫ z, z.1 ∂μ_T := by
  have ht := h.2.2.2.2.1 Prod.fst contDiff_fst
  have hfst : (Prod.fst : ℝ × StateSpace n → ℝ) =
      ContinuousLinearMap.fst ℝ ℝ (StateSpace n) := rfl
  have hlie : ∀ z : ℝ × StateSpace n, lieDeriv f Prod.fst z.1 z.2 = 1 := fun z ↦ by
    rw [lieDeriv_def, hfst, ContinuousLinearMap.fderiv]
    simp
  simp_rw [hlie] at ht
  simpa using ht.symm

/-- Every feasible occupation measure in the measure program has total mass at most `T`. -/
theorem IsMeasureProgramFeasible.measureReal_occupation_le {n : ℕ} {T : ℝ}
    {X X₀ K : Set (StateSpace n)} {f : ℝ → StateSpace n → StateSpace n}
    {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}
    {μ₀ : Measure (StateSpace n)} {μ μ_T : Measure (ℝ × StateSpace n)}
    {μ_a : Measure (StateSpace n)}
    (h : IsMeasureProgramFeasible T X X₀ K f A b μ₀ μ μ_T μ_a) :
    μ.real Set.univ ≤ T := by
  have : IsFiniteMeasure μ_T := h.2.2.1.1
  have h_ae : ∀ᵐ z ∂μ_T, z ∈ Icc 0 T ×ˢ X := ae_iff.mpr h.2.2.1.2
  have hfst_int : Integrable (fun z : ℝ × StateSpace n ↦ z.1) μ_T := by
    refine ⟨continuous_fst.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := max 0 T) ?_⟩
    filter_upwards [h_ae] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg hz.1.1]
    exact hz.1.2.trans (le_max_right 0 T)
  calc μ.real Set.univ
      = ∫ z, z.1 ∂μ_T := h.measureReal_occupation_eq
    _ ≤ ∫ _z, T ∂μ_T := by
        refine integral_mono_ae hfst_int (integrable_const T) ?_
        filter_upwards [h_ae] with z hz
        exact hz.1.2
    _ = T := by simp [h.measureReal_terminal]

/-- Every feasible auxiliary measure `μ_a` in the measure program has total mass at most `1`. -/
theorem IsMeasureProgramFeasible.measureReal_aux_le_one {n : ℕ} {T : ℝ}
    {X X₀ K : Set (StateSpace n)} {f : ℝ → StateSpace n → StateSpace n}
    {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}
    {μ₀ : Measure (StateSpace n)} {μ μ_T : Measure (ℝ × StateSpace n)}
    {μ_a : Measure (StateSpace n)}
    (h : IsMeasureProgramFeasible T X X₀ K f A b μ₀ μ μ_T μ_a) :
    μ_a.real Set.univ ≤ 1 := by
  have : IsFiniteMeasure μ_T := h.2.2.1.1
  calc μ_a.real Set.univ
      ≤ (projX μ_T).real Set.univ :=
        ENNReal.toReal_mono (measure_ne_top (projX μ_T) Set.univ) (h.2.2.2.2.2 Set.univ)
    _ = μ_T.real Set.univ := projX_real_univ μ_T
    _ = 1 := h.measureReal_terminal

/-- Total variation (mass) bounds for any feasible measure tuple `(μ₀, μ, μ_T, μ_a)`. -/
theorem measureProgram_tv_bounds {n : ℕ} {T : ℝ} {X X₀ K : Set (StateSpace n)}
    {f : ℝ → StateSpace n → StateSpace n} {A : Finset (Fin n →₀ ℕ)}
    {b : (Fin n →₀ ℕ) → ℝ} {μ₀ : Measure (StateSpace n)}
    {μ μ_T : Measure (ℝ × StateSpace n)} {μ_a : Measure (StateSpace n)}
    (h : IsMeasureProgramFeasible T X X₀ K f A b μ₀ μ μ_T μ_a) :
    μ₀.real Set.univ = 1 ∧ μ_T.real Set.univ = 1 ∧
      μ.real Set.univ ≤ T ∧ μ_a.real Set.univ ≤ 1 :=
  ⟨h.measureReal_init, h.measureReal_terminal, h.measureReal_occupation_le,
    h.measureReal_aux_le_one⟩

/-- Every feasible objective value of the measure program lies in `[0, 1]`. -/
theorem measureProgramSet_subset_Icc {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → ℝ) :
    measureProgramSet T X X₀ K f A b ⊆ Icc 0 1 := by
  rintro p ⟨μ₀, μ, μ_T, μ_a, hfeas, rfl⟩
  exact ⟨measureReal_nonneg, hfeas.measureReal_aux_le_one⟩

/-- `measureProgramSet` is bounded above by `1`. -/
theorem measureProgramSet_bddAbove {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → ℝ) :
    BddAbove (measureProgramSet T X X₀ K f A b) :=
  ⟨1, fun _ hp ↦ (measureProgramSet_subset_Icc T X X₀ K f A b hp).2⟩

/-- The real-valued optimum of the measure program is nonnegative. -/
theorem measureProgramOpt_nonneg {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → ℝ) :
    0 ≤ measureProgramOpt T X X₀ K f A b :=
  Real.sSup_nonneg fun _ hp ↦ (measureProgramSet_subset_Icc T X X₀ K f A b hp).1

/-- The real-valued optimum of the measure program is at most `1`. -/
theorem measureProgramOpt_le_one {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → ℝ) :
    measureProgramOpt T X X₀ K f A b ≤ 1 :=
  Real.sSup_le (fun _ hp ↦ (measureProgramSet_subset_Icc T X X₀ K f A b hp).2) zero_le_one

/-- The `EReal`-valued optimum of the measure program is at most `1`. -/
theorem measureProgramOptEReal_le_one {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (A : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → ℝ) :
    measureProgramOptEReal T X X₀ K f A b ≤ 1 := by
  refine sSup_le ?_
  rintro _ ⟨p, hp, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (measureProgramSet_subset_Icc T X X₀ K f A b hp).2

/-- When feasible, `measureProgramOptEReal` equals the coercion of `measureProgramOpt`. -/
theorem measureProgramOptEReal_eq_coe {n : ℕ} {T : ℝ} {X X₀ K : Set (StateSpace n)}
    {f : ℝ → StateSpace n → StateSpace n} {A : Finset (Fin n →₀ ℕ)}
    {b : (Fin n →₀ ℕ) → ℝ}
    (hne : (measureProgramSet T X X₀ K f A b).Nonempty) :
    measureProgramOptEReal T X X₀ K f A b = (measureProgramOpt T X X₀ K f A b : EReal) := by
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro _ ⟨p, hp, rfl⟩
    exact EReal.coe_le_coe_iff.mpr
      (le_csSup (measureProgramSet_bddAbove T X X₀ K f A b) hp)
  · obtain ⟨p₀, hp₀⟩ := hne
    have hbot : measureProgramOptEReal T X X₀ K f A b ≠ ⊥ := by
      have hle : (p₀ : EReal) ≤ measureProgramOptEReal T X X₀ K f A b :=
        le_sSup ⟨p₀, hp₀, rfl⟩
      exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot p₀) hle
    have htop : measureProgramOptEReal T X X₀ K f A b ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top 1) (measureProgramOptEReal_le_one T X X₀ K f A b)
    rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff]
    refine csSup_le ⟨p₀, hp₀⟩ fun p hp ↦ ?_
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal htop hbot]
    exact le_sSup ⟨p, hp, rfl⟩

/-! ### 5. Measure Program Upper Bound -/

/-- Every feasible fixed-time pair `(μ₀, τ)` induces a feasible tuple for the measure program with
identical objective value `μ₀.real {x₀ | trajectory T X f x₀ τ ∈ K}`. -/
theorem feasible_of_fixedTime {n : ℕ} {T τ : ℝ} (hT : 0 ≤ T) {X X₀ K : Set (StateSpace n)}
    (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hinv : IsInvariantOn T X X₀ f)
    (hK : MeasurableSet K) {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}
    {μ₀ : Measure (StateSpace n)} (hμ₀ : IsFeasibleInitMeasure X₀ A b μ₀)
    (hτ : τ ∈ Icc 0 T) :
    IsMeasureProgramFeasible T X X₀ K f A b μ₀
      (occupationMeasureUpTo T τ X f μ₀)
      (terminalMeasureAt T τ X f μ₀)
      ((projX (terminalMeasureAt T τ X f μ₀)).restrict K) ∧
      ((projX (terminalMeasureAt T τ X f μ₀)).restrict K).real Set.univ =
        μ₀.real {x₀ | trajectory T X f x₀ τ ∈ K} := by
  have hterm_supp := supportedOn_terminalMeasureAt hT hX hf hinv hμ₀.1 hτ
  have : IsFiniteMeasure (terminalMeasureAt T τ X f μ₀) := hterm_supp.1
  refine ⟨⟨hμ₀, supportedOn_occupationMeasureUpTo hT τ hX hf hinv hμ₀.1, hterm_supp,
    supportedOn_restrict hK, ?_, Measure.restrict_le_self⟩, ?_⟩
  · intro v hv
    exact liouville_weak_at_of_contDiff hT hX hf hinv hμ₀.1 hτ hv
  · rw [measureReal_restrict_apply_univ, projX_real_apply _ hK,
      terminalMeasureAt_univ_prod hK hτ]

/-- Every achievable fixed-time unsafe probability belongs to `measureProgramSet`. -/
theorem worstCaseFixedTimeSet_subset_measureProgramSet {n : ℕ} {T : ℝ}
    {X X₀ K : Set (StateSpace n)} (hT : 0 ≤ T) (hX : IsCompact X)
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hinv : IsInvariantOn T X X₀ f) (hK : MeasurableSet K)
    {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ} :
    worstCaseFixedTimeSet T X X₀ K f A b ⊆ measureProgramSet T X X₀ K f A b := by
  rintro p ⟨μ₀, τ, hμ₀, hτ, rfl⟩
  obtain ⟨hfeas, hobj⟩ := feasible_of_fixedTime hT hX hf hinv hK hμ₀ hτ
  exact ⟨μ₀, occupationMeasureUpTo T τ X f μ₀, terminalMeasureAt T τ X f μ₀,
    (projX (terminalMeasureAt T τ X f μ₀)).restrict K, hfeas, hobj.symm⟩

/-- The measure program provides an upper bound on the worst-case fixed-time unsafe
probability. -/
theorem worstCaseFixedTimeProb_le_measureProgramOpt {n : ℕ} {T : ℝ}
    {X X₀ K : Set (StateSpace n)} (hT : 0 ≤ T) (hX : IsCompact X)
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hinv : IsInvariantOn T X X₀ f) (hK : MeasurableSet K)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    worstCaseFixedTimeProb T X X₀ K f A b ≤ measureProgramOpt T X X₀ K f A b := by
  refine Real.sSup_le (fun p hp ↦ ?_) (measureProgramOpt_nonneg T X X₀ K f A b)
  exact le_csSup (measureProgramSet_bddAbove T X X₀ K f A b)
    (worstCaseFixedTimeSet_subset_measureProgramSet hT hX hf hinv hK hp)

/-- The `EReal`-valued measure program provides an upper bound on the `EReal`-valued worst-case
fixed-time unsafe probability. -/
theorem worstCaseFixedTimeProbEReal_le_measureProgramOptEReal {n : ℕ} {T : ℝ}
    {X X₀ K : Set (StateSpace n)} (hT : 0 ≤ T) (hX : IsCompact X)
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hinv : IsInvariantOn T X X₀ f) (hK : MeasurableSet K)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    worstCaseFixedTimeProbEReal T X X₀ K f A b ≤ measureProgramOptEReal T X X₀ K f A b := by
  refine sSup_le ?_
  rintro _ ⟨p, hp, rfl⟩
  exact le_sSup ⟨p, worstCaseFixedTimeSet_subset_measureProgramSet hT hX hf hinv hK hp, rfl⟩

/-! ### 6. Weak-Star Domination and Attainment -/

/-- If `∫ g dν₁ ≤ ∫ g dν₂` holds for every nonnegative bounded continuous function `g`, then
`ν₁ ≤ ν₂` on a second-countable complete metric Borel space. -/
theorem measure_le_of_forall_integral_bcf_le {E : Type*} [MetricSpace E]
    [SecondCountableTopology E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {ν₁ ν₂ : Measure E} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (h : ∀ g : E →ᵇ ℝ, (∀ x, 0 ≤ g x) → ∫ x, g x ∂ν₁ ≤ ∫ x, g x ∂ν₂) :
    ν₁ ≤ ν₂ := by
  have hclosed : ∀ F : Set E, IsClosed F → ν₁ F ≤ ν₂ F := by
    intro F hF
    rcases F.eq_empty_or_nonempty with rfl | hFne
    · simp
    let gfun : ℕ → E → ℝ := fun m x ↦ max 0 (1 - (m : ℝ) * Metric.infDist x F)
    have hg_cont : ∀ m, Continuous (gfun m) := fun m ↦
      continuous_const.max (continuous_const.sub (continuous_const.mul
        (Metric.continuous_infDist_pt F)))
    have hg_nonneg : ∀ m x, 0 ≤ gfun m x := fun m x ↦ le_max_left _ _
    have hg_le_one : ∀ m x, gfun m x ≤ 1 := fun m x ↦
      max_le zero_le_one (sub_le_self 1 (mul_nonneg (Nat.cast_nonneg m) Metric.infDist_nonneg))
    have hg_bound : ∀ m x, ‖gfun m x‖ ≤ 1 := fun m x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg m x)]
      exact hg_le_one m x
    let gm : ℕ → E →ᵇ ℝ := fun m ↦
      BoundedContinuousFunction.ofNormedAddCommGroup (gfun m) (hg_cont m) 1 (hg_bound m)
    have h_le : ∀ m, ∫ x, gm m x ∂ν₁ ≤ ∫ x, gm m x ∂ν₂ :=
      fun m ↦ h (gm m) (hg_nonneg m)
    have h_lim : ∀ x, Tendsto (fun m ↦ gm m x) atTop
        (𝓝 (F.indicator (fun _ ↦ (1 : ℝ)) x)) := fun x ↦ by
      by_cases hx : x ∈ F
      · have hd : Metric.infDist x F = 0 := Metric.infDist_zero_of_mem hx
        simp [gm, gfun, hd, hx]
      · have hd : 0 < Metric.infDist x F := (hF.notMem_iff_infDist_pos hFne).mp hx
        have hmul : Tendsto (fun m : ℕ ↦ (m : ℝ) * Metric.infDist x F) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_mul_const hd
        have hev : ∀ᶠ m in atTop, gm m x = 0 := by
          filter_upwards [hmul.eventually_ge_atTop 1] with m hm
          simp only [gm, BoundedContinuousFunction.coe_ofNormedAddCommGroup, gfun,
            max_eq_left_iff]
          linarith
        simpa [hx] using tendsto_const_nhds.congr' (hev.mono fun m hm ↦ hm.symm)
    have htend (ν : Measure E) [IsFiniteMeasure ν] :
        Tendsto (fun m ↦ ∫ x, gm m x ∂ν) atTop (𝓝 (ν.real F)) := by
      have hind : ∫ x, F.indicator (fun _ ↦ (1 : ℝ)) x ∂ν = ν.real F := by
        rw [integral_indicator hF.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
      rw [← hind]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun m ↦ (gm m).continuous.measurable.aestronglyMeasurable) (integrable_const 1)
        (fun m ↦ ae_of_all _ (hg_bound m)) (ae_of_all _ h_lim)
    have hreal : ν₁.real F ≤ ν₂.real F :=
      le_of_tendsto_of_tendsto' (htend ν₁) (htend ν₂) h_le
    exact (ENNReal.toReal_le_toReal (measure_ne_top ν₁ F) (measure_ne_top ν₂ F)).mp hreal
  rw [Measure.le_iff]
  intro S hS
  rw [(innerRegular_isCompact_isClosed_measurableSet_of_finite ν₁).measure_eq_iSup hS]
  refine iSup₂_le fun K hKS ↦ iSup_le fun ⟨_, hK_closed⟩ ↦ ?_
  exact (hclosed K hK_closed).trans (measure_mono hKS)

private lemma tendsto_integral_of_tendsto_finiteMeasure_of_continuousOn
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {L : Filter ι} {μs : ι → FiniteMeasure E}
    {μ : FiniteMeasure E} (hlim : Tendsto μs L (𝓝 μ)) {K U : Set E}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hμs : ∀ᶠ i in L, (μs i : Measure E) Kᶜ = 0) (hμ : (μ : Measure E) Kᶜ = 0)
    {g : E → ℝ} (hg : ContinuousOn g U) :
    Tendsto (fun i ↦ ∫ x, g x ∂(μs i : Measure E)) L (𝓝 (∫ x, g x ∂(μ : Measure E))) := by
  obtain ⟨χ, hχ_smooth, _, hχ_one, hχ_cpt, hχ_ts⟩ := hK.exists_contDiff_cutoff hU hKU
  let gtilde : E → ℝ := fun x ↦ χ x * g x
  have hgtilde_cont : Continuous gtilde := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ U
    · exact hχ_smooth.continuous.continuousAt.mul (hg.continuousAt (hU.mem_nhds hx))
    · have hnot : x ∉ tsupport χ := fun h ↦ hx (hχ_ts h)
      have h0 : gtilde =ᶠ[𝓝 x] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with y hy
        simp [gtilde, hy]
      exact continuousAt_const.congr_of_eventuallyEq h0
  have hgtilde_cpt : HasCompactSupport gtilde := hχ_cpt.mul_right
  obtain ⟨C, hC⟩ := hgtilde_cpt.exists_bound_of_continuous hgtilde_cont
  let b : E →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup gtilde hgtilde_cont C hC
  have hb_eq_on : ∀ x ∈ K, b x = g x := fun x hx ↦ by
    have hx1 : χ x = 1 := interior_subset (hχ_one hx)
    simp [b, gtilde, hx1]
  have h_tend_b := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) b
  have h_lim_eq : ∫ x, b x ∂(μ : Measure E) = ∫ x, g x ∂(μ : Measure E) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_iff.mpr hμ] with x hx
    exact hb_eq_on x hx
  rw [h_lim_eq] at h_tend_b
  refine h_tend_b.congr' ?_
  filter_upwards [hμs] with i hi
  refine integral_congr_ae ?_
  filter_upwards [ae_iff.mpr hi] with x hx
  exact hb_eq_on x hx

/-- When the measure program is feasible under compactness of `X`, `X₀ ⊆ X`, `K ⊆ X`, and
smoothness of `f`, the supremum is attained by a feasible tuple `(μ₀, μ, μ_T, μ_a)`. -/
theorem measureProgramOpt_attained {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ K : Set (StateSpace n)} (hX : IsCompact X) (hX₀ : IsCompact X₀) (hX₀X : X₀ ⊆ X)
    (hK : IsCompact K) (hKX : K ⊆ X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) {A : Finset (Fin n →₀ ℕ)}
    {b : (Fin n →₀ ℕ) → ℝ} (hne : (measureProgramSet T X X₀ K f A b).Nonempty) :
    ∃ μ₀ μ μ_T μ_a,
      IsMeasureProgramFeasible T X X₀ K f A b μ₀ μ μ_T μ_a ∧
        μ_a.real Set.univ = measureProgramOpt T X X₀ K f A b := by
  set Pstar : ℝ := measureProgramOpt T X X₀ K f A b
  have hbdd : BddAbove (measureProgramSet T X X₀ K f A b) :=
    measureProgramSet_bddAbove T X X₀ K f A b
  have happrox : ∀ k : ℕ, ∃ p ∈ measureProgramSet T X X₀ K f A b,
      Pstar - (1 : ℝ) / ((k : ℝ) + 1) < p := fun k ↦ by
    refine (lt_csSup_iff hbdd hne).mp ?_
    have hpos : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
    change Pstar - 1 / ((k : ℝ) + 1) < Pstar
    linarith
  choose p hp_mem hp_gt using happrox
  have hp_le : ∀ k : ℕ, p k ≤ Pstar := fun k ↦ le_csSup hbdd (hp_mem k)
  have hp_lim : Tendsto p atTop (𝓝 Pstar) := by
    have hlow : Tendsto (fun k : ℕ ↦ Pstar - (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 Pstar) := by
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
      (Eventually.of_forall fun k ↦ (hp_gt k).le) (Eventually.of_forall hp_le)
  have hchoose : ∀ k : ℕ, ∃ μ₀ μ μ_T μ_a,
      IsMeasureProgramFeasible T X X₀ K f A b μ₀ μ μ_T μ_a ∧ p k = μ_a.real Set.univ :=
    fun k ↦ hp_mem k
  choose μ₀k μk μTk μak hfeas hobj using hchoose
  let μ₀f : ℕ → FiniteMeasure (StateSpace n) := fun k ↦ ⟨μ₀k k, (hfeas k).1.1.1⟩
  let μf : ℕ → FiniteMeasure (ℝ × StateSpace n) := fun k ↦ ⟨μk k, (hfeas k).2.1.1⟩
  let μTf : ℕ → FiniteMeasure (ℝ × StateSpace n) := fun k ↦ ⟨μTk k, (hfeas k).2.2.1.1⟩
  let μaf : ℕ → FiniteMeasure (StateSpace n) := fun k ↦ ⟨μak k, (hfeas k).2.2.2.1.1⟩
  obtain ⟨U, hUle⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  obtain ⟨μ₀_lim, hμ₀_compl, hμ₀_tend⟩ :=
    TauCeti.exists_tendsto_finiteMeasure_of_eventually_measure_compl_eq_zero
      (U := U) (μs := μ₀f) hX₀ (C := 1) (Eventually.of_forall fun k ↦
        ⟨(hfeas k).1.1.2, (hfeas k).measureReal_init.le⟩)
  obtain ⟨μ_lim, hμ_compl, hμ_tend⟩ :=
    TauCeti.exists_tendsto_finiteMeasure_of_eventually_measure_compl_eq_zero
      (U := U) (μs := μf) (K := Icc (0 : ℝ) T ×ˢ X) (isCompact_Icc.prod hX) (C := T)
      (Eventually.of_forall fun k ↦
        ⟨(hfeas k).2.1.2, (hfeas k).measureReal_occupation_le⟩)
  obtain ⟨μT_lim, hμT_compl, hμT_tend⟩ :=
    TauCeti.exists_tendsto_finiteMeasure_of_eventually_measure_compl_eq_zero
      (U := U) (μs := μTf) (K := Icc (0 : ℝ) T ×ˢ X) (isCompact_Icc.prod hX) (C := 1)
      (Eventually.of_forall fun k ↦
        ⟨(hfeas k).2.2.1.2, (hfeas k).measureReal_terminal.le⟩)
  obtain ⟨μa_lim, hμa_compl, hμa_tend⟩ :=
    TauCeti.exists_tendsto_finiteMeasure_of_eventually_measure_compl_eq_zero
      (U := U) (μs := μaf) hK (C := 1) (Eventually.of_forall fun k ↦
        ⟨(hfeas k).2.2.2.1.2, (hfeas k).measureReal_aux_le_one⟩)
  let μ₀ : Measure (StateSpace n) := μ₀_lim
  let μ : Measure (ℝ × StateSpace n) := μ_lim
  let μ_T : Measure (ℝ × StateSpace n) := μT_lim
  let μ_a : Measure (StateSpace n) := μa_lim
  have hμ₀_supp : SupportedOn X₀ μ₀ := ⟨μ₀_lim.2, hμ₀_compl⟩
  have hμ_supp : SupportedOn (Icc 0 T ×ˢ X) μ := ⟨μ_lim.2, hμ_compl⟩
  have hμT_supp : SupportedOn (Icc 0 T ×ˢ X) μ_T := ⟨μT_lim.2, hμT_compl⟩
  have hμa_supp : SupportedOn K μ_a := ⟨μa_lim.2, hμa_compl⟩
  have hμ₀_real_univ : μ₀.real Set.univ = 1 := by
    have ht := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμ₀_tend)
      (BoundedContinuousFunction.const (StateSpace n) (1 : ℝ))
    have hconst : Tendsto (fun k ↦ ∫ x, (1 : ℝ) ∂(μ₀f k : Measure (StateSpace n)))
        (U : Filter ℕ) (𝓝 1) := by
      simp [μ₀f, (hfeas _).measureReal_init]
    have hlim_val : ∫ x, (1 : ℝ) ∂μ₀ = 1 := tendsto_nhds_unique ht hconst
    simpa [μ₀] using hlim_val
  have hμ₀_univ : μ₀ Set.univ = 1 := by
    have : IsFiniteMeasure μ₀ := hμ₀_supp.1
    rw [← ofReal_measureReal (measure_ne_top μ₀ Set.univ), hμ₀_real_univ, ENNReal.ofReal_one]
  have hμ₀_mom : ∀ α ∈ A, ∫ x, spaceMonomial α x ∂μ₀ = b α := by
    intro α hα
    have ht := tendsto_integral_of_tendsto_finiteMeasure_of_continuousOn hμ₀_tend hX₀
      isOpen_univ (subset_univ _) (Eventually.of_forall fun k ↦ (hfeas k).1.1.2)
      hμ₀_compl (continuous_spaceMonomial α).continuousOn
    have hconst : Tendsto (fun k ↦ ∫ x, spaceMonomial α x ∂(μ₀f k : Measure (StateSpace n)))
        (U : Filter ℕ) (𝓝 (b α)) := by
      have hseq : (fun k ↦ ∫ x, spaceMonomial α x ∂(μ₀f k : Measure (StateSpace n))) =
          fun _ ↦ b α := funext fun k ↦ (hfeas k).1.2.2 α hα
      rw [hseq]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique ht hconst
  have hliouv : IsWeakLiouville T X f μ₀ μ μ_T := by
    intro v hv
    obtain ⟨Uf, hUf_open, hUf_sub, hfUf⟩ := hf
    have ht_T := tendsto_integral_of_tendsto_finiteMeasure_of_continuousOn hμT_tend
      (isCompact_Icc.prod hX) isOpen_univ (subset_univ _)
      (Eventually.of_forall fun k ↦ (hfeas k).2.2.1.2) hμT_compl hv.continuous.continuousOn
    have ht_0 : Tendsto (fun k ↦ ∫ x, v (0, x) ∂(μ₀f k : Measure (StateSpace n)))
        (U : Filter ℕ) (𝓝 (∫ x, v (0, x) ∂μ₀)) := by
      let K₀ : Set (ℝ × StateSpace n) := Icc 0 T ×ˢ X
      obtain ⟨χ, hχ_smooth, _, hχ_one, hχ_cpt, _⟩ :=
        (isCompact_Icc.prod hX : IsCompact K₀).exists_contDiff_cutoff isOpen_univ (subset_univ _)
      let v₀ : StateSpace n → ℝ := fun x ↦ χ (0, x) * v (0, x)
      have hv₀_cont : Continuous v₀ :=
        (hχ_smooth.continuous.comp (continuous_const.prodMk continuous_id)).mul
          (hv.continuous.comp (continuous_const.prodMk continuous_id))
      have hv₀_cpt : HasCompactSupport v₀ := by
        refine HasCompactSupport.of_support_subset_isCompact
          (hχ_cpt.isCompact.image continuous_snd) fun x hx ↦ ?_
        have hnz : χ (0, x) ≠ 0 := fun h0 ↦ hx (by simp [v₀, h0])
        exact ⟨(0, x), subset_tsupport χ hnz, rfl⟩
      obtain ⟨C, hC⟩ := hv₀_cpt.exists_bound_of_continuous hv₀_cont
      let b₀ : StateSpace n →ᵇ ℝ :=
        BoundedContinuousFunction.ofNormedAddCommGroup v₀ hv₀_cont C hC
      have hb₀_eq : ∀ x ∈ X₀, b₀ x = v (0, x) := fun x hx ↦ by
        have hmem : ((0 : ℝ), x) ∈ Icc 0 T ×ˢ X := ⟨⟨le_rfl, hT⟩, hX₀X hx⟩
        have h1 : χ (0, x) = 1 := interior_subset (hχ_one hmem)
        simp [b₀, v₀, h1]
      have htb₀ := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμ₀_tend) b₀
      have hlim_eq : ∫ x, b₀ x ∂μ₀ = ∫ x, v (0, x) ∂μ₀ := by
        refine integral_congr_ae ?_
        filter_upwards [ae_iff.mpr hμ₀_compl] with x hx
        exact hb₀_eq x hx
      rw [hlim_eq] at htb₀
      refine htb₀.congr' (Eventually.of_forall fun k ↦ integral_congr_ae ?_)
      filter_upwards [ae_iff.mpr (hfeas k).1.1.2] with x hx
      exact hb₀_eq x hx
    have hlie_cont : ContinuousOn (fun z : ℝ × StateSpace n ↦ lieDeriv f v z.1 z.2) Uf :=
      continuousOn_lieDeriv hUf_open hv.contDiffOn Subset.rfl hfUf.continuousOn
    have ht_occ := tendsto_integral_of_tendsto_finiteMeasure_of_continuousOn hμ_tend
      (isCompact_Icc.prod hX) hUf_open hUf_sub
      (Eventually.of_forall fun k ↦ (hfeas k).2.1.2) hμ_compl hlie_cont
    have hlhs : Tendsto (fun k ↦
          ∫ z, v z ∂(μTf k : Measure (ℝ × StateSpace n)) -
            ∫ x, v (0, x) ∂(μ₀f k : Measure (StateSpace n)))
        (U : Filter ℕ) (𝓝 (∫ z, v z ∂μ_T - ∫ x, v (0, x) ∂μ₀)) :=
      ht_T.sub ht_0
    have heq_seq : (fun k ↦
          ∫ z, v z ∂(μTf k : Measure (ℝ × StateSpace n)) -
            ∫ x, v (0, x) ∂(μ₀f k : Measure (StateSpace n))) =
        fun k ↦ ∫ z, lieDeriv f v z.1 z.2 ∂(μf k : Measure (ℝ × StateSpace n)) :=
      funext fun k ↦ (hfeas k).2.2.2.2.1 v hv
    rw [heq_seq] at hlhs
    exact tendsto_nhds_unique hlhs ht_occ
  have hdom : μ_a ≤ projX μ_T := by
    have : IsFiniteMeasure μ_a := hμa_supp.1
    have : IsFiniteMeasure μ_T := hμT_supp.1
    refine measure_le_of_forall_integral_bcf_le fun g hg ↦ ?_
    let gT : (ℝ × StateSpace n) →ᵇ ℝ := g.compContinuous ⟨Prod.snd, continuous_snd⟩
    have ht_a := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμa_tend) g
    have ht_T := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμT_tend) gT
    have h_int_T : ∀ (η : Measure (ℝ × StateSpace n)) [IsFiniteMeasure η],
        ∫ z, gT z ∂η = ∫ x, g x ∂(projX η) := fun η _ ↦
      (integral_projX_bcf η g).symm
    rw [h_int_T μ_T] at ht_T
    have ht_T' : Tendsto (fun k ↦ ∫ x, g x ∂(projX (μTk k))) (U : Filter ℕ)
        (𝓝 (∫ x, g x ∂(projX μ_T))) := by
      refine ht_T.congr fun k ↦ ?_
      have : IsFiniteMeasure (μTk k) := (hfeas k).2.2.1.1
      exact h_int_T (μTk k)
    refine le_of_tendsto_of_tendsto' ht_a ht_T' fun k ↦ ?_
    have : IsFiniteMeasure (μTk k) := (hfeas k).2.2.1.1
    exact integral_mono_measure (hfeas k).2.2.2.2.2 (ae_of_all _ hg) (g.integrable (projX (μTk k)))
  have hopt : μ_a.real Set.univ = Pstar := by
    have hμak_X : ∀ᶠ k in (U : Filter ℕ), (μaf k : Measure (StateSpace n)) Xᶜ = 0 :=
      Eventually.of_forall fun k ↦ ((hfeas k).2.2.2.1.mono hKX).2
    have hμa_X : (μa_lim : Measure (StateSpace n)) Xᶜ = 0 := (hμa_supp.mono hKX).2
    have ht := tendsto_integral_of_tendsto_finiteMeasure_of_continuousOn hμa_tend hX
      isOpen_univ (subset_univ _) hμak_X hμa_X (continuousOn_const (c := (1 : ℝ)))
    have ht' : Tendsto p (U : Filter ℕ) (𝓝 (∫ x, (1 : ℝ) ∂μ_a)) := by
      refine ht.congr fun k ↦ ?_
      simpa [μaf] using (hobj k).symm
    have hlim_val : ∫ x, (1 : ℝ) ∂μ_a = Pstar :=
      tendsto_nhds_unique ht' (hp_lim.mono_left hUle)
    simpa [μ_a] using hlim_val
  refine ⟨μ₀, μ, μ_T, μ_a, ⟨⟨hμ₀_supp, hμ₀_univ, hμ₀_mom⟩, hμ_supp, hμT_supp, hμa_supp,
    hliouv, hdom⟩, hopt⟩

end

end Papers.arxiv_2608_20121
