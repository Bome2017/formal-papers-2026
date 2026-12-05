module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anders Björn and Jana Björn,
   "Quasicontinuity of N^{1,\infty} functions and the Vitali-Carathéodory property on general
   metric spaces", arXiv:2605.22674 (v1), https://arxiv.org/abs/2605.22674v1. Original paper
   copyright (c) 2026 Anders Björn and Jana Björn, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/
public import PaperLib.Analysis.Quasiconformal.CurveFamily
public import TauCeti.Data.EReal.Operations

/-!
# Definitions and Metric-Measure Preliminaries for $N^{1,\infty}$ Functions

This module formalizes the foundational definitions, standing metric-measure assumptions, and basic
properties for Newtonian spaces $N^{1,\infty}(\mathcal{P})$, the Sobolev $C_\infty$-capacity,
(weak) quasicontinuity, the Vitali--Carathéodory property on $L^\infty$, and local connectedness on
general metric measure spaces, following Anders Björn and Jana Björn, *Quasicontinuity of
$N^{1,\infty}$ functions and the Vitali--Carathéodory property on general metric spaces*
(`arXiv:2605.22674v1`).

## Main declarations

- `Papers.arxiv_2605_22674.IsFiniteMeasureOnBalls`,
  `Papers.arxiv_2605_22674.isOpenPosMeasure_iff_forall_ball_pos`,
  `Papers.arxiv_2605_22674.measure_univ_pos_of_isOpenPosMeasure`,
  `Papers.arxiv_2605_22674.separableSpace_of_isFiniteMeasureOnBalls`,
  `Papers.arxiv_2605_22674.secondCountableTopology_of_isFiniteMeasureOnBalls`,
  `Papers.arxiv_2605_22674.lindelofSpace_of_isFiniteMeasureOnBalls`,
  `Papers.arxiv_2605_22674.exists_borel_measurableSet_superset_measure_zero`,
  `Papers.arxiv_2605_22674.completedVolume_real_standingAssumptions`: standing metric-measure
  assumptions, separability and Lindelöf consequences, Borel null supersets, and the completed
  Lebesgue-measure benchmark on $\mathbb{R}$.
- `Papers.arxiv_2605_22674.erealAbsSub`, `Papers.arxiv_2605_22674.erealAbsSub_triangle`:
  extended-real absolute difference $|a - b| \in [0, \infty]$ with the convention
  $|(\pm\infty) - (\pm\infty)| = \infty$.
- `Papers.arxiv_2605_22674.IsNonconstRectifiableCurve`, `Papers.arxiv_2605_22674.IsUpperGradient`,
  `Papers.arxiv_2605_22674.linftyENorm`, `Papers.arxiv_2605_22674.MemLinfty`,
  `Papers.arxiv_2605_22674.newtonianInftyNorm`, `Papers.arxiv_2605_22674.MemNewtonianInfty`,
  `Papers.arxiv_2605_22674.sobolevInftyCapacity`,
  `Papers.arxiv_2605_22674.sobolevInftyCapacity_eq_one_of_isOpen_nonempty`,
  `Papers.arxiv_2605_22674.IsOuterInftyCapacity`: nonconstant rectifiable curves, Borel upper
  gradients, reparameterization equivalences onto $[a, b]$ and $[0, l]$ (including unit-speed
  curves), $N^{1,\infty}(\mathcal{P})$, $C_\infty$-capacity of nonempty open sets, and outer
  capacity.
- `Papers.arxiv_2605_22674.IsWeaklyQuasicontinuous`, `Papers.arxiv_2605_22674.IsQuasicontinuous`,
  `Papers.arxiv_2605_22674.AllNewtonianQuasicontinuous`,
  `Papers.arxiv_2605_22674.AllNewtonianHaveQuasicontinuousRepr`,
  `Papers.arxiv_2605_22674.AllNewtonianWeaklyQuasicontinuous`,
  `Papers.arxiv_2605_22674.HasAlmostNoRectifiableCurvesInfty`,
  `Papers.arxiv_2605_22674.eq_const_of_continuousOn_Icc_of_countable`,
  `Papers.arxiv_2605_22674.hasAlmostNoRectifiableCurvesInfty_of_countable`,
  `Papers.arxiv_2605_22674.HasVitaliCaratheodoryInfty`,
  `Papers.arxiv_2605_22674.IsLocallyConnectedAt`,
  `Papers.arxiv_2605_22674.IsLocallyConnectedMetric`,
  `Papers.arxiv_2605_22674.isLocallyConnectedMetric_iff_locallyConnectedSpace`: (weak)
  quasicontinuity, properties (A)/(B)/(F)/(G), spaces with $L^\infty$-almost no nonconstant
  rectifiable curves, the Vitali--Carathéodory property for $L^\infty(\mathcal{P})$, and local
  connectedness.

## Source correspondence

- Standing metric-measure assumptions (`noteLinfty.tex`, Section 1, lines 455--459):
  `Papers.arxiv_2605_22674.IsFiniteMeasureOnBalls`,
  `Papers.arxiv_2605_22674.isOpenPosMeasure_iff_forall_ball_pos`,
  `Papers.arxiv_2605_22674.separableSpace_of_isFiniteMeasureOnBalls`,
  `Papers.arxiv_2605_22674.secondCountableTopology_of_isFiniteMeasureOnBalls`,
  `Papers.arxiv_2605_22674.lindelofSpace_of_isFiniteMeasureOnBalls`,
  `Papers.arxiv_2605_22674.exists_borel_measurableSet_superset_measure_zero`,
  `Papers.arxiv_2605_22674.completedVolume_real_standingAssumptions`.
- Properties `\label{b-qcont}`, `\label{b-outer}`, `\label{b-repr}`, `\label{b-wqcont}`
  (`noteLinfty.tex`, Section 1, lines 471--487):
  `Papers.arxiv_2605_22674.AllNewtonianQuasicontinuous`,
  `Papers.arxiv_2605_22674.IsOuterInftyCapacity`,
  `Papers.arxiv_2605_22674.AllNewtonianHaveQuasicontinuousRepr`,
  `Papers.arxiv_2605_22674.AllNewtonianWeaklyQuasicontinuous`.
- Section `\label{sect-def}` (`noteLinfty.tex`, Section 2, lines 616--671) and `\label{r1}`
  (`noteLinfty.tex`, Proposition 2.3(i), lines 702--703): `Papers.arxiv_2605_22674.erealAbsSub`,
  `Papers.arxiv_2605_22674.IsNonconstRectifiableCurve`, `Papers.arxiv_2605_22674.IsUpperGradient`,
  `Papers.arxiv_2605_22674.isUpperGradient_iff_forall_Icc`,
  `Papers.arxiv_2605_22674.isUpperGradient_iff_forall_Icc_zero_pos`,
  `Papers.arxiv_2605_22674.isUpperGradient_iff_forall_unitSpeed`,
  `Papers.arxiv_2605_22674.linftyENorm`, `Papers.arxiv_2605_22674.MemLinfty`,
  `Papers.arxiv_2605_22674.newtonianInftyNorm`, `Papers.arxiv_2605_22674.MemNewtonianInfty`,
  `Papers.arxiv_2605_22674.sobolevInftyCapacity`,
  `Papers.arxiv_2605_22674.sobolevInftyCapacity_eq_one_of_isOpen_nonempty`,
  `Papers.arxiv_2605_22674.IsOuterInftyCapacity`, `Papers.arxiv_2605_22674.IsWeaklyQuasicontinuous`,
  `Papers.arxiv_2605_22674.IsQuasicontinuous`,
  `Papers.arxiv_2605_22674.HasAlmostNoRectifiableCurvesInfty`,
  `Papers.arxiv_2605_22674.eq_const_of_continuousOn_Icc_of_countable`,
  `Papers.arxiv_2605_22674.hasAlmostNoRectifiableCurvesInfty_of_countable`.
- Definition `\label{def-VC}` (`noteLinfty.tex`, Section 3, lines 717--726):
  `Papers.arxiv_2605_22674.HasVitaliCaratheodoryInfty`.
- Definition `\label{deff-lc}` (`noteLinfty.tex`, Section 4, lines 824--831):
  `IsLocallyConnectedAt`, `IsLocallyConnectedMetric`,
  `Papers.arxiv_2605_22674.isLocallyConnectedMetric_iff_locallyConnectedSpace`.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2605_22674

/-! ### Standing metric-measure assumptions and topological consequences -/

section PseudoMetricStanding
variable {P : Type*} [PseudoMetricSpace P] [MeasurableSpace P]

/-- A measure $\mu$ on a pseudometric space is finite on balls if every open ball of positive
radius has finite measure $\mu(B(x, r)) < \infty$. -/
class IsFiniteMeasureOnBalls (μ : Measure P) : Prop where
  /-- Every open ball of positive radius has strictly finite measure. -/
  measure_ball_lt_top : ∀ (x : P) {r : ℝ}, 0 < r → μ (Metric.ball x r) < ⊤

/-- Characterization of `Papers.arxiv_2605_22674.IsFiniteMeasureOnBalls`. -/
theorem isFiniteMeasureOnBalls_iff {μ : Measure P} :
    IsFiniteMeasureOnBalls μ ↔ ∀ (x : P) {r : ℝ}, 0 < r → μ (Metric.ball x r) < ⊤ :=
  ⟨fun h ↦ h.measure_ball_lt_top, fun h ↦ ⟨h⟩⟩
/-- Every open ball of positive radius has finite measure under `[IsFiniteMeasureOnBalls μ]`. -/
theorem measure_ball_lt_top_of_pos (μ : Measure P) [IsFiniteMeasureOnBalls μ] (x : P) {r : ℝ}
    (hr : 0 < r) : μ (Metric.ball x r) < ⊤ := IsFiniteMeasureOnBalls.measure_ball_lt_top x hr
/-- Every open ball of positive radius has non-infinite measure under
`[IsFiniteMeasureOnBalls μ]`. -/
theorem measure_ball_ne_top_of_pos (μ : Measure P) [IsFiniteMeasureOnBalls μ] (x : P) {r : ℝ}
    (hr : 0 < r) : μ (Metric.ball x r) ≠ ⊤ := (measure_ball_lt_top_of_pos μ x hr).ne
/-- Every open ball (of arbitrary real radius) has finite measure under
`[IsFiniteMeasureOnBalls μ]`. -/
theorem measure_ball_lt_top_of_isFiniteMeasureOnBalls (μ : Measure P) [IsFiniteMeasureOnBalls μ]
    (x : P) (r : ℝ) : μ (Metric.ball x r) < ⊤ := by
  rcases le_or_gt r 0 with hr | hr
  · simp [Metric.ball_eq_empty.mpr hr]
  · exact measure_ball_lt_top_of_pos μ x hr
/-- Every closed ball has finite measure under `[IsFiniteMeasureOnBalls μ]`. -/
theorem measure_closedBall_lt_top_of_isFiniteMeasureOnBalls (μ : Measure P)
    [IsFiniteMeasureOnBalls μ] (x : P) (r : ℝ) : μ (Metric.closedBall x r) < ⊤ := by
  refine (measure_mono fun y hy ↦ ?_).trans_lt
    (measure_ball_lt_top_of_pos μ x (by positivity : 0 < max r 0 + 1))
  rw [Metric.mem_closedBall] at hy
  exact Metric.mem_ball.mpr (by linarith [le_max_left r 0])

/-- Every finite measure on a pseudometric space is finite on balls. -/
instance (priority := 100) IsFiniteMeasure.toIsFiniteMeasureOnBalls (μ : Measure P)
    [IsFiniteMeasure μ] : IsFiniteMeasureOnBalls μ where
  measure_ball_lt_top x _ _ := measure_lt_top μ (Metric.ball x _)
/-- On a proper pseudometric space, every measure finite on compact sets is finite on balls. -/
instance (priority := 100) ProperSpace.toIsFiniteMeasureOnBalls [ProperSpace P] (μ : Measure P)
    [IsFiniteMeasureOnCompacts μ] : IsFiniteMeasureOnBalls μ where
  measure_ball_lt_top _ _ _ := measure_ball_lt_top
/-- Every measure that is finite on balls on a pseudometric space is locally finite. -/
instance (priority := 100) IsFiniteMeasureOnBalls.toIsLocallyFiniteMeasure (μ : Measure P)
    [IsFiniteMeasureOnBalls μ] : IsLocallyFiniteMeasure μ where
  finiteAtNhds x := ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one,
    measure_ball_lt_top_of_pos μ x zero_lt_one⟩
/-- On a nonempty pseudometric space, every measure that is finite on balls is $\sigma$-finite. -/
instance (priority := 100) IsFiniteMeasureOnBalls.toSigmaFinite [Nonempty P] (μ : Measure P)
    [IsFiniteMeasureOnBalls μ] : SigmaFinite μ :=
  let x₀ : P := Classical.arbitrary P
  ⟨⟨{ set := fun n : ℕ ↦ Metric.ball x₀ ((n : ℝ) + 1)
      set_mem := fun _ ↦ trivial
      finite := fun _ ↦ measure_ball_lt_top_of_pos μ x₀ (by positivity)
      spanning := eq_univ_iff_forall.mpr fun x ↦ by
        obtain ⟨n, hn⟩ := exists_nat_gt (dist x x₀)
        exact mem_iUnion.mpr ⟨n, Metric.mem_ball.mpr (hn.trans (by linarith))⟩ }⟩⟩

/-- On a pseudometric space, $\mu$ is positive on all nonempty open sets (`IsOpenPosMeasure`) if
and only if every open ball of positive radius has strictly positive measure. -/
theorem isOpenPosMeasure_iff_forall_ball_pos (μ : Measure P) :
    μ.IsOpenPosMeasure ↔ ∀ (x : P) {r : ℝ}, 0 < r → 0 < μ (Metric.ball x r) := by
  refine ⟨fun _ x _ hr ↦ Metric.measure_ball_pos μ x hr, fun h ↦ ⟨fun U hU hne ↦ ?_⟩⟩
  obtain ⟨x, hx⟩ := hne; obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU x hx
  exact ((h x hr).trans_le (measure_mono hsub)).ne'

private lemma countable_of_separated_subset_ball [OpensMeasurableSpace P] (μ : Measure P)
    [μ.IsOpenPosMeasure] [IsFiniteMeasureOnBalls μ] {x₀ : P} {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    {A : Set P} (hA_sub : A ⊆ Metric.ball x₀ R) (hA_sep : A.Pairwise fun x y ↦ r ≤ dist x y) :
    A.Countable := by
  have hr2 : 0 < r / 2 := half_pos hr
  have hdisj : Pairwise fun x y : A ↦
      Disjoint (Metric.ball (x : P) (r / 2)) (Metric.ball (y : P) (r / 2)) := fun x y hxy ↦
    disjoint_left.mpr fun z hzx hzy ↦ (hA_sep x.2 y.2 (Subtype.coe_ne_coe.mpr hxy)).not_gt <| by
      calc dist (x : P) (y : P)
        _ ≤ dist (x : P) z + dist z (y : P) := dist_triangle _ _ _
        _ = dist z (x : P) + dist z (y : P) := by rw [dist_comm (x : P) z]
        _ < r / 2 + r / 2 := add_lt_add (Metric.mem_ball.mp hzx) (Metric.mem_ball.mp hzy)
        _ = r := add_halves r
  have hmeas : ∀ x : A, MeasurableSet (Metric.ball (x : P) (r / 2)) :=
    fun _ ↦ Metric.isOpen_ball.measurableSet
  have htsum : ∑' x : A, μ (Metric.ball (x : P) (r / 2)) < ⊤ := by
    refine (MeasureTheory.tsum_meas_le_meas_iUnion_of_disjoint μ hmeas hdisj).trans_lt ?_
    refine (measure_mono ?_).trans_lt (measure_ball_lt_top_of_pos μ x₀ (add_pos hR hr2))
    refine iUnion_subset fun x z hz ↦ Metric.mem_ball.mpr ?_
    calc dist z x₀
      _ ≤ dist z (x : P) + dist (x : P) x₀ := dist_triangle _ _ _
      _ < r / 2 + R := add_lt_add (Metric.mem_ball.mp hz) (Metric.mem_ball.mp (hA_sub x.2))
      _ = R + r / 2 := add_comm _ _
  have hcnt := Summable.countable_support_ennreal htsum.ne
  have hsupp : Function.support (fun x : A ↦ μ (Metric.ball (x : P) (r / 2))) = Set.univ :=
    eq_univ_iff_forall.mpr fun x ↦ (Metric.measure_ball_pos μ (x : P) hr2).ne'
  rw [hsupp] at hcnt
  have : Countable A := countable_univ_iff.mp hcnt
  exact to_countable A

/-- Every nonempty metric space carrying a Borel-measurable measure that is positive and finite on
balls is separable. -/
theorem separableSpace_of_isFiniteMeasureOnBalls [Nonempty P] [OpensMeasurableSpace P]
    (μ : Measure P) [μ.IsOpenPosMeasure] [IsFiniteMeasureOnBalls μ] :
    TopologicalSpace.SeparableSpace P := by
  let x₀ : P := Classical.arbitrary P
  let sepSet (n k : ℕ) : Set (Set P) :=
    {A | A ⊆ Metric.ball x₀ ((n : ℝ) + 1) ∧ A.Pairwise fun x y ↦ 1 / ((k : ℝ) + 1) ≤ dist x y}
  have hex_max (n k : ℕ) : ∃ M, Maximal (· ∈ sepSet n k) M :=
    zorn_subset (sepSet n k) fun c hc hchain ↦
      ⟨⋃₀ c, ⟨sUnion_subset fun A hA ↦ (hc hA).1, fun x ⟨A₁, hA₁, hx⟩ y ⟨A₂, hA₂, hy⟩ hxy ↦
        (hchain.total hA₁ hA₂).elim (fun h12 ↦ (hc hA₂).2 (h12 hx) hy hxy)
          (fun h21 ↦ (hc hA₁).2 hx (h21 hy) hxy)⟩, fun _ ↦ subset_sUnion_of_mem⟩
  choose M hM using hex_max
  refine ⟨⟨⋃ n : ℕ, ⋃ k : ℕ, M n k, countable_iUnion fun n ↦ countable_iUnion fun k ↦
    countable_of_separated_subset_ball μ (by positivity) (by positivity)
      (hM n k).prop.1 (hM n k).prop.2, Metric.dense_iff.mpr fun x ε hε ↦ ?_⟩⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (dist x x₀)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have hx_ball : x ∈ Metric.ball x₀ ((n : ℝ) + 1) := Metric.mem_ball.mpr (hn.trans (by linarith))
  have hex_close : ∃ y ∈ M n k, dist x y < 1 / ((k : ℝ) + 1) := by
    by_contra! hfar
    have hins : insert x (M n k) ∈ sepSet n k :=
      ⟨insert_subset hx_ball (hM n k).prop.1,
        (hM n k).prop.2.insert fun y hy _ ↦ ⟨hfar y hy, dist_comm x y ▸ hfar y hy⟩⟩
    have hxM : x ∈ M n k :=
      ((hM n k).eq_of_subset hins (subset_insert x (M n k))) ▸ mem_insert x (M n k)
    exact (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)).not_ge
      (by simpa [dist_self] using hfar x hxM)
  obtain ⟨y, hyM, hxy⟩ := hex_close
  exact ⟨y, Metric.mem_ball.mpr ((dist_comm y x).trans_lt (hxy.trans hk)),
    mem_iUnion₂.mpr ⟨n, k, hyM⟩⟩

/-- Every nonempty metric space carrying a Borel-measurable measure that is positive and finite on
balls is second countable. -/
theorem secondCountableTopology_of_isFiniteMeasureOnBalls [Nonempty P] [OpensMeasurableSpace P]
    (μ : Measure P) [μ.IsOpenPosMeasure] [IsFiniteMeasureOnBalls μ] : SecondCountableTopology P :=
  have := separableSpace_of_isFiniteMeasureOnBalls μ; UniformSpace.secondCountable_of_separable P
/-- Every nonempty metric space carrying a Borel-measurable measure that is positive and finite on
balls is a Lindelöf space. -/
theorem lindelofSpace_of_isFiniteMeasureOnBalls [Nonempty P] [OpensMeasurableSpace P]
    (μ : Measure P) [μ.IsOpenPosMeasure] [IsFiniteMeasureOnBalls μ] : LindelofSpace P :=
  have := secondCountableTopology_of_isFiniteMeasureOnBalls μ; inferInstance

end PseudoMetricStanding

section TopologicalStanding
variable {P : Type*} [TopologicalSpace P] [MeasurableSpace P]

/-- On a nonempty topological space, a measure positive on nonempty open sets gives strictly
positive measure to the whole space (`NeZero μ`). -/
theorem measure_univ_pos_of_isOpenPosMeasure [Nonempty P] (μ : Measure P) [μ.IsOpenPosMeasure] :
    0 < μ Set.univ := isOpen_univ.measure_pos μ Set.univ_nonempty

/-- For any outer-regular measure $\mu$ on a topological space, every $\mu$-null set $N$ is
contained in a Borel-measurable set $B$ (in fact a $G_\delta$ set) with $\mu(B) = 0$. -/
theorem exists_borel_measurableSet_superset_measure_zero (μ : Measure P) [μ.OuterRegular]
    {N : Set P} (hN : μ N = 0) :
    ∃ B : Set P, @MeasurableSet P (borel P) B ∧ N ⊆ B ∧ μ B = 0 := by
  have hex (k : ℕ) : ∃ U : Set P, U ⊇ N ∧ IsOpen U ∧ μ U < ((k : ℝ≥0∞) + 1)⁻¹ :=
    N.exists_isOpen_lt_of_lt (((k : ℝ≥0∞) + 1)⁻¹) (hN ▸ ENNReal.inv_pos.mpr
      (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top k, ENNReal.one_ne_top⟩))
  choose U hNU hU_open hU_lt using hex
  refine ⟨⋂ k : ℕ, U k, @MeasurableSet.iInter P ℕ (borel P) _ U fun k ↦
    MeasurableSpace.measurableSet_generateFrom (hU_open k), subset_iInter hNU, ?_⟩
  by_contra hne
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hne
  rcases n with _ | k
  · simp at hn
  · have hlt : μ (⋂ j : ℕ, U j) < ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
      simpa [Nat.cast_add, Nat.cast_one] using (measure_mono (iInter_subset U k)).trans_lt (hU_lt k)
    exact (hn.trans hlt).false

end TopologicalStanding

section CompletedMetricMeasure
variable {P : Type*} [hM : MetricSpace P] [MeasurableSpace P] {μ : Measure P}

/-- `NullMeasurableSpace P μ` inherits the `MetricSpace` structure of `P`. -/
instance NullMeasurableSpace.instMetricSpace : MetricSpace (NullMeasurableSpace P μ) := hM
/-- `NullMeasurableSpace P μ` inherits `Nonempty` from `P`. -/
instance NullMeasurableSpace.instNonempty [h : Nonempty P] : Nonempty (NullMeasurableSpace P μ) := h
/-- When `P` has Borel-measurable open sets (`OpensMeasurableSpace P`), its measure completion
carrier `NullMeasurableSpace P μ` also satisfies `OpensMeasurableSpace`. -/
instance NullMeasurableSpace.instOpensMeasurableSpace [OpensMeasurableSpace P] :
    OpensMeasurableSpace (NullMeasurableSpace P μ) where
  borel_le s hs := (OpensMeasurableSpace.borel_le (α := P) s hs).nullMeasurableSet
/-- Completing an outer-regular measure on a metric space preserves outer regularity. -/
instance Measure.completion.instOuterRegular (μ : Measure P) [μ.OuterRegular] :
    μ.completion.OuterRegular where
  outerRegular A _ r hr := A.exists_isOpen_lt_of_lt (μ := μ) r hr
/-- Completing a measure positive on nonempty open sets preserves `IsOpenPosMeasure`. -/
instance Measure.completion.instIsOpenPosMeasure (μ : Measure P) [μ.IsOpenPosMeasure] :
    μ.completion.IsOpenPosMeasure where
  open_pos _ hU hne := hU.measure_ne_zero μ hne
/-- Completing a measure finite on balls preserves `IsFiniteMeasureOnBalls`. -/
instance Measure.completion.instIsFiniteMeasureOnBalls (μ : Measure P) [IsFiniteMeasureOnBalls μ] :
    IsFiniteMeasureOnBalls μ.completion where
  measure_ball_lt_top x _ hr := measure_ball_lt_top_of_pos μ x hr

/-- Benchmark verification that $\mathbb{R}$ equipped with the completion of Lebesgue measure
(`NullMeasurableSpace ℝ (volume : Measure ℝ)` and `(volume : Measure ℝ).completion`) satisfies all
standing metric-measure assumptions: Borel measurability, completeness, outer regularity,
positivity on nonempty open sets, and finiteness on balls. -/
theorem completedVolume_real_standingAssumptions :
    OpensMeasurableSpace (NullMeasurableSpace ℝ (volume : Measure ℝ)) ∧
      (volume : Measure ℝ).completion.IsComplete ∧
      (volume : Measure ℝ).completion.OuterRegular ∧
      (volume : Measure ℝ).completion.IsOpenPosMeasure ∧
      IsFiniteMeasureOnBalls (volume : Measure ℝ).completion :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

end CompletedMetricMeasure

/-! ### Extended-real absolute difference -/

section ERealAbsSub

/-- Extended-real absolute difference $|a - b| \in [0, \infty]$ on `EReal`, equal to $|x - y|$ when
both $a = x$ and $b = y$ are finite real numbers and $\infty$ whenever either argument is
$\pm\infty$ (implementing the convention $|(\pm\infty) - (\pm\infty)| = \infty$). -/
noncomputable def erealAbsSub (a b : EReal) : ℝ≥0∞ :=
  EReal.rec ⊤ (fun x ↦ EReal.rec ⊤ (fun y ↦ ENNReal.ofReal |x - y|) ⊤ b) ⊤ a
lemma erealAbsSub_def (a b : EReal) : erealAbsSub a b =
    EReal.rec ⊤ (fun x ↦ EReal.rec ⊤ (fun y ↦ ENNReal.ofReal |x - y|) ⊤ b) ⊤ a := rfl
@[simp, grind =] lemma erealAbsSub_coe_coe (x y : ℝ) : erealAbsSub x y = ENNReal.ofReal |x - y| :=
  rfl
@[simp, grind =] lemma erealAbsSub_top_left (b : EReal) : erealAbsSub ⊤ b = ⊤ := rfl
@[simp, grind =] lemma erealAbsSub_top_right (a : EReal) : erealAbsSub a ⊤ = ⊤ := by
  induction a <;> rfl
@[simp, grind =] lemma erealAbsSub_bot_left (b : EReal) : erealAbsSub ⊥ b = ⊤ := rfl
@[simp, grind =] lemma erealAbsSub_bot_right (a : EReal) : erealAbsSub a ⊥ = ⊤ := by
  induction a <;> rfl
/-- Symmetry of `Papers.arxiv_2605_22674.erealAbsSub`. -/
lemma erealAbsSub_comm (a b : EReal) : erealAbsSub a b = erealAbsSub b a := by
  induction a <;> induction b <;> simp [abs_sub_comm]
/-- At a finite real point `(x : ℝ)`, `Papers.arxiv_2605_22674.erealAbsSub x x` vanishes. -/
lemma erealAbsSub_self_coe (x : ℝ) : erealAbsSub x x = 0 := by simp
@[simp] lemma erealAbsSub_neg_neg (a b : EReal) : erealAbsSub (-a) (-b) = erealAbsSub a b := by
  induction a with
  | bot | top => simp
  | coe x =>
    induction b with
    | bot | top => simp
    | coe y => rw [← EReal.coe_neg, ← EReal.coe_neg, erealAbsSub_coe_coe, erealAbsSub_coe_coe,
        neg_sub_neg, abs_sub_comm]
lemma erealAbsSub_zero_right (a : EReal) : erealAbsSub a 0 = a.abs := by
  induction a with
  | bot | top => simp
  | coe x => rw [← EReal.coe_zero, erealAbsSub_coe_coe, sub_zero, EReal.abs_def]
lemma erealAbsSub_zero_left (b : EReal) : erealAbsSub 0 b = b.abs := by
  rw [erealAbsSub_comm, erealAbsSub_zero_right]
/-- `Papers.arxiv_2605_22674.erealAbsSub a b` equals $\infty$ if and only if at least one of
$a, b$ is $\pm\infty$. -/
lemma erealAbsSub_eq_top_iff {a b : EReal} :
    erealAbsSub a b = ⊤ ↔ a = ⊥ ∨ a = ⊤ ∨ b = ⊥ ∨ b = ⊤ := by
  induction a <;> induction b <;> simp
/-- `Papers.arxiv_2605_22674.erealAbsSub a b` is finite if and only if both $a$ and $b$ are finite
real numbers. -/
lemma erealAbsSub_lt_top_iff {a b : EReal} :
    erealAbsSub a b < ⊤ ↔ a ≠ ⊥ ∧ a ≠ ⊤ ∧ b ≠ ⊥ ∧ b ≠ ⊤ := by
  rw [lt_top_iff_ne_top, ne_eq, erealAbsSub_eq_top_iff]; tauto
/-- `Papers.arxiv_2605_22674.erealAbsSub a b` vanishes if and only if $a$ and $b$ are equal finite
real numbers. -/
lemma erealAbsSub_eq_zero_iff {a b : EReal} :
    erealAbsSub a b = 0 ↔ ∃ x : ℝ, a = x ∧ b = x := by
  induction a with
  | bot | top => simp
  | coe x =>
    induction b with
    | bot | top => simp
    | coe y =>
      simp only [erealAbsSub_coe_coe, ENNReal.ofReal_eq_zero, abs_nonpos_iff, sub_eq_zero,
        EReal.coe_eq_coe_iff]
      exact ⟨fun h ↦ ⟨x, rfl, h.symm⟩, fun ⟨z, hxz, hyz⟩ ↦ hxz.trans hyz.symm⟩

/-- Triangle inequality $|a - c| \le |a - b| + |b - c|$ on `EReal` under the convention
$|(\pm\infty) - (\pm\infty)| = \infty$. -/
theorem erealAbsSub_triangle (a b c : EReal) :
    erealAbsSub a c ≤ erealAbsSub a b + erealAbsSub b c := by
  induction a with
  | bot | top => induction b <;> simp
  | coe x =>
    induction b with
    | bot | top => simp
    | coe y =>
      induction c with
      | bot | top => simp
      | coe z =>
        rw [erealAbsSub_coe_coe, erealAbsSub_coe_coe, erealAbsSub_coe_coe,
          ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (abs_sub_le x y z)
/-- Upper bound $|a - b| \le |a| + |b|$ on `EReal`. -/
lemma erealAbsSub_le_add_abs (a b : EReal) : erealAbsSub a b ≤ a.abs + b.abs := by
  induction a with
  | bot | top => simp
  | coe x =>
    induction b with
    | bot | top => simp
    | coe y =>
      rw [erealAbsSub_coe_coe, EReal.abs_def, EReal.abs_def,
        ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (abs_sub x y)
/-- Reverse triangle bound $|a| \le |b| + |a - b|$ on `EReal`. -/
lemma abs_le_add_erealAbsSub (a b : EReal) : a.abs ≤ b.abs + erealAbsSub a b := by
  induction a with
  | bot | top => induction b <;> simp
  | coe x =>
    induction b with
    | bot | top => simp
    | coe y =>
      rw [erealAbsSub_coe_coe, EReal.abs_def, EReal.abs_def,
        ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by linarith [abs_sub_abs_le_abs_sub x y])

end ERealAbsSub

/-! ### Nonconstant rectifiable curves and countable metric spaces -/

section NonconstCurves

section PseudoEMetricNonconst
variable {P : Type*} [PseudoEMetricSpace P]

/-- A curve $\gamma : \mathbb{R} \to P$ is a nonconstant rectifiable curve on $[0, 1]$ if it is
rectifiable on $[0, 1]$ and takes at least one value on $[0, 1]$ distinct from $\gamma(0)$. -/
def IsNonconstRectifiableCurve (γ : ℝ → P) : Prop :=
  Metric.IsRectifiableCurve γ ∧ ∃ t ∈ Icc (0 : ℝ) 1, γ t ≠ γ 0
lemma isNonconstRectifiableCurve_def (γ : ℝ → P) :
    IsNonconstRectifiableCurve γ =
      (Metric.IsRectifiableCurve γ ∧ ∃ t ∈ Icc (0 : ℝ) 1, γ t ≠ γ 0) := rfl
@[simp, grind =] lemma isNonconstRectifiableCurve_iff {γ : ℝ → P} :
    IsNonconstRectifiableCurve γ ↔ Metric.IsRectifiableCurve γ ∧ ∃ t ∈ Icc (0 : ℝ) 1, γ t ≠ γ 0 :=
  Iff.rfl
/-- `Papers.arxiv_2605_22674.IsNonconstRectifiableCurve` depends only on the values of $\gamma$ on
$[0, 1]$. -/
theorem isNonconstRectifiableCurve_congr {γ₁ γ₂ : ℝ → P} (heq : EqOn γ₁ γ₂ (Icc 0 1)) :
    IsNonconstRectifiableCurve γ₁ ↔ IsNonconstRectifiableCurve γ₂ := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨fun ⟨hγ, t, ht, hne⟩ ↦ ⟨(Metric.isRectifiableCurve_congr heq).mp hγ, t, ht, ?_⟩,
    fun ⟨hγ, t, ht, hne⟩ ↦ ⟨(Metric.isRectifiableCurve_congr heq).mpr hγ, t, ht, ?_⟩⟩
  · rwa [← heq ht, ← heq h0]
  · rwa [heq ht, heq h0]
/-- Every rectifiable curve on $[0, 1]$ with distinct endpoints $\gamma(1) \ne \gamma(0)$ is a
nonconstant rectifiable curve. -/
theorem IsRectifiableCurve.isNonconstRectifiableCurve_of_ne {γ : ℝ → P}
    (hγ : Metric.IsRectifiableCurve γ) (hne : γ 1 ≠ γ 0) : IsNonconstRectifiableCurve γ :=
  ⟨hγ, 1, ⟨zero_le_one, le_rfl⟩, hne⟩
/-- Reversing orientation via `Metric.affineSubcurve γ 1 0` preserves
`Papers.arxiv_2605_22674.IsNonconstRectifiableCurve`. -/
theorem IsNonconstRectifiableCurve.affineSubcurve_one_zero {γ : ℝ → P}
    (hγ : IsNonconstRectifiableCurve γ) :
    IsNonconstRectifiableCurve (Metric.affineSubcurve γ 1 0) := by
  obtain ⟨hrect, t, ht, hne⟩ := hγ
  refine ⟨hrect.affineSubcurve ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩, ?_⟩
  by_cases h01 : γ 0 = γ 1
  · refine ⟨1 - t, ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩, ?_⟩
    rw [Metric.affineSubcurve_one_zero, sub_sub_cancel, Metric.affineSubcurve_one_zero, sub_zero,
      ← h01]; exact hne
  · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    rw [Metric.affineSubcurve_one_zero, sub_self, Metric.affineSubcurve_one_zero, sub_zero]
    exact h01
/-- Every affine subcurve $\gamma_{[a, b]}$ ($a, b \in [0, 1]$) of a rectifiable curve with
distinct endpoints $\gamma(b) \ne \gamma(a)$ is a nonconstant rectifiable curve. -/
theorem IsRectifiableCurve.isNonconstRectifiableCurve_affineSubcurve {γ : ℝ → P}
    (hγ : Metric.IsRectifiableCurve γ) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hne : γ b ≠ γ a) : IsNonconstRectifiableCurve (Metric.affineSubcurve γ a b) :=
  IsRectifiableCurve.isNonconstRectifiableCurve_of_ne (hγ.affineSubcurve ha hb) (by simpa using hne)

end PseudoEMetricNonconst

section MetricNonconst
variable {P : Type*} [MetricSpace P]

/-- In a metric space, a curve on $[0, 1]$ is a nonconstant rectifiable curve if and only if it is
rectifiable and has strictly positive total variation `0 < eVariationOn γ (Icc 0 1)`. -/
theorem isNonconstRectifiableCurve_iff_eVariationOn_pos {γ : ℝ → P} :
    IsNonconstRectifiableCurve γ ↔
      Metric.IsRectifiableCurve γ ∧ 0 < eVariationOn γ (Icc 0 1) := by
  refine ⟨fun ⟨hγ, t, ht, hne⟩ ↦ ⟨hγ, ?_⟩, fun ⟨hγ, hpos⟩ ↦ ⟨hγ, ?_⟩⟩
  · exact (edist_pos.mpr hne).trans_le (eVariationOn.edist_le γ ht ⟨le_rfl, zero_le_one⟩)
  · by_contra! hconst
    exact hpos.ne' <| (eVariationOn.eq_zero_iff γ).mpr fun x hx y hy ↦ by
      simp [hconst x hx, hconst y hy]
/-- In a metric space, a curve on $[0, 1]$ is a nonconstant rectifiable curve if and only if it is
rectifiable and has strictly positive real arc length `0 < (eVariationOn γ (Icc 0 1)).toReal`. -/
theorem isNonconstRectifiableCurve_iff_toReal_eVariationOn_pos {γ : ℝ → P} :
    IsNonconstRectifiableCurve γ ↔
      Metric.IsRectifiableCurve γ ∧ 0 < (eVariationOn γ (Icc 0 1)).toReal := by
  rw [isNonconstRectifiableCurve_iff_eVariationOn_pos]
  exact ⟨fun ⟨hγ, hpos⟩ ↦ ⟨hγ, ENNReal.toReal_pos hpos.ne' hγ.2⟩,
    fun ⟨hγ, hpos⟩ ↦ ⟨hγ, (ENNReal.toReal_pos_iff.mp hpos).1⟩⟩
/-- Every curve continuous on $[0, 1]$ into a countable metric space is constant on $[0, 1]$. -/
theorem eq_const_of_continuousOn_Icc_of_countable [Countable P] {γ : ℝ → P}
    (hγ : ContinuousOn γ (Icc (0 : ℝ) 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : γ t = γ 0 := by
  let f : ℝ → ℝ := fun s ↦ dist (γ s) (γ 0)
  have hf : ContinuousOn f (Icc 0 t) := continuous_dist.comp_continuousOn
    ((hγ.mono (Icc_subset_Icc_right ht.2)).prodMk continuousOn_const)
  have hf0 : f 0 = 0 := dist_self (γ 0)
  have hsub : Icc (0 : ℝ) (f t) ⊆ (fun x : P ↦ dist x (γ 0)) '' Set.univ := fun y hy ↦ by
    rcases intermediate_value_Icc ht.1 hf ⟨hf0.symm ▸ hy.1, hy.2⟩ with ⟨s, _, rfl⟩
    exact ⟨γ s, trivial, rfl⟩
  have hvol : MeasureTheory.volume (Icc (0 : ℝ) (f t)) = 0 :=
    (((countable_univ : (Set.univ : Set P).Countable).image _).mono hsub).measure_zero _
  rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_eq_zero] at hvol
  exact dist_le_zero.mp hvol
/-- A countable metric space admits no nonconstant rectifiable curves. -/
theorem not_isNonconstRectifiableCurve_of_countable [Countable P] (γ : ℝ → P) :
    ¬ IsNonconstRectifiableCurve γ :=
  fun ⟨⟨hcont, _⟩, _, ht, hne⟩ ↦ hne (eq_const_of_continuousOn_Icc_of_countable hcont ht)

end MetricNonconst
end NonconstCurves

/-! ### Upper gradients, $N^{1,\infty}(\mathcal{P})$, and Sobolev $C_\infty$-capacity -/

section UpperGradients
variable {P : Type*} [MetricSpace P]

/-- A Borel function $g : P \to [0, \infty]$ is an upper gradient of $u : P \to \mathrm{EReal}$ if
$|u(\gamma(0)) - u(\gamma(1))| \le \int_\gamma g \, ds$ along every nonconstant rectifiable curve
$\gamma : [0, 1] \to P$, using the convention $|(\pm\infty) - (\pm\infty)| = \infty$. -/
def IsUpperGradient (u : P → EReal) (g : P → ℝ≥0∞) : Prop :=
  @Measurable P ℝ≥0∞ (borel P) _ g ∧
    ∀ ⦃γ : ℝ → P⦄, IsNonconstRectifiableCurve γ →
      erealAbsSub (u (γ 0)) (u (γ 1)) ≤ curveELIntegral g γ
lemma isUpperGradient_def (u : P → EReal) (g : P → ℝ≥0∞) : IsUpperGradient u g =
    (@Measurable P ℝ≥0∞ (borel P) _ g ∧ ∀ ⦃γ : ℝ → P⦄, IsNonconstRectifiableCurve γ →
      erealAbsSub (u (γ 0)) (u (γ 1)) ≤ curveELIntegral g γ) := rfl
@[simp, grind =] lemma isUpperGradient_iff {u : P → EReal} {g : P → ℝ≥0∞} :
    IsUpperGradient u g ↔ @Measurable P ℝ≥0∞ (borel P) _ g ∧
      ∀ ⦃γ : ℝ → P⦄, IsNonconstRectifiableCurve γ →
        erealAbsSub (u (γ 0)) (u (γ 1)) ≤ curveELIntegral g γ := Iff.rfl
/-- Every upper gradient is Borel measurable. -/
theorem IsUpperGradient.borel_measurable {u : P → EReal} {g : P → ℝ≥0∞}
    (hg : IsUpperGradient u g) : @Measurable P ℝ≥0∞ (borel P) _ g := hg.1
/-- On a metric space with `OpensMeasurableSpace`, every upper gradient is measurable. -/
theorem IsUpperGradient.measurable [MeasurableSpace P] [OpensMeasurableSpace P] {u : P → EReal}
    {g : P → ℝ≥0∞} (hg : IsUpperGradient u g) : Measurable g :=
  hg.1.mono OpensMeasurableSpace.borel_le le_rfl
/-- Upper-gradient bound along a nonconstant rectifiable curve on $[0, 1]$. -/
theorem IsUpperGradient.erealAbsSub_le {u : P → EReal} {g : P → ℝ≥0∞} (hg : IsUpperGradient u g)
    {γ : ℝ → P} (hγ : IsNonconstRectifiableCurve γ) :
    erealAbsSub (u (γ 0)) (u (γ 1)) ≤ curveELIntegral g γ := hg.2 hγ

private lemma isUpperGradient_mp_forall_Icc {u : P → EReal} {g : P → ℝ≥0∞}
    (hg : IsUpperGradient u g) :
    ∀ ⦃a b : ℝ⦄, a ≤ b → ∀ ⦃γ : ℝ → P⦄, ContinuousOn γ (Icc a b) →
      BoundedVariationOn γ (Icc a b) → (∃ t ∈ Icc a b, γ t ≠ γ a) →
      erealAbsSub (u (γ a)) (u (γ b)) ≤
        ∫⁻ s in Icc (0 : ℝ) (eVariationOn γ (Icc a b)).toReal,
          g (naturalParameterization γ (Icc a b) a s) := by
  intro a b hab γ hcont hbv ⟨t, ht, hne⟩
  have hab_lt : a < b := lt_of_le_of_ne hab fun heq ↦
    hne (by subst heq; exact le_antisymm ht.2 ht.1 ▸ rfl)
  let φ : ℝ → ℝ := AffineMap.lineMap a b
  have hφ_cont : ContinuousOn φ (Icc 0 1) :=
    (AffineMap.lineMap_continuous (R := ℝ)).continuousOn
  have hφ_mono : MonotoneOn φ (Icc 0 1) := fun _ _ _ _ hxy ↦ by
    simp only [φ, AffineMap.lineMap_apply_ring']; nlinarith
  have hφ0 : φ 0 = a := AffineMap.lineMap_apply_zero a b
  have hφ1 : φ 1 = b := AffineMap.lineMap_apply_one a b
  have hlen : eVariationOn (γ ∘ φ) (Icc 0 1) = eVariationOn γ (Icc a b) := by
    rw [eVariationOn.comp_eq_of_monotoneOn γ φ hφ_mono,
      hφ_cont.image_Icc_of_monotoneOn zero_le_one hφ_mono, hφ0, hφ1]
  have hrect : Metric.IsRectifiableCurve (γ ∘ φ) :=
    ⟨hcont.comp hφ_cont ((convex_Icc a b).mapsTo_lineMap (left_mem_Icc.mpr hab)
        (right_mem_Icc.mpr hab)), by rwa [BoundedVariationOn, hlen]⟩
  let s₀ : ℝ := (t - a) / (b - a)
  have hba : 0 < b - a := sub_pos.mpr hab_lt
  have hs₀ : s₀ ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ht.1) hba.le, (div_le_one hba).mpr (sub_le_sub_right ht.2 a)⟩
  have hφs₀ : φ s₀ = t := by
    simp only [φ, s₀, AffineMap.lineMap_apply_ring']; field_simp [hba.ne']; ring
  have hbound := hg.2 ⟨hrect, s₀, hs₀, by simpa [Function.comp_apply, hφs₀, hφ0] using hne⟩
  rwa [Function.comp_apply, Function.comp_apply, hφ0, hφ1,
    curveELIntegral_comp_of_monotoneOn hbv hcont hφ_cont hφ_mono hφ0 hφ1] at hbound

/-- Equivalence of `Papers.arxiv_2605_22674.IsUpperGradient` with the upper-gradient inequality over
nonconstant rectifiable curves parameterized on arbitrary compact intervals $[a, b]$ ($a \le b$). -/
theorem isUpperGradient_iff_forall_Icc {u : P → EReal} {g : P → ℝ≥0∞} :
    IsUpperGradient u g ↔ @Measurable P ℝ≥0∞ (borel P) _ g ∧
      ∀ ⦃a b : ℝ⦄, a ≤ b → ∀ ⦃γ : ℝ → P⦄, ContinuousOn γ (Icc a b) →
        BoundedVariationOn γ (Icc a b) → (∃ t ∈ Icc a b, γ t ≠ γ a) →
        erealAbsSub (u (γ a)) (u (γ b)) ≤
          ∫⁻ s in Icc (0 : ℝ) (eVariationOn γ (Icc a b)).toReal,
            g (naturalParameterization γ (Icc a b) a s) :=
  ⟨fun hg ↦ ⟨hg.1, isUpperGradient_mp_forall_Icc hg⟩,
    fun ⟨hgm, hg⟩ ↦ ⟨hgm, fun γ ⟨⟨hcont, hbv⟩, hnc⟩ ↦ by
      rw [Metric.IsRectifiableCurve.curveELIntegral_eq ⟨hcont, hbv⟩]
      exact hg zero_le_one hcont hbv hnc⟩⟩

/-- Equivalence of `Papers.arxiv_2605_22674.IsUpperGradient` with the upper-gradient inequality over
nonconstant rectifiable curves parameterized on $[0, l]$ ($0 < l$). -/
theorem isUpperGradient_iff_forall_Icc_zero_pos {u : P → EReal} {g : P → ℝ≥0∞} :
    IsUpperGradient u g ↔ @Measurable P ℝ≥0∞ (borel P) _ g ∧
      ∀ ⦃l : ℝ⦄, 0 < l → ∀ ⦃γ : ℝ → P⦄, ContinuousOn γ (Icc 0 l) →
        BoundedVariationOn γ (Icc 0 l) → (∃ t ∈ Icc 0 l, γ t ≠ γ 0) →
        erealAbsSub (u (γ 0)) (u (γ l)) ≤
          ∫⁻ s in Icc (0 : ℝ) (eVariationOn γ (Icc 0 l)).toReal,
            g (naturalParameterization γ (Icc 0 l) 0 s) := by
  refine ⟨fun hg ↦ ⟨hg.1, fun l hl γ hcont hbv hnc ↦
    (isUpperGradient_iff_forall_Icc.mp hg).2 hl.le hcont hbv hnc⟩,
    fun ⟨hgm, hg⟩ ↦ ⟨hgm, fun γ ⟨⟨hcont, hbv⟩, hnc⟩ ↦ ?_⟩⟩
  rw [Metric.IsRectifiableCurve.curveELIntegral_eq ⟨hcont, hbv⟩]
  exact hg zero_lt_one hcont hbv hnc

/-- Equivalence of `Papers.arxiv_2605_22674.IsUpperGradient` with the arc-length upper-gradient
inequality $|u(\gamma(0)) - u(\gamma(l))| \le \int_0^l g(\gamma(s)) \, ds$ over all unit-speed
curves $\gamma : [0, l] \to P$ with $l > 0$. -/
theorem isUpperGradient_iff_forall_unitSpeed {u : P → EReal} {g : P → ℝ≥0∞} :
    IsUpperGradient u g ↔ @Measurable P ℝ≥0∞ (borel P) _ g ∧
      ∀ ⦃l : ℝ⦄, 0 < l → ∀ ⦃γ : ℝ → P⦄, HasUnitSpeedOn γ (Icc 0 l) →
        erealAbsSub (u (γ 0)) (u (γ l)) ≤ ∫⁻ s in Icc (0 : ℝ) l, g (γ s) := by
  refine ⟨fun hg ↦ ⟨hg.1, fun l hl γ hunit ↦ ?_⟩, fun ⟨hgm, hg⟩ ↦ ⟨hgm, fun γ hγ ↦ ?_⟩⟩
  · have hcont : ContinuousOn γ (Icc 0 l) := hunit.lipschitzOnWith.continuousOn
    have hvar : eVariationOn γ (Icc 0 l) = ENNReal.ofReal l := by
      simpa [inter_self] using hunit (left_mem_Icc.mpr hl.le) (right_mem_Icc.mpr hl.le)
    have hbv : BoundedVariationOn γ (Icc 0 l) := by
      rw [BoundedVariationOn, hvar]; exact ENNReal.ofReal_ne_top
    have htoReal : (eVariationOn γ (Icc 0 l)).toReal = l := by
      rw [hvar, ENNReal.toReal_ofReal hl.le]
    have hnc : ∃ t ∈ Icc 0 l, γ t ≠ γ 0 := by
      by_contra! hconst
      have hzero : eVariationOn γ (Icc 0 l) = 0 :=
        (eVariationOn.eq_zero_iff γ).mpr fun x hx y hy ↦ by simp [hconst x hx, hconst y hy]
      exact hl.not_ge (ENNReal.ofReal_eq_zero.mp (hvar.symm.trans hzero))
    have hv_id : ∀ s ∈ Icc 0 l, variationOnFromTo γ (Icc 0 l) 0 s = s := fun s hs ↦ by
      simpa using (hasConstantSpeedOnWith_iff_variationOnFromTo_eq.mp hunit).2
        (left_mem_Icc.mpr hl.le) hs
    have hnp : EqOn γ (naturalParameterization γ (Icc 0 l) 0) (Icc 0 l) := by
      have hnp' := hbv.eqOn_naturalParameterization hcont hl.le (g := γ) fun s hs ↦ by
        simp [hv_id s hs]
      rwa [htoReal] at hnp'
    have hbound := (isUpperGradient_iff_forall_Icc_zero_pos.mp hg).2 hl hcont hbv hnc
    rw [htoReal] at hbound
    exact hbound.trans_eq (setLIntegral_congr_fun measurableSet_Icc fun s hs ↦
      congrArg g (hnp hs).symm)
  · obtain ⟨hrect, hpos⟩ := isNonconstRectifiableCurve_iff_toReal_eVariationOn_pos.mp hγ
    let l := (eVariationOn γ (Icc 0 1)).toReal
    let η := naturalParameterization γ (Icc 0 1) 0
    have hη0 : η 0 = γ 0 :=
      hrect.2.locallyBoundedVariationOn.naturalParameterization_zero ⟨le_rfl, zero_le_one⟩
    have hηl : η l = γ 1 := hrect.2.naturalParameterization_toReal_eVariationOn zero_le_one
    rw [hrect.curveELIntegral_eq, ← hη0, ← hηl]
    exact hg hpos hrect.hasUnitSpeedOn_naturalParameterization

/-- The constant function $\infty$ is an upper gradient of every $u : P \to \mathrm{EReal}$. -/
theorem isUpperGradient_top (u : P → EReal) : IsUpperGradient u (fun _ ↦ ⊤) := by
  refine ⟨@measurable_const ℝ≥0∞ P _ (borel P) ⊤, fun γ hγ ↦ ?_⟩
  obtain ⟨hrect, hpos⟩ := isNonconstRectifiableCurve_iff_toReal_eVariationOn_pos.mp hγ
  rw [curveELIntegral_const hrect ⊤, ENNReal.top_mul (ENNReal.ofReal_pos.mpr hpos).ne']
  exact le_top
/-- The zero function is an upper gradient of every finite real constant function
$x \mapsto (c : \mathrm{EReal})$. -/
theorem isUpperGradient_const (c : ℝ) : IsUpperGradient (fun _ : P ↦ (c : EReal)) 0 :=
  ⟨@measurable_const ℝ≥0∞ P _ (borel P) 0, fun _ _ ↦ by simp⟩
/-- Pointwise monotonicity for Borel functions preserves `Papers.arxiv_2605_22674.IsUpperGradient`.
-/
theorem IsUpperGradient.mono {u : P → EReal} {g₁ g₂ : P → ℝ≥0∞} (hg₁ : IsUpperGradient u g₁)
    (hg₂ : @Measurable P ℝ≥0∞ (borel P) _ g₂) (hle : g₁ ≤ g₂) : IsUpperGradient u g₂ :=
  ⟨hg₂, fun _ hγ ↦ (hg₁.2 hγ).trans (curveELIntegral_mono hle _)⟩
/-- If $u$ and $v$ agree at the endpoints of every nonconstant rectifiable curve, they share the
same upper gradients. -/
theorem IsUpperGradient.congr_of_forall_curve {u v : P → EReal} {g : P → ℝ≥0∞}
    (hg : IsUpperGradient u g)
    (heq : ∀ ⦃γ : ℝ → P⦄, IsNonconstRectifiableCurve γ →
      u (γ 0) = v (γ 0) ∧ u (γ 1) = v (γ 1)) : IsUpperGradient v g :=
  ⟨hg.1, fun _ hγ ↦ let ⟨h0, h1⟩ := heq hγ; h0 ▸ h1 ▸ hg.2 hγ⟩
/-- Every $K$-Lipschitz real-valued function $f : P \to \mathbb{R}$ admits the constant function
$K$ as an upper gradient when viewed in `EReal`. -/
theorem isUpperGradient_of_lipschitzWith {K : ℝ≥0} {f : P → ℝ} (hf : LipschitzWith K f) :
    IsUpperGradient (fun x ↦ (f x : EReal)) (fun _ ↦ (K : ℝ≥0∞)) := by
  refine ⟨@measurable_const ℝ≥0∞ P _ (borel P) (K : ℝ≥0∞), fun γ hγ ↦ ?_⟩
  rw [erealAbsSub_coe_coe, ← Real.dist_eq, ← edist_dist, curveELIntegral_const hγ.1 K,
    ENNReal.ofReal_toReal hγ.1.2]
  exact (hf.edist_le_mul (γ 0) (γ 1)).trans
    (mul_le_mul_right (eVariationOn.edist_le γ (s := Icc (0 : ℝ) 1)
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)) _)

/-- Postcomposing $u : P \to \mathrm{EReal}$ with $\Phi : \mathrm{EReal} \to \mathrm{EReal}$
satisfying $|\Phi(x) - \Phi(y)| \le L |x - y|$ on $\mathbb{R}$ for $L > 0$ scales any upper
gradient $g$ of $u$ to $L \cdot g$. -/
theorem IsUpperGradient.comp_ereal_of_pos {u : P → EReal} {g : P → ℝ≥0∞}
    (hg : IsUpperGradient u g) {Φ : EReal → EReal} {L : ℝ≥0} (hL : 0 < L)
    (hΦ : ∀ x y : ℝ, erealAbsSub (Φ x) (Φ y) ≤ (L : ℝ≥0∞) * ENNReal.ofReal |x - y|) :
    IsUpperGradient (fun p ↦ Φ (u p)) (fun p ↦ (L : ℝ≥0∞) * g p) := by
  refine ⟨hg.1.const_mul (L : ℝ≥0∞), fun γ hγ ↦ ?_⟩
  dsimp only; rw [curveELIntegral_const_mul ENNReal.coe_ne_top]
  cases hu0 : u (γ 0) with
  | bot | top =>
    have htop : curveELIntegral g γ = ⊤ := top_unique (by simpa [hu0] using hg.2 hγ)
    rw [htop, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hL.ne')]; exact le_top
  | coe x =>
    cases hu1 : u (γ 1) with
    | bot | top =>
      have htop : curveELIntegral g γ = ⊤ := top_unique (by simpa [hu0, hu1] using hg.2 hγ)
      rw [htop, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hL.ne')]; exact le_top
    | coe y =>
      calc erealAbsSub (Φ x) (Φ y)
        _ ≤ (L : ℝ≥0∞) * ENNReal.ofReal |x - y| := hΦ x y
        _ = (L : ℝ≥0∞) * erealAbsSub (u (γ 0)) (u (γ 1)) := by simp [hu0, hu1]
        _ ≤ (L : ℝ≥0∞) * curveELIntegral g γ := mul_le_mul_right (hg.2 hγ) _

/-- Postcomposing a real-valued function $u : P \to \mathbb{R}$ with a $K$-Lipschitz map
$\varphi : \mathbb{R} \to \mathbb{R}$ scales any upper gradient $g$ of $(u : P \to \mathrm{EReal})$
to $K \cdot g$. -/
theorem IsUpperGradient.comp_lipschitzWith_real {u : P → ℝ} {g : P → ℝ≥0∞}
    (hg : IsUpperGradient (fun p ↦ (u p : EReal)) g) {K : ℝ≥0} {φ : ℝ → ℝ}
    (hφ : LipschitzWith K φ) :
    IsUpperGradient (fun p ↦ (φ (u p) : EReal)) (fun p ↦ (K : ℝ≥0∞) * g p) := by
  refine ⟨hg.1.const_mul (K : ℝ≥0∞), fun γ hγ ↦ ?_⟩
  rw [curveELIntegral_const_mul ENNReal.coe_ne_top, erealAbsSub_coe_coe, ← Real.dist_eq,
    ← edist_dist]
  calc edist (φ (u (γ 0))) (φ (u (γ 1)))
    _ ≤ (K : ℝ≥0∞) * edist (u (γ 0)) (u (γ 1)) := hφ.edist_le_mul _ _
    _ = (K : ℝ≥0∞) * erealAbsSub (u (γ 0) : EReal) (u (γ 1) : EReal) := by
      rw [edist_dist, Real.dist_eq, erealAbsSub_coe_coe]
    _ ≤ (K : ℝ≥0∞) * curveELIntegral g γ := mul_le_mul_right (hg.2 hγ) _

/-- Exact formula for `MeasureTheory.curveELIntegral` of a Borel indicator
`B.indicator (fun _ ↦ ⊤)` along a rectifiable curve. -/
theorem curveELIntegral_indicator_top {B : Set P} (hB : @MeasurableSet P (borel P) B) {γ : ℝ → P}
    (hγ : Metric.IsRectifiableCurve γ) :
    curveELIntegral (B.indicator fun _ ↦ (⊤ : ℝ≥0∞)) γ =
      ⊤ * volume (Icc (0 : ℝ) (eVariationOn γ (Icc 0 1)).toReal ∩
        naturalParameterization γ (Icc 0 1) 0 ⁻¹' B) := by
  let L := (eVariationOn γ (Icc 0 1)).toReal
  let η := naturalParameterization γ (Icc 0 1) 0
  have hcont : Continuous ((Icc (0 : ℝ) L).domRestrict η) :=
    continuousOn_iff_continuous_domRestrict.mp
      hγ.lipschitzOnWith_naturalParameterization.continuousOn
  have hmeas_sub : MeasurableSet ((Icc (0 : ℝ) L).domRestrict η ⁻¹' B) :=
    BorelSpace.measurable_eq (α := Icc (0 : ℝ) L) ▸ hcont.borel_measurable hB
  have himg : Subtype.val '' ((Icc (0 : ℝ) L).domRestrict η ⁻¹' B) = Icc (0 : ℝ) L ∩ η ⁻¹' B := by
    ext s; exact ⟨by rintro ⟨⟨t, ht⟩, hBt, rfl⟩; exact ⟨ht, hBt⟩,
      by rintro ⟨hs, hBs⟩; exact ⟨⟨s, hs⟩, hBs, rfl⟩⟩
  have hmeas : MeasurableSet (Icc (0 : ℝ) L ∩ η ⁻¹' B) :=
    himg ▸ MeasurableSet.subtype_image measurableSet_Icc hmeas_sub
  rw [hγ.curveELIntegral_eq]
  have hcongr : ∫⁻ s in Icc (0 : ℝ) L, B.indicator (fun _ ↦ (⊤ : ℝ≥0∞)) (η s) =
      ∫⁻ s in Icc (0 : ℝ) L, (Icc (0 : ℝ) L ∩ η ⁻¹' B).indicator (fun _ ↦ (⊤ : ℝ≥0∞)) s :=
    setLIntegral_congr_fun measurableSet_Icc fun s hs ↦ by by_cases hsB : η s ∈ B <;> simp [hs, hsB]
  rw [hcongr, setLIntegral_indicator hmeas, inter_eq_self_of_subset_left inter_subset_left,
    setLIntegral_const]

/-- Criterion for `B.indicator (fun _ ↦ ⊤)` ($B$ Borel) to be an upper gradient of $u$: along every
nonconstant rectifiable curve spending zero arc length in $B$, $u$ must take equal finite values at
the endpoints. -/
theorem isUpperGradient_indicator_top_iff {u : P → EReal} {B : Set P}
    (hB : @MeasurableSet P (borel P) B) :
    IsUpperGradient u (B.indicator fun _ ↦ (⊤ : ℝ≥0∞)) ↔
      ∀ ⦃γ : ℝ → P⦄, IsNonconstRectifiableCurve γ →
        volume (Icc (0 : ℝ) (eVariationOn γ (Icc 0 1)).toReal ∩
          naturalParameterization γ (Icc 0 1) 0 ⁻¹' B) = 0 →
        erealAbsSub (u (γ 0)) (u (γ 1)) = 0 := by
  have hBm : @Measurable P ℝ≥0∞ (borel P) _ (B.indicator fun _ ↦ (⊤ : ℝ≥0∞)) :=
    (@measurable_const ℝ≥0∞ P _ (borel P) ⊤).indicator hB
  refine ⟨fun hg γ hγ hvol ↦ ?_, fun h ↦ ⟨hBm, fun γ hγ ↦ ?_⟩⟩
  · have hle := hg.2 hγ
    rwa [curveELIntegral_indicator_top hB hγ.1, hvol, mul_zero, nonpos_iff_eq_zero] at hle
  · rw [curveELIntegral_indicator_top hB hγ.1]
    rcases eq_or_ne (volume (Icc (0 : ℝ) (eVariationOn γ (Icc 0 1)).toReal ∩
        naturalParameterization γ (Icc 0 1) 0 ⁻¹' B)) 0 with hvol | hvol
    · simp [h hγ hvol]
    · rw [ENNReal.top_mul hvol]; exact le_top

/-- If an open set $G$ meets a nonconstant rectifiable curve $\gamma$ at some parameter
$t \in [0, 1]$, then $\int_\gamma \infty \cdot \mathbf{1}_G \, ds = \infty$. -/
theorem curveELIntegral_indicator_top_of_isOpen {G : Set P} (hG : IsOpen G) {γ : ℝ → P}
    (hγ : IsNonconstRectifiableCurve γ) (hmeet : ∃ t ∈ Icc (0 : ℝ) 1, γ t ∈ G) :
    curveELIntegral (G.indicator fun _ ↦ (⊤ : ℝ≥0∞)) γ = ⊤ := by
  obtain ⟨hrect, hL_pos⟩ := isNonconstRectifiableCurve_iff_toReal_eVariationOn_pos.mp hγ
  obtain ⟨t, ht, hγt⟩ := hmeet
  let L := (eVariationOn γ (Icc 0 1)).toReal
  let η := naturalParameterization γ (Icc 0 1) 0
  let s₀ := variationOnFromTo γ (Icc 0 1) 0 t
  have hs₀ : s₀ ∈ Icc (0 : ℝ) L := hrect.image_variationOnFromTo_Icc ▸ mem_image_of_mem _ ht
  have hηs₀ : η s₀ ∈ G := by
    simpa [η, s₀, hrect.naturalParameterization_variationOnFromTo ht] using hγt
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hG (η s₀) hηs₀
  let a := max 0 (s₀ - r / 2); let b := min L (s₀ + r / 2)
  have hab : a < b := by
    simp only [a, b, max_lt_iff, lt_min_iff]
    exact ⟨⟨hL_pos, by linarith [hs₀.2, hr]⟩, ⟨by linarith [hs₀.1, hr], by linarith [hr]⟩⟩
  have hsub : Icc a b ⊆ Icc (0 : ℝ) L ∩ η ⁻¹' G := fun s hs ↦ by
    have hsL : s ∈ Icc (0 : ℝ) L :=
      ⟨(le_max_left 0 (s₀ - r / 2)).trans hs.1, hs.2.trans (min_le_left L (s₀ + r / 2))⟩
    have ha_le : s₀ - r / 2 ≤ s := (le_max_right 0 (s₀ - r / 2)).trans hs.1
    have hb_le : s ≤ s₀ + r / 2 := hs.2.trans (min_le_right L (s₀ + r / 2))
    refine ⟨hsL, hball (Metric.mem_ball.mpr ?_)⟩
    have hlip : dist (η s) (η s₀) ≤ (1 : ℝ≥0) * dist s s₀ :=
      hrect.lipschitzOnWith_naturalParameterization.dist_le_mul s hsL s₀ hs₀
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
    have habs : |s - s₀| ≤ r / 2 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    linarith
  have hvol_ne : volume (Icc (0 : ℝ) L ∩ η ⁻¹' G) ≠ 0 := by
    have hpos : 0 < volume (Icc a b) := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    exact (hpos.trans_le (measure_mono hsub)).ne'
  rw [curveELIntegral_indicator_top (MeasurableSpace.measurableSet_generateFrom hG) hrect,
    ENNReal.top_mul hvol_ne]

end UpperGradients

/-! ### $L^\infty(\mathcal{P})$, $N^{1,\infty}(\mathcal{P})$, and Sobolev $C_\infty$-capacity -/

section Linfty
variable {P : Type*} [MeasurableSpace P]

/-- The essential supremum of any indicator supported on a $\mu$-null set vanishes. -/
theorem essSup_indicator_of_measure_zero (μ : Measure P) {B : Set P} (hB : μ B = 0)
    (f : P → ℝ≥0∞) : essSup (B.indicator f) μ = 0 := by
  rw [ENNReal.essSup_eq_zero_iff]
  filter_upwards [compl_mem_ae_iff.mpr hB] with x hx using indicator_of_notMem hx f

/-- Essential supremum norm $\|u\|_{L^\infty(\mathcal{P})} = \mathrm{ess\,sup}_{x} |u(x)|$ of an
extended-real function $u : P \to \mathrm{EReal}$ with respect to $\mu$. -/
noncomputable def linftyENorm (μ : Measure P) (u : P → EReal) : ℝ≥0∞ :=
  essSup (fun x ↦ (u x).abs) μ
lemma linftyENorm_def (μ : Measure P) (u : P → EReal) :
    linftyENorm μ u = essSup (fun x ↦ (u x).abs) μ := rfl
@[simp] lemma linftyENorm_zero (μ : Measure P) : linftyENorm μ 0 = 0 := by
  rw [linftyENorm_def, ENNReal.essSup_eq_zero_iff]; exact Eventually.of_forall fun _ ↦ by simp
@[simp] lemma linftyENorm_neg (μ : Measure P) (u : P → EReal) :
    linftyENorm μ (-u) = linftyENorm μ u := by simp [linftyENorm_def]
/-- Almost-everywhere bound $|u(x)| \le \|u\|_{L^\infty(\mathcal{P})}$. -/
theorem ae_abs_le_linftyENorm (μ : Measure P) (u : P → EReal) :
    ∀ᵐ x ∂μ, (u x).abs ≤ linftyENorm μ u := ENNReal.ae_le_essSup (fun x ↦ (u x).abs)
/-- Almost-everywhere congruence preserves `Papers.arxiv_2605_22674.linftyENorm`. -/
theorem linftyENorm_congr_ae {μ : Measure P} {u v : P → EReal} (h : u =ᵐ[μ] v) :
    linftyENorm μ u = linftyENorm μ v := essSup_congr_ae (h.mono fun _ hx ↦ congrArg EReal.abs hx)
/-- `Papers.arxiv_2605_22674.linftyENorm` of a constant function under `[NeZero μ]`. -/
@[simp] theorem linftyENorm_const (μ : Measure P) [NeZero μ] (c : EReal) :
    linftyENorm μ (fun _ ↦ c) = c.abs := essSup_const' c.abs
/-- Upper bound on `Papers.arxiv_2605_22674.linftyENorm` of a constant function without
`[NeZero μ]`. -/
theorem linftyENorm_const_le (μ : Measure P) (c : EReal) :
    linftyENorm μ (fun _ ↦ c) ≤ c.abs :=
  essSup_le_of_ae_le c.abs (Eventually.of_forall fun _ ↦ le_rfl)

/-- Membership in $L^\infty(\mathcal{P})$ for everywhere-defined $\mathrm{EReal}$-valued functions:
$u$ is $\mu$-measurable and $\|u\|_{L^\infty(\mathcal{P})} < \infty$. -/
def MemLinfty (μ : Measure P) (u : P → EReal) : Prop := Measurable u ∧ linftyENorm μ u < ⊤
lemma memLinfty_def (μ : Measure P) (u : P → EReal) :
    MemLinfty μ u = (Measurable u ∧ linftyENorm μ u < ⊤) := rfl
@[simp, grind =] lemma memLinfty_iff {μ : Measure P} {u : P → EReal} :
    MemLinfty μ u ↔ Measurable u ∧ linftyENorm μ u < ⊤ := Iff.rfl
/-- Every finite real constant function belongs to $L^\infty(\mathcal{P})$. -/
theorem memLinfty_const (μ : Measure P) (c : ℝ) : MemLinfty μ (fun _ ↦ (c : EReal)) :=
  ⟨measurable_const, (linftyENorm_const_le μ c).trans_lt (EReal.abs_coe_lt_top c)⟩

end Linfty

section NewtonianAndCapacity
variable {P : Type*} [MetricSpace P] [MeasurableSpace P]

/-- Newtonian norm $\|u\|_{N^{1,\infty}(\mathcal{P})} = \|u\|_{L^\infty(\mathcal{P})} +
\inf_g \|g\|_{L^\infty(\mathcal{P})}$, where the infimum ranges over all Borel upper gradients $g$
of $u$. -/
noncomputable def newtonianInftyNorm (μ : Measure P) (u : P → EReal) : ℝ≥0∞ :=
  linftyENorm μ u + ⨅ (g : P → ℝ≥0∞) (_ : IsUpperGradient u g), essSup g μ
lemma newtonianInftyNorm_def (μ : Measure P) (u : P → EReal) : newtonianInftyNorm μ u =
    linftyENorm μ u + ⨅ (g : P → ℝ≥0∞) (_ : IsUpperGradient u g), essSup g μ := rfl
/-- The $L^\infty$ norm is bounded above by the $N^{1,\infty}$ norm. -/
theorem linftyENorm_le_newtonianInftyNorm (μ : Measure P) (u : P → EReal) :
    linftyENorm μ u ≤ newtonianInftyNorm μ u := le_self_add
/-- Upper bound on `Papers.arxiv_2605_22674.newtonianInftyNorm` from a specific upper gradient $g$
of $u$. -/
theorem newtonianInftyNorm_le_of_isUpperGradient (μ : Measure P) {u : P → EReal} {g : P → ℝ≥0∞}
    (hg : IsUpperGradient u g) : newtonianInftyNorm μ u ≤ linftyENorm μ u + essSup g μ :=
  add_le_add le_rfl (iInf₂_le g hg)
/-- Upper bound on `Papers.arxiv_2605_22674.newtonianInftyNorm` of a finite real constant without
`[NeZero μ]`. -/
theorem newtonianInftyNorm_const_le (μ : Measure P) (c : ℝ) :
    newtonianInftyNorm μ (fun _ ↦ (c : EReal)) ≤ ENNReal.ofReal |c| := by
  have h0 : essSup (0 : P → ℝ≥0∞) μ = 0 := ENNReal.essSup_eq_zero_iff.mpr EventuallyEq.rfl
  calc newtonianInftyNorm μ (fun _ ↦ (c : EReal))
    _ ≤ linftyENorm μ (fun _ ↦ (c : EReal)) + essSup (0 : P → ℝ≥0∞) μ :=
      newtonianInftyNorm_le_of_isUpperGradient μ (isUpperGradient_const c)
    _ ≤ (c : EReal).abs + 0 := add_le_add (linftyENorm_const_le μ c) h0.le
    _ = ENNReal.ofReal |c| := by simp [EReal.abs_def]
@[simp] theorem newtonianInftyNorm_zero (μ : Measure P) : newtonianInftyNorm μ 0 = 0 := by
  simpa [Pi.zero_def] using newtonianInftyNorm_const_le μ 0
/-- On a space with `[NeZero μ]`, the $N^{1,\infty}$ norm of a finite real constant $c$ equals
$|c|$. -/
@[simp] theorem newtonianInftyNorm_const (μ : Measure P) [NeZero μ] (c : ℝ) :
    newtonianInftyNorm μ (fun _ ↦ (c : EReal)) = ENNReal.ofReal |c| :=
  le_antisymm (newtonianInftyNorm_const_le μ c)
    (by simpa [EReal.abs_def] using linftyENorm_le_newtonianInftyNorm μ (fun _ ↦ (c : EReal)))

/-- Membership in the Newtonian space $N^{1,\infty}(\mathcal{P})$: $u$ is $\mu$-measurable and has
finite Newtonian norm $\|u\|_{N^{1,\infty}(\mathcal{P})} < \infty$. -/
def MemNewtonianInfty (μ : Measure P) (u : P → EReal) : Prop :=
  Measurable u ∧ newtonianInftyNorm μ u < ⊤
lemma memNewtonianInfty_def (μ : Measure P) (u : P → EReal) :
    MemNewtonianInfty μ u = (Measurable u ∧ newtonianInftyNorm μ u < ⊤) := rfl
@[simp, grind =] lemma memNewtonianInfty_iff {μ : Measure P} {u : P → EReal} :
    MemNewtonianInfty μ u ↔ Measurable u ∧ newtonianInftyNorm μ u < ⊤ := Iff.rfl
/-- Every function in $N^{1,\infty}(\mathcal{P})$ is measurable. -/
theorem MemNewtonianInfty.measurable {μ : Measure P} {u : P → EReal} (hu : MemNewtonianInfty μ u) :
    Measurable u := hu.1
/-- Every function in $N^{1,\infty}(\mathcal{P})$ has finite Newtonian norm. -/
theorem MemNewtonianInfty.newtonianInftyNorm_lt_top {μ : Measure P} {u : P → EReal}
    (hu : MemNewtonianInfty μ u) : newtonianInftyNorm μ u < ⊤ := hu.2
/-- Every function in $N^{1,\infty}(\mathcal{P})$ belongs to $L^\infty(\mathcal{P})$. -/
theorem MemNewtonianInfty.memLinfty {μ : Measure P} {u : P → EReal} (hu : MemNewtonianInfty μ u) :
    MemLinfty μ u := ⟨hu.1, (linftyENorm_le_newtonianInftyNorm μ u).trans_lt hu.2⟩
/-- Explicit upper-gradient witness characterization of $N^{1,\infty}(\mathcal{P})$. -/
theorem memNewtonianInfty_iff_exists_isUpperGradient {μ : Measure P} {u : P → EReal} :
    MemNewtonianInfty μ u ↔
      Measurable u ∧ linftyENorm μ u < ⊤ ∧ ∃ g, IsUpperGradient u g ∧ essSup g μ < ⊤ := by
  simp only [memNewtonianInfty_iff, newtonianInftyNorm_def, ENNReal.add_lt_top, iInf_lt_top,
    exists_prop]
/-- Every finite real constant function belongs to $N^{1,\infty}(\mathcal{P})$. -/
theorem memNewtonianInfty_const (μ : Measure P) (c : ℝ) :
    MemNewtonianInfty μ (fun _ ↦ (c : EReal)) :=
  ⟨measurable_const, (newtonianInftyNorm_const_le μ c).trans_lt ENNReal.ofReal_lt_top⟩
/-- The zero function belongs to $N^{1,\infty}(\mathcal{P})$. -/
theorem memNewtonianInfty_zero (μ : Measure P) : MemNewtonianInfty μ 0 :=
  memNewtonianInfty_const μ 0

/-- Sobolev $C_\infty$-capacity $C_\infty(E) = \inf \{\|u\|_{N^{1,\infty}(\mathcal{P})} :
u \in N^{1,\infty}(\mathcal{P}),\, u \ge 1 \text{ on } E\}$. -/
noncomputable def sobolevInftyCapacity (μ : Measure P) (E : Set P) : ℝ≥0∞ :=
  ⨅ (u : P → EReal) (_ : MemNewtonianInfty μ u) (_ : ∀ x ∈ E, (1 : EReal) ≤ u x),
    newtonianInftyNorm μ u
lemma sobolevInftyCapacity_def (μ : Measure P) (E : Set P) : sobolevInftyCapacity μ E =
    ⨅ (u : P → EReal) (_ : MemNewtonianInfty μ u) (_ : ∀ x ∈ E, (1 : EReal) ≤ u x),
      newtonianInftyNorm μ u := rfl
/-- Dropping the finiteness condition $\|u\|_{N^{1,\infty}(\mathcal{P})} < \infty$ in the
definition of `Papers.arxiv_2605_22674.sobolevInftyCapacity` yields the same infimum over all
$\mu$-measurable functions $u \ge 1$ on $E$. -/
theorem sobolevInftyCapacity_eq_iInf_measurable (μ : Measure P) (E : Set P) :
    sobolevInftyCapacity μ E =
      ⨅ (u : P → EReal) (_ : Measurable u) (_ : ∀ x ∈ E, (1 : EReal) ≤ u x),
        newtonianInftyNorm μ u := by
  refine le_antisymm (le_iInf₂ fun u hum ↦ le_iInf fun hE ↦ ?_)
    (le_iInf₂ fun u hu ↦ le_iInf fun hE ↦ iInf₂_le_of_le u hu.1 (iInf_le _ hE))
  by_cases hlt : newtonianInftyNorm μ u < ⊤
  · exact iInf₂_le_of_le u ⟨hum, hlt⟩ (iInf_le _ hE)
  · rw [not_lt, top_le_iff] at hlt; exact hlt ▸ le_top
/-- Upper bound on `Papers.arxiv_2605_22674.sobolevInftyCapacity` from a competitor in
$N^{1,\infty}(\mathcal{P})$. -/
theorem sobolevInftyCapacity_le_of_memNewtonianInfty {μ : Measure P} {E : Set P} {u : P → EReal}
    (hu : MemNewtonianInfty μ u) (hE : ∀ x ∈ E, (1 : EReal) ≤ u x) :
    sobolevInftyCapacity μ E ≤ newtonianInftyNorm μ u := iInf₂_le_of_le u hu (iInf_le _ hE)
/-- Lower-bound characterization for `Papers.arxiv_2605_22674.sobolevInftyCapacity`. -/
theorem le_sobolevInftyCapacity_iff {μ : Measure P} {E : Set P} {c : ℝ≥0∞} :
    c ≤ sobolevInftyCapacity μ E ↔
      ∀ u, MemNewtonianInfty μ u → (∀ x ∈ E, (1 : EReal) ≤ u x) → c ≤ newtonianInftyNorm μ u := by
  simp [sobolevInftyCapacity_def]
/-- The $C_\infty$-capacity of the empty set is $0$. -/
@[simp] theorem sobolevInftyCapacity_empty (μ : Measure P) : sobolevInftyCapacity μ ∅ = 0 :=
  nonpos_iff_eq_zero.mp <| (sobolevInftyCapacity_le_of_memNewtonianInfty
    (memNewtonianInfty_zero μ) (by simp)).trans_eq (newtonianInftyNorm_zero μ)
/-- Inclusion monotonicity of `Papers.arxiv_2605_22674.sobolevInftyCapacity`. -/
@[gcongr] theorem sobolevInftyCapacity_mono (μ : Measure P) {E₁ E₂ : Set P} (h : E₁ ⊆ E₂) :
    sobolevInftyCapacity μ E₁ ≤ sobolevInftyCapacity μ E₂ :=
  le_sobolevInftyCapacity_iff.mpr fun _ hu hE₂ ↦
    sobolevInftyCapacity_le_of_memNewtonianInfty hu fun x hx ↦ hE₂ x (h hx)
/-- The $C_\infty$-capacity of every subset $E \subseteq P$ is at most $1$. -/
theorem sobolevInftyCapacity_le_one (μ : Measure P) (E : Set P) : sobolevInftyCapacity μ E ≤ 1 := by
  calc sobolevInftyCapacity μ E
    _ ≤ newtonianInftyNorm μ (fun _ ↦ (1 : EReal)) :=
      sobolevInftyCapacity_le_of_memNewtonianInfty (memNewtonianInfty_const μ 1) fun _ _ ↦ le_rfl
    _ ≤ ENNReal.ofReal |(1 : ℝ)| := newtonianInftyNorm_const_le μ 1
    _ = 1 := by simp

private lemma one_le_abs_of_one_le {a : EReal} (ha : (1 : EReal) ≤ a) : (1 : ℝ≥0∞) ≤ a.abs := by
  induction a with
  | bot => exact absurd ha (not_le_of_gt (EReal.bot_lt_coe 1))
  | coe r =>
    rw [EReal.abs_def, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((EReal.coe_le_coe_iff.mp ha).trans (le_abs_self r))
  | top => simp

/-- If $\mu(E) > 0$, then $C_\infty(E) = 1$. -/
theorem sobolevInftyCapacity_eq_one_of_measure_pos (μ : Measure P) {E : Set P} (hE : 0 < μ E) :
    sobolevInftyCapacity μ E = 1 := by
  refine le_antisymm (sobolevInftyCapacity_le_one μ E)
    (le_sobolevInftyCapacity_iff.mpr fun u _ huE ↦ ?_)
  refine le_trans ?_ (linftyENorm_le_newtonianInftyNorm μ u)
  by_contra! hlt
  have hsub : E ⊆ {x | linftyENorm μ u < (u x).abs} := fun x hx ↦
    hlt.trans_le (one_le_abs_of_one_le (huE x hx))
  exact hE.ne' (measure_mono_null hsub (meas_essSup_lt (f := fun x ↦ (u x).abs)))
/-- Every nonempty open set $G \subseteq P$ has $C_\infty$-capacity equal to $1$ whenever $\mu$ is
positive on nonempty open sets (`[μ.IsOpenPosMeasure]`). -/
theorem sobolevInftyCapacity_eq_one_of_isOpen_nonempty (μ : Measure P) [μ.IsOpenPosMeasure]
    {G : Set P} (hG : IsOpen G) (hne : G.Nonempty) : sobolevInftyCapacity μ G = 1 :=
  sobolevInftyCapacity_eq_one_of_measure_pos μ (hG.measure_pos μ hne)
/-- On a nonempty space with `[μ.IsOpenPosMeasure]`, the whole space has $C_\infty$-capacity $1$. -/
@[simp] theorem sobolevInftyCapacity_univ [Nonempty P] (μ : Measure P) [μ.IsOpenPosMeasure] :
    sobolevInftyCapacity μ Set.univ = 1 :=
  sobolevInftyCapacity_eq_one_of_isOpen_nonempty μ isOpen_univ Set.univ_nonempty

/-- Property (B): the Sobolev capacity $C_\infty$ is an outer capacity if
$C_\infty(E) = \inf \{C_\infty(G) : G \text{ open},\, E \subseteq G\}$ for every set
$E \subseteq P$. -/
def IsOuterInftyCapacity (μ : Measure P) : Prop :=
  ∀ E : Set P, sobolevInftyCapacity μ E =
    ⨅ (G : Set P) (_ : IsOpen G) (_ : E ⊆ G), sobolevInftyCapacity μ G
lemma isOuterInftyCapacity_def (μ : Measure P) : IsOuterInftyCapacity μ =
    ∀ E : Set P, sobolevInftyCapacity μ E =
      ⨅ (G : Set P) (_ : IsOpen G) (_ : E ⊆ G), sobolevInftyCapacity μ G := rfl
@[simp, grind =] lemma isOuterInftyCapacity_iff {μ : Measure P} :
    IsOuterInftyCapacity μ ↔ ∀ E : Set P, sobolevInftyCapacity μ E =
      ⨅ (G : Set P) (_ : IsOpen G) (_ : E ⊆ G), sobolevInftyCapacity μ G := Iff.rfl
/-- By monotonicity, $C_\infty(E)$ never exceeds $\inf_{G \supseteq E \text{ open}} C_\infty(G)$. -/
theorem sobolevInftyCapacity_le_iInf_isOpen (μ : Measure P) (E : Set P) :
    sobolevInftyCapacity μ E ≤
      ⨅ (G : Set P) (_ : IsOpen G) (_ : E ⊆ G), sobolevInftyCapacity μ G :=
  le_iInf₂ fun _ _ ↦ le_iInf fun hEG ↦ sobolevInftyCapacity_mono μ hEG

/-! ### Quasicontinuity, properties (A)/(F)/(G), and almost no curves -/

/-- A function $u : P \to \mathrm{EReal}$ is weakly quasicontinuous if for every $\varepsilon > 0$
there exists a set $E \subseteq P$ with $C_\infty(E) < \varepsilon$ such that $u|_{P \setminus E}$
is continuous. -/
def IsWeaklyQuasicontinuous (μ : Measure P) (u : P → EReal) : Prop :=
  ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ E : Set P,
    sobolevInftyCapacity μ E < ENNReal.ofReal ε ∧ Continuous (Eᶜ.domRestrict u)
lemma isWeaklyQuasicontinuous_def (μ : Measure P) (u : P → EReal) : IsWeaklyQuasicontinuous μ u =
    ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ E : Set P,
      sobolevInftyCapacity μ E < ENNReal.ofReal ε ∧ Continuous (Eᶜ.domRestrict u) := rfl
@[simp, grind =] lemma isWeaklyQuasicontinuous_iff {μ : Measure P} {u : P → EReal} :
    IsWeaklyQuasicontinuous μ u ↔ ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ E : Set P,
      sobolevInftyCapacity μ E < ENNReal.ofReal ε ∧ Continuous (Eᶜ.domRestrict u) := Iff.rfl
/-- Equivalence of `Papers.arxiv_2605_22674.IsWeaklyQuasicontinuous` with `ContinuousOn u Eᶜ`. -/
theorem isWeaklyQuasicontinuous_iff_continuousOn {μ : Measure P} {u : P → EReal} :
    IsWeaklyQuasicontinuous μ u ↔ ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ E : Set P,
      sobolevInftyCapacity μ E < ENNReal.ofReal ε ∧ ContinuousOn u Eᶜ := by
  simp only [isWeaklyQuasicontinuous_iff, ← continuousOn_iff_continuous_domRestrict]
/-- Equivalence of `Papers.arxiv_2605_22674.IsWeaklyQuasicontinuous` with
$\varepsilon \in (0, \infty]$ in `ℝ≥0∞`. -/
theorem isWeaklyQuasicontinuous_iff_ennreal {μ : Measure P} {u : P → EReal} :
    IsWeaklyQuasicontinuous μ u ↔ ∀ ⦃ε : ℝ≥0∞⦄, 0 < ε → ∃ E : Set P,
      sobolevInftyCapacity μ E < ε ∧ Continuous (Eᶜ.domRestrict u) := by
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ h (ENNReal.ofReal_pos.mpr hε)⟩
  let δ : ℝ≥0∞ := min ε 1
  have hδ_ne : δ ≠ ⊤ := ((min_le_right ε 1).trans_lt ENNReal.one_lt_top).ne
  obtain ⟨E, hE_cap, hE_cont⟩ := h (ENNReal.toReal_pos (lt_min hε zero_lt_one).ne' hδ_ne)
  rw [ENNReal.ofReal_toReal hδ_ne] at hE_cap
  exact ⟨E, hE_cap.trans_le (min_le_left ε 1), hE_cont⟩

/-- A function $u : P \to \mathrm{EReal}$ is quasicontinuous if for every $\varepsilon > 0$ there
exists an open set $E \subseteq P$ with $C_\infty(E) < \varepsilon$ such that $u|_{P \setminus E}$
is continuous. -/
def IsQuasicontinuous (μ : Measure P) (u : P → EReal) : Prop :=
  ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ E : Set P,
    IsOpen E ∧ sobolevInftyCapacity μ E < ENNReal.ofReal ε ∧ Continuous (Eᶜ.domRestrict u)
lemma isQuasicontinuous_def (μ : Measure P) (u : P → EReal) : IsQuasicontinuous μ u =
    ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ E : Set P,
      IsOpen E ∧ sobolevInftyCapacity μ E < ENNReal.ofReal ε ∧ Continuous (Eᶜ.domRestrict u) := rfl
@[simp, grind =] lemma isQuasicontinuous_iff {μ : Measure P} {u : P → EReal} :
    IsQuasicontinuous μ u ↔ ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ E : Set P,
      IsOpen E ∧ sobolevInftyCapacity μ E < ENNReal.ofReal ε ∧ Continuous (Eᶜ.domRestrict u) :=
  Iff.rfl
/-- Equivalence of `Papers.arxiv_2605_22674.IsQuasicontinuous` with `ContinuousOn u Eᶜ`. -/
theorem isQuasicontinuous_iff_continuousOn {μ : Measure P} {u : P → EReal} :
    IsQuasicontinuous μ u ↔ ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ E : Set P,
      IsOpen E ∧ sobolevInftyCapacity μ E < ENNReal.ofReal ε ∧ ContinuousOn u Eᶜ := by
  simp only [isQuasicontinuous_iff, ← continuousOn_iff_continuous_domRestrict]
/-- Equivalence of `Papers.arxiv_2605_22674.IsQuasicontinuous` with $\varepsilon \in (0, \infty]$
in `ℝ≥0∞`. -/
theorem isQuasicontinuous_iff_ennreal {μ : Measure P} {u : P → EReal} :
    IsQuasicontinuous μ u ↔ ∀ ⦃ε : ℝ≥0∞⦄, 0 < ε → ∃ E : Set P,
      IsOpen E ∧ sobolevInftyCapacity μ E < ε ∧ Continuous (Eᶜ.domRestrict u) := by
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ h (ENNReal.ofReal_pos.mpr hε)⟩
  let δ : ℝ≥0∞ := min ε 1
  have hδ_ne : δ ≠ ⊤ := ((min_le_right ε 1).trans_lt ENNReal.one_lt_top).ne
  obtain ⟨E, hE_open, hE_cap, hE_cont⟩ := h (ENNReal.toReal_pos (lt_min hε zero_lt_one).ne' hδ_ne)
  rw [ENNReal.ofReal_toReal hδ_ne] at hE_cap
  exact ⟨E, hE_open, hE_cap.trans_le (min_le_left ε 1), hE_cont⟩
/-- Every continuous function $u : P \to \mathrm{EReal}$ is quasicontinuous. -/
theorem Continuous.isQuasicontinuous (μ : Measure P) {u : P → EReal} (hu : Continuous u) :
    IsQuasicontinuous μ u :=
  fun _ hε ↦ ⟨∅, isOpen_empty, by simp [hε], hu.comp continuous_subtype_val⟩
/-- Every quasicontinuous function is weakly quasicontinuous. -/
theorem IsQuasicontinuous.isWeaklyQuasicontinuous {μ : Measure P} {u : P → EReal}
    (hu : IsQuasicontinuous μ u) : IsWeaklyQuasicontinuous μ u :=
  fun _ hε ↦ let ⟨E, _, hcap, hcont⟩ := hu hε; ⟨E, hcap, hcont⟩

/-- Property (A): every function $u \in N^{1,\infty}(\mathcal{P})$ is quasicontinuous. -/
def AllNewtonianQuasicontinuous (μ : Measure P) : Prop :=
  ∀ ⦃u : P → EReal⦄, MemNewtonianInfty μ u → IsQuasicontinuous μ u
lemma allNewtonianQuasicontinuous_def (μ : Measure P) : AllNewtonianQuasicontinuous μ =
    ∀ ⦃u : P → EReal⦄, MemNewtonianInfty μ u → IsQuasicontinuous μ u := rfl
@[simp, grind =] lemma allNewtonianQuasicontinuous_iff {μ : Measure P} :
    AllNewtonianQuasicontinuous μ ↔
      ∀ ⦃u : P → EReal⦄, MemNewtonianInfty μ u → IsQuasicontinuous μ u := Iff.rfl
/-- Property (F): every function $u \in N^{1,\infty}(\mathcal{P})$ has a quasicontinuous
representative $v$ satisfying $C_\infty(\{x : v(x) \ne u(x)\}) = 0$. -/
def AllNewtonianHaveQuasicontinuousRepr (μ : Measure P) : Prop :=
  ∀ ⦃u : P → EReal⦄, MemNewtonianInfty μ u →
    ∃ v : P → EReal, IsQuasicontinuous μ v ∧ sobolevInftyCapacity μ {x | v x ≠ u x} = 0
lemma allNewtonianHaveQuasicontinuousRepr_def (μ : Measure P) :
    AllNewtonianHaveQuasicontinuousRepr μ = ∀ ⦃u : P → EReal⦄, MemNewtonianInfty μ u →
      ∃ v : P → EReal, IsQuasicontinuous μ v ∧ sobolevInftyCapacity μ {x | v x ≠ u x} = 0 := rfl
@[simp, grind =] lemma allNewtonianHaveQuasicontinuousRepr_iff {μ : Measure P} :
    AllNewtonianHaveQuasicontinuousRepr μ ↔ ∀ ⦃u : P → EReal⦄, MemNewtonianInfty μ u →
      ∃ v : P → EReal, IsQuasicontinuous μ v ∧ sobolevInftyCapacity μ {x | v x ≠ u x} = 0 := Iff.rfl
/-- Property (G): every function $u \in N^{1,\infty}(\mathcal{P})$ is weakly quasicontinuous. -/
def AllNewtonianWeaklyQuasicontinuous (μ : Measure P) : Prop :=
  ∀ ⦃u : P → EReal⦄, MemNewtonianInfty μ u → IsWeaklyQuasicontinuous μ u
lemma allNewtonianWeaklyQuasicontinuous_def (μ : Measure P) : AllNewtonianWeaklyQuasicontinuous μ =
    ∀ ⦃u : P → EReal⦄, MemNewtonianInfty μ u → IsWeaklyQuasicontinuous μ u := rfl
@[simp, grind =] lemma allNewtonianWeaklyQuasicontinuous_iff {μ : Measure P} :
    AllNewtonianWeaklyQuasicontinuous μ ↔
      ∀ ⦃u : P → EReal⦄, MemNewtonianInfty μ u → IsWeaklyQuasicontinuous μ u := Iff.rfl

/-- A metric measure space has $L^\infty$-almost no nonconstant rectifiable curves if there exists a
Borel function $\rho : P \to [0, \infty]$ with $\|\rho\|_{L^\infty(\mathcal{P})} < \infty$ such that
$\int_\gamma \rho \, ds = \infty$ for every nonconstant rectifiable curve $\gamma$. -/
def HasAlmostNoRectifiableCurvesInfty (μ : Measure P) : Prop :=
  ∃ ρ : P → ℝ≥0∞, @Measurable P ℝ≥0∞ (borel P) _ ρ ∧ essSup ρ μ < ⊤ ∧
    ∀ ⦃γ : ℝ → P⦄, IsNonconstRectifiableCurve γ → curveELIntegral ρ γ = ⊤
lemma hasAlmostNoRectifiableCurvesInfty_def (μ : Measure P) : HasAlmostNoRectifiableCurvesInfty μ =
    (∃ ρ : P → ℝ≥0∞, @Measurable P ℝ≥0∞ (borel P) _ ρ ∧ essSup ρ μ < ⊤ ∧
      ∀ ⦃γ : ℝ → P⦄, IsNonconstRectifiableCurve γ → curveELIntegral ρ γ = ⊤) := rfl
@[simp, grind =] lemma hasAlmostNoRectifiableCurvesInfty_iff {μ : Measure P} :
    HasAlmostNoRectifiableCurvesInfty μ ↔
      ∃ ρ : P → ℝ≥0∞, @Measurable P ℝ≥0∞ (borel P) _ ρ ∧ essSup ρ μ < ⊤ ∧
        ∀ ⦃γ : ℝ → P⦄, IsNonconstRectifiableCurve γ → curveELIntegral ρ γ = ⊤ := Iff.rfl
/-- Every countable metric measure space has $L^\infty$-almost no nonconstant rectifiable curves
(witnessed by $\rho \equiv 0$). -/
theorem hasAlmostNoRectifiableCurvesInfty_of_countable [Countable P] (μ : Measure P) :
    HasAlmostNoRectifiableCurvesInfty μ :=
  ⟨0, @measurable_const ℝ≥0∞ P _ (borel P) 0,
    (ENNReal.essSup_eq_zero_iff.mpr EventuallyEq.rfl).trans_lt ENNReal.zero_lt_top,
    fun γ hγ ↦ (not_isNonconstRectifiableCurve_of_countable γ hγ).elim⟩

/-- When $P$ has $L^\infty$-almost no nonconstant rectifiable curves, the Newtonian norm of every
function $u : P \to \mathrm{EReal}$ coincides with its $L^\infty$ norm. -/
theorem HasAlmostNoRectifiableCurvesInfty.newtonianInftyNorm_eq {μ : Measure P}
    (h : HasAlmostNoRectifiableCurvesInfty μ) (u : P → EReal) :
    newtonianInftyNorm μ u = linftyENorm μ u := by
  obtain ⟨ρ, hρm, hρ_lt, hρ_top⟩ := h
  suffices hinf : (⨅ (g : P → ℝ≥0∞) (_ : IsUpperGradient u g), essSup g μ) = 0 by
    rw [newtonianInftyNorm_def, hinf, add_zero]
  refine nonpos_iff_eq_zero.mp (le_of_forall_gt_imp_ge_of_dense fun ε hε ↦ ?_)
  rcases eq_or_ne ε ⊤ with rfl | hε_ne; · exact le_top
  have hε_real : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_ne
  let M : ℝ := (essSup ρ μ).toReal
  have hM_nonneg : 0 ≤ M := ENNReal.toReal_nonneg
  let c : ℝ≥0 := ⟨ε.toReal / (M + 1), by positivity⟩
  have hc_pos : (0 : ℝ≥0∞) < c := by exact_mod_cast (div_pos hε_real (by positivity) : (0 : ℝ) < c)
  have hg : IsUpperGradient u (fun x ↦ (c : ℝ≥0∞) * ρ x) :=
    ⟨hρm.const_mul (c : ℝ≥0∞), fun γ hγ ↦ by
      rw [curveELIntegral_const_mul ENNReal.coe_ne_top, hρ_top hγ, ENNReal.mul_top hc_pos.ne']
      exact le_top⟩
  refine (iInf₂_le (fun x ↦ (c : ℝ≥0∞) * ρ x) hg).trans ?_
  have hcoe : (c : ℝ≥0∞) = ENNReal.ofReal (ε.toReal / (M + 1)) :=
    (ENNReal.ofReal_eq_coe_nnreal (by positivity)).symm
  rw [ENNReal.essSup_const_mul, ← ENNReal.ofReal_toReal hρ_lt.ne, hcoe,
    ← ENNReal.ofReal_mul (by positivity)]
  refine (ENNReal.ofReal_le_ofReal ?_).trans_eq (ENNReal.ofReal_toReal hε_ne)
  have hle1 : M / (M + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  calc ε.toReal / (M + 1) * M
    _ = ε.toReal * (M / (M + 1)) := by ring
    _ ≤ ε.toReal * 1 := mul_le_mul_of_nonneg_left hle1 hε_real.le
    _ = ε.toReal := mul_one _
/-- When $P$ has $L^\infty$-almost no nonconstant rectifiable curves, membership in
$N^{1,\infty}(\mathcal{P})$ coincides with membership in $L^\infty(\mathcal{P})$. -/
theorem HasAlmostNoRectifiableCurvesInfty.memNewtonianInfty_iff {μ : Measure P}
    (h : HasAlmostNoRectifiableCurvesInfty μ) {u : P → EReal} :
    MemNewtonianInfty μ u ↔ MemLinfty μ u := by
  rw [memNewtonianInfty_def, memLinfty_def, h.newtonianInftyNorm_eq]

end NewtonianAndCapacity

section VitaliCaratheodory
variable {P : Type*} [TopologicalSpace P] [MeasurableSpace P]

/-- Vitali--Carathéodory property for $L^\infty(\mathcal{P})$: for every $\mu$-measurable function
$u : P \to \mathrm{EReal}$, $\|u\|_{L^\infty(\mathcal{P})}$ equals the infimum of
$\|v\|_{L^\infty(\mathcal{P})}$ over all lower semicontinuous functions $v : P \to \mathrm{EReal}$
satisfying $|u| \le v$ everywhere on $P$. -/
def HasVitaliCaratheodoryInfty (μ : Measure P) : Prop :=
  ∀ ⦃u : P → EReal⦄, Measurable u → linftyENorm μ u =
    ⨅ (v : P → EReal) (_ : LowerSemicontinuous v) (_ : ∀ x, ((u x).abs : EReal) ≤ v x),
      linftyENorm μ v
lemma hasVitaliCaratheodoryInfty_def (μ : Measure P) : HasVitaliCaratheodoryInfty μ =
    ∀ ⦃u : P → EReal⦄, Measurable u → linftyENorm μ u =
      ⨅ (v : P → EReal) (_ : LowerSemicontinuous v) (_ : ∀ x, ((u x).abs : EReal) ≤ v x),
        linftyENorm μ v := rfl
@[simp, grind =] lemma hasVitaliCaratheodoryInfty_iff {μ : Measure P} :
    HasVitaliCaratheodoryInfty μ ↔ ∀ ⦃u : P → EReal⦄, Measurable u → linftyENorm μ u =
      ⨅ (v : P → EReal) (_ : LowerSemicontinuous v) (_ : ∀ x, ((u x).abs : EReal) ≤ v x),
        linftyENorm μ v := Iff.rfl

private lemma abs_le_abs_of_coe_abs_le {a b : EReal} (h : (a.abs : EReal) ≤ b) :
    a.abs ≤ b.abs := by
  have h0 : (0 : EReal) ≤ b := (EReal.coe_ennreal_nonneg a.abs).trans h
  induction b with
  | bot => exact absurd h0 (not_le_of_gt EReal.bot_lt_zero)
  | coe y =>
    have hy0 : 0 ≤ y := EReal.coe_nonneg.mp h0
    have h' := h
    cases ha : a.abs with
    | top => rw [ha] at h'; exact absurd h' (not_le_of_gt (EReal.coe_lt_top y))
    | coe x =>
      rw [ha] at h'; rw [EReal.abs_def, abs_of_nonneg hy0, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (EReal.coe_le_coe_iff.mp h')
  | top => simp

/-- Every pointwise majorant $v \ge |u|$ has $\|u\|_{L^\infty(\mathcal{P})} \le
\|v\|_{L^\infty(\mathcal{P})}$. -/
theorem linftyENorm_le_iInf_lowerSemicontinuous (μ : Measure P) (u : P → EReal) :
    linftyENorm μ u ≤
      ⨅ (v : P → EReal) (_ : LowerSemicontinuous v) (_ : ∀ x, ((u x).abs : EReal) ≤ v x),
        linftyENorm μ v :=
  le_iInf₂ fun _ _ ↦ le_iInf fun huv ↦
    essSup_mono_ae (Eventually.of_forall fun x ↦ abs_le_abs_of_coe_abs_le (huv x))
/-- Restricting `Papers.arxiv_2605_22674.HasVitaliCaratheodoryInfty` from all measurable functions
to functions in $L^\infty(\mathcal{P})$ yields an equivalent condition. -/
theorem hasVitaliCaratheodoryInfty_iff_memLinfty {μ : Measure P} :
    HasVitaliCaratheodoryInfty μ ↔ ∀ ⦃u : P → EReal⦄, MemLinfty μ u → linftyENorm μ u =
      ⨅ (v : P → EReal) (_ : LowerSemicontinuous v) (_ : ∀ x, ((u x).abs : EReal) ≤ v x),
        linftyENorm μ v := by
  refine ⟨fun h u hu ↦ h hu.1, fun h u hum ↦ ?_⟩
  by_cases hlt : linftyENorm μ u < ⊤
  · exact h ⟨hum, hlt⟩
  · have hge := linftyENorm_le_iInf_lowerSemicontinuous μ u
    rw [not_lt, top_le_iff] at hlt; rw [hlt] at hge ⊢; exact le_antisymm hge le_top

end VitaliCaratheodory

/-! ### Local connectedness in metric spaces -/

section LocallyConnectedMetric

/-- A metric space $P$ is locally connected at $x \in P$ if every open ball $B(x, r)$ ($r > 0$)
contains a (not necessarily open) connected neighborhood $G$ of $x$. -/
def IsLocallyConnectedAt {P : Type*} [MetricSpace P] (x : P) : Prop :=
  ∀ ⦃r : ℝ⦄, 0 < r → ∃ G ∈ 𝓝 x, G ⊆ Metric.ball x r ∧ IsConnected G
lemma isLocallyConnectedAt_def {P : Type*} [MetricSpace P] (x : P) : IsLocallyConnectedAt x =
    ∀ ⦃r : ℝ⦄, 0 < r → ∃ G ∈ 𝓝 x, G ⊆ Metric.ball x r ∧ IsConnected G := rfl
@[simp, grind =] lemma isLocallyConnectedAt_iff {P : Type*} [MetricSpace P] {x : P} :
    IsLocallyConnectedAt x ↔
      ∀ ⦃r : ℝ⦄, 0 < r → ∃ G ∈ 𝓝 x, G ⊆ Metric.ball x r ∧ IsConnected G := Iff.rfl
/-- A metric space $P$ is locally connected if it is locally connected at every point $x \in P$. -/
def IsLocallyConnectedMetric (P : Type*) [MetricSpace P] : Prop := ∀ x : P, IsLocallyConnectedAt x
lemma isLocallyConnectedMetric_def (P : Type*) [MetricSpace P] :
    IsLocallyConnectedMetric P = ∀ x : P, IsLocallyConnectedAt x := rfl
lemma isLocallyConnectedMetric_iff {P : Type*} [MetricSpace P] :
    IsLocallyConnectedMetric P ↔ ∀ x : P, IsLocallyConnectedAt x := Iff.rfl
/-- Equivalence of the metric neighborhood definition
`Papers.arxiv_2605_22674.IsLocallyConnectedMetric` with Mathlib's `LocallyConnectedSpace`. -/
@[simp, grind =]
theorem isLocallyConnectedMetric_iff_locallyConnectedSpace {P : Type*} [MetricSpace P] :
    IsLocallyConnectedMetric P ↔ LocallyConnectedSpace P := by
  rw [locallyConnectedSpace_iff_connected_basis]
  refine ⟨fun h x ↦ Filter.hasBasis_self.mpr fun U hU ↦ ?_, fun h x r hr ↦ ?_⟩
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨G, hGx, hGball, hGconn⟩ := h x hr
    exact ⟨G, hGx, hGconn.isPreconnected, hGball.trans hball⟩
  · obtain ⟨G, ⟨hGx, hGpre⟩, hGball⟩ := (h x).mem_iff.mp (Metric.ball_mem_nhds x hr)
    exact ⟨G, hGx, hGball, ⟨⟨x, mem_of_mem_nhds hGx⟩, hGpre⟩⟩

end LocallyConnectedMetric

end Papers.arxiv_2605_22674
