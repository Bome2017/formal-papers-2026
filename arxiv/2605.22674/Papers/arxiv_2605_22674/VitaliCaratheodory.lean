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
public import Papers.arxiv_2605_22674.Defs

/-!
# Characterization and Consequences of the Vitali--Carathéodory Property on $L^\infty$

This module formalizes the characterization of the Vitali--Carathéodory property for
$L^\infty(\mathcal{P})$, its equivalences on spaces with $L^\infty$-almost no nonconstant
rectifiable curves, the discrete-topology criterion for density of continuous functions in
$N^{1,\infty}(\mathcal{P})$ under almost no curves, and the outer-capacity and quasicontinuity
consequences of the Vitali--Carathéodory property, following Anders Björn and Jana Björn,
*Quasicontinuity of $N^{1,\infty}$ functions and the Vitali--Carathéodory property on general
metric spaces* (`arXiv:2605.22674v1`).

## Main declarations

- `Papers.arxiv_2605_22674.hasVitaliCaratheodoryInfty_iff_forall_measure_singleton_pos`,
  `Papers.arxiv_2605_22674.HasVitaliCaratheodoryInfty.countable`,
  `Papers.arxiv_2605_22674.not_hasVitaliCaratheodoryInfty_of_connectedSpace`: characterization of
  the Vitali--Carathéodory property on $L^\infty(\mathcal{P})$ by $\mu(\{x\}) > 0$ for all
  $x \in P$, countability of $P$, and failure on nontrivial connected metric measure spaces.
- `Papers.arxiv_2605_22674.essSup_indicator_one_of_measure_pos`,
  `Papers.arxiv_2605_22674.essSup_indicator_one_eq_zero_iff`,
  `Papers.arxiv_2605_22674.essSup_indicator_one_eq_one_iff`,
  `HasAlmostNoRectifiableCurvesInfty.sobolevInftyCapacity_eq_essSup_indicator`,
  `Papers.arxiv_2605_22674.HasAlmostNoRectifiableCurvesInfty.vitaliCaratheodory_tfae`,
  `HasAlmostNoRectifiableCurvesInfty.hasVitaliCaratheodoryInfty_iff_isOuterInftyCapacity`,
  `HasAlmostNoRectifiableCurvesInfty.isOuterInftyCapacity_iff_forall_nonempty`,
  `HasAlmostNoRectifiableCurvesInfty.forall_nonempty_sobolevInftyCapacity_eq_one_iff_singleton_pos`:
  exact identity $C_\infty(E) = \|\mathbf{1}_E\|_{L^\infty(\mathcal{P})}$ and four-way equivalence
  between the Vitali--Carathéodory property, outer capacity, $C_\infty(E) = 1$ for nonempty $E$,
  and $\mu(\{x\}) > 0$ for all $x \in P$ when $P$ has $L^\infty$-almost no nonconstant rectifiable
  curves.
- `Papers.arxiv_2605_22674.IsContinuousDenseInNewtonianInfty`,
  `Papers.arxiv_2605_22674.MemNewtonianInfty.exists_continuous_real_eq_of_discreteTopology`,
  `Papers.arxiv_2605_22674.continuous_of_discreteTopology_of_memNewtonianInfty`,
  `HasAlmostNoRectifiableCurvesInfty.isContinuousDenseInNewtonianInfty_iff_discreteTopology`,
  `HasAlmostNoRectifiableCurvesInfty.isContinuousDenseInNewtonianInfty_iff_forall_isOpen_singleton`:
  density of continuous real-valued functions in $N^{1,\infty}(\mathcal{P})$ and its equivalence
  with all points of $P$ being isolated under $L^\infty$-almost no curves.
- `Papers.arxiv_2605_22674.HasVitaliCaratheodoryInfty.hasAlmostNoRectifiableCurvesInfty`,
  `Papers.arxiv_2605_22674.HasVitaliCaratheodoryInfty.sobolevInftyCapacity_eq_one_of_nonempty`,
  `Papers.arxiv_2605_22674.HasVitaliCaratheodoryInfty.isOuterInftyCapacity`,
  `Papers.arxiv_2605_22674.HasVitaliCaratheodoryInfty.isOuterInftyCapacity_of_locallyCompactSpace`,
  `Papers.arxiv_2605_22674.HasVitaliCaratheodoryInfty.isWeaklyQuasicontinuous_iff_continuous`,
  `HasVitaliCaratheodoryInfty.isWeaklyQuasicontinuous_iff_isQuasicontinuous`,
  `Papers.arxiv_2605_22674.HasVitaliCaratheodoryInfty.quasicontinuity_tfae`,
  `Papers.arxiv_2605_22674.HasVitaliCaratheodoryInfty.allNewtonianQuasicontinuous_iff_repr`,
  `HasVitaliCaratheodoryInfty.allNewtonianHaveQuasicontinuousRepr_iff_weakly`,
  `Papers.arxiv_2605_22674.hasVitaliCaratheodoryInfty_of_discreteTopology`,
  `Papers.arxiv_2605_22674.allNewtonianQuasicontinuous_of_discreteTopology`: outer-capacity property
  and equivalence of quasicontinuity properties (A), (F), and (G) under the Vitali--Carathéodory
  property, together with discrete spaces where all three hold.

## Source correspondence

- `\label{prop-VC}` (`noteLinfty.tex`, Section 1, lines 544--549; proof in Section 3, lines
  730--744) and connected-space remark (`noteLinfty.tex`, Section 1, lines 597--598):
  `Papers.arxiv_2605_22674.hasVitaliCaratheodoryInfty_iff_forall_measure_singleton_pos`,
  `Papers.arxiv_2605_22674.HasVitaliCaratheodoryInfty.countable`,
  `Papers.arxiv_2605_22674.not_hasVitaliCaratheodoryInfty_of_connectedSpace`.
- `\label{prop-VC-no-curve}` (`noteLinfty.tex`, Section 1, lines 560--576; proof in Section 3,
  lines 746--755): `Papers.arxiv_2605_22674.essSup_indicator_one_of_measure_pos`,
  `Papers.arxiv_2605_22674.essSup_indicator_one_eq_zero_iff`,
  `Papers.arxiv_2605_22674.essSup_indicator_one_eq_one_iff`,
  `HasAlmostNoRectifiableCurvesInfty.sobolevInftyCapacity_eq_essSup_indicator`,
  `Papers.arxiv_2605_22674.HasAlmostNoRectifiableCurvesInfty.vitaliCaratheodory_tfae`,
  `HasAlmostNoRectifiableCurvesInfty.hasVitaliCaratheodoryInfty_iff_isOuterInftyCapacity`,
  `HasAlmostNoRectifiableCurvesInfty.isOuterInftyCapacity_iff_forall_nonempty`,
  `HasAlmostNoRectifiableCurvesInfty.forall_nonempty_sobolevInftyCapacity_eq_one_iff_singleton_pos`.
- Density of continuous functions in $N^{1,\infty}(\mathcal{P})$ under $L^\infty$-almost no curves
  (`noteLinfty.tex`, Section 1, lines 581--585):
  `Papers.arxiv_2605_22674.IsContinuousDenseInNewtonianInfty`,
  `Papers.arxiv_2605_22674.MemNewtonianInfty.exists_continuous_real_eq_of_discreteTopology`,
  `Papers.arxiv_2605_22674.continuous_of_discreteTopology_of_memNewtonianInfty`,
  `HasAlmostNoRectifiableCurvesInfty.isContinuousDenseInNewtonianInfty_iff_discreteTopology`,
  `HasAlmostNoRectifiableCurvesInfty.isContinuousDenseInNewtonianInfty_iff_forall_isOpen_singleton`.
- `\label{thm-VC-new-intro}` (`noteLinfty.tex`, Section 1, lines 505--511) and deterministic part
  of `\label{thm-main}` (`noteLinfty.tex`, Section 1, lines 518--527; proof in Section 3, lines
  757--775): `Papers.arxiv_2605_22674.HasVitaliCaratheodoryInfty.hasAlmostNoRectifiableCurvesInfty`,
  `Papers.arxiv_2605_22674.HasVitaliCaratheodoryInfty.sobolevInftyCapacity_eq_one_of_nonempty`,
  `Papers.arxiv_2605_22674.HasVitaliCaratheodoryInfty.isOuterInftyCapacity`,
  `Papers.arxiv_2605_22674.HasVitaliCaratheodoryInfty.isOuterInftyCapacity_of_locallyCompactSpace`,
  `Papers.arxiv_2605_22674.HasVitaliCaratheodoryInfty.isWeaklyQuasicontinuous_iff_continuous`,
  `HasVitaliCaratheodoryInfty.isWeaklyQuasicontinuous_iff_isQuasicontinuous`,
  `Papers.arxiv_2605_22674.HasVitaliCaratheodoryInfty.quasicontinuity_tfae`,
  `Papers.arxiv_2605_22674.HasVitaliCaratheodoryInfty.allNewtonianQuasicontinuous_iff_repr`,
  `HasVitaliCaratheodoryInfty.allNewtonianHaveQuasicontinuousRepr_iff_weakly`,
  `Papers.arxiv_2605_22674.hasVitaliCaratheodoryInfty_of_discreteTopology`,
  `Papers.arxiv_2605_22674.allNewtonianQuasicontinuous_of_discreteTopology`.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2605_22674

/-! ### Essential supremum of $\{0, 1\}$-indicators -/

section IndicatorEssSup
variable {P : Type*} [MeasurableSpace P]

/-- For any set $E$ of strictly positive measure, the essential supremum of $\mathbf{1}_E$ equals
$1$. -/
theorem essSup_indicator_one_of_measure_pos (μ : Measure P) {E : Set P} (hE : 0 < μ E) :
    essSup (E.indicator (1 : P → ℝ≥0∞)) μ = 1 := by
  refine le_antisymm
    (essSup_le_of_ae_le 1 (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ E <;> simp [hx])) ?_
  by_contra! hlt
  have hsub : E ⊆ {x | essSup (E.indicator (1 : P → ℝ≥0∞)) μ < E.indicator (1 : P → ℝ≥0∞) x} :=
    fun x hx ↦ by simpa [hx] using hlt
  exact hE.ne' (measure_mono_null hsub (meas_essSup_lt (f := E.indicator (1 : P → ℝ≥0∞))))

/-- The essential supremum of $\mathbf{1}_E$ vanishes if and only if $\mu(E) = 0$. -/
theorem essSup_indicator_one_eq_zero_iff {μ : Measure P} {E : Set P} :
    essSup (E.indicator (1 : P → ℝ≥0∞)) μ = 0 ↔ μ E = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hE ↦ essSup_indicator_of_measure_zero μ hE _⟩
  by_contra hne
  have h1 := essSup_indicator_one_of_measure_pos μ (pos_iff_ne_zero.mpr hne)
  exact one_ne_zero (h1.symm.trans h0)

/-- The essential supremum of $\mathbf{1}_E$ equals $1$ if and only if $\mu(E) > 0$. -/
theorem essSup_indicator_one_eq_one_iff {μ : Measure P} {E : Set P} :
    essSup (E.indicator (1 : P → ℝ≥0∞)) μ = 1 ↔ 0 < μ E := by
  refine ⟨fun h1 ↦ pos_iff_ne_zero.mpr fun hE ↦ ?_, essSup_indicator_one_of_measure_pos μ⟩
  have h0 := essSup_indicator_of_measure_zero μ hE (1 : P → ℝ≥0∞)
  exact one_ne_zero (h1.symm.trans h0)

end IndicatorEssSup

/-! ### Characterization of the Vitali--Carathéodory property for $L^\infty(\mathcal{P})$ -/

section VitaliCaratheodoryCharacterization

private lemma ofReal_le_ereal_abs_of_coe_le {r : ℝ} {a : EReal}
    (ha : (r : EReal) ≤ a) : ENNReal.ofReal r ≤ a.abs := by
  induction a with
  | bot => exact absurd ha (not_le_of_gt (EReal.bot_lt_coe r))
  | coe y =>
    rw [EReal.abs_def]
    exact ENNReal.ofReal_le_ofReal ((EReal.coe_le_coe_iff.mp ha).trans (le_abs_self y))
  | top => simp

private lemma ereal_abs_one : (1 : EReal).abs = 1 := by
  rw [← EReal.coe_one, EReal.abs_def]; simp

private lemma ereal_abs_coe_ennreal (c : ℝ≥0∞) : (c : EReal).abs = c := by
  cases c with
  | top => simp
  | coe r =>
    change ((r : ℝ) : EReal).abs = (r : ℝ≥0∞)
    rw [EReal.abs_def, abs_of_nonneg r.coe_nonneg, ENNReal.ofReal_coe_nnreal]

private lemma abs_le_linftyENorm_of_measure_singleton_pos {P : Type*} [MeasurableSpace P]
    {μ : Measure P} {x : P} (hx : 0 < μ {x}) (u : P → EReal) :
    (u x).abs ≤ linftyENorm μ u := by
  by_contra! hlt
  have hsub : ({x} : Set P) ⊆ {y | linftyENorm μ u < (u y).abs} :=
    singleton_subset_iff.mpr hlt
  exact hx.ne' (measure_mono_null hsub (meas_essSup_lt (f := fun y ↦ (u y).abs)))

/-- On a metric space with Borel-measurable open sets and a measure $\mu$ positive on nonempty open
sets, $L^\infty(\mathcal{P})$ has the Vitali--Carathéodory property if and only if
$\mu(\{x\}) > 0$ for every $x \in P$. -/
theorem hasVitaliCaratheodoryInfty_iff_forall_measure_singleton_pos {P : Type*} [MetricSpace P]
    [MeasurableSpace P] [OpensMeasurableSpace P] {μ : Measure P} [μ.IsOpenPosMeasure] :
    HasVitaliCaratheodoryInfty μ ↔ ∀ x : P, 0 < μ {x} := by
  refine ⟨fun hvc x ↦ ?_, fun hpos u _ ↦ ?_⟩
  · by_contra hnot_pos
    have hx0 : μ {x} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnot_pos)
    let u : P → EReal := ({x} : Set P).indicator (fun _ ↦ (1 : EReal))
    have hum : Measurable u := measurable_const.indicator isClosed_singleton.measurableSet
    have habs : (fun y ↦ (u y).abs) = ({x} : Set P).indicator (1 : P → ℝ≥0∞) := by
      ext y; by_cases hy : y = x <;> simp [u, hy, ereal_abs_one]
    have hu_norm : linftyENorm μ u = 0 := by
      rw [linftyENorm_def, habs]
      exact essSup_indicator_of_measure_zero μ hx0 _
    have hhalf_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 2) := ENNReal.ofReal_pos.mpr (by norm_num)
    have hle_inf : ENNReal.ofReal (1 / 2) ≤
        ⨅ (v : P → EReal) (_ : LowerSemicontinuous v) (_ : ∀ y, ((u y).abs : EReal) ≤ v y),
          linftyENorm μ v := by
      refine le_iInf₂ fun v hv ↦ le_iInf fun huv ↦ ?_
      have hvx : ((1 / 2 : ℝ) : EReal) < v x := by
        have h1 : (1 : EReal) ≤ v x := by simpa [u, ereal_abs_one] using huv x
        exact (EReal.coe_lt_coe_iff.mpr (by norm_num : (1 / 2 : ℝ) < 1)).trans_le h1
      let G : Set P := {y | ((1 / 2 : ℝ) : EReal) < v y}
      have hG_open : IsOpen G := hv.isOpen_preimage ((1 / 2 : ℝ) : EReal)
      have hG_pos : 0 < μ G := hG_open.measure_pos μ ⟨x, hvx⟩
      by_contra! hlt
      have hsub : G ⊆ {y | linftyENorm μ v < (v y).abs} := fun y hy ↦
        hlt.trans_le (ofReal_le_ereal_abs_of_coe_le (le_of_lt hy))
      exact hG_pos.ne' (measure_mono_null hsub (meas_essSup_lt (f := fun y ↦ (v y).abs)))
    rw [← hvc hum, hu_norm] at hle_inf
    exact hhalf_pos.not_ge hle_inf
  · refine le_antisymm (linftyENorm_le_iInf_lowerSemicontinuous μ u) ?_
    let c : ℝ≥0∞ := linftyENorm μ u
    have huv : ∀ x : P, ((u x).abs : EReal) ≤ (c : EReal) := fun x ↦
      EReal.coe_ennreal_le_coe_ennreal_iff.mpr
        (abs_le_linftyENorm_of_measure_singleton_pos (hpos x) u)
    calc (⨅ (v : P → EReal) (_ : LowerSemicontinuous v) (_ : ∀ x, ((u x).abs : EReal) ≤ v x),
          linftyENorm μ v)
      _ ≤ linftyENorm μ (fun _ ↦ (c : EReal)) :=
        iInf₂_le_of_le (fun _ ↦ (c : EReal)) lowerSemicontinuous_const (iInf_le _ huv)
      _ ≤ (c : EReal).abs := linftyENorm_const_le μ (c : EReal)
      _ = c := ereal_abs_coe_ennreal c

/-- If $\mu$ is positive and finite on balls and $L^\infty(\mathcal{P})$ has the
Vitali--Carathéodory property, then $P$ is at most countable. -/
theorem HasVitaliCaratheodoryInfty.countable {P : Type*} [MetricSpace P] [MeasurableSpace P]
    [OpensMeasurableSpace P] {μ : Measure P} [μ.IsOpenPosMeasure] [IsFiniteMeasureOnBalls μ]
    (h : HasVitaliCaratheodoryInfty μ) : Countable P := by
  rcases isEmpty_or_nonempty P with _ | ⟨⟨x₀⟩⟩
  · infer_instance
  have hpos : ∀ x : P, 0 < μ {x} :=
    hasVitaliCaratheodoryInfty_iff_forall_measure_singleton_pos.mp h
  let B : ℕ → Set P := fun n ↦ Metric.ball x₀ ((n : ℝ) + 1)
  have hB_cnt : ∀ n : ℕ, (B n).Countable := fun n ↦ by
    have hmeas : ∀ x : B n, MeasurableSet ({(x : P)} : Set P) :=
      fun _ ↦ isClosed_singleton.measurableSet
    have hdisj : Pairwise fun x y : B n ↦ Disjoint ({(x : P)} : Set P) {(y : P)} :=
      fun x y hxy ↦ disjoint_singleton.mpr (Subtype.coe_ne_coe.mpr hxy)
    have htsum : ∑' x : B n, μ {(x : P)} < ⊤ := by
      refine (MeasureTheory.tsum_meas_le_meas_iUnion_of_disjoint μ hmeas hdisj).trans_lt ?_
      refine (measure_mono ?_).trans_lt
        (measure_ball_lt_top_of_isFiniteMeasureOnBalls μ x₀ ((n : ℝ) + 1))
      exact iUnion_subset fun x _ hy ↦ mem_singleton_iff.mp hy ▸ x.2
    have hcnt := Summable.countable_support_ennreal htsum.ne
    have hsupp : Function.support (fun x : B n ↦ μ {(x : P)}) = Set.univ :=
      eq_univ_iff_forall.mpr fun x ↦ (hpos x.1).ne'
    rw [hsupp] at hcnt
    have : Countable (B n) := countable_univ_iff.mp hcnt
    exact to_countable (B n)
  have huniv : (⋃ n : ℕ, B n) = Set.univ := eq_univ_iff_forall.mpr fun x ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt (dist x x₀)
    exact mem_iUnion.mpr ⟨n, Metric.mem_ball.mpr (hn.trans (by linarith))⟩
  exact countable_univ_iff.mp (huniv ▸ countable_iUnion hB_cnt)

/-- On any nontrivial connected metric measure space with $\mu$ positive and finite on balls, the
Vitali--Carathéodory property for $L^\infty(\mathcal{P})$ fails. -/
theorem not_hasVitaliCaratheodoryInfty_of_connectedSpace {P : Type*} [MetricSpace P]
    [ConnectedSpace P] [Nontrivial P] [MeasurableSpace P] [OpensMeasurableSpace P]
    (μ : Measure P) [μ.IsOpenPosMeasure] [IsFiniteMeasureOnBalls μ] :
    ¬ HasVitaliCaratheodoryInfty μ := by
  intro hvc
  have : Countable P := hvc.countable
  obtain ⟨x, y, hxy⟩ := exists_pair_ne P
  have hd_pos : 0 < dist y x := dist_pos.mpr hxy.symm
  let f : P → ℝ := fun z ↦ dist z x
  have hf_cont : Continuous f := continuous_id.dist continuous_const
  have hpre : IsPreconnected (f '' Set.univ) :=
    isPreconnected_univ.image f hf_cont.continuousOn
  have hsub : Icc (0 : ℝ) (dist y x) ⊆ f '' Set.univ :=
    hpre.Icc_subset ⟨x, trivial, dist_self x⟩ ⟨y, trivial, rfl⟩
  have hvol : volume (Icc (0 : ℝ) (dist y x)) = 0 :=
    (((countable_univ : (Set.univ : Set P).Countable).image f).mono hsub).measure_zero volume
  rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_eq_zero] at hvol
  exact hd_pos.not_ge hvol

end VitaliCaratheodoryCharacterization

/-! ### Spaces with $L^\infty$-almost no nonconstant rectifiable curves -/

private lemma isOuterInftyCapacity_iff_forall_nonempty_aux {P : Type*} [MetricSpace P]
    [MeasurableSpace P] {μ : Measure P} [μ.IsOpenPosMeasure] :
    IsOuterInftyCapacity μ ↔ ∀ E : Set P, E.Nonempty → sobolevInftyCapacity μ E = 1 := by
  refine ⟨fun hout E hE ↦ le_antisymm (sobolevInftyCapacity_le_one μ E) ?_, fun hcap E ↦ ?_⟩
  · rw [hout E]
    exact le_iInf₂ fun G hG ↦ le_iInf fun hEG ↦
      (sobolevInftyCapacity_eq_one_of_isOpen_nonempty μ hG (hE.mono hEG)).ge
  · refine le_antisymm (sobolevInftyCapacity_le_iInf_isOpen μ E) ?_
    rcases E.eq_empty_or_nonempty with rfl | hE
    · exact iInf₂_le_of_le ∅ isOpen_empty (iInf_le _ Subset.rfl)
    · rw [hcap E hE]
      exact (iInf₂_le_of_le Set.univ isOpen_univ (iInf_le _ (subset_univ E))).trans
        (sobolevInftyCapacity_le_one μ Set.univ)

namespace HasAlmostNoRectifiableCurvesInfty

/-- When $P$ has $L^\infty$-almost no nonconstant rectifiable curves and $\mu$ is complete, the
Sobolev $C_\infty$-capacity of every set $E \subseteq P$ equals
$\|\mathbf{1}_E\|_{L^\infty(\mu)}$. -/
theorem sobolevInftyCapacity_eq_essSup_indicator {P : Type*} [MetricSpace P] [MeasurableSpace P]
    {μ : Measure P} [μ.IsComplete] (hnc : HasAlmostNoRectifiableCurvesInfty μ) (E : Set P) :
    sobolevInftyCapacity μ E = essSup (E.indicator (1 : P → ℝ≥0∞)) μ := by
  rcases eq_or_ne (μ E) 0 with hE0 | hE_ne
  · have hEm : MeasurableSet E := measurableSet_of_null hE0
    let u : P → EReal := E.indicator (fun _ ↦ (1 : EReal))
    have hum : Measurable u := measurable_const.indicator hEm
    have habs : (fun x ↦ (u x).abs) = E.indicator (1 : P → ℝ≥0∞) := by
      ext x; by_cases hx : x ∈ E <;> simp [u, hx, ereal_abs_one]
    have hnorm : newtonianInftyNorm μ u = 0 := by
      rw [hnc.newtonianInftyNorm_eq, linftyENorm_def, habs,
        essSup_indicator_of_measure_zero μ hE0]
    have hu_mem : MemNewtonianInfty μ u := ⟨hum, hnorm ▸ ENNReal.zero_lt_top⟩
    have hcap0 : sobolevInftyCapacity μ E = 0 :=
      nonpos_iff_eq_zero.mp <|
        (sobolevInftyCapacity_le_of_memNewtonianInfty hu_mem fun x hx ↦ by simp [u, hx]).trans_eq
          hnorm
    rw [hcap0, essSup_indicator_of_measure_zero μ hE0]
  · have hE_pos : 0 < μ E := pos_iff_ne_zero.mpr hE_ne
    rw [sobolevInftyCapacity_eq_one_of_measure_pos μ hE_pos,
      essSup_indicator_one_of_measure_pos μ hE_pos]

/-- When $P$ has $L^\infty$-almost no nonconstant rectifiable curves, the following are equivalent:
(1) $L^\infty(\mathcal{P})$ has the Vitali--Carathéodory property;
(2) $C_\infty$ is an outer capacity;
(3) $C_\infty(E) = 1$ for every nonempty set $E \subseteq P$;
(4) $\mu(\{x\}) > 0$ for every $x \in P$. -/
theorem vitaliCaratheodory_tfae {P : Type*} [MetricSpace P] [MeasurableSpace P]
    [OpensMeasurableSpace P] {μ : Measure P} [μ.IsOpenPosMeasure]
    (hnc : HasAlmostNoRectifiableCurvesInfty μ) :
    List.TFAE [HasVitaliCaratheodoryInfty μ, IsOuterInftyCapacity μ,
      ∀ E : Set P, E.Nonempty → sobolevInftyCapacity μ E = 1, ∀ x : P, 0 < μ {x}] := by
  tfae_have 1 ↔ 4 := hasVitaliCaratheodoryInfty_iff_forall_measure_singleton_pos
  tfae_have 2 ↔ 3 := isOuterInftyCapacity_iff_forall_nonempty_aux
  tfae_have 4 → 3 := fun hpos E ⟨x, hx⟩ ↦
    sobolevInftyCapacity_eq_one_of_measure_pos μ
      ((hpos x).trans_le (measure_mono (singleton_subset_iff.mpr hx)))
  tfae_have 3 → 4 := by
    intro hcap x
    by_contra hnot_pos
    have hx0 : μ {x} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnot_pos)
    let u : P → EReal := ({x} : Set P).indicator (fun _ ↦ (1 : EReal))
    have hum : Measurable u := measurable_const.indicator isClosed_singleton.measurableSet
    have habs : (fun y ↦ (u y).abs) = ({x} : Set P).indicator (1 : P → ℝ≥0∞) := by
      ext y; by_cases hy : y = x <;> simp [u, hy, ereal_abs_one]
    have hnorm : newtonianInftyNorm μ u = 0 := by
      rw [hnc.newtonianInftyNorm_eq, linftyENorm_def, habs,
        essSup_indicator_of_measure_zero μ hx0]
    have hu_mem : MemNewtonianInfty μ u := ⟨hum, hnorm ▸ ENNReal.zero_lt_top⟩
    have hle : sobolevInftyCapacity μ {x} ≤ 0 :=
      (sobolevInftyCapacity_le_of_memNewtonianInfty hu_mem fun y hy ↦ by
        simp [u, mem_singleton_iff.mp hy]).trans_eq hnorm
    rw [hcap {x} (singleton_nonempty x)] at hle
    exact one_ne_zero (nonpos_iff_eq_zero.mp hle)
  tfae_finish

/-- When $P$ has $L^\infty$-almost no nonconstant rectifiable curves, $L^\infty(\mathcal{P})$ has
the Vitali--Carathéodory property if and only if $C_\infty$ is an outer capacity. -/
theorem hasVitaliCaratheodoryInfty_iff_isOuterInftyCapacity {P : Type*} [MetricSpace P]
    [MeasurableSpace P] [OpensMeasurableSpace P] {μ : Measure P} [μ.IsOpenPosMeasure]
    (hnc : HasAlmostNoRectifiableCurvesInfty μ) :
    HasVitaliCaratheodoryInfty μ ↔ IsOuterInftyCapacity μ :=
  hnc.vitaliCaratheodory_tfae.out 1 2

/-- When $P$ has $L^\infty$-almost no nonconstant rectifiable curves, $C_\infty$ is an outer
capacity if and only if $C_\infty(E) = 1$ for every nonempty set $E \subseteq P$. -/
theorem isOuterInftyCapacity_iff_forall_nonempty {P : Type*} [MetricSpace P] [MeasurableSpace P]
    [OpensMeasurableSpace P] {μ : Measure P} [μ.IsOpenPosMeasure]
    (hnc : HasAlmostNoRectifiableCurvesInfty μ) :
    IsOuterInftyCapacity μ ↔ ∀ E : Set P, E.Nonempty → sobolevInftyCapacity μ E = 1 :=
  hnc.vitaliCaratheodory_tfae.out 2 3

/-- When $P$ has $L^\infty$-almost no nonconstant rectifiable curves, $C_\infty(E) = 1$ for every
nonempty set $E \subseteq P$ if and only if $\mu(\{x\}) > 0$ for every $x \in P$. -/
theorem forall_nonempty_sobolevInftyCapacity_eq_one_iff_singleton_pos {P : Type*} [MetricSpace P]
    [MeasurableSpace P] [OpensMeasurableSpace P] {μ : Measure P} [μ.IsOpenPosMeasure]
    (hnc : HasAlmostNoRectifiableCurvesInfty μ) :
    (∀ E : Set P, E.Nonempty → sobolevInftyCapacity μ E = 1) ↔ ∀ x : P, 0 < μ {x} :=
  hnc.vitaliCaratheodory_tfae.out 3 4

end HasAlmostNoRectifiableCurvesInfty

/-! ### Density of continuous functions in $N^{1,\infty}(\mathcal{P})$ under almost no curves -/

section ContinuousDensity

/-- Continuous real-valued functions are dense in $N^{1,\infty}(\mathcal{P})$ if every
$u \in N^{1,\infty}(\mathcal{P})$ can be approximated arbitrarily closely in the
$N^{1,\infty}(\mathcal{P})$ norm by continuous functions $f : P \to \mathbb{R}$ belonging to
$N^{1,\infty}(\mathcal{P})$. -/
def IsContinuousDenseInNewtonianInfty {P : Type*} [MetricSpace P] [MeasurableSpace P]
    (μ : Measure P) : Prop :=
  ∀ ⦃u : P → EReal⦄, MemNewtonianInfty μ u → ∀ ⦃ε : ℝ⦄, 0 < ε →
    ∃ f : P → ℝ, Continuous f ∧ MemNewtonianInfty μ (fun x ↦ (f x : EReal)) ∧
      newtonianInftyNorm μ (fun x ↦ u x - (f x : EReal)) < ENNReal.ofReal ε

/-- Definitional equation for `MeasureTheory.IsContinuousDenseInNewtonianInfty`. -/
lemma isContinuousDenseInNewtonianInfty_def {P : Type*} [MetricSpace P] [MeasurableSpace P]
    (μ : Measure P) : IsContinuousDenseInNewtonianInfty μ =
      ∀ ⦃u : P → EReal⦄, MemNewtonianInfty μ u → ∀ ⦃ε : ℝ⦄, 0 < ε →
        ∃ f : P → ℝ, Continuous f ∧ MemNewtonianInfty μ (fun x ↦ (f x : EReal)) ∧
          newtonianInftyNorm μ (fun x ↦ u x - (f x : EReal)) < ENNReal.ofReal ε := rfl

/-- Characterization of `MeasureTheory.IsContinuousDenseInNewtonianInfty`. -/
@[simp, grind =]
lemma isContinuousDenseInNewtonianInfty_iff {P : Type*} [MetricSpace P] [MeasurableSpace P]
    {μ : Measure P} : IsContinuousDenseInNewtonianInfty μ ↔
      ∀ ⦃u : P → EReal⦄, MemNewtonianInfty μ u → ∀ ⦃ε : ℝ⦄, 0 < ε →
        ∃ f : P → ℝ, Continuous f ∧ MemNewtonianInfty μ (fun x ↦ (f x : EReal)) ∧
          newtonianInftyNorm μ (fun x ↦ u x - (f x : EReal)) < ENNReal.ofReal ε := Iff.rfl

/-- On a discrete metric space with $\mu$ positive on nonempty open sets, every function
$u \in N^{1,\infty}(\mathcal{P})$ is everywhere finite and equal to a continuous real-valued
function. -/
theorem MemNewtonianInfty.exists_continuous_real_eq_of_discreteTopology {P : Type*} [MetricSpace P]
    [MeasurableSpace P] {μ : Measure P} [μ.IsOpenPosMeasure] [DiscreteTopology P]
    {u : P → EReal} (hu : MemNewtonianInfty μ u) :
    ∃ f : P → ℝ, Continuous f ∧ u = fun x ↦ (f x : EReal) := by
  refine ⟨fun x ↦ (u x).toReal, continuous_of_discreteTopology, funext fun x ↦ ?_⟩
  have hx_pos : 0 < μ {x} := (isOpen_discrete {x}).measure_pos μ (singleton_nonempty x)
  have habs_lt : (u x).abs < ⊤ :=
    (abs_le_linftyENorm_of_measure_singleton_pos hx_pos u).trans_lt hu.memLinfty.2
  have hbot : u x ≠ ⊥ := fun h ↦ by simp [h] at habs_lt
  have htop : u x ≠ ⊤ := fun h ↦ by simp [h] at habs_lt
  exact (EReal.coe_toReal htop hbot).symm

/-- On a discrete metric space with $\mu$ positive on nonempty open sets, every function
$u \in N^{1,\infty}(\mathcal{P})$ is continuous. -/
theorem continuous_of_discreteTopology_of_memNewtonianInfty {P : Type*} [MetricSpace P]
    [MeasurableSpace P] {μ : Measure P} [μ.IsOpenPosMeasure] [DiscreteTopology P]
    {u : P → EReal} (hu : MemNewtonianInfty μ u) : Continuous u := by
  obtain ⟨f, hf_cont, rfl⟩ := hu.exists_continuous_real_eq_of_discreteTopology
  exact continuous_coe_real_ereal.comp hf_cont

private lemma le_newtonianInftyNorm_sub_coe_of_measure_pos {P : Type*} [MetricSpace P]
    [MeasurableSpace P] {μ : Measure P} {A : Set P} (hA : 0 < μ A) {u : P → EReal} {f : P → ℝ}
    {a c : ℝ} (ha : ∀ z ∈ A, u z = (a : EReal)) (hc : ∀ z ∈ A, c ≤ |a - f z|) :
    ENNReal.ofReal c ≤ newtonianInftyNorm μ (fun x ↦ u x - (f x : EReal)) := by
  refine le_trans ?_ (linftyENorm_le_newtonianInftyNorm μ _)
  by_contra! hlt
  have hsub : A ⊆ {z | linftyENorm μ (fun x ↦ u x - (f x : EReal)) <
      (u z - (f z : EReal)).abs} := fun z hz ↦ by
    refine hlt.trans_le ?_
    rw [ha z hz, ← EReal.coe_sub, EReal.abs_def]
    exact ENNReal.ofReal_le_ofReal (hc z hz)
  exact hA.ne'
    (measure_mono_null hsub (meas_essSup_lt (f := fun z ↦ (u z - (f z : EReal)).abs)))

namespace HasAlmostNoRectifiableCurvesInfty

/-- When $P$ has $L^\infty$-almost no nonconstant rectifiable curves, continuous real-valued
functions are dense in $N^{1,\infty}(\mathcal{P})$ if and only if $P$ has the discrete topology
(all points of $P$ are isolated). -/
theorem isContinuousDenseInNewtonianInfty_iff_discreteTopology
    {P : Type*} [MetricSpace P] [MeasurableSpace P] [OpensMeasurableSpace P] {μ : Measure P}
    [μ.IsOpenPosMeasure] (hnc : HasAlmostNoRectifiableCurvesInfty μ) :
    IsContinuousDenseInNewtonianInfty μ ↔ DiscreteTopology P := by
  refine ⟨fun hdense ↦ ?_, fun _ u hu ε hε ↦ ?_⟩
  · by_contra hnot_disc
    rw [discreteTopology_iff_isOpen_singleton] at hnot_disc
    push Not at hnot_disc
    obtain ⟨x₀, hx₀_not_open⟩ := hnot_disc
    have hex_ne : ∀ ⦃r : ℝ⦄, 0 < r → ∃ y : P, dist y x₀ < r ∧ y ≠ x₀ := by
      intro r hr
      by_contra! hall
      refine hx₀_not_open ?_
      have heq : Metric.ball x₀ r = {x₀} :=
        Subset.antisymm (fun y hy ↦ hall y (Metric.mem_ball.mp hy))
          (singleton_subset_iff.mpr (Metric.mem_ball_self hr))
      exact heq ▸ Metric.isOpen_ball
    let step (z : {z : P // z ≠ x₀}) (k : ℕ) : {w : P // w ≠ x₀} :=
      have hr : 0 < min ((1 / 2 : ℝ) ^ (k + 1)) (dist z.1 x₀ / 3) :=
        lt_min (by positivity) (div_pos (dist_pos.mpr z.2) (by norm_num))
      ⟨(hex_ne hr).choose, (hex_ne hr).choose_spec.2⟩
    let seq : ℕ → {z : P // z ≠ x₀} :=
      Nat.rec ⟨(hex_ne zero_lt_one).choose, (hex_ne zero_lt_one).choose_spec.2⟩
        (fun k z ↦ step z k)
    let y : ℕ → P := fun k ↦ (seq k).1
    have hy_ne : ∀ k : ℕ, y k ≠ x₀ := fun k ↦ (seq k).2
    have hy_pos : ∀ k : ℕ, 0 < dist (y k) x₀ := fun k ↦ dist_pos.mpr (hy_ne k)
    have hy_step : ∀ k : ℕ,
        dist (y (k + 1)) x₀ < min ((1 / 2 : ℝ) ^ (k + 1)) (dist (y k) x₀ / 3) := fun k ↦ by
      have hr : 0 < min ((1 / 2 : ℝ) ^ (k + 1)) (dist (seq k).1 x₀ / 3) :=
        lt_min (by positivity) (div_pos (dist_pos.mpr (seq k).2) (by norm_num))
      exact (hex_ne hr).choose_spec.1
    have hy_pow : ∀ k : ℕ, dist (y k) x₀ < (1 / 2 : ℝ) ^ k := by
      intro k
      induction k with
      | zero => simpa [y, seq] using (hex_ne zero_lt_one).choose_spec.1
      | succ k _ => exact (hy_step k).trans_le (min_le_left _ _)
    have hy_third : ∀ {j k : ℕ}, j < k → dist (y k) x₀ < dist (y j) x₀ / 3 := by
      intro j k hjk
      induction hjk with
      | refl => exact (hy_step j).trans_le (min_le_right _ _)
      | @step m _ ih =>
        have h1 : dist (y (m + 1)) x₀ < dist (y m) x₀ / 3 :=
          (hy_step m).trans_le (min_le_right _ _)
        linarith [hy_pos j]
    let B : ℕ → Set P := fun k ↦ Metric.ball (y k) (dist (y k) x₀ / 3)
    have hB_pos : ∀ k : ℕ, 0 < μ (B k) := fun k ↦
      Metric.measure_ball_pos μ (y k) (div_pos (hy_pos k) (by norm_num))
    have hB_sub : ∀ k : ℕ, ∀ z ∈ B k, dist z x₀ < 2 * (1 / 2 : ℝ) ^ k := fun k z hz ↦ by
      have hzy : dist z (y k) < dist (y k) x₀ / 3 := Metric.mem_ball.mp hz
      have htri : dist z x₀ ≤ dist z (y k) + dist (y k) x₀ := dist_triangle _ _ _
      have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
      linarith [hy_pow k]
    have hB_disj_lt : ∀ {j k : ℕ}, j < k → Disjoint (B j) (B k) := fun {j k} hjk ↦
      disjoint_left.mpr fun z hzj hzk ↦ by
        have h1 : dist z (y j) < dist (y j) x₀ / 3 := Metric.mem_ball.mp hzj
        have h2 : dist z (y k) < dist (y k) x₀ / 3 := Metric.mem_ball.mp hzk
        have htri1 : dist (y j) x₀ ≤ dist z (y j) + dist z x₀ := by
          simpa [dist_comm (y j) z] using dist_triangle (y j) z x₀
        have htri2 : dist z x₀ ≤ dist z (y k) + dist (y k) x₀ := dist_triangle _ _ _
        linarith [hy_third hjk, hy_pos j]
    have hB_disj : Pairwise fun j k : ℕ ↦ Disjoint (B j) (B k) := fun j k hjk ↦ by
      rcases lt_trichotomy j k with hlt | rfl | hgt
      · exact hB_disj_lt hlt
      · exact (hjk rfl).elim
      · exact (hB_disj_lt hgt).symm
    let U : Set P := ⋃ m : ℕ, B (2 * m)
    have hU_open : IsOpen U := isOpen_iUnion fun _ ↦ Metric.isOpen_ball
    let u : P → EReal := U.indicator (fun _ ↦ (1 : EReal))
    have hu_mem : MemNewtonianInfty μ u := by
      refine hnc.memNewtonianInfty_iff.mpr ⟨measurable_const.indicator hU_open.measurableSet, ?_⟩
      refine (essSup_le_of_ae_le 1 (Eventually.of_forall fun x ↦ ?_)).trans_lt ENNReal.one_lt_top
      by_cases hx : x ∈ U <;> simp [u, hx, ereal_abs_one]
    obtain ⟨f, hf_cont, -, hf_err⟩ := hdense hu_mem (by norm_num : (0 : ℝ) < 1 / 4)
    obtain ⟨R, hR_pos, hR_osc⟩ :=
      Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := x₀)) (1 / 4) (by norm_num)
    have htend : Tendsto (fun m : ℕ ↦ 2 * (1 / 2 : ℝ) ^ (2 * m)) atTop (𝓝 0) := by
      have heq : (fun m : ℕ ↦ 2 * (1 / 2 : ℝ) ^ (2 * m)) = fun m : ℕ ↦ 2 * (1 / 4 : ℝ) ^ m := by
        ext m; rw [pow_mul]; norm_num
      rw [heq]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by positivity) (by norm_num : (1 / 4 : ℝ) < 1)).const_mul 2
    obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds hR_pos)).exists
    have hm_even : 2 * (1 / 2 : ℝ) ^ (2 * m) < R := hm
    have hm_odd : 2 * (1 / 2 : ℝ) ^ (2 * m + 1) < R := by
      have hle : (1 / 2 : ℝ) ^ (2 * m + 1) ≤ (1 / 2 : ℝ) ^ (2 * m) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ _)
      linarith
    have h_even_u : ∀ z ∈ B (2 * m), u z = (1 : EReal) := fun z hz ↦
      indicator_of_mem (mem_iUnion.mpr ⟨m, hz⟩) _
    have h_odd_u : ∀ z ∈ B (2 * m + 1), u z = (0 : EReal) := fun z hz ↦
      indicator_of_notMem (fun hzU ↦ by
        obtain ⟨n, hzn⟩ := mem_iUnion.mp hzU
        exact disjoint_left.mp (hB_disj (by omega : 2 * m + 1 ≠ 2 * n)) hz hzn) _
    rcases lt_or_ge (f x₀) (1 / 2) with hfx_lt | hfx_ge
    · have hge := le_newtonianInftyNorm_sub_coe_of_measure_pos (f := f) (hB_pos (2 * m)) h_even_u
        (c := 1 / 4) fun z hz ↦ by
          have hf_close : |f z - f x₀| < 1 / 4 := by
            simpa [Real.dist_eq] using hR_osc ((hB_sub (2 * m) z hz).trans hm_even)
          have hfz : 1 / 4 ≤ 1 - f z := by linarith [abs_lt.mp hf_close]
          exact hfz.trans (le_abs_self (1 - f z))
      exact hf_err.not_ge hge
    · have hge := le_newtonianInftyNorm_sub_coe_of_measure_pos (f := f) (hB_pos (2 * m + 1))
        h_odd_u (c := 1 / 4) fun z hz ↦ by
          have hf_close : |f z - f x₀| < 1 / 4 := by
            simpa [Real.dist_eq] using hR_osc ((hB_sub (2 * m + 1) z hz).trans hm_odd)
          have hfz : 1 / 4 ≤ f z := by linarith [abs_lt.mp hf_close]
          have hneg : 1 / 4 ≤ -(0 - f z) := by linarith
          exact hneg.trans (neg_le_abs (0 - f z))
      exact hf_err.not_ge hge
  · obtain ⟨f, hf_cont, rfl⟩ := hu.exists_continuous_real_eq_of_discreteTopology
    refine ⟨f, hf_cont, hu, ?_⟩
    have hzero : (fun x : P ↦ (f x : EReal) - (f x : EReal)) = 0 := by
      ext x; rw [← EReal.coe_sub, sub_self]; rfl
    rw [hzero, newtonianInftyNorm_zero]
    exact ENNReal.ofReal_pos.mpr hε

/-- When $P$ has $L^\infty$-almost no nonconstant rectifiable curves, continuous real-valued
functions are dense in $N^{1,\infty}(\mathcal{P})$ if and only if every singleton $\{x\}$ is open in
$P$. -/
theorem isContinuousDenseInNewtonianInfty_iff_forall_isOpen_singleton
    {P : Type*} [MetricSpace P] [MeasurableSpace P] [OpensMeasurableSpace P] {μ : Measure P}
    [μ.IsOpenPosMeasure] (hnc : HasAlmostNoRectifiableCurvesInfty μ) :
    IsContinuousDenseInNewtonianInfty μ ↔ ∀ x : P, IsOpen ({x} : Set P) :=
  hnc.isContinuousDenseInNewtonianInfty_iff_discreteTopology.trans
    discreteTopology_iff_isOpen_singleton

end HasAlmostNoRectifiableCurvesInfty

end ContinuousDensity

/-! ### Outer capacity and quasicontinuity consequences of the Vitali--Carathéodory property -/

namespace HasVitaliCaratheodoryInfty

/-- If $\mu$ is positive and finite on balls and $L^\infty(\mathcal{P})$ has the
Vitali--Carathéodory property, then $P$ has $L^\infty$-almost no nonconstant rectifiable curves. -/
theorem hasAlmostNoRectifiableCurvesInfty {P : Type*} [MetricSpace P] [MeasurableSpace P]
    [OpensMeasurableSpace P] {μ : Measure P} [μ.IsOpenPosMeasure] [IsFiniteMeasureOnBalls μ]
    (hvc : HasVitaliCaratheodoryInfty μ) : HasAlmostNoRectifiableCurvesInfty μ :=
  have := hvc.countable; hasAlmostNoRectifiableCurvesInfty_of_countable μ

/-- Under the Vitali--Carathéodory property for $L^\infty(\mathcal{P})$, every nonempty subset
$E \subseteq P$ has Sobolev $C_\infty$-capacity equal to $1$. -/
theorem sobolevInftyCapacity_eq_one_of_nonempty {P : Type*} [MetricSpace P] [MeasurableSpace P]
    [OpensMeasurableSpace P] {μ : Measure P} [μ.IsOpenPosMeasure]
    (hvc : HasVitaliCaratheodoryInfty μ) {E : Set P} (hE : E.Nonempty) :
    sobolevInftyCapacity μ E = 1 := by
  obtain ⟨x, hx⟩ := hE
  have hx_pos : 0 < μ {x} :=
    hasVitaliCaratheodoryInfty_iff_forall_measure_singleton_pos.mp hvc x
  exact sobolevInftyCapacity_eq_one_of_measure_pos μ
    (hx_pos.trans_le (measure_mono (singleton_subset_iff.mpr hx)))

/-- Under the Vitali--Carathéodory property for $L^\infty(\mathcal{P})$, the Sobolev capacity
$C_\infty$ is an outer capacity. -/
theorem isOuterInftyCapacity {P : Type*} [MetricSpace P] [MeasurableSpace P]
    [OpensMeasurableSpace P] {μ : Measure P} [μ.IsOpenPosMeasure]
    (hvc : HasVitaliCaratheodoryInfty μ) : IsOuterInftyCapacity μ :=
  isOuterInftyCapacity_iff_forall_nonempty_aux.mpr fun _ hE ↦
    hvc.sobolevInftyCapacity_eq_one_of_nonempty hE

/-- On a locally compact metric measure space, the Vitali--Carathéodory property for
$L^\infty(\mathcal{P})$ implies that the Sobolev capacity $C_\infty$ is an outer capacity. -/
@[nolint unusedArguments]
theorem isOuterInftyCapacity_of_locallyCompactSpace {P : Type*} [MetricSpace P]
    [LocallyCompactSpace P] [MeasurableSpace P] [OpensMeasurableSpace P] {μ : Measure P}
    [μ.IsOpenPosMeasure] (hvc : HasVitaliCaratheodoryInfty μ) : IsOuterInftyCapacity μ :=
  hvc.isOuterInftyCapacity

/-- Under the Vitali--Carathéodory property for $L^\infty(\mathcal{P})$, a function
$u : P \to \mathrm{EReal}$ is weakly quasicontinuous if and only if it is continuous. -/
theorem isWeaklyQuasicontinuous_iff_continuous {P : Type*} [MetricSpace P] [MeasurableSpace P]
    [OpensMeasurableSpace P] {μ : Measure P} [μ.IsOpenPosMeasure]
    (hvc : HasVitaliCaratheodoryInfty μ) {u : P → EReal} :
    IsWeaklyQuasicontinuous μ u ↔ Continuous u := by
  refine ⟨fun hwq ↦ ?_, fun hu ↦ (Continuous.isQuasicontinuous μ hu).isWeaklyQuasicontinuous⟩
  obtain ⟨E, hE_cap, hE_cont⟩ := hwq (by norm_num : (0 : ℝ) < 1 / 2)
  have hE_empty : E = ∅ := by
    rcases E.eq_empty_or_nonempty with h0 | hne
    · exact h0
    · rw [hvc.sobolevInftyCapacity_eq_one_of_nonempty hne] at hE_cap
      have hlt : ENNReal.ofReal (1 / 2) < 1 := by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
      exact (hE_cap.trans hlt).false.elim
  subst hE_empty
  simpa using continuousOn_iff_continuous_domRestrict.mpr hE_cont

/-- Under the Vitali--Carathéodory property for $L^\infty(\mathcal{P})$, weak quasicontinuity and
quasicontinuity coincide for every function $u : P \to \mathrm{EReal}$. -/
theorem isWeaklyQuasicontinuous_iff_isQuasicontinuous {P : Type*} [MetricSpace P]
    [MeasurableSpace P] [OpensMeasurableSpace P] {μ : Measure P} [μ.IsOpenPosMeasure]
    (hvc : HasVitaliCaratheodoryInfty μ) {u : P → EReal} :
    IsWeaklyQuasicontinuous μ u ↔ IsQuasicontinuous μ u :=
  ⟨fun hwq ↦ Continuous.isQuasicontinuous μ (hvc.isWeaklyQuasicontinuous_iff_continuous.mp hwq),
    IsQuasicontinuous.isWeaklyQuasicontinuous⟩

/-- Under the Vitali--Carathéodory property for $L^\infty(\mathcal{P})$, properties (A), (F), and
(G) are equivalent:
(1) every $u \in N^{1,\infty}(\mathcal{P})$ is quasicontinuous;
(2) every $u \in N^{1,\infty}(\mathcal{P})$ has a quasicontinuous representative modulo
    $C_\infty$-null sets;
(3) every $u \in N^{1,\infty}(\mathcal{P})$ is weakly quasicontinuous. -/
theorem quasicontinuity_tfae {P : Type*} [MetricSpace P] [MeasurableSpace P]
    [OpensMeasurableSpace P] {μ : Measure P} [μ.IsOpenPosMeasure]
    (hvc : HasVitaliCaratheodoryInfty μ) :
    List.TFAE [AllNewtonianQuasicontinuous μ, AllNewtonianHaveQuasicontinuousRepr μ,
      AllNewtonianWeaklyQuasicontinuous μ] := by
  tfae_have 1 → 2 := fun hA u hu ↦ ⟨u, hA hu, by simp⟩
  tfae_have 2 → 3 := by
    intro hF u hu
    obtain ⟨v, hv, hcap0⟩ := hF hu
    have hvu : v = u := funext fun x ↦ by
      by_contra hne
      have h1 := hvc.sobolevInftyCapacity_eq_one_of_nonempty (E := {y | v y ≠ u y}) ⟨x, hne⟩
      exact one_ne_zero (h1.symm.trans hcap0)
    exact hvu ▸ hv.isWeaklyQuasicontinuous
  tfae_have 3 → 1 := fun hG u hu ↦
    hvc.isWeaklyQuasicontinuous_iff_isQuasicontinuous.mp (hG hu)
  tfae_finish

/-- Under the Vitali--Carathéodory property for $L^\infty(\mathcal{P})$, property (A) holds if and
only if property (F) holds. -/
theorem allNewtonianQuasicontinuous_iff_repr {P : Type*} [MetricSpace P] [MeasurableSpace P]
    [OpensMeasurableSpace P] {μ : Measure P} [μ.IsOpenPosMeasure]
    (hvc : HasVitaliCaratheodoryInfty μ) :
    AllNewtonianQuasicontinuous μ ↔ AllNewtonianHaveQuasicontinuousRepr μ :=
  hvc.quasicontinuity_tfae.out 1 2

/-- Under the Vitali--Carathéodory property for $L^\infty(\mathcal{P})$, property (F) holds if and
only if property (G) holds. -/
theorem allNewtonianHaveQuasicontinuousRepr_iff_weakly {P : Type*} [MetricSpace P]
    [MeasurableSpace P] [OpensMeasurableSpace P] {μ : Measure P} [μ.IsOpenPosMeasure]
    (hvc : HasVitaliCaratheodoryInfty μ) :
    AllNewtonianHaveQuasicontinuousRepr μ ↔ AllNewtonianWeaklyQuasicontinuous μ :=
  hvc.quasicontinuity_tfae.out 2 3

end HasVitaliCaratheodoryInfty

section DiscretePositiveWitness

/-- On any discrete metric measure space with $\mu$ positive on nonempty open sets and Borel
measurable open sets, $L^\infty(\mathcal{P})$ satisfies the Vitali--Carathéodory property. -/
theorem hasVitaliCaratheodoryInfty_of_discreteTopology {P : Type*} [MetricSpace P]
    [MeasurableSpace P] [OpensMeasurableSpace P] (μ : Measure P) [μ.IsOpenPosMeasure]
    [DiscreteTopology P] : HasVitaliCaratheodoryInfty μ :=
  hasVitaliCaratheodoryInfty_iff_forall_measure_singleton_pos.mpr fun x ↦
    (isOpen_discrete {x}).measure_pos μ (singleton_nonempty x)

/-- On any discrete metric measure space with $\mu$ positive on nonempty open sets, every function
in $N^{1,\infty}(\mathcal{P})$ is quasicontinuous (hence properties (A), (F), and (G) all hold). -/
theorem allNewtonianQuasicontinuous_of_discreteTopology {P : Type*} [MetricSpace P]
    [MeasurableSpace P] (μ : Measure P) [μ.IsOpenPosMeasure] [DiscreteTopology P] :
    AllNewtonianQuasicontinuous μ :=
  fun _ hu ↦ Continuous.isQuasicontinuous μ (continuous_of_discreteTopology_of_memNewtonianInfty hu)

end DiscretePositiveWitness

end Papers.arxiv_2605_22674
