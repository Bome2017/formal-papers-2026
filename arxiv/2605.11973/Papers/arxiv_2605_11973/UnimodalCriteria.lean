module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Z. Derbazi, "Stochastic Ordering under
   Weaker Likelihood-Ratio Shape Conditions", arXiv:2605.11973,
   https://arxiv.org/abs/2605.11973. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_11973.Prelims

/-!
# Endpoint Criteria under Unimodality and Relative Log-Concavity

Formalizes Section 2.1, Theorem 2.1, Corollary 2.2, and
Corollary 2.3 of Z. Derbazi, *Stochastic Ordering under Weaker
Likelihood-Ratio Shape Conditions* (`arXiv:2605.11973`):

* **Density-integral and tail-comparison calculus**: `withDensity_real_le_of_forall_le`,
  `withDensity_real_le_mul_of_forall_le`, `withDensity_real_lt_of_open_Ioo`,
  `count_withDensity_real_lt_of_point`, `upperTail_eq_one_sub_Ico_of_Iio_zero`, and
  `upperTail_mul_sub_mul_eq_Ico`.
* **Theorem 2.1**: `thm_unimodal_criterion_real`,
  `thm_unimodal_criterion_real_exists_limit`, and `thm_unimodal_criterion_int`, establishing the
  equivalence `P ≤_st Q ↔ P ≤_hr Q ↔ ℓ(x_*+) ≥ 1` when the likelihood ratio `ℓ` is unimodal on
  an interval support union `S = supp(P) ∪ supp(Q)` with finite left endpoint `x_*`.
* **Corollary 2.2**: `cor_lc_endpoints_real`,
  `cor_lc_endpoints_real_exists_limit`, and `cor_lc_endpoints_int`, specializing the endpoint
  equivalence to relative log-concavity `P ≤_lc Q` on a common support interval `J` with finite
  left endpoint `x₀`.
* **Corollary 2.3**: `cor_lc_lr_real` and `cor_lc_lr_int`, characterizing
  the likelihood-ratio order `P ≤_lr Q` under relative log-concavity via a single left-endpoint
  derivative test `ℓ'(x₀+) ≤ 0` (continuous case) or forward-difference test
  `ℓ(x₀ + 1) - ℓ(x₀) ≤ 0` (discrete case).

## Main declarations

* `Papers.arxiv_2605_11973.thm_unimodal_criterion_real`
* `Papers.arxiv_2605_11973.thm_unimodal_criterion_real_exists_limit`
* `Papers.arxiv_2605_11973.thm_unimodal_criterion_int`
* `Papers.arxiv_2605_11973.cor_lc_endpoints_real`
* `Papers.arxiv_2605_11973.cor_lc_endpoints_real_exists_limit`
* `Papers.arxiv_2605_11973.cor_lc_endpoints_int`
* `Papers.arxiv_2605_11973.cor_lc_lr_real`
* `Papers.arxiv_2605_11973.cor_lc_lr_int`

## Source correspondence

* Theorem 2.1 in `stoch_order_lr_shape.tex`:
  `thm_unimodal_criterion_real`, `thm_unimodal_criterion_real_exists_limit`,
  `thm_unimodal_criterion_int`.
* Corollary 2.2 in `stoch_order_lr_shape.tex`:
  `cor_lc_endpoints_real`, `cor_lc_endpoints_real_exists_limit`, `cor_lc_endpoints_int`.
* Corollary 2.3 in `stoch_order_lr_shape.tex`:
  `cor_lc_lr_real`, `cor_lc_lr_int`.

## Formalization Notes

* In Corollary 2.2 (`\label{cor:lc-endpoints}`, lines 230--238), the proof invokes unimodality of
  `ℓ` on `J` from log-concavity of `ℓ`. When `J` lacks a right endpoint (e.g. `J = (0, ∞)` or
  `[0, ∞)`) and `ℓ` is strictly increasing on `J`, `ℓ` has no mode `x₀ ∈ J` under
  `\label{def:unimodal}`, although the endpoint equivalence `P ≤_st Q ↔ P ≤_hr Q ↔ ℓ(x₀+) ≥ 1`
  itself remains true (`cor_lc_endpoints_real` and `cor_lc_endpoints_real_exists_limit` prove it
  unconditionally; see `Papers.arxiv_2605_11973.cor_lc_endpoints_no_mode_witness` in
  `ErrataWitnesses.lean`).
-/

public section

open Filter Function MeasureTheory PaperLib.Order Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2605_11973

/-! ### Density-integral and upper-tail comparison helpers -/

section DensityHelpers

/-- Monotonicity of `Measure.real` for `withDensity` measures from pointwise density bounds. -/
theorem withDensity_real_le_of_forall_le {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {fP fQ : E → ℝ≥0}
    [IsFiniteMeasure (μ.withDensity fun x ↦ (fQ x : ℝ≥0∞))]
    {s : Set E} (hs : MeasurableSet s) (hle : ∀ x ∈ s, fP x ≤ fQ x) :
    (μ.withDensity fun x ↦ (fP x : ℝ≥0∞)).real s ≤
      (μ.withDensity fun x ↦ (fQ x : ℝ≥0∞)).real s := by
  simp only [measureReal_def]
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  rw [withDensity_apply _ hs, withDensity_apply _ hs]
  refine setLIntegral_mono' hs fun x hx ↦ ?_
  exact ENNReal.coe_le_coe.mpr (hle x hx)

/-- Linear comparison `(μ.withDensity fP).real s ≤ c * (μ.withDensity fQ).real s` from a
pointwise bound `fP x ≤ c * fQ x` on `s` (`0 ≤ c`). -/
theorem withDensity_real_le_mul_of_forall_le {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {fP fQ : E → ℝ≥0}
    [IsFiniteMeasure (μ.withDensity fun x ↦ (fQ x : ℝ≥0∞))]
    {s : Set E} (hs : MeasurableSet s) {c : ℝ} (hc : 0 ≤ c)
    (hle : ∀ x ∈ s, (fP x : ℝ) ≤ c * (fQ x : ℝ)) :
    (μ.withDensity fun x ↦ (fP x : ℝ≥0∞)).real s ≤
      c * (μ.withDensity fun x ↦ (fQ x : ℝ≥0∞)).real s := by
  have h1 :
      (μ.withDensity fun x ↦ (fP x : ℝ≥0∞)) s ≤
        ENNReal.ofReal c * (μ.withDensity fun x ↦ (fQ x : ℝ≥0∞)) s := by
    rw [withDensity_apply _ hs, withDensity_apply _ hs, ← lintegral_const_mul' _ _
      ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hs fun x hx ↦ ?_
    calc (fP x : ℝ≥0∞) = ENNReal.ofReal (fP x : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
      _ ≤ ENNReal.ofReal (c * (fQ x : ℝ)) := ENNReal.ofReal_le_ofReal (hle x hx)
      _ = ENNReal.ofReal c * (fQ x : ℝ≥0∞) := by
          rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_coe_nnreal]
  have h2 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at h2
  simpa only [measureReal_def] using h2

/-- Linear comparison `c * (μ.withDensity fQ).real s ≤ (μ.withDensity fP).real s` from a
pointwise lower bound `c * fQ x ≤ fP x` on `s` (`0 ≤ c`). -/
theorem mul_withDensity_real_le_of_forall_ge {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {fP fQ : E → ℝ≥0}
    [IsFiniteMeasure (μ.withDensity fun x ↦ (fP x : ℝ≥0∞))]
    {s : Set E} (hs : MeasurableSet s) {c : ℝ} (hc : 0 ≤ c)
    (hge : ∀ x ∈ s, c * (fQ x : ℝ) ≤ (fP x : ℝ)) :
    c * (μ.withDensity fun x ↦ (fQ x : ℝ≥0∞)).real s ≤
      (μ.withDensity fun x ↦ (fP x : ℝ≥0∞)).real s := by
  have h1 :
      ENNReal.ofReal c * (μ.withDensity fun x ↦ (fQ x : ℝ≥0∞)) s ≤
        (μ.withDensity fun x ↦ (fP x : ℝ≥0∞)) s := by
    rw [withDensity_apply _ hs, withDensity_apply _ hs, ← lintegral_const_mul' _ _
      ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hs fun x hx ↦ ?_
    calc ENNReal.ofReal c * (fQ x : ℝ≥0∞)
        = ENNReal.ofReal (c * (fQ x : ℝ)) := by
          rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_coe_nnreal]
      _ ≤ ENNReal.ofReal (fP x : ℝ) := ENNReal.ofReal_le_ofReal (hge x hx)
      _ = (fP x : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
  have h2 := ENNReal.toReal_mono (measure_ne_top _ _) h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at h2
  simpa only [measureReal_def] using h2

/-- Strict inequality of `withDensity` measures on a nonempty open interval `Set.Ioo a b` on `ℝ`
when `fP x < fQ x` for all `x ∈ Set.Ioo a b`. -/
theorem withDensity_real_lt_of_open_Ioo {fP fQ : ℝ → ℝ≥0}
    (hfP : Measurable fP) (hfQ : Measurable fQ)
    [IsFiniteMeasure (volume.withDensity fun x ↦ (fP x : ℝ≥0∞))]
    [IsFiniteMeasure (volume.withDensity fun x ↦ (fQ x : ℝ≥0∞))]
    {a b : ℝ} (hab : a < b) (hlt : ∀ x ∈ Set.Ioo a b, fP x < fQ x) :
    (volume.withDensity fun x ↦ (fP x : ℝ≥0∞)).real (Set.Ioo a b) <
      (volume.withDensity fun x ↦ (fQ x : ℝ≥0∞)).real (Set.Ioo a b) := by
  set P := volume.withDensity fun x ↦ (fP x : ℝ≥0∞)
  set Q := volume.withDensity fun x ↦ (fQ x : ℝ≥0∞)
  have hP_fin : P (Set.Ioo a b) ≠ ⊤ := measure_ne_top P _
  have hQ_fin : Q (Set.Ioo a b) ≠ ⊤ := measure_ne_top Q _
  have hsum_eq :
      Q (Set.Ioo a b) =
        P (Set.Ioo a b) + ∫⁻ x in Set.Ioo a b, ((fQ x : ℝ≥0∞) - (fP x : ℝ≥0∞)) ∂volume := by
    rw [withDensity_apply _ measurableSet_Ioo, withDensity_apply _ measurableSet_Ioo,
      ← lintegral_add_left' hfP.coe_nnreal_ennreal.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    rw [add_tsub_cancel_of_le (ENNReal.coe_le_coe.mpr (hlt x hx).le)]
  have hpos_int :
      0 < ∫⁻ x in Set.Ioo a b, ((fQ x : ℝ≥0∞) - (fP x : ℝ≥0∞)) ∂volume := by
    refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
    have hae : ∀ᵐ x ∂(volume.restrict (Set.Ioo a b)),
        (fQ x : ℝ≥0∞) - (fP x : ℝ≥0∞) = 0 :=
      (lintegral_eq_zero_iff'
        (hfQ.coe_nnreal_ennreal.sub hfP.coe_nnreal_ennreal).aemeasurable).mp h0
    rw [ae_iff] at hae
    have hsub : {x | ¬ (fQ x : ℝ≥0∞) - (fP x : ℝ≥0∞) = 0} ∩ Set.Ioo a b = Set.Ioo a b := by
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, and_iff_right_iff_imp]
      intro hx
      have hlt' : (fP x : ℝ≥0∞) < (fQ x : ℝ≥0∞) := ENNReal.coe_lt_coe.mpr (hlt x hx)
      exact ne_of_gt (tsub_pos_of_lt hlt')
    rw [Measure.restrict_apply' measurableSet_Ioo, hsub, Real.volume_Ioo,
      ENNReal.ofReal_eq_zero] at hae
    linarith
  have hlt_enn : P (Set.Ioo a b) < Q (Set.Ioo a b) := by
    rw [hsum_eq]
    exact ENNReal.lt_add_right hP_fin hpos_int.ne'
  simpa only [measureReal_def] using (ENNReal.toReal_lt_toReal hP_fin hQ_fin).mpr hlt_enn

/-- Strict inequality of counting-measure `withDensity` measures on `ℤ` when `fP ≤ fQ` on `s`
and `fP k₀ < fQ k₀` at some `k₀ ∈ s`. -/
theorem count_withDensity_real_lt_of_point (fP fQ : ℤ → ℝ≥0)
    [IsFiniteMeasure (Measure.count.withDensity fun k ↦ (fP k : ℝ≥0∞))]
    [IsFiniteMeasure (Measure.count.withDensity fun k ↦ (fQ k : ℝ≥0∞))]
    {s : Set ℤ} (hle : ∀ k ∈ s, fP k ≤ fQ k) {k₀ : ℤ} (hk₀ : k₀ ∈ s) (hlt : fP k₀ < fQ k₀) :
    (Measure.count.withDensity fun k ↦ (fP k : ℝ≥0∞)).real s <
      (Measure.count.withDensity fun k ↦ (fQ k : ℝ≥0∞)).real s := by
  set P := Measure.count.withDensity fun k ↦ (fP k : ℝ≥0∞)
  set Q := Measure.count.withDensity fun k ↦ (fQ k : ℝ≥0∞)
  have hsplit : ∀ (μ : Measure ℤ), μ s = μ {k₀} + μ (s \ {k₀}) := fun μ ↦ by
    rw [← measure_union
        (Set.disjoint_singleton_left.mpr (Set.notMem_sdiff_of_mem (Set.mem_singleton k₀)))
        MeasurableSet.of_discrete,
      Set.singleton_union, Set.insert_sdiff_singleton, Set.insert_eq_of_mem hk₀]
  have hP_sing : P {k₀} = (fP k₀ : ℝ≥0∞) := by
    rw [withDensity_apply _ (measurableSet_singleton k₀), Measure.restrict_singleton,
      lintegral_smul_measure, lintegral_dirac, Measure.count_singleton]
    simp only [one_smul]
  have hQ_sing : Q {k₀} = (fQ k₀ : ℝ≥0∞) := by
    rw [withDensity_apply _ (measurableSet_singleton k₀), Measure.restrict_singleton,
      lintegral_smul_measure, lintegral_dirac, Measure.count_singleton]
    simp only [one_smul]
  have hrest : P (s \ {k₀}) ≤ Q (s \ {k₀}) := by
    rw [withDensity_apply _ MeasurableSet.of_discrete,
      withDensity_apply _ MeasurableSet.of_discrete]
    refine setLIntegral_mono' MeasurableSet.of_discrete fun k hk ↦ ?_
    exact ENNReal.coe_le_coe.mpr (hle k hk.1)
  have hlt_enn : P s < Q s := by
    rw [hsplit P, hsplit Q, hP_sing, hQ_sing]
    exact ENNReal.add_lt_add_of_lt_of_le (measure_ne_top P _) (ENNReal.coe_lt_coe.mpr hlt) hrest
  simpa only [measureReal_def] using
    (ENNReal.toReal_lt_toReal (measure_ne_top P _) (measure_ne_top Q _)).mpr hlt_enn

/-- When `P` is a probability measure on a linear order with `P (Set.Iio x₀) = 0` and `x₀ ≤ x`,
`upperTail P x = 1 - P.real (Set.Ico x₀ x)`. -/
theorem upperTail_eq_one_sub_Ico_of_Iio_zero {E : Type*} [MeasurableSpace E] [LinearOrder E]
    [TopologicalSpace E] [OrderClosedTopology E] [OpensMeasurableSpace E]
    (P : Measure E) [IsProbabilityMeasure P]
    {x₀ x : E} (hIio : P (Set.Iio x₀) = 0) (hx : x₀ ≤ x) :
    upperTail P x = 1 - P.real (Set.Ico x₀ x) := by
  have hunion : Set.Iio x₀ ∪ Set.Ico x₀ x ∪ Set.Ici x = Set.univ := by
    ext y
    simp only [mem_union, mem_Iio, mem_Ico, mem_Ici, mem_univ, iff_true]
    rcases lt_or_ge y x₀ with h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases lt_or_ge y x with h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr h2
  have hdisj1 : Disjoint (Set.Iio x₀) (Set.Ico x₀ x) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1
  have hdisj2 : Disjoint (Set.Iio x₀ ∪ Set.Ico x₀ x) (Set.Ici x) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases h1 with h1 | h1
      · exact not_lt_of_ge (hx.trans h2) h1
      · exact not_lt_of_ge h2 h1.2
  have hmeas : P Set.univ = P (Set.Iio x₀) + P (Set.Ico x₀ x) + P (Set.Ici x) := by
    rw [← hunion, measure_union hdisj2 measurableSet_Ici,
      measure_union hdisj1 measurableSet_Ico]
  rw [measure_univ, hIio, zero_add] at hmeas
  have hreal := congrArg ENNReal.toReal hmeas
  rw [ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)] at hreal
  rw [upperTail_def]
  simp only [measureReal_def]
  linarith

/-- Decomposition `F̄_P(x) F̄_Q(y) - F̄_P(y) F̄_Q(x) = P([x, y)) F̄_Q(y) - Q([x, y)) F̄_P(y)` for
`x ≤ y` on any linear order. -/
theorem upperTail_mul_sub_mul_eq_Ico {E : Type*} [MeasurableSpace E] [LinearOrder E]
    [TopologicalSpace E] [OrderClosedTopology E] [OpensMeasurableSpace E]
    (P Q : Measure E) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {x y : E} (hxy : x ≤ y) :
    upperTail P x * upperTail Q y - upperTail P y * upperTail Q x =
      P.real (Set.Ico x y) * upperTail Q y - Q.real (Set.Ico x y) * upperTail P y := by
  have hsplit : ∀ (μ : Measure E) [IsFiniteMeasure μ],
      upperTail μ x = μ.real (Set.Ico x y) + upperTail μ y := fun μ _ ↦ by
    simp only [upperTail_def, measureReal_def]
    rw [← Set.Ico_union_Ici_eq_Ici hxy,
      measure_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2 (Set.mem_Ico.mp h1).2)
        measurableSet_Ici,
      ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
  rw [hsplit P, hsplit Q]
  ring

end DensityHelpers

/-! ### Private core endpoint-reduction engines -/

section CoreEngines

private lemma volume_withDensity_Iio_eq_zero {f : ℝ → ℝ≥0} {S : Set ℝ}
    (hzero : ∀ x ∉ S, f x = 0) {x₀ : ℝ} (hbot : ∀ x ∈ S, x₀ ≤ x) :
    (volume.withDensity fun x ↦ (f x : ℝ≥0∞)) (Set.Iio x₀) = 0 := by
  rw [withDensity_apply _ measurableSet_Iio]
  refine setLIntegral_eq_zero measurableSet_Iio fun x hx ↦ ?_
  have hxS : x ∉ S := fun hmem ↦ not_lt_of_ge (hbot x hmem) hx
  simp [hzero x hxS]

private lemma volume_withDensity_Ico_eq_Ioo (f : ℝ → ℝ≥0) (a b : ℝ) :
    (volume.withDensity fun x ↦ (f x : ℝ≥0∞)).real (Set.Ico a b) =
      (volume.withDensity fun x ↦ (f x : ℝ≥0∞)).real (Set.Ioo a b) := by
  by_cases hab : a < b
  · have hsing : (volume.withDensity fun x ↦ (f x : ℝ≥0∞)) {a} = 0 := by
      rw [withDensity_apply _ (measurableSet_singleton a), Measure.restrict_singleton,
        lintegral_smul_measure, lintegral_dirac, Real.volume_singleton]
      simp
    simp only [measureReal_def]
    congr 1
    rw [← Set.Ioo_union_left hab,
      measure_union (Set.disjoint_singleton_right.mpr fun h ↦ lt_irrefl a (Set.mem_Ioo.mp h).1)
        (measurableSet_singleton a),
      hsing, add_zero]
  · push Not at hab
    rw [Set.Ico_eq_empty_of_le hab, Set.Ioo_eq_empty_of_le hab]

private lemma volume_withDensity_Ico_eq_Ioo_max (f : ℝ → ℝ≥0) {x₀ x y : ℝ}
    (hIio : (volume.withDensity fun z ↦ (f z : ℝ≥0∞)) (Set.Iio x₀) = 0)
    (hy : x₀ < y) :
    (volume.withDensity fun z ↦ (f z : ℝ≥0∞)).real (Set.Ico x y) =
      (volume.withDensity fun z ↦ (f z : ℝ≥0∞)).real (Set.Ioo (max x x₀) y) := by
  rw [← volume_withDensity_Ico_eq_Ioo]
  rcases le_or_gt x x₀ with hx_le | hx_gt
  · rw [max_eq_right hx_le]
    have hunion : Set.Ico x x₀ ∪ Set.Ico x₀ y = Set.Ico x y :=
      Set.Ico_union_Ico_eq_Ico hx_le hy.le
    have hdisj : Disjoint (Set.Ico x x₀) (Set.Ico x₀ y) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
    have hzero_left : (volume.withDensity fun z ↦ (f z : ℝ≥0∞)) (Set.Ico x x₀) = 0 :=
      measure_mono_null Set.Ico_subset_Iio_self hIio
    simp only [measureReal_def]
    congr 1
    rw [← hunion, measure_union hdisj measurableSet_Ico, hzero_left, zero_add]
  · rw [max_eq_left hx_gt.le]

private lemma mem_S_of_Ioo_right {S : Set ℝ} [S.OrdConnected]
    {x₀ δ : ℝ} (hδ : 0 < δ) (hIoo : Set.Ioo x₀ (x₀ + δ) ⊆ S)
    {x y : ℝ} (hx : x₀ < x) (hxy : x ≤ y) (hy : y ∈ S) :
    x ∈ S := by
  set w := x₀ + min (δ / 2) ((x - x₀) / 2)
  have hw_gt : x₀ < w := by
    have : 0 < min (δ / 2) ((x - x₀) / 2) := lt_min (by linarith) (by linarith)
    dsimp only [w]
    linarith
  have hw_lt_δ : w < x₀ + δ := by
    have : min (δ / 2) ((x - x₀) / 2) ≤ δ / 2 := min_le_left _ _
    dsimp only [w]
    linarith
  have hw_le_x : w ≤ x := by
    have : min (δ / 2) ((x - x₀) / 2) ≤ (x - x₀) / 2 := min_le_right _ _
    dsimp only [w]
    linarith
  exact ‹S.OrdConnected›.out (hIoo ⟨hw_gt, hw_lt_δ⟩) hy ⟨hw_le_x, hxy⟩

private lemma initial_Ioc_of_superlevel_ordConnected_real {ℓ : ℝ → ℝ≥0∞} {S : Set ℝ}
    (hord : ∀ r : ℝ≥0∞, ({x ∈ S | r ≤ ℓ x}).OrdConnected)
    {x₀ δ : ℝ} (hδ : 0 < δ) (hIoo : Set.Ioo x₀ (x₀ + δ) ⊆ S)
    {L : ℝ≥0∞} (hlim : Tendsto ℓ (𝓝[>] x₀) (𝓝 L))
    {r : ℝ≥0∞} (hrL : r ≤ L) {x y : ℝ} (_hx : x ∈ S) (hy : y ∈ S)
    (hx_gt : x₀ < x) (hxy : x ≤ y) (hry : r ≤ ℓ y) :
    r ≤ ℓ x := by
  refine le_of_forall_lt fun c hcr ↦ ?_
  obtain ⟨c', hcc', hc'r⟩ := exists_between hcr
  have hc'L : c' < L := lt_of_lt_of_le hc'r hrL
  have hmem_nhds : ℓ ⁻¹' Set.Ioi c' ∈ 𝓝[>] x₀ :=
    hlim (isOpen_Ioi.mem_nhds hc'L)
  obtain ⟨b', hb', hsub_ε⟩ := (nhdsGT_basis x₀).mem_iff.mp hmem_nhds
  set ε := b' - x₀
  have hε : 0 < ε := sub_pos.mpr hb'
  set δ' := min δ (min ε (x - x₀))
  have hδ' : 0 < δ' := lt_min hδ (lt_min hε (sub_pos.mpr hx_gt))
  set w := x₀ + δ' / 2
  have hw_gt : x₀ < w := by
    dsimp only [w]
    linarith
  have hw_lt_δ : w < x₀ + δ := by
    have : δ' ≤ δ := min_le_left _ _
    dsimp only [w]
    linarith
  have hw_lt_b' : w < b' := by
    have : δ' ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
    dsimp only [w, ε] at this ⊢
    linarith
  have hw_le_x : w ≤ x := by
    have : δ' ≤ x - x₀ := (min_le_right _ _).trans (min_le_right _ _)
    dsimp only [w]
    linarith
  have hwS : w ∈ S := hIoo ⟨hw_gt, hw_lt_δ⟩
  have hcw : c' ≤ ℓ w := (hsub_ε ⟨hw_gt, hw_lt_b'⟩).le
  have hx_mem : x ∈ {z ∈ S | c' ≤ ℓ z} :=
    (hord c').out ⟨hwS, hcw⟩ ⟨hy, hc'r.le.trans hry⟩ ⟨hw_le_x, hxy⟩
  exact lt_of_lt_of_le hcc' hx_mem.2

private lemma tail_antitone_below_one_real {ℓ : ℝ → ℝ≥0∞} {S : Set ℝ}
    (hord : ∀ r : ℝ≥0∞, ({x ∈ S | r ≤ ℓ x}).OrdConnected)
    {x₀ δ : ℝ} (hδ : 0 < δ) (hIoo : Set.Ioo x₀ (x₀ + δ) ⊆ S)
    {L : ℝ≥0∞} (hlim : Tendsto ℓ (𝓝[>] x₀) (𝓝 L)) (hL : 1 ≤ L)
    {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) (hx_gt : x₀ < x) (hxy : x ≤ y)
    (hx_lt1 : ℓ x < 1) :
    ℓ y ≤ ℓ x := by
  by_contra hgt
  push Not at hgt
  by_cases hy1 : ℓ y ≤ 1
  · exact not_lt_of_ge (initial_Ioc_of_superlevel_ordConnected_real hord hδ hIoo hlim
      (hy1.trans hL) hx hy hx_gt hxy le_rfl) hgt
  · push Not at hy1
    exact not_lt_of_ge (initial_Ioc_of_superlevel_ordConnected_real hord hδ hIoo hlim
      hL hx hy hx_gt hxy hy1.le) hx_lt1

private lemma endpoint_criterion_real_of_superlevel_ordConnected {fP fQ : ℝ → ℝ≥0}
    (hfP : Measurable fP) (hfQ : Measurable fQ)
    [IsProbabilityMeasure (volume.withDensity fun x ↦ (fP x : ℝ≥0∞))]
    [IsProbabilityMeasure (volume.withDensity fun x ↦ (fQ x : ℝ≥0∞))]
    [S_ord : (supportUnion fP fQ).OrdConnected]
    {x₀ δ : ℝ} (hbot : ∀ x ∈ supportUnion fP fQ, x₀ ≤ x)
    (hδ : 0 < δ) (hIoo : Set.Ioo x₀ (x₀ + δ) ⊆ supportUnion fP fQ)
    (hord : ∀ r : ℝ≥0∞, ({x ∈ supportUnion fP fQ | r ≤ densityRatio fP fQ x}).OrdConnected)
    {L : ℝ≥0∞} (hlim : Tendsto (densityRatio fP fQ) (𝓝[>] x₀) (𝓝 L)) :
    (StochLe (volume.withDensity fun x ↦ (fP x : ℝ≥0∞))
        (volume.withDensity fun x ↦ (fQ x : ℝ≥0∞)) ↔
      HazardRateOrderLe (volume.withDensity fun x ↦ (fP x : ℝ≥0∞))
        (volume.withDensity fun x ↦ (fQ x : ℝ≥0∞))) ∧
    (StochLe (volume.withDensity fun x ↦ (fP x : ℝ≥0∞))
        (volume.withDensity fun x ↦ (fQ x : ℝ≥0∞)) ↔ 1 ≤ L) := by
  set P := volume.withDensity fun x ↦ (fP x : ℝ≥0∞)
  set Q := volume.withDensity fun x ↦ (fQ x : ℝ≥0∞)
  set S := supportUnion fP fQ
  set ℓ := densityRatio fP fQ
  have hzero : ∀ x ∉ S, fP x = 0 ∧ fQ x = 0 := by
    intro x hxS
    simp only [S, mem_supportUnion_iff, not_or, not_lt, nonpos_iff_eq_zero] at hxS
    exact hxS
  have hP_Iio : P (Set.Iio x₀) = 0 :=
    volume_withDensity_Iio_eq_zero (fun x hx ↦ (hzero x hx).1) hbot
  have hQ_Iio : Q (Set.Iio x₀) = 0 :=
    volume_withDensity_Iio_eq_zero (fun x hx ↦ (hzero x hx).2) hbot
  have hL_imp_sto : 1 ≤ L → StochLe P Q := by
    intro hL
    rw [stochLe_def]
    intro x
    rcases le_or_gt x x₀ with hx_le | hx_gt
    · have hPI : P (Set.Iio x) = 0 := measure_mono_null (Set.Iio_subset_Iio hx_le) hP_Iio
      have hQI : Q (Set.Iio x) = 0 := measure_mono_null (Set.Iio_subset_Iio hx_le) hQ_Iio
      rw [upperTail_eq_one_sub_Ico_of_Iio_zero P hPI le_rfl,
        upperTail_eq_one_sub_Ico_of_Iio_zero Q hQI le_rfl]
      simp
    · by_cases hxS : x ∈ S
      · by_cases hx1 : 1 ≤ ℓ x
        · rw [upperTail_eq_one_sub_Ico_of_Iio_zero P hP_Iio hx_gt.le,
            upperTail_eq_one_sub_Ico_of_Iio_zero Q hQ_Iio hx_gt.le,
            volume_withDensity_Ico_eq_Ioo fP x₀ x,
            volume_withDensity_Ico_eq_Ioo fQ x₀ x]
          have hle_Ioo : Q.real (Set.Ioo x₀ x) ≤ P.real (Set.Ioo x₀ x) := by
            refine withDensity_real_le_of_forall_le measurableSet_Ioo fun z hz ↦ ?_
            have hzS : z ∈ S := mem_S_of_Ioo_right hδ hIoo hz.1 hz.2.le hxS
            have hz1 : 1 ≤ ℓ z := initial_Ioc_of_superlevel_ordConnected_real hord hδ hIoo hlim
              hL hzS hxS hz.1 hz.2.le hx1
            exact (one_le_densityRatio_iff hzS).mp hz1
          linarith
        · push Not at hx1
          rw [upperTail_def]
          refine withDensity_real_le_of_forall_le measurableSet_Ici fun y hy ↦ ?_
          by_cases hyS : y ∈ S
          · have hy_lt1 : ℓ y < 1 :=
              (tail_antitone_below_one_real hord hδ hIoo hlim hL hxS hyS hx_gt hy hx1).trans_lt hx1
            exact ((densityRatio_lt_one_iff hyS).mp hy_lt1).le
          · simp [(hzero y hyS).1, (hzero y hyS).2]
      · rw [upperTail_def]
        refine withDensity_real_le_of_forall_le measurableSet_Ici fun y hy ↦ ?_
        have hyS : y ∉ S := fun hy_mem ↦ hxS (mem_S_of_Ioo_right hδ hIoo hx_gt hy hy_mem)
        simp [(hzero y hyS).1, (hzero y hyS).2]
  have hsto_imp_L : StochLe P Q → 1 ≤ L := by
    intro hsto
    rw [stochLe_def] at hsto
    by_contra hL
    push Not at hL
    obtain ⟨b', hb', hsub_ε⟩ := (nhdsGT_basis x₀).mem_iff.mp (hlim (isOpen_Iio.mem_nhds hL))
    set ε := b' - x₀
    have hε : 0 < ε := sub_pos.mpr hb'
    set b := x₀ + min δ ε
    have hb_gt : x₀ < b := by
      have : 0 < min δ ε := lt_min hδ hε
      dsimp only [b]
      linarith
    have hlt_Ioo : P.real (Set.Ioo x₀ b) < Q.real (Set.Ioo x₀ b) := by
      refine withDensity_real_lt_of_open_Ioo hfP hfQ hb_gt fun z hz ↦ ?_
      have hzS : z ∈ S := by
        refine hIoo ⟨hz.1, ?_⟩
        have hmin := min_le_left δ ε
        have hzb := hz.2
        dsimp only [b] at hzb
        linarith
      have hlt_b' : z < b' := by
        have hmin := min_le_right δ ε
        have hzb := hz.2
        dsimp only [b, ε] at hzb hmin
        linarith
      have hzl : ℓ z < 1 := hsub_ε ⟨hz.1, hlt_b'⟩
      exact (densityRatio_lt_one_iff hzS).mp hzl
    have hlt_Ico : P.real (Set.Ico x₀ b) < Q.real (Set.Ico x₀ b) := by
      rw [volume_withDensity_Ico_eq_Ioo fP x₀ b, volume_withDensity_Ico_eq_Ioo fQ x₀ b]
      exact hlt_Ioo
    have htail_lt : upperTail Q b < upperTail P b := by
      rw [upperTail_eq_one_sub_Ico_of_Iio_zero P hP_Iio hb_gt.le,
        upperTail_eq_one_sub_Ico_of_Iio_zero Q hQ_Iio hb_gt.le]
      linarith
    exact not_lt_of_ge (hsto b) htail_lt
  have hsto_imp_hr : StochLe P Q → HazardRateOrderLe P Q := by
    intro hsto
    have hL : 1 ≤ L := hsto_imp_L hsto
    rw [stochLe_def] at hsto
    rw [hazardRateOrderLe_def]
    refine ⟨fun x hQx ↦ le_antisymm ((hsto x).trans hQx.le) (upperTail_nonneg P x), ?_⟩
    intro x hx y hy hxy
    have hQx_pos : 0 < upperTail Q x := hx
    have hQy_pos : 0 < upperTail Q y := hy
    dsimp only
    rw [div_le_div_iff₀ hQy_pos hQx_pos]
    have hdiff := upperTail_mul_sub_mul_eq_Ico P Q hxy
    suffices hgoal : Q.real (Set.Ico x y) * upperTail P y ≤ P.real (Set.Ico x y) * upperTail Q y by
      linarith
    rcases le_or_gt y x₀ with hy_le | hy_gt
    · have hsub_Iio : Set.Ico x y ⊆ Set.Iio x₀ := fun z hz ↦ hz.2.trans_le hy_le
      have hP0 : P.real (Set.Ico x y) = 0 := by
        simp [measureReal_def, measure_mono_null hsub_Iio hP_Iio]
      have hQ0 : Q.real (Set.Ico x y) = 0 := by
        simp [measureReal_def, measure_mono_null hsub_Iio hQ_Iio]
      rw [hP0, hQ0]
      simp
    · by_cases hyS : y ∈ S
      · by_cases hy1 : 1 ≤ ℓ y
        · have hIco_le : Q.real (Set.Ico x y) ≤ P.real (Set.Ico x y) := by
            rw [volume_withDensity_Ico_eq_Ioo_max fQ hQ_Iio hy_gt,
              volume_withDensity_Ico_eq_Ioo_max fP hP_Iio hy_gt]
            refine withDensity_real_le_of_forall_le measurableSet_Ioo fun z hz ↦ ?_
            have hz_gt : x₀ < z := (le_max_right x x₀).trans_lt hz.1
            have hzS : z ∈ S := mem_S_of_Ioo_right hδ hIoo hz_gt hz.2.le hyS
            have hz1 : 1 ≤ ℓ z := initial_Ioc_of_superlevel_ordConnected_real hord hδ hIoo hlim
              hL hzS hyS hz_gt hz.2.le hy1
            exact (one_le_densityRatio_iff hzS).mp hz1
          exact mul_le_mul hIco_le (hsto y) (upperTail_nonneg P y) measureReal_nonneg
        · push Not at hy1
          set c : ℝ := (ℓ y).toReal
          have hc_nonneg : 0 ≤ c := ENNReal.toReal_nonneg
          have hly_ne_top : ℓ y ≠ ⊤ := ne_top_of_lt (hy1.trans_le le_top)
          have hIco_bound : c * Q.real (Set.Ico x y) ≤ P.real (Set.Ico x y) := by
            rw [volume_withDensity_Ico_eq_Ioo_max fQ hQ_Iio hy_gt,
              volume_withDensity_Ico_eq_Ioo_max fP hP_Iio hy_gt]
            refine mul_withDensity_real_le_of_forall_ge (E := ℝ) (μ := volume)
              (fP := fP) (fQ := fQ) measurableSet_Ioo hc_nonneg fun z hz ↦ ?_
            have hz_gt : x₀ < z := (le_max_right x x₀).trans_lt hz.1
            have hzS : z ∈ S := mem_S_of_Ioo_right hδ hIoo hz_gt hz.2.le hyS
            have hly_le_lz : ℓ y ≤ ℓ z :=
              initial_Ioc_of_superlevel_ordConnected_real hord hδ hIoo hlim
                (hy1.le.trans hL) hzS hyS hz_gt hz.2.le le_rfl
            rcases eq_or_ne (fQ z) 0 with hQz0 | hQz_ne
            · simp [hQz0]
            · have hQz_pos : (0 : ℝ) < fQ z := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hQz_ne)
              have hdiv : c ≤ (fP z : ℝ) / (fQ z : ℝ) := by
                have h1 := (ENNReal.toReal_le_toReal hly_ne_top
                  (by dsimp only [ℓ]
                      rw [densityRatio_of_pos (pos_iff_ne_zero.mpr hQz_ne)]
                      exact ENNReal.ofReal_ne_top)).mpr hly_le_lz
                dsimp only [ℓ] at h1
                rw [densityRatio_of_pos (pos_iff_ne_zero.mpr hQz_ne),
                  ENNReal.toReal_ofReal (by positivity)] at h1
                exact h1
              exact (le_div_iff₀ hQz_pos).mp hdiv
          have htail_bound : upperTail P y ≤ c * upperTail Q y := by
            rw [upperTail_def]
            refine withDensity_real_le_mul_of_forall_le (E := ℝ) (μ := volume)
              measurableSet_Ici hc_nonneg fun z hz ↦ ?_
            by_cases hzS : z ∈ S
            · have hlz_le_ly : ℓ z ≤ ℓ y :=
                tail_antitone_below_one_real hord hδ hIoo hlim hL hyS hzS hy_gt hz hy1
              have hlz_ne_top : ℓ z ≠ ⊤ := ne_top_of_lt ((hlz_le_ly.trans_lt hy1).trans_le le_top)
              rcases eq_or_ne (fQ z) 0 with hQz0 | hQz_ne
              · have hPz0 : fP z = 0 := by
                  by_contra hPz_ne
                  exact hlz_ne_top (densityRatio_pos_zero (pos_iff_ne_zero.mpr hPz_ne) hQz0)
                simp [hPz0, hQz0]
              · have hQz_pos : (0 : ℝ) < fQ z := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hQz_ne)
                have hdiv : (fP z : ℝ) / (fQ z : ℝ) ≤ c := by
                  have h1 := (ENNReal.toReal_le_toReal hlz_ne_top hly_ne_top).mpr hlz_le_ly
                  dsimp only [ℓ, c] at h1
                  rw [densityRatio_of_pos (pos_iff_ne_zero.mpr hQz_ne),
                    ENNReal.toReal_ofReal (by positivity)] at h1
                  exact h1
                exact (div_le_iff₀ hQz_pos).mp hdiv
            · simp [(hzero z hzS).1, (hzero z hzS).2]
          calc Q.real (Set.Ico x y) * upperTail P y
              ≤ Q.real (Set.Ico x y) * (c * upperTail Q y) :=
                mul_le_mul_of_nonneg_left htail_bound measureReal_nonneg
            _ = (c * Q.real (Set.Ico x y)) * upperTail Q y := by ring
            _ ≤ P.real (Set.Ico x y) * upperTail Q y :=
                mul_le_mul_of_nonneg_right hIco_bound (upperTail_nonneg Q y)
      · have hP_tail0 : upperTail P y = 0 := by
          rw [upperTail_def]
          simp only [measureReal_def]
          have h0 : P (Set.Ici y) = 0 := by
            rw [withDensity_apply _ measurableSet_Ici]
            refine setLIntegral_eq_zero measurableSet_Ici fun z hz ↦ ?_
            have hzS : z ∉ S := fun hz_mem ↦ hyS (mem_S_of_Ioo_right hδ hIoo hy_gt hz hz_mem)
            simp [(hzero z hzS).1]
          simp [h0]
        rw [hP_tail0, mul_zero]
        exact mul_nonneg measureReal_nonneg (upperTail_nonneg Q y)
  exact ⟨⟨hsto_imp_hr, fun hhr ↦ hhr.stochLe_real⟩, ⟨hsto_imp_L, hL_imp_sto⟩⟩

private lemma count_withDensity_Iio_eq_zero {f : ℤ → ℝ≥0} {S : Set ℤ}
    (hzero : ∀ k ∉ S, f k = 0) {x₀ : ℤ} (hbot : ∀ k ∈ S, x₀ ≤ k) :
    (Measure.count.withDensity fun k ↦ (f k : ℝ≥0∞)) (Set.Iio x₀) = 0 := by
  rw [withDensity_apply _ MeasurableSet.of_discrete]
  refine setLIntegral_eq_zero MeasurableSet.of_discrete fun k hk ↦ ?_
  have hk_lt : k < x₀ := hk
  have hkS : k ∉ S := fun hmem ↦ not_lt_of_ge (hbot k hmem) hk_lt
  simp [hzero k hkS]

private lemma tail_antitone_below_one_int {ℓ : ℤ → ℝ≥0∞} {S : Set ℤ}
    (hord : ∀ r : ℝ≥0∞, ({k ∈ S | r ≤ ℓ k}).OrdConnected)
    {x₀ : ℤ} (hx₀ : x₀ ∈ S) (h1 : 1 ≤ ℓ x₀)
    {k m : ℤ} (_hk : k ∈ S) (hm : m ∈ S) (hxk : x₀ ≤ k) (hkm : k ≤ m)
    (hk_lt1 : ℓ k < 1) :
    ℓ m ≤ ℓ k := by
  by_contra hgt
  push Not at hgt
  by_cases hm1 : ℓ m ≤ 1
  · have hmem := (hord (ℓ m)).out ⟨hx₀, hm1.trans h1⟩ ⟨hm, le_rfl⟩ ⟨hxk, hkm⟩
    exact not_lt_of_ge hmem.2 hgt
  · push Not at hm1
    have hmem := (hord 1).out ⟨hx₀, h1⟩ ⟨hm, hm1.le⟩ ⟨hxk, hkm⟩
    exact not_lt_of_ge hmem.2 hk_lt1

private lemma endpoint_criterion_int_of_superlevel_ordConnected {fP fQ : ℤ → ℝ≥0}
    [IsProbabilityMeasure (Measure.count.withDensity fun k ↦ (fP k : ℝ≥0∞))]
    [IsProbabilityMeasure (Measure.count.withDensity fun k ↦ (fQ k : ℝ≥0∞))]
    [S_ord : (supportUnion fP fQ).OrdConnected]
    {x₀ : ℤ} (hx₀ : x₀ ∈ supportUnion fP fQ) (hbot : ∀ k ∈ supportUnion fP fQ, x₀ ≤ k)
    (hord : ∀ r : ℝ≥0∞, ({k ∈ supportUnion fP fQ | r ≤ densityRatio fP fQ k}).OrdConnected) :
    (StochLe (Measure.count.withDensity fun k ↦ (fP k : ℝ≥0∞))
        (Measure.count.withDensity fun k ↦ (fQ k : ℝ≥0∞)) ↔
      HazardRateOrderLe (Measure.count.withDensity fun k ↦ (fP k : ℝ≥0∞))
        (Measure.count.withDensity fun k ↦ (fQ k : ℝ≥0∞))) ∧
    (StochLe (Measure.count.withDensity fun k ↦ (fP k : ℝ≥0∞))
        (Measure.count.withDensity fun k ↦ (fQ k : ℝ≥0∞)) ↔
      1 ≤ densityRatio fP fQ x₀) := by
  set P := Measure.count.withDensity fun k ↦ (fP k : ℝ≥0∞)
  set Q := Measure.count.withDensity fun k ↦ (fQ k : ℝ≥0∞)
  set S := supportUnion fP fQ
  set ℓ := densityRatio fP fQ
  have hzero : ∀ k ∉ S, fP k = 0 ∧ fQ k = 0 := by
    intro k hkS
    simp only [S, mem_supportUnion_iff, not_or, not_lt, nonpos_iff_eq_zero] at hkS
    exact hkS
  have hP_Iio : P (Set.Iio x₀) = 0 :=
    count_withDensity_Iio_eq_zero (fun k hk ↦ (hzero k hk).1) hbot
  have hQ_Iio : Q (Set.Iio x₀) = 0 :=
    count_withDensity_Iio_eq_zero (fun k hk ↦ (hzero k hk).2) hbot
  have hx_imp_sto : 1 ≤ ℓ x₀ → StochLe P Q := by
    intro h1
    rw [stochLe_def]
    intro k
    rcases le_or_gt k x₀ with hk_le | hk_gt
    · have hPI : P (Set.Iio k) = 0 := measure_mono_null (Set.Iio_subset_Iio hk_le) hP_Iio
      have hQI : Q (Set.Iio k) = 0 := measure_mono_null (Set.Iio_subset_Iio hk_le) hQ_Iio
      rw [upperTail_eq_one_sub_Ico_of_Iio_zero P hPI le_rfl,
        upperTail_eq_one_sub_Ico_of_Iio_zero Q hQI le_rfl]
      simp
    · by_cases hkS : k ∈ S
      · by_cases hk1 : 1 ≤ ℓ k
        · rw [upperTail_eq_one_sub_Ico_of_Iio_zero P hP_Iio hk_gt.le,
            upperTail_eq_one_sub_Ico_of_Iio_zero Q hQ_Iio hk_gt.le]
          have hle_Ico : Q.real (Set.Ico x₀ k) ≤ P.real (Set.Ico x₀ k) := by
            refine withDensity_real_le_of_forall_le MeasurableSet.of_discrete fun n hn ↦ ?_
            have hnS : n ∈ S := ‹S.OrdConnected›.out hx₀ hkS ⟨hn.1, hn.2.le⟩
            have hn1 : 1 ≤ ℓ n :=
              ((hord 1).out ⟨hx₀, h1⟩ ⟨hkS, hk1⟩ ⟨hn.1, hn.2.le⟩).2
            exact (one_le_densityRatio_iff hnS).mp hn1
          linarith
        · push Not at hk1
          rw [upperTail_def]
          refine withDensity_real_le_of_forall_le MeasurableSet.of_discrete fun m hm ↦ ?_
          by_cases hmS : m ∈ S
          · have hm_lt1 : ℓ m < 1 :=
              (tail_antitone_below_one_int hord hx₀ h1 hkS hmS hk_gt.le hm hk1).trans_lt hk1
            exact ((densityRatio_lt_one_iff hmS).mp hm_lt1).le
          · simp [(hzero m hmS).1, (hzero m hmS).2]
      · rw [upperTail_def]
        refine withDensity_real_le_of_forall_le MeasurableSet.of_discrete fun m hm ↦ ?_
        have hmS : m ∉ S := fun hm_mem ↦ hkS (‹S.OrdConnected›.out hx₀ hm_mem ⟨hk_gt.le, hm⟩)
        simp [(hzero m hmS).1, (hzero m hmS).2]
  have hsto_imp_x : StochLe P Q → 1 ≤ ℓ x₀ := by
    intro hsto
    rw [stochLe_def] at hsto
    by_contra h1
    push Not at h1
    have hlt_pt : fP x₀ < fQ x₀ := (densityRatio_lt_one_iff hx₀).mp h1
    have hlt_Ico : P.real (Set.Ico x₀ (x₀ + 1)) < Q.real (Set.Ico x₀ (x₀ + 1)) :=
      count_withDensity_real_lt_of_point _ _ (fun n hn ↦ by
        have hn_mem := Set.mem_Ico.mp hn
        have hneq : n = x₀ := by omega
        subst hneq
        exact hlt_pt.le) (Set.left_mem_Ico.mpr (by omega)) hlt_pt
    have htail_lt : upperTail Q (x₀ + 1) < upperTail P (x₀ + 1) := by
      rw [upperTail_eq_one_sub_Ico_of_Iio_zero P hP_Iio (by omega),
        upperTail_eq_one_sub_Ico_of_Iio_zero Q hQ_Iio (by omega)]
      linarith
    exact not_lt_of_ge (hsto (x₀ + 1)) htail_lt
  have hsto_imp_hr : StochLe P Q → HazardRateOrderLe P Q := by
    intro hsto
    have h1 : 1 ≤ ℓ x₀ := hsto_imp_x hsto
    rw [stochLe_def] at hsto
    rw [hazardRateOrderLe_def]
    refine ⟨fun k hQk ↦ le_antisymm ((hsto k).trans hQk.le) (upperTail_nonneg P k), ?_⟩
    intro k hk m hm hkm
    have hQk_pos : 0 < upperTail Q k := hk
    have hQm_pos : 0 < upperTail Q m := hm
    dsimp only
    rw [div_le_div_iff₀ hQm_pos hQk_pos]
    have hdiff := upperTail_mul_sub_mul_eq_Ico P Q hkm
    suffices hgoal : Q.real (Set.Ico k m) * upperTail P m ≤ P.real (Set.Ico k m) * upperTail Q m by
      linarith
    rcases le_or_gt m x₀ with hm_le | hm_gt
    · have hsub_Iio : Set.Ico k m ⊆ Set.Iio x₀ := fun z hz ↦ hz.2.trans_le hm_le
      have hP0 : P.real (Set.Ico k m) = 0 := by
        simp [measureReal_def, measure_mono_null hsub_Iio hP_Iio]
      have hQ0 : Q.real (Set.Ico k m) = 0 := by
        simp [measureReal_def, measure_mono_null hsub_Iio hQ_Iio]
      rw [hP0, hQ0]
      simp
    · by_cases hmS : m ∈ S
      · by_cases hm1 : 1 ≤ ℓ m
        · have hIco_le : Q.real (Set.Ico k m) ≤ P.real (Set.Ico k m) := by
            refine withDensity_real_le_of_forall_le MeasurableSet.of_discrete fun n hn ↦ ?_
            by_cases hn_lt : n < x₀
            · simp [(hzero n (fun hmem ↦ not_lt_of_ge (hbot n hmem) hn_lt)).1,
                (hzero n (fun hmem ↦ not_lt_of_ge (hbot n hmem) hn_lt)).2]
            · push Not at hn_lt
              have hnS : n ∈ S := ‹S.OrdConnected›.out hx₀ hmS ⟨hn_lt, hn.2.le⟩
              have hn1 : 1 ≤ ℓ n :=
                ((hord 1).out ⟨hx₀, h1⟩ ⟨hmS, hm1⟩ ⟨hn_lt, hn.2.le⟩).2
              exact (one_le_densityRatio_iff hnS).mp hn1
          exact mul_le_mul hIco_le (hsto m) (upperTail_nonneg P m) measureReal_nonneg
        · push Not at hm1
          set c : ℝ := (ℓ m).toReal
          have hc_nonneg : 0 ≤ c := ENNReal.toReal_nonneg
          have hlm_ne_top : ℓ m ≠ ⊤ := ne_top_of_lt (hm1.trans_le le_top)
          have hIco_bound : c * Q.real (Set.Ico k m) ≤ P.real (Set.Ico k m) := by
            refine mul_withDensity_real_le_of_forall_ge (E := ℤ) (μ := Measure.count)
              (fP := fP) (fQ := fQ) MeasurableSet.of_discrete hc_nonneg fun n hn ↦ ?_
            by_cases hn_lt : n < x₀
            · simp [(hzero n (fun hmem ↦ not_lt_of_ge (hbot n hmem) hn_lt)).1,
                (hzero n (fun hmem ↦ not_lt_of_ge (hbot n hmem) hn_lt)).2]
            · push Not at hn_lt
              have hnS : n ∈ S := ‹S.OrdConnected›.out hx₀ hmS ⟨hn_lt, hn.2.le⟩
              have hlm_le_ln : ℓ m ≤ ℓ n :=
                ((hord (ℓ m)).out ⟨hx₀, hm1.le.trans h1⟩ ⟨hmS, le_rfl⟩ ⟨hn_lt, hn.2.le⟩).2
              rcases eq_or_ne (fQ n) 0 with hQn0 | hQn_ne
              · simp [hQn0]
              · have hQn_pos : (0 : ℝ) < fQ n := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hQn_ne)
                have hdiv : c ≤ (fP n : ℝ) / (fQ n : ℝ) := by
                  have h2 := (ENNReal.toReal_le_toReal hlm_ne_top
                    (by dsimp only [ℓ]
                        rw [densityRatio_of_pos (pos_iff_ne_zero.mpr hQn_ne)]
                        exact ENNReal.ofReal_ne_top)).mpr hlm_le_ln
                  dsimp only [ℓ] at h2
                  rw [densityRatio_of_pos (pos_iff_ne_zero.mpr hQn_ne),
                    ENNReal.toReal_ofReal (by positivity)] at h2
                  exact h2
                exact (le_div_iff₀ hQn_pos).mp hdiv
          have htail_bound : upperTail P m ≤ c * upperTail Q m := by
            rw [upperTail_def]
            refine withDensity_real_le_mul_of_forall_le (E := ℤ) (μ := Measure.count)
              MeasurableSet.of_discrete hc_nonneg fun z hz ↦ ?_
            by_cases hzS : z ∈ S
            · have hlz_le_lm : ℓ z ≤ ℓ m :=
                tail_antitone_below_one_int hord hx₀ h1 hmS hzS hm_gt.le hz hm1
              have hlz_ne_top : ℓ z ≠ ⊤ := ne_top_of_lt ((hlz_le_lm.trans_lt hm1).trans_le le_top)
              rcases eq_or_ne (fQ z) 0 with hQz0 | hQz_ne
              · have hPz0 : fP z = 0 := by
                  by_contra hPz_ne
                  exact hlz_ne_top (densityRatio_pos_zero (pos_iff_ne_zero.mpr hPz_ne) hQz0)
                simp [hPz0, hQz0]
              · have hQz_pos : (0 : ℝ) < fQ z := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hQz_ne)
                have hdiv : (fP z : ℝ) / (fQ z : ℝ) ≤ c := by
                  have h2 := (ENNReal.toReal_le_toReal hlz_ne_top hlm_ne_top).mpr hlz_le_lm
                  dsimp only [ℓ, c] at h2
                  rw [densityRatio_of_pos (pos_iff_ne_zero.mpr hQz_ne),
                    ENNReal.toReal_ofReal (by positivity)] at h2
                  exact h2
                exact (div_le_iff₀ hQz_pos).mp hdiv
            · simp [(hzero z hzS).1, (hzero z hzS).2]
          calc Q.real (Set.Ico k m) * upperTail P m
              ≤ Q.real (Set.Ico k m) * (c * upperTail Q m) :=
                mul_le_mul_of_nonneg_left htail_bound measureReal_nonneg
            _ = (c * Q.real (Set.Ico k m)) * upperTail Q m := by ring
            _ ≤ P.real (Set.Ico k m) * upperTail Q m :=
                mul_le_mul_of_nonneg_right hIco_bound (upperTail_nonneg Q m)
      · have hP_tail0 : upperTail P m = 0 := by
          rw [upperTail_def]
          simp only [measureReal_def]
          have h0 : P (Set.Ici m) = 0 := by
            rw [withDensity_apply _ MeasurableSet.of_discrete]
            refine setLIntegral_eq_zero MeasurableSet.of_discrete fun z hz ↦ ?_
            have hzS : z ∉ S := fun hz_mem ↦ hmS (‹S.OrdConnected›.out hx₀ hz_mem ⟨hm_gt.le, hz⟩)
            simp [(hzero z hzS).1]
          simp [h0]
        rw [hP_tail0, mul_zero]
        exact mul_nonneg measureReal_nonneg (upperTail_nonneg Q m)
  exact ⟨⟨hsto_imp_hr, fun hhr ↦ hhr.stochLe_int⟩, ⟨hsto_imp_x, hx_imp_sto⟩⟩

end CoreEngines

/-! ### Theorem 2.1 -/

section Theorem21

/-- **Unimodal likelihood-ratio endpoint criterion (continuous case)**: when `P` and `Q` are
probability measures on `ℝ` with measurable densities `fP, fQ` whose support union
`S = supportUnion fP fQ` is an interval with finite left endpoint `x_*` and `ℓ = densityRatio fP fQ`
is unimodal on `S` with right limit `L` at `x_*`, we have `P ≤_st Q ↔ P ≤_hr Q ↔ 1 ≤ L`. -/
theorem thm_unimodal_criterion_real {fP fQ : ℝ → ℝ≥0}
    (hfP : Measurable fP) (hfQ : Measurable fQ)
    [IsProbabilityMeasure (volume.withDensity fun x ↦ (fP x : ℝ≥0∞))]
    [IsProbabilityMeasure (volume.withDensity fun x ↦ (fQ x : ℝ≥0∞))]
    [(supportUnion fP fQ).OrdConnected]
    {x₀ δ : ℝ} (hbot : ∀ x ∈ supportUnion fP fQ, x₀ ≤ x)
    (hδ : 0 < δ) (hIoo : Set.Ioo x₀ (x₀ + δ) ⊆ supportUnion fP fQ)
    (huni : IsUnimodalOn (densityRatio fP fQ) (supportUnion fP fQ))
    {L : ℝ≥0∞} (hlim : Tendsto (densityRatio fP fQ) (𝓝[>] x₀) (𝓝 L)) :
    (StochLe (volume.withDensity fun x ↦ (fP x : ℝ≥0∞))
        (volume.withDensity fun x ↦ (fQ x : ℝ≥0∞)) ↔
      HazardRateOrderLe (volume.withDensity fun x ↦ (fP x : ℝ≥0∞))
        (volume.withDensity fun x ↦ (fQ x : ℝ≥0∞))) ∧
    (StochLe (volume.withDensity fun x ↦ (fP x : ℝ≥0∞))
        (volume.withDensity fun x ↦ (fQ x : ℝ≥0∞)) ↔ 1 ≤ L) :=
  endpoint_criterion_real_of_superlevel_ordConnected hfP hfQ hbot hδ hIoo
    (fun r ↦ huni.ordConnected_preimage_Ici r) hlim

/-- **Unimodal likelihood-ratio endpoint criterion (existential right-limit form)**: under the
unimodality hypothesis on `S`, the right limit `ℓ(x_*+) ∈ [0, ∞]` exists automatically and
characterizes both `P ≤_st Q` and `P ≤_hr Q`. -/
theorem thm_unimodal_criterion_real_exists_limit {fP fQ : ℝ → ℝ≥0}
    (hfP : Measurable fP) (hfQ : Measurable fQ)
    [IsProbabilityMeasure (volume.withDensity fun x ↦ (fP x : ℝ≥0∞))]
    [IsProbabilityMeasure (volume.withDensity fun x ↦ (fQ x : ℝ≥0∞))]
    [(supportUnion fP fQ).OrdConnected]
    {x₀ δ : ℝ} (hbot : ∀ x ∈ supportUnion fP fQ, x₀ ≤ x)
    (hδ : 0 < δ) (hIoo : Set.Ioo x₀ (x₀ + δ) ⊆ supportUnion fP fQ)
    (huni : IsUnimodalOn (densityRatio fP fQ) (supportUnion fP fQ)) :
    (StochLe (volume.withDensity fun x ↦ (fP x : ℝ≥0∞))
        (volume.withDensity fun x ↦ (fQ x : ℝ≥0∞)) ↔
      HazardRateOrderLe (volume.withDensity fun x ↦ (fP x : ℝ≥0∞))
        (volume.withDensity fun x ↦ (fQ x : ℝ≥0∞))) ∧
    (StochLe (volume.withDensity fun x ↦ (fP x : ℝ≥0∞))
        (volume.withDensity fun x ↦ (fQ x : ℝ≥0∞)) ↔
      ∃ L : ℝ≥0∞, Tendsto (densityRatio fP fQ) (𝓝[>] x₀) (𝓝 L) ∧ 1 ≤ L) := by
  obtain ⟨L, hlim⟩ := huni.exists_tendsto_nhdsGT_ennreal ⟨δ, hδ, hIoo⟩
  have hmain := thm_unimodal_criterion_real hfP hfQ hbot hδ hIoo huni hlim
  refine ⟨hmain.1, hmain.2.trans ⟨fun hL ↦ ⟨L, hlim, hL⟩, ?_⟩⟩
  rintro ⟨L', hlim', hL'⟩
  have hEq : L = L' := tendsto_nhds_unique hlim hlim'
  exact hEq ▸ hL'

/-- **Unimodal likelihood-ratio endpoint criterion (discrete case)**: when `P` and `Q` are
probability measures on `ℤ` whose support union `S = supportUnion fP fQ` is an integer interval
with least element `x_* ∈ S` and `ℓ = densityRatio fP fQ` is unimodal on `S`, we have
`P ≤_st Q ↔ P ≤_hr Q ↔ 1 ≤ ℓ(x_*)`. -/
theorem thm_unimodal_criterion_int (fP fQ : ℤ → ℝ≥0)
    [IsProbabilityMeasure (Measure.count.withDensity fun k ↦ (fP k : ℝ≥0∞))]
    [IsProbabilityMeasure (Measure.count.withDensity fun k ↦ (fQ k : ℝ≥0∞))]
    [(supportUnion fP fQ).OrdConnected]
    {x₀ : ℤ} (hx₀ : x₀ ∈ supportUnion fP fQ) (hbot : ∀ k ∈ supportUnion fP fQ, x₀ ≤ k)
    (huni : IsUnimodalOn (densityRatio fP fQ) (supportUnion fP fQ)) :
    (StochLe (Measure.count.withDensity fun k ↦ (fP k : ℝ≥0∞))
        (Measure.count.withDensity fun k ↦ (fQ k : ℝ≥0∞)) ↔
      HazardRateOrderLe (Measure.count.withDensity fun k ↦ (fP k : ℝ≥0∞))
        (Measure.count.withDensity fun k ↦ (fQ k : ℝ≥0∞))) ∧
    (StochLe (Measure.count.withDensity fun k ↦ (fP k : ℝ≥0∞))
        (Measure.count.withDensity fun k ↦ (fQ k : ℝ≥0∞)) ↔
      1 ≤ densityRatio fP fQ x₀) :=
  endpoint_criterion_int_of_superlevel_ordConnected hx₀ hbot
    (fun r ↦ huni.ordConnected_preimage_Ici r)

end Theorem21

/-! ### Corollary 2.2 -/

section Corollary22

private lemma exists_tendsto_ofReal_exp_nhdsGT_of_concaveOn {g : ℝ → ℝ} {J : Set ℝ}
    (hconc : ConcaveOn ℝ J g) {x₀ δ : ℝ} (hδ : 0 < δ) (hIoo : Set.Ioo x₀ (x₀ + δ) ⊆ J) :
    ∃ L : ℝ≥0∞, Tendsto (fun x ↦ ENNReal.ofReal (Real.exp (g x))) (𝓝[>] x₀) (𝓝 L) := by
  have hb_gt : x₀ < x₀ + δ / 2 := by linarith
  by_cases hanti : AntitoneOn g (Set.Ioo x₀ (x₀ + δ / 2))
  · have hmono_exp : AntitoneOn (fun x ↦ ENNReal.ofReal (Real.exp (g x)))
        (Set.Ioo x₀ (x₀ + δ / 2)) :=
      fun x hx y hy hxy ↦
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hanti hx hy hxy))
    exact ⟨_, hmono_exp.tendsto_nhdsWithin_Ioo_right (Set.nonempty_Ioo.mpr hb_gt)
      ⟨⊤, fun _ _ ↦ le_top⟩⟩
  · simp only [AntitoneOn, not_forall, not_le] at hanti
    obtain ⟨x₁, hx₁, y₁, hy₁, hxy₁_le, hgy₁⟩ := hanti
    have hxy₁ : x₁ < y₁ := lt_of_le_of_ne hxy₁_le fun heq ↦ by
      subst heq
      exact lt_irrefl _ hgy₁
    have hmono_left : MonotoneOn g (Set.Ioo x₀ x₁) := by
      intro u hu v hv huv
      rcases eq_or_lt_of_le huv with rfl | huv_lt
      · exact le_rfl
      · have hy₁_lt : y₁ < x₀ + δ := by linarith [hy₁.2]
        have hx₁_lt : x₁ < x₀ + δ := by linarith [hx₁.2]
        have hy₁J : y₁ ∈ J := hIoo ⟨hy₁.1, hy₁_lt⟩
        have huJ : u ∈ J := hIoo ⟨hu.1, hu.2.trans hx₁_lt⟩
        have hx₁J : x₁ ∈ J := hIoo ⟨hx₁.1, hx₁_lt⟩
        have hvJ : v ∈ J := hIoo ⟨hv.1, hv.2.trans hx₁_lt⟩
        have hv_lt_y₁ : v < y₁ := hv.2.trans hxy₁
        have hv_lt_gy₁ : g v < g y₁ := by
          set s : ℝ := (y₁ - x₁) / (y₁ - v)
          have hs0 : 0 < s := div_pos (sub_pos.mpr hxy₁) (sub_pos.mpr hv_lt_y₁)
          have hs1 : 0 ≤ 1 - s := by
            have hs_le1 : s ≤ 1 := (div_le_one (sub_pos.mpr hv_lt_y₁)).mpr (by linarith [hv.2])
            linarith
          have hcomb : s + (1 - s) = 1 := by ring
          have hpt : s • v + (1 - s) • y₁ = x₁ := by
            simp only [smul_eq_mul, s]
            field_simp [ne_of_gt (sub_pos.mpr hv_lt_y₁)]
            ring
          have hcv := hconc.2 hvJ hy₁J hs0.le hs1 hcomb
          rw [hpt, smul_eq_mul, smul_eq_mul] at hcv
          nlinarith
        set t : ℝ := (y₁ - v) / (y₁ - u)
        have ht0 : 0 ≤ t :=
          div_nonneg (sub_nonneg.mpr hv_lt_y₁.le) (sub_pos.mpr (huv_lt.trans hv_lt_y₁)).le
        have ht1 : 0 < 1 - t := by
          have ht_lt1 : t < 1 :=
            (div_lt_one (sub_pos.mpr (huv_lt.trans hv_lt_y₁))).mpr (by linarith)
          linarith
        have hcomb : t + (1 - t) = 1 := by ring
        have hpt : t • u + (1 - t) • y₁ = v := by
          simp only [smul_eq_mul, t]
          field_simp [ne_of_gt (sub_pos.mpr (huv_lt.trans hv_lt_y₁))]
          ring
        have hcv := hconc.2 huJ hy₁J ht0 ht1.le hcomb
        rw [hpt, smul_eq_mul, smul_eq_mul] at hcv
        nlinarith
    have hmono_exp : MonotoneOn (fun x ↦ ENNReal.ofReal (Real.exp (g x))) (Set.Ioo x₀ x₁) :=
      fun u hu v hv huv ↦
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hmono_left hu hv huv))
    exact ⟨_, hmono_exp.tendsto_nhdsWithin_Ioo_right (Set.nonempty_Ioo.mpr hx₁.1)
      ⟨0, fun _ _ ↦ zero_le⟩⟩

private lemma discrete_concave_superlevel_ordConnected {h : ℤ → ℝ} {J : Set ℤ} [J.OrdConnected]
    (hconc : ∀ k : ℤ, k ∈ J → k + 1 ∈ J → k + 2 ∈ J → fwdDiff2 h k ≤ 0) (c : ℝ) :
    ({k ∈ J | c ≤ h k}).OrdConnected := by
  refine ⟨fun k hk m hm n hn ↦ ?_⟩
  refine ⟨‹J.OrdConnected›.out hk.1 hm.1 hn, ?_⟩
  have hne : (Finset.Icc k m).Nonempty := ⟨k, Finset.mem_Icc.mpr ⟨le_rfl, hn.1.trans hn.2⟩⟩
  obtain ⟨n₀, hn₀_mem, hn₀_min⟩ := Finset.exists_min_image (Finset.Icc k m) h hne
  suffices hmin_ge : min (h k) (h m) ≤ h n₀ from
    (le_min hk.2 hm.2).trans (hmin_ge.trans (hn₀_min n (Finset.mem_Icc.mpr hn)))
  by_contra hlt
  push Not at hlt
  have hlt_k : h n₀ < h k := (lt_min_iff.mp hlt).1
  have hlt_m : h n₀ < h m := (lt_min_iff.mp hlt).2
  set Smin := (Finset.Icc k m).filter (fun i ↦ h i = h n₀)
  have hSmin_ne : Smin.Nonempty := ⟨n₀, Finset.mem_filter.mpr ⟨hn₀_mem, rfl⟩⟩
  set n₁ := Smin.min' hSmin_ne
  have hn₁_mem : n₁ ∈ Smin := Finset.min'_mem Smin hSmin_ne
  have hn₁_Icc : n₁ ∈ Finset.Icc k m := (Finset.mem_filter.mp hn₁_mem).1
  have hn₁_eq : h n₁ = h n₀ := (Finset.mem_filter.mp hn₁_mem).2
  have hn₁_bounds := Finset.mem_Icc.mp hn₁_Icc
  have hn₁_gt_k : k < n₁ := by
    refine lt_of_le_of_ne hn₁_bounds.1 fun heq ↦ ?_
    rw [← heq] at hn₁_eq
    linarith [hn₁_eq]
  have hn₁_lt_m : n₁ < m := by
    refine lt_of_le_of_ne hn₁_bounds.2 fun heq ↦ ?_
    rw [heq] at hn₁_eq
    linarith [hn₁_eq]
  have hprev_gt : h n₁ < h (n₁ - 1) := by
    have hprev_Icc : n₁ - 1 ∈ Finset.Icc k m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    refine lt_of_le_of_ne (hn₁_eq ▸ hn₀_min (n₁ - 1) hprev_Icc) fun heq ↦ ?_
    have hprev_Smin : n₁ - 1 ∈ Smin := Finset.mem_filter.mpr ⟨hprev_Icc, heq.symm.trans hn₁_eq⟩
    have hle := Finset.min'_le Smin (n₁ - 1) hprev_Smin
    change n₁ ≤ n₁ - 1 at hle
    omega
  have hnext_ge : h n₁ ≤ h (n₁ + 1) := by
    have hnext_Icc : n₁ + 1 ∈ Finset.Icc k m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact hn₁_eq ▸ hn₀_min (n₁ + 1) hnext_Icc
  have hJ0 : n₁ - 1 ∈ J := ‹J.OrdConnected›.out hk.1 hm.1 ⟨by omega, by omega⟩
  have hJ1 : n₁ - 1 + 1 ∈ J := by
    have : n₁ - 1 + 1 = n₁ := by ring
    rw [this]
    exact ‹J.OrdConnected›.out hk.1 hm.1 hn₁_bounds
  have hJ2 : n₁ - 1 + 2 ∈ J := by
    have : n₁ - 1 + 2 = n₁ + 1 := by ring
    rw [this]
    exact ‹J.OrdConnected›.out hk.1 hm.1 ⟨by omega, by omega⟩
  have h2 := hconc (n₁ - 1) hJ0 hJ1 hJ2
  simp only [fwdDiff2_def] at h2
  have heq1 : n₁ - 1 + 1 = n₁ := by ring
  have heq2 : n₁ - 1 + 2 = n₁ + 1 := by ring
  rw [heq1, heq2] at h2
  linarith

/-- **Relative log-concave endpoint criterion (continuous case)**: when `P` and `Q` have
common support interval `J ⊆ ℝ` with finite left endpoint `x₀` and `P ≤_lc Q` on `J`, the
endpoint equivalence `P ≤_st Q ↔ P ≤_hr Q ↔ ℓ(x₀+) ≥ 1` holds unconditionally. -/
theorem cor_lc_endpoints_real {fP fQ : ℝ → ℝ≥0}
    (hfP : Measurable fP) (hfQ : Measurable fQ)
    [IsProbabilityMeasure (volume.withDensity fun x ↦ (fP x : ℝ≥0∞))]
    [IsProbabilityMeasure (volume.withDensity fun x ↦ (fQ x : ℝ≥0∞))]
    {J : Set ℝ} [J.OrdConnected]
    (hzero : ∀ x ∉ J, fP x = 0 ∧ fQ x = 0)
    {x₀ δ : ℝ} (hbot : ∀ x ∈ J, x₀ ≤ x)
    (hδ : 0 < δ) (hIoo : Set.Ioo x₀ (x₀ + δ) ⊆ J)
    (hlc : RelativeLogConcaveRealLe fP fQ J)
    {L : ℝ≥0∞} (hlim : Tendsto (densityRatio fP fQ) (𝓝[>] x₀) (𝓝 L)) :
    (StochLe (volume.withDensity fun x ↦ (fP x : ℝ≥0∞))
        (volume.withDensity fun x ↦ (fQ x : ℝ≥0∞)) ↔
      HazardRateOrderLe (volume.withDensity fun x ↦ (fP x : ℝ≥0∞))
        (volume.withDensity fun x ↦ (fQ x : ℝ≥0∞))) ∧
    (StochLe (volume.withDensity fun x ↦ (fP x : ℝ≥0∞))
        (volume.withDensity fun x ↦ (fQ x : ℝ≥0∞)) ↔ 1 ≤ L) := by
  rw [relativeLogConcaveRealLe_def] at hlc
  obtain ⟨hpos, hconc⟩ := hlc
  have hsupp : supportUnion fP fQ = J := by
    ext x
    simp only [mem_supportUnion_iff]
    refine ⟨fun h ↦ ?_, fun hx ↦ Or.inl (hpos x hx).1⟩
    by_contra hxJ
    simp [(hzero x hxJ).1, (hzero x hxJ).2] at h
  have hsupp_ord : (supportUnion fP fQ).OrdConnected := hsupp ▸ ‹J.OrdConnected›
  have hord : ∀ r : ℝ≥0∞, ({x ∈ supportUnion fP fQ | r ≤ densityRatio fP fQ x}).OrdConnected := by
    intro r
    rw [hsupp]
    rcases eq_or_ne r 0 with rfl | hr0
    · have huniv : {x ∈ J | (0 : ℝ≥0∞) ≤ densityRatio fP fQ x} = J := by
        ext x
        simp
      rw [huniv]
      exact ‹J.OrdConnected›
    · rcases eq_or_ne r ⊤ with rfl | hr_top
      · have hempty : {x ∈ J | (⊤ : ℝ≥0∞) ≤ densityRatio fP fQ x} = ∅ := by
          ext x
          simp only [mem_ofPred_eq, top_le_iff, mem_empty_iff_false, iff_false, not_and]
          intro hxJ
          rw [densityRatio_of_pos (hpos x hxJ).2]
          exact ENNReal.ofReal_ne_top
        rw [hempty]
        exact ordConnected_empty
      · have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
        have hset :
            {x ∈ J | r ≤ densityRatio fP fQ x} =
              {x ∈ J | Real.log r.toReal ≤ Real.log ((fP x : ℝ) / (fQ x : ℝ))} := by
          ext x
          simp only [mem_ofPred_eq]
          refine and_congr_right fun hxJ ↦ ?_
          have hpos_div : 0 < (fP x : ℝ) / (fQ x : ℝ) :=
            div_pos (NNReal.coe_pos.mpr (hpos x hxJ).1) (NNReal.coe_pos.mpr (hpos x hxJ).2)
          rw [densityRatio_of_pos (hpos x hxJ).2,
            ← ENNReal.ofReal_toReal hr_top,
            ENNReal.ofReal_le_ofReal_iff hpos_div.le,
            ENNReal.toReal_ofReal hr_pos.le,
            Real.log_le_log_iff hr_pos hpos_div]
        rw [hset]
        exact (hconc.convex_ge (Real.log r.toReal)).ordConnected
  exact @endpoint_criterion_real_of_superlevel_ordConnected fP fQ hfP hfQ _ _ hsupp_ord
    x₀ δ (hsupp ▸ hbot) hδ (hsupp ▸ hIoo) hord L hlim

/-- **Relative log-concave endpoint criterion (existential right-limit form)**: under relative
log-concavity `P ≤_lc Q` on `J`, the right limit `ℓ(x₀+) ∈ [0, ∞]` exists automatically (even
when `ℓ` is strictly increasing and lacks a mode in `J`) and characterizes `P ≤_st Q` and
`P ≤_hr Q`. -/
theorem cor_lc_endpoints_real_exists_limit {fP fQ : ℝ → ℝ≥0}
    (hfP : Measurable fP) (hfQ : Measurable fQ)
    [IsProbabilityMeasure (volume.withDensity fun x ↦ (fP x : ℝ≥0∞))]
    [IsProbabilityMeasure (volume.withDensity fun x ↦ (fQ x : ℝ≥0∞))]
    {J : Set ℝ} [J.OrdConnected]
    (hzero : ∀ x ∉ J, fP x = 0 ∧ fQ x = 0)
    {x₀ δ : ℝ} (hbot : ∀ x ∈ J, x₀ ≤ x)
    (hδ : 0 < δ) (hIoo : Set.Ioo x₀ (x₀ + δ) ⊆ J)
    (hlc : RelativeLogConcaveRealLe fP fQ J) :
    (StochLe (volume.withDensity fun x ↦ (fP x : ℝ≥0∞))
        (volume.withDensity fun x ↦ (fQ x : ℝ≥0∞)) ↔
      HazardRateOrderLe (volume.withDensity fun x ↦ (fP x : ℝ≥0∞))
        (volume.withDensity fun x ↦ (fQ x : ℝ≥0∞))) ∧
    (StochLe (volume.withDensity fun x ↦ (fP x : ℝ≥0∞))
        (volume.withDensity fun x ↦ (fQ x : ℝ≥0∞)) ↔
      ∃ L : ℝ≥0∞, Tendsto (densityRatio fP fQ) (𝓝[>] x₀) (𝓝 L) ∧ 1 ≤ L) := by
  have hlc' := hlc
  rw [relativeLogConcaveRealLe_def] at hlc'
  obtain ⟨hpos, hconc⟩ := hlc'
  obtain ⟨L, hlim_exp⟩ := exists_tendsto_ofReal_exp_nhdsGT_of_concaveOn hconc hδ hIoo
  have hlim : Tendsto (densityRatio fP fQ) (𝓝[>] x₀) (𝓝 L) := by
    refine hlim_exp.congr' ?_
    have hmem_Ioo : Set.Ioo x₀ (x₀ + δ) ∈ 𝓝[>] x₀ := Ioo_mem_nhdsGT (by linarith)
    filter_upwards [hmem_Ioo] with x hx
    have hxJ : x ∈ J := hIoo hx
    have hpos_div : 0 < (fP x : ℝ) / (fQ x : ℝ) :=
      div_pos (NNReal.coe_pos.mpr (hpos x hxJ).1) (NNReal.coe_pos.mpr (hpos x hxJ).2)
    rw [Real.exp_log hpos_div, densityRatio_of_pos (hpos x hxJ).2]
  have hmain := cor_lc_endpoints_real hfP hfQ hzero hbot hδ hIoo hlc hlim
  refine ⟨hmain.1, hmain.2.trans ⟨fun hL ↦ ⟨L, hlim, hL⟩, ?_⟩⟩
  rintro ⟨L', hlim', hL'⟩
  have hEq : L = L' := tendsto_nhds_unique hlim hlim'
  exact hEq ▸ hL'

/-- **Relative log-concave endpoint criterion (discrete case)**: when `P` and `Q` have common
support interval `J ⊆ ℤ` with least element `x₀ ∈ J` and `P ≤_lc Q` on `J`, the endpoint
equivalence `P ≤_st Q ↔ P ≤_hr Q ↔ 1 ≤ ℓ(x₀)` holds unconditionally. -/
theorem cor_lc_endpoints_int (fP fQ : ℤ → ℝ≥0)
    [IsProbabilityMeasure (Measure.count.withDensity fun k ↦ (fP k : ℝ≥0∞))]
    [IsProbabilityMeasure (Measure.count.withDensity fun k ↦ (fQ k : ℝ≥0∞))]
    {J : Set ℤ} [J.OrdConnected]
    (hzero : ∀ k ∉ J, fP k = 0 ∧ fQ k = 0)
    {x₀ : ℤ} (hx₀ : x₀ ∈ J) (hbot : ∀ k ∈ J, x₀ ≤ k)
    (hlc : RelativeLogConcaveIntLe fP fQ J) :
    (StochLe (Measure.count.withDensity fun k ↦ (fP k : ℝ≥0∞))
        (Measure.count.withDensity fun k ↦ (fQ k : ℝ≥0∞)) ↔
      HazardRateOrderLe (Measure.count.withDensity fun k ↦ (fP k : ℝ≥0∞))
        (Measure.count.withDensity fun k ↦ (fQ k : ℝ≥0∞))) ∧
    (StochLe (Measure.count.withDensity fun k ↦ (fP k : ℝ≥0∞))
        (Measure.count.withDensity fun k ↦ (fQ k : ℝ≥0∞)) ↔
      1 ≤ densityRatio fP fQ x₀) := by
  rw [relativeLogConcaveIntLe_def] at hlc
  obtain ⟨hpos, hfwd2⟩ := hlc
  have hsupp : supportUnion fP fQ = J := by
    ext k
    simp only [mem_supportUnion_iff]
    refine ⟨fun h ↦ ?_, fun hk ↦ Or.inl (hpos k hk).1⟩
    by_contra hkJ
    simp [(hzero k hkJ).1, (hzero k hkJ).2] at h
  have hsupp_ord : (supportUnion fP fQ).OrdConnected := hsupp ▸ ‹J.OrdConnected›
  have hord : ∀ r : ℝ≥0∞, ({k ∈ supportUnion fP fQ | r ≤ densityRatio fP fQ k}).OrdConnected := by
    intro r
    rw [hsupp]
    rcases eq_or_ne r 0 with rfl | hr0
    · have huniv : {k ∈ J | (0 : ℝ≥0∞) ≤ densityRatio fP fQ k} = J := by
        ext k
        simp
      rw [huniv]
      exact ‹J.OrdConnected›
    · rcases eq_or_ne r ⊤ with rfl | hr_top
      · have hempty : {k ∈ J | (⊤ : ℝ≥0∞) ≤ densityRatio fP fQ k} = ∅ := by
          ext k
          simp only [mem_ofPred_eq, top_le_iff, mem_empty_iff_false, iff_false, not_and]
          intro hkJ
          rw [densityRatio_of_pos (hpos k hkJ).2]
          exact ENNReal.ofReal_ne_top
        rw [hempty]
        exact ordConnected_empty
      · have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
        have hset :
            {k ∈ J | r ≤ densityRatio fP fQ k} =
              {k ∈ J | Real.log r.toReal ≤ Real.log ((fP k : ℝ) / (fQ k : ℝ))} := by
          ext k
          simp only [mem_ofPred_eq]
          refine and_congr_right fun hkJ ↦ ?_
          have hpos_div : 0 < (fP k : ℝ) / (fQ k : ℝ) :=
            div_pos (NNReal.coe_pos.mpr (hpos k hkJ).1) (NNReal.coe_pos.mpr (hpos k hkJ).2)
          rw [densityRatio_of_pos (hpos k hkJ).2,
            ← ENNReal.ofReal_toReal hr_top,
            ENNReal.ofReal_le_ofReal_iff hpos_div.le,
            ENNReal.toReal_ofReal hr_pos.le,
            Real.log_le_log_iff hr_pos hpos_div]
        rw [hset]
        exact discrete_concave_superlevel_ordConnected hfwd2 (Real.log r.toReal)
  exact @endpoint_criterion_int_of_superlevel_ordConnected fP fQ _ _ hsupp_ord
    x₀ (hsupp ▸ hx₀) (hsupp ▸ hbot) hord

end Corollary22

/-! ### Corollary 2.3 -/

section Corollary23

/-- **Relative log-concave likelihood-ratio order criterion (continuous case)**: when `P ≤_lc Q`
on a nontrivial convex support interval `J ⊆ ℝ` with left endpoint `x₀ ∈ J` (`x₀ ∈ supp(P)`) and
the density ratio has right derivative `d₀` at `x₀` within `J`, we have `P ≤_lr Q ↔ d₀ ≤ 0`. -/
theorem cor_lc_lr_real {fP fQ : ℝ → ℝ≥0} {J : Set ℝ}
    (hJ : Convex ℝ J) (hzero : ∀ x ∉ J, fP x = 0 ∧ fQ x = 0)
    {x₀ : ℝ} (hx₀ : x₀ ∈ J) (hbot : ∀ x ∈ J, x₀ ≤ x)
    (hnontriv : ∃ b ∈ J, x₀ < b)
    (hlc : RelativeLogConcaveRealLe fP fQ J)
    {d₀ : ℝ}
    (hd₀ : HasDerivWithinAt (fun x ↦ (fP x : ℝ) / (fQ x : ℝ)) d₀ J x₀) :
    LikelihoodRatioOrderLe fP fQ ↔ d₀ ≤ 0 := by
  rw [relativeLogConcaveRealLe_def] at hlc
  obtain ⟨hpos, hconc⟩ := hlc
  rw [likelihoodRatioOrderLe_iff_antitoneOn_log_real hpos hzero]
  set r : ℝ → ℝ := fun x ↦ (fP x : ℝ) / (fQ x : ℝ)
  set g : ℝ → ℝ := fun x ↦ Real.log (r x)
  have hr₀_pos : 0 < r x₀ :=
    div_pos (NNReal.coe_pos.mpr (hpos x₀ hx₀).1) (NNReal.coe_pos.mpr (hpos x₀ hx₀).2)
  have hg_deriv : HasDerivWithinAt g (d₀ / r x₀) J x₀ := hd₀.log hr₀_pos.ne'
  have hslopes := hasDerivWithinAt_iff_tendsto_slope.mp hg_deriv
  refine ⟨fun hanti ↦ ?_, fun hd₀_nonpos ↦ ?_⟩
  · obtain ⟨b, hbJ, hxb⟩ := hnontriv
    have hIoo_sub : Set.Ioo x₀ b ⊆ J \ {x₀} := fun z hz ↦
      ⟨hJ.ordConnected.out hx₀ hbJ ⟨hz.1.le, hz.2.le⟩, ne_of_gt hz.1⟩
    have hnhds_le : 𝓝[>] x₀ ≤ 𝓝[J \ {x₀}] x₀ := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT hxb]
      exact nhdsWithin_mono x₀ hIoo_sub
    have hslopes_gt : Tendsto (slope g x₀) (𝓝[>] x₀) (𝓝 (d₀ / r x₀)) :=
      hslopes.mono_left hnhds_le
    have hnonpos_ev : ∀ᶠ z in 𝓝[>] x₀, slope g x₀ z ≤ 0 := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hxb)] with z hz_gt hz_lt
      have hzJ : z ∈ J := hJ.ordConnected.out hx₀ hbJ ⟨le_of_lt hz_gt, hz_lt.le⟩
      rw [slope_def_field]
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hanti hx₀ hzJ (le_of_lt hz_gt))) (sub_nonneg.mpr (le_of_lt hz_gt))
    have hquot_nonpos : d₀ / r x₀ ≤ 0 := le_of_tendsto hslopes_gt hnonpos_ev
    exact (div_nonpos_iff.mp hquot_nonpos).resolve_left (fun h ↦ not_lt_of_ge h.2 hr₀_pos) |>.1
  · have hle_x₀ : ∀ y ∈ J, g y ≤ g x₀ := by
      intro y hy
      rcases eq_or_lt_of_le (hbot y hy) with rfl | hxy
      · exact le_rfl
      · have hIoo_sub : Set.Ioo x₀ y ⊆ J \ {x₀} := fun z hz ↦
          ⟨hJ.ordConnected.out hx₀ hy ⟨hz.1.le, hz.2.le⟩, ne_of_gt hz.1⟩
        have hnhds_le : 𝓝[>] x₀ ≤ 𝓝[J \ {x₀}] x₀ := by
          rw [← nhdsWithin_Ioo_eq_nhdsGT hxy]
          exact nhdsWithin_mono x₀ hIoo_sub
        have hslopes_gt : Tendsto (slope g x₀) (𝓝[>] x₀) (𝓝 (d₀ / r x₀)) :=
          hslopes.mono_left hnhds_le
        have hbound_ev : ∀ᶠ z in 𝓝[>] x₀, (g y - g x₀) / (y - x₀) ≤ slope g x₀ z := by
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hxy)]
            with z hz_gt hz_lt
          have hzx₀ : 0 < z - x₀ := sub_pos.mpr hz_gt
          have hyx₀ : 0 < y - x₀ := sub_pos.mpr hxy
          set t : ℝ := (z - x₀) / (y - x₀)
          have ht0 : 0 ≤ t := div_nonneg hzx₀.le hyx₀.le
          have ht1 : 0 ≤ 1 - t := by
            have : t ≤ 1 := (div_le_one hyx₀).mpr (by linarith [show z < y from hz_lt])
            linarith
          have hcomb : (1 - t) + t = 1 := by ring
          have hpt : (1 - t) • x₀ + t • y = z := by
            simp only [smul_eq_mul, t]
            field_simp [hyx₀.ne']
            ring
          have hcv := hconc.2 hx₀ hy ht1 ht0 hcomb
          rw [hpt, smul_eq_mul, smul_eq_mul] at hcv
          have hmul : (g y - g x₀) * (z - x₀) ≤ (g z - g x₀) * (y - x₀) := by
            have h1 : t * (g y - g x₀) ≤ g z - g x₀ := by linarith
            have h2 := (div_le_iff₀ hyx₀).mp (by simpa [t, div_mul_eq_mul_div] using h1)
            linarith [h2]
          rw [slope_def_field]
          exact (div_le_div_iff₀ hyx₀ hzx₀).mpr hmul
        have hslope_y : (g y - g x₀) / (y - x₀) ≤ d₀ / r x₀ :=
          ge_of_tendsto hslopes_gt hbound_ev
        have hquot_nonpos : d₀ / r x₀ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hd₀_nonpos hr₀_pos.le
        have hdiff_nonpos : g y - g x₀ ≤ 0 :=
          (div_nonpos_iff.mp (hslope_y.trans hquot_nonpos)).resolve_left
            (fun h ↦ not_lt_of_ge h.2 (sub_pos.mpr hxy)) |>.1
        linarith
    intro x hx y hy hxy
    rcases eq_or_lt_of_le (hbot x hx) with rfl | hxx₀
    · exact hle_x₀ y hy
    · rcases eq_or_lt_of_le hxy with rfl | hxy_lt
      · exact le_rfl
      · have hyx₀ : 0 < y - x₀ := sub_pos.mpr (hxx₀.trans hxy_lt)
        set t : ℝ := (x - x₀) / (y - x₀)
        have ht0 : 0 ≤ t := div_nonneg (sub_pos.mpr hxx₀).le hyx₀.le
        have ht1 : 0 < 1 - t := by
          have : t < 1 := (div_lt_one hyx₀).mpr (by linarith)
          linarith
        have hcomb : (1 - t) + t = 1 := by ring
        have hpt : (1 - t) • x₀ + t • y = x := by
          simp only [smul_eq_mul, t]
          field_simp [hyx₀.ne']
          ring
        have hcv := hconc.2 hx₀ hy ht1.le ht0 hcomb
        rw [hpt, smul_eq_mul, smul_eq_mul] at hcv
        have hyx₀_le := hle_x₀ y hy
        nlinarith

/-- **Relative log-concave likelihood-ratio order criterion (discrete case)**: when `P ≤_lc Q`
on an order-connected integer support `J ⊆ ℤ` with least element `x₀ ∈ J` (`x₀ ∈ supp(P)`) and
`x₀ + 1 ∈ J`, we have `P ≤_lr Q ↔ ℓ(x₀ + 1) ≤ ℓ(x₀)` (equivalently `ℓ(x₀ + 1) - ℓ(x₀) ≤ 0`). -/
theorem cor_lc_lr_int {fP fQ : ℤ → ℝ≥0} {J : Set ℤ} [J.OrdConnected]
    (hzero : ∀ k ∉ J, fP k = 0 ∧ fQ k = 0)
    {x₀ : ℤ} (hx₀ : x₀ ∈ J) (hbot : ∀ k ∈ J, x₀ ≤ k) (hx₀_next : x₀ + 1 ∈ J)
    (hlc : RelativeLogConcaveIntLe fP fQ J) :
    LikelihoodRatioOrderLe fP fQ ↔
      (densityRatio fP fQ (x₀ + 1)).toReal - (densityRatio fP fQ x₀).toReal ≤ 0 := by
  have hlc' := hlc
  rw [relativeLogConcaveIntLe_def] at hlc'
  obtain ⟨hpos, hfwd2⟩ := hlc'
  rw [likelihoodRatioOrderLe_iff_fwdDiff_log_nonpos hpos hzero]
  have hanti : AntitoneOn (fwdDiff (fun n ↦ Real.log ((fP n : ℝ) / (fQ n : ℝ))))
      {k : ℤ | k ∈ J ∧ k + 1 ∈ J} :=
    ((isLogConcaveIntOn_iff_antitoneOn_fwdDiff_log).mp
      ((isLogConcaveIntOn_iff_fwdDiff2_log).mpr
        ⟨fun k hk ↦ div_pos (NNReal.coe_pos.mpr (hpos k hk).1)
          (NNReal.coe_pos.mpr (hpos k hk).2), hfwd2⟩)).2
  have hp0 : 0 < (fP x₀ : ℝ) / (fQ x₀ : ℝ) :=
    div_pos (NNReal.coe_pos.mpr (hpos x₀ hx₀).1) (NNReal.coe_pos.mpr (hpos x₀ hx₀).2)
  have hp1 : 0 < (fP (x₀ + 1) : ℝ) / (fQ (x₀ + 1) : ℝ) :=
    div_pos (NNReal.coe_pos.mpr (hpos (x₀ + 1) hx₀_next).1)
      (NNReal.coe_pos.mpr (hpos (x₀ + 1) hx₀_next).2)
  have htoReal0 : (densityRatio fP fQ x₀).toReal = (fP x₀ : ℝ) / (fQ x₀ : ℝ) := by
    rw [densityRatio_of_pos (hpos x₀ hx₀).2, ENNReal.toReal_ofReal hp0.le]
  have htoReal1 : (densityRatio fP fQ (x₀ + 1)).toReal =
      (fP (x₀ + 1) : ℝ) / (fQ (x₀ + 1) : ℝ) := by
    rw [densityRatio_of_pos (hpos (x₀ + 1) hx₀_next).2, ENNReal.toReal_ofReal hp1.le]
  rw [htoReal0, htoReal1]
  refine ⟨fun h ↦ ?_, fun h k hk0 hk1 ↦ ?_⟩
  · have h0 := h x₀ hx₀ hx₀_next
    simp only [fwdDiff_def] at h0
    have hle : (fP (x₀ + 1) : ℝ) / (fQ (x₀ + 1) : ℝ) ≤ (fP x₀ : ℝ) / (fQ x₀ : ℝ) :=
      (Real.log_le_log_iff hp1 hp0).mp (by linarith)
    linarith
  · have hle : (fP (x₀ + 1) : ℝ) / (fQ (x₀ + 1) : ℝ) ≤ (fP x₀ : ℝ) / (fQ x₀ : ℝ) := by linarith
    have h0 : fwdDiff (fun n ↦ Real.log ((fP n : ℝ) / (fQ n : ℝ))) x₀ ≤ 0 := by
      simp only [fwdDiff_def]
      linarith [Real.log_le_log hp1 hle]
    exact (hanti ⟨hx₀, hx₀_next⟩ ⟨hk0, hk1⟩ (hbot k hk0)).trans h0

end Corollary23

end Papers.arxiv_2605_11973
