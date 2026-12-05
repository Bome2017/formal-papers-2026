module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Poland, Gordon Rogelberg, "Maximally
   heavy dynamics in the causal diamond", arXiv:2603.28853 (v1),
   https://arxiv.org/abs/2603.28853v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2603_28853.ClassicalMoments
public import Papers.arxiv_2603_28853.CoherentStates
public import Papers.arxiv_2603_28853.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Dynamical Phase Classification, Twist-Gap Bounds, and the HKS/DPQ Torus Comparison

This module formalizes the dynamical phase structure near self-duality from Sections 3.4.2–3.4.4
of Poland and Rogelberg, `arXiv:2603.28853v1`, under standard Lean axioms.

## Main declarations

- `HasClassicalTwistGap`, `twistGapUpperRate`, `nonUnivHeavy`: classical twist-gap hypothesis
  for coherent-state measures with finite identity weights, the upper-bound rate function
  `\lambda_{\eta_0}`, and the non-universal heavy region `D_{\mathrm{non-univ.\,heavy}}^{(\eta_0)}`.
- `coherentStateRateFn_twistGap_bounds`,
  `coherentStateRateFn_eq_twistGapUpperRate_of_univ`: universal lower and twist-gap upper
  bounds `\max(0, x + \bar{x}) \le \tilde{\lambda}_\nu(\boldsymbol{x}) \le
  \lambda_{\eta_0}(\boldsymbol{x})` and equality on the universal region.
- `dpqAuxFn`, `torusCohStateBetaOfX`, `torusCohStateXOfBeta`, `nonUnivTorusBeta`, `nonUnivTorus`:
  Dey–Pal–Qiao (DPQ) threshold function `f(\zeta; y)`, torus coherent-state coordinate transform,
  and non-universal torus domain `D_{\mathrm{non-univ.\,torus}}^{(\zeta)}`.
- `nonUnivTorus_subset_nonUnivHeavy`, `nonUnivDiff_area_ratio_le`: exact inclusion
  `D_{\mathrm{non-univ.\,torus}}^{(\zeta)} \subseteq`
  `D_{\mathrm{non-univ.\,heavy}}^{(\zeta/\sqrt{2})}` and the `O(a \zeta)` relative area bound
  inside small balls `B_a`.
- `type0RateFn`, `type1RateFn`, `type2RateFn`, `type2Correlator`,
  `type2RateFn_paper_formula_counterexample`: Types 0–2 phase rate functions, exact realization
  by classical measures and crossing-symmetric correlators, and a counterexample to the Type 2
  formula printed in Section 3.4.4.

## Source correspondence

- `\label{selectbounds}`, `\label{ratetwistgap}`: `HasClassicalTwistGap`, `twistGapUpperRate`,
  `coherentStateRateFn_twistGap_bounds`, `nonUnivHeavy`.
- `\label{parallelHKS}`, `\label{cohstatetorus}`: `dpqAuxFn`, `torusCohStateBetaOfX`,
  `torusCohStateXOfBeta`, `nonUnivTorusBeta`, `nonUnivTorus`,
  `nonUnivTorus_subset_nonUnivHeavy`, `nonUnivDiff_area_ratio_le`.
- `\label{phasetype}`: `type0RateFn`, `type1RateFn`, `type2RateFn`, `type2Correlator`,
  `type2RateFn_paper_formula_counterexample`.

## Formalization notes

- Section 3.4.4 (`main.tex:1298-1302`): the printed formula for
  `\tilde{\lambda}_2^{(\kappa)}(x, \bar{x})` writes `(1 - \kappa) x` for `x - \bar{x} > 0` and
  `(1 - \kappa) \bar{x}` for `x - \bar{x} \le 0`, omitting the `+\, \kappa \bar{x}` and
  `+\, \kappa x` terms required by the support segment `\{(\sqrt{2}\lambda, \sqrt{2}(1-\lambda)) :`
  `\lambda \in [\kappa, 1-\kappa]\}` and by the correlator `\tilde{\mathcal{G}}_\Delta^{(\kappa)}`
  in `main.tex:1307`. Formalized with compiling counterexample
  `type2RateFn_paper_formula_counterexample` (`\kappa = 1/4`, `\boldsymbol{x} = (2, 1)`) and sharp
  repair `type2RateFn`.
-/

public section

namespace Papers.arxiv_2603_28853

open Filter Function MeasureTheory Set
open scoped Real InnerProductSpace ENNReal Topology

/-! ### 1. Twist-gap bounds and non-universal heavy region -/

/-- Classical twist-gap hypothesis at scale $\eta_0 \in [0, \sqrt{2}/2]$: $\nu$ is a classical
measure whose support contains $(0,0)$ and $(\sqrt{2}, \sqrt{2})$, and every other point in
$\mathrm{supp}(\nu)$ lies in $[\eta_0, \sqrt{2} - \eta_0]^2$. -/
def HasClassicalTwistGap (ν : ProbabilityMeasure R2) (η₀ : ℝ) : Prop :=
  IsClassicalMeasure ν ∧ η₀ ∈ Set.Icc 0 (Real.sqrt 2 / 2) ∧
    (0 : R2) ∈ (ν : Measure R2).support ∧
    vec2 (Real.sqrt 2) (Real.sqrt 2) ∈ (ν : Measure R2).support ∧
    ∀ η ∈ (ν : Measure R2).support,
      η ≠ 0 → η ≠ vec2 (Real.sqrt 2) (Real.sqrt 2) →
        η 0 ∈ Set.Icc η₀ (Real.sqrt 2 - η₀) ∧ η 1 ∈ Set.Icc η₀ (Real.sqrt 2 - η₀)

theorem hasClassicalTwistGap_def (ν : ProbabilityMeasure R2) (η₀ : ℝ) :
    HasClassicalTwistGap ν η₀ =
      (IsClassicalMeasure ν ∧ η₀ ∈ Set.Icc 0 (Real.sqrt 2 / 2) ∧
        (0 : R2) ∈ (ν : Measure R2).support ∧
        vec2 (Real.sqrt 2) (Real.sqrt 2) ∈ (ν : Measure R2).support ∧
        ∀ η ∈ (ν : Measure R2).support,
          η ≠ 0 → η ≠ vec2 (Real.sqrt 2) (Real.sqrt 2) →
            η 0 ∈ Set.Icc η₀ (Real.sqrt 2 - η₀) ∧ η 1 ∈ Set.Icc η₀ (Real.sqrt 2 - η₀)) := by rfl

@[simp, grind =] theorem hasClassicalTwistGap_iff (ν : ProbabilityMeasure R2) (η₀ : ℝ) :
    HasClassicalTwistGap ν η₀ ↔
      IsClassicalMeasure ν ∧ η₀ ∈ Set.Icc 0 (Real.sqrt 2 / 2) ∧
        (0 : R2) ∈ (ν : Measure R2).support ∧
        vec2 (Real.sqrt 2) (Real.sqrt 2) ∈ (ν : Measure R2).support ∧
        ∀ η ∈ (ν : Measure R2).support,
          η ≠ 0 → η ≠ vec2 (Real.sqrt 2) (Real.sqrt 2) →
            η 0 ∈ Set.Icc η₀ (Real.sqrt 2 - η₀) ∧ η 1 ∈ Set.Icc η₀ (Real.sqrt 2 - η₀) := by rfl

/-- Non-vacuity witness: `nuPlus` satisfies `HasClassicalTwistGap nuPlus η₀` for every
$\eta_0 \in [0, \sqrt{2}/2]$ (note $\mathrm{supp}(\nu^{(+)}) = \{(0,0), (\sqrt{2}, \sqrt{2})\}$
has no non-identity points). -/
theorem hasClassicalTwistGap_nuPlus {η₀ : ℝ} (hη₀ : η₀ ∈ Set.Icc 0 (Real.sqrt 2 / 2)) :
    HasClassicalTwistGap nuPlus η₀ := by
  refine ⟨isClassicalMeasure_nuPlus, hη₀, ?_, ?_, fun η hη h0 h2 ↦ ?_⟩
  · rw [nuPlus_toMeasure, Measure.mem_support_iff_forall]
    intro U hU
    have h1 : (2 : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (by norm_num)
    simp only [add_apply, smul_apply, smul_eq_mul]
    refine lt_of_lt_of_le (ENNReal.mul_pos h1 ?_) le_self_add
    rw [Measure.dirac_apply_of_mem (by simpa [vec2_zero_zero] using mem_of_mem_nhds hU)]
    exact one_ne_zero
  · rw [nuPlus_toMeasure, Measure.mem_support_iff_forall]
    intro U hU
    have h1 : (2 : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (by norm_num)
    simp only [add_apply, smul_apply, smul_eq_mul]
    refine lt_of_lt_of_le (ENNReal.mul_pos h1 ?_) le_add_self
    rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]
    exact one_ne_zero
  · exfalso
    rw [nuPlus_toMeasure, Measure.mem_support_iff_forall] at hη
    set d : ℝ := min (dist η (vec2 0 0)) (dist η (vec2 (Real.sqrt 2) (Real.sqrt 2)))
    have hd : 0 < d := lt_min (dist_pos.mpr (by simpa [vec2_zero_zero] using h0)) (dist_pos.mpr h2)
    have hpos := hη (Metric.ball η d) (Metric.ball_mem_nhds η hd)
    have hm0 : (0 : R2) ∉ Metric.ball η d := by
      rw [Metric.mem_ball, not_lt, dist_comm, ← vec2_zero_zero]; exact min_le_left _ _
    have hm2 : vec2 (Real.sqrt 2) (Real.sqrt 2) ∉ Metric.ball η d := by
      rw [Metric.mem_ball, not_lt, dist_comm]; exact min_le_right _ _
    simp [Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet, hm0, hm2] at hpos

/-- Strictly non-vacuous classical twist-gap witness
$\nu_{\mathrm{mid}} = \frac{1}{2}\nu^{(+)} + \frac{1}{2}\delta_{(\sqrt{2}/2, \sqrt{2}/2)}$,
whose support contains the genuine non-identity point $(\sqrt{2}/2, \sqrt{2}/2)$ in addition to
$(0, 0)$ and $(\sqrt{2}, \sqrt{2})$. -/
noncomputable def twistGapMidpointExample : ProbabilityMeasure R2 :=
  ⟨(2 : ℝ≥0∞)⁻¹ • (nuPlus : Measure R2) +
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac (vec2 (Real.sqrt 2 / 2) (Real.sqrt 2 / 2)), ⟨by
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, measure_univ,
      Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one, ← mul_two,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩⟩

theorem twistGapMidpointExample_toMeasure :
    (twistGapMidpointExample : Measure R2) =
      (2 : ℝ≥0∞)⁻¹ • (nuPlus : Measure R2) +
        (2 : ℝ≥0∞)⁻¹ • Measure.dirac (vec2 (Real.sqrt 2 / 2) (Real.sqrt 2 / 2)) := by
  rfl

private lemma map_half_add_half_dirac {μ : Measure R2} {m : R2} {f : R2 → R2}
    (hf : Measurable f) (hμ : μ.map f = μ) (hm : f m = m) :
    ((2 : ℝ≥0∞)⁻¹ • μ + (2 : ℝ≥0∞)⁻¹ • Measure.dirac m).map f =
      (2 : ℝ≥0∞)⁻¹ • μ + (2 : ℝ≥0∞)⁻¹ • Measure.dirac m := by
  ext s hs
  rw [Measure.map_apply hf hs, add_apply, add_apply, smul_apply, smul_apply, smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, ← Measure.map_apply hf hs,
    hμ, Measure.dirac_apply' _ (hs.preimage hf), Measure.dirac_apply' _ hs]
  by_cases hms : m ∈ s
  · simp [Set.indicator_of_mem, hms, hm]
  · simp [Set.indicator_of_notMem, hms, hm]

private lemma mem_support_half_add_half_left {μ₁ μ₂ : Measure R2} {p : R2}
    (hp : p ∈ μ₁.support) :
    p ∈ ((2 : ℝ≥0∞)⁻¹ • μ₁ + (2 : ℝ≥0∞)⁻¹ • μ₂).support := by
  rw [Measure.mem_support_iff_forall] at hp ⊢
  intro U hU
  simp only [add_apply, smul_apply, smul_eq_mul]
  exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (by norm_num)) (hp U hU).ne')
    le_self_add

private lemma mem_support_half_add_half_right {μ₁ μ₂ : Measure R2} {p : R2}
    (hp : p ∈ μ₂.support) :
    p ∈ ((2 : ℝ≥0∞)⁻¹ • μ₁ + (2 : ℝ≥0∞)⁻¹ • μ₂).support := by
  rw [Measure.mem_support_iff_forall] at hp ⊢
  intro U hU
  simp only [add_apply, smul_apply, smul_eq_mul]
  exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (by norm_num)) (hp U hU).ne')
    le_add_self

/-- `twistGapMidpointExample` is a classical measure in $\mathcal{P}(\mathcal{D})^G$. -/
theorem isClassicalMeasure_twistGapMidpointExample :
    IsClassicalMeasure twistGapMidpointExample := by
  rw [isClassicalMeasure_iff]
  have hm_sq : vec2 (Real.sqrt 2 / 2) (Real.sqrt 2 / 2) ∈ ClassicalSquare := by
    rw [mem_classicalSquare_iff, vec2_zero, vec2_one]
    have h2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    exact ⟨⟨by positivity, by linarith⟩, ⟨by positivity, by linarith⟩⟩
  have hrefl : reflR (vec2 (Real.sqrt 2 / 2) (Real.sqrt 2 / 2)) =
      vec2 (Real.sqrt 2 / 2) (Real.sqrt 2 / 2) := by
    rw [reflR_vec2, r2_ext_iff]; simp only [vec2_zero, vec2_one]; constructor <;> ring
  refine ⟨?_, ?_, ?_⟩
  · rw [twistGapMidpointExample_toMeasure, add_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul, (isClassicalMeasure_iff.mp isClassicalMeasure_nuPlus).1,
      Measure.dirac_apply' _ measurableSet_classicalSquare.compl,
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hm_sq)]
    simp
  · rw [twistGapMidpointExample_toMeasure]
    exact map_half_add_half_dirac measurable_reflR
      (isClassicalMeasure_iff.mp isClassicalMeasure_nuPlus).2.1 hrefl
  · rw [twistGapMidpointExample_toMeasure]
    exact map_half_add_half_dirac measurable_chiralSwap
      (isClassicalMeasure_iff.mp isClassicalMeasure_nuPlus).2.2 (chiralSwap_vec2 _ _)

/-- Strictly non-vacuous twist-gap witness: `twistGapMidpointExample` satisfies
`HasClassicalTwistGap twistGapMidpointExample η₀` for every $\eta_0 \in [0, \sqrt{2}/2]$ and
realizes the non-identity support quantifier at the midpoint $(\sqrt{2}/2, \sqrt{2}/2)$. -/
theorem hasClassicalTwistGap_twistGapMidpointExample {η₀ : ℝ}
    (hη₀ : η₀ ∈ Set.Icc 0 (Real.sqrt 2 / 2)) :
    HasClassicalTwistGap twistGapMidpointExample η₀ ∧
      vec2 (Real.sqrt 2 / 2) (Real.sqrt 2 / 2) ∈ (twistGapMidpointExample : Measure R2).support ∧
      vec2 (Real.sqrt 2 / 2) (Real.sqrt 2 / 2) ≠ 0 ∧
      vec2 (Real.sqrt 2 / 2) (Real.sqrt 2 / 2) ≠ vec2 (Real.sqrt 2) (Real.sqrt 2) := by
  have hm_supp :
      vec2 (Real.sqrt 2 / 2)
        (Real.sqrt 2 / 2) ∈ (twistGapMidpointExample : Measure R2).support := by
    rw [twistGapMidpointExample_toMeasure]
    refine mem_support_half_add_half_right ?_
    rw [Measure.mem_support_iff_forall]
    intro U hU
    rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]
    exact one_pos
  have hm_ne0 : vec2 (Real.sqrt 2 / 2) (Real.sqrt 2 / 2) ≠ 0 := fun h ↦ by
    have h0 : Real.sqrt 2 / 2 = 0 := by simpa using congrArg (fun p : R2 ↦ p 0) h
    linarith [Real.sqrt_pos.mpr two_pos]
  have hm_ne2 :
      vec2 (Real.sqrt 2 / 2) (Real.sqrt 2 / 2) ≠ vec2 (Real.sqrt 2) (Real.sqrt 2) := fun h ↦ by
    have h0 : Real.sqrt 2 / 2 = Real.sqrt 2 := by simpa using congrArg (fun p : R2 ↦ p 0) h
    linarith [Real.sqrt_pos.mpr two_pos]
  refine ⟨⟨isClassicalMeasure_twistGapMidpointExample, hη₀, ?_, ?_, fun η hη h0 h2 ↦ ?_⟩,
    hm_supp, hm_ne0, hm_ne2⟩
  · rw [twistGapMidpointExample_toMeasure]
    exact mem_support_half_add_half_left (hasClassicalTwistGap_nuPlus hη₀).2.2.1
  · rw [twistGapMidpointExample_toMeasure]
    exact mem_support_half_add_half_left (hasClassicalTwistGap_nuPlus hη₀).2.2.2.1
  · have hm_eq : η = vec2 (Real.sqrt 2 / 2) (Real.sqrt 2 / 2) := by
      by_contra hm
      rw [twistGapMidpointExample_toMeasure, nuPlus_toMeasure,
        Measure.mem_support_iff_forall] at hη
      set d : ℝ := min (dist η (vec2 0 0))
        (min (dist η (vec2 (Real.sqrt 2) (Real.sqrt 2)))
          (dist η (vec2 (Real.sqrt 2 / 2) (Real.sqrt 2 / 2))))
      have hd : 0 < d := lt_min (dist_pos.mpr (by simpa [vec2_zero_zero] using h0))
        (lt_min (dist_pos.mpr h2) (dist_pos.mpr hm))
      have hpos := hη (Metric.ball η d) (Metric.ball_mem_nhds η hd)
      have hb0 : (0 : R2) ∉ Metric.ball η d := by
        rw [Metric.mem_ball, not_lt, dist_comm, ← vec2_zero_zero]; exact min_le_left _ _
      have hb2 : vec2 (Real.sqrt 2) (Real.sqrt 2) ∉ Metric.ball η d := by
        rw [Metric.mem_ball, not_lt, dist_comm]
        exact (min_le_right _ _).trans (min_le_left _ _)
      have hbm : vec2 (Real.sqrt 2 / 2) (Real.sqrt 2 / 2) ∉ Metric.ball η d := by
        rw [Metric.mem_ball, not_lt, dist_comm]
        exact (min_le_right _ _).trans (min_le_right _ _)
      simp [Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet, hb0, hb2, hbm] at hpos
    subst hm_eq
    simp only [vec2_zero, vec2_one, Set.mem_Icc]
    exact ⟨⟨hη₀.2, by linarith [hη₀.2]⟩, ⟨hη₀.2, by linarith [hη₀.2]⟩⟩

/-- Upper-bound twist-gap coherent-state rate function $\lambda_{\eta_0}(\boldsymbol{x})$
corresponding to a diamond support with vertices $(0,0)$, $(\sqrt{2} - \eta_0, \eta_0)$,
$(\eta_0, \sqrt{2} - \eta_0)$, and $(\sqrt{2}, \sqrt{2})$. -/
noncomputable def twistGapUpperRate (η₀ : ℝ) (x : R2) : ℝ :=
  max (max 0 (x 0 + x 1))
    (max ((1 - η₀ / Real.sqrt 2) * x 0 + (η₀ / Real.sqrt 2) * x 1)
      ((η₀ / Real.sqrt 2) * x 0 + (1 - η₀ / Real.sqrt 2) * x 1))

theorem twistGapUpperRate_def (η₀ : ℝ) (x : R2) :
    twistGapUpperRate η₀ x =
      max (max 0 (x 0 + x 1))
        (max ((1 - η₀ / Real.sqrt 2) * x 0 + (η₀ / Real.sqrt 2) * x 1)
          ((η₀ / Real.sqrt 2) * x 0 + (1 - η₀ / Real.sqrt 2) * x 1)) := by rfl

@[simp, grind =] theorem twistGapUpperRate_apply (η₀ : ℝ) (x : R2) :
    twistGapUpperRate η₀ x =
      max (max 0 (x 0 + x 1))
        (max ((1 - η₀ / Real.sqrt 2) * x 0 + (η₀ / Real.sqrt 2) * x 1)
          ((η₀ / Real.sqrt 2) * x 0 + (1 - η₀ / Real.sqrt 2) * x 1)) := by rfl

private lemma inner_twistGap_vertices (η₀ : ℝ) (x : R2) :
    ⟪x, vec2 (Real.sqrt 2 - η₀) η₀⟫_ℝ / Real.sqrt 2 =
      (1 - η₀ / Real.sqrt 2) * x 0 + (η₀ / Real.sqrt 2) * x 1 ∧
    ⟪x, vec2 η₀ (Real.sqrt 2 - η₀)⟫_ℝ / Real.sqrt 2 =
      (η₀ / Real.sqrt 2) * x 0 + (1 - η₀ / Real.sqrt 2) * x 1 ∧
    ⟪x, vec2 (Real.sqrt 2) (Real.sqrt 2)⟫_ℝ / Real.sqrt 2 = x 0 + x 1 := by
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [r2_inner_eq, vec2_zero, vec2_one]; field_simp [h2]
  · rw [r2_inner_eq, vec2_zero, vec2_one]; field_simp [h2]
  · rw [r2_inner_eq, vec2_zero, vec2_one]; field_simp [h2]

/-- Explicit four-corner exponential limit representation of `twistGapUpperRate`:
$\lim_{\Delta \to \infty} \Delta^{-1} \log(1 + e^{\Delta((1 - \eta_0/\sqrt{2})x_0 +
(\eta_0/\sqrt{2})x_1)} + e^{\Delta((\eta_0/\sqrt{2})x_0 + (1 - \eta_0/\sqrt{2})x_1)} +
e^{\Delta(x_0 + x_1)}) = \lambda_{\eta_0}(\boldsymbol{x})$. -/
theorem tendsto_twistGapUpperRate_log_sum (η₀ : ℝ) (x : R2) :
    Filter.Tendsto
      (fun Δ : ℝ ↦ Δ⁻¹ * Real.log (1 +
        Real.exp (Δ * ((1 - η₀ / Real.sqrt 2) * x 0 + (η₀ / Real.sqrt 2) * x 1)) +
        Real.exp (Δ * ((η₀ / Real.sqrt 2) * x 0 + (1 - η₀ / Real.sqrt 2) * x 1)) +
        Real.exp (Δ * (x 0 + x 1))))
      Filter.atTop (𝓝 (twistGapUpperRate η₀ x)) := by
  set a : ℝ := (1 - η₀ / Real.sqrt 2) * x 0 + (η₀ / Real.sqrt 2) * x 1
  set b : ℝ := (η₀ / Real.sqrt 2) * x 0 + (1 - η₀ / Real.sqrt 2) * x 1
  set c : ℝ := x 0 + x 1
  set M : ℝ := twistGapUpperRate η₀ x
  have hM : M = max (max 0 c) (max a b) := rfl
  have h0M : 0 ≤ M := hM ▸ le_trans (le_max_left 0 c) (le_max_left _ _)
  have hcM : c ≤ M := hM ▸ le_trans (le_max_right 0 c) (le_max_left _ _)
  have haM : a ≤ M := hM ▸ le_trans (le_max_left a b) (le_max_right _ _)
  have hbM : b ≤ M := hM ▸ le_trans (le_max_right a b) (le_max_right _ _)
  have hlow_tend : Filter.Tendsto (fun _ : ℝ ↦ M) Filter.atTop (𝓝 M) := tendsto_const_nhds
  have hup_tend : Filter.Tendsto (fun Δ : ℝ ↦ M + Δ⁻¹ * Real.log 4) Filter.atTop (𝓝 M) := by
    simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.mul_const (Real.log 4))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend hup_tend ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with Δ hΔ
    set S : ℝ := 1 + Real.exp (Δ * a) + Real.exp (Δ * b) + Real.exp (Δ * c)
    have hS_pos : 0 < S := by positivity
    have hM_le_S : Real.exp (Δ * M) ≤ S := by
      have ha_pos : 0 < Real.exp (Δ * a) := Real.exp_pos _
      have hb_pos : 0 < Real.exp (Δ * b) := Real.exp_pos _
      have hc_pos : 0 < Real.exp (Δ * c) := Real.exp_pos _
      have e1 : (1 : ℝ) ≤ S := by dsimp [S]; linarith
      have ea : Real.exp (Δ * a) ≤ S := by dsimp [S]; linarith
      have eb : Real.exp (Δ * b) ≤ S := by dsimp [S]; linarith
      have ec : Real.exp (Δ * c) ≤ S := by dsimp [S]; linarith
      rcases le_total (max 0 c) (max a b) with h12 | h21
      · have hMeq : M = max a b := max_eq_right h12
        rcases le_total a b with hab | hba
        · rw [hMeq, max_eq_right hab]; exact eb
        · rw [hMeq, max_eq_left hba]; exact ea
      · have hMeq : M = max 0 c := max_eq_left h21
        rcases le_total 0 c with h0c | hc0
        · rw [hMeq, max_eq_right h0c]; exact ec
        · rw [hMeq, max_eq_left hc0, mul_zero, Real.exp_zero]; exact e1
    have hlog := Real.log_le_log (Real.exp_pos _) hM_le_S
    rw [Real.log_exp] at hlog
    calc M = Δ⁻¹ * (Δ * M) := by field_simp [hΔ.ne']
      _ ≤ Δ⁻¹ * Real.log S := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hΔ.le)
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with Δ hΔ
    set S : ℝ := 1 + Real.exp (Δ * a) + Real.exp (Δ * b) + Real.exp (Δ * c)
    have hS_pos : 0 < S := by positivity
    have hS_le : S ≤ 4 * Real.exp (Δ * M) := by
      have e1 : (1 : ℝ) ≤ Real.exp (Δ * M) := Real.one_le_exp (mul_nonneg hΔ.le h0M)
      have ea : Real.exp (Δ * a) ≤ Real.exp (Δ * M) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left haM hΔ.le)
      have eb : Real.exp (Δ * b) ≤ Real.exp (Δ * M) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hbM hΔ.le)
      have ec : Real.exp (Δ * c) ≤ Real.exp (Δ * M) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcM hΔ.le)
      dsimp only [S]; linarith
    have hlog := Real.log_le_log hS_pos hS_le
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog
    calc Δ⁻¹ * Real.log S
        ≤ Δ⁻¹ * (Real.log 4 + Δ * M) := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hΔ.le)
      _ = M + Δ⁻¹ * Real.log 4 := by field_simp [hΔ.ne']; ring

/-- Piecewise four-region characterization of `twistGapUpperRate` for $\eta_0 \in
(0, \sqrt{2}/2]$ (`\label{ratetwistgap}`).
With $c = \eta_0 / \sqrt{2}$, $a = (1 - c) x_0 + c x_1$, and $b = c x_0 + (1 - c) x_1$,
the four regions are determined by the signs of $a$ and $b$, matching the half-planes
$H^\bullet(\kappa)$ with $\kappa = (\eta_0 - \sqrt{2}) / \eta_0 < 0$ in `main.tex:1143-1148`. -/
theorem twistGapUpperRate_cases (η₀ : ℝ) (x : R2) :
    let c := η₀ / Real.sqrt 2
    let a := (1 - c) * x 0 + c * x 1
    let b := c * x 0 + (1 - c) * x 1
    (a ≤ 0 ∧ b ≤ 0 → twistGapUpperRate η₀ x = 0) ∧
    (0 ≤ a ∧ b ≤ 0 → twistGapUpperRate η₀ x = a) ∧
    (a ≤ 0 ∧ 0 ≤ b → twistGapUpperRate η₀ x = b) ∧
    (0 ≤ a ∧ 0 ≤ b → twistGapUpperRate η₀ x = x 0 + x 1) := by
  intro c a b
  have hab : a + b = x 0 + x 1 := by dsimp [a, b]; ring
  refine ⟨fun ⟨ha, hb⟩ ↦ ?_, fun ⟨ha, hb⟩ ↦ ?_, fun ⟨ha, hb⟩ ↦ ?_, fun ⟨ha, hb⟩ ↦ ?_⟩
  · change max (max 0 (x 0 + x 1)) (max a b) = 0
    have hc : x 0 + x 1 ≤ 0 := by linarith
    rw [max_eq_left hc, max_eq_left (max_le ha hb)]
  · change max (max 0 (x 0 + x 1)) (max a b) = a
    have hmax : max 0 (x 0 + x 1) ≤ a := max_le ha (by linarith)
    rw [max_eq_left (by linarith : b ≤ a), max_eq_right hmax]
  · change max (max 0 (x 0 + x 1)) (max a b) = b
    have hmax : max 0 (x 0 + x 1) ≤ b := max_le hb (by linarith)
    rw [max_eq_right (by linarith : a ≤ b), max_eq_right hmax]
  · change max (max 0 (x 0 + x 1)) (max a b) = x 0 + x 1
    have h0c : 0 ≤ x 0 + x 1 := by linarith
    have hmax : max a b ≤ x 0 + x 1 := max_le (by linarith) (by linarith)
    rw [max_eq_right h0c, max_eq_left hmax]

/-- Non-universal region $D_{\mathrm{non-univ.\,heavy}}^{(\eta_0)} \subset \mathbb{R}^2$
determined by the classical twist gap $\eta_0 \in (0, \sqrt{2}/2]$ (`main.tex:1166-1167`). -/
noncomputable def nonUnivHeavy (η₀ : ℝ) : Set R2 :=
  let κ₁ := (η₀ - Real.sqrt 2) / η₀
  let κ₂ := η₀ / (η₀ - Real.sqrt 2)
  {x : R2 | (x 1 ≤ κ₁ * x 0 ∧ κ₂ * x 0 ≤ x 1) ∨ (κ₁ * x 0 ≤ x 1 ∧ x 1 ≤ κ₂ * x 0)}

theorem mem_nonUnivHeavy_iff {η₀ : ℝ} {x : R2} :
    x ∈ nonUnivHeavy η₀ ↔
      (x 1 ≤ ((η₀ - Real.sqrt 2) / η₀) * x 0 ∧ (η₀ / (η₀ - Real.sqrt 2)) * x 0 ≤ x 1) ∨
      (((η₀ - Real.sqrt 2) / η₀) * x 0 ≤ x 1 ∧ x 1 ≤ (η₀ / (η₀ - Real.sqrt 2)) * x 0) := by
  rfl

theorem mem_nonUnivHeavy_iff_linear {η₀ : ℝ} (hη₀_pos : 0 < η₀) (hη₀_lt : η₀ < Real.sqrt 2)
    {x : R2} :
    x ∈ nonUnivHeavy η₀ ↔
      ((1 - η₀ / Real.sqrt 2) * x 0 + (η₀ / Real.sqrt 2) * x 1 ≤ 0 ∧
        0 ≤ (η₀ / Real.sqrt 2) * x 0 + (1 - η₀ / Real.sqrt 2) * x 1) ∨
      (0 ≤ (1 - η₀ / Real.sqrt 2) * x 0 + (η₀ / Real.sqrt 2) * x 1 ∧
        (η₀ / Real.sqrt 2) * x 0 + (1 - η₀ / Real.sqrt 2) * x 1 ≤ 0) := by
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hdiff_pos : 0 < Real.sqrt 2 - η₀ := sub_pos.mpr hη₀_lt
  have hdiff_ne : η₀ - Real.sqrt 2 ≠ 0 := sub_ne_zero.mpr hη₀_lt.ne
  have h1 : (1 - η₀ / Real.sqrt 2) * x 0 + (η₀ / Real.sqrt 2) * x 1 ≤ 0 ↔
      x 1 ≤ ((η₀ - Real.sqrt 2) / η₀) * x 0 := by
    have hid : (1 - η₀ / Real.sqrt 2) * x 0 + (η₀ / Real.sqrt 2) * x 1 =
        (η₀ / Real.sqrt 2) * (x 1 - ((η₀ - Real.sqrt 2) / η₀) * x 0) := by
      field_simp [h2pos.ne', hη₀_pos.ne']; ring
    rw [hid, mul_nonpos_iff, sub_nonpos]
    have hpos := div_pos hη₀_pos h2pos
    constructor
    · rintro (⟨_, h⟩ | ⟨h, _⟩)
      · exact h
      · linarith
    · intro h; exact Or.inl ⟨hpos.le, h⟩
  have h2 : 0 ≤ (1 - η₀ / Real.sqrt 2) * x 0 + (η₀ / Real.sqrt 2) * x 1 ↔
      ((η₀ - Real.sqrt 2) / η₀) * x 0 ≤ x 1 := by
    have hid : (1 - η₀ / Real.sqrt 2) * x 0 + (η₀ / Real.sqrt 2) * x 1 =
        (η₀ / Real.sqrt 2) * (x 1 - ((η₀ - Real.sqrt 2) / η₀) * x 0) := by
      field_simp [h2pos.ne', hη₀_pos.ne']; ring
    rw [hid, mul_nonneg_iff_of_pos_left (div_pos hη₀_pos h2pos), sub_nonneg]
  have h3 : 0 ≤ (η₀ / Real.sqrt 2) * x 0 + (1 - η₀ / Real.sqrt 2) * x 1 ↔
      (η₀ / (η₀ - Real.sqrt 2)) * x 0 ≤ x 1 := by
    have hid : (η₀ / Real.sqrt 2) * x 0 + (1 - η₀ / Real.sqrt 2) * x 1 =
        ((Real.sqrt 2 - η₀) / Real.sqrt 2) * (x 1 - (η₀ / (η₀ - Real.sqrt 2)) * x 0) := by
      field_simp [h2pos.ne', hdiff_ne]; ring
    rw [hid, mul_nonneg_iff_of_pos_left (div_pos hdiff_pos h2pos), sub_nonneg]
  have h4 : (η₀ / Real.sqrt 2) * x 0 + (1 - η₀ / Real.sqrt 2) * x 1 ≤ 0 ↔
      x 1 ≤ (η₀ / (η₀ - Real.sqrt 2)) * x 0 := by
    have hid : (η₀ / Real.sqrt 2) * x 0 + (1 - η₀ / Real.sqrt 2) * x 1 =
        ((Real.sqrt 2 - η₀) / Real.sqrt 2) * (x 1 - (η₀ / (η₀ - Real.sqrt 2)) * x 0) := by
      field_simp [h2pos.ne', hdiff_ne]; ring
    rw [hid, mul_nonpos_iff, sub_nonpos]
    have hpos := div_pos hdiff_pos h2pos
    constructor
    · rintro (⟨_, h⟩ | ⟨h, _⟩)
      · exact h
      · linarith
    · intro h; exact Or.inl ⟨hpos.le, h⟩
  rw [mem_nonUnivHeavy_iff, h1, h2, h3, h4]

/-- **Universal and twist-gap bounds on coherent-state rate functions (`\label{selectbounds}`)**:
if $\nu$ has classical twist gap $\eta_0$, then $\max(0, x_0 + x_1) \le
\tilde{\lambda}_\nu(\boldsymbol{x}) \le \lambda_{\eta_0}(\boldsymbol{x})$ for all
$\boldsymbol{x} \in \mathbb{R}^2$. -/
theorem coherentStateRateFn_twistGap_bounds {ν : ProbabilityMeasure R2} {η₀ : ℝ}
    (hgap : HasClassicalTwistGap ν η₀) (x : R2) :
    max 0 (x 0 + x 1) ≤ coherentStateRateFn ν x ∧
      coherentStateRateFn ν x ≤ twistGapUpperRate η₀ x := by
  obtain ⟨hν, hη₀_mem, h0_mem, h2_mem, hsupp⟩ := hgap
  have hsupp_eq := hν.coherentStateRateFn_eq_supportFunction x
  have hbdd : Bornology.IsBounded (ν : Measure R2).support := hν.isCompact_support.isBounded
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hlow0 : 0 ≤ coherentStateRateFn ν x := by
    rw [hsupp_eq]
    simpa using ProbabilityTheory.le_supportFunction hbdd h0_mem (θ := (Real.sqrt 2)⁻¹ • x)
  have hlow1 : x 0 + x 1 ≤ coherentStateRateFn ν x := by
    rw [hsupp_eq]
    have hle := ProbabilityTheory.le_supportFunction hbdd h2_mem (θ := (Real.sqrt 2)⁻¹ • x)
    rw [inner_smul_left, r2_inner_eq, vec2_zero, vec2_one] at hle
    have hmul : (Real.sqrt 2)⁻¹ * (x 0 * Real.sqrt 2 + x 1 * Real.sqrt 2) = x 0 + x 1 := by
      field_simp [h2pos.ne']
    simpa only [conj_trivial, hmul] using hle
  refine ⟨max_le hlow0 hlow1, ?_⟩
  rw [hsupp_eq]
  apply ProbabilityTheory.supportFunction_le
    (Measure.nonempty_support (IsProbabilityMeasure.ne_zero (ν : Measure R2)))
  intro η hη
  rw [inner_smul_left, conj_trivial]
  have hid_div : (Real.sqrt 2)⁻¹ * ⟪x, η⟫_ℝ = ⟪x, η⟫_ℝ / Real.sqrt 2 := by ring
  rw [hid_div]
  by_cases h0 : η = 0
  · subst h0; simp only [inner_zero_right, zero_div]
    exact le_trans (le_max_left 0 _) (le_max_left _ _)
  by_cases h2 : η = vec2 (Real.sqrt 2) (Real.sqrt 2)
  · subst h2
    rw [(inner_twistGap_vertices η₀ x).2.2]
    exact le_trans (le_max_right 0 _) (le_max_left _ _)
  obtain ⟨⟨h0_lo, h0_hi⟩, ⟨h1_lo, h1_hi⟩⟩ := hsupp η hη h0 h2
  set c : ℝ := η₀ / Real.sqrt 2
  set m : ℝ := twistGapUpperRate η₀ x
  have hm0 : 0 ≤ m := le_trans (le_max_left 0 _) (le_max_left _ _)
  have hmc : x 0 + x 1 ≤ m := le_trans (le_max_right 0 _) (le_max_left _ _)
  have hma : (1 - c) * x 0 + c * x 1 ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hmb : c * x 0 + (1 - c) * x 1 ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  have h2ne : Real.sqrt 2 ≠ 0 := h2pos.ne'
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  rw [r2_inner_eq]
  rcases eq_or_lt_of_le hη₀_mem.2 with hη₀_eq | hη₀_lt
  · have hη0 : η 0 = Real.sqrt 2 / 2 := by linarith
    have hη1 : η 1 = Real.sqrt 2 / 2 := by linarith
    have hid_val : (x 0 * η 0 + x 1 * η 1) / Real.sqrt 2 = (x 0 + x 1) / 2 := by
      rw [hη0, hη1]; field_simp [h2ne]
    rw [hid_val]
    linarith
  · set d := Real.sqrt 2 - 2 * η₀
    have hd_pos : 0 < d := sub_pos.mpr (by linarith)
    have hd_ne : d ≠ 0 := hd_pos.ne'
    have h12c : 1 - 2 * c = d / Real.sqrt 2 := by dsimp only [c, d]; field_simp [h2ne]
    rcases le_total (η 0 + η 1) (Real.sqrt 2) with hsum_le | hsum_ge
    · set u := ((η 0 + η 1) * (1 - 2 * c) + (η 0 - η 1)) / (2 * d)
      set v := ((η 0 + η 1) * (1 - 2 * c) - (η 0 - η 1)) / (2 * d)
      have hu_nn : 0 ≤ u := by
        refine div_nonneg ?_ (by positivity)
        have hid : (η 0 + η 1) * (1 - 2 * c) + (η 0 - η 1) =
            2 * η₀ * (Real.sqrt 2 - η₀ - η 1) / Real.sqrt 2 +
              2 * (η 0 - η₀) * (Real.sqrt 2 - η₀) / Real.sqrt 2 := by
          rw [h12c]; dsimp only [d]; field_simp [h2ne]; ring
        rw [hid]
        have h_term1 : 0 ≤ 2 * η₀ * (Real.sqrt 2 - η₀ - η 1) / Real.sqrt 2 :=
          div_nonneg (mul_nonneg (mul_nonneg zero_le_two hη₀_mem.1) (by linarith)) h2pos.le
        have h_term2 : 0 ≤ 2 * (η 0 - η₀) * (Real.sqrt 2 - η₀) / Real.sqrt 2 :=
          div_nonneg (mul_nonneg (mul_nonneg zero_le_two (by linarith)) (by linarith)) h2pos.le
        linarith
      have hv_nn : 0 ≤ v := by
        refine div_nonneg ?_ (by positivity)
        have hid : (η 0 + η 1) * (1 - 2 * c) - (η 0 - η 1) =
            2 * η₀ * (Real.sqrt 2 - η₀ - η 0) / Real.sqrt 2 +
              2 * (η 1 - η₀) * (Real.sqrt 2 - η₀) / Real.sqrt 2 := by
          rw [h12c]; dsimp only [d]; field_simp [h2ne]; ring
        rw [hid]
        have h_term1 : 0 ≤ 2 * η₀ * (Real.sqrt 2 - η₀ - η 0) / Real.sqrt 2 :=
          div_nonneg (mul_nonneg (mul_nonneg zero_le_two hη₀_mem.1) (by linarith)) h2pos.le
        have h_term2 : 0 ≤ 2 * (η 1 - η₀) * (Real.sqrt 2 - η₀) / Real.sqrt 2 :=
          div_nonneg (mul_nonneg (mul_nonneg zero_le_two (by linarith)) (by linarith)) h2pos.le
        linarith
      have huv_sum : u + v = (η 0 + η 1) / Real.sqrt 2 := by
        dsimp only [u, v]; rw [h12c]; field_simp [hd_ne, h2ne]; ring
      have huv_le : u + v ≤ 1 := huv_sum.symm ▸ (div_le_one h2pos).mpr hsum_le
      have huv_sub : (u - v) * (1 - 2 * c) = (η 0 - η 1) / Real.sqrt 2 := by
        dsimp only [u, v]
        rw [h12c]
        have hsub : ((η 0 + η 1) * (d / Real.sqrt 2) + (η 0 - η 1)) / (2 * d) -
            ((η 0 + η 1) * (d / Real.sqrt 2) - (η 0 - η 1)) / (2 * d) =
            (η 0 - η 1) / d := by
          field_simp [hd_ne]; ring
        rw [hsub]
        field_simp [hd_ne, h2ne]
      have hcoord0 : u * (1 - c) + v * c = η 0 / Real.sqrt 2 := by
        calc u * (1 - c) + v * c
            = ((u + v) + (u - v) * (1 - 2 * c)) / 2 := by ring
          _ = ((η 0 + η 1) / Real.sqrt 2 + (η 0 - η 1) / Real.sqrt 2) / 2 := by
              rw [huv_sum, huv_sub]
          _ = η 0 / Real.sqrt 2 := by ring
      have hcoord1 : u * c + v * (1 - c) = η 1 / Real.sqrt 2 := by
        calc u * c + v * (1 - c)
            = ((u + v) - (u - v) * (1 - 2 * c)) / 2 := by ring
          _ = ((η 0 + η 1) / Real.sqrt 2 - (η 0 - η 1) / Real.sqrt 2) / 2 := by
              rw [huv_sum, huv_sub]
          _ = η 1 / Real.sqrt 2 := by ring
      have hid_val : (x 0 * η 0 + x 1 * η 1) / Real.sqrt 2 =
          u * ((1 - c) * x 0 + c * x 1) + v * (c * x 0 + (1 - c) * x 1) := by
        calc (x 0 * η 0 + x 1 * η 1) / Real.sqrt 2
            = x 0 * (η 0 / Real.sqrt 2) + x 1 * (η 1 / Real.sqrt 2) := by ring
          _ = x 0 * (u * (1 - c) + v * c) + x 1 * (u * c + v * (1 - c)) := by rw [hcoord0, hcoord1]
          _ = u * ((1 - c) * x 0 + c * x 1) + v * (c * x 0 + (1 - c) * x 1) := by ring
      rw [hid_val]
      nlinarith
    · set η0' := Real.sqrt 2 - η 0
      set η1' := Real.sqrt 2 - η 1
      have hsum' : η0' + η1' ≤ Real.sqrt 2 := by dsimp [η0', η1']; linarith
      set u := ((η0' + η1') * (1 - 2 * c) + (η0' - η1')) / (2 * d)
      set v := ((η0' + η1') * (1 - 2 * c) - (η0' - η1')) / (2 * d)
      have hu_nn : 0 ≤ u := by
        refine div_nonneg ?_ (by positivity)
        have hid : (η0' + η1') * (1 - 2 * c) + (η0' - η1') =
            2 * η₀ * (Real.sqrt 2 - η₀ - η1') / Real.sqrt 2 +
              2 * (η0' - η₀) * (Real.sqrt 2 - η₀) / Real.sqrt 2 := by
          rw [h12c]; dsimp only [d]; field_simp [h2ne]; ring
        rw [hid]
        have h_term1 : 0 ≤ 2 * η₀ * (Real.sqrt 2 - η₀ - η1') / Real.sqrt 2 :=
          div_nonneg (mul_nonneg (mul_nonneg zero_le_two hη₀_mem.1)
            (by dsimp [η1']; linarith)) h2pos.le
        have h_term2 : 0 ≤ 2 * (η0' - η₀) * (Real.sqrt 2 - η₀) / Real.sqrt 2 :=
          div_nonneg (mul_nonneg (mul_nonneg zero_le_two (by dsimp [η0']; linarith))
            (by linarith)) h2pos.le
        linarith
      have hv_nn : 0 ≤ v := by
        refine div_nonneg ?_ (by positivity)
        have hid : (η0' + η1') * (1 - 2 * c) - (η0' - η1') =
            2 * η₀ * (Real.sqrt 2 - η₀ - η0') / Real.sqrt 2 +
              2 * (η1' - η₀) * (Real.sqrt 2 - η₀) / Real.sqrt 2 := by
          rw [h12c]; dsimp only [d]; field_simp [h2ne]; ring
        rw [hid]
        have h_term1 : 0 ≤ 2 * η₀ * (Real.sqrt 2 - η₀ - η0') / Real.sqrt 2 :=
          div_nonneg (mul_nonneg (mul_nonneg zero_le_two hη₀_mem.1)
            (by dsimp [η0']; linarith)) h2pos.le
        have h_term2 : 0 ≤ 2 * (η1' - η₀) * (Real.sqrt 2 - η₀) / Real.sqrt 2 :=
          div_nonneg (mul_nonneg (mul_nonneg zero_le_two (by dsimp [η1']; linarith))
            (by linarith)) h2pos.le
        linarith
      have huv_sum : u + v = (η0' + η1') / Real.sqrt 2 := by
        dsimp only [u, v]; rw [h12c]; field_simp [hd_ne, h2ne]; ring
      have huv_le : u + v ≤ 1 := huv_sum.symm ▸ (div_le_one h2pos).mpr hsum'
      have huv_sub : (u - v) * (1 - 2 * c) = (η0' - η1') / Real.sqrt 2 := by
        dsimp only [u, v]
        rw [h12c]
        have hsub : ((η0' + η1') * (d / Real.sqrt 2) + (η0' - η1')) / (2 * d) -
            ((η0' + η1') * (d / Real.sqrt 2) - (η0' - η1')) / (2 * d) =
            (η0' - η1') / d := by
          field_simp [hd_ne]; ring
        rw [hsub]
        field_simp [hd_ne, h2ne]
      have hcoord0' : u * (1 - c) + v * c = η0' / Real.sqrt 2 := by
        calc u * (1 - c) + v * c
            = ((u + v) + (u - v) * (1 - 2 * c)) / 2 := by ring
          _ = ((η0' + η1') / Real.sqrt 2 + (η0' - η1') / Real.sqrt 2) / 2 := by
              rw [huv_sum, huv_sub]
          _ = η0' / Real.sqrt 2 := by ring
      have hcoord1' : u * c + v * (1 - c) = η1' / Real.sqrt 2 := by
        calc u * c + v * (1 - c)
            = ((u + v) - (u - v) * (1 - 2 * c)) / 2 := by ring
          _ = ((η0' + η1') / Real.sqrt 2 - (η0' - η1') / Real.sqrt 2) / 2 := by
              rw [huv_sum, huv_sub]
          _ = η1' / Real.sqrt 2 := by ring
      have hid_val : (x 0 * η 0 + x 1 * η 1) / Real.sqrt 2 =
          (1 - (u + v)) * (x 0 + x 1) +
            u * (c * x 0 + (1 - c) * x 1) + v * ((1 - c) * x 0 + c * x 1) := by
        have h0_id : 1 - (u + v) + u * c + v * (1 - c) = η 0 / Real.sqrt 2 := by
          have h1 : η 0 / Real.sqrt 2 = 1 - η0' / Real.sqrt 2 := by
            dsimp [η0']; field_simp [h2ne]; ring
          rw [h1, ← hcoord0']
          ring
        have h1_id : 1 - (u + v) + u * (1 - c) + v * c = η 1 / Real.sqrt 2 := by
          have h1 : η 1 / Real.sqrt 2 = 1 - η1' / Real.sqrt 2 := by
            dsimp [η1']; field_simp [h2ne]; ring
          rw [h1, ← hcoord1']
          ring
        calc (x 0 * η 0 + x 1 * η 1) / Real.sqrt 2
            = x 0 * (η 0 / Real.sqrt 2) + x 1 * (η 1 / Real.sqrt 2) := by ring
          _ = x 0 * (1 - (u + v) + u * c + v * (1 - c)) +
                x 1 * (1 - (u + v) + u * (1 - c) + v * c) := by rw [h0_id, h1_id]
          _ = (1 - (u + v)) * (x 0 + x 1) +
                u * (c * x 0 + (1 - c) * x 1) + v * ((1 - c) * x 0 + c * x 1) := by ring
      rw [hid_val]
      have hw : 0 ≤ 1 - (u + v) := sub_nonneg.mpr huv_le
      calc (1 - (u + v)) * (x 0 + x 1) + u * (c * x 0 + (1 - c) * x 1) +
            v * ((1 - c) * x 0 + c * x 1)
          ≤ (1 - (u + v)) * m + u * m + v * m :=
            add_le_add (add_le_add (mul_le_mul_of_nonneg_left hmc hw)
              (mul_le_mul_of_nonneg_left hmb hu_nn))
              (mul_le_mul_of_nonneg_left hma hv_nn)
        _ = m := by ring

/-- On the universal regions where both half-plane coordinates have the same sign, any
coherent-state rate function with twist gap $\eta_0$ agrees with `twistGapUpperRate η₀`. -/
theorem coherentStateRateFn_eq_twistGapUpperRate_of_univ {ν : ProbabilityMeasure R2} {η₀ : ℝ}
    (hgap : HasClassicalTwistGap ν η₀) {x : R2}
    (huniv :
      ((1 - η₀ / Real.sqrt 2) * x 0 + (η₀ / Real.sqrt 2) * x 1 ≤ 0 ∧
        (η₀ / Real.sqrt 2) * x 0 + (1 - η₀ / Real.sqrt 2) * x 1 ≤ 0) ∨
      (0 ≤ (1 - η₀ / Real.sqrt 2) * x 0 + (η₀ / Real.sqrt 2) * x 1 ∧
        0 ≤ (η₀ / Real.sqrt 2) * x 0 + (1 - η₀ / Real.sqrt 2) * x 1)) :
    coherentStateRateFn ν x = twistGapUpperRate η₀ x := by
  have hbd := coherentStateRateFn_twistGap_bounds hgap x
  have hcases := twistGapUpperRate_cases η₀ x
  dsimp only at hcases
  rcases huniv with hneg | hpos
  · have hzero : twistGapUpperRate η₀ x = 0 := hcases.1 hneg
    have hlow : 0 ≤ coherentStateRateFn ν x := (le_max_left 0 _).trans hbd.1
    linarith [hbd.2]
  · have hsum : twistGapUpperRate η₀ x = x 0 + x 1 := hcases.2.2.2 hpos
    have hlow : x 0 + x 1 ≤ coherentStateRateFn ν x := (le_max_right 0 _).trans hbd.1
    linarith [hbd.2]

/-! ### 2. Parallel to the HKS and DPQ torus analysis -/

/-- Dey–Pal–Qiao (DPQ) boundary threshold function
$f(\zeta; y) = \frac{1}{2}\left(\zeta (2 - y) + \sqrt{\zeta^2 (2 - y)^2 + 4 (1 - \zeta)}\right)$
(`main.tex:1218`). -/
noncomputable def dpqAuxFn (ζ y : ℝ) : ℝ :=
  (ζ * (2 - y) + Real.sqrt (ζ ^ 2 * (2 - y) ^ 2 + 4 * (1 - ζ))) / 2

theorem dpqAuxFn_def (ζ y : ℝ) :
    dpqAuxFn ζ y = (ζ * (2 - y) + Real.sqrt (ζ ^ 2 * (2 - y) ^ 2 + 4 * (1 - ζ))) / 2 := by rfl

@[simp, grind =] theorem dpqAuxFn_apply (ζ y : ℝ) :
    dpqAuxFn ζ y = (ζ * (2 - y) + Real.sqrt (ζ ^ 2 * (2 - y) ^ 2 + 4 * (1 - ζ))) / 2 := by rfl

/-- Torus coherent-state temperature map $\beta(x) = \frac{1}{2}(-x + \sqrt{16\pi^2 + x^2})$
inverting $x(\beta) = 4\pi^2 / \beta - \beta$ (`\label{cohstatetorus}`, `main.tex:1240`). -/
noncomputable def torusCohStateBetaOfX (x : ℝ) : ℝ :=
  (-x + Real.sqrt (16 * Real.pi ^ 2 + x ^ 2)) / 2

theorem torusCohStateBetaOfX_def (x : ℝ) :
    torusCohStateBetaOfX x = (-x + Real.sqrt (16 * Real.pi ^ 2 + x ^ 2)) / 2 := by rfl

/-- Forward map $x(\beta) = 4\pi^2 / \beta - \beta$ (`\label{cohstatetorus}`). -/
noncomputable def torusCohStateXOfBeta (β : ℝ) : ℝ := 4 * Real.pi ^ 2 / β - β

theorem torusCohStateXOfBeta_def (β : ℝ) :
    torusCohStateXOfBeta β = 4 * Real.pi ^ 2 / β - β := by rfl

theorem torusCohStateBetaOfX_pos (x : ℝ) : 0 < torusCohStateBetaOfX x := by
  rw [torusCohStateBetaOfX_def]
  have hpi : 0 < 16 * Real.pi ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)
  have hlt : |x| < Real.sqrt (16 * Real.pi ^ 2 + x ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg x) (lt_add_of_pos_left _ hpi)
  have hle : x ≤ |x| := le_abs_self x
  linarith

theorem torusCohStateX_of_beta (x : ℝ) :
    torusCohStateXOfBeta (torusCohStateBetaOfX x) = x := by
  set β := torusCohStateBetaOfX x
  have hβ_pos : 0 < β := torusCohStateBetaOfX_pos x
  have hpi_nn : 0 ≤ 16 * Real.pi ^ 2 + x ^ 2 := by positivity
  have hsq : Real.sqrt (16 * Real.pi ^ 2 + x ^ 2) ^ 2 = 16 * Real.pi ^ 2 + x ^ 2 :=
    Real.sq_sqrt hpi_nn
  have hquad : β ^ 2 + x * β = 4 * Real.pi ^ 2 := by
    dsimp only [β, torusCohStateBetaOfX]
    nlinarith [hsq]
  rw [torusCohStateXOfBeta_def]
  field_simp [hβ_pos.ne']
  linarith

theorem beta_of_torusCohStateX {β : ℝ} (hβ : 0 < β) :
    torusCohStateBetaOfX (torusCohStateXOfBeta β) = β := by
  rw [torusCohStateBetaOfX_def, torusCohStateXOfBeta_def]
  have hdisc : 16 * Real.pi ^ 2 + (4 * Real.pi ^ 2 / β - β) ^ 2 =
      (4 * Real.pi ^ 2 / β + β) ^ 2 := by
    field_simp [hβ.ne']; ring
  have hsum_nn : 0 ≤ 4 * Real.pi ^ 2 / β + β := by positivity
  rw [hdisc, Real.sqrt_sq hsum_nn]
  ring

/-- Exact DPQ non-universal torus domain $D_{\mathrm{non-univ.\,torus}}^{(\zeta)}$ in
temperature coordinates $(\beta_L, \beta_R) \in (0, \infty)^2$ (`main.tex:1222`). -/
def nonUnivTorusBeta (ζ : ℝ) : Set R2 :=
  {β : R2 | 0 < β 0 ∧ 0 < β 1 ∧
    ((β 0 / (2 * Real.pi) < dpqAuxFn ζ (β 1 / (2 * Real.pi)) ∧
        2 * Real.pi / β 1 < dpqAuxFn ζ (2 * Real.pi / β 0)) ∨
      (β 1 / (2 * Real.pi) < dpqAuxFn ζ (β 0 / (2 * Real.pi)) ∧
        2 * Real.pi / β 0 < dpqAuxFn ζ (2 * Real.pi / β 1)))}

/-- Pullback of `nonUnivTorusBeta ζ` to coherent-state coordinates $\boldsymbol{x} = (x_0, x_1)$. -/
noncomputable def nonUnivTorus (ζ : ℝ) : Set R2 :=
  {x : R2 | vec2 (torusCohStateBetaOfX (x 0)) (torusCohStateBetaOfX (x 1)) ∈ nonUnivTorusBeta ζ}

theorem mem_nonUnivTorus_iff {ζ : ℝ} {x : R2} :
    x ∈ nonUnivTorus ζ ↔
      (torusCohStateBetaOfX (x 0) / (2 * Real.pi) <
          dpqAuxFn ζ (torusCohStateBetaOfX (x 1) / (2 * Real.pi)) ∧
        2 * Real.pi / torusCohStateBetaOfX (x 1) <
          dpqAuxFn ζ (2 * Real.pi / torusCohStateBetaOfX (x 0))) ∨
      (torusCohStateBetaOfX (x 1) / (2 * Real.pi) <
          dpqAuxFn ζ (torusCohStateBetaOfX (x 0) / (2 * Real.pi)) ∧
        2 * Real.pi / torusCohStateBetaOfX (x 0) <
          dpqAuxFn ζ (2 * Real.pi / torusCohStateBetaOfX (x 1))) := by
  simp only [nonUnivTorus, nonUnivTorusBeta, Set.mem_ofPred_eq, vec2_zero, vec2_one,
    torusCohStateBetaOfX_pos, true_and]

private lemma lt_dpqAuxFn_iff {ζ y u : ℝ} (hζ1 : ζ < 1) (hu : 0 < u) :
    u < dpqAuxFn ζ y ↔ u ^ 2 - ζ * (2 - y) * u - (1 - ζ) < 0 := by
  rw [dpqAuxFn_apply, lt_div_iff₀ two_pos]
  have hdisc_pos : 0 < ζ ^ 2 * (2 - y) ^ 2 + 4 * (1 - ζ) := by
    have h1 : 0 ≤ ζ ^ 2 * (2 - y) ^ 2 := mul_nonneg (sq_nonneg ζ) (sq_nonneg _)
    linarith
  have hsqrt_gt : |ζ * (2 - y)| < Real.sqrt (ζ ^ 2 * (2 - y) ^ 2 + 4 * (1 - ζ)) := by
    rw [← Real.sqrt_sq_eq_abs, show (ζ * (2 - y)) ^ 2 = ζ ^ 2 * (2 - y) ^ 2 by ring]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hsq : Real.sqrt (ζ ^ 2 * (2 - y) ^ 2 + 4 * (1 - ζ)) ^ 2 =
      ζ ^ 2 * (2 - y) ^ 2 + 4 * (1 - ζ) := Real.sq_sqrt hdisc_pos.le
  constructor
  · intro h
    have h1 : 2 * u - ζ * (2 - y) < Real.sqrt (ζ ^ 2 * (2 - y) ^ 2 + 4 * (1 - ζ)) := by linarith
    have hle : |2 * u - ζ * (2 - y)| < Real.sqrt (ζ ^ 2 * (2 - y) ^ 2 + 4 * (1 - ζ)) := by
      rw [abs_lt]
      refine ⟨?_, h1⟩
      have hneg : -Real.sqrt (ζ ^ 2 * (2 - y) ^ 2 + 4 * (1 - ζ)) < -(ζ * (2 - y)) :=
        neg_lt_neg (lt_of_le_of_lt (le_abs_self (ζ * (2 - y))) hsqrt_gt)
      linarith
    have hsq_lt := sq_lt_sq' (abs_lt.mp hle).1 (abs_lt.mp hle).2
    rw [hsq] at hsq_lt
    nlinarith
  · intro hquad
    have hsq_lt : (2 * u - ζ * (2 - y)) ^ 2 <
        Real.sqrt (ζ ^ 2 * (2 - y) ^ 2 + 4 * (1 - ζ)) ^ 2 := by
      rw [hsq]; nlinarith
    have hlt_abs : 2 * u - ζ * (2 - y) < Real.sqrt (ζ ^ 2 * (2 - y) ^ 2 + 4 * (1 - ζ)) := by
      nlinarith [sq_nonneg (Real.sqrt (ζ ^ 2 * (2 - y) ^ 2 + 4 * (1 - ζ))),
        Real.sqrt_nonneg (ζ ^ 2 * (2 - y) ^ 2 + 4 * (1 - ζ))]
    linarith

/-- **Exact inclusion `D_{non-univ. torus}^{(ζ)} ⊆ D_{non-univ. heavy}^{(ζ/√2)}`**
(`main.tex:1260`): for every $\zeta \in (0, 1)$, the DPQ torus non-universal domain in
coherent-state coordinates is contained in the non-universal heavy wedge at classical twist gap
$\eta_0 = \zeta / \sqrt{2}$. -/
theorem nonUnivTorus_subset_nonUnivHeavy {ζ : ℝ} (hζ : ζ ∈ Set.Ioo 0 1) :
    nonUnivTorus ζ ⊆ nonUnivHeavy (ζ / Real.sqrt 2) := by
  have hζ0 : 0 < ζ := hζ.1
  have hζ1 : ζ < 1 := hζ.2
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hη₀_pos : 0 < ζ / Real.sqrt 2 := div_pos hζ0 h2pos
  have hη₀_lt : ζ / Real.sqrt 2 < Real.sqrt 2 := by
    rw [div_lt_iff₀ h2pos, Real.mul_self_sqrt two_pos.le]; linarith
  have hbranch : ∀ a b : ℝ,
      torusCohStateBetaOfX a / (2 * Real.pi) <
        dpqAuxFn ζ (torusCohStateBetaOfX b / (2 * Real.pi)) →
      2 * Real.pi / torusCohStateBetaOfX b <
        dpqAuxFn ζ (2 * Real.pi / torusCohStateBetaOfX a) →
      0 ≤ (1 - ζ / Real.sqrt 2 / Real.sqrt 2) * a + (ζ / Real.sqrt 2 / Real.sqrt 2) * b ∧
        (ζ / Real.sqrt 2 / Real.sqrt 2) * a + (1 - ζ / Real.sqrt 2 / Real.sqrt 2) * b ≤ 0 := by
    intro a b hab hba
    set u := torusCohStateBetaOfX a / (2 * Real.pi)
    set v := torusCohStateBetaOfX b / (2 * Real.pi)
    have hu : 0 < u := div_pos (torusCohStateBetaOfX_pos a) Real.two_pi_pos
    have hv : 0 < v := div_pos (torusCohStateBetaOfX_pos b) Real.two_pi_pos
    have huv_inv : 2 * Real.pi / torusCohStateBetaOfX b = v⁻¹ := by
      dsimp only [v]; field_simp [Real.two_pi_pos.ne', (torusCohStateBetaOfX_pos b).ne']
    have hvu_inv : 2 * Real.pi / torusCohStateBetaOfX a = u⁻¹ := by
      dsimp only [u]; field_simp [Real.two_pi_pos.ne', (torusCohStateBetaOfX_pos a).ne']
    rw [huv_inv, hvu_inv] at hba
    have hq1 : u ^ 2 - ζ * (2 - v) * u - (1 - ζ) < 0 := (lt_dpqAuxFn_iff hζ1 hu).mp hab
    have hq2 : v⁻¹ ^ 2 - ζ * (2 - u⁻¹) * v⁻¹ - (1 - ζ) < 0 :=
      (lt_dpqAuxFn_iff hζ1 (inv_pos.mpr hv)).mp hba
    have ha_eq : a = 2 * Real.pi * (u⁻¹ - u) := by
      have hx := (torusCohStateX_of_beta a).symm
      rw [torusCohStateXOfBeta_def] at hx
      calc a = 4 * Real.pi ^ 2 / torusCohStateBetaOfX a - torusCohStateBetaOfX a := hx
        _ = 2 * Real.pi * (u⁻¹ - u) := by
            dsimp only [u]; field_simp [Real.two_pi_pos.ne', (torusCohStateBetaOfX_pos a).ne']; ring
    have hb_eq : b = 2 * Real.pi * (v⁻¹ - v) := by
      have hx := (torusCohStateX_of_beta b).symm
      rw [torusCohStateXOfBeta_def] at hx
      calc b = 4 * Real.pi ^ 2 / torusCohStateBetaOfX b - torusCohStateBetaOfX b := hx
        _ = 2 * Real.pi * (v⁻¹ - v) := by
            dsimp only [v]; field_simp [Real.two_pi_pos.ne', (torusCohStateBetaOfX_pos b).ne']; ring
    have hsq2 : ζ / Real.sqrt 2 / Real.sqrt 2 = ζ / 2 := by
      rw [div_div, Real.mul_self_sqrt two_pos.le]
    rw [hsq2]
    have hineq_left : ∀ p q : ℝ, 0 < p → 0 < q →
        p ^ 2 - ζ * (2 - q) * p - (1 - ζ) < 0 →
        0 ≤ (1 - ζ / 2) * (2 * Real.pi * (p⁻¹ - p)) + (ζ / 2) * (2 * Real.pi * (q⁻¹ - q)) := by
      intro p q hp hq hpq
      set w : ℝ := (1 - ζ) * p⁻¹ - p + 2 * ζ
      have hw_diff : 0 < w - ζ * q := by
        have h := mul_neg_of_neg_of_pos hpq (inv_pos.mpr hp)
        have hid : (p ^ 2 - ζ * (2 - q) * p - (1 - ζ)) * p⁻¹ = -(w - ζ * q) := by
          dsimp only [w]; field_simp [hp.ne']; ring
        linarith
      have hw_pos : 0 < w := by linarith [mul_pos hζ0 hq]
      have hterm1_nn : 0 ≤ (1 - ζ) * (p⁻¹ - p) ^ 2 + 2 * ζ ^ 2 * (p + p⁻¹ - 2) := by
        have hp2 : 0 ≤ p + p⁻¹ - 2 := by
          have : p + p⁻¹ - 2 = (p - 1) ^ 2 / p := by field_simp [hp.ne']; ring
          rw [this]; positivity
        exact add_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
          (mul_nonneg (by positivity) hp2)
      have hdiv1_nn : 0 ≤ p⁻¹ - (1 - ζ) * p - 2 * ζ + ζ ^ 2 / w := by
        have hid : p⁻¹ - (1 - ζ) * p - 2 * ζ + ζ ^ 2 / w =
            ((1 - ζ) * (p⁻¹ - p) ^ 2 + 2 * ζ ^ 2 * (p + p⁻¹ - 2)) / w := by
          field_simp [hw_pos.ne']
          dsimp only [w]; field_simp [hp.ne']; ring
        rw [hid]; exact div_nonneg hterm1_nn hw_pos.le
      have hterm2_pos : 0 ≤ (w - ζ * q) * (1 + ζ / (w * q)) :=
        mul_nonneg hw_diff.le (by positivity)
      have hsum_pos : 0 ≤ (2 - ζ) * (p⁻¹ - p) + ζ * (q⁻¹ - q) := by
        have hid : (2 - ζ) * (p⁻¹ - p) + ζ * (q⁻¹ - q) =
            (p⁻¹ - (1 - ζ) * p - 2 * ζ + ζ ^ 2 / w) + (w - ζ * q) * (1 + ζ / (w * q)) := by
          field_simp [hp.ne', hq.ne', hw_pos.ne']
          dsimp only [w]; field_simp [hp.ne']; ring
        linarith
      calc 0 ≤ Real.pi * ((2 - ζ) * (p⁻¹ - p) + ζ * (q⁻¹ - q)) :=
            mul_nonneg Real.pi_pos.le hsum_pos
        _ = (1 - ζ / 2) * (2 * Real.pi * (p⁻¹ - p)) + (ζ / 2) * (2 * Real.pi * (q⁻¹ - q)) := by
            ring
    have h1 := hineq_left u v hu hv hq1
    have h2 := hineq_left v⁻¹ u⁻¹ (inv_pos.mpr hv) (inv_pos.mpr hu) hq2
    rw [inv_inv, inv_inv] at h2
    have ha_ge : 0 ≤ (1 - ζ / 2) * a + (ζ / 2) * b := by rw [ha_eq, hb_eq]; exact h1
    have hb_le : (ζ / 2) * a + (1 - ζ / 2) * b ≤ 0 := by
      have hid : -((ζ / 2) * a + (1 - ζ / 2) * b) =
          (1 - ζ / 2) * (2 * Real.pi * (v - v⁻¹)) + (ζ / 2) * (2 * Real.pi * (u - u⁻¹)) := by
        rw [ha_eq, hb_eq]; ring
      linarith
    exact ⟨ha_ge, hb_le⟩
  intro x hx
  rw [mem_nonUnivHeavy_iff_linear hη₀_pos hη₀_lt]
  rw [mem_nonUnivTorus_iff] at hx
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hb := hbranch (x 0) (x 1) h1 h2
    exact Or.inr ⟨hb.1, hb.2⟩
  · have hb := hbranch (x 1) (x 0) h1 h2
    exact Or.inl ⟨by linarith [hb.2], by linarith [hb.1]⟩

private lemma strip_volume_le_vertical {L δ a : ℝ} (hδ : 0 < δ) (ha : 0 < a) :
    volume.real {x : R2 | x ∈ Metric.ball (0 : R2) a ∧ |x 1 - L * x 0| ≤ δ} ≤
      8 * a * δ := by
  let δ' : ℝ := 2 * δ
  have hδ' : 0 < δ' := by positivity
  let φ : R2 ≃ᵐ (ℝ × ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans
      (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ))
  have hmp : MeasurePreserving φ volume volume :=
    (MeasureTheory.volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  let T : Set (ℝ × ℝ) :=
    regionBetween (fun x0 ↦ L * x0 - δ') (fun x0 ↦ L * x0 + δ') (Set.Icc (-a) a)
  have hsub : {x : R2 | x ∈ Metric.ball (0 : R2) a ∧ |x 1 - L * x 0| ≤ δ} ⊆
      φ ⁻¹' T := by
    intro x ⟨hx_ball, hx_abs⟩
    rw [Metric.mem_ball, dist_zero_right] at hx_ball
    have hx0 : |x 0| ≤ a := (PiLp.norm_apply_le x 0).trans hx_ball.le
    have habs : |x 1 - L * x 0| ≤ δ := hx_abs
    refine ⟨abs_le.mp hx0, ?_, ?_⟩
    · simp only [φ, MeasurableEquiv.trans_apply, MeasurableEquiv.piFinTwo_apply,
        MeasurableEquiv.toLp_symm_apply]
      dsimp [δ']; linarith [(abs_le.mp habs).1]
    · simp only [φ, MeasurableEquiv.trans_apply, MeasurableEquiv.piFinTwo_apply,
        MeasurableEquiv.toLp_symm_apply]
      dsimp [δ']; linarith [(abs_le.mp habs).2]
  have hT_vol : volume T = ENNReal.ofReal (4 * a * δ') := by
    have hf : Measurable (fun x0 : ℝ ↦ L * x0 - δ') :=
      (measurable_const.mul measurable_id).sub_const _
    have hg : Measurable (fun x0 : ℝ ↦ L * x0 + δ') :=
      (measurable_const.mul measurable_id).add_const _
    rw [Measure.volume_eq_prod, volume_regionBetween_eq_lintegral' hf hg measurableSet_Icc]
    have hdiff : ∀ x0 : ℝ, ENNReal.ofReal (((fun t ↦ L * t + δ') - (fun t ↦ L * t - δ')) x0) =
        ENNReal.ofReal (2 * δ') := fun x0 ↦ by congr 1; dsimp; ring
    simp_rw [hdiff, setLIntegral_const, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * δ')]
    congr 1; ring
  have hvol_le : volume {x : R2 | x ∈ Metric.ball (0 : R2) a ∧ |x 1 - L * x 0| ≤ δ} ≤
      ENNReal.ofReal (4 * a * δ') := by
    calc volume {x : R2 | x ∈ Metric.ball (0 : R2) a ∧ |x 1 - L * x 0| ≤ δ}
        ≤ volume (φ ⁻¹' T) := measure_mono hsub
      _ = volume T := hmp.measure_preimage_emb φ.measurableEmbedding T
      _ = ENNReal.ofReal (4 * a * δ') := hT_vol
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
  rw [← measureReal_def, ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * a * δ')] at hreal
  exact hreal.trans_eq (by dsimp [δ']; ring)

private lemma strip_volume_le_horizontal {L δ a : ℝ} (hδ : 0 < δ) (ha : 0 < a) :
    volume.real {x : R2 | x ∈ Metric.ball (0 : R2) a ∧ |x 0 - L * x 1| ≤ δ} ≤
      8 * a * δ := by
  let φ : R2 ≃ᵐ (ℝ × ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans
      (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ))
  have hmp : MeasurePreserving φ volume volume :=
    (MeasureTheory.volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have hmp_swap : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
    rw [Measure.volume_eq_prod]; exact Measure.measurePreserving_swap
  have hchiral_eq : φ.symm ∘ Prod.swap ∘ φ = chiralSwap := by
    ext x i; fin_cases i <;> simp [φ, chiralSwap_zero_coord, chiralSwap_one_coord]
  have hmp_chiral : MeasurePreserving chiralSwap volume volume := by
    rw [← hchiral_eq]; exact hmp.symm.comp (hmp_swap.comp hmp)
  let Sv : Set R2 := {x : R2 | x ∈ Metric.ball (0 : R2) a ∧ |x 1 - L * x 0| ≤ δ}
  have hSv_meas : MeasurableSet Sv :=
    Metric.isOpen_ball.measurableSet.inter (isClosed_le
      ((PiLp.continuous_apply 2 _ 1).sub (continuous_const.mul (PiLp.continuous_apply 2 _ 0))).abs
      continuous_const).measurableSet
  have hball_ne : volume (Metric.ball (0 : R2) a) ≠ ⊤ := by
    rw [EuclideanSpace.volume_ball_fin_two]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hSv_ne : volume Sv ≠ ⊤ := ne_top_of_le_ne_top hball_ne (measure_mono fun _ h ↦ h.1)
  have hsub : {x : R2 | x ∈ Metric.ball (0 : R2) a ∧ |x 0 - L * x 1| ≤ δ} ⊆
      chiralSwap ⁻¹' Sv := by
    intro x ⟨hx_ball, hx_abs⟩
    refine ⟨?_, by simpa [Sv, chiralSwap_zero_coord, chiralSwap_one_coord] using hx_abs⟩
    rw [Metric.mem_ball, dist_zero_right] at hx_ball ⊢
    simpa [r2_norm_eq, chiralSwap_zero_coord, chiralSwap_one_coord, add_comm] using hx_ball
  have hvol_le : volume {x : R2 | x ∈ Metric.ball (0 : R2) a ∧ |x 0 - L * x 1| ≤ δ} ≤
      volume Sv :=
    (measure_mono hsub).trans_eq (hmp_chiral.measure_preimage hSv_meas.nullMeasurableSet)
  have hreal := ENNReal.toReal_mono hSv_ne hvol_le
  rw [← measureReal_def, ← measureReal_def] at hreal
  exact hreal.trans (strip_volume_le_vertical hδ ha)

/-- Upper quadratic envelope showing how the symmetric difference
$D_{\mathrm{non-univ.\,heavy}}^{(\zeta/\sqrt{2})} \setminus
  D_{\mathrm{non-univ.\,torus}}^{(\zeta)}$
inside $B_a(\boldsymbol{0})$ is trapped inside thin boundary strips of relative area
$O(a \zeta)$. -/
theorem nonUnivDiff_area_ratio_le {ζ : ℝ} (hζ : ζ ∈ Set.Ioo 0 1) {a : ℝ} (ha : 0 < a)
    (_ha1 : a ≤ 1) :
    (volume.real (Metric.ball (0 : R2) a ∩
        (nonUnivHeavy (ζ / Real.sqrt 2) \ nonUnivTorus ζ))) /
      volume.real (Metric.ball (0 : R2) a) ≤ 10 * a * ζ := by
  have hζ0 : 0 < ζ := hζ.1
  have hζ1 : ζ < 1 := hζ.2
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hη₀_pos : 0 < ζ / Real.sqrt 2 := div_pos hζ0 h2pos
  have hη₀_lt : ζ / Real.sqrt 2 < Real.sqrt 2 := by
    rw [div_lt_iff₀ h2pos, Real.mul_self_sqrt two_pos.le]; linarith
  have hsq2 : ζ / Real.sqrt 2 / Real.sqrt 2 = ζ / 2 := by
    rw [div_div, Real.mul_self_sqrt two_pos.le]
  let A : ℝ := 1 - ζ / 2
  have hA_ge : (1 / 2 : ℝ) < A := by dsimp [A]; linarith
  have hA_pos : 0 < A := by linarith
  let L : ℝ := -(ζ / 2) / A
  let δ : ℝ := ζ * a ^ 2 / (8 * Real.pi)
  have hδ_pos : 0 < δ := by positivity [Real.pi_pos]
  let Sh : Set R2 := {x : R2 | x ∈ Metric.ball (0 : R2) a ∧ |x 0 - L * x 1| ≤ δ}
  let Sv : Set R2 := {x : R2 | x ∈ Metric.ball (0 : R2) a ∧ |x 1 - L * x 0| ≤ δ}
  have hdiv_strip : ∀ r s : ℝ, |A * r + (ζ / 2) * s| ≤ ζ * a ^ 2 / (16 * Real.pi) →
      |r - L * s| ≤ δ := by
    intro r s hbd
    have heq : r - L * s = (A * r + (ζ / 2) * s) / A := by
      dsimp [L]; field_simp [hA_pos.ne']; ring
    rw [heq, abs_div, abs_of_pos hA_pos, div_le_iff₀ hA_pos]
    calc |A * r + (ζ / 2) * s| ≤ ζ * a ^ 2 / (16 * Real.pi) := hbd
      _ = δ * (1 / 2) := by dsimp [δ]; ring
      _ ≤ δ * A := mul_le_mul_of_nonneg_left hA_ge.le hδ_pos.le
  have hfail_bd : ∀ p q : ℝ, 0 < p → 0 < q → ¬ p < dpqAuxFn ζ q →
      (1 - ζ / 2) * (2 * Real.pi * (p⁻¹ - p)) + (ζ / 2) * (2 * Real.pi * (q⁻¹ - q)) ≤
        ζ * Real.pi * ((p + p⁻¹ - 2) + (q + q⁻¹ - 2)) := by
    intro p q hp hq hnot
    have hq_ge : 0 ≤ p ^ 2 - ζ * (2 - q) * p - (1 - ζ) := by
      by_contra hlt
      exact hnot ((lt_dpqAuxFn_iff hζ1 hp).mpr (not_le.mp hlt))
    have hmul := mul_nonneg hq_ge (inv_pos.mpr hp).le
    have hid1 : (p ^ 2 - ζ * (2 - q) * p - (1 - ζ)) * p⁻¹ =
        -(p⁻¹ - p) + ζ * (q + p⁻¹ - 2) := by
      field_simp [hp.ne']; ring
    have hid2 : q + p⁻¹ - 2 =
        (p⁻¹ - p) / 2 - (q⁻¹ - q) / 2 + (p + p⁻¹ - 2) / 2 + (q + q⁻¹ - 2) / 2 := by
      field_simp [hp.ne', hq.ne']; ring
    rw [hid1, hid2] at hmul
    nlinarith [Real.pi_pos]
  have hrecip_bound : ∀ y : ℝ,
      let u := torusCohStateBetaOfX y / (2 * Real.pi)
      y = 2 * Real.pi * (u⁻¹ - u) ∧ 0 ≤ u + u⁻¹ - 2 ∧
        u + u⁻¹ - 2 ≤ y ^ 2 / (16 * Real.pi ^ 2) := by
    intro y u
    have hu_pos : 0 < u := div_pos (torusCohStateBetaOfX_pos y) Real.two_pi_pos
    have hy_eq : y = 2 * Real.pi * (u⁻¹ - u) := by
      have hx := (torusCohStateX_of_beta y).symm
      rw [torusCohStateXOfBeta_def] at hx
      calc y = 4 * Real.pi ^ 2 / torusCohStateBetaOfX y - torusCohStateBetaOfX y := hx
        _ = 2 * Real.pi * (u⁻¹ - u) := by
            dsimp only [u]; field_simp [Real.two_pi_pos.ne', (torusCohStateBetaOfX_pos y).ne']
            ring
    have hnn : 0 ≤ u + u⁻¹ - 2 := by
      have hid : u + u⁻¹ - 2 = (u - 1) ^ 2 / u := by field_simp [hu_pos.ne']; ring
      rw [hid]; positivity
    have hle : u + u⁻¹ - 2 ≤ y ^ 2 / (16 * Real.pi ^ 2) := by
      have h4 : 4 ≤ u + u⁻¹ + 2 := by linarith
      have hid : (u + u⁻¹ - 2) * (u + u⁻¹ + 2) = (u⁻¹ - u) ^ 2 := by
        field_simp [hu_pos.ne']; ring
      have hy_sq : (u⁻¹ - u) ^ 2 = y ^ 2 / (4 * Real.pi ^ 2) := by
        rw [hy_eq]; field_simp [Real.pi_pos.ne']; ring
      have hmul : 4 * (u + u⁻¹ - 2) ≤ y ^ 2 / (4 * Real.pi ^ 2) := by
        nlinarith [hid, hy_sq]
      calc u + u⁻¹ - 2 ≤ (y ^ 2 / (4 * Real.pi ^ 2)) / 4 := by linarith
        _ = y ^ 2 / (16 * Real.pi ^ 2) := by ring
    exact ⟨hy_eq, hnn, hle⟩
  have hsub : Metric.ball (0 : R2) a ∩ (nonUnivHeavy (ζ / Real.sqrt 2) \ nonUnivTorus ζ) ⊆
      Sh ∪ Sv := by
    intro x ⟨hx_ball, hx_heavy, hx_ntor⟩
    have hx_norm : ‖x‖ < a := by simpa [Metric.mem_ball, dist_zero_right] using hx_ball
    have hx_sq : x 0 ^ 2 + x 1 ^ 2 < a ^ 2 := by
      have h := (Real.sqrt_lt' ha).mp (r2_norm_eq x ▸ hx_norm)
      exact h
    obtain ⟨hx0_eq, hx0_nn, hx0_le⟩ := hrecip_bound (x 0)
    obtain ⟨hx1_eq, hx1_nn, hx1_le⟩ := hrecip_bound (x 1)
    set u := torusCohStateBetaOfX (x 0) / (2 * Real.pi)
    set v := torusCohStateBetaOfX (x 1) / (2 * Real.pi)
    have hu_pos : 0 < u := div_pos (torusCohStateBetaOfX_pos (x 0)) Real.two_pi_pos
    have hv_pos : 0 < v := div_pos (torusCohStateBetaOfX_pos (x 1)) Real.two_pi_pos
    have huv_sum_le : ζ * Real.pi * ((u + u⁻¹ - 2) + (v + v⁻¹ - 2)) ≤
        ζ * a ^ 2 / (16 * Real.pi) := by
      have hsum : (u + u⁻¹ - 2) + (v + v⁻¹ - 2) ≤ a ^ 2 / (16 * Real.pi ^ 2) := by
        calc (u + u⁻¹ - 2) + (v + v⁻¹ - 2)
            ≤ x 0 ^ 2 / (16 * Real.pi ^ 2) + x 1 ^ 2 / (16 * Real.pi ^ 2) :=
              add_le_add hx0_le hx1_le
          _ = (x 0 ^ 2 + x 1 ^ 2) / (16 * Real.pi ^ 2) := by ring
          _ ≤ a ^ 2 / (16 * Real.pi ^ 2) :=
              div_le_div_of_nonneg_right hx_sq.le (by positivity)
      calc ζ * Real.pi * ((u + u⁻¹ - 2) + (v + v⁻¹ - 2))
          ≤ ζ * Real.pi * (a ^ 2 / (16 * Real.pi ^ 2)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity [Real.pi_pos])
        _ = ζ * a ^ 2 / (16 * Real.pi) := by field_simp [Real.pi_pos.ne']
    have hvu_eq : v⁻¹ + (v⁻¹)⁻¹ - 2 + (u⁻¹ + (u⁻¹)⁻¹ - 2) = (u + u⁻¹ - 2) + (v + v⁻¹ - 2) := by
      rw [inv_inv, inv_inv]; ring
    have hbranch : ∀ a₀ a₁ p q : ℝ, 0 < p → 0 < q →
        a₀ = 2 * Real.pi * (p⁻¹ - p) → a₁ = 2 * Real.pi * (q⁻¹ - q) →
        0 ≤ A * a₀ + (ζ / 2) * a₁ → (ζ / 2) * a₀ + A * a₁ ≤ 0 →
        ¬ (p < dpqAuxFn ζ q ∧ q⁻¹ < dpqAuxFn ζ p⁻¹) →
        ζ * Real.pi * ((p + p⁻¹ - 2) + (q + q⁻¹ - 2)) ≤ ζ * a ^ 2 / (16 * Real.pi) →
        |A * a₀ + (ζ / 2) * a₁| ≤ ζ * a ^ 2 / (16 * Real.pi) ∨
          |(ζ / 2) * a₀ + A * a₁| ≤ ζ * a ^ 2 / (16 * Real.pi) := by
      intro a₀ a₁ p q hp hq ha₀ ha₁ hpos hneg hnot hsum_le
      rw [not_and] at hnot
      by_cases h1 : p < dpqAuxFn ζ q
      · right
        have h2 := hfail_bd q⁻¹ p⁻¹ (inv_pos.mpr hq) (inv_pos.mpr hp) (hnot h1)
        rw [inv_inv, inv_inv] at h2
        have hbd : -((ζ / 2) * a₀ + A * a₁) ≤ ζ * Real.pi * ((p + p⁻¹ - 2) + (q + q⁻¹ - 2)) := by
          rw [ha₀, ha₁]
          have hid : -((ζ / 2) * (2 * Real.pi * (p⁻¹ - p)) + A * (2 * Real.pi * (q⁻¹ - q))) =
              (1 - ζ / 2) * (2 * Real.pi * (q - q⁻¹)) + (ζ / 2) * (2 * Real.pi * (p - p⁻¹)) := by
            dsimp [A]; ring
          rw [hid]; linarith
        rw [abs_of_nonpos hneg]; exact hbd.trans hsum_le
      · left
        have h2 := hfail_bd p q hp hq h1
        have hbd : A * a₀ + (ζ / 2) * a₁ ≤ ζ * Real.pi * ((p + p⁻¹ - 2) + (q + q⁻¹ - 2)) := by
          rw [ha₀, ha₁]; exact h2
        rw [abs_of_nonneg hpos]; exact hbd.trans hsum_le
    have hx_h := (mem_nonUnivHeavy_iff_linear hη₀_pos hη₀_lt).mp hx_heavy
    rw [hsq2] at hx_h
    rw [mem_nonUnivTorus_iff] at hx_ntor
    rw [not_or] at hx_ntor
    have hu_inv_eq : 2 * Real.pi / torusCohStateBetaOfX (x 0) = u⁻¹ := by
      dsimp only [u]; field_simp [Real.two_pi_pos.ne', (torusCohStateBetaOfX_pos (x 0)).ne']
    have hv_inv_eq : 2 * Real.pi / torusCohStateBetaOfX (x 1) = v⁻¹ := by
      dsimp only [v]; field_simp [Real.two_pi_pos.ne', (torusCohStateBetaOfX_pos (x 1)).ne']
    have hnot1 : ¬ (u < dpqAuxFn ζ v ∧ v⁻¹ < dpqAuxFn ζ u⁻¹) := by
      dsimp only [u, v]; rw [← hu_inv_eq, ← hv_inv_eq]; exact hx_ntor.1
    have hnot2 : ¬ (v < dpqAuxFn ζ u ∧ u⁻¹ < dpqAuxFn ζ v⁻¹) := by
      dsimp only [u, v]; rw [← hu_inv_eq, ← hv_inv_eq]; exact hx_ntor.2
    rcases hx_h with ⟨hlo, hhi⟩ | ⟨hhi, hlo⟩
    · have hres := hbranch (x 1) (x 0) v u hv_pos hu_pos hx1_eq hx0_eq
        (by dsimp [A]; linarith [hhi]) (by dsimp [A]; linarith [hlo]) hnot2
        (by rw [add_comm (v + v⁻¹ - 2)]; exact huv_sum_le)
      rcases hres with hA | hB
      · exact Or.inr ⟨hx_ball, hdiv_strip (x 1) (x 0) hA⟩
      · exact Or.inl ⟨hx_ball, hdiv_strip (x 0) (x 1) (by rw [add_comm]; exact hB)⟩
    · have hres := hbranch (x 0) (x 1) u v hu_pos hv_pos hx0_eq hx1_eq
        (by dsimp [A]; exact hhi) (by dsimp [A]; exact hlo) hnot1 huv_sum_le
      rcases hres with hA | hB
      · exact Or.inl ⟨hx_ball, hdiv_strip (x 0) (x 1) hA⟩
      · exact Or.inr ⟨hx_ball, hdiv_strip (x 1) (x 0) (by rw [add_comm]; exact hB)⟩
  have hball_ne : volume (Metric.ball (0 : R2) a) ≠ ⊤ := by
    rw [EuclideanSpace.volume_ball_fin_two]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hvol_union : volume.real (Metric.ball (0 : R2) a ∩
      (nonUnivHeavy (ζ / Real.sqrt 2) \ nonUnivTorus ζ)) ≤ 16 * a * δ := by
    have hm1 : volume (Metric.ball (0 : R2) a ∩
        (nonUnivHeavy (ζ / Real.sqrt 2) \ nonUnivTorus ζ)) ≤ volume Sh + volume Sv :=
      (measure_mono hsub).trans (measure_union_le Sh Sv)
    have hSh_ne : volume Sh ≠ ⊤ := ne_top_of_le_ne_top hball_ne (measure_mono fun _ h ↦ h.1)
    have hSv_ne : volume Sv ≠ ⊤ := ne_top_of_le_ne_top hball_ne (measure_mono fun _ h ↦ h.1)
    have hr1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hSh_ne, hSv_ne⟩) hm1
    rw [← measureReal_def, ENNReal.toReal_add hSh_ne hSv_ne, ← measureReal_def,
      ← measureReal_def] at hr1
    linarith [strip_volume_le_horizontal (L := L) hδ_pos ha,
      strip_volume_le_vertical (L := L) hδ_pos ha]
  have hball_vol : volume.real (Metric.ball (0 : R2) a) = a ^ 2 * Real.pi := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal ha.le, ENNReal.toReal_ofReal Real.pi_pos.le]
  have hball_pos : 0 < volume.real (Metric.ball (0 : R2) a) := by
    rw [hball_vol]; positivity [Real.pi_pos]
  rw [div_le_iff₀ hball_pos, hball_vol]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h16 : 16 * a * δ = (2 / Real.pi) * a ^ 3 * ζ := by
    dsimp [δ]; field_simp [Real.pi_pos.ne']; ring
  have hcoeff : 2 / Real.pi ≤ 10 * Real.pi := by
    rw [div_le_iff₀ Real.pi_pos]; nlinarith
  calc volume.real (Metric.ball (0 : R2) a ∩
        (nonUnivHeavy (ζ / Real.sqrt 2) \ nonUnivTorus ζ))
      ≤ 16 * a * δ := hvol_union
    _ = (2 / Real.pi) * (a ^ 3 * ζ) := by rw [h16]; ring
    _ ≤ (10 * Real.pi) * (a ^ 3 * ζ) :=
        mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _ = 10 * a * ζ * (a ^ 2 * Real.pi) := by ring

/-- Asymptotic relative area estimate `main.tex:1258`: for every fixed $\zeta \in (0, 1)$,
$A(B_a \cap (D_{\mathrm{non-univ.\,heavy}}^{(\zeta/\sqrt{2})} \setminus
D_{\mathrm{non-univ.\,torus}}^{(\zeta)})) / A(B_a) = O(a \zeta)$ as $a \to 0^+$. -/
theorem nonUnivDiff_area_ratio_isBigO {ζ : ℝ} (hζ : ζ ∈ Set.Ioo 0 1) :
    (fun a : ℝ ↦
      (volume.real (Metric.ball (0 : R2) a ∩
        (nonUnivHeavy (ζ / Real.sqrt 2) \ nonUnivTorus ζ))) /
        volume.real (Metric.ball (0 : R2) a))
      =O[𝓝[>] (0 : ℝ)] (fun a : ℝ ↦ a * ζ) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨10, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ha
  have hnn : 0 ≤ (volume.real (Metric.ball (0 : R2) a ∩
      (nonUnivHeavy (ζ / Real.sqrt 2) \ nonUnivTorus ζ))) /
      volume.real (Metric.ball (0 : R2) a) :=
    div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (mul_nonneg ha.1.le hζ.1.le)]
  exact (nonUnivDiff_area_ratio_le hζ ha.1 ha.2.le).trans_eq (mul_assoc _ _ _)

/-! ### 3. Phases near self-duality (Types 0–2) and Type 2 erratum -/

/-- Type 0 coherent-state rate function $\tilde{\lambda}_0(\boldsymbol{x}) = (x_0 + x_1) / 2$
(`main.tex:1278`). -/
noncomputable def type0RateFn (x : R2) : ℝ := (x 0 + x 1) / 2

theorem type0RateFn_def (x : R2) : type0RateFn x = (x 0 + x 1) / 2 := by rfl

@[simp, grind =] theorem type0RateFn_apply (x : R2) : type0RateFn x = (x 0 + x 1) / 2 := by rfl

/-- Type 1 coherent-state rate function $\tilde{\lambda}_1^{(\kappa)}(\boldsymbol{x})$ for
$\kappa \in [0, 1/2]$ (`main.tex:1286-1289`). -/
noncomputable def type1RateFn (κ : ℝ) (x : R2) : ℝ :=
  if 0 < x 0 + x 1 then (1 - κ) * (x 0 + x 1) else κ * (x 0 + x 1)

theorem type1RateFn_def (κ : ℝ) (x : R2) :
    type1RateFn κ x = if 0 < x 0 + x 1 then (1 - κ) * (x 0 + x 1) else κ * (x 0 + x 1) := by rfl

theorem type1RateFn_eq_max {κ : ℝ} (hκ : κ ≤ 1 / 2) (x : R2) :
    type1RateFn κ x = max ((1 - κ) * (x 0 + x 1)) (κ * (x 0 + x 1)) := by
  rw [type1RateFn_def]
  split_ifs with h
  · rw [max_eq_left]; nlinarith
  · rw [max_eq_right]; nlinarith

/-- Sharp repair of the Type 2 coherent-state rate function
$\tilde{\lambda}_2^{(\kappa)}(\boldsymbol{x})$ for $\kappa \in [0, 1/2]$ (`main.tex:1298-1302`,
restoring the omitted $+\,\kappa \bar{x}$ and $+\,\kappa x$ terms). -/
noncomputable def type2RateFn (κ : ℝ) (x : R2) : ℝ :=
  if 0 < x 0 - x 1 then (1 - κ) * x 0 + κ * x 1 else κ * x 0 + (1 - κ) * x 1

theorem type2RateFn_def (κ : ℝ) (x : R2) :
    type2RateFn κ x =
      if 0 < x 0 - x 1 then (1 - κ) * x 0 + κ * x 1 else κ * x 0 + (1 - κ) * x 1 := by rfl

theorem type2RateFn_eq_max {κ : ℝ} (hκ : κ ≤ 1 / 2) (x : R2) :
    type2RateFn κ x = max ((1 - κ) * x 0 + κ * x 1) (κ * x 0 + (1 - κ) * x 1) := by
  rw [type2RateFn_def]
  split_ifs with h
  · rw [max_eq_left]; nlinarith
  · rw [max_eq_right]; nlinarith

theorem type1RateFn_half (x : R2) : type1RateFn (1 / 2) x = type0RateFn x := by
  rw [type1RateFn_def, type0RateFn_apply]; split_ifs <;> ring

theorem type1RateFn_zero (x : R2) : type1RateFn 0 x = max 0 (x 0 + x 1) := by
  rw [type1RateFn_eq_max (by norm_num)]; simp [max_comm]

theorem type2RateFn_half (x : R2) : type2RateFn (1 / 2) x = type0RateFn x := by
  rw [type2RateFn_def, type0RateFn_apply]; split_ifs <;> ring

/-- Unnormalized crossing-symmetric Type 2 correlator
$\tilde{\mathcal{G}}_\Delta^{(\kappa)}(\boldsymbol{x}) = e^{\Delta(\kappa x_0 + (1 - \kappa)x_1)} +
e^{\Delta((1 - \kappa)x_0 + \kappa x_1)}$ (`main.tex:1307`). -/
noncomputable def type2Correlator (κ Δ : ℝ) (x : R2) : ℝ :=
  Real.exp (Δ * (κ * x 0 + (1 - κ) * x 1)) + Real.exp (Δ * ((1 - κ) * x 0 + κ * x 1))

theorem type2Correlator_def (κ Δ : ℝ) (x : R2) :
    type2Correlator κ Δ x =
      Real.exp (Δ * (κ * x 0 + (1 - κ) * x 1)) +
        Real.exp (Δ * ((1 - κ) * x 0 + κ * x 1)) := by rfl

theorem type2Correlator_crossing (κ Δ : ℝ) (x : R2) :
    type2Correlator κ Δ x = Real.exp (Δ * (x 0 + x 1)) * type2Correlator κ Δ (-x) := by
  rw [type2Correlator_def, type2Correlator_def]
  conv_rhs => rw [mul_add, ← Real.exp_add, ← Real.exp_add]
  simp only [PiLp.neg_apply]; ring_nf

theorem tendsto_type2Correlator_rate {κ : ℝ} (hκ : κ ≤ 1 / 2) (x : R2) :
    Tendsto (fun Δ : ℝ ↦ Δ⁻¹ * Real.log (type2Correlator κ Δ x))
      atTop (𝓝 (type2RateFn κ x)) := by
  rw [type2RateFn_eq_max hκ]
  set a : ℝ := (1 - κ) * x 0 + κ * x 1
  set b : ℝ := κ * x 0 + (1 - κ) * x 1
  set M : ℝ := max a b
  have hup_tend : Tendsto (fun Δ : ℝ ↦ M + Δ⁻¹ * Real.log 2) atTop (𝓝 M) := by
    simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.mul_const (Real.log 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_tend ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with Δ hΔ
    have hle : Real.exp (Δ * M) ≤ type2Correlator κ Δ x := by
      rw [type2Correlator_def]
      rcases le_total a b with hab | hba
      · rw [show M = b from max_eq_right hab]; linarith [Real.exp_pos (Δ * a)]
      · rw [show M = a from max_eq_left hba]; linarith [Real.exp_pos (Δ * b)]
    have hlog := Real.log_le_log (Real.exp_pos _) hle
    rw [Real.log_exp] at hlog
    calc M = Δ⁻¹ * (Δ * M) := by field_simp [hΔ.ne']
      _ ≤ Δ⁻¹ * Real.log (type2Correlator κ Δ x) :=
          mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hΔ.le)
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with Δ hΔ
    have hpos : 0 < type2Correlator κ Δ x := by
      rw [type2Correlator_def]; positivity
    have hle : type2Correlator κ Δ x ≤ 2 * Real.exp (Δ * M) := by
      rw [type2Correlator_def]
      have ea : Real.exp (Δ * a) ≤ Real.exp (Δ * M) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left a b) hΔ.le)
      have eb : Real.exp (Δ * b) ≤ Real.exp (Δ * M) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_right a b) hΔ.le)
      linarith
    have hlog := Real.log_le_log hpos hle
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog
    calc Δ⁻¹ * Real.log (type2Correlator κ Δ x)
        ≤ Δ⁻¹ * (Real.log 2 + Δ * M) := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hΔ.le)
      _ = M + Δ⁻¹ * Real.log 2 := by field_simp [hΔ.ne']; ring

/-- **Counterexample to the printed Type 2 formula (`main.tex:1298-1302`)**: at $\kappa = 1/4$
and $\boldsymbol{x} = (2, 1)$, the printed formula yields $(1 - \kappa) x = 3/2$, whereas the
supremum over the Type 2 support segment $\{(\sqrt{2}\lambda, \sqrt{2}(1 - \lambda)) : \lambda \in
[1/4, 3/4]\}$ and the heavy limit of `type2Correlator (1 / 4) Δ x` equal $7/4 \ne 3/2$. -/
theorem type2RateFn_paper_formula_counterexample :
    let κ : ℝ := 1 / 4
    let x : R2 := vec2 2 1
    let paperFormula : R2 → ℝ := fun y ↦ if 0 < y 0 - y 1 then (1 - κ) * y 0 else (1 - κ) * y 1
    type2RateFn κ x = 7 / 4 ∧ paperFormula x = 3 / 2 ∧ type2RateFn κ x ≠ paperFormula x ∧
      Tendsto (fun Δ : ℝ ↦ Δ⁻¹ * Real.log (type2Correlator κ Δ x)) atTop (𝓝 (7 / 4)) := by
  intro κ x paperFormula
  have ht2 : type2RateFn κ x = 7 / 4 := by
    rw [type2RateFn_def]; simp only [x, κ, vec2_zero, vec2_one]; norm_num
  have hpf : paperFormula x = 3 / 2 := by
    dsimp only [paperFormula]; simp only [x, κ, vec2_zero, vec2_one]; norm_num
  have hlim := tendsto_type2Correlator_rate (κ := κ) (by norm_num) x
  rw [ht2] at hlim
  exact ⟨ht2, hpf, by linarith, hlim⟩

end Papers.arxiv_2603_28853
