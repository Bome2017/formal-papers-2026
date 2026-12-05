module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Battey, Nancy Reid, "Induced
   replication and the assessment of models", arXiv:2603.27718 (v3),
   https://arxiv.org/abs/2603.27718. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
public import Papers.arxiv_2603_27718.CoxExponentialMartingale
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Moments.Chebyshev

/-!
# Cox Partial-Likelihood Limiting Risk Functionals and Martingale Central Limit Theorem

This module formalizes the population risk-set limits, asymptotic Fisher information positivity
characterization, truncated martingale decomposition, and Lindeberg–Feller central limit theorem
for the uncensored Cox partial-likelihood score (Section 7, `secSynthetic`, `examplePH`,
`eqPartialLik`, `inducedRepl20261115.tex`, lines 682–716; note line 711 prints product index `l`
with `\mathscr{R}_j`) of H. S. Battey and N. Reid, *Induced replication and the assessment of
models* (`arXiv:2603.27718v3`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2603.27718».coxAsympRiskZero`, `coxAsympRiskOne`, `coxAsympRiskTwo`,
  `coxAsympMean`, `coxAsympInfo`: population risk-set limits `s^(k)(x, β)` (`k = 0, 1, 2`),
  limiting conditional expectation `z̄(x, β)`, and limiting Fisher information quadratic form
  `I_∞(β)[v]`.
* `Papers.«arxiv-2603.27718».coxAsympInfo_nonneg`, `coxAsympInfo_pos_iff`: positive
  semidefiniteness and strict positivity of `coxAsympInfo μ β_star v` iff `⟨v, Z⟩` is not
  `μ.map Prod.snd`-almost everywhere constant.
* `Papers.«arxiv-2603.27718».tendstoInDistribution_coxScore_of_isCoxPHLaw`: asymptotic normality
  `b⁻¹/² ⟨S_b(β*), v⟩ → N(0, I_∞(β*)[v])` for i.i.d. proportional-hazards survival data.
-/

public section

namespace Papers.arxiv_2603_27718

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped ENNReal NNReal Topology

section LimitingRiskFunctionals

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Population zeroth-order risk-set functional
`s^(0)(x, β) = ∫ exp(-coxRelativeRisk β_star z * x) * coxRelativeRisk β z dμ_Z(z)`. -/
noncomputable def coxAsympRiskZero (μ_Z : Measure E) (β_star β : E) (x : ℝ) : ℝ :=
  ∫ z : E, Real.exp (-(coxRelativeRisk β_star z * x)) * coxRelativeRisk β z ∂μ_Z

theorem coxAsympRiskZero_def (μ_Z : Measure E) (β_star β : E) (x : ℝ) :
    coxAsympRiskZero μ_Z β_star β x =
      ∫ z : E, Real.exp (-(coxRelativeRisk β_star z * x)) * coxRelativeRisk β z ∂μ_Z := by
  rfl

/-- Population first-order directional risk-set functional
`s^(1)(x, β; v) = ∫ exp(-coxRelativeRisk β_star z * x) * coxRelativeRisk β z * ⟨v, z⟩ dμ_Z(z)`. -/
noncomputable def coxAsympRiskOne (μ_Z : Measure E) (β_star β v : E) (x : ℝ) : ℝ :=
  ∫ z : E,
    Real.exp (-(coxRelativeRisk β_star z * x)) * coxRelativeRisk β z * inner ℝ v z ∂μ_Z

theorem coxAsympRiskOne_def (μ_Z : Measure E) (β_star β v : E) (x : ℝ) :
    coxAsympRiskOne μ_Z β_star β v x =
      ∫ z : E,
        Real.exp (-(coxRelativeRisk β_star z * x)) * coxRelativeRisk β z * inner ℝ v z ∂μ_Z := by
  rfl

/-- Population second-order directional risk-set functional
`s^(2)(x, β; v) = ∫ exp(-coxRelativeRisk β_star z * x) * coxRelativeRisk β z * ⟨v, z⟩^2 dμ_Z(z)`. -/
noncomputable def coxAsympRiskTwo (μ_Z : Measure E) (β_star β v : E) (x : ℝ) : ℝ :=
  ∫ z : E,
    Real.exp (-(coxRelativeRisk β_star z * x)) * coxRelativeRisk β z * (inner ℝ v z) ^ 2 ∂μ_Z

theorem coxAsympRiskTwo_def (μ_Z : Measure E) (β_star β v : E) (x : ℝ) :
    coxAsympRiskTwo μ_Z β_star β v x =
      ∫ z : E,
        Real.exp (-(coxRelativeRisk β_star z * x)) * coxRelativeRisk β z * (inner ℝ v z) ^ 2
          ∂μ_Z := by
  rfl

/-- Population limiting directional risk-set mean `z̄(x, β; v) = s^(1)(x, β; v) / s^(0)(x, β)`. -/
noncomputable def coxAsympMean (μ_Z : Measure E) (β_star β v : E) (x : ℝ) : ℝ :=
  coxAsympRiskOne μ_Z β_star β v x / coxAsympRiskZero μ_Z β_star β x

theorem coxAsympMean_def (μ_Z : Measure E) (β_star β v : E) (x : ℝ) :
    coxAsympMean μ_Z β_star β v x =
      coxAsympRiskOne μ_Z β_star β v x / coxAsympRiskZero μ_Z β_star β x := by
  rfl

/-- Population limiting Fisher information quadratic form evaluated at `β` in direction `v`:
`I_∞(β)[v] = ∫_0^∞ (s^(2)(x, β; v) - s^(1)(x, β; v)^2 / s^(0)(x, β)) dx`. -/
noncomputable def coxAsympInfo (μ : Measure (ℝ × E)) (β_star β v : E) : ℝ :=
  let μ_Z := μ.map Prod.snd
  ∫ x : ℝ in Ioi 0,
    (coxAsympRiskTwo μ_Z β_star β v x -
      (coxAsympRiskOne μ_Z β_star β v x) ^ 2 / coxAsympRiskZero μ_Z β_star β x)

theorem coxAsympInfo_def (μ : Measure (ℝ × E)) (β_star β v : E) :
    coxAsympInfo μ β_star β v =
      let μ_Z := μ.map Prod.snd
      ∫ x : ℝ in Ioi 0,
        (coxAsympRiskTwo μ_Z β_star β v x -
          (coxAsympRiskOne μ_Z β_star β v x) ^ 2 / coxAsympRiskZero μ_Z β_star β x) := by
  rfl

@[simp]
theorem coxAsympInfo_zero_right (μ : Measure (ℝ × E)) (β_star β : E) :
    coxAsympInfo μ β_star β 0 = 0 := by
  simp [coxAsympInfo_def, coxAsympRiskOne_def, coxAsympRiskTwo_def]

end LimitingRiskFunctionals

/-! ### Positivity and non-degeneracy of `coxAsympInfo` -/

section PositivityAndBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E]

lemma measurable_coxRelativeRisk_score {β : E} :
    Measurable (fun z : E ↦ coxRelativeRisk β z) := by
  have heq : (fun z : E ↦ coxRelativeRisk β z) = fun z ↦ Real.exp (inner ℝ β z) :=
    funext fun z ↦ coxRelativeRisk_def β z
  rw [heq]
  exact (Real.continuous_exp.comp (continuous_const.inner continuous_id)).measurable

omit [OpensMeasurableSpace E] in
lemma ae_bounded_of_isCoxPHLaw {μ : Measure (ℝ × E)} {μ₀ : Measure ℝ} {β_star : E}
    (hph : IsCoxPHLaw μ μ₀ β_star) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ z ∂(μ.map Prod.snd), ‖z‖ ≤ C := by
  rw [isCoxPHLaw_def] at hph
  obtain ⟨_, C, _, _, _, hbdd, _⟩ := hph
  exact ⟨max C 0, le_max_right C 0, hbdd.mono fun z hz ↦ hz.trans (le_max_left C 0)⟩

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
private lemma coxRelativeRisk_le_exp_norm_mul (β z : E) {C : ℝ} (hz : ‖z‖ ≤ C) :
    coxRelativeRisk β z ≤ Real.exp (‖β‖ * C) := by
  rw [coxRelativeRisk_def, Real.exp_le_exp]
  exact (real_inner_le_norm β z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg β))

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
private lemma exp_neg_coxRelativeRisk_mul_le (β_star β z : E) {C x : ℝ} (hx : 0 ≤ x)
    (hz : ‖z‖ ≤ C) :
    Real.exp (-(coxRelativeRisk β_star z * x)) * coxRelativeRisk β z ≤ Real.exp (‖β‖ * C) := by
  have hexp1 : Real.exp (-(coxRelativeRisk β_star z * x)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (coxRelativeRisk_pos β_star z).le hx))
  exact mul_le_of_le_one_left (coxRelativeRisk_pos β z).le hexp1 |>.trans
    (coxRelativeRisk_le_exp_norm_mul β z hz)

lemma coxAsympRiskZero_pos_of_nonneg {μ_Z : Measure E} [IsProbabilityMeasure μ_Z]
    {C : ℝ} (hC : ∀ᵐ z ∂μ_Z, ‖z‖ ≤ C) (β_star β : E) {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-(Real.exp (‖β_star‖ * C) * x)) * Real.exp (-(‖β‖ * C)) ≤
      coxAsympRiskZero μ_Z β_star β x ∧ 0 < coxAsympRiskZero μ_Z β_star β x := by
  have hm0 : Measurable (fun z : E ↦
      Real.exp (-(coxRelativeRisk β_star z * x)) * coxRelativeRisk β z) :=
    (Real.continuous_exp.measurable.comp
      ((measurable_coxRelativeRisk_score.mul measurable_const).neg)).mul
      measurable_coxRelativeRisk_score
  have hint : Integrable (fun z : E ↦
      Real.exp (-(coxRelativeRisk β_star z * x)) * coxRelativeRisk β z) μ_Z := by
    refine Integrable.of_bound hm0.aestronglyMeasurable (Real.exp (‖β‖ * C)) ?_
    filter_upwards [hC] with z hz
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (coxRelativeRisk_pos β z).le)]
    exact exp_neg_coxRelativeRisk_mul_le β_star β z hx hz
  set L : ℝ := Real.exp (-(Real.exp (‖β_star‖ * C) * x)) * Real.exp (-(‖β‖ * C))
  have hL_pos : 0 < L := mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hle : L ≤ coxAsympRiskZero μ_Z β_star β x := by
    rw [coxAsympRiskZero_def]
    calc L = ∫ _z : E, L ∂μ_Z := by simp [L]
      _ ≤ ∫ z : E, Real.exp (-(coxRelativeRisk β_star z * x)) * coxRelativeRisk β z ∂μ_Z := by
          refine integral_mono_ae (integrable_const L) hint ?_
          filter_upwards [hC] with z hz
          have h1 := coxRelativeRisk_le_exp_norm_mul β_star z hz
          have h2 : Real.exp (-(Real.exp (‖β_star‖ * C) * x)) ≤
              Real.exp (-(coxRelativeRisk β_star z * x)) := by
            rw [Real.exp_le_exp]; linarith [mul_le_mul_of_nonneg_right h1 hx]
          have h3 : Real.exp (-(‖β‖ * C)) ≤ coxRelativeRisk β z := by
            rw [coxRelativeRisk_def, Real.exp_le_exp]
            have hin := abs_real_inner_le_norm β z
            have hle' := (abs_le.mp (hin.trans (mul_le_mul_of_nonneg_left hz (norm_nonneg β)))).1
            linarith
          exact mul_le_mul h2 h3 (Real.exp_pos _).le (Real.exp_pos _).le
  exact ⟨hle, hL_pos.trans_le hle⟩

lemma continuous_coxAsympRiskZero {μ_Z : Measure E} [IsProbabilityMeasure μ_Z]
    {C : ℝ} (hC : ∀ᵐ z ∂μ_Z, ‖z‖ ≤ C) (β_star β : E) :
    ContinuousOn (coxAsympRiskZero μ_Z β_star β) (Ici 0) := by
  refine continuousOn_of_dominated (bound := fun z : E ↦ coxRelativeRisk β z)
    (fun x _ ↦ ((Real.continuous_exp.measurable.comp
      ((measurable_coxRelativeRisk_score.mul measurable_const).neg)).mul
      measurable_coxRelativeRisk_score).aestronglyMeasurable)
    (fun x hx ↦ Filter.Eventually.of_forall fun z ↦ ?_) ?_ ?_
  · rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (coxRelativeRisk_pos β z).le)]
    have hexp1 : Real.exp (-(coxRelativeRisk β_star z * x)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (coxRelativeRisk_pos β_star z).le hx))
    exact mul_le_of_le_one_left (coxRelativeRisk_pos β z).le hexp1
  · refine Integrable.of_bound measurable_coxRelativeRisk_score.aestronglyMeasurable
      (Real.exp (‖β‖ * C)) ?_
    filter_upwards [hC] with z hz
    rw [Real.norm_of_nonneg (coxRelativeRisk_pos β z).le, coxRelativeRisk_def, Real.exp_le_exp]
    exact (real_inner_le_norm β z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg β))
  · exact Filter.Eventually.of_forall fun z ↦
      ((Real.continuous_exp.comp ((continuous_const.mul continuous_id).neg)).mul
        continuous_const).continuousOn

lemma continuous_coxAsympRiskOne {μ_Z : Measure E} [IsProbabilityMeasure μ_Z]
    {C : ℝ} (hC : ∀ᵐ z ∂μ_Z, ‖z‖ ≤ C) (β_star β v : E) :
    ContinuousOn (coxAsympRiskOne μ_Z β_star β v) (Ici 0) := by
  refine continuousOn_of_dominated
    (bound := fun z : E ↦ coxRelativeRisk β z * |inner ℝ v z|)
    (fun x _ ↦ (((Real.continuous_exp.measurable.comp
      ((measurable_coxRelativeRisk_score.mul measurable_const).neg)).mul
      measurable_coxRelativeRisk_score).mul
      (continuous_const.inner continuous_id).measurable).aestronglyMeasurable)
    (fun x hx ↦ Filter.Eventually.of_forall fun z ↦ ?_) ?_ ?_
  · rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_of_pos (coxRelativeRisk_pos β z)]
    have hexp1 : Real.exp (-(coxRelativeRisk β_star z * x)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (coxRelativeRisk_pos β_star z).le hx))
    calc Real.exp (-(coxRelativeRisk β_star z * x)) * coxRelativeRisk β z * |inner ℝ v z|
        ≤ 1 * coxRelativeRisk β z * |inner ℝ v z| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hexp1 (coxRelativeRisk_pos β z).le) (abs_nonneg _)
      _ = coxRelativeRisk β z * |inner ℝ v z| := by rw [one_mul]
  · let hm_abs : Measurable (fun z : E ↦ coxRelativeRisk β z * |inner ℝ v z|) :=
      measurable_coxRelativeRisk_score.mul
        (continuous_abs.comp (continuous_const.inner continuous_id)).measurable
    refine Integrable.of_bound hm_abs.aestronglyMeasurable
      (Real.exp (‖β‖ * C) * (‖v‖ * max C 0)) ?_
    filter_upwards [hC] with z hz
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (coxRelativeRisk_pos β z), abs_abs]
    have h1 : coxRelativeRisk β z ≤ Real.exp (‖β‖ * C) := by
      rw [coxRelativeRisk_def, Real.exp_le_exp]
      exact (real_inner_le_norm β z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg β))
    have h2 : |inner ℝ v z| ≤ ‖v‖ * max C 0 :=
      (abs_real_inner_le_norm v z).trans
        (mul_le_mul_of_nonneg_left (hz.trans (le_max_left C 0)) (norm_nonneg v))
    exact mul_le_mul h1 h2 (abs_nonneg _) (Real.exp_pos _).le
  · exact Filter.Eventually.of_forall fun z ↦
      (((Real.continuous_exp.comp ((continuous_const.mul continuous_id).neg)).mul
        continuous_const).mul continuous_const).continuousOn

lemma continuous_coxAsympRiskTwo {μ_Z : Measure E} [IsProbabilityMeasure μ_Z]
    {C : ℝ} (hC : ∀ᵐ z ∂μ_Z, ‖z‖ ≤ C) (β_star β v : E) :
    ContinuousOn (coxAsympRiskTwo μ_Z β_star β v) (Ici 0) := by
  refine continuousOn_of_dominated
    (bound := fun z : E ↦ coxRelativeRisk β z * (inner ℝ v z) ^ 2)
    (fun x _ ↦ (((Real.continuous_exp.measurable.comp
      ((measurable_coxRelativeRisk_score.mul measurable_const).neg)).mul
      measurable_coxRelativeRisk_score).mul
      ((continuous_const.inner continuous_id).measurable.pow_const 2)).aestronglyMeasurable)
    (fun x hx ↦ Filter.Eventually.of_forall fun z ↦ ?_) ?_ ?_
  · rw [Real.norm_of_nonneg
      (mul_nonneg (mul_nonneg (Real.exp_pos _).le (coxRelativeRisk_pos β z).le) (sq_nonneg _))]
    have hexp1 : Real.exp (-(coxRelativeRisk β_star z * x)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (coxRelativeRisk_pos β_star z).le hx))
    calc Real.exp (-(coxRelativeRisk β_star z * x)) * coxRelativeRisk β z * (inner ℝ v z) ^ 2
        ≤ 1 * coxRelativeRisk β z * (inner ℝ v z) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hexp1 (coxRelativeRisk_pos β z).le) (sq_nonneg _)
      _ = coxRelativeRisk β z * (inner ℝ v z) ^ 2 := by rw [one_mul]
  · refine Integrable.of_bound
      (measurable_coxRelativeRisk_score.mul
        ((continuous_const.inner continuous_id).measurable.pow_const 2)).aestronglyMeasurable
      (Real.exp (‖β‖ * C) * (‖v‖ * max C 0) ^ 2) ?_
    filter_upwards [hC] with z hz
    rw [Real.norm_of_nonneg (mul_nonneg (coxRelativeRisk_pos β z).le (sq_nonneg _))]
    have h1 : coxRelativeRisk β z ≤ Real.exp (‖β‖ * C) := by
      rw [coxRelativeRisk_def, Real.exp_le_exp]
      exact (real_inner_le_norm β z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg β))
    have h2 : (inner ℝ v z) ^ 2 ≤ (‖v‖ * max C 0) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_real_inner_le_norm v z).trans
          (mul_le_mul_of_nonneg_left (hz.trans (le_max_left C 0)) (norm_nonneg v))) 2
    exact mul_le_mul h1 h2 (sq_nonneg _) (Real.exp_pos _).le
  · exact Filter.Eventually.of_forall fun z ↦
      (((Real.continuous_exp.comp ((continuous_const.mul continuous_id).neg)).mul
        continuous_const).mul continuous_const).continuousOn

lemma coxAsympInfo_integrand_eq_integral {μ_Z : Measure E} [IsProbabilityMeasure μ_Z]
    {C : ℝ} (hC : ∀ᵐ z ∂μ_Z, ‖z‖ ≤ C) (β_star β v : E) {x : ℝ} (hx : 0 ≤ x) :
    coxAsympRiskTwo μ_Z β_star β v x -
        (coxAsympRiskOne μ_Z β_star β v x) ^ 2 / coxAsympRiskZero μ_Z β_star β x =
      ∫ z : E, Real.exp (-(coxRelativeRisk β_star z * x)) * coxRelativeRisk β z *
        (inner ℝ v z - coxAsympMean μ_Z β_star β v x) ^ 2 ∂μ_Z := by
  set m := coxAsympMean μ_Z β_star β v x
  set s0 := coxAsympRiskZero μ_Z β_star β x
  set s1 := coxAsympRiskOne μ_Z β_star β v x
  set s2 := coxAsympRiskTwo μ_Z β_star β v x
  have hs0_pos : 0 < s0 := (coxAsympRiskZero_pos_of_nonneg hC β_star β hx).2
  let w : E → ℝ := fun z ↦ Real.exp (-(coxRelativeRisk β_star z * x)) * coxRelativeRisk β z
  have hw_meas : Measurable w :=
    (Real.continuous_exp.measurable.comp
      ((measurable_coxRelativeRisk_score.mul measurable_const).neg)).mul
      measurable_coxRelativeRisk_score
  have hw_int : Integrable w μ_Z := by
    refine Integrable.of_bound hw_meas.aestronglyMeasurable (Real.exp (‖β‖ * C)) ?_
    filter_upwards [hC] with z hz
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (coxRelativeRisk_pos β z).le)]
    exact exp_neg_coxRelativeRisk_mul_le β_star β z hx hz
  have hw1_int : Integrable (fun z ↦ w z * inner ℝ v z) μ_Z := by
    refine Integrable.of_bound
      (hw_meas.mul (continuous_const.inner continuous_id).measurable).aestronglyMeasurable
      (Real.exp (‖β‖ * C) * (‖v‖ * max C 0)) ?_
    filter_upwards [hC] with z hz
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (coxRelativeRisk_pos β z).le)]
    have hw_le : w z ≤ Real.exp (‖β‖ * C) := exp_neg_coxRelativeRisk_mul_le β_star β z hx hz
    have hin_le : |inner ℝ v z| ≤ ‖v‖ * max C 0 :=
      (abs_real_inner_le_norm v z).trans
        (mul_le_mul_of_nonneg_left (hz.trans (le_max_left C 0)) (norm_nonneg v))
    exact mul_le_mul hw_le hin_le (abs_nonneg _) (Real.exp_pos _).le
  have hw2_int : Integrable (fun z ↦ w z * (inner ℝ v z) ^ 2) μ_Z := by
    refine Integrable.of_bound
      (hw_meas.mul
        ((continuous_const.inner continuous_id).measurable.pow_const 2)).aestronglyMeasurable
      (Real.exp (‖β‖ * C) * (‖v‖ * max C 0) ^ 2) ?_
    filter_upwards [hC] with z hz
    rw [Real.norm_of_nonneg
      (mul_nonneg (mul_nonneg (Real.exp_pos _).le (coxRelativeRisk_pos β z).le) (sq_nonneg _))]
    have hw_le : w z ≤ Real.exp (‖β‖ * C) := exp_neg_coxRelativeRisk_mul_le β_star β z hx hz
    have hin_le : (inner ℝ v z) ^ 2 ≤ (‖v‖ * max C 0) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_real_inner_le_norm v z).trans
          (mul_le_mul_of_nonneg_left (hz.trans (le_max_left C 0)) (norm_nonneg v))) 2
    exact mul_le_mul hw_le hin_le (sq_nonneg _) (Real.exp_pos _).le
  have hsub_int : Integrable (fun z ↦ w z * (inner ℝ v z) ^ 2 - (2 * m) * (w z * inner ℝ v z))
      μ_Z := hw2_int.sub (hw1_int.const_mul (2 * m))
  have hmul_int : Integrable (fun z ↦ m ^ 2 * w z) μ_Z := hw_int.const_mul (m ^ 2)
  have h1 := integral_add hsub_int hmul_int
  have h2 := integral_sub hw2_int (hw1_int.const_mul (2 * m))
  have h3 := @integral_const_mul E _ μ_Z ℝ _ (2 * m) (fun z ↦ w z * inner ℝ v z)
  have h4 := @integral_const_mul E _ μ_Z ℝ _ (m ^ 2) w
  have hexp_int :
      ∫ z : E, w z * (inner ℝ v z - m) ^ 2 ∂μ_Z =
        ∫ z : E, ((w z * (inner ℝ v z) ^ 2 - (2 * m) * (w z * inner ℝ v z)) +
          m ^ 2 * w z) ∂μ_Z := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    ring
  have hcomb :
      ∫ z : E, ((w z * (inner ℝ v z) ^ 2 - (2 * m) * (w z * inner ℝ v z)) +
          m ^ 2 * w z) ∂μ_Z =
        (s2 - 2 * m * s1) + m ^ 2 * s0 := by
    calc ∫ z : E, ((w z * (inner ℝ v z) ^ 2 - (2 * m) * (w z * inner ℝ v z)) +
            m ^ 2 * w z) ∂μ_Z
        = (∫ z : E, (w z * (inner ℝ v z) ^ 2 - (2 * m) * (w z * inner ℝ v z)) ∂μ_Z) +
            (∫ z : E, m ^ 2 * w z ∂μ_Z) := h1
      _ = ((∫ z : E, w z * (inner ℝ v z) ^ 2 ∂μ_Z) -
            (∫ z : E, (2 * m) * (w z * inner ℝ v z) ∂μ_Z)) +
            (∫ z : E, m ^ 2 * w z ∂μ_Z) := by rw [h2]
      _ = (s2 - 2 * m * s1) + m ^ 2 * s0 := by rw [h3, h4]; rfl
  rw [hexp_int, hcomb]
  dsimp only [m, coxAsympMean, s0, s1]
  field_simp [hs0_pos.ne']
  ring

lemma coxAsympInfo_integrand_nonneg_and_le {μ_Z : Measure E} [IsProbabilityMeasure μ_Z]
    {C : ℝ} (hC : ∀ᵐ z ∂μ_Z, ‖z‖ ≤ C) (β_star β v : E) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ coxAsympRiskTwo μ_Z β_star β v x -
        (coxAsympRiskOne μ_Z β_star β v x) ^ 2 / coxAsympRiskZero μ_Z β_star β x ∧
      coxAsympRiskTwo μ_Z β_star β v x -
        (coxAsympRiskOne μ_Z β_star β v x) ^ 2 / coxAsympRiskZero μ_Z β_star β x ≤
          Real.exp (-(Real.exp (-(‖β_star‖ * C)) * x)) *
            Real.exp (‖β‖ * C) * (‖v‖ * max C 0) ^ 2 := by
  have heq := coxAsympInfo_integrand_eq_integral hC β_star β v hx
  have hnn : 0 ≤ coxAsympRiskTwo μ_Z β_star β v x -
      (coxAsympRiskOne μ_Z β_star β v x) ^ 2 / coxAsympRiskZero μ_Z β_star β x := by
    rw [heq]
    exact integral_nonneg fun z ↦
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (coxRelativeRisk_pos β z).le) (sq_nonneg _)
  refine ⟨hnn, ?_⟩
  have hs0_pos : 0 < coxAsympRiskZero μ_Z β_star β x :=
    (coxAsympRiskZero_pos_of_nonneg hC β_star β hx).2
  have hs1_sq_nn : 0 ≤ (coxAsympRiskOne μ_Z β_star β v x) ^ 2 / coxAsympRiskZero μ_Z β_star β x :=
    div_nonneg (sq_nonneg _) hs0_pos.le
  have hs2_le : coxAsympRiskTwo μ_Z β_star β v x ≤
      Real.exp (-(Real.exp (-(‖β_star‖ * C)) * x)) * Real.exp (‖β‖ * C) * (‖v‖ * max C 0) ^ 2 := by
    rw [coxAsympRiskTwo_def]
    set B : ℝ := Real.exp (-(Real.exp (-(‖β_star‖ * C)) * x)) *
      Real.exp (‖β‖ * C) * (‖v‖ * max C 0) ^ 2
    have hm2 : Measurable (fun z : E ↦
        Real.exp (-(coxRelativeRisk β_star z * x)) * coxRelativeRisk β z * (inner ℝ v z) ^ 2) :=
      ((Real.continuous_exp.measurable.comp
        ((measurable_coxRelativeRisk_score.mul measurable_const).neg)).mul
        measurable_coxRelativeRisk_score).mul
        ((continuous_const.inner continuous_id).measurable.pow_const 2)
    have hint2 : Integrable (fun z : E ↦
        Real.exp (-(coxRelativeRisk β_star z * x)) * coxRelativeRisk β z *
          (inner ℝ v z) ^ 2) μ_Z := by
      refine Integrable.of_bound hm2.aestronglyMeasurable
        (Real.exp (‖β‖ * C) * (‖v‖ * max C 0) ^ 2) ?_
      filter_upwards [hC] with z hz
      rw [Real.norm_of_nonneg
        (mul_nonneg (mul_nonneg (Real.exp_pos _).le (coxRelativeRisk_pos β z).le) (sq_nonneg _))]
      have hw_le := exp_neg_coxRelativeRisk_mul_le β_star β z hx hz
      have hin2 : (inner ℝ v z) ^ 2 ≤ (‖v‖ * max C 0) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_real_inner_le_norm v z).trans
            (mul_le_mul_of_nonneg_left (hz.trans (le_max_left C 0)) (norm_nonneg v))) 2
      exact mul_le_mul hw_le hin2 (sq_nonneg _) (Real.exp_pos _).le
    calc ∫ z : E, Real.exp (-(coxRelativeRisk β_star z * x)) *
            coxRelativeRisk β z * (inner ℝ v z) ^ 2 ∂μ_Z
        ≤ ∫ _z : E, B ∂μ_Z := by
          refine integral_mono_ae hint2 (integrable_const B) ?_
          filter_upwards [hC] with z hz
          have hlow : Real.exp (-(‖β_star‖ * C)) ≤ coxRelativeRisk β_star z := by
            rw [coxRelativeRisk_def, Real.exp_le_exp]
            have hle' := (abs_le.mp ((abs_real_inner_le_norm β_star z).trans
              (mul_le_mul_of_nonneg_left hz (norm_nonneg β_star)))).1
            linarith
          have hexp1 : Real.exp (-(coxRelativeRisk β_star z * x)) ≤
              Real.exp (-(Real.exp (-(‖β_star‖ * C)) * x)) := by
            rw [Real.exp_le_exp]; linarith [mul_le_mul_of_nonneg_right hlow hx]
          have hexp2 := coxRelativeRisk_le_exp_norm_mul β z hz
          have hin2 : (inner ℝ v z) ^ 2 ≤ (‖v‖ * max C 0) ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              ((abs_real_inner_le_norm v z).trans
                (mul_le_mul_of_nonneg_left (hz.trans (le_max_left C 0)) (norm_nonneg v))) 2
          exact mul_le_mul (mul_le_mul hexp1 hexp2 (coxRelativeRisk_pos β z).le (Real.exp_pos _).le)
            hin2 (sq_nonneg _) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      _ = B := by simp [B]
  linarith

/-- Nonnegativity of the population asymptotic Cox Fisher information `coxAsympInfo μ β_star β v`
for any bounded-covariate law `μ`. -/
theorem coxAsympInfo_nonneg {μ : Measure (ℝ × E)} {μ₀ : Measure ℝ} {β_star : E}
    (hph : IsCoxPHLaw μ μ₀ β_star) (β v : E) :
    0 ≤ coxAsympInfo μ β_star β v := by
  rw [coxAsympInfo_def]
  refine setIntegral_nonneg measurableSet_Ioi fun x hx ↦ ?_
  rw [isCoxPHLaw_def] at hph
  obtain ⟨hprob, C, _, _, _, hbdd, _⟩ := hph
  have _ : IsProbabilityMeasure (μ.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr hprob
  exact (coxAsympInfo_integrand_nonneg_and_le hbdd β_star β v hx.le).1

/-- Characterization of positive definiteness of `coxAsympInfo`: under `IsCoxPHLaw μ μ₀ β_star`,
`0 < coxAsympInfo μ β_star β v` if and only if the linear projection `z ↦ ⟨v, z⟩` is not
`μ.map Prod.snd`-almost everywhere constant. -/
theorem coxAsympInfo_pos_iff {μ : Measure (ℝ × E)} {μ₀ : Measure ℝ} {β_star : E}
    (hph : IsCoxPHLaw μ μ₀ β_star) (β v : E) :
    0 < coxAsympInfo μ β_star β v ↔ ¬ ∃ c : ℝ, ∀ᵐ z ∂(μ.map Prod.snd), inner ℝ v z = c := by
  have hph' := hph
  rw [isCoxPHLaw_def] at hph'
  have hprob := hph'.1
  let μ_Z := μ.map Prod.snd
  have _ : IsProbabilityMeasure μ_Z :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr hprob
  obtain ⟨C, _, hC⟩ := ae_bounded_of_isCoxPHLaw hph
  let g : ℝ → ℝ := fun x ↦ coxAsympRiskTwo μ_Z β_star β v x -
    (coxAsympRiskOne μ_Z β_star β v x) ^ 2 / coxAsympRiskZero μ_Z β_star β x
  have hg_cont : ContinuousOn g (Ici 0) :=
    (continuous_coxAsympRiskTwo hC β_star β v).sub
      ((continuous_coxAsympRiskOne hC β_star β v).pow 2 |>.div
        (continuous_coxAsympRiskZero hC β_star β)
        fun x hx ↦ (coxAsympRiskZero_pos_of_nonneg hC β_star β hx).2.ne')
  have hg_aem : AEStronglyMeasurable g (volume.restrict (Ioi 0)) := by
    have hsub : Ioi (0 : ℝ) ⊆ Ici 0 := Ioi_subset_Ici_self
    exact (hg_cont.mono hsub).aestronglyMeasurable measurableSet_Ioi
  have hg_int : IntegrableOn g (Ioi 0) := by
    set r₀ : ℝ := Real.exp (-(‖β_star‖ * C))
    set A₀ : ℝ := Real.exp (‖β‖ * C) * (‖v‖ * max C 0) ^ 2
    have hr₀ : 0 < r₀ := Real.exp_pos _
    have hdom_int : IntegrableOn (fun x : ℝ ↦ A₀ * Real.exp (-(r₀ * x))) (Ioi 0) :=
      ((integrableOn_exp_mul_Ioi (a := -r₀) (neg_lt_zero.mpr hr₀) 0).congr_fun
        (fun x _ ↦ by ring_nf) measurableSet_Ioi).const_mul A₀
    refine hdom_int.mono' hg_aem ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    obtain ⟨hnn, hle⟩ := coxAsympInfo_integrand_nonneg_and_le hC β_star β v hx.le
    rw [Real.norm_of_nonneg hnn]
    calc g x ≤ Real.exp (-(r₀ * x)) * Real.exp (‖β‖ * C) * (‖v‖ * max C 0) ^ 2 := hle
      _ = A₀ * Real.exp (-(r₀ * x)) := by dsimp only [A₀]; ring
  constructor
  · intro hpos ⟨c, hc⟩
    have hg0 : ∀ x : ℝ, 0 < x → g x = 0 := fun x hx ↦ by
      have hm0 : coxAsympRiskZero μ_Z β_star β x ≠ 0 :=
        (coxAsympRiskZero_pos_of_nonneg hC β_star β hx.le).2.ne'
      have hs1_eq : coxAsympRiskOne μ_Z β_star β v x = c * coxAsympRiskZero μ_Z β_star β x := by
        rw [coxAsympRiskOne_def, coxAsympRiskZero_def, ← integral_const_mul]
        refine integral_congr_ae (hc.mono fun z hz ↦ ?_)
        dsimp only
        rw [hz]
        ring
      have hs2_eq : coxAsympRiskTwo μ_Z β_star β v x = c ^ 2 * coxAsympRiskZero μ_Z β_star β x := by
        rw [coxAsympRiskTwo_def, coxAsympRiskZero_def, ← integral_const_mul]
        refine integral_congr_ae (hc.mono fun z hz ↦ ?_)
        dsimp only
        rw [hz]
        ring
      dsimp only [g]
      rw [hs1_eq, hs2_eq]
      field_simp [hm0]
      ring
    have hint0 : coxAsympInfo μ β_star β v = 0 := by
      rw [coxAsympInfo_def]
      calc ∫ x in Ioi 0, g x
          = ∫ _x in Ioi 0, (0 : ℝ) :=
            setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ hg0 x hx
        _ = 0 := by simp
    linarith
  · intro hnotconst
    have hg0_pos : 0 < g 0 := by
      have heq0 := coxAsympInfo_integrand_eq_integral hC β_star β v le_rfl
      set m₀ : ℝ := coxAsympMean μ_Z β_star β v 0
      set F : E → ℝ := fun z ↦ Real.exp (-(coxRelativeRisk β_star z * 0)) *
        coxRelativeRisk β z * (inner ℝ v z - m₀) ^ 2
      have hF_nn : ∀ z, 0 ≤ F z := fun z ↦
        mul_nonneg (mul_nonneg (Real.exp_pos _).le (coxRelativeRisk_pos β z).le) (sq_nonneg _)
      have hF_meas : Measurable F :=
        ((Real.continuous_exp.measurable.comp
          ((measurable_coxRelativeRisk_score.mul measurable_const).neg)).mul
          measurable_coxRelativeRisk_score).mul
          (((continuous_const.inner continuous_id).measurable.sub measurable_const).pow_const 2)
      have hF_int : Integrable F μ_Z := by
        refine Integrable.of_bound hF_meas.aestronglyMeasurable
          (Real.exp (‖β‖ * C) * (‖v‖ * max C 0 + |m₀|) ^ 2) ?_
        filter_upwards [hC] with z hz
        rw [Real.norm_of_nonneg (hF_nn z)]
        have hexp1 : Real.exp (-(coxRelativeRisk β_star z * 0)) ≤ 1 := by simp
        have hexp2 : coxRelativeRisk β z ≤ Real.exp (‖β‖ * C) := by
          rw [coxRelativeRisk_def, Real.exp_le_exp]
          exact (real_inner_le_norm β z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg β))
        have hdiff : (inner ℝ v z - m₀) ^ 2 ≤ (‖v‖ * max C 0 + |m₀|) ^ 2 := by
          rw [← sq_abs]
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
          calc |inner ℝ v z - m₀| ≤ |inner ℝ v z| + |m₀| := abs_sub _ _
            _ ≤ ‖v‖ * max C 0 + |m₀| := add_le_add
                ((abs_real_inner_le_norm v z).trans
                  (mul_le_mul_of_nonneg_left (hz.trans (le_max_left C 0)) (norm_nonneg v)))
                le_rfl
        exact mul_le_mul (mul_le_of_le_one_left (coxRelativeRisk_pos β z).le hexp1 |>.trans hexp2)
          hdiff (sq_nonneg _) (Real.exp_pos _).le
      have hF_pos : 0 < ∫ z, F z ∂μ_Z := by
        by_contra! hle
        have hint0 : ∫ z, F z ∂μ_Z = 0 :=
          le_antisymm hle (integral_nonneg hF_nn)
        have hae0 : F =ᵐ[μ_Z] 0 :=
          (integral_eq_zero_iff_of_nonneg hF_nn hF_int).mp hint0
        refine hnotconst ⟨m₀, hae0.mono fun z hz ↦ ?_⟩
        have hprod0 : Real.exp (-(coxRelativeRisk β_star z * 0)) *
            coxRelativeRisk β z * (inner ℝ v z - m₀) ^ 2 = 0 := hz
        have hpos_pref : 0 < Real.exp (-(coxRelativeRisk β_star z * 0)) * coxRelativeRisk β z :=
          mul_pos (Real.exp_pos _) (coxRelativeRisk_pos β z)
        have hsq0 : (inner ℝ v z - m₀) ^ 2 = 0 := (mul_eq_zero.mp hprod0).resolve_left hpos_pref.ne'
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      calc (0 : ℝ) < ∫ z, F z ∂μ_Z := hF_pos
        _ = coxAsympRiskTwo μ_Z β_star β v 0 -
              (coxAsympRiskOne μ_Z β_star β v 0) ^ 2 / coxAsympRiskZero μ_Z β_star β 0 :=
            heq0.symm
        _ = g 0 := rfl
    have hnhds : ∃ δ > 0, ∀ x ∈ Ioo (0 : ℝ) δ, g 0 / 2 ≤ g x := by
      have hc0 : ContinuousWithinAt g (Ici 0) 0 := hg_cont 0 (mem_Ici.mpr le_rfl)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hc0 (g 0 / 2) (half_pos hg0_pos)
      refine ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
      have hdist := hδ hx.1.le (by simpa [Real.dist_eq, abs_of_pos hx.1] using hx.2)
      rw [Real.dist_eq] at hdist
      linarith [(abs_lt.mp hdist).1]
    obtain ⟨δ, hδ_pos, hδ_ge⟩ := hnhds
    have hpos_int : 0 < ∫ x in Ioo (0 : ℝ) δ, (g 0 / 2 : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hδ_pos.le, sub_zero]
      exact mul_pos hδ_pos (half_pos hg0_pos)
    have hioo_lt : volume (Ioo (0 : ℝ) δ) < ⊤ := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
    have hle1 : ∫ x in Ioo (0 : ℝ) δ, (g 0 / 2 : ℝ) ≤ ∫ x in Ioo (0 : ℝ) δ, g x :=
      setIntegral_mono_on (integrableOn_const (hs := hioo_lt.ne))
        (hg_int.mono_set Ioo_subset_Ioi_self) measurableSet_Ioo fun x hx ↦ hδ_ge x hx
    have hle2 : ∫ x in Ioo (0 : ℝ) δ, g x ≤ ∫ x in Ioi (0 : ℝ), g x :=
      setIntegral_mono_set hg_int
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
          (coxAsympInfo_integrand_nonneg_and_le hC β_star β v hx.le).1)
        (Filter.Eventually.of_forall fun _ h ↦ h.1)
    exact hpos_int.trans_le (hle1.trans hle2)

end PositivityAndBounds

end Papers.arxiv_2603_27718
