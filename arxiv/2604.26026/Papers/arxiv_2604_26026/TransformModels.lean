module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Idir Arab, Milto Hadjikyriakou, Paulo
   Eduardo Oliveira, "Stochastic Ordering of Dependent Systems under Transformation Models and
   Archimedean Copulas", arXiv:2604.26026, https://arxiv.org/abs/2604.26026. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.MonotoneCoupling
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Probability.Distributions.Exponential

import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Distorted Transformation-Model Probability Laws (PHR, PRHR, oMO)

Usual stochastic order bridges, general distorted probability measures constructed via
`StieltjesFunction.measure`, the proportional hazard rates (PHR), proportional reversed hazard
rates (PRHR), and odds-Marshall-Olkin (oMO) transformation models from Arab, Hadjikyriakou, and
Oliveira (`arXiv:2604.26026`), and the standard exponential baseline specialization.

## Main declarations

* `Papers.«arxiv-2604.26026».isStochasticallyDominated_iff_survival_le`,
  `Papers.«arxiv-2604.26026».isStochasticallyDominated_iff_cdf_ge`,
  `Papers.«arxiv-2604.26026».isStochasticallyDominated_iff_measureReal_Ioi_le`:
  usual stochastic order characterizations (`def:st`, `notations.tex`).
* `Papers.«arxiv-2604.26026».distortedStieltjes`, `Papers.«arxiv-2604.26026».distortedLaw`,
  `Papers.«arxiv-2604.26026».isProbabilityMeasure_distortedLaw`,
  `Papers.«arxiv-2604.26026».cdf_distortedLaw`:
  general distorted probability measure construction from a baseline CDF.
* `Papers.«arxiv-2604.26026».phrTransform`, `Papers.«arxiv-2604.26026».phrSurvival`,
  `Papers.«arxiv-2604.26026».phrLaw`, `Papers.«arxiv-2604.26026».cdf_phrLaw`,
  `Papers.«arxiv-2604.26026».hasDerivAt_phrTransform`,
  `Papers.«arxiv-2604.26026».hasDerivAt_phrSurvival`:
  PHR transformation model (`eq:Te`, `phr.tex`).
* `Papers.«arxiv-2604.26026».prhrTransform`, `Papers.«arxiv-2604.26026».prhrLaw`,
  `Papers.«arxiv-2604.26026».cdf_prhrLaw`, `Papers.«arxiv-2604.26026».hasDerivAt_prhrTransform`:
  PRHR transformation model (`eq:Te1`, `phr.tex`).
* `Papers.«arxiv-2604.26026».omoTransform`, `Papers.«arxiv-2604.26026».omoSurvival`,
  `Papers.«arxiv-2604.26026».omoLaw`, `Papers.«arxiv-2604.26026».cdf_omoLaw`,
  `Papers.«arxiv-2604.26026».omoTransform_odds_eq`,
  `Papers.«arxiv-2604.26026».hasDerivAt_omoTransform`,
  `Papers.«arxiv-2604.26026».hasDerivAt_omoSurvival`:
  oMO transformation model (`eq:T`, `omo.tex`).
* `Papers.«arxiv-2604.26026».cdf_expMeasure_one`,
  `Papers.«arxiv-2604.26026».cdf_phrLaw_expMeasure_one`,
  `Papers.«arxiv-2604.26026».phrLaw_expMeasure_one`:
  standard exponential baseline specialization (`ex:exp`, `general.tex`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2604_26026

/-! ### 1. Usual Stochastic Order Bridge -/

section StochasticOrder

/-- Usual stochastic order (`def:st`, `notations.tex:9-12`) in survival-function form:
`μ ≤_{st} ν` iff `1 - F_μ(x) ≤ 1 - F_ν(x)` for all `x : ℝ`. -/
theorem isStochasticallyDominated_iff_survival_le (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ProbabilityTheory.IsStochasticallyDominated μ ν ↔
      ∀ x : ℝ, 1 - ProbabilityTheory.cdf μ x ≤ 1 - ProbabilityTheory.cdf ν x := by
  rw [ProbabilityTheory.isStochasticallyDominated_iff_cdf_le]
  exact forall_congr' fun _ ↦ (sub_le_sub_iff_left (1 : ℝ)).symm

/-- Usual stochastic order (`def:st`, `notations.tex:9-12`) in reversed CDF form:
`μ ≤_{st} ν` iff `F_ν(x) ≤ F_μ(x)` for all `x : ℝ`. -/
theorem isStochasticallyDominated_iff_cdf_ge (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ProbabilityTheory.IsStochasticallyDominated μ ν ↔
      ∀ x : ℝ, ProbabilityTheory.cdf ν x ≤ ProbabilityTheory.cdf μ x :=
  ProbabilityTheory.isStochasticallyDominated_iff_cdf_le μ ν

/-- Usual stochastic order in real upper-tail probability form:
`μ ≤_{st} ν` iff `μ.real (Ioi x) ≤ ν.real (Ioi x)` for every `x : ℝ`. -/
theorem isStochasticallyDominated_iff_measureReal_Ioi_le (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ProbabilityTheory.IsStochasticallyDominated μ ν ↔
      ∀ x : ℝ, μ.real (Ioi x) ≤ ν.real (Ioi x) := by
  simp_rw [Measure.measureReal_Ioi_eq_one_sub_cdf]
  exact isStochasticallyDominated_iff_survival_le μ ν

end StochasticOrder

/-! ### 2. General Distorted Probability Measure Construction -/

section DistortedMeasure

/-- The Stieltjes function `x ↦ g (cdf μ₀ x)` formed by composing a baseline CDF with a monotone
continuous distortion `g` on `[0, 1]`. -/
noncomputable def distortedStieltjes (g : ℝ → ℝ) (hg_mono : MonotoneOn g (Icc 0 1))
    (hg_cont : ContinuousOn g (Icc 0 1)) (μ₀ : Measure ℝ) : StieltjesFunction ℝ where
  toFun x := g (ProbabilityTheory.cdf μ₀ x)
  mono' x y hxy := hg_mono
    ⟨ProbabilityTheory.cdf_nonneg μ₀ x, ProbabilityTheory.cdf_le_one μ₀ x⟩
    ⟨ProbabilityTheory.cdf_nonneg μ₀ y, ProbabilityTheory.cdf_le_one μ₀ y⟩
    (ProbabilityTheory.monotone_cdf μ₀ hxy)
  right_continuous' x :=
    (hg_cont _ ⟨ProbabilityTheory.cdf_nonneg μ₀ x, ProbabilityTheory.cdf_le_one μ₀ x⟩).comp
      ((ProbabilityTheory.cdf μ₀).right_continuous x)
      (fun y _ ↦ ⟨ProbabilityTheory.cdf_nonneg μ₀ y, ProbabilityTheory.cdf_le_one μ₀ y⟩)

/-- Pointwise evaluation of `distortedStieltjes`. -/
@[simp]
theorem distortedStieltjes_apply (g : ℝ → ℝ) (hg_mono : MonotoneOn g (Icc 0 1))
    (hg_cont : ContinuousOn g (Icc 0 1)) (μ₀ : Measure ℝ) (x : ℝ) :
    distortedStieltjes g hg_mono hg_cont μ₀ x = g (ProbabilityTheory.cdf μ₀ x) := by rfl

/-- If `g 0 = 0`, the distorted Stieltjes function tends to `0` at `-∞`. -/
theorem tendsto_distortedStieltjes_atBot (g : ℝ → ℝ) (hg_mono : MonotoneOn g (Icc 0 1))
    (hg_cont : ContinuousOn g (Icc 0 1)) (hg0 : g 0 = 0) (μ₀ : Measure ℝ) :
    Tendsto (distortedStieltjes g hg_mono hg_cont μ₀) atBot (𝓝 0) := by
  have hcont : Tendsto g (𝓝[Icc 0 1] 0) (𝓝 0) := by
    simpa only [hg0] using (hg_cont 0 ⟨le_rfl, zero_le_one⟩).tendsto
  have hcdf : Tendsto (ProbabilityTheory.cdf μ₀) atBot (𝓝[Icc 0 1] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (ProbabilityTheory.tendsto_cdf_atBot μ₀)
      (Eventually.of_forall fun x ↦
        ⟨ProbabilityTheory.cdf_nonneg μ₀ x, ProbabilityTheory.cdf_le_one μ₀ x⟩)
  exact hcont.comp hcdf

/-- If `g 1 = 1`, the distorted Stieltjes function tends to `1` at `+∞`. -/
theorem tendsto_distortedStieltjes_atTop (g : ℝ → ℝ) (hg_mono : MonotoneOn g (Icc 0 1))
    (hg_cont : ContinuousOn g (Icc 0 1)) (hg1 : g 1 = 1) (μ₀ : Measure ℝ) :
    Tendsto (distortedStieltjes g hg_mono hg_cont μ₀) atTop (𝓝 1) := by
  have hcont : Tendsto g (𝓝[Icc 0 1] 1) (𝓝 1) := by
    simpa only [hg1] using (hg_cont 1 ⟨zero_le_one, le_rfl⟩).tendsto
  have hcdf : Tendsto (ProbabilityTheory.cdf μ₀) atTop (𝓝[Icc 0 1] 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (ProbabilityTheory.tendsto_cdf_atTop μ₀)
      (Eventually.of_forall fun x ↦
        ⟨ProbabilityTheory.cdf_nonneg μ₀ x, ProbabilityTheory.cdf_le_one μ₀ x⟩)
  exact hcont.comp hcdf

/-- The Borel measure on `ℝ` associated with the distorted Stieltjes function
`x ↦ g (cdf μ₀ x)`. -/
noncomputable def distortedLaw (g : ℝ → ℝ) (hg_mono : MonotoneOn g (Icc 0 1))
    (hg_cont : ContinuousOn g (Icc 0 1)) (μ₀ : Measure ℝ) : Measure ℝ :=
  (distortedStieltjes g hg_mono hg_cont μ₀).measure

/-- Definitional unfolding of `distortedLaw`. -/
theorem distortedLaw_def (g : ℝ → ℝ) (hg_mono : MonotoneOn g (Icc 0 1))
    (hg_cont : ContinuousOn g (Icc 0 1)) (μ₀ : Measure ℝ) :
    distortedLaw g hg_mono hg_cont μ₀ =
      (distortedStieltjes g hg_mono hg_cont μ₀).measure := by rfl

/-- When `g 0 = 0` and `g 1 = 1`, `distortedLaw` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_distortedLaw (g : ℝ → ℝ) (hg_mono : MonotoneOn g (Icc 0 1))
    (hg_cont : ContinuousOn g (Icc 0 1)) (hg0 : g 0 = 0) (hg1 : g 1 = 1) (μ₀ : Measure ℝ) :
    IsProbabilityMeasure (distortedLaw g hg_mono hg_cont μ₀) := by
  constructor
  rw [distortedLaw_def,
    StieltjesFunction.measure_univ _
      (tendsto_distortedStieltjes_atBot g hg_mono hg_cont hg0 μ₀)
      (tendsto_distortedStieltjes_atTop g hg_mono hg_cont hg1 μ₀),
    sub_zero, ENNReal.ofReal_one]

/-- The cumulative distribution function of `distortedLaw g _ _ μ₀` equals `g (cdf μ₀ x)`. -/
theorem cdf_distortedLaw (g : ℝ → ℝ) (hg_mono : MonotoneOn g (Icc 0 1))
    (hg_cont : ContinuousOn g (Icc 0 1)) (hg0 : g 0 = 0) (hg1 : g 1 = 1) (μ₀ : Measure ℝ)
    (x : ℝ) :
    ProbabilityTheory.cdf (distortedLaw g hg_mono hg_cont μ₀) x =
      g (ProbabilityTheory.cdf μ₀ x) := by
  rw [distortedLaw_def,
    ProbabilityTheory.cdf_measure_stieltjesFunction _
      (tendsto_distortedStieltjes_atBot g hg_mono hg_cont hg0 μ₀)
      (tendsto_distortedStieltjes_atTop g hg_mono hg_cont hg1 μ₀),
    distortedStieltjes_apply]

end DistortedMeasure

/-! ### 3. Proportional Hazard Rates (PHR) Transformation Model -/

section PHR

/-- The proportional hazard rates (PHR) CDF transformation
`T_e(β, F)(x) = 1 - (1 - F(x))^β` (`eq:Te`, `phr.tex:4-7`). -/
noncomputable def phrTransform (β : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  1 - (1 - F x) ^ β

/-- Definitional unfolding of `phrTransform`. -/
theorem phrTransform_def (β : ℝ) (F : ℝ → ℝ) :
    phrTransform β F = fun x ↦ 1 - (1 - F x) ^ β := by rfl

/-- Pointwise evaluation of `phrTransform`. -/
@[simp]
theorem phrTransform_apply (β : ℝ) (F : ℝ → ℝ) (x : ℝ) :
    phrTransform β F x = 1 - (1 - F x) ^ β := by rfl

/-- The PHR survival transformation `T̄_e(β, F)(x) = (1 - F(x))^β` (`phr.tex:8, 86`). -/
noncomputable def phrSurvival (β : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 - F x) ^ β

/-- Definitional unfolding of `phrSurvival`. -/
theorem phrSurvival_def (β : ℝ) (F : ℝ → ℝ) :
    phrSurvival β F = fun x ↦ (1 - F x) ^ β := by rfl

/-- Pointwise evaluation of `phrSurvival`. -/
@[simp]
theorem phrSurvival_apply (β : ℝ) (F : ℝ → ℝ) (x : ℝ) :
    phrSurvival β F x = (1 - F x) ^ β := by rfl

/-- Complementary identity `1 - T_e(β, F)(x) = T̄_e(β, F)(x)`. -/
theorem one_sub_phrTransform (β : ℝ) (F : ℝ → ℝ) (x : ℝ) :
    1 - phrTransform β F x = phrSurvival β F x := by
  simp only [phrTransform_apply, phrSurvival_apply, sub_sub_cancel]

/-- For `β > 0` and `F x ∈ (0, 1)`, the PHR survival value lies in `(0, 1)`. -/
theorem phrSurvival_mem_Ioo {β : ℝ} {F : ℝ → ℝ} {x : ℝ} (hβ : 0 < β) (hF : F x ∈ Ioo (0 : ℝ) 1) :
    phrSurvival β F x ∈ Ioo (0 : ℝ) 1 := by
  have h1 : 0 < 1 - F x := by linarith [hF.2]
  exact ⟨Real.rpow_pos_of_pos h1 β, Real.rpow_lt_one h1.le (by linarith [hF.1]) hβ⟩

/-- For `β > 0` and `F x ∈ (0, 1)`, the PHR CDF value lies in `(0, 1)`. -/
theorem phrTransform_mem_Ioo {β : ℝ} {F : ℝ → ℝ} {x : ℝ} (hβ : 0 < β) (hF : F x ∈ Ioo (0 : ℝ) 1) :
    phrTransform β F x ∈ Ioo (0 : ℝ) 1 := by
  have hs := phrSurvival_mem_Ioo hβ hF
  simp only [phrTransform_apply, phrSurvival_apply, mem_Ioo] at hs ⊢
  exact ⟨by linarith [hs.2], by linarith [hs.1]⟩

/-- Boundary value of `phrTransform` at `F x = 0`. -/
theorem phrTransform_zero {β : ℝ} {F : ℝ → ℝ} {x : ℝ} (hF : F x = 0) :
    phrTransform β F x = 0 := by
  simp [phrTransform_apply, hF]

/-- Boundary value of `phrTransform` at `F x = 1` for `β > 0`. -/
theorem phrTransform_one {β : ℝ} {F : ℝ → ℝ} {x : ℝ} (hβ : 0 < β) (hF : F x = 1) :
    phrTransform β F x = 1 := by
  simp [phrTransform_apply, hF, Real.zero_rpow hβ.ne']

/-- For `F x ∈ [0, 1]`, `β ↦ T̄_e(β, F)(x)` is antitone on `(0, ∞)` (`phr.tex:86`). -/
theorem antitoneOn_phrSurvival {F : ℝ → ℝ} {x : ℝ} (hF : F x ∈ Icc (0 : ℝ) 1) :
    AntitoneOn (fun b ↦ phrSurvival b F x) (Ioi 0) := by
  intro β₁ hβ₁ β₂ hβ₂ hle
  simp only [phrSurvival_apply]
  rcases eq_or_lt_of_le (show 0 ≤ 1 - F x by linarith [hF.2]) with hq | hq
  · rw [← hq, Real.zero_rpow (ne_of_gt hβ₁), Real.zero_rpow (ne_of_gt hβ₂)]
  · exact Real.rpow_le_rpow_of_exponent_ge hq (by linarith [hF.1]) hle

/-- For `F x ∈ [0, 1]`, `β ↦ T_e(β, F)(x)` is monotone on `(0, ∞)` (`phr.tex:12`). -/
theorem monotoneOn_phrTransform {F : ℝ → ℝ} {x : ℝ} (hF : F x ∈ Icc (0 : ℝ) 1) :
    MonotoneOn (fun b ↦ phrTransform b F x) (Ioi 0) := by
  intro β₁ hβ₁ β₂ hβ₂ hle
  have hs := antitoneOn_phrSurvival hF hβ₁ hβ₂ hle
  simp only [phrTransform_apply, phrSurvival_apply] at hs ⊢
  linarith

/-- Derivative of `phrSurvival` in `β`:
`∂/∂β T̄_e(β, F)(x) = (1 - F(x))^β log(1 - F(x))` (`phr.tex:86`). -/
theorem hasDerivAt_phrSurvival {F : ℝ → ℝ} {x : ℝ} (hF : F x ∈ Ioo (0 : ℝ) 1) (β : ℝ) :
    HasDerivAt (fun b ↦ phrSurvival b F x) ((1 - F x) ^ β * Real.log (1 - F x)) β := by
  have hpos : 0 < 1 - F x := by linarith [hF.2]
  simpa only [phrSurvival_apply] using (Real.hasStrictDerivAt_const_rpow hpos β).hasDerivAt

/-- Derivative of `phrTransform` in `β`:
`∂/∂β T_e(β, F)(x) = -(1 - F(x))^β log(1 - F(x))` (`phr.tex:12`). -/
theorem hasDerivAt_phrTransform {F : ℝ → ℝ} {x : ℝ} (hF : F x ∈ Ioo (0 : ℝ) 1) (β : ℝ) :
    HasDerivAt (fun b ↦ phrTransform b F x) (-((1 - F x) ^ β * Real.log (1 - F x))) β := by
  simpa only [phrTransform_apply, phrSurvival_apply] using
    (hasDerivAt_phrSurvival hF β).const_sub 1

private lemma monotoneOn_phrDistortion {β : ℝ} (hβ : 0 < β) :
    MonotoneOn (fun u : ℝ ↦ 1 - (1 - u) ^ β) (Icc 0 1) := by
  intro u _ v hv huv
  linarith [Real.rpow_le_rpow (by linarith [hv.2] : 0 ≤ 1 - v)
    (by linarith : 1 - v ≤ 1 - u) hβ.le]

private lemma continuousOn_phrDistortion {β : ℝ} (hβ : 0 < β) :
    ContinuousOn (fun u : ℝ ↦ 1 - (1 - u) ^ β) (Icc 0 1) :=
  (continuous_const.sub ((continuous_const.sub continuous_id).rpow_const fun _ ↦
    Or.inr hβ.le)).continuousOn

/-- The PHR probability law with parameter `β > 0` and baseline measure `μ₀`, whose CDF is
`x ↦ 1 - (1 - cdf μ₀ x)^β`. -/
noncomputable def phrLaw (β : ℝ) (hβ : 0 < β) (μ₀ : Measure ℝ) : Measure ℝ :=
  distortedLaw (fun u ↦ 1 - (1 - u) ^ β)
    (monotoneOn_phrDistortion hβ) (continuousOn_phrDistortion hβ) μ₀

/-- `phrLaw β hβ μ₀` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasurePhrLaw (β : ℝ) (hβ : 0 < β) (μ₀ : Measure ℝ) :
    IsProbabilityMeasure (phrLaw β hβ μ₀) := by
  exact isProbabilityMeasure_distortedLaw _ _ _
    (by simp) (by simp [Real.zero_rpow hβ.ne']) μ₀

/-- The CDF of `phrLaw β hβ μ₀` is `phrTransform β (cdf μ₀)`. -/
theorem cdf_phrLaw (β : ℝ) (hβ : 0 < β) (μ₀ : Measure ℝ) (x : ℝ) :
    ProbabilityTheory.cdf (phrLaw β hβ μ₀) x =
      phrTransform β (ProbabilityTheory.cdf μ₀) x := by
  exact cdf_distortedLaw _ _ _ (by simp) (by simp [Real.zero_rpow hβ.ne']) μ₀ x

/-- The survival function `1 - cdf (phrLaw β hβ μ₀) x` is `phrSurvival β (cdf μ₀) x`. -/
theorem one_sub_cdf_phrLaw (β : ℝ) (hβ : 0 < β) (μ₀ : Measure ℝ) (x : ℝ) :
    1 - ProbabilityTheory.cdf (phrLaw β hβ μ₀) x =
      phrSurvival β (ProbabilityTheory.cdf μ₀) x := by
  rw [cdf_phrLaw, one_sub_phrTransform]

end PHR

/-! ### 4. Proportional Reversed Hazard Rates (PRHR) Transformation Model -/

section PRHR

/-- The proportional reversed hazard rates (PRHR) CDF transformation
`T_c(β, F)(x) = F(x)^β` (`eq:Te1`, `phr.tex:117-121`). -/
noncomputable def prhrTransform (β : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  (F x) ^ β

/-- Definitional unfolding of `prhrTransform`. -/
theorem prhrTransform_def (β : ℝ) (F : ℝ → ℝ) :
    prhrTransform β F = fun x ↦ (F x) ^ β := by rfl

/-- Pointwise evaluation of `prhrTransform`. -/
@[simp]
theorem prhrTransform_apply (β : ℝ) (F : ℝ → ℝ) (x : ℝ) :
    prhrTransform β F x = (F x) ^ β := by rfl

/-- For `β > 0` and `F x ∈ (0, 1)`, the PRHR CDF value lies in `(0, 1)`. -/
theorem prhrTransform_mem_Ioo {β : ℝ} {F : ℝ → ℝ} {x : ℝ} (hβ : 0 < β) (hF : F x ∈ Ioo (0 : ℝ) 1) :
    prhrTransform β F x ∈ Ioo (0 : ℝ) 1 :=
  ⟨Real.rpow_pos_of_pos hF.1 β, Real.rpow_lt_one hF.1.le hF.2 hβ⟩

/-- Boundary value of `prhrTransform` at `F x = 0` for `β > 0`. -/
theorem prhrTransform_zero {β : ℝ} {F : ℝ → ℝ} {x : ℝ} (hβ : 0 < β) (hF : F x = 0) :
    prhrTransform β F x = 0 := by
  simp [prhrTransform_apply, hF, Real.zero_rpow hβ.ne']

/-- Boundary value of `prhrTransform` at `F x = 1`. -/
theorem prhrTransform_one {β : ℝ} {F : ℝ → ℝ} {x : ℝ} (hF : F x = 1) :
    prhrTransform β F x = 1 := by
  simp [prhrTransform_apply, hF]

/-- For `F x ∈ [0, 1]`, `β ↦ T_c(β, F)(x)` is antitone on `(0, ∞)` (`phr.tex:121`). -/
theorem antitoneOn_prhrTransform {F : ℝ → ℝ} {x : ℝ} (hF : F x ∈ Icc (0 : ℝ) 1) :
    AntitoneOn (fun b ↦ prhrTransform b F x) (Ioi 0) := by
  intro β₁ hβ₁ β₂ hβ₂ hle
  simp only [prhrTransform_apply]
  rcases eq_or_lt_of_le hF.1 with h0 | hpos
  · rw [← h0, Real.zero_rpow (ne_of_gt hβ₁), Real.zero_rpow (ne_of_gt hβ₂)]
  · exact Real.rpow_le_rpow_of_exponent_ge hpos hF.2 hle

/-- Derivative of `prhrTransform` in `β`:
`∂/∂β T_c(β, F)(x) = F(x)^β log(F(x))` (`phr.tex:121`). -/
theorem hasDerivAt_prhrTransform {F : ℝ → ℝ} {x : ℝ} (hF : F x ∈ Ioo (0 : ℝ) 1) (β : ℝ) :
    HasDerivAt (fun b ↦ prhrTransform b F x) ((F x) ^ β * Real.log (F x)) β := by
  simpa only [prhrTransform_apply] using (Real.hasStrictDerivAt_const_rpow hF.1 β).hasDerivAt

private lemma monotoneOn_prhrDistortion {β : ℝ} (hβ : 0 < β) :
    MonotoneOn (fun u : ℝ ↦ u ^ β) (Icc 0 1) :=
  fun _ hu _ _ huv ↦ Real.rpow_le_rpow hu.1 huv hβ.le

private lemma continuousOn_prhrDistortion {β : ℝ} (hβ : 0 < β) :
    ContinuousOn (fun u : ℝ ↦ u ^ β) (Icc 0 1) :=
  (continuous_id.rpow_const fun _ ↦ Or.inr hβ.le).continuousOn

/-- The PRHR probability law with parameter `β > 0` and baseline measure `μ₀`, whose CDF is
`x ↦ (cdf μ₀ x)^β`. -/
noncomputable def prhrLaw (β : ℝ) (hβ : 0 < β) (μ₀ : Measure ℝ) : Measure ℝ :=
  distortedLaw (fun u ↦ u ^ β)
    (monotoneOn_prhrDistortion hβ) (continuousOn_prhrDistortion hβ) μ₀

/-- `prhrLaw β hβ μ₀` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasurePrhrLaw (β : ℝ) (hβ : 0 < β) (μ₀ : Measure ℝ) :
    IsProbabilityMeasure (prhrLaw β hβ μ₀) := by
  exact isProbabilityMeasure_distortedLaw _ _ _
    (by simp [Real.zero_rpow hβ.ne']) (by simp) μ₀

/-- The CDF of `prhrLaw β hβ μ₀` is `prhrTransform β (cdf μ₀)`. -/
theorem cdf_prhrLaw (β : ℝ) (hβ : 0 < β) (μ₀ : Measure ℝ) (x : ℝ) :
    ProbabilityTheory.cdf (prhrLaw β hβ μ₀) x =
      prhrTransform β (ProbabilityTheory.cdf μ₀) x := by
  exact cdf_distortedLaw _ _ _ (by simp [Real.zero_rpow hβ.ne']) (by simp) μ₀ x

end PRHR

/-! ### 5. Odds-Marshall-Olkin (oMO) Transformation Model -/

section OMO

/-- The odds-Marshall-Olkin (oMO) CDF transformation
`T_o(β, F)(x) = β F(x)^θ / (β F(x)^θ + (1 - F(x))^θ)` (`eq:T`, `omo.tex:3-7`). -/
noncomputable def omoTransform (θ β : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  β * (F x) ^ θ / (β * (F x) ^ θ + (1 - F x) ^ θ)

/-- Definitional unfolding of `omoTransform`. -/
theorem omoTransform_def (θ β : ℝ) (F : ℝ → ℝ) :
    omoTransform θ β F = fun x ↦ β * (F x) ^ θ / (β * (F x) ^ θ + (1 - F x) ^ θ) := by rfl

/-- Pointwise evaluation of `omoTransform`. -/
@[simp]
theorem omoTransform_apply (θ β : ℝ) (F : ℝ → ℝ) (x : ℝ) :
    omoTransform θ β F x = β * (F x) ^ θ / (β * (F x) ^ θ + (1 - F x) ^ θ) := by rfl

/-- The oMO survival transformation
`T̄_o(β, F)(x) = (1 - F(x))^θ / (β F(x)^θ + (1 - F(x))^θ)` (`omo.tex:228`). -/
noncomputable def omoSurvival (θ β : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 - F x) ^ θ / (β * (F x) ^ θ + (1 - F x) ^ θ)

/-- Definitional unfolding of `omoSurvival`. -/
theorem omoSurvival_def (θ β : ℝ) (F : ℝ → ℝ) :
    omoSurvival θ β F = fun x ↦ (1 - F x) ^ θ / (β * (F x) ^ θ + (1 - F x) ^ θ) := by rfl

/-- Pointwise evaluation of `omoSurvival`. -/
@[simp]
theorem omoSurvival_apply (θ β : ℝ) (F : ℝ → ℝ) (x : ℝ) :
    omoSurvival θ β F x = (1 - F x) ^ θ / (β * (F x) ^ θ + (1 - F x) ^ θ) := by rfl

private lemma omoDenom_pos {θ β u : ℝ} (hβ : 0 < β) (hu : u ∈ Icc (0 : ℝ) 1) :
    0 < β * u ^ θ + (1 - u) ^ θ := by
  have ha : 0 ≤ u ^ θ := Real.rpow_nonneg hu.1 θ
  have hb : 0 ≤ (1 - u) ^ θ := Real.rpow_nonneg (by linarith [hu.2]) θ
  rcases eq_or_lt_of_le hu.1 with rfl | hupos
  · rw [sub_zero, Real.one_rpow]
    linarith [mul_nonneg hβ.le ha]
  · linarith [mul_pos hβ (Real.rpow_pos_of_pos hupos θ)]

/-- Complementary identity `1 - T_o(β, F)(x) = T̄_o(β, F)(x)` for `β > 0`, `F x ∈ [0, 1]`. -/
theorem one_sub_omoTransform {θ β : ℝ} {F : ℝ → ℝ} {x : ℝ} (hβ : 0 < β)
    (hF : F x ∈ Icc (0 : ℝ) 1) :
    1 - omoTransform θ β F x = omoSurvival θ β F x := by
  have hD : β * (F x) ^ θ + (1 - F x) ^ θ ≠ 0 := (omoDenom_pos hβ hF).ne'
  simp only [omoTransform_apply, omoSurvival_apply]
  field_simp [hD]
  ring

/-- For `β > 0` and `F x ∈ (0, 1)`, the oMO CDF value lies in `(0, 1)`. -/
theorem omoTransform_mem_Ioo {θ β : ℝ} {F : ℝ → ℝ} {x : ℝ} (hβ : 0 < β)
    (hF : F x ∈ Ioo (0 : ℝ) 1) :
    omoTransform θ β F x ∈ Ioo (0 : ℝ) 1 := by
  have hba : 0 < β * (F x) ^ θ := mul_pos hβ (Real.rpow_pos_of_pos hF.1 θ)
  have hb : 0 < (1 - F x) ^ θ := Real.rpow_pos_of_pos (by linarith [hF.2]) θ
  have hD : 0 < β * (F x) ^ θ + (1 - F x) ^ θ := by linarith
  exact ⟨div_pos hba hD, (div_lt_one hD).2 (by linarith)⟩

/-- For `β > 0` and `F x ∈ (0, 1)`, the oMO survival value lies in `(0, 1)`. -/
theorem omoSurvival_mem_Ioo {θ β : ℝ} {F : ℝ → ℝ} {x : ℝ} (hβ : 0 < β)
    (hF : F x ∈ Ioo (0 : ℝ) 1) :
    omoSurvival θ β F x ∈ Ioo (0 : ℝ) 1 := by
  have hT := omoTransform_mem_Ioo (θ := θ) hβ hF
  rw [← one_sub_omoTransform hβ ⟨hF.1.le, hF.2.le⟩]
  exact ⟨by linarith [hT.2], by linarith [hT.1]⟩

/-- Boundary value of `omoTransform` at `F x = 0` for `θ > 0`. -/
theorem omoTransform_zero {θ β : ℝ} {F : ℝ → ℝ} {x : ℝ} (hθ : 0 < θ) (hF : F x = 0) :
    omoTransform θ β F x = 0 := by
  simp [omoTransform_apply, hF, Real.zero_rpow hθ.ne']

/-- Boundary value of `omoTransform` at `F x = 1` for `θ > 0` and `β > 0`. -/
theorem omoTransform_one {θ β : ℝ} {F : ℝ → ℝ} {x : ℝ} (hθ : 0 < θ) (hβ : 0 < β)
    (hF : F x = 1) :
    omoTransform θ β F x = 1 := by
  simp [omoTransform_apply, hF, Real.zero_rpow hθ.ne', div_self hβ.ne']

/-- Defining odds-function relation of the oMO model (`omo.tex:3`):
`T_o(β, F)(x) / T̄_o(β, F)(x) = β (F(x) / (1 - F(x)))^θ`. -/
theorem omoTransform_odds_eq {θ β : ℝ} {F : ℝ → ℝ} {x : ℝ} (hβ : 0 < β)
    (hF : F x ∈ Ioo (0 : ℝ) 1) :
    omoTransform θ β F x / omoSurvival θ β F x = β * (F x / (1 - F x)) ^ θ := by
  have h1 : 0 < 1 - F x := by linarith [hF.2]
  have hb : (1 - F x) ^ θ ≠ 0 := (Real.rpow_pos_of_pos h1 θ).ne'
  have hD : β * (F x) ^ θ + (1 - F x) ^ θ ≠ 0 :=
    (omoDenom_pos hβ ⟨hF.1.le, hF.2.le⟩).ne'
  rw [omoTransform_apply, omoSurvival_apply, Real.div_rpow hF.1.le h1.le θ]
  field_simp [hb, hD]

/-- For `F x ∈ [0, 1]`, `β ↦ T_o(β, F)(x)` is monotone on `(0, ∞)` (`omo.tex:14`). -/
theorem monotoneOn_omoTransform (θ : ℝ) {F : ℝ → ℝ} {x : ℝ} (hF : F x ∈ Icc (0 : ℝ) 1) :
    MonotoneOn (fun b ↦ omoTransform θ b F x) (Ioi 0) := by
  intro β₁ hβ₁ β₂ hβ₂ hle
  simp only [omoTransform_apply]
  rw [div_le_div_iff₀ (omoDenom_pos hβ₁ hF) (omoDenom_pos hβ₂ hF)]
  have ha : 0 ≤ (F x) ^ θ := Real.rpow_nonneg hF.1 θ
  have hb : 0 ≤ (1 - F x) ^ θ := Real.rpow_nonneg (by linarith [hF.2]) θ
  nlinarith [mul_nonneg ha hb]

/-- For `F x ∈ [0, 1]`, `β ↦ T̄_o(β, F)(x)` is antitone on `(0, ∞)` (`omo.tex:228`). -/
theorem antitoneOn_omoSurvival (θ : ℝ) {F : ℝ → ℝ} {x : ℝ} (hF : F x ∈ Icc (0 : ℝ) 1) :
    AntitoneOn (fun b ↦ omoSurvival θ b F x) (Ioi 0) := by
  intro β₁ hβ₁ β₂ hβ₂ hle
  dsimp only
  rw [← one_sub_omoTransform hβ₁ hF, ← one_sub_omoTransform hβ₂ hF]
  linarith [monotoneOn_omoTransform θ hF hβ₁ hβ₂ hle]

/-- Derivative of `omoTransform` in `β` in explicit quotient form:
`∂/∂β T_o(β, F)(x) = F(x)^θ (1 - F(x))^θ / (β F(x)^θ + (1 - F(x))^θ)^2`. -/
theorem hasDerivAt_omoTransform_div {θ β : ℝ} {F : ℝ → ℝ} {x : ℝ} (hβ : 0 < β)
    (hF : F x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun b ↦ omoTransform θ b F x)
      ((F x) ^ θ * (1 - F x) ^ θ / (β * (F x) ^ θ + (1 - F x) ^ θ) ^ 2) β := by
  have hD : β * (F x) ^ θ + (1 - F x) ^ θ ≠ 0 :=
    (omoDenom_pos hβ ⟨hF.1.le, hF.2.le⟩).ne'
  have hnum : HasDerivAt (fun b ↦ b * (F x) ^ θ) ((F x) ^ θ) β := by
    simpa only [id, one_mul] using (hasDerivAt_id β).mul_const ((F x) ^ θ)
  have hden : HasDerivAt (fun b ↦ b * (F x) ^ θ + (1 - F x) ^ θ) ((F x) ^ θ) β :=
    hnum.add_const ((1 - F x) ^ θ)
  simp only [omoTransform_apply]
  convert hnum.div hden hD using 1
  ring

/-- Derivative of `omoTransform` in `β` in the paper's odds-ratio form (`omo.tex:14`):
`∂/∂β T_o(β, F)(x) = (T_o(β, F)(x)^2 / β^2) * ((1 - F(x)) / F(x))^θ`. -/
theorem hasDerivAt_omoTransform {θ β : ℝ} {F : ℝ → ℝ} {x : ℝ} (hβ : 0 < β)
    (hF : F x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun b ↦ omoTransform θ b F x)
      ((omoTransform θ β F x) ^ 2 / β ^ 2 * ((1 - F x) / F x) ^ θ) β := by
  have h1 : 0 < 1 - F x := by linarith [hF.2]
  have ha : (F x) ^ θ ≠ 0 := (Real.rpow_pos_of_pos hF.1 θ).ne'
  have hD : β * (F x) ^ θ + (1 - F x) ^ θ ≠ 0 :=
    (omoDenom_pos hβ ⟨hF.1.le, hF.2.le⟩).ne'
  convert hasDerivAt_omoTransform_div (θ := θ) hβ hF using 1
  rw [omoTransform_apply, Real.div_rpow h1.le hF.1.le θ]
  field_simp [hβ.ne', ha, hD]

/-- Derivative of `omoSurvival` in `β` in explicit quotient form:
`∂/∂β T̄_o(β, F)(x) = -(F(x)^θ (1 - F(x))^θ / (β F(x)^θ + (1 - F(x))^θ)^2)`. -/
theorem hasDerivAt_omoSurvival_div {θ β : ℝ} {F : ℝ → ℝ} {x : ℝ} (hβ : 0 < β)
    (hF : F x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun b ↦ omoSurvival θ b F x)
      (-((F x) ^ θ * (1 - F x) ^ θ / (β * (F x) ^ θ + (1 - F x) ^ θ) ^ 2)) β := by
  have hD : β * (F x) ^ θ + (1 - F x) ^ θ ≠ 0 :=
    (omoDenom_pos hβ ⟨hF.1.le, hF.2.le⟩).ne'
  have hden : HasDerivAt (fun b ↦ b * (F x) ^ θ + (1 - F x) ^ θ) ((F x) ^ θ) β := by
    simpa only [id, one_mul] using
      ((hasDerivAt_id β).mul_const ((F x) ^ θ)).add_const ((1 - F x) ^ θ)
  simp only [omoSurvival_apply]
  convert (hasDerivAt_const β ((1 - F x) ^ θ)).div hden hD using 1
  ring

/-- Derivative of `omoSurvival` in `β` in the paper's odds-ratio form (`omo.tex:228`):
`∂/∂β T̄_o(β, F)(x) = -(T̄_o(β, F)(x)^2 * (F(x) / (1 - F(x)))^θ)`. -/
theorem hasDerivAt_omoSurvival {θ β : ℝ} {F : ℝ → ℝ} {x : ℝ} (hβ : 0 < β)
    (hF : F x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun b ↦ omoSurvival θ b F x)
      (-((omoSurvival θ β F x) ^ 2 * (F x / (1 - F x)) ^ θ)) β := by
  have h1 : 0 < 1 - F x := by linarith [hF.2]
  have hb : (1 - F x) ^ θ ≠ 0 := (Real.rpow_pos_of_pos h1 θ).ne'
  have hD : β * (F x) ^ θ + (1 - F x) ^ θ ≠ 0 :=
    (omoDenom_pos hβ ⟨hF.1.le, hF.2.le⟩).ne'
  convert hasDerivAt_omoSurvival_div (θ := θ) hβ hF using 1
  rw [omoSurvival_apply, Real.div_rpow hF.1.le h1.le θ]
  field_simp [hb, hD]

private lemma monotoneOn_omoDistortion {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β) :
    MonotoneOn (fun u : ℝ ↦ β * u ^ θ / (β * u ^ θ + (1 - u) ^ θ)) (Icc 0 1) := by
  intro u hu v hv huv
  rw [div_le_div_iff₀ (omoDenom_pos hβ hu) (omoDenom_pos hβ hv)]
  have ha_le : u ^ θ ≤ v ^ θ := Real.rpow_le_rpow hu.1 huv hθ.le
  have hb_le : (1 - v) ^ θ ≤ (1 - u) ^ θ :=
    Real.rpow_le_rpow (by linarith [hv.2]) (by linarith) hθ.le
  have hprod : u ^ θ * (1 - v) ^ θ ≤ v ^ θ * (1 - u) ^ θ :=
    mul_le_mul ha_le hb_le (Real.rpow_nonneg (by linarith [hv.2]) θ)
      ((Real.rpow_nonneg hu.1 θ).trans ha_le)
  nlinarith

private lemma continuousOn_omoDistortion {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β) :
    ContinuousOn (fun u : ℝ ↦ β * u ^ θ / (β * u ^ θ + (1 - u) ^ θ)) (Icc 0 1) := by
  have h1 : Continuous (fun u : ℝ ↦ β * u ^ θ) :=
    continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hθ.le)
  have h2 : Continuous (fun u : ℝ ↦ (1 - u) ^ θ) :=
    (continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hθ.le
  exact h1.continuousOn.div (h1.add h2).continuousOn fun u hu ↦ (omoDenom_pos hβ hu).ne'

/-- The oMO probability law with parameters `θ > 0`, `β > 0` and baseline measure `μ₀`, whose CDF
is `x ↦ β (cdf μ₀ x)^θ / (β (cdf μ₀ x)^θ + (1 - cdf μ₀ x)^θ)`. -/
noncomputable def omoLaw (θ β : ℝ) (hθ : 0 < θ) (hβ : 0 < β) (μ₀ : Measure ℝ) : Measure ℝ :=
  distortedLaw (fun u ↦ β * u ^ θ / (β * u ^ θ + (1 - u) ^ θ))
    (monotoneOn_omoDistortion hθ hβ) (continuousOn_omoDistortion hθ hβ) μ₀

/-- `omoLaw θ β hθ hβ μ₀` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureOmoLaw (θ β : ℝ) (hθ : 0 < θ) (hβ : 0 < β) (μ₀ : Measure ℝ) :
    IsProbabilityMeasure (omoLaw θ β hθ hβ μ₀) := by
  exact isProbabilityMeasure_distortedLaw _ _ _
    (by simp [Real.zero_rpow hθ.ne']) (by simp [Real.zero_rpow hθ.ne', div_self hβ.ne']) μ₀

/-- The CDF of `omoLaw θ β hθ hβ μ₀` is `omoTransform θ β (cdf μ₀)`. -/
theorem cdf_omoLaw (θ β : ℝ) (hθ : 0 < θ) (hβ : 0 < β) (μ₀ : Measure ℝ) (x : ℝ) :
    ProbabilityTheory.cdf (omoLaw θ β hθ hβ μ₀) x =
      omoTransform θ β (ProbabilityTheory.cdf μ₀) x := by
  exact cdf_distortedLaw _ _ _
    (by simp [Real.zero_rpow hθ.ne']) (by simp [Real.zero_rpow hθ.ne', div_self hβ.ne']) μ₀ x

/-- The survival function `1 - cdf (omoLaw θ β hθ hβ μ₀) x` is
`omoSurvival θ β (cdf μ₀) x`. -/
theorem one_sub_cdf_omoLaw (θ β : ℝ) (hθ : 0 < θ) (hβ : 0 < β) (μ₀ : Measure ℝ) (x : ℝ) :
    1 - ProbabilityTheory.cdf (omoLaw θ β hθ hβ μ₀) x =
      omoSurvival θ β (ProbabilityTheory.cdf μ₀) x := by
  rw [cdf_omoLaw, one_sub_omoTransform hβ
    ⟨ProbabilityTheory.cdf_nonneg μ₀ x, ProbabilityTheory.cdf_le_one μ₀ x⟩]

end OMO

/-! ### 6. Standard Exponential Baseline -/

section ExponentialBaseline

/-- The CDF of the standard exponential law `expMeasure 1` (`ex:exp`, `general.tex:97`). -/
theorem cdf_expMeasure_one (x : ℝ) :
    ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1) x =
      if 0 ≤ x then 1 - Real.exp (-x) else 0 := by
  simpa only [one_mul] using ProbabilityTheory.cdf_expMeasure_eq one_pos x

/-- The survival function of the standard exponential law `expMeasure 1`. -/
theorem one_sub_cdf_expMeasure_one (x : ℝ) :
    1 - ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1) x =
      if 0 ≤ x then Real.exp (-x) else 1 := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  rw [← Measure.measureReal_Ioi_eq_one_sub_cdf]
  simpa only [one_mul] using TauCeti.Probability.measureReal_Ioi_expMeasure one_pos x

/-- Applying the PHR transformation with rate `β > 0` to the standard exponential baseline yields
CDF `1 - exp (-(β * x))` for `x ≥ 0` (`ex:exp`, `general.tex:97`). -/
theorem cdf_phrLaw_expMeasure_one (β : ℝ) (hβ : 0 < β) (x : ℝ) (hx : 0 ≤ x) :
    ProbabilityTheory.cdf (phrLaw β hβ (ProbabilityTheory.expMeasure 1)) x =
      1 - Real.exp (-(β * x)) := by
  rw [cdf_phrLaw, phrTransform_apply, cdf_expMeasure_one, ite_eq_left hx, sub_sub_cancel,
    ← Real.exp_mul]
  ring_nf

/-- Applying the PHR transformation with rate `β > 0` to `expMeasure 1` yields `expMeasure β`. -/
theorem phrLaw_expMeasure_one (β : ℝ) (hβ : 0 < β) :
    phrLaw β hβ (ProbabilityTheory.expMeasure 1) = ProbabilityTheory.expMeasure β := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure β) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hβ
  refine Measure.eq_of_cdf _ _ ?_
  ext x
  by_cases hx : 0 ≤ x
  · rw [cdf_phrLaw_expMeasure_one β hβ x hx, ProbabilityTheory.cdf_expMeasure_eq hβ x,
      ite_eq_left hx]
  · rw [cdf_phrLaw, phrTransform_apply, cdf_expMeasure_one, ite_eq_right hx, sub_zero,
      Real.one_rpow, sub_self, ProbabilityTheory.cdf_expMeasure_eq hβ x, ite_eq_right hx]

end ExponentialBaseline

end Papers.arxiv_2604_26026
