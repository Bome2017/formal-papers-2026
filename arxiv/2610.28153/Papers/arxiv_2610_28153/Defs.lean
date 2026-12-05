module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raghav Bongole, Amirreza Zamani, Tobias J.
   Oechtering, Mikael Skoglund, "Lower bounds for Bayesian CVaR in interactive problems with
   local differential privacy", arXiv:2610.28153 (v1), https://arxiv.org/abs/2610.28153.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.RiskMeasure
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Composition.CompProd
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.ProductMeasure

/-!
# Interactive Statistical Decision Making, Extended Bayesian CVaR, and Canonical Models

This module formalizes the core probability-theoretic definitions and model families for
interactive statistical decision making (ISDM) and fixed-prior Bayesian Conditional Value-at-Risk
(CVaR) under standard Lean axioms:

* Positive part `posPart` and the extended `EReal`-valued Rockafellar–Uryasev CVaR functional
  `cvarERealObj` and `cvarEReal`, together with its exact bridge to
  `ProbabilityTheory.rvExpectedShortfall` on integrable losses, nonnegativity and `Ici 0`
  reduction on nonnegative losses, monotonicity without integrability hypotheses, and `Icc 0 L_max`
  threshold restriction on bounded losses.
* Interactive statistical decision making (`History`, `Transcript`, `historyPrefix`,
  `historySnocEquiv`, `ISDMProcedure`, `ISDMEnv`, `stepKernel`, `transcriptKernelAux`,
  `transcriptKernel`, `transcriptLaw`, `bayesianJointLaw`, `bayesianCVaR`, `bayesianCVaRReal`, and
  `optimalBayesianCVaR`), including prefix marginal consistency and the single-round `compProd`
  factorization.
* Canonical statistical problem setups: symmetric two-point priors (`twoPointPrior`), squared and
  clipped squared-error losses (`sqErrorLoss`, `clippedSqLoss`), Gaussian mean estimation
  (`gaussianMeanEnv`), `K`-armed Gaussian stochastic bandits (`gaussianBanditEnv`,
  `gaussianNullBanditEnv`, `uniformArmPrior`, `armPullCount`, `pseudoRegret`), and the bounded
  Rademacher observation model (`rademacherSignMeasure`, `boundedMeanEnv`).
-/

public section

namespace Papers.arxiv_2610_28153

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal

/-! ### 1. Positive Part and Extended Rockafellar–Uryasev CVaR -/

/-- Positive part `[x]_+ = max x 0` of a real number. -/
def posPart (x : ℝ) : ℝ := max x 0

/-- Unapplied definitional equality for `posPart`. -/
theorem posPart_def : posPart = fun x ↦ max x 0 := by rfl

@[simp, grind =]
theorem posPart_apply (x : ℝ) : posPart x = max x 0 := by rfl

/-- The positive part of any real number is nonnegative. -/
theorem posPart_nonneg (x : ℝ) : 0 ≤ posPart x := by exact le_max_right x 0

/-- Any real number is bounded above by its positive part. -/
theorem le_posPart (x : ℝ) : x ≤ posPart x := by exact le_max_left x 0

/-- On nonnegative inputs, `posPart` is the identity. -/
theorem posPart_of_nonneg {x : ℝ} (hx : 0 ≤ x) : posPart x = x := by exact max_eq_left hx

/-- On nonpositive inputs, `posPart` vanishes. -/
theorem posPart_of_nonpos {x : ℝ} (hx : x ≤ 0) : posPart x = 0 := by exact max_eq_right hx

/-- `posPart` is monotone on `ℝ`. -/
theorem posPart_mono : Monotone posPart := by exact fun _ _ h ↦ max_le_max_right 0 h

/-- Extended `EReal`-valued Rockafellar–Uryasev excess-loss objective
`s + (1 - α)⁻¹ * ∫⁻ ω, ENNReal.ofReal (max (L ω - s) 0) ∂P`, defined via the Lebesgue integral so
that heavy-tailed or non-integrable losses evaluate to `⊤` rather than Bochner-integral `0`. -/
noncomputable def cvarERealObj {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (α : ℝ) (L : Ω → ℝ) (s : ℝ) : EReal :=
  (s : EReal) +
    ((ENNReal.ofReal (1 - α)⁻¹ *
      ∫⁻ ω, ENNReal.ofReal (max (L ω - s) 0) ∂P : ℝ≥0∞) : EReal)

/-- Unapplied definitional equality for `cvarERealObj`. -/
theorem cvarERealObj_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (α : ℝ) (L : Ω → ℝ) :
    cvarERealObj P α L = fun (s : ℝ) ↦ (s : EReal) +
      ((ENNReal.ofReal (1 - α)⁻¹ *
        ∫⁻ ω, ENNReal.ofReal (max (L ω - s) 0) ∂P : ℝ≥0∞) : EReal) := by rfl

@[simp, grind =]
theorem cvarERealObj_apply {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (α : ℝ) (L : Ω → ℝ) (s : ℝ) :
    cvarERealObj P α L s = (s : EReal) +
      ((ENNReal.ofReal (1 - α)⁻¹ *
        ∫⁻ ω, ENNReal.ofReal (max (L ω - s) 0) ∂P : ℝ≥0∞) : EReal) := by rfl

/-- Extended `EReal`-valued Conditional Value-at-Risk `⨅ s : ℝ, cvarERealObj P α L s`. -/
noncomputable def cvarEReal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (α : ℝ) (L : Ω → ℝ) : EReal :=
  ⨅ s : ℝ, cvarERealObj P α L s

/-- Unapplied definitional equality for `cvarEReal`. -/
theorem cvarEReal_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (α : ℝ) :
    cvarEReal P α = fun L ↦ ⨅ s : ℝ, cvarERealObj P α L s := by rfl

@[simp, grind =]
theorem cvarEReal_apply {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (α : ℝ) (L : Ω → ℝ) :
    cvarEReal P α L = ⨅ s : ℝ, cvarERealObj P α L s := by rfl

/-- Almost-everywhere monotonicity of `cvarERealObj` with respect to the loss random variable. -/
theorem cvarERealObj_mono_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} {L₁ L₂ : Ω → ℝ} (h : L₁ ≤ᵐ[P] L₂) (s : ℝ) :
    cvarERealObj P α L₁ s ≤ cvarERealObj P α L₂ s := by
  rw [cvarERealObj_apply, cvarERealObj_apply]
  refine add_le_add le_rfl (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
    (mul_le_mul_of_nonneg_left ?_ bot_le))
  exact lintegral_mono_ae (h.mono fun _ hω ↦ ENNReal.ofReal_le_ofReal (max_le_max_right 0
    (sub_le_sub_right hω s)))

/-- Almost-everywhere congruence of `cvarERealObj`. -/
theorem cvarERealObj_congr_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} {L₁ L₂ : Ω → ℝ} (h : L₁ =ᵐ[P] L₂) (s : ℝ) :
    cvarERealObj P α L₁ s = cvarERealObj P α L₂ s :=
  le_antisymm (cvarERealObj_mono_ae h.le s) (cvarERealObj_mono_ae h.symm.le s)

/-- Almost-everywhere monotonicity of `cvarEReal` without integrability assumptions. -/
theorem cvarEReal_mono_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} {L₁ L₂ : Ω → ℝ} (h : L₁ ≤ᵐ[P] L₂) :
    cvarEReal P α L₁ ≤ cvarEReal P α L₂ := by
  rw [cvarEReal_apply, cvarEReal_apply]
  exact iInf_mono fun s ↦ cvarERealObj_mono_ae h s

/-- Pointwise monotonicity of `cvarEReal` without integrability assumptions. -/
theorem cvarEReal_mono {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} {L₁ L₂ : Ω → ℝ} (h : L₁ ≤ L₂) :
    cvarEReal P α L₁ ≤ cvarEReal P α L₂ :=
  cvarEReal_mono_ae (Filter.Eventually.of_forall h)

/-- Almost-everywhere congruence of `cvarEReal`. -/
theorem cvarEReal_congr_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} {L₁ L₂ : Ω → ℝ} (h : L₁ =ᵐ[P] L₂) :
    cvarEReal P α L₁ = cvarEReal P α L₂ :=
  le_antisymm (cvarEReal_mono_ae h.le) (cvarEReal_mono_ae h.symm.le)

private lemma integrable_excess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {L : Ω → ℝ} (hL : Integrable L P) (s : ℝ) :
    Integrable (fun ω ↦ max (L ω - s) 0) P :=
  (hL.sub (integrable_const s)).sup (integrable_const 0)

/-- When `L` is integrable and `α ∈ Set.Ioo 0 1`, `cvarERealObj` equals the real Bochner
Rockafellar–Uryasev objective coerced to `EReal`. -/
theorem cvarERealObj_eq_coe_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {L : Ω → ℝ} (hL : Integrable L P) (s : ℝ) :
    cvarERealObj P α L s = ((s + (1 - α)⁻¹ * ∫ ω, max (L ω - s) 0 ∂P : ℝ) : EReal) := by
  have h1α : 0 ≤ (1 - α)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hα.2).le
  have hint : Integrable (fun ω ↦ max (L ω - s) 0) P := integrable_excess hL s
  have hnn : 0 ≤ ∫ ω, max (L ω - s) 0 ∂P :=
    integral_nonneg fun _ ↦ le_max_right _ _
  rw [cvarERealObj_apply,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _),
    ← ENNReal.ofReal_mul h1α, EReal.coe_ennreal_ofReal,
    max_eq_left (mul_nonneg h1α hnn), ← EReal.coe_add]

/-- When `L` is integrable under a probability measure `P` and `α ∈ Set.Ioo 0 1`, `cvarEReal P α L`
coincides with `(ProbabilityTheory.rvExpectedShortfall P α L : EReal)`. -/
theorem cvarEReal_eq_coe_rvExpectedShortfall {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {L : Ω → ℝ} (hL : Integrable L P) :
    cvarEReal P α L = (ProbabilityTheory.rvExpectedShortfall P α L : EReal) := by
  let _ : IsProbabilityMeasure (P.map L) :=
    (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr ‹_›
  have hid : Integrable id (P.map L) :=
    (integrable_map_measure aestronglyMeasurable_id hL.aemeasurable).mpr hL
  have hobj (s : ℝ) :
      cvarERealObj P α L s = (ProbabilityTheory.rockafellarUryasevObj (P.map L) α s : EReal) := by
    rw [cvarERealObj_eq_coe_of_integrable hα hL s, ProbabilityTheory.rockafellarUryasevObj_apply,
      integral_map hL.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  have hleast := ProbabilityTheory.isLeast_range_rockafellarUryasevObj hid hα
  rw [cvarEReal_apply, ProbabilityTheory.rvExpectedShortfall_apply]
  refine le_antisymm ?_ ?_
  · rcases hleast.1 with ⟨s₀, hs₀⟩
    exact iInf_le_of_le s₀ (by rw [hobj s₀, hs₀])
  · refine le_iInf fun s ↦ ?_
    rw [hobj s, EReal.coe_le_coe_iff]
    exact hleast.2 ⟨s, rfl⟩

/-- For an almost-everywhere nonnegative loss `L` and nonpositive threshold `s ≤ 0`, the extended
Rockafellar–Uryasev objective at `0` is at most its value at `s`. -/
theorem cvarERealObj_zero_le_of_nonpos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {L : Ω → ℝ} (hL : 0 ≤ᵐ[P] L) {s : ℝ} (hs : s ≤ 0) :
    cvarERealObj P α L 0 ≤ cvarERealObj P α L s := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have h1α_inv : 0 < (1 - α)⁻¹ := inv_pos.mpr h1α
  have h0_eq : ∫⁻ ω, ENNReal.ofReal (max (L ω - 0) 0) ∂P = ∫⁻ ω, ENNReal.ofReal (L ω) ∂P := by
    refine lintegral_congr_ae (hL.mono fun ω (hω : 0 ≤ L ω) ↦ ?_)
    dsimp only
    rw [sub_zero, max_eq_left hω]
  have hs_eq : ∫⁻ ω, ENNReal.ofReal (max (L ω - s) 0) ∂P =
      (∫⁻ ω, ENNReal.ofReal (L ω) ∂P) + ENNReal.ofReal (-s) := by
    have hae : (fun ω ↦ ENNReal.ofReal (max (L ω - s) 0)) =ᵐ[P]
        fun ω ↦ ENNReal.ofReal (L ω) + ENNReal.ofReal (-s) := by
      refine hL.mono fun ω (hω : 0 ≤ L ω) ↦ ?_
      dsimp only
      have hsub : 0 ≤ L ω - s := sub_nonneg.mpr (hs.trans hω)
      rw [max_eq_left hsub, sub_eq_add_neg, ENNReal.ofReal_add hω (neg_nonneg.mpr hs)]
    rw [lintegral_congr_ae hae, lintegral_add_right _ measurable_const, lintegral_const,
      measure_univ, mul_one]
  set I := ∫⁻ ω, ENNReal.ofReal (L ω) ∂P
  rw [cvarERealObj_apply, cvarERealObj_apply, h0_eq, hs_eq]
  rcases eq_or_ne I ⊤ with hI | hI
  · have hmul_top : ENNReal.ofReal (1 - α)⁻¹ * (I + ENNReal.ofReal (-s)) = ⊤ := by
      rw [hI, top_add, ENNReal.mul_top (ENNReal.ofReal_pos.mpr h1α_inv).ne']
    rw [hmul_top, EReal.coe_ennreal_top, EReal.coe_add_top]
    exact le_top
  · have hI_eq : I = ENNReal.ofReal I.toReal := (ENNReal.ofReal_toReal hI).symm
    have hns : 0 ≤ -s := neg_nonneg.mpr hs
    have hmul0 : ENNReal.ofReal (1 - α)⁻¹ * I = ENNReal.ofReal ((1 - α)⁻¹ * I.toReal) := by
      conv_lhs => rw [hI_eq]
      rw [← ENNReal.ofReal_mul h1α_inv.le]
    have hmuls : ENNReal.ofReal (1 - α)⁻¹ * (I + ENNReal.ofReal (-s)) =
        ENNReal.ofReal ((1 - α)⁻¹ * (I.toReal + -s)) := by
      conv_lhs => rw [hI_eq]
      rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg hns, ← ENNReal.ofReal_mul h1α_inv.le]
    rw [hmul0, hmuls, EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal,
      max_eq_left (mul_nonneg h1α_inv.le ENNReal.toReal_nonneg),
      max_eq_left (mul_nonneg h1α_inv.le (add_nonneg ENNReal.toReal_nonneg hns)),
      EReal.coe_zero, zero_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hkey : s + (1 - α)⁻¹ * (I.toReal + -s) - (1 - α)⁻¹ * I.toReal =
        (-s) * (α * (1 - α)⁻¹) := by
      have hne : 1 - α ≠ 0 := h1α.ne'
      field_simp [hne]
      ring
    linarith [mul_nonneg hns (mul_nonneg hα.1.le h1α_inv.le)]

/-- On almost-everywhere nonnegative losses, the infimum defining `cvarEReal` can be restricted to
nonnegative thresholds `s ∈ Set.Ici 0`. -/
theorem cvarEReal_eq_iInf_Ici {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {L : Ω → ℝ} (hL : 0 ≤ᵐ[P] L) :
    cvarEReal P α L = ⨅ s ∈ Set.Ici (0 : ℝ), cvarERealObj P α L s := by
  rw [cvarEReal_apply]
  refine le_antisymm (le_iInf₂ fun s _ ↦ iInf_le _ s) (le_iInf fun s ↦ ?_)
  rcases le_total 0 s with hs | hs
  · exact iInf₂_le s hs
  · exact (iInf₂_le (0 : ℝ) (le_rfl : (0 : ℝ) ∈ Set.Ici 0)).trans
      (cvarERealObj_zero_le_of_nonpos hα hL hs)

/-- For an almost-everywhere nonnegative loss `L` and `α ∈ Set.Ioo 0 1`, `0 ≤ cvarEReal P α L`. -/
theorem cvarEReal_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {L : Ω → ℝ} (hL : 0 ≤ᵐ[P] L) :
    0 ≤ cvarEReal P α L := by
  rw [cvarEReal_eq_iInf_Ici hα hL]
  refine le_iInf₂ fun s (hs : 0 ≤ s) ↦ ?_
  rw [cvarERealObj_apply]
  exact add_nonneg (EReal.coe_nonneg.mpr hs) (EReal.coe_ennreal_nonneg _)

/-- Any measurable random variable bounded between `0` and `L_max` under a finite measure is
Bochner integrable. -/
theorem integrable_of_nonneg_of_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {L : Ω → ℝ} {L_max : ℝ}
    (hL_meas : AEMeasurable L P) (hL : ∀ᵐ ω ∂P, 0 ≤ L ω ∧ L ω ≤ L_max) :
    Integrable L P := by
  refine Integrable.mono' (integrable_const (max L_max 0)) hL_meas.aestronglyMeasurable ?_
  refine hL.mono fun ω hω ↦ ?_
  rw [Real.norm_of_nonneg hω.1]
  exact hω.2.trans (le_max_left L_max 0)

/-- For a bounded nonnegative loss `0 ≤ L ≤ L_max` (`0 ≤ L_max`), the Rockafellar–Uryasev infimum
for `rvExpectedShortfall` restricts to thresholds `s ∈ Set.Icc 0 L_max`. -/
theorem rvExpectedShortfall_eq_iInf_Icc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α L_max : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (hLmax : 0 ≤ L_max) {L : Ω → ℝ} (hL_meas : AEMeasurable L P)
    (hL : ∀ ω, 0 ≤ L ω ∧ L ω ≤ L_max) :
    ProbabilityTheory.rvExpectedShortfall P α L =
      ⨅ s : Set.Icc (0 : ℝ) L_max, (s.1 + (1 - α)⁻¹ * ∫ ω, max (L ω - s.1) 0 ∂P) := by
  have hint : Integrable L P :=
    integrable_of_nonneg_of_le hL_meas (Filter.Eventually.of_forall hL)
  let _ : IsProbabilityMeasure (P.map L) :=
    (Measure.isProbabilityMeasure_map_iff hL_meas).mpr ‹_›
  have hid : Integrable id (P.map L) :=
    (integrable_map_measure aestronglyMeasurable_id hL_meas).mpr hint
  set obj : ℝ → ℝ := fun s ↦ s + (1 - α)⁻¹ * ∫ ω, max (L ω - s) 0 ∂P
  have hobj_eq (s : ℝ) : ProbabilityTheory.rockafellarUryasevObj (P.map L) α s = obj s := by
    rw [ProbabilityTheory.rockafellarUryasevObj_apply,
      integral_map hL_meas (Continuous.aestronglyMeasurable (by fun_prop))]
  have hle_all (s : ℝ) : ProbabilityTheory.rvExpectedShortfall P α L ≤ obj s := by
    rw [ProbabilityTheory.rvExpectedShortfall_apply, ← hobj_eq s]
    exact ProbabilityTheory.expectedShortfall_le_rockafellarUryasevObj hid hα s
  set v := ProbabilityTheory.valueAtRisk (P.map L) α
  have hv_eq : obj v = ProbabilityTheory.rvExpectedShortfall P α L := by
    rw [ProbabilityTheory.rvExpectedShortfall_apply, ← hobj_eq v]
    exact ProbabilityTheory.rockafellarUryasevObj_valueAtRisk hid hα
  set t₀ : ℝ := max 0 (min L_max v)
  have ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) L_max :=
    ⟨le_max_left _ _, max_le hLmax (min_le_left _ _)⟩
  have ht₀_le : obj t₀ ≤ obj v := by
    rcases le_or_gt v 0 with hv0 | hv0
    · have ht₀0 : t₀ = 0 := max_eq_left (min_le_of_right_le hv0)
      rw [ht₀0]
      have h0le := cvarERealObj_zero_le_of_nonpos (P := P) hα
        (Filter.Eventually.of_forall fun ω ↦ (hL ω).1) hv0
      rwa [cvarERealObj_eq_coe_of_integrable hα hint 0,
        cvarERealObj_eq_coe_of_integrable hα hint v, EReal.coe_le_coe_iff] at h0le
    · rcases le_or_gt v L_max with hvL | hvL
      · have ht₀v : t₀ = v := by simp [t₀, min_eq_right hvL, max_eq_right hv0.le]
        rw [ht₀v]
      · have ht₀L : t₀ = L_max := by simp [t₀, min_eq_left hvL.le, max_eq_right hLmax]
        have hobjL : obj L_max = L_max := by
          simp only [obj]
          have h0 : ∀ ω, max (L ω - L_max) 0 = 0 := fun ω ↦
            max_eq_right (sub_nonpos.mpr (hL ω).2)
          simp [h0]
        have hobjv : obj v = v := by
          simp only [obj]
          have h0 : ∀ ω, max (L ω - v) 0 = 0 := fun ω ↦
            max_eq_right (sub_nonpos.mpr ((hL ω).2.trans hvL.le))
          simp [h0]
        rw [ht₀L, hobjL, hobjv]
        exact hvL.le
  have hbdd : BddBelow (Set.range fun s : Set.Icc (0 : ℝ) L_max ↦ obj s.1) :=
    ⟨ProbabilityTheory.rvExpectedShortfall P α L, by rintro _ ⟨s, rfl⟩; exact hle_all s.1⟩
  have : Nonempty (Set.Icc (0 : ℝ) L_max) := ⟨⟨0, le_rfl, hLmax⟩⟩
  exact le_antisymm (le_ciInf fun s ↦ hle_all s.1)
    ((ciInf_le hbdd ⟨t₀, ht₀_mem⟩).trans (ht₀_le.trans_eq hv_eq))

/-- Lower-bounding `s + (1 - α)⁻¹ * ∫ ω, max (L ω - s) 0 ∂P` by `B` across `s ∈ Set.Icc 0 L_max`
yields `B ≤ ProbabilityTheory.rvExpectedShortfall P α L` when `0 ≤ L ≤ L_max`. -/
theorem le_rvExpectedShortfall_of_le_on_Icc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α L_max B : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (hLmax : 0 ≤ L_max) {L : Ω → ℝ} (hL_meas : AEMeasurable L P)
    (hL : ∀ ω, 0 ≤ L ω ∧ L ω ≤ L_max)
    (hB : ∀ s ∈ Set.Icc (0 : ℝ) L_max, B ≤ s + (1 - α)⁻¹ * ∫ ω, max (L ω - s) 0 ∂P) :
    B ≤ ProbabilityTheory.rvExpectedShortfall P α L := by
  have : Nonempty (Set.Icc (0 : ℝ) L_max) := ⟨⟨0, le_rfl, hLmax⟩⟩
  rw [rvExpectedShortfall_eq_iInf_Icc hα hLmax hL_meas hL]
  exact le_ciInf fun s ↦ hB s.1 s.2

/-- `EReal` counterpart of `le_rvExpectedShortfall_of_le_on_Icc`: a uniform lower bound `B` on the
Rockafellar–Uryasev objective over `Set.Icc 0 L_max` yields `(B : EReal) ≤ cvarEReal P α L`. -/
theorem coe_le_cvarEReal_of_le_on_Icc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α L_max B : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (hLmax : 0 ≤ L_max) {L : Ω → ℝ} (hL_meas : AEMeasurable L P)
    (hL : ∀ ω, 0 ≤ L ω ∧ L ω ≤ L_max)
    (hB : ∀ s ∈ Set.Icc (0 : ℝ) L_max, B ≤ s + (1 - α)⁻¹ * ∫ ω, max (L ω - s) 0 ∂P) :
    (B : EReal) ≤ cvarEReal P α L := by
  have hint : Integrable L P :=
    integrable_of_nonneg_of_le hL_meas (Filter.Eventually.of_forall hL)
  rw [cvarEReal_eq_coe_rvExpectedShortfall hα hint, EReal.coe_le_coe_iff]
  exact le_rvExpectedShortfall_of_le_on_Icc hα hLmax hL_meas hL hB

/-! ### 2. Interactive Statistical Decision Making (ISDM) -/

/-- `t`-round action-observation history `Fin t → A × Y`. -/
abbrev History (A Y : Type*) (t : ℕ) : Type _ := Fin t → A × Y

/-- Full `T`-round interaction transcript `Fin T → A × Y`. -/
abbrev Transcript (A Y : Type*) (T : ℕ) : Type _ := History A Y T

/-- Truncation of a `T`-round history to its first `t` rounds (`t ≤ T`). -/
def historyPrefix {A Y : Type*} {t T : ℕ} (ht : t ≤ T) (h : History A Y T) : History A Y t :=
  fun i ↦ h (Fin.castLE ht i)

/-- Unapplied definitional equality for `historyPrefix`. -/
theorem historyPrefix_def {A Y : Type*} {t T : ℕ} (ht : t ≤ T) :
    historyPrefix (A := A) (Y := Y) ht = fun h i ↦ h (Fin.castLE ht i) := by rfl

@[simp, grind =] theorem historyPrefix_apply {A Y : Type*} {t T : ℕ} (ht : t ≤ T)
    (h : History A Y T) (i : Fin t) : historyPrefix ht h i = h (Fin.castLE ht i) := by rfl

@[simp] theorem historyPrefix_self {A Y : Type*} {T : ℕ} (ht : T ≤ T) (h : History A Y T) :
    historyPrefix ht h = h := by funext i; simp

/-- Unapplied identity for `historyPrefix` at equal lengths. -/
theorem historyPrefix_self_eq_id {A Y : Type*} {T : ℕ} (ht : T ≤ T) :
    (historyPrefix (A := A) (Y := Y) ht) = id := by funext h; exact historyPrefix_self ht h

/-- Transitivity of `historyPrefix` under composition. -/
theorem historyPrefix_trans {A Y : Type*} {t₁ t₂ t₃ : ℕ} (h₁₂ : t₁ ≤ t₂) (h₂₃ : t₂ ≤ t₃)
    (h : History A Y t₃) :
    historyPrefix h₁₂ (historyPrefix h₂₃ h) = historyPrefix (h₁₂.trans h₂₃) h := by funext i; simp

/-- Prefix truncation `historyPrefix ht` is measurable on product measurable spaces. -/
theorem measurable_historyPrefix {A Y : Type*} [MeasurableSpace A] [MeasurableSpace Y]
    {t T : ℕ} (ht : t ≤ T) : Measurable (historyPrefix (A := A) (Y := Y) ht) := by
  rw [historyPrefix_def]; fun_prop

/-- Measurable equivalence appending one action-observation pair `(a, y)` at `Fin.last t` to a
`t`-round history. -/
def historySnocEquiv (A Y : Type*) [MeasurableSpace A] [MeasurableSpace Y] (t : ℕ) :
    (History A Y t × (A × Y)) ≃ᵐ History A Y (t + 1) :=
  MeasurableEquiv.prodComm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) ↦ A × Y) (Fin.last t)).symm

/-- Definitional equality for `historySnocEquiv`. -/
theorem historySnocEquiv_def (A Y : Type*) [MeasurableSpace A] [MeasurableSpace Y] (t : ℕ) :
    historySnocEquiv A Y t = MeasurableEquiv.prodComm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) ↦ A × Y) (Fin.last t)).symm := by rfl

@[simp, grind =] theorem historySnocEquiv_apply_castSucc {A Y : Type*} [MeasurableSpace A]
    [MeasurableSpace Y] {t : ℕ} (p : History A Y t × (A × Y)) (i : Fin t) :
    historySnocEquiv A Y t p (Fin.castSucc i) = p.1 i := by
  rw [historySnocEquiv_def, MeasurableEquiv.trans_apply,
    MeasurableEquiv.piFinSuccAbove_symm_apply]
  change Fin.insertNth (α := fun _ ↦ A × Y) (Fin.last t) p.2 p.1 (Fin.castSucc i) = p.1 i
  rw [← Fin.succAbove_last]
  exact Fin.insertNth_apply_succAbove (α := fun _ ↦ A × Y) (Fin.last t) p.2 p.1 i

@[simp, grind =] theorem historySnocEquiv_apply_last {A Y : Type*} [MeasurableSpace A]
    [MeasurableSpace Y] {t : ℕ} (p : History A Y t × (A × Y)) :
    historySnocEquiv A Y t p (Fin.last t) = p.2 := by
  rw [historySnocEquiv_def, MeasurableEquiv.trans_apply,
    MeasurableEquiv.piFinSuccAbove_symm_apply]
  change Fin.insertNth (α := fun _ ↦ A × Y) (Fin.last t) p.2 p.1 (Fin.last t) = p.2
  exact Fin.insertNth_apply_same (α := fun _ ↦ A × Y) (Fin.last t) p.2 p.1

@[simp, grind =] theorem historySnocEquiv_symm_apply {A Y : Type*} [MeasurableSpace A]
    [MeasurableSpace Y] {t : ℕ} (h : History A Y (t + 1)) :
    (historySnocEquiv A Y t).symm h = (historyPrefix (Nat.le_succ t) h, h (Fin.last t)) := by
  apply (historySnocEquiv A Y t).injective
  rw [MeasurableEquiv.apply_symm_apply]
  funext i
  refine Fin.lastCases (by simp) (fun j ↦ ?_) i
  rw [historySnocEquiv_apply_castSucc]; rfl

@[simp] theorem historyPrefix_historySnocEquiv {A Y : Type*} [MeasurableSpace A]
    [MeasurableSpace Y] {t : ℕ} (p : History A Y t × (A × Y)) :
    historyPrefix (Nat.le_succ t) (historySnocEquiv A Y t p) = p.1 :=
  funext fun i ↦ historySnocEquiv_apply_castSucc p i

/-- Truncating `historySnocEquiv A Y t p` to `s ≤ t` rounds recovers `historyPrefix hs p.1`. -/
theorem historyPrefix_historySnocEquiv_of_le {A Y : Type*} [MeasurableSpace A] [MeasurableSpace Y]
    {s t : ℕ} (hs : s ≤ t) (p : History A Y t × (A × Y)) :
    historyPrefix (Nat.le_succ_of_le hs) (historySnocEquiv A Y t p) = historyPrefix hs p.1 := by
  rw [← historyPrefix_trans hs (Nat.le_succ t), historyPrefix_historySnocEquiv]

/-- Interactive statistical decision-making procedure over `T` rounds, specifying a Markov action
kernel `policy t : Kernel (History A Y t.1) A` at each round `t : Fin T`. -/
@[ext]
structure ISDMProcedure (A Y : Type*) [MeasurableSpace A] [MeasurableSpace Y] (T : ℕ) where
  /-- Round-`t` randomized action-selection kernel given past history. -/
  policy : (t : Fin T) → Kernel (History A Y t.1) A
  /-- Each round's policy kernel is a Markov probability kernel. -/
  isMarkovKernel_policy : ∀ t, IsMarkovKernel (policy t) := by infer_instance

attribute [instance] ISDMProcedure.isMarkovKernel_policy

/-- Interactive statistical environment over model space `M`, action space `A`, observation space
`Y`, and horizon `T`, specifying a Markov observation kernel at each round `t : Fin T`. -/
@[ext]
structure ISDMEnv (M A Y : Type*) [MeasurableSpace M] [MeasurableSpace A] [MeasurableSpace Y]
    (T : ℕ) where
  /-- Round-`t` conditional observation kernel given `(model, (history, action))`. -/
  obsKernel : (t : Fin T) → Kernel (M × (History A Y t.1 × A)) Y
  /-- Each round's observation kernel is a Markov probability kernel. -/
  isMarkovKernel_obsKernel : ∀ t, IsMarkovKernel (obsKernel t) := by infer_instance

attribute [instance] ISDMEnv.isMarkovKernel_obsKernel

/-- Constant-action interactive procedure always playing `a₀ : A`. -/
noncomputable def constISDMProcedure {A Y : Type*} [MeasurableSpace A] [MeasurableSpace Y]
    (T : ℕ) (a₀ : A) : ISDMProcedure A Y T where
  policy _ := Kernel.const _ (Measure.dirac a₀)

/-- Definitional equality for `constISDMProcedure.policy`. -/
@[simp, grind =] theorem constISDMProcedure_policy {A Y : Type*} [MeasurableSpace A]
    [MeasurableSpace Y] (T : ℕ) (a₀ : A) (t : Fin T) :
    (constISDMProcedure (Y := Y) T a₀).policy t = Kernel.const _ (Measure.dirac a₀) := by rfl

/-- When the action space `A` is nonempty, the class `ISDMProcedure A Y T` is nonempty. -/
instance instNonemptyISDMProcedure {A Y : Type*} [MeasurableSpace A] [MeasurableSpace Y]
    (T : ℕ) [Nonempty A] : Nonempty (ISDMProcedure A Y T) :=
  let ⟨a₀⟩ := ‹Nonempty A›; ⟨constISDMProcedure T a₀⟩

/-- Single-round action-observation transition kernel at round `t : Fin T` given `(m, h)`. -/
noncomputable def stepKernel {M A Y : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] {T : ℕ} (env : ISDMEnv M A Y T) (alg : ISDMProcedure A Y T)
    (t : Fin T) : Kernel (M × History A Y t.1) (A × Y) :=
  ((alg.policy t).comap Prod.snd measurable_snd) ⊗ₖ
    ((env.obsKernel t).comap (fun p : (M × History A Y t.1) × A ↦ (p.1.1, (p.1.2, p.2)))
      (by fun_prop))

/-- Definitional equality for `stepKernel`. -/
theorem stepKernel_def {M A Y : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] {T : ℕ} (env : ISDMEnv M A Y T) (alg : ISDMProcedure A Y T)
    (t : Fin T) :
    stepKernel env alg t = ((alg.policy t).comap Prod.snd measurable_snd) ⊗ₖ
      ((env.obsKernel t).comap (fun p : (M × History A Y t.1) × A ↦ (p.1.1, (p.1.2, p.2)))
        (by fun_prop)) := by rfl

/-- `stepKernel env alg t` is a Markov kernel. -/
instance isMarkovKernel_stepKernel {M A Y : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] {T : ℕ} (env : ISDMEnv M A Y T) (alg : ISDMProcedure A Y T)
    (t : Fin T) : IsMarkovKernel (stepKernel env alg t) := by rw [stepKernel_def]; infer_instance

/-- Point-measure factorization of `stepKernel env alg t` at `(m, h)` as `compProd` of the
model-independent policy `alg.policy t h` with the observation kernel at `(m, h)`. -/
@[simp, grind =] theorem stepKernel_apply {M A Y : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] {T : ℕ} (env : ISDMEnv M A Y T) (alg : ISDMProcedure A Y T)
    (t : Fin T) (m : M) (h : History A Y t.1) :
    stepKernel env alg t (m, h) =
      (alg.policy t h) ⊗ₘ ((env.obsKernel t).comap (fun a ↦ (m, (h, a))) (by fun_prop)) := by
  rw [stepKernel_def, Kernel.compProd_apply_eq_compProd_sectR, Kernel.comap_apply]; congr 1

/-- Inductive `n`-round prefix transcript kernel (`n ≤ T`) from models `M` to `History A Y n`. -/
noncomputable def transcriptKernelAux {M A Y : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] {T : ℕ} (env : ISDMEnv M A Y T) (alg : ISDMProcedure A Y T) :
    (n : ℕ) → n ≤ T → Kernel M (History A Y n)
  | 0, _ => Kernel.const M (Measure.dirac Fin.elim0)
  | n + 1, hn =>
      ((transcriptKernelAux env alg n (Nat.le_of_succ_le hn)) ⊗ₖ
        (stepKernel env alg ⟨n, hn⟩)).map (historySnocEquiv A Y n)

/-- Zero-round base equation for `transcriptKernelAux`. -/
theorem transcriptKernelAux_zero {M A Y : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] {T : ℕ} (env : ISDMEnv M A Y T) (alg : ISDMProcedure A Y T)
    (h0 : 0 ≤ T) :
    transcriptKernelAux env alg 0 h0 = Kernel.const M (Measure.dirac Fin.elim0) := by rfl

/-- `(n + 1)`-round step equation for `transcriptKernelAux`. -/
theorem transcriptKernelAux_succ {M A Y : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] {T : ℕ} (env : ISDMEnv M A Y T) (alg : ISDMProcedure A Y T)
    (n : ℕ) (hn : n + 1 ≤ T) :
    transcriptKernelAux env alg (n + 1) hn =
      ((transcriptKernelAux env alg n (Nat.le_of_succ_le hn)) ⊗ₖ
        (stepKernel env alg ⟨n, hn⟩)).map (historySnocEquiv A Y n) := by rfl

/-- Every `n`-round prefix transcript kernel is a Markov kernel. -/
instance isMarkovKernel_transcriptKernelAux {M A Y : Type*} [MeasurableSpace M]
    [MeasurableSpace A] [MeasurableSpace Y] {T : ℕ} (env : ISDMEnv M A Y T)
    (alg : ISDMProcedure A Y T) (n : ℕ) (hn : n ≤ T) :
    IsMarkovKernel (transcriptKernelAux env alg n hn) := by
  induction n with
  | zero => rw [transcriptKernelAux_zero]; infer_instance
  | succ n ih =>
    rw [transcriptKernelAux_succ]
    let _ := ih (Nat.le_of_succ_le hn)
    let _ : @IsMarkovKernel (M × History A Y n) (A × Y) _ _ (stepKernel env alg ⟨n, hn⟩) :=
      isMarkovKernel_stepKernel env alg ⟨n, hn⟩
    exact Kernel.IsMarkovKernel.map _ (historySnocEquiv A Y n).measurable

@[simp, grind =] theorem transcriptKernelAux_zero_apply {M A Y : Type*} [MeasurableSpace M]
    [MeasurableSpace A] [MeasurableSpace Y] {T : ℕ} (env : ISDMEnv M A Y T)
    (alg : ISDMProcedure A Y T) (h0 : 0 ≤ T) (m : M) :
    transcriptKernelAux env alg 0 h0 m = Measure.dirac Fin.elim0 := by
  rw [transcriptKernelAux_zero, Kernel.const_apply]

@[simp, grind =] theorem transcriptKernelAux_succ_apply {M A Y : Type*} [MeasurableSpace M]
    [MeasurableSpace A] [MeasurableSpace Y] {T : ℕ} (env : ISDMEnv M A Y T)
    (alg : ISDMProcedure A Y T) (n : ℕ) (hn : n + 1 ≤ T) (m : M) :
    transcriptKernelAux env alg (n + 1) hn m =
      ((transcriptKernelAux env alg n (Nat.le_of_succ_le hn) m) ⊗ₘ
        (Kernel.sectR (stepKernel env alg ⟨n, hn⟩) m)).map (historySnocEquiv A Y n) := by
  let _ : @IsMarkovKernel (M × History A Y n) (A × Y) _ _ (stepKernel env alg ⟨n, hn⟩) :=
    isMarkovKernel_stepKernel env alg ⟨n, hn⟩
  rw [transcriptKernelAux_succ, Kernel.map_apply _ (historySnocEquiv A Y n).measurable,
    Kernel.compProd_apply_eq_compProd_sectR]

/-- One-step prefix marginal consistency: projecting `(n + 1)`-round histories to `n` rounds
recovers `transcriptKernelAux env alg n`. -/
theorem transcriptKernelAux_map_historyPrefix_succ {M A Y : Type*} [MeasurableSpace M]
    [MeasurableSpace A] [MeasurableSpace Y] {T : ℕ} (env : ISDMEnv M A Y T)
    (alg : ISDMProcedure A Y T) (n : ℕ) (hn : n + 1 ≤ T) (m : M) :
    (transcriptKernelAux env alg (n + 1) hn m).map (historyPrefix (Nat.le_succ n)) =
      transcriptKernelAux env alg n (Nat.le_of_succ_le hn) m := by
  let _ : @IsMarkovKernel (M × History A Y n) (A × Y) _ _ (stepKernel env alg ⟨n, hn⟩) :=
    isMarkovKernel_stepKernel env alg ⟨n, hn⟩
  rw [transcriptKernelAux_succ_apply,
    Measure.map_map (measurable_historyPrefix _) (historySnocEquiv A Y n).measurable]
  have hcomp : historyPrefix (Nat.le_succ n) ∘ historySnocEquiv A Y n = Prod.fst :=
    funext historyPrefix_historySnocEquiv
  rw [hcomp]
  exact Measure.fst_compProd (transcriptKernelAux env alg n (Nat.le_of_succ_le hn) m)
    (Kernel.sectR (stepKernel env alg ⟨n, hn⟩) m)

/-- General prefix marginal consistency of `transcriptKernelAux` for `n₁ ≤ n₂ ≤ T`. -/
theorem transcriptKernelAux_map_historyPrefix {M A Y : Type*} [MeasurableSpace M]
    [MeasurableSpace A] [MeasurableSpace Y] {T : ℕ} (env : ISDMEnv M A Y T)
    (alg : ISDMProcedure A Y T) {n₁ n₂ : ℕ} (h₁₂ : n₁ ≤ n₂) (hn₂ : n₂ ≤ T) (m : M) :
    (transcriptKernelAux env alg n₂ hn₂ m).map (historyPrefix h₁₂) =
      transcriptKernelAux env alg n₁ (h₁₂.trans hn₂) m := by
  induction n₂ with
  | zero =>
    obtain rfl : n₁ = 0 := Nat.eq_zero_of_le_zero h₁₂
    rw [historyPrefix_self_eq_id, Measure.map_id]
  | succ n ih =>
    rcases eq_or_lt_of_le h₁₂ with rfl | hlt
    · rw [historyPrefix_self_eq_id, Measure.map_id]
    · have hle : n₁ ≤ n := Nat.lt_succ_iff.mp hlt
      have hpre : historyPrefix (A := A) (Y := Y) h₁₂ =
          historyPrefix hle ∘ historyPrefix (Nat.le_succ n) :=
        funext fun h ↦ (historyPrefix_trans hle (Nat.le_succ n) h).symm
      rw [hpre, ← Measure.map_map (measurable_historyPrefix hle)
        (measurable_historyPrefix (Nat.le_succ n)),
        transcriptKernelAux_map_historyPrefix_succ, ih hle (Nat.le_of_succ_le hn₂)]

/-- Congruence of `transcriptKernelAux`: if two environments assign identical observation measures
at models `m₁` and `m₂` across all histories and actions, they induce the same prefix transcript
laws under any procedure `alg`. -/
theorem transcriptKernelAux_eq_of_obsKernel_eq {M₁ M₂ A Y : Type*}
    [MeasurableSpace M₁] [MeasurableSpace M₂] [MeasurableSpace A] [MeasurableSpace Y] {T : ℕ}
    (env₁ : ISDMEnv M₁ A Y T) (env₂ : ISDMEnv M₂ A Y T) (alg : ISDMProcedure A Y T)
    (m₁ : M₁) (m₂ : M₂)
    (hobs : ∀ (t : Fin T) (h : History A Y t.1) (a : A),
      env₁.obsKernel t (m₁, (h, a)) = env₂.obsKernel t (m₂, (h, a)))
    (n : ℕ) (hn : n ≤ T) :
    transcriptKernelAux env₁ alg n hn m₁ = transcriptKernelAux env₂ alg n hn m₂ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [transcriptKernelAux_succ_apply, transcriptKernelAux_succ_apply,
      ih (Nat.le_of_succ_le hn)]
    congr 2; ext h : 1
    rw [Kernel.sectR_apply, Kernel.sectR_apply, stepKernel_apply, stepKernel_apply]
    congr 1; ext a : 1; simp [hobs ⟨n, hn⟩ h a]

/-- Full `T`-round Markov transcript kernel `M →ₘ Measure (Transcript A Y T)`. -/
noncomputable def transcriptKernel {M A Y : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] {T : ℕ} (env : ISDMEnv M A Y T) (alg : ISDMProcedure A Y T) :
    Kernel M (Transcript A Y T) :=
  transcriptKernelAux env alg T le_rfl

/-- Definitional equality for `transcriptKernel`. -/
theorem transcriptKernel_def {M A Y : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] {T : ℕ} (env : ISDMEnv M A Y T) (alg : ISDMProcedure A Y T) :
    transcriptKernel env alg = transcriptKernelAux env alg T le_rfl := by rfl

/-- `transcriptKernel env alg` is a Markov kernel. -/
instance isMarkovKernel_transcriptKernel {M A Y : Type*} [MeasurableSpace M]
    [MeasurableSpace A] [MeasurableSpace Y] {T : ℕ} (env : ISDMEnv M A Y T)
    (alg : ISDMProcedure A Y T) : IsMarkovKernel (transcriptKernel env alg) := by
  rw [transcriptKernel_def]; infer_instance

/-- Induced `T`-round transcript distribution `ℙ^{m, alg}` under model `m : M`. -/
noncomputable def transcriptLaw {M A Y : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] {T : ℕ} (env : ISDMEnv M A Y T) (alg : ISDMProcedure A Y T) (m : M) :
    Measure (Transcript A Y T) :=
  transcriptKernel env alg m

/-- Unapplied definitional equality for `transcriptLaw`. -/
theorem transcriptLaw_def {M A Y : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] {T : ℕ} (env : ISDMEnv M A Y T) (alg : ISDMProcedure A Y T) :
    transcriptLaw env alg = fun m ↦ transcriptKernel env alg m := by rfl

@[simp, grind =] theorem transcriptLaw_apply {M A Y : Type*} [MeasurableSpace M]
    [MeasurableSpace A] [MeasurableSpace Y] {T : ℕ} (env : ISDMEnv M A Y T)
    (alg : ISDMProcedure A Y T) (m : M) : transcriptLaw env alg m = transcriptKernel env alg m :=
  by rfl

/-- `transcriptLaw env alg m` is a probability measure for every `m : M`. -/
instance isProbabilityMeasure_transcriptLaw {M A Y : Type*} [MeasurableSpace M]
    [MeasurableSpace A] [MeasurableSpace Y] {T : ℕ} (env : ISDMEnv M A Y T)
    (alg : ISDMProcedure A Y T) (m : M) : IsProbabilityMeasure (transcriptLaw env alg m) := by
  rw [transcriptLaw_apply]; infer_instance

/-- Prefix marginal consistency of `transcriptLaw`: pushing forward `transcriptLaw env alg m`
along `historyPrefix ht` yields `transcriptKernelAux env alg t ht m`. -/
theorem transcriptLaw_map_historyPrefix {M A Y : Type*} [MeasurableSpace M]
    [MeasurableSpace A] [MeasurableSpace Y] {T : ℕ} (env : ISDMEnv M A Y T)
    (alg : ISDMProcedure A Y T) {t : ℕ} (ht : t ≤ T) (m : M) :
    (transcriptLaw env alg m).map (historyPrefix ht) = transcriptKernelAux env alg t ht m := by
  rw [transcriptLaw_apply, transcriptKernel_def]
  exact transcriptKernelAux_map_historyPrefix env alg ht le_rfl m

/-- Congruence of `transcriptLaw` when observation kernels agree across all rounds, histories,
and actions at models `m₁` and `m₂`. -/
theorem transcriptLaw_eq_of_obsKernel_eq {M₁ M₂ A Y : Type*}
    [MeasurableSpace M₁] [MeasurableSpace M₂] [MeasurableSpace A] [MeasurableSpace Y] {T : ℕ}
    (env₁ : ISDMEnv M₁ A Y T) (env₂ : ISDMEnv M₂ A Y T) (alg : ISDMProcedure A Y T)
    (m₁ : M₁) (m₂ : M₂)
    (hobs : ∀ (t : Fin T) (h : History A Y t.1) (a : A),
      env₁.obsKernel t (m₁, (h, a)) = env₂.obsKernel t (m₂, (h, a))) :
    transcriptLaw env₁ alg m₁ = transcriptLaw env₂ alg m₂ := by
  rw [transcriptLaw_apply, transcriptLaw_apply, transcriptKernel_def, transcriptKernel_def]
  exact transcriptKernelAux_eq_of_obsKernel_eq env₁ env₂ alg m₁ m₂ hobs T le_rfl

/-- Bayesian joint distribution `ℙ_{μ, alg} = μ ⊗ₘ transcriptKernel env alg` on
`M × Transcript A Y T`. -/
noncomputable def bayesianJointLaw {M A Y : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] {T : ℕ} (μ : Measure M) (env : ISDMEnv M A Y T)
    (alg : ISDMProcedure A Y T) : Measure (M × Transcript A Y T) :=
  μ ⊗ₘ transcriptKernel env alg

/-- Definitional equality for `bayesianJointLaw`. -/
theorem bayesianJointLaw_def {M A Y : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] {T : ℕ} (μ : Measure M) (env : ISDMEnv M A Y T)
    (alg : ISDMProcedure A Y T) :
    bayesianJointLaw μ env alg = μ ⊗ₘ transcriptKernel env alg := by rfl

@[simp, grind =] theorem bayesianJointLaw_apply {M A Y : Type*} [MeasurableSpace M]
    [MeasurableSpace A] [MeasurableSpace Y] {T : ℕ} (μ : Measure M) [SFinite μ]
    (env : ISDMEnv M A Y T) (alg : ISDMProcedure A Y T) {s : Set (M × Transcript A Y T)}
    (hs : MeasurableSet s) :
    bayesianJointLaw μ env alg s = ∫⁻ m, transcriptLaw env alg m (Prod.mk m ⁻¹' s) ∂μ := by
  rw [bayesianJointLaw_def, Measure.compProd_apply hs]; rfl

/-- Under a probability prior `μ`, `bayesianJointLaw μ env alg` is a probability measure. -/
instance isProbabilityMeasure_bayesianJointLaw {M A Y : Type*} [MeasurableSpace M]
    [MeasurableSpace A] [MeasurableSpace Y] {T : ℕ} (μ : Measure M) [IsProbabilityMeasure μ]
    (env : ISDMEnv M A Y T) (alg : ISDMProcedure A Y T) :
    IsProbabilityMeasure (bayesianJointLaw μ env alg) := by
  rw [bayesianJointLaw_def]; infer_instance

/-- First marginal of `bayesianJointLaw μ env alg` is `μ`. -/
theorem bayesianJointLaw_fst {M A Y : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] {T : ℕ} (μ : Measure M) [SFinite μ] (env : ISDMEnv M A Y T)
    (alg : ISDMProcedure A Y T) :
    (bayesianJointLaw μ env alg).fst = μ := by
  rw [bayesianJointLaw_def]; exact Measure.fst_compProd μ (transcriptKernel env alg)

/-- Fixed-prior extended `EReal`-valued Bayesian CVaR of a loss `L : M × Transcript A Y T → ℝ`. -/
noncomputable def bayesianCVaR {M A Y : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] {T : ℕ} (μ : Measure M) (env : ISDMEnv M A Y T)
    (alg : ISDMProcedure A Y T) (α : ℝ) (L : M × Transcript A Y T → ℝ) : EReal :=
  cvarEReal (bayesianJointLaw μ env alg) α L

/-- Unapplied definitional equality for `bayesianCVaR`. -/
theorem bayesianCVaR_def {M A Y : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] {T : ℕ} (μ : Measure M) (env : ISDMEnv M A Y T)
    (alg : ISDMProcedure A Y T) (α : ℝ) :
    bayesianCVaR μ env alg α = fun L ↦ cvarEReal (bayesianJointLaw μ env alg) α L := by rfl

@[simp, grind =] theorem bayesianCVaR_apply {M A Y : Type*} [MeasurableSpace M]
    [MeasurableSpace A] [MeasurableSpace Y] {T : ℕ} (μ : Measure M) (env : ISDMEnv M A Y T)
    (alg : ISDMProcedure A Y T) (α : ℝ) (L : M × Transcript A Y T → ℝ) :
    bayesianCVaR μ env alg α L = cvarEReal (bayesianJointLaw μ env alg) α L := by rfl

/-- Fixed-prior real-valued Bayesian Expected Shortfall (`rvExpectedShortfall`) of a loss `L`. -/
noncomputable def bayesianCVaRReal {M A Y : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] {T : ℕ} (μ : Measure M) (env : ISDMEnv M A Y T)
    (alg : ISDMProcedure A Y T) (α : ℝ) (L : M × Transcript A Y T → ℝ) : ℝ :=
  ProbabilityTheory.rvExpectedShortfall (bayesianJointLaw μ env alg) α L

/-- Unapplied definitional equality for `bayesianCVaRReal`. -/
theorem bayesianCVaRReal_def {M A Y : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] {T : ℕ} (μ : Measure M) (env : ISDMEnv M A Y T)
    (alg : ISDMProcedure A Y T) (α : ℝ) :
    bayesianCVaRReal μ env alg α =
      fun L ↦ ProbabilityTheory.rvExpectedShortfall (bayesianJointLaw μ env alg) α L := by rfl

@[simp, grind =] theorem bayesianCVaRReal_apply {M A Y : Type*} [MeasurableSpace M]
    [MeasurableSpace A] [MeasurableSpace Y] {T : ℕ} (μ : Measure M) (env : ISDMEnv M A Y T)
    (alg : ISDMProcedure A Y T) (α : ℝ) (L : M × Transcript A Y T → ℝ) :
    bayesianCVaRReal μ env alg α L =
      ProbabilityTheory.rvExpectedShortfall (bayesianJointLaw μ env alg) α L := by rfl

/-- On integrable losses under `bayesianJointLaw μ env alg`, `bayesianCVaR` equals
`(bayesianCVaRReal μ env alg α L : EReal)`. -/
theorem bayesianCVaR_eq_coe_bayesianCVaRReal {M A Y : Type*} [MeasurableSpace M]
    [MeasurableSpace A] [MeasurableSpace Y] {T : ℕ} {μ : Measure M} [IsProbabilityMeasure μ]
    {env : ISDMEnv M A Y T} {alg : ISDMProcedure A Y T} {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {L : M × Transcript A Y T → ℝ} (hL : Integrable L (bayesianJointLaw μ env alg)) :
    bayesianCVaR μ env alg α L = (bayesianCVaRReal μ env alg α L : EReal) := by
  rw [bayesianCVaR_apply, bayesianCVaRReal_apply]
  exact cvarEReal_eq_coe_rvExpectedShortfall hα hL

/-- Optimal fixed-prior Bayesian CVaR `⨅ alg : ISDMProcedure A Y T, bayesianCVaR μ env alg α L`. -/
noncomputable def optimalBayesianCVaR {M A Y : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] {T : ℕ} (μ : Measure M) (env : ISDMEnv M A Y T) (α : ℝ)
    (L : M × Transcript A Y T → ℝ) : EReal :=
  ⨅ alg : ISDMProcedure A Y T, bayesianCVaR μ env alg α L

/-- Unapplied definitional equality for `optimalBayesianCVaR`. -/
theorem optimalBayesianCVaR_def {M A Y : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] {T : ℕ} (μ : Measure M) (env : ISDMEnv M A Y T) (α : ℝ) :
    optimalBayesianCVaR μ env α =
      fun L ↦ ⨅ alg : ISDMProcedure A Y T, bayesianCVaR μ env alg α L := by rfl

@[simp, grind =] theorem optimalBayesianCVaR_apply {M A Y : Type*} [MeasurableSpace M]
    [MeasurableSpace A] [MeasurableSpace Y] {T : ℕ} (μ : Measure M) (env : ISDMEnv M A Y T)
    (α : ℝ) (L : M × Transcript A Y T → ℝ) :
    optimalBayesianCVaR μ env α L =
      ⨅ alg : ISDMProcedure A Y T, bayesianCVaR μ env alg α L := by rfl

/-- Monotonicity of `optimalBayesianCVaR` under pointwise loss domination `L₁ ≤ L₂`. -/
theorem optimalBayesianCVaR_mono {M A Y : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] {T : ℕ} {μ : Measure M} {env : ISDMEnv M A Y T} {α : ℝ}
    {L₁ L₂ : M × Transcript A Y T → ℝ} (h : L₁ ≤ L₂) :
    optimalBayesianCVaR μ env α L₁ ≤ optimalBayesianCVaR μ env α L₂ := by
  rw [optimalBayesianCVaR_apply, optimalBayesianCVaR_apply]
  exact iInf_mono fun alg ↦ cvarEReal_mono h

/-- Lower-bounding `bayesianCVaR μ env alg α L` uniformly across all procedures `alg` lower-bounds
`optimalBayesianCVaR μ env α L`. -/
theorem le_optimalBayesianCVaR {M A Y : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace Y] {T : ℕ} {μ : Measure M} {env : ISDMEnv M A Y T} {α : ℝ}
    {L : M × Transcript A Y T → ℝ} {b : EReal}
    (hb : ∀ alg : ISDMProcedure A Y T, b ≤ bayesianCVaR μ env alg α L) :
    b ≤ optimalBayesianCVaR μ env α L := by
  rw [optimalBayesianCVaR_apply]; exact le_iInf hb

/-! ### 3. Canonical Statistical Models, Priors, and Loss Functions -/

private lemma integrable_dirac_real {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (a : α) (g : α → ℝ) : Integrable g (Measure.dirac a) :=
  (integrable_const (g a)).congr (ae_eq_dirac g).symm

private lemma finset_sum_measure_apply {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (ν : ι → Measure α) (A : Set α) : (∑ i ∈ s, ν i) A = ∑ i ∈ s, ν i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private lemma lintegral_finset_sum_measure_aux {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (ν : ι → Measure α) (g : α → ℝ≥0∞) :
    ∫⁻ x, g x ∂(∑ i ∈ s, ν i) = ∑ i ∈ s, ∫⁻ x, g x ∂(ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, lintegral_add_measure, ih, Finset.sum_insert ha]

private lemma integrable_finset_sum_measure_aux {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    {ν : ι → Measure α} {g : α → ℝ} (h : ∀ i ∈ s, Integrable g (ν i)) :
    Integrable g (∑ i ∈ s, ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact integrable_zero_measure
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact integrable_add_measure.mpr ⟨h a (Finset.mem_insert_self a s),
      ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)⟩

private lemma integral_finset_sum_measure_aux {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    {ν : ι → Measure α} {g : α → ℝ} (h : ∀ i ∈ s, Integrable g (ν i)) :
    ∫ x, g x ∂(∑ i ∈ s, ν i) = ∑ i ∈ s, ∫ x, g x ∂(ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, Integrable g (ν i) := fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha,
      integral_add_measure (h a (Finset.mem_insert_self a s))
        (integrable_finset_sum_measure_aux s hs),
      ih hs, Finset.sum_insert ha]

/-- Symmetric two-point prior `(1 / 2) • δ_{-Δ} + (1 / 2) • δ_{Δ}` on `ℝ`. -/
noncomputable def twoPointPrior (Δ : ℝ) : Measure ℝ :=
  (2⁻¹ : ℝ≥0) • Measure.dirac (-Δ) + (2⁻¹ : ℝ≥0) • Measure.dirac Δ

/-- Definitional equality for `twoPointPrior`. -/
theorem twoPointPrior_def (Δ : ℝ) :
    twoPointPrior Δ = (2⁻¹ : ℝ≥0) • Measure.dirac (-Δ) + (2⁻¹ : ℝ≥0) • Measure.dirac Δ := by rfl

@[simp, grind =]
theorem twoPointPrior_apply (Δ : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    twoPointPrior Δ s =
      ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * s.indicator 1 (-Δ) + ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * s.indicator 1 Δ := by
  rw [twoPointPrior_def, add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ hs,
    Measure.dirac_apply' _ hs, ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul]

/-- `twoPointPrior Δ` is a probability measure for every `Δ : ℝ`. -/
instance isProbabilityMeasure_twoPointPrior (Δ : ℝ) :
    IsProbabilityMeasure (twoPointPrior Δ) where
  measure_univ := by
    rw [twoPointPrior_apply Δ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, Pi.one_apply,
      mul_one, ← ENNReal.coe_add]
    norm_num

/-- Lebesgue integral against `twoPointPrior Δ`. -/
theorem lintegral_twoPointPrior (Δ : ℝ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ θ, g θ ∂(twoPointPrior Δ) =
      ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * g (-Δ) + ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * g Δ := by
  have hsmul (a : ℝ) : ((2⁻¹ : ℝ≥0) • Measure.dirac a) =
      ((2⁻¹ : ℝ≥0) : ℝ≥0∞) • Measure.dirac a := rfl
  rw [twoPointPrior_def, lintegral_add_measure, hsmul (-Δ), hsmul Δ, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac, lintegral_dirac, smul_eq_mul, smul_eq_mul]

/-- Every real-valued function on `ℝ` is Bochner integrable under `twoPointPrior Δ`. -/
theorem integrable_twoPointPrior (Δ : ℝ) (g : ℝ → ℝ) :
    Integrable g (twoPointPrior Δ) := by
  rw [twoPointPrior_def]
  exact integrable_add_measure.mpr
    ⟨(integrable_dirac_real (-Δ) g).smul_measure ENNReal.coe_ne_top,
      (integrable_dirac_real Δ g).smul_measure ENNReal.coe_ne_top⟩

/-- Bochner integral formula `(g (-Δ) + g Δ) / 2` under `twoPointPrior Δ`. -/
theorem integral_twoPointPrior (Δ : ℝ) (g : ℝ → ℝ) :
    ∫ θ, g θ ∂(twoPointPrior Δ) = (g (-Δ) + g Δ) / 2 := by
  have h1 : Integrable g ((2⁻¹ : ℝ≥0) • Measure.dirac (-Δ)) :=
    (integrable_dirac_real (-Δ) g).smul_measure ENNReal.coe_ne_top
  have h2 : Integrable g ((2⁻¹ : ℝ≥0) • Measure.dirac Δ) :=
    (integrable_dirac_real Δ g).smul_measure ENNReal.coe_ne_top
  rw [twoPointPrior_def, integral_add_measure h1 h2, integral_smul_nnreal_measure,
    integral_smul_nnreal_measure, integral_dirac, integral_dirac, NNReal.smul_def,
    NNReal.smul_def, NNReal.coe_inv, NNReal.coe_ofNat, smul_eq_mul, smul_eq_mul]
  ring

/-- Squared-error estimation loss `(z - θ) ^ 2`. -/
def sqErrorLoss (θ z : ℝ) : ℝ := (z - θ) ^ 2

/-- Unapplied definitional equality for `sqErrorLoss`. -/
theorem sqErrorLoss_def : sqErrorLoss = fun θ z ↦ (z - θ) ^ 2 := by rfl

@[simp, grind =]
theorem sqErrorLoss_apply (θ z : ℝ) : sqErrorLoss θ z = (z - θ) ^ 2 := by rfl

/-- Nonnegativity of `sqErrorLoss`. -/
theorem sqErrorLoss_nonneg (θ z : ℝ) : 0 ≤ sqErrorLoss θ z := by
  rw [sqErrorLoss_apply]
  exact sq_nonneg _

/-- Joint measurability of `Function.uncurry sqErrorLoss`. -/
theorem measurable_sqErrorLoss : Measurable (Function.uncurry sqErrorLoss) := by
  have h : Function.uncurry sqErrorLoss = fun p : ℝ × ℝ ↦ (p.2 - p.1) ^ 2 := by
    funext p
    rfl
  rw [h]
  fun_prop

/-- Clipped squared-error proxy loss `min ((z - θ) ^ 2) (Δ ^ 2)`. -/
def clippedSqLoss (Δ θ z : ℝ) : ℝ := min ((z - θ) ^ 2) (Δ ^ 2)

/-- Unapplied definitional equality for `clippedSqLoss`. -/
theorem clippedSqLoss_def (Δ : ℝ) :
    clippedSqLoss Δ = fun θ z ↦ min ((z - θ) ^ 2) (Δ ^ 2) := by rfl

@[simp, grind =]
theorem clippedSqLoss_apply (Δ θ z : ℝ) :
    clippedSqLoss Δ θ z = min ((z - θ) ^ 2) (Δ ^ 2) := by rfl

/-- Joint measurability of `Function.uncurry (clippedSqLoss Δ)`. -/
theorem measurable_clippedSqLoss (Δ : ℝ) :
    Measurable (Function.uncurry (clippedSqLoss Δ)) := by
  have h : Function.uncurry (clippedSqLoss Δ) =
      fun p : ℝ × ℝ ↦ min ((p.2 - p.1) ^ 2) (Δ ^ 2) := by
    funext p
    rfl
  rw [h]
  fun_prop

/-- `clippedSqLoss Δ θ z` is nonnegative. -/
theorem clippedSqLoss_nonneg (Δ θ z : ℝ) : 0 ≤ clippedSqLoss Δ θ z := by
  rw [clippedSqLoss_apply]
  exact le_min (sq_nonneg _) (sq_nonneg _)

/-- `clippedSqLoss Δ θ z` is bounded above by `Δ ^ 2`. -/
theorem clippedSqLoss_le_sq (Δ θ z : ℝ) : clippedSqLoss Δ θ z ≤ Δ ^ 2 := by
  rw [clippedSqLoss_apply]
  exact min_le_right _ _

/-- `clippedSqLoss Δ θ z` is bounded above by `sqErrorLoss θ z`. -/
theorem clippedSqLoss_le_sqErrorLoss (Δ θ z : ℝ) :
    clippedSqLoss Δ θ z ≤ sqErrorLoss θ z := by
  rw [clippedSqLoss_apply, sqErrorLoss_apply]
  exact min_le_left _ _

/-- For every `Δ, z : ℝ`, the maximum of `clippedSqLoss` across `±Δ` equals `Δ ^ 2`. -/
theorem max_clippedSqLoss_eq_sq (Δ z : ℝ) :
    max (clippedSqLoss Δ Δ z) (clippedSqLoss Δ (-Δ) z) = Δ ^ 2 := by
  refine le_antisymm (max_le (clippedSqLoss_le_sq Δ Δ z) (clippedSqLoss_le_sq Δ (-Δ) z)) ?_
  have hsum : 2 * Δ ^ 2 ≤ (z - Δ) ^ 2 + (z - -Δ) ^ 2 := by nlinarith [sq_nonneg z]
  by_cases h1 : Δ ^ 2 ≤ (z - Δ) ^ 2
  · exact le_max_of_le_left (by rw [clippedSqLoss_apply, min_eq_right h1])
  · have h2 : Δ ^ 2 ≤ (z - -Δ) ^ 2 := by linarith
    exact le_max_of_le_right (by rw [clippedSqLoss_apply, min_eq_right h2])

/-- Two-point separation inequality `Δ ^ 2 ≤ clippedSqLoss Δ Δ z + clippedSqLoss Δ (-Δ) z`. -/
theorem sq_le_clippedSqLoss_add (Δ z : ℝ) :
    Δ ^ 2 ≤ clippedSqLoss Δ Δ z + clippedSqLoss Δ (-Δ) z := by
  rw [← max_clippedSqLoss_eq_sq Δ z]
  exact max_le
    (le_add_of_nonneg_right (clippedSqLoss_nonneg Δ (-Δ) z))
    (le_add_of_nonneg_left (clippedSqLoss_nonneg Δ Δ z))

/-- Excess-loss separation across `±Δ`: for any threshold `s : ℝ`,
`max (Δ ^ 2 - s) 0 ≤ max (clippedSqLoss Δ Δ z - s) 0 + max (clippedSqLoss Δ (-Δ) z - s) 0`. -/
theorem posPart_sub_le_posPart_clippedSqLoss_add (Δ z s : ℝ) :
    max (Δ ^ 2 - s) 0 ≤
      max (clippedSqLoss Δ Δ z - s) 0 + max (clippedSqLoss Δ (-Δ) z - s) 0 := by
  have hmax := max_clippedSqLoss_eq_sq Δ z
  rcases max_choice (clippedSqLoss Δ Δ z) (clippedSqLoss Δ (-Δ) z) with h | h
  · rw [← hmax, h]
    exact le_add_of_nonneg_right (le_max_right _ _)
  · rw [← hmax, h]
    exact le_add_of_nonneg_left (le_max_right _ _)

/-- Linear threshold form of excess-loss separation across `±Δ`:
`Δ ^ 2 - s ≤ max (clippedSqLoss Δ Δ z - s) 0 + max (clippedSqLoss Δ (-Δ) z - s) 0`. -/
theorem sub_le_posPart_clippedSqLoss_add (Δ z s : ℝ) :
    Δ ^ 2 - s ≤
      max (clippedSqLoss Δ Δ z - s) 0 + max (clippedSqLoss Δ (-Δ) z - s) 0 :=
  (le_max_left _ _).trans (posPart_sub_le_posPart_clippedSqLoss_add Δ z s)

/-- Measurability of the Gaussian location family `θ ↦ gaussianReal θ v` into the Giry monad. -/
theorem measurable_gaussianReal_mean (v : ℝ≥0) :
    Measurable (fun θ : ℝ ↦ ProbabilityTheory.gaussianReal θ v) :=
  Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    have h (θ : ℝ) : ProbabilityTheory.gaussianReal θ v s =
        ∫⁻ x, s.indicator 1 (x + θ) ∂ProbabilityTheory.gaussianReal 0 v := by
      have hid : ProbabilityTheory.HasLaw id (ProbabilityTheory.gaussianReal 0 v)
          (ProbabilityTheory.gaussianReal 0 v) :=
        ⟨measurable_id.aemeasurable, Measure.map_id⟩
      have hlaw := (ProbabilityTheory.gaussianReal_add_const hid θ).map_eq
      rw [zero_add] at hlaw
      rw [← hlaw, Measure.map_apply (by fun_prop) hs,
        ← lintegral_indicator_one (hs.preimage (by fun_prop))]
      rfl
    simp_rw [h]
    exact Measurable.lintegral_prod_left' ((measurable_const.indicator hs).comp measurable_add)

/-- Markov observation kernel `θ ↦ gaussianReal θ ⟨σ ^ 2, sq_nonneg σ⟩` on `ℝ`. -/
noncomputable def gaussianMeanObsKernel (σ : ℝ) : Kernel ℝ ℝ :=
  ⟨fun θ ↦ ProbabilityTheory.gaussianReal θ ⟨σ ^ 2, sq_nonneg σ⟩,
    measurable_gaussianReal_mean ⟨σ ^ 2, sq_nonneg σ⟩⟩

/-- Definitional equality for `gaussianMeanObsKernel`. -/
theorem gaussianMeanObsKernel_def (σ : ℝ) :
    gaussianMeanObsKernel σ =
      ⟨fun θ ↦ ProbabilityTheory.gaussianReal θ ⟨σ ^ 2, sq_nonneg σ⟩,
        measurable_gaussianReal_mean ⟨σ ^ 2, sq_nonneg σ⟩⟩ := by rfl

@[simp, grind =]
theorem gaussianMeanObsKernel_apply (σ θ : ℝ) :
    gaussianMeanObsKernel σ θ = ProbabilityTheory.gaussianReal θ ⟨σ ^ 2, sq_nonneg σ⟩ := by rfl

/-- `gaussianMeanObsKernel σ` is a Markov kernel for all `σ : ℝ`. -/
instance isMarkovKernel_gaussianMeanObsKernel (σ : ℝ) :
    IsMarkovKernel (gaussianMeanObsKernel σ) where
  isProbabilityMeasure θ := by
    rw [gaussianMeanObsKernel_apply]
    exact ProbabilityTheory.instIsProbabilityMeasureGaussianReal θ ⟨σ ^ 2, sq_nonneg σ⟩

/-- Passive `n`-sample Gaussian mean-estimation ISDM environment with observation law
`𝒩(θ, σ²)` at each round. -/
noncomputable def gaussianMeanEnv (σ : ℝ) (n : ℕ) : ISDMEnv ℝ Unit ℝ n where
  obsKernel _ := (gaussianMeanObsKernel σ).comap Prod.fst measurable_fst

/-- Definitional equality for `gaussianMeanEnv`. -/
theorem gaussianMeanEnv_def (σ : ℝ) (n : ℕ) :
    gaussianMeanEnv σ n =
      ⟨fun _ ↦ (gaussianMeanObsKernel σ).comap Prod.fst measurable_fst,
        fun _ ↦ inferInstance⟩ := by rfl

@[simp, grind =]
theorem gaussianMeanEnv_obsKernel_apply (σ : ℝ) (n : ℕ) (i : Fin n)
    (p : ℝ × (History Unit ℝ i.1 × Unit)) :
    (gaussianMeanEnv σ n).obsKernel i p =
      ProbabilityTheory.gaussianReal p.1 ⟨σ ^ 2, sq_nonneg σ⟩ := by
  rw [gaussianMeanEnv_def, Kernel.comap_apply, gaussianMeanObsKernel_apply]

/-- Single-pull reward distribution in the `K`-armed Gaussian bandit with optimal arm `j` and
gap `g`: `𝒩(g, σ²)` when `a = j` and `𝒩(0, σ²)` otherwise. -/
noncomputable def gaussianBanditObs (K : ℕ) (g σ : ℝ) (j a : Fin K) : Measure ℝ :=
  if a = j then ProbabilityTheory.gaussianReal g ⟨σ ^ 2, sq_nonneg σ⟩
  else ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩

/-- Unapplied definitional equality for `gaussianBanditObs`. -/
theorem gaussianBanditObs_def (K : ℕ) (g σ : ℝ) :
    gaussianBanditObs K g σ = fun j a ↦
      if a = j then ProbabilityTheory.gaussianReal g ⟨σ ^ 2, sq_nonneg σ⟩
      else ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ := by rfl

@[simp, grind =]
theorem gaussianBanditObs_apply (K : ℕ) (g σ : ℝ) (j a : Fin K) :
    gaussianBanditObs K g σ j a =
      if a = j then ProbabilityTheory.gaussianReal g ⟨σ ^ 2, sq_nonneg σ⟩
      else ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ := by rfl

/-- `gaussianBanditObs K g σ j a` is a probability measure for all `j, a : Fin K`. -/
instance isProbabilityMeasure_gaussianBanditObs (K : ℕ) (g σ : ℝ) (j a : Fin K) :
    IsProbabilityMeasure (gaussianBanditObs K g σ j a) := by
  rw [gaussianBanditObs_apply]
  split_ifs <;> exact ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _

/-- At gap `g = 0`, every arm in `gaussianBanditObs K 0 σ` has law `𝒩(0, σ²)`. -/
theorem gaussianBanditObs_zero (K : ℕ) (σ : ℝ) (j a : Fin K) :
    gaussianBanditObs K 0 σ j a = ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ := by
  simp

/-- Markov reward kernel `(j, a) ↦ gaussianBanditObs K g σ j a` on `Fin K × Fin K`. -/
noncomputable def gaussianBanditObsKernel (K : ℕ) (g σ : ℝ) : Kernel (Fin K × Fin K) ℝ :=
  Kernel.ofFunOfCountable fun p ↦ gaussianBanditObs K g σ p.1 p.2

/-- Definitional equality for `gaussianBanditObsKernel`. -/
theorem gaussianBanditObsKernel_def (K : ℕ) (g σ : ℝ) :
    gaussianBanditObsKernel K g σ =
      Kernel.ofFunOfCountable fun p ↦ gaussianBanditObs K g σ p.1 p.2 := by rfl

@[simp, grind =]
theorem gaussianBanditObsKernel_apply (K : ℕ) (g σ : ℝ) (p : Fin K × Fin K) :
    gaussianBanditObsKernel K g σ p = gaussianBanditObs K g σ p.1 p.2 := by rfl

/-- `gaussianBanditObsKernel K g σ` is a Markov kernel. -/
instance isMarkovKernel_gaussianBanditObsKernel (K : ℕ) (g σ : ℝ) :
    IsMarkovKernel (gaussianBanditObsKernel K g σ) where
  isProbabilityMeasure p := by
    rw [gaussianBanditObsKernel_apply]
    infer_instance

/-- `T`-round `K`-armed Gaussian stochastic bandit environment with optimal-arm model `Fin K`. -/
noncomputable def gaussianBanditEnv (K : ℕ) (g σ : ℝ) (T : ℕ) :
    ISDMEnv (Fin K) (Fin K) ℝ T where
  obsKernel _ := (gaussianBanditObsKernel K g σ).comap
    (fun p ↦ (p.1, p.2.2)) (by fun_prop)

/-- Definitional equality for `gaussianBanditEnv`. -/
theorem gaussianBanditEnv_def (K : ℕ) (g σ : ℝ) (T : ℕ) :
    gaussianBanditEnv K g σ T =
      ⟨fun _ ↦ (gaussianBanditObsKernel K g σ).comap (fun p ↦ (p.1, p.2.2)) (by fun_prop),
        fun _ ↦ inferInstance⟩ := by rfl

@[simp, grind =]
theorem gaussianBanditEnv_obsKernel_apply (K : ℕ) (g σ : ℝ) (T : ℕ) (t : Fin T)
    (p : Fin K × (History (Fin K) ℝ t.1 × Fin K)) :
    (gaussianBanditEnv K g σ T).obsKernel t p = gaussianBanditObs K g σ p.1 p.2.2 := by
  rw [gaussianBanditEnv_def, Kernel.comap_apply, gaussianBanditObsKernel_apply]

/-- Null reference `K`-armed Gaussian bandit environment where every arm yields `𝒩(0, σ²)`. -/
noncomputable def gaussianNullBanditEnv (K : ℕ) (σ : ℝ) (T : ℕ) :
    ISDMEnv Unit (Fin K) ℝ T where
  obsKernel _ := (gaussianMeanObsKernel σ).comap (fun _ ↦ (0 : ℝ)) measurable_const

/-- Definitional equality for `gaussianNullBanditEnv`. -/
theorem gaussianNullBanditEnv_def (K : ℕ) (σ : ℝ) (T : ℕ) :
    gaussianNullBanditEnv K σ T =
      ⟨fun _ ↦ (gaussianMeanObsKernel σ).comap (fun _ ↦ (0 : ℝ)) measurable_const,
        fun _ ↦ inferInstance⟩ := by rfl

@[simp, grind =]
theorem gaussianNullBanditEnv_obsKernel_apply (K : ℕ) (σ : ℝ) (T : ℕ) (t : Fin T)
    (p : Unit × (History (Fin K) ℝ t.1 × Fin K)) :
    (gaussianNullBanditEnv K σ T).obsKernel t p =
      ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ := by
  rw [gaussianNullBanditEnv_def, Kernel.comap_apply, gaussianMeanObsKernel_apply]

/-- Null reference `T`-round transcript distribution induced by `alg` when all `K` arms have
reward distribution `𝒩(0, σ²)`. -/
noncomputable def gaussianNullTranscriptLaw {K T : ℕ} (σ : ℝ)
    (alg : ISDMProcedure (Fin K) ℝ T) : Measure (Transcript (Fin K) ℝ T) :=
  transcriptLaw (gaussianNullBanditEnv K σ T) alg ()

/-- Definitional equality for `gaussianNullTranscriptLaw`. -/
theorem gaussianNullTranscriptLaw_def {K T : ℕ} (σ : ℝ)
    (alg : ISDMProcedure (Fin K) ℝ T) :
    gaussianNullTranscriptLaw σ alg = transcriptLaw (gaussianNullBanditEnv K σ T) alg () := by rfl

/-- `gaussianNullTranscriptLaw σ alg` is a probability measure. -/
instance isProbabilityMeasure_gaussianNullTranscriptLaw {K T : ℕ} (σ : ℝ)
    (alg : ISDMProcedure (Fin K) ℝ T) :
    IsProbabilityMeasure (gaussianNullTranscriptLaw σ alg) := by
  rw [gaussianNullTranscriptLaw_def]
  infer_instance

/-- At gap `g = 0`, the transcript law of `gaussianBanditEnv K 0 σ T` under any model `j : Fin K`
coincides with `gaussianNullTranscriptLaw σ alg`. -/
theorem transcriptLaw_gaussianBanditEnv_zero {K T : ℕ} (σ : ℝ)
    (alg : ISDMProcedure (Fin K) ℝ T) (j : Fin K) :
    transcriptLaw (gaussianBanditEnv K 0 σ T) alg j = gaussianNullTranscriptLaw σ alg := by
  rw [gaussianNullTranscriptLaw_def]
  refine transcriptLaw_eq_of_obsKernel_eq _ _ alg j () fun t h a ↦ ?_
  simp

/-- Uniform prior `(1 / K) • ∑ j : Fin K, δ_j` over optimal arms `Fin K`. -/
noncomputable def uniformArmPrior (K : ℕ) : Measure (Fin K) :=
  ∑ j : Fin K, ((K : ℝ≥0)⁻¹) • Measure.dirac j

/-- Definitional equality for `uniformArmPrior`. -/
theorem uniformArmPrior_def (K : ℕ) :
    uniformArmPrior K = ∑ j : Fin K, ((K : ℝ≥0)⁻¹) • Measure.dirac j := by rfl

@[simp, grind =]
theorem uniformArmPrior_apply (K : ℕ) (s : Set (Fin K)) :
    uniformArmPrior K s =
      ∑ j : Fin K, (((K : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) * s.indicator 1 j := by
  rw [uniformArmPrior_def, finset_sum_measure_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_apply, Measure.dirac_apply' j (MeasurableSpace.measurableSet_top), ENNReal.smul_def,
    smul_eq_mul]

/-- For `K ≠ 0`, `uniformArmPrior K` is a probability measure on `Fin K`. -/
instance isProbabilityMeasure_uniformArmPrior (K : ℕ) [NeZero K] :
    IsProbabilityMeasure (uniformArmPrior K) where
  measure_univ := by
    have hK : (K : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
    rw [uniformArmPrior_apply, Finset.sum_congr rfl fun j _ ↦ by
      rw [Set.indicator_univ, Pi.one_apply, mul_one]]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.coe_natCast, ← ENNReal.coe_mul, mul_inv_cancel₀ hK, ENNReal.coe_one]

/-- Lebesgue integral formula against `uniformArmPrior K`. -/
theorem lintegral_uniformArmPrior (K : ℕ) (g : Fin K → ℝ≥0∞) :
    ∫⁻ j, g j ∂(uniformArmPrior K) =
      (((K : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) * ∑ j : Fin K, g j := by
  rw [uniformArmPrior_def, lintegral_finset_sum_measure_aux, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsmul : ((K : ℝ≥0)⁻¹ • Measure.dirac j) =
      (((K : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) • Measure.dirac j := rfl
  rw [hsmul, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

/-- Every function `Fin K → ℝ` is Bochner integrable under `uniformArmPrior K`. -/
theorem integrable_uniformArmPrior (K : ℕ) (g : Fin K → ℝ) :
    Integrable g (uniformArmPrior K) := by
  rw [uniformArmPrior_def]
  exact integrable_finset_sum_measure_aux Finset.univ fun j _ ↦
    (integrable_dirac_real j g).smul_measure ENNReal.coe_ne_top

/-- Bochner integral formula `(K : ℝ)⁻¹ * ∑ j : Fin K, g j` under `uniformArmPrior K`. -/
theorem integral_uniformArmPrior (K : ℕ) (g : Fin K → ℝ) :
    ∫ j, g j ∂(uniformArmPrior K) = (K : ℝ)⁻¹ * ∑ j : Fin K, g j := by
  rw [uniformArmPrior_def,
    integral_finset_sum_measure_aux (ν := fun j ↦ ((K : ℝ≥0)⁻¹) • Measure.dirac j)
      Finset.univ fun j _ ↦ (integrable_dirac_real j g).smul_measure ENNReal.coe_ne_top,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def, NNReal.coe_inv,
    NNReal.coe_natCast, smul_eq_mul]

/-- Number of pulls `N_j(T)` of arm `j : Fin K` along a `T`-round bandit transcript `h`. -/
def armPullCount {K T : ℕ} (j : Fin K) (h : Transcript (Fin K) ℝ T) : ℕ :=
  (Finset.univ.filter fun t : Fin T ↦ (h t).1 = j).card

/-- Unapplied definitional equality for `armPullCount`. -/
theorem armPullCount_def {K T : ℕ} (j : Fin K) :
    armPullCount (T := T) j = fun h ↦ (Finset.univ.filter fun t : Fin T ↦ (h t).1 = j).card := by
  rfl

@[simp, grind =]
theorem armPullCount_apply {K T : ℕ} (j : Fin K) (h : Transcript (Fin K) ℝ T) :
    armPullCount j h = (Finset.univ.filter fun t : Fin T ↦ (h t).1 = j).card := by rfl

/-- Each arm's pull count over `T` rounds is at most `T`. -/
theorem armPullCount_le {K T : ℕ} (j : Fin K) (h : Transcript (Fin K) ℝ T) :
    armPullCount j h ≤ T := by
  rw [armPullCount_apply]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin T)

/-- Pathwise conservation of pulls: `∑ j : Fin K, armPullCount j h = T`. -/
theorem sum_armPullCount {K T : ℕ} (h : Transcript (Fin K) ℝ T) :
    ∑ j : Fin K, armPullCount j h = T := by
  simp only [armPullCount_apply]
  have hcard := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin T))) (t := (Finset.univ : Finset (Fin K)))
    (f := fun t : Fin T ↦ (h t).1) (fun _ _ ↦ Finset.mem_univ _)
  rw [← hcard, Finset.card_univ, Fintype.card_fin]

/-- Measurability of `armPullCount j` on the `T`-round bandit transcript space. -/
theorem measurable_armPullCount {K T : ℕ} (j : Fin K) :
    Measurable (armPullCount (K := K) (T := T) j) := by
  have heq : armPullCount (K := K) (T := T) j =
      fun h : Transcript (Fin K) ℝ T ↦ ∑ t : Fin T, if (h t).1 = j then (1 : ℕ) else 0 := by
    funext h
    rw [armPullCount_apply, Finset.card_filter]
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun t _ ↦ ?_
  have hproj : Measurable fun h : Transcript (Fin K) ℝ T ↦ (h t).1 :=
    measurable_fst.comp (measurable_pi_apply t)
  exact Measurable.ite (hproj (MeasurableSet.singleton j)) measurable_const measurable_const

/-- Cumulative `T`-round pseudo-regret `g * (T - N_j(T))` under optimal arm `j = p.1`. -/
def pseudoRegret {K T : ℕ} (g : ℝ) (p : Fin K × Transcript (Fin K) ℝ T) : ℝ :=
  g * ((T : ℝ) - (armPullCount p.1 p.2 : ℝ))

/-- Unapplied definitional equality for `pseudoRegret`. -/
theorem pseudoRegret_def {K T : ℕ} (g : ℝ) :
    pseudoRegret (K := K) (T := T) g = fun p ↦ g * ((T : ℝ) - (armPullCount p.1 p.2 : ℝ)) := by rfl

@[simp, grind =]
theorem pseudoRegret_apply {K T : ℕ} (g : ℝ) (p : Fin K × Transcript (Fin K) ℝ T) :
    pseudoRegret g p = g * ((T : ℝ) - (armPullCount p.1 p.2 : ℝ)) := by rfl

/-- Joint measurability of `pseudoRegret g` on `Fin K × Transcript (Fin K) ℝ T`. -/
theorem measurable_pseudoRegret {K T : ℕ} (g : ℝ) :
    Measurable (pseudoRegret (K := K) (T := T) g) := by
  rw [pseudoRegret_def]
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_top
  have hpull : Measurable fun p : Fin K × Transcript (Fin K) ℝ T ↦
      (armPullCount p.1 p.2 : ℝ) := by
    have hsum : (fun p : Fin K × Transcript (Fin K) ℝ T ↦ (armPullCount p.1 p.2 : ℝ)) =
        fun p ↦ ∑ j : Fin K, if p.1 = j then (armPullCount j p.2 : ℝ) else 0 := by
      funext p; simp
    rw [hsum]
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    exact Measurable.ite (measurable_fst (MeasurableSet.singleton j))
      (hcast.comp ((measurable_armPullCount j).comp measurable_snd)) measurable_const
  fun_prop

/-- For `0 ≤ g`, `pseudoRegret g p` lies in `[0, T * g]`. -/
theorem pseudoRegret_bounds {K T : ℕ} {g : ℝ} (hg : 0 ≤ g)
    (p : Fin K × Transcript (Fin K) ℝ T) :
    0 ≤ pseudoRegret g p ∧ pseudoRegret g p ≤ (T : ℝ) * g := by
  rw [pseudoRegret_apply]
  have hle : (armPullCount p.1 p.2 : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr (armPullCount_le p.1 p.2)
  have hnn : 0 ≤ (armPullCount p.1 p.2 : ℝ) := Nat.cast_nonneg _
  exact ⟨mul_nonneg hg (sub_nonneg.mpr hle), by nlinarith⟩

/-- Pathwise average pseudo-regret across `Fin K` (`0 < K`):
`(K : ℝ)⁻¹ * ∑ j : Fin K, pseudoRegret g (j, h) = ((K : ℝ) - 1) / K * g * T`. -/
theorem avg_pseudoRegret_eq {K T : ℕ} (hK : 0 < K) (g : ℝ)
    (h : Transcript (Fin K) ℝ T) :
    (K : ℝ)⁻¹ * ∑ j : Fin K, pseudoRegret g (j, h) = ((K : ℝ) - 1) / K * g * T := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hsum : ∑ j : Fin K, pseudoRegret g (j, h) = g * (((K : ℝ) - 1) * (T : ℝ)) := by
    simp only [pseudoRegret_apply, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_sum, sum_armPullCount]
    ring
  rw [hsum]
  field_simp [hKne]

/-- Two-point Rademacher measure on `{1, -1} ⊆ [-1, 1]` with target mean `μ_mean`:
`((1 + μ_mean) / 2) • δ_1 + ((1 - μ_mean) / 2) • δ_{-1}`. -/
noncomputable def rademacherSignMeasure (μ_mean : ℝ) : Measure ℝ :=
  ENNReal.ofReal ((1 + μ_mean) / 2) • Measure.dirac (1 : ℝ) +
    ENNReal.ofReal ((1 - μ_mean) / 2) • Measure.dirac (-1 : ℝ)

/-- Definitional equality for `rademacherSignMeasure`. -/
theorem rademacherSignMeasure_def (μ_mean : ℝ) :
    rademacherSignMeasure μ_mean =
      ENNReal.ofReal ((1 + μ_mean) / 2) • Measure.dirac (1 : ℝ) +
        ENNReal.ofReal ((1 - μ_mean) / 2) • Measure.dirac (-1 : ℝ) := by rfl

@[simp, grind =]
theorem rademacherSignMeasure_apply (μ_mean : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    rademacherSignMeasure μ_mean s =
      ENNReal.ofReal ((1 + μ_mean) / 2) * s.indicator 1 1 +
        ENNReal.ofReal ((1 - μ_mean) / 2) * s.indicator 1 (-1) := by
  rw [rademacherSignMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs, smul_eq_mul, smul_eq_mul]

/-- For `μ_mean ∈ Set.Icc (-1) 1`, `rademacherSignMeasure μ_mean` is a probability measure. -/
theorem isProbabilityMeasure_rademacherSignMeasure {μ_mean : ℝ}
    (hμ : μ_mean ∈ Set.Icc (-1 : ℝ) 1) :
    IsProbabilityMeasure (rademacherSignMeasure μ_mean) where
  measure_univ := by
    have h1 : 0 ≤ (1 + μ_mean) / 2 := by linarith [hμ.1]
    have h2 : 0 ≤ (1 - μ_mean) / 2 := by linarith [hμ.2]
    rw [rademacherSignMeasure_apply μ_mean MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      Pi.one_apply, mul_one, mul_one, ← ENNReal.ofReal_add h1 h2]
    have hsum : (1 + μ_mean) / 2 + (1 - μ_mean) / 2 = 1 := by ring
    rw [hsum, ENNReal.ofReal_one]

/-- `rademacherSignMeasure μ_mean` assigns zero mass outside `Set.Icc (-1) 1`. -/
theorem rademacherSignMeasure_compl_Icc_eq_zero (μ_mean : ℝ) :
    rademacherSignMeasure μ_mean (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by
  rw [rademacherSignMeasure_apply μ_mean measurableSet_Icc.compl]
  simp

/-- Almost every draw from `rademacherSignMeasure μ_mean` belongs to `Set.Icc (-1) 1`. -/
theorem ae_mem_Icc_rademacherSignMeasure (μ_mean : ℝ) :
    ∀ᵐ x ∂rademacherSignMeasure μ_mean, x ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [ae_iff]
  exact rademacherSignMeasure_compl_Icc_eq_zero μ_mean

/-- Every function `ℝ → ℝ` is Bochner integrable under `rademacherSignMeasure μ_mean`. -/
theorem integrable_rademacherSignMeasure (μ_mean : ℝ) (g : ℝ → ℝ) :
    Integrable g (rademacherSignMeasure μ_mean) := by
  rw [rademacherSignMeasure_def]
  exact integrable_add_measure.mpr
    ⟨(integrable_dirac_real 1 g).smul_measure ENNReal.ofReal_ne_top,
      (integrable_dirac_real (-1) g).smul_measure ENNReal.ofReal_ne_top⟩

/-- Bochner integral against `rademacherSignMeasure μ_mean` for `μ_mean ∈ Set.Icc (-1) 1`. -/
theorem integral_rademacherSignMeasure {μ_mean : ℝ} (hμ : μ_mean ∈ Set.Icc (-1 : ℝ) 1)
    (g : ℝ → ℝ) :
    ∫ x, g x ∂rademacherSignMeasure μ_mean =
      (1 + μ_mean) / 2 * g 1 + (1 - μ_mean) / 2 * g (-1) := by
  have h1 : 0 ≤ (1 + μ_mean) / 2 := by linarith [hμ.1]
  have h2 : 0 ≤ (1 - μ_mean) / 2 := by linarith [hμ.2]
  have hi1 : Integrable g (ENNReal.ofReal ((1 + μ_mean) / 2) • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac_real 1 g).smul_measure ENNReal.ofReal_ne_top
  have hi2 : Integrable g (ENNReal.ofReal ((1 - μ_mean) / 2) • Measure.dirac (-1 : ℝ)) :=
    (integrable_dirac_real (-1) g).smul_measure ENNReal.ofReal_ne_top
  rw [rademacherSignMeasure_def, integral_add_measure hi1 hi2, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal h1,
    ENNReal.toReal_ofReal h2, smul_eq_mul, smul_eq_mul]

/-- The mean of `rademacherSignMeasure μ_mean` for `μ_mean ∈ Set.Icc (-1) 1` is `μ_mean`. -/
theorem integral_id_rademacherSignMeasure {μ_mean : ℝ} (hμ : μ_mean ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ x, x ∂rademacherSignMeasure μ_mean = μ_mean := by
  rw [integral_rademacherSignMeasure hμ (fun x ↦ x)]
  ring

/-- Measurability of the clamped Rademacher map `θ ↦ rademacherSignMeasure (max (-1) (min 1 θ))`. -/
theorem measurable_boundedMeanObs :
    Measurable fun θ : ℝ ↦ rademacherSignMeasure (max (-1) (min 1 θ)) :=
  Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    simp_rw [rademacherSignMeasure_apply _ hs]
    fun_prop

/-- Clamped two-point Rademacher Markov observation kernel `θ ↦ rademacherSignMeasure (clamp θ)`,
matching `P_{±, Δ}` for all `θ ∈ Set.Icc (-1) 1` and forming a probability measure for all `θ`. -/
noncomputable def boundedMeanObsKernel : Kernel ℝ ℝ :=
  ⟨fun θ ↦ rademacherSignMeasure (max (-1) (min 1 θ)), measurable_boundedMeanObs⟩

/-- Definitional equality for `boundedMeanObsKernel`. -/
theorem boundedMeanObsKernel_def :
    boundedMeanObsKernel =
      ⟨fun θ ↦ rademacherSignMeasure (max (-1) (min 1 θ)), measurable_boundedMeanObs⟩ := by rfl

@[simp, grind =]
theorem boundedMeanObsKernel_apply (θ : ℝ) :
    boundedMeanObsKernel θ = rademacherSignMeasure (max (-1) (min 1 θ)) := by rfl

/-- On `θ ∈ Set.Icc (-1) 1`, `boundedMeanObsKernel θ` equals `rademacherSignMeasure θ`. -/
theorem boundedMeanObsKernel_apply_of_mem_Icc {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    boundedMeanObsKernel θ = rademacherSignMeasure θ := by
  rw [boundedMeanObsKernel_apply, min_eq_right hθ.2, max_eq_right hθ.1]

/-- `boundedMeanObsKernel` is a Markov kernel on `ℝ`. -/
instance isMarkovKernel_boundedMeanObsKernel : IsMarkovKernel boundedMeanObsKernel where
  isProbabilityMeasure θ := by
    rw [boundedMeanObsKernel_apply]
    exact isProbabilityMeasure_rademacherSignMeasure
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- Passive `n`-sample bounded Rademacher mean-estimation ISDM environment. -/
noncomputable def boundedMeanEnv (n : ℕ) : ISDMEnv ℝ Unit ℝ n where
  obsKernel _ := boundedMeanObsKernel.comap Prod.fst measurable_fst

/-- Definitional equality for `boundedMeanEnv`. -/
theorem boundedMeanEnv_def (n : ℕ) :
    boundedMeanEnv n =
      ⟨fun _ ↦ boundedMeanObsKernel.comap Prod.fst measurable_fst, fun _ ↦ inferInstance⟩ := by rfl

@[simp, grind =]
theorem boundedMeanEnv_obsKernel_apply (n : ℕ) (i : Fin n)
    (p : ℝ × (History Unit ℝ i.1 × Unit)) :
    (boundedMeanEnv n).obsKernel i p = rademacherSignMeasure (max (-1) (min 1 p.1)) := by
  rw [boundedMeanEnv_def, Kernel.comap_apply, boundedMeanObsKernel_apply]

/-- For `θ ∈ Set.Icc (-1) 1`, round-`i` observations in `boundedMeanEnv n` have distribution
`rademacherSignMeasure θ`. -/
theorem boundedMeanEnv_obsKernel_apply_of_mem_Icc (n : ℕ) (i : Fin n)
    (p : ℝ × (History Unit ℝ i.1 × Unit)) (hθ : p.1 ∈ Set.Icc (-1 : ℝ) 1) :
    (boundedMeanEnv n).obsKernel i p = rademacherSignMeasure p.1 := by
  rw [boundedMeanEnv_obsKernel_apply, min_eq_right hθ.2, max_eq_right hθ.1]

end Papers.arxiv_2610_28153
