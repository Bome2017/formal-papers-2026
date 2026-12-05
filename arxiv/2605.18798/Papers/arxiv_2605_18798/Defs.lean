module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taiki Miyagawa, Akinori F. Ebihara,
   "Accurate Evaluation of Quickest Changepoint Detectors via Non-parametric Survival Analysis",
   arXiv:2605.18798 (v1), https://arxiv.org/abs/2605.18798. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import PaperLib.Statistics.Survival.Defs

/-!
# Quickest Changepoint Detection Population Metrics and Conventional Estimators

This module formalizes the foundational quickest changepoint detection (QCD) population quantities,
censoring times, survival functions, tail-integral expectation identities, conventional
length-truncated estimators (`LB-ARL` and `LB-ADD`), and the naive ARL baseline from Section 3 and
Section 5.1 of Miyagawa and Ebihara, *Accurate Evaluation of Quickest Changepoint Detectors via
Non-parametric Survival Analysis* (`arXiv:2605.18798v1`), proved under standard Lean axioms.

## Main declarations

- `detectionDelay`, `delayHorizon`, `arlCensoringTime`: post-change detection delay
  $\Delta\tau = \tau - \nu$, post-change sequence horizon $\Delta T = T - \nu$, and ARL censoring
  time $C^{\mathrm{ARL}} = \min\{\nu, T\}$.
- `preChangeCond`, `postChangeDelayCond`, `arlTrue`, `addTrue`: conditional laws and population
  infinite-horizon metrics $\mu_\infty = \mathbb{E}[\tau \mid \nu = \infty]$ and
  $M_\infty = \mathbb{E}[\Delta\tau \mid \Delta\tau \ge 0, \nu < \infty]$.
- `arlSurvival`, `addSurvival`, `integral_arlSurvival_eq_arlTrue`,
  `integral_addSurvival_eq_addTrue`: survival functions $S^{\mathrm{ARL}}$ and $S^{\mathrm{ADD}}$
  and their tail-integral expectation identities.
- `empiricalCondMean`, `lbArlSample`, `lbAddSample`, `lbArlTarget`, `lbAddTarget`: empirical and
  population Less-Biased ARL and ADD quantities under random sequence lengths.
- `naiveArlSample`, `naiveArlTarget`, `lbArl_filter_card_le_naiveArl_filter_card`,
  `exists_naiveArlTarget_ne_lbArlTarget_and_arlTrue`: Section 5.1 Naive ARL baseline, sample-set
  monotonicity, and explicit non-vanishing bias witness under independent $(\tau, \nu, T)$.

## Source correspondence

- `_main.tex` (Section 3, lines 394–476; Section 5.1, lines
  773–778; Appendix B.3–B.4, lines 1480–1487 and 1679–1685), `arXiv:2605.18798v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_18798

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### Section 3: Population QCD Quantities, Censoring Times, and Survival Functions -/

/-- Detection delay $\Delta\tau(\omega) = \tau(\omega) - \nu(\omega)$ when the changepoint
$\nu(\omega) < \infty$ is finite, and `0` on pre-change streams where $\nu(\omega) = \infty$. -/
def detectionDelay {Ω : Type*} (τ : Ω → ℝ) (ν : Ω → WithTop ℝ) (ω : Ω) : ℝ :=
  match ν ω with
  | ⊤ => 0
  | (v : ℝ) => τ ω - v

/-- Definitional expansion of `detectionDelay`. -/
theorem detectionDelay_def {Ω : Type*} (τ : Ω → ℝ) (ν : Ω → WithTop ℝ) (ω : Ω) :
    detectionDelay τ ν ω =
      match ν ω with
      | ⊤ => 0
      | (v : ℝ) => τ ω - v := by
  rfl

/-- Conditional expression for `detectionDelay` in terms of `WithTop.untopD`. -/
theorem detectionDelay_eq_ite {Ω : Type*} (τ : Ω → ℝ) (ν : Ω → WithTop ℝ) (ω : Ω) :
    detectionDelay τ ν ω = if ν ω = ⊤ then 0 else τ ω - (ν ω).untopD 0 := by
  rw [detectionDelay_def]
  cases h : ν ω with
  | top => simp
  | coe v => simp

/-- On a pre-change stream (`ν ω = ⊤`), `detectionDelay` evaluates to `0`. -/
@[simp]
theorem detectionDelay_of_eq_top {Ω : Type*} {τ : Ω → ℝ} {ν : Ω → WithTop ℝ} {ω : Ω}
    (h : ν ω = ⊤) : detectionDelay τ ν ω = 0 := by
  simp [detectionDelay_def, h]

/-- At a finite changepoint `ν ω = (v : ℝ)`, `detectionDelay` equals `τ ω - v`. -/
@[simp]
theorem detectionDelay_of_eq_coe {Ω : Type*} {τ : Ω → ℝ} {ν : Ω → WithTop ℝ} {ω : Ω} {v : ℝ}
    (h : ν ω = (v : WithTop ℝ)) : detectionDelay τ ν ω = τ ω - v := by
  simp [detectionDelay_def, h]

/-- Evaluation of `detectionDelay` when `ν` is identically `⊤`. -/
@[grind =]
theorem detectionDelay_top {Ω : Type*} (τ : Ω → ℝ) (ω : Ω) :
    detectionDelay τ (fun _ ↦ ⊤) ω = 0 := by
  rfl

/-- Evaluation of `detectionDelay` when `ν` is given by a finite real-valued changepoint. -/
theorem detectionDelay_coe {Ω : Type*} (τ v : Ω → ℝ) (ω : Ω) :
    detectionDelay τ (fun ω' ↦ (v ω' : WithTop ℝ)) ω = τ ω - v ω := by
  rfl

/-- For `ν ω < ⊤`, `detectionDelay` equals `τ ω - (ν ω).untopD 0`. -/
theorem detectionDelay_of_lt_top {Ω : Type*} {τ : Ω → ℝ} {ν : Ω → WithTop ℝ} {ω : Ω}
    (h : ν ω < ⊤) : detectionDelay τ ν ω = τ ω - (ν ω).untopD 0 := by
  rw [detectionDelay_eq_ite, ite_eq_right_iff.mpr (fun htop ↦ absurd htop h.ne)]

/-- Measurability of `detectionDelay` for measurable `τ` and `ν`. -/
theorem measurable_detectionDelay {Ω : Type*} [MeasurableSpace Ω] {τ : Ω → ℝ}
    {ν : Ω → WithTop ℝ} (hτ : Measurable τ) (hν : Measurable ν) :
    Measurable (detectionDelay τ ν) := by
  have h_eq : detectionDelay τ ν = fun ω ↦ if ν ω = ⊤ then 0 else τ ω - (ν ω).untopD 0 := by
    ext ω; exact detectionDelay_eq_ite τ ν ω
  rw [h_eq]
  exact Measurable.ite (hν (measurableSet_singleton ⊤)) measurable_const (hτ.sub (hν.untopD 0))

/-- Almost-everywhere measurability of `detectionDelay`. -/
theorem aemeasurable_detectionDelay {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {τ : Ω → ℝ}
    {ν : Ω → WithTop ℝ} (hτ : AEMeasurable τ μ) (hν : AEMeasurable ν μ) :
    AEMeasurable (detectionDelay τ ν) μ := by
  have h_eq : detectionDelay τ ν = fun ω ↦ if ν ω = ⊤ then 0 else τ ω - (ν ω).untopD 0 := by
    ext ω; exact detectionDelay_eq_ite τ ν ω
  rw [h_eq]
  have hfun :
      Measurable (fun p : ℝ × WithTop ℝ ↦ if p.2 = ⊤ then (0 : ℝ) else p.1 - p.2.untopD 0) :=
    Measurable.ite (measurable_snd (measurableSet_singleton ⊤)) measurable_const
      (measurable_fst.sub (measurable_snd.untopD 0))
  exact hfun.comp_aemeasurable (hτ.prodMk hν)

/-- Post-change horizon $\Delta T(\omega) = T(\omega) - \nu(\omega)$ when $\nu(\omega) < \infty$,
and `0` when $\nu(\omega) = \infty$. -/
def delayHorizon {Ω : Type*} (T : Ω → ℝ) (ν : Ω → WithTop ℝ) (ω : Ω) : ℝ :=
  match ν ω with
  | ⊤ => 0
  | (v : ℝ) => T ω - v

/-- Definitional expansion of `delayHorizon`. -/
theorem delayHorizon_def {Ω : Type*} (T : Ω → ℝ) (ν : Ω → WithTop ℝ) (ω : Ω) :
    delayHorizon T ν ω =
      match ν ω with
      | ⊤ => 0
      | (v : ℝ) => T ω - v := by
  rfl

/-- `delayHorizon` agrees with `detectionDelay` applied to the horizon `T`. -/
theorem delayHorizon_eq_detectionDelay {Ω : Type*} (T : Ω → ℝ) (ν : Ω → WithTop ℝ) :
    delayHorizon T ν = detectionDelay T ν := by
  rfl

/-- On `ν ω = ⊤`, `delayHorizon` evaluates to `0`. -/
@[simp]
theorem delayHorizon_of_eq_top {Ω : Type*} {T : Ω → ℝ} {ν : Ω → WithTop ℝ} {ω : Ω}
    (h : ν ω = ⊤) : delayHorizon T ν ω = 0 := by
  simp [delayHorizon_def, h]

/-- At a finite changepoint `ν ω = (v : ℝ)`, `delayHorizon` equals `T ω - v`. -/
@[simp]
theorem delayHorizon_of_eq_coe {Ω : Type*} {T : Ω → ℝ} {ν : Ω → WithTop ℝ} {ω : Ω} {v : ℝ}
    (h : ν ω = (v : WithTop ℝ)) : delayHorizon T ν ω = T ω - v := by
  simp [delayHorizon_def, h]

/-- Evaluation of `delayHorizon` when `ν` is identically `⊤`. -/
@[grind =]
theorem delayHorizon_top {Ω : Type*} (T : Ω → ℝ) (ω : Ω) :
    delayHorizon T (fun _ ↦ ⊤) ω = 0 := by
  rfl

/-- Evaluation of `delayHorizon` when `ν` is given by a finite real-valued changepoint. -/
theorem delayHorizon_coe {Ω : Type*} (T v : Ω → ℝ) (ω : Ω) :
    delayHorizon T (fun ω' ↦ (v ω' : WithTop ℝ)) ω = T ω - v ω := by
  rfl

/-- Measurability of `delayHorizon` for measurable `T` and `ν`. -/
theorem measurable_delayHorizon {Ω : Type*} [MeasurableSpace Ω] {T : Ω → ℝ}
    {ν : Ω → WithTop ℝ} (hT : Measurable T) (hν : Measurable ν) :
    Measurable (delayHorizon T ν) :=
  measurable_detectionDelay hT hν

/-- On `{ν ω < ⊤}`, `detectionDelay τ ν ω ≤ delayHorizon T ν ω` iff `τ ω ≤ T ω`. -/
theorem detectionDelay_le_delayHorizon_iff {Ω : Type*} {τ T : Ω → ℝ} {ν : Ω → WithTop ℝ} {ω : Ω}
    (h : ν ω < ⊤) : detectionDelay τ ν ω ≤ delayHorizon T ν ω ↔ τ ω ≤ T ω := by
  lift ν ω to ℝ using h.ne with v hv
  simp [← hv]

/-- On `{ν ω < ⊤}`, `0 ≤ detectionDelay τ ν ω` iff `ν ω ≤ (τ ω : WithTop ℝ)`. -/
theorem detectionDelay_nonneg_iff {Ω : Type*} {τ : Ω → ℝ} {ν : Ω → WithTop ℝ} {ω : Ω}
    (h : ν ω < ⊤) : 0 ≤ detectionDelay τ ν ω ↔ ν ω ≤ (τ ω : WithTop ℝ) := by
  lift ν ω to ℝ using h.ne with v hv
  simp [← hv, sub_nonneg]

/-- Right-censoring time $C^{\mathrm{ARL}} = \min\{\nu, T\}$ for ARL survival estimation. -/
def arlCensoringTime (ν : WithTop ℝ) (T : ℝ) : ℝ :=
  match ν with
  | ⊤ => T
  | (v : ℝ) => min v T

/-- Definitional expansion of `arlCensoringTime`. -/
theorem arlCensoringTime_def (ν : WithTop ℝ) (T : ℝ) :
    arlCensoringTime ν T =
      match ν with
      | ⊤ => T
      | (v : ℝ) => min v T := by
  rfl

/-- For a pre-change stream (`ν = ⊤`), the ARL censoring time is the sequence horizon `T`. -/
@[simp, grind =]
theorem arlCensoringTime_top (T : ℝ) : arlCensoringTime ⊤ T = T := by
  rfl

/-- For a finite changepoint `v`, the ARL censoring time is `min v T`. -/
@[simp]
theorem arlCensoringTime_coe (v T : ℝ) : arlCensoringTime (v : WithTop ℝ) T = min v T := by
  rfl

/-- Conditional expression for `arlCensoringTime` using `WithTop.untopD`. -/
theorem arlCensoringTime_eq_ite (ν : WithTop ℝ) (T : ℝ) :
    arlCensoringTime ν T = if ν = ⊤ then T else min (ν.untopD 0) T := by
  cases ν <;> simp [arlCensoringTime_def]

/-- Coercing `arlCensoringTime ν T` to `WithTop ℝ` recovers `min ν (T : WithTop ℝ)`. -/
@[simp, grind =]
theorem coe_arlCensoringTime_eq_min (ν : WithTop ℝ) (T : ℝ) :
    ((arlCensoringTime ν T : ℝ) : WithTop ℝ) = min ν (T : WithTop ℝ) := by
  cases ν with
  | top => simp
  | coe v => simp

/-- The ARL censoring time never exceeds the sequence length `T`. -/
theorem arlCensoringTime_le_right (ν : WithTop ℝ) (T : ℝ) : arlCensoringTime ν T ≤ T := by
  cases ν <;> simp

/-- Joint measurability of `arlCensoringTime` on `WithTop ℝ × ℝ`. -/
theorem measurable_arlCensoringTime :
    Measurable (fun p : WithTop ℝ × ℝ ↦ arlCensoringTime p.1 p.2) := by
  have h_eq : (fun p : WithTop ℝ × ℝ ↦ arlCensoringTime p.1 p.2) =
      fun p ↦ if p.1 = ⊤ then p.2 else min (p.1.untopD 0) p.2 := by
    ext p; exact arlCensoringTime_eq_ite p.1 p.2
  rw [h_eq]
  exact Measurable.ite (measurable_fst (measurableSet_singleton ⊤)) measurable_snd
    ((measurable_fst.untopD 0).min measurable_snd)

/-- Conditional probability measure $P(\cdot \mid \nu = \infty)$ on pre-change streams. -/
noncomputable def preChangeCond {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ν : Ω → WithTop ℝ) : Measure Ω :=
  P[| {ω | ν ω = ⊤}]

/-- Definitional expansion of `preChangeCond`. -/
theorem preChangeCond_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ν : Ω → WithTop ℝ) : preChangeCond P ν = P[| {ω | ν ω = ⊤}] := by
  rfl

/-- Measurability of the pre-change event `{ω | ν ω = ⊤}`. -/
theorem measurableSet_preChange {Ω : Type*} [MeasurableSpace Ω] {ν : Ω → WithTop ℝ}
    (hν : Measurable ν) : MeasurableSet {ω | ν ω = ⊤} :=
  hν (measurableSet_singleton ⊤)

/-- Conditional probability measure $P(\cdot \mid \nu < \infty, \Delta\tau \ge 0)$ on post-change
streams with valid non-negative detection delay. -/
noncomputable def postChangeDelayCond {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (τ : Ω → ℝ) (ν : Ω → WithTop ℝ) : Measure Ω :=
  P[| {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω}]

/-- Definitional expansion of `postChangeDelayCond`. -/
theorem postChangeDelayCond_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (τ : Ω → ℝ) (ν : Ω → WithTop ℝ) :
    postChangeDelayCond P τ ν = P[| {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω}] := by
  rfl

/-- Measurability of the valid post-change delay event
`{ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω}`. -/
theorem measurableSet_postChangeDelay {Ω : Type*} [MeasurableSpace Ω] {τ : Ω → ℝ}
    {ν : Ω → WithTop ℝ} (hτ : Measurable τ) (hν : Measurable ν) :
    MeasurableSet {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω} :=
  (hν measurableSet_Iio).inter (measurableSet_Ici.preimage (measurable_detectionDelay hτ hν))

/-- Under `postChangeDelayCond`, the detection delay is non-negative almost everywhere. -/
theorem ae_nonneg_detectionDelay_postChangeDelayCond {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {τ : Ω → ℝ} {ν : Ω → WithTop ℝ} (hτ : Measurable τ) (hν : Measurable ν) :
    ∀ᵐ ω ∂postChangeDelayCond P τ ν, 0 ≤ detectionDelay τ ν ω := by
  rw [postChangeDelayCond_def]
  exact ae_cond_of_forall_mem (measurableSet_postChangeDelay hτ hν) fun _ hω ↦ hω.2

/-- True average run length $\mu_\infty = \mathbb{E}[\tau \mid \nu = \infty]$ under infinite
sequence horizon. -/
noncomputable def arlTrue {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (τ : Ω → ℝ)
    (ν : Ω → WithTop ℝ) : ℝ :=
  ∫ ω, τ ω ∂preChangeCond P ν

/-- Definitional expansion of `arlTrue`. -/
theorem arlTrue_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (τ : Ω → ℝ)
    (ν : Ω → WithTop ℝ) : arlTrue P τ ν = ∫ ω, τ ω ∂preChangeCond P ν := by
  rfl

/-- True average detection delay $M_\infty = \mathbb{E}[\Delta\tau \mid \Delta\tau \ge 0,
\nu < \infty]$ under infinite sequence horizon. -/
noncomputable def addTrue {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (τ : Ω → ℝ)
    (ν : Ω → WithTop ℝ) : ℝ :=
  ∫ ω, detectionDelay τ ν ω ∂postChangeDelayCond P τ ν

/-- Definitional expansion of `addTrue`. -/
theorem addTrue_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (τ : Ω → ℝ)
    (ν : Ω → WithTop ℝ) :
    addTrue P τ ν = ∫ ω, detectionDelay τ ν ω ∂postChangeDelayCond P τ ν := by
  rfl

/-- Population survival function $S^{\mathrm{ARL}}(t) = P(\tau > t \mid \nu = \infty)$ of
pre-change detection points. -/
noncomputable def arlSurvival {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (τ : Ω → ℝ)
    (ν : Ω → WithTop ℝ) (t : ℝ) : ℝ :=
  ProbabilityTheory.survivalFun ((preChangeCond P ν).map τ) t

/-- Definitional expansion of `arlSurvival`. -/
theorem arlSurvival_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (τ : Ω → ℝ)
    (ν : Ω → WithTop ℝ) (t : ℝ) :
    arlSurvival P τ ν t = ProbabilityTheory.survivalFun ((preChangeCond P ν).map τ) t := by
  rfl

/-- Conditional tail-probability representation
$S^{\mathrm{ARL}}(t) = P(\tau > t \mid \nu = \infty)$. -/
theorem arlSurvival_eq_cond_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {τ : Ω → ℝ} {ν : Ω → WithTop ℝ} (hP : P {ω | ν ω = ⊤} ≠ 0)
    (hτ : AEMeasurable τ (preChangeCond P ν)) (t : ℝ) :
    arlSurvival P τ ν t = (preChangeCond P ν).real {ω | t < τ ω} := by
  have hprob : IsProbabilityMeasure (preChangeCond P ν) := by
    rw [preChangeCond_def]; exact cond_isProbabilityMeasure hP
  have hmap : IsProbabilityMeasure ((preChangeCond P ν).map τ) :=
    (Measure.isProbabilityMeasure_map_iff hτ).mpr hprob
  rw [arlSurvival_def, ProbabilityTheory.survivalFun_eq_measureReal_Ioi,
    measureReal_def, Measure.map_apply_of_aemeasurable hτ measurableSet_Ioi, ← measureReal_def]
  rfl

/-- Population survival function $S^{\mathrm{ADD}}(t) = P(\Delta\tau > t \mid \Delta\tau \ge 0,
\nu < \infty)$ of valid post-change detection delays. -/
noncomputable def addSurvival {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (τ : Ω → ℝ)
    (ν : Ω → WithTop ℝ) (t : ℝ) : ℝ :=
  ProbabilityTheory.survivalFun ((postChangeDelayCond P τ ν).map (detectionDelay τ ν)) t

/-- Definitional expansion of `addSurvival`. -/
theorem addSurvival_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (τ : Ω → ℝ)
    (ν : Ω → WithTop ℝ) (t : ℝ) :
    addSurvival P τ ν t =
      ProbabilityTheory.survivalFun ((postChangeDelayCond P τ ν).map (detectionDelay τ ν)) t := by
  rfl

/-- Conditional tail-probability representation
$S^{\mathrm{ADD}}(t) = P(\Delta\tau > t \mid \Delta\tau \ge 0, \nu < \infty)$. -/
theorem addSurvival_eq_cond_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {τ : Ω → ℝ} {ν : Ω → WithTop ℝ}
    (hP : P {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω} ≠ 0)
    (hΔ : AEMeasurable (detectionDelay τ ν) (postChangeDelayCond P τ ν)) (t : ℝ) :
    addSurvival P τ ν t = (postChangeDelayCond P τ ν).real {ω | t < detectionDelay τ ν ω} := by
  have hprob : IsProbabilityMeasure (postChangeDelayCond P τ ν) := by
    rw [postChangeDelayCond_def]; exact cond_isProbabilityMeasure hP
  have hmap : IsProbabilityMeasure ((postChangeDelayCond P τ ν).map (detectionDelay τ ν)) :=
    (Measure.isProbabilityMeasure_map_iff hΔ).mpr hprob
  rw [addSurvival_def, ProbabilityTheory.survivalFun_eq_measureReal_Ioi,
    measureReal_def, Measure.map_apply_of_aemeasurable hΔ measurableSet_Ioi, ← measureReal_def]
  rfl

/-- Tail-integral identity $\int_0^\infty S^{\mathrm{ARL}}(t)\,\mathrm{d}t = \mu_\infty$. -/
theorem integral_arlSurvival_eq_arlTrue {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {τ : Ω → ℝ} {ν : Ω → WithTop ℝ} (hP : P {ω | ν ω = ⊤} ≠ 0)
    (hnn : ∀ᵐ ω ∂preChangeCond P ν, 0 ≤ τ ω) (hint : Integrable τ (preChangeCond P ν)) :
    ∫ t in Set.Ioi 0, arlSurvival P τ ν t = arlTrue P τ ν := by
  have hprob : IsProbabilityMeasure (preChangeCond P ν) := by
    rw [preChangeCond_def]; exact cond_isProbabilityMeasure hP
  have hτ_meas : AEMeasurable τ (preChangeCond P ν) := hint.aemeasurable
  have hmap_prob : IsProbabilityMeasure ((preChangeCond P ν).map τ) :=
    (Measure.isProbabilityMeasure_map_iff hτ_meas).mpr hprob
  have h0 : ((preChangeCond P ν).map τ) (Set.Iio 0) = 0 := by
    rw [Measure.map_apply_of_aemeasurable hτ_meas measurableSet_Iio]
    have hpre : τ ⁻¹' Set.Iio 0 = {ω | ¬ 0 ≤ τ ω} := by
      ext ω; simp [not_le]
    rw [hpre]
    exact ae_iff.mp hnn
  have hint_id : Integrable id ((preChangeCond P ν).map τ) :=
    (integrable_map_measure aestronglyMeasurable_id hτ_meas).mpr hint
  have h_eq : arlSurvival P τ ν = ProbabilityTheory.survivalFun ((preChangeCond P ν).map τ) := by
    ext t; exact arlSurvival_def P τ ν t
  rw [h_eq, ProbabilityTheory.integral_survivalFun_Ioi_zero_eq_integral h0 hint_id,
    arlTrue_def]
  exact integral_map hτ_meas aestronglyMeasurable_id

/-- Tail-integral identity $\int_0^\infty S^{\mathrm{ADD}}(t)\,\mathrm{d}t = M_\infty$. -/
theorem integral_addSurvival_eq_addTrue {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {τ : Ω → ℝ} {ν : Ω → WithTop ℝ}
    (hP : P {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω} ≠ 0)
    (hτ : Measurable τ) (hν : Measurable ν)
    (hint : Integrable (detectionDelay τ ν) (postChangeDelayCond P τ ν)) :
    ∫ t in Set.Ioi 0, addSurvival P τ ν t = addTrue P τ ν := by
  have hprob : IsProbabilityMeasure (postChangeDelayCond P τ ν) := by
    rw [postChangeDelayCond_def]; exact cond_isProbabilityMeasure hP
  have hΔ_meas : AEMeasurable (detectionDelay τ ν) (postChangeDelayCond P τ ν) :=
    (measurable_detectionDelay hτ hν).aemeasurable
  have hmap_prob : IsProbabilityMeasure ((postChangeDelayCond P τ ν).map (detectionDelay τ ν)) :=
    (Measure.isProbabilityMeasure_map_iff hΔ_meas).mpr hprob
  have hnn : ∀ᵐ ω ∂postChangeDelayCond P τ ν, 0 ≤ detectionDelay τ ν ω :=
    ae_nonneg_detectionDelay_postChangeDelayCond P hτ hν
  have h0 : ((postChangeDelayCond P τ ν).map (detectionDelay τ ν)) (Set.Iio 0) = 0 := by
    rw [Measure.map_apply_of_aemeasurable hΔ_meas measurableSet_Iio]
    have hpre : detectionDelay τ ν ⁻¹' Set.Iio 0 = {ω | ¬ 0 ≤ detectionDelay τ ν ω} := by
      ext ω; simp [not_le]
    rw [hpre]
    exact ae_iff.mp hnn
  have hint_id : Integrable id ((postChangeDelayCond P τ ν).map (detectionDelay τ ν)) :=
    (integrable_map_measure aestronglyMeasurable_id hΔ_meas).mpr hint
  have h_eq : addSurvival P τ ν =
      ProbabilityTheory.survivalFun ((postChangeDelayCond P τ ν).map (detectionDelay τ ν)) := by
    ext t; exact addSurvival_def P τ ν t
  rw [h_eq, ProbabilityTheory.integral_survivalFun_Ioi_zero_eq_integral h0 hint_id,
    addTrue_def]
  exact integral_map hΔ_meas aestronglyMeasurable_id

/-! ### Section 3 & Section 5.1: Conventional LB-ARL / LB-ADD and Naive ARL Baseline -/

/-- Empirical conditional average $\langle x_i \rangle_{i \in s} = (\sum_{i \in s} x_i) / |s|$,
evaluating to `0` when the conditioning index set `s` is empty. -/
noncomputable def empiricalCondMean {ι : Type*} (s : Finset ι) (x : ι → ℝ) : ℝ :=
  (∑ i ∈ s, x i) / (s.card : ℝ)

/-- Definitional expansion of `empiricalCondMean`. -/
theorem empiricalCondMean_def {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    empiricalCondMean s x = (∑ i ∈ s, x i) / (s.card : ℝ) := by
  rfl

/-- Over the empty set, `empiricalCondMean` evaluates to `0`. -/
@[simp, grind =]
theorem empiricalCondMean_empty {ι : Type*} (x : ι → ℝ) :
    empiricalCondMean (∅ : Finset ι) x = 0 := by
  simp [empiricalCondMean_def]

/-- Over a singleton `{i}`, `empiricalCondMean` evaluates to `x i`. -/
@[simp, grind =]
theorem empiricalCondMean_singleton {ι : Type*} (i : ι) (x : ι → ℝ) :
    empiricalCondMean ({i} : Finset ι) x = x i := by
  simp [empiricalCondMean_def]

/-- Empirical LB-ARL estimator
$\hat{\mu}_T^{\mathrm{(LB)}} = \langle \tau_i \rangle_{\nu_i = \infty, \tau_i \le T_i}$. -/
noncomputable def lbArlSample {ι : Type*} [Fintype ι] (τ T : ι → ℝ) (ν : ι → WithTop ℝ) : ℝ :=
  empiricalCondMean (Finset.univ.filter fun i ↦ ν i = ⊤ ∧ τ i ≤ T i) τ

/-- Definitional expansion of `lbArlSample`. -/
theorem lbArlSample_def {ι : Type*} [Fintype ι] (τ T : ι → ℝ) (ν : ι → WithTop ℝ) :
    lbArlSample τ T ν =
      empiricalCondMean (Finset.univ.filter fun i ↦ ν i = ⊤ ∧ τ i ≤ T i) τ := by
  rfl

/-- On an empty sample, `lbArlSample` vanishes. -/
@[simp, grind =]
theorem lbArlSample_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι] (τ T : ι → ℝ)
    (ν : ι → WithTop ℝ) : lbArlSample τ T ν = 0 := by
  simp [lbArlSample_def]

/-- Empirical LB-ADD estimator $\hat{M}_T^{\mathrm{(LB)}} =
\langle \Delta\tau_i \rangle_{\nu_i < \infty,\, 0 \le \Delta\tau_i \le \Delta T_i}$. -/
noncomputable def lbAddSample {ι : Type*} [Fintype ι] (τ T : ι → ℝ) (ν : ι → WithTop ℝ) : ℝ :=
  empiricalCondMean
    (Finset.univ.filter fun i ↦
      ν i < ⊤ ∧ 0 ≤ detectionDelay τ ν i ∧ detectionDelay τ ν i ≤ delayHorizon T ν i)
    (detectionDelay τ ν)

/-- Definitional expansion of `lbAddSample`. -/
theorem lbAddSample_def {ι : Type*} [Fintype ι] (τ T : ι → ℝ) (ν : ι → WithTop ℝ) :
    lbAddSample τ T ν =
      empiricalCondMean
        (Finset.univ.filter fun i ↦
          ν i < ⊤ ∧ 0 ≤ detectionDelay τ ν i ∧ detectionDelay τ ν i ≤ delayHorizon T ν i)
        (detectionDelay τ ν) := by
  rfl

/-- On an empty sample, `lbAddSample` vanishes. -/
@[simp, grind =]
theorem lbAddSample_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι] (τ T : ι → ℝ)
    (ν : ι → WithTop ℝ) : lbAddSample τ T ν = 0 := by
  simp [lbAddSample_def]

/-- Population LB-ARL target $\mu_T^{\mathrm{(LB)}} = \mathbb{E}[\tau \mid \nu = \infty,
\tau \le T]$ under random sequence lengths. -/
noncomputable def lbArlTarget {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (τ T : Ω → ℝ)
    (ν : Ω → WithTop ℝ) : ℝ :=
  ∫ ω, τ ω ∂P[| {ω | ν ω = ⊤ ∧ τ ω ≤ T ω}]

/-- Definitional expansion of `lbArlTarget`. -/
theorem lbArlTarget_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (τ T : Ω → ℝ)
    (ν : Ω → WithTop ℝ) :
    lbArlTarget P τ T ν = ∫ ω, τ ω ∂P[| {ω | ν ω = ⊤ ∧ τ ω ≤ T ω}] := by
  rfl

/-- Iterated-conditioning rewrite expressing `lbArlTarget` under `(preChangeCond P ν)[| τ ≤ T]`. -/
theorem lbArlTarget_eq_cond_preChangeCond {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {τ T : Ω → ℝ} {ν : Ω → WithTop ℝ} (hτ : Measurable τ)
    (hT : Measurable T) (hν : Measurable ν) :
    lbArlTarget P τ T ν = ∫ ω, τ ω ∂(preChangeCond P ν)[| {ω | τ ω ≤ T ω}] := by
  rw [lbArlTarget_def, preChangeCond_def,
    cond_cond_eq_cond_inter (measurableSet_preChange hν) (measurableSet_le hτ hT) P]
  rfl

/-- Population LB-ADD target $M_T^{\mathrm{(LB)}} = \mathbb{E}[\Delta\tau \mid \nu < \infty,
0 \le \Delta\tau \le \Delta T]$ under random sequence lengths. -/
noncomputable def lbAddTarget {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (τ T : Ω → ℝ)
    (ν : Ω → WithTop ℝ) : ℝ :=
  ∫ ω, detectionDelay τ ν ω
    ∂P[| {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω ∧ detectionDelay τ ν ω ≤ delayHorizon T ν ω}]

/-- Definitional expansion of `lbAddTarget`. -/
theorem lbAddTarget_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (τ T : Ω → ℝ)
    (ν : Ω → WithTop ℝ) :
    lbAddTarget P τ T ν =
      ∫ ω, detectionDelay τ ν ω ∂P[| {ω |
        ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω ∧ detectionDelay τ ν ω ≤ delayHorizon T ν ω}] := by
  rfl

/-- Iterated-conditioning rewrite expressing `lbAddTarget` under
`(postChangeDelayCond P τ ν)[| Δτ ≤ ΔT]`. -/
theorem lbAddTarget_eq_cond_postChangeDelayCond {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {τ T : Ω → ℝ} {ν : Ω → WithTop ℝ} (hτ : Measurable τ)
    (hT : Measurable T) (hν : Measurable ν) :
    lbAddTarget P τ T ν =
      ∫ ω, detectionDelay τ ν ω
        ∂(postChangeDelayCond P τ ν)[| {ω | detectionDelay τ ν ω ≤ delayHorizon T ν ω}] := by
  have hm₁ : MeasurableSet {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω} :=
    measurableSet_postChangeDelay hτ hν
  have hm₂ : MeasurableSet {ω | detectionDelay τ ν ω ≤ delayHorizon T ν ω} :=
    measurableSet_le (measurable_detectionDelay hτ hν) (measurable_delayHorizon hT hν)
  have hinter : {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω} ∩
      {ω | detectionDelay τ ν ω ≤ delayHorizon T ν ω} =
      {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω ∧
        detectionDelay τ ν ω ≤ delayHorizon T ν ω} := by
    ext ω; simp [and_assoc]
  rw [lbAddTarget_def, postChangeDelayCond_def, cond_cond_eq_cond_inter hm₁ hm₂ P, hinter]

/-- Empirical Naive ARL baseline
$\hat{\mu}_T^{\mathrm{(NV)}} = \langle \tau_i \rangle_{\tau_i < \nu_i, \tau_i \le T_i}$. -/
noncomputable def naiveArlSample {ι : Type*} [Fintype ι] (τ T : ι → ℝ) (ν : ι → WithTop ℝ) : ℝ :=
  empiricalCondMean (Finset.univ.filter fun i ↦ (τ i : WithTop ℝ) < ν i ∧ τ i ≤ T i) τ

/-- Definitional expansion of `naiveArlSample`. -/
theorem naiveArlSample_def {ι : Type*} [Fintype ι] (τ T : ι → ℝ) (ν : ι → WithTop ℝ) :
    naiveArlSample τ T ν =
      empiricalCondMean (Finset.univ.filter fun i ↦ (τ i : WithTop ℝ) < ν i ∧ τ i ≤ T i) τ := by
  rfl

/-- Population Naive ARL target
$\mathbb{E}[\tau \mid \tau < \nu, \tau \le T]$ under random sequence lengths. -/
noncomputable def naiveArlTarget {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (τ T : Ω → ℝ)
    (ν : Ω → WithTop ℝ) : ℝ :=
  ∫ ω, τ ω ∂P[| {ω | (τ ω : WithTop ℝ) < ν ω ∧ τ ω ≤ T ω}]

/-- Definitional expansion of `naiveArlTarget`. -/
theorem naiveArlTarget_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (τ T : Ω → ℝ)
    (ν : Ω → WithTop ℝ) :
    naiveArlTarget P τ T ν = ∫ ω, τ ω ∂P[| {ω | (τ ω : WithTop ℝ) < ν ω ∧ τ ω ≤ T ω}] := by
  rfl

/-- Every sequence included in `LB-ARL` (`ν i = ⊤ ∧ τ i ≤ T i`) is also included in `Naive ARL`
(`(τ i : WithTop ℝ) < ν i ∧ τ i ≤ T i`), so the `Naive ARL` subset is at least as large. -/
theorem lbArl_filter_card_le_naiveArl_filter_card {ι : Type*} [Fintype ι] (τ T : ι → ℝ)
    (ν : ι → WithTop ℝ) :
    (Finset.univ.filter fun i ↦ ν i = ⊤ ∧ τ i ≤ T i).card ≤
      (Finset.univ.filter fun i ↦ (τ i : WithTop ℝ) < ν i ∧ τ i ≤ T i).card := by
  refine Finset.card_le_card fun i hi ↦ ?_
  rcases (Finset.mem_filter.mp hi).2 with ⟨hν, hle⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hν ▸ WithTop.coe_lt_top (τ i), hle⟩

/-- Explicit probability model showing that even when `τ`, `ν`, and `T` are mutually independent
and `τ ≤ T` holds everywhere (`lbArlTarget = arlTrue`), `naiveArlTarget` has non-vanishing negative
selection bias (`naiveArlTarget < lbArlTarget = arlTrue`) because early false alarms on post-change
streams satisfy `τ < ν`. -/
theorem exists_naiveArlTarget_ne_lbArlTarget_and_arlTrue :
    ∃ (P : Measure (Bool × Bool)) (_ : IsProbabilityMeasure P)
      (τ T : Bool × Bool → ℝ) (ν : Bool × Bool → WithTop ℝ),
      Measurable τ ∧ Measurable T ∧ Measurable ν ∧
      τ ⟂ᵢ[P] ν ∧ τ ⟂ᵢ[P] T ∧ ν ⟂ᵢ[P] T ∧
      (∀ ω, 0 ≤ τ ω) ∧ (∀ ω, τ ω ≤ T ω) ∧
      P {ω | ν ω = ⊤ ∧ τ ω ≤ T ω} ≠ 0 ∧
      naiveArlTarget P τ T ν < lbArlTarget P τ T ν ∧
      lbArlTarget P τ T ν = arlTrue P τ ν := by
  let μB : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
  have hμB_univ : μB Set.univ = 1 := by
    simp only [μB, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.add_halves 1
  have hμB_prob : IsProbabilityMeasure μB := ⟨hμB_univ⟩
  let P : Measure (Bool × Bool) := μB.prod μB
  have hP_prob : IsProbabilityMeasure P := inferInstance
  let fτ : Bool → ℝ := fun b ↦ if b then 3 else 1
  let fν : Bool → WithTop ℝ := fun b ↦ if b then ⊤ else ((2 : ℝ) : WithTop ℝ)
  let τ : Bool × Bool → ℝ := fτ ∘ Prod.fst
  let T : Bool × Bool → ℝ := fun _ ↦ 5
  let ν : Bool × Bool → WithTop ℝ := fν ∘ Prod.snd
  have h1 : ∀ c : Bool, μB {c} = 2⁻¹ := by
    intro c
    cases c <;> simp [μB, Measure.dirac_apply' _ (measurableSet_singleton _)]
  have hP_single : ∀ a b : Bool, P {(a, b)} = 4⁻¹ := by
    intro a b
    have h_eq : ({(a, b)} : Set (Bool × Bool)) = ({a} : Set Bool) ×ˢ ({b} : Set Bool) := by
      ext ⟨x, y⟩; simp [Prod.ext_iff]
    rw [h_eq, Measure.prod_prod, h1 a, h1 b]
    rw [← ENNReal.mul_inv (by norm_num) (by norm_num)]
    norm_num
  have hindep_fst_snd : (Prod.fst : Bool × Bool → Bool) ⟂ᵢ[P] Prod.snd := by
    refine (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable (μ := P)).mpr ?_
    have hmap : Measure.map (fun ω : Bool × Bool ↦ (ω.1, ω.2)) P = P := by simp
    rw [hmap, Measure.map_fst_prod, Measure.map_snd_prod, hμB_univ, one_smul]
  have hfτ_meas : Measurable fτ := measurable_of_finite fτ
  have hfν_meas : Measurable fν := measurable_of_finite fν
  have hindep_τν : τ ⟂ᵢ[P] ν := hindep_fst_snd.comp hfτ_meas hfν_meas
  refine ⟨P, hP_prob, τ, T, ν, measurable_of_finite τ, measurable_const,
    measurable_of_finite ν, hindep_τν, indepFun_const_right τ 5,
    indepFun_const_right ν 5,
    (fun p ↦ by rcases p with ⟨a, _⟩; cases a <;> simp [τ, fτ]),
    (fun p ↦ by rcases p with ⟨a, _⟩; cases a <;> simp [τ, fτ, T]; norm_num), ?_, ?_, ?_⟩
  · have hsub : {(false, true)} ⊆ {ω : Bool × Bool | ν ω = ⊤ ∧ τ ω ≤ T ω} := by
      intro ω hω; rw [Set.mem_singleton_iff.mp hω]; simp [ν, fν, τ, fτ, T]
    intro hzero
    have h0 := measure_mono_null hsub hzero
    rw [hP_single false true] at h0
    norm_num at h0
  · let S₁ : Set (Bool × Bool) := {ω | ν ω = ⊤ ∧ τ ω ≤ T ω}
    let S₂ : Set (Bool × Bool) := {ω | (τ ω : WithTop ℝ) < ν ω ∧ τ ω ≤ T ω}
    have hS₁ : ∀ p : Bool × Bool, p ∈ S₁ ↔ p.2 = true := by
      rintro ⟨a, b⟩; cases a <;> cases b <;> simp [S₁, ν, fν, τ, fτ, T]
      norm_num
    have hS₂ : ∀ p : Bool × Bool, p ∈ S₂ ↔ (p = (false, false) ∨ p.2 = true) := by
      rintro ⟨a, b⟩
      cases a <;> cases b <;> simp only [S₂, Set.mem_ofPred_eq, τ, ν, T, fτ, fν,
        Function.comp_apply, ↓reduceIte, Prod.mk.injEq, reduceCtorEq, false_and, or_self,
        true_and, true_or, or_true, iff_false, iff_true, not_and]
      · exact ⟨WithTop.coe_lt_coe.mpr (by norm_num), by norm_num⟩
      · exact ⟨WithTop.coe_lt_top _, by norm_num⟩
      · intro hlt _; exact not_lt_of_ge (WithTop.coe_le_coe.mpr (by norm_num)) hlt
      · exact ⟨WithTop.coe_lt_top _, by norm_num⟩
    have hS₁_eq : S₁ = Set.univ ×ˢ ({true} : Set Bool) := by
      ext ⟨a, b⟩; simp [hS₁]
    have hS₁_meas : P S₁ = 2⁻¹ := by
      rw [hS₁_eq, Measure.prod_prod, measure_univ, one_mul, h1 true]
    have hS₂_eq : S₂ = {(false, false)} ∪ S₁ := by
      ext ⟨a, b⟩; simp [hS₁, hS₂]
    have hdisj : Disjoint ({(false, false)} : Set (Bool × Bool)) S₁ := by
      rw [Set.disjoint_left]; rintro ⟨a, b⟩ h1' h2'
      simp only [Set.mem_singleton_iff] at h1'
      rw [h1', hS₁] at h2'; cases h2'
    have hS₂_meas_real : P.real S₂ = 3 / 4 := by
      rw [hS₂_eq, measureReal_union hdisj (MeasurableSet.of_discrete),
        measureReal_def, hP_single false false, measureReal_def, hS₁_meas]
      norm_num [ENNReal.toReal_inv]
    have hS₂_meas : P S₂ = ENNReal.ofReal (3 / 4) := by
      rw [← hS₂_meas_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P S₂)]
    have hcond₁ : ∀ p : Bool × Bool, (P[| S₁]).real {p} = if p ∈ S₁ then 1 / 2 else 0 := by
      intro p
      rw [measureReal_def, ProbabilityTheory.cond_apply (MeasurableSet.of_discrete) P {p}]
      by_cases hp : p ∈ S₁
      · have hinter : S₁ ∩ {p} = {p} := Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hp)
        rcases p with ⟨a, b⟩
        simp only [hp, ↓reduceIte]
        rw [hinter, hS₁_meas, hP_single a b, ENNReal.toReal_mul, ENNReal.toReal_inv]
        norm_num [ENNReal.toReal_inv]
      · have hinter : S₁ ∩ {p} = ∅ := Set.inter_singleton_eq_empty.mpr hp
        simp [hp, hinter]
    have hcond₂ : ∀ p : Bool × Bool, (P[| S₂]).real {p} = if p ∈ S₂ then 1 / 3 else 0 := by
      intro p
      rw [measureReal_def, ProbabilityTheory.cond_apply (MeasurableSet.of_discrete) P {p}]
      by_cases hp : p ∈ S₂
      · have hinter : S₂ ∩ {p} = {p} := Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hp)
        rcases p with ⟨a, b⟩
        simp only [hp, ↓reduceIte]
        rw [hinter, hS₂_meas, hP_single a b, ENNReal.toReal_mul, ENNReal.toReal_inv,
          ENNReal.toReal_ofReal (by norm_num)]
        norm_num [ENNReal.toReal_inv]
      · have hinter : S₂ ∩ {p} = ∅ := Set.inter_singleton_eq_empty.mpr hp
        simp [hp, hinter]
    rw [naiveArlTarget_def, lbArlTarget_def]
    change (∫ ω, τ ω ∂P[| S₂]) < ∫ ω, τ ω ∂P[| S₁]
    rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
    simp only [smul_eq_mul, hcond₁, hcond₂, Fintype.sum_prod_type, Fintype.sum_bool, hS₁, hS₂,
      τ, fτ, Function.comp_apply]
    norm_num
  · have h_eq_set : {ω : Bool × Bool | ν ω = ⊤ ∧ τ ω ≤ T ω} = {ω | ν ω = ⊤} := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [ν, fν, τ, fτ, T]
      norm_num
    rw [lbArlTarget_def, arlTrue_def, preChangeCond_def, h_eq_set]

end Papers.arxiv_2605_18798
