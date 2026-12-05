module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuo Matsubara, Peiwen Jiang, Minh-Ngoc
   Tran, Wilson Ye Chen, "Wasserstein Exponential Smoothing for Distributional Time Series
   Forecasting", arXiv:2606.05560 (v2), https://arxiv.org/abs/2606.05560. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.CompactOpen
public import Papers.arxiv_2606_05560.Process
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Simulation Pushforward Models and Concrete Probability Realizations

Formalization of the simulation models in Section 5 (`\label{sec:simulation}`,
`main.tex:614-628, 678`) and Appendix B.1 (`\label{apx:simulation_maps}`,
`appendix.tex:981-1041`) of Takuo Matsubara, Peiwen Jiang, Minh-Ngoc Tran, Wilson Ye Chen,
*Wasserstein Exponential Smoothing for Distributional Time Series Forecasting*
(`arXiv:2606.05560v2`).

## Main declarations

* `Papers.arxiv_2606_05560.gaussianWasserstein` and
  `Papers.arxiv_2606_05560.stdNormalWasserstein`: Gaussian and standard normal distributions in
  `TauCeti.WassersteinSpace 2 ℝ`, with `NullSingletonClass` when `v ≠ 0`.
* `Papers.arxiv_2606_05560.shiftMap` and `Papers.arxiv_2606_05560.shiftPushforwardMap`:
  translational pushforward map $\mathcal{E}_t^{\mathrm{Shift}}(x) = x + B_t$, derivative,
  strict monotonicity, and exact 1st/2nd/4th Gaussian displacement moments.
* `Papers.arxiv_2606_05560.wesStandingAssumption_shift`,
  `Papers.arxiv_2606_05560.gaussianShiftStandingAssumption`, and
  `Papers.arxiv_2606_05560.stdShiftStandingAssumption`: verification of
  `WesStandingAssumption` for Gaussian shift maps and concrete infinite-product realizations on
  `Measure.infinitePi` for general bounded variance sequences $s_t$ and the unit-variance
  simulation benchmark $s_t = 1$.
* `Papers.arxiv_2606_05560.sineMap` and `Papers.arxiv_2606_05560.sinePushforwardMap`:
  nonlinear random sine deformation
  $\mathcal{E}_t^{\mathrm{Sine}}(x) = \sum_{j=1}^k W_{t, j}(x -
  \frac{a}{\pi}\sin(\pi(x - C_{t, j})))$,
  displacement identity, full-period uniform center integrals, derivative lower bound, and
  monotonicity / strict monotonicity.
* `Papers.arxiv_2606_05560.wesStandingAssumption_sine` and
  `Papers.arxiv_2606_05560.simSineStandingAssumption`: verification of
  `WesStandingAssumption` for random sine maps and concrete `Measure.infinitePi` realization for
  $k = 3$, $a = 3 / 10$ with normalized positive uniform simplex weights.

## Source correspondence

From `main.tex` and `appendix.tex`
(`arXiv:2606.05560v2`):

* Section 5: `Papers.arxiv_2606_05560.gaussianWasserstein`,
  `Papers.arxiv_2606_05560.stdNormalWasserstein`,
  `Papers.arxiv_2606_05560.nullSingletonClass_stdNormalWasserstein`.
* Section 5, Appendix D.1:
  `Papers.arxiv_2606_05560.shiftPushforwardMap`,
  `Papers.arxiv_2606_05560.hasDerivAt_shiftPushforwardMap`,
  `Papers.arxiv_2606_05560.wesStandingAssumption_shift`,
  `Papers.arxiv_2606_05560.gaussianShiftStandingAssumption`,
  `Papers.arxiv_2606_05560.stdShiftStandingAssumption`.
* Section 5, Appendix D.1:
  `Papers.arxiv_2606_05560.sineMap`,
  `Papers.arxiv_2606_05560.sineMap_sub_self`,
  `Papers.arxiv_2606_05560.integral_sin_pi_sub`,
  `Papers.arxiv_2606_05560.integral_sin_pi_sub_sq`,
  `Papers.arxiv_2606_05560.integral_sin_pi_sub_pow_four`,
  `Papers.arxiv_2606_05560.hasDerivAt_sineMap`,
  `Papers.arxiv_2606_05560.monotone_sineMap`,
  `Papers.arxiv_2606_05560.sinePushforwardMap`,
  `Papers.arxiv_2606_05560.wesStandingAssumption_sine`,
  `Papers.arxiv_2606_05560.simSineStandingAssumption`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2606_05560

/-! ### 1. Gaussian and Standard Normal Initial Measures (`main.tex:678`) -/

/-- Every univariate Gaussian distribution `gaussianReal m v` has finite second moment. -/
theorem hasFiniteMoment_two_gaussianReal (m : ℝ) (v : ℝ≥0) :
    TauCeti.HasFiniteMoment 2 (ProbabilityTheory.gaussianReal m v) := by
  rw [TauCeti.hasFiniteMoment_def]
  exact ⟨0, (memLp_congr_eNorm aestronglyMeasurable_id measurable_edist_right.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by simp [eDist_eq_eNorm_sub])).1
    (ProbabilityTheory.memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top)⟩

/-- Univariate Gaussian distribution $\mathrm{Normal}(m, v)$ viewed as an element of
`TauCeti.WassersteinSpace 2 ℝ`. -/
def gaussianWasserstein (m : ℝ) (v : ℝ≥0) : TauCeti.WassersteinSpace 2 ℝ :=
  TauCeti.WassersteinSpace.mk ⟨ProbabilityTheory.gaussianReal m v, inferInstance⟩
    (hasFiniteMoment_two_gaussianReal m v)

@[simp]
theorem coe_gaussianWasserstein_probabilityMeasure (m : ℝ) (v : ℝ≥0) :
    (gaussianWasserstein m v : ProbabilityMeasure ℝ) =
      ⟨ProbabilityTheory.gaussianReal m v, inferInstance⟩ := by
  unfold gaussianWasserstein
  exact TauCeti.WassersteinSpace.coe_mk _ _

theorem coe_gaussianWasserstein (m : ℝ) (v : ℝ≥0) :
    ((gaussianWasserstein m v : ProbabilityMeasure ℝ) : Measure ℝ) =
      ProbabilityTheory.gaussianReal m v := by
  rw [coe_gaussianWasserstein_probabilityMeasure]
  rfl

/-- A non-degenerate Gaussian distribution (`v ≠ 0`) in `TauCeti.WassersteinSpace 2 ℝ` has no
atoms. -/
theorem nullSingletonClass_gaussianWasserstein (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    NullSingletonClass ((gaussianWasserstein m v : ProbabilityMeasure ℝ) : Measure ℝ) := by
  rw [coe_gaussianWasserstein]
  exact ProbabilityTheory.nullSingletonClass_gaussianReal hv

/-- Standard normal distribution $\mathrm{Normal}(0, 1)$ in `TauCeti.WassersteinSpace 2 ℝ`. -/
def stdNormalWasserstein : TauCeti.WassersteinSpace 2 ℝ :=
  gaussianWasserstein 0 1

theorem stdNormalWasserstein_def : stdNormalWasserstein = gaussianWasserstein 0 1 := by
  unfold stdNormalWasserstein
  rfl

@[simp]
theorem coe_stdNormalWasserstein :
    ((stdNormalWasserstein : ProbabilityMeasure ℝ) : Measure ℝ) =
      ProbabilityTheory.gaussianReal 0 1 := by
  rw [stdNormalWasserstein_def, coe_gaussianWasserstein]

/-- The standard normal distribution in `TauCeti.WassersteinSpace 2 ℝ` is atomless. -/
theorem nullSingletonClass_stdNormalWasserstein :
    NullSingletonClass ((stdNormalWasserstein : ProbabilityMeasure ℝ) : Measure ℝ) := by
  rw [coe_stdNormalWasserstein]
  exact ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero

scoped instance instNullSingletonClassStdNormalWasserstein :
    NullSingletonClass ((stdNormalWasserstein : ProbabilityMeasure ℝ) : Measure ℝ) :=
  nullSingletonClass_stdNormalWasserstein

/-! ### 2. Random Shift Map (`main.tex:617`, `appendix.tex:986-1000`) -/

/-- Continuous translation map $x \mapsto x + b$ in $C(\mathbb{R}, \mathbb{R})$. -/
def shiftMap (b : ℝ) : C(ℝ, ℝ) :=
  ⟨fun x ↦ x + b, by fun_prop⟩

@[simp]
theorem shiftMap_apply (b x : ℝ) : shiftMap b x = x + b := by
  unfold shiftMap
  rfl

/-- Continuity of `b ↦ shiftMap b` into the compact-open space `C(ℝ, ℝ)`. -/
theorem continuous_shiftMap : Continuous shiftMap := by
  refine ContinuousMap.continuous_of_continuous_uncurry shiftMap ?_
  have heq : Function.uncurry (fun b x ↦ shiftMap b x) = fun p : ℝ × ℝ ↦ p.2 + p.1 :=
    funext fun ⟨b, x⟩ ↦ shiftMap_apply b x
  rw [heq]
  fun_prop

/-- Borel measurability of `b ↦ shiftMap b` into `C(ℝ, ℝ)`. -/
theorem measurable_shiftMap : Measurable shiftMap :=
  continuous_shiftMap.measurable

/-- Derivative identity $\frac{d}{dx}(x + b) = 1$ for `shiftMap`. -/
theorem hasDerivAt_shiftMap (b x : ℝ) : HasDerivAt (shiftMap b) 1 x := by
  have heq : (shiftMap b : ℝ → ℝ) = fun y ↦ y + b := funext (shiftMap_apply b)
  rw [heq]
  simpa using (hasDerivAt_id x).add_const b

/-- Every translation `shiftMap b` is strictly increasing on `ℝ`. -/
theorem strictMono_shiftMap (b : ℝ) : StrictMono (shiftMap b) := fun x y hxy ↦ by
  simp only [shiftMap_apply]
  exact add_lt_add_left hxy b

/-- Random shift pushforward map $\mathcal{E}(\omega)(x) = x + B(\omega)$ associated with a
measurable scalar shift $B : \Omega \to \mathbb{R}$. -/
def shiftPushforwardMap {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {B : Ω → ℝ}
    (hB : Measurable B) : RandomPushforwardMap P where
  σAlg := MeasurableSpace.comap B inferInstance
  σAlg_le := hB.comap_le
  map ω := shiftMap (B ω)
  measurable_map := by
    let mB := MeasurableSpace.comap B inferInstance
    have hB_sub : @Measurable Ω ℝ mB inferInstance B := measurable_iff_comap_le.2 le_rfl
    have h1 : @Measurable (Ω × ℝ) ℝ (mB.prod inferInstance) inferInstance Prod.snd :=
      @measurable_snd Ω ℝ mB inferInstance
    have h2 : @Measurable (Ω × ℝ) ℝ (mB.prod inferInstance) inferInstance (fun p ↦ B p.1) :=
      @Measurable.comp (Ω × ℝ) Ω ℝ (mB.prod inferInstance) mB inferInstance B Prod.fst hB_sub
        (@measurable_fst Ω ℝ mB inferInstance)
    exact continuous_add.measurable.comp
      (Measurable.prodMk (m := mB.prod inferInstance) h1 h2)
  ae_monotone := Eventually.of_forall fun ω ↦ (strictMono_shiftMap (B ω)).monotone

@[simp]
theorem shiftPushforwardMap_map {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {B : Ω → ℝ}
    (hB : Measurable B) (ω : Ω) :
    (shiftPushforwardMap P hB).map ω = shiftMap (B ω) := by
  unfold shiftPushforwardMap
  rfl

theorem shiftPushforwardMap_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {B : Ω → ℝ}
    (hB : Measurable B) (ω : Ω) (x : ℝ) :
    shiftPushforwardMap P hB ω x = x + B ω := by
  rw [shiftPushforwardMap_map, shiftMap_apply]

/-- Spatial derivative $\frac{d}{dx}\mathcal{E}^{\mathrm{Shift}}(x) = 1$ of every realization of
`shiftPushforwardMap`. -/
theorem hasDerivAt_shiftPushforwardMap {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {B : Ω → ℝ} (hB : Measurable B) (ω : Ω) (x : ℝ) :
    HasDerivAt (fun y ↦ shiftPushforwardMap P hB ω y) 1 x := by
  have heq : (fun y ↦ shiftPushforwardMap P hB ω y) = shiftMap (B ω) := by
    ext y
    rw [shiftPushforwardMap_apply, shiftMap_apply]
  rw [heq]
  exact hasDerivAt_shiftMap (B ω) x

/-- Strict monotonicity of every realization of `shiftPushforwardMap`. -/
theorem strictMono_shiftPushforwardMap {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {B : Ω → ℝ} (hB : Measurable B) (ω : Ω) :
    StrictMono (shiftPushforwardMap P hB ω) := by
  intro x y hxy
  simp only [shiftPushforwardMap_apply]
  exact add_lt_add_left hxy (B ω)

/-- Zero-mean displacement $\mathbb{E}[\mathcal{E}^{\mathrm{Shift}}(x) - x] = 0$ for centered
Gaussian shifts $B \sim \mathrm{Normal}(0, v)$. -/
theorem integral_shiftPushforwardMap_sub_of_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Ω → ℝ} (hB : Measurable B) {v : ℝ≥0}
    (hLaw : HasLaw B (ProbabilityTheory.gaussianReal 0 v) P) (x : ℝ) :
    ∫ ω, (shiftPushforwardMap P hB ω x - x) ∂P = 0 := by
  simp only [shiftPushforwardMap_apply, add_sub_cancel_left]
  have hcomp := hLaw.integral_comp (f := id) aestronglyMeasurable_id
  simpa [Function.comp_def, ProbabilityTheory.integral_id_gaussianReal] using hcomp

/-- Second displacement moment $\mathbb{E}[(\mathcal{E}^{\mathrm{Shift}}(x) - x)^2] = v$ for
centered Gaussian shifts $B \sim \mathrm{Normal}(0, v)$. -/
theorem integral_shiftPushforwardMap_sub_sq_of_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Ω → ℝ} (hB : Measurable B) {v : ℝ≥0}
    (hLaw : HasLaw B (ProbabilityTheory.gaussianReal 0 v) P) (x : ℝ) :
    ∫ ω, (shiftPushforwardMap P hB ω x - x) ^ 2 ∂P = v := by
  simp only [shiftPushforwardMap_apply, add_sub_cancel_left]
  have hf : AEStronglyMeasurable (fun y : ℝ ↦ y ^ 2) (ProbabilityTheory.gaussianReal 0 v) :=
    (continuous_pow 2).aestronglyMeasurable
  have hcomp := hLaw.integral_comp hf
  simp only [Function.comp_def] at hcomp
  rw [hcomp, TauCeti.Probability.integral_sq_gaussianReal]
  ring

/-- Fourth-moment integrability of $\mathcal{E}^{\mathrm{Shift}}(x) - x$ for centered Gaussian
shifts $B \sim \mathrm{Normal}(0, v)$. -/
theorem integrable_shiftPushforwardMap_sub_pow_four_of_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Ω → ℝ} (hB : Measurable B) {v : ℝ≥0}
    (hLaw : HasLaw B (ProbabilityTheory.gaussianReal 0 v) P) (x : ℝ) :
    Integrable (fun ω ↦ (shiftPushforwardMap P hB ω x - x) ^ 4) P := by
  simp only [shiftPushforwardMap_apply, add_sub_cancel_left]
  have hmem : MemLp (id : ℝ → ℝ) 4 (ProbabilityTheory.gaussianReal 0 v) :=
    ProbabilityTheory.memLp_id_gaussianReal' 4 ENNReal.ofNat_ne_top
  have hint_g : Integrable (fun y : ℝ ↦ y ^ 4) (ProbabilityTheory.gaussianReal 0 v) := by
    have hnorm := hmem.integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
    refine hnorm.congr (Eventually.of_forall fun y ↦ ?_)
    simp only [id_eq, ENNReal.toReal_ofNat, Real.norm_eq_abs]
    norm_cast
    have h1 : |y| ^ 4 = (y ^ 2) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]
    exact h1.trans (by ring)
  exact hLaw.integrable_comp hint_g

/-- Exact fourth displacement moment
$\mathbb{E}[(\mathcal{E}^{\mathrm{Shift}}(x) - x)^4] = 3 v^2$ for centered Gaussian shifts
$B \sim \mathrm{Normal}(0, v)$. -/
theorem integral_shiftPushforwardMap_sub_pow_four_of_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Ω → ℝ} (hB : Measurable B) {v : ℝ≥0}
    (hLaw : HasLaw B (ProbabilityTheory.gaussianReal 0 v) P) (x : ℝ) :
    ∫ ω, (shiftPushforwardMap P hB ω x - x) ^ 4 ∂P = 3 * (v : ℝ) ^ 2 := by
  simp only [shiftPushforwardMap_apply, add_sub_cancel_left]
  have hf : AEStronglyMeasurable (fun y : ℝ ↦ y ^ 4) (ProbabilityTheory.gaussianReal 0 v) :=
    (continuous_pow 4).aestronglyMeasurable
  have hcomp := hLaw.integral_comp hf
  simp only [Function.comp_def] at hcomp
  rw [hcomp]
  simpa [sub_zero] using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 v

/-- Zero-mean displacement $\mathbb{E}[\mathcal{E}^{\mathrm{Shift}}(x) - x] = 0$ for
$B \sim \mathrm{Normal}(0, s^2)$. -/
theorem integral_shiftPushforwardMap_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : Ω → ℝ} (hB : Measurable B) {s : ℝ}
    (hLaw : HasLaw B (ProbabilityTheory.gaussianReal 0 (NNReal.mk (s ^ 2) (sq_nonneg s))) P)
    (x : ℝ) :
    ∫ ω, (shiftPushforwardMap P hB ω x - x) ∂P = 0 :=
  integral_shiftPushforwardMap_sub_of_gaussian hB hLaw x

/-- Second displacement moment $\mathbb{E}[(\mathcal{E}^{\mathrm{Shift}}(x) - x)^2] = s^2$ for
$B \sim \mathrm{Normal}(0, s^2)$. -/
theorem integral_shiftPushforwardMap_sub_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : Ω → ℝ} (hB : Measurable B) {s : ℝ}
    (hLaw : HasLaw B (ProbabilityTheory.gaussianReal 0 (NNReal.mk (s ^ 2) (sq_nonneg s))) P)
    (x : ℝ) :
    ∫ ω, (shiftPushforwardMap P hB ω x - x) ^ 2 ∂P = s ^ 2 := by
  simpa [NNReal.coe_mk] using integral_shiftPushforwardMap_sub_sq_of_gaussian hB hLaw x

/-- Exact fourth displacement moment
$\mathbb{E}[(\mathcal{E}^{\mathrm{Shift}}(x) - x)^4] = 3 s^4$ for
$B \sim \mathrm{Normal}(0, s^2)$. -/
theorem integral_shiftPushforwardMap_sub_pow_four {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Ω → ℝ} (hB : Measurable B) {s : ℝ}
    (hLaw : HasLaw B (ProbabilityTheory.gaussianReal 0 (NNReal.mk (s ^ 2) (sq_nonneg s))) P)
    (x : ℝ) :
    ∫ ω, (shiftPushforwardMap P hB ω x - x) ^ 4 ∂P = 3 * s ^ 4 := by
  rw [integral_shiftPushforwardMap_sub_pow_four_of_gaussian hB hLaw x, NNReal.coe_mk]
  ring

/-- Construction of `WesStandingAssumption` for an independent sequence of centered Gaussian shift
maps $\mathcal{E}_t^{\mathrm{Shift}}(x) = x + B_t$ with $B_t \sim \mathrm{Normal}(0, s_t^2)$ and
$0 \le s_t \le \sigma_{\mathrm{Bound}}$. -/
def wesStandingAssumption_shift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℕ → Ω → ℝ} (hB : ∀ t, Measurable (B t)) (hindep : iIndepFun B P)
    {s : ℕ → ℝ} {σBound : ℝ} (hs_nonneg : ∀ t, 0 ≤ s t) (hs_le : ∀ t, s t ≤ σBound)
    (hLaw : ∀ t, 1 ≤ t →
      HasLaw (B t) (ProbabilityTheory.gaussianReal 0 (NNReal.mk (s t ^ 2) (sq_nonneg (s t)))) P) :
    WesStandingAssumption P (fun t ↦ shiftPushforwardMap P (hB t)) where
  σ := s
  σBound := σBound
  κ t := 3 * s t ^ 4
  κBound := 3 * σBound ^ 4
  σ_nonneg := hs_nonneg
  σ_le_σBound := hs_le
  κ_le_κBound t := by
    have hpow : s t ^ 4 ≤ σBound ^ 4 := pow_le_pow_left₀ (hs_nonneg t) (hs_le t) 4
    linarith
  indep := hindep.iIndep
  mean_sub_eq_zero t ht x := integral_shiftPushforwardMap_sub (hB t) (hLaw t ht) x
  sq_sub_eq t ht x := integral_shiftPushforwardMap_sub_sq (hB t) (hLaw t ht) x
  integrable_pow_four t ht x :=
    integrable_shiftPushforwardMap_sub_pow_four_of_gaussian (hB t) (hLaw t ht) x
  pow_four_le t ht x := (integral_shiftPushforwardMap_sub_pow_four (hB t) (hLaw t ht) x).le

@[simp]
theorem wesStandingAssumption_shift_σ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℕ → Ω → ℝ} (hB : ∀ t, Measurable (B t)) (hindep : iIndepFun B P)
    {s : ℕ → ℝ} {σBound : ℝ} (hs_nonneg : ∀ t, 0 ≤ s t) (hs_le : ∀ t, s t ≤ σBound)
    (hLaw : ∀ t, 1 ≤ t →
      HasLaw (B t) (ProbabilityTheory.gaussianReal 0 (NNReal.mk (s t ^ 2) (sq_nonneg (s t)))) P) :
    (wesStandingAssumption_shift hB hindep hs_nonneg hs_le hLaw).σ = s := by
  unfold wesStandingAssumption_shift
  rfl

@[simp]
theorem wesStandingAssumption_shift_σBound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℕ → Ω → ℝ} (hB : ∀ t, Measurable (B t)) (hindep : iIndepFun B P)
    {s : ℕ → ℝ} {σBound : ℝ} (hs_nonneg : ∀ t, 0 ≤ s t) (hs_le : ∀ t, s t ≤ σBound)
    (hLaw : ∀ t, 1 ≤ t →
      HasLaw (B t) (ProbabilityTheory.gaussianReal 0 (NNReal.mk (s t ^ 2) (sq_nonneg (s t)))) P) :
    (wesStandingAssumption_shift hB hindep hs_nonneg hs_le hLaw).σBound = σBound := by
  unfold wesStandingAssumption_shift
  rfl

@[simp]
theorem wesStandingAssumption_shift_κ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℕ → Ω → ℝ} (hB : ∀ t, Measurable (B t)) (hindep : iIndepFun B P)
    {s : ℕ → ℝ} {σBound : ℝ} (hs_nonneg : ∀ t, 0 ≤ s t) (hs_le : ∀ t, s t ≤ σBound)
    (hLaw : ∀ t, 1 ≤ t →
      HasLaw (B t) (ProbabilityTheory.gaussianReal 0 (NNReal.mk (s t ^ 2) (sq_nonneg (s t)))) P)
    (t : ℕ) :
    (wesStandingAssumption_shift hB hindep hs_nonneg hs_le hLaw).κ t = 3 * s t ^ 4 := by
  unfold wesStandingAssumption_shift
  rfl

@[simp]
theorem wesStandingAssumption_shift_κBound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℕ → Ω → ℝ} (hB : ∀ t, Measurable (B t)) (hindep : iIndepFun B P)
    {s : ℕ → ℝ} {σBound : ℝ} (hs_nonneg : ∀ t, 0 ≤ s t) (hs_le : ∀ t, s t ≤ σBound)
    (hLaw : ∀ t, 1 ≤ t →
      HasLaw (B t) (ProbabilityTheory.gaussianReal 0 (NNReal.mk (s t ^ 2) (sq_nonneg (s t)))) P) :
    (wesStandingAssumption_shift hB hindep hs_nonneg hs_le hLaw).κBound = 3 * σBound ^ 4 := by
  unfold wesStandingAssumption_shift
  rfl

/-- Infinite-product Gaussian probability measure on `ℕ → ℝ` whose `t`-th coordinate has law
$\mathrm{Normal}(0, s_t^2)$. -/
def gaussianShiftMeasure (s : ℕ → ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi
    (fun t : ℕ ↦ ProbabilityTheory.gaussianReal 0 (NNReal.mk (s t ^ 2) (sq_nonneg (s t))))

theorem gaussianShiftMeasure_def (s : ℕ → ℝ) :
    gaussianShiftMeasure s =
      Measure.infinitePi
        (fun t : ℕ ↦ ProbabilityTheory.gaussianReal 0 (NNReal.mk (s t ^ 2) (sq_nonneg (s t)))) := by
  unfold gaussianShiftMeasure
  rfl

scoped instance instIsProbabilityMeasureGaussianShift (s : ℕ → ℝ) :
    IsProbabilityMeasure (gaussianShiftMeasure s) := by
  rw [gaussianShiftMeasure_def]
  infer_instance

/-- Canonical sequence of random shift maps $\mathcal{E}_t(\omega)(x) = x + \omega(t)$ on
`(ℕ → ℝ, gaussianShiftMeasure s)`. -/
def gaussianShiftMaps (s : ℕ → ℝ) (t : ℕ) : RandomPushforwardMap (gaussianShiftMeasure s) :=
  shiftPushforwardMap (gaussianShiftMeasure s) (measurable_pi_apply t)

@[simp]
theorem gaussianShiftMaps_apply (s : ℕ → ℝ) (t : ℕ) (ω : ℕ → ℝ) (x : ℝ) :
    gaussianShiftMaps s t ω x = x + ω t := by
  unfold gaussianShiftMaps
  rw [shiftPushforwardMap_apply]

/-- Concrete `WesStandingAssumption` on `(ℕ → ℝ, gaussianShiftMeasure s)` for any nonnegative
bounded standard-deviation sequence `0 ≤ s t ≤ σBound`. -/
def gaussianShiftStandingAssumption {s : ℕ → ℝ} {σBound : ℝ}
    (hs_nonneg : ∀ t, 0 ≤ s t) (hs_le : ∀ t, s t ≤ σBound) :
    WesStandingAssumption (gaussianShiftMeasure s) (gaussianShiftMaps s) :=
  wesStandingAssumption_shift
    (fun t ↦ measurable_pi_apply t)
    (by
      rw [gaussianShiftMeasure_def]
      exact ProbabilityTheory.iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x)
        (fun _ ↦ measurable_id))
    hs_nonneg hs_le
    (fun t _ ↦ ⟨(measurable_pi_apply t).aemeasurable, by
      rw [gaussianShiftMeasure_def]
      exact Measure.infinitePi_map_eval
        (fun k ↦ ProbabilityTheory.gaussianReal 0 (NNReal.mk (s k ^ 2) (sq_nonneg (s k)))) t⟩)

@[simp]
theorem gaussianShiftStandingAssumption_σ {s : ℕ → ℝ} {σBound : ℝ}
    (hs_nonneg : ∀ t, 0 ≤ s t) (hs_le : ∀ t, s t ≤ σBound) :
    (gaussianShiftStandingAssumption hs_nonneg hs_le).σ = s := by
  unfold gaussianShiftStandingAssumption
  exact wesStandingAssumption_shift_σ _ _ _ _ _

@[simp]
theorem gaussianShiftStandingAssumption_σBound {s : ℕ → ℝ} {σBound : ℝ}
    (hs_nonneg : ∀ t, 0 ≤ s t) (hs_le : ∀ t, s t ≤ σBound) :
    (gaussianShiftStandingAssumption hs_nonneg hs_le).σBound = σBound := by
  unfold gaussianShiftStandingAssumption
  exact wesStandingAssumption_shift_σBound _ _ _ _ _

@[simp]
theorem gaussianShiftStandingAssumption_κ {s : ℕ → ℝ} {σBound : ℝ}
    (hs_nonneg : ∀ t, 0 ≤ s t) (hs_le : ∀ t, s t ≤ σBound) (t : ℕ) :
    (gaussianShiftStandingAssumption hs_nonneg hs_le).κ t = 3 * s t ^ 4 := by
  unfold gaussianShiftStandingAssumption
  exact wesStandingAssumption_shift_κ _ _ _ _ _ t

@[simp]
theorem gaussianShiftStandingAssumption_κBound {s : ℕ → ℝ} {σBound : ℝ}
    (hs_nonneg : ∀ t, 0 ≤ s t) (hs_le : ∀ t, s t ≤ σBound) :
    (gaussianShiftStandingAssumption hs_nonneg hs_le).κBound = 3 * σBound ^ 4 := by
  unfold gaussianShiftStandingAssumption
  exact wesStandingAssumption_shift_κBound _ _ _ _ _

/-- Infinite-product standard normal measure on `ℕ → ℝ` ($B_t \stackrel{\mathrm{i.i.d.}}{\sim}
\mathrm{Normal}(0, 1)$). -/
def stdShiftMeasure : Measure (ℕ → ℝ) :=
  gaussianShiftMeasure (fun _ ↦ 1)

theorem stdShiftMeasure_def : stdShiftMeasure = gaussianShiftMeasure (fun _ ↦ 1) := by
  unfold stdShiftMeasure
  rfl

scoped instance instIsProbabilityMeasureStdShift : IsProbabilityMeasure stdShiftMeasure := by
  rw [stdShiftMeasure_def]
  infer_instance

/-- Canonical i.i.d. unit-variance Gaussian shift maps $\mathcal{E}_t^{\mathrm{Shift}}(x) = x + B_t$
on `stdShiftMeasure`. -/
def stdShiftMaps : ℕ → RandomPushforwardMap stdShiftMeasure :=
  gaussianShiftMaps (fun _ ↦ 1)

@[simp]
theorem stdShiftMaps_apply (t : ℕ) (ω : ℕ → ℝ) (x : ℝ) :
    stdShiftMaps t ω x = x + ω t := by
  unfold stdShiftMaps
  rw [gaussianShiftMaps_apply]

/-- `WesStandingAssumption` for the unit-variance i.i.d. Gaussian shift process ($s_t = 1$). -/
def stdShiftStandingAssumption : WesStandingAssumption stdShiftMeasure stdShiftMaps :=
  gaussianShiftStandingAssumption (s := fun _ ↦ 1) (σBound := 1)
    (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)

@[simp]
theorem stdShiftStandingAssumption_σ (t : ℕ) : stdShiftStandingAssumption.σ t = 1 := by
  unfold stdShiftStandingAssumption
  rw [gaussianShiftStandingAssumption_σ]

@[simp]
theorem stdShiftStandingAssumption_σBound : stdShiftStandingAssumption.σBound = 1 := by
  unfold stdShiftStandingAssumption
  rw [gaussianShiftStandingAssumption_σBound]

@[simp]
theorem stdShiftStandingAssumption_κ (t : ℕ) : stdShiftStandingAssumption.κ t = 3 := by
  unfold stdShiftStandingAssumption
  rw [gaussianShiftStandingAssumption_κ]
  ring

@[simp]
theorem stdShiftStandingAssumption_κBound : stdShiftStandingAssumption.κBound = 3 := by
  unfold stdShiftStandingAssumption
  rw [gaussianShiftStandingAssumption_κBound]
  ring

/-! ### 3. Random Sine Map (`main.tex:622-627`, `appendix.tex:1002-1041`) -/

/-- Continuous weighted sine perturbation map
$x \mapsto \sum_{j=1}^k w_j \bigl(x - \frac{a}{\pi}\sin(\pi(x - c_j))\bigr)$ in
$C(\mathbb{R}, \mathbb{R})$. -/
def sineMap {k : ℕ} (a : ℝ) (w c : Fin k → ℝ) : C(ℝ, ℝ) :=
  ⟨fun x ↦ ∑ j : Fin k, w j * (x - (a / Real.pi) * Real.sin (Real.pi * (x - c j))), by fun_prop⟩

@[simp]
theorem sineMap_apply {k : ℕ} (a : ℝ) (w c : Fin k → ℝ) (x : ℝ) :
    sineMap a w c x =
      ∑ j : Fin k, w j * (x - (a / Real.pi) * Real.sin (Real.pi * (x - c j))) := by
  unfold sineMap
  rfl

/-- Continuity of `(w, c) ↦ sineMap a w c` into `C(ℝ, ℝ)`. -/
theorem continuous_sineMap {k : ℕ} (a : ℝ) :
    Continuous (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦ sineMap a p.1 p.2) := by
  refine ContinuousMap.continuous_of_continuous_uncurry
    (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦ sineMap a p.1 p.2) ?_
  have heq : Function.uncurry
      (fun (p : (Fin k → ℝ) × (Fin k → ℝ)) x ↦ sineMap a p.1 p.2 x) =
      fun z : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ ↦
        ∑ j : Fin k, z.1.1 j * (z.2 - (a / Real.pi) * Real.sin (Real.pi * (z.2 - z.1.2 j))) :=
    funext fun ⟨p, x⟩ ↦ sineMap_apply a p.1 p.2 x
  rw [heq]
  fun_prop

/-- Borel measurability of `(w, c) ↦ sineMap a w c` into `C(ℝ, ℝ)`. -/
theorem measurable_sineMap {k : ℕ} (a : ℝ) :
    Measurable (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦ sineMap a p.1 p.2) :=
  (continuous_sineMap a).measurable

/-- Displacement identity for `sineMap` when the weights sum to one:
$\mathcal{E}^{\mathrm{Sine}}(x) - x = -\frac{a}{\pi}\sum_{j=1}^k w_j \sin(\pi(x - c_j))$. -/
theorem sineMap_sub_self {k : ℕ} (a : ℝ) {w : Fin k → ℝ} (hw : ∑ j : Fin k, w j = 1)
    (c : Fin k → ℝ) (x : ℝ) :
    sineMap a w c x - x = -(a / Real.pi) * ∑ j : Fin k, w j * Real.sin (Real.pi * (x - c j)) := by
  calc sineMap a w c x - x
      = (∑ j : Fin k, w j * x) -
          ∑ j : Fin k, w j * ((a / Real.pi) * Real.sin (Real.pi * (x - c j))) - x := by
          simp only [sineMap_apply, mul_sub, Finset.sum_sub_distrib]
    _ = (∑ j : Fin k, w j) * x -
          (a / Real.pi) * ∑ j : Fin k, w j * Real.sin (Real.pi * (x - c j)) - x := by
          rw [← Finset.sum_mul, Finset.mul_sum]
          have hsum : (∑ j : Fin k, w j * ((a / Real.pi) * Real.sin (Real.pi * (x - c j)))) =
              ∑ j : Fin k, (a / Real.pi) * (w j * Real.sin (Real.pi * (x - c j))) :=
            Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hsum]
    _ = -(a / Real.pi) * ∑ j : Fin k, w j * Real.sin (Real.pi * (x - c j)) := by
          rw [hw]
          ring

/-- Spatial derivative of `sineMap`:
$\frac{d}{dx}\mathcal{E}^{\mathrm{Sine}}(x) = \sum_{j=1}^k w_j (1 - a \cos(\pi(x - c_j)))$. -/
theorem hasDerivAt_sineMap {k : ℕ} (a : ℝ) (w c : Fin k → ℝ) (x : ℝ) :
    HasDerivAt (sineMap a w c)
      (∑ j : Fin k, w j * (1 - a * Real.cos (Real.pi * (x - c j)))) x := by
  have hterm : ∀ j : Fin k, HasDerivAt
      (fun y ↦ w j * (y - (a / Real.pi) * Real.sin (Real.pi * (y - c j))))
      (w j * (1 - a * Real.cos (Real.pi * (x - c j)))) x := by
    intro j
    have hlin : HasDerivAt (fun y ↦ Real.pi * (y - c j)) Real.pi x := by
      simpa using ((hasDerivAt_id x).sub_const (c j)).const_mul Real.pi
    have hsin : HasDerivAt (fun y ↦ Real.sin (Real.pi * (y - c j)))
        (Real.cos (Real.pi * (x - c j)) * Real.pi) x :=
      hlin.sin
    have hsub : HasDerivAt (fun y ↦ y - (a / Real.pi) * Real.sin (Real.pi * (y - c j)))
        (1 - (a / Real.pi) * (Real.cos (Real.pi * (x - c j)) * Real.pi)) x :=
      (hasDerivAt_id x).sub (hsin.const_mul (a / Real.pi))
    have hpi : (a / Real.pi) * (Real.cos (Real.pi * (x - c j)) * Real.pi) =
        a * Real.cos (Real.pi * (x - c j)) := by
      have hp : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hp]
    rw [hpi] at hsub
    exact hsub.const_mul (w j)
  have heq : (sineMap a w c : ℝ → ℝ) =
      fun y ↦ ∑ j : Fin k, w j * (y - (a / Real.pi) * Real.sin (Real.pi * (y - c j))) :=
    funext (sineMap_apply a w c)
  rw [heq]
  convert HasDerivAt.sum (u := Finset.univ) fun j _ ↦ hterm j using 1
  ext y
  simp

/-- Pointwise lower bound $\sum_{j=1}^k w_j(1 - a \cos(\pi(x - c_j))) \ge 1 - a$ for nonnegative
simplex weights and $a \ge 0$. -/
theorem deriv_sineMap_ge {k : ℕ} {a : ℝ} (ha0 : 0 ≤ a) {w : Fin k → ℝ}
    (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j : Fin k, w j = 1) (c : Fin k → ℝ) (x : ℝ) :
    1 - a ≤ ∑ j : Fin k, w j * (1 - a * Real.cos (Real.pi * (x - c j))) := by
  calc 1 - a
      = (∑ j : Fin k, w j) * (1 - a) := by rw [hw1, one_mul]
    _ = ∑ j : Fin k, w j * (1 - a) := Finset.sum_mul _ _ _
    _ ≤ ∑ j : Fin k, w j * (1 - a * Real.cos (Real.pi * (x - c j))) := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hw0 j)
        have hcos : a * Real.cos (Real.pi * (x - c j)) ≤ a * 1 :=
          mul_le_mul_of_nonneg_left (Real.cos_le_one _) ha0
        linarith

/-- Monotonicity of `sineMap a w c` when `0 ≤ a ≤ 1`, `w_j ≥ 0`, and `∑ w_j = 1`. -/
theorem monotone_sineMap {k : ℕ} {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {w : Fin k → ℝ}
    (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j : Fin k, w j = 1) (c : Fin k → ℝ) :
    Monotone (sineMap a w c) := by
  refine monotone_of_deriv_nonneg (fun x ↦ (hasDerivAt_sineMap a w c x).differentiableAt)
    fun x ↦ ?_
  rw [(hasDerivAt_sineMap a w c x).deriv]
  exact (sub_nonneg.mpr ha1).trans (deriv_sineMap_ge ha0 hw0 hw1 c x)

/-- Strict monotonicity of `sineMap a w c` when `0 ≤ a < 1`, `w_j ≥ 0`, and `∑ w_j = 1`. -/
theorem strictMono_sineMap {k : ℕ} {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {w : Fin k → ℝ}
    (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j : Fin k, w j = 1) (c : Fin k → ℝ) :
    StrictMono (sineMap a w c) := by
  refine strictMono_of_deriv_pos fun x ↦ ?_
  rw [(hasDerivAt_sineMap a w c x).deriv]
  exact (sub_pos.mpr ha1).trans_le (deriv_sineMap_ge ha0 hw0 hw1 c x)

/-- Simplex $\ell^2$-bound: if $w_j \ge 0$ and $\sum_{j=1}^k w_j = 1$, then
$\sum_{j=1}^k w_j^2 \le 1$. -/
theorem sum_sq_le_one_of_simplex {k : ℕ} {w : Fin k → ℝ}
    (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j : Fin k, w j = 1) :
    ∑ j : Fin k, w j ^ 2 ≤ 1 := by
  calc ∑ j : Fin k, w j ^ 2
      ≤ ∑ j : Fin k, w j := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hj_le : w j ≤ 1 := by
          rw [← hw1]
          exact Finset.single_le_sum (fun i _ ↦ hw0 i) (Finset.mem_univ j)
        nlinarith [hw0 j]
    _ = 1 := hw1

private lemma sq_sum_mul_le_sum_mul_sq {k : ℕ} {w : Fin k → ℝ}
    (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j : Fin k, w j = 1) (z : Fin k → ℝ) :
    (∑ j : Fin k, w j * z j) ^ 2 ≤ ∑ j : Fin k, w j * z j ^ 2 := by
  let m := ∑ j : Fin k, w j * z j
  have hnonneg : 0 ≤ ∑ j : Fin k, w j * (z j - m) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw0 j) (sq_nonneg _)
  have hexp : ∑ j : Fin k, w j * (z j - m) ^ 2 = (∑ j : Fin k, w j * z j ^ 2) - m ^ 2 := by
    calc ∑ j : Fin k, w j * (z j - m) ^ 2
        = ∑ j : Fin k, (w j * z j ^ 2 - 2 * m * (w j * z j) + m ^ 2 * w j) := by
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ j : Fin k, w j * z j ^ 2) - 2 * m * (∑ j : Fin k, w j * z j) +
            m ^ 2 * (∑ j : Fin k, w j) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              ← Finset.mul_sum]
      _ = (∑ j : Fin k, w j * z j ^ 2) - m ^ 2 := by
            rw [hw1]
            dsimp only [m]
            ring
  linarith

private lemma pow_four_sum_mul_le_sum_mul_pow_four {k : ℕ} {w : Fin k → ℝ}
    (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j : Fin k, w j = 1) (z : Fin k → ℝ) :
    (∑ j : Fin k, w j * z j) ^ 4 ≤ ∑ j : Fin k, w j * z j ^ 4 := by
  have h1 := sq_sum_mul_le_sum_mul_sq hw0 hw1 z
  have h2 := sq_sum_mul_le_sum_mul_sq hw0 hw1 (fun j ↦ z j ^ 2)
  calc (∑ j : Fin k, w j * z j) ^ 4
      = ((∑ j : Fin k, w j * z j) ^ 2) ^ 2 := by ring
    _ ≤ (∑ j : Fin k, w j * z j ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ ≤ ∑ j : Fin k, w j * (z j ^ 2) ^ 2 := h2
    _ = ∑ j : Fin k, w j * z j ^ 4 := by
        refine Finset.sum_congr rfl fun j _ ↦ by ring

/-! ### 4. Full-Period Uniform Center Integrals (`appendix.tex:1014-1016`) -/

private lemma continuous_sin_pi_sub (x : ℝ) :
    Continuous (fun c : ℝ ↦ Real.sin (Real.pi * (x - c))) :=
  Real.continuous_sin.comp (continuous_const.mul (continuous_const.sub continuous_id))

/-- Full-period first-moment integral:
$\frac{1}{2}\int_{-1}^1 \sin(\pi(x - c))\,dc = 0$. -/
theorem integral_sin_pi_sub (x : ℝ) :
    (1 / 2 : ℝ) * ∫ c in (-1 : ℝ)..1, Real.sin (Real.pi * (x - c)) = 0 := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  let F : ℝ → ℝ := fun c ↦ Real.cos (Real.pi * (x - c)) / Real.pi
  have hderiv : ∀ c ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt F (Real.sin (Real.pi * (x - c))) c := by
    intro c _
    have hlin : HasDerivAt (fun y ↦ Real.pi * (x - y)) (-Real.pi) c := by
      simpa using ((hasDerivAt_const c x).sub (hasDerivAt_id c)).const_mul Real.pi
    have hcos := ((Real.hasDerivAt_cos (Real.pi * (x - c))).comp c hlin).div_const Real.pi
    have hval : -Real.sin (Real.pi * (x - c)) * -Real.pi / Real.pi =
        Real.sin (Real.pi * (x - c)) := by
      field_simp [hp]
    rwa [hval] at hcos
  have hint : IntervalIntegrable (fun c ↦ Real.sin (Real.pi * (x - c))) volume (-1) 1 :=
    (continuous_sin_pi_sub x).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  have hper : Real.pi * (x - (-1)) = Real.pi * (x - 1) + 2 * Real.pi := by ring
  rw [hper, Real.cos_add_two_pi, sub_self, mul_zero]

/-- Full-period second-moment integral:
$\frac{1}{2}\int_{-1}^1 \sin(\pi(x - c))^2\,dc = \frac{1}{2}$. -/
theorem integral_sin_pi_sub_sq (x : ℝ) :
    (1 / 2 : ℝ) * ∫ c in (-1 : ℝ)..1, Real.sin (Real.pi * (x - c)) ^ 2 = 1 / 2 := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  let F : ℝ → ℝ := fun c ↦ c / 2 + Real.sin (2 * Real.pi * (x - c)) / (4 * Real.pi)
  have hderiv : ∀ c ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt F (Real.sin (Real.pi * (x - c)) ^ 2) c := by
    intro c _
    have hlin : HasDerivAt (fun y ↦ 2 * Real.pi * (x - y)) (-(2 * Real.pi)) c := by
      simpa using ((hasDerivAt_const c x).sub (hasDerivAt_id c)).const_mul (2 * Real.pi)
    have hsin := ((Real.hasDerivAt_sin (2 * Real.pi * (x - c))).comp c hlin).div_const
      (4 * Real.pi)
    have hF := ((hasDerivAt_id c).div_const 2).add hsin
    have hval : (1 : ℝ) / 2 + Real.cos (2 * Real.pi * (x - c)) * -(2 * Real.pi) / (4 * Real.pi) =
        Real.sin (Real.pi * (x - c)) ^ 2 := by
      have h2 : 2 * Real.pi * (x - c) = 2 * (Real.pi * (x - c)) := by ring
      rw [h2, Real.cos_two_mul, Real.sin_sq]
      field_simp [hp]
      ring
    rwa [hval] at hF
  have hint : IntervalIntegrable (fun c ↦ Real.sin (Real.pi * (x - c)) ^ 2) volume (-1) 1 :=
    ((continuous_pow 2).comp (continuous_sin_pi_sub x)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  have hper : 2 * Real.pi * (x - (-1)) = (2 * Real.pi * (x - 1) + 2 * Real.pi) + 2 * Real.pi := by
    ring
  rw [hper, Real.sin_add_two_pi, Real.sin_add_two_pi]
  ring

/-- Full-period fourth-moment integral:
$\frac{1}{2}\int_{-1}^1 \sin(\pi(x - c))^4\,dc = \frac{3}{8}$. -/
theorem integral_sin_pi_sub_pow_four (x : ℝ) :
    (1 / 2 : ℝ) * ∫ c in (-1 : ℝ)..1, Real.sin (Real.pi * (x - c)) ^ 4 = 3 / 8 := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  let F : ℝ → ℝ := fun c ↦
    (3 / 8 : ℝ) * c + Real.sin (2 * Real.pi * (x - c)) / (4 * Real.pi) -
      Real.sin (4 * Real.pi * (x - c)) / (32 * Real.pi)
  have hderiv : ∀ c ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt F (Real.sin (Real.pi * (x - c)) ^ 4) c := by
    intro c _
    have hlin2 : HasDerivAt (fun y ↦ 2 * Real.pi * (x - y)) (-(2 * Real.pi)) c := by
      simpa using ((hasDerivAt_const c x).sub (hasDerivAt_id c)).const_mul (2 * Real.pi)
    have hlin4 : HasDerivAt (fun y ↦ 4 * Real.pi * (x - y)) (-(4 * Real.pi)) c := by
      simpa using ((hasDerivAt_const c x).sub (hasDerivAt_id c)).const_mul (4 * Real.pi)
    have hsin2 := ((Real.hasDerivAt_sin (2 * Real.pi * (x - c))).comp c hlin2).div_const
      (4 * Real.pi)
    have hsin4 := ((Real.hasDerivAt_sin (4 * Real.pi * (x - c))).comp c hlin4).div_const
      (32 * Real.pi)
    have hF := (((hasDerivAt_id c).const_mul (3 / 8 : ℝ)).add hsin2).sub hsin4
    have hval : (3 / 8 : ℝ) * 1 +
        Real.cos (2 * Real.pi * (x - c)) * -(2 * Real.pi) / (4 * Real.pi) -
        Real.cos (4 * Real.pi * (x - c)) * -(4 * Real.pi) / (32 * Real.pi) =
        Real.sin (Real.pi * (x - c)) ^ 4 := by
      set u := Real.pi * (x - c)
      have hu2 : 2 * Real.pi * (x - c) = 2 * u := by ring
      have hu4 : 4 * Real.pi * (x - c) = 2 * (2 * u) := by ring
      rw [hu2, hu4, Real.cos_two_mul (2 * u), Real.cos_two_mul u,
        show Real.sin u ^ 4 = (1 - Real.cos u ^ 2) ^ 2 by rw [← Real.sin_sq u]; ring]
      field_simp [hp]
      ring
    rwa [hval] at hF
  have hint : IntervalIntegrable (fun c ↦ Real.sin (Real.pi * (x - c)) ^ 4) volume (-1) 1 :=
    ((continuous_pow 4).comp (continuous_sin_pi_sub x)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  have hper2 : 2 * Real.pi * (x - (-1)) = 2 * Real.pi * (x - 1) + (2 : ℕ) * (2 * Real.pi) := by
    push_cast; ring
  have hper4 : 4 * Real.pi * (x - (-1)) = 4 * Real.pi * (x - 1) + (4 : ℕ) * (2 * Real.pi) := by
    push_cast; ring
  rw [hper2, hper4, Real.sin_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  ring

/-- Fourth-moment bound $\frac{1}{2}\int_{-1}^1 \sin(\pi(x - c))^4\,dc \le 1$. -/
theorem integral_sin_pi_sub_pow_four_le_one (x : ℝ) :
    (1 / 2 : ℝ) * ∫ c in (-1 : ℝ)..1, Real.sin (Real.pi * (x - c)) ^ 4 ≤ 1 := by
  rw [integral_sin_pi_sub_pow_four x]
  norm_num

/-- Agreement between `TauCeti.Probability.uniformMeasure (-1) 1` and normalized Lebesgue measure
`ProbabilityTheory.cond volume (Icc (-1 : ℝ) 1)` on the closed interval `[-1, 1]`. -/
theorem uniformMeasure_neg_one_one_eq_cond_Icc :
    TauCeti.Probability.uniformMeasure (-1) 1 =
      ProbabilityTheory.cond volume (Icc (-1 : ℝ) 1) := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul, ProbabilityTheory.cond,
    Real.volume_Icc, MeasureTheory.restrict_Ioc_eq_restrict_Icc]

/-- Equivalence between `HasLaw C (TauCeti.Probability.uniformMeasure (-1) 1) P` and
`MeasureTheory.pdf.IsUniform C (Icc (-1 : ℝ) 1) P`. -/
theorem hasLaw_uniformMeasure_neg_one_one_iff_isUniform_Icc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {C : Ω → ℝ} :
    HasLaw C (TauCeti.Probability.uniformMeasure (-1) 1) P ↔
      MeasureTheory.pdf.IsUniform C (Icc (-1 : ℝ) 1) P := by
  rw [MeasureTheory.pdf.IsUniform, uniformMeasure_neg_one_one_eq_cond_Icc]

/-- Expectation against a $\mathrm{Uniform}(-1, 1)$ random variable equals the normalized interval
integral $\frac{1}{2}\int_{-1}^1 f(c)\,dc$. -/
theorem integral_comp_of_hasLaw_uniformMeasure_neg_one_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {C : Ω → ℝ}
    (hC : HasLaw C (TauCeti.Probability.uniformMeasure (-1) 1) P)
    {f : ℝ → ℝ} (hf : AEStronglyMeasurable f (TauCeti.Probability.uniformMeasure (-1) 1)) :
    ∫ ω, f (C ω) ∂P = (1 / 2 : ℝ) * ∫ c in (-1 : ℝ)..1, f c := by
  have hcomp := hC.integral_comp hf
  simp only [Function.comp_def] at hcomp
  rw [hcomp,
    TauCeti.Probability.integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1) f]
  norm_num

theorem integral_sin_pi_sub_of_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {C : Ω → ℝ} (hC : HasLaw C (TauCeti.Probability.uniformMeasure (-1) 1) P) (x : ℝ) :
    ∫ ω, Real.sin (Real.pi * (x - C ω)) ∂P = 0 := by
  rw [integral_comp_of_hasLaw_uniformMeasure_neg_one_one hC
    (continuous_sin_pi_sub x).aestronglyMeasurable]
  exact integral_sin_pi_sub x

theorem integral_sin_pi_sub_sq_of_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {C : Ω → ℝ} (hC : HasLaw C (TauCeti.Probability.uniformMeasure (-1) 1) P) (x : ℝ) :
    ∫ ω, Real.sin (Real.pi * (x - C ω)) ^ 2 ∂P = 1 / 2 := by
  rw [integral_comp_of_hasLaw_uniformMeasure_neg_one_one hC
    (by fun_prop : Continuous fun c ↦ Real.sin (Real.pi * (x - c)) ^ 2).aestronglyMeasurable]
  exact integral_sin_pi_sub_sq x

theorem integral_sin_pi_sub_pow_four_of_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {C : Ω → ℝ} (hC : HasLaw C (TauCeti.Probability.uniformMeasure (-1) 1) P) (x : ℝ) :
    ∫ ω, Real.sin (Real.pi * (x - C ω)) ^ 4 ∂P = 3 / 8 := by
  rw [integral_comp_of_hasLaw_uniformMeasure_neg_one_one hC
    (by fun_prop : Continuous fun c ↦ Real.sin (Real.pi * (x - c)) ^ 4).aestronglyMeasurable]
  exact integral_sin_pi_sub_pow_four x

/-! ### 5. Random Sine Pushforward Map and `WesStandingAssumption` (`appendix.tex:1019-1040`) -/

/-- Random sine pushforward map $\mathcal{E}^{\mathrm{Sine}}(\omega) =
\mathrm{sineMap}\,a\,(W(\omega))\,(C(\omega))$ associated with measurable simplex weights `W` and
random centers `C` for $0 \le a \le 1$. -/
def sinePushforwardMap {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k : ℕ} {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {W C : Ω → Fin k → ℝ} (hW : Measurable W) (hC : Measurable C)
    (hW_simplex : ∀ᵐ ω ∂P, (∀ j, 0 ≤ W ω j) ∧ ∑ j : Fin k, W ω j = 1) :
    RandomPushforwardMap P where
  σAlg := MeasurableSpace.comap (fun ω ↦ (W ω, C ω)) inferInstance
  σAlg_le := (hW.prodMk hC).comap_le
  map ω := sineMap a (W ω) (C ω)
  measurable_map := by
    let mWC := MeasurableSpace.comap (fun ω ↦ (W ω, C ω)) inferInstance
    have hWC : @Measurable Ω ((Fin k → ℝ) × (Fin k → ℝ)) mWC inferInstance
        (fun ω ↦ (W ω, C ω)) := measurable_iff_comap_le.2 le_rfl
    have hcont : Continuous (fun q : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ ↦
        sineMap a q.1.1 q.1.2 q.2) :=
      continuous_eval.comp (((continuous_sineMap a).comp continuous_fst).prodMk continuous_snd)
    exact hcont.measurable.comp (Measurable.prodMk (m := mWC.prod inferInstance)
      (hWC.comp (@measurable_fst Ω ℝ mWC inferInstance)) (@measurable_snd Ω ℝ mWC inferInstance))
  ae_monotone := hW_simplex.mono fun ω ⟨hw0, hw1⟩ ↦ monotone_sineMap ha0 ha1 hw0 hw1 (C ω)

@[simp]
theorem sinePushforwardMap_map {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k : ℕ} {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {W C : Ω → Fin k → ℝ} (hW : Measurable W) (hC : Measurable C)
    (hW_simplex : ∀ᵐ ω ∂P, (∀ j, 0 ≤ W ω j) ∧ ∑ j : Fin k, W ω j = 1) (ω : Ω) :
    (sinePushforwardMap P ha0 ha1 hW hC hW_simplex).map ω = sineMap a (W ω) (C ω) := by
  unfold sinePushforwardMap
  rfl

theorem sinePushforwardMap_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k : ℕ} {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {W C : Ω → Fin k → ℝ} (hW : Measurable W) (hC : Measurable C)
    (hW_simplex : ∀ᵐ ω ∂P, (∀ j, 0 ≤ W ω j) ∧ ∑ j : Fin k, W ω j = 1) (ω : Ω) (x : ℝ) :
    sinePushforwardMap P ha0 ha1 hW hC hW_simplex ω x = sineMap a (W ω) (C ω) x := by
  rw [sinePushforwardMap_map]

private lemma ae_norm_weight_le_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k : ℕ}
    {W : Ω → Fin k → ℝ}
    (hW_simplex : ∀ᵐ ω ∂P, (∀ j, 0 ≤ W ω j) ∧ ∑ j : Fin k, W ω j = 1) (j : Fin k) :
    ∀ᵐ ω ∂P, ‖W ω j‖ ≤ 1 := by
  filter_upwards [hW_simplex] with ω ⟨hw0, hw1⟩
  rw [Real.norm_of_nonneg (hw0 j), ← hw1]
  exact Finset.single_le_sum (fun i _ ↦ hw0 i) (Finset.mem_univ j)

private lemma integrable_weight_of_simplex {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {k : ℕ} {W : Ω → Fin k → ℝ} (hW : Measurable W)
    (hW_simplex : ∀ᵐ ω ∂P, (∀ j, 0 ≤ W ω j) ∧ ∑ j : Fin k, W ω j = 1) (j : Fin k) :
    Integrable (fun ω ↦ W ω j) P :=
  Integrable.of_bound ((measurable_pi_apply j).comp hW).aestronglyMeasurable 1
    (ae_norm_weight_le_one hW_simplex j)

private lemma integrable_weight_mul_of_simplex {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {k : ℕ} {W : Ω → Fin k → ℝ} (hW : Measurable W)
    (hW_simplex : ∀ᵐ ω ∂P, (∀ j, 0 ≤ W ω j) ∧ ∑ j : Fin k, W ω j = 1) (j l : Fin k) :
    Integrable (fun ω ↦ W ω j * W ω l) P := by
  refine Integrable.of_bound
    (((measurable_pi_apply j).comp hW).mul ((measurable_pi_apply l).comp hW)).aestronglyMeasurable
    1 ?_
  filter_upwards [ae_norm_weight_le_one hW_simplex j, ae_norm_weight_le_one hW_simplex l] with ω
    hj hl
  rw [norm_mul]
  exact (mul_le_mul hj hl (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- Zero-mean displacement $\mathbb{E}[\mathcal{E}^{\mathrm{Sine}}(x) - x] = 0$ when `W` is
independent of `C` and each center `C · j` has law $\mathrm{Uniform}(-1, 1)$. -/
theorem integral_sinePushforwardMap_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {W C : Ω → Fin k → ℝ} (hW : Measurable W) (hC : Measurable C)
    (hW_simplex : ∀ᵐ ω ∂P, (∀ j, 0 ≤ W ω j) ∧ ∑ j : Fin k, W ω j = 1)
    (hWC_indep : IndepFun W C P)
    (hC_law : ∀ j : Fin k, HasLaw (fun ω ↦ C ω j) (TauCeti.Probability.uniformMeasure (-1) 1) P)
    (x : ℝ) :
    ∫ ω, (sinePushforwardMap P ha0 ha1 hW hC hW_simplex ω x - x) ∂P = 0 := by
  have hsin_meas : Measurable (fun c : ℝ ↦ Real.sin (Real.pi * (x - c))) :=
    (continuous_sin_pi_sub x).measurable
  let Z : Fin k → Ω → ℝ := fun j ω ↦ Real.sin (Real.pi * (x - C ω j))
  have hZ_meas : ∀ j : Fin k, Measurable (Z j) :=
    fun j ↦ hsin_meas.comp ((measurable_pi_apply j).comp hC)
  have hae : (fun ω ↦ sinePushforwardMap P ha0 ha1 hW hC hW_simplex ω x - x) =ᵐ[P]
      fun ω ↦ -(a / Real.pi) * ∑ j : Fin k, W ω j * Z j ω := by
    filter_upwards [hW_simplex] with ω ⟨_, hw1⟩
    exact sineMap_sub_self a hw1 (C ω) x
  rw [integral_congr_ae hae, integral_const_mul]
  have hint_term : ∀ j : Fin k, Integrable (fun ω ↦ W ω j * Z j ω) P := by
    intro j
    have hind_j : IndepFun (fun ω ↦ W ω j) (Z j) P :=
      hWC_indep.comp (φ := fun w : Fin k → ℝ ↦ w j)
        (ψ := fun c : Fin k → ℝ ↦ Real.sin (Real.pi * (x - c j)))
        (measurable_pi_apply j) (hsin_meas.comp (measurable_pi_apply j))
    have hZ_int : Integrable (Z j) P :=
      Integrable.of_bound (hZ_meas j).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ by
          simpa [Real.norm_eq_abs] using Real.abs_sin_le_one (Real.pi * (x - C ω j)))
    exact hind_j.integrable_mul (integrable_weight_of_simplex hW hW_simplex j) hZ_int
  rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ hint_term j]
  have hzero : ∀ j : Fin k, ∫ ω, W ω j * Z j ω ∂P = 0 := by
    intro j
    have hind_j : IndepFun (fun ω ↦ W ω j) (Z j) P :=
      hWC_indep.comp (φ := fun w : Fin k → ℝ ↦ w j)
        (ψ := fun c : Fin k → ℝ ↦ Real.sin (Real.pi * (x - c j)))
        (measurable_pi_apply j) (hsin_meas.comp (measurable_pi_apply j))
    rw [hind_j.integral_fun_mul_eq_mul_integral
      ((measurable_pi_apply j).comp hW).aestronglyMeasurable (hZ_meas j).aestronglyMeasurable,
      integral_sin_pi_sub_of_uniform (hC_law j) x, mul_zero]
  simp [hzero]

/-- Exact second displacement moment
$\mathbb{E}[(\mathcal{E}^{\mathrm{Sine}}(x) - x)^2] =
\frac{a^2}{2\pi^2}\mathbb{E}\bigl[\sum_{j=1}^k W_j^2\bigr]$ when `W` is independent of `C` and
the centers `C · j` are i.i.d. $\mathrm{Uniform}(-1, 1)$. -/
theorem integral_sinePushforwardMap_sub_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {W C : Ω → Fin k → ℝ} (hW : Measurable W) (hC : Measurable C)
    (hW_simplex : ∀ᵐ ω ∂P, (∀ j, 0 ≤ W ω j) ∧ ∑ j : Fin k, W ω j = 1)
    (hWC_indep : IndepFun W C P)
    (hC_indep : iIndepFun (fun j ω ↦ C ω j) P)
    (hC_law : ∀ j : Fin k, HasLaw (fun ω ↦ C ω j) (TauCeti.Probability.uniformMeasure (-1) 1) P)
    (x : ℝ) :
    ∫ ω, (sinePushforwardMap P ha0 ha1 hW hC hW_simplex ω x - x) ^ 2 ∂P =
      (a ^ 2 / (2 * Real.pi ^ 2)) * ∫ ω, (∑ j : Fin k, W ω j ^ 2) ∂P := by
  have hsin_meas : Measurable (fun c : ℝ ↦ Real.sin (Real.pi * (x - c))) :=
    (continuous_sin_pi_sub x).measurable
  let Z : Fin k → Ω → ℝ := fun j ω ↦ Real.sin (Real.pi * (x - C ω j))
  have hZ_meas : ∀ j : Fin k, Measurable (Z j) :=
    fun j ↦ hsin_meas.comp ((measurable_pi_apply j).comp hC)
  have hae : (fun ω ↦ (sinePushforwardMap P ha0 ha1 hW hC hW_simplex ω x - x) ^ 2) =ᵐ[P]
      fun ω ↦ (a / Real.pi) ^ 2 *
        ∑ j : Fin k, ∑ l : Fin k, (W ω j * W ω l) * (Z j ω * Z l ω) := by
    filter_upwards [hW_simplex] with ω ⟨_, hw1⟩
    rw [sinePushforwardMap_apply, sineMap_sub_self a hw1 (C ω) x, mul_pow, neg_sq,
      sq (∑ j : Fin k, W ω j * Real.sin (Real.pi * (x - C ω j))), Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by
      dsimp only [Z]
      ring
  rw [integral_congr_ae hae, integral_const_mul]
  have hint_pair : ∀ j l : Fin k, Integrable (fun ω ↦ (W ω j * W ω l) * (Z j ω * Z l ω)) P := by
    intro j l
    have hind_jl : IndepFun (fun ω ↦ W ω j * W ω l) (fun ω ↦ Z j ω * Z l ω) P :=
      hWC_indep.comp (φ := fun w : Fin k → ℝ ↦ w j * w l)
        (ψ := fun c : Fin k → ℝ ↦
          Real.sin (Real.pi * (x - c j)) * Real.sin (Real.pi * (x - c l)))
        ((measurable_pi_apply j).mul (measurable_pi_apply l))
        ((hsin_meas.comp (measurable_pi_apply j)).mul (hsin_meas.comp (measurable_pi_apply l)))
    have hZZ_int : Integrable (fun ω ↦ Z j ω * Z l ω) P :=
      Integrable.of_bound ((hZ_meas j).mul (hZ_meas l)).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
            (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
    exact hind_jl.integrable_mul (integrable_weight_mul_of_simplex hW hW_simplex j l) hZZ_int
  rw [MeasureTheory.integral_finsetSum _ fun j _ ↦
    MeasureTheory.integrable_finsetSum _ fun l _ ↦ hint_pair j l]
  have hrow : ∀ j : Fin k, ∫ ω, (∑ l : Fin k, (W ω j * W ω l) * (Z j ω * Z l ω)) ∂P =
      (1 / 2 : ℝ) * ∫ ω, W ω j ^ 2 ∂P := by
    intro j
    rw [MeasureTheory.integral_finsetSum _ fun l _ ↦ hint_pair j l]
    have hterm : ∀ l : Fin k, ∫ ω, (W ω j * W ω l) * (Z j ω * Z l ω) ∂P =
        if l = j then (1 / 2 : ℝ) * ∫ ω, W ω j ^ 2 ∂P else 0 := by
      intro l
      have hind_jl : IndepFun (fun ω ↦ W ω j * W ω l) (fun ω ↦ Z j ω * Z l ω) P :=
        hWC_indep.comp (φ := fun w : Fin k → ℝ ↦ w j * w l)
          (ψ := fun c : Fin k → ℝ ↦
            Real.sin (Real.pi * (x - c j)) * Real.sin (Real.pi * (x - c l)))
          ((measurable_pi_apply j).mul (measurable_pi_apply l))
          ((hsin_meas.comp (measurable_pi_apply j)).mul (hsin_meas.comp (measurable_pi_apply l)))
      rw [hind_jl.integral_fun_mul_eq_mul_integral
        (((measurable_pi_apply j).comp hW).mul
          ((measurable_pi_apply l).comp hW)).aestronglyMeasurable
        ((hZ_meas j).mul (hZ_meas l)).aestronglyMeasurable]
      split_ifs with hlj
      · subst hlj
        have hsqZ : ∫ ω, Z l ω * Z l ω ∂P = 1 / 2 := by
          simpa [sq, Z] using integral_sin_pi_sub_sq_of_uniform (hC_law l) x
        have hsqW : (fun ω ↦ W ω l * W ω l) = fun ω ↦ W ω l ^ 2 := funext fun _ ↦ (sq _).symm
        rw [hsqZ, hsqW]
        ring
      · have hind_Z : IndepFun (Z j) (Z l) P :=
          (hC_indep.indepFun (Ne.symm hlj)).comp hsin_meas hsin_meas
        rw [hind_Z.integral_fun_mul_eq_mul_integral (hZ_meas j).aestronglyMeasurable
          (hZ_meas l).aestronglyMeasurable,
          integral_sin_pi_sub_of_uniform (hC_law j) x, zero_mul, mul_zero]
    rw [Finset.sum_congr rfl fun l _ ↦ hterm l, Finset.sum_ite_eq' Finset.univ j]
    simp
  simp_rw [hrow, ← Finset.mul_sum]
  rw [← MeasureTheory.integral_finsetSum _ fun j _ ↦ by
    simpa [sq] using integrable_weight_mul_of_simplex hW hW_simplex j j]
  ring

/-- Uniform upper bound $\mathbb{E}[(\mathcal{E}^{\mathrm{Sine}}(x) - x)^2] \le
\frac{a^2}{2\pi^2}$ on the spatial variance of `sinePushforwardMap`. -/
theorem integral_sinePushforwardMap_sub_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {W C : Ω → Fin k → ℝ} (hW : Measurable W) (hC : Measurable C)
    (hW_simplex : ∀ᵐ ω ∂P, (∀ j, 0 ≤ W ω j) ∧ ∑ j : Fin k, W ω j = 1)
    (hWC_indep : IndepFun W C P)
    (hC_indep : iIndepFun (fun j ω ↦ C ω j) P)
    (hC_law : ∀ j : Fin k, HasLaw (fun ω ↦ C ω j) (TauCeti.Probability.uniformMeasure (-1) 1) P)
    (x : ℝ) :
    ∫ ω, (sinePushforwardMap P ha0 ha1 hW hC hW_simplex ω x - x) ^ 2 ∂P ≤
      a ^ 2 / (2 * Real.pi ^ 2) := by
  rw [integral_sinePushforwardMap_sub_sq ha0 ha1 hW hC hW_simplex hWC_indep hC_indep hC_law x]
  have hint_sum : Integrable (fun ω ↦ ∑ j : Fin k, W ω j ^ 2) P :=
    MeasureTheory.integrable_finsetSum _ fun j _ ↦ by
      simpa [sq] using integrable_weight_mul_of_simplex hW hW_simplex j j
  have hle_one : ∫ ω, (∑ j : Fin k, W ω j ^ 2) ∂P ≤ 1 := by
    calc ∫ ω, (∑ j : Fin k, W ω j ^ 2) ∂P
        ≤ ∫ _, (1 : ℝ) ∂P := integral_mono_ae hint_sum (integrable_const 1)
            (hW_simplex.mono fun ω ⟨hw0, hw1⟩ ↦ sum_sq_le_one_of_simplex hw0 hw1)
      _ = 1 := by simp
  calc (a ^ 2 / (2 * Real.pi ^ 2)) * ∫ ω, (∑ j : Fin k, W ω j ^ 2) ∂P
      ≤ (a ^ 2 / (2 * Real.pi ^ 2)) * 1 :=
        mul_le_mul_of_nonneg_left hle_one (by positivity)
    _ = a ^ 2 / (2 * Real.pi ^ 2) := mul_one _

/-- Fourth-moment integrability of $\mathcal{E}^{\mathrm{Sine}}(x) - x$. -/
theorem integrable_sinePushforwardMap_sub_pow_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {k : ℕ} {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {W C : Ω → Fin k → ℝ} (hW : Measurable W) (hC : Measurable C)
    (hW_simplex : ∀ᵐ ω ∂P, (∀ j, 0 ≤ W ω j) ∧ ∑ j : Fin k, W ω j = 1) (x : ℝ) :
    Integrable (fun ω ↦ (sinePushforwardMap P ha0 ha1 hW hC hW_simplex ω x - x) ^ 4) P := by
  have hmeas : Measurable (fun ω ↦ (sinePushforwardMap P ha0 ha1 hW hC hW_simplex ω x - x) ^ 4) :=
    (((sinePushforwardMap P ha0 ha1 hW hC hW_simplex).measurable_eval x).sub
      measurable_const).pow_const 4
  refine Integrable.of_bound hmeas.aestronglyMeasurable ((a / Real.pi) ^ 4) ?_
  filter_upwards [hW_simplex] with ω ⟨hw0, hw1⟩
  rw [sinePushforwardMap_apply, sineMap_sub_self a hw1 (C ω) x, Real.norm_of_nonneg (by positivity),
    mul_pow, neg_pow (a / Real.pi) 4]
  have heven : (-1 : ℝ) ^ 4 = 1 := by norm_num
  rw [heven, one_mul]
  have hjensen := pow_four_sum_mul_le_sum_mul_pow_four hw0 hw1
    (fun j ↦ Real.sin (Real.pi * (x - C ω j)))
  have hsin_le : ∑ j : Fin k, W ω j * Real.sin (Real.pi * (x - C ω j)) ^ 4 ≤ 1 := by
    calc ∑ j : Fin k, W ω j * Real.sin (Real.pi * (x - C ω j)) ^ 4
        ≤ ∑ j : Fin k, W ω j * 1 := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hw0 j)
          have habs : |Real.sin (Real.pi * (x - C ω j))| ≤ 1 := Real.abs_sin_le_one _
          calc Real.sin (Real.pi * (x - C ω j)) ^ 4
              = |Real.sin (Real.pi * (x - C ω j))| ^ 4 := by
                rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
            _ ≤ 1 ^ 4 := pow_le_pow_left₀ (abs_nonneg _) habs 4
            _ = 1 := one_pow 4
      _ = 1 := by simpa using hw1
  calc (a / Real.pi) ^ 4 * (∑ j : Fin k, W ω j * Real.sin (Real.pi * (x - C ω j))) ^ 4
      ≤ (a / Real.pi) ^ 4 * 1 :=
        mul_le_mul_of_nonneg_left (hjensen.trans hsin_le) (by positivity)
    _ = (a / Real.pi) ^ 4 := mul_one _

/-- Uniform fourth-moment bound
$\mathbb{E}[(\mathcal{E}^{\mathrm{Sine}}(x) - x)^4] \le \frac{3}{8}(a / \pi)^4 \le (a / \pi)^4$
for `sinePushforwardMap`. -/
theorem integral_sinePushforwardMap_sub_pow_four_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {W C : Ω → Fin k → ℝ} (hW : Measurable W) (hC : Measurable C)
    (hW_simplex : ∀ᵐ ω ∂P, (∀ j, 0 ≤ W ω j) ∧ ∑ j : Fin k, W ω j = 1)
    (hWC_indep : IndepFun W C P)
    (hC_law : ∀ j : Fin k, HasLaw (fun ω ↦ C ω j) (TauCeti.Probability.uniformMeasure (-1) 1) P)
    (x : ℝ) :
    ∫ ω, (sinePushforwardMap P ha0 ha1 hW hC hW_simplex ω x - x) ^ 4 ∂P ≤
      (a / Real.pi) ^ 4 := by
  have hsin4_meas : Measurable (fun c : ℝ ↦ Real.sin (Real.pi * (x - c)) ^ 4) :=
    (by fun_prop : Continuous fun c ↦ Real.sin (Real.pi * (x - c)) ^ 4).measurable
  let Z4 : Fin k → Ω → ℝ := fun j ω ↦ Real.sin (Real.pi * (x - C ω j)) ^ 4
  have hZ4_meas : ∀ j : Fin k, Measurable (Z4 j) :=
    fun j ↦ hsin4_meas.comp ((measurable_pi_apply j).comp hC)
  have hint_rhs_term : ∀ j : Fin k, Integrable (fun ω ↦ W ω j * Z4 j ω) P := by
    intro j
    have hind_j : IndepFun (fun ω ↦ W ω j) (Z4 j) P :=
      hWC_indep.comp (φ := fun w : Fin k → ℝ ↦ w j)
        (ψ := fun c : Fin k → ℝ ↦ Real.sin (Real.pi * (x - c j)) ^ 4)
        (measurable_pi_apply j) (hsin4_meas.comp (measurable_pi_apply j))
    have hZ4_int : Integrable (Z4 j) P :=
      Integrable.of_bound (hZ4_meas j).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          calc Real.sin (Real.pi * (x - C ω j)) ^ 4
              = |Real.sin (Real.pi * (x - C ω j))| ^ 4 := by
                rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
            _ ≤ 1 ^ 4 := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one _) 4
            _ = 1 := one_pow 4)
    exact hind_j.integrable_mul (integrable_weight_of_simplex hW hW_simplex j) hZ4_int
  have hpointwise : ∀ᵐ ω ∂P,
      (sinePushforwardMap P ha0 ha1 hW hC hW_simplex ω x - x) ^ 4 ≤
        (a / Real.pi) ^ 4 * ∑ j : Fin k, W ω j * Z4 j ω := by
    filter_upwards [hW_simplex] with ω ⟨hw0, hw1⟩
    rw [sinePushforwardMap_apply, sineMap_sub_self a hw1 (C ω) x, mul_pow,
      neg_pow (a / Real.pi) 4, show (-1 : ℝ) ^ 4 = 1 by norm_num, one_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_four_sum_mul_le_sum_mul_pow_four hw0 hw1 (fun j ↦ Real.sin (Real.pi * (x - C ω j))))
      (by positivity)
  have hstep1 : ∫ ω, (sinePushforwardMap P ha0 ha1 hW hC hW_simplex ω x - x) ^ 4 ∂P ≤
      ∫ ω, ((a / Real.pi) ^ 4 * ∑ j : Fin k, W ω j * Z4 j ω) ∂P :=
    integral_mono_ae (integrable_sinePushforwardMap_sub_pow_four ha0 ha1 hW hC hW_simplex x)
      ((MeasureTheory.integrable_finsetSum _ fun j _ ↦ hint_rhs_term j).const_mul _) hpointwise
  have hstep2 : ∫ ω, ((a / Real.pi) ^ 4 * ∑ j : Fin k, W ω j * Z4 j ω) ∂P =
      (3 / 8 : ℝ) * (a / Real.pi) ^ 4 := by
    rw [integral_const_mul, MeasureTheory.integral_finsetSum _ fun j _ ↦ hint_rhs_term j]
    have hterm : ∀ j : Fin k, ∫ ω, W ω j * Z4 j ω ∂P = (3 / 8 : ℝ) * ∫ ω, W ω j ∂P := by
      intro j
      have hind_j : IndepFun (fun ω ↦ W ω j) (Z4 j) P :=
        hWC_indep.comp (φ := fun w : Fin k → ℝ ↦ w j)
          (ψ := fun c : Fin k → ℝ ↦ Real.sin (Real.pi * (x - c j)) ^ 4)
          (measurable_pi_apply j) (hsin4_meas.comp (measurable_pi_apply j))
      rw [hind_j.integral_fun_mul_eq_mul_integral
        ((measurable_pi_apply j).comp hW).aestronglyMeasurable (hZ4_meas j).aestronglyMeasurable,
        integral_sin_pi_sub_pow_four_of_uniform (hC_law j) x]
      ring
    simp_rw [hterm, ← Finset.mul_sum,
      ← MeasureTheory.integral_finsetSum _ fun j _ ↦ integrable_weight_of_simplex hW hW_simplex j]
    have hint_w1 : ∫ ω, (∑ j : Fin k, W ω j) ∂P = 1 := by
      rw [integral_congr_ae (hW_simplex.mono fun _ h ↦ h.2)]
      simp
    rw [hint_w1]
    ring
  calc ∫ ω, (sinePushforwardMap P ha0 ha1 hW hC hW_simplex ω x - x) ^ 4 ∂P
      ≤ (3 / 8 : ℝ) * (a / Real.pi) ^ 4 := hstep1.trans_eq hstep2
    _ ≤ 1 * (a / Real.pi) ^ 4 :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = (a / Real.pi) ^ 4 := one_mul _

/-- Construction of `WesStandingAssumption` for an independent sequence of random sine maps
$\mathcal{E}_t^{\mathrm{Sine}}$ with $0 < a \le 1$, a.s. simplex weights $W_t$, and i.i.d.
$\mathrm{Uniform}(-1, 1)$ centers $C_{t, j}$ independent of $W_t$. -/
def wesStandingAssumption_sine {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k : ℕ}
    {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    {W C : ℕ → Ω → Fin k → ℝ} (hW : ∀ t, Measurable (W t)) (hC : ∀ t, Measurable (C t))
    (hW_simplex : ∀ t, ∀ᵐ ω ∂P, (∀ j, 0 ≤ W t ω j) ∧ ∑ j : Fin k, W t ω j = 1)
    (hindep_time : iIndepFun (fun t ω ↦ (W t ω, C t ω)) P)
    (hWC_indep : ∀ t, 1 ≤ t → IndepFun (W t) (C t) P)
    (hC_indep : ∀ t, 1 ≤ t → iIndepFun (fun j ω ↦ C t ω j) P)
    (hC_law : ∀ t, 1 ≤ t → ∀ j : Fin k,
      HasLaw (fun ω ↦ C t ω j) (TauCeti.Probability.uniformMeasure (-1) 1) P) :
    WesStandingAssumption P
      (fun t ↦ sinePushforwardMap P ha0.le ha1 (hW t) (hC t) (hW_simplex t)) := by
  have : IsProbabilityMeasure P := hindep_time.isProbabilityMeasure
  refine
    { σ := fun t ↦ Real.sqrt ((a ^ 2 / (2 * Real.pi ^ 2)) * ∫ ω, (∑ j : Fin k, W t ω j ^ 2) ∂P)
      σBound := Real.sqrt (a ^ 2 / (2 * Real.pi ^ 2))
      κ := fun _ ↦ (a / Real.pi) ^ 4
      κBound := (a / Real.pi) ^ 4
      σ_nonneg := fun _ ↦ Real.sqrt_nonneg _
      σ_le_σBound := fun t ↦ by
        apply Real.sqrt_le_sqrt
        have hint_sum : Integrable (fun ω ↦ ∑ j : Fin k, W t ω j ^ 2) P :=
          MeasureTheory.integrable_finsetSum _ fun j _ ↦ by
            simpa [sq] using integrable_weight_mul_of_simplex (hW t) (hW_simplex t) j j
        have hle_one : ∫ ω, (∑ j : Fin k, W t ω j ^ 2) ∂P ≤ 1 := by
          calc ∫ ω, (∑ j : Fin k, W t ω j ^ 2) ∂P
              ≤ ∫ _, (1 : ℝ) ∂P := integral_mono_ae hint_sum (integrable_const 1)
                  ((hW_simplex t).mono fun ω ⟨hw0, hw1⟩ ↦ sum_sq_le_one_of_simplex hw0 hw1)
            _ = 1 := by simp
        exact (mul_le_mul_of_nonneg_left hle_one (by positivity)).trans_eq (mul_one _)
      κ_le_κBound := fun _ ↦ le_rfl
      indep := hindep_time.iIndep
      mean_sub_eq_zero := fun t ht x ↦
        integral_sinePushforwardMap_sub ha0.le ha1 (hW t) (hC t) (hW_simplex t)
          (hWC_indep t ht) (hC_law t ht) x
      sq_sub_eq := fun t ht x ↦ by
        have hnonneg : 0 ≤ (a ^ 2 / (2 * Real.pi ^ 2)) *
            ∫ ω, (∑ j : Fin k, W t ω j ^ 2) ∂P :=
          mul_nonneg (by positivity)
            (integral_nonneg fun ω ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
        rw [Real.sq_sqrt hnonneg]
        exact integral_sinePushforwardMap_sub_sq ha0.le ha1 (hW t) (hC t) (hW_simplex t)
          (hWC_indep t ht) (hC_indep t ht) (hC_law t ht) x
      integrable_pow_four := fun t _ x ↦
        integrable_sinePushforwardMap_sub_pow_four ha0.le ha1 (hW t) (hC t) (hW_simplex t) x
      pow_four_le := fun t ht x ↦
        integral_sinePushforwardMap_sub_pow_four_le ha0.le ha1 (hW t) (hC t) (hW_simplex t)
          (hWC_indep t ht) (hC_law t ht) x }

/-! ### 6. Concrete `Measure.infinitePi` Realization for the Sine Map (`k = 3, a = 3 / 10`) -/

/-- Normalization of positive vectors in `Fin k → ℝ` onto the open probability simplex, defaulting
to uniform weights `(k : ℝ)⁻¹` off the positive orthant. -/
def normalizeSimplex (k : ℕ) (u : Fin k → ℝ) : Fin k → ℝ := by
  classical
  exact if ∀ j : Fin k, 0 < u j then fun j ↦ u j / ∑ i : Fin k, u i else fun _ ↦ (k : ℝ)⁻¹

theorem measurable_normalizeSimplex (k : ℕ) :
    Measurable (normalizeSimplex k) := by
  classical
  have hset : MeasurableSet {u : Fin k → ℝ | ∀ j : Fin k, 0 < u j} := by
    have heq : {u : Fin k → ℝ | ∀ j : Fin k, 0 < u j} =
        ⋂ j : Fin k, {u : Fin k → ℝ | 0 < u j} := by
      ext u
      simp
    rw [heq]
    exact MeasurableSet.iInter fun j ↦
      measurableSet_lt measurable_const (measurable_pi_apply j)
  have hf : Measurable (fun u : Fin k → ℝ ↦ fun j : Fin k ↦ u j / ∑ i : Fin k, u i) :=
    Measurable.of_eval fun j ↦
      (measurable_pi_apply j).div
        (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
  exact Measurable.ite hset hf measurable_const

theorem normalizeSimplex_pos_and_sum_eq_one (k : ℕ) [NeZero k] (u : Fin k → ℝ) :
    (∀ j : Fin k, 0 < normalizeSimplex k u j) ∧ ∑ j : Fin k, normalizeSimplex k u j = 1 := by
  classical
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  rw [normalizeSimplex]
  split_ifs with hpos
  · have hsum_pos : 0 < ∑ i : Fin k, u i :=
      Finset.sum_pos (fun i _ ↦ hpos i) Finset.univ_nonempty
    refine ⟨fun j ↦ div_pos (hpos j) hsum_pos, ?_⟩
    rw [← Finset.sum_div, div_self hsum_pos.ne']
  · refine ⟨fun _ ↦ inv_pos.mpr hk_pos, ?_⟩
    simp [hk_pos.ne']

/-- Probability measure on `Fin k → ℝ` of random positive weights normalized to sum to one,
obtained by normalizing $k$ i.i.d. $\mathrm{Uniform}(0, 1)$ coordinates. -/
def normalizedUniformSimplexMeasure (k : ℕ) : Measure (Fin k → ℝ) :=
  (Measure.pi fun _ : Fin k ↦ TauCeti.Probability.uniformMeasure 0 1).map (normalizeSimplex k)

scoped instance instIsProbabilityMeasureNormalizedUniformSimplex (k : ℕ) :
    IsProbabilityMeasure (normalizedUniformSimplexMeasure k) := by
  unfold normalizedUniformSimplexMeasure
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_normalizeSimplex k).aemeasurable).2 inferInstance

theorem ae_simplex_normalizedUniformSimplexMeasure (k : ℕ) [NeZero k] :
    ∀ᵐ w ∂normalizedUniformSimplexMeasure k, (∀ j, 0 ≤ w j) ∧ ∑ j : Fin k, w j = 1 := by
  have heq_set : {w : Fin k → ℝ | (∀ j, 0 ≤ w j) ∧ ∑ j : Fin k, w j = 1} =
      (⋂ j : Fin k, {w : Fin k → ℝ | 0 ≤ w j}) ∩
        {w : Fin k → ℝ | ∑ j : Fin k, w j = 1} := by
    ext w
    simp
  have hmeas_set : MeasurableSet {w : Fin k → ℝ | (∀ j, 0 ≤ w j) ∧ ∑ j : Fin k, w j = 1} := by
    rw [heq_set]
    exact (MeasurableSet.iInter fun j ↦
        measurableSet_le (measurable_const : Measurable fun _ : Fin k → ℝ ↦ (0 : ℝ))
          (measurable_pi_apply j)).inter
      (measurableSet_eq_fun (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j)
        (measurable_const : Measurable fun _ : Fin k → ℝ ↦ (1 : ℝ)))
  rw [normalizedUniformSimplexMeasure,
    ae_map_iff (measurable_normalizeSimplex k).aemeasurable hmeas_set]
  exact Eventually.of_forall fun u ↦ by
    obtain ⟨hpos, hsum⟩ := normalizeSimplex_pos_and_sum_eq_one k u
    exact ⟨fun j ↦ (hpos j).le, hsum⟩

/-- Single-step product law of `(W_t, C_t)` on `(Fin k → ℝ) × (Fin k → ℝ)` combining a simplex
weight law `μW` with $k$ i.i.d. $\mathrm{Uniform}(-1, 1)$ centers. -/
def sineStepMeasure {k : ℕ} (μW : Measure (Fin k → ℝ)) :
    Measure ((Fin k → ℝ) × (Fin k → ℝ)) :=
  μW.prod (Measure.pi fun _ : Fin k ↦ TauCeti.Probability.uniformMeasure (-1) 1)

private lemma isProbabilityMeasure_sineStepMeasure {k : ℕ} (μW : Measure (Fin k → ℝ))
    [IsProbabilityMeasure μW] : IsProbabilityMeasure (sineStepMeasure μW) := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-1) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  rw [sineStepMeasure]
  infer_instance

/-- Infinite-product sample-path measure on `ℕ → (Fin k → ℝ) × (Fin k → ℝ)` for i.i.d. random
sine pushforward maps with weight law `μW`. -/
def sineInfinitePiMeasure {k : ℕ} (μW : Measure (Fin k → ℝ)) :
    Measure (ℕ → (Fin k → ℝ) × (Fin k → ℝ)) :=
  Measure.infinitePi (fun _ : ℕ ↦ sineStepMeasure μW)

private lemma isProbabilityMeasure_sineInfinitePiMeasure {k : ℕ} (μW : Measure (Fin k → ℝ))
    [IsProbabilityMeasure μW] : IsProbabilityMeasure (sineInfinitePiMeasure μW) := by
  have := isProbabilityMeasure_sineStepMeasure μW
  rw [sineInfinitePiMeasure]
  infer_instance

private lemma map_fst_sineInfinitePiMeasure {k : ℕ} (μW : Measure (Fin k → ℝ))
    [IsProbabilityMeasure μW] (t : ℕ) :
    (sineInfinitePiMeasure μW).map (fun ω ↦ (ω t).1) = μW := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-1) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have := isProbabilityMeasure_sineStepMeasure μW
  calc (sineInfinitePiMeasure μW).map (fun ω ↦ (ω t).1)
      = ((sineInfinitePiMeasure μW).map (fun ω ↦ ω t)).map Prod.fst :=
          (Measure.map_map measurable_fst (measurable_pi_apply t)).symm
    _ = (sineStepMeasure μW).map Prod.fst := by
          rw [sineInfinitePiMeasure,
            Measure.infinitePi_map_eval (fun _ : ℕ ↦ sineStepMeasure μW) t]
    _ = μW := by
          rw [sineStepMeasure, Measure.map_fst_prod]
          simp

private lemma ae_simplex_sineInfinitePiMeasure {k : ℕ} (μW : Measure (Fin k → ℝ))
    (hμW : ∀ᵐ w ∂μW, (∀ j, 0 ≤ w j) ∧ ∑ j : Fin k, w j = 1)
    [IsProbabilityMeasure μW] (t : ℕ) :
    ∀ᵐ ω ∂sineInfinitePiMeasure μW,
      (∀ j, 0 ≤ (ω t).1 j) ∧ ∑ j : Fin k, (ω t).1 j = 1 := by
  have heq_set : {w : Fin k → ℝ | (∀ j, 0 ≤ w j) ∧ ∑ j : Fin k, w j = 1} =
      (⋂ j : Fin k, {w : Fin k → ℝ | 0 ≤ w j}) ∩
        {w : Fin k → ℝ | ∑ j : Fin k, w j = 1} := by
    ext w
    simp
  have hmeas_set : MeasurableSet {w : Fin k → ℝ | (∀ j, 0 ≤ w j) ∧ ∑ j : Fin k, w j = 1} := by
    rw [heq_set]
    exact (MeasurableSet.iInter fun j ↦
        measurableSet_le (measurable_const : Measurable fun _ : Fin k → ℝ ↦ (0 : ℝ))
          (measurable_pi_apply j)).inter
      (measurableSet_eq_fun (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j)
        (measurable_const : Measurable fun _ : Fin k → ℝ ↦ (1 : ℝ)))
  exact (ae_map_iff (measurable_fst.comp (measurable_pi_apply t)).aemeasurable hmeas_set).1
    ((map_fst_sineInfinitePiMeasure μW t).symm ▸ hμW)

/-- Canonical random sine pushforward maps on `sineInfinitePiMeasure μW`. -/
def sineInfinitePiMaps {k : ℕ} (μW : Measure (Fin k → ℝ))
    (hμW : ∀ᵐ w ∂μW, (∀ j, 0 ≤ w j) ∧ ∑ j : Fin k, w j = 1)
    [IsProbabilityMeasure μW] {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (t : ℕ) :
    RandomPushforwardMap (sineInfinitePiMeasure μW) :=
  sinePushforwardMap (sineInfinitePiMeasure μW) ha0 ha1
    (measurable_fst.comp (measurable_pi_apply t))
    (measurable_snd.comp (measurable_pi_apply t))
    (ae_simplex_sineInfinitePiMeasure μW hμW t)

/-- Concrete `WesStandingAssumption` on `sineInfinitePiMeasure μW` for any simplex weight
probability measure `μW` and parameter `0 < a ≤ 1`. -/
def sineInfinitePiStandingAssumption {k : ℕ} (μW : Measure (Fin k → ℝ))
    (hμW : ∀ᵐ w ∂μW, (∀ j, 0 ≤ w j) ∧ ∑ j : Fin k, w j = 1)
    [IsProbabilityMeasure μW] {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    WesStandingAssumption (sineInfinitePiMeasure μW)
      (sineInfinitePiMaps μW hμW ha0.le ha1) := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-1) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have : IsProbabilityMeasure (sineStepMeasure μW) := isProbabilityMeasure_sineStepMeasure μW
  have : IsProbabilityMeasure (sineInfinitePiMeasure μW) :=
    isProbabilityMeasure_sineInfinitePiMeasure μW
  let μC : Measure (Fin k → ℝ) :=
    Measure.pi fun _ : Fin k ↦ TauCeti.Probability.uniformMeasure (-1) 1
  have hμC_inf : μC =
      Measure.infinitePi (fun _ : Fin k ↦ TauCeti.Probability.uniformMeasure (-1) 1) :=
    (Measure.infinitePi_eq_pi (fun _ : Fin k ↦ TauCeti.Probability.uniformMeasure (-1) 1)).symm
  have hstep_law : ∀ t : ℕ, (sineInfinitePiMeasure μW).map (fun ω ↦ ω t) = sineStepMeasure μW :=
    fun t ↦ by
      rw [sineInfinitePiMeasure,
        Measure.infinitePi_map_eval (fun _ : ℕ ↦ sineStepMeasure μW) t]
  have hC_map : ∀ t : ℕ, (sineInfinitePiMeasure μW).map (fun ω ↦ (ω t).2) = μC := by
    intro t
    calc (sineInfinitePiMeasure μW).map (fun ω ↦ (ω t).2)
        = ((sineInfinitePiMeasure μW).map (fun ω ↦ ω t)).map Prod.snd :=
            (Measure.map_map measurable_snd (measurable_pi_apply t)).symm
      _ = (sineStepMeasure μW).map Prod.snd := by rw [hstep_law t]
      _ = μC := by
            rw [sineStepMeasure, Measure.map_snd_prod]
            simp [μC]
  have hC_coord_law : ∀ (t : ℕ) (j : Fin k),
      HasLaw (fun ω ↦ (ω t).2 j) (TauCeti.Probability.uniformMeasure (-1) 1)
        (sineInfinitePiMeasure μW) := by
    intro t j
    refine ⟨((measurable_pi_apply j).comp
      (measurable_snd.comp (measurable_pi_apply t))).aemeasurable, ?_⟩
    calc (sineInfinitePiMeasure μW).map (fun ω ↦ (ω t).2 j)
        = ((sineInfinitePiMeasure μW).map (fun ω ↦ (ω t).2)).map (fun c ↦ c j) :=
            (Measure.map_map (measurable_pi_apply j)
              (measurable_snd.comp (measurable_pi_apply t))).symm
      _ = μC.map (fun c ↦ c j) := by rw [hC_map t]
      _ = TauCeti.Probability.uniformMeasure (-1) 1 := by
            rw [hμC_inf, Measure.infinitePi_map_eval
              (fun _ : Fin k ↦ TauCeti.Probability.uniformMeasure (-1) 1) j]
  refine wesStandingAssumption_sine ha0 ha1
    (fun t ↦ measurable_fst.comp (measurable_pi_apply t))
    (fun t ↦ measurable_snd.comp (measurable_pi_apply t))
    (ae_simplex_sineInfinitePiMeasure μW hμW)
    ?_ (fun t _ ↦ ?_) (fun t _ ↦ ?_) (fun t _ j ↦ hC_coord_law t j)
  · rw [sineInfinitePiMeasure]
    exact ProbabilityTheory.iIndepFun_infinitePi
      (X := fun _ (p : (Fin k → ℝ) × (Fin k → ℝ)) ↦ p) (fun _ ↦ measurable_id)
  · rw [indepFun_iff_map_prod_eq_prod_map_map
      (measurable_fst.comp (measurable_pi_apply t)).aemeasurable
      (measurable_snd.comp (measurable_pi_apply t)).aemeasurable]
    change (sineInfinitePiMeasure μW).map (fun ω ↦ ω t) =
      ((sineInfinitePiMeasure μW).map (fun ω ↦ (ω t).1)).prod
        ((sineInfinitePiMeasure μW).map (fun ω ↦ (ω t).2))
    rw [map_fst_sineInfinitePiMeasure μW t, hC_map t, hstep_law t]
    rfl
  · change iIndepFun (fun j ω ↦ (ω t).2 j) (sineInfinitePiMeasure μW)
    rw [ProbabilityTheory.iIndepFun_iff_hasLaw_Pi_infinitePi (hC_coord_law t)
      (measurable_snd.comp (measurable_pi_apply t)).aemeasurable]
    exact ⟨(measurable_snd.comp (measurable_pi_apply t)).aemeasurable,
      (hC_map t).trans hμC_inf⟩

/-- Concrete probability measure on `ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)` realizing the random sine
simulation setup ($k = 3$, normalized positive uniform simplex weights, and i.i.d.
$\mathrm{Uniform}(-1, 1)$ centers). -/
def simSineMeasure : Measure (ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  sineInfinitePiMeasure (normalizedUniformSimplexMeasure 3)

scoped instance instIsProbabilityMeasureSimSine : IsProbabilityMeasure simSineMeasure := by
  unfold simSineMeasure
  exact isProbabilityMeasure_sineInfinitePiMeasure (normalizedUniformSimplexMeasure 3)

/-- Canonical random sine pushforward maps for the benchmark parameters $k = 3$ and
$a = 3 / 10$. -/
def simSineMaps : ℕ → RandomPushforwardMap simSineMeasure :=
  sineInfinitePiMaps (normalizedUniformSimplexMeasure 3)
    (ae_simplex_normalizedUniformSimplexMeasure 3)
    (by norm_num : (0 : ℝ) ≤ 3 / 10) (by norm_num : (3 / 10 : ℝ) ≤ 1)

/-- Concrete `WesStandingAssumption` for the random sine simulation benchmark
($k = 3$, $a = 3 / 10$). -/
def simSineStandingAssumption : WesStandingAssumption simSineMeasure simSineMaps :=
  sineInfinitePiStandingAssumption (normalizedUniformSimplexMeasure 3)
    (ae_simplex_normalizedUniformSimplexMeasure 3)
    (by norm_num : (0 : ℝ) < 3 / 10) (by norm_num : (3 / 10 : ℝ) ≤ 1)

/-- Every realization of `simSineMaps t` is almost surely strictly increasing on `ℝ`
(since $a = 3 / 10 < 1$). -/
theorem ae_strictMono_simSineMaps (t : ℕ) :
    ∀ᵐ ω ∂simSineMeasure, StrictMono (simSineMaps t ω) := by
  unfold simSineMaps sineInfinitePiMaps
  filter_upwards [ae_simplex_sineInfinitePiMeasure (normalizedUniformSimplexMeasure 3)
    (ae_simplex_normalizedUniformSimplexMeasure 3) t] with ω ⟨hw0, hw1⟩
  rw [sinePushforwardMap_map]
  exact strictMono_sineMap (by norm_num) (by norm_num) hw0 hw1 (ω t).2

/-- Constant squared spatial residual variance of `simSineStandingAssumption`. -/
theorem simSineStandingAssumption_σ_sq (t : ℕ) :
    simSineStandingAssumption.σ t ^ 2 =
      ((3 / 10 : ℝ) ^ 2 / (2 * Real.pi ^ 2)) *
        ∫ w : Fin 3 → ℝ, (∑ j : Fin 3, w j ^ 2) ∂normalizedUniformSimplexMeasure 3 := by
  have hσ : simSineStandingAssumption.σ t =
      Real.sqrt (((3 / 10 : ℝ) ^ 2 / (2 * Real.pi ^ 2)) *
        ∫ ω, (∑ j : Fin 3, (ω t).1 j ^ 2) ∂simSineMeasure) := by
    unfold simSineStandingAssumption sineInfinitePiStandingAssumption wesStandingAssumption_sine
    rfl
  have hmeas : AEStronglyMeasurable (fun w : Fin 3 → ℝ ↦ ∑ j : Fin 3, w j ^ 2)
      (normalizedUniformSimplexMeasure 3) :=
    (Finset.measurable_sum Finset.univ fun j _ ↦
      (measurable_pi_apply j).pow_const 2).aestronglyMeasurable
  have hint_eq : ∫ ω, (∑ j : Fin 3, (ω t).1 j ^ 2) ∂simSineMeasure =
      ∫ w : Fin 3 → ℝ, (∑ j : Fin 3, w j ^ 2) ∂normalizedUniformSimplexMeasure 3 := by
    have hmap : simSineMeasure.map (fun ω ↦ (ω t).1) = normalizedUniformSimplexMeasure 3 := by
      unfold simSineMeasure
      exact map_fst_sineInfinitePiMeasure (normalizedUniformSimplexMeasure 3) t
    calc ∫ ω, (∑ j : Fin 3, (ω t).1 j ^ 2) ∂simSineMeasure
        = ∫ w, (∑ j : Fin 3, w j ^ 2) ∂(simSineMeasure.map (fun ω ↦ (ω t).1)) :=
          (integral_map (measurable_fst.comp (measurable_pi_apply t)).aemeasurable
            (hmap.symm ▸ hmeas)).symm
      _ = ∫ w, (∑ j : Fin 3, w j ^ 2) ∂normalizedUniformSimplexMeasure 3 := by rw [hmap]
  rw [hσ, hint_eq]
  exact Real.sq_sqrt (mul_nonneg (by positivity)
    (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

end Papers.arxiv_2606_05560
