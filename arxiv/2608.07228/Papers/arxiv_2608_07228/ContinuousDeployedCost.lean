module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Idil Gözel, "Learning Suffers More Than the Policy Class Under Partial Observability: A
Closed-Form Analysis", arXiv:2608.07228 (v1), https://arxiv.org/abs/2608.07228. Original paper
copyright (c) 2026 Idil Gözel, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2608_07228.DeployedCost
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Cauchy.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Continuous-Time Disturbance Processes, Intra-Interval Cost, and Witnesses (`arXiv:2608.07228v1`)

This module continues the formalization of Section 5 (`\label{sec:cost}`), Theorem 3
(`\label{thm:cost}`), and Appendix B (`\label{app:cost}`, Step 4 and Appendix B.1) of Idil Gözel,
*"Learning Suffers More Than the Policy Class Under Partial Observability: A Closed-Form
Analysis"* (`arXiv:2608.07228v1`), under standard Lean axioms.

It constructs the genuine continuous-time stationary mean-square-continuous disturbance interface
`IsMSContinuousProcess`, its interval-averaged `Lp ℝ 2 P` representation `intervalAvgProcess`
(proving `@inner ℝ _ _ (intervalAvgProcess ζ P h m) (intervalAvgProcess ζ P h n) =
intervalAvgAutocov C h (m - n)` via Fubini), the intra-interval state trajectory
`deployedContinuousState`, continuous-time Theorem 3 (`tendsto_deployedContinuousCost`), the exact
`O(h²)` cross-term remainder bound comparing the continuous-time integral cost with
`\eqref{eq:m2closed}` (`abs_deployedContinuousCost_sub_deployedCost_le`), an unconditional
continuous-time spectral Ornstein–Uhlenbeck witness `ouSpectralProcess` on `ouSpectralMeasure`
via `cauchyMeasure` and `gaussianReal`, and a harmonic `IsGaussianProcess` witness
`harmonicGaussianProcess`.

## Main declarations

* `IsMSContinuousProcess`, `isMSContinuousProcess_def`, `intervalAvgProcess`,
  `intervalAvgProcess_def`, `inner_intervalAvgProcess_eq_intervalAvgAutocov`,
  `intervalNoiseIntegral`, `intervalNoiseIntegral_ae`, `norm_intervalNoiseIntegral_sq_le`.
* `deployedContinuousState`, `deployedContinuousState_def`, `continuousStateCostAvg`,
  `deployedContinuousCost`, `tendsto_deployedContinuousCost`,
  `deployedClosedFormCrossRemainder`, `abs_deployedContinuousCost_sub_deployedCost_le`.
* `ouSpectralMeasure`, `ouSpectralMeasure_def`, `ouSpectralProcess`, `ouSpectralProcess_def`,
  `isMSContinuousProcess_ouSpectralProcess`, `tendsto_deployedContinuousCost_ouSpectralProcess`.
* `harmonicGaussianProcess`, `harmonicGaussianProcess_def`,
  `isGaussianProcess_harmonicGaussianProcess`, `isMSContinuousAutocov_harmonicAutocov`,
  `isMSContinuousProcess_harmonicGaussianProcess`,
  `tendsto_deployedContinuousCost_harmonicGaussianProcess`.

## Source correspondence

* `\label{sec:cost}`, `\label{thm:cost}`, `\label{app:cost}` (Steps 1–4):
  `IsMSContinuousProcess`, `intervalAvgProcess`, `inner_intervalAvgProcess_eq_intervalAvgAutocov`,
  `deployedContinuousState`, `continuousStateCostAvg`, `deployedContinuousCost`,
  `tendsto_deployedContinuousCost`.
* `\eqref{eq:m2closed}`, `\eqref{eq:Jcorrection}` (Appendix B.1):
  `deployedClosedFormCrossRemainder`, `abs_deployedContinuousCost_sub_deployedCost_le`.

## Formalization Notes

See `## Formalization Notes` in `Papers/arxiv-2608.07228/README.md` for the `O(h²)` intra-interval
cross-term remainder between the continuous-time integral cost and `\eqref{eq:m2closed}`
(`abs_deployedContinuousCost_sub_deployedCost_le`).
-/

public section

namespace Papers.arxiv_2608_07228

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

/-! ### 6. Genuine Continuous-Time Disturbance, Interval Averaging, and Intra-Interval Cost -/

/-- A genuine continuous-time stationary mean-square-continuous disturbance process `ζ : ℝ → Ω → ℝ`
on a probability space `(Ω, P)` with autocovariance `C : ℝ → ℝ`: `P` is a probability measure,
`C` satisfies `IsMSContinuousAutocov`, each `ζ t` is square-integrable with mean zero,
`∫ ω, ζ s ω * ζ t ω ∂P = C (t - s)`, and `Function.uncurry ζ` is jointly a.e.-measurable. -/
def IsMSContinuousProcess {Ω : Type*} [MeasurableSpace Ω] (ζ : ℝ → Ω → ℝ)
    (P : Measure Ω) (C : ℝ → ℝ) : Prop :=
  IsProbabilityMeasure P ∧ IsMSContinuousAutocov C ∧ (∀ t : ℝ, MemLp (ζ t) 2 P) ∧
    (∀ t : ℝ, ∫ ω, ζ t ω ∂P = 0) ∧ (∀ s t : ℝ, ∫ ω, ζ s ω * ζ t ω ∂P = C (t - s)) ∧
    AEMeasurable (Function.uncurry ζ) (volume.prod P)

theorem isMSContinuousProcess_def {Ω : Type*} [MeasurableSpace Ω] (ζ : ℝ → Ω → ℝ)
    (P : Measure Ω) (C : ℝ → ℝ) :
    IsMSContinuousProcess ζ P C ↔
      IsProbabilityMeasure P ∧ IsMSContinuousAutocov C ∧ (∀ t : ℝ, MemLp (ζ t) 2 P) ∧
        (∀ t : ℝ, ∫ ω, ζ t ω ∂P = 0) ∧ (∀ s t : ℝ, ∫ ω, ζ s ω * ζ t ω ∂P = C (t - s)) ∧
        AEMeasurable (Function.uncurry ζ) (volume.prod P) := Iff.rfl

private lemma integrable_sq_uncurry_restrict {Ω : Type*} [MeasurableSpace Ω]
    {ζ : ℝ → Ω → ℝ} {P : Measure Ω} {C : ℝ → ℝ} (hζ : IsMSContinuousProcess ζ P C) (a b : ℝ) :
    Integrable (fun p : ℝ × Ω ↦ ζ p.1 p.2 ^ 2) ((volume.restrict (Set.uIoc a b)).prod P) := by
  have : IsProbabilityMeasure P := hζ.1
  have : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hmeas : AEStronglyMeasurable (fun p : ℝ × Ω ↦ ζ p.1 p.2 ^ 2)
      ((volume.restrict (Set.uIoc a b)).prod P) := by
    have h1 : AEStronglyMeasurable (Function.uncurry ζ)
        ((volume.restrict (Set.uIoc a b)).prod P) :=
      hζ.2.2.2.2.2.aestronglyMeasurable.mono_measure
        (Measure.prod_mono Measure.restrict_le_self le_rfl)
    exact (continuous_pow 2).comp_aestronglyMeasurable h1
  refine (integrable_prod_iff hmeas).mpr ⟨?_, ?_⟩
  · filter_upwards with t
    exact (hζ.2.2.1 t).integrable_sq
  · have h_eq : (fun t : ℝ ↦ ∫ ω, ‖ζ t ω ^ 2‖ ∂P) = fun _ ↦ C 0 := by
      ext t
      have hnn : (fun ω ↦ ‖ζ t ω ^ 2‖) = fun ω ↦ ζ t ω * ζ t ω := by
        ext ω; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
      rw [hnn, hζ.2.2.2.2.1 t t, sub_self]
    rw [h_eq]
    exact integrable_const (C 0)

private lemma integrable_uncurry_restrict {Ω : Type*} [MeasurableSpace Ω]
    {ζ : ℝ → Ω → ℝ} {P : Measure Ω} {C : ℝ → ℝ} (hζ : IsMSContinuousProcess ζ P C) (a b : ℝ) :
    Integrable (Function.uncurry ζ) ((volume.restrict (Set.uIoc a b)).prod P) := by
  have : IsProbabilityMeasure P := hζ.1
  have : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hmeas : AEStronglyMeasurable (Function.uncurry ζ)
      ((volume.restrict (Set.uIoc a b)).prod P) :=
    hζ.2.2.2.2.2.aestronglyMeasurable.mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl)
  refine Integrable.mono' ((integrable_sq_uncurry_restrict hζ a b).add (integrable_const (1 : ℝ)))
    hmeas (Eventually.of_forall fun ⟨t, ω⟩ ↦ ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply, Function.uncurry_apply_pair]
  nlinarith [abs_nonneg (ζ t ω), abs_mul_abs_self (ζ t ω), sq_nonneg (|ζ t ω| - 1)]

private lemma memLp_intervalIntegral_shift {Ω : Type*} [MeasurableSpace Ω]
    {ζ : ℝ → Ω → ℝ} {P : Measure Ω} {C : ℝ → ℝ} (hζ : IsMSContinuousProcess ζ P C)
    (t₀ : ℝ) {a b : ℝ} (hab : a ≤ b) :
    MemLp (fun ω ↦ ∫ s in a..b, ζ (t₀ + s) ω) 2 P := by
  have : IsProbabilityMeasure P := hζ.1
  have : IsFiniteMeasure (volume.restrict (Ioc (t₀ + a) (t₀ + b))) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hint : Integrable (Function.uncurry ζ)
      ((volume.restrict (Ioc (t₀ + a) (t₀ + b))).prod P) := by
    have h0 := integrable_uncurry_restrict hζ (t₀ + a) (t₀ + b)
    rwa [Set.uIoc_of_le (by linarith : t₀ + a ≤ t₀ + b)] at h0
  have hsq : Integrable (fun p : ℝ × Ω ↦ ζ p.1 p.2 ^ 2)
      ((volume.restrict (Ioc (t₀ + a) (t₀ + b))).prod P) := by
    have h0 := integrable_sq_uncurry_restrict hζ (t₀ + a) (t₀ + b)
    rwa [Set.uIoc_of_le (by linarith : t₀ + a ≤ t₀ + b)] at h0
  have h_ae : ∀ᵐ ω ∂P, Integrable (fun u ↦ ζ u ω) (volume.restrict (Ioc (t₀ + a) (t₀ + b))) :=
    hint.prod_left_ae
  have h_eq : (fun ω ↦ ∫ s in a..b, ζ (t₀ + s) ω) =
      fun ω ↦ ∫ u in Ioc (t₀ + a) (t₀ + b), ζ u ω := by
    ext ω
    rw [intervalIntegral.integral_comp_add_left (fun x ↦ ζ x ω) t₀,
      intervalIntegral.integral_of_le (by linarith)]
  have hmeas : AEStronglyMeasurable (fun ω ↦ ∫ u in Ioc (t₀ + a) (t₀ + b), ζ u ω) P :=
    hint.integral_prod_right.aestronglyMeasurable
  rw [h_eq, memLp_two_iff_integrable_sq hmeas]
  have h_int_sq : Integrable (fun ω ↦ ∫ u in Ioc (t₀ + a) (t₀ + b), ζ u ω ^ 2) P :=
    hsq.integral_prod_right
  have h_bound :
      (fun ω ↦ (∫ u in Ioc (t₀ + a) (t₀ + b), ζ u ω) ^ 2) ≤ᵐ[P]
        fun ω ↦ (b - a) * ∫ u in Ioc (t₀ + a) (t₀ + b), ζ u ω ^ 2 := by
    have h_ae_sq :
        ∀ᵐ ω ∂P, Integrable (fun u ↦ ζ u ω ^ 2) (volume.restrict (Ioc (t₀ + a) (t₀ + b))) :=
      hsq.prod_left_ae
    filter_upwards [h_ae, h_ae_sq] with ω hω1 hω2
    have hmem2 : MemLp (fun u ↦ ζ u ω) 2 (volume.restrict (Ioc (t₀ + a) (t₀ + b))) :=
      (memLp_two_iff_integrable_sq hω1.aestronglyMeasurable).mpr hω2
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
      (memLp_const (1 : ℝ)) hmem2
    have hvol : (volume.restrict (Ioc (t₀ + a) (t₀ + b))).real Set.univ = b - a := by
      rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith)]; ring
    simpa [one_mul, one_pow, integral_const, smul_eq_mul, mul_one, hvol] using hcs
  exact integrable_of_le_of_le (hmeas.pow 2) (Eventually.of_forall fun _ ↦ sq_nonneg _) h_bound
    (integrable_zero _ _ _) (h_int_sq.const_mul (b - a))

private lemma quasiMeasurePreserving_shift_snd_prod {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [SFinite P] (t : ℝ) (s₁ s₂ : Set ℝ) :
    QuasiMeasurePreserving (fun p : (ℝ × ℝ) × Ω ↦ (t + p.1.2, p.2))
      (((volume.restrict s₁).prod (volume.restrict s₂)).prod P) (volume.prod P) := by
  have h1 : QuasiMeasurePreserving (fun r : ℝ × ℝ ↦ t + r.2)
      ((volume.restrict s₁).prod (volume.restrict s₂)) volume := by
    have hadd : QuasiMeasurePreserving (fun x : ℝ ↦ t + x) (volume.restrict s₂) volume :=
      (measurePreserving_add_left (volume : Measure ℝ) t).quasiMeasurePreserving.mono_left
        Measure.absolutelyContinuous_restrict
    exact hadd.comp Measure.quasiMeasurePreserving_snd
  exact h1.prodMap (QuasiMeasurePreserving.id P)

private lemma quasiMeasurePreserving_shift_fst_prod {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [SFinite P] (t : ℝ) (s₁ s₂ : Set ℝ) :
    QuasiMeasurePreserving (fun p : (ℝ × ℝ) × Ω ↦ (t + p.1.1, p.2))
      (((volume.restrict s₁).prod (volume.restrict s₂)).prod P) (volume.prod P) := by
  have h1 : QuasiMeasurePreserving (fun r : ℝ × ℝ ↦ t + r.1)
      ((volume.restrict s₁).prod (volume.restrict s₂)) volume := by
    have hadd : QuasiMeasurePreserving (fun x : ℝ ↦ t + x) (volume.restrict s₁) volume :=
      (measurePreserving_add_left (volume : Measure ℝ) t).quasiMeasurePreserving.mono_left
        Measure.absolutelyContinuous_restrict
    exact hadd.comp Measure.quasiMeasurePreserving_fst
  exact h1.prodMap (QuasiMeasurePreserving.id P)

private lemma integrable_double_uncurry_prod {Ω : Type*} [MeasurableSpace Ω]
    {ζ : ℝ → Ω → ℝ} {P : Measure Ω} {C : ℝ → ℝ} (hζ : IsMSContinuousProcess ζ P C)
    (t₁ t₂ : ℝ) {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    Integrable (fun p : (ℝ × ℝ) × Ω ↦ ζ (t₁ + p.1.1) p.2 * ζ (t₂ + p.1.2) p.2)
      (((volume.restrict (Ioc a₁ b₁)).prod (volume.restrict (Ioc a₂ b₂))).prod P) := by
  have : IsProbabilityMeasure P := hζ.1
  rw [← Set.uIoc_of_le h₁, ← Set.uIoc_of_le h₂]
  have : IsFiniteMeasure (volume.restrict (Set.uIoc a₁ b₁)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Set.uIoc a₂ b₂)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hm1 : AEStronglyMeasurable (fun p : (ℝ × ℝ) × Ω ↦ ζ (t₁ + p.1.1) p.2)
      (((volume.restrict (Set.uIoc a₁ b₁)).prod (volume.restrict (Set.uIoc a₂ b₂))).prod P) :=
    (hζ.2.2.2.2.2.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_shift_fst_prod t₁ (Set.uIoc a₁ b₁)
        (Set.uIoc a₂ b₂))).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (fun p : (ℝ × ℝ) × Ω ↦ ζ (t₂ + p.1.2) p.2)
      (((volume.restrict (Set.uIoc a₁ b₁)).prod (volume.restrict (Set.uIoc a₂ b₂))).prod P) :=
    (hζ.2.2.2.2.2.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_shift_snd_prod t₂ (Set.uIoc a₁ b₁)
        (Set.uIoc a₂ b₂))).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable
      (fun p : (ℝ × ℝ) × Ω ↦ ζ (t₁ + p.1.1) p.2 * ζ (t₂ + p.1.2) p.2)
      (((volume.restrict (Set.uIoc a₁ b₁)).prod (volume.restrict (Set.uIoc a₂ b₂))).prod P) :=
    hm1.mul hm2
  refine (integrable_prod_iff hmeas).mpr ⟨?_, ?_⟩
  · exact Eventually.of_forall fun r ↦
      (hζ.2.2.1 (t₁ + r.1)).integrable_mul (hζ.2.2.1 (t₂ + r.2))
  · refine integrable_of_le_of_le hmeas.norm.integral_prod_right'
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun r ↦ ?_) (integrable_zero _ _ _) (integrable_const (C 0))
    have hsq1 : Integrable (fun ω ↦ ζ (t₁ + r.1) ω ^ 2) P := (hζ.2.2.1 (t₁ + r.1)).integrable_sq
    have hsq2 : Integrable (fun ω ↦ ζ (t₂ + r.2) ω ^ 2) P := (hζ.2.2.1 (t₂ + r.2)).integrable_sq
    have hle :
        (∫ ω, ‖ζ (t₁ + r.1) ω * ζ (t₂ + r.2) ω‖ ∂P) ≤
          ∫ ω, (ζ (t₁ + r.1) ω ^ 2 + ζ (t₂ + r.2) ω ^ 2) / 2 ∂P := by
      refine integral_mono
        ((hζ.2.2.1 (t₁ + r.1)).integrable_mul (hζ.2.2.1 (t₂ + r.2))).norm
        ((hsq1.add hsq2).div_const 2) fun ω ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [sq_nonneg (|ζ (t₁ + r.1) ω| - |ζ (t₂ + r.2) ω|),
        sq_abs (ζ (t₁ + r.1) ω), sq_abs (ζ (t₂ + r.2) ω)]
    have heq1 : (∫ ω, ζ (t₁ + r.1) ω ^ 2 ∂P) = C 0 := by
      simp_rw [sq]; simpa [sub_self] using hζ.2.2.2.2.1 (t₁ + r.1) (t₁ + r.1)
    have heq2 : (∫ ω, ζ (t₂ + r.2) ω ^ 2 ∂P) = C 0 := by
      simp_rw [sq]; simpa [sub_self] using hζ.2.2.2.2.1 (t₂ + r.2) (t₂ + r.2)
    calc
      (∫ ω, ‖ζ (t₁ + r.1) ω * ζ (t₂ + r.2) ω‖ ∂P)
        ≤ ∫ ω, (ζ (t₁ + r.1) ω ^ 2 + ζ (t₂ + r.2) ω ^ 2) / 2 ∂P := hle
      _ = ((∫ ω, ζ (t₁ + r.1) ω ^ 2 ∂P) + ∫ ω, ζ (t₂ + r.2) ω ^ 2 ∂P) / 2 := by
          rw [integral_div, integral_add hsq1 hsq2]
      _ = C 0 := by rw [heq1, heq2]; ring

private lemma integral_intervalIntegral_mul_eq {Ω : Type*} [MeasurableSpace Ω]
    {ζ : ℝ → Ω → ℝ} {P : Measure Ω} {C : ℝ → ℝ} (hζ : IsMSContinuousProcess ζ P C)
    (t₁ t₂ : ℝ) {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    (∫ ω, (∫ s in a₁..b₁, ζ (t₁ + s) ω) * (∫ s' in a₂..b₂, ζ (t₂ + s') ω) ∂P) =
      ∫ s in a₁..b₁, ∫ s' in a₂..b₂, C ((t₂ + s') - (t₁ + s)) := by
  have : IsProbabilityMeasure P := hζ.1
  have : IsFiniteMeasure (volume.restrict (Ioc a₁ b₁)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Ioc a₂ b₂)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  simp_rw [intervalIntegral.integral_of_le h₁, intervalIntegral.integral_of_le h₂]
  have hprod :
      (fun ω ↦ (∫ s in Ioc a₁ b₁, ζ (t₁ + s) ω) * (∫ s' in Ioc a₂ b₂, ζ (t₂ + s') ω)) =
        fun ω ↦ ∫ r : ℝ × ℝ, ζ (t₁ + r.1) ω * ζ (t₂ + r.2) ω
          ∂((volume.restrict (Ioc a₁ b₁)).prod (volume.restrict (Ioc a₂ b₂))) := by
    ext ω
    exact (integral_prod_mul (fun s ↦ ζ (t₁ + s) ω) (fun s' ↦ ζ (t₂ + s') ω)).symm
  rw [hprod]
  have hint := integrable_double_uncurry_prod hζ t₁ t₂ h₁ h₂
  rw [← integral_integral_swap
    (f := fun (r : ℝ × ℝ) (ω : Ω) ↦ ζ (t₁ + r.1) ω * ζ (t₂ + r.2) ω) hint]
  have heval :
      (fun r : ℝ × ℝ ↦ ∫ ω, ζ (t₁ + r.1) ω * ζ (t₂ + r.2) ω ∂P) =
        fun r : ℝ × ℝ ↦ C ((t₂ + r.2) - (t₁ + r.1)) := by
    ext r
    exact hζ.2.2.2.2.1 (t₁ + r.1) (t₂ + r.2)
  rw [heval]
  have hC_cont : Continuous (fun r : ℝ × ℝ ↦ C ((t₂ + r.2) - (t₁ + r.1))) :=
    hζ.2.1.continuous_autocov.comp
      ((continuous_const.add continuous_snd).sub (continuous_const.add continuous_fst))
  have hC_int : Integrable (fun r : ℝ × ℝ ↦ C ((t₂ + r.2) - (t₁ + r.1)))
      ((volume.restrict (Ioc a₁ b₁)).prod (volume.restrict (Ioc a₂ b₂))) :=
    Integrable.mono' (integrable_const (C 0)) hC_cont.aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact hζ.2.1.abs_le_zero _)
  exact integral_prod (fun r : ℝ × ℝ ↦ C ((t₂ + r.2) - (t₁ + r.1))) hC_int

/-- Interval-averaged disturbance `\bar{ζ}_n(ω) = h⁻¹ ∫₀^h ζ(n h + s, ω) ds` in `Lp ℝ 2 P` for
a genuine continuous-time stationary mean-square-continuous process `ζ`. -/
noncomputable def intervalAvgProcess {Ω : Type*} [MeasurableSpace Ω]
    (ζ : ℝ → Ω → ℝ) (P : Measure Ω) (h : ℝ) (n : ℤ) : Lp ℝ 2 P := by
  classical
  exact if 0 < h then
    if hmem : MemLp (fun ω ↦ h⁻¹ * ∫ s in (0 : ℝ)..h, ζ ((n : ℝ) * h + s) ω) 2 P then
      hmem.toLp _
    else 0
  else 0

theorem intervalAvgProcess_def {Ω : Type*} [MeasurableSpace Ω]
    {ζ : ℝ → Ω → ℝ} {P : Measure Ω} {C : ℝ → ℝ} (hζ : IsMSContinuousProcess ζ P C)
    {h : ℝ} (hh : 0 < h) (n : ℤ) :
    (intervalAvgProcess ζ P h n : Ω → ℝ) =ᵐ[P]
      fun ω ↦ h⁻¹ * ∫ s in (0 : ℝ)..h, ζ ((n : ℝ) * h + s) ω := by
  have hmem : MemLp (fun ω ↦ h⁻¹ * ∫ s in (0 : ℝ)..h, ζ ((n : ℝ) * h + s) ω) 2 P :=
    (memLp_intervalIntegral_shift hζ ((n : ℝ) * h) hh.le).const_mul h⁻¹
  simp only [intervalAvgProcess, hh, hmem, ↓reduceIte, ↓reduceDIte]
  exact hmem.coeFn_toLp

/-- **Fubini evaluation of the `L²` inner product of interval averages**: for any `h > 0` and
`m, n : ℤ`, `@inner ℝ _ _ (intervalAvgProcess ζ P h m) (intervalAvgProcess ζ P h n) =
intervalAvgAutocov C h (m - n)`. -/
theorem inner_intervalAvgProcess_eq_intervalAvgAutocov {Ω : Type*} [MeasurableSpace Ω]
    {ζ : ℝ → Ω → ℝ} {P : Measure Ω} {C : ℝ → ℝ} (hζ : IsMSContinuousProcess ζ P C)
    {h : ℝ} (hh : 0 < h) (m n : ℤ) :
    @inner ℝ _ _ (intervalAvgProcess ζ P h m) (intervalAvgProcess ζ P h n) =
      intervalAvgAutocov C h (m - n) := by
  rw [L2.inner_def]
  have hm := intervalAvgProcess_def hζ hh m
  have hn := intervalAvgProcess_def hζ hh n
  have hcongr : (fun ω ↦ @inner ℝ ℝ _ (intervalAvgProcess ζ P h m ω)
      (intervalAvgProcess ζ P h n ω)) =ᵐ[P]
      fun ω ↦ h⁻¹ ^ 2 * ((∫ s in (0 : ℝ)..h, ζ ((m : ℝ) * h + s) ω) *
        (∫ s' in (0 : ℝ)..h, ζ ((n : ℝ) * h + s') ω)) := by
    filter_upwards [hm, hn] with ω hωm hωn
    simp only [RCLike.inner_apply, conj_trivial, hωm, hωn]
    ring
  rw [integral_congr_ae hcongr, integral_const_mul,
    integral_intervalIntegral_mul_eq hζ ((m : ℝ) * h) ((n : ℝ) * h) hh.le hh.le,
    intervalAvgAutocov_def]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ intervalIntegral.integral_congr fun s' _ ↦ ?_
  rw [show ((n : ℝ) * h + s') - ((m : ℝ) * h + s) = -(((m - n : ℤ) : ℝ) * h + s - s') by
    push_cast; ring, hζ.2.1.even]

/-- Cumulative intra-interval disturbance integral `∫_{t₀}^{t₀ + t} ζ_s ds` as a vector in
`Lp ℝ 2 P`. -/
noncomputable def intervalNoiseIntegral {Ω : Type*} [MeasurableSpace Ω]
    (ζ : ℝ → Ω → ℝ) (P : Measure Ω) (t₀ t : ℝ) : Lp ℝ 2 P := by
  classical
  exact if 0 ≤ t then
    if hmem : MemLp (fun ω ↦ ∫ s in (0 : ℝ)..t, ζ (t₀ + s) ω) 2 P then hmem.toLp _ else 0
  else 0

theorem intervalNoiseIntegral_ae {Ω : Type*} [MeasurableSpace Ω]
    {ζ : ℝ → Ω → ℝ} {P : Measure Ω} {C : ℝ → ℝ} (hζ : IsMSContinuousProcess ζ P C)
    (t₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (intervalNoiseIntegral ζ P t₀ t : Ω → ℝ) =ᵐ[P] fun ω ↦ ∫ s in (0 : ℝ)..t, ζ (t₀ + s) ω := by
  have hmem := memLp_intervalIntegral_shift hζ t₀ ht
  simp only [intervalNoiseIntegral, ht, hmem, ↓reduceIte, ↓reduceDIte]
  exact hmem.coeFn_toLp

/-- Exact Fubini-plus-Cauchy–Schwarz second-moment bound for the intra-interval noise integral:
`‖intervalNoiseIntegral ζ P t₀ t‖ ^ 2 ≤ C 0 * t ^ 2` for `t ≥ 0`. -/
theorem norm_intervalNoiseIntegral_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {ζ : ℝ → Ω → ℝ} {P : Measure Ω} {C : ℝ → ℝ} (hζ : IsMSContinuousProcess ζ P C)
    (t₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖intervalNoiseIntegral ζ P t₀ t‖ ^ 2 ≤ C 0 * t ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hcongr : (fun ω ↦ @inner ℝ ℝ _ (intervalNoiseIntegral ζ P t₀ t ω)
      (intervalNoiseIntegral ζ P t₀ t ω)) =ᵐ[P]
      fun ω ↦ (∫ s in (0 : ℝ)..t, ζ (t₀ + s) ω) * (∫ s' in (0 : ℝ)..t, ζ (t₀ + s') ω) := by
    filter_upwards [intervalNoiseIntegral_ae hζ t₀ ht] with ω hω
    simp only [RCLike.inner_apply, conj_trivial, hω]
  rw [integral_congr_ae hcongr, integral_intervalIntegral_mul_eq hζ t₀ t₀ ht ht]
  have h_inner : ∀ s ∈ Set.uIoc (0 : ℝ) t,
      ‖∫ s' in (0 : ℝ)..t, C ((t₀ + s') - (t₀ + s))‖ ≤ C 0 * t := fun s _ ↦ by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
      (C := C 0) (f := fun s' ↦ C ((t₀ + s') - (t₀ + s)))
      (fun s' _ ↦ by rw [Real.norm_eq_abs]; exact hζ.2.1.abs_le_zero _)
    rw [sub_zero, abs_of_nonneg ht] at h1
    exact h1
  have h_outer := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
    (C := C 0 * t) (f := fun s ↦ ∫ s' in (0 : ℝ)..t, C ((t₀ + s') - (t₀ + s))) h_inner
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht] at h_outer
  exact (le_abs_self _).trans (h_outer.trans_eq (by ring))

/-- Genuine continuous-time intra-interval state on `[n h, (n + 1) h)` under zero-order-hold
control `u_n = -(κ / h) v_n`: `v(n h + t) = (1 - κ t / h) v_n + ∫_{n h}^{n h + t} ζ_s ds` in
`Lp ℝ 2 P`. -/
noncomputable def deployedContinuousState {Ω : Type*} [MeasurableSpace Ω]
    (ζ : ℝ → Ω → ℝ) (P : Measure Ω) (κ h : ℝ) (n : ℤ) (t : ℝ) : Lp ℝ 2 P :=
  (1 - κ * t / h) • deployedFilterState (intervalAvgProcess ζ P h) κ h n +
    intervalNoiseIntegral ζ P ((n : ℝ) * h) t

theorem deployedContinuousState_def {Ω : Type*} [MeasurableSpace Ω]
    (ζ : ℝ → Ω → ℝ) (P : Measure Ω) (κ h : ℝ) (n : ℤ) (t : ℝ) :
    deployedContinuousState ζ P κ h n t =
      (1 - κ * t / h) • deployedFilterState (intervalAvgProcess ζ P h) κ h n +
        intervalNoiseIntegral ζ P ((n : ℝ) * h) t := by rfl

/-- Time-averaged continuous-time state penalty
`q · h⁻¹ ∫₀^h E[v(n h + t)²] dt` over `[n h, (n + 1) h)`. -/
noncomputable def continuousStateCostAvg {Ω : Type*} [MeasurableSpace Ω]
    (ζ : ℝ → Ω → ℝ) (P : Measure Ω) (q κ h : ℝ) (n : ℤ) : ℝ :=
  q * (h⁻¹ * ∫ t in (0 : ℝ)..h, ‖deployedContinuousState ζ P κ h n t‖ ^ 2)

/-- Genuine continuous-time stationary deployed cost
`J_cont(κ / h; h) = q · h⁻¹ ∫₀^h E[v(n h + t)²] dt + r · (κ / h)² E[v_n²]`. -/
noncomputable def deployedContinuousCost {Ω : Type*} [MeasurableSpace Ω]
    (ζ : ℝ → Ω → ℝ) (P : Measure Ω) (q r κ h : ℝ) (n : ℤ) : ℝ :=
  continuousStateCostAvg ζ P q κ h n +
    r * (κ / h) ^ 2 * ‖deployedFilterState (intervalAvgProcess ζ P h) κ h n‖ ^ 2

private lemma intervalNoiseIntegral_sub_of_le {Ω : Type*} [MeasurableSpace Ω]
    {ζ : ℝ → Ω → ℝ} {P : Measure Ω} {C : ℝ → ℝ} (hζ : IsMSContinuousProcess ζ P C)
    (t₀ : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    intervalNoiseIntegral ζ P t₀ t - intervalNoiseIntegral ζ P t₀ s =
      intervalNoiseIntegral ζ P (t₀ + s) (t - s) := by
  have : IsProbabilityMeasure P := hζ.1
  have ht : 0 ≤ t := hs.trans hst
  have hts : 0 ≤ t - s := sub_nonneg.mpr hst
  have hint := integrable_uncurry_restrict hζ t₀ (t₀ + t)
  have h_ae : ∀ᵐ ω ∂P, IntegrableOn (fun u ↦ ζ u ω) (Ioc t₀ (t₀ + t)) volume := by
    rw [← Set.uIoc_of_le (by linarith : t₀ ≤ t₀ + t)]
    exact hint.prod_left_ae
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (intervalNoiseIntegral ζ P t₀ t) (intervalNoiseIntegral ζ P t₀ s),
    intervalNoiseIntegral_ae hζ t₀ ht, intervalNoiseIntegral_ae hζ t₀ hs,
    intervalNoiseIntegral_ae hζ (t₀ + s) hts, h_ae] with ω hsub ht_ae hs_ae hts_ae hω
  rw [hsub, Pi.sub_apply, ht_ae, hs_ae, hts_ae]
  have h_it : (∫ u in (0 : ℝ)..t, ζ (t₀ + u) ω) = ∫ u in Ioc t₀ (t₀ + t), ζ u ω := by
    rw [intervalIntegral.integral_comp_add_left (fun x ↦ ζ x ω) t₀, add_zero,
      intervalIntegral.integral_of_le (by linarith)]
  have h_is : (∫ u in (0 : ℝ)..s, ζ (t₀ + u) ω) = ∫ u in Ioc t₀ (t₀ + s), ζ u ω := by
    rw [intervalIntegral.integral_comp_add_left (fun x ↦ ζ x ω) t₀, add_zero,
      intervalIntegral.integral_of_le (by linarith)]
  have h_its :
      (∫ u in (0 : ℝ)..(t - s), ζ (t₀ + s + u) ω) = ∫ u in Ioc (t₀ + s) (t₀ + t), ζ u ω := by
    rw [intervalIntegral.integral_comp_add_left (fun x ↦ ζ x ω) (t₀ + s), add_zero,
      show t₀ + s + (t - s) = t₀ + t by ring,
      intervalIntegral.integral_of_le (by linarith)]
  rw [h_it, h_is, h_its]
  have hunion :
      (∫ u in Ioc t₀ (t₀ + t), ζ u ω) =
        (∫ u in Ioc t₀ (t₀ + s), ζ u ω) + ∫ u in Ioc (t₀ + s) (t₀ + t), ζ u ω := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc (by linarith : t₀ ≤ t₀ + s) (by linarith : t₀ + s ≤ t₀ + t)]
    exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hω.mono_set (Ioc_subset_Ioc le_rfl (by linarith)))
      (hω.mono_set (Ioc_subset_Ioc (by linarith) le_rfl))
  linarith

private lemma norm_intervalNoiseIntegral_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {ζ : ℝ → Ω → ℝ} {P : Measure Ω} {C : ℝ → ℝ} (hζ : IsMSContinuousProcess ζ P C)
    (t₀ : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ‖intervalNoiseIntegral ζ P t₀ t - intervalNoiseIntegral ζ P t₀ s‖ ≤
      Real.sqrt (C 0) * |t - s| := by
  have hC0 : 0 ≤ C 0 := hζ.2.1.nonneg_zero
  rcases le_total s t with hst | hts
  · rw [intervalNoiseIntegral_sub_of_le hζ t₀ hs hst, abs_of_nonneg (sub_nonneg.mpr hst)]
    have hsqrt := Real.sqrt_le_sqrt (norm_intervalNoiseIntegral_sq_le hζ (t₀ + s)
      (sub_nonneg.mpr hst))
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hC0,
      Real.sqrt_sq (sub_nonneg.mpr hst)] at hsqrt
    exact hsqrt
  · rw [norm_sub_rev, intervalNoiseIntegral_sub_of_le hζ t₀ ht hts, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hts)]
    have hsqrt := Real.sqrt_le_sqrt (norm_intervalNoiseIntegral_sq_le hζ (t₀ + t)
      (sub_nonneg.mpr hts))
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hC0,
      Real.sqrt_sq (sub_nonneg.mpr hts)] at hsqrt
    exact hsqrt

private lemma continuousOn_intervalNoiseIntegral {Ω : Type*} [MeasurableSpace Ω]
    {ζ : ℝ → Ω → ℝ} {P : Measure Ω} {C : ℝ → ℝ} (hζ : IsMSContinuousProcess ζ P C)
    (t₀ : ℝ) :
    ContinuousOn (intervalNoiseIntegral ζ P t₀) (Set.Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  have hpos : 0 < Real.sqrt (C 0) + 1 := by positivity
  refine ⟨ε / (Real.sqrt (C 0) + 1), div_pos hε hpos, fun s hs hdist ↦ ?_⟩
  rw [dist_eq_norm]
  rw [Real.dist_eq] at hdist
  have hle := norm_intervalNoiseIntegral_sub_le hζ t₀ ht hs
  have h1 : Real.sqrt (C 0) * |s - t| ≤ Real.sqrt (C 0) * (ε / (Real.sqrt (C 0) + 1)) :=
    mul_le_mul_of_nonneg_left hdist.le (Real.sqrt_nonneg _)
  have h2 : Real.sqrt (C 0) * (ε / (Real.sqrt (C 0) + 1)) <
      (Real.sqrt (C 0) + 1) * (ε / (Real.sqrt (C 0) + 1)) :=
    mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hε hpos)
  rw [mul_div_cancel₀ _ hpos.ne'] at h2
  exact (hle.trans h1).trans_lt h2

private lemma continuous_inner_intervalNoiseIntegral {Ω : Type*} [MeasurableSpace Ω]
    {ζ : ℝ → Ω → ℝ} {P : Measure Ω} {C : ℝ → ℝ} (hζ : IsMSContinuousProcess ζ P C)
    (t₀ : ℝ) (y : Lp ℝ 2 P) :
    ContinuousOn (fun t : ℝ ↦ @inner ℝ _ _ y (intervalNoiseIntegral ζ P t₀ t)) (Set.Ici 0) :=
  continuousOn_const.inner (continuousOn_intervalNoiseIntegral hζ t₀)

private lemma continuousOn_norm_deployedContinuousState_sq {Ω : Type*} [MeasurableSpace Ω]
    {ζ : ℝ → Ω → ℝ} {P : Measure Ω} {C : ℝ → ℝ} (hζ : IsMSContinuousProcess ζ P C)
    (κ h : ℝ) (n : ℤ) :
    ContinuousOn (fun t : ℝ ↦ ‖deployedContinuousState ζ P κ h n t‖ ^ 2) (Set.Ici 0) := by
  have hlin : ContinuousOn
      (fun t : ℝ ↦ (1 - κ * t / h) • deployedFilterState (intervalAvgProcess ζ P h) κ h n)
      (Set.Ici 0) :=
    ((continuous_const.sub ((continuous_const.mul continuous_id).div_const h)).smul
      continuous_const).continuousOn
  have hsum : ContinuousOn (deployedContinuousState ζ P κ h n) (Set.Ici 0) :=
    hlin.add (continuousOn_intervalNoiseIntegral hζ ((n : ℝ) * h))
  exact (hsum.norm).pow 2

private lemma integral_one_sub_mul_div_sq {κ h : ℝ} (hh : h ≠ 0) :
    (∫ t in (0 : ℝ)..h, (1 - κ * t / h) ^ 2) = h * (1 - κ + κ ^ 2 / 3) := by
  have h_eq : (fun t : ℝ ↦ (1 - κ * t / h) ^ 2) =
      fun t : ℝ ↦ 1 - (2 * κ / h) * t ^ 1 + (κ / h) ^ 2 * t ^ 2 := by
    ext t; ring
  rw [h_eq]
  have h1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 h :=
    continuous_const.intervalIntegrable 0 h
  have h2 : IntervalIntegrable (fun t : ℝ ↦ (2 * κ / h) * t ^ 1) volume 0 h :=
    (continuous_const.mul (continuous_id.pow 1)).intervalIntegrable 0 h
  have h3 : IntervalIntegrable (fun t : ℝ ↦ (κ / h) ^ 2 * t ^ 2) volume 0 h :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 h
  rw [intervalIntegral.integral_add (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow 1, integral_pow 2]
  simp only [sub_zero, smul_eq_mul, mul_one]
  norm_num
  field_simp [hh]

private lemma abs_continuousStateCostAvg_le {Ω : Type*} [MeasurableSpace Ω]
    {ζ : ℝ → Ω → ℝ} {P : Measure Ω} {C : ℝ → ℝ} (hζ : IsMSContinuousProcess ζ P C)
    (q : ℝ) {κ h : ℝ} (hκ : κ ∈ Set.Ioo 0 2) (hh : 0 < h) (n : ℤ) :
    |continuousStateCostAvg ζ P q κ h n| ≤
      |q| * (2 * deployedSecondMoment C κ h * (1 - κ + κ ^ 2 / 3) + 2 * C 0 * h ^ 2 / 3) := by
  have hv_sq : ‖deployedFilterState (intervalAvgProcess ζ P h) κ h n‖ ^ 2 =
      deployedSecondMoment C κ h :=
    deployedFilterState_norm_sq_eq hζ.2.1 hκ hh
      (inner_intervalAvgProcess_eq_intervalAvgAutocov hζ hh) n
  have hpt : ∀ t ∈ Icc (0 : ℝ) h,
      ‖deployedContinuousState ζ P κ h n t‖ ^ 2 ≤
        2 * deployedSecondMoment C κ h * (1 - κ * t / h) ^ 2 + 2 * C 0 * t ^ 2 := by
    intro t ht
    rw [deployedContinuousState_def]
    set v := deployedFilterState (intervalAvgProcess ζ P h) κ h n
    set w := intervalNoiseIntegral ζ P ((n : ℝ) * h) t
    have htri : ‖(1 - κ * t / h) • v + w‖ ≤ |1 - κ * t / h| * ‖v‖ + ‖w‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
    have h1 : ‖(1 - κ * t / h) • v + w‖ ^ 2 ≤ (|1 - κ * t / h| * ‖v‖ + ‖w‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hnoise : ‖w‖ ^ 2 ≤ C 0 * t ^ 2 := norm_intervalNoiseIntegral_sq_le hζ ((n : ℝ) * h) ht.1
    have hsq1 : (|1 - κ * t / h| * ‖v‖) ^ 2 = deployedSecondMoment C κ h * (1 - κ * t / h) ^ 2 := by
      rw [mul_pow, sq_abs, hv_sq, mul_comm]
    nlinarith [h1, hsq1, hnoise, sq_nonneg (|1 - κ * t / h| * ‖v‖ - ‖w‖)]
  have hint_lhs : IntervalIntegrable
      (fun t : ℝ ↦ ‖deployedContinuousState ζ P κ h n t‖ ^ 2) volume 0 h :=
    ((continuousOn_norm_deployedContinuousState_sq hζ κ h n).mono
      (by rw [Set.uIcc_of_le hh.le]; exact fun t ht ↦ ht.1)).intervalIntegrable
  have hint_rhs1 : IntervalIntegrable
      (fun t : ℝ ↦ 2 * deployedSecondMoment C κ h * (1 - κ * t / h) ^ 2) volume 0 h :=
    (continuous_const.mul
      ((continuous_const.sub ((continuous_const.mul continuous_id).div_const h)).pow 2)
      ).intervalIntegrable 0 h
  have hint_rhs2 : IntervalIntegrable (fun t : ℝ ↦ 2 * C 0 * t ^ 2) volume 0 h :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 h
  have hint_le :
      (∫ t in (0 : ℝ)..h, ‖deployedContinuousState ζ P κ h n t‖ ^ 2) ≤
        ∫ t in (0 : ℝ)..h,
          (2 * deployedSecondMoment C κ h * (1 - κ * t / h) ^ 2 + 2 * C 0 * t ^ 2) :=
    intervalIntegral.integral_mono_on hh.le hint_lhs (hint_rhs1.add hint_rhs2) hpt
  have hrhs_eval :
      (∫ t in (0 : ℝ)..h,
        (2 * deployedSecondMoment C κ h * (1 - κ * t / h) ^ 2 + 2 * C 0 * t ^ 2)) =
        h * (2 * deployedSecondMoment C κ h * (1 - κ + κ ^ 2 / 3) + 2 * C 0 * h ^ 2 / 3) := by
    rw [intervalIntegral.integral_add hint_rhs1 hint_rhs2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_one_sub_mul_div_sq hh.ne', integral_pow 2]
    norm_num
    ring
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..h, ‖deployedContinuousState ζ P κ h n t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hh.le fun _ _ ↦ sq_nonneg _
  rw [continuousStateCostAvg, abs_mul,
    abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hh.le) hnonneg)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg q)
  rw [hrhs_eval] at hint_le
  calc
    h⁻¹ * ∫ t in (0 : ℝ)..h, ‖deployedContinuousState ζ P κ h n t‖ ^ 2
      ≤ h⁻¹ * (h * (2 * deployedSecondMoment C κ h * (1 - κ + κ ^ 2 / 3) +
          2 * C 0 * h ^ 2 / 3)) :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hh.le)
    _ = 2 * deployedSecondMoment C κ h * (1 - κ + κ ^ 2 / 3) + 2 * C 0 * h ^ 2 / 3 := by
        field_simp [hh.ne']

/-- **Continuous-time Theorem 3 (`\label{thm:cost}`, Appendix B Step 4)**: for any genuine
stationary mean-square-continuous disturbance process `ζ` on `(Ω, P)` with autocovariance `C`,
every fixed `κ ∈ (0, 2)`, and any weights `q, r : ℝ`, the continuous-time deployed cost
`deployedContinuousCost ζ P q r κ h n` converges to `r * C 0` as `h → 0⁺`. -/
theorem tendsto_deployedContinuousCost {Ω : Type*} [MeasurableSpace Ω]
    {ζ : ℝ → Ω → ℝ} {P : Measure Ω} {C : ℝ → ℝ} (hζ : IsMSContinuousProcess ζ P C)
    (q r : ℝ) {κ : ℝ} (hκ : κ ∈ Set.Ioo 0 2) (n : ℤ) :
    Tendsto (fun h ↦ deployedContinuousCost ζ P q r κ h n) (𝓝[>] 0) (𝓝 (r * C 0)) := by
  have hsq_zero : Tendsto (fun h : ℝ ↦ h ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds).pow 2 :
      Tendsto (fun h : ℝ ↦ h ^ 2) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ 2)))
  have hstate_rhs :
      Tendsto
        (fun h : ℝ ↦ |q| * (2 * deployedSecondMoment C κ h * (1 - κ + κ ^ 2 / 3) +
          2 * C 0 * h ^ 2 / 3))
        (𝓝[>] 0) (𝓝 0) := by
    have hm2 := tendsto_deployedSecondMoment_of_tendsto hζ.2.1 hκ tendsto_const_nhds
    have h1 :
        Tendsto (fun h : ℝ ↦ 2 * deployedSecondMoment C κ h * (1 - κ + κ ^ 2 / 3))
          (𝓝[>] 0) (𝓝 0) := by
      simpa using
        ((tendsto_const_nhds (x := (2 : ℝ))).mul hm2).mul
          (tendsto_const_nhds (x := 1 - κ + κ ^ 2 / 3))
    have h2 : Tendsto (fun h : ℝ ↦ 2 * C 0 * h ^ 2 / 3) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := 2 * C 0)).mul hsq_zero).div_const 3
    simpa using (tendsto_const_nhds (x := |q|)).mul (h1.add h2)
  have hstate :
      Tendsto (fun h : ℝ ↦ continuousStateCostAvg ζ P q κ h n) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hstate_rhs)
    filter_upwards [self_mem_nhdsWithin] with h hh
    simpa [Real.norm_eq_abs] using abs_continuousStateCostAvg_le hζ q hκ hh n
  have hctrl :
      Tendsto
        (fun h : ℝ ↦
          r * (κ / h) ^ 2 * ‖deployedFilterState (intervalAvgProcess ζ P h) κ h n‖ ^ 2)
        (𝓝[>] 0) (𝓝 (r * C 0)) := by
    refine (tendsto_const_nhds.mul (tendsto_deployedControlPower hζ.2.1 hκ)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [deployedControlPower_def, deployedFilterState_norm_sq_eq hζ.2.1 hκ hh
      (inner_intervalAvgProcess_eq_intervalAvgAutocov hζ hh) n, mul_assoc]
  simpa [deployedContinuousCost] using hstate.add hctrl

/-- Exact intra-interval cross-term and `C 0 h² / 3` vs `∫₀^h E[(∫₀^t ζ_s ds)²] dt / h` remainder
separating `deployedContinuousCost` from the simplified closed-form expression `deployedCost`
(`\eqref{eq:m2closed}`). -/
noncomputable def deployedClosedFormCrossRemainder {Ω : Type*} [MeasurableSpace Ω]
    (ζ : ℝ → Ω → ℝ) (P : Measure Ω) (C : ℝ → ℝ) (κ h : ℝ) (n : ℤ) : ℝ :=
  h⁻¹ * ∫ t in (0 : ℝ)..h, ‖deployedContinuousState ζ P κ h n t‖ ^ 2 -
    (deployedSecondMoment C κ h * (1 - κ + κ ^ 2 / 3) + C 0 * h ^ 2 / 3)

/-- Exact `O(h²)` remainder bound between the genuine continuous-time deployed cost
`deployedContinuousCost` and the closed-form proxy `deployedCost` (`\eqref{eq:m2closed}`). -/
theorem abs_deployedContinuousCost_sub_deployedCost_le {Ω : Type*} [MeasurableSpace Ω]
    {ζ : ℝ → Ω → ℝ} {P : Measure Ω} {C : ℝ → ℝ} (hζ : IsMSContinuousProcess ζ P C)
    (q r : ℝ) {κ : ℝ} (hκ : κ ∈ Set.Ioo 0 2) (n : ℤ) :
    ∃ M ≥ 0, ∀ {h : ℝ}, 0 < h →
      |deployedContinuousCost ζ P q r κ h n - deployedCost C q r κ h| ≤ |q| * M * h ^ 2 := by
  have hC0 : 0 ≤ C 0 := hζ.2.1.nonneg_zero
  have hpoly_nonneg : 0 ≤ 1 - κ + κ ^ 2 / 3 := by nlinarith [sq_nonneg (κ - 3 / 2)]
  let S : ℝ := (∑' m : ℤ, |latticeWeight κ m|) * C 0
  have hS_nonneg : 0 ≤ S := mul_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _) hC0
  refine ⟨S * (1 - κ + κ ^ 2 / 3) + C 0 / 3, by positivity, ?_⟩
  intro h hh
  have hv_sq : ‖deployedFilterState (intervalAvgProcess ζ P h) κ h n‖ ^ 2 =
      deployedSecondMoment C κ h :=
    deployedFilterState_norm_sq_eq hζ.2.1 hκ hh
      (inner_intervalAvgProcess_eq_intervalAvgAutocov hζ hh) n
  have hint_lhs : IntervalIntegrable
      (fun t : ℝ ↦ ‖deployedContinuousState ζ P κ h n t‖ ^ 2) volume 0 h :=
    ((continuousOn_norm_deployedContinuousState_sq hζ κ h n).mono
      (by rw [Set.uIcc_of_le hh.le]; exact fun t ht ↦ ht.1)).intervalIntegrable
  have hrem_eq :
      deployedClosedFormCrossRemainder ζ P C κ h n =
        h⁻¹ * (∫ t in (0 : ℝ)..h, ‖deployedContinuousState ζ P κ h n t‖ ^ 2) -
          (deployedSecondMoment C κ h * (1 - κ + κ ^ 2 / 3) + C 0 * h ^ 2 / 3) := by
    rw [deployedClosedFormCrossRemainder,
      intervalIntegral.integral_sub hint_lhs (continuous_const.intervalIntegrable 0 h),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [hh.ne']
  have hdiff :
      deployedContinuousCost ζ P q r κ h n - deployedCost C q r κ h =
        q * deployedClosedFormCrossRemainder ζ P C κ h n := by
    rw [deployedContinuousCost, continuousStateCostAvg, deployedCost_def, deployedControlPower_def,
      hrem_eq, hv_sq]
    ring
  rw [hdiff, abs_mul]
  have hA_nonneg :
      0 ≤ h⁻¹ * ∫ t in (0 : ℝ)..h, ‖deployedContinuousState ζ P κ h n t‖ ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hh.le)
      (intervalIntegral.integral_nonneg hh.le fun _ _ ↦ sq_nonneg _)
  have hA_le :
      h⁻¹ * ∫ t in (0 : ℝ)..h, ‖deployedContinuousState ζ P κ h n t‖ ^ 2 ≤
        2 * (deployedSecondMoment C κ h * (1 - κ + κ ^ 2 / 3) + C 0 * h ^ 2 / 3) := by
    have h1 := abs_continuousStateCostAvg_le hζ 1 hκ hh n
    rw [continuousStateCostAvg, one_mul, abs_one, one_mul, abs_of_nonneg hA_nonneg] at h1
    linarith
  have hrem_le :
      |deployedClosedFormCrossRemainder ζ P C κ h n| ≤
        deployedSecondMoment C κ h * (1 - κ + κ ^ 2 / 3) + C 0 * h ^ 2 / 3 := by
    rw [hrem_eq, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hcov_le : latticeCovSum C κ h ≤ S := by
    have hs_dom : Summable (fun m : ℤ ↦ |latticeWeight κ m| * C 0) :=
      (summable_abs_latticeWeight hκ).mul_right (C 0)
    have hpt : ∀ m : ℤ, ‖latticeWeight κ m * intervalAvgAutocov C h m‖ ≤
        |latticeWeight κ m| * C 0 := fun m ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_intervalAvgAutocov_le hζ.2.1 hh m) (abs_nonneg _)
    have hs := Summable.of_norm_bounded hs_dom hpt
    calc
      latticeCovSum C κ h
        ≤ |latticeCovSum C κ h| := le_abs_self _
      _ = ‖∑' m : ℤ, latticeWeight κ m * intervalAvgAutocov C h m‖ := by
          rw [latticeCovSum_def, Real.norm_eq_abs]
      _ ≤ ∑' m : ℤ, ‖latticeWeight κ m * intervalAvgAutocov C h m‖ :=
          norm_tsum_le_tsum_norm hs.norm
      _ ≤ ∑' m : ℤ, |latticeWeight κ m| * C 0 := Summable.tsum_le_tsum hpt hs.norm hs_dom
      _ = S := by dsimp [S]; rw [tsum_mul_right]
  have hm2_le : deployedSecondMoment C κ h ≤ S * h ^ 2 := by
    rw [deployedSecondMoment_def]
    nlinarith [sq_nonneg h]
  have hB_le :
      deployedSecondMoment C κ h * (1 - κ + κ ^ 2 / 3) + C 0 * h ^ 2 / 3 ≤
        (S * (1 - κ + κ ^ 2 / 3) + C 0 / 3) * h ^ 2 := by
    have := mul_le_mul_of_nonneg_right hm2_le hpoly_nonneg
    linarith
  calc
    |q| * |deployedClosedFormCrossRemainder ζ P C κ h n|
      ≤ |q| * ((S * (1 - κ + κ ^ 2 / 3) + C 0 / 3) * h ^ 2) :=
        mul_le_mul_of_nonneg_left (hrem_le.trans hB_le) (abs_nonneg q)
    _ = |q| * (S * (1 - κ + κ ^ 2 / 3) + C 0 / 3) * h ^ 2 := by ring

/-! ### 7. Unconditional Continuous-Time Stationary Spectral OU and Harmonic Gaussian Witnesses -/

/-- Spectral product probability measure `(cauchyMeasure 0 γ.toNNReal) ⊗ N(0, C₀) ⊗ N(0, C₀)` on
`ℝ × ℝ × ℝ` realizing the Ornstein–Uhlenbeck covariance `C₀ e^{-γ |τ|}` via Bochner's theorem. -/
noncomputable def ouSpectralMeasure (C₀ γ : ℝ) : Measure (ℝ × ℝ × ℝ) :=
  (cauchyMeasure 0 γ.toNNReal).prod
    ((gaussianReal 0 C₀.toNNReal).prod (gaussianReal 0 C₀.toNNReal))

theorem ouSpectralMeasure_def (C₀ γ : ℝ) :
    ouSpectralMeasure C₀ γ =
      (cauchyMeasure 0 γ.toNNReal).prod
        ((gaussianReal 0 C₀.toNNReal).prod (gaussianReal 0 C₀.toNNReal)) := by rfl

/-- Smooth-path spectral Ornstein–Uhlenbeck realization
`ζ_t(ω₁, z₁, z₂) = z₁ cos(ω₁ t) + z₂ sin(ω₁ t)`. -/
noncomputable def ouSpectralProcess (t : ℝ) (ω : ℝ × ℝ × ℝ) : ℝ :=
  ω.2.1 * Real.cos (ω.1 * t) + ω.2.2 * Real.sin (ω.1 * t)

theorem ouSpectralProcess_def (t : ℝ) (ω : ℝ × ℝ × ℝ) :
    ouSpectralProcess t ω = ω.2.1 * Real.cos (ω.1 * t) + ω.2.2 * Real.sin (ω.1 * t) := by rfl

private lemma memLp_fst_gaussianPair (C₀ : ℝ) :
    MemLp (Prod.fst : ℝ × ℝ → ℝ) 2
      ((gaussianReal 0 C₀.toNNReal).prod (gaussianReal 0 C₀.toNNReal)) :=
  (memLp_id_gaussianReal 2).comp_measurePreserving measurePreserving_fst

private lemma memLp_snd_gaussianPair (C₀ : ℝ) :
    MemLp (Prod.snd : ℝ × ℝ → ℝ) 2
      ((gaussianReal 0 C₀.toNNReal).prod (gaussianReal 0 C₀.toNNReal)) :=
  (memLp_id_gaussianReal 2).comp_measurePreserving measurePreserving_snd

private lemma abs_mul_cos_add_sin_le (x y θ : ℝ) :
    |x * Real.cos θ + y * Real.sin θ| ≤ |x| + |y| := by
  calc |x * Real.cos θ + y * Real.sin θ|
      ≤ |x * Real.cos θ| + |y * Real.sin θ| := abs_add_le _ _
    _ = |x| * |Real.cos θ| + |y| * |Real.sin θ| := by rw [abs_mul, abs_mul]
    _ ≤ |x| * 1 + |y| * 1 := add_le_add
        (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _))
    _ = |x| + |y| := by ring

private lemma integral_sq_gaussianReal_zero {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 C₀.toNNReal = C₀ := by
  have hvar : Var[id; gaussianReal 0 C₀.toNNReal] = C₀ := by
    rw [variance_id_gaussianReal, Real.coe_toNNReal C₀ hC₀]
  have hdef : Var[id; gaussianReal 0 C₀.toNNReal] =
      ∫ x : ℝ, (x - ∫ y : ℝ, y ∂gaussianReal 0 C₀.toNNReal) ^ 2 ∂gaussianReal 0 C₀.toNNReal :=
    variance_eq_integral (memLp_id_gaussianReal 2).aemeasurable
  rw [integral_id_gaussianReal] at hdef
  simpa [sub_zero] using hdef.symm.trans hvar

private lemma integral_linearComb_gaussianPair (C₀ a b : ℝ) :
    ∫ p : ℝ × ℝ, (p.1 * a + p.2 * b)
      ∂((gaussianReal 0 C₀.toNNReal).prod (gaussianReal 0 C₀.toNNReal)) = 0 := by
  set P₂ := (gaussianReal 0 C₀.toNNReal).prod (gaussianReal 0 C₀.toNNReal)
  have h1 : Integrable (fun p : ℝ × ℝ ↦ p.1 * a) P₂ :=
    ((memLp_fst_gaussianPair C₀).integrable one_le_two).mul_const a
  have h2 : Integrable (fun p : ℝ × ℝ ↦ p.2 * b) P₂ :=
    ((memLp_snd_gaussianPair C₀).integrable one_le_two).mul_const b
  rw [integral_add h1 h2, integral_mul_const, integral_mul_const]
  have hp1 : ∫ p : ℝ × ℝ, p.1 ∂P₂ = 0 := by
    simpa [P₂, integral_id_gaussianReal] using
      integral_prod_mul (μ := gaussianReal 0 C₀.toNNReal) (ν := gaussianReal 0 C₀.toNNReal)
        (fun x : ℝ ↦ x) (fun _ : ℝ ↦ (1 : ℝ))
  have hp2 : ∫ p : ℝ × ℝ, p.2 ∂P₂ = 0 := by
    simpa [P₂, integral_id_gaussianReal] using
      integral_prod_mul (μ := gaussianReal 0 C₀.toNNReal) (ν := gaussianReal 0 C₀.toNNReal)
        (fun _ : ℝ ↦ (1 : ℝ)) (fun y : ℝ ↦ y)
  rw [hp1, hp2]; ring

private lemma integral_mul_linearComb_gaussianPair {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (a₁ b₁ a₂ b₂ : ℝ) :
    ∫ p : ℝ × ℝ, (p.1 * a₁ + p.2 * b₁) * (p.1 * a₂ + p.2 * b₂)
      ∂((gaussianReal 0 C₀.toNNReal).prod (gaussianReal 0 C₀.toNNReal)) =
      C₀ * (a₁ * a₂ + b₁ * b₂) := by
  set P₂ := (gaussianReal 0 C₀.toNNReal).prod (gaussianReal 0 C₀.toNNReal)
  have hf := memLp_fst_gaussianPair C₀
  have hs := memLp_snd_gaussianPair C₀
  have h11 : Integrable (fun p : ℝ × ℝ ↦ (a₁ * a₂) * p.1 ^ 2) P₂ :=
    hf.integrable_sq.const_mul (a₁ * a₂)
  have h12 : Integrable (fun p : ℝ × ℝ ↦ (a₁ * b₂ + b₁ * a₂) * (p.1 * p.2)) P₂ :=
    (hf.integrable_mul hs).const_mul (a₁ * b₂ + b₁ * a₂)
  have h112 : Integrable
      (fun p : ℝ × ℝ ↦ (a₁ * a₂) * p.1 ^ 2 + (a₁ * b₂ + b₁ * a₂) * (p.1 * p.2)) P₂ :=
    h11.add h12
  have h22 : Integrable (fun p : ℝ × ℝ ↦ (b₁ * b₂) * p.2 ^ 2) P₂ :=
    hs.integrable_sq.const_mul (b₁ * b₂)
  have hexp :
      (fun p : ℝ × ℝ ↦ (p.1 * a₁ + p.2 * b₁) * (p.1 * a₂ + p.2 * b₂)) =
        fun p : ℝ × ℝ ↦ ((a₁ * a₂) * p.1 ^ 2 + (a₁ * b₂ + b₁ * a₂) * (p.1 * p.2)) +
          (b₁ * b₂) * p.2 ^ 2 := by ext p; ring
  rw [hexp, integral_add h112 h22, integral_add h11 h12,
    integral_const_mul, integral_const_mul, integral_const_mul]
  have hp11 : ∫ p : ℝ × ℝ, p.1 ^ 2 ∂P₂ = C₀ := by
    have h := integral_prod_mul (μ := gaussianReal 0 C₀.toNNReal) (ν := gaussianReal 0 C₀.toNNReal)
      (fun x : ℝ ↦ x ^ 2) (fun _ : ℝ ↦ (1 : ℝ))
    simpa [P₂, integral_sq_gaussianReal_zero hC₀] using h
  have hp22 : ∫ p : ℝ × ℝ, p.2 ^ 2 ∂P₂ = C₀ := by
    have h := integral_prod_mul (μ := gaussianReal 0 C₀.toNNReal) (ν := gaussianReal 0 C₀.toNNReal)
      (fun _ : ℝ ↦ (1 : ℝ)) (fun y : ℝ ↦ y ^ 2)
    simpa [P₂, integral_sq_gaussianReal_zero hC₀] using h
  have hp12 : ∫ p : ℝ × ℝ, p.1 * p.2 ∂P₂ = 0 := by
    simpa [P₂, integral_id_gaussianReal] using
      integral_prod_mul (μ := gaussianReal 0 C₀.toNNReal) (ν := gaussianReal 0 C₀.toNNReal)
        (fun x : ℝ ↦ x) (fun y : ℝ ↦ y)
  rw [hp11, hp12, hp22]; ring

private lemma integral_cos_mul_cauchyMeasure {γ : ℝ} (hγ : 0 ≤ γ) (τ : ℝ) :
    ∫ ω₁ : ℝ, Real.cos (ω₁ * τ) ∂cauchyMeasure 0 γ.toNNReal = Real.exp (-γ * |τ|) := by
  let μ := cauchyMeasure 0 γ.toNNReal
  have hint : Integrable (fun ω₁ : ℝ ↦ Complex.exp ((τ : ℂ) * ω₁ * Complex.I)) μ := by
    refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun ω₁ ↦ ?_)
    have hnorm : ‖Complex.exp (((τ * ω₁ : ℝ) : ℂ) * Complex.I)‖ = 1 :=
      Complex.norm_exp_ofReal_mul_I (τ * ω₁)
    simpa [mul_assoc] using hnorm.le
  have hre :
      ∫ ω₁ : ℝ, (Complex.exp ((τ : ℂ) * ω₁ * Complex.I)).re ∂μ =
        (∫ ω₁ : ℝ, Complex.exp ((τ : ℂ) * ω₁ * Complex.I) ∂μ).re :=
    Complex.reCLM.integral_comp_comm hint
  have hlhs :
      (fun ω₁ : ℝ ↦ (Complex.exp ((τ : ℂ) * ω₁ * Complex.I)).re) =
        fun ω₁ : ℝ ↦ Real.cos (ω₁ * τ) := by
    ext ω₁
    rw [show (τ : ℂ) * (ω₁ : ℂ) * Complex.I = ((τ * ω₁ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, mul_comm]
  have hchar := TauCeti.Probability.charFun_cauchyMeasure 0 γ.toNNReal τ
  rw [charFun_apply_real] at hchar
  rw [← hlhs, hre, hchar]
  have hrhs :
      (τ : ℂ) * (0 : ℝ) * Complex.I - ((γ.toNNReal : ℝ) : ℂ) * |τ| =
        ((-γ * |τ| : ℝ) : ℂ) := by
    rw [Real.coe_toNNReal γ hγ]; push_cast; ring
  rw [hrhs, ← Complex.ofReal_exp, Complex.ofReal_re]

/-- **Unconditional non-vacuity witness for `IsMSContinuousProcess`**: for `0 ≤ C₀` and `0 < γ`,
`ouSpectralProcess` on `(ℝ × ℝ × ℝ, ouSpectralMeasure C₀ γ)` is a genuine continuous-time
stationary mean-square-continuous process with exact Ornstein–Uhlenbeck autocovariance
`expAutocov C₀ γ`. -/
theorem isMSContinuousProcess_ouSpectralProcess {C₀ γ : ℝ} (hC₀ : 0 ≤ C₀) (hγ : 0 < γ) :
    IsMSContinuousProcess ouSpectralProcess (ouSpectralMeasure C₀ γ) (expAutocov C₀ γ) := by
  have hprob : IsProbabilityMeasure (ouSpectralMeasure C₀ γ) := by
    rw [ouSpectralMeasure_def]; infer_instance
  have hz1 : MemLp (fun ω : ℝ × ℝ × ℝ ↦ ω.2.1) 2 (ouSpectralMeasure C₀ γ) := by
    rw [ouSpectralMeasure_def]
    exact (memLp_fst_gaussianPair C₀).comp_measurePreserving measurePreserving_snd
  have hz2 : MemLp (fun ω : ℝ × ℝ × ℝ ↦ ω.2.2) 2 (ouSpectralMeasure C₀ γ) := by
    rw [ouSpectralMeasure_def]
    exact (memLp_snd_gaussianPair C₀).comp_measurePreserving measurePreserving_snd
  have hmem : ∀ t : ℝ, MemLp (ouSpectralProcess t) 2 (ouSpectralMeasure C₀ γ) := fun t ↦ by
    have hfun : ouSpectralProcess t =
        fun ω : ℝ × ℝ × ℝ ↦ ω.2.1 * Real.cos (ω.1 * t) + ω.2.2 * Real.sin (ω.1 * t) := by
      ext ω; exact ouSpectralProcess_def t ω
    refine MemLp.mono (hz1.norm.add hz2.norm) (by rw [hfun]; fun_prop)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [ouSpectralProcess_def, Pi.add_apply, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (abs_mul_cos_add_sin_le ω.2.1 ω.2.2 (ω.1 * t)).trans
      (le_abs_self (‖ω.2.1‖ + ‖ω.2.2‖))
  refine ⟨hprob, isMSContinuousAutocov_expAutocov hC₀ hγ.le, hmem, ?_, ?_, ?_⟩
  · intro t
    rw [ouSpectralMeasure_def, integral_prod _ (by
      rw [← ouSpectralMeasure_def]; exact (hmem t).integrable one_le_two)]
    simp_rw [ouSpectralProcess_def, integral_linearComb_gaussianPair, integral_zero]
  · intro s t
    rw [ouSpectralMeasure_def, integral_prod _ (by
      rw [← ouSpectralMeasure_def]; exact (hmem s).integrable_mul (hmem t))]
    simp_rw [ouSpectralProcess_def, integral_mul_linearComb_gaussianPair hC₀]
    have hcos :
        (fun ω₁ : ℝ ↦
          C₀ * (Real.cos (ω₁ * s) * Real.cos (ω₁ * t) +
            Real.sin (ω₁ * s) * Real.sin (ω₁ * t))) =
          fun ω₁ : ℝ ↦ C₀ * Real.cos (ω₁ * (t - s)) := by
      ext ω₁; congr 1; rw [mul_sub, Real.cos_sub]; ring
    rw [hcos, integral_const_mul, integral_cos_mul_cauchyMeasure hγ.le (t - s), expAutocov_def]
  · have hfun : Function.uncurry ouSpectralProcess =
        fun p : ℝ × ℝ × ℝ × ℝ ↦
          p.2.2.1 * Real.cos (p.2.1 * p.1) + p.2.2.2 * Real.sin (p.2.1 * p.1) := by
      ext p; exact ouSpectralProcess_def p.1 p.2
    rw [hfun]
    exact (by fun_prop : Measurable fun p : ℝ × ℝ × ℝ × ℝ ↦
      p.2.2.1 * Real.cos (p.2.1 * p.1) + p.2.2.2 * Real.sin (p.2.1 * p.1)).aemeasurable

/-- Unconditional instantiation of continuous-time Theorem 3 (`tendsto_deployedContinuousCost`) on
the genuine continuous-time spectral Ornstein–Uhlenbeck process `ouSpectralProcess`. -/
theorem tendsto_deployedContinuousCost_ouSpectralProcess {C₀ γ : ℝ} (hC₀ : 0 ≤ C₀) (hγ : 0 < γ)
    (q r : ℝ) {κ : ℝ} (hκ : κ ∈ Set.Ioo 0 2) (n : ℤ) :
    Tendsto (fun h ↦ deployedContinuousCost ouSpectralProcess (ouSpectralMeasure C₀ γ) q r κ h n)
      (𝓝[>] 0) (𝓝 (r * C₀)) := by
  simpa [expAutocov_zero] using
    tendsto_deployedContinuousCost (isMSContinuousProcess_ouSpectralProcess hC₀ hγ) q r hκ n

/-- Stationary Gaussian harmonic oscillation `ζ_t(z₁, z₂) = z₁ cos(ω₀ t) + z₂ sin(ω₀ t)` on
`(ℝ × ℝ, N(0, C₀) ⊗ N(0, C₀))`. -/
noncomputable def harmonicGaussianProcess (ω₀ : ℝ) (t : ℝ) (ω : ℝ × ℝ) : ℝ :=
  ω.1 * Real.cos (ω₀ * t) + ω.2 * Real.sin (ω₀ * t)

theorem harmonicGaussianProcess_def (ω₀ : ℝ) (t : ℝ) (ω : ℝ × ℝ) :
    harmonicGaussianProcess ω₀ t ω =
      ω.1 * Real.cos (ω₀ * t) + ω.2 * Real.sin (ω₀ * t) := by rfl

/-- `harmonicGaussianProcess ω₀` is a genuine Mathlib `IsGaussianProcess` under the product
Gaussian law `N(0, C₀) ⊗ N(0, C₀)`. -/
theorem isGaussianProcess_harmonicGaussianProcess (C₀ ω₀ : ℝ) :
    IsGaussianProcess (harmonicGaussianProcess ω₀)
      ((gaussianReal 0 C₀.toNNReal).prod (gaussianReal 0 C₀.toNNReal)) where
  hasGaussianLaw I := by
    let L : (ℝ × ℝ) →L[ℝ] (I → ℝ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun ω s ↦ ω.1 * Real.cos (ω₀ * s.1) + ω.2 * Real.sin (ω₀ * s.1)
          map_add' := fun x y ↦ by ext s; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
          map_smul' := fun c x ↦ by
            ext s; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Pi.smul_apply,
              RingHom.id_apply]; ring }
    have hcomp :
        (fun ω ↦ I.restrict (harmonicGaussianProcess ω₀ · ω)) = L ∘ id := by
      ext ω s; simp [L, harmonicGaussianProcess_def]
    rw [hcomp]
    exact (IsGaussian.hasGaussianLaw_id (μ :=
      (gaussianReal 0 C₀.toNNReal).prod (gaussianReal 0 C₀.toNNReal))).map L

/-- For `0 ≤ C₀`, `τ ↦ C₀ * Real.cos (ω₀ * τ)` satisfies `IsMSContinuousAutocov`. -/
theorem isMSContinuousAutocov_harmonicAutocov {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (ω₀ : ℝ) :
    IsMSContinuousAutocov (fun τ : ℝ ↦ C₀ * Real.cos (ω₀ * τ)) where
  nonneg_zero := by simpa using hC₀
  even τ := by simp [mul_neg, Real.cos_neg]
  abs_le_zero τ := by
    simpa [abs_mul, abs_of_nonneg hC₀] using
      mul_le_of_le_one_right hC₀ (Real.abs_cos_le_one (ω₀ * τ))
  continuous_autocov := by fun_prop

/-- `harmonicGaussianProcess ω₀` on `N(0, C₀) ⊗ N(0, C₀)` satisfies `IsMSContinuousProcess`
with cosine autocovariance `τ ↦ C₀ * Real.cos (ω₀ * τ)`. -/
theorem isMSContinuousProcess_harmonicGaussianProcess {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (ω₀ : ℝ) :
    IsMSContinuousProcess (harmonicGaussianProcess ω₀)
      ((gaussianReal 0 C₀.toNNReal).prod (gaussianReal 0 C₀.toNNReal))
      (fun τ : ℝ ↦ C₀ * Real.cos (ω₀ * τ)) := by
  have hmem : ∀ t : ℝ, MemLp (harmonicGaussianProcess ω₀ t) 2
      ((gaussianReal 0 C₀.toNNReal).prod (gaussianReal 0 C₀.toNNReal)) := fun t ↦ by
    have hfun : harmonicGaussianProcess ω₀ t =
        fun ω : ℝ × ℝ ↦ ω.1 * Real.cos (ω₀ * t) + ω.2 * Real.sin (ω₀ * t) := by
      ext ω; exact harmonicGaussianProcess_def ω₀ t ω
    refine MemLp.mono ((memLp_fst_gaussianPair C₀).norm.add (memLp_snd_gaussianPair C₀).norm)
      (by rw [hfun]; fun_prop) (Eventually.of_forall fun ω ↦ ?_)
    rw [harmonicGaussianProcess_def, Pi.add_apply, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs]
    exact (abs_mul_cos_add_sin_le ω.1 ω.2 (ω₀ * t)).trans (le_abs_self (‖ω.1‖ + ‖ω.2‖))
  refine ⟨inferInstance, isMSContinuousAutocov_harmonicAutocov hC₀ ω₀, hmem, ?_, ?_, ?_⟩
  · intro t
    simpa [harmonicGaussianProcess_def] using
      integral_linearComb_gaussianPair C₀ (Real.cos (ω₀ * t)) (Real.sin (ω₀ * t))
  · intro s t
    rw [show (fun ω : ℝ × ℝ ↦ harmonicGaussianProcess ω₀ s ω * harmonicGaussianProcess ω₀ t ω) =
        fun ω ↦ (ω.1 * Real.cos (ω₀ * s) + ω.2 * Real.sin (ω₀ * s)) *
          (ω.1 * Real.cos (ω₀ * t) + ω.2 * Real.sin (ω₀ * t)) by
      ext ω; simp only [harmonicGaussianProcess_def]]
    rw [integral_mul_linearComb_gaussianPair hC₀]
    dsimp only; rw [mul_sub, Real.cos_sub]; ring
  · have hfun : Function.uncurry (harmonicGaussianProcess ω₀) =
        fun p : ℝ × ℝ × ℝ ↦ p.2.1 * Real.cos (ω₀ * p.1) + p.2.2 * Real.sin (ω₀ * p.1) := by
      ext p; exact harmonicGaussianProcess_def ω₀ p.1 p.2
    rw [hfun]
    exact (by fun_prop : Measurable fun p : ℝ × ℝ × ℝ ↦
      p.2.1 * Real.cos (ω₀ * p.1) + p.2.2 * Real.sin (ω₀ * p.1)).aemeasurable

/-- Instantiation of continuous-time Theorem 3 (`tendsto_deployedContinuousCost`) on the
stationary Gaussian process `harmonicGaussianProcess ω₀`. -/
theorem tendsto_deployedContinuousCost_harmonicGaussianProcess {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (ω₀ q r : ℝ) {κ : ℝ} (hκ : κ ∈ Set.Ioo 0 2) (n : ℤ) :
    Tendsto
      (fun h ↦ deployedContinuousCost (harmonicGaussianProcess ω₀)
        ((gaussianReal 0 C₀.toNNReal).prod (gaussianReal 0 C₀.toNNReal)) q r κ h n)
      (𝓝[>] 0) (𝓝 (r * C₀)) := by
  simpa using tendsto_deployedContinuousCost
    (isMSContinuousProcess_harmonicGaussianProcess hC₀ ω₀) q r hκ n

end Papers.arxiv_2608_07228
