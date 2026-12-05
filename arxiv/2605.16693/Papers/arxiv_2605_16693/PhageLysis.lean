module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aanjaneya Kumar, James Holehouse,
   "Branching under First-Passage Resetting", arXiv:2605.16693 (v1),
   https://arxiv.org/abs/2605.16693v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_16693/README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Application to Bacteriophage Lysis and Analytical Yield-Delay Optimization

Formalization of the bacteriophage lysis application from Aanjaneya Kumar and James Holehouse,
"Branching under First-Passage Resetting" (`arXiv:2605.16693v1`, Main Text Eqs. 17--18 and
Supplemental Material Section S4), under standard Lean axioms:

1. **Two-stage phage Euler–Lotka equation & exponential adsorption Laplace transform**:
   factorizes the two-stage infection-cycle integral over independent `A` and `T_L`, connects
   adsorption densities to `LaplaceTransform.realLaplaceTransform`, and evaluates `expMeasure a`.
2. **Deterministic intracellular clock & linear burst law**: defines `phageLinearBurst`, reduces
   the deterministic phage Euler–Lotka equation for `τ > E`, proves existence and uniqueness of
   `detPhageGrowthRate a δ_P v E τ > -(a + δ_P)`, and characterizes `0 < lam`.
3. **Analytical lysis-time optimization**: proves existence and uniqueness of `λ^* > 0`
   (`phageOptimalGrowthRate`), defines `τ^* = E + (λ^*)⁻¹` (`phageOptimalLysisTime`), proves
   global strict optimality via `x ≤ Real.exp (x - 1)` (`isStrictMaxOn_detPhageGrowthRate`),
   and proves stationarity `HasDerivAt (detPhageGrowthRate a δ_P v E) 0 τ^*`.
4. **Shao–Wang & Wang parameter bounds**: verifies the effective adsorption rate scale and
   rigorous rational brackets `λ^* ∈ (2.73, 2.75)` and `60 * τ^* ∈ (49.8, 50.0)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_16693

open Filter LaplaceTransform MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal

/-! ### 1. Two-Stage Phage Euler–Lotka Equation & One-Step Adsorption Transform -/

section TwoStageEulerLotka

private lemma exp_phage_split (lam δ_P a t : ℝ) :
    Real.exp (-lam * (a + t)) * Real.exp (-δ_P * a) =
      Real.exp (-(lam + δ_P) * a) * Real.exp (-lam * t) := by
  rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-- Product factorization for the two-stage bacteriophage Euler–Lotka integral over independent
extracellular adsorption time `A` and intracellular lysis time `T_L` with removal rate `δ_P`
and measurable yield `m`. -/
theorem twoStage_phage_eulerLotka {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A T_L : Ω → ℝ} (h_indep : IndepFun A T_L P)
    (δ_P : ℝ) {m : ℝ → ℝ} (hm : Measurable m) (lam : ℝ)
    (hA_int : Integrable (fun ω ↦ Real.exp (-(lam + δ_P) * A ω)) P)
    (hT_int : Integrable (fun ω ↦ Real.exp (-lam * T_L ω) * m (T_L ω)) P) :
    ∫ ω, Real.exp (-lam * (A ω + T_L ω)) * Real.exp (-δ_P * A ω) * m (T_L ω) ∂P =
      (∫ ω, Real.exp (-(lam + δ_P) * A ω) ∂P) *
        (∫ ω, Real.exp (-lam * T_L ω) * m (T_L ω) ∂P) := by
  rw [show (fun ω ↦ Real.exp (-lam * (A ω + T_L ω)) * Real.exp (-δ_P * A ω) * m (T_L ω)) =
      fun ω ↦ Real.exp (-(lam + δ_P) * A ω) * (Real.exp (-lam * T_L ω) * m (T_L ω)) from
    funext fun ω ↦ by rw [exp_phage_split, mul_assoc]]
  simpa only [Function.comp_def, Pi.mul_apply] using
    (h_indep.comp (φ := fun x : ℝ ↦ Real.exp (-(lam + δ_P) * x))
      (ψ := fun t : ℝ ↦ Real.exp (-lam * t) * m t) (by fun_prop) (Measurable.mul (by fun_prop) hm)
    ).integral_fun_mul_eq_mul_integral hA_int.aestronglyMeasurable hT_int.aestronglyMeasurable

/-- Integrability of the two-stage bacteriophage Euler–Lotka integrand under independence. -/
theorem twoStage_phage_eulerLotka_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A T_L : Ω → ℝ} (h_indep : IndepFun A T_L P)
    (δ_P : ℝ) {m : ℝ → ℝ} (hm : Measurable m) (lam : ℝ)
    (hA_int : Integrable (fun ω ↦ Real.exp (-(lam + δ_P) * A ω)) P)
    (hT_int : Integrable (fun ω ↦ Real.exp (-lam * T_L ω) * m (T_L ω)) P) :
    Integrable
      (fun ω ↦ Real.exp (-lam * (A ω + T_L ω)) * Real.exp (-δ_P * A ω) * m (T_L ω)) P := by
  refine ((h_indep.comp (φ := fun x : ℝ ↦ Real.exp (-(lam + δ_P) * x))
    (ψ := fun t : ℝ ↦ Real.exp (-lam * t) * m t) (by fun_prop)
    (Measurable.mul (by fun_prop) hm)).integrable_mul hA_int hT_int).congr
      (ae_of_all P fun ω ↦ ?_)
  dsimp only [Function.comp_def, Pi.mul_apply]; rw [exp_phage_split, mul_assoc]

/-- For a nonnegative half-line density `g_A`, the exponential moment of `A` equals the
unilateral real Laplace transform `realLaplaceTransform g_A s`. -/
theorem integral_exp_neg_mul_withDensity_eq_realLaplaceTransform
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A : Ω → ℝ} {g_A : ℝ → ℝ}
    (hg_meas : Measurable g_A) (hg_nonneg : ∀ t, 0 ≤ t → 0 ≤ g_A t)
    (hA_law : HasLaw A (volume.withDensity fun t ↦ ENNReal.ofReal (if 0 ≤ t then g_A t else 0)) P)
    (s : ℝ) : ∫ ω, Real.exp (-s * A ω) ∂P = realLaplaceTransform g_A s := by
  have hcomp := hA_law.integral_comp (f := fun t ↦ Real.exp (-s * t)) (by fun_prop)
  dsimp only [Function.comp_def] at hcomp
  rw [hcomp, TauCeti.Probability.integral_withDensity_ofReal]
  · simp only [smul_eq_mul]
    rw [realLaplaceTransform_def, ← MeasureTheory.integral_Ici_eq_integral_Ioi,
      ← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ici 0)]
    · exact setIntegral_congr_fun measurableSet_Ici fun t ht ↦ by
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd (mem_Ici.mp ht) hn]; ring
    · exact fun t ht ↦ by
        rw [ite_eq_right_iff.mpr fun hle ↦ absurd (mem_Ici.mpr hle) ht, zero_mul]
  · exact (Measurable.ite measurableSet_Ici hg_meas measurable_const).aemeasurable
  · refine ae_of_all volume fun t ↦ ?_
    dsimp only
    split_ifs with ht
    · exact hg_nonneg t ht
    · exact le_rfl

/-- Expectation of `exp (-s * t)` under the exponential adsorption law `expMeasure a`. -/
theorem integral_exp_neg_mul_expMeasure {a s : ℝ} (ha : 0 < a) (hs : -a < s) :
    ∫ t, Real.exp (-s * t) ∂expMeasure a = a / (a + s) := by
  have hmgf := TauCeti.Probability.mgf_id_expMeasure ha (by linarith : -s < a)
  rw [ProbabilityTheory.mgf] at hmgf; simpa [id, sub_neg_eq_add] using hmgf

/-- Unilateral Laplace transform of the one-step adsorption kernel `t ↦ a * exp (-a * t)` and
its agreement with the integral against `ProbabilityTheory.expMeasure a`. -/
theorem oneStepSearch_laplace {a s : ℝ} (ha : 0 < a) (hs : -a < s) :
    realLaplaceTransform (fun t ↦ a * Real.exp (-a * t)) s = a / (a + s) ∧
      ∫ t, Real.exp (-s * t) ∂expMeasure a = a / (a + s) := by
  have hint := integral_exp_neg_mul_expMeasure ha hs
  refine ⟨?_, hint⟩
  have htr :=
    TauCeti.Probability.integral_expMeasure_eq_integral_Ioi ha (fun t ↦ Real.exp (-s * t))
  simp only [smul_eq_mul] at htr; rw [realLaplaceTransform_def, ← hint, htr]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
    rw [show -(a * t) = -a * t by ring]; ring

/-- Two-stage Euler–Lotka integral when the adsorption time `A` follows `expMeasure a`. -/
theorem twoStage_phage_eulerLotka_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A T_L : Ω → ℝ} {a δ_P lam : ℝ} {m : ℝ → ℝ}
    (h_indep : IndepFun A T_L P) (hA : Measurable A)
    (hm : Measurable m) (ha : 0 < a) (hlam : -(a + δ_P) < lam)
    (hA_law : HasLaw A (expMeasure a) P)
    (hT_int : Integrable (fun ω ↦ Real.exp (-lam * T_L ω) * m (T_L ω)) P) :
    ∫ ω, Real.exp (-lam * (A ω + T_L ω)) * Real.exp (-δ_P * A ω) * m (T_L ω) ∂P =
      (a / (a + lam + δ_P)) * (∫ ω, Real.exp (-lam * T_L ω) * m (T_L ω) ∂P) := by
  have hA_int_law : Integrable (fun t ↦ Real.exp (-(lam + δ_P) * t)) (expMeasure a) := by
    rw [TauCeti.Probability.integrable_exp_mul_expMeasure_iff ha]; linarith
  rw [twoStage_phage_eulerLotka h_indep δ_P hm lam
    ((hA_law.map_eq ▸ hA_int_law).comp_aemeasurable hA.aemeasurable) hT_int]
  have hcomp := hA_law.integral_comp (f := fun t ↦ Real.exp (-(lam + δ_P) * t)) (by fun_prop)
  dsimp only [Function.comp_def] at hcomp
  rw [hcomp, integral_exp_neg_mul_expMeasure ha (by linarith)]; ring_nf

end TwoStageEulerLotka

/-! ### 2. Deterministic Intracellular Clock & Linear Burst Law -/

section DeterministicClock

/-- Linear viral burst size vanishing below the eclipse period `E`. -/
noncomputable def phageLinearBurst (v E τ : ℝ) : ℝ := if τ ≤ E then 0 else v * (τ - E)

/-- Unapplied definitional equation for `phageLinearBurst`. -/
theorem phageLinearBurst_def :
    phageLinearBurst = fun v E τ ↦ if τ ≤ E then 0 else v * (τ - E) := by rfl

/-- Evaluation lemma for `phageLinearBurst`. -/
@[simp] theorem phageLinearBurst_apply (v E τ : ℝ) :
    phageLinearBurst v E τ = if τ ≤ E then 0 else v * (τ - E) := by rfl

/-- Zero burst size during the eclipse period `τ ≤ E`. -/
theorem phageLinearBurst_of_le {v E τ : ℝ} (h : τ ≤ E) : phageLinearBurst v E τ = 0 := by
  rw [phageLinearBurst_apply]; exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn

/-- Linear burst size `v * (τ - E)` strictly after the eclipse period `E < τ`. -/
theorem phageLinearBurst_of_gt {v E τ : ℝ} (h : E < τ) :
    phageLinearBurst v E τ = v * (τ - E) := by
  rw [phageLinearBurst_apply]; exact ite_eq_right_iff.mpr fun hle ↦ absurd h hle.not_gt

/-- Measurability of `phageLinearBurst v E` as a function of lysis time. -/
theorem measurable_phageLinearBurst (v E : ℝ) : Measurable (phageLinearBurst v E) := by
  simp only [phageLinearBurst_def]
  exact Measurable.ite measurableSet_Iic measurable_const (by fun_prop)

/-- Reduction of the deterministic phage Euler–Lotka equation after the eclipse period `E < τ`. -/
theorem detPhageEulerLotka_eq {a δ_P v E τ lam : ℝ} (hτ : E < τ) :
    (a / (a + lam + δ_P)) * (Real.exp (-lam * τ) * phageLinearBurst v E τ) = 1 ↔
      (a / (a + lam + δ_P)) * Real.exp (-lam * τ) * v * (τ - E) = 1 := by
  rw [phageLinearBurst_of_gt hτ, show
    (a / (a + lam + δ_P)) * (Real.exp (-lam * τ) * (v * (τ - E))) =
      (a / (a + lam + δ_P)) * Real.exp (-lam * τ) * v * (τ - E) by ring]

private noncomputable def detPhageChar (a δ_P v E τ r : ℝ) : ℝ :=
  (a / (a + r + δ_P)) * Real.exp (-r * τ) * v * (τ - E)

private lemma detPhageChar_strictAntiOn {a δ_P v E τ : ℝ}
    (ha : 0 < a) (hv : 0 < v) (hE : 0 ≤ E) (hτ : E < τ) :
    StrictAntiOn (detPhageChar a δ_P v E τ) (Ioi (-(a + δ_P))) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hden₁ : 0 < a + r₁ + δ_P := by linarith [mem_Ioi.mp hr₁]
  have hfrac : a / (a + r₂ + δ_P) < a / (a + r₁ + δ_P) :=
    div_lt_div_of_pos_left ha hden₁ (by linarith)
  have hexp : Real.exp (-r₂ * τ) < Real.exp (-r₁ * τ) :=
    Real.exp_lt_exp.mpr (by nlinarith [show 0 < τ by linarith])
  have hmul := mul_lt_mul' hfrac.le hexp (Real.exp_pos _).le (div_pos ha hden₁)
  simpa [detPhageChar, mul_assoc] using mul_lt_mul_of_pos_right hmul (mul_pos hv (sub_pos.mpr hτ))

private lemma detPhageChar_continuousOn {a δ_P v E τ : ℝ} :
    ContinuousOn (detPhageChar a δ_P v E τ) (Ioi (-(a + δ_P))) :=
  ((ContinuousOn.div continuousOn_const (by fun_prop) fun r hr ↦ by
    linarith [mem_Ioi.mp hr]).mul
      (Continuous.comp Real.continuous_exp (by fun_prop)).continuousOn).mul
    continuousOn_const |>.mul continuousOn_const

/-- Existence and uniqueness of the deterministic phage growth rate `lam > -(a + δ_P)` solving the
deterministic Euler–Lotka equation for `τ > E`, together with the positivity threshold
`E + (a + δ_P) / (a * v) < τ`. -/
theorem existsUnique_detPhageGrowthRate {a δ_P v E τ : ℝ}
    (ha : 0 < a) (hδ : 0 ≤ δ_P) (hv : 0 < v) (hE : 0 ≤ E) (hτ : E < τ) :
    (∃! lam : ℝ, -(a + δ_P) < lam ∧
      (a / (a + lam + δ_P)) * Real.exp (-lam * τ) * v * (τ - E) = 1) ∧
    (∀ lam : ℝ, -(a + δ_P) < lam →
      (a / (a + lam + δ_P)) * Real.exp (-lam * τ) * v * (τ - E) = 1 →
      (0 < lam ↔ E + (a + δ_P) / (a * v) < τ)) := by
  have hτ_pos : 0 < τ := lt_of_le_of_lt hE hτ
  have hτE : 0 < τ - E := sub_pos.mpr hτ
  have hanti := detPhageChar_strictAntiOn (δ_P := δ_P) ha hv hE hτ
  have hex : ∃ lam : ℝ, -(a + δ_P) < lam ∧ detPhageChar a δ_P v E τ lam = 1 := by
    let ε : ℝ := min (a + δ_P) (a * v * (τ - E) / 2)
    have hε_pos : 0 < ε := lt_min (by linarith) (by positivity)
    let r₁ : ℝ := -(a + δ_P) + ε; let r₂ : ℝ := 2 * v * (τ - E) / τ + 1
    have hr₁_gt : -(a + δ_P) < r₁ := by linarith
    have hr₁_le : r₁ ≤ 0 := by linarith [min_le_left (a + δ_P) (a * v * (τ - E) / 2)]
    have hr₂_pos : 0 < r₂ := by positivity
    have h1_ge : 1 ≤ detPhageChar a δ_P v E τ r₁ := by
      have hexp1 : 1 ≤ Real.exp (-r₁ * τ) :=
        Real.one_le_exp (mul_nonneg (neg_nonneg.mpr hr₁_le) hτ_pos.le)
      have hfrac : 2 ≤ a * v * (τ - E) / ε := by
        rw [le_div_iff₀ hε_pos]; linarith [min_le_right (a + δ_P) (a * v * (τ - E) / 2)]
      rw [show detPhageChar a δ_P v E τ r₁ = (a * v * (τ - E) / ε) * Real.exp (-r₁ * τ) by
        simp only [detPhageChar, show a + r₁ + δ_P = ε by dsimp [r₁]; ring]; ring]
      nlinarith
    have h2_le : detPhageChar a δ_P v E τ r₂ ≤ 1 := by
      have hfrac_le : a / (a + r₂ + δ_P) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have hexp_le : Real.exp (-r₂ * τ) ≤ (1 + r₂ * τ)⁻¹ := by
        rw [show -r₂ * τ = -(r₂ * τ) by ring, Real.exp_neg,
          inv_le_inv₀ (Real.exp_pos _) (by positivity)]
        linarith [Real.add_one_le_exp (r₂ * τ)]
      have hr2t : r₂ * τ = 2 * v * (τ - E) + τ := by dsimp [r₂]; field_simp [hτ_pos.ne']
      have hmul1 := mul_le_mul hfrac_le hexp_le (Real.exp_pos _).le zero_le_one
      rw [show detPhageChar a δ_P v E τ r₂ =
          (a / (a + r₂ + δ_P)) * Real.exp (-r₂ * τ) * (v * (τ - E)) by simp [detPhageChar]; ring]
      calc (a / (a + r₂ + δ_P)) * Real.exp (-r₂ * τ) * (v * (τ - E))
          ≤ (1 + r₂ * τ)⁻¹ * (v * (τ - E)) := by
            nlinarith [mul_le_mul_of_nonneg_right hmul1 (mul_pos hv hτE).le]
        _ ≤ 1 := by rw [inv_mul_eq_div, div_le_one (by positivity)]; nlinarith
    obtain ⟨lam, hlam_mem, hlam_eq⟩ := intermediate_value_Icc' (le_trans hr₁_le hr₂_pos.le)
      (detPhageChar_continuousOn.mono fun r hr ↦ mem_Ioi.mpr (lt_of_lt_of_le hr₁_gt hr.1))
      ⟨h2_le, h1_ge⟩
    exact ⟨lam, lt_of_lt_of_le hr₁_gt hlam_mem.1, hlam_eq⟩
  refine ⟨?_, fun lam hlam_gt hlam_eq ↦ ?_⟩
  · obtain ⟨lam, hlam_gt, hlam_eq⟩ := hex
    exact ⟨lam, ⟨hlam_gt, hlam_eq⟩, fun r ⟨hr_gt, hr_eq⟩ ↦
      hanti.injOn (mem_Ioi.mpr hr_gt) (mem_Ioi.mpr hlam_gt) (hr_eq.trans hlam_eq.symm)⟩
  · have hlt_iff := (hanti.lt_iff_gt (mem_Ioi.mpr hlam_gt)
      (mem_Ioi.mpr (by linarith : -(a + δ_P) < 0))).symm
    have hchar_0 : detPhageChar a δ_P v E τ 0 = (a * v * (τ - E)) / (a + δ_P) := by
      simp [detPhageChar]; ring
    rw [hlt_iff, show detPhageChar a δ_P v E τ lam = 1 from hlam_eq, hchar_0,
      one_lt_div (by linarith)]
    constructor <;> intro h
    · have : (a + δ_P) / (a * v) < τ - E := by rw [div_lt_iff₀ (mul_pos ha hv)]; linarith
      linarith
    · have : (a + δ_P) / (a * v) < τ - E := by linarith
      rw [div_lt_iff₀ (mul_pos ha hv)] at this; linarith

/-- Unique deterministic phage population growth rate solving the deterministic Euler–Lotka
equation for `τ > E` (defaulting to `0` outside the valid parameter domain). -/
noncomputable def detPhageGrowthRate (a δ_P v E τ : ℝ) : ℝ :=
  if h : 0 < a ∧ 0 ≤ δ_P ∧ 0 < v ∧ 0 ≤ E ∧ E < τ then
    (existsUnique_detPhageGrowthRate h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).1.exists.choose
  else 0

/-- `detPhageGrowthRate a δ_P v E τ` lies strictly above the pole `-(a + δ_P)` for `τ > E`. -/
theorem detPhageGrowthRate_gt {a δ_P v E τ : ℝ}
    (ha : 0 < a) (hδ : 0 ≤ δ_P) (hv : 0 < v) (hE : 0 ≤ E) (hτ : E < τ) :
    -(a + δ_P) < detPhageGrowthRate a δ_P v E τ := by
  simp only [detPhageGrowthRate, ha, hδ, hv, hE, hτ, and_self, dite_true]
  exact (existsUnique_detPhageGrowthRate ha hδ hv hE hτ).1.exists.choose_spec.1

/-- `detPhageGrowthRate a δ_P v E τ` satisfies the deterministic phage Euler–Lotka equation. -/
theorem detPhageGrowthRate_spec {a δ_P v E τ : ℝ}
    (ha : 0 < a) (hδ : 0 ≤ δ_P) (hv : 0 < v) (hE : 0 ≤ E) (hτ : E < τ) :
    (a / (a + detPhageGrowthRate a δ_P v E τ + δ_P)) *
        Real.exp (-detPhageGrowthRate a δ_P v E τ * τ) * v * (τ - E) = 1 := by
  simp only [detPhageGrowthRate, ha, hδ, hv, hE, hτ, and_self, dite_true]
  exact (existsUnique_detPhageGrowthRate ha hδ hv hE hτ).1.exists.choose_spec.2

/-- Uniqueness of `detPhageGrowthRate a δ_P v E τ` among roots strictly above `-(a + δ_P)`. -/
theorem detPhageGrowthRate_unique {a δ_P v E τ lam : ℝ}
    (ha : 0 < a) (hδ : 0 ≤ δ_P) (hv : 0 < v) (hE : 0 ≤ E) (hτ : E < τ)
    (hlam_gt : -(a + δ_P) < lam)
    (hlam_eq : (a / (a + lam + δ_P)) * Real.exp (-lam * τ) * v * (τ - E) = 1) :
    lam = detPhageGrowthRate a δ_P v E τ :=
  (existsUnique_detPhageGrowthRate ha hδ hv hE hτ).1.unique ⟨hlam_gt, hlam_eq⟩
    ⟨detPhageGrowthRate_gt ha hδ hv hE hτ, detPhageGrowthRate_spec ha hδ hv hE hτ⟩

/-- Positivity threshold `0 < detPhageGrowthRate a δ_P v E τ ↔ E + (a + δ_P) / (a * v) < τ`. -/
theorem detPhageGrowthRate_pos_iff {a δ_P v E τ : ℝ}
    (ha : 0 < a) (hδ : 0 ≤ δ_P) (hv : 0 < v) (hE : 0 ≤ E) (hτ : E < τ) :
    0 < detPhageGrowthRate a δ_P v E τ ↔ E + (a + δ_P) / (a * v) < τ :=
  (existsUnique_detPhageGrowthRate ha hδ hv hE hτ).2 (detPhageGrowthRate a δ_P v E τ)
    (detPhageGrowthRate_gt ha hδ hv hE hτ) (detPhageGrowthRate_spec ha hδ hv hE hτ)

end DeterministicClock

/-! ### 3. Analytical Optimization of Lysis Time -/

section OptimalLysis

/-- Left-hand side `Φ(r)` of the scalar optimality equation determining `λ^*`. -/
noncomputable def phageOptLHS (a δ_P v E r : ℝ) : ℝ :=
  (a / (a + r + δ_P)) * (v / (Real.exp 1 * r)) * Real.exp (-r * E)

/-- Unapplied definitional equation for `phageOptLHS`. -/
theorem phageOptLHS_def :
    phageOptLHS = fun a δ_P v E r ↦
      (a / (a + r + δ_P)) * (v / (Real.exp 1 * r)) * Real.exp (-r * E) := by rfl

/-- Evaluation lemma for `phageOptLHS`. -/
@[simp] theorem phageOptLHS_apply (a δ_P v E r : ℝ) :
    phageOptLHS a δ_P v E r =
      (a / (a + r + δ_P)) * (v / (Real.exp 1 * r)) * Real.exp (-r * E) := by rfl

private lemma phageOptLHS_pos {a δ_P v E r : ℝ}
    (ha : 0 < a) (hδ : 0 ≤ δ_P) (hv : 0 < v) (hr : 0 < r) :
    0 < phageOptLHS a δ_P v E r := by
  rw [phageOptLHS_apply]; positivity

private lemma phageOptLHS_strictAntiOn {a δ_P v E : ℝ}
    (ha : 0 < a) (hδ : 0 ≤ δ_P) (hv : 0 < v) (hE : 0 ≤ E) :
    StrictAntiOn (phageOptLHS a δ_P v E) (Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hr₁_pos : 0 < r₁ := mem_Ioi.mp hr₁; have hr₂_pos : 0 < r₂ := mem_Ioi.mp hr₂
  have hden₁ : 0 < a + r₁ + δ_P := by linarith
  have h1 : a / (a + r₂ + δ_P) < a / (a + r₁ + δ_P) :=
    div_lt_div_of_pos_left ha hden₁ (by linarith)
  have h2 : v / (Real.exp 1 * r₂) < v / (Real.exp 1 * r₁) :=
    div_lt_div_of_pos_left hv (mul_pos (Real.exp_pos 1) hr₁_pos)
      (mul_lt_mul_of_pos_left hlt (Real.exp_pos 1))
  have h3 : Real.exp (-r₂ * E) ≤ Real.exp (-r₁ * E) := Real.exp_le_exp.mpr (by nlinarith)
  have h12 := mul_lt_mul h1 h2.le (div_pos hv (mul_pos (Real.exp_pos 1) hr₂_pos))
    (div_pos ha hden₁).le
  have hpos₁ : 0 ≤ (a / (a + r₁ + δ_P)) * (v / (Real.exp 1 * r₁)) := by positivity
  calc phageOptLHS a δ_P v E r₂
      < (a / (a + r₁ + δ_P)) * (v / (Real.exp 1 * r₁)) * Real.exp (-r₂ * E) := by
        rw [phageOptLHS_apply]; exact mul_lt_mul_of_pos_right h12 (Real.exp_pos _)
    _ ≤ phageOptLHS a δ_P v E r₁ := by
        rw [phageOptLHS_apply]; exact mul_le_mul_of_nonneg_left h3 hpos₁

private lemma phageOptLHS_continuousOn {a δ_P v E : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ_P) :
    ContinuousOn (phageOptLHS a δ_P v E) (Ioi 0) := by
  simp only [phageOptLHS_def]
  refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_)
    (Continuous.comp Real.continuous_exp (by fun_prop)).continuousOn
  · exact ContinuousOn.div continuousOn_const (by fun_prop) fun r hr ↦ by linarith [mem_Ioi.mp hr]
  · exact ContinuousOn.div continuousOn_const (by fun_prop) fun r hr ↦
      mul_ne_zero (Real.exp_pos 1).ne' (mem_Ioi.mp hr).ne'

/-- Existence and uniqueness of the optimal phage growth rate `λ^* > 0` satisfying the scalar
optimality equation `Φ(λ^*) = 1`. -/
theorem existsUnique_phageOptimalGrowthRate {a δ_P v E : ℝ}
    (ha : 0 < a) (hδ : 0 ≤ δ_P) (hv : 0 < v) (hE : 0 ≤ E) :
    ∃! lam_star : ℝ, 0 < lam_star ∧
      (a / (a + lam_star + δ_P)) * (v / (Real.exp 1 * lam_star)) *
        Real.exp (-lam_star * E) = 1 := by
  have hanti := phageOptLHS_strictAntiOn ha hδ hv hE
  let c₁ : ℝ := a * v * Real.exp (-E) / (4 * Real.exp 1 * (a + δ_P))
  let r₁ : ℝ := min 1 (min (a + δ_P) c₁)
  have hr₁_pos : 0 < r₁ := lt_min one_pos (lt_min (by linarith) (by positivity))
  let r₂ : ℝ := max (r₁ + 1) (2 * v)
  have hr₁₂ : r₁ ≤ r₂ := le_trans (by linarith) (le_max_left _ _)
  have hr₂_pos : 0 < r₂ := lt_of_lt_of_le hr₁_pos hr₁₂
  have h1_ge : 1 ≤ phageOptLHS a δ_P v E r₁ := by
    have hr₁_le1 : r₁ ≤ 1 := min_le_left _ _
    have hr₁_le_ad : r₁ ≤ a + δ_P := (min_le_right _ _).trans (min_le_left _ _)
    have hr₁_le_c1 : r₁ ≤ c₁ := (min_le_right _ _).trans (min_le_right _ _)
    have hfrac1 : a / (2 * (a + δ_P)) ≤ a / (a + r₁ + δ_P) :=
      div_le_div_of_nonneg_left ha.le (by linarith) (by linarith)
    have hexp1 : Real.exp (-E) ≤ Real.exp (-r₁ * E) := Real.exp_le_exp.mpr (by nlinarith)
    have hmid : (a / (2 * (a + δ_P))) * (v / (Real.exp 1 * r₁)) * Real.exp (-E) =
        (a * v * Real.exp (-E) / (2 * Real.exp 1 * (a + δ_P))) / r₁ := by
      field_simp [(by linarith : a + δ_P ≠ 0), (Real.exp_pos 1).ne', hr₁_pos.ne']
    have h2c : 2 * c₁ = a * v * Real.exp (-E) / (2 * Real.exp 1 * (a + δ_P)) := by
      dsimp [c₁]; field_simp [(by linarith : a + δ_P ≠ 0), (Real.exp_pos 1).ne']; ring
    have hbase : 2 ≤ (a / (2 * (a + δ_P))) * (v / (Real.exp 1 * r₁)) * Real.exp (-E) := by
      rw [hmid, le_div_iff₀ hr₁_pos]; linarith
    have hmono : (a / (2 * (a + δ_P))) * (v / (Real.exp 1 * r₁)) * Real.exp (-E) ≤
        phageOptLHS a δ_P v E r₁ := by rw [phageOptLHS_apply]; gcongr
    linarith
  have h2_le : phageOptLHS a δ_P v E r₂ ≤ 1 := by
    rw [phageOptLHS_apply]
    have h1 : a / (a + r₂ + δ_P) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h2 : v / (Real.exp 1 * r₂) ≤ 1 := by
      rw [div_le_one (mul_pos (Real.exp_pos 1) hr₂_pos)]
      nlinarith [Real.one_le_exp zero_le_one, le_max_right (r₁ + 1) (2 * v)]
    have h3 : Real.exp (-r₂ * E) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h12 := (mul_le_mul h1 h2 (by positivity) zero_le_one).trans_eq (one_mul 1)
    exact (mul_le_mul h12 h3 (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
  obtain ⟨lam_star, hmem, heq⟩ := intermediate_value_Icc' hr₁₂
    ((phageOptLHS_continuousOn ha hδ).mono fun r hr ↦ mem_Ioi.mpr (lt_of_lt_of_le hr₁_pos hr.1))
    ⟨h2_le, h1_ge⟩
  exact ⟨lam_star, ⟨lt_of_lt_of_le hr₁_pos hmem.1, heq⟩, fun r ⟨hr_pos, hr_eq⟩ ↦
    hanti.injOn (mem_Ioi.mpr hr_pos) (mem_Ioi.mpr (lt_of_lt_of_le hr₁_pos hmem.1))
      (hr_eq.trans heq.symm)⟩

/-- Optimal phage growth rate `λ^*` solving the scalar optimality equation `Φ(λ^*) = 1`
(defaulting to `0` outside the valid parameter domain). -/
noncomputable def phageOptimalGrowthRate (a δ_P v E : ℝ) : ℝ :=
  if h : 0 < a ∧ 0 ≤ δ_P ∧ 0 < v ∧ 0 ≤ E then
    (existsUnique_phageOptimalGrowthRate h.1 h.2.1 h.2.2.1 h.2.2.2).exists.choose
  else 0

/-- Strict positivity of `phageOptimalGrowthRate a δ_P v E` on the valid parameter domain. -/
theorem phageOptimalGrowthRate_pos {a δ_P v E : ℝ}
    (ha : 0 < a) (hδ : 0 ≤ δ_P) (hv : 0 < v) (hE : 0 ≤ E) :
    0 < phageOptimalGrowthRate a δ_P v E := by
  simp only [phageOptimalGrowthRate, ha, hδ, hv, hE, and_self, dite_true]
  exact (existsUnique_phageOptimalGrowthRate ha hδ hv hE).exists.choose_spec.1

/-- `phageOptimalGrowthRate a δ_P v E` satisfies the scalar optimality equation `Φ(λ^*) = 1`. -/
theorem phageOptimalGrowthRate_spec {a δ_P v E : ℝ}
    (ha : 0 < a) (hδ : 0 ≤ δ_P) (hv : 0 < v) (hE : 0 ≤ E) :
    (a / (a + phageOptimalGrowthRate a δ_P v E + δ_P)) *
        (v / (Real.exp 1 * phageOptimalGrowthRate a δ_P v E)) *
        Real.exp (-phageOptimalGrowthRate a δ_P v E * E) = 1 := by
  simp only [phageOptimalGrowthRate, ha, hδ, hv, hE, and_self, dite_true]
  exact (existsUnique_phageOptimalGrowthRate ha hδ hv hE).exists.choose_spec.2

/-- Uniqueness of `phageOptimalGrowthRate a δ_P v E` among strictly positive roots of `Φ(r) = 1`. -/
theorem phageOptimalGrowthRate_unique {a δ_P v E r : ℝ}
    (ha : 0 < a) (hδ : 0 ≤ δ_P) (hv : 0 < v) (hE : 0 ≤ E) (hr_pos : 0 < r)
    (hr_eq : (a / (a + r + δ_P)) * (v / (Real.exp 1 * r)) * Real.exp (-r * E) = 1) :
    r = phageOptimalGrowthRate a δ_P v E :=
  (existsUnique_phageOptimalGrowthRate ha hδ hv hE).unique ⟨hr_pos, hr_eq⟩
    ⟨phageOptimalGrowthRate_pos ha hδ hv hE, phageOptimalGrowthRate_spec ha hδ hv hE⟩

/-- Optimal lysis time `τ^* = E + (λ^*)⁻¹` maximizing the deterministic phage growth rate. -/
noncomputable def phageOptimalLysisTime (a δ_P v E : ℝ) : ℝ :=
  E + (phageOptimalGrowthRate a δ_P v E)⁻¹

/-- Unapplied definitional equation for `phageOptimalLysisTime`. -/
theorem phageOptimalLysisTime_def :
    phageOptimalLysisTime = fun a δ_P v E ↦ E + (phageOptimalGrowthRate a δ_P v E)⁻¹ := by rfl

/-- Evaluation lemma for `phageOptimalLysisTime`. -/
@[simp] theorem phageOptimalLysisTime_apply (a δ_P v E : ℝ) :
    phageOptimalLysisTime a δ_P v E = E + (phageOptimalGrowthRate a δ_P v E)⁻¹ := by rfl

/-- The optimal lysis time `phageOptimalLysisTime a δ_P v E` lies strictly after the eclipse
period `E`. -/
theorem phageOptimalLysisTime_gt {a δ_P v E : ℝ}
    (ha : 0 < a) (hδ : 0 ≤ δ_P) (hv : 0 < v) (hE : 0 ≤ E) :
    E < phageOptimalLysisTime a δ_P v E := by
  rw [phageOptimalLysisTime_apply]
  linarith [inv_pos.mpr (phageOptimalGrowthRate_pos ha hδ hv hE)]

private lemma mul_exp_one_sub_le_one (x : ℝ) : x * Real.exp (1 - x) ≤ 1 := by
  have hx' : x ≤ Real.exp (x - 1) := by linarith [Real.add_one_le_exp (x - 1)]
  calc x * Real.exp (1 - x) ≤ Real.exp (x - 1) * Real.exp (1 - x) :=
        mul_le_mul_of_nonneg_right hx' (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

private lemma mul_exp_one_sub_lt_one {x : ℝ} (hne : x ≠ 1) : x * Real.exp (1 - x) < 1 := by
  have hx' : x < Real.exp (x - 1) := by linarith [Real.add_one_lt_exp (sub_ne_zero.mpr hne)]
  calc x * Real.exp (1 - x) < Real.exp (x - 1) * Real.exp (1 - x) :=
        mul_lt_mul_of_pos_right hx' (Real.exp_pos _)
    _ = 1 := by rw [← Real.exp_add]; simp

private lemma detPhageChar_factor_eq {a δ_P v E τ r : ℝ} (hr : r ≠ 0) :
    detPhageChar a δ_P v E τ r =
      phageOptLHS a δ_P v E r * (r * (τ - E) * Real.exp (1 - r * (τ - E))) := by
  simp only [detPhageChar, phageOptLHS_apply]
  have hexp :
      Real.exp (-r * τ) = Real.exp (-r * E) * (Real.exp 1)⁻¹ * Real.exp (1 - r * (τ - E)) := by
    rw [← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [hexp]; field_simp [hr, (Real.exp_pos 1).ne']

/-- Global strict optimality of `τ^* = E + (λ^*)⁻¹` over all post-eclipse lysis times `τ > E`,
proved via the elementary exponential inequality `x ≤ Real.exp (x - 1)`. -/
theorem isStrictMaxOn_detPhageGrowthRate {a δ_P v E : ℝ}
    (ha : 0 < a) (hδ : 0 ≤ δ_P) (hv : 0 < v) (hE : 0 ≤ E) :
    detPhageGrowthRate a δ_P v E (phageOptimalLysisTime a δ_P v E) =
        phageOptimalGrowthRate a δ_P v E ∧
      ∀ τ : ℝ, E < τ →
        detPhageGrowthRate a δ_P v E τ ≤ phageOptimalGrowthRate a δ_P v E ∧
        (detPhageGrowthRate a δ_P v E τ = phageOptimalGrowthRate a δ_P v E ↔
          τ = phageOptimalLysisTime a δ_P v E) := by
  set lam_star := phageOptimalGrowthRate a δ_P v E
  set tau_star := phageOptimalLysisTime a δ_P v E
  have hlam_pos : 0 < lam_star := phageOptimalGrowthRate_pos ha hδ hv hE
  have htau_gt : E < tau_star := phageOptimalLysisTime_gt ha hδ hv hE
  have hspec_star : phageOptLHS a δ_P v E lam_star = 1 := phageOptimalGrowthRate_spec ha hδ hv hE
  have htau_sub : tau_star - E = lam_star⁻¹ := by
    dsimp [tau_star, lam_star]; rw [phageOptimalLysisTime_apply]; ring
  have hval_star : detPhageGrowthRate a δ_P v E tau_star = lam_star := by
    symm; refine detPhageGrowthRate_unique ha hδ hv hE htau_gt (by linarith) ?_
    change detPhageChar a δ_P v E tau_star lam_star = 1
    rw [detPhageChar_factor_eq hlam_pos.ne',
      show lam_star * (tau_star - E) = 1 by rw [htau_sub]; field_simp [hlam_pos.ne'],
      sub_self, Real.exp_zero, mul_one, mul_one]
    exact hspec_star
  refine ⟨hval_star, fun τ hτ ↦ ?_⟩
  set r := detPhageGrowthRate a δ_P v E τ
  have hr_spec : detPhageChar a δ_P v E τ r = 1 := detPhageGrowthRate_spec ha hδ hv hE hτ
  by_cases hr_pos : 0 < r
  · have hfac :=
      detPhageChar_factor_eq (a := a) (δ_P := δ_P) (v := v) (E := E) (τ := τ) hr_pos.ne'
    have hphi_pos : 0 < phageOptLHS a δ_P v E r := phageOptLHS_pos ha hδ hv hr_pos
    have hphi_ge : 1 ≤ phageOptLHS a δ_P v E r := by
      have hle := mul_exp_one_sub_le_one (r * (τ - E)); nlinarith
    have hr_le : r ≤ lam_star := by
      by_contra hlt; push Not at hlt
      have := phageOptLHS_strictAntiOn ha hδ hv hE (mem_Ioi.mpr hlam_pos)
        (mem_Ioi.mpr hr_pos) hlt
      linarith
    refine ⟨hr_le, ⟨fun heq ↦ ?_, fun htau_eq ↦ by
      change detPhageGrowthRate a δ_P v E τ = lam_star; rw [htau_eq, hval_star]⟩⟩
    have hx_eq1 : r * (τ - E) = 1 := by
      by_contra hx_ne
      have hlt := mul_exp_one_sub_lt_one hx_ne
      have hphi_eq1 : phageOptLHS a δ_P v E r = 1 := by rw [heq]; exact hspec_star
      nlinarith
    have hsub : τ - E = lam_star⁻¹ := by
      rw [heq] at hx_eq1; field_simp [hlam_pos.ne'] at hx_eq1 ⊢; linarith
    linarith [htau_sub]
  · have hr_le_zero : r ≤ 0 := not_lt.mp hr_pos
    refine ⟨le_trans hr_le_zero hlam_pos.le, ⟨fun heq ↦ by linarith, fun htau_eq ↦ ?_⟩⟩
    change detPhageGrowthRate a δ_P v E τ ≤ 0 at hr_le_zero
    rw [htau_eq, hval_star] at hr_le_zero; linarith

private lemma detPhage_quad_step {lam_star r τ tau_star E : ℝ}
    (hlam_pos : 0 < lam_star) (hr_pos : 0 < r) (hr_le : r ≤ lam_star)
    (hr_gt : 3 / 4 * lam_star < r) (hτ : E < τ) (htau_sub : tau_star - E = lam_star⁻¹)
    (h_r_ge : lam_star * (r * (τ - E) * Real.exp (1 - r * (τ - E))) ≤ r) :
    |r - lam_star| ≤ 4 * lam_star ^ 3 * (τ - tau_star) ^ 2 := by
  set x : ℝ := r * (τ - E); set u : ℝ := x - 1
  have hx_nonneg : 0 ≤ x := (mul_pos hr_pos (sub_pos.mpr hτ)).le
  have hx_exp_ge : 1 - u ^ 2 ≤ x * Real.exp (1 - x) := by
    rw [show 1 - x = -u by dsimp [u]; ring]
    have hx_u : x = 1 + u := by dsimp [u]; ring
    nlinarith [mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg u) hx_nonneg]
  have hd_u2 : lam_star - r ≤ lam_star * u ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hx_exp_ge hlam_pos.le]
  have hu_decomp : u = r * (τ - tau_star) - (lam_star - r) / lam_star := by
    dsimp [u, x]; rw [show τ - E = (τ - tau_star) + (tau_star - E) by ring, htau_sub]
    field_simp [hlam_pos.ne']; ring
  have hu2_le : u ^ 2 ≤
      2 * lam_star ^ 2 * (τ - tau_star) ^ 2 + 2 * ((lam_star - r) / lam_star) ^ 2 := by
    rw [hu_decomp]
    have hsq : (r * (τ - tau_star) - (lam_star - r) / lam_star) ^ 2 ≤
        2 * (r * (τ - tau_star)) ^ 2 + 2 * ((lam_star - r) / lam_star) ^ 2 := by
      nlinarith [sq_nonneg (r * (τ - tau_star) + (lam_star - r) / lam_star)]
    have hr2 : r ^ 2 ≤ lam_star ^ 2 := by nlinarith
    nlinarith [sq_nonneg (τ - tau_star)]
  have hquad_d : lam_star - r ≤
      2 * lam_star ^ 3 * (τ - tau_star) ^ 2 + 2 * (lam_star - r) ^ 2 / lam_star := by
    have hmul := mul_le_mul_of_nonneg_left hu2_le hlam_pos.le
    rw [show lam_star * (2 * lam_star ^ 2 * (τ - tau_star) ^ 2 +
        2 * ((lam_star - r) / lam_star) ^ 2) =
      2 * lam_star ^ 3 * (τ - tau_star) ^ 2 + 2 * (lam_star - r) ^ 2 / lam_star by
      field_simp [hlam_pos.ne']] at hmul
    linarith
  have hd_sq_half : 2 * (lam_star - r) ^ 2 / lam_star ≤ (lam_star - r) / 2 := by
    rw [div_le_div_iff₀ hlam_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [sub_nonneg.mpr hr_le]
  rw [abs_of_nonpos (sub_nonpos.mpr hr_le)]; linarith

/-- Stationarity of the deterministic growth rate branch at the optimal lysis time `τ^*`:
`HasDerivAt (detPhageGrowthRate a δ_P v E) 0 (phageOptimalLysisTime a δ_P v E)`. -/
theorem hasDerivAt_detPhageGrowthRate_tauStar {a δ_P v E : ℝ}
    (ha : 0 < a) (hδ : 0 ≤ δ_P) (hv : 0 < v) (hE : 0 ≤ E) :
    HasDerivAt (detPhageGrowthRate a δ_P v E) 0 (phageOptimalLysisTime a δ_P v E) := by
  set lam_star := phageOptimalGrowthRate a δ_P v E
  set tau_star := phageOptimalLysisTime a δ_P v E
  have hlam_pos : 0 < lam_star := phageOptimalGrowthRate_pos ha hδ hv hE
  have htau_gt : E < tau_star := phageOptimalLysisTime_gt ha hδ hv hE
  have hmax := isStrictMaxOn_detPhageGrowthRate ha hδ hv hE
  have hmax1 : detPhageGrowthRate a δ_P v E tau_star = lam_star := hmax.1
  have htau_sub : tau_star - E = lam_star⁻¹ := by
    dsimp [tau_star, lam_star]; rw [phageOptimalLysisTime_apply]; ring
  let r₀ : ℝ := 3 / 4 * lam_star
  have hr₀_pos : 0 < r₀ := by positivity
  have hF_tau_star_gt : 1 < detPhageChar a δ_P v E tau_star r₀ := by
    have h1 : detPhageChar a δ_P v E tau_star lam_star = 1 := by
      rw [← hmax1]; exact detPhageGrowthRate_spec ha hδ hv hE htau_gt
    rw [← h1]
    exact detPhageChar_strictAntiOn (δ_P := δ_P) ha hv hE htau_gt (mem_Ioi.mpr (by linarith))
      (mem_Ioi.mpr (by linarith)) (by dsimp [r₀]; linarith)
  have hev_F : ∀ᶠ τ in 𝓝 tau_star, 1 < detPhageChar a δ_P v E τ r₀ :=
    (show Continuous fun τ ↦ detPhageChar a δ_P v E τ r₀ by
      simp only [detPhageChar]; fun_prop).continuousAt.eventually (lt_mem_nhds hF_tau_star_gt)
  have hquad : ∀ᶠ τ in 𝓝 tau_star,
      |detPhageGrowthRate a δ_P v E τ - lam_star| ≤ 4 * lam_star ^ 3 * (τ - tau_star) ^ 2 := by
    filter_upwards [hev_F, lt_mem_nhds htau_gt] with τ hF hτ
    set r := detPhageGrowthRate a δ_P v E τ
    have hr_le : r ≤ lam_star := (hmax.2 τ hτ).1
    have hspec_τ : detPhageChar a δ_P v E τ r = 1 := detPhageGrowthRate_spec ha hδ hv hE hτ
    have hr_gt_r₀ : r₀ < r := ((detPhageChar_strictAntiOn (δ_P := δ_P) ha hv hE hτ).lt_iff_gt
      (mem_Ioi.mpr (detPhageGrowthRate_gt ha hδ hv hE hτ)) (mem_Ioi.mpr (by linarith))).mp
      (by rw [hspec_τ]; exact hF)
    have hr_pos : 0 < r := lt_trans hr₀_pos hr_gt_r₀
    have hphi_lower : lam_star / r ≤ phageOptLHS a δ_P v E r := by
      have h1 : a / (a + lam_star + δ_P) ≤ a / (a + r + δ_P) :=
        div_le_div_of_nonneg_left ha.le (by linarith) (by linarith)
      have h2 : Real.exp (-lam_star * E) ≤ Real.exp (-r * E) := Real.exp_le_exp.mpr (by nlinarith)
      have hmid : (a / (a + lam_star + δ_P)) * (v / (Real.exp 1 * r)) * Real.exp (-lam_star * E) =
          lam_star / r := by
        calc (a / (a + lam_star + δ_P)) * (v / (Real.exp 1 * r)) * Real.exp (-lam_star * E)
            = (lam_star / r) * phageOptLHS a δ_P v E lam_star := by
              rw [phageOptLHS_apply]; field_simp [hlam_pos.ne', hr_pos.ne', (Real.exp_pos 1).ne']
          _ = lam_star / r := by
              rw [phageOptLHS_apply, phageOptimalGrowthRate_spec ha hδ hv hE, mul_one]
      rw [← hmid, phageOptLHS_apply]; gcongr
    have h_char1 : phageOptLHS a δ_P v E r * (r * (τ - E) * Real.exp (1 - r * (τ - E))) = 1 := by
      rw [← detPhageChar_factor_eq hr_pos.ne']; exact hspec_τ
    have h_r_ge : lam_star * (r * (τ - E) * Real.exp (1 - r * (τ - E))) ≤ r := by
      have hexp_pos := mul_pos (mul_pos hr_pos (sub_pos.mpr hτ)) (Real.exp_pos (1 - r * (τ - E)))
      have hmul := mul_le_mul_of_nonneg_right hphi_lower hexp_pos.le
      rw [h_char1] at hmul
      have hmul2 := mul_le_mul_of_nonneg_right hmul hr_pos.le
      rw [show (lam_star / r) * (r * (τ - E) * Real.exp (1 - r * (τ - E))) * r =
        lam_star * (r * (τ - E) * Real.exp (1 - r * (τ - E))) by field_simp [hr_pos.ne']] at hmul2
      linarith
    exact detPhage_quad_step hlam_pos hr_pos hr_le hr_gt_r₀ hτ htau_sub h_r_ge
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hC_pos : 0 < 4 * lam_star ^ 3 + 1 := by positivity
  have hev_ball : ∀ᶠ τ in 𝓝 tau_star, |τ - tau_star| ≤ c / (4 * lam_star ^ 3 + 1) := by
    filter_upwards [Metric.ball_mem_nhds tau_star (div_pos hc hC_pos)] with τ hτ
    have hle := (Metric.mem_ball.mp hτ).le; rwa [Real.dist_eq] at hle
  filter_upwards [hquad, hev_ball] with τ hq hδ_ball
  simp only [smul_zero, sub_zero, Real.norm_eq_abs]
  calc |detPhageGrowthRate a δ_P v E τ - detPhageGrowthRate a δ_P v E tau_star|
      = |detPhageGrowthRate a δ_P v E τ - lam_star| := by rw [hmax1]
    _ ≤ 4 * lam_star ^ 3 * (τ - tau_star) ^ 2 := hq
    _ = 4 * lam_star ^ 3 * |τ - tau_star| * |τ - tau_star| := by rw [← sq_abs]; ring
    _ ≤ (4 * lam_star ^ 3 + 1) * (c / (4 * lam_star ^ 3 + 1)) * |τ - tau_star| := by
        gcongr; exact (by linarith)
    _ = c * |τ - tau_star| := by field_simp [hC_pos.ne']

end OptimalLysis

/-! ### 4. Shao–Wang and Wang Numerical Parameter Bounds -/

section WangBounds

private lemma exp_bound_four {x : ℝ} (hx : |x| ≤ 1) :
    (1 + x + x ^ 2 / 2 + x ^ 3 / 6) - |x| ^ 4 * (5 / 96) ≤ Real.exp x ∧
      Real.exp x ≤ (1 + x + x ^ 2 / 2 + x ^ 3 / 6) + |x| ^ 4 * (5 / 96) := by
  have hb := Real.exp_bound hx (by norm_num : 0 < 4)
  have hsum : ∑ m ∈ Finset.range 4, x ^ m / (Nat.factorial m : ℝ) =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  have herr : |x| ^ 4 * ((4 : ℕ).succ / ((Nat.factorial 4 : ℝ) * (4 : ℕ))) =
      |x| ^ 4 * (5 / 96) := by norm_num [Nat.factorial]
  rw [hsum, herr] at hb
  exact ⟨by linarith [(abs_sub_le_iff.mp hb).2], by linarith [(abs_sub_le_iff.mp hb).1]⟩

private lemma phageOptLHS_rewrite_exp {a δ_P v E r : ℝ} (hr : r ≠ 0) :
    phageOptLHS a δ_P v E r =
      (a / (a + r + δ_P)) * (v / r) * (Real.exp (-1)) ^ 2 * Real.exp (1 - r * E) := by
  rw [phageOptLHS_apply]
  have hexp : Real.exp (-r * E) / Real.exp 1 = (Real.exp (-1)) ^ 2 * Real.exp (1 - r * E) := by
    rw [sq, div_eq_mul_inv, ← Real.exp_neg 1, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  calc (a / (a + r + δ_P)) * (v / (Real.exp 1 * r)) * Real.exp (-r * E)
      = (a / (a + r + δ_P)) * (v / r) * (Real.exp (-r * E) / Real.exp 1) := by
        field_simp [hr, (Real.exp_pos 1).ne']
    _ = (a / (a + r + δ_P)) * (v / r) * (Real.exp (-1)) ^ 2 * Real.exp (1 - r * E) := by
        rw [hexp]; ring

/-- Shao–Wang effective adsorption rate scaling `k_HA * N₀ * 60 = 0.1782`, matching `0.178 h⁻¹`
within `0.0002 h⁻¹`. -/
theorem shaoWang_adsorption_scale :
    (9.90e-9 : ℝ) * (3e5 : ℝ) * 60 = 0.1782 ∧
      |(9.90e-9 : ℝ) * (3e5 : ℝ) * 60 - 0.178| ≤ 0.0002 := by
  norm_num

/-- Rigorous numerical enclosures `λ^* ∈ (2.73, 2.75)` (in `h⁻¹`) and `60 * τ^* ∈ (49.8, 50.0)`
(in `min`) for Wang's parameter set `a = 0.178`, `δ_P = 0.163`, `v = 462`, `E = 28 / 60`. -/
theorem wang_phage_optimal_bounds :
    (2.73 < phageOptimalGrowthRate 0.178 0.163 462 (28 / 60) ∧
      phageOptimalGrowthRate 0.178 0.163 462 (28 / 60) < 2.75) ∧
    (49.8 < 60 * phageOptimalLysisTime 0.178 0.163 462 (28 / 60) ∧
      60 * phageOptimalLysisTime 0.178 0.163 462 (28 / 60) < 50.0) := by
  have ha : (0 : ℝ) < 0.178 := by norm_num
  have hδ : (0 : ℝ) ≤ 0.163 := by norm_num
  have hv : (0 : ℝ) < 462 := by norm_num
  have hE : (0 : ℝ) ≤ 28 / 60 := by norm_num
  set lam_star := phageOptimalGrowthRate 0.178 0.163 462 (28 / 60)
  have hlam_pos : 0 < lam_star := phageOptimalGrowthRate_pos ha hδ hv hE
  have hspec : phageOptLHS 0.178 0.163 462 (28 / 60) lam_star = 1 :=
    phageOptimalGrowthRate_spec ha hδ hv hE
  have hanti := phageOptLHS_strictAntiOn ha hδ hv hE
  have hphi_273 : 1 < phageOptLHS 0.178 0.163 462 (28 / 60) 2.73 := by
    rw [phageOptLHS_rewrite_exp (by norm_num)]
    have h_e1 : (0.36787944116 : ℝ) ^ 2 ≤ (Real.exp (-1)) ^ 2 := by
      nlinarith [Real.exp_neg_one_gt_d9]
    have h_e2 : (0.7598 : ℝ) ≤ Real.exp (1 - 2.73 * (28 / 60)) := by
      linarith [(exp_bound_four (x := 1 - 2.73 * (28 / 60)) (by norm_num)).1,
        show (0.7598 : ℝ) ≤ (1 + (1 - 2.73 * (28 / 60)) + (1 - 2.73 * (28 / 60)) ^ 2 / 2 +
          (1 - 2.73 * (28 / 60)) ^ 3 / 6) - |1 - 2.73 * (28 / 60)| ^ 4 * (5 / 96) by norm_num]
    have hmul : (0.178 / (0.178 + 2.73 + 0.163)) * (462 / 2.73) *
        (0.36787944116 : ℝ) ^ 2 * 0.7598 ≤ (0.178 / (0.178 + 2.73 + 0.163)) * (462 / 2.73) *
        (Real.exp (-1)) ^ 2 * Real.exp (1 - 2.73 * (28 / 60)) := by gcongr
    linarith [show (1 : ℝ) < (0.178 / (0.178 + 2.73 + 0.163)) * (462 / 2.73) *
      (0.36787944116 : ℝ) ^ 2 * 0.7598 by norm_num]
  have hphi_275 : phageOptLHS 0.178 0.163 462 (28 / 60) 2.75 < 1 := by
    rw [phageOptLHS_rewrite_exp (by norm_num)]
    have h_e1 : (Real.exp (-1)) ^ 2 ≤ (0.3678794412 : ℝ) ^ 2 := by
      nlinarith [Real.exp_neg_one_lt_d9, (Real.exp_pos (-1)).le]
    have h_e2 : Real.exp (1 - 2.75 * (28 / 60)) ≤ (0.7535 : ℝ) := by
      linarith [(exp_bound_four (x := 1 - 2.75 * (28 / 60)) (by norm_num)).2,
        show (1 + (1 - 2.75 * (28 / 60)) + (1 - 2.75 * (28 / 60)) ^ 2 / 2 +
          (1 - 2.75 * (28 / 60)) ^ 3 / 6) + |1 - 2.75 * (28 / 60)| ^ 4 * (5 / 96) ≤
          (0.7535 : ℝ) by norm_num]
    have hmul : (0.178 / (0.178 + 2.75 + 0.163)) * (462 / 2.75) *
        (Real.exp (-1)) ^ 2 * Real.exp (1 - 2.75 * (28 / 60)) ≤
        (0.178 / (0.178 + 2.75 + 0.163)) * (462 / 2.75) *
        (0.3678794412 : ℝ) ^ 2 * 0.7535 := by gcongr
    linarith [show (0.178 / (0.178 + 2.75 + 0.163)) * (462 / 2.75) *
      (0.3678794412 : ℝ) ^ 2 * 0.7535 < 1 by norm_num]
  have h273_lt : 2.73 < lam_star :=
    (hanti.lt_iff_gt (mem_Ioi.mpr hlam_pos) (mem_Ioi.mpr (by norm_num))).mp
      (by rw [hspec]; exact hphi_273)
  have hlt_275 : lam_star < 2.75 :=
    (hanti.lt_iff_gt (mem_Ioi.mpr (by norm_num)) (mem_Ioi.mpr hlam_pos)).mp
      (by rw [hspec]; exact hphi_275)
  refine ⟨⟨h273_lt, hlt_275⟩, ?_⟩
  have htau : phageOptimalLysisTime 0.178 0.163 462 (28 / 60) = 28 / 60 + lam_star⁻¹ := by
    dsimp [lam_star]; rw [phageOptimalLysisTime_apply]
  have hinv_lb : (1 : ℝ) / 2.75 < lam_star⁻¹ := by
    rw [one_div, inv_lt_inv₀ (by norm_num) hlam_pos]; exact hlt_275
  have hinv_ub : lam_star⁻¹ < (1 : ℝ) / 2.73 := by
    rw [one_div, inv_lt_inv₀ hlam_pos (by norm_num)]; exact h273_lt
  rw [htau]; constructor <;> linarith

end WangBounds

end Papers.arxiv_2605_16693
