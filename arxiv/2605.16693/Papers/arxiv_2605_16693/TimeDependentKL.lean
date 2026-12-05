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

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Exponential

import PaperLib.Analysis.Convex.IntervalJensen.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Time-Dependent Yield, KL-Divergence Growth Decomposition, and Neutrality

Formalization of the time-dependent yield framework from Aanjaneya Kumar and James Holehouse,
"Branching under First-Passage Resetting" (`arXiv:2605.16693v1`, Main Text Eqs. 7--11, Fig. 3(a)
exponential control, and Supplemental Material Section S1.3).

## Main Definitions
* `TimeDependentRenewalEq`: renewal equation for expected population density with yield `m(t)`.
* `IsGenEulerLotka`: generalized Euler--Lotka equation `∫ t, exp (-lam * t) * m t ∂μ_T = 1`.
* `tiltedGrowthMeasure`: yield- and growth-tilted measure via `MeasureTheory.Measure.tilted`.
* `detGrowthRate`: deterministic benchmark growth rate `Real.log (m μ) / μ`.

All results are proved under standard Lean axioms.

## Formalization Notes

None.
-/

open scoped ENNReal NNReal

open MeasureTheory Real Set Filter Topology

namespace Papers.arxiv_2605_16693

public section

/-! ### Time-Dependent Renewal and Generalized Euler--Lotka Equations (Eqs. 7--8) -/

/-- Time-dependent renewal equation for expected population density `ρ(x, t)` with initial
non-resetting density `ρ₀(x, t)`, first-passage density `f_L`, and offspring yield `m`. -/
def TimeDependentRenewalEq (ρ ρ₀ : ℝ → ℝ → ℝ) (f_L m : ℝ → ℝ) : Prop :=
  ∀ x t, 0 ≤ t → ρ x t = ρ₀ x t + ∫ t' in Set.Ioc 0 t, m t' * f_L t' * ρ x (t - t')

theorem timeDependentRenewalEq_def :
    TimeDependentRenewalEq = fun ρ ρ₀ f_L m ↦
      ∀ x t, 0 ≤ t → ρ x t = ρ₀ x t + ∫ t' in Set.Ioc 0 t, m t' * f_L t' * ρ x (t - t') :=
  (rfl)

@[simp]
theorem timeDependentRenewalEq_iff {ρ ρ₀ : ℝ → ℝ → ℝ} {f_L m : ℝ → ℝ} :
    TimeDependentRenewalEq ρ ρ₀ f_L m ↔
      ∀ x t, 0 ≤ t → ρ x t = ρ₀ x t + ∫ t' in Set.Ioc 0 t, m t' * f_L t' * ρ x (t - t') :=
  (Iff.rfl)

/-- Substituting `ρ(x, t) = φ x * exp (lam * t)` into the renewal equation factors out the
truncated generalized Euler--Lotka integral. -/
theorem timeDependentRenewalEq_exp_ansatz {ρ ρ₀ : ℝ → ℝ → ℝ} {f_L m φ : ℝ → ℝ} {lam : ℝ}
    (h_ren : TimeDependentRenewalEq ρ ρ₀ f_L m)
    (h_exp : ∀ x t, ρ x t = φ x * Real.exp (lam * t)) {x t : ℝ} (ht : 0 ≤ t) :
    ρ x t - ρ₀ x t =
      ρ x t * ∫ t' in Set.Ioc 0 t, Real.exp (-lam * t') * m t' * f_L t' := by
  have h1 := h_ren x t ht
  have h_int : ∀ t', m t' * f_L t' * ρ x (t - t') =
      (φ x * Real.exp (lam * t)) * (Real.exp (-lam * t') * m t' * f_L t') := fun t' ↦ by
    rw [h_exp x (t - t'), mul_sub, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, neg_mul]
    ring
  simp_rw [h_int, integral_const_mul] at h1
  rw [← h_exp x t] at h1
  linarith

/-- Generalized Euler--Lotka equation `∫ t, exp (-lam * t) * m t ∂μ_T = 1` linking the
first-passage law `μ_T` and yield `m` to the asymptotic population growth rate `lam`. -/
def IsGenEulerLotka (μ_T : Measure ℝ) (m : ℝ → ℝ) (lam : ℝ) : Prop :=
  (∫ t, Real.exp (-lam * t) * m t ∂μ_T) = 1

theorem isGenEulerLotka_def :
    IsGenEulerLotka = fun μ_T m lam ↦ (∫ t, Real.exp (-lam * t) * m t ∂μ_T) = 1 :=
  (rfl)

@[simp]
theorem isGenEulerLotka_iff {μ_T : Measure ℝ} {m : ℝ → ℝ} {lam : ℝ} :
    IsGenEulerLotka μ_T m lam ↔ (∫ t, Real.exp (-lam * t) * m t ∂μ_T) = 1 :=
  (Iff.rfl)

/-- Any solution of `IsGenEulerLotka` forces integrability of `exp (-lam * ·) * m`. -/
theorem integrable_of_isGenEulerLotka {μ_T : Measure ℝ} {m : ℝ → ℝ} {lam : ℝ}
    (hEL : IsGenEulerLotka μ_T m lam) :
    Integrable (fun t ↦ Real.exp (-lam * t) * m t) μ_T := by
  by_contra h_not
  rw [isGenEulerLotka_iff, integral_undef h_not] at hEL
  norm_num at hEL

private lemma ae_pos_of_Iic_zero {μ_T : Measure ℝ} (hsupp : μ_T (Set.Iic 0) = 0) :
    ∀ᵐ t ∂μ_T, 0 < t := by
  have h_compl : {t : ℝ | ¬ (0 < t)} = Set.Iic 0 := by ext t; simp
  rwa [ae_iff, h_compl]

/-- Strict anti-monotonicity of `lam ↦ ∫ t, exp (-lam * t) * m t ∂μ_T` on its integrability
domain whenever `μ_T` is a nonzero measure on `(0, ∞)` and `m > 0` a.e. -/
theorem genEulerLotka_strictAntiOn {μ_T : Measure ℝ} [NeZero μ_T]
    {m : ℝ → ℝ} (hsupp : μ_T (Set.Iic 0) = 0) (hm : ∀ᵐ t ∂μ_T, 0 < m t) :
    StrictAntiOn (fun lam ↦ ∫ t, Real.exp (-lam * t) * m t ∂μ_T)
      {lam | Integrable (fun t ↦ Real.exp (-lam * t) * m t) μ_T} := by
  intro s₁ hs₁ s₂ hs₂ h_lt
  let d : ℝ → ℝ := fun t ↦ Real.exp (-s₁ * t) * m t - Real.exp (-s₂ * t) * m t
  have h_diff : ∀ᵐ t ∂μ_T, 0 < d t := by
    filter_upwards [ae_pos_of_Iic_zero hsupp, hm] with t ht hmt
    have h_exp : Real.exp (-s₂ * t) < Real.exp (-s₁ * t) := Real.exp_lt_exp.mpr (by nlinarith)
    dsimp only [d]; nlinarith
  have h_compl_zero : μ_T (Function.support d)ᶜ = 0 := by
    change μ_T {t | ¬ d t ≠ 0} = 0
    rw [← ae_iff]
    exact h_diff.mono fun _ ht ↦ ht.ne'
  have h_supp_pos : 0 < μ_T (Function.support d) := by
    have h_le : μ_T Set.univ ≤ μ_T (Function.support d) + μ_T (Function.support d)ᶜ := by
      rw [← Set.union_compl_self (Function.support d)]
      exact measure_union_le _ _
    rw [h_compl_zero, add_zero] at h_le
    exact lt_of_lt_of_le (Measure.measure_univ_pos.mpr (NeZero.ne μ_T)) h_le
  have h_int_pos := (integral_pos_iff_support_of_nonneg_ae
    (h_diff.mono fun _ ht ↦ ht.le) (hs₁.sub hs₂)).mpr h_supp_pos
  rw [integral_sub hs₁ hs₂] at h_int_pos
  linarith

/-- Global uniqueness of the generalized Euler--Lotka root across all `lam : ℝ`. -/
theorem genEulerLotka_unique {μ_T : Measure ℝ} [NeZero μ_T]
    {m : ℝ → ℝ} (hsupp : μ_T (Set.Iic 0) = 0) (hm : ∀ᵐ t ∂μ_T, 0 < m t)
    {lam₁ lam₂ : ℝ} (h₁ : IsGenEulerLotka μ_T m lam₁) (h₂ : IsGenEulerLotka μ_T m lam₂) :
    lam₁ = lam₂ := by
  have hi₁ := integrable_of_isGenEulerLotka h₁
  have hi₂ := integrable_of_isGenEulerLotka h₂
  have hanti := genEulerLotka_strictAntiOn hsupp hm
  by_contra h_ne
  rcases lt_or_gt_of_ne h_ne with hlt | hgt
  · have := hanti hi₁ hi₂ hlt; rw [isGenEulerLotka_iff] at h₁ h₂; linarith
  · have := hanti hi₂ hi₁ hgt; rw [isGenEulerLotka_iff] at h₁ h₂; linarith

/-- Existence and uniqueness of `lam ≥ 0` solving the generalized Euler--Lotka equation when
`μ_T` is a probability measure on `(0, ∞)` and mean yield is `≥ 1`. -/
theorem existsUnique_genEulerLotka {μ_T : Measure ℝ} [IsProbabilityMeasure μ_T]
    {m : ℝ → ℝ} (hsupp : μ_T (Set.Iic 0) = 0) (hm : ∀ᵐ t ∂μ_T, 0 < m t)
    (hm_int : Integrable m μ_T) (hm_ge : 1 ≤ ∫ t, m t ∂μ_T) :
    ∃! lam : ℝ, 0 ≤ lam ∧ IsGenEulerLotka μ_T m lam := by
  have h_pos_t := ae_pos_of_Iic_zero hsupp
  let Φ : ℝ → ℝ := fun lam ↦ ∫ t, Real.exp (-lam * t) * m t ∂μ_T
  have h_bound : ∀ u : ℝ, 0 ≤ u → ∀ᵐ t ∂μ_T, ‖Real.exp (-u * t) * m t‖ ≤ ‖m t‖ := by
    intro u hu
    filter_upwards [h_pos_t, hm] with t ht hmt
    have h_le : Real.exp (-u * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hmt]
    exact mul_le_of_le_one_left hmt.le h_le
  have h_meas : ∀ u : ℝ, AEStronglyMeasurable (fun t ↦ Real.exp (-u * t) * m t) μ_T :=
    fun u ↦ (measurable_const.mul measurable_id).exp.aestronglyMeasurable.mul
      hm_int.aestronglyMeasurable
  have h_cont : ContinuousOn Φ (Set.Ici 0) := fun s _ ↦ by
    refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖m t‖)
      (Eventually.of_forall h_meas) ?_ hm_int.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with u hu using h_bound u hu
    · filter_upwards with t
      exact tendsto_nhdsWithin_of_tendsto_nhds
        ((continuous_neg.mul continuous_const).rexp.mul continuous_const).continuousAt
  have h_lim : Tendsto Φ atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ t : ℝ, (0 : ℝ) ∂μ_T by simp]
    refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖m t‖)
      (Eventually.of_forall h_meas) ?_ hm_int.norm ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu using h_bound u hu
    · filter_upwards [h_pos_t] with t ht
      have h_neg_mul : Tendsto (fun u : ℝ ↦ -u * t) atTop atBot := by
        rw [tendsto_atBot]; intro b
        refine eventually_atTop.mpr ⟨-b / t, fun u hu ↦ ?_⟩
        have h1 : -b ≤ u * t := (div_le_iff₀ ht).mp hu
        linarith
      simpa using (Real.tendsto_exp_atBot.comp h_neg_mul).mul_const (m t)
  rcases ((h_lim.eventually (Iio_mem_nhds zero_lt_one)).and
      (eventually_ge_atTop (0 : ℝ))).exists with ⟨R, hR1, hR0⟩
  have h0 : 1 ≤ Φ 0 := by simpa [Φ] using hm_ge
  rcases intermediate_value_Icc' hR0 (h_cont.mono Icc_subset_Ici_self) ⟨hR1.le, h0⟩ with
    ⟨lam, hlam_mem, hlam_eq⟩
  refine ⟨lam, ⟨hlam_mem.1, isGenEulerLotka_iff.mpr hlam_eq⟩, ?_⟩
  rintro lam' ⟨_, hEL'⟩
  exact genEulerLotka_unique hsupp hm hEL' (isGenEulerLotka_iff.mpr hlam_eq)

/-- Density representation of the generalized Euler--Lotka equation on `(0, ∞)` when `μ_T` has
density `f_L` on `[0, ∞)`. -/
theorem isGenEulerLotka_withDensity_iff {f_L m : ℝ → ℝ} (hf_meas : AEMeasurable f_L volume)
    (hf_nonneg : ∀ t, 0 ≤ f_L t) (lam : ℝ) :
    IsGenEulerLotka (volume.withDensity (fun t ↦ ENNReal.ofReal (if 0 ≤ t then f_L t else 0)))
        m lam ↔
      (∫ t in Set.Ioi 0, Real.exp (-lam * t) * m t * f_L t) = 1 := by
  rw [isGenEulerLotka_iff]
  have h_ind : (fun t ↦ ENNReal.ofReal (if 0 ≤ t then f_L t else 0)) =
      fun t ↦ ENNReal.ofReal ((Set.Ici 0).indicator f_L t) := by
    ext t; by_cases ht : 0 ≤ t <;> simp [ht]
  have hf_meas' : AEMeasurable (fun t ↦ ENNReal.ofReal (if 0 ≤ t then f_L t else 0)) volume := by
    rw [h_ind]; exact (hf_meas.indicator measurableSet_Ici).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul₀ hf_meas'
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have h_toReal : ∀ t : ℝ,
      (ENNReal.ofReal (if 0 ≤ t then f_L t else 0)).toReal • (Real.exp (-lam * t) * m t) =
        (Set.Ici 0).indicator (fun t ↦ Real.exp (-lam * t) * m t * f_L t) t := by
    intro t; by_cases ht : 0 ≤ t
    · simp only [ht, ↓reduceIte, ENNReal.toReal_ofReal (hf_nonneg t), smul_eq_mul,
        Set.indicator_of_mem (Set.mem_Ici.mpr ht)]; ring
    · simp only [ht, ↓reduceIte, ENNReal.ofReal_zero, ENNReal.toReal_zero, smul_eq_mul,
        zero_mul, Set.indicator_of_notMem (Set.mem_Ici.not.mpr ht)]
  simp_rw [h_toReal, integral_indicator measurableSet_Ici]
  rw [setIntegral_congr_set Ioi_ae_eq_Ici.symm]

/-! ### Exponentially and Yield-Tilted Measure (Eq. 9) -/

/-- Yield- and growth-tilted measure `q(t) ∝ exp (-lam * t) * m(t) * f_L(t)` represented via
`MeasureTheory.Measure.tilted` with exponent `log (m t) - lam * t`. -/
noncomputable def tiltedGrowthMeasure (μ_T : Measure ℝ) (m : ℝ → ℝ) (lam : ℝ) : Measure ℝ :=
  μ_T.tilted (fun t ↦ Real.log (m t) - lam * t)

theorem tiltedGrowthMeasure_def :
    tiltedGrowthMeasure = fun (μ_T : Measure ℝ) (m : ℝ → ℝ) (lam : ℝ) ↦
      μ_T.tilted (fun t ↦ Real.log (m t) - lam * t) :=
  (rfl)

@[simp]
theorem tiltedGrowthMeasure_apply (μ_T : Measure ℝ) (m : ℝ → ℝ) (lam : ℝ) :
    tiltedGrowthMeasure μ_T m lam = μ_T.tilted (fun t ↦ Real.log (m t) - lam * t) :=
  (rfl)

private lemma ae_exp_log_sub_mul {μ_T : Measure ℝ} {m : ℝ → ℝ} (hm_pos : ∀ᵐ t ∂μ_T, 0 < m t)
    (lam : ℝ) :
    (fun t ↦ Real.exp (Real.log (m t) - lam * t)) =ᵐ[μ_T]
      fun t ↦ Real.exp (-lam * t) * m t := by
  filter_upwards [hm_pos] with t hmt
  rw [Real.exp_sub, Real.exp_log hmt, div_eq_mul_inv, ← Real.exp_neg, neg_mul, mul_comm]

/-- Equivalence between integrability of the log-tilted exponent `exp (log (m t) - lam * t)` and
integrability of `exp (-lam * t) * m t` when `m > 0` almost everywhere. -/
theorem integrable_tiltedGrowthMeasure_exponent_iff {μ_T : Measure ℝ} {m : ℝ → ℝ}
    (hm_pos : ∀ᵐ t ∂μ_T, 0 < m t) (lam : ℝ) :
    Integrable (fun t ↦ Real.exp (Real.log (m t) - lam * t)) μ_T ↔
      Integrable (fun t ↦ Real.exp (-lam * t) * m t) μ_T :=
  integrable_congr (ae_exp_log_sub_mul hm_pos lam)

/-- Integral equality between `exp (log (m t) - lam * t)` and `exp (-lam * t) * m t` when `m > 0`
almost everywhere. -/
theorem integral_tiltedGrowthMeasure_exponent {μ_T : Measure ℝ} {m : ℝ → ℝ}
    (hm_pos : ∀ᵐ t ∂μ_T, 0 < m t) (lam : ℝ) :
    (∫ t, Real.exp (Real.log (m t) - lam * t) ∂μ_T) = ∫ t, Real.exp (-lam * t) * m t ∂μ_T :=
  integral_congr_ae (ae_exp_log_sub_mul hm_pos lam)

/-- `tiltedGrowthMeasure` is a probability measure whenever `m > 0` a.e. and
`exp (-lam * ·) * m` is `μ_T`-integrable. -/
theorem isProbabilityMeasure_tiltedGrowthMeasure {μ_T : Measure ℝ} [NeZero μ_T] {m : ℝ → ℝ}
    {lam : ℝ} (hm_pos : ∀ᵐ t ∂μ_T, 0 < m t)
    (h_int : Integrable (fun t ↦ Real.exp (-lam * t) * m t) μ_T) :
    IsProbabilityMeasure (tiltedGrowthMeasure μ_T m lam) := by
  rw [tiltedGrowthMeasure_apply]
  exact isProbabilityMeasure_tilted
    ((integrable_tiltedGrowthMeasure_exponent_iff hm_pos lam).mpr h_int)

/-- Under `IsGenEulerLotka`, `tiltedGrowthMeasure` is automatically a probability measure. -/
theorem isProbabilityMeasure_tiltedGrowthMeasure_of_isGenEulerLotka {μ_T : Measure ℝ} [NeZero μ_T]
    {m : ℝ → ℝ} (hm_pos : ∀ᵐ t ∂μ_T, 0 < m t) {lam : ℝ}
    (hEL : IsGenEulerLotka μ_T m lam) :
    IsProbabilityMeasure (tiltedGrowthMeasure μ_T m lam) :=
  isProbabilityMeasure_tiltedGrowthMeasure hm_pos (integrable_of_isGenEulerLotka hEL)

/-- Under `IsGenEulerLotka`, `tiltedGrowthMeasure` has density `exp (-lam * t) * m t`
with respect to `μ_T`. -/
theorem tiltedGrowthMeasure_eq_withDensity {μ_T : Measure ℝ} {m : ℝ → ℝ}
    (hm_pos : ∀ᵐ t ∂μ_T, 0 < m t) {lam : ℝ} (hEL : IsGenEulerLotka μ_T m lam) :
    tiltedGrowthMeasure μ_T m lam =
      μ_T.withDensity (fun t ↦ ENNReal.ofReal (Real.exp (-lam * t) * m t)) := by
  rw [tiltedGrowthMeasure_apply, Measure.tilted,
    integral_tiltedGrowthMeasure_exponent hm_pos lam, isGenEulerLotka_iff.mp hEL]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_exp_log_sub_mul hm_pos lam] with t ht
  rw [div_one, ht]

/-- Lebesgue density form of the tilted growth distribution `q(t) = exp (-lam * t) * m(t) * f_L(t)`
on `(0, ∞)`. -/
theorem tiltedGrowthMeasure_withDensity_eq {f_L m : ℝ → ℝ} {lam : ℝ}
    (hf_meas : AEMeasurable f_L (volume.restrict (Set.Ioi 0)))
    (hf_nonneg : ∀ᵐ t ∂volume.restrict (Set.Ioi 0), 0 ≤ f_L t)
    (hm_meas : AEMeasurable m (volume.restrict (Set.Ioi 0)))
    (hm_pos : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)).withDensity (fun t ↦ ENNReal.ofReal (f_L t)),
      0 < m t)
    (hEL : IsGenEulerLotka
      ((volume.restrict (Set.Ioi 0)).withDensity (fun t ↦ ENNReal.ofReal (f_L t))) m lam) :
    tiltedGrowthMeasure
        ((volume.restrict (Set.Ioi 0)).withDensity (fun t ↦ ENNReal.ofReal (f_L t))) m lam =
      (volume.restrict (Set.Ioi 0)).withDensity
        (fun t ↦ ENNReal.ofReal (Real.exp (-lam * t) * m t * f_L t)) := by
  let ν := volume.restrict (Set.Ioi (0 : ℝ))
  rw [tiltedGrowthMeasure_eq_withDensity hm_pos hEL]
  have h1 : AEMeasurable (fun t ↦ ENNReal.ofReal (f_L t)) ν := hf_meas.ennreal_ofReal
  have h2 : AEMeasurable (fun t ↦ ENNReal.ofReal (Real.exp (-lam * t) * m t)) ν :=
    ((measurable_const.mul measurable_id).exp.aemeasurable.mul hm_meas).ennreal_ofReal
  rw [← withDensity_mul₀ h1 h2]
  refine withDensity_congr_ae ?_
  filter_upwards [hf_nonneg] with t hft
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul hft, mul_comm (f_L t)]

/-! ### Exact KL-Divergence Growth-Rate Decomposition (Eq. 10) -/

/-- Exact log-likelihood ratio between `μ_T` and `tiltedGrowthMeasure μ_T m lam`. -/
theorem llr_firstPassage_tiltedGrowthMeasure {μ_T : Measure ℝ} [IsProbabilityMeasure μ_T]
    {m : ℝ → ℝ} (hm_pos : ∀ᵐ t ∂μ_T, 0 < m t) {lam : ℝ}
    (hEL : IsGenEulerLotka μ_T m lam) :
    llr μ_T (tiltedGrowthMeasure μ_T m lam) =ᵐ[μ_T] fun t ↦ lam * t - Real.log (m t) := by
  have h_int := (integrable_tiltedGrowthMeasure_exponent_iff hm_pos lam).mpr
    (integrable_of_isGenEulerLotka hEL)
  rw [tiltedGrowthMeasure_apply]
  filter_upwards [llr_tilted_right Measure.AbsolutelyContinuous.rfl h_int, llr_self μ_T]
    with t ht h_self
  rw [ht, integral_tiltedGrowthMeasure_exponent hm_pos lam, isGenEulerLotka_iff.mp hEL,
    Real.log_one]
  simp only [Pi.zero_apply] at h_self
  rw [h_self]; ring

/-- Exact KL-divergence evaluation `klDiv μ_T (tiltedGrowthMeasure μ_T m lam)`:
it is finite and equals `lam * ⟨T_L⟩ - ⟨log m(T_L)⟩`. -/
theorem klDiv_firstPassage_tiltedGrowthMeasure_eq {μ_T : Measure ℝ} [IsProbabilityMeasure μ_T]
    {m : ℝ → ℝ} (hm_pos : ∀ᵐ t ∂μ_T, 0 < m t)
    (h_id : Integrable id μ_T) (h_log : Integrable (fun t ↦ Real.log (m t)) μ_T)
    {lam : ℝ} (hEL : IsGenEulerLotka μ_T m lam) :
    InformationTheory.klDiv μ_T (tiltedGrowthMeasure μ_T m lam) ≠ ⊤ ∧
      (InformationTheory.klDiv μ_T (tiltedGrowthMeasure μ_T m lam)).toReal =
        lam * (∫ t, t ∂μ_T) - ∫ t, Real.log (m t) ∂μ_T := by
  have h_exp_int := (integrable_tiltedGrowthMeasure_exponent_iff hm_pos lam).mpr
    (integrable_of_isGenEulerLotka hEL)
  have h_ac : μ_T ≪ tiltedGrowthMeasure μ_T m lam := by
    rw [tiltedGrowthMeasure_apply]; exact absolutelyContinuous_tilted h_exp_int
  have h_llr := llr_firstPassage_tiltedGrowthMeasure hm_pos hEL
  have h_id' : Integrable (fun t : ℝ ↦ lam * t) μ_T := h_id.const_mul lam
  have h_llr_int : Integrable (llr μ_T (tiltedGrowthMeasure μ_T m lam)) μ_T :=
    (integrable_congr h_llr).mpr (h_id'.sub h_log)
  have : IsProbabilityMeasure (tiltedGrowthMeasure μ_T m lam) :=
    isProbabilityMeasure_tiltedGrowthMeasure_of_isGenEulerLotka hm_pos hEL
  refine ⟨InformationTheory.klDiv_ne_top h_ac h_llr_int, ?_⟩
  have h_univ : μ_T Set.univ = tiltedGrowthMeasure μ_T m lam Set.univ := by
    rw [measure_univ, measure_univ]
  rw [InformationTheory.toReal_klDiv_of_measure_eq h_ac h_univ, integral_congr_ae h_llr,
    integral_sub h_id' h_log, integral_const_mul]

/-- Density-integral representation of the KL divergence between `μ_T` and its tilted growth
measure when `μ_T` has density `f_L` on `(0, ∞)`. -/
theorem klDiv_tiltedGrowthMeasure_eq_integral_density {f_L m : ℝ → ℝ} {lam : ℝ}
    (hf_meas : AEMeasurable f_L (volume.restrict (Set.Ioi 0)))
    (hf_nonneg : ∀ᵐ t ∂volume.restrict (Set.Ioi 0), 0 ≤ f_L t)
    [IsProbabilityMeasure ((volume.restrict (Set.Ioi 0)).withDensity
      (fun t ↦ ENNReal.ofReal (f_L t)))]
    (hm_pos : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)).withDensity (fun t ↦ ENNReal.ofReal (f_L t)),
      0 < m t)
    (h_id : Integrable id
      ((volume.restrict (Set.Ioi 0)).withDensity (fun t ↦ ENNReal.ofReal (f_L t))))
    (h_log : Integrable (fun t ↦ Real.log (m t))
      ((volume.restrict (Set.Ioi 0)).withDensity (fun t ↦ ENNReal.ofReal (f_L t))))
    (hEL : IsGenEulerLotka
      ((volume.restrict (Set.Ioi 0)).withDensity (fun t ↦ ENNReal.ofReal (f_L t))) m lam) :
    (InformationTheory.klDiv
        ((volume.restrict (Set.Ioi 0)).withDensity (fun t ↦ ENNReal.ofReal (f_L t)))
        (tiltedGrowthMeasure
          ((volume.restrict (Set.Ioi 0)).withDensity (fun t ↦ ENNReal.ofReal (f_L t)))
          m lam)).toReal =
      ∫ t in Set.Ioi 0,
        f_L t * Real.log (f_L t / (Real.exp (-lam * t) * m t * f_L t)) := by
  let ν := volume.restrict (Set.Ioi (0 : ℝ))
  let μ_T := ν.withDensity (fun t ↦ ENNReal.ofReal (f_L t))
  have h_id' : Integrable (fun t : ℝ ↦ lam * t) μ_T := h_id.const_mul lam
  rw [(klDiv_firstPassage_tiltedGrowthMeasure_eq hm_pos h_id h_log hEL).2,
    ← integral_const_mul, ← integral_sub h_id' h_log]
  have h1 : AEMeasurable (fun t ↦ ENNReal.ofReal (f_L t)) ν := hf_meas.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul₀ h1
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hf_nonneg, (ae_withDensity_iff' h1).mp hm_pos] with t hft hmt
  by_cases h0 : f_L t = 0
  · simp [h0]
  · have h_pos_f : 0 < f_L t := lt_of_le_of_ne hft (Ne.symm h0)
    have hm_t : 0 < m t := hmt (by simp [h_pos_f])
    rw [smul_eq_mul, ENNReal.toReal_ofReal hft]
    have h_ratio : f_L t / (Real.exp (-lam * t) * m t * f_L t) =
        (Real.exp (-lam * t) * m t)⁻¹ := by field_simp
    rw [h_ratio, Real.log_inv, Real.log_mul (Real.exp_pos _).ne' hm_t.ne', Real.log_exp]; ring

/-- Any positively supported probability measure with finite mean has strictly positive mean. -/
theorem integral_id_pos_of_Iic_zero {μ_T : Measure ℝ} [IsProbabilityMeasure μ_T]
    (hsupp : μ_T (Set.Iic 0) = 0) (h_id : Integrable id μ_T) :
    0 < ∫ t, t ∂μ_T := by
  have h_nonneg : 0 ≤ᵐ[μ_T] id := (ae_pos_of_Iic_zero hsupp).mono fun _ ht ↦ ht.le
  change 0 < ∫ t, id t ∂μ_T
  rw [integral_pos_iff_support_of_nonneg_ae h_nonneg h_id]
  have h_compl : μ_T (Function.support (id : ℝ → ℝ))ᶜ = 0 := by
    refine measure_mono_null (fun t ht ↦ ?_) hsupp
    simp only [Set.mem_compl_iff, Function.mem_support, id_eq, not_not] at ht
    simp [ht]
  have h_disj := measure_add_measure_compl (s := Function.support (id : ℝ → ℝ))
    (measurableSet_support measurable_id) (μ := μ_T)
  rw [h_compl, add_zero, measure_univ] at h_disj
  rw [h_disj]; exact zero_lt_one

/-- Exact KL-divergence decomposition of the asymptotic population growth rate into expected
logarithmic yield plus relative entropy per unit mean resetting time. -/
theorem growthRate_eq_logYield_add_klDiv {μ_T : Measure ℝ} [IsProbabilityMeasure μ_T]
    {m : ℝ → ℝ} (hm_pos : ∀ᵐ t ∂μ_T, 0 < m t)
    (h_id : Integrable id μ_T) (h_log : Integrable (fun t ↦ Real.log (m t)) μ_T)
    {lam : ℝ} (hEL : IsGenEulerLotka μ_T m lam) (h_mean_pos : 0 < ∫ t, t ∂μ_T) :
    lam = ((∫ t, Real.log (m t) ∂μ_T) +
      (InformationTheory.klDiv μ_T (tiltedGrowthMeasure μ_T m lam)).toReal) /
        (∫ t, t ∂μ_T) := by
  have h_kl := (klDiv_firstPassage_tiltedGrowthMeasure_eq hm_pos h_id h_log hEL).2
  have h_ne : (∫ t, t ∂μ_T) ≠ 0 := h_mean_pos.ne'
  rw [h_kl]; field_simp; ring

/-! ### Deterministic Benchmark Comparison and Jensen--KL Decomposition (Eq. 11) -/

/-- Deterministic benchmark growth rate `λ_det = log (m μ) / μ`. -/
noncomputable def detGrowthRate (m : ℝ → ℝ) (μ : ℝ) : ℝ :=
  Real.log (m μ) / μ

theorem detGrowthRate_def :
    detGrowthRate = fun (m : ℝ → ℝ) (μ : ℝ) ↦ Real.log (m μ) / μ :=
  (rfl)

@[simp]
theorem detGrowthRate_apply (m : ℝ → ℝ) (μ : ℝ) :
    detGrowthRate m μ = Real.log (m μ) / μ :=
  (rfl)

/-- Decomposition of `Δλ = λ - λ_det` into the Jensen log-yield penalty and the nonnegative
KL divergence `D_KL(f_L || q) / μ`. -/
theorem growthRate_sub_det_eq_jensenPenalty_add_klDiv {μ_T : Measure ℝ} [IsProbabilityMeasure μ_T]
    {m : ℝ → ℝ} (hm_pos : ∀ᵐ t ∂μ_T, 0 < m t)
    (h_id : Integrable id μ_T) (h_log : Integrable (fun t ↦ Real.log (m t)) μ_T)
    {lam : ℝ} (hEL : IsGenEulerLotka μ_T m lam) (h_mean_pos : 0 < ∫ t, t ∂μ_T) :
    let μ := ∫ t, t ∂μ_T
    lam - detGrowthRate m μ =
      ((∫ t, Real.log (m t) ∂μ_T) - Real.log (m μ)) / μ +
        (InformationTheory.klDiv μ_T (tiltedGrowthMeasure μ_T m lam)).toReal / μ := by
  intro μ
  nth_rw 1 [growthRate_eq_logYield_add_klDiv hm_pos h_id h_log hEL h_mean_pos]
  rw [detGrowthRate_apply]; ring

/-- For constant yield `m(t) = c > 0`, the Jensen penalty vanishes so `λ - λ_det = D_KL / μ ≥ 0`,
with strict inequality whenever `tiltedGrowthMeasure μ_T (fun _ ↦ c) lam ≠ μ_T`. -/
theorem constantYield_klDiv_nonneg {μ_T : Measure ℝ} [IsProbabilityMeasure μ_T]
    {c : ℝ} (hc : 0 < c) (h_id : Integrable id μ_T)
    {lam : ℝ} (hEL : IsGenEulerLotka μ_T (fun _ ↦ c) lam) (h_mean_pos : 0 < ∫ t, t ∂μ_T) :
    (lam - detGrowthRate (fun _ ↦ c) (∫ t, t ∂μ_T) =
      (InformationTheory.klDiv μ_T (tiltedGrowthMeasure μ_T (fun _ ↦ c) lam)).toReal /
        (∫ t, t ∂μ_T)) ∧
    detGrowthRate (fun _ ↦ c) (∫ t, t ∂μ_T) ≤ lam ∧
    (tiltedGrowthMeasure μ_T (fun _ ↦ c) lam ≠ μ_T →
      detGrowthRate (fun _ ↦ c) (∫ t, t ∂μ_T) < lam) := by
  have hm_pos : ∀ᵐ t ∂μ_T, 0 < (fun _ : ℝ ↦ c) t := ae_of_all _ fun _ ↦ hc
  have h_log : Integrable (fun _ : ℝ ↦ Real.log c) μ_T := integrable_const _
  have h_decomp := growthRate_sub_det_eq_jensenPenalty_add_klDiv hm_pos h_id h_log hEL h_mean_pos
  dsimp only at h_decomp
  have h_jensen : (∫ _ : ℝ, Real.log c ∂μ_T) - Real.log c = 0 := by simp
  rw [h_jensen, zero_div, zero_add] at h_decomp
  refine ⟨h_decomp, ?_, ?_⟩
  · have h_nonneg : 0 ≤
        (InformationTheory.klDiv μ_T (tiltedGrowthMeasure μ_T (fun _ ↦ c) lam)).toReal /
          (∫ t, t ∂μ_T) := div_nonneg ENNReal.toReal_nonneg h_mean_pos.le
    linarith
  · intro h_ne
    have h_ne_top := (klDiv_firstPassage_tiltedGrowthMeasure_eq hm_pos h_id h_log hEL).1
    have : IsProbabilityMeasure (tiltedGrowthMeasure μ_T (fun _ ↦ c) lam) :=
      isProbabilityMeasure_tiltedGrowthMeasure_of_isGenEulerLotka hm_pos hEL
    have h_kl_ne_zero :
        InformationTheory.klDiv μ_T (tiltedGrowthMeasure μ_T (fun _ ↦ c) lam) ≠ 0 := by
      intro h0; rw [InformationTheory.klDiv_eq_zero_iff] at h0; exact h_ne h0.symm
    have h_div_pos := div_pos (ENNReal.toReal_pos h_kl_ne_zero h_ne_top) h_mean_pos
    linarith

/-- Convexity of `log m` on `(0, ∞)` ensures stochastic fluctuations never reduce the population
growth rate relative to the deterministic benchmark (`λ_det ≤ λ`). -/
theorem convexLogYield_enhances_growth {μ_T : Measure ℝ} [IsProbabilityMeasure μ_T]
    {m : ℝ → ℝ} (hm_pos : ∀ᵐ t ∂μ_T, 0 < m t) (hsupp : μ_T (Set.Iic 0) = 0)
    (h_id : Integrable id μ_T) (h_log : Integrable (fun t ↦ Real.log (m t)) μ_T)
    (h_conv : ConvexOn ℝ (Set.Ioi 0) (fun t ↦ Real.log (m t)))
    {lam : ℝ} (hEL : IsGenEulerLotka μ_T m lam) :
    detGrowthRate m (∫ t, t ∂μ_T) ≤ lam := by
  have h_mean_pos : 0 < ∫ t, t ∂μ_T := integral_id_pos_of_Iic_zero hsupp h_id
  have h_jensen : Real.log (m (∫ t, t ∂μ_T)) ≤ ∫ t, Real.log (m t) ∂μ_T :=
    PaperLib.ConvexOn.map_integral_le_real h_conv (ae_pos_of_Iic_zero hsupp) h_id h_log
  have h_decomp := growthRate_sub_det_eq_jensenPenalty_add_klDiv hm_pos h_id h_log hEL h_mean_pos
  have h1 : 0 ≤ ((∫ t, Real.log (m t) ∂μ_T) - Real.log (m (∫ t, t ∂μ_T))) / (∫ t, t ∂μ_T) :=
    div_nonneg (sub_nonneg.mpr h_jensen) h_mean_pos.le
  have h2 : 0 ≤
      (InformationTheory.klDiv μ_T (tiltedGrowthMeasure μ_T m lam)).toReal / (∫ t, t ∂μ_T) :=
    div_nonneg ENNReal.toReal_nonneg h_mean_pos.le
  linarith

/-- Concavity of `log m` on `(0, ∞)` yields a nonpositive Jensen penalty `⟨M(T_L)⟩ - M(μ) ≤ 0`. -/
theorem concaveLogYield_jensenPenalty_nonpos {μ_T : Measure ℝ} [IsProbabilityMeasure μ_T]
    {m : ℝ → ℝ} (hsupp : μ_T (Set.Iic 0) = 0)
    (h_id : Integrable id μ_T) (h_log : Integrable (fun t ↦ Real.log (m t)) μ_T)
    (h_conc : ConcaveOn ℝ (Set.Ioi 0) (fun t ↦ Real.log (m t))) :
    (∫ t, Real.log (m t) ∂μ_T) - Real.log (m (∫ t, t ∂μ_T)) ≤ 0 :=
  sub_nonpos.mpr
    (PaperLib.ConcaveOn.le_map_integral_real h_conc (ae_pos_of_Iic_zero hsupp) h_id h_log)

/-- For power-law yield `m(t) = m₀ * t ^ β` with `0 < m₀` and `0 ≤ β`, `log m` is concave on
`(0, ∞)` and the Jensen log-yield penalty is nonpositive on any positively supported clock. -/
theorem powerLawLogYield_jensenPenalty_nonpos {μ_T : Measure ℝ} [IsProbabilityMeasure μ_T]
    {m₀ β : ℝ} (hm₀ : 0 < m₀) (hβ : 0 ≤ β) (hsupp : μ_T (Set.Iic 0) = 0)
    (h_id : Integrable id μ_T)
    (h_log : Integrable (fun t ↦ Real.log (m₀ * t ^ β)) μ_T) :
    (∫ t, Real.log (m₀ * t ^ β) ∂μ_T) - Real.log (m₀ * (∫ t, t ∂μ_T) ^ β) ≤ 0 := by
  have h_conc_aff : ConcaveOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ Real.log m₀ + β * Real.log t) :=
    (concaveOn_const (Real.log m₀) (convex_Ioi 0)).add (strictConcaveOn_log_Ioi.concaveOn.smul hβ)
  have h_conc : ConcaveOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ Real.log (m₀ * t ^ β)) :=
    h_conc_aff.congr fun t ht ↦ by
      rw [Real.log_mul hm₀.ne' (Real.rpow_pos_of_pos ht β).ne', Real.log_rpow ht β]
  exact concaveLogYield_jensenPenalty_nonpos hsupp h_id h_log h_conc

/-! ### Exponential Yield Fluctuation Neutrality (SM Section S1.3) -/

/-- For exponential yield `m(t) = exp (ω * t)` and any probability measure `μ_T` on `(0, ∞)`,
`lam = ω` is the unique generalized Euler--Lotka solution. -/
theorem isGenEulerLotka_exp_iff {μ_T : Measure ℝ} [IsProbabilityMeasure μ_T]
    (hsupp : μ_T (Set.Iic 0) = 0) (ω lam : ℝ) :
    IsGenEulerLotka μ_T (fun t ↦ Real.exp (ω * t)) lam ↔ lam = ω := by
  have h_sol : IsGenEulerLotka μ_T (fun t ↦ Real.exp (ω * t)) ω := by
    rw [isGenEulerLotka_iff]
    have h_eq : ∀ t : ℝ, Real.exp (-ω * t) * Real.exp (ω * t) = 1 := fun t ↦ by
      rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    simp_rw [h_eq]; simp
  refine ⟨fun hEL ↦ genEulerLotka_unique hsupp (ae_of_all _ fun _ ↦ Real.exp_pos _) hEL h_sol, ?_⟩
  rintro rfl; exact h_sol

/-- At `lam = ω`, exponential yield produces zero tilting and zero KL divergence. -/
theorem tiltedGrowthMeasure_exp_self {μ_T : Measure ℝ} [IsProbabilityMeasure μ_T] (ω : ℝ) :
    tiltedGrowthMeasure μ_T (fun t ↦ Real.exp (ω * t)) ω = μ_T ∧
      InformationTheory.klDiv μ_T (tiltedGrowthMeasure μ_T (fun t ↦ Real.exp (ω * t)) ω) = 0 := by
  have h_zero : (fun t ↦ Real.log (Real.exp (ω * t)) - ω * t) = 0 := by
    ext t; simp [Real.log_exp]
  have h_eq : tiltedGrowthMeasure μ_T (fun t ↦ Real.exp (ω * t)) ω = μ_T := by
    rw [tiltedGrowthMeasure_apply, h_zero, tilted_zero]
  refine ⟨h_eq, ?_⟩
  rw [h_eq, InformationTheory.klDiv_self]

/-- Deterministic benchmark growth rate for `m(t) = exp (ω * t)` equals `ω` when `μ ≠ 0`. -/
theorem detGrowthRate_exp {ω μ : ℝ} (hμ : μ ≠ 0) :
    detGrowthRate (fun t ↦ Real.exp (ω * t)) μ = ω := by
  rw [detGrowthRate_apply, Real.log_exp]; field_simp

/-- Exponential-yield fluctuation neutrality: for `m(t) = exp (ω * t)` and any positively
supported probability measure `μ_T`, `lam = ω` uniquely, `q = μ_T`, `klDiv = 0`, and
`Δλ = λ - λ_det = 0` whenever the mean is finite. -/
theorem exponentialYield_fluctuation_neutral {μ_T : Measure ℝ} [IsProbabilityMeasure μ_T]
    (hsupp : μ_T (Set.Iic 0) = 0) (ω : ℝ) :
    (∀ lam : ℝ, IsGenEulerLotka μ_T (fun t ↦ Real.exp (ω * t)) lam ↔ lam = ω) ∧
      (tiltedGrowthMeasure μ_T (fun t ↦ Real.exp (ω * t)) ω = μ_T ∧
        InformationTheory.klDiv μ_T (tiltedGrowthMeasure μ_T (fun t ↦ Real.exp (ω * t)) ω) =
          0) ∧
      (Integrable id μ_T →
        detGrowthRate (fun t ↦ Real.exp (ω * t)) (∫ t, t ∂μ_T) = ω ∧
          ω - detGrowthRate (fun t ↦ Real.exp (ω * t)) (∫ t, t ∂μ_T) = 0) := by
  refine ⟨isGenEulerLotka_exp_iff hsupp ω, tiltedGrowthMeasure_exp_self ω, fun h_id ↦ ?_⟩
  have h_det := detGrowthRate_exp (ω := ω) (integral_id_pos_of_Iic_zero hsupp h_id).ne'
  exact ⟨h_det, by linarith⟩

/-! ### Non-Vacuity Concrete Witnesses on `ProbabilityTheory.expMeasure 1` -/

private lemma expMeasure_one_Iic_zero : (ProbabilityTheory.expMeasure 1) (Set.Iic 0) = 0 := by
  have h_ae := TauCeti.Probability.ae_pos_expMeasure 1
  have h_compl : {t : ℝ | ¬ (0 < t)} = Set.Iic 0 := by ext t; simp
  rwa [ae_iff, h_compl] at h_ae

private lemma expMeasure_one_integrable_id : Integrable id (ProbabilityTheory.expMeasure 1) := by
  convert TauCeti.Probability.integrable_pow_expMeasure (r := 1) zero_lt_one 1 using 2
  exact (pow_one _).symm

/-- Concrete witness 1: exponential yield `m(t) = exp (2 * t)` under `expMeasure 1`. -/
theorem expMeasure_one_expYield_neutral :
    (∀ lam : ℝ,
      IsGenEulerLotka (ProbabilityTheory.expMeasure 1) (fun t ↦ Real.exp (2 * t)) lam ↔
        lam = 2) ∧
      tiltedGrowthMeasure (ProbabilityTheory.expMeasure 1) (fun t ↦ Real.exp (2 * t)) 2 =
        ProbabilityTheory.expMeasure 1 ∧
      InformationTheory.klDiv (ProbabilityTheory.expMeasure 1)
        (tiltedGrowthMeasure (ProbabilityTheory.expMeasure 1) (fun t ↦ Real.exp (2 * t)) 2) =
          0 ∧
      2 - detGrowthRate (fun t ↦ Real.exp (2 * t))
        (∫ t, t ∂ProbabilityTheory.expMeasure 1) = 0 := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have h_neut := exponentialYield_fluctuation_neutral expMeasure_one_Iic_zero 2
  exact ⟨h_neut.1, h_neut.2.1.1, h_neut.2.1.2, (h_neut.2.2 expMeasure_one_integrable_id).2⟩

/-- Concrete witness 2: constant yield `m(t) = 3` under `expMeasure 1`, giving `lam = 2`,
strictly positive `klDiv = 2 - log 3 > 0`, and strict growth enhancement `log 3 < 2`. -/
theorem expMeasure_one_constYield_three :
    (∀ lam : ℝ,
      IsGenEulerLotka (ProbabilityTheory.expMeasure 1) (fun _ ↦ (3 : ℝ)) lam ↔ lam = 2) ∧
      (InformationTheory.klDiv (ProbabilityTheory.expMeasure 1)
        (tiltedGrowthMeasure (ProbabilityTheory.expMeasure 1) (fun _ ↦ (3 : ℝ)) 2)).toReal =
          2 - Real.log 3 ∧
      0 < (InformationTheory.klDiv (ProbabilityTheory.expMeasure 1)
        (tiltedGrowthMeasure (ProbabilityTheory.expMeasure 1) (fun _ ↦ (3 : ℝ)) 2)).toReal ∧
      InformationTheory.klDiv (ProbabilityTheory.expMeasure 1)
        (tiltedGrowthMeasure (ProbabilityTheory.expMeasure 1) (fun _ ↦ (3 : ℝ)) 2) ≠ 0 ∧
      tiltedGrowthMeasure (ProbabilityTheory.expMeasure 1) (fun _ ↦ (3 : ℝ)) 2 ≠
        ProbabilityTheory.expMeasure 1 ∧
      detGrowthRate (fun _ ↦ (3 : ℝ)) (∫ t, t ∂ProbabilityTheory.expMeasure 1) < 2 := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have hEL2 : IsGenEulerLotka (ProbabilityTheory.expMeasure 1) (fun _ ↦ (3 : ℝ)) 2 := by
    rw [isGenEulerLotka_iff, integral_mul_const]
    have h_mgf :=
      TauCeti.Probability.mgf_id_expMeasure (r := 1) (t := -2) zero_lt_one (by norm_num)
    simp only [ProbabilityTheory.mgf, id_eq] at h_mgf
    rw [h_mgf]; norm_num
  have hm_pos : ∀ᵐ t ∂ProbabilityTheory.expMeasure 1, 0 < (fun _ : ℝ ↦ (3 : ℝ)) t :=
    ae_of_all _ fun _ ↦ by norm_num
  have h_iff : ∀ lam : ℝ,
      IsGenEulerLotka (ProbabilityTheory.expMeasure 1) (fun _ ↦ (3 : ℝ)) lam ↔ lam = 2 :=
    fun lam ↦ ⟨fun h ↦ genEulerLotka_unique expMeasure_one_Iic_zero hm_pos h hEL2,
      fun h ↦ h ▸ hEL2⟩
  have h_mean : (∫ t, t ∂ProbabilityTheory.expMeasure 1) = 1 := by
    simp [TauCeti.Probability.integral_id_expMeasure zero_lt_one]
  have h_mean_pos : 0 < ∫ t, t ∂ProbabilityTheory.expMeasure 1 := by rw [h_mean]; norm_num
  have h_const := constantYield_klDiv_nonneg (c := 3) (by norm_num)
    expMeasure_one_integrable_id hEL2 h_mean_pos
  have h_kl_eq :
      (InformationTheory.klDiv (ProbabilityTheory.expMeasure 1)
        (tiltedGrowthMeasure (ProbabilityTheory.expMeasure 1) (fun _ ↦ (3 : ℝ)) 2)).toReal =
          2 - Real.log 3 := by
    have := h_const.1
    rw [h_mean, div_one, detGrowthRate_apply, div_one] at this; linarith
  have h_exp_lt : (3 : ℝ) < Real.exp 2 := by
    have h1 : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0); linarith
    have h2 : (4 : ℝ) < Real.exp 1 * Real.exp 1 := by nlinarith
    rw [← Real.exp_add] at h2; norm_num at h2; linarith
  have h_log_lt : Real.log 3 < 2 := by
    rw [← Real.log_exp 2]; exact Real.log_lt_log (by norm_num) h_exp_lt
  have h_kl_pos :
      0 < (InformationTheory.klDiv (ProbabilityTheory.expMeasure 1)
        (tiltedGrowthMeasure (ProbabilityTheory.expMeasure 1) (fun _ ↦ (3 : ℝ)) 2)).toReal := by
    rw [h_kl_eq]; linarith
  have h_kl_ne_zero :
      InformationTheory.klDiv (ProbabilityTheory.expMeasure 1)
        (tiltedGrowthMeasure (ProbabilityTheory.expMeasure 1) (fun _ ↦ (3 : ℝ)) 2) ≠ 0 := by
    intro h0; rw [h0] at h_kl_pos; simp at h_kl_pos
  have h_tilt_ne :
      tiltedGrowthMeasure (ProbabilityTheory.expMeasure 1) (fun _ ↦ (3 : ℝ)) 2 ≠
        ProbabilityTheory.expMeasure 1 := by
    intro h_eq; apply h_kl_ne_zero; rw [h_eq, InformationTheory.klDiv_self]
  exact ⟨h_iff, h_kl_eq, h_kl_pos, h_kl_ne_zero, h_tilt_ne, h_const.2.2 h_tilt_ne⟩

end

end Papers.arxiv_2605_16693
