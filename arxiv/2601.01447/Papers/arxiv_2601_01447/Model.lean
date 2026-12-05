module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Platon Promyslov, "On the
   integro-differential equation arising in the ruin problem for annuity payment models",
   arXiv:2601.01447v1, https://arxiv.org/abs/2601.01447v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.Monotone
import TauCeti.MeasureTheory.Measure.Interval

/-!
# Annuity Ruin Model Parameters, Jump Distribution, and Integro-Differential Operators

This module defines the model parameters, jump-size tail distribution $\bar{F} = 1 - F$,
integro-differential operators (\ref{int-diff}), (\ref{IDE-F}), (\ref{IDE}), and (\ref{Ag(u)}),
the Fubini integration-by-parts bridge relating (\ref{int-diff}) and (\ref{IDE-F}), the
weighted supremum operator bound (\ref{bound-A}), and the integrating-factor reduction (\ref{IDE1})
for Platon Promyslov's *"On the integro-differential equation arising in the ruin problem for
annuity payment models"* (`arXiv:2601.01447`).

## Main declarations

* `Papers.«arxiv-2601.01447».AnnuityParams`,
  `Papers.«arxiv-2601.01447».IsValidAnnuityParams`,
  `Papers.«arxiv-2601.01447».AnnuityParams.drift`,
  `Papers.«arxiv-2601.01447».AnnuityParams.vol`,
  `Papers.«arxiv-2601.01447».AnnuityParams.gamma`,
  `Papers.«arxiv-2601.01447».AnnuityParams.alpha`,
  `Papers.«arxiv-2601.01447».AnnuityParams.mu`.
* `Papers.«arxiv-2601.01447».IsValidJumpMeasure`,
  `Papers.«arxiv-2601.01447».tailCdf`,
  `Papers.«arxiv-2601.01447».tailCdfLeft`,
  `Papers.«arxiv-2601.01447».integral_tailCdf_Ioi_eq`.
* `Papers.«arxiv-2601.01447».ideOpA`,
  `Papers.«arxiv-2601.01447».integratingFactor`,
  `Papers.«arxiv-2601.01447».SatisfiesReducedIDE`,
  `Papers.«arxiv-2601.01447».SatisfiesRuinsIDEAlt`,
  `Papers.«arxiv-2601.01447».SatisfiesRuinsIDE`,
  `Papers.«arxiv-2601.01447».integral_sub_eq_integral_deriv_mul_tailCdf`,
  `Papers.«arxiv-2601.01447».satisfiesRuinsIDEAlt_iff_satisfiesRuinsIDE`,
  `Papers.«arxiv-2601.01447».satisfiesRuinsIDE_of_reducedIDE`,
  `Papers.«arxiv-2601.01447».reducedIDE_iff_integratingFactor_deriv`,
  `Papers.«arxiv-2601.01447».abs_ideOpA_le`,
  `Papers.«arxiv-2601.01447».standardAnnuityParams`,
  `Papers.«arxiv-2601.01447».isValidAnnuityParams_standard`,
  `Papers.«arxiv-2601.01447».gamma_standardAnnuityParams`,
  `Papers.«arxiv-2601.01447».isValidJumpMeasure_expMeasure`.

## Source correspondence

* Section 1 (\ref{one})–(\ref{int-diff}) and Theorem \ref{main}: `AnnuityParams`,
  `IsValidAnnuityParams`, `IsValidJumpMeasure`, `SatisfiesRuinsIDE`,
  `standardAnnuityParams`, `isValidJumpMeasure_expMeasure`.
* Section 2 (\ref{IDE-F})–(\ref{IDE1}) and (\ref{bound-A}): `AnnuityParams.gamma`,
  `AnnuityParams.alpha`, `AnnuityParams.mu`, `tailCdf`, `ideOpA`, `integratingFactor`,
  `SatisfiesReducedIDE`, `SatisfiesRuinsIDEAlt`, `integral_sub_eq_integral_deriv_mul_tailCdf`,
  `satisfiesRuinsIDE_of_reducedIDE`, `reducedIDE_iff_integratingFactor_deriv`, `abs_ideOpA_le`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory TauCeti.Probability
open scoped Topology

namespace Papers.arxiv_2601_01447

/-! ### 1. Model Parameters and Derived IDE Coefficients -/

/-- Parameters of the annuity ruin model with risky geometric Brownian motion investment and
constant risk-free interest rate. -/
@[ext]
structure AnnuityParams where
  /-- Constant pension payment rate $c > 0$. -/
  c : ℝ
  /-- Fixed fraction $\kappa \neq 0$ of the capital reserve invested in the risky asset. -/
  κ : ℝ
  /-- Drift parameter $a$ of the risky asset. -/
  a : ℝ
  /-- Risk-free interest rate $r$ of the bank account. -/
  r : ℝ
  /-- Volatility parameter $\sigma > 0$ of the risky asset. -/
  σ : ℝ
  /-- Poisson jump arrival intensity $\lambda > 0$. -/
  lam : ℝ

/-- Admissibility conditions on `AnnuityParams`: positive payout rate $c > 0$, nonzero risky
allocation $\kappa \neq 0$, positive volatility $\sigma > 0$, and positive arrival intensity
$\lambda > 0$. -/
def IsValidAnnuityParams (p : AnnuityParams) : Prop :=
  0 < p.c ∧ p.κ ≠ 0 ∧ 0 < p.σ ∧ 0 < p.lam

/-- Definitional characterization of `IsValidAnnuityParams`. -/
theorem isValidAnnuityParams_iff (p : AnnuityParams) :
    IsValidAnnuityParams p ↔ 0 < p.c ∧ p.κ ≠ 0 ∧ 0 < p.σ ∧ 0 < p.lam :=
  Iff.rfl

namespace IsValidAnnuityParams

theorem c_pos {p : AnnuityParams} (hp : IsValidAnnuityParams p) : 0 < p.c := hp.1
theorem kappa_ne_zero {p : AnnuityParams} (hp : IsValidAnnuityParams p) : p.κ ≠ 0 := hp.2.1
theorem sigma_pos {p : AnnuityParams} (hp : IsValidAnnuityParams p) : 0 < p.σ := hp.2.2.1
theorem lam_pos {p : AnnuityParams} (hp : IsValidAnnuityParams p) : 0 < p.lam := hp.2.2.2

theorem vol_sq_pos {p : AnnuityParams} (hp : IsValidAnnuityParams p) :
    0 < p.κ ^ 2 * p.σ ^ 2 :=
  mul_pos (sq_pos_of_ne_zero hp.kappa_ne_zero) (sq_pos_of_pos hp.sigma_pos)

theorem vol_ne_zero {p : AnnuityParams} (hp : IsValidAnnuityParams p) :
    p.κ * p.σ ≠ 0 :=
  mul_ne_zero hp.kappa_ne_zero hp.sigma_pos.ne'

end IsValidAnnuityParams

namespace AnnuityParams

/-- Effective portfolio drift $(a - r)\kappa + r$ appearing in (\ref{two}). -/
def drift (p : AnnuityParams) : ℝ := (p.a - p.r) * p.κ + p.r

/-- Effective portfolio volatility $\kappa \sigma$ appearing in (\ref{two}). -/
def vol (p : AnnuityParams) : ℝ := p.κ * p.σ

/-- Dimensionless exponent $\gamma := \frac{2((a - r)\kappa + r)}{\kappa^2 \sigma^2}$ from
Section 2 (line 166). -/
def gamma (p : AnnuityParams) : ℝ :=
  2 * ((p.a - p.r) * p.κ + p.r) / (p.κ ^ 2 * p.σ ^ 2)

/-- Dimensionless drift-to-variance ratio $\alpha := \frac{2c}{\kappa^2 \sigma^2}$ from
Section 2 (line 166). -/
def alpha (p : AnnuityParams) : ℝ := 2 * p.c / (p.κ ^ 2 * p.σ ^ 2)

/-- Dimensionless jump-intensity ratio $\mu := \frac{2\lambda}{\kappa^2 \sigma^2}$ from
Section 2 (line 166). -/
def mu (p : AnnuityParams) : ℝ := 2 * p.lam / (p.κ ^ 2 * p.σ ^ 2)

@[simp]
theorem drift_def (p : AnnuityParams) : p.drift = (p.a - p.r) * p.κ + p.r := rfl

@[simp]
theorem vol_def (p : AnnuityParams) : p.vol = p.κ * p.σ := rfl

@[simp]
theorem gamma_def (p : AnnuityParams) :
    p.gamma = 2 * ((p.a - p.r) * p.κ + p.r) / (p.κ ^ 2 * p.σ ^ 2) := rfl

@[simp]
theorem alpha_def (p : AnnuityParams) : p.alpha = 2 * p.c / (p.κ ^ 2 * p.σ ^ 2) := rfl

@[simp]
theorem mu_def (p : AnnuityParams) : p.mu = 2 * p.lam / (p.κ ^ 2 * p.σ ^ 2) := rfl

end AnnuityParams

theorem IsValidAnnuityParams.alpha_pos {p : AnnuityParams} (hp : IsValidAnnuityParams p) :
    0 < p.alpha :=
  div_pos (mul_pos zero_lt_two hp.c_pos) hp.vol_sq_pos

theorem IsValidAnnuityParams.mu_pos {p : AnnuityParams} (hp : IsValidAnnuityParams p) :
    0 < p.mu :=
  div_pos (mul_pos zero_lt_two hp.lam_pos) hp.vol_sq_pos

theorem IsValidAnnuityParams.ide_lhs_eq {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    (u g1 g2 : ℝ) :
    (1 / 2 : ℝ) * p.κ ^ 2 * p.σ ^ 2 * u ^ 2 * g2 +
        ((p.a - p.r) * p.κ + p.r) * u * g1 - p.c * g1 =
      (1 / 2 : ℝ) * p.κ ^ 2 * p.σ ^ 2 * (u ^ 2 * g2 + (p.gamma * u - p.alpha) * g1) := by
  have hκ : p.κ ≠ 0 := hp.kappa_ne_zero
  have hσ : p.σ ≠ 0 := hp.sigma_pos.ne'
  simp only [AnnuityParams.gamma_def, AnnuityParams.alpha_def]
  field_simp
  ring

theorem IsValidAnnuityParams.lam_eq {p : AnnuityParams} (hp : IsValidAnnuityParams p) :
    p.lam = (1 / 2 : ℝ) * p.κ ^ 2 * p.σ ^ 2 * p.mu := by
  have hκ : p.κ ≠ 0 := hp.kappa_ne_zero
  have hσ : p.σ ≠ 0 := hp.sigma_pos.ne'
  simp only [AnnuityParams.mu_def]
  field_simp

/-! ### 2. Jump Size Distribution and Tail CDF $\bar{F}$ -/

/-- Admissibility conditions on the jump-size distribution $\nu$: a Borel probability measure
concentrated on $(0, \infty)$ ($F(0) = \nu((-\infty, 0]) = 0$) with finite mean
$\mathbb{E}[\xi] < \infty$. -/
def IsValidJumpMeasure (ν : Measure ℝ) : Prop :=
  IsProbabilityMeasure ν ∧ ν (Iic 0) = 0 ∧ Integrable (fun x : ℝ ↦ x) ν

/-- Definitional characterization of `IsValidJumpMeasure`. -/
theorem isValidJumpMeasure_iff (ν : Measure ℝ) :
    IsValidJumpMeasure ν ↔
      IsProbabilityMeasure ν ∧ ν (Iic 0) = 0 ∧ Integrable (fun x : ℝ ↦ x) ν :=
  Iff.rfl

namespace IsValidJumpMeasure

theorem isProbabilityMeasure {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) :
    IsProbabilityMeasure ν := hν.1

theorem measure_Iic_zero {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) :
    ν (Iic 0) = 0 := hν.2.1

theorem integrable_id {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) :
    Integrable (fun x : ℝ ↦ x) ν := hν.2.2

theorem ae_pos {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) :
    ∀ᵐ x ∂ν, 0 < x := by
  have hset : {x : ℝ | ¬ 0 < x} = Iic 0 := by ext x; simp
  rw [ae_iff, hset]
  exact hν.measure_Iic_zero

theorem expectation_pos {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) :
    0 < ∫ x, x ∂ν := by
  have := hν.isProbabilityMeasure
  rw [integral_pos_iff_support_of_nonneg_ae (hν.ae_pos.mono fun _ h ↦ h.le) hν.integrable_id]
  have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun x : ℝ ↦ x) := fun x hx ↦ ne_of_gt hx
  have hIoi : ν (Ioi (0 : ℝ)) = 1 := by
    have h := measure_compl (s := Iic (0 : ℝ)) measurableSet_Iic (measure_ne_top ν _)
    rw [compl_Iic, hν.measure_Iic_zero, measure_univ, tsub_zero] at h
    exact h
  exact lt_of_lt_of_le zero_lt_one (hIoi ▸ measure_mono hsub)

end IsValidJumpMeasure

/-- Right-continuous survival tail function $\bar{F}(z) := 1 - F(z) = \nu((z, \infty))$. -/
def tailCdf (ν : Measure ℝ) (z : ℝ) : ℝ := ν.real (Ioi z)

/-- Left limit $\bar{F}(z-) := \nu([z, \infty))$ of the survival tail function. -/
def tailCdfLeft (ν : Measure ℝ) (z : ℝ) : ℝ := ν.real (Ici z)

@[simp]
theorem tailCdf_def (ν : Measure ℝ) (z : ℝ) : tailCdf ν z = ν.real (Ioi z) := rfl

@[simp]
theorem tailCdfLeft_def (ν : Measure ℝ) (z : ℝ) : tailCdfLeft ν z = ν.real (Ici z) := rfl

theorem tailCdf_nonneg (ν : Measure ℝ) (z : ℝ) : 0 ≤ tailCdf ν z :=
  measureReal_nonneg

theorem tailCdfLeft_nonneg (ν : Measure ℝ) (z : ℝ) : 0 ≤ tailCdfLeft ν z :=
  measureReal_nonneg

theorem tailCdf_le_one (ν : Measure ℝ) [IsProbabilityMeasure ν] (z : ℝ) :
    tailCdf ν z ≤ 1 :=
  measureReal_le_one

theorem tailCdfLeft_le_one (ν : Measure ℝ) [IsProbabilityMeasure ν] (z : ℝ) :
    tailCdfLeft ν z ≤ 1 :=
  measureReal_le_one

theorem tailCdf_antitone (ν : Measure ℝ) [IsFiniteMeasure ν] : Antitone (tailCdf ν) :=
  fun _ _ hab ↦ measureReal_mono (Ioi_subset_Ioi hab)

theorem tailCdfLeft_antitone (ν : Measure ℝ) [IsFiniteMeasure ν] : Antitone (tailCdfLeft ν) :=
  fun _ _ hab ↦ measureReal_mono (Ici_subset_Ici.mpr hab)

@[fun_prop]
theorem measurable_tailCdf (ν : Measure ℝ) [IsFiniteMeasure ν] : Measurable (tailCdf ν) :=
  (tailCdf_antitone ν).measurable

@[fun_prop]
theorem measurable_tailCdfLeft (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Measurable (tailCdfLeft ν) :=
  (tailCdfLeft_antitone ν).measurable

theorem tailCdf_eq_one_of_nonpos {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h0 : ν (Iic 0) = 0) {z : ℝ} (hz : z ≤ 0) : tailCdf ν z = 1 := by
  have hnull : ν (Iic z) = 0 := measure_mono_null (Iic_subset_Iic.mpr hz) h0
  have h := measureReal_compl (μ := ν) (s := Iic z) measurableSet_Iic
  rw [compl_Iic, ← tailCdf_def] at h
  rw [h]
  simp [Measure.real, hnull]

theorem tendsto_tailCdf_nhdsGT (ν : Measure ℝ) [IsFiniteMeasure ν] (y : ℝ) :
    Tendsto (tailCdf ν) (𝓝[>] y) (𝓝 (tailCdf ν y)) := by
  have h : Tendsto (fun x : ℝ ↦ ν (Iic x)) (𝓝[>] y) (𝓝 (ν (Iic y))) :=
    tendsto_measure_Iic_nhdsGT (μ := ν) ⟨y + 1, lt_add_one y, measure_ne_top ν _⟩
  have hreal : Tendsto (fun x : ℝ ↦ ν.real (Iic x)) (𝓝[>] y) (𝓝 (ν.real (Iic y))) :=
    (ENNReal.continuousAt_toReal (measure_ne_top ν _)).tendsto.comp h
  have hsub := (tendsto_const_nhds (x := ν.real univ)).sub hreal
  have hcompl (x : ℝ) : ν.real univ - ν.real (Iic x) = tailCdf ν x := by
    have hc := measureReal_compl (μ := ν) (s := Iic x) measurableSet_Iic
    rw [compl_Iic, ← tailCdf_def] at hc
    exact hc.symm
  simp only [hcompl] at hsub
  exact hsub

theorem tendsto_tailCdf_nhdsLT (ν : Measure ℝ) [IsFiniteMeasure ν] (y : ℝ) :
    Tendsto (tailCdf ν) (𝓝[<] y) (𝓝 (tailCdfLeft ν y)) := by
  let f : ℝ → ℝ := fun x ↦ ν.real (Iic x)
  have hf_mono : Monotone f := fun _ _ h ↦ measureReal_mono (Iic_subset_Iic.mpr h)
  have hf_lim : Tendsto f (𝓝[<] y) (𝓝 (Function.leftLim f y)) := hf_mono.tendsto_leftLim y
  let u : ℕ → ℝ := fun n ↦ y - 1 / ((n : ℝ) + 1)
  have hu_lt : Tendsto u atTop (𝓝[<] y) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u ?_
      (.of_forall fun n ↦ sub_lt_self y (by positivity))
    simpa only [u, sub_zero] using
      tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hUnion : (⋃ n : ℕ, Iic (u n)) = Iio y := by
    ext z
    simp only [mem_iUnion, mem_Iic, mem_Iio, u]
    refine ⟨fun ⟨n, hn⟩ ↦ lt_of_le_of_lt hn (sub_lt_self y (by positivity)), fun hz ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hz)
    exact ⟨n, by linarith⟩
  have hmono_s : Monotone (fun n : ℕ ↦ Iic (u n)) := by
    intro m n hmn
    refine Iic_subset_Iic.mpr (sub_le_sub_left ?_ y)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have hmeas_lim : Tendsto (fun n : ℕ ↦ ν (Iic (u n))) atTop (𝓝 (ν (Iio y))) := by
    rw [← hUnion]
    exact tendsto_measure_iUnion_atTop hmono_s
  have hreal_lim : Tendsto (f ∘ u) atTop (𝓝 (ν.real (Iio y))) :=
    (ENNReal.continuousAt_toReal (measure_ne_top ν _)).tendsto.comp hmeas_lim
  have hleft_eq : Function.leftLim f y = ν.real (Iio y) :=
    tendsto_nhds_unique (hf_lim.comp hu_lt) hreal_lim
  have hsub := (tendsto_const_nhds (x := ν.real univ)).sub (hleft_eq ▸ hf_lim)
  have hcompl1 (x : ℝ) : ν.real univ - f x = tailCdf ν x := by
    have hc := measureReal_compl (μ := ν) (s := Iic x) measurableSet_Iic
    rw [compl_Iic, ← tailCdf_def] at hc
    exact hc.symm
  have hcompl2 : ν.real univ - ν.real (Iio y) = tailCdfLeft ν y := by
    have hc := measureReal_compl (μ := ν) (s := Iio y) measurableSet_Iio
    rw [compl_Iio, ← tailCdfLeft_def] at hc
    exact hc.symm
  simp only [hcompl1, hcompl2] at hsub
  exact hsub

theorem tailCdfLeft_ae_eq (ν : Measure ℝ) [IsFiniteMeasure ν] :
    tailCdfLeft ν =ᵐ[volume] tailCdf ν := by
  have hcont : ∀ᵐ y ∂(volume : Measure ℝ), y ∉ {x | ¬ContinuousAt (tailCdf ν) x} :=
    (tailCdf_antitone ν).countable_not_continuousAt.ae_notMem volume
  filter_upwards [hcont] with y hy
  have hy' : ContinuousAt (tailCdf ν) y := not_not.mp hy
  exact tendsto_nhds_unique (tendsto_tailCdf_nhdsLT ν y) (hy'.mono_left nhdsWithin_le_nhds)

private lemma lintegral_tailCdf_eq_lintegral_id {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) :
    (∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (tailCdf ν z)) = ∫⁻ y, ‖y‖ₑ ∂ν := by
  have := hν.isProbabilityMeasure
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_snd)
  have hl : (∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (tailCdf ν z)) =
      ∫⁻ z, ∫⁻ y, S.indicator (fun _ ↦ (1 : ENNReal)) (z, y) ∂ν ∂volume := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : 0 < z
    · rw [indicator_of_mem hz, tailCdf_def, Measure.real_def,
        ENNReal.ofReal_toReal (measure_ne_top ν _)]
      have hsub : (fun y ↦ S.indicator (fun _ ↦ (1 : ENNReal)) (z, y)) =
          (Ioi z).indicator (fun _ ↦ 1) := by
        ext y; by_cases hy : z < y <;> simp [S, hz, hy]
      rw [hsub, lintegral_indicator measurableSet_Ioi, setLIntegral_const, one_mul]
    · rw [indicator_of_notMem hz]
      have hsub : (fun y ↦ S.indicator (fun _ ↦ (1 : ENNReal)) (z, y)) = fun _ ↦ 0 := by
        ext y; simp [S, hz]
      rw [hsub, lintegral_zero]
  have hr : (∫⁻ y, ∫⁻ z, S.indicator (fun _ ↦ (1 : ENNReal)) (z, y) ∂volume ∂ν) =
      ∫⁻ y, ‖y‖ₑ ∂ν := by
    refine lintegral_congr_ae (hν.ae_pos.mono fun y hy ↦ ?_)
    dsimp only
    have hsub : (fun z ↦ S.indicator (fun _ ↦ (1 : ENNReal)) (z, y)) =
        (Ioo 0 y).indicator (fun _ ↦ 1) := by
      ext z; by_cases hz1 : 0 < z <;> by_cases hz2 : z < y <;> simp [S, hz1, hz2]
    rw [hsub, lintegral_indicator measurableSet_Ioo, setLIntegral_const, one_mul,
      Real.volume_Ioo, sub_zero, Real.eNorm_eq_ofReal_abs, abs_of_pos hy]
  have hS_aem : AEMeasurable (S.indicator (fun _ ↦ (1 : ENNReal))) (volume.prod ν) :=
    (measurable_const.indicator hS).aemeasurable
  rw [hl, ← lintegral_prod _ hS_aem, lintegral_prod_symm _ hS_aem, hr]

theorem integral_tailCdf_Ioi_eq {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) :
    IntegrableOn (tailCdf ν) (Ioi (0 : ℝ)) volume ∧
      ∫ z in Ioi (0 : ℝ), tailCdf ν z = ∫ y, y ∂ν := by
  have := hν.isProbabilityMeasure
  have hfin : (∫⁻ z in Ioi (0 : ℝ), ‖tailCdf ν z‖ₑ) < ⊤ := by
    have heq : (∫⁻ z in Ioi (0 : ℝ), ‖tailCdf ν z‖ₑ) =
        ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (tailCdf ν z) :=
      setLIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (tailCdf_nonneg ν z)]
    rw [heq, lintegral_tailCdf_eq_lintegral_id hν]
    exact hν.integrable_id.2
  have hint : IntegrableOn (tailCdf ν) (Ioi (0 : ℝ)) volume :=
    ⟨(measurable_tailCdf ν).aestronglyMeasurable, hfin⟩
  refine ⟨hint, ?_⟩
  have h1 := ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun z _ ↦ tailCdf_nonneg ν z))
  have h2 := ofReal_integral_eq_lintegral_ofReal hν.integrable_id
    (hν.ae_pos.mono fun _ h ↦ h.le)
  have h3 : (∫⁻ y, ENNReal.ofReal y ∂ν) = ∫⁻ y, ‖y‖ₑ ∂ν := by
    refine lintegral_congr_ae (hν.ae_pos.mono fun y hy ↦ ?_)
    rw [Real.eNorm_eq_ofReal_abs, abs_of_pos hy]
  have h4 := congrArg ENNReal.toReal (h1.trans (lintegral_tailCdf_eq_lintegral_id hν |>.trans
    (h3.symm.trans h2.symm)))
  have hi1 : 0 ≤ ∫ z in Ioi (0 : ℝ), tailCdf ν z :=
    setIntegral_nonneg measurableSet_Ioi fun z _ ↦ tailCdf_nonneg ν z
  have hi2 : 0 ≤ ∫ y, y ∂ν := integral_nonneg_of_ae (hν.ae_pos.mono fun _ h ↦ h.le)
  simpa only [ENNReal.toReal_ofReal hi1, ENNReal.toReal_ofReal hi2] using h4

/-! ### 3. Fubini Integration-by-Parts Bridge and IDE Operators -/

private lemma map_add_left_volume_Ioi (u : ℝ) :
    (volume.restrict (Ioi (0 : ℝ))).map (u + ·) = volume.restrict (Ioi u) := by
  ext s hs
  rw [Measure.map_apply (measurable_const_add u) hs,
    Measure.restrict_apply ((measurable_const_add u) hs),
    Measure.restrict_apply hs]
  have hpre : (u + ·) ⁻¹' s ∩ Ioi (0 : ℝ) = (u + ·) ⁻¹' (s ∩ Ioi u) := by
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_Ioi, lt_add_iff_pos_right]
  rw [hpre, ← Measure.map_apply (measurable_const_add u) (hs.inter measurableSet_Ioi),
    map_add_left_eq_self]

/-- **Fubini integration-by-parts identity** (Section 2, lines 152–155): for any $u > 0$ and
any function $\Phi$ that is $C^1$ on $(0, \infty)$ with derivative $g$ integrable on $(u, \infty)$,
$$\int_0^\infty (\Phi(u + y) - \Phi(u))\,dF(y) = \int_0^\infty g(u + z)\bar{F}(z)\,dz.$$ -/
theorem integral_sub_eq_integral_deriv_mul_tailCdf {ν : Measure ℝ} (hν : IsValidJumpMeasure ν)
    {u : ℝ} (hu : 0 < u) {Φ g : ℝ → ℝ} (hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt Φ (g x) x)
    (hg_cont : ContinuousOn g (Ioi (0 : ℝ))) (hg_int : IntegrableOn g (Ioi u) volume) :
    Integrable (fun y ↦ Φ (u + y) - Φ u) ν ∧
      IntegrableOn (fun z ↦ g (u + z) * tailCdf ν z) (Ioi (0 : ℝ)) volume ∧
      ∫ y, (Φ (u + y) - Φ u) ∂ν = ∫ z in Ioi (0 : ℝ), g (u + z) * tailCdf ν z := by
  have := hν.isProbabilityMeasure
  let μ₁ : Measure ℝ := ν.restrict (Ioi 0)
  have hμ₁ : μ₁ = ν := Measure.restrict_eq_self_of_ae_mem hν.ae_pos
  let μ₂ : Measure ℝ := volume.restrict (Ioi 0)
  have hmap : μ₂.map (u + ·) = volume.restrict (Ioi u) := map_add_left_volume_Ioi u
  have hg_shift : Integrable (fun z ↦ g (u + z)) μ₂ := by
    change Integrable (g ∘ (u + ·)) μ₂
    rw [← integrable_map_measure (by
      rw [hmap]; exact hg_int.aestronglyMeasurable) (measurable_const_add u).aemeasurable, hmap]
    exact hg_int
  let g₀ : ℝ → ℝ := (Ioi (0 : ℝ)).indicator g
  have hg₀_meas : Measurable g₀ := by
    refine @measurable_of_restrict_of_restrict_compl ℝ ℝ _ _ g₀ (Ioi (0 : ℝ)) measurableSet_Ioi
      ?_ ?_
    · have hsub : (Ioi (0 : ℝ)).domRestrict g₀ = (Ioi (0 : ℝ)).domRestrict g := by
        ext x; simp [g₀]
      rw [hsub]
      exact (continuousOn_iff_continuous_domRestrict.1 hg_cont).measurable
    · have hsub : (Ioi (0 : ℝ))ᶜ.domRestrict g₀ = 0 := by
        ext x; simp [g₀, indicator_of_notMem x.2]
      rw [hsub]
      exact measurable_const
  let F : ℝ → ℝ → ℝ := fun y z ↦ if z < y then g₀ (u + z) else 0
  have hF_meas : Measurable (Function.uncurry F) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      (hg₀_meas.comp ((measurable_const_add u).comp measurable_snd)) measurable_const
  have hF_int : Integrable (Function.uncurry F) (μ₁.prod μ₂) := by
    have hdom : Integrable (fun p : ℝ × ℝ ↦ (1 : ℝ) * ‖g (u + p.2)‖) (μ₁.prod μ₂) :=
      (integrable_const (1 : ℝ)).mul_prod hg_shift.norm
    refine hdom.mono' hF_meas.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun z hz ↦ hz))] with p hp
    have huz : 0 < u + p.2 := add_pos hu hp
    dsimp only [Function.uncurry, F, g₀]
    split_ifs
    · rw [one_mul, indicator_of_mem huz]
    · rw [norm_zero, one_mul]; exact norm_nonneg _
  have hswap := integral_integral_swap hF_int
  have hinner_y : ∀ y ∈ Ioi (0 : ℝ), ∫ z, F y z ∂μ₂ = Φ (u + y) - Φ u := by
    intro y hy
    have hsub_u : uIcc u (u + y) ⊆ Ioi (0 : ℝ) := by
      rw [uIcc_of_le (le_add_of_nonneg_right hy.le)]
      exact fun x hx ↦ lt_of_lt_of_le hu hx.1
    have hint_uv : IntervalIntegrable g volume u (u + y) :=
      (hg_cont.mono hsub_u).intervalIntegrable
    have hftc : ∫ x in u..(u + y), g x = Φ (u + y) - Φ u :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ hderiv x (hsub_u hx)) hint_uv
    rw [← hftc, intervalIntegral.integral_of_le (le_add_of_nonneg_right hy.le),
      ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    have hIoo : Ioo u (u + y) = Ioi u ∩ Iio (u + y) := rfl
    have hmeas_ind : AEStronglyMeasurable ((Iio (u + y)).indicator g)
        (volume.restrict (Ioi u)) := by
      have hsub_ioo : Ioo u (u + y) ⊆ Ioi (0 : ℝ) := fun x hx ↦ lt_of_lt_of_le hu hx.1.le
      have hioo_meas : AEStronglyMeasurable ((Ioo u (u + y)).indicator g) volume :=
        (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
          ((hg_cont.mono hsub_ioo).aestronglyMeasurable measurableSet_Ioo)
      refine hioo_meas.restrict.congr ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall ?_))
      intro x hx
      by_cases hx2 : x < u + y
      · have hxoo : x ∈ Ioo u (u + y) := ⟨hx, hx2⟩
        rw [indicator_of_mem hxoo, indicator_of_mem hx2]
      · have hxnoo : x ∉ Ioo u (u + y) := fun h ↦ hx2 h.2
        rw [indicator_of_notMem hxnoo, indicator_of_notMem hx2]
    rw [hIoo, ← setIntegral_indicator measurableSet_Iio, ← hmap,
      integral_map (measurable_const_add u).aemeasurable (hmap ▸ hmeas_ind)]
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
    have huz : 0 < u + z := add_pos hu hz
    dsimp only [F, g₀]
    rw [indicator_of_mem huz]
    by_cases hzy : z < y
    · have hmem : u + z ∈ Iio (u + y) := by simpa only [mem_Iio, add_lt_add_iff_left] using hzy
      rw [ite_eq_left hzy, indicator_of_mem hmem]
    · have hnmem : u + z ∉ Iio (u + y) := by
        simpa only [mem_Iio, add_lt_add_iff_left] using hzy
      rw [ite_eq_right hzy, indicator_of_notMem hnmem]
  have hint_y : Integrable (fun y ↦ Φ (u + y) - Φ u) ν :=
    hμ₁ ▸ hF_int.integral_prod_left.congr
      ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall hinner_y))
  have hinner_z : ∀ z ∈ Ioi (0 : ℝ), ∫ y, F y z ∂μ₁ = g (u + z) * tailCdf ν z := by
    intro z hz
    have huz : 0 < u + z := add_pos hu hz
    have heq : (fun y ↦ F y z) = (Ioi z).indicator (fun _ ↦ g (u + z)) := by
      ext y; dsimp only [F, g₀]; rw [indicator_of_mem huz]
      by_cases hzy : z < y
      · rw [ite_eq_left hzy, indicator_of_mem hzy]
      · rw [ite_eq_right hzy, indicator_of_notMem hzy]
    rw [heq, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_self_of_subset_left (Ioi_subset_Ioi hz.le), setIntegral_const, smul_eq_mul,
      mul_comm, tailCdf_def]
  have hint_z : IntegrableOn (fun z ↦ g (u + z) * tailCdf ν z) (Ioi (0 : ℝ)) volume :=
    hF_int.integral_prod_right.congr
      ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall hinner_z))
  refine ⟨hint_y, hint_z, ?_⟩
  have hlhs : ∫ y, (Φ (u + y) - Φ u) ∂ν = ∫ y, (∫ z, F y z ∂μ₂) ∂μ₁ :=
    hμ₁ ▸ integral_congr_ae
      ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun y hy ↦ (hinner_y y hy).symm))
  have hrhs : ∫ z in Ioi (0 : ℝ), g (u + z) * tailCdf ν z = ∫ z, (∫ y, F y z ∂μ₁) ∂μ₂ :=
    setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ (hinner_z z hz).symm
  rw [hlhs, hrhs, hswap]

/-- Integral operator $A g(u) := \mu \int_0^\infty g(u + z)\bar{F}(z)\,dz$ from (\ref{Ag(u)}). -/
def ideOpA (p : AnnuityParams) (ν : Measure ℝ) (g : ℝ → ℝ) (u : ℝ) : ℝ :=
  p.mu * ∫ z in Ioi (0 : ℝ), g (u + z) * tailCdf ν z

@[simp]
theorem ideOpA_def (p : AnnuityParams) (ν : Measure ℝ) (g : ℝ → ℝ) (u : ℝ) :
    ideOpA p ν g u = p.mu * ∫ z in Ioi (0 : ℝ), g (u + z) * tailCdf ν z :=
  rfl

/-- Integrating factor $M(u) := u^\gamma e^{\alpha / u}$ from (\ref{IDE1}) and Section 2. -/
def integratingFactor (p : AnnuityParams) (u : ℝ) : ℝ :=
  u ^ p.gamma * Real.exp (p.alpha / u)

@[simp]
theorem integratingFactor_def (p : AnnuityParams) (u : ℝ) :
    integratingFactor p u = u ^ p.gamma * Real.exp (p.alpha / u) :=
  rfl

theorem integratingFactor_pos (p : AnnuityParams) {u : ℝ} (hu : 0 < u) :
    0 < integratingFactor p u :=
  mul_pos (Real.rpow_pos_of_pos hu p.gamma) (Real.exp_pos _)

/-- First-order reduced integro-differential equation (\ref{IDE}) on
$S \subseteq (0, \infty)$:
$$u^2 g'(u) + (\gamma u - \alpha) g(u) = -A g(u).$$ -/
def SatisfiesReducedIDE (p : AnnuityParams) (ν : Measure ℝ) (g : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ u ∈ S,
    HasDerivWithinAt g ((-(p.gamma * u - p.alpha) * g u - ideOpA p ν g u) / u ^ 2) S u

/-- Integrated-tail form (\ref{IDE-F}) of the second-order IDE on $(0, \infty)$:
$$\frac{1}{2}\kappa^2\sigma^2 u^2 \Phi''(u) + ((a-r)\kappa + r) u \Phi'(u) - c \Phi'(u)
  = -\lambda \int_0^\infty \Phi'(u+y)\bar{F}(y)\,dy.$$ -/
def SatisfiesRuinsIDEAlt (p : AnnuityParams) (ν : Measure ℝ) (Φ : ℝ → ℝ) : Prop :=
  ∀ u ∈ Ioi (0 : ℝ),
    DifferentiableAt ℝ Φ u ∧ DifferentiableAt ℝ (deriv Φ) u ∧
      (1 / 2 : ℝ) * p.κ ^ 2 * p.σ ^ 2 * u ^ 2 * deriv (deriv Φ) u +
          ((p.a - p.r) * p.κ + p.r) * u * deriv Φ u - p.c * deriv Φ u =
        -p.lam * ∫ y in Ioi (0 : ℝ), deriv Φ (u + y) * tailCdf ν y

/-- Classical integro-differential equation (\ref{int-diff}) on $(0, \infty)$:
$$\frac{1}{2}\kappa^2\sigma^2 u^2 \Phi''(u) + ((a-r)\kappa + r) u \Phi'(u)
  = c \Phi'(u) - \lambda \int_0^\infty (\Phi(u+y) - \Phi(u))\,dF(y).$$ -/
def SatisfiesRuinsIDE (p : AnnuityParams) (ν : Measure ℝ) (Φ : ℝ → ℝ) : Prop :=
  ∀ u ∈ Ioi (0 : ℝ),
    DifferentiableAt ℝ Φ u ∧ DifferentiableAt ℝ (deriv Φ) u ∧
      (1 / 2 : ℝ) * p.κ ^ 2 * p.σ ^ 2 * u ^ 2 * deriv (deriv Φ) u +
          ((p.a - p.r) * p.κ + p.r) * u * deriv Φ u =
        p.c * deriv Φ u - p.lam * ∫ y, (Φ (u + y) - Φ u) ∂ν

theorem satisfiesRuinsIDEAlt_iff_satisfiesRuinsIDE {p : AnnuityParams} {ν : Measure ℝ}
    (hν : IsValidJumpMeasure ν) {Φ : ℝ → ℝ} (hΦ_cont : ContinuousOn (deriv Φ) (Ioi (0 : ℝ)))
    (hΦ_int : ∀ u ∈ Ioi (0 : ℝ), IntegrableOn (deriv Φ) (Ioi u) volume) :
    SatisfiesRuinsIDEAlt p ν Φ ↔ SatisfiesRuinsIDE p ν Φ := by
  refine ⟨fun h u hu ↦ ?_, fun h u hu ↦ ?_⟩
  · obtain ⟨hd1, hd2, heq⟩ := h u hu
    have hibp := (integral_sub_eq_integral_deriv_mul_tailCdf hν hu
      (fun x hx ↦ (h x hx).1.hasDerivAt) hΦ_cont (hΦ_int u hu)).2.2
    refine ⟨hd1, hd2, ?_⟩
    rw [hibp]
    linarith
  · obtain ⟨hd1, hd2, heq⟩ := h u hu
    have hibp := (integral_sub_eq_integral_deriv_mul_tailCdf hν hu
      (fun x hx ↦ (h x hx).1.hasDerivAt) hΦ_cont (hΦ_int u hu)).2.2
    refine ⟨hd1, hd2, ?_⟩
    rw [← hibp]
    linarith

/-- Bridge from the first-order reduced IDE (\ref{IDE}) for $g$ on $(0, \infty)$ to the
second-order ruin IDE (\ref{int-diff}) for any antiderivative $\Phi$ of $g$ on $(0, \infty)$. -/
theorem satisfiesRuinsIDE_of_reducedIDE {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) {Φ g : ℝ → ℝ}
    (hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt Φ (g u) u)
    (hg_cont : ContinuousOn g (Ioi (0 : ℝ)))
    (hg_int : ∀ u ∈ Ioi (0 : ℝ), IntegrableOn g (Ioi u) volume)
    (hred : SatisfiesReducedIDE p ν g (Ioi (0 : ℝ))) :
    SatisfiesRuinsIDE p ν Φ := by
  have hΦ_deriv : ∀ u ∈ Ioi (0 : ℝ), deriv Φ u = g u := fun u hu ↦ (hderiv u hu).deriv
  have hΦ_cont : ContinuousOn (deriv Φ) (Ioi (0 : ℝ)) :=
    hg_cont.congr fun u hu ↦ hΦ_deriv u hu
  have hΦ_int : ∀ u ∈ Ioi (0 : ℝ), IntegrableOn (deriv Φ) (Ioi u) volume :=
    fun u hu ↦ (hg_int u hu).congr_fun
      (fun x hx ↦ (hΦ_deriv x (hu.trans hx)).symm) measurableSet_Ioi
  rw [← satisfiesRuinsIDEAlt_iff_satisfiesRuinsIDE hν hΦ_cont hΦ_int]
  intro u hu
  have hu_pos : 0 < u := hu
  have hd_within : HasDerivWithinAt g
      ((-(p.gamma * u - p.alpha) * g u - ideOpA p ν g u) / u ^ 2) (Ioi (0 : ℝ)) u :=
    hred u hu
  have hd_at : HasDerivAt g
      ((-(p.gamma * u - p.alpha) * g u - ideOpA p ν g u) / u ^ 2) u :=
    hd_within.hasDerivAt (isOpen_Ioi.mem_nhds hu)
  have hdΦ_at : HasDerivAt (deriv Φ)
      ((-(p.gamma * u - p.alpha) * g u - ideOpA p ν g u) / u ^ 2) u := by
    refine hd_at.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hu] with x hx
    exact hΦ_deriv x hx
  refine ⟨(hderiv u hu).differentiableAt, hdΦ_at.differentiableAt, ?_⟩
  rw [hdΦ_at.deriv, hΦ_deriv u hu, hp.ide_lhs_eq]
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu_pos.ne'
  have hmul : u ^ 2 * ((-(p.gamma * u - p.alpha) * g u - ideOpA p ν g u) / u ^ 2) +
      (p.gamma * u - p.alpha) * g u = -ideOpA p ν g u := by
    field_simp
    ring
  rw [hmul, ideOpA_def]
  have hint_congr : (∫ y in Ioi (0 : ℝ), deriv Φ (u + y) * tailCdf ν y) =
      ∫ y in Ioi (0 : ℝ), g (u + y) * tailCdf ν y := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    rw [hΦ_deriv (u + y) (add_pos hu_pos hy)]
  rw [hint_congr, hp.lam_eq]
  ring

theorem hasDerivAt_integratingFactor (p : AnnuityParams) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (integratingFactor p)
      ((p.gamma * u - p.alpha) * u ^ (p.gamma - 2) * Real.exp (p.alpha / u)) u := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ p.gamma) (p.gamma * u ^ (p.gamma - 1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl hu.ne')
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (p.alpha / x))
      (Real.exp (p.alpha / u) * (p.alpha * (-1 / u ^ 2))) u := by
    have hinv : HasDerivAt (fun x : ℝ ↦ p.alpha * x⁻¹) (p.alpha * (-1 / u ^ 2)) u := by
      simpa only [one_div, neg_div] using (hasDerivAt_inv hu.ne').const_mul p.alpha
    simpa only [div_eq_mul_inv] using hinv.exp
  have hprod := h1.mul h2
  refine hprod.congr_deriv ?_
  have hr1 : u ^ (p.gamma - 1) = u * u ^ (p.gamma - 2) := by
    rw [show p.gamma - 1 = 1 + (p.gamma - 2) by ring, Real.rpow_add hu, Real.rpow_one]
  have hr2 : u ^ p.gamma / u ^ 2 = u ^ (p.gamma - 2) := by
    rw [← Real.rpow_natCast u 2, ← Real.rpow_sub hu, Nat.cast_ofNat]
  calc
    p.gamma * u ^ (p.gamma - 1) * Real.exp (p.alpha / u) +
        u ^ p.gamma * (Real.exp (p.alpha / u) * (p.alpha * (-1 / u ^ 2)))
      = p.gamma * (u * u ^ (p.gamma - 2)) * Real.exp (p.alpha / u) -
          p.alpha * (u ^ p.gamma / u ^ 2) * Real.exp (p.alpha / u) := by
        rw [hr1]; ring
    _ = (p.gamma * u - p.alpha) * u ^ (p.gamma - 2) * Real.exp (p.alpha / u) := by
        rw [hr2]; ring

/-- Equivalence between the reduced IDE (\ref{IDE}) and the integrating-factor derivative form
(\ref{IDE1}) at any point $u > 0$. -/
theorem reducedIDE_iff_integratingFactor_deriv (p : AnnuityParams) (ν : Measure ℝ) (g : ℝ → ℝ)
    {S : Set ℝ} {u : ℝ} (hu : 0 < u) :
    HasDerivWithinAt g ((-(p.gamma * u - p.alpha) * g u - ideOpA p ν g u) / u ^ 2) S u ↔
      HasDerivWithinAt (fun x ↦ integratingFactor p x * g x)
        (-u ^ (p.gamma - 2) * Real.exp (p.alpha / u) * ideOpA p ν g u) S u := by
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu.ne'
  have hM := (hasDerivAt_integratingFactor p hu).hasDerivWithinAt (s := S)
  have hM_pos : 0 < integratingFactor p u := integratingFactor_pos p hu
  have hr_mul : u ^ p.gamma = u ^ 2 * u ^ (p.gamma - 2) := by
    rw [← Real.rpow_natCast u 2, ← Real.rpow_add hu, Nat.cast_ofNat]
    congr 1; ring
  constructor
  · intro hg
    refine (hM.mul hg).congr_deriv ?_
    simp only [integratingFactor_def]
    rw [hr_mul]
    field_simp
    ring
  · intro hMg
    have hinvM : HasDerivWithinAt (fun x ↦ (integratingFactor p x)⁻¹)
        (-((p.gamma * u - p.alpha) * u ^ (p.gamma - 2) * Real.exp (p.alpha / u)) /
          (integratingFactor p u) ^ 2) S u :=
      hM.inv hM_pos.ne'
    have hprod := hinvM.mul hMg
    have hcongr : g =ᶠ[𝓝[S] u]
        (fun x ↦ (integratingFactor p x)⁻¹ * (integratingFactor p x * g x)) := by
      have hnhds : Ioi (0 : ℝ) ∈ 𝓝[S] u := nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hu)
      filter_upwards [hnhds] with x hx
      rw [inv_mul_cancel_left₀ (integratingFactor_pos p hx).ne']
    refine (hprod.congr_of_eventuallyEq hcongr (by
      simp only [Pi.mul_apply, inv_mul_cancel_left₀ hM_pos.ne'])).congr_deriv ?_
    simp only [integratingFactor_def] at hM_pos ⊢
    have hexp : Real.exp (p.alpha / u) ≠ 0 := Real.exp_ne_zero _
    have hur : u ^ p.gamma ≠ 0 := (Real.rpow_pos_of_pos hu p.gamma).ne'
    rw [hr_mul] at hur ⊢
    field_simp
    ring

/-- Weighted supremum operator bound (\ref{bound-A}): for $u \ge u_0 > 0$ and $q \ge 0$,
$$|A g(u)| \le \mu \|g\|_{q, u_0} u_0^{-q} \mathbb{E}[\xi].$$ -/
theorem abs_ideOpA_le {p : AnnuityParams} (hp_mu : 0 < p.mu) {ν : Measure ℝ}
    (hν : IsValidJumpMeasure ν) {u₀ q M : ℝ} (hu₀ : 0 < u₀) (hq : 0 ≤ q) (hM : 0 ≤ M)
    {g : ℝ → ℝ} (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi u₀)))
    (hg_bound : ∀ x, u₀ ≤ x → |g x| ≤ M * x ^ (-q)) {u : ℝ} (hu : u₀ ≤ u) :
    IntegrableOn (fun z ↦ g (u + z) * tailCdf ν z) (Ioi (0 : ℝ)) volume ∧
      |ideOpA p ν g u| ≤ p.mu * M * u₀ ^ (-q) * ∫ y, y ∂ν := by
  have := hν.isProbabilityMeasure
  have hmap : (volume.restrict (Ioi (0 : ℝ))).map (u + ·) = volume.restrict (Ioi u) :=
    map_add_left_volume_Ioi u
  have hqmp : QuasiMeasurePreserving (u + ·)
      (volume.restrict (Ioi (0 : ℝ))) (volume.restrict (Ioi u)) :=
    ⟨(measurable_const_add u).aemeasurable, hmap ▸ Measure.AbsolutelyContinuous.rfl⟩
  have hg_rest : AEStronglyMeasurable g (volume.restrict (Ioi u)) :=
    hg_meas.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi hu) le_rfl)
  have hg_shift : AEStronglyMeasurable (fun z ↦ g (u + z)) (volume.restrict (Ioi 0)) :=
    hg_rest.comp_quasiMeasurePreserving hqmp
  obtain ⟨hint_tail, heq_tail⟩ := integral_tailCdf_Ioi_eq hν
  let C : ℝ := M * u₀ ^ (-q)
  have hC : 0 ≤ C := mul_nonneg hM (Real.rpow_nonneg hu₀.le _)
  have hpt : ∀ z ∈ Ioi (0 : ℝ), |g (u + z) * tailCdf ν z| ≤ C * tailCdf ν z := by
    intro z hz
    have huz : u₀ ≤ u + z := hu.trans (le_add_of_nonneg_right hz.le)
    rw [abs_mul, abs_of_nonneg (tailCdf_nonneg ν z)]
    refine mul_le_mul_of_nonneg_right ?_ (tailCdf_nonneg ν z)
    exact (hg_bound (u + z) huz).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hu₀ huz (neg_nonpos.mpr hq)) hM)
  have hdom : IntegrableOn (fun z ↦ C * tailCdf ν z) (Ioi (0 : ℝ)) volume :=
    hint_tail.const_mul C
  have hint : IntegrableOn (fun z ↦ g (u + z) * tailCdf ν z) (Ioi (0 : ℝ)) volume := by
    refine hdom.mono' (hg_shift.mul (measurable_tailCdf ν).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    rw [Real.norm_eq_abs]
    exact hpt z hz
  refine ⟨hint, ?_⟩
  rw [ideOpA_def, abs_mul, abs_of_pos hp_mu]
  have hint_le : |∫ z in Ioi (0 : ℝ), g (u + z) * tailCdf ν z| ≤
      ∫ z in Ioi (0 : ℝ), C * tailCdf ν z := by
    calc |∫ z in Ioi (0 : ℝ), g (u + z) * tailCdf ν z|
        = ‖∫ z in Ioi (0 : ℝ), g (u + z) * tailCdf ν z‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ z in Ioi (0 : ℝ), ‖g (u + z) * tailCdf ν z‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ z in Ioi (0 : ℝ), C * tailCdf ν z := by
          refine integral_mono_of_nonneg
            ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun z _ ↦ norm_nonneg _))
            hdom ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
          rw [Real.norm_eq_abs]
          exact hpt z hz
  rw [integral_const_mul, heq_tail] at hint_le
  calc p.mu * |∫ z in Ioi (0 : ℝ), g (u + z) * tailCdf ν z|
      ≤ p.mu * (C * ∫ y, y ∂ν) := mul_le_mul_of_nonneg_left hint_le hp_mu.le
    _ = p.mu * M * u₀ ^ (-q) * ∫ y, y ∂ν := by dsimp only [C]; ring

/-! ### 4. Canonical Parameter and Jump Measure Witnesses -/

/-- Canonical non-degenerate annuity parameters with $(c, \kappa, a, r, \sigma, \lambda) =
(1, 1, 2, 0, 1, 1)$, giving $\gamma = 4 > 1$, $\alpha = 2$, and $\mu = 2$. -/
def standardAnnuityParams : AnnuityParams :=
  ⟨1, 1, 2, 0, 1, 1⟩

theorem isValidAnnuityParams_standard : IsValidAnnuityParams standardAnnuityParams := by
  norm_num [IsValidAnnuityParams, standardAnnuityParams]

theorem gamma_standardAnnuityParams : 1 < standardAnnuityParams.gamma := by
  norm_num [AnnuityParams.gamma_def, standardAnnuityParams]

/-- Every positive-rate exponential law is an admissible jump-size distribution. -/
theorem isValidJumpMeasure_expMeasure {r : ℝ} (hr : 0 < r) :
    IsValidJumpMeasure (expMeasure r) := by
  refine ⟨isProbabilityMeasure_expMeasure hr, ?_, ?_⟩
  · have hset : {x : ℝ | ¬ 0 < x} = Iic 0 := by ext x; simp
    have hpos := ae_pos_expMeasure r
    rw [ae_iff, hset] at hpos
    exact hpos
  · simpa using integrable_pow_expMeasure hr 1

end Papers.arxiv_2601_01447

