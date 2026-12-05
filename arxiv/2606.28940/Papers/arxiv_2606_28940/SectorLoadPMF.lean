module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaushlendra Pandey, Nithin V Sabu, Abhishek
   K. Gupta, "Modeling and Analysis of Sensing Assisted UAV Networks for Urban Vehicular
   Communications", arXiv:2606.28940 (v1), https://arxiv.org/abs/2606.28940. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_28940/README.md.
-/

public import Papers.arxiv_2606_28940.SectorCountPGF

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz

/-!
# Sector Sensing Load Probability Mass Function (Section III, Corollary 3.1)

This module formalizes Corollary 3.1 (`\label{cor:PMFloadtypicalcell}`,
lines 871–890) and the zero-argument cumulant equation (41) (lines 922–941) of
`arXiv:2606.28940v1`:

1. **Zero-argument PGF cumulant $f_0(r_{\mathrm{s}}) = g_\gamma(0, r_{\mathrm{s}})$**:
   `sectorZeroCumulant`, integral representation `sectorZeroCumulant_eq_integral`, sign bounds
   `sectorZeroCumulant_nonpos` and `sectorZeroCumulant_neg`.
2. **Origin cumulant derivatives $g_\gamma^{(m)}(0, r_{\mathrm{s}})$ and Taylor coefficients
   $f_m(r_{\mathrm{s}})$**:
   `sectorDerivZero` and `sectorTaylorCoeff`, interval integrability, positivity
   `sectorDerivZero_pos` and `sectorTaylorCoeff_pos_of_pos`, entire power-series expansion
   `hasSum_sectorTaylorCoeff` and `hasFPowerSeriesOnBall_sectorPGFExponent`, and origin derivative
   identification `iteratedDeriv_sectorPGFExponent_zero`.
3. **Faà di Bruno sector sensing load PMF $p_k(r_{\mathrm{s}})$**:
   `sectorLoadPMF` over `partitionTuples k`, explicit low-order formulas `sectorLoadPMF_zero`,
   `sectorLoadPMF_one`, and `sectorLoadPMF_two`, origin PGF derivative theorem
   `iteratedDeriv_sectorVehiclePGF_zero`, genuine Cox point-process PMF theorem
   `measureReal_sectorVehicleCount_eq_sectorLoadPMF`, and normalization `hasSum_sectorLoadPMF`.

## Main declarations

- `Papers.arxiv_2606_28940.sectorZeroCumulant`,
  `Papers.arxiv_2606_28940.sectorZeroCumulant_eq_integral`,
  `Papers.arxiv_2606_28940.sectorZeroCumulant_nonpos`,
  `Papers.arxiv_2606_28940.sectorZeroCumulant_neg`:
  zero-argument cumulant $f_0(r_{\mathrm{s}}) = g_\gamma(0, r_{\mathrm{s}})$ and strict
  negativity.
- `Papers.arxiv_2606_28940.sectorDerivZero`,
  `Papers.arxiv_2606_28940.sectorTaylorCoeff`,
  `Papers.arxiv_2606_28940.hasSum_sectorTaylorCoeff`,
  `Papers.arxiv_2606_28940.hasFPowerSeriesOnBall_sectorPGFExponent`,
  `Papers.arxiv_2606_28940.iteratedDeriv_sectorPGFExponent_zero`:
  cumulant derivatives $g_\gamma^{(m)}(0, r_{\mathrm{s}})$ and analytic Taylor expansion.
- `Papers.arxiv_2606_28940.sectorLoadPMF`,
  `Papers.arxiv_2606_28940.iteratedDeriv_sectorVehiclePGF_zero`,
  `Papers.arxiv_2606_28940.measureReal_sectorVehicleCount_eq_sectorLoadPMF`,
  `Papers.arxiv_2606_28940.measureReal_sectorVehicleCount_natCast_eq_sectorLoadPMF`,
  `Papers.arxiv_2606_28940.measure_sectorVehicleCount_eq_sectorLoadPMF`,
  `Papers.arxiv_2606_28940.hasSum_sectorLoadPMF`,
  `Papers.arxiv_2606_28940.hasSum_sectorLoadPMF_mul_pow`,
  `Papers.arxiv_2606_28940.sectorLoadPMF_pos`:
  Corollary 3.1 Faà di Bruno PMF, Cox-process law identification, and PMF properties.

## Source correspondence

- `uav_isac_f.tex` (`arXiv:2606.28940v1`):
  Section III, Corollary 3.1 (`\label{cor:PMFloadtypicalcell}`, eq. `\label{PMF}`, lines 871–890)
  and Corollary 3.3 zero-cumulant formula (lines 922–941).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter FormalMultilinearSeries Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology Nat

namespace Papers.arxiv_2606_28940

/-! ### Bounded interval integrability and uniform interior chord lower bounds -/

private lemma intervalIntegrable_of_measurable_bounded {g : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hg : Measurable g) (M : ℝ) (hbnd : ∀ ρ ∈ Icc 0 L, |g ρ| ≤ M) :
    IntervalIntegrable g volume 0 L := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hL]
  refine (integrableOn_const (C := M) (by simp)).mono' hg.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Icc fun ρ hρ ↦ ?_)
  simpa only [Real.norm_eq_abs] using hbnd ρ hρ

private lemma pow_mul_exp_neg_integral_bounds {g : ℝ → ℝ} {L B : ℝ} (hL : 0 ≤ L)
    (hg : Measurable g) (hnn : ∀ ρ ∈ Icc 0 L, 0 ≤ g ρ) (hbnd : ∀ ρ ∈ Icc 0 L, g ρ ≤ B)
    (m : ℕ) :
    IntervalIntegrable (fun ρ ↦ g ρ ^ m * Real.exp (-g ρ)) volume 0 L ∧
      0 ≤ (∫ ρ in (0 : ℝ)..L, g ρ ^ m * Real.exp (-g ρ)) ∧
      (∫ ρ in (0 : ℝ)..L, g ρ ^ m * Real.exp (-g ρ)) ≤ L * B ^ m := by
  have hpt : ∀ ρ ∈ Icc 0 L, 0 ≤ g ρ ^ m * Real.exp (-g ρ) ∧
      g ρ ^ m * Real.exp (-g ρ) ≤ B ^ m := fun ρ hρ ↦ by
    have hg0 := hnn ρ hρ
    have hexp1 : Real.exp (-g ρ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    refine ⟨mul_nonneg (pow_nonneg hg0 m) (Real.exp_nonneg _), ?_⟩
    calc g ρ ^ m * Real.exp (-g ρ)
        ≤ g ρ ^ m * 1 := mul_le_mul_of_nonneg_left hexp1 (pow_nonneg hg0 m)
      _ = g ρ ^ m := mul_one _
      _ ≤ B ^ m := pow_le_pow_left₀ hg0 (hbnd ρ hρ) m
  have hint : IntervalIntegrable (fun ρ ↦ g ρ ^ m * Real.exp (-g ρ)) volume 0 L :=
    intervalIntegrable_of_measurable_bounded hL (by fun_prop) (B ^ m) fun ρ hρ ↦ by
      rw [abs_of_nonneg (hpt ρ hρ).1]
      exact (hpt ρ hρ).2
  refine ⟨hint, intervalIntegral.integral_nonneg hL fun ρ hρ ↦ (hpt ρ hρ).1, ?_⟩
  have hm := intervalIntegral.integral_mono_on hL hint intervalIntegrable_const
    fun ρ hρ ↦ (hpt ρ hρ).2
  simpa [intervalIntegral.integral_const, smul_eq_mul] using hm

private lemma abs_elevationAngle_le_pi (r H : ℝ) : |elevationAngle r H| ≤ Real.pi := by
  rw [elevationAngle_def]
  split_ifs
  · have h1 := (Real.neg_pi_div_two_lt_arctan (r / H)).le
    have h2 := (Real.arctan_lt_pi_div_two (r / H)).le
    rw [abs_le]
    constructor <;> linarith [Real.pi_pos]
  · have h1 := (Real.neg_pi_div_two_lt_arctan (H / r)).le
    have h2 := (Real.arctan_lt_pi_div_two (H / r)).le
    rw [abs_le]
    constructor <;> linarith [Real.pi_pos]

private lemma losProb_ge_pos_const {a : ℝ} (ha : 0 ≤ a) (b r H : ℝ) :
    1 / (1 + a * Real.exp (|b| * (180 + |a|))) ≤ losProb a b r H := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have habs : |elevationAngle r H| ≤ Real.pi := abs_elevationAngle_le_pi r H
  have hdeg_lt : |(180 / Real.pi) * elevationAngle r H| ≤ 180 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    calc (180 / Real.pi) * |elevationAngle r H|
        ≤ (180 / Real.pi) * Real.pi := mul_le_mul_of_nonneg_left habs (by positivity)
      _ = 180 := by field_simp [hpi.ne']
  have hexp_arg : -b * ((180 / Real.pi) * elevationAngle r H - a) ≤ |b| * (180 + |a|) := by
    calc -b * ((180 / Real.pi) * elevationAngle r H - a)
        ≤ |-b * ((180 / Real.pi) * elevationAngle r H - a)| := le_abs_self _
      _ = |b| * |(180 / Real.pi) * elevationAngle r H - a| := by rw [abs_mul, abs_neg]
      _ ≤ |b| * (|(180 / Real.pi) * elevationAngle r H| + |a|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg b)
      _ ≤ |b| * (180 + |a|) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg b)
  have hden_pos : 0 < 1 + a * Real.exp (-b * ((180 / Real.pi) * elevationAngle r H - a)) := by
    linarith [mul_nonneg ha (Real.exp_nonneg (-b * ((180 / Real.pi) * elevationAngle r H - a)))]
  have hden_le : 1 + a * Real.exp (-b * ((180 / Real.pi) * elevationAngle r H - a)) ≤
      1 + a * Real.exp (|b| * (180 + |a|)) := by
    linarith [mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) ha]
  rw [losProb_def]
  exact one_div_le_one_div_of_le hden_pos hden_le

private lemma integral_pos_of_subinterval_lower_bound {F : ℝ → ℝ} {rs r₁ r₂ c : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ < r₂) (hr₂ : r₂ ≤ rs) (hc : 0 < c)
    (hint : IntervalIntegrable F volume 0 rs) (hnn : ∀ ρ ∈ Icc 0 rs, 0 ≤ F ρ)
    (hlow : ∀ ρ ∈ Icc r₁ r₂, c ≤ F ρ) :
    0 < ∫ ρ in (0 : ℝ)..rs, F ρ := by
  have hrs : 0 ≤ rs := hr₁.trans (hr₁₂.le.trans hr₂)
  have hint_01 : IntervalIntegrable F volume 0 r₁ := hint.mono_set (by
    rw [uIcc_of_le hrs, uIcc_of_le hr₁]
    exact fun x hx ↦ ⟨hx.1, hx.2.trans (hr₁₂.le.trans hr₂)⟩)
  have hint_12 : IntervalIntegrable F volume r₁ r₂ := hint.mono_set (by
    rw [uIcc_of_le hrs, uIcc_of_le hr₁₂.le]
    exact fun x hx ↦ ⟨hr₁.trans hx.1, hx.2.trans hr₂⟩)
  have hint_2s : IntervalIntegrable F volume r₂ rs := hint.mono_set (by
    rw [uIcc_of_le hrs, uIcc_of_le hr₂]
    exact fun x hx ↦ ⟨(hr₁.trans hr₁₂.le).trans hx.1, hx.2⟩)
  have hsplit : (∫ ρ in (0 : ℝ)..rs, F ρ) =
      (∫ ρ in (0 : ℝ)..r₁, F ρ) + (∫ ρ in r₁..r₂, F ρ) + (∫ ρ in r₂..rs, F ρ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_01.trans hint_12) hint_2s,
      ← intervalIntegral.integral_add_adjacent_intervals hint_01 hint_12]
  have h1 : 0 ≤ ∫ ρ in (0 : ℝ)..r₁, F ρ :=
    intervalIntegral.integral_nonneg hr₁ fun ρ hρ ↦
      hnn ρ ⟨hρ.1, hρ.2.trans (hr₁₂.le.trans hr₂)⟩
  have h3 : 0 ≤ ∫ ρ in r₂..rs, F ρ :=
    intervalIntegral.integral_nonneg hr₂ fun ρ hρ ↦
      hnn ρ ⟨(hr₁.trans hr₁₂.le).trans hρ.1, hρ.2⟩
  have h2 : (r₂ - r₁) * c ≤ ∫ ρ in r₁..r₂, F ρ := by
    simpa [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on hr₁₂.le intervalIntegrable_const hint_12 hlow
  linarith [mul_pos (sub_pos.mpr hr₁₂) hc]

private lemma exists_pos_lower_bound_vertChordIntensity {a : ℝ} (ha : 0 ≤ a) (b H : ℝ)
    {rs γ lamV : ℝ} (hrs : 0 < rs) (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (hlamV : 0 < lamV) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ ρ ∈ Icc (rs / 4) (rs / 2), c₀ ≤ vertChordIntensity a b H rs γ lamV ρ := by
  have htan : 0 < Real.tan (γ / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  let δ₀ : ℝ := min (√(rs ^ 2 - (rs / 2) ^ 2)) ((rs / 4) * Real.tan (γ / 2))
  have hδ₀_pos : 0 < δ₀ :=
    lt_min (Real.sqrt_pos.mpr (by nlinarith)) (mul_pos (by positivity) htan)
  let pmin : ℝ := 1 / (1 + a * Real.exp (|b| * (180 + |a|)))
  have hpmin_pos : 0 < pmin := by
    dsimp [pmin]
    have hnn : 0 ≤ a * Real.exp (|b| * (180 + |a|)) := mul_nonneg ha (Real.exp_nonneg _)
    positivity
  refine ⟨2 * δ₀ * lamV * pmin, by positivity, fun ρ hρ ↦ ?_⟩
  have hδ_le : δ₀ ≤ vertChordHalfLength rs γ ρ := by
    rw [vertChordHalfLength_def]
    refine min_le_min (Real.sqrt_le_sqrt ?_) (mul_le_mul_of_nonneg_right hρ.1 htan.le)
    have hρ0 : 0 ≤ ρ := by linarith [hρ.1]
    nlinarith [hρ.2]
  let L : ℝ := vertChordHalfLength rs γ ρ
  let g : ℝ → ℝ := fun y ↦ lamV * losProb a b (√(ρ ^ 2 + y ^ 2)) H
  have hg_int : ∀ u v : ℝ, IntervalIntegrable g volume u v := fun u v ↦ by
    have hswap : g = fun y : ℝ ↦ lamV * losProb a b (√(y ^ 2 + ρ ^ 2)) H := by
      ext y; simp only [g, add_comm]
    rw [hswap]
    exact intervalIntegrable_lamV_mul_losProb ha b H lamV ρ u v
  have hsplit : (∫ y in (-L)..L, g y) =
      (∫ y in (-L)..(-δ₀), g y) + (∫ y in (-δ₀)..δ₀, g y) + (∫ y in δ₀..L, g y) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals ((hg_int (-L) (-δ₀)).trans
        (hg_int (-δ₀) δ₀)) (hg_int δ₀ L),
      ← intervalIntegral.integral_add_adjacent_intervals (hg_int (-L) (-δ₀)) (hg_int (-δ₀) δ₀)]
  have hleft : 0 ≤ ∫ y in (-L)..(-δ₀), g y :=
    intervalIntegral.integral_nonneg (by linarith) fun y _ ↦
      mul_nonneg hlamV.le (losProb_pos ha b _ H).le
  have hright : 0 ≤ ∫ y in δ₀..L, g y :=
    intervalIntegral.integral_nonneg hδ_le fun y _ ↦
      mul_nonneg hlamV.le (losProb_pos ha b _ H).le
  have hmid : 2 * δ₀ * (lamV * pmin) ≤ ∫ y in (-δ₀)..δ₀, g y := by
    have hmono := intervalIntegral.integral_mono_on (by linarith : -δ₀ ≤ δ₀)
      intervalIntegrable_const (hg_int (-δ₀) δ₀) fun y _ ↦
        mul_le_mul_of_nonneg_left (losProb_ge_pos_const ha b _ H) hlamV.le
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  rw [vertChordIntensity_def]
  change 2 * δ₀ * lamV * pmin ≤ ∫ y in (-L)..L, g y
  linarith

/-! ### Zero-argument cumulant $f_0(r_{\mathrm{s}}) = g_\gamma(0, r_{\mathrm{s}})$ -/

/-- Zero-argument PGF cumulant $f_0(r_{\mathrm{s}}) = g_\gamma(0, r_{\mathrm{s}})$ of a single
angular sector of beamwidth $\gamma$ and sensing radius $r_{\mathrm{s}}$. -/
def sectorZeroCumulant (a b H γ lamL lamV rs : ℝ) : ℝ :=
  sectorPGFExponent a b H rs γ lamL lamV 0

/-- Defining equation for `sectorZeroCumulant`. -/
theorem sectorZeroCumulant_def (a b H γ lamL lamV rs : ℝ) :
    sectorZeroCumulant a b H γ lamL lamV rs =
      sectorPGFExponent a b H rs γ lamL lamV 0 := (rfl)

/-- Explicit integral formula for $f_0(r_{\mathrm{s}})$:
$$f_0(r_{\mathrm{s}}) = \lambda_\ell \left[
  2 \int_0^{r_{\mathrm{s}}\sin(\gamma/2)} \left(e^{-\Lambda_{\mathrm{h}}(\rho)} - 1\right)
    \mathrm{d}\rho +
  \int_0^{r_{\mathrm{s}}} \left(e^{-\Lambda_{\mathrm{v}}(\rho)} - 1\right)
    \mathrm{d}\rho \right].$$ -/
theorem sectorZeroCumulant_eq_integral (a b H γ lamL lamV rs : ℝ) :
    sectorZeroCumulant a b H γ lamL lamV rs =
      lamL *
        (2 * (∫ ρ in (0 : ℝ)..(rs * Real.sin (γ / 2)),
            (Real.exp (-horizChordIntensity a b H rs γ lamV ρ) - 1)) +
          ∫ ρ in (0 : ℝ)..rs,
            (Real.exp (-vertChordIntensity a b H rs γ lamV ρ) - 1)) := by
  simp [sectorZeroCumulant_def, sectorPGFExponent_def]

/-- At sensing radius $r_{\mathrm{s}} = 0$, the zero cumulant vanishes. -/
@[simp, grind =]
theorem sectorZeroCumulant_zero_radius (a b H γ lamL lamV : ℝ) :
    sectorZeroCumulant a b H γ lamL lamV 0 = 0 := by
  simp [sectorZeroCumulant_eq_integral]

private lemma integral_exp_neg_sub_one_nonpos {g : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hnn : ∀ ρ ∈ Icc 0 L, 0 ≤ g ρ) :
    (∫ ρ in (0 : ℝ)..L, (Real.exp (-g ρ) - 1)) ≤ 0 := by
  have hneg : (fun ρ ↦ Real.exp (-g ρ) - 1) = fun ρ ↦ -(1 - Real.exp (-g ρ)) := by ext ρ; ring
  have hpos : 0 ≤ ∫ ρ in (0 : ℝ)..L, (1 - Real.exp (-g ρ)) :=
    intervalIntegral.integral_nonneg hL fun ρ hρ ↦
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hnn ρ hρ)))
  rw [hneg, intervalIntegral.integral_neg]
  linarith

/-- For $a \ge 0$, $r_{\mathrm{s}} \ge 0$, $\gamma \in (0, \pi)$, $\lambda_\ell \ge 0$, and
$\lambda \ge 0$, `sectorZeroCumulant` is nonpositive. -/
theorem sectorZeroCumulant_nonpos {a : ℝ} (ha : 0 ≤ a) (b H : ℝ) {γ lamL lamV rs : ℝ}
    (hrs : 0 ≤ rs) (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (hlamL : 0 ≤ lamL) (hlamV : 0 ≤ lamV) :
    sectorZeroCumulant a b H γ lamL lamV rs ≤ 0 := by
  have hsin : 0 ≤ Real.sin (γ / 2) :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
  have hh_le := integral_exp_neg_sub_one_nonpos (mul_nonneg hrs hsin) fun ρ hρ ↦
    horizChordIntensity_nonneg ha b H hrs hγ0 hγπ
      (abs_le.mpr ⟨by linarith [hρ.1, hρ.2], hρ.2⟩) hlamV
  have hv_le := integral_exp_neg_sub_one_nonpos hrs fun _ hρ ↦
    vertChordIntensity_nonneg ha b H rs hγ0 hγπ hρ.1 hlamV
  rw [sectorZeroCumulant_eq_integral]
  exact mul_nonpos_of_nonneg_of_nonpos hlamL (by linarith)

/-- Strict negativity of `sectorZeroCumulant` for $a \ge 0$, $r_{\mathrm{s}} > 0$,
$\gamma \in (0, \pi)$, $\lambda_\ell > 0$, and $\lambda > 0$. -/
theorem sectorZeroCumulant_neg {a : ℝ} (ha : 0 ≤ a) (b H : ℝ) {γ lamL lamV rs : ℝ}
    (hrs : 0 < rs) (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (hlamL : 0 < lamL) (hlamV : 0 < lamV) :
    sectorZeroCumulant a b H γ lamL lamV rs < 0 := by
  have hsin : 0 ≤ Real.sin (γ / 2) :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
  have hh_le := integral_exp_neg_sub_one_nonpos (mul_nonneg hrs.le hsin) fun ρ hρ ↦
    horizChordIntensity_nonneg ha b H hrs.le hγ0 hγπ
      (abs_le.mpr ⟨by linarith [hρ.1, hρ.2], hρ.2⟩) hlamV.le
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ :=
    exists_pos_lower_bound_vertChordIntensity ha b H hrs hγ0 hγπ hlamV
  let F : ℝ → ℝ := fun ρ ↦ 1 - Real.exp (-vertChordIntensity a b H rs γ lamV ρ)
  have hF_int : IntervalIntegrable F volume 0 rs := by
    refine intervalIntegrable_of_measurable_bounded hrs.le (by fun_prop) 1 fun ρ hρ ↦ ?_
    have hnn := vertChordIntensity_nonneg ha b H rs hγ0 hγπ hρ.1 hlamV.le
    have hexp_le : Real.exp (-vertChordIntensity a b H rs γ lamV ρ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    rw [abs_of_nonneg (sub_nonneg.mpr hexp_le)]
    linarith [Real.exp_pos (-vertChordIntensity a b H rs γ lamV ρ)]
  have hF_pos : 0 < ∫ ρ in (0 : ℝ)..rs, F ρ := by
    refine integral_pos_of_subinterval_lower_bound (r₁ := rs / 4) (r₂ := rs / 2)
      (c := 1 - Real.exp (-c₀)) (by linarith) (by linarith) (by linarith)
      (by linarith [Real.exp_lt_one_iff.mpr (show -c₀ < 0 by linarith)]) hF_int
      (fun _ hρ ↦ sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (vertChordIntensity_nonneg ha b H rs hγ0 hγπ hρ.1 hlamV.le))))
      fun ρ hρ ↦ ?_
    dsimp [F]
    linarith [Real.exp_le_exp.mpr (neg_le_neg (hc₀_le ρ hρ))]
  have hv_neg : (∫ ρ in (0 : ℝ)..rs,
      (Real.exp (-vertChordIntensity a b H rs γ lamV ρ) - 1)) < 0 := by
    have hneg_eq : (fun ρ ↦ Real.exp (-vertChordIntensity a b H rs γ lamV ρ) - 1) =
        fun ρ ↦ -F ρ := by ext ρ; dsimp [F]; ring
    rw [hneg_eq, intervalIntegral.integral_neg]
    linarith
  rw [sectorZeroCumulant_eq_integral]
  exact mul_neg_of_pos_of_neg hlamL (by linarith)

/-! ### Origin cumulant derivatives $g_\gamma^{(m)}(0, r_{\mathrm{s}})$ and Taylor coefficients -/

/-- Origin derivative expression $g^{(m)}(0, r_{\mathrm{s}})$ of the sector PGF exponent:
$$g^{(m)}(0, r_{\mathrm{s}}) = \lambda_\ell \left[
  2 \int_0^{r_{\mathrm{s}}\sin(\gamma/2)} \Lambda_{\mathrm{h}}(\rho)^m
    e^{-\Lambda_{\mathrm{h}}(\rho)}\,\mathrm{d}\rho +
  \int_0^{r_{\mathrm{s}}} \Lambda_{\mathrm{v}}(\rho)^m
    e^{-\Lambda_{\mathrm{v}}(\rho)}\,\mathrm{d}\rho \right].$$ -/
def sectorDerivZero (a b H γ lamL lamV : ℝ) (m : ℕ) (rs : ℝ) : ℝ :=
  lamL *
    (2 * (∫ ρ in (0 : ℝ)..(rs * Real.sin (γ / 2)),
        horizChordIntensity a b H rs γ lamV ρ ^ m *
          Real.exp (-horizChordIntensity a b H rs γ lamV ρ)) +
      ∫ ρ in (0 : ℝ)..rs,
        vertChordIntensity a b H rs γ lamV ρ ^ m *
          Real.exp (-vertChordIntensity a b H rs γ lamV ρ))

/-- Defining equation for `sectorDerivZero`. -/
theorem sectorDerivZero_def (a b H γ lamL lamV : ℝ) (m : ℕ) (rs : ℝ) :
    sectorDerivZero a b H γ lamL lamV m rs =
      lamL *
        (2 * (∫ ρ in (0 : ℝ)..(rs * Real.sin (γ / 2)),
            horizChordIntensity a b H rs γ lamV ρ ^ m *
              Real.exp (-horizChordIntensity a b H rs γ lamV ρ)) +
          ∫ ρ in (0 : ℝ)..rs,
            vertChordIntensity a b H rs γ lamV ρ ^ m *
              Real.exp (-vertChordIntensity a b H rs γ lamV ρ)) := (rfl)

/-- At $r_{\mathrm{s}} = 0$, `sectorDerivZero` vanishes for every order $m$. -/
@[simp, grind =]
theorem sectorDerivZero_zero_radius (a b H γ lamL lamV : ℝ) (m : ℕ) :
    sectorDerivZero a b H γ lamL lamV m 0 = 0 := by
  simp [sectorDerivZero_def]

/-- Interval integrability of the horizontal-road $m$th cumulant integrand
$\Lambda_{\mathrm{h}}(\rho)^m e^{-\Lambda_{\mathrm{h}}(\rho)}$ on
$[0, r_{\mathrm{s}}\sin(\gamma/2)]$. -/
theorem intervalIntegrable_pow_horizChordIntensity_mul_exp {a : ℝ} (ha : 0 ≤ a) (b H : ℝ)
    {rs γ lamV : ℝ} (hrs : 0 ≤ rs) (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (hlamV : 0 ≤ lamV)
    (m : ℕ) :
    IntervalIntegrable
      (fun ρ ↦ horizChordIntensity a b H rs γ lamV ρ ^ m *
        Real.exp (-horizChordIntensity a b H rs γ lamV ρ))
      volume 0 (rs * Real.sin (γ / 2)) := by
  have hsin : 0 ≤ Real.sin (γ / 2) :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
  exact (pow_mul_exp_neg_integral_bounds (mul_nonneg hrs hsin)
    (measurable_horizChordIntensity a b H rs γ lamV)
    (fun ρ hρ ↦ horizChordIntensity_nonneg ha b H hrs hγ0 hγπ
      (abs_le.mpr ⟨by linarith [hρ.1, hρ.2], hρ.2⟩) hlamV)
    (fun ρ hρ ↦ horizChordIntensity_le ha b H hrs hγ0 hγπ
      (abs_le.mpr ⟨by linarith [hρ.1, hρ.2], hρ.2⟩) hlamV) m).1

/-- Interval integrability of the vertical-road $m$th cumulant integrand
$\Lambda_{\mathrm{v}}(\rho)^m e^{-\Lambda_{\mathrm{v}}(\rho)}$ on $[0, r_{\mathrm{s}}]$. -/
theorem intervalIntegrable_pow_vertChordIntensity_mul_exp {a : ℝ} (ha : 0 ≤ a) (b H : ℝ)
    {rs γ lamV : ℝ} (hrs : 0 ≤ rs) (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (hlamV : 0 ≤ lamV)
    (m : ℕ) :
    IntervalIntegrable
      (fun ρ ↦ vertChordIntensity a b H rs γ lamV ρ ^ m *
        Real.exp (-vertChordIntensity a b H rs γ lamV ρ))
      volume 0 rs :=
  (pow_mul_exp_neg_integral_bounds hrs (measurable_vertChordIntensity a b H rs γ lamV)
    (fun _ hρ ↦ vertChordIntensity_nonneg ha b H rs hγ0 hγπ hρ.1 hlamV)
    (fun _ hρ ↦ vertChordIntensity_le ha b H hrs hγ0 hγπ hρ.1 hlamV) m).1

/-- Nonnegativity of `sectorDerivZero` for nonnegative physical parameters. -/
theorem sectorDerivZero_nonneg {a : ℝ} (ha : 0 ≤ a) (b H : ℝ) {γ lamL lamV rs : ℝ}
    (hrs : 0 ≤ rs) (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (hlamL : 0 ≤ lamL) (hlamV : 0 ≤ lamV)
    (m : ℕ) :
    0 ≤ sectorDerivZero a b H γ lamL lamV m rs := by
  have hsin : 0 ≤ Real.sin (γ / 2) :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
  have hh_nn := (pow_mul_exp_neg_integral_bounds (mul_nonneg hrs hsin)
    (measurable_horizChordIntensity a b H rs γ lamV)
    (fun ρ hρ ↦ horizChordIntensity_nonneg ha b H hrs hγ0 hγπ
      (abs_le.mpr ⟨by linarith [hρ.1, hρ.2], hρ.2⟩) hlamV)
    (fun ρ hρ ↦ horizChordIntensity_le ha b H hrs hγ0 hγπ
      (abs_le.mpr ⟨by linarith [hρ.1, hρ.2], hρ.2⟩) hlamV) m).2.1
  have hv_nn := (pow_mul_exp_neg_integral_bounds hrs
    (measurable_vertChordIntensity a b H rs γ lamV)
    (fun ρ hρ ↦ vertChordIntensity_nonneg ha b H rs hγ0 hγπ hρ.1 hlamV)
    (fun ρ hρ ↦ vertChordIntensity_le ha b H hrs hγ0 hγπ hρ.1 hlamV) m).2.1
  rw [sectorDerivZero_def]
  exact mul_nonneg hlamL (by linarith)

/-- Strict positivity of `sectorDerivZero` for $a \ge 0$, $r_{\mathrm{s}} > 0$,
$\gamma \in (0, \pi)$, $\lambda_\ell > 0$, $\lambda > 0$, and every $m \in \mathbb{N}$. -/
theorem sectorDerivZero_pos {a : ℝ} (ha : 0 ≤ a) (b H : ℝ) {γ lamL lamV rs : ℝ}
    (hrs : 0 < rs) (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (hlamL : 0 < lamL) (hlamV : 0 < lamV)
    (m : ℕ) :
    0 < sectorDerivZero a b H γ lamL lamV m rs := by
  have hsin : 0 ≤ Real.sin (γ / 2) :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
  have hh_nn := (pow_mul_exp_neg_integral_bounds (mul_nonneg hrs.le hsin)
    (measurable_horizChordIntensity a b H rs γ lamV)
    (fun ρ hρ ↦ horizChordIntensity_nonneg ha b H hrs.le hγ0 hγπ
      (abs_le.mpr ⟨by linarith [hρ.1, hρ.2], hρ.2⟩) hlamV.le)
    (fun ρ hρ ↦ horizChordIntensity_le ha b H hrs.le hγ0 hγπ
      (abs_le.mpr ⟨by linarith [hρ.1, hρ.2], hρ.2⟩) hlamV.le) m).2.1
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ :=
    exists_pos_lower_bound_vertChordIntensity ha b H hrs hγ0 hγπ hlamV
  have hv_pos : 0 < ∫ ρ in (0 : ℝ)..rs,
      vertChordIntensity a b H rs γ lamV ρ ^ m *
        Real.exp (-vertChordIntensity a b H rs γ lamV ρ) := by
    refine integral_pos_of_subinterval_lower_bound (r₁ := rs / 4) (r₂ := rs / 2)
      (c := c₀ ^ m * Real.exp (-(2 * lamV * rs)))
      (by linarith) (by linarith) (by linarith) (by positivity)
      (intervalIntegrable_pow_vertChordIntensity_mul_exp ha b H hrs.le hγ0 hγπ hlamV.le m)
      (fun ρ hρ ↦ mul_nonneg
        (pow_nonneg (vertChordIntensity_nonneg ha b H rs hγ0 hγπ hρ.1 hlamV.le) m)
        (Real.exp_nonneg _)) fun ρ hρ ↦ ?_
    have hρ0 : 0 ≤ ρ := by linarith [hρ.1]
    have hle := vertChordIntensity_le ha b H hrs.le hγ0 hγπ hρ0 hlamV.le
    exact mul_le_mul (pow_le_pow_left₀ hc₀_pos.le (hc₀_le ρ hρ) m)
      (Real.exp_le_exp.mpr (neg_le_neg hle)) (Real.exp_nonneg _)
      (pow_nonneg (hc₀_pos.le.trans (hc₀_le ρ hρ)) m)
  rw [sectorDerivZero_def]
  exact mul_pos hlamL (by linarith)

/-- Taylor coefficient $f_m(r_{\mathrm{s}})$ of the sector PGF exponent at the origin:
$f_0(r_{\mathrm{s}}) = g_\gamma(0, r_{\mathrm{s}})$ and
$f_m(r_{\mathrm{s}}) = g_\gamma^{(m)}(0, r_{\mathrm{s}}) / m!$ for $m \ge 1$. -/
def sectorTaylorCoeff (a b H γ lamL lamV : ℝ) (m : ℕ) (rs : ℝ) : ℝ :=
  if m = 0 then sectorZeroCumulant a b H γ lamL lamV rs
  else sectorDerivZero a b H γ lamL lamV m rs / (m ! : ℝ)

/-- Defining equation for `sectorTaylorCoeff`. -/
theorem sectorTaylorCoeff_def (a b H γ lamL lamV : ℝ) (m : ℕ) (rs : ℝ) :
    sectorTaylorCoeff a b H γ lamL lamV m rs =
      if m = 0 then sectorZeroCumulant a b H γ lamL lamV rs
      else sectorDerivZero a b H γ lamL lamV m rs / (m ! : ℝ) := (rfl)

/-- At $m = 0$, `sectorTaylorCoeff` equals `sectorZeroCumulant`. -/
@[simp, grind =]
theorem sectorTaylorCoeff_zero (a b H γ lamL lamV rs : ℝ) :
    sectorTaylorCoeff a b H γ lamL lamV 0 rs =
      sectorZeroCumulant a b H γ lamL lamV rs := by
  simp [sectorTaylorCoeff_def]

/-- For $m + 1$, `sectorTaylorCoeff` equals `sectorDerivZero / (m + 1)!`. -/
@[simp, grind =]
theorem sectorTaylorCoeff_succ (a b H γ lamL lamV : ℝ) (m : ℕ) (rs : ℝ) :
    sectorTaylorCoeff a b H γ lamL lamV (m + 1) rs =
      sectorDerivZero a b H γ lamL lamV (m + 1) rs / ((m + 1)! : ℝ) := by
  simp [sectorTaylorCoeff_def]

/-- At $r_{\mathrm{s}} = 0$, every Taylor coefficient `sectorTaylorCoeff` vanishes. -/
@[simp, grind =]
theorem sectorTaylorCoeff_zero_radius (a b H γ lamL lamV : ℝ) (m : ℕ) :
    sectorTaylorCoeff a b H γ lamL lamV m 0 = 0 := by
  rcases m with _ | m <;> simp

/-- For $m \ge 1$ and nonnegative parameters, `sectorTaylorCoeff` is nonnegative. -/
theorem sectorTaylorCoeff_nonneg_of_pos {a : ℝ} (ha : 0 ≤ a) (b H : ℝ) {γ lamL lamV rs : ℝ}
    (hrs : 0 ≤ rs) (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (hlamL : 0 ≤ lamL) (hlamV : 0 ≤ lamV)
    {m : ℕ} (hm : 0 < m) :
    0 ≤ sectorTaylorCoeff a b H γ lamL lamV m rs := by
  rw [sectorTaylorCoeff_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hm.ne' h))]
  exact div_nonneg (sectorDerivZero_nonneg ha b H hrs hγ0 hγπ hlamL hlamV m)
    (Nat.cast_nonneg _)

/-- For $m \ge 1$ and strictly positive physical parameters, `sectorTaylorCoeff` is strictly
positive. -/
theorem sectorTaylorCoeff_pos_of_pos {a : ℝ} (ha : 0 ≤ a) (b H : ℝ) {γ lamL lamV rs : ℝ}
    (hrs : 0 < rs) (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (hlamL : 0 < lamL) (hlamV : 0 < lamV)
    {m : ℕ} (hm : 0 < m) :
    0 < sectorTaylorCoeff a b H γ lamL lamV m rs := by
  rw [sectorTaylorCoeff_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hm.ne' h))]
  exact div_pos (sectorDerivZero_pos ha b H hrs hγ0 hγπ hlamL hlamV m)
    (Nat.cast_pos.mpr m.factorial_pos)

/-! ### Faà di Bruno sector load PMF $p_k(r_{\mathrm{s}})$ -/

/-- Probability mass function $p_k(r_{\mathrm{s}}) = \mathbb{P}(N(r_{\mathrm{s}}) = k)$ of the
sensing load in a single angular sector:
$$p_k(r_{\mathrm{s}}) = e^{f_0(r_{\mathrm{s}})} \sum_{(n_1, \ldots, n_k) \in \mathrm{N}_k}
  \prod_{i=1}^k \frac{f_i(r_{\mathrm{s}})^{n_i}}{n_i!}.$$ -/
def sectorLoadPMF (a b H γ lamL lamV : ℝ) (k : ℕ) (rs : ℝ) : ℝ :=
  Real.exp (sectorZeroCumulant a b H γ lamL lamV rs) *
    ∑ n ∈ partitionTuples k,
      ∏ i : Fin k,
        sectorTaylorCoeff a b H γ lamL lamV (i.1 + 1) rs ^ n i / ((n i)! : ℝ)

/-- Defining equation for `sectorLoadPMF`. -/
theorem sectorLoadPMF_def (a b H γ lamL lamV : ℝ) (k : ℕ) (rs : ℝ) :
    sectorLoadPMF a b H γ lamL lamV k rs =
      Real.exp (sectorZeroCumulant a b H γ lamL lamV rs) *
        ∑ n ∈ partitionTuples k,
          ∏ i : Fin k,
            sectorTaylorCoeff a b H γ lamL lamV (i.1 + 1) rs ^ n i / ((n i)! : ℝ) := (rfl)

/-- For $k = 0$, the void probability in the sector is $p_0(r_{\mathrm{s}}) =
\exp(f_0(r_{\mathrm{s}}))$. -/
@[simp, grind =]
theorem sectorLoadPMF_zero (a b H γ lamL lamV rs : ℝ) :
    sectorLoadPMF a b H γ lamL lamV 0 rs =
      Real.exp (sectorZeroCumulant a b H γ lamL lamV rs) := by
  have hp0 : partitionTuples 0 = {default} := by
    ext b
    simp [mem_partitionTuples_iff, Subsingleton.elim b default]
  rw [sectorLoadPMF_def, hp0]
  simp

/-- For $k = 1$, $p_1(r_{\mathrm{s}}) = \exp(f_0(r_{\mathrm{s}}))\, f_1(r_{\mathrm{s}})$. -/
theorem sectorLoadPMF_one (a b H γ lamL lamV rs : ℝ) :
    sectorLoadPMF a b H γ lamL lamV 1 rs =
      Real.exp (sectorZeroCumulant a b H γ lamL lamV rs) *
        sectorTaylorCoeff a b H γ lamL lamV 1 rs := by
  have hp1 : partitionTuples 1 = {fun _ : Fin 1 ↦ 1} := by
    ext b
    rw [mem_partitionTuples_one_iff, Finset.mem_singleton]
    exact ⟨fun h ↦ funext fun i ↦ by fin_cases i; exact h, fun h ↦ congrFun h 0⟩
  rw [sectorLoadPMF_def, hp1, Finset.sum_singleton, Fin.prod_univ_one]
  simp

/-- For $k = 2$, $p_2(r_{\mathrm{s}}) = \exp(f_0(r_{\mathrm{s}}))
\left(\frac{1}{2} f_1(r_{\mathrm{s}})^2 + f_2(r_{\mathrm{s}})\right)$. -/
theorem sectorLoadPMF_two (a b H γ lamL lamV rs : ℝ) :
    sectorLoadPMF a b H γ lamL lamV 2 rs =
      Real.exp (sectorZeroCumulant a b H γ lamL lamV rs) *
        (sectorTaylorCoeff a b H γ lamL lamV 1 rs ^ 2 / 2 +
          sectorTaylorCoeff a b H γ lamL lamV 2 rs) := by
  let b₁ : Fin 2 → ℕ := ![2, 0]
  let b₂ : Fin 2 → ℕ := ![0, 1]
  have hne : b₁ ≠ b₂ := fun h ↦ by
    have h0 := congrFun h 0
    simp [b₁, b₂] at h0
  have hp2 : partitionTuples 2 = {b₁, b₂} := by
    ext b
    rw [mem_partitionTuples_two_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
      · left; ext i; fin_cases i <;> simp [b₁, h0, h1]
      · right; ext i; fin_cases i <;> simp [b₂, h0, h1]
    · rintro (rfl | rfl) <;> simp [b₁, b₂]
  rw [sectorLoadPMF_def, hp2, Finset.sum_pair hne, Fin.prod_univ_two, Fin.prod_univ_two]
  simp [b₁, b₂]

/-- At sensing radius $r_{\mathrm{s}} = 0$, the sector load PMF is the point mass $\delta_{k,0}$
at $0$. -/
@[simp]
theorem sectorLoadPMF_zero_radius (a b H γ lamL lamV : ℝ) (k : ℕ) :
    sectorLoadPMF a b H γ lamL lamV k 0 = if k = 0 then 1 else 0 := by
  rcases k with _ | m
  · simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rw [sectorLoadPMF_def]
    suffices hsum :
        (∑ n ∈ partitionTuples (m + 1),
          ∏ i : Fin (m + 1),
            sectorTaylorCoeff a b H γ lamL lamV (i.1 + 1) 0 ^ n i / ((n i)! : ℝ)) = 0 by
      rw [hsum, mul_zero]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [mem_partitionTuples_iff] at hn
    have hex : ∃ i : Fin (m + 1), n i ≠ 0 := by
      by_contra! hall
      have h0 : ∑ i : Fin (m + 1), (i.1 + 1) * n i = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [hall i]
      omega
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [zero_pow hi₀])

/-! ### Entire Taylor expansion of `sectorPGFExponent` and Faà di Bruno differentiation -/

private lemma hasSum_exp_real (x : ℝ) :
    HasSum (fun m : ℕ ↦ x ^ m / (m ! : ℝ)) (Real.exp x) := by
  have h := NormedSpace.expSeries_div_hasSum_exp x
  rwa [← Real.exp_eq_exp_ℝ] at h

private lemma hasSum_integral_chord_taylor {g : ℝ → ℝ} {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hg : Measurable g) (hnn : ∀ ρ ∈ Icc 0 L, 0 ≤ g ρ) (hbnd : ∀ ρ ∈ Icc 0 L, g ρ ≤ M)
    (s : ℝ) :
    HasSum
      (fun m : ℕ ↦
        if m = 0 then ∫ ρ in (0 : ℝ)..L, (Real.exp (-g ρ) - 1)
        else ((∫ ρ in (0 : ℝ)..L, g ρ ^ m * Real.exp (-g ρ)) / (m ! : ℝ)) * s ^ m)
      (∫ ρ in (0 : ℝ)..L, (Real.exp (g ρ * (s - 1)) - 1)) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 L)
  have : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  let F : ℕ → ℝ → ℝ := fun j ρ ↦
    (g ρ ^ (j + 1) * Real.exp (-g ρ)) * (s ^ (j + 1) / ((j + 1)! : ℝ))
  let fTail : ℝ → ℝ := fun ρ ↦ Real.exp (-g ρ) * (Real.exp (g ρ * s) - 1)
  let bound : ℕ → ℝ → ℝ := fun j _ ↦ (M * |s|) ^ (j + 1) / ((j + 1)! : ℝ)
  have hdom : HasSum (fun j : ℕ ↦ ∫ ρ, F j ρ ∂μ) (∫ ρ, fTail ρ ∂μ) := by
    refine MeasureTheory.hasSum_integral_of_dominated_convergence bound ?_ ?_ ?_ ?_ ?_
    · intro j
      exact (by fun_prop : Measurable (F j)).aestronglyMeasurable
    · intro j
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun ρ hρ ↦ ?_
      have hρ_cc : ρ ∈ Icc 0 L := Ioc_subset_Icc_self hρ
      have hg0 := hnn ρ hρ_cc
      have hgM := hbnd ρ hρ_cc
      have hexp1 : Real.exp (-g ρ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mul_nonneg (pow_nonneg hg0 _) (Real.exp_nonneg _)),
        abs_div, abs_pow, Nat.abs_cast]
      calc (g ρ ^ (j + 1) * Real.exp (-g ρ)) * (|s| ^ (j + 1) / ((j + 1)! : ℝ))
          ≤ (M ^ (j + 1) * 1) * (|s| ^ (j + 1) / ((j + 1)! : ℝ)) := by gcongr
        _ = (M * |s|) ^ (j + 1) / ((j + 1)! : ℝ) := by rw [mul_one, mul_pow]; ring
    · exact Filter.Eventually.of_forall fun _ ↦
        (summable_nat_add_iff 1).mpr (hasSum_exp_real (M * |s|)).summable
    · dsimp only [bound]
      exact integrable_const _
    · refine Filter.Eventually.of_forall fun ρ ↦ ?_
      have hexp_shift := (hasSum_nat_add_iff' 1).mpr (hasSum_exp_real (g ρ * s))
      simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
        at hexp_shift
      refine (hexp_shift.mul_left (Real.exp (-g ρ))).congr_fun fun j ↦ ?_
      dsimp only [F]
      rw [mul_pow]
      ring
  have hint_zero : IntervalIntegrable (fun ρ ↦ Real.exp (-g ρ) - 1) volume 0 L := by
    refine intervalIntegrable_of_measurable_bounded hL (by fun_prop) 1 fun ρ hρ ↦ ?_
    have hexp1 : Real.exp (-g ρ) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hnn ρ hρ))
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hexp1)]
    linarith [Real.exp_pos (-g ρ)]
  have hint_tail : IntervalIntegrable fTail volume 0 L := by
    refine intervalIntegrable_of_measurable_bounded hL (by fun_prop)
      (Real.exp (M * |s|) + 1) fun ρ hρ ↦ ?_
    have hg0 := hnn ρ hρ
    have hgM := hbnd ρ hρ
    have hexp1 : Real.exp (-g ρ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hgs : g ρ * s ≤ M * |s| :=
      (mul_le_mul_of_nonneg_left (le_abs_self s) hg0).trans
        (mul_le_mul_of_nonneg_right hgM (abs_nonneg s))
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-g ρ) * |Real.exp (g ρ * s) - 1|
        ≤ 1 * (|Real.exp (g ρ * s)| + |1|) :=
          mul_le_mul hexp1 (abs_sub _ _) (abs_nonneg _) zero_le_one
      _ = Real.exp (g ρ * s) + 1 := by simp [abs_of_pos (Real.exp_pos _)]
      _ ≤ Real.exp (M * |s|) + 1 := by linarith [Real.exp_le_exp.mpr hgs]
  have hsum_eq : (∫ ρ in (0 : ℝ)..L, (Real.exp (-g ρ) - 1)) + (∫ ρ, fTail ρ ∂μ) =
      ∫ ρ in (0 : ℝ)..L, (Real.exp (g ρ * (s - 1)) - 1) := by
    rw [← intervalIntegral.integral_of_le hL, ← intervalIntegral.integral_add hint_zero hint_tail]
    refine intervalIntegral.integral_congr fun ρ _ ↦ ?_
    dsimp [fTail]
    have hexp_mul : Real.exp (-g ρ) * Real.exp (g ρ * s) = Real.exp (g ρ * (s - 1)) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  refine (hasSum_nat_add_iff' 1).mp ?_
  simp only [Finset.sum_range_one, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
  rw [show (∫ ρ in (0 : ℝ)..L, (Real.exp (g ρ * (s - 1)) - 1)) -
      (∫ ρ in (0 : ℝ)..L, (Real.exp (-g ρ) - 1)) = ∫ ρ, fTail ρ ∂μ by linarith [hsum_eq]]
  refine hdom.congr_fun fun j ↦ ?_
  dsimp [F, μ]
  rw [integral_mul_const, ← intervalIntegral.integral_of_le hL]
  ring

/-- **Analytic power-series expansion of `sectorPGFExponent` on $\mathbb{R}$:**
for $a \ge 0$, $r_{\mathrm{s}} \ge 0$, $\gamma \in (0, \pi)$, $\lambda \ge 0$, and every
$s \in \mathbb{R}$,
$$\sum_{m=0}^\infty f_m(r_{\mathrm{s}})\, s^m = g_\gamma(s, r_{\mathrm{s}}).$$ -/
theorem hasSum_sectorTaylorCoeff {a : ℝ} (ha : 0 ≤ a) (b H : ℝ) {γ lamL lamV rs : ℝ}
    (hrs : 0 ≤ rs) (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (hlamV : 0 ≤ lamV) (s : ℝ) :
    HasSum (fun m : ℕ ↦ sectorTaylorCoeff a b H γ lamL lamV m rs * s ^ m)
      (sectorPGFExponent a b H rs γ lamL lamV s) := by
  have hsin : 0 ≤ Real.sin (γ / 2) :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
  have hh := hasSum_integral_chord_taylor (mul_nonneg hrs hsin) (mul_nonneg hlamV hrs)
    (measurable_horizChordIntensity a b H rs γ lamV)
    (fun ρ hρ ↦ horizChordIntensity_nonneg ha b H hrs hγ0 hγπ
      (abs_le.mpr ⟨by linarith [hρ.1, hρ.2], hρ.2⟩) hlamV)
    (fun ρ hρ ↦ horizChordIntensity_le ha b H hrs hγ0 hγπ
      (abs_le.mpr ⟨by linarith [hρ.1, hρ.2], hρ.2⟩) hlamV) s
  have hv := hasSum_integral_chord_taylor hrs (by positivity : 0 ≤ 2 * lamV * rs)
    (measurable_vertChordIntensity a b H rs γ lamV)
    (fun _ hρ ↦ vertChordIntensity_nonneg ha b H rs hγ0 hγπ hρ.1 hlamV)
    (fun _ hρ ↦ vertChordIntensity_le ha b H hrs hγ0 hγπ hρ.1 hlamV) s
  have hcomb := ((hh.mul_left 2).add hv).mul_left lamL
  rw [← sectorPGFExponent_def] at hcomb
  refine hcomb.congr_fun fun m ↦ ?_
  rcases m with _ | m
  · simp [sectorZeroCumulant_eq_integral]
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sectorTaylorCoeff_succ,
      sectorDerivZero_def]
    ring

private lemma abs_sectorTaylorCoeff_le {a : ℝ} (ha : 0 ≤ a) (b H : ℝ) {γ lamL lamV rs : ℝ}
    (hrs : 0 ≤ rs) (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (hlamV : 0 ≤ lamV) (m : ℕ) :
    |sectorTaylorCoeff a b H γ lamL lamV m rs| ≤
      max |sectorZeroCumulant a b H γ lamL lamV rs| (3 * |lamL| * rs) *
        (2 * lamV * rs) ^ m / (m ! : ℝ) := by
  rcases m with _ | m
  · simp only [sectorTaylorCoeff_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      mul_one, le_max_left]
  · rw [sectorTaylorCoeff_succ, abs_div, Nat.abs_cast]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have hsin0 : 0 ≤ Real.sin (γ / 2) :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
    have hLh_le : rs * Real.sin (γ / 2) ≤ rs := mul_le_of_le_one_right hrs (Real.sin_le_one _)
    have hh_bnds := pow_mul_exp_neg_integral_bounds (mul_nonneg hrs hsin0)
      (measurable_horizChordIntensity a b H rs γ lamV)
      (fun ρ hρ ↦ horizChordIntensity_nonneg ha b H hrs hγ0 hγπ
        (abs_le.mpr ⟨by linarith [hρ.1, hρ.2], hρ.2⟩) hlamV)
      (B := 2 * lamV * rs)
      (fun ρ hρ ↦ (horizChordIntensity_le ha b H hrs hγ0 hγπ
        (abs_le.mpr ⟨by linarith [hρ.1, hρ.2], hρ.2⟩) hlamV).trans (by nlinarith)) (m + 1)
    have hv_bnds := pow_mul_exp_neg_integral_bounds hrs
      (measurable_vertChordIntensity a b H rs γ lamV)
      (fun _ hρ ↦ vertChordIntensity_nonneg ha b H rs hγ0 hγπ hρ.1 hlamV)
      (fun _ hρ ↦ vertChordIntensity_le ha b H hrs hγ0 hγπ hρ.1 hlamV) (m + 1)
    have hIh_le : (∫ ρ in (0 : ℝ)..(rs * Real.sin (γ / 2)),
        horizChordIntensity a b H rs γ lamV ρ ^ (m + 1) *
          Real.exp (-horizChordIntensity a b H rs γ lamV ρ)) ≤
          rs * (2 * lamV * rs) ^ (m + 1) :=
      hh_bnds.2.2.trans (mul_le_mul_of_nonneg_right hLh_le (by positivity))
    rw [sectorDerivZero_def, abs_mul]
    set S : ℝ := 2 * (∫ ρ in (0 : ℝ)..(rs * Real.sin (γ / 2)),
        horizChordIntensity a b H rs γ lamV ρ ^ (m + 1) *
          Real.exp (-horizChordIntensity a b H rs γ lamV ρ)) +
      ∫ ρ in (0 : ℝ)..rs,
        vertChordIntensity a b H rs γ lamV ρ ^ (m + 1) *
          Real.exp (-vertChordIntensity a b H rs γ lamV ρ)
    rw [abs_of_nonneg (a := S) (by linarith [hh_bnds.2.1, hv_bnds.2.1])]
    calc |lamL| * S
        ≤ |lamL| * (3 * rs * (2 * lamV * rs) ^ (m + 1)) :=
          mul_le_mul_of_nonneg_left (by linarith [hv_bnds.2.2]) (abs_nonneg lamL)
      _ = (3 * |lamL| * rs) * (2 * lamV * rs) ^ (m + 1) := by ring
      _ ≤ max |sectorZeroCumulant a b H γ lamL lamV rs| (3 * |lamL| * rs) *
            (2 * lamV * rs) ^ (m + 1) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private lemma radius_ofScalars_eq_top_of_factorial_bound {c : ℕ → ℝ} {C M : ℝ}
    (hc : ∀ m : ℕ, |c m| ≤ C * M ^ m / (m ! : ℝ)) :
    (ofScalars ℝ c).radius = ∞ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  refine (ofScalars ℝ c).le_radius_of_summable_norm ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
    (((hasSum_exp_real (M * (r : ℝ))).mul_left C).summable)
  rw [ofScalars_norm, Real.norm_eq_abs]
  calc |c m| * (r : ℝ) ^ m
      ≤ (C * M ^ m / (m ! : ℝ)) * (r : ℝ) ^ m :=
        mul_le_mul_of_nonneg_right (hc m) (pow_nonneg r.coe_nonneg m)
    _ = C * ((M * (r : ℝ)) ^ m / (m ! : ℝ)) := by rw [mul_pow]; ring

private lemma summable_mul_pow_of_factorial_bound {c : ℕ → ℝ} {C M : ℝ}
    (hc : ∀ m : ℕ, |c m| ≤ C * M ^ m / (m ! : ℝ)) (s : ℝ) :
    Summable fun m : ℕ ↦ c m * s ^ m := by
  refine Summable.of_norm_bounded (((hasSum_exp_real (M * |s|)).mul_left C).summable) fun m ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc |c m| * |s| ^ m
      ≤ (C * M ^ m / (m ! : ℝ)) * |s| ^ m :=
        mul_le_mul_of_nonneg_right (hc m) (pow_nonneg (abs_nonneg s) m)
    _ = C * ((M * |s|) ^ m / (m ! : ℝ)) := by rw [mul_pow]; ring

private lemma hasFPowerSeriesOnBall_top_of_factorial_bound {f : ℝ → ℝ} {c : ℕ → ℝ} {C M : ℝ}
    (hc : ∀ m : ℕ, |c m| ≤ C * M ^ m / (m ! : ℝ))
    (hsum : ∀ s : ℝ, HasSum (fun m : ℕ ↦ c m * s ^ m) (f s)) :
    HasFPowerSeriesOnBall f (ofScalars ℝ c) 0 ∞ := by
  refine ⟨?_, ENNReal.zero_lt_top, fun {y} _ ↦ ?_⟩
  · rw [radius_ofScalars_eq_top_of_factorial_bound hc]
  · simpa only [ofScalars_apply_eq, smul_eq_mul, zero_add] using hsum y

private lemma contDiff_tsum_of_factorial_bound {c : ℕ → ℝ} {C M : ℝ}
    (hc : ∀ m : ℕ, |c m| ≤ C * M ^ m / (m ! : ℝ)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ ∑' m : ℕ, c m * s ^ m) := by
  have hfp := hasFPowerSeriesOnBall_top_of_factorial_bound hc fun s ↦
    (summable_mul_pow_of_factorial_bound hc s).hasSum
  have han : AnalyticOnNhd ℝ (fun s : ℝ ↦ ∑' m : ℕ, c m * s ^ m) univ := by
    simpa [Metric.eball_top] using hfp.analyticOnNhd
  exact han.contDiff

/-- `sectorPGFExponent` has formal power series `ofScalars ℝ (sectorTaylorCoeff ...)` on the
entire real line `Metric.eball 0 ∞`. -/
theorem hasFPowerSeriesOnBall_sectorPGFExponent {a : ℝ} (ha : 0 ≤ a) (b H : ℝ)
    {rs γ lamL lamV : ℝ} (hrs : 0 ≤ rs) (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (hlamV : 0 ≤ lamV) :
    HasFPowerSeriesOnBall (sectorPGFExponent a b H rs γ lamL lamV)
      (ofScalars ℝ fun m ↦ sectorTaylorCoeff a b H γ lamL lamV m rs) 0 ∞ :=
  hasFPowerSeriesOnBall_top_of_factorial_bound
    (abs_sectorTaylorCoeff_le ha b H hrs hγ0 hγπ hlamV)
    (hasSum_sectorTaylorCoeff ha b H hrs hγ0 hγπ hlamV)

/-- For $m \ge 1$, the $m$th derivative of `sectorPGFExponent` at $s = 0$ equals
`sectorDerivZero`. -/
theorem iteratedDeriv_sectorPGFExponent_zero {a : ℝ} (ha : 0 ≤ a) (b H : ℝ)
    {rs γ lamL lamV : ℝ} (hrs : 0 ≤ rs) (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (hlamV : 0 ≤ lamV)
    {m : ℕ} (hm : 1 ≤ m) :
    iteratedDeriv m (sectorPGFExponent a b H rs γ lamL lamV) 0 =
      sectorDerivZero a b H γ lamL lamV m rs := by
  have hfp := hasFPowerSeriesOnBall_sectorPGFExponent ha b H hrs hγ0 hγπ
    (lamL := lamL) hlamV
  have htsum := hfp.iteratedDeriv_eq_tsum_descFactorial_mul_pow (y := 0) (by simp) m
  rw [htsum, tsum_eq_single m fun k hk ↦ ?_]
  · have hm0 : m ≠ 0 := by omega
    have hfac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    simp only [Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one, sectorTaylorCoeff_def,
      ite_eq_right_iff.mpr fun h ↦ False.elim (hm0 h)]
    exact mul_div_cancel₀ _ hfac
  · rcases hk.lt_or_gt with hlt | hgt
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
    · simp [zero_pow (Nat.sub_ne_zero_of_lt hgt)]

private def expRem (m : ℕ) (x : ℝ) : ℝ :=
  ∑' j : ℕ, (1 / ((j + (m + 1))! : ℝ)) * x ^ j

private lemma contDiff_expRem (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (expRem m) := by
  refine contDiff_tsum_of_factorial_bound (C := 1) (M := 1) fun j ↦ ?_
  rw [abs_of_nonneg (by positivity), one_pow, mul_one]
  exact one_div_le_one_div_of_le (Nat.cast_pos.mpr j.factorial_pos)
    (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_add_right j (m + 1))))

private lemma exp_sub_sum_Iic_eq (m : ℕ) (x : ℝ) :
    Real.exp x - ∑ n ∈ Finset.Iic m, x ^ n / (n ! : ℝ) = x ^ (m + 1) * expRem m x := by
  have hrange : Finset.Iic m = Finset.range (m + 1) := by ext n; simp
  rw [hrange]
  have hshift := (hasSum_nat_add_iff' (m + 1)).mpr (hasSum_exp_real x)
  rw [← hshift.tsum_eq]
  have hterm (j : ℕ) : x ^ (j + (m + 1)) / ((j + (m + 1))! : ℝ) =
      x ^ (m + 1) * ((1 / ((j + (m + 1))! : ℝ)) * x ^ j) := by
    rw [pow_add]; ring
  simp_rw [hterm]
  rw [tsum_mul_left, expRem]

private lemma contDiff_finset_prod {α : Type*} (S : Finset α) {w : α → ℝ → ℝ}
    (hw : ∀ a ∈ S, ContDiff ℝ (⊤ : ℕ∞) (w a)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ ∏ a ∈ S, w a s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using contDiff_const (c := (1 : ℝ))
  | @insert a T ha ih =>
    simpa [Finset.prod_insert ha] using
      (hw a (Finset.mem_insert_self a T)).mul
        (ih fun b hb ↦ hw b (Finset.mem_insert_of_mem hb))

private lemma exists_smooth_sub_prod {α : Type*} (S : Finset α) {u v : α → ℝ → ℝ} (k : ℕ)
    (hu : ∀ a ∈ S, ContDiff ℝ (⊤ : ℕ∞) (u a))
    (hv : ∀ a ∈ S, ContDiff ℝ (⊤ : ℕ∞) (v a))
    (hsub : ∀ a ∈ S, ∃ h : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) h ∧
      ∀ s : ℝ, u a s - v a s = s ^ (k + 1) * h s) :
    ∃ H : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) H ∧
      ∀ s : ℝ, (∏ a ∈ S, u a s) - (∏ a ∈ S, v a s) = s ^ (k + 1) * H s := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 0, contDiff_const, fun s ↦ by simp⟩
  | @insert a T ha ih =>
    obtain ⟨ha_fn, hha_cd, hha_eq⟩ := hsub a (Finset.mem_insert_self a T)
    obtain ⟨HT, hHT_cd, hHT_eq⟩ := ih
      (fun b hb ↦ hu b (Finset.mem_insert_of_mem hb))
      (fun b hb ↦ hv b (Finset.mem_insert_of_mem hb))
      (fun b hb ↦ hsub b (Finset.mem_insert_of_mem hb))
    have hprod_u := contDiff_finset_prod T fun b hb ↦ hu b (Finset.mem_insert_of_mem hb)
    have hva := hv a (Finset.mem_insert_self a T)
    refine ⟨fun s ↦ ha_fn s * (∏ b ∈ T, u b s) + v a s * HT s,
      (hha_cd.mul hprod_u).add (hva.mul hHT_cd), fun s ↦ ?_⟩
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    calc u a s * (∏ b ∈ T, u b s) - v a s * (∏ b ∈ T, v b s)
        = (u a s - v a s) * (∏ b ∈ T, u b s) +
            v a s * ((∏ b ∈ T, u b s) - (∏ b ∈ T, v b s)) := by ring
      _ = (s ^ (k + 1) * ha_fn s) * (∏ b ∈ T, u b s) + v a s * (s ^ (k + 1) * HT s) := by
          rw [hha_eq s, hHT_eq s]
      _ = s ^ (k + 1) * (ha_fn s * (∏ b ∈ T, u b s) + v a s * HT s) := by ring

private lemma iteratedDeriv_pow_zero_eq (k d : ℕ) :
    iteratedDeriv k (fun s : ℝ ↦ s ^ d) 0 = if d = k then (k ! : ℝ) else 0 := by
  rw [iteratedDeriv_pow]
  split_ifs with hdk
  · subst hdk
    simp [Nat.descFactorial_self]
  · rcases Ne.lt_or_gt hdk with hlt | hgt
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
    · simp [zero_pow (Nat.sub_ne_zero_of_lt hgt)]

/-- Faà di Bruno origin derivative formula for `sectorVehiclePGF`:
for $a \ge 0$, $r_{\mathrm{s}} \ge 0$, $\gamma \in (0, \pi)$, $\lambda \ge 0$, and every
$k \in \mathbb{N}$,
$$\left.\frac{\mathrm{d}^k}{\mathrm{d}s^k} \mathcal{P}_{N(r_{\mathrm{s}})}(s)\right|_{s=0}
  = k!\, p_k(r_{\mathrm{s}}).$$ -/
theorem iteratedDeriv_sectorVehiclePGF_zero {a : ℝ} (ha : 0 ≤ a) (b H : ℝ)
    {rs γ lamL lamV : ℝ} (hrs : 0 ≤ rs) (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (hlamV : 0 ≤ lamV)
    (k : ℕ) :
    iteratedDeriv k (sectorVehiclePGF a b H rs γ lamL lamV) 0 =
      (k ! : ℝ) * sectorLoadPMF a b H γ lamL lamV k rs := by
  let f : ℕ → ℝ := fun m ↦ sectorTaylorCoeff a b H γ lamL lamV m rs
  let C₀ : ℝ := max |sectorZeroCumulant a b H γ lamL lamV rs| (3 * |lamL| * rs)
  let M₀ : ℝ := 2 * lamV * rs
  have hM₀ : 0 ≤ M₀ := by dsimp [M₀]; positivity
  let gRem : ℝ → ℝ := fun s ↦ ∑' j : ℕ, f (j + (k + 1)) * s ^ j
  have hgRem_bnd (j : ℕ) :
      |f (j + (k + 1))| ≤ (C₀ * M₀ ^ (k + 1)) * M₀ ^ j / (j ! : ℝ) := by
    have hb := abs_sectorTaylorCoeff_le ha b H hrs hγ0 hγπ (lamL := lamL) hlamV (j + (k + 1))
    have hC₀ : 0 ≤ C₀ := le_max_of_le_left (abs_nonneg _)
    have hfac : (j ! : ℝ) ≤ ((j + (k + 1))! : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le (Nat.le_add_right j (k + 1)))
    calc |f (j + (k + 1))|
        ≤ C₀ * M₀ ^ (j + (k + 1)) / ((j + (k + 1))! : ℝ) := hb
      _ ≤ C₀ * M₀ ^ (j + (k + 1)) / (j ! : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr j.factorial_pos) hfac
      _ = (C₀ * M₀ ^ (k + 1)) * M₀ ^ j / (j ! : ℝ) := by rw [pow_add]; ring
  have hgRem_cd : ContDiff ℝ (⊤ : ℕ∞) gRem :=
    contDiff_tsum_of_factorial_bound hgRem_bnd
  have hg_split (s : ℝ) :
      sectorPGFExponent a b H rs γ lamL lamV s =
        f 0 + (∑ i : Fin k, f (i.1 + 1) * s ^ (i.1 + 1)) + s ^ (k + 1) * gRem s := by
    have hshift : HasSum (fun j : ℕ ↦ f (j + (k + 1)) * s ^ (j + (k + 1)))
        (sectorPGFExponent a b H rs γ lamL lamV s - ∑ m ∈ Finset.range (k + 1), f m * s ^ m) :=
      (hasSum_nat_add_iff' (k + 1)).mpr
        (hasSum_sectorTaylorCoeff ha b H hrs hγ0 hγπ (lamL := lamL) hlamV s)
    have htail : sectorPGFExponent a b H rs γ lamL lamV s -
        ∑ m ∈ Finset.range (k + 1), f m * s ^ m = s ^ (k + 1) * gRem s := by
      rw [← hshift.tsum_eq]
      have hterm (j : ℕ) : f (j + (k + 1)) * s ^ (j + (k + 1)) =
          s ^ (k + 1) * (f (j + (k + 1)) * s ^ j) := by rw [pow_add]; ring
      simp_rw [hterm]
      rw [tsum_mul_left]
    have hsum_range : ∑ m ∈ Finset.range (k + 1), f m * s ^ m =
        f 0 + ∑ i : Fin k, f (i.1 + 1) * s ^ (i.1 + 1) := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm,
        ← Fin.sum_univ_eq_sum_range (fun m ↦ f (m + 1) * s ^ (m + 1)) k]
    linarith
  let u : Fin k → ℝ → ℝ := fun i s ↦ Real.exp (f (i.1 + 1) * s ^ (i.1 + 1))
  let v : Fin k → ℝ → ℝ := fun i s ↦
    ∑ n ∈ Finset.Iic k, (f (i.1 + 1) ^ n / (n ! : ℝ)) * s ^ ((i.1 + 1) * n)
  have hv_cd : ∀ i ∈ (Finset.univ : Finset (Fin k)), ContDiff ℝ (⊤ : ℕ∞) (v i) :=
    fun i _ ↦ ContDiff.sum fun n _ ↦ contDiff_const.mul (contDiff_id.pow _)
  obtain ⟨Hprod, hHprod_cd, hHprod_eq⟩ := exists_smooth_sub_prod (Finset.univ : Finset (Fin k)) k
    (u := u) (v := v) (fun i _ ↦ by dsimp [u]; fun_prop) hv_cd
    (fun i _ ↦ by
      let hi : ℝ → ℝ := fun s ↦
        f (i.1 + 1) ^ (k + 1) * s ^ (i.1 * (k + 1)) * expRem k (f (i.1 + 1) * s ^ (i.1 + 1))
      have hhi_cd : ContDiff ℝ (⊤ : ℕ∞) hi :=
        (contDiff_const.mul (contDiff_id.pow _)).mul
          ((contDiff_expRem k).comp (contDiff_const.mul (contDiff_id.pow (i.1 + 1))))
      refine ⟨hi, hhi_cd, fun s ↦ ?_⟩
      have hexp_rem := exp_sub_sum_Iic_eq k (f (i.1 + 1) * s ^ (i.1 + 1))
      have hsum_v : (∑ n ∈ Finset.Iic k, (f (i.1 + 1) * s ^ (i.1 + 1)) ^ n / (n ! : ℝ)) =
          v i s := Finset.sum_congr rfl fun n _ ↦ by rw [mul_pow, ← pow_mul]; ring
      rw [hsum_v] at hexp_rem
      dsimp [u, hi]
      rw [hexp_rem, mul_pow, ← pow_mul,
        show (i.1 + 1) * (k + 1) = (k + 1) + i.1 * (k + 1) by ring, pow_add]
      ring)
  have hprod_v_cd : ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ ∏ i : Fin k, v i s) :=
    contDiff_finset_prod Finset.univ hv_cd
  let Pk : ℝ → ℝ := fun s ↦ Real.exp (f 0) * ∏ i : Fin k, v i s
  have hPk_cd : ContDiff ℝ (⊤ : ℕ∞) Pk := contDiff_const.mul hprod_v_cd
  let E0 : ℝ → ℝ := fun s ↦ gRem s * expRem 0 (s ^ (k + 1) * gRem s)
  have hE0_cd : ContDiff ℝ (⊤ : ℕ∞) E0 :=
    hgRem_cd.mul ((contDiff_expRem 0).comp ((contDiff_id.pow (k + 1)).mul hgRem_cd))
  have hE0_eq (s : ℝ) : Real.exp (s ^ (k + 1) * gRem s) - 1 = s ^ (k + 1) * E0 s := by
    have h0 := exp_sub_sum_Iic_eq 0 (s ^ (k + 1) * gRem s)
    have hIic0 : Finset.Iic 0 = {0} := by ext n; simp
    rw [hIic0, Finset.sum_singleton] at h0
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, zero_add, pow_one] at h0
    dsimp [E0]
    linarith
  let Htot : ℝ → ℝ := fun s ↦
    Real.exp (f 0) * (Hprod s * Real.exp (s ^ (k + 1) * gRem s) + (∏ i : Fin k, v i s) * E0 s)
  have hHtot_cd : ContDiff ℝ (⊤ : ℕ∞) Htot :=
    contDiff_const.mul
      ((hHprod_cd.mul (Real.contDiff_exp.comp ((contDiff_id.pow (k + 1)).mul hgRem_cd))).add
        (hprod_v_cd.mul hE0_cd))
  have hF_decomp : sectorVehiclePGF a b H rs γ lamL lamV =
      Pk + fun s ↦ (s - 0) ^ k • (s * Htot s) := by
    ext s
    rw [Pi.add_apply, sectorVehiclePGF_def, hg_split s, Real.exp_add, Real.exp_add, Real.exp_sum]
    change Real.exp (f 0) * (∏ i : Fin k, u i s) * Real.exp (s ^ (k + 1) * gRem s) =
      Pk s + (s - 0) ^ k • (s * Htot s)
    simp only [sub_zero, smul_eq_mul]
    have halg : (∏ i : Fin k, u i s) * Real.exp (s ^ (k + 1) * gRem s) - ∏ i : Fin k, v i s =
        ((∏ i : Fin k, u i s) - (∏ i : Fin k, v i s)) * Real.exp (s ^ (k + 1) * gRem s) +
          (∏ i : Fin k, v i s) * (Real.exp (s ^ (k + 1) * gRem s) - 1) := by ring
    calc Real.exp (f 0) * (∏ i : Fin k, u i s) * Real.exp (s ^ (k + 1) * gRem s)
        = Pk s + Real.exp (f 0) *
            ((∏ i : Fin k, u i s) * Real.exp (s ^ (k + 1) * gRem s) - ∏ i : Fin k, v i s) := by
          dsimp [Pk]; ring
      _ = Pk s + Real.exp (f 0) *
            ((s ^ (k + 1) * Hprod s) * Real.exp (s ^ (k + 1) * gRem s) +
              (∏ i : Fin k, v i s) * (s ^ (k + 1) * E0 s)) := by
          rw [halg, hHprod_eq s, hE0_eq s]
      _ = Pk s + s ^ (k + 1) * Htot s := by dsimp [Htot]; ring
      _ = Pk s + s ^ k * (s * Htot s) := by rw [pow_succ]; ring
  have hrem_cd : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ (s - 0) ^ k • (s * Htot s)) := by
    simp only [sub_zero, smul_eq_mul]
    exact (contDiff_id.pow k).mul (contDiff_id.mul hHtot_cd)
  have hsh_cd : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ s * Htot s) := contDiff_id.mul hHtot_cd
  have hrem_zero : iteratedDeriv k (fun s : ℝ ↦ (s - 0) ^ k • (s * Htot s)) 0 = 0 := by
    rw [TauCeti.iteratedDeriv_pow_sub_smul_self
      ((hsh_cd.of_le (by exact_mod_cast le_top)).contDiffAt)]
    simp
  rw [hF_decomp, iteratedDeriv_add ((hPk_cd.of_le (by exact_mod_cast le_top)).contDiffAt)
    ((hrem_cd.of_le (by exact_mod_cast le_top)).contDiffAt), hrem_zero, add_zero]
  let Bset : Finset (Fin k → ℕ) := Fintype.piFinset fun _ : Fin k ↦ Finset.Iic k
  let coeff : (Fin k → ℕ) → ℝ := fun n ↦ ∏ i : Fin k, (f (i.1 + 1) ^ n i / ((n i)! : ℝ))
  let deg : (Fin k → ℕ) → ℕ := fun n ↦ ∑ i : Fin k, (i.1 + 1) * n i
  have hPk_expand : Pk = fun s ↦ Real.exp (f 0) * ∑ n ∈ Bset, coeff n * s ^ deg n := by
    ext s
    dsimp [Pk, v, Bset]
    rw [Finset.prod_univ_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hPk_expand]
  have hsum_cd : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ ∑ n ∈ Bset, coeff n * s ^ deg n) :=
    ContDiff.sum fun n _ ↦ contDiff_const.mul (contDiff_id.pow _)
  rw [iteratedDeriv_const_mul (Real.exp (f 0))
    ((hsum_cd.of_le (by exact_mod_cast le_top)).contDiffAt)]
  have hsum_fn : (fun s : ℝ ↦ ∑ n ∈ Bset, coeff n * s ^ deg n) =
      ∑ n ∈ Bset, fun s : ℝ ↦ coeff n * s ^ deg n := by ext s; simp
  rw [hsum_fn, iteratedDeriv_sum (f := fun n s ↦ coeff n * s ^ deg n)
    (fun n _ ↦ by fun_prop)]
  have hterm_deriv (n : Fin k → ℕ) :
      iteratedDeriv k (fun s : ℝ ↦ coeff n * s ^ deg n) 0 =
        if deg n = k then (k ! : ℝ) * coeff n else 0 := by
    rw [iteratedDeriv_const_mul (coeff n) (by fun_prop), iteratedDeriv_pow_zero_eq]
    split_ifs <;> ring
  simp_rw [hterm_deriv, ← Finset.sum_filter, ← Finset.mul_sum]
  have hfilter : Bset.filter (fun n ↦ deg n = k) = partitionTuples k :=
    (partitionTuples_def k).symm
  rw [hfilter, sectorLoadPMF_def]
  dsimp [f, coeff]
  rw [sectorTaylorCoeff_zero]
  ring

/-! ### Stochastic sector load PMF on LoS-thinned MPLP-PPP Cox processes & PMF properties -/

/-- Stochastic Cox-process PMF theorem:
on any probability space `(Ω, P)` supporting independent horizontal and vertical MPLP road Poisson
random measures `Φh, Φv` of rate `lamL` and an LoS-thinned MPLP-PPP Cox process `Ψth` with
directing intensity `mplpLosIntensity a b H lamV (Φh ω) (Φv ω)`, for every $k \in \mathbb{N}$:
$$\mathbb{P}\!\left(\lfloor \Psi_{\mathrm{th}}(\mathcal{S}_{\mathrm{cart}}(r_{\mathrm{s}},
  \gamma)) \rfloor_+ = k\right) = p_k(r_{\mathrm{s}}).$$ -/
theorem measureReal_sectorVehicleCount_eq_sectorLoadPMF
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Φh Φv : Ω → Measure ℝ} {Ψth : Ω → Measure (ℝ × ℝ)}
    {a b H rs γ : ℝ} {lamL lamV : ℝ≥0}
    (ha : 0 ≤ a) (hrs : 0 ≤ rs) (hγ0 : 0 < γ) (hγπ : γ < Real.pi)
    (hind : IndepFun Φh Φv P)
    (hΦh : TauCeti.Probability.IsPoissonRandomMeasure P Φh ((lamL : ℝ≥0∞) • volume))
    (hΦv : TauCeti.Probability.IsPoissonRandomMeasure P Φv ((lamL : ℝ≥0∞) • volume))
    (hCox : IsCoxProcess P Ψth fun ω ↦ mplpLosIntensity a b H lamV (Φh ω) (Φv ω))
    (k : ℕ) :
    P.real {ω | ⌊(Ψth ω (cartesianSectorRegion rs γ)).toNNReal⌋₊ = k} =
      sectorLoadPMF a b H γ (lamL : ℝ) (lamV : ℝ) k rs := by
  let N : Ω → ℕ := fun ω ↦ ⌊(Ψth ω (cartesianSectorRegion rs γ)).toNNReal⌋₊
  have hΨ_meas : Measurable Ψth := (isCoxProcess_iff.mp hCox).2.1
  have hK_meas := measurableSet_cartesianSectorRegion rs γ
  have hN_meas : Measurable N := by
    refine Measurable.nat_floor ?_
    exact ENNReal.measurable_toNNReal.comp ((Measure.measurable_coe hK_meas).comp hΨ_meas)
  let ν : Measure ℕ := P.map N
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hN_meas.aemeasurable).mpr inferInstance
  have hpgf_eq : TauCeti.Probability.pgf id ν =ᶠ[𝓝 0]
      sectorVehiclePGF a b H rs γ (lamL : ℝ) (lamV : ℝ) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
      with s hs
    have habs : |s| ≤ 1 := abs_le.mpr ⟨hs.1.le, hs.2.le⟩
    rw [TauCeti.Probability.pgf_map hN_meas.aemeasurable s]
    exact pgf_sectorVehicleCount_eq ha hrs hγ0 hγπ hind hΦh hΦv hCox habs
  have hderiv := hpgf_eq.iteratedDeriv_eq k
  rw [TauCeti.Probability.iteratedDeriv_pgf_zero ν k,
    iteratedDeriv_sectorVehiclePGF_zero ha b H hrs hγ0 hγπ lamV.coe_nonneg k] at hderiv
  have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hν_eq : ν.real {k} = sectorLoadPMF a b H γ (lamL : ℝ) (lamV : ℝ) k rs :=
    mul_left_cancel₀ hfac hderiv
  have hmap_k : ν.real {k} = P.real {ω | N ω = k} := by
    rw [measureReal_def, Measure.map_apply hN_meas (measurableSet_singleton k), ← measureReal_def]
    rfl
  rwa [hmap_k] at hν_eq

/-- Almost-sure finiteness of `mplpLosIntensity` on `cartesianSectorRegion rs γ`. -/
theorem ae_mplpLosIntensity_cartesianSectorRegion_lt_top
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Φh Φv : Ω → Measure ℝ} {a b H rs γ : ℝ} {lamL lamV : ℝ≥0}
    (ha : 0 ≤ a) (hrs : 0 ≤ rs) (hγ0 : 0 < γ) (hγπ : γ < Real.pi)
    (hΦh : TauCeti.Probability.IsPoissonRandomMeasure P Φh ((lamL : ℝ≥0∞) • volume))
    (hΦv : TauCeti.Probability.IsPoissonRandomMeasure P Φv ((lamL : ℝ≥0∞) • volume)) :
    ∀ᵐ ω ∂P, mplpLosIntensity a b H lamV (Φh ω) (Φv ω) (cartesianSectorRegion rs γ) < ∞ := by
  let Lh : ℝ := rs * Real.sin (γ / 2)
  have hh_bnd : ∀ ρ ∈ Icc (-Lh) Lh,
      horizChordIntensity a b H rs γ (lamV : ℝ) ρ ≤ (lamV : ℝ) * rs :=
    fun ρ hρ ↦ horizChordIntensity_le ha b H hrs hγ0 hγπ (abs_le.mpr hρ) lamV.coe_nonneg
  have hv_bnd : ∀ ρ ∈ Icc 0 rs,
      vertChordIntensity a b H rs γ (lamV : ℝ) ρ ≤ 2 * (lamV : ℝ) * rs :=
    fun ρ hρ ↦ vertChordIntensity_le ha b H hrs hγ0 hγπ hρ.1 lamV.coe_nonneg
  filter_upwards [ae_setLIntegral_ofReal_lt_top hΦh hh_bnd,
    ae_setLIntegral_ofReal_lt_top hΦv hv_bnd] with ω h1 h2
  rw [mplpLosIntensity_cartesianSectorRegion ha b H lamV hrs hγ0 hγπ (Φh ω) (Φv ω)]
  exact ENNReal.add_lt_top.mpr ⟨h1, h2⟩

/-- Exact `ℝ≥0∞`-valued count formulation of the sector load PMF identity (`P.real` form):
`P.real {ω | Ψth ω (cartesianSectorRegion rs γ) = k} = sectorLoadPMF ... k rs`. -/
theorem measureReal_sectorVehicleCount_natCast_eq_sectorLoadPMF
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Φh Φv : Ω → Measure ℝ} {Ψth : Ω → Measure (ℝ × ℝ)}
    {a b H rs γ : ℝ} {lamL lamV : ℝ≥0}
    (ha : 0 ≤ a) (hrs : 0 ≤ rs) (hγ0 : 0 < γ) (hγπ : γ < Real.pi)
    (hind : IndepFun Φh Φv P)
    (hΦh : TauCeti.Probability.IsPoissonRandomMeasure P Φh ((lamL : ℝ≥0∞) • volume))
    (hΦv : TauCeti.Probability.IsPoissonRandomMeasure P Φv ((lamL : ℝ≥0∞) • volume))
    (hCox : IsCoxProcess P Ψth fun ω ↦ mplpLosIntensity a b H lamV (Φh ω) (Φv ω))
    (k : ℕ) :
    P.real {ω | Ψth ω (cartesianSectorRegion rs γ) = k} =
      sectorLoadPMF a b H γ (lamL : ℝ) (lamV : ℝ) k rs := by
  have hfin := ae_mplpLosIntensity_cartesianSectorRegion_lt_top
    (b := b) (H := H) (lamV := lamV) ha hrs hγ0 hγπ hΦh hΦv
  have hae_nat := hCox.ae_exists_eq_natCast (measurableSet_cartesianSectorRegion rs γ) hfin
  have hae_eq : ({ω | Ψth ω (cartesianSectorRegion rs γ) = (k : ℝ≥0∞)} : Set Ω) =ᵐ[P]
      {ω | ⌊(Ψth ω (cartesianSectorRegion rs γ)).toNNReal⌋₊ = k} := by
    filter_upwards [hae_nat] with ω ⟨m, hm⟩
    simp [hm]
  rw [measureReal_congr hae_eq]
  exact measureReal_sectorVehicleCount_eq_sectorLoadPMF ha hrs hγ0 hγπ hind hΦh hΦv hCox k

/-- `ℝ≥0∞`-measure form of the sector vehicle count PMF identity for the event
`{ω | Ψth ω (cartesianSectorRegion rs γ) = k}`. -/
theorem measure_sectorVehicleCount_eq_sectorLoadPMF
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Φh Φv : Ω → Measure ℝ} {Ψth : Ω → Measure (ℝ × ℝ)}
    {a b H rs γ : ℝ} {lamL lamV : ℝ≥0}
    (ha : 0 ≤ a) (hrs : 0 ≤ rs) (hγ0 : 0 < γ) (hγπ : γ < Real.pi)
    (hind : IndepFun Φh Φv P)
    (hΦh : TauCeti.Probability.IsPoissonRandomMeasure P Φh ((lamL : ℝ≥0∞) • volume))
    (hΦv : TauCeti.Probability.IsPoissonRandomMeasure P Φv ((lamL : ℝ≥0∞) • volume))
    (hCox : IsCoxProcess P Ψth fun ω ↦ mplpLosIntensity a b H lamV (Φh ω) (Φv ω))
    (k : ℕ) :
    P {ω | Ψth ω (cartesianSectorRegion rs γ) = k} =
      ENNReal.ofReal (sectorLoadPMF a b H γ (lamL : ℝ) (lamV : ℝ) k rs) := by
  rw [← measureReal_sectorVehicleCount_natCast_eq_sectorLoadPMF
      ha hrs hγ0 hγπ hind hΦh hΦv hCox k,
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]

private lemma exists_law_sectorLoadPMF {a : ℝ} (ha : 0 ≤ a) (b H : ℝ) {γ lamL lamV rs : ℝ}
    (hrs : 0 ≤ rs) (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (hlamL : 0 ≤ lamL) (hlamV : 0 ≤ lamV) :
    ∃ ν : Measure ℕ, IsProbabilityMeasure ν ∧
      (∀ k : ℕ, ν.real {k} = sectorLoadPMF a b H γ lamL lamV k rs) ∧
      (∀ s : ℝ, |s| ≤ 1 → TauCeti.Probability.pgf id ν s =
        sectorVehiclePGF a b H rs γ lamL lamV s) := by
  let lamL₀ : ℝ≥0 := Real.toNNReal lamL
  let lamV₀ : ℝ≥0 := Real.toNNReal lamV
  have hL_coe : (lamL₀ : ℝ) = lamL := Real.coe_toNNReal lamL hlamL
  have hV_coe : (lamV₀ : ℝ) = lamV := Real.coe_toNNReal lamV hlamV
  obtain ⟨Ω, _, P, Φh, Φv, _, Ψth, hP, hind, hΦh, hΦv, _, hCox_th, _, hpgf⟩ :=
    exists_sectorVehicleCount_realization lamL₀ lamV₀ ha b H hrs hγ0 hγπ
  let N : Ω → ℕ := fun ω ↦ ⌊(Ψth ω (cartesianSectorRegion rs γ)).toNNReal⌋₊
  have hΨ_meas : Measurable Ψth := (isCoxProcess_iff.mp hCox_th).2.1
  have hK_meas := measurableSet_cartesianSectorRegion rs γ
  have hN_meas : Measurable N := by
    refine Measurable.nat_floor ?_
    exact ENNReal.measurable_toNNReal.comp ((Measure.measurable_coe hK_meas).comp hΨ_meas)
  refine ⟨P.map N, (Measure.isProbabilityMeasure_map_iff hN_meas.aemeasurable).mpr hP, ?_, ?_⟩
  · intro k
    have hpmf := measureReal_sectorVehicleCount_eq_sectorLoadPMF
      ha hrs hγ0 hγπ hind hΦh hΦv hCox_th k
    rw [hL_coe, hV_coe] at hpmf
    rw [measureReal_def, Measure.map_apply hN_meas (measurableSet_singleton k), ← measureReal_def]
    exact hpmf
  · intro s hs
    rw [TauCeti.Probability.pgf_map hN_meas.aemeasurable s]
    dsimp only [N]
    rw [hpgf s hs, hL_coe, hV_coe]

/-- Nonnegativity of `sectorLoadPMF`: $p_k(r_{\mathrm{s}}) \ge 0$. -/
theorem sectorLoadPMF_nonneg {a : ℝ} (ha : 0 ≤ a) (b H : ℝ) {γ lamL lamV rs : ℝ}
    (hrs : 0 ≤ rs) (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (hlamL : 0 ≤ lamL) (hlamV : 0 ≤ lamV)
    (k : ℕ) :
    0 ≤ sectorLoadPMF a b H γ lamL lamV k rs := by
  obtain ⟨ν, _, hpmf, _⟩ := exists_law_sectorLoadPMF ha b H hrs hγ0 hγπ hlamL hlamV
  rw [← hpmf k]
  exact measureReal_nonneg

/-- Upper bound $p_k(r_{\mathrm{s}}) \le 1$ on `sectorLoadPMF`. -/
theorem sectorLoadPMF_le_one {a : ℝ} (ha : 0 ≤ a) (b H : ℝ) {γ lamL lamV rs : ℝ}
    (hrs : 0 ≤ rs) (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (hlamL : 0 ≤ lamL) (hlamV : 0 ≤ lamV)
    (k : ℕ) :
    sectorLoadPMF a b H γ lamL lamV k rs ≤ 1 := by
  obtain ⟨ν, _, hpmf, _⟩ := exists_law_sectorLoadPMF ha b H hrs hγ0 hγπ hlamL hlamV
  rw [← hpmf k]
  exact measureReal_le_one

/-- Normalization of `sectorLoadPMF`: $\sum_{k=0}^\infty p_k(r_{\mathrm{s}}) = 1$. -/
theorem hasSum_sectorLoadPMF {a : ℝ} (ha : 0 ≤ a) (b H : ℝ) {γ lamL lamV rs : ℝ}
    (hrs : 0 ≤ rs) (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (hlamL : 0 ≤ lamL) (hlamV : 0 ≤ lamV) :
    HasSum (fun k : ℕ ↦ sectorLoadPMF a b H γ lamL lamV k rs) 1 := by
  obtain ⟨ν, _, hpmf, hpgf⟩ := exists_law_sectorLoadPMF ha b H hrs hγ0 hγπ hlamL hlamV
  have h1 := TauCeti.Probability.hasSum_pgf ν (by norm_num : |(1 : ℝ)| ≤ 1)
  rw [hpgf 1 (by norm_num), sectorVehiclePGF_one] at h1
  refine h1.congr_fun fun k ↦ ?_
  rw [hpmf k, one_pow, mul_one]

/-- Power-series recovery of `sectorVehiclePGF` from `sectorLoadPMF` on $[-1, 1]$:
$\sum_{k=0}^\infty p_k(r_{\mathrm{s}})\, s^k = \mathcal{P}_{N(r_{\mathrm{s}})}(s)$. -/
theorem hasSum_sectorLoadPMF_mul_pow {a : ℝ} (ha : 0 ≤ a) (b H : ℝ) {γ lamL lamV rs s : ℝ}
    (hrs : 0 ≤ rs) (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (hlamL : 0 ≤ lamL) (hlamV : 0 ≤ lamV)
    (hs : |s| ≤ 1) :
    HasSum (fun k : ℕ ↦ sectorLoadPMF a b H γ lamL lamV k rs * s ^ k)
      (sectorVehiclePGF a b H rs γ lamL lamV s) := by
  obtain ⟨ν, _, hpmf, hpgf⟩ := exists_law_sectorLoadPMF ha b H hrs hγ0 hγπ hlamL hlamV
  have h := TauCeti.Probability.hasSum_pgf ν hs
  rw [hpgf s hs] at h
  exact h.congr_fun fun k ↦ by rw [hpmf k]

/-- Strict positivity $p_k(r_{\mathrm{s}}) > 0$ for every $k \in \mathbb{N}$ when
$r_{\mathrm{s}} > 0$, $\lambda_\ell > 0$, and $\lambda > 0$. -/
theorem sectorLoadPMF_pos {a : ℝ} (ha : 0 ≤ a) (b H : ℝ) {γ lamL lamV rs : ℝ}
    (hrs : 0 < rs) (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (hlamL : 0 < lamL) (hlamV : 0 < lamV)
    (k : ℕ) :
    0 < sectorLoadPMF a b H γ lamL lamV k rs := by
  rcases k with _ | m
  · rw [sectorLoadPMF_zero]
    exact Real.exp_pos _
  · rw [sectorLoadPMF_def]
    refine mul_pos (Real.exp_pos _) ?_
    let b₀ : Fin (m + 1) → ℕ := fun i ↦ if i = 0 then m + 1 else 0
    have hb₀_mem : b₀ ∈ partitionTuples (m + 1) := by
      rw [mem_partitionTuples_iff, Finset.sum_eq_single (0 : Fin (m + 1))]
      · simp [b₀]
      · intro i _ hi
        simp [b₀, hi]
      · intro h0
        exact False.elim (h0 (Finset.mem_univ 0))
    have hb₀_pos :
        0 < ∏ i : Fin (m + 1),
          sectorTaylorCoeff a b H γ lamL lamV (i.1 + 1) rs ^ b₀ i / ((b₀ i)! : ℝ) := by
      refine Finset.prod_pos fun i _ ↦ ?_
      have hpos := sectorTaylorCoeff_pos_of_pos ha b H hrs hγ0 hγπ hlamL hlamV
        (Nat.succ_pos i.1)
      exact div_pos (pow_pos hpos _) (Nat.cast_pos.mpr (b₀ i).factorial_pos)
    have hterm_nn : ∀ n ∈ partitionTuples (m + 1),
        0 ≤ ∏ i : Fin (m + 1),
          sectorTaylorCoeff a b H γ lamL lamV (i.1 + 1) rs ^ n i / ((n i)! : ℝ) := by
      intro n _
      refine Finset.prod_nonneg fun i _ ↦ ?_
      have hnn := sectorTaylorCoeff_nonneg_of_pos ha b H hrs.le hγ0 hγπ hlamL.le hlamV.le
        (Nat.succ_pos i.1)
      exact div_nonneg (pow_nonneg hnn _) (Nat.cast_nonneg _)
    exact hb₀_pos.trans_le (Finset.single_le_sum hterm_nn hb₀_mem)

/-- Strict upper bound $p_0(r_{\mathrm{s}}) < 1$ on the sector void probability when
$r_{\mathrm{s}} > 0$, $\lambda_\ell > 0$, and $\lambda > 0$. -/
theorem sectorLoadPMF_zero_lt_one {a : ℝ} (ha : 0 ≤ a) (b H : ℝ) {γ lamL lamV rs : ℝ}
    (hrs : 0 < rs) (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (hlamL : 0 < lamL) (hlamV : 0 < lamV) :
    sectorLoadPMF a b H γ lamL lamV 0 rs < 1 := by
  rw [sectorLoadPMF_zero, Real.exp_lt_one_iff]
  exact sectorZeroCumulant_neg ha b H hrs hγ0 hγπ hlamL hlamV

end Papers.arxiv_2606_28940
