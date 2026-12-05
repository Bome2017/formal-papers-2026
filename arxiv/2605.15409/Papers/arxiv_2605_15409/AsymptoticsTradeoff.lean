module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvie Bronsard, Charles S. Peskin, "A
   Model of a Buoyancy-Driven Heat Exchanger, with Implications for Optimal Design",
   arXiv:2605.15409, https://arxiv.org/abs/2605.15409. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2605_15409.Asymptotics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Flux Existence, Monotonicity, and Optimal Tradeoff Analysis

Formalization of the closed-form logarithmic mass-flux equation, unconditional existence and
uniqueness of the leading-order mass flux $\Phi^{(0)}(T_{\mathrm{int}}', \sigma_0)$, strict
monotonicity and continuity, limiting behavior as $\sigma_0 \to \infty$, the general minimax
crossing theorem, unique optimal conductivity $\sigma_*$, and rigorous bounds for the realistic
and stress-test dry-air benchmarks (`arXiv:2605.15409`, Sections 5 and 6).

## Main declarations

- **Closed form & flux**: `asympFluxRHS_zero`, `asympFluxRHS_eq_log`, `existsUnique_asympFlux`,
  `asympPhi0`, `asympRelFlux`, `asympEfficiency`.
- **Tradeoff & benchmarks**: `asympPhi0_strictAntiOn`, `asympPhi0_continuousOn`,
  `tendsto_asympPhi0_atTop`, `asympRelFlux_strictAntiOn`, `asympRelFlux_continuousOn`,
  `tendsto_asympRelFlux_atTop`, `asympEfficiency_strictMonoOn`, `asympEfficiency_continuousOn`,
  `tendsto_asympEfficiency_atTop`, `minimax_at_crossing`, `existsUnique_minimax_crossing`,
  `existsUnique_asympOptimalConductivity`, `asympOptimalConductivity_realistic_mem_Ioo`,
  `realistic_asympOptimalConductivity_bounds`, `stressTest_asympOptimalConductivity`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.15409`): Section 5
(`\label{section5}`, lines 769–856) and Section 6 (lines 867–873), proved under standard Lean
axioms.

## Formalization Notes

None in the closed-form asymptotic flux and optimal tradeoff analysis formalized here.
-/

@[expose] public section

namespace Papers.arxiv_2605_15409

open MeasureTheory Set Filter
open scoped Topology

/-! ### 1. Closed-Form Integration, Unconditional Existence and Uniqueness of $\Phi^{(0)}$ -/

section FluxExistenceUniqueness

private lemma asympTemp_inv_cont {TInt' σ0 Φ0 : ℝ} (hT : 1 < TInt') (hσ : 0 ≤ σ0) (hΦ : 0 < Φ0) :
    ContinuousOn (fun z ↦ 1 / asympTemp1 TInt' σ0 Φ0 z) (Icc 0 1) ∧
      ContinuousOn (fun z ↦ 1 / asympTemp2 TInt' σ0 Φ0 z) (Icc 0 1) :=
  ⟨continuousOn_const.div (asympTemp1_continuous TInt' σ0 Φ0).continuousOn fun (_ : ℝ)
      (hz : _ ∈ Icc 0 1) ↦ (asympTemp1_pos hT hσ hΦ hz.2).ne',
    continuousOn_const.div (asympTemp2_continuous TInt' σ0 Φ0).continuousOn fun (_ : ℝ)
      (hz : _ ∈ Icc 0 1) ↦ (asympTemp2_pos hT hσ hΦ hz.2).ne'⟩

/-- Zero-conductivity value of `asympFluxRHS`. -/
theorem asympFluxRHS_zero {TInt' : ℝ} (_hT : TInt' ≠ 0) (Φ0 : ℝ) :
    asympFluxRHS TInt' 0 Φ0 = 1 - 1 / TInt' := by
  rw [asympFluxRHS_apply, show (fun z ↦ 1 / asympTemp2 TInt' 0 Φ0 z -
      1 / asympTemp1 TInt' 0 Φ0 z) = fun _ ↦ 1 - 1 / TInt' by
    ext z; simp [asympTemp1_apply, asympTemp2_apply],
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]

private lemma integral_one_div_sub_mul {a b : ℝ} (ha : 0 < a) (hba : 0 < b - a) :
    ∫ z in (0 : ℝ)..1, 1 / (b - a * z) = -(1 / a) * Real.log ((b - a) / b) := by
  have hpos : ∀ z ∈ Icc (0 : ℝ) 1, 0 < b - a * z := fun z hz ↦ by nlinarith [hz.1, hz.2]
  have hderiv : ∀ z ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x ↦ -(1 / a) * Real.log (b - a * x))
      (1 / (b - a * z)) z := fun z hz ↦ by
    rw [uIcc_of_le zero_le_one] at hz; have hne := (hpos z hz).ne'
    refine ((((hasDerivAt_const z b).sub ((hasDerivAt_id z).const_mul a)).log hne).const_mul
      (-(1 / a))).congr_deriv (by dsimp; field_simp [ha.ne', hne]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((continuousOn_const.div
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
    fun z hz ↦ (hpos z hz).ne').intervalIntegrable_of_Icc zero_le_one),
    mul_one, mul_zero, sub_zero, ← mul_sub, ← Real.log_div hba.ne' (by linarith)]

/-- Closed-form logarithmic formula for `asympFluxRHS`. -/
theorem asympFluxRHS_eq_log {TInt' σ0 Φ0 : ℝ} (hT : 1 < TInt') (hσ : 0 < σ0) (hΦ : 0 < Φ0) :
    asympFluxRHS TInt' σ0 Φ0 =
      ((7 / 2 : ℝ) * (Φ0 / σ0) / asympTempDiff TInt' σ0 Φ0) *
        Real.log ((1 + (2 / 7 : ℝ) * (σ0 / Φ0) * asympTempDiff TInt' σ0 Φ0) *
          (1 - (2 / 7 : ℝ) * (σ0 / Φ0) * asympTempDiff TInt' σ0 Φ0 / TInt')) := by
  let a : ℝ := (2 / 7 : ℝ) * (σ0 / Φ0) * asympTempDiff TInt' σ0 Φ0
  have hTD := asympTempDiff_pos hT hσ.le hΦ; have ha_pos : 0 < a := by dsimp [a]; positivity
  have ha_lt : a < TInt' - 1 := by
    have hden : 0 < 1 + (2 / 7 : ℝ) * σ0 / Φ0 := by positivity
    calc a = (TInt' - 1) * (((2 / 7 : ℝ) * σ0 / Φ0) / (1 + (2 / 7 : ℝ) * σ0 / Φ0)) := by
            rw [show a = (2 / 7 : ℝ) * (σ0 / Φ0) * asympTempDiff TInt' σ0 Φ0 from rfl,
              asympTempDiff_apply]; ring
      _ < (TInt' - 1) * 1 :=
        mul_lt_mul_of_pos_left ((div_lt_one hden).mpr (by linarith)) (by linarith)
      _ = TInt' - 1 := mul_one _
  have hI2 : ∫ z in (0 : ℝ)..1, 1 / asympTemp2 TInt' σ0 Φ0 z = (1 / a) * Real.log (1 + a) := by
    have hc : ∫ z in (0 : ℝ)..1, 1 / asympTemp2 TInt' σ0 Φ0 z =
        ∫ z in (0 : ℝ)..1, 1 / ((1 + a) - a * z) :=
      intervalIntegral.integral_congr fun z _ ↦ by rw [asympTemp2_apply]; dsimp [a]; ring_nf
    rw [hc, integral_one_div_sub_mul ha_pos (by ring_nf; norm_num),
      show (1 + a - a) / (1 + a) = (1 + a)⁻¹ by ring, Real.log_inv]; ring
  have hI1 : ∫ z in (0 : ℝ)..1, 1 / asympTemp1 TInt' σ0 Φ0 z =
      -(1 / a) * Real.log (1 - a / TInt') := by
    have hc : ∫ z in (0 : ℝ)..1, 1 / asympTemp1 TInt' σ0 Φ0 z =
        ∫ z in (0 : ℝ)..1, 1 / (TInt' - a * z) :=
      intervalIntegral.integral_congr fun z _ ↦ by rw [asympTemp1_apply]; dsimp [a]; ring_nf
    rw [hc, integral_one_div_sub_mul ha_pos (by linarith),
      show (TInt' - a) / TInt' = 1 - a / TInt' by field_simp [(by linarith : TInt' ≠ 0)]]
  obtain ⟨hc1, hc2⟩ := asympTemp_inv_cont hT hσ.le hΦ
  rw [asympFluxRHS_apply, intervalIntegral.integral_sub (hc2.intervalIntegrable_of_Icc zero_le_one)
      (hc1.intervalIntegrable_of_Icc zero_le_one), hI2, hI1]
  have h1a : 1 / a = (7 / 2 : ℝ) * (Φ0 / σ0) / asympTempDiff TInt' σ0 Φ0 := by
    dsimp [a]; field_simp [hσ.ne', hΦ.ne', hTD.ne']
  rw [show (1 / a) * Real.log (1 + a) - -(1 / a) * Real.log (1 - a / TInt') =
      (1 / a) * (Real.log (1 + a) + Real.log (1 - a / TInt')) by ring,
    ← Real.log_mul (by linarith)
      (sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))).ne', h1a]

private noncomputable def asympPsi (TInt' t : ℝ) : ℝ :=
  Real.log (1 + t) + Real.log (TInt' - t) - Real.log TInt'

private lemma asympPsi_hasDerivAt {TInt' x : ℝ} (hx1 : -1 < x) (hx2 : x < TInt') :
    HasDerivAt (asympPsi TInt') (1 / (1 + x) - 1 / (TInt' - x)) x := by
  have h1 : HasDerivAt (fun t ↦ Real.log (1 + t)) (1 / (1 + x)) x := by
    simpa [one_div] using ((hasDerivAt_id x).const_add (1 : ℝ)).log (by simp; linarith)
  have h2 : HasDerivAt (fun t ↦ Real.log (TInt' - t)) (-(1 / (TInt' - x))) x := by
    simpa [neg_div, one_div] using ((hasDerivAt_const x TInt').sub (hasDerivAt_id x)).log
      (by simp; linarith)
  exact ((h1.add h2).sub (hasDerivAt_const x (Real.log TInt'))).congr_deriv (by ring)

private lemma asympPsi_div_strictAntiOn {TInt' : ℝ} (hT : 1 < TInt') :
    StrictAntiOn (fun t ↦ asympPsi TInt' t / t) (Ioc 0 (TInt' - 1)) := by
  have hconc : StrictConcaveOn ℝ (Icc 0 (TInt' - 1)) (asympPsi TInt') := by
    refine strictConcaveOn_of_deriv2_neg (convex_Icc 0 (TInt' - 1))
      (((continuousOn_const.add continuousOn_id).log
        (fun x hx ↦ by simp only [Pi.add_apply, id_eq]; linarith [hx.1])).add
          ((continuousOn_const.sub continuousOn_id).log
            (fun x hx ↦ by simp only [Pi.sub_apply, id_eq]; linarith [hx.2])) |>.sub
            continuousOn_const) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hev : deriv (asympPsi TInt') =ᶠ[𝓝 x] fun y ↦ (1 + y)⁻¹ - (TInt' - y)⁻¹ :=
      Filter.eventually_of_mem (Ioo_mem_nhds (a := -1) (b := TInt') (by linarith [hx.1])
        (by linarith [hx.2])) fun y hy ↦ by
          simpa [one_div] using (asympPsi_hasDerivAt hy.1 hy.2).deriv
    have hd1 := (((hasDerivAt_id x).const_add (1 : ℝ)).inv (by simp; linarith [hx.1])).congr_deriv
      (by simp [neg_div, one_div] : _ = -((1 + x) ^ 2)⁻¹)
    have hd2 := (((hasDerivAt_const x TInt').sub (hasDerivAt_id x)).inv
      (by simp; linarith [hx.2])).congr_deriv (by simp [one_div] : _ = ((TInt' - x) ^ 2)⁻¹)
    change deriv (deriv (asympPsi TInt')) x < 0
    rw [((hd1.sub hd2).congr_of_eventuallyEq (hev.trans (Eventually.of_forall fun _ ↦ by
      dsimp [Pi.sub_apply, Pi.inv_apply]))).deriv]
    have hp1 : 0 < ((1 + x) ^ 2)⁻¹ := inv_pos.mpr (pow_pos (by linarith [hx.1]) 2)
    have hp2 : 0 < ((TInt' - x) ^ 2)⁻¹ := inv_pos.mpr (pow_pos (by linarith [hx.2]) 2)
    linarith
  intro t₁ ht₁ t₂ ht₂ hlt; let a : ℝ := 1 - t₁ / t₂; let b : ℝ := t₁ / t₂
  have ha : 0 < a := by dsimp [a]; rw [sub_pos, div_lt_one ht₂.1]; exact hlt
  have hineq := hconc.2 ⟨le_rfl, by linarith⟩ ⟨ht₂.1.le, ht₂.2⟩ ht₂.1.ne ha (div_pos ht₁.1 ht₂.1)
    (by dsimp [a, b]; ring)
  rw [show a • (0 : ℝ) + b • t₂ = t₁ by
    simp only [smul_eq_mul, mul_zero, zero_add]; dsimp [b]; field_simp [ht₂.1.ne'],
    show asympPsi TInt' 0 = 0 by dsimp [asympPsi]; simp] at hineq
  have hmul : asympPsi TInt' t₂ * t₁ < asympPsi TInt' t₁ * t₂ := by
    have := mul_lt_mul_of_pos_right hineq ht₂.1
    have hbeq : b * asympPsi TInt' t₂ * t₂ = asympPsi TInt' t₂ * t₁ := by
      dsimp [b]; field_simp [ht₂.1.ne']
    simp only [smul_eq_mul, mul_zero, zero_add] at this; linarith
  exact (div_lt_div_iff₀ ht₂.1 ht₁.1).mpr (by linarith)

private lemma asympFluxRHS_div_phi_eq_psi {TInt' σ0 Φ0 : ℝ}
    (hT : 1 < TInt') (hσ : 0 < σ0) (hΦ : 0 < Φ0) :
    let c := (2 / 7 : ℝ) * σ0; let t := (TInt' - 1) * Φ0 / (Φ0 + c)
    asympFluxRHS TInt' σ0 Φ0 / Φ0 = asympPsi TInt' t / (c * t) := by
  dsimp only; let c : ℝ := (2 / 7 : ℝ) * σ0; let t : ℝ := (TInt' - 1) * Φ0 / (Φ0 + c)
  have hc : 0 < c := by dsimp [c]; positivity
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have hTD_eq : asympTempDiff TInt' σ0 Φ0 = t := by
    rw [asympTempDiff_apply]; dsimp only [t, c]
    field_simp [hΦ.ne', (by linarith : Φ0 + 2 / 7 * σ0 ≠ 0)]
  let a : ℝ := (2 / 7 : ℝ) * (σ0 / Φ0) * asympTempDiff TInt' σ0 Φ0
  have ha_eq : a = (TInt' - 1) - t := by
    dsimp only [a]; rw [hTD_eq]; dsimp only [t, c]
    field_simp [hΦ.ne', (by linarith : Φ0 + 2 / 7 * σ0 ≠ 0)]; ring
  have h1a : 1 + a = TInt' - t := by rw [ha_eq]; ring
  have hTa : TInt' - a = 1 + t := by rw [ha_eq]; ring
  have hT_pos : 0 < TInt' := by linarith
  have h1a_pos : 0 < 1 + a := by
    rw [h1a]; dsimp [t]; rw [sub_pos, div_lt_iff₀ (by linarith)]; nlinarith
  have hTa_pos : 0 < TInt' - a := by rw [hTa]; linarith
  have hdiv_pos : 0 < 1 - a / TInt' := by
    rw [show 1 - a / TInt' = (TInt' - a) / TInt' by field_simp [hT_pos.ne']]
    exact div_pos hTa_pos hT_pos
  have hlog_eq : Real.log ((1 + a) * (1 - a / TInt')) = asympPsi TInt' t := by
    rw [Real.log_mul h1a_pos.ne' hdiv_pos.ne',
      show 1 - a / TInt' = (TInt' - a) / TInt' by field_simp [hT_pos.ne'],
      Real.log_div hTa_pos.ne' hT_pos.ne', h1a, hTa, asympPsi]; ring
  rw [asympFluxRHS_eq_log hT hσ hΦ]
  change ((7 / 2 : ℝ) * (Φ0 / σ0) / asympTempDiff TInt' σ0 Φ0) *
      Real.log ((1 + a) * (1 - a / TInt')) / Φ0 = asympPsi TInt' t / (c * t)
  rw [hlog_eq, hTD_eq]; dsimp only [c]; field_simp [hσ.ne', hΦ.ne', ht_pos.ne']

/-- Pointwise strict decrease of `asympFluxRHS` in conductivity `σ0 ≥ 0` at fixed `Φ0 > 0`. -/
theorem asympFluxRHS_strictAntiOn_sigma {TInt' Φ0 : ℝ} (hT : 1 < TInt') (hΦ : 0 < Φ0) :
    StrictAntiOn (fun σ0 ↦ asympFluxRHS TInt' σ0 Φ0) (Ici 0) := by
  intro σ₁ (hσ₁ : 0 ≤ σ₁) σ₂ (hσ₂ : 0 ≤ σ₂) hlt
  let r : ℝ → ℝ := fun σ ↦ ((2 / 7 : ℝ) * σ / Φ0) / (1 + (2 / 7 : ℝ) * σ / Φ0)
  have hr_lt : r σ₁ < r σ₂ := by
    dsimp [r]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hq : (2 / 7 : ℝ) * σ₁ / Φ0 < (2 / 7 : ℝ) * σ₂ / Φ0 :=
      div_lt_div_of_pos_right (by linarith) hΦ
    nlinarith
  have hT2 : ∀ σ ≥ 0, ∀ z : ℝ, asympTemp2 TInt' σ Φ0 z = 1 + r σ * (TInt' - 1) * (1 - z) :=
    fun σ hσ z ↦ by
      have hden : 1 + (2 / 7 : ℝ) * σ / Φ0 ≠ 0 := by positivity
      rw [asympTemp2_apply, asympTempDiff_apply]; dsimp [r]; field_simp [hden, hΦ.ne']; ring
  have hT1 : ∀ σ ≥ 0, ∀ z : ℝ, asympTemp1 TInt' σ Φ0 z = TInt' - r σ * (TInt' - 1) * z :=
    fun σ hσ z ↦ by
      have hden : 1 + (2 / 7 : ℝ) * σ / Φ0 ≠ 0 := by positivity
      rw [asympTemp1_apply, asympTempDiff_apply]; dsimp [r]; field_simp [hden, hΦ.ne']; ring
  have hT1p : 0 < TInt' - 1 := sub_pos.mpr hT
  obtain ⟨hc1₂, hc2₂⟩ := asympTemp_inv_cont hT hσ₂ hΦ
  obtain ⟨hc1₁, hc2₁⟩ := asympTemp_inv_cont hT hσ₁ hΦ
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (hc2₂.sub hc1₂) (hc2₁.sub hc1₁)
    (fun z hz ↦ sub_le_sub (div_le_div_of_nonneg_left zero_le_one (asympTemp2_pos hT hσ₁ hΦ hz.2)
        (by rw [hT2 σ₁ hσ₁ z, hT2 σ₂ hσ₂ z]; linarith [mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hr_lt.le hT1p.le) (sub_nonneg.mpr hz.2)]))
      (div_le_div_of_nonneg_left zero_le_one (asympTemp1_pos hT hσ₂ hΦ hz.2)
        (by rw [hT1 σ₁ hσ₁ z, hT1 σ₂ hσ₂ z]; linarith [mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hr_lt.le hT1p.le) hz.1.le])))
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, sub_lt_sub
      (one_div_lt_one_div_of_lt (asympTemp2_pos hT hσ₁ hΦ (by norm_num))
        (by rw [hT2 σ₁ hσ₁, hT2 σ₂ hσ₂]; nlinarith))
      (one_div_lt_one_div_of_lt (asympTemp1_pos hT hσ₂ hΦ (by norm_num))
        (by rw [hT1 σ₁ hσ₁, hT1 σ₂ hσ₂]; nlinarith))⟩

/-- Continuity of `σ0 ↦ asympFluxRHS TInt' σ0 Φ0` on `Ici 0`. -/
theorem asympFluxRHS_continuousOn_sigma {TInt' Φ0 : ℝ} (hT : 1 < TInt') (hΦ : 0 < Φ0) :
    ContinuousOn (fun σ0 ↦ asympFluxRHS TInt' σ0 Φ0) (Ici 0) := by
  intro σ₀ (hσ₀ : 0 ≤ σ₀)
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (2 : ℝ))
    ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 ≤ σ); rw [uIoc_of_le zero_le_one]
    obtain ⟨hc1, hc2⟩ := asympTemp_inv_cont hT hσ hΦ
    exact ((hc2.sub hc1).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 ≤ σ)
    refine Eventually.of_forall fun z hz ↦ ?_; rw [uIoc_of_le zero_le_one] at hz
    have h2 := one_le_asympTemp2 hT hσ hΦ hz.2
    have h1 := h2.trans (asympTemp2_lt_asympTemp1 hT hσ hΦ z).le
    have hp2 := asympTemp2_pos hT hσ hΦ hz.2; have hp1 := asympTemp1_pos hT hσ hΦ hz.2
    rw [Real.norm_eq_abs]
    calc |1 / asympTemp2 TInt' σ Φ0 z - 1 / asympTemp1 TInt' σ Φ0 z|
        ≤ 1 / asympTemp2 TInt' σ Φ0 z + 1 / asympTemp1 TInt' σ Φ0 z := by
          refine (abs_sub _ _).trans_eq ?_
          rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
      _ ≤ 2 := by linarith [div_le_one_of_le₀ h2 hp2.le, div_le_one_of_le₀ h1 hp1.le]
  · refine Eventually.of_forall fun z hz ↦ ?_; rw [uIoc_of_le zero_le_one] at hz
    have hTD_c : ContinuousWithinAt (fun σ ↦ asympTempDiff TInt' σ Φ0) (Ici 0) σ₀ :=
      continuousWithinAt_const.div (continuousWithinAt_const.add
        ((continuousWithinAt_const.mul continuousWithinAt_id).div_const Φ0)) (by positivity)
    have hc : ContinuousWithinAt (fun _ : ℝ ↦ -(2 / 7 : ℝ)) (Ici 0) σ₀ := continuousWithinAt_const
    exact (continuousWithinAt_const.div ((((hc.mul (continuousWithinAt_id.div_const Φ0)).mul
        hTD_c).mul_const (z - 1)).add continuousWithinAt_const)
        (asympTemp2_pos hT hσ₀ hΦ hz.2).ne').sub
      (continuousWithinAt_const.div ((((hc.mul (continuousWithinAt_id.div_const Φ0)).mul
        hTD_c).mul_const z).add continuousWithinAt_const) (asympTemp1_pos hT hσ₀ hΦ hz.2).ne')

private lemma asympFluxRatio_strictAntiOn {TInt' σ0 : ℝ} (hT : 1 < TInt') (hσ : 0 ≤ σ0) :
    StrictAntiOn (fun Φ0 ↦ asympFluxRHS TInt' σ0 Φ0 / Φ0) (Ioi 0) := by
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · intro Φ₁ hΦ₁ Φ₂ hΦ₂ hlt; dsimp only
    rw [asympFluxRHS_zero (by linarith), asympFluxRHS_zero (by linarith)]
    exact div_lt_div_of_pos_left (by rw [sub_pos, div_lt_one (by linarith)]; exact hT) hΦ₁ hlt
  · intro Φ₁ hΦ₁ Φ₂ hΦ₂ hlt; dsimp only
    rw [asympFluxRHS_div_phi_eq_psi hT hσ_pos hΦ₁, asympFluxRHS_div_phi_eq_psi hT hσ_pos hΦ₂]
    let c : ℝ := (2 / 7 : ℝ) * σ0; let t : ℝ → ℝ := fun Φ ↦ (TInt' - 1) * Φ / (Φ + c)
    have hc : 0 < c := by dsimp [c]; positivity
    have hT1 : 0 < TInt' - 1 := sub_pos.mpr hT
    have ht_bd : ∀ Φ > 0, t Φ ∈ Ioc 0 (TInt' - 1) := fun Φ hΦ ↦
      ⟨by dsimp [t]; positivity, by dsimp [t]; rw [div_le_iff₀ (by linarith)]; nlinarith⟩
    have ht_lt : t Φ₁ < t Φ₂ := by
      dsimp [t]; rw [div_lt_div_iff₀ (by linarith [hΦ₁.out]) (by linarith [hΦ₂.out])]
      nlinarith [mul_pos hT1 hc]
    have hanti := asympPsi_div_strictAntiOn hT (ht_bd Φ₁ hΦ₁) (ht_bd Φ₂ hΦ₂) ht_lt
    change asympPsi TInt' (t Φ₂) / (c * t Φ₂) < asympPsi TInt' (t Φ₁) / (c * t Φ₁)
    simpa only [div_div, mul_comm c] using div_lt_div_of_pos_right hanti hc

private lemma asympFluxRatio_continuousOn {TInt' σ0 : ℝ} (hT : 1 < TInt') (hσ : 0 ≤ σ0) :
    ContinuousOn (fun Φ0 ↦ asympFluxRHS TInt' σ0 Φ0 / Φ0) (Ioi 0) := by
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · exact ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ 1 - 1 / TInt') (Ioi 0)).div
      continuousOn_id (fun _ hΦ ↦ ne_of_gt hΦ)).congr (fun Φ _ ↦ by
        simp only [Pi.div_apply, id_eq]; rw [asympFluxRHS_zero (by linarith)])
  · intro Φ (hΦ : 0 < Φ)
    have hev : (fun Φ0 ↦ asympFluxRHS TInt' σ0 Φ0 / Φ0) =ᶠ[𝓝[Ioi 0] Φ] fun Φ0 ↦
        asympPsi TInt' ((TInt' - 1) * Φ0 / (Φ0 + (2 / 7 : ℝ) * σ0)) /
          ((2 / 7 : ℝ) * σ0 * ((TInt' - 1) * Φ0 / (Φ0 + (2 / 7 : ℝ) * σ0))) :=
      Filter.eventually_of_mem self_mem_nhdsWithin fun Φ0 hΦ0 ↦
        asympFluxRHS_div_phi_eq_psi hT hσ_pos hΦ0
    refine ContinuousWithinAt.congr_of_eventuallyEq ?_ hev
      (asympFluxRHS_div_phi_eq_psi hT hσ_pos hΦ)
    let c : ℝ := (2 / 7 : ℝ) * σ0; have hc : 0 < c := by dsimp [c]; positivity
    have ht_c : ContinuousWithinAt (fun Φ0 ↦ (TInt' - 1) * Φ0 / (Φ0 + c)) (Ioi 0) Φ :=
      (continuousWithinAt_const.mul continuousWithinAt_id).div
        (continuousWithinAt_id.add continuousWithinAt_const) (by linarith)
    have ht_pos : 0 < (TInt' - 1) * Φ / (Φ + c) := by positivity
    have ht_lt : (TInt' - 1) * Φ / (Φ + c) < TInt' - 1 := by
      rw [div_lt_iff₀ (by linarith)]; nlinarith
    have hpsi_c : ContinuousAt (asympPsi TInt') ((TInt' - 1) * Φ / (Φ + c)) :=
      (((continuousAt_const.add continuousAt_id).log (by simp; linarith)).add
        ((continuousAt_const.sub continuousAt_id).log (by simp; linarith))).sub continuousAt_const
    exact (hpsi_c.comp_continuousWithinAt (f := fun Φ0 ↦ (TInt' - 1) * Φ0 / (Φ0 + c)) ht_c).div
      (ht_c.const_mul c) (by positivity)

private lemma asympFluxLHS_sub_ratio_strictMonoOn {TInt' σ0 : ℝ} (hT : 1 < TInt') (hσ : 0 ≤ σ0) :
    StrictMonoOn (fun Φ0 ↦ asympFluxLHS TInt' Φ0 / Φ0 - asympFluxRHS TInt' σ0 Φ0 / Φ0)
      (Ioi 0) := fun Φ₁ hΦ₁ Φ₂ hΦ₂ hlt ↦ by
  have h1 : asympFluxLHS TInt' Φ₁ / Φ₁ < asympFluxLHS TInt' Φ₂ / Φ₂ := by
    rw [asympFluxLHS_apply, asympFluxLHS_apply,
      show Φ₁ ^ 2 * ((TInt' + 1) / 2) / Φ₁ = Φ₁ * ((TInt' + 1) / 2) by field_simp [hΦ₁.out.ne'],
      show Φ₂ ^ 2 * ((TInt' + 1) / 2) / Φ₂ = Φ₂ * ((TInt' + 1) / 2) by field_simp [hΦ₂.out.ne']]
    exact mul_lt_mul_of_pos_right hlt (by linarith)
  exact sub_lt_sub h1 (asympFluxRatio_strictAntiOn hT hσ hΦ₁ hΦ₂ hlt)

/-- Unconditional existence and uniqueness of a positive leading-order mass flux $\Phi^{(0)}$. -/
theorem existsUnique_asympFlux {TInt' σ0 : ℝ} (hT : 1 < TInt') (hσ : 0 ≤ σ0) :
    ∃! Φ0 : ℝ, 0 < Φ0 ∧ asympFluxLHS TInt' Φ0 = asympFluxRHS TInt' σ0 Φ0 := by
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · refine ⟨Real.sqrt (2 * (TInt' - 1) / (TInt' * (TInt' + 1))), ⟨Real.sqrt_pos.mpr (by positivity),
      ?_⟩, fun Φ ⟨hΦ, heq⟩ ↦ ?_⟩
    · rw [asympFluxLHS_apply, asympFluxRHS_zero (by linarith), Real.sq_sqrt (by positivity)]
      field_simp [(by linarith : TInt' ≠ 0), (by linarith : TInt' + 1 ≠ 0)]
    · rw [asympFluxLHS_apply, asympFluxRHS_zero (by linarith)] at heq
      have hsq : Φ ^ 2 = 2 * (TInt' - 1) / (TInt' * (TInt' + 1)) := by
        field_simp [(by linarith : TInt' ≠ 0), (by linarith : TInt' + 1 ≠ 0)] at heq ⊢; linarith
      rw [← hsq, Real.sqrt_sq hΦ.le]
  · let G : ℝ → ℝ := fun Φ0 ↦ asympFluxLHS TInt' Φ0 / Φ0 - asympFluxRHS TInt' σ0 Φ0 / Φ0
    have hG_mono := asympFluxLHS_sub_ratio_strictMonoOn hT hσ
    have hG_cont : ContinuousOn G (Ioi 0) :=
      ((continuousOn_id.pow 2 |>.mul continuousOn_const).div continuousOn_id
        (fun _ hx ↦ ne_of_gt hx)).sub (asympFluxRatio_continuousOn hT hσ)
    let c : ℝ := (2 / 7 : ℝ) * σ0; have hc : 0 < c := by dsimp [c]; positivity
    have hid : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have ht_zero : Tendsto (fun Φ0 ↦ (TInt' - 1) * Φ0 / (Φ0 + c)) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]; refine ⟨by
        have hc0 : Tendsto (fun Φ0 ↦ (TInt' - 1) * Φ0 / (Φ0 + c)) (𝓝[>] 0)
            (𝓝 ((TInt' - 1) * 0 / (0 + c))) :=
          (tendsto_const_nhds.mul hid).div (hid.add tendsto_const_nhds) (by positivity)
        simpa using hc0, Filter.eventually_of_mem self_mem_nhdsWithin fun Φ0 (hΦ0 : 0 < Φ0) ↦
          div_pos (mul_pos (by linarith) hΦ0) (by linarith)⟩
    have hpsi_slope : Tendsto (fun t ↦ asympPsi TInt' t / t) (𝓝[>] 0) (𝓝 (1 - 1 / TInt')) := by
      have hd : Tendsto (slope (asympPsi TInt') 0) (𝓝[>] 0)
          (𝓝 (1 / (1 + (0 : ℝ)) - 1 / (TInt' - 0))) :=
        (hasDerivWithinAt_iff_tendsto_slope.mp
          ((asympPsi_hasDerivAt (TInt' := TInt') (x := (0 : ℝ)) (by norm_num)
            (by linarith)).hasDerivWithinAt (s := Ioi 0))).mono_left
            (nhdsWithin_mono 0 fun x (hx : x ∈ Ioi (0 : ℝ)) ↦ ⟨hx, hx.ne'⟩)
      simp only [add_zero, sub_zero, div_one] at hd
      refine hd.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun t _ ↦ by
        simp [slope_def_field, show asympPsi TInt' 0 = 0 by dsimp [asympPsi]; simp])
    have hratio_zero : Tendsto (fun Φ0 ↦ asympFluxRHS TInt' σ0 Φ0 / Φ0) (𝓝[>] 0)
        (𝓝 ((1 - 1 / TInt') / c)) := by
      refine ((hpsi_slope.comp ht_zero).div_const c).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with Φ0 (hΦ0 : 0 < Φ0)
      rw [asympFluxRHS_div_phi_eq_psi hT hσ_pos hΦ0, Function.comp_apply, div_div, mul_comm _ c]
    have hLHS_zero : Tendsto (fun Φ0 ↦ asympFluxLHS TInt' Φ0 / Φ0) (𝓝[>] 0) (𝓝 0) := by
      have ht : Tendsto (fun Φ0 ↦ Φ0 * ((TInt' + 1) / 2)) (𝓝[>] 0) (𝓝 (0 * ((TInt' + 1) / 2))) :=
        hid.mul_const _
      rw [zero_mul] at ht; refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with Φ0 (hΦ0 : 0 < Φ0)
      rw [asympFluxLHS_apply]; field_simp [hΦ0.ne']
    have hL_pos : 0 < (1 - 1 / TInt') / c :=
      div_pos (by rw [sub_pos, div_lt_one (by linarith)]; exact hT) hc
    obtain ⟨Φ_lo, hΦ_lo_pos, hG_lo⟩ : ∃ Φ_lo : ℝ, 0 < Φ_lo ∧ G Φ_lo < 0 := by
      have hev : ∀ᶠ Φ0 in 𝓝[>] 0, 0 < Φ0 ∧ G Φ0 < 0 := by
        filter_upwards [self_mem_nhdsWithin, (hLHS_zero.sub hratio_zero).eventually
          (gt_mem_nhds (by linarith : 0 - (1 - 1 / TInt') / c < 0))] with Φ0 h1 h2
        exact ⟨h1, by dsimp [G]; exact h2⟩
      exact hev.exists
    have ht_atTop : Tendsto (fun Φ0 ↦ (TInt' - 1) * Φ0 / (Φ0 + c)) atTop (𝓝 (TInt' - 1)) := by
      have hinv : Tendsto (fun Φ0 ↦ (TInt' - 1) / (1 + c / Φ0)) atTop
          (𝓝 ((TInt' - 1) / (1 + 0))) :=
        tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id))
          (by norm_num)
      rw [add_zero, div_one] at hinv; refine hinv.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with Φ0 hΦ0
      field_simp [hΦ0.ne', (by linarith : Φ0 + c ≠ 0)]
    have hpsi_end : ContinuousAt (asympPsi TInt') (TInt' - 1) :=
      (((continuousAt_const.add continuousAt_id).log (by simp; linarith)).add
        ((continuousAt_const.sub continuousAt_id).log (by simp))).sub continuousAt_const
    have hratio_atTop : Tendsto (fun Φ0 ↦ asympFluxRHS TInt' σ0 Φ0 / Φ0) atTop (𝓝 0) := by
      have hdiv := (hpsi_end.tendsto.comp ht_atTop).div ((tendsto_const_nhds (x := c)).mul ht_atTop)
        (mul_ne_zero hc.ne' (sub_pos.mpr hT).ne')
      rw [show asympPsi TInt' (TInt' - 1) = 0 by dsimp [asympPsi]; ring_nf; simp, zero_div] at hdiv
      refine hdiv.congr' ?_; filter_upwards [eventually_gt_atTop 0] with Φ0 hΦ0
      exact (asympFluxRHS_div_phi_eq_psi hT hσ_pos hΦ0).symm
    have hLHS_atTop : Tendsto (fun Φ0 ↦ asympFluxLHS TInt' Φ0 / Φ0) atTop atTop := by
      refine (tendsto_id.atTop_mul_const (by linarith : 0 < (TInt' + 1) / 2)).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with Φ0 hΦ0
      rw [asympFluxLHS_apply]; simp only [id_eq]; field_simp [hΦ0.ne']
    obtain ⟨Φ_hi, hΦ_hi_gt, hG_hi⟩ : ∃ Φ_hi : ℝ, Φ_lo < Φ_hi ∧ 0 < G Φ_hi :=
      ((eventually_gt_atTop Φ_lo).and
        ((hLHS_atTop.atTop_add hratio_atTop.neg).eventually_gt_atTop 0)).exists
    obtain ⟨Φ0, hΦ0_mem, hG_eq⟩ := intermediate_value_Icc hΦ_hi_gt.le
      (hG_cont.mono (fun _ hx ↦ hΦ_lo_pos.trans_le hx.1)) ⟨hG_lo.le, hG_hi.le⟩
    have hΦ0_pos : 0 < Φ0 := hΦ_lo_pos.trans_le hΦ0_mem.1
    refine ⟨Φ0, ⟨hΦ0_pos, ?_⟩, fun Φ' ⟨hΦ'_pos, heq'⟩ ↦ ?_⟩
    · have h0 : asympFluxLHS TInt' Φ0 / Φ0 = asympFluxRHS TInt' σ0 Φ0 / Φ0 := by
        change asympFluxLHS TInt' Φ0 / Φ0 - asympFluxRHS TInt' σ0 Φ0 / Φ0 = 0 at hG_eq; linarith
      exact (div_left_inj₀ hΦ0_pos.ne').mp h0
    · have hG' : G Φ' = 0 := by
        change asympFluxLHS TInt' Φ' / Φ' - asympFluxRHS TInt' σ0 Φ' / Φ' = 0; rw [heq', sub_self]
      exact hG_mono.injOn hΦ'_pos hΦ0_pos (hG'.trans hG_eq.symm)

/-- Unique positive leading-order mass flux $\Phi^{(0)}(T_{\mathrm{int}}', \sigma_0)$. -/
noncomputable def asympPhi0 (TInt' σ0 : ℝ) : ℝ :=
  if h : 1 < TInt' ∧ 0 ≤ σ0 then Classical.choose (existsUnique_asympFlux h.1 h.2).exists else 0
lemma asympPhi0_def (TInt' σ0 : ℝ) : asympPhi0 TInt' σ0 = if h : 1 < TInt' ∧ 0 ≤ σ0 then
    Classical.choose (existsUnique_asympFlux h.1 h.2).exists else 0 := rfl
lemma asympPhi0_pos {TInt' σ0 : ℝ} (hT : 1 < TInt') (hσ : 0 ≤ σ0) : 0 < asympPhi0 TInt' σ0 := by
  rw [asympPhi0_def]; simp only [hT, hσ, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_asympFlux hT hσ).exists).1
lemma asympPhi0_eq_flux {TInt' σ0 : ℝ} (hT : 1 < TInt') (hσ : 0 ≤ σ0) :
    asympFluxLHS TInt' (asympPhi0 TInt' σ0) = asympFluxRHS TInt' σ0 (asympPhi0 TInt' σ0) := by
  rw [asympPhi0_def]; simp only [hT, hσ, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_asympFlux hT hσ).exists).2
lemma asympPhi0_eq_of_flux {TInt' σ0 Φ0 : ℝ} (hT : 1 < TInt') (hσ : 0 ≤ σ0) (hΦ : 0 < Φ0)
    (heq : asympFluxLHS TInt' Φ0 = asympFluxRHS TInt' σ0 Φ0) : asympPhi0 TInt' σ0 = Φ0 :=
  (existsUnique_asympFlux hT hσ).unique ⟨asympPhi0_pos hT hσ, asympPhi0_eq_flux hT hσ⟩ ⟨hΦ, heq⟩
lemma asympPhi0_zero {TInt' : ℝ} (hT : 1 < TInt') :
    asympPhi0 TInt' 0 = Real.sqrt (2 * (TInt' - 1) / (TInt' * (TInt' + 1))) := by
  refine asympPhi0_eq_of_flux hT le_rfl (Real.sqrt_pos.mpr (by positivity)) ?_
  rw [asympFluxLHS_apply, asympFluxRHS_zero (by linarith), Real.sq_sqrt (by positivity)]
  field_simp [(by linarith : TInt' ≠ 0), (by linarith : TInt' + 1 ≠ 0)]

/-- Leading-order normalized fresh-air flux $\Phi_{\mathrm{rel}}^{(0)}$. -/
noncomputable def asympRelFlux (TInt' σ0 : ℝ) : ℝ := asympPhi0 TInt' σ0 / asympPhi0 TInt' 0
lemma asympRelFlux_def (TInt' σ0 : ℝ) :
    asympRelFlux TInt' σ0 = asympPhi0 TInt' σ0 / asympPhi0 TInt' 0 := rfl
@[simp, grind =] lemma asympRelFlux_apply (TInt' σ0 : ℝ) :
    asympRelFlux TInt' σ0 = asympPhi0 TInt' σ0 / asympPhi0 TInt' 0 := rfl
lemma asympRelFlux_pos {TInt' σ0 : ℝ} (hT : 1 < TInt') (hσ : 0 ≤ σ0) :
    0 < asympRelFlux TInt' σ0 := div_pos (asympPhi0_pos hT hσ) (asympPhi0_pos hT le_rfl)
lemma asympRelFlux_zero {TInt' : ℝ} (hT : 1 < TInt') : asympRelFlux TInt' 0 = 1 := by
  rw [asympRelFlux_apply, div_self (asympPhi0_pos hT le_rfl).ne']

/-- Leading-order asymptotic heat exchanger efficiency $E^{(0)}(T_{\mathrm{int}}', \sigma_0)$. -/
noncomputable def asympEfficiency (TInt' σ0 : ℝ) : ℝ :=
  ((2 / 7 : ℝ) * σ0 / asympPhi0 TInt' σ0) / (1 + (2 / 7 : ℝ) * σ0 / asympPhi0 TInt' σ0)
lemma asympEfficiency_def (TInt' σ0 : ℝ) : asympEfficiency TInt' σ0 =
    ((2 / 7 : ℝ) * σ0 / asympPhi0 TInt' σ0) / (1 + (2 / 7 : ℝ) * σ0 / asympPhi0 TInt' σ0) := rfl
@[simp, grind =] lemma asympEfficiency_apply (TInt' σ0 : ℝ) : asympEfficiency TInt' σ0 =
    ((2 / 7 : ℝ) * σ0 / asympPhi0 TInt' σ0) / (1 + (2 / 7 : ℝ) * σ0 / asympPhi0 TInt' σ0) := rfl
lemma asympEfficiency_eq_ratio (TInt' σ0 : ℝ) :
    asympEfficiency TInt' σ0 = asympEfficiencyRatio σ0 (asympPhi0 TInt' σ0) := rfl
lemma asympEfficiency_zero (TInt' : ℝ) : asympEfficiency TInt' 0 = 0 := by simp
lemma asympEfficiency_nonneg {TInt' σ0 : ℝ} (hT : 1 < TInt') (hσ : 0 ≤ σ0) :
    0 ≤ asympEfficiency TInt' σ0 := by
  rw [asympEfficiency_apply]; have := asympPhi0_pos hT hσ; positivity
lemma asympEfficiency_lt_one {TInt' σ0 : ℝ} (hT : 1 < TInt') (hσ : 0 ≤ σ0) :
    asympEfficiency TInt' σ0 < 1 := by
  rw [asympEfficiency_apply]; have := asympPhi0_pos hT hσ; rw [div_lt_one (by positivity)]; linarith
lemma asympEfficiency_mem_Ioo {TInt' σ0 : ℝ} (hT : 1 < TInt') (hσ : 0 < σ0) :
    asympEfficiency TInt' σ0 ∈ Ioo 0 1 :=
  ⟨by rw [asympEfficiency_apply]; have := asympPhi0_pos hT hσ.le; positivity,
    asympEfficiency_lt_one hT hσ.le⟩

end FluxExistenceUniqueness

/-! ### 2. Monotonicity, Asymptotic Limits, Optimal Tradeoff Minimax, and Benchmark Bounds -/

section TradeoffAndBenchmarks

/-- Strict decrease of $\Phi^{(0)}(T_{\mathrm{int}}', \sigma_0)$ in $\sigma_0 \ge 0$. -/
theorem asympPhi0_strictAntiOn {TInt' : ℝ} (hT : 1 < TInt') :
    StrictAntiOn (asympPhi0 TInt') (Ici 0) := by
  intro σ₁ hσ₁ σ₂ hσ₂ hlt
  have hΦ₁ := asympPhi0_pos hT hσ₁; have hΦ₂ := asympPhi0_pos hT hσ₂
  have hRHS : asympFluxRHS TInt' σ₂ (asympPhi0 TInt' σ₁) <
      asympFluxRHS TInt' σ₁ (asympPhi0 TInt' σ₁) :=
    asympFluxRHS_strictAntiOn_sigma hT hΦ₁ hσ₁ hσ₂ hlt
  rw [← asympPhi0_eq_flux hT hσ₁] at hRHS
  have hG_pos : 0 < asympFluxLHS TInt' (asympPhi0 TInt' σ₁) / asympPhi0 TInt' σ₁ -
      asympFluxRHS TInt' σ₂ (asympPhi0 TInt' σ₁) / asympPhi0 TInt' σ₁ := by
    rw [← sub_div]; exact div_pos (sub_pos.mpr hRHS) hΦ₁
  have hG_zero : asympFluxLHS TInt' (asympPhi0 TInt' σ₂) / asympPhi0 TInt' σ₂ -
      asympFluxRHS TInt' σ₂ (asympPhi0 TInt' σ₂) / asympPhi0 TInt' σ₂ = 0 := by
    rw [asympPhi0_eq_flux hT hσ₂, sub_self]
  by_contra! hle; rcases eq_or_lt_of_le hle with heq | hlt'
  · rw [← heq] at hG_zero; linarith
  · linarith [asympFluxLHS_sub_ratio_strictMonoOn hT hσ₂ hΦ₁ hΦ₂ hlt']

/-- Continuity of $\Phi^{(0)}(T_{\mathrm{int}}', \sigma_0)$ on $[0, \infty)$. -/
theorem asympPhi0_continuousOn {TInt' : ℝ} (hT : 1 < TInt') :
    ContinuousOn (asympPhi0 TInt') (Ici 0) := by
  intro σ₀ hσ₀; rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε hε
  let Φ₀ := asympPhi0 TInt' σ₀; have hΦ₀ := asympPhi0_pos hT hσ₀
  let δ := min (ε / 2) (Φ₀ / 2); have hδ : 0 < δ := lt_min (half_pos hε) (half_pos hΦ₀)
  let Φm := Φ₀ - δ; let Φp := Φ₀ + δ
  have hΦm_pos : 0 < Φm := by dsimp [Φm, δ]; linarith [min_le_right (ε / 2) (Φ₀ / 2)]
  have hΦp_pos : 0 < Φp := by dsimp [Φp]; linarith
  have hG0 : asympFluxLHS TInt' Φ₀ / Φ₀ - asympFluxRHS TInt' σ₀ Φ₀ / Φ₀ = 0 := by
    rw [show Φ₀ = asympPhi0 TInt' σ₀ from rfl, asympPhi0_eq_flux hT hσ₀, sub_self]
  have hGm : asympFluxLHS TInt' Φm < asympFluxRHS TInt' σ₀ Φm := by
    have hlt := asympFluxLHS_sub_ratio_strictMonoOn hT hσ₀ hΦm_pos hΦ₀ (by dsimp [Φm]; linarith)
    change asympFluxLHS TInt' Φm / Φm - asympFluxRHS TInt' σ₀ Φm / Φm <
      asympFluxLHS TInt' Φ₀ / Φ₀ - asympFluxRHS TInt' σ₀ Φ₀ / Φ₀ at hlt
    rw [hG0, ← sub_div, div_neg_iff] at hlt; rcases hlt with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  have hGp : asympFluxRHS TInt' σ₀ Φp < asympFluxLHS TInt' Φp := by
    have hlt := asympFluxLHS_sub_ratio_strictMonoOn hT hσ₀ hΦ₀ hΦp_pos (by dsimp [Φp]; linarith)
    change asympFluxLHS TInt' Φ₀ / Φ₀ - asympFluxRHS TInt' σ₀ Φ₀ / Φ₀ <
      asympFluxLHS TInt' Φp / Φp - asympFluxRHS TInt' σ₀ Φp / Φp at hlt
    rw [hG0, ← sub_div, div_pos_iff] at hlt; rcases hlt with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  filter_upwards [self_mem_nhdsWithin,
    ((asympFluxRHS_continuousOn_sigma hT hΦm_pos) σ₀ hσ₀).tendsto.eventually (lt_mem_nhds hGm),
    ((asympFluxRHS_continuousOn_sigma hT hΦp_pos) σ₀ hσ₀).tendsto.eventually (gt_mem_nhds hGp)] with
    σ (hσ : 0 ≤ σ) hm hp
  have hΦσ := asympPhi0_pos hT hσ
  have hGσ : asympFluxLHS TInt' (asympPhi0 TInt' σ) / asympPhi0 TInt' σ -
      asympFluxRHS TInt' σ (asympPhi0 TInt' σ) / asympPhi0 TInt' σ = 0 := by
    rw [asympPhi0_eq_flux hT hσ, sub_self]
  have hlo : Φm < asympPhi0 TInt' σ := by
    by_contra! hle
    have hle' := (asympFluxLHS_sub_ratio_strictMonoOn hT hσ).monotoneOn hΦσ hΦm_pos hle
    change asympFluxLHS TInt' (asympPhi0 TInt' σ) / asympPhi0 TInt' σ - _ ≤ _ at hle'
    rw [hGσ, ← sub_div, div_nonneg_iff] at hle'; rcases hle' with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  have hhi : asympPhi0 TInt' σ < Φp := by
    by_contra! hle
    have hle' := (asympFluxLHS_sub_ratio_strictMonoOn hT hσ).monotoneOn hΦp_pos hΦσ hle
    change _ ≤ asympFluxLHS TInt' (asympPhi0 TInt' σ) / asympPhi0 TInt' σ - _ at hle'
    rw [hGσ, ← sub_div, div_nonpos_iff] at hle'; rcases hle' with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [min_le_left (ε / 2) (Φ₀ / 2)], by linarith [min_le_left (ε / 2) (Φ₀ / 2)]⟩

/-- Vanishing of $\Phi^{(0)}(T_{\mathrm{int}}', \sigma_0)$ as $\sigma_0 \to \infty$. -/
theorem tendsto_asympPhi0_atTop {TInt' : ℝ} (hT : 1 < TInt') :
    Tendsto (asympPhi0 TInt') atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have ha_lim : Tendsto (fun σ0 ↦ (2 / 7 : ℝ) * (σ0 / ε) * asympTempDiff TInt' σ0 ε)
      atTop (𝓝 (TInt' - 1)) := by
    have hlin : Tendsto (fun σ0 ↦ (TInt' - 1) / (1 + (7 / 2 : ℝ) * ε / σ0)) atTop
        (𝓝 ((TInt' - 1) / (1 + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id))
        (by norm_num)
    rw [add_zero, div_one] at hlin; refine hlin.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with σ0 hσ0
    rw [asympTempDiff_apply]
    field_simp [hσ0.ne', hε.ne', (by positivity : 1 + 2 / 7 * σ0 / ε ≠ 0)]; ring
  have hRHS_lim : Tendsto (fun σ0 ↦ asympFluxRHS TInt' σ0 ε) atTop (𝓝 0) := by
    let a : ℝ → ℝ := fun σ0 ↦ (2 / 7 : ℝ) * (σ0 / ε) * asympTempDiff TInt' σ0 ε
    have h1 : (1 + (TInt' - 1)) * (1 - (TInt' - 1) / TInt') = 1 := by
      field_simp [(by linarith : TInt' ≠ 0)]; ring
    have hlog : Tendsto (fun σ0 ↦ Real.log ((1 + a σ0) * (1 - a σ0 / TInt'))) atTop (𝓝 0) := by
      have hc := (Real.continuousAt_log (by rw [h1]; norm_num)).tendsto.comp
        (((tendsto_const_nhds (x := (1 : ℝ))).add ha_lim).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).sub (ha_lim.div_const TInt')))
      dsimp only [Function.comp_def] at hc; rw [h1, Real.log_one] at hc; exact hc
    have hfull := ((tendsto_const_nhds (x := (1 : ℝ))).div ha_lim (by linarith)).mul hlog
    rw [mul_zero] at hfull; refine hfull.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with σ0 hσ0
    rw [asympFluxRHS_eq_log hT hσ0 hε]; have hTD := asympTempDiff_pos hT hσ0.le hε
    dsimp [a]; field_simp [hσ0.ne', hε.ne', hTD.ne']
  have hLHS_pos : 0 < asympFluxLHS TInt' ε := by rw [asympFluxLHS_apply]; positivity
  filter_upwards [eventually_ge_atTop (0 : ℝ), hRHS_lim.eventually (gt_mem_nhds hLHS_pos)] with
    σ0 hσ0 hRHS_lt
  have hΦ := asympPhi0_pos hT hσ0
  have hG_pos : 0 < asympFluxLHS TInt' ε / ε - asympFluxRHS TInt' σ0 ε / ε := by
    rw [← sub_div]; exact div_pos (sub_pos.mpr hRHS_lt) hε
  have hG_zero : asympFluxLHS TInt' (asympPhi0 TInt' σ0) / asympPhi0 TInt' σ0 -
      asympFluxRHS TInt' σ0 (asympPhi0 TInt' σ0) / asympPhi0 TInt' σ0 = 0 := by
    rw [asympPhi0_eq_flux hT hσ0, sub_self]
  have hlt : asympPhi0 TInt' σ0 < ε := by
    by_contra! hle; linarith [(asympFluxLHS_sub_ratio_strictMonoOn hT hσ0).monotoneOn hε hΦ hle]
  rw [Real.dist_eq, sub_zero, abs_of_pos hΦ]; exact hlt

lemma asympRelFlux_strictAntiOn {TInt' : ℝ} (hT : 1 < TInt') :
    StrictAntiOn (asympRelFlux TInt') (Ici 0) := fun _ h1 _ h2 hlt ↦
  div_lt_div_of_pos_right (asympPhi0_strictAntiOn hT h1 h2 hlt) (asympPhi0_pos hT le_rfl)
lemma asympRelFlux_continuousOn {TInt' : ℝ} (hT : 1 < TInt') :
    ContinuousOn (asympRelFlux TInt') (Ici 0) :=
  (asympPhi0_continuousOn hT).div_const (asympPhi0 TInt' 0)
theorem tendsto_asympRelFlux_atTop {TInt' : ℝ} (hT : 1 < TInt') :
    Tendsto (asympRelFlux TInt') atTop (𝓝 0) := by
  rw [show asympRelFlux TInt' = fun σ ↦ asympPhi0 TInt' σ / asympPhi0 TInt' 0 from rfl]
  simpa using (tendsto_asympPhi0_atTop hT).div_const (asympPhi0 TInt' 0)

/-- Strict monotonicity of asymptotic efficiency $E^{(0)}(T_{\mathrm{int}}', \sigma_0)$ in
$\sigma_0 \ge 0$. -/
theorem asympEfficiency_strictMonoOn {TInt' : ℝ} (hT : 1 < TInt') :
    StrictMonoOn (asympEfficiency TInt') (Ici 0) := by
  intro σ₁ (hσ₁ : 0 ≤ σ₁) σ₂ (hσ₂ : 0 ≤ σ₂) hlt
  have hΦ₁ := asympPhi0_pos hT hσ₁; have hΦ₂ := asympPhi0_pos hT hσ₂
  have hk_lt : (2 / 7 : ℝ) * σ₁ / asympPhi0 TInt' σ₁ <
      (2 / 7 : ℝ) * σ₂ / asympPhi0 TInt' σ₂ := by
    rw [div_lt_div_iff₀ hΦ₁ hΦ₂]
    exact (mul_le_mul_of_nonneg_left (asympPhi0_strictAntiOn hT hσ₁ hσ₂ hlt).le
      (by positivity : 0 ≤ (2 / 7 : ℝ) * σ₁)).trans_lt (mul_lt_mul_of_pos_right (by linarith) hΦ₁)
  rw [asympEfficiency_apply, asympEfficiency_apply, div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

lemma asympEfficiency_continuousOn {TInt' : ℝ} (hT : 1 < TInt') :
    ContinuousOn (asympEfficiency TInt') (Ici 0) := fun σ₀ (hσ₀ : 0 ≤ σ₀) ↦ by
  have hk : ContinuousWithinAt (fun σ ↦ (2 / 7 : ℝ) * σ / asympPhi0 TInt' σ) (Ici 0) σ₀ :=
    (continuousWithinAt_const.mul continuousWithinAt_id).div
      ((asympPhi0_continuousOn hT) σ₀ hσ₀) (asympPhi0_pos hT hσ₀).ne'
  have hden := asympPhi0_pos hT hσ₀; exact hk.div (continuousWithinAt_const.add hk) (by positivity)

/-- Approach of asymptotic efficiency $E^{(0)}(T_{\mathrm{int}}', \sigma_0)$ to $1$ as
$\sigma_0 \to \infty$. -/
theorem tendsto_asympEfficiency_atTop {TInt' : ℝ} (hT : 1 < TInt') :
    Tendsto (asympEfficiency TInt') atTop (𝓝 1) := by
  have hk_atTop : Tendsto (fun σ0 ↦ (2 / 7 : ℝ) * σ0 / asympPhi0 TInt' σ0) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b
    refine ⟨max 0 ((7 / 2 : ℝ) * b * asympPhi0 TInt' 0), fun σ0 hσ0 ↦ ?_⟩
    have hσ_nn : 0 ≤ σ0 := (le_max_left _ _).trans hσ0
    have hΦ_le := (asympPhi0_strictAntiOn hT).antitoneOn le_rfl hσ_nn hσ_nn
    have hΦ_pos := asympPhi0_pos hT hσ_nn; rw [le_div_iff₀ hΦ_pos]
    rcases le_total 0 b with hb | hb
    · calc b * asympPhi0 TInt' σ0 ≤ b * asympPhi0 TInt' 0 := mul_le_mul_of_nonneg_left hΦ_le hb
        _ ≤ (2 / 7 : ℝ) * σ0 := by linarith [(le_max_right 0 _).trans hσ0]
    · exact (mul_nonpos_of_nonpos_of_nonneg hb hΦ_pos.le).trans (by positivity)
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop hk_atTop))
  rw [sub_zero] at h1; refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with σ0 hσ0
  have hΦ := asympPhi0_pos hT hσ0; rw [asympEfficiency_apply]
  field_simp [(by positivity : 1 + 2 / 7 * σ0 / asympPhi0 TInt' σ0 ≠ 0)]; ring

/-- General minimax optimality at a crossing point on `[0, ∞)`. -/
theorem minimax_at_crossing {E R : ℝ → ℝ}
    (hE_mono : StrictMonoOn E (Ici 0)) (hR_anti : StrictAntiOn R (Ici 0))
    {σs : ℝ} (hσs : 0 ≤ σs) (heq : E σs = R σs) :
    ∀ σ ∈ Ici (0 : ℝ), min (E σ) (R σ) ≤ E σs ∧ (σ ≠ σs → min (E σ) (R σ) < E σs) :=
  fun σ hσ ↦ by
  rcases lt_trichotomy σ σs with hlt | rfl | hgt
  · have hlt' := (min_le_left (E σ) (R σ)).trans_lt (hE_mono hσ hσs hlt)
    exact ⟨hlt'.le, fun _ ↦ hlt'⟩
  · exact ⟨by simp [heq], fun h ↦ absurd rfl h⟩
  · have hlt' := (min_le_right (E σ) (R σ)).trans_lt (lt_of_lt_of_eq (hR_anti hσs hσ hgt) heq.symm)
    exact ⟨hlt'.le, fun _ ↦ hlt'⟩

/-- General minimax crossing theorem on `[0, ∞)`. -/
theorem existsUnique_minimax_crossing {E R : ℝ → ℝ}
    (hE_mono : StrictMonoOn E (Ici 0)) (hR_anti : StrictAntiOn R (Ici 0))
    (hE_cont : ContinuousOn E (Ici 0)) (hR_cont : ContinuousOn R (Ici 0))
    (h0 : E 0 < R 0) (h_hi : ∃ b : ℝ, 0 < b ∧ R b < E b) :
    ∃! σs : ℝ, 0 < σs ∧ E σs = R σs ∧
      ∀ σ ∈ Ici (0 : ℝ), min (E σ) (R σ) ≤ E σs ∧ (σ ≠ σs → min (E σ) (R σ) < E σs) := by
  obtain ⟨b, hb_pos, hb_lt⟩ := h_hi
  obtain ⟨σs, hσs_mem, hσs_eq⟩ := intermediate_value_Icc hb_pos.le
    ((hE_cont.sub hR_cont).mono (fun _ hx ↦ hx.1))
    ⟨show (E - R) 0 ≤ 0 by simp; linarith, show 0 ≤ (E - R) b by simp; linarith⟩
  have heq : E σs = R σs := sub_eq_zero.mp (by simpa using hσs_eq)
  refine ⟨σs, ⟨lt_of_le_of_ne hσs_mem.1 (fun h ↦ by linarith [h ▸ heq]), heq,
    minimax_at_crossing hE_mono hR_anti hσs_mem.1 heq⟩, fun σ' ⟨hσ'_pos, heq', _⟩ ↦ ?_⟩
  rcases lt_trichotomy σ' σs with hlt | rfl | hgt
  · exfalso; linarith [hE_mono hσ'_pos.le hσs_mem.1 hlt, hR_anti hσ'_pos.le hσs_mem.1 hlt]
  · rfl
  · exfalso; linarith [hE_mono hσs_mem.1 hσ'_pos.le hgt, hR_anti hσs_mem.1 hσ'_pos.le hgt]

/-- Optimal conductivity theorem: for every $T_{\mathrm{int}}' > 1$, there exists a unique
$\sigma_* > 0$ at which `asympEfficiency TInt' σ_* = asympRelFlux TInt' σ_*`, strictly maximizing
`min (asympEfficiency TInt' σ0) (asympRelFlux TInt' σ0)` over $\sigma_0 \ge 0$. -/
theorem existsUnique_asympOptimalConductivity {TInt' : ℝ} (hT : 1 < TInt') :
    ∃! σs : ℝ, 0 < σs ∧ asympEfficiency TInt' σs = asympRelFlux TInt' σs ∧
      ∀ σ0 ∈ Ici (0 : ℝ),
        min (asympEfficiency TInt' σ0) (asympRelFlux TInt' σ0) ≤ asympEfficiency TInt' σs ∧
          (σ0 ≠ σs → min (asympEfficiency TInt' σ0) (asympRelFlux TInt' σ0) <
            asympEfficiency TInt' σs) := by
  refine existsUnique_minimax_crossing (asympEfficiency_strictMonoOn hT)
    (asympRelFlux_strictAntiOn hT) (asympEfficiency_continuousOn hT)
    (asympRelFlux_continuousOn hT) (by rw [asympEfficiency_zero, asympRelFlux_zero hT]; norm_num) ?_
  obtain ⟨b, ⟨hb_pos, hR⟩, hE⟩ := (((eventually_gt_atTop (0 : ℝ)).and
    ((tendsto_asympRelFlux_atTop hT).eventually
      (gt_mem_nhds (by norm_num : (1 / 2 : ℝ) > 0)))).and
    ((tendsto_asympEfficiency_atTop hT).eventually
      (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))).exists
  exact ⟨b, hb_pos, hR.trans hE⟩

private noncomputable def asympPhi0FromEff (TInt' E : ℝ) : ℝ :=
  Real.sqrt ((1 / (E * (TInt' - 1))) *
    Real.log (1 + E * (1 - E) * (TInt' - 1) ^ 2 / TInt') / ((TInt' + 1) / 2))
private noncomputable def asympSigmaFromEff (TInt' E : ℝ) : ℝ :=
  (7 / 2 : ℝ) * (E / (1 - E)) * asympPhi0FromEff TInt' E

private lemma asympPhi0_fromEff_eval {TInt' E : ℝ} (hT : 1 < TInt') (hE0 : 0 < E) (hE1 : E < 1) :
    0 < asympPhi0FromEff TInt' E ∧ 0 < asympSigmaFromEff TInt' E ∧
      asympPhi0 TInt' (asympSigmaFromEff TInt' E) = asympPhi0FromEff TInt' E ∧
      asympEfficiency TInt' (asympSigmaFromEff TInt' E) = E ∧
      asympRelFlux TInt' (asympSigmaFromEff TInt' E) ^ 2 = (TInt' / (E * (TInt' - 1) ^ 2)) *
        Real.log (1 + E * (1 - E) * (TInt' - 1) ^ 2 / TInt') := by
  let u := E * (1 - E) * (TInt' - 1) ^ 2 / TInt'
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hlog_pos : 0 < Real.log (1 + u) := Real.log_pos (by linarith)
  let ΦE := asympPhi0FromEff TInt' E; let σE := asympSigmaFromEff TInt' E
  have hΦE_pos : 0 < ΦE := by change 0 < Real.sqrt _; exact Real.sqrt_pos.mpr (by positivity)
  have hσE_pos : 0 < σE := by dsimp [σE, asympSigmaFromEff]; positivity
  have hk : (2 / 7 : ℝ) * σE / ΦE = E / (1 - E) := by
    change (2 / 7 : ℝ) * ((7 / 2 : ℝ) * (E / (1 - E)) * ΦE) / ΦE = E / (1 - E)
    field_simp [hΦE_pos.ne', (by linarith : 1 - E ≠ 0)]
  have hTD : asympTempDiff TInt' σE ΦE = (1 - E) * (TInt' - 1) := by
    rw [asympTempDiff_apply, hk]; field_simp [(by linarith : 1 - E ≠ 0)]; ring
  have ha : (2 / 7 : ℝ) * (σE / ΦE) * asympTempDiff TInt' σE ΦE = E * (TInt' - 1) := by
    rw [show (2 / 7 : ℝ) * (σE / ΦE) = (2 / 7 : ℝ) * σE / ΦE by ring, hk, hTD]
    field_simp [(by linarith : 1 - E ≠ 0)]
  have hRHS : asympFluxRHS TInt' σE ΦE = (1 / (E * (TInt' - 1))) * Real.log (1 + u) := by
    rw [asympFluxRHS_eq_log hT hσE_pos hΦE_pos,
      show (1 + (2 / 7 : ℝ) * (σE / ΦE) * asympTempDiff TInt' σE ΦE) *
        (1 - (2 / 7 : ℝ) * (σE / ΦE) * asympTempDiff TInt' σE ΦE / TInt') = 1 + u by
        rw [ha]; dsimp [u]; field_simp [(by linarith : TInt' ≠ 0)]; ring,
      show (7 / 2 : ℝ) * (ΦE / σE) / asympTempDiff TInt' σE ΦE =
        1 / ((2 / 7 : ℝ) * (σE / ΦE) * asympTempDiff TInt' σE ΦE) by
        field_simp [hσE_pos.ne', hΦE_pos.ne', (asympTempDiff_pos hT hσE_pos.le hΦE_pos).ne'], ha]
  have hLHS : asympFluxLHS TInt' ΦE = (1 / (E * (TInt' - 1))) * Real.log (1 + u) := by
    rw [asympFluxLHS_apply]; dsimp only [ΦE, asympPhi0FromEff, u]
    rw [Real.sq_sqrt (by positivity)]; field_simp [(by linarith : TInt' + 1 ≠ 0)]
  have hΦ_eq := asympPhi0_eq_of_flux hT hσE_pos.le hΦE_pos (hLHS.trans hRHS.symm)
  exact ⟨hΦE_pos, hσE_pos, hΦ_eq,
    by rw [asympEfficiency_apply, hΦ_eq, hk]; field_simp [(by linarith : 1 - E ≠ 0)]; ring,
    by rw [asympRelFlux_apply, div_pow, hΦ_eq, asympPhi0_zero hT]
       dsimp only [ΦE, asympPhi0FromEff, u]
       rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
       field_simp [(by linarith : TInt' ≠ 0), (by linarith : TInt' + 1 ≠ 0),
         (by linarith : TInt' - 1 ≠ 0), hE0.ne']⟩

private lemma sub_sq_div_two_le_log_one_add {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 / 2 ≤ Real.log (1 + u) := by
  let f : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)
  have hd : ∀ t > (0 : ℝ), HasDerivAt f (1 / (1 + t) - (1 - t)) t := fun t ht ↦
    ((by simpa [one_div] using ((hasDerivAt_id t).const_add (1 : ℝ)).log (by simp; linarith) :
        HasDerivAt (fun x ↦ Real.log (1 + x)) (1 / (1 + t)) t).sub
      (((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv (by ring)))
  have hmono : MonotoneOn f (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (((continuousOn_const.add continuousOn_id).log (fun t (ht : 0 ≤ t) ↦ by simp; linarith)).sub
      (continuousOn_id.sub ((continuousOn_id.pow 2).div_const 2)))
    (fun t ht ↦
      (hd t (by rw [interior_Ici] at ht; exact ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      rw [interior_Ici] at ht; have ht0 : 0 < t := ht; have hfd := (hd t ht0).deriv
      change 0 ≤ deriv f t; rw [hfd, show 1 / (1 + t) - (1 - t) = t ^ 2 / (1 + t) by
        field_simp [(by linarith : 1 + t ≠ 0)]; ring]; positivity)
  have hf0 := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hu hu; dsimp [f] at hf0; norm_num at hf0; linarith

/-- Rigorous enclosure of the optimal efficiency crossing for `realisticDimlessParams.TInt'`
($= 1.0732$): $0.60 < E^{(0)}(1.0732, \sigma_*) < 0.64$. -/
theorem asympOptimalConductivity_realistic_mem_Ioo {σs : ℝ} (hσs : 0 < σs)
    (heq : asympEfficiency realisticDimlessParams.TInt' σs =
      asympRelFlux realisticDimlessParams.TInt' σs) :
    0.60 < asympEfficiency realisticDimlessParams.TInt' σs ∧
      asympEfficiency realisticDimlessParams.TInt' σs < 0.64 := by
  have hT_val : realisticDimlessParams.TInt' = 1.0732 := rfl; rw [hT_val] at heq ⊢
  have hT : (1 : ℝ) < 1.0732 := by norm_num
  have hmono := asympEfficiency_strictMonoOn hT; have hanti := asympRelFlux_strictAntiOn hT
  have h1 := asympPhi0_fromEff_eval hT (by norm_num) (by norm_num : (0.60 : ℝ) < 1)
  have hrel1_gt : (0.60 : ℝ) < asympRelFlux 1.0732 (asympSigmaFromEff 1.0732 0.60) := by
    refine lt_of_pow_lt_pow_left₀ 2 (asympRelFlux_pos hT h1.2.1.le).le ?_; rw [h1.2.2.2.2]
    let u₁ : ℝ := 0.60 * (1 - 0.60) * (1.0732 - 1) ^ 2 / 1.0732
    exact (by dsimp [u₁]; norm_num :
        0.60 ^ 2 < (1.0732 / (0.60 * (1.0732 - 1) ^ 2)) * (u₁ - u₁ ^ 2 / 2)).trans_le
      (mul_le_mul_of_nonneg_left (sub_sq_div_two_le_log_one_add (by dsimp [u₁]; positivity))
        (by positivity))
  have hσ₁_lt : asympSigmaFromEff 1.0732 0.60 < σs := by
    by_contra! hle
    linarith [hmono.monotoneOn hσs.le h1.2.1.le hle, hanti.antitoneOn hσs.le h1.2.1.le hle,
      h1.2.2.2.1]
  have h2 := asympPhi0_fromEff_eval hT (by norm_num) (by norm_num : (0.64 : ℝ) < 1)
  have hrel2_lt : asympRelFlux 1.0732 (asympSigmaFromEff 1.0732 0.64) < 0.64 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num : (0 : ℝ) ≤ 0.64) ?_; rw [h2.2.2.2.2]
    let u₂ : ℝ := 0.64 * (1 - 0.64) * (1.0732 - 1) ^ 2 / 1.0732
    have hlog : Real.log (1 + u₂) ≤ u₂ := by
      have := Real.log_le_sub_one_of_pos (by dsimp [u₂]; positivity : 0 < 1 + u₂); linarith
    exact (mul_le_mul_of_nonneg_left hlog (by positivity)).trans_lt
      (by dsimp [u₂]; norm_num : (1.0732 / (0.64 * (1.0732 - 1) ^ 2)) * u₂ < 0.64 ^ 2)
  have hσs_lt : σs < asympSigmaFromEff 1.0732 0.64 := by
    by_contra! hle
    linarith [hmono.monotoneOn h2.2.1.le hσs.le hle, hanti.antitoneOn h2.2.1.le hσs.le hle,
      h2.2.2.2.1]
  exact ⟨by rw [← h1.2.2.2.1]; exact hmono h1.2.1.le hσs.le hσ₁_lt,
    by rw [← h2.2.2.2.1]; exact hmono hσs.le h2.2.1.le hσs_lt⟩

/-- Realistic dry-air benchmark (`realisticDimlessParams.TInt' = 1.0732`): unique optimal
conductivity crossing $\sigma_* > 0$ with minimax optimality and $0.60 < E_* < 0.64$. -/
theorem realistic_asympOptimalConductivity_bounds :
    ∃! σs : ℝ, 0 < σs ∧
      asympEfficiency realisticDimlessParams.TInt' σs =
        asympRelFlux realisticDimlessParams.TInt' σs ∧
      0.60 < asympEfficiency realisticDimlessParams.TInt' σs ∧
      asympEfficiency realisticDimlessParams.TInt' σs < 0.64 ∧
      ∀ σ0 ∈ Ici (0 : ℝ),
        min (asympEfficiency realisticDimlessParams.TInt' σ0)
            (asympRelFlux realisticDimlessParams.TInt' σ0) ≤
          asympEfficiency realisticDimlessParams.TInt' σs ∧
          (σ0 ≠ σs → min (asympEfficiency realisticDimlessParams.TInt' σ0)
            (asympRelFlux realisticDimlessParams.TInt' σ0) <
              asympEfficiency realisticDimlessParams.TInt' σs) := by
  have hT : 1 < realisticDimlessParams.TInt' := by change (1 : ℝ) < 1.0732; norm_num
  obtain ⟨σs, ⟨hpos, heq, hmax⟩, huniq⟩ := existsUnique_asympOptimalConductivity hT
  obtain ⟨hlo, hhi⟩ := asympOptimalConductivity_realistic_mem_Ioo hpos heq
  exact ⟨σs, ⟨hpos, heq, hlo, hhi, hmax⟩,
    fun σ' ⟨hp', heq', _, _, hmax'⟩ ↦ huniq σ' ⟨hp', heq', hmax'⟩⟩

/-- Stress-test benchmark (`stressTestDimlessParams.TInt' = 4`). -/
theorem stressTest_asympOptimalConductivity :
    asympPhi0 stressTestDimlessParams.TInt' 0 = Real.sqrt (3 / 10) ∧
      ∃! σs : ℝ, 0 < σs ∧
        asympEfficiency stressTestDimlessParams.TInt' σs =
          asympRelFlux stressTestDimlessParams.TInt' σs ∧
        asympEfficiency stressTestDimlessParams.TInt' σs ∈ Ioo 0 1 ∧
        0 < asympPhi0 stressTestDimlessParams.TInt' σs ∧
        ∀ σ0 ∈ Ici (0 : ℝ),
          min (asympEfficiency stressTestDimlessParams.TInt' σ0)
              (asympRelFlux stressTestDimlessParams.TInt' σ0) ≤
            asympEfficiency stressTestDimlessParams.TInt' σs ∧
            (σ0 ≠ σs → min (asympEfficiency stressTestDimlessParams.TInt' σ0)
              (asympRelFlux stressTestDimlessParams.TInt' σ0) <
                asympEfficiency stressTestDimlessParams.TInt' σs) := by
  have hT_val : stressTestDimlessParams.TInt' = 4 := rfl
  have hT : 1 < stressTestDimlessParams.TInt' := by rw [hT_val]; norm_num
  obtain ⟨σs, ⟨hpos, heq, hmax⟩, huniq⟩ := existsUnique_asympOptimalConductivity hT
  exact ⟨by rw [asympPhi0_zero hT, hT_val]; norm_num, σs,
    ⟨hpos, heq, asympEfficiency_mem_Ioo hT hpos, asympPhi0_pos hT hpos.le, hmax⟩,
    fun σ' ⟨hp', heq', _, _, hmax'⟩ ↦ huniq σ' ⟨hp', heq', hmax'⟩⟩

end TradeoffAndBenchmarks

end Papers.arxiv_2605_15409
