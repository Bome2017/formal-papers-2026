module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Debouchage, Xiaozhen Wang, Zhenjie
   Ren, Francois Buet-Golfouse, "Generative Transfer for Entropic Optimal Transport with Unknown
   Costs", arXiv:2605.11944, https://arxiv.org/abs/2605.11944. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2605.11944/README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2605_11944.WeightedFlowMatching

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.PDE.HeatKernel.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Discrete-Time Gibbs Tilting Error Recursion and Gaussian Bridge Stability

This module formalizes in Lean with standard Lean axioms the discrete-time total-variation error
analysis and stochastic Gaussian bridge stability theory from `arXiv:2605.11944`:
1. Gibbs exponential tilting `gibbsTilt`, finiteness/probability preservation, Radon--Nikodym
   derivative `rnDeriv_gibbsTilt`, and support preservation.
2. Local truncation error (`local_truncation_error_tv`), sampling-error propagation
   (`propagation_sampling_error_tv`), step-wise recursion (`error_recursion_step`), and discrete
   Gronwall iteration (`error_recursion_iterate`, `error_recursion_iterate_zero`).
3. Gaussian bridge environment (`bridgeCondVel`, `gaussianBridgeDensity`, `gaussianBridgeSup`,
   `bridgeVelSupBound`, `gaussianBridgeMin`, `gaussianNoiseMeasure`), `L¹` integrability and
   conditioning (`bridge_vel_integrable_and_condExp`), fractional perturbation stability
   (`weightedBridgeField_perturbation_le`), and endpoint singularity divergence
   (`boundary_singularity_divergence`).

## Source correspondence

- `main.tex`: Section 6 (`\label{sec:error_analysis}`,
  `\label{thm:main_convergence}`) and Appendix G (`\label{lem:local_error_tv}`,
  `\label{lem:prop_error_tv}`, `\label{cor:error_recursion}`, `\label{rmk:imperfect_init}`,
  `\label{lem:beta_environment_regularity}`, `\label{rmk:boundary_singularity}`).

## Formalization notes

None.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2605_11944

/-! ### 1. Gibbs tilting operator -/

section GibbsTilting

variable {α : Type*} [MeasurableSpace α]

/-- Normalized Gibbs exponential tilting `(∫ exp G dP)⁻¹ • (exp G) dP` of `P` by `G`. -/
def gibbsTilt (P : Measure α) (G : α → ℝ) : Measure α :=
  (ENNReal.ofReal (∫ z, Real.exp (G z) ∂P))⁻¹ •
    (P.withDensity fun z ↦ ENNReal.ofReal (Real.exp (G z)))

/-- Unfolding identity for `gibbsTilt`. -/
theorem gibbsTilt_def (P : Measure α) (G : α → ℝ) :
    gibbsTilt P G = (ENNReal.ofReal (∫ z, Real.exp (G z) ∂P))⁻¹ •
      (P.withDensity fun z ↦ ENNReal.ofReal (Real.exp (G z))) := by rfl

/-- Evaluation formula for `gibbsTilt` on a set `s`. -/
@[simp] theorem gibbsTilt_apply (P : Measure α) (G : α → ℝ) (s : Set α) :
    gibbsTilt P G s = (ENNReal.ofReal (∫ z, Real.exp (G z) ∂P))⁻¹ *
      (P.withDensity fun z ↦ ENNReal.ofReal (Real.exp (G z))) s := by rfl

/-- Bounded measurable potentials have `P`-integrable exponentials under finite measures. -/
theorem integrable_exp_of_abs_le (P : Measure α) [IsFiniteMeasure P] {G : α → ℝ}
    (hG : Measurable G) {M : ℝ} (hbG : ∀ z, |G z| ≤ M) :
    Integrable (fun z ↦ Real.exp (G z)) P :=
  Integrable.of_bound hG.exp.aestronglyMeasurable (Real.exp M) (ae_of_all P fun z ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (abs_le.mp (hbG z)).2)

/-- Two-sided partition-function bounds `exp (-M) ≤ ∫ exp G dP ≤ exp M`. -/
theorem exp_neg_le_integral_exp_le (P : Measure α) [IsProbabilityMeasure P] {G : α → ℝ}
    (hG : Measurable G) {M : ℝ} (hbG : ∀ z, |G z| ≤ M) :
    Real.exp (-M) ≤ ∫ z, Real.exp (G z) ∂P ∧ ∫ z, Real.exp (G z) ∂P ≤ Real.exp M := by
  have hint := integrable_exp_of_abs_le P hG hbG
  have hlo := integral_mono (integrable_const _) hint fun z ↦
    Real.exp_le_exp.mpr (abs_le.mp (hbG z)).1
  have hhi := integral_mono hint (integrable_const _) fun z ↦
    Real.exp_le_exp.mpr (abs_le.mp (hbG z)).2
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- `gibbsTilt P G` is a finite measure whenever `P` is finite and `G` is bounded measurable. -/
theorem isFiniteMeasure_gibbsTilt (P : Measure α) [IsFiniteMeasure P] {G : α → ℝ}
    (hG : Measurable G) {M : ℝ} (hbG : ∀ z, |G z| ≤ M) : IsFiniteMeasure (gibbsTilt P G) := by
  refine ⟨?_⟩
  rw [gibbsTilt_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_of_abs_le P hG hbG)
      (ae_of_all P fun z ↦ (Real.exp_pos _).le)]
  rcases eq_or_lt_of_le (integral_nonneg fun z ↦ (Real.exp_pos (G z)).le) with h0 | hpos
  · rw [← h0, ENNReal.ofReal_zero, mul_zero]; exact ENNReal.zero_lt_top
  · rw [ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top]
    exact ENNReal.one_lt_top

/-- `gibbsTilt P G` is a probability measure when `P` is probability and `G` is bounded. -/
theorem isProbabilityMeasure_gibbsTilt (P : Measure α) [IsProbabilityMeasure P] {G : α → ℝ}
    (hG : Measurable G) {M : ℝ} (hbG : ∀ z, |G z| ≤ M) :
    IsProbabilityMeasure (gibbsTilt P G) := by
  refine ⟨?_⟩
  rw [gibbsTilt_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_of_abs_le P hG hbG)
      (ae_of_all P fun z ↦ (Real.exp_pos _).le)]
  have hZpos : 0 < ∫ z, Real.exp (G z) ∂P :=
    (Real.exp_pos (-M)).trans_le (exp_neg_le_integral_exp_le P hG hbG).1
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hZpos).ne' ENNReal.ofReal_ne_top

/-- Normalized `withDensity` representation of `gibbsTilt P G`. -/
theorem gibbsTilt_eq_withDensity (P : Measure α) [IsProbabilityMeasure P] {G : α → ℝ}
    (hG : Measurable G) {M : ℝ} (hbG : ∀ z, |G z| ≤ M) :
    gibbsTilt P G =
      P.withDensity fun z ↦ ENNReal.ofReal ((∫ w, Real.exp (G w) ∂P)⁻¹ * Real.exp (G z)) := by
  set Z := ∫ w, Real.exp (G w) ∂P
  have hZpos : 0 < Z := (Real.exp_pos (-M)).trans_le (exp_neg_le_integral_exp_le P hG hbG).1
  have hne : (ENNReal.ofReal Z)⁻¹ ≠ ∞ := (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hZpos)).ne
  rw [gibbsTilt_def, ← withDensity_smul' _ _ hne]
  refine withDensity_congr_ae (ae_of_all P fun z ↦ ?_)
  dsimp only; rw [Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hZpos.le),
    ENNReal.ofReal_inv_of_pos hZpos]

/-- `gibbsTilt P G` is absolutely continuous with respect to `P`. -/
theorem gibbsTilt_absolutelyContinuous (P : Measure α) (G : α → ℝ) : gibbsTilt P G ≪ P := by
  rw [gibbsTilt_def]; exact (withDensity_absolutelyContinuous P _).smul_left _

/-- Support preservation: `P sᶜ = 0 → gibbsTilt P G sᶜ = 0`. -/
theorem gibbsTilt_compl_eq_zero (P : Measure α) (G : α → ℝ) {s : Set α} (hs : P sᶜ = 0) :
    gibbsTilt P G sᶜ = 0 := gibbsTilt_absolutelyContinuous P G hs

/-- Radon--Nikodym derivative of `gibbsTilt P G` with respect to `P`. -/
theorem rnDeriv_gibbsTilt (P : Measure α) [IsProbabilityMeasure P] {G : α → ℝ}
    (hG : Measurable G) {M : ℝ} (hbG : ∀ z, |G z| ≤ M) :
    (gibbsTilt P G).rnDeriv P =ᵐ[P]
      fun z ↦ ENNReal.ofReal ((∫ w, Real.exp (G w) ∂P)⁻¹ * Real.exp (G z)) := by
  rw [gibbsTilt_eq_withDensity P hG hbG]
  exact Measure.rnDeriv_withDensity P (ENNReal.measurable_ofReal.comp (measurable_const.mul hG.exp))

end GibbsTilting

/-! ### 2. Local truncation error, error propagation, and TV recursion -/

section ErrorRecursion

private lemma abs_exp_sub_one_le (u : ℝ) : |Real.exp u - 1| ≤ |u| * Real.exp |u| := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hu)), abs_of_nonneg hu]
    have h2 : (1 - u) * Real.exp u ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-u)] :
        1 - u ≤ Real.exp (-u)) (Real.exp_pos u).le).trans_eq
        (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hu)), neg_sub, abs_of_nonpos hu]
    exact (by linarith [Real.add_one_le_exp u] : 1 - Real.exp u ≤ -u).trans
      (le_mul_of_one_le_right (neg_nonneg.mpr hu) (Real.one_le_exp (neg_nonneg.mpr hu)))

private lemma abs_exp_sub_exp_le_of_abs_le {u v M : ℝ} (hu : |u| ≤ M) (hv : |v| ≤ M) :
    |Real.exp u - Real.exp v| ≤ Real.exp M * |u - v| := by
  have hstep {a b : ℝ} (ha : a ≤ M) (hab : b ≤ a) :
      Real.exp a - Real.exp b ≤ Real.exp M * (a - b) := by
    rw [show Real.exp a - Real.exp b = Real.exp a * (1 - Real.exp (-(a - b))) by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 1; ring_nf]
    exact (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-(a - b))])
      (Real.exp_pos a).le).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha) (sub_nonneg.mpr hab))
  rcases le_total v u with hvu | huv
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hvu)),
      abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact hstep (abs_le.mp hu).2 hvu
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr huv)), neg_sub,
      abs_of_nonpos (sub_nonpos.mpr huv), neg_sub]
    exact hstep (abs_le.mp hv).2 huv

/-- Local truncation error constant `C₁(L_ab) = (1 / 2) * L_ab * exp L_ab`. -/
def localErrConst (L_ab : ℝ) : ℝ := (1 / 2 : ℝ) * L_ab * Real.exp L_ab
/-- Unapplied unfolding identity for `localErrConst`. -/
theorem localErrConst_def : localErrConst = fun L_ab ↦ (1 / 2 : ℝ) * L_ab * Real.exp L_ab := by
  rfl
/-- Evaluation formula for `localErrConst`. -/
@[simp] theorem localErrConst_apply (L_ab : ℝ) :
    localErrConst L_ab = (1 / 2 : ℝ) * L_ab * Real.exp L_ab := by rfl
/-- Nonnegativity of `localErrConst L_ab` when `0 ≤ L_ab`. -/
theorem localErrConst_nonneg {L_ab : ℝ} (hL : 0 ≤ L_ab) : 0 ≤ localErrConst L_ab := by
  rw [localErrConst_apply]; positivity

/-- **Local truncation error bound** (`lem:local_error_tv`): if bounded measurable `G, Gbar`
satisfy `|G z - Gbar z| ≤ (1 / 2) * L_ab * δ ^ 2` with `0 ≤ L_ab` and `0 ≤ δ ≤ 1`, then
`paperTVDist (gibbsTilt P G) (gibbsTilt P Gbar) ≤ localErrConst L_ab * δ ^ 2`. -/
theorem local_truncation_error_tv {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {G Gbar : α → ℝ} (hG : Measurable G) (hGbar : Measurable Gbar)
    {M_G M_bar : ℝ} (hbG : ∀ z, |G z| ≤ M_G) (hbGbar : ∀ z, |Gbar z| ≤ M_bar)
    {L_ab δ : ℝ} (hL : 0 ≤ L_ab) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hdiff : ∀ z, |G z - Gbar z| ≤ (1 / 2 : ℝ) * L_ab * δ ^ 2) :
    paperTVDist (gibbsTilt P G) (gibbsTilt P Gbar) ≤ localErrConst L_ab * δ ^ 2 := by
  have := isProbabilityMeasure_gibbsTilt P hG hbG
  have := isProbabilityMeasure_gibbsTilt P hGbar hbGbar
  have htv := paperTVDist_eq_half_integral_abs_rnDeriv_sub
    (gibbsTilt_absolutelyContinuous P G) (gibbsTilt_absolutelyContinuous P Gbar)
  set Z := ∫ z, Real.exp (G z) ∂P; set Zbar := ∫ z, Real.exp (Gbar z) ∂P
  have hZpos : 0 < Z := (Real.exp_pos (-M_G)).trans_le (exp_neg_le_integral_exp_le P hG hbG).1
  have hZbar_pos : 0 < Zbar :=
    (Real.exp_pos (-M_bar)).trans_le (exp_neg_le_integral_exp_le P hGbar hbGbar).1
  have hint_G := integrable_exp_of_abs_le P hG hbG
  have hint_Gbar := integrable_exp_of_abs_le P hGbar hbGbar
  set ε : ℝ := (1 / 2 : ℝ) * L_ab * δ ^ 2
  have hε0 : 0 ≤ ε := by positivity
  have hZ_le : Z ≤ Real.exp ε * Zbar := by
    have h := integral_mono hint_G (hint_Gbar.const_mul (Real.exp ε)) fun z ↦
      (Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hdiff z)).2])).trans_eq (Real.exp_add _ _)
    rwa [integral_const_mul] at h
  have hZbar_le : Zbar ≤ Real.exp ε * Z := by
    have h := integral_mono hint_Gbar (hint_G.const_mul (Real.exp ε)) fun z ↦
      (Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hdiff z)).1])).trans_eq (Real.exp_add _ _)
    rwa [integral_const_mul] at h
  have hlog_le : |Real.log (Z / Zbar)| ≤ ε := abs_le.mpr ⟨by
    rw [← Real.log_exp (-ε)]; refine Real.log_le_log (Real.exp_pos _) ?_
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hZbar_pos, one_mul, mul_comm]
    exact hZbar_le, by
    rw [← Real.log_exp ε]
    exact Real.log_le_log (div_pos hZpos hZbar_pos) ((div_le_iff₀ hZbar_pos).mpr hZ_le)⟩
  have h2ε_le : 2 * ε ≤ L_ab :=
    (by dsimp [ε]; ring : 2 * ε = L_ab * δ ^ 2).trans_le (mul_le_of_le_one_right hL (by nlinarith))
  have hae : (fun z ↦ |((gibbsTilt P G).rnDeriv P z).toReal -
      ((gibbsTilt P Gbar).rnDeriv P z).toReal|) =ᵐ[P]
      fun z ↦ |Z⁻¹ * Real.exp (G z) - Zbar⁻¹ * Real.exp (Gbar z)| := by
    filter_upwards [rnDeriv_gibbsTilt P hG hbG, rnDeriv_gibbsTilt P hGbar hbGbar] with z h1 h2
    rw [h1, h2, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  have hpt_bound : ∀ z, |Z⁻¹ * Real.exp (G z) - Zbar⁻¹ * Real.exp (Gbar z)| ≤
      (Zbar⁻¹ * Real.exp (Gbar z)) * (2 * ε * Real.exp L_ab) := fun z ↦ by
    set u := G z - Gbar z - Real.log (Z / Zbar)
    have hfac : Z⁻¹ * Real.exp (G z) - Zbar⁻¹ * Real.exp (Gbar z) =
        (Zbar⁻¹ * Real.exp (Gbar z)) * (Real.exp u - 1) := by
      have heu : Real.exp u = Real.exp (G z) / Real.exp (Gbar z) * (Zbar / Z) := by
        dsimp [u]; rw [Real.exp_sub, Real.exp_sub, Real.exp_log (div_pos hZpos hZbar_pos)]
        field_simp [hZpos.ne', hZbar_pos.ne']
      rw [heu, mul_sub, mul_one]; field_simp [hZpos.ne', hZbar_pos.ne']
    have hu : |u| ≤ 2 * ε := (abs_sub _ _).trans ((add_le_add (hdiff z) hlog_le).trans_eq (by ring))
    rw [hfac, abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left ((abs_exp_sub_one_le u).trans (mul_le_mul hu
      (Real.exp_le_exp.mpr (hu.trans h2ε_le)) (Real.exp_pos _).le (by positivity))) (by positivity)
  have hint_mono := integral_mono ((hint_G.const_mul Z⁻¹).sub (hint_Gbar.const_mul Zbar⁻¹)).abs
    ((hint_Gbar.const_mul Zbar⁻¹).mul_const _) hpt_bound
  rw [htv, integral_congr_ae hae]
  calc (1 / 2 : ℝ) * ∫ z, |Z⁻¹ * Real.exp (G z) - Zbar⁻¹ * Real.exp (Gbar z)| ∂P
      ≤ (1 / 2 : ℝ) * ∫ z, (Zbar⁻¹ * Real.exp (Gbar z)) * (2 * ε * Real.exp L_ab) ∂P :=
        mul_le_mul_of_nonneg_left hint_mono (by positivity)
    _ = localErrConst L_ab * δ ^ 2 := by
        rw [integral_mul_const, integral_const_mul]
        change (1 / 2 : ℝ) * ((Zbar⁻¹ * Zbar) * (2 * ε * Real.exp L_ab)) = _
        rw [inv_mul_cancel₀ hZbar_pos.ne', one_mul, localErrConst_apply]; dsimp [ε]; ring

/-- Sampling-error propagation constant `C₂(C_ab) = 4 * C_ab * exp (2 * C_ab)`. -/
def propErrConst (C_ab : ℝ) : ℝ := 4 * C_ab * Real.exp (2 * C_ab)
/-- Unapplied unfolding identity for `propErrConst`. -/
theorem propErrConst_def : propErrConst = fun C_ab ↦ 4 * C_ab * Real.exp (2 * C_ab) := by rfl
/-- Evaluation formula for `propErrConst`. -/
@[simp] theorem propErrConst_apply (C_ab : ℝ) :
    propErrConst C_ab = 4 * C_ab * Real.exp (2 * C_ab) := by rfl
/-- Nonnegativity of `propErrConst C_ab` when `0 ≤ C_ab`. -/
theorem propErrConst_nonneg {C_ab : ℝ} (hC : 0 ≤ C_ab) : 0 ≤ propErrConst C_ab := by
  rw [propErrConst_apply]; positivity

/-- **Propagation of sampling error bound** (`lem:prop_error_tv`): tilting two probability
measures `P, Q` by `δ * F` (`|F| ≤ C_ab`, `0 ≤ δ ≤ 1`) amplifies `paperTVDist P Q` by at most
`1 + propErrConst C_ab * δ`. -/
theorem propagation_sampling_error_tv {α : Type*} [MeasurableSpace α] (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {F : α → ℝ} (hF : Measurable F)
    {C_ab δ : ℝ} (hC : 0 ≤ C_ab) (hFb : ∀ z, |F z| ≤ C_ab) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    paperTVDist (gibbsTilt P (fun z ↦ δ * F z)) (gibbsTilt Q (fun z ↦ δ * F z)) ≤
      (1 + propErrConst C_ab * δ) * paperTVDist P Q := by
  set G : α → ℝ := fun z ↦ δ * F z
  have hG : Measurable G := measurable_const.mul hF
  have hbG : ∀ z, |G z| ≤ δ * C_ab := fun z ↦ by
    dsimp [G]; rw [abs_mul, abs_of_nonneg hδ0]; exact mul_le_mul_of_nonneg_left (hFb z) hδ0
  have := isProbabilityMeasure_gibbsTilt P hG hbG
  have := isProbabilityMeasure_gibbsTilt Q hG hbG
  set μ : Measure α := P + Q
  have hPμ : P ≪ μ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hQμ : Q ≪ μ := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have htv := paperTVDist_eq_half_integral_abs_rnDeriv_sub
    ((gibbsTilt_absolutelyContinuous P G).trans hPμ)
    ((gibbsTilt_absolutelyContinuous Q G).trans hQμ)
  set ZP := ∫ z, Real.exp (G z) ∂P; set ZQ := ∫ z, Real.exp (G z) ∂Q
  have hZP_lo : Real.exp (-(δ * C_ab)) ≤ ZP := (exp_neg_le_integral_exp_le P hG hbG).1
  have hZP_pos : 0 < ZP := (Real.exp_pos _).trans_le hZP_lo
  have hZQ_pos : 0 < ZQ := (Real.exp_pos _).trans_le (exp_neg_le_integral_exp_le Q hG hbG).1
  have hZP_inv : ZP⁻¹ ≤ Real.exp (δ * C_ab) :=
    (inv_anti₀ (Real.exp_pos _) hZP_lo).trans_eq (by rw [Real.exp_neg, inv_inv])
  set p : α → ℝ := fun z ↦ (P.rnDeriv μ z).toReal
  set q : α → ℝ := fun z ↦ (Q.rnDeriv μ z).toReal
  have hrn (R : Measure α) [IsProbabilityMeasure R] (hRμ : R ≪ μ) :
      (gibbsTilt R G).rnDeriv μ =ᵐ[μ] fun z ↦
        ENNReal.ofReal ((∫ w, Real.exp (G w) ∂R)⁻¹ * Real.exp (G z)) * R.rnDeriv μ z := by
    rw [gibbsTilt_eq_withDensity R hG hbG]
    exact Measure.rnDeriv_withDensity_left_of_absolutelyContinuous hRμ
      (ENNReal.measurable_ofReal.comp (measurable_const.mul hG.exp)).aemeasurable
  have hae : (fun z ↦ |((gibbsTilt P G).rnDeriv μ z).toReal -
      ((gibbsTilt Q G).rnDeriv μ z).toReal|) =ᵐ[μ]
      fun z ↦ |ZP⁻¹ * Real.exp (G z) * p z - ZQ⁻¹ * Real.exp (G z) * q z| := by
    filter_upwards [hrn P hPμ, hrn Q hQμ] with z hzP hzQ
    rw [hzP, hzQ, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  have hp_int : Integrable p μ := Measure.integrable_toReal_rnDeriv
  have hq_int : Integrable q μ := Measure.integrable_toReal_rnDeriv
  have hpq_int : Integrable (fun z ↦ |p z - q z|) μ := (hp_int.sub hq_int).abs
  have hb_mul (c : ℝ) (hc : 0 ≤ c) {r : α → ℝ} (hr : Integrable r μ) :
      Integrable (fun z ↦ (c * Real.exp (G z)) * r z) μ :=
    hr.bdd_mul (measurable_const.mul hG.exp).aestronglyMeasurable (ae_of_all μ fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (abs_le.mp (hbG z)).2) hc)
  have hint_lhs := ((hb_mul ZP⁻¹ (inv_nonneg.mpr hZP_pos.le) hp_int).sub
    (hb_mul ZQ⁻¹ (inv_nonneg.mpr hZQ_pos.le) hq_int)).abs
  have hint1 := hb_mul ZP⁻¹ (inv_nonneg.mpr hZP_pos.le) hpq_int
  have hint2 := hb_mul |ZP⁻¹ - ZQ⁻¹| (abs_nonneg _) hq_int
  have hterm1 : ∫ z, (ZP⁻¹ * Real.exp (G z)) * |p z - q z| ∂μ ≤
      Real.exp (2 * δ * C_ab) * (2 * paperTVDist P Q) := by
    have htv_eq : ∫ z, |p z - q z| ∂μ = 2 * paperTVDist P Q := by
      rw [paperTVDist_eq_half_integral_abs_rnDeriv_sub hPμ hQμ]; ring
    refine (integral_mono hint1 (hpq_int.const_mul _) fun z ↦
      mul_le_mul_of_nonneg_right ((mul_le_mul hZP_inv (Real.exp_le_exp.mpr (abs_le.mp (hbG z)).2)
        (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq
        (show Real.exp (δ * C_ab) * Real.exp (δ * C_ab) = Real.exp (2 * δ * C_ab) by
          rw [← Real.exp_add]; congr 1; ring)) (abs_nonneg _)).trans_eq
      (by rw [integral_const_mul, htv_eq])
  have hterm2 : ∫ z, (|ZP⁻¹ - ZQ⁻¹| * Real.exp (G z)) * q z ∂μ ≤
      2 * (Real.exp (2 * δ * C_ab) - Real.exp (δ * C_ab)) * paperTVDist P Q := by
    have hq_exp : ∫ z, Real.exp (G z) * q z ∂μ = ZQ := by
      rw [show (fun z ↦ Real.exp (G z) * q z) = fun z ↦ (Q.rnDeriv μ z).toReal • Real.exp (G z)
        by ext z; exact mul_comm _ _]
      exact integral_rnDeriv_smul hQμ
    have hZ_diff : |ZQ - ZP| ≤ 2 * (Real.exp (δ * C_ab) - 1) * paperTVDist P Q := by
      have hshift : ZQ - ZP = ∫ z, (Real.exp (G z) - 1) ∂Q - ∫ z, (Real.exp (G z) - 1) ∂P := by
        rw [integral_sub (integrable_exp_of_abs_le Q hG hbG) (integrable_const _),
          integral_sub (integrable_exp_of_abs_le P hG hbG) (integrable_const _)]
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]; dsimp [ZQ, ZP]; ring
      rw [hshift, paperTVDist_comm P Q]
      exact abs_integral_sub_le_two_mul_paperTVDist Q P (hG.exp.sub measurable_const) fun z ↦ by
        rcases le_total 0 (G z) with hg | hg
        · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hg))]
          exact sub_le_sub_right (Real.exp_le_exp.mpr (abs_le.mp (hbG z)).2) 1
        · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hg)), neg_sub]
          have hlo : Real.exp (-(δ * C_ab)) ≤ Real.exp (G z) :=
            Real.exp_le_exp.mpr (abs_le.mp (hbG z)).1
          have h1 : 1 - Real.exp (-(δ * C_ab)) =
              Real.exp (-(δ * C_ab)) * (Real.exp (δ * C_ab) - 1) := by
            rw [mul_sub, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
          have h2 : Real.exp (-(δ * C_ab)) * (Real.exp (δ * C_ab) - 1) ≤
              Real.exp (δ * C_ab) - 1 :=
            mul_le_of_le_one_left (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hδ0 hC)))
              (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hδ0 hC)))
          linarith
    have hinv_mul : |ZP⁻¹ - ZQ⁻¹| * ZQ = |ZQ - ZP| * ZP⁻¹ := by
      rw [show ZP⁻¹ - ZQ⁻¹ = (ZQ - ZP) / (ZP * ZQ) by field_simp [hZP_pos.ne', hZQ_pos.ne'],
        abs_div, abs_mul, abs_of_pos hZP_pos, abs_of_pos hZQ_pos]
      field_simp [hZP_pos.ne', hZQ_pos.ne']
    rw [show (fun z ↦ (|ZP⁻¹ - ZQ⁻¹| * Real.exp (G z)) * q z) =
        fun z ↦ |ZP⁻¹ - ZQ⁻¹| * (Real.exp (G z) * q z) by ext z; ring,
      integral_const_mul, hq_exp, hinv_mul]
    calc |ZQ - ZP| * ZP⁻¹
        ≤ (2 * (Real.exp (δ * C_ab) - 1) * paperTVDist P Q) * Real.exp (δ * C_ab) :=
          mul_le_mul hZ_diff hZP_inv (inv_nonneg.mpr hZP_pos.le) (by
            have := Real.one_le_exp (mul_nonneg hδ0 hC); have := paperTVDist_nonneg P Q; positivity)
      _ = 2 * (Real.exp (δ * C_ab) * Real.exp (δ * C_ab) - Real.exp (δ * C_ab)) *
            paperTVDist P Q := by ring
      _ = 2 * (Real.exp (2 * δ * C_ab) - Real.exp (δ * C_ab)) * paperTVDist P Q := by
          rw [← Real.exp_add, show δ * C_ab + δ * C_ab = 2 * δ * C_ab by ring]
  have hpt_split : ∀ z, |ZP⁻¹ * Real.exp (G z) * p z - ZQ⁻¹ * Real.exp (G z) * q z| ≤
      (ZP⁻¹ * Real.exp (G z)) * |p z - q z| + (|ZP⁻¹ - ZQ⁻¹| * Real.exp (G z)) * q z := fun z ↦ by
    have hqnn : 0 ≤ q z := ENNReal.toReal_nonneg
    calc |ZP⁻¹ * Real.exp (G z) * p z - ZQ⁻¹ * Real.exp (G z) * q z|
        = |ZP⁻¹ * Real.exp (G z) * (p z - q z) + (ZP⁻¹ - ZQ⁻¹) * Real.exp (G z) * q z| := by
          congr 1; ring
      _ ≤ |ZP⁻¹ * Real.exp (G z) * (p z - q z)| + |(ZP⁻¹ - ZQ⁻¹) * Real.exp (G z) * q z| :=
          abs_add_le _ _
      _ = (ZP⁻¹ * Real.exp (G z)) * |p z - q z| + (|ZP⁻¹ - ZQ⁻¹| * Real.exp (G z)) * q z := by
          simp only [abs_mul, abs_of_pos (inv_pos.mpr hZP_pos), abs_of_pos (Real.exp_pos _),
            abs_of_nonneg hqnn]
  have hcomb : paperTVDist (gibbsTilt P G) (gibbsTilt Q G) ≤
      (2 * Real.exp (2 * δ * C_ab) - Real.exp (δ * C_ab)) * paperTVDist P Q := by
    rw [htv, integral_congr_ae hae]
    have hmono := (integral_mono hint_lhs (hint1.add hint2) hpt_split).trans_eq
      (integral_add hint1 hint2)
    dsimp only [Pi.sub_apply] at hmono; linarith [hmono, add_le_add hterm1 hterm2]
  have hmvt : 2 * Real.exp (2 * δ * C_ab) - Real.exp (δ * C_ab) ≤ 1 + propErrConst C_ab * δ := by
    rcases eq_or_lt_of_le hδ0 with rfl | hδpos
    · norm_num
    · let f : ℝ → ℝ := fun s ↦ 2 * Real.exp (2 * s * C_ab) - Real.exp (s * C_ab)
      let f' : ℝ → ℝ := fun s ↦ 4 * C_ab * Real.exp (2 * s * C_ab) - C_ab * Real.exp (s * C_ab)
      have hf_diff : ∀ s, HasDerivAt f (f' s) s := fun s ↦
        ((((hasDerivAt_id s).const_mul 2).mul_const C_ab).exp.const_mul 2 |>.sub
          (((hasDerivAt_id s).mul_const C_ab).exp)).congr_deriv
          (by dsimp [f']; simp only [mul_one, one_mul]; ring)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hδpos
        (fun s _ ↦ (hf_diff s).continuousAt.continuousWithinAt) (fun s _ ↦ hf_diff s)
      have hfc : f' c ≤ propErrConst C_ab := by
        dsimp [f']; rw [propErrConst_apply]
        have h1 := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [hc.1, hc.2] : 2 * c * C_ab ≤ 2 * C_ab))
          (by positivity : 0 ≤ 4 * C_ab)
        linarith [mul_nonneg hC (Real.exp_pos (c * C_ab)).le]
      have hmul : f δ - f 0 ≤ propErrConst C_ab * δ :=
        (div_le_iff₀ hδpos).mp (by simpa [hslope] using hfc)
      have hf0 : f 0 = 1 := by dsimp [f]; norm_num
      change f δ ≤ 1 + propErrConst C_ab * δ; linarith
  exact hcomb.trans (mul_le_mul_of_nonneg_right hmvt (paperTVDist_nonneg P Q))

/-- **One-step error recursion** (`cor:error_recursion`): combining local truncation and sampling
error propagation yields `ε_{t+δ} ≤ (1 + propErrConst C_ab * δ) ε_t + localErrConst L_ab * δ²`. -/
theorem error_recursion_step {α : Type*} [MeasurableSpace α] (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {G F : α → ℝ}
    (hG : Measurable G) (hF : Measurable F) {M_G C_ab L_ab δ : ℝ}
    (hbG : ∀ z, |G z| ≤ M_G) (hC : 0 ≤ C_ab) (hFb : ∀ z, |F z| ≤ C_ab)
    (hL : 0 ≤ L_ab) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hdiff : ∀ z, |G z - δ * F z| ≤ (1 / 2 : ℝ) * L_ab * δ ^ 2) :
    paperTVDist (gibbsTilt P G) (gibbsTilt Q (fun z ↦ δ * F z)) ≤
      (1 + propErrConst C_ab * δ) * paperTVDist P Q + localErrConst L_ab * δ ^ 2 := by
  have hGbar : Measurable (fun z ↦ δ * F z) := measurable_const.mul hF
  have hbGbar : ∀ z, |δ * F z| ≤ δ * C_ab := fun z ↦ by
    rw [abs_mul, abs_of_nonneg hδ0]; exact mul_le_mul_of_nonneg_left (hFb z) hδ0
  have := isFiniteMeasure_gibbsTilt P hGbar hbGbar
  linarith [paperTVDist_triangle (gibbsTilt P G) (gibbsTilt P fun z ↦ δ * F z)
      (gibbsTilt Q fun z ↦ δ * F z),
    local_truncation_error_tv P hG hGbar hbG hbGbar hL hδ0 hδ1 hdiff,
    propagation_sampling_error_tv P Q hF hC hFb hδ0 hδ1]

/-- Global TV convergence constant `(C_1 / C_2) * (exp C_2 - 1)` when `0 < C_2`, and `C_1`
when `C_2 ≤ 0`. -/
def globalTVConst (C_1 C_2 : ℝ) : ℝ :=
  if 0 < C_2 then (C_1 / C_2) * (Real.exp C_2 - 1) else C_1
/-- Unapplied unfolding identity for `globalTVConst`. -/
theorem globalTVConst_def :
    globalTVConst = fun C_1 C_2 ↦
      if 0 < C_2 then (C_1 / C_2) * (Real.exp C_2 - 1) else C_1 := by rfl
/-- Evaluation formula for `globalTVConst`. -/
@[simp] theorem globalTVConst_apply (C_1 C_2 : ℝ) :
    globalTVConst C_1 C_2 = if 0 < C_2 then (C_1 / C_2) * (Real.exp C_2 - 1) else C_1 := by rfl
/-- Simplification of `globalTVConst C_1 C_2` when `0 < C_2`. -/
theorem globalTVConst_eq_of_pos {C_1 C_2 : ℝ} (hC2 : 0 < C_2) :
    globalTVConst C_1 C_2 = (C_1 / C_2) * (Real.exp C_2 - 1) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hC2 h
/-- Simplification of `globalTVConst C_1 C_2` when `C_2 ≤ 0`. -/
theorem globalTVConst_eq_of_nonpos {C_1 C_2 : ℝ} (hC2 : C_2 ≤ 0) :
    globalTVConst C_1 C_2 = C_1 := ite_eq_right_iff.mpr fun h ↦ absurd h hC2.not_gt
/-- Nonnegativity of `globalTVConst C_1 C_2` for nonnegative constants `C_1, C_2`. -/
theorem globalTVConst_nonneg {C_1 C_2 : ℝ} (hC1 : 0 ≤ C_1) (hC2 : 0 ≤ C_2) :
    0 ≤ globalTVConst C_1 C_2 := by
  by_cases hpos : 0 < C_2
  · rw [globalTVConst_eq_of_pos hpos]
    exact mul_nonneg (div_nonneg hC1 hC2) (sub_nonneg.mpr (Real.one_le_exp hC2))
  · rw [globalTVConst_eq_of_nonpos (le_of_not_gt hpos)]; exact hC1

/-- **Discrete Gronwall TV recursion bound** (`thm:global_tv_convergence` / `rmk:imperfect_init`):
if `0 ≤ ε 0` and `ε (k + 1) ≤ (1 + C_2 * δ) * ε k + C_1 * δ²` with `C_1, C_2, δ ≥ 0`, then
`ε k ≤ exp C_2 * ε 0 + globalTVConst C_1 C_2 * δ` whenever `(k : ℝ) * δ ≤ 1`. -/
theorem error_recursion_iterate {ε : ℕ → ℝ} {C_1 C_2 δ : ℝ} (hC1 : 0 ≤ C_1) (hC2 : 0 ≤ C_2)
    (hδ : 0 ≤ δ) (hε0 : 0 ≤ ε 0)
    (hstep : ∀ k : ℕ, ε (k + 1) ≤ (1 + C_2 * δ) * ε k + C_1 * δ ^ 2)
    {k : ℕ} (hk : (k : ℝ) * δ ≤ 1) :
    ε k ≤ Real.exp C_2 * ε 0 + globalTVConst C_1 C_2 * δ := by
  have h1nn : 0 ≤ 1 + C_2 * δ := by positivity
  rcases eq_or_lt_of_le hC2 with rfl | hC2_pos
  · have hind : ∀ n : ℕ, ε n ≤ ε 0 + (n : ℝ) * (C_1 * δ ^ 2) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        have hs := hstep n; simp only [zero_mul, add_zero, one_mul] at hs; push_cast; linarith
    calc ε k ≤ ε 0 + (k : ℝ) * (C_1 * δ ^ 2) := hind k
      _ = ε 0 + ((k : ℝ) * δ) * (C_1 * δ) := by ring
      _ ≤ ε 0 + 1 * (C_1 * δ) := by gcongr
      _ = Real.exp 0 * ε 0 + globalTVConst C_1 0 * δ := by
          rw [Real.exp_zero, globalTVConst_eq_of_nonpos le_rfl]; ring
  · have hind : ∀ n : ℕ,
        ε n ≤ (1 + C_2 * δ) ^ n * ε 0 + (((1 + C_2 * δ) ^ n - 1) / C_2) * (C_1 * δ) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        have hs := hstep n; have hmul := mul_le_mul_of_nonneg_left ih h1nn
        have halg : (1 + C_2 * δ) * ((1 + C_2 * δ) ^ n * ε 0 +
            (((1 + C_2 * δ) ^ n - 1) / C_2) * (C_1 * δ)) + C_1 * δ ^ 2 =
            (1 + C_2 * δ) ^ (n + 1) * ε 0 +
            (((1 + C_2 * δ) ^ (n + 1) - 1) / C_2) * (C_1 * δ) := by
          field_simp [hC2_pos.ne']; ring
        linarith
    have hpow : (1 + C_2 * δ) ^ k ≤ Real.exp C_2 :=
      (pow_le_pow_left₀ h1nn
        (by linarith [Real.add_one_le_exp (C_2 * δ)] : 1 + C_2 * δ ≤ Real.exp (C_2 * δ)) k).trans
        (by rw [← Real.exp_nat_mul]
            exact Real.exp_le_exp.mpr
              ((by ring : (k : ℝ) * (C_2 * δ) = C_2 * ((k : ℝ) * δ)).trans_le
                ((mul_le_mul_of_nonneg_left hk hC2).trans_eq (mul_one _))))
    have hterm2 : (((1 + C_2 * δ) ^ k - 1) / C_2) * (C_1 * δ) ≤ globalTVConst C_1 C_2 * δ := by
      rw [globalTVConst_eq_of_pos hC2_pos]
      exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (sub_le_sub_right hpow 1) hC2)
        (mul_nonneg hC1 hδ)).trans_eq (by ring)
    exact (hind k).trans (add_le_add (mul_le_mul_of_nonneg_right hpow hε0) hterm2)

/-- Perfect-initialization (`ε 0 = 0`) specialization of `error_recursion_iterate`. -/
theorem error_recursion_iterate_zero {ε : ℕ → ℝ} {C_1 C_2 δ : ℝ} (hC1 : 0 ≤ C_1) (hC2 : 0 ≤ C_2)
    (hδ : 0 ≤ δ) (hε0 : ε 0 = 0)
    (hstep : ∀ k : ℕ, ε (k + 1) ≤ (1 + C_2 * δ) * ε k + C_1 * δ ^ 2)
    {k : ℕ} (hk : (k : ℝ) * δ ≤ 1) :
    ε k ≤ globalTVConst C_1 C_2 * δ := by
  have h := error_recursion_iterate hC1 hC2 hδ hε0.ge hstep hk
  rwa [hε0, mul_zero, zero_add] at h

end ErrorRecursion

/-! ### 3. Gaussian bridge stochastic environment, stability, and boundary singularity -/

section GaussianBridge

/-- Analytical Gaussian-bridge conditional vector field
`v_s(z | x, y) = (y - x) + ((1 - 2s) / (2s(1-s))) (z - ((1-s) x + s y))`. -/
def bridgeCondVel {d : ℕ} (s : ℝ) (z : Euclid d) (xy : Euclid d × Euclid d) : Euclid d :=
  (xy.2 - xy.1) + ((1 - 2 * s) / (2 * s * (1 - s))) • (z - ((1 - s) • xy.1 + s • xy.2))
/-- Unapplied unfolding identity for `bridgeCondVel`. -/
theorem bridgeCondVel_def {d : ℕ} :
    @bridgeCondVel d = fun s z xy ↦
      (xy.2 - xy.1) + ((1 - 2 * s) / (2 * s * (1 - s))) • (z - ((1 - s) • xy.1 + s • xy.2)) := by
  rfl
/-- Evaluation formula for `bridgeCondVel`. -/
@[simp] theorem bridgeCondVel_apply {d : ℕ} (s : ℝ) (z : Euclid d) (xy : Euclid d × Euclid d) :
    bridgeCondVel s z xy =
      (xy.2 - xy.1) + ((1 - 2 * s) / (2 * s * (1 - s))) • (z - ((1 - s) • xy.1 + s • xy.2)) := by
  rfl

/-- Spatial continuity of `bridgeCondVel s` in `(z, xy)` for any fixed `s : ℝ`. -/
theorem continuous_bridgeCondVel_spatial {d : ℕ} (s : ℝ) :
    Continuous (fun p : Euclid d × (Euclid d × Euclid d) ↦ bridgeCondVel s p.1 p.2) := by
  simp_rw [bridgeCondVel_apply]; fun_prop

/-- Joint continuity of `bridgeCondVel` on `(0, 1) × ℝ^d × (ℝ^d × ℝ^d)`. -/
theorem continuousOn_bridgeCondVel {d : ℕ} :
    ContinuousOn (fun p : ℝ × Euclid d × (Euclid d × Euclid d) ↦
      bridgeCondVel p.1 p.2.1 p.2.2) (Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ) := by
  simp_rw [bridgeCondVel_apply]
  have hdiff_xy : Continuous fun p : ℝ × Euclid d × (Euclid d × Euclid d) ↦ p.2.2.2 - p.2.2.1 :=
    (continuous_snd.comp (continuous_snd.comp continuous_snd)).sub
      (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hnum : Continuous fun p : ℝ × Euclid d × (Euclid d × Euclid d) ↦ 1 - 2 * p.1 :=
    continuous_const.sub (continuous_const.mul continuous_fst)
  have hden : Continuous fun p : ℝ × Euclid d × (Euclid d × Euclid d) ↦ 2 * p.1 * (1 - p.1) :=
    (continuous_const.mul continuous_fst).mul (continuous_const.sub continuous_fst)
  have hvec : Continuous fun p : ℝ × Euclid d × (Euclid d × Euclid d) ↦
      p.2.1 - ((1 - p.1) • p.2.2.1 + p.1 • p.2.2.2) :=
    (continuous_fst.comp continuous_snd).sub
      (((continuous_const.sub continuous_fst).smul
        (continuous_fst.comp (continuous_snd.comp continuous_snd))).add
        (continuous_fst.smul (continuous_snd.comp (continuous_snd.comp continuous_snd))))
  exact hdiff_xy.continuousOn.add
    ((hnum.continuousOn.div hden.continuousOn fun p hp ↦ by
      have h1 : 0 < p.1 := hp.1.1; have h2 : 0 < 1 - p.1 := sub_pos.mpr hp.1.2; positivity).smul
      hvec.continuousOn)

/-- Gaussian bridge transition density
`p_s(z | x, y) = (2π σ² s (1 - s))^(-d/2) exp(-‖z - ((1-s)x + s y)‖² / (2 σ² s (1-s)))`. -/
def gaussianBridgeDensity (d : ℕ) (σ s : ℝ) (z : Euclid d) (xy : Euclid d × Euclid d) : ℝ :=
  (2 * Real.pi * σ ^ 2 * s * (1 - s)) ^ (-(d : ℝ) / 2) *
    Real.exp (-(‖z - ((1 - s) • xy.1 + s • xy.2)‖ ^ 2) / (2 * σ ^ 2 * s * (1 - s)))
/-- Unapplied unfolding identity for `gaussianBridgeDensity`. -/
theorem gaussianBridgeDensity_def (d : ℕ) :
    gaussianBridgeDensity d = fun σ s z xy ↦
      (2 * Real.pi * σ ^ 2 * s * (1 - s)) ^ (-(d : ℝ) / 2) *
        Real.exp (-(‖z - ((1 - s) • xy.1 + s • xy.2)‖ ^ 2) / (2 * σ ^ 2 * s * (1 - s))) := by
  rfl
/-- Evaluation formula for `gaussianBridgeDensity`. -/
@[simp] theorem gaussianBridgeDensity_apply (d : ℕ) (σ s : ℝ) (z : Euclid d)
    (xy : Euclid d × Euclid d) :
    gaussianBridgeDensity d σ s z xy =
      (2 * Real.pi * σ ^ 2 * s * (1 - s)) ^ (-(d : ℝ) / 2) *
        Real.exp (-(‖z - ((1 - s) • xy.1 + s • xy.2)‖ ^ 2) / (2 * σ ^ 2 * s * (1 - s))) := by
  rfl

private lemma gaussianBridgeDensity_eq_heatKernel (d : ℕ) (σ s : ℝ) (z : Euclid d)
    (xy : Euclid d × Euclid d) :
    gaussianBridgeDensity d σ s z xy =
      TauCeti.heatKernel (σ ^ 2 * s * (1 - s) / 2) (z - ((1 - s) • xy.1 + s • xy.2)) := by
  rw [gaussianBridgeDensity_apply, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]
  congr 2 <;> ring

/-- Strict positivity of `gaussianBridgeDensity d σ s z xy` for `σ > 0` and `s ∈ (0, 1)`. -/
theorem gaussianBridgeDensity_pos {d : ℕ} {σ s : ℝ} (hσ : 0 < σ) (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (z : Euclid d) (xy : Euclid d × Euclid d) : 0 < gaussianBridgeDensity d σ s z xy := by
  rw [gaussianBridgeDensity_eq_heatKernel]
  exact TauCeti.heatKernel_pos (by have := hs.1; have := sub_pos.mpr hs.2; positivity) _

/-- Nonnegativity of `gaussianBridgeDensity d σ s z xy` for all `σ : ℝ` and `s ∈ [0, 1]`. -/
theorem gaussianBridgeDensity_nonneg {d : ℕ} {σ s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (z : Euclid d) (xy : Euclid d × Euclid d) : 0 ≤ gaussianBridgeDensity d σ s z xy := by
  rw [gaussianBridgeDensity_apply]
  have h1 : 0 ≤ 2 * Real.pi * σ ^ 2 * s * (1 - s) := by
    have := hs.1; have := sub_nonneg.mpr hs.2; positivity
  exact mul_nonneg (Real.rpow_nonneg h1 _) (Real.exp_pos _).le

/-- Spatial continuity of `gaussianBridgeDensity d σ s` in `(z, xy)` for fixed `σ, s`. -/
theorem continuous_gaussianBridgeDensity_spatial (d : ℕ) (σ s : ℝ) :
    Continuous (fun p : Euclid d × (Euclid d × Euclid d) ↦
      gaussianBridgeDensity d σ s p.1 p.2) := by
  simp_rw [gaussianBridgeDensity_apply]; fun_prop

/-- Joint continuity of `gaussianBridgeDensity d` on `((0, ∞) × (0, 1)) × ℝ^d × (ℝ^d × ℝ^d)`. -/
theorem continuousOn_gaussianBridgeDensity (d : ℕ) :
    ContinuousOn (fun p : (ℝ × ℝ) × Euclid d × (Euclid d × Euclid d) ↦
      gaussianBridgeDensity d p.1.1 p.1.2 p.2.1 p.2.2)
      ((Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1) ×ˢ Set.univ) := by
  simp_rw [gaussianBridgeDensity_apply]
  refine ((Continuous.continuousOn (by fun_prop)).rpow_const fun p hp ↦ Or.inl ?_).mul
    (Real.continuous_exp.comp_continuousOn ((Continuous.continuousOn (by fun_prop)).div
      (Continuous.continuousOn (by fun_prop)) fun p hp ↦ ?_))
  · have h1 : 0 < p.1.1 := hp.1.1; have h2 : 0 < p.1.2 := hp.1.2.1
    have h3 : 0 < 1 - p.1.2 := sub_pos.mpr hp.1.2.2; positivity
  · have h1 : 0 < p.1.1 := hp.1.1; have h2 : 0 < p.1.2 := hp.1.2.1
    have h3 : 0 < 1 - p.1.2 := sub_pos.mpr hp.1.2.2; positivity

/-- Pointwise upper bound `(2π σ² s (1 - s))^(-d/2)` for the Gaussian bridge transition density. -/
def gaussianBridgeSup (d : ℕ) (σ s : ℝ) : ℝ :=
  (2 * Real.pi * σ ^ 2 * s * (1 - s)) ^ (-(d : ℝ) / 2)
/-- Unapplied unfolding identity for `gaussianBridgeSup`. -/
theorem gaussianBridgeSup_def (d : ℕ) :
    gaussianBridgeSup d = fun σ s ↦ (2 * Real.pi * σ ^ 2 * s * (1 - s)) ^ (-(d : ℝ) / 2) := by
  rfl
/-- Evaluation formula for `gaussianBridgeSup`. -/
@[simp] theorem gaussianBridgeSup_apply (d : ℕ) (σ s : ℝ) :
    gaussianBridgeSup d σ s = (2 * Real.pi * σ ^ 2 * s * (1 - s)) ^ (-(d : ℝ) / 2) := by rfl

/-- Strict positivity of `gaussianBridgeSup d σ s` for `σ > 0` and `s ∈ (0, 1)`. -/
theorem gaussianBridgeSup_pos {d : ℕ} {σ s : ℝ} (hσ : 0 < σ) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    0 < gaussianBridgeSup d σ s := by
  rw [gaussianBridgeSup_apply]; have := hs.1; have := sub_pos.mpr hs.2; positivity

/-- Pointwise upper bound `gaussianBridgeDensity d σ s z xy ≤ gaussianBridgeSup d σ s`. -/
theorem gaussianBridgeDensity_le_sup {d : ℕ} {σ s : ℝ} (hσ : 0 < σ)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (z : Euclid d) (xy : Euclid d × Euclid d) :
    gaussianBridgeDensity d σ s z xy ≤ gaussianBridgeSup d σ s := by
  rw [gaussianBridgeDensity_apply, gaussianBridgeSup_apply]
  have := hs.1; have := sub_pos.mpr hs.2
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

/-- Integrability of `z ↦ gaussianBridgeDensity d σ s z xy` over `Euclid d`. -/
theorem integrable_gaussianBridgeDensity {d : ℕ} {σ s : ℝ} (hσ : 0 < σ)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (xy : Euclid d × Euclid d) :
    Integrable (fun z ↦ gaussianBridgeDensity d σ s z xy) := by
  have ht : 0 < σ ^ 2 * s * (1 - s) / 2 := by
    have := hs.1; have := sub_pos.mpr hs.2; positivity
  simp_rw [gaussianBridgeDensity_eq_heatKernel]
  exact (TauCeti.integrable_heatKernel ht).comp_sub_right _

/-- Unit mass normalization `∫ z, gaussianBridgeDensity d σ s z xy = 1`. -/
theorem integral_gaussianBridgeDensity_eq_one {d : ℕ} {σ s : ℝ} (hσ : 0 < σ)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (xy : Euclid d × Euclid d) :
    ∫ z, gaussianBridgeDensity d σ s z xy = 1 := by
  have ht : 0 < σ ^ 2 * s * (1 - s) / 2 := by
    have := hs.1; have := sub_pos.mpr hs.2; positivity
  simp_rw [gaussianBridgeDensity_eq_heatKernel]
  rw [integral_sub_right_eq_self _ ((1 - s) • xy.1 + s • xy.2)]
  exact TauCeti.integral_heatKernel ht

/-- Uniform upper bound `C_v(s) = diam(Ω) + (|1 - 2s| / (2s(1-s))) * diam(Ω)` on
`‖bridgeCondVel s z (x, y)‖` over `Ω.carrier`. -/
def bridgeVelSupBound {d : ℕ} (Ω : CompactStateSpace d) (s : ℝ) : ℝ :=
  Ω.diam + |1 - 2 * s| / (2 * s * (1 - s)) * Ω.diam
/-- Unapplied unfolding identity for `bridgeVelSupBound`. -/
theorem bridgeVelSupBound_def {d : ℕ} (Ω : CompactStateSpace d) :
    bridgeVelSupBound Ω = fun s ↦ Ω.diam + |1 - 2 * s| / (2 * s * (1 - s)) * Ω.diam := by rfl
/-- Evaluation formula for `bridgeVelSupBound`. -/
@[simp] theorem bridgeVelSupBound_apply {d : ℕ} (Ω : CompactStateSpace d) (s : ℝ) :
    bridgeVelSupBound Ω s = Ω.diam + |1 - 2 * s| / (2 * s * (1 - s)) * Ω.diam := by rfl

/-- Nonnegativity of `bridgeVelSupBound Ω s` for `s ∈ [0, 1]`. -/
theorem bridgeVelSupBound_nonneg {d : ℕ} (Ω : CompactStateSpace d) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ bridgeVelSupBound Ω s := by
  rw [bridgeVelSupBound_apply]
  have hdiam : 0 ≤ Ω.diam := Metric.diam_nonneg
  have := hs.1; have := sub_nonneg.mpr hs.2; positivity

/-- Uniform bound `‖bridgeCondVel s z (x, y)‖ ≤ bridgeVelSupBound Ω s` for `s ∈ [0, 1]` and
`x, y, z ∈ Ω.carrier`. -/
theorem norm_bridgeCondVel_le {d : ℕ} (Ω : CompactStateSpace d) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) {z x y : Euclid d} (hz : z ∈ Ω.carrier)
    (hx : x ∈ Ω.carrier) (hy : y ∈ Ω.carrier) :
    ‖bridgeCondVel s z (x, y)‖ ≤ bridgeVelSupBound Ω s := by
  rw [bridgeCondVel_apply, bridgeVelSupBound_apply]
  have hm := Ω.convex hx hy (sub_nonneg.mpr hs.2) hs.1 (by ring)
  have h1 : ‖y - x‖ ≤ Ω.diam := by rw [← dist_eq_norm]; exact Ω.dist_le_diam hy hx
  have h2 : ‖z - ((1 - s) • x + s • y)‖ ≤ Ω.diam := by
    rw [← dist_eq_norm]; exact Ω.dist_le_diam hz hm
  have hden : 0 ≤ 2 * s * (1 - s) := by
    have := hs.1; have := sub_nonneg.mpr hs.2; positivity
  calc ‖(y - x) + ((1 - 2 * s) / (2 * s * (1 - s))) • (z - ((1 - s) • x + s • y))‖
      ≤ ‖y - x‖ + ‖((1 - 2 * s) / (2 * s * (1 - s))) • (z - ((1 - s) • x + s • y))‖ :=
        norm_add_le _ _
    _ = ‖y - x‖ + |1 - 2 * s| / (2 * s * (1 - s)) * ‖z - ((1 - s) • x + s • y)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg hden]
    _ ≤ Ω.diam + |1 - 2 * s| / (2 * s * (1 - s)) * Ω.diam :=
        add_le_add h1 (mul_le_mul_of_nonneg_left h2 (div_nonneg (abs_nonneg _) hden))

/-- Uniform positive lower bound `p_min(s)` on `gaussianBridgeDensity d σ s` over `Ω.carrier`. -/
def gaussianBridgeMin {d : ℕ} (Ω : CompactStateSpace d) (σ s : ℝ) : ℝ :=
  (2 * Real.pi * σ ^ 2 * s * (1 - s)) ^ (-(d : ℝ) / 2) *
    Real.exp (-(Ω.diam ^ 2) / (2 * σ ^ 2 * s * (1 - s)))
/-- Unapplied unfolding identity for `gaussianBridgeMin`. -/
theorem gaussianBridgeMin_def {d : ℕ} (Ω : CompactStateSpace d) :
    gaussianBridgeMin Ω = fun σ s ↦
      (2 * Real.pi * σ ^ 2 * s * (1 - s)) ^ (-(d : ℝ) / 2) *
        Real.exp (-(Ω.diam ^ 2) / (2 * σ ^ 2 * s * (1 - s))) := by rfl
/-- Evaluation formula for `gaussianBridgeMin`. -/
@[simp] theorem gaussianBridgeMin_apply {d : ℕ} (Ω : CompactStateSpace d) (σ s : ℝ) :
    gaussianBridgeMin Ω σ s =
      (2 * Real.pi * σ ^ 2 * s * (1 - s)) ^ (-(d : ℝ) / 2) *
        Real.exp (-(Ω.diam ^ 2) / (2 * σ ^ 2 * s * (1 - s))) := by rfl

/-- Strict positivity of `gaussianBridgeMin Ω σ s` for `σ > 0` and `s ∈ (0, 1)`. -/
theorem gaussianBridgeMin_pos {d : ℕ} (Ω : CompactStateSpace d) {σ s : ℝ} (hσ : 0 < σ)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) : 0 < gaussianBridgeMin Ω σ s := by
  rw [gaussianBridgeMin_apply]; have := hs.1; have := sub_pos.mpr hs.2; positivity

/-- Pointwise density lower bound `gaussianBridgeMin Ω σ s ≤ gaussianBridgeDensity d σ s z xy`
for `σ > 0`, `s ∈ (0, 1)`, `z ∈ Ω.carrier`, `xy ∈ Ω.carrier ×ˢ Ω.carrier`. -/
theorem gaussianBridgeMin_le {d : ℕ} (Ω : CompactStateSpace d) {σ s : ℝ} (hσ : 0 < σ)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) {z : Euclid d} (hz : z ∈ Ω.carrier)
    {xy : Euclid d × Euclid d} (hxy : xy ∈ Ω.carrier ×ˢ Ω.carrier) :
    gaussianBridgeMin Ω σ s ≤ gaussianBridgeDensity d σ s z xy := by
  rw [gaussianBridgeMin_apply, gaussianBridgeDensity_apply]
  have hm := Ω.convex hxy.1 hxy.2 (sub_nonneg.mpr hs.2.le) hs.1.le (by ring)
  have hsq : ‖z - ((1 - s) • xy.1 + s • xy.2)‖ ^ 2 ≤ Ω.diam ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (by rw [← dist_eq_norm]; exact Ω.dist_le_diam hz hm) 2
  have := hs.1; have := sub_pos.mpr hs.2
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity))) (by positivity)

/-- Marginalized density lower bound `gaussianBridgeMin Ω σ s ≤ bridgeDen π 1 p_s z` for ANY
probability coupling `π` supported on `Ω.carrier ×ˢ Ω.carrier`. -/
theorem gaussianBridgeMin_le_bridgeDen {d : ℕ} (Ω : CompactStateSpace d)
    (π : Measure (Euclid d × Euclid d)) [IsProbabilityMeasure π]
    (hπ : π (Ω.carrier ×ˢ Ω.carrier)ᶜ = 0) {σ s : ℝ} (hσ : 0 < σ)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) {z : Euclid d} (hz : z ∈ Ω.carrier) :
    gaussianBridgeMin Ω σ s ≤ bridgeDen π (fun _ ↦ 1) (gaussianBridgeDensity d σ s) z := by
  rw [bridgeDen_def]
  have hint : Integrable (fun xy ↦ (1 : ℝ) * gaussianBridgeDensity d σ s z xy) π := by
    refine Integrable.of_bound ((continuous_const.mul ((continuous_gaussianBridgeDensity_spatial d σ
      s).comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
      (gaussianBridgeSup d σ s) (ae_of_all π fun xy ↦ ?_)
    rw [one_mul, Real.norm_eq_abs, abs_of_pos (gaussianBridgeDensity_pos hσ hs z xy)]
    exact gaussianBridgeDensity_le_sup hσ hs z xy
  calc gaussianBridgeMin Ω σ s = ∫ _xy, gaussianBridgeMin Ω σ s ∂π := by simp
    _ ≤ ∫ xy, (1 : ℝ) * gaussianBridgeDensity d σ s z xy ∂π :=
        integral_mono_ae (integrable_const _) hint ((ae_iff.mpr hπ).mono fun xy hxy ↦ by
          simpa only [one_mul] using gaussianBridgeMin_le Ω hσ hs hz hxy)

/-- Bundled Gaussian bridge environment bounds (`lem:beta_environment_regularity`). -/
theorem beta_environment_bounds {d : ℕ} (Ω : CompactStateSpace d)
    (π : Measure (Euclid d × Euclid d)) [IsProbabilityMeasure π]
    (hπ : π (Ω.carrier ×ˢ Ω.carrier)ᶜ = 0) {σ s : ℝ} (hσ : 0 < σ)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ bridgeVelSupBound Ω s ∧
    0 < gaussianBridgeMin Ω σ s ∧
    (∀ z ∈ Ω.carrier, ∀ xy ∈ Ω.carrier ×ˢ Ω.carrier,
      ‖bridgeCondVel s z xy‖ ≤ bridgeVelSupBound Ω s ∧
      gaussianBridgeMin Ω σ s ≤ gaussianBridgeDensity d σ s z xy ∧
      gaussianBridgeDensity d σ s z xy ≤ gaussianBridgeSup d σ s) ∧
    (∀ z ∈ Ω.carrier,
      gaussianBridgeMin Ω σ s ≤ bridgeDen π (fun _ ↦ 1) (gaussianBridgeDensity d σ s) z) :=
  ⟨bridgeVelSupBound_nonneg Ω (Ioo_subset_Icc_self hs), gaussianBridgeMin_pos Ω hσ hs,
    fun z hz xy hxy ↦ ⟨norm_bridgeCondVel_le Ω (Ioo_subset_Icc_self hs) hz hxy.1 hxy.2,
      gaussianBridgeMin_le Ω hσ hs hz hxy, gaussianBridgeDensity_le_sup hσ hs z xy⟩,
    fun _ hz ↦ gaussianBridgeMin_le_bridgeDen Ω π hπ hσ hs hz⟩

/-- Centered isotropic Gaussian noise distribution `𝒩(0, σ² I_d)` on `Euclid d`. -/
def gaussianNoiseMeasure (d : ℕ) (σ : ℝ) : Measure (Euclid d) :=
  (Measure.pi fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ ^ 2))).map
    (WithLp.equiv 2 (Fin d → ℝ)).symm
/-- Unfolding identity for `gaussianNoiseMeasure`. -/
theorem gaussianNoiseMeasure_def (d : ℕ) (σ : ℝ) :
    gaussianNoiseMeasure d σ =
      (Measure.pi fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ ^ 2))).map
        (WithLp.equiv 2 (Fin d → ℝ)).symm := by rfl
/-- Evaluation formula for `gaussianNoiseMeasure` on a set `s`. -/
@[simp] theorem gaussianNoiseMeasure_apply (d : ℕ) (σ : ℝ) (s : Set (Euclid d)) :
    gaussianNoiseMeasure d σ s =
      (Measure.pi fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ ^ 2))).map
        (WithLp.equiv 2 (Fin d → ℝ)).symm s := by rfl

/-- `gaussianNoiseMeasure d σ` is a probability measure for all `d` and `σ`. -/
instance instIsProbabilityMeasureGaussianNoiseMeasure (d : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (gaussianNoiseMeasure d σ) := by
  refine ⟨?_⟩
  rw [gaussianNoiseMeasure_apply, WithLp.equiv_symm_apply,
    Measure.map_apply (WithLp.measurable_toLp 2 _) MeasurableSet.univ,
    Set.preimage_univ, Measure.pi_univ]
  simp

/-- Finite first moment `Integrable id (gaussianNoiseMeasure d σ)`. -/
theorem integrable_id_gaussianNoiseMeasure (d : ℕ) (σ : ℝ) :
    Integrable (id : Euclid d → Euclid d) (gaussianNoiseMeasure d σ) := by
  let v : ℝ≥0 := Real.toNNReal (σ ^ 2)
  set ν : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 v
  rw [gaussianNoiseMeasure_def, WithLp.equiv_symm_apply,
    integrable_map_measure aestronglyMeasurable_id (WithLp.measurable_toLp 2 _).aemeasurable]
  have hnorm_le : ∀ x : Fin d → ℝ, ‖WithLp.toLp 2 x‖ ≤ ∑ i : Fin d, |x i| := fun x ↦ by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
      sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [WithLp.ofLp_toLp, Real.norm_eq_abs, sq]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j))
      (Finset.mem_univ i)) (abs_nonneg _)
  have hcoord : ∀ i : Fin d, Integrable (fun x : Fin d → ℝ ↦ |x i|) ν := fun i ↦
    (measurePreserving_eval (fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 v)
      i).integrable_comp_of_integrable (TauCeti.Probability.integrable_abs_gaussianReal 0 v)
  exact (integrable_finsetSum Finset.univ fun i _ ↦ hcoord i).mono
    (WithLp.measurable_toLp 2 _).aestronglyMeasurable
    (ae_of_all ν fun x ↦ (hnorm_le x).trans (le_abs_self _))

/-- **Stochastic interpolant `L¹` integrability and conditional velocity identification**
(`lem:beta_environment_regularity`): under `π.prod (gaussianNoiseMeasure d σ)` (`s ∈ (0, 1)`, `π`
supported on `Ω.carrier ×ˢ Ω.carrier`), `İ_s` is `Integrable` and conditioning on `I_s = z` gives
`bridgeCondVel s z xy`. -/
theorem bridge_vel_integrable_and_condExp {d : ℕ} (Ω : CompactStateSpace d)
    (π : Measure (Euclid d × Euclid d)) [IsProbabilityMeasure π]
    (hπ : π (Ω.carrier ×ˢ Ω.carrier)ᶜ = 0) (σ s : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    Integrable (fun p : (Euclid d × Euclid d) × Euclid d ↦
        (p.1.2 - p.1.1) + ((1 - 2 * s) / (2 * Real.sqrt (s * (1 - s)))) • p.2)
      (π.prod (gaussianNoiseMeasure d σ)) ∧
    ∀ z : Euclid d, ∀ xy : Euclid d × Euclid d,
      (xy.2 - xy.1) + ((1 - 2 * s) / (2 * Real.sqrt (s * (1 - s)))) •
        ((Real.sqrt (s * (1 - s)))⁻¹ • (z - ((1 - s) • xy.1 + s • xy.2))) =
        bridgeCondVel s z xy := by
  refine ⟨?_, fun z xy ↦ ?_⟩
  · have hxy_int : Integrable (fun xy : Euclid d × Euclid d ↦ xy.2 - xy.1) π := by
      refine Integrable.of_bound (continuous_snd.sub continuous_fst).aestronglyMeasurable Ω.diam ?_
      filter_upwards [(ae_iff.mpr hπ)] with xy hxy
      rw [← dist_eq_norm]; exact Ω.dist_le_diam hxy.2 hxy.1
    have h2 : Integrable (fun p : (Euclid d × Euclid d) × Euclid d ↦ p.2)
        (π.prod (gaussianNoiseMeasure d σ)) := (integrable_id_gaussianNoiseMeasure d σ).comp_snd π
    exact (hxy_int.comp_fst _).add (h2.smul ((1 - 2 * s) / (2 * Real.sqrt (s * (1 - s)))))
  · rw [bridgeCondVel_apply, smul_smul]; congr 2
    have hpos : 0 < s * (1 - s) := mul_pos hs.1 (sub_pos.mpr hs.2)
    have hne : Real.sqrt (s * (1 - s)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    calc ((1 - 2 * s) / (2 * Real.sqrt (s * (1 - s)))) * (Real.sqrt (s * (1 - s)))⁻¹
        = (1 - 2 * s) / (2 * (Real.sqrt (s * (1 - s)) * Real.sqrt (s * (1 - s)))) := by
          field_simp [hne]
      _ = (1 - 2 * s) / (2 * s * (1 - s)) := by rw [Real.mul_self_sqrt hpos.le]; ring

private lemma integrable_exp_bridge_smul {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : CompactStateSpace d) (π : Measure (Euclid d × Euclid d)) [IsProbabilityMeasure π]
    (hπ : π (Ω.carrier ×ˢ Ω.carrier)ᶜ = 0) {G : Euclid d × Euclid d → ℝ} (hG : Measurable G)
    {M σ s B : ℝ} (hGb : ∀ xy ∈ Ω.carrier ×ˢ Ω.carrier, |G xy| ≤ M)
    (hσ : 0 < σ) (hs : s ∈ Set.Ioo (0 : ℝ) 1) (z : Euclid d)
    {f : Euclid d × Euclid d → E} (hf : Continuous f)
    (hfb : ∀ xy ∈ Ω.carrier ×ˢ Ω.carrier, ‖f xy‖ ≤ B) :
    Integrable (fun xy ↦ (Real.exp (G xy) * gaussianBridgeDensity d σ s z xy) • f xy) π := by
  have hp_meas : Measurable (fun xy ↦ gaussianBridgeDensity d σ s z xy) :=
    ((continuous_gaussianBridgeDensity_spatial d σ s).comp
      (continuous_const.prodMk continuous_id)).measurable
  have hp_sup := gaussianBridgeSup_pos (d := d) hσ hs
  refine Integrable.of_bound
    ((hG.exp.mul hp_meas).aestronglyMeasurable.smul hf.aestronglyMeasurable)
    (Real.exp M * gaussianBridgeSup d σ s * B) ((ae_iff.mpr hπ).mono fun xy hxy ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_pos (mul_pos (Real.exp_pos _) (gaussianBridgeDensity_pos hσ hs z xy))]
  exact mul_le_mul (mul_le_mul (Real.exp_le_exp.mpr (abs_le.mp (hGb xy hxy)).2)
    (gaussianBridgeDensity_le_sup hσ hs z xy) (gaussianBridgeDensity_pos hσ hs z xy).le
    (Real.exp_pos M).le) (hfb xy hxy) (norm_nonneg _)
    (mul_nonneg (Real.exp_pos M).le hp_sup.le)

private lemma bridge_exp_smul_diff_le {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : CompactStateSpace d) (π₁ π₂ : Measure (Euclid d × Euclid d))
    [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    (hπ₁ : π₁ (Ω.carrier ×ˢ Ω.carrier)ᶜ = 0) (hπ₂ : π₂ (Ω.carrier ×ˢ Ω.carrier)ᶜ = 0)
    {G₁ G₂ : Euclid d × Euclid d → ℝ} (hG₁ : Measurable G₁) (hG₂ : Measurable G₂)
    {M η_w σ s B : ℝ} (hB : 0 ≤ B) (hη : 0 ≤ η_w)
    (hGb₁ : ∀ xy ∈ Ω.carrier ×ˢ Ω.carrier, |G₁ xy| ≤ M)
    (hGb₂ : ∀ xy ∈ Ω.carrier ×ˢ Ω.carrier, |G₂ xy| ≤ M)
    (hdiff : ∀ xy ∈ Ω.carrier ×ˢ Ω.carrier, |G₁ xy - G₂ xy| ≤ η_w)
    (hσ : 0 < σ) (hs : s ∈ Set.Ioo (0 : ℝ) 1) (z : Euclid d)
    {f : Euclid d × Euclid d → E} (hf : Continuous f)
    (hfb : ∀ xy ∈ Ω.carrier ×ˢ Ω.carrier, ‖f xy‖ ≤ B) :
    ‖∫ xy, (Real.exp (G₁ xy) * gaussianBridgeDensity d σ s z xy) • f xy ∂π₁ -
      ∫ xy, (Real.exp (G₂ xy) * gaussianBridgeDensity d σ s z xy) • f xy ∂π₂‖ ≤
      Real.exp M * gaussianBridgeSup d σ s * B * η_w +
        2 * (Real.exp M * gaussianBridgeSup d σ s * B) * paperTVDist π₁ π₂ := by
  classical
  have hp_sup := gaussianBridgeSup_pos (d := d) hσ hs
  have hint₁ := integrable_exp_bridge_smul Ω π₁ hπ₁ hG₁ hGb₁ hσ hs z hf hfb
  have hint₁₂ := integrable_exp_bridge_smul Ω π₁ hπ₁ hG₂ hGb₂ hσ hs z hf hfb
  have hw : ‖∫ xy, (Real.exp (G₁ xy) * gaussianBridgeDensity d σ s z xy) • f xy ∂π₁ -
      ∫ xy, (Real.exp (G₂ xy) * gaussianBridgeDensity d σ s z xy) • f xy ∂π₁‖ ≤
      Real.exp M * gaussianBridgeSup d σ s * B * η_w := by
    rw [← integral_sub hint₁ hint₁₂]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae (hint₁.sub hint₁₂).norm
      (integrable_const _) ((ae_iff.mpr hπ₁).mono fun xy hxy ↦ ?_)).trans_eq
      (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]))
    dsimp only [Pi.sub_apply]
    rw [← sub_smul, ← sub_mul, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (gaussianBridgeDensity_pos hσ hs z xy)]
    have hw_d := (abs_exp_sub_exp_le_of_abs_le (hGb₁ xy hxy) (hGb₂ xy hxy)).trans
      (mul_le_mul_of_nonneg_left (hdiff xy hxy) (Real.exp_pos M).le)
    have h1 := mul_le_mul hw_d (gaussianBridgeDensity_le_sup hσ hs z xy)
      (gaussianBridgeDensity_pos hσ hs z xy).le (mul_nonneg (Real.exp_pos M).le hη)
    exact (mul_le_mul h1 (hfb xy hxy) (norm_nonneg _)
      (mul_nonneg (mul_nonneg (Real.exp_pos M).le hη) hp_sup.le)).trans_eq (by ring)
  have htv : ‖∫ xy, (Real.exp (G₂ xy) * gaussianBridgeDensity d σ s z xy) • f xy ∂π₁ -
      ∫ xy, (Real.exp (G₂ xy) * gaussianBridgeDensity d σ s z xy) • f xy ∂π₂‖ ≤
      2 * (Real.exp M * gaussianBridgeSup d σ s * B) * paperTVDist π₁ π₂ := by
    let S := Ω.carrier ×ˢ Ω.carrier
    have hS : MeasurableSet S := Ω.measurableSet.prod Ω.measurableSet
    let g : Euclid d × Euclid d → E := fun xy ↦
      (Real.exp (G₂ xy) * gaussianBridgeDensity d σ s z xy) • f xy
    have hg_meas : ∀ R : Measure (Euclid d × Euclid d), AEStronglyMeasurable g R := fun R ↦
      (hG₂.exp.mul ((continuous_gaussianBridgeDensity_spatial d σ s).comp
        (continuous_const.prodMk continuous_id)).measurable).aestronglyMeasurable.smul
        hf.aestronglyMeasurable
    have hgb : ∀ xy, ‖S.indicator g xy‖ ≤ Real.exp M * gaussianBridgeSup d σ s * B := fun xy ↦ by
      rw [Set.indicator_apply]; split_ifs with h
      · dsimp [g]; rw [norm_smul, Real.norm_eq_abs,
          abs_of_pos (mul_pos (Real.exp_pos _) (gaussianBridgeDensity_pos hσ hs z xy))]
        exact mul_le_mul (mul_le_mul (Real.exp_le_exp.mpr (abs_le.mp (hGb₂ xy h)).2)
          (gaussianBridgeDensity_le_sup hσ hs z xy) (gaussianBridgeDensity_pos hσ hs z xy).le
          (Real.exp_pos M).le) (hfb xy h) (norm_nonneg _) (mul_nonneg (Real.exp_pos M).le hp_sup.le)
      · rw [norm_zero]; exact mul_nonneg (mul_nonneg (Real.exp_pos M).le hp_sup.le) hB
    rw [integral_congr_ae ((ae_iff.mpr hπ₁).mono fun xy hxy ↦ (Set.indicator_of_mem hxy g).symm),
      integral_congr_ae ((ae_iff.mpr hπ₂).mono fun xy hxy ↦ (Set.indicator_of_mem hxy g).symm)]
    exact norm_integral_sub_le_two_mul_paperTVDist π₁ π₂ ((hg_meas π₁).indicator hS)
      ((hg_meas π₂).indicator hS) hgb
  calc ‖∫ xy, (Real.exp (G₁ xy) * gaussianBridgeDensity d σ s z xy) • f xy ∂π₁ -
        ∫ xy, (Real.exp (G₂ xy) * gaussianBridgeDensity d σ s z xy) • f xy ∂π₂‖
      = ‖(∫ xy, (Real.exp (G₁ xy) * gaussianBridgeDensity d σ s z xy) • f xy ∂π₁ -
          ∫ xy, (Real.exp (G₂ xy) * gaussianBridgeDensity d σ s z xy) • f xy ∂π₁) +
          (∫ xy, (Real.exp (G₂ xy) * gaussianBridgeDensity d σ s z xy) • f xy ∂π₁ -
          ∫ xy, (Real.exp (G₂ xy) * gaussianBridgeDensity d σ s z xy) • f xy ∂π₂)‖ := by
        congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hw htv)

/-- **Fractional perturbation stability for `weightedBridgeField`** (`thm:main_convergence`
stability step): comparing `weightedBridgeField π₁ (exp G₁)` and `weightedBridgeField π₂ (exp G₂)`
for bounded measurable exponents `|G_i| ≤ M`, `|G₁ - G₂| ≤ η_w` on `Ω.carrier ×ˢ Ω.carrier` and
probability couplings `π₁, π₂` supported on `Ω.carrier ×ˢ Ω.carrier`. -/
theorem weightedBridgeField_perturbation_le {d : ℕ} (Ω : CompactStateSpace d)
    (π₁ π₂ : Measure (Euclid d × Euclid d)) [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    (hπ₁ : π₁ (Ω.carrier ×ˢ Ω.carrier)ᶜ = 0) (hπ₂ : π₂ (Ω.carrier ×ˢ Ω.carrier)ᶜ = 0)
    {G₁ G₂ : Euclid d × Euclid d → ℝ} (hG₁ : Measurable G₁) (hG₂ : Measurable G₂)
    {M η_w σ s : ℝ} (hGb₁ : ∀ xy ∈ Ω.carrier ×ˢ Ω.carrier, |G₁ xy| ≤ M)
    (hGb₂ : ∀ xy ∈ Ω.carrier ×ˢ Ω.carrier, |G₂ xy| ≤ M)
    (hdiff : ∀ xy ∈ Ω.carrier ×ˢ Ω.carrier, |G₁ xy - G₂ xy| ≤ η_w)
    (hσ : 0 < σ) (hs : s ∈ Set.Ioo (0 : ℝ) 1) {z : Euclid d} (hz : z ∈ Ω.carrier) :
    ‖weightedBridgeField π₁ (fun xy ↦ Real.exp (G₁ xy)) (bridgeCondVel s)
        (gaussianBridgeDensity d σ s) z -
      weightedBridgeField π₂ (fun xy ↦ Real.exp (G₂ xy)) (bridgeCondVel s)
        (gaussianBridgeDensity d σ s) z‖ ≤
      (2 * bridgeVelSupBound Ω s * gaussianBridgeSup d σ s * Real.exp (2 * M) /
        gaussianBridgeMin Ω σ s) * η_w +
      (4 * bridgeVelSupBound Ω s * gaussianBridgeSup d σ s * Real.exp (2 * M) /
        gaussianBridgeMin Ω σ s) * paperTVDist π₁ π₂ := by
  obtain ⟨x₀, hx₀⟩ := Ω.nonempty
  have hη0 : 0 ≤ η_w := (abs_nonneg _).trans (hdiff (x₀, x₀) ⟨hx₀, hx₀⟩)
  set v := bridgeCondVel s; set p := gaussianBridgeDensity d σ s
  set w₁ : Euclid d × Euclid d → ℝ := fun xy ↦ Real.exp (G₁ xy)
  set w₂ : Euclid d × Euclid d → ℝ := fun xy ↦ Real.exp (G₂ xy)
  set A := bridgeNum π₁ w₁ v p z; set B := bridgeDen π₁ w₁ p z
  set a := bridgeNum π₂ w₂ v p z; set b := bridgeDen π₂ w₂ p z
  have hv_cont : Continuous (fun xy : Euclid d × Euclid d ↦ v z xy) :=
    (continuous_bridgeCondVel_spatial s).comp (continuous_const.prodMk continuous_id)
  have hv_b : ∀ xy ∈ Ω.carrier ×ˢ Ω.carrier, ‖v z xy‖ ≤ bridgeVelSupBound Ω s := fun xy hxy ↦
    norm_bridgeCondVel_le Ω (Ioo_subset_Icc_self hs) hz hxy.1 hxy.2
  have h1_b : ∀ xy ∈ Ω.carrier ×ˢ Ω.carrier, ‖(1 : ℝ)‖ ≤ (1 : ℝ) := fun _ _ ↦ by norm_num
  have hCv := bridgeVelSupBound_nonneg Ω (Ioo_subset_Icc_self hs)
  have hp_sup := gaussianBridgeSup_pos (d := d) hσ hs
  have hp_min := gaussianBridgeMin_pos Ω hσ hs
  have hden_lo (π : Measure (Euclid d × Euclid d)) [IsProbabilityMeasure π]
      (hπ : π (Ω.carrier ×ˢ Ω.carrier)ᶜ = 0) {G : Euclid d × Euclid d → ℝ} (hG : Measurable G)
      (hGb : ∀ xy ∈ Ω.carrier ×ˢ Ω.carrier, |G xy| ≤ M) :
      gaussianBridgeMin Ω σ s * Real.exp (-M) ≤ bridgeDen π (fun xy ↦ Real.exp (G xy)) p z := by
    rw [bridgeDen_def]
    have hint := integrable_exp_bridge_smul Ω π hπ hG hGb hσ hs z continuous_const h1_b
    simp only [smul_eq_mul, mul_one] at hint
    calc gaussianBridgeMin Ω σ s * Real.exp (-M)
        = ∫ _xy, gaussianBridgeMin Ω σ s * Real.exp (-M) ∂π := by simp
      _ ≤ ∫ xy, Real.exp (G xy) * p z xy ∂π :=
          integral_mono_ae (integrable_const _) hint ((ae_iff.mpr hπ).mono fun xy hxy ↦ by
            rw [mul_comm (gaussianBridgeMin Ω σ s)]
            exact mul_le_mul (Real.exp_le_exp.mpr (abs_le.mp (hGb xy hxy)).1)
              (gaussianBridgeMin_le Ω hσ hs hz hxy) hp_min.le (Real.exp_pos _).le)
  have hB_lo := hden_lo π₁ hπ₁ hG₁ hGb₁
  have hb_lo := hden_lo π₂ hπ₂ hG₂ hGb₂
  have hB_pos : 0 < B := lt_of_lt_of_le (mul_pos hp_min (Real.exp_pos _)) hB_lo
  have hb_pos : 0 < b := lt_of_lt_of_le (mul_pos hp_min (Real.exp_pos _)) hb_lo
  have ha_le : ‖a‖ ≤ bridgeVelSupBound Ω s * b := by
    dsimp only [a, b]; rw [bridgeNum_def, bridgeDen_def]
    have hnum_int := integrable_exp_bridge_smul Ω π₂ hπ₂ hG₂ hGb₂ hσ hs z hv_cont hv_b
    have hden_int := integrable_exp_bridge_smul Ω π₂ hπ₂ hG₂ hGb₂ hσ hs z continuous_const h1_b
    simp only [smul_eq_mul, mul_one] at hden_int
    have h2 : ∫ xy, ‖(w₂ xy * p z xy) • v z xy‖ ∂π₂ ≤
        ∫ xy, bridgeVelSupBound Ω s * (w₂ xy * p z xy) ∂π₂ :=
      integral_mono_ae hnum_int.norm (hden_int.const_mul _) ((ae_iff.mpr hπ₂).mono fun xy hxy ↦ by
        dsimp only; rw [norm_smul, Real.norm_eq_abs,
          abs_of_pos (mul_pos (Real.exp_pos _) (gaussianBridgeDensity_pos hσ hs z xy)), mul_comm]
        exact mul_le_mul_of_nonneg_right (hv_b xy hxy)
          (mul_nonneg (Real.exp_pos _).le (gaussianBridgeDensity_pos hσ hs z xy).le))
    exact (norm_integral_le_integral_norm _).trans (h2.trans_eq (integral_const_mul _ _))
  have hfrac : ‖B⁻¹ • A - b⁻¹ • a‖ ≤ (‖A - a‖ + bridgeVelSupBound Ω s * |B - b|) * B⁻¹ := by
    have hterm2 : ‖(B⁻¹ - b⁻¹) • a‖ ≤ bridgeVelSupBound Ω s * |B - b| * B⁻¹ := by
      rw [norm_smul, Real.norm_eq_abs,
        show B⁻¹ - b⁻¹ = (b - B) / (B * b) by field_simp [hB_pos.ne', hb_pos.ne'],
        abs_div, abs_mul, abs_of_pos hB_pos, abs_of_pos hb_pos, abs_sub_comm]
      calc (|B - b| / (B * b)) * ‖a‖
          ≤ (|B - b| / (B * b)) * (bridgeVelSupBound Ω s * b) :=
            mul_le_mul_of_nonneg_left ha_le (by positivity)
        _ = bridgeVelSupBound Ω s * |B - b| * B⁻¹ := by field_simp [hb_pos.ne']
    rw [show B⁻¹ • A - b⁻¹ • a = B⁻¹ • (A - a) + (B⁻¹ - b⁻¹) • a by rw [smul_sub, sub_smul]; abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hB_pos), inv_mul_eq_div, add_mul,
      div_eq_mul_inv]
    gcongr
  have hA_diff : ‖A - a‖ ≤ Real.exp M * gaussianBridgeSup d σ s * bridgeVelSupBound Ω s * η_w +
      2 * (Real.exp M * gaussianBridgeSup d σ s * bridgeVelSupBound Ω s) * paperTVDist π₁ π₂ := by
    dsimp only [A, a]; rw [bridgeNum_def, bridgeNum_def]
    exact bridge_exp_smul_diff_le Ω π₁ π₂ hπ₁ hπ₂ hG₁ hG₂ hCv hη0 hGb₁ hGb₂ hdiff hσ hs z
      hv_cont hv_b
  have hB_diff : |B - b| ≤ Real.exp M * gaussianBridgeSup d σ s * η_w +
      2 * (Real.exp M * gaussianBridgeSup d σ s) * paperTVDist π₁ π₂ := by
    dsimp only [B, b]; rw [bridgeDen_def, bridgeDen_def, ← Real.norm_eq_abs]
    have h := bridge_exp_smul_diff_le Ω π₁ π₂ hπ₁ hπ₂ hG₁ hG₂ zero_le_one hη0 hGb₁ hGb₂ hdiff
      hσ hs z continuous_const h1_b
    simpa only [smul_eq_mul, mul_one] using h
  have hB_inv : B⁻¹ ≤ Real.exp M / gaussianBridgeMin Ω σ s :=
    (inv_anti₀ (mul_pos hp_min (Real.exp_pos _)) hB_lo).trans_eq (by
      rw [mul_inv, Real.exp_neg, inv_inv, mul_comm, div_eq_mul_inv])
  have hnum_tot : ‖A - a‖ + bridgeVelSupBound Ω s * |B - b| ≤
      (2 * bridgeVelSupBound Ω s * gaussianBridgeSup d σ s * Real.exp M) * η_w +
        (4 * bridgeVelSupBound Ω s * gaussianBridgeSup d σ s * Real.exp M) * paperTVDist π₁ π₂ :=
    (add_le_add hA_diff (mul_le_mul_of_nonneg_left hB_diff hCv)).trans_eq (by ring)
  have htwoM : Real.exp M * Real.exp M = Real.exp (2 * M) := by rw [← Real.exp_add]; congr 1; ring
  rw [weightedBridgeField_def, weightedBridgeField_def]
  calc ‖B⁻¹ • A - b⁻¹ • a‖ ≤ (‖A - a‖ + bridgeVelSupBound Ω s * |B - b|) * B⁻¹ := hfrac
    _ ≤ ((2 * bridgeVelSupBound Ω s * gaussianBridgeSup d σ s * Real.exp M) * η_w +
          (4 * bridgeVelSupBound Ω s * gaussianBridgeSup d σ s * Real.exp M) *
            paperTVDist π₁ π₂) * (Real.exp M / gaussianBridgeMin Ω σ s) :=
        mul_le_mul hnum_tot hB_inv (inv_pos.mpr hB_pos).le
          (by have := paperTVDist_nonneg π₁ π₂; positivity)
    _ = _ := by rw [← htwoM]; ring

private lemma tendsto_abs_one_sub_two_div_nhds (b : ℝ) (hb : b = 0 ∨ b = 1)
    {F : Filter ℝ} (hF : Tendsto id F (𝓝 b)) (hpos : ∀ᶠ s in F, 0 < 2 * s * (1 - s)) :
    Tendsto (fun s : ℝ ↦ |1 - 2 * s| / (2 * s * (1 - s))) F atTop := by
  have hnum : Tendsto (fun s : ℝ ↦ |1 - 2 * s|) F (𝓝 1) := by
    have hc : Continuous (fun s : ℝ ↦ |1 - 2 * s|) := by fun_prop
    have heq : |1 - 2 * b| = 1 := by rcases hb with rfl | rfl <;> norm_num
    have ht : Tendsto (fun s : ℝ ↦ |1 - 2 * s|) F (𝓝 |1 - 2 * b|) := hc.continuousAt.tendsto.comp hF
    rwa [heq] at ht
  have hden0 : Tendsto (fun s : ℝ ↦ 2 * s * (1 - s)) F (𝓝 0) := by
    have hc : Continuous (fun s : ℝ ↦ 2 * s * (1 - s)) := by fun_prop
    have heq : 2 * b * (1 - b) = 0 := by rcases hb with rfl | rfl <;> norm_num
    have ht : Tendsto (fun s : ℝ ↦ 2 * s * (1 - s)) F (𝓝 (2 * b * (1 - b))) :=
      hc.continuousAt.tendsto.comp hF
    rwa [heq] at ht
  exact (Tendsto.pos_mul_atTop one_pos hnum
    (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hden0, hpos⟩))).congr
    fun s ↦ (div_eq_mul_inv _ _).symm

/-- **Boundary singularity divergence** (`rmk:boundary_singularity`): `‖bridgeCondVel s z (x, y)‖`
diverges to `+∞` as `s → 0⁺` whenever `z ≠ x` and as `s → 1⁻` whenever `z ≠ y`, and
`bridgeVelSupBound Ω s → +∞` at both endpoints whenever `0 < Ω.diam`. -/
theorem boundary_singularity_divergence {d : ℕ} (Ω : CompactStateSpace d)
    (hΩ : 0 < Ω.diam) (z x y : Euclid d) :
    (z ≠ x → Tendsto (fun s ↦ ‖bridgeCondVel s z (x, y)‖) (𝓝[>] 0) atTop) ∧
    (z ≠ y → Tendsto (fun s ↦ ‖bridgeCondVel s z (x, y)‖) (𝓝[<] 1) atTop) ∧
    Tendsto (bridgeVelSupBound Ω) (𝓝[>] 0) atTop ∧
    Tendsto (bridgeVelSupBound Ω) (𝓝[<] 1) atTop := by
  have hpos0 : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < 2 * s * (1 - s) := by
    have h1 := (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) tendsto_id).eventually
      (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
    filter_upwards [self_mem_nhdsWithin, h1] with s hs0 hs1
    exact mul_pos (mul_pos two_pos hs0) (sub_pos.mpr hs1)
  have hpos1 : ∀ᶠ s : ℝ in 𝓝[<] 1, 0 < 2 * s * (1 - s) := by
    have h0 := (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Iio 1) tendsto_id).eventually
      (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
    filter_upwards [self_mem_nhdsWithin, h0] with s hs1 hs0
    exact mul_pos (mul_pos two_pos hs0) (sub_pos.mpr hs1)
  have hlim0 := tendsto_abs_one_sub_two_div_nhds 0 (Or.inl rfl)
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) hpos0
  have hlim1 := tendsto_abs_one_sub_two_div_nhds 1 (Or.inr rfl)
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) hpos1
  have hvel_bound (s : ℝ) (hden : 0 < 2 * s * (1 - s)) :
      |1 - 2 * s| / (2 * s * (1 - s)) * ‖z - ((1 - s) • x + s • y)‖ - ‖y - x‖ ≤
        ‖bridgeCondVel s z (x, y)‖ := by
    rw [bridgeCondVel_apply]
    have htri := norm_add_le
      ((y - x) + ((1 - 2 * s) / (2 * s * (1 - s))) • (z - ((1 - s) • x + s • y))) (-(y - x))
    have heq : (y - x) + ((1 - 2 * s) / (2 * s * (1 - s))) • (z - ((1 - s) • x + s • y)) +
        (-(y - x)) = ((1 - 2 * s) / (2 * s * (1 - s))) • (z - ((1 - s) • x + s • y)) := by abel
    rw [heq, norm_smul, Real.norm_eq_abs, norm_neg, abs_div, abs_of_pos hden] at htri
    linarith
  have hc : Continuous (fun s : ℝ ↦ ‖z - ((1 - s) • x + s • y)‖) := by fun_prop
  refine ⟨fun hzx ↦ ?_, fun hzy ↦ ?_, ?_, ?_⟩
  · have hd : Tendsto (fun s : ℝ ↦ ‖z - ((1 - s) • x + s • y)‖) (𝓝[>] 0) (𝓝 ‖z - x‖) := by
      have heq : ‖z - ((1 - (0 : ℝ)) • x + (0 : ℝ) • y)‖ = ‖z - x‖ := by simp
      have ht := (hc.continuousAt (x := 0)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) tendsto_id)
      rwa [heq] at ht
    exact tendsto_atTop_mono' (𝓝[>] 0) (hpos0.mono hvel_bound)
      ((Tendsto.atTop_mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzx)) hlim0 hd).atTop_add
        tendsto_const_nhds)
  · have hd : Tendsto (fun s : ℝ ↦ ‖z - ((1 - s) • x + s • y)‖) (𝓝[<] 1) (𝓝 ‖z - y‖) := by
      have heq : ‖z - ((1 - (1 : ℝ)) • x + (1 : ℝ) • y)‖ = ‖z - y‖ := by simp
      have ht := (hc.continuousAt (x := 1)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Iio 1) tendsto_id)
      rwa [heq] at ht
    exact tendsto_atTop_mono' (𝓝[<] 1) (hpos1.mono hvel_bound)
      ((Tendsto.atTop_mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzy)) hlim1 hd).atTop_add
        tendsto_const_nhds)
  · simp_rw [bridgeVelSupBound_def]; exact tendsto_const_nhds.add_atTop (hlim0.atTop_mul_const hΩ)
  · simp_rw [bridgeVelSupBound_def]; exact tendsto_const_nhds.add_atTop (hlim1.atTop_mul_const hΩ)

end GaussianBridge

end Papers.arxiv_2605_11944
