module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Forré, "Type-II Error Bounds for
   Test Supermartingales from Lower-Tail Hypotheses", arXiv:2609.27766 (v1),
   https://arxiv.org/abs/2609.27766. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_27766.DualityHelpers

import PaperLib.Probability.LargeDeviations.GibbsConditioning
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.InformationTheory.KullbackLeibler.Convex

/-!
# Variational Duality: Boundary Atom Case (c) and Zero Maximal Tilt (d)

This module formalizes Steps 5 and 6 (`prp:duality`(c) and `prp:duality`(d)) of Patrick Forré,
*Type-II Error Bounds for Test Supermartingales from Lower-Tail Hypotheses* (`arXiv:2609.27766v1`),
along with shared tilted-limit and derivative calculus helpers used by
`Papers.«arxiv-2609.27766».Duality`:

1. **Boundary atom case `(c)`** (`prp:duality`(c), Step 5): `duality_of_eq_essInfLog` (`c = x₀ > -∞`
   yields `𝒥(c) = 𝒟(c) = -log P₁(log E = x₀)`, attained iff `P₁(log E = x₀) > 0` at
   `P₁[· | log E = x₀]`).
2. **Zero maximal tilt `(d)`** (`prp:duality`(d), Step 6): `duality_of_sMax_eq_zero` (`x₀ < c < μ`
   with `s_max = 0` yields `𝒥(c) = 𝒟(c) = 0` without attainment).

## Main declarations

* `Papers.«arxiv-2609.27766».duality_of_eq_essInfLog` (`prp:duality`(c)).
* `Papers.«arxiv-2609.27766».duality_of_sMax_eq_zero` (`prp:duality`(d)).

## Source correspondence

* `t2tsmg-ladder-arxiv-v1.tex` (`arXiv:2609.27766v1`):
  `\label{prp:duality}`, Steps 5–6.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2609_27766

/-! ### Shared calculus helpers for tilted-limit and derivative estimates -/

section InternalCalculus

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Positive-negative decomposition `x = max x 0 - max (-x) 0`. -/
theorem real_eq_posPart_sub_negPart (x : ℝ) : x = max x 0 - max (-x) 0 := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_sub, neg_neg]

/-- Absolute-value decomposition `|x| = max x 0 + max (-x) 0`. -/
theorem abs_eq_posPart_add_negPart (x : ℝ) : |x| = max x 0 + max (-x) 0 := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), add_zero]
  · rw [abs_of_nonpos hx, max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_add]

/-- Ratio formula `(tiltedMean P₁ E s).toReal = E_{P₁}[X E^{-s}] / E_{P₁}[E^{-s}]`. -/
theorem tiltedMean_toReal_eq_div {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    {E : Ω → ℝ≥0∞} (hE : Measurable E) (hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤) {s : ℝ}
    (hs : negLogMGF P₁ E s ≠ ⊤) (hint : Integrable (logVal E) (tiltedLaw P₁ E s)) :
    (tiltedMean P₁ E s).toReal =
      (∫ ω, logVal E ω * Real.exp (-s * logVal E ω) ∂P₁) /
        ∫ x, Real.exp (-s * logVal E x) ∂P₁ := by
  have := isProbabilityMeasure_tiltedLaw hE hE_ae hs
  rw [tiltedMean_def, extExpectation_eq_coe_integral hint, EReal.toReal_coe, tiltedLaw_def,
    integral_tilted]
  simp_rw [smul_eq_mul, div_mul_eq_mul_div, mul_comm (Real.exp _)]
  rw [integral_div]

/-- Derivative of the dual objective `g(s) = -s c - Λ(s)` on `(0, s_max)`. -/
theorem hasDerivAt_negLogMGF_gap {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    {E : Ω → ℝ≥0∞} (hE : Measurable E) (hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤)
    (c : ℝ) {s : ℝ} (hs0 : 0 < s) (hlt : ENNReal.ofReal s < dualitySMax P₁ E) :
    HasDerivAt (fun t : ℝ ↦ -t * c - (negLogMGF P₁ E t).toReal)
      ((tiltedMean P₁ E s).toReal - c) s := by
  have hΛ := hasDerivAt_negLogMGF_toReal hE hE_ae hs0 hlt
  have hlin : HasDerivAt (fun t : ℝ ↦ -t * c) (-c) s := by
    simpa using (hasDerivAt_id s).neg.mul_const c
  have hsub := hlin.sub hΛ
  have heq : (fun t : ℝ ↦ -t * c) - (fun u ↦ (negLogMGF P₁ E u).toReal) =
      fun t : ℝ ↦ -t * c - (negLogMGF P₁ E t).toReal := rfl
  rw [heq] at hsub
  convert hsub using 1
  ring

/-- Right-continuity at `0` of `g(s) = -s c - Λ(s)` on `[0, b]` whenever `s_max > 0`. -/
theorem continuousWithinAt_negLogMGF_gap_zero {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    {E : Ω → ℝ≥0∞} (hE : Measurable E) (hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤)
    (hs_pos : 0 < dualitySMax P₁ E) (c b : ℝ) :
    ContinuousWithinAt (fun t : ℝ ↦ -t * c - (negLogMGF P₁ E t).toReal) (Icc 0 b) 0 := by
  have hg_tend : Tendsto (fun t : ℝ ↦ -t * c - (negLogMGF P₁ E t).toReal) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ ↦ -t * c) := by fun_prop
    simpa using (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto.sub
      (tendsto_negLogMGF_zero_right hE hE_ae hs_pos)
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hmap⟩ := Metric.tendsto_nhdsWithin_nhds.mp hg_tend ε hε
  refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
  simp only [neg_zero, zero_mul, negLogMGF_zero, EReal.toReal_zero, sub_self]
  rcases ht.1.eq_or_lt with rfl | ht0
  · simpa using hε
  · exact hmap ht0 hdist

/-- Left-convergence of `E_{P₁}[exp(-seq n * log E)]` as `seq n ↑ sm`. -/
theorem tendsto_integral_exp_left {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    {E : Ω → ℝ≥0∞} (hE : Measurable E) (hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤)
    {sm : ℝ} (hsm_fin : negLogMGF P₁ E sm ≠ ⊤)
    {seq : ℕ → ℝ} (hseq_pos : ∀ n, 0 < seq n) (hseq_lt : ∀ n, seq n < sm)
    (hseq_tend : Tendsto seq atTop (𝓝 sm)) :
    Tendsto (fun n : ℕ ↦ ∫ ω, Real.exp (-seq n * logVal E ω) ∂P₁)
      atTop (𝓝 (∫ ω, Real.exp (-sm * logVal E ω) ∂P₁)) := by
  have hZsm_int := (negLogMGF_ne_top_iff_integrable_exp hE hE_ae sm).mp hsm_fin
  refine tendsto_integral_of_dominated_convergence
    (bound := fun ω ↦ 1 + Real.exp (-sm * logVal E ω))
    (fun n ↦ (measurable_exp.comp
      ((measurable_logVal hE).const_mul (-seq n))).aestronglyMeasurable)
    ((integrable_const 1).add hZsm_int)
    (fun n ↦ ae_of_all _ fun ω ↦ ?_)
    (ae_of_all _ fun ω ↦ (Real.continuous_exp.tendsto _).comp (hseq_tend.neg.mul_const _))
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rcases le_total 0 (logVal E ω) with hx | hx
  · have : Real.exp (-seq n * logVal E ω) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hseq_pos n])
    linarith [Real.exp_pos (-sm * logVal E ω)]
  · have : Real.exp (-seq n * logVal E ω) ≤ Real.exp (-sm * logVal E ω) :=
      Real.exp_le_exp.mpr (by nlinarith [hseq_lt n])
    linarith

/-- Left-continuity of the tilted mean `m(seq n) → m(sm)` along `0 < s₀ ≤ seq n < sm` when
`Λ(sm) < ∞` and `log E ∈ L¹(Q_{sm})`. -/
theorem tendsto_tiltedMean_left_to_endpoint {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    {E : Ω → ℝ≥0∞} (hE : Measurable E) (hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤)
    {sm : ℝ} (hsm_pos : 0 < sm) (hsm_coe : ENNReal.ofReal sm = dualitySMax P₁ E)
    (hsm_fin : negLogMGF P₁ E sm ≠ ⊤)
    (hX_sm_int : Integrable (logVal E) (tiltedLaw P₁ E sm))
    {seq : ℕ → ℝ} (hseq_pos : ∀ n, 0 < seq n) (hseq_lt : ∀ n, seq n < sm)
    (hseq_ge : ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ n, s₀ ≤ seq n)
    (hseq_tend : Tendsto seq atTop (𝓝 sm)) :
    Tendsto (fun n : ℕ ↦ (tiltedMean P₁ E (seq n)).toReal)
      atTop (𝓝 (tiltedMean P₁ E sm).toReal) := by
  obtain ⟨s₀, hs₀, hseq_s₀⟩ := hseq_ge
  have hZsm_int := (negLogMGF_ne_top_iff_integrable_exp hE hE_ae sm).mp hsm_fin
  have hZsm_pos : 0 < ∫ ω, Real.exp (-sm * logVal E ω) ∂P₁ := integral_exp_pos hZsm_int
  have hZ_tend := tendsto_integral_exp_left hE hE_ae hsm_fin hseq_pos hseq_lt hseq_tend
  have hXn_sm_int : Integrable (fun ω ↦ max (-logVal E ω) 0 * Real.exp (-sm * logVal E ω)) P₁ := by
    have hX_sm_int' : Integrable (logVal E) (P₁.tilted (fun ω ↦ -sm * logVal E ω)) := by
      simpa [tiltedLaw_def] using hX_sm_int
    refine ((integrable_tilted_iff hZsm_int (logVal E)).mp hX_sm_int').norm.mono'
      (((measurable_logVal hE).neg.max measurable_const).mul
        (measurable_exp.comp ((measurable_logVal hE).const_mul (-sm)))).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le),
      Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_right (max_le (neg_le_abs _) (abs_nonneg _)) (Real.exp_pos _).le
  have hnum_tend : Tendsto (fun n : ℕ ↦ ∫ ω, logVal E ω * Real.exp (-seq n * logVal E ω) ∂P₁)
      atTop (𝓝 (∫ ω, logVal E ω * Real.exp (-sm * logVal E ω) ∂P₁)) := by
    refine tendsto_integral_of_dominated_convergence
      (bound := fun ω ↦ s₀⁻¹ + max (-logVal E ω) 0 * Real.exp (-sm * logVal E ω))
      (fun n ↦ ((measurable_logVal hE).mul (measurable_exp.comp
        ((measurable_logVal hE).const_mul (-seq n)))).aestronglyMeasurable)
      ((integrable_const _).add hXn_sm_int)
      (fun n ↦ ae_of_all _ fun ω ↦ ?_)
      (ae_of_all _ fun ω ↦ tendsto_const_nhds.mul
        ((Real.continuous_exp.tendsto _).comp (hseq_tend.neg.mul_const _)))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    rcases le_total 0 (logVal E ω) with hx | hx
    · rw [abs_of_nonneg hx]
      have h1 : s₀ * logVal E ω ≤ Real.exp (s₀ * logVal E ω) := by
        linarith [add_one_le_exp (s₀ * logVal E ω)]
      have h2 : logVal E ω * Real.exp (-s₀ * logVal E ω) ≤ s₀⁻¹ := by
        rw [neg_mul, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
        have h3 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hs₀.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hs₀.ne', one_mul] at h3
      have h4 : logVal E ω * Real.exp (-seq n * logVal E ω) ≤
          logVal E ω * Real.exp (-s₀ * logVal E ω) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hseq_s₀ n])) hx
      linarith [mul_nonneg (le_max_right (-logVal E ω) 0) (Real.exp_pos (-sm * logVal E ω)).le]
    · rw [abs_of_nonpos hx]
      have h1 : -logVal E ω * Real.exp (-seq n * logVal E ω) ≤
          max (-logVal E ω) 0 * Real.exp (-sm * logVal E ω) := by
        rw [max_eq_left (neg_nonneg.mpr hx)]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hseq_lt n]))
          (neg_nonneg.mpr hx)
      linarith [inv_nonneg.mpr hs₀.le]
  rw [tiltedMean_toReal_eq_div hE hE_ae hsm_fin hX_sm_int]
  refine (hnum_tend.div hZ_tend hZsm_pos.ne').congr' (Eventually.of_forall fun n ↦ ?_)
  have hlt_n : ENNReal.ofReal (seq n) < dualitySMax P₁ E := by
    rw [← hsm_coe]; exact (ENNReal.ofReal_lt_ofReal_iff hsm_pos).mpr (hseq_lt n)
  exact (tiltedMean_toReal_eq_div hE hE_ae
    (negLogMGF_ne_top_of_lt_dualitySMax hE hE_ae (hseq_pos n).le hlt_n)
    (integrable_logVal_tiltedLaw_of_interior hE hE_ae (hseq_pos n) hlt_n)).symm

/-- Affine convergence `a + b * (n / (n + 1)) → a + b`. -/
theorem tendsto_aff_div_add_one (a b : ℝ) :
    Tendsto (fun n : ℕ ↦ a + b * ((n : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 (a + b)) := by
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    have hrew : ∀ n : ℕ, (n : ℝ) / ((n : ℝ) + 1) = 1 - 1 / ((n : ℝ) + 1) := fun n ↦ by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      field_simp [hpos.ne']; ring
    simp_rw [hrew]
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul h1)

/-- Nonnegativity of `-s m(s) - Λ(s) = KL(Q_s ‖ P₁)` whenever `Λ(s) < ∞` and
`log E ∈ L¹(Q_s)`. -/
theorem neg_mul_tiltedMean_sub_negLogMGF_nonneg {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    {E : Ω → ℝ≥0∞} (hE : Measurable E) (hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤)
    {s : ℝ} (hs_fin : negLogMGF P₁ E s ≠ ⊤)
    (hX_int : Integrable (logVal E) (tiltedLaw P₁ E s)) :
    0 ≤ -s * (tiltedMean P₁ E s).toReal - (negLogMGF P₁ E s).toReal := by
  have hexpP := (negLogMGF_ne_top_iff_integrable_exp hE hE_ae s).mp hs_fin
  have hprobT := isProbabilityMeasure_tilted hexpP
  have hprobLaw := isProbabilityMeasure_tiltedLaw hE hE_ae hs_fin
  have hX_tilt : Integrable (logVal E) (P₁.tilted (fun x ↦ -s * logVal E x)) := by
    simpa [tiltedLaw_def] using hX_int
  have h3 := TauCeti.Probability.klDiv_eq_klDiv_tilted_add_ereal
    (μ := P₁) (ν := P₁.tilted (fun x ↦ -s * logVal E x)) hexpP (hX_tilt.const_mul (-s))
  rw [← tiltedLaw_def] at h3
  rw [klDiv_self, EReal.coe_ennreal_zero, zero_add, integral_const_mul,
    ← EReal.toReal_coe (Real.log _), ← negLogMGF_eq_coe_log_integral hE hE_ae hs_fin] at h3
  rw [tiltedMean_def, extExpectation_eq_coe_integral hX_int, EReal.toReal_coe]
  exact EReal.coe_nonneg.mp (h3 ▸ EReal.coe_ennreal_nonneg _)

/-- Intermediate-value root finder: if `c < μ`, `s_max > 0`, and `m(s₂) ≤ c` for some
`s₂ ∈ (0, s_max)`, then `m(s*) = c` for some `s* ∈ (0, s_max)`. -/
theorem exists_interior_tiltedMean_eq {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    {E : Ω → ℝ≥0∞} (hE : Measurable E) (hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤)
    (hX_neg : ∫⁻ ω, ENNReal.ofReal (-logVal E ω) ∂P₁ < ⊤)
    (hs_pos : 0 < dualitySMax P₁ E) {c : ℝ}
    (hc_lt : (c : EReal) < extExpectation P₁ (logVal E))
    {s₂ : ℝ} (hs₂_pos : 0 < s₂) (hs₂_lt : ENNReal.ofReal s₂ < dualitySMax P₁ E)
    (hs₂_le : (tiltedMean P₁ E s₂).toReal ≤ c) :
    ∃ sstar : ℝ, 0 < sstar ∧ ENNReal.ofReal sstar < dualitySMax P₁ E ∧
      negLogMGF P₁ E sstar ≠ ⊤ ∧ tiltedMean P₁ E sstar = (c : EReal) := by
  have hev_gt : ∀ᶠ s in 𝓝[>] (0 : ℝ), (c : EReal) < tiltedMean P₁ E s :=
    (tendsto_tiltedMean_zero_right hE hE_ae hX_neg hs_pos).eventually (lt_mem_nhds hc_lt)
  obtain ⟨s₁, hs₁_gtE, hs₁_pos, hs₁_lt⟩ := (hev_gt.and (Ioo_mem_nhdsGT hs₂_pos)).exists
  have hs₁_lt_smax : ENNReal.ofReal s₁ < dualitySMax P₁ E :=
    ((ENNReal.ofReal_lt_ofReal_iff hs₂_pos).mpr hs₁_lt).trans hs₂_lt
  have hs₁_int := integrable_logVal_tiltedLaw_of_interior hE hE_ae hs₁_pos hs₁_lt_smax
  have hs₁_gt : c < (tiltedMean P₁ E s₁).toReal := by
    rw [tiltedMean_def, extExpectation_eq_coe_integral hs₁_int, EReal.coe_lt_coe_iff] at hs₁_gtE
    rwa [tiltedMean_def, extExpectation_eq_coe_integral hs₁_int, EReal.toReal_coe]
  have hcont : ContinuousOn (fun s ↦ (tiltedMean P₁ E s).toReal) (Icc s₁ s₂) :=
    (continuousOn_tiltedMean_toReal hE hE_ae).mono fun s hs ↦
      ⟨hs₁_pos.trans_le hs.1, (ENNReal.ofReal_le_ofReal hs.2).trans_lt hs₂_lt⟩
  obtain ⟨sstar, hsstar_mem, hsstar_eq⟩ :=
    intermediate_value_Icc' hs₁_lt.le hcont ⟨hs₂_le, hs₁_gt.le⟩
  have hsstar_pos : 0 < sstar := hs₁_pos.trans_le hsstar_mem.1
  have hsstar_lt : ENNReal.ofReal sstar < dualitySMax P₁ E :=
    (ENNReal.ofReal_le_ofReal hsstar_mem.2).trans_lt hs₂_lt
  have hsstar_fin : negLogMGF P₁ E sstar ≠ ⊤ :=
    negLogMGF_ne_top_of_lt_dualitySMax hE hE_ae hsstar_pos.le hsstar_lt
  have hsstar_int := integrable_logVal_tiltedLaw_of_interior hE hE_ae hsstar_pos hsstar_lt
  refine ⟨sstar, hsstar_pos, hsstar_lt, hsstar_fin, ?_⟩
  dsimp only at hsstar_eq
  rw [tiltedMean_def, extExpectation_eq_coe_integral hsstar_int, EReal.toReal_coe] at hsstar_eq
  rw [tiltedMean_def, extExpectation_eq_coe_integral hsstar_int]
  exact congrArg ((↑) : ℝ → EReal) hsstar_eq

end InternalCalculus

/-! ### Boundary atom case (c) and zero maximal tilt (d) (Steps 5–6) -/

section BoundaryAndZeroMaxTilt

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Duality, part (c)** (`prp:duality`(c), Step 5): when `c = x₀ > -∞`,
`𝒥(c) = 𝒟(c) = -log P₁(log E = c)` (`= ⊤` if `P₁(log E = c) = 0`), and the infimum is
attained if and only if `P₁(log E = c) > 0`, with unique minimizer `P₁[· | log E = c]`. -/
theorem duality_of_eq_essInfLog {P₁ : Measure Ω} [IsProbabilityMeasure P₁] {E : Ω → ℝ≥0∞}
    (hE : Measurable E) (hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤) {c : ℝ}
    (hc : essInfLog P₁ E = (c : EReal)) :
    let val : ℝ≥0∞ :=
      if P₁ {ω | logVal E ω = c} = 0 then ⊤
      else ENNReal.ofReal (-Real.log (P₁.real {ω | logVal E ω = c}))
    dualityDual P₁ E c = val ∧
      infoProjection P₁ E c = val ∧
      ((∃ Q ∈ dualityAdmissibleSet P₁ E c, klDiv Q P₁ = infoProjection P₁ E c) ↔
        0 < P₁ {ω | logVal E ω = c}) ∧
      (∀ Q ∈ dualityAdmissibleSet P₁ E c,
        klDiv Q P₁ = infoProjection P₁ E c → Q = P₁[|{ω | logVal E ω = c}]) := by
  intro val
  let A : Set Ω := {ω | logVal E ω = c}
  have hAm : MeasurableSet A := measurableSet_eq_fun (measurable_logVal hE) measurable_const
  have hae : ∀ᵐ ω ∂P₁, c ≤ logVal E ω := by
    filter_upwards [ae_essInfLog_le_coe_logVal hE_ae] with ω hω
    rwa [hc, EReal.coe_le_coe_iff] at hω
  have hs_fin : ∀ s : ℝ, 0 ≤ s → negLogMGF P₁ E s ≠ ⊤ := fun s hs0 ↦ by
    rw [negLogMGF_ne_top_iff_integrable_exp hE hE_ae]
    refine Integrable.of_mem_Icc 0 (Real.exp (-s * c))
      (measurable_exp.comp ((measurable_logVal hE).const_mul (-s))).aemeasurable ?_
    filter_upwards [hae] with ω hω
    exact ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr (by nlinarith)⟩
  let I : ℝ → ℝ := fun s ↦ ∫ ω, Real.exp (-s * (logVal E ω - c)) ∂P₁
  have hI_int : ∀ s : ℝ, 0 ≤ s → Integrable (fun ω ↦ Real.exp (-s * (logVal E ω - c))) P₁ :=
    fun s hs0 ↦ Integrable.of_mem_Icc 0 1
      (measurable_exp.comp
        (((measurable_logVal hE).sub measurable_const).const_mul (-s))).aemeasurable
      (hae.mono fun ω hω ↦ ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith)⟩)
  have hgap : ∀ s : ℝ, 0 ≤ s → -s * c - (negLogMGF P₁ E s).toReal = -Real.log (I s) :=
    fun s hs0 ↦ by
      rw [negLogMGF_eq_coe_log_integral hE hE_ae (hs_fin s hs0), EReal.toReal_coe]
      have hfac : ∫ ω, Real.exp (-s * logVal E ω) ∂P₁ = Real.exp (-s * c) * I s := by
        rw [← integral_const_mul]
        congr 1 with ω; rw [← Real.exp_add]; congr 1; ring
      rw [hfac, Real.log_mul (Real.exp_pos _).ne' (integral_exp_pos (hI_int s hs0)).ne',
        Real.log_exp]
      ring
  have hI_tend : Tendsto I atTop (𝓝 (P₁.real A)) := by
    have h1 := tendsto_integral_filter_of_dominated_convergence
      (F := fun s ω ↦ Real.exp (-s * (logVal E ω - c)))
      (f := A.indicator (fun _ ↦ (1 : ℝ)))
      (bound := fun _ ↦ (1 : ℝ)) (l := atTop)
      (Eventually.of_forall fun s ↦ (measurable_exp.comp
        (((measurable_logVal hE).sub measurable_const).const_mul (-s))).aestronglyMeasurable)
      ((eventually_ge_atTop (0 : ℝ)).mono fun s hs0 ↦ hae.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (by nlinarith))
      (integrable_const 1)
      (hae.mono fun ω hω ↦ by
        by_cases hωA : ω ∈ A
        · have heq : logVal E ω - c = 0 := sub_eq_zero.mpr hωA
          simp [indicator_of_mem hωA, heq]
        · have hpos : 0 < logVal E ω - c := sub_pos.mpr (lt_of_le_of_ne hω (Ne.symm hωA))
          rw [indicator_of_notMem hωA]
          exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_mul_const hpos))
    rw [integral_indicator_const 1 hAm, smul_eq_mul, mul_one] at h1
    exact h1
  rcases eq_zero_or_pos (P₁ A) with hPA0 | hPA_pos
  · have hval : val = ⊤ := by simp [val, A, hPA0]
    have hPreal0 : P₁.real A = 0 := by simp [measureReal_def, hPA0]
    have hJtop : dualityDual P₁ E c = ⊤ := by
      rw [dualityDual_def]
      refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
      have hev : ∀ᶠ s : ℝ in atTop, 0 ≤ s ∧ I s < Real.exp (-(r : ℝ)) :=
        (eventually_ge_atTop 0).and
          (hI_tend.eventually (gt_mem_nhds (by rw [hPreal0]; exact Real.exp_pos _)))
      obtain ⟨s, hs0, hIlt⟩ := hev.exists
      refine le_trans ?_ (le_iSup₂_of_le s ⟨hs0, hs_fin s hs0⟩ le_rfl)
      rw [hgap s hs0, ← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal ?_
      have hlog : Real.log (I s) ≤ -(r : ℝ) :=
        (Real.log_le_iff_le_exp (integral_exp_pos (hI_int s hs0))).mpr hIlt.le
      linarith
    have hDtop : infoProjection P₁ E c = ⊤ :=
      top_le_iff.mp (hJtop ▸ dualityDual_le_infoProjection hE hE_ae c)
    have hempty : dualityAdmissibleSet P₁ E c = ∅ := by
      ext Q
      simp only [mem_dualityAdmissibleSet_iff, mem_empty_iff_false, iff_false]
      rintro ⟨_, hac, hp, hle⟩
      have hQA : Q A = 0 := hac hPA0
      have haeQ : ∀ᵐ ω ∂Q, c ≤ logVal E ω := hac.ae_le hae
      have hltQ : ∀ᵐ ω ∂Q, 0 < logVal E ω - c := by
        have hnotA : ∀ᵐ ω ∂Q, ω ∉ A := by rw [ae_iff]; simpa [A] using hQA
        filter_upwards [haeQ, hnotA] with ω h1 h2
        exact sub_pos.mpr (lt_of_le_of_ne h1 (Ne.symm h2))
      have hn : ∫⁻ ω, ENNReal.ofReal (-logVal E ω) ∂Q < ⊤ :=
        (lintegral_mono_ae (haeQ.mono fun _ h ↦
          ENNReal.ofReal_le_ofReal (neg_le_neg h))).trans_lt (by simp)
      have hint := integrable_of_lintegral_pos_neg_lt_top (measurable_logVal hE).aemeasurable hp hn
      rw [extExpectation_eq_coe_integral hint, EReal.coe_le_coe_iff] at hle
      have hpos_int : 0 < ∫ ω, (logVal E ω - c) ∂Q := by
        rw [integral_pos_iff_support_of_nonneg_ae
          (hltQ.mono fun _ h ↦ h.le) (hint.sub (integrable_const c))]
        have hsupp : Function.support (fun ω ↦ logVal E ω - c) =ᵐ[Q] univ :=
          ae_eq_univ.mpr (hltQ.mono fun _ h ↦ ne_of_gt h)
        rw [measure_congr hsupp, measure_univ]
        exact zero_lt_one
      rw [integral_sub hint (integrable_const c), integral_const, probReal_univ,
        smul_eq_mul, one_mul] at hpos_int
      linarith
    refine ⟨hJtop.trans hval.symm, hDtop.trans hval.symm,
      ⟨fun ⟨Q, hQ, _⟩ ↦ absurd (hempty ▸ hQ) (notMem_empty Q), fun hlt ↦ absurd hPA0 hlt.ne'⟩,
      fun Q hQ _ ↦ absurd (hempty ▸ hQ) (notMem_empty Q)⟩
  · have hval : val = ENNReal.ofReal (-Real.log (P₁.real A)) := by simp [val, A, hPA_pos.ne']
    have hPreal_pos : 0 < P₁.real A := ENNReal.toReal_pos hPA_pos.ne' (measure_ne_top P₁ _)
    set Q₀ : Measure Ω := P₁[|A]
    have hprobQ₀ : IsProbabilityMeasure Q₀ := cond_isProbabilityMeasure hPA_pos.ne'
    have haeQ₀ : ∀ᵐ ω ∂Q₀, logVal E ω = c := ae_cond_mem (μ := P₁) hAm
    have hQ₀_int : Integrable (logVal E) Q₀ :=
      (integrable_const c).congr (haeQ₀.mono fun _ h ↦ h.symm)
    have hQ₀_mem : Q₀ ∈ dualityAdmissibleSet P₁ E c :=
      mem_dualityAdmissibleSet_iff.mpr
        ⟨hprobQ₀, cond_absolutelyContinuous, lintegral_ofReal_lt_top_of_integrable hQ₀_int,
          by rw [extExpectation_eq_coe_integral hQ₀_int, integral_congr_ae haeQ₀]; simp⟩
    have hklQ₀ : klDiv Q₀ P₁ = ENNReal.ofReal (-Real.log (P₁.real A)) :=
      klDiv_cond_self hAm hPA_pos.ne'
    have hD_le : infoProjection P₁ E c ≤ val := hval ▸ hklQ₀ ▸ infoProjection_le_klDiv hQ₀_mem
    have hval_le_J : val ≤ dualityDual P₁ E c := by
      have htend : Tendsto (fun s : ℝ ↦ ENNReal.ofReal (-Real.log (I s))) atTop (𝓝 val) := by
        rw [hval]
        exact (ENNReal.continuous_ofReal.tendsto _).comp
          (((Real.continuousAt_log hPreal_pos.ne').tendsto.neg).comp hI_tend)
      refine le_of_tendsto htend ((eventually_ge_atTop 0).mono fun s hs0 ↦ ?_)
      rw [← hgap s hs0, dualityDual_def]
      exact le_iSup₂_of_le s ⟨hs0, hs_fin s hs0⟩ le_rfl
    have hJ_eq : dualityDual P₁ E c = val :=
      le_antisymm ((dualityDual_le_infoProjection hE hE_ae c).trans hD_le) hval_le_J
    have hD_eq : infoProjection P₁ E c = val :=
      le_antisymm hD_le (hval_le_J.trans (dualityDual_le_infoProjection hE hE_ae c))
    refine ⟨hJ_eq, hD_eq,
      ⟨fun _ ↦ hPA_pos, fun _ ↦ ⟨Q₀, hQ₀_mem, hklQ₀.trans (hD_eq.trans hval).symm⟩⟩,
      fun Q hQ hQmin ↦ eq_of_mem_dualityAdmissibleSet_klDiv_eq hE hQ hQ₀_mem hQmin
        (hklQ₀.trans (hD_eq.trans hval).symm) (hD_eq ▸ hval ▸ ENNReal.ofReal_ne_top)⟩

private lemma lintegral_pos_cond_le_top {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    {E : Ω → ℝ≥0∞} (hE : Measurable E) {B : ℝ} {A : Set Ω}
    (hA : A = {ω | logVal E ω ≤ B}) (hPA : P₁ A ≠ 0) :
    ∫⁻ ω, ENNReal.ofReal (logVal E ω) ∂(P₁[|A]) < ⊤ := by
  have hAm : MeasurableSet A := hA ▸ measurableSet_le (measurable_logVal hE) measurable_const
  have hprob : IsProbabilityMeasure (P₁[|A]) := cond_isProbabilityMeasure hPA
  have hae : ∀ᵐ ω ∂P₁[|A], logVal E ω ≤ B := by
    simpa [hA] using ae_cond_mem (μ := P₁) hAm
  exact (lintegral_mono_ae (hae.mono fun _ h ↦ ENNReal.ofReal_le_ofReal h)).trans_lt (by simp)

private lemma extExpectation_cond_upper_le {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    {E : Ω → ℝ≥0∞} (hE : Measurable E) {B : ℝ} {A : Set Ω}
    (hA : A = {ω | logVal E ω ≤ B}) (hPA : P₁ A ≠ 0) :
    extExpectation (P₁[|A]) (logVal E) ≤ (B : EReal) := by
  have hAm : MeasurableSet A := hA ▸ measurableSet_le (measurable_logVal hE) measurable_const
  have hprob : IsProbabilityMeasure (P₁[|A]) := cond_isProbabilityMeasure hPA
  have hae : ∀ᵐ ω ∂P₁[|A], logVal E ω ≤ B := by
    simpa [hA] using ae_cond_mem (μ := P₁) hAm
  by_cases hn : ∫⁻ ω, ENNReal.ofReal (-logVal E ω) ∂(P₁[|A]) = ⊤
  · rw [extExpectation_eq_bot_of_lintegral_neg_eq_top hn]; exact bot_le
  have hint := integrable_of_lintegral_pos_neg_lt_top (measurable_logVal hE).aemeasurable
    (lintegral_pos_cond_le_top hE hA hPA) (lt_top_iff_ne_top.mpr hn)
  rw [extExpectation_eq_coe_integral hint, EReal.coe_le_coe_iff]
  simpa using integral_mono_ae hint (integrable_const B) hae

/-- Convex mixture of a measure `Q₁` with mean `m₁ > c` and a lower-tail conditional law
`R = P₁[|{logVal E ≤ -M}]` (with `-M < c`) belongs to `𝒜_c` with weight
`θ = (m₁ - c) / (m₁ + M) ∈ (0, 1)`. -/
theorem mix_mem_dualityAdmissibleSet {P₁ Q₁ : Measure Ω} [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure Q₁] {E : Ω → ℝ≥0∞} (hE : Measurable E)
    (hac₁ : Q₁ ≪ P₁) (hQ₁_int : Integrable (logVal E) Q₁)
    {c M : ℝ} (hc_lt : c < ∫ ω, logVal E ω ∂Q₁) (hM_gt : -M < c)
    (hPM : P₁ {ω | logVal E ω ≤ -M} ≠ 0) :
    let m₁ : ℝ := ∫ ω, logVal E ω ∂Q₁
    let θ : ℝ≥0 := ⟨(m₁ - c) / (m₁ + M), div_nonneg (sub_nonneg.mpr hc_lt.le) (by linarith)⟩
    let a : ℝ≥0 := ⟨(c + M) / (m₁ + M), div_nonneg (by linarith) (by linarith)⟩
    a + θ = 1 ∧
      a • Q₁ + θ • P₁[|{ω | logVal E ω ≤ -M}] ∈ dualityAdmissibleSet P₁ E c := by
  intro m₁ θ a
  have hden : 0 < m₁ + M := by linarith
  have hab : a + θ = 1 := by
    ext
    change (c + M) / (m₁ + M) + (m₁ - c) / (m₁ + M) = 1
    rw [← add_div, show (c + M) + (m₁ - c) = m₁ + M by ring, div_self hden.ne']
  refine ⟨hab, ?_⟩
  set R : Measure Ω := P₁[|{ω | logVal E ω ≤ -M}]
  have hprobR : IsProbabilityMeasure R := cond_isProbabilityMeasure hPM
  have hprobM : IsProbabilityMeasure (a • Q₁ + θ • R) := ⟨by simp [← ENNReal.coe_add, hab]⟩
  have hacM : a • Q₁ + θ • R ≪ P₁ :=
    (hac₁.smul_left a).add_left (cond_absolutelyContinuous.smul_left θ)
  have hpR : ∫⁻ ω, ENNReal.ofReal (logVal E ω) ∂R < ⊤ := lintegral_pos_cond_le_top hE rfl hPM
  have hpM : ∫⁻ ω, ENNReal.ofReal (logVal E ω) ∂(a • Q₁ + θ • R) < ⊤ := by
    rw [lintegral_add_measure, ← Measure.coe_nnreal_smul, ← Measure.coe_nnreal_smul,
      lintegral_smul_measure, lintegral_smul_measure]
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top (lintegral_ofReal_lt_top_of_integrable hQ₁_int),
       ENNReal.mul_lt_top ENNReal.coe_lt_top hpR⟩
  rw [mem_dualityAdmissibleSet_iff]
  refine ⟨hprobM, hacM, hpM, ?_⟩
  by_cases hnR : ∫⁻ ω, ENNReal.ofReal (-logVal E ω) ∂R = ⊤
  · have hθ_pos : θ ≠ 0 := fun h0 ↦
      (div_pos (sub_pos.mpr hc_lt) hden).ne' (congrArg NNReal.toReal h0)
    have hnM : ∫⁻ ω, ENNReal.ofReal (-logVal E ω) ∂(a • Q₁ + θ • R) = ⊤ := by
      rw [lintegral_add_measure, ← Measure.coe_nnreal_smul, ← Measure.coe_nnreal_smul,
        lintegral_smul_measure, lintegral_smul_measure, hnR]
      simp [ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hθ_pos)]
    rw [extExpectation_eq_bot_of_lintegral_neg_eq_top hnM]; exact bot_le
  have hR_int : Integrable (logVal E) R :=
    integrable_of_lintegral_pos_neg_lt_top (measurable_logVal hE).aemeasurable hpR
      (lt_top_iff_ne_top.mpr hnR)
  have hR_le : ∫ ω, logVal E ω ∂R ≤ -M := by
    have h := extExpectation_cond_upper_le hE (B := -M) rfl hPM
    rwa [extExpectation_eq_coe_integral hR_int, EReal.coe_le_coe_iff] at h
  have ha_int : Integrable (logVal E) (a • Q₁) := hQ₁_int.smul_measure ENNReal.coe_ne_top
  have hθ_int : Integrable (logVal E) (θ • R) := hR_int.smul_measure ENNReal.coe_ne_top
  have hM_int : Integrable (logVal E) (a • Q₁ + θ • R) :=
    integrable_add_measure.mpr ⟨ha_int, hθ_int⟩
  rw [extExpectation_eq_coe_integral hM_int, integral_add_measure ha_int hθ_int,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure, EReal.coe_le_coe_iff]
  change (a : ℝ) * m₁ + (θ : ℝ) * (∫ ω, logVal E ω ∂R) ≤ c
  have h1 : (a : ℝ) * m₁ + (θ : ℝ) * (∫ ω, logVal E ω ∂R) ≤ (a : ℝ) * m₁ + (θ : ℝ) * (-M) := by
    gcongr
  have h2 : (a : ℝ) * m₁ + (θ : ℝ) * (-M) = c := by
    change (c + M) / (m₁ + M) * m₁ + (m₁ - c) / (m₁ + M) * (-M) = c
    field_simp [hden.ne']; ring
  linarith

/-- For any `c < μ = E_{P₁}[log E]` and any `ε > 0`, there is a truncation level `K : ℕ` such that
`P₁(log E ≤ K) > 0`, `-log P₁(log E ≤ K) < ε`, `logVal E` is `P₁[|{logVal E ≤ K}]`-integrable,
and `c < E_{P₁[|{logVal E ≤ K}]}[log E]`. -/
private lemma exists_trunc_cond_gt {P₁ : Measure Ω} [IsProbabilityMeasure P₁] {E : Ω → ℝ≥0∞}
    (hE : Measurable E) (hX_neg : ∫⁻ ω, ENNReal.ofReal (-logVal E ω) ∂P₁ < ⊤)
    {c ε : ℝ} (hc_lt : (c : EReal) < extExpectation P₁ (logVal E)) (hε : 0 < ε) :
    ∃ K : ℕ, P₁ {ω | logVal E ω ≤ (K : ℝ)} ≠ 0 ∧
      -Real.log (P₁.real {ω | logVal E ω ≤ (K : ℝ)}) < ε ∧
      Integrable (logVal E) (P₁[|{ω | logVal E ω ≤ (K : ℝ)}]) ∧
      c < ∫ ω, logVal E ω ∂(P₁[|{ω | logVal E ω ≤ (K : ℝ)}]) := by
  let A : ℕ → Set Ω := fun K ↦ {ω | logVal E ω ≤ (K : ℝ)}
  have hAm : ∀ K, MeasurableSet (A K) := fun K ↦
    measurableSet_le (measurable_logVal hE) measurable_const
  have hA_mono : Monotone A := fun m n hmn ω (hω : logVal E ω ≤ (m : ℝ)) ↦
    hω.trans (Nat.cast_le.mpr hmn)
  have hA_union : ⋃ K : ℕ, A K = univ := by
    ext ω
    simp only [mem_iUnion, mem_univ, iff_true]
    exact exists_nat_ge (logVal E ω)
  have hP_tend : Tendsto (fun K : ℕ ↦ P₁ (A K)) atTop (𝓝 1) := by
    have h := tendsto_measure_iUnion_atTop (μ := P₁) hA_mono
    dsimp only [Function.comp_def] at h
    rwa [hA_union, measure_univ] at h
  have hPreal_tend : Tendsto (fun K : ℕ ↦ P₁.real (A K)) atTop (𝓝 1) :=
    ((ENNReal.continuousAt_toReal (by simp : (1 : ℝ≥0∞) ≠ ⊤)).tendsto.comp hP_tend).congr
      fun K ↦ by simp [measureReal_def]
  have hlog_tend : Tendsto (fun K : ℕ ↦ -Real.log (P₁.real (A K))) atTop (𝓝 0) := by
    simpa [Real.log_one] using ((Real.continuousAt_log one_ne_zero).tendsto.comp hPreal_tend).neg
  let Xp : Ω → ℝ := fun ω ↦ max (logVal E ω) 0
  let Xn : Ω → ℝ := fun ω ↦ max (-logVal E ω) 0
  have hXp_m : Measurable Xp := (measurable_logVal hE).max measurable_const
  have hXn_m : Measurable Xn := (measurable_logVal hE).neg.max measurable_const
  have hXn_int : Integrable Xn P₁ := by
    refine integrable_of_lintegral_pos_neg_lt_top hXn_m.aemeasurable ?_ ?_
    · refine (lintegral_mono fun ω ↦ ?_).trans_lt hX_neg
      rcases le_total (-logVal E ω) 0 with h | h
      · simp [Xn, max_eq_right h, ENNReal.ofReal_of_nonpos h]
      · simp [Xn, max_eq_left h]
    · have h0 : ∀ ω, ENNReal.ofReal (-Xn ω) = 0 := fun ω ↦
        ENNReal.ofReal_of_nonpos (neg_nonpos.mpr (le_max_right _ _))
      simp [h0]
  have hcond_int : ∀ K : ℕ, P₁ (A K) ≠ 0 → Integrable (logVal E) (P₁[|A K]) := fun K hPK ↦ by
    have hprob := cond_isProbabilityMeasure hPK
    have hn : ∫⁻ ω, ENNReal.ofReal (-logVal E ω) ∂(P₁[|A K]) < ⊤ := by
      rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
      exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hPK))
        ((setLIntegral_le_lintegral (A K) _).trans_lt hX_neg)
    exact integrable_of_lintegral_pos_neg_lt_top (measurable_logVal hE).aemeasurable
      (lintegral_pos_cond_le_top hE rfl hPK) hn
  have hcond_eq : ∀ K : ℕ, P₁ (A K) ≠ 0 →
      ∫ ω, logVal E ω ∂(P₁[|A K]) = (P₁.real (A K))⁻¹ * ∫ ω in A K, logVal E ω ∂P₁ :=
    fun K _ ↦ by
      rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, measureReal_def,
        smul_eq_mul]
  have hmean_gt : ∀ᶠ K : ℕ in atTop, P₁ (A K) ≠ 0 → c < ∫ ω, logVal E ω ∂(P₁[|A K]) := by
    by_cases hXp_top : ∫⁻ ω, ENNReal.ofReal (logVal E ω) ∂P₁ = ⊤
    · have hXn_set_tend : Tendsto (fun K : ℕ ↦ ∫ ω in A K, Xn ω ∂P₁) atTop (𝓝 (∫ ω, Xn ω ∂P₁)) := by
        have h := tendsto_integral_of_dominated_convergence (bound := Xn)
          (fun K ↦ (hXn_m.indicator (hAm K)).aestronglyMeasurable) hXn_int
          (fun K ↦ ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ ↦ le_max_right _ _) _)]
            exact indicator_le_self' (fun _ _ ↦ le_max_right _ _) ω)
          (ae_of_all _ fun ω ↦ by
            obtain ⟨K₀, hK₀⟩ := exists_nat_ge (logVal E ω)
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [eventually_ge_atTop K₀] with K hK
            exact (indicator_of_mem (hK₀.trans (Nat.cast_le.mpr hK)) _).symm)
        simpa only [integral_indicator (hAm _)] using h
      let f : ℕ → Ω → ℝ≥0∞ := fun K ↦ (A K).indicator (fun ω ↦ ENNReal.ofReal (logVal E ω))
      have hf_m : ∀ K, Measurable (f K) := fun K ↦
        (ENNReal.measurable_ofReal.comp (measurable_logVal hE)).indicator (hAm K)
      have hf_mono : Monotone f := fun _ _ hmn ω ↦
        indicator_le_indicator_of_subset (hA_mono hmn) (fun _ ↦ zero_le) ω
      have hf_sup : (fun ω ↦ ⨆ K : ℕ, f K ω) = fun ω ↦ ENNReal.ofReal (logVal E ω) := by
        ext ω
        refine le_antisymm (iSup_le fun K ↦ indicator_le_self _ _ ω) ?_
        obtain ⟨K, hK⟩ := exists_nat_ge (logVal E ω)
        refine le_iSup_of_le K ?_
        dsimp only [f]; rw [indicator_of_mem hK]
      have hlin_ind : ∀ K, ∫⁻ ω in A K, ENNReal.ofReal (logVal E ω) ∂P₁ = ∫⁻ ω, f K ω ∂P₁ :=
        fun K ↦ (lintegral_indicator (hAm K) _).symm
      have hsup_top : ⨆ K : ℕ, ∫⁻ ω in A K, ENNReal.ofReal (logVal E ω) ∂P₁ = ⊤ := by
        simp_rw [hlin_ind]
        rw [← lintegral_iSup hf_m hf_mono, hf_sup, hXp_top]
      set T : ℝ := max (|c| + ∫ ω, Xn ω ∂P₁ + 2) 1
      obtain ⟨K₀, hK₀⟩ := lt_iSup_iff.mp (hsup_top ▸ ENNReal.ofReal_lt_top :
        ENNReal.ofReal T < ⨆ K : ℕ, ∫⁻ ω in A K, ENNReal.ofReal (logVal E ω) ∂P₁)
      filter_upwards [eventually_ge_atTop K₀,
        hPreal_tend.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
        hXn_set_tend.eventually (gt_mem_nhds (by linarith : ∫ ω, Xn ω ∂P₁ < ∫ ω, Xn ω ∂P₁ + 1))]
        with K hK hPK_pos hXnK hPK_ne
      rw [hcond_eq K hPK_ne]
      have hXp_int_AK : IntegrableOn Xp (A K) P₁ :=
        IntegrableOn.of_bound (measure_lt_top P₁ (A K)) hXp_m.aestronglyMeasurable (K : ℝ)
          (ae_restrict_of_forall_mem (hAm K) fun ω (hω : logVal E ω ≤ (K : ℝ)) ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
            exact max_le hω (Nat.cast_nonneg K))
      have hXp_ge : T ≤ ∫ ω in A K, Xp ω ∂P₁ := by
        have hlin : ∫⁻ ω in A K, ENNReal.ofReal (logVal E ω) ∂P₁ =
            ∫⁻ ω in A K, ENNReal.ofReal (Xp ω) ∂P₁ := by
          refine setLIntegral_congr_fun (hAm K) fun ω _ ↦ ?_
          rcases le_total (logVal E ω) 0 with hx | hx
          · simp [Xp, max_eq_right hx, ENNReal.ofReal_of_nonpos hx]
          · simp [Xp, max_eq_left hx]
        have hmon : ∫⁻ ω in A K₀, ENNReal.ofReal (logVal E ω) ∂P₁ ≤
            ∫⁻ ω in A K, ENNReal.ofReal (Xp ω) ∂P₁ :=
          (lintegral_mono_set (hA_mono hK)).trans_eq hlin
        rw [← ofReal_integral_eq_lintegral_ofReal (hXp_int_AK)
          (ae_of_all _ fun _ ↦ le_max_right _ _)] at hmon
        exact (ENNReal.ofReal_le_ofReal_iff
          (integral_nonneg fun _ ↦ le_max_right _ _)).mp (hK₀.le.trans hmon)
      have hsub : ∫ ω in A K, logVal E ω ∂P₁ =
          ∫ ω in A K, Xp ω ∂P₁ - ∫ ω in A K, Xn ω ∂P₁ := by
        rw [← integral_sub hXp_int_AK hXn_int.integrableOn]
        congr 1 with ω; exact real_eq_posPart_sub_negPart (logVal E ω)
      rw [hsub]
      have hinv_ge1 : 1 ≤ (P₁.real (A K))⁻¹ :=
        one_le_inv₀ (by linarith) |>.mpr measureReal_le_one
      have hT1 : |c| + ∫ ω, Xn ω ∂P₁ + 2 ≤ T := le_max_left _ _
      have hdiff_gt : max c 0 + 1 ≤ ∫ ω in A K, Xp ω ∂P₁ - ∫ ω in A K, Xn ω ∂P₁ := by
        have : max c 0 ≤ |c| := max_le (le_abs_self c) (abs_nonneg c)
        linarith
      have hdiff_pos : 0 < ∫ ω in A K, Xp ω ∂P₁ - ∫ ω in A K, Xn ω ∂P₁ := by
        have : 0 ≤ max c 0 := le_max_right _ _
        linarith
      nlinarith [le_max_left c 0]
    · have hX_int : Integrable (logVal E) P₁ :=
        integrable_of_lintegral_pos_neg_lt_top (measurable_logVal hE).aemeasurable
          (lt_top_iff_ne_top.mpr hXp_top) hX_neg
      rw [extExpectation_eq_coe_integral hX_int, EReal.coe_lt_coe_iff] at hc_lt
      have hX_set_tend : Tendsto (fun K : ℕ ↦ ∫ ω in A K, logVal E ω ∂P₁)
          atTop (𝓝 (∫ ω, logVal E ω ∂P₁)) := by
        have h := tendsto_integral_of_dominated_convergence (bound := fun ω ↦ ‖logVal E ω‖)
          (fun K ↦ ((measurable_logVal hE).indicator (hAm K)).aestronglyMeasurable) hX_int.norm
          (fun K ↦ ae_of_all _ fun ω ↦ by
            by_cases hω : ω ∈ A K <;> simp [indicator_of_mem, indicator_of_notMem, hω])
          (ae_of_all _ fun ω ↦ by
            obtain ⟨K₀, hK₀⟩ := exists_nat_ge (logVal E ω)
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [eventually_ge_atTop K₀] with K hK
            exact (indicator_of_mem (hK₀.trans (Nat.cast_le.mpr hK)) _).symm)
        simpa only [integral_indicator (hAm _)] using h
      have hquot : Tendsto (fun K : ℕ ↦ (P₁.real (A K))⁻¹ * ∫ ω in A K, logVal E ω ∂P₁)
          atTop (𝓝 (∫ ω, logVal E ω ∂P₁)) := by
        simpa using (hPreal_tend.inv₀ one_ne_zero).mul hX_set_tend
      filter_upwards [hquot.eventually (lt_mem_nhds hc_lt)] with K hK hPK_ne
      rwa [hcond_eq K hPK_ne]
  obtain ⟨K, hPK_pos, hlog_lt, hmean⟩ :=
    ((hPreal_tend.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
      ((hlog_tend.eventually (gt_mem_nhds hε)).and hmean_gt)).exists
  have hPK_ne : P₁ (A K) ≠ 0 := fun h0 ↦ by
    have : P₁.real (A K) = 0 := by simp [measureReal_def, h0]
    linarith
  exact ⟨K, hPK_ne, hlog_lt, hcond_int K hPK_ne, hmean hPK_ne⟩

/-- **Duality, part (d)** (`prp:duality`(d), Step 6): if `x₀ < c < μ` and `s_max = 0`, then
`𝒥(c) = 𝒟(c) = 0` and the infimum defining `𝒟(c)` is not attained. -/
theorem duality_of_sMax_eq_zero {P₁ : Measure Ω} [IsProbabilityMeasure P₁] {E : Ω → ℝ≥0∞}
    (hE : Measurable E) (hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤)
    (hX_neg : ∫⁻ ω, ENNReal.ofReal (-logVal E ω) ∂P₁ < ⊤) {c : ℝ}
    (hc_lt : (c : EReal) < extExpectation P₁ (logVal E))
    (hs0 : dualitySMax P₁ E = 0) :
    dualityDual P₁ E c = 0 ∧
      infoProjection P₁ E c = 0 ∧
      ∀ Q ∈ dualityAdmissibleSet P₁ E c, klDiv Q P₁ ≠ infoProjection P₁ E c := by
  have hJ0 : dualityDual P₁ E c = 0 := by
    rw [dualityDual_def]
    refine nonpos_iff_eq_zero.mp (iSup₂_le fun s ⟨hs_nn, hs_fin⟩ ↦ ?_)
    have hs_eq : s = 0 := le_antisymm
      (ENNReal.ofReal_eq_zero.mp (nonpos_iff_eq_zero.mp
        (hs0 ▸ ofReal_le_dualitySMax hs_nn hs_fin))) hs_nn
    simp [hs_eq]
  have hD0 : infoProjection P₁ E c = 0 := by
    refine nonpos_iff_eq_zero.mp (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
    rw [zero_add]
    have hεR : (0 : ℝ) < (ε : ℝ) := hε
    obtain ⟨K, hPK, hlogK, hK_int, hc_lt_mK⟩ :=
      exists_trunc_cond_gt hE hX_neg hc_lt (half_pos hεR)
    set PK : Measure Ω := P₁[|{ω | logVal E ω ≤ (K : ℝ)}]
    have hprobPK : IsProbabilityMeasure PK := cond_isProbabilityMeasure hPK
    set mK : ℝ := ∫ ω, logVal E ω ∂PK
    have hdiff : 0 < mK - c := sub_pos.mpr hc_lt_mK
    set δ : ℝ := (ε : ℝ) / (4 * (mK - c))
    have hδ : 0 < δ := div_pos hεR (by linarith)
    have htop : negLogMGF P₁ E (0 + δ / 2) = ⊤ :=
      negLogMGF_eq_top_of_dualitySMax_lt (by linarith)
        (by rw [hs0]; exact ENNReal.ofReal_pos.mpr (by linarith))
    obtain ⟨M, hM_ge, hPM_pos, htail⟩ := exists_tail_ge_of_negLogMGF_eq_top hE_ae le_rfl hδ htop
      (max (2 * |mK| + 1) (1 - c))
    have hM_ge1 : 2 * |mK| + 1 ≤ M := (le_max_left _ _).trans hM_ge
    have hM_ge2 : 1 - c ≤ M := (le_max_right _ _).trans hM_ge
    have hden : 0 < mK + M := by linarith [neg_abs_le mK, abs_nonneg mK]
    have hM_div : M / (mK + M) ≤ 2 := by
      rw [div_le_iff₀ hden]; linarith [neg_abs_le mK]
    have hmix := mix_mem_dualityAdmissibleSet hE cond_absolutelyContinuous hK_int hc_lt_mK
      (by linarith) hPM_pos.ne'
    set R : Measure Ω := P₁[|{ω | logVal E ω ≤ -M}]
    have hprobR : IsProbabilityMeasure R := cond_isProbabilityMeasure hPM_pos.ne'
    set θ : ℝ≥0 := ⟨(mK - c) / (mK + M), div_nonneg hdiff.le hden.le⟩
    set a : ℝ≥0 := ⟨(c + M) / (mK + M), div_nonneg (by linarith) hden.le⟩
    have ha_le1 : (a : ℝ≥0∞) ≤ 1 := by
      rw [← ENNReal.coe_one, ENNReal.coe_le_coe]
      exact le_trans (le_add_right le_rfl) hmix.1.le
    have hklPK : klDiv PK P₁ = ENNReal.ofReal (-Real.log (P₁.real {ω | logVal E ω ≤ (K : ℝ)})) :=
      klDiv_cond_self (measurableSet_le (measurable_logVal hE) measurable_const) hPK
    have hklR : klDiv R P₁ = ENNReal.ofReal (-Real.log (P₁.real {ω | logVal E ω ≤ -M})) :=
      klDiv_cond_self (measurableSet_le (measurable_logVal hE) measurable_const) hPM_pos.ne'
    have hterm1 : (a : ℝ≥0∞) * klDiv PK P₁ ≤ ENNReal.ofReal ((ε : ℝ) / 2) := by
      calc (a : ℝ≥0∞) * klDiv PK P₁ ≤ 1 * klDiv PK P₁ := mul_le_mul_left ha_le1 _
        _ = ENNReal.ofReal (-Real.log (P₁.real {ω | logVal E ω ≤ (K : ℝ)})) := by
            rw [one_mul, hklPK]
        _ ≤ ENNReal.ofReal ((ε : ℝ) / 2) := ENNReal.ofReal_le_ofReal hlogK.le
    have hterm2 : (θ : ℝ≥0∞) * klDiv R P₁ ≤ ENNReal.ofReal ((ε : ℝ) / 2) := by
      rw [hklR, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul θ.coe_nonneg]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : (θ : ℝ) * (-Real.log (P₁.real {ω | logVal E ω ≤ -M})) ≤
          (θ : ℝ) * ((0 + δ) * M) := mul_le_mul_of_nonneg_left htail θ.coe_nonneg
      have h2 : (θ : ℝ) * ((0 + δ) * M) = (mK - c) * δ * (M / (mK + M)) := by
        change (mK - c) / (mK + M) * ((0 + δ) * M) = _; ring
      have h3 : (mK - c) * δ = (ε : ℝ) / 4 := by dsimp only [δ]; field_simp [hdiff.ne']
      have h4 : (mK - c) * δ * (M / (mK + M)) ≤ (ε : ℝ) / 4 * 2 := by
        rw [h3]; exact mul_le_mul_of_nonneg_left hM_div (by positivity)
      linarith
    have hkl_mix : klDiv (a • PK + θ • R) P₁ ≤ (ε : ℝ≥0∞) := by
      calc klDiv (a • PK + θ • R) P₁
          ≤ (a : ℝ≥0∞) * klDiv PK P₁ + (θ : ℝ≥0∞) * klDiv R P₁ :=
            TauCeti.klDiv_smul_add_smul_le (μ := PK) (ν := R) (ρ := P₁) hmix.1
        _ ≤ ENNReal.ofReal ((ε : ℝ) / 2) + ENNReal.ofReal ((ε : ℝ) / 2) := add_le_add hterm1 hterm2
        _ = (ε : ℝ≥0∞) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves,
              ENNReal.ofReal_coe_nnreal]
    exact (infoProjection_le_klDiv hmix.2).trans hkl_mix
  refine ⟨hJ0, hD0, fun Q hQ hQmin ↦ ?_⟩
  obtain ⟨_, _, _, hle⟩ := mem_dualityAdmissibleSet_iff.mp hQ
  rw [hD0, klDiv_eq_zero_iff] at hQmin
  subst hQmin
  exact hc_lt.not_ge hle

end BoundaryAndZeroMaxTilt

end Papers.arxiv_2609_27766
