module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanuka Eshima, Amedeo Roberto Esposito,
   Andrea Paudice, "A One-Sided McDiarmid-Type Inequality for Heavy Tails via Reverse KL
   Tensorization", arXiv:2610.21103, https://arxiv.org/abs/2610.21103. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21103.CoordinateGap
public import Papers.arxiv_2610_21103.ReverseKLTensorization

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# One-Sided Heavy-Tailed McDiarmid Inequality via Reverse KL Tensorization

This module formalizes Theorem 3.1 and its proof from Section 3.1 of
`arXiv:2610.21103`, formalized in Lean under standard Lean axioms:

1. **Scalar exponential-polynomial inequality**: for `u ≥ 0` and
   `1 < p ≤ 2`, `exp (-u) ≤ 1 - u + u ^ p / p`.
2. **Coordinatewise and global cumulant generating function bounds**: under `1 < p ≤ 2` and
`mcdiarmidVarianceENN P f p < ⊤`,
   each coordinatewise centered log-MGF is bounded a.e. by `(β ^ p / p) * condGapMoment P f p k`,
   and the global centered log-MGF satisfies
   `log ∫ exp (β * (f x - ∫ f)) ≤ mcdiarmidVariance P f p * β ^ p / p`.
3. **One-sided heavy-tailed McDiarmid inequality**:
   - Chernoff bound and optimized exponential upper-tail bound for
     `0 < mcdiarmidVarianceENN P f p < ⊤` and `0 < t`;
   - degenerate `mcdiarmidVarianceENN P f p = 0` case: almost-sure constancy of `f` and zero
     upper-deviation probability;
   - high-probability confidence bound holding for all `mcdiarmidVarianceENN P f p < ⊤` and
     `δ ∈ Set.Ioo 0 1`;
   - exact equivalence between the exponential upper-tail bound (`∀ t > 0`) and the confidence
     bound (`∀ δ ∈ (0, 1)`);
   - pushforward versions for mutually independent random variables `X : Fin n → Ω → 𝒳`.

## Main declarations

* `Papers.arxiv_2610_21103.exp_neg_le_one_sub_add_rpow_div`
* `Papers.arxiv_2610_21103.condCoordCGF_ae_le_condGapMoment`
* `Papers.arxiv_2610_21103.log_integral_exp_mul_sub_integral_le`
* `Papers.arxiv_2610_21103.probReal_sub_integral_ge_le_exp_chernoff`
* `Papers.arxiv_2610_21103.probReal_sub_integral_ge_le_exp`,
  `Papers.arxiv_2610_21103.measure_sub_integral_ge_le_exp`
* `Papers.arxiv_2610_21103.ae_eq_integral_of_mcdiarmidVarianceENN_eq_zero`,
  `Papers.arxiv_2610_21103.measure_sub_integral_ge_eq_zero_of_mcdiarmidVarianceENN_eq_zero`
* `Papers.arxiv_2610_21103.probReal_sub_integral_le_confidence`,
  `Papers.arxiv_2610_21103.measure_sub_integral_le_confidence`
* `Papers.arxiv_2610_21103.tail_bound_iff_confidence_bound`
* `Papers.arxiv_2610_21103.probReal_map_sub_integral_ge_le_exp`,
  `Papers.arxiv_2610_21103.probReal_map_sub_integral_le_confidence`

## Source correspondence

* `main_arxiv.tex` (`arXiv:2610.21103`): `\label{thm:heavy-tail}`, and
  `\label{eq:reverse_chernoff}`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter Function
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_21103

section ScalarAndCGF

/-- **Scalar inequality**: for `u ≥ 0` and `1 < p ≤ 2`,
`exp (-u) ≤ 1 - u + u ^ p / p`. -/
theorem exp_neg_le_one_sub_add_rpow_div {u p : ℝ} (hu : 0 ≤ u) (hp1 : 1 < p) (hp2 : p ≤ 2) :
    Real.exp (-u) ≤ 1 - u + u ^ p / p := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp [Real.zero_rpow hp0.ne']
  · let φ : ℝ → ℝ := fun t ↦ 1 - t + t ^ p / p - Real.exp (-t)
    let φ' : ℝ → ℝ := fun t ↦ -1 + t ^ (p - 1) + Real.exp (-t)
    have hφ0 : φ 0 = 0 := by simp [φ, Real.zero_rpow hp0.ne']
    have hcont : ContinuousOn φ (Icc 0 u) := by
      refine (((continuous_const.sub continuous_id).add
        ((Real.continuous_rpow_const hp0.le).div_const p)).sub
        (Real.continuous_exp.comp continuous_id.neg)).continuousOn
    have hderiv : ∀ x ∈ Ioo 0 u, HasDerivAt φ (φ' x) x := fun x hx ↦ by
      have h1 := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
      have h2 : HasDerivAt (fun t : ℝ ↦ t ^ p / p) (x ^ (p - 1)) x := by
        simpa [mul_div_cancel_left₀ _ hp0.ne'] using
          (Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.1.ne')).div_const p
      have h3 := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg
      have hsum := ((h1.add h2).sub h3).congr_deriv (show (0 - 1) + x ^ (p - 1) -
        Real.exp (-x) * -1 = φ' x by dsimp [φ']; ring)
      exact hsum.congr_of_eventuallyEq (EventuallyEq.of_eq (by ext t; simp [φ]))
    obtain ⟨c, ⟨hc0, _⟩, hc_slope⟩ := exists_hasDerivAt_eq_slope φ φ' hu_pos hcont hderiv
    have hφ'_nonneg : 0 ≤ φ' c := by
      dsimp only [φ']
      rcases le_or_gt c 1 with hc1 | hc1
      · have hpow : c ≤ c ^ (p - 1) := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_ge hc0 hc1 (by linarith : p - 1 ≤ 1)
        have hexp : 1 - c ≤ Real.exp (-c) := by linarith [add_one_le_exp (-c)]
        linarith
      · have hpow : 1 ≤ c ^ (p - 1) := Real.one_le_rpow hc1.le (by linarith)
        have hexp : 0 < Real.exp (-c) := Real.exp_pos (-c)
        linarith
    have hdiff_nonneg : 0 ≤ φ u := by
      rw [hφ0, sub_zero, sub_zero, eq_div_iff hu_pos.ne'] at hc_slope
      nlinarith
    dsimp only [φ] at hdiff_nonneg
    linarith

private lemma measurable_update_coord {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (x : Fin n → 𝒳) (k : Fin n) : Measurable (fun z ↦ Function.update x k z) := by
  refine Measurable.of_eval fun i ↦ ?_; by_cases hik : i = k
  · subst hik; simp only [Function.update_self]; exact measurable_id
  · simpa only [Function.update_of_ne hik] using measurable_const

/-- **Coordinatewise CGF bound**: under `1 < p ≤ 2` and
`mcdiarmidVarianceENN P f p < ⊤`, for every `β > 0` and coordinate `k`, almost everywhere under
`Measure.pi P` we have
`log ∫ exp (β * f (update x k z)) d(P k) - β * ∫ f (update x k z) d(P k) ≤
(β ^ p / p) * condGapMoment P f p k x`. -/
theorem condCoordCGF_ae_le_condGapMoment
    {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Fin n → Measure 𝒳}
    [∀ j, IsProbabilityMeasure (P j)] {f : (Fin n → 𝒳) → ℝ} (hf : Measurable f)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hV : mcdiarmidVarianceENN P f p < ⊤)
    {β : ℝ} (hβ : 0 < β) (k : Fin n) :
    ∀ᵐ x ∂(Measure.pi P),
      Integrable (fun z ↦ Real.exp (β * f (Function.update x k z))) (P k) ∧
      0 < ∫ z, Real.exp (β * f (Function.update x k z)) ∂(P k) ∧
      Real.log (∫ z, Real.exp (β * f (Function.update x k z)) ∂(P k)) -
        β * ∫ z, f (Function.update x k z) ∂(P k) ≤
      β ^ p / p * condGapMoment P f p k x := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  have hf_int := integrable_of_mcdiarmidVarianceENN_lt_top hf hp1 hV
  have hslice_f_int : ∀ᵐ x ∂(Measure.pi P),
      Integrable (fun z ↦ f (Function.update x k z)) (P k) :=
    (TauCeti.measurePreserving_update_prod_pi P k).integrable_comp_of_integrable
      hf_int |>.prod_right_ae
  have htop := coordEssSup_lt_top_ae hp1 hV k
  have hmom_lt := condGapMomentENN_lt_top_ae hV k
  have hmom_eq := condGapMoment_ae_eq_condCoordExpectation hf hp1 hV k
  filter_upwards [hslice_f_int, htop, hmom_lt, hmom_eq] with x hfx_int hx_top hx_mom_lt hx_mom_eq
  let s : ℝ := coordEssSupReal P f k x
  let g : 𝒳 → ℝ := fun z ↦ coordGap P f k (Function.update x k z)
  have hg_eq : ∀ z, g z = s - f (Function.update x k z) := fun z ↦ by
    simp only [g, s, coordGap_def, coordEssSupReal_update_self]
  have hf_eq : ∀ z, f (Function.update x k z) = s - g z := fun z ↦ by linarith [hg_eq z]
  have hg_meas : Measurable g := (measurable_coordGap P hf k).comp (measurable_update_coord x k)
  have hg_nonneg : ∀ᵐ z ∂(P k), 0 ≤ g z := by
    filter_upwards [ae_le_coordEssSupReal hx_top] with z hz
    rw [hg_eq]
    exact sub_nonneg.2 hz
  have hg_int : Integrable g (P k) := by
    have : g = fun z ↦ s - f (Function.update x k z) := funext hg_eq
    rw [this]
    exact (integrable_const s).sub hfx_int
  have hgp_int : Integrable (fun z ↦ g z ^ p) (P k) := by
    refine ⟨(hg_meas.pow_const p).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hbot : coordEssSup P f k x ≠ ⊥ := (bot_lt_coordEssSup f k x).ne'
    have hcoe : ((s : ℝ) : EReal) = coordEssSup P f k x := EReal.coe_toReal hx_top.ne hbot
    have hae_enorm : (fun z ↦ ‖g z ^ p‖ₑ) =ᵐ[P k]
        fun z ↦ (coordGapENN P f k (Function.update x k z)) ^ p := by
      filter_upwards [hg_nonneg] with z hz
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg hz p),
        ← ENNReal.ofReal_rpow_of_nonneg hz hp0.le]
      congr 1
      rw [coordGapENN_def, coordEssSup_update_self, hg_eq, ← hcoe, ← EReal.coe_sub,
        EReal.real_coe_toENNReal]
    rw [lintegral_congr_ae hae_enorm]
    exact hx_mom_lt
  have hexp_g_int : Integrable (fun z ↦ Real.exp (-β * g z)) (P k) := by
    refine (integrable_const (1 : ℝ)).mono'
      ((hg_meas.const_mul (-β)).exp).aestronglyMeasurable ?_
    filter_upwards [hg_nonneg] with z hz
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith
  have hexp_g_pos : 0 < ∫ z, Real.exp (-β * g z) ∂(P k) :=
    (integral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun z ↦ (Real.exp_pos _).le) hexp_g_int).2
      (by rw [Function.support_eq_univ (fun z ↦ (Real.exp_pos _).ne'), measure_univ]; exact one_pos)
  have hexp_f_eq : (fun z ↦ Real.exp (β * f (Function.update x k z))) =
      fun z ↦ Real.exp (β * s) * Real.exp (-β * g z) := by
    ext z
    rw [hf_eq z, mul_sub, sub_eq_add_neg, Real.exp_add]
    ring_nf
  have hexp_f_int : Integrable (fun z ↦ Real.exp (β * f (Function.update x k z))) (P k) := by
    rw [hexp_f_eq]
    exact hexp_g_int.const_mul (Real.exp (β * s))
  have hexp_f_int_val : ∫ z, Real.exp (β * f (Function.update x k z)) ∂(P k) =
      Real.exp (β * s) * ∫ z, Real.exp (-β * g z) ∂(P k) := by
    rw [hexp_f_eq, integral_const_mul]
  have hexp_f_pos : 0 < ∫ z, Real.exp (β * f (Function.update x k z)) ∂(P k) := by
    rw [hexp_f_int_val]
    exact mul_pos (Real.exp_pos _) hexp_g_pos
  refine ⟨hexp_f_int, hexp_f_pos, ?_⟩
  have hlog_eq : Real.log (∫ z, Real.exp (β * f (Function.update x k z)) ∂(P k)) -
      β * ∫ z, f (Function.update x k z) ∂(P k) =
      Real.log (∫ z, Real.exp (-β * g z) ∂(P k)) + β * ∫ z, g z ∂(P k) := by
    have hf_int_val : ∫ z, f (Function.update x k z) ∂(P k) = s - ∫ z, g z ∂(P k) := by
      have : (fun z ↦ f (Function.update x k z)) = fun z ↦ s - g z := funext hf_eq
      rw [this, integral_sub (integrable_const s) hg_int, integral_const, probReal_univ,
        smul_eq_mul, one_mul]
    rw [hexp_f_int_val, Real.log_mul (Real.exp_pos _).ne' hexp_g_pos.ne', Real.log_exp, hf_int_val]
    ring
  have hae_scalar : ∀ᵐ z ∂(P k),
      Real.exp (-β * g z) ≤ 1 - β * g z + (β ^ p / p) * g z ^ p := by
    filter_upwards [hg_nonneg] with z hz
    have hsc := exp_neg_le_one_sub_add_rpow_div (mul_nonneg hβ.le hz) hp1 hp2
    rw [← neg_mul] at hsc
    rwa [Real.mul_rpow hβ.le hz, mul_div_right_comm] at hsc
  have hrhs_int : Integrable (fun z ↦ 1 - β * g z + (β ^ p / p) * g z ^ p) (P k) :=
    ((integrable_const (1 : ℝ)).sub (hg_int.const_mul β)).add (hgp_int.const_mul (β ^ p / p))
  have hint_le : ∫ z, Real.exp (-β * g z) ∂(P k) ≤
      1 - β * ∫ z, g z ∂(P k) + (β ^ p / p) * ∫ z, g z ^ p ∂(P k) := by
    calc
      ∫ z, Real.exp (-β * g z) ∂(P k)
          ≤ ∫ z, (1 - β * g z + (β ^ p / p) * g z ^ p) ∂(P k) :=
        integral_mono_ae hexp_g_int hrhs_int hae_scalar
      _ = 1 - β * ∫ z, g z ∂(P k) + (β ^ p / p) * ∫ z, g z ^ p ∂(P k) := by
        have hi1 : Integrable (fun z ↦ 1 - β * g z) (P k) :=
          (integrable_const (1 : ℝ)).sub (hg_int.const_mul β)
        have hi2 : Integrable (fun z ↦ (β ^ p / p) * g z ^ p) (P k) :=
          hgp_int.const_mul (β ^ p / p)
        have hi3 : Integrable (fun z ↦ β * g z) (P k) := hg_int.const_mul β
        rw [integral_add hi1 hi2, integral_sub (integrable_const (1 : ℝ)) hi3,
          integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
          integral_const_mul]
  have hlog_le : Real.log (∫ z, Real.exp (-β * g z) ∂(P k)) ≤
      ∫ z, Real.exp (-β * g z) ∂(P k) - 1 :=
    Real.log_le_sub_one_of_pos hexp_g_pos
  have hgp_eq_mom : ∫ z, g z ^ p ∂(P k) = condGapMoment P f p k x := by
    rw [hx_mom_eq, condCoordExpectation_apply]
  rw [hgp_eq_mom] at hint_le
  rw [hlog_eq]
  linarith

/-- Under `1 < p` and `mcdiarmidVarianceENN P f p < ⊤`, `exp (β * (f x - ∫ f))` is integrable
for every `β ≥ 0`. -/
theorem integrable_exp_mul_sub_integral_of_mcdiarmid
    {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Fin n → Measure 𝒳}
    [∀ j, IsProbabilityMeasure (P j)] {f : (Fin n → 𝒳) → ℝ} (hf : Measurable f)
    {p : ℝ} (hp1 : 1 < p) (hV : mcdiarmidVarianceENN P f p < ⊤) {β : ℝ} (hβ : 0 ≤ β) :
    Integrable (fun x ↦ Real.exp (β * (f x - ∫ y, f y ∂(Measure.pi P)))) (Measure.pi P) := by
  obtain ⟨b, hb⟩ := ae_le_const_of_mcdiarmidVarianceENN_lt_top hf hp1 hV
  let C : ℝ := Real.exp (β * (b - ∫ y, f y ∂(Measure.pi P)))
  refine (integrable_const C).mono'
    (((hf.sub measurable_const).const_mul β).exp).aestronglyMeasurable ?_
  filter_upwards [hb] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (sub_le_sub_right hx _) hβ)

/-- **Global centered log-MGF bound**: under `1 < p ≤ 2` and `mcdiarmidVarianceENN P f p < ⊤`,
for every `β ≥ 0`,
`log ∫ exp (β * (f x - ∫ f)) d(Measure.pi P) ≤ mcdiarmidVariance P f p * β ^ p / p`. -/
theorem log_integral_exp_mul_sub_integral_le
    {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Fin n → Measure 𝒳}
    [∀ j, IsProbabilityMeasure (P j)] {f : (Fin n → 𝒳) → ℝ} (hf : Measurable f)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hV : mcdiarmidVarianceENN P f p < ⊤)
    {β : ℝ} (hβ : 0 ≤ β) :
    Real.log (∫ x, Real.exp (β * (f x - ∫ y, f y ∂(Measure.pi P))) ∂(Measure.pi P)) ≤
      mcdiarmidVariance P f p * β ^ p / p := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · simp [Real.zero_rpow hp0.ne']
  · let μ := Measure.pi P
    let m : ℝ := ∫ y, f y ∂μ
    obtain ⟨b, hb⟩ := ae_le_const_of_mcdiarmidVarianceENN_lt_top hf hp1 hV
    let h : (Fin n → 𝒳) → ℝ := fun x ↦ β * (f x - b)
    have hf_int : Integrable f μ := integrable_of_mcdiarmidVarianceENN_lt_top hf hp1 hV
    have hh_meas : Measurable h := (hf.sub measurable_const).const_mul β
    have hh_nonpos : ∀ᵐ x ∂μ, h x ≤ 0 :=
      hb.mono fun x hx ↦ mul_nonpos_of_nonneg_of_nonpos hβ_pos.le (sub_nonpos.2 hx)
    have hh_int : Integrable h μ := (hf_int.sub (integrable_const b)).const_mul β
    have hexp_h_int : Integrable (fun x ↦ Real.exp (h x)) μ := by
      refine (integrable_const (1 : ℝ)).mono' hh_meas.exp.aestronglyMeasurable ?_
      filter_upwards [hh_nonpos] with x hx
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      exact hx
    have hexp_h_pos : 0 < ∫ x, Real.exp (h x) ∂μ :=
      (integral_pos_iff_support_of_nonneg_ae
        (ae_of_all _ fun x ↦ (Real.exp_pos _).le) hexp_h_int).2
        (by rw [Function.support_eq_univ (fun x ↦ (Real.exp_pos _).ne'), measure_univ]
            exact one_pos)
    have hint_h_val : ∫ x, h x ∂μ = β * (m - b) := by
      dsimp only [h]
      rw [integral_const_mul, integral_sub hf_int (integrable_const b), integral_const,
        probReal_univ, smul_eq_mul, one_mul]
    have hlhs_eq : Real.log (∫ x, Real.exp (β * (f x - m)) ∂μ) =
        Real.log (∫ x, Real.exp (h x) ∂μ) - ∫ x, h x ∂μ := by
      have hfun : (fun x ↦ Real.exp (β * (f x - m))) =
          fun x ↦ Real.exp (-β * (m - b)) * Real.exp (h x) := by
        ext x; dsimp only [h]; rw [← Real.exp_add]; congr 1; ring
      rw [hfun, integral_const_mul, Real.log_mul (Real.exp_pos _).ne' hexp_h_pos.ne',
        Real.log_exp, hint_h_val]
      ring
    have h_slice_int : ∀ k : Fin n, ∀ᵐ x ∂μ,
        Integrable (fun z ↦ f (Function.update x k z)) (P k) := fun k ↦
      (TauCeti.measurePreserving_update_prod_pi P k).integrable_comp_of_integrable
        hf_int |>.prod_right_ae
    have h_ae_sum : ∀ᵐ x ∂μ,
        ∑ k : Fin n,
          ENNReal.ofReal (Real.log (∫ z, Real.exp (h (Function.update x k z)) ∂(P k)) -
            ∫ z, h (Function.update x k z) ∂(P k)) ≤
          ENNReal.ofReal (mcdiarmidVariance P f p * β ^ p / p) := by
      filter_upwards [ae_all_iff.2 fun k ↦
          condCoordCGF_ae_le_condGapMoment hf hp1 hp2 hV hβ_pos k,
        ae_all_iff.2 h_slice_int, sum_condGapMoment_ae_le_mcdiarmidVariance hV]
        with x hx_cgf hx_f_int hx_sum_le
      have hterm_le : ∀ k : Fin n,
          ENNReal.ofReal (Real.log (∫ z, Real.exp (h (Function.update x k z)) ∂(P k)) -
            ∫ z, h (Function.update x k z) ∂(P k)) ≤
            ENNReal.ofReal (β ^ p / p * condGapMoment P f p k x) := fun k ↦ by
        obtain ⟨hexp_fk_int, hexp_fk_pos, hk_le⟩ := hx_cgf k
        have hshift_exp : ∫ z, Real.exp (h (Function.update x k z)) ∂(P k) =
            Real.exp (-β * b) * ∫ z, Real.exp (β * f (Function.update x k z)) ∂(P k) := by
          have : (fun z ↦ Real.exp (h (Function.update x k z))) =
              fun z ↦ Real.exp (-β * b) * Real.exp (β * f (Function.update x k z)) := by
            ext z; dsimp only [h]; rw [← Real.exp_add]; congr 1; ring
          rw [this, integral_const_mul]
        have hshift_lin : ∫ z, h (Function.update x k z) ∂(P k) =
            β * ∫ z, f (Function.update x k z) ∂(P k) - β * b := by
          dsimp only [h]
          rw [integral_const_mul, integral_sub (hx_f_int k) (integrable_const b),
            integral_const, probReal_univ, smul_eq_mul, one_mul, mul_sub]
        have heq_diff : Real.log (∫ z, Real.exp (h (Function.update x k z)) ∂(P k)) -
            ∫ z, h (Function.update x k z) ∂(P k) =
            Real.log (∫ z, Real.exp (β * f (Function.update x k z)) ∂(P k)) -
              β * ∫ z, f (Function.update x k z) ∂(P k) := by
          rw [hshift_exp, Real.log_mul (Real.exp_pos _).ne' hexp_fk_pos.ne', Real.log_exp,
            hshift_lin]
          ring
        rw [heq_diff]
        exact ENNReal.ofReal_le_ofReal hk_le
      calc
        ∑ k : Fin n,
            ENNReal.ofReal (Real.log (∫ z, Real.exp (h (Function.update x k z)) ∂(P k)) -
              ∫ z, h (Function.update x k z) ∂(P k))
            ≤ ∑ k : Fin n, ENNReal.ofReal (β ^ p / p * condGapMoment P f p k x) :=
          Finset.sum_le_sum fun k _ ↦ hterm_le k
        _ = ENNReal.ofReal (β ^ p / p * ∑ k : Fin n, condGapMoment P f p k x) := by
          rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun k _ ↦
            mul_nonneg (by positivity) (condGapMoment_nonneg P f p k x)]
        _ ≤ ENNReal.ofReal (mcdiarmidVariance P f p * β ^ p / p) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hmul := mul_le_mul_of_nonneg_left hx_sum_le (by positivity : 0 ≤ β ^ p / p)
          linarith [show β ^ p / p * mcdiarmidVariance P f p =
            mcdiarmidVariance P f p * β ^ p / p by ring]
    have h_ofReal_le : ENNReal.ofReal (Real.log (∫ x, Real.exp (h x) ∂μ) - ∫ x, h x ∂μ) ≤
        ENNReal.ofReal (mcdiarmidVariance P f p * β ^ p / p) :=
      (ofReal_log_integral_exp_sub_integral_le_essSup hh_meas hh_nonpos hh_int).trans
        (essSup_le_of_ae_le _ h_ae_sum)
    have hrhs_nn : 0 ≤ mcdiarmidVariance P f p * β ^ p / p :=
      div_nonneg (mul_nonneg (mcdiarmidVariance_nonneg P f p) (by positivity)) hp0.le
    rw [hlhs_eq]
    exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp h_ofReal_le

end ScalarAndCGF

/-! ### Chernoff Bound, Exponential Tail Bound, Degenerate Case, and Confidence Bound -/

section MainTheorem

/-- **Chernoff bound**: under `1 < p ≤ 2` and
`mcdiarmidVarianceENN P f p < ⊤`, for every `t : ℝ` and `β > 0`,
`((Measure.pi P) {x | t ≤ f x - ∫ f}).toReal ≤ exp (-β * t + mcdiarmidVariance P f p * β ^ p / p)`.
-/
theorem probReal_sub_integral_ge_le_exp_chernoff
    {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Fin n → Measure 𝒳}
    [∀ j, IsProbabilityMeasure (P j)] {f : (Fin n → 𝒳) → ℝ} (hf : Measurable f)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hV : mcdiarmidVarianceENN P f p < ⊤)
    (t : ℝ) {β : ℝ} (hβ : 0 < β) :
    ((Measure.pi P) {x | t ≤ f x - ∫ y, f y ∂(Measure.pi P)}).toReal ≤
      Real.exp (-β * t + mcdiarmidVariance P f p * β ^ p / p) := by
  let μ := Measure.pi P
  let m : ℝ := ∫ y, f y ∂μ
  let E : Set (Fin n → 𝒳) := {x | t ≤ f x - m}
  have hE_meas : MeasurableSet E := measurableSet_le measurable_const (hf.sub measurable_const)
  have hexp_int := integrable_exp_mul_sub_integral_of_mcdiarmid hf hp1 hV hβ.le
  have hexp_pos : 0 < ∫ x, Real.exp (β * (f x - m)) ∂μ :=
    (integral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun x ↦ (Real.exp_pos _).le) hexp_int).2
      (by rw [Function.support_eq_univ (fun x ↦ (Real.exp_pos _).ne'), measure_univ]; exact one_pos)
  have hcgf := log_integral_exp_mul_sub_integral_le hf hp1 hp2 hV hβ.le
  have hmgf : ∫ x, Real.exp (β * (f x - m)) ∂μ ≤
      Real.exp (mcdiarmidVariance P f p * β ^ p / p) := by
    rw [← Real.exp_log hexp_pos]
    exact Real.exp_le_exp.2 hcgf
  have hmarkov : Real.exp (β * t) * (μ E).toReal ≤ ∫ x, Real.exp (β * (f x - m)) ∂μ := by
    have hind : ∀ x, E.indicator (fun _ ↦ Real.exp (β * t)) x ≤ Real.exp (β * (f x - m)) := by
      intro x
      by_cases hx : x ∈ E
      · simp only [hx, indicator_of_mem]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hx hβ.le)
      · simp only [hx, not_false_eq_true, indicator_of_notMem, (Real.exp_pos _).le]
    calc
      Real.exp (β * t) * (μ E).toReal
          = ∫ x, E.indicator (fun _ ↦ Real.exp (β * t)) x ∂μ := by
        rw [integral_indicator_const _ hE_meas, Measure.real, smul_eq_mul, mul_comm]
      _ ≤ ∫ x, Real.exp (β * (f x - m)) ∂μ :=
        integral_mono ((integrable_const _).indicator hE_meas) hexp_int hind
  have hle_prod : Real.exp (β * t) * (μ E).toReal ≤
      Real.exp (mcdiarmidVariance P f p * β ^ p / p) := hmarkov.trans hmgf
  rw [neg_mul, Real.exp_add, Real.exp_neg]
  exact (le_inv_mul_iff₀ (Real.exp_pos (β * t))).2 hle_prod

/-- **One-sided heavy-tailed McDiarmid inequality, real probability form**: under `1 < p ≤ 2`,
`0 < mcdiarmidVarianceENN P f p`, and `mcdiarmidVarianceENN P f p < ⊤`, for every `t > 0`,
`((Measure.pi P) {x | t ≤ f x - ∫ f}).toReal ≤
exp (-(p - 1) / p * (t ^ (p / (p - 1)) / mcdiarmidVariance P f p ^ (1 / (p - 1))))`. -/
theorem probReal_sub_integral_ge_le_exp
    {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Fin n → Measure 𝒳}
    [∀ j, IsProbabilityMeasure (P j)] {f : (Fin n → 𝒳) → ℝ} (hf : Measurable f)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hV_pos : 0 < mcdiarmidVarianceENN P f p) (hV : mcdiarmidVarianceENN P f p < ⊤)
    {t : ℝ} (ht : 0 < t) :
    ((Measure.pi P) {x | t ≤ f x - ∫ y, f y ∂(Measure.pi P)}).toReal ≤
      Real.exp (-(p - 1) / p *
        (t ^ (p / (p - 1)) / mcdiarmidVariance P f p ^ (1 / (p - 1)))) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  have hp_sub : 0 < p - 1 := sub_pos.2 hp1
  let V : ℝ := mcdiarmidVariance P f p
  have hV_real_pos : 0 < V := ENNReal.toReal_pos hV_pos.ne' hV.ne
  let β : ℝ := (t / V) ^ (1 / (p - 1))
  have hβ_pos : 0 < β := Real.rpow_pos_of_pos (div_pos ht hV_real_pos) _
  refine (probReal_sub_integral_ge_le_exp_chernoff hf hp1 hp2 hV t hβ_pos).trans_eq ?_
  congr 1
  have hr_pos : 0 < t / V := div_pos ht hV_real_pos
  have hexp_add : 1 / (p - 1) + 1 = p / (p - 1) := by field_simp; ring
  have hβt : β * t = V * (t / V) ^ (p / (p - 1)) := by
    calc
      β * t = V * ((t / V) ^ (1 / (p - 1)) * (t / V)) := by
        dsimp only [β]; field_simp
      _ = V * (t / V) ^ (1 / (p - 1) + 1) := by
        rw [Real.rpow_add_one hr_pos.ne']
      _ = V * (t / V) ^ (p / (p - 1)) := by rw [hexp_add]
  have hβp : β ^ p = (t / V) ^ (p / (p - 1)) := by
    dsimp only [β]
    rw [← Real.rpow_mul hr_pos.le]
    congr 1
    ring
  have hV_ratio : V * (t / V) ^ (p / (p - 1)) =
      t ^ (p / (p - 1)) / V ^ (1 / (p - 1)) := by
    rw [Real.div_rpow ht.le hV_real_pos.le, ← hexp_add, Real.rpow_add_one hV_real_pos.ne']
    have hVpow_ne : V ^ (1 / (p - 1)) ≠ 0 := (Real.rpow_pos_of_pos hV_real_pos _).ne'
    field_simp
  rw [neg_mul, hβt, hβp, hV_ratio]
  dsimp only [V]
  field_simp
  ring

/-- **One-sided heavy-tailed McDiarmid inequality, `ℝ≥0∞` measure form**. -/
theorem measure_sub_integral_ge_le_exp
    {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Fin n → Measure 𝒳}
    [∀ j, IsProbabilityMeasure (P j)] {f : (Fin n → 𝒳) → ℝ} (hf : Measurable f)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hV_pos : 0 < mcdiarmidVarianceENN P f p) (hV : mcdiarmidVarianceENN P f p < ⊤)
    {t : ℝ} (ht : 0 < t) :
    (Measure.pi P) {x | t ≤ f x - ∫ y, f y ∂(Measure.pi P)} ≤
      ENNReal.ofReal (Real.exp (-(p - 1) / p *
        (t ^ (p / (p - 1)) / mcdiarmidVariance P f p ^ (1 / (p - 1))))) := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top (Measure.pi P) _)]
  exact ENNReal.ofReal_le_ofReal (probReal_sub_integral_ge_le_exp hf hp1 hp2 hV_pos hV ht)

/-- **Degenerate `V = 0` almost-sure constancy**: if `1 < p` and `mcdiarmidVarianceENN P f p = 0`,
then `f` is `Measure.pi P`-almost surely equal to its expectation. -/
theorem ae_eq_integral_of_mcdiarmidVarianceENN_eq_zero
    {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Fin n → Measure 𝒳}
    [∀ j, IsProbabilityMeasure (P j)] {f : (Fin n → 𝒳) → ℝ} (hf : Measurable f)
    {p : ℝ} (hp1 : 1 < p) (hV0 : mcdiarmidVarianceENN P f p = 0) :
    f =ᵐ[Measure.pi P] fun _ ↦ ∫ y, f y ∂(Measure.pi P) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  have hV_lt : mcdiarmidVarianceENN P f p < ⊤ := by simp [hV0]
  have hLp := eLpNorm_sub_integral_le_of_mcdiarmid hf hp1 hV_lt
  have hV_real : mcdiarmidVariance P f p = 0 := by simp [mcdiarmidVariance_def, hV0]
  rw [hV_real, Real.zero_rpow (one_div_pos.2 hp0).ne', mul_zero, ENNReal.ofReal_zero,
    nonpos_iff_eq_zero] at hLp
  have hmeas_sub : Measurable (fun x ↦ f x - ∫ y, f y ∂(Measure.pi P)) :=
    hf.sub measurable_const
  have hL1 : ∫⁻ x, ‖f x - ∫ y, f y ∂(Measure.pi P)‖ₑ ∂(Measure.pi P) = 0 := by
    rw [← eLpNorm_one_eq_lintegral_eNorm hmeas_sub.aestronglyMeasurable, ← nonpos_iff_eq_zero,
      ← hLp]
    exact eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.one_le_ofReal.mpr hp1.le)
  have hae0 : ∀ᵐ x ∂(Measure.pi P), ‖f x - ∫ y, f y ∂(Measure.pi P)‖ₑ = 0 :=
    (lintegral_eq_zero_iff hmeas_sub.eNorm).1 hL1
  filter_upwards [hae0] with x hx
  exact sub_eq_zero.1 (eNorm_eq_zero.1 hx)

/-- **Degenerate `V = 0` upper-tail probability**: if `1 < p` and
`mcdiarmidVarianceENN P f p = 0`, then for every `t > 0` the upper-deviation probability
`(Measure.pi P) {x | t ≤ f x - ∫ f}` is zero. -/
theorem measure_sub_integral_ge_eq_zero_of_mcdiarmidVarianceENN_eq_zero
    {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Fin n → Measure 𝒳}
    [∀ j, IsProbabilityMeasure (P j)] {f : (Fin n → 𝒳) → ℝ} (hf : Measurable f)
    {p : ℝ} (hp1 : 1 < p) (hV0 : mcdiarmidVarianceENN P f p = 0) {t : ℝ} (ht : 0 < t) :
    (Measure.pi P) {x | t ≤ f x - ∫ y, f y ∂(Measure.pi P)} = 0 := by
  have hae := ae_eq_integral_of_mcdiarmidVarianceENN_eq_zero hf hp1 hV0
  refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.1 hae)
  rw [mem_ofPred_eq] at hx
  intro heq
  change f x = ∫ y, f y ∂(Measure.pi P) at heq
  linarith

/-- **One-sided heavy-tailed McDiarmid confidence bound, real probability form**: under `1 < p ≤
2` and
`mcdiarmidVarianceENN P f p < ⊤` (allowing both `V > 0` and `V = 0`), for every
`δ ∈ Set.Ioo (0 : ℝ) 1`, with probability at least `1 - δ`,
`f x - ∫ f ≤ mcdiarmidVariance P f p ^ (1 / p) * (p / (p - 1) * log (1 / δ)) ^ ((p - 1) / p)`. -/
theorem probReal_sub_integral_le_confidence
    {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Fin n → Measure 𝒳}
    [∀ j, IsProbabilityMeasure (P j)] {f : (Fin n → 𝒳) → ℝ} (hf : Measurable f)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hV : mcdiarmidVarianceENN P f p < ⊤)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    1 - δ ≤ ((Measure.pi P) {x |
      f x - ∫ y, f y ∂(Measure.pi P) ≤
        mcdiarmidVariance P f p ^ (1 / p) *
          (p / (p - 1) * Real.log (1 / δ)) ^ ((p - 1) / p)}).toReal := by
  let μ := Measure.pi P
  let m : ℝ := ∫ y, f y ∂μ
  let V : ℝ := mcdiarmidVariance P f p
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  have hp_sub : 0 < p - 1 := sub_pos.2 hp1
  let tδ : ℝ := V ^ (1 / p) * (p / (p - 1) * Real.log (1 / δ)) ^ ((p - 1) / p)
  have hS_meas : MeasurableSet {x : Fin n → 𝒳 | f x - m ≤ tδ} :=
    measurableSet_le (hf.sub measurable_const) measurable_const
  have hprob_compl : (μ {x | f x - m ≤ tδ}).toReal = 1 - (μ {x | tδ < f x - m}).toReal := by
    have hcompl : {x : Fin n → 𝒳 | tδ < f x - m} = {x | f x - m ≤ tδ}ᶜ := by
      ext x; simp only [mem_ofPred_eq, mem_compl_iff, not_le]
    have hc : (μ {x | tδ < f x - m}).toReal = 1 - (μ {x | f x - m ≤ tδ}).toReal := by
      rw [hcompl, prob_compl_eq_one_sub hS_meas,
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    linarith
  rw [hprob_compl]
  rcases eq_or_lt_of_le (zero_le : 0 ≤ mcdiarmidVarianceENN P f p) with hV0 | hV_pos
  · have hV_real0 : V = 0 := by
      dsimp only [V, mcdiarmidVariance_def]
      rw [← hV0, ENNReal.toReal_zero]
    have htδ0 : tδ = 0 := by
      dsimp only [tδ]
      rw [hV_real0, Real.zero_rpow (one_div_pos.2 hp0).ne', zero_mul]
    have hae := ae_eq_integral_of_mcdiarmidVarianceENN_eq_zero hf hp1 hV0.symm
    have hnull : μ {x | tδ < f x - m} = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.1 hae)
      rw [mem_ofPred_eq] at hx
      intro heq
      change f x = m at heq
      linarith
    rw [hnull, ENNReal.toReal_zero]
    linarith [hδ.1]
  · have hV_real_pos : 0 < V := ENNReal.toReal_pos hV_pos.ne' hV.ne
    have hlog_pos : 0 < Real.log (1 / δ) := by
      rw [one_div, Real.log_inv, neg_pos]
      exact Real.log_neg hδ.1 hδ.2
    have hA_pos : 0 < p / (p - 1) * Real.log (1 / δ) := mul_pos (div_pos hp0 hp_sub) hlog_pos
    have htδ_pos : 0 < tδ :=
      mul_pos (Real.rpow_pos_of_pos hV_real_pos _) (Real.rpow_pos_of_pos hA_pos _)
    have hsub : {x : Fin n → 𝒳 | tδ < f x - m} ⊆ {x | tδ ≤ f x - m} :=
      fun _ (hx : tδ < _) ↦ le_of_lt hx
    have htail_le : (μ {x | tδ < f x - m}).toReal ≤ (μ {x | tδ ≤ f x - m}).toReal :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)
    have hexp_eq : Real.exp (-(p - 1) / p * (tδ ^ (p / (p - 1)) / V ^ (1 / (p - 1)))) = δ := by
      have htδ_pow : tδ ^ (p / (p - 1)) =
          V ^ (1 / (p - 1)) * (p / (p - 1) * Real.log (1 / δ)) := by
        dsimp only [tδ]
        rw [Real.mul_rpow (Real.rpow_nonneg hV_real_pos.le _) (Real.rpow_nonneg hA_pos.le _),
          ← Real.rpow_mul hV_real_pos.le, ← Real.rpow_mul hA_pos.le]
        have h1 : 1 / p * (p / (p - 1)) = 1 / (p - 1) := by field_simp
        have h2 : (p - 1) / p * (p / (p - 1)) = 1 := by field_simp
        rw [h1, h2, Real.rpow_one]
      have hVpow_ne : V ^ (1 / (p - 1)) ≠ 0 := (Real.rpow_pos_of_pos hV_real_pos _).ne'
      have harg : -(p - 1) / p * (tδ ^ (p / (p - 1)) / V ^ (1 / (p - 1))) = Real.log δ := by
        rw [htδ_pow, mul_div_cancel_left₀ _ hVpow_ne, one_div, Real.log_inv]
        field_simp
      rw [harg, Real.exp_log hδ.1]
    have hbound := (htail_le.trans (probReal_sub_integral_ge_le_exp hf hp1 hp2 hV_pos hV
      htδ_pos)).trans_eq hexp_eq
    linarith

/-- **One-sided heavy-tailed McDiarmid confidence bound, `ℝ≥0∞` measure form**. -/
theorem measure_sub_integral_le_confidence
    {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Fin n → Measure 𝒳}
    [∀ j, IsProbabilityMeasure (P j)] {f : (Fin n → 𝒳) → ℝ} (hf : Measurable f)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hV : mcdiarmidVarianceENN P f p < ⊤)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    1 - ENNReal.ofReal δ ≤ (Measure.pi P) {x |
      f x - ∫ y, f y ∂(Measure.pi P) ≤
        mcdiarmidVariance P f p ^ (1 / p) *
          (p / (p - 1) * Real.log (1 / δ)) ^ ((p - 1) / p)} := by
  have hreal := probReal_sub_integral_le_confidence hf hp1 hp2 hV hδ
  rw [← ENNReal.ofReal_toReal (measure_ne_top (Measure.pi P) _),
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hδ.1.le]
  exact ENNReal.ofReal_le_ofReal hreal

/-- **Equivalence between the exponential upper-tail bound and the confidence bound**: for any
measurable random variable `Z` on a probability space
`(Ω, μ)`, `p > 1`, and `V > 0`, the tail bound for all `t > 0` holds if and only if the `1 - δ`
confidence bound holds for all `δ ∈ (0, 1)`. -/
theorem tail_bound_iff_confidence_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} (hZ : Measurable Z) {p V : ℝ} (hp1 : 1 < p) (hV : 0 < V) :
    (∀ t > 0, (μ {ω | t ≤ Z ω}).toReal ≤
        Real.exp (-(p - 1) / p * (t ^ (p / (p - 1)) / V ^ (1 / (p - 1))))) ↔
      (∀ δ ∈ Ioo (0 : ℝ) 1, 1 - δ ≤ (μ {ω |
        Z ω ≤ V ^ (1 / p) * (p / (p - 1) * Real.log (1 / δ)) ^ ((p - 1) / p)}).toReal) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  have hp_sub : 0 < p - 1 := sub_pos.2 hp1
  have hVpow_pos : 0 < V ^ (1 / (p - 1)) := Real.rpow_pos_of_pos hV _
  constructor
  · intro htail δ hδ
    let tδ : ℝ := V ^ (1 / p) * (p / (p - 1) * Real.log (1 / δ)) ^ ((p - 1) / p)
    have hlog_pos : 0 < Real.log (1 / δ) := by
      rw [one_div, Real.log_inv, neg_pos]; exact Real.log_neg hδ.1 hδ.2
    have hA_pos : 0 < p / (p - 1) * Real.log (1 / δ) := mul_pos (div_pos hp0 hp_sub) hlog_pos
    have htδ_pos : 0 < tδ :=
      mul_pos (Real.rpow_pos_of_pos hV _) (Real.rpow_pos_of_pos hA_pos _)
    have hS_meas : MeasurableSet {ω : Ω | Z ω ≤ tδ} := measurableSet_le hZ measurable_const
    have hprob_compl : (μ {ω | Z ω ≤ tδ}).toReal = 1 - (μ {ω | tδ < Z ω}).toReal := by
      have hcompl : {ω : Ω | tδ < Z ω} = {ω | Z ω ≤ tδ}ᶜ := by
        ext ω; simp only [mem_ofPred_eq, mem_compl_iff, not_le]
      have hc : (μ {ω | tδ < Z ω}).toReal = 1 - (μ {ω | Z ω ≤ tδ}).toReal := by
        rw [hcompl, prob_compl_eq_one_sub hS_meas,
          ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
      linarith
    have hsub : {ω : Ω | tδ < Z ω} ⊆ {ω | tδ ≤ Z ω} := fun _ (h : tδ < _) ↦ le_of_lt h
    have htail_le : (μ {ω | tδ < Z ω}).toReal ≤ (μ {ω | tδ ≤ Z ω}).toReal :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)
    have hexp_eq : Real.exp (-(p - 1) / p * (tδ ^ (p / (p - 1)) / V ^ (1 / (p - 1)))) = δ := by
      have htδ_pow : tδ ^ (p / (p - 1)) =
          V ^ (1 / (p - 1)) * (p / (p - 1) * Real.log (1 / δ)) := by
        dsimp only [tδ]
        rw [Real.mul_rpow (Real.rpow_nonneg hV.le _) (Real.rpow_nonneg hA_pos.le _),
          ← Real.rpow_mul hV.le, ← Real.rpow_mul hA_pos.le]
        have h1 : 1 / p * (p / (p - 1)) = 1 / (p - 1) := by field_simp
        have h2 : (p - 1) / p * (p / (p - 1)) = 1 := by field_simp
        rw [h1, h2, Real.rpow_one]
      have harg : -(p - 1) / p * (tδ ^ (p / (p - 1)) / V ^ (1 / (p - 1))) = Real.log δ := by
        rw [htδ_pow, mul_div_cancel_left₀ _ hVpow_pos.ne', one_div, Real.log_inv]
        field_simp
      rw [harg, Real.exp_log hδ.1]
    rw [hprob_compl]
    linarith [(htail_le.trans (htail tδ htδ_pos)).trans_eq hexp_eq]
  · intro hconf t ht
    let ψ : ℝ → ℝ := fun s ↦ Real.exp (-(p - 1) / p * (s ^ (p / (p - 1)) / V ^ (1 / (p - 1))))
    have hle_approx : ∀ s ∈ Ioo 0 t, (μ {ω | t ≤ Z ω}).toReal ≤ ψ s := by
      intro s hs
      have hs_pow_pos : 0 < s ^ (p / (p - 1)) := Real.rpow_pos_of_pos hs.1 _
      have harg_neg : -(p - 1) / p * (s ^ (p / (p - 1)) / V ^ (1 / (p - 1))) < 0 := by
        rw [neg_div, neg_mul, neg_lt_zero]
        exact mul_pos (div_pos hp_sub hp0) (div_pos hs_pow_pos hVpow_pos)
      have hψ_mem : ψ s ∈ Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 harg_neg⟩
      have ht_inv : V ^ (1 / p) * (p / (p - 1) * Real.log (1 / ψ s)) ^ ((p - 1) / p) = s := by
        have hlog_eq : Real.log (1 / ψ s) =
            (p - 1) / p * (s ^ (p / (p - 1)) / V ^ (1 / (p - 1))) := by
          dsimp only [ψ]
          rw [one_div, Real.log_inv, Real.log_exp]
          ring
        have hprod_eq : p / (p - 1) * Real.log (1 / ψ s) =
            s ^ (p / (p - 1)) / V ^ (1 / (p - 1)) := by
          rw [hlog_eq]
          field_simp
        rw [hprod_eq, Real.div_rpow hs_pow_pos.le hVpow_pos.le,
          ← Real.rpow_mul hs.1.le, ← Real.rpow_mul hV.le]
        have h1 : p / (p - 1) * ((p - 1) / p) = 1 := by field_simp
        have h2 : 1 / (p - 1) * ((p - 1) / p) = 1 / p := by field_simp
        rw [h1, h2, Real.rpow_one, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hV _).ne']
      have hS_meas : MeasurableSet {ω : Ω | Z ω ≤ s} := measurableSet_le hZ measurable_const
      have hprob_compl : (μ {ω | Z ω ≤ s}).toReal = 1 - (μ {ω | s < Z ω}).toReal := by
        have hcompl : {ω : Ω | s < Z ω} = {ω | Z ω ≤ s}ᶜ := by
          ext ω; simp only [mem_ofPred_eq, mem_compl_iff, not_le]
        have hc : (μ {ω | s < Z ω}).toReal = 1 - (μ {ω | Z ω ≤ s}).toReal := by
          rw [hcompl, prob_compl_eq_one_sub hS_meas,
            ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
        linarith
      have hc := hconf (ψ s) hψ_mem
      rw [ht_inv, hprob_compl] at hc
      have hgt_le : (μ {ω | s < Z ω}).toReal ≤ ψ s := by linarith
      have hsub : {ω : Ω | t ≤ Z ω} ⊆ {ω | s < Z ω} := fun _ (hω : t ≤ _) ↦ lt_of_lt_of_le hs.2 hω
      exact (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)).trans hgt_le
    have hcont : Continuous ψ :=
      Real.continuous_exp.comp
        (((Real.continuous_rpow_const (div_pos hp0 hp_sub).le).div_const
          (V ^ (1 / (p - 1)))).const_mul (-(p - 1) / p))
    have htend : Tendsto ψ (𝓝[<] t) (𝓝 (ψ t)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ s in 𝓝[<] t, (μ {ω | t ≤ Z ω}).toReal ≤ ψ s := by
      filter_upwards [Ioo_mem_nhdsLT ht] with s hs
      exact hle_approx s hs
    exact ge_of_tendsto htend hev

/-- **One-sided heavy-tailed McDiarmid inequality for mutually independent random variables**:
for independent `X : Fin n → Ω → 𝒳` with marginal laws `P k = μ.map (X k)`, `1 < p ≤ 2`,
`0 < mcdiarmidVarianceENN (fun k ↦ μ.map (X k)) f p < ⊤`, and `t > 0`. -/
theorem probReal_map_sub_integral_ge_le_exp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    {X : Fin n → Ω → 𝒳} (hX_meas : ∀ k, Measurable (X k))
    (hX_indep : ProbabilityTheory.iIndepFun X μ)
    {f : (Fin n → 𝒳) → ℝ} (hf : Measurable f)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hV_pos : 0 < mcdiarmidVarianceENN (fun k ↦ μ.map (X k)) f p)
    (hV : mcdiarmidVarianceENN (fun k ↦ μ.map (X k)) f p < ⊤)
    {t : ℝ} (ht : 0 < t) :
    (μ {ω | t ≤ f (fun k ↦ X k ω) - ∫ ω', f (fun k ↦ X k ω') ∂μ}).toReal ≤
      Real.exp (-(p - 1) / p * (t ^ (p / (p - 1)) /
        mcdiarmidVariance (fun k ↦ μ.map (X k)) f p ^ (1 / (p - 1)))) := by
  let P : Fin n → Measure 𝒳 := fun k ↦ μ.map (X k)
  have hP_prob : ∀ k, IsProbabilityMeasure (P k) := fun k ↦ ⟨by
    rw [Measure.map_apply_of_aemeasurable (hX_meas k).aemeasurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  let Xvec : Ω → (Fin n → 𝒳) := fun ω k ↦ X k ω
  have hXvec_meas : Measurable Xvec := Measurable.of_eval hX_meas
  have hmap_eq : μ.map Xvec = Measure.pi P :=
    hX_indep.map_fun_eq_pi_map (fun k ↦ (hX_meas k).aemeasurable)
  have hint_eq : ∫ ω', f (Xvec ω') ∂μ = ∫ x, f x ∂(Measure.pi P) := by
    rw [← hmap_eq, integral_map hXvec_meas.aemeasurable hf.aestronglyMeasurable]
  have hmeas_set : MeasurableSet {x : Fin n → 𝒳 | t ≤ f x - ∫ y, f y ∂(Measure.pi P)} :=
    measurableSet_le measurable_const (hf.sub measurable_const)
  have hpre : {ω | t ≤ f (Xvec ω) - ∫ y, f y ∂(Measure.pi P)} =
      Xvec ⁻¹' {x | t ≤ f x - ∫ y, f y ∂(Measure.pi P)} := rfl
  have hprob_eq : μ {ω | t ≤ f (Xvec ω) - ∫ ω', f (Xvec ω') ∂μ} =
      (Measure.pi P) {x | t ≤ f x - ∫ y, f y ∂(Measure.pi P)} := by
    rw [hint_eq, hpre, ← Measure.map_apply hXvec_meas hmeas_set, hmap_eq]
  rw [hprob_eq]
  exact probReal_sub_integral_ge_le_exp hf hp1 hp2 hV_pos hV ht

/-- **One-sided heavy-tailed McDiarmid confidence bound for mutually independent random
variables**. -/
theorem probReal_map_sub_integral_le_confidence
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    {X : Fin n → Ω → 𝒳} (hX_meas : ∀ k, Measurable (X k))
    (hX_indep : ProbabilityTheory.iIndepFun X μ)
    {f : (Fin n → 𝒳) → ℝ} (hf : Measurable f)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hV : mcdiarmidVarianceENN (fun k ↦ μ.map (X k)) f p < ⊤)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    1 - δ ≤ (μ {ω |
      f (fun k ↦ X k ω) - ∫ ω', f (fun k ↦ X k ω') ∂μ ≤
        mcdiarmidVariance (fun k ↦ μ.map (X k)) f p ^ (1 / p) *
          (p / (p - 1) * Real.log (1 / δ)) ^ ((p - 1) / p)}).toReal := by
  let P : Fin n → Measure 𝒳 := fun k ↦ μ.map (X k)
  have hP_prob : ∀ k, IsProbabilityMeasure (P k) := fun k ↦ ⟨by
    rw [Measure.map_apply_of_aemeasurable (hX_meas k).aemeasurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  let Xvec : Ω → (Fin n → 𝒳) := fun ω k ↦ X k ω
  have hXvec_meas : Measurable Xvec := Measurable.of_eval hX_meas
  have hmap_eq : μ.map Xvec = Measure.pi P :=
    hX_indep.map_fun_eq_pi_map (fun k ↦ (hX_meas k).aemeasurable)
  have hint_eq : ∫ ω', f (Xvec ω') ∂μ = ∫ x, f x ∂(Measure.pi P) := by
    rw [← hmap_eq, integral_map hXvec_meas.aemeasurable hf.aestronglyMeasurable]
  let tδ : ℝ := mcdiarmidVariance P f p ^ (1 / p) *
    (p / (p - 1) * Real.log (1 / δ)) ^ ((p - 1) / p)
  have hmeas_set : MeasurableSet {x : Fin n → 𝒳 | f x - ∫ y, f y ∂(Measure.pi P) ≤ tδ} :=
    measurableSet_le (hf.sub measurable_const) measurable_const
  have hpre : {ω | f (Xvec ω) - ∫ y, f y ∂(Measure.pi P) ≤ tδ} =
      Xvec ⁻¹' {x | f x - ∫ y, f y ∂(Measure.pi P) ≤ tδ} := rfl
  have hprob_eq : μ {ω | f (Xvec ω) - ∫ ω', f (Xvec ω') ∂μ ≤ tδ} =
      (Measure.pi P) {x | f x - ∫ y, f y ∂(Measure.pi P) ≤ tδ} := by
    rw [hint_eq, hpre, ← Measure.map_apply hXvec_meas hmeas_set, hmap_eq]
  rw [hprob_eq]
  exact probReal_sub_integral_le_confidence hf hp1 hp2 hV hδ

end MainTheorem

end Papers.arxiv_2610_21103
