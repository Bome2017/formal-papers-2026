module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Deelan Cunden, Noemi Cuppone,
   Giovanni Gramegna, Pierpaolo Vivo, "Maximal Minimal Spacing for Random Points",
   arXiv:2606.04837, https://arxiv.org/abs/2606.04837, DOI:
   https://doi.org/10.1007/s10955-026-03680-5. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04837.Defs
public import Papers.arxiv_2606_04837.ExponentialGaps
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.HasLaw

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Moments.Variance
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.PDF
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Beta
import TauCeti.Probability.Distributions.Gamma.CharFun
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Asymptotic Theory for Exponential Gaps: Typical Fluctuations and Large Deviations

Formalizes Section 4.2 of `MaxMinSpacing_arXiv.tex` (`arXiv:2606.04837`):

1. **Typical fluctuations (§4.2.1)**: all five limiting regimes for `S^*` and `\widetilde{S}`
   under i.i.d. `Exp(1)` gaps (Gaussian central limit theorems and `Gamma(k, 1)` limits).
2. **Density large deviations (§4.2.2)**: rate functions `\psi_{S^*}` and `\psi_{\widetilde{S}}`,
   Stirling asymptotics, sharp repaired asymptotics for `M N - α N = O(1)` (including
   `M N = ⌊α N⌋₊`), exact `M k = α * N k` corollaries, and formal disproofs of the literal
   `M = ⌊α N⌋` statements (`Erratum 2`).

## Main declarations

* `tendstoInDistribution_maxMinSpacing_exp`,
  `tendstoInDistribution_maxMinSpacing_exp_of_tendsto_ratio` (`eq:conv_S^*1`).
* `hasLaw_mul_maxMinSpacing_exp_of_sub_add_eq`,
  `tendstoInDistribution_mul_maxMinSpacing_exp_of_sub_add_eq` (`eq:conv_S^*2`).
* `tendstoInDistribution_relMaxMinSpacing_exp`,
  `tendstoInDistribution_relMaxMinSpacing_exp_of_tendsto_ratio` (L774–777).
* `tendstoInDistribution_one_sub_mul_relMaxMinSpacing_exp` (`eq:conv_Stilde_alpha0`).
* `tendstoInDistribution_mul_relMaxMinSpacing_exp_of_sub_add_eq` (`eq:conv_Stilde_alpha1`).
* `expRateFun`, `expRelRateFun`, `expMaxMinDensity`, `expScaledRelDensity`,
  `pdf_maxMinSpacing_exp_eq_expMaxMinDensity`,
  `pdf_mul_relMaxMinSpacing_exp_eq_expScaledRelDensity`,
  `pdf_relMaxMinSpacing_exp_eq_mul_expScaledRelDensity`.
* `tendsto_subleading_exp_repaired`, `tendsto_subleading_exp_repaired_floor`,
  `tendsto_subleading_exp_of_eq`, `tendsto_subleading_exp_rel_repaired`,
  `tendsto_subleading_exp_rel_repaired_floor`, `tendsto_subleading_exp_rel_of_eq`.
* `not_subleading_exp_literal_floor`, `not_subleading_exp_rel_literal_floor`.

## Source correspondence

`MaxMinSpacing_arXiv.tex` (`arXiv:2606.04837`):
* `\label{eq:conv_S^*1}`, L774–777,
  `\label{eq:conv_Stilde_alpha1}` (`L758–792`): typical fluctuation limits.
* `\label{eq:subleading-exp}`,
  `\label{eq:psi-exp_rel}` (`L795–824`): rate functions, density large deviations, repairs, and
  Erratum 2 counterexamples.

## Formalization Notes

Equations `\label{eq:subleading-exp}` and `\label{eq:subleading-exp_rel}` omit an `O(1/N)`
fractional-part term proportional to `(α N - ⌊α N⌋) / N` whenever `α N ∉ ℤ`. Both literal
`M = ⌊α N⌋` formulas are refuted at `α = 1 / 2` (`not_subleading_exp_literal_floor` at `s = 2`,
`not_subleading_exp_rel_literal_floor` at `s = 1 / 4`), and the sharp repaired asymptotics are
proved for `M N - α N = O(1)` as well as for `M k = α * N k` subsequences.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Asymptotics
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2606_04837

/-! ### Characteristic-function, Gamma-CLT, and Slutsky helpers -/

private lemma charFun_gammaMeasure_one_sub_div_sqrt {a : ℝ} (ha : 0 < a) (c t : ℝ) :
    charFun ((gammaMeasure a 1).map (fun x : ℝ ↦ c * ((x - a) / √a))) t =
      (1 - Complex.I * ((c * t : ℝ) : ℂ) / √a) ^ (-(a : ℂ)) *
        Complex.exp (-((c * t * √a : ℝ) : ℂ) * Complex.I) := by
  have hfun : (fun x : ℝ ↦ c * ((x - a) / √a)) =
      (fun y : ℝ ↦ (c / √a) * y) ∘ (fun x : ℝ ↦ x + (-a)) := by
    funext x; dsimp only [Function.comp_apply]; ring
  rw [hfun, ← Measure.map_map (by fun_prop) (by fun_prop),
    charFun_map_mul, charFun_map_add_const, TauCeti.Probability.charFun_gammaMeasure ha one_pos]
  simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_one, div_one, Complex.ofReal_mul]
  have hsqrt_ne : (√a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha).ne'
  have ha_sq : (a : ℂ) = (√a : ℂ) * (√a : ℂ) := by exact_mod_cast (Real.mul_self_sqrt ha.le).symm
  congr 1
  · congr 1; push_cast; field_simp [hsqrt_ne]
  · congr 1; simp only [Complex.ofReal_neg, mul_neg, neg_mul]; congr 1
    rw [ha_sq]; push_cast; field_simp [hsqrt_ne]

private lemma charFun_gammaMeasure_one_sub_div_sqrt_eq_cexp {a : ℝ} (ha : 0 < a)
    {c t : ℝ} (hc : |c| ≤ 1) (ht : |t| / √a ≤ 1 / 2) :
    ∃ e : ℂ, ‖e‖ ≤ 2 / 3 * |t| ^ 3 / √a ∧
      charFun ((gammaMeasure a 1).map (fun x : ℝ ↦ c * ((x - a) / √a))) t =
        Complex.exp (-((c : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2) + e) := by
  have hsqrt_pos : 0 < √a := Real.sqrt_pos.mpr ha
  let u : ℂ := -Complex.I * ((c * t : ℝ) : ℂ) / √a
  have hu_eq_norm : ‖u‖ = |c| * |t| / √a := by
    dsimp only [u]
    rw [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hsqrt_pos.le, abs_mul]
  have hu_le_t : ‖u‖ ≤ |t| / √a := by
    simpa only [hu_eq_norm, one_mul, mul_div_assoc] using
      mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ |t| / √a)
  have hu_lt : ‖u‖ < 1 := lt_of_le_of_lt (hu_le_t.trans ht) (by norm_num)
  have hbase_ne : (1 : ℂ) + u ≠ 0 := by
    intro h0
    have hnorm := congrArg norm (eq_neg_of_add_eq_zero_left h0)
    rw [norm_one, norm_neg] at hnorm
    linarith [hu_le_t.trans ht]
  have hcpow : (1 - Complex.I * ((c * t : ℝ) : ℂ) / √a) ^ (-(a : ℂ)) =
      Complex.exp (-(a : ℂ) * Complex.log (1 + u)) := by
    rw [show 1 - Complex.I * ((c * t : ℝ) : ℂ) / √a = 1 + u by dsimp only [u]; ring,
      Complex.cpow_def_of_ne_zero hbase_ne, mul_comm]
  let rem : ℂ := Complex.log (1 + u) - (u - u ^ 2 / 2)
  have hrem_norm : ‖rem‖ ≤ ‖u‖ ^ 3 * (1 - ‖u‖)⁻¹ / 3 := by
    convert Complex.norm_log_sub_logTaylor_le 2 hu_lt using 2
    · simp [Complex.logTaylor, Finset.sum_range_succ, sub_eq_add_neg]; ring
    · norm_num
  let e : ℂ := -(a : ℂ) * rem
  have he_norm : ‖e‖ ≤ 2 / 3 * |t| ^ 3 / √a := by
    have hinv : (1 - ‖u‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (sub_pos.mpr hu_lt) two_pos]; linarith [hu_le_t.trans ht]
    calc ‖e‖ = a * ‖rem‖ := by
          dsimp only [e]; rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ha.le]
      _ ≤ a * ((|t| / √a) ^ 3 * 2 / 3) := by gcongr; exact hrem_norm.trans (by gcongr)
      _ = 2 / 3 * |t| ^ 3 / √a := by
          rw [div_pow, show √a ^ 3 = √a ^ 2 * √a by ring, Real.sq_sqrt ha.le]
          field_simp [ha.ne', hsqrt_pos.ne']
  refine ⟨e, he_norm, ?_⟩
  rw [charFun_gammaMeasure_one_sub_div_sqrt ha c t, hcpow, ← Complex.exp_add]
  congr 1
  have hmain : -(a : ℂ) * (u - u ^ 2 / 2) + -((c * t * √a : ℝ) : ℂ) * Complex.I =
      -((c : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2) := by
    have ha_sq : (a : ℂ) = (√a : ℂ) ^ 2 := by exact_mod_cast (Real.sq_sqrt ha.le).symm
    have hsqrt_ne : (√a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
    dsimp only [u]; conv_lhs => rw [ha_sq]
    push_cast; field_simp [hsqrt_ne]; ring_nf; rw [Complex.I_sq]; ring
  rw [show Complex.log (1 + u) = u - u ^ 2 / 2 + rem by dsimp only [rem]; ring]
  linear_combination hmain

private lemma tendstoInDistribution_of_map_eventuallyEq {Ωlim : Type*} {Ω₁' Ω₂' : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω₁' n)] [∀ n, MeasurableSpace (Ω₂' n)] [MeasurableSpace Ωlim]
    {P : (n : ℕ) → Measure (Ω₁' n)} [∀ n, IsProbabilityMeasure (P n)]
    {Q : (n : ℕ) → Measure (Ω₂' n)} [∀ n, IsProbabilityMeasure (Q n)] {Plim : Measure Ωlim}
    [IsProbabilityMeasure Plim] {Y : (n : ℕ) → Ω₁' n → ℝ} {W : (n : ℕ) → Ω₂' n → ℝ}
    {Z : Ωlim → ℝ} (hY : ∀ n, AEMeasurable (Y n) (P n))
    (hW : TendstoInDistribution W atTop Z Q Plim)
    (hmap : ∀ᶠ n in atTop, (P n).map (Y n) = (Q n).map (W n)) :
    TendstoInDistribution Y atTop Z P Plim := by
  refine ⟨hY, hW.aemeasurable_limit, hW.tendsto.congr' ?_⟩
  filter_upwards [hmap] with n hn
  exact ProbabilityMeasure.toMeasure_injective hn.symm

private lemma tendstoInDistribution_gamma_std {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Ω n → ℝ} {a r : ℕ → ℝ}
    (ha : Tendsto a atTop atTop) (hr : ∀ᶠ n in atTop, 0 < r n)
    (hX_aem : ∀ n, AEMeasurable (X n) (P n))
    (hX_law : ∀ᶠ n in atTop, HasLaw (X n) (gammaMeasure (a n) (r n)) (P n)) :
    TendstoInDistribution (fun n ω ↦ (r n / √(a n)) * (X n ω - a n / r n))
      atTop (id : ℝ → ℝ) P (gaussianReal 0 1) := by
  refine TendstoInDistribution.of_tendsto_charFun
    (fun n ↦ (((hX_aem n).sub_const _).const_mul _)) aemeasurable_id fun t ↦ ?_
  rw [Measure.map_id, charFun_gaussianReal]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_one, one_mul,
    Complex.ofReal_one]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp (Complex.continuous_exp.continuousAt (x := -((t : ℂ) ^ 2 / 2))) ε hε
  have hsqrt_top : Tendsto (fun n ↦ √(a n)) atTop atTop := Real.tendsto_sqrt_atTop.comp ha
  filter_upwards [ha.eventually (eventually_gt_atTop 0), hr, hX_law,
    (tendsto_const_nhds.div_atTop hsqrt_top).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    (tendsto_const_nhds.div_atTop hsqrt_top).eventually_lt_const hδ_pos]
    with n ha_n hr_n hlaw_n hdiv_n herr_n
  have hmap : (P n).map (fun ω ↦ (r n / √(a n)) * (X n ω - a n / r n)) =
      (gammaMeasure (a n) 1).map (fun x : ℝ ↦ (1 : ℝ) * ((x - a n) / √(a n))) := by
    have hfun : (fun ω ↦ (r n / √(a n)) * (X n ω - a n / r n)) =
        (fun x : ℝ ↦ (1 : ℝ) * ((x - a n) / √(a n))) ∘ (fun ω ↦ r n * X n ω) := by
      funext ω; dsimp only [Function.comp_apply]; field_simp [hr_n.ne']
    have hmul_law : HasLaw (fun ω ↦ r n * X n ω) (gammaMeasure (a n) 1) (P n) :=
      (⟨(measurable_const_mul (r n)).aemeasurable, by
        rw [TauCeti.Probability.gammaMeasure_map_const_mul hr_n, div_self hr_n.ne']⟩ :
        HasLaw (fun x : ℝ ↦ r n * x) (gammaMeasure (a n) 1) (gammaMeasure (a n) (r n))).comp hlaw_n
    rw [hfun, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hmul_law.aemeasurable,
      hmul_law.map_eq]
  rw [hmap]
  obtain ⟨e, he_norm, heq⟩ := charFun_gammaMeasure_one_sub_div_sqrt_eq_cexp ha_n
    (by norm_num : |(1 : ℝ)| ≤ 1) hdiv_n
  rw [heq, Complex.ofReal_one, one_pow, one_mul]
  refine hδ (x := -((t : ℂ) ^ 2 / 2) + e) ?_
  simpa only [Complex.dist_eq, add_sub_cancel_left] using he_norm.trans_lt herr_n

private lemma hasLaw_add_gammaMeasure_prod {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasLaw (fun z : ℝ × ℝ ↦ z.1 + z.2) (gammaMeasure (a + b) 1)
      ((gammaMeasure a 1).prod (gammaMeasure b 1)) := by
  have _ := isProbabilityMeasure_gammaMeasure ha one_pos
  have _ := isProbabilityMeasure_gammaMeasure hb one_pos
  have _ := isProbabilityMeasureBeta ha hb
  refine ⟨(measurable_fst.add measurable_snd).aemeasurable, ?_⟩
  rw [show ((gammaMeasure a 1).prod (gammaMeasure b 1)).map (fun z : ℝ × ℝ ↦ z.1 + z.2) =
      (((gammaMeasure a 1).prod (gammaMeasure b 1)).map
        (fun z : ℝ × ℝ ↦ (z.1 / (z.1 + z.2), z.1 + z.2))).map Prod.snd by
      rw [Measure.map_map measurable_snd (by fun_prop)]; rfl,
    TauCeti.Probability.map_div_add_prod_gammaMeasure ha hb one_pos]
  exact Measure.snd_prod

private lemma tendsto_measureReal_gammaMeasure_div_sub_ge {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {Q : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (Q n)] {W : (n : ℕ) → Ω n → ℝ} {c d : ℕ → ℝ}
    (hd : Tendsto d atTop atTop) (hc : Tendsto (fun n ↦ c n / d n) atTop (𝓝 1))
    (hW_law : ∀ᶠ n in atTop, HasLaw (W n) (gammaMeasure (d n) 1) (Q n))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (Q n).real {ω | ε ≤ |W n ω / c n - 1|}) atTop (𝓝 0) := by
  have hci : Tendsto (fun n ↦ d n / c n) atTop (𝓝 1) := by
    simpa only [inv_one, inv_div] using hc.inv₀ one_ne_zero
  have hdc_close :
      ∀ᶠ n in atTop, |d n / c n - 1| < ε / 2 ∧ 0 < d n / c n ∧ d n / c n ≤ 2 := by
    filter_upwards [hci.eventually (Metric.ball_mem_nhds 1 (lt_min (half_pos hε) one_pos))]
      with n hn
    rw [Real.dist_eq] at hn
    exact ⟨lt_of_lt_of_le hn (min_le_left _ _),
      by linarith [(abs_lt.mp hn).1, min_le_right (ε / 2) 1],
      by linarith [(abs_lt.mp hn).2, min_le_right (ε / 2) 1]⟩
  have hbound : ∀ᶠ n in atTop, (Q n).real {ω | ε ≤ |W n ω / c n - 1|} ≤ (d n)⁻¹ / (ε / 4) ^ 2 := by
    filter_upwards [hd.eventually (eventually_gt_atTop 0), hW_law, hdc_close]
      with n hd_n hlaw_n ⟨hdc_err, hdc_pos, hdc_le2⟩
    have hc_ne : c n ≠ 0 := fun h0 ↦ by simp [h0] at hdc_pos
    have hsub : {ω | ε ≤ |W n ω / c n - 1|} ⊆ {ω | ε / 4 ≤ |W n ω / d n - 1|} := by
      intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
      have hid : W n ω / c n - 1 = (d n / c n) * (W n ω / d n - 1) + (d n / c n - 1) := by
        field_simp [hd_n.ne', hc_ne]; ring
      have htri : |W n ω / c n - 1| ≤ (d n / c n) * |W n ω / d n - 1| + |d n / c n - 1| := by
        rw [hid]; refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
        rw [abs_mul, abs_of_pos hdc_pos]
      linarith [mul_le_mul_of_nonneg_right hdc_le2 (abs_nonneg (W n ω / d n - 1))]
    have hmem_W : MemLp (W n) 2 (Q n) :=
      (memLp_map_measure_iff measurable_id.aestronglyMeasurable hlaw_n.aemeasurable).mp
        (hlaw_n.map_eq ▸ TauCeti.Probability.memLp_id_gammaMeasure hd_n one_pos)
    have hint_div : (Q n)[fun ω ↦ W n ω / d n] = 1 := by
      have hW_int : ∫ ω, W n ω ∂(Q n) = d n := by
        rw [hlaw_n.integral_eq, TauCeti.Probability.integral_id_gammaMeasure hd_n one_pos, div_one]
      simpa only [div_eq_inv_mul, integral_const_mul, hW_int] using inv_mul_cancel₀ hd_n.ne'
    have hvar_div : Var[fun ω ↦ W n ω / d n; Q n] = (d n)⁻¹ := by
      have hW_var : Var[W n; Q n] = d n := by
        rw [hlaw_n.variance_eq, TauCeti.Probability.variance_id_gammaMeasure hd_n one_pos,
          one_pow, div_one]
      simp_rw [div_eq_inv_mul, variance_const_mul, hW_var]; field_simp [hd_n.ne']
    have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq
      (show MemLp (fun ω ↦ W n ω / d n) 2 (Q n) by
        simpa only [div_eq_inv_mul] using hmem_W.const_mul (d n)⁻¹)
      (show 0 < ε / 4 by positivity)
    rw [hint_div, hvar_div] at hcheb
    calc (Q n).real {ω | ε ≤ |W n ω / c n - 1|}
        ≤ (Q n).real {ω | ε / 4 ≤ |W n ω / d n - 1|} := measureReal_mono hsub
      _ ≤ (ENNReal.ofReal ((d n)⁻¹ / (ε / 4) ^ 2)).toReal := by
          rw [Measure.real]; exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
      _ = (d n)⁻¹ / (ε / 4) ^ 2 := ENNReal.toReal_ofReal (by positivity)
  have hlim0 : Tendsto (fun n ↦ (d n)⁻¹ / (ε / 4) ^ 2) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, zero_div] using
      (tendsto_inv_atTop_zero.comp hd).div_const ((ε / 4) ^ 2)
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound hlim0

private lemma tendsto_natCast_atTop_of_tendsto_ratio {M : ℕ → ℕ} {α : ℝ} (hα : 0 < α)
    (hlim : Tendsto (fun (n : ℕ) ↦ (M n : ℝ) / (n : ℝ)) atTop (𝓝 α)) :
    Tendsto (fun (n : ℕ) ↦ (M n : ℝ)) atTop atTop := by
  have hev : ∀ᶠ (n : ℕ) in atTop, (α / 2) * (n : ℝ) ≤ (M n : ℝ) := by
    filter_upwards [hlim.eventually (lt_mem_nhds (show α / 2 < α by linarith)),
      eventually_gt_atTop 0] with n hgt hn0
    exact ((lt_div_iff₀ (Nat.cast_pos.mpr hn0)).mp hgt).le
  exact tendsto_atTop_mono' atTop hev (tendsto_natCast_atTop_atTop.const_mul_atTop' (half_pos hα))

private lemma tendsto_sub_add_one_atTop_of_tendsto_ratio {M : ℕ → ℕ} {α : ℝ} (hα : α < 1)
    (hlim : Tendsto (fun (n : ℕ) ↦ (M n : ℝ) / (n : ℝ)) atTop (𝓝 α)) :
    Tendsto (fun (n : ℕ) ↦ (n : ℝ) - (M n : ℝ) + 1) atTop atTop := by
  have hev : ∀ᶠ (n : ℕ) in atTop, ((1 - α) / 2) * (n : ℝ) ≤ (n : ℝ) - (M n : ℝ) + 1 := by
    filter_upwards [hlim.eventually (gt_mem_nhds (show α < (α + 1) / 2 by linarith)),
      eventually_gt_atTop 0] with n hlt hn0
    have hMn : (M n : ℝ) < ((α + 1) / 2) * (n : ℝ) :=
      (div_lt_iff₀ (Nat.cast_pos.mpr hn0)).mp hlt
    linarith
  exact tendsto_atTop_mono' atTop hev
    (tendsto_natCast_atTop_atTop.const_mul_atTop' (by linarith))

/-! ### Section 4.2.1: Typical fluctuations (`L758–792`) -/

/-- Equation `eq:conv_S^*1` (`L761–765`): for i.i.d. `Exp(1)` gaps, when `1 ≤ M n ≤ n` eventually
and `n - M n + 1 → +∞`, `(M n / √(n - M n + 1)) * (S^* - (n - M n + 1) / M n)` converges in
distribution to the standard normal law `N(0, 1)`. -/
theorem tendstoInDistribution_maxMinSpacing_exp {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {M : ℕ → ℕ}
    {T : (n : ℕ) → ℕ → Ω n → ℝ} (hindep : ∀ n, iIndepFun (T n) (P n))
    (hlaw : ∀ n j, HasLaw (T n j) (expMeasure 1) (P n))
    (hM : ∀ᶠ n in atTop, 1 ≤ M n ∧ M n ≤ n)
    (hdiv : Tendsto (fun (n : ℕ) ↦ (n : ℝ) - (M n : ℝ) + 1) atTop atTop) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ ((M n : ℝ) / √((n : ℝ) - (M n : ℝ) + 1)) *
        (maxMinSpacing (M n) n (walkPos (fun j ↦ T n j ω)) -
          ((n : ℝ) - (M n : ℝ) + 1) / (M n : ℝ)))
      atTop (id : ℝ → ℝ) P (gaussianReal 0 1) := by
  let a : ℕ → ℝ := fun n ↦ (n : ℝ) - (M n : ℝ) + 1
  let r : ℕ → ℝ := fun n ↦ (M n : ℝ)
  have hr : ∀ᶠ n in atTop, 0 < r n := hM.mono fun n hn ↦ Nat.cast_pos.mpr hn.1
  have hX_aem : ∀ n, AEMeasurable (fun ω ↦ maxMinSpacing (M n) n (walkPos (fun j ↦ T n j ω)))
      (P n) := fun n ↦
    aemeasurable_maxMinSpacing (M n) n (aemeasurable_walkPos fun j ↦ (hlaw n j).aemeasurable)
  have hX_law : ∀ᶠ n in atTop,
      HasLaw (fun ω ↦ maxMinSpacing (M n) n (walkPos (fun j ↦ T n j ω)))
        (gammaMeasure (a n) (r n)) (P n) := by
    filter_upwards [hM] with n hn
    have ha_eq : ((n - M n + 1 : ℕ) : ℝ) = a n := by
      dsimp only [a]
      exact_mod_cast (by omega : ((n - M n + 1 : ℕ) : ℤ) = (n : ℤ) - (M n : ℤ) + 1)
    simpa only [ha_eq, r] using hasLaw_maxMinSpacing_exp hn.1 hn.2 (hindep n) (hlaw n)
  exact tendstoInDistribution_gamma_std hdiv hr hX_aem hX_law

/-- Ratio specialization of `eq:conv_S^*1` (`L761–765`): if `M n / n → α` with `α ∈ [0, 1)`,
then `(M n / √(n - M n + 1)) * (S^* - (n - M n + 1) / M n)` converges in distribution to
`N(0, 1)`. -/
theorem tendstoInDistribution_maxMinSpacing_exp_of_tendsto_ratio {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {M : ℕ → ℕ} {T : (n : ℕ) → ℕ → Ω n → ℝ} (hindep : ∀ n, iIndepFun (T n) (P n))
    (hlaw : ∀ n j, HasLaw (T n j) (expMeasure 1) (P n))
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hM : ∀ᶠ n in atTop, 1 ≤ M n ∧ M n ≤ n)
    (hlim : Tendsto (fun (n : ℕ) ↦ (M n : ℝ) / (n : ℝ)) atTop (𝓝 α)) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ ((M n : ℝ) / √((n : ℝ) - (M n : ℝ) + 1)) *
        (maxMinSpacing (M n) n (walkPos (fun j ↦ T n j ω)) -
          ((n : ℝ) - (M n : ℝ) + 1) / (M n : ℝ)))
      atTop (id : ℝ → ℝ) P (gaussianReal 0 1) :=
  tendstoInDistribution_maxMinSpacing_exp hindep hlaw hM
    (tendsto_sub_add_one_atTop_of_tendsto_ratio hα.2 hlim)

/-- Equation `eq:conv_S^*2` (`L766–770`): when `1 ≤ M ≤ N` and `N - M + 1 = k`, `M * S^*` has exact
law `Gamma(k, 1)`. -/
theorem hasLaw_mul_maxMinSpacing_exp_of_sub_add_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M N k : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) (hk : N - M + 1 = k)
    {T : ℕ → Ω → ℝ} (hindep : iIndepFun T P) (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P) :
    HasLaw (fun ω ↦ (M : ℝ) * maxMinSpacing M N (walkPos (fun j ↦ T j ω)))
      (gammaMeasure (k : ℝ) 1) P := by
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hS := hasLaw_maxMinSpacing_exp hM hMN hindep hlaw
  have hk_eq : ((N - M + 1 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast hk
  have hsc : HasLaw (fun x : ℝ ↦ (M : ℝ) * x) (gammaMeasure (k : ℝ) 1)
      (gammaMeasure ((N - M + 1 : ℕ) : ℝ) (M : ℝ)) :=
    ⟨(measurable_const_mul (M : ℝ)).aemeasurable, by
      rw [TauCeti.Probability.gammaMeasure_map_const_mul hM0, div_self hM0.ne', hk_eq]⟩
  exact hsc.comp hS

/-- Sequence version of `eq:conv_S^*2` (`L766–770`): if `1 ≤ M n ≤ n` and `n - M n + 1 = k`
eventually (`1 ≤ k`), then `M n * S^*` converges in distribution to `Gamma(k, 1)`. -/
theorem tendstoInDistribution_mul_maxMinSpacing_exp_of_sub_add_eq {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {M : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k) {T : (n : ℕ) → ℕ → Ω n → ℝ}
    (hindep : ∀ n, iIndepFun (T n) (P n)) (hlaw : ∀ n j, HasLaw (T n j) (expMeasure 1) (P n))
    (hM : ∀ᶠ n in atTop, 1 ≤ M n ∧ M n ≤ n) (hsub : ∀ᶠ n in atTop, n - M n + 1 = k) :
    let _ : IsProbabilityMeasure (gammaMeasure (k : ℝ) 1) :=
      isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hk) one_pos
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (M n : ℝ) * maxMinSpacing (M n) n (walkPos (fun j ↦ T n j ω)))
      atTop (id : ℝ → ℝ) P (gammaMeasure (k : ℝ) 1) := by
  let _ := isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hk) one_pos
  have hX_aem : ∀ n, AEMeasurable
      (fun ω ↦ (M n : ℝ) * maxMinSpacing (M n) n (walkPos (fun j ↦ T n j ω))) (P n) :=
    fun n ↦ (aemeasurable_maxMinSpacing (M n) n
      (aemeasurable_walkPos fun j ↦ (hlaw n j).aemeasurable)).const_mul _
  refine ⟨hX_aem, aemeasurable_id, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [hM, hsub] with n hn hkn
  exact ProbabilityMeasure.toMeasure_injective
    ((hasLaw_mul_maxMinSpacing_exp_of_sub_add_eq hn.1 hn.2 hkn (hindep n) (hlaw n)).map_eq.trans
      Measure.map_id.symm).symm

private lemma sqrt_div_add_div_sqrt {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    √(u / (v + u)) / √v = u / (√(v * u) * √(v + u)) := by
  have huv : 0 < v + u := add_pos hv hu
  rw [Real.sqrt_div hu.le, div_div,
    div_eq_div_iff (mul_pos (Real.sqrt_pos.mpr huv) (Real.sqrt_pos.mpr hv)).ne'
      (mul_pos (Real.sqrt_pos.mpr (mul_pos hv hu)) (Real.sqrt_pos.mpr huv)).ne',
    Real.sqrt_mul hv.le]
  calc √u * (√v * √u * √(v + u)) = (√u * √u) * (√(v + u) * √v) := by ring
    _ = u * (√(v + u) * √v) := by rw [Real.mul_self_sqrt hu.le]

/-- Typical fluctuation CLT for `\widetilde{S}` (`L774–777`): when `2 ≤ M n ≤ n` eventually,
`M n → +∞`, and `n - M n + 1 → +∞`,
`M n * n * √((n + 1) / ((M n - 1) * (n - M n + 1))) * (\widetilde{S} - (n - M n + 1) / (M n * n))`
converges in distribution to `N(0, 1)`. -/
theorem tendstoInDistribution_relMaxMinSpacing_exp {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {M : ℕ → ℕ}
    {T : (n : ℕ) → ℕ → Ω n → ℝ} (hindep : ∀ n, iIndepFun (T n) (P n))
    (hlaw : ∀ n j, HasLaw (T n j) (expMeasure 1) (P n))
    (hM : ∀ᶠ n in atTop, 2 ≤ M n ∧ M n ≤ n)
    (hM_top : Tendsto (fun (n : ℕ) ↦ (M n : ℝ)) atTop atTop)
    (hsub_top : Tendsto (fun (n : ℕ) ↦ (n : ℝ) - (M n : ℝ) + 1) atTop atTop) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (M n : ℝ) * (n : ℝ) *
        √(((n : ℝ) + 1) / (((M n : ℝ) - 1) * ((n : ℝ) - (M n : ℝ) + 1))) *
        (relMaxMinSpacing (M n) n (walkPos (fun j ↦ T n j ω)) -
          ((n : ℝ) - (M n : ℝ) + 1) / ((M n : ℝ) * (n : ℝ))))
      atTop (id : ℝ → ℝ) P (gaussianReal 0 1) := by
  let a' : ℕ → ℝ := fun n ↦ max 1 ((n : ℝ) - (M n : ℝ) + 1)
  let b' : ℕ → ℝ := fun n ↦ max 1 ((M n : ℝ) - 1)
  have ha'_pos : ∀ n, 0 < a' n := fun n ↦ lt_of_lt_of_le one_pos (le_max_left _ _)
  have hb'_pos : ∀ n, 0 < b' n := fun n ↦ lt_of_lt_of_le one_pos (le_max_left _ _)
  let Q : ℕ → Measure (ℝ × ℝ) := fun n ↦ (gammaMeasure (a' n) 1).prod (gammaMeasure (b' n) 1)
  have _ := fun n ↦ isProbabilityMeasure_gammaMeasure (ha'_pos n) one_pos
  have _ := fun n ↦ isProbabilityMeasure_gammaMeasure (hb'_pos n) one_pos
  let p : ℕ → ℝ := fun n ↦ √(b' n / (a' n + b' n))
  let q : ℕ → ℝ := fun n ↦ -√(a' n / (a' n + b' n))
  let num : (n : ℕ) → ℝ × ℝ → ℝ :=
    fun n z ↦ p n * ((z.1 - a' n) / √(a' n)) + q n * ((z.2 - b' n) / √(b' n))
  let den : (n : ℕ) → ℝ × ℝ → ℝ :=
    fun n z ↦ (z.1 + z.2) / √((a' n + b' n) * (a' n + b' n + 1))
  have ha'_top : Tendsto a' atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_max_right 1 ((n : ℝ) - (M n : ℝ) + 1)) hsub_top
  have hb'_top : Tendsto b' atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_max_right 1 ((M n : ℝ) - 1))
      (hM_top.atTop_add tendsto_const_nhds)
  have hnum_dist : TendstoInDistribution num atTop (id : ℝ → ℝ) Q (gaussianReal 0 1) := by
    refine TendstoInDistribution.of_tendsto_charFun
      (fun n ↦ by dsimp only [num]; fun_prop) aemeasurable_id fun t ↦ ?_
    rw [Measure.map_id, charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_one, one_mul,
      Complex.ofReal_one]
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
      (Complex.continuous_exp.continuousAt (x := -((t : ℂ) ^ 2 / 2))) ε hε
    have hsqrt_a : Tendsto (fun n ↦ √(a' n)) atTop atTop := Real.tendsto_sqrt_atTop.comp ha'_top
    have hsqrt_b : Tendsto (fun n ↦ √(b' n)) atTop atTop := Real.tendsto_sqrt_atTop.comp hb'_top
    have herr_sum : Tendsto (fun n ↦ 2 / 3 * |t| ^ 3 / √(a' n) + 2 / 3 * |t| ^ 3 / √(b' n))
        atTop (𝓝 0) := by
      simpa only [add_zero] using
        (tendsto_const_nhds.div_atTop hsqrt_a).add (tendsto_const_nhds.div_atTop hsqrt_b)
    filter_upwards [((tendsto_const_nhds (x := |t|)).div_atTop hsqrt_a).eventually_le_const
        (by norm_num : (0 : ℝ) < 1 / 2),
      ((tendsto_const_nhds (x := |t|)).div_atTop hsqrt_b).eventually_le_const
        (by norm_num : (0 : ℝ) < 1 / 2),
      herr_sum.eventually_lt_const hδ_pos] with n hda hdb herr_n
    let f₁ : ℝ → ℝ := fun x ↦ p n * ((x - a' n) / √(a' n))
    let f₂ : ℝ → ℝ := fun y ↦ q n * ((y - b' n) / √(b' n))
    have hcf_prod : charFun ((Q n).map (num n)) t =
        charFun ((gammaMeasure (a' n) 1).map f₁) t *
          charFun ((gammaMeasure (b' n) 1).map f₂) t := by
      have hindep_UV : (f₁ ∘ Prod.fst) ⟂ᵢ[Q n] (f₂ ∘ Prod.snd) :=
        indepFun_prod (by fun_prop) (by fun_prop)
      have hcf := congrFun (hindep_UV.charFun_map_fun_add_eq_mul (by fun_prop) (by fun_prop)) t
      have hmap1 : (Q n).map (f₁ ∘ Prod.fst) = (gammaMeasure (a' n) 1).map f₁ := by
        dsimp only [Q]
        rw [← Measure.map_map (by fun_prop) measurable_fst, measurePreserving_fst.map_eq]
      have hmap2 : (Q n).map (f₂ ∘ Prod.snd) = (gammaMeasure (b' n) 1).map f₂ := by
        dsimp only [Q]
        rw [← Measure.map_map (by fun_prop) measurable_snd, measurePreserving_snd.map_eq]
      rw [hmap1, hmap2] at hcf
      simpa only [num, f₁, f₂, Function.comp_apply, Pi.mul_apply] using hcf
    have hp_abs : |p n| ≤ 1 := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
      exact (div_le_one (add_pos (ha'_pos n) (hb'_pos n))).mpr (by linarith [ha'_pos n])
    have hq_abs : |q n| ≤ 1 := by
      rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
      exact (div_le_one (add_pos (ha'_pos n) (hb'_pos n))).mpr (by linarith [hb'_pos n])
    obtain ⟨e₁, he₁_norm, he₁_eq⟩ :=
      charFun_gammaMeasure_one_sub_div_sqrt_eq_cexp (ha'_pos n) hp_abs hda
    obtain ⟨e₂, he₂_norm, he₂_eq⟩ :=
      charFun_gammaMeasure_one_sub_div_sqrt_eq_cexp (hb'_pos n) hq_abs hdb
    have hpq_c : (p n : ℂ) ^ 2 + (q n : ℂ) ^ 2 = 1 := by
      exact_mod_cast (show p n ^ 2 + q n ^ 2 = 1 by
        dsimp only [p, q]
        rw [neg_sq, Real.sq_sqrt (div_nonneg (hb'_pos n).le (add_pos (ha'_pos n) (hb'_pos n)).le),
          Real.sq_sqrt (div_nonneg (ha'_pos n).le (add_pos (ha'_pos n) (hb'_pos n)).le)]
        field_simp [(add_pos (ha'_pos n) (hb'_pos n)).ne']; ring)
    rw [hcf_prod, he₁_eq, he₂_eq, ← Complex.exp_add,
      show -((p n : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2) + e₁ +
          (-((q n : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2) + e₂) =
        -((t : ℂ) ^ 2 / 2) + (e₁ + e₂) by linear_combination -((t : ℂ) ^ 2 / 2) * hpq_c]
    refine hδ (x := -((t : ℂ) ^ 2 / 2) + (e₁ + e₂)) ?_
    rw [Complex.dist_eq, add_sub_cancel_left]
    exact (norm_add_le e₁ e₂).trans_lt ((add_le_add he₁_norm he₂_norm).trans_lt herr_n)
  have hden_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (Q n).real {z | ε ≤ |den n z - 1|}) atTop (𝓝 0) := by
    intro ε hε
    let d : ℕ → ℝ := fun n ↦ a' n + b' n
    have hd_top : Tendsto d atTop atTop :=
      tendsto_atTop_mono (fun n ↦ le_add_of_nonneg_right (hb'_pos n).le) ha'_top
    have hc_ratio : Tendsto (fun n ↦ √(d n * (d n + 1)) / d n) atTop (𝓝 1) := by
      have hsq_lim : Tendsto (fun n ↦ √(1 + (d n)⁻¹)) atTop (𝓝 1) := by
        simpa only [Function.comp_def, add_zero, Real.sqrt_one] using
          (Real.continuous_sqrt.continuousAt.tendsto).comp
            ((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.comp hd_top))
      refine hsq_lim.congr' ?_
      filter_upwards [hd_top.eventually (eventually_gt_atTop 0)] with n hd_n
      rw [eq_div_iff hd_n.ne']
      refine (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hd_n.le) (Real.sqrt_nonneg _)).mp ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [hd_n.ne']
    exact tendsto_measureReal_gammaMeasure_div_sub_ge hd_top hc_ratio
      (Eventually.of_forall fun n ↦ hasLaw_add_gammaMeasure_prod (ha'_pos n) (hb'_pos n)) hε
  have hdiv_id : TendstoInDistribution (fun n z ↦ num n z / den n z) atTop
      (id : ℝ → ℝ) Q (gaussianReal 0 1) := by
    simpa only [div_one] using hnum_dist.div_of_tendsto_measure_abs_sub_ge one_ne_zero
      (fun n ↦ by dsimp only [den]; fun_prop) hden_prob
  let Y : (n : ℕ) → Ω n → ℝ := fun n ω ↦ (M n : ℝ) * (n : ℝ) *
    √(((n : ℝ) + 1) / (((M n : ℝ) - 1) * ((n : ℝ) - (M n : ℝ) + 1))) *
    (relMaxMinSpacing (M n) n (walkPos (fun j ↦ T n j ω)) -
      ((n : ℝ) - (M n : ℝ) + 1) / ((M n : ℝ) * (n : ℝ)))
  have hY_aem : ∀ n : ℕ, AEMeasurable (Y n) (P n) := fun n ↦
    ((aemeasurable_relMaxMinSpacing (M n) n
      (aemeasurable_walkPos fun j ↦ (hlaw n j).aemeasurable)).sub_const _).const_mul _
  have hmap_eq : ∀ᶠ n in atTop, (P n).map (Y n) = (Q n).map (fun z ↦ num n z / den n z) := by
    filter_upwards [hM] with n hn
    have ha_raw : (n : ℝ) - (M n : ℝ) + 1 = a' n :=
      (max_eq_right (by exact_mod_cast (by omega : 1 ≤ (n : ℤ) - M n + 1))).symm
    have hb_raw : (M n : ℝ) - 1 = b' n :=
      (max_eq_right (by exact_mod_cast (by omega : 1 ≤ (M n : ℤ) - 1))).symm
    have ha_eq : a' n = ((n - M n + 1 : ℕ) : ℝ) := by
      rw [← ha_raw]; exact_mod_cast (by omega : (n : ℤ) - M n + 1 = ((n - M n + 1 : ℕ) : ℤ))
    have hb_eq : b' n = ((M n - 1 : ℕ) : ℝ) := by
      rw [← hb_raw]; exact_mod_cast (by omega : (M n : ℤ) - 1 = ((M n - 1 : ℕ) : ℤ))
    have hab_eq : a' n + b' n = (n : ℝ) := by
      rw [ha_eq, hb_eq]; exact_mod_cast (by omega : (n - M n + 1) + (M n - 1) = n)
    let g : ℝ → ℝ := fun x ↦ (n : ℝ) * √(((n : ℝ) + 1) / (a' n * b' n)) * (x - a' n / (n : ℝ))
    have hY_eq : Y n = g ∘ fun ω ↦ (M n : ℝ) * relMaxMinSpacing (M n) n
        (walkPos (fun j ↦ T n j ω)) := by
      funext ω; dsimp only [Y, g, Function.comp_apply]; rw [ha_raw, hb_raw]
      field_simp [(Nat.cast_pos.mpr (by omega : 0 < M n)).ne',
        (Nat.cast_pos.mpr (by omega : 0 < n)).ne']
    have hbeta_law := hasLaw_mul_relMaxMinSpacing_exp hn.1 hn.2 (hindep n) (hlaw n)
    have hae_alg : (fun z : ℝ × ℝ ↦ g (z.1 / (z.1 + z.2))) =ᵐ[Q n]
        fun z ↦ num n z / den n z := by
      filter_upwards [TauCeti.Probability.ae_mem_prod_Ioi_gammaMeasure
        (a := a' n) (r := 1) (b := b' n) (s := 1)] with z hz
      have hsum_pos : 0 < z.1 + z.2 := add_pos hz.1 hz.2
      have ha_p := ha'_pos n; have hb_p := hb'_pos n
      have hab_p : 0 < a' n + b' n := add_pos ha_p hb_p
      have hsq1 := sqrt_div_add_div_sqrt hb_p ha_p
      have hsq2 : √(a' n / (a' n + b' n)) / √(b' n) =
          a' n / (√(a' n * b' n) * √(a' n + b' n)) := by
        simpa only [add_comm (b' n) (a' n), mul_comm (b' n) (a' n)] using
          sqrt_div_add_div_sqrt ha_p hb_p
      dsimp only [g, num, den, p, q]
      rw [← hab_eq, Real.sqrt_div (by linarith), Real.sqrt_mul hab_p.le _,
        show √(b' n / (a' n + b' n)) * ((z.1 - a' n) / √(a' n)) =
            (b' n / (√(a' n * b' n) * √(a' n + b' n))) * (z.1 - a' n) by rw [← hsq1]; ring,
        show -√(a' n / (a' n + b' n)) * ((z.2 - b' n) / √(b' n)) =
            -(a' n / (√(a' n * b' n) * √(a' n + b' n))) * (z.2 - b' n) by rw [← hsq2]; ring]
      field_simp [hsum_pos.ne', hab_p.ne', (Real.sqrt_pos.mpr hab_p).ne',
        (Real.sqrt_pos.mpr (by linarith : 0 < a' n + b' n + 1)).ne',
        (Real.sqrt_pos.mpr (mul_pos ha_p hb_p)).ne']; ring
    rw [hY_eq, ← AEMeasurable.map_map_of_aemeasurable (by dsimp only [g]; fun_prop)
        hbeta_law.aemeasurable, hbeta_law.map_eq, ← ha_eq, ← hb_eq,
      ← TauCeti.Probability.map_div_add_gammaMeasure (ha'_pos n) (hb'_pos n) one_pos,
      Measure.map_map (by dsimp only [g]; fun_prop) (by fun_prop)]
    exact Measure.map_congr hae_alg
  exact tendstoInDistribution_of_map_eventuallyEq hY_aem hdiv_id hmap_eq

/-- Ratio specialization of `L774–777`: if `M n / n → α` with `α ∈ (0, 1)`, then
`M n * n * √((n + 1) / ((M n - 1) * (n - M n + 1))) * (\widetilde{S} - (n - M n + 1) / (M n * n))`
converges in distribution to `N(0, 1)`. -/
theorem tendstoInDistribution_relMaxMinSpacing_exp_of_tendsto_ratio {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {M : ℕ → ℕ} {T : (n : ℕ) → ℕ → Ω n → ℝ} (hindep : ∀ n, iIndepFun (T n) (P n))
    (hlaw : ∀ n j, HasLaw (T n j) (expMeasure 1) (P n))
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hM : ∀ᶠ n in atTop, 2 ≤ M n ∧ M n ≤ n)
    (hlim : Tendsto (fun (n : ℕ) ↦ (M n : ℝ) / (n : ℝ)) atTop (𝓝 α)) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (M n : ℝ) * (n : ℝ) *
        √(((n : ℝ) + 1) / (((M n : ℝ) - 1) * ((n : ℝ) - (M n : ℝ) + 1))) *
        (relMaxMinSpacing (M n) n (walkPos (fun j ↦ T n j ω)) -
          ((n : ℝ) - (M n : ℝ) + 1) / ((M n : ℝ) * (n : ℝ))))
      atTop (id : ℝ → ℝ) P (gaussianReal 0 1) :=
  tendstoInDistribution_relMaxMinSpacing_exp hindep hlaw hM
    (tendsto_natCast_atTop_of_tendsto_ratio hα.1 hlim)
    (tendsto_sub_add_one_atTop_of_tendsto_ratio hα.2 hlim)

private lemma betaMeasure_map_one_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (betaMeasure a b).map (fun x : ℝ ↦ 1 - x) = betaMeasure b a := by
  have _ := isProbabilityMeasure_gammaMeasure ha one_pos
  have _ := isProbabilityMeasure_gammaMeasure hb one_pos
  have h1 : (betaMeasure a b).map (fun x : ℝ ↦ 1 - x) =
      ((gammaMeasure a 1).prod (gammaMeasure b 1)).map (fun z : ℝ × ℝ ↦ 1 - z.1 / (z.1 + z.2)) := by
    rw [← TauCeti.Probability.map_div_add_gammaMeasure ha hb one_pos,
      Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  have hae : (fun z : ℝ × ℝ ↦ 1 - z.1 / (z.1 + z.2)) =ᵐ[(gammaMeasure a 1).prod (gammaMeasure b 1)]
      fun z : ℝ × ℝ ↦ z.2 / (z.1 + z.2) := by
    filter_upwards [TauCeti.Probability.ae_mem_prod_Ioi_gammaMeasure
      (a := a) (r := 1) (b := b) (s := 1)] with z hz
    field_simp [(add_pos hz.1 hz.2).ne']; ring
  have hswap : ((gammaMeasure a 1).prod (gammaMeasure b 1)).map
        (fun z : ℝ × ℝ ↦ z.2 / (z.1 + z.2)) =
      ((gammaMeasure b 1).prod (gammaMeasure a 1)).map (fun z : ℝ × ℝ ↦ z.1 / (z.1 + z.2)) := by
    rw [← Measure.prod_swap (μ := gammaMeasure a 1) (ν := gammaMeasure b 1),
      Measure.map_map (by fun_prop) measurable_swap]
    exact Measure.map_congr (Eventually.of_forall fun z ↦ by
      dsimp only [Function.comp_apply, Prod.swap]; rw [add_comm z.1 z.2])
  rw [h1, Measure.map_congr hae, hswap, TauCeti.Probability.map_div_add_gammaMeasure hb ha one_pos]

private lemma tendstoInDistribution_beta_mul_gamma {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Y X : (n : ℕ) → Ω n → ℝ} {k : ℕ} (hk : 1 ≤ k) {b c : ℕ → ℝ}
    (hb_pos : ∀ n, 0 < b n) (hb_top : Tendsto b atTop atTop)
    (hc_ratio : Tendsto (fun n ↦ c n / ((k : ℝ) + b n)) atTop (𝓝 1))
    (hY_aem : ∀ n, AEMeasurable (Y n) (P n))
    (hY_eq : ∀ᶠ n in atTop, ∀ ω, Y n ω = c n * X n ω)
    (hX_law : ∀ᶠ n in atTop, HasLaw (X n) (betaMeasure (k : ℝ) (b n)) (P n)) :
    let _ : IsProbabilityMeasure (gammaMeasure (k : ℝ) 1) :=
      isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hk) one_pos
    TendstoInDistribution Y atTop (id : ℝ → ℝ) P (gammaMeasure (k : ℝ) 1) := by
  let _ := isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hk) one_pos
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let Q : ℕ → Measure (ℝ × ℝ) := fun n ↦ (gammaMeasure (k : ℝ) 1).prod (gammaMeasure (b n) 1)
  have _ := fun n ↦ isProbabilityMeasure_gammaMeasure (hb_pos n) one_pos
  have hnum_dist : TendstoInDistribution (fun _ (z : ℝ × ℝ) ↦ z.1) atTop
      (id : ℝ → ℝ) Q (gammaMeasure (k : ℝ) 1) := by
    refine ⟨fun _ ↦ measurable_fst.aemeasurable, aemeasurable_id, ?_⟩
    have heq : (fun n : ℕ ↦ (⟨(Q n).map Prod.fst, inferInstance⟩ : ProbabilityMeasure ℝ)) =
        fun _ ↦ ⟨(gammaMeasure (k : ℝ) 1).map id, inferInstance⟩ := funext fun _ ↦
      ProbabilityMeasure.toMeasure_injective
        (measurePreserving_fst.map_eq.trans Measure.map_id.symm)
    rw [heq]; exact tendsto_const_nhds
  have hden_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (Q n).real {z | ε ≤ |(z.1 + z.2) / c n - 1|}) atTop (𝓝 0) :=
    fun ε hε ↦ tendsto_measureReal_gammaMeasure_div_sub_ge
      (tendsto_atTop_mono (fun n ↦ le_add_of_nonneg_left hk_pos.le) hb_top) hc_ratio
      (Eventually.of_forall fun n ↦ hasLaw_add_gammaMeasure_prod hk_pos (hb_pos n)) hε
  have hdiv_dist : TendstoInDistribution (fun n (z : ℝ × ℝ) ↦ z.1 / ((z.1 + z.2) / c n))
      atTop (id : ℝ → ℝ) Q (gammaMeasure (k : ℝ) 1) := by
    simpa only [div_one] using
      hnum_dist.div_of_tendsto_measure_abs_sub_ge one_ne_zero (fun n ↦ by fun_prop) hden_prob
  have hmap_eq : ∀ᶠ n in atTop,
      (P n).map (Y n) = (Q n).map (fun z : ℝ × ℝ ↦ z.1 / ((z.1 + z.2) / c n)) := by
    filter_upwards [hX_law, hY_eq] with n hlaw_n hYn
    let g : ℝ → ℝ := fun x ↦ c n * x
    have hae : (fun z : ℝ × ℝ ↦ g (z.1 / (z.1 + z.2))) =ᵐ[Q n]
        fun z ↦ z.1 / ((z.1 + z.2) / c n) := by
      filter_upwards [TauCeti.Probability.ae_mem_prod_Ioi_gammaMeasure
        (a := (k : ℝ)) (r := 1) (b := b n) (s := 1)] with z hz
      dsimp only [g]; field_simp [(add_pos hz.1 hz.2).ne']
    rw [show Y n = g ∘ X n from funext hYn,
      ← AEMeasurable.map_map_of_aemeasurable (by dsimp only [g]; fun_prop) hlaw_n.aemeasurable,
      hlaw_n.map_eq, ← TauCeti.Probability.map_div_add_gammaMeasure hk_pos (hb_pos n) one_pos,
      Measure.map_map (by dsimp only [g]; fun_prop) (by fun_prop)]
    exact Measure.map_congr hae
  exact tendstoInDistribution_of_map_eventuallyEq hY_aem hdiv_dist hmap_eq

/-- Equation `eq:conv_Stilde_alpha0` (`L778–784`): if `2 ≤ M n ≤ n` and `M n - 1 = k`
eventually (`1 ≤ k`), then `n * (1 - M n * \widetilde{S})` converges in distribution to
`Gamma(k, 1)`. -/
theorem tendstoInDistribution_one_sub_mul_relMaxMinSpacing_exp {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {M : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k) {T : (n : ℕ) → ℕ → Ω n → ℝ}
    (hindep : ∀ n, iIndepFun (T n) (P n)) (hlaw : ∀ n j, HasLaw (T n j) (expMeasure 1) (P n))
    (hM : ∀ᶠ n in atTop, 2 ≤ M n ∧ M n ≤ n) (hsub : ∀ᶠ n in atTop, M n - 1 = k) :
    let _ : IsProbabilityMeasure (gammaMeasure (k : ℝ) 1) :=
      isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hk) one_pos
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (n : ℝ) * (1 - (M n : ℝ) *
        relMaxMinSpacing (M n) n (walkPos (fun j ↦ T n j ω))))
      atTop (id : ℝ → ℝ) P (gammaMeasure (k : ℝ) 1) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let b : ℕ → ℝ := fun n ↦ max 1 ((n : ℝ) - (k : ℝ))
  have hb_pos : ∀ n, 0 < b n := fun n ↦ lt_of_lt_of_le one_pos (le_max_left _ _)
  have hb_top : Tendsto b atTop atTop := tendsto_atTop_mono
    (fun n ↦ le_max_right 1 ((n : ℝ) - (k : ℝ)))
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hc_ratio : Tendsto (fun (n : ℕ) ↦ (n : ℝ) / ((k : ℝ) + b n)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop (k + 1)).mono fun n hn ↦ ?_)
    have hden : (k : ℝ) + b n = (n : ℝ) := by
      dsimp only [b]; rw [max_eq_right (by exact_mod_cast (by omega : 1 ≤ (n : ℤ) - k))]; ring
    dsimp only; rw [hden, div_self (Nat.cast_pos.mpr (by omega)).ne']
  have hY_aem : ∀ n : ℕ, AEMeasurable (fun ω ↦ (n : ℝ) * (1 - (M n : ℝ) *
      relMaxMinSpacing (M n) n (walkPos (fun j ↦ T n j ω)))) (P n) := fun n ↦
    ((aemeasurable_relMaxMinSpacing (M n) n
      (aemeasurable_walkPos fun j ↦ (hlaw n j).aemeasurable)).const_mul _ |>.const_sub 1
        |>.const_mul _)
  have hX_law : ∀ᶠ n in atTop, HasLaw (fun ω ↦ 1 - (M n : ℝ) *
      relMaxMinSpacing (M n) n (walkPos (fun j ↦ T n j ω))) (betaMeasure (k : ℝ) (b n)) (P n) := by
    filter_upwards [hM, hsub] with n hn hkn
    have hb_eq : ((n - M n + 1 : ℕ) : ℝ) = b n := by
      dsimp only [b]; rw [max_eq_right (by exact_mod_cast (by omega : 1 ≤ (n : ℤ) - k))]
      exact_mod_cast (by omega : ((n - M n + 1 : ℕ) : ℤ) = (n : ℤ) - k)
    have hbase := hasLaw_mul_relMaxMinSpacing_exp hn.1 hn.2 (hindep n) (hlaw n)
    rw [hb_eq, (by exact_mod_cast hkn : ((M n - 1 : ℕ) : ℝ) = (k : ℝ))] at hbase
    exact (⟨(measurable_const_sub _).aemeasurable,
      betaMeasure_map_one_sub (hb_pos n) hk_pos⟩ :
      HasLaw (fun x : ℝ ↦ 1 - x) (betaMeasure (k : ℝ) (b n)) (betaMeasure (b n) (k : ℝ))).comp
      hbase
  exact tendstoInDistribution_beta_mul_gamma hk hb_pos hb_top hc_ratio hY_aem
    (Eventually.of_forall fun _ _ ↦ rfl) hX_law

/-- Equation `eq:conv_Stilde_alpha1` (`L785–791`): if `2 ≤ M n ≤ n` and `n - M n + 1 = k`
eventually (`1 ≤ k`), then `(M n - 1) * M n * \widetilde{S}` converges in distribution to
`Gamma(k, 1)`. -/
theorem tendstoInDistribution_mul_relMaxMinSpacing_exp_of_sub_add_eq {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {M : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k) {T : (n : ℕ) → ℕ → Ω n → ℝ}
    (hindep : ∀ n, iIndepFun (T n) (P n)) (hlaw : ∀ n j, HasLaw (T n j) (expMeasure 1) (P n))
    (hM : ∀ᶠ n in atTop, 2 ≤ M n ∧ M n ≤ n) (hsub : ∀ᶠ n in atTop, n - M n + 1 = k) :
    let _ : IsProbabilityMeasure (gammaMeasure (k : ℝ) 1) :=
      isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hk) one_pos
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ ((M n : ℝ) - 1) * (M n : ℝ) *
        relMaxMinSpacing (M n) n (walkPos (fun j ↦ T n j ω)))
      atTop (id : ℝ → ℝ) P (gammaMeasure (k : ℝ) 1) := by
  let b : ℕ → ℝ := fun n ↦ max 1 ((M n : ℝ) - 1)
  have hb_pos : ∀ n, 0 < b n := fun n ↦ lt_of_lt_of_le one_pos (le_max_left _ _)
  have hb_top : Tendsto b atTop atTop := by
    have hev : ∀ᶠ (n : ℕ) in atTop, (n : ℝ) - (k : ℝ) ≤ b n := by
      filter_upwards [hM, hsub] with n hn hkn
      exact le_trans (by exact_mod_cast (by omega : (n : ℤ) - k ≤ (M n : ℤ) - 1))
        (le_max_right _ _)
    exact tendsto_atTop_mono' atTop hev (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hc_ratio : Tendsto (fun n ↦ b n / ((k : ℝ) + b n)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n ↦ (1 + (k : ℝ) / b n)⁻¹) atTop (𝓝 1) := by
      simpa only [add_zero, inv_one] using
        ((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop hb_top)).inv₀
          (by norm_num)
    refine hinv.congr fun n ↦ ?_; field_simp [(hb_pos n).ne']; ring
  have hY_aem : ∀ n : ℕ, AEMeasurable (fun ω ↦ ((M n : ℝ) - 1) * (M n : ℝ) *
      relMaxMinSpacing (M n) n (walkPos (fun j ↦ T n j ω))) (P n) := fun n ↦
    (aemeasurable_relMaxMinSpacing (M n) n
      (aemeasurable_walkPos fun j ↦ (hlaw n j).aemeasurable)).const_mul _
  have hY_eq : ∀ᶠ n in atTop, ∀ ω, ((M n : ℝ) - 1) * (M n : ℝ) *
      relMaxMinSpacing (M n) n (walkPos (fun j ↦ T n j ω)) =
      b n * ((M n : ℝ) * relMaxMinSpacing (M n) n (walkPos (fun j ↦ T n j ω))) := by
    filter_upwards [hM] with n hn ω
    rw [← show b n = (M n : ℝ) - 1 from by
        dsimp only [b]; exact max_eq_right (by exact_mod_cast (by omega : 1 ≤ (M n : ℤ) - 1)),
      mul_assoc]
  have hX_law : ∀ᶠ n in atTop, HasLaw (fun ω ↦ (M n : ℝ) *
      relMaxMinSpacing (M n) n (walkPos (fun j ↦ T n j ω))) (betaMeasure (k : ℝ) (b n)) (P n) := by
    filter_upwards [hM, hsub] with n hn hkn
    have hb_eq : ((M n - 1 : ℕ) : ℝ) = b n := by
      dsimp only [b]; rw [max_eq_right (by exact_mod_cast (by omega : 1 ≤ (M n : ℤ) - 1))]
      exact_mod_cast (by omega : ((M n - 1 : ℕ) : ℤ) = (M n : ℤ) - 1)
    simpa only [(by exact_mod_cast hkn : ((n - M n + 1 : ℕ) : ℝ) = (k : ℝ)), hb_eq] using
      hasLaw_mul_relMaxMinSpacing_exp hn.1 hn.2 (hindep n) (hlaw n)
  exact tendstoInDistribution_beta_mul_gamma hk hb_pos hb_top hc_ratio hY_aem hY_eq hX_law

/-! ### Section 4.2.2: Exponential density large deviations (`L795–832`) -/

/-- Rate function `\psi_{S^*}(s) = α s - (1 - α) - (1 - α) \log(α s / (1 - α))`
(`eq:psi-exp`, `L815–816`). -/
noncomputable def expRateFun (α s : ℝ) : ℝ :=
  α * s - (1 - α) - (1 - α) * Real.log (α * s / (1 - α))

/-- Definitional unfolding of `expRateFun`. -/
theorem expRateFun_def (α s : ℝ) :
    expRateFun α s = α * s - (1 - α) - (1 - α) * Real.log (α * s / (1 - α)) :=
  (rfl)

/-- `expRateFun` vanishes at the typical value `s = (1 - α) / α`. -/
theorem expRateFun_typical {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    expRateFun α ((1 - α) / α) = 0 := by
  rw [expRateFun_def, mul_div_cancel₀ _ hα.1.ne', div_self (sub_ne_zero.mpr hα.2.ne'),
    Real.log_one]; ring

/-- `expRateFun α s ≥ 0` for `α ∈ (0, 1)` and `0 < s`. -/
theorem expRateFun_nonneg {α s : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hs : 0 < s) :
    0 ≤ expRateFun α s := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hmul := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos (mul_pos hα.1 hs) h1α)) h1α.le
  rw [show (1 - α) * (α * s / (1 - α) - 1) = α * s - (1 - α) by field_simp [h1α.ne']] at hmul
  rw [expRateFun_def]; linarith

/-- Rate function `\psi_{\widetilde{S}}(s) = -α \log((1 - s) / α) - (1 - α) \log(s / (1 - α))`
(`eq:psi-exp_rel`, `L822`). -/
noncomputable def expRelRateFun (α s : ℝ) : ℝ :=
  -α * Real.log ((1 - s) / α) - (1 - α) * Real.log (s / (1 - α))

/-- Definitional unfolding of `expRelRateFun`. -/
theorem expRelRateFun_def (α s : ℝ) :
    expRelRateFun α s = -α * Real.log ((1 - s) / α) - (1 - α) * Real.log (s / (1 - α)) :=
  (rfl)

/-- `expRelRateFun` vanishes at the typical value `s = 1 - α`. -/
theorem expRelRateFun_typical {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    expRelRateFun α (1 - α) = 0 := by
  rw [expRelRateFun_def, sub_sub_cancel, div_self hα.1.ne',
    div_self (sub_ne_zero.mpr hα.2.ne'), Real.log_one]; ring

/-- `expRelRateFun α s ≥ 0` for `α ∈ (0, 1)` and `s ∈ (0, 1)` (binary relative entropy). -/
theorem expRelRateFun_nonneg {α s : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ expRelRateFun α s := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have h1 := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr hs.2) hα.1)) hα.1.le
  have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hs.1 h1α)) h1α.le
  rw [show α * ((1 - s) / α - 1) = 1 - s - α by field_simp [hα.1.ne']] at h1
  rw [show (1 - α) * (s / (1 - α) - 1) = s - (1 - α) by field_simp [h1α.ne']] at h2
  rw [expRelRateFun_def]; linarith

/-- Explicit density `f_{S^*}(s)` (`eq:density_S^*`) of `S^*` under i.i.d. rate-1 exponential
gaps, matching `gammaPDFReal ((N - M + 1 : ℕ) : ℝ) (M : ℝ) s`. -/
noncomputable def expMaxMinDensity (M N : ℕ) (s : ℝ) : ℝ :=
  gammaPDFReal ((N - M + 1 : ℕ) : ℝ) (M : ℝ) s

/-- Definitional unfolding of `expMaxMinDensity`. -/
theorem expMaxMinDensity_def (M N : ℕ) (s : ℝ) :
    expMaxMinDensity M N s = gammaPDFReal ((N - M + 1 : ℕ) : ℝ) (M : ℝ) s :=
  (rfl)

/-- Explicit factorial formula for `expMaxMinDensity` when `0 ≤ s` (`eq:density_S^*`). -/
theorem expMaxMinDensity_eq_of_nonneg (M N : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    expMaxMinDensity M N s =
      (M : ℝ) / ((N - M).factorial : ℝ) * ((M : ℝ) * s) ^ (N - M) * Real.exp (-(M : ℝ) * s) := by
  rw [expMaxMinDensity_def, TauCeti.Probability.gammaPDFReal_nat_eq (Nat.succ_pos _) hs,
    Nat.succ_sub_one, mul_pow, pow_succ', neg_mul]
  ring

/-- Positivity of `expMaxMinDensity M N s` when `1 ≤ M` and `0 < s`. -/
theorem expMaxMinDensity_pos {M N : ℕ} (hM : 1 ≤ M) {s : ℝ} (hs : 0 < s) :
    0 < expMaxMinDensity M N s := by
  rw [expMaxMinDensity_eq_of_nonneg M N hs.le]
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  positivity

/-- Link between `pdf` of `S^*` and `expMaxMinDensity`. -/
theorem pdf_maxMinSpacing_exp_eq_expMaxMinDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) {T : ℕ → Ω → ℝ} (hindep : iIndepFun T P)
    (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P) :
    pdf (fun ω ↦ maxMinSpacing M N (walkPos (fun j ↦ T j ω))) P =ᵐ[volume]
      fun s ↦ ENNReal.ofReal (expMaxMinDensity M N s) :=
  TauCeti.Probability.pdf_eq_gammaPDF_of_hasLaw_gammaMeasure
    (hasLaw_maxMinSpacing_exp hM hMN hindep hlaw)

/-- Explicit density `f_{M \widetilde{S}}(s)` of `M \widetilde{S}` under i.i.d. rate-1
exponential gaps, matching `betaPDFReal ((N - M + 1 : ℕ) : ℝ) ((M - 1 : ℕ) : ℝ) s`. -/
noncomputable def expScaledRelDensity (M N : ℕ) (s : ℝ) : ℝ :=
  betaPDFReal ((N - M + 1 : ℕ) : ℝ) ((M - 1 : ℕ) : ℝ) s

/-- Definitional unfolding of `expScaledRelDensity`. -/
theorem expScaledRelDensity_def (M N : ℕ) (s : ℝ) :
    expScaledRelDensity M N s = betaPDFReal ((N - M + 1 : ℕ) : ℝ) ((M - 1 : ℕ) : ℝ) s :=
  (rfl)

/-- Explicit factorial formula for `expScaledRelDensity` when `2 ≤ M ≤ N` and `s ∈ (0, 1)`. -/
theorem expScaledRelDensity_eq_of_mem {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N) {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    expScaledRelDensity M N s =
      ((N - 1).factorial : ℝ) / (((N - M).factorial : ℝ) * ((M - 2).factorial : ℝ)) *
        s ^ (N - M) * (1 - s) ^ (M - 2) := by
  have hab : ((N - M + 1 : ℕ) : ℝ) + ((M - 1 : ℕ) : ℝ) = (N : ℝ) := by
    exact_mod_cast (by omega : (N - M + 1) + (M - 1) = N)
  have hΓN : Real.Gamma (N : ℝ) = ((N - 1).factorial : ℝ) := by
    rw [show (N : ℝ) = ((N - 1 : ℕ) : ℝ) + 1 by exact_mod_cast (by omega : N = (N - 1) + 1),
      Real.Gamma_nat_eq_factorial]
  have hΓb : Real.Gamma ((M - 1 : ℕ) : ℝ) = ((M - 2).factorial : ℝ) := by
    rw [show ((M - 1 : ℕ) : ℝ) = ((M - 2 : ℕ) : ℝ) + 1 by
        exact_mod_cast (by omega : M - 1 = (M - 2) + 1), Real.Gamma_nat_eq_factorial]
  rw [expScaledRelDensity_def, betaPDFReal, ite_eq_left ⟨hs.1, hs.2⟩,
    ProbabilityTheory.beta, hab, hΓN, Nat.cast_succ, Real.Gamma_nat_eq_factorial, hΓb,
    add_sub_cancel_right, show ((M - 1 : ℕ) : ℝ) - 1 = ((M - 2 : ℕ) : ℝ) by
      exact_mod_cast (by omega : ((M - 1 : ℕ) : ℤ) - 1 = (M - 2 : ℕ)),
    Real.rpow_natCast, Real.rpow_natCast, one_div_div]

/-- Positivity of `expScaledRelDensity M N s` when `2 ≤ M ≤ N` and `s ∈ (0, 1)`. -/
theorem expScaledRelDensity_pos {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N) {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) : 0 < expScaledRelDensity M N s := by
  rw [expScaledRelDensity_eq_of_mem hM hMN hs]
  have hs1 := hs.1; have hs2 := sub_pos.mpr hs.2; positivity

/-- Link between `pdf` of `M \widetilde{S}` and `expScaledRelDensity`. -/
theorem pdf_mul_relMaxMinSpacing_exp_eq_expScaledRelDensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N) {T : ℕ → Ω → ℝ}
    (hindep : iIndepFun T P) (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P) :
    pdf (fun ω ↦ (M : ℝ) * relMaxMinSpacing M N (walkPos (fun j ↦ T j ω))) P =ᵐ[volume]
      fun s ↦ ENNReal.ofReal (expScaledRelDensity M N s) :=
  TauCeti.Probability.pdf_eq_betaPDF_of_hasLaw_betaMeasure
    (hasLaw_mul_relMaxMinSpacing_exp hM hMN hindep hlaw)

/-- Exact identity relating `expScaledRelDensity M N s` on `(0, 1)` to
`(1 / M) * f_{\widetilde{S}}(s / M)` from `eq:density_Stilde`. -/
theorem expScaledRelDensity_eq_div_relMaxMinSpacing_density {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    expScaledRelDensity M N s =
      ((N - 1).choose (M - 1) : ℝ) * ((M : ℝ) - 1) * s ^ (N - M) * (1 - s) ^ (M - 2) := by
  rw [expScaledRelDensity_eq_of_mem hM hMN hs]
  have hbin := Nat.choose_mul_factorial_mul_factorial (by omega : M - 1 ≤ N - 1)
  rw [show (N - 1) - (M - 1) = N - M by omega] at hbin
  have hbinR : ((N - 1).choose (M - 1) : ℝ) * ((M - 1).factorial : ℝ) *
      ((N - M).factorial : ℝ) = ((N - 1).factorial : ℝ) := by exact_mod_cast hbin
  have hMfac : ((M - 1).factorial : ℝ) = ((M : ℝ) - 1) * ((M - 2).factorial : ℝ) := by
    rw [show M - 1 = (M - 2) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
    congr 1; exact_mod_cast (by omega : ((M - 2 + 1 : ℕ) : ℤ) = (M : ℤ) - 1)
  rw [← hbinR, hMfac]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N - M)),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (M - 2))]

/-- Link between `pdf` of `\widetilde{S}` and `M * expScaledRelDensity M N (M * s)`
(`eq:density_Stilde`). -/
theorem pdf_relMaxMinSpacing_exp_eq_mul_expScaledRelDensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N) {T : ℕ → Ω → ℝ}
    (hindep : iIndepFun T P) (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P) :
    pdf (fun ω ↦ relMaxMinSpacing M N (walkPos (fun j ↦ T j ω))) P =ᵐ[volume]
      fun s ↦ ENNReal.ofReal ((M : ℝ) * expScaledRelDensity M N ((M : ℝ) * s)) := by
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  refine (pdf_relMaxMinSpacing_exp hM hMN hindep hlaw).trans ?_
  filter_upwards [(volume : Measure ℝ).ae_ne 0, (volume : Measure ℝ).ae_ne (1 / (M : ℝ))]
    with s hs0 hsM
  by_cases hmem : s ∈ Set.Icc (0 : ℝ) (1 / (M : ℝ))
  · have hMs : (M : ℝ) * s ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨mul_pos hM0 (lt_of_le_of_ne hmem.1 hs0.symm),
        (lt_div_iff₀' hM0).mp (lt_of_le_of_ne hmem.2 hsM)⟩
    rw [ite_eq_left hmem, expScaledRelDensity_eq_div_relMaxMinSpacing_density hM hMN hMs]
    congr 1; ring
  · have hnot : (M : ℝ) * s ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ hmem
      ⟨(mul_pos_iff_of_pos_left hM0).mp h.1 |>.le, ((lt_div_iff₀' hM0).mpr h.2).le⟩
    rw [ite_eq_right hmem, expScaledRelDensity_def, betaPDFReal,
      ite_eq_right (by simpa only [Set.mem_Ioo] using hnot), mul_zero]

/-! ### Stirling and logarithmic Taylor expansion helpers -/

private lemma log_mul3 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Real.log (a * b * c) = Real.log a + Real.log b + Real.log c := by
  rw [Real.log_mul (mul_pos ha hb).ne' hc.ne', Real.log_mul ha.ne' hb.ne']

private lemma log_mul4 {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    Real.log (a * b * c * d) = Real.log a + Real.log b + Real.log c + Real.log d := by
  rw [Real.log_mul (mul_pos (mul_pos ha hb) hc).ne' hd.ne', log_mul3 ha hb hc]

private lemma log_factorial_eq_stirling {m : ℕ} (hm : 1 ≤ m) :
    Real.log (m.factorial : ℝ) =
      (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) + (1 / 2 : ℝ) * Real.log (2 * π * (m : ℝ)) +
        Real.log (Stirling.stirlingSeq m / √π) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hst_pos : 0 < Stirling.stirlingSeq m := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; exact Stirling.stirlingSeq'_pos k
  have hlog_st := Stirling.log_stirlingSeq_formula m
  have hdiv : Real.log (Stirling.stirlingSeq m / √π) =
      Real.log (Stirling.stirlingSeq m) - (1 / 2 : ℝ) * Real.log π := by
    rw [Real.log_div hst_pos.ne' (Real.sqrt_pos.mpr Real.pi_pos).ne', Real.log_sqrt Real.pi_pos.le]
    ring
  have hlog_exp : (m : ℝ) * Real.log ((m : ℝ) / Real.exp 1) = (m : ℝ) * Real.log (m : ℝ) - m := by
    rw [Real.log_div hm0.ne' (Real.exp_pos 1).ne', Real.log_exp]; ring
  have hlog_pi : (1 / 2 : ℝ) * Real.log (2 * π * (m : ℝ)) =
      (1 / 2 : ℝ) * Real.log (2 * (m : ℝ)) + (1 / 2 : ℝ) * Real.log π := by
    rw [show 2 * π * (m : ℝ) = (2 * (m : ℝ)) * π by ring,
      Real.log_mul (mul_pos two_pos hm0).ne' Real.pi_pos.ne']
    ring
  linarith

private lemma tendsto_log_stirlingSeq_div_sqrt_pi :
    Tendsto (fun m : ℕ ↦ Real.log (Stirling.stirlingSeq m / √π)) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun m : ℕ ↦ Stirling.stirlingSeq m / √π) atTop (𝓝 (√π / √π)) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi.div_const √π
  rw [div_self (Real.sqrt_pos.mpr Real.pi_pos).ne'] at hdiv
  simpa only [Function.comp_def, Real.log_one] using
    (Real.continuousAt_log one_ne_zero).tendsto.comp hdiv

private lemma abs_log_one_add_sub_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := by
  have hx1 : 0 < 1 + x := by linarith [(abs_le.mp hx).1]
  have hx2 : 0 ≤ 1 + 2 * x := by linarith [(abs_le.mp hx).1]
  have hupper : Real.log (1 + x) - x ≤ 0 := by linarith [Real.log_le_sub_one_of_pos hx1]
  have hlower_inv : Real.log (1 + x)⁻¹ ≤ (1 + x)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr hx1)
  rw [Real.log_inv] at hlower_inv
  have hdiff : 1 - (1 + x)⁻¹ - (x - 2 * x ^ 2) = x ^ 2 * (1 + 2 * x) / (1 + x) := by
    field_simp [hx1.ne']; ring
  have hnn : 0 ≤ x ^ 2 * (1 + 2 * x) / (1 + x) := by positivity
  exact abs_le.mpr ⟨by linarith, by linarith [sq_nonneg x]⟩

private lemma log_one_add_div_eq {c N t : ℝ} (hc : 0 < c) (hN : 0 < N) (hsum : 0 < c * N + t) :
    Real.log (1 + t / (c * N)) = Real.log (c * N + t) - Real.log c - Real.log N := by
  rw [show 1 + t / (c * N) = (c * N + t) / (c * N) by field_simp [hc.ne', hN.ne'],
    Real.log_div hsum.ne' (mul_pos hc hN).ne', Real.log_mul hc.ne' hN.ne']
  ring

private lemma tendsto_mul_log_one_add_sub {c α : ℝ} (hα : 0 < α) {d r : ℕ → ℝ}
    (hd : d =O[atTop] (1 : ℕ → ℝ)) (hr : r =O[atTop] (1 : ℕ → ℝ)) :
    Tendsto (fun (N : ℕ) ↦
      (c * (N : ℝ) + d N) * Real.log (1 + r N / (α * (N : ℝ))) - (c / α) * r N) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := hd.exists_pos
  obtain ⟨R, hR_pos, hR⟩ := hr.exists_pos
  have hd_le : ∀ᶠ N in atTop, |d N| ≤ C := hC.bound.mono fun N hN ↦ by
    simpa only [Real.norm_eq_abs, Pi.one_apply, norm_one, mul_one] using hN
  have hr_le : ∀ᶠ N in atTop, |r N| ≤ R := hR.bound.mono fun N hN ↦ by
    simpa only [Real.norm_eq_abs, Pi.one_apply, norm_one, mul_one] using hN
  have hu_lim : Tendsto (fun (N : ℕ) ↦ r N / (α * (N : ℝ))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa only [div_div] using
      (tendsto_const_nhds (x := R / α)).div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [hr_le, eventually_gt_atTop 0] with N hRN hN0
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN0
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hα hN_pos)]
    exact div_le_div_of_nonneg_right hRN (mul_pos hα hN_pos).le
  have hu_half : ∀ᶠ (N : ℕ) in atTop, |r N / (α * (N : ℝ))| ≤ 1 / 2 :=
    (tendsto_zero_iff_norm_tendsto_zero.mp hu_lim).eventually_le_const
      (by norm_num : (0 : ℝ) < 1 / 2)
  have hlog_lim : Tendsto (fun (N : ℕ) ↦ Real.log (1 + r N / (α * (N : ℝ)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp
        (by simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hu_lim)
  have hmaj : ∀ᶠ (N : ℕ) in atTop,
      |(c * (N : ℝ) + d N) * Real.log (1 + r N / (α * (N : ℝ))) - (c / α) * r N| ≤
        2 * |c| * R ^ 2 / α ^ 2 / (N : ℝ) + C * |Real.log (1 + r N / (α * (N : ℝ)))| := by
    filter_upwards [hd_le, hr_le, hu_half, eventually_gt_atTop 0] with N hdN hrN huN hN0
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN0
    let u := r N / (α * (N : ℝ))
    have hsplit : (c * (N : ℝ) + d N) * Real.log (1 + u) - (c / α) * r N =
        (c * (N : ℝ)) * (Real.log (1 + u) - u) + d N * Real.log (1 + u) := by
      dsimp only [u]; field_simp [hα.ne', hN_pos.ne']; ring
    have hr2 : r N ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hR_pos.le])
    have h1 : |(c * (N : ℝ)) * (Real.log (1 + u) - u)| ≤ 2 * |c| * R ^ 2 / α ^ 2 / (N : ℝ) := by
      rw [abs_mul, abs_mul, abs_of_pos hN_pos]
      calc |c| * (N : ℝ) * |Real.log (1 + u) - u|
          ≤ |c| * (N : ℝ) * (2 * u ^ 2) := by gcongr; exact abs_log_one_add_sub_le huN
        _ = 2 * |c| * r N ^ 2 / α ^ 2 / (N : ℝ) := by
            dsimp only [u]; field_simp [hα.ne', hN_pos.ne']
        _ ≤ 2 * |c| * R ^ 2 / α ^ 2 / (N : ℝ) := by gcongr
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add h1
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hdN (abs_nonneg _)))
  refine squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using hmaj) ?_
  simpa only [abs_zero, add_zero, mul_zero] using
    ((tendsto_const_nhds (x := 2 * |c| * R ^ 2 / α ^ 2)).div_atTop
      tendsto_natCast_atTop_atTop).add ((tendsto_const_nhds (x := C)).mul hlog_lim.abs)

private lemma isBigO_neg_sub_of_isBigO {α : ℝ} {M : ℕ → ℕ}
    (hM : (fun N : ℕ ↦ (M N : ℝ) - α * (N : ℝ)) =O[atTop] (1 : ℕ → ℝ)) :
    (fun N : ℕ ↦ α * (N : ℝ) - (M N : ℝ)) =O[atTop] (1 : ℕ → ℝ) := by
  simpa only [neg_sub] using hM.neg_left

private lemma tendsto_ratio_of_sub_isBigO {α : ℝ} {M : ℕ → ℕ}
    (hM : (fun N : ℕ ↦ (M N : ℝ) - α * (N : ℝ)) =O[atTop] (1 : ℕ → ℝ)) :
    Tendsto (fun (N : ℕ) ↦ (M N : ℝ) / (N : ℝ)) atTop (𝓝 α) := by
  obtain ⟨C, _, hC⟩ := hM.exists_pos
  have hdiff : Tendsto (fun (N : ℕ) ↦ ((M N : ℝ) - α * (N : ℝ)) / (N : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      ((tendsto_const_nhds (x := C)).div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [hC.bound, eventually_gt_atTop 0] with N hN hN0
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN0
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hN_pos]
    exact div_le_div_of_nonneg_right
      (by simpa only [Real.norm_eq_abs, Pi.one_apply, norm_one, mul_one] using hN) hN_pos.le
  simpa only [zero_add] using (hdiff.add_const α).congr'
    ((eventually_gt_atTop 0).mono fun N hN0 ↦ by field_simp [(Nat.cast_pos.mpr hN0).ne']; ring)

private lemma eventually_two_le_lt_of_tendsto_ratio {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {M : ℕ → ℕ} (hlim : Tendsto (fun (N : ℕ) ↦ (M N : ℝ) / (N : ℝ)) atTop (𝓝 α)) :
    ∀ᶠ N in atTop, 2 ≤ M N ∧ M N + 1 ≤ N := by
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (4 / α)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / (1 - α))
  filter_upwards [hlim.eventually (lt_mem_nhds (show α / 2 < α by linarith [hα.1])),
    hlim.eventually (gt_mem_nhds (show α < (α + 1) / 2 by linarith [hα.2])),
    eventually_ge_atTop (max N₁ N₂)] with N hgtN hltN hge
  have hN1 : 4 / α < (N : ℝ) :=
    lt_of_lt_of_le hN₁ (Nat.cast_le.mpr (le_trans (le_max_left _ _) hge))
  have hN2 : 2 / (1 - α) < (N : ℝ) :=
    lt_of_lt_of_le hN₂ (Nat.cast_le.mpr (le_trans (le_max_right _ _) hge))
  have hN_pos : (0 : ℝ) < N := lt_trans (div_pos (by norm_num) hα.1) hN1
  have h1 : (2 : ℝ) < (α / 2) * (N : ℝ) := by linarith [(div_lt_iff₀ hα.1).mp hN1]
  have h2 : (1 : ℝ) < ((1 - α) / 2) * (N : ℝ) := by
    linarith [(div_lt_iff₀ (sub_pos.mpr hα.2)).mp hN2]
  have hgt' := (lt_div_iff₀ hN_pos).mp hgtN
  have hlt' := (div_lt_iff₀ hN_pos).mp hltN
  exact ⟨by exact_mod_cast (by linarith : (2 : ℝ) ≤ (M N : ℝ)),
    by exact_mod_cast (by linarith : (M N : ℝ) + 1 ≤ (N : ℝ))⟩

private lemma tendsto_nat_sub_atTop_of_tendsto_ratio {α : ℝ} (hα : α < 1) {M : ℕ → ℕ}
    (hratio : Tendsto (fun (N : ℕ) ↦ (M N : ℝ) / (N : ℝ)) atTop (𝓝 α))
    (hbounds : ∀ᶠ N in atTop, M N ≤ N) : Tendsto (fun N : ℕ ↦ N - M N) atTop atTop := by
  have hev : ∀ᶠ (N : ℕ) in atTop, ((1 - α) / 2) * (N : ℝ) ≤ ((N - M N : ℕ) : ℝ) := by
    filter_upwards [hratio.eventually (gt_mem_nhds (show α < (α + 1) / 2 by linarith)),
      hbounds, eventually_gt_atTop 0] with N hltN hle hN0
    have hMn : (M N : ℝ) < ((α + 1) / 2) * (N : ℝ) := (div_lt_iff₀ (Nat.cast_pos.mpr hN0)).mp hltN
    rw [Nat.cast_sub hle]; linarith
  exact tendsto_natCast_atTop_iff.mp
    (tendsto_atTop_mono' atTop hev (tendsto_natCast_atTop_atTop.const_mul_atTop' (by linarith)))

private lemma tendsto_nat_sub_div_of_tendsto_ratio {α : ℝ} {M : ℕ → ℕ}
    (hratio : Tendsto (fun (N : ℕ) ↦ (M N : ℝ) / (N : ℝ)) atTop (𝓝 α))
    (hbounds : ∀ᶠ N in atTop, M N ≤ N) :
    Tendsto (fun (N : ℕ) ↦ ((N - M N : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 (1 - α)) := by
  refine (tendsto_const_nhds.sub hratio).congr' ?_
  filter_upwards [hbounds, eventually_gt_atTop 0] with N hle hN0
  rw [Nat.cast_sub hle]; field_simp [(Nat.cast_pos.mpr hN0).ne']

private lemma isBigO_floor_sub {α : ℝ} (hα : 0 ≤ α) :
    (fun N : ℕ ↦ (Nat.floor (α * (N : ℝ)) : ℝ) - α * (N : ℝ)) =O[atTop] (1 : ℕ → ℝ) := by
  refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun N ↦ ?_)
  have hle := Nat.floor_le (mul_nonneg hα (Nat.cast_nonneg N))
  have hlt := Nat.lt_floor_add_one (α * (N : ℝ))
  simpa only [Real.norm_eq_abs, Pi.one_apply, norm_one, mul_one] using
    abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### Repaired and exact density large-deviation theorems (`eq:subleading-exp*`) -/

private lemma exp_subleading_common {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {M : ℕ → ℕ}
    (hM : (fun N : ℕ ↦ (M N : ℝ) - α * (N : ℝ)) =O[atTop] (1 : ℕ → ℝ)) :
    (fun N : ℕ ↦ α * (N : ℝ) - (M N : ℝ)) =O[atTop] (1 : ℕ → ℝ) ∧
    Tendsto (fun (N : ℕ) ↦ (M N : ℝ) / (N : ℝ)) atTop (𝓝 α) ∧
    (∀ᶠ N in atTop, 2 ≤ M N ∧ M N + 1 ≤ N) ∧ Tendsto (fun N : ℕ ↦ N - M N) atTop atTop ∧
    Tendsto (fun (N : ℕ) ↦ ((N - M N : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 (1 - α)) ∧
    Tendsto (fun (N : ℕ) ↦ ((1 - α) * (N : ℝ) + (α * (N : ℝ) - (M N : ℝ))) *
      Real.log (1 + (α * (N : ℝ) - (M N : ℝ)) / ((1 - α) * (N : ℝ))) -
        (α * (N : ℝ) - (M N : ℝ))) atTop (𝓝 0) := by
  have hr := isBigO_neg_sub_of_isBigO hM
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hratio := tendsto_ratio_of_sub_isBigO hM
  have hbounds := eventually_two_le_lt_of_tendsto_ratio hα hratio
  have hle : ∀ᶠ N in atTop, M N ≤ N := hbounds.mono fun _ h ↦ by omega
  refine ⟨hr, hratio, hbounds, tendsto_nat_sub_atTop_of_tendsto_ratio hα.2 hratio hle,
    tendsto_nat_sub_div_of_tendsto_ratio hratio hle, ?_⟩
  simpa only [div_self h1α.ne', one_mul] using tendsto_mul_log_one_add_sub (c := 1 - α) h1α hr hr

private lemma exp_subleading_pointwise {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {M N : ℕ}
    (hN : 2 ≤ M ∧ M + 1 ≤ N) :
    (0 : ℝ) < N ∧ (0 : ℝ) < M ∧ 1 ≤ N - M ∧ (0 : ℝ) < ((N - M : ℕ) : ℝ) ∧
    ((N - M : ℕ) : ℝ) = (1 - α) * (N : ℝ) + (α * (N : ℝ) - (M : ℝ)) ∧
    (M : ℝ) = α * (N : ℝ) - (α * (N : ℝ) - (M : ℝ)) ∧
    Real.log (1 + (α * (N : ℝ) - (M : ℝ)) / ((1 - α) * (N : ℝ))) =
      Real.log ((N - M : ℕ) : ℝ) - Real.log (1 - α) - Real.log (N : ℝ) ∧
    Real.log (1 + -(α * (N : ℝ) - (M : ℝ)) / (α * (N : ℝ))) =
      Real.log (M : ℝ) - Real.log α - Real.log (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hm_ge : 1 ≤ N - M := by omega
  have hm_pos : (0 : ℝ) < ((N - M : ℕ) : ℝ) := Nat.cast_pos.mpr hm_ge
  have hm_eq : ((N - M : ℕ) : ℝ) = (1 - α) * (N : ℝ) + (α * (N : ℝ) - (M : ℝ)) := by
    rw [Nat.cast_sub (by omega : M ≤ N)]; ring
  have hM_eq : (M : ℝ) = α * (N : ℝ) - (α * (N : ℝ) - (M : ℝ)) := by ring
  refine ⟨hN_pos, hM_pos, hm_ge, hm_pos, hm_eq, hM_eq, ?_, ?_⟩
  · rw [log_one_add_div_eq (sub_pos.mpr hα.2) hN_pos (by rw [← hm_eq]; exact hm_pos), ← hm_eq]
  · rw [log_one_add_div_eq hα.1 hN_pos (by rw [← sub_eq_add_neg, ← hM_eq]; exact hM_pos),
      ← sub_eq_add_neg, ← hM_eq]

/-- Repaired density large-deviation asymptotic for `S^*` (`eq:subleading-exp`, `L800–805`):
for `α ∈ (0, 1)`, `s > 0`, and `M N - α N = O(1)` (including `M N = ⌊α N⌋₊`),
`-(1/N) log f_{S^*}(s)` equals `expRateFun α s - ((α N - M N) / N) *`
`(s + 1 - 1/α + log(α s / (1 - α))) + (1/N) log √(2π(1 - α)/(α² N)) + o(1/N)`. -/
theorem tendsto_subleading_exp_repaired {α s : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hs : 0 < s)
    {M : ℕ → ℕ} (hM : (fun N : ℕ ↦ (M N : ℝ) - α * (N : ℝ)) =O[atTop] (1 : ℕ → ℝ)) :
    Tendsto (fun (N : ℕ) ↦ (N : ℝ) * (-(1 / (N : ℝ)) * Real.log (expMaxMinDensity (M N) N s) -
        expRateFun α s + ((α * (N : ℝ) - (M N : ℝ)) / (N : ℝ)) *
          (s + 1 - 1 / α + Real.log (α * s / (1 - α))) -
        (1 / (N : ℝ)) * Real.log (√(2 * π * (1 - α) / (α ^ 2 * (N : ℝ)))))) atTop (𝓝 0) := by
  obtain ⟨hr, hratio, hbounds, hm_top, hm_ratio, ht1⟩ := exp_subleading_common hα hM
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hst_lim : Tendsto (fun N : ℕ ↦ Real.log (Stirling.stirlingSeq (N - M N) / √π))
      atTop (𝓝 0) := tendsto_log_stirlingSeq_div_sqrt_pi.comp hm_top
  have ht2 := tendsto_mul_log_one_add_sub (c := -(1 - α)) hα.1 hr.neg_left hr.neg_left
  have hsqrt_lim : Tendsto (fun (N : ℕ) ↦ (1 / 2 : ℝ) * Real.log
      ((((N - M N : ℕ) : ℝ) / (N : ℝ) / (1 - α)) * (α / ((M N : ℝ) / (N : ℝ))) ^ 2))
      atTop (𝓝 0) := by
    have harg : Tendsto (fun (N : ℕ) ↦ (((N - M N : ℕ) : ℝ) / (N : ℝ) / (1 - α)) *
        (α / ((M N : ℝ) / (N : ℝ))) ^ 2) atTop (𝓝 1) := by
      simpa only [Pi.div_apply, div_self h1α.ne', div_self hα.1.ne', one_pow, mul_one] using
        (hm_ratio.div_const (1 - α)).mul (((tendsto_const_nhds (x := α)).div hratio hα.1.ne').pow 2)
    simpa only [Function.comp_def, Real.log_one, mul_zero] using
      (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
        ((Real.continuousAt_log one_ne_zero).tendsto.comp harg)
  have hsum := ((ht1.add ht2).add hsqrt_lim).add hst_lim
  simp only [add_zero] at hsum
  refine hsum.congr' (hbounds.mono fun N hN ↦ ?_)
  dsimp only
  obtain ⟨hN_pos, hM_pos, hm_ge, hm_pos, hm_eq, hM_eq, hlog_1p, hlog_1m⟩ :=
    exp_subleading_pointwise hα hN
  have hlog_rat : Real.log (α * s / (1 - α)) = Real.log α + Real.log s - Real.log (1 - α) := by
    rw [Real.log_div (mul_pos hα.1 hs).ne' h1α.ne', Real.log_mul hα.1.ne' hs.ne']
  have hlog_dens : -Real.log (expMaxMinDensity (M N) N s) =
      (M N : ℝ) * s - ((N - M N : ℕ) : ℝ) * Real.log (M N : ℝ) - Real.log (M N : ℝ) -
        ((N - M N : ℕ) : ℝ) * Real.log s + Real.log (((N - M N).factorial : ℝ)) := by
    rw [expMaxMinDensity_eq_of_nonneg (M N) N hs.le]
    have hfac : (0 : ℝ) < ((N - M N).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hpow : (0 : ℝ) < ((M N : ℝ) * s) ^ (N - M N) := pow_pos (mul_pos hM_pos hs) _
    rw [Real.log_mul (mul_pos (div_pos hM_pos hfac) hpow).ne' (Real.exp_pos _).ne',
      Real.log_mul (div_pos hM_pos hfac).ne' hpow.ne', Real.log_div hM_pos.ne' hfac.ne',
      Real.log_pow, Real.log_mul hM_pos.ne' hs.ne', Real.log_exp]; ring
  rw [log_factorial_eq_stirling hm_ge] at hlog_dens
  set arg := 2 * π * (1 - α) / (α ^ 2 * (N : ℝ))
  set L := (1 / 2 : ℝ) * Real.log ((((N - M N : ℕ) : ℝ) / (N : ℝ) / (1 - α)) *
    (α / ((M N : ℝ) / (N : ℝ))) ^ 2)
  have hlog_sqrt : (1 / 2 : ℝ) * Real.log (2 * π * ((N - M N : ℕ) : ℝ)) - Real.log (M N : ℝ) -
      Real.log (√arg) = L := by
    have hpi := Real.pi_pos
    have harg := div_pos (mul_pos (mul_pos two_pos hpi) h1α) (mul_pos (pow_pos hα.1 2) hN_pos)
    have hM2 : Real.log (M N : ℝ) = (1 / 2 : ℝ) * Real.log ((M N : ℝ) ^ 2) := by
      rw [Real.log_pow]; ring
    rw [Real.log_sqrt harg.le, hM2,
      show (1 / 2 : ℝ) * Real.log (2 * π * ((N - M N : ℕ) : ℝ)) -
          (1 / 2 : ℝ) * Real.log ((M N : ℝ) ^ 2) - Real.log arg / 2 =
        (1 / 2 : ℝ) * (Real.log (2 * π * ((N - M N : ℕ) : ℝ)) -
          (Real.log ((M N : ℝ) ^ 2) + Real.log arg)) by ring,
      ← Real.log_mul (pow_pos hM_pos 2).ne' harg.ne',
      ← Real.log_div (mul_pos (mul_pos two_pos hpi) hm_pos).ne'
        (mul_pos (pow_pos hM_pos 2) harg).ne']
    dsimp only [L]; congr 2
    field_simp [hpi.ne', h1α.ne', hM_pos.ne', hN_pos.ne', hα.1.ne']
  have hsqrt_sub : (1 / 2 : ℝ) * Real.log (2 * π * ((N - M N : ℕ) : ℝ)) =
      L + Real.log (M N : ℝ) + Real.log (√arg) := by linarith [hlog_sqrt]
  have hmul_rhs : (N : ℝ) * (-(1 / (N : ℝ)) * Real.log (expMaxMinDensity (M N) N s) -
        expRateFun α s + ((α * (N : ℝ) - (M N : ℝ)) / (N : ℝ)) *
          (s + 1 - 1 / α + Real.log (α * s / (1 - α))) - (1 / (N : ℝ)) * Real.log (√arg)) =
      -Real.log (expMaxMinDensity (M N) N s) - Real.log (√arg) - (N : ℝ) * expRateFun α s +
        (α * (N : ℝ) - (M N : ℝ)) * (s + 1 - 1 / α + Real.log (α * s / (1 - α))) := by
    field_simp [hN_pos.ne']; ring
  rw [hmul_rhs, hlog_dens, hsqrt_sub, hlog_1p, hlog_1m, expRateFun_def, hlog_rat, hm_eq, hM_eq]
  field_simp [hα.1.ne']; ring

/-- Floor specialization of `tendsto_subleading_exp_repaired` for `M N = ⌊α N⌋₊` (`L798–805`). -/
theorem tendsto_subleading_exp_repaired_floor {α s : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hs : 0 < s) :
    Tendsto (fun (N : ℕ) ↦ (N : ℝ) * (-(1 / (N : ℝ)) *
        Real.log (expMaxMinDensity ⌊α * (N : ℝ)⌋₊ N s) - expRateFun α s +
        ((α * (N : ℝ) - (⌊α * (N : ℝ)⌋₊ : ℝ)) / (N : ℝ)) *
          (s + 1 - 1 / α + Real.log (α * s / (1 - α))) -
        (1 / (N : ℝ)) * Real.log (√(2 * π * (1 - α) / (α ^ 2 * (N : ℝ)))))) atTop (𝓝 0) :=
  tendsto_subleading_exp_repaired hα hs (isBigO_floor_sub hα.1.le)

/-- Exact `M k = α * N k` corollary along `N k → ∞` matching literal `eq:subleading-exp`
(`L800–805`, non-vacuous for rational `α`). -/
theorem tendsto_subleading_exp_of_eq {α s : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hs : 0 < s)
    {M N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hM_eq : ∀ᶠ k in atTop, (M k : ℝ) = α * (N k : ℝ)) :
    Tendsto (fun (k : ℕ) ↦ (N k : ℝ) *
        (-(1 / (N k : ℝ)) * Real.log (expMaxMinDensity (M k) (N k) s) - expRateFun α s -
          (1 / (N k : ℝ)) * Real.log (√(2 * π * (1 - α) / (α ^ 2 * (N k : ℝ))))))
      atTop (𝓝 0) := by
  refine ((tendsto_subleading_exp_repaired_floor hα hs).comp hN).congr'
    (hM_eq.mono fun k hk ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [show ⌊α * (N k : ℝ)⌋₊ = M k by rw [← hk, Nat.floor_natCast],
    hk, sub_self, zero_div, zero_mul, add_zero]

/-- Repaired density large-deviation asymptotic for `M \widetilde{S}` (`eq:subleading-exp_rel`,
`L807–812`): for `α ∈ (0, 1)`, `s ∈ (0, 1)`, and `M N - α N = O(1)` (including `M N = ⌊α N⌋₊`),
`-(1/N) log f_{M \widetilde{S}}(s)` equals `expRelRateFun α s +`
`((α N - M N) / N) * log((1 - α) * (1 - s) / (α * s)) +`
`(1/N) log ((1 - s)^2 * √(2π(1 - α)/(α³ N))) + o(1/N)`. -/
theorem tendsto_subleading_exp_rel_repaired {α s : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) {M : ℕ → ℕ}
    (hM : (fun N : ℕ ↦ (M N : ℝ) - α * (N : ℝ)) =O[atTop] (1 : ℕ → ℝ)) :
    Tendsto (fun (N : ℕ) ↦ (N : ℝ) * (-(1 / (N : ℝ)) * Real.log (expScaledRelDensity (M N) N s) -
        expRelRateFun α s -
        ((α * (N : ℝ) - (M N : ℝ)) / (N : ℝ)) * Real.log ((1 - α) * (1 - s) / (α * s)) -
        (1 / (N : ℝ)) * Real.log ((1 - s) ^ 2 * √(2 * π * (1 - α) / (α ^ 3 * (N : ℝ))))))
      atTop (𝓝 0) := by
  obtain ⟨hr, hratio, hbounds, hm_top, hm_ratio, ht1⟩ := exp_subleading_common hα hM
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  have hM_top := tendsto_natCast_atTop_iff.mp (tendsto_natCast_atTop_of_tendsto_ratio hα.1 hratio)
  have hst_lim : Tendsto (fun N : ℕ ↦ -Real.log (Stirling.stirlingSeq N / √π) +
      Real.log (Stirling.stirlingSeq (N - M N) / √π) +
      Real.log (Stirling.stirlingSeq (M N) / √π)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_zero, add_zero] using
      (tendsto_log_stirlingSeq_div_sqrt_pi.neg.add
        (tendsto_log_stirlingSeq_div_sqrt_pi.comp hm_top)).add
        (tendsto_log_stirlingSeq_div_sqrt_pi.comp hM_top)
  have ht2 : Tendsto (fun (N : ℕ) ↦ (α * (N : ℝ) + -(α * (N : ℝ) - (M N : ℝ))) *
      Real.log (1 + -(α * (N : ℝ) - (M N : ℝ)) / (α * (N : ℝ))) -
        -(α * (N : ℝ) - (M N : ℝ))) atTop (𝓝 0) := by
    simpa only [div_self hα.1.ne', one_mul] using
      tendsto_mul_log_one_add_sub (c := α) hα.1 hr.neg_left hr.neg_left
  have hsqrt_lim : Tendsto (fun (N : ℕ) ↦
      (1 / 2 : ℝ) * Real.log ((((N - M N : ℕ) : ℝ) / (N : ℝ) / (1 - α)) *
        (α / ((M N : ℝ) / (N : ℝ))) * (α / (((M N - 1 : ℕ) : ℝ) / (N : ℝ))) ^ 2))
      atTop (𝓝 0) := by
    have hM1_ratio : Tendsto (fun (N : ℕ) ↦ ((M N - 1 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 α) := by
      have hsub : Tendsto (fun (N : ℕ) ↦ (M N : ℝ) / (N : ℝ) - (N : ℝ)⁻¹) atTop (𝓝 α) := by
        simpa only [Function.comp_def, sub_zero] using
          hratio.sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      refine hsub.congr' (hbounds.mono fun N hN ↦ ?_)
      dsimp only; rw [Nat.cast_sub (by omega : 1 ≤ M N), Nat.cast_one, inv_eq_one_div, sub_div]
    have harg : Tendsto (fun (N : ℕ) ↦ (((N - M N : ℕ) : ℝ) / (N : ℝ) / (1 - α)) *
        (α / ((M N : ℝ) / (N : ℝ))) * (α / (((M N - 1 : ℕ) : ℝ) / (N : ℝ))) ^ 2)
        atTop (𝓝 1) := by
      simpa only [Pi.div_apply, div_self h1α.ne', div_self hα.1.ne', one_pow, mul_one] using
        ((hm_ratio.div_const (1 - α)).mul ((tendsto_const_nhds (x := α)).div hratio hα.1.ne')).mul
          (((tendsto_const_nhds (x := α)).div hM1_ratio hα.1.ne').pow 2)
    simpa only [Function.comp_def, Real.log_one, mul_zero] using
      (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
        ((Real.continuousAt_log one_ne_zero).tendsto.comp harg)
  have hsum := ((ht1.add ht2).add hsqrt_lim).add hst_lim
  simp only [add_zero] at hsum
  refine hsum.congr' (hbounds.mono fun N hN ↦ ?_)
  dsimp only
  obtain ⟨hN_pos, hM_pos, hm_ge, hm_pos, hm_eq, hM_eq, hlog_1p, hlog_1m⟩ :=
    exp_subleading_pointwise hα hN
  have hM1_pos : (0 : ℝ) < (M N : ℝ) - 1 :=
    sub_pos.mpr (Nat.one_lt_cast.mpr (by omega : 1 < M N))
  have hM1_eq : ((M N - 1 : ℕ) : ℝ) = (M N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ M N), Nat.cast_one]
  have hlog_dens : -Real.log (expScaledRelDensity (M N) N s) =
      -Real.log (N.factorial : ℝ) + Real.log (N : ℝ) + Real.log (((N - M N).factorial : ℝ)) +
        Real.log ((M N).factorial : ℝ) - Real.log (M N : ℝ) - Real.log ((M N : ℝ) - 1) -
        ((N - M N : ℕ) : ℝ) * Real.log s - ((M N : ℝ) - 2) * Real.log (1 - s) := by
    rw [expScaledRelDensity_eq_of_mem hN.1 (by omega) hs]
    have hNf : ((N - 1).factorial : ℝ) = (N.factorial : ℝ) / (N : ℝ) := by
      rw [eq_div_iff hN_pos.ne', mul_comm]
      exact_mod_cast (Nat.mul_factorial_pred (by omega : N ≠ 0))
    have hMf : ((M N - 2).factorial : ℝ) =
        ((M N).factorial : ℝ) / ((M N : ℝ) * ((M N : ℝ) - 1)) := by
      have ha := Nat.mul_factorial_pred (by omega : M N ≠ 0)
      have hb := Nat.mul_factorial_pred (by omega : M N - 1 ≠ 0)
      rw [Nat.sub_sub, show 1 + 1 = 2 from rfl] at hb
      rw [eq_div_iff (mul_pos hM_pos hM1_pos).ne', ← hM1_eq]
      exact_mod_cast (by rw [← ha, ← hb]; ring :
        (M N - 2).factorial * (M N * (M N - 1)) = (M N).factorial)
    have hfN : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hfM : (0 : ℝ) < ((M N).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hfm : (0 : ℝ) < ((N - M N).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hq := div_pos (div_pos hfN hN_pos) (mul_pos hfm (div_pos hfM (mul_pos hM_pos hM1_pos)))
    rw [hNf, hMf, log_mul3 hq (pow_pos hs.1 _) (pow_pos h1s _),
      Real.log_div (div_pos hfN hN_pos).ne'
        (mul_pos hfm (div_pos hfM (mul_pos hM_pos hM1_pos))).ne',
      Real.log_div hfN.ne' hN_pos.ne',
      Real.log_mul hfm.ne' (div_pos hfM (mul_pos hM_pos hM1_pos)).ne',
      Real.log_div hfM.ne' (mul_pos hM_pos hM1_pos).ne', Real.log_mul hM_pos.ne' hM1_pos.ne',
      Real.log_pow, Real.log_pow, Nat.cast_sub hN.1, Nat.cast_ofNat]; ring
  rw [log_factorial_eq_stirling (by omega : 1 ≤ N), log_factorial_eq_stirling hm_ge,
    log_factorial_eq_stirling (by omega : 1 ≤ M N)] at hlog_dens
  set arg := 2 * π * (1 - α) / (α ^ 3 * (N : ℝ))
  set L := (1 / 2 : ℝ) * Real.log ((((N - M N : ℕ) : ℝ) / (N : ℝ) / (1 - α)) *
    (α / ((M N : ℝ) / (N : ℝ))) * (α / (((M N - 1 : ℕ) : ℝ) / (N : ℝ))) ^ 2)
  have hlog_sqrt : -(1 / 2 : ℝ) * Real.log (2 * π * (N : ℝ)) + Real.log (N : ℝ) +
      (1 / 2 : ℝ) * Real.log (2 * π * ((N - M N : ℕ) : ℝ)) +
      (1 / 2 : ℝ) * Real.log (2 * π * (M N : ℝ)) -
      Real.log (M N : ℝ) - Real.log ((M N : ℝ) - 1) + 2 * Real.log (1 - s) -
      Real.log ((1 - s) ^ 2 * √arg) = L := by
    have hpi := Real.pi_pos
    have harg := div_pos (mul_pos (mul_pos two_pos hpi) h1α) (mul_pos (pow_pos hα.1 3) hN_pos)
    have hsq (x : ℝ) : Real.log x = (1 / 2 : ℝ) * Real.log (x ^ 2) := by rw [Real.log_pow]; ring
    rw [Real.log_mul (pow_pos h1s 2).ne' (Real.sqrt_pos.mpr harg).ne', Real.log_pow,
      Real.log_sqrt harg.le, Nat.cast_ofNat, hsq N, hsq (M N), hsq ((M N : ℝ) - 1)]
    set A := (N : ℝ) ^ 2 * (2 * π * ((N - M N : ℕ) : ℝ)) * (2 * π * (M N : ℝ))
    set B := (2 * π * (N : ℝ)) * (M N : ℝ) ^ 2 * ((M N : ℝ) - 1) ^ 2 * arg
    have hA_eq := log_mul3 (pow_pos hN_pos 2) (mul_pos (mul_pos two_pos hpi) hm_pos)
      (mul_pos (mul_pos two_pos hpi) hM_pos)
    have hB_eq := log_mul4 (mul_pos (mul_pos two_pos hpi) hN_pos)
      (pow_pos hM_pos 2) (pow_pos hM1_pos 2) harg
    rw [show -(1 / 2 : ℝ) * Real.log (2 * π * (N : ℝ)) + (1 / 2 : ℝ) * Real.log ((N : ℝ) ^ 2) +
          (1 / 2 : ℝ) * Real.log (2 * π * ((N - M N : ℕ) : ℝ)) +
          (1 / 2 : ℝ) * Real.log (2 * π * (M N : ℝ)) -
          (1 / 2 : ℝ) * Real.log ((M N : ℝ) ^ 2) - (1 / 2 : ℝ) * Real.log (((M N : ℝ) - 1) ^ 2) +
          2 * Real.log (1 - s) - (2 * Real.log (1 - s) + Real.log arg / 2) =
        (1 / 2 : ℝ) * (Real.log A - Real.log B) by rw [hA_eq, hB_eq]; ring,
      ← Real.log_div (by positivity : 0 < A).ne' (by positivity : 0 < B).ne']
    dsimp only [L]; congr 2; dsimp only [A, B, arg]; rw [hM1_eq]
    field_simp [hpi.ne', h1α.ne', hN_pos.ne', hM_pos.ne', hM1_pos.ne', hα.1.ne']
  have hlog_r1 : Real.log ((1 - α) * (1 - s) / (α * s)) =
      Real.log (1 - α) + Real.log (1 - s) - Real.log α - Real.log s := by
    rw [Real.log_div (mul_pos h1α h1s).ne' (mul_pos hα.1 hs.1).ne',
      Real.log_mul h1α.ne' h1s.ne', Real.log_mul hα.1.ne' hs.1.ne']; ring
  have hlog_r2 : expRelRateFun α s =
      -α * (Real.log (1 - s) - Real.log α) - (1 - α) * (Real.log s - Real.log (1 - α)) := by
    rw [expRelRateFun_def, Real.log_div h1s.ne' hα.1.ne', Real.log_div hs.1.ne' h1α.ne']
  have hmul_rhs : (N : ℝ) * (-(1 / (N : ℝ)) * Real.log (expScaledRelDensity (M N) N s) -
        expRelRateFun α s -
        ((α * (N : ℝ) - (M N : ℝ)) / (N : ℝ)) * Real.log ((1 - α) * (1 - s) / (α * s)) -
        (1 / (N : ℝ)) * Real.log ((1 - s) ^ 2 * √arg)) =
      -Real.log (expScaledRelDensity (M N) N s) - Real.log ((1 - s) ^ 2 * √arg) -
        (N : ℝ) * expRelRateFun α s -
        (α * (N : ℝ) - (M N : ℝ)) * Real.log ((1 - α) * (1 - s) / (α * s)) := by
    field_simp [hN_pos.ne']; ring
  have hsqrt_sub : (1 / 2 : ℝ) * Real.log (2 * π * ((N - M N : ℕ) : ℝ)) =
      L + (1 / 2 : ℝ) * Real.log (2 * π * (N : ℝ)) - Real.log (N : ℝ) -
        (1 / 2 : ℝ) * Real.log (2 * π * (M N : ℝ)) + Real.log (M N : ℝ) +
        Real.log ((M N : ℝ) - 1) - 2 * Real.log (1 - s) + Real.log ((1 - s) ^ 2 * √arg) := by
    linarith [hlog_sqrt]
  rw [hmul_rhs, hlog_dens, hsqrt_sub, hlog_1p, hlog_1m, hlog_r1, hlog_r2, hm_eq, hM_eq]; ring

/-- Floor specialization of `tendsto_subleading_exp_rel_repaired` for `M N = ⌊α N⌋₊`
(`L798, L807–812`). -/
theorem tendsto_subleading_exp_rel_repaired_floor {α s : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun (N : ℕ) ↦ (N : ℝ) * (-(1 / (N : ℝ)) *
        Real.log (expScaledRelDensity ⌊α * (N : ℝ)⌋₊ N s) - expRelRateFun α s -
        ((α * (N : ℝ) - (⌊α * (N : ℝ)⌋₊ : ℝ)) / (N : ℝ)) *
          Real.log ((1 - α) * (1 - s) / (α * s)) -
        (1 / (N : ℝ)) * Real.log ((1 - s) ^ 2 * √(2 * π * (1 - α) / (α ^ 3 * (N : ℝ))))))
      atTop (𝓝 0) :=
  tendsto_subleading_exp_rel_repaired hα hs (isBigO_floor_sub hα.1.le)

/-- Exact `M k = α * N k` corollary along `N k → ∞` matching literal `eq:subleading-exp_rel`
(`L807–812`, non-vacuous for rational `α`). -/
theorem tendsto_subleading_exp_rel_of_eq {α s : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) {M N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hM_eq : ∀ᶠ k in atTop, (M k : ℝ) = α * (N k : ℝ)) :
    Tendsto (fun (k : ℕ) ↦ (N k : ℝ) *
        (-(1 / (N k : ℝ)) * Real.log (expScaledRelDensity (M k) (N k) s) - expRelRateFun α s -
          (1 / (N k : ℝ)) * Real.log ((1 - s) ^ 2 *
            √(2 * π * (1 - α) / (α ^ 3 * (N k : ℝ)))))) atTop (𝓝 0) := by
  refine ((tendsto_subleading_exp_rel_repaired_floor hα hs).comp hN).congr'
    (hM_eq.mono fun k hk ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [show ⌊α * (N k : ℝ)⌋₊ = M k by rw [← hk, Nat.floor_natCast],
    hk, sub_self, zero_div, zero_mul, sub_zero]

/-! ### Erratum 2 disproofs (`eq:subleading-exp*` with `M = \lfloor \alpha N \rfloor`) -/

private lemma floor_half_odd (k : ℕ) : ⌊(1 / 2 : ℝ) * ((2 * k + 1 : ℕ) : ℝ)⌋₊ = k := by
  refine Nat.floor_eq_iff (by positivity) |>.mpr ⟨?_, ?_⟩ <;> push_cast <;> linarith

private lemma tendsto_two_mul_add_one : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩

/-- Erratum 2 concrete witness for `S^*` (`eq:subleading-exp`, `L798–805`): at `α = 1 / 2`,
`M N = ⌊(1 / 2) * N⌋₊`, and `s = 2`, the literal formula fails along odd `N = 2 k + 1`
(the `O(1)` scaled error converges to `-(1 / 2) * (1 + log 2) ≠ 0`). -/
theorem not_subleading_exp_literal_floor_at_half_two :
    ¬ Tendsto (fun (N : ℕ) ↦ (N : ℝ) * (-(1 / (N : ℝ)) *
        Real.log (expMaxMinDensity ⌊(1 / 2 : ℝ) * (N : ℝ)⌋₊ N 2) - expRateFun (1 / 2) 2 -
        (1 / (N : ℝ)) * Real.log (√(2 * π * (1 - 1 / 2 : ℝ) / ((1 / 2 : ℝ) ^ 2 * (N : ℝ))))))
      atTop (𝓝 0) := by
  intro hlit
  have hrep := tendsto_subleading_exp_repaired_floor (α := 1 / 2) (s := 2)
    ⟨by norm_num, by norm_num⟩ (by norm_num)
  have hdiff : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) * (1 + Real.log 2)) atTop (𝓝 0) := by
    have hsub := (hrep.sub hlit).comp tendsto_two_mul_add_one
    rw [sub_zero] at hsub
    refine hsub.congr fun k ↦ ?_
    dsimp only [Function.comp_apply]
    rw [floor_half_odd k, show (1 / 2 : ℝ) * 2 / (1 - 1 / 2) = 2 by norm_num]
    push_cast; field_simp [(by positivity : ((2 * k + 1 : ℕ) : ℝ) ≠ 0)]; ring
  linarith [tendsto_nhds_unique hdiff tendsto_const_nhds, Real.log_pos (by norm_num : (1 : ℝ) < 2)]

/-- Erratum 2 disproof (`eq:subleading-exp`, `L798–805`): the literal `M = \lfloor \alpha N \rfloor`
asymptotic without the `(α N - ⌊α N⌋) / N` correction fails for general `α ∈ (0, 1)` and
`s > 0`. -/
theorem not_subleading_exp_literal_floor :
    ¬ (∀ {α s : ℝ}, α ∈ Set.Ioo (0 : ℝ) 1 → 0 < s →
        Tendsto (fun (N : ℕ) ↦ (N : ℝ) * (-(1 / (N : ℝ)) *
          Real.log (expMaxMinDensity ⌊α * (N : ℝ)⌋₊ N s) - expRateFun α s -
          (1 / (N : ℝ)) * Real.log (√(2 * π * (1 - α) / (α ^ 2 * (N : ℝ))))))
        atTop (𝓝 0)) :=
  fun h ↦ not_subleading_exp_literal_floor_at_half_two (h ⟨by norm_num, by norm_num⟩ (by norm_num))

/-- Erratum 2 concrete witness for `M \widetilde{S}` (`eq:subleading-exp_rel`, `L798, L807–812`):
at `α = 1 / 2`, `M N = ⌊(1 / 2) * N⌋₊`, and `s = 1 / 4`, the literal formula fails along odd
`N = 2 k + 1` (the `O(1)` scaled error converges to `(1 / 2) * log 3 ≠ 0`). -/
theorem not_subleading_exp_rel_literal_floor_at_half_quarter :
    ¬ Tendsto (fun (N : ℕ) ↦ (N : ℝ) * (-(1 / (N : ℝ)) *
        Real.log (expScaledRelDensity ⌊(1 / 2 : ℝ) * (N : ℝ)⌋₊ N (1 / 4)) -
        expRelRateFun (1 / 2) (1 / 4) -
        (1 / (N : ℝ)) * Real.log ((1 - 1 / 4 : ℝ) ^ 2 *
          √(2 * π * (1 - 1 / 2 : ℝ) / ((1 / 2 : ℝ) ^ 3 * (N : ℝ)))))) atTop (𝓝 0) := by
  intro hlit
  have hrep := tendsto_subleading_exp_rel_repaired_floor (α := 1 / 2) (s := 1 / 4)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hdiff : Tendsto (fun k : ℕ ↦ -(1 / 2 : ℝ) * Real.log 3) atTop (𝓝 0) := by
    have hsub := (hrep.sub hlit).comp tendsto_two_mul_add_one
    rw [sub_zero] at hsub
    refine hsub.congr fun k ↦ by
      dsimp only [Function.comp_apply]
      rw [floor_half_odd k,
        show (1 - 1 / 2 : ℝ) * (1 - 1 / 4) / ((1 / 2) * (1 / 4)) = 3 by norm_num]
      push_cast; field_simp [(by positivity : ((2 * k + 1 : ℕ) : ℝ) ≠ 0)]; ring
  linarith [tendsto_nhds_unique hdiff tendsto_const_nhds, Real.log_pos (by norm_num : (1 : ℝ) < 3)]

/-- Erratum 2 disproof (`eq:subleading-exp_rel`, `L798, L807–812`): the literal
`M = \lfloor \alpha N \rfloor` asymptotic for `M \widetilde{S}` without the
`(α N - ⌊α N⌋) / N * log((1 - α)(1 - s) / (α s))` correction fails for general `α, s ∈ (0, 1)`. -/
theorem not_subleading_exp_rel_literal_floor :
    ¬ (∀ {α s : ℝ}, α ∈ Set.Ioo (0 : ℝ) 1 → s ∈ Set.Ioo (0 : ℝ) 1 →
        Tendsto (fun (N : ℕ) ↦ (N : ℝ) * (-(1 / (N : ℝ)) *
          Real.log (expScaledRelDensity ⌊α * (N : ℝ)⌋₊ N s) - expRelRateFun α s -
          (1 / (N : ℝ)) * Real.log ((1 - s) ^ 2 *
            √(2 * π * (1 - α) / (α ^ 3 * (N : ℝ)))))) atTop (𝓝 0)) :=
  fun h ↦ not_subleading_exp_rel_literal_floor_at_half_quarter
    (h ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩)

end Papers.arxiv_2606_04837
