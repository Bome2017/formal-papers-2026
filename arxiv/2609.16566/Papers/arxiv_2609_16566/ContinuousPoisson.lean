module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sichen Wang, Zhipeng Lu, "On Completion
   Times under Memoryless Catastrophe", arXiv:2609.16566, https://arxiv.org/abs/2609.16566.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_16566.PoissonLaws
public import Papers.arxiv_2609_16566.AffineStructure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Poisson Resetting Laplace Transform, Exponential Moments, and Step-by-Step Realization

This module formalizes single-attempt and completion-time Laplace transforms under Poisson
resetting, proves positive exponential moments, real-analyticity at `0`, and the closed-form
Laplace transform (`Theorem 5.1`), derives the unconditional expected completion time
(`Corollary 5.2`) and affine-ratio coefficient matching at `0`, and establishes distributional
equivalence with the step-by-step independent trial/Poisson-catastrophe realization under standard
Lean axioms (`arXiv:2609.16566`, §§5.1–5.2).

## Main declarations

* `Papers.arxiv_2609_16566.contLaplace_poissonSuccLaw`, `integral_id_poissonSuccLaw`,
  `contLaplace_poissonFailLaw` — single-attempt Laplace transforms and successful-attempt mean.
* `Papers.arxiv_2609_16566.exists_pos_exp_moment_poissonCompletionLaw`,
  `contLaplace_poissonCompletionLaw` — positive exponential moments and closed-form Laplace
  transform.
* `Papers.arxiv_2609_16566.integrable_id_poissonCompletionLaw`,
  `integral_id_poissonCompletionLaw`, `contLaplace_poissonCompletionLaw_eq_affineRatio` — expected
  completion time and affine-ratio representation.
* `Papers.arxiv_2609_16566.poissonTrialMeasure`, `poissonFirstSuccessAttempt`,
  `poissonStepCompletionTime`, `hasLaw_poissonStepCompletionTime` — step-by-step realization.

## Source correspondence

* `arXiv:2609.16566`, §5.1, §5.2 Theorem 5.1, Corollary 5.2, `\label{eq:ct-coeff-match}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16566

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Single-Attempt Laplace Transforms and Completion-Time Formula -/

private lemma measure_Iic_zero_eq_zero_iff {μ₀ : Measure ℝ} :
    μ₀ (Iic 0) = 0 ↔ ∀ᵐ x ∂μ₀, 0 < x := by
  rw [ae_iff]; suffices Iic (0 : ℝ) = {x : ℝ | ¬ 0 < x} by rw [this]
  ext x; simp

private lemma measure_Iio_zero_of_measure_Iic_zero {μ₀ : Measure ℝ} (hμ₀ : μ₀ (Iic 0) = 0) :
    μ₀ (Iio 0) = 0 := measure_mono_null Iio_subset_Iic_self hμ₀

/-- Integrability of `b ↦ exp(-λ b)` under `poissonSuccLaw μ₀ r` for all `λ > -r`. -/
theorem integrable_exp_neg_mul_poissonSuccLaw {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r lam : ℝ} (hr : 0 < r) (hlam : -r < lam) :
    Integrable (fun b ↦ Real.exp (-lam * b)) (poissonSuccLaw μ₀ r) := by
  have hp := (poissonSuccessProb_mem_Ioo hμ₀ hr).1
  have hm : Measurable fun x ↦ ENNReal.ofReal (Real.exp (-r * x) / poissonSuccessProb μ₀ r) := by
    fun_prop
  rw [poissonSuccLaw_def, integrable_withDensity_iff hm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have heq : (fun x ↦ Real.exp (-lam * x) *
      (ENNReal.ofReal (Real.exp (-r * x) / poissonSuccessProb μ₀ r)).toReal) =
      fun x ↦ (poissonSuccessProb μ₀ r)⁻¹ * Real.exp (-(lam + r) * x) := by
    ext x
    rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hp.le), div_eq_mul_inv,
      show Real.exp (-lam * x) * (Real.exp (-r * x) * (poissonSuccessProb μ₀ r)⁻¹) =
        (poissonSuccessProb μ₀ r)⁻¹ * (Real.exp (-lam * x) * Real.exp (-r * x)) by ring,
      ← Real.exp_add]
    congr 2; ring
  rw [heq]
  exact (integrable_exp_neg_mul_of_nonneg (measure_Iio_zero_of_measure_Iic_zero hμ₀)
    (by linarith)).const_mul _

/-- Successful-attempt Laplace transform `f̂_B(λ) = f̂₀(λ + r) / p` under Poisson resetting. -/
theorem contLaplace_poissonSuccLaw {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) (lam : ℝ) :
    contLaplace (poissonSuccLaw μ₀ r) lam =
      contLaplace μ₀ (lam + r) / poissonSuccessProb μ₀ r := by
  have hp := (poissonSuccessProb_mem_Ioo hμ₀ hr).1
  have hm : Measurable fun x ↦ ENNReal.ofReal (Real.exp (-r * x) / poissonSuccessProb μ₀ r) := by
    fun_prop
  rw [contLaplace_def, poissonSuccLaw_def,
    integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have heq : (fun x ↦ (ENNReal.ofReal (Real.exp (-r * x) / poissonSuccessProb μ₀ r)).toReal •
      Real.exp (-lam * x)) =
      fun x ↦ Real.exp (-(lam + r) * x) / poissonSuccessProb μ₀ r := by
    ext x
    rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hp.le), smul_eq_mul,
      div_mul_eq_mul_div, ← Real.exp_add]
    congr 2; ring
  rw [heq, integral_div, ← contLaplace_def]

/-- Unconditional integrability of successful attempt duration under `poissonSuccLaw μ₀ r`. -/
theorem integrable_id_poissonSuccLaw {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) :
    Integrable (fun b : ℝ ↦ b) (poissonSuccLaw μ₀ r) := by
  have hp := (poissonSuccessProb_mem_Ioo hμ₀ hr).1
  have hm : Measurable fun x ↦ ENNReal.ofReal (Real.exp (-r * x) / poissonSuccessProb μ₀ r) := by
    fun_prop
  rw [poissonSuccLaw_def, integrable_withDensity_iff hm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have heq : (fun x ↦ x * (ENNReal.ofReal (Real.exp (-r * x) / poissonSuccessProb μ₀ r)).toReal) =
      fun x ↦ (poissonSuccessProb μ₀ r)⁻¹ * (x ^ 1 * Real.exp (-r * x)) := by
    ext x
    rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hp.le), pow_one]; ring
  rw [heq]
  exact (integrable_pow_mul_exp_neg_of_pos
    (measure_Iio_zero_of_measure_Iic_zero hμ₀) hr 1).const_mul _

/-- Expected successful attempt duration `E[B] = -f̂₀'(r) / p` under Poisson resetting. -/
theorem integral_id_poissonSuccLaw {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) :
    ∫ b, b ∂(poissonSuccLaw μ₀ r) =
      -deriv (contLaplace μ₀) r / poissonSuccessProb μ₀ r := by
  have hp := (poissonSuccessProb_mem_Ioo hμ₀ hr).1
  have hm : Measurable fun x ↦ ENNReal.ofReal (Real.exp (-r * x) / poissonSuccessProb μ₀ r) := by
    fun_prop
  rw [poissonSuccLaw_def,
    integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    (hasDerivAt_contLaplace (measure_Iio_zero_of_measure_Iic_zero hμ₀) hr).deriv]
  have heq : (fun x ↦ (ENNReal.ofReal (Real.exp (-r * x) / poissonSuccessProb μ₀ r)).toReal • x) =
      fun x ↦ -(-x * Real.exp (-r * x)) / poissonSuccessProb μ₀ r := by
    ext x; rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hp.le), smul_eq_mul]; ring
  rw [heq, integral_div, integral_neg]

/-- Integrability of `a ↦ exp(-λ a)` under `poissonFailLaw μ₀ r` for all `λ > -r`. -/
theorem integrable_exp_neg_mul_poissonFailLaw {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r lam : ℝ} (hr : 0 < r) (hlam : -r < lam) :
    Integrable (fun a ↦ Real.exp (-lam * a)) (poissonFailLaw μ₀ r) := by
  let _ := isProbabilityMeasure_expMeasure hr
  have hp := poissonSuccessProb_mem_Ioo hμ₀ hr
  have hexp : Integrable (fun τ ↦ Real.exp (-lam * τ)) (expMeasure r) :=
    (TauCeti.Probability.integrable_exp_mul_expMeasure_iff hr).mpr (by linarith)
  have hprod : Integrable (fun z : ℝ × ℝ ↦ Real.exp (-lam * z.2)) (μ₀.prod (expMeasure r)) :=
    hexp.comp_snd μ₀
  have hne : (μ₀.prod (expMeasure r)) {z : ℝ × ℝ | z.2 < z.1} ≠ 0 := by
    rw [prod_exp_failEvent hμ₀ hr]; exact (ENNReal.ofReal_pos.mpr (by linarith [hp.2])).ne'
  rw [poissonFailLaw_def, integrable_map_measure (by fun_prop) measurable_snd.aemeasurable,
    ProbabilityTheory.cond]
  exact hprod.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hne)

/-- Failed-attempt Laplace transform `(1 - p) * f̂_A(λ) = r * (1 - f̂₀(λ + r)) / (λ + r)` for
`λ > -r`. -/
theorem contLaplace_poissonFailLaw {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r lam : ℝ} (hr : 0 < r) (hlam : -r < lam) :
    (1 - poissonSuccessProb μ₀ r) * contLaplace (poissonFailLaw μ₀ r) lam =
      r * (1 - contLaplace μ₀ (lam + r)) / (lam + r) := by
  let _ := isProbabilityMeasure_expMeasure hr
  have hp := poissonSuccessProb_mem_Ioo hμ₀ hr
  have hexp : Integrable (fun τ ↦ Real.exp (-lam * τ)) (expMeasure r) :=
    (TauCeti.Probability.integrable_exp_mul_expMeasure_iff hr).mpr (by linarith)
  let E : Set (ℝ × ℝ) := {z | z.2 < z.1}
  have hE : MeasurableSet E := (isOpen_lt continuous_snd continuous_fst).measurableSet
  have hprod : Integrable (E.indicator fun z : ℝ × ℝ ↦ Real.exp (-lam * z.2))
      (μ₀.prod (expMeasure r)) := (hexp.comp_snd μ₀).indicator hE
  rw [contLaplace_def, poissonFailLaw_def,
    integral_map measurable_snd.aemeasurable (by fun_prop),
    ProbabilityTheory.cond, integral_smul_measure, prod_exp_failEvent hμ₀ hr,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (by linarith [hp.2]), smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ (by linarith [hp.2]), one_mul,
    ← integral_indicator hE, integral_prod _ hprod]
  have hslice : ∀ᵐ x ∂μ₀, ∫ τ, E.indicator (fun z : ℝ × ℝ ↦ Real.exp (-lam * z.2)) (x, τ)
      ∂(expMeasure r) = r * (1 - Real.exp (-(lam + r) * x)) / (lam + r) := by
    filter_upwards [measure_Iic_zero_eq_zero_iff.mp hμ₀] with x hx
    rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr]
    have hind_eq : ∫ τ in Ioi 0, (r * Real.exp (-(r * τ))) •
          E.indicator (fun z : ℝ × ℝ ↦ Real.exp (-lam * z.2)) (x, τ) =
        ∫ τ in Ioc 0 x, r * Real.exp (-(lam + r) * τ) := by
      rw [← integral_indicator measurableSet_Ioi, ← restrict_Ioo_eq_restrict_Ioc,
        ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
      by_cases ht0 : 0 < τ <;> by_cases htx : τ < x
      · simp only [mem_Ioi.mpr ht0, indicator_of_mem, E, mem_ofPred_eq, htx, smul_eq_mul,
          mem_Ioo.mpr ⟨ht0, htx⟩]
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      all_goals simp [E, ht0, htx]
    rw [hind_eq, ← intervalIntegral.integral_of_le hx.le]
    have hσ : 0 < lam + r := by linarith
    have hderiv : ∀ τ ∈ uIcc 0 x,
        HasDerivAt (fun u ↦ r * (1 - Real.exp (-(lam + r) * u)) / (lam + r))
          (r * Real.exp (-(lam + r) * τ)) τ := fun τ _ ↦ by
      have hd : HasDerivAt (fun u ↦ -(lam + r) * u) (-(lam + r)) τ := by
        simpa using (hasDerivAt_id τ).const_mul (-(lam + r))
      convert (((hasDerivAt_const τ (1 : ℝ)).sub hd.exp).const_mul r).div_const (lam + r) using 1
      field_simp [hσ.ne']; ring
    have hint : IntervalIntegrable (fun τ ↦ r * Real.exp (-(lam + r) * τ)) volume 0 x :=
      (by fun_prop : Continuous fun τ ↦ r * Real.exp (-(lam + r) * τ)).intervalIntegrable 0 x
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; simp
  rw [integral_congr_ae hslice]
  have hint_x := integrable_exp_neg_mul_of_nonneg (measure_Iio_zero_of_measure_Iic_zero hμ₀)
    (by linarith : 0 ≤ lam + r)
  have hrew : (fun x ↦ r * (1 - Real.exp (-(lam + r) * x)) / (lam + r)) =
      fun x ↦ (r / (lam + r)) * (1 - Real.exp (-(lam + r) * x)) := by ext x; ring
  rw [hrew, integral_const_mul, integral_sub (integrable_const 1) hint_x]
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, ← contLaplace_def]; ring

private lemma lintegral_exp_poissonCompletionLaw_of_lt {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r lam : ℝ} (hr : 0 < r) (hlam : -r < lam)
    (hsub : (1 - poissonSuccessProb μ₀ r) * contLaplace (poissonFailLaw μ₀ r) lam < 1) :
    ∫⁻ t, ENNReal.ofReal (Real.exp (-lam * t)) ∂(poissonCompletionLaw μ₀ r) =
      ENNReal.ofReal ((lam + r) * contLaplace μ₀ (lam + r) /
        (lam + r * contLaplace μ₀ (lam + r))) := by
  set p := poissonSuccessProb μ₀ r
  have hp := poissonSuccessProb_mem_Ioo hμ₀ hr
  set A_law := poissonFailLaw μ₀ r
  set B_law := poissonSuccLaw μ₀ r
  let _ := isProbabilityMeasure_poissonFailLaw hμ₀ hr
  let _ := isProbabilityMeasure_poissonSuccLaw hμ₀ hr
  let p_u : unitInterval := projIcc 0 1 zero_le_one p
  have hp_coe : (p_u : ℝ) = p := by rw [coe_projIcc, min_eq_right hp.2.le, max_eq_right hp.1.le]
  have hp_ne : p_u ≠ 0 := fun h0 ↦ by
    have := congrArg Subtype.val h0; simp [hp_coe] at this; linarith [hp.1]
  have hm_exp : Measurable fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-lam * x)) := by fun_prop
  have hm_comp : Measurable fun ω : ContCatastropheSpace ↦
      ENNReal.ofReal (Real.exp (-lam * contDecompCompletionTime ω)) :=
    hm_exp.comp measurable_contDecompCompletionTime
  rw [poissonCompletionLaw_def, lintegral_map hm_exp measurable_contDecompCompletionTime,
    poissonDecompMeasure_def, lintegral_prod _ hm_comp.aemeasurable]
  have hA_l : ∫⁻ a, ENNReal.ofReal (Real.exp (-lam * a)) ∂A_law =
      ENNReal.ofReal (contLaplace A_law lam) := by
    rw [contLaplace_def]
    exact (ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_poissonFailLaw hμ₀ hr hlam)
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).symm
  have hB_l : ∫⁻ b, ENNReal.ofReal (Real.exp (-lam * b)) ∂B_law =
      ENNReal.ofReal (contLaplace B_law lam) := by
    rw [contLaplace_def]
    exact (ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_poissonSuccLaw hμ₀ hr hlam)
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).symm
  have hinner : ∀ n : ℕ,
      ∫⁻ y : (ℕ → ℝ) × ℝ, ENNReal.ofReal (Real.exp (-lam * contDecompCompletionTime (n, y)))
        ∂((Measure.infinitePi fun _ : ℕ ↦ A_law).prod B_law) =
      (ENNReal.ofReal (contLaplace A_law lam)) ^ n * ENNReal.ofReal (contLaplace B_law lam) :=
    fun n ↦ by
      have hprod_eq : ∀ y : (ℕ → ℝ) × ℝ,
          ENNReal.ofReal (Real.exp (-lam * contDecompCompletionTime (n, y))) =
            (∏ i ∈ Finset.range n, ENNReal.ofReal (Real.exp (-lam * y.1 i))) *
              ENNReal.ofReal (Real.exp (-lam * y.2)) := fun y ↦ by
        rw [contDecompCompletionTime_apply, mul_add, Real.exp_add,
          ENNReal.ofReal_mul (Real.exp_pos _).le]
        congr 1
        induction n with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, mul_add, Real.exp_add,
            ENNReal.ofReal_mul (Real.exp_pos _).le, Finset.prod_range_succ, ih]
      simp_rw [hprod_eq]
      have hm_p : Measurable fun y : (ℕ → ℝ) × ℝ ↦
          (∏ i ∈ Finset.range n, ENNReal.ofReal (Real.exp (-lam * y.1 i))) *
            ENNReal.ofReal (Real.exp (-lam * y.2)) := by
        refine (Finset.measurable_prod _ fun i _ ↦ ?_).mul (hm_exp.comp measurable_snd)
        exact hm_exp.comp ((measurable_pi_apply i).comp measurable_fst)
      rw [lintegral_prod _ hm_p.aemeasurable]; dsimp only
      simp_rw [lintegral_const_mul _ hm_exp, hB_l]
      rw [lintegral_mul_const _ (by fun_prop)]
      congr 1
      let I := Finset.range n
      have hmap_pi : (Measure.infinitePi fun _ : ℕ ↦ A_law).map I.restrict =
          Measure.pi fun _ : I ↦ A_law :=
        Measure.infinitePi_map_restrict (μ := fun _ : ℕ ↦ A_law)
      have hfn : ∀ a : ℕ → ℝ, (∏ i ∈ I, ENNReal.ofReal (Real.exp (-lam * a i))) =
          (fun u : I → ℝ ↦ ∏ i : I, ENNReal.ofReal (Real.exp (-lam * u i))) (I.restrict a) :=
        fun a ↦ (Finset.prod_coe_sort I fun i ↦ ENNReal.ofReal (Real.exp (-lam * a i))).symm
      have hmap_int := lintegral_map (μ := Measure.infinitePi fun _ : ℕ ↦ A_law)
        (f := fun u : I → ℝ ↦ ∏ i : I, ENNReal.ofReal (Real.exp (-lam * u i)))
        (g := I.restrict) (by fun_prop)
        (Measurable.of_eval fun i : I ↦ measurable_pi_apply i.1)
      rw [lintegral_congr hfn, ← hmap_int, hmap_pi,
        TauCeti.lintegral_fintype_prod_eq_prod _ fun _ ↦ hm_exp,
        Finset.prod_const, Finset.card_univ, Fintype.card_coe,
        show I.card = n from Finset.card_range n, hA_l]
  rw [lintegral_congr hinner, geometricMeasure_eq hp_ne, lintegral_sum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, hp_coe]
  let q : ℝ := (1 - p) * contLaplace A_law lam
  have hq_nn : 0 ≤ q := mul_nonneg (by linarith [hp.2]) (contLaplace_nonneg _ _)
  have hterm : ∀ n : ℕ, ENNReal.ofReal ((1 - p) ^ n * p) *
      ((ENNReal.ofReal (contLaplace A_law lam)) ^ n * ENNReal.ofReal (contLaplace B_law lam)) =
      ENNReal.ofReal (q ^ n * (p * contLaplace B_law lam)) := fun n ↦ by
    rw [← ENNReal.ofReal_pow (contLaplace_nonneg _ _),
      ← ENNReal.ofReal_mul (pow_nonneg (contLaplace_nonneg _ _) n),
      ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg (by linarith [hp.2]) n) hp.1.le)]
    congr 1; simp only [q, mul_pow]; ring
  simp_rw [hterm]
  have hsumm : Summable fun n : ℕ ↦ q ^ n * (p * contLaplace B_law lam) :=
    (summable_geometric_of_lt_one hq_nn hsub).mul_right _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (pow_nonneg hq_nn n)
      (mul_nonneg hp.1.le (contLaplace_nonneg _ _))) hsumm,
    tsum_mul_right, tsum_geometric_of_lt_one hq_nn hsub]
  congr 1
  have hpB : p * contLaplace B_law lam = contLaplace μ₀ (lam + r) := by
    rw [show B_law = poissonSuccLaw μ₀ r from rfl, contLaplace_poissonSuccLaw hμ₀ hr lam,
      mul_div_cancel₀ _ hp.1.ne']
  have hσ : lam + r ≠ 0 := by linarith
  have hq_eq : 1 - q = (lam + r * contLaplace μ₀ (lam + r)) / (lam + r) := by
    simp only [q, show A_law = poissonFailLaw μ₀ r from rfl]
    rw [contLaplace_poissonFailLaw hμ₀ hr hlam]; field_simp [hσ]; ring
  have hden : lam + r * contLaplace μ₀ (lam + r) ≠ 0 := fun h0 ↦ by
    have : 1 - q = 0 := by rw [hq_eq, h0, zero_div]
    linarith
  rw [hpB, hq_eq]; field_simp [hσ, hden]

/-- Positive exponential moment, analyticity at `0`, and Laplace transform formula for
`poissonCompletionLaw μ₀ r` on `(-δ, ∞)` without any base-moment assumption. -/
theorem exists_pos_exp_moment_poissonCompletionLaw {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Ioo 0 r, Integrable (fun t ↦ Real.exp (δ * t)) (poissonCompletionLaw μ₀ r) ∧
      AnalyticAt ℝ (contLaplace (poissonCompletionLaw μ₀ r)) 0 ∧
      ∀ lam > -δ, contLaplace (poissonCompletionLaw μ₀ r) lam =
        (lam + r) * contLaplace μ₀ (lam + r) / (lam + r * contLaplace μ₀ (lam + r)) := by
  let _ := isProbabilityMeasure_poissonCompletionLaw hμ₀ hr
  have hp := poissonSuccessProb_mem_Ioo hμ₀ hr
  let φ : ℝ → ℝ := fun lam ↦ r * (1 - contLaplace μ₀ (lam + r)) / (lam + r)
  have hφ_cont : ContinuousAt φ 0 := by
    have ha := (analyticAt_contLaplace (measure_Iio_zero_of_measure_Iic_zero hμ₀) hr).continuousAt
    have hc : ContinuousAt (fun lam ↦ contLaplace μ₀ (lam + r)) 0 :=
      ContinuousAt.comp (f := fun lam : ℝ ↦ lam + r)
        (by simpa only [zero_add] using ha) (by fun_prop)
    exact (continuousAt_const.mul (continuousAt_const.sub hc)).div
      (continuous_id.add continuous_const).continuousAt (by linarith)
  have hφ0 : φ 0 < 1 := by
    simp only [φ, zero_add, mul_div_cancel_left₀ _ hr.ne', ← poissonSuccessProb_apply]
    linarith [hp.1]
  obtain ⟨ε, _, hball⟩ := Metric.mem_nhds_iff.mp (hφ_cont.eventually (gt_mem_nhds hφ0))
  let δ₀ : ℝ := min (r / 2) (ε / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (by linarith) (by linarith)
  have hδ₀_lt_r : δ₀ < r := (min_le_left _ _).trans_lt (by linarith)
  have hsub_δ₀ : (1 - poissonSuccessProb μ₀ r) * contLaplace (poissonFailLaw μ₀ r) (-δ₀) < 1 := by
    rw [contLaplace_poissonFailLaw hμ₀ hr (by linarith)]
    refine hball ?_
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_neg, abs_of_pos hδ₀_pos]
    exact (min_le_right _ _).trans_lt (by linarith)
  have hsub_all : ∀ lam ≥ -δ₀,
      (1 - poissonSuccessProb μ₀ r) * contLaplace (poissonFailLaw μ₀ r) lam < 1 := fun lam hlam ↦ by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by linarith [hp.2])) hsub_δ₀
    rw [contLaplace_def, contLaplace_def]
    refine integral_mono_ae (integrable_exp_neg_mul_poissonFailLaw hμ₀ hr (by linarith))
      (integrable_exp_neg_mul_poissonFailLaw hμ₀ hr (by linarith)) ?_
    filter_upwards [measure_Iic_zero_eq_zero_iff.mp (poissonFailLaw_Iic_zero μ₀ hr)] with a ha
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hint_all : ∀ lam ≥ -δ₀,
      Integrable (fun t ↦ Real.exp (-lam * t)) (poissonCompletionLaw μ₀ r) ∧
      contLaplace (poissonCompletionLaw μ₀ r) lam =
        (lam + r) * contLaplace μ₀ (lam + r) / (lam + r * contLaplace μ₀ (lam + r)) :=
    fun lam hlam ↦ by
      have hl := lintegral_exp_poissonCompletionLaw_of_lt hμ₀ hr (by linarith) (hsub_all lam hlam)
      have hint : Integrable (fun t ↦ Real.exp (-lam * t)) (poissonCompletionLaw μ₀ r) := by
        refine ⟨by fun_prop, ?_⟩
        have hn : ∫⁻ t, ‖Real.exp (-lam * t)‖ₑ ∂(poissonCompletionLaw μ₀ r) =
            ∫⁻ t, ENNReal.ofReal (Real.exp (-lam * t)) ∂(poissonCompletionLaw μ₀ r) :=
          lintegral_congr fun t ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (Real.exp_pos _).le]
        rw [hasFiniteIntegral_def, hn, hl]; exact ENNReal.ofReal_lt_top
      have hof : ENNReal.ofReal (contLaplace (poissonCompletionLaw μ₀ r) lam) =
          ENNReal.ofReal ((lam + r) * contLaplace μ₀ (lam + r) /
            (lam + r * contLaplace μ₀ (lam + r))) := by
        rw [contLaplace_def, ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun _ ↦ (Real.exp_pos _).le), hl]
      have hpos_lhs : 0 < contLaplace (poissonCompletionLaw μ₀ r) lam := by
        rw [contLaplace_eq_mgf]; exact mgf_pos (by simpa only [mul_neg, neg_mul] using hint)
      have hpos_rhs := ENNReal.ofReal_pos.mp (hof ▸ ENNReal.ofReal_pos.mpr hpos_lhs)
      exact ⟨hint, (ENNReal.ofReal_eq_ofReal_iff hpos_lhs.le hpos_rhs.le).mp hof⟩
  refine ⟨δ₀, ⟨hδ₀_pos, hδ₀_lt_r⟩, by simpa using (hint_all (-δ₀) le_rfl).1, ?_,
    fun lam hlam ↦ (hint_all lam hlam.le).2⟩
  rw [funext (contLaplace_eq_mgf (poissonCompletionLaw μ₀ r))]
  have hsub_int : Ici (-δ₀) ⊆ integrableExpSet (fun t : ℝ ↦ -t) (poissonCompletionLaw μ₀ r) :=
    fun lam hlam ↦ by
      change Integrable (fun t ↦ Real.exp (lam * -t)) (poissonCompletionLaw μ₀ r)
      simpa only [mul_neg, neg_mul] using (hint_all lam hlam).1
  exact analyticOnNhd_mgf 0 (interior_mono hsub_int (by simp [hδ₀_pos]))

/-- Closed-form Laplace transform of `poissonCompletionLaw μ₀ r` on `[0, ∞)`. -/
theorem contLaplace_poissonCompletionLaw {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r lam : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam) :
    contLaplace (poissonCompletionLaw μ₀ r) lam =
      (lam + r) * contLaplace μ₀ (lam + r) / (lam + r * contLaplace μ₀ (lam + r)) := by
  obtain ⟨δ, hδ, _, _, hlap⟩ := exists_pos_exp_moment_poissonCompletionLaw hμ₀ hr
  exact hlap lam (by linarith [hδ.1])

/-- Unconditional integrability of completion time `T` under `poissonCompletionLaw μ₀ r`. -/
theorem integrable_id_poissonCompletionLaw {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) :
    Integrable (fun t : ℝ ↦ t) (poissonCompletionLaw μ₀ r) := by
  rw [← contGenCompletionLaw_poissonHazard hμ₀ hr]
  exact (integrable_id_contGenCompletionLaw_iff (isContHazardMech_poissonHazard hr) hμ₀).mpr
    (integrable_contCumSurvival_poissonHazard hμ₀ hr)

/-- Expected completion time `E[T] = (1 - p) / (r * p)` under Poisson resetting, depending on `μ₀`
solely through `p = f̂₀(r)` without any base-moment assumption. -/
theorem integral_id_poissonCompletionLaw {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) :
    ∫ t, t ∂(poissonCompletionLaw μ₀ r) =
      (1 - poissonSuccessProb μ₀ r) / (r * poissonSuccessProb μ₀ r) := by
  rw [← contGenCompletionLaw_poissonHazard hμ₀ hr,
    integral_id_contGenCompletionLaw (isContHazardMech_poissonHazard hr) hμ₀
      (integrable_contCumSurvival_poissonHazard hμ₀ hr),
    contGenAttemptMean_poissonHazard hμ₀ hr, contGenSuccessProb_poissonHazard hμ₀, div_div]

/-- Affine-ratio representation of `contLaplace (poissonCompletionLaw μ₀ r)` and normalization
coefficient matching `α_N(0) = α_D(0) = r`, `β_N(0) = β_D(0) = 0` at `λ = 0`. -/
theorem contLaplace_poissonCompletionLaw_eq_affineRatio {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) :
    (∀ lam ≥ 0, contLaplace (poissonCompletionLaw μ₀ r) lam =
      affineRatio (fun lam ↦ lam + r) (fun _ ↦ 0) (fun _ ↦ r) id (contLaplace μ₀) r 1 0 lam) ∧
    ((fun lam : ℝ ↦ lam + r) 0 = r ∧ (fun _ : ℝ ↦ r) 0 = r ∧
      (fun _ : ℝ ↦ (0 : ℝ)) 0 = 0 ∧ (id : ℝ → ℝ) 0 = 0) := by
  refine ⟨fun lam hlam ↦ ?_, ⟨by ring, rfl, rfl, rfl⟩⟩
  rw [contLaplace_poissonCompletionLaw hμ₀ hr hlam, affineRatio_apply]
  have hshift : r + 1 * (lam - 0) = lam + r := by ring
  rw [hshift]; simp only [id_eq, add_zero]; ring

/-! ### 2. Step-by-Step Trial/Poisson-Catastrophe Realization and Law Equivalence -/

/-- Canonical infinite-product measure on `ℕ → ℝ × ℝ` for independent step-by-step trials
`(T_{0,k}, τ_k)_{k ≥ 0}` with `T_{0,k} ~ μ₀` and `τ_k ~ expMeasure r`. -/
def poissonTrialMeasure (μ₀ : Measure ℝ) (r : ℝ) : Measure (ℕ → ℝ × ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ μ₀.prod (expMeasure r)

/-- Unapplied defining equation for `poissonTrialMeasure`. -/
theorem poissonTrialMeasure_def :
    poissonTrialMeasure = fun (μ₀ : Measure ℝ) (r : ℝ) ↦
      Measure.infinitePi fun _ : ℕ ↦ μ₀.prod (expMeasure r) := by rfl

/-- Index `sInf {k | T_{0,k} < τ_k}` of the first successful attempt in the continuous-time
step-by-step realization. -/
def poissonFirstSuccessAttempt (ω : ℕ → ℝ × ℝ) : ℕ := sInf {k : ℕ | (ω k).1 < (ω k).2}

/-- Unapplied defining equation for `poissonFirstSuccessAttempt`. -/
theorem poissonFirstSuccessAttempt_def :
    poissonFirstSuccessAttempt = fun ω : ℕ → ℝ × ℝ ↦ sInf {k : ℕ | (ω k).1 < (ω k).2} := by rfl

@[simp] theorem poissonFirstSuccessAttempt_apply (ω : ℕ → ℝ × ℝ) :
    poissonFirstSuccessAttempt ω = sInf {k : ℕ | (ω k).1 < (ω k).2} := by rfl

/-- Step-by-step continuous completion time
`∑ k < poissonFirstSuccessAttempt ω, τ_k + T_{0, poissonFirstSuccessAttempt ω}`. -/
def poissonStepCompletionTime (ω : ℕ → ℝ × ℝ) : ℝ :=
  (∑ k ∈ Finset.range (poissonFirstSuccessAttempt ω), (ω k).2) +
    (ω (poissonFirstSuccessAttempt ω)).1

/-- Unapplied defining equation for `poissonStepCompletionTime`. -/
theorem poissonStepCompletionTime_def :
    poissonStepCompletionTime = fun ω : ℕ → ℝ × ℝ ↦
      (∑ k ∈ Finset.range (poissonFirstSuccessAttempt ω), (ω k).2) +
        (ω (poissonFirstSuccessAttempt ω)).1 := by rfl

@[simp] theorem poissonStepCompletionTime_apply (ω : ℕ → ℝ × ℝ) :
    poissonStepCompletionTime ω =
      (∑ k ∈ Finset.range (poissonFirstSuccessAttempt ω), (ω k).2) +
        (ω (poissonFirstSuccessAttempt ω)).1 := by rfl

private def poissonSuccAttemptEvent (n : ℕ) : Set (ℕ → ℝ × ℝ) :=
  (⋂ k ∈ Finset.range n, {ω : ℕ → ℝ × ℝ | (ω k).2 ≤ (ω k).1}) ∩
    {ω : ℕ → ℝ × ℝ | (ω n).1 < (ω n).2}

private lemma measurableSet_poissonSuccAttemptEvent (n : ℕ) :
    MeasurableSet (poissonSuccAttemptEvent n) := by
  refine (MeasurableSet.biInter (Finset.range n).countable_toSet fun k _ ↦ ?_).inter ?_
  · exact measurableSet_le (measurable_snd.comp (measurable_pi_apply k))
      (measurable_fst.comp (measurable_pi_apply k))
  · exact isOpen_lt (continuous_fst.comp (continuous_apply n))
      (continuous_snd.comp (continuous_apply n)) |>.measurableSet

private lemma poissonFirstSuccessAttempt_eq_of_mem {ω : ℕ → ℝ × ℝ} {n : ℕ}
    (hω : ω ∈ poissonSuccAttemptEvent n) : poissonFirstSuccessAttempt ω = n := by
  rw [poissonFirstSuccessAttempt_apply]
  refine le_antisymm (Nat.sInf_le hω.2) (le_csInf ⟨n, hω.2⟩ fun m hm ↦ ?_)
  by_contra hlt
  have hle : (ω m).2 ≤ (ω m).1 :=
    Set.mem_iInter₂.mp hω.1 m (Finset.mem_range.mpr (Nat.lt_of_not_ge hlt))
  exact not_lt_of_ge hle hm

private lemma mem_poissonSuccAttemptEvent_of_exists {ω : ℕ → ℝ × ℝ}
    (hex : ∃ k : ℕ, (ω k).1 < (ω k).2) :
    ω ∈ poissonSuccAttemptEvent (poissonFirstSuccessAttempt ω) := by
  have hmem : (ω (poissonFirstSuccessAttempt ω)).1 < (ω (poissonFirstSuccessAttempt ω)).2 :=
    Nat.sInf_mem (s := {k : ℕ | (ω k).1 < (ω k).2}) hex
  refine ⟨Set.mem_iInter₂.mpr fun k hk ↦ ?_, hmem⟩
  by_contra hnot
  have hmem_k : k ∈ {m : ℕ | (ω m).1 < (ω m).2} := show (ω k).1 < (ω k).2 from lt_of_not_ge hnot
  exact (Finset.mem_range.mp hk).not_ge (Nat.sInf_le hmem_k)

/-- Measurability of `poissonStepCompletionTime` on `ℕ → ℝ × ℝ`. -/
theorem measurable_poissonStepCompletionTime : Measurable poissonStepCompletionTime := by
  have hmeas_idx : Measurable poissonFirstSuccessAttempt := by
    refine measurable_to_countable' fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn
      have h0 : poissonFirstSuccessAttempt ⁻¹' {0} =
          poissonSuccAttemptEvent 0 ∪ (⋂ k : ℕ, {ω : ℕ → ℝ × ℝ | (ω k).2 ≤ (ω k).1}) := by
        ext ω; simp only [mem_preimage, mem_singleton_iff, mem_union, mem_iInter, mem_ofPred_eq]
        constructor
        · intro h
          by_cases hex : ∃ k : ℕ, (ω k).1 < (ω k).2
          · left; rw [← h]; exact mem_poissonSuccAttemptEvent_of_exists hex
          · right; push Not at hex; exact hex
        · rintro (h | hall)
          · exact poissonFirstSuccessAttempt_eq_of_mem h
          · have hempty : {k : ℕ | (ω k).1 < (ω k).2} = ∅ :=
              Set.eq_empty_iff_forall_notMem.mpr fun k hk ↦ not_lt_of_ge (hall k) hk
            simp [poissonFirstSuccessAttempt_apply, hempty]
      rw [h0]
      exact (measurableSet_poissonSuccAttemptEvent 0).union (MeasurableSet.iInter fun k ↦
        measurableSet_le (measurable_snd.comp (measurable_pi_apply k))
          (measurable_fst.comp (measurable_pi_apply k)))
    · have hn_eq : poissonFirstSuccessAttempt ⁻¹' {n} = poissonSuccAttemptEvent n := by
        ext ω; simp only [mem_preimage, mem_singleton_iff]
        refine ⟨fun h ↦ ?_, poissonFirstSuccessAttempt_eq_of_mem⟩
        have hex : ∃ k : ℕ, (ω k).1 < (ω k).2 := by
          by_contra hno; push Not at hno
          have hempty : {k : ℕ | (ω k).1 < (ω k).2} = ∅ :=
            Set.eq_empty_iff_forall_notMem.mpr fun k hk ↦ not_lt_of_ge (hno k) hk
          simp [poissonFirstSuccessAttempt_apply, hempty] at h; exact hn h.symm
        rw [← h]; exact mem_poissonSuccAttemptEvent_of_exists hex
      rw [hn_eq]; exact measurableSet_poissonSuccAttemptEvent n
  intro s hs
  have hpre : poissonStepCompletionTime ⁻¹' s =
      ⋃ n : ℕ, (poissonFirstSuccessAttempt ⁻¹' {n}) ∩
        ((fun ω : ℕ → ℝ × ℝ ↦ (∑ k ∈ Finset.range n, (ω k).2) + (ω n).1) ⁻¹' s) := by
    ext ω; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff,
      poissonStepCompletionTime_apply]
    exact ⟨fun h ↦ ⟨poissonFirstSuccessAttempt ω, rfl, h⟩, fun ⟨n, hn, hs⟩ ↦ hn ▸ hs⟩
  rw [hpre]
  refine MeasurableSet.iUnion fun n ↦ (hmeas_idx (measurableSet_singleton n)).inter ?_
  exact ((Finset.measurable_sum _ fun k _ ↦
    measurable_snd.comp (measurable_pi_apply k)).add
      (measurable_fst.comp (measurable_pi_apply n))) hs

private lemma prod_exp_eq_zero {μ₀ : Measure ℝ} {r : ℝ} (hr : 0 < r) :
    (μ₀.prod (expMeasure r)) {z : ℝ × ℝ | z.2 = z.1} = 0 := by
  let _ := isProbabilityMeasure_expMeasure hr
  rw [Measure.prod_apply (measurableSet_eq_fun measurable_snd measurable_fst)]
  have h0 : ∀ x : ℝ, expMeasure r (Prod.mk x ⁻¹' {z : ℝ × ℝ | z.2 = z.1}) = 0 :=
    fun x ↦ measure_singleton x
  simp_rw [h0]; simp

private lemma prod_exp_leEvent {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) :
    (μ₀.prod (expMeasure r)) {z : ℝ × ℝ | z.2 ≤ z.1} =
      ENNReal.ofReal (1 - poissonSuccessProb μ₀ r) := by
  let _ := isProbabilityMeasure_expMeasure hr
  have hsplit : {z : ℝ × ℝ | z.2 ≤ z.1} = {z | z.2 < z.1} ∪ {z | z.2 = z.1} := by
    ext z; simp [le_iff_lt_or_eq]
  have hdisj : Disjoint {z : ℝ × ℝ | z.2 < z.1} {z | z.2 = z.1} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.ne h2
  rw [hsplit, measure_union hdisj (measurableSet_eq_fun measurable_snd measurable_fst),
    prod_exp_eq_zero hr, add_zero, prod_exp_failEvent hμ₀ hr]

/-- Under `poissonTrialMeasure μ₀ r`, the step-by-step completion time has exact law
`poissonCompletionLaw μ₀ r`. -/
theorem hasLaw_poissonStepCompletionTime {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) :
    HasLaw poissonStepCompletionTime (poissonCompletionLaw μ₀ r) (poissonTrialMeasure μ₀ r) := by
  let _ := isProbabilityMeasure_expMeasure hr
  let ν₀ := μ₀.prod (expMeasure r)
  let P := poissonTrialMeasure μ₀ r
  let _ : IsProbabilityMeasure ν₀ := inferInstance
  let _ : IsProbabilityMeasure P := by dsimp [P]; rw [poissonTrialMeasure]; infer_instance
  let _ := isProbabilityMeasure_poissonCompletionLaw hμ₀ hr
  let _ : IsProbabilityMeasure (P.map poissonStepCompletionTime) :=
    (Measure.isProbabilityMeasure_map_iff measurable_poissonStepCompletionTime.aemeasurable).mpr
      inferInstance
  have hp := poissonSuccessProb_mem_Ioo hμ₀ hr
  refine ⟨measurable_poissonStepCompletionTime.aemeasurable, ?_⟩
  have hae_step_pos : ∀ᵐ ω ∂P, 0 < poissonStepCompletionTime ω := by
    have hall : ∀ k : ℕ, ∀ᵐ ω ∂P, 0 < (ω k).1 ∧ 0 < (ω k).2 := fun k ↦ by
      have hm_k : P.map (fun ω : ℕ → ℝ × ℝ ↦ ω k) = ν₀ := Measure.infinitePi_map_eval _ k
      have hm_pos : MeasurableSet {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2} :=
        ((isOpen_lt continuous_const continuous_fst).inter
          (isOpen_lt continuous_const continuous_snd)).measurableSet
      refine (ae_map_iff (p := fun z : ℝ × ℝ ↦ 0 < z.1 ∧ 0 < z.2)
        (show Measurable fun ω : ℕ → ℝ × ℝ ↦ ω k from measurable_pi_apply k).aemeasurable
        hm_pos).mp ?_
      rw [hm_k]
      exact (Measure.quasiMeasurePreserving_fst.ae (measure_Iic_zero_eq_zero_iff.mp hμ₀)).and
        (Measure.quasiMeasurePreserving_snd.ae (TauCeti.Probability.ae_pos_expMeasure r))
    filter_upwards [ae_all_iff.mpr hall] with ω hω
    rw [poissonStepCompletionTime_apply]
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range (poissonFirstSuccessAttempt ω)) ↦
      (hω k).2.le, (hω (poissonFirstSuccessAttempt ω)).1]
  have hmap_Iio : (P.map poissonStepCompletionTime) (Iio 0) = 0 :=
    measure_Iio_zero_of_measure_Iic_zero (measure_Iic_zero_eq_zero_iff.mpr
      ((ae_map_iff measurable_poissonStepCompletionTime.aemeasurable measurableSet_Ioi).mpr
        hae_step_pos))
  refine ext_of_contLaplace_eq_on_Ici hmap_Iio
    (measure_Iio_zero_of_measure_Iic_zero (poissonCompletionLaw_Iic_zero hμ₀ hr)) fun lam hlam ↦ ?_
  rw [contLaplace_def, integral_map measurable_poissonStepCompletionTime.aemeasurable (by fun_prop),
    contLaplace_poissonCompletionLaw hμ₀ hr hlam]
  have hfail_zero : P (⋂ k : ℕ, {ω : ℕ → ℝ × ℝ | (ω k).2 ≤ (ω k).1}) = 0 := by
    have hM : MeasurableSet {x : ℝ × ℝ | x.2 ≤ x.1} :=
      measurableSet_le measurable_snd measurable_fst
    have hle_N : ∀ n : ℕ, P (⋂ k : ℕ, {ω : ℕ → ℝ × ℝ | (ω k).2 ≤ (ω k).1}) ≤
        ENNReal.ofReal ((1 - poissonSuccessProb μ₀ r) ^ n) := fun n ↦ by
      refine (measure_mono (t := ⋂ k ∈ Finset.range n,
        (fun ω : ℕ → ℝ × ℝ ↦ ω k) ⁻¹' {x : ℝ × ℝ | x.2 ≤ x.1})
        fun ω hω ↦ Set.mem_iInter₂.mpr fun k _ ↦ Set.mem_iInter.mp hω k).trans ?_
      have hi := iIndepFun_iff_measure_inter_preimage_eq_mul.mp
        (TauCeti.Probability.iIndepFun_eval_infinitePi fun _ : ℕ ↦ ν₀) (Finset.range n)
        (sets := fun _ ↦ {x : ℝ × ℝ | x.2 ≤ x.1}) fun _ _ ↦ hM
      change (Measure.infinitePi fun _ : ℕ ↦ ν₀) _ ≤ _; rw [hi]
      have h1 : ∀ k : ℕ, (Measure.infinitePi fun _ : ℕ ↦ ν₀)
          ((fun ω : ℕ → ℝ × ℝ ↦ ω k) ⁻¹' {x : ℝ × ℝ | x.2 ≤ x.1}) =
          ENNReal.ofReal (1 - poissonSuccessProb μ₀ r) := fun k ↦ by
        rw [← Measure.map_apply (measurable_pi_apply k) hM, Measure.infinitePi_map_eval,
          prod_exp_leEvent hμ₀ hr]
      simp_rw [h1, Finset.prod_const, Finset.card_range,
        ← ENNReal.ofReal_pow (sub_nonneg.mpr hp.2.le)]; exact le_rfl
    exact nonpos_iff_eq_zero.mp (le_of_tendsto_of_tendsto tendsto_const_nhds
      ((ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one
        (sub_nonneg.mpr hp.2.le) (by linarith [hp.1]))).trans (by simp))
      (Eventually.of_forall hle_N))
  have hae_union : (⋃ n : ℕ, poissonSuccAttemptEvent n) =ᵐ[P] Set.univ := by
    have hcompl : (⋃ n : ℕ, poissonSuccAttemptEvent n)ᶜ =
        ⋂ k : ℕ, {ω : ℕ → ℝ × ℝ | (ω k).2 ≤ (ω k).1} := by
      ext ω; simp only [mem_compl_iff, mem_iUnion, mem_iInter, mem_ofPred_eq]
      exact ⟨fun hno k ↦ by_contra fun hlt ↦ hno ⟨poissonFirstSuccessAttempt ω,
          mem_poissonSuccAttemptEvent_of_exists ⟨k, lt_of_not_ge hlt⟩⟩,
        fun hall ⟨n, hn⟩ ↦ not_lt_of_ge (hall n) hn.2⟩
    rw [MeasureTheory.ae_eq_set]; refine ⟨by simp, ?_⟩
    rw [Set.sdiff_eq, Set.univ_inter, hcompl, hfail_zero]
  have hdisj : Pairwise fun i j ↦ Disjoint (poissonSuccAttemptEvent i)
      (poissonSuccAttemptEvent j) := fun i j hij ↦
    Set.disjoint_left.mpr fun _ hi hj ↦
      hij ((poissonFirstSuccessAttempt_eq_of_mem hi).symm.trans
        (poissonFirstSuccessAttempt_eq_of_mem hj))
  have hint_step : Integrable (fun ω ↦ Real.exp (-lam * poissonStepCompletionTime ω)) P := by
    refine Integrable.of_bound
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp
        measurable_poissonStepCompletionTime).aestronglyMeasurable) 1 ?_
    filter_upwards [hae_step_pos] with ω hω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]; nlinarith
  have hhasSum := hasSum_integral_iUnion measurableSet_poissonSuccAttemptEvent hdisj
    hint_step.integrableOn
  rw [setIntegral_congr_set hae_union, Measure.restrict_univ] at hhasSum
  let q_lam : ℝ := r * (1 - contLaplace μ₀ (lam + r)) / (lam + r)
  have hfail_one : ∫ z : ℝ × ℝ,
      ({y : ℝ × ℝ | y.2 ≤ y.1}).indicator (fun y ↦ Real.exp (-lam * y.2)) z ∂ν₀ = q_lam := by
    have hae_eq : ({y : ℝ × ℝ | y.2 ≤ y.1}).indicator (fun y : ℝ × ℝ ↦ Real.exp (-lam * y.2)) =ᵐ[ν₀]
        ({y : ℝ × ℝ | y.2 < y.1}).indicator (fun y : ℝ × ℝ ↦ Real.exp (-lam * y.2)) := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun z hz ↦ ?_) (prod_exp_eq_zero hr)
      by_cases hlt : z.2 < z.1
      · exfalso; exact hz (by simp [hlt, hlt.le])
      · by_cases hle : z.2 ≤ z.1
        · exact le_antisymm hle (not_lt.mp hlt)
        · exfalso; exact hz (by simp [hlt, hle])
    rw [integral_congr_ae hae_eq,
      integral_indicator (isOpen_lt continuous_snd continuous_fst).measurableSet]
    have hlap_A := contLaplace_poissonFailLaw hμ₀ hr (by linarith : -r < lam)
    rw [contLaplace_def, poissonFailLaw_def, integral_map measurable_snd.aemeasurable (by fun_prop),
      ProbabilityTheory.cond, integral_smul_measure, prod_exp_failEvent hμ₀ hr, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (by linarith [hp.2]), smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (by linarith [hp.2]), one_mul] at hlap_A
    exact hlap_A
  have hsucc_one : ∫ z : ℝ × ℝ,
      ({y : ℝ × ℝ | y.1 < y.2}).indicator (fun y ↦ Real.exp (-lam * y.1)) z ∂ν₀ =
      contLaplace μ₀ (lam + r) := by
    have hS_meas : MeasurableSet {y : ℝ × ℝ | y.1 < y.2} :=
      (isOpen_lt continuous_fst continuous_snd).measurableSet
    rw [integral_prod _ (((integrable_exp_neg_mul_of_nonneg
      (measure_Iio_zero_of_measure_Iic_zero hμ₀) hlam).comp_fst (expMeasure r)).indicator hS_meas)]
    have hslice : ∀ᵐ x ∂μ₀, ∫ τ, ({y : ℝ × ℝ | y.1 < y.2}).indicator
        (fun y : ℝ × ℝ ↦ Real.exp (-lam * y.1)) (x, τ) ∂(expMeasure r) =
        Real.exp (-(lam + r) * x) := by
      filter_upwards [measure_Iic_zero_eq_zero_iff.mp hμ₀] with x hx
      have heq_τ : (fun τ ↦ ({y : ℝ × ℝ | y.1 < y.2}).indicator
          (fun y : ℝ × ℝ ↦ Real.exp (-lam * y.1)) (x, τ)) =
          (Ioi x).indicator (fun _ ↦ Real.exp (-lam * x)) := by
        ext τ; by_cases hxt : x < τ <;> simp [hxt]
      rw [heq_τ, integral_indicator measurableSet_Ioi, setIntegral_const,
        TauCeti.Probability.measureReal_Ioi_expMeasure hr]
      simp only [hx.le, ↓reduceIte, smul_eq_mul, ← Real.exp_add]; congr 1; ring
    rw [integral_congr_ae hslice, ← contLaplace_def]
  have hterm : ∀ n : ℕ, (∫ ω in poissonSuccAttemptEvent n,
      Real.exp (-lam * poissonStepCompletionTime ω) ∂P) =
      q_lam ^ n * contLaplace μ₀ (lam + r) := fun n ↦ by
    let S := Finset.range (n + 1)
    let φ : S → (ℝ × ℝ) → ℝ := fun i x ↦
      if (i : ℕ) < n then ({y : ℝ × ℝ | y.2 ≤ y.1}).indicator (fun y ↦ Real.exp (-lam * y.2)) x
      else ({y : ℝ × ℝ | y.1 < y.2}).indicator (fun y ↦ Real.exp (-lam * y.1)) x
    have hpt : (poissonSuccAttemptEvent n).indicator
        (fun ω ↦ Real.exp (-lam * poissonStepCompletionTime ω)) =
        fun ω : ℕ → ℝ × ℝ ↦ ∏ i : S, φ i (S.restrict ω i) := by
      ext ω
      by_cases hω : ω ∈ poissonSuccAttemptEvent n
      · have hsplit : (∏ i : S, φ i (S.restrict ω i)) =
            ∏ k ∈ Finset.range (n + 1),
              (if k < n then ({y : ℝ × ℝ | y.2 ≤ y.1}).indicator (fun y ↦ Real.exp (-lam * y.2))
                (ω k)
              else ({y : ℝ × ℝ | y.1 < y.2}).indicator (fun y ↦ Real.exp (-lam * y.1)) (ω k)) :=
          Finset.prod_coe_sort S fun k ↦
            if k < n then ({y : ℝ × ℝ | y.2 ≤ y.1}).indicator (fun y ↦ Real.exp (-lam * y.2)) (ω k)
            else ({y : ℝ × ℝ | y.1 < y.2}).indicator (fun y ↦ Real.exp (-lam * y.1)) (ω k)
        rw [indicator_of_mem hω, poissonStepCompletionTime_apply,
          poissonFirstSuccessAttempt_eq_of_mem hω, mul_add, Real.exp_add, Finset.mul_sum,
          Real.exp_sum, hsplit, Finset.prod_range_succ,
          ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl n),
          indicator_of_mem (show ω n ∈ {y : ℝ × ℝ | y.1 < y.2} from hω.2)]
        congr 1; refine Finset.prod_congr rfl fun k hk ↦ ?_
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hk) h,
          indicator_of_mem (show ω k ∈ {y : ℝ × ℝ | y.2 ≤ y.1} from Set.mem_iInter₂.mp hω.1 k hk)]
      · rw [indicator_of_notMem hω]; symm; rw [Finset.prod_eq_zero_iff]
        by_cases hsucc : (ω n).1 < (ω n).2
        · have hnot_all : ¬ ∀ k ∈ Finset.range n, (ω k).2 ≤ (ω k).1 := fun hall ↦
            hω ⟨Set.mem_iInter₂.mpr hall, hsucc⟩
          push Not at hnot_all; obtain ⟨k, hk, hlt_k⟩ := hnot_all
          refine ⟨⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk))⟩,
            Finset.mem_univ _, ?_⟩
          dsimp [φ, Finset.restrict_def]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hk) h,
            indicator_of_notMem (not_le_of_gt hlt_k)]
        · refine ⟨⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n)⟩, Finset.mem_univ _, ?_⟩
          dsimp [φ, Finset.restrict_def]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl n), indicator_of_notMem hsucc]
    rw [← integral_indicator (measurableSet_poissonSuccAttemptEvent n), hpt]
    have hmap : P.map (S.restrict : (ℕ → ℝ × ℝ) → S → ℝ × ℝ) = Measure.pi fun _ : S ↦ ν₀ :=
      Measure.infinitePi_map_restrict (μ := fun _ : ℕ ↦ ν₀)
    have hmeas_res : Measurable (S.restrict : (ℕ → ℝ × ℝ) → S → ℝ × ℝ) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply i.1
    have hφ_int : ∀ i : S, Integrable (φ i) ν₀ := fun i ↦ by
      dsimp only [φ]; split_ifs
      · exact (((TauCeti.Probability.integrable_exp_mul_expMeasure_iff hr).mpr
          (by linarith : -lam < r)).comp_snd μ₀).indicator
          (measurableSet_le measurable_snd measurable_fst)
      · exact ((integrable_exp_neg_mul_of_nonneg (measure_Iio_zero_of_measure_Iic_zero hμ₀)
          hlam).comp_fst (expMeasure r)).indicator
          (isOpen_lt continuous_fst continuous_snd).measurableSet
    have hasm : AEStronglyMeasurable (fun z : S → ℝ × ℝ ↦ ∏ i : S, φ i (z i))
        (P.map (S.restrict : (ℕ → ℝ × ℝ) → S → ℝ × ℝ)) := by
      rw [hmap]; exact (Integrable.fintype_prod (f := φ) hφ_int).aestronglyMeasurable
    have hprod_eval : (∏ i : S, ∫ x : ℝ × ℝ, φ i x ∂ν₀) =
        ∏ k ∈ Finset.range (n + 1), (if k < n then q_lam else contLaplace μ₀ (lam + r)) := by
      rw [Finset.prod_coe_sort S fun k ↦ ∫ x : ℝ × ℝ,
        (if k < n then ({y : ℝ × ℝ | y.2 ≤ y.1}).indicator (fun y ↦ Real.exp (-lam * y.2)) x
        else ({y : ℝ × ℝ | y.1 < y.2}).indicator (fun y ↦ Real.exp (-lam * y.1)) x) ∂ν₀]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      split_ifs <;> [exact hfail_one; exact hsucc_one]
    rw [show (∫ ω, (∏ i : S, φ i (S.restrict ω i)) ∂P) =
        ∫ z : S → ℝ × ℝ, ∏ i : S, φ i (z i) ∂(Measure.pi fun _ : S ↦ ν₀) by
          rw [← hmap, integral_map hmeas_res.aemeasurable hasm],
      integral_fintype_prod_eq_prod φ, hprod_eval, Finset.prod_range_succ,
      ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl n)]
    congr 1
    rw [Finset.prod_congr rfl fun k hk ↦
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hk) h,
      Finset.prod_const, Finset.card_range]
  have hσ_pos : 0 < lam + r := by linarith
  have hlap_σ := contLaplace_mem_Ioo hμ₀ hσ_pos
  have hq_nn : 0 ≤ q_lam := div_nonneg (mul_nonneg hr.le (by linarith [hlap_σ.2])) hσ_pos.le
  have hq_abs : |q_lam| < 1 :=
    abs_lt.mpr ⟨by linarith, (div_lt_one hσ_pos).mpr (by nlinarith [hlap_σ.1])⟩
  rw [(hhasSum.congr_fun fun n ↦ (hterm n).symm).unique
    ((hasSum_geometric_of_abs_lt_one hq_abs).mul_right (contLaplace μ₀ (lam + r)))]
  have h1q : 1 - q_lam = (lam + r * contLaplace μ₀ (lam + r)) / (lam + r) := by
    dsimp [q_lam]; field_simp [hσ_pos.ne']; ring
  have hden_pos : 0 < lam + r * contLaplace μ₀ (lam + r) := by nlinarith [hlap_σ.1]
  rw [h1q]; field_simp [hσ_pos.ne', hden_pos.ne']

end Papers.arxiv_2609_16566
