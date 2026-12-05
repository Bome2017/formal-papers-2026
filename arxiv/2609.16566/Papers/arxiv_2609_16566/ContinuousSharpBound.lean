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

public import Papers.arxiv_2609_16566.ContinuousApprox
public import PaperLib.Probability.Distributions.ExponentialPerturbation
public import PaperLib.Probability.Renewal.GeometricConvolution
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Escape to Infinity, Continuous Bridge Theorem, and Sharp Kolmogorov Rate

This module formalizes the second half of §5.5 (`Lemma 5.11`, Continuous Bridge Theorem,
`Theorem 5.12`, and `Remark 5.13`) of `arXiv:2609.16566` under standard Lean axioms, publicly
re-exporting `ContinuousApprox`:
1. **Escape to infinity (`Lemma 5.11`)**: proves `P(T_{0, n} ≤ x) → 0`,
   `P(A_n ≥ t) → e^{-r t}`, `E[A_n^k] → k! / r^k`, and `E[A_n^k] / E[A_n]^k → k!`.
2. **Continuous Bridge Theorem and sharp Kolmogorov bound (`Theorem 5.12`,
   `Remark 5.13` `\label{rem:no-lattice}`)**: proves
   `d_K(T / E[T], Exp(1)) ∈ [1 - o(1), 2 + o(1)]` times `|α|` when `p → 0` and `|α| / p → ∞`,
   preserving atomlessness for continuous `T₀`.

## Main declarations

* `Papers.arxiv_2609_16566.measureReal_Iic_le_exp_mul_poissonSuccessProb`,
  `measureReal_Ici_poissonFailLaw_le`, `integrable_pow_poissonFailLaw`,
  `escape_and_poissonFailLaw_limits`, `tendsto_contFailedMomentRatio` — Lemma 5.11.
* `Papers.arxiv_2609_16566.contFailedSecondMomentRatio`,
  `kolmogorovSmirnovDist_normalizedPoissonLaw_le`,
  `abs_contLaplace_normalizedPoissonLaw_sub_le_kolmogorovSmirnovDist`,
  `eventually_kolmogorovSmirnovDist_normalizedPoissonLaw_bounds`,
  `eventually_kolmogorovSmirnovDist_normalizedPoissonLaw_bounds_of_nullSingleton` — Continuous
  Bridge Theorem, Theorem 5.12, and Remark 5.13.

## Source correspondence

* `arXiv:2609.16566`, §5.5 Lemma 5.11, Theorem 5.12, Laplace lower bound, Remark 5.13.

## Formalization Notes

None (see `ContinuousApprox` and `BrownianReset` for Theorem 5.9).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16566

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

private lemma measure_Iic_zero_eq_zero_iff' {μ₀ : Measure ℝ} :
    μ₀ (Iic 0) = 0 ↔ ∀ᵐ x ∂μ₀, 0 < x := by
  rw [ae_iff]; suffices Iic (0 : ℝ) = {x : ℝ | ¬ 0 < x} by rw [this]
  ext x; simp

private lemma measure_Iio_zero_of_measure_Iic_zero' {μ₀ : Measure ℝ} (hμ₀ : μ₀ (Iic 0) = 0) :
    μ₀ (Iio 0) = 0 := measure_mono_null Iio_subset_Iic_self hμ₀

/-! ### 1. Lemma 5.11: Escape to Infinity and Failed-Attempt Convergence -/

/-- Markov-Laplace bound `P(T₀ ≤ x) ≤ exp(r * x) * p` (`Lemma 5.11` proof, `main.tex` L1345). -/
theorem measureReal_Iic_le_exp_mul_poissonSuccessProb {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    μ₀.real (Iic x) ≤ Real.exp (r * x) * poissonSuccessProb μ₀ r := by
  have hint := integrable_exp_neg_mul_of_nonneg (measure_Iio_zero_of_measure_Iic_zero' hμ₀) hr.le
  have h1 : Real.exp (-r * x) * μ₀.real (Iic x) ≤ poissonSuccessProb μ₀ r := by
    calc Real.exp (-r * x) * μ₀.real (Iic x)
        = ∫ _ in Iic x, Real.exp (-r * x) ∂μ₀ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ t in Iic x, Real.exp (-r * t) ∂μ₀ :=
          setIntegral_mono_on (integrable_const _).integrableOn hint.integrableOn
            measurableSet_Iic fun t ht ↦ Real.exp_le_exp.mpr (by nlinarith [mem_Iic.mp ht])
      _ ≤ poissonSuccessProb μ₀ r := by
          rw [poissonSuccessProb_apply, contLaplace_def]
          exact setIntegral_le_integral hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
  calc μ₀.real (Iic x) = Real.exp (r * x) * (Real.exp (-r * x) * μ₀.real (Iic x)) := by
        rw [← mul_assoc, ← Real.exp_add]; ring_nf; rw [Real.exp_zero, one_mul]
    _ ≤ Real.exp (r * x) * poissonSuccessProb μ₀ r :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le

/-- Uniform failed-attempt tail bound `P(A ≥ t) ≤ exp(-r * t) / (1 - p)` (`t ≥ 0`). -/
theorem measureReal_Ici_poissonFailLaw_le {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    (poissonFailLaw μ₀ r).real (Ici t) ≤ Real.exp (-r * t) / (1 - poissonSuccessProb μ₀ r) := by
  have hp := poissonSuccessProb_mem_Ioo hμ₀ hr
  rw [measureReal_Ici_poissonFailLaw hμ₀ hr ht]
  refine div_le_div_of_nonneg_right ?_ (by linarith [hp.2])
  have hint := ((integrable_const (Real.exp (-r * t))).sub
    (integrable_exp_neg_mul_of_nonneg (measure_Iio_zero_of_measure_Iic_zero' hμ₀) hr.le))
      |>.integrableOn (s := Ioi t)
  calc (∫ x in Ioi t, (Real.exp (-r * t) - Real.exp (-r * x)) ∂μ₀)
      ≤ ∫ _ in Ioi t, Real.exp (-r * t) ∂μ₀ :=
        setIntegral_mono hint (integrable_const _).integrableOn fun x ↦ by
          linarith [(Real.exp_pos (-r * x)).le]
    _ = μ₀.real (Ioi t) * Real.exp (-r * t) := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ 1 * Real.exp (-r * t) := mul_le_mul_of_nonneg_right measureReal_le_one (Real.exp_pos _).le
    _ = Real.exp (-r * t) := one_mul _

/-- Integrability of all raw moments `a ^ k` under `poissonFailLaw μ₀ r`. -/
theorem integrable_pow_poissonFailLaw {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    Integrable (fun a ↦ a ^ k) (poissonFailLaw μ₀ r) := by
  let _ := isProbabilityMeasure_expMeasure hr
  have hp := poissonSuccessProb_mem_Ioo hμ₀ hr
  have hprod : Integrable (fun z : ℝ × ℝ ↦ z.2 ^ k) (μ₀.prod (expMeasure r)) :=
    (TauCeti.Probability.integrable_pow_expMeasure hr k).comp_snd μ₀
  have hne : (μ₀.prod (expMeasure r)) {z : ℝ × ℝ | z.2 < z.1} ≠ 0 := by
    rw [prod_exp_failEvent hμ₀ hr]; exact (ENNReal.ofReal_pos.mpr (by linarith [hp.2])).ne'
  rw [poissonFailLaw_def, integrable_map_measure (by fun_prop) measurable_snd.aemeasurable,
    ProbabilityTheory.cond]
  exact hprod.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hne)

private lemma mul_integral_pow_poissonFailLaw_eq {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    (1 - poissonSuccessProb μ₀ r) * ∫ a, a ^ k ∂(poissonFailLaw μ₀ r) =
      ∫ τ, τ ^ k * μ₀.real (Ioi τ) ∂(expMeasure r) := by
  let _ := isProbabilityMeasure_expMeasure hr
  have hp := poissonSuccessProb_mem_Ioo hμ₀ hr
  let E : Set (ℝ × ℝ) := {z | z.2 < z.1}
  have hE : MeasurableSet E := (isOpen_lt continuous_snd continuous_fst).measurableSet
  have hprod : Integrable (E.indicator fun z : ℝ × ℝ ↦ z.2 ^ k) (μ₀.prod (expMeasure r)) :=
    ((TauCeti.Probability.integrable_pow_expMeasure hr k).comp_snd μ₀).indicator hE
  rw [poissonFailLaw_def, integral_map measurable_snd.aemeasurable (by fun_prop),
    ProbabilityTheory.cond, integral_smul_measure, prod_exp_failEvent hμ₀ hr,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (by linarith [hp.2]), smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ (by linarith [hp.2]), one_mul,
    ← integral_indicator hE, integral_prod_symm _ hprod]
  refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
  dsimp only
  have heq : (fun x ↦ E.indicator (fun z : ℝ × ℝ ↦ z.2 ^ k) (x, τ)) =
      (Ioi τ).indicator (fun _ ↦ τ ^ k) := by
    ext x; by_cases h : τ < x <;> simp [E, h]
  rw [heq, integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_comm]

/-- **Lemma 5.11 (Escape to Infinity)**. Fix `r > 0` and a sequence of
positive probability laws `μ₀ : ℕ → Measure ℝ` with `poissonSuccessProb (μ₀ n) r → 0`. Then:
1. `T_{0, n} → ∞` in probability: `∀ x > 0, (μ₀ n).real (Iic x) → 0`;
2. failed-attempt tail convergence: `∀ t ≥ 0, (poissonFailLaw (μ₀ n) r).real (Ici t) → exp(-r t)`;
3. failed-attempt moment convergence: `∀ k ≥ 1, ∫ a, a ^ k ∂(poissonFailLaw (μ₀ n) r) → k! / r^k`.
-/
theorem escape_and_poissonFailLaw_limits {r : ℝ} (hr : 0 < r)
    {μ₀ : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (μ₀ n)] (hμ₀ : ∀ n, (μ₀ n) (Iic 0) = 0)
    (hp : Tendsto (fun n ↦ poissonSuccessProb (μ₀ n) r) atTop (𝓝 0)) :
    (∀ x > 0, Tendsto (fun n ↦ (μ₀ n).real (Iic x)) atTop (𝓝 0)) ∧
      (∀ t ≥ 0, Tendsto (fun n ↦ (poissonFailLaw (μ₀ n) r).real (Ici t))
        atTop (𝓝 (Real.exp (-r * t)))) ∧
      (∀ k ≥ 1, Tendsto (fun n ↦ ∫ a, a ^ k ∂(poissonFailLaw (μ₀ n) r))
        atTop (𝓝 ((k.factorial : ℝ) / r ^ k))) := by
  have hesc : ∀ x ≥ 0, Tendsto (fun n ↦ (μ₀ n).real (Iic x)) atTop (𝓝 0) := fun x hx ↦ by
    rcases hx.eq_or_lt with rfl | hx_pos
    · simp [measureReal_def, hμ₀]
    · refine squeeze_zero (fun _ ↦ measureReal_nonneg)
        (fun n ↦ measureReal_Iic_le_exp_mul_poissonSuccessProb (hμ₀ n) hr x) ?_
      simpa using hp.const_mul (Real.exp (r * x))
  have hioi : ∀ t ≥ 0, Tendsto (fun n ↦ (μ₀ n).real (Ioi t)) atTop (𝓝 1) := fun t ht ↦ by
    have hcomp : ∀ n, (μ₀ n).real (Ioi t) = 1 - (μ₀ n).real (Iic t) := fun n ↦ by
      have hu : (μ₀ n).real (Iic t ∪ Ioi t) = 1 := by rw [Iic_union_Ioi, probReal_univ]
      rw [measureReal_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi] at hu
      linarith
    simp_rw [hcomp]
    simpa using tendsto_const_nhds.sub (hesc t ht)
  refine ⟨fun x hx ↦ hesc x hx.le, fun t ht ↦ ?_, fun k _ ↦ ?_⟩
  · simp_rw [measureReal_Ici_poissonFailLaw (hμ₀ _) hr ht]
    have hnum : Tendsto (fun n ↦ ∫ x in Ioi t, (Real.exp (-r * t) - Real.exp (-r * x)) ∂(μ₀ n))
        atTop (𝓝 (Real.exp (-r * t))) := by
      have hsplit : ∀ n, (∫ x in Ioi t, (Real.exp (-r * t) - Real.exp (-r * x)) ∂(μ₀ n)) =
          (μ₀ n).real (Ioi t) * Real.exp (-r * t) - ∫ x in Ioi t, Real.exp (-r * x) ∂(μ₀ n) :=
        fun n ↦ by
          rw [integral_sub (integrable_const _).integrableOn
            (integrable_exp_neg_mul_of_nonneg (measure_Iio_zero_of_measure_Iic_zero' (hμ₀ n))
              hr.le).integrableOn, setIntegral_const, smul_eq_mul]
      simp_rw [hsplit]
      have hrem : Tendsto (fun n ↦ ∫ x in Ioi t, Real.exp (-r * x) ∂(μ₀ n)) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
          (fun n ↦ by
            rw [poissonSuccessProb_apply, contLaplace_def]
            exact setIntegral_le_integral
              (integrable_exp_neg_mul_of_nonneg (measure_Iio_zero_of_measure_Iic_zero' (hμ₀ n))
                hr.le) (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)) hp
      simpa using ((hioi t ht).mul_const (Real.exp (-r * t))).sub hrem
    have hdiv_tail := Tendsto.div hnum (tendsto_const_nhds.sub hp) (by norm_num : (1 : ℝ) - 0 ≠ 0)
    rwa [sub_zero, div_one] at hdiv_tail
  · let _ := isProbabilityMeasure_expMeasure hr
    have hprod_tend : Tendsto (fun n ↦ ∫ τ, τ ^ k * (μ₀ n).real (Ioi τ) ∂(expMeasure r))
        atTop (𝓝 (∫ τ, τ ^ k ∂(expMeasure r))) := by
      refine tendsto_integral_of_dominated_convergence (fun τ ↦ |τ ^ k|)
        (fun n ↦ ((continuous_pow k).measurable.mul
          (Antitone.measurable fun u v huv ↦ measureReal_mono (Ioi_subset_Ioi huv)))
            |>.aestronglyMeasurable)
        (TauCeti.Probability.integrable_pow_expMeasure hr k).abs
        (fun _ ↦ Eventually.of_forall fun τ ↦ ?_) ?_
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
        exact mul_le_of_le_one_right (abs_nonneg _) measureReal_le_one
      · filter_upwards [TauCeti.Probability.ae_pos_expMeasure r] with τ hτ
        simpa using (hioi τ hτ.le).const_mul (τ ^ k)
    rw [TauCeti.Probability.integral_pow_expMeasure hr k] at hprod_tend
    have hdiv := Tendsto.div hprod_tend (tendsto_const_nhds.sub hp) (by norm_num : (1 : ℝ) - 0 ≠ 0)
    rw [sub_zero, div_one] at hdiv
    refine hdiv.congr fun n ↦ ?_
    have h1p : 1 - poissonSuccessProb (μ₀ n) r ≠ 0 :=
      (sub_pos.mpr (poissonSuccessProb_mem_Ioo (hμ₀ n) hr).2).ne'
    rw [Pi.div_apply, ← mul_integral_pow_poissonFailLaw_eq (hμ₀ n) hr k,
      mul_div_cancel_left₀ _ h1p]

/-- Consequence of Lemma 5.11 (`main.tex` L1368): failed-attempt moment ratios converge to
factorials, `E[A_n^j] / E[A_n]^j → j!`. -/
theorem tendsto_contFailedMomentRatio {r : ℝ} (hr : 0 < r)
    {μ₀ : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (μ₀ n)] (hμ₀ : ∀ n, (μ₀ n) (Iic 0) = 0)
    (hp : Tendsto (fun n ↦ poissonSuccessProb (μ₀ n) r) atTop (𝓝 0)) {j : ℕ} (hj : 1 ≤ j) :
    Tendsto (fun n ↦ (∫ a, a ^ j ∂(poissonFailLaw (μ₀ n) r)) /
        (∫ a, a ∂(poissonFailLaw (μ₀ n) r)) ^ j) atTop (𝓝 (j.factorial : ℝ)) := by
  have hmom := (escape_and_poissonFailLaw_limits hr hμ₀ hp).2.2
  have hm1 : Tendsto (fun n ↦ ∫ a, a ∂(poissonFailLaw (μ₀ n) r)) atTop (𝓝 (1 / r)) := by
    simpa [pow_one] using hmom 1 le_rfl
  have hmj := hmom j hj
  have hlim : ((j.factorial : ℝ) / r ^ j) / (1 / r) ^ j = (j.factorial : ℝ) := by
    rw [one_div, inv_pow, div_inv_eq_mul, div_mul_cancel₀ _ (pow_ne_zero j hr.ne')]
  rw [← hlim]
  exact hmj.div (hm1.pow j) (pow_ne_zero j (one_div_ne_zero hr.ne'))

/-! ### 2. Continuous-Time Bridge Theorem and Theorem 5.12 (Sharp Kolmogorov Bound) -/

/-- Second-moment ratio `ρ₂(A) = E[A^2] / E[A]^2` of `poissonFailLaw μ₀ r`. -/
def contFailedSecondMomentRatio (μ₀ : Measure ℝ) (r : ℝ) : ℝ :=
  (∫ a, a ^ 2 ∂(poissonFailLaw μ₀ r)) / (∫ a, a ∂(poissonFailLaw μ₀ r)) ^ 2

/-- Unapplied defining equation for `contFailedSecondMomentRatio`. -/
theorem contFailedSecondMomentRatio_def :
    contFailedSecondMomentRatio = fun (μ₀ : Measure ℝ) (r : ℝ) ↦
      (∫ a, a ^ 2 ∂(poissonFailLaw μ₀ r)) / (∫ a, a ∂(poissonFailLaw μ₀ r)) ^ 2 := by rfl

@[simp] theorem contFailedSecondMomentRatio_apply (μ₀ : Measure ℝ) (r : ℝ) :
    contFailedSecondMomentRatio μ₀ r =
      (∫ a, a ^ 2 ∂(poissonFailLaw μ₀ r)) / (∫ a, a ∂(poissonFailLaw μ₀ r)) ^ 2 := by rfl

/-- Nonnegativity of `contFailedSecondMomentRatio μ₀ r`. -/
theorem contFailedSecondMomentRatio_nonneg (μ₀ : Measure ℝ) (r : ℝ) :
    0 ≤ contFailedSecondMomentRatio μ₀ r :=
  div_nonneg (integral_nonneg fun a ↦ sq_nonneg a) (sq_nonneg _)

private lemma indepFun_fstPair_snd_prod {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ₁ : Measure α) (μ₂ : Measure β) (μ₃ : Measure γ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure μ₃] :
    IndepFun (fun ω : α × β × γ ↦ (ω.1, ω.2.1)) (fun ω : α × β × γ ↦ ω.2.2)
      (μ₁.prod (μ₂.prod μ₃)) := by
  let Q := μ₁.prod (μ₂.prod μ₃)
  have hrect : ∀ {s₁ : Set (α × β)} {t₂ : Set γ}, MeasurableSet s₁ → MeasurableSet t₂ →
      Q (((fun ω : α × β × γ ↦ (ω.1, ω.2.1)) ⁻¹' s₁) ∩ ((fun ω : α × β × γ ↦ ω.2.2) ⁻¹' t₂)) =
        (∫⁻ a, μ₂ (Prod.mk a ⁻¹' s₁) ∂μ₁) * μ₃ t₂ := fun {s₁ t₂} hs₁ ht₂ ↦ by
    have hm1 : Measurable (fun ω : α × β × γ ↦ (ω.1, ω.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have hm2 : Measurable (fun ω : α × β × γ ↦ ω.2.2) := measurable_snd.comp measurable_snd
    rw [Measure.prod_apply ((hm1 hs₁).inter (hm2 ht₂))]
    have hslice : ∀ a : α, (μ₂.prod μ₃)
        (Prod.mk a ⁻¹' (((fun ω : α × β × γ ↦ (ω.1, ω.2.1)) ⁻¹' s₁) ∩
          ((fun ω : α × β × γ ↦ ω.2.2) ⁻¹' t₂))) = μ₂ (Prod.mk a ⁻¹' s₁) * μ₃ t₂ := fun a ↦ by
      have hset : Prod.mk a ⁻¹' (((fun ω : α × β × γ ↦ (ω.1, ω.2.1)) ⁻¹' s₁) ∩
          ((fun ω : α × β × γ ↦ ω.2.2) ⁻¹' t₂)) = (Prod.mk a ⁻¹' s₁) ×ˢ t₂ := by ext ⟨b, c⟩; rfl
      rw [hset, Measure.prod_prod]
    simp_rw [hslice]
    exact lintegral_mul_const _ (measurable_measure_prodMk_left hs₁)
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s₁ s₂ hs₁ hs₂
  have h1 : Q ((fun ω : α × β × γ ↦ (ω.1, ω.2.1)) ⁻¹' s₁) = ∫⁻ a, μ₂ (Prod.mk a ⁻¹' s₁) ∂μ₁ := by
    simpa [inter_univ, measure_univ, mul_one] using hrect hs₁ MeasurableSet.univ
  have h2 : Q ((fun ω : α × β × γ ↦ ω.2.2) ⁻¹' s₂) = μ₃ s₂ := by
    simpa [univ_inter, measure_univ, one_mul] using hrect MeasurableSet.univ hs₂
  rw [hrect hs₁ hs₂, h1, h2]

/-- **Continuous-Time Bridge Theorem (`Theorem 4.13` Continuous Counterpart, `main.tex` L1368)**.
For any positive probability measure `μ₀` (`μ₀ (Iic 0) = 0`) and `r > 0` with
`poissonSuccessProb μ₀ r ≤ 1 / 2`,
`d_K(W, Exp(1)) ≤ contFailedSecondMomentRatio μ₀ r * p + 2 * (E[B] / μ)`. -/
theorem kolmogorovSmirnovDist_normalizedPoissonLaw_le {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r)
    (hp_half : poissonSuccessProb μ₀ r ≤ 1 / 2) :
    kolmogorovSmirnovDist (normalizedPoissonLaw μ₀ r) (expMeasure 1) ≤
      contFailedSecondMomentRatio μ₀ r * poissonSuccessProb μ₀ r +
        2 * ((∫ b, b ∂(poissonSuccLaw μ₀ r)) / poissonMean μ₀ r) := by
  let P := poissonDecompMeasure μ₀ r
  let _ := isProbabilityMeasure_poissonFailLaw hμ₀ hr
  let _ := isProbabilityMeasure_poissonSuccLaw hμ₀ hr
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_poissonDecompMeasure hμ₀ hr
  let _ := isProbabilityMeasure_poissonCompletionLaw hμ₀ hr
  set p := poissonSuccessProb μ₀ r
  set μ := poissonMean μ₀ r
  have hp_mem := poissonSuccessProb_mem_Ioo hμ₀ hr
  have hμ_pos := poissonMean_pos hμ₀ hr
  let p_ui : unitInterval := projIcc 0 1 zero_le_one p
  have hp_coe : (p_ui : ℝ) = p := by
    dsimp [p_ui]; rw [coe_projIcc, min_eq_right hp_mem.2.le, max_eq_right hp_mem.1.le]
  let X : ℕ → ContCatastropheSpace → ℝ := fun i ω ↦ ω.2.1 i
  let N_rv : ContCatastropheSpace → ℕ := Prod.fst
  let B_rv : ContCatastropheSpace → ℝ := fun ω ↦ ω.2.2
  let U_rv : ContCatastropheSpace → ℝ := fun ω ↦ ∑ i ∈ Finset.range (N_rv ω), X i ω
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦
    (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
  have hindep_X : iIndepFun X P := iIndepFun_fail_poissonDecompMeasure hμ₀ hr
  have hid_X : ∀ i, IdentDistrib (X i) (X 0) P P := fun i ↦
    ⟨(hX_meas i).aemeasurable, (hX_meas 0).aemeasurable, by
      rw [(hasLaw_fail_poissonDecompMeasure hμ₀ hr i).map_eq,
        (hasLaw_fail_poissonDecompMeasure hμ₀ hr 0).map_eq]⟩
  have hA0_law := hasLaw_fail_poissonDecompMeasure hμ₀ hr 0
  have hX0_pos : ∀ᵐ ω ∂P, 0 < X 0 ω :=
    (ae_map_iff (hX_meas 0).aemeasurable measurableSet_Ioi).mp
      (hA0_law.map_eq.symm ▸ measure_Iic_zero_eq_zero_iff'.mp (poissonFailLaw_Iic_zero μ₀ hr))
  have hX0_nn : 0 ≤ᵐ[P] X 0 := hX0_pos.mono fun _ hx ↦ hx.le
  have hX0_zero : P {ω | X 0 ω = 0} < 1 := by
    let _ := nullSingletonClass_poissonFailLaw μ₀ r
    have hset : {ω : ContCatastropheSpace | X 0 ω = 0} = (X 0) ⁻¹' {0} := rfl
    rw [hset, ← Measure.map_apply (hX_meas 0) (measurableSet_singleton 0), hA0_law.map_eq,
      measure_singleton]
    exact zero_lt_one
  have hX0_int1 : Integrable (X 0) P := by
    have h1 : Integrable (fun a : ℝ ↦ a) (P.map (X 0)) := by
      rw [hA0_law.map_eq]; simpa using integrable_pow_poissonFailLaw hμ₀ hr 1
    exact (integrable_map_measure aestronglyMeasurable_id (hX_meas 0).aemeasurable).mp h1
  have hX0_int2 : Integrable (fun ω ↦ (X 0 ω) ^ 2) P := by
    have h2 : Integrable (fun a : ℝ ↦ a ^ 2) (P.map (X 0)) := by
      rw [hA0_law.map_eq]; exact integrable_pow_poissonFailLaw hμ₀ hr 2
    exact (integrable_map_measure (by fun_prop) (hX_meas 0).aemeasurable).mp h2
  have hX0_mean : ∫ ω, X 0 ω ∂P = ∫ a, a ∂(poissonFailLaw μ₀ r) := by
    rw [← hA0_law.map_eq,
      integral_map (f := fun a : ℝ ↦ a) (hX_meas 0).aemeasurable aestronglyMeasurable_id]
  have hX0_m2 : ∫ ω, (X 0 ω) ^ 2 ∂P = ∫ a, a ^ 2 ∂(poissonFailLaw μ₀ r) := by
    rw [← hA0_law.map_eq, integral_map (hX_meas 0).aemeasurable (by fun_prop)]
  have hN_law : HasLaw N_rv (geometricMeasure p_ui) P := hasLaw_fst_poissonDecompMeasure hμ₀ hr
  have hNX : IndepFun N_rv (fun ω i ↦ X i ω) P :=
    (indepFun_fst_snd_poissonDecompMeasure hμ₀ hr).comp measurable_id measurable_fst
  have hp0_ui : 0 < (p_ui : ℝ) := hp_coe ▸ hp_mem.1
  have hp1_ui : (p_ui : ℝ) < 1 := hp_coe ▸ hp_mem.2
  have hphalf_ui : (p_ui : ℝ) ≤ 1 / 2 := hp_coe ▸ hp_half
  obtain ⟨hU_int, hU_mean, hμU_pos⟩ := ProbabilityTheory.integral_sum_range_geometricMeasure
    hX_meas hindep_X hid_X hX0_nn hX0_zero hX0_int1 hp0_ui hp1_ui hN_law hNX
  set μU := (1 - (p_ui : ℝ)) / (p_ui : ℝ) * ∫ ω, X 0 ω ∂P
  have hstep1 := ProbabilityTheory.kolmogorovSmirnovDist_sum_range_geometricMeasure_le_of_le_half
    hX_meas hindep_X hid_X hX0_nn hX0_zero hX0_int2 hp0_ui hphalf_ui hN_law hNX
  change kolmogorovSmirnovDist (P.map (fun ω ↦ U_rv ω / μU)) (expMeasure 1) ≤
    ((∫ ω, (X 0 ω) ^ 2 ∂P) / (∫ ω, X 0 ω ∂P) ^ 2) * (p_ui : ℝ) at hstep1
  rw [hX0_m2, hX0_mean, ← contFailedSecondMomentRatio_apply, hp_coe] at hstep1
  have hB_meas : Measurable B_rv := measurable_snd.comp measurable_snd
  have hB_law := hasLaw_succ_poissonDecompMeasure hμ₀ hr
  have hB_pos : ∀ᵐ ω ∂P, 0 < B_rv ω :=
    (ae_map_iff hB_meas.aemeasurable measurableSet_Ioi).mp
      (hB_law.map_eq.symm ▸ measure_Iic_zero_eq_zero_iff'.mp (poissonSuccLaw_Iic_zero hμ₀ r))
  have hB_int : Integrable B_rv P := by
    have h1 : Integrable (fun b : ℝ ↦ b) (P.map B_rv) := by
      rw [hB_law.map_eq]; exact integrable_id_poissonSuccLaw hμ₀ hr
    exact (integrable_map_measure aestronglyMeasurable_id hB_meas.aemeasurable).mp h1
  set b := ∫ x, x ∂(poissonSuccLaw μ₀ r)
  have hB_mean : ∫ ω, B_rv ω ∂P = b := by
    dsimp [b]
    rw [← hB_law.map_eq,
      integral_map (f := fun x : ℝ ↦ x) hB_meas.aemeasurable aestronglyMeasurable_id]
  have hb_pos : 0 < b := by
    rw [← hB_mean, ← Measure.restrict_univ (μ := P), setIntegral_pos_iff_support_of_nonneg_ae]
    · have h1 : P {ω | 0 < B_rv ω} = 1 :=
        (prob_compl_eq_zero_iff (hB_meas measurableSet_Ioi)).mp (ae_iff.mp hB_pos)
      exact (h1 ▸ zero_lt_one).trans_le (measure_mono fun _ hω ↦ ⟨(mem_Ioi.mp hω).ne', trivial⟩)
    · rw [Measure.restrict_univ]; exact hB_pos.mono fun _ hω ↦ hω.le
    · exact hB_int.integrableOn
  have hμ_eq_sum : μ = μU + b := by
    have hT_mean : ∫ ω, contDecompCompletionTime ω ∂P = μ := by
      dsimp [μ]
      rw [← integral_id_poissonCompletionLaw_eq_poissonMean hμ₀ hr, poissonCompletionLaw_def,
        integral_map (f := fun t : ℝ ↦ t) measurable_contDecompCompletionTime.aemeasurable
          aestronglyMeasurable_id]
    rw [← hT_mean, ← hU_mean, ← hB_mean, ← integral_add hU_int hB_int]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ contDecompCompletionTime_apply ω)
  set sc := μU / μ
  have hsc0 : 0 < sc := div_pos hμU_pos hμ_pos
  have hsc1 : sc < 1 := (div_lt_one hμ_pos).mpr (by linarith)
  have h1sc : 1 - sc = b / μ := by
    dsimp [sc]; rw [one_sub_div hμ_pos.ne']; congr 1; linarith [hμ_eq_sum]
  have hsum_meas : Measurable (fun q : ℕ × (ℕ → ℝ) ↦ ∑ i ∈ Finset.range q.1, q.2 i) :=
    measurable_from_prod_countable_right fun n ↦
      Finset.measurable_sum (Finset.range n) fun i _ ↦ measurable_pi_apply i
  have hU_meas : Measurable U_rv :=
    hsum_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hU_nn : 0 ≤ᵐ[P] U_rv := by
    have hall : ∀ i : ℕ, ∀ᵐ ω ∂P, 0 ≤ X i ω := fun i ↦
      ((ae_map_iff (hX_meas i).aemeasurable measurableSet_Ioi).mp
        ((hasLaw_fail_poissonDecompMeasure hμ₀ hr i).map_eq.symm ▸
          measure_Iic_zero_eq_zero_iff'.mp (poissonFailLaw_Iic_zero μ₀ hr))).mono fun _ hx ↦ hx.le
    filter_upwards [ae_all_iff.mpr hall] with ω hω using Finset.sum_nonneg fun i _ ↦ hω i
  have hstep2 := ProbabilityTheory.kolmogorovSmirnovDist_map_const_mul_expMeasure_le
    (P := P) (X := fun ω ↦ U_rv ω / μU) (hU_meas.div_const μU).aemeasurable
    (hU_nn.mono fun _ hω ↦ div_nonneg hω hμU_pos.le) hsc0 hsc1
  have hsc_eq : (fun ω ↦ sc * (U_rv ω / μU)) = fun ω ↦ U_rv ω / μ := by
    ext ω; dsimp [sc]; field_simp [hμU_pos.ne', hμ_pos.ne']
  rw [hsc_eq, h1sc] at hstep2
  have hind_UB : IndepFun (fun ω ↦ U_rv ω / μ) (fun ω ↦ B_rv ω / μ) P := by
    have hbase : IndepFun (fun ω : ContCatastropheSpace ↦ (ω.1, ω.2.1)) B_rv P := by
      dsimp [P, B_rv]; rw [poissonDecompMeasure_def]; exact indepFun_fstPair_snd_prod _ _ _
    exact hbase.comp ((measurable_id.div_const μ).comp hsum_meas) (measurable_id.div_const μ)
  have hstep3 := ProbabilityTheory.kolmogorovSmirnovDist_map_add_expMeasure_le
    (P := P) (X := fun ω ↦ U_rv ω / μ) (Y := fun ω ↦ B_rv ω / μ)
    (hU_meas.div_const μ).aemeasurable (hB_meas.div_const μ).aemeasurable
    (hU_nn.mono fun _ hω ↦ div_nonneg hω hμ_pos.le)
    (hB_pos.mono fun _ hω ↦ div_nonneg hω.le hμ_pos.le) hind_UB (hB_int.div_const μ)
  have hmap_W : P.map (fun ω ↦ U_rv ω / μ + B_rv ω / μ) = normalizedPoissonLaw μ₀ r := by
    have hfun : (fun ω ↦ U_rv ω / μ + B_rv ω / μ) =
        (fun t : ℝ ↦ t / μ) ∘ contDecompCompletionTime := by
      ext ω; simp [U_rv, N_rv, X, B_rv, contDecompCompletionTime_apply, add_div]
    rw [hfun, ← Measure.map_map (by fun_prop) measurable_contDecompCompletionTime,
      ← poissonCompletionLaw_def, ← normalizedPoissonLaw_apply]
  have hY_mean : ∫ ω, B_rv ω / μ ∂P = b / μ := by rw [integral_div, hB_mean]
  rw [hmap_W, hY_mean] at hstep3
  linarith [hstep1, hstep2, hstep3]

/-- Laplace–Kolmogorov lower bound `|f̂_W(θ) - 1 / (1 + θ)| ≤ d_K(W, Exp(1))` (`θ > 0`). -/
theorem abs_contLaplace_normalizedPoissonLaw_sub_le_kolmogorovSmirnovDist
    {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ (Iic 0) = 0)
    {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ) :
    |contLaplace (normalizedPoissonLaw μ₀ r) θ - 1 / (1 + θ)| ≤
      kolmogorovSmirnovDist (normalizedPoissonLaw μ₀ r) (expMeasure 1) := by
  let _ := isProbabilityMeasure_normalizedPoissonLaw hμ₀ hr
  let _ := isProbabilityMeasure_expMeasure one_pos
  have hks := ProbabilityTheory.abs_integral_exp_neg_sub_le_kolmogorovSmirnovDist
    (P := normalizedPoissonLaw μ₀ r) (P' := expMeasure 1) (W := id) (Z := id)
    measurable_id.aemeasurable measurable_id.aemeasurable
    (ae_nonneg_normalizedPoissonLaw hμ₀ hr)
    ((TauCeti.Probability.ae_pos_expMeasure 1).mono fun _ hx ↦ hx.le) hθ
  simp only [Measure.map_id, id_eq] at hks
  rw [integral_exp_neg_mul_expMeasure one_pos (by linarith : -(1 : ℝ) < θ), ← contLaplace_def]
    at hks
  exact hks

/-- **Theorem 5.12 (Continuous-Time Sharp Kolmogorov Bound)**. For `r > 0` and positive
probability laws `μ₀ : ℕ → Measure ℝ` with
`p_n → 0` and `|α_n| / p_n → ∞`, for every `ε > 0`, eventually
`(1 - ε) * |α_n| ≤ d_K(W_n, Exp(1)) ≤ (2 + ε) * |α_n|`. -/
theorem eventually_kolmogorovSmirnovDist_normalizedPoissonLaw_bounds {r : ℝ} (hr : 0 < r)
    {μ₀ : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (μ₀ n)] (hμ₀ : ∀ n, (μ₀ n) (Iic 0) = 0)
    (hp : Tendsto (fun n ↦ poissonSuccessProb (μ₀ n) r) atTop (𝓝 0))
    (hdom : Tendsto (fun n ↦ |contAlpha (μ₀ n) r| / poissonSuccessProb (μ₀ n) r) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      (1 - ε) * |contAlpha (μ₀ n) r| ≤
        kolmogorovSmirnovDist (normalizedPoissonLaw (μ₀ n) r) (expMeasure 1) ∧
      kolmogorovSmirnovDist (normalizedPoissonLaw (μ₀ n) r) (expMeasure 1) ≤
        (2 + ε) * |contAlpha (μ₀ n) r| := by
  set p := fun n ↦ poissonSuccessProb (μ₀ n) r
  set α := fun n ↦ contAlpha (μ₀ n) r
  have hp_pos : ∀ n, 0 < p n := fun n ↦ (poissonSuccessProb_mem_Ioo (hμ₀ n) hr).1
  have hα_pos : ∀ᶠ n in atTop, 0 < |α n| := by
    filter_upwards [hdom.eventually_ge_atTop 1] with n hn
    have h1 := (le_div_iff₀ (hp_pos n)).mp hn
    linarith [hp_pos n]
  have hp_div_α : Tendsto (fun n ↦ p n / |α n|) atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp hdom).congr' ?_
    filter_upwards [hα_pos] with n _ using inv_div |α n| (p n)
  have hα_zero : Tendsto (fun n ↦ |α n|) atTop (𝓝 0) := by
    simpa only [abs_zero] using (tendsto_contAlpha_zero hr (Eventually.of_forall hμ₀) hp).abs
  have hρ_tend : Tendsto (fun n ↦ contFailedSecondMomentRatio (μ₀ n) r) atTop (𝓝 2) := by
    simpa [contFailedSecondMomentRatio_apply] using
      tendsto_contFailedMomentRatio hr hμ₀ hp (j := 2) (by norm_num)
  have hρ_le : ∀ᶠ n in atTop, contFailedSecondMomentRatio (μ₀ n) r ≤ 3 :=
    hρ_tend.eventually (ge_mem_nhds (by norm_num))
  have hp_half : ∀ᶠ n in atTop, p n ≤ 1 / 2 := hp.eventually (ge_mem_nhds (by norm_num))
  have hub_ev : ∀ᶠ n in atTop,
      kolmogorovSmirnovDist (normalizedPoissonLaw (μ₀ n) r) (expMeasure 1) ≤ (2 + ε) * |α n| := by
    have h7 : ∀ᶠ n in atTop, 7 * (p n / |α n|) ≤ ε :=
      (hp_div_α.const_mul 7).eventually (ge_mem_nhds (by linarith : 7 * (0 : ℝ) < ε))
    filter_upwards [hp_half, hρ_le, hα_pos, h7] with n hph hρ hαp h7n
    have hbr := kolmogorovSmirnovDist_normalizedPoissonLaw_le (hμ₀ n) hr hph
    have hbμ := (poissonSuccMean_div_poissonMean (hμ₀ n) hr).2
    have hfrac : p n / (1 - p n) ≤ 2 * p n := by
      rw [div_le_iff₀ (by linarith [hp_pos n])]; nlinarith [hp_pos n, hph]
    have hbμ_le : (∫ b, b ∂(poissonSuccLaw (μ₀ n) r)) / poissonMean (μ₀ n) r ≤ 2 * p n + |α n| := by
      rw [hbμ]; linarith [neg_le_abs (α n)]
    have h7p : 7 * p n ≤ ε * |α n| := by
      have hm := mul_le_mul_of_nonneg_right h7n hαp.le
      rwa [mul_assoc, div_mul_cancel₀ _ hαp.ne'] at hm
    have hρp : contFailedSecondMomentRatio (μ₀ n) r * p n ≤ 3 * p n :=
      mul_le_mul_of_nonneg_right hρ (hp_pos n).le
    linarith
  obtain ⟨p₀, hp₀, ε₀, hε₀, C₁, hC₁, C₂, hC₂, hexp⟩ := contLaplace_normalizedPoissonLaw_expansion hr
  let θ : ℕ → ℝ := fun n ↦ Real.sqrt (|α n| / (2 * p n))
  have hθ_atTop : Tendsto θ atTop atTop := by
    have h1 : Tendsto (fun n ↦ (1 / 2 : ℝ) * (|α n| / p n)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) hdom
    have h1' : Tendsto (fun n ↦ |α n| / (2 * p n)) atTop atTop :=
      h1.congr fun n ↦ by ring
    exact Real.tendsto_sqrt_atTop.comp h1'
  have hθ_pos : ∀ᶠ n in atTop, 0 < θ n := hθ_atTop.eventually_gt_atTop 0
  have hε_val : Tendsto (fun n ↦ θ n * r * p n / (1 - p n)) atTop (𝓝 0) := by
    have hθp : Tendsto (fun n ↦ θ n * p n) atTop (𝓝 0) := by
      have hsq : Tendsto (fun n ↦ Real.sqrt (p n * |α n| / 2)) atTop (𝓝 0) := by
        simpa only [mul_zero, zero_div, Real.sqrt_zero, Function.comp_def] using
          Real.continuous_sqrt.continuousAt.tendsto.comp ((hp.mul hα_zero).div_const 2)
      refine hsq.congr fun n ↦ ?_
      calc Real.sqrt (p n * |α n| / 2)
          = Real.sqrt ((|α n| / (2 * p n)) * p n ^ 2) := by congr 1; field_simp [(hp_pos n).ne']
        _ = θ n * p n := by
            dsimp [θ]
            rw [Real.sqrt_mul (div_nonneg (abs_nonneg _) (mul_nonneg zero_le_two (hp_pos n).le)),
              Real.sqrt_sq (hp_pos n).le]
    have hnum_r : Tendsto (fun n ↦ θ n * r * p n) atTop (𝓝 (0 * r)) :=
      (hθp.mul_const r).congr fun n ↦ by ring
    have hdiv_ε := Tendsto.div hnum_r (tendsto_const_nhds.sub hp) (by norm_num : (1 : ℝ) - 0 ≠ 0)
    rwa [zero_mul, sub_zero, zero_div] at hdiv_ε
  have hlead : Tendsto (fun n ↦ θ n ^ 2 / (1 + θ n) ^ 2) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n ↦ (1 / (1 / θ n + 1)) ^ 2) atTop (𝓝 ((1 / (0 + 1)) ^ 2)) :=
      (Tendsto.div tendsto_const_nhds
        ((tendsto_const_nhds.div_atTop hθ_atTop).add tendsto_const_nhds)
        (by norm_num : (0 : ℝ) + 1 ≠ 0)).pow 2
    norm_num at hinv
    refine hinv.congr' ?_
    filter_upwards [hθ_pos] with n hθn
    have h1 : 1 + θ n ≠ 0 := by linarith
    field_simp [hθn.ne', h1]
  have herr1 : ∀ᶠ n in atTop, C₁ * |α n| ≤ ε / 3 :=
    (hα_zero.const_mul C₁).eventually (ge_mem_nhds (by linarith : C₁ * 0 < ε / 3))
  have herr2 : ∀ᶠ n in atTop, C₂ * Real.sqrt (p n / (2 * |α n|)) ≤ ε / 3 := by
    have ht : Tendsto (fun n ↦ C₂ * Real.sqrt ((p n / |α n|) / 2)) atTop (𝓝 0) := by
      simpa only [zero_div, Real.sqrt_zero, mul_zero, Function.comp_def] using
        (Real.continuous_sqrt.continuousAt.tendsto.comp (hp_div_α.div_const 2)).const_mul C₂
    exact (ht.congr fun n ↦ by rw [div_div, mul_comm |α n| 2]).eventually
      (ge_mem_nhds (by linarith : 0 < ε / 3))
  have hlead_ev : ∀ᶠ n in atTop, 1 - ε / 3 ≤ θ n ^ 2 / (1 + θ n) ^ 2 :=
    hlead.eventually (le_mem_nhds (by linarith))
  have hlb_ev : ∀ᶠ n in atTop, (1 - ε) * |α n| ≤
      kolmogorovSmirnovDist (normalizedPoissonLaw (μ₀ n) r) (expMeasure 1) := by
    filter_upwards [hp.eventually (ge_mem_nhds hp₀.1), hε_val.eventually (ge_mem_nhds hε₀),
      hθ_pos, hα_pos, hlead_ev, herr1, herr2] with n hpn hεn hθn hαp hld he1 he2
    have hlap := hexp (μ₀ n) (hμ₀ n) hpn (θ n) hθn hεn
    have hks := abs_contLaplace_normalizedPoissonLaw_sub_le_kolmogorovSmirnovDist
      (hμ₀ n) hr hθn
    set L := contLaplace (normalizedPoissonLaw (μ₀ n) r) (θ n)
    have htri : |α n| * θ n ^ 2 / (1 + θ n) ^ 2 ≤
        |L - 1 / (1 + θ n)| + |L - 1 / (1 + θ n) - α n * θ n ^ 2 / (1 + θ n) ^ 2| := by
      have h1 := abs_sub (L - 1 / (1 + θ n)) (L - 1 / (1 + θ n) - α n * θ n ^ 2 / (1 + θ n) ^ 2)
      rw [show (L - 1 / (1 + θ n)) - (L - 1 / (1 + θ n) - α n * θ n ^ 2 / (1 + θ n) ^ 2) =
          α n * θ n ^ 2 / (1 + θ n) ^ 2 by ring,
        abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hθn),
        abs_of_pos (sq_pos_of_pos (add_pos one_pos hθn))] at h1
      exact h1
    have ht1 : C₁ * (|α n| ^ 2 * θ n ^ 3 / (1 + θ n) ^ 3) ≤ (ε / 3) * |α n| := by
      have hfrac : θ n ^ 3 / (1 + θ n) ^ 3 ≤ 1 :=
        (div_le_one (pow_pos (by linarith) 3)).mpr (pow_le_pow_left₀ hθn.le (by linarith) 3)
      calc C₁ * (|α n| ^ 2 * θ n ^ 3 / (1 + θ n) ^ 3)
          = (C₁ * |α n| * |α n|) * (θ n ^ 3 / (1 + θ n) ^ 3) := by ring
        _ ≤ (C₁ * |α n| * |α n|) * 1 := mul_le_mul_of_nonneg_left hfrac (by positivity)
        _ = (C₁ * |α n|) * |α n| := by ring
        _ ≤ (ε / 3) * |α n| := mul_le_mul_of_nonneg_right he1 hαp.le
    have ht2 : C₂ * (p n * θ n ^ 2 / (1 + θ n)) ≤ (ε / 3) * |α n| := by
      have hfrac : θ n / (1 + θ n) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hpθ_eq : p n * θ n = Real.sqrt (p n / (2 * |α n|)) * |α n| := by
        rw [← sq_eq_sq₀ (mul_nonneg (hp_pos n).le hθn.le)
          (mul_nonneg (Real.sqrt_nonneg _) hαp.le), mul_pow, mul_pow]
        dsimp [θ]
        rw [Real.sq_sqrt (div_nonneg hαp.le (mul_nonneg zero_le_two (hp_pos n).le)),
          Real.sq_sqrt (div_nonneg (hp_pos n).le (mul_nonneg zero_le_two hαp.le))]
        field_simp [(hp_pos n).ne', hαp.ne']
      calc C₂ * (p n * θ n ^ 2 / (1 + θ n))
          = C₂ * (p n * θ n) * (θ n / (1 + θ n)) := by ring
        _ ≤ C₂ * (p n * θ n) * 1 :=
            mul_le_mul_of_nonneg_left hfrac (mul_nonneg hC₂.le (mul_nonneg (hp_pos n).le hθn.le))
        _ = (C₂ * Real.sqrt (p n / (2 * |α n|))) * |α n| := by rw [hpθ_eq]; ring
        _ ≤ (ε / 3) * |α n| := mul_le_mul_of_nonneg_right he2 hαp.le
    have hld_mul : (1 - ε / 3) * |α n| ≤ |α n| * θ n ^ 2 / (1 + θ n) ^ 2 := by
      simpa [mul_comm, mul_div_assoc] using mul_le_mul_of_nonneg_right hld hαp.le
    linarith
  exact hlb_ev.and hub_ev

/-- **Theorem 5.12 + Remark 5.13**: for
continuous base laws (`NullSingletonClass (μ₀ n)`), `normalizedPoissonLaw (μ₀ n) r` has no atoms
(zero lattice error) and satisfies `d_K(W_n, Exp(1)) ∈ [(1 - ε) |α_n|, (2 + ε) |α_n|]` eventually
whenever `p_n → 0` and `|α_n| / p_n → ∞`. -/
theorem eventually_kolmogorovSmirnovDist_normalizedPoissonLaw_bounds_of_nullSingleton
    {r : ℝ} (hr : 0 < r) {μ₀ : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (μ₀ n)]
    [∀ n, NullSingletonClass (μ₀ n)] (hμ₀ : ∀ n, (μ₀ n) (Iic 0) = 0)
    (hp : Tendsto (fun n ↦ poissonSuccessProb (μ₀ n) r) atTop (𝓝 0))
    (hdom : Tendsto (fun n ↦ |contAlpha (μ₀ n) r| / poissonSuccessProb (μ₀ n) r) atTop atTop) :
    (∀ n, NullSingletonClass (normalizedPoissonLaw (μ₀ n) r)) ∧
      ∀ ε > 0, ∀ᶠ n in atTop,
        (1 - ε) * |contAlpha (μ₀ n) r| ≤
          kolmogorovSmirnovDist (normalizedPoissonLaw (μ₀ n) r) (expMeasure 1) ∧
        kolmogorovSmirnovDist (normalizedPoissonLaw (μ₀ n) r) (expMeasure 1) ≤
          (2 + ε) * |contAlpha (μ₀ n) r| :=
  ⟨fun n ↦ nullSingletonClass_normalizedPoissonLaw (hμ₀ n) hr,
    fun _ hε ↦ eventually_kolmogorovSmirnovDist_normalizedPoissonLaw_bounds hr hμ₀ hp hdom hε⟩

end Papers.arxiv_2609_16566
