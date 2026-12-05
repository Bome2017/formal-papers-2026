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

public import Papers.arxiv_2609_16566.ContinuousCharacterization
public import PaperLib.Probability.Distributions.LaplaceConvergence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Continuous-Time Perturbation Parameters, Lemma 5.10, and Repaired Theorem 5.9

This module formalizes the first half of §5.5 of `arXiv:2609.16566` under
standard Lean axioms:
1. **Continuous perturbation parameters (`\label{eq:ct-alpha}`, `Lemma 5.10`
`\label{lem:ct-alpha}`)**: defines `poissonMean`,
   `normalizedPoissonLaw`, `contAlpha`, and `contBeta`, proves `1 + α - β = 0`,
   `b / μ = -r D₁ / (1 - p) = p / (1 - p) - α`, uniform jet bounds `|D_k| ≤ (k / (e r)) ^ k`, and
   `O(p |ln p|)` vanishing of `α` as `p → 0`.
2. **Repaired continuous-time Laplace expansion (`Theorem 5.9`) and
   exponential limit**: proves the second-order Laplace expansion of `W = T / E[T]` for `p ≤ p₀`
   and `θ r p / (1 - p) ≤ ε₀`, and deduces weak convergence `W →^d Exp(1)` as `p → 0`.

## Main declarations

* `Papers.arxiv_2609_16566.poissonMean`, `normalizedPoissonLaw`, `contAlpha`, `contBeta`,
  `contAlpha_fundamental_identity`, `poissonSuccMean_div_poissonMean`, `abs_contJet_le`,
  `abs_contAlpha_le` — §5.5 perturbation parameters, jet bounds, and Lemma 5.10.
* `Papers.arxiv_2609_16566.contLaplace_normalizedPoissonLaw_expansion`,
  `tendsto_normalizedPoissonLaw_expMeasure` — repaired Theorem 5.9 and exponential limit.

## Source correspondence

* `arXiv:2609.16566`, §5.5 `\label{eq:ct-alpha}`,
  Theorem 5.9, Lemma 5.10.

## Formalization Notes

* In `arXiv:2609.16566`, §5.5 Theorem 5.9 omits an upper bound
  `p ≤ p₀(r)` on `p = f̂₀(r)` (unlike discrete Theorem 4.4). As `M → ∞` along `μ₀ = expMeasure M`,
  `normalizedPoissonLaw (expMeasure M) r = expMeasure 1` while `α = M^2 / (r (M + r)) → ∞`,
  disproving the unbounded-`p` statement (see `not_unbounded_p_cont_laplace_expansion` in
  `BrownianReset`). Adding `poissonSuccessProb μ₀ r ≤ p₀` repairs Theorem 5.9.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16566

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Continuous Perturbation Parameters, Jet Bounds, and Lemma 5.10 -/

private lemma measure_Iic_zero_eq_zero_iff {μ₀ : Measure ℝ} :
    μ₀ (Iic 0) = 0 ↔ ∀ᵐ x ∂μ₀, 0 < x := by
  rw [ae_iff]; suffices Iic (0 : ℝ) = {x : ℝ | ¬ 0 < x} by rw [this]
  ext x; simp

private lemma measure_Iio_zero_of_measure_Iic_zero {μ₀ : Measure ℝ} (hμ₀ : μ₀ (Iic 0) = 0) :
    μ₀ (Iio 0) = 0 := measure_mono_null Iio_subset_Iic_self hμ₀

/-- Expected completion time `μ = E[T] = (1 - p) / (r * p)` under Poisson resetting at rate `r`. -/
def poissonMean (μ₀ : Measure ℝ) (r : ℝ) : ℝ :=
  (1 - poissonSuccessProb μ₀ r) / (r * poissonSuccessProb μ₀ r)

/-- Unapplied defining equation for `poissonMean`. -/
theorem poissonMean_def :
    poissonMean = fun (μ₀ : Measure ℝ) (r : ℝ) ↦
      (1 - poissonSuccessProb μ₀ r) / (r * poissonSuccessProb μ₀ r) := by rfl

@[simp] theorem poissonMean_apply (μ₀ : Measure ℝ) (r : ℝ) :
    poissonMean μ₀ r = (1 - poissonSuccessProb μ₀ r) / (r * poissonSuccessProb μ₀ r) := by rfl

/-- Strict positivity `0 < poissonMean μ₀ r` for any positive probability law `μ₀` and `r > 0`. -/
theorem poissonMean_pos {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) : 0 < poissonMean μ₀ r := by
  have hp := poissonSuccessProb_mem_Ioo hμ₀ hr
  exact div_pos (sub_pos.mpr hp.2) (mul_pos hr hp.1)

/-- Nonvanishing `poissonMean μ₀ r ≠ 0` for any positive probability law `μ₀` and `r > 0`. -/
theorem poissonMean_ne_zero {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) : poissonMean μ₀ r ≠ 0 :=
  (poissonMean_pos hμ₀ hr).ne'

/-- Expected completion time under `poissonCompletionLaw μ₀ r` equals `poissonMean μ₀ r`. -/
theorem integral_id_poissonCompletionLaw_eq_poissonMean {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) :
    ∫ t, t ∂(poissonCompletionLaw μ₀ r) = poissonMean μ₀ r :=
  integral_id_poissonCompletionLaw hμ₀ hr

/-- Law of the normalized completion time `W = T / E[T]` under Poisson resetting at rate `r`. -/
def normalizedPoissonLaw (μ₀ : Measure ℝ) (r : ℝ) : Measure ℝ :=
  (poissonCompletionLaw μ₀ r).map (fun t ↦ t / poissonMean μ₀ r)

/-- Unapplied defining equation for `normalizedPoissonLaw`. -/
theorem normalizedPoissonLaw_def :
    normalizedPoissonLaw = fun (μ₀ : Measure ℝ) (r : ℝ) ↦
      (poissonCompletionLaw μ₀ r).map (fun t ↦ t / poissonMean μ₀ r) := by rfl

@[simp] theorem normalizedPoissonLaw_apply (μ₀ : Measure ℝ) (r : ℝ) :
    normalizedPoissonLaw μ₀ r =
      (poissonCompletionLaw μ₀ r).map (fun t ↦ t / poissonMean μ₀ r) := by rfl

/-- `normalizedPoissonLaw μ₀ r` is a probability measure for any positive probability law `μ₀`. -/
theorem isProbabilityMeasure_normalizedPoissonLaw {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (normalizedPoissonLaw μ₀ r) := by
  let _ := isProbabilityMeasure_poissonCompletionLaw hμ₀ hr
  rw [normalizedPoissonLaw_apply]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- `normalizedPoissonLaw μ₀ r` puts zero mass on `(-∞, 0]`. -/
theorem normalizedPoissonLaw_Iic_zero {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) :
    normalizedPoissonLaw μ₀ r (Iic 0) = 0 := by
  have hμ := poissonMean_pos hμ₀ hr
  rw [normalizedPoissonLaw_apply, Measure.map_apply (by fun_prop) measurableSet_Iic]
  have hpre : (fun t : ℝ ↦ t / poissonMean μ₀ r) ⁻¹' Iic 0 = Iic 0 := by
    ext t; simp only [mem_preimage, mem_Iic]
    exact ⟨fun ht ↦ by
      have hm := mul_nonpos_of_nonpos_of_nonneg ht hμ.le
      rwa [div_mul_cancel₀ _ hμ.ne'] at hm, fun ht ↦ div_nonpos_of_nonpos_of_nonneg ht hμ.le⟩
  rw [hpre, poissonCompletionLaw_Iic_zero hμ₀ hr]

/-- `normalizedPoissonLaw μ₀ r` puts zero mass on `(-∞, 0)`. -/
theorem normalizedPoissonLaw_Iio_zero {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) :
    normalizedPoissonLaw μ₀ r (Iio 0) = 0 :=
  measure_Iio_zero_of_measure_Iic_zero (normalizedPoissonLaw_Iic_zero hμ₀ hr)

/-- `normalizedPoissonLaw μ₀ r` is almost everywhere nonnegative. -/
theorem ae_nonneg_normalizedPoissonLaw {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ w ∂(normalizedPoissonLaw μ₀ r), 0 ≤ w :=
  (measure_Iic_zero_eq_zero_iff.mp (normalizedPoissonLaw_Iic_zero hμ₀ hr)).mono fun _ hw ↦ hw.le

/-- **Remark 5.13**: when the base distribution `μ₀` is continuous
(`NullSingletonClass μ₀`), `normalizedPoissonLaw μ₀ r` is atomless, so its CDF has no jumps. -/
theorem nullSingletonClass_normalizedPoissonLaw {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    [NullSingletonClass μ₀] (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) :
    NullSingletonClass (normalizedPoissonLaw μ₀ r) := by
  let _ := nullSingletonClass_poissonCompletionLaw hμ₀ hr
  have hμ := poissonMean_ne_zero hμ₀ hr
  refine ⟨fun c ↦ ?_⟩
  rw [normalizedPoissonLaw_apply, Measure.map_apply (by fun_prop) (measurableSet_singleton c)]
  have hpre : (fun t : ℝ ↦ t / poissonMean μ₀ r) ⁻¹' ({c} : Set ℝ) =
      {c * poissonMean μ₀ r} := by ext t; simp only [mem_preimage, mem_singleton_iff, div_eq_iff hμ]
  rw [hpre, measure_singleton]

/-- Unit-mean normalization `E[W] = 1` under `normalizedPoissonLaw μ₀ r`. -/
theorem integral_id_normalizedPoissonLaw_eq_one {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) :
    ∫ w, w ∂(normalizedPoissonLaw μ₀ r) = 1 := by
  rw [normalizedPoissonLaw_apply,
    integral_map (f := fun w : ℝ ↦ w) (by fun_prop) continuous_id.aestronglyMeasurable]
  simp only [integral_div, integral_id_poissonCompletionLaw_eq_poissonMean hμ₀ hr,
    div_self (poissonMean_ne_zero hμ₀ hr)]

/-- Laplace transform scaling identity `f̂_W(θ) = f̂_T(θ / μ)` for `normalizedPoissonLaw μ₀ r`. -/
theorem contLaplace_normalizedPoissonLaw (μ₀ : Measure ℝ) (r θ : ℝ) :
    contLaplace (normalizedPoissonLaw μ₀ r) θ =
      contLaplace (poissonCompletionLaw μ₀ r) (θ / poissonMean μ₀ r) := by
  rw [contLaplace_def, normalizedPoissonLaw_apply,
    integral_map (by fun_prop) (by fun_prop), contLaplace_def]
  exact integral_congr_ae (ae_of_all _ fun t ↦ congrArg Real.exp (by ring))

/-- Continuous-time perturbation parameter `α = (p + r * D₁) / (1 - p)`. -/
def contAlpha (μ₀ : Measure ℝ) (r : ℝ) : ℝ :=
  (poissonSuccessProb μ₀ r + r * contJet μ₀ r 1) / (1 - poissonSuccessProb μ₀ r)

/-- Unapplied defining equation for `contAlpha`. -/
theorem contAlpha_def :
    contAlpha = fun (μ₀ : Measure ℝ) (r : ℝ) ↦
      (poissonSuccessProb μ₀ r + r * contJet μ₀ r 1) / (1 - poissonSuccessProb μ₀ r) := by rfl

@[simp] theorem contAlpha_apply (μ₀ : Measure ℝ) (r : ℝ) :
    contAlpha μ₀ r =
      (poissonSuccessProb μ₀ r + r * contJet μ₀ r 1) / (1 - poissonSuccessProb μ₀ r) := by rfl

/-- Companion denominator parameter `β = (1 + r * D₁) / (1 - p)`. -/
def contBeta (μ₀ : Measure ℝ) (r : ℝ) : ℝ :=
  (1 + r * contJet μ₀ r 1) / (1 - poissonSuccessProb μ₀ r)

/-- Unapplied defining equation for `contBeta`. -/
theorem contBeta_def :
    contBeta = fun (μ₀ : Measure ℝ) (r : ℝ) ↦
      (1 + r * contJet μ₀ r 1) / (1 - poissonSuccessProb μ₀ r) := by rfl

@[simp] theorem contBeta_apply (μ₀ : Measure ℝ) (r : ℝ) :
    contBeta μ₀ r =
      (1 + r * contJet μ₀ r 1) / (1 - poissonSuccessProb μ₀ r) := by rfl

/-- Integral representation `D₁ = -∫ x, x * exp(-r * x) ∂μ₀` and strict negativity `D₁ < 0`. -/
theorem contJet_one_eq_and_neg {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) :
    contJet μ₀ r 1 = -∫ x, x * Real.exp (-r * x) ∂μ₀ ∧ contJet μ₀ r 1 < 0 := by
  have hd : contJet μ₀ r 1 = -∫ x, x * Real.exp (-r * x) ∂μ₀ := by
    rw [contJet_apply, iteratedDeriv_one,
      (hasDerivAt_contLaplace (measure_Iio_zero_of_measure_Iic_zero hμ₀) hr).deriv,
      ← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  refine ⟨hd, ?_⟩
  rw [hd, Left.neg_neg_iff, ← Measure.restrict_univ (μ := μ₀),
    setIntegral_pos_iff_support_of_nonneg_ae]
  · have h1 : μ₀ (Ioi 0) = 1 := by
      rw [← Measure.restrict_apply_univ,
        Measure.restrict_eq_self_of_ae_mem (measure_Iic_zero_eq_zero_iff.mp hμ₀), measure_univ]
    exact (h1 ▸ zero_lt_one).trans_le (measure_mono fun x hx ↦
      ⟨mul_ne_zero (mem_Ioi.mp hx).ne' (Real.exp_pos _).ne', trivial⟩)
  · rw [Measure.restrict_univ]
    filter_upwards [measure_Iic_zero_eq_zero_iff.mp hμ₀] with x hx
    exact mul_nonneg hx.le (Real.exp_pos _).le
  · simpa only [pow_one] using
      (integrable_pow_mul_exp_neg_of_pos (measure_Iio_zero_of_measure_Iic_zero hμ₀) hr 1)
        |>.integrableOn

/-- Algebraic fundamental identity `1 + α - β = 0` whenever `poissonSuccessProb μ₀ r ≠ 1`. -/
theorem contAlpha_fundamental_identity_of_ne_one {μ₀ : Measure ℝ} {r : ℝ}
    (hp : poissonSuccessProb μ₀ r ≠ 1) :
    1 + contAlpha μ₀ r - contBeta μ₀ r = 0 := by
  have h1p : 1 - poissonSuccessProb μ₀ r ≠ 0 := sub_ne_zero.mpr hp.symm
  rw [contAlpha_apply, contBeta_apply]; field_simp; ring

/-- **Fundamental Perturbation Identity**: `1 + α - β = 0`. -/
theorem contAlpha_fundamental_identity {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) :
    1 + contAlpha μ₀ r - contBeta μ₀ r = 0 :=
  contAlpha_fundamental_identity_of_ne_one (poissonSuccessProb_mem_Ioo hμ₀ hr).2.ne

/-- Equivalent form `β = 1 + α` of `\label{lem:ct-identity}`. -/
theorem contBeta_eq_one_add_contAlpha {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) :
    contBeta μ₀ r = 1 + contAlpha μ₀ r := by
  linarith [contAlpha_fundamental_identity hμ₀ hr]

/-- **Successful-Attempt Mean Ratio**:
`b / μ = -r * D₁ / (1 - p) = p / (1 - p) - α`. -/
theorem poissonSuccMean_div_poissonMean {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) :
    (∫ b, b ∂(poissonSuccLaw μ₀ r)) / poissonMean μ₀ r =
        -r * contJet μ₀ r 1 / (1 - poissonSuccessProb μ₀ r) ∧
      (∫ b, b ∂(poissonSuccLaw μ₀ r)) / poissonMean μ₀ r =
        poissonSuccessProb μ₀ r / (1 - poissonSuccessProb μ₀ r) - contAlpha μ₀ r := by
  have hp := poissonSuccessProb_mem_Ioo hμ₀ hr
  have hp0 : poissonSuccessProb μ₀ r ≠ 0 := hp.1.ne'
  have hp1 : 1 - poissonSuccessProb μ₀ r ≠ 0 := (sub_pos.mpr hp.2).ne'
  have hr0 : r ≠ 0 := hr.ne'
  have h1 : (∫ b, b ∂(poissonSuccLaw μ₀ r)) / poissonMean μ₀ r =
      -r * contJet μ₀ r 1 / (1 - poissonSuccessProb μ₀ r) := by
    rw [integral_id_poissonSuccLaw hμ₀ hr, poissonMean_apply, contJet_apply, iteratedDeriv_one]
    field_simp
  exact ⟨h1, by rw [h1, contAlpha_apply]; field_simp; ring⟩

private lemma pow_mul_exp_neg_le {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) {k : ℕ} (hk : 1 ≤ k) :
    x ^ k * Real.exp (-r * x) ≤ ((k : ℝ) / (Real.exp 1 * r)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hr_ne : r ≠ 0 := hr.ne'
  have hexp1_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  let u := r * x / (k : ℝ)
  have hpow : u ^ k ≤ (Real.exp (u - 1)) ^ k :=
    pow_le_pow_left₀ (by dsimp [u]; positivity) (by linarith [Real.add_one_le_exp (u - 1)]) k
  have hexp_pow : (Real.exp (u - 1)) ^ k = Real.exp (-(k : ℝ)) * Real.exp (r * x) := by
    rw [← Real.exp_nat_mul]
    have hmul : (k : ℝ) * (u - 1) = -(k : ℝ) + r * x := by dsimp [u]; field_simp; ring
    rw [hmul, Real.exp_add]
  rw [hexp_pow] at hpow
  have hmul : u ^ k * Real.exp (-r * x) ≤ Real.exp (-(k : ℝ)) :=
    (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans_eq
      (by rw [mul_assoc, ← Real.exp_add]; ring_nf; rw [Real.exp_zero, mul_one])
  have hbase : ((k : ℝ) / r) * u = x := by dsimp [u]; field_simp
  have hexp_inv : Real.exp (-(k : ℝ)) = (Real.exp 1)⁻¹ ^ k := by
    rw [inv_pow, ← Real.exp_nat_mul, mul_one, Real.exp_neg]
  have hrew : x ^ k * Real.exp (-r * x) = ((k : ℝ) / r) ^ k * (u ^ k * Real.exp (-r * x)) := by
    rw [← hbase, mul_pow, mul_assoc]
  rw [hrew]
  calc ((k : ℝ) / r) ^ k * (u ^ k * Real.exp (-r * x))
      ≤ ((k : ℝ) / r) ^ k * Real.exp (-(k : ℝ)) := mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = ((k : ℝ) / (Real.exp 1 * r)) ^ k := by rw [hexp_inv, ← mul_pow]; congr 1; field_simp

/-- **Uniform Jet Bound**: for any positive probability law `μ₀`,
`r > 0`, and `k ≥ 1`, `|contJet μ₀ r k| = ∫ x, x ^ k * exp(-r * x) ∂μ₀ ≤ (k / (e * r)) ^ k`. -/
theorem abs_contJet_le {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : 1 ≤ k) :
    |contJet μ₀ r k| = ∫ x, x ^ k * Real.exp (-r * x) ∂μ₀ ∧
      |contJet μ₀ r k| ≤ ((k : ℝ) / (Real.exp 1 * r)) ^ k := by
  have hint := integrable_pow_mul_exp_neg_of_pos (measure_Iio_zero_of_measure_Iic_zero hμ₀) hr k
  have hnn : 0 ≤ ∫ x, x ^ k * Real.exp (-r * x) ∂μ₀ :=
    integral_nonneg_of_ae ((measure_Iic_zero_eq_zero_iff.mp hμ₀).mono fun x hx ↦
      mul_nonneg (pow_nonneg hx.le k) (Real.exp_pos _).le)
  have heq : contJet μ₀ r k = (-1 : ℝ) ^ k * ∫ x, x ^ k * Real.exp (-r * x) ∂μ₀ := by
    rw [contJet_apply, iteratedDeriv_contLaplace (measure_Iio_zero_of_measure_Iic_zero hμ₀) hr k,
      ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [← mul_assoc, ← mul_pow]; ring)
  have habs : |contJet μ₀ r k| = ∫ x, x ^ k * Real.exp (-r * x) ∂μ₀ := by
    rw [heq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hnn]
  refine ⟨habs, ?_⟩
  rw [habs]
  let M := ((k : ℝ) / (Real.exp 1 * r)) ^ k
  have hle : ∀ᵐ x ∂μ₀, x ^ k * Real.exp (-r * x) ≤ M :=
    (measure_Iic_zero_eq_zero_iff.mp hμ₀).mono fun x hx ↦ pow_mul_exp_neg_le hr hx.le hk
  exact (integral_mono_ae hint (integrable_const M) hle).trans_eq
    (by rw [integral_const, probReal_univ, one_smul])

/-- Concavity/Jensen bound `0 ≤ -r * D₁ ≤ -p * ln p` from `Y = exp(-r * T₀) ∈ (0, 1]`
(`Lemma 5.10`). -/
theorem neg_mul_contJet_one_bounds {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) :
    0 ≤ -r * contJet μ₀ r 1 ∧
      -r * contJet μ₀ r 1 ≤
        -poissonSuccessProb μ₀ r * Real.log (poissonSuccessProb μ₀ r) := by
  have hp := poissonSuccessProb_mem_Ioo hμ₀ hr
  have hd_neg := (contJet_one_eq_and_neg hμ₀ hr).2
  refine ⟨by nlinarith, ?_⟩
  set p := poissonSuccessProb μ₀ r
  let c₀ := -p * Real.log p
  let c₁ := 1 + Real.log p
  have hint_y := integrable_exp_neg_mul_of_nonneg
    (measure_Iio_zero_of_measure_Iic_zero hμ₀) hr.le
  have hint_xy : Integrable (fun x ↦ (r * x) * Real.exp (-r * x)) μ₀ :=
    ((integrable_pow_mul_exp_neg_of_pos (measure_Iio_zero_of_measure_Iic_zero hμ₀) hr 1).const_mul
      r).congr (ae_of_all _ fun x ↦ by dsimp only; rw [pow_one, mul_assoc])
  have hpt : ∀ x : ℝ, (r * x) * Real.exp (-r * x) ≤ c₀ - c₁ * (Real.exp (-r * x) - p) := fun x ↦ by
    let y := Real.exp (-r * x)
    have hy : 0 < y := Real.exp_pos _
    have hlog_div : Real.log p - Real.log y ≤ p / y - 1 := by
      rw [← Real.log_div hp.1.ne' hy.ne']
      exact Real.log_le_sub_one_of_pos (div_pos hp.1 hy)
    have hmul := mul_le_mul_of_nonneg_left hlog_div hy.le
    have hrhs : y * (p / y - 1) = p - y := by field_simp [hy.ne']
    rw [hrhs, show Real.log y = -r * x from Real.log_exp (-r * x)] at hmul
    dsimp [c₀, c₁, y] at hmul ⊢; linarith
  let grhs : ℝ → ℝ := fun x ↦ c₁ * (Real.exp (-r * x) - p)
  have hgrhs_int : Integrable grhs μ₀ := (hint_y.sub (integrable_const p)).const_mul c₁
  have hint_le := integral_mono hint_xy ((integrable_const c₀).sub hgrhs_int) hpt
  change ∫ x, (r * x) * Real.exp (-r * x) ∂μ₀ ≤ ∫ x, (c₀ - grhs x) ∂μ₀ at hint_le
  have hlhs : ∫ x, (r * x) * Real.exp (-r * x) ∂μ₀ = -r * contJet μ₀ r 1 := by
    have h1 : -r * contJet μ₀ r 1 = r * ∫ x, x * Real.exp (-r * x) ∂μ₀ := by
      rw [(contJet_one_eq_and_neg hμ₀ hr).1]; ring
    rw [h1, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  have hrhs : ∫ x, (c₀ - grhs x) ∂μ₀ = c₀ := by
    rw [integral_sub (integrable_const c₀) hgrhs_int, integral_const, probReal_univ, one_smul]
    dsimp only [grhs]
    rw [integral_const_mul, integral_sub hint_y (integrable_const p), integral_const,
      probReal_univ, one_smul, ← contLaplace_def, ← poissonSuccessProb_apply]
    change c₀ - c₁ * (p - p) = c₀; ring
  rwa [hlhs, hrhs] at hint_le

/-- **Lemma 5.10**: for `r > 0` and `poissonSuccessProb μ₀ r ≤ 1 / 2`,
`|contAlpha μ₀ r| ≤ 2 * p * (1 + |ln p|)` and `|contAlpha μ₀ r| = O(p |ln p|)`. -/
theorem abs_contAlpha_le {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r)
    (hp_half : poissonSuccessProb μ₀ r ≤ 1 / 2) :
    |contAlpha μ₀ r| ≤
        2 * poissonSuccessProb μ₀ r * (1 + |Real.log (poissonSuccessProb μ₀ r)|) ∧
      |contAlpha μ₀ r| ≤
        2 * (1 + 1 / Real.log 2) * poissonSuccessProb μ₀ r *
          |Real.log (poissonSuccessProb μ₀ r)| := by
  have hp := poissonSuccessProb_mem_Ioo hμ₀ hr
  set p := poissonSuccessProb μ₀ r
  have hp_pos : 0 < p := hp.1
  have hp1_pos : 0 < 1 - p := by linarith [hp.2]
  obtain ⟨hd_nn, hd_ub⟩ := neg_mul_contJet_one_bounds hμ₀ hr
  have habs_log : |Real.log p| = -Real.log p := abs_of_neg (Real.log_neg hp.1 hp.2)
  have hnum : |p + r * contJet μ₀ r 1| ≤ p * (1 + |Real.log p|) := by
    rw [show p + r * contJet μ₀ r 1 = p - (-r * contJet μ₀ r 1) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos hp_pos, abs_of_nonneg hd_nn]
    exact (add_le_add le_rfl hd_ub).trans_eq (by rw [habs_log]; ring)
  have hb1 : |contAlpha μ₀ r| ≤ 2 * p * (1 + |Real.log p|) := by
    rw [contAlpha_apply, abs_div, abs_of_pos hp1_pos, div_le_iff₀ hp1_pos]
    calc |p + r * contJet μ₀ r 1| ≤ p * (1 + |Real.log p|) := hnum
      _ = (2 * p * (1 + |Real.log p|)) * (1 / 2 : ℝ) := by ring
      _ ≤ (2 * p * (1 + |Real.log p|)) * (1 - p) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine ⟨hb1, ?_⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogp_le : Real.log p ≤ -Real.log 2 := by
    have h1 := Real.log_le_log hp_pos hp_half
    rwa [Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub] at h1
  have h1_le : 1 ≤ (1 / Real.log 2) * |Real.log p| := by
    have hge : Real.log 2 ≤ |Real.log p| := by rw [habs_log]; linarith
    exact ((one_le_div hlog2_pos).mpr hge).trans_eq (by ring)
  exact hb1.trans ((mul_le_mul_of_nonneg_left (add_le_add h1_le le_rfl) (by positivity)).trans_eq
    (by ring))

private lemma abs_contAlpha_le_six_sqrt {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r)
    (hp_half : poissonSuccessProb μ₀ r ≤ 1 / 2) :
    |contAlpha μ₀ r| ≤ 6 * Real.sqrt (poissonSuccessProb μ₀ r) := by
  have hp := poissonSuccessProb_mem_Ioo hμ₀ hr
  set p := poissonSuccessProb μ₀ r
  have hp_pos : 0 < p := hp.1
  have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hp_le_sqrt : p ≤ Real.sqrt p := by
    calc p = Real.sqrt p * Real.sqrt p := (Real.mul_self_sqrt hp_pos.le).symm
      _ ≤ 1 * Real.sqrt p := mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr hp.2.le) hsqrt_pos.le
      _ = Real.sqrt p := one_mul _
  have hplog_le : p * |Real.log p| ≤ 2 * Real.sqrt p := by
    rw [abs_of_neg (Real.log_neg hp_pos hp.2)]
    have hlog_inv : -Real.log p = 2 * Real.log (1 / Real.sqrt p) := by
      rw [Real.log_div one_ne_zero hsqrt_pos.ne', Real.log_one, zero_sub,
        Real.log_sqrt hp_pos.le]; ring
    have hle : Real.log (1 / Real.sqrt p) ≤ 1 / Real.sqrt p := by
      linarith [Real.log_le_sub_one_of_pos (div_pos one_pos hsqrt_pos)]
    calc p * (-Real.log p) = 2 * p * Real.log (1 / Real.sqrt p) := by rw [hlog_inv]; ring
      _ ≤ 2 * p * (1 / Real.sqrt p) := by gcongr
      _ = 2 * Real.sqrt p := by
            have hsq := Real.mul_self_sqrt hp_pos.le
            field_simp [hsqrt_pos.ne']; linarith
  linarith [(abs_contAlpha_le hμ₀ hr hp_half).1]

/-- **Lemma 5.10 (`α → 0` as `p → 0`)**: along any filter `l`, if
`μ₀ i (Iic 0) = 0` eventually and `poissonSuccessProb (μ₀ i) r → 0`, then `contAlpha (μ₀ i) r → 0`.
-/
theorem tendsto_contAlpha_zero {ι : Type*} {l : Filter ι} {μ₀ : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ₀ i)] {r : ℝ} (hr : 0 < r)
    (hμ₀ : ∀ᶠ i in l, (μ₀ i) (Iic 0) = 0)
    (hp : Tendsto (fun i ↦ poissonSuccessProb (μ₀ i) r) l (𝓝 0)) :
    Tendsto (fun i ↦ contAlpha (μ₀ i) r) l (𝓝 0) := by
  have hp_half : ∀ᶠ i in l, poissonSuccessProb (μ₀ i) r ≤ 1 / 2 :=
    hp.eventually (ge_mem_nhds (by norm_num))
  have hsqrt : Tendsto (fun i ↦ 6 * Real.sqrt (poissonSuccessProb (μ₀ i) r)) l (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hp).const_mul 6
  refine squeeze_zero_norm' ?_ hsqrt
  filter_upwards [hμ₀, hp_half] with i hi0 hi_half
  simpa only [Real.norm_eq_abs] using abs_contAlpha_le_six_sqrt hi0 hr hi_half

/-! ### 2. Repaired Theorem 5.9 (Continuous-Time Laplace Expansion) and Exponential Limit -/

private lemma exp_neg_sub_linear_bounds {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.exp (-x) - (1 - x) ∧ Real.exp (-x) - (1 - x) ≤ x ^ 2 / 2 := by
  refine ⟨by linarith [Real.add_one_le_exp (-x)], ?_⟩
  let f : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - (Real.exp (-t) - (1 - t))
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (t + Real.exp (-t) - 1) t := fun t ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) ((2 : ℝ) * t ^ (2 - 1) / 2) t :=
      (hasDerivAt_pow 2 t).div_const (2 : ℝ)
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (Real.exp (-t) * (-1 : ℝ)) t :=
      (hasDerivAt_id' t).neg.exp
    have h3 : HasDerivAt (fun u : ℝ ↦ 1 - u) ((0 : ℝ) - 1) t :=
      (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)
    exact (h1.sub (h2.sub h3)).congr_deriv (by ring)
  have hf_mono : Monotone f := monotone_of_deriv_nonneg
    (fun t ↦ (hf_deriv t).differentiableAt) fun t ↦ by
      rw [(hf_deriv t).deriv]; linarith [Real.add_one_le_exp (-t)]
  have hf0 : f 0 ≤ f x := hf_mono hx
  dsimp [f] at hf0; linarith [Real.exp_zero]

/-- Second-order Taylor remainder bound for `contLaplace μ₀ (r + ε)` around `r > 0` (`ε ≥ 0`). -/
theorem contLaplace_add_sub_linear_bounds {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r ε : ℝ} (hr : 0 < r) (hε : 0 ≤ ε) :
    0 ≤ contLaplace μ₀ (r + ε) - (poissonSuccessProb μ₀ r + contJet μ₀ r 1 * ε) ∧
      contLaplace μ₀ (r + ε) - (poissonSuccessProb μ₀ r + contJet μ₀ r 1 * ε) ≤
        2 / (Real.exp 1 * r) ^ 2 * ε ^ 2 := by
  have hio := measure_Iio_zero_of_measure_Iic_zero hμ₀
  have hint_re := integrable_exp_neg_mul_of_nonneg hio (by linarith : 0 ≤ r + ε)
  have hint_r := integrable_exp_neg_mul_of_nonneg hio hr.le
  have hint_1 : Integrable (fun x ↦ (-x * Real.exp (-r * x)) * ε) μ₀ :=
    (((integrable_pow_mul_exp_neg_of_pos hio hr 1).neg).mul_const ε).congr
      (ae_of_all _ fun x ↦ by simp [Pi.neg_apply])
  have hdiff : contLaplace μ₀ (r + ε) - (poissonSuccessProb μ₀ r + contJet μ₀ r 1 * ε) =
      ∫ x, (Real.exp (-(r + ε) * x) -
        (Real.exp (-r * x) + (-x * Real.exp (-r * x)) * ε)) ∂μ₀ := by
    have hs1 := integral_sub hint_re (hint_r.add hint_1)
    have hs2 := integral_add hint_r hint_1
    dsimp only [Pi.sub_apply, Pi.add_apply] at hs1 hs2
    have h1_val : ∫ x, (-x * Real.exp (-r * x)) * ε ∂μ₀ = contJet μ₀ r 1 * ε := by
      rw [integral_mul_const, (contJet_one_eq_and_neg hμ₀ hr).1, ← integral_neg]
      congr 1; exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    rw [hs1, hs2, h1_val, contLaplace_def, poissonSuccessProb_apply, contLaplace_def]
  have hpt : ∀ x : ℝ, Real.exp (-(r + ε) * x) -
      (Real.exp (-r * x) + (-x * Real.exp (-r * x)) * ε) =
      Real.exp (-r * x) * (Real.exp (-(ε * x)) - (1 - ε * x)) := fun x ↦ by
    rw [show Real.exp (-(r + ε) * x) = Real.exp (-r * x) * Real.exp (-(ε * x)) by
      rw [← Real.exp_add]; congr 1; ring]; ring
  rw [hdiff]
  refine ⟨integral_nonneg_of_ae ((measure_Iic_zero_eq_zero_iff.mp hμ₀).mono fun x hx ↦ by
      dsimp only [Pi.zero_apply]; rw [hpt x]
      exact mul_nonneg (Real.exp_pos _).le (exp_neg_sub_linear_bounds (mul_nonneg hε hx.le)).1), ?_⟩
  have hjet2 := abs_contJet_le hμ₀ hr (k := 2) (by norm_num)
  have hint_2 := integrable_pow_mul_exp_neg_of_pos hio hr 2
  have hdom : ∀ᵐ x ∂μ₀,
      Real.exp (-(r + ε) * x) - (Real.exp (-r * x) + (-x * Real.exp (-r * x)) * ε) ≤
        (ε ^ 2 / 2) * (x ^ 2 * Real.exp (-r * x)) :=
    (measure_Iic_zero_eq_zero_iff.mp hμ₀).mono fun x hx ↦ by
      rw [hpt x]
      exact (mul_le_mul_of_nonneg_left (exp_neg_sub_linear_bounds (mul_nonneg hε hx.le)).2
        (Real.exp_pos _).le).trans_eq (by ring)
  calc (∫ x, (Real.exp (-(r + ε) * x) -
        (Real.exp (-r * x) + (-x * Real.exp (-r * x)) * ε)) ∂μ₀)
      ≤ ∫ x, (ε ^ 2 / 2) * (x ^ 2 * Real.exp (-r * x)) ∂μ₀ :=
        integral_mono_ae (hint_re.sub (hint_r.add hint_1)) (hint_2.const_mul _) hdom
    _ = (ε ^ 2 / 2) * |contJet μ₀ r 2| := by rw [integral_const_mul, hjet2.1]
    _ ≤ (ε ^ 2 / 2) * (((2 : ℝ) / (Real.exp 1 * r)) ^ 2) :=
        mul_le_mul_of_nonneg_left hjet2.2 (by positivity)
    _ = 2 / (Real.exp 1 * r) ^ 2 * ε ^ 2 := by ring

private lemma cont_laplace_ratio_bound {α θ p K R_N R_D : ℝ}
    (hθ : 0 < θ) (hp : 0 ≤ p) (hK : 0 ≤ K) (hα : |α| ≤ 1 / 4)
    (hRN : |R_N| ≤ K * p * θ ^ 2) (hRD : |R_D| ≤ K * p * θ ^ 2)
    (hRD_lin : |R_D| ≤ (1 / 4 : ℝ) * (1 + θ)) :
    |(1 + α * θ + R_N) / (1 + (1 + α) * θ + R_D) - 1 / (1 + θ) - α * θ ^ 2 / (1 + θ) ^ 2| ≤
      2 * (|α| ^ 2 * θ ^ 3 / (1 + θ) ^ 3) + (4 * K) * (p * θ ^ 2 / (1 + θ)) := by
  set D_star := 1 + (1 + α) * θ + R_D with hD_def
  have h1θ : 0 < 1 + θ := by linarith
  have h1θ_ne : 1 + θ ≠ 0 := h1θ.ne'
  have hD_ge : (1 / 2 : ℝ) * (1 + θ) ≤ D_star := by
    have hα1 : -(1 / 4 : ℝ) * θ ≤ α * θ := by nlinarith [(abs_le.mp hα).1]
    rw [hD_def]; linarith [(abs_le.mp hRD_lin).1]
  have hD_pos : 0 < D_star := by linarith
  have hD_ne : D_star ≠ 0 := hD_pos.ne'
  have halg : (1 + α * θ + R_N) / D_star - 1 / (1 + θ) - α * θ ^ 2 / (1 + θ) ^ 2 =
      -(α ^ 2 * θ ^ 3) / (D_star * (1 + θ) ^ 2) +
        ((1 + θ) ^ 2 * R_N - (1 + θ + α * θ ^ 2) * R_D) / (D_star * (1 + θ) ^ 2) := by
    field_simp; rw [hD_def]; ring
  rw [halg]
  have hden_ge : (1 / 2 : ℝ) * (1 + θ) ^ 3 ≤ D_star * (1 + θ) ^ 2 := by
    calc (1 / 2 : ℝ) * (1 + θ) ^ 3 = ((1 / 2 : ℝ) * (1 + θ)) * (1 + θ) ^ 2 := by ring
      _ ≤ D_star * (1 + θ) ^ 2 := mul_le_mul_of_nonneg_right hD_ge (sq_nonneg _)
  have hden_pos : 0 < D_star * (1 + θ) ^ 2 := mul_pos hD_pos (sq_pos_of_pos h1θ)
  have ht1 : |-(α ^ 2 * θ ^ 3) / (D_star * (1 + θ) ^ 2)| ≤
      2 * (|α| ^ 2 * θ ^ 3 / (1 + θ) ^ 3) := by
    rw [abs_div, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg α), abs_of_pos (pow_pos hθ 3),
      abs_of_pos hden_pos, ← sq_abs, div_le_iff₀ hden_pos]
    calc |α| ^ 2 * θ ^ 3 = (2 * (|α| ^ 2 * θ ^ 3 / (1 + θ) ^ 3)) * ((1 / 2 : ℝ) * (1 + θ) ^ 3) := by
          field_simp
      _ ≤ (2 * (|α| ^ 2 * θ ^ 3 / (1 + θ) ^ 3)) * (D_star * (1 + θ) ^ 2) :=
          mul_le_mul_of_nonneg_left hden_ge (by positivity)
  have ht2 : |((1 + θ) ^ 2 * R_N - (1 + θ + α * θ ^ 2) * R_D) / (D_star * (1 + θ) ^ 2)| ≤
      (4 * K) * (p * θ ^ 2 / (1 + θ)) := by
    have hcoeff : |1 + θ + α * θ ^ 2| ≤ (1 + θ) ^ 2 := by
      have h1 := abs_add_le (1 + θ) (α * θ ^ 2)
      rw [abs_of_pos h1θ, abs_mul, abs_of_pos (sq_pos_of_pos hθ)] at h1
      nlinarith [hα, sq_nonneg θ]
    have hnum : |(1 + θ) ^ 2 * R_N - (1 + θ + α * θ ^ 2) * R_D| ≤
        2 * (1 + θ) ^ 2 * (K * p * θ ^ 2) := by
      calc |(1 + θ) ^ 2 * R_N - (1 + θ + α * θ ^ 2) * R_D|
          ≤ |(1 + θ) ^ 2 * R_N| + |(1 + θ + α * θ ^ 2) * R_D| := abs_sub _ _
        _ = (1 + θ) ^ 2 * |R_N| + |1 + θ + α * θ ^ 2| * |R_D| := by
              rw [abs_mul, abs_of_pos (sq_pos_of_pos h1θ), abs_mul]
        _ ≤ (1 + θ) ^ 2 * (K * p * θ ^ 2) + (1 + θ) ^ 2 * (K * p * θ ^ 2) := by gcongr
        _ = 2 * (1 + θ) ^ 2 * (K * p * θ ^ 2) := by ring
    rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    calc |(1 + θ) ^ 2 * R_N - (1 + θ + α * θ ^ 2) * R_D|
        ≤ 2 * (1 + θ) ^ 2 * (K * p * θ ^ 2) := hnum
      _ = ((4 * K) * (p * θ ^ 2 / (1 + θ))) * ((1 / 2 : ℝ) * (1 + θ) ^ 3) := by field_simp; ring
      _ ≤ ((4 * K) * (p * θ ^ 2 / (1 + θ))) * (D_star * (1 + θ) ^ 2) :=
            mul_le_mul_of_nonneg_left hden_ge (by positivity)
  exact (abs_add_le _ _).trans (add_le_add ht1 ht2)

/-- **Repaired Theorem 5.9 (Continuous-Time Laplace Expansion)**. For every fixed `r > 0`, there
exist `p₀ ∈ (0, 1)`, `ε₀ > 0`,
`C₁ > 0`, and `C₂ > 0` (depending only on `r`) such that for every positive probability measure
`μ₀` (`μ₀ (Iic 0) = 0`) with `poissonSuccessProb μ₀ r ≤ p₀` and every `θ > 0` with
`θ * r * poissonSuccessProb μ₀ r / (1 - poissonSuccessProb μ₀ r) ≤ ε₀`,
`|f̂_W(θ) - 1 / (1 + θ) - α θ^2 / (1 + θ)^2| ≤ C₁ |α|^2 θ^3 / (1 + θ)^3 + C₂ p θ^2 / (1 + θ)`. -/
theorem contLaplace_normalizedPoissonLaw_expansion {r : ℝ} (hr : 0 < r) :
    ∃ p₀ ∈ Ioo (0 : ℝ) 1, ∃ ε₀ > 0, ∃ C₁ > 0, ∃ C₂ > 0,
      ∀ (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀],
        μ₀ (Iic 0) = 0 → poissonSuccessProb μ₀ r ≤ p₀ → ∀ θ : ℝ, 0 < θ →
          θ * r * poissonSuccessProb μ₀ r / (1 - poissonSuccessProb μ₀ r) ≤ ε₀ →
          |contLaplace (normalizedPoissonLaw μ₀ r) θ - 1 / (1 + θ) -
              contAlpha μ₀ r * θ ^ 2 / (1 + θ) ^ 2| ≤
            C₁ * (|contAlpha μ₀ r| ^ 2 * θ ^ 3 / (1 + θ) ^ 3) +
              C₂ * (poissonSuccessProb μ₀ r * θ ^ 2 / (1 + θ)) := by
  let C_raw := 1 / (Real.exp 1 * r) + 4 * r / (Real.exp 1 * r) ^ 2
  have hCraw_pos : 0 < C_raw := by dsimp [C_raw]; positivity
  let K_r := 4 * r * C_raw
  have hKr_pos : 0 < K_r := by dsimp [K_r]; positivity
  let p₀ : ℝ := (1 / 24 : ℝ) ^ 2
  let ε₀ : ℝ := min r (r / (4 * K_r))
  refine ⟨p₀, ⟨by norm_num, by norm_num⟩, ε₀, lt_min hr (by positivity),
    2, by norm_num, 4 * K_r, by positivity, ?_⟩
  intro μ₀ _ hμ₀ hp_le θ hθ hε_le
  have hp_mem := poissonSuccessProb_mem_Ioo hμ₀ hr
  have hp_pos : 0 < poissonSuccessProb μ₀ r := hp_mem.1
  have hp_ne : poissonSuccessProb μ₀ r ≠ 0 := hp_pos.ne'
  have hr_ne : r ≠ 0 := hr.ne'
  have hp_half : poissonSuccessProb μ₀ r ≤ 1 / 2 := hp_le.trans (by norm_num)
  have hp1_pos : 0 < 1 - poissonSuccessProb μ₀ r := by linarith [hp_mem.2]
  have hp1_ne : 1 - poissonSuccessProb μ₀ r ≠ 0 := hp1_pos.ne'
  have hα_quarter : |contAlpha μ₀ r| ≤ 1 / 4 := by
    have hsqrt_le : Real.sqrt (poissonSuccessProb μ₀ r) ≤ 1 / 24 :=
      (Real.sqrt_le_sqrt hp_le).trans_eq (Real.sqrt_sq (by norm_num))
    exact (abs_contAlpha_le_six_sqrt hμ₀ hr hp_half).trans
      ((mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)).trans_eq (by norm_num))
  let ε := θ * r * poissonSuccessProb μ₀ r / (1 - poissonSuccessProb μ₀ r)
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_le_r : ε ≤ r := hε_le.trans (min_le_left _ _)
  have hlap_eq : contLaplace (normalizedPoissonLaw μ₀ r) θ =
      (ε + r) * contLaplace μ₀ (r + ε) / (ε + r * contLaplace μ₀ (r + ε)) := by
    have hdiv_eq : θ / poissonMean μ₀ r = ε := by dsimp [ε]; rw [poissonMean_apply]; field_simp
    rw [contLaplace_normalizedPoissonLaw, hdiv_eq,
      contLaplace_poissonCompletionLaw hμ₀ hr hε_pos.le, add_comm ε r]
  rw [hlap_eq]
  obtain ⟨hrf_nn, hrf_le⟩ := contLaplace_add_sub_linear_bounds hμ₀ hr hε_pos.le
  let r_f := contLaplace μ₀ (r + ε) - (poissonSuccessProb μ₀ r + contJet μ₀ r 1 * ε)
  have hD1_le : |contJet μ₀ r 1| ≤ 1 / (Real.exp 1 * r) := by
    simpa only [Nat.cast_one, pow_one] using (abs_contJet_le hμ₀ hr (k := 1) le_rfl).2
  let R_N_raw := contJet μ₀ r 1 * ε ^ 2 + (ε + r) * r_f
  let R_D_raw := r * r_f
  have hRN_raw : |R_N_raw| ≤ C_raw * ε ^ 2 := by
    have h1 : |contJet μ₀ r 1 * ε ^ 2| ≤ (1 / (Real.exp 1 * r)) * ε ^ 2 := by
      rw [abs_mul, abs_of_pos (sq_pos_of_pos hε_pos)]
      exact mul_le_mul_of_nonneg_right hD1_le (sq_nonneg ε)
    have h2 : |(ε + r) * r_f| ≤ (4 * r / (Real.exp 1 * r) ^ 2) * ε ^ 2 := by
      have her_pos : 0 ≤ ε + r := by linarith [hε_pos, hr]
      have her_le : ε + r ≤ 2 * r := by linarith [hε_le_r]
      rw [abs_of_nonneg (mul_nonneg her_pos hrf_nn)]
      calc (ε + r) * r_f ≤ (2 * r) * (2 / (Real.exp 1 * r) ^ 2 * ε ^ 2) :=
            mul_le_mul her_le hrf_le hrf_nn (by positivity)
        _ = (4 * r / (Real.exp 1 * r) ^ 2) * ε ^ 2 := by ring
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp [C_raw]; ring))
  have hRD_raw : |R_D_raw| ≤ C_raw * ε ^ 2 := by
    dsimp [R_D_raw]
    rw [abs_of_nonneg (mul_nonneg hr.le hrf_nn)]
    have hle_c : 2 * r / (Real.exp 1 * r) ^ 2 ≤ C_raw := by
      have hpos1 : 0 ≤ 1 / (Real.exp 1 * r) := by positivity
      have hpos2 : 0 ≤ 2 * r / (Real.exp 1 * r) ^ 2 := by positivity
      have hdiff_c : C_raw - 2 * r / (Real.exp 1 * r) ^ 2 =
          1 / (Real.exp 1 * r) + 2 * r / (Real.exp 1 * r) ^ 2 := by dsimp [C_raw]; ring
      linarith
    exact ((mul_le_mul_of_nonneg_left hrf_le hr.le).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right hle_c (sq_nonneg ε))
  let R_N := R_N_raw / (r * poissonSuccessProb μ₀ r)
  let R_D := R_D_raw / (r * poissonSuccessProb μ₀ r)
  have hrp_pos : 0 < r * poissonSuccessProb μ₀ r := mul_pos hr hp_pos
  have hε_sq_div : ε ^ 2 / (r * poissonSuccessProb μ₀ r) ≤
      4 * r * poissonSuccessProb μ₀ r * θ ^ 2 := by
    have heq : ε ^ 2 / (r * poissonSuccessProb μ₀ r) =
        r * poissonSuccessProb μ₀ r * θ ^ 2 / (1 - poissonSuccessProb μ₀ r) ^ 2 := by
      dsimp [ε]; field_simp
    rw [heq, div_le_iff₀ (sq_pos_of_pos hp1_pos)]
    have h1p_sq : (1 / 4 : ℝ) ≤ (1 - poissonSuccessProb μ₀ r) ^ 2 :=
      (by norm_num : (1 / 4 : ℝ) = (1 / 2) ^ 2).trans_le
        (pow_le_pow_left₀ (by norm_num) (by linarith) 2)
    exact (by ring : r * poissonSuccessProb μ₀ r * θ ^ 2 =
        (4 * r * poissonSuccessProb μ₀ r * θ ^ 2) * (1 / 4)).trans_le
      (mul_le_mul_of_nonneg_left h1p_sq (by positivity))
  have hRN_abs : |R_N| ≤ K_r * poissonSuccessProb μ₀ r * θ ^ 2 := by
    dsimp [R_N]; rw [abs_div, abs_of_pos hrp_pos]
    exact ((div_le_div_of_nonneg_right hRN_raw hrp_pos.le).trans_eq (mul_div_assoc _ _ _)).trans
      ((mul_le_mul_of_nonneg_left hε_sq_div hCraw_pos.le).trans_eq (by dsimp [K_r]; ring))
  have hRD_abs : |R_D| ≤ K_r * poissonSuccessProb μ₀ r * θ ^ 2 := by
    dsimp [R_D]; rw [abs_div, abs_of_pos hrp_pos]
    exact ((div_le_div_of_nonneg_right hRD_raw hrp_pos.le).trans_eq (mul_div_assoc _ _ _)).trans
      ((mul_le_mul_of_nonneg_left hε_sq_div hCraw_pos.le).trans_eq (by dsimp [K_r]; ring))
  have hRD_lin : |R_D| ≤ (1 / 4 : ℝ) * (1 + θ) := by
    have hpθ_le : poissonSuccessProb μ₀ r * θ ≤ 1 / (4 * K_r) := by
      rw [show poissonSuccessProb μ₀ r * θ = (1 - poissonSuccessProb μ₀ r) * ε / r by
        dsimp [ε]; field_simp]
      exact (div_le_div_of_nonneg_right ((mul_le_of_le_one_left hε_pos.le (by linarith)).trans
        (hε_le.trans (min_le_right _ _))) hr.le).trans_eq (by field_simp)
    calc |R_D| ≤ (K_r * (poissonSuccessProb μ₀ r * θ)) * θ := by simpa [mul_assoc, sq] using hRD_abs
      _ ≤ (K_r * (1 / (4 * K_r))) * (1 + θ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpθ_le hKr_pos.le) (by linarith) hθ.le
              (by positivity)
      _ = (1 / 4 : ℝ) * (1 + θ) := by field_simp [hKr_pos.ne']
  have hnum_id : (ε + r) * contLaplace μ₀ (r + ε) / (r * poissonSuccessProb μ₀ r) =
      1 + contAlpha μ₀ r * θ + R_N := by
    rw [show (ε + r) * contLaplace μ₀ (r + ε) =
      r * poissonSuccessProb μ₀ r + (poissonSuccessProb μ₀ r + r * contJet μ₀ r 1) * ε + R_N_raw
      by dsimp [R_N_raw, r_f]; ring]
    dsimp [R_N, ε]; rw [contAlpha_apply]; field_simp
  have hden_id : (ε + r * contLaplace μ₀ (r + ε)) / (r * poissonSuccessProb μ₀ r) =
      1 + (1 + contAlpha μ₀ r) * θ + R_D := by
    rw [← contBeta_eq_one_add_contAlpha hμ₀ hr,
      show ε + r * contLaplace μ₀ (r + ε) =
        r * poissonSuccessProb μ₀ r + (1 + r * contJet μ₀ r 1) * ε + R_D_raw
        by dsimp [R_D_raw, r_f]; ring]
    dsimp [R_D, ε]; rw [contBeta_apply]; field_simp
  rw [← div_div_div_cancel_right₀ hrp_pos.ne', hnum_id, hden_id]
  exact cont_laplace_ratio_bound hθ hp_pos.le hKr_pos.le hα_quarter hRN_abs hRD_abs hRD_lin

/-- Pointwise convergence `contLaplace (normalizedPoissonLaw (μ₀ i) r) θ → 1 / (1 + θ)` for every
`θ > 0` as `poissonSuccessProb (μ₀ i) r → 0`. -/
theorem tendsto_contLaplace_normalizedPoissonLaw {ι : Type*} {l : Filter ι}
    {μ₀ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ₀ i)] {r : ℝ} (hr : 0 < r)
    (hμ₀ : ∀ᶠ i in l, (μ₀ i) (Iic 0) = 0)
    (hp : Tendsto (fun i ↦ poissonSuccessProb (μ₀ i) r) l (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun i ↦ contLaplace (normalizedPoissonLaw (μ₀ i) r) θ) l (𝓝 (1 / (1 + θ))) := by
  obtain ⟨p₀, hp₀, ε₀, hε₀, C₁, _, C₂, _, hexp⟩ := contLaplace_normalizedPoissonLaw_expansion hr
  have hα_abs : Tendsto (fun i ↦ |contAlpha (μ₀ i) r|) l (𝓝 0) := by
    simpa using (tendsto_contAlpha_zero hr hμ₀ hp).abs
  have hp_le : ∀ᶠ i in l, poissonSuccessProb (μ₀ i) r ≤ p₀ := hp.eventually (ge_mem_nhds hp₀.1)
  have hε_tend : Tendsto
      (fun i ↦ θ * r * poissonSuccessProb (μ₀ i) r / (1 - poissonSuccessProb (μ₀ i) r))
      l (𝓝 0) := by
    rw [show (0 : ℝ) = θ * r * 0 / (1 - 0) by norm_num]
    exact (hp.const_mul (θ * r)).div (tendsto_const_nhds.sub hp) (by norm_num)
  have hε_le : ∀ᶠ i in l,
      θ * r * poissonSuccessProb (μ₀ i) r / (1 - poissonSuccessProb (μ₀ i) r) ≤ ε₀ :=
    hε_tend.eventually (ge_mem_nhds hε₀)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hB_tend : Tendsto (fun i ↦ |contAlpha (μ₀ i) r| * θ ^ 2 / (1 + θ) ^ 2 +
      (C₁ * (|contAlpha (μ₀ i) r| ^ 2 * θ ^ 3 / (1 + θ) ^ 3) +
        C₂ * (poissonSuccessProb (μ₀ i) r * θ ^ 2 / (1 + θ)))) l (𝓝 0) := by
    rw [show (0 : ℝ) = 0 * θ ^ 2 / (1 + θ) ^ 2 +
        (C₁ * (0 ^ 2 * θ ^ 3 / (1 + θ) ^ 3) + C₂ * (0 * θ ^ 2 / (1 + θ))) by ring]
    exact ((hα_abs.mul_const (θ ^ 2)).div_const ((1 + θ) ^ 2)).add
      (((((hα_abs.pow 2).mul_const (θ ^ 3)).div_const ((1 + θ) ^ 3)).const_mul C₁).add
        (((hp.mul_const (θ ^ 2)).div_const (1 + θ)).const_mul C₂))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hB_tend
  filter_upwards [hμ₀, hp_le, hε_le] with i hi0 hip hiε
  rw [Real.norm_eq_abs]
  have hmain := hexp (μ₀ i) hi0 hip θ hθ hiε
  set L := contLaplace (normalizedPoissonLaw (μ₀ i) r) θ
  have htri : |L - 1 / (1 + θ)| ≤ |contAlpha (μ₀ i) r| * θ ^ 2 / (1 + θ) ^ 2 +
      |L - 1 / (1 + θ) - contAlpha (μ₀ i) r * θ ^ 2 / (1 + θ) ^ 2| := by
    have h1 := abs_add_le (contAlpha (μ₀ i) r * θ ^ 2 / (1 + θ) ^ 2)
      (L - 1 / (1 + θ) - contAlpha (μ₀ i) r * θ ^ 2 / (1 + θ) ^ 2)
    rw [show contAlpha (μ₀ i) r * θ ^ 2 / (1 + θ) ^ 2 +
        (L - 1 / (1 + θ) - contAlpha (μ₀ i) r * θ ^ 2 / (1 + θ) ^ 2) = L - 1 / (1 + θ) by ring,
      abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hθ),
      abs_of_pos (sq_pos_of_pos (add_pos one_pos hθ))] at h1
    exact h1
  exact htri.trans (add_le_add le_rfl hmain)

/-- Weak convergence `normalizedPoissonLaw (μ₀ i) r →^d expMeasure 1` in `ProbabilityMeasure ℝ` as
`poissonSuccessProb (μ₀ i) r → 0`. -/
theorem tendsto_normalizedPoissonLaw_expMeasure {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {μ₀ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ₀ i)]
    {r : ℝ} (hr : 0 < r) (hμ₀ : ∀ i, (μ₀ i) (Iic 0) = 0)
    (hp : Tendsto (fun i ↦ poissonSuccessProb (μ₀ i) r) l (𝓝 0)) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun i ↦ ⟨normalizedPoissonLaw (μ₀ i) r,
        isProbabilityMeasure_normalizedPoissonLaw (hμ₀ i) hr⟩)
      l (𝓝 ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos⟩) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_laplace
    (Eventually.of_forall fun i ↦ normalizedPoissonLaw_Iio_zero (hμ₀ i) hr) ?_ fun θ hθ ↦ ?_
  · change expMeasure 1 (Iio 0) = 0
    have hae : ∀ᵐ x ∂(expMeasure 1), 0 ≤ x :=
      (TauCeti.Probability.ae_pos_expMeasure 1).mono fun _ hx ↦ hx.le
    rw [← ae_iff.mp hae]; congr 1; ext x; simp [not_le]
  · simpa only [ProbabilityMeasure.coe_mk, integral_exp_neg_mul_expMeasure one_pos (by linarith),
      ← contLaplace_def] using
      tendsto_contLaplace_normalizedPoissonLaw hr (Eventually.of_forall hμ₀) hp hθ

end Papers.arxiv_2609_16566
