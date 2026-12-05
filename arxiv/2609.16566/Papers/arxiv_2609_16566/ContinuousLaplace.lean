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

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

/-!
# Positive Base Laws and Laplace Transform Calculus

This module formalizes real-line Laplace transform calculus, analyticity and iterated derivatives
on `(0, ∞)`, Laplace-transform measure determinacy on `[0, ∞)`, and boundary moment extraction at
`0` under standard Lean axioms (`arXiv:2609.16566`, §5.1).

## Main declarations

* `Papers.arxiv_2609_16566.contLaplace` — Laplace transform `∫ x, exp(-λ x) dμ₀(x)` on `ℝ`.
* `Papers.arxiv_2609_16566.analyticOnNhd_contLaplace`, `iteratedDeriv_contLaplace`,
  `hasDerivAt_contLaplace` — analyticity and iterated derivatives on `(0, ∞)`.
* `Papers.arxiv_2609_16566.ext_of_contLaplace_eq_on_Ici` — Laplace determinacy on `[0, ∞)`.
* `Papers.arxiv_2609_16566.moments_of_contLaplace_eq_contDiffAt` — boundary moment formula at `0`
  from smooth extension.

## Source correspondence

* `arXiv:2609.16566`, §5.1, §5.4.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16566

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Positive Base Laws and Laplace Transform Calculus -/

private lemma measure_Iic_zero_eq_zero_iff {μ₀ : Measure ℝ} :
    μ₀ (Iic 0) = 0 ↔ ∀ᵐ x ∂μ₀, 0 < x := by
  rw [ae_iff]; suffices Iic (0 : ℝ) = {x : ℝ | ¬ 0 < x} by rw [this]
  ext x; simp

private lemma measure_Iio_zero_of_measure_Iic_zero {μ₀ : Measure ℝ} (hμ₀ : μ₀ (Iic 0) = 0) :
    μ₀ (Iio 0) = 0 := measure_mono_null Iio_subset_Iic_self hμ₀

private lemma ae_nonneg_of_measure_Iio_zero {μ₀ : Measure ℝ} (hμ₀ : μ₀ (Iio 0) = 0) :
    ∀ᵐ x ∂μ₀, 0 ≤ x := by rw [ae_iff]; simpa only [not_le, ← Iio_def] using hμ₀

private lemma restrict_Ioi_zero_eq_self {μ₀ : Measure ℝ} (hμ₀ : μ₀ (Iic 0) = 0) :
    μ₀.restrict (Ioi 0) = μ₀ :=
  Measure.restrict_eq_self_of_ae_mem (measure_Iic_zero_eq_zero_iff.mp hμ₀)

private lemma measure_Ioi_zero_eq_one {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) : μ₀ (Ioi 0) = 1 := by
  rw [← Measure.restrict_apply_univ, restrict_Ioi_zero_eq_self hμ₀, measure_univ]

/-- Laplace transform `f̂₀(λ) = ∫ x, exp(-λ x) dμ₀(x)` of a measure `μ₀` on `ℝ`. -/
def contLaplace (μ₀ : Measure ℝ) (lam : ℝ) : ℝ := ∫ x, Real.exp (-lam * x) ∂μ₀

theorem contLaplace_def (μ₀ : Measure ℝ) (lam : ℝ) :
    contLaplace μ₀ lam = ∫ x, Real.exp (-lam * x) ∂μ₀ := by rfl

/-- Bridge expressing `contLaplace μ₀` as the moment-generating function of `x ↦ -x`. -/
theorem contLaplace_eq_mgf (μ₀ : Measure ℝ) (lam : ℝ) :
    contLaplace μ₀ lam = mgf (fun x : ℝ ↦ -x) μ₀ lam := by simp [contLaplace, mgf, mul_neg]

@[simp] theorem contLaplace_zero_measure (lam : ℝ) : contLaplace 0 lam = 0 := by simp [contLaplace]

@[simp] theorem contLaplace_zero (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] :
    contLaplace μ₀ 0 = 1 := by simp [contLaplace]

@[simp] theorem contLaplace_dirac (x lam : ℝ) :
    contLaplace (Measure.dirac x) lam = Real.exp (-lam * x) := by simp [contLaplace]

theorem contLaplace_smul (c : ℝ≥0∞) (μ₀ : Measure ℝ) (lam : ℝ) :
    contLaplace (c • μ₀) lam = c.toReal * contLaplace μ₀ lam := by
  rw [contLaplace_eq_mgf, mgf_smul_measure, ← contLaplace_eq_mgf]

theorem contLaplace_add {μ₁ μ₂ : Measure ℝ} {lam : ℝ}
    (h₁ : Integrable (fun x ↦ Real.exp (-lam * x)) μ₁)
    (h₂ : Integrable (fun x ↦ Real.exp (-lam * x)) μ₂) :
    contLaplace (μ₁ + μ₂) lam = contLaplace μ₁ lam + contLaplace μ₂ lam :=
  integral_add_measure h₁ h₂

theorem contLaplace_nonneg (μ₀ : Measure ℝ) (lam : ℝ) : 0 ≤ contLaplace μ₀ lam :=
  integral_nonneg fun _ ↦ (Real.exp_pos _).le

/-- Exponential kernel integrability on `[0, ∞)` for any finite measure supported on `[0, ∞)`. -/
theorem integrable_exp_neg_mul_of_nonneg {μ₀ : Measure ℝ} [IsFiniteMeasure μ₀]
    (hμ₀ : μ₀ (Iio 0) = 0) {lam : ℝ} (hlam : 0 ≤ lam) :
    Integrable (fun x ↦ Real.exp (-lam * x)) μ₀ := by
  refine Integrable.of_bound (by fun_prop) 1 ?_
  filter_upwards [ae_nonneg_of_measure_Iio_zero hμ₀] with x hx
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]; nlinarith

theorem contLaplace_le_one {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iio 0) = 0) {lam : ℝ} (hlam : 0 ≤ lam) : contLaplace μ₀ lam ≤ 1 := by
  calc contLaplace μ₀ lam
    _ ≤ ∫ _ : ℝ, (1 : ℝ) ∂μ₀ := by
      refine integral_mono_ae (integrable_exp_neg_mul_of_nonneg hμ₀ hlam) (integrable_const 1) ?_
      filter_upwards [ae_nonneg_of_measure_Iio_zero hμ₀] with x hx
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    _ = 1 := by simp

theorem contLaplace_pos {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iio 0) = 0) {lam : ℝ} (hlam : 0 ≤ lam) : 0 < contLaplace μ₀ lam := by
  rw [contLaplace_eq_mgf]; refine mgf_pos ?_
  simpa only [mul_neg, neg_mul] using integrable_exp_neg_mul_of_nonneg hμ₀ hlam

theorem contLaplace_lt_one {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) : contLaplace μ₀ r < 1 := by
  have hint := integrable_exp_neg_mul_of_nonneg (measure_Iio_zero_of_measure_Iic_zero hμ₀) hr.le
  suffices hdiff : 0 < ∫ x, (1 - Real.exp (-r * x)) ∂μ₀ by
    rw [integral_sub (integrable_const 1) hint] at hdiff
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at hdiff
    linarith [contLaplace_def μ₀ r]
  rw [← Measure.restrict_univ (μ := μ₀), setIntegral_pos_iff_support_of_nonneg_ae]
  · refine (measure_Ioi_zero_eq_one hμ₀ ▸ zero_lt_one).trans_le (measure_mono fun x hx ↦
      ⟨sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [mem_Ioi.mp hx])).ne', trivial⟩)
  · rw [Measure.restrict_univ]
    filter_upwards [measure_Iic_zero_eq_zero_iff.mp hμ₀] with x hx
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  · exact ((integrable_const 1).sub hint).integrableOn

/-- For every positive probability measure `μ₀` (`μ₀ (Iic 0) = 0`) and `r > 0`,
`contLaplace μ₀ r ∈ (0, 1)`. -/
theorem contLaplace_mem_Ioo {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) : contLaplace μ₀ r ∈ Ioo 0 1 :=
  ⟨contLaplace_pos (measure_Iio_zero_of_measure_Iic_zero hμ₀) hr.le, contLaplace_lt_one hμ₀ hr⟩

/-- Continuity of `contLaplace μ₀` on `[0, ∞)` for any finite measure supported on `[0, ∞)`. -/
theorem continuousOn_contLaplace_Ici {μ₀ : Measure ℝ} [IsFiniteMeasure μ₀]
    (hμ₀ : μ₀ (Iio 0) = 0) : ContinuousOn (contLaplace μ₀) (Ici 0) := by
  refine continuousOn_of_dominated (bound := fun _ ↦ (1 : ℝ))
    (fun lam _ ↦ by fun_prop) (fun lam hlam ↦ ?_) (integrable_const 1) ?_
  · filter_upwards [ae_nonneg_of_measure_Iio_zero hμ₀] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    nlinarith [mem_Ici.mp hlam]
  · filter_upwards with x
    exact (by fun_prop : Continuous fun lam : ℝ ↦ Real.exp (-lam * x)).continuousOn

private lemma Ioi_subset_interior_integrableExpSet_neg {μ₀ : Measure ℝ} [IsFiniteMeasure μ₀]
    (hμ₀ : μ₀ (Iio 0) = 0) : Ioi (0 : ℝ) ⊆ interior (integrableExpSet (fun x : ℝ ↦ -x) μ₀) := by
  have hsub : Ici (0 : ℝ) ⊆ integrableExpSet (fun x : ℝ ↦ -x) μ₀ := fun lam hlam ↦ by
    change Integrable (fun x ↦ Real.exp (lam * -x)) μ₀
    simpa only [mul_neg, neg_mul] using integrable_exp_neg_mul_of_nonneg hμ₀ hlam
  exact fun r hr ↦ interior_mono hsub (by simp [mem_Ioi.mp hr])

/-- Real-analyticity of `contLaplace μ₀` on `(0, ∞)` for any finite measure on `[0, ∞)`. -/
theorem analyticOnNhd_contLaplace {μ₀ : Measure ℝ} [IsFiniteMeasure μ₀]
    (hμ₀ : μ₀ (Iio 0) = 0) : AnalyticOnNhd ℝ (contLaplace μ₀) (Ioi 0) := by
  rw [funext (contLaplace_eq_mgf μ₀)]
  exact analyticOnNhd_mgf.mono (Ioi_subset_interior_integrableExpSet_neg hμ₀)

theorem analyticAt_contLaplace {μ₀ : Measure ℝ} [IsFiniteMeasure μ₀]
    (hμ₀ : μ₀ (Iio 0) = 0) {r : ℝ} (hr : 0 < r) : AnalyticAt ℝ (contLaplace μ₀) r :=
  analyticOnNhd_contLaplace hμ₀ r hr

/-- Smoothness (`C^∞`) of `contLaplace μ₀` on `(0, ∞)` without any base-moment assumption. -/
theorem contDiffOn_contLaplace {μ₀ : Measure ℝ} [IsFiniteMeasure μ₀]
    (hμ₀ : μ₀ (Iio 0) = 0) : ContDiffOn ℝ (⊤ : ℕ∞) (contLaplace μ₀) (Ioi 0) :=
  (analyticOnNhd_contLaplace hμ₀).contDiffOn isOpen_Ioi.uniqueDiffOn

theorem contDiffAt_contLaplace {μ₀ : Measure ℝ} [IsFiniteMeasure μ₀]
    (hμ₀ : μ₀ (Iio 0) = 0) {r : ℝ} (hr : 0 < r) : ContDiffAt ℝ (⊤ : ℕ∞) (contLaplace μ₀) r :=
  (analyticAt_contLaplace hμ₀ hr).contDiffAt

/-- Weighted power integrability `x ↦ x^k * exp(-r x)` at `r > 0` without base-moment bounds. -/
theorem integrable_pow_mul_exp_neg_of_pos {μ₀ : Measure ℝ} [IsFiniteMeasure μ₀]
    (hμ₀ : μ₀ (Iio 0) = 0) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    Integrable (fun x ↦ x ^ k * Real.exp (-r * x)) μ₀ := by
  have h1 : Integrable (fun x ↦ Real.exp ((r + r / 2) * (-x))) μ₀ := by
    simpa only [mul_neg, neg_mul] using integrable_exp_neg_mul_of_nonneg hμ₀ (by linarith)
  have h2 : Integrable (fun x ↦ Real.exp ((r - r / 2) * (-x))) μ₀ := by
    simpa only [mul_neg, neg_mul] using integrable_exp_neg_mul_of_nonneg hμ₀ (by linarith)
  have hneg := integrable_pow_mul_exp_of_integrable_exp_mul (by linarith : r / 2 ≠ 0) h1 h2 k
  have heq : (fun x ↦ x ^ k * Real.exp (-r * x)) =
      fun x ↦ (-1 : ℝ) ^ k * ((-x) ^ k * Real.exp (r * -x)) := by
    ext x; rw [mul_neg, neg_mul, ← mul_assoc, ← mul_pow]; ring
  exact heq ▸ hneg.const_mul _

/-- Iterated derivatives of `contLaplace μ₀` on `(0, ∞)`. -/
theorem iteratedDeriv_contLaplace {μ₀ : Measure ℝ} [IsFiniteMeasure μ₀]
    (hμ₀ : μ₀ (Iio 0) = 0) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    iteratedDeriv k (contLaplace μ₀) r = ∫ x, (-x) ^ k * Real.exp (-r * x) ∂μ₀ := by
  rw [funext (contLaplace_eq_mgf μ₀),
    iteratedDeriv_mgf (Ioi_subset_interior_integrableExpSet_neg hμ₀ hr) k]
  simp only [mul_neg, neg_mul]

theorem hasDerivAt_contLaplace {μ₀ : Measure ℝ} [IsFiniteMeasure μ₀]
    (hμ₀ : μ₀ (Iio 0) = 0) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (contLaplace μ₀) (∫ x, -x * Real.exp (-r * x) ∂μ₀) r := by
  rw [funext (contLaplace_eq_mgf μ₀)]
  simpa only [mul_neg, neg_mul] using
    hasDerivAt_mgf (Ioi_subset_interior_integrableExpSet_neg hμ₀ hr)

/-- Two finite measures on `ℝ` supported on `[0, ∞)` with equal Laplace transforms on `[0, ∞)`
are equal. -/
theorem ext_of_contLaplace_eq_on_Ici {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ (Iio 0) = 0) (hν : ν (Iio 0) = 0)
    (hlap : ∀ lam ≥ 0, contLaplace μ lam = contLaplace ν lam) : μ = ν := by
  have hback {ρ : Measure ℝ} [IsFiniteMeasure ρ] (hρ : ρ (Iio 0) = 0) :
      (ρ.map Real.toNNReal).map (fun x : ℝ≥0 ↦ (x : ℝ)) = ρ := by
    rw [Measure.map_map NNReal.continuous_coe.measurable continuous_real_toNNReal.measurable]
    have hae : ((fun x : ℝ≥0 ↦ (x : ℝ)) ∘ Real.toNNReal) =ᵐ[ρ] id := by
      filter_upwards [ae_nonneg_of_measure_Iio_zero hρ] with x hx using Real.coe_toNNReal x hx
    rw [Measure.map_congr hae, Measure.map_id]
  have heq_nn : μ.map Real.toNNReal = ν.map Real.toNNReal := by
    refine TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq fun t ht ↦ ?_
    have hint {ρ : Measure ℝ} [IsFiniteMeasure ρ] (hρ : ρ (Iio 0) = 0) :
        ∫ x : ℝ≥0, Real.exp (-t * (x : ℝ)) ∂(ρ.map Real.toNNReal) = contLaplace ρ t := by
      rw [integral_map continuous_real_toNNReal.aemeasurable (by fun_prop), contLaplace_def]
      refine integral_congr_ae ?_
      filter_upwards [ae_nonneg_of_measure_Iio_zero hρ] with x hx
      rw [Real.coe_toNNReal x hx]
    rw [hint hμ, hint hν, hlap t ht]
  rw [← hback hμ, ← hback hν, heq_nn]

/-- Monotone-convergence boundary moment extraction at `0` from a smooth Laplace representation. -/
theorem moments_of_contLaplace_eq_contDiffAt {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ν (Iio 0) = 0) {R : ℝ → ℝ} (hR : ContDiffAt ℝ (⊤ : ℕ∞) R 0)
    (hlap : ∀ lam ≥ 0, contLaplace ν lam = R lam) (k : ℕ) :
    ∫⁻ t, ENNReal.ofReal (t ^ k) ∂ν = ENNReal.ofReal ((-1 : ℝ) ^ k * iteratedDeriv k R 0) ∧
      Integrable (fun t ↦ t ^ k) ν ∧
      ∫ t, t ^ k ∂ν = (-1 : ℝ) ^ k * iteratedDeriv k R 0 := by
  obtain ⟨u, hu_nhd, hcd_u⟩ := hR.contDiffOn (m := (k : ℕ)) (by exact_mod_cast le_top) (by simp)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hu_nhd
  have hcont0 : ContinuousAt (iteratedDeriv k R) 0 :=
    (((hcd_u.mono hball).continuousOn_iteratedDerivWithin le_rfl
      Metric.isOpen_ball.uniqueDiffOn).congr fun y hy ↦
        (iteratedDerivWithin_of_isOpen Metric.isOpen_ball hy).symm).continuousAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
  let lamSeq : ℕ → ℝ := fun n ↦ (δ / 2) / (n + 1 : ℝ)
  have hlam_mem : ∀ n, lamSeq n ∈ Ioo 0 δ := fun n ↦
    ⟨by positivity, (div_le_div_of_nonneg_left (by positivity) zero_lt_one
      (by exact_mod_cast Nat.succ_pos n : (1 : ℝ) ≤ n + 1)).trans_lt (by linarith)⟩
  have hlam_anti : Antitone lamSeq := fun m n hmn ↦
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have hlam_tend : Tendsto lamSeq atTop (𝓝 0) :=
    (tendsto_const_nhds (x := δ / 2)).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  have hval_pos : ∀ lam ∈ Ioo 0 δ,
      ∫⁻ t, ENNReal.ofReal ((max t 0) ^ k * Real.exp (-lam * max t 0)) ∂ν =
        ENNReal.ofReal ((-1 : ℝ) ^ k * iteratedDeriv k R lam) ∧
        0 ≤ (-1 : ℝ) ^ k * iteratedDeriv k R lam := fun lam hlam ↦ by
    have heq_nhd : contLaplace ν =ᶠ[𝓝 lam] R := by
      filter_upwards [isOpen_Ioo.mem_nhds hlam] with y hy using hlap y hy.1.le
    have hint := integrable_pow_mul_exp_neg_of_pos hν hlam.1 k
    have hboch : ∫ t, t ^ k * Real.exp (-lam * t) ∂ν = (-1 : ℝ) ^ k * iteratedDeriv k R lam := by
      rw [← heq_nhd.iteratedDeriv_eq k, iteratedDeriv_contLaplace hν hlam.1 k, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun t ↦ by dsimp only; rw [← mul_assoc, ← mul_pow]; ring)
    have hnn_ae : 0 ≤ᵐ[ν] fun t ↦ t ^ k * Real.exp (-lam * t) :=
      (ae_nonneg_of_measure_Iio_zero hν).mono fun t ht ↦
        mul_nonneg (pow_nonneg ht k) (Real.exp_pos _).le
    have hl_eq : ∫⁻ t, ENNReal.ofReal ((max t 0) ^ k * Real.exp (-lam * max t 0)) ∂ν =
        ∫⁻ t, ENNReal.ofReal (t ^ k * Real.exp (-lam * t)) ∂ν := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_nonneg_of_measure_Iio_zero hν] with t ht using by rw [max_eq_left ht]
    rw [hl_eq, ← ofReal_integral_eq_lintegral_ofReal hint hnn_ae]
    exact ⟨by rw [hboch], hboch ▸ integral_nonneg_of_ae hnn_ae⟩
  let fSeq : ℕ → ℝ → ℝ≥0∞ :=
    fun n t ↦ ENNReal.ofReal ((max t 0) ^ k * Real.exp (-lamSeq n * max t 0))
  have hf_mono : Monotone fSeq := fun m n hmn t ↦
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [le_max_right t 0, hlam_anti hmn]))
      (pow_nonneg (le_max_right t 0) k))
  have hf_sup : ∀ t, (⨆ n, fSeq n t) = ENNReal.ofReal ((max t 0) ^ k) := fun t ↦ by
    refine iSup_eq_of_tendsto (fun m n hmn ↦ hf_mono hmn t) ?_
    have htend_real : Tendsto (fun n ↦ (max t 0) ^ k * Real.exp (-lamSeq n * max t 0)) atTop
        (𝓝 ((max t 0) ^ k * Real.exp (-0 * max t 0))) :=
      tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp
        ((hlam_tend.neg).mul_const (max t 0)))
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at htend_real
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_real
  have hseq_tend : Tendsto (fun n ↦ (-1 : ℝ) ^ k * iteratedDeriv k R (lamSeq n)) atTop
      (𝓝 ((-1 : ℝ) ^ k * iteratedDeriv k R 0)) :=
    tendsto_const_nhds.mul (hcont0.tendsto.comp hlam_tend)
  have h0_nn : 0 ≤ (-1 : ℝ) ^ k * iteratedDeriv k R 0 :=
    ge_of_tendsto' hseq_tend fun n ↦ (hval_pos (lamSeq n) (hlam_mem n)).2
  have hlint : ∫⁻ t, ENNReal.ofReal (t ^ k) ∂ν =
      ENNReal.ofReal ((-1 : ℝ) ^ k * iteratedDeriv k R 0) := by
    have hl_max : ∫⁻ t, ENNReal.ofReal (t ^ k) ∂ν = ∫⁻ t, ENNReal.ofReal ((max t 0) ^ k) ∂ν := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_nonneg_of_measure_Iio_zero hν] with t ht using by rw [max_eq_left ht]
    rw [hl_max, lintegral_congr fun t ↦ (hf_sup t).symm,
      lintegral_iSup (fun n ↦ by fun_prop) hf_mono]
    refine iSup_eq_of_tendsto (fun m n hmn ↦ lintegral_mono (hf_mono hmn)) ?_
    have heq_n : (fun n ↦ ∫⁻ t, fSeq n t ∂ν) =
        fun n ↦ ENNReal.ofReal ((-1 : ℝ) ^ k * iteratedDeriv k R (lamSeq n)) :=
      funext fun n ↦ (hval_pos (lamSeq n) (hlam_mem n)).1
    exact heq_n ▸ ENNReal.continuous_ofReal.continuousAt.tendsto.comp hseq_tend
  have hpow_nn : 0 ≤ᵐ[ν] fun t ↦ t ^ k :=
    (ae_nonneg_of_measure_Iio_zero hν).mono fun t ht ↦ pow_nonneg ht k
  have hint_pow : Integrable (fun t ↦ t ^ k) ν := by
    refine ⟨by fun_prop, ?_⟩
    have hnorm : ∫⁻ t, ‖t ^ k‖ₑ ∂ν = ∫⁻ t, ENNReal.ofReal (t ^ k) ∂ν := by
      refine lintegral_congr_ae ?_
      filter_upwards [hpow_nn] with t ht using by rw [← ofReal_norm, Real.norm_of_nonneg ht]
    rw [hasFiniteIntegral_def, hnorm, hlint]; exact ENNReal.ofReal_lt_top
  refine ⟨hlint, hint_pow,
    (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hpow_nn) h0_nn).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hint_pow hpow_nn, hlint]


end Papers.arxiv_2609_16566
