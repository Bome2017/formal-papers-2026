module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Owen Shen, Hung-po Chao, Haihao Lu, Patrick
   Jaillet, "End-to-End Learning of Correlated Operating Reserve Requirements in
   Security-Constrained Economic Dispatch", arXiv:2604.05167, https://arxiv.org/abs/2604.05167.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2604_05167.EnvelopeSensitivity
public import Papers.arxiv_2604_05167.Formulation
public import Papers.arxiv_2604_05167.SmoothedQuantile

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.StrongLaw
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Empirical Tuning Estimators and Consistency of the Profiled Gradient

This module formalizes the empirical tuning-set estimators and asymptotic consistency theorem
for the smoothed profiled gradient in Lean with standard axioms:

1. **Empirical tuning-set estimators**: `empSmoothedScoreCdf`, `empSmoothedQuantileRadius`,
   `empQuantileWeight`, `empQuantileSensitivity`, and `empProfiledGrad`, together with evaluation
   lemmas, monotonicity, continuity, and Borel measurability.
2. **Consistency theorem**: under i.i.d. tuning samples (`IsIIDSampleFrom`), uniform convergence
   of the empirical smoothed CDF on compact intervals (`tendsto_ae_empSmoothedScoreCdf_uniform`),
   almost-sure convergence of the empirical smoothed quantile radius
   (`tendsto_ae_empSmoothedQuantileRadius`), almost-sure convergence of the empirical quantile
   sensitivity (`tendsto_ae_empQuantileSensitivity`), and almost-sure and in-probability
   convergence of the empirical profiled gradient estimator to the population smoothed profiled
   gradient (`tendsto_ae_empProfiledGrad_eq_gradient`,
   `tendstoInMeasure_empProfiledGrad_eq_gradient`).
3. **Joint non-vacuity witness**: an explicit continuous probability space with the normalized
   arctangent kernel jointly satisfying all consistency assumptions
   (`exists_smoothed_consistency_witness`).

## Main declarations

- `Papers.arxiv_2604_05167.empSmoothedScoreCdf`,
  `Papers.arxiv_2604_05167.empSmoothedQuantileRadius`,
  `Papers.arxiv_2604_05167.empQuantileWeight`,
  `Papers.arxiv_2604_05167.empQuantileSensitivity`,
  `Papers.arxiv_2604_05167.empProfiledGrad`
- `Papers.arxiv_2604_05167.IsIIDSampleFrom`,
  `Papers.arxiv_2604_05167.tendsto_ae_empSmoothedScoreCdf_uniform`,
  `Papers.arxiv_2604_05167.tendsto_ae_empSmoothedQuantileRadius`,
  `Papers.arxiv_2604_05167.tendsto_ae_empQuantileSensitivity`,
  `Papers.arxiv_2604_05167.tendsto_ae_empProfiledGrad_eq_gradient`,
  `Papers.arxiv_2604_05167.tendstoInMeasure_empProfiledGrad_eq_gradient`,
  `Papers.arxiv_2604_05167.exists_smoothed_consistency_witness`

## Source correspondence

- `Pre-print-2.tex`:
  - Section III.D: `empSmoothedScoreCdf`, `empSmoothedQuantileRadius`,
    `empQuantileWeight`, `empQuantileSensitivity`, `empProfiledGrad`,
    `tendsto_ae_empProfiledGrad_eq_gradient`, `tendstoInMeasure_empProfiledGrad_eq_gradient`.
  - Appendix C (regularity conditions `(A1)`–`(A5)` and Steps 1–4 of the proof of
    `\label{thm:consistency-eps}`): `IsIIDSampleFrom`, `tendsto_ae_empSmoothedScoreCdf_uniform`,
    `tendsto_ae_empSmoothedQuantileRadius`, `tendsto_ae_empQuantileSensitivity`,
    `tendsto_ae_empProfiledGrad_eq_gradient`, `tendstoInMeasure_empProfiledGrad_eq_gradient`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_05167

open Filter MeasureTheory ProbabilityTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise

noncomputable section

/-! ### Section 1: Empirical Tuning-Set Estimators -/

/-- Empirical smoothed gauge-score CDF on tuning samples `u : Fin n → EuclideanSpace ℝ (Fin d)`:
`F̂_{θ,ε}(r) = n⁻¹ * ∑ i, Φ ((r - s θ (u i)) / ε)`. -/
def empSmoothedScoreCdf {d p n : ℕ}
    (s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Φ : ℝ → ℝ) (ε : ℝ) (u : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin p)) (r : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, Φ ((r - s θ (u i)) / ε)

/-- Empirical smoothed `τ`-quantile radius
`ρ̂_ε(θ) = inf {r : ℝ | τ ≤ empSmoothedScoreCdf s Φ ε u θ r}` (`eq:emp-smoothed-quantile`). -/
def empSmoothedQuantileRadius {d p n : ℕ}
    (s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Φ : ℝ → ℝ) (ε τ : ℝ) (u : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  sInf {r : ℝ | τ ≤ empSmoothedScoreCdf s Φ ε u θ r}

/-- Kernel weight `ω_i(θ) = deriv Φ ((ρ̂_ε(θ) - s θ (u i)) / ε)` at the empirical smoothed
quantile radius. -/
def empQuantileWeight {d p n : ℕ}
    (s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Φ : ℝ → ℝ) (ε τ : ℝ) (u : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin p)) (i : Fin n) : ℝ :=
  deriv Φ ((empSmoothedQuantileRadius s Φ ε τ u θ - s θ (u i)) / ε)

/-- Evaluation lemma for `empQuantileWeight`. -/
@[simp, grind =]
theorem empQuantileWeight_apply {d p n : ℕ}
    (s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Φ : ℝ → ℝ) (ε τ : ℝ) (u : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin p)) (i : Fin n) :
    empQuantileWeight s Φ ε τ u θ i =
      deriv Φ ((empSmoothedQuantileRadius s Φ ε τ u θ - s θ (u i)) / ε) := rfl

/-- Empirical quantile sensitivity estimator (`eq:rhohat-grad`):
`∇̂_θ ρ_ε(θ) = (∑ i, ω_i(θ))⁻¹ • ∑ i, ω_i(θ) • ∇_θ s(θ, u_i)`. -/
def empQuantileSensitivity {d p n : ℕ}
    (s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Φ : ℝ → ℝ) (ε τ : ℝ) (u : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  (∑ i : Fin n, empQuantileWeight s Φ ε τ u θ i)⁻¹ •
    ∑ i : Fin n, empQuantileWeight s Φ ε τ u θ i • gradient (fun θ' ↦ s θ' (u i)) θ

/-- Evaluation lemma for `empQuantileSensitivity`. -/
@[simp, grind =]
theorem empQuantileSensitivity_apply {d p n : ℕ}
    (s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Φ : ℝ → ℝ) (ε τ : ℝ) (u : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin p)) :
    empQuantileSensitivity s Φ ε τ u θ =
      (∑ i : Fin n, empQuantileWeight s Φ ε τ u θ i)⁻¹ •
        ∑ i : Fin n, empQuantileWeight s Φ ε τ u θ i •
          gradient (fun θ' ↦ s θ' (u i)) θ := rfl

/-- Approximate profiled gradient estimator (`eq:ghat`):
`ĝ_ε(θ) = envelopeShapeGrad C w θ ρ̂_ε(θ) μStar + envelopeRadiusGrad C w θ μStar • ∇̂_θ ρ_ε(θ)`. -/
def empProfiledGrad {d p m n : ℕ}
    (C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d)))
    (w : Fin m → EuclideanSpace ℝ (Fin d))
    (s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Φ : ℝ → ℝ) (ε τ : ℝ) (u : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin p)) (μStar : Fin m → ℝ) : EuclideanSpace ℝ (Fin p) :=
  envelopeShapeGrad C w θ (empSmoothedQuantileRadius s Φ ε τ u θ) μStar +
    envelopeRadiusGrad C w θ μStar • empQuantileSensitivity s Φ ε τ u θ

/-- Evaluation lemma for `empProfiledGrad`. -/
@[simp, grind =]
theorem empProfiledGrad_apply {d p m n : ℕ}
    (C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d)))
    (w : Fin m → EuclideanSpace ℝ (Fin d))
    (s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Φ : ℝ → ℝ) (ε τ : ℝ) (u : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin p)) (μStar : Fin m → ℝ) :
    empProfiledGrad C w s Φ ε τ u θ μStar =
      envelopeShapeGrad C w θ (empSmoothedQuantileRadius s Φ ε τ u θ) μStar +
        envelopeRadiusGrad C w θ μStar • empQuantileSensitivity s Φ ε τ u θ := rfl

/-- Helper lemma: monotonicity of `r ↦ empSmoothedScoreCdf s Φ ε u θ r` for `0 < ε`. -/
private theorem empSmoothedScoreCdf_mono {d p n : ℕ}
    (s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    {Φ : ℝ → ℝ} (hΦ : IsSmoothingKernel Φ) {ε : ℝ} (hε : 0 < ε)
    (u : Fin n → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin p))
    {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    empSmoothedScoreCdf s Φ ε u θ r₁ ≤ empSmoothedScoreCdf s Φ ε u θ r₂ :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦
    hΦ.monotone (div_le_div_of_nonneg_right (sub_le_sub_right hr _) hε.le)) (by positivity)

/-- Helper lemma: finite sum of convergent functions converges to the sum of limits. -/
private lemma tendsto_finset_sum' {α β ι : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] {l : Filter α} (s : Finset ι) {f : ι → α → β} {g : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | @insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Helper lemma: finite sum of continuous functions is continuous. -/
private lemma continuous_finset_sum' {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) :=
  continuous_iff_continuousAt.2 fun _ ↦ tendsto_finset_sum' s fun i hi ↦ (hf i hi).continuousAt

/-- Helper lemma: continuity of `r ↦ empSmoothedScoreCdf s Φ ε u θ r`. -/
private theorem continuous_empSmoothedScoreCdf {d p n : ℕ}
    {s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Φ : ℝ → ℝ} (hΦ : IsSmoothingKernel Φ) (ε : ℝ)
    (u : Fin n → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin p)) :
    Continuous (fun r : ℝ ↦ empSmoothedScoreCdf s Φ ε u θ r) :=
  continuous_const.mul (continuous_finset_sum' Finset.univ fun _ _ ↦
    hΦ.continuous.comp ((continuous_id.sub continuous_const).div_const ε))

/-- Helper lemma: for `0 < n`, `0 < ε`, and `τ < 1`, `{r : ℝ | τ ≤ empSmoothedScoreCdf s Φ ε u θ r}`
is nonempty. -/
private theorem empSmoothedScoreCdf_set_nonempty {d p n : ℕ} (hn : 0 < n)
    {s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Φ : ℝ → ℝ} (hΦ : IsSmoothingKernel Φ) {ε τ : ℝ} (hε : 0 < ε) (hτ₁ : τ < 1)
    (u : Fin n → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin p)) :
    {r : ℝ | τ ≤ empSmoothedScoreCdf s Φ ε u θ r}.Nonempty := by
  have h1 : (1 : ℝ) = (n : ℝ)⁻¹ * ∑ _ : Fin n, (1 : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact (inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn.ne')).symm
  have h_tendsto : Tendsto (fun r : ℝ ↦ empSmoothedScoreCdf s Φ ε u θ r) atTop (𝓝 1) := by
    rw [h1]
    exact tendsto_const_nhds.mul (tendsto_finset_sum' Finset.univ fun i _ ↦ hΦ.tendsto_atTop.comp
      ((tendsto_id.atTop_add (tendsto_const_nhds (x := -s θ (u i)))).atTop_div_const hε))
  obtain ⟨R, hR⟩ := eventually_atTop.1 (h_tendsto (Ioi_mem_nhds hτ₁))
  exact ⟨R, (hR R le_rfl).le⟩

/-- Helper lemma: for `0 < ε` and `0 < τ`, `{r : ℝ | τ ≤ empSmoothedScoreCdf s Φ ε u θ r}`
is bounded below. -/
private theorem empSmoothedScoreCdf_set_bddBelow {d p n : ℕ}
    {s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Φ : ℝ → ℝ} (hΦ : IsSmoothingKernel Φ) {ε τ : ℝ} (hε : 0 < ε) (hτ₀ : 0 < τ)
    (u : Fin n → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin p)) :
    BddBelow {r : ℝ | τ ≤ empSmoothedScoreCdf s Φ ε u θ r} := by
  have h_tendsto : Tendsto (fun r : ℝ ↦ empSmoothedScoreCdf s Φ ε u θ r) atBot (𝓝 0) := by
    rw [show (0 : ℝ) = (n : ℝ)⁻¹ * ∑ _ : Fin n, (0 : ℝ) by simp]
    exact tendsto_const_nhds.mul (tendsto_finset_sum' Finset.univ fun i _ ↦ hΦ.tendsto_atBot.comp
      ((tendsto_id.atBot_add (tendsto_const_nhds (x := -s θ (u i)))).atBot_div_const hε))
  obtain ⟨L, hL⟩ := eventually_atBot.1 (h_tendsto (Iio_mem_nhds hτ₀))
  refine ⟨L, fun r hr ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have h_mono := empSmoothedScoreCdf_mono s hΦ hε u θ hlt.le
  have hL_lt : empSmoothedScoreCdf s Φ ε u θ L < τ := hL L le_rfl
  change τ ≤ empSmoothedScoreCdf s Φ ε u θ r at hr
  linarith

/-- Measurability of `u ↦ empSmoothedQuantileRadius s Φ ε τ u θ` for `0 < n`, `0 < ε`, and
`0 < τ < 1`. -/
theorem measurable_empSmoothedQuantileRadius {d p n : ℕ} (hn : 0 < n)
    {s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Φ : ℝ → ℝ} (hΦ : IsSmoothingKernel Φ) {ε τ : ℝ} (hε : 0 < ε) (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    {θ : EuclideanSpace ℝ (Fin p)} (hs : Measurable (s θ)) :
    Measurable (fun u : Fin n → EuclideanSpace ℝ (Fin d) ↦
      empSmoothedQuantileRadius s Φ ε τ u θ) := by
  refine measurable_of_Iic fun q ↦ ?_
  have h_eq : {u : Fin n → EuclideanSpace ℝ (Fin d) |
      empSmoothedQuantileRadius s Φ ε τ u θ ≤ q} =
      {u : Fin n → EuclideanSpace ℝ (Fin d) | τ ≤ empSmoothedScoreCdf s Φ ε u θ q} := by
    ext u; simp only [mem_ofPred_eq]
    exact ⟨fun hle ↦ (apply_sInf_eq_of_continuous
        (empSmoothedScoreCdf_set_nonempty hn hΦ hε hτ₁ u θ)
        (empSmoothedScoreCdf_set_bddBelow hΦ hε hτ₀ u θ)
        (continuous_empSmoothedScoreCdf hΦ ε u θ).continuousAt).ge.trans
      (empSmoothedScoreCdf_mono s hΦ hε u θ hle),
      fun hq ↦ csInf_le (empSmoothedScoreCdf_set_bddBelow hΦ hε hτ₀ u θ) hq⟩
  change MeasurableSet {u : Fin n → EuclideanSpace ℝ (Fin d) |
    empSmoothedQuantileRadius s Φ ε τ u θ ≤ q}
  rw [h_eq]
  exact measurableSet_le measurable_const (measurable_const.mul
    (Finset.measurable_sum Finset.univ fun i _ ↦ hΦ.continuous.measurable.comp
      ((measurable_const.sub (hs.comp (measurable_pi_apply i))).div_const ε)))

/-- Helper lemma: Lipschitz bound in `r` for `empSmoothedScoreCdf`. -/
private theorem abs_empSmoothedScoreCdf_sub_le {d p n : ℕ}
    {s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Φ : ℝ → ℝ} (hΦ : IsSmoothingKernel Φ) {ε : ℝ} (hε : 0 < ε)
    {M_Φ : ℝ} (hM_Φ0 : 0 ≤ M_Φ) (hM_Φ : ∀ z, |deriv Φ z| ≤ M_Φ)
    (u : Fin n → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin p)) (r₁ r₂ : ℝ) :
    |empSmoothedScoreCdf s Φ ε u θ r₁ - empSmoothedScoreCdf s Φ ε u θ r₂| ≤
      (M_Φ / ε) * |r₁ - r₂| := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [empSmoothedScoreCdf, Nat.cast_zero, inv_zero, zero_mul, sub_self, abs_zero]
    positivity
  · rw [empSmoothedScoreCdf, empSmoothedScoreCdf, ← mul_sub,
      ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
    have h_sum : |∑ i : Fin n, (Φ ((r₁ - s θ (u i)) / ε) - Φ ((r₂ - s θ (u i)) / ε))| ≤
        (n : ℝ) * ((M_Φ / ε) * |r₁ - r₂|) :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
        abs_kernel_shift_sub_le hΦ hε hM_Φ0 hM_Φ (s θ (u i)) r₁ r₂).trans (by simp))
    calc (n : ℝ)⁻¹ * |∑ i : Fin n, (Φ ((r₁ - s θ (u i)) / ε) - Φ ((r₂ - s θ (u i)) / ε))|
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * ((M_Φ / ε) * |r₁ - r₂|)) :=
          mul_le_mul_of_nonneg_left h_sum (by positivity)
      _ = (M_Φ / ε) * |r₁ - r₂| := by
          rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn.ne'), one_mul]

/-! ### Section 2: Asymptotic Consistency of the Tuned Profiled Gradient -/

/-- An i.i.d. sample sequence `U : ℕ → Ω → EuclideanSpace ℝ (Fin d)` drawn from `P` on a
probability space `(Ω, μ)`. -/
def IsIIDSampleFrom {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (U : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  iIndepFun U μ ∧ ∀ i : ℕ, IdentDistrib (U i) id μ P

/-- Helper lemma: strong law of large numbers on `Fin n` averages for measurable functions of an
i.i.d. sample sequence. -/
private theorem tendsto_ae_empAverage {Ω E : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d))}
    {U : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hU : IsIIDSampleFrom μ P U)
    {g : EuclideanSpace ℝ (Fin d) → E} (hg_meas : Measurable g) (hg_int : Integrable g P) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, g (U i ω))
      atTop (𝓝 (∫ u, g u ∂P)) := by
  have h0 := strong_law_ae (fun i ω ↦ g (U i ω))
    (((hU.2 0).comp hg_meas).integrable_iff.2 hg_int)
    (fun i j hij ↦ (hU.1.indepFun hij).comp hg_meas hg_meas)
    (fun i ↦ ((hU.2 i).comp hg_meas).trans ((hU.2 0).comp hg_meas).symm)
  have hint_eq : ∫ x, g (U 0 x) ∂μ = ∫ u, g u ∂P := ((hU.2 0).comp hg_meas).integral_eq
  rw [hint_eq] at h0
  exact h0.mono fun ω hω ↦ hω.congr fun n ↦ by rw [← Fin.sum_univ_eq_sum_range]

/-- **Step 1 (Uniform almost-sure convergence of empirical smoothed CDF on `[ρ - δ, ρ + δ]`)**:
for any `η > 0`, almost surely for all sufficiently large `n`,
`sup_{r ∈ [ρ - δ, ρ + δ]} |F̂_{θ,ε}(r) - F_{θ,ε}(r)| < η`. -/
theorem tendsto_ae_empSmoothedScoreCdf_uniform {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω)
    {d p : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Φ : ℝ → ℝ} (hΦ : IsSmoothingKernel Φ) (hs : HasScoreDifferentiability P s)
    {ε : ℝ} (hε : 0 < ε) (θ : EuclideanSpace ℝ (Fin p))
    {U : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hU : IsIIDSampleFrom μ P U)
    (ρ : ℝ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ r ∈ Set.Icc (ρ - δ) (ρ + δ),
      |empSmoothedScoreCdf s Φ ε (fun i : Fin n ↦ U i ω) θ r -
        smoothedScoreCdf P s Φ ε θ r| < η := by
  obtain ⟨M_Φ, hM_Φ_pos, hM_Φ⟩ := hΦ.exists_pos_deriv_bound
  let L_F : ℝ := M_Φ / ε
  have hLF_pos : 0 < L_F := div_pos hM_Φ_pos hε
  obtain ⟨K, hK⟩ := exists_nat_gt (8 * L_F * δ / η)
  let h : ℝ := 2 * δ / ((K : ℝ) + 1)
  have hh_pos : 0 < h := div_pos (by positivity) (by positivity)
  have hh_lt : h < η / (4 * L_F) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hK' : 8 * L_F * δ < (K : ℝ) * η := (div_lt_iff₀ hη).1 hK
    nlinarith
  let grid : Fin (K + 2) → ℝ := fun k ↦ (ρ - δ) + (k : ℝ) * h
  have h_all_grid : ∀ᵐ ω ∂μ, ∀ k : Fin (K + 2),
      Tendsto (fun n : ℕ ↦ empSmoothedScoreCdf s Φ ε (fun i : Fin n ↦ U i ω) θ (grid k))
        atTop (𝓝 (smoothedScoreCdf P s Φ ε θ (grid k))) :=
    ae_all_iff.2 fun k ↦ tendsto_ae_empAverage μ hU
      (hΦ.continuous.measurable.comp ((measurable_const.sub (hs.measurable θ)).div_const ε))
      (Integrable.of_bound
        (hΦ.continuous.measurable.comp
          ((measurable_const.sub (hs.measurable θ)).div_const ε)).aestronglyMeasurable
        1 (ae_of_all P fun u ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hΦ.nonneg _)]; exact hΦ.le_one _))
  refine h_all_grid.mono fun ω hω ↦ ?_
  filter_upwards [eventually_all.2 fun k ↦
    Metric.tendsto_nhds.1 (hω k) (η / 4) (by positivity)] with n hn r hr
  have hr_nonneg : 0 ≤ (r - (ρ - δ)) / h := div_nonneg (by linarith [hr.1]) hh_pos.le
  let m : ℕ := Nat.floor ((r - (ρ - δ)) / h)
  have hm_le : m ≤ K + 1 := by
    rw [← Nat.cast_le (α := ℝ), Nat.cast_add, Nat.cast_one]
    calc (m : ℝ) ≤ (r - (ρ - δ)) / h := Nat.floor_le hr_nonneg
      _ ≤ (2 * δ) / h := div_le_div_of_nonneg_right (by linarith [hr.2]) hh_pos.le
      _ = (K : ℝ) + 1 := by
          dsimp only [h]; rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ (by positivity)]
  let k : Fin (K + 2) := ⟨m, Nat.lt_succ_of_le hm_le⟩
  have hk_le_r : grid k ≤ r := by
    dsimp only [grid, k]; linarith [(le_div_iff₀ hh_pos).1 (Nat.floor_le hr_nonneg)]
  have hr_lt_hk : r < grid k + h := by
    dsimp only [grid, k]
    linarith [(div_lt_iff₀ hh_pos).1 (Nat.lt_floor_add_one ((r - (ρ - δ)) / h))]
  have h_dist_rk : |r - grid k| < η / (4 * L_F) := by
    rw [abs_of_nonneg (sub_nonneg.2 hk_le_r)]; linarith
  have hLF_eq : L_F * (η / (4 * L_F)) = η / 4 := by field_simp [hLF_pos.ne']
  have h_lip_emp : |empSmoothedScoreCdf s Φ ε (fun i : Fin n ↦ U i ω) θ r -
      empSmoothedScoreCdf s Φ ε (fun i : Fin n ↦ U i ω) θ (grid k)| < η / 4 := by
    linarith [abs_empSmoothedScoreCdf_sub_le (s := s) hΦ hε hM_Φ_pos.le hM_Φ
      (fun i : Fin n ↦ U i ω) θ r (grid k), mul_lt_mul_of_pos_left h_dist_rk hLF_pos]
  have h_lip_pop :
      |smoothedScoreCdf P s Φ ε θ (grid k) - smoothedScoreCdf P s Φ ε θ r| < η / 4 := by
    have h1 := abs_smoothedScoreCdf_sub_le P hΦ (hs.measurable θ) hε hM_Φ_pos.le hM_Φ (grid k) r
    rw [abs_sub_comm (grid k) r] at h1
    linarith [mul_lt_mul_of_pos_left h_dist_rk hLF_pos]
  have h_grid_k : |empSmoothedScoreCdf s Φ ε (fun i : Fin n ↦ U i ω) θ (grid k) -
      smoothedScoreCdf P s Φ ε θ (grid k)| < η / 4 := Real.dist_eq _ _ ▸ hn k
  linarith [abs_sub_le (empSmoothedScoreCdf s Φ ε (fun i : Fin n ↦ U i ω) θ r)
      (empSmoothedScoreCdf s Φ ε (fun i : Fin n ↦ U i ω) θ (grid k))
      (smoothedScoreCdf P s Φ ε θ r),
    abs_sub_le (empSmoothedScoreCdf s Φ ε (fun i : Fin n ↦ U i ω) θ (grid k))
      (smoothedScoreCdf P s Φ ε θ (grid k)) (smoothedScoreCdf P s Φ ε θ r)]

/-- **Step 2 (Almost-sure quantile consistency)**:
`empSmoothedQuantileRadius s Φ ε τ (fun i : Fin n ↦ U i ω) θ → smoothedQuantileRadius P s Φ ε τ θ`
almost surely as `n → ∞`. -/
theorem tendsto_ae_empSmoothedQuantileRadius {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω)
    {d p : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Φ : ℝ → ℝ} (hΦ : IsSmoothingKernel Φ) (hs : HasScoreDifferentiability P s)
    {ε τ : ℝ} (hε : 0 < ε) (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (θ : EuclideanSpace ℝ (Fin p))
    {U : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hU : IsIIDSampleFrom μ P U) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
        empSmoothedQuantileRadius s Φ ε τ (fun i : Fin n ↦ U i ω) θ)
      atTop (𝓝 (smoothedQuantileRadius P s Φ ε τ θ)) := by
  let ρ : ℝ := smoothedQuantileRadius P s Φ ε τ θ
  have hF_ρ : smoothedScoreCdf P s Φ ε θ ρ = τ :=
    smoothedScoreCdf_smoothedQuantileRadius_eq P hΦ hs hε hτ₀ hτ₁ θ
  have h_strict := strictMono_smoothedScoreCdf P hΦ hs hε θ
  let η : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
  have hη_pos : ∀ m, 0 < η m := fun m ↦ one_div_pos.2 (by positivity)
  let γ : ℕ → ℝ := fun m ↦ min (τ - smoothedScoreCdf P s Φ ε θ (ρ - η m))
    (smoothedScoreCdf P s Φ ε θ (ρ + η m) - τ)
  have hγ_pos : ∀ m, 0 < γ m := fun m ↦ lt_min
    (sub_pos.2 (hF_ρ ▸ h_strict (sub_lt_self ρ (hη_pos m))))
    (sub_pos.2 (hF_ρ ▸ h_strict (lt_add_of_pos_right ρ (hη_pos m))))
  have h_rate : ∀ m : ℕ, ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      |empSmoothedScoreCdf s Φ ε (fun i : Fin n ↦ U i ω) θ (ρ - η m) -
        smoothedScoreCdf P s Φ ε θ (ρ - η m)| < γ m / 2 ∧
      |empSmoothedScoreCdf s Φ ε (fun i : Fin n ↦ U i ω) θ (ρ + η m) -
        smoothedScoreCdf P s Φ ε θ (ρ + η m)| < γ m / 2 := by
    intro m
    have hη_le : η m ≤ 1 := by
      dsimp only [η]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
    refine (tendsto_ae_empSmoothedScoreCdf_uniform μ P hΦ hs hε θ hU ρ zero_lt_one
      (half_pos (hγ_pos m))).mono fun ω hω ↦ ?_
    filter_upwards [hω] with n hn
    exact ⟨hn (ρ - η m) ⟨by linarith, by linarith [hη_pos m]⟩,
      hn (ρ + η m) ⟨by linarith [hη_pos m], by linarith⟩⟩
  refine (ae_all_iff.2 h_rate).mono fun ω hω ↦ Metric.tendsto_nhds.2 fun eps heps ↦ ?_
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / eps)
  filter_upwards [hω m, eventually_gt_atTop 0] with n ⟨h_left, h_right⟩ hn_pos
  have hη_lt_eps : η m < eps := by
    dsimp only [η]; rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 < (m : ℝ) * eps := (div_lt_iff₀ heps).1 hm
    nlinarith
  have hγ_half : γ m / 2 < γ m := half_lt_self (hγ_pos m)
  have hγ₁ : γ m ≤ τ - smoothedScoreCdf P s Φ ε θ (ρ - η m) := min_le_left _ _
  have hγ₂ : γ m ≤ smoothedScoreCdf P s Φ ε θ (ρ + η m) - τ := min_le_right _ _
  have hFn_left : empSmoothedScoreCdf s Φ ε (fun i : Fin n ↦ U i ω) θ (ρ - η m) < τ := by
    linarith [(abs_lt.1 h_left).2, hγ_half]
  have hFn_right : τ ≤ empSmoothedScoreCdf s Φ ε (fun i : Fin n ↦ U i ω) θ (ρ + η m) := by
    linarith [(abs_lt.1 h_right).1, hγ_half]
  have h_ub : empSmoothedQuantileRadius s Φ ε τ (fun i : Fin n ↦ U i ω) θ ≤ ρ + η m :=
    csInf_le (empSmoothedScoreCdf_set_bddBelow hΦ hε hτ₀ _ θ) hFn_right
  have h_lb : ρ - η m ≤ empSmoothedQuantileRadius s Φ ε τ (fun i : Fin n ↦ U i ω) θ := by
    refine le_csInf (empSmoothedScoreCdf_set_nonempty hn_pos hΦ hε hτ₁ _ θ) fun r hr ↦ ?_
    by_contra hlt; push Not at hlt
    have h_mono := empSmoothedScoreCdf_mono s hΦ hε (fun i : Fin n ↦ U i ω) θ hlt.le
    change τ ≤ empSmoothedScoreCdf s Φ ε (fun i : Fin n ↦ U i ω) θ r at hr
    linarith
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- **Step 3 (Almost-sure quantile sensitivity consistency)**:
`empQuantileSensitivity s Φ ε τ (fun i : Fin n ↦ U i ω) θ` converges almost surely as `n → ∞`
to `∇_θ ρ_{P,ε}(θ)`. -/
theorem tendsto_ae_empQuantileSensitivity {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω)
    {d p : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Φ : ℝ → ℝ} (hΦ : IsSmoothingKernel Φ) (hs : HasScoreDifferentiability P s)
    {ε τ : ℝ} (hε : 0 < ε) (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (θ : EuclideanSpace ℝ (Fin p))
    {U : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hU : IsIIDSampleFrom μ P U) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
        empQuantileSensitivity s Φ ε τ (fun i : Fin n ↦ U i ω) θ)
      atTop
      (𝓝 ((∫ u, deriv Φ ((smoothedQuantileRadius P s Φ ε τ θ - s θ u) / ε) ∂P)⁻¹ •
        ∫ u, deriv Φ ((smoothedQuantileRadius P s Φ ε τ θ - s θ u) / ε) •
          gradient (fun θ' ↦ s θ' u) θ ∂P)) := by
  let ρ : ℝ := smoothedQuantileRadius P s Φ ε τ θ
  obtain ⟨M_Φ, hM_Φ_pos, hM_Φ⟩ := hΦ.exists_pos_deriv_bound
  obtain ⟨M_s, hM_s_int, hM_s_bd⟩ := hs.2.2
  let M_s' : EuclideanSpace ℝ (Fin d) → ℝ := hM_s_int.1.mk M_s
  have hMs'_meas : Measurable M_s' := hM_s_int.1.measurable_mk
  have hMs'_int : Integrable M_s' P := hM_s_int.congr hM_s_int.1.ae_eq_mk
  have hφ_meas : Measurable (deriv Φ) := hΦ.uniformContinuous_deriv.continuous.measurable
  have hg_meas : Measurable (fun u ↦ gradient (fun θ' ↦ s θ' u) θ) := hs.measurable_gradient θ
  let f_N : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p) :=
    fun u ↦ deriv Φ ((ρ - s θ u) / ε) • gradient (fun θ' ↦ s θ' u) θ
  let f_D : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ deriv Φ ((ρ - s θ u) / ε)
  have hfD_meas : Measurable f_D :=
    hφ_meas.comp ((measurable_const.sub (hs.measurable θ)).div_const ε)
  have hfN_meas : Measurable f_N := hfD_meas.smul hg_meas
  have hfD_int : Integrable f_D P :=
    Integrable.of_bound hfD_meas.aestronglyMeasurable M_Φ
      (ae_of_all P fun u ↦ by rw [Real.norm_eq_abs]; exact hM_Φ _)
  have hfN_int : Integrable f_N P :=
    (hM_s_int.const_mul M_Φ).mono' hfN_meas.aestronglyMeasurable
      ((hM_s_bd θ).mono fun u hu ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hM_Φ _) hu (norm_nonneg _) hM_Φ_pos.le)
  have h_slln_M : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n, M_s' (U i ω)) atTop (𝓝 (∫ u, M_s' u ∂P)) :=
    (tendsto_ae_empAverage μ hU hMs'_meas hMs'_int).mono fun ω hω ↦
      hω.congr fun n ↦ by simp only [smul_eq_mul]
  have h_ae_P : ∀ᵐ u ∂P, ‖gradient (fun θ' ↦ s θ' u) θ‖ ≤ M_s' u :=
    hM_s_int.1.ae_eq_mk.mp ((hM_s_bd θ).mono fun u hle hu ↦ hle.trans_eq hu)
  have h_ae_dom : ∀ᵐ ω ∂μ, ∀ i : ℕ, ‖gradient (fun θ' ↦ s θ' (U i ω)) θ‖ ≤ M_s' (U i ω) :=
    ae_all_iff.2 fun i ↦
      (hU.2 i).symm.ae_snd (p := fun u ↦ ‖gradient (fun θ' ↦ s θ' u) θ‖ ≤ M_s' u)
        (measurableSet_le hg_meas.norm hMs'_meas) h_ae_P
  have hD_pos : 0 < ∫ u, f_D u ∂P := by
    have h1 := deriv_smoothedScoreCdf_pos P hΦ hs hε θ ρ
    rw [deriv_smoothedScoreCdf_eq P hΦ hs hε θ ρ] at h1
    exact pos_of_mul_pos_right h1 (inv_nonneg.2 hε.le)
  filter_upwards [tendsto_ae_empSmoothedQuantileRadius μ P hΦ hs hε hτ₀ hτ₁ θ hU,
    tendsto_ae_empAverage μ hU hfN_meas hfN_int,
    tendsto_ae_empAverage μ hU hfD_meas hfD_int, h_slln_M, h_ae_dom] with
    ω hρ_lim hN_lim hD_lim hM_lim hdom
  have h_wt_unif : ∀ δ_φ > 0, ∀ᶠ n : ℕ in atTop, ∀ i : Fin n,
      |empQuantileWeight s Φ ε τ (fun j : Fin n ↦ U j ω) θ i - f_D (U i ω)| < δ_φ := by
    intro δ_φ hδ_φ
    obtain ⟨δ_u, hδ_u_pos, hδ_u⟩ := Metric.uniformContinuous_iff.1 hΦ.uniformContinuous_deriv
      δ_φ hδ_φ
    filter_upwards [Metric.tendsto_nhds.1 hρ_lim (ε * δ_u) (mul_pos hε hδ_u_pos)] with n hn i
    rw [empQuantileWeight_apply]; refine hδ_u ?_
    rw [Real.dist_eq,
      show (empSmoothedQuantileRadius s Φ ε τ (fun j : Fin n ↦ U j ω) θ - s θ (U i ω)) / ε -
        (ρ - s θ (U i ω)) / ε =
        (empSmoothedQuantileRadius s Φ ε τ (fun j : Fin n ↦ U j ω) θ - ρ) / ε by ring,
      abs_div, abs_of_pos hε, div_lt_iff₀ hε]
    rw [Real.dist_eq, mul_comm] at hn; exact hn
  have hD_hat_lim : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n, empQuantileWeight s Φ ε τ (fun j : Fin n ↦ U j ω) θ i)
      atTop (𝓝 (∫ u, f_D u ∂P)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (Metric.tendsto_nhds.2 fun eps heps ↦ ?_)
    simp only [Real.dist_eq, sub_zero, Real.norm_eq_abs, abs_abs]
    filter_upwards [h_wt_unif (eps / 2) (half_pos heps),
      Metric.tendsto_nhds.1 hD_lim (eps / 2) (half_pos heps),
      eventually_gt_atTop 0] with n hwt hD hn_pos
    have h_diff_avg : |(n : ℝ)⁻¹ * ∑ i : Fin n,
        empQuantileWeight s Φ ε τ (fun j : Fin n ↦ U j ω) θ i -
        (n : ℝ)⁻¹ * ∑ i : Fin n, f_D (U i ω)| ≤ eps / 2 := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
      calc (n : ℝ)⁻¹ * |∑ i : Fin n,
              (empQuantileWeight s Φ ε τ (fun j : Fin n ↦ U j ω) θ i - f_D (U i ω))|
          ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
              |empQuantileWeight s Φ ε τ (fun j : Fin n ↦ U j ω) θ i - f_D (U i ω)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, (eps / 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hwt i).le) (by positivity)
        _ = eps / 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn_pos.ne'), one_mul]
    rw [Real.dist_eq, smul_eq_mul] at hD
    linarith [abs_sub_le ((n : ℝ)⁻¹ * ∑ i : Fin n,
      empQuantileWeight s Φ ε τ (fun j : Fin n ↦ U j ω) θ i)
      ((n : ℝ)⁻¹ * ∑ i : Fin n, f_D (U i ω)) (∫ u, f_D u ∂P)]
  have hN_hat_lim : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ • ∑ i : Fin n, empQuantileWeight s Φ ε τ (fun j : Fin n ↦ U j ω) θ i •
        gradient (fun θ' ↦ s θ' (U i ω)) θ)
      atTop (𝓝 (∫ u, f_N u ∂P)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (Metric.tendsto_nhds.2 fun eps heps ↦ ?_)
    simp only [Real.dist_eq, sub_zero, abs_norm]
    let M_bar : ℝ := |∫ u, M_s' u ∂P| + 1
    have hM_bar_pos : 0 < M_bar := by positivity
    filter_upwards [h_wt_unif (eps / (2 * M_bar)) (div_pos heps (by positivity)),
      Metric.tendsto_nhds.1 hM_lim 1 zero_lt_one,
      Metric.tendsto_nhds.1 hN_lim (eps / 2) (half_pos heps),
      eventually_gt_atTop 0] with n hwt hM hN hn_pos
    have hM_bound : (n : ℝ)⁻¹ * ∑ i : Fin n, M_s' (U i ω) ≤ M_bar := by
      rw [Real.dist_eq, abs_lt] at hM; linarith [le_abs_self (∫ u, M_s' u ∂P)]
    have h_diff_vec : ‖(n : ℝ)⁻¹ • ∑ i : Fin n,
        empQuantileWeight s Φ ε τ (fun j : Fin n ↦ U j ω) θ i •
          gradient (fun θ' ↦ s θ' (U i ω)) θ -
        (n : ℝ)⁻¹ • ∑ i : Fin n, f_N (U i ω)‖ ≤ eps / 2 := by
      rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      have h_term : ∀ i : Fin n,
          ‖empQuantileWeight s Φ ε τ (fun j : Fin n ↦ U j ω) θ i •
              gradient (fun θ' ↦ s θ' (U i ω)) θ - f_N (U i ω)‖ ≤
            (eps / (2 * M_bar)) * M_s' (U i ω) := fun i ↦ by
        dsimp only [f_N]; rw [← sub_smul, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hwt i).le (hdom i) (norm_nonneg _) (by positivity)
      have h_sum_le : ‖∑ i : Fin n,
          (empQuantileWeight s Φ ε τ (fun j : Fin n ↦ U j ω) θ i •
            gradient (fun θ' ↦ s θ' (U i ω)) θ - f_N (U i ω))‖ ≤
          (eps / (2 * M_bar)) * ∑ i : Fin n, M_s' (U i ω) := by
        calc ‖∑ i : Fin n,
              (empQuantileWeight s Φ ε τ (fun j : Fin n ↦ U j ω) θ i •
                gradient (fun θ' ↦ s θ' (U i ω)) θ - f_N (U i ω))‖
            ≤ ∑ i : Fin n, ‖empQuantileWeight s Φ ε τ (fun j : Fin n ↦ U j ω) θ i •
                gradient (fun θ' ↦ s θ' (U i ω)) θ - f_N (U i ω)‖ := norm_sum_le _ _
          _ ≤ ∑ i : Fin n, (eps / (2 * M_bar)) * M_s' (U i ω) :=
              Finset.sum_le_sum fun i _ ↦ h_term i
          _ = (eps / (2 * M_bar)) * ∑ i : Fin n, M_s' (U i ω) := by rw [Finset.mul_sum]
      calc (n : ℝ)⁻¹ * ‖∑ i : Fin n,
              (empQuantileWeight s Φ ε τ (fun j : Fin n ↦ U j ω) θ i •
                gradient (fun θ' ↦ s θ' (U i ω)) θ - f_N (U i ω))‖
          ≤ (eps / (2 * M_bar)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, M_s' (U i ω)) := by
            linarith [mul_le_mul_of_nonneg_left h_sum_le (inv_nonneg.2 (Nat.cast_nonneg n))]
        _ ≤ (eps / (2 * M_bar)) * M_bar := mul_le_mul_of_nonneg_left hM_bound (by positivity)
        _ = eps / 2 := by field_simp [hM_bar_pos.ne']
    rw [dist_eq_norm] at hN
    linarith [norm_sub_le_norm_sub_add_norm_sub
      ((n : ℝ)⁻¹ • ∑ i : Fin n, empQuantileWeight s Φ ε τ (fun j : Fin n ↦ U j ω) θ i •
        gradient (fun θ' ↦ s θ' (U i ω)) θ)
      ((n : ℝ)⁻¹ • ∑ i : Fin n, f_N (U i ω)) (∫ u, f_N u ∂P)]
  refine ((hD_hat_lim.inv₀ hD_pos.ne').smul hN_hat_lim).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn_pos
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn_pos.ne'
  rw [empQuantileSensitivity_apply, mul_inv, inv_inv, smul_smul]
  congr 1; field_simp [hn_ne]

/-- Helper lemma (almost-sure form, `thm:consistency-eps`, Step 4): convergence of the empirical
profiled gradient estimator to the envelope-plus-quantile sensitivity expression. -/
private theorem tendsto_ae_empProfiledGrad {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω)
    {d p m : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d))}
    {w : Fin m → EuclideanSpace ℝ (Fin d)}
    {s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Φ : ℝ → ℝ} (hΦ : IsSmoothingKernel Φ) (hs : HasScoreDifferentiability P s)
    {ε τ : ℝ} (hε : 0 < ε) (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (θ : EuclideanSpace ℝ (Fin p))
    {U : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hU : IsIIDSampleFrom μ P U)
    (μStar : ℝ → Fin m → ℝ)
    (hμ_cont : ContinuousAt μStar (smoothedQuantileRadius P s Φ ε τ θ))
    (hσ_cont : ∀ j : Fin m, ContinuousAt
      (fun r : ℝ ↦ gradient (fun θ' ↦ Convex.supportFun (uncertaintySet (C θ') r) (w j)) θ)
      (smoothedQuantileRadius P s Φ ε τ θ)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
        empProfiledGrad C w s Φ ε τ (fun i : Fin n ↦ U i ω) θ
          (μStar (empSmoothedQuantileRadius s Φ ε τ (fun i : Fin n ↦ U i ω) θ)))
      atTop
      (𝓝 (envelopeShapeGrad C w θ (smoothedQuantileRadius P s Φ ε τ θ)
            (μStar (smoothedQuantileRadius P s Φ ε τ θ)) +
          envelopeRadiusGrad C w θ (μStar (smoothedQuantileRadius P s Φ ε τ θ)) •
            ((∫ u, deriv Φ ((smoothedQuantileRadius P s Φ ε τ θ - s θ u) / ε) ∂P)⁻¹ •
              ∫ u, deriv Φ ((smoothedQuantileRadius P s Φ ε τ θ - s θ u) / ε) •
                gradient (fun θ' ↦ s θ' u) θ ∂P))) := by
  have hH_cont : ContinuousAt (fun r : ℝ ↦ envelopeShapeGrad C w θ r (μStar r))
      (smoothedQuantileRadius P s Φ ε τ θ) :=
    tendsto_finset_sum' Finset.univ fun j _ ↦ ((continuousAt_pi.1 hμ_cont j)).smul (hσ_cont j)
  have hG_cont : ContinuousAt (fun r : ℝ ↦ envelopeRadiusGrad C w θ (μStar r))
      (smoothedQuantileRadius P s Φ ε τ θ) :=
    tendsto_finset_sum' Finset.univ fun j _ ↦
      ((continuousAt_pi.1 hμ_cont j)).mul continuousAt_const
  filter_upwards [tendsto_ae_empSmoothedQuantileRadius μ P hΦ hs hε hτ₀ hτ₁ θ hU,
    tendsto_ae_empQuantileSensitivity μ P hΦ hs hε hτ₀ hτ₁ θ hU] with ω hρ_lim hg_lim
  exact (hH_cont.tendsto.comp hρ_lim).add ((hG_cont.tendsto.comp hρ_lim).smul hg_lim)

/-- Helper lemma (convergence in probability, `thm:consistency-eps`): convergence of `ĝ_ε(θ)` to
the envelope-plus-quantile sensitivity expression. -/
private theorem tendstoInMeasure_empProfiledGrad {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d p m : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d))}
    {w : Fin m → EuclideanSpace ℝ (Fin d)}
    {s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Φ : ℝ → ℝ} (hΦ : IsSmoothingKernel Φ) (hs : HasScoreDifferentiability P s)
    {ε τ : ℝ} (hε : 0 < ε) (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (θ : EuclideanSpace ℝ (Fin p))
    {U : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hU : IsIIDSampleFrom μ P U)
    (μStar : ℝ → Fin m → ℝ)
    (hμ_cont : ContinuousAt μStar (smoothedQuantileRadius P s Φ ε τ θ))
    (hμ_meas : Measurable μStar)
    (hσ_cont : ∀ j : Fin m, ContinuousAt
      (fun r : ℝ ↦ gradient (fun θ' ↦ Convex.supportFun (uncertaintySet (C θ') r) (w j)) θ)
      (smoothedQuantileRadius P s Φ ε τ θ))
    (hσ_meas : ∀ j : Fin m, Measurable
      (fun r : ℝ ↦ gradient (fun θ' ↦ Convex.supportFun (uncertaintySet (C θ') r) (w j)) θ)) :
    TendstoInMeasure μ
      (fun (n : ℕ) (ω : Ω) ↦
        empProfiledGrad C w s Φ ε τ (fun i : Fin n ↦ U i ω) θ
          (μStar (empSmoothedQuantileRadius s Φ ε τ (fun i : Fin n ↦ U i ω) θ)))
      atTop
      (fun _ ↦
        envelopeShapeGrad C w θ (smoothedQuantileRadius P s Φ ε τ θ)
          (μStar (smoothedQuantileRadius P s Φ ε τ θ)) +
        envelopeRadiusGrad C w θ (μStar (smoothedQuantileRadius P s Φ ε τ θ)) •
          ((∫ u, deriv Φ ((smoothedQuantileRadius P s Φ ε τ θ - s θ u) / ε) ∂P)⁻¹ •
            ∫ u, deriv Φ ((smoothedQuantileRadius P s Φ ε τ θ - s θ u) / ε) •
              gradient (fun θ' ↦ s θ' u) θ ∂P)) := by
  refine tendstoInMeasure_of_tendsto_ae (fun n ↦ ?_)
    (tendsto_ae_empProfiledGrad μ P hΦ hs hε hτ₀ hτ₁ θ hU μStar hμ_cont hσ_cont)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h_const : (fun ω : Ω ↦
        empProfiledGrad C w s Φ ε τ (fun i : Fin 0 ↦ U i ω) θ
          (μStar (empSmoothedQuantileRadius s Φ ε τ (fun i : Fin 0 ↦ U i ω) θ))) =
        fun _ ↦ empProfiledGrad C w s Φ ε τ Fin.elim0 θ
          (μStar (empSmoothedQuantileRadius s Φ ε τ Fin.elim0 θ)) := by
      ext ω; rw [show (fun i : Fin 0 ↦ U i ω) = Fin.elim0 from funext fun i ↦ i.elim0]
    rw [h_const]; exact aestronglyMeasurable_const
  · have hU_n : AEMeasurable (fun ω (i : Fin n) ↦ U i ω) μ :=
      AEMeasurable.of_eval fun i ↦ (hU.2 i).aemeasurable_fst
    have hρ_meas := measurable_empSmoothedQuantileRadius hn hΦ hε hτ₀ hτ₁ (hs.measurable θ)
    have hφ_meas := hΦ.uniformContinuous_deriv.continuous.measurable
    have h_arg_meas : ∀ i : Fin n, Measurable (fun u : Fin n → EuclideanSpace ℝ (Fin d) ↦
        (empSmoothedQuantileRadius s Φ ε τ u θ - s θ (u i)) / ε) := fun i ↦
      (hρ_meas.sub ((hs.measurable θ).comp (measurable_pi_apply i))).div_const ε
    have h_den := Finset.measurable_sum Finset.univ fun i _ ↦ hφ_meas.comp (h_arg_meas i)
    have h_num := Finset.measurable_sum Finset.univ fun i _ ↦
      (hφ_meas.comp (h_arg_meas i)).smul ((hs.measurable_gradient θ).comp (measurable_pi_apply i))
    have h_rad_meas : Measurable (fun u : Fin n → EuclideanSpace ℝ (Fin d) ↦
        envelopeRadiusGrad C w θ (μStar (empSmoothedQuantileRadius s Φ ε τ u θ))) := by
      simp only [envelopeRadiusGrad_apply]
      exact Finset.measurable_sum Finset.univ
        (f := fun (j : Fin m) (u : Fin n → EuclideanSpace ℝ (Fin d)) ↦
          μStar (empSmoothedQuantileRadius s Φ ε τ u θ) j *
            Convex.supportFun (uncertaintySet (C θ) 1) (w j))
        fun j _ ↦ ((measurable_pi_apply j).comp (hμ_meas.comp hρ_meas)).mul measurable_const
    have h_grad_meas : Measurable (fun u : Fin n → EuclideanSpace ℝ (Fin d) ↦
        empProfiledGrad C w s Φ ε τ u θ (μStar (empSmoothedQuantileRadius s Φ ε τ u θ))) :=
      (Finset.measurable_sum Finset.univ
        (f := fun (j : Fin m) (u : Fin n → EuclideanSpace ℝ (Fin d)) ↦
          μStar (empSmoothedQuantileRadius s Φ ε τ u θ) j •
            gradient (fun θ' ↦ Convex.supportFun (uncertaintySet (C θ')
              (empSmoothedQuantileRadius s Φ ε τ u θ)) (w j)) θ)
        fun j _ ↦ ((measurable_pi_apply j).comp (hμ_meas.comp hρ_meas)).smul
          ((hσ_meas j).comp hρ_meas)).add
        (h_rad_meas.smul (h_den.inv.smul h_num))
    exact (h_grad_meas.comp_aemeasurable hU_n).aestronglyMeasurable

/-- **Main consistency theorem (almost-sure form with literal profiled objective gradient,
`thm:consistency-eps`)**: under i.i.d. tuning samples `(A1)`, smoothing and score regularity
`(A2)–(A3)`, local convexity, Slater, support smoothness, differentiability of `V`, dual
optimality near `ρ_{P,ε}(θ)` and dual continuity `(A4)–(A5)` at `(θ, ρ_{P,ε}(θ))`, the empirical
profiled gradient estimator `ĝ_ε(θ)` converges almost surely as `n → ∞` to
`gradient (smoothedProfiledObjective P X f a w b C s Φ ε τ) θ`. -/
theorem tendsto_ae_empProfiledGrad_eq_gradient {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω)
    {d p n_x m : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {X : Set (EuclideanSpace ℝ (Fin n_x))} {f : EuclideanSpace ℝ (Fin n_x) → WithTop ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin n_x) → ℝ}
    {w : Fin m → EuclideanSpace ℝ (Fin d)} {b : Fin m → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d))}
    {s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Φ : ℝ → ℝ} (hΦ : IsSmoothingKernel Φ) (hs : HasScoreDifferentiability P s)
    {ε τ : ℝ} (hε : 0 < ε) (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (θ : EuclideanSpace ℝ (Fin p))
    (hθ : θ ∈ interior Θ) (hC : ∀ θ' ∈ Θ, Convex.IsOriginConvexBody (C θ'))
    (hρ_pos : 0 < smoothedQuantileRadius P s Φ ε τ θ)
    (hX : Convex ℝ X)
    (hf : Convex ℝ {p : EuclideanSpace ℝ (Fin n_x) × ℝ | f p.1 ≤ (p.2 : WithTop ℝ)})
    (ha : ∀ j, ConvexOn ℝ X (a j))
    (hslater : HasSlaterCondition X f a w b (C θ) (smoothedQuantileRadius P s Φ ε τ θ))
    (hsmooth : HasSupportSmoothness Θ C w)
    {U : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hU : IsIIDSampleFrom μ P U)
    (μStar : ℝ → Fin m → ℝ)
    (hμ_dual : ∀ᶠ r in 𝓝 (smoothedQuantileRadius P s Φ ε τ θ),
      μStar r ∈ dualOptimizerSet X f a w b (C θ) r)
    (hdiff : DifferentiableAt ℝ
      (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦
        (robustValue X f a w b (C q.1) q.2).toReal)
      (θ, smoothedQuantileRadius P s Φ ε τ θ))
    (hμ_cont : ContinuousAt μStar (smoothedQuantileRadius P s Φ ε τ θ))
    (hσ_cont : ∀ j : Fin m, ContinuousAt
      (fun r : ℝ ↦ gradient (fun θ' ↦ Convex.supportFun (uncertaintySet (C θ') r) (w j)) θ)
      (smoothedQuantileRadius P s Φ ε τ θ)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
        empProfiledGrad C w s Φ ε τ (fun i : Fin n ↦ U i ω) θ
          (μStar (empSmoothedQuantileRadius s Φ ε τ (fun i : Fin n ↦ U i ω) θ)))
      atTop
      (𝓝 (gradient (smoothedProfiledObjective P X f a w b C s Φ ε τ) θ)) := by
  have hμ := hμ_dual.self_of_nhds
  have hgrad := (hasGradientAt_smoothedProfiledObjective_of_differentiable P hθ hC hΦ hs hε hτ₀
    hτ₁ hρ_pos hX hf ha hslater hsmooth hμ hdiff).gradient
  rw [hgrad]
  exact tendsto_ae_empProfiledGrad μ P hΦ hs hε hτ₀ hτ₁ θ hU μStar hμ_cont hσ_cont

/-- **Main consistency theorem (convergence in probability with literal profiled objective
gradient, `thm:consistency-eps`)**: under the hypotheses of
`tendsto_ae_empProfiledGrad_eq_gradient` together with measurability of the dual selector and
support-gradient maps, `ĝ_ε(θ)` converges in probability (`TendstoInMeasure`) as `n → ∞` to
`gradient (smoothedProfiledObjective P X f a w b C s Φ ε τ) θ`. -/
theorem tendstoInMeasure_empProfiledGrad_eq_gradient {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d p n_x m : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {X : Set (EuclideanSpace ℝ (Fin n_x))} {f : EuclideanSpace ℝ (Fin n_x) → WithTop ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin n_x) → ℝ}
    {w : Fin m → EuclideanSpace ℝ (Fin d)} {b : Fin m → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d))}
    {s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Φ : ℝ → ℝ} (hΦ : IsSmoothingKernel Φ) (hs : HasScoreDifferentiability P s)
    {ε τ : ℝ} (hε : 0 < ε) (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (θ : EuclideanSpace ℝ (Fin p))
    (hθ : θ ∈ interior Θ) (hC : ∀ θ' ∈ Θ, Convex.IsOriginConvexBody (C θ'))
    (hρ_pos : 0 < smoothedQuantileRadius P s Φ ε τ θ)
    (hX : Convex ℝ X)
    (hf : Convex ℝ {p : EuclideanSpace ℝ (Fin n_x) × ℝ | f p.1 ≤ (p.2 : WithTop ℝ)})
    (ha : ∀ j, ConvexOn ℝ X (a j))
    (hslater : HasSlaterCondition X f a w b (C θ) (smoothedQuantileRadius P s Φ ε τ θ))
    (hsmooth : HasSupportSmoothness Θ C w)
    {U : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hU : IsIIDSampleFrom μ P U)
    (μStar : ℝ → Fin m → ℝ)
    (hμ_dual : ∀ᶠ r in 𝓝 (smoothedQuantileRadius P s Φ ε τ θ),
      μStar r ∈ dualOptimizerSet X f a w b (C θ) r)
    (hdiff : DifferentiableAt ℝ
      (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦
        (robustValue X f a w b (C q.1) q.2).toReal)
      (θ, smoothedQuantileRadius P s Φ ε τ θ))
    (hμ_cont : ContinuousAt μStar (smoothedQuantileRadius P s Φ ε τ θ))
    (hμ_meas : Measurable μStar)
    (hσ_cont : ∀ j : Fin m, ContinuousAt
      (fun r : ℝ ↦ gradient (fun θ' ↦ Convex.supportFun (uncertaintySet (C θ') r) (w j)) θ)
      (smoothedQuantileRadius P s Φ ε τ θ))
    (hσ_meas : ∀ j : Fin m, Measurable
      (fun r : ℝ ↦ gradient (fun θ' ↦ Convex.supportFun (uncertaintySet (C θ') r) (w j)) θ)) :
    TendstoInMeasure μ
      (fun (n : ℕ) (ω : Ω) ↦
        empProfiledGrad C w s Φ ε τ (fun i : Fin n ↦ U i ω) θ
          (μStar (empSmoothedQuantileRadius s Φ ε τ (fun i : Fin n ↦ U i ω) θ)))
      atTop
      (fun _ ↦ gradient (smoothedProfiledObjective P X f a w b C s Φ ε τ) θ) := by
  have hμ := hμ_dual.self_of_nhds
  have hgrad := (hasGradientAt_smoothedProfiledObjective_of_differentiable P hθ hC hΦ hs hε hτ₀
    hτ₁ hρ_pos hX hf ha hslater hsmooth hμ hdiff).gradient
  simp_rw [hgrad]
  exact tendstoInMeasure_empProfiledGrad μ P hΦ hs hε hτ₀ hτ₁ θ hU μStar hμ_cont hμ_meas
    hσ_cont hσ_meas

/-- Non-vacuity witness showing that `IsSmoothingKernel`, `HasScoreDifferentiability`,
`IsIIDSampleFrom`, local Slater and unique dual attainment, and the consistency theorems
`tendsto_ae_empProfiledGrad_eq_gradient` and `tendstoInMeasure_empProfiledGrad_eq_gradient` are
jointly satisfied on a non-degenerate continuous distribution with the normalized arctangent
kernel. -/
theorem exists_smoothed_consistency_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (P : Measure (EuclideanSpace ℝ (Fin 2))) (_ : IsProbabilityMeasure P)
      (X : Set (EuclideanSpace ℝ (Fin 1))) (f : EuclideanSpace ℝ (Fin 1) → WithTop ℝ)
      (a : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ) (w : Fin 1 → EuclideanSpace ℝ (Fin 2))
      (b : Fin 1 → ℝ) (Θ : Set (EuclideanSpace ℝ (Fin 1)))
      (C : EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 2)))
      (s : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (Φ : ℝ → ℝ) (ε τ : ℝ) (θ : EuclideanSpace ℝ (Fin 1))
      (U : ℕ → Ω → EuclideanSpace ℝ (Fin 2)) (μStar : ℝ → Fin 1 → ℝ),
      IsSmoothingKernel Φ ∧ HasScoreDifferentiability P s ∧
        0 < ε ∧ 0 < τ ∧ τ < 1 ∧ 0 < smoothedQuantileRadius P s Φ ε τ θ ∧
        θ ∈ interior Θ ∧ (∀ θ' ∈ Θ, Convex.IsOriginConvexBody (C θ')) ∧
        HasSlaterCondition X f a w b (C θ) (smoothedQuantileRadius P s Φ ε τ θ) ∧
        HasSupportSmoothness Θ C w ∧
        μStar (smoothedQuantileRadius P s Φ ε τ θ) ∈
          dualOptimizerSet X f a w b (C θ) (smoothedQuantileRadius P s Φ ε τ θ) ∧
        (∀ᶠ r in 𝓝 (smoothedQuantileRadius P s Φ ε τ θ),
          μStar r ∈ dualOptimizerSet X f a w b (C θ) r) ∧
        Subsingleton (dualOptimizerSet X f a w b (C θ) (smoothedQuantileRadius P s Φ ε τ θ)) ∧
        IsIIDSampleFrom μ P U ∧
        (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
          empSmoothedQuantileRadius s Φ ε τ (fun i : Fin n ↦ U i ω) θ)
          atTop (𝓝 (smoothedQuantileRadius P s Φ ε τ θ))) ∧
        (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
          empQuantileSensitivity s Φ ε τ (fun i : Fin n ↦ U i ω) θ)
          atTop
          (𝓝 ((∫ u, deriv Φ ((smoothedQuantileRadius P s Φ ε τ θ - s θ u) / ε) ∂P)⁻¹ •
            ∫ u, deriv Φ ((smoothedQuantileRadius P s Φ ε τ θ - s θ u) / ε) •
              gradient (fun θ' ↦ s θ' u) θ ∂P))) ∧
        (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
          empProfiledGrad C w s Φ ε τ (fun i : Fin n ↦ U i ω) θ
            (μStar (empSmoothedQuantileRadius s Φ ε τ (fun i : Fin n ↦ U i ω) θ)))
          atTop (𝓝 (gradient (smoothedProfiledObjective P X f a w b C s Φ ε τ) θ))) ∧
        TendstoInMeasure μ
          (fun (n : ℕ) (ω : Ω) ↦
            empProfiledGrad C w s Φ ε τ (fun i : Fin n ↦ U i ω) θ
              (μStar (empSmoothedQuantileRadius s Φ ε τ (fun i : Fin n ↦ U i ω) θ)))
          atTop
          (fun _ ↦ gradient (smoothedProfiledObjective P X f a w b C s Φ ε τ) θ) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_inner : inner ℝ e₀ e₀ = 1 := by rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
  have he₁_0 : e₁ 0 = 1 := by simp [e₁]
  have h_coord₁ : ∀ θ' : EuclideanSpace ℝ (Fin 1), inner ℝ e₁ θ' = θ' 0 := fun θ' ↦ by
    simp [e₁, EuclideanSpace.inner_single_left]
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ t • e₀
  have hγ_cont : Continuous γ := continuous_id.smul continuous_const
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hμ₀_prob : IsProbabilityMeasure μ₀ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]⟩
  let P : Measure (EuclideanSpace ℝ (Fin 2)) := μ₀.map γ
  have hP_prob : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hγ_cont.aemeasurable).mpr hμ₀_prob
  let Ω := ℕ → EuclideanSpace ℝ (Fin 2)
  let μ : Measure Ω := Measure.infinitePi fun _ : ℕ ↦ P
  let U : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun i ω ↦ ω i
  have hU : IsIIDSampleFrom μ P U :=
    ⟨iIndepFun_infinitePi (fun _ ↦ measurable_id), fun i ↦
      ⟨(measurable_pi_apply i).aemeasurable, aemeasurable_id,
        (Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ P) i).trans Measure.map_id.symm⟩⟩
  let s : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun θ' u ↦ inner ℝ e₀ u * θ' 0
  have hs_eq : ∀ u : EuclideanSpace ℝ (Fin 2), (fun θ' : EuclideanSpace ℝ (Fin 1) ↦ s θ' u) =
      fun θ' ↦ inner ℝ e₀ u * inner ℝ e₁ θ' := fun u ↦ by
    ext θ'; simp [s, e₁, EuclideanSpace.inner_single_left]
  have hs_diff_u : ∀ (u : EuclideanSpace ℝ (Fin 2)) (θ' : EuclideanSpace ℝ (Fin 1)),
      HasGradientAt (fun θ'' : EuclideanSpace ℝ (Fin 1) ↦ s θ'' u)
        (inner ℝ e₀ u • e₁) θ' := by
    intro u θ'
    rw [hs_eq u, hasGradientAt_iff_hasFDerivAt]
    refine ((innerSL ℝ e₁).hasFDerivAt.const_mul (inner ℝ e₀ u)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [innerSL_apply_apply]
  have hs : HasScoreDifferentiability P s := by
    refine ⟨fun u ↦ ?_, fun θ' ↦ ((innerSL ℝ e₀).continuous.measurable).mul measurable_const,
      fun u ↦ ‖u‖, ?_, fun θ' ↦ ae_of_all P fun u ↦ ?_⟩
    · rw [hs_eq u]; exact contDiff_const.mul (innerSL ℝ e₁).contDiff
    · have h_null : P {u : EuclideanSpace ℝ (Fin 2) | ‖u‖ ≤ 1}ᶜ = 0 := by
        rw [Measure.map_apply hγ_cont.measurable
          (measurableSet_le continuous_norm.measurable measurable_const).compl]
        have h_sub : γ ⁻¹' {u | ‖u‖ ≤ 1}ᶜ ∩ Set.Ioo 0 1 = ∅ := by
          ext t; simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_ofPred_eq, not_le,
            mem_Ioo, mem_empty_iff_false, iff_false, not_and, γ]
          intro _ ht0 ht1
          have h_norm : ‖t • e₀‖ = t := by
            rw [norm_smul, Real.norm_of_nonneg ht0.le, he₀_norm, mul_one]
          linarith
        rw [Measure.restrict_apply' measurableSet_Ioo, h_sub, measure_empty]
      have h_ae : ∀ᵐ u ∂P, ‖u‖ ≤ 1 := ae_iff.2 (by convert h_null using 2)
      exact Integrable.of_bound continuous_norm.aestronglyMeasurable 1
        (h_ae.mono fun u hu ↦ by rwa [Real.norm_eq_abs, abs_norm])
    · have hg_eq := (hs_diff_u u θ').gradient
      rw [hg_eq, norm_smul, Real.norm_eq_abs, show ‖e₁‖ = 1 by simp [e₁], mul_one]
      calc |inner ℝ e₀ u| ≤ ‖e₀‖ * ‖u‖ := abs_real_inner_le_norm e₀ u
        _ = ‖u‖ := by simp [e₀]
  let Φ : ℝ → ℝ := fun z ↦ Real.arctan z / Real.pi + 1 / 2
  have hΦ : IsSmoothingKernel Φ := isSmoothingKernel_arctan
  have hρ_pos : 0 < smoothedQuantileRadius P s Φ 1 (1 / 2) e₁ := by
    let ρ : ℝ := smoothedQuantileRadius P s Φ 1 (1 / 2) e₁
    have hF_ρ : smoothedScoreCdf P s Φ 1 e₁ ρ = 1 / 2 :=
      smoothedScoreCdf_smoothedQuantileRadius_eq P hΦ hs zero_lt_one (by norm_num) (by norm_num) e₁
    have hF_zero_lt : smoothedScoreCdf P s Φ 1 e₁ 0 < 1 / 2 := by
      have hmap : smoothedScoreCdf P s Φ 1 e₁ 0 = ∫ t : ℝ, Φ (-t) ∂μ₀ := by
        rw [smoothedScoreCdf_def]
        have hcont_fn : Continuous (fun u : EuclideanSpace ℝ (Fin 2) ↦ Φ ((0 - s e₁ u) / 1)) :=
          hΦ.continuous.comp ((continuous_const.sub
            ((innerSL ℝ e₀).continuous.mul continuous_const)).div_const 1)
        rw [MeasureTheory.integral_map hγ_cont.measurable.aemeasurable
          hcont_fn.aestronglyMeasurable]
        refine integral_congr_ae (ae_of_all μ₀ fun t ↦ ?_)
        have hs_val : s e₁ (γ t) = t := by
          dsimp only [s, γ]; rw [real_inner_smul_right, he₀_inner, he₁_0, mul_one, mul_one]
        simp [hs_val]
      let c : ℝ := 1 / 2 - Φ (-1 / 2)
      have hc_pos : 0 < c := by
        have harc : Real.arctan (-1 / 2) < 0 := by
          by_contra hge
          push Not at hge
          have hsin : 0 ≤ Real.sin (Real.arctan (-1 / 2)) :=
            Real.sin_nonneg_of_nonneg_of_le_pi hge
              ((Real.arctan_lt_pi_div_two _).le.trans (by linarith [Real.pi_pos]))
          have hcos : 0 < Real.cos (Real.arctan (-1 / 2)) :=
            Real.cos_pos_of_mem_Ioo
              ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
          have htan : 0 ≤ Real.tan (Real.arctan (-1 / 2)) := by
            rw [Real.tan_eq_sin_div_cos]; exact div_nonneg hsin hcos.le
          rw [Real.tan_arctan] at htan
          linarith
        dsimp only [c, Φ]
        linarith [div_neg_of_neg_of_pos harc Real.pi_pos]
      let g : ℝ → ℝ := (fun _ ↦ 1 / 2) - (Set.Ioo (1 / 2 : ℝ) 1).indicator (fun _ ↦ c)
      have h_le : ∀ᵐ t ∂μ₀, Φ (-t) ≤ g t := by
        refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_
        dsimp only [g, Pi.sub_apply]
        by_cases ht2 : t ∈ Set.Ioo (1 / 2 : ℝ) 1
        · rw [Set.indicator_of_mem ht2]
          dsimp only [c]; linarith [hΦ.monotone (by linarith [ht2.1] : -t ≤ -1 / 2)]
        · rw [Set.indicator_of_notMem ht2]
          have hΦ0 : Φ 0 = 1 / 2 := by simp [Φ]
          linarith [hΦ.monotone (by linarith [ht.1] : -t ≤ 0), hΦ0]
      have h_int_Φ : Integrable (fun t : ℝ ↦ Φ (-t)) μ₀ :=
        Integrable.of_bound (hΦ.continuous.comp continuous_neg).aestronglyMeasurable 1
          (ae_of_all μ₀ fun t ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hΦ.nonneg _)]
            exact hΦ.le_one _)
      have h_int_const : Integrable (fun _ : ℝ ↦ (1 / 2 : ℝ)) μ₀ := integrable_const (1 / 2)
      have h_int_ind : Integrable ((Set.Ioo (1 / 2 : ℝ) 1).indicator (fun _ ↦ c)) μ₀ :=
        (integrableOn_const (by simp)).indicator measurableSet_Ioo
      have h_mono := integral_mono_ae h_int_Φ (h_int_const.sub h_int_ind) h_le
      have h_sub : ∫ t : ℝ, g t ∂μ₀ =
          (∫ _ : ℝ, (1 / 2 : ℝ) ∂μ₀) -
            ∫ t : ℝ, (Set.Ioo (1 / 2 : ℝ) 1).indicator (fun _ ↦ c) t ∂μ₀ :=
        integral_sub h_int_const h_int_ind
      have h_c1 : ∫ _ : ℝ, (1 / 2 : ℝ) ∂μ₀ = 1 / 2 := by simp
      have h_c2 : ∫ t : ℝ, (Set.Ioo (1 / 2 : ℝ) 1).indicator (fun _ ↦ c) t ∂μ₀ = c / 2 := by
        rw [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, Measure.real,
          Measure.restrict_apply measurableSet_Ioo,
          show Set.Ioo (1 / 2 : ℝ) 1 ∩ Set.Ioo 0 1 = Set.Ioo (1 / 2 : ℝ) 1 by
            ext t; simp only [mem_inter_iff, mem_Ioo]
            exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by linarith [h.1], h.2⟩⟩,
          Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num)]
        ring
      change ∫ t : ℝ, Φ (-t) ∂μ₀ ≤ ∫ t : ℝ, g t ∂μ₀ at h_mono
      linarith [hmap, h_mono, h_sub, h_c1, h_c2, hc_pos]
    by_contra hle
    have h_mono := (strictMono_smoothedScoreCdf P hΦ hs zero_lt_one e₁).monotone (not_lt.1 hle)
    linarith [hF_ρ, hF_zero_lt, h_mono]
  let Θ : Set (EuclideanSpace ℝ (Fin 1)) := {θ' | 0 < θ' 0}
  let C : EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun θ' ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (θ' 0)
  have hΘ_open : IsOpen Θ :=
    (show Θ = {θ' : EuclideanSpace ℝ (Fin 1) | 0 < innerSL ℝ e₁ θ'} by
      ext θ'; simp [Θ, h_coord₁]) ▸ isOpen_lt continuous_const (innerSL ℝ e₁).continuous
  have hθ_int : e₁ ∈ interior Θ := hΘ_open.interior_eq.symm ▸ by simp [Θ, e₁]
  have hC_reg : ∀ θ' ∈ Θ, Convex.IsOriginConvexBody (C θ') := fun θ' hθ' ↦
    Convex.isOriginConvexBody_closedBall hθ'
  let X : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
  let f : EuclideanSpace ℝ (Fin 1) → WithTop ℝ := fun x ↦ (((x 0) ^ 2 : ℝ) : WithTop ℝ)
  let a : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ -x 0
  let w : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e₀
  let b : Fin 1 → ℝ := fun _ ↦ 0
  have hf_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin 1) × ℝ | f p.1 ≤ (p.2 : WithTop ℝ)} := by
    rintro ⟨x₁, r₁⟩ hr₁ ⟨x₂, r₂⟩ hr₂ t₁ t₂ ht₁ ht₂ ht
    simp only [f, mem_ofPred_eq, WithTop.coe_le_coe] at hr₁ hr₂ ⊢
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
    have h_id : t₁ * (x₁ 0) ^ 2 + t₂ * (x₂ 0) ^ 2 - (t₁ * x₁ 0 + t₂ * x₂ 0) ^ 2 =
        t₁ * t₂ * (x₁ 0 - x₂ 0) ^ 2 := by
      calc t₁ * (x₁ 0) ^ 2 + t₂ * (x₂ 0) ^ 2 - (t₁ * x₁ 0 + t₂ * x₂ 0) ^ 2
          = (t₁ + t₂) * (t₁ * (x₁ 0) ^ 2 + t₂ * (x₂ 0) ^ 2) -
              (t₁ * x₁ 0 + t₂ * x₂ 0) ^ 2 := by rw [ht, one_mul]
        _ = t₁ * t₂ * (x₁ 0 - x₂ 0) ^ 2 := by ring
    nlinarith [mul_nonneg (mul_nonneg ht₁ ht₂) (sq_nonneg (x₁ 0 - x₂ 0))]
  have ha_conv : ∀ j : Fin 1, ConvexOn ℝ X (a j) := fun _ ↦
    ⟨convex_univ, fun x₁ _ x₂ _ t₁ t₂ _ _ _ ↦ by
      simp only [a, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]; linarith⟩
  have h_sup_ball : ∀ (θ' : EuclideanSpace ℝ (Fin 1)), 0 < θ' 0 →
      Convex.supportFun (C θ') e₀ = θ' 0 := fun θ' hθ' ↦ by
    rw [Convex.supportFun_closedBall hθ'.le e₀, he₀_norm, mul_one]
  have h_sup_eq : ∀ (θ' : EuclideanSpace ℝ (Fin 1)) (r : ℝ), 0 < θ' 0 → 0 < r →
      Convex.supportFun (uncertaintySet (C θ') r) e₀ = r * θ' 0 := fun θ' r hθ' hr ↦ by
    rw [supportFun_uncertaintySet_eq_mul (hC_reg θ' hθ') hr e₀, h_sup_ball θ' hθ']
  have hsmooth : HasSupportSmoothness Θ C w := fun _ r hr ↦
    (contDiff_const.mul (innerSL ℝ e₁).contDiff).contDiffOn.congr fun θ' hθ' ↦ by
      rw [h_sup_eq θ' r hθ' hr, innerSL_apply_apply, h_coord₁]
  let ρ : ℝ := smoothedQuantileRadius P s Φ 1 (1 / 2) e₁
  have hslater : HasSlaterCondition X f a w b (C e₁) ρ := by
    refine ⟨⟨0, fun x _ ↦ WithTop.coe_le_coe.2 (sq_nonneg (x 0))⟩, (ρ + 1) • e₁,
      interior_subset_intrinsicInterior (by simp [X]), WithTop.coe_lt_top _, fun _ ↦ ?_⟩
    rw [h_sup_eq e₁ ρ (by simp [e₁]) hρ_pos]
    simp [a, b, he₁_0]
  let μStar : ℝ → Fin 1 → ℝ := fun r _ ↦ 2 * r
  have h_dual_eval : ∀ r : ℝ, 0 < r → ∀ ν : Fin 1 → ℝ,
      lagrangeDual X f a w b (C e₁) r ν = ((r ^ 2 - (ν 0 - 2 * r) ^ 2 / 4 : ℝ) : EReal) := by
    intro r hr ν; rw [lagrangeDual_eq_iInf]
    have h_sup_val : Convex.supportFun (uncertaintySet (C e₁) r) e₀ = r := by
      rw [h_sup_eq e₁ r (by simp [e₁]) hr, he₁_0, mul_one]
    have h_term : ∀ x : EuclideanSpace ℝ (Fin 1),
        ((f x).toEReal + ((∑ j : Fin 1, ν j * (a j x +
            Convex.supportFun (uncertaintySet (C e₁) r) (w j) - b j) : ℝ) : EReal)) =
        ((((x 0 - ν 0 / 2) ^ 2 + (r ^ 2 - (ν 0 - 2 * r) ^ 2 / 4) : ℝ) : EReal)) := fun x ↦ by
      simp only [f, a, w, b, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        h_sup_val, sub_zero, WithTop.toEReal_coe, ← EReal.coe_add]; congr 1; ring
    refine le_antisymm ?_ (le_iInf₂ fun x _ ↦ by
      rw [h_term x, EReal.coe_le_coe_iff]; linarith [sq_nonneg (x 0 - ν 0 / 2)])
    refine (iInf₂_le ((ν 0 / 2) • e₁) (mem_univ _)).trans_eq ?_
    rw [h_term]; simp [he₁_0]
  have hμ_dual_pos : ∀ r : ℝ, 0 < r → μStar r ∈ dualOptimizerSet X f a w b (C e₁) r := by
    intro r hr
    refine ⟨fun _ ↦ by dsimp only [μStar]; linarith [hr], fun ν _ ↦ ?_⟩
    rw [h_dual_eval r hr ν, h_dual_eval r hr (μStar r), EReal.coe_le_coe_iff]
    dsimp only [μStar]
    nlinarith [sq_nonneg (ν 0 - 2 * r)]
  have hμ_mem : μStar ρ ∈ dualOptimizerSet X f a w b (C e₁) ρ := hμ_dual_pos ρ hρ_pos
  have hμ_nhds : ∀ᶠ r in 𝓝 ρ, μStar r ∈ dualOptimizerSet X f a w b (C e₁) r := by
    filter_upwards [isOpen_Ioi.mem_nhds hρ_pos] with r hr
    exact hμ_dual_pos r hr
  have huniq : Subsingleton (dualOptimizerSet X f a w b (C e₁) ρ) := by
    refine ⟨fun ⟨μ₁, hμ₁⟩ ⟨μ₂, hμ₂⟩ ↦ Subtype.ext ?_⟩
    have h_eq : ∀ ν ∈ dualOptimizerSet X f a w b (C e₁) ρ, ν = μStar ρ := fun ν hν ↦ by
      have h_le := hν.2 (μStar ρ) fun _ ↦ by dsimp only [μStar]; linarith [hρ_pos]
      rw [h_dual_eval ρ hρ_pos (μStar ρ), h_dual_eval ρ hρ_pos ν, EReal.coe_le_coe_iff] at h_le
      dsimp only [μStar] at h_le ⊢
      have h_m0 : ν 0 = 2 * ρ :=
        sub_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm (by linarith) (sq_nonneg _)))
      ext j; fin_cases j; exact h_m0
    change μ₁ = μ₂; rw [h_eq μ₁ hμ₁, h_eq μ₂ hμ₂]
  have hdiff : DifferentiableAt ℝ
      (fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦ (robustValue X f a w b (C q.1) q.2).toReal)
      (e₁, ρ) :=
    (hasFDerivAt_robustValue_of_unique_dual hθ_int hC_reg hρ_pos convex_univ hf_conv ha_conv
      hslater hsmooth hμ_mem huniq).differentiableAt
  have hμ_cont : ContinuousAt μStar ρ :=
    (continuous_pi fun _ ↦ continuous_const.mul continuous_id).continuousAt
  have hμ_meas : Measurable μStar :=
    (continuous_pi fun _ ↦ continuous_const.mul continuous_id).measurable
  have h_grad_sup : (fun r : ℝ ↦
      gradient (fun θ' ↦ Convex.supportFun (uncertaintySet (C θ') r) e₀) e₁) =
      fun r : ℝ ↦ max r 0 • e₁ := by
    ext r j
    by_cases hr : 0 < r
    · have h_ev : (fun θ' : EuclideanSpace ℝ (Fin 1) ↦
          Convex.supportFun (uncertaintySet (C θ') r) e₀) =ᶠ[𝓝 e₁] fun θ' ↦
            inner ℝ (r • e₁) θ' := by
        filter_upwards [hΘ_open.mem_nhds (by simp [Θ, e₁] : e₁ ∈ Θ)] with θ' hθ'
        rw [h_sup_eq θ' r hθ' hr, real_inner_smul_left, h_coord₁, mul_comm]
      have hgd : HasGradientAt (fun θ' ↦ Convex.supportFun (uncertaintySet (C θ') r) e₀)
          (r • e₁) e₁ := by
        rw [hasGradientAt_iff_hasFDerivAt]
        exact (innerSL ℝ (r • e₁)).hasFDerivAt.congr_of_eventuallyEq h_ev
      rw [hgd.gradient, max_eq_left hr.le]
    · have hr_le : r ≤ 0 := not_lt.1 hr
      have h_ev : (fun θ' : EuclideanSpace ℝ (Fin 1) ↦
          Convex.supportFun (uncertaintySet (C θ') r) e₀) =ᶠ[𝓝 e₁] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hΘ_open.mem_nhds (by simp [Θ, e₁] : e₁ ∈ Θ)] with θ' hθ'
        rcases hr_le.eq_or_lt with rfl | hr_lt
        · rw [supportFun_uncertaintySet_eq_mul_of_nonneg (hC_reg θ' hθ') le_rfl e₀, zero_mul]
        · have hu_empty : uncertaintySet (C θ') r = ∅ := by
            ext u; simp only [mem_uncertaintySet_iff, mem_empty_iff_false, iff_false]
            linarith [unitGauge_nonneg (C θ') u]
          rw [hu_empty, Convex.supportFun_def]
          simp
      have hgd : HasGradientAt (fun θ' ↦ Convex.supportFun (uncertaintySet (C θ') r) e₀) 0 e₁ :=
        (hasGradientAt_const e₁ (0 : ℝ)).congr_of_eventuallyEq h_ev
      rw [hgd.gradient, max_eq_right hr_le, zero_smul]
  have hσ_cont : ∀ j : Fin 1, ContinuousAt
      (fun r : ℝ ↦ gradient (fun θ' ↦ Convex.supportFun (uncertaintySet (C θ') r) (w j)) e₁)
      ρ := fun _ ↦
    ((continuous_id.max continuous_const).smul continuous_const).continuousAt.congr
      (Eventually.of_forall fun r ↦ (congrFun h_grad_sup r).symm)
  have hσ_meas : ∀ j : Fin 1, Measurable
      (fun r : ℝ ↦ gradient (fun θ' ↦ Convex.supportFun (uncertaintySet (C θ') r) (w j)) e₁) :=
      fun _ ↦ by
    dsimp only [w]
    rw [h_grad_sup]
    exact ((continuous_id.max continuous_const).smul continuous_const).measurable
  refine ⟨Ω, inferInstance, μ, inferInstance, P, hP_prob, X, f, a, w, b, Θ, C, s, Φ, 1, 1 / 2,
    e₁, U, μStar, hΦ, hs, zero_lt_one, by norm_num, by norm_num, hρ_pos, hθ_int, hC_reg,
    hslater, hsmooth, hμ_mem, hμ_nhds, huniq, hU,
    tendsto_ae_empSmoothedQuantileRadius μ P hΦ hs zero_lt_one (by norm_num) (by norm_num) _ hU,
    tendsto_ae_empQuantileSensitivity μ P hΦ hs zero_lt_one (by norm_num) (by norm_num) _ hU,
    tendsto_ae_empProfiledGrad_eq_gradient μ P hΦ hs zero_lt_one (by norm_num) (by norm_num)
      e₁ hθ_int hC_reg hρ_pos convex_univ hf_conv ha_conv hslater hsmooth hU μStar hμ_nhds hdiff
      hμ_cont hσ_cont,
    tendstoInMeasure_empProfiledGrad_eq_gradient μ P hΦ hs zero_lt_one (by norm_num) (by norm_num)
      e₁ hθ_int hC_reg hρ_pos convex_univ hf_conv ha_conv hslater hsmooth hU μStar hμ_nhds hdiff
      hμ_cont hμ_meas hσ_cont hσ_meas⟩

end

end Papers.arxiv_2604_05167
