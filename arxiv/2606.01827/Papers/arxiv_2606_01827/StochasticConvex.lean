module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Oikonomou, Nicolas Loizou,
   "Adaptive Sharpness-Aware Minimization with a Polyak-type Step size: A Theory-Grounded
   Scheduler", arXiv:2606.01827 (main.tex), https://arxiv.org/abs/2606.01827.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2606_01827.StochasticDescent

/-!
# Stochastic Convergence Guarantees for General Convex Objectives

Formalization of the Section 3.2 general convex convergence theorem,
its interpolation and constant-step-size specializations, and full-batch deterministic recovery for
*Adaptive Sharpness-Aware Minimization with a Polyak-type Step size* (`arXiv:2606.01827`).

## Main declarations

- General convex stochastic convergence and specializations:
  `Papers.arxiv_2606_01827.usamStochPolyak_convex_avg_gap_rate`,
  `Papers.arxiv_2606_01827.usamStochPolyak_convex_rate`,
  `Papers.arxiv_2606_01827.usamStochPolyak_convex_interpolation_rate`,
  `Papers.arxiv_2606_01827.usamStochPolyak_convex_interpolation_uncapped_rate`,
  `Papers.arxiv_2606_01827.usamStochPolyak_convex_constant_rate`,
  `Papers.arxiv_2606_01827.usamStochPolyak_full_batch_eq_det`.

## Source correspondence

Formalizes Section 3.2 (`\label{thm:stoch-convex}` and post-theorem specialization remarks) and the
convex proof in Appendix D.2 of `main.tex` (`arXiv:2606.01827`).

## Formalization Notes

In `\label{thm:stoch-convex}`, the paper writes `\rho \le 1 / L_{\max}` while dividing by `\alpha`
in the convergence bound (at `\rho = 1 / L_{\max}`, `\alpha = 0`). Theorem
`Papers.arxiv_2606_01827.usamStochPolyak_convex_rate` requires `ρ < 1 / L_max`, and
`Counterexamples` provides a compiling counterexample at `ρ = 1 / L_max`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal Gradient InnerProductSpace MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2606_01827

section CesaroIntegralHelper

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma integral_cesaroAvg_sub_le_avg_integral {Ω : Type*} [MeasurableSpace Ω]
    {μm : Measure Ω} [IsProbabilityMeasure μm] {n : ℕ}
    {S : ℕ → Ω → Finset (Fin n)} (hS_meas : ∀ t, Measurable (S t))
    (step : Finset (Fin n) → E → E)
    {f_comp : Fin n → E → ℝ} (hf_conv : ∀ i, ConvexOn ℝ univ (f_comp i))
    (x₀ xStar : E) {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, (finiteSumObj f_comp
        (cesaroAvg (fun t ↦ batchIter step (fun k ↦ S k ω) x₀ t) T) -
        finiteSumObj f_comp xStar) ∂μm ≤
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, (finiteSumObj f_comp (batchIter step (fun k ↦ S k ω) x₀ t) -
          finiteSumObj f_comp xStar) ∂μm := by
  have hf_all_conv : ConvexOn ℝ univ (finiteSumObj f_comp) := convexOn_finiteSumObj hf_conv
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hint_lhs : Integrable (fun ω ↦ finiteSumObj f_comp
      (cesaroAvg (fun t ↦ batchIter step (fun k ↦ S k ω) x₀ t) T) -
      finiteSumObj f_comp xStar) μm := by
    let g' : (Fin T → Finset (Fin n)) → ℝ := fun u ↦
      finiteSumObj f_comp (cesaroAvg (fun t ↦ batchTraj step x₀ t
        (fun k : Fin t ↦ if hkt : k.1 < T then u ⟨k.1, hkt⟩ else ∅)) T) -
      finiteSumObj f_comp xStar
    have heq : (fun ω ↦ finiteSumObj f_comp
        (cesaroAvg (fun t ↦ batchIter step (fun k ↦ S k ω) x₀ t) T) -
        finiteSumObj f_comp xStar) =
        fun ω ↦ g' (fun k : Fin T ↦ S k ω) := by
      ext ω
      dsimp only [g']
      congr 2
      rw [cesaroAvg_def, cesaroAvg_def]
      congr 1
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [Finset.mem_range] at ht
      rw [batchIter_eq_batchTraj]
      congr 1
      ext k
      simp [k.isLt.trans ht]
    rw [heq]
    exact integrable_batchTraj_comp hS_meas T g'
  have hint_term : ∀ t ∈ Finset.range T, Integrable (fun ω ↦ finiteSumObj f_comp
      (batchIter step (fun k ↦ S k ω) x₀ t) - finiteSumObj f_comp xStar) μm :=
    fun t _ ↦ integrable_batchIter_obj_sub hS_meas step (finiteSumObj f_comp) x₀ xStar t
  have hint_rhs : Integrable (fun ω ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      (finiteSumObj f_comp (batchIter step (fun k ↦ S k ω) x₀ t) -
        finiteSumObj f_comp xStar)) μm :=
    (integrable_finsetSum (Finset.range T) hint_term).const_mul (T : ℝ)⁻¹
  have hpt : ∀ ω, finiteSumObj f_comp
      (cesaroAvg (fun t ↦ batchIter step (fun k ↦ S k ω) x₀ t) T) -
      finiteSumObj f_comp xStar ≤
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        (finiteSumObj f_comp (batchIter step (fun k ↦ S k ω) x₀ t) -
          finiteSumObj f_comp xStar) := fun ω ↦ by
    have hj := convexOn_apply_cesaroAvg_le hf_all_conv
      (fun t ↦ batchIter step (fun k ↦ S k ω) x₀ t) hT
    have hconst : (T : ℝ)⁻¹ * ∑ _t ∈ Finset.range T, finiteSumObj f_comp xStar =
        finiteSumObj f_comp xStar := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hT_pos.ne', one_mul]
    rw [Finset.sum_sub_distrib, mul_sub, hconst]
    exact sub_le_sub_right hj (finiteSumObj f_comp xStar)
  have hint_mono := integral_mono hint_lhs hint_rhs hpt
  rwa [integral_const_mul, integral_finsetSum (Finset.range T) hint_term] at hint_mono

end CesaroIntegralHelper

section StochasticConvex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Stochastic $\mathcal{O}(1 / T)$ convergence of expected average optimality gap for convex
objectives**:
`(T : ℝ)⁻¹ * ∑ t < T, E[f(x^t) - f^*] ≤ ‖x₀ - x^*‖^2 / (α * T) + (2 * γ_b - α) / α * σ^2`. -/
theorem usamStochPolyak_convex_avg_gap_rate {Ω : Type*} [MeasurableSpace Ω] {μm : Measure Ω}
    [IsProbabilityMeasure μm] {n τ : ℕ} (hτ1 : 1 ≤ τ) (hτn : τ ≤ n)
    {S : ℕ → Ω → Finset (Fin n)} (hS_meas : ∀ t, Measurable (S t))
    (hS_indep : iIndepFun S μm)
    (hS_law : ∀ t, μm.map (S t) =
      Measure.uniformOfFinset ((Finset.univ : Finset (Fin n)).powersetCard τ))
    {f_comp : Fin n → E → ℝ} {L_comp : Fin n → ℝ} {ellStar : Finset (Fin n) → ℝ}
    {L_max ρ γ_b : ℝ} (x₀ : E) (hL_max : 0 < L_max)
    (hf_conv : ∀ i, ConvexOn ℝ univ (f_comp i))
    (hL : ∀ i, TauCeti.HasLipschitzGrad (L_comp i) (f_comp i) (∇ (f_comp i)))
    (hle : ∀ i, L_comp i ≤ L_max)
    {xStar : E}
    (hlow : ∀ S' ∈ (Finset.univ : Finset (Fin n)).powersetCard τ,
      ∀ y : E, ellStar S' ≤ miniBatchObj f_comp S' y)
    (hρ0 : 0 ≤ ρ) (hρL : ρ < 1 / L_max) (hγb : 0 < γ_b) {T : ℕ} (hT : 1 ≤ T) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, (finiteSumObj f_comp
          (usamStochPolyakIter f_comp ellStar ρ γ_b (fun k ↦ S k ω) x₀ t) -
          finiteSumObj f_comp xStar) ∂μm ≤
      ‖x₀ - xStar‖ ^ 2 / (usamAlpha L_max ρ γ_b * T) +
        (2 * γ_b - usamAlpha L_max ρ γ_b) / usamAlpha L_max ρ γ_b *
          usamVarianceMeasure n τ f_comp ellStar xStar := by
  set α := usamAlpha L_max ρ γ_b
  set σsq := usamVarianceMeasure n τ f_comp ellStar xStar
  have hα_pos : 0 < α := usamAlpha_pos hL_max hρL hγb
  let u : ℕ → ℝ := fun k ↦
    ∫ ω, ‖usamStochPolyakIter f_comp ellStar ρ γ_b (fun j ↦ S j ω) x₀ k - xStar‖ ^ 2 ∂μm
  let g : ℕ → ℝ := fun k ↦
    ∫ ω, (finiteSumObj f_comp
      (usamStochPolyakIter f_comp ellStar ρ γ_b (fun j ↦ S j ω) x₀ k) -
      finiteSumObj f_comp xStar) ∂μm
  have hsum_step : ∑ t ∈ Finset.range T, (α * g t) ≤
      ∑ t ∈ Finset.range T, (u t - u (t + 1) + (2 * γ_b - α) * σsq) := by
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hdesc := usamStochPolyak_stochastic_descent hτ1 hτn hS_meas hS_indep hS_law x₀ hL_max
      hf_conv hL hle hlow hρ0 hρL.le hγb.le xStar t
    dsimp only [u, g, α, σsq]
    linarith
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_range_sub' u T, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at hsum_step
  have hu0 : u 0 = ‖x₀ - xStar‖ ^ 2 := by
    dsimp only [u]
    simp [usamStochPolyakIter_def, integral_const, probReal_univ]
  have huT : 0 ≤ u T := integral_nonneg fun _ ↦ sq_nonneg _
  have hsum_le : α * ∑ t ∈ Finset.range T, g t ≤
      ‖x₀ - xStar‖ ^ 2 + (T : ℝ) * ((2 * γ_b - α) * σsq) := by
    linarith
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hαT_pos : 0 < α * T := mul_pos hα_pos hT_pos
  have hdiv := div_le_div_of_nonneg_right hsum_le hαT_pos.le
  have hlhs : (α * ∑ t ∈ Finset.range T, g t) / (α * T) =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, g t := by
    have hα0 : α ≠ 0 := hα_pos.ne'
    have hT0 : (T : ℝ) ≠ 0 := hT_pos.ne'
    field_simp
  have hrhs : (‖x₀ - xStar‖ ^ 2 + (T : ℝ) * ((2 * γ_b - α) * σsq)) / (α * T) =
      ‖x₀ - xStar‖ ^ 2 / (α * T) + (2 * γ_b - α) / α * σsq := by
    have hα0 : α ≠ 0 := hα_pos.ne'
    have hT0 : (T : ℝ) ≠ 0 := hT_pos.ne'
    field_simp
  rw [hlhs, hrhs] at hdiv
  exact hdiv

/-- **Stochastic $\mathcal{O}(1 / T)$ convergence for convex objectives**:
`E[f(\overline{x}^T) - f^*] ≤ ‖x₀ - x^*‖^2 / (α * T) + (2 * γ_b - α) / α * σ^2`. -/
theorem usamStochPolyak_convex_rate {Ω : Type*} [MeasurableSpace Ω] {μm : Measure Ω}
    [IsProbabilityMeasure μm] {n τ : ℕ} (hτ1 : 1 ≤ τ) (hτn : τ ≤ n)
    {S : ℕ → Ω → Finset (Fin n)} (hS_meas : ∀ t, Measurable (S t))
    (hS_indep : iIndepFun S μm)
    (hS_law : ∀ t, μm.map (S t) =
      Measure.uniformOfFinset ((Finset.univ : Finset (Fin n)).powersetCard τ))
    {f_comp : Fin n → E → ℝ} {L_comp : Fin n → ℝ} {ellStar : Finset (Fin n) → ℝ}
    {L_max ρ γ_b : ℝ} (x₀ : E) (hL_max : 0 < L_max)
    (hf_conv : ∀ i, ConvexOn ℝ univ (f_comp i))
    (hL : ∀ i, TauCeti.HasLipschitzGrad (L_comp i) (f_comp i) (∇ (f_comp i)))
    (hle : ∀ i, L_comp i ≤ L_max)
    {xStar : E}
    (hlow : ∀ S' ∈ (Finset.univ : Finset (Fin n)).powersetCard τ,
      ∀ y : E, ellStar S' ≤ miniBatchObj f_comp S' y)
    (hρ0 : 0 ≤ ρ) (hρL : ρ < 1 / L_max) (hγb : 0 < γ_b) {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, (finiteSumObj f_comp
        (cesaroAvg (fun t ↦ usamStochPolyakIter f_comp ellStar ρ γ_b (fun k ↦ S k ω) x₀ t) T) -
        finiteSumObj f_comp xStar) ∂μm ≤
      ‖x₀ - xStar‖ ^ 2 / (usamAlpha L_max ρ γ_b * T) +
        (2 * γ_b - usamAlpha L_max ρ γ_b) / usamAlpha L_max ρ γ_b *
          usamVarianceMeasure n τ f_comp ellStar xStar := by
  have hrate_avg := usamStochPolyak_convex_avg_gap_rate hτ1 hτn hS_meas hS_indep hS_law x₀ hL_max
    hf_conv hL hle hlow hρ0 hρL hγb hT (xStar := xStar)
  simp_rw [usamStochPolyakIter_def] at hrate_avg ⊢
  exact (integral_cesaroAvg_sub_le_avg_integral hS_meas
    (usamStochPolyakStep f_comp ellStar ρ γ_b) hf_conv x₀ xStar hT).trans hrate_avg

/-- Convex interpolation specialization with finite cap: when `σ^2 = 0` and
`γ_b ≥ 1 / (2 * L_max)`, the neighborhood term vanishes and the convex rate reduces to
`2 * L_max * ‖x₀ - x^*‖^2 / (T * (1 - L_max * ρ)^2)`. -/
theorem usamStochPolyak_convex_interpolation_rate {Ω : Type*} [MeasurableSpace Ω] {μm : Measure Ω}
    [IsProbabilityMeasure μm] {n τ : ℕ} (hτ1 : 1 ≤ τ) (hτn : τ ≤ n)
    {S : ℕ → Ω → Finset (Fin n)} (hS_meas : ∀ t, Measurable (S t))
    (hS_indep : iIndepFun S μm)
    (hS_law : ∀ t, μm.map (S t) =
      Measure.uniformOfFinset ((Finset.univ : Finset (Fin n)).powersetCard τ))
    {f_comp : Fin n → E → ℝ} {L_comp : Fin n → ℝ} {ellStar : Finset (Fin n) → ℝ}
    {L_max ρ γ_b : ℝ} (x₀ : E) (hL_max : 0 < L_max)
    (hf_conv : ∀ i, ConvexOn ℝ univ (f_comp i))
    (hL : ∀ i, TauCeti.HasLipschitzGrad (L_comp i) (f_comp i) (∇ (f_comp i)))
    (hle : ∀ i, L_comp i ≤ L_max)
    {xStar : E}
    (hlow : ∀ S' ∈ (Finset.univ : Finset (Fin n)).powersetCard τ,
      ∀ y : E, ellStar S' ≤ miniBatchObj f_comp S' y)
    (hρ0 : 0 ≤ ρ) (hρL : ρ < 1 / L_max) (hγb : 1 / (2 * L_max) ≤ γ_b)
    (hinterp : usamVarianceMeasure n τ f_comp ellStar xStar = 0) {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, (finiteSumObj f_comp
        (cesaroAvg (fun t ↦ usamStochPolyakIter f_comp ellStar ρ γ_b (fun k ↦ S k ω) x₀ t) T) -
        finiteSumObj f_comp xStar) ∂μm ≤
      2 * L_max * ‖x₀ - xStar‖ ^ 2 / (T * (1 - L_max * ρ) ^ 2) := by
  have hγb_pos : 0 < γ_b := (div_pos one_pos (mul_pos two_pos hL_max)).trans_le hγb
  have hrate := usamStochPolyak_convex_rate hτ1 hτn hS_meas hS_indep hS_law x₀ hL_max hf_conv hL
    hle hlow hρ0 hρL hγb_pos hT (xStar := xStar)
  have hα_eq : usamAlpha L_max ρ γ_b = (1 - L_max * ρ) ^ 2 / (2 * L_max) := by
    rw [usamAlpha_def, min_eq_left hγb]
    ring
  rw [hinterp, mul_zero, add_zero, hα_eq] at hrate
  refine hrate.trans_eq ?_
  have hL0 : L_max ≠ 0 := hL_max.ne'
  have h10 : 1 - L_max * ρ ≠ 0 := (sub_pos.mpr ((lt_div_iff₀' hL_max).mp hρL)).ne'
  have hT0 : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < T).ne'
  field_simp

/-- Convex interpolation specialization with uncapped step size (`γ_b = ∞`): when `σ^2 = 0` and
`0 ≤ ρ < 1 / L_max`, the uncapped stochastic USAM iterates satisfy
`E[f(\overline{x}^T) - f^*] ≤ 2 * L_max * ‖x₀ - x^*‖^2 / (T * (1 - L_max * ρ)^2)`. -/
theorem usamStochPolyak_convex_interpolation_uncapped_rate {Ω : Type*} [MeasurableSpace Ω]
    {μm : Measure Ω} [IsProbabilityMeasure μm] {n τ : ℕ} (hτ1 : 1 ≤ τ) (hτn : τ ≤ n)
    {S : ℕ → Ω → Finset (Fin n)} (hS_meas : ∀ t, Measurable (S t))
    (hS_indep : iIndepFun S μm)
    (hS_law : ∀ t, μm.map (S t) =
      Measure.uniformOfFinset ((Finset.univ : Finset (Fin n)).powersetCard τ))
    {f_comp : Fin n → E → ℝ} {L_comp : Fin n → ℝ} {ellStar : Finset (Fin n) → ℝ}
    {L_max ρ : ℝ} (x₀ : E) (hL_max : 0 < L_max)
    (hf_conv : ∀ i, ConvexOn ℝ univ (f_comp i))
    (hL : ∀ i, TauCeti.HasLipschitzGrad (L_comp i) (f_comp i) (∇ (f_comp i)))
    (hle : ∀ i, L_comp i ≤ L_max)
    {xStar : E}
    (hlow : ∀ S' ∈ (Finset.univ : Finset (Fin n)).powersetCard τ,
      ∀ y : E, ellStar S' ≤ miniBatchObj f_comp S' y)
    (hρ0 : 0 ≤ ρ) (hρL : ρ < 1 / L_max)
    (hinterp : usamVarianceMeasure n τ f_comp ellStar xStar = 0) {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, (finiteSumObj f_comp
        (cesaroAvg (fun t ↦ usamStochPolyakUncappedIter f_comp ellStar ρ (fun k ↦ S k ω) x₀ t) T) -
        finiteSumObj f_comp xStar) ∂μm ≤
      2 * L_max * ‖x₀ - xStar‖ ^ 2 / (T * (1 - L_max * ρ) ^ 2) := by
  let step := usamStochPolyakUncappedStep f_comp ellStar ρ
  let c := (1 - L_max * ρ) ^ 2 / (2 * L_max)
  have h1_pos : 0 < 1 - L_max * ρ := sub_pos.mpr ((lt_div_iff₀' hL_max).mp hρL)
  have hc_pos : 0 < c := div_pos (sq_pos_of_pos h1_pos) (mul_pos two_pos hL_max)
  let u : ℕ → ℝ := fun k ↦ ∫ ω, ‖batchIter step (fun j ↦ S j ω) x₀ k - xStar‖ ^ 2 ∂μm
  let g : ℕ → ℝ := fun k ↦
    ∫ ω, (finiteSumObj f_comp (batchIter step (fun j ↦ S j ω) x₀ k) -
      finiteSumObj f_comp xStar) ∂μm
  have hone : ∀ k : ℕ, c * g k ≤ u k - u (k + 1) := fun k ↦ by
    have hint_norm := integrable_batchIter_norm_sq (μ := μm) hS_meas step x₀ xStar k
    have hint_obj :=
      integrable_batchIter_obj_sub (μ := μm) hS_meas step (finiteSumObj f_comp) x₀ xStar k
    have hint_rhs : Integrable (fun ω ↦ ‖batchIter step (fun j ↦ S j ω) x₀ k - xStar‖ ^ 2 -
        c * (finiteSumObj f_comp (batchIter step (fun j ↦ S j ω) x₀ k) -
          finiteSumObj f_comp xStar)) μm :=
      hint_norm.sub (hint_obj.const_mul c)
    have hmono := integral_batchStep_avg_le hτn hS_meas hS_indep hS_law step x₀ xStar k hint_rhs
      (usamStochPolyakUncappedStep_avg_descent_of_interp hτ1 hτn hL_max hf_conv hL hle hlow hρ0
        hρL.le hinterp)
    rw [integral_sub hint_norm (hint_obj.const_mul c), integral_const_mul] at hmono
    dsimp only [u, g]
    linarith
  have hsum_step : ∑ t ∈ Finset.range T, (c * g t) ≤ ∑ t ∈ Finset.range T, (u t - u (t + 1)) :=
    Finset.sum_le_sum fun t _ ↦ hone t
  rw [← Finset.mul_sum, Finset.sum_range_sub' u T] at hsum_step
  have hu0 : u 0 = ‖x₀ - xStar‖ ^ 2 := by
    dsimp only [u]
    simp [integral_const, probReal_univ]
  have huT : 0 ≤ u T := integral_nonneg fun _ ↦ sq_nonneg _
  have hsum_le : c * ∑ t ∈ Finset.range T, g t ≤ ‖x₀ - xStar‖ ^ 2 := by linarith
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hcT_pos : 0 < c * T := mul_pos hc_pos hT_pos
  have hdiv := div_le_div_of_nonneg_right hsum_le hcT_pos.le
  have hlhs : (c * ∑ t ∈ Finset.range T, g t) / (c * T) =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, g t := by
    have hc0 : c ≠ 0 := hc_pos.ne'
    have hT0 : (T : ℝ) ≠ 0 := hT_pos.ne'
    field_simp
  have hrhs : ‖x₀ - xStar‖ ^ 2 / (c * T) =
      2 * L_max * ‖x₀ - xStar‖ ^ 2 / (T * (1 - L_max * ρ) ^ 2) := by
    dsimp only [c]
    have hL0 : L_max ≠ 0 := hL_max.ne'
    have h10 : 1 - L_max * ρ ≠ 0 := h1_pos.ne'
    have hT0 : (T : ℝ) ≠ 0 := hT_pos.ne'
    field_simp
  rw [hlhs, hrhs] at hdiv
  simp_rw [usamStochPolyakUncappedIter_def]
  exact (integral_cesaroAvg_sub_le_avg_integral hS_meas step hf_conv x₀ xStar hT).trans hdiv

/-- Constant-step-size convex specialization: when `0 ≤ ρ < 1 / L_max` and
`0 < γ ≤ (1 - L_max * ρ) / (2 * L_max * (1 + L_max * ρ))`:
`E[f(\overline{x}^T) - f^*] ≤ ‖x₀ - x^*‖^2 / ((1 - L_max * ρ)^2 * γ * T) +`
`(2 - (1 - L_max * ρ)^2) / (1 - L_max * ρ)^2 * σ^2`. -/
theorem usamStochPolyak_convex_constant_rate {Ω : Type*} [MeasurableSpace Ω] {μm : Measure Ω}
    [IsProbabilityMeasure μm] {n τ : ℕ} (hτ1 : 1 ≤ τ) (hτn : τ ≤ n)
    {S : ℕ → Ω → Finset (Fin n)} (hS_meas : ∀ t, Measurable (S t))
    (hS_indep : iIndepFun S μm)
    (hS_law : ∀ t, μm.map (S t) =
      Measure.uniformOfFinset ((Finset.univ : Finset (Fin n)).powersetCard τ))
    {f_comp : Fin n → E → ℝ} {L_comp : Fin n → ℝ} {ellStar : Finset (Fin n) → ℝ}
    {L_max ρ γ : ℝ} (x₀ : E) (hL_max : 0 < L_max)
    (hf_conv : ∀ i, ConvexOn ℝ univ (f_comp i))
    (hL : ∀ i, TauCeti.HasLipschitzGrad (L_comp i) (f_comp i) (∇ (f_comp i)))
    (hle : ∀ i, L_comp i ≤ L_max)
    {xStar : E}
    (hlow : ∀ S' ∈ (Finset.univ : Finset (Fin n)).powersetCard τ,
      ∀ y : E, ellStar S' ≤ miniBatchObj f_comp S' y)
    (hρ0 : 0 ≤ ρ) (hρL : ρ < 1 / L_max)
    (hγ0 : 0 < γ) (hγ_le : γ ≤ (1 - L_max * ρ) / (2 * L_max * (1 + L_max * ρ)))
    {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, (finiteSumObj f_comp
        (cesaroAvg (fun t ↦ usamStochPolyakIter f_comp ellStar ρ γ (fun k ↦ S k ω) x₀ t) T) -
        finiteSumObj f_comp xStar) ∂μm ≤
      ‖x₀ - xStar‖ ^ 2 / ((1 - L_max * ρ) ^ 2 * γ * T) +
        (2 - (1 - L_max * ρ) ^ 2) / (1 - L_max * ρ) ^ 2 *
          usamVarianceMeasure n τ f_comp ellStar xStar := by
  have hrate := usamStochPolyak_convex_rate hτ1 hτn hS_meas hS_indep hS_law x₀ hL_max hf_conv hL
    hle hlow hρ0 hρL hγ0 hT (xStar := xStar)
  obtain ⟨h1_pos, hα_eq⟩ := usamAlpha_eq_const hL_max hρ0 hρL hγ_le
  rw [hα_eq] at hrate
  refine hrate.trans_eq ?_
  have h10 : 1 - L_max * ρ ≠ 0 := h1_pos.ne'
  have hγ0' : γ ≠ 0 := hγ0.ne'
  field_simp

/-- Full-batch deterministic recovery: when `ellStar Finset.univ = finiteSumObj f_comp xStar`,
the uncapped stochastic USAM trajectory with constant full-batch `S t = Finset.univ` equals the
deterministic USAM trajectory
`usamDetPolyakIter (finiteSumObj f_comp) (finiteSumObj f_comp xStar) (fun _ ↦ ρ) x₀`. -/
theorem usamStochPolyak_full_batch_eq_det {n : ℕ} (f_comp : Fin n → E → ℝ)
    (ellStar : Finset (Fin n) → ℝ) (xStar : E)
    (hell : ellStar Finset.univ = finiteSumObj f_comp xStar) (ρ : ℝ) (x₀ : E) (t : ℕ) :
    usamStochPolyakUncappedIter f_comp ellStar ρ (fun _ ↦ Finset.univ) x₀ t =
      usamDetPolyakIter (finiteSumObj f_comp) (finiteSumObj f_comp xStar) (fun _ ↦ ρ) x₀ t := by
  have hfn : miniBatchObj f_comp Finset.univ = finiteSumObj f_comp :=
    funext (miniBatchObj_univ f_comp)
  induction t with
  | zero => simp [usamStochPolyakUncappedIter_def]
  | succ k ih =>
    rw [usamStochPolyakUncappedIter_def, batchIter_succ, ← usamStochPolyakUncappedIter_def, ih,
      usamDetPolyakIter_succ]
    simp only [usamStochPolyakUncappedStep_def, usamStochPolyakUncappedStepsize_def,
      usamDetPolyakStep_def, hell, hfn]

end StochasticConvex

end Papers.arxiv_2606_01827
