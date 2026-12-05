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
# Stochastic Convergence Guarantees for Strongly Convex Objectives

Formalization of the Section 3.2 strongly convex convergence guarantees and Appendix D.2 proofs for
*Adaptive Sharpness-Aware Minimization with a Polyak-type Step size* (`arXiv:2606.01827`),
including linear convergence to a neighborhood for strongly convex objectives, exact linear
convergence under interpolation ($\sigma^2 = 0$, both
with finite cap $\gamma_b \ge 1 / (2 L_{\max})$ and uncapped $\gamma_b = \infty$), and the
constant-step-size specialization.

## Main declarations

- Strongly convex stochastic convergence and corollaries:
  `Papers.arxiv_2606_01827.usamStochPolyak_stronglyConvex_rate`,
  `Papers.arxiv_2606_01827.usamStochPolyak_interpolation_rate`,
  `Papers.arxiv_2606_01827.usamStochPolyak_interpolation_uncapped_rate`,
  `Papers.arxiv_2606_01827.usamStochPolyak_constant_stepsize_eq`,
  `Papers.arxiv_2606_01827.usamStochPolyakStep_eq_const`,
  `Papers.arxiv_2606_01827.usamStochPolyak_constant_rate`,
  `Papers.arxiv_2606_01827.usamStochConst_rate`.

## Source correspondence

Formalizes Section 3.2 (`\label{thm:stoch-st-convex}`, Corollary 3.6 Interpolation) and the
strongly convex proof in Appendix D.2 of
`main.tex` (`arXiv:2606.01827`).

## Formalization Notes

In `\label{thm:stoch-st-convex}` and `\label{cor:constant}`, the paper writes
`\rho \le 1 / L_{\max}` while dividing by `\alpha` or `(1 - L_{\max} * \rho)^2` in the
neighborhood term (at `\rho = 1 / L_{\max}`, `\alpha = 0` and in `\label{cor:constant}` the upper
bound on `\gamma_b` becomes `\gamma_b \le 0`, contradicting `\gamma_b > 0`). The corresponding Lean
theorems require `ρ < 1 / L_max`, while `Counterexamples` gives compiling counterexamples at
`ρ = 1 / L_max`. (The Interpolation corollary `\sigma^2 = 0` does not divide by
`1 - L_{\max} * \rho` and holds for all `0 ≤ ρ ≤ 1 / L_max`.)
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal Gradient InnerProductSpace MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2606_01827

section StochasticStronglyConvex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Stochastic linear convergence to a neighborhood for strongly convex objectives**:
for `μ`-strongly convex `f = finiteSumObj f_comp` (`0 < μ`), convex `L_comp i`-smooth components
(`L_comp i ≤ L_max`, `0 < L_max`), `0 ≤ ρ < 1 / L_max`, `0 < γ_b`, valid lower bounds
`ellStar`, and i.i.d. uniform size-`τ` mini-batches (`1 ≤ τ ≤ n`):
`E‖x^t - x^*‖^2 ≤ (1 - μ * α / 2)^t * ‖x₀ - x^*‖^2 + (2 * (2 * γ_b - α) / (μ * α)) * σ^2`. -/
theorem usamStochPolyak_stronglyConvex_rate {Ω : Type*} [MeasurableSpace Ω] {μm : Measure Ω}
    [IsProbabilityMeasure μm] {n τ : ℕ} (hτ1 : 1 ≤ τ) (hτn : τ ≤ n)
    {S : ℕ → Ω → Finset (Fin n)} (hS_meas : ∀ t, Measurable (S t))
    (hS_indep : iIndepFun S μm)
    (hS_law : ∀ t, μm.map (S t) =
      Measure.uniformOfFinset ((Finset.univ : Finset (Fin n)).powersetCard τ))
    {f_comp : Fin n → E → ℝ} {L_comp : Fin n → ℝ} {ellStar : Finset (Fin n) → ℝ}
    {μ L_max ρ γ_b : ℝ} (x₀ : E) (hμ : 0 < μ) (hL_max : 0 < L_max)
    (hf_conv : ∀ i, ConvexOn ℝ univ (f_comp i))
    (hL : ∀ i, TauCeti.HasLipschitzGrad (L_comp i) (f_comp i) (∇ (f_comp i)))
    (hle : ∀ i, L_comp i ≤ L_max)
    (hf_sc : StrongConvexOn univ μ (finiteSumObj f_comp))
    {xStar : E} (hmin : IsMinOn (finiteSumObj f_comp) univ xStar)
    (hlow : ∀ S' ∈ (Finset.univ : Finset (Fin n)).powersetCard τ,
      ∀ y : E, ellStar S' ≤ miniBatchObj f_comp S' y)
    (hρ0 : 0 ≤ ρ) (hρL : ρ < 1 / L_max) (hγb : 0 < γ_b) (t : ℕ) :
    ∫ ω, ‖usamStochPolyakIter f_comp ellStar ρ γ_b (fun k ↦ S k ω) x₀ t - xStar‖ ^ 2 ∂μm ≤
      (1 - μ * usamAlpha L_max ρ γ_b / 2) ^ t * ‖x₀ - xStar‖ ^ 2 +
        2 * (2 * γ_b - usamAlpha L_max ρ γ_b) / (μ * usamAlpha L_max ρ γ_b) *
          usamVarianceMeasure n τ f_comp ellStar xStar := by
  set α := usamAlpha L_max ρ γ_b
  set σsq := usamVarianceMeasure n τ f_comp ellStar xStar
  have hα_pos : 0 < α := usamAlpha_pos hL_max hρL hγb
  have hα_le_gb : α ≤ γ_b := usamAlpha_le_cap hL_max hρ0 hρL.le hγb.le
  have hσ_nn : 0 ≤ σsq :=
    usamVarianceMeasure_nonneg f_comp ellStar xStar fun S' hS' ↦ hlow S' hS' xStar
  have hrem_nn : 0 ≤ 2 * (2 * γ_b - α) / (μ * α) * σsq :=
    mul_nonneg (div_nonneg (mul_nonneg zero_le_two (by linarith)) (mul_pos hμ hα_pos).le) hσ_nn
  by_cases hsub : Subsingleton E
  · have hstep_eq : ∀ ω,
        usamStochPolyakIter f_comp ellStar ρ γ_b (fun k ↦ S k ω) x₀ t - xStar = 0 := fun ω ↦
      sub_eq_zero.mpr (Subsingleton.elim _ _)
    have h0_eq : x₀ - xStar = 0 := sub_eq_zero.mpr (Subsingleton.elim _ _)
    simp only [hstep_eq, h0_eq, norm_zero, zero_pow two_ne_zero, integral_zero, mul_zero,
      zero_add]
    exact hrem_nn
  · have hnt : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
    have hf_sm : TauCeti.HasLipschitzGrad L_max (finiteSumObj f_comp) (∇ (finiteSumObj f_comp)) :=
      hasLipschitzGrad_finiteSumObj hL_max.le hL hle
    have hμL : μ ≤ L_max := hf_sc.le_of_hasLipschitzGrad hf_sm
    have hLρ : L_max * ρ < 1 := (lt_div_iff₀' hL_max).mp hρL
    have h1_nn : 0 ≤ 1 - L_max * ρ := sub_nonneg.mpr hLρ.le
    have h1_le : 1 - L_max * ρ ≤ 1 := by linarith [mul_nonneg hL_max.le hρ0]
    have hsq_le : (1 - L_max * ρ) ^ 2 ≤ 1 := by nlinarith
    have hα_le_inv : α ≤ 1 / (2 * L_max) := by
      dsimp only [α]
      rw [usamAlpha_def]
      calc (1 - L_max * ρ) ^ 2 * min (1 / (2 * L_max)) γ_b
          ≤ 1 * min (1 / (2 * L_max)) γ_b :=
            mul_le_mul_of_nonneg_right hsq_le
              (le_min (div_nonneg zero_le_one (mul_pos two_pos hL_max).le) hγb.le)
        _ ≤ 1 / (2 * L_max) := by rw [one_mul]; exact min_le_left _ _
    have hfac_nn : 0 ≤ 1 - μ * α / 2 := by
      have h1 : μ * α ≤ L_max * (1 / (2 * L_max)) :=
        mul_le_mul hμL hα_le_inv hα_pos.le hL_max.le
      have h2 : L_max * (1 / (2 * L_max)) = 1 / 2 := by
        have hL0 : L_max ≠ 0 := hL_max.ne'
        field_simp
      linarith
    let step := usamStochPolyakStep f_comp ellStar ρ γ_b
    let u : ℕ → ℝ := fun k ↦
      ∫ ω, ‖usamStochPolyakIter f_comp ellStar ρ γ_b (fun j ↦ S j ω) x₀ k - xStar‖ ^ 2 ∂μm
    have hone : ∀ k : ℕ, u (k + 1) ≤ (1 - μ * α / 2) * u k + (2 * γ_b - α) * σsq := fun k ↦ by
      have hdesc := usamStochPolyak_stochastic_descent hτ1 hτn hS_meas hS_indep hS_law x₀ hL_max
        hf_conv hL hle hlow hρ0 hρL.le hγb.le xStar k
      have hint_norm := integrable_batchIter_norm_sq (μ := μm) hS_meas step x₀ xStar k
      have hint_obj :=
        integrable_batchIter_obj_sub (μ := μm) hS_meas step (finiteSumObj f_comp) x₀ xStar k
      have hqg_int : ∫ ω, (μ / 2 * ‖batchIter step (fun m ↦ S m ω) x₀ k - xStar‖ ^ 2) ∂μm ≤
          ∫ ω, (finiteSumObj f_comp (batchIter step (fun m ↦ S m ω) x₀ k) -
            finiteSumObj f_comp xStar) ∂μm :=
        integral_mono (hint_norm.const_mul (μ / 2)) hint_obj fun ω ↦
          strongConvex_quadratic_growth hf_sc hmin (batchIter step (fun m ↦ S m ω) x₀ k)
      rw [integral_const_mul] at hqg_int
      have hX_eq : ∀ j ω, usamStochPolyakIter f_comp ellStar ρ γ_b (fun m ↦ S m ω) x₀ j =
          batchIter step (fun m ↦ S m ω) x₀ j :=
        fun j ω ↦ usamStochPolyakIter_def f_comp ellStar ρ γ_b (fun m ↦ S m ω) x₀ j
      have hmul : α * (μ / 2 * u k) ≤
          α * ∫ ω, (finiteSumObj f_comp
            (usamStochPolyakIter f_comp ellStar ρ γ_b (fun m ↦ S m ω) x₀ k) -
            finiteSumObj f_comp xStar) ∂μm := by
        apply mul_le_mul_of_nonneg_left _ hα_pos.le
        simpa [u, hX_eq] using hqg_int
      dsimp only [u]
      linarith
    have hrec : ∀ k : ℕ, u k ≤ (1 - μ * α / 2) ^ k * u 0 +
        2 * (2 * γ_b - α) / (μ * α) * σsq * (1 - (1 - μ * α / 2) ^ k) := fun k ↦ by
      induction k with
      | zero => simp
      | succ m ih =>
        have h1 := (hone m).trans (add_le_add_left (mul_le_mul_of_nonneg_left ih hfac_nn) _)
        have halg : (1 - μ * α / 2) * ((1 - μ * α / 2) ^ m * u 0 +
            2 * (2 * γ_b - α) / (μ * α) * σsq * (1 - (1 - μ * α / 2) ^ m)) +
            (2 * γ_b - α) * σsq =
            (1 - μ * α / 2) ^ (m + 1) * u 0 +
              2 * (2 * γ_b - α) / (μ * α) * σsq * (1 - (1 - μ * α / 2) ^ (m + 1)) := by
          have hμ0 : μ ≠ 0 := hμ.ne'
          have hα0 : α ≠ 0 := hα_pos.ne'
          rw [pow_succ']
          field_simp
          ring
        linarith
    have hu0 : u 0 = ‖x₀ - xStar‖ ^ 2 := by
      dsimp only [u]
      simp [usamStochPolyakIter_def, integral_const, probReal_univ]
    have htail_le : 1 - (1 - μ * α / 2) ^ t ≤ 1 := by
      have hpow_nn : 0 ≤ (1 - μ * α / 2) ^ t := pow_nonneg hfac_nn t
      linarith
    have hrem_le : 2 * (2 * γ_b - α) / (μ * α) * σsq * (1 - (1 - μ * α / 2) ^ t) ≤
        2 * (2 * γ_b - α) / (μ * α) * σsq :=
      mul_le_of_le_one_right hrem_nn htail_le
    calc u t
        ≤ (1 - μ * α / 2) ^ t * u 0 +
            2 * (2 * γ_b - α) / (μ * α) * σsq * (1 - (1 - μ * α / 2) ^ t) := hrec t
      _ ≤ (1 - μ * α / 2) ^ t * ‖x₀ - xStar‖ ^ 2 +
            2 * (2 * γ_b - α) / (μ * α) * σsq := by
          rw [hu0]
          linarith

/-- **Interpolation rate with finite large cap $\gamma_b \ge 1 / (2 L_{\max})$**: when
`σ^2 = 0` (`usamVarianceMeasure = 0`), `0 ≤ ρ ≤ 1 / L_max`, and `γ_b ≥ 1 / (2 * L_max)`,
`E‖x^t - x^*‖^2 ≤ (1 - μ * (1 - L_max * ρ)^2 / (4 * L_max))^t * ‖x₀ - x^*‖^2`. -/
theorem usamStochPolyak_interpolation_rate {Ω : Type*} [MeasurableSpace Ω] {μm : Measure Ω}
    [IsProbabilityMeasure μm] {n τ : ℕ} (hτ1 : 1 ≤ τ) (hτn : τ ≤ n)
    {S : ℕ → Ω → Finset (Fin n)} (hS_meas : ∀ t, Measurable (S t))
    (hS_indep : iIndepFun S μm)
    (hS_law : ∀ t, μm.map (S t) =
      Measure.uniformOfFinset ((Finset.univ : Finset (Fin n)).powersetCard τ))
    {f_comp : Fin n → E → ℝ} {L_comp : Fin n → ℝ} {ellStar : Finset (Fin n) → ℝ}
    {μ L_max ρ γ_b : ℝ} (x₀ : E) (hμ : 0 < μ) (hL_max : 0 < L_max)
    (hf_conv : ∀ i, ConvexOn ℝ univ (f_comp i))
    (hL : ∀ i, TauCeti.HasLipschitzGrad (L_comp i) (f_comp i) (∇ (f_comp i)))
    (hle : ∀ i, L_comp i ≤ L_max)
    (hf_sc : StrongConvexOn univ μ (finiteSumObj f_comp))
    {xStar : E} (hmin : IsMinOn (finiteSumObj f_comp) univ xStar)
    (hlow : ∀ S' ∈ (Finset.univ : Finset (Fin n)).powersetCard τ,
      ∀ y : E, ellStar S' ≤ miniBatchObj f_comp S' y)
    (hρ0 : 0 ≤ ρ) (hρL : ρ ≤ 1 / L_max) (hγb : 1 / (2 * L_max) ≤ γ_b)
    (hinterp : usamVarianceMeasure n τ f_comp ellStar xStar = 0) (t : ℕ) :
    ∫ ω, ‖usamStochPolyakIter f_comp ellStar ρ γ_b (fun k ↦ S k ω) x₀ t - xStar‖ ^ 2 ∂μm ≤
      (1 - μ * (1 - L_max * ρ) ^ 2 / (4 * L_max)) ^ t * ‖x₀ - xStar‖ ^ 2 := by
  have hγb_pos : 0 < γ_b := (div_pos one_pos (mul_pos two_pos hL_max)).trans_le hγb
  rcases hρL.eq_or_lt with hρ_eq | hρ_lt
  · have h1_zero : 1 - L_max * ρ = 0 := by
      rw [hρ_eq]
      have hL0 : L_max ≠ 0 := hL_max.ne'
      field_simp
      ring
    have hα_zero : usamAlpha L_max ρ γ_b = 0 := by
      rw [usamAlpha_def, h1_zero]
      simp
    have hrhs : (1 - μ * (1 - L_max * ρ) ^ 2 / (4 * L_max)) ^ t * ‖x₀ - xStar‖ ^ 2 =
        ‖x₀ - xStar‖ ^ 2 := by
      rw [h1_zero]
      simp
    rw [hrhs]
    clear hrhs
    induction t with
    | zero => simp [usamStochPolyakIter_def, integral_const, probReal_univ]
    | succ k ih =>
      have hdesc := usamStochPolyak_stochastic_descent hτ1 hτn hS_meas hS_indep hS_law x₀ hL_max
        hf_conv hL hle hlow hρ0 hρL hγb_pos.le xStar k
      rw [hα_zero, hinterp] at hdesc
      simp only [neg_zero, zero_mul, mul_zero, add_zero] at hdesc
      linarith
  · have hrate := usamStochPolyak_stronglyConvex_rate hτ1 hτn hS_meas hS_indep hS_law x₀ hμ hL_max
      hf_conv hL hle hf_sc hmin hlow hρ0 hρ_lt hγb_pos t
    have hα_eq : usamAlpha L_max ρ γ_b = (1 - L_max * ρ) ^ 2 / (2 * L_max) := by
      rw [usamAlpha_def, min_eq_left hγb]
      ring
    have hfac : μ * usamAlpha L_max ρ γ_b / 2 = μ * (1 - L_max * ρ) ^ 2 / (4 * L_max) := by
      rw [hα_eq]
      have hL0 : L_max ≠ 0 := hL_max.ne'
      field_simp
      ring
    rw [hfac, hinterp, mul_zero, add_zero] at hrate
    exact hrate

/-- **Interpolation rate with $\gamma_b = \infty$ (uncapped step size)**: when `σ^2 = 0`, the
uncapped stochastic USAM iterates satisfy
`E‖x^t - x^*‖^2 ≤ (1 - μ * (1 - L_max * ρ)^2 / (4 * L_max))^t * ‖x₀ - x^*‖^2`
for all `0 ≤ ρ ≤ 1 / L_max`. -/
theorem usamStochPolyak_interpolation_uncapped_rate {Ω : Type*} [MeasurableSpace Ω]
    {μm : Measure Ω} [IsProbabilityMeasure μm] {n τ : ℕ} (hτ1 : 1 ≤ τ) (hτn : τ ≤ n)
    {S : ℕ → Ω → Finset (Fin n)} (hS_meas : ∀ t, Measurable (S t))
    (hS_indep : iIndepFun S μm)
    (hS_law : ∀ t, μm.map (S t) =
      Measure.uniformOfFinset ((Finset.univ : Finset (Fin n)).powersetCard τ))
    {f_comp : Fin n → E → ℝ} {L_comp : Fin n → ℝ} {ellStar : Finset (Fin n) → ℝ}
    {μ L_max ρ : ℝ} (x₀ : E) (hμ : 0 < μ) (hL_max : 0 < L_max)
    (hf_conv : ∀ i, ConvexOn ℝ univ (f_comp i))
    (hL : ∀ i, TauCeti.HasLipschitzGrad (L_comp i) (f_comp i) (∇ (f_comp i)))
    (hle : ∀ i, L_comp i ≤ L_max)
    (hf_sc : StrongConvexOn univ μ (finiteSumObj f_comp))
    {xStar : E} (hmin : IsMinOn (finiteSumObj f_comp) univ xStar)
    (hlow : ∀ S' ∈ (Finset.univ : Finset (Fin n)).powersetCard τ,
      ∀ y : E, ellStar S' ≤ miniBatchObj f_comp S' y)
    (hρ0 : 0 ≤ ρ) (hρL : ρ ≤ 1 / L_max)
    (hinterp : usamVarianceMeasure n τ f_comp ellStar xStar = 0) (t : ℕ) :
    ∫ ω, ‖usamStochPolyakUncappedIter f_comp ellStar ρ (fun k ↦ S k ω) x₀ t - xStar‖ ^ 2 ∂μm ≤
      (1 - μ * (1 - L_max * ρ) ^ 2 / (4 * L_max)) ^ t * ‖x₀ - xStar‖ ^ 2 := by
  by_cases hsub : Subsingleton E
  · have hstep_eq : ∀ ω,
        usamStochPolyakUncappedIter f_comp ellStar ρ (fun k ↦ S k ω) x₀ t - xStar = 0 :=
      fun ω ↦ sub_eq_zero.mpr (Subsingleton.elim _ _)
    have h0_eq : x₀ - xStar = 0 := sub_eq_zero.mpr (Subsingleton.elim _ _)
    simp [hstep_eq, h0_eq]
  · have hnt : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
    have hf_sm : TauCeti.HasLipschitzGrad L_max (finiteSumObj f_comp) (∇ (finiteSumObj f_comp)) :=
      hasLipschitzGrad_finiteSumObj hL_max.le hL hle
    have hμL : μ ≤ L_max := hf_sc.le_of_hasLipschitzGrad hf_sm
    have hfac_nn : 0 ≤ 1 - μ * (1 - L_max * ρ) ^ 2 / (4 * L_max) :=
      one_sub_mu_mul_sq_div_nonneg hμ hL_max hμL hρ0 hρL
    let step := usamStochPolyakUncappedStep f_comp ellStar ρ
    let u : ℕ → ℝ := fun k ↦
      ∫ ω, ‖usamStochPolyakUncappedIter f_comp ellStar ρ (fun j ↦ S j ω) x₀ k - xStar‖ ^ 2 ∂μm
    have hone : ∀ k : ℕ, u (k + 1) ≤ (1 - μ * (1 - L_max * ρ) ^ 2 / (4 * L_max)) * u k :=
      fun k ↦ by
        have hint_norm := integrable_batchIter_norm_sq (μ := μm) hS_meas step x₀ xStar k
        have hint_obj :=
          integrable_batchIter_obj_sub (μ := μm) hS_meas step (finiteSumObj f_comp) x₀ xStar k
        have hint_rhs : Integrable (fun ω ↦ ‖batchIter step (fun j ↦ S j ω) x₀ k - xStar‖ ^ 2 -
            (1 - L_max * ρ) ^ 2 / (2 * L_max) *
              (finiteSumObj f_comp (batchIter step (fun j ↦ S j ω) x₀ k) -
                finiteSumObj f_comp xStar)) μm :=
          hint_norm.sub (hint_obj.const_mul _)
        have hmono := integral_batchStep_avg_le hτn hS_meas hS_indep hS_law step x₀ xStar k hint_rhs
          (usamStochPolyakUncappedStep_avg_descent_of_interp hτ1 hτn hL_max hf_conv hL hle hlow
            hρ0 hρL hinterp)
        rw [integral_sub hint_norm (hint_obj.const_mul _), integral_const_mul] at hmono
        have hqg_int : ∫ ω, (μ / 2 * ‖batchIter step (fun j ↦ S j ω) x₀ k - xStar‖ ^ 2) ∂μm ≤
            ∫ ω, (finiteSumObj f_comp (batchIter step (fun j ↦ S j ω) x₀ k) -
              finiteSumObj f_comp xStar) ∂μm :=
          integral_mono (hint_norm.const_mul (μ / 2)) hint_obj fun ω ↦
            strongConvex_quadratic_growth hf_sc hmin (batchIter step (fun j ↦ S j ω) x₀ k)
        rw [integral_const_mul] at hqg_int
        have hcoeff_nn : 0 ≤ (1 - L_max * ρ) ^ 2 / (2 * L_max) :=
          div_nonneg (sq_nonneg _) (mul_pos two_pos hL_max).le
        have hmul_qg := mul_le_mul_of_nonneg_left hqg_int hcoeff_nn
        have hu_eq : ∀ j, u j = ∫ ω, ‖batchIter step (fun j' ↦ S j' ω) x₀ j - xStar‖ ^ 2 ∂μm :=
          fun j ↦ by simp only [u, step, usamStochPolyakUncappedIter_def]
        have hident : (1 - L_max * ρ) ^ 2 / (2 * L_max) *
            (μ / 2 * ∫ ω, ‖batchIter step (fun j ↦ S j ω) x₀ k - xStar‖ ^ 2 ∂μm) =
            μ * (1 - L_max * ρ) ^ 2 / (4 * L_max) *
              ∫ ω, ‖batchIter step (fun j ↦ S j ω) x₀ k - xStar‖ ^ 2 ∂μm := by
          have hL0 : L_max ≠ 0 := hL_max.ne'
          field_simp
          ring
        rw [hu_eq (k + 1), hu_eq k]
        linarith
    have hu0 : u 0 = ‖x₀ - xStar‖ ^ 2 := by
      dsimp only [u]
      simp [usamStochPolyakUncappedIter_def, integral_const, probReal_univ]
    have hrec : ∀ k : ℕ, u k ≤ (1 - μ * (1 - L_max * ρ) ^ 2 / (4 * L_max)) ^ k * u 0 := fun k ↦ by
      induction k with
      | zero => simp
      | succ m ih =>
        rw [pow_succ' _ m, mul_assoc]
        exact (hone m).trans (mul_le_mul_of_nonneg_left ih hfac_nn)
    simpa [u, hu0] using hrec t

/-- **Constant step size regime (step size equality)**: when `0 ≤ ρ ≤ 1 / L_max`,
`0 ≤ γ_b ≤ (1 - L_max * ρ) / (2 * L_max * (1 + L_max * ρ))`, and
`∇ (miniBatchObj f_comp S) x ≠ 0`, `usamStochPolyakStepsize f_comp ellStar ρ γ_b S x = γ_b`. -/
theorem usamStochPolyak_constant_stepsize_eq {n : ℕ} {f_comp : Fin n → E → ℝ}
    {L_comp : Fin n → ℝ} {ellStar : Finset (Fin n) → ℝ} {L_max ρ γ_b : ℝ}
    {S : Finset (Fin n)} (hL_max : 0 < L_max)
    (hf_conv : ∀ i ∈ S, ConvexOn ℝ univ (f_comp i))
    (hL : ∀ i ∈ S, TauCeti.HasLipschitzGrad (L_comp i) (f_comp i) (∇ (f_comp i)))
    (hle : ∀ i ∈ S, L_comp i ≤ L_max)
    (hlow : ∀ y : E, ellStar S ≤ miniBatchObj f_comp S y)
    (hρ0 : 0 ≤ ρ) (hρL : ρ ≤ 1 / L_max)
    (hγb0 : 0 ≤ γ_b) (hγb_le : γ_b ≤ (1 - L_max * ρ) / (2 * L_max * (1 + L_max * ρ)))
    {x : E} (hx : ∇ (miniBatchObj f_comp S) x ≠ 0) :
    usamStochPolyakStepsize f_comp ellStar ρ γ_b S x = γ_b := by
  have hbnds := usamStochPolyakStepsize_bounds hL_max hf_conv hL hle hlow hρ0 hρL hγb0 hx
  have hmin_eq : min ((1 - L_max * ρ) / (2 * L_max * (1 + L_max * ρ))) γ_b = γ_b :=
    min_eq_right hγb_le
  have hge := hbnds.2.1
  rw [hmin_eq] at hge
  exact le_antisymm hbnds.2.2 hge

/-- **Constant step size regime (operator equality)**: when `0 ≤ ρ ≤ 1 / L_max` and
`0 ≤ γ_b ≤ (1 - L_max * ρ) / (2 * L_max * (1 + L_max * ρ))`, `usamStochPolyakStep` coincides
everywhere with the constant-step-size USAM operator `usamStep (miniBatchObj f_comp S) ρ γ_b`. -/
theorem usamStochPolyakStep_eq_const {n : ℕ} {f_comp : Fin n → E → ℝ}
    {L_comp : Fin n → ℝ} {ellStar : Finset (Fin n) → ℝ} {L_max ρ γ_b : ℝ}
    {S : Finset (Fin n)} (hL_max : 0 < L_max)
    (hf_conv : ∀ i ∈ S, ConvexOn ℝ univ (f_comp i))
    (hL : ∀ i ∈ S, TauCeti.HasLipschitzGrad (L_comp i) (f_comp i) (∇ (f_comp i)))
    (hle : ∀ i ∈ S, L_comp i ≤ L_max)
    (hlow : ∀ y : E, ellStar S ≤ miniBatchObj f_comp S y)
    (hρ0 : 0 ≤ ρ) (hρL : ρ ≤ 1 / L_max)
    (hγb0 : 0 ≤ γ_b) (hγb_le : γ_b ≤ (1 - L_max * ρ) / (2 * L_max * (1 + L_max * ρ)))
    (x : E) :
    usamStochPolyakStep f_comp ellStar ρ γ_b S x =
      usamStep (miniBatchObj f_comp S) ρ γ_b x := by
  by_cases hx : ∇ (miniBatchObj f_comp S) x = 0
  · simp [hx]
  · rw [usamStochPolyakStep_def,
      usamStochPolyak_constant_stepsize_eq hL_max hf_conv hL hle hlow hρ0 hρL hγb0 hγb_le hx]

/-- **Constant step size convergence guarantee**: when `0 ≤ ρ < 1 / L_max` and
`0 < γ ≤ (1 - L_max * ρ) / (2 * L_max * (1 + L_max * ρ))`,
`E‖x^t - x^*‖^2 ≤ (1 - μ * (1 - L_max * ρ)^2 * γ / 2)^t * ‖x₀ - x^*‖^2 +`
`(2 * (2 - (1 - L_max * ρ)^2) / (μ * (1 - L_max * ρ)^2)) * σ^2`. -/
theorem usamStochPolyak_constant_rate {Ω : Type*} [MeasurableSpace Ω] {μm : Measure Ω}
    [IsProbabilityMeasure μm] {n τ : ℕ} (hτ1 : 1 ≤ τ) (hτn : τ ≤ n)
    {S : ℕ → Ω → Finset (Fin n)} (hS_meas : ∀ t, Measurable (S t))
    (hS_indep : iIndepFun S μm)
    (hS_law : ∀ t, μm.map (S t) =
      Measure.uniformOfFinset ((Finset.univ : Finset (Fin n)).powersetCard τ))
    {f_comp : Fin n → E → ℝ} {L_comp : Fin n → ℝ} {ellStar : Finset (Fin n) → ℝ}
    {μ L_max ρ γ : ℝ} (x₀ : E) (hμ : 0 < μ) (hL_max : 0 < L_max)
    (hf_conv : ∀ i, ConvexOn ℝ univ (f_comp i))
    (hL : ∀ i, TauCeti.HasLipschitzGrad (L_comp i) (f_comp i) (∇ (f_comp i)))
    (hle : ∀ i, L_comp i ≤ L_max)
    (hf_sc : StrongConvexOn univ μ (finiteSumObj f_comp))
    {xStar : E} (hmin : IsMinOn (finiteSumObj f_comp) univ xStar)
    (hlow : ∀ S' ∈ (Finset.univ : Finset (Fin n)).powersetCard τ,
      ∀ y : E, ellStar S' ≤ miniBatchObj f_comp S' y)
    (hρ0 : 0 ≤ ρ) (hρL : ρ < 1 / L_max)
    (hγ0 : 0 < γ) (hγ_le : γ ≤ (1 - L_max * ρ) / (2 * L_max * (1 + L_max * ρ))) (t : ℕ) :
    ∫ ω, ‖usamStochPolyakIter f_comp ellStar ρ γ (fun k ↦ S k ω) x₀ t - xStar‖ ^ 2 ∂μm ≤
      (1 - μ * (1 - L_max * ρ) ^ 2 * γ / 2) ^ t * ‖x₀ - xStar‖ ^ 2 +
        2 * (2 - (1 - L_max * ρ) ^ 2) / (μ * (1 - L_max * ρ) ^ 2) *
          usamVarianceMeasure n τ f_comp ellStar xStar := by
  have hrate := usamStochPolyak_stronglyConvex_rate hτ1 hτn hS_meas hS_indep hS_law x₀ hμ hL_max
    hf_conv hL hle hf_sc hmin hlow hρ0 hρL hγ0 t
  obtain ⟨h1_pos, hα_eq⟩ := usamAlpha_eq_const hL_max hρ0 hρL hγ_le
  have hfac : μ * usamAlpha L_max ρ γ / 2 = μ * (1 - L_max * ρ) ^ 2 * γ / 2 := by
    rw [hα_eq]
    ring
  have hrem : 2 * (2 * γ - usamAlpha L_max ρ γ) / (μ * usamAlpha L_max ρ γ) =
      2 * (2 - (1 - L_max * ρ) ^ 2) / (μ * (1 - L_max * ρ) ^ 2) := by
    rw [hα_eq]
    have hμ0 : μ ≠ 0 := hμ.ne'
    have h10 : 1 - L_max * ρ ≠ 0 := h1_pos.ne'
    have hγ0' : γ ≠ 0 := hγ0.ne'
    field_simp
  rw [hfac, hrem] at hrate
  exact hrate

/-- Constant-step-size stochastic USAM convergence stated directly on `usamStochConstIter`. -/
theorem usamStochConst_rate {Ω : Type*} [MeasurableSpace Ω] {μm : Measure Ω}
    [IsProbabilityMeasure μm] {n τ : ℕ} (hτ1 : 1 ≤ τ) (hτn : τ ≤ n)
    {S : ℕ → Ω → Finset (Fin n)} (hS_meas : ∀ t, Measurable (S t))
    (hS_indep : iIndepFun S μm)
    (hS_law : ∀ t, μm.map (S t) =
      Measure.uniformOfFinset ((Finset.univ : Finset (Fin n)).powersetCard τ))
    {f_comp : Fin n → E → ℝ} {L_comp : Fin n → ℝ} {ellStar : Finset (Fin n) → ℝ}
    {μ L_max ρ γ : ℝ} (x₀ : E) (hμ : 0 < μ) (hL_max : 0 < L_max)
    (hf_conv : ∀ i, ConvexOn ℝ univ (f_comp i))
    (hL : ∀ i, TauCeti.HasLipschitzGrad (L_comp i) (f_comp i) (∇ (f_comp i)))
    (hle : ∀ i, L_comp i ≤ L_max)
    (hf_sc : StrongConvexOn univ μ (finiteSumObj f_comp))
    {xStar : E} (hmin : IsMinOn (finiteSumObj f_comp) univ xStar)
    (hlow : ∀ S' ∈ (Finset.univ : Finset (Fin n)).powersetCard τ,
      ∀ y : E, ellStar S' ≤ miniBatchObj f_comp S' y)
    (hρ0 : 0 ≤ ρ) (hρL : ρ < 1 / L_max)
    (hγ0 : 0 < γ) (hγ_le : γ ≤ (1 - L_max * ρ) / (2 * L_max * (1 + L_max * ρ))) (t : ℕ) :
    ∫ ω, ‖usamStochConstIter f_comp ρ γ (fun k ↦ S k ω) x₀ t - xStar‖ ^ 2 ∂μm ≤
      (1 - μ * (1 - L_max * ρ) ^ 2 * γ / 2) ^ t * ‖x₀ - xStar‖ ^ 2 +
        2 * (2 - (1 - L_max * ρ) ^ 2) / (μ * (1 - L_max * ρ) ^ 2) *
          usamVarianceMeasure n τ f_comp ellStar xStar := by
  set Bset := (Finset.univ : Finset (Fin n)).powersetCard τ
  have hae_step : ∀ k : ℕ, ∀ᵐ ω ∂μm, S k ω ∈ Bset :=
    fun k ↦ ae_mem_powersetCard_of_uniform (hS_meas k) (hS_law k)
  have hae_all : ∀ᵐ ω ∂μm, ∀ k < t, S k ω ∈ Bset := by
    rw [← ae_all_iff] at hae_step
    filter_upwards [hae_step] with ω hω k _
    exact hω k
  have hae_iter : (fun ω ↦ ‖usamStochConstIter f_comp ρ γ (fun k ↦ S k ω) x₀ t - xStar‖ ^ 2) =ᵐ[μm]
      fun ω ↦ ‖usamStochPolyakIter f_comp ellStar ρ γ (fun k ↦ S k ω) x₀ t - xStar‖ ^ 2 := by
    filter_upwards [hae_all] with ω hω
    have heq : ∀ j ≤ t,
        usamStochConstIter f_comp ρ γ (fun k ↦ S k ω) x₀ j =
          usamStochPolyakIter f_comp ellStar ρ γ (fun k ↦ S k ω) x₀ j := by
      intro j hj
      induction j with
      | zero => simp [usamStochConstIter_def, usamStochPolyakIter_def]
      | succ m ih =>
        have hSm := hω m (by omega)
        have hstep := usamStochPolyakStep_eq_const hL_max (fun i _ ↦ hf_conv i)
          (fun i _ ↦ hL i) (fun i _ ↦ hle i) (hlow (S m ω) hSm) hρ0 hρL.le hγ0.le hγ_le
          (usamStochPolyakIter f_comp ellStar ρ γ (fun k ↦ S k ω) x₀ m)
        have hih := ih (by omega)
        rw [usamStochConstIter_def, batchIter_succ, usamStochPolyakIter_def, batchIter_succ]
        rw [← usamStochConstIter_def, ← usamStochPolyakIter_def, hih, hstep]
    rw [heq t le_rfl]
  rw [integral_congr_ae hae_iter]
  exact usamStochPolyak_constant_rate hτ1 hτn hS_meas hS_indep hS_law x₀ hμ hL_max hf_conv hL hle
    hf_sc hmin hlow hρ0 hρL hγ0 hγ_le t

end StochasticStronglyConvex

end Papers.arxiv_2606_01827
