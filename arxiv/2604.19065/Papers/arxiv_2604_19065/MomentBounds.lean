module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Siddharth Chandak, Ramanan Tamizholi, and Nicholas Bambos, "Last-Iterate Guarantees for Learning in
Co-coercive Games", arXiv:2604.19065 (v1), https://arxiv.org/abs/2604.19065v1. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2604_19065.Dynamics

/-!
# Mean-Square Iterate, Residual, and Averaged-Noise Moment Bounds (Lemmas 2–4)

This module formalizes Lemmas 2, 3, and 4 from Section V (`\label{sec:outline}`, lines 357–383)
and Appendix B (`\label{app:proof_outline}`, lines 632–799) of Chandak, Tamizholi, and Bambos,
*Last-Iterate Guarantees for Learning in Co-coercive Games* (arXiv:2604.19065v1):

1. **Uniform mean-square boundedness of iterates (Lemma 2)** (`\label{lemma:bounded_iter}`,
   lines 358–361 and 632–647): `constD₁`, `constΓ₁`,
   `integral_norm_sgdIter_sub_sq_le_constΓ₁`, and `exists_pos_integral_norm_sgdIter_sub_sq_le`.
2. **Cumulative weighted squared residual bound (Lemma 3)** (`\label{lemma:sum_of_errors}`,
   lines 365–368 and 649–684): `constΓ₂`,
   `sum_stepsize_mul_integral_norm_v_sgdIter_sq_le_constΓ₂`,
   `summable_stepsize_mul_integral_norm_v_sgdIter_sq`, and
   `exists_pos_sum_stepsize_mul_integral_norm_v_sgdIter_sq_le`.
3. **Averaged noise decay and modified iterate residual bounds (Lemma 4)**
   (`\label{lemma:noise-avg}`, lines 373–383 and 686–799): `constD₂`, `constΓ₃`, `constΓ₄`,
   `constΓ₅`, `integral_norm_M_sq_le_constD₂`, `condExp_norm_avgNoise_succ_sq_ae_eq`,
   `integral_norm_avgNoise_succ_sq_le`, `isAlmostSupermartingale_norm_avgNoise_sq`,
   `integral_norm_avgNoise_sq_le`, `sum_stepsize_mul_integral_norm_v_modIter_sq_le_constΓ₄`,
   `integral_norm_resPerturb_sq_le`, `integral_norm_v_modIter_succ_sq_le`, and
   `integral_norm_v_modIter_sq_ge`.

## Main declarations

- `Papers.arxiv_2604_19065.constD₁`, `Papers.arxiv_2604_19065.constD₁_def`,
  `Papers.arxiv_2604_19065.constΓ₁`, `Papers.arxiv_2604_19065.constΓ₁_def`,
  `Papers.arxiv_2604_19065.integral_norm_sgdIter_sub_sq_le_constΓ₁`,
  `Papers.arxiv_2604_19065.exists_pos_integral_norm_sgdIter_sub_sq_le`
- `Papers.arxiv_2604_19065.constΓ₂`, `Papers.arxiv_2604_19065.constΓ₂_def`,
  `Papers.arxiv_2604_19065.sum_stepsize_mul_integral_norm_v_sgdIter_sq_le_constΓ₂`,
  `Papers.arxiv_2604_19065.summable_stepsize_mul_integral_norm_v_sgdIter_sq`,
  `Papers.arxiv_2604_19065.exists_pos_sum_stepsize_mul_integral_norm_v_sgdIter_sq_le`
- `Papers.arxiv_2604_19065.constD₂`, `Papers.arxiv_2604_19065.constD₂_def`,
  `Papers.arxiv_2604_19065.constD₂_nonneg`,
  `Papers.arxiv_2604_19065.constΓ₃`, `Papers.arxiv_2604_19065.constΓ₃_def`,
  `Papers.arxiv_2604_19065.constΓ₄`, `Papers.arxiv_2604_19065.constΓ₄_def`,
  `Papers.arxiv_2604_19065.constΓ₅`, `Papers.arxiv_2604_19065.constΓ₅_def`,
  `Papers.arxiv_2604_19065.constΓ₅_nonneg`,
  `Papers.arxiv_2604_19065.integral_norm_M_sq_le_constD₂`,
  `Papers.arxiv_2604_19065.condExp_norm_avgNoise_succ_sq_ae_eq`,
  `Papers.arxiv_2604_19065.integral_norm_avgNoise_succ_sq_le`,
  `Papers.arxiv_2604_19065.isAlmostSupermartingale_norm_avgNoise_sq`,
  `Papers.arxiv_2604_19065.integral_norm_avgNoise_sq_le`,
  `Papers.arxiv_2604_19065.integral_norm_sgdIter_sub_modIter_sq`,
  `Papers.arxiv_2604_19065.integral_norm_sgdIter_sub_modIter_sq_le`,
  `Papers.arxiv_2604_19065.exists_pos_integral_norm_avgNoise_sq_le`,
  `Papers.arxiv_2604_19065.integral_norm_v_sgdIter_sq_le`,
  `Papers.arxiv_2604_19065.integral_norm_v_modIter_sq_le`,
  `Papers.arxiv_2604_19065.sum_stepsize_mul_integral_norm_v_modIter_sq_le_constΓ₄`,
  `Papers.arxiv_2604_19065.summable_stepsize_mul_integral_norm_v_modIter_sq`,
  `Papers.arxiv_2604_19065.exists_pos_sum_stepsize_mul_integral_norm_v_modIter_sq_le`,
  `Papers.arxiv_2604_19065.integral_norm_resPerturb_sq_le`,
  `Papers.arxiv_2604_19065.integral_norm_v_modIter_succ_sq_le`,
  `Papers.arxiv_2604_19065.integral_norm_v_modIter_sq_ge`,
  `Papers.arxiv_2604_19065.integral_norm_v_modIter_sq_le_add_sum_Ico`,
  `Papers.arxiv_2604_19065.exists_pos_integral_norm_v_modIter_sq_ge`

## Source correspondence

- Lemma 2 `\label{lemma:bounded_iter}` (Section V, lines 358–361 & Appendix B-B, lines 632–647):
  `constD₁`, `constΓ₁`, `integral_norm_sgdIter_sub_sq_le_constΓ₁`,
  `exists_pos_integral_norm_sgdIter_sub_sq_le`.
- Lemma 3 `\label{lemma:sum_of_errors}` (Section V, lines 365–368 & Appendix B-C, lines 649–684):
  `constΓ₂`, `sum_stepsize_mul_integral_norm_v_sgdIter_sq_le_constΓ₂`,
  `summable_stepsize_mul_integral_norm_v_sgdIter_sq`,
  `exists_pos_sum_stepsize_mul_integral_norm_v_sgdIter_sq_le`.
- Lemma 4 `\label{lemma:noise-avg}` (Section V, lines 373–383 & Appendix B-D, lines 686–799):
  `constD₂`, `constΓ₃`, `constΓ₄`, `constΓ₅`, `integral_norm_M_sq_le_constD₂`,
  `condExp_norm_avgNoise_succ_sq_ae_eq`, `isAlmostSupermartingale_norm_avgNoise_sq`,
  `integral_norm_avgNoise_succ_sq_le`, `integral_norm_avgNoise_sq_le`,
  `integral_norm_sgdIter_sub_modIter_sq_le`,
  `sum_stepsize_mul_integral_norm_v_modIter_sq_le_constΓ₄`,
  `integral_norm_resPerturb_sq_le`, `integral_norm_v_modIter_succ_sq_le`,
  `integral_norm_v_modIter_sq_ge`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_19065

open Filter Finset MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal ProbabilityTheory Topology

/-! ### 1. Lemma 2: Uniform Mean-Square Boundedness of Iterates -/

section Lemma2

/-- The constant $D_1 = \sum_{i=0}^\infty \beta_i^2$ for the polynomial stepsize schedule
`stepsize T₀ b` (Appendix B-B, line 642). -/
noncomputable def constD₁ (T₀ b : ℝ) : ℝ := ∑' i : ℕ, (stepsize T₀ b i) ^ 2

/-- Definitional equality for `constD₁`. -/
theorem constD₁_def (T₀ b : ℝ) : constD₁ T₀ b = ∑' i : ℕ, (stepsize T₀ b i) ^ 2 := rfl

/-- `constD₁ T₀ b` is always nonnegative. -/
theorem constD₁_nonneg (T₀ b : ℝ) : 0 ≤ constD₁ T₀ b := tsum_nonneg fun _ ↦ sq_nonneg _

/-- For $0 < T_0$ and $1/2 < b$, `constD₁ T₀ b` is strictly positive. -/
theorem constD₁_pos {T₀ b : ℝ} (hT₀ : 0 < T₀) (hb : 1 / 2 < b) : 0 < constD₁ T₀ b := by
  have h0 : 0 < (stepsize T₀ b 0) ^ 2 := sq_pos_of_pos (stepsize_pos hT₀ b 0)
  exact h0.trans_le ((summable_sq_stepsize hT₀ hb).le_tsum 0 fun _ _ ↦ sq_nonneg _)

/-- Any finite partial sum of squared stepsizes is bounded by `constD₁ T₀ b`. -/
theorem sum_sq_stepsize_le_constD₁ {T₀ b : ℝ} (hT₀ : 0 < T₀) (hb : 1 / 2 < b) (s : Finset ℕ) :
    ∑ i ∈ s, (stepsize T₀ b i) ^ 2 ≤ constD₁ T₀ b :=
  (summable_sq_stepsize hT₀ hb).sum_le_tsum s fun _ _ ↦ sq_nonneg _

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]

/-- Explicit mean-square iterate bound constant
$\Gamma_1 = e^{2\sigma^2 D_1} \bigl(\mathbb{E}[\|\mathbf{x}_0 - \mathbf{x}^*\|^2] +
\sigma^2 (1 + 2\|\mathbf{x}^*\|^2) D_1\bigr)$ from Lemma 2 (Appendix B-B, line 644). -/
noncomputable def constΓ₁ (T₀ b σ : ℝ) (x₀ : Ω → E) (μ : Measure Ω) (xStar : E) : ℝ :=
  Real.exp (2 * σ ^ 2 * constD₁ T₀ b) *
    ((∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ) + σ ^ 2 * (1 + 2 * ‖xStar‖ ^ 2) * constD₁ T₀ b)

/-- Definitional equality for `constΓ₁`. -/
theorem constΓ₁_def (T₀ b σ : ℝ) (x₀ : Ω → E) (μ : Measure Ω) (xStar : E) :
    constΓ₁ T₀ b σ x₀ μ xStar =
      Real.exp (2 * σ ^ 2 * constD₁ T₀ b) *
        ((∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ) + σ ^ 2 * (1 + 2 * ‖xStar‖ ^ 2) * constD₁ T₀ b) := rfl

/-- `constΓ₁` is always nonnegative. -/
theorem constΓ₁_nonneg (T₀ b σ : ℝ) (x₀ : Ω → E) (μ : Measure Ω) (xStar : E) :
    0 ≤ constΓ₁ T₀ b σ x₀ μ xStar := by
  rw [constΓ₁_def]
  have hint : 0 ≤ ∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hD₁ : 0 ≤ constD₁ T₀ b := constD₁_nonneg T₀ b
  positivity

/-- When $0 < T_0$, $1/2 < b$, and $0 < \sigma$, `constΓ₁ T₀ b σ x₀ μ xStar` is strictly
positive. -/
theorem constΓ₁_pos {T₀ b σ : ℝ} (hT₀ : 0 < T₀) (hb : 1 / 2 < b) (hσ : 0 < σ)
    (x₀ : Ω → E) (μ : Measure Ω) (xStar : E) :
    0 < constΓ₁ T₀ b σ x₀ μ xStar := by
  rw [constΓ₁_def]
  have hint : 0 ≤ ∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hD₁ : 0 < constD₁ T₀ b := constD₁_pos hT₀ hb
  have hterm : 0 < σ ^ 2 * (1 + 2 * ‖xStar‖ ^ 2) * constD₁ T₀ b := by positivity
  exact mul_pos (Real.exp_pos _) (by linarith)

variable [InnerProductSpace ℝ E] [CompleteSpace E]
  {μ : Measure Ω} {lam T₀ b σ : ℝ} {v : E → E} {x₀ : Ω → E} {M : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ}

/-- **Lemma 2** (`\label{lemma:bounded_iter}`, Section V, lines 358–361 & Appendix B-B,
lines 632–647): for any $\mathbf{x}^* \in \mathcal{X}^*$ and all $t \ge 0$,
$\mathbb{E}[\|\mathbf{x}_t - \mathbf{x}^*\|^2] \le \Gamma_1$. -/
theorem integral_norm_sgdIter_sub_sq_le_constΓ₁ [IsProbabilityMeasure μ]
    (hv : IsCocoerciveGameOp lam v) (hβ : IsAdmissibleStepsize lam T₀ b)
    (hM : IsMartingaleNoiseModel v (stepsize T₀ b) x₀ M ℱ μ σ)
    {xStar : E} (hxStar : xStar ∈ nashEqSet v) (t : ℕ) :
    ∫ ω, ‖sgdIter v (stepsize T₀ b) x₀ M t ω - xStar‖ ^ 2 ∂μ ≤ constΓ₁ T₀ b σ x₀ μ xStar := by
  let u : ℕ → ℝ := fun k ↦ ∫ ω, ‖sgdIter v (stepsize T₀ b) x₀ M k ω - xStar‖ ^ 2 ∂μ
  let α : ℕ → ℝ := fun k ↦ 2 * (stepsize T₀ b k) ^ 2 * σ ^ 2
  let d : ℕ → ℝ := fun k ↦
    lam * stepsize T₀ b k * (∫ ω, ‖v (sgdIter v (stepsize T₀ b) x₀ M k ω)‖ ^ 2 ∂μ)
  let ε : ℕ → ℝ := fun k ↦ (stepsize T₀ b k) ^ 2 * σ ^ 2 * (1 + 2 * ‖xStar‖ ^ 2)
  have hu0 : 0 ≤ u 0 := integral_nonneg fun _ ↦ sq_nonneg _
  have hα : ∀ k, 0 ≤ α k := fun k ↦ by dsimp [α]; positivity
  have hd : ∀ k, 0 ≤ d k := fun k ↦
    mul_nonneg (mul_nonneg hv.1.le (hβ.stepsize_nonneg k)) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hε : ∀ k, 0 ≤ ε k := fun k ↦ by dsimp [ε]; positivity
  have hrec : ∀ k, u (k + 1) ≤ (1 + α k) * u k - d k + ε k := fun k ↦
    integral_norm_sgdIter_succ_sub_sq_le hv hM hxStar
      (hβ.stepsize_nonneg k) (hβ.stepsize_le_lam k)
  have hgron := robbins_siegmund_le_exp hu0 hα hd hε hrec t
  have hsum_sq := sum_sq_stepsize_le_constD₁ hβ.T₀_pos hβ.half_lt_b (Finset.range t)
  have hD₁ : 0 ≤ constD₁ T₀ b := constD₁_nonneg T₀ b
  have hsum_ε : ∑ k ∈ Finset.range t, ε k ≤ σ ^ 2 * (1 + 2 * ‖xStar‖ ^ 2) * constD₁ T₀ b := by
    have heq : ∑ k ∈ Finset.range t, ε k =
        σ ^ 2 * (1 + 2 * ‖xStar‖ ^ 2) * ∑ k ∈ Finset.range t, (stepsize T₀ b k) ^ 2 := by
      dsimp only [ε]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [heq]; exact mul_le_mul_of_nonneg_left hsum_sq (by positivity)
  have hsum_α : ∑ i ∈ Finset.range t, α i ≤ 2 * σ ^ 2 * constD₁ T₀ b := by
    have heq : ∑ i ∈ Finset.range t, α i =
        2 * σ ^ 2 * ∑ i ∈ Finset.range t, (stepsize T₀ b i) ^ 2 := by
      dsimp only [α]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [heq]; exact mul_le_mul_of_nonneg_left hsum_sq (by positivity)
  calc u t
      ≤ (u 0 + ∑ k ∈ Finset.range t, ε k) * Real.exp (∑ i ∈ Finset.range t, α i) := hgron
    _ ≤ (u 0 + σ ^ 2 * (1 + 2 * ‖xStar‖ ^ 2) * constD₁ T₀ b) *
          Real.exp (2 * σ ^ 2 * constD₁ T₀ b) :=
        mul_le_mul (add_le_add_right hsum_ε (u 0)) (Real.exp_le_exp.mpr hsum_α)
          (Real.exp_nonneg _) (add_nonneg hu0 (by positivity))
    _ = constΓ₁ T₀ b σ x₀ μ xStar := by rw [constΓ₁_def, mul_comm]; rfl

/-- Existential form of **Lemma 2** (`\label{lemma:bounded_iter}`, Section V, lines 358–361):
there exists $\Gamma_1 > 0$ such that $\mathbb{E}[\|\mathbf{x}_t - \mathbf{x}^*\|^2] \le \Gamma_1$
for all $t \ge 0$. -/
theorem exists_pos_integral_norm_sgdIter_sub_sq_le [IsProbabilityMeasure μ]
    (hv : IsCocoerciveGameOp lam v) (hβ : IsAdmissibleStepsize lam T₀ b)
    (hM : IsMartingaleNoiseModel v (stepsize T₀ b) x₀ M ℱ μ σ)
    {xStar : E} (hxStar : xStar ∈ nashEqSet v) :
    ∃ Γ₁ > 0, ∀ t : ℕ, ∫ ω, ‖sgdIter v (stepsize T₀ b) x₀ M t ω - xStar‖ ^ 2 ∂μ ≤ Γ₁ :=
  ⟨max 1 (constΓ₁ T₀ b σ x₀ μ xStar), lt_max_of_lt_left zero_lt_one, fun t ↦
    (integral_norm_sgdIter_sub_sq_le_constΓ₁ hv hβ hM hxStar t).trans (le_max_right _ _)⟩

end Lemma2

/-! ### 2. Lemma 3: Cumulative Weighted Residual Error Bound -/

section Lemma3

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]

/-- Explicit cumulative residual constant
$\Gamma_2 = \frac{1}{\lambda}\bigl(\mathbb{E}[\|\mathbf{x}_0 - \mathbf{x}^*\|^2] +
\sigma^2 D_1 (1 + 2\|\mathbf{x}^*\|^2 + 2\Gamma_1)\bigr)$ from Lemma 3
(Appendix B-C, line 683). -/
noncomputable def constΓ₂ (lam T₀ b σ : ℝ) (x₀ : Ω → E) (μ : Measure Ω) (xStar : E) : ℝ :=
  (1 / lam) * ((∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ) +
    σ ^ 2 * constD₁ T₀ b * (1 + 2 * ‖xStar‖ ^ 2 + 2 * constΓ₁ T₀ b σ x₀ μ xStar))

/-- Definitional equality for `constΓ₂`. -/
theorem constΓ₂_def (lam T₀ b σ : ℝ) (x₀ : Ω → E) (μ : Measure Ω) (xStar : E) :
    constΓ₂ lam T₀ b σ x₀ μ xStar =
      (1 / lam) * ((∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ) +
        σ ^ 2 * constD₁ T₀ b * (1 + 2 * ‖xStar‖ ^ 2 + 2 * constΓ₁ T₀ b σ x₀ μ xStar)) := rfl

/-- For $\lambda > 0$, `constΓ₂` is nonnegative. -/
theorem constΓ₂_nonneg {lam : ℝ} (hlam : 0 < lam)
    (T₀ b σ : ℝ) (x₀ : Ω → E) (μ : Measure Ω) (xStar : E) :
    0 ≤ constΓ₂ lam T₀ b σ x₀ μ xStar := by
  rw [constΓ₂_def]
  have hint : 0 ≤ ∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hD₁ : 0 ≤ constD₁ T₀ b := constD₁_nonneg T₀ b
  have hΓ₁ : 0 ≤ constΓ₁ T₀ b σ x₀ μ xStar := constΓ₁_nonneg T₀ b σ x₀ μ xStar
  positivity

/-- For $\lambda > 0$, $T_0 > 0$, $b > 1/2$, and $\sigma > 0$, `constΓ₂` is strictly positive. -/
theorem constΓ₂_pos {lam T₀ b σ : ℝ} (hlam : 0 < lam) (hT₀ : 0 < T₀) (hb : 1 / 2 < b)
    (hσ : 0 < σ) (x₀ : Ω → E) (μ : Measure Ω) (xStar : E) :
    0 < constΓ₂ lam T₀ b σ x₀ μ xStar := by
  rw [constΓ₂_def]
  have hint : 0 ≤ ∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hD₁ : 0 < constD₁ T₀ b := constD₁_pos hT₀ hb
  have hΓ₁ : 0 ≤ constΓ₁ T₀ b σ x₀ μ xStar := constΓ₁_nonneg T₀ b σ x₀ μ xStar
  have hterm : 0 < σ ^ 2 * constD₁ T₀ b * (1 + 2 * ‖xStar‖ ^ 2 + 2 * constΓ₁ T₀ b σ x₀ μ xStar) :=
    by positivity
  exact mul_pos (one_div_pos.mpr hlam) (by linarith)

variable [InnerProductSpace ℝ E] [CompleteSpace E]
  {μ : Measure Ω} {lam T₀ b σ : ℝ} {v : E → E} {x₀ : Ω → E} {M : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ}

/-- Partial-sum bound over `Finset.range n` for the weighted squared gradient residuals:
$\sum_{i=0}^{n-1} \beta_i \mathbb{E}[\|\mathbf{v}(\mathbf{x}_i)\|^2] \le \Gamma_2$
(Appendix B-C, lines 651–684). -/
theorem sum_range_stepsize_mul_integral_norm_v_sgdIter_sq_le_constΓ₂ [IsProbabilityMeasure μ]
    (hv : IsCocoerciveGameOp lam v) (hβ : IsAdmissibleStepsize lam T₀ b)
    (hM : IsMartingaleNoiseModel v (stepsize T₀ b) x₀ M ℱ μ σ)
    {xStar : E} (hxStar : xStar ∈ nashEqSet v) (n : ℕ) :
    ∑ i ∈ Finset.range n,
        stepsize T₀ b i * (∫ ω, ‖v (sgdIter v (stepsize T₀ b) x₀ M i ω)‖ ^ 2 ∂μ) ≤
      constΓ₂ lam T₀ b σ x₀ μ xStar := by
  have hlam : 0 < lam := hv.1
  let u : ℕ → ℝ := fun i ↦ ∫ ω, ‖sgdIter v (stepsize T₀ b) x₀ M i ω - xStar‖ ^ 2 ∂μ
  let g : ℕ → ℝ := fun i ↦
    stepsize T₀ b i * (∫ ω, ‖v (sgdIter v (stepsize T₀ b) x₀ M i ω)‖ ^ 2 ∂μ)
  let c : ℝ := σ ^ 2 * (1 + 2 * ‖xStar‖ ^ 2 + 2 * constΓ₁ T₀ b σ x₀ μ xStar)
  have hc_nonneg : 0 ≤ c := by
    have hΓ₁ := constΓ₁_nonneg T₀ b σ x₀ μ xStar; dsimp [c]; positivity
  have hstep : ∀ i : ℕ, lam * g i ≤ (u i - u (i + 1)) + (stepsize T₀ b i) ^ 2 * c := by
    intro i
    have h1 := integral_norm_sgdIter_succ_sub_sq_le hv hM hxStar
      (hβ.stepsize_nonneg i) (hβ.stepsize_le_lam i)
    have h2 := integral_norm_sgdIter_sub_sq_le_constΓ₁ hv hβ hM hxStar i
    have h3 : 2 * (stepsize T₀ b i) ^ 2 * σ ^ 2 * u i ≤
        2 * (stepsize T₀ b i) ^ 2 * σ ^ 2 * constΓ₁ T₀ b σ x₀ μ xStar :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    dsimp only [u, g, c] at h3 ⊢; linarith
  have hsum_lam : lam * ∑ i ∈ Finset.range n, g i ≤
      u 0 + σ ^ 2 * constD₁ T₀ b * (1 + 2 * ‖xStar‖ ^ 2 + 2 * constΓ₁ T₀ b σ x₀ μ xStar) := by
    rw [Finset.mul_sum]
    calc ∑ i ∈ Finset.range n, lam * g i
        ≤ ∑ i ∈ Finset.range n, ((u i - u (i + 1)) + (stepsize T₀ b i) ^ 2 * c) :=
          Finset.sum_le_sum fun i _ ↦ hstep i
      _ = (u 0 - u n) + (∑ i ∈ Finset.range n, (stepsize T₀ b i) ^ 2) * c := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_range_sub' u n]
      _ ≤ u 0 + constD₁ T₀ b * c := by
          have hun : 0 ≤ u n := integral_nonneg fun _ ↦ sq_nonneg _
          have hsq := sum_sq_stepsize_le_constD₁ hβ.T₀_pos hβ.half_lt_b (Finset.range n)
          linarith [mul_le_mul_of_nonneg_right hsq hc_nonneg]
      _ = u 0 + σ ^ 2 * constD₁ T₀ b *
            (1 + 2 * ‖xStar‖ ^ 2 + 2 * constΓ₁ T₀ b σ x₀ μ xStar) := by dsimp [c]; ring
  have hdiv := mul_le_mul_of_nonneg_left hsum_lam (one_div_nonneg.mpr hlam.le)
  have hlhs : (1 / lam) * (lam * ∑ i ∈ Finset.range n, g i) = ∑ i ∈ Finset.range n, g i := by
    field_simp [hlam.ne']
  rwa [hlhs] at hdiv

/-- **Lemma 3** (`\label{lemma:sum_of_errors}`, Section V, lines 365–368 & Appendix B-C,
lines 649–684): for all $t \ge 0$,
$\sum_{i=0}^t \beta_i \mathbb{E}[\|\mathbf{v}(\mathbf{x}_i)\|^2] \le \Gamma_2$. -/
theorem sum_stepsize_mul_integral_norm_v_sgdIter_sq_le_constΓ₂ [IsProbabilityMeasure μ]
    (hv : IsCocoerciveGameOp lam v) (hβ : IsAdmissibleStepsize lam T₀ b)
    (hM : IsMartingaleNoiseModel v (stepsize T₀ b) x₀ M ℱ μ σ)
    {xStar : E} (hxStar : xStar ∈ nashEqSet v) (t : ℕ) :
    ∑ i ∈ Finset.range (t + 1),
        stepsize T₀ b i * (∫ ω, ‖v (sgdIter v (stepsize T₀ b) x₀ M i ω)‖ ^ 2 ∂μ) ≤
      constΓ₂ lam T₀ b σ x₀ μ xStar :=
  sum_range_stepsize_mul_integral_norm_v_sgdIter_sq_le_constΓ₂ hv hβ hM hxStar (t + 1)

/-- Summability of the weighted squared gradient expectations
$i \mapsto \beta_i \mathbb{E}[\|\mathbf{v}(\mathbf{x}_i)\|^2]$ under the assumptions of Lemma 3. -/
theorem summable_stepsize_mul_integral_norm_v_sgdIter_sq [IsProbabilityMeasure μ]
    (hv : IsCocoerciveGameOp lam v) (hβ : IsAdmissibleStepsize lam T₀ b)
    (hM : IsMartingaleNoiseModel v (stepsize T₀ b) x₀ M ℱ μ σ)
    {xStar : E} (hxStar : xStar ∈ nashEqSet v) :
    Summable (fun i ↦ stepsize T₀ b i *
      (∫ ω, ‖v (sgdIter v (stepsize T₀ b) x₀ M i ω)‖ ^ 2 ∂μ)) :=
  summable_of_sum_range_le
    (fun i ↦ mul_nonneg (hβ.stepsize_nonneg i) (integral_nonneg fun _ ↦ sq_nonneg _))
    (sum_range_stepsize_mul_integral_norm_v_sgdIter_sq_le_constΓ₂ hv hβ hM hxStar)

/-- Existential form of **Lemma 3** (`\label{lemma:sum_of_errors}`, Section V, lines 365–368):
there exists $\Gamma_2 > 0$ such that
$\sum_{i=0}^t \beta_i \mathbb{E}[\|\mathbf{v}(\mathbf{x}_i)\|^2] \le \Gamma_2$ for all $t \ge 0$. -/
theorem exists_pos_sum_stepsize_mul_integral_norm_v_sgdIter_sq_le [IsProbabilityMeasure μ]
    (hv : IsCocoerciveGameOp lam v) (hβ : IsAdmissibleStepsize lam T₀ b)
    (hM : IsMartingaleNoiseModel v (stepsize T₀ b) x₀ M ℱ μ σ)
    {xStar : E} (hxStar : xStar ∈ nashEqSet v) :
    ∃ Γ₂ > 0, ∀ t : ℕ,
      ∑ i ∈ Finset.range (t + 1),
        stepsize T₀ b i * (∫ ω, ‖v (sgdIter v (stepsize T₀ b) x₀ M i ω)‖ ^ 2 ∂μ) ≤ Γ₂ :=
  ⟨max 1 (constΓ₂ lam T₀ b σ x₀ μ xStar), lt_max_of_lt_left zero_lt_one, fun t ↦
    (sum_stepsize_mul_integral_norm_v_sgdIter_sq_le_constΓ₂ hv hβ hM hxStar t).trans
      (le_max_right _ _)⟩

end Lemma3

/-! ### 3. Lemma 4(a, b, c): Averaged Noise Decay and Modified Iterate Residual Bounds -/

section Lemma4

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]

/-- Explicit uniform noise second-moment bound
$D_2 = \sigma^2 (1 + 2\Gamma_1 + 2\|\mathbf{x}^*\|^2)$ (Appendix B-D, line 700). -/
noncomputable def constD₂ (T₀ b σ : ℝ) (x₀ : Ω → E) (μ : Measure Ω) (xStar : E) : ℝ :=
  σ ^ 2 * (1 + 2 * constΓ₁ T₀ b σ x₀ μ xStar + 2 * ‖xStar‖ ^ 2)

/-- Definitional equality for `constD₂`. -/
theorem constD₂_def (T₀ b σ : ℝ) (x₀ : Ω → E) (μ : Measure Ω) (xStar : E) :
    constD₂ T₀ b σ x₀ μ xStar =
      σ ^ 2 * (1 + 2 * constΓ₁ T₀ b σ x₀ μ xStar + 2 * ‖xStar‖ ^ 2) := rfl

/-- `constD₂` is always nonnegative. -/
theorem constD₂_nonneg (T₀ b σ : ℝ) (x₀ : Ω → E) (μ : Measure Ω) (xStar : E) :
    0 ≤ constD₂ T₀ b σ x₀ μ xStar := by
  rw [constD₂_def]; have hΓ₁ := constΓ₁_nonneg T₀ b σ x₀ μ xStar; positivity

/-- Explicit constant $\Gamma_3 = 2 D_2$ from Lemma 4(a) (Appendix B-D, line 725). -/
noncomputable def constΓ₃ (T₀ b σ : ℝ) (x₀ : Ω → E) (μ : Measure Ω) (xStar : E) : ℝ :=
  2 * constD₂ T₀ b σ x₀ μ xStar

/-- Definitional equality for `constΓ₃`. -/
theorem constΓ₃_def (T₀ b σ : ℝ) (x₀ : Ω → E) (μ : Measure Ω) (xStar : E) :
    constΓ₃ T₀ b σ x₀ μ xStar = 2 * constD₂ T₀ b σ x₀ μ xStar := rfl

/-- `constΓ₃` is always nonnegative. -/
theorem constΓ₃_nonneg (T₀ b σ : ℝ) (x₀ : Ω → E) (μ : Measure Ω) (xStar : E) :
    0 ≤ constΓ₃ T₀ b σ x₀ μ xStar :=
  mul_nonneg zero_le_two (constD₂_nonneg T₀ b σ x₀ μ xStar)

/-- Explicit constant $\Gamma_4 = 2\Gamma_2 + 2\Gamma_3 D_1 / \lambda^2$ from Lemma 4(b)
(Appendix B-D, line 741). -/
noncomputable def constΓ₄ (lam T₀ b σ : ℝ) (x₀ : Ω → E) (μ : Measure Ω) (xStar : E) : ℝ :=
  2 * constΓ₂ lam T₀ b σ x₀ μ xStar + 2 * constΓ₃ T₀ b σ x₀ μ xStar * constD₁ T₀ b / lam ^ 2

/-- Definitional equality for `constΓ₄`. -/
theorem constΓ₄_def (lam T₀ b σ : ℝ) (x₀ : Ω → E) (μ : Measure Ω) (xStar : E) :
    constΓ₄ lam T₀ b σ x₀ μ xStar =
      2 * constΓ₂ lam T₀ b σ x₀ μ xStar +
        2 * constΓ₃ T₀ b σ x₀ μ xStar * constD₁ T₀ b / lam ^ 2 := rfl

/-- For $\lambda > 0$, `constΓ₄` is nonnegative. -/
theorem constΓ₄_nonneg {lam : ℝ} (hlam : 0 < lam)
    (T₀ b σ : ℝ) (x₀ : Ω → E) (μ : Measure Ω) (xStar : E) :
    0 ≤ constΓ₄ lam T₀ b σ x₀ μ xStar := by
  rw [constΓ₄_def]
  have hΓ₂ := constΓ₂_nonneg hlam T₀ b σ x₀ μ xStar
  have hΓ₃ := constΓ₃_nonneg T₀ b σ x₀ μ xStar
  have hD₁ := constD₁_nonneg T₀ b
  positivity

/-- Explicit constant $\Gamma_5 = (1 + 1/\lambda)^2 \Gamma_3 / \lambda$ from Lemma 4(c)
(Appendix B-D, line 790). -/
noncomputable def constΓ₅ (lam T₀ b σ : ℝ) (x₀ : Ω → E) (μ : Measure Ω) (xStar : E) : ℝ :=
  (1 + 1 / lam) ^ 2 * constΓ₃ T₀ b σ x₀ μ xStar / lam

/-- Definitional equality for `constΓ₅`. -/
theorem constΓ₅_def (lam T₀ b σ : ℝ) (x₀ : Ω → E) (μ : Measure Ω) (xStar : E) :
    constΓ₅ lam T₀ b σ x₀ μ xStar =
      (1 + 1 / lam) ^ 2 * constΓ₃ T₀ b σ x₀ μ xStar / lam := rfl

/-- For $\lambda > 0$, `constΓ₅` is nonnegative. -/
theorem constΓ₅_nonneg {lam : ℝ} (hlam : 0 < lam)
    (T₀ b σ : ℝ) (x₀ : Ω → E) (μ : Measure Ω) (xStar : E) :
    0 ≤ constΓ₅ lam T₀ b σ x₀ μ xStar := by
  rw [constΓ₅_def]; have hΓ₃ := constΓ₃_nonneg T₀ b σ x₀ μ xStar; positivity

/-- **Lemma 4(a), identity** (`\label{lemma:noise-avg}`, Section V, line 377):
$\mathbb{E}[\|\mathbf{x}_t - \mathbf{z}_t\|^2] = \mathbb{E}[\|\mathbf{U}_t\|^2]$. -/
theorem integral_norm_sgdIter_sub_modIter_sq [Module ℝ E]
    (v : E → E) (β : ℕ → ℝ) (x₀ : Ω → E) (M : ℕ → Ω → E) (μ : Measure Ω) (t : ℕ) :
    ∫ ω, ‖sgdIter v β x₀ M t ω - modIter v β x₀ M t ω‖ ^ 2 ∂μ =
      ∫ ω, ‖avgNoise β M t ω‖ ^ 2 ∂μ := by simp_rw [sgdIter_sub_modIter]

variable [InnerProductSpace ℝ E] [CompleteSpace E]
  {μ : Measure Ω} {lam T₀ b σ : ℝ} {v : E → E} {β : ℕ → ℝ} {x₀ : Ω → E} {M : ℕ → Ω → E}
  {ℱ : Filtration ℕ mΩ}

/-- Uniform second-moment bound $\mathbb{E}[\|\mathbf{M}_{t+1}\|^2] \le D_2$ for all $t \ge 0$
(Appendix B-D, lines 697–700). -/
theorem integral_norm_M_sq_le_constD₂ [IsProbabilityMeasure μ]
    (hv : IsCocoerciveGameOp lam v) (hβ : IsAdmissibleStepsize lam T₀ b)
    (hM : IsMartingaleNoiseModel v (stepsize T₀ b) x₀ M ℱ μ σ)
    {xStar : E} (hxStar : xStar ∈ nashEqSet v) (t : ℕ) :
    ∫ ω, ‖M t ω‖ ^ 2 ∂μ ≤ constD₂ T₀ b σ x₀ μ xStar := by
  have hcond : μ[fun ω ↦ ‖M t ω‖ ^ 2 | ℱ t] ≤ᵐ[μ]
      fun ω ↦ σ ^ 2 * ((1 + 2 * ‖xStar‖ ^ 2) +
        2 * ‖sgdIter v (stepsize T₀ b) x₀ M t ω - xStar‖ ^ 2) := by
    filter_upwards [hM.condExp_norm_M_sq_le t] with ω hω
    have hnorm := norm_sq_le_two_mul_norm_sub_sq_add
      (sgdIter v (stepsize T₀ b) x₀ M t ω) xStar
    have hσ : 0 ≤ σ ^ 2 := sq_nonneg σ
    nlinarith
  have hint_c : Integrable (fun _ : Ω ↦ 1 + 2 * ‖xStar‖ ^ 2) μ := integrable_const _
  have hint_x : Integrable
      (fun ω ↦ 2 * ‖sgdIter v (stepsize T₀ b) x₀ M t ω - xStar‖ ^ 2) μ :=
    (integrable_norm_sgdIter_sub_sq hv hM t xStar).const_mul 2
  have hint_rhs : Integrable
      (fun ω ↦ σ ^ 2 * ((1 + 2 * ‖xStar‖ ^ 2) +
        2 * ‖sgdIter v (stepsize T₀ b) x₀ M t ω - xStar‖ ^ 2)) μ :=
    (hint_c.add hint_x).const_mul (σ ^ 2)
  rw [← integral_condExp (ℱ.le t)]
  refine (integral_mono_ae integrable_condExp hint_rhs hcond).trans ?_
  rw [integral_const_mul, integral_add hint_c hint_x, integral_const, integral_const_mul]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  have hle := integral_norm_sgdIter_sub_sq_le_constΓ₁ hv hβ hM hxStar t
  rw [constD₂_def]
  have hσ : 0 ≤ σ ^ 2 := sq_nonneg σ
  nlinarith

/-- Conditional Pythagorean identity for the averaged noise sequence `avgNoise`:
$\mathbb{E}[\|\mathbf{U}_{t+1}\|^2 \mid \mathcal{F}_t] =
(1 - \beta_t)^2 \|\mathbf{U}_t\|^2 + \beta_t^2 \mathbb{E}[\|\mathbf{M}_{t+1}\|^2 \mid
\mathcal{F}_t]$ almost surely. -/
theorem condExp_norm_avgNoise_succ_sq_ae_eq [IsFiniteMeasure μ]
    (hM : IsMartingaleNoiseModel v β x₀ M ℱ μ σ) (t : ℕ) :
    μ[fun ω ↦ ‖avgNoise β M (t + 1) ω‖ ^ 2 | ℱ t] =ᵐ[μ]
      fun ω ↦ (1 - β t) ^ 2 * ‖avgNoise β M t ω‖ ^ 2 +
        (β t) ^ 2 * μ[fun ω' ↦ ‖M t ω'‖ ^ 2 | ℱ t] ω := by
  let f0 : Ω → ℝ := fun ω ↦ (1 - β t) ^ 2 * ‖avgNoise β M t ω‖ ^ 2
  let f1 : Ω → ℝ := fun ω ↦ 2 * (1 - β t) * β t * ⟪avgNoise β M t ω, M t ω⟫_ℝ
  let f2 : Ω → ℝ := fun ω ↦ (β t) ^ 2 * ‖M t ω‖ ^ 2
  have hpt : (fun ω ↦ ‖avgNoise β M (t + 1) ω‖ ^ 2) = (f0 + f1) + f2 := by
    ext ω
    simp only [Pi.add_apply, f0, f1, f2]
    rw [avgNoise_succ, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    ring
  have hf0_meas : StronglyMeasurable[ℱ t] f0 :=
    stronglyMeasurable_const.mul ((stronglyMeasurable_avgNoise hM t).norm.pow 2)
  have hf0_int : Integrable f0 μ := (integrable_norm_avgNoise_sq hM t).const_mul ((1 - β t) ^ 2)
  have hf1_int : Integrable f1 μ :=
    (hM.isMartingaleDifference.integrable_inner_left
      (memLp_avgNoise hM t) (hM.memLp_M t)).const_mul (2 * (1 - β t) * β t)
  have hf2_int : Integrable f2 μ := (integrable_norm_M_sq hM t).const_mul ((β t) ^ 2)
  have hcond_f0 : μ[f0 | ℱ t] = f0 := condExp_of_stronglyMeasurable (ℱ.le t) hf0_meas hf0_int
  have hcond_f1 : μ[f1 | ℱ t] =ᵐ[μ] 0 := by
    have hsmul : f1 = (2 * (1 - β t) * β t) • fun ω ↦ ⟪avgNoise β M t ω, M t ω⟫_ℝ := by
      ext ω; simp [f1, smul_eq_mul]
    rw [hsmul]
    filter_upwards [condExp_smul (2 * (1 - β t) * β t)
        (fun ω ↦ ⟪avgNoise β M t ω, M t ω⟫_ℝ) (ℱ t),
      condExp_inner_avgNoise_M_ae_eq_zero hM t] with ω hsm hz
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hsm hz ⊢
    rw [hsm, hz, mul_zero]
  have hcond_f2 : μ[f2 | ℱ t] =ᵐ[μ]
      fun ω ↦ (β t) ^ 2 * μ[fun ω' ↦ ‖M t ω'‖ ^ 2 | ℱ t] ω := by
    have hsmul : f2 = (β t) ^ 2 • fun ω ↦ ‖M t ω‖ ^ 2 := by ext ω; simp [f2, smul_eq_mul]
    rw [hsmul]
    filter_upwards [condExp_smul ((β t) ^ 2) (fun ω ↦ ‖M t ω‖ ^ 2) (ℱ t)] with ω hsm
    simpa only [Pi.smul_apply, smul_eq_mul] using hsm
  rw [hpt]
  filter_upwards [condExp_add (hf0_int.add hf1_int) hf2_int (ℱ t),
    condExp_add hf0_int hf1_int (ℱ t), hcond_f1, hcond_f2] with ω ha1 ha2 hf1_0 hf2_eq
  simp only [Pi.add_apply, Pi.zero_apply] at ha1 ha2 hf1_0
  rw [ha1, ha2, hcond_f0, hf1_0, hf2_eq, add_zero]

/-- Under `IsAdmissibleStepsize lam T₀ b`, the squared averaged noise process
$V_t = \|\mathbf{U}_t\|^2$ with $A_t = 0$, $B_t = \beta_t \|\mathbf{U}_t\|^2$, and
$C_t = \beta_t^2 \sigma^2 (1 + \|\mathbf{x}_t\|^2)$ forms a Robbins–Siegmund
almost-supermartingale quadruple (`MeasureTheory.IsAlmostSupermartingale`). -/
theorem isAlmostSupermartingale_norm_avgNoise_sq [IsFiniteMeasure μ]
    (hv : IsCocoerciveGameOp lam v) (hβ : IsAdmissibleStepsize lam T₀ b)
    (hM : IsMartingaleNoiseModel v (stepsize T₀ b) x₀ M ℱ μ σ) :
    MeasureTheory.IsAlmostSupermartingale
      (fun t ω ↦ ‖avgNoise (stepsize T₀ b) M t ω‖ ^ 2) 0
      (fun t ω ↦ stepsize T₀ b t * ‖avgNoise (stepsize T₀ b) M t ω‖ ^ 2)
      (fun t ω ↦ (stepsize T₀ b t) ^ 2 * σ ^ 2 *
        (1 + ‖sgdIter v (stepsize T₀ b) x₀ M t ω‖ ^ 2)) ℱ μ := by
  rw [MeasureTheory.isAlmostSupermartingale_iff]
  refine ⟨fun t ↦ (stronglyMeasurable_avgNoise hM t).norm.pow 2,
    stronglyAdapted_zero ℝ ℱ,
    fun t ↦ stronglyMeasurable_const.mul ((stronglyMeasurable_avgNoise hM t).norm.pow 2),
    fun t ↦ stronglyMeasurable_const.mul
      (stronglyMeasurable_const.add ((stronglyMeasurable_sgdIter hv hM t).norm.pow 2)),
    fun t ↦ integrable_norm_avgNoise_sq hM t,
    fun _ ↦ Filter.Eventually.of_forall fun _ ↦ sq_nonneg _,
    fun _ ↦ EventuallyLE.rfl,
    fun t ↦ Filter.Eventually.of_forall fun _ ↦
      mul_nonneg (hβ.stepsize_nonneg t) (sq_nonneg _),
    fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by positivity,
    fun t ↦ ?_⟩
  have hβ0 : 0 ≤ stepsize T₀ b t := hβ.stepsize_nonneg t
  have hβ1 : stepsize T₀ b t ≤ 1 := hβ.stepsize_le_one t
  have hsq_le : (1 - stepsize T₀ b t) ^ 2 ≤ 1 - stepsize T₀ b t := by nlinarith
  filter_upwards [condExp_norm_avgNoise_succ_sq_ae_eq hM t,
    hM.condExp_norm_M_sq_le t] with ω hcond hM_le
  simp only [Pi.zero_apply, add_zero, one_mul]
  have h1 : (1 - stepsize T₀ b t) ^ 2 * ‖avgNoise (stepsize T₀ b) M t ω‖ ^ 2 ≤
      (1 - stepsize T₀ b t) * ‖avgNoise (stepsize T₀ b) M t ω‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
  have h2 : (stepsize T₀ b t) ^ 2 * μ[fun ω' ↦ ‖M t ω'‖ ^ 2 | ℱ t] ω ≤
      (stepsize T₀ b t) ^ 2 * (σ ^ 2 * (1 + ‖sgdIter v (stepsize T₀ b) x₀ M t ω‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left hM_le (sq_nonneg _)
  linarith

/-- One-step expectation recurrence for the averaged noise:
$\mathbb{E}[\|\mathbf{U}_{t+1}\|^2] \le (1 - \beta_t)\mathbb{E}[\|\mathbf{U}_t\|^2] +
D_2 \beta_t^2$ (Appendix B-D, lines 703–724). -/
theorem integral_norm_avgNoise_succ_sq_le [IsProbabilityMeasure μ]
    (hv : IsCocoerciveGameOp lam v) (hβ : IsAdmissibleStepsize lam T₀ b)
    (hM : IsMartingaleNoiseModel v (stepsize T₀ b) x₀ M ℱ μ σ)
    {xStar : E} (hxStar : xStar ∈ nashEqSet v) (t : ℕ) :
    ∫ ω, ‖avgNoise (stepsize T₀ b) M (t + 1) ω‖ ^ 2 ∂μ ≤
      (1 - stepsize T₀ b t) * (∫ ω, ‖avgNoise (stepsize T₀ b) M t ω‖ ^ 2 ∂μ) +
        constD₂ T₀ b σ x₀ μ xStar * (stepsize T₀ b t) ^ 2 := by
  have hcond := condExp_norm_avgNoise_succ_sq_ae_eq hM t
  have hint_u : Integrable
      (fun ω ↦ (1 - stepsize T₀ b t) ^ 2 * ‖avgNoise (stepsize T₀ b) M t ω‖ ^ 2) μ :=
    (integrable_norm_avgNoise_sq hM t).const_mul _
  have hint_m : Integrable
      (fun ω ↦ (stepsize T₀ b t) ^ 2 * μ[fun ω' ↦ ‖M t ω'‖ ^ 2 | ℱ t] ω) μ :=
    integrable_condExp.const_mul _
  rw [← integral_condExp (ℱ.le t), integral_congr_ae hcond,
    integral_add hint_u hint_m, integral_const_mul, integral_const_mul,
    integral_condExp (ℱ.le t)]
  have hβ0 : 0 ≤ stepsize T₀ b t := hβ.stepsize_nonneg t
  have hβ1 : stepsize T₀ b t ≤ 1 := hβ.stepsize_le_one t
  have hsq_le : (1 - stepsize T₀ b t) ^ 2 ≤ 1 - stepsize T₀ b t := by nlinarith
  have hu_nonneg : 0 ≤ ∫ ω, ‖avgNoise (stepsize T₀ b) M t ω‖ ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have h1 : (1 - stepsize T₀ b t) ^ 2 * (∫ ω, ‖avgNoise (stepsize T₀ b) M t ω‖ ^ 2 ∂μ) ≤
      (1 - stepsize T₀ b t) * (∫ ω, ‖avgNoise (stepsize T₀ b) M t ω‖ ^ 2 ∂μ) :=
    mul_le_mul_of_nonneg_right hsq_le hu_nonneg
  have h2 : (stepsize T₀ b t) ^ 2 * (∫ ω, ‖M t ω‖ ^ 2 ∂μ) ≤
      (stepsize T₀ b t) ^ 2 * constD₂ T₀ b σ x₀ μ xStar :=
    mul_le_mul_of_nonneg_left (integral_norm_M_sq_le_constD₂ hv hβ hM hxStar t) (sq_nonneg _)
  linarith

/-- **Lemma 4(a), bound** (`\label{lemma:noise-avg}`, Section V, lines 376–377 & Appendix B-D,
lines 695–725): for all $t \ge 0$, $\mathbb{E}[\|\mathbf{U}_t\|^2] \le \Gamma_3 \beta_t$. -/
theorem integral_norm_avgNoise_sq_le [IsProbabilityMeasure μ]
    (hv : IsCocoerciveGameOp lam v) (hβ : IsAdmissibleStepsize lam T₀ b)
    (hM : IsMartingaleNoiseModel v (stepsize T₀ b) x₀ M ℱ μ σ)
    {xStar : E} (hxStar : xStar ∈ nashEqSet v) (t : ℕ) :
    ∫ ω, ‖avgNoise (stepsize T₀ b) M t ω‖ ^ 2 ∂μ ≤
      constΓ₃ T₀ b σ x₀ μ xStar * stepsize T₀ b t := by
  rw [constΓ₃_def]
  refine le_two_mul_stepsize_of_rec_sq hβ
    (u := fun k ↦ ∫ ω, ‖avgNoise (stepsize T₀ b) M k ω‖ ^ 2 ∂μ) (by simp)
    (integral_norm_avgNoise_succ_sq_le hv hβ hM hxStar)
    (constD₂_nonneg T₀ b σ x₀ μ xStar) t

/-- Combined statement of **Lemma 4(a)**: for all $t \ge 0$,
$\mathbb{E}[\|\mathbf{x}_t - \mathbf{z}_t\|^2] = \mathbb{E}[\|\mathbf{U}_t\|^2] \le
\Gamma_3 \beta_t$. -/
theorem integral_norm_sgdIter_sub_modIter_sq_le [IsProbabilityMeasure μ]
    (hv : IsCocoerciveGameOp lam v) (hβ : IsAdmissibleStepsize lam T₀ b)
    (hM : IsMartingaleNoiseModel v (stepsize T₀ b) x₀ M ℱ μ σ)
    {xStar : E} (hxStar : xStar ∈ nashEqSet v) (t : ℕ) :
    ∫ ω, ‖sgdIter v (stepsize T₀ b) x₀ M t ω -
        modIter v (stepsize T₀ b) x₀ M t ω‖ ^ 2 ∂μ ≤
      constΓ₃ T₀ b σ x₀ μ xStar * stepsize T₀ b t := by
  rw [integral_norm_sgdIter_sub_modIter_sq]
  exact integral_norm_avgNoise_sq_le hv hβ hM hxStar t

/-- Existential form of **Lemma 4(a)** (`\label{lemma:noise-avg}`, Section V, lines 376–377):
there exists $\Gamma_3 > 0$ such that for all $t \ge 0$,
$\mathbb{E}[\|\mathbf{x}_t - \mathbf{z}_t\|^2] = \mathbb{E}[\|\mathbf{U}_t\|^2] \le
\Gamma_3 \beta_t$. -/
theorem exists_pos_integral_norm_avgNoise_sq_le [IsProbabilityMeasure μ]
    (hv : IsCocoerciveGameOp lam v) (hβ : IsAdmissibleStepsize lam T₀ b)
    (hM : IsMartingaleNoiseModel v (stepsize T₀ b) x₀ M ℱ μ σ)
    {xStar : E} (hxStar : xStar ∈ nashEqSet v) :
    ∃ Γ₃ > 0, ∀ t : ℕ,
      ∫ ω, ‖sgdIter v (stepsize T₀ b) x₀ M t ω -
          modIter v (stepsize T₀ b) x₀ M t ω‖ ^ 2 ∂μ =
        ∫ ω, ‖avgNoise (stepsize T₀ b) M t ω‖ ^ 2 ∂μ ∧
      ∫ ω, ‖avgNoise (stepsize T₀ b) M t ω‖ ^ 2 ∂μ ≤ Γ₃ * stepsize T₀ b t := by
  refine ⟨max 1 (constΓ₃ T₀ b σ x₀ μ xStar), lt_max_of_lt_left zero_lt_one, fun t ↦
    ⟨integral_norm_sgdIter_sub_modIter_sq _ _ _ _ _ _, ?_⟩⟩
  exact (integral_norm_avgNoise_sq_le hv hβ hM hxStar t).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (hβ.stepsize_nonneg t))

/-- Expectation comparison bound $\mathbb{E}[\|\mathbf{v}(\mathbf{x}_t)\|^2] \le
2\mathbb{E}[\|\mathbf{v}(\mathbf{z}_t)\|^2] + \frac{2\Gamma_3}{\lambda^2}\beta_t$
(Appendix A-C, lines 509–515). -/
theorem integral_norm_v_sgdIter_sq_le [IsProbabilityMeasure μ]
    (hv : IsCocoerciveGameOp lam v) (hβ : IsAdmissibleStepsize lam T₀ b)
    (hM : IsMartingaleNoiseModel v (stepsize T₀ b) x₀ M ℱ μ σ)
    {xStar : E} (hxStar : xStar ∈ nashEqSet v) (t : ℕ) :
    ∫ ω, ‖v (sgdIter v (stepsize T₀ b) x₀ M t ω)‖ ^ 2 ∂μ ≤
      2 * (∫ ω, ‖v (modIter v (stepsize T₀ b) x₀ M t ω)‖ ^ 2 ∂μ) +
        (2 * constΓ₃ T₀ b σ x₀ μ xStar / lam ^ 2) * stepsize T₀ b t := by
  have hint_vx := integrable_norm_v_sgdIter_sq hv hM t
  have hint_vz : Integrable
      (fun ω ↦ 2 * ‖v (modIter v (stepsize T₀ b) x₀ M t ω)‖ ^ 2) μ :=
    (integrable_norm_v_modIter_sq hv hM t).const_mul 2
  have hint_u : Integrable
      (fun ω ↦ (2 / lam ^ 2) * ‖avgNoise (stepsize T₀ b) M t ω‖ ^ 2) μ :=
    (integrable_norm_avgNoise_sq hM t).const_mul (2 / lam ^ 2)
  have hmono : ∫ ω, ‖v (sgdIter v (stepsize T₀ b) x₀ M t ω)‖ ^ 2 ∂μ ≤
      ∫ ω, (2 * ‖v (modIter v (stepsize T₀ b) x₀ M t ω)‖ ^ 2 +
        (2 / lam ^ 2) * ‖avgNoise (stepsize T₀ b) M t ω‖ ^ 2) ∂μ :=
    integral_mono hint_vx (hint_vz.add hint_u) (norm_v_sgdIter_sq_le hv (stepsize T₀ b) x₀ M t)
  rw [integral_add hint_vz hint_u, integral_const_mul, integral_const_mul] at hmono
  have hu_le := integral_norm_avgNoise_sq_le hv hβ hM hxStar t
  have hmul : (2 / lam ^ 2) * (∫ ω, ‖avgNoise (stepsize T₀ b) M t ω‖ ^ 2 ∂μ) ≤
      (2 * constΓ₃ T₀ b σ x₀ μ xStar / lam ^ 2) * stepsize T₀ b t := by
    calc (2 / lam ^ 2) * (∫ ω, ‖avgNoise (stepsize T₀ b) M t ω‖ ^ 2 ∂μ)
        ≤ (2 / lam ^ 2) * (constΓ₃ T₀ b σ x₀ μ xStar * stepsize T₀ b t) :=
          mul_le_mul_of_nonneg_left hu_le (by positivity)
      _ = (2 * constΓ₃ T₀ b σ x₀ μ xStar / lam ^ 2) * stepsize T₀ b t := by ring
  linarith

/-- Expectation comparison bound $\mathbb{E}[\|\mathbf{v}(\mathbf{z}_t)\|^2] \le
2\mathbb{E}[\|\mathbf{v}(\mathbf{x}_t)\|^2] + \frac{2\Gamma_3}{\lambda^2}\beta_t$
(Appendix B-D, lines 733–738). -/
theorem integral_norm_v_modIter_sq_le [IsProbabilityMeasure μ]
    (hv : IsCocoerciveGameOp lam v) (hβ : IsAdmissibleStepsize lam T₀ b)
    (hM : IsMartingaleNoiseModel v (stepsize T₀ b) x₀ M ℱ μ σ)
    {xStar : E} (hxStar : xStar ∈ nashEqSet v) (t : ℕ) :
    ∫ ω, ‖v (modIter v (stepsize T₀ b) x₀ M t ω)‖ ^ 2 ∂μ ≤
      2 * (∫ ω, ‖v (sgdIter v (stepsize T₀ b) x₀ M t ω)‖ ^ 2 ∂μ) +
        (2 * constΓ₃ T₀ b σ x₀ μ xStar / lam ^ 2) * stepsize T₀ b t := by
  have hint_vz := integrable_norm_v_modIter_sq hv hM t
  have hint_vx : Integrable
      (fun ω ↦ 2 * ‖v (sgdIter v (stepsize T₀ b) x₀ M t ω)‖ ^ 2) μ :=
    (integrable_norm_v_sgdIter_sq hv hM t).const_mul 2
  have hint_u : Integrable
      (fun ω ↦ (2 / lam ^ 2) * ‖avgNoise (stepsize T₀ b) M t ω‖ ^ 2) μ :=
    (integrable_norm_avgNoise_sq hM t).const_mul (2 / lam ^ 2)
  have hmono : ∫ ω, ‖v (modIter v (stepsize T₀ b) x₀ M t ω)‖ ^ 2 ∂μ ≤
      ∫ ω, (2 * ‖v (sgdIter v (stepsize T₀ b) x₀ M t ω)‖ ^ 2 +
        (2 / lam ^ 2) * ‖avgNoise (stepsize T₀ b) M t ω‖ ^ 2) ∂μ :=
    integral_mono hint_vz (hint_vx.add hint_u) (norm_v_modIter_sq_le hv (stepsize T₀ b) x₀ M t)
  rw [integral_add hint_vx hint_u, integral_const_mul, integral_const_mul] at hmono
  have hu_le := integral_norm_avgNoise_sq_le hv hβ hM hxStar t
  have hmul : (2 / lam ^ 2) * (∫ ω, ‖avgNoise (stepsize T₀ b) M t ω‖ ^ 2 ∂μ) ≤
      (2 * constΓ₃ T₀ b σ x₀ μ xStar / lam ^ 2) * stepsize T₀ b t := by
    calc (2 / lam ^ 2) * (∫ ω, ‖avgNoise (stepsize T₀ b) M t ω‖ ^ 2 ∂μ)
        ≤ (2 / lam ^ 2) * (constΓ₃ T₀ b σ x₀ μ xStar * stepsize T₀ b t) :=
          mul_le_mul_of_nonneg_left hu_le (by positivity)
      _ = (2 * constΓ₃ T₀ b σ x₀ μ xStar / lam ^ 2) * stepsize T₀ b t := by ring
  linarith

/-- Partial-sum bound over `Finset.range n` for the modified iterate residuals:
$\sum_{i=0}^{n-1} \beta_i \mathbb{E}[\|\mathbf{v}(\mathbf{z}_i)\|^2] \le \Gamma_4$
(Appendix B-D, lines 727–741). -/
theorem sum_range_stepsize_mul_integral_norm_v_modIter_sq_le_constΓ₄ [IsProbabilityMeasure μ]
    (hv : IsCocoerciveGameOp lam v) (hβ : IsAdmissibleStepsize lam T₀ b)
    (hM : IsMartingaleNoiseModel v (stepsize T₀ b) x₀ M ℱ μ σ)
    {xStar : E} (hxStar : xStar ∈ nashEqSet v) (n : ℕ) :
    ∑ i ∈ Finset.range n,
        stepsize T₀ b i * (∫ ω, ‖v (modIter v (stepsize T₀ b) x₀ M i ω)‖ ^ 2 ∂μ) ≤
      constΓ₄ lam T₀ b σ x₀ μ xStar := by
  have hterm : ∀ i : ℕ,
      stepsize T₀ b i * (∫ ω, ‖v (modIter v (stepsize T₀ b) x₀ M i ω)‖ ^ 2 ∂μ) ≤
        2 * (stepsize T₀ b i * (∫ ω, ‖v (sgdIter v (stepsize T₀ b) x₀ M i ω)‖ ^ 2 ∂μ)) +
          (2 * constΓ₃ T₀ b σ x₀ μ xStar / lam ^ 2) * (stepsize T₀ b i) ^ 2 := fun i ↦ by
    linarith [mul_le_mul_of_nonneg_left
      (integral_norm_v_modIter_sq_le hv hβ hM hxStar i) (hβ.stepsize_nonneg i)]
  calc ∑ i ∈ Finset.range n,
        stepsize T₀ b i * (∫ ω, ‖v (modIter v (stepsize T₀ b) x₀ M i ω)‖ ^ 2 ∂μ)
      ≤ ∑ i ∈ Finset.range n,
          (2 * (stepsize T₀ b i * (∫ ω, ‖v (sgdIter v (stepsize T₀ b) x₀ M i ω)‖ ^ 2 ∂μ)) +
            (2 * constΓ₃ T₀ b σ x₀ μ xStar / lam ^ 2) * (stepsize T₀ b i) ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = 2 * (∑ i ∈ Finset.range n,
          stepsize T₀ b i * (∫ ω, ‖v (sgdIter v (stepsize T₀ b) x₀ M i ω)‖ ^ 2 ∂μ)) +
          (2 * constΓ₃ T₀ b σ x₀ μ xStar / lam ^ 2) *
            (∑ i ∈ Finset.range n, (stepsize T₀ b i) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * constΓ₂ lam T₀ b σ x₀ μ xStar +
          (2 * constΓ₃ T₀ b σ x₀ μ xStar / lam ^ 2) * constD₁ T₀ b := by
        have h1 := sum_range_stepsize_mul_integral_norm_v_sgdIter_sq_le_constΓ₂ hv hβ hM hxStar n
        have h2 := sum_sq_stepsize_le_constD₁ hβ.T₀_pos hβ.half_lt_b (Finset.range n)
        have hΓ₃ := constΓ₃_nonneg T₀ b σ x₀ μ xStar
        linarith [mul_le_mul_of_nonneg_left h2
          (by positivity : 0 ≤ 2 * constΓ₃ T₀ b σ x₀ μ xStar / lam ^ 2)]
    _ = constΓ₄ lam T₀ b σ x₀ μ xStar := by rw [constΓ₄_def]; ring

/-- **Lemma 4(b)** (`\label{lemma:noise-avg}`, Section V, lines 378–379 & Appendix B-D,
lines 727–741): for all $t \ge 0$,
$\sum_{i=0}^t \beta_i \mathbb{E}[\|\mathbf{v}(\mathbf{z}_i)\|^2] \le \Gamma_4$. -/
theorem sum_stepsize_mul_integral_norm_v_modIter_sq_le_constΓ₄ [IsProbabilityMeasure μ]
    (hv : IsCocoerciveGameOp lam v) (hβ : IsAdmissibleStepsize lam T₀ b)
    (hM : IsMartingaleNoiseModel v (stepsize T₀ b) x₀ M ℱ μ σ)
    {xStar : E} (hxStar : xStar ∈ nashEqSet v) (t : ℕ) :
    ∑ i ∈ Finset.range (t + 1),
        stepsize T₀ b i * (∫ ω, ‖v (modIter v (stepsize T₀ b) x₀ M i ω)‖ ^ 2 ∂μ) ≤
      constΓ₄ lam T₀ b σ x₀ μ xStar :=
  sum_range_stepsize_mul_integral_norm_v_modIter_sq_le_constΓ₄ hv hβ hM hxStar (t + 1)

/-- Summability of $i \mapsto \beta_i \mathbb{E}[\|\mathbf{v}(\mathbf{z}_i)\|^2]$ under the
assumptions of Lemma 4(b). -/
theorem summable_stepsize_mul_integral_norm_v_modIter_sq [IsProbabilityMeasure μ]
    (hv : IsCocoerciveGameOp lam v) (hβ : IsAdmissibleStepsize lam T₀ b)
    (hM : IsMartingaleNoiseModel v (stepsize T₀ b) x₀ M ℱ μ σ)
    {xStar : E} (hxStar : xStar ∈ nashEqSet v) :
    Summable (fun i ↦ stepsize T₀ b i *
      (∫ ω, ‖v (modIter v (stepsize T₀ b) x₀ M i ω)‖ ^ 2 ∂μ)) :=
  summable_of_sum_range_le
    (fun i ↦ mul_nonneg (hβ.stepsize_nonneg i) (integral_nonneg fun _ ↦ sq_nonneg _))
    (sum_range_stepsize_mul_integral_norm_v_modIter_sq_le_constΓ₄ hv hβ hM hxStar)

/-- Existential form of **Lemma 4(b)** (`\label{lemma:noise-avg}`, Section V, lines 378–379):
there exists $\Gamma_4 > 0$ such that
$\sum_{i=0}^t \beta_i \mathbb{E}[\|\mathbf{v}(\mathbf{z}_i)\|^2] \le \Gamma_4$ for all $t \ge 0$. -/
theorem exists_pos_sum_stepsize_mul_integral_norm_v_modIter_sq_le [IsProbabilityMeasure μ]
    (hv : IsCocoerciveGameOp lam v) (hβ : IsAdmissibleStepsize lam T₀ b)
    (hM : IsMartingaleNoiseModel v (stepsize T₀ b) x₀ M ℱ μ σ)
    {xStar : E} (hxStar : xStar ∈ nashEqSet v) :
    ∃ Γ₄ > 0, ∀ t : ℕ,
      ∑ i ∈ Finset.range (t + 1),
        stepsize T₀ b i * (∫ ω, ‖v (modIter v (stepsize T₀ b) x₀ M i ω)‖ ^ 2 ∂μ) ≤ Γ₄ :=
  ⟨max 1 (constΓ₄ lam T₀ b σ x₀ μ xStar), lt_max_of_lt_left zero_lt_one, fun t ↦
    (sum_stepsize_mul_integral_norm_v_modIter_sq_le_constΓ₄ hv hβ hM hxStar t).trans
      (le_max_right _ _)⟩

/-- Mean-square residual perturbation bound (`\label{eq:e_bound}`, Appendix B-D, line 754):
$\mathbb{E}[\|\mathbf{e}_t\|^2] \le (1 + 1/\lambda)^2 \Gamma_3 \beta_t$. -/
theorem integral_norm_resPerturb_sq_le [IsProbabilityMeasure μ]
    (hv : IsCocoerciveGameOp lam v) (hβ : IsAdmissibleStepsize lam T₀ b)
    (hM : IsMartingaleNoiseModel v (stepsize T₀ b) x₀ M ℱ μ σ)
    {xStar : E} (hxStar : xStar ∈ nashEqSet v) (t : ℕ) :
    ∫ ω, ‖resPerturb v (stepsize T₀ b) x₀ M t ω‖ ^ 2 ∂μ ≤
      (1 + 1 / lam) ^ 2 * constΓ₃ T₀ b σ x₀ μ xStar * stepsize T₀ b t := by
  have hmono : ∫ ω, ‖resPerturb v (stepsize T₀ b) x₀ M t ω‖ ^ 2 ∂μ ≤
      ∫ ω, (1 + 1 / lam) ^ 2 * ‖avgNoise (stepsize T₀ b) M t ω‖ ^ 2 ∂μ :=
    integral_mono (integrable_norm_resPerturb_sq hv hM t)
      ((integrable_norm_avgNoise_sq hM t).const_mul ((1 + 1 / lam) ^ 2))
      (norm_resPerturb_sq_le hv (stepsize T₀ b) x₀ M t)
  rw [integral_const_mul] at hmono
  have hu_le := integral_norm_avgNoise_sq_le hv hβ hM hxStar t
  linarith [mul_le_mul_of_nonneg_left hu_le (sq_nonneg (1 + 1 / lam))]

/-- One-step expectation growth bound for $\|\mathbf{v}(\mathbf{z}_t)\|^2$ (Appendix B-D,
line 788):
$\mathbb{E}[\|\mathbf{v}(\mathbf{z}_{t+1})\|^2] \le
\mathbb{E}[\|\mathbf{v}(\mathbf{z}_t)\|^2] + \Gamma_5 \beta_t^2$. -/
theorem integral_norm_v_modIter_succ_sq_le [IsProbabilityMeasure μ]
    (hv : IsCocoerciveGameOp lam v) (hβ : IsAdmissibleStepsize lam T₀ b)
    (hM : IsMartingaleNoiseModel v (stepsize T₀ b) x₀ M ℱ μ σ)
    {xStar : E} (hxStar : xStar ∈ nashEqSet v) (t : ℕ) :
    ∫ ω, ‖v (modIter v (stepsize T₀ b) x₀ M (t + 1) ω)‖ ^ 2 ∂μ ≤
      (∫ ω, ‖v (modIter v (stepsize T₀ b) x₀ M t ω)‖ ^ 2 ∂μ) +
        constΓ₅ lam T₀ b σ x₀ μ xStar * (stepsize T₀ b t) ^ 2 := by
  have hlam : 0 < lam := hv.1
  have hint_vz_succ := integrable_norm_v_modIter_sq hv hM (t + 1)
  have hint_vz := integrable_norm_v_modIter_sq hv hM t
  have hint_e : Integrable
      (fun ω ↦ (stepsize T₀ b t / lam) * ‖resPerturb v (stepsize T₀ b) x₀ M t ω‖ ^ 2) μ :=
    (integrable_norm_resPerturb_sq hv hM t).const_mul _
  have hmono : ∫ ω, ‖v (modIter v (stepsize T₀ b) x₀ M (t + 1) ω)‖ ^ 2 ∂μ ≤
      ∫ ω, (‖v (modIter v (stepsize T₀ b) x₀ M t ω)‖ ^ 2 +
        (stepsize T₀ b t / lam) * ‖resPerturb v (stepsize T₀ b) x₀ M t ω‖ ^ 2) ∂μ :=
    integral_mono hint_vz_succ (hint_vz.add hint_e)
      (norm_v_modIter_succ_sq_le hv (hβ.stepsize_pos t) (hβ.stepsize_le_lam t))
  rw [integral_add hint_vz hint_e, integral_const_mul] at hmono
  have he_le := integral_norm_resPerturb_sq_le hv hβ hM hxStar t
  have hmul : (stepsize T₀ b t / lam) *
      (∫ ω, ‖resPerturb v (stepsize T₀ b) x₀ M t ω‖ ^ 2 ∂μ) ≤
      constΓ₅ lam T₀ b σ x₀ μ xStar * (stepsize T₀ b t) ^ 2 := by
    refine (mul_le_mul_of_nonneg_left he_le (div_nonneg (hβ.stepsize_nonneg t) hlam.le)).trans_eq ?_
    rw [constΓ₅_def]; ring
  linarith

/-- **Lemma 4(c)** (`\label{lemma:noise-avg}`, Section V, lines 380–382 & Appendix B-D,
lines 793–798): for all $i \le t$ (and in particular for all $i \le t - 1$),
$\mathbb{E}[\|\mathbf{v}(\mathbf{z}_t)\|^2] - \Gamma_5 \sum_{j=i}^{t-1} \beta_j^2 \le
\mathbb{E}[\|\mathbf{v}(\mathbf{z}_i)\|^2]$. -/
theorem integral_norm_v_modIter_sq_ge [IsProbabilityMeasure μ]
    (hv : IsCocoerciveGameOp lam v) (hβ : IsAdmissibleStepsize lam T₀ b)
    (hM : IsMartingaleNoiseModel v (stepsize T₀ b) x₀ M ℱ μ σ)
    {xStar : E} (hxStar : xStar ∈ nashEqSet v) {i t : ℕ} (hit : i ≤ t) :
    (∫ ω, ‖v (modIter v (stepsize T₀ b) x₀ M t ω)‖ ^ 2 ∂μ) -
        constΓ₅ lam T₀ b σ x₀ μ xStar * (∑ j ∈ Finset.Ico i t, (stepsize T₀ b j) ^ 2) ≤
      ∫ ω, ‖v (modIter v (stepsize T₀ b) x₀ M i ω)‖ ^ 2 ∂μ := by
  induction t, hit using Nat.le_induction with
  | base => simp
  | succ k hik ih =>
    rw [Finset.sum_Ico_succ_top hik]
    linarith [integral_norm_v_modIter_succ_sq_le hv hβ hM hxStar k]

/-- Rearranged upper-bound form of **Lemma 4(c)**: for all $i \le t$,
$\mathbb{E}[\|\mathbf{v}(\mathbf{z}_t)\|^2] \le \mathbb{E}[\|\mathbf{v}(\mathbf{z}_i)\|^2] +
\Gamma_5 \sum_{j=i}^{t-1} \beta_j^2$. -/
theorem integral_norm_v_modIter_sq_le_add_sum_Ico [IsProbabilityMeasure μ]
    (hv : IsCocoerciveGameOp lam v) (hβ : IsAdmissibleStepsize lam T₀ b)
    (hM : IsMartingaleNoiseModel v (stepsize T₀ b) x₀ M ℱ μ σ)
    {xStar : E} (hxStar : xStar ∈ nashEqSet v) {i t : ℕ} (hit : i ≤ t) :
    ∫ ω, ‖v (modIter v (stepsize T₀ b) x₀ M t ω)‖ ^ 2 ∂μ ≤
      (∫ ω, ‖v (modIter v (stepsize T₀ b) x₀ M i ω)‖ ^ 2 ∂μ) +
        constΓ₅ lam T₀ b σ x₀ μ xStar * (∑ j ∈ Finset.Ico i t, (stepsize T₀ b j) ^ 2) := by
  linarith [integral_norm_v_modIter_sq_ge hv hβ hM hxStar hit]

/-- Existential form of **Lemma 4(c)** (`\label{lemma:noise-avg}`, Section V, lines 380–382):
there exists $\Gamma_5 > 0$ such that for all $t \ge 0$ and all $i \le t$,
$\mathbb{E}[\|\mathbf{v}(\mathbf{z}_t)\|^2] - \Gamma_5 \sum_{j=i}^{t-1} \beta_j^2 \le
\mathbb{E}[\|\mathbf{v}(\mathbf{z}_i)\|^2]$. -/
theorem exists_pos_integral_norm_v_modIter_sq_ge [IsProbabilityMeasure μ]
    (hv : IsCocoerciveGameOp lam v) (hβ : IsAdmissibleStepsize lam T₀ b)
    (hM : IsMartingaleNoiseModel v (stepsize T₀ b) x₀ M ℱ μ σ)
    {xStar : E} (hxStar : xStar ∈ nashEqSet v) :
    ∃ Γ₅ > 0, ∀ (t i : ℕ), i ≤ t →
      (∫ ω, ‖v (modIter v (stepsize T₀ b) x₀ M t ω)‖ ^ 2 ∂μ) -
          Γ₅ * (∑ j ∈ Finset.Ico i t, (stepsize T₀ b j) ^ 2) ≤
        ∫ ω, ‖v (modIter v (stepsize T₀ b) x₀ M i ω)‖ ^ 2 ∂μ := by
  refine ⟨max 1 (constΓ₅ lam T₀ b σ x₀ μ xStar), lt_max_of_lt_left zero_lt_one, fun t i hit ↦ ?_⟩
  have hle := integral_norm_v_modIter_sq_ge hv hβ hM hxStar hit
  have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.Ico i t, (stepsize T₀ b j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith [mul_le_mul_of_nonneg_right (le_max_right 1 (constΓ₅ lam T₀ b σ x₀ μ xStar))
    hsum_nonneg]

end Lemma4

end Papers.arxiv_2604_19065
