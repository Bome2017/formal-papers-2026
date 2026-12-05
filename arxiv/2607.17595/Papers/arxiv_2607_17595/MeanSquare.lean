module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Chandak, "Concentration and
   Mean-Square Bounds for Contractive Stochastic Approximation: A Unified Elementary Approach",
   arXiv:2607.17595 (v1), https://arxiv.org/abs/2607.17595v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Papers.arxiv_2607_17595.AuxLemmas

/-!
# Mean-Square Error Bounds for Contractive Stochastic Approximation

Mean-square error bounds for contractive stochastic approximation under both the multiplicative
noise model (where the conditional second moment of the martingale-difference noise scales affinely
with the squared norm of the iterates) and the additive noise model (where the conditional second
moment is uniformly bounded) from Siddharth Chandak, *Concentration and Mean-Square Bounds for
Contractive Stochastic Approximation: A Unified Elementary Approach* (`arXiv:2607.17595v1`).

## Main declarations

* `Papers.arxiv_2607_17595.mseC1`: the stepsize offset threshold
  $\mathfrak{c}_1 = 2\beta + 112\beta\sigma^2\zeta_1(\|\cdot\|_c, d) / (1 - \lambda)^2$.
* `Papers.arxiv_2607_17595.gamma2`: the uniform second-moment induction constant
  $\Gamma_2 = 2 + 8\|x_0 - x^*\|_c^2 + 4\|x^*\|_c^2$.
* `Papers.arxiv_2607_17595.mseC2`: the multiplicative-noise mean-square error constant
  $\mathfrak{c}_2 = 2h\|x_0 - x^*\|_c^2 + 28\beta\sigma^2\Gamma_2\zeta_1(\|\cdot\|_c, d) /
  (1 - \lambda)^2$.
* `Papers.arxiv_2607_17595.mseC5`: the additive-noise mean-square error constant
  $\mathfrak{c}_5 = 2h\|x_0 - x^*\|_c^2 + 28\sigma^2\beta\zeta_1(\|\cdot\|_c, d) /
  (1 - \lambda)^2$.
* `Papers.arxiv_2607_17595.lemma_mse_induction_step_1_xi`,
  `Papers.arxiv_2607_17595.lemma_mse_induction_step_1_z`,
  `Papers.arxiv_2607_17595.lemma_mse_induction_step_1`: conditional mean-square bounds on the
  averaged noise $\xi_m$ ($m \le k$) and auxiliary error $z_k - x^*$ given second-moment control on
  the iterates up to step $k - 1$.
* `Papers.arxiv_2607_17595.lemma_mse_induction_step_2`: inductive propagation of the uniform
  second-moment bound $\mathbb{E}[1 + \|x_k\|_c^2] \le \Gamma_2$ and the mean-square error rate
  $\mathbb{E}[\|x_k - x^*\|_c^2] \le \mathfrak{c}_2 / (k + h)$.
* `Papers.arxiv_2607_17595.thm_mse_explicit`, `Papers.arxiv_2607_17595.thm_mse`: the finite-time
  mean-square error bound under multiplicative martingale-difference noise.
* `Papers.arxiv_2607_17595.thm_mse_additive_explicit`,
  `Papers.arxiv_2607_17595.thm_mse_additive`: the finite-time mean-square error bound under
  additive martingale-difference noise.

## Source correspondence

* Theorem `\label{thm-MSE}` (Section 2.1 and Appendix A.5): `mseC1`, `mseC2`, `thm_mse_explicit`,
  `thm_mse`.
* Lemma `\label{lemma:MSE-induction-step-1}` (Section 3.1 and Appendix A.3):
  `lemma_mse_induction_step_1_xi`, `lemma_mse_induction_step_1_z`, `lemma_mse_induction_step_1`.
* Lemma `\label{lemma:MSE-induction-step-2}` (Section 3.1 and Appendix A.4): `gamma2`,
  `lemma_mse_induction_step_2`.
* Theorem `\label{thm:MSE-additive}` (Appendix C.1): `mseC5`, `thm_mse_additive_explicit`,
  `thm_mse_additive`.

## Formalization Notes

* In Theorem `\label{thm-MSE}` (Section 2.1, `main_arXiv.tex:259–262`), the informal quantifier
  phrase "there exist constants $\mathfrak{c}_1, \mathfrak{c}_2 > 0$ such that if
  $h \ge \mathfrak{c}_1$, then $\mathbb{E}[\|x_k - x^*\|_c^2] \le \mathfrak{c}_2 / (k + h)$"
  places $\mathfrak{c}_2$ before $h$, whereas the explicit formula in Appendix A.5
  (`main_arXiv.tex:506`),
  $\mathfrak{c}_2 = 2h\|x_0 - x^*\|_c^2 + 28\beta\sigma^2\Gamma_2\zeta_1(\|\cdot\|_c, d) /
  (1 - \lambda)^2$, depends linearly on $h$. In `thm_mse`, the quantifier order is stated as
  $\exists \mathfrak{c}_1 > 0,\; \forall h \ge \mathfrak{c}_1,\; \exists \mathfrak{c}_2 > 0,\;
  \forall k,\; \mathbb{E}[\|x_k - x^*\|_c^2] \le \mathfrak{c}_2 / (k + h)$.
-/

public section

open Filter Finset Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2607_17595

/-! ### Explicit constants $\mathfrak{c}_1$, $\Gamma_2$, $\mathfrak{c}_2$, and $\mathfrak{c}_5$ -/

/-- The stepsize offset threshold
$\mathfrak{c}_1 = 2\beta + 112\beta\sigma^2\zeta_1(\|\cdot\|_c, d) / (1 - \lambda)^2$
for the multiplicative-noise mean-square error bound. -/
noncomputable def mseC1 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (lam : ℝ≥0) (β σ : ℝ) : ℝ :=
  2 * β + 112 * β * σ ^ 2 * zeta1 E / (1 - (lam : ℝ)) ^ 2

/-- Definitional expansion of `mseC1`. -/
theorem mseC1_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (lam : ℝ≥0) (β σ : ℝ) :
    mseC1 E lam β σ = 2 * β + 112 * β * σ ^ 2 * zeta1 E / (1 - (lam : ℝ)) ^ 2 := by
  rfl

/-- For $\beta \ge 0$, the threshold `mseC1 E lam β σ` is at least $2\beta$. -/
theorem two_mul_le_mseC1 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (lam : ℝ≥0) {β : ℝ} (hβ : 0 ≤ β) (σ : ℝ) :
    2 * β ≤ mseC1 E lam β σ := by
  rw [mseC1_def]
  have h1 : 0 ≤ 112 * β * σ ^ 2 * zeta1 E / (1 - (lam : ℝ)) ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg σ)) (zeta1_pos E).le)
      (sq_nonneg _)
  linarith

/-- For $\beta \ge 0$, the threshold `mseC1 E lam β σ` dominates its second summand
$112\beta\sigma^2\zeta_1(\|\cdot\|_c, d) / (1 - \lambda)^2$. -/
theorem second_term_le_mseC1 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (lam : ℝ≥0) {β : ℝ} (hβ : 0 ≤ β) (σ : ℝ) :
    112 * β * σ ^ 2 * zeta1 E / (1 - (lam : ℝ)) ^ 2 ≤ mseC1 E lam β σ := by
  rw [mseC1_def]
  linarith

/-- For $\beta > 0$, the threshold `mseC1 E lam β σ` is strictly positive. -/
theorem mseC1_pos (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (lam : ℝ≥0) {β : ℝ} (hβ : 0 < β) (σ : ℝ) :
    0 < mseC1 E lam β σ := by
  have hle := two_mul_le_mseC1 E lam hβ.le σ
  linarith

/-- The uniform second-moment induction constant
$\Gamma_2 = 2 + 8\|x_0 - x^*\|_c^2 + 4\|x^*\|_c^2$. -/
noncomputable def gamma2 {E : Type*} [SeminormedAddCommGroup E] (x₀ xStar : E) : ℝ :=
  2 + 8 * ‖x₀ - xStar‖ ^ 2 + 4 * ‖xStar‖ ^ 2

/-- Definitional expansion of `gamma2`. -/
theorem gamma2_def {E : Type*} [SeminormedAddCommGroup E] (x₀ xStar : E) :
    gamma2 x₀ xStar = 2 + 8 * ‖x₀ - xStar‖ ^ 2 + 4 * ‖xStar‖ ^ 2 := by
  rfl

/-- At `x₀ = xStar`, `gamma2 xStar xStar` simplifies to $2 + 4\|x^*\|_c^2$. -/
@[simp, grind =] theorem gamma2_self {E : Type*} [SeminormedAddCommGroup E] (xStar : E) :
    gamma2 xStar xStar = 2 + 4 * ‖xStar‖ ^ 2 := by
  simp [gamma2_def]

/-- The constant `gamma2 x₀ xStar` is always at least $2$. -/
theorem two_le_gamma2 {E : Type*} [SeminormedAddCommGroup E] (x₀ xStar : E) :
    2 ≤ gamma2 x₀ xStar := by
  rw [gamma2_def]
  have h1 : 0 ≤ 8 * ‖x₀ - xStar‖ ^ 2 + 4 * ‖xStar‖ ^ 2 := by positivity
  linarith

/-- The constant `gamma2 x₀ xStar` is strictly positive. -/
theorem gamma2_pos {E : Type*} [SeminormedAddCommGroup E] (x₀ xStar : E) :
    0 < gamma2 x₀ xStar := by
  linarith [two_le_gamma2 x₀ xStar]

/-- The constant `gamma2 x₀ xStar` is nonnegative. -/
theorem gamma2_nonneg {E : Type*} [SeminormedAddCommGroup E] (x₀ xStar : E) :
    0 ≤ gamma2 x₀ xStar :=
  (gamma2_pos x₀ xStar).le

/-- Elementary squared-norm decomposition $\|x\|^2 \le 2\|x - x^*\|^2 + 2\|x^*\|^2$. -/
theorem norm_sq_le_two_mul_sub_add_two_mul {E : Type*} [SeminormedAddCommGroup E]
    (x xStar : E) :
    ‖x‖ ^ 2 ≤ 2 * ‖x - xStar‖ ^ 2 + 2 * ‖xStar‖ ^ 2 := by
  have htri : ‖x‖ ≤ ‖x - xStar‖ + ‖xStar‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x - xStar) xStar
  have h0 : 0 ≤ ‖x‖ := norm_nonneg x
  nlinarith [sq_nonneg (‖x - xStar‖ - ‖xStar‖)]

/-- Base-case inequality $1 + \|x_0\|^2 \le \Gamma_2(x_0, x^*)$. -/
theorem one_add_norm_sq_le_gamma2 {E : Type*} [SeminormedAddCommGroup E] (x₀ xStar : E) :
    1 + ‖x₀‖ ^ 2 ≤ gamma2 x₀ xStar := by
  rw [gamma2_def]
  have h1 := norm_sq_le_two_mul_sub_add_two_mul x₀ xStar
  have h2 : 0 ≤ ‖x₀ - xStar‖ ^ 2 := sq_nonneg _
  have h3 : 0 ≤ ‖xStar‖ ^ 2 := sq_nonneg _
  linarith

/-- The multiplicative-noise mean-square error numerator constant
$\mathfrak{c}_2 = 2h\|x_0 - x^*\|_c^2 + 28\beta\sigma^2\Gamma_2\zeta_1(\|\cdot\|_c, d) /
(1 - \lambda)^2$. -/
noncomputable def mseC2 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (lam : ℝ≥0) (β h σ : ℝ) (x₀ xStar : E) : ℝ :=
  2 * h * ‖x₀ - xStar‖ ^ 2 +
    28 * β * σ ^ 2 * gamma2 x₀ xStar * zeta1 E / (1 - (lam : ℝ)) ^ 2

/-- Definitional expansion of `mseC2`. -/
theorem mseC2_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (lam : ℝ≥0) (β h σ : ℝ) (x₀ xStar : E) :
    mseC2 E lam β h σ x₀ xStar =
      2 * h * ‖x₀ - xStar‖ ^ 2 +
        28 * β * σ ^ 2 * gamma2 x₀ xStar * zeta1 E / (1 - (lam : ℝ)) ^ 2 := by
  rfl

/-- For $\lambda < 1$, $\beta > 0$, $h \ge 0$, and $\sigma > 0$, `mseC2` is strictly positive. -/
theorem mseC2_pos (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {lam : ℝ≥0} (hlam : (lam : ℝ) < 1)
    {β h σ : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) (hσ : 0 < σ) (x₀ xStar : E) :
    0 < mseC2 E lam β h σ x₀ xStar := by
  rw [mseC2_def]
  have hlam' : 0 < 1 - (lam : ℝ) := by linarith
  have hterm1 : 0 ≤ 2 * h * ‖x₀ - xStar‖ ^ 2 := by positivity
  have hterm2 : 0 < 28 * β * σ ^ 2 * gamma2 x₀ xStar * zeta1 E / (1 - (lam : ℝ)) ^ 2 := by
    have hγ := gamma2_pos x₀ xStar
    have hζ := zeta1_pos E
    positivity
  linarith

/-- The additive-noise mean-square error numerator constant
$\mathfrak{c}_5 = 2h\|x_0 - x^*\|_c^2 + 28\sigma^2\beta\zeta_1(\|\cdot\|_c, d) /
(1 - \lambda)^2$. -/
noncomputable def mseC5 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (lam : ℝ≥0) (β h σ : ℝ) (x₀ xStar : E) : ℝ :=
  2 * h * ‖x₀ - xStar‖ ^ 2 + 28 * σ ^ 2 * β * zeta1 E / (1 - (lam : ℝ)) ^ 2

/-- Definitional expansion of `mseC5`. -/
theorem mseC5_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (lam : ℝ≥0) (β h σ : ℝ) (x₀ xStar : E) :
    mseC5 E lam β h σ x₀ xStar =
      2 * h * ‖x₀ - xStar‖ ^ 2 + 28 * σ ^ 2 * β * zeta1 E / (1 - (lam : ℝ)) ^ 2 := by
  rfl

/-- For $\lambda < 1$, $\beta > 0$, $h \ge 0$, and $\sigma > 0$, `mseC5` is strictly positive. -/
theorem mseC5_pos (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {lam : ℝ≥0} (hlam : (lam : ℝ) < 1)
    {β h σ : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) (hσ : 0 < σ) (x₀ xStar : E) :
    0 < mseC5 E lam β h σ x₀ xStar := by
  rw [mseC5_def]
  have hlam' : 0 < 1 - (lam : ℝ) := by linarith
  have hterm1 : 0 ≤ 2 * h * ‖x₀ - xStar‖ ^ 2 := by positivity
  have hterm2 : 0 < 28 * σ ^ 2 * β * zeta1 E / (1 - (lam : ℝ)) ^ 2 := by
    have hζ := zeta1_pos E
    positivity
  linarith

/-! ### Internal parameter and integrability helpers -/

private lemma two_le_beta_of_div_le {lam : ℝ≥0} (hlam : (lam : ℝ) < 1)
    {β : ℝ} (hβ : 2 / (1 - (lam : ℝ)) ≤ β) : 2 ≤ β := by
  have hlam'_pos : 0 < 1 - (lam : ℝ) := by linarith
  have hlam'_le : 1 - (lam : ℝ) ≤ 1 := by linarith [lam.coe_nonneg]
  have h2 : 2 ≤ 2 / (1 - (lam : ℝ)) := by
    rw [le_div_iff₀ hlam'_pos]
    linarith
  exact h2.trans hβ

private lemma two_le_one_sub_lam_mul_beta {lam : ℝ≥0} (hlam : (lam : ℝ) < 1)
    {β : ℝ} (hβ : 2 / (1 - (lam : ℝ)) ≤ β) : 2 ≤ (1 - (lam : ℝ)) * β := by
  have hlam'_pos : 0 < 1 - (lam : ℝ) := by linarith
  rwa [div_le_iff₀' hlam'_pos] at hβ

private lemma integrable_one_add_norm_saIter_sq
    {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : E → E} {lam : ℝ≥0} (hlam : ContractingWith lam f)
    (β h : ℝ) {M : ℕ → Ω → E} (hM_L2 : ∀ k, MemLp (M k) 2 μ) (x₀ : E) (i : ℕ) :
    Integrable (fun ω ↦ 1 + ‖saIter f β h (fun j ↦ M j ω) x₀ i‖ ^ 2) μ := by
  have hsa_L2 : MemLp (fun ω ↦ saIter f β h (fun j ↦ M j ω) x₀ i) 2 μ :=
    memLp_two_saIter hlam.toLipschitzWith β h (memLp_const x₀) hM_L2 i
  exact (integrable_const (1 : ℝ)).add (hsa_L2.integrable_norm_pow (by norm_num))

private lemma integral_norm_M_sq_le_of_condExp_le
    {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : E → E} {lam : ℝ≥0} (hlam : ContractingWith lam f)
    (β h σ : ℝ) {M : ℕ → Ω → E} (hM_L2 : ∀ k, MemLp (M k) 2 μ)
    (x₀ : E)
    (hM_var : ∀ k, μ[fun ω ↦ ‖M k ω‖ ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ σ ^ 2 * (1 + ‖saIter f β h (fun j ↦ M j ω) x₀ k‖ ^ 2))
    {Γ₁ : ℝ} {i : ℕ}
    (hi : ∫ ω, (1 + ‖saIter f β h (fun j ↦ M j ω) x₀ i‖ ^ 2) ∂μ ≤ Γ₁) :
    ∫ ω, ‖M i ω‖ ^ 2 ∂μ ≤ σ ^ 2 * Γ₁ := by
  have hint_sa := integrable_one_add_norm_saIter_sq hlam β h hM_L2 x₀ i
  have h1 : ∫ ω, ‖M i ω‖ ^ 2 ∂μ ≤
      ∫ ω, σ ^ 2 * (1 + ‖saIter f β h (fun j ↦ M j ω) x₀ i‖ ^ 2) ∂μ := by
    rw [← integral_condExp (ℱ.le i)]
    exact integral_mono_ae integrable_condExp (hint_sa.const_mul (σ ^ 2)) (hM_var i)
  rw [integral_const_mul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hi (sq_nonneg σ))

private lemma integral_norm_auxIter_sub_sq_le
    {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : E → E} {lam : ℝ≥0} (hlam : ContractingWith lam f)
    {xStar : E} (hfix : f xStar = xStar)
    (β h : ℝ) {M : ℕ → Ω → E} (hM_L2 : ∀ k, MemLp (M k) 2 μ) (x₀ : E) (k : ℕ)
    (hβ_nonneg : ∀ i < k, 0 ≤ stepsize β h i)
    (hβ_le_half : ∀ i < k, stepsize β h i ≤ 1 / 2) :
    ∫ ω, ‖auxIter f β h (fun i ↦ M i ω) x₀ k - xStar‖ ^ 2 ∂μ ≤
      (∏ i ∈ Finset.range k, (1 - (1 - (lam : ℝ)) * stepsize β h i)) * ‖x₀ - xStar‖ ^ 2 +
        (3 / (1 - (lam : ℝ))) *
          ∑ i ∈ Finset.range k,
            (stepsize β h i * ∫ ω, ‖xi β h (fun j ↦ M j ω) i‖ ^ 2 ∂μ) *
              ∏ j ∈ Finset.Ico (i + 1) k, (1 - (1 - (lam : ℝ)) * stepsize β h j) := by
  let c₀ : ℝ :=
    (∏ i ∈ Finset.range k, (1 - (1 - (lam : ℝ)) * stepsize β h i)) * ‖x₀ - xStar‖ ^ 2
  let w : ℕ → ℝ := fun i ↦
    stepsize β h i * ∏ j ∈ Finset.Ico (i + 1) k, (1 - (1 - (lam : ℝ)) * stepsize β h j)
  have haux_L2 : MemLp (fun ω ↦ auxIter f β h (fun i ↦ M i ω) x₀ k - xStar) 2 μ :=
    (memLp_two_auxIter hlam.toLipschitzWith β h (memLp_const x₀) hM_L2 k).sub (memLp_const xStar)
  have hint_lhs : Integrable (fun ω ↦ ‖auxIter f β h (fun i ↦ M i ω) x₀ k - xStar‖ ^ 2) μ :=
    haux_L2.integrable_norm_pow (by norm_num)
  have hint_xi : ∀ i, Integrable (fun ω ↦ ‖xi β h (fun j ↦ M j ω) i‖ ^ 2) μ :=
    fun i ↦ (memLp_two_xi β h hM_L2 i).integrable_norm_pow (by norm_num)
  have hint_sum :
      Integrable (fun ω ↦ ∑ i ∈ Finset.range k, w i * ‖xi β h (fun j ↦ M j ω) i‖ ^ 2) μ :=
    integrable_finsetSum _ fun i _ ↦ (hint_xi i).const_mul (w i)
  have hint_rhs :
      Integrable (fun ω ↦ c₀ + (3 / (1 - (lam : ℝ))) *
        ∑ i ∈ Finset.range k, w i * ‖xi β h (fun j ↦ M j ω) i‖ ^ 2) μ :=
    (integrable_const c₀).add (hint_sum.const_mul (3 / (1 - (lam : ℝ))))
  have hmono :
      ∫ ω, ‖auxIter f β h (fun i ↦ M i ω) x₀ k - xStar‖ ^ 2 ∂μ ≤
        ∫ ω, (c₀ + (3 / (1 - (lam : ℝ))) *
          ∑ i ∈ Finset.range k, w i * ‖xi β h (fun j ↦ M j ω) i‖ ^ 2) ∂μ := by
    refine integral_mono hint_lhs hint_rhs fun ω ↦ ?_
    have hunroll := lemma_drift_unrolled hlam hfix β h (fun i ↦ M i ω) x₀ k hβ_nonneg hβ_le_half
    have hsum_eq :
        ∑ i ∈ Finset.range k,
            (stepsize β h i * ‖xi β h (fun j ↦ M j ω) i‖ ^ 2) *
              ∏ j ∈ Finset.Ico (i + 1) k, (1 - (1 - (lam : ℝ)) * stepsize β h j) =
          ∑ i ∈ Finset.range k, w i * ‖xi β h (fun j ↦ M j ω) i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [w]
      ring
    rw [hsum_eq] at hunroll
    exact hunroll
  rw [integral_add (integrable_const c₀) (hint_sum.const_mul (3 / (1 - (lam : ℝ)))),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_finsetSum _ (fun i _ ↦ (hint_xi i).const_mul (w i))] at hmono
  refine hmono.trans_eq ?_
  dsimp only [c₀, w]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul]
  ring

private lemma integral_norm_saIter_sub_sq_le_two_mul
    {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : E → E} {lam : ℝ≥0} (hlam : ContractingWith lam f)
    (β h : ℝ) {M : ℕ → Ω → E} (hM_L2 : ∀ k, MemLp (M k) 2 μ) (x₀ xStar : E) (k : ℕ) :
    ∫ ω, ‖saIter f β h (fun i ↦ M i ω) x₀ k - xStar‖ ^ 2 ∂μ ≤
      2 * ∫ ω, ‖auxIter f β h (fun i ↦ M i ω) x₀ k - xStar‖ ^ 2 ∂μ +
        2 * ∫ ω, ‖xi β h (fun i ↦ M i ω) k‖ ^ 2 ∂μ := by
  have hsa_L2 : MemLp (fun ω ↦ saIter f β h (fun i ↦ M i ω) x₀ k - xStar) 2 μ :=
    (memLp_two_saIter hlam.toLipschitzWith β h (memLp_const x₀) hM_L2 k).sub (memLp_const xStar)
  have haux_L2 : MemLp (fun ω ↦ auxIter f β h (fun i ↦ M i ω) x₀ k - xStar) 2 μ :=
    (memLp_two_auxIter hlam.toLipschitzWith β h (memLp_const x₀) hM_L2 k).sub (memLp_const xStar)
  have hxi_L2 : MemLp (fun ω ↦ xi β h (fun i ↦ M i ω) k) 2 μ := memLp_two_xi β h hM_L2 k
  have hint_sa := hsa_L2.integrable_norm_pow (by norm_num)
  have hint_aux := haux_L2.integrable_norm_pow (by norm_num)
  have hint_xi := hxi_L2.integrable_norm_pow (by norm_num)
  calc ∫ ω, ‖saIter f β h (fun i ↦ M i ω) x₀ k - xStar‖ ^ 2 ∂μ
      ≤ ∫ ω, (2 * ‖auxIter f β h (fun i ↦ M i ω) x₀ k - xStar‖ ^ 2 +
          2 * ‖xi β h (fun i ↦ M i ω) k‖ ^ 2) ∂μ :=
        integral_mono hint_sa ((hint_aux.const_mul 2).add (hint_xi.const_mul 2))
          (fun ω ↦ norm_saIter_sub_sq_le f β h (fun i ↦ M i ω) x₀ xStar k)
    _ = 2 * ∫ ω, ‖auxIter f β h (fun i ↦ M i ω) x₀ k - xStar‖ ^ 2 ∂μ +
          2 * ∫ ω, ‖xi β h (fun i ↦ M i ω) k‖ ^ 2 ∂μ := by
        rw [integral_add (hint_aux.const_mul 2) (hint_xi.const_mul 2),
          integral_const_mul, integral_const_mul]

private lemma mse_step1_xi_of_norm_M_sq_le
    {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [SigmaFiniteFiltration μ ℱ]
    {lam : ℝ≥0} (hlam : (lam : ℝ) < 1)
    {β h σ Γ₁ : ℝ} (hβ : 2 / (1 - (lam : ℝ)) ≤ β) (hh : 2 * β ≤ h) (hΓ₁ : 0 ≤ Γ₁)
    {M : ℕ → Ω → E} (hM : IsMartingaleDifference M ℱ μ) (hM_L2 : ∀ k, MemLp (M k) 2 μ)
    {k : ℕ} (hM_bound : ∀ i < k, ∫ ω, ‖M i ω‖ ^ 2 ∂μ ≤ σ ^ 2 * Γ₁)
    {m : ℕ} (hm : m ≤ k) :
    ∫ ω, ‖xi β h (fun i ↦ M i ω) m‖ ^ 2 ∂μ ≤
      2 * σ ^ 2 * Γ₁ * zeta1 E * stepsize β h m := by
  have hβ2 : 2 ≤ β := two_le_beta_of_div_le hlam hβ
  have hβ_pos : 0 < β := by linarith
  have hh_pos : 0 < h := by linarith
  have hβh : β ≤ h := by linarith
  have hxi_bound := lemma_xi_k_bound hM hM_L2 β h m
    (fun j _ ↦ stepsize_nonneg hβ_pos.le hh_pos.le j)
    (fun j _ ↦ stepsize_le_one hh_pos hβh j)
  have hsum_le :
      ∑ i ∈ Finset.range m,
          (∫ ω, ‖M i ω‖ ^ 2 ∂μ) * stepsize β h i ^ 2 *
            ∏ j ∈ Finset.Ico (i + 1) m, (1 - stepsize β h j) ≤
        (σ ^ 2 * Γ₁) *
          ∑ i ∈ Finset.range m,
            (β ^ 2 / ((i : ℝ) + h) ^ 2) *
              ∏ j ∈ Finset.Ico (i + 1) m, (1 - β / ((j : ℝ) + h)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hi_k : i < k := lt_of_lt_of_le hi hm
    have hMi := hM_bound i hi_k
    have hP_nonneg : 0 ≤ ∏ j ∈ Finset.Ico (i + 1) m, (1 - stepsize β h j) :=
      Finset.prod_nonneg fun j _ ↦ by linarith [stepsize_le_one hh_pos hβh j]
    have hstep_sq : stepsize β h i ^ 2 = β ^ 2 / ((i : ℝ) + h) ^ 2 := by
      rw [stepsize_def, div_pow]
    have hprod_eq :
        ∏ j ∈ Finset.Ico (i + 1) m, (1 - stepsize β h j) =
          ∏ j ∈ Finset.Ico (i + 1) m, (1 - β / ((j : ℝ) + h)) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [stepsize_def]
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hMi (sq_nonneg (stepsize β h i))) hP_nonneg
    rw [hstep_sq, hprod_eq] at hmul ⊢
    exact hmul.trans_eq (mul_assoc _ _ _)
  have haux2 := lemma_aux2_sq (φ := β) (h := h) (ε := β ^ 2) hh_pos (sq_nonneg β) hβ2 hβh m
  have haux2_eq : 2 * (β ^ 2 / (β * ((m : ℝ) + h))) = 2 * stepsize β h m := by
    rw [stepsize_def, sq, mul_div_mul_left β ((m : ℝ) + h) hβ_pos.ne']
  rw [haux2_eq] at haux2
  have hζ_pos : 0 ≤ zeta1 E := (zeta1_pos E).le
  have hσΓ : 0 ≤ σ ^ 2 * Γ₁ := mul_nonneg (sq_nonneg σ) hΓ₁
  calc ∫ ω, ‖xi β h (fun i ↦ M i ω) m‖ ^ 2 ∂μ
      ≤ zeta1 E *
          ((σ ^ 2 * Γ₁) *
            ∑ i ∈ Finset.range m,
              (β ^ 2 / ((i : ℝ) + h) ^ 2) *
                ∏ j ∈ Finset.Ico (i + 1) m, (1 - β / ((j : ℝ) + h))) :=
        hxi_bound.trans (mul_le_mul_of_nonneg_left hsum_le hζ_pos)
    _ ≤ zeta1 E * ((σ ^ 2 * Γ₁) * (2 * stepsize β h m)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left haux2 hσΓ) hζ_pos
    _ = 2 * σ ^ 2 * Γ₁ * zeta1 E * stepsize β h m := by ring

private lemma mse_step1_z_of_norm_M_sq_le
    {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : E → E} {lam : ℝ≥0} (hlam : ContractingWith lam f)
    {xStar : E} (hfix : f xStar = xStar)
    {β h σ Γ₁ : ℝ} (hβ : 2 / (1 - (lam : ℝ)) ≤ β) (hh : 2 * β ≤ h) (hΓ₁ : 0 ≤ Γ₁)
    {M : ℕ → Ω → E} (hM : IsMartingaleDifference M ℱ μ) (hM_L2 : ∀ k, MemLp (M k) 2 μ)
    (x₀ : E) (k : ℕ)
    (hM_bound : ∀ i < k, ∫ ω, ‖M i ω‖ ^ 2 ∂μ ≤ σ ^ 2 * Γ₁) :
    ∫ ω, ‖auxIter f β h (fun i ↦ M i ω) x₀ k - xStar‖ ^ 2 ∂μ ≤
      ‖x₀ - xStar‖ ^ 2 * (h / ((k : ℝ) + h)) +
        (12 * σ ^ 2 * Γ₁ * zeta1 E / (1 - (lam : ℝ)) ^ 2) * (β / ((k : ℝ) + h)) := by
  let lam' : ℝ := 1 - (lam : ℝ)
  have hlam_lt : (lam : ℝ) < 1 := mod_cast hlam.1
  have hlam'_pos : 0 < lam' := by dsimp only [lam']; linarith
  have hlam'_le : lam' ≤ 1 := by dsimp only [lam']; linarith [lam.coe_nonneg]
  have hβ2 : 2 ≤ β := two_le_beta_of_div_le hlam_lt hβ
  have hβ_pos : 0 < β := by linarith
  have hh_pos : 0 < h := by linarith
  have hφ2 : 2 ≤ lam' * β := two_le_one_sub_lam_mul_beta hlam_lt hβ
  have hφ1 : 1 ≤ lam' * β := by linarith
  have hφh : lam' * β ≤ h := by nlinarith
  have hdrift := integral_norm_auxIter_sub_sq_le hlam hfix β h hM_L2 x₀ k
    (fun i _ ↦ stepsize_nonneg hβ_pos.le hh_pos.le i)
    (fun i _ ↦ stepsize_le_half hβ_pos.le hh_pos hh i)
  have hprod_eq :
      ∏ i ∈ Finset.range k, (1 - lam' * stepsize β h i) =
        ∏ i ∈ Finset.range k, (1 - (lam' * β) / ((i : ℝ) + h)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [stepsize_def, mul_div_assoc']
  have hterm1 :
      (∏ i ∈ Finset.range k, (1 - lam' * stepsize β h i)) * ‖x₀ - xStar‖ ^ 2 ≤
        ‖x₀ - xStar‖ ^ 2 * (h / ((k : ℝ) + h)) := by
    rw [hprod_eq, mul_comm]
    exact mul_le_mul_of_nonneg_left (lemma_aux1_of_le hh_pos hφ1 hφh k) (sq_nonneg _)
  have hsum_le :
      ∑ i ∈ Finset.range k,
          (stepsize β h i * ∫ ω, ‖xi β h (fun j ↦ M j ω) i‖ ^ 2 ∂μ) *
            ∏ j ∈ Finset.Ico (i + 1) k, (1 - lam' * stepsize β h j) ≤
        (2 * σ ^ 2 * Γ₁ * zeta1 E) *
          ∑ i ∈ Finset.range k,
            (β ^ 2 / ((i : ℝ) + h) ^ 2) *
              ∏ j ∈ Finset.Ico (i + 1) k, (1 - (lam' * β) / ((j : ℝ) + h)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hxi_i := mse_step1_xi_of_norm_M_sq_le hlam_lt hβ hh hΓ₁ hM hM_L2 hM_bound hi.le
    have hβi_nonneg : 0 ≤ stepsize β h i := stepsize_nonneg hβ_pos.le hh_pos.le i
    have hP_nonneg : 0 ≤ ∏ j ∈ Finset.Ico (i + 1) k, (1 - lam' * stepsize β h j) := by
      refine Finset.prod_nonneg fun j _ ↦ ?_
      have h1 : lam' * stepsize β h j ≤ 1 * 1 :=
        mul_le_mul hlam'_le (stepsize_le_one hh_pos (by linarith) j)
          (stepsize_nonneg hβ_pos.le hh_pos.le j) zero_le_one
      linarith
    have hP_eq :
        ∏ j ∈ Finset.Ico (i + 1) k, (1 - lam' * stepsize β h j) =
          ∏ j ∈ Finset.Ico (i + 1) k, (1 - (lam' * β) / ((j : ℝ) + h)) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [stepsize_def, mul_div_assoc']
    have hstep_sq : stepsize β h i * stepsize β h i = β ^ 2 / ((i : ℝ) + h) ^ 2 := by
      rw [← sq, stepsize_def, div_pow]
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hxi_i hβi_nonneg) hP_nonneg
    calc (stepsize β h i * ∫ ω, ‖xi β h (fun j ↦ M j ω) i‖ ^ 2 ∂μ) *
          ∏ j ∈ Finset.Ico (i + 1) k, (1 - lam' * stepsize β h j)
        ≤ (stepsize β h i * (2 * σ ^ 2 * Γ₁ * zeta1 E * stepsize β h i)) *
            ∏ j ∈ Finset.Ico (i + 1) k, (1 - lam' * stepsize β h j) := hmul
      _ = (2 * σ ^ 2 * Γ₁ * zeta1 E) *
            ((stepsize β h i * stepsize β h i) *
              ∏ j ∈ Finset.Ico (i + 1) k, (1 - lam' * stepsize β h j)) := by ring
      _ = (2 * σ ^ 2 * Γ₁ * zeta1 E) *
            ((β ^ 2 / ((i : ℝ) + h) ^ 2) *
              ∏ j ∈ Finset.Ico (i + 1) k, (1 - (lam' * β) / ((j : ℝ) + h))) := by
          rw [hstep_sq, hP_eq]
  have haux2 := lemma_aux2_sq (φ := lam' * β) (h := h) (ε := β ^ 2)
    hh_pos (sq_nonneg β) hφ2 hφh k
  have hkh_pos : 0 < (k : ℝ) + h := by positivity
  have hterm2 :
      (3 / lam') *
          ∑ i ∈ Finset.range k,
            (stepsize β h i * ∫ ω, ‖xi β h (fun j ↦ M j ω) i‖ ^ 2 ∂μ) *
              ∏ j ∈ Finset.Ico (i + 1) k, (1 - lam' * stepsize β h j) ≤
        (12 * σ ^ 2 * Γ₁ * zeta1 E / lam' ^ 2) * (β / ((k : ℝ) + h)) := by
    have h3lam : 0 ≤ 3 / lam' := div_nonneg (by norm_num) hlam'_pos.le
    have hcoeff : 0 ≤ 2 * σ ^ 2 * Γ₁ * zeta1 E := by
      have := zeta1_pos E
      positivity
    calc (3 / lam') *
          ∑ i ∈ Finset.range k,
            (stepsize β h i * ∫ ω, ‖xi β h (fun j ↦ M j ω) i‖ ^ 2 ∂μ) *
              ∏ j ∈ Finset.Ico (i + 1) k, (1 - lam' * stepsize β h j)
        ≤ (3 / lam') *
            ((2 * σ ^ 2 * Γ₁ * zeta1 E) *
              (2 * (β ^ 2 / ((lam' * β) * ((k : ℝ) + h))))) :=
          mul_le_mul_of_nonneg_left
            (hsum_le.trans (mul_le_mul_of_nonneg_left haux2 hcoeff)) h3lam
      _ = (12 * σ ^ 2 * Γ₁ * zeta1 E / lam' ^ 2) * (β / ((k : ℝ) + h)) := by
          field_simp [hlam'_pos.ne', hβ_pos.ne', hkh_pos.ne']
          ring
  dsimp only [lam'] at hterm1 hterm2 ⊢
  linarith

private lemma mse_saIter_sub_sq_of_norm_M_sq_le
    {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : E → E} {lam : ℝ≥0} (hlam : ContractingWith lam f)
    {xStar : E} (hfix : f xStar = xStar)
    {β h σ Γ₁ : ℝ} (hβ : 2 / (1 - (lam : ℝ)) ≤ β) (hh : 2 * β ≤ h) (hΓ₁ : 0 ≤ Γ₁)
    {M : ℕ → Ω → E} (hM : IsMartingaleDifference M ℱ μ) (hM_L2 : ∀ k, MemLp (M k) 2 μ)
    (x₀ : E) (k : ℕ)
    (hM_bound : ∀ i < k, ∫ ω, ‖M i ω‖ ^ 2 ∂μ ≤ σ ^ 2 * Γ₁) :
    ∫ ω, ‖saIter f β h (fun i ↦ M i ω) x₀ k - xStar‖ ^ 2 ∂μ ≤
      (2 * h * ‖x₀ - xStar‖ ^ 2 +
        28 * β * σ ^ 2 * Γ₁ * zeta1 E / (1 - (lam : ℝ)) ^ 2) / ((k : ℝ) + h) := by
  have hlam_lt : (lam : ℝ) < 1 := mod_cast hlam.1
  have hlam'_pos : 0 < 1 - (lam : ℝ) := by linarith
  have hlam'_le : 1 - (lam : ℝ) ≤ 1 := by linarith [lam.coe_nonneg]
  have hβ_pos : 0 < β := by linarith [two_le_beta_of_div_le hlam_lt hβ]
  have hh_pos : 0 < h := by linarith
  have hkh_pos : 0 < (k : ℝ) + h := by positivity
  have hζ_pos : 0 < zeta1 E := zeta1_pos E
  have hxi_k := mse_step1_xi_of_norm_M_sq_le hlam_lt hβ hh hΓ₁ hM hM_L2 hM_bound le_rfl
  have hz_k := mse_step1_z_of_norm_M_sq_le hlam hfix hβ hh hΓ₁ hM hM_L2 x₀ k hM_bound
  have hsplit := integral_norm_saIter_sub_sq_le_two_mul hlam β h hM_L2 x₀ xStar k
  have h1lam_sq : 1 ≤ 1 / (1 - (lam : ℝ)) ^ 2 := by
    rw [one_le_div (sq_pos_of_pos hlam'_pos)]
    nlinarith
  have h4_le :
      4 * β * σ ^ 2 * Γ₁ * zeta1 E ≤
        (4 * β * σ ^ 2 * Γ₁ * zeta1 E) * (1 / (1 - (lam : ℝ)) ^ 2) := by
    have hnonneg : 0 ≤ 4 * β * σ ^ 2 * Γ₁ * zeta1 E := by positivity
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h1lam_sq hnonneg
  rw [stepsize_def] at hxi_k
  have hdiv := div_le_div_of_nonneg_right h4_le hkh_pos.le
  have hsum_bound :
      2 * (‖x₀ - xStar‖ ^ 2 * (h / ((k : ℝ) + h)) +
          (12 * σ ^ 2 * Γ₁ * zeta1 E / (1 - (lam : ℝ)) ^ 2) * (β / ((k : ℝ) + h))) +
        2 * (2 * σ ^ 2 * Γ₁ * zeta1 E * (β / ((k : ℝ) + h))) ≤
      (2 * h * ‖x₀ - xStar‖ ^ 2 +
        28 * β * σ ^ 2 * Γ₁ * zeta1 E / (1 - (lam : ℝ)) ^ 2) / ((k : ℝ) + h) := by
    calc 2 * (‖x₀ - xStar‖ ^ 2 * (h / ((k : ℝ) + h)) +
            (12 * σ ^ 2 * Γ₁ * zeta1 E / (1 - (lam : ℝ)) ^ 2) * (β / ((k : ℝ) + h))) +
          2 * (2 * σ ^ 2 * Γ₁ * zeta1 E * (β / ((k : ℝ) + h)))
        = (2 * h * ‖x₀ - xStar‖ ^ 2 +
            24 * β * σ ^ 2 * Γ₁ * zeta1 E / (1 - (lam : ℝ)) ^ 2) / ((k : ℝ) + h) +
          (4 * β * σ ^ 2 * Γ₁ * zeta1 E) / ((k : ℝ) + h) := by ring
      _ ≤ (2 * h * ‖x₀ - xStar‖ ^ 2 +
            24 * β * σ ^ 2 * Γ₁ * zeta1 E / (1 - (lam : ℝ)) ^ 2) / ((k : ℝ) + h) +
          ((4 * β * σ ^ 2 * Γ₁ * zeta1 E) * (1 / (1 - (lam : ℝ)) ^ 2)) / ((k : ℝ) + h) :=
        add_le_add_right hdiv _
      _ = (2 * h * ‖x₀ - xStar‖ ^ 2 +
            28 * β * σ ^ 2 * Γ₁ * zeta1 E / (1 - (lam : ℝ)) ^ 2) / ((k : ℝ) + h) := by ring
  linarith

/-! ### Multiplicative-noise induction lemmas and Theorem 1 (`thm_mse`) -/

/-- Part (a) of the first MSE induction lemma: if the conditional second moment of $M_k$ scales as
$\sigma^2(1 + \|x_k\|_c^2)$ and $\mathbb{E}[1 + \|x_i\|_c^2] \le \Gamma_1$ for all $i < k$ with
$\Gamma_1 \ge 0$, then for every $m \le k$,
$\mathbb{E}[\|\xi_m\|_c^2] \le 2\sigma^2\Gamma_1\zeta_1(\|\cdot\|_c, d)\beta_m$. -/
theorem lemma_mse_induction_step_1_xi
    {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : E → E} {lam : ℝ≥0} (hlam : ContractingWith lam f)
    {β h σ Γ₁ : ℝ} (hβ : 2 / (1 - (lam : ℝ)) ≤ β)
    (hh : mseC1 E lam β σ ≤ h) (hΓ₁ : 0 ≤ Γ₁)
    {M : ℕ → Ω → E} (hM : IsMartingaleDifference M ℱ μ) (hM_L2 : ∀ k, MemLp (M k) 2 μ)
    (x₀ : E)
    (hM_var : ∀ k, μ[fun ω ↦ ‖M k ω‖ ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ σ ^ 2 * (1 + ‖saIter f β h (fun i ↦ M i ω) x₀ k‖ ^ 2))
    {k : ℕ}
    (h_ind : ∀ i < k, ∫ ω, (1 + ‖saIter f β h (fun j ↦ M j ω) x₀ i‖ ^ 2) ∂μ ≤ Γ₁)
    {m : ℕ} (hm : m ≤ k) :
    ∫ ω, ‖xi β h (fun i ↦ M i ω) m‖ ^ 2 ∂μ ≤
      2 * σ ^ 2 * Γ₁ * zeta1 E * stepsize β h m := by
  have hlam_lt : (lam : ℝ) < 1 := mod_cast hlam.1
  have hβ2 : 2 ≤ β := two_le_beta_of_div_le hlam_lt hβ
  have h2β : 2 * β ≤ h := (two_mul_le_mseC1 E lam (by linarith) σ).trans hh
  exact mse_step1_xi_of_norm_M_sq_le hlam_lt hβ h2β hΓ₁ hM hM_L2
    (fun i hi ↦ integral_norm_M_sq_le_of_condExp_le hlam β h σ hM_L2 x₀ hM_var (h_ind i hi)) hm

/-- Part (b) of the first MSE induction lemma: if the conditional second moment of $M_k$ scales as
$\sigma^2(1 + \|x_k\|_c^2)$ and $\mathbb{E}[1 + \|x_i\|_c^2] \le \Gamma_1$ for all $i < k$ with
$\Gamma_1 \ge 0$, then
$\mathbb{E}[\|z_k - x^*\|_c^2] \le \|x_0 - x^*\|_c^2 \frac{h}{k + h}
  + \frac{12\sigma^2\Gamma_1\zeta_1(\|\cdot\|_c, d)}{(1 - \lambda)^2} \frac{\beta}{k + h}$. -/
theorem lemma_mse_induction_step_1_z
    {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : E → E} {lam : ℝ≥0} (hlam : ContractingWith lam f)
    {β h σ Γ₁ : ℝ} (hβ : 2 / (1 - (lam : ℝ)) ≤ β)
    (hh : mseC1 E lam β σ ≤ h) (hΓ₁ : 0 ≤ Γ₁)
    {M : ℕ → Ω → E} (hM : IsMartingaleDifference M ℱ μ) (hM_L2 : ∀ k, MemLp (M k) 2 μ)
    (x₀ : E)
    (hM_var : ∀ k, μ[fun ω ↦ ‖M k ω‖ ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ σ ^ 2 * (1 + ‖saIter f β h (fun i ↦ M i ω) x₀ k‖ ^ 2))
    (k : ℕ)
    (h_ind : ∀ i < k, ∫ ω, (1 + ‖saIter f β h (fun j ↦ M j ω) x₀ i‖ ^ 2) ∂μ ≤ Γ₁) :
    ∫ ω, ‖auxIter f β h (fun i ↦ M i ω) x₀ k - hlam.fixedPoint f‖ ^ 2 ∂μ ≤
      ‖x₀ - hlam.fixedPoint f‖ ^ 2 * (h / ((k : ℝ) + h)) +
        (12 * σ ^ 2 * Γ₁ * zeta1 E / (1 - (lam : ℝ)) ^ 2) * (β / ((k : ℝ) + h)) := by
  have hlam_lt : (lam : ℝ) < 1 := mod_cast hlam.1
  have hβ2 : 2 ≤ β := two_le_beta_of_div_le hlam_lt hβ
  have h2β : 2 * β ≤ h := (two_mul_le_mseC1 E lam (by linarith) σ).trans hh
  exact mse_step1_z_of_norm_M_sq_le hlam hlam.fixedPoint_isFixedPt hβ h2β hΓ₁ hM hM_L2 x₀ k
    (fun i hi ↦ integral_norm_M_sq_le_of_condExp_le hlam β h σ hM_L2 x₀ hM_var (h_ind i hi))

/-- Combined statement of the first MSE induction lemma: under the setting of the multiplicative
mean-square theorem, if $\mathbb{E}[1 + \|x_i\|_c^2] \le \Gamma_1$ for all $i < k$ with
$\Gamma_1 \ge 0$, then both the averaged-noise bound (for all $m \le k$) and the auxiliary-iterate
bound at step $k$ hold. -/
theorem lemma_mse_induction_step_1
    {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : E → E} {lam : ℝ≥0} (hlam : ContractingWith lam f)
    {β h σ Γ₁ : ℝ} (hβ : 2 / (1 - (lam : ℝ)) ≤ β)
    (hh : mseC1 E lam β σ ≤ h) (hΓ₁ : 0 ≤ Γ₁)
    {M : ℕ → Ω → E} (hM : IsMartingaleDifference M ℱ μ) (hM_L2 : ∀ k, MemLp (M k) 2 μ)
    (x₀ : E)
    (hM_var : ∀ k, μ[fun ω ↦ ‖M k ω‖ ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ σ ^ 2 * (1 + ‖saIter f β h (fun i ↦ M i ω) x₀ k‖ ^ 2))
    (k : ℕ)
    (h_ind : ∀ i < k, ∫ ω, (1 + ‖saIter f β h (fun j ↦ M j ω) x₀ i‖ ^ 2) ∂μ ≤ Γ₁) :
    (∀ m ≤ k, ∫ ω, ‖xi β h (fun i ↦ M i ω) m‖ ^ 2 ∂μ ≤
      2 * σ ^ 2 * Γ₁ * zeta1 E * stepsize β h m) ∧
    ∫ ω, ‖auxIter f β h (fun i ↦ M i ω) x₀ k - hlam.fixedPoint f‖ ^ 2 ∂μ ≤
      ‖x₀ - hlam.fixedPoint f‖ ^ 2 * (h / ((k : ℝ) + h)) +
        (12 * σ ^ 2 * Γ₁ * zeta1 E / (1 - (lam : ℝ)) ^ 2) * (β / ((k : ℝ) + h)) :=
  ⟨fun _ hm ↦ lemma_mse_induction_step_1_xi hlam hβ hh hΓ₁ hM hM_L2 x₀ hM_var h_ind hm,
    lemma_mse_induction_step_1_z hlam hβ hh hΓ₁ hM hM_L2 x₀ hM_var k h_ind⟩

/-- Second MSE induction lemma: under the setting of the multiplicative mean-square theorem, if
$\mathbb{E}[1 + \|x_i\|_c^2] \le \Gamma_2$ for all $i < k$ where
$\Gamma_2 = 2 + 8\|x_0 - x^*\|_c^2 + 4\|x^*\|_c^2$, then
(a) $\mathbb{E}[\|x_k - x^*\|_c^2] \le \mathfrak{c}_2 / (k + h)$ and
(b) $\mathbb{E}[1 + \|x_k\|_c^2] \le \Gamma_2$. -/
theorem lemma_mse_induction_step_2
    {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : E → E} {lam : ℝ≥0} (hlam : ContractingWith lam f)
    {β h σ : ℝ} (hβ : 2 / (1 - (lam : ℝ)) ≤ β)
    (hh : mseC1 E lam β σ ≤ h)
    {M : ℕ → Ω → E} (hM : IsMartingaleDifference M ℱ μ) (hM_L2 : ∀ k, MemLp (M k) 2 μ)
    (x₀ : E)
    (hM_var : ∀ k, μ[fun ω ↦ ‖M k ω‖ ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ σ ^ 2 * (1 + ‖saIter f β h (fun i ↦ M i ω) x₀ k‖ ^ 2))
    (k : ℕ)
    (h_ind : ∀ i < k, ∫ ω, (1 + ‖saIter f β h (fun j ↦ M j ω) x₀ i‖ ^ 2) ∂μ ≤
      gamma2 x₀ (hlam.fixedPoint f)) :
    ∫ ω, ‖saIter f β h (fun i ↦ M i ω) x₀ k - hlam.fixedPoint f‖ ^ 2 ∂μ ≤
      mseC2 E lam β h σ x₀ (hlam.fixedPoint f) / ((k : ℝ) + h) ∧
    ∫ ω, (1 + ‖saIter f β h (fun i ↦ M i ω) x₀ k‖ ^ 2) ∂μ ≤
      gamma2 x₀ (hlam.fixedPoint f) := by
  let xStar := hlam.fixedPoint f
  let Γ₂ := gamma2 x₀ xStar
  have hβ_pos : 0 < β := by linarith [two_le_beta_of_div_le (mod_cast hlam.1) hβ]
  have h2β : 2 * β ≤ h := (two_mul_le_mseC1 E lam hβ_pos.le σ).trans hh
  have hh_pos : 0 < h := by linarith
  have hkh_pos : 0 < (k : ℝ) + h := by positivity
  have hpart_a :
      ∫ ω, ‖saIter f β h (fun i ↦ M i ω) x₀ k - xStar‖ ^ 2 ∂μ ≤
        mseC2 E lam β h σ x₀ xStar / ((k : ℝ) + h) := by
    rw [mseC2_def]
    exact mse_saIter_sub_sq_of_norm_M_sq_le hlam hlam.fixedPoint_isFixedPt hβ h2β
      (gamma2_nonneg x₀ xStar) hM hM_L2 x₀ k
      (fun i hi ↦ integral_norm_M_sq_le_of_condExp_le hlam β h σ hM_L2 x₀ hM_var (h_ind i hi))
  refine ⟨hpart_a, ?_⟩
  have hsa_L2 : MemLp (fun ω ↦ saIter f β h (fun i ↦ M i ω) x₀ k) 2 μ :=
    memLp_two_saIter hlam.toLipschitzWith β h (memLp_const x₀) hM_L2 k
  have hsa_sub_L2 : MemLp (fun ω ↦ saIter f β h (fun i ↦ M i ω) x₀ k - xStar) 2 μ :=
    hsa_L2.sub (memLp_const xStar)
  have hint_1add := (integrable_const (1 : ℝ)).add (hsa_L2.integrable_norm_pow (by norm_num))
  have hint_sub := hsa_sub_L2.integrable_norm_pow (by norm_num)
  have hint_decomp :
      ∫ ω, (1 + ‖saIter f β h (fun i ↦ M i ω) x₀ k‖ ^ 2) ∂μ ≤
        (1 + 2 * ‖xStar‖ ^ 2) +
          2 * ∫ ω, ‖saIter f β h (fun i ↦ M i ω) x₀ k - xStar‖ ^ 2 ∂μ := by
    calc ∫ ω, (1 + ‖saIter f β h (fun i ↦ M i ω) x₀ k‖ ^ 2) ∂μ
        ≤ ∫ ω, ((1 + 2 * ‖xStar‖ ^ 2) +
            2 * ‖saIter f β h (fun i ↦ M i ω) x₀ k - xStar‖ ^ 2) ∂μ := by
          refine integral_mono hint_1add
            ((integrable_const (1 + 2 * ‖xStar‖ ^ 2)).add (hint_sub.const_mul 2)) fun ω ↦ ?_
          have := norm_sq_le_two_mul_sub_add_two_mul (saIter f β h (fun i ↦ M i ω) x₀ k) xStar
          linarith
      _ = (1 + 2 * ‖xStar‖ ^ 2) +
            2 * ∫ ω, ‖saIter f β h (fun i ↦ M i ω) x₀ k - xStar‖ ^ 2 ∂μ := by
          rw [integral_add (integrable_const _) (hint_sub.const_mul 2),
            integral_const, probReal_univ, one_smul, integral_const_mul]
  have hh_div_le : h / ((k : ℝ) + h) ≤ 1 := by
    rw [div_le_one hkh_pos]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hterm_x0 :
      4 * ‖x₀ - xStar‖ ^ 2 * (h / ((k : ℝ) + h)) ≤ 4 * ‖x₀ - xStar‖ ^ 2 := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hh_div_le (mul_nonneg (by norm_num) (sq_nonneg _))
  have hh_112 : 112 * β * σ ^ 2 * zeta1 E / (1 - (lam : ℝ)) ^ 2 ≤ (k : ℝ) + h := by
    have h1 := (second_term_le_mseC1 E lam hβ_pos.le σ).trans hh
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hterm_Γ2 :
      (56 * β * σ ^ 2 * Γ₂ * zeta1 E / (1 - (lam : ℝ)) ^ 2) / ((k : ℝ) + h) ≤ Γ₂ / 2 := by
    rw [div_le_iff₀ hkh_pos]
    calc 56 * β * σ ^ 2 * Γ₂ * zeta1 E / (1 - (lam : ℝ)) ^ 2
        = (112 * β * σ ^ 2 * zeta1 E / (1 - (lam : ℝ)) ^ 2) * (Γ₂ / 2) := by ring
      _ ≤ ((k : ℝ) + h) * (Γ₂ / 2) :=
          mul_le_mul_of_nonneg_right hh_112 (half_pos (gamma2_pos x₀ xStar)).le
      _ = Γ₂ / 2 * ((k : ℝ) + h) := by ring
  have h2_c2 :
      2 * (mseC2 E lam β h σ x₀ xStar / ((k : ℝ) + h)) =
        4 * ‖x₀ - xStar‖ ^ 2 * (h / ((k : ℝ) + h)) +
          (56 * β * σ ^ 2 * Γ₂ * zeta1 E / (1 - (lam : ℝ)) ^ 2) / ((k : ℝ) + h) := by
    rw [mseC2_def]
    dsimp only [Γ₂]
    ring
  have hγ_ident : 1 + 2 * ‖xStar‖ ^ 2 + 4 * ‖x₀ - xStar‖ ^ 2 + Γ₂ / 2 = Γ₂ := by
    dsimp only [Γ₂]
    rw [gamma2_def]
    ring
  calc ∫ ω, (1 + ‖saIter f β h (fun i ↦ M i ω) x₀ k‖ ^ 2) ∂μ
      ≤ (1 + 2 * ‖xStar‖ ^ 2) + 2 * (mseC2 E lam β h σ x₀ xStar / ((k : ℝ) + h)) :=
        hint_decomp.trans (add_le_add_right (mul_le_mul_of_nonneg_left hpart_a (by norm_num)) _)
    _ = (1 + 2 * ‖xStar‖ ^ 2) +
          (4 * ‖x₀ - xStar‖ ^ 2 * (h / ((k : ℝ) + h)) +
            (56 * β * σ ^ 2 * Γ₂ * zeta1 E / (1 - (lam : ℝ)) ^ 2) / ((k : ℝ) + h)) := by
        rw [h2_c2]
    _ ≤ 1 + 2 * ‖xStar‖ ^ 2 + 4 * ‖x₀ - xStar‖ ^ 2 + Γ₂ / 2 := by
        linarith
    _ = Γ₂ := hγ_ident

/-- Uniform second-moment bound on the SA iterates under the multiplicative noise model:
for every $k \in \mathbb{N}$, $\mathbb{E}[1 + \|x_k\|_c^2] \le \Gamma_2(x_0, x^*)$. -/
theorem integral_one_add_norm_saIter_sq_le_gamma2
    {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : E → E} {lam : ℝ≥0} (hlam : ContractingWith lam f)
    {β h σ : ℝ} (hβ : 2 / (1 - (lam : ℝ)) ≤ β)
    (hh : mseC1 E lam β σ ≤ h)
    {M : ℕ → Ω → E} (hM : IsMartingaleDifference M ℱ μ) (hM_L2 : ∀ k, MemLp (M k) 2 μ)
    (x₀ : E)
    (hM_var : ∀ k, μ[fun ω ↦ ‖M k ω‖ ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ σ ^ 2 * (1 + ‖saIter f β h (fun i ↦ M i ω) x₀ k‖ ^ 2))
    (k : ℕ) :
    ∫ ω, (1 + ‖saIter f β h (fun i ↦ M i ω) x₀ k‖ ^ 2) ∂μ ≤
      gamma2 x₀ (hlam.fixedPoint f) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    exact (lemma_mse_induction_step_2 hlam hβ hh hM hM_L2 x₀ hM_var k ih).2

/-- Explicit-constant form of the multiplicative-noise mean-square error bound: if $f$ is
$\lambda$-contractive, $M$ is a square-integrable martingale-difference sequence satisfying
$\mathbb{E}[\|M_k\|_c^2 \mid \mathcal{F}_k] \le \sigma^2(1 + \|x_k\|_c^2)$,
$\beta \ge 2 / (1 - \lambda)$, and $h \ge \mathfrak{c}_1$, then for all $k \ge 0$,
$\mathbb{E}[\|x_k - x^*\|_c^2] \le \mathfrak{c}_2 / (k + h)$. -/
theorem thm_mse_explicit
    {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : E → E} {lam : ℝ≥0} (hlam : ContractingWith lam f)
    {β h σ : ℝ} (hβ : 2 / (1 - (lam : ℝ)) ≤ β)
    (hh : mseC1 E lam β σ ≤ h)
    {M : ℕ → Ω → E} (hM : IsMartingaleDifference M ℱ μ) (hM_L2 : ∀ k, MemLp (M k) 2 μ)
    (x₀ : E)
    (hM_var : ∀ k, μ[fun ω ↦ ‖M k ω‖ ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ σ ^ 2 * (1 + ‖saIter f β h (fun i ↦ M i ω) x₀ k‖ ^ 2))
    (k : ℕ) :
    ∫ ω, ‖saIter f β h (fun i ↦ M i ω) x₀ k - hlam.fixedPoint f‖ ^ 2 ∂μ ≤
      mseC2 E lam β h σ x₀ (hlam.fixedPoint f) / ((k : ℝ) + h) :=
  (lemma_mse_induction_step_2 hlam hβ hh hM hM_L2 x₀ hM_var k fun i _ ↦
    integral_one_add_norm_saIter_sq_le_gamma2 hlam hβ hh hM hM_L2 x₀ hM_var i).1

/-- Existential form of the finite-time mean-square error bound under multiplicative
martingale-difference noise (with $\mathfrak{c}_2 > 0$ quantified after $h \ge \mathfrak{c}_1$):
under $\lambda$-contractivity of $f$, square-integrable martingale-difference noise $M$ satisfying
$\mathbb{E}[\|M_k\|_c^2 \mid \mathcal{F}_k] \le \sigma^2(1 + \|x_k\|_c^2)$ with $\sigma > 0$, and
$\beta \ge 2 / (1 - \lambda)$, there exists $\mathfrak{c}_1 > 0$ such that for every
$h \ge \mathfrak{c}_1$, there exists $\mathfrak{c}_2 > 0$ satisfying
$\mathbb{E}[\|x_k - x^*\|_c^2] \le \mathfrak{c}_2 / (k + h)$ for all $k \ge 0$. -/
theorem thm_mse
    {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : E → E} {lam : ℝ≥0} (hlam : ContractingWith lam f)
    {β σ : ℝ} (hσ : 0 < σ) (hβ : 2 / (1 - (lam : ℝ)) ≤ β)
    {M : ℕ → Ω → E} (hM : IsMartingaleDifference M ℱ μ) (hM_L2 : ∀ k, MemLp (M k) 2 μ)
    (x₀ : E) :
    ∃ c₁ > 0, ∀ h : ℝ, c₁ ≤ h →
      (∀ k, μ[fun ω ↦ ‖M k ω‖ ^ 2 | ℱ k] ≤ᵐ[μ]
        fun ω ↦ σ ^ 2 * (1 + ‖saIter f β h (fun i ↦ M i ω) x₀ k‖ ^ 2)) →
      ∃ c₂ > 0, ∀ k : ℕ,
        ∫ ω, ‖saIter f β h (fun i ↦ M i ω) x₀ k - hlam.fixedPoint f‖ ^ 2 ∂μ ≤
          c₂ / ((k : ℝ) + h) := by
  have hlam_lt : (lam : ℝ) < 1 := mod_cast hlam.1
  have hβ2 : 2 ≤ β := two_le_beta_of_div_le hlam_lt hβ
  have hβ_pos : 0 < β := by linarith
  have hc₁_pos : 0 < mseC1 E lam β σ := mseC1_pos E lam hβ_pos σ
  refine ⟨mseC1 E lam β σ, hc₁_pos, fun h hh hM_var ↦ ?_⟩
  have hh_nonneg : 0 ≤ h := (hc₁_pos.trans_le hh).le
  refine ⟨mseC2 E lam β h σ x₀ (hlam.fixedPoint f),
    mseC2_pos E hlam_lt hβ_pos hh_nonneg hσ x₀ (hlam.fixedPoint f),
    fun k ↦ thm_mse_explicit hlam hβ hh hM hM_L2 x₀ hM_var k⟩

/-! ### Additive-noise mean-square error bound (`thm_mse_additive`) -/

/-- Explicit-constant form of the additive-noise mean-square error bound: if $f$ is
$\lambda$-contractive, $M$ is a square-integrable martingale-difference sequence satisfying
$\mathbb{E}[\|M_k\|_c^2 \mid \mathcal{F}_k] \le \sigma^2$, $\beta \ge 2 / (1 - \lambda)$, and
$h \ge 2\beta$, then for all $k \ge 0$,
$\mathbb{E}[\|x_k - x^*\|_c^2] \le \mathfrak{c}_5 / (k + h)$. -/
theorem thm_mse_additive_explicit
    {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : E → E} {lam : ℝ≥0} (hlam : ContractingWith lam f)
    {β h σ : ℝ} (hβ : 2 / (1 - (lam : ℝ)) ≤ β) (hh : 2 * β ≤ h)
    {M : ℕ → Ω → E} (hM : IsMartingaleDifference M ℱ μ) (hM_L2 : ∀ k, MemLp (M k) 2 μ)
    (x₀ : E)
    (hM_var : ∀ k, μ[fun ω ↦ ‖M k ω‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ 2)
    (k : ℕ) :
    ∫ ω, ‖saIter f β h (fun i ↦ M i ω) x₀ k - hlam.fixedPoint f‖ ^ 2 ∂μ ≤
      mseC5 E lam β h σ x₀ (hlam.fixedPoint f) / ((k : ℝ) + h) := by
  have hM_bound : ∀ i < k, ∫ ω, ‖M i ω‖ ^ 2 ∂μ ≤ σ ^ 2 * 1 := by
    intro i _
    rw [mul_one, ← integral_condExp (ℱ.le i)]
    calc ∫ ω, μ[fun ω' ↦ ‖M i ω'‖ ^ 2 | ℱ i] ω ∂μ
        ≤ ∫ _ω, σ ^ 2 ∂μ :=
          integral_mono_ae integrable_condExp (integrable_const (σ ^ 2)) (hM_var i)
      _ = σ ^ 2 := by simp [probReal_univ]
  have h1 := mse_saIter_sub_sq_of_norm_M_sq_le hlam hlam.fixedPoint_isFixedPt hβ hh zero_le_one
    hM hM_L2 x₀ k hM_bound
  refine h1.trans_eq ?_
  rw [mseC5_def]
  ring

/-- Existential form of the finite-time mean-square error bound under additive
martingale-difference noise: under $\lambda$-contractivity of $f$, square-integrable
martingale-difference noise $M$ satisfying $\mathbb{E}[\|M_k\|_c^2 \mid \mathcal{F}_k] \le \sigma^2$
with $\sigma > 0$, $\beta \ge 2 / (1 - \lambda)$, and $h \ge 2\beta$, there exists
$\mathfrak{c}_5 > 0$ such that
$\mathbb{E}[\|x_k - x^*\|_c^2] \le \mathfrak{c}_5 / (k + h)$ for all $k \ge 0$. -/
theorem thm_mse_additive
    {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : E → E} {lam : ℝ≥0} (hlam : ContractingWith lam f)
    {β h σ : ℝ} (hσ : 0 < σ) (hβ : 2 / (1 - (lam : ℝ)) ≤ β) (hh : 2 * β ≤ h)
    {M : ℕ → Ω → E} (hM : IsMartingaleDifference M ℱ μ) (hM_L2 : ∀ k, MemLp (M k) 2 μ)
    (x₀ : E)
    (hM_var : ∀ k, μ[fun ω ↦ ‖M k ω‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ 2) :
    ∃ c₅ > 0, ∀ k : ℕ,
      ∫ ω, ‖saIter f β h (fun i ↦ M i ω) x₀ k - hlam.fixedPoint f‖ ^ 2 ∂μ ≤
        c₅ / ((k : ℝ) + h) := by
  have hlam_lt : (lam : ℝ) < 1 := mod_cast hlam.1
  have hβ2 : 2 ≤ β := two_le_beta_of_div_le hlam_lt hβ
  have hβ_pos : 0 < β := by linarith
  have hh_nonneg : 0 ≤ h := by linarith
  refine ⟨mseC5 E lam β h σ x₀ (hlam.fixedPoint f),
    mseC5_pos E hlam_lt hβ_pos hh_nonneg hσ x₀ (hlam.fixedPoint f),
    fun k ↦ thm_mse_additive_explicit hlam hβ hh hM hM_L2 x₀ hM_var k⟩

end Papers.arxiv_2607_17595
