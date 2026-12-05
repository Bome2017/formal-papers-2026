module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao Ji, Guanghui Lan, "Stochastic
   Auto-conditioned Fast Gradient Methods with Optimal Rates", arXiv:2604.06525,
   https://arxiv.org/abs/2604.06525. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_06525.Defs
public import Papers.arxiv_2604_06525.ElementaryBounds

/-!
# One-Step Analysis for AC-FGM-S

This module formalizes the one-step variational and local smoothness bias analysis of Section 2.1
and Section 4 of `arXiv:2604.06525` on a real Hilbert space `E`:

1. **Hilbert-space quadratic identities**:
   `two_mul_inner_sub_eq_norm_sq`, `norm_add_sq_le_two_mul`, `norm_sub_sq_le_two_mul`,
   `norm_affine_comb_sq`, `inner_le_weighted_sq`.
2. **Local smoothness bias and one-step descent**:
   `empLocalSmooth_inv_sub_condExp` (`\label{lem:bias-local cocoercivity-based smoothnes}`),
   `descent_one_step_algebra`, and the repaired `descent_one_step_equality_and_ge`
   (`\label{lem:descent-one-step-equality}`: almost-sure equality on `{ΔG ≠ 0}` and universal
   almost-sure `≥` everywhere).
3. **Anchored proximal optimality inequality**:
   `optimality_condition_lemma` (`\label{lem:optimality-condition}`).
4. **One-step recursion and initial step bound**:
   `one_step_recursion` (repaired `\label{prop:main-recursion}` with the restored `1 / 2` factor on
   the smoothness-fluctuation term `η_k τ_{k-1} (L̃_{k-1} - L_{k-1}) ‖x_{k-1} - x_{k-2}‖²`) and
   `initial_prox_step_bound`.

## Main declarations

* `Papers.«arxiv-2604.06525».empLocalSmooth_inv_sub_condExp`
* `Papers.«arxiv-2604.06525».descent_one_step_equality_and_ge`
* `Papers.«arxiv-2604.06525».optimality_condition_lemma`
* `Papers.«arxiv-2604.06525».one_step_recursion`
* `Papers.«arxiv-2604.06525».initial_prox_step_bound`

## Source correspondence

* `main.tex` (`arXiv:2604.06525`),
  `\label{lem:bias-local cocoercivity-based smoothnes}`,
  `\label{lem:descent-one-step-equality}`, `\label{lem:optimality-condition}`,
  `\label{prop:main-recursion}`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Real Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2604_06525

/-! ### 1. Hilbert-space quadratic identities and inequalities -/

section HilbertIdentities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Three-point Euclidean identity `2 ⟨y - x, z - y⟩ = ‖x - z‖² - ‖x - y‖² - ‖y - z‖²`. -/
theorem two_mul_inner_sub_eq_norm_sq (x y z : E) :
    2 * ⟪y - x, z - y⟫ = ‖x - z‖ ^ 2 - ‖x - y‖ ^ 2 - ‖y - z‖ ^ 2 := by
  have h1 : ‖x - z‖ ^ 2 = ‖(x - y) + (y - z)‖ ^ 2 := by congr 1; abel
  rw [h1, norm_add_sq_real]
  have hinner : ⟪x - y, y - z⟫ = ⟪y - x, z - y⟫ := by
    rw [show x - y = -(y - x) by abel, show y - z = -(z - y) by abel, inner_neg_neg]
  linarith

/-- Parallelogram-derived bound `‖a + b‖² ≤ 2 ‖a‖² + 2 ‖b‖²`. -/
theorem norm_add_sq_le_two_mul (a b : E) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have hpar := parallelogram_law_with_norm ℝ a b
  nlinarith [sq_nonneg ‖a - b‖]

/-- Parallelogram-derived bound `‖a - b‖² ≤ 2 ‖a‖² + 2 ‖b‖²`. -/
theorem norm_sub_sq_le_two_mul (a b : E) : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have hpar := parallelogram_law_with_norm ℝ a b
  nlinarith [sq_nonneg ‖a + b‖]

/-- Affine combination norm-squared identity
`‖α • a + (1 - α) • b‖² = α ‖a‖² + (1 - α) ‖b‖² - α (1 - α) ‖a - b‖²`. -/
theorem norm_affine_comb_sq (α : ℝ) (a b : E) :
    ‖α • a + (1 - α) • b‖ ^ 2 =
      α * ‖a‖ ^ 2 + (1 - α) * ‖b‖ ^ 2 - α * (1 - α) * ‖a - b‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
    real_inner_smul_left, real_inner_smul_right]
  ring

/-- Weighted Cauchy–Schwarz / Young inequality `⟪u, v⟫ ≤ (1 / (4 c)) ‖u‖² + c ‖v‖²` for `c > 0`. -/
theorem inner_le_weighted_sq (u v : E) {c : ℝ} (hc : 0 < c) :
    ⟪u, v⟫ ≤ (1 / (4 * c)) * ‖u‖ ^ 2 + c * ‖v‖ ^ 2 := by
  have hcs : ⟪u, v⟫ ≤ ‖u‖ * ‖v‖ := real_inner_le_norm u v
  have hsq : 0 ≤ (‖u‖ / (2 * Real.sqrt c) - Real.sqrt c * ‖v‖) ^ 2 := sq_nonneg _
  have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have hcsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
  have hexp : (‖u‖ / (2 * Real.sqrt c) - Real.sqrt c * ‖v‖) ^ 2 =
      (1 / (4 * c)) * ‖u‖ ^ 2 + c * ‖v‖ ^ 2 - ‖u‖ * ‖v‖ := by
    field_simp [hsc, hc.ne']
    rw [show Real.sqrt c ^ 2 = c from hcsq]
    ring
  linarith

end HilbertIdentities

/-! ### 2. Local smoothness bias identity and one-step descent -/

section BiasAndDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
/-- Unconditional algebraic inverse formula `(empLocalSmooth dg tRem)⁻¹ = 2 * tRem / ‖dg‖ ^ 2`. -/
theorem empLocalSmooth_inv_eq (dg : E) (tRem : ℝ) :
    (empLocalSmooth dg tRem)⁻¹ = 2 * tRem / ‖dg‖ ^ 2 := by
  rw [empLocalSmooth_def, inv_div]

/-- **Bias identity for the inverse local cocoercivity smoothness estimator**
(`\label{lem:bias-local cocoercivity-based smoothnes}`): given `𝒢`-measurable `dg` and unbiased
conditional expectation of `tRem` given `𝒢`,
`L̄⁻¹ - 𝔼[L̄⁻¹ | 𝒢] = (L̃ - L) ‖xCurr - xPrev‖² / ‖dg‖²` almost surely. -/
theorem empLocalSmooth_inv_sub_condExp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {𝒢 : MeasurableSpace Ω}
    {f : E → ℝ} {gradF : E → E} {xPrev xCurr dg : Ω → E} {tRem Ltilde Lpop : Ω → ℝ}
    (hdg_meas : StronglyMeasurable[𝒢] dg)
    (ht_int : Integrable tRem μ)
    (hinv_int : Integrable (fun ω ↦ (empLocalSmooth (dg ω) (tRem ω))⁻¹) μ)
    (ht_ce : μ[tRem | 𝒢] =ᵐ[μ]
      fun ω ↦ f (xPrev ω) - f (xCurr ω) - ⟪gradF (xCurr ω), xPrev ω - xCurr ω⟫)
    (hLtilde : ∀ ω, Ltilde ω * ‖xCurr ω - xPrev ω‖ ^ 2 = 2 * tRem ω)
    (hLpop : ∀ ω, Lpop ω * ‖xCurr ω - xPrev ω‖ ^ 2 =
      2 * (f (xPrev ω) - f (xCurr ω) - ⟪gradF (xCurr ω), xPrev ω - xCurr ω⟫)) :
    (fun ω ↦ (empLocalSmooth (dg ω) (tRem ω))⁻¹ -
      μ[fun ω' ↦ (empLocalSmooth (dg ω') (tRem ω'))⁻¹ | 𝒢] ω) =ᵐ[μ]
    fun ω ↦ (Ltilde ω - Lpop ω) * ‖xCurr ω - xPrev ω‖ ^ 2 / ‖dg ω‖ ^ 2 := by
  let coeff : Ω → ℝ := fun ω ↦ 2 / ‖dg ω‖ ^ 2
  have hcoeff_meas : StronglyMeasurable[𝒢] coeff :=
    stronglyMeasurable_const.div (hdg_meas.norm.pow 2)
  have heq_fun : (fun ω ↦ (empLocalSmooth (dg ω) (tRem ω))⁻¹) = coeff * tRem := by
    ext ω
    simp only [Pi.mul_apply, coeff, empLocalSmooth_inv_eq]
    ring
  have hmul_int : Integrable (coeff * tRem) μ := heq_fun ▸ hinv_int
  have hpull := condExp_mul_of_stronglyMeasurable_left hcoeff_meas hmul_int ht_int
  rw [← heq_fun] at hpull
  filter_upwards [hpull, ht_ce] with ω h1 h2
  simp only [Pi.mul_apply, coeff] at h1
  rw [h1, h2, empLocalSmooth_inv_eq, sub_mul, hLtilde ω, hLpop ω]
  ring

/-- Purely algebraic identity connecting `xPrev = (τ / (1 + τ)) • xPrev2 + (1 / (1 + τ)) • zPrev`
to the first-order Taylor remainder `f xPrev2 - f xPrev - ⟪g, xPrev2 - xPrev⟫`
(eq. `(eqn:output-convex)`). -/
theorem descent_one_step_algebra {f : E → ℝ} {xPrev2 xPrev zPrev g z : E} {τ : ℝ}
    (hτ : 0 ≤ τ) (hx : xPrev = (τ / (1 + τ)) • xPrev2 + (1 / (1 + τ)) • zPrev) :
    ⟪g, zPrev - z⟫ - τ * (f xPrev - f xPrev2) - ⟪g, xPrev - z⟫ =
      τ * (f xPrev2 - f xPrev - ⟪g, xPrev2 - xPrev⟫) := by
  have h1τ : (1 : ℝ) + τ ≠ 0 := by linarith
  have hdiff : zPrev - xPrev = τ • (xPrev - xPrev2) := by
    have hmul : (1 + τ) • xPrev = τ • xPrev2 + zPrev := by
      rw [hx, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h1τ, mul_div_cancel₀ _ h1τ,
        one_smul]
    rw [add_smul, one_smul] at hmul
    rw [smul_sub]
    calc
      zPrev - xPrev = (τ • xPrev2 + zPrev) - (xPrev + τ • xPrev2) := by abel
      _ = (xPrev + τ • xPrev) - (xPrev + τ • xPrev2) := by rw [hmul]
      _ = τ • xPrev - τ • xPrev2 := by abel
  have hlin : ⟪g, zPrev - z⟫ - ⟪g, xPrev - z⟫ = -τ * ⟪g, xPrev2 - xPrev⟫ := by
    rw [← inner_sub_right, show (zPrev - z) - (xPrev - z) = zPrev - xPrev by abel, hdiff,
      real_inner_smul_right, show xPrev - xPrev2 = -(xPrev2 - xPrev) by abel, inner_neg_right]
    ring
  linarith

/-- **Repaired one-step descent relation** (`\label{lem:descent-one-step-equality}`):
under conditional unbiasedness of the empirical Taylor remainder and convexity of `f`,
the LHS `⟪∇f(x_{k-1}), z_{k-1} - z⟫ - τ_{k-1} (f(x_{k-1}) - f(x_{k-2})) - ⟪∇f(x_{k-1}),
x_{k-1} - z⟫` equals `(τ_{k-1} / 2) ‖ΔG‖² 𝔼[L̄_{k-1}⁻¹ | 𝒢]` almost surely on `{ΔG ≠ 0}`, and
satisfies `LHS ≥ (τ_{k-1} / 2) ‖ΔG‖² 𝔼[L̄_{k-1}⁻¹ | 𝒢]` almost surely everywhere. -/
theorem descent_one_step_equality_and_ge [CompleteSpace E] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {𝒢 : MeasurableSpace Ω}
    {X : Set E} {f : E → ℝ} {gradF : E → E}
    (hf_conv : ConvexOn ℝ X f) (hgradF : ∀ x ∈ X, HasGradientAt f (gradF x) x)
    {xPrev2 xPrev zPrev dg : Ω → E} {tRem : Ω → ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hxPrev2_mem : ∀ ω, xPrev2 ω ∈ X) (hxPrev_mem : ∀ ω, xPrev ω ∈ X)
    (hx_rec : ∀ ω, xPrev ω = (τ / (1 + τ)) • xPrev2 ω + (1 / (1 + τ)) • zPrev ω)
    (hdg_meas : StronglyMeasurable[𝒢] dg)
    (ht_int : Integrable tRem μ)
    (hinv_int : Integrable (fun ω ↦ (empLocalSmooth (dg ω) (tRem ω))⁻¹) μ)
    (ht_ce : μ[tRem | 𝒢] =ᵐ[μ]
      fun ω ↦ f (xPrev2 ω) - f (xPrev ω) - ⟪gradF (xPrev ω), xPrev2 ω - xPrev ω⟫)
    (z : E) :
    (∀ᵐ ω ∂μ,
      (τ / 2) * ‖dg ω‖ ^ 2 * μ[fun ω' ↦ (empLocalSmooth (dg ω') (tRem ω'))⁻¹ | 𝒢] ω ≤
        ⟪gradF (xPrev ω), zPrev ω - z⟫ - τ * (f (xPrev ω) - f (xPrev2 ω)) -
          ⟪gradF (xPrev ω), xPrev ω - z⟫) ∧
    (∀ᵐ ω ∂μ, dg ω ≠ 0 →
      ⟪gradF (xPrev ω), zPrev ω - z⟫ - τ * (f (xPrev ω) - f (xPrev2 ω)) -
        ⟪gradF (xPrev ω), xPrev ω - z⟫ =
      (τ / 2) * ‖dg ω‖ ^ 2 * μ[fun ω' ↦ (empLocalSmooth (dg ω') (tRem ω'))⁻¹ | 𝒢] ω) := by
  let coeff : Ω → ℝ := fun ω ↦ 2 / ‖dg ω‖ ^ 2
  have hcoeff_meas : StronglyMeasurable[𝒢] coeff :=
    stronglyMeasurable_const.div (hdg_meas.norm.pow 2)
  have heq_fun : (fun ω ↦ (empLocalSmooth (dg ω) (tRem ω))⁻¹) = coeff * tRem := by
    ext ω
    simp only [Pi.mul_apply, coeff, empLocalSmooth_inv_eq]
    ring
  have hmul_int : Integrable (coeff * tRem) μ := heq_fun ▸ hinv_int
  have hpull := condExp_mul_of_stronglyMeasurable_left hcoeff_meas hmul_int ht_int
  rw [← heq_fun] at hpull
  refine ⟨?_, ?_⟩
  · filter_upwards [hpull, ht_ce] with ω h1 h2
    simp only [Pi.mul_apply, coeff] at h1
    rw [descent_one_step_algebra hτ (hx_rec ω), h1, h2]
    set popRem : ℝ := f (xPrev2 ω) - f (xPrev ω) - ⟪gradF (xPrev ω), xPrev2 ω - xPrev ω⟫
    have hpop_nn : 0 ≤ popRem := by
      have hconv := convexOn_add_inner_le hf_conv (hxPrev_mem ω) (hxPrev2_mem ω)
        (hgradF (xPrev ω) (hxPrev_mem ω))
      linarith
    by_cases hdg0 : dg ω = 0
    · rw [hdg0, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul]
      exact mul_nonneg hτ hpop_nn
    · have hne : ‖dg ω‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hdg0)
      have heq : τ / 2 * ‖dg ω‖ ^ 2 * (2 / ‖dg ω‖ ^ 2 * popRem) = τ * popRem := by
        field_simp [hne]
      exact heq.le
  · filter_upwards [hpull, ht_ce] with ω h1 h2 hdg0
    simp only [Pi.mul_apply, coeff] at h1
    rw [descent_one_step_algebra hτ (hx_rec ω), h1, h2]
    have hne : ‖dg ω‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hdg0)
    field_simp [hne]

end BiasAndDescent

/-! ### 3. Anchored proximal optimality condition lemma -/

section OptimalityAndOneStep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Optimality condition lemma** (`\label{lem:optimality-condition}`): combining the first-order
optimality inequalities at `zPrev` and `zCurr` with the stepsize condition
`ηCurr ≤ 2 (1 - βPrev) (1 - βCurr) ηPrev`. -/
theorem optimality_condition_lemma {h : E → ℝ}
    {yPrev2 yPrev yCurr zPrev zCurr y₀ gPrev gCurr z : E}
    {βPrev βCurr γPrev γCurr ηPrev ηCurr : ℝ}
    (hβPrev1 : βPrev < 1) (hβCurr0 : 0 < βCurr)
    (hγPrev : 0 ≤ γPrev) (hγCurr : 0 ≤ γCurr)
    (hηPrev : 0 < ηPrev) (hηCurr : 0 < ηCurr)
    (hstep : ηCurr ≤ 2 * (1 - βPrev) * (1 - βCurr) * ηPrev)
    (hyPrev : yPrev = (1 - βPrev) • yPrev2 + βPrev • zPrev)
    (hyCurr : yCurr = (1 - βCurr) • yPrev + βCurr • zCurr)
    (hoptCurr : h zCurr - h z ≤
      ⟪gCurr + ηCurr⁻¹ • (zCurr - yPrev) + (γCurr / ηCurr) • (zCurr - y₀), z - zCurr⟫)
    (hoptPrev : h zPrev - h zCurr ≤
      ⟪gPrev + ηPrev⁻¹ • (zPrev - yPrev2) + (γPrev / ηPrev) • (zPrev - y₀), zCurr - zPrev⟫) :
    ηCurr * ⟪gCurr, zPrev - z⟫ + ηCurr * (h zPrev - h z) +
        (1 + γCurr * (1 - βCurr)) / 2 * ‖zCurr - yPrev‖ ^ 2 ≤
      (1 + γCurr * (1 - βCurr)) / (2 * βCurr) * ‖yPrev - z‖ ^ 2 -
      (1 + γCurr) / (2 * βCurr) * ‖yCurr - z‖ ^ 2 +
      ηCurr * ⟪gCurr - gPrev, zPrev - zCurr⟫ +
      γCurr / 2 * ‖y₀ - z‖ ^ 2 -
      (γCurr / 2 - ηCurr * γPrev / (4 * ηPrev)) * ‖zCurr - y₀‖ ^ 2 := by
  have h1βPrev : 0 < 1 - βPrev := sub_pos.mpr hβPrev1
  -- Express `zPrev - yPrev2 = (1 - βPrev)⁻¹ • (zPrev - yPrev)` from `hyPrev`
  have hzyPrev : zPrev - yPrev2 = (1 - βPrev)⁻¹ • (zPrev - yPrev) := by
    have hdiff : zPrev - yPrev = (1 - βPrev) • (zPrev - yPrev2) := by
      rw [hyPrev]; module
    rw [hdiff, smul_smul, inv_mul_cancel₀ h1βPrev.ne', one_smul]
  -- Scale `hoptCurr` and `hoptPrev` by `ηCurr`
  have h1 : ηCurr * (h zCurr - h z) ≤
      ηCurr * ⟪gCurr, z - zCurr⟫ + ⟪zCurr - yPrev, z - zCurr⟫ +
        γCurr * ⟪zCurr - y₀, z - zCurr⟫ := by
    have hmul := mul_le_mul_of_nonneg_left hoptCurr hηCurr.le
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      mul_add, mul_add] at hmul
    have hc1 : ηCurr * (ηCurr⁻¹ * ⟪zCurr - yPrev, z - zCurr⟫) = ⟪zCurr - yPrev, z - zCurr⟫ := by
      field_simp [hηCurr.ne']
    have hc2 : ηCurr * (γCurr / ηCurr * ⟪zCurr - y₀, z - zCurr⟫) =
        γCurr * ⟪zCurr - y₀, z - zCurr⟫ := by
      field_simp [hηCurr.ne']
    linarith
  have h2 : ηCurr * (h zPrev - h zCurr) ≤
      ηCurr * ⟪gPrev, zCurr - zPrev⟫ +
        (ηCurr / ((1 - βPrev) * ηPrev)) * ⟪zPrev - yPrev, zCurr - zPrev⟫ +
        (ηCurr * γPrev / ηPrev) * ⟪zPrev - y₀, zCurr - zPrev⟫ := by
    have hmul := mul_le_mul_of_nonneg_left hoptPrev hηCurr.le
    rw [hzyPrev, smul_smul, inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, mul_add, mul_add] at hmul
    have hc1 : ηCurr * (ηPrev⁻¹ * (1 - βPrev)⁻¹ * ⟪zPrev - yPrev, zCurr - zPrev⟫) =
        (ηCurr / ((1 - βPrev) * ηPrev)) * ⟪zPrev - yPrev, zCurr - zPrev⟫ := by
      field_simp [h1βPrev.ne', hηPrev.ne']
    have hc2 : ηCurr * (γPrev / ηPrev * ⟪zPrev - y₀, zCurr - zPrev⟫) =
        (ηCurr * γPrev / ηPrev) * ⟪zPrev - y₀, zCurr - zPrev⟫ := by
      field_simp [hηPrev.ne']
    linarith
  -- Combine `h1` and `h2` (eq. `(eqn:inter-1)`)
  have hgrad_split : ⟪gCurr, z - zCurr⟫ + ⟪gPrev, zCurr - zPrev⟫ =
      ⟪gCurr - gPrev, zPrev - zCurr⟫ - ⟪gCurr, zPrev - z⟫ := by
    simp only [inner_sub_left, inner_sub_right]
    ring
  have hgrad_mul : ηCurr * ⟪gCurr, z - zCurr⟫ + ηCurr * ⟪gPrev, zCurr - zPrev⟫ =
      ηCurr * ⟪gCurr - gPrev, zPrev - zCurr⟫ - ηCurr * ⟪gCurr, zPrev - z⟫ := by
    rw [← mul_add, hgrad_split, mul_sub]
  -- Three-point identities (eq. `(eqn:inter-2)`)
  have hid1 : ⟪zCurr - yPrev, z - zCurr⟫ =
      (‖yPrev - z‖ ^ 2 - ‖zCurr - yPrev‖ ^ 2 - ‖zCurr - z‖ ^ 2) / 2 := by
    have := two_mul_inner_sub_eq_norm_sq yPrev zCurr z
    rw [norm_sub_rev yPrev zCurr] at this
    linarith
  have hid2 : ⟪zCurr - y₀, z - zCurr⟫ =
      (‖y₀ - z‖ ^ 2 - ‖zCurr - y₀‖ ^ 2 - ‖zCurr - z‖ ^ 2) / 2 := by
    have := two_mul_inner_sub_eq_norm_sq y₀ zCurr z
    rw [norm_sub_rev y₀ zCurr] at this
    linarith
  have hid3 : ⟪zPrev - yPrev, zCurr - zPrev⟫ =
      (‖zCurr - yPrev‖ ^ 2 - ‖zPrev - yPrev‖ ^ 2 - ‖zCurr - zPrev‖ ^ 2) / 2 := by
    have := two_mul_inner_sub_eq_norm_sq yPrev zPrev zCurr
    rw [norm_sub_rev yPrev zCurr, norm_sub_rev yPrev zPrev, norm_sub_rev zPrev zCurr] at this
    linarith
  have hid4 : ⟪zPrev - y₀, zCurr - zPrev⟫ =
      (‖zCurr - y₀‖ ^ 2 - ‖zPrev - y₀‖ ^ 2 - ‖zCurr - zPrev‖ ^ 2) / 2 := by
    have := two_mul_inner_sub_eq_norm_sq y₀ zPrev zCurr
    rw [norm_sub_rev y₀ zCurr, norm_sub_rev y₀ zPrev, norm_sub_rev zPrev zCurr] at this
    linarith
  -- Triangle / parallelogram bounds (eq. `(eqn:inter-3)`)
  have hpar1 : ‖zCurr - yPrev‖ ^ 2 / 2 ≤ ‖zPrev - yPrev‖ ^ 2 + ‖zCurr - zPrev‖ ^ 2 := by
    have hsum : zCurr - yPrev = (zPrev - yPrev) + (zCurr - zPrev) := by abel
    have hle := norm_add_sq_le_two_mul (zPrev - yPrev) (zCurr - zPrev)
    rw [← hsum] at hle
    linarith
  have hpar2 : ‖zCurr - y₀‖ ^ 2 / 2 ≤ ‖zPrev - y₀‖ ^ 2 + ‖zCurr - zPrev‖ ^ 2 := by
    have hsum : zCurr - y₀ = (zPrev - y₀) + (zCurr - zPrev) := by abel
    have hle := norm_add_sq_le_two_mul (zPrev - y₀) (zCurr - zPrev)
    rw [← hsum] at hle
    linarith
  have hcoeff1_nn : 0 ≤ ηCurr / ((1 - βPrev) * ηPrev) := by positivity
  have hcoeff2_nn : 0 ≤ ηCurr * γPrev / ηPrev := by positivity
  have hterm3 : (ηCurr / ((1 - βPrev) * ηPrev)) * ⟪zPrev - yPrev, zCurr - zPrev⟫ ≤
      (ηCurr / (4 * (1 - βPrev) * ηPrev)) * ‖zCurr - yPrev‖ ^ 2 := by
    rw [hid3]
    have : (‖zCurr - yPrev‖ ^ 2 - ‖zPrev - yPrev‖ ^ 2 - ‖zCurr - zPrev‖ ^ 2) / 2 ≤
        ‖zCurr - yPrev‖ ^ 2 / 4 := by linarith
    calc
      (ηCurr / ((1 - βPrev) * ηPrev)) *
          ((‖zCurr - yPrev‖ ^ 2 - ‖zPrev - yPrev‖ ^ 2 - ‖zCurr - zPrev‖ ^ 2) / 2)
        ≤ (ηCurr / ((1 - βPrev) * ηPrev)) * (‖zCurr - yPrev‖ ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left this hcoeff1_nn
      _ = (ηCurr / (4 * (1 - βPrev) * ηPrev)) * ‖zCurr - yPrev‖ ^ 2 := by
          field_simp [h1βPrev.ne', hηPrev.ne']
  have hterm4 : (ηCurr * γPrev / ηPrev) * ⟪zPrev - y₀, zCurr - zPrev⟫ ≤
      (ηCurr * γPrev / (4 * ηPrev)) * ‖zCurr - y₀‖ ^ 2 := by
    rw [hid4]
    have : (‖zCurr - y₀‖ ^ 2 - ‖zPrev - y₀‖ ^ 2 - ‖zCurr - zPrev‖ ^ 2) / 2 ≤
        ‖zCurr - y₀‖ ^ 2 / 4 := by linarith
    calc
      (ηCurr * γPrev / ηPrev) *
          ((‖zCurr - y₀‖ ^ 2 - ‖zPrev - y₀‖ ^ 2 - ‖zCurr - zPrev‖ ^ 2) / 2)
        ≤ (ηCurr * γPrev / ηPrev) * (‖zCurr - y₀‖ ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left this hcoeff2_nn
      _ = (ηCurr * γPrev / (4 * ηPrev)) * ‖zCurr - y₀‖ ^ 2 := by
          field_simp [hηPrev.ne']
  -- Affine identity for `‖zCurr - z‖²` from `hyCurr`
  have haff : ‖zCurr - z‖ ^ 2 =
      βCurr⁻¹ * ‖yCurr - z‖ ^ 2 + (1 - βCurr⁻¹) * ‖yPrev - z‖ ^ 2 +
        (1 - βCurr) * ‖zCurr - yPrev‖ ^ 2 := by
    have hy_sub : yCurr - z = βCurr • (zCurr - z) + (1 - βCurr) • (yPrev - z) := by
      rw [hyCurr]; module
    have hnorm := norm_affine_comb_sq βCurr (zCurr - z) (yPrev - z)
    rw [← hy_sub, show (zCurr - z) - (yPrev - z) = zCurr - yPrev by abel] at hnorm
    have hne : βCurr ≠ 0 := hβCurr0.ne'
    field_simp [hne] at hnorm ⊢
    linarith
  -- Stepsize condition gives `ηCurr / (4 (1 - βPrev) ηPrev) ≤ (1 - βCurr) / 2`
  have hstep_div : ηCurr / (4 * (1 - βPrev) * ηPrev) ≤ (1 - βCurr) / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hnorm_coeff : (ηCurr / (4 * (1 - βPrev) * ηPrev) - (1 - βCurr) / 2) *
      ‖zCurr - yPrev‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hstep_div) (sq_nonneg _)
  -- Assemble all inequalities
  have hcomb : ηCurr * (h zPrev - h z) + ηCurr * ⟪gCurr, zPrev - z⟫ ≤
      ηCurr * ⟪gCurr - gPrev, zPrev - zCurr⟫ +
      (‖yPrev - z‖ ^ 2 - ‖zCurr - yPrev‖ ^ 2 - ‖zCurr - z‖ ^ 2) / 2 +
      γCurr * ((‖y₀ - z‖ ^ 2 - ‖zCurr - y₀‖ ^ 2 - ‖zCurr - z‖ ^ 2) / 2) +
      (ηCurr / (4 * (1 - βPrev) * ηPrev)) * ‖zCurr - yPrev‖ ^ 2 +
      (ηCurr * γPrev / (4 * ηPrev)) * ‖zCurr - y₀‖ ^ 2 := by
    have hsum12 := add_le_add h1 h2
    rw [← mul_add, show (h zCurr - h z) + (h zPrev - h zCurr) = h zPrev - h z by ring] at hsum12
    rw [hid1, hid2] at hsum12
    linarith [hgrad_mul, hterm3, hterm4]
  rw [haff] at hcomb
  have hne : βCurr ≠ 0 := hβCurr0.ne'
  have hrewrite1 : (1 + γCurr * (1 - βCurr)) / (2 * βCurr) =
      1 / 2 - (1 + γCurr) / 2 * (1 - βCurr⁻¹) := by
    field_simp [hne]; ring
  have hrewrite2 : (1 + γCurr) / (2 * βCurr) = (1 + γCurr) / 2 * βCurr⁻¹ := by
    field_simp [hne]
  rw [hrewrite1, hrewrite2]
  linarith [hnorm_coeff]

/-- **Repaired one-step recursion** (`\label{prop:main-recursion}` with restored factor `1 / 2` on
the smoothness fluctuation term `ηCurr * τPrev * (Ltilde - Lpop) * ‖xPrev - xPrev2‖ ^ 2`). -/
theorem one_step_recursion [CompleteSpace E] {X : Set E} {f h : E → ℝ} {gradF : E → E}
    (hf_conv : ConvexOn ℝ X f) (hh_conv : ConvexOn ℝ X h)
    {xPrev2 xPrev yPrev2 yPrev yCurr zPrev zCurr y₀ : E}
    {gPrev gCurr gBarPrev gBarCurr z : E}
    {tRem Ltilde Lpop : ℝ}
    {βPrev βCurr γPrev γCurr ηPrev ηCurr τPrev ζCurr : ℝ}
    (hβPrev1 : βPrev < 1) (hβCurr0 : 0 < βCurr)
    (hγPrev : 0 ≤ γPrev) (hγCurr : 0 ≤ γCurr)
    (hηPrev : 0 < ηPrev) (hηCurr : 0 < ηCurr)
    (hτPrev : 0 ≤ τPrev) (hζCurr : 0 < ζCurr)
    (hxPrev2_mem : xPrev2 ∈ X) (hxPrev_mem : xPrev ∈ X) (hzPrev_mem : zPrev ∈ X) (hz_mem : z ∈ X)
    (hgradPrev : HasGradientAt f (gradF xPrev) xPrev)
    (hxPrev : xPrev = (τPrev / (1 + τPrev)) • xPrev2 + (1 / (1 + τPrev)) • zPrev)
    (hyPrev : yPrev = (1 - βPrev) • yPrev2 + βPrev • zPrev)
    (hyCurr : yCurr = (1 - βCurr) • yPrev + βCurr • zCurr)
    (hoptCurr : h zCurr - h z ≤
      ⟪gCurr + ηCurr⁻¹ • (zCurr - yPrev) + (γCurr / ηCurr) • (zCurr - y₀), z - zCurr⟫)
    (hoptPrev : h zPrev - h zCurr ≤
      ⟪gPrev + ηPrev⁻¹ • (zPrev - yPrev2) + (γPrev / ηPrev) • (zPrev - y₀), zCurr - zPrev⟫)
    (ht_nn : 0 ≤ tRem)
    (ht_zero : tRem = 0 → gBarCurr - gBarPrev = 0)
    (hLtilde : Ltilde * ‖xPrev - xPrev2‖ ^ 2 = 2 * tRem)
    (hLpop : Lpop * ‖xPrev - xPrev2‖ ^ 2 =
      2 * (f xPrev2 - f xPrev - ⟪gradF xPrev, xPrev2 - xPrev⟫))
    (hstep1 : ηCurr ≤ 2 * (1 - βPrev) * (1 - βCurr) * ηPrev)
    (hstep2 : ηCurr * empLocalSmooth (gBarCurr - gBarPrev) tRem ≤ ζCurr * τPrev / 8)
    (hstep3 : ηCurr * γPrev ≤ 2 * γCurr * ηPrev) :
    ηCurr * ((τPrev + 1) * (compositeObj f h xPrev - compositeObj f h z) -
        τPrev * (compositeObj f h xPrev2 - compositeObj f h z)) ≤
      (1 + γCurr * (1 - βCurr)) / (2 * βCurr) * ‖yPrev - z‖ ^ 2 -
      (1 + γCurr) / (2 * βCurr) * ‖yCurr - z‖ ^ 2 +
      γCurr / 2 * ‖y₀ - z‖ ^ 2 -
      ηCurr * ⟪gCurr - gradF xPrev, zPrev - z⟫ +
      ζCurr * (1 - βPrev) ^ 2 / 4 * ‖zPrev - yPrev2‖ ^ 2 -
      (1 / 2 - ζCurr / 4 + γCurr * (1 - βCurr) / 2) * ‖zCurr - yPrev‖ ^ 2 +
      16 * ηCurr ^ 2 / ζCurr *
        gradNoiseSq (gCurr - gradF xPrev) (gPrev - gradF xPrev2)
          (gBarCurr - gradF xPrev) (gBarPrev - gradF xPrev2) +
      (1 / 2) * ηCurr * τPrev * (Ltilde - Lpop) * ‖xPrev - xPrev2‖ ^ 2 := by
  have hopt := optimality_condition_lemma hβPrev1 hβCurr0 hγPrev hγCurr hηPrev
    hηCurr hstep1 hyPrev hyCurr hoptCurr hoptPrev
  -- Drop the nonpositive anchor-residual term using `hstep3`
  have hanchor : 0 ≤ γCurr / 2 - ηCurr * γPrev / (4 * ηPrev) := by
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hanchor_term : 0 ≤ (γCurr / 2 - ηCurr * γPrev / (4 * ηPrev)) * ‖zCurr - y₀‖ ^ 2 :=
    mul_nonneg hanchor (sq_nonneg _)
  -- Split `gCurr - gPrev` into Terms I, II, III
  set d₁ : E := gCurr - gradF xPrev
  set d₂ : E := gPrev - gradF xPrev2
  set d₃ : E := gBarCurr - gradF xPrev
  set d₄ : E := gBarPrev - gradF xPrev2
  set dg : E := gBarCurr - gBarPrev
  have hsplit_g : gCurr - gPrev = (d₁ - d₃) - (d₂ - d₄) + dg := by
    dsimp only [d₁, d₂, d₃, d₄, dg]; abel
  have hinner_split : ηCurr * ⟪gCurr - gPrev, zPrev - zCurr⟫ =
      ⟪ηCurr • (d₁ - d₃), zPrev - zCurr⟫ +
      ⟪ηCurr • (d₄ - d₂), zPrev - zCurr⟫ +
      ⟪ηCurr • dg, zPrev - zCurr⟫ := by
    rw [hsplit_g, inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, show d₄ - d₂ = -(d₂ - d₄) by abel, inner_neg_left]
    ring
  -- Term I
  have hT1 : ⟪ηCurr • (d₁ - d₃), zPrev - zCurr⟫ ≤
      16 * ηCurr ^ 2 / ζCurr * (‖d₁‖ ^ 2 + ‖d₃‖ ^ 2) + ζCurr / 32 * ‖zCurr - zPrev‖ ^ 2 := by
    have hy := inner_le_weighted_sq (ηCurr • (d₁ - d₃)) (zPrev - zCurr)
      (c := ζCurr / 32) (by positivity)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hηCurr, mul_pow, norm_sub_rev zPrev zCurr] at hy
    have hns := norm_sub_sq_le_two_mul d₁ d₃
    have hc : 1 / (4 * (ζCurr / 32)) * (ηCurr ^ 2 * ‖d₁ - d₃‖ ^ 2) ≤
        16 * ηCurr ^ 2 / ζCurr * (‖d₁‖ ^ 2 + ‖d₃‖ ^ 2) := by
      have heq : 1 / (4 * (ζCurr / 32)) * (ηCurr ^ 2 * ‖d₁ - d₃‖ ^ 2) =
          8 * ηCurr ^ 2 / ζCurr * ‖d₁ - d₃‖ ^ 2 := by field_simp [hζCurr.ne']; ring
      rw [heq]
      have hfac_nn : 0 ≤ 8 * ηCurr ^ 2 / ζCurr := by positivity
      calc
        8 * ηCurr ^ 2 / ζCurr * ‖d₁ - d₃‖ ^ 2
          ≤ 8 * ηCurr ^ 2 / ζCurr * (2 * ‖d₁‖ ^ 2 + 2 * ‖d₃‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hns hfac_nn
        _ = 16 * ηCurr ^ 2 / ζCurr * (‖d₁‖ ^ 2 + ‖d₃‖ ^ 2) := by ring
    linarith
  -- Term II
  have hT2 : ⟪ηCurr • (d₄ - d₂), zPrev - zCurr⟫ ≤
      16 * ηCurr ^ 2 / ζCurr * (‖d₂‖ ^ 2 + ‖d₄‖ ^ 2) + ζCurr / 32 * ‖zCurr - zPrev‖ ^ 2 := by
    have hy := inner_le_weighted_sq (ηCurr • (d₄ - d₂)) (zPrev - zCurr)
      (c := ζCurr / 32) (by positivity)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hηCurr, mul_pow, norm_sub_rev zPrev zCurr] at hy
    have hns := norm_sub_sq_le_two_mul d₄ d₂
    have hc : 1 / (4 * (ζCurr / 32)) * (ηCurr ^ 2 * ‖d₄ - d₂‖ ^ 2) ≤
        16 * ηCurr ^ 2 / ζCurr * (‖d₂‖ ^ 2 + ‖d₄‖ ^ 2) := by
      have heq : 1 / (4 * (ζCurr / 32)) * (ηCurr ^ 2 * ‖d₄ - d₂‖ ^ 2) =
          8 * ηCurr ^ 2 / ζCurr * ‖d₄ - d₂‖ ^ 2 := by field_simp [hζCurr.ne']; ring
      rw [heq]
      have hfac_nn : 0 ≤ 8 * ηCurr ^ 2 / ζCurr := by positivity
      calc
        8 * ηCurr ^ 2 / ζCurr * ‖d₄ - d₂‖ ^ 2
          ≤ 8 * ηCurr ^ 2 / ζCurr * (2 * ‖d₄‖ ^ 2 + 2 * ‖d₂‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hns hfac_nn
        _ = 16 * ηCurr ^ 2 / ζCurr * (‖d₂‖ ^ 2 + ‖d₄‖ ^ 2) := by ring
    linarith
  -- Term III: bounded by `ηCurr * τPrev * tRem + ζCurr / 16 * ‖zCurr - zPrev‖ ^ 2`
  have hT3 : ⟪ηCurr • dg, zPrev - zCurr⟫ ≤
      ηCurr * τPrev * tRem + ζCurr / 16 * ‖zCurr - zPrev‖ ^ 2 := by
    have hy := inner_le_weighted_sq (ηCurr • dg) (zPrev - zCurr)
      (c := ζCurr / 16) (by positivity)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hηCurr, mul_pow, norm_sub_rev zPrev zCurr] at hy
    have hc : 1 / (4 * (ζCurr / 16)) * (ηCurr ^ 2 * ‖dg‖ ^ 2) ≤ ηCurr * τPrev * tRem := by
      have heq : 1 / (4 * (ζCurr / 16)) * (ηCurr ^ 2 * ‖dg‖ ^ 2) =
          4 * ηCurr ^ 2 * ‖dg‖ ^ 2 / ζCurr := by field_simp [hζCurr.ne']; ring
      rw [heq]
      rcases ht_nn.eq_or_lt with ht0 | ht_pos
      · have hdg0 : dg = 0 := ht_zero ht0.symm
        rw [hdg0, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_div, ← ht0, mul_zero]
      · rw [empLocalSmooth_def] at hstep2
        have hstep2' : ηCurr * ‖dg‖ ^ 2 / (2 * tRem) ≤ ζCurr * τPrev / 8 := by
          rwa [mul_div_assoc]
        have hmul : ηCurr * ‖dg‖ ^ 2 ≤ ζCurr * τPrev / 8 * (2 * tRem) :=
          (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * tRem)).mp hstep2'
        have hmul2 : 4 * ηCurr ^ 2 * ‖dg‖ ^ 2 ≤ ηCurr * τPrev * tRem * ζCurr := by
          nlinarith [mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 4 * ηCurr)]
        exact (div_le_iff₀ hζCurr).mpr hmul2
    linarith
  -- Bound `‖zCurr - zPrev‖²` in terms of `‖zCurr - yPrev‖²` and `‖zPrev - yPrev2‖²`
  have hzz : ‖zCurr - zPrev‖ ^ 2 ≤
      2 * (1 - βPrev) ^ 2 * ‖zPrev - yPrev2‖ ^ 2 + 2 * ‖zCurr - yPrev‖ ^ 2 := by
    have hvec : zCurr - zPrev = (zCurr - yPrev) - (1 - βPrev) • (zPrev - yPrev2) := by
      rw [hyPrev]; module
    rw [hvec]
    have hle := norm_sub_sq_le_two_mul (zCurr - yPrev) ((1 - βPrev) • (zPrev - yPrev2))
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hle
    linarith
  -- Convexity of `f` and `h`, plus `descent_one_step_algebra`
  have hf_le : f xPrev - f z ≤ ⟪gradF xPrev, xPrev - z⟫ := by
    have := convexOn_add_inner_le hf_conv hxPrev_mem hz_mem hgradPrev
    rw [show z - xPrev = -(xPrev - z) by abel, inner_neg_right] at this
    linarith
  have hh_le : (τPrev + 1) * (h xPrev - h z) - τPrev * (h xPrev2 - h z) ≤ h zPrev - h z := by
    have h1τ : 0 < 1 + τPrev := by linarith
    have hc := hh_conv.2 hxPrev2_mem hzPrev_mem
      (div_nonneg hτPrev h1τ.le) (div_nonneg zero_le_one h1τ.le)
      (by field_simp [h1τ.ne']; ring)
    rw [← hxPrev] at hc
    simp only [smul_eq_mul] at hc
    have hmul := mul_le_mul_of_nonneg_left hc h1τ.le
    rw [mul_add, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ h1τ.ne', mul_div_cancel₀ _ h1τ.ne']
      at hmul
    linarith
  have hdesc := descent_one_step_algebra (f := f) (g := gradF xPrev) (z := z) hτPrev hxPrev
  -- Connect `tRem - popRem` to `(1 / 2) * (Ltilde - Lpop) * ‖xPrev - xPrev2‖ ^ 2`
  have hrem_diff : tRem - (f xPrev2 - f xPrev - ⟪gradF xPrev, xPrev2 - xPrev⟫) =
      (1 / 2) * (Ltilde - Lpop) * ‖xPrev - xPrev2‖ ^ 2 := by
    linarith [hLtilde, hLpop]
  -- Split `ηCurr * ⟪gCurr, zPrev - z⟫`
  have hgCurr_mul : ηCurr * ⟪gCurr, zPrev - z⟫ =
      ηCurr * ⟪gradF xPrev, zPrev - z⟫ + ηCurr * ⟪d₁, zPrev - z⟫ := by
    have hgCurr_split : ⟪gCurr, zPrev - z⟫ = ⟪gradF xPrev, zPrev - z⟫ + ⟪d₁, zPrev - z⟫ := by
      dsimp only [d₁]
      rw [inner_sub_left]
      ring
    rw [hgCurr_split, mul_add]
  -- Final linear combination
  have hcomp_lhs : (τPrev + 1) * (compositeObj f h xPrev - compositeObj f h z) -
      τPrev * (compositeObj f h xPrev2 - compositeObj f h z) ≤
      ⟪gradF xPrev, zPrev - z⟫ - τPrev * (f xPrev2 - f xPrev - ⟪gradF xPrev, xPrev2 - xPrev⟫) +
        (h zPrev - h z) := by
    simp only [compositeObj_def]
    linarith [hf_le, hh_le, hdesc]
  have hcomp_scaled := mul_le_mul_of_nonneg_left hcomp_lhs hηCurr.le
  rw [mul_add, mul_sub] at hcomp_scaled
  have hzz_scaled := mul_le_mul_of_nonneg_left hzz (by positivity : 0 ≤ ζCurr / 8)
  simp only [gradNoiseSq_def]
  have hrhs_t : ηCurr * τPrev * tRem -
      ηCurr * (τPrev * (f xPrev2 - f xPrev - ⟪gradF xPrev, xPrev2 - xPrev⟫)) =
      (1 / 2) * ηCurr * τPrev * (Ltilde - Lpop) * ‖xPrev - xPrev2‖ ^ 2 := by
    have := congrArg (fun r ↦ ηCurr * τPrev * r) hrem_diff
    linarith
  linarith [hopt, hanchor_term, hinner_split, hT1, hT2, hT3, hzz_scaled, hgCurr_mul,
    hcomp_scaled, hrhs_t]

/-- Initial anchored proximal step bound (eq. `(prop-1-intermediate-3)`): for `y₀ = x₀` and
`s₀ ∈ ∂(h + ι_X)(x₀)`,
`‖z₁ - x₀‖² / (4 a₀ (1 + γ₁)) ≤ η₁² ‖g₁ + s₀‖² / (a₀ (1 + γ₁)³) +
η₁ (⟪g₁, xStar - x₀⟫ + h xStar - h x₀) / (a₀ (1 + γ₁)²) + ‖x₀ - xStar‖² / (2 a₀ (1 + γ₁))`. -/
theorem initial_prox_step_bound {X : Set E} {h : E → ℝ} {x₀ z₁ g₁ s₀ xStar : E}
    {η₁ γ₁ a₀ : ℝ} (hη₁ : 0 < η₁) (hγ₁ : 0 ≤ γ₁) (ha₀ : 0 < a₀)
    (hx₀ : x₀ ∈ X) (hz₁ : z₁ ∈ X)
    (hs₀ : s₀ ∈ TauCeti.subdifferential (innerₗ E) (hExt X h) x₀)
    (hopt₁ : h z₁ - h xStar ≤
      ⟪g₁ + η₁⁻¹ • (z₁ - x₀) + (γ₁ / η₁) • (z₁ - x₀), xStar - z₁⟫) :
    ‖z₁ - x₀‖ ^ 2 / (4 * a₀ * (1 + γ₁)) ≤
      η₁ ^ 2 * ‖g₁ + s₀‖ ^ 2 / (a₀ * (1 + γ₁) ^ 3) +
      η₁ * (⟪g₁, xStar - x₀⟫ + h xStar - h x₀) / (a₀ * (1 + γ₁) ^ 2) +
      ‖x₀ - xStar‖ ^ 2 / (2 * a₀ * (1 + γ₁)) := by
  have h1γ : 0 < 1 + γ₁ := by linarith
  have hsub := subgradient_hExt_le hs₀ hx₀ hz₁
  -- Scale `hopt₁` by `2 * η₁ / (1 + γ₁)`
  have hopt_scaled : 2 * η₁ / (1 + γ₁) * (h z₁ - h xStar) ≤
      2 * η₁ / (1 + γ₁) * ⟪g₁, xStar - z₁⟫ + 2 * ⟪z₁ - x₀, xStar - z₁⟫ := by
    have hmul := mul_le_mul_of_nonneg_left hopt₁ (by positivity : 0 ≤ 2 * η₁ / (1 + γ₁))
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hmul
    have hc : 2 * η₁ / (1 + γ₁) *
        (⟪g₁, xStar - z₁⟫ + η₁⁻¹ * ⟪z₁ - x₀, xStar - z₁⟫ + γ₁ / η₁ * ⟪z₁ - x₀, xStar - z₁⟫) =
        2 * η₁ / (1 + γ₁) * ⟪g₁, xStar - z₁⟫ + 2 * ⟪z₁ - x₀, xStar - z₁⟫ := by
      field_simp [hη₁.ne', h1γ.ne']; ring
    linarith
  have hid := two_mul_inner_sub_eq_norm_sq x₀ z₁ xStar
  rw [norm_sub_rev x₀ z₁] at hid
  -- Split `⟪g₁, xStar - z₁⟫ + h xStar - h z₁` at `x₀`
  have hsplit : ⟪g₁, xStar - z₁⟫ + h xStar - h z₁ ≤
      ⟪g₁ + s₀, x₀ - z₁⟫ + (⟪g₁, xStar - x₀⟫ + h xStar - h x₀) := by
    have hg : ⟪g₁, xStar - z₁⟫ = ⟪g₁, x₀ - z₁⟫ + ⟪g₁, xStar - x₀⟫ := by
      rw [← inner_add_right, show (x₀ - z₁) + (xStar - x₀) = xStar - z₁ by abel]
    have hs : h x₀ - h z₁ ≤ ⟪s₀, x₀ - z₁⟫ := by
      rw [show x₀ - z₁ = -(z₁ - x₀) by abel, inner_neg_right]
      linarith
    rw [inner_add_left]
    linarith
  have hy := inner_le_weighted_sq (g₁ + s₀) (x₀ - z₁)
    (c := (1 + γ₁) / (4 * η₁)) (by positivity)
  rw [norm_sub_rev x₀ z₁] at hy
  have hy_simp : 1 / (4 * ((1 + γ₁) / (4 * η₁))) = η₁ / (1 + γ₁) := by
    field_simp [hη₁.ne', h1γ.ne']
  rw [hy_simp] at hy
  have hcore : ‖z₁ - x₀‖ ^ 2 / 2 ≤
      2 * η₁ ^ 2 / (1 + γ₁) ^ 2 * ‖g₁ + s₀‖ ^ 2 +
      2 * η₁ / (1 + γ₁) * (⟪g₁, xStar - x₀⟫ + h xStar - h x₀) +
      ‖x₀ - xStar‖ ^ 2 := by
    have hmul_split := mul_le_mul_of_nonneg_left (hsplit.trans (add_le_add hy le_rfl))
      (by positivity : 0 ≤ 2 * η₁ / (1 + γ₁))
    have hc1 : 2 * η₁ / (1 + γ₁) * (η₁ / (1 + γ₁) * ‖g₁ + s₀‖ ^ 2) =
        2 * η₁ ^ 2 / (1 + γ₁) ^ 2 * ‖g₁ + s₀‖ ^ 2 := by
      field_simp [h1γ.ne']
    have hc2 : 2 * η₁ / (1 + γ₁) * ((1 + γ₁) / (4 * η₁) * ‖z₁ - x₀‖ ^ 2) =
        ‖z₁ - x₀‖ ^ 2 / 2 := by
      field_simp [hη₁.ne', h1γ.ne']; ring
    have hnn : 0 ≤ ‖z₁ - xStar‖ ^ 2 := sq_nonneg _
    linarith [hopt_scaled, hid, hmul_split, hc1, hc2, hnn]
  have hdiv := div_le_div_of_nonneg_right hcore (by positivity : 0 ≤ 2 * a₀ * (1 + γ₁))
  calc
    ‖z₁ - x₀‖ ^ 2 / (4 * a₀ * (1 + γ₁))
      = ‖z₁ - x₀‖ ^ 2 / 2 / (2 * a₀ * (1 + γ₁)) := by field_simp [ha₀.ne', h1γ.ne']; ring
    _ ≤ (2 * η₁ ^ 2 / (1 + γ₁) ^ 2 * ‖g₁ + s₀‖ ^ 2 +
          2 * η₁ / (1 + γ₁) * (⟪g₁, xStar - x₀⟫ + h xStar - h x₀) + ‖x₀ - xStar‖ ^ 2) /
          (2 * a₀ * (1 + γ₁)) := hdiv
    _ = η₁ ^ 2 * ‖g₁ + s₀‖ ^ 2 / (a₀ * (1 + γ₁) ^ 3) +
        η₁ * (⟪g₁, xStar - x₀⟫ + h xStar - h x₀) / (a₀ * (1 + γ₁) ^ 2) +
        ‖x₀ - xStar‖ ^ 2 / (2 * a₀ * (1 + γ₁)) := by field_simp [ha₀.ne', h1γ.ne']

end OptimalityAndOneStep

end Papers.arxiv_2604_06525
