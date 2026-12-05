module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jyotishka Ray Choudhury, Kabir Aladin
   Verchand, Richard J. Samworth, Ashwin Pananjady, "Assumption-lean logistic regression with
   missing covariates", arXiv:2610.07292 (v1), https://arxiv.org/abs/2610.07292. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2610_07292.Defs

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Population and Stochastic Monotone Operator Theory

Analytical properties of the population operator $\Psi(\theta)$, the population exponential
surrogate $\Phi(\theta)$, and the MCAR unbiased stochastic operator
$\widehat{\Psi}(\theta; Y, M, Z)$ (`arXiv:2610.07292v1`, Sections 2.1, 3.1, and Appendices
A.1–A.2):

- Conditional Bernoulli expectations over `logisticKernel` and hyperbolic fiber representations of
  `popOp` and `popExpLoss`, coordinate multiplicative expansion, and
  conditional unbiasedness of the generic single-coordinate MCAR estimator.
- Differentiability under the expectation:
  $\nabla \Phi(\theta) = \Psi(\theta)$ (`hasGradientAt_popExpLoss`) and convexity of $\Phi$.
- Root property $\Psi(\theta^\star) = 0$, $\alpha_R$-strong monotonicity of $\Psi$ over
  $\Theta_R$, and unique characterization of $\theta^\star$ as the solution of the
  population variational inequality.
- Joint measurability, distribution-free unbiasedness $\mathbb{E}[\widehat{\Psi}(\theta)] =
  \Psi(\theta)$, and second-moment bound $\mathbb{E}[\|\widehat{\Psi}(\theta)\|^2] \le e^R
  V_{\boldsymbol{q}, R}$.

## Main declarations

- `Papers.arxiv_2610_07292.popOp_eq_integral_sinh_div_cosh`,
  `Papers.arxiv_2610_07292.popExpLoss_eq_two_mul_integral_cosh_div_cosh`,
  `Papers.arxiv_2610_07292.integral_bernoulli_mcar_unbiased`
- `Papers.arxiv_2610_07292.hasGradientAt_popExpLoss`,
  `Papers.arxiv_2610_07292.convexOn_univ_popExpLoss`
- `Papers.arxiv_2610_07292.popOp_self_eq_zero`,
  `Papers.arxiv_2610_07292.isStronglyMonotoneOperatorOn_popOp`,
  `Papers.arxiv_2610_07292.isVariationalInequalitySol_popOp_iff`
- `Papers.arxiv_2610_07292.measurable_coordFactorHat`,
  `Papers.arxiv_2610_07292.measurable_stochOp`,
  `Papers.arxiv_2610_07292.integral_stochOp_observedLaw`,
  `Papers.arxiv_2610_07292.integral_norm_stochOp_sq_le`

## Source correspondence

- `main.tex` (`arXiv:2610.07292v1`), Sections 2.1, 3.1, App. A.1–A.2:
  - , : `popOp_apply_eq_integral_prod`,
    `integral_bernoulli_mcar_unbiased`.
  - : `hasGradientAt_popExpLoss`, `convexOn_univ_popExpLoss`,
    `convexOn_closedBall_popExpLoss`.
  - , : `popOp_self_eq_zero`,
    `isStronglyMonotoneOperatorOn_popOp`, `isVariationalInequalitySol_popOp_iff`.
  - : `integral_stochOp_observedLaw`,
    `integral_norm_stochOp_sq_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_07292

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

/-! ### Conditional expectations and hyperbolic fiber representations -/

@[fun_prop] private lemma measurable_respSign : Measurable respSign :=
  Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
    measurable_const measurable_const

private noncomputable def euclidProjCLM (d : ℕ) (j : Fin d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).comp
    (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap

private lemma completeLaw_map_fst {d : ℕ}
    (P_X : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P_X]
    (θStar : EuclideanSpace ℝ (Fin d)) :
    (completeLaw P_X θStar).map Prod.fst = P_X := by
  rw [← Measure.fst, completeLaw_def, Measure.fst_compProd]

private lemma completeLaw_norm_fst_le_one {d : ℕ}
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P_X]
    (hnorm : ∀ᵐ x ∂P_X, ‖x‖ ≤ 1) (θStar : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ p ∂(completeLaw P_X θStar), ‖p.1‖ ≤ 1 := by
  have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1} :=
    measurableSet_le continuous_norm.measurable measurable_const
  have hmem : ∀ᵐ x ∂((completeLaw P_X θStar).map Prod.fst), ‖x‖ ≤ 1 := by
    rwa [completeLaw_map_fst]
  exact (ae_map_iff measurable_fst.aemeasurable hmeas).mp hmem

private lemma exp_neg_half_respSign_inner_le {d : ℕ} {x w : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x‖ ≤ 1) {B : ℝ} (hw : ‖w‖ ≤ B) (y : Bool) :
    Real.exp (-(1 / 2 : ℝ) * respSign y * ⟪x, w⟫_ℝ) ≤ Real.exp (B / 2) := by
  rw [Real.exp_le_exp]
  have hinner : |⟪x, w⟫_ℝ| ≤ B := by
    calc |⟪x, w⟫_ℝ| ≤ ‖x‖ * ‖w‖ := abs_real_inner_le_norm x w
      _ ≤ 1 * B := mul_le_mul hx hw (norm_nonneg w) zero_le_one
      _ = B := one_mul B
  have habs : |-(1 / 2 : ℝ) * respSign y * ⟪x, w⟫_ℝ| ≤ B / 2 := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_respSign,
      mul_one]
    linarith
  exact (le_abs_self _).trans habs

private lemma integrable_completeLaw_exp {d : ℕ}
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P_X]
    (hnorm : ∀ᵐ x ∂P_X, ‖x‖ ≤ 1) (θStar θ : EuclideanSpace ℝ (Fin d)) :
    Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × Bool ↦
        Real.exp (-(1 / 2 : ℝ) * respSign p.2 * ⟪p.1, θ⟫_ℝ))
      (completeLaw P_X θStar) := by
  have hmeas : Measurable fun p : EuclideanSpace ℝ (Fin d) × Bool ↦
      Real.exp (-(1 / 2 : ℝ) * respSign p.2 * ⟪p.1, θ⟫_ℝ) :=
    Real.continuous_exp.measurable.comp (((measurable_const.mul
      (measurable_respSign.comp measurable_snd)).mul
      (continuous_fst.inner continuous_const).measurable))
  refine Integrable.of_bound hmeas.aestronglyMeasurable (Real.exp (‖θ‖ / 2)) ?_
  filter_upwards [completeLaw_norm_fst_le_one hnorm θStar] with p hp
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact exp_neg_half_respSign_inner_le hp le_rfl p.2

private lemma integrable_completeLaw_popOp {d : ℕ}
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P_X]
    (hnorm : ∀ᵐ x ∂P_X, ‖x‖ ≤ 1) (θStar θ : EuclideanSpace ℝ (Fin d)) :
    Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × Bool ↦
        (-respSign p.2 * Real.exp (-(1 / 2 : ℝ) * respSign p.2 * ⟪p.1, θ⟫_ℝ)) • p.1)
      (completeLaw P_X θStar) := by
  have hmeas_sc : Measurable fun p : EuclideanSpace ℝ (Fin d) × Bool ↦
      -respSign p.2 * Real.exp (-(1 / 2 : ℝ) * respSign p.2 * ⟪p.1, θ⟫_ℝ) :=
    (measurable_respSign.comp measurable_snd).neg.mul
      (Real.continuous_exp.measurable.comp (((measurable_const.mul
        (measurable_respSign.comp measurable_snd)).mul
        (continuous_fst.inner continuous_const).measurable)))
  refine Integrable.of_bound (hmeas_sc.smul measurable_fst).aestronglyMeasurable
    (Real.exp (‖θ‖ / 2)) ?_
  filter_upwards [completeLaw_norm_fst_le_one hnorm θStar] with p hp
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_respSign, one_mul,
    abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-(1 / 2 : ℝ) * respSign p.2 * ⟪p.1, θ⟫_ℝ) * ‖p.1‖
      ≤ Real.exp (‖θ‖ / 2) * 1 :=
        mul_le_mul (exp_neg_half_respSign_inner_le hp le_rfl p.2) hp
          (norm_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (‖θ‖ / 2) := mul_one _

private lemma sigmoid_eq_exp_div_two_mul_cosh (t : ℝ) :
    Real.sigmoid t = Real.exp (t / 2) / (2 * Real.cosh (t / 2)) := by
  rw [Real.sigmoid_def, one_div (1 + Real.exp (-t)) |>.symm, Real.cosh_eq]
  have hpos1 : 0 < 1 + Real.exp (-t) := by linarith [Real.exp_pos (-t)]
  have hpos2 : 0 < Real.exp (t / 2) + Real.exp (-(t / 2)) := by
    linarith [Real.exp_pos (t / 2), Real.exp_pos (-(t / 2))]
  have hmul : Real.exp (t / 2) * (1 + Real.exp (-t)) =
      Real.exp (t / 2) + Real.exp (-(t / 2)) := by
    rw [mul_add, mul_one, ← Real.exp_add, show t / 2 + -t = -(t / 2) by ring]
  rw [show 2 * ((Real.exp (t / 2) + Real.exp (-(t / 2))) / 2) =
      Real.exp (t / 2) + Real.exp (-(t / 2)) by ring]
  rw [div_eq_div_iff hpos1.ne' hpos2.ne', one_mul, hmul.symm, mul_comm]

/-- Conditional expectation of $\exp(-\frac{1}{2} Y \langle x, \theta \rangle)$ under the logistic
channel `logisticKernel θStar x` equals
$\frac{\cosh(\frac{1}{2}\langle x, \theta - \theta^\star \rangle)}{\cosh(\frac{1}{2}\langle x,
\theta^\star \rangle)}$. -/
lemma integral_logisticKernel_exp {d : ℕ} (θStar θ x : EuclideanSpace ℝ (Fin d)) :
    (∫ y, Real.exp (-(1 / 2 : ℝ) * respSign y * ⟪x, θ⟫_ℝ) ∂(logisticKernel θStar x)) =
      Real.cosh ((1 / 2 : ℝ) * ⟪x, θ - θStar⟫_ℝ) /
        Real.cosh ((1 / 2 : ℝ) * ⟪x, θStar⟫_ℝ) := by
  rw [logisticKernel_apply, integral_bernoulliMeasure]
  simp only [smul_eq_mul, respSign_true, respSign_false, mul_one, mul_neg, neg_neg]
  have h1ml : 1 - Real.sigmoid ⟪x, θStar⟫_ℝ = Real.sigmoid (-⟪x, θStar⟫_ℝ) :=
    (Real.sigmoid_neg _).symm
  change Real.sigmoid ⟪x, θStar⟫_ℝ * Real.exp (-(1 / 2 : ℝ) * ⟪x, θ⟫_ℝ) +
      (1 - Real.sigmoid ⟪x, θStar⟫_ℝ) * Real.exp ((1 / 2 : ℝ) * ⟪x, θ⟫_ℝ) = _
  rw [h1ml, sigmoid_eq_exp_div_two_mul_cosh, sigmoid_eq_exp_div_two_mul_cosh]
  have hcosh_neg : Real.cosh (-⟪x, θStar⟫_ℝ / 2) = Real.cosh ((1 / 2 : ℝ) * ⟪x, θStar⟫_ℝ) := by
    rw [show -⟪x, θStar⟫_ℝ / 2 = -((1 / 2 : ℝ) * ⟪x, θStar⟫_ℝ) by ring, Real.cosh_neg]
  have hcosh_eq : Real.cosh (⟪x, θStar⟫_ℝ / 2) = Real.cosh ((1 / 2 : ℝ) * ⟪x, θStar⟫_ℝ) := by
    congr 1; ring
  rw [hcosh_neg, hcosh_eq]
  have hpos : (2 * Real.cosh ((1 / 2 : ℝ) * ⟪x, θStar⟫_ℝ)) ≠ 0 :=
    ne_of_gt (mul_pos zero_lt_two (Real.cosh_pos _))
  have hpos' : Real.cosh ((1 / 2 : ℝ) * ⟪x, θStar⟫_ℝ) ≠ 0 := (Real.cosh_pos _).ne'
  have h1 : Real.exp (⟪x, θStar⟫_ℝ / 2) / (2 * Real.cosh ((1 / 2 : ℝ) * ⟪x, θStar⟫_ℝ)) *
      Real.exp (-(1 / 2 : ℝ) * ⟪x, θ⟫_ℝ) =
      Real.exp (⟪x, θStar⟫_ℝ / 2 + -(1 / 2 : ℝ) * ⟪x, θ⟫_ℝ) /
        (2 * Real.cosh ((1 / 2 : ℝ) * ⟪x, θStar⟫_ℝ)) := by
    rw [Real.exp_add]; ring
  have h2 : Real.exp (-⟪x, θStar⟫_ℝ / 2) / (2 * Real.cosh ((1 / 2 : ℝ) * ⟪x, θStar⟫_ℝ)) *
      Real.exp ((1 / 2 : ℝ) * ⟪x, θ⟫_ℝ) =
      Real.exp (-⟪x, θStar⟫_ℝ / 2 + (1 / 2 : ℝ) * ⟪x, θ⟫_ℝ) /
        (2 * Real.cosh ((1 / 2 : ℝ) * ⟪x, θStar⟫_ℝ)) := by
    rw [Real.exp_add]; ring
  rw [h1, h2, Real.cosh_eq ((1 / 2 : ℝ) * ⟪x, θ - θStar⟫_ℝ), inner_sub_right]
  have he1 : ⟪x, θStar⟫_ℝ / 2 + -(1 / 2 : ℝ) * ⟪x, θ⟫_ℝ =
      -((1 / 2 : ℝ) * (⟪x, θ⟫_ℝ - ⟪x, θStar⟫_ℝ)) := by ring
  have he2 : -⟪x, θStar⟫_ℝ / 2 + (1 / 2 : ℝ) * ⟪x, θ⟫_ℝ =
      (1 / 2 : ℝ) * (⟪x, θ⟫_ℝ - ⟪x, θStar⟫_ℝ) := by ring
  rw [he1, he2]
  field_simp [hpos, hpos']
  ring

/-- Conditional expectation of $-Y \exp(-\frac{1}{2} Y \langle x, \theta \rangle)$ under the
logistic channel `logisticKernel θStar x` equals
$\frac{\sinh(\frac{1}{2}\langle x, \theta - \theta^\star \rangle)}{\cosh(\frac{1}{2}\langle x,
\theta^\star \rangle)}$. -/
lemma integral_logisticKernel_neg_respSign_mul_exp {d : ℕ}
    (θStar θ x : EuclideanSpace ℝ (Fin d)) :
    (∫ y, -respSign y * Real.exp (-(1 / 2 : ℝ) * respSign y * ⟪x, θ⟫_ℝ)
      ∂(logisticKernel θStar x)) =
      Real.sinh ((1 / 2 : ℝ) * ⟪x, θ - θStar⟫_ℝ) /
        Real.cosh ((1 / 2 : ℝ) * ⟪x, θStar⟫_ℝ) := by
  rw [logisticKernel_apply, integral_bernoulliMeasure]
  simp only [smul_eq_mul, respSign_true, respSign_false, mul_one, mul_neg, neg_neg, one_mul]
  have h1ml : 1 - Real.sigmoid ⟪x, θStar⟫_ℝ = Real.sigmoid (-⟪x, θStar⟫_ℝ) :=
    (Real.sigmoid_neg _).symm
  change Real.sigmoid ⟪x, θStar⟫_ℝ * (-1 * Real.exp (-(1 / 2 : ℝ) * ⟪x, θ⟫_ℝ)) +
      (1 - Real.sigmoid ⟪x, θStar⟫_ℝ) * Real.exp ((1 / 2 : ℝ) * ⟪x, θ⟫_ℝ) = _
  rw [h1ml, sigmoid_eq_exp_div_two_mul_cosh, sigmoid_eq_exp_div_two_mul_cosh]
  have hcosh_neg : Real.cosh (-⟪x, θStar⟫_ℝ / 2) = Real.cosh ((1 / 2 : ℝ) * ⟪x, θStar⟫_ℝ) := by
    rw [show -⟪x, θStar⟫_ℝ / 2 = -((1 / 2 : ℝ) * ⟪x, θStar⟫_ℝ) by ring, Real.cosh_neg]
  have hcosh_eq : Real.cosh (⟪x, θStar⟫_ℝ / 2) = Real.cosh ((1 / 2 : ℝ) * ⟪x, θStar⟫_ℝ) := by
    congr 1; ring
  rw [hcosh_neg, hcosh_eq]
  have hpos : (2 * Real.cosh ((1 / 2 : ℝ) * ⟪x, θStar⟫_ℝ)) ≠ 0 :=
    ne_of_gt (mul_pos zero_lt_two (Real.cosh_pos _))
  have hpos' : Real.cosh ((1 / 2 : ℝ) * ⟪x, θStar⟫_ℝ) ≠ 0 := (Real.cosh_pos _).ne'
  have h1 : Real.exp (⟪x, θStar⟫_ℝ / 2) / (2 * Real.cosh ((1 / 2 : ℝ) * ⟪x, θStar⟫_ℝ)) *
      (-1 * Real.exp (-(1 / 2 : ℝ) * ⟪x, θ⟫_ℝ)) =
      -(Real.exp (⟪x, θStar⟫_ℝ / 2 + -(1 / 2 : ℝ) * ⟪x, θ⟫_ℝ) /
        (2 * Real.cosh ((1 / 2 : ℝ) * ⟪x, θStar⟫_ℝ))) := by
    rw [Real.exp_add]; ring
  have h2 : Real.exp (-⟪x, θStar⟫_ℝ / 2) / (2 * Real.cosh ((1 / 2 : ℝ) * ⟪x, θStar⟫_ℝ)) *
      Real.exp ((1 / 2 : ℝ) * ⟪x, θ⟫_ℝ) =
      Real.exp (-⟪x, θStar⟫_ℝ / 2 + (1 / 2 : ℝ) * ⟪x, θ⟫_ℝ) /
        (2 * Real.cosh ((1 / 2 : ℝ) * ⟪x, θStar⟫_ℝ)) := by
    rw [Real.exp_add]; ring
  rw [h1, h2, Real.sinh_eq, inner_sub_right]
  have he1 : ⟪x, θStar⟫_ℝ / 2 + -(1 / 2 : ℝ) * ⟪x, θ⟫_ℝ =
      -((1 / 2 : ℝ) * (⟪x, θ⟫_ℝ - ⟪x, θStar⟫_ℝ)) := by ring
  have he2 : -⟪x, θStar⟫_ℝ / 2 + (1 / 2 : ℝ) * ⟪x, θ⟫_ℝ =
      (1 / 2 : ℝ) * (⟪x, θ⟫_ℝ - ⟪x, θStar⟫_ℝ) := by ring
  rw [he1, he2]
  field_simp [hpos, hpos']
  ring

/-- Hyperbolic fiber representation of the population operator $\Psi(\theta)$: for any bounded
covariate distribution `P_X`,
$$\Psi(\theta) = \int \frac{\sinh(\frac{1}{2}\langle x, \theta - \theta^\star \rangle)}
{\cosh(\frac{1}{2}\langle x, \theta^\star \rangle)} \, x \, dP_X(x).$$ -/
theorem popOp_eq_integral_sinh_div_cosh {d : ℕ}
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P_X]
    (hnorm : ∀ᵐ x ∂P_X, ‖x‖ ≤ 1) (θStar θ : EuclideanSpace ℝ (Fin d)) :
    popOp P_X θStar θ =
      ∫ x, (Real.sinh ((1 / 2 : ℝ) * ⟪x, θ - θStar⟫_ℝ) /
        Real.cosh ((1 / 2 : ℝ) * ⟪x, θStar⟫_ℝ)) • x ∂P_X := by
  rw [popOp_def, completeLaw_def,
    Measure.integral_compProd (integrable_completeLaw_popOp hnorm θStar θ)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [integral_smul_const, integral_logisticKernel_neg_respSign_mul_exp]

/-- Hyperbolic fiber representation of the population exponential surrogate $\Phi(\theta)$: for
any bounded covariate distribution `P_X`,
$$\Phi(\theta) = 2 \int \frac{\cosh(\frac{1}{2}\langle x, \theta - \theta^\star \rangle)}
{\cosh(\frac{1}{2}\langle x, \theta^\star \rangle)} \, dP_X(x).$$ -/
theorem popExpLoss_eq_two_mul_integral_cosh_div_cosh {d : ℕ}
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P_X]
    (hnorm : ∀ᵐ x ∂P_X, ‖x‖ ≤ 1) (θStar θ : EuclideanSpace ℝ (Fin d)) :
    popExpLoss P_X θStar θ =
      2 * ∫ x, Real.cosh ((1 / 2 : ℝ) * ⟪x, θ - θStar⟫_ℝ) /
        Real.cosh ((1 / 2 : ℝ) * ⟪x, θStar⟫_ℝ) ∂P_X := by
  rw [popExpLoss_def, completeLaw_def,
    Measure.integral_compProd (integrable_completeLaw_exp hnorm θStar θ)]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun x ↦ integral_logisticKernel_exp θStar θ x)

/-- Coordinate multiplicative expansion of $\Psi(\theta)$. -/
theorem popOp_apply_eq_integral_prod {d : ℕ}
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P_X]
    (hnorm : ∀ᵐ x ∂P_X, ‖x‖ ≤ 1) (θStar θ : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    popOp P_X θStar θ j =
      ∫ p, -respSign p.2 * p.1 j *
        Real.exp (-(1 / 2 : ℝ) * respSign p.2 * θ j * p.1 j) *
        (∏ k ∈ Finset.univ.erase j,
          Real.exp (-(1 / 2 : ℝ) * respSign p.2 * θ k * p.1 k))
        ∂(completeLaw P_X θStar) := by
  change euclidProjCLM d j (popOp P_X θStar θ) = _
  rw [popOp_def, ← (euclidProjCLM d j).integral_comp_comm
    (integrable_completeLaw_popOp hnorm θStar θ)]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  dsimp only
  change (-respSign p.2 * Real.exp (-(1 / 2 : ℝ) * respSign p.2 * ⟪p.1, θ⟫_ℝ)) * p.1 j = _
  rw [← Real.exp_sum, mul_assoc (-respSign p.2 * p.1 j), ← Real.exp_add,
    Finset.add_sum_erase Finset.univ
      (fun k : Fin d ↦ -(1 / 2 : ℝ) * respSign p.2 * θ k * p.1 k) (Finset.mem_univ j)]
  have hsum : (∑ k : Fin d, -(1 / 2 : ℝ) * respSign p.2 * θ k * p.1 k) =
      -(1 / 2 : ℝ) * respSign p.2 * ⟪p.1, θ⟫_ℝ := by
    rw [PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [hsum]
  ring

/-- Conditional unbiasedness of the generic single-coordinate MCAR estimator
$\widehat{g}_j(M_j, Z_j; q_j) := g_j(0) + \frac{M_j}{q_j}\{g_j(Z_j) - g_j(0)\}$. -/
theorem integral_bernoulli_mcar_unbiased (g : ℝ → ℝ) {qj : ℝ} (hqj : qj ∈ Set.Ioc (0 : ℝ) 1)
    (xj : ℝ) :
    (∫ b, (g 0 + ((if b then (1 : ℝ) else 0) / qj) * (g (if b then xj else 0) - g 0))
      ∂(bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one qj))) = g xj := by
  rw [integral_bernoulliMeasure]
  have hcoe : (Set.projIcc (0 : ℝ) 1 zero_le_one qj : ℝ) = qj := by
    rw [Set.projIcc_of_mem zero_le_one ⟨hqj.1.le, hqj.2⟩]
  simp only [smul_eq_mul, hcoe, ↓reduceIte, Bool.false_eq_true, zero_div, zero_mul, add_zero]
  have hne : qj ≠ 0 := hqj.1.ne'
  field_simp [hne]
  ring

/-! ### Remark 1: population objective $\Phi$ and its gradient -/

/-- The population operator $\Psi(\theta)$ is the gradient of the population exponential loss
$\Phi(\theta)$. -/
theorem hasGradientAt_popExpLoss {d : ℕ}
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P_X]
    (hnorm : ∀ᵐ x ∂P_X, ‖x‖ ≤ 1) (θStar θ : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (popExpLoss P_X θStar) (popOp P_X θStar θ) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let D := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
  let μ₀ := completeLaw P_X θStar
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) × Bool → ℝ :=
    fun w p ↦ 2 * Real.exp (-(1 / 2 : ℝ) * respSign p.2 * ⟪p.1, w⟫_ℝ)
  let v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) × Bool →
      EuclideanSpace ℝ (Fin d) :=
    fun w p ↦ (-respSign p.2 * Real.exp (-(1 / 2 : ℝ) * respSign p.2 * ⟪p.1, w⟫_ℝ)) • p.1
  let F' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) × Bool →
      StrongDual ℝ (EuclideanSpace ℝ (Fin d)) :=
    fun w p ↦ D (v w p)
  have hF_eq : popExpLoss P_X θStar = fun w ↦ ∫ p, F w p ∂μ₀ := by
    ext w; rw [popExpLoss_def, ← integral_const_mul]
  rw [hF_eq]
  have hF_meas : ∀ᶠ w in 𝓝 θ, AEStronglyMeasurable (F w) μ₀ :=
    Eventually.of_forall fun w ↦ (measurable_const.mul (Real.continuous_exp.measurable.comp
      (((measurable_const.mul (measurable_respSign.comp measurable_snd)).mul
        (continuous_fst.inner continuous_const).measurable)))).aestronglyMeasurable
  have hF_int : Integrable (F θ) μ₀ := (integrable_completeLaw_exp hnorm θStar θ).const_mul 2
  have hv_int : Integrable (v θ) μ₀ := integrable_completeLaw_popOp hnorm θStar θ
  have hF'_meas : AEStronglyMeasurable (F' θ) μ₀ :=
    D.continuous.comp_aestronglyMeasurable hv_int.aestronglyMeasurable
  let B : ℝ := Real.exp ((‖θ‖ + 1) / 2)
  have h_bound : ∀ᵐ p ∂μ₀, ∀ w ∈ Metric.ball θ 1, ‖F' w p‖ ≤ B := by
    filter_upwards [completeLaw_norm_fst_le_one hnorm θStar] with p hp w hw
    have hw_norm : ‖w‖ ≤ ‖θ‖ + 1 := by
      have hd : ‖w - θ‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      linarith [norm_sub_norm_le w θ]
    dsimp only [F', v]
    rw [D.norm_map, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_respSign,
      one_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-(1 / 2 : ℝ) * respSign p.2 * ⟪p.1, w⟫_ℝ) * ‖p.1‖
        ≤ B * 1 := mul_le_mul (exp_neg_half_respSign_inner_le hp hw_norm p.2) hp
          (norm_nonneg _) (Real.exp_pos _).le
      _ = B := mul_one _
  have h_diff : ∀ᵐ p ∂μ₀, ∀ w ∈ Metric.ball θ 1, HasFDerivAt (F · p) (F' w p) w := by
    refine ae_of_all _ fun p w _ ↦ ?_
    let u : EuclideanSpace ℝ (Fin d) := (-(1 / 2 : ℝ) * respSign p.2) • p.1
    have hlin : ∀ z : EuclideanSpace ℝ (Fin d),
        -(1 / 2 : ℝ) * respSign p.2 * ⟪p.1, z⟫_ℝ = ⟪u, z⟫_ℝ := fun z ↦
      (real_inner_smul_left p.1 z _).symm
    have hd2 : HasFDerivAt (fun z ↦ Real.exp ⟪u, z⟫_ℝ)
        (Real.exp ⟪u, w⟫_ℝ • D u) w :=
      (Real.hasDerivAt_exp ⟪u, w⟫_ℝ).comp_hasFDerivAt w (D u).hasFDerivAt
    have hd3 : HasFDerivAt (F · p) ((2 : ℝ) • (Real.exp ⟪u, w⟫_ℝ • D u)) w := by
      have hFeq : (F · p) = fun z ↦ 2 * Real.exp ⟪u, z⟫_ℝ := by
        ext z; dsimp only [F]; rw [hlin z]
      rw [hFeq]
      exact hd2.const_smul (2 : ℝ)
    refine hd3.congr_fderiv ?_
    ext z
    simp only [smul_apply, D, InnerProductSpace.toDual_apply_apply, F', v, u,
      real_inner_smul_left, smul_eq_mul]
    ring
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds θ zero_lt_one) hF_meas hF_int hF'_meas h_bound
    (integrable_const B) h_diff
  refine hmain.congr_fderiv ?_
  exact D.toContinuousLinearEquiv.integral_comp_comm (v θ)

private lemma sq_sub_le_mul_sinh_sub (a b : ℝ) :
    (b - a) ^ 2 ≤ (b - a) * (Real.sinh b - Real.sinh a) := by
  rcases le_total a b with hab | hba
  · have hmono := Real.sinh_sub_id_strictMono.monotone hab
    calc (b - a) ^ 2 = (b - a) * (b - a) := sq _
      _ ≤ (b - a) * (Real.sinh b - Real.sinh a) :=
          mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hab)
  · have hmono := Real.sinh_sub_id_strictMono.monotone hba
    calc (b - a) ^ 2 = (a - b) * (a - b) := by ring
      _ ≤ (a - b) * (Real.sinh a - Real.sinh b) :=
          mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hba)
      _ = (b - a) * (Real.sinh b - Real.sinh a) := by ring

private lemma integrable_sinh_div_cosh_smul {d : ℕ}
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P_X]
    (hnorm : ∀ᵐ x ∂P_X, ‖x‖ ≤ 1) (θStar θ : EuclideanSpace ℝ (Fin d)) :
    Integrable
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        (Real.sinh ((1 / 2 : ℝ) * ⟪x, θ - θStar⟫_ℝ) /
          Real.cosh ((1 / 2 : ℝ) * ⟪x, θStar⟫_ℝ)) • x) P_X := by
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
      (Real.sinh ((1 / 2 : ℝ) * ⟪x, θ - θStar⟫_ℝ) /
        Real.cosh ((1 / 2 : ℝ) * ⟪x, θStar⟫_ℝ)) • x := by
    refine Continuous.smul (Continuous.div ?_ ?_ fun x ↦ (Real.cosh_pos _).ne') continuous_id
    · exact Real.continuous_sinh.comp (continuous_const.mul (continuous_id.inner continuous_const))
    · exact Real.continuous_cosh.comp (continuous_const.mul (continuous_id.inner continuous_const))
  refine Integrable.of_bound hcont.aestronglyMeasurable
    (Real.sinh ((1 / 2 : ℝ) * ‖θ - θStar‖)) ?_
  filter_upwards [hnorm] with x hx
  rw [norm_smul, Real.norm_eq_abs, abs_div, Real.abs_sinh, abs_of_pos (Real.cosh_pos _)]
  have h1 : |(1 / 2 : ℝ) * ⟪x, θ - θStar⟫_ℝ| ≤ (1 / 2 : ℝ) * ‖θ - θStar‖ := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc (1 / 2 : ℝ) * |⟪x, θ - θStar⟫_ℝ|
        ≤ (1 / 2 : ℝ) * (‖x‖ * ‖θ - θStar‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
      _ ≤ (1 / 2 : ℝ) * (1 * ‖θ - θStar‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hx (norm_nonneg _)) (by positivity)
      _ = (1 / 2 : ℝ) * ‖θ - θStar‖ := by ring
  have hsinh_nn : 0 ≤ Real.sinh |(1 / 2 : ℝ) * ⟪x, θ - θStar⟫_ℝ| :=
    Real.sinh_nonneg_iff.mpr (abs_nonneg _)
  have hdiv : Real.sinh |(1 / 2 : ℝ) * ⟪x, θ - θStar⟫_ℝ| /
      Real.cosh ((1 / 2 : ℝ) * ⟪x, θStar⟫_ℝ) ≤ Real.sinh ((1 / 2 : ℝ) * ‖θ - θStar‖) :=
    (div_le_div_of_nonneg_left hsinh_nn zero_lt_one (Real.one_le_cosh _)).trans
      ((div_one _).trans_le (Real.sinh_le_sinh.mpr h1))
  calc (Real.sinh |(1 / 2 : ℝ) * ⟪x, θ - θStar⟫_ℝ| /
        Real.cosh ((1 / 2 : ℝ) * ⟪x, θStar⟫_ℝ)) * ‖x‖
      ≤ Real.sinh ((1 / 2 : ℝ) * ‖θ - θStar‖) * 1 :=
        mul_le_mul hdiv hx (norm_nonneg _) (Real.sinh_nonneg_iff.mpr (by positivity))
    _ = Real.sinh ((1 / 2 : ℝ) * ‖θ - θStar‖) := mul_one _

private lemma integrable_sinh_div_cosh_mul_inner {d : ℕ}
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P_X]
    (hnorm : ∀ᵐ x ∂P_X, ‖x‖ ≤ 1) (θStar θ w : EuclideanSpace ℝ (Fin d)) :
    Integrable
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        (Real.sinh ((1 / 2 : ℝ) * ⟪x, θ - θStar⟫_ℝ) /
          Real.cosh ((1 / 2 : ℝ) * ⟪x, θStar⟫_ℝ)) * ⟪x, w⟫_ℝ) P_X := by
  have hclm := (innerSL ℝ w).integrable_comp (integrable_sinh_div_cosh_smul hnorm θStar θ)
  refine hclm.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [innerSL_apply_apply, real_inner_smul_right, real_inner_comm w x]

private lemma inner_popOp_sub_eq_integral {d : ℕ}
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P_X]
    (hnorm : ∀ᵐ x ∂P_X, ‖x‖ ≤ 1) (θStar θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    ⟪popOp P_X θStar θ₁ - popOp P_X θStar θ₂, θ₁ - θ₂⟫_ℝ =
      ∫ x, ((Real.sinh ((1 / 2 : ℝ) * ⟪x, θ₁ - θStar⟫_ℝ) -
          Real.sinh ((1 / 2 : ℝ) * ⟪x, θ₂ - θStar⟫_ℝ)) /
        Real.cosh ((1 / 2 : ℝ) * ⟪x, θStar⟫_ℝ)) * ⟪x, θ₁ - θ₂⟫_ℝ ∂P_X := by
  have hsingle : ∀ θ : EuclideanSpace ℝ (Fin d),
      ⟪popOp P_X θStar θ, θ₁ - θ₂⟫_ℝ =
        ∫ x, (Real.sinh ((1 / 2 : ℝ) * ⟪x, θ - θStar⟫_ℝ) /
          Real.cosh ((1 / 2 : ℝ) * ⟪x, θStar⟫_ℝ)) * ⟪x, θ₁ - θ₂⟫_ℝ ∂P_X := fun θ ↦ by
    rw [popOp_eq_integral_sinh_div_cosh hnorm θStar θ, real_inner_comm]
    change (innerSL ℝ (θ₁ - θ₂)) (∫ x, _ ∂P_X) = _
    rw [← (innerSL ℝ (θ₁ - θ₂)).integral_comp_comm (integrable_sinh_div_cosh_smul hnorm θStar θ)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [innerSL_apply_apply, real_inner_smul_right, real_inner_comm (θ₁ - θ₂) x]
  rw [inner_sub_left, hsingle θ₁, hsingle θ₂,
    ← integral_sub (integrable_sinh_div_cosh_mul_inner hnorm θStar θ₁ (θ₁ - θ₂))
      (integrable_sinh_div_cosh_mul_inner hnorm θStar θ₂ (θ₁ - θ₂))]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.sub_apply]
  rw [← sub_mul, sub_div]

/-- Convexity of the population exponential surrogate $\Phi(\theta)$ on all of
`EuclideanSpace ℝ (Fin d)`. -/
theorem convexOn_univ_popExpLoss {d : ℕ}
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P_X]
    (hnorm : ∀ᵐ x ∂P_X, ‖x‖ ≤ 1) (θStar : EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ Set.univ (popExpLoss P_X θStar) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b ha hb hab ↦ ?_⟩
  simp only [popExpLoss_def, smul_eq_mul]
  have hint₁ := (integrable_completeLaw_exp hnorm θStar θ₁).const_mul a
  have hint₂ := (integrable_completeLaw_exp hnorm θStar θ₂).const_mul b
  have hint_c := integrable_completeLaw_exp hnorm θStar (a • θ₁ + b • θ₂)
  have hle : ∫ p, Real.exp (-(1 / 2 : ℝ) * respSign p.2 * ⟪p.1, a • θ₁ + b • θ₂⟫_ℝ)
        ∂(completeLaw P_X θStar) ≤
      a * ∫ p, Real.exp (-(1 / 2 : ℝ) * respSign p.2 * ⟪p.1, θ₁⟫_ℝ)
          ∂(completeLaw P_X θStar) +
        b * ∫ p, Real.exp (-(1 / 2 : ℝ) * respSign p.2 * ⟪p.1, θ₂⟫_ℝ)
          ∂(completeLaw P_X θStar) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add hint₁ hint₂]
    refine integral_mono hint_c (hint₁.add hint₂) fun p ↦ ?_
    set u := -(1 / 2 : ℝ) * respSign p.2 * ⟪p.1, θ₁⟫_ℝ
    set v := -(1 / 2 : ℝ) * respSign p.2 * ⟪p.1, θ₂⟫_ℝ
    set w := -(1 / 2 : ℝ) * respSign p.2 * ⟪p.1, a • θ₁ + b • θ₂⟫_ℝ
    have hw : w = a * u + b * v := by
      dsimp only [u, v, w]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      ring
    have h1 : 1 + (u - w) ≤ Real.exp (u - w) := by linarith [Real.add_one_le_exp (u - w)]
    have h2 : 1 + (v - w) ≤ Real.exp (v - w) := by linarith [Real.add_one_le_exp (v - w)]
    have hid : a * (1 + (u - w)) + b * (1 + (v - w)) = 1 := by
      calc a * (1 + (u - w)) + b * (1 + (v - w))
          = (a + b) * (1 - w) + (a * u + b * v) := by ring
        _ = 1 * (1 - w) + w := by rw [hab, hw]
        _ = 1 := by ring
    have hcomb : 1 ≤ a * Real.exp (u - w) + b * Real.exp (v - w) := by
      have ha1 := mul_le_mul_of_nonneg_left h1 ha
      have hb1 := mul_le_mul_of_nonneg_left h2 hb
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcomb (Real.exp_pos w).le
    rw [one_mul, add_mul, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add,
      sub_add_cancel, sub_add_cancel] at hmul
    exact hmul
  calc 2 * ∫ p, Real.exp (-(1 / 2 : ℝ) * respSign p.2 * ⟪p.1, a • θ₁ + b • θ₂⟫_ℝ)
        ∂(completeLaw P_X θStar)
      ≤ 2 * (a * ∫ p, Real.exp (-(1 / 2 : ℝ) * respSign p.2 * ⟪p.1, θ₁⟫_ℝ)
            ∂(completeLaw P_X θStar) +
          b * ∫ p, Real.exp (-(1 / 2 : ℝ) * respSign p.2 * ⟪p.1, θ₂⟫_ℝ)
            ∂(completeLaw P_X θStar)) := mul_le_mul_of_nonneg_left hle zero_le_two
    _ = _ := by ring

/-- Convexity of $\Phi(\theta)$ on $\Theta_R = \mathrm{closedBall}(0, R)$. -/
theorem convexOn_closedBall_popExpLoss {d : ℕ}
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P_X]
    (hnorm : ∀ᵐ x ∂P_X, ‖x‖ ≤ 1) (θStar : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    ConvexOn ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
      (popExpLoss P_X θStar) :=
  (convexOn_univ_popExpLoss hnorm θStar).subset (Set.subset_univ _) (convex_closedBall 0 R)

/-! ### Lemma 5 and Population VI -/

/-- Root property of the population operator: the true logistic
parameter $\theta^\star$ satisfies $\Psi(\theta^\star) = 0$. -/
theorem popOp_self_eq_zero {d : ℕ} {μ : ℝ}
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} (hP : IsCovariateLaw μ P_X)
    (θStar : EuclideanSpace ℝ (Fin d)) :
    popOp P_X θStar θStar = 0 := by
  let _ := hP.isProb
  rw [popOp_eq_integral_sinh_div_cosh hP.norm_le_one θStar θStar]
  simp

/-- Strong monotonicity of the population operator: for
$P_X \in \mathcal{P}_\mu$ and $\theta^\star \in \Theta_R$, $\Psi$ is $\alpha_R$-strongly monotone
on $\Theta_R$ with $\alpha_R = \frac{\mu}{2 \cosh(R / 2)}$. -/
theorem isStronglyMonotoneOperatorOn_popOp {d : ℕ} {R μ : ℝ}
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} {θStar : EuclideanSpace ℝ (Fin d)}
    (hP : IsCovariateLaw μ P_X)
    (hθStar : θStar ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :
    GameTheory.IsStronglyMonotoneOperatorOn
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
      (alphaModulus R μ) (popOp P_X θStar) := by
  let _ := hP.isProb
  have hθStar_norm : ‖θStar‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hθStar
  have hR : 0 ≤ R := (norm_nonneg θStar).trans hθStar_norm
  intro θ₁ _ θ₂ _
  rw [inner_popOp_sub_eq_integral hP.norm_le_one θStar θ₁ θ₂]
  have hint_lhs : Integrable
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        (1 / (2 * Real.cosh (R / 2))) * ⟪x, θ₁ - θ₂⟫_ℝ ^ 2) P_X := by
    refine Integrable.const_mul (Integrable.of_bound
      ((continuous_id.inner continuous_const).pow 2).aestronglyMeasurable
      (‖θ₁ - θ₂‖ ^ 2) ?_) _
    filter_upwards [hP.norm_le_one] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    have habs : |⟪x, θ₁ - θ₂⟫_ℝ| ≤ ‖θ₁ - θ₂‖ :=
      (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans_eq (one_mul _))
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hint_rhs : Integrable
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        ((Real.sinh ((1 / 2 : ℝ) * ⟪x, θ₁ - θStar⟫_ℝ) -
            Real.sinh ((1 / 2 : ℝ) * ⟪x, θ₂ - θStar⟫_ℝ)) /
          Real.cosh ((1 / 2 : ℝ) * ⟪x, θStar⟫_ℝ)) * ⟪x, θ₁ - θ₂⟫_ℝ) P_X := by
    have hsub := (integrable_sinh_div_cosh_mul_inner hP.norm_le_one θStar θ₁ (θ₁ - θ₂)).sub
      (integrable_sinh_div_cosh_mul_inner hP.norm_le_one θStar θ₂ (θ₁ - θ₂))
    refine hsub.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.sub_apply]
    rw [← sub_mul, sub_div]
  have hmono_int : (∫ x, (1 / (2 * Real.cosh (R / 2))) * ⟪x, θ₁ - θ₂⟫_ℝ ^ 2 ∂P_X) ≤
      ∫ x, ((Real.sinh ((1 / 2 : ℝ) * ⟪x, θ₁ - θStar⟫_ℝ) -
          Real.sinh ((1 / 2 : ℝ) * ⟪x, θ₂ - θStar⟫_ℝ)) /
        Real.cosh ((1 / 2 : ℝ) * ⟪x, θStar⟫_ℝ)) * ⟪x, θ₁ - θ₂⟫_ℝ ∂P_X := by
    refine integral_mono_ae hint_lhs hint_rhs ?_
    filter_upwards [hP.norm_le_one] with x hx
    set b := (1 / 2 : ℝ) * ⟪x, θ₁ - θStar⟫_ℝ
    set a := (1 / 2 : ℝ) * ⟪x, θ₂ - θStar⟫_ℝ
    have hba : ⟪x, θ₁ - θ₂⟫_ℝ = 2 * (b - a) := by
      dsimp only [a, b]; rw [inner_sub_right, inner_sub_right, inner_sub_right]; ring
    have hnum : (1 / 2 : ℝ) * ⟪x, θ₁ - θ₂⟫_ℝ ^ 2 ≤
        (Real.sinh b - Real.sinh a) * ⟪x, θ₁ - θ₂⟫_ℝ := by
      rw [hba]; linarith [sq_sub_le_mul_sinh_sub a b]
    have hcosh_le : Real.cosh ((1 / 2 : ℝ) * ⟪x, θStar⟫_ℝ) ≤ Real.cosh (R / 2) := by
      rw [Real.cosh_le_cosh, abs_of_nonneg (by positivity : 0 ≤ R / 2), abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hinner : |⟪x, θStar⟫_ℝ| ≤ R :=
        (abs_real_inner_le_norm x θStar).trans
          ((mul_le_mul hx hθStar_norm (norm_nonneg _) zero_le_one).trans_eq (one_mul R))
      linarith
    calc (1 / (2 * Real.cosh (R / 2))) * ⟪x, θ₁ - θ₂⟫_ℝ ^ 2
        = ((1 / 2 : ℝ) * ⟪x, θ₁ - θ₂⟫_ℝ ^ 2) / Real.cosh (R / 2) := by ring
      _ ≤ ((1 / 2 : ℝ) * ⟪x, θ₁ - θ₂⟫_ℝ ^ 2) / Real.cosh ((1 / 2 : ℝ) * ⟪x, θStar⟫_ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (Real.cosh_pos _) hcosh_le
      _ ≤ ((Real.sinh b - Real.sinh a) * ⟪x, θ₁ - θ₂⟫_ℝ) /
            Real.cosh ((1 / 2 : ℝ) * ⟪x, θStar⟫_ℝ) :=
          div_le_div_of_nonneg_right hnum (Real.cosh_pos _).le
      _ = ((Real.sinh b - Real.sinh a) / Real.cosh ((1 / 2 : ℝ) * ⟪x, θStar⟫_ℝ)) *
            ⟪x, θ₁ - θ₂⟫_ℝ := (div_mul_eq_mul_div _ _ _).symm
  have hcov := (isCovariateLaw_iff_forall_inner_sq hP.norm_le_one).mp hP (θ₁ - θ₂)
  rw [integral_const_mul] at hmono_int
  refine le_trans ?_ hmono_int
  rw [alphaModulus_def]
  calc μ / (2 * Real.cosh (R / 2)) * ‖θ₁ - θ₂‖ ^ 2
      = 1 / (2 * Real.cosh (R / 2)) * (μ * ‖θ₁ - θ₂‖ ^ 2) := by ring
    _ ≤ 1 / (2 * Real.cosh (R / 2)) * ∫ x, ⟪x, θ₁ - θ₂⟫_ℝ ^ 2 ∂P_X :=
        mul_le_mul_of_nonneg_left hcov
          (div_nonneg zero_le_one (mul_pos zero_lt_two (Real.cosh_pos _)).le)

/-- **Population variational inequality uniqueness**: for $\mu > 0$,
$P_X \in \mathcal{P}_\mu$, and $\theta^\star \in \Theta_R$, $\theta^\star$ is the unique solution
to $\langle \Psi(\widetilde{\theta}), \theta - \widetilde{\theta} \rangle \ge 0$ over $\Theta_R$. -/
theorem isVariationalInequalitySol_popOp_iff {d : ℕ} {R μ : ℝ}
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} {θStar θ : EuclideanSpace ℝ (Fin d)}
    (hμ : 0 < μ) (hP : IsCovariateLaw μ P_X)
    (hθStar : θStar ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :
    GameTheory.IsVariationalInequalitySol
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
      (popOp P_X θStar) θ ↔ θ = θStar := by
  have hsol_star : GameTheory.IsVariationalInequalitySol
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) (popOp P_X θStar) θStar := by
    refine ⟨hθStar, fun y _ ↦ ?_⟩
    rw [popOp_self_eq_zero hP θStar, inner_zero_left]
  refine ⟨fun hsol ↦ ?_, fun h ↦ h ▸ hsol_star⟩
  exact GameTheory.eq_of_isVariationalInequalitySol_of_isStrictlyMonotoneOperatorOn
    ((isStronglyMonotoneOperatorOn_popOp hP hθStar).isStrictlyMonotoneOperatorOn
      (alphaModulus_pos hμ))
    hsol hsol_star

/-! ### Lemma 6: measurability, unbiasedness, and variance bound -/

/-- Joint measurability of `coordFactorHat` in `(θ, obs)`. -/
@[fun_prop] lemma measurable_coordFactorHat_uncurry {d : ℕ} (q : Fin d → ℝ) (j : Fin d) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) ×
        (Bool × (Fin d → Bool) × EuclideanSpace ℝ (Fin d)) ↦
      coordFactorHat q p.1 p.2 j := by
  simp_rw [coordFactorHat_def]
  let Dom := EuclideanSpace ℝ (Fin d) × (Bool × (Fin d → Bool) × EuclideanSpace ℝ (Fin d))
  have hm_ind : Measurable fun p : Dom ↦ if p.2.2.1 j then (1 : ℝ) else 0 :=
    Measurable.ite
      (measurableSet_eq_fun
        ((measurable_pi_apply j).comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
        measurable_const)
      measurable_const measurable_const
  have hm_resp : Measurable fun p : Dom ↦ respSign p.2.1 :=
    measurable_respSign.comp (measurable_fst.comp measurable_snd)
  have hm_θj : Measurable fun p : Dom ↦ p.1 j :=
    (euclidProjCLM d j).continuous.measurable.comp measurable_fst
  have hm_zj : Measurable fun p : Dom ↦ p.2.2.2 j :=
    (euclidProjCLM d j).continuous.measurable.comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))
  exact measurable_const.add ((hm_ind.div_const (q j)).mul
    ((Real.continuous_exp.measurable.comp
      ((((measurable_const.mul hm_resp).mul hm_θj).mul hm_zj))).sub measurable_const))

/-- Measurability of `coordFactorHat q θ · j`. -/
@[fun_prop] lemma measurable_coordFactorHat {d : ℕ} (q : Fin d → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    Measurable fun obs ↦ coordFactorHat q θ obs j :=
  (measurable_coordFactorHat_uncurry q j).comp (measurable_const.prodMk measurable_id)

/-- Joint measurability of `stochOp` in `(θ, obs)`. -/
@[fun_prop] lemma measurable_stochOp_uncurry {d : ℕ} (q : Fin d → ℝ) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) ×
        (Bool × (Fin d → Bool) × EuclideanSpace ℝ (Fin d)) ↦
      stochOp q p.1 p.2 := by
  let Dom := EuclideanSpace ℝ (Fin d) × (Bool × (Fin d → Bool) × EuclideanSpace ℝ (Fin d))
  refine (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.comp ?_
  rw [measurable_pi_iff]
  intro j
  have hm_resp : Measurable fun p : Dom ↦ respSign p.2.1 :=
    measurable_respSign.comp (measurable_fst.comp measurable_snd)
  have hm_θj : Measurable fun p : Dom ↦ p.1 j :=
    (euclidProjCLM d j).continuous.measurable.comp measurable_fst
  have hm_zj : Measurable fun p : Dom ↦ p.2.2.2 j :=
    (euclidProjCLM d j).continuous.measurable.comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hm_prod : Measurable fun p : Dom ↦
      ∏ k ∈ Finset.univ.erase j, coordFactorHat q p.1 p.2 k :=
    Finset.measurable_prod (Finset.univ.erase j) fun k _ ↦ measurable_coordFactorHat_uncurry q k
  exact ((hm_resp.neg.mul (hm_zj.div_const (q j))).mul
    (Real.continuous_exp.measurable.comp
      ((((measurable_const.mul hm_resp).mul hm_θj).mul hm_zj)))).mul hm_prod

/-- Measurability of the empirical operator `stochOp q θ`. -/
@[fun_prop] lemma measurable_stochOp {d : ℕ} (q : Fin d → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    Measurable (stochOp q θ) :=
  (measurable_stochOp_uncurry q).comp (measurable_const.prodMk measurable_id)

private lemma mcarMaskMeasure_real_singleton {d : ℕ} (q : Fin d → ℝ) (m : Fin d → Bool) :
    (mcarMaskMeasure q).real {m} =
      ∏ k : Fin d,
        (bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one (q k))).real {m k} := by
  rw [mcarMaskMeasure_def, measureReal_def, ← Set.univ_pi_singleton m, Measure.pi_pi,
    ENNReal.toReal_prod]
  rfl

private lemma integral_mcarMaskMeasure_prod {d : ℕ} (q : Fin d → ℝ)
    (ψ : Fin d → Bool → ℝ) :
    (∫ m, (∏ k : Fin d, ψ k (m k)) ∂(mcarMaskMeasure q)) =
      ∏ k : Fin d, ∫ b, ψ k b
        ∂(bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one (q k))) := by
  rw [integral_fintype Integrable.of_finite]
  simp_rw [smul_eq_mul, mcarMaskMeasure_real_singleton, ← Finset.prod_mul_distrib]
  rw [(Fintype.prod_sum fun k b ↦
    (bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one (q k))).real {b} * ψ k b).symm]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [integral_fintype Integrable.of_finite]
  simp [smul_eq_mul]

private lemma observedLaw_norm_z_le_one {d : ℕ}
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P_X]
    (hnorm : ∀ᵐ x ∂P_X, ‖x‖ ≤ 1) (θStar : EuclideanSpace ℝ (Fin d)) (q : Fin d → ℝ) :
    ∀ᵐ obs ∂(observedLaw P_X θStar q), ‖obs.2.2‖ ≤ 1 := by
  rw [observedLaw_def, observedLawOfComplete_def]
  have hmeas : MeasurableSet
      {obs : Bool × (Fin d → Bool) × EuclideanSpace ℝ (Fin d) | ‖obs.2.2‖ ≤ 1} :=
    measurableSet_le
      (continuous_norm.measurable.comp (measurable_snd.comp measurable_snd)) measurable_const
  rw [ae_map_iff measurable_toObservation.aemeasurable hmeas]
  have hfst : ∀ᵐ w : (EuclideanSpace ℝ (Fin d) × Bool) × (Fin d → Bool)
      ∂((completeLaw P_X θStar).prod (mcarMaskMeasure q)), ‖w.1.1‖ ≤ 1 :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (completeLaw_norm_fst_le_one hnorm θStar)
  filter_upwards [hfst] with w hw
  exact (norm_maskVec_le w.2 w.1.1).trans hw

private noncomputable def stochOpNormBound {d : ℕ} (q : Fin d → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (∑ j : Fin d,
    ((1 / |q j|) * Real.exp (|θ j| / 2) *
      ∏ k ∈ Finset.univ.erase j, (1 + (1 / |q k|) * (Real.exp (|θ k| / 2) + 1))) ^ 2)

private lemma norm_stochOp_le_of_norm_le_one {d : ℕ} (q : Fin d → ℝ)
    (θ : EuclideanSpace ℝ (Fin d))
    {obs : Bool × (Fin d → Bool) × EuclideanSpace ℝ (Fin d)} (hz : ‖obs.2.2‖ ≤ 1) :
    ‖stochOp q θ obs‖ ≤ stochOpNormBound q θ := by
  rw [EuclideanSpace.norm_eq, stochOpNormBound]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [Real.norm_eq_abs, sq_abs]
  have hcoord_z : ∀ k : Fin d, |obs.2.2 k| ≤ 1 := fun k ↦
    (Real.norm_eq_abs (obs.2.2 k) ▸ PiLp.norm_apply_le obs.2.2 k).trans hz
  have hexp_k : ∀ k : Fin d,
      Real.exp (-(1 / 2 : ℝ) * respSign obs.1 * θ k * obs.2.2 k) ≤ Real.exp (|θ k| / 2) := by
    intro k
    rw [Real.exp_le_exp]
    have harg : |-(1 / 2 : ℝ) * respSign obs.1 * θ k * obs.2.2 k| ≤ |θ k| / 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_respSign, mul_one]
      nlinarith [hcoord_z k, abs_nonneg (θ k)]
    exact (le_abs_self _).trans harg
  have hcf : ∀ k ∈ Finset.univ.erase j,
      |coordFactorHat q θ obs k| ≤ 1 + (1 / |q k|) * (Real.exp (|θ k| / 2) + 1) := by
    intro k _
    rw [coordFactorHat_def]
    have hind : |if obs.2.1 k then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
    have hexp : |Real.exp (-(1 / 2 : ℝ) * respSign obs.1 * θ k * obs.2.2 k) - 1| ≤
        Real.exp (|θ k| / 2) + 1 := by
      have he := hexp_k k
      have he_pos := Real.exp_pos (-(1 / 2 : ℝ) * respSign obs.1 * θ k * obs.2.2 k)
      rw [abs_le]
      exact ⟨by linarith [Real.exp_pos (|θ k| / 2)], by linarith⟩
    calc |1 + ((if obs.2.1 k then (1 : ℝ) else 0) / q k) *
            (Real.exp (-(1 / 2 : ℝ) * respSign obs.1 * θ k * obs.2.2 k) - 1)|
        ≤ |1| + |((if obs.2.1 k then (1 : ℝ) else 0) / q k) *
            (Real.exp (-(1 / 2 : ℝ) * respSign obs.1 * θ k * obs.2.2 k) - 1)| := abs_add_le _ _
      _ = 1 + (|if obs.2.1 k then (1 : ℝ) else 0| / |q k|) *
            |Real.exp (-(1 / 2 : ℝ) * respSign obs.1 * θ k * obs.2.2 k) - 1| := by
          rw [abs_one, abs_mul, abs_div]
      _ ≤ 1 + (1 / |q k|) * (Real.exp (|θ k| / 2) + 1) := by gcongr
  have hprod : |∏ k ∈ Finset.univ.erase j, coordFactorHat q θ obs k| ≤
      ∏ k ∈ Finset.univ.erase j, (1 + (1 / |q k|) * (Real.exp (|θ k| / 2) + 1)) := by
    rw [Finset.abs_prod]
    gcongr with k hk
    exact hcf k hk
  have hlead : |-respSign obs.1 * (obs.2.2 j / q j) *
      Real.exp (-(1 / 2 : ℝ) * respSign obs.1 * θ j * obs.2.2 j)| ≤
      (1 / |q j|) * Real.exp (|θ j| / 2) := by
    rw [abs_mul, abs_mul, abs_neg, abs_respSign, one_mul, abs_div, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (div_le_div_of_nonneg_right (hcoord_z j) (abs_nonneg _)) (hexp_k j)
      (Real.exp_pos _).le (by positivity)
  have htot : |stochOp q θ obs j| ≤
      (1 / |q j|) * Real.exp (|θ j| / 2) *
        ∏ k ∈ Finset.univ.erase j, (1 + (1 / |q k|) * (Real.exp (|θ k| / 2) + 1)) := by
    rw [stochOp_apply, abs_mul]
    exact mul_le_mul hlead hprod (abs_nonneg _) (by positivity)
  exact (sq_abs (stochOp q θ obs j)) ▸ pow_le_pow_left₀ (abs_nonneg _) htot 2

/-- Bochner integrability of `stochOp q θ` under `observedLaw P_X θStar q` for bounded
covariates. -/
lemma integrable_stochOp_observedLaw {d : ℕ}
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P_X]
    (hnorm : ∀ᵐ x ∂P_X, ‖x‖ ≤ 1) (θStar : EuclideanSpace ℝ (Fin d))
    (q : Fin d → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    Integrable (stochOp q θ) (observedLaw P_X θStar q) := by
  refine Integrable.of_bound (measurable_stochOp q θ).aestronglyMeasurable
    (stochOpNormBound q θ) ?_
  filter_upwards [observedLaw_norm_z_le_one hnorm θStar q] with obs hobs
  exact norm_stochOp_le_of_norm_le_one q θ hobs

/-- Integrability of `‖stochOp q θ ·‖ ^ 2` under `observedLaw P_X θStar q` for bounded
covariates. -/
lemma integrable_norm_stochOp_sq_observedLaw {d : ℕ}
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P_X]
    (hnorm : ∀ᵐ x ∂P_X, ‖x‖ ≤ 1) (θStar : EuclideanSpace ℝ (Fin d))
    (q : Fin d → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun obs ↦ ‖stochOp q θ obs‖ ^ 2) (observedLaw P_X θStar q) := by
  have hmeas : Measurable fun obs ↦ ‖stochOp q θ obs‖ ^ 2 :=
    (continuous_norm.measurable.comp (measurable_stochOp q θ)).pow_const 2
  refine Integrable.of_bound hmeas.aestronglyMeasurable (stochOpNormBound q θ ^ 2) ?_
  filter_upwards [observedLaw_norm_z_le_one hnorm θStar q] with obs hobs
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_stochOp_le_of_norm_le_one q θ hobs) 2

private noncomputable def stochOpCoordFactor {d : ℕ} (q : Fin d → ℝ)
    (θ x : EuclideanSpace ℝ (Fin d)) (y : Bool) (j k : Fin d) (b : Bool) : ℝ :=
  if k = j then
    -respSign y * ((if b then x j else 0) / q j) *
      Real.exp (-(1 / 2 : ℝ) * respSign y * θ j * (if b then x j else 0))
  else
    1 + ((if b then (1 : ℝ) else 0) / q k) *
      (Real.exp (-(1 / 2 : ℝ) * respSign y * θ k * (if b then x k else 0)) - 1)

private lemma stochOp_toObservation_eq_prod {d : ℕ} (q : Fin d → ℝ)
    (θ x : EuclideanSpace ℝ (Fin d)) (y : Bool) (m : Fin d → Bool) (j : Fin d) :
    stochOp q θ (toObservation ((x, y), m)) j =
      ∏ k : Fin d, stochOpCoordFactor q θ x y j k (m k) := by
  rw [← Finset.mul_prod_erase Finset.univ
    (fun k ↦ stochOpCoordFactor q θ x y j k (m k)) (Finset.mem_univ j)]
  simp only [stochOp_apply, toObservation_def, maskVec_apply, stochOpCoordFactor, ↓reduceIte]
  congr 1
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  simp [Finset.ne_of_mem_erase hk, coordFactorHat_def]

/-- Unbiasedness of the empirical MCAR operator $\widehat{\Psi}(\theta; Y, M, Z)$ for the
population operator $\Psi(\theta)$ under the observed-data law $P^{(\theta^\star)}$. -/
theorem integral_stochOp_observedLaw {d : ℕ}
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P_X]
    (hnorm : ∀ᵐ x ∂P_X, ‖x‖ ≤ 1) {q : Fin d → ℝ}
    (hq : ∀ j, q j ∈ Set.Ioc (0 : ℝ) 1)
    (θStar θ : EuclideanSpace ℝ (Fin d)) :
    (∫ obs, stochOp q θ obs ∂(observedLaw P_X θStar q)) = popOp P_X θStar θ := by
  have hint_obs := integrable_stochOp_observedLaw hnorm θStar q θ
  rw [observedLaw_def, observedLawOfComplete_def] at hint_obs ⊢
  have hint_prod : Integrable (fun w ↦ stochOp q θ (toObservation w))
      ((completeLaw P_X θStar).prod (mcarMaskMeasure q)) :=
    (integrable_map_measure (measurable_stochOp q θ).aestronglyMeasurable
      measurable_toObservation.aemeasurable).mp hint_obs
  rw [integral_map measurable_toObservation.aemeasurable
    (measurable_stochOp q θ).aestronglyMeasurable, integral_prod _ hint_prod, popOp_def]
  refine integral_congr_ae (ae_of_all _ fun xy ↦ ?_)
  dsimp only
  ext j
  have hproj : (∫ m, stochOp q θ (toObservation (xy, m)) ∂(mcarMaskMeasure q)) j =
      ∫ m, stochOp q θ (toObservation (xy, m)) j ∂(mcarMaskMeasure q) :=
    ((euclidProjCLM d j).integral_comp_comm Integrable.of_finite).symm
  rw [hproj]
  simp_rw [stochOp_toObservation_eq_prod q θ xy.1 xy.2 _ j]
  rw [integral_mcarMaskMeasure_prod]
  have hber : ∀ k : Fin d,
      (∫ b, stochOpCoordFactor q θ xy.1 xy.2 j k b
        ∂(bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one (q k)))) =
      (if k = j then -respSign xy.2 * xy.1 j else 1) *
        Real.exp (-(1 / 2 : ℝ) * respSign xy.2 * θ k * xy.1 k) := by
    intro k
    have hqk := hq k
    have hcoe : (Set.projIcc (0 : ℝ) 1 zero_le_one (q k) : ℝ) = q k := by
      rw [Set.projIcc_of_mem zero_le_one ⟨hqk.1.le, hqk.2⟩]
    rw [integral_bernoulliMeasure]
    simp only [smul_eq_mul, hcoe, stochOpCoordFactor]
    by_cases hkj : k = j
    · subst hkj
      simp only [↓reduceIte, Bool.false_eq_true, zero_div, mul_zero, Real.exp_zero, mul_one,
        add_zero]
      have hne : q k ≠ 0 := hqk.1.ne'
      field_simp [hne]
    · simp only [hkj, ↓reduceIte, Bool.false_eq_true, zero_div, zero_mul, add_zero, mul_one,
        one_mul]
      have hne : q k ≠ 0 := hqk.1.ne'
      field_simp [hne]
      ring
  simp_rw [hber, Finset.prod_mul_distrib, ← Real.exp_sum]
  have hprod_lead : (∏ k : Fin d, if k = j then -respSign xy.2 * xy.1 j else 1) =
      -respSign xy.2 * xy.1 j := by
    rw [← Finset.mul_prod_erase Finset.univ
      (fun k : Fin d ↦ if k = j then -respSign xy.2 * xy.1 j else 1) (Finset.mem_univ j)]
    simp only [↓reduceIte]
    have h1 : (∏ k ∈ Finset.univ.erase j,
        (if k = j then -respSign xy.2 * xy.1 j else (1 : ℝ))) = 1 :=
      Finset.prod_eq_one fun k hk ↦ by simp [Finset.ne_of_mem_erase hk]
    rw [h1, mul_one]
  have hsum : (∑ k : Fin d, -(1 / 2 : ℝ) * respSign xy.2 * θ k * xy.1 k) =
      -(1 / 2 : ℝ) * respSign xy.2 * ⟪xy.1, θ⟫_ℝ := by
    rw [PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [hprod_lead, hsum, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Numerical exponential-variance inequality: for all
$t \in \mathbb{R}$ and $\gamma \ge 0$,
$$e^{2t} + \gamma (e^t - 1)^2 \le e^{2|t|} \bigl(1 + \gamma \min(|t|, 1)^2\bigr).$$ -/
private lemma exp_two_mul_add_gamma_sq_le {γ : ℝ} (hγ : 0 ≤ γ) (t : ℝ) :
    Real.exp (2 * t) + γ * (Real.exp t - 1) ^ 2 ≤
      Real.exp (2 * |t|) * (1 + γ * min |t| 1 ^ 2) := by
  have he2 : Real.exp (2 * |t|) = Real.exp |t| ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_cast
  have he1 : Real.exp (2 * t) ≤ Real.exp (2 * |t|) :=
    Real.exp_le_exp.mpr (by linarith [le_abs_self t])
  have habs_diff : |Real.exp t - 1| ≤ Real.exp |t| - 1 := by
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp ht))]
    · have hnt : 0 ≤ -t := by linarith
      rw [abs_of_neg ht, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr ht.le)), neg_sub]
      have hid : 1 - Real.exp t = Real.exp t * (Real.exp (-t) - 1) := by
        rw [mul_sub, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      rw [hid]
      exact mul_le_of_le_one_left (sub_nonneg.mpr (Real.one_le_exp hnt))
        (Real.exp_le_one_iff.mpr ht.le)
  have hmin_bound : Real.exp |t| - 1 ≤ Real.exp |t| * min |t| 1 := by
    rcases le_total |t| 1 with hle | hge
    · rw [min_eq_left hle]
      have hmul := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-|t|)) (Real.exp_pos |t|).le
      rw [mul_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, mul_neg] at hmul
      linarith
    · rw [min_eq_right hge, mul_one]; linarith
  have hsq : (Real.exp t - 1) ^ 2 ≤ (Real.exp |t| * min |t| 1) ^ 2 :=
    sq_abs (Real.exp t - 1) ▸ pow_le_pow_left₀ (abs_nonneg _) (habs_diff.trans hmin_bound) 2
  calc Real.exp (2 * t) + γ * (Real.exp t - 1) ^ 2
      ≤ Real.exp (2 * |t|) + γ * (Real.exp |t| * min |t| 1) ^ 2 :=
        add_le_add he1 (mul_le_mul_of_nonneg_left hsq hγ)
    _ = Real.exp (2 * |t|) * (1 + γ * min |t| 1 ^ 2) := by rw [he2]; ring

/-- Second-moment upper bound for the empirical MCAR operator: for every $\theta \in \Theta_R$,
under $P^{(\theta^\star)}$,
$$\mathbb{E}\bigl[\|\widehat{\Psi}(\theta)\|^2\bigr] \le e^R \, V_{\boldsymbol{q}, R}.$$ -/
theorem integral_norm_stochOp_sq_le {d : ℕ}
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P_X]
    (hnorm : ∀ᵐ x ∂P_X, ‖x‖ ≤ 1) {q : Fin d → ℝ}
    (hq : ∀ j, q j ∈ Set.Ioc (0 : ℝ) 1) {R : ℝ}
    (θStar : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :
    (∫ obs, ‖stochOp q θ obs‖ ^ 2 ∂(observedLaw P_X θStar q)) ≤
      Real.exp R * varianceProxy P_X q R := by
  have hθ_norm : ‖θ‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hθ
  have hmeas_sq : Measurable fun obs ↦ ‖stochOp q θ obs‖ ^ 2 :=
    (continuous_norm.measurable.comp (measurable_stochOp q θ)).pow_const 2
  have hint_obs := integrable_norm_stochOp_sq_observedLaw hnorm θStar q θ
  rw [observedLaw_def, observedLawOfComplete_def] at hint_obs ⊢
  have hint_prod : Integrable (fun w ↦ ‖stochOp q θ (toObservation w)‖ ^ 2)
      ((completeLaw P_X θStar).prod (mcarMaskMeasure q)) :=
    (integrable_map_measure hmeas_sq.aestronglyMeasurable
      measurable_toObservation.aemeasurable).mp hint_obs
  rw [integral_map measurable_toObservation.aemeasurable hmeas_sq.aestronglyMeasurable,
    integral_prod _ hint_prod]
  have hpx : ∀ j : Fin d,
      Integrable (fun xy : EuclideanSpace ℝ (Fin d) × Bool ↦ xy.1 j ^ 2 * coordVarFactor q R j)
        (completeLaw P_X θStar) := fun j ↦ by
    have hm_j : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ x j ^ 2 :=
      ((euclidProjCLM d j).continuous.measurable).pow_const 2
    have hp : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x j ^ 2)
        ((completeLaw P_X θStar).map Prod.fst) := by
      rw [completeLaw_map_fst]
      refine Integrable.of_bound hm_j.aestronglyMeasurable 1 ?_
      filter_upwards [hnorm] with x hx
      have hxj : |x j| ≤ 1 := (Real.norm_eq_abs (x j) ▸ PiLp.norm_apply_le x j).trans hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [abs_nonneg (x j), sq_abs (x j)]
    exact ((integrable_map_measure hm_j.aestronglyMeasurable
      measurable_fst.aemeasurable).mp hp).mul_const _
  have hint_rhs : Integrable
      (fun xy : EuclideanSpace ℝ (Fin d) × Bool ↦
        Real.exp R * ∑ j : Fin d, xy.1 j ^ 2 * coordVarFactor q R j)
      (completeLaw P_X θStar) :=
    (integrable_finsetSum _ fun j _ ↦ hpx j).const_mul _
  have hpointwise : ∀ᵐ xy ∂(completeLaw P_X θStar),
      (∫ m, ‖stochOp q θ (toObservation (xy, m))‖ ^ 2 ∂(mcarMaskMeasure q)) ≤
        Real.exp R * ∑ j : Fin d, xy.1 j ^ 2 * coordVarFactor q R j := by
    filter_upwards [completeLaw_norm_fst_le_one hnorm θStar] with ⟨x, y⟩ hxy
    dsimp only at hxy ⊢
    let T : Fin d → ℝ := fun k ↦ -(1 / 2 : ℝ) * respSign y * θ k * x k
    let S : Fin d → ℝ := fun k ↦ min |T k| 1
    have hT_abs : ∀ k : Fin d, |T k| = (1 / 2 : ℝ) * |θ k| * |x k| := fun k ↦ by
      dsimp only [T]
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_respSign, mul_one]
    have hsum_T : ∑ k : Fin d, |T k| ≤ R / 2 := by
      let uθ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun k ↦ |θ k|
      let ux : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun k ↦ |x k|
      have huθ : ‖uθ‖ = ‖θ‖ := by simp [EuclideanSpace.norm_eq, uθ]
      have hux : ‖ux‖ = ‖x‖ := by simp [EuclideanSpace.norm_eq, ux]
      have hcs : ∑ k : Fin d, |θ k| * |x k| ≤ R := by
        have hin : ∑ k : Fin d, |θ k| * |x k| = ⟪ux, uθ⟫_ℝ := by
          rw [PiLp.inner_apply]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [ux, uθ, RCLike.inner_apply, conj_trivial]
        calc ∑ k : Fin d, |θ k| * |x k| = ⟪ux, uθ⟫_ℝ := hin
          _ ≤ ‖ux‖ * ‖uθ‖ := real_inner_le_norm ux uθ
          _ = ‖x‖ * ‖θ‖ := by rw [hux, huθ]
          _ ≤ 1 * R := mul_le_mul hxy hθ_norm (norm_nonneg _) zero_le_one
          _ = R := one_mul _
      calc ∑ k : Fin d, |T k|
          = (1 / 2 : ℝ) * ∑ k : Fin d, |θ k| * |x k| := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hT_abs k]; ring
        _ ≤ (1 / 2 : ℝ) * R := mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = R / 2 := by ring
    have hS_mem : S ∈ varFeasibleSet d R :=
      ⟨fun k ↦ ⟨le_min (abs_nonneg _) zero_le_one, min_le_right _ _⟩,
        (Finset.sum_le_sum fun k _ ↦ min_le_left |T k| 1).trans hsum_T⟩
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    rw [integral_finsetSum _ fun j _ ↦ Integrable.of_finite, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp_rw [stochOp_toObservation_eq_prod q θ x y _ j, ← Finset.prod_pow]
    rw [integral_mcarMaskMeasure_prod q (fun k b ↦ stochOpCoordFactor q θ x y j k b ^ 2),
      ← Finset.mul_prod_erase Finset.univ
        (fun k : Fin d ↦ ∫ b, stochOpCoordFactor q θ x y j k b ^ 2
          ∂(bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one (q k))))
        (Finset.mem_univ j)]
    have hlead_eq : (∫ b, stochOpCoordFactor q θ x y j j b ^ 2
        ∂(bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one (q j)))) =
        (x j ^ 2 / q j) * Real.exp (2 * T j) := by
      have hqj := hq j
      have hcoe : (Set.projIcc (0 : ℝ) 1 zero_le_one (q j) : ℝ) = q j := by
        rw [Set.projIcc_of_mem zero_le_one ⟨hqj.1.le, hqj.2⟩]
      rw [integral_bernoulliMeasure]
      simp only [smul_eq_mul, hcoe, stochOpCoordFactor, ↓reduceIte, Bool.false_eq_true, zero_div,
        mul_zero, Real.exp_zero, mul_one, zero_pow (by decide : 2 ≠ 0), add_zero]
      have hsq_r : (-respSign y * (x j / q j) * Real.exp (T j)) ^ 2 =
          (x j ^ 2 / q j ^ 2) * Real.exp (2 * T j) := by
        have he : Real.exp (2 * T j) = Real.exp (T j) ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_cast
        rw [he, mul_pow, mul_pow, neg_sq, respSign_sq, one_mul, div_pow]
      change q j * (-respSign y * (x j / q j) * Real.exp (T j)) ^ 2 = _
      rw [hsq_r]
      have hne : q j ≠ 0 := hqj.1.ne'
      field_simp [hne]
    have hfactor_le : ∀ k ∈ Finset.univ.erase j,
        (∫ b, stochOpCoordFactor q θ x y j k b ^ 2
          ∂(bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one (q k)))) ≤
        Real.exp (2 * |T k| + phiProfile (q k) (S k)) := by
      intro k hk
      have hkj : k ≠ j := Finset.ne_of_mem_erase hk
      have hqk := hq k
      have hcoe : (Set.projIcc (0 : ℝ) 1 zero_le_one (q k) : ℝ) = q k := by
        rw [Set.projIcc_of_mem zero_le_one ⟨hqk.1.le, hqk.2⟩]
      rw [integral_bernoulliMeasure]
      simp only [smul_eq_mul, hcoe, stochOpCoordFactor, hkj, ↓reduceIte, Bool.false_eq_true,
        zero_div, zero_mul, add_zero, one_pow, mul_one]
      have hid : q k * (1 + 1 / q k * (Real.exp (T k) - 1)) ^ 2 + (1 - q k) =
          Real.exp (2 * T k) + (1 - q k) / q k * (Real.exp (T k) - 1) ^ 2 := by
        have he : Real.exp (2 * T k) = Real.exp (T k) ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_cast
        rw [he]
        have hne : q k ≠ 0 := hqk.1.ne'
        field_simp [hne]
        ring
      change q k * (1 + 1 / q k * (Real.exp (T k) - 1)) ^ 2 + (1 - q k) ≤ _
      rw [hid]
      have hγ : 0 ≤ (1 - q k) / q k := div_nonneg (sub_nonneg.mpr hqk.2) hqk.1.le
      have hpos_phi : 0 < 1 + (1 - q k) / q k * S k ^ 2 := by nlinarith [sq_nonneg (S k)]
      rw [Real.exp_add, phiProfile_def, Real.exp_log hpos_phi]
      exact exp_two_mul_add_gamma_sq_le hγ (T k)
    have hprod_nn : ∀ k ∈ Finset.univ.erase j,
        0 ≤ ∫ b, stochOpCoordFactor q θ x y j k b ^ 2
          ∂(bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one (q k))) :=
      fun k _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hprod_le : (∏ k ∈ Finset.univ.erase j,
        ∫ b, stochOpCoordFactor q θ x y j k b ^ 2
          ∂(bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one (q k)))) ≤
        Real.exp (∑ k ∈ Finset.univ.erase j, (2 * |T k| + phiProfile (q k) (S k))) := by
      rw [Real.exp_sum]
      gcongr with k hk
      exact hfactor_le k hk
    rw [hlead_eq]
    have hlead_le : Real.exp (2 * T j) ≤ Real.exp (2 * |T j|) :=
      Real.exp_le_exp.mpr (by linarith [le_abs_self (T j)])
    have hqj_pos : 0 < q j := (hq j).1
    have hstep1 : (x j ^ 2 / q j) * Real.exp (2 * T j) *
        (∏ k ∈ Finset.univ.erase j,
          ∫ b, stochOpCoordFactor q θ x y j k b ^ 2
            ∂(bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one (q k)))) ≤
        x j ^ 2 * Real.exp (2 * ∑ k : Fin d, |T k|) *
          ((1 / q j) * Real.exp (∑ k ∈ Finset.univ.erase j, phiProfile (q k) (S k))) := by
      calc (x j ^ 2 / q j) * Real.exp (2 * T j) *
            (∏ k ∈ Finset.univ.erase j,
              ∫ b, stochOpCoordFactor q θ x y j k b ^ 2
                ∂(bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one (q k))))
          ≤ (x j ^ 2 / q j) * Real.exp (2 * |T j|) *
              Real.exp (∑ k ∈ Finset.univ.erase j, (2 * |T k| + phiProfile (q k) (S k))) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left hlead_le (div_nonneg (sq_nonneg _) hqj_pos.le))
              hprod_le (Finset.prod_nonneg hprod_nn)
              (mul_nonneg (div_nonneg (sq_nonneg _) hqj_pos.le) (Real.exp_pos _).le)
        _ = x j ^ 2 * Real.exp (2 * ∑ k : Fin d, |T k|) *
              ((1 / q j) * Real.exp (∑ k ∈ Finset.univ.erase j, phiProfile (q k) (S k))) := by
            rw [Finset.sum_add_distrib, Real.exp_add, ← Finset.mul_sum]
            have hexp_er : Real.exp (2 * |T j|) *
                Real.exp (2 * ∑ k ∈ Finset.univ.erase j, |T k|) =
                Real.exp (2 * ∑ k : Fin d, |T k|) := by
              rw [← Real.exp_add, ← mul_add,
                Finset.add_sum_erase Finset.univ (fun k ↦ |T k|) (Finset.mem_univ j)]
            rw [← hexp_er]
            ring
    have hexp_R : Real.exp (2 * ∑ k : Fin d, |T k|) ≤ Real.exp R :=
      Real.exp_le_exp.mpr (by linarith)
    have hsup_le : (1 / q j) * Real.exp (∑ k ∈ Finset.univ.erase j, phiProfile (q k) (S k)) ≤
        coordVarFactor q R j :=
      le_csSup (bddAbove_coordVarFactor_image hq R j) ⟨S, hS_mem, rfl⟩
    refine hstep1.trans ?_
    calc x j ^ 2 * Real.exp (2 * ∑ k : Fin d, |T k|) *
          ((1 / q j) * Real.exp (∑ k ∈ Finset.univ.erase j, phiProfile (q k) (S k)))
        ≤ x j ^ 2 * Real.exp R * coordVarFactor q R j :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_R (sq_nonneg _)) hsup_le
            (mul_nonneg (div_nonneg zero_le_one hqj_pos.le) (Real.exp_pos _).le)
            (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      _ = Real.exp R * (x j ^ 2 * coordVarFactor q R j) := by ring
  refine (integral_mono_ae hint_prod.integral_prod_left hint_rhs hpointwise).trans_eq ?_
  rw [integral_const_mul, varianceProxy_def, integral_finsetSum _ fun j _ ↦ hpx j]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_mul_const]
  congr 1
  have hm_j : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ x j ^ 2 :=
    ((euclidProjCLM d j).continuous.measurable).pow_const 2
  have hmap := integral_map (μ := completeLaw P_X θStar) measurable_fst.aemeasurable
    hm_j.aestronglyMeasurable
  rw [completeLaw_map_fst] at hmap
  exact hmap.symm

end Papers.arxiv_2610_07292
