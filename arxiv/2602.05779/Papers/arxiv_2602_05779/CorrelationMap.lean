module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Dent, Jared Tanner, "How Controlling
   the Variance can Improve Training Stability of Sparsely Activated DNNs and CNNs",
   arXiv:2602.05779 (v2), https://arxiv.org/abs/2602.05779. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05779.CorrelationKernel
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Two-Input Correlation Propagation Map and Left-Derivative Bridge $R'_\phi(1^-) = \chi_1(q^*)$

This module formalizes the two-input correlation propagation map $R_\phi(\rho)$ and its
left-derivative connection $R'_\phi(1^-) = \chi_1(q^*)$ from Section 2 (`correlation_map`,
`chi_general_eq`) of Emily Dent and Jared Tanner, *"How Controlling the Variance can Improve
Training Stability of Sparsely Activated DNNs and CNNs"* (`arXiv:2602.05779v2`) under standard Lean
axioms:

1. **Normalized cross-covariance**: `inputCorrelation` ($\rho = q_{ab} / \sqrt{q_{aa} q_{bb}}$),
   self-correlation `inputCorrelation_self` ($\rho = 1$ when $q_{ab} = q_{aa} = q_{bb} > 0$), and
   Cauchy–Schwarz bound `abs_inputCorrelation_le_one` ($|\rho| \le 1$).
2. **Correlation propagation map and fixed point at $\rho = 1$**: `correlationMap` ($R_\phi(\rho)$),
   Gaussian expectation form `correlationMap_eq_integral_gaussianReal`, boundary evaluation
   `correlationMap_one` ($R_\phi(1) = V(q^*) / q^*$), and fixed-point theorem
   `correlationMap_fixedPoint_one` ($R_\phi(1) = 1$ when $V(q^*) = q^* \ne 0$).
3. **Left-derivative bridge $R'_\phi(1^-) = \chi_1(q^*)$ for piecewise-$C^1$ activations**:
   `hasDerivWithinAt_correlationMap_one` and `derivWithin_correlationMap_Iic_one` combine
   `hasDerivAt_correlationInner_Ioo` (`CorrelationKernel.lean`), dominated convergence, and
   `hasDerivWithinAt_Iic_of_tendsto_deriv` to prove $R'_\phi(1^-) = \chi_1(q^*)$ for every $q^* > 0$
   and continuous activation $\phi$ that is $C^1$ away from a finite kink set $S$ with globally
   bounded derivative. Specializations cover globally $C^1$ bounded-derivative activations
   (`hasDerivWithinAt_correlationMap_of_contDiff`), `TauCeti.Real.erf`
   (`hasDerivWithinAt_correlationMap_erf_one`), `crelu`
   (`hasDerivWithinAt_correlationMap_crelu_one`, `derivWithin_correlationMap_crelu_Iic_one`), and
   `cst` (`hasDerivWithinAt_correlationMap_cst_one`, `derivWithin_correlationMap_cst_Iic_one`).

## Main declarations

* `Papers.arxiv_2602_05779.inputCorrelation`, `Papers.arxiv_2602_05779.inputCorrelation_self`,
  `Papers.arxiv_2602_05779.abs_inputCorrelation_le_one`
* `Papers.arxiv_2602_05779.correlationMap`,
  `Papers.arxiv_2602_05779.correlationMap_eq_integral_gaussianReal`,
  `Papers.arxiv_2602_05779.correlationMap_one`,
  `Papers.arxiv_2602_05779.correlationMap_fixedPoint_one`
* `Papers.arxiv_2602_05779.hasDerivWithinAt_correlationMap_one`,
  `Papers.arxiv_2602_05779.derivWithin_correlationMap_Iic_one`,
  `Papers.arxiv_2602_05779.correlationMap_contraction_near_one_of_chiOne_lt_one`,
  `Papers.arxiv_2602_05779.correlationMap_expansion_near_one_of_one_lt_chiOne`,
  `Papers.arxiv_2602_05779.hasDerivWithinAt_correlationMap_of_contDiff`,
  `Papers.arxiv_2602_05779.hasDerivWithinAt_correlationMap_erf_one`,
  `Papers.arxiv_2602_05779.hasDerivWithinAt_correlationMap_crelu_one`,
  `Papers.arxiv_2602_05779.derivWithin_correlationMap_crelu_Iic_one`,
  `Papers.arxiv_2602_05779.hasDerivWithinAt_correlationMap_cst_one`,
  `Papers.arxiv_2602_05779.derivWithin_correlationMap_cst_Iic_one`

## Source correspondence

* Section 2 (`correlation_map`, `chi_general_eq`): `inputCorrelation`, `inputCorrelation_self`,
  `abs_inputCorrelation_le_one`, `correlationMap`, `correlationMap_fixedPoint_one`,
  `hasDerivWithinAt_correlationMap_one`, `derivWithin_correlationMap_Iic_one`,
  `correlationMap_contraction_near_one_of_chiOne_lt_one`,
  `correlationMap_expansion_near_one_of_one_lt_chiOne`,
  `hasDerivWithinAt_correlationMap_of_contDiff`, `hasDerivWithinAt_correlationMap_erf_one`,
  `hasDerivWithinAt_correlationMap_crelu_one`, `derivWithin_correlationMap_crelu_Iic_one`,
  `hasDerivWithinAt_correlationMap_cst_one`, `derivWithin_correlationMap_cst_Iic_one`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real ProbabilityTheory
open scoped Topology NNReal

namespace Papers.arxiv_2602_05779

/-- Normalized cross-covariance $\rho = q_{ab} / \sqrt{q_{aa} q_{bb}}$ between two inputs at a
given layer. -/
def inputCorrelation (qab qaa qbb : ℝ) : ℝ :=
  qab / √(qaa * qbb)

/-- Defining formula for `inputCorrelation`. -/
theorem inputCorrelation_def (qab qaa qbb : ℝ) :
    inputCorrelation qab qaa qbb = qab / √(qaa * qbb) := by
  rfl

/-- When both inputs share identical positive variance $q > 0$ and cross-covariance $q$, the
normalized correlation `inputCorrelation q q q` equals $1$. -/
@[simp]
theorem inputCorrelation_self {q : ℝ} (hq : 0 < q) :
    inputCorrelation q q q = 1 := by
  rw [inputCorrelation_def, ← sq, Real.sqrt_sq hq.le, div_self hq.ne']

/-- Under positive variances $q_{aa} > 0$, $q_{bb} > 0$ and the Cauchy–Schwarz inequality
$q_{ab}^2 \le q_{aa} q_{bb}$, the normalized correlation satisfies $|\rho| \le 1$. -/
theorem abs_inputCorrelation_le_one {qab qaa qbb : ℝ}
    (hqaa : 0 < qaa) (hqbb : 0 < qbb) (hcs : qab ^ 2 ≤ qaa * qbb) :
    |inputCorrelation qab qaa qbb| ≤ 1 := by
  have hsqrt : 0 < √(qaa * qbb) := Real.sqrt_pos.mpr (mul_pos hqaa hqbb)
  rw [inputCorrelation_def, abs_div, abs_of_pos hsqrt, div_le_one hsqrt, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hcs

/-- The two-input correlation propagation map
$R_\phi(\rho) = \frac{1}{q^*}\bigl(\sigma_w^2 \iint \phi(\sqrt{q^*}z_1)
\phi(\sqrt{q^*}(\rho z_1 + \sqrt{1-\rho^2}z_2))\gamma(dz_1)\gamma(dz_2) + \sigma_b^2\bigr)$. -/
def correlationMap (φ : ℝ → ℝ) (σwSq σbSq qStar ρ : ℝ) : ℝ :=
  (σwSq * (∫ z1 : ℝ, ∫ z2 : ℝ,
    φ (√qStar * z1) * φ (√qStar * (ρ * z1 + √(1 - ρ ^ 2) * z2)) *
      gaussianPDFReal 0 1 z1 * gaussianPDFReal 0 1 z2) + σbSq) / qStar

/-- Defining formula for `correlationMap`. -/
theorem correlationMap_def (φ : ℝ → ℝ) (σwSq σbSq qStar ρ : ℝ) :
    correlationMap φ σwSq σbSq qStar ρ =
      (σwSq * (∫ z1 : ℝ, ∫ z2 : ℝ,
        φ (√qStar * z1) * φ (√qStar * (ρ * z1 + √(1 - ρ ^ 2) * z2)) *
          gaussianPDFReal 0 1 z1 * gaussianPDFReal 0 1 z2) + σbSq) / qStar := by
  rfl

/-- Representation of `correlationMap` as an iterated expectation under `gaussianReal 0 1`. -/
theorem correlationMap_eq_integral_gaussianReal (φ : ℝ → ℝ) (σwSq σbSq qStar ρ : ℝ) :
    correlationMap φ σwSq σbSq qStar ρ =
      (σwSq * (∫ z1 : ℝ,
        (∫ z2 : ℝ, φ (√qStar * z1) * φ (√qStar * (ρ * z1 + √(1 - ρ ^ 2) * z2))
          ∂gaussianReal 0 1) ∂gaussianReal 0 1) + σbSq) / qStar := by
  rw [correlationMap_def, integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hinner : (fun z1 : ℝ ↦ ∫ z2 : ℝ,
      φ (√qStar * z1) * φ (√qStar * (ρ * z1 + √(1 - ρ ^ 2) * z2)) *
        gaussianPDFReal 0 1 z1 * gaussianPDFReal 0 1 z2) =
      fun z1 : ℝ ↦ gaussianPDFReal 0 1 z1 •
        ∫ z2 : ℝ, φ (√qStar * z1) * φ (√qStar * (ρ * z1 + √(1 - ρ ^ 2) * z2))
          ∂gaussianReal 0 1 := by
    ext z1
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [smul_eq_mul, ← MeasureTheory.integral_const_mul]
    congr 1; ext z2; ring
  rw [hinner]

/-- Evaluating the correlation map at $\rho = 1$ collapses the inner Gaussian integral to yield
$R_\phi(1) = V(q^*) / q^*$. -/
theorem correlationMap_one (φ : ℝ → ℝ) (σwSq σbSq qStar : ℝ) :
    correlationMap φ σwSq σbSq qStar 1 = varianceMap φ σwSq σbSq qStar / qStar := by
  rw [correlationMap_def, varianceMap_apply]
  have hinner : ∀ z1 : ℝ,
      (∫ z2 : ℝ, φ (√qStar * z1) * φ (√qStar * (1 * z1 + √(1 - 1 ^ 2) * z2)) *
        gaussianPDFReal 0 1 z1 * gaussianPDFReal 0 1 z2) =
        (φ (√qStar * z1)) ^ 2 * gaussianPDFReal 0 1 z1 := fun z1 ↦ by
    simp only [one_pow, sub_self, Real.sqrt_zero, zero_mul, add_zero, one_mul, ← sq]
    rw [MeasureTheory.integral_const_mul, integral_gaussianPDFReal_eq_one 0 one_ne_zero, mul_one]
  simp_rw [hinner]

/-- When $q^* \ne 0$ is a fixed point of the variance map ($V(q^*) = q^*$), $\rho = 1$ is a fixed
point of the correlation map ($R_\phi(1) = 1$). -/
theorem correlationMap_fixedPoint_one {φ : ℝ → ℝ} {σwSq σbSq qStar : ℝ} (hq : qStar ≠ 0)
    (hfp : varianceMap φ σwSq σbSq qStar = qStar) :
    correlationMap φ σwSq σbSq qStar 1 = 1 := by
  rw [correlationMap_one, hfp, div_self hq]

private lemma integrable_prod_linear_pair_gaussianReal (a b c d : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ (a + b * |p.1|) * (c + d * (|p.1| + |p.2|)))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  set μG : Measure ℝ := gaussianReal 0 1
  set μP : Measure (ℝ × ℝ) := μG.prod μG
  have h1 : Integrable (fun z : ℝ ↦ |z|) μG := TauCeti.Probability.integrable_abs_gaussianReal 0 1
  have h2 : Integrable (fun z : ℝ ↦ z ^ 2) μG := by
    have hmem := memLp_id_gaussianReal (μ := 0) (v := 1) (2 : ℝ≥0)
    simpa [Real.norm_eq_abs, sq_abs] using
      hmem.integrable_norm_rpow (by norm_num) ENNReal.coe_ne_top
  have h1_fst : Integrable (fun p : ℝ × ℝ ↦ |p.1|) μP := h1.comp_fst (ν := μG)
  have h1_snd : Integrable (fun p : ℝ × ℝ ↦ |p.2|) μP := h1.comp_snd (μ := μG)
  have h2_fst : Integrable (fun p : ℝ × ℝ ↦ |p.1| ^ 2) μP :=
    (h2.congr (ae_of_all _ fun z ↦ (sq_abs z).symm)).comp_fst (ν := μG)
  have h_cross : Integrable (fun p : ℝ × ℝ ↦ |p.1| * |p.2|) μP := h1.mul_prod h1
  have hexp :
      (fun p : ℝ × ℝ ↦ (a + b * |p.1|) * (c + d * (|p.1| + |p.2|))) =
        fun p ↦ a * c + (a * d + b * c) * |p.1| + (a * d) * |p.2| +
          (b * d) * |p.1| ^ 2 + (b * d) * (|p.1| * |p.2|) := by
    ext p; ring
  rw [hexp]
  exact ((((integrable_const (a * c)).add (h1_fst.const_mul _)).add
    (h1_snd.const_mul _)).add (h2_fst.const_mul _)).add (h_cross.const_mul _)

/-- For $q^* > 0$ and any continuous activation $\phi$ that is $C^1$ away from a finite kink set
$S$ with globally bounded derivative (`∀ x, |deriv φ x| ≤ M₁`), the left derivative of
`correlationMap` at $\rho = 1$ equals `chiOne`: $R'_\phi(1^-) = \chi_1(q^*)$. -/
theorem hasDerivWithinAt_correlationMap_one {φ : ℝ → ℝ} {σwSq σbSq qStar M₁ : ℝ}
    (hq : 0 < qStar) (S : Finset ℝ) (hc0 : Continuous φ)
    (hd : ∀ x ∉ S, DifferentiableAt ℝ φ x)
    (hc1 : ∀ x ∉ S, ContinuousAt (deriv φ) x)
    (hM1 : ∀ x, |deriv φ x| ≤ M₁) :
    HasDerivWithinAt (correlationMap φ σwSq σbSq qStar) (chiOne φ σwSq qStar) (Set.Iic 1) 1 := by
  set s := √qStar
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hq
  set K₁ := |M₁|
  have hK₁_nn : 0 ≤ K₁ := abs_nonneg M₁
  have hK₁ : ∀ x, |deriv φ x| ≤ K₁ := fun x ↦ (hM1 x).trans (le_abs_self M₁)
  set I : ℝ → ℝ := fun ρ ↦ ∫ z1 : ℝ,
    (∫ z2 : ℝ, φ (s * z1) * φ (s * (ρ * z1 + √(1 - ρ ^ 2) * z2)) ∂gaussianReal 0 1)
      ∂gaussianReal 0 1
  have hdiff_I : DifferentiableOn ℝ I (Set.Ioo (0 : ℝ) 1) := fun ρ hρ ↦
    (hasDerivAt_correlationInner_Ioo hq S hc0 hd hM1 hρ).differentiableAt.differentiableWithinAt
  have hderiv_I : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, deriv I ρ =
      qStar * ∫ z1 : ℝ, (∫ z2 : ℝ, deriv φ (s * z1) *
        deriv φ (s * (ρ * z1 + √(1 - ρ ^ 2) * z2)) ∂gaussianReal 0 1) ∂gaussianReal 0 1 :=
    fun ρ hρ ↦ (hasDerivAt_correlationInner_Ioo hq S hc0 hd hM1 hρ).deriv
  set μG : Measure ℝ := gaussianReal 0 1
  set μP : Measure (ℝ × ℝ) := μG.prod μG
  have ha1 : ∀ p : ℝ × ℝ, |φ (s * p.1)| ≤ |φ 0| + K₁ * s * |p.1| := fun p ↦ by
    have h := abs_apply_le_of_finite_deriv S hc0 hd hM1 (s * p.1)
    rw [abs_mul, abs_of_pos hs_pos] at h
    linarith
  have hI_prod : ∀ ρ : ℝ,
      I ρ = ∫ p : ℝ × ℝ, φ (s * p.1) * φ (s * (ρ * p.1 + √(1 - ρ ^ 2) * p.2)) ∂μP := by
    intro ρ
    have hm : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ φ (s * p.1) * φ (s * (ρ * p.1 + √(1 - ρ ^ 2) * p.2))) μP :=
      ((hc0.comp (continuous_const.mul continuous_fst)).mul
        (hc0.comp (continuous_const.mul ((continuous_const.mul continuous_fst).add
          (continuous_const.mul continuous_snd))))).aestronglyMeasurable
    have h1m : √(1 - ρ ^ 2) ≤ 1 := by
      rcases le_or_gt (1 - ρ ^ 2) 0 with hle | _
      · rw [Real.sqrt_eq_zero_of_nonpos hle]; exact zero_le_one
      · exact Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg ρ])
    have hpoly := integrable_prod_linear_pair_gaussianReal (|φ 0|) (K₁ * s) (|φ 0|)
      (K₁ * s * (|ρ| + 1))
    have hphi_int : Integrable
        (fun p : ℝ × ℝ ↦ φ (s * p.1) * φ (s * (ρ * p.1 + √(1 - ρ ^ 2) * p.2))) μP := by
      refine hpoly.mono' hm (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have ha2 : |φ (s * (ρ * p.1 + √(1 - ρ ^ 2) * p.2))| ≤
          |φ 0| + (K₁ * s * (|ρ| + 1)) * (|p.1| + |p.2|) := by
        have h := abs_apply_le_of_finite_deriv S hc0 hd hM1
          (s * (ρ * p.1 + √(1 - ρ ^ 2) * p.2))
        rw [abs_mul, abs_of_pos hs_pos] at h
        have htri : |ρ * p.1 + √(1 - ρ ^ 2) * p.2| ≤ (|ρ| + 1) * (|p.1| + |p.2|) := by
          have h1' : |ρ * p.1 + √(1 - ρ ^ 2) * p.2| ≤ |ρ| * |p.1| + √(1 - ρ ^ 2) * |p.2| := by
            simpa [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] using
              abs_add_le (ρ * p.1) (√(1 - ρ ^ 2) * p.2)
          have h2' : |ρ| * |p.1| + √(1 - ρ ^ 2) * |p.2| ≤ |ρ| * |p.1| + 1 * |p.2| := by gcongr
          nlinarith [abs_nonneg ρ, abs_nonneg p.1, abs_nonneg p.2]
        have hm2 := mul_le_mul_of_nonneg_left htri (mul_nonneg hK₁_nn hs_pos.le)
        linarith
      exact (mul_le_mul (ha1 p) ha2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    exact (MeasureTheory.integral_prod
      (fun p : ℝ × ℝ ↦ φ (s * p.1) * φ (s * (ρ * p.1 + √(1 - ρ ^ 2) * p.2))) hphi_int).symm
  have hcont_I : ContinuousWithinAt I (Set.Ioo (0 : ℝ) 1) 1 := by
    have hbnd_cont := integrable_prod_linear_pair_gaussianReal (|φ 0|) (K₁ * s) (|φ 0|) (K₁ * s * 2)
    have hcont_prod := MeasureTheory.continuousWithinAt_of_dominated
      (F := fun ρ (p : ℝ × ℝ) ↦ φ (s * p.1) * φ (s * (ρ * p.1 + √(1 - ρ ^ 2) * p.2)))
      (x₀ := (1 : ℝ)) (s := Set.Ioo (0 : ℝ) 1) (μ := μP)
      (Filter.Eventually.of_forall fun ρ ↦
        ((hc0.comp (continuous_const.mul continuous_fst)).mul
          (hc0.comp (continuous_const.mul ((continuous_const.mul continuous_fst).add
            (continuous_const.mul continuous_snd))))).aestronglyMeasurable)
      (by
        filter_upwards [self_mem_nhdsWithin] with ρ hρ
        refine ae_of_all _ fun p ↦ ?_
        rw [Real.norm_eq_abs, abs_mul]
        have ha2 : |φ (s * (ρ * p.1 + √(1 - ρ ^ 2) * p.2))| ≤
            |φ 0| + K₁ * s * 2 * (|p.1| + |p.2|) := by
          have h := abs_apply_le_of_finite_deriv S hc0 hd hM1
            (s * (ρ * p.1 + √(1 - ρ ^ 2) * p.2))
          rw [abs_mul, abs_of_pos hs_pos] at h
          have hρ_le : |ρ| ≤ 1 := (abs_lt.mpr ⟨by linarith [hρ.1], hρ.2⟩).le
          have hsq_le : √(1 - ρ ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [hρ.1, hρ.2])
          have htri : |ρ * p.1 + √(1 - ρ ^ 2) * p.2| ≤ 2 * (|p.1| + |p.2|) := by
            have h1' : |ρ * p.1 + √(1 - ρ ^ 2) * p.2| ≤ |ρ| * |p.1| + √(1 - ρ ^ 2) * |p.2| := by
              simpa [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] using
                abs_add_le (ρ * p.1) (√(1 - ρ ^ 2) * p.2)
            have h2' : |ρ| * |p.1| + √(1 - ρ ^ 2) * |p.2| ≤ 1 * |p.1| + 1 * |p.2| := by gcongr
            linarith [abs_nonneg p.1, abs_nonneg p.2]
          have hm2 := mul_le_mul_of_nonneg_left htri (mul_nonneg hK₁_nn hs_pos.le)
          linarith
        exact (mul_le_mul (ha1 p) ha2 (abs_nonneg _) (by positivity)).trans_eq (by ring))
      hbnd_cont (ae_of_all _ fun p ↦ Continuous.continuousWithinAt (by fun_prop))
    simpa only [← hI_prod] using hcont_prod
  have hderiv_lim : Tendsto (fun ρ : ℝ ↦ deriv I ρ) (𝓝[<] (1 : ℝ))
      (𝓝 (qStar * ∫ z1 : ℝ, (deriv φ (s * z1)) ^ 2 ∂μG)) := by
    set S₁ : Set ℝ := ↑(S.image (· / s))
    have hS₁_null : μG S₁ = 0 :=
      ProbabilityTheory.gaussianReal_absolutelyContinuous 0 one_ne_zero
        ((S.image (· / s)).finite_toSet.measure_zero volume)
    have hprod_null : μP (S₁ ×ˢ Set.univ) = 0 := by
      rw [MeasureTheory.Measure.prod_prod, hS₁_null, zero_mul]
    have hae_not_mem : ∀ᵐ p : ℝ × ℝ ∂μP, p.1 ∉ S₁ := by
      refine ae_iff.mpr ?_
      have heq : {p : ℝ × ℝ | ¬ p.1 ∉ S₁} = S₁ ×ˢ Set.univ := by ext p; simp
      rw [heq]
      exact hprod_null
    set D : ℝ → ℝ × ℝ → ℝ := fun ρ p ↦
      deriv φ (s * p.1) * deriv φ (s * (ρ * p.1 + √(1 - ρ ^ 2) * p.2))
    have hD_meas : ∀ ρ : ℝ, AEStronglyMeasurable (D ρ) μP := fun ρ ↦
      (((measurable_deriv φ).comp (measurable_const.mul measurable_fst)).mul
        ((measurable_deriv φ).comp (measurable_const.mul
          ((measurable_const.mul measurable_fst).add
            (measurable_const.mul measurable_snd))))).aestronglyMeasurable
    have hD_lim : Tendsto (fun ρ : ℝ ↦ ∫ p : ℝ × ℝ, D ρ p ∂μP) (𝓝[<] (1 : ℝ))
        (𝓝 (∫ p : ℝ × ℝ, (deriv φ (s * p.1)) ^ 2 ∂μP)) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ K₁ ^ 2)
        (Filter.Eventually.of_forall hD_meas)
        (Filter.Eventually.of_forall fun _ ↦ ae_of_all _ fun p ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul (hK₁ _) (hK₁ _) (abs_nonneg _) hK₁_nn).trans_eq (sq K₁).symm)
        (integrable_const _) ?_
      filter_upwards [hae_not_mem] with p hp
      have hs_not : s * p.1 ∉ S := fun hmem ↦ hp (Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨s * p.1, hmem, mul_div_cancel_left₀ p.1 hs_pos.ne'⟩))
      have hc_at : ContinuousAt (deriv φ) (s * p.1) := hc1 _ hs_not
      have harg_cont : Continuous fun ρ : ℝ ↦ s * (ρ * p.1 + √(1 - ρ ^ 2) * p.2) := by fun_prop
      have harg_val : s * ((1 : ℝ) * p.1 + √(1 - (1 : ℝ) ^ 2) * p.2) = s * p.1 := by simp
      have harg_lim : Tendsto (fun ρ : ℝ ↦ s * (ρ * p.1 + √(1 - ρ ^ 2) * p.2))
          (𝓝[<] (1 : ℝ)) (𝓝 (s * p.1)) :=
        tendsto_nhdsWithin_of_tendsto_nhds
          (harg_val ▸ (harg_cont.continuousAt (x := (1 : ℝ))).tendsto)
      have hmul_lim := (hc_at.tendsto.comp harg_lim).const_mul (deriv φ (s * p.1))
      simpa [D, ← sq] using hmul_lim
    have hD_eq_Ioo : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
        (∫ p : ℝ × ℝ, D ρ p ∂μP) =
          ∫ z1 : ℝ, (∫ z2 : ℝ, D ρ (z1, z2) ∂μG) ∂μG := fun ρ _ ↦ by
      refine MeasureTheory.integral_prod (D ρ) ?_
      refine (integrable_const (K₁ ^ 2)).mono' (hD_meas ρ) (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hK₁ _) (hK₁ _) (abs_nonneg _) hK₁_nn).trans_eq (sq K₁).symm
    have hRHS_eq : (∫ p : ℝ × ℝ, (deriv φ (s * p.1)) ^ 2 ∂μP) =
        ∫ z1 : ℝ, (deriv φ (s * z1)) ^ 2 ∂μG := by
      have hint : Integrable (fun p : ℝ × ℝ ↦ (deriv φ (s * p.1)) ^ 2) μP := by
        have hm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (deriv φ (s * p.1)) ^ 2) μP :=
          (((measurable_deriv φ).comp (measurable_const.mul measurable_fst)).pow_const
            2).aestronglyMeasurable
        refine (integrable_const (K₁ ^ 2)).mono' hm (ae_of_all _ fun p ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hK₁ _) 2
      rw [MeasureTheory.integral_prod _ hint]
      simp [MeasureTheory.integral_const, Measure.real_def]
    rw [hRHS_eq] at hD_lim
    refine (hD_lim.const_mul qStar).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ hρ
    rw [hD_eq_Ioo ρ hρ, ← hderiv_I ρ hρ]
  have hI_within := hasDerivWithinAt_Iic_of_tendsto_deriv hdiff_I hcont_I
    (Ioo_mem_nhdsLT zero_lt_one) hderiv_lim
  have hcorr_eq : correlationMap φ σwSq σbSq qStar =
      fun ρ ↦ (σwSq * I ρ + σbSq) / qStar :=
    funext fun ρ ↦ correlationMap_eq_integral_gaussianReal φ σwSq σbSq qStar ρ
  rw [hcorr_eq]
  have hscaled := ((hI_within.const_mul σwSq).add_const σbSq).div_const qStar
  refine hscaled.congr_deriv ?_
  rw [chiOne_eq_integral_gaussianReal]
  simp only [s, μG]
  field_simp [hq.ne']

/-- Left-derivative evaluation
`derivWithin (correlationMap φ σwSq σbSq qStar) (Set.Iic 1) 1 = chiOne φ σwSq qStar`
for $q^* > 0$ and continuous piecewise-$C^1$ activations with bounded derivative. -/
theorem derivWithin_correlationMap_Iic_one {φ : ℝ → ℝ} {σwSq σbSq qStar M₁ : ℝ}
    (hq : 0 < qStar) (S : Finset ℝ) (hc0 : Continuous φ)
    (hd : ∀ x ∉ S, DifferentiableAt ℝ φ x)
    (hc1 : ∀ x ∉ S, ContinuousAt (deriv φ) x)
    (hM1 : ∀ x, |deriv φ x| ≤ M₁) :
    derivWithin (correlationMap φ σwSq σbSq qStar) (Set.Iic 1) 1 = chiOne φ σwSq qStar :=
  (hasDerivWithinAt_correlationMap_one hq S hc0 hd hc1 hM1).derivWithin (uniqueDiffWithinAt_Iic 1)

/-- Local correlation contraction toward $1$ when $0 < \chi_1(q^*) < 1$ (`main.tex:232`): under
the hypotheses of `hasDerivWithinAt_correlationMap_one` and $V(q^*) = q^*$, there exists
$\delta > 0$ such that for all $\rho \in (1 - \delta, 1)$,
$\rho < R_\phi(\rho) < 1$ (`correlationMap φ σwSq σbSq qStar ρ ∈ Set.Ioo ρ 1`). -/
theorem correlationMap_contraction_near_one_of_chiOne_lt_one {φ : ℝ → ℝ} {σwSq σbSq qStar M₁ : ℝ}
    (hq : 0 < qStar) (S : Finset ℝ) (hc0 : Continuous φ)
    (hd : ∀ x ∉ S, DifferentiableAt ℝ φ x)
    (hc1 : ∀ x ∉ S, ContinuousAt (deriv φ) x)
    (hM1 : ∀ x, |deriv φ x| ≤ M₁)
    (hfp : varianceMap φ σwSq σbSq qStar = qStar)
    (hχ0 : 0 < chiOne φ σwSq qStar) (hχ1 : chiOne φ σwSq qStar < 1) :
    ∃ δ > 0, ∀ ρ ∈ Set.Ioo (1 - δ) 1,
      correlationMap φ σwSq σbSq qStar ρ ∈ Set.Ioo ρ 1 := by
  set R : ℝ → ℝ := correlationMap φ σwSq σbSq qStar
  have hR1 : R 1 = 1 := correlationMap_fixedPoint_one hq.ne' hfp
  have hslope : Tendsto (slope R 1) (𝓝[<] (1 : ℝ)) (𝓝 (chiOne φ σwSq qStar)) := by
    have hd := hasDerivWithinAt_iff_tendsto_slope.mp
      (hasDerivWithinAt_correlationMap_one (σwSq := σwSq) (σbSq := σbSq) hq S hc0 hd hc1 hM1)
    rwa [Iic_sdiff_right] at hd
  rcases mem_nhdsLT_iff_exists_Ioo_subset.mp (hslope (Ioo_mem_nhds hχ0 hχ1)) with
    ⟨a, ha_lt, ha_sub⟩
  refine ⟨1 - a, sub_pos.mpr ha_lt, fun ρ hρ ↦ ?_⟩
  have hmem : ρ ∈ Set.Ioo a 1 := ⟨by linarith [hρ.1], hρ.2⟩
  have hsl := ha_sub hmem
  rw [Set.mem_preimage, slope_def_field, hR1] at hsl
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have hsl_eq : (R ρ - 1) / (ρ - 1) = (1 - R ρ) / (1 - ρ) := by
    rw [← neg_div_neg_eq, neg_sub, neg_sub]
  rw [hsl_eq] at hsl
  have hlt1 : 1 - R ρ < 1 - ρ := (div_lt_one h1ρ).mp hsl.2
  have hpos : 0 < 1 - R ρ := (div_pos_iff_of_pos_right h1ρ).mp hsl.1
  exact ⟨by linarith, by linarith⟩

/-- Local correlation separation away from $1$ when $\chi_1(q^*) > 1$ (`main.tex:232`): under the
hypotheses of `hasDerivWithinAt_correlationMap_one` and $V(q^*) = q^*$, there exists
$\delta > 0$ such that for all $\rho \in (1 - \delta, 1)$, $R_\phi(\rho) < \rho$. -/
theorem correlationMap_expansion_near_one_of_one_lt_chiOne {φ : ℝ → ℝ} {σwSq σbSq qStar M₁ : ℝ}
    (hq : 0 < qStar) (S : Finset ℝ) (hc0 : Continuous φ)
    (hd : ∀ x ∉ S, DifferentiableAt ℝ φ x)
    (hc1 : ∀ x ∉ S, ContinuousAt (deriv φ) x)
    (hM1 : ∀ x, |deriv φ x| ≤ M₁)
    (hfp : varianceMap φ σwSq σbSq qStar = qStar)
    (hχ1 : 1 < chiOne φ σwSq qStar) :
    ∃ δ > 0, ∀ ρ ∈ Set.Ioo (1 - δ) 1, correlationMap φ σwSq σbSq qStar ρ < ρ := by
  set R : ℝ → ℝ := correlationMap φ σwSq σbSq qStar
  have hR1 : R 1 = 1 := correlationMap_fixedPoint_one hq.ne' hfp
  have hslope : Tendsto (slope R 1) (𝓝[<] (1 : ℝ)) (𝓝 (chiOne φ σwSq qStar)) := by
    have hd := hasDerivWithinAt_iff_tendsto_slope.mp
      (hasDerivWithinAt_correlationMap_one (σwSq := σwSq) (σbSq := σbSq) hq S hc0 hd hc1 hM1)
    rwa [Iic_sdiff_right] at hd
  rcases mem_nhdsLT_iff_exists_Ioo_subset.mp (hslope (Ioi_mem_nhds hχ1)) with
    ⟨a, ha_lt, ha_sub⟩
  refine ⟨1 - a, sub_pos.mpr ha_lt, fun ρ hρ ↦ ?_⟩
  have hmem : ρ ∈ Set.Ioo a 1 := ⟨by linarith [hρ.1], hρ.2⟩
  have hsl := ha_sub hmem
  rw [Set.mem_preimage, Set.mem_Ioi, slope_def_field, hR1] at hsl
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have hsl_eq : (R ρ - 1) / (ρ - 1) = (1 - R ρ) / (1 - ρ) := by
    rw [← neg_div_neg_eq, neg_sub, neg_sub]
  rw [hsl_eq] at hsl
  have hlt : 1 - ρ < 1 - R ρ := (one_lt_div h1ρ).mp hsl
  linarith

/-- Specialization of `hasDerivWithinAt_correlationMap_one` to globally $C^1$ activations
(`ContDiff ℝ 1`) with bounded first derivative. -/
theorem hasDerivWithinAt_correlationMap_of_contDiff {φ : ℝ → ℝ} {σwSq σbSq qStar M₁ : ℝ}
    (hq : 0 < qStar) (hφ : ContDiff ℝ 1 φ) (hM1 : ∀ x, |deriv φ x| ≤ M₁) :
    HasDerivWithinAt (correlationMap φ σwSq σbSq qStar) (chiOne φ σwSq qStar) (Set.Iic 1) 1 :=
  hasDerivWithinAt_correlationMap_one hq ∅ hφ.continuous
    (fun x _ ↦ hφ.differentiable (by simp) x)
    (fun x _ ↦ (hφ.continuous_deriv le_rfl).continuousAt) hM1

/-! ### Specializations to `TauCeti.Real.erf`, `crelu`, and `cst` -/

/-- Concrete specialization of `hasDerivWithinAt_correlationMap_one` to the smooth sigmoidal
activation `TauCeti.Real.erf`: for every $q^* > 0$, the left derivative of `correlationMap` at
$\rho = 1$ equals `chiOne TauCeti.Real.erf σwSq qStar`. -/
theorem hasDerivWithinAt_correlationMap_erf_one {σwSq σbSq qStar : ℝ} (hq : 0 < qStar) :
    HasDerivWithinAt (correlationMap TauCeti.Real.erf σwSq σbSq qStar)
      (chiOne TauCeti.Real.erf σwSq qStar) (Set.Iic 1) 1 := by
  have hderiv1 : deriv TauCeti.Real.erf = fun x ↦ (2 / √Real.pi) * Real.exp (-x ^ 2) :=
    funext fun x ↦ (TauCeti.Real.hasDerivAt_erf x).deriv
  have hcont1 : ContDiff ℝ 1 TauCeti.Real.erf :=
    contDiff_one_iff_deriv.mpr ⟨fun x ↦ (TauCeti.Real.hasDerivAt_erf x).differentiableAt,
      hderiv1 ▸ by fun_prop⟩
  refine hasDerivWithinAt_correlationMap_of_contDiff hq hcont1 (M₁ := 2 / √Real.pi) fun x ↦ ?_
  rw [hderiv1, abs_mul, abs_of_pos (by positivity), abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left
    (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])) (by positivity)).trans_eq (mul_one _)

private lemma abs_deriv_le_of_lipschitz {φ : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hlip : ∀ x y, |φ x - φ y| ≤ M * |x - y|) (x : ℝ) :
    |deriv φ x| ≤ M := by
  by_cases hdiff : DifferentiableAt ℝ φ x
  · have htend := hdiff.hasDerivAt.tendsto_slope_zero.abs
    refine le_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
    rw [smul_eq_mul, abs_mul, abs_inv]
    exact (mul_le_mul_of_nonneg_left (hlip (x + t) x) (inv_nonneg.mpr (abs_nonneg t))).trans_eq
      (by rw [add_sub_cancel_left]; field_simp [abs_ne_zero.mpr ht])
  · rw [deriv_zero_of_not_differentiableAt hdiff, abs_zero]
    exact hM

private lemma abs_crelu_sub_crelu_le {τ m : ℝ} (hm : 0 ≤ m) (x y : ℝ) :
    |crelu τ m x - crelu τ m y| ≤ 1 * |x - y| := by
  rw [one_mul, crelu_eq_min_max hm, crelu_eq_min_max hm]
  have hmin : ∀ a b : ℝ, |min a m - min b m| ≤ |a - b| := fun a b ↦ by
    rcases le_total a m with ha | ha <;> rcases le_total b m with hb | hb <;>
      simp only [min_eq_left, min_eq_right, ha, hb] <;> rw [abs_le] <;>
      constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  have hmax : ∀ a b : ℝ, |max a 0 - max b 0| ≤ |a - b| := fun a b ↦ by
    rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb <;>
      simp only [max_eq_left, max_eq_right, ha, hb] <;> rw [abs_le] <;>
      constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  calc
    |min (max (x - τ) 0) m - min (max (y - τ) 0) m|
      ≤ |max (x - τ) 0 - max (y - τ) 0| := hmin _ _
    _ ≤ |(x - τ) - (y - τ)| := hmax _ _
    _ = |x - y| := by ring_nf

private lemma abs_cst_sub_cst_le {τ m : ℝ} (hτ : 0 ≤ τ) (hm : 0 ≤ m) (x y : ℝ) :
    |cst τ m x - cst τ m y| ≤ 1 * |x - y| := by
  rw [one_mul, cst_eq_crelu_sub_crelu_neg hτ hm, cst_eq_crelu_sub_crelu_neg hτ hm]
  have hcrelu_le_id : ∀ u : ℝ, 0 ≤ u → crelu τ m u ≤ u := fun u hu ↦ by
    rcases le_or_gt u τ with hut | hut
    · rw [crelu_of_le hm hut]; exact hu
    · rw [crelu_eq_min_max hm]
      exact (min_le_left _ _).trans (max_le (by linarith) hu)
  rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
  · have hx0 : crelu τ m x = 0 := crelu_of_le hm (hx.trans hτ)
    have hy0 : crelu τ m y = 0 := crelu_of_le hm (hy.trans hτ)
    rw [hx0, hy0, zero_sub, zero_sub, neg_sub_neg]
    have h := @abs_crelu_sub_crelu_le τ m hm (-y) (-x)
    rw [one_mul, neg_sub_neg] at h
    simpa [abs_sub_comm] using h
  · have hx0 : crelu τ m x = 0 := crelu_of_le hm (hx.trans hτ)
    have hy0 : crelu τ m (-y) = 0 := crelu_of_le hm (by linarith)
    rw [hx0, hy0, zero_sub, sub_zero, show -crelu τ m (-x) - crelu τ m y =
        -(crelu τ m (-x) + crelu τ m y) by ring, abs_neg,
      abs_of_nonneg (add_nonneg (crelu_nonneg hm _) (crelu_nonneg hm _)),
      abs_of_nonpos (by linarith : x - y ≤ 0), neg_sub]
    linarith [hcrelu_le_id (-x) (by linarith), hcrelu_le_id y hy]
  · have hx0 : crelu τ m (-x) = 0 := crelu_of_le hm (by linarith)
    have hy0 : crelu τ m y = 0 := crelu_of_le hm (hy.trans hτ)
    rw [hx0, hy0, sub_zero, zero_sub, sub_neg_eq_add,
      abs_of_nonneg (add_nonneg (crelu_nonneg hm _) (crelu_nonneg hm _)),
      abs_of_nonneg (by linarith : 0 ≤ x - y)]
    linarith [hcrelu_le_id x hx, hcrelu_le_id (-y) (by linarith)]
  · have hx0 : crelu τ m (-x) = 0 := crelu_of_le hm (by linarith)
    have hy0 : crelu τ m (-y) = 0 := crelu_of_le hm (by linarith)
    rw [hx0, hy0, sub_zero, sub_zero]
    simpa [one_mul] using @abs_crelu_sub_crelu_le τ m hm x y

/-- Specialization of `hasDerivWithinAt_correlationMap_one` to $\mathrm{CReLU}_{\tau,m}$
($m \ge 0$, $q^* > 0$), establishing Eq. `\eqref{chi_general_eq}` ($R'_{\mathrm{CReLU}}(1^-) =
\chi_{1,\mathrm{CReLU}}(q^*)$). -/
theorem hasDerivWithinAt_correlationMap_crelu_one {τ m σwSq σbSq qStar : ℝ}
    (hm : 0 ≤ m) (hq : 0 < qStar) :
    HasDerivWithinAt (correlationMap (crelu τ m) σwSq σbSq qStar)
      (chiOne (crelu τ m) σwSq qStar) (Set.Iic 1) 1 := by
  refine hasDerivWithinAt_correlationMap_one hq {τ, τ + m} (continuous_crelu hm)
    (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    (abs_deriv_le_of_lipschitz zero_le_one (abs_crelu_sub_crelu_le hm))
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    rcases lt_or_gt_of_ne hx.1 with hlt | hgt
    · exact (hasDerivAt_crelu_of_lt hlt).differentiableAt
    · rcases lt_or_gt_of_ne hx.2 with hlt2 | hgt2
      · exact (hasDerivAt_crelu_of_mem_Ioo hgt hlt2).differentiableAt
      · exact (hasDerivAt_crelu_of_gt hm hgt2).differentiableAt
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    rcases lt_or_gt_of_ne hx.1 with hlt | hgt
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [Iio_mem_nhds hlt] with y hy
      exact (deriv_crelu_of_lt hy).symm
    · rcases lt_or_gt_of_ne hx.2 with hlt2 | hgt2
      · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
        filter_upwards [Ioo_mem_nhds hgt hlt2] with y hy
        exact (deriv_crelu_of_mem_Ioo hy.1 hy.2).symm
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [Ioi_mem_nhds hgt2] with y hy
        exact (deriv_crelu_of_gt hm hy).symm

/-- Left-derivative evaluation
`derivWithin (correlationMap (crelu τ m) σwSq σbSq qStar) (Set.Iic 1) 1 =
chiOne (crelu τ m) σwSq qStar` for $m \ge 0$ and $q^* > 0$. -/
theorem derivWithin_correlationMap_crelu_Iic_one {τ m σwSq σbSq qStar : ℝ}
    (hm : 0 ≤ m) (hq : 0 < qStar) :
    derivWithin (correlationMap (crelu τ m) σwSq σbSq qStar) (Set.Iic 1) 1 =
      chiOne (crelu τ m) σwSq qStar :=
  (hasDerivWithinAt_correlationMap_crelu_one hm hq).derivWithin (uniqueDiffWithinAt_Iic 1)

/-- Specialization of `hasDerivWithinAt_correlationMap_one` to $\mathrm{CST}_{\tau,m}$
($\tau \ge 0$, $m \ge 0$, $q^* > 0$), establishing Eq. `\eqref{chi_general_eq}`
($R'_{\mathrm{CST}}(1^-) = \chi_{1,\mathrm{CST}}(q^*)$). -/
theorem hasDerivWithinAt_correlationMap_cst_one {τ m σwSq σbSq qStar : ℝ}
    (hτ : 0 ≤ τ) (hm : 0 ≤ m) (hq : 0 < qStar) :
    HasDerivWithinAt (correlationMap (cst τ m) σwSq σbSq qStar)
      (chiOne (cst τ m) σwSq qStar) (Set.Iic 1) 1 := by
  refine hasDerivWithinAt_correlationMap_one hq {-(τ + m), -τ, τ, τ + m}
    (continuous_cst hτ hm) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    (abs_deriv_le_of_lipschitz zero_le_one (abs_cst_sub_cst_le hτ hm))
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    rcases lt_or_gt_of_ne hx.1 with h1 | h1
    · exact (hasDerivAt_cst_of_abs_gt hτ hm (lt_abs.mpr (Or.inr (by linarith)))).differentiableAt
    · rcases lt_or_gt_of_ne hx.2.1 with h2 | h2
      · exact (hasDerivAt_cst_of_mem_Ioo_neg hτ h1 h2).differentiableAt
      · rcases lt_or_gt_of_ne hx.2.2.1 with h3 | h3
        · exact (hasDerivAt_cst_of_abs_lt (abs_lt.mpr ⟨h2, h3⟩)).differentiableAt
        · rcases lt_or_gt_of_ne hx.2.2.2 with h4 | h4
          · exact (hasDerivAt_cst_of_mem_Ioo_pos hτ h3 h4).differentiableAt
          · exact (hasDerivAt_cst_of_abs_gt hτ hm (lt_abs.mpr (Or.inl h4))).differentiableAt
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    rcases lt_or_gt_of_ne hx.1 with h1 | h1
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [Iio_mem_nhds h1] with y hy
      exact (deriv_cst_of_abs_gt hτ hm (lt_abs.mpr (Or.inr (lt_neg.mpr (Set.mem_Iio.mp hy))))).symm
    · rcases lt_or_gt_of_ne hx.2.1 with h2 | h2
      · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
        filter_upwards [Ioo_mem_nhds h1 h2] with y hy
        exact (deriv_cst_of_mem_Ioo_neg hτ hy.1 hy.2).symm
      · rcases lt_or_gt_of_ne hx.2.2.1 with h3 | h3
        · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
          filter_upwards [Ioo_mem_nhds h2 h3] with y hy
          exact (deriv_cst_of_abs_lt (abs_lt.mpr hy)).symm
        · rcases lt_or_gt_of_ne hx.2.2.2 with h4 | h4
          · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
            filter_upwards [Ioo_mem_nhds h3 h4] with y hy
            exact (deriv_cst_of_mem_Ioo_pos hτ hy.1 hy.2).symm
          · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
            filter_upwards [Ioi_mem_nhds h4] with y hy
            exact (deriv_cst_of_abs_gt hτ hm (lt_abs.mpr (Or.inl hy))).symm

/-- Left-derivative evaluation
`derivWithin (correlationMap (cst τ m) σwSq σbSq qStar) (Set.Iic 1) 1 =
chiOne (cst τ m) σwSq qStar` for $\tau \ge 0$, $m \ge 0$, and $q^* > 0$. -/
theorem derivWithin_correlationMap_cst_Iic_one {τ m σwSq σbSq qStar : ℝ}
    (hτ : 0 ≤ τ) (hm : 0 ≤ m) (hq : 0 < qStar) :
    derivWithin (correlationMap (cst τ m) σwSq σbSq qStar) (Set.Iic 1) 1 =
      chiOne (cst τ m) σwSq qStar :=
  (hasDerivWithinAt_correlationMap_cst_one hτ hm hq).derivWithin (uniqueDiffWithinAt_Iic 1)

end Papers.arxiv_2602_05779

end

end
