module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weinan Wang, "The entropy production is not
   always monotone for the Kac equation", arXiv:2609.06290v1,
   https://arxiv.org/abs/2609.06290. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06290.Asymptotics
public import Papers.arxiv_2609_06290.BoundedSignCascade
public import Papers.arxiv_2609_06290.EntropyDerivative

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Main Non-Monotonicity Theorem (`thm:main`) and Higher Entropy Derivatives (`cor:higher`)

Assembles Theorem 1.1 (`thm:main`, `eq:main`), its unit-second-moment rescaled counterexamples in
`SchwartzMap ℝ ℝ`, the refutation of McKean's universal entropy-production monotonicity conjecture
(`eq:conjecture`), and Corollary 5.2 (`cor:higher`, `eq:initial-higher`) establishing higher-order
alternating-sign violations of entropy derivatives along the Kac flow (both at positive times along
the two-temperature trajectory and at time zero for unit-second-moment initial data).

## Main declarations

- `kacEntropyProdDeriv_kacFlow_zero_eq`: exact decomposition
  $\dot{D}(f_R) = -4p^2(1-p)^2 \int A_R^2/f_R + 2p(1-p) \int A_R L_R$.
- `kacEntropyProdDeriv_asymptotic`, `kacEntropyProdDeriv_isBigO`,
  `kacEntropyProdDeriv_asymptotic_isKacMildSolution`: Theorem 1.1 (`thm:main`, `eq:main`).
- `kacEntropyProdDeriv_pos_eventually`, `kacEntropyProd_strictMonoOn_of_pos_deriv`,
  `kacEntropyProd_strictMonoOn_of_lt_half`, `kacEntropyProd_strictMonoOn_isKacMildSolution`,
  `kacEntropyProdDeriv_neg_eventually`, `kacEntropyProdDeriv_neg_isKacMildSolution`: sign and
  local monotonicity assertions of Theorem 1.1.
- `exists_unitSecondMoment_counterexample`, `not_mckean_entropyProd_monotone`,
  `not_mckean_entropyProd_monotone_unitSecondMoment`: unit-second-moment rescaled counterexamples
  and refutation of McKean's conjecture (`eq:conjecture`).
- `shannonDiffEntropy_kacFlow_bounds`, `shannonDiffEntropy_kacFlow_bounded`,
  `shannonDiffEntropy_kacFlow_iteratedDerivWithin_two_zero`,
  `exists_pos_entropy_higherDeriv_violation`,
  `exists_pos_entropy_higherDeriv_violation_isKacMildSolution`,
  `exists_unitSecondMoment_initial_higherDeriv_violation`,
  `not_mckean_higher_entropy_alternating`: Corollary 5.2 (`cor:higher`, `eq:initial-higher`).

## Source correspondence

- `main0905.tex` (`arXiv:2609.06290v1`): Theorem 1.1 (`thm:main`,
  `eq:main`, lines 110–133 & 550–566) and Corollary 5.2 (`cor:higher`, `eq:initial-higher`,
  lines 134–142 & 598–644).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_06290

open Asymptotics Filter InformationTheory MeasureTheory Real Set
open scoped ContDiff NNReal Topology

private abbrev μθ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * π))

private theorem finite_μθ : IsFiniteMeasure μθ := ⟨by
  rw [Measure.restrict_apply .univ, univ_inter, Real.volume_Ioc]
  exact ENNReal.ofReal_lt_top⟩

/-! ### 1. Theorem 1.1 (`thm:main`): asymptotic formula and monotonicity signs -/

/-- Exact decomposition of $\dot{D}(f_R)$ (Proof of Theorem 1.1, lines 553–554):
$$\dot{D}(f_R) = -4p^2(1-p)^2 \int_{\mathbb{R}} \frac{A_R^2}{f_R}\,dv
  + 2p(1-p) \int_{\mathbb{R}} A_R L_R\,dv.$$ -/
theorem kacEntropyProdDeriv_kacFlow_zero_eq {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 < p) (hp1 : p < 1) :
    kacEntropyProdDeriv (kacFlow p R hR) 0 =
      -4 * p ^ 2 * (1 - p) ^ 2 *
          (∫ v : ℝ, collisionProfile R v ^ 2 / twoTempMixture p R v) +
        2 * p * (1 - p) *
          (∫ v : ℝ, collisionProfile R v * kacLOp (twoTempMixture p R) v) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  rw [kacEntropyProdDeriv_kacFlow_zero hR hp0 hp1.le]
  have h1 : (fun v : ℝ ↦ kacCollision (twoTempMixture p R) (twoTempMixture p R) v ^ 2 /
      twoTempMixture p R v) =
      fun v ↦ (4 * p ^ 2 * (1 - p) ^ 2) *
        (collisionProfile R v ^ 2 / twoTempMixture p R v) := funext fun v ↦ by
    rw [kacCollision_twoTempMixture p hR0 v]; ring
  have h2 : (fun v : ℝ ↦ kacCollision (twoTempMixture p R) (twoTempMixture p R) v *
      kacLOp (twoTempMixture p R) v) =
      fun v ↦ (2 * p * (1 - p)) *
        (collisionProfile R v * kacLOp (twoTempMixture p R) v) := funext fun v ↦ by
    rw [kacCollision_twoTempMixture p hR0 v]; ring
  rw [h1, h2, integral_const_mul, integral_const_mul]
  ring

private theorem integral_abs_collisionProfile_mul_psiMix_le {p R : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hR : 1 ≤ R) :
    |∫ v : ℝ, collisionProfile R v * psiMix p R v| ≤
      2 * Real.log (1 + mixRatio p * Real.sqrt R) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  let C : ℝ := Real.log (1 + mixRatio p * Real.sqrt R)
  have hC : 0 ≤ C := Real.log_nonneg (by
    linarith [mul_nonneg (mixRatio_nonneg hp0 hp1.le) (Real.sqrt_nonneg R)])
  have hdom : Integrable (fun v : ℝ ↦ C * (avgGaussian R v +
      (1 / 2 : ℝ) * isotropicGaussianPDF 1 v + (1 / 2 : ℝ) * isotropicGaussianPDF R v)) volume :=
    (((integrable_avgGaussian hR0).add ((integrable_isotropicGaussianPDF 1).const_mul _)).add
      ((integrable_isotropicGaussianPDF R).const_mul _)).const_mul C
  have hpt (v : ℝ) : |collisionProfile R v * psiMix p R v| ≤ C * (avgGaussian R v +
      (1 / 2 : ℝ) * isotropicGaussianPDF 1 v + (1 / 2 : ℝ) * isotropicGaussianPDF R v) := by
    rw [abs_mul, mul_comm]
    refine mul_le_mul (abs_psiMix_le hp0 hp1.le hR v) ?_ (abs_nonneg _) hC
    rw [collisionProfile_apply]
    have h1 := abs_sub (avgGaussian R v - (1 / 2 : ℝ) * isotropicGaussianPDF 1 v)
      ((1 / 2 : ℝ) * isotropicGaussianPDF R v)
    have h2 := abs_sub (avgGaussian R v) ((1 / 2 : ℝ) * isotropicGaussianPDF 1 v)
    have ha1 : |avgGaussian R v| = avgGaussian R v := abs_of_nonneg (avgGaussian_nonneg R v)
    have ha2 : |(1 / 2 : ℝ) * isotropicGaussianPDF 1 v| = (1 / 2 : ℝ) * isotropicGaussianPDF 1 v :=
      abs_of_nonneg (mul_nonneg (by norm_num) (isotropicGaussianPDF_nonneg 1 v))
    have ha3 : |(1 / 2 : ℝ) * isotropicGaussianPDF R v| = (1 / 2 : ℝ) * isotropicGaussianPDF R v :=
      abs_of_nonneg (mul_nonneg (by norm_num) (isotropicGaussianPDF_nonneg R v))
    linarith
  have hint_dom : ∫ v : ℝ, C * (avgGaussian R v +
      (1 / 2 : ℝ) * isotropicGaussianPDF 1 v + (1 / 2 : ℝ) * isotropicGaussianPDF R v) = 2 * C := by
    have i1 : Integrable (avgGaussian R) volume := integrable_avgGaussian hR0
    have i2 : Integrable (fun v : ℝ ↦ (1 / 2 : ℝ) * isotropicGaussianPDF 1 v) volume :=
      (integrable_isotropicGaussianPDF 1).const_mul (1 / 2 : ℝ)
    have i3 : Integrable (fun v : ℝ ↦ (1 / 2 : ℝ) * isotropicGaussianPDF R v) volume :=
      (integrable_isotropicGaussianPDF R).const_mul (1 / 2 : ℝ)
    have i12 : Integrable (fun v : ℝ ↦
        avgGaussian R v + (1 / 2 : ℝ) * isotropicGaussianPDF 1 v) volume := i1.add i2
    rw [integral_const_mul]
    change C * ∫ v : ℝ, (fun x ↦ (fun y ↦ avgGaussian R y +
        (1 / 2 : ℝ) * isotropicGaussianPDF 1 y) x +
        (1 / 2 : ℝ) * isotropicGaussianPDF R x) v = 2 * C
    rw [integral_add i12 i3]
    change C * ((∫ v : ℝ, (fun y ↦ avgGaussian R y +
        (1 / 2 : ℝ) * isotropicGaussianPDF 1 y) v) +
        ∫ v : ℝ, (1 / 2 : ℝ) * isotropicGaussianPDF R v) = 2 * C
    rw [integral_add i1 i2, integral_const_mul, integral_const_mul, integral_avgGaussian hR0,
      integral_isotropicGaussianPDF (E := ℝ) one_pos,
      integral_isotropicGaussianPDF (E := ℝ) hR0]
    ring
  exact ((norm_integral_le_integral_norm _).trans
    (integral_mono (integrable_collisionProfile_mul_psiMix hp0 hp1.le hR).norm hdom hpt)).trans_eq
    hint_dom

private theorem integral_abs_piMix_mul_psiMix_le {p R : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hR : 1 ≤ R) :
    |∫ v : ℝ, piMix p R v * psiMix p R v| ≤
      4 * Real.log (1 + mixRatio p * Real.sqrt R) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hp_sub : 0 ≤ 1 - p := sub_nonneg.mpr hp1.le
  let C : ℝ := Real.log (1 + mixRatio p * Real.sqrt R)
  have hC : 0 ≤ C := Real.log_nonneg (by
    linarith [mul_nonneg (mixRatio_nonneg hp0 hp1.le) (Real.sqrt_nonneg R)])
  have i1 : Integrable (fun v : ℝ ↦ 2 * (1 - p) * secondGain1 R v) volume :=
    (integrable_secondGain1 hR0).const_mul (2 * (1 - p))
  have i2 : Integrable (fun v : ℝ ↦ 2 * p * secondGainR R v) volume :=
    (integrable_secondGainR hR0).const_mul (2 * p)
  have i3 : Integrable (fun v : ℝ ↦ (1 - p) * isotropicGaussianPDF 1 v) volume :=
    (integrable_isotropicGaussianPDF 1).const_mul (1 - p)
  have i4 : Integrable (fun v : ℝ ↦ p * isotropicGaussianPDF R v) volume :=
    (integrable_isotropicGaussianPDF R).const_mul p
  have i5 : Integrable (avgGaussian R) volume := integrable_avgGaussian hR0
  have hdom : Integrable (fun v : ℝ ↦ C * (2 * (1 - p) * secondGain1 R v +
      2 * p * secondGainR R v + (1 - p) * isotropicGaussianPDF 1 v +
      p * isotropicGaussianPDF R v + avgGaussian R v)) volume :=
    ((((i1.add i2).add i3).add i4).add i5).const_mul C
  have hpt (v : ℝ) : |piMix p R v * psiMix p R v| ≤ C * (2 * (1 - p) * secondGain1 R v +
      2 * p * secondGainR R v + (1 - p) * isotropicGaussianPDF 1 v +
      p * isotropicGaussianPDF R v + avgGaussian R v) := by
    rw [abs_mul, mul_comm]
    refine mul_le_mul (abs_psiMix_le hp0 hp1.le hR v) ?_ (abs_nonneg _) hC
    rw [piMix_eq p hR0 v]
    have h1 := abs_sub (2 * (1 - p) * secondGain1 R v + 2 * p * secondGainR R v -
      (1 - p) * isotropicGaussianPDF 1 v - p * isotropicGaussianPDF R v) (avgGaussian R v)
    have h2 := abs_sub (2 * (1 - p) * secondGain1 R v + 2 * p * secondGainR R v -
      (1 - p) * isotropicGaussianPDF 1 v) (p * isotropicGaussianPDF R v)
    have h3 := abs_sub (2 * (1 - p) * secondGain1 R v + 2 * p * secondGainR R v)
      ((1 - p) * isotropicGaussianPDF 1 v)
    have h4 := abs_add_le (2 * (1 - p) * secondGain1 R v) (2 * p * secondGainR R v)
    have ha1 : |2 * (1 - p) * secondGain1 R v| = 2 * (1 - p) * secondGain1 R v :=
      abs_of_nonneg (mul_nonneg (by positivity) (secondGain1_nonneg R v))
    have ha2 : |2 * p * secondGainR R v| = 2 * p * secondGainR R v :=
      abs_of_nonneg (mul_nonneg (by positivity) (secondGainR_nonneg R v))
    have ha3 : |(1 - p) * isotropicGaussianPDF 1 v| = (1 - p) * isotropicGaussianPDF 1 v :=
      abs_of_nonneg (mul_nonneg hp_sub (isotropicGaussianPDF_nonneg 1 v))
    have ha4 : |p * isotropicGaussianPDF R v| = p * isotropicGaussianPDF R v :=
      abs_of_nonneg (mul_nonneg hp0.le (isotropicGaussianPDF_nonneg R v))
    have ha5 : |avgGaussian R v| = avgGaussian R v := abs_of_nonneg (avgGaussian_nonneg R v)
    linarith
  have hG1 : ∫ v : ℝ, secondGain1 R v = 1 := by
    rw [secondGain1_def]
    have hint1 : ∫ v : ℝ, isotropicGaussianPDF 1 v = 1 :=
      integral_isotropicGaussianPDF (E := ℝ) one_pos
    have hprod : Integrable (fun q : ℝ × ℝ ↦
        avgGaussian R q.1 * isotropicGaussianPDF 1 q.2 * (1 : ℝ)) volume := by
      rw [Measure.volume_eq_prod]
      simpa only [mul_one] using (integrable_avgGaussian hR0).mul_prod
        (integrable_isotropicGaussianPDF 1)
    have hint2 : Integrable (fun z : ℝ × ℝ × ℝ ↦
        avgGaussian R z.2.1 * isotropicGaussianPDF 1 z.2.2 * (1 : ℝ)) (μθ.prod volume) :=
      hprod.comp_snd μθ
    have hw := integral_kacCollision_mul (continuous_avgGaussian hR0).measurable
      (contDiff_isotropicGaussianPDF 1 (k := 0)).continuous.measurable measurable_const hprod hint2
    simp only [mul_one, sub_self, mul_zero, integral_zero, angularAvg_zero] at hw
    have hsub : (fun v : ℝ ↦ kacCollision (avgGaussian R) (isotropicGaussianPDF 1) v) =
        fun v ↦ kacGain (avgGaussian R) (isotropicGaussianPDF 1) v - avgGaussian R v := by
      ext v
      have hb := hasGaussBound_kacIntegrable (hasGaussBound_avgGaussian hR0)
        (hasGaussBound_isotropicGaussianPDF one_pos) v
      rw [kacCollision_eq_kacGain_sub (integrable_isotropicGaussianPDF 1)
        (fun θ _ ↦ hb.1 θ) hb.2, hint1, mul_one]
    rw [hsub, integral_sub (integrable_kacGain (integrable_avgGaussian hR0)
      (integrable_isotropicGaussianPDF 1)) (integrable_avgGaussian hR0)] at hw
    linarith [integral_avgGaussian hR0]
  have hGR : ∫ v : ℝ, secondGainR R v = 1 := by
    rw [secondGainR_def]
    have hintR : ∫ v : ℝ, isotropicGaussianPDF R v = 1 :=
      integral_isotropicGaussianPDF (E := ℝ) hR0
    have hprod : Integrable (fun q : ℝ × ℝ ↦
        avgGaussian R q.1 * isotropicGaussianPDF R q.2 * (1 : ℝ)) volume := by
      rw [Measure.volume_eq_prod]
      simpa only [mul_one] using (integrable_avgGaussian hR0).mul_prod
        (integrable_isotropicGaussianPDF R)
    have hint2 : Integrable (fun z : ℝ × ℝ × ℝ ↦
        avgGaussian R z.2.1 * isotropicGaussianPDF R z.2.2 * (1 : ℝ)) (μθ.prod volume) :=
      hprod.comp_snd μθ
    have hw := integral_kacCollision_mul (continuous_avgGaussian hR0).measurable
      (contDiff_isotropicGaussianPDF R (k := 0)).continuous.measurable measurable_const hprod hint2
    simp only [mul_one, sub_self, mul_zero, integral_zero, angularAvg_zero] at hw
    have hsub : (fun v : ℝ ↦ kacCollision (avgGaussian R) (isotropicGaussianPDF R) v) =
        fun v ↦ kacGain (avgGaussian R) (isotropicGaussianPDF R) v - avgGaussian R v := by
      ext v
      have hb := hasGaussBound_kacIntegrable (hasGaussBound_avgGaussian hR0)
        (hasGaussBound_isotropicGaussianPDF hR0) v
      rw [kacCollision_eq_kacGain_sub (integrable_isotropicGaussianPDF R)
        (fun θ _ ↦ hb.1 θ) hb.2, hintR, mul_one]
    rw [hsub, integral_sub (integrable_kacGain (integrable_avgGaussian hR0)
      (integrable_isotropicGaussianPDF R)) (integrable_avgGaussian hR0)] at hw
    linarith [integral_avgGaussian hR0]
  have hint_dom : ∫ v : ℝ, C * (2 * (1 - p) * secondGain1 R v +
      2 * p * secondGainR R v + (1 - p) * isotropicGaussianPDF 1 v +
      p * isotropicGaussianPDF R v + avgGaussian R v) = 4 * C := by
    have i12 : Integrable (fun v : ℝ ↦
        2 * (1 - p) * secondGain1 R v + 2 * p * secondGainR R v) volume := i1.add i2
    have i123 : Integrable (fun v : ℝ ↦ 2 * (1 - p) * secondGain1 R v +
        2 * p * secondGainR R v + (1 - p) * isotropicGaussianPDF 1 v) volume := i12.add i3
    have i1234 : Integrable (fun v : ℝ ↦ 2 * (1 - p) * secondGain1 R v +
        2 * p * secondGainR R v + (1 - p) * isotropicGaussianPDF 1 v +
        p * isotropicGaussianPDF R v) volume := i123.add i4
    rw [integral_const_mul]
    change C * ∫ v : ℝ, (fun x ↦ (fun y ↦ 2 * (1 - p) * secondGain1 R y +
        2 * p * secondGainR R y + (1 - p) * isotropicGaussianPDF 1 y +
        p * isotropicGaussianPDF R y) x + avgGaussian R x) v = 4 * C
    rw [integral_add i1234 i5]
    change C * ((∫ v : ℝ, (fun x ↦ (fun y ↦ 2 * (1 - p) * secondGain1 R y +
        2 * p * secondGainR R y + (1 - p) * isotropicGaussianPDF 1 y) x +
        p * isotropicGaussianPDF R x) v) + ∫ v : ℝ, avgGaussian R v) = 4 * C
    rw [integral_add i123 i4]
    change C * (((∫ v : ℝ, (fun x ↦ (fun y ↦ 2 * (1 - p) * secondGain1 R y +
        2 * p * secondGainR R y) x + (1 - p) * isotropicGaussianPDF 1 x) v) +
        ∫ v : ℝ, p * isotropicGaussianPDF R v) + ∫ v : ℝ, avgGaussian R v) = 4 * C
    rw [integral_add i12 i3, integral_add i1 i2,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      hG1, hGR, integral_isotropicGaussianPDF (E := ℝ) one_pos,
      integral_isotropicGaussianPDF (E := ℝ) hR0, integral_avgGaussian hR0]
    ring
  exact ((norm_integral_le_integral_norm _).trans
    (integral_mono (integrable_piMix_mul_psiMix hp0 hp1.le hR).norm hdom hpt)).trans_eq hint_dom

/-- **Theorem 1.1 (`thm:main`, `\eqref{eq:main}`)**:
for fixed $0 < p < 1$, there exists $C_p \ge 0$ such that for all $R \ge 2$,
$$\left|\dot{D}(f_R) - \frac{1}{2} p(1 - p)(1 - 2p) \log R\right| \le C_p.$$ -/
theorem kacEntropyProdDeriv_asymptotic {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 2 ≤ R → ∀ (hR : 1 ≤ R),
      |kacEntropyProdDeriv (kacFlow p R hR) 0 -
        (1 / 2 : ℝ) * p * (1 - p) * (1 - 2 * p) * Real.log R| ≤ C := by
  have hp_sub : 0 < 1 - p := sub_pos.mpr hp1
  obtain ⟨C₁, hC₁, hquad⟩ := quadratic_collisionProfile_bound hp0 hp1
  have hlin_tend := tendsto_integral_collisionProfile_mul_kacLOp_sub hp0 hp1
  rw [Metric.tendsto_atTop] at hlin_tend
  obtain ⟨R₁, hR₁⟩ := hlin_tend 1 zero_lt_one
  let R₀ : ℝ := max 2 R₁
  let C_lin : ℝ := max 1 (6 * Real.log (1 + mixRatio p * Real.sqrt R₀) +
    |1 / 2 - p| * ((1 / 2 : ℝ) * Real.log R₀ + |Real.log (mixRatio p)| + 1 / 2))
  let C : ℝ := 4 * p ^ 2 * (1 - p) ^ 2 * C₁ + 2 * p * (1 - p) * C_lin +
    |p * (1 - p) * (1 - 2 * p)| * (|Real.log (mixRatio p)| + 1 / 2)
  have hC_lin0 : 0 ≤ C_lin := zero_le_one.trans (le_max_left _ _)
  refine ⟨C, by positivity, fun R hR2 hR1 ↦ ?_⟩
  have hR0 : 0 < R := by linarith
  have hAL_bd : |(∫ v : ℝ, collisionProfile R v * kacLOp (twoTempMixture p R) v) -
      (1 / 2 - p) * mixLambda p R| ≤ C_lin := by
    by_cases hRR₁ : R₁ ≤ R
    · have h1 := hR₁ R hRR₁
      rw [Real.dist_eq, sub_zero] at h1
      exact h1.le.trans (le_max_left _ _)
    · push Not at hRR₁
      have hRR₀ : R ≤ R₀ := hRR₁.le.trans (le_max_right 2 R₁)
      rw [integral_collisionProfile_mul_kacLOp hp0 hp1 hR1]
      have hlog_le : Real.log (1 + mixRatio p * Real.sqrt R) ≤
          Real.log (1 + mixRatio p * Real.sqrt R₀) := by
        have hmr : 0 ≤ mixRatio p := mixRatio_nonneg hp0 hp1.le
        have hpos : 0 < 1 + mixRatio p * Real.sqrt R := by positivity
        exact Real.log_le_log hpos
          (add_le_add_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hRR₀) hmr) 1)
      have hA := (integral_abs_collisionProfile_mul_psiMix_le hp0 hp1 hR1).trans
        (mul_le_mul_of_nonneg_left hlog_le (by norm_num))
      have hPi := (integral_abs_piMix_mul_psiMix_le hp0 hp1 hR1).trans
        (mul_le_mul_of_nonneg_left hlog_le (by norm_num))
      have hLam : |mixLambda p R| ≤
          (1 / 2 : ℝ) * Real.log R₀ + |Real.log (mixRatio p)| + 1 / 2 := by
        rw [mixLambda_eq_half_log_add hp0 hp1 hR0]
        have hlogR_nn : 0 ≤ Real.log R := Real.log_nonneg hR1
        have hlogR_le : Real.log R ≤ Real.log R₀ := Real.log_le_log hR0 hRR₀
        have ht1 := abs_add_le ((1 / 2 : ℝ) * Real.log R) (Real.log (mixRatio p) - 1 / 2)
        have ht2 := abs_sub (Real.log (mixRatio p)) (1 / 2 : ℝ)
        have ha1 : |(1 / 2 : ℝ) * Real.log R| = (1 / 2 : ℝ) * Real.log R :=
          abs_of_nonneg (mul_nonneg (by norm_num) hlogR_nn)
        have ha2 : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
        linarith
      have htri1 := abs_sub ((∫ v : ℝ, collisionProfile R v * psiMix p R v) -
        ∫ v : ℝ, piMix p R v * psiMix p R v) ((1 / 2 - p) * mixLambda p R)
      have htri2 := abs_sub (∫ v : ℝ, collisionProfile R v * psiMix p R v)
        (∫ v : ℝ, piMix p R v * psiMix p R v)
      rw [abs_mul] at htri1
      have hmul_le : |1 / 2 - p| * |mixLambda p R| ≤
          |1 / 2 - p| * ((1 / 2 : ℝ) * Real.log R₀ + |Real.log (mixRatio p)| + 1 / 2) :=
        mul_le_mul_of_nonneg_left hLam (abs_nonneg _)
      exact (htri1.trans (by linarith)).trans (le_max_right _ _)
  have hq_bd : |∫ v : ℝ, collisionProfile R v ^ 2 / twoTempMixture p R v| ≤ C₁ := by
    have hq := hquad R hR1
    rw [abs_of_nonneg (integral_nonneg fun v ↦ div_nonneg (sq_nonneg _)
      (twoTempMixture_pos hp0 hp1 hR0 v).le)]
    exact hq.2
  have hlam_bd := abs_mixLambda_sub_half_log_le hp0 hp1 hR0
  rw [kacEntropyProdDeriv_kacFlow_zero_eq hR1 hp0 hp1]
  have hid : -4 * p ^ 2 * (1 - p) ^ 2 *
        (∫ v : ℝ, collisionProfile R v ^ 2 / twoTempMixture p R v) +
      2 * p * (1 - p) * (∫ v : ℝ, collisionProfile R v * kacLOp (twoTempMixture p R) v) -
      (1 / 2 : ℝ) * p * (1 - p) * (1 - 2 * p) * Real.log R =
      (-(4 * p ^ 2 * (1 - p) ^ 2) *
        (∫ v : ℝ, collisionProfile R v ^ 2 / twoTempMixture p R v) +
      (2 * p * (1 - p)) * ((∫ v : ℝ, collisionProfile R v * kacLOp (twoTempMixture p R) v) -
        (1 / 2 - p) * mixLambda p R)) +
      (p * (1 - p) * (1 - 2 * p)) * (mixLambda p R - (1 / 2 : ℝ) * Real.log R) := by
    ring
  rw [hid]
  have ht1 := abs_add_le
    (-(4 * p ^ 2 * (1 - p) ^ 2) *
      (∫ v : ℝ, collisionProfile R v ^ 2 / twoTempMixture p R v) +
    (2 * p * (1 - p)) * ((∫ v : ℝ, collisionProfile R v * kacLOp (twoTempMixture p R) v) -
      (1 / 2 - p) * mixLambda p R))
    ((p * (1 - p) * (1 - 2 * p)) * (mixLambda p R - (1 / 2 : ℝ) * Real.log R))
  have ht2 := abs_add_le
    (-(4 * p ^ 2 * (1 - p) ^ 2) *
      (∫ v : ℝ, collisionProfile R v ^ 2 / twoTempMixture p R v))
    ((2 * p * (1 - p)) * ((∫ v : ℝ, collisionProfile R v * kacLOp (twoTempMixture p R) v) -
      (1 / 2 - p) * mixLambda p R))
  have ha1 : |-(4 * p ^ 2 * (1 - p) ^ 2) *
      (∫ v : ℝ, collisionProfile R v ^ 2 / twoTempMixture p R v)| =
      4 * p ^ 2 * (1 - p) ^ 2 * |∫ v : ℝ, collisionProfile R v ^ 2 / twoTempMixture p R v| := by
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
  have ha2 : |(2 * p * (1 - p)) * ((∫ v : ℝ, collisionProfile R v * kacLOp (twoTempMixture p R) v) -
      (1 / 2 - p) * mixLambda p R)| =
      2 * p * (1 - p) * |(∫ v : ℝ, collisionProfile R v * kacLOp (twoTempMixture p R) v) -
        (1 / 2 - p) * mixLambda p R| := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
  have ha3 : |(p * (1 - p) * (1 - 2 * p)) * (mixLambda p R - (1 / 2 : ℝ) * Real.log R)| =
      |p * (1 - p) * (1 - 2 * p)| * |mixLambda p R - (1 / 2 : ℝ) * Real.log R| :=
    abs_mul _ _
  have hm1 : 4 * p ^ 2 * (1 - p) ^ 2 *
      |∫ v : ℝ, collisionProfile R v ^ 2 / twoTempMixture p R v| ≤
      4 * p ^ 2 * (1 - p) ^ 2 * C₁ :=
    mul_le_mul_of_nonneg_left hq_bd (by positivity)
  have hm2 : 2 * p * (1 - p) *
      |(∫ v : ℝ, collisionProfile R v * kacLOp (twoTempMixture p R) v) -
        (1 / 2 - p) * mixLambda p R| ≤ 2 * p * (1 - p) * C_lin :=
    mul_le_mul_of_nonneg_left hAL_bd (by positivity)
  have hm3 : |p * (1 - p) * (1 - 2 * p)| * |mixLambda p R - (1 / 2 : ℝ) * Real.log R| ≤
      |p * (1 - p) * (1 - 2 * p)| * (|Real.log (mixRatio p)| + 1 / 2) :=
    mul_le_mul_of_nonneg_left hlam_bd (abs_nonneg _)
  dsimp only [C]
  linarith

/-- **Theorem 1.1 (`thm:main`, `\eqref{eq:main}`)**: Big-O formulation
$\dot{D}(f_R) - \frac{1}{2} p(1 - p)(1 - 2p) \log R = O_p(1)$ as $R \to \infty$. -/
theorem kacEntropyProdDeriv_isBigO {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (fun R : ℝ ↦ kacEntropyProdDeriv (kacFlow p (max 1 R) (le_max_left 1 R)) 0 -
      (1 / 2 : ℝ) * p * (1 - p) * (1 - 2 * p) * Real.log R) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  obtain ⟨C, hC0, hbd⟩ := kacEntropyProdDeriv_asymptotic hp0 hp1
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, (eventually_ge_atTop (2 : ℝ)).mono fun R hR ↦ ?_⟩
  have h1R : 1 ≤ R := by linarith
  have hmax : max (1 : ℝ) R = R := max_eq_right h1R
  rw [Real.norm_eq_abs, norm_one, mul_one]
  have hmem : ∀ (x : ℝ) (hx : x = R) (hx1 : 1 ≤ x),
      |kacEntropyProdDeriv (kacFlow p x hx1) 0 -
        (1 / 2 : ℝ) * p * (1 - p) * (1 - 2 * p) * Real.log R| ≤ C := by
    rintro x rfl hx1
    exact hbd x hR hx1
  exact hmem (max 1 R) hmax (le_max_left 1 R)

/-- **Theorem 1.1 (`thm:main`, `\eqref{eq:main}`)**: general mild-solution formulation for any
probability-density mild solution $f$ of `IsKacMildSolution (twoTempMixture p R) f`. -/
theorem kacEntropyProdDeriv_asymptotic_isKacMildSolution {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 2 ≤ R → ∀ {f : ℝ → ℝ → ℝ},
      IsKacMildSolution (twoTempMixture p R) f →
      (∀ t ≥ 0, InformationTheory.IsProbabilityDensity (f t)) →
      |kacEntropyProdDeriv f 0 -
        (1 / 2 : ℝ) * p * (1 - p) * (1 - 2 * p) * Real.log R| ≤ C := by
  obtain ⟨C, hC0, hbd⟩ := kacEntropyProdDeriv_asymptotic hp0 hp1
  refine ⟨C, hC0, fun R hR {f} hf hprob ↦ ?_⟩
  have hR1 : 1 ≤ R := by linarith
  rw [kacEntropyProdDeriv_eq_of_isKacMildSolution hR1 hp0.le hp1.le hf hprob 0 le_rfl]
  exact hbd R hR hR1

/-- **Theorem 1.1 (`thm:main`)**, sign assertion for $0 < p < 1/2$:
$\dot{D}(f_R) > 0$ for every sufficiently large $R$. -/
theorem kacEntropyProdDeriv_pos_eventually {p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2) :
    ∃ R₀ : ℝ, 2 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ (hR : 1 ≤ R),
      0 < kacEntropyProdDeriv (kacFlow p R hR) 0 := by
  have hp1 : p < 1 := by linarith
  obtain ⟨C, hC0, hbd⟩ := kacEntropyProdDeriv_asymptotic hp0 hp1
  let c : ℝ := (1 / 2 : ℝ) * p * (1 - p) * (1 - 2 * p)
  have hc : 0 < c := by
    have : 0 < 1 - p := by linarith
    have : 0 < 1 - 2 * p := by linarith
    positivity
  refine ⟨max 2 (Real.exp ((C + 1) / c)), le_max_left 2 _, fun R hR hR1 ↦ ?_⟩
  have hR2 : 2 ≤ R := (le_max_left _ _).trans hR
  have hexp_le : Real.exp ((C + 1) / c) ≤ R := (le_max_right _ _).trans hR
  have hlog : (C + 1) / c ≤ Real.log R := by
    rw [← Real.log_exp ((C + 1) / c)]
    exact Real.log_le_log (Real.exp_pos _) hexp_le
  have hmul : C + 1 ≤ c * Real.log R := by
    have h1 := (div_le_iff₀ hc).mp hlog
    linarith
  have hdiff := (abs_le.mp (hbd R hR2 hR1)).1
  dsimp only [c] at hmul
  linarith

/-- Local strict increase of entropy production $t \mapsto D(f(t))$ on $[0, \varepsilon]$ along
`kacFlow` whenever $\dot{D}(f_R) > 0$ (Proof of Theorem 1.1, lines 563–565). -/
theorem kacEntropyProd_strictMonoOn_of_pos_deriv {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 < p)
    (hp1 : p < 1) (hpos : 0 < kacEntropyProdDeriv (kacFlow p R hR) 0) :
    ∃ ε > 0, StrictMonoOn (fun t ↦ kacEntropyProd (kacFlow p R hR t)) (Set.Icc 0 ε) := by
  let D : ℝ → ℝ := fun t ↦ kacEntropyProd (kacFlow p R hR t)
  have hcontDiff : ContDiffOn ℝ ∞ D (Set.Ici 0) :=
    kacEntropyProd_kacFlow_contDiffOn hR hp0 hp1.le
  have hderiv_cont : ContinuousOn (derivWithin D (Set.Ici 0)) (Set.Ici 0) :=
    hcontDiff.continuousOn_derivWithin (uniqueDiffOn_Ici 0) (by simp)
  have hcont_at : ContinuousWithinAt (derivWithin D (Set.Ici 0)) (Set.Ici 0) 0 :=
    hderiv_cont 0 (Set.mem_Ici.mpr le_rfl)
  have hpos' : 0 < derivWithin D (Set.Ici 0) 0 := by
    simpa only [kacEntropyProdDeriv_apply, D] using hpos
  have hev : {t : ℝ | 0 < derivWithin D (Set.Ici 0) t} ∈ 𝓝[Set.Ici 0] 0 :=
    hcont_at (Ioi_mem_nhds hpos')
  rw [Metric.mem_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ, hsub⟩ := hev
  refine ⟨δ / 2, by positivity, ?_⟩
  have hdiff : DifferentiableOn ℝ D (Set.Ici 0) := hcontDiff.differentiableOn (by simp)
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := derivWithin D (Set.Ici 0))
    (convex_Icc 0 (δ / 2))
    (hcontDiff.continuousOn.mono Set.Icc_subset_Ici_self) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · have ht_Icc : t ∈ Set.Icc 0 (δ / 2) := interior_subset ht
    have ht_Ici : t ∈ Set.Ici 0 := Set.Icc_subset_Ici_self ht_Icc
    exact (hdiff t ht_Ici).hasDerivWithinAt.mono
      (interior_subset.trans Set.Icc_subset_Ici_self)
  · have ht_Icc : t ∈ Set.Icc 0 (δ / 2) := interior_subset ht
    have hball : t ∈ Metric.ball 0 δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht_Icc.1]
      linarith [ht_Icc.2]
    exact hsub ⟨hball, Set.Icc_subset_Ici_self ht_Icc⟩

/-- **Theorem 1.1 (`thm:main`)**, strict monotonicity for $0 < p < 1/2$:
for every sufficiently large $R$, there exists $\varepsilon > 0$ such that $t \mapsto D(f(t))$
is strictly increasing on $[0, \varepsilon]$. -/
theorem kacEntropyProd_strictMonoOn_of_lt_half {p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2) :
    ∃ R₀ : ℝ, 2 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ (hR : 1 ≤ R),
      ∃ ε > 0, StrictMonoOn (fun t ↦ kacEntropyProd (kacFlow p R hR t)) (Set.Icc 0 ε) := by
  have hp1 : p < 1 := by linarith
  obtain ⟨R₀, hR₀, hpos⟩ := kacEntropyProdDeriv_pos_eventually hp0 hp_half
  exact ⟨R₀, hR₀, fun R hR hR1 ↦
    kacEntropyProd_strictMonoOn_of_pos_deriv hR1 hp0 hp1 (hpos R hR hR1)⟩

/-- **Theorem 1.1 (`thm:main`)**, general mild-solution strict monotonicity for $0 < p < 1/2$:
for any probability-density mild solution $f$ starting from $f_R$, $t \mapsto D(f(t))$ is strictly
increasing on $[0, \varepsilon]$. -/
theorem kacEntropyProd_strictMonoOn_isKacMildSolution {p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2) :
    ∃ R₀ : ℝ, 2 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ {f : ℝ → ℝ → ℝ},
      IsKacMildSolution (twoTempMixture p R) f →
      (∀ t ≥ 0, InformationTheory.IsProbabilityDensity (f t)) →
      ∃ ε > 0, StrictMonoOn (fun t ↦ kacEntropyProd (f t)) (Set.Icc 0 ε) := by
  have hp1 : p < 1 := by linarith
  obtain ⟨R₀, hR₀, hmono⟩ := kacEntropyProd_strictMonoOn_of_lt_half hp0 hp_half
  refine ⟨R₀, hR₀, fun R hR {f} hf hprob ↦ ?_⟩
  have hR1 : 1 ≤ R := by linarith
  obtain ⟨ε, hε, hstr⟩ := hmono R hR hR1
  refine ⟨ε, hε, hstr.congr fun t ht ↦ ?_⟩
  exact (kacEntropyProd_eq_of_isKacMildSolution hR1 hp0.le hp1.le hf hprob t ht.1).symm

/-- **Theorem 1.1 (`thm:main`)**, sign assertion for $1/2 < p < 1$:
$\dot{D}(f_R) < 0$ for every sufficiently large $R$. -/
theorem kacEntropyProdDeriv_neg_eventually {p : ℝ} (hp_half : 1 / 2 < p) (hp1 : p < 1) :
    ∃ R₀ : ℝ, 2 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ (hR : 1 ≤ R),
      kacEntropyProdDeriv (kacFlow p R hR) 0 < 0 := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C, hC0, hbd⟩ := kacEntropyProdDeriv_asymptotic hp0 hp1
  let c : ℝ := (1 / 2 : ℝ) * p * (1 - p) * (2 * p - 1)
  have hc : 0 < c := by
    have : 0 < 1 - p := by linarith
    have : 0 < 2 * p - 1 := by linarith
    positivity
  refine ⟨max 2 (Real.exp ((C + 1) / c)), le_max_left 2 _, fun R hR hR1 ↦ ?_⟩
  have hR2 : 2 ≤ R := (le_max_left _ _).trans hR
  have hexp_le : Real.exp ((C + 1) / c) ≤ R := (le_max_right _ _).trans hR
  have hlog : (C + 1) / c ≤ Real.log R := by
    rw [← Real.log_exp ((C + 1) / c)]
    exact Real.log_le_log (Real.exp_pos _) hexp_le
  have hmul : C + 1 ≤ c * Real.log R := by
    have h1 := (div_le_iff₀ hc).mp hlog
    linarith
  have hdiff := (abs_le.mp (hbd R hR2 hR1)).2
  have hid : (1 / 2 : ℝ) * p * (1 - p) * (1 - 2 * p) * Real.log R = -(c * Real.log R) := by
    dsimp only [c]; ring
  linarith

/-- **Theorem 1.1 (`thm:main`)**, general mild-solution negativity for $1/2 < p < 1$:
for any probability-density mild solution $f$ starting from $f_R$, $\dot{D}(f)(0) < 0$. -/
theorem kacEntropyProdDeriv_neg_isKacMildSolution {p : ℝ} (hp_half : 1 / 2 < p) (hp1 : p < 1) :
    ∃ R₀ : ℝ, 2 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ {f : ℝ → ℝ → ℝ},
      IsKacMildSolution (twoTempMixture p R) f →
      (∀ t ≥ 0, InformationTheory.IsProbabilityDensity (f t)) →
      kacEntropyProdDeriv f 0 < 0 := by
  have hp0 : 0 < p := by linarith
  obtain ⟨R₀, hR₀, hneg⟩ := kacEntropyProdDeriv_neg_eventually hp_half hp1
  refine ⟨R₀, hR₀, fun R hR {f} hf hprob ↦ ?_⟩
  have hR1 : 1 ≤ R := by linarith
  rw [kacEntropyProdDeriv_eq_of_isKacMildSolution hR1 hp0.le hp1.le hf hprob 0 le_rfl]
  exact hneg R hR hR1

/-! ### 2. Unit-second-moment counterexample and McKean conjecture refutation -/

private def dilateSchwartz {lam : ℝ} (hlam : 0 < lam) (g : SchwartzMap ℝ ℝ) : SchwartzMap ℝ ℝ :=
  lam • ((SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 lam hlam.ne'))) g)

private theorem dilateSchwartz_apply {lam : ℝ} (hlam : 0 < lam) (g : SchwartzMap ℝ ℝ) (v : ℝ) :
    dilateSchwartz hlam g v = InformationTheory.dilateDensity lam g v := by
  simp [dilateSchwartz, Units.smul_def, hlam.ne', abs_of_pos hlam]

/-- **Unit-second-moment rescaled counterexample** (Section 1, lines 123–133; `thm:main`):
for every $0 < p < 1/2$, there exist a smooth, strictly positive, even, rapidly decreasing
(`SchwartzMap ℝ ℝ`) probability density $g$ with unit second moment
$\int_{\mathbb{R}} v^2 g(v)\,dv = 1$ and a global probability-density mild solution $u(t)$ of the
Kac equation with $u(0) = g$ such that $\dot{D}(u)(0) > 0$, $t \mapsto D(u(t))$ is strictly
increasing on $[0, \varepsilon]$ for some $\varepsilon > 0$, and $t \mapsto D(u(t))$ is not
antitone on $[0, \infty)$. -/
theorem exists_unitSecondMoment_counterexample {p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2) :
    ∃ (g : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
      InformationTheory.IsProbabilityDensity g ∧
      InformationTheory.HasFiniteSecondMoment g ∧
      InformationTheory.densitySecondMoment g = 1 ∧
      (∀ v : ℝ, 0 < g v) ∧
      (∀ v : ℝ, g (-v) = g v) ∧
      ContDiff ℝ ∞ g ∧
      (∃ gS : SchwartzMap ℝ ℝ, (gS : ℝ → ℝ) = g) ∧
      u 0 = g ∧
      IsKacMildSolution g u ∧
      (∀ t ≥ 0, InformationTheory.IsProbabilityDensity (u t)) ∧
      (∀ t ≥ 0, InformationTheory.HasFiniteSecondMoment (u t)) ∧
      (∀ t ≥ 0, InformationTheory.densitySecondMoment (u t) = 1) ∧
      (∀ t ≥ 0, ∀ v : ℝ, 0 < u t v) ∧
      (∀ t ≥ 0, ∀ v : ℝ, u t (-v) = u t v) ∧
      (∀ t ≥ 0, ContDiff ℝ ∞ (u t)) ∧
      (∀ t ≥ 0, ∃ uS : SchwartzMap ℝ ℝ, (uS : ℝ → ℝ) = u t) ∧
      0 < kacEntropyProdDeriv u 0 ∧
      (∃ ε > 0, StrictMonoOn (fun t ↦ kacEntropyProd (u t)) (Set.Icc 0 ε)) ∧
      ¬ AntitoneOn (fun t ↦ kacEntropyProd (u t)) (Set.Ici 0) := by
  have hp1 : p < 1 := by linarith
  obtain ⟨R₀, hR₀, hpos_deriv⟩ := kacEntropyProdDeriv_pos_eventually hp0 hp_half
  let R : ℝ := R₀
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have hE_pos : 0 < 1 - p + p * R := by nlinarith
  let lam : ℝ := Real.sqrt (1 - p + p * R)
  have hlam : 0 < lam := Real.sqrt_pos.mpr hE_pos
  let f : ℝ → ℝ → ℝ := kacFlow p R hR1
  let g : ℝ → ℝ := InformationTheory.dilateDensity lam (twoTempMixture p R)
  let u : ℝ → ℝ → ℝ := fun t ↦ InformationTheory.dilateDensity lam (f t)
  have hmom_scale : lam ^ (-2 : ℝ) * (1 - p + p * R) = 1 := by
    have hsq : lam ^ 2 = 1 - p + p * R := Real.sq_sqrt hE_pos.le
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlam.le,
      Real.rpow_natCast, hsq, inv_mul_cancel₀ hE_pos.ne']
  obtain ⟨ε, hε, hmono_f⟩ := kacEntropyProd_strictMonoOn_of_pos_deriv hR1 hp0 hp1
    (hpos_deriv R le_rfl hR1)
  have hD_eq (t : ℝ) (ht : 0 ≤ t) : kacEntropyProd (u t) = kacEntropyProd (f t) :=
    kacEntropyProd_dilateDensity hlam (kacFlow_pos hR1 hp0 hp1.le ht)
      (integrable_kacCollision_kacFlow hR1 hp0.le hp1.le ht)
      (integral_kacCollision_kacFlow_eq_zero hR1 hp0.le hp1.le ht)
      (integrable_kacCollision_kacFlow_mul_log hR1 hp0 hp1.le ht)
  have hmono_u : StrictMonoOn (fun t ↦ kacEntropyProd (u t)) (Set.Icc 0 ε) :=
    hmono_f.congr fun t ht ↦ (hD_eq t ht.1).symm
  refine ⟨g, u,
    isProbabilityDensity_dilateDensity hlam.ne'
      (isProbabilityDensity_twoTempMixture hp0.le hp1.le hR0),
    hasFiniteSecondMoment_dilateDensity hlam.ne'
      (hasFiniteSecondMoment_twoTempMixture hp0.le hp1.le hR0),
    by rw [densitySecondMoment_dilateDensity hlam, densitySecondMoment_twoTempMixture p R hR0,
      hmom_scale],
    fun v ↦ by
      dsimp only [g]
      rw [dilateDensity_of_pos hlam, Module.finrank_self, pow_one, smul_eq_mul]
      exact mul_pos hlam (twoTempMixture_pos hp0 hp1 hR0 _),
    fun v ↦ by
      dsimp only [g]
      simp only [dilateDensity_of_pos hlam, Module.finrank_self, pow_one, smul_eq_mul, mul_neg]
      rw [twoTempMixture_even],
    by
      have hfun : g = (lam ^ (1 : ℕ)) • fun v : ℝ ↦ twoTempMixture p R (lam * v) := funext fun v ↦
        by
          dsimp only [g]
          rw [dilateDensity_of_pos hlam, Module.finrank_self, Pi.smul_apply, smul_eq_mul,
            smul_eq_mul]
      rw [hfun]
      exact contDiff_const.mul ((contDiff_twoTempMixture p R).comp
        (contDiff_const.mul contDiff_id)),
    ⟨dilateSchwartz hlam (twoTempMixtureSchwartz p R), funext fun v ↦ by
      dsimp only [g]
      rw [dilateSchwartz_apply]
      simp only [dilateDensity_of_pos hlam, Module.finrank_self, pow_one, smul_eq_mul,
        twoTempMixtureSchwartz_apply]⟩,
    by simp only [u, f, g, kacFlow_zero],
    isKacMildSolution_dilateDensity hlam (kacFlow_isKacMildSolution p R hR1 hp0.le hp1.le),
    fun t ht ↦ isProbabilityDensity_dilateDensity hlam.ne'
      (kacFlow_isProbabilityDensity hR1 hp0.le hp1.le ht),
    fun t ht ↦ hasFiniteSecondMoment_dilateDensity hlam.ne'
      (kacFlow_hasFiniteSecondMoment hR1 hp0.le hp1.le ht),
    fun t ht ↦ by
      rw [densitySecondMoment_dilateDensity hlam, kacFlow_secondMoment hR1 hp0.le hp1.le ht,
        hmom_scale],
    fun t ht v ↦ by
      dsimp only [u, f]
      rw [dilateDensity_of_pos hlam, Module.finrank_self, pow_one, smul_eq_mul]
      exact mul_pos hlam (kacFlow_pos hR1 hp0 hp1.le ht _),
    fun t ht v ↦ by
      dsimp only [u, f]
      simp only [dilateDensity_of_pos hlam, Module.finrank_self, pow_one, smul_eq_mul, mul_neg]
      rw [kacFlow_even p R hR1 t (lam * v)],
    fun t ht ↦ by
      have hfun : u t = (lam ^ (1 : ℕ)) • fun v : ℝ ↦ f t (lam * v) := funext fun v ↦ by
        dsimp only [u]
        rw [dilateDensity_of_pos hlam, Module.finrank_self, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      rw [hfun]
      exact contDiff_const.mul ((kacFlow_contDiff_space hR1 hp0.le hp1.le ht).comp
        (contDiff_const.mul contDiff_id)),
    fun t ht ↦ ⟨dilateSchwartz hlam (kacFlowSchwartz p R hR1 hp0.le hp1.le t ht), funext fun v ↦ by
      dsimp only [u, f]
      rw [dilateSchwartz_apply]
      simp only [dilateDensity_of_pos hlam, Module.finrank_self, pow_one, smul_eq_mul,
        kacFlowSchwartz_apply]⟩,
    by
      rw [kacEntropyProdDeriv_dilateDensity_kacFlow hR1 hp0 hp1.le hlam le_rfl]
      exact hpos_deriv R le_rfl hR1,
    ⟨ε, hε, hmono_u⟩, ?_⟩
  intro hant
  have hlt : kacEntropyProd (u 0) < kacEntropyProd (u ε) :=
    hmono_u ⟨le_rfl, hε.le⟩ ⟨hε.le, le_rfl⟩ hε
  have hge : kacEntropyProd (u ε) ≤ kacEntropyProd (u 0) :=
    hant (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hε.le) hε.le
  linarith

/-- **Refutation of McKean's universal entropy-production monotonicity conjecture**
(`eq:conjecture`, Theorem 1.1, lines 64–67 & 122–123): it is false that $t \mapsto D(f(t))$ is
nonincreasing on $[0, \infty)$ for every probability-density mild solution of the Kac equation. -/
theorem not_mckean_entropyProd_monotone :
    ¬ (∀ (f₀ : ℝ → ℝ) (f : ℝ → ℝ → ℝ),
      InformationTheory.IsProbabilityDensity f₀ →
      IsKacMildSolution f₀ f →
      (∀ t ≥ 0, InformationTheory.IsProbabilityDensity (f t)) →
      AntitoneOn (fun t ↦ kacEntropyProd (f t)) (Set.Ici 0)) := by
  intro hall
  obtain ⟨g, u, hg_prob, _, _, _, _, _, _, _, hu_mild, hu_prob, _, _, _, _, _, _, _, _, hnot_ant⟩ :=
    exists_unitSecondMoment_counterexample (p := 1 / 4) (by norm_num) (by norm_num)
  exact hnot_ant (hall g u hg_prob hu_mild hu_prob)

/-- **Refutation of McKean's conjecture on smooth, strictly positive, even, unit-second-moment
densities** (Section 1, lines 123–133): entropy-production monotonicity fails even when restricted
to smooth, strictly positive, even initial probability densities with unit second moment. -/
theorem not_mckean_entropyProd_monotone_unitSecondMoment :
    ¬ (∀ (f₀ : ℝ → ℝ) (f : ℝ → ℝ → ℝ),
      InformationTheory.IsProbabilityDensity f₀ →
      InformationTheory.HasFiniteSecondMoment f₀ →
      InformationTheory.densitySecondMoment f₀ = 1 →
      (∀ v : ℝ, 0 < f₀ v) →
      (∀ v : ℝ, f₀ (-v) = f₀ v) →
      ContDiff ℝ ∞ f₀ →
      IsKacMildSolution f₀ f →
      (∀ t ≥ 0, InformationTheory.IsProbabilityDensity (f t)) →
      AntitoneOn (fun t ↦ kacEntropyProd (f t)) (Set.Ici 0)) := by
  intro hall
  obtain ⟨g, u, hg_prob, hg_mom, hg_one, hg_pos, hg_even, hg_smooth, _, _, hu_mild, hu_prob,
    _, _, _, _, _, _, _, _, hnot_ant⟩ :=
    exists_unitSecondMoment_counterexample (p := 1 / 4) (by norm_num) (by norm_num)
  exact hnot_ant (hall g u hg_prob hg_mom hg_one hg_pos hg_even hg_smooth hu_mild hu_prob)

/-! ### 3. Corollary 5.2 (`cor:higher`): higher entropy-derivative sign violations -/

/-- Two-sided entropy bounds along the Kac flow (Proof of Corollary 5.2, lines 619–624):
$$H(f_R) \le H(f(t)) \le H(M_{E_R}) = \frac{1}{2}\log(2\pi e E_R) \qquad (t \ge 0).$$ -/
theorem shannonDiffEntropy_kacFlow_bounds {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 < p) (hp1 : p ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    InformationTheory.shannonDiffEntropy (twoTempMixture p R) ≤
        InformationTheory.shannonDiffEntropy (kacFlow p R hR t) ∧
      InformationTheory.shannonDiffEntropy (kacFlow p R hR t) ≤
        (1 / 2 : ℝ) * Real.log (2 * π * Real.exp 1 * (1 - p + p * R)) := by
  have hmono : MonotoneOn (fun s ↦ InformationTheory.shannonDiffEntropy (kacFlow p R hR s))
      (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (shannonDiffEntropy_kacFlow_contDiffOn hR hp0 hp1).continuousOn
      (fun s hs ↦ (shannonDiffEntropy_kacFlow_hasDerivWithinAt hR hp0 hp1
        (interior_subset hs)).mono interior_subset)
      (fun s hs ↦ kacEntropyProd_kacFlow_nonneg hR hp0 hp1 (interior_subset hs))
  have hlow : InformationTheory.shannonDiffEntropy (twoTempMixture p R) ≤
      InformationTheory.shannonDiffEntropy (kacFlow p R hR t) := by
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    simpa only [kacFlow_zero] using h0
  have hhigh : InformationTheory.shannonDiffEntropy (kacFlow p R hR t) ≤
      (1 / 2 : ℝ) * Real.log (2 * π * Real.exp 1 * (1 - p + p * R)) := by
    have hgauss := shannonDiffEntropy_le_gaussian_of_secondMoment (E := ℝ)
      (by simp) (kacFlow_hasFiniteSecondMoment hR hp0.le hp1 ht)
      (integrable_kacFlow_mul_log hR hp0 hp1 ht)
    rw [Module.finrank_self, Nat.cast_one, div_one, kacFlow_secondMoment hR hp0.le hp1 ht] at hgauss
    exact hgauss
  exact ⟨hlow, hhigh⟩

/-- Uniform boundedness of $t \mapsto H(f(t))$ on $[0, \infty)$ along `kacFlow`. -/
theorem shannonDiffEntropy_kacFlow_bounded {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∃ M : ℝ, ∀ t ≥ 0, |InformationTheory.shannonDiffEntropy (kacFlow p R hR t)| ≤ M := by
  let a : ℝ := InformationTheory.shannonDiffEntropy (twoTempMixture p R)
  let b : ℝ := (1 / 2 : ℝ) * Real.log (2 * π * Real.exp 1 * (1 - p + p * R))
  refine ⟨max |a| |b|, fun t ht ↦ ?_⟩
  obtain ⟨hlow, hhigh⟩ := shannonDiffEntropy_kacFlow_bounds hR hp0 hp1 ht
  rw [abs_le]
  exact ⟨(neg_le_of_abs_le (le_max_left |a| |b|)).trans hlow,
    hhigh.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩

/-- Identification of the second right-hand derivative of entropy at $t = 0$ with $\dot{D}(f_R)$:
$H^{[2]}(f)(0) = \dot{D}(f_R)$. -/
theorem shannonDiffEntropy_kacFlow_iteratedDerivWithin_two_zero {p R : ℝ} (hR : 1 ≤ R)
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    iteratedDerivWithin 2 (fun s ↦ InformationTheory.shannonDiffEntropy (kacFlow p R hR s))
      (Set.Ici 0) 0 = kacEntropyProdDeriv (kacFlow p R hR) 0 := by
  rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, kacEntropyProdDeriv_apply]
  refine derivWithin_congr (fun s hs ↦ ?_) ?_
  · exact (shannonDiffEntropy_kacFlow_hasDerivWithinAt hR hp0 hp1 hs).derivWithin
      (uniqueDiffOn_Ici 0 s hs)
  · exact (shannonDiffEntropy_kacFlow_hasDerivWithinAt hR hp0 hp1 le_rfl).derivWithin
      (uniqueDiffOn_Ici 0 0 self_mem_Ici)

/-- **Corollary 5.2 (`cor:higher`), part 1**:
for fixed $0 < p < 1/2$ and any $R \ge 1$ with $\dot{D}(f_R) > 0$, along the Kac solution
$f(t) = \mathrm{kacFlow}(p, R)(t)$ starting from $f_R$, for every integer $n \ge 2$ there exists
$t_n > 0$ such that
$$(-1)^{n-1} \left.\frac{\mathrm{d}^n}{\mathrm{d}t^n} H(f(t))\right|_{t = t_n} < 0.$$ -/
theorem exists_pos_entropy_higherDeriv_violation {p R : ℝ} (hR : 1 ≤ R) (hp0 : 0 < p)
    (hp1 : p ≤ 1) (hpos : 0 < kacEntropyProdDeriv (kacFlow p R hR) 0) {n : ℕ} (hn : 2 ≤ n) :
    ∃ t > 0, (-1 : ℝ) ^ (n - 1) *
      iteratedDeriv n (fun s ↦ InformationTheory.shannonDiffEntropy (kacFlow p R hR s)) t < 0 := by
  have hsmooth : ContDiffOn ℝ n (fun s ↦ InformationTheory.shannonDiffEntropy (kacFlow p R hR s))
      (Set.Ici 0) :=
    (shannonDiffEntropy_kacFlow_contDiffOn hR hp0 hp1).of_le (by simp)
  have hbound := shannonDiffEntropy_kacFlow_bounded hR hp0 hp1
  have h2 : 0 < iteratedDerivWithin 2
      (fun s ↦ InformationTheory.shannonDiffEntropy (kacFlow p R hR s)) (Set.Ici 0) 0 := by
    rwa [shannonDiffEntropy_kacFlow_iteratedDerivWithin_two_zero hR hp0 hp1]
  exact exists_pos_iteratedDeriv_alternating_neg_of_bounded hn hsmooth hbound h2

/-- **Corollary 5.2 (`cor:higher`), general mild-solution formulation**:
for fixed $0 < p < 1/2$, there exists $R_0 \ge 2$ such that for all $R \ge R_0$, every
probability-density mild solution $f$ with $f(0) = f_R$, and every $n \ge 2$, there exists
$t_n > 0$ with $(-1)^{n-1} \frac{\mathrm{d}^n}{\mathrm{d}t^n} H(f(t))|_{t = t_n} < 0$. -/
theorem exists_pos_entropy_higherDeriv_violation_isKacMildSolution {p : ℝ} (hp0 : 0 < p)
    (hp_half : p < 1 / 2) :
    ∃ R₀ : ℝ, 2 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ {f : ℝ → ℝ → ℝ},
      IsKacMildSolution (twoTempMixture p R) f →
      (∀ t ≥ 0, InformationTheory.IsProbabilityDensity (f t)) →
      ∀ {n : ℕ}, 2 ≤ n → ∃ t > 0, (-1 : ℝ) ^ (n - 1) *
        iteratedDeriv n (fun s ↦ InformationTheory.shannonDiffEntropy (f s)) t < 0 := by
  have hp1 : p < 1 := by linarith
  obtain ⟨R₀, hR₀, hpos⟩ := kacEntropyProdDeriv_pos_eventually hp0 hp_half
  refine ⟨R₀, hR₀, fun R hR {f} hf hprob {n} hn ↦ ?_⟩
  have hR1 : 1 ≤ R := by linarith
  obtain ⟨t, ht, hneg⟩ := exists_pos_entropy_higherDeriv_violation hR1 hp0 hp1.le
    (hpos R hR hR1) hn
  refine ⟨t, ht, ?_⟩
  have heq : (fun s ↦ InformationTheory.shannonDiffEntropy (f s)) =ᶠ[𝓝 t]
      fun s ↦ InformationTheory.shannonDiffEntropy (kacFlow p R hR1 s) := by
    filter_upwards [Ici_mem_nhds ht] with s hs
    exact shannonDiffEntropy_eq_of_isKacMildSolution hR1 hp0.le hp1.le hf hprob s hs
  rwa [heq.iteratedDeriv_eq]

private theorem iteratedDerivWithin_Ici_comp_add_sub_const {h : ℝ → ℝ} {t₀ c : ℝ} (ht₀ : 0 < t₀)
    {n : ℕ} (hn : 1 ≤ n) (hh : ContDiffOn ℝ n h (Set.Ici 0)) :
    iteratedDerivWithin n (fun s : ℝ ↦ h (t₀ + s) - c) (Set.Ici 0) 0 =
      iteratedDeriv n h t₀ := by
  have hcontAt : ContDiffAt ℝ n h t₀ := hh.contDiffAt (Ici_mem_nhds ht₀)
  have h1 : ContDiffAt ℝ n (fun s : ℝ ↦ h (t₀ + s)) 0 := by
    have hadd : ContDiffAt ℝ n (fun s : ℝ ↦ t₀ + s) 0 := contDiffAt_const.add contDiffAt_id
    have hcomp : ContDiffAt ℝ n (h ∘ fun s : ℝ ↦ t₀ + s) 0 :=
      ContDiffAt.comp (x := (0 : ℝ)) (g := h) (f := fun s : ℝ ↦ t₀ + s)
        (by simpa only [add_zero] using hcontAt) hadd
    exact hcomp
  have hcomp_contAt : ContDiffAt ℝ n (fun s : ℝ ↦ h (t₀ + s) - c) 0 :=
    h1.sub contDiffAt_const
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) hcomp_contAt le_rfl]
  have hsub : (fun s : ℝ ↦ h (t₀ + s) - c) =
      (fun s : ℝ ↦ h (t₀ + s)) - fun _ : ℝ ↦ c := rfl
  rw [hsub, iteratedDeriv_sub h1 contDiffAt_const]
  have hc0 : iteratedDeriv n (fun _ : ℝ ↦ c) 0 = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [iteratedDeriv_succ', deriv_const']
    exact iteratedDeriv_const_zero (x := (0 : ℝ))
  rw [hc0, sub_zero]
  have hshift := iteratedDeriv_comp_const_add n h t₀
  exact (congrFun hshift 0).trans (by rw [add_zero])

/-- **Corollary 5.2 (`cor:higher`, `\eqref{eq:initial-higher}`), part 2**:
for each integer $n \ge 2$, there exist a smooth, strictly positive, even, rapidly decreasing
(`SchwartzMap ℝ ℝ`) probability density $g_n$ with unit second moment
$\int_{\mathbb{R}} v^2 g_n(v)\,dv = 1$ and a global probability-density mild solution $u_n(s)$ of
the Kac equation with $u_n(0) = g_n$ such that
$$(-1)^{n-1} \left.\frac{\mathrm{d}^n}{\mathrm{d}s^n} H(u_n(s))\right|_{s = 0} < 0,$$
where the derivative at $s = 0$ is taken from the right (`iteratedDerivWithin n _ (Set.Ici 0) 0`).
-/
theorem exists_unitSecondMoment_initial_higherDeriv_violation {n : ℕ} (hn : 2 ≤ n) :
    ∃ (g : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
      InformationTheory.IsProbabilityDensity g ∧
      InformationTheory.HasFiniteSecondMoment g ∧
      InformationTheory.densitySecondMoment g = 1 ∧
      (∀ v : ℝ, 0 < g v) ∧
      (∀ v : ℝ, g (-v) = g v) ∧
      ContDiff ℝ ∞ g ∧
      (∃ gS : SchwartzMap ℝ ℝ, (gS : ℝ → ℝ) = g) ∧
      u 0 = g ∧
      IsKacMildSolution g u ∧
      (∀ s ≥ 0, InformationTheory.IsProbabilityDensity (u s)) ∧
      (∀ s ≥ 0, InformationTheory.HasFiniteSecondMoment (u s)) ∧
      (∀ s ≥ 0, InformationTheory.densitySecondMoment (u s) = 1) ∧
      (∀ s ≥ 0, ∀ v : ℝ, 0 < u s v) ∧
      (∀ s ≥ 0, ∀ v : ℝ, u s (-v) = u s v) ∧
      (∀ s ≥ 0, ContDiff ℝ ∞ (u s)) ∧
      (∀ s ≥ 0, ∃ uS : SchwartzMap ℝ ℝ, (uS : ℝ → ℝ) = u s) ∧
      ContDiffOn ℝ ∞ (fun s ↦ InformationTheory.shannonDiffEntropy (u s)) (Set.Ici 0) ∧
      (-1 : ℝ) ^ (n - 1) * iteratedDerivWithin n
        (fun s ↦ InformationTheory.shannonDiffEntropy (u s)) (Set.Ici 0) 0 < 0 := by
  let p : ℝ := 1 / 4
  have hp0 : 0 < p := by norm_num
  have hp_half : p < 1 / 2 := by norm_num
  have hp1 : p < 1 := by norm_num
  obtain ⟨R₀, hR₀, hpos_deriv⟩ := kacEntropyProdDeriv_pos_eventually hp0 hp_half
  let R : ℝ := R₀
  have hR1 : 1 ≤ R := by linarith
  have hE_pos : 0 < 1 - p + p * R := by nlinarith
  let lam : ℝ := Real.sqrt (1 - p + p * R)
  have hlam : 0 < lam := Real.sqrt_pos.mpr hE_pos
  obtain ⟨tₙ, htₙ_pos, hneg⟩ := exists_pos_entropy_higherDeriv_violation hR1 hp0 hp1.le
    (hpos_deriv R le_rfl hR1) hn
  let f : ℝ → ℝ → ℝ := kacFlow p R hR1
  let g : ℝ → ℝ := InformationTheory.dilateDensity lam (f tₙ)
  let u : ℝ → ℝ → ℝ := fun s ↦ InformationTheory.dilateDensity lam (f (tₙ + s))
  have hmom_scale : lam ^ (-2 : ℝ) * (1 - p + p * R) = 1 := by
    have hsq : lam ^ 2 = 1 - p + p * R := Real.sq_sqrt hE_pos.le
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlam.le,
      Real.rpow_natCast, hsq, inv_mul_cancel₀ hE_pos.ne']
  have hH_eq (s : ℝ) (hs : 0 ≤ s) :
      InformationTheory.shannonDiffEntropy (u s) =
        InformationTheory.shannonDiffEntropy (f (tₙ + s)) - Real.log lam := by
    have hts : 0 ≤ tₙ + s := by linarith
    have hdil := shannonDiffEntropy_dilateDensity hlam
      (kacFlow_isProbabilityDensity hR1 hp0.le hp1.le hts)
      (integrable_kacFlow_mul_log hR1 hp0 hp1.le hts)
    simpa only [u, Module.finrank_self, Nat.cast_one, one_mul] using hdil
  have hH_contDiff_rhs : ContDiffOn ℝ ∞
      (fun s : ℝ ↦ InformationTheory.shannonDiffEntropy (f (tₙ + s)) - Real.log lam)
      (Set.Ici 0) := by
    have hadd_cont : ContDiffOn ℝ ∞ (fun s : ℝ ↦ tₙ + s) (Set.Ici 0) :=
      contDiffOn_const.add contDiffOn_id
    have hmaps : MapsTo (fun s : ℝ ↦ tₙ + s) (Set.Ici 0) (Set.Ici 0) := fun s hs ↦ by
      simp only [Set.mem_Ici] at hs ⊢; linarith
    exact ((shannonDiffEntropy_kacFlow_contDiffOn hR1 hp0 hp1.le).comp hadd_cont hmaps).sub
      contDiffOn_const
  have hH_contDiff : ContDiffOn ℝ ∞
      (fun s ↦ InformationTheory.shannonDiffEntropy (u s)) (Set.Ici 0) :=
    hH_contDiff_rhs.congr hH_eq
  have hderiv_eq : iteratedDerivWithin n (fun s ↦ InformationTheory.shannonDiffEntropy (u s))
      (Set.Ici 0) 0 =
      iteratedDeriv n (fun s ↦ InformationTheory.shannonDiffEntropy (f s)) tₙ := by
    rw [iteratedDerivWithin_congr (fun s hs ↦ hH_eq s hs) le_rfl]
    exact iteratedDerivWithin_Ici_comp_add_sub_const htₙ_pos (by omega)
      ((shannonDiffEntropy_kacFlow_contDiffOn hR1 hp0 hp1.le).of_le (by simp))
  refine ⟨g, u,
    isProbabilityDensity_dilateDensity hlam.ne'
      (kacFlow_isProbabilityDensity hR1 hp0.le hp1.le htₙ_pos.le),
    hasFiniteSecondMoment_dilateDensity hlam.ne'
      (kacFlow_hasFiniteSecondMoment hR1 hp0.le hp1.le htₙ_pos.le),
    by rw [densitySecondMoment_dilateDensity hlam,
      kacFlow_secondMoment hR1 hp0.le hp1.le htₙ_pos.le, hmom_scale],
    fun v ↦ by
      dsimp only [g, f]
      rw [dilateDensity_of_pos hlam, Module.finrank_self, pow_one, smul_eq_mul]
      exact mul_pos hlam (kacFlow_pos hR1 hp0 hp1.le htₙ_pos.le _),
    fun v ↦ by
      dsimp only [g, f]
      simp only [dilateDensity_of_pos hlam, Module.finrank_self, pow_one, smul_eq_mul, mul_neg]
      rw [kacFlow_even p R hR1 tₙ (lam * v)],
    by
      have hfun : g = (lam ^ (1 : ℕ)) • fun v : ℝ ↦ f tₙ (lam * v) := funext fun v ↦ by
        dsimp only [g]
        rw [dilateDensity_of_pos hlam, Module.finrank_self, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      rw [hfun]
      exact contDiff_const.mul ((kacFlow_contDiff_space hR1 hp0.le hp1.le htₙ_pos.le).comp
        (contDiff_const.mul contDiff_id)),
    ⟨dilateSchwartz hlam (kacFlowSchwartz p R hR1 hp0.le hp1.le tₙ htₙ_pos.le), funext fun v ↦ by
      dsimp only [g, f]
      rw [dilateSchwartz_apply]
      simp only [dilateDensity_of_pos hlam, Module.finrank_self, pow_one, smul_eq_mul,
        kacFlowSchwartz_apply]⟩,
    by simp only [u, g, add_zero],
    isKacMildSolution_dilateDensity hlam
      (isKacMildSolution_add (kacFlow_isKacMildSolution p R hR1 hp0.le hp1.le) htₙ_pos.le),
    fun s hs ↦ isProbabilityDensity_dilateDensity hlam.ne'
      (kacFlow_isProbabilityDensity hR1 hp0.le hp1.le (by linarith)),
    fun s hs ↦ hasFiniteSecondMoment_dilateDensity hlam.ne'
      (kacFlow_hasFiniteSecondMoment hR1 hp0.le hp1.le (by linarith)),
    fun s hs ↦ by
      rw [densitySecondMoment_dilateDensity hlam,
        kacFlow_secondMoment hR1 hp0.le hp1.le (by linarith), hmom_scale],
    fun s hs v ↦ by
      dsimp only [u, f]
      rw [dilateDensity_of_pos hlam, Module.finrank_self, pow_one, smul_eq_mul]
      exact mul_pos hlam (kacFlow_pos hR1 hp0 hp1.le (by linarith) _),
    fun s hs v ↦ by
      dsimp only [u, f]
      simp only [dilateDensity_of_pos hlam, Module.finrank_self, pow_one, smul_eq_mul, mul_neg]
      rw [kacFlow_even p R hR1 (tₙ + s) (lam * v)],
    fun s hs ↦ by
      have hfun : u s = (lam ^ (1 : ℕ)) • fun v : ℝ ↦ f (tₙ + s) (lam * v) := funext fun v ↦ by
        dsimp only [u]
        rw [dilateDensity_of_pos hlam, Module.finrank_self, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      rw [hfun]
      exact contDiff_const.mul ((kacFlow_contDiff_space hR1 hp0.le hp1.le (by linarith)).comp
        (contDiff_const.mul contDiff_id)),
    fun s hs ↦ ⟨dilateSchwartz hlam (kacFlowSchwartz p R hR1 hp0.le hp1.le (tₙ + s) (by linarith)),
      funext fun v ↦ by
        dsimp only [u, f]
        rw [dilateSchwartz_apply]
        simp only [dilateDensity_of_pos hlam, Module.finrank_self, pow_one, smul_eq_mul,
          kacFlowSchwartz_apply]⟩,
    hH_contDiff, ?_⟩
  rwa [hderiv_eq]

/-- **Refutation of McKean's universal higher-order alternating-sign conjecture**
(Section 1, lines 68–69 & 134–142; Corollary 5.2): for every $n \ge 2$, it is false that
$(-1)^{n-1} \frac{\mathrm{d}^n}{\mathrm{d}t^n} H(f(t)) \ge 0$ holds at all $t \ge 0$ for every
smooth, strictly positive, even, unit-second-moment Kac solution. -/
theorem not_mckean_higher_entropy_alternating {n : ℕ} (hn : 2 ≤ n) :
    ¬ (∀ (f₀ : ℝ → ℝ) (f : ℝ → ℝ → ℝ),
      InformationTheory.IsProbabilityDensity f₀ →
      InformationTheory.HasFiniteSecondMoment f₀ →
      InformationTheory.densitySecondMoment f₀ = 1 →
      (∀ v : ℝ, 0 < f₀ v) →
      (∀ v : ℝ, f₀ (-v) = f₀ v) →
      ContDiff ℝ ∞ f₀ →
      IsKacMildSolution f₀ f →
      (∀ t ≥ 0, InformationTheory.IsProbabilityDensity (f t)) →
      ∀ t ≥ 0, 0 ≤ (-1 : ℝ) ^ (n - 1) *
        iteratedDerivWithin n (fun s ↦ InformationTheory.shannonDiffEntropy (f s)) (Set.Ici 0) t) :=
  by
  intro hall
  obtain ⟨g, u, hg_prob, hg_mom, hg_one, hg_pos, hg_even, hg_smooth, _, _, hu_mild, hu_prob,
    _, _, _, _, _, _, _, hneg⟩ := exists_unitSecondMoment_initial_higherDeriv_violation hn
  have hge := hall g u hg_prob hg_mom hg_one hg_pos hg_even hg_smooth hu_mild hu_prob 0 le_rfl
  linarith

end Papers.arxiv_2609_06290
