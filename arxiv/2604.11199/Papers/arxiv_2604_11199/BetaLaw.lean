module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan Greaves, "Extended One-Liners for the
   Beta, Gamma, and Dirichlet Distributions with Shape Parameters Below One", arXiv:2604.11199
   (v1), https://arxiv.org/abs/2604.11199v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11199.BetaDensity

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exact $\mathrm{Beta}(a, 1 - a)$ Law (Theorem 1), Two-Uniform Law, and Theoretical Moments

This module completes the proof of Theorem 1, the two-uniform Algorithm 2
law, and the Section 4 theoretical moment formulas from Dylan Greaves,
*Extended One-Liners for the Beta, Gamma, and Dirichlet Distributions with Shape Parameters Below
One* (`arXiv:2604.11199v1`):

1. **Integration by parts (`algorithm.tex`, lines 161–176)**:
   - Interval integrability of $\frac{1 - \alpha_a(p)}{1 - p} f_P(p)$ and $p g'(p)$ on $0..b$, and
     of $\frac{\alpha_a(p)}{p} f_P(p)$ and $(1 - p) g'(p)$ on $b..1$.
   - Finite-$\epsilon$ and full-interval integration by parts on $[\epsilon, b]$, $[0, b]$,
     $[b, 1 - \epsilon]$, and $[b, 1]$ (`intervalIntegral_mul_deriv_betaPDFReal_eps`,
     `intervalIntegral_mul_deriv_betaPDFReal_left`,
     `intervalIntegral_one_sub_mul_deriv_betaPDFReal_eps`,
     `intervalIntegral_one_sub_mul_deriv_betaPDFReal_right`).
2. **Marginal density identity and Theorem 1 (`algorithm.tex`, lines 38–42 and 122–184)**:
   - Marginal density definition `marginalBetaPDFReal a b` (Equation `(4)` /
     `\label{eq:fb-marginal}`) and exact identity
     `marginalBetaPDFReal a b = betaPDFReal a (1 - a) b` (`marginalBetaPDFReal_eq_betaPDFReal`,
     `lintegral_condMixturePDF_mul_proposalPDF`).
   - **Theorem 1**: measure-level and random-variable `HasLaw` proofs that
     Algorithm 1 generates $\mathrm{Beta}(a, 1 - a)$
     (`map_condMixtureStep_proposalMeasure_prod_uniformMeasure`,
     `map_betaCoreGen_prod_uniformMeasure`, `iIndepFun.hasLaw_betaCoreGen`).
3. **Two-uniform variant law (`appendix.tex`, Algorithm 2 / `\label{alg:beta-compact}`)**:
   - Measure-level and random-variable `HasLaw` proofs that Algorithm 2 generates
     $\mathrm{Beta}(a, 1 - a)$ (`map_betaCompactGen_prod_uniformMeasure`,
     `IndepFun.hasLaw_betaCompactGen`).
4. **Section 4 theoretical moments (`evaluation.tex`, line 1)**:
   - $\mathbb{E}[B^k] = \frac{\prod_{i=0}^{k-1} (a + i)}{k!}$ for all $k \in \mathbb{N}$ and
     explicit closed forms for $k = 1, 2, 3$ (`integral_pow_betaMeasure_one_sub`,
     `integral_pow_one_betaMeasure_one_sub`, `integral_pow_two_betaMeasure_one_sub`,
     `integral_pow_three_betaMeasure_one_sub`).

## Source correspondence

- `algorithm.tex`:
  - Lines 38–42 (`\label{thm:beta-law}`, Theorem 1): `map_betaCoreGen_prod_uniformMeasure`,
    `iIndepFun.hasLaw_betaCoreGen`.
  - Lines 122–127 (`\label{eq:fb-marginal}`, Equation `(4)`): `marginalBetaPDFReal`.
  - Lines 152–184: `intervalIntegral_mul_deriv_betaPDFReal_eps`,
    `intervalIntegral_mul_deriv_betaPDFReal_left`,
    `intervalIntegral_one_sub_mul_deriv_betaPDFReal_eps`,
    `intervalIntegral_one_sub_mul_deriv_betaPDFReal_right`,
    `marginalBetaPDFReal_eq_betaPDFReal`, `lintegral_condMixturePDF_mul_proposalPDF`,
    `map_condMixtureStep_proposalMeasure_prod_uniformMeasure`.
- `appendix.tex`:
  - Lines 14–31 (`\label{alg:beta-compact}`, Algorithm 2):
    `map_betaCompactGen_prod_uniformMeasure`, `IndepFun.hasLaw_betaCompactGen`.
- `evaluation.tex`:
  - Line 1: `integral_pow_betaMeasure_one_sub`, `integral_pow_one_betaMeasure_one_sub`,
    `integral_pow_two_betaMeasure_one_sub`, `integral_pow_three_betaMeasure_one_sub`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2604_11199

/-! ### 1. Interval Integrability and Integration by Parts (`algorithm.tex`, lines 161–176) -/

/-- Interval integrability of $\frac{1 - \alpha_a(p)}{1 - p} f_P(p)$ on $0..b$ for $0 < a < 1$ and
$0 \le b < 1$ (bounded by $\frac{1}{1 - b} f_P(p)$ via Lemma 2). -/
theorem intervalIntegrable_one_sub_alphaWeight_mul_proposalPDFReal {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    IntervalIntegrable (fun p : ℝ ↦ ((1 - alphaWeight a p) / (1 - p)) * proposalPDFReal a p)
      volume 0 b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hb0]
  have h1b : 0 < 1 - b := sub_pos.mpr hb1
  have hdom : IntegrableOn (fun p : ℝ ↦ (1 / (1 - b)) * proposalPDFReal a p) (Ioo 0 b) volume :=
    ((integrable_proposalPDFReal ha0 ha1).const_mul (1 / (1 - b))).integrableOn
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ ↦ ((1 - alphaWeight a p) / (1 - p)) * proposalPDFReal a p)
      (volume.restrict (Ioo 0 b)) :=
    (((measurable_const.sub (measurable_alphaWeight a)).div
      (measurable_const.sub measurable_id)).mul (measurable_proposalPDFReal a)).aestronglyMeasurable
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
  have hp1 : p < 1 := lt_trans hp.2 hb1
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hA := alphaWeight_mem_Ioo ha0 ha1 hp.1 hp1
  have hfP : 0 ≤ proposalPDFReal a p := proposalPDFReal_nonneg ha0 ha1 p
  have h1A_pos : 0 < 1 - alphaWeight a p := sub_pos.mpr hA.2
  have h1A_le : 1 - alphaWeight a p ≤ 1 := by linarith [hA.1]
  rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg h1A_pos.le h1p.le) hfP)]
  refine mul_le_mul_of_nonneg_right ?_ hfP
  calc (1 - alphaWeight a p) / (1 - p)
      ≤ 1 / (1 - p) := div_le_div_of_nonneg_right h1A_le h1p.le
    _ ≤ 1 / (1 - b) := one_div_le_one_div_of_le h1b (by linarith [hp.2])

/-- Interval integrability of $\frac{\alpha_a(p)}{p} f_P(p)$ on $b..1$ for $0 < a < 1$ and
$0 < b \le 1$ (bounded by $\frac{1}{b} f_P(p)$ via Lemma 2). -/
theorem intervalIntegrable_alphaWeight_div_mul_proposalPDFReal {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b ≤ 1) :
    IntervalIntegrable (fun p : ℝ ↦ (alphaWeight a p / p) * proposalPDFReal a p)
      volume b 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hb1]
  have hdom : IntegrableOn (fun p : ℝ ↦ (1 / b) * proposalPDFReal a p) (Ioo b 1) volume :=
    ((integrable_proposalPDFReal ha0 ha1).const_mul (1 / b)).integrableOn
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ ↦ (alphaWeight a p / p) * proposalPDFReal a p)
      (volume.restrict (Ioo b 1)) :=
    (((measurable_alphaWeight a).div measurable_id).mul
      (measurable_proposalPDFReal a)).aestronglyMeasurable
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
  have hp0 : 0 < p := lt_trans hb0 hp.1
  have hA := alphaWeight_mem_Ioo ha0 ha1 hp0 hp.2
  have hfP : 0 ≤ proposalPDFReal a p := proposalPDFReal_nonneg ha0 ha1 p
  rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg hA.1.le hp0.le) hfP)]
  refine mul_le_mul_of_nonneg_right ?_ hfP
  calc alphaWeight a p / p
      ≤ 1 / p := div_le_div_of_nonneg_right hA.2.le hp0.le
    _ ≤ 1 / b := one_div_le_one_div_of_le hb0 hp.1.le

/-- Interval integrability of $p g'(p)$ on $0..b$ for $0 < a < 1$ and $0 \le b < 1$. -/
theorem intervalIntegrable_mul_deriv_betaPDFReal_one_sub {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    IntervalIntegrable (fun p : ℝ ↦ p * deriv (betaPDFReal a (1 - a)) p) volume 0 b := by
  have h1 := intervalIntegrable_one_sub_alphaWeight_mul_proposalPDFReal ha0 ha1 hb0 hb1
  have h2 : IntervalIntegrable (proposalPDFReal a) volume 0 b :=
    (integrable_proposalPDFReal ha0 ha1).intervalIntegrable
  have hsub := h1.sub h2
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hb0] at hsub ⊢
  refine hsub.congr_fun (fun p hp ↦ ?_) measurableSet_Ioo
  have h := one_sub_alphaWeight_div_mul_proposalPDFReal ha0 ha1 hp.1 (lt_trans hp.2 hb1)
  linarith

/-- Interval integrability of $(1 - p) g'(p)$ on $b..1$ for $0 < a < 1$ and $0 < b \le 1$. -/
theorem intervalIntegrable_one_sub_mul_deriv_betaPDFReal_one_sub {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b ≤ 1) :
    IntervalIntegrable (fun p : ℝ ↦ (1 - p) * deriv (betaPDFReal a (1 - a)) p) volume b 1 := by
  have h1 : IntervalIntegrable (proposalPDFReal a) volume b 1 :=
    (integrable_proposalPDFReal ha0 ha1).intervalIntegrable
  have h2 := intervalIntegrable_alphaWeight_div_mul_proposalPDFReal ha0 ha1 hb0 hb1
  have hsub := h1.sub h2
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hb1] at hsub ⊢
  refine hsub.congr_fun (fun p hp ↦ ?_) measurableSet_Ioo
  have h := alphaWeight_div_mul_proposalPDFReal ha0 ha1 (lt_trans hb0 hp.1) hp.2
  linarith

/-- **Finite-$\epsilon$ integration by parts on $[\epsilon, b]$ (`algorithm.tex`, line 164)**:
For $0 < a < 1$ and $0 < \epsilon \le b < 1$,
$$\int_\epsilon^b p g'(p) \, dp = b g(b) - \epsilon g(\epsilon) - \int_\epsilon^b g(p) \, dp.$$ -/
theorem intervalIntegral_mul_deriv_betaPDFReal_eps {a ε b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hε0 : 0 < ε) (hεb : ε ≤ b) (hb1 : b < 1) :
    (∫ p in ε..b, p * deriv (betaPDFReal a (1 - a)) p) =
      b * betaPDFReal a (1 - a) b - ε * betaPDFReal a (1 - a) ε -
        ∫ p in ε..b, betaPDFReal a (1 - a) p := by
  have hb0 : 0 < b := lt_of_lt_of_le hε0 hεb
  have hcont : ContinuousOn (mulBetaPDFReal a) (Icc ε b) :=
    (continuousOn_mulBetaPDFReal ha0 hb1).mono (Icc_subset_Icc_left hε0.le)
  have hderiv : ∀ p ∈ Ioo ε b, HasDerivWithinAt (mulBetaPDFReal a)
      (betaPDFReal a (1 - a) p + p * deriv (betaPDFReal a (1 - a)) p) (Ioi p) p :=
    fun p hp ↦ (hasDerivAt_mulBetaPDFReal (lt_trans hε0 hp.1) (lt_trans hp.2 hb1)).hasDerivWithinAt
  have hint_g : IntervalIntegrable (betaPDFReal a (1 - a)) volume ε b :=
    (integrable_betaPDFReal_one_sub ha0 ha1).intervalIntegrable
  have hint_pg' : IntervalIntegrable (fun p : ℝ ↦ p * deriv (betaPDFReal a (1 - a)) p) volume ε b :=
    (intervalIntegrable_mul_deriv_betaPDFReal_one_sub ha0 ha1 hb0.le hb1).mono_set
      (uIcc_subset_uIcc (by rw [uIcc_of_le hb0.le]; exact ⟨hε0.le, hεb⟩)
        (right_mem_uIcc : b ∈ uIcc 0 b))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hεb hcont hderiv
    (hint_g.add hint_pg')
  rw [intervalIntegral.integral_add hint_g hint_pg', mulBetaPDFReal_of_mem_Ioo hb0 hb1,
    mulBetaPDFReal_of_mem_Ioo hε0 (lt_of_le_of_lt hεb hb1)] at hftc
  linarith

/-- **Full-interval integration by parts on $[0, b]$ (`algorithm.tex`, lines 164–166)**:
For $0 < a < 1$ and $0 < b < 1$,
$$\int_0^b p g'(p) \, dp = b g(b) - \int_0^b g(p) \, dp.$$ -/
theorem intervalIntegral_mul_deriv_betaPDFReal_left {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) :
    (∫ p in (0 : ℝ)..b, p * deriv (betaPDFReal a (1 - a)) p) =
      b * betaPDFReal a (1 - a) b - ∫ p in (0 : ℝ)..b, betaPDFReal a (1 - a) p := by
  have hcont : ContinuousOn (mulBetaPDFReal a) (Icc 0 b) :=
    continuousOn_mulBetaPDFReal ha0 hb1
  have hderiv : ∀ p ∈ Ioo 0 b, HasDerivWithinAt (mulBetaPDFReal a)
      (betaPDFReal a (1 - a) p + p * deriv (betaPDFReal a (1 - a)) p) (Ioi p) p :=
    fun p hp ↦ (hasDerivAt_mulBetaPDFReal hp.1 (lt_trans hp.2 hb1)).hasDerivWithinAt
  have hint_g : IntervalIntegrable (betaPDFReal a (1 - a)) volume 0 b :=
    (integrable_betaPDFReal_one_sub ha0 ha1).intervalIntegrable
  have hint_pg' : IntervalIntegrable (fun p : ℝ ↦ p * deriv (betaPDFReal a (1 - a)) p) volume 0 b :=
    intervalIntegrable_mul_deriv_betaPDFReal_one_sub ha0 ha1 hb0.le hb1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hb0.le hcont hderiv
    (hint_g.add hint_pg')
  rw [intervalIntegral.integral_add hint_g hint_pg', mulBetaPDFReal_of_mem_Ioo hb0 hb1,
    mulBetaPDFReal_zero, sub_zero] at hftc
  linarith

/-- **Finite-$\epsilon$ integration by parts on $[b, 1 - \epsilon]$ (`algorithm.tex`, line 171)**:
For $0 < a < 1$, $0 < b < 1$, and $0 < \epsilon \le 1 - b$,
$$\int_b^{1 - \epsilon} (1 - p) g'(p) \, dp =
  \epsilon g(1 - \epsilon) - (1 - b) g(b) + \int_b^{1 - \epsilon} g(p) \, dp.$$ -/
theorem intervalIntegral_one_sub_mul_deriv_betaPDFReal_eps {a b ε : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hε0 : 0 < ε) (hbε : b ≤ 1 - ε) :
    (∫ p in b..(1 - ε), (1 - p) * deriv (betaPDFReal a (1 - a)) p) =
      ε * betaPDFReal a (1 - a) (1 - ε) - (1 - b) * betaPDFReal a (1 - a) b +
        ∫ p in b..(1 - ε), betaPDFReal a (1 - a) p := by
  have hb1 : b < 1 := by linarith
  have hcont : ContinuousOn (oneSubMulBetaPDFReal a) (Icc b (1 - ε)) :=
    (continuousOn_oneSubMulBetaPDFReal ha1 hb0).mono (Icc_subset_Icc_right (by linarith))
  have hderiv : ∀ p ∈ Ioo b (1 - ε), HasDerivWithinAt (oneSubMulBetaPDFReal a)
      ((1 - p) * deriv (betaPDFReal a (1 - a)) p - betaPDFReal a (1 - a) p) (Ioi p) p :=
    fun p hp ↦
      (hasDerivAt_oneSubMulBetaPDFReal (lt_trans hb0 hp.1) (by linarith [hp.2])).hasDerivWithinAt
  have hint_g : IntervalIntegrable (betaPDFReal a (1 - a)) volume b (1 - ε) :=
    (integrable_betaPDFReal_one_sub ha0 ha1).intervalIntegrable
  have hint_1pg' :
      IntervalIntegrable (fun p : ℝ ↦ (1 - p) * deriv (betaPDFReal a (1 - a)) p) volume b (1 - ε) :=
    (intervalIntegrable_one_sub_mul_deriv_betaPDFReal_one_sub ha0 ha1 hb0 hb1.le).mono_set
      (uIcc_subset_uIcc (left_mem_uIcc : b ∈ uIcc b 1)
        (by rw [uIcc_of_le hb1.le]; exact ⟨hbε, by linarith⟩))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hbε hcont hderiv
    (hint_1pg'.sub hint_g)
  rw [intervalIntegral.integral_sub hint_1pg' hint_g,
    oneSubMulBetaPDFReal_of_mem_Ioo (lt_of_lt_of_le hb0 hbε) (by linarith),
    oneSubMulBetaPDFReal_of_mem_Ioo hb0 hb1, sub_sub_cancel] at hftc
  linarith

/-- **Full-interval integration by parts on $[b, 1]$ (`algorithm.tex`, lines 171–173)**:
For $0 < a < 1$ and $0 < b < 1$,
$$\int_b^1 (1 - p) g'(p) \, dp = -(1 - b) g(b) + \int_b^1 g(p) \, dp.$$ -/
theorem intervalIntegral_one_sub_mul_deriv_betaPDFReal_right {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) :
    (∫ p in b..1, (1 - p) * deriv (betaPDFReal a (1 - a)) p) =
      -(1 - b) * betaPDFReal a (1 - a) b + ∫ p in b..1, betaPDFReal a (1 - a) p := by
  have hcont : ContinuousOn (oneSubMulBetaPDFReal a) (Icc b 1) :=
    continuousOn_oneSubMulBetaPDFReal ha1 hb0
  have hderiv : ∀ p ∈ Ioo b 1, HasDerivWithinAt (oneSubMulBetaPDFReal a)
      ((1 - p) * deriv (betaPDFReal a (1 - a)) p - betaPDFReal a (1 - a) p) (Ioi p) p :=
    fun p hp ↦ (hasDerivAt_oneSubMulBetaPDFReal (lt_trans hb0 hp.1) hp.2).hasDerivWithinAt
  have hint_g : IntervalIntegrable (betaPDFReal a (1 - a)) volume b 1 :=
    (integrable_betaPDFReal_one_sub ha0 ha1).intervalIntegrable
  have hint_1pg' :
      IntervalIntegrable (fun p : ℝ ↦ (1 - p) * deriv (betaPDFReal a (1 - a)) p) volume b 1 :=
    intervalIntegrable_one_sub_mul_deriv_betaPDFReal_one_sub ha0 ha1 hb0 hb1.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hb1.le hcont hderiv
    (hint_1pg'.sub hint_g)
  rw [intervalIntegral.integral_sub hint_1pg' hint_g,
    oneSubMulBetaPDFReal_of_mem_Ioo hb0 hb1, oneSubMulBetaPDFReal_one] at hftc
  linarith

/-! ### 5. Marginal Density Identity $f_B(b) = g(b)$ and Theorem 1 -/

/-- The marginal real density $f_B(b)$ of $B$ defined by Equation `(4)` (`\label{eq:fb-marginal}`,
`algorithm.tex`, lines 124–126):
$$f_B(b) = \int_b^1 \frac{\alpha_a(p)}{p} f_P(p) \, dp +
  \int_0^b \frac{1 - \alpha_a(p)}{1 - p} f_P(p) \, dp \qquad (0 < b < 1).$$ -/
def marginalBetaPDFReal (a b : ℝ) : ℝ :=
  if 0 < b ∧ b < 1 then
    (∫ p in b..1, (alphaWeight a p / p) * proposalPDFReal a p) +
      (∫ p in (0 : ℝ)..b, ((1 - alphaWeight a p) / (1 - p)) * proposalPDFReal a p)
  else
    0

/-- **Marginal density identity (`algorithm.tex`, lines 153–183)**:
For $0 < a < 1$ and every $b \in \mathbb{R}$,
`marginalBetaPDFReal a b = betaPDFReal a (1 - a) b`. -/
theorem marginalBetaPDFReal_eq_betaPDFReal {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (b : ℝ) :
    marginalBetaPDFReal a b = betaPDFReal a (1 - a) b := by
  by_cases hb : 0 < b ∧ b < 1
  · rcases hb with ⟨hb0, hb1⟩
    rw [marginalBetaPDFReal, ite_eq_left ⟨hb0, hb1⟩]
    have hcongr1 : (∫ p in b..1, (alphaWeight a p / p) * proposalPDFReal a p) =
        ∫ p in b..1, (proposalPDFReal a p - (1 - p) * deriv (betaPDFReal a (1 - a)) p) := by
      rw [intervalIntegral.integral_of_le hb1.le, intervalIntegral.integral_of_le hb1.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun p hp ↦
        alphaWeight_div_mul_proposalPDFReal ha0 ha1 (lt_trans hb0 hp.1) hp.2
    have hcongr2 : (∫ p in (0 : ℝ)..b, ((1 - alphaWeight a p) / (1 - p)) * proposalPDFReal a p) =
        ∫ p in (0 : ℝ)..b, (proposalPDFReal a p + p * deriv (betaPDFReal a (1 - a)) p) := by
      rw [intervalIntegral.integral_of_le hb0.le, intervalIntegral.integral_of_le hb0.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun p hp ↦
        one_sub_alphaWeight_div_mul_proposalPDFReal ha0 ha1 hp.1 (lt_trans hp.2 hb1)
    have hint_fP := integrable_proposalPDFReal ha0 ha1
    have hint_g := integrable_betaPDFReal_one_sub ha0 ha1
    have hint_pg' := intervalIntegrable_mul_deriv_betaPDFReal_one_sub ha0 ha1 hb0.le hb1
    have hint_1pg' := intervalIntegrable_one_sub_mul_deriv_betaPDFReal_one_sub ha0 ha1 hb0 hb1.le
    rw [hcongr1, hcongr2,
      intervalIntegral.integral_sub hint_fP.intervalIntegrable hint_1pg',
      intervalIntegral.integral_add hint_fP.intervalIntegrable hint_pg']
    have hsum_fP : (∫ p in (0 : ℝ)..b, proposalPDFReal a p) +
        (∫ p in b..1, proposalPDFReal a p) = 1 := by
      rw [intervalIntegral.integral_add_adjacent_intervals
        hint_fP.intervalIntegrable hint_fP.intervalIntegrable,
        intervalIntegral_proposalPDFReal_zero_one ha0 ha1]
    have hsum_g : (∫ p in (0 : ℝ)..b, betaPDFReal a (1 - a) p) +
        (∫ p in b..1, betaPDFReal a (1 - a) p) = 1 := by
      rw [intervalIntegral.integral_add_adjacent_intervals
        hint_g.intervalIntegrable hint_g.intervalIntegrable,
        intervalIntegral_betaPDFReal_one_sub_zero_one ha0 ha1]
    rw [intervalIntegral_mul_deriv_betaPDFReal_left ha0 ha1 hb0 hb1,
      intervalIntegral_one_sub_mul_deriv_betaPDFReal_right ha0 ha1 hb0 hb1]
    linarith
  · rw [marginalBetaPDFReal, ite_eq_right hb, betaPDFReal, ite_eq_right hb]

/-- For $0 < a < 1$ and $b \in \mathbb{R}$, integrating `condMixturePDF a p b * proposalPDF a p`
over $p \in \mathbb{R}$ yields `betaPDF a (1 - a) b` (`algorithm.tex`, Equation `(4)` and line 182).
-/
theorem lintegral_condMixturePDF_mul_proposalPDF {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (b : ℝ) :
    (∫⁻ p : ℝ, condMixturePDF a p b * proposalPDF a p) = betaPDF a (1 - a) b := by
  by_cases hb : 0 < b ∧ b < 1
  · rcases hb with ⟨hb0, hb1⟩
    have hslice : ∀ p : ℝ, condMixturePDF a p b * proposalPDF a p =
        (Ioo b 1).indicator
          (fun p ↦ ENNReal.ofReal ((alphaWeight a p / p) * proposalPDFReal a p)) p +
        (Ioo 0 b).indicator
          (fun p ↦ ENNReal.ofReal (((1 - alphaWeight a p) / (1 - p)) * proposalPDFReal a p)) p := by
      intro p
      by_cases hp : 0 < p ∧ p < 1
      · rcases hp with ⟨hp0, hp1⟩
        have hA := alphaWeight_mem_Ioo ha0 ha1 hp0 hp1
        rcases lt_trichotomy b p with hbp | rfl | hpb
        · have hmem1 : p ∈ Ioo b 1 := ⟨hbp, hp1⟩
          have hmem2 : p ∉ Ioo 0 b := fun h ↦ not_lt_of_ge h.2.le hbp
          rw [indicator_of_mem hmem1, indicator_of_notMem hmem2, add_zero,
            condMixturePDF_def, condMixturePDFReal_def, ite_eq_left ⟨hb0, hbp⟩, proposalPDF_def,
            ← ENNReal.ofReal_mul (div_nonneg hA.1.le hp0.le)]
        · have hmem1 : b ∉ Ioo b 1 := fun h ↦ h.1.ne rfl
          have hmem2 : b ∉ Ioo 0 b := fun h ↦ h.2.ne rfl
          have hcond1 : ¬ (0 < b ∧ b < b) := fun h ↦ h.2.ne rfl
          have hcond2 : ¬ (b < b ∧ b < 1) := fun h ↦ h.1.ne rfl
          rw [indicator_of_notMem hmem1, indicator_of_notMem hmem2, add_zero,
            condMixturePDF_def, condMixturePDFReal_def, ite_eq_right hcond1, ite_eq_right hcond2,
            ENNReal.ofReal_zero, zero_mul]
        · have hmem1 : p ∉ Ioo b 1 := fun h ↦ not_lt_of_ge h.1.le hpb
          have hmem2 : p ∈ Ioo 0 b := ⟨hp0, hpb⟩
          have hcond1 : ¬ (0 < b ∧ b < p) := fun h ↦ not_lt_of_ge hpb.le h.2
          rw [indicator_of_notMem hmem1, indicator_of_mem hmem2, zero_add,
            condMixturePDF_def, condMixturePDFReal_def, ite_eq_right hcond1,
            ite_eq_left ⟨hpb, hb1⟩, proposalPDF_def,
            ← ENNReal.ofReal_mul (div_nonneg (sub_pos.mpr hA.2).le (sub_pos.mpr hp1).le)]
      · have hmem1 : p ∉ Ioo b 1 := fun h ↦ hp ⟨lt_trans hb0 h.1, h.2⟩
        have hmem2 : p ∉ Ioo 0 b := fun h ↦ hp ⟨h.1, lt_trans h.2 hb1⟩
        rw [indicator_of_notMem hmem1, indicator_of_notMem hmem2, add_zero,
          proposalPDF_def, proposalPDFReal_def, ite_eq_right hp, ENNReal.ofReal_zero, mul_zero]
    have hm1 : Measurable (fun p : ℝ ↦
        ENNReal.ofReal ((alphaWeight a p / p) * proposalPDFReal a p)) :=
      (((measurable_alphaWeight a).div measurable_id).mul
        (measurable_proposalPDFReal a)).ennreal_ofReal
    simp_rw [hslice]
    rw [lintegral_add_left (hm1.indicator measurableSet_Ioo),
      lintegral_indicator measurableSet_Ioo, lintegral_indicator measurableSet_Ioo]
    have hint1 := (intervalIntegrable_alphaWeight_div_mul_proposalPDFReal
      ha0 ha1 hb0 hb1.le).1
    have hint2 := (intervalIntegrable_one_sub_alphaWeight_mul_proposalPDFReal
      ha0 ha1 hb0.le hb1).1
    have hnn1 : 0 ≤ᵐ[volume.restrict (Ioc b 1)]
        fun p : ℝ ↦ (alphaWeight a p / p) * proposalPDFReal a p := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with p hp
      have hp0 : 0 < p := lt_trans hb0 hp.1
      by_cases hp1 : p < 1
      · have hA := alphaWeight_mem_Ioo ha0 ha1 hp0 hp1
        exact mul_nonneg (div_nonneg hA.1.le hp0.le) (proposalPDFReal_nonneg ha0 ha1 p)
      · have hnot : ¬ (0 < p ∧ p < 1) := fun h ↦ hp1 h.2
        rw [proposalPDFReal_def, ite_eq_right hnot, mul_zero]
        exact le_rfl
    have hnn2 : 0 ≤ᵐ[volume.restrict (Ioc 0 b)]
        fun p : ℝ ↦ ((1 - alphaWeight a p) / (1 - p)) * proposalPDFReal a p := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with p hp
      have hp1 : p < 1 := lt_of_le_of_lt hp.2 hb1
      have hA := alphaWeight_mem_Ioo ha0 ha1 hp.1 hp1
      exact mul_nonneg (div_nonneg (sub_pos.mpr hA.2).le (sub_pos.mpr hp1).le)
        (proposalPDFReal_nonneg ha0 ha1 p)
    have hi1 : (∫⁻ p in Ioo b 1,
        ENNReal.ofReal ((alphaWeight a p / p) * proposalPDFReal a p)) =
        ENNReal.ofReal (∫ p in b..1, (alphaWeight a p / p) * proposalPDFReal a p) := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← ofReal_integral_eq_lintegral_ofReal hint1 hnn1,
        intervalIntegral.integral_of_le hb1.le]
    have hi2 : (∫⁻ p in Ioo 0 b,
        ENNReal.ofReal (((1 - alphaWeight a p) / (1 - p)) * proposalPDFReal a p)) =
        ENNReal.ofReal (∫ p in (0 : ℝ)..b,
          ((1 - alphaWeight a p) / (1 - p)) * proposalPDFReal a p) := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← ofReal_integral_eq_lintegral_ofReal hint2 hnn2,
        intervalIntegral.integral_of_le hb0.le]
    have hpos1 : 0 ≤ ∫ p in b..1, (alphaWeight a p / p) * proposalPDFReal a p := by
      rw [intervalIntegral.integral_of_le hb1.le]
      exact setIntegral_nonneg_of_ae_restrict hnn1
    rw [hi1, hi2, ← ENNReal.ofReal_add hpos1 (by
      rw [intervalIntegral.integral_of_le hb0.le]
      exact setIntegral_nonneg_of_ae_restrict hnn2)]
    have hmarg : (∫ p in b..1, (alphaWeight a p / p) * proposalPDFReal a p) +
        (∫ p in (0 : ℝ)..b, ((1 - alphaWeight a p) / (1 - p)) * proposalPDFReal a p) =
        marginalBetaPDFReal a b := by
      rw [marginalBetaPDFReal, ite_eq_left ⟨hb0, hb1⟩]
    rw [hmarg, marginalBetaPDFReal_eq_betaPDFReal ha0 ha1 b, betaPDF]
  · have hslice : (fun p : ℝ ↦ condMixturePDF a p b * proposalPDF a p) = fun _ ↦ 0 := by
      ext p
      by_cases hp : 0 < p ∧ p < 1
      · have hcond1 : ¬ (0 < b ∧ b < p) := fun h ↦ hb ⟨h.1, lt_trans h.2 hp.2⟩
        have hcond2 : ¬ (p < b ∧ b < 1) := fun h ↦ hb ⟨lt_trans hp.1 h.1, h.2⟩
        rw [condMixturePDF_def, condMixturePDFReal_def, ite_eq_right hcond1, ite_eq_right hcond2,
          ENNReal.ofReal_zero, zero_mul]
      · rw [proposalPDF_def, proposalPDFReal_def, ite_eq_right hp, ENNReal.ofReal_zero, mul_zero]
    rw [hslice, lintegral_const, zero_mul, betaPDF, betaPDFReal, ite_eq_right hb,
      ENNReal.ofReal_zero]

/-- Pushing `(proposalMeasure a).prod (uniformMeasure 0 1)` forward by `condMixtureStep a` produces
`betaMeasure a (1 - a)` (`algorithm.tex`, lines 118–183). -/
theorem map_condMixtureStep_proposalMeasure_prod_uniformMeasure {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) :
    ((proposalMeasure a).prod (uniformMeasure 0 1)).map
        (fun z : ℝ × ℝ ↦ condMixtureStep a z.1 z.2) =
      betaMeasure a (1 - a) := by
  have _ : IsProbabilityMeasure (proposalMeasure a) :=
    isProbabilityMeasure_proposalMeasure ha0 ha1
  ext s hs
  rw [Measure.map_apply (measurable_condMixtureStep a) hs,
    Measure.prod_apply ((measurable_condMixtureStep a) hs),
    betaMeasure, withDensity_apply _ hs]
  have hslice : ∀ᵐ p ∂proposalMeasure a,
      (uniformMeasure 0 1) (Prod.mk p ⁻¹' ((fun z : ℝ × ℝ ↦ condMixtureStep a z.1 z.2) ⁻¹' s)) =
        ∫⁻ b in s, condMixturePDF a p b := by
    filter_upwards [ae_mem_Ioo_proposalMeasure a] with p hp
    have hmap := congrArg (fun m : Measure ℝ ↦ m s)
      (map_condMixtureStep_uniformMeasure ha0 ha1 hp.1 hp.2)
    rw [Measure.map_apply (measurable_condMixtureStep_right a p) hs,
      withDensity_apply _ hs] at hmap
    exact hmap
  rw [lintegral_congr_ae hslice, proposalMeasure_def]
  have hm_int : Measurable (fun p : ℝ ↦ ∫⁻ b in s, condMixturePDF a p b) :=
    (measurable_condMixturePDF_uncurry a).lintegral_prod_right'
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_proposalPDF a) hm_int]
  simp only [Pi.mul_apply]
  have hmul : ∀ p : ℝ,
      proposalPDF a p * (∫⁻ b in s, condMixturePDF a p b) =
        ∫⁻ b in s, condMixturePDF a p b * proposalPDF a p := by
    intro p
    rw [← lintegral_const_mul _ (measurable_condMixturePDF a p)]
    exact lintegral_congr fun b ↦ mul_comm _ _
  simp_rw [hmul]
  rw [lintegral_lintegral_swap
    ((measurable_condMixturePDF_uncurry a).mul
      ((measurable_proposalPDF a).comp measurable_fst)).aemeasurable]
  exact setLIntegral_congr_fun hs fun b _ ↦ lintegral_condMixturePDF_mul_proposalPDF ha0 ha1 b

/-- **Theorem 1 (`\label{thm:beta-law}`, measure pushforward form, `algorithm.tex`, lines 38–42)**:
For $0 < a < 1$, pushing
`((uniformMeasure 0 1).prod (uniformMeasure 0 1)).prod (uniformMeasure 0 1)` forward by
`betaCoreGen a` yields `betaMeasure a (1 - a)`. -/
theorem map_betaCoreGen_prod_uniformMeasure {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (((uniformMeasure 0 1).prod (uniformMeasure 0 1)).prod (uniformMeasure 0 1)).map
        (fun u : (ℝ × ℝ) × ℝ ↦ betaCoreGen a u.1.1 u.1.2 u.2) =
      betaMeasure a (1 - a) := by
  have hcomp : (fun u : (ℝ × ℝ) × ℝ ↦ betaCoreGen a u.1.1 u.1.2 u.2) =
      (fun z : ℝ × ℝ ↦ condMixtureStep a z.1 z.2) ∘
        Prod.map (fun u : ℝ × ℝ ↦ johnkRatio a u.1 u.2) id := rfl
  rw [hcomp, ← Measure.map_map (measurable_condMixtureStep a)
    ((measurable_johnkRatio a).prodMap measurable_id),
    ← Measure.map_prod_map _ _ (measurable_johnkRatio a) measurable_id,
    map_johnkRatio_prod_uniformMeasure ha0 ha1, Measure.map_id,
    map_condMixtureStep_proposalMeasure_prod_uniformMeasure ha0 ha1]

/-- **Theorem 1 (`\label{thm:beta-law}`, random-variable `HasLaw` form, `algorithm.tex`,
lines 38–42)**:
For $0 < a < 1$, if $U_1, U_2, U_3$ are independent $\mathrm{Unif}(0, 1)$ random variables (indexed
by `Fin 3`), then the output $B = \mathrm{betaCoreGen}\;a\;(U_0)\;(U_1)\;(U_2)$ of Algorithm 1 has
distribution $\mathrm{Beta}(a, 1 - a)$. -/
theorem iIndepFun.hasLaw_betaCoreGen {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Fin 3 → Ω → ℝ} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hU : ∀ i : Fin 3, HasLaw (U i) (uniformMeasure 0 1) P)
    (hindep : iIndepFun U P) :
    HasLaw (fun ω ↦ betaCoreGen a (U 0 ω) (U 1 ω) (U 2 ω)) (betaMeasure a (1 - a)) P := by
  have _ : IsProbabilityMeasure P := (hU 0).isProbabilityMeasure
  have hpi : HasLaw (fun ω (i : Fin 3) ↦ U i ω) (Measure.pi fun _ : Fin 3 ↦ uniformMeasure 0 1) P :=
    hindep.hasLaw_pi hU
  let e : (Fin 3 → ℝ) → (ℝ × ℝ) × ℝ := fun f ↦ ((f 0, f 1), f 2)
  have he_meas : Measurable e :=
    ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)).prodMk (measurable_pi_apply 2)
  have hmap_e : (Measure.pi fun _ : Fin 3 ↦ uniformMeasure 0 1).map e =
      ((uniformMeasure 0 1).prod (uniformMeasure 0 1)).prod (uniformMeasure 0 1) := by
    have hind : iIndepFun (fun (i : Fin 3) (f : Fin 3 → ℝ) ↦ f i)
        (Measure.pi fun _ : Fin 3 ↦ uniformMeasure 0 1) :=
      iIndepFun_pi fun _ ↦ aemeasurable_id
    have hlaw_i : ∀ i : Fin 3,
        HasLaw (fun f : Fin 3 → ℝ ↦ f i) (uniformMeasure 0 1)
          (Measure.pi fun _ : Fin 3 ↦ uniformMeasure 0 1) :=
      fun i ↦ ⟨(measurable_pi_apply i).aemeasurable,
        (MeasureTheory.measurePreserving_eval (fun _ : Fin 3 ↦ uniformMeasure 0 1) i).map_eq⟩
    have h01 : HasLaw (fun f : Fin 3 → ℝ ↦ (f 0, f 1))
        ((uniformMeasure 0 1).prod (uniformMeasure 0 1))
        (Measure.pi fun _ : Fin 3 ↦ uniformMeasure 0 1) :=
      (hind.indepFun (by decide : (0 : Fin 3) ≠ 1)).hasLaw_prod (hlaw_i 0) (hlaw_i 1)
    have hind01_2 : IndepFun (fun f : Fin 3 → ℝ ↦ (f 0, f 1)) (fun f : Fin 3 → ℝ ↦ f 2)
        (Measure.pi fun _ : Fin 3 ↦ uniformMeasure 0 1) := by
      have hdisj : Disjoint ({0, 1} : Finset (Fin 3)) ({2} : Finset (Fin 3)) := by decide
      have hind_fin := hind.indepFun_finset ({0, 1} : Finset (Fin 3)) ({2} : Finset (Fin 3)) hdisj
        (fun i ↦ measurable_pi_apply i)
      let g1 : (({0, 1} : Finset (Fin 3)) → ℝ) → ℝ × ℝ :=
        fun h ↦ (h ⟨0, by decide⟩, h ⟨1, by decide⟩)
      let g2 : (({2} : Finset (Fin 3)) → ℝ) → ℝ :=
        fun h ↦ h ⟨2, by decide⟩
      exact hind_fin.comp (by fun_prop : Measurable g1) (by fun_prop : Measurable g2)
    exact (hind01_2.hasLaw_prod h01 (hlaw_i 2)).map_eq
  have htriple : HasLaw (fun ω ↦ ((U 0 ω, U 1 ω), U 2 ω))
      (((uniformMeasure 0 1).prod (uniformMeasure 0 1)).prod (uniformMeasure 0 1)) P := by
    refine ⟨he_meas.comp_aemeasurable hpi.aemeasurable, ?_⟩
    rw [show (fun ω ↦ ((U 0 ω, U 1 ω), U 2 ω)) = e ∘ (fun ω (i : Fin 3) ↦ U i ω) from rfl,
      ← AEMeasurable.map_map_of_aemeasurable he_meas.aemeasurable hpi.aemeasurable,
      hpi.map_eq, hmap_e]
  refine ⟨(measurable_betaCoreGen a).comp_aemeasurable htriple.aemeasurable, ?_⟩
  rw [show (fun ω ↦ betaCoreGen a (U 0 ω) (U 1 ω) (U 2 ω)) =
      (fun u : (ℝ × ℝ) × ℝ ↦ betaCoreGen a u.1.1 u.1.2 u.2) ∘
        (fun ω ↦ ((U 0 ω, U 1 ω), U 2 ω)) from rfl,
    ← AEMeasurable.map_map_of_aemeasurable (measurable_betaCoreGen a).aemeasurable
      htriple.aemeasurable,
    htriple.map_eq, map_betaCoreGen_prod_uniformMeasure ha0 ha1]

/-! ### 6. Two-Uniform Variant Law (`appendix.tex`, Algorithm 2 / `\label{alg:beta-compact}`) -/

/-- **Two-uniform generator law (`appendix.tex`, Algorithm 2 / `\label{alg:beta-compact}`)**:
For $0 < a < 1$, pushing `(uniformMeasure 0 1).prod (uniformMeasure 0 1)` forward by
`betaCompactGen a` produces `betaMeasure a (1 - a)`. -/
theorem map_betaCompactGen_prod_uniformMeasure {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ((uniformMeasure 0 1).prod (uniformMeasure 0 1)).map
        (fun u : ℝ × ℝ ↦ betaCompactGen a u.1 u.2) =
      betaMeasure a (1 - a) := by
  have hae : (fun u : ℝ × ℝ ↦ betaCompactGen a u.1 u.2) =ᵐ[(uniformMeasure 0 1).prod
      (uniformMeasure 0 1)]
      fun u : ℝ × ℝ ↦ condMixtureStep a (proposalInvCDF a u.1) u.2 := by
    have h1 : ∀ᵐ u₁ ∂uniformMeasure 0 1, u₁ ∈ Ioo (0 : ℝ) 1 := by
      rw [uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul,
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact ae_restrict_mem measurableSet_Ioo
    have hprod : ∀ᵐ u ∂(uniformMeasure 0 1).prod (uniformMeasure 0 1),
        u ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
      rw [Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioo.prod MeasurableSet.univ)]
      filter_upwards [h1] with u₁ hu₁
      exact ae_of_all _ fun u₂ ↦ ⟨hu₁, mem_univ u₂⟩
    filter_upwards [hprod] with u hu
    exact betaCompactGen_eq_condMixtureStep_proposalInvCDF ha0 ha1 hu.1.1 hu.1.2 u.2
  rw [Measure.map_congr hae]
  have hcomp : (fun u : ℝ × ℝ ↦ condMixtureStep a (proposalInvCDF a u.1) u.2) =
      (fun z : ℝ × ℝ ↦ condMixtureStep a z.1 z.2) ∘ Prod.map (proposalInvCDF a) id := rfl
  rw [hcomp, ← Measure.map_map (measurable_condMixtureStep a)
    ((measurable_proposalInvCDF a).prodMap measurable_id),
    ← Measure.map_prod_map _ _ (measurable_proposalInvCDF a) measurable_id,
    map_proposalInvCDF_uniformMeasure ha0 ha1, Measure.map_id,
    map_condMixtureStep_proposalMeasure_prod_uniformMeasure ha0 ha1]

/-- **Two-uniform generator `HasLaw` theorem (`appendix.tex`, Algorithm 2 /
`\label{alg:beta-compact}`)**:
For $0 < a < 1$, if $U_1, U_2 \sim \mathrm{Unif}(0, 1)$ are independent, then
`betaCompactGen a (U₁ ω) (U₂ ω)` has distribution $\mathrm{Beta}(a, 1 - a)$. -/
theorem IndepFun.hasLaw_betaCompactGen {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U₁ U₂ : Ω → ℝ} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hU₁ : HasLaw U₁ (uniformMeasure 0 1) P) (hU₂ : HasLaw U₂ (uniformMeasure 0 1) P)
    (hindep : IndepFun U₁ U₂ P) :
    HasLaw (fun ω ↦ betaCompactGen a (U₁ ω) (U₂ ω)) (betaMeasure a (1 - a)) P := by
  have _ : IsProbabilityMeasure P := hU₁.isProbabilityMeasure
  have hprod := hindep.hasLaw_prod hU₁ hU₂
  refine ⟨(measurable_betaCompactGen a).comp_aemeasurable hprod.aemeasurable, ?_⟩
  rw [show (fun ω ↦ betaCompactGen a (U₁ ω) (U₂ ω)) =
      (fun u : ℝ × ℝ ↦ betaCompactGen a u.1 u.2) ∘ (fun ω ↦ (U₁ ω, U₂ ω)) from rfl,
    ← AEMeasurable.map_map_of_aemeasurable (measurable_betaCompactGen a).aemeasurable
      hprod.aemeasurable,
    hprod.map_eq, map_betaCompactGen_prod_uniformMeasure ha0 ha1]

/-! ### 7. Section 4 Theoretical $\mathrm{Beta}(a, 1 - a)$ Moments (`evaluation.tex`, line 1) -/

/-- **Theoretical raw moments of $\mathrm{Beta}(a, 1 - a)$ (`evaluation.tex`, line 1)**:
For $0 < a < 1$ and $k \in \mathbb{N}$,
$$\mathbb{E}[B^k] = \int x^k \, d\mathrm{Beta}(a, 1 - a)(x) =
  \frac{\prod_{i=0}^{k-1} (a + i)}{k!}.$$ -/
theorem integral_pow_betaMeasure_one_sub {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (k : ℕ) :
    (∫ x : ℝ, x ^ k ∂betaMeasure a (1 - a)) =
      (∏ i ∈ Finset.range k, (a + i)) / (Nat.factorial k : ℝ) := by
  rw [integral_pow_betaMeasure_eq_prod ha0 (sub_pos.mpr ha1) k, Finset.prod_div_distrib]
  congr 1
  have hden : (∏ i ∈ Finset.range k, (a + (1 - a) + (i : ℝ))) =
      ∏ i ∈ Finset.range k, ((i + 1 : ℕ) : ℝ) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    push_cast
    ring
  rw [hden, ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]

/-- First theoretical moment ($k = 1$, `evaluation.tex`, line 1): $\mathbb{E}[B] = a$. -/
theorem integral_pow_one_betaMeasure_one_sub {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (∫ x : ℝ, x ^ 1 ∂betaMeasure a (1 - a)) = a := by
  rw [integral_pow_betaMeasure_one_sub ha0 ha1 1]
  simp

/-- Second theoretical moment ($k = 2$, `evaluation.tex`, line 1):
$\mathbb{E}[B^2] = \frac{a(a + 1)}{2}$. -/
theorem integral_pow_two_betaMeasure_one_sub {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (∫ x : ℝ, x ^ 2 ∂betaMeasure a (1 - a)) = a * (a + 1) / 2 := by
  rw [integral_pow_betaMeasure_one_sub ha0 ha1 2, Finset.prod_range_succ, Finset.prod_range_one]
  norm_num

/-- Third theoretical moment ($k = 3$, `evaluation.tex`, line 1):
$\mathbb{E}[B^3] = \frac{a(a + 1)(a + 2)}{6}$. -/
theorem integral_pow_three_betaMeasure_one_sub {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (∫ x : ℝ, x ^ 3 ∂betaMeasure a (1 - a)) = a * (a + 1) * (a + 2) / 6 := by
  rw [integral_pow_betaMeasure_one_sub ha0 ha1 3, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_one]
  norm_num

end Papers.arxiv_2604_11199
