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

public import Papers.arxiv_2604_11199.ProposalLaw

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Closed-Form CDF $F_P(p)$, Single-Uniform Inverse CDF $F_P^{-1}(u)$, and Two-Uniform Generator

This module formalizes Appendix A (`appendix.tex`, lines 1–31) of Dylan Greaves, *Extended
One-Liners for the Beta, Gamma, and Dirichlet Distributions with Shape Parameters Below One*
(`arXiv:2604.11199v1`):

1. **Closed-form cumulative distribution function $F_P(p)$ (`appendix.tex`, lines 4–11)**:
   - Piecewise formula `proposalCDF a p`:
     $$F_P(p) = \begin{cases}
       (1 - a)\left(\dfrac{p}{1 - p}\right)^a, & 0 < p \le \dfrac{1}{2}, \\[6pt]
       1 - a\left(\dfrac{1 - p}{p}\right)^{1 - a}, & \dfrac{1}{2} \le p < 1.
     \end{cases}$$
   - Continuity on $[0, 1/2]$ and $[1/2, 1]$ (`continuousOn_proposalCDF_Icc_half`,
     `continuousOn_proposalCDF_half_one`), derivative identity $F_P'(p) = f_P(p)$ on
     $(0, 1) \setminus \{1/2\}$ (`hasDerivAt_proposalCDF_of_lt_half`,
     `hasDerivAt_proposalCDF_of_half_lt`), and the cumulative distribution theorem
     `cdf (proposalMeasure a) p = proposalCDF a p` (`cdf_proposalMeasure`).
2. **Closed-form quantile / inverse CDF $F_P^{-1}(u)$ (`appendix.tex`, lines 12–27)**:
   - Piecewise formula `proposalInvCDF a u`, mutual inverse theorems on $(0, 1)$
     (`proposalCDF_proposalInvCDF`, `proposalInvCDF_proposalCDF`), strict monotonicity
     (`strictMonoOn_proposalCDF`), Galois equivalence (`proposalInvCDF_le_iff`), and the
     single-uniform inversion theorem `(uniformMeasure 0 1).map (proposalInvCDF a) =
     proposalMeasure a` (`map_proposalInvCDF_uniformMeasure`).
3. **Two-uniform variant (`appendix.tex`, Algorithm 2 / `\label{alg:beta-compact}`)**:
   - The two-uniform generator `betaCompactGen a u1 u2` and its structural factorization
     `betaCompactGen a u1 u2 = condMixtureStep a (proposalInvCDF a u1) u2`
     (`betaCompactGen_eq_condMixtureStep_proposalInvCDF`).

## Source correspondence

- `appendix.tex`:
  - Lines 4–12: `proposalCDF`, `hasDerivAt_proposalCDF_of_lt_half`,
    `hasDerivAt_proposalCDF_of_half_lt`, `cdf_proposalMeasure`, `proposalInvCDF`,
    `proposalCDF_proposalInvCDF`, `proposalInvCDF_proposalCDF`,
    `map_proposalInvCDF_uniformMeasure`.
  - Lines 14–31 (Algorithm 2 / `\label{alg:beta-compact}`): `betaCompactGen`,
    `betaCompactGen_eq_condMixtureStep_proposalInvCDF`, `measurable_betaCompactGen`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2604_11199

/-! ### 1. Closed-Form CDF $F_P(p)$ of Jöhnk's Proposal Ratio -/

/-- Closed-form cumulative distribution function $F_P(p)$ of Jöhnk's proposal ratio $P$
(`appendix.tex`, lines 6–10), totalized to `0` for $p \le 0$ and `1` for $p \ge 1$. -/
def proposalCDF (a p : ℝ) : ℝ :=
  if p ≤ 0 then 0
  else if p ≤ 1 / 2 then (1 - a) * (p / (1 - p)) ^ a
  else if p < 1 then 1 - a * ((1 - p) / p) ^ (1 - a)
  else 1

/-- At $p = 1 / 2$, both interior branches of `proposalCDF a` equal $1 - a$. -/
theorem proposalCDF_half (a : ℝ) :
    proposalCDF a (1 / 2) = 1 - a := by
  unfold proposalCDF
  have h1 : ¬ (1 / 2 : ℝ) ≤ 0 := by norm_num
  have h2 : (1 / 2 : ℝ) ≤ 1 / 2 := le_rfl
  rw [ite_eq_right h1, ite_eq_left h2]
  have hdiv : (1 / 2 : ℝ) / (1 - 1 / 2) = 1 := by norm_num
  rw [hdiv, Real.one_rpow, mul_one]

/-- On $0 < p \le 1 / 2$, `proposalCDF a p = (1 - a) * (p / (1 - p)) ^ a`. -/
theorem proposalCDF_of_le_half {a p : ℝ} (hp0 : 0 < p) (hp_half : p ≤ 1 / 2) :
    proposalCDF a p = (1 - a) * (p / (1 - p)) ^ a := by
  unfold proposalCDF
  rw [ite_eq_right (not_le.mpr hp0), ite_eq_left hp_half]

/-- On $0 \le p \le 1 / 2$ with $0 < a$, `proposalCDF a p = (1 - a) * (p / (1 - p)) ^ a`. -/
theorem proposalCDF_of_nonneg_of_le_half {a p : ℝ} (ha0 : 0 < a) (hp0 : 0 ≤ p)
    (hp_half : p ≤ 1 / 2) :
    proposalCDF a p = (1 - a) * (p / (1 - p)) ^ a := by
  rcases eq_or_lt_of_le hp0 with rfl | hgt
  · simp [proposalCDF, Real.zero_rpow ha0.ne']
  · exact proposalCDF_of_le_half hgt hp_half

/-- On $1 / 2 \le p < 1$, `proposalCDF a p = 1 - a * ((1 - p) / p) ^ (1 - a)`. -/
theorem proposalCDF_of_half_le {a p : ℝ} (hp_half : 1 / 2 ≤ p) (hp1 : p < 1) :
    proposalCDF a p = 1 - a * ((1 - p) / p) ^ (1 - a) := by
  rcases eq_or_lt_of_le hp_half with rfl | hgt
  · rw [proposalCDF_half]
    have hdiv : (1 - (1 / 2 : ℝ)) / (1 / 2) = 1 := by norm_num
    rw [hdiv, Real.one_rpow, mul_one]
  · unfold proposalCDF
    have hp0 : ¬ p ≤ 0 := not_le.mpr (by linarith)
    rw [ite_eq_right hp0, ite_eq_right (not_le.mpr hgt), ite_eq_left hp1]

/-- For $p \le 0$, `proposalCDF a p = 0`. -/
theorem proposalCDF_of_nonpos {a p : ℝ} (hp : p ≤ 0) :
    proposalCDF a p = 0 := by
  unfold proposalCDF
  exact ite_eq_left hp

/-- For $1 \le p$, `proposalCDF a p = 1`. -/
theorem proposalCDF_of_one_le {a p : ℝ} (hp : 1 ≤ p) :
    proposalCDF a p = 1 := by
  unfold proposalCDF
  rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (not_lt.mpr hp)]

/-- On $1 / 2 \le p \le 1$ with $a < 1$, `proposalCDF a p = 1 - a * ((1 - p) / p) ^ (1 - a)`. -/
theorem proposalCDF_of_half_le_of_le_one {a p : ℝ} (ha1 : a < 1) (hp_half : 1 / 2 ≤ p)
    (hp1 : p ≤ 1) :
    proposalCDF a p = 1 - a * ((1 - p) / p) ^ (1 - a) := by
  rcases eq_or_lt_of_le hp1 with rfl | hlt
  · rw [proposalCDF_of_one_le le_rfl, sub_self, zero_div,
      Real.zero_rpow (sub_pos.mpr ha1).ne', mul_zero, sub_zero]
  · exact proposalCDF_of_half_le hp_half hlt

/-- Continuity of `proposalCDF a` on $[0, 1 / 2]$ for $0 < a$. -/
theorem continuousOn_proposalCDF_Icc_half {a : ℝ} (ha0 : 0 < a) :
    ContinuousOn (proposalCDF a) (Icc 0 (1 / 2)) := by
  have hcont : ContinuousOn (fun p : ℝ ↦ (1 - a) * (p / (1 - p)) ^ a) (Icc 0 (1 / 2)) := by
    refine continuousOn_const.mul (ContinuousOn.rpow_const ?_ (fun _ _ ↦ Or.inr ha0.le))
    exact continuousOn_id.div (continuousOn_const.sub continuousOn_id)
      (fun p hp ↦ by linarith [hp.2])
  exact hcont.congr fun p hp ↦ proposalCDF_of_nonneg_of_le_half ha0 hp.1 hp.2

/-- Continuity of `proposalCDF a` on $[1 / 2, 1]$ for $a < 1$. -/
theorem continuousOn_proposalCDF_half_one {a : ℝ} (ha1 : a < 1) :
    ContinuousOn (proposalCDF a) (Icc (1 / 2) 1) := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hcont : ContinuousOn (fun p : ℝ ↦ 1 - a * ((1 - p) / p) ^ (1 - a)) (Icc (1 / 2) 1) := by
    refine continuousOn_const.sub (continuousOn_const.mul
      (ContinuousOn.rpow_const ?_ (fun _ _ ↦ Or.inr h1a.le)))
    exact (continuousOn_const.sub continuousOn_id).div continuousOn_id
      (fun p hp ↦ by linarith [hp.1])
  exact hcont.congr fun p hp ↦ proposalCDF_of_half_le_of_le_one ha1 hp.1 hp.2

/-- Derivative of `proposalCDF a` on $(0, 1 / 2)$: $F_P'(p) = f_P(p)$. -/
theorem hasDerivAt_proposalCDF_of_lt_half {a p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2) :
    HasDerivAt (proposalCDF a) (proposalPDFReal a p) p := by
  have hp1 : p < 1 := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ a) (a * p ^ (a - 1)) p := by
    simpa using (hasDerivAt_id p).rpow_const (p := a) (Or.inl hp0.ne')
  have hd2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (-a)) (a * (1 - p) ^ (-a - 1)) p := by
    refine (((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)).rpow_const
      (p := -a) (Or.inl h1p.ne')).congr_deriv ?_
    simp only [Pi.sub_apply, id_eq]
    ring
  have hprod : HasDerivAt (fun t : ℝ ↦ (1 - a) * (t ^ a * (1 - t) ^ (-a)))
      ((1 - a) * (a * p ^ (a - 1) * (1 - p) ^ (-a) + p ^ a * (a * (1 - p) ^ (-a - 1)))) p :=
    (hd1.mul hd2).const_mul (1 - a)
  have hev : proposalCDF a =ᶠ[𝓝 p] fun t : ℝ ↦ (1 - a) * (t ^ a * (1 - t) ^ (-a)) := by
    filter_upwards [Ioo_mem_nhds hp0 hp_half] with t ht
    have h1t : 0 < 1 - t := by linarith [ht.2]
    rw [proposalCDF_of_le_half ht.1 ht.2.le, Real.div_rpow ht.1.le h1t.le,
      div_eq_mul_inv, ← Real.rpow_neg h1t.le]
  refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [proposalPDFReal_def, ite_eq_left ⟨hp0, hp1⟩, max_eq_right (by linarith)]
  have hpa : p ^ a = p ^ (a - 1) * p := by
    rw [← Real.rpow_add_one hp0.ne', sub_add_cancel]
  have h1pa : (1 - p) ^ (-a - 1) = (1 - p) ^ (-a) / (1 - p) := by
    rw [Real.rpow_sub_one h1p.ne', div_eq_mul_inv]
  rw [hpa, h1pa]
  field_simp [h1p.ne']
  ring

/-- Derivative of `proposalCDF a` on $(1 / 2, 1)$: $F_P'(p) = f_P(p)$. -/
theorem hasDerivAt_proposalCDF_of_half_lt {a p : ℝ} (hp_half : 1 / 2 < p) (hp1 : p < 1) :
    HasDerivAt (proposalCDF a) (proposalPDFReal a p) p := by
  have hp0 : 0 < p := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hd1 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (1 - a)) (-(1 - a) * (1 - p) ^ (-a)) p := by
    refine (((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)).rpow_const
      (p := 1 - a) (Or.inl h1p.ne')).congr_deriv ?_
    simp only [Pi.sub_apply, id_eq]
    rw [show 1 - a - 1 = -a by ring]
    ring
  have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ (a - 1)) ((a - 1) * p ^ (a - 2)) p := by
    refine ((hasDerivAt_id p).rpow_const (p := a - 1) (Or.inl hp0.ne')).congr_deriv ?_
    simp only [id_eq]
    rw [show a - 1 - 1 = a - 2 by ring]
    ring
  have hprod : HasDerivAt (fun t : ℝ ↦ 1 - a * ((1 - t) ^ (1 - a) * t ^ (a - 1)))
      (0 - a * (-(1 - a) * (1 - p) ^ (-a) * p ^ (a - 1) +
        (1 - p) ^ (1 - a) * ((a - 1) * p ^ (a - 2)))) p :=
    (hasDerivAt_const p (1 : ℝ)).sub ((hd1.mul hd2).const_mul a)
  have hev : proposalCDF a =ᶠ[𝓝 p]
      fun t : ℝ ↦ 1 - a * ((1 - t) ^ (1 - a) * t ^ (a - 1)) := by
    filter_upwards [Ioo_mem_nhds hp_half hp1] with t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    rw [proposalCDF_of_half_le ht.1.le ht.2, Real.div_rpow h1t.le ht0.le,
      div_eq_mul_inv, ← Real.rpow_neg ht0.le, neg_sub]
  refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [proposalPDFReal_def, ite_eq_left ⟨hp0, hp1⟩, max_eq_left (by linarith)]
  have h1pa : (1 - p) ^ (1 - a) = (1 - p) ^ (-a) * (1 - p) := by
    rw [← Real.rpow_add_one h1p.ne', show -a + 1 = 1 - a by ring]
  have hpa : p ^ (a - 2) = p ^ (a - 1) / p := by
    rw [show a - 2 = (a - 1) - 1 by ring, Real.rpow_sub_one hp0.ne', div_eq_mul_inv]
  rw [h1pa, hpa]
  field_simp [hp0.ne']
  ring

/-- For $0 < a < 1$ and $0 \le p \le 1 / 2$,
$\int_0^p f_P(t) \, dt = F_P(p)$. -/
theorem intervalIntegral_proposalPDFReal_of_le_half {a p : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hp0 : 0 ≤ p) (hp_half : p ≤ 1 / 2) :
    (∫ t in (0 : ℝ)..p, proposalPDFReal a t) = proposalCDF a p := by
  have hcont : ContinuousOn (proposalCDF a) (Icc 0 p) :=
    (continuousOn_proposalCDF_Icc_half ha0).mono (Icc_subset_Icc_right hp_half)
  have hderiv : ∀ t ∈ Ioo 0 p, HasDerivWithinAt (proposalCDF a) (proposalPDFReal a t) (Ioi t) t :=
    fun t ht ↦ (hasDerivAt_proposalCDF_of_lt_half ht.1
      (lt_of_lt_of_le ht.2 hp_half)).hasDerivWithinAt
  have hint : IntervalIntegrable (proposalPDFReal a) volume 0 p :=
    (integrable_proposalPDFReal ha0 ha1).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hp0 hcont hderiv hint,
    proposalCDF_of_nonpos le_rfl, sub_zero]

/-- For $0 < a < 1$ and $1 / 2 \le p \le 1$,
$\int_{1/2}^p f_P(t) \, dt = F_P(p) - F_P(1 / 2)$. -/
theorem intervalIntegral_proposalPDFReal_of_half_le {a p : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hp_half : 1 / 2 ≤ p) (hp1 : p ≤ 1) :
    (∫ t in (1 / 2 : ℝ)..p, proposalPDFReal a t) = proposalCDF a p - proposalCDF a (1 / 2) := by
  have hcont : ContinuousOn (proposalCDF a) (Icc (1 / 2) p) :=
    (continuousOn_proposalCDF_half_one ha1).mono (Icc_subset_Icc_right hp1)
  have hderiv : ∀ t ∈ Ioo (1 / 2) p,
      HasDerivWithinAt (proposalCDF a) (proposalPDFReal a t) (Ioi t) t :=
    fun t ht ↦ (hasDerivAt_proposalCDF_of_half_lt ht.1 (lt_of_lt_of_le ht.2 hp1)).hasDerivWithinAt
  have hint : IntervalIntegrable (proposalPDFReal a) volume (1 / 2) p :=
    (integrable_proposalPDFReal ha0 ha1).intervalIntegrable
  exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hp_half hcont hderiv hint

/-- For $0 < a < 1$ and $0 \le p \le 1$, $\int_0^p f_P(t) \, dt = F_P(p)$. -/
theorem intervalIntegral_proposalPDFReal_zero {a p : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∫ t in (0 : ℝ)..p, proposalPDFReal a t) = proposalCDF a p := by
  rcases le_total p (1 / 2) with hp_half | hp_half
  · exact intervalIntegral_proposalPDFReal_of_le_half ha0 ha1 hp0 hp_half
  · have hint := integrable_proposalPDFReal ha0 ha1
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (b := (1 / 2 : ℝ)) hint.intervalIntegrable hint.intervalIntegrable,
      intervalIntegral_proposalPDFReal_of_le_half ha0 ha1 (by norm_num) le_rfl,
      intervalIntegral_proposalPDFReal_of_half_le ha0 ha1 hp_half hp1, add_sub_cancel]

/-- **Closed-form CDF theorem for `proposalMeasure a` (`appendix.tex`, lines 4–11)**:
For $0 < a < 1$ and every $p \in \mathbb{R}$, `cdf (proposalMeasure a) p = proposalCDF a p`. -/
@[simp]
theorem cdf_proposalMeasure {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (p : ℝ) :
    cdf (proposalMeasure a) p = proposalCDF a p := by
  have _ : IsProbabilityMeasure (proposalMeasure a) :=
    isProbabilityMeasure_proposalMeasure ha0 ha1
  rw [cdf_eq_real, proposalMeasure_def, measureReal_def, withDensity_apply _ measurableSet_Iic]
  have hint := integrable_proposalPDFReal ha0 ha1
  simp only [proposalPDF_def]
  rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (proposalPDFReal_nonneg ha0 ha1))
    (measurable_proposalPDFReal a).aestronglyMeasurable]
  rcases le_or_gt p 0 with hp0 | hp0
  · rw [proposalCDF_of_nonpos hp0]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    have ht0 : ¬ (0 < t ∧ t < 1) := fun h ↦ not_lt_of_ge (ht.trans hp0) h.1
    rw [proposalPDFReal_def, ite_eq_right ht0]
  · have hneg_zero : ∫ t in Iic (0 : ℝ), proposalPDFReal a t = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
        have ht0 : ¬ (0 < t ∧ t < 1) := fun h ↦ not_lt_of_ge (mem_Iic.mp ht) h.1
        rw [proposalPDFReal_def, ite_eq_right ht0]
    rcases le_or_gt p 1 with hp1 | hp1
    · rw [← Iic_union_Ioc_eq_Iic hp0.le,
        setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          hint.integrableOn hint.integrableOn,
        hneg_zero, zero_add, ← intervalIntegral.integral_of_le hp0.le,
        intervalIntegral_proposalPDFReal_zero ha0 ha1 hp0.le hp1]
    · rw [proposalCDF_of_one_le hp1.le, ← Iic_union_Ioc_eq_Iic hp1.le,
        setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          hint.integrableOn hint.integrableOn]
      have hgt1_zero : ∫ t in Ioc 1 p, proposalPDFReal a t = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
          have ht1 : ¬ (0 < t ∧ t < 1) := fun h ↦ not_lt_of_ge ht.1.le h.2
          rw [proposalPDFReal_def, ite_eq_right ht1]
      rw [hgt1_zero, add_zero, ← Iic_union_Ioc_eq_Iic (zero_le_one : (0 : ℝ) ≤ 1),
        setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          hint.integrableOn hint.integrableOn,
        hneg_zero, zero_add, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral_proposalPDFReal_zero_one ha0 ha1]

/-! ### 2. Closed-Form Inverse CDF $F_P^{-1}(u)$ and Single-Uniform Inversion -/

/-- The inverse CDF $F_P^{-1}(u)$ of Jöhnk's proposal distribution (`appendix.tex`, Algorithm 2 /
`\label{alg:beta-compact}`, lines 21–27). -/
def proposalInvCDF (a u : ℝ) : ℝ :=
  let b := 1 - a
  if u ≤ b then
    (u / b) ^ (1 / a) / (1 + (u / b) ^ (1 / a))
  else
    1 / (1 + ((1 - u) / a) ^ (1 / b))

/-- Measurability of `proposalInvCDF a`. -/
@[fun_prop]
theorem measurable_proposalInvCDF (a : ℝ) :
    Measurable (proposalInvCDF a) := by
  unfold proposalInvCDF
  exact Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop)

/-- For $0 < a < 1$ and $u \in (0, 1)$, `proposalInvCDF a u` lies strictly in $(0, 1)$, and
`proposalInvCDF a u ≤ 1 / 2 ↔ u ≤ 1 - a`. -/
theorem proposalInvCDF_mem_Ioo_and_le_half {a u : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hu0 : 0 < u) (hu1 : u < 1) :
    proposalInvCDF a u ∈ Ioo 0 1 ∧ (proposalInvCDF a u ≤ 1 / 2 ↔ u ≤ 1 - a) := by
  unfold proposalInvCDF
  have hb : 0 < 1 - a := sub_pos.mpr ha1
  dsimp only
  split_ifs with hle
  · set r := (u / (1 - a)) ^ (1 / a)
    have hr0 : 0 < r := Real.rpow_pos_of_pos (div_pos hu0 hb) _
    have hr1 : r ≤ 1 := Real.rpow_le_one (div_nonneg hu0.le hb.le)
      ((div_le_one hb).mpr hle) (one_div_nonneg.mpr ha0.le)
    have hpos : 0 < r / (1 + r) := div_pos hr0 (by linarith)
    have hhalf : r / (1 + r) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) two_pos]
      linarith
    exact ⟨⟨hpos, lt_of_le_of_lt hhalf (by norm_num)⟩, ⟨fun _ ↦ hle, fun _ ↦ hhalf⟩⟩
  · have hgt : 1 - a < u := not_le.mp hle
    set r := ((1 - u) / a) ^ (1 / (1 - a))
    have hr0 : 0 < r := Real.rpow_pos_of_pos (div_pos (sub_pos.mpr hu1) ha0) _
    have hr1 : r < 1 := Real.rpow_lt_one (div_nonneg (sub_nonneg.mpr hu1.le) ha0.le)
      ((div_lt_one ha0).mpr (by linarith)) (one_div_pos.mpr hb)
    have hhalf : 1 / 2 < 1 / (1 + r) := by
      rw [div_lt_div_iff₀ two_pos (by linarith)]
      linarith
    have hlt1 : 1 / (1 + r) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    exact ⟨⟨lt_trans (by norm_num) hhalf, hlt1⟩,
      ⟨fun h ↦ (not_lt_of_ge h hhalf).elim, fun h ↦ (hle h).elim⟩⟩

/-- For $0 < a < 1$ and $u \in (0, 1)$, `proposalInvCDF a u ∈ Ioo 0 1`. -/
theorem proposalInvCDF_mem_Ioo {a u : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hu0 : 0 < u) (hu1 : u < 1) :
    proposalInvCDF a u ∈ Ioo 0 1 :=
  (proposalInvCDF_mem_Ioo_and_le_half ha0 ha1 hu0 hu1).1

/-- For $0 < a < 1$ and $u \in (0, 1)$, `proposalCDF a (proposalInvCDF a u) = u`. -/
@[simp]
theorem proposalCDF_proposalInvCDF {a u : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hu0 : 0 < u) (hu1 : u < 1) :
    proposalCDF a (proposalInvCDF a u) = u := by
  have hb : 0 < 1 - a := sub_pos.mpr ha1
  obtain ⟨hmem, hhalf_iff⟩ := proposalInvCDF_mem_Ioo_and_le_half ha0 ha1 hu0 hu1
  by_cases hle : u ≤ 1 - a
  · rw [proposalCDF_of_le_half hmem.1 (hhalf_iff.mpr hle)]
    unfold proposalInvCDF
    dsimp only
    rw [ite_eq_left hle]
    set r := (u / (1 - a)) ^ (1 / a)
    have hr0 : 0 < r := Real.rpow_pos_of_pos (div_pos hu0 hb) _
    have hratio : (r / (1 + r)) / (1 - r / (1 + r)) = r := by
      have h1r : 1 + r ≠ 0 := by linarith
      field_simp
      ring
    rw [hratio]
    dsimp [r]
    rw [← Real.rpow_mul (div_nonneg hu0.le hb.le), one_div_mul_cancel ha0.ne', Real.rpow_one,
      mul_div_cancel₀ _ hb.ne']
  · have hgt : 1 - a < u := not_le.mp hle
    have hhalf_lt : 1 / 2 < proposalInvCDF a u := not_le.mp (mt hhalf_iff.mp hle)
    rw [proposalCDF_of_half_le hhalf_lt.le hmem.2]
    unfold proposalInvCDF
    dsimp only
    rw [ite_eq_right hle]
    set r := ((1 - u) / a) ^ (1 / (1 - a))
    have hr0 : 0 < r := Real.rpow_pos_of_pos (div_pos (sub_pos.mpr hu1) ha0) _
    have hratio : (1 - 1 / (1 + r)) / (1 / (1 + r)) = r := by
      have h1r : 1 + r ≠ 0 := by linarith
      field_simp
      ring
    rw [hratio]
    dsimp [r]
    rw [← Real.rpow_mul (div_nonneg (sub_nonneg.mpr hu1.le) ha0.le),
      one_div_mul_cancel hb.ne', Real.rpow_one, mul_div_cancel₀ _ ha0.ne', sub_sub_cancel]

/-- For $0 < a < 1$ and $p \in (0, 1)$, `proposalInvCDF a (proposalCDF a p) = p`. -/
@[simp]
theorem proposalInvCDF_proposalCDF {a p : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hp0 : 0 < p) (hp1 : p < 1) :
    proposalInvCDF a (proposalCDF a p) = p := by
  have hb : 0 < 1 - a := sub_pos.mpr ha1
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  rcases le_or_gt p (1 / 2) with hp_half | hp_half
  · rw [proposalCDF_of_le_half hp0 hp_half]
    have hratio_le : p / (1 - p) ≤ 1 := (div_le_one h1p).mpr (by linarith)
    have hrpow_le : (p / (1 - p)) ^ a ≤ 1 :=
      Real.rpow_le_one (div_nonneg hp0.le h1p.le) hratio_le ha0.le
    have hle : (1 - a) * (p / (1 - p)) ^ a ≤ 1 - a := by nlinarith
    unfold proposalInvCDF
    dsimp only
    rw [ite_eq_left hle, mul_div_cancel_left₀ _ hb.ne',
      ← Real.rpow_mul (div_nonneg hp0.le h1p.le), mul_one_div_cancel ha0.ne', Real.rpow_one]
    field_simp [h1p.ne']
    ring
  · rw [proposalCDF_of_half_le hp_half.le hp1]
    have hratio_lt : (1 - p) / p < 1 := (div_lt_one hp0).mpr (by linarith)
    have hrpow_pos : 0 < ((1 - p) / p) ^ (1 - a) := Real.rpow_pos_of_pos (div_pos h1p hp0) _
    have hrpow_lt : ((1 - p) / p) ^ (1 - a) < 1 :=
      Real.rpow_lt_one (div_nonneg h1p.le hp0.le) hratio_lt hb
    have hnot_le : ¬ 1 - a * ((1 - p) / p) ^ (1 - a) ≤ 1 - a := by nlinarith
    unfold proposalInvCDF
    dsimp only
    rw [ite_eq_right hnot_le, sub_sub_cancel, mul_div_cancel_left₀ _ ha0.ne',
      ← Real.rpow_mul (div_nonneg h1p.le hp0.le), mul_one_div_cancel hb.ne', Real.rpow_one]
    field_simp [hp0.ne']
    ring

/-- Strict monotonicity of `proposalCDF a` on $(0, 1)$ for $0 < a < 1$. -/
theorem strictMonoOn_proposalCDF {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    StrictMonoOn (proposalCDF a) (Ioo 0 1) := by
  have hb : 0 < 1 - a := sub_pos.mpr ha1
  intro p hp q hq hpq
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  have h1q : 0 < 1 - q := sub_pos.mpr hq.2
  rcases le_or_gt q (1 / 2) with hq_half | hq_half
  · have hp_half : p ≤ 1 / 2 := hpq.le.trans hq_half
    rw [proposalCDF_of_le_half hp.1 hp_half, proposalCDF_of_le_half hq.1 hq_half]
    refine mul_lt_mul_of_pos_left ?_ hb
    refine Real.rpow_lt_rpow (div_nonneg hp.1.le h1p.le) ?_ ha0
    rw [div_lt_div_iff₀ h1p h1q]
    nlinarith
  · rcases lt_or_ge p (1 / 2) with hp_half | hp_half
    · calc proposalCDF a p
          < proposalCDF a (1 / 2) := by
            rw [proposalCDF_of_le_half hp.1 hp_half.le, proposalCDF_half]
            have hlt1 : (p / (1 - p)) ^ a < 1 :=
              Real.rpow_lt_one (div_nonneg hp.1.le h1p.le)
                ((div_lt_one h1p).mpr (by linarith)) ha0
            nlinarith
        _ < proposalCDF a q := by
            rw [proposalCDF_half, proposalCDF_of_half_le hq_half.le hq.2]
            have hlt1 : ((1 - q) / q) ^ (1 - a) < 1 :=
              Real.rpow_lt_one (div_nonneg h1q.le hq.1.le)
                ((div_lt_one hq.1).mpr (by linarith)) hb
            nlinarith
    · rw [proposalCDF_of_half_le hp_half hp.2, proposalCDF_of_half_le hq_half.le hq.2]
      refine sub_lt_sub_left (mul_lt_mul_of_pos_left ?_ ha0) 1
      refine Real.rpow_lt_rpow (div_nonneg h1q.le hq.1.le) ?_ hb
      rw [div_lt_div_iff₀ hq.1 hp.1]
      nlinarith

/-- For $0 < a < 1$, $u \in (0, 1)$, and $p \in (0, 1)$,
`proposalInvCDF a u ≤ p ↔ u ≤ proposalCDF a p`. -/
theorem proposalInvCDF_le_iff {a u p : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hu : u ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1) :
    proposalInvCDF a u ≤ p ↔ u ≤ proposalCDF a p := by
  have hinv_mem : proposalInvCDF a u ∈ Ioo 0 1 := proposalInvCDF_mem_Ioo ha0 ha1 hu.1 hu.2
  have hmono := (strictMonoOn_proposalCDF ha0 ha1).le_iff_le hinv_mem hp
  rw [proposalCDF_proposalInvCDF ha0 ha1 hu.1 hu.2] at hmono
  exact hmono.symm

/-- **Single-uniform inversion theorem (`appendix.tex`, line 12)**:
For $0 < a < 1$, pushing `uniformMeasure 0 1` forward by `proposalInvCDF a` produces
`proposalMeasure a`, i.e. $F_P^{-1}(U) \eqdist P$. -/
theorem map_proposalInvCDF_uniformMeasure {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (uniformMeasure 0 1).map (proposalInvCDF a) = proposalMeasure a := by
  have _ : IsProbabilityMeasure (proposalMeasure a) :=
    isProbabilityMeasure_proposalMeasure ha0 ha1
  refine Measure.ext_of_Iic _ _ fun p ↦ ?_
  rw [Measure.map_apply (measurable_proposalInvCDF a) measurableSet_Iic,
    ← ofReal_cdf (proposalMeasure a) p, cdf_proposalMeasure ha0 ha1 p,
    uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one, one_mul,
    ← Measure.restrict_apply' measurableSet_Ioc,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    Measure.restrict_apply' measurableSet_Ioo]
  rcases le_or_gt p 0 with hp0 | hp0
  · rw [proposalCDF_of_nonpos hp0, ENNReal.ofReal_zero]
    have hempty : proposalInvCDF a ⁻¹' Iic p ∩ Ioo 0 1 = ∅ := by
      ext u
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo, mem_empty_iff_false, iff_false,
        not_and]
      intro hle hu0 hu1
      have hpos := (proposalInvCDF_mem_Ioo ha0 ha1 hu0 hu1).1
      linarith
    rw [hempty, measure_empty]
  · rcases lt_or_ge p 1 with hp1 | hp1
    · have hpre : proposalInvCDF a ⁻¹' Iic p ∩ Ioo 0 1 = Ioc 0 (proposalCDF a p) := by
        have hcdf_pos : 0 < proposalCDF a p := by
          rcases le_or_gt p (1 / 2) with h | h
          · rw [proposalCDF_of_le_half hp0 h]
            have h1a : 0 < 1 - a := sub_pos.mpr ha1
            have h1p : 0 < 1 - p := sub_pos.mpr hp1
            positivity
          · calc (0 : ℝ) < 1 - a := sub_pos.mpr ha1
              _ = proposalCDF a (1 / 2) := (proposalCDF_half a).symm
              _ < proposalCDF a p :=
                strictMonoOn_proposalCDF ha0 ha1 ⟨by norm_num, by norm_num⟩ ⟨hp0, hp1⟩ h
        have hcdf_lt1 : proposalCDF a p < 1 := by
          rcases le_or_gt p (1 / 2) with h | h
          · calc proposalCDF a p
                ≤ proposalCDF a (1 / 2) := by
                  rcases eq_or_lt_of_le h with rfl | hlt
                  · exact le_rfl
                  · exact (strictMonoOn_proposalCDF ha0 ha1 ⟨hp0, hp1⟩
                      ⟨by norm_num, by norm_num⟩ hlt).le
              _ = 1 - a := proposalCDF_half a
              _ < 1 := sub_lt_self 1 ha0
          · rw [proposalCDF_of_half_le h.le hp1]
            have h1p : 0 < 1 - p := sub_pos.mpr hp1
            have hr : 0 < a * ((1 - p) / p) ^ (1 - a) := by positivity
            linarith
        ext u
        simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo, mem_Ioc]
        refine ⟨fun ⟨hle, hu0, hu1⟩ ↦ ⟨hu0, (proposalInvCDF_le_iff ha0 ha1 ⟨hu0, hu1⟩
          ⟨hp0, hp1⟩).mp hle⟩, fun ⟨hu0, hle⟩ ↦ ?_⟩
        have hu1 : u < 1 := lt_of_le_of_lt hle hcdf_lt1
        exact ⟨(proposalInvCDF_le_iff ha0 ha1 ⟨hu0, hu1⟩ ⟨hp0, hp1⟩).mpr hle, hu0, hu1⟩
      rw [hpre, Real.volume_Ioc, sub_zero]
    · rw [proposalCDF_of_one_le hp1]
      have hpre : proposalInvCDF a ⁻¹' Iic p ∩ Ioo 0 1 = Ioo 0 1 := by
        ext u
        simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo, and_iff_right_iff_imp]
        intro ⟨hu0, hu1⟩
        exact (proposalInvCDF_mem_Ioo ha0 ha1 hu0 hu1).2.le.trans hp1
      rw [hpre, Real.volume_Ioo, sub_zero]

/-! ### 3. Two-Uniform Variant (`appendix.tex`, Algorithm 2 / `\label{alg:beta-compact}`) -/

/-- The two-uniform core generator `betaCompactGen a u₁ u₂` for $\mathrm{Beta}(a, 1 - a)$
(`appendix.tex`, Algorithm 2 / `\label{alg:beta-compact}`, lines 18–30), which branches on
$u_1 \le 1 - a$ to evaluate both $P = F_P^{-1}(u_1)$ and $A = \alpha_a(P)$ without a separate
$\max(P, 1 - P)$ branch. -/
def betaCompactGen (a u₁ u₂ : ℝ) : ℝ :=
  let b := 1 - a
  let κ := kappa a
  let P := proposalInvCDF a u₁
  let A := if u₁ ≤ b then P + κ * (b - P) * (1 - P) else P + κ * (1 - a - P) * P
  if u₂ ≤ A then (P / A) * u₂ else P + ((1 - P) / (1 - A)) * (u₂ - A)

/-- Measurability of `betaCompactGen a` on `ℝ × ℝ`. -/
@[fun_prop]
theorem measurable_betaCompactGen (a : ℝ) :
    Measurable (fun u : ℝ × ℝ ↦ betaCompactGen a u.1 u.2) := by
  unfold betaCompactGen
  dsimp only
  have hP : Measurable (fun u : ℝ × ℝ ↦ proposalInvCDF a u.1) :=
    (measurable_proposalInvCDF a).comp measurable_fst
  have hA : Measurable (fun u : ℝ × ℝ ↦
      if u.1 ≤ 1 - a then
        proposalInvCDF a u.1 + kappa a * (1 - a - proposalInvCDF a u.1) *
          (1 - proposalInvCDF a u.1)
      else
        proposalInvCDF a u.1 + kappa a * (1 - a - proposalInvCDF a u.1) *
          proposalInvCDF a u.1) := by
    refine Measurable.ite (measurableSet_le measurable_fst measurable_const) ?_ ?_ <;> fun_prop
  refine Measurable.ite (measurableSet_le measurable_snd hA) ?_ ?_ <;> fun_prop

/-- For $0 < a < 1$ and $u_1 \in (0, 1)$, the branch-specialized mixture weight $A$ in Algorithm 2
coincides with `alphaWeight a (proposalInvCDF a u₁)`, so
`betaCompactGen a u₁ u₂ = condMixtureStep a (proposalInvCDF a u₁) u₂` for all $u_2 \in \mathbb{R}$.
-/
theorem betaCompactGen_eq_condMixtureStep_proposalInvCDF {a u₁ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hu₁0 : 0 < u₁) (hu₁1 : u₁ < 1) (u₂ : ℝ) :
    betaCompactGen a u₁ u₂ = condMixtureStep a (proposalInvCDF a u₁) u₂ := by
  obtain ⟨_, hhalf_iff⟩ := proposalInvCDF_mem_Ioo_and_le_half ha0 ha1 hu₁0 hu₁1
  unfold betaCompactGen
  dsimp only
  rw [condMixtureStep_def]
  have hA : (if u₁ ≤ 1 - a then
        proposalInvCDF a u₁ + kappa a * (1 - a - proposalInvCDF a u₁) * (1 - proposalInvCDF a u₁)
      else
        proposalInvCDF a u₁ + kappa a * (1 - a - proposalInvCDF a u₁) * proposalInvCDF a u₁) =
      alphaWeight a (proposalInvCDF a u₁) := by
    rw [alphaWeight_def]
    split_ifs with hle
    · have hhalf : proposalInvCDF a u₁ ≤ 1 / 2 := hhalf_iff.mpr hle
      rw [max_eq_right (by linarith)]
    · have hhalf : 1 / 2 < proposalInvCDF a u₁ := not_le.mp (mt hhalf_iff.mp hle)
      rw [max_eq_left (by linarith)]
  rw [hA]

end Papers.arxiv_2604_11199
