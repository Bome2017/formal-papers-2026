module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Ramsès Talla Waffo, "Structure and
   Zero Asymptotics of Differential Operators Associated with Ξ_n and Λ_n", arXiv:2604.13117
   (v1), https://arxiv.org/abs/2604.13117v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_13117.EulerianAsymptotics
public import Papers.arxiv_2604_13117.LimitDistribution
public import PaperLib.Analysis.Complex.MeasureCauchyTransform.Basic
public import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
public import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion
public import TauCeti.MeasureTheory.Measure.ResolventTransform.WeakConvergence

import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Tight

/-!
# Empirical Zero Asymptotics, CDF Convergence, and Quantile Laws

This module formalizes the three limiting zero-distribution corollaries at the end of Section 9
(`\label{cor:transport-zero-distribution}`, and
`\label{cor:transport-quantiles}`) of Luc Ramsès Talla Waffo's preprint
*Structure and Zero Asymptotics of Differential Operators Associated with $\Xi_n$ and $\Lambda_n$*
(`arXiv:2604.13117v1`).

## Main declarations

* **Empirical real-zero measures and Stieltjes transform identification**:
  - `empRealZeroMeasure`, `empRealZeroMeasure_def`, `isProbabilityMeasure_empRealZeroMeasure`,
    `empRealZeroMeasure_compl_Icc_eq_zero_of_allRootsInIoo`,
    `empRealZeroMeasure_compl_Ioo_eq_zero_of_allRootsInIoo`,
    `resolventTransform_empRealZeroMeasure`, `isRealHyperbolic_iterXi`,
    `isRealHyperbolic_iterLambda`, `resolventTransform_limitMeasure`.
* **Weak convergence of empirical zero distributions**:
  - `empRealZeroProbMeasure`, `limitProbMeasure`, `tendsto_empRealZeroMeasure_iterXi`,
    `tendsto_empRealZeroMeasure_iterLambda`, `empRealZeroMeasure_iterXi_Ioo_zero_one`,
    `empRealZeroMeasure_iterLambda_Ioo_zero_one`.
* **Pointwise convergence of empirical CDFs**:
  - `tendsto_cdf_empRealZeroMeasure_iterXi`, `tendsto_cdf_empRealZeroMeasure_iterLambda`.
* **Asymptotic quantile laws for ordered zeros**:
  - `orderedZero`, `strictMonoOn_orderedZero`, `orderedZero_mem_Ioo_of_allRootsInIoo`,
    `cdf_empRealZeroMeasure_orderedZero`, `tendsto_orderedZero_iterXi`,
    `tendsto_orderedZero_iterLambda`, `tendsto_limitCdf_orderedZero_sub_ratio_iterXi`,
    `tendsto_limitCdf_orderedZero_sub_ratio_iterLambda`,
    `tendsto_orderedZero_sub_limitQuantile_iterXi`,
    `tendsto_orderedZero_sub_limitQuantile_iterLambda`.

## Source correspondence

* Section 9, Corollary `\label{cor:transport-zero-distribution}` (`article4.tex`, lines
  2238–2252): `empRealZeroMeasure`, `resolventTransform_limitMeasure`,
  `tendsto_empRealZeroMeasure_iterXi`, `tendsto_empRealZeroMeasure_iterLambda`.
* Section 9, Corollary `\label{cor:transport-density-cdf}` (`article4.tex`, lines 2254–2289):
  `tendsto_cdf_empRealZeroMeasure_iterXi`, `tendsto_cdf_empRealZeroMeasure_iterLambda`.
* Section 9, Corollary `\label{cor:transport-quantiles}` (`article4.tex`, lines 2291–2351):
  `orderedZero`, `tendsto_orderedZero_iterXi`, `tendsto_orderedZero_iterLambda`,
  `tendsto_limitCdf_orderedZero_sub_ratio_iterXi`,
  `tendsto_limitCdf_orderedZero_sub_ratio_iterLambda`,
  `tendsto_orderedZero_sub_limitQuantile_iterXi`,
  `tendsto_orderedZero_sub_limitQuantile_iterLambda`.

## Formalization Notes

None.
-/

@[expose] public section

open Complex Filter MeasureTheory Metric Polynomial ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2604_13117

/-! ### Empirical zero measures and Stieltjes transform identification -/

section EmpiricalZeroMeasures

/-- Empirical zero measure $\mu_p := \frac{1}{\deg p} \sum_{p(r) = 0} \delta_r$ on $\mathbb{R}$
for a real-rooted polynomial $p \in \mathbb{R}[X]$ (`article4.tex`, lines 2239 & 2333). -/
noncomputable def empRealZeroMeasure (p : ℝ[X]) : Measure ℝ :=
  (p.natDegree : ℝ≥0∞)⁻¹ • ((p.roots.map Measure.dirac).sum)

theorem empRealZeroMeasure_def (p : ℝ[X]) :
    empRealZeroMeasure p = (p.natDegree : ℝ≥0∞)⁻¹ • ((p.roots.map Measure.dirac).sum) := rfl

private lemma sum_map_dirac_univ (s : Multiset ℝ) : ((s.map Measure.dirac).sum) univ = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, add_apply, Measure.dirac_apply,
      indicator_of_mem (mem_univ r), Pi.one_apply, ih, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one, add_comm]

private lemma isFiniteMeasure_sum_map_dirac (s : Multiset ℝ) :
    IsFiniteMeasure ((s.map Measure.dirac).sum) where
  measure_univ_lt_top := by
    rw [sum_map_dirac_univ]
    exact ENNReal.natCast_lt_top _

theorem isProbabilityMeasure_empRealZeroMeasure {p : ℝ[X]} (hp : p.Splits)
    (hdeg : 1 ≤ p.natDegree) : IsProbabilityMeasure (empRealZeroMeasure p) where
  measure_univ := by
    rw [empRealZeroMeasure_def, smul_apply, smul_eq_mul, sum_map_dirac_univ,
      ← hp.natDegree_eq_card_roots]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top _)

private lemma sum_map_dirac_compl_eq_zero {s : Multiset ℝ} {U : Set ℝ}
    (hs : ∀ r ∈ s, r ∈ U) : ((s.map Measure.dirac).sum) Uᶜ = 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    have hr : r ∈ U := hs r (Multiset.mem_cons_self r s)
    have hr_not : r ∉ Uᶜ := not_not.mpr hr
    rw [Multiset.map_cons, Multiset.sum_cons, add_apply, Measure.dirac_apply,
      indicator_of_notMem hr_not, zero_add]
    exact ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)

theorem empRealZeroMeasure_compl_Icc_eq_zero_of_allRootsInIoo {p : ℝ[X]}
    (hp : AllRootsInIoo p 0 1) : empRealZeroMeasure p (Icc (0 : ℝ) 1)ᶜ = 0 := by
  rw [empRealZeroMeasure_def, smul_apply, smul_eq_mul,
    sum_map_dirac_compl_eq_zero fun r hr ↦ Ioo_subset_Icc_self (hp.mem_Ioo hr), mul_zero]

theorem empRealZeroMeasure_compl_Ioo_eq_zero_of_allRootsInIoo {p : ℝ[X]}
    (hp : AllRootsInIoo p 0 1) : empRealZeroMeasure p (Ioo (0 : ℝ) 1)ᶜ = 0 := by
  rw [empRealZeroMeasure_def, smul_apply, smul_eq_mul,
    sum_map_dirac_compl_eq_zero fun r hr ↦ hp.mem_Ioo hr, mul_zero]

private lemma integrable_inv_sub_sum_dirac (s : Multiset ℝ) (z : ℂ) :
    Integrable (fun y : ℂ ↦ (z - y)⁻¹) ((s.map fun r : ℝ ↦ Measure.dirac (r : ℂ)).sum) := by
  induction s using Multiset.induction_on with
  | empty => simp [integrable_zero_measure]
  | cons r s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons]
    exact (integrable_dirac (by norm_num)).add_measure ih

private lemma complexCauchyTransform_sum_dirac (s : Multiset ℝ) (z : ℂ) :
    complexCauchyTransform ((s.map fun r : ℝ ↦ Measure.dirac (r : ℂ)).sum) z =
      (s.map fun r : ℝ ↦ (z - (r : ℂ))⁻¹).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons,
      complexCauchyTransform_add_of_integrable (integrable_dirac (by norm_num))
        (integrable_inv_sub_sum_dirac s z),
      complexCauchyTransform_dirac, ih, Multiset.map_cons, Multiset.sum_cons]

/-- Resolvent (Stieltjes) transform of `empRealZeroMeasure p` equals minus the normalized
logarithmic derivative of $p$. -/
theorem resolventTransform_empRealZeroMeasure {p : ℝ[X]} (hp : p.Splits)
    {z : ℂ} (hz : ((p.map (algebraMap ℝ ℂ)).eval z) ≠ 0) :
    resolventTransform (empRealZeroMeasure p) z =
      -((1 / (p.natDegree : ℂ)) * logDeriv (fun w : ℂ ↦ (p.map (algebraMap ℝ ℂ)).eval w) z) := by
  have hmap_zeros : ((empRealZeroMeasure p).map Complex.ofReal) =
      (p.natDegree : ℝ≥0∞)⁻¹ • ((p.roots.map fun r : ℝ ↦ Measure.dirac (r : ℂ)).sum) := by
    rw [empRealZeroMeasure_def, Measure.map_smul _ Complex.measurable_ofReal.aemeasurable]
    congr 1
    induction p.roots using Multiset.induction_on with
    | empty => simp
    | cons r s ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, Measure.map_add _ _ Complex.measurable_ofReal,
        Measure.map_dirac' Complex.measurable_ofReal, ih, Multiset.map_cons, Multiset.sum_cons]
  have hP : (p.map (algebraMap ℝ ℂ)).Splits := hp.map (algebraMap ℝ ℂ)
  have hdiv := hP.eval_derivative_div_eval_of_ne_zero hz
  rw [hp.roots_map (algebraMap ℝ ℂ), Multiset.map_map] at hdiv
  have hcauchy : PaperLib.ProbabilityTheory.cauchyTransform (empRealZeroMeasure p) z =
      (1 / (p.natDegree : ℂ)) * logDeriv (fun w : ℂ ↦ (p.map (algebraMap ℝ ℂ)).eval w) z := by
    rw [← complexCauchyTransform_map_ofReal, hmap_zeros, complexCauchyTransform_smul,
      complexCauchyTransform_sum_dirac, logDeriv_apply,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.ofReal_inv, Complex.ofReal_natCast,
      one_div]
    have hder : deriv (fun w : ℂ ↦ (p.map (algebraMap ℝ ℂ)).eval w) z =
        (p.map (algebraMap ℝ ℂ)).derivative.eval z :=
      ((p.map (algebraMap ℝ ℂ)).hasDerivAt z).deriv
    rw [hder, hdiv]
    simp [one_div]
  rw [PaperLib.ProbabilityTheory.cauchyTransform_def, neg_eq_iff_eq_neg] at hcauchy
  exact hcauchy

/-- Every iterate $P_n^\Xi$ ($n \ge 1$) is real hyperbolic for all $c, d \in \mathbb{R}$. -/
theorem isRealHyperbolic_iterXi (A : ℕ → ℝ) (c d : ℝ) (n : ℕ) :
    (iterXi A c d n).IsRealHyperbolic := by
  induction n using Nat.twoStepInduction with
  | zero =>
    have h0 : iterXi A c d 0 = 0 := rfl
    simp [h0]
  | one =>
    rw [iterXi_one, isRealHyperbolic_iff_splits]
    exact isRealHyperbolic_of_natDegree_le_one
      ((natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp)))
  | more k _ ih =>
    rw [iterXi_succ A c d (Nat.succ_pos k), isRealHyperbolic_iff_splits]
    exact isRealHyperbolic_C_mul _ (isRealHyperbolic_dXi ih)

/-- Every iterate $P_n^\Lambda$ ($n \ge 1$) is real hyperbolic for all $c, d \in \mathbb{R}$. -/
theorem isRealHyperbolic_iterLambda (B : ℕ → ℝ) (c d : ℝ) (n : ℕ) :
    (iterLambda B c d n).IsRealHyperbolic := by
  induction n using Nat.twoStepInduction with
  | zero =>
    have h0 : iterLambda B c d 0 = 0 := rfl
    simp [h0]
  | one =>
    rw [iterLambda_one, isRealHyperbolic_iff_splits]
    exact isRealHyperbolic_of_natDegree_le_one
      ((natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp)))
  | more k _ ih =>
    rw [iterLambda_succ B c d (Nat.succ_pos k), isRealHyperbolic_iff_splits]
    exact isRealHyperbolic_C_mul _ (isRealHyperbolic_dLambda ih)

private lemma mem_slitOmega_of_im_pos {z : ℂ} (hz : 0 < z.im) : z ∈ slitOmega := by
  intro x _ hzx
  have him := congrArg Complex.im hzx
  simp at him
  linarith

private lemma im_uParam_pos_of_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < (uParam z).im := by
  have hzΩ := mem_slitOmega_of_im_pos hz
  set s := Complex.sqrt z
  have hs_re : 0 < s.re := re_sqrt_pos_of_mem_slitOmega hzΩ
  have hsq : s ^ 2 = z := Complex.sq_sqrt z
  have him_sq : (s ^ 2).im = 2 * s.re * s.im := by
    simp only [sq, Complex.mul_im]; ring
  rw [hsq] at him_sq
  have hs_im : 0 < s.im := by
    by_contra hle
    have : 2 * s.re * s.im ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hle)
    linarith
  have hs1_ne : s + 1 ≠ 0 := sqrt_add_one_ne_zero_of_mem_slitOmega hzΩ
  rw [uParam_def]
  change 0 < ((s - 1) / (s + 1)).im
  rw [Complex.div_im, ← sub_div]
  have hnum : (s - 1).im * (s + 1).re - (s - 1).re * (s + 1).im = 2 * s.im := by
    simp only [Complex.sub_im, Complex.one_im, sub_zero, Complex.add_re, Complex.one_re,
      Complex.sub_re, Complex.add_im, add_zero]
    ring
  rw [hnum]
  exact div_pos (by positivity) (Complex.normSq_pos.mpr hs1_ne)

private lemma continuousAt_sqrt_of_mem_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ContinuousAt Complex.sqrt z :=
  (DifferentiableOn.differentiableAt Complex.differentiableOn_sqrt
    (Complex.isOpen_slitPlane.mem_nhds hz)).continuousAt

private lemma sqrt_ofReal_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Complex.sqrt (x : ℂ) = (Real.sqrt x : ℂ) := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · have hsq : Complex.sqrt (x : ℂ) ^ 2 = (Real.sqrt x : ℂ) ^ 2 := by
      rw [Complex.sq_sqrt]
      norm_cast
      exact (Real.sq_sqrt hx).symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact h
    · exfalso
      have hre_pos : 0 < (Complex.sqrt (x : ℂ)).re :=
        (Complex.sqrt_re_pos_iff (x : ℂ)).mpr
          (Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hpos)))
      have hre_neg : (Complex.sqrt (x : ℂ)).re = -Real.sqrt x := by
        simpa using congrArg Complex.re h
      have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hpos
      linarith

private lemma tendsto_neg_limitLogDeriv_im_nhdsGT_zero {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun η : ℝ ↦ (-limitLogDeriv ((x : ℂ) + (η : ℂ) * I)).im)
      (𝓝[>] 0) (𝓝 (π * limitDensity x)) := by
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx.1
  have hs_lt : Real.sqrt x < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hx.1.le hx.2
  have hz_lim : Tendsto (fun η : ℝ ↦ (x : ℂ) + (η : ℂ) * I) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
    simpa using (tendsto_const_nhds.add
      ((Complex.continuous_ofReal.tendsto 0).mul tendsto_const_nhds)).mono_left nhdsWithin_le_nhds
  have hx_slit : (x : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hx.1))
  have hs_lim : Tendsto (fun η : ℝ ↦ Complex.sqrt ((x : ℂ) + (η : ℂ) * I))
      (𝓝[>] 0) (𝓝 (Real.sqrt x : ℂ)) := by
    have h1 := (continuousAt_sqrt_of_mem_slitPlane hx_slit).tendsto.comp hz_lim
    rwa [sqrt_ofReal_of_nonneg hx.1.le] at h1
  set u₀ : ℝ := (Real.sqrt x - 1) / (Real.sqrt x + 1)
  have hu₀_neg : u₀ < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hs_lt) (by positivity)
  have hu_lim : Tendsto (fun η : ℝ ↦ uParam ((x : ℂ) + (η : ℂ) * I)) (𝓝[>] 0) (𝓝 (u₀ : ℂ)) := by
    have hnum : Tendsto (fun η : ℝ ↦ Complex.sqrt ((x : ℂ) + (η : ℂ) * I) - 1)
        (𝓝[>] 0) (𝓝 ((Real.sqrt x : ℂ) - 1)) := hs_lim.sub tendsto_const_nhds
    have hden : Tendsto (fun η : ℝ ↦ Complex.sqrt ((x : ℂ) + (η : ℂ) * I) + 1)
        (𝓝[>] 0) (𝓝 ((Real.sqrt x : ℂ) + 1)) := hs_lim.add tendsto_const_nhds
    have hden_ne : (Real.sqrt x : ℂ) + 1 ≠ 0 := by
      exact_mod_cast (add_pos hs_pos zero_lt_one).ne'
    convert hnum.div hden hden_ne using 1
    · ext η; rw [uParam_def]; rfl
    · congr 1; simp only [u₀]; push_cast; rfl
  have hu_within : Tendsto (fun η : ℝ ↦ uParam ((x : ℂ) + (η : ℂ) * I))
      (𝓝[>] 0) (𝓝[{w : ℂ | 0 ≤ w.im}] (u₀ : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hu_lim, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact (im_uParam_pos_of_im_pos (by simpa using hη)).le
  set L₀ : ℝ := Real.log ((1 - Real.sqrt x) / (1 + Real.sqrt x))
  have hlog_lim : Tendsto (fun η : ℝ ↦ Complex.log (uParam ((x : ℂ) + (η : ℂ) * I)))
      (𝓝[>] 0) (𝓝 ((L₀ : ℂ) + π * I)) := by
    have h1 := (Complex.tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
      (z := (u₀ : ℂ)) (by simpa using hu₀_neg) (by simp)).comp hu_within
    have hnorm : Real.log ‖(u₀ : ℂ)‖ = L₀ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hu₀_neg]
      dsimp [u₀, L₀]
      congr 1; ring
    rwa [hnorm] at h1
  set c₀ : ℝ := Real.sqrt x * (1 - x)
  have hc₀_pos : 0 < c₀ := mul_pos hs_pos (sub_pos.mpr hx.2)
  have hden_lim : Tendsto
      (fun η : ℝ ↦ Complex.sqrt ((x : ℂ) + (η : ℂ) * I) * (1 - ((x : ℂ) + (η : ℂ) * I)) *
        Complex.log (uParam ((x : ℂ) + (η : ℂ) * I)))
      (𝓝[>] 0) (𝓝 ((c₀ : ℂ) * ((L₀ : ℂ) + π * I))) := by
    have h1z : Tendsto (fun η : ℝ ↦ 1 - ((x : ℂ) + (η : ℂ) * I)) (𝓝[>] 0) (𝓝 (1 - (x : ℂ))) :=
      tendsto_const_nhds.sub hz_lim
    convert (hs_lim.mul h1z).mul hlog_lim using 2
    dsimp [c₀]; push_cast; ring
  have hden_ne : (c₀ : ℂ) * ((L₀ : ℂ) + π * I) ≠ 0 := by
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr hc₀_pos.ne') fun h0 ↦ ?_
    have him := congrArg Complex.im h0
    simp [Real.pi_ne_zero] at him
  have hquot_lim : Tendsto
      (fun η : ℝ ↦ -(2 / (Complex.sqrt ((x : ℂ) + (η : ℂ) * I) * (1 - ((x : ℂ) + (η : ℂ) * I)) *
        Complex.log (uParam ((x : ℂ) + (η : ℂ) * I)))))
      (𝓝[>] 0) (𝓝 (-(2 / ((c₀ : ℂ) * ((L₀ : ℂ) + π * I))))) :=
    ((tendsto_const_nhds (x := (2 : ℂ))).div hden_lim hden_ne).neg
  have him_lim : Tendsto
      (fun η : ℝ ↦ (-(2 / (Complex.sqrt ((x : ℂ) + (η : ℂ) * I) * (1 - ((x : ℂ) + (η : ℂ) * I)) *
        Complex.log (uParam ((x : ℂ) + (η : ℂ) * I))))).im)
      (𝓝[>] 0) (𝓝 ((-(2 / ((c₀ : ℂ) * ((L₀ : ℂ) + π * I)))).im)) :=
    Complex.continuous_im.continuousAt.tendsto.comp hquot_lim
  have him_val : (-(2 / ((c₀ : ℂ) * ((L₀ : ℂ) + π * I)))).im = π * limitDensity x := by
    rw [Complex.neg_im, Complex.div_im]
    have hre_den : ((c₀ : ℂ) * ((L₀ : ℂ) + π * I)).re = c₀ * L₀ := by simp
    have him_den : ((c₀ : ℂ) * ((L₀ : ℂ) + π * I)).im = c₀ * π := by simp
    have hnsq : Complex.normSq ((c₀ : ℂ) * ((L₀ : ℂ) + π * I)) = c₀ ^ 2 * (L₀ ^ 2 + π ^ 2) := by
      rw [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_apply]
      simp; ring
    rw [hre_den, him_den, hnsq, limitDensity_of_mem_Ioo hx]
    dsimp [c₀, L₀]
    have hden0 : Real.sqrt x * (1 - x) *
        (Real.log ((1 - Real.sqrt x) / (1 + Real.sqrt x)) ^ 2 + π ^ 2) ≠ 0 := by
      positivity [Real.pi_pos, hs_pos, sub_pos.mpr hx.2]
    field_simp [hc₀_pos.ne', hden0, Real.pi_ne_zero]
    ring
  rw [him_val] at him_lim
  refine him_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  have hzΩ : (x : ℂ) + (η : ℂ) * I ∈ slitOmega := mem_slitOmega_of_im_pos (by simpa using hη)
  rw [limitLogDeriv_eq hzΩ]

private noncomputable def logExt (p : ℝ × ℝ) : ℂ :=
  if p.2 = 0 then (Real.log ((1 - Real.sqrt p.1) / (1 + Real.sqrt p.1)) : ℂ) + π * I
  else Complex.log (uParam ((p.1 : ℂ) + (p.2 : ℂ) * I))

private lemma continuousAt_uParam_ofReal {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ContinuousAt (fun p : ℝ × ℝ ↦ uParam ((p.1 : ℂ) + (p.2 : ℂ) * I)) (x₀, 0) := by
  have hz_cont : ContinuousAt (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * I) (x₀, 0) :=
    (Complex.continuous_ofReal.comp continuous_fst).continuousAt.add
      ((Complex.continuous_ofReal.comp continuous_snd).continuousAt.mul continuousAt_const)
  have hx₀_slit : ((x₀ : ℂ) + ((0 : ℝ) : ℂ) * I) ∈ Complex.slitPlane := by
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hx₀))
  have hs_cont : ContinuousAt
      (fun p : ℝ × ℝ ↦ Complex.sqrt ((p.1 : ℂ) + (p.2 : ℂ) * I)) (x₀, 0) :=
    ContinuousAt.comp (g := Complex.sqrt) (f := fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * I)
      (continuousAt_sqrt_of_mem_slitPlane hx₀_slit) hz_cont
  have hden_ne : Complex.sqrt ((x₀ : ℂ) + ((0 : ℝ) : ℂ) * I) + 1 ≠ 0 := by
    simp only [Complex.ofReal_zero, zero_mul, add_zero, sqrt_ofReal_of_nonneg hx₀.le]
    exact_mod_cast (add_pos (Real.sqrt_pos.mpr hx₀) zero_lt_one).ne'
  exact (hs_cont.sub continuousAt_const).div (hs_cont.add continuousAt_const) hden_ne

private lemma uParam_ofReal_zero {x₀ : ℝ} (hx₀ : 0 ≤ x₀) :
    uParam ((x₀ : ℂ) + ((0 : ℝ) : ℂ) * I) =
      (((Real.sqrt x₀ - 1) / (Real.sqrt x₀ + 1) : ℝ) : ℂ) := by
  rw [uParam_def]
  simp only [Complex.ofReal_zero, zero_mul, add_zero, sqrt_ofReal_of_nonneg hx₀]
  push_cast; rfl

private lemma continuousAt_logExt_axis {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt
      (fun p : ℝ × ℝ ↦ (Real.log ((1 - Real.sqrt p.1) / (1 + Real.sqrt p.1)) : ℂ) + π * I)
      (x₀, 0) := by
  have hs₀_pos : 0 < Real.sqrt x₀ := Real.sqrt_pos.mpr hx₀.1
  have hs₀_lt : Real.sqrt x₀ < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hx₀.1.le hx₀.2
  have h1 : ContinuousAt
      (fun x : ℝ ↦ (Real.log ((1 - Real.sqrt x) / (1 + Real.sqrt x)) : ℂ) + π * I) x₀ := by
    refine (Complex.continuous_ofReal.continuousAt.comp ((Real.continuousAt_log ?_).comp ?_)).add
      continuousAt_const
    · exact (div_pos (sub_pos.mpr hs₀_lt) (add_pos zero_lt_one hs₀_pos)).ne'
    · exact (continuousAt_const.sub Real.continuous_sqrt.continuousAt).div
        (continuousAt_const.add Real.continuous_sqrt.continuousAt)
        (add_pos zero_lt_one hs₀_pos).ne'
  exact ContinuousAt.comp
    (g := fun x : ℝ ↦ (Real.log ((1 - Real.sqrt x) / (1 + Real.sqrt x)) : ℂ) + π * I)
    (f := Prod.fst) h1 continuous_fst.continuousAt

private lemma continuousOn_logExt {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ContinuousOn logExt (Icc a b ×ˢ Icc (0 : ℝ) 1) := by
  intro ⟨x₀, η₀⟩ ⟨hx₀, hη₀⟩
  have hx₀_Ioo : x₀ ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le ha hx₀.1, lt_of_le_of_lt hx₀.2 hb⟩
  have hs₀_pos : 0 < Real.sqrt x₀ := Real.sqrt_pos.mpr hx₀_Ioo.1
  have hs₀_lt : Real.sqrt x₀ < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hx₀_Ioo.1.le hx₀_Ioo.2
  rcases eq_or_lt_of_le hη₀.1 with hη₀0 | hη₀_pos
  · dsimp only at hη₀0; subst hη₀0
    have hval0 : logExt (x₀, 0) =
        (Real.log ((1 - Real.sqrt x₀) / (1 + Real.sqrt x₀)) : ℂ) + π * I := by
      simp [logExt]
    rw [ContinuousWithinAt, hval0, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    set u₀ : ℝ := (Real.sqrt x₀ - 1) / (Real.sqrt x₀ + 1)
    have hu₀_neg : u₀ < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hs₀_lt) (by positivity)
    have hlog_nhds := Complex.tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
      (z := (u₀ : ℂ)) (by simpa using hu₀_neg) (by simp)
    have hnorm : Real.log ‖(u₀ : ℂ)‖ = Real.log ((1 - Real.sqrt x₀) / (1 + Real.sqrt x₀)) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hu₀_neg]
      dsimp [u₀]; congr 1; ring
    rw [hnorm, Metric.tendsto_nhdsWithin_nhds] at hlog_nhds
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hlog_nhds ε hε
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
      Metric.continuousAt_iff.mp (continuousAt_uParam_ofReal hx₀_Ioo.1) δ₁ hδ₁_pos
    obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ :=
      Metric.continuousAt_iff.mp (continuousAt_logExt_axis hx₀_Ioo) ε hε
    refine ⟨min δ₂ δ₃, lt_min hδ₂_pos hδ₃_pos, fun p hp hdist ↦ ?_⟩
    by_cases hp2 : p.2 = 0
    · have hval : logExt p =
          (Real.log ((1 - Real.sqrt p.1) / (1 + Real.sqrt p.1)) : ℂ) + π * I := by
        simp [logExt, hp2]
      rw [hval]
      exact hδ₃ (lt_of_lt_of_le hdist (min_le_right _ _))
    · have hval : logExt p = Complex.log (uParam ((p.1 : ℂ) + (p.2 : ℂ) * I)) := by
        simp [logExt, hp2]
      rw [hval]
      have hp2_pos : 0 < p.2 := lt_of_le_of_ne hp.2.1 (Ne.symm hp2)
      have hdist_u : dist (uParam ((p.1 : ℂ) + (p.2 : ℂ) * I)) (u₀ : ℂ) < δ₁ := by
        rw [← uParam_ofReal_zero hx₀_Ioo.1.le]
        exact hδ₂ (lt_of_lt_of_le hdist (min_le_left _ _))
      exact hδ₁ (im_uParam_pos_of_im_pos (by simpa using hp2_pos)).le hdist_u
  · have hη₀_ne : η₀ ≠ 0 := hη₀_pos.ne'
    have hev : logExt =ᶠ[𝓝 (x₀, η₀)]
        fun p : ℝ × ℝ ↦ Complex.log (uParam ((p.1 : ℂ) + (p.2 : ℂ) * I)) := by
      filter_upwards [(continuous_snd.tendsto (x₀, η₀)).eventually_ne hη₀_ne] with p hp
      simp [logExt, hp]
    refine ContinuousWithinAt.congr_of_eventuallyEq ?_ (nhdsWithin_le_nhds hev)
      (by simp [logExt, hη₀_ne])
    have hz_cont : ContinuousAt (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * I) (x₀, η₀) :=
      (Complex.continuous_ofReal.comp continuous_fst).continuousAt.add
        ((Complex.continuous_ofReal.comp continuous_snd).continuousAt.mul continuousAt_const)
    have hz₀_Ω : (x₀ : ℂ) + (η₀ : ℂ) * I ∈ slitOmega :=
      mem_slitOmega_of_im_pos (by simpa using hη₀_pos)
    have hu_diff : DifferentiableAt ℂ uParam ((x₀ : ℂ) + (η₀ : ℂ) * I) :=
      differentiableOn_uParam.differentiableAt (isOpen_slitOmega.mem_nhds hz₀_Ω)
    have hu_comp : ContinuousAt (fun p : ℝ × ℝ ↦ uParam ((p.1 : ℂ) + (p.2 : ℂ) * I)) (x₀, η₀) :=
      ContinuousAt.comp (g := uParam) (f := fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * I)
        hu_diff.continuousAt hz_cont
    exact (hu_comp.clog (uParam_mem_slitPlane hz₀_Ω)).continuousWithinAt

private lemma tendsto_intervalIntegral_neg_limitLogDeriv_im {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    Tendsto (fun η : ℝ ↦ π⁻¹ * ∫ x in a..b, (-limitLogDeriv ((x : ℂ) + (η : ℂ) * I)).im)
      (𝓝[>] 0) (𝓝 (limitCdf b - limitCdf a)) := by
  have hK_comp : IsCompact (Icc a b ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hK_ne : (Icc a b ×ˢ Icc (0 : ℝ) 1).Nonempty :=
    ⟨(a, 0), ⟨left_mem_Icc.mpr hab.le, left_mem_Icc.mpr zero_le_one⟩⟩
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ :=
    hK_comp.exists_isMinOn hK_ne (continuous_norm.comp_continuousOn (continuousOn_logExt ha hb))
  set mL : ℝ := ‖logExt p₀‖
  have hmL_pos : 0 < mL := by
    rw [norm_pos_iff]
    intro h0
    have him0 : (logExt p₀).im = 0 := by simp [h0]
    dsimp [logExt] at him0
    split_ifs at him0 with hp2
    · simp [Real.pi_ne_zero] at him0
    · have hp2_pos : 0 < p₀.2 := lt_of_le_of_ne hp₀_mem.2.1 (Ne.symm hp2)
      have hu_im : 0 < (uParam ((p₀.1 : ℂ) + (p₀.2 : ℂ) * I)).im :=
        im_uParam_pos_of_im_pos (by simpa using hp2_pos)
      have hw_ne : uParam ((p₀.1 : ℂ) + (p₀.2 : ℂ) * I) ≠ 0 := fun hw0 ↦ by
        rw [hw0, Complex.zero_im] at hu_im
        exact lt_irrefl 0 hu_im
      have him_eq : (Complex.log (uParam ((p₀.1 : ℂ) + (p₀.2 : ℂ) * I))).im = 0 := him0
      have hexp := congrArg Complex.im (Complex.exp_log hw_ne)
      rw [Complex.exp_im, him_eq, Real.sin_zero, mul_zero] at hexp
      linarith
  set M : ℝ := 2 / (Real.sqrt a * (1 - b) * mL)
  have hM_nonneg : 0 ≤ M := by positivity [Real.sqrt_pos.mpr ha, sub_pos.mpr hb]
  have hdom : ∀ᶠ (η : ℝ) in 𝓝[>] (0 : ℝ), ∀ (x : ℝ), x ∈ Set.Ioc a b →
      ‖(-limitLogDeriv ((x : ℂ) + (η : ℂ) * I)).im‖ ≤ M := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with η hη x hx
    have hx_cc : x ∈ Icc a b := Ioc_subset_Icc_self hx
    have hzΩ : (x : ℂ) + (η : ℂ) * I ∈ slitOmega := mem_slitOmega_of_im_pos (by simpa using hη.1)
    have hs_lb : Real.sqrt a ≤ ‖Complex.sqrt ((x : ℂ) + (η : ℂ) * I)‖ := by
      have ha_le : a ≤ ‖(x : ℂ) + (η : ℂ) * I‖ := by
        calc a ≤ x := hx_cc.1
          _ = ((x : ℂ) + (η : ℂ) * I).re := by simp
          _ ≤ |((x : ℂ) + (η : ℂ) * I).re| := le_abs_self _
          _ ≤ ‖(x : ℂ) + (η : ℂ) * I‖ := Complex.abs_re_le_norm _
      have hsq : Real.sqrt a ^ 2 ≤ ‖Complex.sqrt ((x : ℂ) + (η : ℂ) * I)‖ ^ 2 := by
        rw [Real.sq_sqrt ha.le, ← norm_pow, Complex.sq_sqrt]
        exact ha_le
      nlinarith [Real.sqrt_nonneg a, norm_nonneg (Complex.sqrt ((x : ℂ) + (η : ℂ) * I))]
    have h1z_lb : 1 - b ≤ ‖1 - ((x : ℂ) + (η : ℂ) * I)‖ := by
      calc 1 - b ≤ 1 - x := by linarith [hx_cc.2]
        _ = (1 - ((x : ℂ) + (η : ℂ) * I)).re := by simp
        _ ≤ |(1 - ((x : ℂ) + (η : ℂ) * I)).re| := le_abs_self _
        _ ≤ ‖1 - ((x : ℂ) + (η : ℂ) * I)‖ := Complex.abs_re_le_norm _
    have hlog_lb : mL ≤ ‖Complex.log (uParam ((x : ℂ) + (η : ℂ) * I))‖ := by
      have hm := hp₀_min (mk_mem_prod hx_cc (Ioo_subset_Icc_self hη))
      dsimp [logExt] at hm
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hη.1.ne'] at hm
      exact hm
    rw [limitLogDeriv_eq hzΩ]
    calc ‖(-(2 / (Complex.sqrt ((x : ℂ) + (η : ℂ) * I) * (1 - ((x : ℂ) + (η : ℂ) * I)) *
            Complex.log (uParam ((x : ℂ) + (η : ℂ) * I))))).im‖
        ≤ ‖-(2 / (Complex.sqrt ((x : ℂ) + (η : ℂ) * I) * (1 - ((x : ℂ) + (η : ℂ) * I)) *
            Complex.log (uParam ((x : ℂ) + (η : ℂ) * I))))‖ := Complex.abs_im_le_norm _
      _ = 2 / (‖Complex.sqrt ((x : ℂ) + (η : ℂ) * I)‖ * ‖1 - ((x : ℂ) + (η : ℂ) * I)‖ *
            ‖Complex.log (uParam ((x : ℂ) + (η : ℂ) * I))‖) := by
          rw [norm_neg, norm_div, norm_mul, norm_mul]; norm_num
      _ ≤ M := by
          dsimp [M]
          gcongr
  have hint_lim : Tendsto (fun η : ℝ ↦ ∫ x in a..b, (-limitLogDeriv ((x : ℂ) + (η : ℂ) * I)).im)
      (𝓝[>] 0) (𝓝 (∫ x in a..b, π * limitDensity x)) := by
    simp_rw [intervalIntegral.integral_of_le hab.le]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M) ?_ ?_
      (integrable_const M) ?_
    · filter_upwards [self_mem_nhdsWithin] with η hη
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      intro x hx
      have hzΩ : (x : ℂ) + (η : ℂ) * I ∈ slitOmega := mem_slitOmega_of_im_pos (by simpa using hη)
      have hz_cont : ContinuousAt (fun y : ℝ ↦ (y : ℂ) + (η : ℂ) * I) x :=
        Complex.continuous_ofReal.continuousAt.add continuousAt_const
      have hdiff : DifferentiableAt ℂ limitLogDeriv ((x : ℂ) + (η : ℂ) * I) :=
        differentiableOn_limitLogDeriv.differentiableAt (isOpen_slitOmega.mem_nhds hzΩ)
      have hcomp : ContinuousAt (fun y : ℝ ↦ -limitLogDeriv ((y : ℂ) + (η : ℂ) * I)) x :=
        (ContinuousAt.comp (g := limitLogDeriv) (f := fun y : ℝ ↦ (y : ℂ) + (η : ℂ) * I)
          hdiff.continuousAt hz_cont).neg
      exact (Complex.continuous_im.continuousAt.comp hcomp).continuousWithinAt
    · filter_upwards [hdom] with η hη
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using hη x hx
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact tendsto_neg_limitLogDeriv_im_nhdsGT_zero
        ⟨lt_of_lt_of_le ha hx.1.le, lt_of_le_of_lt hx.2 hb⟩
  have hsub_uIcc : uIcc a b ⊆ Ioo (0 : ℝ) 1 := by
    rw [uIcc_of_le hab.le]
    exact fun x hx ↦ ⟨lt_of_lt_of_le ha hx.1, lt_of_le_of_lt hx.2 hb⟩
  have hcdf_eq : π⁻¹ * ∫ x in a..b, π * limitDensity x = limitCdf b - limitCdf a := by
    rw [intervalIntegral.integral_const_mul, ← mul_assoc, inv_mul_cancel₀ Real.pi_ne_zero, one_mul]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ hasDerivAt_limitCdf (hsub_uIcc hx))
      ((continuousOn_limitDensity_Ioo.mono hsub_uIcc).intervalIntegrable)
  rw [← hcdf_eq]
  exact hint_lim.const_mul π⁻¹

/-- **Stieltjes transform identification for `limitMeasure`**:
for every $z \in \mathbb{C}$ with $\mathrm{Im}\, z > 0$,
$\int_{\mathbb{R}} \frac{d\mu(x)}{x - z} = -s_\infty(z)$. -/
theorem resolventTransform_limitMeasure {z : ℂ} (hz : 0 < z.im) :
    resolventTransform limitMeasure z = -limitLogDeriv z := by
  let P : ℕ → ProbabilityMeasure ℝ := fun k ↦
    ⟨empRealZeroMeasure (xiTilde (k + 2)),
      isProbabilityMeasure_empRealZeroMeasure (allRootsInIoo_xiTilde (by omega)).splits
        (by rw [natDegree_xiTilde (by omega)]; omega)⟩
  let S : Set (ProbabilityMeasure ℝ) := range P
  have h_tight : IsTightMeasureSet {((μ : ProbabilityMeasure ℝ) : Measure ℝ) | μ ∈ S} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    refine ⟨Icc (0 : ℝ) 1, isCompact_Icc, ?_⟩
    rintro μ ⟨_, ⟨k, rfl⟩, rfl⟩
    simp only [P, ProbabilityMeasure.coe_mk,
      empRealZeroMeasure_compl_Icc_eq_zero_of_allRootsInIoo
        (allRootsInIoo_xiTilde (by omega : 1 ≤ k + 2))]
    exact hε.le
  have h_comp : IsCompact (closure S) := isCompact_closure_of_isTightMeasureSet h_tight
  obtain ⟨μ₀, _, φ, hφ_mono, hφ_lim⟩ :=
    h_comp.tendsto_subseq fun k ↦ subset_closure (mem_range_self k)
  have hres_μ₀ : ∀ w : ℂ, 0 < w.im →
      resolventTransform (μ₀ : Measure ℝ) w = -limitLogDeriv w := by
    intro w hw
    have hwΩ : w ∈ slitOmega := mem_slitOmega_of_im_pos hw
    have h1 := ProbabilityMeasure.tendsto_resolventTransform_of_tendsto hφ_lim hw.ne'
    have hφ2_top : Tendsto (fun k : ℕ ↦ φ k + 2) atTop atTop :=
      (Filter.tendsto_add_atTop_nat 2).comp hφ_mono.tendsto_atTop
    have hld_w : Tendsto
        (fun k : ℕ ↦ (1 / ((φ k + 2 : ℕ) : ℂ)) *
          logDeriv (fun u : ℂ ↦ ((xiTilde (φ k + 2)).map (algebraMap ℝ ℂ)).eval u) w)
        atTop (𝓝 (limitLogDeriv w)) :=
      ((tendstoLocallyUniformlyOn_logDeriv_xiTilde.tendsto_at hwΩ).comp hφ2_top)
    have hscale : Tendsto (fun k : ℕ ↦ -(((φ k + 2 : ℕ) : ℂ) / ((φ k + 1 : ℕ) : ℂ)))
        atTop (𝓝 (-1)) := by
      have heq : (fun k : ℕ ↦ -(((φ k + 2 : ℕ) : ℂ) / ((φ k + 1 : ℕ) : ℂ))) =
          fun k : ℕ ↦ -(1 + (((1 : ℝ) / ((φ k + 1 : ℕ) : ℝ) : ℝ) : ℂ)) := by
        ext k
        have hk0 : ((φ k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; field_simp [hk0]; ring
      rw [heq]
      have hinvR : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((φ k + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp
            ((Filter.tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop))
      have hinvC : Tendsto (fun k : ℕ ↦ (((1 : ℝ) / ((φ k + 1 : ℕ) : ℝ) : ℝ) : ℂ))
          atTop (𝓝 0) := by
        convert Complex.continuous_ofReal.continuousAt.tendsto.comp hinvR using 1
        ext k; simp
      simpa using ((tendsto_const_nhds (x := (1 : ℂ))).add hinvC).neg
    have h2 : Tendsto (fun k : ℕ ↦ resolventTransform (P (φ k) : Measure ℝ) w)
        atTop (𝓝 (-limitLogDeriv w)) := by
      have hmul := hscale.mul hld_w
      rw [neg_one_mul] at hmul
      refine hmul.congr fun k ↦ ?_
      dsimp only [P, ProbabilityMeasure.coe_mk]
      have hdeg : (xiTilde (φ k + 2)).natDegree = φ k + 1 := by
        rw [natDegree_xiTilde (by omega)]; omega
      rw [resolventTransform_empRealZeroMeasure (allRootsInIoo_xiTilde (by omega)).splits
        (eval_map_ne_zero_of_allRootsInIoo (allRootsInIoo_xiTilde (by omega)) hwΩ),
        hdeg]
      have hk1 : ((φ k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hk2 : ((φ k + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hk1, hk2]
    exact tendsto_nhds_unique h1 h2
  have hstieltjes : ∀ {a b : ℝ}, 0 < a → a < b → b < 1 →
      (μ₀ : Measure ℝ).real (Ioo a b) +
        ((μ₀ : Measure ℝ).real {a} + (μ₀ : Measure ℝ).real {b}) / 2 =
        limitCdf b - limitCdf a := by
    intro a b ha hab hb
    have h1 := tendsto_intervalIntegral_im_resolventTransform (μ := (μ₀ : Measure ℝ)) hab
    have h2 := tendsto_intervalIntegral_neg_limitLogDeriv_im ha hab hb
    have heq : (fun η : ℝ ↦ π⁻¹ * ∫ x in a..b,
          (resolventTransform (μ₀ : Measure ℝ) ((x : ℂ) + (η : ℂ) * I)).im) =ᶠ[𝓝[>] 0]
        fun η : ℝ ↦ π⁻¹ * ∫ x in a..b, (-limitLogDeriv ((x : ℂ) + (η : ℂ) * I)).im := by
      filter_upwards [self_mem_nhdsWithin] with η hη
      congr 1
      exact intervalIntegral.integral_congr fun x _ ↦
        congrArg Complex.im (hres_μ₀ _ (by simpa using hη))
    exact tendsto_nhds_unique (h1.congr' heq) h2
  have hIoo_le : ∀ {a b : ℝ}, 0 < a → a < b → b < 1 →
      (μ₀ : Measure ℝ).real (Ioo a b) ≤ limitCdf b - limitCdf a := by
    intro a b ha hab hb
    have h := hstieltjes ha hab hb
    have ha0 : 0 ≤ (μ₀ : Measure ℝ).real {a} := measureReal_nonneg
    have hb0 : 0 ≤ (μ₀ : Measure ℝ).real {b} := measureReal_nonneg
    linarith
  have hIoo_01_le : (μ₀ : Measure ℝ).real (Ioo 0 1) ≤ 1 :=
    probReal_univ (μ := (μ₀ : Measure ℝ)) ▸
      measureReal_mono (subset_univ _) (measure_ne_top _ _)
  have hIoo_01_ge : 1 ≤ (μ₀ : Measure ℝ).real (Ioo 0 1) := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have h_ev_a : ∀ᶠ a in 𝓝[>] (0 : ℝ), limitCdf a < ε / 2 ∧ a ∈ Ioo (0 : ℝ) (1 / 2) :=
      Filter.Eventually.and
        (tendsto_limitCdf_nhdsGT_zero.eventually (eventually_lt_nhds (half_pos hε)))
        (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))
    have h_ev_b : ∀ᶠ b in 𝓝[<] (1 : ℝ),
        1 - ε / 2 < limitCdf b ∧ b ∈ Ioo ((1 : ℝ) / 2) 1 :=
      Filter.Eventually.and
        (tendsto_limitCdf_nhdsLT_one.eventually (eventually_gt_nhds (sub_lt_self 1 (half_pos hε))))
        (Ioo_mem_nhdsLT (by norm_num : (1 : ℝ) / 2 < 1))
    obtain ⟨a, ha_cdf, ha_mem⟩ := h_ev_a.exists
    obtain ⟨b, hb_cdf, hb_mem⟩ := h_ev_b.exists
    have hab : a < b := lt_trans ha_mem.2 hb_mem.1
    have h1 := hstieltjes ha_mem.1 hab hb_mem.2
    have hsub_le : (μ₀ : Measure ℝ).real (Ioo a b) +
        ((μ₀ : Measure ℝ).real {a} + (μ₀ : Measure ℝ).real {b}) / 2 ≤
        (μ₀ : Measure ℝ).real (Icc a b) := by
      have hIcc_eq : (μ₀ : Measure ℝ).real (Icc a b) =
          (μ₀ : Measure ℝ).real (Ioo a b) + (μ₀ : Measure ℝ).real {a} +
            (μ₀ : Measure ℝ).real {b} := by
        rw [← Ico_union_right hab.le, ← Ioo_union_left hab,
          measureReal_union (by simp [hab.ne']) (measurableSet_singleton b),
          measureReal_union (by simp) (measurableSet_singleton a)]
      have ha0 : 0 ≤ (μ₀ : Measure ℝ).real {a} := measureReal_nonneg
      have hb0 : 0 ≤ (μ₀ : Measure ℝ).real {b} := measureReal_nonneg
      linarith
    have hIcc_01 : (μ₀ : Measure ℝ).real (Icc a b) ≤ (μ₀ : Measure ℝ).real (Ioo 0 1) :=
      measureReal_mono (Icc_subset_Ioo ha_mem.1 hb_mem.2) (measure_ne_top _ _)
    linarith
  have hIoo_01_eq : (μ₀ : Measure ℝ).real (Ioo 0 1) = 1 := le_antisymm hIoo_01_le hIoo_01_ge
  have hcompl_01 : (μ₀ : Measure ℝ).real (Ioo 0 1)ᶜ = 0 := by
    rw [probReal_compl_eq_one_sub measurableSet_Ioo, hIoo_01_eq, sub_self]
  have h_no_atom : ∀ x : ℝ, (μ₀ : Measure ℝ).real {x} = 0 := by
    intro x
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · obtain ⟨a, ha0, hax⟩ := exists_between hx.1
      obtain ⟨b, hxb, hb1⟩ := exists_between hx.2
      have hlim_a : Tendsto (fun n : ℕ ↦ x - (x - a) / ((n : ℝ) + 2)) atTop (𝓝 x) := by
        have h0 : Tendsto (fun n : ℕ ↦ (x - a) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using (tendsto_const_nhds (x := x)).sub h0
      have hlim_b : Tendsto (fun n : ℕ ↦ x + (b - x) / ((n : ℝ) + 2)) atTop (𝓝 x) := by
        have h0 : Tendsto (fun n : ℕ ↦ (b - x) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using (tendsto_const_nhds (x := x)).add h0
      have hx_le_diff : ∀ n : ℕ, (μ₀ : Measure ℝ).real {x} ≤
          limitCdf (x + (b - x) / ((n : ℝ) + 2)) - limitCdf (x - (x - a) / ((n : ℝ) + 2)) := by
        intro n
        have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hxa : 0 < (x - a) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hax) hpos
        have hbx : 0 < (b - x) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hxb) hpos
        have hxa_lt : (x - a) / ((n : ℝ) + 2) < x - a :=
          div_lt_self (sub_pos.mpr hax) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have hbx_lt : (b - x) / ((n : ℝ) + 2) < b - x :=
          div_lt_self (sub_pos.mpr hxb) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have hsub_n : {x} ⊆ Ioo (x - (x - a) / ((n : ℝ) + 2)) (x + (b - x) / ((n : ℝ) + 2)) :=
          singleton_subset_iff.mpr ⟨by linarith, by linarith⟩
        exact (measureReal_mono hsub_n (measure_ne_top _ _)).trans
          (hIoo_le (by linarith) (by linarith) (by linarith))
      have hlim_diff : Tendsto
          (fun n : ℕ ↦ limitCdf (x + (b - x) / ((n : ℝ) + 2)) -
            limitCdf (x - (x - a) / ((n : ℝ) + 2)))
          atTop (𝓝 (limitCdf x - limitCdf x)) :=
        (continuous_limitCdf.tendsto x).comp hlim_b |>.sub
          ((continuous_limitCdf.tendsto x).comp hlim_a)
      rw [sub_self] at hlim_diff
      exact le_antisymm
        (ge_of_tendsto hlim_diff (Eventually.of_forall hx_le_diff)) measureReal_nonneg
    · have hsub : ({x} : Set ℝ) ⊆ (Ioo 0 1)ᶜ := singleton_subset_iff.mpr hx
      exact le_antisymm (hcompl_01 ▸ measureReal_mono hsub (measure_ne_top _ _)) measureReal_nonneg
  have hIoo_eq : ∀ {a b : ℝ}, 0 < a → a < b → b < 1 →
      (μ₀ : Measure ℝ).real (Ioo a b) = limitCdf b - limitCdf a := by
    intro a b ha hab hb
    have h := hstieltjes ha hab hb
    rw [h_no_atom a, h_no_atom b] at h
    linarith
  have h_eq_limitMeasure : (μ₀ : Measure ℝ) = limitMeasure := by
    refine Measure.ext_of_Iic _ _ fun x ↦ ?_
    have h1 : (μ₀ : Measure ℝ).real (Iic x) = limitCdf x := by
      rcases le_or_gt x 0 with hx0 | hx0
      · have hsub : Iic x ⊆ (Ioo 0 1)ᶜ := fun y hy h ↦ not_lt.mpr (hy.trans hx0) h.1
        rw [limitCdf_of_nonpos hx0]
        exact le_antisymm
          (hcompl_01 ▸ measureReal_mono hsub (measure_ne_top _ _)) measureReal_nonneg
      · rcases lt_or_ge x 1 with hx1 | hx1
        · have h_union : Ioo (0 : ℝ) x = ⋃ n : ℕ, Ioo (x / ((n : ℝ) + 2)) x := by
            ext y
            simp only [mem_Ioo, mem_iUnion]
            refine ⟨fun ⟨hy0, hyx⟩ ↦ ?_,
              fun ⟨n, hyn, hyx⟩ ↦ ⟨lt_of_le_of_lt (by positivity) hyn, hyx⟩⟩
            obtain ⟨n, hn⟩ := exists_nat_gt (x / y)
            refine ⟨n, ?_, hyx⟩
            rw [div_lt_iff₀ (by positivity)]
            have h1 : x < (n : ℝ) * y := (div_lt_iff₀ hy0).mp hn
            nlinarith
          have hlim_meas : Tendsto (fun n : ℕ ↦ (μ₀ : Measure ℝ).real (Ioo (x / ((n : ℝ) + 2)) x))
              atTop (𝓝 ((μ₀ : Measure ℝ).real (Ioo 0 x))) := by
            rw [h_union]
            refine (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
              (tendsto_measure_iUnion_atTop fun n m hnm ↦ Ioo_subset_Ioo_left ?_)
            exact div_le_div_of_nonneg_left hx0.le (by positivity) (by gcongr)
          have hdiv : Tendsto (fun n : ℕ ↦ x / ((n : ℝ) + 2)) atTop (𝓝[>] 0) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨?_, Eventually.of_forall fun n ↦ div_pos hx0 (by positivity)⟩
            simpa using tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          have hlim_cdf : Tendsto (fun n : ℕ ↦ limitCdf x - limitCdf (x / ((n : ℝ) + 2)))
              atTop (𝓝 (limitCdf x)) := by
            simpa using tendsto_const_nhds.sub (tendsto_limitCdf_nhdsGT_zero.comp hdiv)
          have hIoo_0x : (μ₀ : Measure ℝ).real (Ioo 0 x) = limitCdf x :=
            tendsto_nhds_unique hlim_meas (hlim_cdf.congr fun n ↦
              (hIoo_eq (div_pos hx0 (by positivity))
                (div_lt_self hx0 (by linarith [Nat.cast_nonneg (α := ℝ) n])) hx1).symm)
          have hle1 : (μ₀ : Measure ℝ).real (Ioo 0 x) ≤ (μ₀ : Measure ℝ).real (Iic x) :=
            measureReal_mono (fun y hy ↦ hy.2.le) (measure_ne_top _ _)
          have hle2 : (μ₀ : Measure ℝ).real (Iic x) ≤ (μ₀ : Measure ℝ).real (Ioo 0 x) := by
            have hIic : (μ₀ : Measure ℝ).real (Iic x) = (μ₀ : Measure ℝ).real (Iio x) := by
              rw [← Iio_union_right,
                measureReal_union (by simp) (measurableSet_singleton x), h_no_atom x, add_zero]
            have hsub : Iio x ⊆ Ioo 0 x ∪ (Ioo 0 1)ᶜ := fun y hy ↦ by
              by_cases hy0 : 0 < y
              · exact Or.inl ⟨hy0, hy⟩
              · exact Or.inr fun h01 ↦ hy0 h01.1
            calc (μ₀ : Measure ℝ).real (Iic x)
                = (μ₀ : Measure ℝ).real (Iio x) := hIic
              _ ≤ (μ₀ : Measure ℝ).real (Ioo 0 x ∪ (Ioo 0 1)ᶜ) :=
                  measureReal_mono hsub (measure_ne_top _ _)
              _ ≤ (μ₀ : Measure ℝ).real (Ioo 0 x) + (μ₀ : Measure ℝ).real (Ioo 0 1)ᶜ :=
                  measureReal_union_le _ _
              _ = (μ₀ : Measure ℝ).real (Ioo 0 x) := by rw [hcompl_01, add_zero]
          linarith
        · rw [limitCdf_of_one_le hx1]
          have hle1 : (μ₀ : Measure ℝ).real (Ioo 0 1) ≤ (μ₀ : Measure ℝ).real (Iic x) :=
            measureReal_mono (fun y hy ↦ hy.2.le.trans hx1) (measure_ne_top _ _)
          have hle2 : (μ₀ : Measure ℝ).real (Iic x) ≤ 1 :=
            probReal_univ (μ := (μ₀ : Measure ℝ)) ▸
              measureReal_mono (subset_univ _) (measure_ne_top _ _)
          rw [hIoo_01_eq] at hle1
          linarith
    rw [← cdf_limitMeasure_apply, cdf_eq_real] at h1
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h1
  rw [← h_eq_limitMeasure, hres_μ₀ z hz]

end EmpiricalZeroMeasures

/-! ### Section 9, Corollaries `\label{cor:transport-zero-distribution}`, and
`\label{cor:transport-quantiles}` -/

section ZeroAsymptoticCorollaries

/-- Empirical real-zero probability measure of a split polynomial $p \in \mathbb{R}[X]$ with
$\deg p \ge 1$. -/
noncomputable def empRealZeroProbMeasure (p : ℝ[X]) (hp : p.Splits) (hdeg : 1 ≤ p.natDegree) :
    ProbabilityMeasure ℝ :=
  ⟨empRealZeroMeasure p, isProbabilityMeasure_empRealZeroMeasure hp hdeg⟩

/-- The limiting zero distribution packaged as a `ProbabilityMeasure ℝ`. -/
noncomputable def limitProbMeasure : ProbabilityMeasure ℝ :=
  ⟨limitMeasure, inferInstance⟩

/-- **Corollary `\label{cor:transport-zero-distribution}` (part 1)**:
if $c \neq 0$ and $A_k \neq 0$ for all $k \ge 1$, then the empirical zero measures of
$(P_n^\Xi)_{n \ge 2}$ converge weakly to $\mu$ (`article4.tex`, lines 2238–2243). -/
theorem tendsto_empRealZeroMeasure_iterXi (A : ℕ → ℝ) {c : ℝ} (d : ℝ) (hc : c ≠ 0)
    (hA : ∀ k, 1 ≤ k → A k ≠ 0) :
    Tendsto
      (fun n : ℕ ↦
        empRealZeroProbMeasure (iterXi A c d (n + 2))
          (isRealHyperbolic_iterXi A c d (n + 2))
          (by rw [natDegree_iterXi d hc hA (by omega)]; omega))
      atTop (𝓝 limitProbMeasure) := by
  rw [MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_resolventTransform]
  intro z hz
  have hzΩ : z ∈ slitOmega := mem_slitOmega_of_im_pos hz
  have h2_top : Tendsto (fun n : ℕ ↦ n + 2) atTop atTop :=
    Filter.tendsto_add_atTop_nat 2
  have hld := ((tendstoLocallyUniformlyOn_logDeriv_iterXi A d hc hA).tendsto_at hzΩ).comp h2_top
  rw [limitProbMeasure, ProbabilityMeasure.coe_mk, resolventTransform_limitMeasure hz]
  refine hld.neg.congr fun n ↦ ?_
  dsimp only [empRealZeroProbMeasure, ProbabilityMeasure.coe_mk]
  have hdeg : (iterXi A c d (n + 2)).natDegree = n + 2 := natDegree_iterXi d hc hA (by omega)
  have hne : (((iterXi A c d (n + 2)).map (algebraMap ℝ ℂ)).eval z) ≠ 0 := by
    intro h0
    have hneC : (iterXi A c d (n + 2)).map (algebraMap ℝ ℂ) ≠ 0 :=
      Polynomial.map_ne_zero (iterXi_ne_zero d hc hA (by omega))
    have hw_mem : z ∈ ((iterXi A c d (n + 2)).map (algebraMap ℝ ℂ)).roots :=
      (mem_roots hneC).mpr h0
    rw [(isRealHyperbolic_iterXi A c d (n + 2)).roots_map (algebraMap ℝ ℂ),
      Multiset.mem_map] at hw_mem
    obtain ⟨r, _, hrz⟩ := hw_mem
    have him := congrArg Complex.im hrz
    simp at him
    linarith
  rw [resolventTransform_empRealZeroMeasure (isRealHyperbolic_iterXi A c d (n + 2)) hne, hdeg]
  rfl

/-- **Corollary `\label{cor:transport-zero-distribution}` (part 2)**:
if $c \neq 0$ and $B_k \neq 0$ for all $k \ge 1$, then the empirical zero measures of
$(P_n^\Lambda)_{n \ge 2}$ converge weakly to $\mu$ (`article4.tex`, lines 2238–2243). -/
theorem tendsto_empRealZeroMeasure_iterLambda (B : ℕ → ℝ) {c : ℝ} (d : ℝ) (hc : c ≠ 0)
    (hB : ∀ k, 1 ≤ k → B k ≠ 0) :
    Tendsto
      (fun n : ℕ ↦
        empRealZeroProbMeasure (iterLambda B c d (n + 2))
          (isRealHyperbolic_iterLambda B c d (n + 2))
          (by rw [natDegree_iterLambda d hc hB (by omega)]; omega))
      atTop (𝓝 limitProbMeasure) := by
  rw [MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_resolventTransform]
  intro z hz
  have hzΩ : z ∈ slitOmega := mem_slitOmega_of_im_pos hz
  have h2_top : Tendsto (fun n : ℕ ↦ n + 2) atTop atTop :=
    Filter.tendsto_add_atTop_nat 2
  have hld := ((tendstoLocallyUniformlyOn_logDeriv_iterLambda B d hc hB).tendsto_at hzΩ).comp h2_top
  rw [limitProbMeasure, ProbabilityMeasure.coe_mk, resolventTransform_limitMeasure hz]
  refine hld.neg.congr fun n ↦ ?_
  dsimp only [empRealZeroProbMeasure, ProbabilityMeasure.coe_mk]
  have hdeg : (iterLambda B c d (n + 2)).natDegree = n + 2 :=
    natDegree_iterLambda d hc hB (by omega)
  have hne : (((iterLambda B c d (n + 2)).map (algebraMap ℝ ℂ)).eval z) ≠ 0 := by
    intro h0
    have hneC : (iterLambda B c d (n + 2)).map (algebraMap ℝ ℂ) ≠ 0 :=
      Polynomial.map_ne_zero (iterLambda_ne_zero d hc hB (by omega))
    have hw_mem : z ∈ ((iterLambda B c d (n + 2)).map (algebraMap ℝ ℂ)).roots :=
      (mem_roots hneC).mpr h0
    rw [(isRealHyperbolic_iterLambda B c d (n + 2)).roots_map (algebraMap ℝ ℂ),
      Multiset.mem_map] at hw_mem
    obtain ⟨r, _, hrz⟩ := hw_mem
    have him := congrArg Complex.im hrz
    simp at him
    linarith
  rw [resolventTransform_empRealZeroMeasure (isRealHyperbolic_iterLambda B c d (n + 2)) hne, hdeg]
  rfl

theorem empRealZeroMeasure_iterXi_Ioo_zero_one (A : ℕ → ℝ) {c : ℝ} (d : ℝ) (hc : c ≠ 0)
    (hA : ∀ k, 1 ≤ k → A k ≠ 0) (hdc : d / c ∈ Ioo (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) :
    empRealZeroMeasure (iterXi A c d n) (Ioo (0 : ℝ) 1) = 1 := by
  have hprob := isProbabilityMeasure_empRealZeroMeasure (isRealHyperbolic_iterXi A c d n)
    (by rw [natDegree_iterXi d hc hA hn]; exact hn)
  have hcompl := empRealZeroMeasure_compl_Ioo_eq_zero_of_allRootsInIoo
    (allRootsInIoo_iterXi A d hc hA hdc hn)
  have hcomp_real : (empRealZeroMeasure (iterXi A c d n)).real (Ioo 0 1)ᶜ = 0 := by
    simp [measureReal_def, hcompl]
  have hreal : (empRealZeroMeasure (iterXi A c d n)).real (Ioo 0 1) = 1 := by
    have h1 := probReal_compl_eq_one_sub (μ := empRealZeroMeasure (iterXi A c d n))
      (s := Ioo (0 : ℝ) 1) measurableSet_Ioo
    rw [hcomp_real] at h1
    linarith
  exact (ENNReal.toReal_eq_one_iff _).mp hreal

theorem empRealZeroMeasure_iterLambda_Ioo_zero_one (B : ℕ → ℝ) {c : ℝ} (d : ℝ) (hc : c ≠ 0)
    (hB : ∀ k, 1 ≤ k → B k ≠ 0) (hdc : d / c ∈ Ioo (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) :
    empRealZeroMeasure (iterLambda B c d n) (Ioo (0 : ℝ) 1) = 1 := by
  have hprob := isProbabilityMeasure_empRealZeroMeasure (isRealHyperbolic_iterLambda B c d n)
    (by rw [natDegree_iterLambda d hc hB hn]; exact hn)
  have hcompl := empRealZeroMeasure_compl_Ioo_eq_zero_of_allRootsInIoo
    (allRootsInIoo_iterLambda B d hc hB hdc hn)
  have hcomp_real : (empRealZeroMeasure (iterLambda B c d n)).real (Ioo 0 1)ᶜ = 0 := by
    simp [measureReal_def, hcompl]
  have hreal : (empRealZeroMeasure (iterLambda B c d n)).real (Ioo 0 1) = 1 := by
    have h1 := probReal_compl_eq_one_sub (μ := empRealZeroMeasure (iterLambda B c d n))
      (s := Ioo (0 : ℝ) 1) measurableSet_Ioo
    rw [hcomp_real] at h1
    linarith
  exact (ENNReal.toReal_eq_one_iff _).mp hreal

/-- **Corollary `\label{cor:transport-density-cdf}` (pointwise empirical CDF convergence, part 1)**:
for every $x \in \mathbb{R}$, the empirical distribution functions of the real zeros of
$P_n^\Xi$ converge to $F(x)$ (`article4.tex`, lines 2279–2282). -/
theorem tendsto_cdf_empRealZeroMeasure_iterXi (A : ℕ → ℝ) {c : ℝ} (d : ℝ) (hc : c ≠ 0)
    (hA : ∀ k, 1 ≤ k → A k ≠ 0) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ ProbabilityTheory.cdf (empRealZeroMeasure (iterXi A c d n)) x)
      atTop (𝓝 (limitCdf x)) := by
  rw [← tendsto_add_atTop_iff_nat 2, ← cdf_limitMeasure_apply]
  exact MeasureTheory.ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt
    (tendsto_empRealZeroMeasure_iterXi A d hc hA) continuous_cdf_limitMeasure.continuousAt

/-- **Corollary `\label{cor:transport-density-cdf}` (pointwise empirical CDF convergence, part 2)**:
for every $x \in \mathbb{R}$, the empirical distribution functions of the real zeros of
$P_n^\Lambda$ converge to $F(x)$ (`article4.tex`, lines 2279–2282). -/
theorem tendsto_cdf_empRealZeroMeasure_iterLambda (B : ℕ → ℝ) {c : ℝ} (d : ℝ) (hc : c ≠ 0)
    (hB : ∀ k, 1 ≤ k → B k ≠ 0) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ ProbabilityTheory.cdf (empRealZeroMeasure (iterLambda B c d n)) x)
      atTop (𝓝 (limitCdf x)) := by
  rw [← tendsto_add_atTop_iff_nat 2, ← cdf_limitMeasure_apply]
  exact MeasureTheory.ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt
    (tendsto_empRealZeroMeasure_iterLambda B d hc hB) continuous_cdf_limitMeasure.continuousAt

/-- The $k$-th ordered real zero $x_{k,n}$ ($1 \le k \le n$) of a real-rooted polynomial $p$,
indexed in ascending order (`article4.tex`, line 2294). -/
noncomputable def orderedZero (p : ℝ[X]) (k : ℕ) : ℝ :=
  p.sortedRootsDesc.reverse.getD (k - 1) 0

private lemma getD_orderedZero {p : ℝ[X]} (hp : p.Splits) {n k : ℕ}
    (hdeg : p.natDegree = (n : ℕ)) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    orderedZero p k =
      p.sortedRootsDesc.reverse[k - 1]'(by
        simp [length_sortedRootsDesc_of_splits hp, hdeg]; omega) := by
  have hk_lt : k - 1 < p.sortedRootsDesc.reverse.length := by
    simp [length_sortedRootsDesc_of_splits hp, hdeg]; omega
  simp [orderedZero, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt]

private lemma sortedRootsDesc_pairwise_ge (p : ℝ[X]) :
    p.sortedRootsDesc.Pairwise (· ≥ ·) := by
  rw [sortedRootsDesc_def]
  refine Quotient.inductionOn p.roots fun l ↦ ?_
  change ((l : Multiset ℝ).sort (· ≥ ·)).Pairwise (· ≥ ·)
  rw [Multiset.coe_sort]
  exact (List.pairwise_mergeSort
    (fun a b c hab hbc ↦ decide_eq_true ((decide_eq_true_iff.mp hbc).trans
      (decide_eq_true_iff.mp hab)))
    (fun a b ↦ Bool.or_eq_true_iff.mpr (Or.imp decide_eq_true decide_eq_true (le_total b a)))
    l).imp fun h ↦ decide_eq_true_iff.mp h

private lemma sortedRootsDesc_reverse_pairwise_lt {p : ℝ[X]} (hnd : p.roots.Nodup) :
    p.sortedRootsDesc.reverse.Pairwise (· < ·) := by
  have hle : p.sortedRootsDesc.reverse.Pairwise (· ≤ ·) :=
    List.pairwise_reverse.mpr (sortedRootsDesc_pairwise_ge p)
  have hnd_rev : p.sortedRootsDesc.reverse.Nodup :=
    List.nodup_reverse.mpr (Multiset.coe_nodup.mp ((coe_sortedRootsDesc p).symm ▸ hnd))
  exact (hle.and hnd_rev).imp fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 h2

theorem strictMonoOn_orderedZero {p : ℝ[X]} (hp : p.Splits) {n : ℕ}
    (hdeg : p.natDegree = (n : ℕ)) (hnd : p.roots.Nodup) :
    StrictMonoOn (orderedZero p) (Icc 1 n) := by
  intro j hj k hk hjk
  have hj1 : 1 ≤ j := hj.1
  have hk1 : 1 ≤ k := hk.1
  have hp_lt := sortedRootsDesc_reverse_pairwise_lt hnd
  rw [getD_orderedZero hp hdeg hj1 hj.2, getD_orderedZero hp hdeg hk1 hk.2]
  exact hp_lt.rel_get_of_lt (by omega : j - 1 < k - 1)

theorem orderedZero_mem_Ioo_of_allRootsInIoo {p : ℝ[X]} (hp : AllRootsInIoo p 0 1) {n : ℕ}
    (hdeg : p.natDegree = (n : ℕ)) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    orderedZero p k ∈ Ioo (0 : ℝ) 1 := by
  rw [getD_orderedZero hp.splits hdeg hk1 hkn]
  have hmem : p.sortedRootsDesc.reverse[k - 1]'(by
      simp [length_sortedRootsDesc_of_splits hp.splits, hdeg]; omega) ∈ p.roots := by
    rw [← coe_sortedRootsDesc p, ← Multiset.coe_eq_coe.mpr (List.reverse_perm _),
      Multiset.mem_coe]
    exact List.getElem_mem _
  exact hp.mem_Ioo hmem

theorem cdf_empRealZeroMeasure_orderedZero {p : ℝ[X]} (hp : p.Splits) {n : ℕ}
    (hdeg : p.natDegree = (n : ℕ)) (hnd : p.roots.Nodup) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ProbabilityTheory.cdf (empRealZeroMeasure p) (orderedZero p k) = (k : ℝ) / (n : ℝ) := by
  have := isProbabilityMeasure_empRealZeroMeasure hp (by rw [hdeg]; omega)
  set L : List ℝ := p.sortedRootsDesc.reverse
  have hL_len : L.length = n := by simp [L, length_sortedRootsDesc_of_splits hp, hdeg]
  have hL_perm : (L : Multiset ℝ) = p.roots := by
    rw [Multiset.coe_eq_coe.mpr (List.reverse_perm _), coe_sortedRootsDesc]
  have hp_lt : L.Pairwise (· < ·) := sortedRootsDesc_reverse_pairwise_lt hnd
  have hk_lt : k - 1 < L.length := by omega
  set c₀ : ℝ := L[k - 1]
  have hzero_eq : orderedZero p k = c₀ := getD_orderedZero hp hdeg hk1 hkn
  rw [hzero_eq, cdf_eq_real, empRealZeroMeasure_def, measureReal_def, smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, hdeg, ← hL_perm]
  have hsum_real : ∀ s : List ℝ,
      (((s : Multiset ℝ).map Measure.dirac).sum (Iic c₀)).toReal =
        ((s.filter fun r ↦ decide (r ≤ c₀)).length : ℝ) := by
    intro s
    induction s with
    | nil => simp
    | cons a s ih =>
      have := isFiniteMeasure_sum_map_dirac (s : Multiset ℝ)
      rw [← Multiset.cons_coe, Multiset.map_cons, Multiset.sum_cons, add_apply,
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ih, List.filter_cons]
      by_cases ha : a ≤ c₀
      · simp [ha, indicator_of_mem, add_comm]
      · simp [ha, indicator_of_notMem]
  rw [hsum_real L]
  have hnd_L : L.Nodup := hp_lt.nodup
  have hnd_filt : (L.filter fun r ↦ decide (r ≤ c₀)).Nodup := hnd_L.filter _
  have htoFinset : (L.filter fun r ↦ decide (r ≤ c₀)).toFinset =
      (Finset.range k).image (fun m ↦ L.getD m 0) := by
    ext r
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨hr_mem, hr_le⟩
      obtain ⟨m, hm_lt, rfl⟩ := List.mem_iff_getElem.mp hr_mem
      have hm_le : m ≤ k - 1 := by
        by_contra hgt
        exact not_lt_of_ge hr_le (hp_lt.rel_get_of_lt (by omega : k - 1 < m))
      exact ⟨m, by omega, by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_lt]⟩
    · rintro ⟨m, hm_lt, rfl⟩
      have hm_len : m < L.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_len]
      simp only [Option.getD_some]
      refine ⟨List.getElem_mem hm_len, ?_⟩
      rcases eq_or_lt_of_le (by omega : m ≤ k - 1) with heq | hlt
      · simp [c₀, heq]
      · exact (hp_lt.rel_get_of_lt hlt).le
  have hinj : Set.InjOn (fun m ↦ L.getD m 0) (Finset.range k) := by
    intro m₁ hm₁ m₂ hm₂ heq
    dsimp only at heq
    simp only [Finset.coe_range, mem_Iio] at hm₁ hm₂
    have hm₁_len : m₁ < L.length := by omega
    have hm₂_len : m₂ < L.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm₁_len,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm₂_len] at heq
    simp only [Option.getD_some] at heq
    have hfin : (⟨m₁, hm₁_len⟩ : Fin L.length) = ⟨m₂, hm₂_len⟩ :=
      List.nodup_iff_injective_getElem.mp hnd_L heq
    exact congrArg Fin.val hfin
  have hfilter_card : (L.filter fun r ↦ decide (r ≤ c₀)).length = k := by
    rw [← List.toFinset_card_of_nodup hnd_filt, htoFinset, Finset.card_image_of_injOn hinj,
      Finset.card_range]
  rw [hfilter_card]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn_ne]

private lemma tendsto_orderedZero_of_tendsto_cdf (P : ℕ → ℝ[X])
    (hP : ∀ᶠ n in atTop, (P n).Splits ∧ (P n).natDegree = n ∧ (P n).roots.Nodup)
    (hcdf : ∀ x : ℝ, Tendsto (fun n : ℕ ↦ ProbabilityTheory.cdf (empRealZeroMeasure (P n)) x)
      atTop (𝓝 (limitCdf x)))
    (k : ℕ → ℕ) (hk : ∀ᶠ n in atTop, 1 ≤ k n ∧ k n ≤ n) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hkt : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 t)) :
    Tendsto (fun n : ℕ ↦ orderedZero (P n) (k n)) atTop (𝓝 (limitQuantile t)) := by
  rw [tendsto_order]
  set q := limitQuantile t
  have hq_mem : q ∈ Ioo (0 : ℝ) 1 := limitQuantile_mem_Ioo ht
  have hq_cdf : limitCdf q = t := limitCdf_limitQuantile ht
  have h_lower : ∀ u : ℝ, u ∈ Ioo (0 : ℝ) q → ∀ᶠ n in atTop, u < orderedZero (P n) (k n) := by
    intro u hu
    have hu_lt1 : u < 1 := hu.2.trans hq_mem.2
    have hfu_lt : limitCdf u < t := hq_cdf ▸ strictMonoOn_limitCdf_Ioo ⟨hu.1, hu_lt1⟩ hq_mem hu.2
    obtain ⟨m, hum, hmt⟩ := exists_between hfu_lt
    filter_upwards [hP, hk, (tendsto_order.1 (hcdf u)).2 m hum,
      (tendsto_order.1 hkt).1 m hmt] with n hPn hkn hcdf_u hkt_m
    have hcdf_k := cdf_empRealZeroMeasure_orderedZero hPn.1 hPn.2.1 hPn.2.2 hkn.1 hkn.2
    by_contra hle
    have hmono := monotone_cdf (empRealZeroMeasure (P n)) (not_lt.mp hle)
    rw [hcdf_k] at hmono
    linarith
  have h_upper : ∀ v : ℝ, v ∈ Ioo q 1 → ∀ᶠ n in atTop, orderedZero (P n) (k n) < v := by
    intro v hv
    have hv_pos : 0 < v := hq_mem.1.trans hv.1
    have hfv_gt : t < limitCdf v :=
      hq_cdf ▸ strictMonoOn_limitCdf_Ioo hq_mem ⟨hv_pos, hv.2⟩ hv.1
    obtain ⟨m, htm, hmv⟩ := exists_between hfv_gt
    filter_upwards [hP, hk, (tendsto_order.1 (hcdf v)).1 m hmv,
      (tendsto_order.1 hkt).2 m htm] with n hPn hkn hcdf_v hkt_m
    have hcdf_k := cdf_empRealZeroMeasure_orderedZero hPn.1 hPn.2.1 hPn.2.2 hkn.1 hkn.2
    by_contra hle
    have hmono := monotone_cdf (empRealZeroMeasure (P n)) (not_lt.mp hle)
    rw [hcdf_k] at hmono
    linarith
  refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · by_cases hu0 : 0 < u
    · exact h_lower u ⟨hu0, hu⟩
    · obtain ⟨u', hu'0, hu'q⟩ := exists_between hq_mem.1
      filter_upwards [h_lower u' ⟨hu'0, hu'q⟩] with n hn
      linarith [not_lt.mp hu0]
  · by_cases hv1 : v < 1
    · exact h_upper v ⟨hv, hv1⟩
    · obtain ⟨v', hqv', hv'1⟩ := exists_between hq_mem.2
      filter_upwards [h_upper v' ⟨hqv', hv'1⟩] with n hn
      linarith [not_lt.mp hv1]

private lemma nodup_roots_iterXi (A : ℕ → ℝ) {c : ℝ} (d : ℝ) (hc : c ≠ 0)
    (hA : ∀ k, 1 ≤ k → A k ≠ 0) (hdc : (3 / 7 : ℝ) < d / c ∧ d / c < 1)
    {n : ℕ} (hn : 1 ≤ n) : (iterXi A c d n).roots.Nodup := by
  obtain ⟨m, lam, _, hlam_mono, _, hlam_roots, _, _⟩ :=
    strictlyInterlaces_iterXi_succ A d hc hA hdc hn
  rw [hlam_roots]
  exact Multiset.coe_nodup.mpr (List.nodup_ofFn.mpr hlam_mono.injective)

private lemma nodup_roots_iterLambda (B : ℕ → ℝ) {c : ℝ} (d : ℝ) (hc : c ≠ 0)
    (hB : ∀ k, 1 ≤ k → B k ≠ 0) (hdc : (1 / 3 : ℝ) < d / c ∧ d / c < 1)
    {n : ℕ} (hn : 1 ≤ n) : (iterLambda B c d n).roots.Nodup := by
  obtain ⟨m, lam, _, hlam_mono, _, hlam_roots, _, _⟩ :=
    strictlyInterlaces_iterLambda_succ B d hc hB hdc hn
  rw [hlam_roots]
  exact Multiset.coe_nodup.mpr (List.nodup_ofFn.mpr hlam_mono.injective)

/-- **Corollary `\label{cor:transport-quantiles}` (ordered zero limit for $P_n^\Xi$)**:
if $c \neq 0$, $A_m \neq 0$ for all $m \ge 1$, $3/7 < d/c < 1$, and $k_n / n \to t \in (0, 1)$,
then $x_{k_n, n}^\Xi \to F^{-1}(t)$ (`article4.tex`, lines 2308–2323). -/
theorem tendsto_orderedZero_iterXi (A : ℕ → ℝ) {c : ℝ} (d : ℝ) (hc : c ≠ 0)
    (hA : ∀ m, 1 ≤ m → A m ≠ 0) (hdc : (3 / 7 : ℝ) < d / c ∧ d / c < 1)
    (k : ℕ → ℕ) (hk : ∀ᶠ n in atTop, 1 ≤ k n ∧ k n ≤ n) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hkt : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 t)) :
    Tendsto (fun n : ℕ ↦ orderedZero (iterXi A c d n) (k n)) atTop (𝓝 (limitQuantile t)) :=
  tendsto_orderedZero_of_tendsto_cdf (iterXi A c d)
    (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact ⟨isRealHyperbolic_iterXi A c d n, natDegree_iterXi d hc hA hn,
        nodup_roots_iterXi A d hc hA hdc hn⟩)
    (tendsto_cdf_empRealZeroMeasure_iterXi A d hc hA) k hk ht hkt

/-- **Corollary `\label{cor:transport-quantiles}` (ordered zero limit for $P_n^\Lambda$)**:
if $c \neq 0$, $B_m \neq 0$ for all $m \ge 1$, $1/3 < d/c < 1$, and $k_n / n \to t \in (0, 1)$,
then $x_{k_n, n}^\Lambda \to F^{-1}(t)$ (`article4.tex`, lines 2308–2323). -/
theorem tendsto_orderedZero_iterLambda (B : ℕ → ℝ) {c : ℝ} (d : ℝ) (hc : c ≠ 0)
    (hB : ∀ m, 1 ≤ m → B m ≠ 0) (hdc : (1 / 3 : ℝ) < d / c ∧ d / c < 1)
    (k : ℕ → ℕ) (hk : ∀ᶠ n in atTop, 1 ≤ k n ∧ k n ≤ n) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hkt : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 t)) :
    Tendsto (fun n : ℕ ↦ orderedZero (iterLambda B c d n) (k n)) atTop (𝓝 (limitQuantile t)) :=
  tendsto_orderedZero_of_tendsto_cdf (iterLambda B c d)
    (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact ⟨isRealHyperbolic_iterLambda B c d n, natDegree_iterLambda d hc hB hn,
        nodup_roots_iterLambda B d hc hB hdc hn⟩)
    (tendsto_cdf_empRealZeroMeasure_iterLambda B d hc hB) k hk ht hkt

/-- **Corollary `\label{cor:transport-quantiles}`
(CDF quantile law $F(x_{k_n,n}^\Xi) - k_n/n \to 0$)** (`article4.tex`, line 2301). -/
theorem tendsto_limitCdf_orderedZero_sub_ratio_iterXi (A : ℕ → ℝ) {c : ℝ} (d : ℝ) (hc : c ≠ 0)
    (hA : ∀ m, 1 ≤ m → A m ≠ 0) (hdc : (3 / 7 : ℝ) < d / c ∧ d / c < 1)
    (k : ℕ → ℕ) (hk : ∀ᶠ n in atTop, 1 ≤ k n ∧ k n ≤ n) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hkt : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 t)) :
    Tendsto (fun n : ℕ ↦ limitCdf (orderedZero (iterXi A c d n) (k n)) - (k n : ℝ) / (n : ℝ))
      atTop (𝓝 0) := by
  have h1 := (continuous_limitCdf.tendsto (limitQuantile t)).comp
    (tendsto_orderedZero_iterXi A d hc hA hdc k hk ht hkt)
  rw [limitCdf_limitQuantile ht] at h1
  simpa using h1.sub hkt

/-- **Corollary `\label{cor:transport-quantiles}`
(CDF quantile law $F(x_{k_n,n}^\Lambda) - k_n/n \to 0$)** (`article4.tex`, line 2303). -/
theorem tendsto_limitCdf_orderedZero_sub_ratio_iterLambda (B : ℕ → ℝ) {c : ℝ} (d : ℝ) (hc : c ≠ 0)
    (hB : ∀ m, 1 ≤ m → B m ≠ 0) (hdc : (1 / 3 : ℝ) < d / c ∧ d / c < 1)
    (k : ℕ → ℕ) (hk : ∀ᶠ n in atTop, 1 ≤ k n ∧ k n ≤ n) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hkt : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 t)) :
    Tendsto (fun n : ℕ ↦ limitCdf (orderedZero (iterLambda B c d n) (k n)) - (k n : ℝ) / (n : ℝ))
      atTop (𝓝 0) := by
  have h1 := (continuous_limitCdf.tendsto (limitQuantile t)).comp
    (tendsto_orderedZero_iterLambda B d hc hB hdc k hk ht hkt)
  rw [limitCdf_limitQuantile ht] at h1
  simpa using h1.sub hkt

/-- **Corollary `\label{cor:transport-quantiles}`
(explicit $\tanh^2(\frac{\pi}{2}\tan(\frac{\pi k}{2n}))$ law for $P_n^\Xi$)**
(`article4.tex`, lines 2308–2317). -/
theorem tendsto_orderedZero_sub_limitQuantile_iterXi (A : ℕ → ℝ) {c : ℝ} (d : ℝ) (hc : c ≠ 0)
    (hA : ∀ m, 1 ≤ m → A m ≠ 0) (hdc : (3 / 7 : ℝ) < d / c ∧ d / c < 1)
    (k : ℕ → ℕ) (hk : ∀ᶠ n in atTop, 1 ≤ k n ∧ k n ≤ n) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hkt : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 t)) :
    Tendsto
      (fun n : ℕ ↦
        orderedZero (iterXi A c d n) (k n) -
          Real.tanh (π / 2 * Real.tan (π * ((k n : ℝ) / (n : ℝ)) / 2)) ^ 2)
      atTop (𝓝 0) := by
  have h1 := tendsto_orderedZero_iterXi A d hc hA hdc k hk ht hkt
  have h2' : Tendsto (fun n : ℕ ↦ limitQuantile ((k n : ℝ) / (n : ℝ)))
      atTop (𝓝 (limitQuantile t)) :=
    (continuousOn_limitQuantile_Ioo t ht).continuousAt (isOpen_Ioo.mem_nhds ht) |>.tendsto.comp hkt
  simpa only [limitQuantile_def, sub_self] using h1.sub h2'

/-- **Corollary `\label{cor:transport-quantiles}`
(explicit $\tanh^2(\frac{\pi}{2}\tan(\frac{\pi k}{2n}))$ law for $P_n^\Lambda$)**
(`article4.tex`, lines 2310–2322). -/
theorem tendsto_orderedZero_sub_limitQuantile_iterLambda (B : ℕ → ℝ) {c : ℝ} (d : ℝ) (hc : c ≠ 0)
    (hB : ∀ m, 1 ≤ m → B m ≠ 0) (hdc : (1 / 3 : ℝ) < d / c ∧ d / c < 1)
    (k : ℕ → ℕ) (hk : ∀ᶠ n in atTop, 1 ≤ k n ∧ k n ≤ n) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hkt : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 t)) :
    Tendsto
      (fun n : ℕ ↦
        orderedZero (iterLambda B c d n) (k n) -
          Real.tanh (π / 2 * Real.tan (π * ((k n : ℝ) / (n : ℝ)) / 2)) ^ 2)
      atTop (𝓝 0) := by
  have h1 := tendsto_orderedZero_iterLambda B d hc hB hdc k hk ht hkt
  have h2' : Tendsto (fun n : ℕ ↦ limitQuantile ((k n : ℝ) / (n : ℝ)))
      atTop (𝓝 (limitQuantile t)) :=
    (continuousOn_limitQuantile_Ioo t ht).continuousAt (isOpen_Ioo.mem_nhds ht) |>.tendsto.comp hkt
  simpa only [limitQuantile_def, sub_self] using h1.sub h2'

end ZeroAsymptoticCorollaries

end Papers.arxiv_2604_13117
