module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravindran Kannan, Kijun Shin, David
   Woodruff, "SVD Provably Denoises Nearest Neighbor Data", arXiv:2604.03831,
   https://arxiv.org/abs/2604.03831. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Projection
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Chi-Squared (Laurent--Massart) and Gaussian Mills' Ratio Tail Bounds

Self-contained proofs under standard Lean axioms of the scalar probability tail inequalities used
in Section 2 of *SVD Provably Denoises Nearest Neighbor Data* (`arXiv:2604.03831`):

* **Laurent--Massart (2000) Lemma 1** (`laurent_massart_upper`, `laurent_massart_lower`,
  `laurent_massart_two_sided`): for `Z ~ χ²_k` and `x ≥ 0`,
  `Pr[Z - k ≥ 2 √(k x) + 2 x] ≤ exp(-x)`, `Pr[k - Z ≥ 2 √(k x)] ≤ exp(-x)` (`k > 0`), and
  `Pr[|Z - k| > 2 √(k x) + 2 x] ≤ 2 exp(-x)` (`k ≥ 0`).
* **Gaussian Mills' ratio** (`erfc_le_mills`, `gaussianReal_abs_gt_le_mills`): for `a > 0`,
  `(gaussianReal 0 1).real {x | a < |x|} ≤ √(2 / π) / a * exp(-a² / 2)`, with the concrete
  Lemma 2.7 specialization `mills_three_div_sqrt_two_le` showing that for all `n ≥ 4`,
  `(gaussianReal 0 1).real {x | (3 / √2) * √(log n) < |x|} ≤ 1 / (4 * n²)`.
* **Fixed-subspace Gaussian projection tails** (`stdGaussian_proj_norm_sq_tail`,
  `stdGaussian_inner_proj_tail`): for `g ~ N(0, I_d)` and any fixed subspace `U ⊆ ℝ^d` of
  dimension `k`, exact chi-squared tail for `‖P_U g‖²` and exact 1D Gaussian tail for
  `|⟪w, P_U g⟫|`.
-/

public section

namespace Papers.arxiv_2604_03831

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

/-! ### Section 1: Laurent--Massart Chi-Squared Tail Bounds -/

private theorem log_one_sub_add_add_nonneg {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    0 ≤ Real.log (1 - y) + y + y ^ 2 / (2 * (1 - y)) := by
  let f : ℝ → ℝ := fun u ↦ Real.log (1 - u) + u + u ^ 2 / (2 * (1 - u))
  have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) y,
      HasDerivAt f (u ^ 2 / (2 * (1 - u) ^ 2)) u := by
    intro u hu
    have h1u : 0 < 1 - u := by linarith [hu.2]
    have h1u_ne : 1 - u ≠ 0 := h1u.ne'
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-1 / (1 - u)) u := by
      have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
      simpa using hsub.log h1u_ne
    have h2 : HasDerivAt (fun t : ℝ ↦ t) 1 u := hasDerivAt_id u
    have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / (2 * (1 - t)))
        ((2 * u * (2 * (1 - u)) - u ^ 2 * (-2)) / (2 * (1 - u)) ^ 2) u := by
      have hnum : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u := by
        simpa using hasDerivAt_pow 2 u
      have hden : HasDerivAt (fun t : ℝ ↦ 2 * (1 - t)) (-2) u := by
        have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) u := by
          simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
        simpa using hsub.const_mul 2
      exact hnum.div hden (by positivity)
    exact ((h1.add h2).add h3).congr_deriv (by field_simp [h1u_ne]; ring)
  have hmono : MonotoneOn f (Set.Icc 0 y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 y) ?_ ?_ ?_
    · exact fun u hu ↦ (hderiv u hu).continuousAt.continuousWithinAt
    · exact fun u hu ↦ (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [(hderiv u (interior_subset hu)).deriv]
      positivity
  have h0 : f 0 = 0 := by simp [f]
  have hle := hmono ⟨le_rfl, hy0⟩ ⟨hy0, le_rfl⟩ hy0
  simpa only [f, h0] using hle

private theorem log_one_add_sub_add_nonneg {y : ℝ} (hy0 : 0 ≤ y) :
    0 ≤ Real.log (1 + y) - y + y ^ 2 / 2 := by
  let f : ℝ → ℝ := fun u ↦ Real.log (1 + u) - u + u ^ 2 / 2
  have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) y, HasDerivAt f (u ^ 2 / (1 + u)) u := by
    intro u hu
    have h1u : 0 < 1 + u := by linarith [hu.1]
    have h1u_ne : 1 + u ≠ 0 := h1u.ne'
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + u)) u := by
      have hadd : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 u := by
        simpa using (hasDerivAt_id u).const_add (1 : ℝ)
      simpa using hadd.log h1u_ne
    have h2 : HasDerivAt (fun t : ℝ ↦ t) 1 u := hasDerivAt_id u
    have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) u u := by
      have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
      simpa using hp.div_const 2
    exact ((h1.sub h2).add h3).congr_deriv (by field_simp [h1u_ne]; ring)
  have hmono : MonotoneOn f (Set.Icc 0 y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 y) ?_ ?_ ?_
    · exact fun u hu ↦ (hderiv u hu).continuousAt.continuousWithinAt
    · exact fun u hu ↦ (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [(hderiv u (interior_subset hu)).deriv]
      have h1u : 0 < 1 + u := by linarith [(interior_subset hu).1]
      positivity
  have h0 : f 0 = 0 := by simp [f]
  have hle := hmono ⟨le_rfl, hy0⟩ ⟨hy0, le_rfl⟩ hy0
  simpa only [f, h0] using hle

/-- **Laurent--Massart (2000) Lemma 1 (upper tail)**: for `Z ~ χ²_k` (`k ≥ 0`) and `x ≥ 0`,
`Pr[k + 2 √(k x) + 2 x ≤ Z] ≤ exp(-x)`. -/
theorem laurent_massart_upper {k x : ℝ} (hk : 0 ≤ k) (hx : 0 ≤ x) :
    (TauCeti.Probability.chiSquaredMeasure k).real {z : ℝ | k + 2 * √(k * x) + 2 * x ≤ z} ≤
      Real.exp (-x) := by
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure k) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk
  by_cases hx0 : x = 0
  · subst hx0
    rw [neg_zero, Real.exp_zero]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  by_cases hk0 : k = 0
  · subst hk0
    rw [TauCeti.Probability.chiSquaredMeasure_zero]
    have hnotmem : (0 : ℝ) ∉ {z : ℝ | 0 + 2 * √(0 * x) + 2 * x ≤ z} := by
      simp only [Set.mem_ofPred_eq, zero_mul, Real.sqrt_zero, mul_zero, zero_add, not_le]
      linarith
    have hmeas : Measure.dirac (0 : ℝ) {z : ℝ | 0 + 2 * √(0 * x) + 2 * x ≤ z} = 0 := by
      have hmset : MeasurableSet {z : ℝ | 0 + 2 * √(0 * x) + 2 * x ≤ z} :=
        measurableSet_le measurable_const measurable_id
      rw [Measure.dirac_apply' _ hmset, Set.indicator_of_notMem hnotmem]
    rw [Measure.real, hmeas, ENNReal.toReal_zero]
    exact (Real.exp_pos _).le
  have hk_pos : 0 < k := lt_of_le_of_ne hk (Ne.symm hk0)
  set t : ℝ := √x / (√k + 2 * √x)
  have hdenom_pos : 0 < √k + 2 * √x := by positivity
  have ht_pos : 0 < t := by positivity
  have h1m2t : 1 - 2 * t = √k / (√k + 2 * √x) := by
    dsimp only [t]
    field_simp [hdenom_pos.ne']
    ring
  have h1m2t_pos : 0 < 1 - 2 * t := by rw [h1m2t]; positivity
  have ht_lt : t < 2⁻¹ := by linarith
  have hmgf := TauCeti.Probability.mgf_id_chiSquaredMeasure hk ht_lt
  have hint : Integrable (fun z : ℝ ↦ Real.exp (t * z))
      (TauCeti.Probability.chiSquaredMeasure k) := by
    have hmem : t ∈ integrableExpSet id (TauCeti.Probability.chiSquaredMeasure k) := by
      rw [TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure hk_pos]
      simp only [Set.mem_Iio]
      linarith
    simpa [integrableExpSet] using hmem
  set a : ℝ := k + 2 * √(k * x) + 2 * x
  have hmarkov : (TauCeti.Probability.chiSquaredMeasure k).real {z : ℝ | a ≤ z} ≤
      Real.exp (-(t * a)) * mgf id (TauCeti.Probability.chiSquaredMeasure k) t := by
    have h1 := mul_meas_ge_le_integral_of_nonneg (μ := TauCeti.Probability.chiSquaredMeasure k)
      (f := fun z : ℝ ↦ Real.exp (t * z)) (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hint
      (Real.exp (t * a))
    have hsub : {z : ℝ | a ≤ z} ⊆ {z : ℝ | Real.exp (t * a) ≤ Real.exp (t * z)} := fun z hz ↦
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz ht_pos.le)
    have hmeas_le : (TauCeti.Probability.chiSquaredMeasure k).real {z : ℝ | a ≤ z} ≤
        (TauCeti.Probability.chiSquaredMeasure k).real
          {z : ℝ | Real.exp (t * a) ≤ Real.exp (t * z)} :=
      measureReal_mono hsub
    have h2 : Real.exp (t * a) *
        (TauCeti.Probability.chiSquaredMeasure k).real {z : ℝ | a ≤ z} ≤
        mgf id (TauCeti.Probability.chiSquaredMeasure k) t :=
      (mul_le_mul_of_nonneg_left hmeas_le (Real.exp_pos _).le).trans (by
        simpa [mgf, id_eq] using h1)
    rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀' (Real.exp_pos _)]
    exact h2
  refine hmarkov.trans ?_
  rw [hmgf, Real.rpow_def_of_pos h1m2t_pos, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hlog := log_one_sub_add_add_nonneg (y := 2 * t) (by linarith) (by linarith)
  have hlog_bound : Real.log (1 - 2 * t) * -(k / 2) ≤ k * t + k * t ^ 2 / (1 - 2 * t) := by
    have h1 : -(Real.log (1 - 2 * t)) ≤ 2 * t + (2 * t) ^ 2 / (2 * (1 - 2 * t)) := by linarith
    have h2 : (k / 2) * -(Real.log (1 - 2 * t)) ≤
        (k / 2) * (2 * t + (2 * t) ^ 2 / (2 * (1 - 2 * t))) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (k / 2) * (2 * t + (2 * t) ^ 2 / (2 * (1 - 2 * t))) =
        k * t + k * t ^ 2 / (1 - 2 * t) := by
      field_simp [h1m2t_pos.ne']
    linarith
  have halg : -(t * a) + (k * t + k * t ^ 2 / (1 - 2 * t)) = -x := by
    dsimp only [a]
    rw [h1m2t, Real.sqrt_mul hk]
    dsimp only [t]
    have hsk_pos : 0 < √k := Real.sqrt_pos.mpr hk_pos
    have hsx_sq : √x ^ 2 = x := Real.sq_sqrt hx
    have hsk_sq : √k ^ 2 = k := Real.sq_sqrt hk
    field_simp [hdenom_pos.ne', hsk_pos.ne']
    nlinarith [hsx_sq, hsk_sq]
  linarith

/-- **Laurent--Massart (2000) Lemma 1 (lower tail)**: for `Z ~ χ²_k` (`k > 0`) and `x ≥ 0`,
`Pr[Z ≤ k - 2 √(k x)] ≤ exp(-x)`. -/
theorem laurent_massart_lower {k x : ℝ} (hk : 0 < k) (hx : 0 ≤ x) :
    (TauCeti.Probability.chiSquaredMeasure k).real {z : ℝ | z ≤ k - 2 * √(k * x)} ≤
      Real.exp (-x) := by
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure k) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk.le
  by_cases hx0 : x = 0
  · subst hx0
    rw [neg_zero, Real.exp_zero]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  set t : ℝ := √(x / k)
  have ht_pos : 0 < t := by positivity
  have hneg_lt : -t < 2⁻¹ := by linarith
  have hmgf := TauCeti.Probability.mgf_id_chiSquaredMeasure hk.le hneg_lt
  have hint : Integrable (fun z : ℝ ↦ Real.exp (-t * z))
      (TauCeti.Probability.chiSquaredMeasure k) := by
    have hmem : -t ∈ integrableExpSet id (TauCeti.Probability.chiSquaredMeasure k) := by
      rw [TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure hk]
      simp only [Set.mem_Iio]
      linarith
    simpa [integrableExpSet] using hmem
  set a : ℝ := k - 2 * √(k * x)
  have hmarkov : (TauCeti.Probability.chiSquaredMeasure k).real {z : ℝ | z ≤ a} ≤
      Real.exp (t * a) * mgf id (TauCeti.Probability.chiSquaredMeasure k) (-t) := by
    have h1 := mul_meas_ge_le_integral_of_nonneg (μ := TauCeti.Probability.chiSquaredMeasure k)
      (f := fun z : ℝ ↦ Real.exp (-t * z)) (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hint
      (Real.exp (-t * a))
    have hsub : {z : ℝ | z ≤ a} ⊆ {z : ℝ | Real.exp (-t * a) ≤ Real.exp (-t * z)} := fun z hz ↦ by
      change z ≤ a at hz
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hmeas_le : (TauCeti.Probability.chiSquaredMeasure k).real {z : ℝ | z ≤ a} ≤
        (TauCeti.Probability.chiSquaredMeasure k).real
          {z : ℝ | Real.exp (-t * a) ≤ Real.exp (-t * z)} :=
      measureReal_mono hsub
    have h2 : Real.exp (-t * a) *
        (TauCeti.Probability.chiSquaredMeasure k).real {z : ℝ | z ≤ a} ≤
        mgf id (TauCeti.Probability.chiSquaredMeasure k) (-t) :=
      (mul_le_mul_of_nonneg_left hmeas_le (Real.exp_pos _).le).trans (by
        simpa [mgf, id_eq] using h1)
    have hexp_inv : Real.exp (t * a) = (Real.exp (-t * a))⁻¹ := by
      rw [← Real.exp_neg]; ring_nf
    rw [hexp_inv, inv_mul_eq_div, le_div_iff₀' (Real.exp_pos _)]
    exact h2
  refine hmarkov.trans ?_
  have h1p2t : 1 - 2 * (-t) = 1 + 2 * t := by ring
  have h1p2t_pos : 0 < 1 + 2 * t := by linarith
  rw [hmgf, h1p2t, Real.rpow_def_of_pos h1p2t_pos, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hlog := log_one_add_sub_add_nonneg (y := 2 * t) (by linarith)
  have hlog_bound : Real.log (1 + 2 * t) * -(k / 2) ≤ -k * t + k * t ^ 2 := by
    have h1 : -(Real.log (1 + 2 * t)) ≤ -(2 * t) + (2 * t) ^ 2 / 2 := by linarith
    have h2 : (k / 2) * -(Real.log (1 + 2 * t)) ≤ (k / 2) * (-(2 * t) + (2 * t) ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have halg : t * a + (-k * t + k * t ^ 2) = -x := by
    dsimp only [a, t]
    rw [Real.sq_sqrt (by positivity), Real.sqrt_div hx, Real.sqrt_mul hk.le]
    have hsk_pos : 0 < √k := Real.sqrt_pos.mpr hk
    have hsx_sq : √x ^ 2 = x := Real.sq_sqrt hx
    field_simp [hk.ne', hsk_pos.ne']
    nlinarith [hsx_sq]
  linarith

/-- **Laurent--Massart (2000) two-sided bound** (used in `main.tex:457-458`): for `Z ~ χ²_k`
(`k ≥ 0`) and `x ≥ 0`, `Pr[|Z - k| > 2 √(k x) + 2 x] ≤ 2 exp(-x)`. -/
theorem laurent_massart_two_sided {k x : ℝ} (hk : 0 ≤ k) (hx : 0 ≤ x) :
    (TauCeti.Probability.chiSquaredMeasure k).real
        {z : ℝ | 2 * √(k * x) + 2 * x < |z - k|} ≤
      2 * Real.exp (-x) := by
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure k) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk
  by_cases hk0 : k = 0
  · subst hk0
    rw [TauCeti.Probability.chiSquaredMeasure_zero]
    have hnotmem : (0 : ℝ) ∉ {z : ℝ | 2 * √(0 * x) + 2 * x < |z - 0|} := by
      simp only [Set.mem_ofPred_eq, zero_mul, Real.sqrt_zero, mul_zero, zero_add, sub_zero,
        abs_zero, not_lt]
      linarith
    have hmeas : Measure.dirac (0 : ℝ) {z : ℝ | 2 * √(0 * x) + 2 * x < |z - 0|} = 0 := by
      have hmset : MeasurableSet {z : ℝ | 2 * √(0 * x) + 2 * x < |z - 0|} :=
        measurableSet_lt measurable_const (by fun_prop)
      rw [Measure.dirac_apply' _ hmset, Set.indicator_of_notMem hnotmem]
    rw [Measure.real, hmeas, ENNReal.toReal_zero]
    positivity
  have hk_pos : 0 < k := lt_of_le_of_ne hk (Ne.symm hk0)
  have hsub : {z : ℝ | 2 * √(k * x) + 2 * x < |z - k|} ⊆
      {z : ℝ | k + 2 * √(k * x) + 2 * x ≤ z} ∪ {z : ℝ | z ≤ k - 2 * √(k * x)} := by
    intro z hz
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hz ⊢
    rcases lt_abs.mp hz with h1 | h2
    · left; linarith
    · right; linarith
  calc (TauCeti.Probability.chiSquaredMeasure k).real {z : ℝ | 2 * √(k * x) + 2 * x < |z - k|}
      ≤ (TauCeti.Probability.chiSquaredMeasure k).real
          ({z : ℝ | k + 2 * √(k * x) + 2 * x ≤ z} ∪ {z : ℝ | z ≤ k - 2 * √(k * x)}) :=
        measureReal_mono hsub
    _ ≤ (TauCeti.Probability.chiSquaredMeasure k).real {z : ℝ | k + 2 * √(k * x) + 2 * x ≤ z} +
        (TauCeti.Probability.chiSquaredMeasure k).real {z : ℝ | z ≤ k - 2 * √(k * x)} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-x) + Real.exp (-x) :=
        add_le_add (laurent_massart_upper hk hx) (laurent_massart_lower hk_pos hx)
    _ = 2 * Real.exp (-x) := by ring

/-! ### Section 2: Gaussian Mills' Ratio and Lemma 2.7 Calibration -/

/-- Elementary Mills' ratio upper bound for the complementary error function:
for every `u > 0`, `erfc u ≤ (1 / (√π * u)) * exp(-u²)`. -/
theorem erfc_le_mills {u : ℝ} (hu : 0 < u) :
    TauCeti.Real.erfc u ≤ (1 / (√π * u)) * Real.exp (-u ^ 2) := by
  let g : ℝ → ℝ := fun t ↦ (1 / (√π * t)) * Real.exp (-t ^ 2) - TauCeti.Real.erfc t
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt g (-(1 / (√π * t ^ 2)) * Real.exp (-t ^ 2)) t := by
    intro t ht
    have ht_pos : 0 < t := ht
    have hspi : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 / (√π * s)) (-(1 / (√π * t ^ 2))) t := by
      have hden : HasDerivAt (fun s : ℝ ↦ √π * s) √π t := by
        simpa using (hasDerivAt_id t).const_mul √π
      have hinv := hden.inv (mul_pos hspi ht_pos).ne'
      have heq : (fun s : ℝ ↦ 1 / (√π * s)) = fun s : ℝ ↦ (√π * s)⁻¹ := by
        ext s; exact one_div _
      rw [heq]
      refine hinv.congr_deriv ?_
      field_simp [hspi.ne', ht_pos.ne']
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2)) (-2 * t * Real.exp (-t ^ 2)) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ -s ^ 2) (-2 * t) t := by
        convert (hasDerivAt_pow 2 t).neg using 1
        ring
      simpa [mul_comm] using hp.exp
    have hprod := h1.mul h2
    have herfc := TauCeti.Real.hasDerivAt_erfc t
    refine (hprod.sub herfc).congr_deriv ?_
    field_simp [hspi.ne', ht_pos.ne']
    ring
  have hanti : AntitoneOn g (Set.Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) ?_ ?_ ?_
    · exact fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hderiv t (interior_subset ht)).deriv]
      have hpos : 0 ≤ (1 / (√π * t ^ 2)) * Real.exp (-t ^ 2) := by positivity
      linarith
  have hlim : Tendsto g atTop (𝓝 0) := by
    have hterm1 : Tendsto (fun t : ℝ ↦ (1 / (√π * t)) * Real.exp (-t ^ 2)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ 1 / (√π * t)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_id.const_mul_atTop (Real.sqrt_pos.mpr Real.pi_pos))
      have hsq : ∀ᶠ t : ℝ in atTop, 0 ≤ (1 / (√π * t)) * Real.exp (-t ^ 2) ∧
          (1 / (√π * t)) * Real.exp (-t ^ 2) ≤ 1 / (√π * t) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        refine ⟨by positivity, ?_⟩
        have hexp : Real.exp (-t ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        calc (1 / (√π * t)) * Real.exp (-t ^ 2)
            ≤ (1 / (√π * t)) * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = 1 / (√π * t) := mul_one _
      exact squeeze_zero' (hsq.mono fun _ h ↦ h.1) (hsq.mono fun _ h ↦ h.2) h0
    have hsub := hterm1.sub TauCeti.Real.tendsto_erfc_atTop
    rw [sub_zero] at hsub
    exact hsub
  have hge : 0 ≤ g u := by
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop u] with t ht
    exact hanti hu (lt_of_lt_of_le hu ht) ht
  simpa only [g, sub_nonneg] using hge

/-- **Gaussian Mills' ratio tail bound**: for `Z ~ N(0, 1)` and `a > 0`,
`Pr[|Z| > a] ≤ √(2 / π) / a * exp(-a² / 2)`. -/
theorem gaussianReal_abs_gt_le_mills {a : ℝ} (ha : 0 < a) :
    (gaussianReal 0 1).real {x : ℝ | a < |x|} ≤ √(2 / π) / a * Real.exp (-a ^ 2 / 2) := by
  have hsplit : {x : ℝ | a < |x|} = Set.Ioi a ∪ Set.Iio (-a) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs]
    constructor
    · rintro (h | h)
      · left; exact h
      · right; linarith
    · rintro (h | h)
      · left; exact h
      · right; linarith
  have hneg_eq : (gaussianReal 0 1).real (Set.Iio (-a)) = (gaussianReal 0 1).real (Set.Ioi a) := by
    have hsym : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 :=
      ProbabilityTheory.IsGaussian.map_neg_eq_self (gaussianReal 0 1) (by simp)
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi a = Set.Iio (-a) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
      constructor <;> intro h <;> linarith
    rw [Measure.real_def, Measure.real_def, ← hpre,
      ← Measure.map_apply measurable_neg measurableSet_Ioi, hsym]
  have hprob : (gaussianReal 0 1).real {x : ℝ | a < |x|} = TauCeti.Real.erfc (a / √2) := by
    have hdisj : Disjoint (Set.Ioi a) (Set.Iio (-a)) :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
        simp only [Set.mem_Ioi, Set.mem_Iio] at hx1 hx2; linarith
    rw [hsplit, measureReal_union hdisj measurableSet_Iio, hneg_eq,
      TauCeti.Probability.measureReal_Ioi_gaussianReal 0 one_ne_zero a]
    simp only [sub_zero, NNReal.coe_one, mul_one]
    ring
  rw [hprob]
  have hu : 0 < a / √2 := by positivity
  refine (erfc_le_mills hu).trans_eq ?_
  have hsq : -(a / √2) ^ 2 = -a ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  rw [hsq, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
  have hspi : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hs2 : √2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  field_simp [hspi, hs2, ha.ne']

/-- Concrete Lemma 2.7 numerical calibration: for every integer `n ≥ 4`,
`(gaussianReal 0 1).real {x | (3 / √2) * √(log n) < |x|} ≤ 1 / (4 * n²)`. -/
theorem mills_three_div_sqrt_two_le {n : ℕ} (hn : 4 ≤ n) :
    (gaussianReal 0 1).real {x : ℝ | (3 / √2) * √(Real.log n) < |x|} ≤
      1 / (4 * (n : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hlogn_ge : 2 * Real.log 2 ≤ Real.log n := by
    rw [← hlog4]
    exact Real.log_le_log (by norm_num) hn_ge4
  have hlogn_pos : 0 < Real.log n := by linarith
  set a : ℝ := (3 / √2) * √(Real.log n)
  have ha_pos : 0 < a := by positivity
  refine (gaussianReal_abs_gt_le_mills ha_pos).trans ?_
  have hexp_eq : Real.exp (-a ^ 2 / 2) = (n : ℝ) ^ (-(9 / 4 : ℝ)) := by
    have ha2 : -a ^ 2 / 2 = -(9 / 4 : ℝ) * Real.log n := by
      dsimp only [a]
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sq_sqrt hlogn_pos.le]
      ring
    rw [ha2, Real.rpow_def_of_pos hn_pos, mul_comm]
  rw [hexp_eq]
  have hfactor : √(2 / π) / a = 2 / (3 * √π * √(Real.log n)) := by
    dsimp only [a]
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
    have hspi : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hs2 : √2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have hsl : √(Real.log n) ≠ 0 := (Real.sqrt_pos.mpr hlogn_pos).ne'
    field_simp [hspi, hs2, hsl]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hfactor]
  have hpow : (n : ℝ) ^ (-(9 / 4 : ℝ)) = ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ * ((n : ℝ) ^ 2)⁻¹ := by
    rw [← Real.rpow_neg hn_pos.le, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_neg hn_pos.le,
      ← Real.rpow_add hn_pos]
    congr 1; norm_num
  rw [hpow, one_div (4 * (n : ℝ) ^ 2), mul_inv]
  have hmain : 2 / (3 * √π * √(Real.log n)) * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ ≤ (4 : ℝ)⁻¹ := by
    have hden_pos : 0 < 3 * √π * √(Real.log n) * (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
    rw [← div_eq_mul_inv, div_div, div_le_iff₀ hden_pos]
    have hsq_goal : (8 : ℝ) ^ 2 ≤ (3 * √π * √(Real.log n) * (n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
      have hrpow_sq : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = √(n : ℝ) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hn_pos.le,
          Real.sqrt_eq_rpow]
        norm_num
      have hsqrtn : (2 : ℝ) ≤ √(n : ℝ) := by
        rw [show (2 : ℝ) = √4 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]]
        exact Real.sqrt_le_sqrt hn_ge4
      have hpi : (3 : ℝ) < π := Real.pi_gt_three
      have hrhs_eq : (3 * √π * √(Real.log n) * (n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 =
          9 * π * Real.log n * √(n : ℝ) := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le,
          Real.sq_sqrt hlogn_pos.le, hrpow_sq]
        ring
      rw [hrhs_eq]
      have h1 : (27 : ℝ) ≤ 9 * π := by linarith
      have h2 : (138 / 100 : ℝ) ≤ Real.log n := by linarith
      have h12 : (27 : ℝ) * (138 / 100) ≤ 9 * π * Real.log n := by nlinarith
      nlinarith
    have hpos_rhs : 0 ≤ 3 * √π * √(Real.log n) * (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
    nlinarith
  have hinv_nn : 0 ≤ ((n : ℝ) ^ 2)⁻¹ := by positivity
  calc 2 / (3 * √π * √(Real.log n)) * (((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ * ((n : ℝ) ^ 2)⁻¹)
      = (2 / (3 * √π * √(Real.log n)) * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹) * ((n : ℝ) ^ 2)⁻¹ := by ring
    _ ≤ (4 : ℝ)⁻¹ * ((n : ℝ) ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hmain hinv_nn

/-! ### Section 3: Fixed-Subspace Projection Laws for Standard Gaussian Vectors -/

/-- For a standard Gaussian vector `g ~ N(0, I_d)` and any fixed subspace `U ⊆ ℝ^d` of dimension
`k`, `‖P_U g‖²` follows `χ²_k`, so `Pr[|‖P_U g‖² - k| > 2 √(k x) + 2 x] ≤ 2 exp(-x)` for all
`x ≥ 0`. -/
theorem stdGaussian_proj_norm_sq_tail {d k : ℕ}
    (U : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hdim : Module.finrank ℝ U = k)
    {x : ℝ} (hx : 0 ≤ x) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).real
        {g | 2 * √((k : ℝ) * x) + 2 * x < |‖U.starProjection g‖ ^ 2 - (k : ℝ)|} ≤
      2 * Real.exp (-x) := by
  have hlaw : (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun g ↦ ‖U.starProjection g‖ ^ 2) =
      TauCeti.Probability.chiSquaredMeasure (k : ℝ) := by
    rw [← hdim]
    exact Submodule.map_norm_sq_starProjection_stdGaussian U
  have hm : Measurable (fun g : EuclideanSpace ℝ (Fin d) ↦ ‖U.starProjection g‖ ^ 2) := by
    fun_prop
  have hmset : MeasurableSet {z : ℝ | 2 * √((k : ℝ) * x) + 2 * x < |z - (k : ℝ)|} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hpre : (fun g : EuclideanSpace ℝ (Fin d) ↦ ‖U.starProjection g‖ ^ 2) ⁻¹'
      {z : ℝ | 2 * √((k : ℝ) * x) + 2 * x < |z - (k : ℝ)|} =
      {g | 2 * √((k : ℝ) * x) + 2 * x < |‖U.starProjection g‖ ^ 2 - (k : ℝ)|} := rfl
  rw [← hpre, Measure.real_def, ← Measure.map_apply hm hmset, hlaw, ← Measure.real_def]
  exact laurent_massart_two_sided (Nat.cast_nonneg k) hx

/-- For a standard Gaussian vector `g ~ N(0, I_d)`, any fixed subspace `U ⊆ ℝ^d`, any vector
`w ∈ ℝ^d`, and any `a > 0`, `Pr[|⟪w, P_U g⟫| > a * ‖w‖] ≤ (gaussianReal 0 1).real {z | a < |z|}`. -/
theorem stdGaussian_inner_proj_tail {d : ℕ}
    (U : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d))
    {a : ℝ} (ha : 0 < a) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).real {g | a * ‖w‖ < |⟪w, U.starProjection g⟫|} ≤
      (gaussianReal 0 1).real {z : ℝ | a < |z|} := by
  set y : EuclideanSpace ℝ (Fin d) := U.starProjection w
  have hinner_eq : ∀ g : EuclideanSpace ℝ (Fin d), ⟪w, U.starProjection g⟫ = ⟪y, g⟫ := by
    intro g
    have h1 := (Submodule.mem_orthogonal' U _).mp (U.sub_starProjection_mem_orthogonal w) _
      (U.starProjection_apply_mem g)
    have h2 := (Submodule.mem_orthogonal U _).mp (U.sub_starProjection_mem_orthogonal g) _
      (U.starProjection_apply_mem w)
    rw [inner_sub_left, sub_eq_zero] at h1
    rw [inner_sub_right, sub_eq_zero] at h2
    exact h1.trans h2.symm
  simp_rw [hinner_eq]
  have hy_le : ‖y‖ ≤ ‖w‖ := Submodule.norm_starProjection_apply_le U w
  by_cases hy0 : y = 0
  · simp only [hy0, inner_zero_left, abs_zero]
    have hempty : {g : EuclideanSpace ℝ (Fin d) | a * ‖w‖ < 0} = ∅ := by
      ext g; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact mul_nonneg ha.le (norm_nonneg w)
    rw [hempty, measureReal_empty]
    exact measureReal_nonneg
  have hny_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := innerSL ℝ (‖y‖⁻¹ • y)
  have hL_norm : ‖‖y‖⁻¹ • y‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hny_pos, inv_mul_cancel₀ hny_pos.ne']
  have hlaw : (stdGaussian (EuclideanSpace ℝ (Fin d))).map L = gaussianReal 0 1 := by
    rw [IsGaussian.map_eq_gaussianReal]
    have hmean : (stdGaussian (EuclideanSpace ℝ (Fin d)))[L] = 0 := by
      rw [IsGaussian.integral_dual, integral_id_stdGaussian, map_zero]
    have hvar : Var[L; stdGaussian (EuclideanSpace ℝ (Fin d))] = 1 := by
      rw [variance_dual_stdGaussian]
      dsimp only [L]
      rw [innerSL_apply_norm, hL_norm, one_pow]
    rw [hmean, hvar]
    simp
  have hsub : {g : EuclideanSpace ℝ (Fin d) | a * ‖w‖ < |⟪y, g⟫|} ⊆
      L ⁻¹' {z : ℝ | a < |z|} := by
    intro g hg
    simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hg ⊢
    have hLg : L g = ‖y‖⁻¹ * ⟪y, g⟫ := by
      simp [L, innerSL_apply_apply]
    rw [hLg, abs_mul, abs_inv, abs_of_pos hny_pos]
    have h1 : a * ‖y‖ ≤ a * ‖w‖ := mul_le_mul_of_nonneg_left hy_le ha.le
    rw [inv_mul_eq_div, lt_div_iff₀ hny_pos]
    linarith
  have hmset : MeasurableSet {z : ℝ | a < |z|} := measurableSet_lt measurable_const (by fun_prop)
  calc (stdGaussian (EuclideanSpace ℝ (Fin d))).real {g | a * ‖w‖ < |⟪y, g⟫|}
      ≤ (stdGaussian (EuclideanSpace ℝ (Fin d))).real (L ⁻¹' {z : ℝ | a < |z|}) :=
        measureReal_mono hsub
    _ = ((stdGaussian (EuclideanSpace ℝ (Fin d))).map L).real {z : ℝ | a < |z|} := by
        rw [Measure.real, Measure.real, Measure.map_apply L.continuous.measurable hmset]
    _ = (gaussianReal 0 1).real {z : ℝ | a < |z|} := by rw [hlaw]

end Papers.arxiv_2604_03831
