module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael I. Ivanitskiy, John Jasper, Emily
   J. King, Dustin G. Mixon, "Towards a mathematical theory of superposition", arXiv:2608.27540
   (v1), https://arxiv.org/abs/2608.27540v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import Papers.arxiv_2608_27540.WorstCaseSupport
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.FoldedNormal.Quantile

import PaperLib.Probability.Concentration.JohnsonLindenstrauss
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Gaussian and Chi-Squared Concentration Helpers

Laurent–Massart chi-squared exponential tail bounds, half-normal median properties and
error-function lower bound, and product-measure column projection identities for standard
Gaussian dictionaries in `arXiv:2608.27540v1` ("Towards a mathematical theory of superposition"),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_27540.chiSquared_sub_le_neg_two_sqrt_le_exp`,
  `chiSquared_sub_ge_two_sqrt_add_two_le_exp`: Laurent–Massart lower and upper exponential tail
  bounds for chi-squared distributions.
- `Papers.arxiv_2608_27540.halfNormalMedian`, `foldedNormal_cdf_halfNormalMedian`,
  `gaussian_abs_le_halfNormalMedian`, `two_thirds_le_halfNormalMedian`: standard half-normal
  median `m = √2 * erf⁻¹(1 / 2)`, its exact cumulative distribution value `1 / 2`, and the
  lower bound `2 / 3 ≤ m`.
- `Papers.arxiv_2608_27540.hasLaw_norm_frameCol_sq`, `stdGaussianMatrix_col_proj_event_eq`,
  `measurableSet_kDiagDom_lt`, `gaussianReal_abs_ge_le`: column norm chi-squared law,
  Fubini-based normalized column projection identity, measurability of diagonal-dominance
  sublevel sets, and two-sided standard Gaussian tail bound.

## Source correspondence

From `superposition.tex` (`arXiv:2608.27540v1`):
- Section 5, Propositions 10–11 (lines 692–727, 753–783): Gaussian column projection
  distributions, Laurent–Massart Lemma 1 tail bounds, and the half-normal median lower bound
  `√2 * erf⁻¹(1 / 2) ≥ 2 / 3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_27540

open Matrix MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators InnerProductSpace NNReal

/-! ### Laurent–Massart Chi-Squared Concentration Bounds -/

section ChiSquaredConcentration

private lemma sub_log_one_add_le_sq_div_two {x : ℝ} (hx : 0 ≤ x) :
    x - Real.log (1 + x) ≤ x ^ 2 / 2 := by
  let g : ℝ → ℝ := fun u ↦ u ^ 2 / 2 - u + Real.log (1 + u)
  have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt g (u ^ 2 / (1 + u)) u := fun u hu ↦ by
    have hu1 : (0 : ℝ) < 1 + u := by linarith [show 0 ≤ u from hu]
    exact (((((hasDerivAt_id' u).pow 2).div_const 2).sub (hasDerivAt_id' u)).add
      (((hasDerivAt_id' u).const_add 1).log hu1.ne')).congr_deriv (by field_simp; ring)
  have hle : g 0 ≤ g x := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun u hu ↦ (hderiv u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ (hderiv u (interior_subset hu)).hasDerivWithinAt)
    (fun u hu ↦ by have hu0 : 0 ≤ u := interior_subset hu; positivity)
    (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx
  simp only [g, zero_pow (by positivity : 2 ≠ 0), zero_div, sub_zero, add_zero,
    Real.log_one] at hle
  linarith

private lemma neg_log_one_sub_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    -Real.log (1 - x) - x ≤ x ^ 2 / (2 * (1 - x)) := by
  let g : ℝ → ℝ := fun u ↦ u ^ 2 / (2 * (1 - u)) + Real.log (1 - u) + u
  have hderiv : ∀ u ∈ Ico (0 : ℝ) 1, HasDerivAt g (u ^ 2 / (2 * (1 - u) ^ 2)) u :=
    fun u hu ↦ by
      have hu1 : (0 : ℝ) < 1 - u := sub_pos.mpr hu.2
      have h2u : 2 * (1 - u) ≠ 0 := by positivity
      have hd1 : HasDerivAt (fun v ↦ v ^ 2 / (2 * (1 - v)))
          ((2 * u * (2 * (1 - u)) - u ^ 2 * (-2)) / (2 * (1 - u)) ^ 2) u := by
        have hnum : HasDerivAt (fun v : ℝ ↦ v ^ 2) (2 * u) u := by
          simpa using hasDerivAt_pow 2 u
        have hden_d : HasDerivAt (fun v : ℝ ↦ 2 * (1 - v)) (-2) u := by
          simpa using ((hasDerivAt_id' u).const_sub 1).const_mul 2
        exact hnum.div hden_d h2u
      have hd2 : HasDerivAt (fun v ↦ Real.log (1 - v)) (-1 / (1 - u)) u := by
        simpa [neg_div] using ((hasDerivAt_id' u).const_sub 1).log hu1.ne'
      exact ((hd1.add hd2).add (hasDerivAt_id' u)).congr_deriv (by field_simp; ring)
  have hle : g 0 ≤ g x := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1)
    (fun u hu ↦ (hderiv u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ (hderiv u (interior_subset hu)).hasDerivWithinAt)
    (fun u hu ↦ by
      have hu' : u ∈ Ico (0 : ℝ) 1 := interior_subset hu
      have h1u : 0 < 1 - u := sub_pos.mpr hu'.2
      positivity)
    ⟨le_rfl, zero_lt_one⟩ ⟨hx0, hx1⟩ hx0
  simp only [g, zero_pow (by positivity : 2 ≠ 0), zero_div, sub_zero, Real.log_one,
    add_zero] at hle
  linarith

private lemma integrable_exp_mul_chiSquared {k s : ℝ} (hk : 0 < k) (hs : s < 2⁻¹) :
    Integrable (fun x : ℝ ↦ Real.exp (s * x)) (TauCeti.Probability.chiSquaredMeasure k) := by
  have hmem : s ∈ integrableExpSet id (TauCeti.Probability.chiSquaredMeasure k) := by
    rw [TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure hk, mem_Iio, one_div]
    exact hs
  simpa [integrableExpSet] using hmem

/-- Laurent–Massart lower tail bound for a chi-squared distribution with `d` degrees of freedom:
for `0 < d` and `0 < t`, `ℙ(X - d ≤ -2 √(d t)) ≤ exp(-t)`. -/
theorem chiSquared_sub_le_neg_two_sqrt_le_exp {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 < t) :
    (TauCeti.Probability.chiSquaredMeasure d).real
      {x : ℝ | x - (d : ℝ) ≤ -2 * √((d : ℝ) * t)} ≤ Real.exp (-t) := by
  have hk : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk.le
  set u : ℝ := √t / √(d : ℝ)
  have hsk : (0 : ℝ) < √(d : ℝ) := Real.sqrt_pos.mpr hk
  have hst : (0 : ℝ) < √t := Real.sqrt_pos.mpr ht
  have hu_pos : 0 < u := div_pos hst hsk
  have hs_nonpos : -u ≤ 0 := neg_nonpos.mpr hu_pos.le
  have hs_lt : -u < 2⁻¹ := lt_of_le_of_lt hs_nonpos (by norm_num)
  have h12u : 0 < 1 + 2 * u := by positivity
  have hset : {x : ℝ | x - (d : ℝ) ≤ -2 * √((d : ℝ) * t)} =
      {x : ℝ | x ≤ (d : ℝ) - 2 * √((d : ℝ) * t)} := by
    ext x; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [hset]
  have hch := measure_le_le_exp_mul_mgf (μ := TauCeti.Probability.chiSquaredMeasure d)
    (X := id) ((d : ℝ) - 2 * √((d : ℝ) * t)) hs_nonpos
    (integrable_exp_mul_chiSquared hk hs_lt)
  refine hch.trans ?_
  have h12 : 1 - 2 * (-u) = 1 + 2 * u := by ring
  rw [TauCeti.Probability.mgf_id_chiSquaredMeasure hk.le hs_lt, h12,
    Real.rpow_def_of_pos h12u, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hsqrt_mul : √((d : ℝ) * t) = √(d : ℝ) * √t := Real.sqrt_mul hk.le t
  have hexp_eq : -(-u) * ((d : ℝ) - 2 * √((d : ℝ) * t)) +
      Real.log (1 + 2 * u) * -((d : ℝ) / 2) =
      ((d : ℝ) / 2) * (2 * u - Real.log (1 + 2 * u)) - 2 * t := by
    rw [hsqrt_mul]
    dsimp [u]
    have hsqd : √(d : ℝ) * √(d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hk.le
    have hsqt : √t * √t = t := Real.mul_self_sqrt ht.le
    field_simp [hsk.ne']
    nlinarith [hsqd, hsqt]
  rw [hexp_eq]
  have hbound := mul_le_mul_of_nonneg_left
    (sub_log_one_add_le_sq_div_two (by positivity : 0 ≤ 2 * u))
    (by positivity : 0 ≤ (d : ℝ) / 2)
  have hu_sq : ((d : ℝ) / 2) * ((2 * u) ^ 2 / 2) = t := by
    dsimp [u]
    rw [mul_pow, div_pow, Real.sq_sqrt ht.le, Real.sq_sqrt hk.le]
    field_simp [hk.ne']
  linarith

/-- Laurent–Massart upper tail bound for a chi-squared distribution with `d` degrees of freedom:
for `0 < d` and `0 < t`, `ℙ(X - d ≥ 2 √(d t) + 2 t) ≤ exp(-t)`. -/
theorem chiSquared_sub_ge_two_sqrt_add_two_le_exp {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 < t) :
    (TauCeti.Probability.chiSquaredMeasure d).real
      {x : ℝ | 2 * √((d : ℝ) * t) + 2 * t ≤ x - (d : ℝ)} ≤ Real.exp (-t) := by
  have hk : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk.le
  have hsk : (0 : ℝ) < √(d : ℝ) := Real.sqrt_pos.mpr hk
  have hst : (0 : ℝ) < √t := Real.sqrt_pos.mpr ht
  have hden : (0 : ℝ) < √(d : ℝ) + 2 * √t := by positivity
  set u : ℝ := √t / (√(d : ℝ) + 2 * √t)
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have h2u_lt : 2 * u < 1 := by
    dsimp [u]
    rw [mul_div_assoc', div_lt_one hden]
    linarith
  have hu_half : u < 2⁻¹ := by linarith
  have h12u_pos : 0 < 1 - 2 * u := sub_pos.mpr h2u_lt
  have hset : {x : ℝ | 2 * √((d : ℝ) * t) + 2 * t ≤ x - (d : ℝ)} =
      {x : ℝ | (d : ℝ) + 2 * √((d : ℝ) * t) + 2 * t ≤ x} := by
    ext x; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [hset]
  have hch := measure_ge_le_exp_mul_mgf (μ := TauCeti.Probability.chiSquaredMeasure d)
    (X := id) ((d : ℝ) + 2 * √((d : ℝ) * t) + 2 * t) hu0
    (integrable_exp_mul_chiSquared hk hu_half)
  refine hch.trans ?_
  rw [TauCeti.Probability.mgf_id_chiSquaredMeasure hk.le hu_half,
    Real.rpow_def_of_pos h12u_pos, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hsplit : -u * ((d : ℝ) + 2 * √((d : ℝ) * t) + 2 * t) +
      Real.log (1 - 2 * u) * -((d : ℝ) / 2) =
      ((d : ℝ) / 2) * (-Real.log (1 - 2 * u) - 2 * u) -
        u * (2 * √((d : ℝ) * t) + 2 * t) := by ring
  rw [hsplit]
  have hlog := mul_le_mul_of_nonneg_left
    (neg_log_one_sub_sub_le (by positivity : 0 ≤ 2 * u) h2u_lt)
    (by positivity : 0 ≤ (d : ℝ) / 2)
  have halg : ((d : ℝ) / 2) * ((2 * u) ^ 2 / (2 * (1 - 2 * u))) -
      u * (2 * √((d : ℝ) * t) + 2 * t) = -t := by
    have h12u_eq : 1 - 2 * u = √(d : ℝ) / (√(d : ℝ) + 2 * √t) := by
      dsimp [u]; field_simp [hden.ne']; ring
    rw [Real.sqrt_mul hk.le t, h12u_eq]
    dsimp [u]
    have hsqd : √(d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hk.le
    have hsqt : √t ^ 2 = t := Real.sq_sqrt ht.le
    field_simp [hden.ne', hsk.ne']
    nlinarith [hsqd, hsqt]
  linarith

end ChiSquaredConcentration

/-! ### Half-Normal Median and Error-Function Lower Bound -/

section HalfNormalMedian

/-- Median `m = √2 * erf⁻¹(1 / 2)` of the standard half-normal distribution `|Z|` for
`Z ~ N(0, 1)`. -/
noncomputable def halfNormalMedian : ℝ := √2 * Real.erfInv (1 / 2)

/-- Definitional unfolding of `halfNormalMedian`. -/
theorem halfNormalMedian_def : halfNormalMedian = √2 * Real.erfInv (1 / 2) := by rfl

/-- `halfNormalMedian` is strictly positive. -/
theorem halfNormalMedian_pos : 0 < halfNormalMedian := by
  rw [halfNormalMedian_def]
  exact mul_pos (Real.sqrt_pos.mpr zero_lt_two)
    (Real.erfInv_pos_iff.mpr (by norm_num : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1))

/-- The standard half-normal cumulative distribution function at `halfNormalMedian` equals
`1 / 2`. -/
theorem foldedNormal_cdf_halfNormalMedian :
    ProbabilityTheory.cdf (TauCeti.Probability.foldedNormalMeasure 0 1) halfNormalMedian =
      1 / 2 := by
  rw [TauCeti.Probability.cdf_foldedNormalMeasure_eq_erf_of_nonneg zero_lt_one
    halfNormalMedian_pos.le, halfNormalMedian_def]
  have harg : (√2 * Real.erfInv (1 / 2) - 0) / (√2 * 1) = Real.erfInv (1 / 2) := by
    have h2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    simp only [sub_zero, mul_one]
    exact mul_div_cancel_left₀ _ h2
  have harg2 : (√2 * Real.erfInv (1 / 2) + 0) / (√2 * 1) = Real.erfInv (1 / 2) := by
    have h2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    simp only [add_zero, mul_one]
    exact mul_div_cancel_left₀ _ h2
  rw [harg, harg2, Real.erf_erfInv (by norm_num : (1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 1)]
  ring

/-- For `Z ~ N(0, 1)`, the event `|Z| ≤ halfNormalMedian` has probability `1 / 2`. -/
theorem gaussian_abs_le_halfNormalMedian :
    (gaussianReal 0 1).real {z : ℝ | |z| ≤ halfNormalMedian} = 1 / 2 := by
  let _ := TauCeti.Probability.isProbabilityMeasure_foldedNormalMeasure 0 zero_lt_one
  have hmap := TauCeti.Probability.gaussianReal_map_abs_eq_foldedNormalMeasure 0
    (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  simp only [NNReal.coe_one, Real.sqrt_one] at hmap
  have hcdf := foldedNormal_cdf_halfNormalMedian
  rw [ProbabilityTheory.cdf_eq_real, ← hmap, measureReal_def,
    Measure.map_apply continuous_abs.measurable measurableSet_Iic, ← measureReal_def] at hcdf
  exact hcdf

private lemma exp_neg_le_quadratic {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  let g : ℝ → ℝ := fun x ↦ 1 - x + x ^ 2 / 2 - Real.exp (-x)
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt g (-1 + x + Real.exp (-x)) x := fun x _ ↦ by
    have hd1 : HasDerivAt (fun v ↦ 1 - v + v ^ 2 / 2) (-1 + x) x :=
      (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).add
        (((hasDerivAt_id' x).pow 2).div_const 2)).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun v ↦ Real.exp (-v)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_id' x).neg.exp
    exact (hd1.sub hd2).congr_deriv (by ring)
  have hle : g 0 ≤ g u := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt)
    (fun x _ ↦ by linarith [Real.add_one_le_exp (-x)])
    (le_rfl : (0 : ℝ) ∈ Ici 0) hu hu
  simp only [g, sub_zero, zero_pow (by positivity : 2 ≠ 0), zero_div, add_zero, neg_zero,
    Real.exp_zero] at hle
  linarith

/-- Explicit lower bound `2 / 3 ≤ halfNormalMedian` on the standard half-normal median. -/
theorem two_thirds_le_halfNormalMedian : (2 : ℝ) / 3 ≤ halfNormalMedian := by
  have hx0 : (0 : ℝ) ≤ √2 / 3 := by positivity
  have herf_le : TauCeti.Real.erf (√2 / 3) ≤ 1 / 2 := by
    rw [TauCeti.Real.erf_def]
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-t ^ 2)) volume 0 (√2 / 3) :=
      (Real.continuous_exp.comp (continuous_id.pow 2).neg).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ 1 - t ^ 2 + t ^ 4 / 2) volume 0 (√2 / 3) :=
      ((continuous_const.sub (continuous_id.pow 2)).add
        ((continuous_id.pow 4).div_const 2)).intervalIntegrable _ _
    have hmono : (∫ t in (0 : ℝ)..(√2 / 3), Real.exp (-t ^ 2)) ≤
        ∫ t in (0 : ℝ)..(√2 / 3), (1 - t ^ 2 + t ^ 4 / 2) :=
      intervalIntegral.integral_mono_on hx0 hint1 hint2 fun t _ ↦ by
        simpa [sq_nonneg, ← pow_mul] using exp_neg_le_quadratic (sq_nonneg t)
    have hftc : (∫ t in (0 : ℝ)..(√2 / 3), (1 - t ^ 2 + t ^ 4 / 2)) =
        (√2 / 3) - (√2 / 3) ^ 3 / 3 + (√2 / 3) ^ 5 / 10 := by
      let F : ℝ → ℝ := fun t ↦ t - t ^ 3 / 3 + t ^ 5 / 10
      have hF : ∀ t ∈ uIcc (0 : ℝ) (√2 / 3), HasDerivAt F (1 - t ^ 2 + t ^ 4 / 2) t :=
        fun t _ ↦ (((hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 3).div_const 3)).add
          (((hasDerivAt_id' t).pow 5).div_const 10)).congr_deriv (by ring)
      have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint2
      simpa [F] using hval
    have hpoly : (√2 / 3) - (√2 / 3) ^ 3 / 3 + (√2 / 3) ^ 5 / 10 = (377 / 1215 : ℝ) * √2 := by
      have hsq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
      have h3 : (√2 : ℝ) ^ 3 = 2 * √2 := by rw [pow_succ, hsq]
      have h5 : (√2 : ℝ) ^ 5 = 4 * √2 := by
        calc (√2 : ℝ) ^ 5 = (√2) ^ 3 * (√2) ^ 2 := by ring
          _ = 4 * √2 := by rw [h3, hsq]; ring
      rw [div_pow, div_pow, h3, h5]
      ring
    have hpi_pos : (0 : ℝ) < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hbound1 : 2 / √Real.pi * ∫ t in (0 : ℝ)..(√2 / 3), Real.exp (-t ^ 2) ≤
        (754 / 1215 : ℝ) * √2 / √Real.pi := by
      have hm := mul_le_mul_of_nonneg_left (hmono.trans_eq (hftc.trans hpoly))
        (by positivity : (0 : ℝ) ≤ 2 / √Real.pi)
      linarith [show 2 / √Real.pi * ((377 / 1215 : ℝ) * √2) =
        (754 / 1215 : ℝ) * √2 / √Real.pi by ring]
    refine hbound1.trans ?_
    rw [div_le_iff₀ hpi_pos]
    have hsq_cmp : ((754 / 1215 : ℝ) * √2) ^ 2 ≤ (1 / 2 * √Real.pi) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt Real.pi_pos.le]
      linarith [Real.pi_gt_d2]
    nlinarith [show (0 : ℝ) ≤ (754 / 1215 : ℝ) * √2 by positivity,
      show (0 : ℝ) ≤ 1 / 2 * √Real.pi by positivity]
  have hinv : √2 / 3 ≤ Real.erfInv (1 / 2) :=
    (Real.le_erfInv_iff (by norm_num : (1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 1)).mpr herf_le
  rw [halfNormalMedian_def]
  have hm := mul_le_mul_of_nonneg_left hinv (Real.sqrt_nonneg 2)
  have h2 : √2 * (√2 / 3) = (2 : ℝ) / 3 := by
    calc √2 * (√2 / 3) = (√2 * √2) / 3 := by ring
      _ = 2 / 3 := by rw [Real.mul_self_sqrt zero_le_two]
  linarith

end HalfNormalMedian

/-! ### Gaussian Column Laws and Product-Measure Projection Identity -/

section GaussianColumns

private lemma measurable_frameCol {d n : ℕ} (i : Fin n) :
    Measurable (fun W : Matrix (Fin d) (Fin n) ℝ ↦ Matrix.frameCol W i) := by
  have heq : (fun W : Matrix (Fin d) (Fin n) ℝ ↦ Matrix.frameCol W i) =
      (WithLp.toLp 2) ∘ (fun W r ↦ W r i) := by
    funext W; exact Matrix.frameCol_def W i
  rw [heq]
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.comp
    (measurable_pi_iff.mpr fun r ↦ Matrix.measurable_apply)

private lemma measurable_sup'_finset {ι : Type*}
    (A : Finset (Finset ι)) (hAne : A.Nonempty) :
    Measurable (fun v : ι → ℝ ↦ A.sup' hAne (fun S ↦ ∑ j ∈ S, v j)) := by
  classical
  induction hAne using Finset.Nonempty.cons_induction with
  | singleton S =>
      simp only [Finset.sup'_singleton]
      exact Finset.measurable_sum S fun j _ ↦ measurable_pi_apply j
  | cons S T hST hTne ih =>
      have hsup : ∀ v : ι → ℝ,
          (T.cons S hST).sup' (Finset.cons_nonempty hST) (fun U ↦ ∑ j ∈ U, v j) =
            max (∑ j ∈ S, v j) (T.sup' hTne (fun U ↦ ∑ j ∈ U, v j)) :=
        fun v ↦ Finset.sup'_cons hTne _
      simp_rw [hsup]
      exact (Finset.measurable_sum S fun j _ ↦ measurable_pi_apply j).max ih

/-- Measurability of `topKSum k : (ι → ℝ) → ℝ`. -/
theorem measurable_topKSum {ι : Type*} [Fintype ι] (k : ℕ) :
    Measurable (fun v : ι → ℝ ↦ topKSum k v) := by
  have heq : (fun v : ι → ℝ ↦ topKSum k v) = fun v ↦
      ((Finset.univ : Finset ι).powersetCard (min k (Fintype.card ι))).sup'
        (Finset.powersetCard_nonempty.mpr (by simp)) (fun S ↦ ∑ j ∈ S, v j) := by
    funext v; exact topKSum_def k v
  rw [heq]
  exact measurable_sup'_finset
    ((Finset.univ : Finset ι).powersetCard (min k (Fintype.card ι)))
    (Finset.powersetCard_nonempty.mpr (by simp))

private lemma measurePreserving_cols_stdGaussianMatrix (d n : ℕ) :
    MeasurePreserving (fun W : Matrix (Fin d) (Fin n) ℝ ↦ fun (j : Fin n) (r : Fin d) ↦ W r j)
      (TauCeti.Probability.stdGaussianMatrix d n)
      (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  have hT : MeasurePreserving
      (Matrix.transpose : Matrix (Fin d) (Fin n) ℝ → Matrix (Fin n) (Fin d) ℝ)
      (TauCeti.Probability.stdGaussianMatrix d n)
      (TauCeti.Probability.stdGaussianMatrix n d) :=
    ⟨continuous_id.matrix_transpose.measurable,
      TauCeti.Probability.map_transpose_stdGaussianMatrix d n⟩
  have hent := TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix n d
  let e : (Σ _ : Fin n, Fin d) ≃ Fin n × Fin d := Equiv.sigmaEquivProd (Fin n) (Fin d)
  have hsig : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin n × Fin d ↦ ℝ) e).symm
      (Measure.pi fun _ : Fin n × Fin d ↦ gaussianReal 0 1)
      (Measure.pi fun _ : Σ _ : Fin n, Fin d ↦ gaussianReal 0 1) :=
    (measurePreserving_piCongrLeft (fun _ : Fin n × Fin d ↦ gaussianReal 0 1) e).symm _
  have hcur := TauCeti.measurePreserving_piCurry
    (X := fun (_ : Fin n) (_ : Fin d) ↦ ℝ)
    (fun (_ : Fin n) (_ : Fin d) ↦ gaussianReal (0 : ℝ) 1)
  convert ((hcur.comp hsig).comp hent).comp hT using 1
  funext W j r
  simp [e, MeasurableEquiv.piCurry, Equiv.piCurry_apply, Sigma.curry,
    MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_symm_apply]

private lemma measurePreserving_colSplit_stdGaussianMatrix (d n : ℕ) (i : Fin n) :
    MeasurePreserving
      (fun W : Matrix (Fin d) (Fin n) ℝ ↦
        (fun r : Fin d ↦ W r i, fun (j : {j : Fin n // j ≠ i}) (r : Fin d) ↦ W r j.1))
      (TauCeti.Probability.stdGaussianMatrix d n)
      ((Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : {j : Fin n // j ≠ i} ↦
          Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)) := by
  have hsplit := TauCeti.measurePreserving_piSplitAt
    (α := fun _ : Fin n ↦ Fin d → ℝ)
    (fun _ : Fin n ↦ Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) i
  convert hsplit.comp (measurePreserving_cols_stdGaussianMatrix d n) using 1
  funext W
  ext <;> rfl

/-- Under `stdGaussianMatrix d n`, the squared Euclidean norm `‖Matrix.frameCol W i‖ ^ 2` of
column `i` has law `chiSquaredMeasure d`. -/
theorem hasLaw_norm_frameCol_sq (d n : ℕ) (i : Fin n) :
    HasLaw (fun W : Matrix (Fin d) (Fin n) ℝ ↦ ‖Matrix.frameCol W i‖ ^ 2)
      (TauCeti.Probability.chiSquaredMeasure d)
      (TauCeti.Probability.stdGaussianMatrix d n) := by
  let μ_col : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  have hcol : MeasurePreserving (fun W : Matrix (Fin d) (Fin n) ℝ ↦ fun r : Fin d ↦ W r i)
      (TauCeti.Probability.stdGaussianMatrix d n) μ_col :=
    measurePreserving_fst.comp (measurePreserving_colSplit_stdGaussianMatrix d n i)
  have hindep : iIndepFun (fun (r : Fin d) (w : Fin d → ℝ) ↦ w r) μ_col :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hlaw_r : ∀ r : Fin d, HasLaw (fun w : Fin d → ℝ ↦ w r) (gaussianReal 0 1) μ_col :=
    fun r ↦ ⟨(measurable_pi_apply r).aemeasurable, (measurePreserving_eval _ r).map_eq⟩
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian hindep hlaw_r
  rw [Fintype.card_fin] at hsum
  have hcomp := hsum.comp ⟨hcol.measurable.aemeasurable, hcol.map_eq⟩
  convert hcomp using 1
  funext W
  simp only [Function.comp_apply, Matrix.frameCol_def, EuclideanSpace.norm_sq_eq,
    Real.norm_eq_abs, sq_abs]

private lemma measurePreserving_unitProj_cols {d : ℕ} {ι : Type*} [Fintype ι]
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    MeasurePreserving
      (fun (cols : ι → Fin d → ℝ) (j : ι) ↦ ⟪u, WithLp.toLp 2 (cols j)⟫_ℝ)
      (Measure.pi fun _ : ι ↦ Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  let μ_col : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  let f : (Fin d → ℝ) → ℝ := fun v ↦ ⟪u, WithLp.toLp 2 v⟫_ℝ
  have hf_eq : ∀ v : Fin d → ℝ, f v = ∑ r : Fin d, v r * u r := fun v ↦ by
    simp only [f, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  have hf_meas : Measurable f := by
    have hfun : f = fun v : Fin d → ℝ ↦ ∑ r : Fin d, v r * u r := funext hf_eq
    rw [hfun]
    exact Finset.measurable_sum Finset.univ fun r _ ↦ (measurable_pi_apply r).mul measurable_const
  have hf_map : μ_col.map f = gaussianReal 0 1 := by
    have hdot := ProbabilityTheory.hasLaw_dotProduct_pi_gaussianReal u
    have hu1 : ‖u‖₊ ^ 2 = (1 : ℝ≥0) := by
      apply NNReal.coe_injective; simp [coe_nnNorm, hu]
    rw [hu1] at hdot
    have hfun : (fun g : Fin d → ℝ ↦ ∑ r : Fin d, g r * u r) = f := funext fun v ↦ (hf_eq v).symm
    simpa [hfun] using hdot.map_eq
  refine ⟨measurable_pi_iff.mpr fun j ↦ hf_meas.comp (measurable_pi_apply j), ?_⟩
  have hpi := Measure.pi_map_pi (μ := fun _ : ι ↦ μ_col) (f := fun _ : ι ↦ f)
    (hμ := fun _ ↦ by rw [hf_map]; infer_instance) (fun _ ↦ hf_meas.aemeasurable)
  simpa [hf_map] using hpi

/-- For `0 < d`, any measurable event on the normalized inner products
`(⟪w_i / ‖w_i‖, w_j⟫)_{j ≠ i}` under `stdGaussianMatrix d n` has the exact same probability as
under i.i.d. `N(0, 1)` coordinates. -/
theorem stdGaussianMatrix_col_proj_event_eq {d n : ℕ} (hd : 0 < d) (i : Fin n)
    {E : Set ({j : Fin n // j ≠ i} → ℝ)} (hE : MeasurableSet E) :
    (TauCeti.Probability.stdGaussianMatrix d n).real
      {W | Matrix.frameCol W i ≠ 0 ∧
        (fun j : {j : Fin n // j ≠ i} ↦
          ⟪(‖Matrix.frameCol W i‖)⁻¹ • Matrix.frameCol W i,
            Matrix.frameCol W j.1⟫_ℝ) ∈ E} =
    (Measure.pi fun _ : {j : Fin n // j ≠ i} ↦ gaussianReal 0 1).real E := by
  let ι := {j : Fin n // j ≠ i}
  let μ_col : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  let μ_rest : Measure (ι → Fin d → ℝ) := Measure.pi fun _ : ι ↦ μ_col
  let μ_z : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  let hsplit := measurePreserving_colSplit_stdGaussianMatrix d n i
  let P : (Fin d → ℝ) × (ι → Fin d → ℝ) → Prop := fun p ↦
    WithLp.toLp 2 p.1 ≠ 0 ∧
      (fun j : ι ↦ ⟪(‖WithLp.toLp 2 p.1‖)⁻¹ • WithLp.toLp 2 p.1,
        WithLp.toLp 2 (p.2 j)⟫_ℝ) ∈ E
  have htoLp_meas : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable
  have hP_meas : MeasurableSet {p | P p} := by
    have hm1 : MeasurableSet {p : (Fin d → ℝ) × (ι → Fin d → ℝ) | WithLp.toLp 2 p.1 ≠ 0} :=
      (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin d))).compl.preimage
        (htoLp_meas.comp measurable_fst)
    have hm_map : Measurable (fun p : (Fin d → ℝ) × (ι → Fin d → ℝ) ↦
        fun j : ι ↦ ⟪(‖WithLp.toLp 2 p.1‖)⁻¹ • WithLp.toLp 2 p.1,
          WithLp.toLp 2 (p.2 j)⟫_ℝ) := by
      refine measurable_pi_iff.mpr fun j ↦ ?_
      have hu : Measurable (fun p : (Fin d → ℝ) × (ι → Fin d → ℝ) ↦
          (‖WithLp.toLp 2 p.1‖)⁻¹ • WithLp.toLp 2 p.1) :=
        (htoLp_meas.comp measurable_fst).norm.inv.smul (htoLp_meas.comp measurable_fst)
      have hv : Measurable (fun p : (Fin d → ℝ) × (ι → Fin d → ℝ) ↦
          WithLp.toLp 2 (p.2 j)) :=
        htoLp_meas.comp ((measurable_pi_apply j).comp measurable_snd)
      exact Continuous.measurable2 continuous_inner hu hv
    exact hm1.inter (hE.preimage hm_map)
  have hpre : {W : Matrix (Fin d) (Fin n) ℝ | Matrix.frameCol W i ≠ 0 ∧
      (fun j : ι ↦ ⟪(‖Matrix.frameCol W i‖)⁻¹ • Matrix.frameCol W i,
        Matrix.frameCol W j.1⟫_ℝ) ∈ E} =
      (fun W : Matrix (Fin d) (Fin n) ℝ ↦
        (fun r : Fin d ↦ W r i, fun (j : ι) (r : Fin d) ↦ W r j.1)) ⁻¹' {p | P p} := by
    ext W; simp [P, Matrix.frameCol_def]
  have hae_ne : ∀ᵐ w ∂μ_col, WithLp.toLp 2 w ≠ 0 := by
    have hindep : iIndepFun (fun (r : Fin d) (w : Fin d → ℝ) ↦ w r) μ_col :=
      iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
    have hlaw_r : ∀ r : Fin d, HasLaw (fun w : Fin d → ℝ ↦ w r) (gaussianReal 0 1) μ_col :=
      fun r ↦ ⟨(measurable_pi_apply r).aemeasurable, (measurePreserving_eval _ r).map_eq⟩
    have hchi := TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian hindep hlaw_r
    rw [Fintype.card_fin] at hchi
    have hpos : ∀ᵐ x ∂TauCeti.Probability.chiSquaredMeasure d, 0 < x :=
      TauCeti.Probability.ae_pos_chiSquaredMeasure (Nat.cast_pos.mpr hd)
    rw [← hchi.map_eq, ae_map_iff hchi.aemeasurable measurableSet_Ioi] at hpos
    filter_upwards [hpos] with w hw hzero
    have h0 : ∑ r : Fin d, w r ^ 2 = 0 := by
      have hn : ‖WithLp.toLp 2 w‖ ^ 2 = 0 := by simp [hzero]
      simpa [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using hn
    linarith
  have hval : (TauCeti.Probability.stdGaussianMatrix d n)
      {W | Matrix.frameCol W i ≠ 0 ∧
        (fun j : ι ↦ ⟪(‖Matrix.frameCol W i‖)⁻¹ • Matrix.frameCol W i,
          Matrix.frameCol W j.1⟫_ℝ) ∈ E} = μ_z E := by
    rw [hpre, hsplit.measure_preimage hP_meas.nullMeasurableSet, Measure.prod_apply hP_meas]
    have hslice : ∀ᵐ w ∂μ_col, μ_rest (Prod.mk w ⁻¹' {p | P p}) = μ_z E := by
      filter_upwards [hae_ne] with w hw
      have hu : ‖(‖WithLp.toLp 2 w‖)⁻¹ • WithLp.toLp 2 w‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
      have hmp := measurePreserving_unitProj_cols (ι := ι) hu
      have hset : Prod.mk w ⁻¹' {p | P p} =
          (fun (cols : ι → Fin d → ℝ) (j : ι) ↦
            ⟪(‖WithLp.toLp 2 w‖)⁻¹ • WithLp.toLp 2 w, WithLp.toLp 2 (cols j)⟫_ℝ) ⁻¹' E := by
        ext cols
        simp only [mem_preimage, Set.mem_ofPred_eq, P]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hw, h⟩⟩
      rw [hset, hmp.measure_preimage hE.nullMeasurableSet]
    rw [lintegral_congr_ae hslice, lintegral_const, measure_univ, mul_one]
  rw [measureReal_def, hval, ← measureReal_def]

/-- Measurability of `{W | kDiagDom W < k}` for `1 ≤ k ≤ n`. -/
theorem measurableSet_kDiagDom_lt {d n : ℕ} {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    MeasurableSet {W : Matrix (Fin d) (Fin n) ℝ | kDiagDom W < k} := by
  have heq : {W : Matrix (Fin d) (Fin n) ℝ | kDiagDom W < k} =
      ⋃ i : Fin n, {W | ‖Matrix.frameCol W i‖ ^ 2 ≤
        topKSum (k - 1) (fun j : {j : Fin n // j ≠ i} ↦
          |⟪Matrix.frameCol W i, Matrix.frameCol W j.1⟫_ℝ|)} := by
    ext W; simp [kDiagDom_lt_iff_exists_topKSum_ge hk1 hkn]
  rw [heq]
  refine MeasurableSet.iUnion fun i ↦ ?_
  have h1 : Measurable (fun W : Matrix (Fin d) (Fin n) ℝ ↦ ‖Matrix.frameCol W i‖ ^ 2) :=
    ((measurable_frameCol i).norm).pow_const 2
  have h2 : Measurable (fun W : Matrix (Fin d) (Fin n) ℝ ↦
      topKSum (k - 1) (fun j : {j : Fin n // j ≠ i} ↦
        |⟪Matrix.frameCol W i, Matrix.frameCol W j.1⟫_ℝ|)) :=
    (measurable_topKSum (k - 1)).comp (measurable_pi_iff.mpr fun j ↦
      continuous_abs.measurable.comp
        (Continuous.measurable2 continuous_inner (measurable_frameCol i) (measurable_frameCol j.1)))
  exact measurableSet_le h1 h2

/-- Two-sided subgaussian tail bound `ℙ(|Z| ≥ t) ≤ 2 exp(-t² / 2)` for `Z ~ N(0, 1)` and
`0 ≤ t`. -/
theorem gaussianReal_abs_ge_le {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal 0 1).real {x : ℝ | t ≤ |x|} ≤ 2 * Real.exp (-t ^ 2 / 2) := by
  have hsubG : HasSubgaussianMGF (id : ℝ → ℝ) 1 (gaussianReal 0 1) :=
    { integrable_exp_mul := integrable_exp_mul_gaussianReal
      mgf_le := fun s ↦ by simp [mgf_id_gaussianReal] }
  have hpos := hsubG.measure_ge_le ht
  have hneg := hsubG.neg.measure_ge_le ht
  simp only [NNReal.coe_one, mul_one, id_eq, Pi.neg_apply] at hpos hneg
  have hset : {x : ℝ | t ≤ |x|} = {x : ℝ | t ≤ x} ∪ {x : ℝ | t ≤ -x} := by
    ext x; simp [le_abs]
  rw [hset]
  exact (measureReal_union_le _ _).trans (by linarith)

end GaussianColumns

end Papers.arxiv_2608_27540
