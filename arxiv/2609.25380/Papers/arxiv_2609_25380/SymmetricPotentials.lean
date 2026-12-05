module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Eichelsbacher, "Stein Solution
   Factors via Mills Ratios: Affine Birth Rates and Symmetric Potential Distributions",
   arXiv:2609.25380 (v1), https://arxiv.org/abs/2609.25380. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25380.ContinuousFactors
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Separating Potential Examples: Sextic and Log-Cosh Distributions

Formalization under standard Lean axioms of the two structural separating examples in Section 7
of Peter Eichelsbacher, *Stein Solution Factors via Mills Ratios: Affine Birth Rates and
Symmetric Potential Distributions* (`arXiv:2609.25380v1`), re-exporting
`Papers.«arxiv-2609.25380».ContinuousFactors`:

1. **Sextic polynomial potential (`ex:V3-fail`)**: `V(x) = x ^ 2 / 2 - x ^ 4 / 4 + x ^ 6 / 6`
   satisfies `(V1)`--`(V2)` with strictly positive second derivative `V''(x) > 0` everywhere, yet
   `2 * (V''(1 / √2)) ^ 2 - V'(1 / √2) * V'''(1 / √2) = -3 / 8 < 0`, refuting `(V3)`.
2. **Hyperbolic secant / `log cosh` potential (`ex:OC-fail`)**: `V(x) = log (cosh x)` satisfies
   `(V1)`--`(V3)` strictly with `p_V(x) = (π * cosh x)⁻¹` and
   `F_V(x) = 1 / 2 + π⁻¹ * arctan (sinh x)`, yet its envelope tends to `1 > π / 4 = (4 * p_V(0))⁻¹`
   at infinity, so `C_K(V) > (4 * p_V(0))⁻¹` and `(OC)` fails.

## Main declarations

* `Papers.«arxiv-2609.25380».sexticCounterexamplePotential`,
  `Papers.«arxiv-2609.25380».isSymmetricPotential_sexticCounterexample`,
  `Papers.«arxiv-2609.25380».isConvexUnimodalPotential_sexticCounterexample`,
  `Papers.«arxiv-2609.25380».sexticCounterexample_second_deriv_pos`,
  `Papers.«arxiv-2609.25380».sexticCounterexample_reciprocal_drift_at_inv_sqrt_two`,
  `Papers.«arxiv-2609.25380».not_isReciprocalDriftConvexPotential_sexticCounterexample`: sextic
  example separating strict convexity from `(V3)`.
* `Papers.«arxiv-2609.25380».logCoshPotential`,
  `Papers.«arxiv-2609.25380».isSymmetricPotential_logCosh`,
  `Papers.«arxiv-2609.25380».isConvexUnimodalPotential_logCosh`,
  `Papers.«arxiv-2609.25380».isReciprocalDriftConvexPotential_logCosh`,
  `Papers.«arxiv-2609.25380».logCosh_second_deriv_pos`,
  `Papers.«arxiv-2609.25380».logCosh_reciprocal_drift_pos`,
  `Papers.«arxiv-2609.25380».symmetricPotentialNorm_logCosh`,
  `Papers.«arxiv-2609.25380».symmetricPotentialPDF_logCosh`,
  `Papers.«arxiv-2609.25380».symmetricPotentialPDF_logCosh_zero`,
  `Papers.«arxiv-2609.25380».symmetricPotentialCDF_logCosh`,
  `Papers.«arxiv-2609.25380».tendsto_symmetricPotentialEnvelope_logCosh`,
  `Papers.«arxiv-2609.25380».inv_four_mul_pdf_zero_lt_kolmogorovFactor_logCosh`,
  `Papers.«arxiv-2609.25380».not_hasOneCrossingPotential_logCosh`: `log cosh` example separating
  `(V1)`--`(V3)` from origin optimality and `(OC)`.

## Source correspondence

Formalizes Section 7 (`\label{sec:assumptions}`, Example `ex:V3-fail` and Example `ex:OC-fail`)
in `MillsBirthDeath_Symmetric.tex`.

-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2609_25380

/-! ### Separating Counterexamples: Sextic Potential and Log-Cosh Potential -/

section SeparatingExamples

/-- Sextic polynomial potential `V(x) = x^2 / 2 - x^4 / 4 + x^6 / 6` separating strict
convexity from reciprocal-drift convexity. -/
def sexticCounterexamplePotential (x : ℝ) : ℝ :=
  x ^ 2 / 2 - x ^ 4 / 4 + x ^ 6 / 6

/-- Definitional equation for `sexticCounterexamplePotential`. -/
theorem sexticCounterexamplePotential_def :
    sexticCounterexamplePotential = fun x : ℝ ↦ x ^ 2 / 2 - x ^ 4 / 4 + x ^ 6 / 6 :=
  rfl

/-- Pointwise evaluation of `sexticCounterexamplePotential`. -/
@[simp, grind =] theorem sexticCounterexamplePotential_apply (x : ℝ) :
    sexticCounterexamplePotential x = x ^ 2 / 2 - x ^ 4 / 4 + x ^ 6 / 6 :=
  rfl

private lemma hasDerivAt_sexticCounterexample (x : ℝ) :
    HasDerivAt sexticCounterexamplePotential (x - x ^ 3 + x ^ 5) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
    simpa using (hasDerivAt_pow 2 x).div_const 2
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 4 / 4) (x ^ 3) x := by
    simpa using (hasDerivAt_pow 4 x).div_const 4
  have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 6 / 6) (x ^ 5) x := by
    simpa using (hasDerivAt_pow 6 x).div_const 6
  refine ((h1.sub h2).add h3).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
  simp [sexticCounterexamplePotential_apply]

private lemma deriv_sexticCounterexample :
    deriv sexticCounterexamplePotential = fun x : ℝ ↦ x - x ^ 3 + x ^ 5 :=
  funext fun x ↦ (hasDerivAt_sexticCounterexample x).deriv

private lemma hasDerivAt_deriv_sexticCounterexample (x : ℝ) :
    HasDerivAt (deriv sexticCounterexamplePotential) (1 - 3 * x ^ 2 + 5 * x ^ 4) x := by
  rw [deriv_sexticCounterexample]
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) x := by
    simpa using hasDerivAt_pow 3 x
  have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 5) (5 * x ^ 4) x := by
    simpa using hasDerivAt_pow 5 x
  exact ((hasDerivAt_id x).sub h2).add h3

private lemma second_deriv_sexticCounterexample :
    deriv (deriv sexticCounterexamplePotential) = fun x : ℝ ↦ 1 - 3 * x ^ 2 + 5 * x ^ 4 :=
  funext fun x ↦ (hasDerivAt_deriv_sexticCounterexample x).deriv

private lemma hasDerivAt_second_deriv_sexticCounterexample (x : ℝ) :
    HasDerivAt (deriv (deriv sexticCounterexamplePotential)) (-6 * x + 20 * x ^ 3) x := by
  rw [second_deriv_sexticCounterexample]
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) - 3 * t ^ 2) (-6 * x) x :=
    ((hasDerivAt_pow 2 x).const_mul 3).const_sub 1 |>.congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ ↦ 5 * t ^ 4) (20 * x ^ 3) x :=
    ((hasDerivAt_pow 4 x).const_mul 5).congr_deriv (by ring)
  exact h1.add h2

private lemma third_deriv_sexticCounterexample :
    deriv (deriv (deriv sexticCounterexamplePotential)) = fun x : ℝ ↦ -6 * x + 20 * x ^ 3 :=
  funext fun x ↦ (hasDerivAt_second_deriv_sexticCounterexample x).deriv

/-- `sexticCounterexamplePotential` satisfies `IsSymmetricPotential`. -/
instance isSymmetricPotential_sexticCounterexample :
    IsSymmetricPotential sexticCounterexamplePotential where
  contDiff_two := by
    have h : ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 2 / 2 - x ^ 4 / 4 + x ^ 6 / 6) :=
      (((contDiff_id.pow 2).div_const 2).sub ((contDiff_id.pow 4).div_const 4)).add
        ((contDiff_id.pow 6).div_const 6)
    simpa [sexticCounterexamplePotential_def] using h
  contDiffOn_three := by
    have h : ContDiff ℝ 3 (fun x : ℝ ↦ x ^ 2 / 2 - x ^ 4 / 4 + x ^ 6 / 6) :=
      (((contDiff_id.pow 2).div_const 2).sub ((contDiff_id.pow 4).div_const 4)).add
        ((contDiff_id.pow 6).div_const 6)
    simpa [sexticCounterexamplePotential_def] using h.contDiffOn
  even x := by
    rw [sexticCounterexamplePotential_apply, sexticCounterexamplePotential_apply]
    ring
  map_zero := by norm_num [sexticCounterexamplePotential_apply]
  integrable_exp_neg := by
    have hdom : Integrable (fun x : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * x ^ 2)) volume :=
      integrable_exp_neg_mul_sq (b := (1 / 4 : ℝ)) (by norm_num)
    have hcont : Continuous (fun x : ℝ ↦ Real.exp (-sexticCounterexamplePotential x)) := by
      have hV : Continuous sexticCounterexamplePotential := by
        rw [sexticCounterexamplePotential_def]
        fun_prop
      exact Real.continuous_exp.comp hV.neg
    refine hdom.mono hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr ?_
    rw [sexticCounterexamplePotential_apply]
    have hsq1 : 0 ≤ (x * (x ^ 2 - 3 / 4)) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ x ^ 2 := sq_nonneg x
    linarith

/-- `sexticCounterexamplePotential` satisfies `IsConvexUnimodalPotential`. -/
instance isConvexUnimodalPotential_sexticCounterexample :
    IsConvexUnimodalPotential sexticCounterexamplePotential where
  deriv_pos_of_pos x hx := by
    rw [deriv_sexticCounterexample]
    dsimp only
    have hfac : x - x ^ 3 + x ^ 5 = x * ((1 - x ^ 2) ^ 2 + x ^ 2) := by ring
    rw [hfac]
    have hpos : 0 < (1 - x ^ 2) ^ 2 + x ^ 2 := by positivity
    exact mul_pos hx hpos
  second_deriv_nonneg x := by
    rw [second_deriv_sexticCounterexample]
    dsimp only
    have hsq1 : 0 ≤ (1 - 3 / 2 * x ^ 2) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (x ^ 2) ^ 2 := sq_nonneg _
    linarith

/-- Strict convexity `0 < V''(x)` everywhere on `ℝ` for `sexticCounterexamplePotential`. -/
theorem sexticCounterexample_second_deriv_pos (x : ℝ) :
    0 < deriv (deriv sexticCounterexamplePotential) x := by
  rw [second_deriv_sexticCounterexample]
  dsimp only
  have hid : 1 - 3 * x ^ 2 + 5 * x ^ 4 =
      (1 - 3 / 2 * x ^ 2) ^ 2 + 11 / 4 * (x ^ 2) ^ 2 := by
    ring
  rw [hid]
  by_cases hx : x = 0
  · subst hx; norm_num
  · have hpos : 0 < 11 / 4 * (x ^ 2) ^ 2 := by positivity
    linarith [sq_nonneg (1 - 3 / 2 * x ^ 2)]

/-- Exact evaluation `2 * (V''(1 / √2))^2 - V'(1 / √2) * V'''(1 / √2) = -3 / 8` for
`sexticCounterexamplePotential`. -/
theorem sexticCounterexample_reciprocal_drift_at_inv_sqrt_two :
    2 * (deriv (deriv sexticCounterexamplePotential) (1 / √2)) ^ 2 -
      deriv sexticCounterexamplePotential (1 / √2) *
        deriv (deriv (deriv sexticCounterexamplePotential)) (1 / √2) = -3 / 8 := by
  rw [third_deriv_sexticCounterexample, second_deriv_sexticCounterexample,
    deriv_sexticCounterexample]
  dsimp only
  set x : ℝ := 1 / √2
  have hx2 : x ^ 2 = 1 / 2 := by
    dsimp only [x]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hpoly :
      2 * (1 - 3 * x ^ 2 + 5 * x ^ 4) ^ 2 - (x - x ^ 3 + x ^ 5) * (-6 * x + 20 * x ^ 3) =
        2 * (1 - 3 * x ^ 2 + 5 * (x ^ 2) ^ 2) ^ 2 -
          x ^ 2 * (1 - x ^ 2 + (x ^ 2) ^ 2) * (-6 + 20 * x ^ 2) := by
    ring
  rw [hpoly, hx2]
  norm_num

/-- `sexticCounterexamplePotential` fails `IsReciprocalDriftConvexPotential`. -/
theorem not_isReciprocalDriftConvexPotential_sexticCounterexample :
    ¬ IsReciprocalDriftConvexPotential sexticCounterexamplePotential := by
  intro h
  have hne : (1 / √2 : ℝ) ≠ 0 := by positivity
  have h0 := h.reciprocal_drift_convex (1 / √2) hne
  rw [sexticCounterexample_reciprocal_drift_at_inv_sqrt_two] at h0
  norm_num at h0

/-- Log-cosh potential `V(x) = Real.log (Real.cosh x)` satisfying `(V1)`--`(V3)` while failing
the one-crossing condition. -/
def logCoshPotential (x : ℝ) : ℝ :=
  Real.log (Real.cosh x)

/-- Definitional equation for `logCoshPotential`. -/
theorem logCoshPotential_def :
    logCoshPotential = fun x : ℝ ↦ Real.log (Real.cosh x) :=
  rfl

/-- Pointwise evaluation of `logCoshPotential`. -/
@[simp, grind =] theorem logCoshPotential_apply (x : ℝ) :
    logCoshPotential x = Real.log (Real.cosh x) :=
  rfl

private lemma sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)
  have h2 : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  linarith

private lemma hasDerivAt_logCosh (x : ℝ) :
    HasDerivAt logCoshPotential (Real.sinh x / Real.cosh x) x := by
  have hd := (Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne'
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
  rw [logCoshPotential_apply]

private lemma deriv_logCosh :
    deriv logCoshPotential = fun x : ℝ ↦ Real.sinh x / Real.cosh x :=
  funext fun x ↦ (hasDerivAt_logCosh x).deriv

private lemma hasDerivAt_deriv_logCosh (x : ℝ) :
    HasDerivAt (deriv logCoshPotential) ((Real.cosh x)⁻¹ ^ 2) x := by
  rw [deriv_logCosh]
  have hc_ne : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  refine ((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc_ne).congr_deriv ?_
  have hid : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
  field_simp [hc_ne]
  linear_combination hid

private lemma second_deriv_logCosh :
    deriv (deriv logCoshPotential) = fun x : ℝ ↦ (Real.cosh x)⁻¹ ^ 2 :=
  funext fun x ↦ (hasDerivAt_deriv_logCosh x).deriv

private lemma hasDerivAt_second_deriv_logCosh (x : ℝ) :
    HasDerivAt (deriv (deriv logCoshPotential)) (-2 * Real.sinh x / Real.cosh x ^ 3) x := by
  rw [second_deriv_logCosh]
  have hc_ne : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have heq : (fun t : ℝ ↦ (Real.cosh t)⁻¹ ^ 2) = fun t : ℝ ↦ (Real.cosh t ^ 2)⁻¹ := by
    ext t
    rw [inv_pow]
  rw [heq]
  refine (((Real.hasDerivAt_cosh x).pow 2).inv (pow_ne_zero 2 hc_ne)).congr_deriv ?_
  field_simp [hc_ne]
  simp only [Pi.pow_apply]
  ring

private lemma third_deriv_logCosh :
    deriv (deriv (deriv logCoshPotential)) = fun x : ℝ ↦ -2 * Real.sinh x / Real.cosh x ^ 3 :=
  funext fun x ↦ (hasDerivAt_second_deriv_logCosh x).deriv

private lemma exp_neg_logCosh (x : ℝ) :
    Real.exp (-logCoshPotential x) = (Real.cosh x)⁻¹ := by
  rw [logCoshPotential_apply, Real.exp_neg, Real.exp_log (Real.cosh_pos x)]

/-- `logCoshPotential` satisfies `IsSymmetricPotential`. -/
instance isSymmetricPotential_logCosh : IsSymmetricPotential logCoshPotential where
  contDiff_two := by
    have h : ContDiff ℝ ⊤ (fun x : ℝ ↦ Real.log (Real.cosh x)) :=
      Real.contDiff_cosh.log fun x ↦ (Real.cosh_pos x).ne'
    simpa [logCoshPotential_def] using h.of_le (by norm_num)
  contDiffOn_three := by
    have h : ContDiff ℝ ⊤ (fun x : ℝ ↦ Real.log (Real.cosh x)) :=
      Real.contDiff_cosh.log fun x ↦ (Real.cosh_pos x).ne'
    simpa [logCoshPotential_def] using (h.of_le (by norm_num)).contDiffOn
  even x := by simp [logCoshPotential_apply, Real.cosh_neg]
  map_zero := by simp [logCoshPotential_apply]
  integrable_exp_neg := by
    have heq : (fun x : ℝ ↦ Real.exp (-logCoshPotential x)) = fun x : ℝ ↦ (Real.cosh x)⁻¹ :=
      funext exp_neg_logCosh
    rw [heq]
    have hcont : Continuous (fun x : ℝ ↦ (Real.cosh x)⁻¹) :=
      Real.continuous_cosh.inv₀ fun x ↦ (Real.cosh_pos x).ne'
    have hpos_int : IntegrableOn (fun x : ℝ ↦ (Real.cosh x)⁻¹) (Set.Ioi 0) volume := by
      have hdom : IntegrableOn (fun x : ℝ ↦ 2 * Real.exp (-x)) (Set.Ioi 0) volume :=
        (integrableOn_exp_neg_Ioi 0).const_mul 2
      refine hdom.mono' hcont.aestronglyMeasurable.restrict (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.cosh_pos x).le)]
      have hc : Real.cosh x = (Real.exp x + Real.exp (-x)) / 2 := Real.cosh_eq x
      have hle : Real.exp x ≤ Real.exp x + Real.exp (-x) :=
        le_add_of_nonneg_right (Real.exp_pos _).le
      rw [hc, inv_div]
      calc
        2 / (Real.exp x + Real.exp (-x)) ≤ 2 / Real.exp x :=
          div_le_div_of_nonneg_left two_pos.le (Real.exp_pos x) hle
        _ = 2 * Real.exp (-x) := by rw [Real.exp_neg, div_eq_mul_inv]
    have hneg_int : IntegrableOn (fun x : ℝ ↦ (Real.cosh x)⁻¹) (Set.Iic 0) volume := by
      have hdom : IntegrableOn (fun x : ℝ ↦ 2 * Real.exp x) (Set.Iic 0) volume :=
        (integrableOn_exp_Iic 0).const_mul 2
      refine hdom.mono' hcont.aestronglyMeasurable.restrict (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.cosh_pos x).le)]
      have hc : Real.cosh x = (Real.exp x + Real.exp (-x)) / 2 := Real.cosh_eq x
      have hle : Real.exp (-x) ≤ Real.exp x + Real.exp (-x) :=
        le_add_of_nonneg_left (Real.exp_pos _).le
      rw [hc, inv_div]
      calc
        2 / (Real.exp x + Real.exp (-x)) ≤ 2 / Real.exp (-x) :=
          div_le_div_of_nonneg_left two_pos.le (Real.exp_pos (-x)) hle
        _ = 2 * Real.exp x := by rw [Real.exp_neg, div_eq_mul_inv, inv_inv]
    have hunion := hneg_int.union hpos_int
    rw [Set.Iic_union_Ioi, integrableOn_univ] at hunion
    exact hunion

/-- `logCoshPotential` satisfies `IsConvexUnimodalPotential`. -/
instance isConvexUnimodalPotential_logCosh : IsConvexUnimodalPotential logCoshPotential where
  deriv_pos_of_pos x hx := by
    rw [deriv_logCosh]
    exact div_pos (sinh_pos_of_pos hx) (Real.cosh_pos x)
  second_deriv_nonneg x := by
    rw [second_deriv_logCosh]
    exact sq_nonneg _

/-- `logCoshPotential` satisfies `IsReciprocalDriftConvexPotential`. -/
instance isReciprocalDriftConvexPotential_logCosh :
    IsReciprocalDriftConvexPotential logCoshPotential where
  reciprocal_drift_convex x _ := by
    rw [third_deriv_logCosh, second_deriv_logCosh, deriv_logCosh]
    dsimp only
    have heq :
        2 * ((Real.cosh x)⁻¹ ^ 2) ^ 2 -
          (Real.sinh x / Real.cosh x) * (-2 * Real.sinh x / Real.cosh x ^ 3) =
        2 * ((Real.cosh x)⁻¹ ^ 2) ^ 2 + 2 * (Real.sinh x / Real.cosh x ^ 2) ^ 2 := by
      ring
    rw [heq]
    positivity

/-- Strict convexity `0 < V''(x)` everywhere on `ℝ` for `logCoshPotential`. -/
theorem logCosh_second_deriv_pos (x : ℝ) :
    0 < deriv (deriv logCoshPotential) x := by
  rw [second_deriv_logCosh]
  exact pow_pos (inv_pos.mpr (Real.cosh_pos x)) 2

/-- Strict reciprocal-drift convexity `0 < 2 * (V''(x)) ^ 2 - V'(x) * V'''(x)` everywhere on `ℝ`
for `logCoshPotential`. -/
theorem logCosh_reciprocal_drift_pos (x : ℝ) :
    0 < 2 * (deriv (deriv logCoshPotential) x) ^ 2 -
      deriv logCoshPotential x * deriv (deriv (deriv logCoshPotential)) x := by
  rw [third_deriv_logCosh, second_deriv_logCosh, deriv_logCosh]
  dsimp only
  have hc_pos : 0 < Real.cosh x := Real.cosh_pos x
  have hid : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
  have heq :
      2 * ((Real.cosh x)⁻¹ ^ 2) ^ 2 -
        (Real.sinh x / Real.cosh x) * (-2 * Real.sinh x / Real.cosh x ^ 3) =
      2 * (Real.cosh x)⁻¹ ^ 2 := by
    field_simp [hc_pos.ne']
    linear_combination -hid
  rw [heq]
  positivity

private lemma hasDerivAt_two_mul_arctan_exp (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 2 * Real.arctan (Real.exp t)) (Real.exp (-logCoshPotential x)) x := by
  rw [exp_neg_logCosh]
  refine ((Real.hasDerivAt_exp x).arctan.const_mul 2).congr_deriv ?_
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hcosh : Real.cosh x = (Real.exp x ^ 2 + 1) / (2 * Real.exp x) := by
    rw [Real.cosh_eq, Real.exp_neg]
    field_simp [hexp_pos.ne']
  rw [hcosh]
  have h1 : 1 + Real.exp x ^ 2 ≠ 0 := by positivity
  field_simp [hexp_pos.ne', h1]
  ring

/-- Exact normalizing constant `Z_V = π` for `logCoshPotential`. -/
theorem symmetricPotentialNorm_logCosh : symmetricPotentialNorm logCoshPotential = π := by
  rw [symmetricPotentialNorm_def]
  have hInt : Integrable (fun x : ℝ ↦ Real.exp (-logCoshPotential x)) volume :=
    isSymmetricPotential_logCosh.integrable_exp_neg
  have ha : Tendsto (fun n : ℕ ↦ -(n : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hlim1 : Tendsto (fun n : ℕ ↦
      ∫ x in (-(n : ℝ))..(n : ℝ), Real.exp (-logCoshPotential x))
      atTop (𝓝 (∫ x : ℝ, Real.exp (-logCoshPotential x))) :=
    intervalIntegral_tendsto_integral hInt ha hb
  have hcont : Continuous (fun x : ℝ ↦ Real.exp (-logCoshPotential x)) := by
    have heq : (fun x : ℝ ↦ Real.exp (-logCoshPotential x)) = fun x : ℝ ↦ (Real.cosh x)⁻¹ :=
      funext exp_neg_logCosh
    rw [heq]
    exact Real.continuous_cosh.inv₀ fun x ↦ (Real.cosh_pos x).ne'
  have heval : (fun n : ℕ ↦ ∫ x in (-(n : ℝ))..(n : ℝ), Real.exp (-logCoshPotential x)) =
      fun n : ℕ ↦ 2 * Real.arctan (Real.exp (n : ℝ)) - 2 * Real.arctan (Real.exp (-(n : ℝ))) := by
    ext n
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_two_mul_arctan_exp t) (hcont.intervalIntegrable _ _)
  have htop : Tendsto (fun n : ℕ ↦ 2 * Real.arctan (Real.exp (n : ℝ))) atTop (𝓝 π) := by
    have h := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (Real.tendsto_exp_atTop.comp hb)).const_mul 2
    simpa only [Function.comp_def, mul_div_cancel₀ _ (two_ne_zero' ℝ)] using h
  have hbot : Tendsto (fun n : ℕ ↦ 2 * Real.arctan (Real.exp (-(n : ℝ)))) atTop (𝓝 0) := by
    have h := ((Real.continuous_arctan.tendsto 0).comp
      (Real.tendsto_exp_atBot.comp ha)).const_mul 2
    simpa only [Function.comp_def, Real.arctan_zero, mul_zero] using h
  have hlim2 : Tendsto (fun n : ℕ ↦
      ∫ x in (-(n : ℝ))..(n : ℝ), Real.exp (-logCoshPotential x)) atTop (𝓝 π) := by
    rw [heval]
    simpa only [sub_zero] using htop.sub hbot
  exact tendsto_nhds_unique hlim1 hlim2

/-- Exact probability density `p_V(x) = (π * cosh x)⁻¹` for `logCoshPotential`. -/
theorem symmetricPotentialPDF_logCosh (x : ℝ) :
    symmetricPotentialPDF logCoshPotential x = (π * Real.cosh x)⁻¹ := by
  rw [symmetricPotentialPDF_apply, symmetricPotentialNorm_logCosh, exp_neg_logCosh, mul_inv]

/-- Median probability density `p_V(0) = π⁻¹` for `logCoshPotential`. -/
theorem symmetricPotentialPDF_logCosh_zero :
    symmetricPotentialPDF logCoshPotential 0 = π⁻¹ := by
  rw [symmetricPotentialPDF_logCosh, Real.cosh_zero, mul_one]

private lemma hasDerivAt_half_add_inv_pi_mul_arctan_sinh (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 / 2 + π⁻¹ * Real.arctan (Real.sinh t))
      (symmetricPotentialPDF logCoshPotential x) x := by
  rw [symmetricPotentialPDF_logCosh]
  refine (((Real.hasDerivAt_sinh x).arctan.const_mul π⁻¹).const_add (1 / 2)).congr_deriv ?_
  have hid : 1 + Real.sinh x ^ 2 = Real.cosh x ^ 2 := by
    linear_combination -(Real.cosh_sq_sub_sinh_sq x)
  rw [hid]
  have hpi_ne : π ≠ 0 := Real.pi_ne_zero
  have hc_ne : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  field_simp [hpi_ne, hc_ne]

/-- Exact cumulative distribution function `F_V(x) = 1 / 2 + π⁻¹ * arctan (sinh x)` for
`logCoshPotential`. -/
theorem symmetricPotentialCDF_logCosh (x : ℝ) :
    symmetricPotentialCDF logCoshPotential x = 1 / 2 + π⁻¹ * Real.arctan (Real.sinh x) := by
  rw [symmetricPotentialCDF_apply]
  have hp_int : Integrable (symmetricPotentialPDF logCoshPotential) volume :=
    integrable_symmetricPotentialPDF isSymmetricPotential_logCosh.integrable_exp_neg
  have ha : Tendsto (fun n : ℕ ↦ -(n : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hlim1 : Tendsto (fun n : ℕ ↦
      ∫ t in (-(n : ℝ))..x, symmetricPotentialPDF logCoshPotential t)
      atTop (𝓝 (∫ t in Set.Iic x, symmetricPotentialPDF logCoshPotential t)) :=
    intervalIntegral_tendsto_integral_Iic x hp_int.integrableOn ha
  have hp_cont : Continuous (symmetricPotentialPDF logCoshPotential) := by
    have heq : symmetricPotentialPDF logCoshPotential = fun t : ℝ ↦ (π * Real.cosh t)⁻¹ :=
      funext symmetricPotentialPDF_logCosh
    rw [heq]
    exact (continuous_const.mul Real.continuous_cosh).inv₀ fun t ↦
      mul_ne_zero Real.pi_ne_zero (Real.cosh_pos t).ne'
  have heval : (fun n : ℕ ↦ ∫ t in (-(n : ℝ))..x, symmetricPotentialPDF logCoshPotential t) =
      fun n : ℕ ↦ (1 / 2 + π⁻¹ * Real.arctan (Real.sinh x)) -
        (1 / 2 + π⁻¹ * Real.arctan (Real.sinh (-(n : ℝ)))) := by
    ext n
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_half_add_inv_pi_mul_arctan_sinh t) (hp_cont.intervalIntegrable _ _)
  have hsinh_bot : Tendsto (fun n : ℕ ↦ Real.sinh (-(n : ℝ))) atTop atBot := by
    have hle : ∀ᶠ n : ℕ in atTop, Real.sinh (-(n : ℝ)) ≤ (-1 / 4 : ℝ) * Real.exp (n : ℝ) := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hexp_le : Real.exp (-(n : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg n))
      have hexp_ge : 2 ≤ Real.exp (n : ℝ) := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        exact h1.trans (Real.exp_le_exp.mpr hn1)
      rw [Real.sinh_eq, neg_neg]
      linarith
    have hbot_exp : Tendsto (fun n : ℕ ↦ (-1 / 4 : ℝ) * Real.exp (n : ℝ)) atTop atBot :=
      (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop_of_neg
        (by norm_num)
    exact tendsto_atBot_mono' atTop hle hbot_exp
  have hbot : Tendsto (fun n : ℕ ↦ 1 / 2 + π⁻¹ * Real.arctan (Real.sinh (-(n : ℝ))))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.arctan (Real.sinh (-(n : ℝ)))) atTop (𝓝 (-(π / 2))) :=
      (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hsinh_bot
    have h2 : Tendsto (fun n : ℕ ↦ 1 / 2 + π⁻¹ * Real.arctan (Real.sinh (-(n : ℝ))))
        atTop (𝓝 (1 / 2 + π⁻¹ * (-(π / 2)))) :=
      tendsto_const_nhds.add (h1.const_mul π⁻¹)
    have hzero : (1 / 2 : ℝ) + π⁻¹ * (-(π / 2)) = 0 := by
      field_simp [Real.pi_ne_zero]
      ring
    rwa [hzero] at h2
  have hlim2 : Tendsto (fun n : ℕ ↦
      ∫ t in (-(n : ℝ))..x, symmetricPotentialPDF logCoshPotential t)
      atTop (𝓝 (1 / 2 + π⁻¹ * Real.arctan (Real.sinh x))) := by
    rw [heval]
    simpa only [sub_zero] using tendsto_const_nhds.sub hbot
  exact tendsto_nhds_unique hlim1 hlim2

/-- Tail envelope limit `F_V(x) * (1 - F_V(x)) / p_V(x) → 1` as `x → +∞` for
`logCoshPotential`. -/
theorem tendsto_symmetricPotentialEnvelope_logCosh :
    Tendsto (symmetricPotentialEnvelope logCoshPotential) atTop (𝓝 1) := by
  have hF : Tendsto (symmetricPotentialCDF logCoshPotential) atTop (𝓝 1) :=
    tendsto_symmetricPotentialCDF_atTop isSymmetricPotential_logCosh.integrable_exp_neg
  have hgr : Tendsto (fun x : ℝ ↦
      deriv logCoshPotential x * symmetricPotentialUpperMills logCoshPotential x) atTop (𝓝 1) :=
    tendsto_deriv_mul_symmetricPotentialUpperMills_atTop
  have hcoth : Tendsto (fun x : ℝ ↦ Real.cosh x / Real.sinh x) atTop (𝓝 1) := by
    have hev : (fun x : ℝ ↦ (1 + Real.exp (-2 * x)) / (1 - Real.exp (-2 * x))) =ᶠ[atTop]
        fun x : ℝ ↦ Real.cosh x / Real.sinh x := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hexp_ne : Real.exp x ≠ 0 := Real.exp_ne_zero x
      rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
      have h2x : Real.exp (-2 * x) = (Real.exp x)⁻¹ * (Real.exp x)⁻¹ := by
        rw [show -2 * x = (-x) + (-x) by ring, Real.exp_add, Real.exp_neg]
      rw [h2x]
      have hden : 1 - (Real.exp x)⁻¹ * (Real.exp x)⁻¹ ≠ 0 := by
        have hlt : (Real.exp x)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr hx)
        nlinarith [inv_pos.mpr (Real.exp_pos x)]
      field_simp [hexp_ne, hden]
    have hexp2 : Tendsto (fun x : ℝ ↦ Real.exp (-2 * x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    have hlim : Tendsto (fun x : ℝ ↦ (1 + Real.exp (-2 * x)) / (1 - Real.exp (-2 * x)))
        atTop (𝓝 ((1 + 0) / (1 - 0))) :=
      (tendsto_const_nhds.add hexp2).div (tendsto_const_nhds.sub hexp2) (by norm_num)
    rw [add_zero, sub_zero, div_one] at hlim
    exact hlim.congr' hev
  have hev_env : (fun x : ℝ ↦ symmetricPotentialCDF logCoshPotential x *
      (deriv logCoshPotential x * symmetricPotentialUpperMills logCoshPotential x) *
      (Real.cosh x / Real.sinh x)) =ᶠ[atTop]
      symmetricPotentialEnvelope logCoshPotential := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hsinh_ne : Real.sinh x ≠ 0 := (sinh_pos_of_pos hx).ne'
    have hp_ne : symmetricPotentialPDF logCoshPotential x ≠ 0 :=
      (symmetricPotentialPDF_pos isSymmetricPotential_logCosh.integrable_exp_neg x).ne'
    rw [symmetricPotentialEnvelope_apply,
      symmetricPotentialUpperMills_eq isSymmetricPotential_logCosh.even
        isSymmetricPotential_logCosh.integrable_exp_neg x,
      deriv_logCosh]
    field_simp [hsinh_ne, hp_ne]
  have hprod : Tendsto (fun x : ℝ ↦ symmetricPotentialCDF logCoshPotential x *
      (deriv logCoshPotential x * symmetricPotentialUpperMills logCoshPotential x) *
      (Real.cosh x / Real.sinh x)) atTop (𝓝 (1 * 1 * 1)) :=
    (hF.mul hgr).mul hcoth
  rw [one_mul, one_mul] at hprod
  exact hprod.congr' hev_env

/-- Strict separation `(4 * p_V(0))⁻¹ < C_K(V)` for `logCoshPotential`, since
`(4 * p_V(0))⁻¹ = π / 4 < 1 ≤ C_K(V)`. -/
theorem inv_four_mul_pdf_zero_lt_kolmogorovFactor_logCosh :
    (4 * symmetricPotentialPDF logCoshPotential 0)⁻¹ <
      symmetricPotentialKolmogorovFactor logCoshPotential := by
  have hbdd : BddAbove (Set.range (symmetricPotentialEnvelope logCoshPotential)) := by
    obtain ⟨M, hM⟩ := (tendsto_symmetricPotentialEnvelope_logCosh.eventually
      (eventually_le_nhds (by norm_num : (1 : ℝ) < 2))).exists_forall_of_atTop
    have hp_cont : Continuous (symmetricPotentialPDF logCoshPotential) := by
      have heq : symmetricPotentialPDF logCoshPotential = fun t : ℝ ↦ (π * Real.cosh t)⁻¹ :=
        funext symmetricPotentialPDF_logCosh
      rw [heq]
      exact (continuous_const.mul Real.continuous_cosh).inv₀ fun t ↦
        mul_ne_zero Real.pi_ne_zero (Real.cosh_pos t).ne'
    have hF_cont : Continuous (symmetricPotentialCDF logCoshPotential) :=
      continuous_symmetricPotentialCDF isSymmetricPotential_logCosh.integrable_exp_neg
    have henv_cont : Continuous (symmetricPotentialEnvelope logCoshPotential) := by
      have heq : symmetricPotentialEnvelope logCoshPotential = fun z : ℝ ↦
          symmetricPotentialCDF logCoshPotential z *
            (1 - symmetricPotentialCDF logCoshPotential z) /
            symmetricPotentialPDF logCoshPotential z :=
        funext (symmetricPotentialEnvelope_apply logCoshPotential)
      rw [heq]
      exact (hF_cont.mul (continuous_const.sub hF_cont)).div hp_cont fun t ↦
        (symmetricPotentialPDF_pos isSymmetricPotential_logCosh.integrable_exp_neg t).ne'
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := -max M 0) (b := max M 0)).bddAbove_image
      henv_cont.continuousOn
    refine ⟨max B 2, ?_⟩
    rintro _ ⟨x, rfl⟩
    have heven : symmetricPotentialEnvelope logCoshPotential (-x) =
        symmetricPotentialEnvelope logCoshPotential x := by
      rw [symmetricPotentialEnvelope_apply, symmetricPotentialEnvelope_apply,
        symmetricPotentialCDF_neg isSymmetricPotential_logCosh.even
          isSymmetricPotential_logCosh.integrable_exp_neg x,
        symmetricPotentialPDF_even isSymmetricPotential_logCosh.even x]
      ring
    rcases le_total (-max M 0) x with h1 | h1
    · rcases le_total x (max M 0) with h2 | h2
      · exact (hB ⟨x, ⟨h1, h2⟩, rfl⟩).trans (le_max_left _ _)
      · exact (hM x ((le_max_left M 0).trans h2)).trans (le_max_right _ _)
    · have hnx : M ≤ -x := by
        have h : max M 0 ≤ -x := le_neg.mpr h1
        exact (le_max_left M 0).trans h
      rw [← heven]
      exact (hM (-x) hnx).trans (le_max_right _ _)
  have hone_le : 1 ≤ symmetricPotentialKolmogorovFactor logCoshPotential := by
    rw [symmetricPotentialKolmogorovFactor_def]
    refine le_of_tendsto tendsto_symmetricPotentialEnvelope_logCosh
      (Eventually.of_forall fun x ↦ le_csSup hbdd ⟨x, rfl⟩)
  have hpi4 : (4 * symmetricPotentialPDF logCoshPotential 0)⁻¹ < 1 := by
    rw [symmetricPotentialPDF_logCosh_zero]
    have heq : (4 * π⁻¹)⁻¹ = π / 4 := by
      field_simp [Real.pi_ne_zero]
    rw [heq]
    linarith [Real.pi_lt_four]
  exact hpi4.trans_le hone_le

/-- `logCoshPotential` fails `HasOneCrossingPotential`. -/
theorem not_hasOneCrossingPotential_logCosh :
    ¬ HasOneCrossingPotential logCoshPotential := by
  intro hOC
  have heq : symmetricPotentialKolmogorovFactor logCoshPotential =
      (4 * symmetricPotentialPDF logCoshPotential 0)⁻¹ :=
    symmetricPotentialKolmogorovFactor_eq_of_oneCrossing
  linarith [inv_four_mul_pdf_zero_lt_kolmogorovFactor_logCosh]

end SeparatingExamples

end Papers.arxiv_2609_25380
