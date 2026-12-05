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

public import Papers.arxiv_2609_25380.ContinuousMills
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous Indicator Stein Factors, Variational Bound, and One-Crossing Optimality

Formalization under standard Lean axioms of the continuous indicator Stein-factor hierarchy,
variational Kolmogorov bound `B_V` and balancing threshold `a_V`, one-crossing optimality
`1 / (4 * p_V(0))`, integral crossing criterion, and standard Gaussian benchmark in Sections 1
and 6.2 of Peter Eichelsbacher, *Stein Solution Factors via Mills Ratios: Affine Birth Rates and
Symmetric Potential Distributions* (`arXiv:2609.25380v1`), re-exporting
`Papers.«arxiv-2609.25380».ContinuousMills`:

1. **Gaussian potential instances and non-tautology witnesses**: verification of
   `IsSymmetricPotential`, `IsConvexUnimodalPotential`, `IsReciprocalDriftConvexPotential`, and
   `HasOneCrossingPotential` on `V(x) = x ^ 2 / 2`, alongside zero-potential non-tautology checks.
2. **Basic indicator Stein factors and variational bound**: `‖f_z'‖_∞ ≤ 1`,
   `|V'(x) * f_z(x)| ≤ max (F_V(z)) (1 - F_V(z)) ≤ 1`, variational bound
   `symmetricPotentialBasicBound` (`B_V`), and existence/uniqueness of `a_V > 0` solving
   `exp (V a_V) * V'(a_V) = 4 * p_V(0)`.
3. **Sharp first-order factors and one-crossing optimality**: unit first-order suprema under
   `(V3)`, exact Kolmogorov factor `(4 * p_V(0))⁻¹` under `(OC)` (`thm:continuous-main`),
   necessary and sufficient integral crossing criterion (`eq:exact-sharp-condition`), and
   standard Gaussian evaluations (`√(2 * π) / 4` and `1`).

## Main declarations

* `Papers.«arxiv-2609.25380».isSymmetricPotential_half_sq`,
  `Papers.«arxiv-2609.25380».isConvexUnimodalPotential_half_sq`,
  `Papers.«arxiv-2609.25380».isReciprocalDriftConvexPotential_half_sq`,
  `Papers.«arxiv-2609.25380».hasOneCrossingPotential_half_sq`,
  `Papers.«arxiv-2609.25380».exists_isSymmetricPotential_hierarchy`: standard quadratic instances.
* `Papers.«arxiv-2609.25380».symmetricPotentialBasicBound`,
  `Papers.«arxiv-2609.25380».existsUnique_symmetricPotentialBasicBound_arg`,
  `Papers.«arxiv-2609.25380».continuous_stein_factors_basic`,
  `Papers.«arxiv-2609.25380».continuous_stein_factors_sharp_first_order`,
  `Papers.«arxiv-2609.25380».continuous_stein_factor_one_crossing`,
  `Papers.«arxiv-2609.25380».continuous_indicator_stein_factors`,
  `Papers.«arxiv-2609.25380».continuous_stein_factor_integral_crossing_iff`: Theorem
  `thm:continuous-main`, balancing threshold `eq:aV`, and integral crossing equivalence.
* `Papers.«arxiv-2609.25380».gaussian_half_sq_cdf_eq`,
  `Papers.«arxiv-2609.25380».gaussian_half_sq_indicator_stein_ode`,
  `Papers.«arxiv-2609.25380».gaussian_half_sq_stein_factors`: standard Gaussian Stein benchmark.

## Source correspondence

Formalizes Section 1 (`\label{eq:intro-normal-stein}`, `\label{eq:intro-normal-factors}`) and
Subsection 6.2 (Theorem `thm:continuous-main` with `\label{eq:basic-first-order}` through
`\label{eq:optimal-cont-factor}`, Remark `\label{eq:aV}`, and Remark `rem:OC-not-necessary`
with `\label{eq:exact-sharp-condition}`) in
`MillsBirthDeath_Symmetric.tex`.

-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2609_25380

/-! ### 5. Non-Degenerate Gaussian Potential Benchmark -/

section GaussianBenchmark

private lemma hasDerivAt_half_sq (x : ℝ) : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
  simpa using ((hasDerivAt_pow 2 x).div_const 2)

private lemma deriv_half_sq : deriv (fun t : ℝ ↦ t ^ 2 / 2) = id := by
  ext x; exact (hasDerivAt_half_sq x).deriv

/-- The standard quadratic potential `V(x) = x ^ 2 / 2` satisfies `IsSymmetricPotential`. -/
instance isSymmetricPotential_half_sq : IsSymmetricPotential (fun x : ℝ ↦ x ^ 2 / 2) where
  contDiff_two := (contDiff_id.pow 2).div_const (2 : ℝ)
  contDiffOn_three := ((contDiff_id.pow 2).div_const (2 : ℝ)).contDiffOn
  even := fun x ↦ by simp
  map_zero := by norm_num
  integrable_exp_neg := by
    have h : (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2))) =
        fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
      ext x; ring_nf
    rw [h]
    exact integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)

/-- The standard quadratic potential `V(x) = x ^ 2 / 2` satisfies `IsConvexUnimodalPotential`. -/
instance isConvexUnimodalPotential_half_sq :
    IsConvexUnimodalPotential (fun x : ℝ ↦ x ^ 2 / 2) where
  deriv_pos_of_pos x hx := by simpa [deriv_half_sq] using hx
  second_deriv_nonneg x := by simp [deriv_half_sq]

/-- The standard quadratic potential `V(x) = x ^ 2 / 2` satisfies
`IsReciprocalDriftConvexPotential`. -/
instance isReciprocalDriftConvexPotential_half_sq :
    IsReciprocalDriftConvexPotential (fun x : ℝ ↦ x ^ 2 / 2) where
  reciprocal_drift_convex x _ := by simp [deriv_half_sq]

/-- The standard quadratic potential `V(x) = x ^ 2 / 2` satisfies `HasOneCrossingPotential`. -/
instance hasOneCrossingPotential_half_sq :
    HasOneCrossingPotential (fun x : ℝ ↦ x ^ 2 / 2) := by
  let V : ℝ → ℝ := fun x ↦ x ^ 2 / 2
  have hV := isSymmetricPotential_half_sq
  have hC1 := hV.contDiff_one
  have hInt := hV.integrable_exp_neg
  let K := potentialCrossingFn V
  have hK_eq : ∀ x, K x = 4 * symmetricPotentialPDF V 0 * (2 * symmetricPotentialCDF V x - 1) - x :=
    fun x ↦ by simp [K, V]
  have hZ : symmetricPotentialNorm V = √(2 * π) := by
    rw [symmetricPotentialNorm_def]
    have hg := integral_gaussian (1 / 2 : ℝ)
    have hfun : (fun x : ℝ ↦ Real.exp (-V x)) = fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
      ext x; simp [V]; ring_nf
    rw [hfun, hg]
    congr 1
    field_simp
  have hp0 : symmetricPotentialPDF V 0 = (√(2 * π))⁻¹ := by
    rw [symmetricPotentialPDF_zero hV.map_zero, hZ]
  let c : ℝ := √(2 * Real.log (4 / π))
  have hpi4 : 1 < 4 / π := (one_lt_div Real.pi_pos).mpr Real.pi_lt_four
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (mul_pos two_pos (Real.log_pos hpi4))
  have hc_sq : c ^ 2 / 2 = Real.log (4 / π) := by
    rw [Real.sq_sqrt (mul_nonneg two_pos.le (Real.log_pos hpi4).le)]
    ring
  have hKd : ∀ x, HasDerivAt K (4 / π * Real.exp (-V x) - 1) x := by
    intro x
    have hdF := hasDerivAt_symmetricPotentialCDF hC1 hInt x
    have hd1 : HasDerivAt (fun y ↦ 4 * symmetricPotentialPDF V 0 *
        (2 * symmetricPotentialCDF V y - 1))
        (4 * symmetricPotentialPDF V 0 * (2 * symmetricPotentialPDF V x)) x :=
      ((hdF.const_mul 2).sub_const 1).const_mul _
    refine ((hd1.sub (hasDerivAt_id x)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp [K, V])).congr_deriv ?_
    rw [hp0, symmetricPotentialPDF_apply, hZ]
    have hsqrt_sq : (√(2 * π))⁻¹ * (√(2 * π))⁻¹ = (2 * π)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    calc
      4 * (√(2 * π))⁻¹ * (2 * ((√(2 * π))⁻¹ * Real.exp (-V x))) - 1
          = 8 * ((√(2 * π))⁻¹ * (√(2 * π))⁻¹) * Real.exp (-V x) - 1 := by ring
      _ = 8 * (2 * π)⁻¹ * Real.exp (-V x) - 1 := by rw [hsqrt_sq]
      _ = 4 / π * Real.exp (-V x) - 1 := by ring
  have hK_cont : Continuous K := continuous_iff_continuousAt.mpr fun x ↦ (hKd x).continuousAt
  have hKd_pos : ∀ x ∈ interior (Set.Icc 0 c), 0 < deriv K x := by
    intro x hx
    rw [interior_Icc] at hx
    rw [(hKd x).deriv]
    have hlt : V x < V c := by
      simp only [V]
      have hx2 : x ^ 2 < c ^ 2 := sq_lt_sq' (by linarith [hx.1]) hx.2
      linarith
    have hexp : π / 4 < Real.exp (-V x) := by
      have hc_exp : Real.exp (-V c) = π / 4 := by
        simp only [V, hc_sq, Real.exp_neg, Real.exp_log (by positivity : 0 < 4 / π), inv_div]
      linarith [Real.exp_lt_exp.mpr (neg_lt_neg hlt)]
    have h4pi : 1 < 4 / π * Real.exp (-V x) := by
      calc
        1 = 4 / π * (π / 4) := by field_simp [Real.pi_pos.ne']
        _ < 4 / π * Real.exp (-V x) := mul_lt_mul_of_pos_left hexp (by positivity)
    linarith
  have hKd_neg : ∀ x ∈ interior (Set.Ici c), deriv K x < 0 := by
    intro x hx
    rw [interior_Ici, mem_Ioi] at hx
    rw [(hKd x).deriv]
    have hlt : V c < V x := by
      simp only [V]
      have hx2 : c ^ 2 < x ^ 2 := sq_lt_sq' (by linarith [hc_pos, hx]) hx
      linarith
    have hexp : Real.exp (-V x) < π / 4 := by
      have hc_exp : Real.exp (-V c) = π / 4 := by
        simp only [V, hc_sq, Real.exp_neg, Real.exp_log (by positivity : 0 < 4 / π), inv_div]
      linarith [Real.exp_lt_exp.mpr (neg_lt_neg hlt)]
    have h4pi : 4 / π * Real.exp (-V x) < 1 := by
      calc
        4 / π * Real.exp (-V x) < 4 / π * (π / 4) :=
          mul_lt_mul_of_pos_left hexp (by positivity)
        _ = 1 := by field_simp [Real.pi_pos.ne']
    linarith
  have hK_inc : StrictMonoOn K (Set.Icc 0 c) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 c) hK_cont.continuousOn hKd_pos
  have hK_dec : StrictAntiOn K (Set.Ici c) :=
    strictAntiOn_of_deriv_neg (convex_Ici c) hK_cont.continuousOn hKd_neg
  have hK0 : K 0 = 0 := by
    rw [hK_eq, symmetricPotentialCDF_zero hV.even hInt]
    ring
  have hKc_pos : 0 < K c := by
    rw [← hK0]
    exact hK_inc ⟨le_rfl, hc_pos.le⟩ ⟨hc_pos.le, le_rfl⟩ hc_pos
  have hK4_neg : K 4 < 0 := by
    rw [hK_eq, hp0]
    have hF4 : 2 * symmetricPotentialCDF V 4 - 1 < 1 := by
      linarith [symmetricPotentialCDF_lt_one hInt 4]
    have hsqrt2 : (2 : ℝ) < √(2 * π) :=
      (Real.lt_sqrt (by norm_num)).mpr (by linarith [Real.pi_gt_three])
    have hinv : (√(2 * π))⁻¹ < 1 / 2 := by
      rw [inv_eq_one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) hsqrt2
    have h1 : 4 * (√(2 * π))⁻¹ * (2 * symmetricPotentialCDF V 4 - 1) <
        4 * (√(2 * π))⁻¹ * 1 :=
      mul_lt_mul_of_pos_left hF4 (by positivity)
    linarith
  have hc4 : c < 4 := by
    have hlog : Real.log (4 / π) ≤ 4 / π - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h4pi3 : 4 / π < 4 / 3 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) Real.pi_gt_three
    have hlt16 : 2 * Real.log (4 / π) < 4 ^ 2 := by linarith
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_lt_sqrt (mul_nonneg two_pos.le (Real.log_pos hpi4).le) hlt16
  obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := intermediate_value_Icc' hc4.le hK_cont.continuousOn
    ⟨hK4_neg.le, hKc_pos.le⟩
  have hcx₀ : c < x₀ := by
    rcases eq_or_lt_of_le hx₀_mem.1 with heq | hlt
    · linarith [heq ▸ hx₀_eq]
    · exact hlt
  refine ⟨x₀, hc_pos.trans hcx₀, ?_, hx₀_eq, ?_⟩
  · intro x ⟨hx0, hxx₀⟩
    by_cases hxc : x ≤ c
    · rw [← hK0]
      exact hK_inc ⟨le_rfl, hc_pos.le⟩ ⟨hx0.le, hxc⟩ hx0
    · rw [← hx₀_eq]
      exact hK_dec (not_le.mp hxc).le hx₀_mem.1 hxx₀
  · intro x (hx : x₀ < x)
    rw [← hx₀_eq]
    exact hK_dec hx₀_mem.1 (hcx₀.trans hx).le hx

/-- Joint non-vacuity witness for the full four-class potential hierarchy. -/
theorem exists_isSymmetricPotential_hierarchy :
    ∃ V : ℝ → ℝ, IsSymmetricPotential V ∧ IsConvexUnimodalPotential V ∧
      IsReciprocalDriftConvexPotential V ∧ HasOneCrossingPotential V :=
  ⟨fun x ↦ x ^ 2 / 2, isSymmetricPotential_half_sq, isConvexUnimodalPotential_half_sq,
    isReciprocalDriftConvexPotential_half_sq, hasOneCrossingPotential_half_sq⟩

/-- Non-tautology witness: the constant zero potential fails `IsSymmetricPotential`. -/
theorem not_isSymmetricPotential_zero : ¬ IsSymmetricPotential (fun _ : ℝ ↦ 0) := by
  intro h
  have hint : Integrable (fun _ : ℝ ↦ (1 : ℝ)) volume := by
    simpa only [neg_zero, Real.exp_zero] using h.integrable_exp_neg
  rcases integrable_const_iff.mp hint with h0 | hlt
  · exact one_ne_zero h0
  · have hlt' := hlt.measure_univ_lt_top
    rw [Real.volume_univ] at hlt'
    exact lt_irrefl ⊤ hlt'

/-- Non-tautology witness: the constant zero potential fails `IsConvexUnimodalPotential`. -/
theorem not_isConvexUnimodalPotential_zero : ¬ IsConvexUnimodalPotential (fun _ : ℝ ↦ 0) := by
  intro h
  have hpos := h.deriv_pos_of_pos 1 one_pos
  simp at hpos

/-- Non-tautology witness: the constant zero potential fails `HasOneCrossingPotential`. -/
theorem not_hasOneCrossingPotential_zero : ¬ HasOneCrossingPotential (fun _ : ℝ ↦ 0) := by
  intro h
  obtain ⟨x₀, _, _, _, hx_neg⟩ := h.exists_crossing
  have hZ : symmetricPotentialNorm (fun _ : ℝ ↦ (0 : ℝ)) = 0 := by
    simp [symmetricPotentialNorm_def, integral_const, measureReal_def]
  have hK : potentialCrossingFn (fun _ : ℝ ↦ (0 : ℝ)) (x₀ + 1) = 0 := by
    simp [potentialCrossingFn_apply, symmetricPotentialPDF_apply, hZ]
  have hlt := hx_neg (x₀ + 1) (lt_add_one x₀)
  linarith

end GaussianBenchmark


/-! ### 2. Indicator Stein Factors Under Convex Unimodality -/

section ConvexUnimodalFactors

private lemma one_sub_cdf_mul_deriv_lowerMills_le_one {V : ℝ → ℝ}
    (hV : IsSymmetricPotential V) (hCU : IsConvexUnimodalPotential V) (x : ℝ) :
    (1 - symmetricPotentialCDF V x) * deriv (symmetricPotentialLowerMills V) x ≤ 1 := by
  rw [(hasDerivAt_symmetricPotentialLowerMills hV.contDiff_one hV.integrable_exp_neg x).deriv]
  by_cases hx : x ≤ 0
  · have hy_nonneg : 0 ≤ -x := neg_nonneg.mpr hx
    have hodd : deriv V x = -deriv V (-x) := by
      have h := (deriv_even_odd hV.contDiff_one hV.even).1 (-x)
      rwa [neg_neg] at h
    have hr_pos : 0 < symmetricPotentialUpperMills V (-x) := by
      rw [symmetricPotentialUpperMills_apply, symmetricPotentialLowerMills_apply, neg_neg]
      exact div_pos (symmetricPotentialCDF_pos hV.integrable_exp_neg x)
        (symmetricPotentialPDF_pos hV.integrable_exp_neg x)
    have hdm_le : 1 + deriv V x * symmetricPotentialLowerMills V x ≤ 1 := by
      have hrm : symmetricPotentialLowerMills V x = symmetricPotentialUpperMills V (-x) := by
        rw [symmetricPotentialUpperMills_apply, neg_neg]
      rw [hodd, hrm]
      linarith [mul_nonneg (deriv_nonneg_of_nonneg hV hCU hy_nonneg) hr_pos.le]
    have hdm_nonneg : 0 ≤ 1 + deriv V x * symmetricPotentialLowerMills V x := by
      rw [← (hasDerivAt_symmetricPotentialLowerMills hV.contDiff_one hV.integrable_exp_neg x).deriv]
      exact deriv_symmetricPotentialLowerMills_nonneg x
    calc
      (1 - symmetricPotentialCDF V x) * (1 + deriv V x * symmetricPotentialLowerMills V x)
          ≤ 1 * (1 + deriv V x * symmetricPotentialLowerMills V x) :=
        mul_le_mul_of_nonneg_right
          (sub_le_self 1 (symmetricPotentialCDF_pos hV.integrable_exp_neg x).le) hdm_nonneg
      _ ≤ 1 := by linarith
  · have hx_pos : 0 < x := not_le.mp hx
    have hp0 : symmetricPotentialPDF V x ≠ 0 :=
      (symmetricPotentialPDF_pos hV.integrable_exp_neg x).ne'
    have hmul : deriv V x * symmetricPotentialUpperMills V x ≤ 1 := by
      have hdV_pos := hCU.deriv_pos_of_pos x hx_pos
      calc
        deriv V x * symmetricPotentialUpperMills V x
            ≤ deriv V x * (deriv V x)⁻¹ :=
          mul_le_mul_of_nonneg_left (symmetricPotentialUpperMills_le_inv_deriv hx_pos) hdV_pos.le
        _ = 1 := mul_inv_cancel₀ hdV_pos.ne'
    have hid :
        (1 - symmetricPotentialCDF V x) * (1 + deriv V x * symmetricPotentialLowerMills V x) =
        (1 - symmetricPotentialCDF V x) +
          symmetricPotentialCDF V x * (deriv V x * symmetricPotentialUpperMills V x) := by
      rw [symmetricPotentialLowerMills_apply,
        symmetricPotentialUpperMills_eq hV.even hV.integrable_exp_neg x]
      field_simp [hp0]
    rw [hid]
    nlinarith [symmetricPotentialCDF_pos hV.integrable_exp_neg x]

private lemma abs_deriv_symmetricPotentialIndSol_le_one_of_ne {V : ℝ → ℝ}
    (hV : IsSymmetricPotential V) (hCU : IsConvexUnimodalPotential V) {z x : ℝ} (hxz : x ≠ z) :
    |deriv (symmetricPotentialIndSol V z) x| ≤ 1 := by
  have hF_mono := strictMono_symmetricPotentialCDF hV.contDiff_one hV.integrable_exp_neg
  rcases lt_or_gt_of_ne hxz with hlt | hgt
  · rw [(hasDerivAt_symmetricPotentialIndSol_of_lt hV.contDiff_one hV.integrable_exp_neg hlt).deriv,
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (symmetricPotentialCDF_lt_one
        hV.integrable_exp_neg z).le) (deriv_symmetricPotentialLowerMills_nonneg x))]
    have h1 : 1 - symmetricPotentialCDF V z ≤ 1 - symmetricPotentialCDF V x :=
      sub_le_sub_left (hF_mono hlt).le 1
    exact (mul_le_mul_of_nonneg_right h1 (deriv_symmetricPotentialLowerMills_nonneg x)).trans
      (one_sub_cdf_mul_deriv_lowerMills_le_one hV hCU x)
  · rw [(hasDerivAt_symmetricPotentialIndSol_of_gt hV.contDiff_one hV.even
        hV.integrable_exp_neg hgt).deriv, neg_mul, abs_neg,
      abs_of_nonneg (mul_nonneg (symmetricPotentialCDF_pos hV.integrable_exp_neg z).le
        (deriv_symmetricPotentialLowerMills_nonneg (-x)))]
    have h1 : symmetricPotentialCDF V z ≤ 1 - symmetricPotentialCDF V (-x) := by
      rw [symmetricPotentialCDF_neg hV.even hV.integrable_exp_neg x, sub_sub_cancel]
      exact (hF_mono hgt).le
    exact (mul_le_mul_of_nonneg_right h1 (deriv_symmetricPotentialLowerMills_nonneg (-x))).trans
      (one_sub_cdf_mul_deriv_lowerMills_le_one hV hCU (-x))

/-- Uniform `L^∞` bound `sup_{x ≠ z} |f_z'(x)| ≤ 1` under convex unimodality. -/
theorem sSup_abs_deriv_symmetricPotentialIndSol_le_one {V : ℝ → ℝ}
    [hV : IsSymmetricPotential V] [hCU : IsConvexUnimodalPotential V] (z : ℝ) :
    sSup ((fun x ↦ |deriv (symmetricPotentialIndSol V z) x|) '' {z}ᶜ) ≤ 1 := by
  refine csSup_le ⟨|deriv (symmetricPotentialIndSol V z) (z + 1)|, z + 1, by simp, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact abs_deriv_symmetricPotentialIndSol_le_one_of_ne hV hCU hx

/-- Essential supremum bound `‖f_z'‖_∞ ≤ 1` under convex unimodality. -/
theorem eLpNorm_deriv_symmetricPotentialIndSol_le_one_of_convexUnimodal {V : ℝ → ℝ}
    [hV : IsSymmetricPotential V] [hCU : IsConvexUnimodalPotential V] (z : ℝ) :
    eLpNorm (deriv (symmetricPotentialIndSol V z)) ⊤ volume ≤ 1 := by
  rw [eLpNorm_exponent_top (measurable_deriv _).aestronglyMeasurable, ← ENNReal.ofReal_one]
  refine essSup_le_of_ae_le _ ?_
  have hae : ∀ᵐ y ∂volume, y ∈ ({z}ᶜ : Set ℝ) := by
    simp only [ae_iff, not_not, Set.mem_compl_iff, Set.mem_singleton_iff,
      Set.ofPred_eq_eq_singleton, measure_singleton]
  filter_upwards [hae] with y hy
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (abs_deriv_symmetricPotentialIndSol_le_one_of_ne hV hCU hy)

/-- Pointwise drift bound `|V'(x) * f_z(x)| ≤ max (F_V(z)) (1 - F_V(z))` under convex
unimodality. -/
theorem abs_deriv_mul_symmetricPotentialIndSol_le {V : ℝ → ℝ}
    [hV : IsSymmetricPotential V] [hCU : IsConvexUnimodalPotential V] (z x : ℝ) :
    |deriv V x * symmetricPotentialIndSol V z x| ≤
      max (symmetricPotentialCDF V z) (1 - symmetricPotentialCDF V z) := by
  have hF_mono := strictMono_symmetricPotentialCDF hV.contDiff_one hV.integrable_exp_neg
  have hFz_pos : 0 ≤ symmetricPotentialCDF V z :=
    (symmetricPotentialCDF_pos hV.integrable_exp_neg z).le
  have h1Fz_pos : 0 ≤ 1 - symmetricPotentialCDF V z :=
    sub_nonneg.mpr (symmetricPotentialCDF_lt_one hV.integrable_exp_neg z).le
  have hVr_le : ∀ y : ℝ, 0 ≤ y → deriv V y * symmetricPotentialUpperMills V y ≤ 1 := by
    intro y hy
    rcases eq_or_lt_of_le hy with rfl | hy_pos
    · rw [(deriv_even_odd hV.contDiff_one hV.even).2, zero_mul]
      exact zero_le_one
    · have hdV_pos := hCU.deriv_pos_of_pos y hy_pos
      calc
        deriv V y * symmetricPotentialUpperMills V y
            ≤ deriv V y * (deriv V y)⁻¹ :=
          mul_le_mul_of_nonneg_left (symmetricPotentialUpperMills_le_inv_deriv hy_pos) hdV_pos.le
        _ = 1 := mul_inv_cancel₀ hdV_pos.ne'
  by_cases hxz : x ≤ z
  · simp only [symmetricPotentialIndSol_apply, hxz, ↓reduceIte]
    by_cases hx0 : 0 ≤ x
    · have hnonneg : 0 ≤ deriv V x *
          (symmetricPotentialCDF V x * (1 - symmetricPotentialCDF V z) /
            symmetricPotentialPDF V x) :=
        mul_nonneg (deriv_nonneg_of_nonneg hV hCU hx0)
          (div_nonneg (mul_nonneg (symmetricPotentialCDF_pos hV.integrable_exp_neg x).le h1Fz_pos)
            (symmetricPotentialPDF_pos hV.integrable_exp_neg x).le)
      rw [abs_of_nonneg hnonneg]
      have hFx_le : symmetricPotentialCDF V x ≤ symmetricPotentialCDF V z :=
        hF_mono.monotone hxz
      have h1F_le : 1 - symmetricPotentialCDF V z ≤ 1 - symmetricPotentialCDF V x :=
        sub_le_sub_left hFx_le 1
      have hstep : deriv V x *
          (symmetricPotentialCDF V x * (1 - symmetricPotentialCDF V z) /
            symmetricPotentialPDF V x) ≤
          symmetricPotentialCDF V z * (deriv V x * symmetricPotentialUpperMills V x) := by
        rw [symmetricPotentialUpperMills_eq hV.even hV.integrable_exp_neg x]
        have h1 : symmetricPotentialCDF V x * (1 - symmetricPotentialCDF V z) ≤
            symmetricPotentialCDF V z * (1 - symmetricPotentialCDF V x) :=
          mul_le_mul hFx_le h1F_le h1Fz_pos hFz_pos
        have h2 : (symmetricPotentialCDF V x * (1 - symmetricPotentialCDF V z)) *
            (deriv V x / symmetricPotentialPDF V x) ≤
            (symmetricPotentialCDF V z * (1 - symmetricPotentialCDF V x)) *
              (deriv V x / symmetricPotentialPDF V x) :=
          mul_le_mul_of_nonneg_right h1 (div_nonneg (deriv_nonneg_of_nonneg hV hCU hx0)
            (symmetricPotentialPDF_pos hV.integrable_exp_neg x).le)
        calc
          deriv V x * (symmetricPotentialCDF V x * (1 - symmetricPotentialCDF V z) /
              symmetricPotentialPDF V x)
              = (symmetricPotentialCDF V x * (1 - symmetricPotentialCDF V z)) *
                  (deriv V x / symmetricPotentialPDF V x) := by ring
          _ ≤ (symmetricPotentialCDF V z * (1 - symmetricPotentialCDF V x)) *
                (deriv V x / symmetricPotentialPDF V x) := h2
          _ = symmetricPotentialCDF V z *
                (deriv V x * ((1 - symmetricPotentialCDF V x) / symmetricPotentialPDF V x)) := by
              ring
      calc
        deriv V x * (symmetricPotentialCDF V x * (1 - symmetricPotentialCDF V z) /
            symmetricPotentialPDF V x)
            ≤ symmetricPotentialCDF V z * (deriv V x * symmetricPotentialUpperMills V x) := hstep
        _ ≤ symmetricPotentialCDF V z * 1 := mul_le_mul_of_nonneg_left (hVr_le x hx0) hFz_pos
        _ = symmetricPotentialCDF V z := mul_one _
        _ ≤ max (symmetricPotentialCDF V z) (1 - symmetricPotentialCDF V z) := le_max_left _ _
    · have hy_pos : 0 < -x := neg_pos.mpr (not_le.mp hx0)
      have hodd : deriv V x = -deriv V (-x) := by
        have h := (deriv_even_odd hV.contDiff_one hV.even).1 (-x)
        rwa [neg_neg] at h
      have heq : deriv V x *
          (symmetricPotentialCDF V x * (1 - symmetricPotentialCDF V z) /
            symmetricPotentialPDF V x) =
          -((1 - symmetricPotentialCDF V z) *
            (deriv V (-x) * symmetricPotentialUpperMills V (-x))) := by
        rw [hodd, symmetricPotentialUpperMills_apply, symmetricPotentialLowerMills_apply, neg_neg]
        ring
      have hr_pos : 0 < symmetricPotentialUpperMills V (-x) :=
        symmetricPotentialUpperMills_pos_of_pos hy_pos
      have hnonneg : 0 ≤ (1 - symmetricPotentialCDF V z) *
          (deriv V (-x) * symmetricPotentialUpperMills V (-x)) :=
        mul_nonneg h1Fz_pos (mul_nonneg (hCU.deriv_pos_of_pos (-x) hy_pos).le hr_pos.le)
      rw [heq, abs_neg, abs_of_nonneg hnonneg]
      calc
        (1 - symmetricPotentialCDF V z) * (deriv V (-x) * symmetricPotentialUpperMills V (-x))
            ≤ (1 - symmetricPotentialCDF V z) * 1 :=
          mul_le_mul_of_nonneg_left (hVr_le (-x) hy_pos.le) h1Fz_pos
        _ = 1 - symmetricPotentialCDF V z := mul_one _
        _ ≤ max (symmetricPotentialCDF V z) (1 - symmetricPotentialCDF V z) := le_max_right _ _
  · have hzx : z ≤ x := (not_le.mp hxz).le
    simp only [symmetricPotentialIndSol_apply, hxz, ↓reduceIte]
    by_cases hx0 : 0 ≤ x
    · have heq : deriv V x *
          (symmetricPotentialCDF V z * (1 - symmetricPotentialCDF V x) /
            symmetricPotentialPDF V x) =
          symmetricPotentialCDF V z * (deriv V x * symmetricPotentialUpperMills V x) := by
        rw [symmetricPotentialUpperMills_eq hV.even hV.integrable_exp_neg x]
        ring
      have hr_nonneg : 0 ≤ symmetricPotentialUpperMills V x := by
        rw [symmetricPotentialUpperMills_eq hV.even hV.integrable_exp_neg x]
        exact div_nonneg (sub_nonneg.mpr (symmetricPotentialCDF_lt_one hV.integrable_exp_neg x).le)
          (symmetricPotentialPDF_pos hV.integrable_exp_neg x).le
      have hnonneg : 0 ≤ symmetricPotentialCDF V z *
          (deriv V x * symmetricPotentialUpperMills V x) :=
        mul_nonneg hFz_pos (mul_nonneg (deriv_nonneg_of_nonneg hV hCU hx0) hr_nonneg)
      rw [heq, abs_of_nonneg hnonneg]
      calc
        symmetricPotentialCDF V z * (deriv V x * symmetricPotentialUpperMills V x)
            ≤ symmetricPotentialCDF V z * 1 := mul_le_mul_of_nonneg_left (hVr_le x hx0) hFz_pos
        _ = symmetricPotentialCDF V z := mul_one _
        _ ≤ max (symmetricPotentialCDF V z) (1 - symmetricPotentialCDF V z) := le_max_left _ _
    · have hy_pos : 0 < -x := neg_pos.mpr (not_le.mp hx0)
      have hodd : deriv V x = -deriv V (-x) := by
        have h := (deriv_even_odd hV.contDiff_one hV.even).1 (-x)
        rwa [neg_neg] at h
      have heq : deriv V x *
          (symmetricPotentialCDF V z * (1 - symmetricPotentialCDF V x) /
            symmetricPotentialPDF V x) =
          -(symmetricPotentialCDF V z * (1 - symmetricPotentialCDF V x) *
            (deriv V (-x) / symmetricPotentialPDF V (-x))) := by
        rw [hodd, symmetricPotentialPDF_even hV.even x]
        ring
      have hnonneg : 0 ≤ symmetricPotentialCDF V z * (1 - symmetricPotentialCDF V x) *
          (deriv V (-x) / symmetricPotentialPDF V (-x)) :=
        mul_nonneg (mul_nonneg hFz_pos
          (sub_nonneg.mpr (symmetricPotentialCDF_lt_one hV.integrable_exp_neg x).le))
          (div_nonneg (hCU.deriv_pos_of_pos (-x) hy_pos).le
            (symmetricPotentialPDF_pos hV.integrable_exp_neg (-x)).le)
      rw [heq, abs_neg, abs_of_nonneg hnonneg]
      have hFz_le : symmetricPotentialCDF V z ≤ 1 - symmetricPotentialCDF V (-x) := by
        rw [symmetricPotentialCDF_neg hV.even hV.integrable_exp_neg x, sub_sub_cancel]
        exact hF_mono.monotone hzx
      have h1Fx_le : 1 - symmetricPotentialCDF V x ≤ 1 - symmetricPotentialCDF V z :=
        sub_le_sub_left (hF_mono.monotone hzx) 1
      have h1 : symmetricPotentialCDF V z * (1 - symmetricPotentialCDF V x) ≤
          (1 - symmetricPotentialCDF V (-x)) * (1 - symmetricPotentialCDF V z) :=
        mul_le_mul hFz_le h1Fx_le
          (sub_nonneg.mpr (symmetricPotentialCDF_lt_one hV.integrable_exp_neg x).le)
          (sub_nonneg.mpr (symmetricPotentialCDF_lt_one hV.integrable_exp_neg (-x)).le)
      calc
        symmetricPotentialCDF V z * (1 - symmetricPotentialCDF V x) *
            (deriv V (-x) / symmetricPotentialPDF V (-x))
            ≤ (1 - symmetricPotentialCDF V (-x)) * (1 - symmetricPotentialCDF V z) *
                (deriv V (-x) / symmetricPotentialPDF V (-x)) :=
          mul_le_mul_of_nonneg_right h1
            (div_nonneg (hCU.deriv_pos_of_pos (-x) hy_pos).le
              (symmetricPotentialPDF_pos hV.integrable_exp_neg (-x)).le)
        _ = (1 - symmetricPotentialCDF V z) *
              (deriv V (-x) * symmetricPotentialUpperMills V (-x)) := by
            rw [symmetricPotentialUpperMills_eq hV.even hV.integrable_exp_neg (-x)]
            ring
        _ ≤ (1 - symmetricPotentialCDF V z) * 1 :=
            mul_le_mul_of_nonneg_left (hVr_le (-x) hy_pos.le) h1Fz_pos
        _ = 1 - symmetricPotentialCDF V z := mul_one _
        _ ≤ max (symmetricPotentialCDF V z) (1 - symmetricPotentialCDF V z) := le_max_right _ _

/-- Uniform drift bound `|V'(x) * f_z(x)| ≤ 1` under convex unimodality. -/
theorem abs_deriv_mul_symmetricPotentialIndSol_le_one {V : ℝ → ℝ}
    [hV : IsSymmetricPotential V] [IsConvexUnimodalPotential V] (z x : ℝ) :
    |deriv V x * symmetricPotentialIndSol V z x| ≤ 1 :=
  (abs_deriv_mul_symmetricPotentialIndSol_le z x).trans
    (max_le (symmetricPotentialCDF_lt_one hV.integrable_exp_neg z).le
      (sub_le_self 1 (symmetricPotentialCDF_pos hV.integrable_exp_neg z).le))

private lemma symmetricPotentialEnvelope_even {V : ℝ → ℝ} (hV : IsSymmetricPotential V) (z : ℝ) :
    symmetricPotentialEnvelope V (-z) = symmetricPotentialEnvelope V z := by
  rw [symmetricPotentialEnvelope_apply, symmetricPotentialEnvelope_apply,
    symmetricPotentialCDF_neg hV.even hV.integrable_exp_neg z,
    symmetricPotentialPDF_even hV.even z]
  ring

private lemma symmetricPotentialEnvelope_le_max {V : ℝ → ℝ}
    (hV : IsSymmetricPotential V) (hCU : IsConvexUnimodalPotential V)
    {a : ℝ} (ha : 0 < a) (z : ℝ) :
    symmetricPotentialEnvelope V z ≤
      max (Real.exp (V a) / (4 * symmetricPotentialPDF V 0)) (deriv V a)⁻¹ := by
  have hnonneg : ∀ w : ℝ, 0 ≤ w → symmetricPotentialEnvelope V w ≤
      max (Real.exp (V a) / (4 * symmetricPotentialPDF V 0)) (deriv V a)⁻¹ := by
    intro w hw
    by_cases hwa : w ≤ a
    · have hV_mono := (strictMonoOn_Ici_zero_of_convexUnimodal hV hCU).monotoneOn
      have hVw : V w ≤ V a := hV_mono hw ha.le hwa
      have hp0_pos : 0 < symmetricPotentialPDF V 0 :=
        symmetricPotentialPDF_pos hV.integrable_exp_neg 0
      have hpw_pos : 0 < symmetricPotentialPDF V w :=
        symmetricPotentialPDF_pos hV.integrable_exp_neg w
      have hpw_eq : symmetricPotentialPDF V w = symmetricPotentialPDF V 0 * Real.exp (-V w) := by
        rw [symmetricPotentialPDF_apply, symmetricPotentialPDF_zero hV.map_zero]
      have hprod : symmetricPotentialCDF V w * (1 - symmetricPotentialCDF V w) ≤ 1 / 4 := by
        nlinarith [sq_nonneg (symmetricPotentialCDF V w - 1 / 2)]
      have hinv : (symmetricPotentialPDF V w)⁻¹ ≤ Real.exp (V a) / symmetricPotentialPDF V 0 := by
        rw [hpw_eq, mul_inv, ← Real.exp_neg, neg_neg, inv_eq_one_div, div_mul_eq_mul_div, one_mul]
        exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hVw) hp0_pos.le
      have hle : symmetricPotentialEnvelope V w ≤
          Real.exp (V a) / (4 * symmetricPotentialPDF V 0) := by
        calc
          symmetricPotentialEnvelope V w
              = (symmetricPotentialCDF V w * (1 - symmetricPotentialCDF V w)) *
                  (symmetricPotentialPDF V w)⁻¹ := by
                rw [symmetricPotentialEnvelope_apply, div_eq_mul_inv]
          _ ≤ (1 / 4) * (Real.exp (V a) / symmetricPotentialPDF V 0) :=
                mul_le_mul hprod hinv (inv_nonneg.mpr hpw_pos.le) (by norm_num)
          _ = Real.exp (V a) / (4 * symmetricPotentialPDF V 0) := by ring
      exact hle.trans (le_max_left _ _)
    · have haw : a < w := not_le.mp hwa
      have hw_pos : 0 < w := ha.trans haw
      have hdV_a_pos : 0 < deriv V a := hCU.deriv_pos_of_pos a ha
      have hdV_le : deriv V a ≤ deriv V w :=
        monotone_deriv_of_convexUnimodal hV hCU haw.le
      have hinv_le : (deriv V w)⁻¹ ≤ (deriv V a)⁻¹ := inv_anti₀ hdV_a_pos hdV_le
      have hr_le : symmetricPotentialUpperMills V w ≤ (deriv V a)⁻¹ :=
        (symmetricPotentialUpperMills_le_inv_deriv hw_pos).trans hinv_le
      have hle : symmetricPotentialEnvelope V w ≤ (deriv V a)⁻¹ := by
        calc
          symmetricPotentialEnvelope V w
              = symmetricPotentialCDF V w * symmetricPotentialUpperMills V w := by
                rw [symmetricPotentialEnvelope_apply,
                  symmetricPotentialUpperMills_eq hV.even hV.integrable_exp_neg w]
                ring
          _ ≤ 1 * (deriv V a)⁻¹ :=
                mul_le_mul (symmetricPotentialCDF_lt_one hV.integrable_exp_neg w).le hr_le
                  (symmetricPotentialUpperMills_pos_of_pos hw_pos).le zero_le_one
          _ = (deriv V a)⁻¹ := one_mul _
      exact hle.trans (le_max_right _ _)
  by_cases hz : 0 ≤ z
  · exact hnonneg z hz
  · rw [← symmetricPotentialEnvelope_even hV z]
    exact hnonneg (-z) (neg_nonneg.mpr (not_le.mp hz).le)

private lemma bddAbove_range_symmetricPotentialEnvelope {V : ℝ → ℝ}
    (hV : IsSymmetricPotential V) (hCU : IsConvexUnimodalPotential V) :
    BddAbove (Set.range (symmetricPotentialEnvelope V)) :=
  ⟨_, by rintro _ ⟨z, rfl⟩; exact symmetricPotentialEnvelope_le_max hV hCU one_pos z⟩

/-- Universal lower bound `(4 * p_V(0))⁻¹ ≤ C_K(V)` for symmetric convex unimodal potentials. -/
theorem inv_four_mul_pdf_zero_le_kolmogorovFactor {V : ℝ → ℝ}
    [hV : IsSymmetricPotential V] [hCU : IsConvexUnimodalPotential V] :
    (4 * symmetricPotentialPDF V 0)⁻¹ ≤ symmetricPotentialKolmogorovFactor V := by
  rw [symmetricPotentialKolmogorovFactor_def]
  have h0 : symmetricPotentialEnvelope V 0 = (4 * symmetricPotentialPDF V 0)⁻¹ := by
    rw [symmetricPotentialEnvelope_apply, symmetricPotentialCDF_zero hV.even hV.integrable_exp_neg]
    ring
  rw [← h0]
  exact le_csSup (bddAbove_range_symmetricPotentialEnvelope hV hCU) ⟨0, rfl⟩

/-- Parametric upper bound `C_K(V) ≤ max (exp (V a) / (4 * p_V(0))) (V'(a))⁻¹` for every
`a > 0`. -/
theorem symmetricPotentialKolmogorovFactor_le_max {V : ℝ → ℝ}
    [hV : IsSymmetricPotential V] [hCU : IsConvexUnimodalPotential V] {a : ℝ} (ha : 0 < a) :
    symmetricPotentialKolmogorovFactor V ≤
      max (Real.exp (V a) / (4 * symmetricPotentialPDF V 0)) (deriv V a)⁻¹ := by
  rw [symmetricPotentialKolmogorovFactor_def]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨z, rfl⟩
  exact symmetricPotentialEnvelope_le_max hV hCU ha z

/-- Variational Kolmogorov factor upper bound
`inf_{a > 0} max (exp (V a) / (4 * p_V(0))) (V'(a))⁻¹`. -/
def symmetricPotentialBasicBound (V : ℝ → ℝ) : ℝ :=
  sInf ((fun a : ℝ ↦
    max (Real.exp (V a) / (4 * symmetricPotentialPDF V 0)) (deriv V a)⁻¹) '' Set.Ioi 0)

/-- Definitional equation for `symmetricPotentialBasicBound`. -/
lemma symmetricPotentialBasicBound_def (V : ℝ → ℝ) :
    symmetricPotentialBasicBound V = sInf ((fun a : ℝ ↦
      max (Real.exp (V a) / (4 * symmetricPotentialPDF V 0)) (deriv V a)⁻¹) '' Set.Ioi 0) :=
  rfl

/-- Lower-boundedness of the variational set defining `symmetricPotentialBasicBound`. -/
theorem bddBelow_symmetricPotentialBasicBound {V : ℝ → ℝ}
    [hCU : IsConvexUnimodalPotential V] :
    BddBelow ((fun a : ℝ ↦
      max (Real.exp (V a) / (4 * symmetricPotentialPDF V 0)) (deriv V a)⁻¹) '' Set.Ioi 0) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  exact le_max_of_le_right (inv_nonneg.mpr (hCU.deriv_pos_of_pos a ha).le)

/-- Variational upper bound `C_K(V) ≤ symmetricPotentialBasicBound V`. -/
theorem symmetricPotentialKolmogorovFactor_le_iInf {V : ℝ → ℝ}
    [IsSymmetricPotential V] [IsConvexUnimodalPotential V] :
    symmetricPotentialKolmogorovFactor V ≤ symmetricPotentialBasicBound V := by
  rw [symmetricPotentialBasicBound_def]
  refine le_csInf ⟨_, 1, one_pos, rfl⟩ ?_
  rintro _ ⟨a, ha, rfl⟩
  exact symmetricPotentialKolmogorovFactor_le_max ha

/-- Strict positivity `0 < symmetricPotentialBasicBound V`. -/
theorem symmetricPotentialBasicBound_pos {V : ℝ → ℝ}
    [hV : IsSymmetricPotential V] [IsConvexUnimodalPotential V] :
    0 < symmetricPotentialBasicBound V := by
  have hpos : 0 < (4 * symmetricPotentialPDF V 0)⁻¹ :=
    inv_pos.mpr (mul_pos (by norm_num) (symmetricPotentialPDF_pos hV.integrable_exp_neg 0))
  exact hpos.trans_le (inv_four_mul_pdf_zero_le_kolmogorovFactor.trans
    symmetricPotentialKolmogorovFactor_le_iInf)

/-- Existence and uniqueness of `aV > 0` satisfying `exp (V aV) * V'(aV) = 4 * p_V(0)`. -/
theorem existsUnique_symmetricPotentialBasicBound_arg {V : ℝ → ℝ}
    [hV : IsSymmetricPotential V] [hCU : IsConvexUnimodalPotential V] :
    ∃! aV : ℝ, 0 < aV ∧ Real.exp (V aV) * deriv V aV = 4 * symmetricPotentialPDF V 0 := by
  let φ : ℝ → ℝ := fun a ↦ Real.exp (V a) * deriv V a
  have hφ_cont : Continuous φ :=
    (Real.continuous_exp.comp hV.continuous).mul (continuous_deriv_potential hV)
  have hV_strict := strictMonoOn_Ici_zero_of_convexUnimodal hV hCU
  have hdV_mono := monotone_deriv_of_convexUnimodal hV hCU
  have hφ_strict : StrictMonoOn φ (Set.Ici 0) := by
    intro a₁ ha₁ a₂ ha₂ ha₁₂
    have hexp : Real.exp (V a₁) < Real.exp (V a₂) :=
      Real.exp_lt_exp.mpr (hV_strict ha₁ ha₂ ha₁₂)
    have hd2 : 0 < deriv V a₂ := hCU.deriv_pos_of_pos a₂ (lt_of_le_of_lt ha₁ ha₁₂)
    calc
      Real.exp (V a₁) * deriv V a₁
          ≤ Real.exp (V a₁) * deriv V a₂ :=
        mul_le_mul_of_nonneg_left (hdV_mono ha₁₂.le) (Real.exp_pos _).le
      _ < Real.exp (V a₂) * deriv V a₂ :=
        mul_lt_mul_of_pos_right hexp hd2
  have hφ_top : Tendsto φ atTop atTop := by
    have hdV_cont := continuous_deriv_potential hV
    have hd1_pos : 0 < deriv V 1 := hCU.deriv_pos_of_pos 1 one_pos
    have hge : ∀ᶠ a : ℝ in atTop,
        Real.exp (V 1 + deriv V 1 * (a - 1)) * deriv V 1 ≤ φ a := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with a ha
      have hint : IntervalIntegrable (deriv V) volume 1 a := hdV_cont.intervalIntegrable 1 a
      have hftc : ∫ t in (1 : ℝ)..a, deriv V t = V a - V 1 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ ↦ (hV.contDiff_one.differentiable one_ne_zero t).hasDerivAt) hint
      have hmono : ∫ _ in (1 : ℝ)..a, deriv V 1 ≤ ∫ t in (1 : ℝ)..a, deriv V t :=
        intervalIntegral.integral_mono_on ha intervalIntegrable_const hint
          fun t ht ↦ hdV_mono ht.1
      rw [intervalIntegral.integral_const, smul_eq_mul, hftc] at hmono
      have hexp : Real.exp (V 1 + deriv V 1 * (a - 1)) ≤ Real.exp (V a) :=
        Real.exp_le_exp.mpr (by linarith)
      calc
        Real.exp (V 1 + deriv V 1 * (a - 1)) * deriv V 1
            ≤ Real.exp (V a) * deriv V 1 := mul_le_mul_of_nonneg_right hexp hd1_pos.le
        _ ≤ Real.exp (V a) * deriv V a :=
            mul_le_mul_of_nonneg_left (hdV_mono ha) (Real.exp_pos _).le
    have hsub_top : Tendsto (fun x : ℝ ↦ x - 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun x hx ↦ by linarith⟩
    have hlin_top : Tendsto (fun a : ℝ ↦ V 1 + deriv V 1 * (a - 1)) atTop atTop :=
      tendsto_const_nhds.add_atTop (hsub_top.const_mul_atTop hd1_pos)
    exact tendsto_atTop_mono' atTop hge
      ((Real.tendsto_exp_atTop.comp hlin_top).atTop_mul_const hd1_pos)
  have htarget_pos : 0 < 4 * symmetricPotentialPDF V 0 :=
    mul_pos (by norm_num) (symmetricPotentialPDF_pos hV.integrable_exp_neg 0)
  obtain ⟨b, hb_gt, hb_nonneg⟩ :=
    ((hφ_top.eventually_gt_atTop (4 * symmetricPotentialPDF V 0)).and
      (eventually_ge_atTop (0 : ℝ))).exists
  have hφ0 : φ 0 = 0 := by
    simp only [φ, hV.map_zero, (deriv_even_odd hV.contDiff_one hV.even).2, mul_zero]
  obtain ⟨aV, haV_mem, haV_eq⟩ := intermediate_value_Icc hb_nonneg hφ_cont.continuousOn
    ⟨by linarith, hb_gt.le⟩
  have haV_pos : 0 < aV := by
    rcases eq_or_lt_of_le haV_mem.1 with h0 | hpos
    · rw [← h0, hφ0] at haV_eq
      linarith
    · exact hpos
  refine ⟨aV, ⟨haV_pos, haV_eq⟩, fun y ⟨hy_pos, hy_eq⟩ ↦ ?_⟩
  exact hφ_strict.injOn hy_pos.le haV_mem.1 (hy_eq.trans haV_eq.symm)

private lemma exp_div_four_mul_pdf_zero_eq_inv_deriv {V : ℝ → ℝ}
    (hV : IsSymmetricPotential V) (hCU : IsConvexUnimodalPotential V)
    {aV : ℝ} (haV : 0 < aV) (hEq : Real.exp (V aV) * deriv V aV = 4 * symmetricPotentialPDF V 0) :
    Real.exp (V aV) / (4 * symmetricPotentialPDF V 0) = (deriv V aV)⁻¹ := by
  have hp0_pos : 0 < symmetricPotentialPDF V 0 :=
    symmetricPotentialPDF_pos hV.integrable_exp_neg 0
  have hdV_pos : 0 < deriv V aV := hCU.deriv_pos_of_pos aV haV
  field_simp [hp0_pos.ne', hdV_pos.ne']
  linarith

private lemma symmetricPotentialBasicBound_eq_at_arg {V : ℝ → ℝ}
    (hV : IsSymmetricPotential V) (hCU : IsConvexUnimodalPotential V)
    {aV : ℝ} (haV : 0 < aV) (hEq : Real.exp (V aV) * deriv V aV = 4 * symmetricPotentialPDF V 0) :
    symmetricPotentialBasicBound V =
      max (Real.exp (V aV) / (4 * symmetricPotentialPDF V 0)) (deriv V aV)⁻¹ := by
  let g : ℝ → ℝ := fun a ↦
    max (Real.exp (V a) / (4 * symmetricPotentialPDF V 0)) (deriv V a)⁻¹
  have hV_mono := (strictMonoOn_Ici_zero_of_convexUnimodal hV hCU).monotoneOn
  have hdV_mono := monotone_deriv_of_convexUnimodal hV hCU
  have hbranch := exp_div_four_mul_pdf_zero_eq_inv_deriv hV hCU haV hEq
  rw [symmetricPotentialBasicBound_def]
  refine le_antisymm (csInf_le bddBelow_symmetricPotentialBasicBound ⟨aV, haV, rfl⟩)
    (le_csInf ⟨g aV, aV, haV, rfl⟩ ?_)
  rintro _ ⟨a, ha, rfl⟩
  by_cases haaV : a ≤ aV
  · have hinv : (deriv V aV)⁻¹ ≤ (deriv V a)⁻¹ :=
      inv_anti₀ (hCU.deriv_pos_of_pos a ha) (hdV_mono haaV)
    have hgaV : g aV = (deriv V aV)⁻¹ := by
      dsimp only [g]
      rw [hbranch, max_self]
    change g aV ≤ g a
    rw [hgaV]
    exact hinv.trans (le_max_right _ _)
  · have haVa : aV ≤ a := (not_le.mp haaV).le
    have hexp : Real.exp (V aV) / (4 * symmetricPotentialPDF V 0) ≤
        Real.exp (V a) / (4 * symmetricPotentialPDF V 0) :=
      div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (hV_mono haV.le ha.le haVa))
        (mul_nonneg (by norm_num) (symmetricPotentialPDF_pos hV.integrable_exp_neg 0).le)
    have hgaV : g aV = Real.exp (V aV) / (4 * symmetricPotentialPDF V 0) := by
      dsimp only [g]
      rw [hbranch, max_self]
    change g aV ≤ g a
    rw [hgaV]
    exact hexp.trans (le_max_left _ _)

/-- Evaluation `symmetricPotentialBasicBound V = (V'(aV))⁻¹` at the balancing threshold `aV`. -/
theorem symmetricPotentialBasicBound_eq_inv_deriv {V : ℝ → ℝ}
    [hV : IsSymmetricPotential V] [hCU : IsConvexUnimodalPotential V]
    {aV : ℝ} (haV : 0 < aV) (hEq : Real.exp (V aV) * deriv V aV = 4 * symmetricPotentialPDF V 0) :
    symmetricPotentialBasicBound V = (deriv V aV)⁻¹ := by
  rw [symmetricPotentialBasicBound_eq_at_arg hV hCU haV hEq,
    exp_div_four_mul_pdf_zero_eq_inv_deriv hV hCU haV hEq, max_self]

/-- Evaluation `symmetricPotentialBasicBound V = exp (V aV) / (4 * p_V(0))` at the balancing
threshold `aV`. -/
theorem symmetricPotentialBasicBound_eq_exp_div {V : ℝ → ℝ}
    [hV : IsSymmetricPotential V] [hCU : IsConvexUnimodalPotential V]
    {aV : ℝ} (haV : 0 < aV) (hEq : Real.exp (V aV) * deriv V aV = 4 * symmetricPotentialPDF V 0) :
    symmetricPotentialBasicBound V = Real.exp (V aV) / (4 * symmetricPotentialPDF V 0) := by
  rw [symmetricPotentialBasicBound_eq_inv_deriv haV hEq,
    exp_div_four_mul_pdf_zero_eq_inv_deriv hV hCU haV hEq]

end ConvexUnimodalFactors

/-! ### 3. First-Order Sharpness Under Reciprocal-Drift Convexity -/

section ReciprocalDriftSharpness

/-- Monotonicity of `x ↦ V'(x) * f_z(x)` under reciprocal-drift convexity. -/
theorem monotone_deriv_mul_indSol_of_reciprocalConvex {V : ℝ → ℝ}
    [hV : IsSymmetricPotential V] [IsConvexUnimodalPotential V]
    [IsReciprocalDriftConvexPotential V] (z : ℝ) :
    Monotone (fun x ↦ deriv V x * symmetricPotentialIndSol V z x) :=
  monotone_deriv_mul_symmetricPotentialIndSol hV.contDiff_one hV.even hV.integrable_exp_neg
    monotone_deriv_symmetricPotentialLowerMills z

/-- Exact pointwise drift supremum `sup_x |V'(x) * f_z(x)| = max (F_V(z)) (1 - F_V(z))` under
reciprocal-drift convexity. -/
theorem sSup_abs_deriv_mul_indSol_eq {V : ℝ → ℝ}
    [hV : IsSymmetricPotential V] [IsConvexUnimodalPotential V]
    [IsReciprocalDriftConvexPotential V] (z : ℝ) :
    sSup (Set.range (fun x ↦ |deriv V x * symmetricPotentialIndSol V z x|)) =
      max (symmetricPotentialCDF V z) (1 - symmetricPotentialCDF V z) :=
  sSup_abs_deriv_mul_symmetricPotentialIndSol hV.contDiff_one hV.even hV.integrable_exp_neg
    monotone_deriv_symmetricPotentialLowerMills
    tendsto_deriv_mul_symmetricPotentialUpperMills_atTop z

/-- Exact two-branch derivative supremum `sup_{x ≠ z} |f_z'(x)|` under reciprocal-drift
convexity. -/
theorem sSup_abs_deriv_indSol_eq {V : ℝ → ℝ}
    [hV : IsSymmetricPotential V] [IsConvexUnimodalPotential V]
    [IsReciprocalDriftConvexPotential V] (z : ℝ) :
    sSup ((fun x ↦ |deriv (symmetricPotentialIndSol V z) x|) '' {z}ᶜ) =
      max ((1 - symmetricPotentialCDF V z) * deriv (symmetricPotentialLowerMills V) z)
        (symmetricPotentialCDF V z * deriv (symmetricPotentialLowerMills V) (-z)) :=
  sSup_abs_deriv_symmetricPotentialIndSol_compl hV.contDiff_one hV.even hV.integrable_exp_neg
    deriv_symmetricPotentialLowerMills_nonneg monotone_deriv_symmetricPotentialLowerMills z

/-- Uniform derivative sharpness `sup_z sup_{x ≠ z} |f_z'(x)| = 1` under reciprocal-drift
convexity. -/
theorem sSup_range_sSup_abs_deriv_indSol_eq_one {V : ℝ → ℝ}
    [hV : IsSymmetricPotential V] [IsConvexUnimodalPotential V]
    [IsReciprocalDriftConvexPotential V] :
    sSup (Set.range (fun z ↦
      sSup ((fun x ↦ |deriv (symmetricPotentialIndSol V z) x|) '' {z}ᶜ))) = 1 :=
  (firstOrder_sharp_of_monotone_deriv_lowerMills hV.contDiff_one hV.even hV.integrable_exp_neg
    deriv_symmetricPotentialLowerMills_nonneg monotone_deriv_symmetricPotentialLowerMills
    tendsto_deriv_mul_symmetricPotentialUpperMills_atTop).2.2.2.1

/-- Uniform drift sharpness `sup_z sup_x |V'(x) * f_z(x)| = 1` under reciprocal-drift
convexity. -/
theorem sSup_range_sSup_abs_deriv_mul_indSol_eq_one {V : ℝ → ℝ}
    [hV : IsSymmetricPotential V] [IsConvexUnimodalPotential V]
    [IsReciprocalDriftConvexPotential V] :
    sSup (Set.range (fun z ↦
      sSup (Set.range (fun x ↦ |deriv V x * symmetricPotentialIndSol V z x|)))) = 1 :=
  (firstOrder_sharp_of_monotone_deriv_lowerMills hV.contDiff_one hV.even hV.integrable_exp_neg
    deriv_symmetricPotentialLowerMills_nonneg monotone_deriv_symmetricPotentialLowerMills
    tendsto_deriv_mul_symmetricPotentialUpperMills_atTop).2.2.2.2

end ReciprocalDriftSharpness

/-! ### 4. Exact Kolmogorov Factor Under One-Crossing and Integral Equivalence -/

section OneCrossingAndEquivalence

private lemma hasDerivAt_crossingAntideriv {V : ℝ → ℝ} (hV : IsSymmetricPotential V) (t : ℝ) :
    HasDerivAt (fun s ↦ symmetricPotentialPDF V s -
        4 * symmetricPotentialPDF V 0 * symmetricPotentialCDF V s * (1 - symmetricPotentialCDF V s))
      (symmetricPotentialPDF V t * potentialCrossingFn V t) t := by
  have hdp := hasDerivAt_symmetricPotentialPDF hV.contDiff_one t
  have hdF := hasDerivAt_symmetricPotentialCDF hV.contDiff_one hV.integrable_exp_neg t
  have hd_prod : HasDerivAt
      (fun s ↦ symmetricPotentialCDF V s * (1 - symmetricPotentialCDF V s))
      (symmetricPotentialPDF V t * (1 - symmetricPotentialCDF V t) +
        symmetricPotentialCDF V t * (-symmetricPotentialPDF V t)) t :=
    hdF.mul (hdF.const_sub 1)
  have heq : (fun s ↦ symmetricPotentialPDF V s -
      4 * symmetricPotentialPDF V 0 * symmetricPotentialCDF V s * (1 - symmetricPotentialCDF V s)) =
      fun s ↦ symmetricPotentialPDF V s -
        4 * symmetricPotentialPDF V 0 *
          (symmetricPotentialCDF V s * (1 - symmetricPotentialCDF V s)) := by
    ext s
    ring
  rw [heq]
  refine (hdp.sub (hd_prod.const_mul (4 * symmetricPotentialPDF V 0))).congr_deriv ?_
  rw [potentialCrossingFn_apply]
  ring

private lemma integral_pdf_mul_potentialCrossingFn {V : ℝ → ℝ}
    (hV : IsSymmetricPotential V) (x : ℝ) :
    ∫ t in (0 : ℝ)..x, symmetricPotentialPDF V t * potentialCrossingFn V t =
      symmetricPotentialPDF V x -
        4 * symmetricPotentialPDF V 0 * symmetricPotentialCDF V x *
          (1 - symmetricPotentialCDF V x) := by
  have hp_cont : Continuous (symmetricPotentialPDF V) :=
    (Real.continuous_exp.comp hV.continuous.neg).const_mul (symmetricPotentialNorm V)⁻¹
  have hF_cont : Continuous (symmetricPotentialCDF V) :=
    continuous_symmetricPotentialCDF hV.integrable_exp_neg
  have hdV_cont := continuous_deriv_potential hV
  have hK_cont : Continuous (potentialCrossingFn V) := by
    rw [potentialCrossingFn_def]
    exact (continuous_const.mul ((continuous_const.mul hF_cont).sub continuous_const)).sub hdV_cont
  have hint : IntervalIntegrable
      (fun t ↦ symmetricPotentialPDF V t * potentialCrossingFn V t) volume 0 x :=
    (hp_cont.mul hK_cont).intervalIntegrable 0 x
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_crossingAntideriv hV t) hint
  have hH0 : symmetricPotentialPDF V 0 -
      4 * symmetricPotentialPDF V 0 * symmetricPotentialCDF V 0 *
        (1 - symmetricPotentialCDF V 0) = 0 := by
    rw [symmetricPotentialCDF_zero hV.even hV.integrable_exp_neg]
    ring
  rw [hftc, hH0, sub_zero]

/-- Exact necessary and sufficient condition `C_K(V) = (4 * p_V(0))⁻¹ ↔ ∀ x ≥ 0,
0 ≤ ∫ t in 0..x, p_V(t) * K_V(t)` for attainment of the median Kolmogorov factor. -/
theorem symmetricPotentialKolmogorovFactor_eq_iff_integral_nonneg {V : ℝ → ℝ}
    [hV : IsSymmetricPotential V] [hCU : IsConvexUnimodalPotential V] :
    symmetricPotentialKolmogorovFactor V = (4 * symmetricPotentialPDF V 0)⁻¹ ↔
      ∀ x : ℝ, 0 ≤ x →
        0 ≤ ∫ t in (0 : ℝ)..x, symmetricPotentialPDF V t * potentialCrossingFn V t := by
  have hp0_pos : 0 < symmetricPotentialPDF V 0 :=
    symmetricPotentialPDF_pos hV.integrable_exp_neg 0
  have hiff_pt : ∀ x : ℝ,
      symmetricPotentialEnvelope V x ≤ (4 * symmetricPotentialPDF V 0)⁻¹ ↔
        0 ≤ ∫ t in (0 : ℝ)..x, symmetricPotentialPDF V t * potentialCrossingFn V t := by
    intro x
    have hpx_pos : 0 < symmetricPotentialPDF V x :=
      symmetricPotentialPDF_pos hV.integrable_exp_neg x
    have hprod_pos : 0 < 4 * symmetricPotentialPDF V 0 * symmetricPotentialPDF V x :=
      mul_pos (mul_pos (by norm_num) hp0_pos) hpx_pos
    have hid : ∫ t in (0 : ℝ)..x, symmetricPotentialPDF V t * potentialCrossingFn V t =
        4 * symmetricPotentialPDF V 0 * symmetricPotentialPDF V x *
          ((4 * symmetricPotentialPDF V 0)⁻¹ - symmetricPotentialEnvelope V x) := by
      rw [integral_pdf_mul_potentialCrossingFn hV x, symmetricPotentialEnvelope_apply]
      field_simp [hp0_pos.ne', hpx_pos.ne']
    rw [hid, mul_nonneg_iff_of_pos_left hprod_pos, sub_nonneg]
  constructor
  · intro heq x _
    rw [← hiff_pt x, ← heq, symmetricPotentialKolmogorovFactor_def]
    exact le_csSup (bddAbove_range_symmetricPotentialEnvelope hV hCU) ⟨x, rfl⟩
  · intro hint
    have hle_all : ∀ x : ℝ, symmetricPotentialEnvelope V x ≤ (4 * symmetricPotentialPDF V 0)⁻¹ := by
      intro x
      by_cases hx : 0 ≤ x
      · exact (hiff_pt x).mpr (hint x hx)
      · rw [← symmetricPotentialEnvelope_even hV x]
        exact (hiff_pt (-x)).mpr (hint (-x) (neg_nonneg.mpr (not_le.mp hx).le))
    refine le_antisymm ?_ inv_four_mul_pdf_zero_le_kolmogorovFactor
    rw [symmetricPotentialKolmogorovFactor_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩
    exact hle_all x

/-- Exact Kolmogorov factor `C_K(V) = (4 * p_V(0))⁻¹` for one-crossing symmetric convex
unimodal potentials. -/
theorem symmetricPotentialKolmogorovFactor_eq_of_oneCrossing {V : ℝ → ℝ}
    [hV : IsSymmetricPotential V] [hCU : IsConvexUnimodalPotential V]
    [hOC : HasOneCrossingPotential V] :
    symmetricPotentialKolmogorovFactor V = (4 * symmetricPotentialPDF V 0)⁻¹ := by
  rw [symmetricPotentialKolmogorovFactor_eq_iff_integral_nonneg]
  obtain ⟨x₀, _, h_pos, h_zero, h_neg⟩ := hOC.exists_crossing
  let H : ℝ → ℝ := fun t ↦ symmetricPotentialPDF V t -
    4 * symmetricPotentialPDF V 0 * symmetricPotentialCDF V t * (1 - symmetricPotentialCDF V t)
  have hp_cont : Continuous (symmetricPotentialPDF V) :=
    (Real.continuous_exp.comp hV.continuous.neg).const_mul (symmetricPotentialNorm V)⁻¹
  have hF_cont : Continuous (symmetricPotentialCDF V) :=
    continuous_symmetricPotentialCDF hV.integrable_exp_neg
  have hH_cont : Continuous H :=
    hp_cont.sub (((continuous_const.mul hF_cont).mul (continuous_const.sub hF_cont)))
  have hH_diff : Differentiable ℝ H := fun t ↦ (hasDerivAt_crossingAntideriv hV t).differentiableAt
  have hH_anti : AntitoneOn H (Set.Ici x₀) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici x₀) hH_cont.continuousOn
      hH_diff.differentiableOn fun t ht ↦ ?_
    rw [interior_Ici, mem_Ioi] at ht
    rw [(hasDerivAt_crossingAntideriv hV t).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos
      (symmetricPotentialPDF_pos hV.integrable_exp_neg t).le (h_neg t ht).le
  have hH_lim : Tendsto H atTop (𝓝 0) := by
    have hp_top := tendsto_symmetricPotentialPDF_atTop hV hCU
    have hF_top := tendsto_symmetricPotentialCDF_atTop hV.integrable_exp_neg
    have h1 : Tendsto (fun t ↦ 4 * symmetricPotentialPDF V 0 * symmetricPotentialCDF V t *
        (1 - symmetricPotentialCDF V t)) atTop (𝓝 0) := by
      simpa only [mul_one, sub_self, mul_zero] using
        ((tendsto_const_nhds (x := 4 * symmetricPotentialPDF V 0)).mul hF_top).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).sub hF_top)
    simpa only [sub_zero] using hp_top.sub h1
  intro x hx
  by_cases hxx₀ : x ≤ x₀
  · refine intervalIntegral.integral_nonneg hx fun t ⟨ht0, htx⟩ ↦ ?_
    refine mul_nonneg (symmetricPotentialPDF_pos hV.integrable_exp_neg t).le ?_
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · rw [potentialCrossingFn_apply, symmetricPotentialCDF_zero hV.even hV.integrable_exp_neg,
        (deriv_even_odd hV.contDiff_one hV.even).2]
      norm_num
    · rcases eq_or_lt_of_le (htx.trans hxx₀) with rfl | ht_lt
      · rw [h_zero]
      · exact (h_pos t ⟨ht_pos, ht_lt⟩).le
  · have hx₀x : x₀ ≤ x := (not_le.mp hxx₀).le
    rw [integral_pdf_mul_potentialCrossingFn hV x]
    exact le_of_tendsto hH_lim
      ((eventually_ge_atTop x).mono fun y hy ↦ hH_anti hx₀x (hx₀x.trans hy) hy)

end OneCrossingAndEquivalence

/-! ### 5. Non-Degenerate Gaussian Potential Evaluation -/

section GaussianEvaluation

/-- Exact Kolmogorov factor `C_K(x^2 / 2) = √(2 * π) / 4` for the standard quadratic potential. -/
theorem symmetricPotentialKolmogorovFactor_half_sq :
    symmetricPotentialKolmogorovFactor (fun x : ℝ ↦ x ^ 2 / 2) = √(2 * π) / 4 := by
  let V : ℝ → ℝ := fun x ↦ x ^ 2 / 2
  rw [symmetricPotentialKolmogorovFactor_eq_of_oneCrossing (V := V)]
  have hZ : symmetricPotentialNorm V = √(2 * π) := by
    rw [symmetricPotentialNorm_def]
    have hg := integral_gaussian (1 / 2 : ℝ)
    have hfun : (fun x : ℝ ↦ Real.exp (-V x)) = fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
      ext x
      simp [V]
      ring_nf
    rw [hfun, hg]
    congr 1
    field_simp
  rw [symmetricPotentialPDF_zero (by norm_num : V 0 = 0), hZ]
  have hpos : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
  field_simp [hpos.ne']

/-- Uniform first-order derivative sharpness `sup_z ‖f_z'‖_∞ = 1` on the standard quadratic
potential `V(x) = x^2 / 2`. -/
theorem sSup_range_sSup_abs_deriv_indSol_half_sq :
    sSup (Set.range (fun z ↦
      sSup ((fun x ↦ |deriv (symmetricPotentialIndSol (fun x : ℝ ↦ x ^ 2 / 2) z) x|) '' {z}ᶜ))) =
      1 :=
  sSup_range_sSup_abs_deriv_indSol_eq_one

/-- Uniform first-order drift sharpness `sup_z sup_x |x * f_z(x)| = 1` on the standard quadratic
potential `V(x) = x^2 / 2`. -/
theorem sSup_range_sSup_abs_deriv_mul_indSol_half_sq :
    sSup (Set.range (fun z ↦ sSup (Set.range (fun x ↦
      |deriv (fun x : ℝ ↦ x ^ 2 / 2) x *
        symmetricPotentialIndSol (fun x : ℝ ↦ x ^ 2 / 2) z x|)))) = 1 :=
  sSup_range_sSup_abs_deriv_mul_indSol_eq_one

end GaussianEvaluation


section PaperContinuousFactors

/-- Basic indicator Stein factor bounds and variational Kolmogorov bound under
`IsSymmetricPotential V` and `IsConvexUnimodalPotential V`. -/
theorem continuous_stein_factors_basic {V : ℝ → ℝ}
    [hV : IsSymmetricPotential V] [IsConvexUnimodalPotential V] :
    (∀ z : ℝ,
      eLpNorm (deriv (symmetricPotentialIndSol V z)) ⊤ volume ≤ 1 ∧
      sSup ((fun x ↦ |deriv (symmetricPotentialIndSol V z) x|) '' {z}ᶜ) ≤ 1 ∧
      (∀ x : ℝ, |deriv V x * symmetricPotentialIndSol V z x| ≤
        max (symmetricPotentialCDF V z) (1 - symmetricPotentialCDF V z)) ∧
      max (symmetricPotentialCDF V z) (1 - symmetricPotentialCDF V z) ≤ 1) ∧
    (∀ a : ℝ, 0 < a →
      (4 * symmetricPotentialPDF V 0)⁻¹ ≤ symmetricPotentialKolmogorovFactor V ∧
      symmetricPotentialKolmogorovFactor V ≤
        max (Real.exp (V a) / (4 * symmetricPotentialPDF V 0)) (deriv V a)⁻¹) ∧
    (symmetricPotentialKolmogorovFactor V ≤ symmetricPotentialBasicBound V ∧
      ∃! aV : ℝ, 0 < aV ∧
        Real.exp (V aV) * deriv V aV = 4 * symmetricPotentialPDF V 0 ∧
        symmetricPotentialBasicBound V = (deriv V aV)⁻¹ ∧
        symmetricPotentialBasicBound V =
          Real.exp (V aV) / (4 * symmetricPotentialPDF V 0)) := by
  refine ⟨fun z ↦ ⟨eLpNorm_deriv_symmetricPotentialIndSol_le_one_of_convexUnimodal z,
      sSup_abs_deriv_symmetricPotentialIndSol_le_one z,
      abs_deriv_mul_symmetricPotentialIndSol_le z,
      max_le (symmetricPotentialCDF_lt_one hV.integrable_exp_neg z).le
        (sub_le_self 1 (symmetricPotentialCDF_pos hV.integrable_exp_neg z).le)⟩,
    fun _ ha ↦ ⟨inv_four_mul_pdf_zero_le_kolmogorovFactor,
      symmetricPotentialKolmogorovFactor_le_max ha⟩,
    symmetricPotentialKolmogorovFactor_le_iInf, ?_⟩
  obtain ⟨aV, ⟨haV, hEq⟩, huniq⟩ := existsUnique_symmetricPotentialBasicBound_arg (V := V)
  exact ⟨aV, ⟨haV, hEq, symmetricPotentialBasicBound_eq_inv_deriv haV hEq,
    symmetricPotentialBasicBound_eq_exp_div haV hEq⟩, fun y ⟨hy, hyEq, _⟩ ↦ huniq y ⟨hy, hyEq⟩⟩

/-- Sharp first-order indicator Stein factor identities under `IsSymmetricPotential V`,
`IsConvexUnimodalPotential V`, and `IsReciprocalDriftConvexPotential V`. -/
theorem continuous_stein_factors_sharp_first_order {V : ℝ → ℝ}
    [IsSymmetricPotential V] [IsConvexUnimodalPotential V]
    [IsReciprocalDriftConvexPotential V] :
    (∀ z : ℝ, Monotone (fun x ↦ deriv V x * symmetricPotentialIndSol V z x)) ∧
    (∀ z : ℝ, sSup (Set.range (fun x ↦ |deriv V x * symmetricPotentialIndSol V z x|)) =
      max (symmetricPotentialCDF V z) (1 - symmetricPotentialCDF V z)) ∧
    (∀ z : ℝ, sSup ((fun x ↦ |deriv (symmetricPotentialIndSol V z) x|) '' {z}ᶜ) =
      max ((1 - symmetricPotentialCDF V z) * deriv (symmetricPotentialLowerMills V) z)
        (symmetricPotentialCDF V z * deriv (symmetricPotentialLowerMills V) (-z))) ∧
    sSup (Set.range (fun z ↦
      sSup ((fun x ↦ |deriv (symmetricPotentialIndSol V z) x|) '' {z}ᶜ))) = 1 ∧
    sSup (Set.range (fun z ↦
      sSup (Set.range (fun x ↦ |deriv V x * symmetricPotentialIndSol V z x|)))) = 1 :=
  ⟨monotone_deriv_mul_indSol_of_reciprocalConvex,
    sSup_abs_deriv_mul_indSol_eq,
    sSup_abs_deriv_indSol_eq,
    sSup_range_sSup_abs_deriv_indSol_eq_one,
    sSup_range_sSup_abs_deriv_mul_indSol_eq_one⟩

/-- Exact median Kolmogorov factor `C_K(V) = (4 * p_V(0))⁻¹` under `HasOneCrossingPotential V`. -/
theorem continuous_stein_factor_one_crossing {V : ℝ → ℝ}
    [IsSymmetricPotential V] [IsConvexUnimodalPotential V] [HasOneCrossingPotential V] :
    symmetricPotentialKolmogorovFactor V = (4 * symmetricPotentialPDF V 0)⁻¹ :=
  symmetricPotentialKolmogorovFactor_eq_of_oneCrossing

/-- Hierarchy of continuous indicator Stein factors:
- Part (a): basic `L^∞` derivative and drift bounds, parametric Kolmogorov bounds, and the
  variational upper bound `C_K(V) ≤ B_V` attained at the unique solution `aV > 0` of
  `exp (V aV) * V'(aV) = 4 * p_V(0)`.
- Part (b): under `IsReciprocalDriftConvexPotential V`, monotonicity of `x ↦ V'(x) * f_z(x)` and
  sharp pointwise and uniform first-order suprema equal to `1`.
- Part (c): under `HasOneCrossingPotential V`, exact Kolmogorov factor `C_K(V) = (4 * p_V(0))⁻¹`. -/
theorem continuous_indicator_stein_factors {V : ℝ → ℝ}
    [IsSymmetricPotential V] [IsConvexUnimodalPotential V] :
    ((∀ z : ℝ,
        eLpNorm (deriv (symmetricPotentialIndSol V z)) ⊤ volume ≤ 1 ∧
        sSup ((fun x ↦ |deriv (symmetricPotentialIndSol V z) x|) '' {z}ᶜ) ≤ 1 ∧
        (∀ x : ℝ, |deriv V x * symmetricPotentialIndSol V z x| ≤
          max (symmetricPotentialCDF V z) (1 - symmetricPotentialCDF V z)) ∧
        max (symmetricPotentialCDF V z) (1 - symmetricPotentialCDF V z) ≤ 1) ∧
      (∀ a : ℝ, 0 < a →
        (4 * symmetricPotentialPDF V 0)⁻¹ ≤ symmetricPotentialKolmogorovFactor V ∧
        symmetricPotentialKolmogorovFactor V ≤
          max (Real.exp (V a) / (4 * symmetricPotentialPDF V 0)) (deriv V a)⁻¹) ∧
      (symmetricPotentialKolmogorovFactor V ≤ symmetricPotentialBasicBound V ∧
        ∃! aV : ℝ, 0 < aV ∧
          Real.exp (V aV) * deriv V aV = 4 * symmetricPotentialPDF V 0 ∧
          symmetricPotentialBasicBound V = (deriv V aV)⁻¹ ∧
          symmetricPotentialBasicBound V =
            Real.exp (V aV) / (4 * symmetricPotentialPDF V 0))) ∧
    (IsReciprocalDriftConvexPotential V →
      (∀ z : ℝ, Monotone (fun x ↦ deriv V x * symmetricPotentialIndSol V z x)) ∧
      (∀ z : ℝ, sSup (Set.range (fun x ↦ |deriv V x * symmetricPotentialIndSol V z x|)) =
        max (symmetricPotentialCDF V z) (1 - symmetricPotentialCDF V z)) ∧
      (∀ z : ℝ, sSup ((fun x ↦ |deriv (symmetricPotentialIndSol V z) x|) '' {z}ᶜ) =
        max ((1 - symmetricPotentialCDF V z) * deriv (symmetricPotentialLowerMills V) z)
          (symmetricPotentialCDF V z * deriv (symmetricPotentialLowerMills V) (-z))) ∧
      sSup (Set.range (fun z ↦
        sSup ((fun x ↦ |deriv (symmetricPotentialIndSol V z) x|) '' {z}ᶜ))) = 1 ∧
      sSup (Set.range (fun z ↦
        sSup (Set.range (fun x ↦ |deriv V x * symmetricPotentialIndSol V z x|)))) = 1) ∧
    (HasOneCrossingPotential V →
      symmetricPotentialKolmogorovFactor V = (4 * symmetricPotentialPDF V 0)⁻¹) :=
  ⟨continuous_stein_factors_basic,
    fun _ ↦ continuous_stein_factors_sharp_first_order,
    fun _ ↦ continuous_stein_factor_one_crossing⟩

/-- Exact necessary and sufficient integral crossing criterion for attainment of the median
Kolmogorov factor `C_K(V) = (4 * p_V(0))⁻¹`. -/
theorem continuous_stein_factor_integral_crossing_iff {V : ℝ → ℝ}
    [IsSymmetricPotential V] [IsConvexUnimodalPotential V] :
    symmetricPotentialKolmogorovFactor V = (4 * symmetricPotentialPDF V 0)⁻¹ ↔
      ∀ x : ℝ, 0 ≤ x →
        0 ≤ ∫ t in (0 : ℝ)..x, symmetricPotentialPDF V t * potentialCrossingFn V t :=
  symmetricPotentialKolmogorovFactor_eq_iff_integral_nonneg

/-- Identification of `symmetricPotentialCDF (fun x ↦ x ^ 2 / 2) z` with the standard
normal cumulative probability `(gaussianReal 0 1).real (Set.Iic z)`. -/
theorem gaussian_half_sq_cdf_eq (z : ℝ) :
    symmetricPotentialCDF (fun x : ℝ ↦ x ^ 2 / 2) z = (gaussianReal 0 1).real (Set.Iic z) := by
  let V : ℝ → ℝ := fun x ↦ x ^ 2 / 2
  have hZ : symmetricPotentialNorm V = √(2 * π) := by
    rw [symmetricPotentialNorm_def]
    have hg := integral_gaussian (1 / 2 : ℝ)
    have hfun : (fun x : ℝ ↦ Real.exp (-V x)) =
        fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
      ext x
      simp only [V]
      ring_nf
    rw [hfun, hg]
    congr 1
    field_simp
  have hpdf : symmetricPotentialPDF V = gaussianPDFReal 0 1 := by
    ext t
    rw [symmetricPotentialPDF_apply, hZ, gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero, neg_div]
    simp only [V]
  have hint : IntegrableOn (gaussianPDFReal 0 1) (Set.Iic z) volume :=
    (integrable_gaussianPDFReal 0 1).integrableOn
  have hof : ENNReal.ofReal (∫ x in Set.Iic z, gaussianPDFReal 0 1 x) =
      gaussianReal 0 1 (Set.Iic z) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun x ↦ gaussianPDFReal_nonneg 0 1 x),
      gaussianReal_apply 0 one_ne_zero (Set.Iic z)]
    refine lintegral_congr fun x ↦ ?_
    rw [gaussianPDF_def]
  have hnn : 0 ≤ ∫ x in Set.Iic z, gaussianPDFReal 0 1 x :=
    setIntegral_nonneg measurableSet_Iic fun x _ ↦ gaussianPDFReal_nonneg 0 1 x
  rw [symmetricPotentialCDF_apply, hpdf, measureReal_def, ← hof, ENNReal.toReal_ofReal hnn]

/-- Classical standard Gaussian indicator Stein ODE (`eq:intro-normal-stein`): for `x ≠ z`,
`f_z'(x) - x * f_z(x) = indicator (Iic z) 1 x - (gaussianReal 0 1).real (Iic z)`. -/
theorem gaussian_half_sq_indicator_stein_ode {z x : ℝ} (hx : x ≠ z) :
    deriv (symmetricPotentialIndSol (fun t : ℝ ↦ t ^ 2 / 2) z) x -
        x * symmetricPotentialIndSol (fun t : ℝ ↦ t ^ 2 / 2) z x =
      Set.indicator (Set.Iic z) (fun _ ↦ (1 : ℝ)) x - (gaussianReal 0 1).real (Set.Iic z) := by
  have hode := (continuous_indicator_stein_ode (V := fun t : ℝ ↦ t ^ 2 / 2) z).2.2.2 x hx
  have hd : deriv (fun t : ℝ ↦ t ^ 2 / 2) x = x := by
    have h : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
      simpa using (hasDerivAt_pow 2 x).div_const 2
    exact h.deriv
  rw [symmetricPotentialSteinOp_apply, hd] at hode
  rwa [gaussian_half_sq_cdf_eq z] at hode

/-- Classical Gaussian Stein factors for `V(x) = x ^ 2 / 2`: Kolmogorov solution factor
`√(2 * π) / 4`, indicator supremum form `⨆ z, ⨆ x, |f_z(x)| = √(2 * π) / 4`, and uniform sharp
first-order derivative and drift factors equal to `1`. -/
theorem gaussian_half_sq_stein_factors :
    symmetricPotentialKolmogorovFactor (fun x : ℝ ↦ x ^ 2 / 2) = √(2 * π) / 4 ∧
    (⨆ z : ℝ, ⨆ x : ℝ,
      |symmetricPotentialIndSol (fun x : ℝ ↦ x ^ 2 / 2) z x|) = √(2 * π) / 4 ∧
    sSup (Set.range (fun z ↦ sSup ((fun x ↦
      |deriv (symmetricPotentialIndSol (fun x : ℝ ↦ x ^ 2 / 2) z) x|) '' {z}ᶜ))) = 1 ∧
    sSup (Set.range (fun z ↦ sSup (Set.range (fun x ↦
      |deriv (fun x : ℝ ↦ x ^ 2 / 2) x *
        symmetricPotentialIndSol (fun x : ℝ ↦ x ^ 2 / 2) z x|)))) = 1 := by
  refine ⟨symmetricPotentialKolmogorovFactor_half_sq, ?_,
    sSup_range_sSup_abs_deriv_indSol_half_sq,
    sSup_range_sSup_abs_deriv_mul_indSol_half_sq⟩
  have hconv : (fun z : ℝ ↦ ⨆ x : ℝ,
      |symmetricPotentialIndSol (fun x : ℝ ↦ x ^ 2 / 2) z x|) =
      symmetricPotentialEnvelope (fun x : ℝ ↦ x ^ 2 / 2) :=
    funext fun z ↦ continuous_envelope_eq_iSup_indSol z
  change sSup (Set.range (fun z : ℝ ↦ ⨆ x : ℝ,
      |symmetricPotentialIndSol (fun x : ℝ ↦ x ^ 2 / 2) z x|)) = √(2 * π) / 4
  rw [hconv, ← symmetricPotentialKolmogorovFactor_def]
  exact symmetricPotentialKolmogorovFactor_half_sq

end PaperContinuousFactors

end Papers.arxiv_2609_25380
