module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu. N. Berdinsky, "Algebraic Completeness
   of Feynman Premeasures: The Henstock-Kurzweil Path Integral and Operator Wick Calculus in
   Lean 4", arXiv:2610.37346 (v1), https://arxiv.org/abs/2610.37346v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_37346.CylindricalDivisions
public import Mathlib.Analysis.BoxIntegral.Integrability
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# The Oscillating Gaussian Premeasure and the Diagonal Free Field

Formalization of Section 6 of Yu. N. Berdinsky, *"Algebraic Completeness of Feynman Premeasures:
The Henstock–Kurzweil Path Integral and Operator Wick Calculus in Lean 4"* (`arXiv:2610.37346v1`).

## Main declarations

- `Papers.arxiv_2610_37346.dEps`, `Papers.arxiv_2610_37346.Gpart`,
  `Papers.arxiv_2610_37346.oscillatory_tail_bound`, `Papers.arxiv_2610_37346.cauchy_bound`,
  `Papers.arxiv_2610_37346.tail_full`, `Papers.arxiv_2610_37346.approx_bound`: Abelian
  damping exponent, truncated Gaussian/Fresnel integrals, and uniform non-stationary-phase tail
  bounds.
- `Papers.arxiv_2610_37346.fresnelKernel`, `Papers.arxiv_2610_37346.fresnelValue1`,
  `Papers.arxiv_2610_37346.fresnel_bound`, `Papers.arxiv_2610_37346.fresnel_one_dim`:
  quantitative and asymptotic one-dimensional Fresnel integral formulas without Wick rotation.
- `Papers.arxiv_2610_37346.oscKernel`, `Papers.arxiv_2610_37346.fresnelValue`,
  `Papers.arxiv_2610_37346.fresnel_multi`, `Papers.arxiv_2610_37346.oscGaussianPremeasure`,
  `Papers.arxiv_2610_37346.oscGaussianPremeasureNormalized`,
  `Papers.arxiv_2610_37346.oscGaussian_projectivelyConsistent`,
  `Papers.arxiv_2610_37346.oscGaussianNormalized_projectivelyConsistent`: oscillating Gaussian
  premeasure on product sets and projective Kolmogorov consistency.
- `Papers.arxiv_2610_37346.freeFieldAction`, `Papers.arxiv_2610_37346.freeFieldHKIntegral`,
  `Papers.arxiv_2610_37346.freeFieldHKIntegral_cyl`,
  `Papers.arxiv_2610_37346.freeField_fresnel_formula`: Henstock–Kurzweil integrability of the
  diagonal free field on bounded boxes and box cylinders, and the diagonal Fresnel determinant
  formula.

## Source correspondence

`InfiniteHK3F_en.tex` (`arXiv:2610.37346v1`, Section 6):
- `\label{thm:tail}`: `oscillatory_tail_bound`.
- `\label{thm:fresnel1}`: `approx_bound`, `tail_full`, `integral_dEps`, `cpow_half_mul_I`,
  `continuousAt_gaussian_value`, `fresnel_bound`, `fresnel_one_dim`.
- `\label{thm:consistency}`, `\label{eq:kolmogorov}`: `oscGaussianPremeasure`,
  `oscGaussianPremeasureNormalized`, `oscGaussian_projectivelyConsistent`,
  `oscGaussianNormalized_projectivelyConsistent`.
- `\label{thm:exists}`: `freeFieldAction`, `oscKernel_coords`, `freeFieldHKIntegral`,
  `freeFieldHKIntegral_cyl`.
- `\label{thm:fresnelfree}`: `fresnel_multi`, `freeField_fresnel_formula`.

## Formalization Notes

None.
-/

public section

noncomputable section

open BoxIntegral Complex Filter MeasureTheory Topology intervalIntegral
open scoped ENNReal Real

namespace Papers.arxiv_2610_37346

section OneDimFresnel

/-- Regularized complex exponent coefficient `d_ε = ε - i a / 2`: for `ε > 0` it defines an
absolutely convergent damped Gaussian, and at `ε = 0` the purely oscillating Fresnel kernel. -/
def dEps (a ε : ℝ) : ℂ :=
  (ε : ℂ) - ((a / 2 : ℝ) : ℂ) * Complex.I

/-- Definitional unfolding of `dEps`. -/
theorem dEps_def (a ε : ℝ) :
    dEps a ε = (ε : ℂ) - ((a / 2 : ℝ) : ℂ) * Complex.I :=
  by rfl

@[simp]
theorem dEps_re (a ε : ℝ) : (dEps a ε).re = ε := by
  simp [dEps_def]

@[simp]
theorem dEps_im (a ε : ℝ) : (dEps a ε).im = -(a / 2) := by
  simp [dEps_def]

/-- Lower bound `a / 2 ≤ ‖dEps a ε‖` uniform in the real damping `ε`. -/
theorem norm_dEps_ge (a ε : ℝ) (ha : 0 < a) : a / 2 ≤ ‖dEps a ε‖ := by
  have h := Complex.abs_im_le_norm (dEps a ε)
  rw [dEps_im, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < a / 2)] at h
  exact h

/-- Non-vanishing of `dEps a ε` whenever `a > 0`. -/
theorem dEps_ne_zero (a ε : ℝ) (ha : 0 < a) : dEps a ε ≠ 0 := by
  intro h
  have h2 := norm_dEps_ge a ε ha
  rw [h, norm_zero] at h2
  linarith

/-- Symmetric truncation `∫_{-R}^R exp(-d x²) dx`. -/
def Gpart (d : ℂ) (R : ℝ) : ℂ :=
  ∫ x in (-R)..R, Complex.exp (-d * (x : ℂ) ^ 2)

/-- Definitional unfolding of `Gpart`. -/
theorem Gpart_def (d : ℂ) (R : ℝ) :
    Gpart d R = ∫ x in (-R)..R, Complex.exp (-d * (x : ℂ) ^ 2) :=
  by rfl

/-- Non-stationary-phase tail bound: for `d ≠ 0` with `0 ≤ d.re` and `0 < R ≤ S`, integration by
parts yields `‖∫_R^S exp(-d x²) dx‖ ≤ 1 / (‖d‖ R)`, uniformly in the damping `d.re ≥ 0`. -/
theorem oscillatory_tail_bound (d : ℂ) (hd : d ≠ 0) (hre : 0 ≤ d.re) (R S : ℝ)
    (hR : 0 < R) (hRS : R ≤ S) :
    ‖∫ x in R..S, Complex.exp (-d * (x : ℂ) ^ 2)‖ ≤ 1 / (‖d‖ * R) := by
  have hdn : 0 < ‖d‖ := norm_pos_iff.2 hd
  have hIcc : Set.uIcc R S = Set.Icc R S := Set.uIcc_of_le hRS
  have hxpos : ∀ x ∈ Set.uIcc R S, 0 < x := by
    intro x hx
    rw [hIcc] at hx
    exact lt_of_lt_of_le hR hx.1
  let u : ℝ → ℂ := fun x ↦ Complex.exp (-d * (x : ℂ) ^ 2)
  let u' : ℝ → ℂ := fun x ↦ -2 * d * (x : ℂ) * Complex.exp (-d * (x : ℂ) ^ 2)
  let v : ℝ → ℂ := fun x ↦ -1 / (2 * d * (x : ℂ))
  let v' : ℝ → ℂ := fun x ↦ 1 / (2 * d * (x : ℂ) ^ 2)
  have hderiv : ∀ x : ℝ, HasDerivAt u (u' x) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ ↦ -d * (y : ℂ) ^ 2) (-2 * d * (x : ℂ)) x := by
      have hof : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt (x := x)
      have h2 := hof.pow 2
      simpa [mul_comm, mul_assoc, mul_left_comm] using h2.const_mul (-d)
    have h3 := h1.cexp
    convert h3 using 1
    dsimp [u']
    ring
  have hvderiv : ∀ x ∈ Set.uIcc R S, HasDerivAt v (v' x) x := by
    intro x hx
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt (hxpos x hx))
    have h0 : HasDerivAt (fun y : ℝ ↦ 2 * d * (y : ℂ)) (2 * d) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt (x := x)
      simpa using h1.const_mul (2 * d)
    have hne : (2 * d * (x : ℂ)) ≠ 0 := by simp [hd, hx0]
    have h2 := (hasDerivAt_const x (-1 : ℂ)).div h0 hne
    convert h2 using 1
    dsimp [v']
    field_simp
    ring
  have hcontv' : ContinuousOn v' (Set.uIcc R S) := by
    refine ContinuousOn.div continuousOn_const (by fun_prop) ?_
    intro x hx
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt (hxpos x hx))
    simp [hd, hx0]
  have hcontu : Continuous u := by dsimp [u]; fun_prop
  have hcontu' : ContinuousOn u' (Set.uIcc R S) := by
    apply Continuous.continuousOn
    dsimp [u']
    fun_prop
  have hkey :
      ∫ x in R..S, v x * u' x = v S * u S - v R * u R - ∫ x in R..S, v' x * u x :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul hvderiv (fun x _ ↦ hderiv x)
      hcontv'.intervalIntegrable hcontu'.intervalIntegrable
  have heq : (∫ x in R..S, Complex.exp (-d * (x : ℂ) ^ 2)) = ∫ x in R..S, v x * u' x := by
    refine intervalIntegral.integral_congr ?_
    intro x hx
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt (hxpos x hx))
    dsimp [v, u']
    field_simp
  have hunorm : ∀ x : ℝ, ‖u x‖ ≤ 1 := by
    intro x
    dsimp [u]
    rw [Complex.norm_exp]
    have h : (-d * (x : ℂ) ^ 2).re = -(d.re * x ^ 2) := by
      rw [show (-d * (x : ℂ) ^ 2) = (((x ^ 2 : ℝ)) : ℂ) * (-d) by push_cast; ring,
        Complex.re_ofReal_mul, Complex.neg_re]
      ring
    rw [h]
    exact Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
  have hvnorm : ∀ x : ℝ, 0 < x → ‖v x‖ = 1 / (2 * ‖d‖ * x) := by
    intro x hx
    dsimp [v]
    rw [norm_div, norm_mul, norm_mul]
    simp [abs_of_pos hx]
  have hv'norm : ∀ x : ℝ, 0 < x → ‖v' x‖ = 1 / (2 * ‖d‖ * x ^ 2) := by
    intro x hx
    dsimp [v']
    rw [norm_div, norm_mul, norm_mul]
    simp [abs_of_pos hx]
  have hSpos : (0 : ℝ) < S := lt_of_lt_of_le hR hRS
  have hintbound : ‖∫ x in R..S, v' x * u x‖ ≤ (1 / (2 * ‖d‖)) * (1 / R - 1 / S) := by
    have h1 : ‖∫ x in R..S, v' x * u x‖ ≤ ∫ x in R..S, ‖v' x * u x‖ :=
      intervalIntegral.norm_integral_le_integral_norm hRS
    have hcont2 : ContinuousOn (fun x : ℝ ↦ ‖v' x * u x‖) (Set.uIcc R S) :=
      (hcontv'.mul hcontu.continuousOn).norm
    have hcont3 : ContinuousOn (fun x : ℝ ↦ 1 / (2 * ‖d‖ * x ^ 2)) (Set.uIcc R S) := by
      refine ContinuousOn.div continuousOn_const (by fun_prop) ?_
      intro x hx
      have := hxpos x hx
      positivity
    have h2 : ∫ x in R..S, ‖v' x * u x‖ ≤ ∫ x in R..S, 1 / (2 * ‖d‖ * x ^ 2) := by
      refine intervalIntegral.integral_mono_on hRS hcont2.intervalIntegrable
        hcont3.intervalIntegrable ?_
      intro x hx
      have hx' : 0 < x := lt_of_lt_of_le hR hx.1
      rw [norm_mul, hv'norm x hx']
      calc 1 / (2 * ‖d‖ * x ^ 2) * ‖u x‖
          ≤ 1 / (2 * ‖d‖ * x ^ 2) * 1 := mul_le_mul_of_nonneg_left (hunorm x) (by positivity)
        _ = 1 / (2 * ‖d‖ * x ^ 2) := by ring
    have h3 : ∫ x in R..S, 1 / (2 * ‖d‖ * x ^ 2) = (1 / (2 * ‖d‖)) * (1 / R - 1 / S) := by
      have hxne : ∀ x ∈ Set.uIcc R S, x ≠ 0 := fun x hx ↦ ne_of_gt (hxpos x hx)
      have hderiv2 : ∀ x ∈ Set.uIcc R S,
          HasDerivAt (fun y : ℝ ↦ -1 / (2 * ‖d‖ * y)) (1 / (2 * ‖d‖ * x ^ 2)) x := by
        intro x hx
        have hne : (2 * ‖d‖ * x) ≠ 0 := by
          have := hxne x hx
          positivity
        have h0 : HasDerivAt (fun y : ℝ ↦ 2 * ‖d‖ * y) (2 * ‖d‖) x := by
          simpa using (hasDerivAt_id x).const_mul (2 * ‖d‖)
        have h4 := (hasDerivAt_const x (-1 : ℝ)).div h0 hne
        convert h4 using 1
        field_simp
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv2 hcont3.intervalIntegrable]
      field_simp
      ring
    linarith [h1, h2, h3.le, h3.ge]
  rw [heq, hkey]
  have hb1 : ‖v S * u S‖ ≤ 1 / (2 * ‖d‖ * S) := by
    rw [norm_mul, hvnorm S hSpos]
    calc 1 / (2 * ‖d‖ * S) * ‖u S‖
        ≤ 1 / (2 * ‖d‖ * S) * 1 := mul_le_mul_of_nonneg_left (hunorm S) (by positivity)
      _ = 1 / (2 * ‖d‖ * S) := by ring
  have hb2 : ‖v R * u R‖ ≤ 1 / (2 * ‖d‖ * R) := by
    rw [norm_mul, hvnorm R hR]
    calc 1 / (2 * ‖d‖ * R) * ‖u R‖
        ≤ 1 / (2 * ‖d‖ * R) * 1 := mul_le_mul_of_nonneg_left (hunorm R) (by positivity)
      _ = 1 / (2 * ‖d‖ * R) := by ring
  have htri : ‖v S * u S - v R * u R - ∫ x in R..S, v' x * u x‖
      ≤ ‖v S * u S‖ + ‖v R * u R‖ + ‖∫ x in R..S, v' x * u x‖ := by
    calc ‖v S * u S - v R * u R - ∫ x in R..S, v' x * u x‖
        ≤ ‖v S * u S - v R * u R‖ + ‖∫ x in R..S, v' x * u x‖ := norm_sub_le _ _
      _ ≤ (‖v S * u S‖ + ‖v R * u R‖) + ‖∫ x in R..S, v' x * u x‖ := by
          gcongr
          exact norm_sub_le _ _
  have hfinal : 1 / (2 * ‖d‖ * S) + 1 / (2 * ‖d‖ * R) + (1 / (2 * ‖d‖)) * (1 / R - 1 / S)
      = 1 / (‖d‖ * R) := by
    field_simp
    ring
  linarith [htri, hb1, hb2, hintbound, hfinal.le, hfinal.ge]

/-- Cauchy estimate for the symmetric truncations `Gpart d R`. -/
theorem cauchy_bound (d : ℂ) (hd : d ≠ 0) (hre : 0 ≤ d.re) (R S : ℝ) (hR : 0 < R) (hRS : R ≤ S) :
    ‖Gpart d S - Gpart d R‖ ≤ 2 / (‖d‖ * R) := by
  have hcont : Continuous (fun x : ℝ ↦ Complex.exp (-d * (x : ℂ) ^ 2)) := by fun_prop
  have hsym : (∫ x in (-S)..(-R), Complex.exp (-d * (x : ℂ) ^ 2))
      = ∫ x in R..S, Complex.exp (-d * (x : ℂ) ^ 2) := by
    rw [← intervalIntegral.integral_comp_neg (fun x : ℝ ↦ Complex.exp (-d * (x : ℂ) ^ 2))]
    simp
  have h1 : (∫ x in (-S)..(-R), Complex.exp (-d * (x : ℂ) ^ 2))
      + (∫ x in (-R)..R, Complex.exp (-d * (x : ℂ) ^ 2))
      = ∫ x in (-S)..R, Complex.exp (-d * (x : ℂ) ^ 2) :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  have h2 : (∫ x in (-S)..R, Complex.exp (-d * (x : ℂ) ^ 2))
      + (∫ x in R..S, Complex.exp (-d * (x : ℂ) ^ 2))
      = ∫ x in (-S)..S, Complex.exp (-d * (x : ℂ) ^ 2) :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  have hsplit : Gpart d S - Gpart d R = 2 * ∫ x in R..S, Complex.exp (-d * (x : ℂ) ^ 2) := by
    rw [Gpart_def, Gpart_def, ← h2, ← h1, hsym]
    ring
  rw [hsplit, norm_mul]
  have h := oscillatory_tail_bound d hd hre R S hR hRS
  simp only [Complex.norm_ofNat]
  calc (2 : ℝ) * ‖∫ x in R..S, Complex.exp (-d * (x : ℂ) ^ 2)‖
      ≤ 2 * (1 / (‖d‖ * R)) := by linarith
    _ = 2 / (‖d‖ * R) := by ring

/-- Tail bound for the absolutely convergent damped Gaussian integral when `0 < d.re`. -/
theorem tail_full (d : ℂ) (hre : 0 < d.re) {R : ℝ} (hR : 0 < R) :
    ‖(∫ x : ℝ, Complex.exp (-d * (x : ℂ) ^ 2)) - Gpart d R‖ ≤ 2 / (‖d‖ * R) := by
  have hd : d ≠ 0 := by
    intro h
    rw [h] at hre
    simp at hre
  have hint : Integrable (fun x : ℝ ↦ Complex.exp (-d * (x : ℂ) ^ 2)) :=
    integrable_cexp_neg_mul_sq hre
  have htend : Tendsto (fun S : ℝ ↦ Gpart d S) atTop
      (𝓝 (∫ x : ℝ, Complex.exp (-d * (x : ℂ) ^ 2))) := by
    apply MeasureTheory.intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  have h2 : Tendsto (fun S : ℝ ↦ ‖Gpart d S - Gpart d R‖) atTop
      (𝓝 ‖(∫ x : ℝ, Complex.exp (-d * (x : ℂ) ^ 2)) - Gpart d R‖) :=
    (htend.sub tendsto_const_nhds).norm
  refine le_of_tendsto h2 ?_
  filter_upwards [eventually_ge_atTop R] with S hS
  exact cauchy_bound d hd hre.le R S hR hS

/-- Error bound between the purely oscillating truncation and the damped truncation on `[-R, R]`. -/
theorem approx_bound (a : ℝ) (ε : ℝ) (hε : 0 ≤ ε) {R : ℝ} (hR : 0 < R) :
    ‖Gpart (dEps a 0) R - Gpart (dEps a ε) R‖ ≤ 2 * R * (1 - Real.exp (-(ε * R ^ 2))) := by
  have hcont1 : Continuous (fun x : ℝ ↦ Complex.exp (-(dEps a 0) * (x : ℂ) ^ 2)) := by fun_prop
  have hcont2 : Continuous (fun x : ℝ ↦ Complex.exp (-(dEps a ε) * (x : ℂ) ^ 2)) := by fun_prop
  have hsub : Gpart (dEps a 0) R - Gpart (dEps a ε) R
      = ∫ x in (-R)..R, (Complex.exp (-(dEps a 0) * (x : ℂ) ^ 2)
          - Complex.exp (-(dEps a ε) * (x : ℂ) ^ 2)) := by
    rw [Gpart_def, Gpart_def, intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _)
      (hcont2.intervalIntegrable _ _)]
  rw [hsub]
  have hbd : ∀ x ∈ Set.uIoc (-R) R,
      ‖Complex.exp (-(dEps a 0) * (x : ℂ) ^ 2) - Complex.exp (-(dEps a ε) * (x : ℂ) ^ 2)‖
        ≤ 1 - Real.exp (-(ε * R ^ 2)) := by
    intro x hx
    have hxR : |x| ≤ R := by
      rw [Set.uIoc_of_le (by linarith : (-R : ℝ) ≤ R)] at hx
      rw [abs_le]
      exact ⟨hx.1.le, hx.2⟩
    have hx2 : x ^ 2 ≤ R ^ 2 := by
      have h := abs_le.1 hxR
      nlinarith [h.1, h.2]
    have hfac : Complex.exp (-(dEps a ε) * (x : ℂ) ^ 2)
        = Complex.exp (-(dEps a 0) * (x : ℂ) ^ 2) * Complex.exp (-((ε : ℂ) * (x : ℂ) ^ 2)) := by
      rw [← Complex.exp_add]
      congr 1
      simp [dEps_def]
      ring
    rw [hfac, ← mul_one (Complex.exp (-(dEps a 0) * (x : ℂ) ^ 2)), mul_assoc, ← mul_sub, norm_mul]
    have hnorm1 : ‖Complex.exp (-(dEps a 0) * (x : ℂ) ^ 2)‖ = 1 := by
      rw [Complex.norm_exp]
      have h0 : (-(dEps a 0) * (x : ℂ) ^ 2).re = 0 := by
        rw [show (-(dEps a 0) * (x : ℂ) ^ 2) = (((x ^ 2 : ℝ)) : ℂ) * (-(dEps a 0)) by
          push_cast; ring, Complex.re_ofReal_mul, Complex.neg_re, dEps_re]
        ring
      rw [h0, Real.exp_zero]
    rw [hnorm1, one_mul, one_mul]
    have hexp_le : Real.exp (-(ε * x ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
    have h1 :
        ‖(1 : ℂ) - Complex.exp (-((ε : ℂ) * (x : ℂ) ^ 2))‖ = 1 - Real.exp (-(ε * x ^ 2)) := by
      have h2 : (1 : ℂ) - Complex.exp (-((ε : ℂ) * (x : ℂ) ^ 2))
          = ((1 - Real.exp (-(ε * x ^ 2)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp, Complex.ofReal_neg]
        push_cast
        ring
      rw [h2, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - Real.exp (-(ε * x ^ 2)))]
    rw [h1]
    have hmono : Real.exp (-(ε * R ^ 2)) ≤ Real.exp (-(ε * x ^ 2)) :=
      Real.exp_le_exp.2 (by nlinarith)
    linarith
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  calc ‖∫ x in (-R)..R, (Complex.exp (-(dEps a 0) * (x : ℂ) ^ 2)
          - Complex.exp (-(dEps a ε) * (x : ℂ) ^ 2))‖
      ≤ (1 - Real.exp (-(ε * R ^ 2))) * |R - (-R)| := hle
    _ = 2 * R * (1 - Real.exp (-(ε * R ^ 2))) := by
        rw [show R - (-R) = 2 * R by ring, abs_of_pos (by linarith : (0 : ℝ) < 2 * R)]
        ring

/-- One-dimensional oscillating Fresnel kernel `x ↦ exp(i a x² / 2)`. -/
def fresnelKernel (a : ℝ) (x : ℝ) : ℂ :=
  Complex.exp (-(dEps a 0) * (x : ℂ) ^ 2)

/-- Definitional unfolding of `fresnelKernel`. -/
theorem fresnelKernel_def (a x : ℝ) :
    fresnelKernel a x = Complex.exp (-(dEps a 0) * (x : ℂ) ^ 2) :=
  by rfl

/-- Explicit imaginary-exponential form of `fresnelKernel`. -/
theorem fresnelKernel_eq (a x : ℝ) :
    fresnelKernel a x = Complex.exp (Complex.I * ((a / 2 : ℝ) : ℂ) * (x : ℂ) ^ 2) := by
  rw [fresnelKernel_def, dEps_def]
  congr 1
  push_cast
  ring

/-- Unit-modulus identity `‖fresnelKernel a x‖ = 1` for real `a` and `x`. -/
theorem norm_fresnelKernel (a x : ℝ) : ‖fresnelKernel a x‖ = 1 := by
  rw [fresnelKernel_def, Complex.norm_exp]
  have h0 : (-(dEps a 0) * (x : ℂ) ^ 2).re = 0 := by
    rw [show (-(dEps a 0) * (x : ℂ) ^ 2) = (((x ^ 2 : ℝ)) : ℂ) * (-(dEps a 0)) by
      push_cast; ring, Complex.re_ofReal_mul, Complex.neg_re, dEps_re]
    ring
  rw [h0, Real.exp_zero]

/-- Continuity of `fresnelKernel a`. -/
@[fun_prop]
theorem continuous_fresnelKernel (a : ℝ) : Continuous (fresnelKernel a) := by
  rw [funext (fresnelKernel_def a)]
  fun_prop

/-- Value of the one-dimensional Fresnel integral: `√(2π / a) · exp(iπ / 4)`. -/
def fresnelValue1 (a : ℝ) : ℂ :=
  (Real.sqrt (2 * Real.pi / a) : ℂ) * Complex.exp (Complex.I * (Real.pi / 4))

/-- Definitional unfolding of `fresnelValue1`. -/
theorem fresnelValue1_def (a : ℝ) :
    fresnelValue1 a = (Real.sqrt (2 * Real.pi / a) : ℂ) * Complex.exp (Complex.I * (Real.pi / 4)) :=
  by rfl

/-- Non-vanishing of `fresnelValue1 a` for `a > 0`. -/
theorem fresnelValue1_ne_zero {a : ℝ} (ha : 0 < a) : fresnelValue1 a ≠ 0 := by
  rw [fresnelValue1_def]
  refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
  simp only [ne_eq, Complex.ofReal_eq_zero]
  exact (Real.sqrt_pos.2 (by positivity)).ne'

/-- Principal complex square root of `r i` for `r > 0`. -/
theorem cpow_half_mul_I (r : ℝ) (hr : 0 < r) :
    ((r : ℂ) * Complex.I) ^ (1 / 2 : ℂ)
      = (Real.sqrt r : ℂ) * Complex.exp (Complex.I * (Real.pi / 4)) := by
  have hz : ((r : ℂ) * Complex.I) ≠ 0 := by
    simp [Complex.ext_iff, ne_of_gt hr]
  rw [Complex.cpow_def_of_ne_zero hz]
  have harg : Complex.arg ((r : ℂ) * Complex.I) = Real.pi / 2 := by
    rw [Complex.arg_real_mul _ hr, Complex.arg_I]
  have habs : ‖((r : ℂ) * Complex.I)‖ = r := by
    simp [abs_of_pos hr]
  have hlog : Complex.log ((r : ℂ) * Complex.I)
      = (Real.log r : ℂ) + (Real.pi / 2 : ℝ) * Complex.I := by
    rw [Complex.log, habs, harg]
  rw [hlog]
  have h2 : ((Real.log r : ℂ) + (Real.pi / 2 : ℝ) * Complex.I) * (1 / 2 : ℂ)
      = ((Real.log r / 2 : ℝ) : ℂ) + Complex.I * (Real.pi / 4) := by
    push_cast
    ring
  rw [h2, Complex.exp_add]
  congr 1
  rw [← Complex.ofReal_exp]
  congr 1
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr]
  ring_nf

/-- Evaluation of the damped Gaussian integral `∫_ℝ exp(-(ε - i a / 2) x²) dx = (π / d_ε)^(1/2)`
for `ε > 0`. -/
theorem integral_dEps (a ε : ℝ) (hε : 0 < ε) :
    (∫ x : ℝ, Complex.exp (-(dEps a ε) * (x : ℂ) ^ 2))
      = ((Real.pi : ℂ) / dEps a ε) ^ (1 / 2 : ℂ) := by
  refine integral_gaussian_complex ?_
  rw [dEps_re]
  exact hε

/-- Quotient identity `π / dEps a 0 = (2π / a) i` for `a > 0`. -/
theorem div_dEps_zero (a : ℝ) (ha : 0 < a) :
    (Real.pi : ℂ) / dEps a 0 = ((2 * Real.pi / a : ℝ) : ℂ) * Complex.I := by
  rw [dEps_def]
  have hne : (((0 : ℝ) : ℂ) - ((a / 2 : ℝ) : ℂ) * Complex.I) ≠ 0 := by
    simp [Complex.ext_iff, ne_of_gt ha]
  have ha' : ((a : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt ha)
  rw [div_eq_iff hne]
  push_cast
  field_simp
  ring_nf
  simp [Complex.I_sq]

/-- Principal-branch identity `fresnelValue1 a = (π / dEps a 0)^(1/2)` for `a > 0`. -/
theorem fresnelValue1_eq (a : ℝ) (ha : 0 < a) :
    fresnelValue1 a = ((Real.pi : ℂ) / dEps a 0) ^ (1 / 2 : ℂ) := by
  rw [div_dEps_zero a ha, cpow_half_mul_I _ (by positivity), fresnelValue1_def]

/-- Continuity at `ε = 0` of the damped Gaussian integral value `(π / dEps a ε)^(1/2)`. -/
theorem continuousAt_gaussian_value (a : ℝ) (ha : 0 < a) :
    ContinuousAt (fun ε : ℝ ↦ ((Real.pi : ℂ) / dEps a ε) ^ (1 / 2 : ℂ)) 0 := by
  have hd : ContinuousAt (fun ε : ℝ ↦ (Real.pi : ℂ) / dEps a ε) 0 := by
    apply ContinuousAt.div continuousAt_const
    · rw [funext (dEps_def a)]
      fun_prop
    · exact dEps_ne_zero a 0 ha
  have hslit : ((Real.pi : ℂ) / dEps a 0) ∈ Complex.slitPlane := by
    rw [div_dEps_zero a ha]
    refine Or.inr ?_
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    positivity
  exact ContinuousAt.comp (g := fun w : ℂ ↦ w ^ (1 / 2 : ℂ)) (continuousAt_cpow_const hslit) hd

/-- Quantitative one-dimensional Fresnel estimate: for `a > 0` and `R > 0`,
`‖∫_{-R}^R exp(i a x² / 2) dx - √(2π / a) exp(iπ / 4)‖ ≤ 4 / (a R)`. -/
theorem fresnel_bound (a : ℝ) (ha : 0 < a) {R : ℝ} (hR : 0 < R) :
    ‖Gpart (dEps a 0) R - fresnelValue1 a‖ ≤ 4 / (a * R) := by
  refine le_of_forall_pos_le_add ?_
  intro η hη
  have hlim1 : Tendsto (fun ε : ℝ ↦ 2 * R * (1 - Real.exp (-(ε * R ^ 2)))) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ 2 * R * (1 - Real.exp (-(ε * R ^ 2)))) 0 := by
      fun_prop
    have := hc.continuousWithinAt (s := Set.Ioi (0 : ℝ))
    simpa using this.tendsto
  have hlim2 : Tendsto
      (fun ε : ℝ ↦ ‖((Real.pi : ℂ) / dEps a ε) ^ (1 / 2 : ℂ) - fresnelValue1 a‖)
      (𝓝[>] 0) (𝓝 0) := by
    have hc := (continuousAt_gaussian_value a ha).continuousWithinAt (s := Set.Ioi (0 : ℝ))
    have h1 : Tendsto (fun ε : ℝ ↦ ((Real.pi : ℂ) / dEps a ε) ^ (1 / 2 : ℂ)) (𝓝[>] 0)
        (𝓝 (((Real.pi : ℂ) / dEps a 0) ^ (1 / 2 : ℂ))) := hc.tendsto
    have h2 : Tendsto
        (fun ε : ℝ ↦ ‖((Real.pi : ℂ) / dEps a ε) ^ (1 / 2 : ℂ) - fresnelValue1 a‖)
        (𝓝[>] 0) (𝓝 ‖((Real.pi : ℂ) / dEps a 0) ^ (1 / 2 : ℂ) - fresnelValue1 a‖) :=
      (h1.sub (tendsto_const_nhds (x := fresnelValue1 a))).norm
    rwa [← fresnelValue1_eq a ha, sub_self, norm_zero] at h2
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      2 * R * (1 - Real.exp (-(ε * R ^ 2)))
        + ‖((Real.pi : ℂ) / dEps a ε) ^ (1 / 2 : ℂ) - fresnelValue1 a‖ < η := by
    have hsum := hlim1.add hlim2
    rw [add_zero] at hsum
    exact hsum.eventually (eventually_lt_nhds hη)
  obtain ⟨ε, hεlt, hεpos⟩ := (hsmall.and self_mem_nhdsWithin).exists
  have hεpos' : 0 < ε := hεpos
  have hA := approx_bound a ε hεpos'.le hR
  have hd : 0 < (dEps a ε).re := by
    rw [dEps_re]
    exact hεpos'
  have hB := tail_full (dEps a ε) hd hR
  rw [integral_dEps a ε hεpos'] at hB
  have hdn : a / 2 ≤ ‖dEps a ε‖ := norm_dEps_ge a ε ha
  have hB' : ‖((Real.pi : ℂ) / dEps a ε) ^ (1 / 2 : ℂ) - Gpart (dEps a ε) R‖ ≤ 4 / (a * R) := by
    refine hB.trans ?_
    have h1 : 2 / (‖dEps a ε‖ * R) ≤ 2 / ((a / 2) * R) := by gcongr
    have h2 : 2 / ((a / 2) * R) = 4 / (a * R) := by
      field_simp
      ring
    linarith [h1, h2.le, h2.ge]
  have htri : ‖Gpart (dEps a 0) R - fresnelValue1 a‖
      ≤ ‖Gpart (dEps a 0) R - Gpart (dEps a ε) R‖
        + ‖Gpart (dEps a ε) R - ((Real.pi : ℂ) / dEps a ε) ^ (1 / 2 : ℂ)‖
        + ‖((Real.pi : ℂ) / dEps a ε) ^ (1 / 2 : ℂ) - fresnelValue1 a‖ := by
    calc ‖Gpart (dEps a 0) R - fresnelValue1 a‖
        ≤ ‖Gpart (dEps a 0) R - Gpart (dEps a ε) R‖
          + ‖Gpart (dEps a ε) R - fresnelValue1 a‖ := by
          simpa using norm_sub_le_norm_sub_add_norm_sub (Gpart (dEps a 0) R)
            (Gpart (dEps a ε) R) (fresnelValue1 a)
      _ ≤ ‖Gpart (dEps a 0) R - Gpart (dEps a ε) R‖
          + (‖Gpart (dEps a ε) R - ((Real.pi : ℂ) / dEps a ε) ^ (1 / 2 : ℂ)‖
            + ‖((Real.pi : ℂ) / dEps a ε) ^ (1 / 2 : ℂ) - fresnelValue1 a‖) := by
          gcongr
          exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = _ := by ring
  have hswap : ‖Gpart (dEps a ε) R - ((Real.pi : ℂ) / dEps a ε) ^ (1 / 2 : ℂ)‖
      = ‖((Real.pi : ℂ) / dEps a ε) ^ (1 / 2 : ℂ) - Gpart (dEps a ε) R‖ := norm_sub_rev _ _
  rw [hswap] at htri
  linarith [htri, hA, hB', hεlt]

/-- One-dimensional Fresnel formula without Wick rotation:
`lim_{R → ∞} ∫_{-R}^R exp(i a x² / 2) dx = √(2π / a) exp(iπ / 4)` for `a > 0`. -/
theorem fresnel_one_dim (a : ℝ) (ha : 0 < a) :
    Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, fresnelKernel a x) atTop (𝓝 (fresnelValue1 a)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : ∀ R : ℝ, 0 < R →
      ‖(∫ x in (-R)..R, fresnelKernel a x) - fresnelValue1 a‖ ≤ 4 / (a * R) := by
    intro R hR
    simpa only [Gpart_def, fresnelKernel_def] using fresnel_bound a ha hR
  refine squeeze_zero' (Eventually.of_forall fun R ↦ norm_nonneg _)
    (g := fun R : ℝ ↦ 4 / (a * R)) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR using hsq R hR
  · have h1 : Tendsto (fun R : ℝ ↦ a * R) atTop atTop :=
      Filter.Tendsto.const_mul_atTop ha tendsto_id
    have h2 : Tendsto (fun R : ℝ ↦ (a * R)⁻¹) atTop (𝓝 0) := h1.inv_tendsto_atTop
    have h3 := h2.const_mul (4 : ℝ)
    rw [mul_zero] at h3
    exact h3.congr fun R ↦ by rw [div_eq_mul_inv]

end OneDimFresnel

section MultiDimAndFreeField

private theorem prod_sqrt_eq_sqrt_prod :
    ∀ (k : ℕ) (a : Fin k → ℝ), (∀ i, 0 ≤ a i) →
      ∏ i, Real.sqrt (a i) = Real.sqrt (∏ i, a i)
  | 0, _, _ => by simp
  | k + 1, a, ha => by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ,
        prod_sqrt_eq_sqrt_prod k (fun i ↦ a i.succ) (fun i ↦ ha i.succ),
        ← Real.sqrt_mul (ha 0)]

/-- Oscillating Gaussian kernel `exp((i / 2) ∑ i, aᵢ yᵢ²)` on `Fin k → ℝ` for a diagonal action
with eigenvalues `a`. -/
def oscKernel {k : ℕ} (a : Fin k → ℝ) (y : Fin k → ℝ) : ℂ :=
  ∏ i, fresnelKernel (a i) (y i)

/-- Definitional unfolding of `oscKernel`. -/
theorem oscKernel_def {k : ℕ} (a : Fin k → ℝ) (y : Fin k → ℝ) :
    oscKernel a y = ∏ i, fresnelKernel (a i) (y i) :=
  by rfl

/-- Exponential-of-quadratic-sum form of `oscKernel`. -/
theorem oscKernel_eq {k : ℕ} (a : Fin k → ℝ) (y : Fin k → ℝ) :
    oscKernel a y = Complex.exp (Complex.I * ((1 / 2 * ∑ i, a i * (y i) ^ 2 : ℝ) : ℂ)) := by
  have h : ∀ i : Fin k, fresnelKernel (a i) (y i)
      = Complex.exp (Complex.I * ((a i * (y i) ^ 2 / 2 : ℝ) : ℂ)) := by
    intro i
    rw [fresnelKernel_def, dEps_def]
    congr 1
    push_cast
    ring
  rw [oscKernel_def, Finset.prod_congr rfl (fun i (_ : i ∈ Finset.univ) ↦ h i), ← Complex.exp_sum]
  congr 1
  push_cast [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Continuity of `oscKernel a` on `Fin k → ℝ`. -/
@[fun_prop]
theorem continuous_oscKernel {k : ℕ} (a : Fin k → ℝ) : Continuous (oscKernel a) := by
  rw [funext (oscKernel_def a)]
  exact continuous_finsetProd _ fun i _ ↦ (continuous_fresnelKernel (a i)).comp (continuous_apply i)

/-- Finite-dimensional Fresnel product value `∏ i, √(2π / aᵢ) exp(iπ / 4)`. -/
def fresnelValue {k : ℕ} (a : Fin k → ℝ) : ℂ :=
  ∏ i, fresnelValue1 (a i)

/-- Definitional unfolding of `fresnelValue`. -/
theorem fresnelValue_def {k : ℕ} (a : Fin k → ℝ) :
    fresnelValue a = ∏ i, fresnelValue1 (a i) :=
  by rfl

/-- Non-vanishing of `fresnelValue a` when every eigenvalue `a i` is positive. -/
theorem fresnelValue_ne_zero {k : ℕ} {a : Fin k → ℝ} (ha : ∀ i, 0 < a i) :
    fresnelValue a ≠ 0 := by
  rw [fresnelValue_def]
  exact Finset.prod_ne_zero_iff.2 fun i _ ↦ fresnelValue1_ne_zero (ha i)

/-- Closed-form determinant expression `(2π)^{k/2} exp(iπ k / 4) (det diag(a))^{-1/2}` for
`fresnelValue a`. -/
theorem fresnelValue_eq {k : ℕ} (a : Fin k → ℝ) (ha : ∀ i, 0 < a i) :
    fresnelValue a
      = (((Real.sqrt (2 * Real.pi)) ^ k / Real.sqrt (Matrix.det (Matrix.diagonal a)) : ℝ) : ℂ)
        * Complex.exp (Complex.I * (Real.pi / 4)) ^ k := by
  rw [fresnelValue_def, Matrix.det_diagonal]
  rw [show (∏ i, fresnelValue1 (a i))
      = (∏ i, (Real.sqrt (2 * Real.pi / a i) : ℂ))
        * (Complex.exp (Complex.I * (Real.pi / 4))) ^ k by
    simp only [fresnelValue1_def]
    rw [Finset.prod_mul_distrib]
    simp]
  congr 1
  rw [← Complex.ofReal_prod]
  congr 1
  have h1 : ∀ i : Fin k,
      Real.sqrt (2 * Real.pi / a i) = Real.sqrt (2 * Real.pi) / Real.sqrt (a i) :=
    fun i ↦ Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (a i)
  have hsq : ∏ i, Real.sqrt (a i) = Real.sqrt (∏ i, a i) :=
    prod_sqrt_eq_sqrt_prod k a fun i ↦ (ha i).le
  rw [Finset.prod_congr rfl (fun i _ ↦ h1 i), Finset.prod_div_distrib, hsq]
  congr 1
  simp

/-- Multi-dimensional Fresnel formula over closed cubes `[-R, R]^k`. -/
theorem fresnel_multi {k : ℕ} (a : Fin k → ℝ) (ha : ∀ i, 0 < a i) :
    Tendsto (fun R : ℝ ↦ ∫ y in Set.univ.pi (fun _ : Fin k ↦ Set.Icc (-R) R), oscKernel a y)
      atTop (𝓝 (fresnelValue a)) := by
  have hprod : ∀ R : ℝ,
      (∫ y in Set.univ.pi (fun _ : Fin k ↦ Set.Icc (-R) R), oscKernel a y)
        = ∏ i, ∫ t in Set.Icc (-R) R, fresnelKernel (a i) t := by
    intro R
    rw [funext (oscKernel_def a),
      show (volume : Measure (Fin k → ℝ)) = Measure.pi fun _ ↦ volume from volume_pi,
      Measure.restrict_pi_pi]
    exact integral_fintype_prod_eq_prod (fun i ↦ fresnelKernel (a i))
  simp_rw [hprod]
  rw [fresnelValue_def]
  refine tendsto_finsetProd _ fun i _ ↦ ?_
  have heq : ∀ R : ℝ, 0 ≤ R → (∫ t in Set.Icc (-R) R, fresnelKernel (a i) t)
      = ∫ t in (-R)..R, fresnelKernel (a i) t := by
    intro R hR
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le (by linarith : (-R : ℝ) ≤ R)]
  refine Tendsto.congr' ?_ (fresnel_one_dim (a i) (ha i))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR using (heq R hR).symm

/-- Oscillating Gaussian premeasure `μ^{osc}(∏ᵢ sᵢ)` on product subsets of `Fin k → ℝ`. -/
def oscGaussianPremeasure {k : ℕ} (a : Fin k → ℝ) (s : Fin k → Set ℝ) : ℂ :=
  ∫ y in Set.univ.pi s, oscKernel a y

/-- Definitional unfolding of `oscGaussianPremeasure`. -/
theorem oscGaussianPremeasure_def {k : ℕ} (a : Fin k → ℝ) (s : Fin k → Set ℝ) :
    oscGaussianPremeasure a s = ∫ y in Set.univ.pi s, oscKernel a y :=
  by rfl

/-- Product factorization of `oscGaussianPremeasure a s` into one-dimensional Fresnel integrals. -/
theorem oscGaussianPremeasure_eq_prod {k : ℕ} (a : Fin k → ℝ) (s : Fin k → Set ℝ) :
    oscGaussianPremeasure a s = ∏ i, ∫ t in s i, fresnelKernel (a i) t := by
  rw [oscGaussianPremeasure_def, funext (oscKernel_def a),
    show (volume : Measure (Fin k → ℝ)) = Measure.pi fun _ ↦ volume from volume_pi,
    Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod (fun i ↦ fresnelKernel (a i))

/-- Normalized oscillating Gaussian premeasure `μ^{osc}(s) / fresnelValue a`. -/
def oscGaussianPremeasureNormalized {k : ℕ} (a : Fin k → ℝ) (s : Fin k → Set ℝ) : ℂ :=
  oscGaussianPremeasure a s / fresnelValue a

/-- Definitional unfolding of `oscGaussianPremeasureNormalized`. -/
theorem oscGaussianPremeasureNormalized_def {k : ℕ} (a : Fin k → ℝ) (s : Fin k → Set ℝ) :
    oscGaussianPremeasureNormalized a s = oscGaussianPremeasure a s / fresnelValue a :=
  by rfl

/-- Projective consistency of the oscillating Gaussian premeasure: adding one mode with eigenvalue
`a_k > 0` multiplies the premeasure by `fresnelValue1 a_k` in the symmetric truncation limit
`R → ∞`. -/
theorem oscGaussian_projectivelyConsistent {k : ℕ} (a : Fin (k + 1) → ℝ)
    (ha : 0 < a (Fin.last k)) (s : Fin k → Set ℝ) :
    Tendsto (fun R : ℝ ↦
        oscGaussianPremeasure a (Fin.snoc s (Set.Icc (-R) R)))
      atTop (𝓝 (oscGaussianPremeasure (Fin.init a) s * fresnelValue1 (a (Fin.last k)))) := by
  have hfactor : ∀ R : ℝ, oscGaussianPremeasure a (Fin.snoc s (Set.Icc (-R) R))
      = oscGaussianPremeasure (Fin.init a) s
        * ∫ t in Set.Icc (-R) R, fresnelKernel (a (Fin.last k)) t := by
    intro R
    rw [oscGaussianPremeasure_eq_prod, oscGaussianPremeasure_eq_prod, Fin.prod_univ_castSucc]
    congr 1
    · exact Finset.prod_congr rfl fun i _ ↦ by
        simp [Fin.snoc_castSucc, Fin.init_def]
    · simp
  simp_rw [hfactor]
  refine Tendsto.const_mul _ ?_
  have heq : ∀ R : ℝ, 0 ≤ R → (∫ t in Set.Icc (-R) R, fresnelKernel (a (Fin.last k)) t)
      = ∫ t in (-R)..R, fresnelKernel (a (Fin.last k)) t := by
    intro R hR
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le (by linarith : (-R : ℝ) ≤ R)]
  refine Tendsto.congr' ?_ (fresnel_one_dim _ ha)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR using (heq R hR).symm

/-- Asymptotic Kolmogorov identity for the normalized oscillating Gaussian premeasure. -/
theorem oscGaussianNormalized_projectivelyConsistent {k : ℕ} (a : Fin (k + 1) → ℝ)
    (ha : ∀ i, 0 < a i) (s : Fin k → Set ℝ) :
    Tendsto (fun R : ℝ ↦
        oscGaussianPremeasureNormalized a (Fin.snoc s (Set.Icc (-R) R)))
      atTop (𝓝 (oscGaussianPremeasureNormalized (Fin.init a) s)) := by
  have hV : fresnelValue a =
      fresnelValue (Fin.init a) * fresnelValue1 (a (Fin.last k)) := by
    rw [fresnelValue_def, fresnelValue_def, Fin.prod_univ_castSucc]
    rfl
  have hv : fresnelValue1 (a (Fin.last k)) ≠ 0 := fresnelValue1_ne_zero (ha (Fin.last k))
  have hlim := (oscGaussian_projectivelyConsistent a (ha (Fin.last k)) s).div_const
    (fresnelValue a)
  have heq : oscGaussianPremeasure (Fin.init a) s * fresnelValue1 (a (Fin.last k))
      / fresnelValue a
      = oscGaussianPremeasure (Fin.init a) s / fresnelValue (Fin.init a) := by
    conv_lhs => rw [hV]
    exact mul_div_mul_right _ _ hv
  rw [heq] at hlim
  simpa only [oscGaussianPremeasureNormalized_def] using hlim

/-- Diagonal free-field action `S(φ) = (1 / 2) ∑ i, aᵢ ⟪eᵢ, φ⟫²` in the first `k` modes. -/
def freeFieldAction {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {k : ℕ}
    (e : Fin k → H) (a : Fin k → ℝ) (φ : H) : ℝ :=
  1 / 2 * ∑ i, a i * (HilbertCylinder.coords e φ i) ^ 2

/-- Definitional unfolding of `freeFieldAction`. -/
theorem freeFieldAction_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {k : ℕ}
    (e : Fin k → H) (a : Fin k → ℝ) (φ : H) :
    freeFieldAction e a φ = 1 / 2 * ∑ i, a i * (HilbertCylinder.coords e φ i) ^ 2 :=
  by rfl

/-- Identification of `oscKernel a (coords e φ)` with the Feynman phase `exp(i S(φ))`. -/
theorem oscKernel_coords {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {k : ℕ}
    (e : Fin k → H) (a : Fin k → ℝ) (φ : H) :
    oscKernel a (HilbertCylinder.coords e φ) =
      Complex.exp (Complex.I * (freeFieldAction e a φ : ℂ)) := by
  rw [oscKernel_eq, freeFieldAction_def]

/-- Existence of the Henstock–Kurzweil box integral of `oscKernel a` on every bounded rectangular
box `I` and for every set of integration parameters `l`. -/
theorem freeFieldHKIntegral {k : ℕ} (a : Fin k → ℝ) (I : Box (Fin k))
    (l : IntegrationParams) :
    HasIntegral I l (oscKernel a) (volume : Measure (Fin k → ℝ)).toBoxAdditive.toSMul
      (∫ y in (I : Set (Fin k → ℝ)), oscKernel a y) :=
  ContinuousOn.hasBoxIntegral _ (continuous_oscKernel a).continuousOn l

/-- Existence of the cylindrical Henstock–Kurzweil integral of `φ ↦ exp(i S(φ))` along arbitrary
cylindrical divisions over `cylOfBox e I` with respect to `gaussianCylindricalPremeasure H`. -/
theorem freeFieldHKIntegral_cyl {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] {k : ℕ} {e : Fin k → H} (he : Orthonormal ℝ e)
    (a : Fin k → ℝ) (I : Box (Fin k)) :
    HKIntegrableArbWith e (gaussianCylindricalPremeasure H)
      (fun φ ↦ Complex.exp (Complex.I * (freeFieldAction e a φ : ℂ))) I
      (∫ y in (I : Set (Fin k → ℝ)), oscKernel a y ∂(coordGaussian e)) := by
  have hfun : (fun φ : H ↦ Complex.exp (Complex.I * (freeFieldAction e a φ : ℂ)))
      = fun φ : H ↦ oscKernel a (HilbertCylinder.coords e φ) := by
    funext φ
    rw [oscKernel_coords]
  rw [hfun]
  exact HKIntegrable_arbitrary_division he I (continuous_oscKernel a)

/-- Fresnel determinant formula for the diagonal free field:
`lim_{R → ∞} ∫_{[-R, R]^k} exp((i / 2) ⟨y, A y⟩) dy = (2π)^{k/2} exp(iπ k / 4) (det A)^{-1/2}`
for `A = diag(a)` with `aᵢ > 0`. -/
theorem freeField_fresnel_formula {k : ℕ} (a : Fin k → ℝ) (ha : ∀ i, 0 < a i) :
    Tendsto (fun R : ℝ ↦ ∫ y in Set.univ.pi (fun _ : Fin k ↦ Set.Icc (-R) R), oscKernel a y)
      atTop
      (𝓝 ((((Real.sqrt (2 * Real.pi)) ^ k / Real.sqrt (Matrix.det (Matrix.diagonal a)) : ℝ) : ℂ)
        * Complex.exp (Complex.I * (Real.pi / 4)) ^ k)) := by
  rw [← fresnelValue_eq a ha]
  exact fresnel_multi a ha

end MultiDimAndFreeField

end Papers.arxiv_2610_37346
