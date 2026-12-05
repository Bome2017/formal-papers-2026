/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serena Dipierro, Edoardo Proietti Lippi,
   Caterina Sportelli, Enrico Valdinoci, "A free boundary analysis of tumor invasion driven by
   angiogenesis", arXiv:2607.05610, https://arxiv.org/abs/2607.05610, DOI:
   https://doi.org/10.1016/j.nonrwa.2026.104782. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05610.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Stationary Solutions and Hyperbolic Remainder Constants

Explicit radial stationary solutions of the chemotactic tumor-invasion system for `\chi_0 = 2`,
necessary and sufficient proliferation-threshold characterization for existence of a stationary
free-boundary radius `R_0 > \varepsilon`, lifting to classical radial and three-dimensional
stationary solutions, and hyperbolic remainder constant `C = 1` on `(0, 1]`.

## Main declarations

* `Papers.arxiv_2607_05610.stationaryDensity`: radial stationary tumor cell concentration
  `u_\star(r)` on `[\varepsilon, R_0]`, solving `u_\star'' - \lambda u_\star + \Gamma u_B = 0`
  with `u_\star(\varepsilon) = \underline u` and `u_\star(R_0) = \overline u`
  (`stationaryDensity_ode`, `stationaryDensity_eps`, `stationaryDensity_outer`).
* `Papers.arxiv_2607_05610.sinh_add_sinh`: sum-to-product identity
  `\sinh a + \sinh b = 2 \sinh((a + b)/2) \cosh((a - b)/2)`.
* `Papers.arxiv_2607_05610.exists_stationary_radius_iff`,
  `Papers.arxiv_2607_05610.stationaryRadius`: equivalence between `\exists R_0 > \varepsilon`
  satisfying `\int_\varepsilon^{R_0} (u_\star(r) - \widetilde u) r^2 dr = 0` and
  `\widetilde u > \Gamma u_B / \lambda`, together with positivity `\varepsilon < R_0` of the
  minimal stationary radius `R_0 := \inf \{R > \varepsilon : \dots\}` and classical 3D/radial
  solution witnesses `isClassicalRadialSolution_stationary` and `isClassical3DSolution_stationary`.
* `Papers.arxiv_2607_05610.IsHyperbolicTaylorConst`,
  `Papers.arxiv_2607_05610.isHyperbolicTaylorConst_one`: hyperbolic remainder constant `C` on
  `(0, 1]` and verification for `C = 1`.

## Source correspondence

* **Section 2 (`JULY_31.tex`, `arXiv:2607.05610v2`)**: `\label{stationarysystem}`, and
  `\label{drftguhikl}`.
* **Section 4 (`JULY_31.tex`, `arXiv:2607.05610v2`)**: `\label{vbuewi58221wsd4trg7uij}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped Topology ContDiff

namespace Papers.arxiv_2607_05610

/-! ### Explicit radial stationary solution (`\chi_0 = 2`) -/

/-- Radial stationary cell density `u_\star(r)` on `[\varepsilon, R_0]` for `\chi_0 = 2`:
`((ū - Γ u_B/λ) sinh(√λ(r - ε)) + (u̲ - Γ u_B/λ) sinh(√λ(R₀ - r))) / sinh(√λ(R₀ - ε)) + Γ u_B/λ`. -/
def stationaryDensity (P : AngiogenesisParams) (R₀ r : ℝ) : ℝ :=
  ((P.uOver - P.equilDensity) * Real.sinh (Real.sqrt P.lam * (r - P.ε)) +
      (P.uUnder - P.equilDensity) * Real.sinh (Real.sqrt P.lam * (R₀ - r))) /
    Real.sinh (Real.sqrt P.lam * (R₀ - P.ε)) + P.equilDensity

/-- Explicit formula for `stationaryDensity`. -/
theorem stationaryDensity_def (P : AngiogenesisParams) (R₀ r : ℝ) :
    stationaryDensity P R₀ r =
      ((P.uOver - P.equilDensity) * Real.sinh (Real.sqrt P.lam * (r - P.ε)) +
          (P.uUnder - P.equilDensity) * Real.sinh (Real.sqrt P.lam * (R₀ - r))) /
        Real.sinh (Real.sqrt P.lam * (R₀ - P.ε)) + P.equilDensity := rfl

/-- Smoothness (`C^\infty`) of `r ↦ stationaryDensity P R₀ r` on `ℝ`. -/
theorem contDiff_stationaryDensity (P : AngiogenesisParams) (R₀ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (stationaryDensity P R₀) := by
  unfold stationaryDensity
  refine (((contDiff_const.mul (Real.contDiff_sinh.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const)))).add
    (contDiff_const.mul (Real.contDiff_sinh.comp
      (contDiff_const.mul (contDiff_const.sub contDiff_id))))).div_const _).add contDiff_const

/-- First spatial derivative of `stationaryDensity P R₀`. -/
theorem hasDerivAt_stationaryDensity (P : AngiogenesisParams) (R₀ r : ℝ) :
    HasDerivAt (stationaryDensity P R₀)
      (((P.uOver - P.equilDensity) * Real.sqrt P.lam *
            Real.cosh (Real.sqrt P.lam * (r - P.ε)) -
          (P.uUnder - P.equilDensity) * Real.sqrt P.lam *
            Real.cosh (Real.sqrt P.lam * (R₀ - r))) /
        Real.sinh (Real.sqrt P.lam * (R₀ - P.ε))) r := by
  unfold stationaryDensity
  have h1 : HasDerivAt (fun x ↦ Real.sinh (Real.sqrt P.lam * (x - P.ε)))
      (Real.cosh (Real.sqrt P.lam * (r - P.ε)) * Real.sqrt P.lam) r := by
    refine (((hasDerivAt_id' r).sub_const P.ε).const_mul (Real.sqrt P.lam)).sinh.congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun x ↦ Real.sinh (Real.sqrt P.lam * (R₀ - x)))
      (Real.cosh (Real.sqrt P.lam * (R₀ - r)) * (-Real.sqrt P.lam)) r := by
    refine (((hasDerivAt_id' r).const_sub R₀).const_mul (Real.sqrt P.lam)).sinh.congr_deriv ?_
    ring
  refine ((((h1.const_mul (P.uOver - P.equilDensity)).add
      (h2.const_mul (P.uUnder - P.equilDensity))).div_const _).add_const P.equilDensity).congr_deriv
    ?_
  ring

/-- Inner boundary value `u_\star(\varepsilon) = \underline u` for `R_0 > \varepsilon`. -/
@[simp]
theorem stationaryDensity_eps (P : AngiogenesisParams) {R₀ : ℝ} (hR₀ : P.ε < R₀) :
    stationaryDensity P R₀ P.ε = P.uUnder := by
  have hpos : 0 < Real.sqrt P.lam * (R₀ - P.ε) :=
    mul_pos (Real.sqrt_pos.mpr P.lam_pos) (sub_pos.mpr hR₀)
  have hsh : Real.sinh (Real.sqrt P.lam * (R₀ - P.ε)) ≠ 0 := (Real.sinh_pos_iff.mpr hpos).ne'
  rw [stationaryDensity_def, sub_self, mul_zero, Real.sinh_zero, mul_zero, zero_add,
    mul_div_cancel_right₀ _ hsh, sub_add_cancel]

/-- Outer boundary value `u_\star(R_0) = \overline u` for `R_0 > \varepsilon`. -/
@[simp]
theorem stationaryDensity_outer (P : AngiogenesisParams) {R₀ : ℝ} (hR₀ : P.ε < R₀) :
    stationaryDensity P R₀ R₀ = P.uOver := by
  have hpos : 0 < Real.sqrt P.lam * (R₀ - P.ε) :=
    mul_pos (Real.sqrt_pos.mpr P.lam_pos) (sub_pos.mpr hR₀)
  have hsh : Real.sinh (Real.sqrt P.lam * (R₀ - P.ε)) ≠ 0 := (Real.sinh_pos_iff.mpr hpos).ne'
  rw [stationaryDensity_def, sub_self, mul_zero, Real.sinh_zero, mul_zero, add_zero,
    mul_div_cancel_right₀ _ hsh, sub_add_cancel]

/-- Second-order stationary differential equation
`u_\star''(r) - \lambda u_\star(r) + \Gamma u_B = 0` for `R_0 > \varepsilon`. -/
theorem stationaryDensity_ode (P : AngiogenesisParams) {R₀ : ℝ} (_hR₀ : P.ε < R₀) (r : ℝ) :
    deriv (deriv (stationaryDensity P R₀)) r - P.lam * stationaryDensity P R₀ r + P.Γ * P.uB =
      0 := by
  have hd1 : deriv (stationaryDensity P R₀) = fun x ↦
      (((P.uOver - P.equilDensity) * Real.sqrt P.lam *
            Real.cosh (Real.sqrt P.lam * (x - P.ε)) -
          (P.uUnder - P.equilDensity) * Real.sqrt P.lam *
            Real.cosh (Real.sqrt P.lam * (R₀ - x))) /
        Real.sinh (Real.sqrt P.lam * (R₀ - P.ε))) := by
    funext x
    exact (hasDerivAt_stationaryDensity P R₀ x).deriv
  have hc1 : HasDerivAt (fun x ↦ Real.cosh (Real.sqrt P.lam * (x - P.ε)))
      (Real.sinh (Real.sqrt P.lam * (r - P.ε)) * Real.sqrt P.lam) r := by
    refine (((hasDerivAt_id' r).sub_const P.ε).const_mul (Real.sqrt P.lam)).cosh.congr_deriv ?_
    ring
  have hc2 : HasDerivAt (fun x ↦ Real.cosh (Real.sqrt P.lam * (R₀ - x)))
      (Real.sinh (Real.sqrt P.lam * (R₀ - r)) * (-Real.sqrt P.lam)) r := by
    refine (((hasDerivAt_id' r).const_sub R₀).const_mul (Real.sqrt P.lam)).cosh.congr_deriv ?_
    ring
  have hd2 : HasDerivAt (deriv (stationaryDensity P R₀))
      ((((P.uOver - P.equilDensity) * Real.sqrt P.lam *
            (Real.sinh (Real.sqrt P.lam * (r - P.ε)) * Real.sqrt P.lam)) -
          ((P.uUnder - P.equilDensity) * Real.sqrt P.lam *
            (Real.sinh (Real.sqrt P.lam * (R₀ - r)) * (-Real.sqrt P.lam)))) /
        Real.sinh (Real.sqrt P.lam * (R₀ - P.ε))) r := by
    rw [hd1]
    exact (((hc1.const_mul _).sub (hc2.const_mul _)).div_const _)
  rw [hd2.deriv, stationaryDensity_def]
  have hsq : Real.sqrt P.lam * Real.sqrt P.lam = P.lam := Real.mul_self_sqrt P.lam_pos.le
  have hlam : P.lam * P.equilDensity = P.Γ * P.uB := by
    rw [AngiogenesisParams.equilDensity_def, mul_div_cancel₀ _ P.lam_pos.ne']
  calc
    (((P.uOver - P.equilDensity) * Real.sqrt P.lam *
          (Real.sinh (Real.sqrt P.lam * (r - P.ε)) * Real.sqrt P.lam) -
        (P.uUnder - P.equilDensity) * Real.sqrt P.lam *
          (Real.sinh (Real.sqrt P.lam * (R₀ - r)) * -Real.sqrt P.lam)) /
      Real.sinh (Real.sqrt P.lam * (R₀ - P.ε))) -
      P.lam * (((P.uOver - P.equilDensity) * Real.sinh (Real.sqrt P.lam * (r - P.ε)) +
          (P.uUnder - P.equilDensity) * Real.sinh (Real.sqrt P.lam * (R₀ - r))) /
        Real.sinh (Real.sqrt P.lam * (R₀ - P.ε)) + P.equilDensity) + P.Γ * P.uB
      = (((P.uOver - P.equilDensity) * (Real.sqrt P.lam * Real.sqrt P.lam) *
            Real.sinh (Real.sqrt P.lam * (r - P.ε)) +
          (P.uUnder - P.equilDensity) * (Real.sqrt P.lam * Real.sqrt P.lam) *
            Real.sinh (Real.sqrt P.lam * (R₀ - r))) /
          Real.sinh (Real.sqrt P.lam * (R₀ - P.ε))) -
        P.lam * (((P.uOver - P.equilDensity) * Real.sinh (Real.sqrt P.lam * (r - P.ε)) +
            (P.uUnder - P.equilDensity) * Real.sinh (Real.sqrt P.lam * (R₀ - r))) /
          Real.sinh (Real.sqrt P.lam * (R₀ - P.ε))) -
        P.lam * P.equilDensity + P.Γ * P.uB := by ring
    _ = 0 := by rw [hsq, hlam]; ring

/-- Stationary solution bundle: for every `R_0 > \varepsilon`, `stationaryDensity P R₀` solves
`u''(r) - \lambda u(r) + \Gamma u_B = 0` on `(\varepsilon, R_0)` with boundary conditions
`u(\varepsilon) = \underline u` and `u(R_0) = \overline u`. -/
theorem stationary_system_solution (P : AngiogenesisParams) {R₀ : ℝ} (hR₀ : P.ε < R₀) :
    (∀ r ∈ Ioo P.ε R₀,
      deriv (deriv (stationaryDensity P R₀)) r - P.lam * stationaryDensity P R₀ r +
        P.Γ * P.uB = 0) ∧
    stationaryDensity P R₀ R₀ = P.uOver ∧
    stationaryDensity P R₀ P.ε = P.uUnder :=
  ⟨fun r _ ↦ stationaryDensity_ode P hR₀ r,
    stationaryDensity_outer P hR₀, stationaryDensity_eps P hR₀⟩

/-! ### Sum-to-product hyperbolic identity and stationary density bounds -/

/-- Hyperbolic sum-to-product identity
`\sinh(a) + \sinh(b) = 2 \sinh((a + b) / 2) \cosh((a - b) / 2)`. -/
theorem sinh_add_sinh (a b : ℝ) :
    Real.sinh a + Real.sinh b = 2 * Real.sinh ((a + b) / 2) * Real.cosh ((a - b) / 2) := by
  rw [Real.sinh_eq, Real.sinh_eq, Real.sinh_eq, Real.cosh_eq]
  have h1 : (a + b) / 2 + (a - b) / 2 = a := by ring
  have h2 : (a + b) / 2 - (a - b) / 2 = b := by ring
  have h3 : -((a + b) / 2) + (a - b) / 2 = -b := by ring
  have h4 : -((a + b) / 2) - (a - b) / 2 = -a := by ring
  calc
    (Real.exp a - Real.exp (-a)) / 2 + (Real.exp b - Real.exp (-b)) / 2
      = (Real.exp ((a + b) / 2 + (a - b) / 2) + Real.exp ((a + b) / 2 - (a - b) / 2) -
          Real.exp (-((a + b) / 2) + (a - b) / 2) -
          Real.exp (-((a + b) / 2) - (a - b) / 2)) / 2 := by rw [h1, h2, h3, h4]; ring
    _ = 2 * ((Real.exp ((a + b) / 2) - Real.exp (-((a + b) / 2))) / 2) *
          ((Real.exp ((a - b) / 2) + Real.exp (-((a - b) / 2))) / 2) := by
        simp only [sub_eq_add_neg, Real.exp_add]
        ring

/-- Strict subadditivity `\sinh(x) + \sinh(y) < \sinh(x + y)` for `x > 0` and `y > 0`. -/
theorem sinh_add_sinh_lt_sinh_add {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.sinh x + Real.sinh y < Real.sinh (x + y) := by
  rw [sinh_add_sinh x y]
  have h2 : Real.sinh (x + y) = 2 * Real.sinh ((x + y) / 2) * Real.cosh ((x + y) / 2) := by
    have h0 := sinh_add_sinh (x + y) 0
    simpa using h0
  rw [h2]
  have hsh_pos : 0 < 2 * Real.sinh ((x + y) / 2) :=
    mul_pos zero_lt_two (Real.sinh_pos_iff.mpr (by linarith))
  refine mul_lt_mul_of_pos_left ?_ hsh_pos
  rw [← Real.cosh_abs ((x - y) / 2), ← Real.cosh_abs ((x + y) / 2)]
  refine Real.cosh_lt_cosh.mpr ?_
  have h1 : |(x + y) / 2| = (x + y) / 2 := abs_of_pos (by linarith)
  have h2_lt : |(x - y) / 2| < (x + y) / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  simp only [abs_abs]
  exact h2_lt.trans_eq h1.symm

/-- Non-strict subadditivity `\sinh(x) + \sinh(y) \le \sinh(x + y)` for `x \ge 0` and `y \ge 0`. -/
theorem sinh_add_sinh_le_sinh_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sinh x + Real.sinh y ≤ Real.sinh (x + y) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · rcases eq_or_lt_of_le hy with rfl | hy_pos
    · simp
    · exact (sinh_add_sinh_lt_sinh_add hx_pos hy_pos).le

/-- Under `P.HasSurvivalRegime` and `R_0 > \varepsilon`, the stationary profile satisfies
`\Gamma u_B / \lambda < u_\star(r) \le \overline u` across `[\varepsilon, R_0]`. -/
theorem stationaryDensity_bounds {P : AngiogenesisParams} (hsurv : P.HasSurvivalRegime)
    {R₀ r : ℝ} (hR₀ : P.ε < R₀) (hr : r ∈ Icc P.ε R₀) :
    P.equilDensity < stationaryDensity P R₀ r ∧ stationaryDensity P R₀ r ≤ P.uOver := by
  set w := Real.sqrt P.lam
  have hw : 0 < w := Real.sqrt_pos.mpr P.lam_pos
  have hx : 0 ≤ w * (r - P.ε) := mul_nonneg hw.le (sub_nonneg.mpr hr.1)
  have hy : 0 ≤ w * (R₀ - r) := mul_nonneg hw.le (sub_nonneg.mpr hr.2)
  have hsum : w * (r - P.ε) + w * (R₀ - r) = w * (R₀ - P.ε) := by ring
  have hL : 0 < w * (R₀ - P.ε) := mul_pos hw (sub_pos.mpr hR₀)
  have hshL : 0 < Real.sinh (w * (R₀ - P.ε)) := Real.sinh_pos_iff.mpr hL
  have hshx : 0 ≤ Real.sinh (w * (r - P.ε)) := Real.sinh_nonneg_iff.mpr hx
  have hshy : 0 ≤ Real.sinh (w * (R₀ - r)) := Real.sinh_nonneg_iff.mpr hy
  constructor
  · rw [stationaryDensity_def]
    have hnum_pos : 0 < (P.uOver - P.equilDensity) * Real.sinh (w * (r - P.ε)) +
        (P.uUnder - P.equilDensity) * Real.sinh (w * (R₀ - r)) := by
      have hsh_sum_pos : 0 < Real.sinh (w * (r - P.ε)) + Real.sinh (w * (R₀ - r)) := by
        rcases eq_or_lt_of_le hx with heq | hpos
        · have hy_pos : 0 < w * (R₀ - r) := by linarith
          linarith [Real.sinh_pos_iff.mpr hy_pos]
        · linarith [Real.sinh_pos_iff.mpr hpos]
      have hmin := hsurv.uUnder_sub_equilDensity_pos
      have hle : P.uUnder - P.equilDensity ≤ P.uOver - P.equilDensity := by linarith [hsurv.2.2]
      nlinarith
    linarith [div_pos hnum_pos hshL]
  · rw [stationaryDensity_def]
    have hsub := sinh_add_sinh_le_sinh_add hx hy
    rw [hsum] at hsub
    have hle : (P.uOver - P.equilDensity) * Real.sinh (w * (r - P.ε)) +
        (P.uUnder - P.equilDensity) * Real.sinh (w * (R₀ - r)) ≤
        (P.uOver - P.equilDensity) * Real.sinh (w * (R₀ - P.ε)) := by
      have h1 : P.uUnder - P.equilDensity ≤ P.uOver - P.equilDensity := by linarith [hsurv.2.2]
      have h2 := hsurv.uOver_sub_equilDensity_pos
      nlinarith
    have hdiv : ((P.uOver - P.equilDensity) * Real.sinh (w * (r - P.ε)) +
          (P.uUnder - P.equilDensity) * Real.sinh (w * (R₀ - r))) /
        Real.sinh (w * (R₀ - P.ε)) ≤ P.uOver - P.equilDensity :=
      (div_le_iff₀ hshL).mpr hle
    linarith

/-- Under `P.HasSurvivalRegime` and `R_0 > \varepsilon`, `stationaryDensity P R₀` satisfies
`P.HasInitialBounds R₀ (stationaryDensity P R₀)`. -/
theorem hasInitialBounds_stationaryDensity {P : AngiogenesisParams} (hsurv : P.HasSurvivalRegime)
    {R₀ : ℝ} (hR₀ : P.ε < R₀) : P.HasInitialBounds R₀ (stationaryDensity P R₀) :=
  fun _ hr ↦ ⟨(stationaryDensity_bounds hsurv hR₀ hr).1.le,
    (stationaryDensity_bounds hsurv hR₀ hr).2⟩

/-! ### Hyperbolic Taylor remainder constants (`(4.1)`) -/

/-- Hyperbolic Taylor remainder condition on `(0, 1]`: `C > 0` bounds
`|\sinh \eta - \eta| \le C \eta^3`, `|\cosh \eta - 1| \le C \eta^2`,
`|\mathrm{csch}(\eta) - \eta^{-1}| \le C \eta`, and
`|\coth(\eta) - \eta^{-1}| \le C \eta` for all `\eta \in (0, 1]`. -/
def IsHyperbolicTaylorConst (C : ℝ) : Prop :=
  0 < C ∧ ∀ η ∈ Ioc (0 : ℝ) 1,
    |Real.sinh η - η| ≤ C * η ^ 3 ∧
    |Real.cosh η - 1| ≤ C * η ^ 2 ∧
    |(Real.sinh η)⁻¹ - η⁻¹| ≤ C * η ∧
    |Real.cosh η / Real.sinh η - η⁻¹| ≤ C * η

/-- Helper: `\cosh \eta \le 2` on `[0, 1]`. -/
private theorem cosh_le_two_of_mem_Icc {η : ℝ} (hη : η ∈ Icc (0 : ℝ) 1) :
    Real.cosh η ≤ 2 := by
  rw [Real.cosh_eq]
  have h1 : Real.exp η ≤ Real.exp 1 := Real.exp_le_exp.mpr hη.2
  have h2 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h3 : Real.exp (-η) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hη.1])
  linarith

/-- The explicit constant `C = 1` satisfies all four hyperbolic remainder inequalities on
`(0, 1]`. -/
theorem isHyperbolicTaylorConst_one : IsHyperbolicTaylorConst 1 := by
  refine ⟨zero_lt_one, fun η hη ↦ ?_⟩
  have hη_pos : 0 < η := hη.1
  have hη_le : η ≤ 1 := hη.2
  have hsh_pos : 0 < Real.sinh η := Real.sinh_pos_iff.mpr hη_pos
  -- Step 1: `0 ≤ sinh η - η` via monotonicity of `x ↦ sinh x - x` on `[0, η]`.
  have h_sh_ge : η ≤ Real.sinh η := by
    have hmono : MonotoneOn (fun x ↦ Real.sinh x - x) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (Real.continuous_sinh.sub continuous_id).continuousOn
        (Real.differentiable_sinh.sub differentiable_id).differentiableOn fun x _ ↦ ?_
      have hd : HasDerivAt (fun t ↦ Real.sinh t - t) (Real.cosh x - 1) x :=
        (Real.hasDerivAt_sinh x).sub (hasDerivAt_id' x)
      rw [hd.deriv]
      linarith [Real.one_le_cosh x]
    have h0 := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hη_pos.le hη_pos.le
    simpa using h0
  -- Step 2: `0 ≤ 2 x - sinh x` on `[0, 1]` since `(2 x - sinh x)' = 2 - cosh x ≥ 0`.
  have h_two_sub_sh : ∀ x ∈ Icc (0 : ℝ) 1, Real.sinh x ≤ 2 * x := by
    intro x hx
    have hmono : MonotoneOn (fun t ↦ 2 * t - Real.sinh t) (Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        ((continuous_const.mul continuous_id).sub Real.continuous_sinh).continuousOn
        ((differentiable_id.const_mul 2).sub Real.differentiable_sinh).differentiableOn
        fun t ht ↦ ?_
      have hd : HasDerivAt (fun s ↦ 2 * s - Real.sinh s) (2 - Real.cosh t) t := by
        refine (((hasDerivAt_id' t).const_mul 2).sub (Real.hasDerivAt_sinh t)).congr_deriv ?_
        ring
      rw [hd.deriv]
      rw [interior_Icc] at ht
      linarith [cosh_le_two_of_mem_Icc (Ioo_subset_Icc_self ht)]
    have h0 := hmono ⟨le_rfl, zero_le_one⟩ hx hx.1
    simpa using h0
  -- Step 3: `0 ≤ cosh η - 1 ≤ η ^ 2` since `(x ^ 2 - (cosh x - 1))' = 2 x - sinh x ≥ 0`.
  have h_ch_le : ∀ x ∈ Icc (0 : ℝ) 1, Real.cosh x - 1 ≤ x ^ 2 := by
    intro x hx
    have hmono : MonotoneOn (fun t ↦ t ^ 2 - (Real.cosh t - 1)) (Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        ((continuous_pow 2).sub (Real.continuous_cosh.sub continuous_const)).continuousOn
        ((differentiable_id.pow 2).sub
          (Real.differentiable_cosh.sub (differentiable_const 1))).differentiableOn
        fun t ht ↦ ?_
      have hd : HasDerivAt (fun s ↦ s ^ 2 - (Real.cosh s - 1)) (2 * t - Real.sinh t) t := by
        refine ((hasDerivAt_pow 2 t).sub ((Real.hasDerivAt_cosh t).sub_const 1)).congr_deriv ?_
        ring
      rw [hd.deriv]
      rw [interior_Icc] at ht
      linarith [h_two_sub_sh t (Ioo_subset_Icc_self ht)]
    have h0 := hmono ⟨le_rfl, zero_le_one⟩ hx hx.1
    simpa using h0
  -- Step 4: `sinh η - η ≤ η ^ 3` since `(x ^ 3 - (sinh x - x))' = 3 x ^ 2 - (cosh x - 1) ≥ 0`.
  have h_sh_le : Real.sinh η - η ≤ η ^ 3 := by
    have hmono : MonotoneOn (fun t ↦ t ^ 3 - (Real.sinh t - t)) (Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        ((continuous_pow 3).sub (Real.continuous_sinh.sub continuous_id)).continuousOn
        ((differentiable_id.pow 3).sub
          (Real.differentiable_sinh.sub differentiable_id)).differentiableOn
        fun t ht ↦ ?_
      have hd : HasDerivAt (fun s ↦ s ^ 3 - (Real.sinh s - s))
          (3 * t ^ 2 - (Real.cosh t - 1)) t := by
        refine ((hasDerivAt_pow 3 t).sub
          ((Real.hasDerivAt_sinh t).sub (hasDerivAt_id' t))).congr_deriv ?_
        ring
      rw [hd.deriv]
      rw [interior_Icc] at ht
      have hch := h_ch_le t (Ioo_subset_Icc_self ht)
      nlinarith
    have h0 := hmono ⟨le_rfl, zero_le_one⟩ ⟨hη_pos.le, hη_le⟩ hη_pos.le
    simpa using h0
  -- Step 5: `0 ≤ η * cosh η - sinh η ≤ η ^ 3`.
  have h_diff_ge : 0 ≤ η * Real.cosh η - Real.sinh η := by
    have hmono : MonotoneOn (fun t ↦ t * Real.cosh t - Real.sinh t) (Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn
        ((differentiable_id.mul Real.differentiable_cosh).sub
          Real.differentiable_sinh).differentiableOn
        fun t ht ↦ ?_
      have hd : HasDerivAt (fun s ↦ s * Real.cosh s - Real.sinh s) (t * Real.sinh t) t := by
        refine (((hasDerivAt_id' t).mul (Real.hasDerivAt_cosh t)).sub
          (Real.hasDerivAt_sinh t)).congr_deriv ?_
        ring
      rw [hd.deriv]
      rw [interior_Icc] at ht
      exact mul_nonneg ht.1.le (Real.sinh_pos_iff.mpr ht.1).le
    have h0 := hmono ⟨le_rfl, zero_le_one⟩ ⟨hη_pos.le, hη_le⟩ hη_pos.le
    simpa using h0
  have h_diff_le : η * Real.cosh η - Real.sinh η ≤ η ^ 3 := by
    have hmono : MonotoneOn (fun t ↦ t ^ 3 - (t * Real.cosh t - Real.sinh t)) (Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        ((continuous_pow 3).sub
          ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh)).continuousOn
        ((differentiable_id.pow 3).sub
          ((differentiable_id.mul Real.differentiable_cosh).sub
            Real.differentiable_sinh)).differentiableOn
        fun t ht ↦ ?_
      have hd : HasDerivAt (fun s ↦ s ^ 3 - (s * Real.cosh s - Real.sinh s))
          (t * (3 * t - Real.sinh t)) t := by
        refine ((hasDerivAt_pow 3 t).sub
          (((hasDerivAt_id' t).mul (Real.hasDerivAt_cosh t)).sub
            (Real.hasDerivAt_sinh t))).congr_deriv ?_
        ring
      rw [hd.deriv]
      rw [interior_Icc] at ht
      have hsh2 := h_two_sub_sh t (Ioo_subset_Icc_self ht)
      exact mul_nonneg ht.1.le (by linarith [ht.1])
    have h0 := hmono ⟨le_rfl, zero_le_one⟩ ⟨hη_pos.le, hη_le⟩ hη_pos.le
    simpa using h0
  have hprod_pos : 0 < Real.sinh η * η := mul_pos hsh_pos hη_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [one_mul, abs_of_nonneg (sub_nonneg.mpr h_sh_ge)]
    exact h_sh_le
  · rw [one_mul, abs_of_nonneg (by linarith [Real.one_le_cosh η])]
    exact h_ch_le η ⟨hη_pos.le, hη_le⟩
  · rw [one_mul]
    have hsub : (Real.sinh η)⁻¹ - η⁻¹ = -(Real.sinh η - η) / (Real.sinh η * η) := by
      field_simp [hsh_pos.ne', hη_pos.ne']
      ring
    rw [hsub, abs_div, abs_neg, abs_of_nonneg (sub_nonneg.mpr h_sh_ge), abs_of_pos hprod_pos,
      div_le_iff₀ hprod_pos]
    calc
      Real.sinh η - η ≤ η ^ 3 := h_sh_le
      _ = η * (η * η) := by ring
      _ ≤ η * (Real.sinh η * η) := by nlinarith
      _ = η * (Real.sinh η * η) := rfl
  · rw [one_mul]
    have hsub : Real.cosh η / Real.sinh η - η⁻¹ =
        (η * Real.cosh η - Real.sinh η) / (Real.sinh η * η) := by
      field_simp [hsh_pos.ne', hη_pos.ne']
    rw [hsub, abs_div, abs_of_nonneg h_diff_ge, abs_of_pos hprod_pos, div_le_iff₀ hprod_pos]
    calc
      η * Real.cosh η - Real.sinh η ≤ η ^ 3 := h_diff_le
      _ ≤ η * (Real.sinh η * η) := by nlinarith

/-! ### Stationary free-boundary radius characterization (Proposition 2.3) -/

/-- Closed-form antiderivative of `r ↦ \sinh(w (r - a)) r^2` for `w \ne 0`. -/
private def sinhMomentAntideriv (w a r : ℝ) : ℝ :=
  ((w ^ 2 * r ^ 2 + 2) * Real.cosh (w * (r - a)) -
    2 * w * r * Real.sinh (w * (r - a))) / w ^ 3

private theorem hasDerivAt_sinhMomentAntideriv {w : ℝ} (hw : w ≠ 0) (a r : ℝ) :
    HasDerivAt (sinhMomentAntideriv w a) (Real.sinh (w * (r - a)) * r ^ 2) r := by
  unfold sinhMomentAntideriv
  have hsh : HasDerivAt (fun x ↦ Real.sinh (w * (x - a))) (Real.cosh (w * (r - a)) * w) r := by
    refine (((hasDerivAt_id' r).sub_const a).const_mul w).sinh.congr_deriv ?_
    ring
  have hch : HasDerivAt (fun x ↦ Real.cosh (w * (x - a))) (Real.sinh (w * (r - a)) * w) r := by
    refine (((hasDerivAt_id' r).sub_const a).const_mul w).cosh.congr_deriv ?_
    ring
  have hpoly1 : HasDerivAt (fun x ↦ w ^ 2 * x ^ 2 + 2) (2 * w ^ 2 * r) r := by
    refine (((hasDerivAt_pow 2 r).const_mul (w ^ 2)).add_const 2).congr_deriv ?_
    ring
  have hpoly2 : HasDerivAt (fun x ↦ 2 * w * x) (2 * w) r := by
    refine ((hasDerivAt_id' r).const_mul (2 * w)).congr_deriv ?_
    ring
  refine (((hpoly1.mul hch).sub (hpoly2.mul hsh)).div_const (w ^ 3)).congr_deriv ?_
  field_simp [hw]
  ring

/-- Set of outer radii `R_0 > \varepsilon` at which the stationary proliferation integral
vanishes. -/
def stationaryRadiusSet (P : AngiogenesisParams) : Set ℝ :=
  {R₀ | P.ε < R₀ ∧ ∫ r in P.ε..R₀, (stationaryDensity P R₀ r - P.uTilde) * r ^ 2 = 0}

/-- Continuity of the stationary proliferation moment
`R₀ ↦ ∫ r in ε..R₀, (stationaryDensity P R₀ r - ũ) r² dr` on `Ioi ε`. -/
theorem continuousOn_stationaryMoment (P : AngiogenesisParams) :
    ContinuousOn
      (fun R₀ ↦ ∫ r in P.ε..R₀, (stationaryDensity P R₀ r - P.uTilde) * r ^ 2)
      (Ioi P.ε) := by
  set w := Real.sqrt P.lam
  have hw_pos : 0 < w := Real.sqrt_pos.mpr P.lam_pos
  have hw_ne : w ≠ 0 := hw_pos.ne'
  let F : ℝ → ℝ := fun R₀ ↦
    ((P.uOver - P.equilDensity) *
        (sinhMomentAntideriv w P.ε R₀ - sinhMomentAntideriv w P.ε P.ε) -
      (P.uUnder - P.equilDensity) *
        (sinhMomentAntideriv w R₀ R₀ - sinhMomentAntideriv w R₀ P.ε)) /
      Real.sinh (w * (R₀ - P.ε)) +
    (P.equilDensity - P.uTilde) * ((R₀ ^ 3 - P.ε ^ 3) / 3)
  have hF_eq : ∀ R₀ ∈ Ioi P.ε,
      (∫ r in P.ε..R₀, (stationaryDensity P R₀ r - P.uTilde) * r ^ 2) = F R₀ := by
    intro R₀ hR₀
    have hc1 : Continuous (fun r ↦ Real.sinh (w * (r - P.ε)) * r ^ 2) := by fun_prop
    have hint1 : ∫ r in P.ε..R₀, Real.sinh (w * (r - P.ε)) * r ^ 2 =
        sinhMomentAntideriv w P.ε R₀ - sinhMomentAntideriv w P.ε P.ε :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ ↦ hasDerivAt_sinhMomentAntideriv hw_ne P.ε r)
        (hc1.intervalIntegrable P.ε R₀)
    have hc2 : Continuous (fun r ↦ Real.sinh (w * (r - R₀)) * r ^ 2) := by fun_prop
    have hint2 : ∫ r in P.ε..R₀, Real.sinh (w * (R₀ - r)) * r ^ 2 =
        -(sinhMomentAntideriv w R₀ R₀ - sinhMomentAntideriv w R₀ P.ε) := by
      have hneg : ∀ r : ℝ, Real.sinh (w * (R₀ - r)) * r ^ 2 =
          -(Real.sinh (w * (r - R₀)) * r ^ 2) := by
        intro r
        have hw : w * (R₀ - r) = -(w * (r - R₀)) := by ring
        rw [hw, Real.sinh_neg, neg_mul]
      simp_rw [hneg, intervalIntegral.integral_neg]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ ↦ hasDerivAt_sinhMomentAntideriv hw_ne R₀ r)
        (hc2.intervalIntegrable P.ε R₀)]
    have hint3 : ∫ r in P.ε..R₀, (P.equilDensity - P.uTilde) * r ^ 2 =
        (P.equilDensity - P.uTilde) * ((R₀ ^ 3 - P.ε ^ 3) / 3) := by
      rw [intervalIntegral.integral_const_mul, integral_pow]
      ring
    have hrew : ∀ r : ℝ, (stationaryDensity P R₀ r - P.uTilde) * r ^ 2 =
        (((P.uOver - P.equilDensity) / Real.sinh (w * (R₀ - P.ε))) *
            (Real.sinh (w * (r - P.ε)) * r ^ 2) +
          ((P.uUnder - P.equilDensity) / Real.sinh (w * (R₀ - P.ε))) *
            (Real.sinh (w * (R₀ - r)) * r ^ 2)) +
        (P.equilDensity - P.uTilde) * r ^ 2 := by
      intro r
      rw [stationaryDensity_def]
      ring
    simp_rw [hrew]
    have hi_a : IntervalIntegrable (fun r ↦ Real.sinh (w * (r - P.ε)) * r ^ 2) volume P.ε R₀ :=
      hc1.intervalIntegrable P.ε R₀
    have hi_b : IntervalIntegrable (fun r ↦ Real.sinh (w * (R₀ - r)) * r ^ 2) volume P.ε R₀ := by
      have hc2' : Continuous (fun r ↦ Real.sinh (w * (R₀ - r)) * r ^ 2) := by fun_prop
      exact hc2'.intervalIntegrable P.ε R₀
    have hi_c : IntervalIntegrable (fun r ↦ (P.equilDensity - P.uTilde) * r ^ 2) volume P.ε R₀ :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable P.ε R₀
    rw [intervalIntegral.integral_add ((hi_a.const_mul _).add (hi_b.const_mul _)) hi_c,
      intervalIntegral.integral_add (hi_a.const_mul _) (hi_b.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hint1, hint2, hint3]
    dsimp only [F]
    ring
  refine ContinuousOn.congr ?_ hF_eq
  dsimp only [F, sinhMomentAntideriv]
  refine ContinuousOn.add (ContinuousOn.div ?_ ?_ ?_) ?_
  · fun_prop
  · fun_prop
  · intro R₀ hR₀
    exact (Real.sinh_pos_iff.mpr (mul_pos hw_pos (sub_pos.mpr hR₀))).ne'
  · fun_prop

/-- Helper: `x (1 - L^2) ≤ sinh x` for `0 ≤ x ≤ L ≤ 1`. -/
private theorem sinh_ge_mul_one_sub_sq {x L : ℝ} (hx0 : 0 ≤ x) (hxL : x ≤ L) (hL1 : L ≤ 1) :
    x * (1 - L ^ 2) ≤ Real.sinh x := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp
  · have h := (isHyperbolicTaylorConst_one.2 x ⟨hx_pos, hxL.trans hL1⟩).1
    rw [abs_le] at h
    have hx2 : x ^ 2 ≤ L ^ 2 := sq_le_sq' (by linarith) hxL
    have hx3 : x ^ 3 ≤ x * L ^ 2 := by
      have : x ^ 3 = x * x ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hx2 hx_pos.le
    linarith [h.1]

/-- Positivity of the proliferation integral on a uniform right neighborhood `(ε, ε + δ_small]`
under `P.HasBoundaryOrder` and `equilDensity < uTilde`. -/
private theorem exists_small_radius_stationaryMoment_pos {P : AngiogenesisParams}
    (hbnd : P.HasBoundaryOrder) (heq : P.equilDensity < P.uTilde) :
    ∃ δ₀ > 0, ∀ R₀ ∈ Ioo P.ε (P.ε + δ₀),
      0 < ∫ r in P.ε..R₀, (stationaryDensity P R₀ r - P.uTilde) * r ^ 2 := by
  have hsurv : P.HasSurvivalRegime := ⟨heq, hbnd.1, hbnd.2⟩
  obtain ⟨w, hw_eq⟩ : ∃ w, w = Real.sqrt P.lam := ⟨_, rfl⟩
  have hw : 0 < w := hw_eq ▸ Real.sqrt_pos.mpr P.lam_pos
  obtain ⟨avg, havg_eq⟩ : ∃ avg, avg = (P.uOver + P.uUnder) / 2 - P.equilDensity := ⟨_, rfl⟩
  obtain ⟨mid, hmid_eq⟩ : ∃ mid, mid = (P.uUnder + P.uTilde) / 2 - P.equilDensity := ⟨_, rfl⟩
  have hmid_gt : P.uTilde - P.equilDensity < mid := by rw [hmid_eq]; linarith [hbnd.1]
  have havg_gt : mid < avg := by rw [havg_eq, hmid_eq]; linarith [hbnd.1, hbnd.2]
  have hmid_pos : 0 < mid := lt_trans (sub_pos.mpr heq) hmid_gt
  have havg_pos : 0 < avg := lt_trans hmid_pos havg_gt
  obtain ⟨η₁, hη₁_eq⟩ : ∃ η₁, η₁ = Real.sqrt ((avg - mid) / (avg + mid)) := ⟨_, rfl⟩
  have hη₁_pos : 0 < η₁ := hη₁_eq ▸ Real.sqrt_pos.mpr (by positivity)
  obtain ⟨δ₂, hδ₂_eq⟩ : ∃ δ₂, δ₂ = P.ε * (Real.sqrt (mid / (P.uTilde - P.equilDensity)) - 1) / 2 :=
    ⟨_, rfl⟩
  have hsqrt_gt : 1 < Real.sqrt (mid / (P.uTilde - P.equilDensity)) := by
    rw [Real.lt_sqrt zero_le_one, one_pow, one_lt_div (sub_pos.mpr heq)]
    exact hmid_gt
  have hδ₂_pos : 0 < δ₂ := by
    rw [hδ₂_eq]
    exact div_pos (mul_pos P.ε_pos (sub_pos.mpr hsqrt_gt)) zero_lt_two
  obtain ⟨δ₀, hδ₀_eq⟩ : ∃ δ₀, δ₀ = min (min (1 / (2 * w)) (η₁ / w)) δ₂ := ⟨_, rfl⟩
  have hδ₀_pos : 0 < δ₀ := hδ₀_eq ▸ lt_min (lt_min (by positivity) (by positivity)) hδ₂_pos
  refine ⟨δ₀, hδ₀_pos, fun R₀ hR₀ ↦ ?_⟩
  obtain ⟨δ, hδ_eq⟩ : ∃ δ, δ = R₀ - P.ε := ⟨_, rfl⟩
  have hδ_pos : 0 < δ := hδ_eq ▸ sub_pos.mpr hR₀.1
  have hδ_lt_δ₀ : δ < δ₀ := by rw [hδ_eq]; linarith [hR₀.2]
  obtain ⟨L, hL_eq⟩ : ∃ L, L = w * δ := ⟨_, rfl⟩
  have hL_pos : 0 < L := hL_eq ▸ mul_pos hw hδ_pos
  have hL_le_half : L ≤ 1 / 2 := by
    have h1 : δ ≤ 1 / (2 * w) :=
      le_trans hδ_lt_δ₀.le (hδ₀_eq ▸ le_trans (min_le_left _ _) (min_le_left _ _))
    have h2 := mul_le_mul_of_nonneg_left h1 hw.le
    rw [← hL_eq] at h2
    have h3 : w * (1 / (2 * w)) = 1 / 2 := by field_simp [hw.ne']
    linarith
  have hL_le_one : L ≤ 1 := by linarith
  have hL_le_η₁ : L ≤ η₁ := by
    have h1 : δ ≤ η₁ / w :=
      le_trans hδ_lt_δ₀.le (hδ₀_eq ▸ le_trans (min_le_left _ _) (min_le_right _ _))
    have h2 := mul_le_mul_of_nonneg_left h1 hw.le
    rw [← hL_eq, mul_div_cancel₀ _ hw.ne'] at h2
    exact h2
  have hL_sq : L ^ 2 ≤ (avg - mid) / (avg + mid) := by
    have hsq := mul_self_le_mul_self hL_pos.le hL_le_η₁
    rw [← sq, hη₁_eq, Real.mul_self_sqrt (by positivity : 0 ≤ (avg - mid) / (avg + mid))] at hsq
    exact hsq
  have hfac_ge : mid ≤ (1 - L ^ 2) / (1 + L ^ 2) * avg := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have hclear := (le_div_iff₀ (by positivity : 0 < avg + mid)).mp hL_sq
    nlinarith
  have hC1 := isHyperbolicTaylorConst_one.2
  have hshL_le : Real.sinh L ≤ L * (1 + L ^ 2) := by
    have h := (hC1 L ⟨hL_pos, hL_le_one⟩).1
    rw [abs_le] at h
    nlinarith [h.2]
  have hshL_pos : 0 < Real.sinh L := Real.sinh_pos_iff.mpr hL_pos
  have h1L_nonneg : 0 ≤ 1 - L ^ 2 := by nlinarith [hL_le_half]
  have ha := hsurv.uOver_sub_equilDensity_pos
  have hb := hsurv.uUnder_sub_equilDensity_pos
  have hpt : ∀ r ∈ Icc P.ε R₀,
      ((1 - L ^ 2) / (1 + L ^ 2)) *
          (((P.uOver - P.equilDensity) * (r - P.ε) +
            (P.uUnder - P.equilDensity) * (R₀ - r)) / δ) * P.ε ^ 2 ≤
        (stationaryDensity P R₀ r - P.equilDensity) * r ^ 2 := by
    intro r hr
    obtain ⟨x, hx_eq⟩ : ∃ x, x = w * (r - P.ε) := ⟨_, rfl⟩
    obtain ⟨y, hy_eq⟩ : ∃ y, y = w * (R₀ - r) := ⟨_, rfl⟩
    have hx_nonneg : 0 ≤ x := hx_eq ▸ mul_nonneg hw.le (sub_nonneg.mpr hr.1)
    have hy_nonneg : 0 ≤ y := hy_eq ▸ mul_nonneg hw.le (sub_nonneg.mpr hr.2)
    have hx_le_L : x ≤ L := by rw [hx_eq, hL_eq, hδ_eq]; nlinarith [hr.2]
    have hy_le_L : y ≤ L := by rw [hy_eq, hL_eq, hδ_eq]; nlinarith [hr.1]
    have hsh_x : x * (1 - L ^ 2) ≤ Real.sinh x :=
      sinh_ge_mul_one_sub_sq hx_nonneg hx_le_L hL_le_one
    have hsh_y : y * (1 - L ^ 2) ≤ Real.sinh y :=
      sinh_ge_mul_one_sub_sq hy_nonneg hy_le_L hL_le_one
    have hnum_ge :
        (1 - L ^ 2) * w * ((P.uOver - P.equilDensity) * (r - P.ε) +
          (P.uUnder - P.equilDensity) * (R₀ - r)) ≤
        (P.uOver - P.equilDensity) * Real.sinh x +
          (P.uUnder - P.equilDensity) * Real.sinh y := by
      have h1 : (1 - L ^ 2) * w * (r - P.ε) ≤ Real.sinh x := by
        calc
          (1 - L ^ 2) * w * (r - P.ε) = x * (1 - L ^ 2) := by rw [hx_eq]; ring
          _ ≤ Real.sinh x := hsh_x
      have h2 : (1 - L ^ 2) * w * (R₀ - r) ≤ Real.sinh y := by
        calc
          (1 - L ^ 2) * w * (R₀ - r) = y * (1 - L ^ 2) := by rw [hy_eq]; ring
          _ ≤ Real.sinh y := hsh_y
      have ht1 := mul_le_mul_of_nonneg_left h1 ha.le
      have ht2 := mul_le_mul_of_nonneg_left h2 hb.le
      linarith
    have hlin_nonneg : 0 ≤ (P.uOver - P.equilDensity) * (r - P.ε) +
        (P.uUnder - P.equilDensity) * (R₀ - r) := by
      have h1 : 0 ≤ r - P.ε := sub_nonneg.mpr hr.1
      have h2 : 0 ≤ R₀ - r := sub_nonneg.mpr hr.2
      positivity
    have hdiv_ge :
        ((1 - L ^ 2) / (1 + L ^ 2)) *
          (((P.uOver - P.equilDensity) * (r - P.ε) +
            (P.uUnder - P.equilDensity) * (R₀ - r)) / δ) ≤
        stationaryDensity P R₀ r - P.equilDensity := by
      rw [stationaryDensity_def, add_sub_cancel_right, ← hw_eq, ← hx_eq, ← hy_eq,
        show w * (R₀ - P.ε) = L from by rw [hL_eq, hδ_eq]]
      calc
        ((1 - L ^ 2) / (1 + L ^ 2)) *
            (((P.uOver - P.equilDensity) * (r - P.ε) +
              (P.uUnder - P.equilDensity) * (R₀ - r)) / δ)
          = ((1 - L ^ 2) * w * ((P.uOver - P.equilDensity) * (r - P.ε) +
              (P.uUnder - P.equilDensity) * (R₀ - r))) / (L * (1 + L ^ 2)) := by
            rw [hL_eq]; field_simp [hw.ne', hδ_pos.ne']
        _ ≤ ((1 - L ^ 2) * w * ((P.uOver - P.equilDensity) * (r - P.ε) +
              (P.uUnder - P.equilDensity) * (R₀ - r))) / Real.sinh L :=
            div_le_div_of_nonneg_left (by positivity) hshL_pos hshL_le
        _ ≤ ((P.uOver - P.equilDensity) * Real.sinh x +
              (P.uUnder - P.equilDensity) * Real.sinh y) / Real.sinh L :=
            div_le_div_of_nonneg_right hnum_ge hshL_pos.le
    have hr_sq : P.ε ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith [P.ε_pos, hr.1]) hr.1
    have h_lhs_nonneg : 0 ≤ ((1 - L ^ 2) / (1 + L ^ 2)) *
        (((P.uOver - P.equilDensity) * (r - P.ε) +
          (P.uUnder - P.equilDensity) * (R₀ - r)) / δ) := by
      positivity
    exact mul_le_mul hdiv_ge hr_sq (by positivity) (h_lhs_nonneg.trans hdiv_ge)
  let gLow : ℝ → ℝ := fun r ↦
    ((1 - L ^ 2) / (1 + L ^ 2)) *
      (((P.uOver - P.equilDensity) * (r - P.ε) +
        (P.uUnder - P.equilDensity) * (R₀ - r)) / δ) * P.ε ^ 2 -
    (P.uTilde - P.equilDensity) * R₀ ^ 2
  have hpt2 : ∀ r ∈ Icc P.ε R₀, gLow r ≤ (stationaryDensity P R₀ r - P.uTilde) * r ^ 2 := by
    intro r hr
    have h1 := hpt r hr
    have hr2 : r ^ 2 ≤ R₀ ^ 2 := sq_le_sq' (by linarith [P.ε_pos, hr.1, hr.2]) hr.2
    have h2 : (P.uTilde - P.equilDensity) * r ^ 2 ≤ (P.uTilde - P.equilDensity) * R₀ ^ 2 :=
      mul_le_mul_of_nonneg_left hr2 (sub_pos.mpr heq).le
    dsimp only [gLow]
    linarith
  have hgLow_cont : Continuous gLow := by dsimp only [gLow]; fun_prop
  have hint_le : ∫ r in P.ε..R₀, gLow r ≤
      ∫ r in P.ε..R₀, (stationaryDensity P R₀ r - P.uTilde) * r ^ 2 := by
    refine intervalIntegral.integral_mono_on hR₀.1.le (hgLow_cont.intervalIntegrable P.ε R₀) ?_ hpt2
    exact (((contDiff_stationaryDensity P R₀ (n := 1)).continuous.sub
      continuous_const).mul (continuous_pow 2)).intervalIntegrable P.ε R₀
  let G : ℝ → ℝ := fun r ↦
    ((1 - L ^ 2) / (1 + L ^ 2)) * P.ε ^ 2 / (2 * δ) *
      ((P.uOver - P.equilDensity) * (r - P.ε) ^ 2 -
        (P.uUnder - P.equilDensity) * (R₀ - r) ^ 2) -
    (P.uTilde - P.equilDensity) * R₀ ^ 2 * r
  have hG_deriv : ∀ r ∈ uIcc P.ε R₀, HasDerivAt G (gLow r) r := by
    intro r _
    dsimp only [G, gLow]
    have hd1 : HasDerivAt (fun x ↦ (x - P.ε) ^ 2) (2 * (r - P.ε)) r := by
      refine (((hasDerivAt_id' r).sub_const P.ε).pow 2).congr_deriv ?_
      ring
    have hd2 : HasDerivAt (fun x ↦ (R₀ - x) ^ 2) (-2 * (R₀ - r)) r := by
      refine (((hasDerivAt_id' r).const_sub R₀).pow 2).congr_deriv ?_
      ring
    refine (((((hd1.const_mul (P.uOver - P.equilDensity)).sub
        (hd2.const_mul (P.uUnder - P.equilDensity))).const_mul _).sub
      ((hasDerivAt_id' r).const_mul ((P.uTilde - P.equilDensity) * R₀ ^ 2)))).congr_deriv ?_
    field_simp [hδ_pos.ne']
    ring
  have hint_G : ∫ r in P.ε..R₀, gLow r =
      δ * (((1 - L ^ 2) / (1 + L ^ 2) * avg) * P.ε ^ 2 -
        (P.uTilde - P.equilDensity) * R₀ ^ 2) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
      (hgLow_cont.intervalIntegrable P.ε R₀)]
    dsimp only [G]
    rw [havg_eq, hδ_eq]
    have hsub_ne : R₀ - P.ε ≠ 0 := (sub_pos.mpr hR₀.1).ne'
    field_simp [hsub_ne]
    ring
  have hδ_lt_δ₂ : δ < δ₂ := lt_of_lt_of_le hδ_lt_δ₀ (hδ₀_eq ▸ min_le_right _ _)
  have hR₀_lt : R₀ < P.ε * Real.sqrt (mid / (P.uTilde - P.equilDensity)) := by
    rw [hδ_eq, hδ₂_eq] at hδ_lt_δ₂
    linarith
  have hR₀_sq : R₀ ^ 2 * (P.uTilde - P.equilDensity) < P.ε ^ 2 * mid := by
    have hpos_r : 0 < R₀ := P.ε_pos.trans hR₀.1
    have hsq := mul_self_lt_mul_self hpos_r.le hR₀_lt
    have hmul : (P.ε * Real.sqrt (mid / (P.uTilde - P.equilDensity))) *
        (P.ε * Real.sqrt (mid / (P.uTilde - P.equilDensity))) * (P.uTilde - P.equilDensity) =
        P.ε ^ 2 * mid := by
      calc
        (P.ε * Real.sqrt (mid / (P.uTilde - P.equilDensity))) *
            (P.ε * Real.sqrt (mid / (P.uTilde - P.equilDensity))) * (P.uTilde - P.equilDensity)
          = P.ε ^ 2 * (Real.sqrt (mid / (P.uTilde - P.equilDensity)) *
              Real.sqrt (mid / (P.uTilde - P.equilDensity))) *
              (P.uTilde - P.equilDensity) := by ring
        _ = P.ε ^ 2 * (mid / (P.uTilde - P.equilDensity)) * (P.uTilde - P.equilDensity) := by
            rw [Real.mul_self_sqrt (div_nonneg hmid_pos.le (sub_pos.mpr heq).le)]
        _ = P.ε ^ 2 * mid := by field_simp [(sub_pos.mpr heq).ne']
    have hstep := mul_lt_mul_of_pos_right hsq (sub_pos.mpr heq)
    rw [← sq] at hstep
    linarith
  have hpos_G : 0 < ∫ r in P.ε..R₀, gLow r := by
    rw [hint_G]
    refine mul_pos hδ_pos ?_
    have h1 : P.ε ^ 2 * mid ≤ P.ε ^ 2 * ((1 - L ^ 2) / (1 + L ^ 2) * avg) :=
      mul_le_mul_of_nonneg_left hfac_ge (sq_nonneg P.ε)
    have h2 : P.ε ^ 2 * ((1 - L ^ 2) / (1 + L ^ 2) * avg) =
        ((1 - L ^ 2) / (1 + L ^ 2) * avg) * P.ε ^ 2 := by ring
    have h3 : R₀ ^ 2 * (P.uTilde - P.equilDensity) = (P.uTilde - P.equilDensity) * R₀ ^ 2 := by ring
    linarith
  exact hpos_G.trans_le hint_le

/-- Negativity of the proliferation integral for a sufficiently large radius `R_0 > \varepsilon`
under `P.HasBoundaryOrder` and `equilDensity < uTilde`. -/
private theorem exists_large_radius_stationaryMoment_neg {P : AngiogenesisParams}
    (hbnd : P.HasBoundaryOrder) (heq : P.equilDensity < P.uTilde) :
    ∃ R₁ > P.ε, ∫ r in P.ε..R₁, (stationaryDensity P R₁ r - P.uTilde) * r ^ 2 < 0 := by
  have hsurv : P.HasSurvivalRegime := ⟨heq, hbnd.1, hbnd.2⟩
  obtain ⟨w, hw_eq⟩ : ∃ w, w = Real.sqrt P.lam := ⟨_, rfl⟩
  have hw : 0 < w := hw_eq ▸ Real.sqrt_pos.mpr P.lam_pos
  obtain ⟨A, hA_eq⟩ : ∃ A, A = (P.uOver - P.equilDensity) + (P.uUnder - P.equilDensity) := ⟨_, rfl⟩
  have hA_pos : 0 < A :=
    hA_eq ▸ add_pos hsurv.uOver_sub_equilDensity_pos hsurv.uUnder_sub_equilDensity_pos
  obtain ⟨c, hc_eq⟩ : ∃ c, c = (P.uTilde - P.equilDensity) / 2 := ⟨_, rfl⟩
  have hc_pos : 0 < c := hc_eq ▸ half_pos (sub_pos.mpr heq)
  obtain ⟨K, hK_eq⟩ : ∃ K, K = max 1 (Real.log (A / c) / w + 1) := ⟨_, rfl⟩
  have hK_pos : 0 < K := hK_eq ▸ lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hexp_le : A * Real.exp (-w * K) ≤ c := by
    have hK_ge : Real.log (A / c) / w < K := by
      have : Real.log (A / c) / w + 1 ≤ K := hK_eq ▸ le_max_right _ _
      linarith
    have hlog : Real.log (A / c) < w * K := by
      have h1 := (div_lt_iff₀ hw).mp hK_ge
      linarith [mul_comm K w]
    have hexp_gt : A / c < Real.exp (w * K) := by
      rw [← Real.exp_log (div_pos hA_pos hc_pos)]
      exact Real.exp_lt_exp.mpr hlog
    rw [show -w * K = -(w * K) from by ring, Real.exp_neg]
    have h1 : A < Real.exp (w * K) * c := (div_lt_iff₀ hc_pos).mp hexp_gt
    have h2 : A * (Real.exp (w * K))⁻¹ ≤ (Real.exp (w * K) * c) * (Real.exp (w * K))⁻¹ :=
      mul_le_mul_of_nonneg_right h1.le (inv_nonneg.mpr (Real.exp_pos _).le)
    have h3 : (Real.exp (w * K) * c) * (Real.exp (w * K))⁻¹ = c := by
      field_simp [(Real.exp_pos (w * K)).ne']
    linarith
  have hsinh_div_le : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → 0 < b →
      Real.sinh a / Real.sinh b ≤ Real.exp (a - b) := by
    intro a b ha hab hb
    have hshb : 0 < Real.sinh b := Real.sinh_pos_iff.mpr hb
    rw [div_le_iff₀ hshb, Real.sinh_eq, Real.sinh_eq]
    have h1 : Real.exp (a - b) * ((Real.exp b - Real.exp (-b)) / 2) =
        (Real.exp a - Real.exp (a - 2 * b)) / 2 := by
      have he1 : Real.exp (a - b) * Real.exp b = Real.exp a := by
        rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (a - b) * Real.exp (-b) = Real.exp (a - 2 * b) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    rw [h1]
    have hexp_mono : Real.exp (a - 2 * b) ≤ Real.exp (-a) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  have huO := hsurv.uOver_sub_uTilde_pos
  obtain ⟨M_cap, hM_cap_eq⟩ : ∃ M_cap,
      M_cap = (P.uOver - P.uTilde) * (((P.ε + K) ^ 3 - P.ε ^ 3) / 3) +
        c * ((P.ε + K) ^ 3 / 3) := ⟨_, rfl⟩
  have hM_cap_pos : 0 < M_cap := by
    rw [hM_cap_eq]
    have hcube : 0 < (P.ε + K) ^ 3 - P.ε ^ 3 := by
      have hdiff : (P.ε + K) ^ 3 - P.ε ^ 3 = K * (3 * P.ε ^ 2 + 3 * P.ε * K + K ^ 2) := by ring
      rw [hdiff]
      have hq : 0 < 3 * P.ε ^ 2 + 3 * P.ε * K + K ^ 2 := by
        have h1 : 0 < P.ε ^ 2 := sq_pos_of_pos P.ε_pos
        have h2 : 0 < P.ε * K := mul_pos P.ε_pos hK_pos
        have h3 : 0 < K ^ 2 := sq_pos_of_pos hK_pos
        linarith
      exact mul_pos hK_pos hq
    have hcube2 : 0 < (P.ε + K) ^ 3 := pow_pos (add_pos P.ε_pos hK_pos) 3
    have ht1 : 0 < (P.uOver - P.uTilde) * (((P.ε + K) ^ 3 - P.ε ^ 3) / 3) :=
      mul_pos huO (div_pos hcube (by norm_num))
    have ht2 : 0 < c * ((P.ε + K) ^ 3 / 3) :=
      mul_pos hc_pos (div_pos hcube2 (by norm_num))
    linarith
  obtain ⟨B_quad, hB_quad_eq⟩ : ∃ B_quad, B_quad = 3 * K * (P.uOver - P.uTilde) / c := ⟨_, rfl⟩
  have hB_quad_pos : 0 < B_quad := by
    rw [hB_quad_eq]
    exact div_pos (mul_pos (mul_pos (by norm_num) hK_pos) huO) hc_pos
  obtain ⟨R₁, hR₁_eq⟩ : ∃ R₁,
      R₁ = max (P.ε + 2 * K + 1) (max (8 * B_quad + K + 1) (6 * M_cap / c + K + 2)) := ⟨_, rfl⟩
  have hR₁_gt_2K : P.ε + 2 * K < R₁ := by
    have : P.ε + 2 * K + 1 ≤ R₁ := hR₁_eq ▸ le_max_left _ _
    linarith
  have hR₁_gt_ε : P.ε < R₁ := by linarith
  refine ⟨R₁, hR₁_gt_ε, ?_⟩
  let f : ℝ → ℝ := fun r ↦ (stationaryDensity P R₁ r - P.uTilde) * r ^ 2
  have hf_cont : Continuous f :=
    (((contDiff_stationaryDensity P R₁ (n := 1)).continuous.sub continuous_const).mul
      (continuous_pow 2))
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable (μ := volume) P.ε (P.ε + K))
    (hf_cont.intervalIntegrable (μ := volume) (P.ε + K) (R₁ - K))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable (μ := volume) P.ε (R₁ - K))
    (hf_cont.intervalIntegrable (μ := volume) (R₁ - K) R₁)
  rw [← hsplit2, ← hsplit1]
  have hcap_upper : ∀ r ∈ Icc P.ε R₁, f r ≤ (P.uOver - P.uTilde) * r ^ 2 := by
    intro r hr
    exact mul_le_mul_of_nonneg_right
      (by linarith [(stationaryDensity_bounds hsurv hR₁_gt_ε hr).2]) (sq_nonneg r)
  have hint_cap1 : ∫ r in P.ε..(P.ε + K), f r ≤
      (P.uOver - P.uTilde) * (((P.ε + K) ^ 3 - P.ε ^ 3) / 3) := by
    calc
      ∫ r in P.ε..(P.ε + K), f r
        ≤ ∫ r in P.ε..(P.ε + K), (P.uOver - P.uTilde) * r ^ 2 :=
          intervalIntegral.integral_mono_on (by linarith)
            (hf_cont.intervalIntegrable (μ := volume) _ _)
            ((continuous_const.mul (continuous_pow 2)).intervalIntegrable (μ := volume) _ _)
            fun r hr ↦ hcap_upper r ⟨hr.1, by linarith [hr.2]⟩
      _ = (P.uOver - P.uTilde) * (((P.ε + K) ^ 3 - P.ε ^ 3) / 3) := by
          rw [intervalIntegral.integral_const_mul, integral_pow]; ring
  have hint_cap2 : ∫ r in (R₁ - K)..R₁, f r ≤
      (P.uOver - P.uTilde) * ((R₁ ^ 3 - (R₁ - K) ^ 3) / 3) := by
    calc
      ∫ r in (R₁ - K)..R₁, f r
        ≤ ∫ r in (R₁ - K)..R₁, (P.uOver - P.uTilde) * r ^ 2 :=
          intervalIntegral.integral_mono_on (by linarith)
            (hf_cont.intervalIntegrable (μ := volume) _ _)
            ((continuous_const.mul (continuous_pow 2)).intervalIntegrable (μ := volume) _ _)
            fun r hr ↦ hcap_upper r ⟨by linarith [hr.1], hr.2⟩
      _ = (P.uOver - P.uTilde) * ((R₁ ^ 3 - (R₁ - K) ^ 3) / 3) := by
          rw [intervalIntegral.integral_const_mul, integral_pow]; ring
  have hmid_upper : ∀ r ∈ Icc (P.ε + K) (R₁ - K), f r ≤ -c * r ^ 2 := by
    intro r hr
    have hL_pos : 0 < w * (R₁ - P.ε) := mul_pos hw (sub_pos.mpr hR₁_gt_ε)
    have hd1 : Real.sinh (w * (r - P.ε)) / Real.sinh (w * (R₁ - P.ε)) ≤ Real.exp (-w * K) := by
      refine (hsinh_div_le (mul_nonneg hw.le (by linarith [hr.1]))
        (mul_le_mul_of_nonneg_left (by linarith [hr.2]) hw.le) hL_pos).trans ?_
      exact Real.exp_le_exp.mpr (by nlinarith [hr.2])
    have hd2 : Real.sinh (w * (R₁ - r)) / Real.sinh (w * (R₁ - P.ε)) ≤ Real.exp (-w * K) := by
      refine (hsinh_div_le (mul_nonneg hw.le (by linarith [hr.2]))
        (mul_le_mul_of_nonneg_left (by linarith [hr.1]) hw.le) hL_pos).trans ?_
      exact Real.exp_le_exp.mpr (by nlinarith [hr.1])
    have hu_le : stationaryDensity P R₁ r - P.equilDensity ≤ c := by
      rw [stationaryDensity_def, add_sub_cancel_right, add_div, mul_div_assoc, mul_div_assoc,
        ← hw_eq]
      have ha := hsurv.uOver_sub_equilDensity_pos
      have hb := hsurv.uUnder_sub_equilDensity_pos
      calc
        (P.uOver - P.equilDensity) *
            (Real.sinh (w * (r - P.ε)) / Real.sinh (w * (R₁ - P.ε))) +
          (P.uUnder - P.equilDensity) *
            (Real.sinh (w * (R₁ - r)) / Real.sinh (w * (R₁ - P.ε)))
          ≤ (P.uOver - P.equilDensity) * Real.exp (-w * K) +
              (P.uUnder - P.equilDensity) * Real.exp (-w * K) := by nlinarith
        _ = A * Real.exp (-w * K) := by rw [hA_eq]; ring
        _ ≤ c := hexp_le
    have hsub_le : stationaryDensity P R₁ r - P.uTilde ≤ -c := by
      linarith [show c = (P.uTilde - P.equilDensity) / 2 from hc_eq]
    dsimp only [f]
    exact mul_le_mul_of_nonneg_right hsub_le (sq_nonneg r)
  have hint_mid : ∫ r in (P.ε + K)..(R₁ - K), f r ≤
      -c * (((R₁ - K) ^ 3 - (P.ε + K) ^ 3) / 3) := by
    calc
      ∫ r in (P.ε + K)..(R₁ - K), f r
        ≤ ∫ r in (P.ε + K)..(R₁ - K), -c * r ^ 2 :=
          intervalIntegral.integral_mono_on (by linarith)
            (hf_cont.intervalIntegrable (μ := volume) _ _)
            ((continuous_const.mul (continuous_pow 2)).intervalIntegrable (μ := volume) _ _)
            hmid_upper
      _ = -c * (((R₁ - K) ^ 3 - (P.ε + K) ^ 3) / 3) := by
          rw [intervalIntegral.integral_const_mul, integral_pow]; ring
  have hR₁_b1 : 8 * B_quad + K + 1 ≤ R₁ :=
    hR₁_eq ▸ le_trans (le_max_left _ _) (le_max_right _ _)
  have hR₁_b2 : 6 * M_cap / c + K + 2 ≤ R₁ :=
    hR₁_eq ▸ le_trans (le_max_right _ _) (le_max_right _ _)
  have hS_ge_1 : 1 ≤ R₁ - K := by linarith [P.ε_pos, hK_pos]
  have hR1_le_2S : R₁ ≤ 2 * (R₁ - K) := by linarith [P.ε_pos]
  have hR1_sq : R₁ ^ 2 ≤ 4 * (R₁ - K) ^ 2 := by
    have hpos : 0 ≤ R₁ := (P.ε_pos.trans hR₁_gt_ε).le
    nlinarith
  have hquad_le : R₁ ^ 3 - (R₁ - K) ^ 3 ≤ 12 * K * (R₁ - K) ^ 2 := by
    have hid : R₁ ^ 3 - (R₁ - K) ^ 3 = 3 * K * R₁ ^ 2 - K ^ 2 * (3 * R₁ - K) := by ring
    have hrem : 0 ≤ K ^ 2 * (3 * R₁ - K) :=
      mul_nonneg (sq_nonneg K) (by linarith [P.ε_pos, hK_pos])
    have hdiff : R₁ ^ 3 - (R₁ - K) ^ 3 ≤ 3 * K * R₁ ^ 2 := by linarith
    have h3K : 0 ≤ 3 * K := by linarith
    have hmul := mul_le_mul_of_nonneg_left hR1_sq h3K
    linarith
  have hdom1 : (P.uOver - P.uTilde) * ((R₁ ^ 3 - (R₁ - K) ^ 3) / 3) ≤
      (c / 2) * ((R₁ - K) ^ 3 / 3) := by
    have hB : 8 * B_quad ≤ R₁ - K := by linarith
    have hmulB : 24 * K * (P.uOver - P.uTilde) ≤ c * (R₁ - K) := by
      have hclear := (div_le_iff₀ hc_pos).mp
        (show (3 * K * (P.uOver - P.uTilde)) / c ≤ (R₁ - K) / 8 by
          rw [← hB_quad_eq]; linarith)
      linarith
    have hS2 : 0 ≤ (R₁ - K) ^ 2 := sq_nonneg _
    have hstep1 : 24 * K * (P.uOver - P.uTilde) * (R₁ - K) ^ 2 ≤
        c * (R₁ - K) * (R₁ - K) ^ 2 :=
      mul_le_mul_of_nonneg_right hmulB hS2
    have hstep2 : 2 * (P.uOver - P.uTilde) * (R₁ ^ 3 - (R₁ - K) ^ 3) ≤
        2 * (P.uOver - P.uTilde) * (12 * K * (R₁ - K) ^ 2) :=
      mul_le_mul_of_nonneg_left hquad_le (by linarith)
    have halg1 : 2 * (P.uOver - P.uTilde) * (12 * K * (R₁ - K) ^ 2) =
        24 * K * (P.uOver - P.uTilde) * (R₁ - K) ^ 2 := by ring
    have halg2 : c * (R₁ - K) * (R₁ - K) ^ 2 = c * (R₁ - K) ^ 3 := by ring
    linarith
  have hdom2 : M_cap < (c / 2) * ((R₁ - K) ^ 3 / 3) := by
    have hM : 6 * M_cap / c < R₁ - K := by linarith
    have hclear : 6 * M_cap < c * (R₁ - K) := by
      have h1 := (div_lt_iff₀ hc_pos).mp hM
      linarith [mul_comm (R₁ - K) c]
    have hS_cube : R₁ - K ≤ (R₁ - K) ^ 3 := by
      have hsq : 1 ≤ (R₁ - K) ^ 2 := by
        have h1 : 1 * 1 ≤ (R₁ - K) * (R₁ - K) :=
          mul_le_mul hS_ge_1 hS_ge_1 zero_le_one (by linarith)
        linarith [show (R₁ - K) * (R₁ - K) = (R₁ - K) ^ 2 by ring]
      have h1 : (R₁ - K) * 1 ≤ (R₁ - K) * (R₁ - K) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by linarith)
      linarith [show (R₁ - K) * (R₁ - K) ^ 2 = (R₁ - K) ^ 3 by ring]
    have hstep : c * (R₁ - K) ≤ c * (R₁ - K) ^ 3 :=
      mul_le_mul_of_nonneg_left hS_cube hc_pos.le
    linarith
  rw [hM_cap_eq] at hdom2
  linarith [hint_cap1, hint_cap2, hint_mid, hdom1, hdom2]

/-- Necessary and sufficient condition for existence of a stationary free-boundary radius:
assuming `ũ < u̲ < ū`, there exists `R_0 > \varepsilon` with
`\int_\varepsilon^{R_0} (u_\star(r) - \widetilde u) r^2 dr = 0` if and only if
`\widetilde u > \Gamma u_B / \lambda`. -/
theorem exists_stationary_radius_iff {P : AngiogenesisParams} (hbnd : P.HasBoundaryOrder) :
    (∃ R₀ > P.ε, ∫ r in P.ε..R₀, (stationaryDensity P R₀ r - P.uTilde) * r ^ 2 = 0) ↔
      P.equilDensity < P.uTilde := by
  constructor
  · rintro ⟨R₀, hR₀, hint_zero⟩
    by_contra hle
    push Not at hle
    obtain ⟨w, hw_eq⟩ : ∃ w, w = Real.sqrt P.lam := ⟨_, rfl⟩
    have hw : 0 < w := hw_eq ▸ Real.sqrt_pos.mpr P.lam_pos
    have hshL : 0 < Real.sinh (w * (R₀ - P.ε)) :=
      Real.sinh_pos_iff.mpr (mul_pos hw (sub_pos.mpr hR₀))
    let g : ℝ → ℝ := fun r ↦ (stationaryDensity P R₀ r - P.uTilde) * r ^ 2
    have hg_cont : ContinuousOn g (Icc P.ε R₀) :=
      (((contDiff_stationaryDensity P R₀ (n := 1)).continuous.sub continuous_const).mul
        (continuous_pow 2)).continuousOn
    have hg_nonneg : ∀ r ∈ Icc P.ε R₀, 0 ≤ g r := by
      intro r hr
      dsimp only [g]
      refine mul_nonneg ?_ (sq_nonneg r)
      have hx : 0 ≤ w * (r - P.ε) := mul_nonneg hw.le (sub_nonneg.mpr hr.1)
      have hy : 0 ≤ w * (R₀ - r) := mul_nonneg hw.le (sub_nonneg.mpr hr.2)
      have hsum : w * (r - P.ε) + w * (R₀ - r) = w * (R₀ - P.ε) := by ring
      have hsub := sinh_add_sinh_le_sinh_add hx hy
      rw [hsum] at hsub
      have hrew : stationaryDensity P R₀ r - P.uTilde =
          ((P.uOver - P.uTilde) * Real.sinh (w * (r - P.ε)) +
            (P.uUnder - P.uTilde) * Real.sinh (w * (R₀ - r)) +
            (P.equilDensity - P.uTilde) *
              (Real.sinh (w * (R₀ - P.ε)) - Real.sinh (w * (r - P.ε)) -
                Real.sinh (w * (R₀ - r)))) /
            Real.sinh (w * (R₀ - P.ε)) := by
        rw [stationaryDensity_def, ← hw_eq, eq_div_iff hshL.ne', sub_mul, add_mul,
          div_mul_cancel₀ _ hshL.ne']
        ring
      rw [hrew]
      refine div_nonneg ?_ hshL.le
      have hshx : 0 ≤ Real.sinh (w * (r - P.ε)) := Real.sinh_nonneg_iff.mpr hx
      have hshy : 0 ≤ Real.sinh (w * (R₀ - r)) := Real.sinh_nonneg_iff.mpr hy
      have huO : 0 < P.uOver - P.uTilde := sub_pos.mpr (hbnd.1.trans hbnd.2)
      have huU : 0 < P.uUnder - P.uTilde := sub_pos.mpr hbnd.1
      have ht1 : 0 ≤ (P.uOver - P.uTilde) * Real.sinh (w * (r - P.ε)) :=
        mul_nonneg huO.le hshx
      have ht2 : 0 ≤ (P.uUnder - P.uTilde) * Real.sinh (w * (R₀ - r)) :=
        mul_nonneg huU.le hshy
      have ht3 : 0 ≤ (P.equilDensity - P.uTilde) *
          (Real.sinh (w * (R₀ - P.ε)) - Real.sinh (w * (r - P.ε)) - Real.sinh (w * (R₀ - r))) :=
        mul_nonneg (sub_nonneg.mpr hle) (by linarith)
      linarith
    set r_mid := (P.ε + R₀) / 2
    have hr_mid_Ioo : r_mid ∈ Ioo P.ε R₀ := by dsimp [r_mid]; constructor <;> linarith
    have hg_mid_pos : 0 < g r_mid := by
      dsimp only [g]
      have hr_pos : 0 < r_mid := P.ε_pos.trans hr_mid_Ioo.1
      refine mul_pos ?_ (sq_pos_of_pos hr_pos)
      have hx : 0 < w * (r_mid - P.ε) := mul_pos hw (sub_pos.mpr hr_mid_Ioo.1)
      have hy : 0 < w * (R₀ - r_mid) := mul_pos hw (sub_pos.mpr hr_mid_Ioo.2)
      have hsum : w * (r_mid - P.ε) + w * (R₀ - r_mid) = w * (R₀ - P.ε) := by ring
      have hlt := sinh_add_sinh_lt_sinh_add hx hy
      rw [hsum] at hlt
      have hrew : stationaryDensity P R₀ r_mid - P.uTilde =
          ((P.uOver - P.uTilde) * Real.sinh (w * (r_mid - P.ε)) +
            (P.uUnder - P.uTilde) * Real.sinh (w * (R₀ - r_mid)) +
            (P.equilDensity - P.uTilde) *
              (Real.sinh (w * (R₀ - P.ε)) - Real.sinh (w * (r_mid - P.ε)) -
                Real.sinh (w * (R₀ - r_mid)))) /
            Real.sinh (w * (R₀ - P.ε)) := by
        rw [stationaryDensity_def, ← hw_eq, eq_div_iff hshL.ne', sub_mul, add_mul,
          div_mul_cancel₀ _ hshL.ne']
        ring
      rw [hrew]
      refine div_pos ?_ hshL
      have hshx : 0 < Real.sinh (w * (r_mid - P.ε)) := Real.sinh_pos_iff.mpr hx
      have hshy : 0 < Real.sinh (w * (R₀ - r_mid)) := Real.sinh_pos_iff.mpr hy
      have huO : 0 < P.uOver - P.uTilde := sub_pos.mpr (hbnd.1.trans hbnd.2)
      have huU : 0 < P.uUnder - P.uTilde := sub_pos.mpr hbnd.1
      have ht1 : 0 < (P.uOver - P.uTilde) * Real.sinh (w * (r_mid - P.ε)) := mul_pos huO hshx
      have ht2 : 0 < (P.uUnder - P.uTilde) * Real.sinh (w * (R₀ - r_mid)) := mul_pos huU hshy
      have ht3 : 0 ≤ (P.equilDensity - P.uTilde) *
          (Real.sinh (w * (R₀ - P.ε)) - Real.sinh (w * (r_mid - P.ε)) -
            Real.sinh (w * (R₀ - r_mid))) :=
        mul_nonneg (sub_nonneg.mpr hle) (by linarith)
      linarith
    have hint_pos : 0 < ∫ r in P.ε..R₀, g r :=
      intervalIntegral.integral_pos hR₀ hg_cont (fun x hx ↦ hg_nonneg x (Ioc_subset_Icc_self hx))
        ⟨r_mid, Ioo_subset_Icc_self hr_mid_Ioo, hg_mid_pos⟩
    linarith
  · intro heq
    obtain ⟨δ₀, hδ₀_pos, hpos_small⟩ := exists_small_radius_stationaryMoment_pos hbnd heq
    obtain ⟨R₁, hR₁_gt, hneg_large⟩ := exists_large_radius_stationaryMoment_neg hbnd heq
    set R_low := P.ε + min (δ₀ / 2) ((R₁ - P.ε) / 2)
    have hmin_pos : 0 < min (δ₀ / 2) ((R₁ - P.ε) / 2) :=
      lt_min (half_pos hδ₀_pos) (half_pos (sub_pos.mpr hR₁_gt))
    have hR_low_gt : P.ε < R_low := by dsimp [R_low]; linarith
    have hR_low_lt_R₁ : R_low ≤ R₁ := by
      have : min (δ₀ / 2) ((R₁ - P.ε) / 2) ≤ (R₁ - P.ε) / 2 := min_le_right _ _
      dsimp [R_low]
      linarith
    have hpos_low : 0 < ∫ r in P.ε..R_low, (stationaryDensity P R_low r - P.uTilde) * r ^ 2 := by
      refine hpos_small R_low ⟨hR_low_gt, ?_⟩
      have : min (δ₀ / 2) ((R₁ - P.ε) / 2) < δ₀ :=
        lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos)
      dsimp [R_low]
      linarith
    have hcont_Icc : ContinuousOn
        (fun R₀ ↦ ∫ r in P.ε..R₀, (stationaryDensity P R₀ r - P.uTilde) * r ^ 2)
        (Icc R_low R₁) :=
      (continuousOn_stationaryMoment P).mono fun R hR ↦ lt_of_lt_of_le hR_low_gt hR.1
    obtain ⟨R₀, hR₀_mem, hR₀_eq⟩ := intermediate_value_Icc' hR_low_lt_R₁ hcont_Icc
      ⟨hneg_large.le, hpos_low.le⟩
    exact ⟨R₀, lt_of_lt_of_le hR_low_gt hR₀_mem.1, hR₀_eq⟩

/-- Under `P.HasSurvivalRegime`, `stationaryRadiusSet P` is nonempty. -/
theorem stationaryRadiusSet_nonempty {P : AngiogenesisParams} (hsurv : P.HasSurvivalRegime) :
    (stationaryRadiusSet P).Nonempty := by
  obtain ⟨R₀, hR₀, heq⟩ := (exists_stationary_radius_iff hsurv.hasBoundaryOrder).mpr hsurv.1
  exact ⟨R₀, hR₀, heq⟩

/-- `stationaryRadiusSet P` is bounded below by `\varepsilon`. -/
theorem stationaryRadiusSet_bddBelow (P : AngiogenesisParams) :
    BddBelow (stationaryRadiusSet P) :=
  ⟨P.ε, fun _ hR ↦ hR.1.le⟩

/-- Under `P.HasSurvivalRegime`, the infimum of `stationaryRadiusSet P` belongs to
`stationaryRadiusSet P`. -/
theorem stationaryRadiusSet_sInf_mem {P : AngiogenesisParams} (hsurv : P.HasSurvivalRegime) :
    sInf (stationaryRadiusSet P) ∈ stationaryRadiusSet P := by
  obtain ⟨δ₀, hδ₀_pos, hpos_small⟩ :=
    exists_small_radius_stationaryMoment_pos hsurv.hasBoundaryOrder hsurv.1
  have hsub : stationaryRadiusSet P ⊆ Ici (P.ε + δ₀) := by
    intro R₀ hR₀
    exact not_lt.mp fun hlt ↦ by
      have hpos := hpos_small R₀ ⟨hR₀.1, hlt⟩
      linarith [hR₀.2]
  have heq_set : stationaryRadiusSet P =
      {R₀ | P.ε + δ₀ ≤ R₀ ∧
        ∫ r in P.ε..R₀, (stationaryDensity P R₀ r - P.uTilde) * r ^ 2 ≤ 0} ∩
      {R₀ | P.ε + δ₀ ≤ R₀ ∧
        0 ≤ ∫ r in P.ε..R₀, (stationaryDensity P R₀ r - P.uTilde) * r ^ 2} := by
    ext R₀
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro hR₀
      exact ⟨⟨hsub hR₀, hR₀.2.le⟩, hsub hR₀, hR₀.2.ge⟩
    · rintro ⟨⟨hge, hle⟩, _, hge0⟩
      exact ⟨by linarith, le_antisymm hle hge0⟩
  have hclosed : IsClosed (stationaryRadiusSet P) := by
    rw [heq_set]
    have hc1 : IsClosed {R₀ | P.ε + δ₀ ≤ R₀ ∧
        ∫ r in P.ε..R₀, (stationaryDensity P R₀ r - P.uTilde) * r ^ 2 ≤ 0} :=
      isClosed_Ici.isClosed_le
        ((continuousOn_stationaryMoment P).mono fun R hR ↦
          lt_of_lt_of_le (lt_add_of_pos_right P.ε hδ₀_pos) hR)
        continuousOn_const
    have hc2 : IsClosed {R₀ | P.ε + δ₀ ≤ R₀ ∧
        0 ≤ ∫ r in P.ε..R₀, (stationaryDensity P R₀ r - P.uTilde) * r ^ 2} :=
      isClosed_Ici.isClosed_le continuousOn_const
        ((continuousOn_stationaryMoment P).mono fun R hR ↦
          lt_of_lt_of_le (lt_add_of_pos_right P.ε hδ₀_pos) hR)
    exact hc1.inter hc2
  exact hclosed.csInf_mem (stationaryRadiusSet_nonempty hsurv) (stationaryRadiusSet_bddBelow P)

/-- Minimal stationary outer tumor radius
`R_0 := \inf \{R > \varepsilon : \int_\varepsilon^R (u_\star - \widetilde u) r^2 dr = 0\}`. -/
def stationaryRadius (P : AngiogenesisParams) : ℝ := sInf (stationaryRadiusSet P)

/-- Under `P.HasSurvivalRegime`, `\varepsilon < stationaryRadius P`. -/
theorem eps_lt_stationaryRadius {P : AngiogenesisParams} (hsurv : P.HasSurvivalRegime) :
    P.ε < stationaryRadius P :=
  (stationaryRadiusSet_sInf_mem hsurv).1

/-- Under `P.HasSurvivalRegime`, `stationaryRadius P` satisfies the stationary free-boundary
condition `\int_\varepsilon^{R_0} (u_\star(r) - \widetilde u) r^2 dr = 0`. -/
theorem stationaryRadius_integral_eq_zero {P : AngiogenesisParams} (hsurv : P.HasSurvivalRegime) :
    ∫ r in P.ε..(stationaryRadius P),
      (stationaryDensity P (stationaryRadius P) r - P.uTilde) * r ^ 2 = 0 :=
  (stationaryRadiusSet_sInf_mem hsurv).2

/-- Minimality of `stationaryRadius P`: every `R \in (\varepsilon, stationaryRadius P)` has
strictly positive proliferation moment
`\int_\varepsilon^R (u_\star(r) - \widetilde u) r^2 dr > 0`. -/
theorem stationaryMoment_pos_of_lt_stationaryRadius {P : AngiogenesisParams}
    (hsurv : P.HasSurvivalRegime) {R : ℝ} (hR_lo : P.ε < R) (hR_hi : R < stationaryRadius P) :
    0 < ∫ r in P.ε..R, (stationaryDensity P R r - P.uTilde) * r ^ 2 := by
  obtain ⟨δ₀, hδ₀_pos, hpos_small⟩ :=
    exists_small_radius_stationaryMoment_pos hsurv.hasBoundaryOrder hsurv.1
  by_contra hle
  push Not at hle
  set r₁ := P.ε + min (δ₀ / 2) ((R - P.ε) / 2)
  have hmin_pos : 0 < min (δ₀ / 2) ((R - P.ε) / 2) :=
    lt_min (half_pos hδ₀_pos) (half_pos (sub_pos.mpr hR_lo))
  have hr₁_gt : P.ε < r₁ := by dsimp [r₁]; linarith
  have hr₁_le_R : r₁ ≤ R := by
    have : min (δ₀ / 2) ((R - P.ε) / 2) ≤ (R - P.ε) / 2 := min_le_right _ _
    dsimp [r₁]; linarith
  have hpos_r₁ : 0 < ∫ r in P.ε..r₁, (stationaryDensity P r₁ r - P.uTilde) * r ^ 2 := by
    refine hpos_small r₁ ⟨hr₁_gt, ?_⟩
    have : min (δ₀ / 2) ((R - P.ε) / 2) < δ₀ :=
      lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos)
    dsimp [r₁]; linarith
  have hcont_Icc : ContinuousOn
      (fun R₀ ↦ ∫ r in P.ε..R₀, (stationaryDensity P R₀ r - P.uTilde) * r ^ 2)
      (Icc r₁ R) :=
    (continuousOn_stationaryMoment P).mono fun x hx ↦ lt_of_lt_of_le hr₁_gt hx.1
  obtain ⟨R₀, hR₀_mem, hR₀_eq⟩ := intermediate_value_Icc' hr₁_le_R hcont_Icc ⟨hle, hpos_r₁.le⟩
  have hmem : R₀ ∈ stationaryRadiusSet P := ⟨lt_of_lt_of_le hr₁_gt hR₀_mem.1, hR₀_eq⟩
  have hge : stationaryRadius P ≤ R₀ := csInf_le (stationaryRadiusSet_bddBelow P) hmem
  linarith [hR₀_mem.2]

/-- Under `P.HasSurvivalRegime` and `\kappa > 0`, the time-independent pair
`(u(r, t) := stationaryDensity P R₀ r, s(t) := R₀)` with `R₀ := stationaryRadius P` is a classical
radial solution of the coupled free-boundary problem. -/
theorem isClassicalRadialSolution_stationary {P : AngiogenesisParams}
    (hsurv : P.HasSurvivalRegime) {κ : ℝ} (hκ : 0 < κ) :
    IsClassicalRadialSolution P κ (stationaryDensity P (stationaryRadius P))
      (fun r _ ↦ stationaryDensity P (stationaryRadius P) r)
      (fun _ ↦ stationaryRadius P) := by
  set R₀ := stationaryRadius P
  have hR₀ : P.ε < R₀ := eps_lt_stationaryRadius hsurv
  refine
    { κ_pos := hκ
      ε_lt_s_zero := hR₀
      contDiffOn_u₀ := (contDiff_stationaryDensity P R₀).contDiffOn
      contDiffOn_s := contDiff_const.contDiffOn
      continuousOn_u := ((contDiff_stationaryDensity P R₀ (n := 1)).continuous.comp
        continuous_fst).continuousOn
      differentiableOn_r := fun _ _ _ ↦
        (contDiff_stationaryDensity P R₀ (n := 1)).differentiable one_ne_zero |>.differentiableOn
      continuousOn_deriv_r := by
        have hderiv_eq : ∀ p ∈ activeRadialClosedDomain P.ε (fun _ ↦ R₀),
            derivWithin (stationaryDensity P R₀) (Icc P.ε R₀) p.1 =
              deriv (stationaryDensity P R₀) p.1 := by
          intro p hp
          exact ((contDiff_stationaryDensity P R₀ (n := 1)).differentiable one_ne_zero
            p.1).hasDerivAt.hasDerivWithinAt.derivWithin
            (uniqueDiffOn_Icc hR₀ p.1 ⟨hp.2.2.1, hp.2.2.2⟩)
        refine ContinuousOn.congr ?_ hderiv_eq
        exact (((contDiff_stationaryDensity P R₀ (n := 2)).continuous_deriv (by norm_num)).comp
          continuous_fst).continuousOn
      contDiffAt_r_two := fun _ _ _ _ ↦ (contDiff_stationaryDensity P R₀ (n := 2)).contDiffAt
      differentiableAt_t := fun _ _ _ _ ↦ differentiableAt_const _
      continuousOn_deriv_t := by
        have h0 : (fun p : ℝ × ℝ ↦ deriv (fun _ : ℝ ↦ stationaryDensity P R₀ p.1) p.2) =
            fun _ ↦ 0 := by
          funext p; simp
        rw [h0]
        exact continuousOn_const
      bddAbove_deriv_t := by
        intro η T _ _
        refine ⟨0, ?_⟩
        rintro y ⟨p, _, rfl⟩
        simp
      pde_eq := by
        intro t _ r _
        rw [deriv_const, mul_zero]
        linarith [stationaryDensity_ode P hR₀ r]
      bc_inner := fun _ _ _ ↦ stationaryDensity_eps P hR₀
      bc_outer := fun _ _ _ ↦ stationaryDensity_outer P hR₀
      ic_eq := fun _ _ ↦ rfl
      free_boundary := by
        intro t ht
        have hd0 : derivWithin (fun _ : ℝ ↦ R₀) (Ici 0) t = 0 :=
          (hasDerivWithinAt_const t (Ici 0) R₀).derivWithin (uniqueDiffOn_Ici 0 t ht)
        rw [hd0, mul_zero, max_eq_left hR₀.le, stationaryRadius_integral_eq_zero hsurv, mul_zero] }

/-- Under `P.HasSurvivalRegime` and `\kappa > 0`, the radial stationary profile lifts to a
classical three-dimensional solution on `EuclideanSpace ℝ (Fin 3)`. -/
theorem isClassical3DSolution_stationary {P : AngiogenesisParams} (hsurv : P.HasSurvivalRegime)
    {κ : ℝ} (hκ : 0 < κ) :
    IsClassical3DSolution P κ (stationaryDensity P (stationaryRadius P))
      (fun x _ ↦ stationaryDensity P (stationaryRadius P) ‖x‖)
      (fun _ ↦ stationaryRadius P) :=
  (isClassicalRadialSolution_stationary hsurv hκ).to3DSolution

end Papers.arxiv_2607_05610

