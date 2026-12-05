module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis S. Grebenkov, "Survival in a
   partially reactive wedge", arXiv:2609.02665 (v1), https://arxiv.org/abs/2609.02665. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_02665.Defs
public import Papers.arxiv_2609_02665.ExactIntegerWedge
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Conformal and One-Dimensional Fractional Formulation of the Connection Problem

Formalization of Section 2.6 of Grebenkov's study of survival in a partially reactive planar wedge
of opening angle `α`, proving all results under standard Lean axioms. Under the conformal map
`w = z^ν` (`ν = π / α`), the wedge `Ω_α = {(ρ, φ) : ρ > 0, -α / 2 < φ < α / 2}` maps bijectively
onto the open right half-plane `{w : ℂ | 0 < w.re}`, transforming the inner harmonic Robin problem
into a half-plane harmonic problem with boundary condition `∂_n H + (1 / ν) |y|^{1/ν - 1} H = 0` on
`x = 0` and a one-dimensional nonlocal fractional equation for the boundary trace `g(y) = H(0, y)`.

## Main declarations

- `Papers.arxiv_2609_02665.conformalWedgeMap`,
  `Papers.arxiv_2609_02665.conformalWedgeMap_polar`,
  `Papers.arxiv_2609_02665.conformalWedgeMap_re_pos`,
  `Papers.arxiv_2609_02665.conformalWedgeMap_bijOn_rightHalfPlane`,
  `Papers.arxiv_2609_02665.conformalWedgeMap_analyticAt`,
  `Papers.arxiv_2609_02665.norm_deriv_conformalWedgeMap`:
  Conformal map `w = z^ν`, polar formula, bijection onto `{w : ℂ | 0 < w.re}`, complex analyticity
  on `Ω_α`, and derivative modulus `|dw/dz| = ν ρ^{ν - 1}`.
- `Papers.arxiv_2609_02665.conformalWedgeMap_upper_ray`,
  `Papers.arxiv_2609_02665.conformalWedgeMap_lower_ray`,
  `Papers.arxiv_2609_02665.boundary_deriv_modulus_eq`:
  Boundary ray images `w = ±i ρ^ν` and boundary Jacobian `ν ρ^{ν - 1} = ν |y|^{1 - 1/ν}`.
- `Papers.arxiv_2609_02665.inverseWedgeMap`,
  `Papers.arxiv_2609_02665.halfPlaneToPolar`,
  `Papers.arxiv_2609_02665.harmonicAt_comp_inverseWedgeMap`,
  `Papers.arxiv_2609_02665.halfPlaneRobinResidual`,
  `Papers.arxiv_2609_02665.halfPlaneRobinResidual_upper_iff`,
  `Papers.arxiv_2609_02665.halfPlaneRobinResidual_lower_iff`:
  Inverse conformal map `z = w^{1/ν}`, conformal invariance of harmonicity on `{w : ℂ | 0 < w.re}`,
  and exact chain-rule equivalence with the transformed boundary Robin condition on `x = 0`.
- `Papers.arxiv_2609_02665.halfPlaneRemainder`,
  `Papers.arxiv_2609_02665.harmonicAt_halfPlaneRemainder`,
  `Papers.arxiv_2609_02665.tendsto_halfPlaneRemainder_sublinear`,
  `Papers.arxiv_2609_02665.halfPlaneTrace`,
  `Papers.arxiv_2609_02665.halfPlaneDtN`,
  `Papers.arxiv_2609_02665.halfPlaneRobinResidual_eq_zero_iff_fractional`,
  `Papers.arxiv_2609_02665.tendsto_halfPlaneTrace_div_rpow`,
  `Papers.arxiv_2609_02665.exactHalfPlaneRemainder`,
  `Papers.arxiv_2609_02665.exactHalfPlaneRemainder_fractional_eq`,
  `Papers.arxiv_2609_02665.exactHalfPlaneTrace`,
  `Papers.arxiv_2609_02665.tendsto_exactHalfPlaneTrace_div_rpow`,
  `Papers.arxiv_2609_02665.recover_exactConnectionCoeff_of_halfPlaneTrace`:
  Harmonic sublinear remainder `V(x, y) = H(x, y) - b_ν x`, 1D fractional Dirichlet-to-Neumann
  equation, large-`|y|` trace asymptotics across all three `ν` growth regimes, direct solution of
  the fractional equation for integer `ν = n ≥ 1`, and independent recovery of `b_n = 1 / n!`.

## Source correspondence

- `wedge_v6.tex`, Section 2.6, Eqs. (18)–(21) and lines 467–513.
-/

public section

namespace Papers.arxiv_2609_02665

open Complex Real Finset Filter Asymptotics InnerProductSpace
open scoped Topology Papers.arxiv_2609_02665

/-! ### 1. Conformal Wedge-to-Half-Plane Mapping `w = z^ν` (Eq. (18), lines 474–479) -/

/-- Conformal mapping `w = z ^ ν` from the wedge `Ω_α` (`ν = π / α`) onto the open right
half-plane `{w : ℂ | 0 < w.re}` (Eq. (18)). -/
noncomputable def conformalWedgeMap (ν : ℝ) (z : ℂ) : ℂ :=
  z ^ (ν : ℂ)

lemma conformalWedgeMap_def (ν : ℝ) (z : ℂ) :
    conformalWedgeMap ν z = z ^ (ν : ℂ) := by
  unfold conformalWedgeMap
  rfl

private lemma complex_log_polarPoint {ρ φ : ℝ} (hρ : 0 < ρ)
    (hφ_low : -Real.pi < φ) (hφ_high : φ ≤ Real.pi) :
    Complex.log (polarPoint ρ φ) = (Real.log ρ : ℂ) + (φ : ℂ) * Complex.I := by
  have hexp :
      Complex.exp ((Real.log ρ : ℂ) + (φ : ℂ) * Complex.I) = polarPoint ρ φ := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ, polarPoint_def]
  have him : ((Real.log ρ : ℂ) + (φ : ℂ) * Complex.I).im = φ := by
    simp
  rw [← hexp]
  exact Complex.log_exp (by rwa [him]) (by rwa [him])

private lemma polarPoint_ne_zero {ρ φ : ℝ} (hρ : 0 < ρ) :
    polarPoint ρ φ ≠ 0 := by
  rw [polarPoint_def]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hρ)) (Complex.exp_ne_zero _)

private lemma polarPoint_mem_slitPlane {ρ φ : ℝ} (hρ : 0 < ρ)
    (hφ_low : -Real.pi < φ) (hφ_high : φ < Real.pi) :
    polarPoint ρ φ ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff_arg]
  refine ⟨?_, polarPoint_ne_zero hρ⟩
  have hlog := complex_log_polarPoint hρ hφ_low (le_of_lt hφ_high)
  have harg : Complex.arg (polarPoint ρ φ) = φ := by
    rw [← Complex.log_im, hlog]
    simp
  rw [harg]
  exact ne_of_lt hφ_high

/-- Polar representation `(ρ e^{i φ})^ν = ρ^ν e^{i ν φ}` for `ρ > 0` and `-π < φ ≤ π`
(Eq. (18)). -/
theorem conformalWedgeMap_polar (ν : ℝ) {ρ φ : ℝ} (hρ : 0 < ρ)
    (hφ_low : -Real.pi < φ) (hφ_high : φ ≤ Real.pi) :
    conformalWedgeMap ν (polarPoint ρ φ) = polarPoint (ρ ^ ν) (ν * φ) := by
  rw [conformalWedgeMap_def, Complex.cpow_def_of_ne_zero (polarPoint_ne_zero hρ),
    complex_log_polarPoint hρ hφ_low hφ_high, polarPoint_def, Real.rpow_def_of_pos hρ,
    Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- For `0 < α ≤ 2π` and `(ρ, φ) ∈ Ω_α`, `w = z^ν` (`ν = π / α`) lies in the open right
half-plane `Re(w) > 0` (lines 476–477). -/
theorem conformalWedgeMap_re_pos {α ρ φ : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 2 * Real.pi)
    (hmem : InWedgePolar α ρ φ) :
    0 < (conformalWedgeMap (wedgeExponent α) (polarPoint ρ φ)).re := by
  rcases hmem with ⟨hρ, hφ_low, hφ_high⟩
  have hφ_pi_low : -Real.pi < φ := by linarith
  have hφ_pi_high : φ ≤ Real.pi := by linarith
  rw [conformalWedgeMap_polar (wedgeExponent α) hρ hφ_pi_low hφ_pi_high, polarPoint_re]
  have hrpow_pos : 0 < ρ ^ wedgeExponent α := Real.rpow_pos_of_pos hρ _
  have hcos_pos : 0 < Real.cos (wedgeExponent α * φ) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · rw [wedgeExponent_def]
      have h1 : Real.pi / α * (-α / 2) < Real.pi / α * φ :=
        mul_lt_mul_of_pos_left hφ_low (div_pos Real.pi_pos hα_pos)
      have hα_ne : α ≠ 0 := ne_of_gt hα_pos
      have h2 : Real.pi / α * (-α / 2) = -Real.pi / 2 := by field_simp
      linarith
    · rw [wedgeExponent_def]
      have h1 : Real.pi / α * φ < Real.pi / α * (α / 2) :=
        mul_lt_mul_of_pos_left hφ_high (div_pos Real.pi_pos hα_pos)
      have hα_ne : α ≠ 0 := ne_of_gt hα_pos
      have h2 : Real.pi / α * (α / 2) = Real.pi / 2 := by field_simp
      linarith
  exact mul_pos hrpow_pos hcos_pos

/-- Image of `planarWedge α` under `conformalWedgeMap (wedgeExponent α)` is contained in
`{w : ℂ | 0 < w.re}`. -/
theorem conformalWedgeMap_mapsTo_rightHalfPlane {α : ℝ} (hα_pos : 0 < α)
    (hα_le : α ≤ 2 * Real.pi) :
    Set.MapsTo (conformalWedgeMap (wedgeExponent α)) (planarWedge α) {w : ℂ | 0 < w.re} := by
  rintro _ ⟨ρ, φ, hmem, rfl⟩
  exact conformalWedgeMap_re_pos hα_pos hα_le hmem

/-- `conformalWedgeMap ν` is complex-analytic at every point of `planarWedge α`
(`0 < α ≤ 2π`). -/
theorem conformalWedgeMap_analyticAt (ν : ℝ) {α : ℝ} (hα_le : α ≤ 2 * Real.pi)
    {z : ℂ} (hz : z ∈ planarWedge α) :
    AnalyticAt ℂ (conformalWedgeMap ν) z := by
  rcases hz with ⟨ρ, φ, ⟨hρ, hφ_low, hφ_high⟩, rfl⟩
  have hslit : polarPoint ρ φ ∈ Complex.slitPlane :=
    polarPoint_mem_slitPlane hρ (by linarith) (by linarith)
  exact analyticAt_id.cpow analyticAt_const hslit

/-- Derivative modulus `|dw / dz| = ν ρ^{ν - 1}` for `ν > 0`, `ρ > 0`, and `-π < φ < π`
(line 478). -/
theorem norm_deriv_conformalWedgeMap {ν ρ φ : ℝ} (hν : 0 < ν) (hρ : 0 < ρ)
    (hφ_low : -Real.pi < φ) (hφ_high : φ < Real.pi) :
    ‖deriv (conformalWedgeMap ν) (polarPoint ρ φ)‖ = ν * ρ ^ (ν - 1) := by
  set z := polarPoint ρ φ
  have hslit : z ∈ Complex.slitPlane := polarPoint_mem_slitPlane hρ hφ_low hφ_high
  have hderiv :
      HasDerivAt (conformalWedgeMap ν)
        ((ν : ℂ) * z ^ ((ν : ℂ) - 1) * 1 + z ^ (ν : ℂ) * Complex.log z * 0) z :=
    (hasDerivAt_id z).cpow (hasDerivAt_const z (ν : ℂ)) hslit
  have hderiv_eq : deriv (conformalWedgeMap ν) z = (ν : ℂ) * conformalWedgeMap (ν - 1) z := by
    rw [hderiv.deriv, conformalWedgeMap_def]
    push_cast
    ring
  rw [hderiv_eq, conformalWedgeMap_polar (ν - 1) hρ hφ_low (le_of_lt hφ_high),
    polarPoint_def, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hν,
    abs_of_pos (Real.rpow_pos_of_pos hρ (ν - 1)), Complex.norm_exp]
  simp

/-- Image of the upper wedge boundary ray `φ = α / 2` under `w = z^ν` (`ν = π / α`):
`w = i ρ^ν` (line 479). -/
theorem conformalWedgeMap_upper_ray {α ρ : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 2 * Real.pi)
    (hρ : 0 < ρ) :
    conformalWedgeMap (wedgeExponent α) (polarPoint ρ (α / 2)) =
      ((ρ ^ wedgeExponent α : ℝ) : ℂ) * Complex.I := by
  have hφ_low : -Real.pi < α / 2 := by linarith
  have hφ_high : α / 2 ≤ Real.pi := by linarith
  rw [conformalWedgeMap_polar (wedgeExponent α) hρ hφ_low hφ_high,
    polarPoint_def, wedgeExponent_def]
  have hα_ne : α ≠ 0 := ne_of_gt hα_pos
  have harg : Real.pi / α * (α / 2) = Real.pi / 2 := by field_simp
  rw [harg, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]

/-- Image of the lower wedge boundary ray `φ = -α / 2` under `w = z^ν` (`ν = π / α`):
`w = -i ρ^ν` for `0 < α < 2π` (line 479). -/
theorem conformalWedgeMap_lower_ray {α ρ : ℝ} (hα_pos : 0 < α) (hα_lt : α < 2 * Real.pi)
    (hρ : 0 < ρ) :
    conformalWedgeMap (wedgeExponent α) (polarPoint ρ (-α / 2)) =
      -((ρ ^ wedgeExponent α : ℝ) : ℂ) * Complex.I := by
  have hφ_low : -Real.pi < -α / 2 := by linarith
  have hφ_high : -α / 2 ≤ Real.pi := by linarith
  rw [conformalWedgeMap_polar (wedgeExponent α) hρ hφ_low hφ_high,
    polarPoint_def, wedgeExponent_def]
  have hα_ne : α ≠ 0 := ne_of_gt hα_pos
  have harg : Real.pi / α * (-α / 2) = -(Real.pi / 2) := by field_simp
  rw [harg, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat, neg_mul,
    Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  ring

/-- Boundary Jacobian identity `ν ρ^{ν - 1} = ν |y|^{1 - 1/ν}` when `|y| = ρ^ν` (`ν ≠ 0`, `ρ > 0`,
line 479). -/
theorem boundary_deriv_modulus_eq {ν ρ y : ℝ} (hν : ν ≠ 0) (hρ : 0 < ρ) (hy : |y| = ρ ^ ν) :
    ν * ρ ^ (ν - 1) = ν * |y| ^ (1 - 1 / ν) := by
  rw [hy, ← Real.rpow_mul (le_of_lt hρ)]
  congr 2
  field_simp

/-! ### 2. Inverse Conformal Bijection, Harmonicity, and Transformed Robin Condition -/

/-- Inverse conformal mapping `z = w^{1/ν}` from the open right half-plane `{w : ℂ | 0 < w.re}`
onto the wedge `Ω_α` (line 477). -/
noncomputable def inverseWedgeMap (ν : ℝ) (w : ℂ) : ℂ :=
  w ^ ((1 / ν : ℝ) : ℂ)

lemma inverseWedgeMap_def (ν : ℝ) (w : ℂ) :
    inverseWedgeMap ν w = w ^ ((1 / ν : ℝ) : ℂ) := by
  unfold inverseWedgeMap
  rfl

/-- Polar coordinates `(ρ, φ) = (|w|^{1/ν}, arg(w) / ν)` of `z = w^{1/ν}` for `w = x + i y`. -/
noncomputable def halfPlaneToPolar (ν x y : ℝ) : ℝ × ℝ :=
  let w : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  (‖w‖ ^ (1 / ν), Complex.arg w / ν)

lemma halfPlaneToPolar_def (ν x y : ℝ) :
    halfPlaneToPolar ν x y =
      (‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ (1 / ν),
        Complex.arg ((x : ℂ) + (y : ℂ) * Complex.I) / ν) := by
  unfold halfPlaneToPolar
  rfl

/-- Polar factorization of `inverseWedgeMap ν ((x : ℂ) + y * I)` for `(x, y) ≠ (0, 0)`. -/
theorem inverseWedgeMap_eq_polarPoint (ν x y : ℝ) (hxy : 0 < x ∨ y ≠ 0) :
    inverseWedgeMap ν ((x : ℂ) + (y : ℂ) * Complex.I) =
      polarPoint (halfPlaneToPolar ν x y).1 (halfPlaneToPolar ν x y).2 := by
  set w : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hw_ne : w ≠ 0 := by
    intro h0
    have hre : w.re = x := by simp [w]
    have him : w.im = y := by simp [w]
    rcases hxy with hx | hy
    · have h0' := congrArg Complex.re h0
      rw [hre, Complex.zero_re] at h0'
      linarith
    · have h0' := congrArg Complex.im h0
      rw [him, Complex.zero_im] at h0'
      exact hy h0'
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hw_polar : w = polarPoint ‖w‖ (Complex.arg w) := by
    rw [polarPoint_def]
    exact (Complex.norm_mul_exp_arg_mul_I w).symm
  rw [inverseWedgeMap_def, ← conformalWedgeMap_def, hw_polar,
    conformalWedgeMap_polar (1 / ν) hnorm_pos (Complex.neg_pi_lt_arg w) (Complex.arg_le_pi w),
    halfPlaneToPolar_def, one_div_mul_eq_div]

/-- `inverseWedgeMap (wedgeExponent α)` maps `{w : ℂ | 0 < w.re}` into `planarWedge α`
(`α > 0`). -/
theorem inverseWedgeMap_mapsTo_planarWedge {α : ℝ} (hα_pos : 0 < α) :
    Set.MapsTo (inverseWedgeMap (wedgeExponent α)) {w : ℂ | 0 < w.re} (planarWedge α) := by
  intro w hw
  have hw_pos : 0 < w.re := hw
  have hw_ne : w ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hw_pos
    linarith
  have hν_pos : 0 < wedgeExponent α := div_pos Real.pi_pos hα_pos
  have hν_ne : wedgeExponent α ≠ 0 := ne_of_gt hν_pos
  have hα_ne : α ≠ 0 := ne_of_gt hα_pos
  have harg_abs : |Complex.arg w| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_pos)
  rcases abs_lt.mp harg_abs with ⟨harg_low, harg_high⟩
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hw_decomp : (w.re : ℂ) + (w.im : ℂ) * Complex.I = w := Complex.re_add_im w
  rw [← hw_decomp, inverseWedgeMap_eq_polarPoint (wedgeExponent α) w.re w.im (Or.inl hw_pos)]
  refine polarPoint_mem_planarWedge ⟨?_, ?_, ?_⟩
  · rw [halfPlaneToPolar_def, hw_decomp]
    exact Real.rpow_pos_of_pos hnorm_pos _
  · rw [halfPlaneToPolar_def, hw_decomp, wedgeExponent_def]
    have hdiv : -(Real.pi / 2) / (Real.pi / α) < Complex.arg w / (Real.pi / α) :=
      div_lt_div_of_pos_right harg_low hν_pos
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have heq : -(Real.pi / 2) / (Real.pi / α) = -α / 2 := by field_simp
    linarith
  · rw [halfPlaneToPolar_def, hw_decomp, wedgeExponent_def]
    have hdiv : Complex.arg w / (Real.pi / α) < (Real.pi / 2) / (Real.pi / α) :=
      div_lt_div_of_pos_right harg_high hν_pos
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have heq : (Real.pi / 2) / (Real.pi / α) = α / 2 := by field_simp
    linarith

/-- Left inverse identity `inverseWedgeMap ν (conformalWedgeMap ν z) = z` on `planarWedge α`
(`0 < α ≤ 2π`). -/
theorem inverseWedgeMap_conformalWedgeMap {α : ℝ} (hα_pos : 0 < α)
    (hα_le : α ≤ 2 * Real.pi) {z : ℂ} (hz : z ∈ planarWedge α) :
    inverseWedgeMap (wedgeExponent α) (conformalWedgeMap (wedgeExponent α) z) = z := by
  rcases hz with ⟨ρ, φ, ⟨hρ, hφ_low, hφ_high⟩, rfl⟩
  have hν_pos : 0 < wedgeExponent α := div_pos Real.pi_pos hα_pos
  have hν_ne : wedgeExponent α ≠ 0 := ne_of_gt hν_pos
  have hα_ne : α ≠ 0 := ne_of_gt hα_pos
  have hφ_pi_low : -Real.pi < φ := by linarith
  have hφ_pi_high : φ ≤ Real.pi := by linarith
  have hνφ_low : -Real.pi < wedgeExponent α * φ := by
    rw [wedgeExponent_def]
    have h1 : Real.pi / α * (-α / 2) < Real.pi / α * φ :=
      mul_lt_mul_of_pos_left hφ_low hν_pos
    have h2 : Real.pi / α * (-α / 2) = -Real.pi / 2 := by field_simp
    linarith [Real.pi_pos]
  have hνφ_high : wedgeExponent α * φ ≤ Real.pi := by
    rw [wedgeExponent_def]
    have h1 : Real.pi / α * φ < Real.pi / α * (α / 2) :=
      mul_lt_mul_of_pos_left hφ_high hν_pos
    have h2 : Real.pi / α * (α / 2) = Real.pi / 2 := by field_simp
    linarith [Real.pi_pos]
  rw [conformalWedgeMap_polar (wedgeExponent α) hρ hφ_pi_low hφ_pi_high, inverseWedgeMap_def,
    ← conformalWedgeMap_def,
    conformalWedgeMap_polar (1 / wedgeExponent α) (Real.rpow_pos_of_pos hρ _) hνφ_low hνφ_high,
    ← Real.rpow_mul (le_of_lt hρ)]
  have h1 : wedgeExponent α * (1 / wedgeExponent α) = 1 := mul_one_div_cancel hν_ne
  have h2 : 1 / wedgeExponent α * (wedgeExponent α * φ) = φ := by field_simp
  rw [h1, Real.rpow_one, h2]

/-- Right inverse identity `conformalWedgeMap ν (inverseWedgeMap ν w) = w` on `{w : ℂ | 0 < w.re}`
(`0 < α ≤ 2π`). -/
theorem conformalWedgeMap_inverseWedgeMap {α : ℝ} (hα_pos : 0 < α)
    (hα_le : α ≤ 2 * Real.pi) {w : ℂ} (hw : 0 < w.re) :
    conformalWedgeMap (wedgeExponent α) (inverseWedgeMap (wedgeExponent α) w) = w := by
  have hw_ne : w ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hw
    linarith
  have hν_pos : 0 < wedgeExponent α := div_pos Real.pi_pos hα_pos
  have hν_ne : wedgeExponent α ≠ 0 := ne_of_gt hν_pos
  have hα_ne : α ≠ 0 := ne_of_gt hα_pos
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hw_polar : w = polarPoint ‖w‖ (Complex.arg w) := by
    rw [polarPoint_def]
    exact (Complex.norm_mul_exp_arg_mul_I w).symm
  have harg_abs : |Complex.arg w| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
  rcases abs_lt.mp harg_abs with ⟨harg_low, harg_high⟩
  have hφ_low : -Real.pi < 1 / wedgeExponent α * Complex.arg w := by
    rw [wedgeExponent_def, one_div_div]
    have h1 : α / Real.pi * -(Real.pi / 2) < α / Real.pi * Complex.arg w :=
      mul_lt_mul_of_pos_left harg_low (div_pos hα_pos Real.pi_pos)
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have h2 : α / Real.pi * -(Real.pi / 2) = -α / 2 := by field_simp
    linarith
  have hφ_high : 1 / wedgeExponent α * Complex.arg w ≤ Real.pi := by
    rw [wedgeExponent_def, one_div_div]
    have h1 : α / Real.pi * Complex.arg w < α / Real.pi * (Real.pi / 2) :=
      mul_lt_mul_of_pos_left harg_high (div_pos hα_pos Real.pi_pos)
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have h2 : α / Real.pi * (Real.pi / 2) = α / 2 := by field_simp
    linarith
  rw [inverseWedgeMap_def, ← conformalWedgeMap_def, hw_polar,
    conformalWedgeMap_polar (1 / wedgeExponent α) hnorm_pos
      (Complex.neg_pi_lt_arg w) (Complex.arg_le_pi w),
    conformalWedgeMap_polar (wedgeExponent α) (Real.rpow_pos_of_pos hnorm_pos _) hφ_low hφ_high,
    ← Real.rpow_mul (le_of_lt hnorm_pos)]
  have h1 : 1 / wedgeExponent α * wedgeExponent α = 1 := one_div_mul_cancel hν_ne
  have h2 : wedgeExponent α * (1 / wedgeExponent α * Complex.arg w) = Complex.arg w := by
    field_simp
  rw [h1, Real.rpow_one, h2]

/-- `conformalWedgeMap (wedgeExponent α)` is a bijection from `planarWedge α` onto the open right
half-plane `{w : ℂ | 0 < w.re}` for `0 < α ≤ 2π` (Section 2.6, Eq. (18), lines 474–477). -/
theorem conformalWedgeMap_bijOn_rightHalfPlane {α : ℝ} (hα_pos : 0 < α)
    (hα_le : α ≤ 2 * Real.pi) :
    Set.BijOn (conformalWedgeMap (wedgeExponent α)) (planarWedge α) {w : ℂ | 0 < w.re} := by
  refine ⟨conformalWedgeMap_mapsTo_rightHalfPlane hα_pos hα_le, ?_, ?_⟩
  · intro z₁ hz₁ z₂ hz₂ heq
    have h1 := congrArg (inverseWedgeMap (wedgeExponent α)) heq
    rwa [inverseWedgeMap_conformalWedgeMap hα_pos hα_le hz₁,
      inverseWedgeMap_conformalWedgeMap hα_pos hα_le hz₂] at h1
  · intro w hw
    exact ⟨inverseWedgeMap (wedgeExponent α) w, inverseWedgeMap_mapsTo_planarWedge hα_pos hw,
      conformalWedgeMap_inverseWedgeMap hα_pos hα_le hw⟩

private theorem harmonicAt_comp_analyticAt {U : ℂ → ℝ} {g : ℂ → ℂ} {w₀ : ℂ}
    (hU : HarmonicAt U (g w₀)) (hg : AnalyticAt ℂ g w₀) :
    HarmonicAt (fun w ↦ U (g w)) w₀ := by
  refine ⟨hU.1.comp w₀ (hg.contDiffAt.restrict_scalars ℝ), ?_⟩
  have hU_ev : ∀ᶠ w in 𝓝 w₀, HarmonicAt U (g w) :=
    hg.continuousAt.eventually ((isOpen_setOfPred_harmonicAt U).mem_nhds hU)
  have hg_ev : ∀ᶠ w in 𝓝 w₀, AnalyticAt ℂ g w := hg.eventually_analyticAt
  filter_upwards [hU_ev, hg_ev] with w hUw hgw
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  dsimp only [Pi.zero_apply]
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  have hU_c2 : ContDiffAt ℝ 2 U (g w) := hUw.1
  have hg_c2 : ContDiffAt ℝ 2 g w := hgw.contDiffAt.restrict_scalars ℝ
  have hU_fd1 : DifferentiableAt ℝ (fderiv ℝ U) (g w) :=
    (hU_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hg_fd1 : DifferentiableAt ℝ (fderiv ℝ g) w :=
    (hg_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcomp_nhds : fderiv ℝ (U ∘ g) =ᶠ[𝓝 w] fun z ↦ (fderiv ℝ U (g z)).comp (fderiv ℝ g z) := by
    filter_upwards [hg_c2.continuousAt.eventually (hU_c2.eventually (by simp)),
      hg_c2.eventually (by simp)] with z hUz hgz
    exact fderiv_comp z (hUz.differentiableAt two_ne_zero) (hgz.differentiableAt two_ne_zero)
  have hdiag (v : ℂ) :
      fderiv ℝ (fderiv ℝ (U ∘ g)) w v v =
        fderiv ℝ (fderiv ℝ U) (g w) (fderiv ℝ g w v) (fderiv ℝ g w v) +
          fderiv ℝ U (g w) (fderiv ℝ (fderiv ℝ g) w v v) := by
    have h1 := hU_fd1.hasFDerivAt.comp w (hg_c2.differentiableAt two_ne_zero).hasFDerivAt
    have h2 := hg_fd1.hasFDerivAt.clm_apply (hasFDerivAt_const v w)
    have h3 := h1.clm_apply h2
    have heq : (fun z ↦ fderiv ℝ (U ∘ g) z v) =ᶠ[𝓝 w]
        fun z ↦ fderiv ℝ U (g z) (fderiv ℝ g z v) := by
      filter_upwards [hcomp_nhds] with z hz
      simp [hz]
    have h4 := h3.congr_of_eventuallyEq heq
    have hfg_c2 : ContDiffAt ℝ 2 (U ∘ g) w := hU_c2.comp w hg_c2
    have hfg_fd1 : DifferentiableAt ℝ (fderiv ℝ (U ∘ g)) w :=
      (hfg_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have h4' := (hfg_fd1.hasFDerivAt.clm_apply (hasFDerivAt_const v w)).fderiv
    have h5 := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v) (h4'.symm.trans h4.fderiv)
    simpa [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply, add_comm] using h5
  change fderiv ℝ (fderiv ℝ (U ∘ g)) w 1 1 +
    fderiv ℝ (fderiv ℝ (U ∘ g)) w Complex.I Complex.I = 0
  rw [hdiag 1, hdiag Complex.I]
  have hlap_g : fderiv ℝ (fderiv ℝ g) w 1 1 +
      fderiv ℝ (fderiv ℝ g) w Complex.I Complex.I = 0 := by
    have hg_harm := hgw.harmonicAt.2.eq_of_nhds
    rw [laplacian_eq_iteratedFDeriv_complexPlane] at hg_harm
    dsimp only [Pi.zero_apply] at hg_harm
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply] at hg_harm
    exact hg_harm
  have hlap_U : fderiv ℝ (fderiv ℝ U) (g w) 1 1 +
      fderiv ℝ (fderiv ℝ U) (g w) Complex.I Complex.I = 0 := by
    have hU_harm := hUw.2.eq_of_nhds
    rw [laplacian_eq_iteratedFDeriv_complexPlane] at hU_harm
    dsimp only [Pi.zero_apply] at hU_harm
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply] at hU_harm
    exact hU_harm
  have hlin_g (u : ℂ) : fderiv ℝ g w u = deriv g w * u := by
    have hd := (hgw.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv
    rw [hd]
    simp [mul_comm]
  set a : ℝ := (deriv g w).re
  set b : ℝ := (deriv g w).im
  have hderiv_decomp : deriv g w = (a : ℂ) + (b : ℂ) * Complex.I :=
    (Complex.re_add_im (deriv g w)).symm
  have hg1 : fderiv ℝ g w 1 = a • (1 : ℂ) + b • Complex.I := by
    rw [hlin_g 1, mul_one, hderiv_decomp, Complex.real_smul, Complex.real_smul, mul_one]
  have hgI : fderiv ℝ g w Complex.I = (-b) • (1 : ℂ) + a • Complex.I := by
    rw [hlin_g Complex.I, hderiv_decomp]
    simp only [Complex.real_smul, Complex.ofReal_neg, mul_one]
    calc
      ((a : ℂ) + (b : ℂ) * Complex.I) * Complex.I
        = (a : ℂ) * Complex.I + (b : ℂ) * (Complex.I * Complex.I) := by ring
      _ = -(b : ℂ) + (a : ℂ) * Complex.I := by
            rw [Complex.I_mul_I]
            ring
  set B := fderiv ℝ (fderiv ℝ U) (g w)
  have hquad : B (fderiv ℝ g w 1) (fderiv ℝ g w 1) +
      B (fderiv ℝ g w Complex.I) (fderiv ℝ g w Complex.I) = 0 := by
    rw [hg1, hgI]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    have h1 :
        (a * (a * B 1 1 + b * B Complex.I 1) +
          b * (a * B 1 Complex.I + b * B Complex.I Complex.I)) +
          (-b * (-b * B 1 1 + a * B Complex.I 1) +
            a * (-b * B 1 Complex.I + a * B Complex.I Complex.I)) =
          (a ^ 2 + b ^ 2) * (B 1 1 + B Complex.I Complex.I) := by ring
    rw [h1, hlap_U, mul_zero]
  have hlin_term :
      fderiv ℝ U (g w) (fderiv ℝ (fderiv ℝ g) w 1 1) +
        fderiv ℝ U (g w) (fderiv ℝ (fderiv ℝ g) w Complex.I Complex.I) = 0 := by
    rw [← map_add, hlap_g, map_zero]
  linarith

/-- Conformal invariance of harmonicity: if `U : ℂ → ℝ` is harmonic at `z = w^{1/ν}` for
`Re(w) > 0`, then `w ↦ U(w^{1/ν})` is harmonic at `w` (lines 477–478). -/
theorem harmonicAt_comp_inverseWedgeMap {U : ℂ → ℝ} {ν : ℝ} {w : ℂ} (hw : 0 < w.re)
    (hU : HarmonicAt U (inverseWedgeMap ν w)) :
    HarmonicAt (fun w' ↦ U (inverseWedgeMap ν w')) w := by
  have hslit : w ∈ Complex.slitPlane := by
    rw [Complex.slitPlane_eq_union]
    exact Or.inl hw
  exact harmonicAt_comp_analyticAt hU (analyticAt_id.cpow analyticAt_const hslit)

/-- Transformed boundary Robin residual on `x = 0`:
`∂_n H + (1 / ν) |y|^{1/ν - 1} H` where `∂_n H = -∂_x H` (Eq. (19)). -/
noncomputable def halfPlaneRobinResidual (ν : ℝ) (H : ℝ → ℝ → ℝ) (y : ℝ) : ℝ :=
  -deriv (fun x ↦ H x y) 0 + (1 / ν) * |y| ^ (1 / ν - 1) * H 0 y

lemma halfPlaneRobinResidual_def (ν : ℝ) (H : ℝ → ℝ → ℝ) (y : ℝ) :
    halfPlaneRobinResidual ν H y =
      -deriv (fun x ↦ H x y) 0 + (1 / ν) * |y| ^ (1 / ν - 1) * H 0 y := by
  unfold halfPlaneRobinResidual
  rfl

private lemma halfPlaneToPolar_fst_at_zero (ν y : ℝ) :
    (halfPlaneToPolar ν 0 y).1 = |y| ^ (1 / ν) := by
  rw [halfPlaneToPolar_def]
  simp

private lemma halfPlaneToPolar_snd_at_zero_pos {ν y : ℝ} (hy : 0 < y) :
    (halfPlaneToPolar ν 0 y).2 = (Real.pi / ν) / 2 := by
  rw [halfPlaneToPolar_def]
  have harg : Complex.arg (((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I) = Real.pi / 2 :=
    Complex.arg_eq_pi_div_two_iff.mpr ⟨by simp, by simpa using hy⟩
  rw [harg]
  ring

private lemma halfPlaneToPolar_snd_at_zero_neg {ν y : ℝ} (hy : y < 0) :
    (halfPlaneToPolar ν 0 y).2 = -(Real.pi / ν) / 2 := by
  rw [halfPlaneToPolar_def]
  have harg : Complex.arg (((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I) = -(Real.pi / 2) :=
    Complex.arg_eq_neg_pi_div_two_iff.mpr ⟨by simp, by simpa using hy⟩
  rw [harg]
  ring

private lemma hasDerivAt_halfPlaneToPolar_fst {ν y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun x ↦ (halfPlaneToPolar ν x y).1) 0 0 := by
  have hnorm_sq : ∀ x : ℝ, ‖(x : ℂ) + (y : ℂ) * Complex.I‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
    intro x
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp
  have hfn :
      (fun x : ℝ ↦ (halfPlaneToPolar ν x y).1) =
        fun x : ℝ ↦ (Real.sqrt (x ^ 2 + y ^ 2)) ^ (1 / ν) := by
    ext x
    rw [halfPlaneToPolar_def, hnorm_sq]
  rw [hfn]
  have hinner : HasDerivAt (fun x : ℝ ↦ x ^ 2 + y ^ 2) (2 * (0 : ℝ)) 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).add_const (y ^ 2)
  have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (x ^ 2 + y ^ 2))
      (2 * (0 : ℝ) / (2 * Real.sqrt ((0 : ℝ) ^ 2 + y ^ 2))) 0 :=
    HasDerivAt.sqrt hinner (by positivity)
  have hsqrt_pos : Real.sqrt ((0 : ℝ) ^ 2 + y ^ 2) ≠ 0 := by positivity
  refine (HasDerivAt.rpow_const (p := 1 / ν) hsqrt (Or.inl hsqrt_pos)).congr_deriv ?_
  simp

private lemma hasDerivAt_halfPlaneToPolar_snd {ν y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun x ↦ (halfPlaneToPolar ν x y).2) (-1 / (ν * y)) 0 := by
  have hslit : ((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I ∈ Complex.slitPlane := by
    rw [Complex.slitPlane_eq_union]
    exact Or.inr (by simp [hy])
  have hline : HasDerivAt (fun x : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I) 1 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).add_const ((y : ℂ) * Complex.I)
  have hlog := HasDerivAt.clog_real hline hslit
  have harg : HasDerivAt (fun x : ℝ ↦ Complex.arg ((x : ℂ) + (y : ℂ) * Complex.I))
      ((1 / (((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I)).im) 0 := by
    have hcomp := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hlog
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [Complex.log_im]
  have hdiv : HasDerivAt (fun x : ℝ ↦ (halfPlaneToPolar ν x y).2)
      ((1 / (((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I)).im / ν) 0 := by
    refine (harg.div_const ν).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [halfPlaneToPolar_def]
  refine hdiv.congr_deriv ?_
  have him : (1 / (((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I)).im = -1 / y := by
    rw [Complex.ofReal_zero, zero_add, one_div, mul_inv, Complex.inv_I, ← Complex.ofReal_inv]
    simp [neg_div, one_div]
  rw [him]
  ring

private lemma deriv_halfPlane_comp {u : ℝ → ℝ → ℝ} {H : ℝ → ℝ → ℝ} {ν y : ℝ}
    (hy : y ≠ 0)
    (hH : ∀ x : ℝ, H x y = u (halfPlaneToPolar ν x y).1 (halfPlaneToPolar ν x y).2)
    (hu : DifferentiableAt ℝ (Function.uncurry u) (halfPlaneToPolar ν 0 y)) :
    deriv (fun x ↦ H x y) 0 =
      (-1 / (ν * y)) *
        deriv (fun ψ ↦ u (halfPlaneToPolar ν 0 y).1 ψ) (halfPlaneToPolar ν 0 y).2 := by
  set p₀ := halfPlaneToPolar ν 0 y
  have hp : HasDerivAt (fun x ↦ halfPlaneToPolar ν x y) ((0 : ℝ), -1 / (ν * y)) 0 :=
    (hasDerivAt_halfPlaneToPolar_fst hy).prodMk (hasDerivAt_halfPlaneToPolar_snd hy)
  have hcomp := hu.hasFDerivAt.comp_hasDerivAt 0 hp
  have hH_fn : (fun x ↦ H x y) = Function.uncurry u ∘ fun x ↦ halfPlaneToPolar ν x y :=
    funext hH
  have hline : HasDerivAt (fun ψ : ℝ ↦ (p₀.1, ψ)) ((0 : ℝ), (1 : ℝ)) p₀.2 :=
    (hasDerivAt_const p₀.2 p₀.1).prodMk (hasDerivAt_id p₀.2)
  have hang := hu.hasFDerivAt.comp_hasDerivAt p₀.2 hline
  have hvec : ((0 : ℝ), -1 / (ν * y)) = (-1 / (ν * y)) • ((0 : ℝ), (1 : ℝ)) := by
    ext
    · simp
    · simp
  rw [hH_fn, hcomp.deriv, hvec, map_smul, smul_eq_mul, ← hang.deriv]
  rfl

private lemma rpow_chain_factor {ν ρ : ℝ} (hν : 0 < ν) (hρ : 0 < ρ) :
    (1 / ν) * (ρ ^ ν) ^ (1 / ν - 1) = 1 / (ν * ρ ^ (ν - 1)) := by
  have hν_ne : ν ≠ 0 := ne_of_gt hν
  have hrpow_ne : ρ ^ (ν - 1) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hρ _)
  rw [← Real.rpow_mul (le_of_lt hρ)]
  have hexp : ν * (1 / ν - 1) = -(ν - 1) := by
    field_simp
    ring
  rw [hexp, Real.rpow_neg (le_of_lt hρ)]
  field_simp

private lemma inv_nu_rpow_eq {ν ρ : ℝ} (hν : 0 < ν) (hρ : 0 < ρ) :
    1 / (ν * ρ ^ ν) = (1 / (ν * ρ ^ (ν - 1))) * (1 / ρ) := by
  have hν_ne : ν ≠ 0 := ne_of_gt hν
  have hρ_ne : ρ ≠ 0 := ne_of_gt hρ
  have hrpow_ne : ρ ^ (ν - 1) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hρ _)
  have hpow2 : ρ ^ ν = ρ * ρ ^ (ν - 1) := by
    have : ν = 1 + (ν - 1) := by ring
    conv_lhs => rw [this, Real.rpow_add hρ, Real.rpow_one]
  rw [hpow2]
  field_simp

/-- Exact scaling relation between `halfPlaneRobinResidual ν H (ρ^ν)` on `x = 0, y > 0` and
`innerRobinUpper u (π / ν) ρ` on `φ = α / 2` (Eq. (19)). -/
theorem halfPlaneRobinResidual_upper_eq {u : ℝ → ℝ → ℝ} {H : ℝ → ℝ → ℝ} {ν ρ : ℝ}
    (hν : 0 < ν) (hρ : 0 < ρ)
    (hH : ∀ x : ℝ,
      H x (ρ ^ ν) = u (halfPlaneToPolar ν x (ρ ^ ν)).1 (halfPlaneToPolar ν x (ρ ^ ν)).2)
    (hu : DifferentiableAt ℝ (Function.uncurry u) (ρ, (Real.pi / ν) / 2)) :
    halfPlaneRobinResidual ν H (ρ ^ ν) =
      (1 / (ν * ρ ^ (ν - 1))) * innerRobinUpper u (Real.pi / ν) ρ := by
  have hy_pos : 0 < ρ ^ ν := Real.rpow_pos_of_pos hρ ν
  have hν_ne : ν ≠ 0 := ne_of_gt hν
  have hp₀ : halfPlaneToPolar ν 0 (ρ ^ ν) = (ρ, (Real.pi / ν) / 2) := by
    ext
    · rw [halfPlaneToPolar_fst_at_zero, abs_of_pos hy_pos, ← Real.rpow_mul (le_of_lt hρ)]
      simp [hν_ne]
    · exact halfPlaneToPolar_snd_at_zero_pos hy_pos
  have hu' : DifferentiableAt ℝ (Function.uncurry u) (halfPlaneToPolar ν 0 (ρ ^ ν)) := by rwa [hp₀]
  have hd := deriv_halfPlane_comp (ne_of_gt hy_pos) hH hu'
  rw [hp₀] at hd
  rw [halfPlaneRobinResidual_def, hd, hH 0, hp₀, innerRobinUpper_def, abs_of_pos hy_pos,
    rpow_chain_factor hν hρ]
  have hneg : -(-1 / (ν * ρ ^ ν) * deriv (fun ψ ↦ u ρ ψ) ((Real.pi / ν) / 2)) =
      (1 / (ν * ρ ^ ν)) * deriv (fun ψ ↦ u ρ ψ) ((Real.pi / ν) / 2) := by ring
  rw [hneg, inv_nu_rpow_eq hν hρ]
  ring

/-- Equivalence between the transformed Robin condition on `x = 0, y = ρ^ν > 0` and the upper-ray
inner Robin condition `innerRobinUpper u (π / ν) ρ = 0` (Eq. (19)). -/
theorem halfPlaneRobinResidual_upper_iff {u : ℝ → ℝ → ℝ} {H : ℝ → ℝ → ℝ} {ν ρ : ℝ}
    (hν : 0 < ν) (hρ : 0 < ρ)
    (hH : ∀ x : ℝ,
      H x (ρ ^ ν) = u (halfPlaneToPolar ν x (ρ ^ ν)).1 (halfPlaneToPolar ν x (ρ ^ ν)).2)
    (hu : DifferentiableAt ℝ (Function.uncurry u) (ρ, (Real.pi / ν) / 2)) :
    halfPlaneRobinResidual ν H (ρ ^ ν) = 0 ↔ innerRobinUpper u (Real.pi / ν) ρ = 0 := by
  rw [halfPlaneRobinResidual_upper_eq hν hρ hH hu, mul_eq_zero]
  have hfac : 1 / (ν * ρ ^ (ν - 1)) ≠ 0 := by
    have := Real.rpow_pos_of_pos hρ (ν - 1)
    positivity
  exact or_iff_right hfac

/-- Exact scaling relation between `halfPlaneRobinResidual ν H (-ρ^ν)` on `x = 0, y < 0` and
`innerRobinLower u (π / ν) ρ` on `φ = -α / 2` (Eq. (19)). -/
theorem halfPlaneRobinResidual_lower_eq {u : ℝ → ℝ → ℝ} {H : ℝ → ℝ → ℝ} {ν ρ : ℝ}
    (hν : 0 < ν) (hρ : 0 < ρ)
    (hH : ∀ x : ℝ,
      H x (-ρ ^ ν) = u (halfPlaneToPolar ν x (-ρ ^ ν)).1 (halfPlaneToPolar ν x (-ρ ^ ν)).2)
    (hu : DifferentiableAt ℝ (Function.uncurry u) (ρ, -(Real.pi / ν) / 2)) :
    halfPlaneRobinResidual ν H (-ρ ^ ν) =
      (1 / (ν * ρ ^ (ν - 1))) * innerRobinLower u (Real.pi / ν) ρ := by
  have hy_pos : 0 < ρ ^ ν := Real.rpow_pos_of_pos hρ ν
  have hy_neg : -ρ ^ ν < 0 := neg_lt_zero.mpr hy_pos
  have hν_ne : ν ≠ 0 := ne_of_gt hν
  have hp₀ : halfPlaneToPolar ν 0 (-ρ ^ ν) = (ρ, -(Real.pi / ν) / 2) := by
    ext
    · rw [halfPlaneToPolar_fst_at_zero, abs_neg, abs_of_pos hy_pos,
        ← Real.rpow_mul (le_of_lt hρ)]
      simp [hν_ne]
    · exact halfPlaneToPolar_snd_at_zero_neg hy_neg
  have hu' : DifferentiableAt ℝ (Function.uncurry u) (halfPlaneToPolar ν 0 (-ρ ^ ν)) := by rwa [hp₀]
  have hd := deriv_halfPlane_comp (ne_of_lt hy_neg) hH hu'
  rw [hp₀] at hd
  rw [halfPlaneRobinResidual_def, hd, hH 0, hp₀, innerRobinLower_def, abs_neg, abs_of_pos hy_pos,
    rpow_chain_factor hν hρ]
  have hneg : -(-1 / (ν * -ρ ^ ν) * deriv (fun ψ ↦ u ρ ψ) (-(Real.pi / ν) / 2)) =
      -(1 / (ν * ρ ^ ν)) * deriv (fun ψ ↦ u ρ ψ) (-(Real.pi / ν) / 2) := by ring
  rw [hneg, inv_nu_rpow_eq hν hρ]
  ring

/-- Equivalence between the transformed Robin condition on `x = 0, y = -ρ^ν < 0` and the lower-ray
inner Robin condition `innerRobinLower u (π / ν) ρ = 0` (Eq. (19)). -/
theorem halfPlaneRobinResidual_lower_iff {u : ℝ → ℝ → ℝ} {H : ℝ → ℝ → ℝ} {ν ρ : ℝ}
    (hν : 0 < ν) (hρ : 0 < ρ)
    (hH : ∀ x : ℝ,
      H x (-ρ ^ ν) = u (halfPlaneToPolar ν x (-ρ ^ ν)).1 (halfPlaneToPolar ν x (-ρ ^ ν)).2)
    (hu : DifferentiableAt ℝ (Function.uncurry u) (ρ, -(Real.pi / ν) / 2)) :
    halfPlaneRobinResidual ν H (-ρ ^ ν) = 0 ↔ innerRobinLower u (Real.pi / ν) ρ = 0 := by
  rw [halfPlaneRobinResidual_lower_eq hν hρ hH hu, mul_eq_zero]
  have hfac : 1 / (ν * ρ ^ (ν - 1)) ≠ 0 := by
    have := Real.rpow_pos_of_pos hρ (ν - 1)
    positivity
  exact or_iff_right hfac

/-! ### 3. Remainder, 1D Fractional Equation, and Asymptotics (Eqs. (20)–(21), lines 484–509) -/

/-- Harmonic remainder `V(x, y) = H(x, y) - b_ν x` after subtracting the linear far-field growth
`b_ν x` (line 485). -/
noncomputable def halfPlaneRemainder (b_ν : ℝ) (H : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  H x y - b_ν * x

lemma halfPlaneRemainder_def (b_ν : ℝ) (H : ℝ → ℝ → ℝ) (x y : ℝ) :
    halfPlaneRemainder b_ν H x y = H x y - b_ν * x := by
  unfold halfPlaneRemainder
  rfl

/-- Harmonicity of the half-plane remainder `V(x, y) = H(x, y) - b_ν x` (line 486). -/
theorem harmonicAt_halfPlaneRemainder {b_ν : ℝ} {H : ℝ → ℝ → ℝ} {w₀ : ℂ}
    (hH : HarmonicAt (fun w : ℂ ↦ H w.re w.im) w₀) :
    HarmonicAt (fun w : ℂ ↦ halfPlaneRemainder b_ν H w.re w.im) w₀ := by
  have hlin_ana : AnalyticAt ℂ (fun w : ℂ ↦ (b_ν : ℂ) * w) w₀ :=
    analyticAt_const.mul analyticAt_id
  have hlin_harm : HarmonicAt (fun w : ℂ ↦ ((b_ν : ℂ) * w).re) w₀ :=
    hlin_ana.harmonicAt_re
  have hfn :
      (fun w : ℂ ↦ halfPlaneRemainder b_ν H w.re w.im) =
        (fun w : ℂ ↦ H w.re w.im) - fun w : ℂ ↦ ((b_ν : ℂ) * w).re := by
    ext w
    rw [Pi.sub_apply, halfPlaneRemainder_def]
    simp
  rw [hfn]
  exact hH.sub hlin_harm

/-- Sublinear far-field decay of `V(x, y) / x → 0` as `x → ∞` when `H(x, y) / x → b_ν`
(lines 484–486). -/
theorem tendsto_halfPlaneRemainder_sublinear {b_ν y : ℝ} {H : ℝ → ℝ → ℝ}
    (hfar : Filter.Tendsto (fun x : ℝ ↦ H x y / x) Filter.atTop (nhds b_ν)) :
    Filter.Tendsto (fun x : ℝ ↦ halfPlaneRemainder b_ν H x y / x) Filter.atTop (nhds 0) := by
  have hsub := hfar.sub_const b_ν
  rw [sub_self] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hx_ne : x ≠ 0 := ne_of_gt hx
  rw [halfPlaneRemainder_def, sub_div, mul_div_cancel_right₀ _ hx_ne]

/-- Boundary trace `g(y) = H(0, y)` on the imaginary axis `x = 0` (line 487). -/
noncomputable def halfPlaneTrace (H : ℝ → ℝ → ℝ) (y : ℝ) : ℝ :=
  H 0 y

lemma halfPlaneTrace_def (H : ℝ → ℝ → ℝ) (y : ℝ) :
    halfPlaneTrace H y = H 0 y := by
  unfold halfPlaneTrace
  rfl

/-- Half-plane Dirichlet-to-Neumann operator `|D_y| g(y) = ∂_n V(0, y) = -∂_x V(0, y)`
for a harmonic extension `V` on `{x > 0}` (line 494). -/
noncomputable def halfPlaneDtN (V : ℝ → ℝ → ℝ) (y : ℝ) : ℝ :=
  -deriv (fun x ↦ V x y) 0

lemma halfPlaneDtN_def (V : ℝ → ℝ → ℝ) (y : ℝ) :
    halfPlaneDtN V y = -deriv (fun x ↦ V x y) 0 := by
  unfold halfPlaneDtN
  rfl

/-- The remainder `V(x, y) = H(x, y) - b_ν x` has the same boundary trace `g(y)` on `x = 0`
as `H` (line 487). -/
@[simp]
theorem halfPlaneTrace_halfPlaneRemainder (b_ν : ℝ) (H : ℝ → ℝ → ℝ) :
    halfPlaneTrace (halfPlaneRemainder b_ν H) = halfPlaneTrace H := by
  ext y
  simp [halfPlaneTrace_def, halfPlaneRemainder_def]

/-- Normalization `g(0) = 1` at the origin when `H(0, 0) = 1` (Eq. (20)). -/
theorem halfPlaneTrace_zero_of_apex {H : ℝ → ℝ → ℝ} (h0 : H 0 0 = 1) :
    halfPlaneTrace H 0 = 1 :=
  h0

/-- Equivalence between the transformed Robin boundary condition on `x = 0` and the 1D nonlocal
fractional equation `(|D_y| + (1 / ν) |y|^{1/ν - 1}) g(y) = b_ν` (Eq. (20)). -/
theorem halfPlaneRobinResidual_eq_zero_iff_fractional {ν b_ν y : ℝ}
    {H V : ℝ → ℝ → ℝ} (hdecomp : ∀ x : ℝ, H x y = b_ν * x + V x y)
    (hV : DifferentiableAt ℝ (fun x ↦ V x y) 0) :
    halfPlaneRobinResidual ν H y = 0 ↔
      halfPlaneDtN V y + (1 / ν) * |y| ^ (1 / ν - 1) * halfPlaneTrace V y = b_ν := by
  have hfn : (fun x ↦ H x y) = fun x ↦ b_ν * x + V x y := funext hdecomp
  have hd : HasDerivAt (fun x ↦ b_ν * x + V x y) (b_ν * 1 + deriv (fun x ↦ V x y) 0) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_mul b_ν).add hV.hasDerivAt
  rw [halfPlaneRobinResidual_def, hfn, hd.deriv, hdecomp 0, halfPlaneDtN_def, halfPlaneTrace_def]
  simp only [mul_one]
  constructor
  · intro h
    linarith
  · intro h
    linarith

private lemma eventually_abs_pos : ∀ᶠ y : ℝ in Filter.comap abs Filter.atTop, 0 < |y| :=
  eventually_comap.mpr ((eventually_gt_atTop (0 : ℝ)).mono fun _ ha _ h_eq ↦ h_eq ▸ ha)

private lemma comap_abs_atTop_neBot : (Filter.comap (abs : ℝ → ℝ) Filter.atTop).NeBot := by
  rw [Filter.comap_neBot_iff]
  intro s hs
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp hs
  refine ⟨max a 1, ?_⟩
  rw [abs_of_pos (lt_of_lt_of_le zero_lt_one (le_max_right a 1))]
  exact ha (max a 1) (le_max_left a 1)

/-- Large-`|y|` trace asymptotic `g(y) / (ν b_ν |y|^{1 - 1/ν}) → 1` as `|y| → ∞` when
`∂_x H(0, y) → b_ν` and the boundary Robin condition holds for `y ≠ 0` (Eq. (21)). -/
theorem tendsto_halfPlaneTrace_div_rpow {ν b_ν : ℝ} {H : ℝ → ℝ → ℝ}
    (hν : 0 < ν) (hb : b_ν ≠ 0)
    (hrobin : ∀ y : ℝ, y ≠ 0 → halfPlaneRobinResidual ν H y = 0)
    (hderiv : Filter.Tendsto (fun y ↦ deriv (fun x ↦ H x y) 0)
      (Filter.comap abs Filter.atTop) (nhds b_ν)) :
    Filter.Tendsto (fun y ↦ halfPlaneTrace H y / (ν * b_ν * |y| ^ (1 - 1 / ν)))
      (Filter.comap abs Filter.atTop) (nhds 1) := by
  have hlim :
      Filter.Tendsto (fun y ↦ deriv (fun x ↦ H x y) 0 / b_ν)
        (Filter.comap abs Filter.atTop) (nhds 1) := by
    simpa [div_self hb] using hderiv.div_const b_ν
  refine hlim.congr' ?_
  filter_upwards [eventually_abs_pos] with y hy_abs
  have hy_ne : y ≠ 0 := abs_pos.mp hy_abs
  have hrob := hrobin y hy_ne
  rw [halfPlaneRobinResidual_def] at hrob
  have hν_ne : ν ≠ 0 := ne_of_gt hν
  have hrpow1 : |y| ^ (1 / ν - 1) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hy_abs _)
  have hrpow2 : |y| ^ (1 - 1 / ν) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hy_abs _)
  have hprod_rpow : |y| ^ (1 / ν - 1) * |y| ^ (1 - 1 / ν) = 1 := by
    rw [← Real.rpow_add hy_abs]
    have : (1 / ν - 1) + (1 - 1 / ν) = 0 := by ring
    rw [this, Real.rpow_zero]
  have hH0 : deriv (fun x ↦ H x y) 0 = (1 / ν) * |y| ^ (1 / ν - 1) * H 0 y := by linarith
  rw [hH0, halfPlaneTrace_def]
  calc
    (1 / ν) * |y| ^ (1 / ν - 1) * H 0 y / b_ν
      = (H 0 y / (ν * b_ν * |y| ^ (1 - 1 / ν))) * (|y| ^ (1 / ν - 1) * |y| ^ (1 - 1 / ν)) := by
          field_simp
    _ = H 0 y / (ν * b_ν * |y| ^ (1 - 1 / ν)) := by rw [hprod_rpow, mul_one]

/-- First growth regime (`0 < ν < 1`, obtuse wedge `α > π`): `|y|^{1 - 1/ν} → 0` as `|y| → ∞`
(lines 488–489). -/
theorem tendsto_abs_rpow_decay_of_lt_one {ν : ℝ} (hν_pos : 0 < ν) (hν_lt : ν < 1) :
    Filter.Tendsto (fun y : ℝ ↦ |y| ^ (1 - 1 / ν))
      (Filter.comap abs Filter.atTop) (nhds 0) := by
  have hexp_pos : 0 < 1 / ν - 1 := by
    rw [sub_pos, one_lt_div hν_pos]
    exact hν_lt
  have h0 : Filter.Tendsto (fun r : ℝ ↦ r ^ (-(1 / ν - 1))) Filter.atTop (nhds 0) :=
    tendsto_rpow_neg_atTop hexp_pos
  have h1 : Filter.Tendsto (fun r : ℝ ↦ r ^ (1 - 1 / ν)) Filter.atTop (nhds 0) := by
    refine h0.congr fun r ↦ ?_
    ring_nf
  exact h1.comp tendsto_comap

/-- Second growth regime (`ν = 1`, half-plane `α = π`): `|y|^{1 - 1/ν} = 1` remains bounded
(lines 488–489). -/
theorem tendsto_abs_rpow_const_of_eq_one :
    Filter.Tendsto (fun y : ℝ ↦ |y| ^ (1 - 1 / (1 : ℝ)))
      (Filter.comap abs Filter.atTop) (nhds 1) := by
  have hfn : (fun y : ℝ ↦ |y| ^ (1 - 1 / (1 : ℝ))) = fun _ ↦ (1 : ℝ) := by
    ext y
    simp
  rw [hfn]
  exact tendsto_const_nhds

/-- Third growth regime (`1 < ν`, acute wedge `α < π`): `|y|^{1 - 1/ν} → ∞` while growing
sublinearly `|y|^{1 - 1/ν} / |y| → 0` as `|y| → ∞` (lines 488–491). -/
theorem tendsto_abs_rpow_sublinear_of_gt_one {ν : ℝ} (hν : 1 < ν) :
    Filter.Tendsto (fun y : ℝ ↦ |y| ^ (1 - 1 / ν))
        (Filter.comap abs Filter.atTop) Filter.atTop ∧
      Filter.Tendsto (fun y : ℝ ↦ |y| ^ (1 - 1 / ν) / |y|)
        (Filter.comap abs Filter.atTop) (nhds 0) := by
  have hν_pos : 0 < ν := zero_lt_one.trans hν
  refine ⟨?_, ?_⟩
  · have hexp_pos : 0 < 1 - 1 / ν := by
      rw [sub_pos, div_lt_one hν_pos]
      exact hν
    exact (tendsto_rpow_atTop hexp_pos).comp tendsto_comap
  · have hexp_pos : 0 < 1 / ν := one_div_pos.mpr hν_pos
    have h0 : Filter.Tendsto (fun r : ℝ ↦ r ^ (-(1 / ν))) Filter.atTop (nhds 0) :=
      tendsto_rpow_neg_atTop hexp_pos
    have h1 : Filter.Tendsto (fun y : ℝ ↦ |y| ^ (-(1 / ν)))
        (Filter.comap abs Filter.atTop) (nhds 0) :=
      h0.comp tendsto_comap
    refine h1.congr' ?_
    filter_upwards [eventually_abs_pos] with y hy
    nth_rw 3 [← Real.rpow_one |y|]
    rw [← Real.rpow_sub hy]
    congr 1
    ring

/-! ### 4. Terminating Fractional-Power Expansion and Exact DtN Verification for `ν = n` -/

/-- Terminating fractional-power boundary trace `g_n(y)` on `x = 0` for integer angular index
`ν = n ≥ 1` (lines 510–512). -/
noncomputable def exactHalfPlaneTrace (n : ℕ) (y : ℝ) : ℝ :=
  ∑ m ∈ range (n + 1),
    wedgeCoeff n m * Real.cos ((m : ℝ) * Real.pi / (2 * (n : ℝ))) *
      |y| ^ ((m : ℝ) / (n : ℝ))

lemma exactHalfPlaneTrace_def (n : ℕ) (y : ℝ) :
    exactHalfPlaneTrace n y =
      ∑ m ∈ range (n + 1),
        wedgeCoeff n m * Real.cos ((m : ℝ) * Real.pi / (2 * (n : ℝ))) *
          |y| ^ ((m : ℝ) / (n : ℝ)) := by
  unfold exactHalfPlaneTrace
  rfl

/-- Exact sublinear harmonic remainder `V_n(x, y) = ∑_{m=0}^{n-1} c_m Re((x + i y)^{m / n})` on the
half-plane `{x ≥ 0}` for integer `ν = n ≥ 1` (Section 2.6, lines 485–512). -/
noncomputable def exactHalfPlaneRemainder (n : ℕ) (x y : ℝ) : ℝ :=
  ∑ m ∈ range n,
    wedgeCoeff n m * (((x : ℂ) + (y : ℂ) * Complex.I) ^ Complex.ofReal ((m : ℝ) / (n : ℝ))).re

lemma exactHalfPlaneRemainder_def (n : ℕ) (x y : ℝ) :
    exactHalfPlaneRemainder n x y =
      ∑ m ∈ range n,
        wedgeCoeff n m *
          (((x : ℂ) + (y : ℂ) * Complex.I) ^ Complex.ofReal ((m : ℝ) / (n : ℝ))).re := by
  unfold exactHalfPlaneRemainder
  rfl

/-- `exactHalfPlaneRemainder n` is harmonic at every point of the open right half-plane
`{w : ℂ | 0 < w.re}`. -/
theorem exactHalfPlaneRemainder_harmonicAt (n : ℕ) {w : ℂ} (hw : 0 < w.re) :
    HarmonicAt (fun z : ℂ ↦ exactHalfPlaneRemainder n z.re z.im) w := by
  have hslit : w ∈ Complex.slitPlane := by
    rw [Complex.slitPlane_eq_union]
    exact Or.inl hw
  let F : ℂ → ℂ := fun z ↦
    ∑ m ∈ range n, (wedgeCoeff n m : ℂ) * z ^ Complex.ofReal ((m : ℝ) / (n : ℝ))
  have hF_ana : AnalyticAt ℂ F w := by
    refine Finset.analyticAt_fun_sum (range n) fun m _ ↦ ?_
    exact analyticAt_const.mul (analyticAt_id.cpow analyticAt_const hslit)
  have hF_eq : (fun z : ℂ ↦ (F z).re) = fun z : ℂ ↦ exactHalfPlaneRemainder n z.re z.im := by
    ext z
    rw [exactHalfPlaneRemainder_def, Complex.re_add_im z]
    simp [F]
  rw [← hF_eq]
  exact hF_ana.harmonicAt_re

private lemma imag_axis_cpow_re {y : ℝ} (hy : y ≠ 0) (q : ℝ) :
    (((y : ℂ) * Complex.I) ^ Complex.ofReal q).re = |y| ^ q * Real.cos (q * (Real.pi / 2)) := by
  have hy_abs : 0 < |y| := abs_pos.mpr hy
  rcases lt_or_gt_of_ne hy with hy_neg | hy_pos
  · have hexp_neg : Complex.exp (Complex.ofReal (-(Real.pi / 2)) * Complex.I) = -Complex.I := by
      rw [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat, neg_mul,
        Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    have hpolar : (y : ℂ) * Complex.I = polarPoint |y| (-(Real.pi / 2)) := by
      rw [polarPoint_def, abs_of_neg hy_neg, Complex.ofReal_neg, hexp_neg]
      ring
    have hlow : -Real.pi < -(Real.pi / 2) := by linarith [Real.pi_pos]
    have hhigh : -(Real.pi / 2) ≤ Real.pi := by linarith [Real.pi_pos]
    rw [hpolar, ← conformalWedgeMap_def, conformalWedgeMap_polar q hy_abs hlow hhigh,
      polarPoint_re, mul_neg, Real.cos_neg]
  · have hexp_pos : Complex.exp (Complex.ofReal (Real.pi / 2) * Complex.I) = Complex.I := by
      rw [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
    have hpolar : (y : ℂ) * Complex.I = polarPoint |y| (Real.pi / 2) := by
      rw [polarPoint_def, abs_of_pos hy_pos, hexp_pos]
    have hlow : -Real.pi < Real.pi / 2 := by linarith [Real.pi_pos]
    have hhigh : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
    rw [hpolar, ← conformalWedgeMap_def, conformalWedgeMap_polar q hy_abs hlow hhigh,
      polarPoint_re]

/-- Evaluation of `exactHalfPlaneTrace n y` coincides with `exactInnerPoly n` along the upper ray
`(ρ, φ) = (|y|^{1/n}, π / (2n))`. -/
theorem exactHalfPlaneTrace_eq_exactInnerPoly_upper {n : ℕ} (hn : 1 ≤ n) (y : ℝ) :
    exactHalfPlaneTrace n y =
      exactInnerPoly n (|y| ^ ((1 : ℝ) / (n : ℝ))) (Real.pi / (2 * (n : ℝ))) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [exactHalfPlaneTrace_def, exactInnerPoly_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hpow :
      (|y| ^ ((1 : ℝ) / (n : ℝ))) ^ m = |y| ^ ((m : ℝ) / (n : ℝ)) := by
    rw [← Real.rpow_natCast (|y| ^ ((1 : ℝ) / (n : ℝ))) m, ← Real.rpow_mul (abs_nonneg y)]
    congr 1
    field_simp
  have harg : (m : ℝ) * (Real.pi / (2 * (n : ℝ))) = (m : ℝ) * Real.pi / (2 * (n : ℝ)) := by
    ring
  rw [hpow, harg]
  ring

/-- Evaluation of `exactHalfPlaneTrace n y` coincides with `exactInnerPoly n` along the lower ray
`(ρ, φ) = (|y|^{1/n}, -π / (2n))`. -/
theorem exactHalfPlaneTrace_eq_exactInnerPoly_lower {n : ℕ} (hn : 1 ≤ n) (y : ℝ) :
    exactHalfPlaneTrace n y =
      exactInnerPoly n (|y| ^ ((1 : ℝ) / (n : ℝ))) (-Real.pi / (2 * (n : ℝ))) := by
  have hneg : -Real.pi / (2 * (n : ℝ)) = -(Real.pi / (2 * (n : ℝ))) := by ring
  rw [hneg, exactInnerPoly_symm, exactHalfPlaneTrace_eq_exactInnerPoly_upper hn]

/-- The `m = n` term in `exactHalfPlaneTrace n y` vanishes (`cos(π / 2) = 0`), leaving a
terminating sum over `0 ≤ m ≤ n - 1` (lines 510–512). -/
theorem exactHalfPlaneTrace_eq_sum_range {n : ℕ} (hn : 1 ≤ n) (y : ℝ) :
    exactHalfPlaneTrace n y =
      ∑ m ∈ range n,
        wedgeCoeff n m * Real.cos ((m : ℝ) * Real.pi / (2 * (n : ℝ))) *
          |y| ^ ((m : ℝ) / (n : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [exactHalfPlaneTrace_def, Finset.sum_range_succ]
  have harg : (n : ℝ) * Real.pi / (2 * (n : ℝ)) = Real.pi / 2 := by field_simp
  rw [harg, Real.cos_pi_div_two]
  ring

/-- Normalization `g_n(0) = 1` for every `n ≥ 1`. -/
theorem exactHalfPlaneTrace_zero {n : ℕ} (hn : 1 ≤ n) :
    exactHalfPlaneTrace n 0 = 1 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [exactHalfPlaneTrace_eq_exactInnerPoly_upper hn 0, abs_zero,
    Real.zero_rpow (one_div_ne_zero hn0), exactInnerPoly_zero]

/-- The boundary trace of `exactHalfPlaneRemainder n` on `x = 0` coincides with
`exactHalfPlaneTrace n` for all `y ∈ ℝ` (`n ≥ 1`). -/
theorem halfPlaneTrace_exactHalfPlaneRemainder {n : ℕ} (hn : 1 ≤ n) (y : ℝ) :
    halfPlaneTrace (exactHalfPlaneRemainder n) y = exactHalfPlaneTrace n y := by
  rw [halfPlaneTrace_def, exactHalfPlaneRemainder_def, exactHalfPlaneTrace_eq_sum_range hn]
  by_cases hy : y = 0
  · subst hy
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have htail1 : ∑ k ∈ range m,
        wedgeCoeff (m + 1) (k + 1) *
          ((((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) ^
            Complex.ofReal (((k + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ))).re = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : Complex.ofReal (((k + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (div_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)) hm0)
      have hz0 : ((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = 0 := by simp
      rw [hz0, Complex.zero_cpow hne, Complex.zero_re, mul_zero]
    have htail2 : ∑ k ∈ range m,
        wedgeCoeff (m + 1) (k + 1) *
          Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi / (2 * ((m + 1 : ℕ) : ℝ))) *
          |(0 : ℝ)| ^ (((k + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : ((k + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) ≠ 0 :=
        div_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)) hm0
      rw [abs_zero, Real.zero_rpow hne, mul_zero]
    rw [htail1, htail2, zero_add, zero_add]
    simp
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Complex.ofReal_zero, zero_add, imag_axis_cpow_re hy ((m : ℝ) / (n : ℝ))]
    have harg : (m : ℝ) / (n : ℝ) * (Real.pi / 2) = (m : ℝ) * Real.pi / (2 * (n : ℝ)) := by ring
    rw [harg]
    ring

private lemma wedgeCoeff_sub_one_mul_cos {n : ℕ} (hn : 1 ≤ n) :
    wedgeCoeff n (n - 1) * Real.cos (((n - 1 : ℕ) : ℝ) * Real.pi / (2 * (n : ℝ))) =
      (n : ℝ) * exactConnectionCoeff n := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrec := wedgeCoeff_recurrence hn (n - 1)
  have hsucc : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hsucc
  rw [hsucc, hcast] at hrec
  have harg : (n : ℝ) * Real.pi / (2 * (n : ℝ)) = Real.pi / 2 := by field_simp
  rw [harg, Real.sin_pi_div_two, wedgeCoeff_self hn, ← exactConnectionCoeff_def] at hrec
  linarith

private lemma hasDerivAt_exactHalfPlaneRemainder_x {n : ℕ} {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ exactHalfPlaneRemainder n x y)
      (∑ m ∈ range n,
        wedgeCoeff n m * ((m : ℝ) / (n : ℝ)) * |y| ^ ((m : ℝ) / (n : ℝ) - 1) *
          Real.sin ((m : ℝ) * Real.pi / (2 * (n : ℝ)))) 0 := by
  have hslit : ((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I ∈ Complex.slitPlane := by
    rw [Complex.slitPlane_eq_union]
    exact Or.inr (by simp [hy])
  have hline : HasDerivAt (fun x : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I) 1 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).add_const ((y : ℂ) * Complex.I)
  rw [show (fun x : ℝ ↦ exactHalfPlaneRemainder n x y) = fun x : ℝ ↦
      ∑ m ∈ range n,
        wedgeCoeff n m *
          (((x : ℂ) + (y : ℂ) * Complex.I) ^ Complex.ofReal ((m : ℝ) / (n : ℝ))).re from
    funext fun x ↦ exactHalfPlaneRemainder_def n x y]
  refine HasDerivAt.fun_sum fun m _ ↦ ?_
  set p : ℝ := (m : ℝ) / (n : ℝ)
  have hcpow_w :
      HasDerivAt (fun w : ℂ ↦ w ^ Complex.ofReal p)
        (Complex.ofReal p * (((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I) ^ (Complex.ofReal p - 1))
        (((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I) :=
    (Complex.hasStrictDerivAt_cpow_const hslit).hasDerivAt
  have hcpow := (hcpow_w.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (0 : ℝ) hline
  have hre := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcpow).const_mul (wedgeCoeff n m)
  refine hre.congr_deriv ?_
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    one_smul, Complex.reCLM_apply, Complex.ofReal_zero, zero_add]
  have hsub_cast : Complex.ofReal p - 1 = Complex.ofReal (p - 1) := by
    push_cast
    rfl
  rw [hsub_cast, Complex.re_ofReal_mul, imag_axis_cpow_re hy (p - 1)]
  have hcos_sin : Real.cos ((p - 1) * (Real.pi / 2)) = Real.sin (p * (Real.pi / 2)) := by
    have h1 : (p - 1) * (Real.pi / 2) = -(Real.pi / 2 - p * (Real.pi / 2)) := by ring
    rw [h1, Real.cos_neg, Real.cos_pi_div_two_sub]
  have harg : p * (Real.pi / 2) = (m : ℝ) * Real.pi / (2 * (n : ℝ)) := by
    dsimp only [p]
    ring
  rw [hcos_sin, harg]
  dsimp only [p]
  ring

/-- Direct verification of the 1D fractional Dirichlet-to-Neumann equation Eq. (20)
`[|D_y| + (1 / n) |y|^{1/n - 1}] g_n(y) = 1 / n!` for every integer `ν = n ≥ 1` and `y ≠ 0`
(Section 2.6, lines 496–512). -/
theorem exactHalfPlaneRemainder_fractional_eq {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hy : y ≠ 0) :
    halfPlaneDtN (exactHalfPlaneRemainder n) y +
        (1 / (n : ℝ)) * |y| ^ (1 / (n : ℝ) - 1) * exactHalfPlaneTrace n y =
      exactConnectionCoeff n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hy_abs : 0 < |y| := abs_pos.mpr hy
  rw [halfPlaneDtN_def, (hasDerivAt_exactHalfPlaneRemainder_x hy).deriv,
    exactHalfPlaneTrace_eq_sum_range hn]
  conv_lhs =>
    arg 1
    arg 1
    rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_div, mul_zero, zero_mul, add_zero]
  conv_lhs =>
    arg 2
    rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
  rw [← Finset.sum_neg_distrib, ← add_assoc, ← Finset.sum_add_distrib]
  have hsum_zero :
      ∑ k ∈ range m,
        (-(wedgeCoeff (m + 1) (k + 1) * (((k + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) *
              |y| ^ (((k + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) - 1) *
              Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi / (2 * ((m + 1 : ℕ) : ℝ)))) +
          1 / ((m + 1 : ℕ) : ℝ) * |y| ^ (1 / ((m + 1 : ℕ) : ℝ) - 1) *
            (wedgeCoeff (m + 1) k *
              Real.cos ((k : ℝ) * Real.pi / (2 * ((m + 1 : ℕ) : ℝ))) *
              |y| ^ ((k : ℝ) / ((m + 1 : ℕ) : ℝ)))) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hexp_k :
        |y| ^ (1 / ((m + 1 : ℕ) : ℝ) - 1) * |y| ^ ((k : ℝ) / ((m + 1 : ℕ) : ℝ)) =
          |y| ^ (((k + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) - 1) := by
      rw [← Real.rpow_add hy_abs]
      congr 1
      push_cast
      field_simp
      ring
    have hrec := wedgeCoeff_recurrence hn k
    calc
      -(wedgeCoeff (m + 1) (k + 1) * (((k + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) *
            |y| ^ (((k + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) - 1) *
            Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi / (2 * ((m + 1 : ℕ) : ℝ)))) +
          1 / ((m + 1 : ℕ) : ℝ) * |y| ^ (1 / ((m + 1 : ℕ) : ℝ) - 1) *
            (wedgeCoeff (m + 1) k *
              Real.cos ((k : ℝ) * Real.pi / (2 * ((m + 1 : ℕ) : ℝ))) *
              |y| ^ ((k : ℝ) / ((m + 1 : ℕ) : ℝ)))
        = (1 / ((m + 1 : ℕ) : ℝ)) *
            (-((k + 1 : ℝ) * wedgeCoeff (m + 1) (k + 1) *
                Real.sin ((k + 1 : ℝ) * Real.pi / (2 * ((m + 1 : ℕ) : ℝ)))) +
              wedgeCoeff (m + 1) k *
                Real.cos ((k : ℝ) * Real.pi / (2 * ((m + 1 : ℕ) : ℝ)))) *
            |y| ^ (((k + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) - 1) := by
          have hrw :
              1 / ((m + 1 : ℕ) : ℝ) * |y| ^ (1 / ((m + 1 : ℕ) : ℝ) - 1) *
                  (wedgeCoeff (m + 1) k *
                    Real.cos ((k : ℝ) * Real.pi / (2 * ((m + 1 : ℕ) : ℝ))) *
                    |y| ^ ((k : ℝ) / ((m + 1 : ℕ) : ℝ))) =
                1 / ((m + 1 : ℕ) : ℝ) * wedgeCoeff (m + 1) k *
                  Real.cos ((k : ℝ) * Real.pi / (2 * ((m + 1 : ℕ) : ℝ))) *
                  (|y| ^ (1 / ((m + 1 : ℕ) : ℝ) - 1) *
                    |y| ^ ((k : ℝ) / ((m + 1 : ℕ) : ℝ))) := by ring
          rw [hrw, hexp_k]
          push_cast
          ring
      _ = 0 := by rw [hrec, mul_zero, zero_mul]
  rw [hsum_zero, zero_add]
  have hexp_top :
      |y| ^ (1 / ((m + 1 : ℕ) : ℝ) - 1) * |y| ^ ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) = 1 := by
    rw [← Real.rpow_add hy_abs]
    have hzero : 1 / ((m + 1 : ℕ) : ℝ) - 1 + (m : ℝ) / ((m + 1 : ℕ) : ℝ) = 0 := by
      push_cast
      field_simp
      ring
    rw [hzero, Real.rpow_zero]
  have htop_coeff :
      wedgeCoeff (m + 1) m * Real.cos ((m : ℝ) * Real.pi / (2 * ((m + 1 : ℕ) : ℝ))) =
        ((m + 1 : ℕ) : ℝ) * exactConnectionCoeff (m + 1) := by
    simpa using wedgeCoeff_sub_one_mul_cos hn
  calc
    1 / ((m + 1 : ℕ) : ℝ) * |y| ^ (1 / ((m + 1 : ℕ) : ℝ) - 1) *
        (wedgeCoeff (m + 1) m * Real.cos ((m : ℝ) * Real.pi / (2 * ((m + 1 : ℕ) : ℝ))) *
          |y| ^ ((m : ℝ) / ((m + 1 : ℕ) : ℝ)))
      = (1 / ((m + 1 : ℕ) : ℝ)) *
          (wedgeCoeff (m + 1) m * Real.cos ((m : ℝ) * Real.pi / (2 * ((m + 1 : ℕ) : ℝ)))) *
          (|y| ^ (1 / ((m + 1 : ℕ) : ℝ) - 1) * |y| ^ ((m : ℝ) / ((m + 1 : ℕ) : ℝ))) := by ring
    _ = exactConnectionCoeff (m + 1) := by
          rw [hexp_top, mul_one, htop_coeff]
          field_simp

/-- Large-`|y|` asymptotic `g_n(y) / |y|^{1 - 1/n} → n b_n` for integer `ν = n ≥ 1`
(lines 510–512). -/
theorem tendsto_exactHalfPlaneTrace_div_rpow {n : ℕ} (hn : 1 ≤ n) :
    Filter.Tendsto (fun y : ℝ ↦ exactHalfPlaneTrace n y / |y| ^ (1 - 1 / (n : ℝ)))
      (Filter.comap abs Filter.atTop) (nhds ((n : ℝ) * exactConnectionCoeff n)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_lim :
      Filter.Tendsto
        (fun y : ℝ ↦
          (∑ m ∈ range (n - 1),
            wedgeCoeff n m * Real.cos ((m : ℝ) * Real.pi / (2 * (n : ℝ))) *
              |y| ^ (-(((n - 1 - m : ℕ) : ℝ) / (n : ℝ)))) +
            (n : ℝ) * exactConnectionCoeff n)
        (Filter.comap abs Filter.atTop) (nhds ((n : ℝ) * exactConnectionCoeff n)) := by
    have h0 :
        Filter.Tendsto
          (fun y : ℝ ↦
            ∑ m ∈ range (n - 1),
              wedgeCoeff n m * Real.cos ((m : ℝ) * Real.pi / (2 * (n : ℝ))) *
                |y| ^ (-(((n - 1 - m : ℕ) : ℝ) / (n : ℝ))))
          (Filter.comap abs Filter.atTop) (nhds 0) := by
      rw [← Finset.sum_fn]
      refine Finset.sum_induction _
        (fun g : ℝ → ℝ ↦ Filter.Tendsto g (Filter.comap abs Filter.atTop) (nhds 0))
        (fun _ _ h1 h2 ↦ add_zero (0 : ℝ) ▸ h1.add h2) tendsto_const_nhds fun m hm ↦ ?_
      have hm_lt : m < n - 1 := Finset.mem_range.mp hm
      have hexp_pos : 0 < ((n - 1 - m : ℕ) : ℝ) / (n : ℝ) := by
        have : (0 : ℝ) < ((n - 1 - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        positivity
      have hpow_lim :
          Filter.Tendsto (fun y : ℝ ↦ |y| ^ (-(((n - 1 - m : ℕ) : ℝ) / (n : ℝ))))
            (Filter.comap abs Filter.atTop) (nhds 0) :=
        (tendsto_rpow_neg_atTop hexp_pos).comp tendsto_comap
      simpa using hpow_lim.const_mul
        (wedgeCoeff n m * Real.cos ((m : ℝ) * Real.pi / (2 * (n : ℝ))))
    simpa using h0.add_const ((n : ℝ) * exactConnectionCoeff n)
  refine hsum_lim.congr' ?_
  filter_upwards [eventually_abs_pos] with y hy
  have hsplit : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
  rw [exactHalfPlaneTrace_eq_sum_range hn]
  conv_rhs =>
    rw [hsplit, Finset.sum_range_succ, ← hsplit, add_div, Finset.sum_div]
  congr 1
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : m ≤ n - 1 := le_of_lt (Finset.mem_range.mp hm)
    have hexp :
        (m : ℝ) / (n : ℝ) - (1 - 1 / (n : ℝ)) = -(((n - 1 - m : ℕ) : ℝ) / (n : ℝ)) := by
      have hcast : ((n - 1 - m : ℕ) : ℝ) = (n : ℝ) - 1 - (m : ℝ) := by
        have hnat : n - 1 - m + m + 1 = n := by omega
        have hnat' : ((n - 1 - m + m + 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hnat
        push_cast at hnat' ⊢
        linarith
      rw [hcast]
      field_simp
      ring
    conv_rhs =>
      rw [mul_div_assoc, ← Real.rpow_sub hy, hexp]
  · have hexp_top : ((n - 1 : ℕ) : ℝ) / (n : ℝ) = 1 - 1 / (n : ℝ) := by
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        have hnat : n - 1 + 1 = n := Nat.sub_add_cancel hn
        have hnat' : ((n - 1 + 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hnat
        push_cast at hnat' ⊢
        linarith
      rw [hcast]
      field_simp
    have hrpow_ne : |y| ^ (1 - 1 / (n : ℝ)) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hy _)
    rw [hexp_top, mul_div_cancel_right₀ _ hrpow_ne, wedgeCoeff_sub_one_mul_cos hn]

/-- Independent recovery of `b_n = 1 / n!` from comparing Eq. (21) with the terminating
fractional-power trace `exactHalfPlaneTrace n` (lines 510–512). -/
theorem recover_exactConnectionCoeff_of_halfPlaneTrace {n : ℕ} (hn : 1 ≤ n) {b_n : ℝ}
    (hasymp :
      Filter.Tendsto
        (fun y : ℝ ↦ exactHalfPlaneTrace n y / ((n : ℝ) * b_n * |y| ^ (1 - 1 / (n : ℝ))))
        (Filter.comap abs Filter.atTop) (nhds 1)) :
    b_n = exactConnectionCoeff n := by
  have : (Filter.comap (abs : ℝ → ℝ) Filter.atTop).NeBot := comap_abs_atTop_neBot
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 :
      Filter.Tendsto
        (fun y : ℝ ↦
          (exactHalfPlaneTrace n y / ((n : ℝ) * b_n * |y| ^ (1 - 1 / (n : ℝ)))) * b_n)
        (Filter.comap abs Filter.atTop) (nhds (1 * b_n)) :=
    hasymp.mul_const b_n
  have h2 :
      Filter.Tendsto
        (fun y : ℝ ↦ (exactHalfPlaneTrace n y / |y| ^ (1 - 1 / (n : ℝ))) / (n : ℝ))
        (Filter.comap abs Filter.atTop) (nhds (((n : ℝ) * exactConnectionCoeff n) / (n : ℝ))) :=
    (tendsto_exactHalfPlaneTrace_div_rpow hn).div_const (n : ℝ)
  have hb_ne : b_n ≠ 0 := by
    intro hb0
    rw [hb0] at hasymp
    simp only [mul_zero, zero_mul, div_zero] at hasymp
    have h10 : (1 : ℝ) = 0 :=
      tendsto_nhds_unique (f := fun _ : ℝ ↦ (0 : ℝ)) (l := Filter.comap (abs : ℝ → ℝ) Filter.atTop)
        hasymp tendsto_const_nhds
    exact one_ne_zero h10
  have hcongr :
      (fun y : ℝ ↦
        (exactHalfPlaneTrace n y / ((n : ℝ) * b_n * |y| ^ (1 - 1 / (n : ℝ)))) * b_n) =
      fun y : ℝ ↦ (exactHalfPlaneTrace n y / |y| ^ (1 - 1 / (n : ℝ))) / (n : ℝ) := by
    ext y
    by_cases hr : |y| ^ (1 - (n : ℝ)⁻¹) = 0
    · simp [hr]
    · field_simp
  rw [hcongr, one_mul] at h1
  rw [mul_div_cancel_left₀ _ hn0] at h2
  exact tendsto_nhds_unique h1 h2

end Papers.arxiv_2609_02665
