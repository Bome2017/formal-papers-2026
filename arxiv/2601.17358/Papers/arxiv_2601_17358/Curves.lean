module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zbigniew Fiedorowicz, Muthu Veerappan
   Ramalingam, "Generalizations of the Squircle-Lemniscate Relation and Keplerian Dynamics",
   arXiv:2601.17358 (v5), https://arxiv.org/abs/2601.17358. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Sinusoidal Spirals, Lamé Curves, and Policles

Core planar curve definitions, special cases, polar sector areas, arc-length formulas, and the
complex polynomial lemniscate identification from Sections 1, 2, 4, and 7 of Fiedorowicz and
Ramalingam (`arXiv:2601.17358v5`).

## Main declarations

- `Papers.arxiv_2601_17358.polarPoint`: planar point `(r cos θ, r sin θ)` in
  `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2601_17358.polarPoint_toComplex`: identification of `polarPoint r θ` with
  `r exp(i θ)` in `ℂ`.
- `Papers.arxiv_2601_17358.sinusoidalSpiralRadius`,
  `Papers.arxiv_2601_17358.sinusoidalSpiralPoint`: polar radius `(cos(n θ))^(1 / n)` and
  planar point of the sinusoidal spiral `r^n = cos(n θ)`.
- `Papers.arxiv_2601_17358.norm_pow_sub_half_eq_half_iff`,
  `Papers.arxiv_2601_17358.sinusoidalSpiralPoint_mem_polynomialLemniscate`,
  `Papers.arxiv_2601_17358.mem_sinusoidal_polynomialLemniscate_iff`: identification of the
  sinusoidal spiral `r^n = cos(n θ)` (`n ∈ ℕ`, `n > 0`) with the complex polynomial lemniscate
  `{z ∈ ℂ | |z^n - 1/2| = 1/2}`.
- `Papers.arxiv_2601_17358.lameCurveSet`, `Papers.arxiv_2601_17358.lameRegionSet`,
  `Papers.arxiv_2601_17358.superellipseRegionSet`,
  `Papers.arxiv_2601_17358.lamePolarRadius`, `Papers.arxiv_2601_17358.lamePoint`:
  Lamé curves `|x|^(2n) + |y|^(2n) = 1`, enclosed regions, superellipses, and polar radius.
- `Papers.arxiv_2601_17358.policleRadius`, `Papers.arxiv_2601_17358.policlePoint`:
  polar radius and planar point of the policle `r^4 = n sin^2(n θ) / (1 - |cos(n θ)|^(2n))`.
- `Papers.arxiv_2601_17358.sinusoidalArcLength`, `Papers.arxiv_2601_17358.sinusoidalPeriod`,
  `Papers.arxiv_2601_17358.polarSectorArea`: arc-length integral, full leaf period `ϖ_α`,
  and polar sector area integral.
- `Papers.arxiv_2601_17358.sinusoidalSpiral_arcLength_eq`: equivalence between the angular
  arc-length integral and the radial integral `∫ r in R₁..R₂, (√(1 - r^(2n)))⁻¹`.
- `Papers.arxiv_2601_17358.lame_polarSectorArea_eq`: polar sector area of the Lamé curve
  on `0 ≤ θ ≤ α` as `(1 / 2) * ∫ v in 0..tan α, ((1 + v^(2n))^(1/n))⁻¹`.

## Source correspondence

- Section 2 (`\eqref{sinusoidal_arc_length}`, `\eqref{polar_area_formula}`, and the polynomial
  lemniscate identification): `sinusoidalSpiralRadius`, `sinusoidalSpiralPoint_one_mem_circle`,
  `sinusoidalSpiralPoint_two_mem_lemniscate`, `sinusoidalSpiralRadius_rotation`,
  `polarPoint_toComplex`, `norm_pow_sub_half_eq_half_iff`,
  `sinusoidalSpiralPoint_mem_polynomialLemniscate`, `mem_sinusoidal_polynomialLemniscate_iff`,
  `sinusoidalSpiral_arcLength_eq`, `polarSectorArea`.
- Section 3 (`\eqref{fundamental_identity}`): `sinusoidalPeriod`, `lameRegionSet`,
  `superellipseRegionSet`.
- Section 4 (`\eqref{area_eqn}`): `lamePolarRadius`, `lamePoint_mem_lameCurveSet`,
  `lame_polarSectorArea_eq`.
- Section 7: `policleRadius`, `policlePoint`, `policleRadius_two_eq_lamePolarRadius`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_17358

open Real Set MeasureTheory

/-- Planar point with polar coordinates `(r, θ)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def polarPoint (r θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]

theorem polarPoint_def (r θ : ℝ) :
    polarPoint r θ = WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ] := by
  unfold polarPoint; rfl

@[simp]
theorem polarPoint_apply_zero (r θ : ℝ) : polarPoint r θ 0 = r * Real.cos θ := by
  unfold polarPoint; rfl

@[simp]
theorem polarPoint_apply_one (r θ : ℝ) : polarPoint r θ 1 = r * Real.sin θ := by
  unfold polarPoint; rfl

theorem norm_polarPoint_of_nonneg {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖polarPoint r θ‖ = r := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [polarPoint_apply_zero, polarPoint_apply_one, Real.norm_eq_abs, sq_abs]
  have h : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
        = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = r ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
      _ = r ^ 2 := mul_one _
  rw [h, Real.sqrt_sq hr]

/-- Polar radius `r(θ) = (cos(n θ))^(1 / n)` of the sinusoidal spiral `r^n = cos(n θ)`. -/
noncomputable def sinusoidalSpiralRadius (n θ : ℝ) : ℝ :=
  (Real.cos (n * θ)) ^ (1 / n)

theorem sinusoidalSpiralRadius_def (n θ : ℝ) :
    sinusoidalSpiralRadius n θ = (Real.cos (n * θ)) ^ (1 / n) := by
  unfold sinusoidalSpiralRadius; rfl

theorem sinusoidalSpiralRadius_nonneg {n θ : ℝ} (hcos : 0 ≤ Real.cos (n * θ)) :
    0 ≤ sinusoidalSpiralRadius n θ :=
  Real.rpow_nonneg hcos _

theorem sinusoidalSpiralRadius_pos {n θ : ℝ} (hcos : 0 < Real.cos (n * θ)) :
    0 < sinusoidalSpiralRadius n θ :=
  Real.rpow_pos_of_pos hcos _

theorem sinusoidalSpiralRadius_rpow {n θ : ℝ} (hn : n ≠ 0) (hcos : 0 ≤ Real.cos (n * θ)) :
    sinusoidalSpiralRadius n θ ^ n = Real.cos (n * θ) := by
  rw [sinusoidalSpiralRadius_def, ← Real.rpow_mul hcos, one_div_mul_cancel hn, Real.rpow_one]

/-- Planar point on the sinusoidal spiral `r^n = cos(n θ)` at polar angle `θ`. -/
noncomputable def sinusoidalSpiralPoint (n θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  polarPoint (sinusoidalSpiralRadius n θ) θ

theorem sinusoidalSpiralPoint_def (n θ : ℝ) :
    sinusoidalSpiralPoint n θ = polarPoint (sinusoidalSpiralRadius n θ) θ := by
  unfold sinusoidalSpiralPoint; rfl

@[simp]
theorem sinusoidalSpiralPoint_apply_zero (n θ : ℝ) :
    sinusoidalSpiralPoint n θ 0 = sinusoidalSpiralRadius n θ * Real.cos θ := by
  unfold sinusoidalSpiralPoint polarPoint; rfl

@[simp]
theorem sinusoidalSpiralPoint_apply_one (n θ : ℝ) :
    sinusoidalSpiralPoint n θ 1 = sinusoidalSpiralRadius n θ * Real.sin θ := by
  unfold sinusoidalSpiralPoint polarPoint; rfl

/-- For `n = 1`, the sinusoidal spiral `r = cos θ` lies on the circle
`(x - 1/2)^2 + y^2 = 1/4`. -/
theorem sinusoidalSpiralPoint_one_mem_circle (θ : ℝ) :
    (sinusoidalSpiralPoint 1 θ 0 - 1 / 2) ^ 2 + (sinusoidalSpiralPoint 1 θ 1) ^ 2 = 1 / 4 := by
  have hr : sinusoidalSpiralRadius 1 θ = Real.cos θ := by
    simp [sinusoidalSpiralRadius_def]
  simp only [sinusoidalSpiralPoint_apply_zero, sinusoidalSpiralPoint_apply_one, hr]
  have htrig := Real.cos_sq_add_sin_sq θ
  nlinarith

/-- For `n = 2` and `cos(2 θ) ≥ 0`, the sinusoidal spiral `r^2 = cos(2 θ)` lies on the
lemniscate `(x^2 + y^2)^2 = x^2 - y^2`. -/
theorem sinusoidalSpiralPoint_two_mem_lemniscate {θ : ℝ} (hcos : 0 ≤ Real.cos (2 * θ)) :
    ((sinusoidalSpiralPoint 2 θ 0) ^ 2 + (sinusoidalSpiralPoint 2 θ 1) ^ 2) ^ 2 =
      (sinusoidalSpiralPoint 2 θ 0) ^ 2 - (sinusoidalSpiralPoint 2 θ 1) ^ 2 := by
  have hr2 : sinusoidalSpiralRadius 2 θ ^ 2 = Real.cos (2 * θ) := by
    have h := sinusoidalSpiralRadius_rpow (n := 2) (θ := θ) two_ne_zero hcos
    simpa [Real.rpow_two] using h
  simp only [sinusoidalSpiralPoint_apply_zero, sinusoidalSpiralPoint_apply_one]
  calc ((sinusoidalSpiralRadius 2 θ * Real.cos θ) ^ 2 +
        (sinusoidalSpiralRadius 2 θ * Real.sin θ) ^ 2) ^ 2
      = (sinusoidalSpiralRadius 2 θ ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2)) ^ 2 := by ring
    _ = (Real.cos (2 * θ) * 1) ^ 2 := by rw [hr2, Real.cos_sq_add_sin_sq]
    _ = Real.cos (2 * θ) * (Real.cos θ ^ 2 - Real.sin θ ^ 2) := by
          rw [mul_one, sq, Real.cos_two_mul']
    _ = (sinusoidalSpiralRadius 2 θ * Real.cos θ) ^ 2 -
        (sinusoidalSpiralRadius 2 θ * Real.sin θ) ^ 2 := by
          rw [← hr2]; ring

/-- Rotating the polar angle by `θ ↦ θ - π / (2 n)` converts `r^n = cos(n θ)` into
`r^n = sin(n θ)`. -/
theorem sinusoidalSpiralRadius_rotation {n : ℝ} (hn : n ≠ 0) (θ : ℝ) :
    sinusoidalSpiralRadius n (θ - Real.pi / (2 * n)) = (Real.sin (n * θ)) ^ (1 / n) := by
  rw [sinusoidalSpiralRadius_def]
  congr 1
  have hmul : n * (θ - Real.pi / (2 * n)) = n * θ - Real.pi / 2 := by
    field_simp [hn]
  rw [hmul, Real.cos_sub_pi_div_two]

/-- Reflection symmetry `r(-θ) = r(θ)` of the sinusoidal spiral `r^n = cos(n θ)`. -/
theorem sinusoidalSpiralRadius_neg (n θ : ℝ) :
    sinusoidalSpiralRadius n (-θ) = sinusoidalSpiralRadius n θ := by
  rw [sinusoidalSpiralRadius_def, sinusoidalSpiralRadius_def, mul_neg, Real.cos_neg]

/-- Rotational `2 π / n` periodicity of the `n`-leaf sinusoidal spiral (`n ∈ ℕ`, `n ≠ 0`). -/
theorem sinusoidalSpiralRadius_add_two_pi_div {n : ℕ} (hn : n ≠ 0) (k : ℤ) (θ : ℝ) :
    sinusoidalSpiralRadius n (θ + 2 * Real.pi * k / n) = sinusoidalSpiralRadius n θ := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [sinusoidalSpiralRadius_def, sinusoidalSpiralRadius_def]
  have harg : (n : ℝ) * (θ + 2 * Real.pi * k / n) = n * θ + k * (2 * Real.pi) := by
    field_simp [hn']
  rw [harg, Real.cos_add_int_mul_two_pi]

/-- The generalized Lamé curve `|x|^(2n) + |y|^(2n) = 1` in `EuclideanSpace ℝ (Fin 2)`. -/
def lameCurveSet (n : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | |p 0| ^ (2 * n) + |p 1| ^ (2 * n) = 1}

@[simp]
theorem mem_lameCurveSet_iff {n : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ lameCurveSet n ↔ |p 0| ^ (2 * n) + |p 1| ^ (2 * n) = 1 :=
  Iff.rfl

/-- For natural `n`, `p ∈ lameCurveSet n` is equivalent to `p 0 ^ (2n) + p 1 ^ (2n) = 1`. -/
theorem mem_lameCurveSet_nat_iff {n : ℕ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ lameCurveSet n ↔ p 0 ^ (2 * n) + p 1 ^ (2 * n) = 1 := by
  have h2n : 2 * (n : ℝ) = ((2 * n : ℕ) : ℝ) := by push_cast; ring
  have hev : Even (2 * n) := ⟨n, by ring⟩
  rw [mem_lameCurveSet_iff, h2n, Real.rpow_natCast, Real.rpow_natCast, hev.pow_abs, hev.pow_abs]

/-- The planar region enclosed by the Lamé curve `|x|^(2n) + |y|^(2n) ≤ 1`. -/
def lameRegionSet (n : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | |p 0| ^ (2 * n) + |p 1| ^ (2 * n) ≤ 1}

@[simp]
theorem mem_lameRegionSet_iff {n : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ lameRegionSet n ↔ |p 0| ^ (2 * n) + |p 1| ^ (2 * n) ≤ 1 :=
  Iff.rfl

/-- The planar region enclosed by the superellipse `|x / a|^α + |y / b|^α ≤ 1`. -/
def superellipseRegionSet (α a b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | |p 0 / a| ^ α + |p 1 / b| ^ α ≤ 1}

@[simp]
theorem mem_superellipseRegionSet_iff {α a b : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ superellipseRegionSet α a b ↔ |p 0 / a| ^ α + |p 1 / b| ^ α ≤ 1 :=
  Iff.rfl

/-- Polar radius `r(θ) = (|cos θ|^(2n) + |sin θ|^(2n))^(-1/(2n))` of the Lamé curve
`|x|^(2n) + |y|^(2n) = 1`. -/
noncomputable def lamePolarRadius (n θ : ℝ) : ℝ :=
  (|Real.cos θ| ^ (2 * n) + |Real.sin θ| ^ (2 * n)) ^ (-(1 / (2 * n)))

theorem lamePolarRadius_def (n θ : ℝ) :
    lamePolarRadius n θ = (|Real.cos θ| ^ (2 * n) + |Real.sin θ| ^ (2 * n)) ^ (-(1 / (2 * n))) := by
  unfold lamePolarRadius; rfl

theorem cos_rpow_add_sin_rpow_pos {n : ℝ} (hn : 0 < n) (θ : ℝ) :
    0 < |Real.cos θ| ^ (2 * n) + |Real.sin θ| ^ (2 * n) := by
  have h2n : 0 < 2 * n := by positivity
  rcases eq_or_ne (Real.cos θ) 0 with hc | hc
  · have hs : |Real.sin θ| = 1 := by
      have h1 := Real.cos_sq_add_sin_sq θ
      rw [hc] at h1
      have : Real.sin θ ^ 2 = 1 := by linarith
      rw [← sq_abs] at this
      nlinarith [abs_nonneg (Real.sin θ)]
    rw [hc, abs_zero, Real.zero_rpow h2n.ne', zero_add, hs, Real.one_rpow]
    exact zero_lt_one
  · exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (abs_pos.mpr hc) _)
      (Real.rpow_nonneg (abs_nonneg _) _)

theorem lamePolarRadius_pos {n : ℝ} (hn : 0 < n) (θ : ℝ) : 0 < lamePolarRadius n θ :=
  Real.rpow_pos_of_pos (cos_rpow_add_sin_rpow_pos hn θ) _

/-- Reflection symmetry `r(-θ) = r(θ)` of the Lamé curve `|x|^(2n) + |y|^(2n) = 1`. -/
theorem lamePolarRadius_neg (n θ : ℝ) : lamePolarRadius n (-θ) = lamePolarRadius n θ := by
  rw [lamePolarRadius_def, lamePolarRadius_def, Real.cos_neg, Real.sin_neg, abs_neg]

/-- Octant reflection symmetry `r(π / 2 - θ) = r(θ)` of the Lamé curve. -/
theorem lamePolarRadius_pi_div_two_sub (n θ : ℝ) :
    lamePolarRadius n (Real.pi / 2 - θ) = lamePolarRadius n θ := by
  rw [lamePolarRadius_def, lamePolarRadius_def, Real.cos_pi_div_two_sub,
    Real.sin_pi_div_two_sub, add_comm]

/-- Quarter-turn rotational symmetry `r(θ + π / 2) = r(θ)` of the Lamé curve. -/
theorem lamePolarRadius_add_pi_div_two (n θ : ℝ) :
    lamePolarRadius n (θ + Real.pi / 2) = lamePolarRadius n θ := by
  rw [lamePolarRadius_def, lamePolarRadius_def, Real.cos_add_pi_div_two,
    Real.sin_add_pi_div_two, abs_neg, add_comm]

/-- Planar point on the Lamé curve `|x|^(2n) + |y|^(2n) = 1` at polar angle `θ`. -/
noncomputable def lamePoint (n θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  polarPoint (lamePolarRadius n θ) θ

theorem lamePoint_def (n θ : ℝ) : lamePoint n θ = polarPoint (lamePolarRadius n θ) θ := by
  unfold lamePoint; rfl

theorem lamePoint_mem_lameCurveSet {n : ℝ} (hn : 0 < n) (θ : ℝ) :
    lamePoint n θ ∈ lameCurveSet n := by
  simp only [lameCurveSet, Set.mem_ofPred_eq, lamePoint_def, polarPoint_apply_zero,
    polarPoint_apply_one]
  have hr : 0 ≤ lamePolarRadius n θ := (lamePolarRadius_pos hn θ).le
  have h2n : 2 * n ≠ 0 := by positivity
  rw [abs_mul, abs_mul, abs_of_nonneg hr, Real.mul_rpow hr (abs_nonneg _),
    Real.mul_rpow hr (abs_nonneg _), ← mul_add, lamePolarRadius_def,
    ← Real.rpow_mul (cos_rpow_add_sin_rpow_pos hn θ).le]
  have hexp : -(1 / (2 * n)) * (2 * n) = -1 := by field_simp [h2n]
  rw [hexp, Real.rpow_neg_one, inv_mul_cancel₀ (cos_rpow_add_sin_rpow_pos hn θ).ne']

/-- Polar radius of the policle `r^4 = n sin^2(n θ) / (1 - |cos(n θ)|^(2n))`, continuously
extended by `1` where `sin(n θ) = 0`. -/
noncomputable def policleRadius (n θ : ℝ) : ℝ :=
  if Real.sin (n * θ) = 0 then 1
  else (n * Real.sin (n * θ) ^ 2 / (1 - |Real.cos (n * θ)| ^ (2 * n))) ^ ((1 : ℝ) / 4)

theorem policleRadius_def (n θ : ℝ) :
    policleRadius n θ = if Real.sin (n * θ) = 0 then 1
      else (n * Real.sin (n * θ) ^ 2 / (1 - |Real.cos (n * θ)| ^ (2 * n))) ^ ((1 : ℝ) / 4) := by
  unfold policleRadius; rfl

theorem policleRadius_eq_one_of_sin_eq_zero {n θ : ℝ} (hs : Real.sin (n * θ) = 0) :
    policleRadius n θ = 1 := by
  rw [policleRadius_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hs h

theorem policleRadius_eq_of_sin_ne_zero {n θ : ℝ} (hs : Real.sin (n * θ) ≠ 0) :
    policleRadius n θ =
      (n * Real.sin (n * θ) ^ 2 / (1 - |Real.cos (n * θ)| ^ (2 * n))) ^ ((1 : ℝ) / 4) := by
  rw [policleRadius_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hs

/-- Planar point on the policle at polar angle `θ`. -/
noncomputable def policlePoint (n θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  polarPoint (policleRadius n θ) θ

theorem policlePoint_def (n θ : ℝ) : policlePoint n θ = polarPoint (policleRadius n θ) θ := by
  unfold policlePoint; rfl

theorem policleRadius_nonneg {n : ℝ} (hn : 0 ≤ n) (θ : ℝ) : 0 ≤ policleRadius n θ := by
  rw [policleRadius_def]
  split_ifs with hs
  · exact zero_le_one
  · refine Real.rpow_nonneg (div_nonneg (by positivity) ?_) _
    have hcos_le : |Real.cos (n * θ)| ≤ 1 := Real.abs_cos_le_one _
    have hpow_le : |Real.cos (n * θ)| ^ (2 * n) ≤ 1 :=
      Real.rpow_le_one (abs_nonneg _) hcos_le (by positivity)
    linarith

theorem policleRadius_rpow_four {n : ℝ} (hn : 0 < n) {θ : ℝ} (hs : Real.sin (n * θ) ≠ 0) :
    policleRadius n θ ^ 4 = n * Real.sin (n * θ) ^ 2 / (1 - |Real.cos (n * θ)| ^ (2 * n)) := by
  have hdef := policleRadius_eq_of_sin_ne_zero hs
  have hcos_lt : |Real.cos (n * θ)| < 1 := by
    rw [abs_lt]
    have h1 := Real.cos_sq_add_sin_sq (n * θ)
    have h2 : 0 < Real.sin (n * θ) ^ 2 := sq_pos_of_ne_zero hs
    constructor <;> nlinarith [Real.neg_one_le_cos (n * θ), Real.cos_le_one (n * θ)]
  have hden : 0 < 1 - |Real.cos (n * θ)| ^ (2 * n) := by
    have hpow_lt : |Real.cos (n * θ)| ^ (2 * n) < 1 :=
      Real.rpow_lt_one (abs_nonneg _) hcos_lt (by positivity)
    linarith
  have hnonneg : 0 ≤ n * Real.sin (n * θ) ^ 2 / (1 - |Real.cos (n * θ)| ^ (2 * n)) :=
    div_nonneg (by positivity) hden.le
  rw [hdef, ← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
  norm_num

/-- Positive-integer policle polar equation `r^4 = n sin^2(n θ) / (1 - cos^(2n)(n θ))`. -/
theorem policleRadius_rpow_four_nat {n : ℕ} (hn : 0 < n) {θ : ℝ}
    (hs : Real.sin ((n : ℝ) * θ) ≠ 0) :
    policleRadius n θ ^ 4 =
      (n : ℝ) * Real.sin ((n : ℝ) * θ) ^ 2 / (1 - Real.cos ((n : ℝ) * θ) ^ (2 * n)) := by
  have h4 := policleRadius_rpow_four (Nat.cast_pos.mpr hn) hs
  have h2n : 2 * (n : ℝ) = ((2 * n : ℕ) : ℝ) := by push_cast; ring
  have hev : Even (2 * n) := ⟨n, by ring⟩
  rw [h2n, Real.rpow_natCast, hev.pow_abs] at h4
  exact h4

/-- When `n = 2`, the policle coincides with the squircle `x^4 + y^4 = 1`. -/
theorem policleRadius_two_eq_lamePolarRadius (θ : ℝ) :
    policleRadius 2 θ = lamePolarRadius 2 θ := by
  have hexp4 : (2 : ℝ) * 2 = (4 : ℕ) := by norm_num
  have hev4 : Even 4 := by decide
  have h4 : |Real.cos θ| ^ (2 * (2 : ℝ)) + |Real.sin θ| ^ (2 * (2 : ℝ)) =
      Real.cos θ ^ 4 + Real.sin θ ^ 4 := by
    rw [hexp4, Real.rpow_natCast, Real.rpow_natCast, hev4.pow_abs, hev4.pow_abs]
  have hpos : 0 < Real.cos θ ^ 4 + Real.sin θ ^ 4 := by
    have := cos_rpow_add_sin_rpow_pos zero_lt_two θ
    linarith
  have hlame : lamePolarRadius 2 θ = (Real.cos θ ^ 4 + Real.sin θ ^ 4) ^ (-(1 : ℝ) / 4) := by
    rw [lamePolarRadius_def, h4]
    norm_num
  by_cases hs : Real.sin (2 * θ) = 0
  · have hpol : policleRadius 2 θ = 1 := policleRadius_eq_one_of_sin_eq_zero hs
    have hsc : Real.sin θ = 0 ∨ Real.cos θ = 0 := by
      rw [Real.sin_two_mul] at hs
      rcases mul_eq_zero.mp hs with h | hc
      · rcases mul_eq_zero.mp h with h2 | hs0
        · norm_num at h2
        · exact Or.inl hs0
      · exact Or.inr hc
    have hsum1 : Real.cos θ ^ 4 + Real.sin θ ^ 4 = 1 := by
      have h1 := Real.cos_sq_add_sin_sq θ
      rcases hsc with hs0 | hc0
      · rw [hs0] at h1 ⊢
        have hc2 : Real.cos θ ^ 2 = 1 := by linarith
        calc Real.cos θ ^ 4 + 0 ^ 4 = (Real.cos θ ^ 2) ^ 2 := by ring
          _ = 1 ^ 2 := by rw [hc2]
          _ = 1 := one_pow 2
      · rw [hc0] at h1 ⊢
        have hs2 : Real.sin θ ^ 2 = 1 := by linarith
        calc 0 ^ 4 + Real.sin θ ^ 4 = (Real.sin θ ^ 2) ^ 2 := by ring
          _ = 1 ^ 2 := by rw [hs2]
          _ = 1 := one_pow 2
    rw [hpol, hlame, hsum1, Real.one_rpow]
  · have hpol : policleRadius 2 θ =
        (2 * Real.sin (2 * θ) ^ 2 / (1 - |Real.cos (2 * θ)| ^ (2 * (2 : ℝ)))) ^ ((1 : ℝ) / 4) :=
      policleRadius_eq_of_sin_ne_zero hs
    have hcos4 : |Real.cos (2 * θ)| ^ (2 * (2 : ℝ)) = Real.cos (2 * θ) ^ 4 := by
      rw [hexp4, Real.rpow_natCast, hev4.pow_abs]
    have hid : 2 * Real.sin (2 * θ) ^ 2 / (1 - Real.cos (2 * θ) ^ 4) =
        (Real.cos θ ^ 4 + Real.sin θ ^ 4)⁻¹ := by
      have hsc : Real.sin (2 * θ) ^ 2 ≠ 0 := pow_ne_zero 2 hs
      have h1 : 1 - Real.cos (2 * θ) ^ 4 = Real.sin (2 * θ) ^ 2 * (1 + Real.cos (2 * θ) ^ 2) := by
        have hpy := Real.cos_sq_add_sin_sq (2 * θ)
        have hs2 : Real.sin (2 * θ) ^ 2 = 1 - Real.cos (2 * θ) ^ 2 := by linarith
        rw [hs2]
        ring
      have h2 : 1 + Real.cos (2 * θ) ^ 2 = 2 * (Real.cos θ ^ 4 + Real.sin θ ^ 4) := by
        have hcs := Real.cos_sq_add_sin_sq θ
        have hc2 : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := Real.cos_two_mul' θ
        rw [hc2]
        have hsq : (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 = 1 := by rw [hcs, one_pow]
        linarith [show (Real.cos θ ^ 2 - Real.sin θ ^ 2) ^ 2 +
          (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 =
          2 * (Real.cos θ ^ 4 + Real.sin θ ^ 4) by ring]
      rw [h1, h2]
      field_simp [hsc, hpos.ne']
    rw [hpol, hcos4, hid, hlame, Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le]
    norm_num

/-- Radial arc-length integral `∫ r in R₁..R₂, (√(1 - r^(2n)))⁻¹` of the sinusoidal spiral. -/
noncomputable def sinusoidalArcLength (n R₁ R₂ : ℝ) : ℝ :=
  ∫ r in R₁..R₂, (Real.sqrt (1 - r ^ (2 * n)))⁻¹

theorem sinusoidalArcLength_def (n R₁ R₂ : ℝ) :
    sinusoidalArcLength n R₁ R₂ = ∫ r in R₁..R₂, (Real.sqrt (1 - r ^ (2 * n)))⁻¹ := by
  unfold sinusoidalArcLength; rfl

/-- Arc length `ϖ_α = 2 ∫ r in 0..1, (√(1 - r^α))⁻¹` of a principal leaf of
`r^(α/2) = cos(α θ / 2)`. -/
noncomputable def sinusoidalPeriod (α : ℝ) : ℝ :=
  2 * ∫ r in (0 : ℝ)..1, (Real.sqrt (1 - r ^ α))⁻¹

theorem sinusoidalPeriod_def (α : ℝ) :
    sinusoidalPeriod α = 2 * ∫ r in (0 : ℝ)..1, (Real.sqrt (1 - r ^ α))⁻¹ := by
  unfold sinusoidalPeriod; rfl

/-- Polar sector area `∫ θ in θ₁..θ₂, (1 / 2) * r(θ)^2` of a polar curve `r = r(θ)`. -/
noncomputable def polarSectorArea (r : ℝ → ℝ) (θ₁ θ₂ : ℝ) : ℝ :=
  ∫ θ in θ₁..θ₂, (1 / 2) * r θ ^ 2

theorem polarSectorArea_def (r : ℝ → ℝ) (θ₁ θ₂ : ℝ) :
    polarSectorArea r θ₁ θ₂ = ∫ θ in θ₁..θ₂, (1 / 2) * r θ ^ 2 := by
  unfold polarSectorArea; rfl

private lemma cos_mul_pos_of_mem_Ioo {n θ : ℝ} (hn : 0 < n)
    (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / (2 * n)) : 0 < Real.cos (n * θ) := by
  have hmul1 : 0 < n * θ := mul_pos hn hθ0
  have hmul2 : n * θ < Real.pi / 2 := by
    calc n * θ < n * (Real.pi / (2 * n)) := mul_lt_mul_of_pos_left hθ1 hn
      _ = Real.pi / 2 := by field_simp [hn.ne']
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hmul2⟩

private lemma sin_mul_pos_of_mem_Ioo {n θ : ℝ} (hn : 0 < n)
    (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / (2 * n)) : 0 < Real.sin (n * θ) := by
  have hmul1 : 0 < n * θ := mul_pos hn hθ0
  have hmul2 : n * θ < Real.pi / 2 := by
    calc n * θ < n * (Real.pi / (2 * n)) := mul_lt_mul_of_pos_left hθ1 hn
      _ = Real.pi / 2 := by field_simp [hn.ne']
  exact Real.sin_pos_of_mem_Ioo ⟨hmul1, by linarith [Real.pi_pos]⟩

/-- Derivative and parametric speed `√(r(θ)^2 + r'(θ)^2) = cos(n θ)^(1/n - 1)` of the sinusoidal
spiral on `0 < θ < π / (2 n)`. -/
theorem sinusoidalSpiral_hasDerivAt {n : ℝ} (hn : 0 < n) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / (2 * n)) :
    HasDerivAt (sinusoidalSpiralRadius n)
      (-(Real.cos (n * θ)) ^ (1 / n - 1) * Real.sin (n * θ)) θ := by
  have hcos : 0 < Real.cos (n * θ) := cos_mul_pos_of_mem_Ioo hn hθ0 hθ1
  have hlin : HasDerivAt (fun t : ℝ ↦ n * t) n θ := by
    simpa using (hasDerivAt_id θ).const_mul n
  have hinner : HasDerivAt (fun t : ℝ ↦ Real.cos (n * t)) (-Real.sin (n * θ) * n) θ :=
    (Real.hasDerivAt_cos (n * θ)).comp θ hlin
  have hpow : HasDerivAt (fun t : ℝ ↦ (Real.cos (n * t)) ^ (1 / n))
      (-Real.sin (n * θ) * n * (1 / n) * (Real.cos (n * θ)) ^ (1 / n - 1)) θ :=
    hinner.rpow_const (Or.inl hcos.ne')
  have hfun : sinusoidalSpiralRadius n = fun t ↦ (Real.cos (n * t)) ^ (1 / n) := rfl
  rw [hfun]
  convert hpow using 1
  field_simp [hn.ne']

theorem sinusoidalSpiral_speed_eq {n : ℝ} (hn : 0 < n) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / (2 * n)) :
    Real.sqrt (sinusoidalSpiralRadius n θ ^ 2 +
      (-(Real.cos (n * θ)) ^ (1 / n - 1) * Real.sin (n * θ)) ^ 2) =
      (Real.cos (n * θ)) ^ (1 / n - 1) := by
  have hcos : 0 < Real.cos (n * θ) := cos_mul_pos_of_mem_Ioo hn hθ0 hθ1
  have hbase : 0 ≤ (Real.cos (n * θ)) ^ (1 / n - 1) := Real.rpow_nonneg hcos.le _
  have hsplit : (Real.cos (n * θ)) ^ (1 / n) =
      (Real.cos (n * θ)) ^ (1 / n - 1) * Real.cos (n * θ) := by
    calc (Real.cos (n * θ)) ^ (1 / n)
        = (Real.cos (n * θ)) ^ ((1 / n - 1) + 1) := by ring_nf
      _ = (Real.cos (n * θ)) ^ (1 / n - 1) * (Real.cos (n * θ)) ^ (1 : ℝ) :=
          Real.rpow_add hcos _ _
      _ = (Real.cos (n * θ)) ^ (1 / n - 1) * Real.cos (n * θ) := by rw [Real.rpow_one]
  have hsum : sinusoidalSpiralRadius n θ ^ 2 +
      (-(Real.cos (n * θ)) ^ (1 / n - 1) * Real.sin (n * θ)) ^ 2 =
      ((Real.cos (n * θ)) ^ (1 / n - 1)) ^ 2 := by
    rw [sinusoidalSpiralRadius_def, hsplit]
    calc ((Real.cos (n * θ)) ^ (1 / n - 1) * Real.cos (n * θ)) ^ 2 +
          (-(Real.cos (n * θ)) ^ (1 / n - 1) * Real.sin (n * θ)) ^ 2
        = ((Real.cos (n * θ)) ^ (1 / n - 1)) ^ 2 * (Real.cos (n * θ) ^ 2 + Real.sin (n * θ) ^ 2) :=
          by ring
      _ = ((Real.cos (n * θ)) ^ (1 / n - 1)) ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
      _ = ((Real.cos (n * θ)) ^ (1 / n - 1)) ^ 2 := mul_one _
  rw [hsum, Real.sqrt_sq hbase]

/-- Equivalence between the angular arc-length integral of `r^n = cos(n θ)` on `[Θ₂, Θ₁]` and
`sinusoidalArcLength n R₁ R₂` where `Θ_i = (1 / n) arccos(R_i^n)`. -/
theorem sinusoidalSpiral_arcLength_eq {n R₁ R₂ : ℝ} (hn : 0 < n)
    (hR₁ : 0 ≤ R₁) (hR₁₂ : R₁ ≤ R₂) (hR₂ : R₂ ≤ 1) :
    (∫ θ in (Real.arccos (R₂ ^ n) / n)..(Real.arccos (R₁ ^ n) / n),
      (Real.cos (n * θ)) ^ (1 / n - 1)) = sinusoidalArcLength n R₁ R₂ := by
  set a := Real.arccos (R₂ ^ n) / n
  set b := Real.arccos (R₁ ^ n) / n
  have hR₁n_nonneg : 0 ≤ R₁ ^ n := Real.rpow_nonneg hR₁ n
  have hR₂n_nonneg : 0 ≤ R₂ ^ n := Real.rpow_nonneg (hR₁.trans hR₁₂) n
  have hR₁n_le_R₂n : R₁ ^ n ≤ R₂ ^ n := Real.rpow_le_rpow hR₁ hR₁₂ hn.le
  have hR₂n_le_one : R₂ ^ n ≤ 1 := Real.rpow_le_one (hR₁.trans hR₁₂) hR₂ hn.le
  have ha0 : 0 ≤ a := div_nonneg (Real.arccos_nonneg _) hn.le
  have hab : a ≤ b := div_le_div_of_nonneg_right (Real.arccos_le_arccos hR₁n_le_R₂n) hn.le
  have hb_le : b ≤ Real.pi / (2 * n) := by
    have harc : Real.arccos (R₁ ^ n) ≤ Real.pi / 2 :=
      Real.arccos_le_pi_div_two.mpr hR₁n_nonneg
    calc b = Real.arccos (R₁ ^ n) / n := rfl
      _ ≤ (Real.pi / 2) / n := div_le_div_of_nonneg_right harc hn.le
      _ = Real.pi / (2 * n) := by ring
  have hcont : ContinuousOn (sinusoidalSpiralRadius n) (uIcc a b) := by
    rw [uIcc_of_le hab]
    refine ContinuousOn.rpow_const ?_ (fun _ _ ↦ Or.inr (by positivity))
    exact Real.continuous_cos.comp (continuous_const.mul continuous_id) |>.continuousOn
  have hderiv : ∀ θ ∈ Ioo (min a b) (max a b),
      HasDerivAt (sinusoidalSpiralRadius n)
        (-(Real.cos (n * θ)) ^ (1 / n - 1) * Real.sin (n * θ)) θ := by
    intro θ hθ
    rw [min_eq_left hab, max_eq_right hab] at hθ
    exact sinusoidalSpiral_hasDerivAt hn (ha0.trans_lt hθ.1) (hθ.2.trans_le hb_le)
  have hnonpos : ∀ θ ∈ Ioo (min a b) (max a b),
      -(Real.cos (n * θ)) ^ (1 / n - 1) * Real.sin (n * θ) ≤ 0 := by
    intro θ hθ
    rw [min_eq_left hab, max_eq_right hab] at hθ
    have hθ0 : 0 < θ := ha0.trans_lt hθ.1
    have hθ1 : θ < Real.pi / (2 * n) := hθ.2.trans_le hb_le
    have hcos : 0 ≤ Real.cos (n * θ) := (cos_mul_pos_of_mem_Ioo hn hθ0 hθ1).le
    have hsin : 0 ≤ Real.sin (n * θ) := (sin_mul_pos_of_mem_Ioo hn hθ0 hθ1).le
    have hpow : 0 ≤ (Real.cos (n * θ)) ^ (1 / n - 1) := Real.rpow_nonneg hcos _
    nlinarith
  have hfa : sinusoidalSpiralRadius n a = R₂ := by
    rw [sinusoidalSpiralRadius_def, mul_div_cancel₀ _ hn.ne',
      Real.cos_arccos (by linarith) hR₂n_le_one,
      ← Real.rpow_mul (hR₁.trans hR₁₂), mul_one_div_cancel hn.ne', Real.rpow_one]
  have hfb : sinusoidalSpiralRadius n b = R₁ := by
    rw [sinusoidalSpiralRadius_def, mul_div_cancel₀ _ hn.ne',
      Real.cos_arccos (by linarith) (hR₁n_le_R₂n.trans hR₂n_le_one),
      ← Real.rpow_mul hR₁, mul_one_div_cancel hn.ne', Real.rpow_one]
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (g := fun r ↦ (Real.sqrt (1 - r ^ (2 * n)))⁻¹) hcont hderiv hnonpos
  rw [hfa, hfb, intervalIntegral.integral_symm R₁ R₂] at hsub
  have hsub' : sinusoidalArcLength n R₁ R₂ =
      -∫ x in a..b,
        ((fun r ↦ (Real.sqrt (1 - r ^ (2 * n)))⁻¹) ∘ sinusoidalSpiralRadius n) x *
          (-(Real.cos (n * x)) ^ (1 / n - 1) * Real.sin (n * x)) := by
    rw [sinusoidalArcLength_def]
    linarith
  rw [hsub', ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr_ae ?_
  have hne_b : ∀ᵐ θ ∂volume, θ ≠ b := compl_mem_ae_iff.mpr (measure_singleton b)
  filter_upwards [hne_b] with θ hθb hθmem
  rw [uIoc_of_le hab] at hθmem
  have hθ0 : 0 < θ := ha0.trans_lt hθmem.1
  have hθ1 : θ < Real.pi / (2 * n) := (lt_of_le_of_ne hθmem.2 hθb).trans_le hb_le
  have hcos : 0 < Real.cos (n * θ) := cos_mul_pos_of_mem_Ioo hn hθ0 hθ1
  have hsin : 0 < Real.sin (n * θ) := sin_mul_pos_of_mem_Ioo hn hθ0 hθ1
  have hr2n : sinusoidalSpiralRadius n θ ^ (2 * n) = Real.cos (n * θ) ^ 2 := by
    rw [sinusoidalSpiralRadius_def, ← Real.rpow_mul hcos.le]
    have hexp : (1 / n) * (2 * n) = (2 : ℝ) := by field_simp [hn.ne']
    rw [hexp, Real.rpow_two]
  have hsqrt : Real.sqrt (1 - sinusoidalSpiralRadius n θ ^ (2 * n)) = Real.sin (n * θ) := by
    rw [hr2n, ← Real.sin_sq, Real.sqrt_sq hsin.le]
  simp only [Function.comp_apply, hsqrt]
  field_simp [hsin.ne']

/-- Polar sector area formula for the Lamé curve `|x|^(2n) + |y|^(2n) = 1` on `0 ≤ θ ≤ α`:
`∫ θ in 0..α, (1 / 2) * r_L(θ)^2 = (1 / 2) * ∫ v in 0..tan α, ((1 + v^(2n))^(1/n))⁻¹`. -/
theorem lame_polarSectorArea_eq {n α : ℝ} (hn : 0 < n) (hα0 : 0 ≤ α) (hα1 : α < Real.pi / 2) :
    polarSectorArea (lamePolarRadius n) 0 α =
      (1 / 2) * ∫ v in (0 : ℝ)..Real.tan α, ((1 + v ^ (2 * n)) ^ (1 / n))⁻¹ := by
  rw [polarSectorArea_def, intervalIntegral.integral_const_mul]
  congr 1
  have hcos_pos : ∀ θ ∈ uIcc (0 : ℝ) α, 0 < Real.cos θ := by
    intro θ hθ
    rw [uIcc_of_le hα0] at hθ
    exact Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos, hθ.1], hθ.2.trans_lt hα1⟩
  have hsin_nonneg : ∀ θ ∈ uIcc (0 : ℝ) α, 0 ≤ Real.sin θ := by
    intro θ hθ
    rw [uIcc_of_le hα0] at hθ
    exact Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [Real.pi_pos, hθ.2, hα1])
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) α, HasDerivAt Real.tan (Real.cos θ ^ 2)⁻¹ θ := fun θ hθ ↦ by
    simpa [one_div] using Real.hasDerivAt_tan (hcos_pos θ hθ).ne'
  have hcont_deriv : ContinuousOn (fun θ ↦ (Real.cos θ ^ 2)⁻¹) (uIcc (0 : ℝ) α) := by
    refine ContinuousOn.inv₀ ?_ (fun θ hθ ↦ pow_ne_zero 2 (hcos_pos θ hθ).ne')
    exact (Real.continuous_cos.pow 2).continuousOn
  have hcont_g : ContinuousOn (fun v : ℝ ↦ ((1 + v ^ (2 * n)) ^ (1 / n))⁻¹)
      (Real.tan '' uIcc (0 : ℝ) α) := by
    rintro _ ⟨θ, hθ, rfl⟩
    rw [uIcc_of_le hα0] at hθ
    have htan_nonneg : 0 ≤ Real.tan θ :=
      Real.tan_nonneg_of_nonneg_of_le_pi_div_two hθ.1 (le_trans hθ.2 hα1.le)
    have h1 : 0 < 1 + Real.tan θ ^ (2 * n) := by
      linarith [Real.rpow_nonneg htan_nonneg (2 * n)]
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.inv₀ ?_ (Real.rpow_pos_of_pos h1 _).ne'
    refine ContinuousAt.rpow_const ?_ (Or.inl h1.ne')
    exact continuousAt_const.add (Real.continuousAt_rpow_const _ _ (Or.inr (by positivity)))
  have hsub := intervalIntegral.integral_comp_mul_deriv' hderiv hcont_deriv hcont_g
  rw [Real.tan_zero] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  have hc : 0 < Real.cos θ := hcos_pos θ hθ
  have hs : 0 ≤ Real.sin θ := hsin_nonneg θ hθ
  have htan : 0 ≤ Real.tan θ := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_nonneg hs hc.le
  have h1 : 0 < 1 + Real.tan θ ^ (2 * n) := by linarith [Real.rpow_nonneg htan (2 * n)]
  have h2n : 2 * n ≠ 0 := by positivity
  have hpow_id : |Real.cos θ| ^ (2 * n) + |Real.sin θ| ^ (2 * n) =
      Real.cos θ ^ (2 * n) * (1 + Real.tan θ ^ (2 * n)) := by
    rw [abs_of_pos hc, abs_of_nonneg hs, Real.tan_eq_sin_div_cos,
      Real.div_rpow hs hc.le, mul_add, mul_one, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hc _).ne']
  have hlame_sq : lamePolarRadius n θ ^ 2 =
      ((1 + Real.tan θ ^ (2 * n)) ^ (1 / n))⁻¹ * (Real.cos θ ^ 2)⁻¹ := by
    rw [lamePolarRadius_def, hpow_id,
      Real.mul_rpow (Real.rpow_nonneg hc.le _) h1.le, mul_pow,
      ← Real.rpow_natCast ((Real.cos θ ^ (2 * n)) ^ (-(1 / (2 * n)))),
      ← Real.rpow_natCast ((1 + Real.tan θ ^ (2 * n)) ^ (-(1 / (2 * n)))),
      ← Real.rpow_mul hc.le, ← Real.rpow_mul h1.le]
    have he1 : (2 * n) * -(1 / (2 * n)) = (-1 : ℝ) := by field_simp [h2n]
    have he2 : -(1 / (2 * n)) * (2 : ℕ) = -(1 / n) := by
      push_cast; field_simp [h2n]
    rw [he1, he2, Real.rpow_neg_one, Real.rpow_natCast, inv_pow, Real.rpow_neg h1.le, mul_comm]
  simpa [Function.comp_apply] using hlame_sq

/-- Identification of the planar polar point `(r cos θ, r sin θ)` with the complex number
`r exp(i θ)`. -/
theorem polarPoint_toComplex (r θ : ℝ) :
    (polarPoint r θ 0 : ℂ) + (polarPoint r θ 1 : ℂ) * Complex.I =
      (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  simp only [polarPoint_apply_zero, polarPoint_apply_one, Complex.exp_mul_I]
  push_cast
  ring

private lemma norm_polar_pow_sub_half_sq (n : ℕ) (r θ : ℝ) :
    ‖((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ n - (1 / 2 : ℂ)‖ ^ 2 =
      r ^ n * (r ^ n - Real.cos ((n : ℝ) * θ)) + 1 / 4 := by
  set a : ℝ := r ^ n * Real.cos ((n : ℝ) * θ) - 1 / 2
  set b : ℝ := r ^ n * Real.sin ((n : ℝ) * θ)
  have hpow : ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ n - (1 / 2 : ℂ) =
      (a : ℂ) + (b : ℂ) * Complex.I := by
    rw [mul_pow, ← Complex.exp_nat_mul]
    have harg : (n : ℂ) * ((θ : ℂ) * Complex.I) = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [a, b]
    push_cast
    ring
  rw [hpow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre : ((a : ℂ) + (b : ℂ) * Complex.I).re = a := by simp
  have him : ((a : ℂ) + (b : ℂ) * Complex.I).im = b := by simp
  rw [hre, him]
  calc a * a + b * b
      = (r ^ n) ^ 2 * (Real.cos ((n : ℝ) * θ) ^ 2 + Real.sin ((n : ℝ) * θ) ^ 2) -
          r ^ n * Real.cos ((n : ℝ) * θ) + 1 / 4 := by simp only [a, b]; ring
    _ = (r ^ n) ^ 2 * 1 - r ^ n * Real.cos ((n : ℝ) * θ) + 1 / 4 := by
          rw [Real.cos_sq_add_sin_sq]
    _ = r ^ n * (r ^ n - Real.cos ((n : ℝ) * θ)) + 1 / 4 := by ring

/-- For a positive integer `n`, the complex polynomial lemniscate `|z^n - 1/2| = 1/2` consists
precisely of the points `z = r exp(i θ)` with `r ≥ 0` and `r^n = cos(n θ)`. -/
theorem norm_pow_sub_half_eq_half_iff {n : ℕ} (hn : 0 < n) (z : ℂ) :
    ‖z ^ n - (1 / 2 : ℂ)‖ = 1 / 2 ↔
      ∃ r ≥ (0 : ℝ), ∃ θ : ℝ,
        z = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∧ r ^ n = Real.cos ((n : ℝ) * θ) := by
  constructor
  · intro hnorm
    by_cases hz : z = 0
    · refine ⟨0, le_rfl, Real.pi / (2 * (n : ℝ)), ?_, ?_⟩
      · simp [hz]
      · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        have harg : (n : ℝ) * (Real.pi / (2 * (n : ℝ))) = Real.pi / 2 := by
          field_simp [hn']
        rw [zero_pow hn.ne', harg, Real.cos_pi_div_two]
    · refine ⟨‖z‖, norm_nonneg z, z.arg, (Complex.norm_mul_exp_arg_mul_I z).symm, ?_⟩
      have hsq := norm_polar_pow_sub_half_sq n ‖z‖ z.arg
      rw [Complex.norm_mul_exp_arg_mul_I z, hnorm] at hsq
      have hmul : ‖z‖ ^ n * (‖z‖ ^ n - Real.cos ((n : ℝ) * z.arg)) = 0 := by linarith
      have hrn : ‖z‖ ^ n ≠ 0 := pow_ne_zero n (norm_ne_zero_iff.mpr hz)
      have hsub : ‖z‖ ^ n - Real.cos ((n : ℝ) * z.arg) = 0 :=
        (mul_eq_zero.mp hmul).resolve_left hrn
      linarith
  · rintro ⟨r, _, θ, rfl, hrn⟩
    have hsq := norm_polar_pow_sub_half_sq n r θ
    rw [hrn] at hsq
    have hnonneg : 0 ≤ ‖((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ n - (1 / 2 : ℂ)‖ :=
      norm_nonneg _
    nlinarith

/-- For a positive integer `n` and angle `θ` with `cos(n θ) ≥ 0`, the sinusoidal spiral point
lies on the complex polynomial lemniscate `{z ∈ ℂ | |z^n - 1/2| = 1/2}`. -/
theorem sinusoidalSpiralPoint_mem_polynomialLemniscate {n : ℕ} (hn : 0 < n) {θ : ℝ}
    (hcos : 0 ≤ Real.cos ((n : ℝ) * θ)) :
    ((sinusoidalSpiralPoint n θ 0 : ℂ) + (sinusoidalSpiralPoint n θ 1 : ℂ) * Complex.I) ∈
      (Polynomial.X ^ n - Polynomial.C (1 / 2 : ℂ)).eval ⁻¹' Metric.sphere (0 : ℂ) (1 / 2) := by
  simp only [Set.mem_preimage, Metric.mem_sphere, dist_zero_right, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  rw [norm_pow_sub_half_eq_half_iff hn]
  refine ⟨sinusoidalSpiralRadius n θ, sinusoidalSpiralRadius_nonneg hcos, θ, ?_, ?_⟩
  · rw [sinusoidalSpiralPoint_def, polarPoint_toComplex]
  · have h := sinusoidalSpiralRadius_rpow (Nat.cast_ne_zero.mpr hn.ne') hcos
    rwa [Real.rpow_natCast] at h

/-- Identification of the complex polynomial lemniscate `{z ∈ ℂ | |z^n - 1/2| = 1/2}` with the
sinusoidal spiral `r^n = cos(n θ)` (`cos(n θ) ≥ 0`) for a positive integer `n`. -/
theorem mem_sinusoidal_polynomialLemniscate_iff {n : ℕ} (hn : 0 < n) (z : ℂ) :
    z ∈ (Polynomial.X ^ n - Polynomial.C (1 / 2 : ℂ)).eval ⁻¹' Metric.sphere (0 : ℂ) (1 / 2) ↔
      ∃ θ : ℝ, 0 ≤ Real.cos ((n : ℝ) * θ) ∧
        z = (sinusoidalSpiralPoint n θ 0 : ℂ) + (sinusoidalSpiralPoint n θ 1 : ℂ) * Complex.I := by
  constructor
  · intro hz
    simp only [Set.mem_preimage, Metric.mem_sphere, dist_zero_right, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hz
    rcases (norm_pow_sub_half_eq_half_iff hn z).mp hz with ⟨r, hr, θ, rfl, hrn⟩
    have hcos : 0 ≤ Real.cos ((n : ℝ) * θ) := by
      rw [← hrn]
      exact pow_nonneg hr n
    have hrad : sinusoidalSpiralRadius n θ = r := by
      rw [sinusoidalSpiralRadius_def, ← hrn, ← Real.rpow_natCast, ← Real.rpow_mul hr,
        mul_one_div_cancel (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_one]
    refine ⟨θ, hcos, ?_⟩
    rw [sinusoidalSpiralPoint_def, hrad, polarPoint_toComplex]
  · rintro ⟨θ, hcos, rfl⟩
    exact sinusoidalSpiralPoint_mem_polynomialLemniscate hn hcos

end Papers.arxiv_2601_17358
