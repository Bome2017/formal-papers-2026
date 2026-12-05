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

public import Papers.arxiv_2601_17358.Curves

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Central Force Law for Keplerian Orbits on Lamé Curves

Formalization of Section 6 (Theorem 3 and Remark 1) of Fiedorowicz and Ramalingam
(`arXiv:2601.17358v5`): derivation of Binet's central force equation from Newton's second law and
Keplerian constant areal velocity in `EuclideanSpace ℝ (Fin 2)`, the central force
`F = -C r^(4n - 3) |w|^(2n - 2)` compelling a particle to move in Keplerian motion around the
Lamé curve `|x|^(2n) + |y|^(2n) = 1` for `n > 1`, and the degenerate circular case `n = 1`
compatible with any attractive central force.

## Main declarations

- `Papers.arxiv_2601_17358.binetCentralForce`: Binet's central force expression
  `-m h^2 u^2 (u + u'')` (`\eqref{binet}`).
- `Papers.arxiv_2601_17358.lameInvRadius`: inverse polar radius
  `u(θ) = (|cos θ|^(2n) + |sin θ|^(2n))^(1 / (2n))` of the Lamé curve.
- `Papers.arxiv_2601_17358.hasDerivAt_angle_of_kepler_areal_rate`: derivation of the angular
  velocity law `θ'(t) = h * u(θ t)^2` from Kepler's constant areal-velocity law
  `d/dt (polarSectorArea (lamePolarRadius n) 0 (θ t)) = h / 2`.
- `Papers.arxiv_2601_17358.binet_central_force_from_kepler`: derivation of Binet's central
  force formula and Keplerian constant areal rate `x 0 * x' 1 - x 1 * x' 0 = h` in
  `EuclideanSpace ℝ (Fin 2)` from `θ'(τ) = h * u(θ τ)^2`.
- `Papers.arxiv_2601_17358.lame_orbit_curvature_eq`: orbit curvature identity
  `u(θ) + u''(θ) = (2n - 1) |sin θ cos θ|^(2n - 2) u(θ)^(1 - 4n)` (`\eqref{u+ddu}`).
- `Papers.arxiv_2601_17358.central_force_formula`,
  `Papers.arxiv_2601_17358.central_force_formula_nat`,
  `Papers.arxiv_2601_17358.lame_kepler_newtonian_force_law`,
  `lame_kepler_newtonian_force_law_nat`: Theorem 3 and full Newtonian orbit realization on
  `lameCurveSet n`
  (real `n > 1` and natural `n ≥ 2`).
- `Papers.arxiv_2601_17358.exists_lame_kepler_orbit`,
  `Papers.arxiv_2601_17358.lame_kepler_newtonian_force_law_witness`: local existence of
  Keplerian angular trajectories on Lamé curves and non-degenerate squircle orbit witness.
- `Papers.arxiv_2601_17358.central_force_n1_circular`,
  `Papers.arxiv_2601_17358.circular_orbit_any_attractive_force`: Section 6 Remark 1 on the
  degenerate circular orbit `n = 1` and compatibility with arbitrary attractive central forces.

## Source correspondence

- Sections 1, 5, and 6 (Keplerian constant areal velocity):
  `hasDerivAt_angle_of_kepler_areal_rate`.
- Section 6, Theorem 3 (`\label{central_force_formula}`, `\eqref{binet}`, `\eqref{u+ddu}`):
  `binetCentralForce`, `binet_central_force_from_kepler`, `lameInvRadius`,
  `lame_orbit_curvature_eq`, `central_force_formula`, `central_force_formula_nat`,
  `lame_kepler_newtonian_force_law`, `lame_kepler_newtonian_force_law_nat`.
- Section 6, Remark 1 (`n = 1`): `central_force_n1_circular`,
  `circular_orbit_any_attractive_force`.

## Formalization Notes

None in the declarations of this module (see `ExplicitForceLaws.lean` and `README.md`
(`## Formalization Notes`) for the `n = 5` Remark formula at
`generalized_lemnisquircle_v6.tex`, line 587).
-/

public section

namespace Papers.arxiv_2601_17358

open Real

/-- Binet's central force expression `F = -m h^2 u^2 (u + u'')` (`\eqref{binet}` in
`arXiv:2601.17358v5`). -/
def binetCentralForce (m h u u'' : ℝ) : ℝ :=
  -m * h ^ 2 * u ^ 2 * (u + u'')

theorem binetCentralForce_def (m h u u'' : ℝ) :
    binetCentralForce m h u u'' = -m * h ^ 2 * u ^ 2 * (u + u'') := by
  unfold binetCentralForce; rfl

/-- Inverse polar radius `u(θ) = (|cos θ|^(2n) + |sin θ|^(2n))^(1 / (2n))` of the Lamé curve
`|x|^(2n) + |y|^(2n) = 1`. -/
noncomputable def lameInvRadius (n θ : ℝ) : ℝ :=
  (|Real.cos θ| ^ (2 * n) + |Real.sin θ| ^ (2 * n)) ^ (1 / (2 * n))

theorem lameInvRadius_def (n θ : ℝ) :
    lameInvRadius n θ = (|Real.cos θ| ^ (2 * n) + |Real.sin θ| ^ (2 * n)) ^ (1 / (2 * n)) := by
  unfold lameInvRadius; rfl

theorem lameInvRadius_pos {n : ℝ} (hn : 0 < n) (θ : ℝ) : 0 < lameInvRadius n θ :=
  Real.rpow_pos_of_pos (cos_rpow_add_sin_rpow_pos hn θ) _

theorem lameInvRadius_eq_inv_lamePolarRadius {n : ℝ} (hn : 0 < n) (θ : ℝ) :
    lameInvRadius n θ = (lamePolarRadius n θ)⁻¹ := by
  have hpos := cos_rpow_add_sin_rpow_pos hn θ
  rw [lameInvRadius_def, lamePolarRadius_def, ← Real.rpow_neg hpos.le, neg_neg]

theorem lameInvRadius_rpow_two_mul {n : ℝ} (hn : 0 < n) (θ : ℝ) :
    lameInvRadius n θ ^ (2 * n) = |Real.cos θ| ^ (2 * n) + |Real.sin θ| ^ (2 * n) := by
  have hpos := cos_rpow_add_sin_rpow_pos hn θ
  have h2n : 2 * n ≠ 0 := by positivity
  rw [lameInvRadius_def, ← Real.rpow_mul hpos.le, one_div_mul_cancel h2n, Real.rpow_one]

private lemma hasDerivAt_abs_rpow_two_mul {n : ℝ} (hn : 1 < n) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ (2 * n)) (2 * n * |x| ^ (2 * n - 2) * x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun t : ℝ ↦ |t| ^ (2 * n)) =ᶠ[nhds x] fun t : ℝ ↦ (-t) ^ (2 * n) := by
      filter_upwards [Iio_mem_nhds hx] with t ht
      rw [abs_of_neg ht]
    have hneg : HasDerivAt (fun t : ℝ ↦ -t) (-1) x := (hasDerivAt_id x).neg
    have hpow0 : HasDerivAt (fun y : ℝ ↦ y ^ (2 * n))
        ((2 * n) * (-x) ^ (2 * n - 1)) (-x) :=
      Real.hasDerivAt_rpow_const (Or.inl (neg_ne_zero.mpr hx.ne))
    have hpow := hpow0.comp x hneg
    refine (hpow.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_neg hx]
    have hsplit : (-x) ^ (2 * n - 1) = (-x) ^ (2 * n - 2) * (-x) := by
      calc (-x) ^ (2 * n - 1) = (-x) ^ ((2 * n - 2) + 1) := by ring_nf
        _ = (-x) ^ (2 * n - 2) * (-x) ^ (1 : ℝ) := Real.rpow_add (neg_pos.mpr hx) _ _
        _ = (-x) ^ (2 * n - 2) * (-x) := by rw [Real.rpow_one]
    rw [hsplit]
    ring
  · rw [mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have h0 : |(0 : ℝ)| ^ (2 * n) = 0 := by
      rw [abs_zero, Real.zero_rpow (by positivity)]
    have hslope : (fun t : ℝ ↦ t⁻¹ • (|0 + t| ^ (2 * n) - |(0 : ℝ)| ^ (2 * n))) =
        fun t : ℝ ↦ t⁻¹ * |t| ^ (2 * n) := by
      ext t
      rw [zero_add, h0, sub_zero, smul_eq_mul]
    rw [hslope, tendsto_zero_iff_norm_tendsto_zero]
    have hcont : Continuous (fun t : ℝ ↦ |t| ^ (2 * n - 1)) :=
      continuous_abs.rpow_const (fun _ ↦ Or.inr (by linarith))
    have hlim : Filter.Tendsto (fun t : ℝ ↦ |t| ^ (2 * n - 1)) (nhds 0) (nhds 0) := by
      have h0' : |(0 : ℝ)| ^ (2 * n - 1) = 0 := by
        rw [abs_zero, Real.zero_rpow (by linarith)]
      conv_rhs => rw [← h0']
      exact hcont.continuousAt.tendsto
    refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [norm_mul, norm_inv, Real.norm_eq_abs,
      Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
    have hsplit : |t| ^ (2 * n) = |t| * |t| ^ (2 * n - 1) := by
      calc |t| ^ (2 * n) = |t| ^ ((1 : ℝ) + (2 * n - 1)) := by ring_nf
        _ = |t| ^ (1 : ℝ) * |t| ^ (2 * n - 1) := Real.rpow_add (abs_pos.mpr ht) _ _
        _ = |t| * |t| ^ (2 * n - 1) := by rw [Real.rpow_one]
    rw [hsplit, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr ht), one_mul]
  · have hev : (fun t : ℝ ↦ |t| ^ (2 * n)) =ᶠ[nhds x] fun t : ℝ ↦ t ^ (2 * n) := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      rw [abs_of_pos ht]
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (2 * n)) (2 * n * x ^ (2 * n - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    refine (hpow.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos hx]
    have hsplit : x ^ (2 * n - 1) = x ^ (2 * n - 2) * x := by
      calc x ^ (2 * n - 1) = x ^ ((2 * n - 2) + 1) := by ring_nf
        _ = x ^ (2 * n - 2) * x ^ (1 : ℝ) := Real.rpow_add hx _ _
        _ = x ^ (2 * n - 2) * x := by rw [Real.rpow_one]
    rw [hsplit]
    ring

private lemma hasDerivAt_abs_rpow_mul_self {n : ℝ} (hn : 1 < n) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ (2 * n - 2) * t) ((2 * n - 1) * |x| ^ (2 * n - 2)) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun t : ℝ ↦ |t| ^ (2 * n - 2) * t) =ᶠ[nhds x]
        fun t : ℝ ↦ -((-t) ^ (2 * n - 1)) := by
      filter_upwards [Iio_mem_nhds hx] with t ht
      rw [abs_of_neg ht]
      have hsplit : (-t) ^ (2 * n - 1) = (-t) ^ (2 * n - 2) * (-t) := by
        calc (-t) ^ (2 * n - 1) = (-t) ^ ((2 * n - 2) + 1) := by ring_nf
          _ = (-t) ^ (2 * n - 2) * (-t) ^ (1 : ℝ) := Real.rpow_add (neg_pos.mpr ht) _ _
          _ = (-t) ^ (2 * n - 2) * (-t) := by rw [Real.rpow_one]
      rw [hsplit]
      ring
    have hneg : HasDerivAt (fun t : ℝ ↦ -t) (-1) x := (hasDerivAt_id x).neg
    have hpow0 : HasDerivAt (fun y : ℝ ↦ y ^ (2 * n - 1))
        ((2 * n - 1) * (-x) ^ (2 * n - 1 - 1)) (-x) :=
      Real.hasDerivAt_rpow_const (Or.inl (neg_ne_zero.mpr hx.ne))
    have hpow := (hpow0.comp x hneg).neg
    refine (hpow.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_neg hx]
    have hexp : (2 * n - 1) - 1 = 2 * n - 2 := by ring
    rw [hexp]
    ring
  · rw [abs_zero, Real.zero_rpow (by linarith), mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have h0 : |(0 : ℝ)| ^ (2 * n - 2) * 0 = 0 := mul_zero _
    have hslope : (fun t : ℝ ↦ t⁻¹ • (|0 + t| ^ (2 * n - 2) * (0 + t) -
          |(0 : ℝ)| ^ (2 * n - 2) * 0)) =
        fun t : ℝ ↦ t⁻¹ * (|t| ^ (2 * n - 2) * t) := by
      ext t
      rw [zero_add, h0, sub_zero, smul_eq_mul]
    rw [hslope]
    have hcont : Continuous (fun t : ℝ ↦ |t| ^ (2 * n - 2)) :=
      continuous_abs.rpow_const (fun _ ↦ Or.inr (by linarith))
    have hlim : Filter.Tendsto (fun t : ℝ ↦ |t| ^ (2 * n - 2)) (nhds 0) (nhds 0) := by
      have h0' : |(0 : ℝ)| ^ (2 * n - 2) = 0 := by
        rw [abs_zero, Real.zero_rpow (by linarith)]
      conv_rhs => rw [← h0']
      exact hcont.continuousAt.tendsto
    refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    calc |t| ^ (2 * n - 2) = 1 * |t| ^ (2 * n - 2) := (one_mul _).symm
      _ = (t⁻¹ * t) * |t| ^ (2 * n - 2) := by rw [inv_mul_cancel₀ ht]
      _ = t⁻¹ * (|t| ^ (2 * n - 2) * t) := by ring
  · have hev : (fun t : ℝ ↦ |t| ^ (2 * n - 2) * t) =ᶠ[nhds x] fun t : ℝ ↦ t ^ (2 * n - 1) := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      rw [abs_of_pos ht]
      have hsplit : t ^ (2 * n - 1) = t ^ (2 * n - 2) * t := by
        calc t ^ (2 * n - 1) = t ^ ((2 * n - 2) + 1) := by ring_nf
          _ = t ^ (2 * n - 2) * t ^ (1 : ℝ) := Real.rpow_add ht _ _
          _ = t ^ (2 * n - 2) * t := by rw [Real.rpow_one]
      rw [hsplit]
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (2 * n - 1))
        ((2 * n - 1) * x ^ (2 * n - 1 - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    refine (hpow.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos hx]
    have hexp : (2 * n - 1) - 1 = 2 * n - 2 := by ring
    rw [hexp]

private lemma hasDerivAt_lameAmp {n : ℝ} (hn : 1 < n) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |Real.cos t| ^ (2 * n) + |Real.sin t| ^ (2 * n))
      (2 * n * (Real.sin θ * Real.cos θ *
        (|Real.sin θ| ^ (2 * n - 2) - |Real.cos θ| ^ (2 * n - 2)))) θ := by
  have hc := (hasDerivAt_abs_rpow_two_mul hn (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)
  have hs := (hasDerivAt_abs_rpow_two_mul hn (Real.sin θ)).comp θ (Real.hasDerivAt_sin θ)
  have hsum : HasDerivAt (fun t : ℝ ↦ |Real.cos t| ^ (2 * n) + |Real.sin t| ^ (2 * n))
      (2 * n * |Real.cos θ| ^ (2 * n - 2) * Real.cos θ * (-Real.sin θ) +
        2 * n * |Real.sin θ| ^ (2 * n - 2) * Real.sin θ * Real.cos θ) θ :=
    hc.add hs
  convert hsum using 1
  ring

private lemma hasDerivAt_deriv_lameAmp {n : ℝ} (hn : 1 < n) (θ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ 2 * n * (Real.sin t * Real.cos t *
        (|Real.sin t| ^ (2 * n - 2) - |Real.cos t| ^ (2 * n - 2))))
      (2 * n * ((2 * n - 1) *
        (|Real.sin θ| ^ (2 * n - 2) * Real.cos θ ^ 2 +
          |Real.cos θ| ^ (2 * n - 2) * Real.sin θ ^ 2) -
        (|Real.cos θ| ^ (2 * n) + |Real.sin θ| ^ (2 * n)))) θ := by
  have hs_term : HasDerivAt
      (fun t : ℝ ↦ (|Real.sin t| ^ (2 * n - 2) * Real.sin t) * Real.cos t)
      (((2 * n - 1) * |Real.sin θ| ^ (2 * n - 2) * Real.cos θ) * Real.cos θ +
        (|Real.sin θ| ^ (2 * n - 2) * Real.sin θ) * (-Real.sin θ)) θ :=
    ((hasDerivAt_abs_rpow_mul_self hn (Real.sin θ)).comp θ (Real.hasDerivAt_sin θ)).mul
      (Real.hasDerivAt_cos θ)
  have hc_term : HasDerivAt
      (fun t : ℝ ↦ (|Real.cos t| ^ (2 * n - 2) * Real.cos t) * Real.sin t)
      (((2 * n - 1) * |Real.cos θ| ^ (2 * n - 2) * (-Real.sin θ)) * Real.sin θ +
        (|Real.cos θ| ^ (2 * n - 2) * Real.cos θ) * Real.cos θ) θ :=
    ((hasDerivAt_abs_rpow_mul_self hn (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)).mul
      (Real.hasDerivAt_sin θ)
  have hdiff : HasDerivAt
      (fun t : ℝ ↦ 2 * n *
        ((|Real.sin t| ^ (2 * n - 2) * Real.sin t) * Real.cos t -
          (|Real.cos t| ^ (2 * n - 2) * Real.cos t) * Real.sin t))
      (2 * n *
        ((((2 * n - 1) * |Real.sin θ| ^ (2 * n - 2) * Real.cos θ) * Real.cos θ +
            (|Real.sin θ| ^ (2 * n - 2) * Real.sin θ) * (-Real.sin θ)) -
          (((2 * n - 1) * |Real.cos θ| ^ (2 * n - 2) * (-Real.sin θ)) * Real.sin θ +
            (|Real.cos θ| ^ (2 * n - 2) * Real.cos θ) * Real.cos θ))) θ :=
    (hs_term.sub hc_term).const_mul (2 * n)
  have hfun : (fun t : ℝ ↦ 2 * n * (Real.sin t * Real.cos t *
        (|Real.sin t| ^ (2 * n - 2) - |Real.cos t| ^ (2 * n - 2)))) =
      fun t : ℝ ↦ 2 * n *
        ((|Real.sin t| ^ (2 * n - 2) * Real.sin t) * Real.cos t -
          (|Real.cos t| ^ (2 * n - 2) * Real.cos t) * Real.sin t) := by
    ext t
    ring
  rw [hfun]
  convert hdiff using 1
  have hsin_pow : |Real.sin θ| ^ (2 * n) = |Real.sin θ| ^ (2 * n - 2) * Real.sin θ ^ 2 := by
    calc |Real.sin θ| ^ (2 * n) = |Real.sin θ| ^ ((2 * n - 2) + 2) := by ring_nf
      _ = |Real.sin θ| ^ (2 * n - 2) * |Real.sin θ| ^ (2 : ℝ) :=
          Real.rpow_add_of_nonneg (abs_nonneg _) (by linarith) zero_le_two
      _ = |Real.sin θ| ^ (2 * n - 2) * Real.sin θ ^ 2 := by
          rw [Real.rpow_two, sq_abs]
  have hcos_pow : |Real.cos θ| ^ (2 * n) = |Real.cos θ| ^ (2 * n - 2) * Real.cos θ ^ 2 := by
    calc |Real.cos θ| ^ (2 * n) = |Real.cos θ| ^ ((2 * n - 2) + 2) := by ring_nf
      _ = |Real.cos θ| ^ (2 * n - 2) * |Real.cos θ| ^ (2 : ℝ) :=
          Real.rpow_add_of_nonneg (abs_nonneg _) (by linarith) zero_le_two
      _ = |Real.cos θ| ^ (2 * n - 2) * Real.cos θ ^ 2 := by
          rw [Real.rpow_two, sq_abs]
  rw [hsin_pow, hcos_pow]
  ring

/-- First derivative of `u(θ) = lameInvRadius n θ` for `n > 1` (`\eqref{eq:first_deriv}`). -/
theorem hasDerivAt_lameInvRadius {n : ℝ} (hn : 1 < n) (θ : ℝ) :
    HasDerivAt (lameInvRadius n)
      ((lameInvRadius n θ) ^ (1 - 2 * n) *
        (Real.sin θ * Real.cos θ *
          (|Real.sin θ| ^ (2 * n - 2) - |Real.cos θ| ^ (2 * n - 2)))) θ := by
  have hn0 : 0 < n := by linarith
  have h2n : 2 * n ≠ 0 := by positivity
  have hA_pos := cos_rpow_add_sin_rpow_pos hn0 θ
  have hpow : HasDerivAt
      (fun t : ℝ ↦ (|Real.cos t| ^ (2 * n) + |Real.sin t| ^ (2 * n)) ^ (1 / (2 * n)))
      (2 * n * (Real.sin θ * Real.cos θ *
        (|Real.sin θ| ^ (2 * n - 2) - |Real.cos θ| ^ (2 * n - 2))) * (1 / (2 * n)) *
        (|Real.cos θ| ^ (2 * n) + |Real.sin θ| ^ (2 * n)) ^ (1 / (2 * n) - 1)) θ :=
    (hasDerivAt_lameAmp hn θ).rpow_const (Or.inl hA_pos.ne')
  rw [lameInvRadius_def]
  change HasDerivAt
    (fun t : ℝ ↦ (|Real.cos t| ^ (2 * n) + |Real.sin t| ^ (2 * n)) ^ (1 / (2 * n))) _ θ
  convert hpow using 1
  have hu_pow :
      ((|Real.cos θ| ^ (2 * n) + |Real.sin θ| ^ (2 * n)) ^ (1 / (2 * n))) ^ (1 - 2 * n) =
      (|Real.cos θ| ^ (2 * n) + |Real.sin θ| ^ (2 * n)) ^ (1 / (2 * n) - 1) := by
    rw [← Real.rpow_mul hA_pos.le]
    congr 1
    field_simp [h2n]
  rw [hu_pow]
  field_simp [h2n]

private lemma hasDerivAt_deriv_lameInvRadius {n : ℝ} (hn : 1 < n) (θ : ℝ) :
    HasDerivAt (deriv (lameInvRadius n))
      ((1 - 2 * n) * (lameInvRadius n θ) ^ (1 - 2 * n - 1) *
        ((lameInvRadius n θ) ^ (1 - 2 * n) *
          (Real.sin θ * Real.cos θ *
            (|Real.sin θ| ^ (2 * n - 2) - |Real.cos θ| ^ (2 * n - 2)))) *
        (Real.sin θ * Real.cos θ *
          (|Real.sin θ| ^ (2 * n - 2) - |Real.cos θ| ^ (2 * n - 2))) +
        (lameInvRadius n θ) ^ (1 - 2 * n) *
          ((2 * n - 1) *
            (|Real.sin θ| ^ (2 * n - 2) * Real.cos θ ^ 2 +
              |Real.cos θ| ^ (2 * n - 2) * Real.sin θ ^ 2) -
            (|Real.cos θ| ^ (2 * n) + |Real.sin θ| ^ (2 * n)))) θ := by
  have hn0 : 0 < n := by linarith
  have h2n : 2 * n ≠ 0 := by positivity
  set A : ℝ := |Real.cos θ| ^ (2 * n) + |Real.sin θ| ^ (2 * n)
  set B : ℝ := |Real.sin θ| ^ (2 * n - 2) - |Real.cos θ| ^ (2 * n - 2)
  set w : ℝ := Real.sin θ * Real.cos θ
  have hderiv_fn : deriv (lameInvRadius n) = fun t : ℝ ↦
      (lameInvRadius n t) ^ (1 - 2 * n) *
        (Real.sin t * Real.cos t *
          (|Real.sin t| ^ (2 * n - 2) - |Real.cos t| ^ (2 * n - 2))) := by
    ext t
    exact (hasDerivAt_lameInvRadius hn t).deriv
  have hu1_deriv : HasDerivAt (fun t : ℝ ↦ (lameInvRadius n t) ^ (1 - 2 * n))
      ((1 - 2 * n) * (lameInvRadius n θ) ^ (1 - 2 * n - 1) *
        ((lameInvRadius n θ) ^ (1 - 2 * n) * (w * B))) θ := by
    have hp : HasDerivAt (fun t : ℝ ↦ (lameInvRadius n t) ^ (1 - 2 * n))
        ((lameInvRadius n θ) ^ (1 - 2 * n) * (w * B) * (1 - 2 * n) *
          (lameInvRadius n θ) ^ (1 - 2 * n - 1)) θ :=
      (hasDerivAt_lameInvRadius hn θ).rpow_const (Or.inl (lameInvRadius_pos hn0 θ).ne')
    convert hp using 1
    ring
  have hB_deriv : HasDerivAt
      (fun t : ℝ ↦ Real.sin t * Real.cos t *
        (|Real.sin t| ^ (2 * n - 2) - |Real.cos t| ^ (2 * n - 2)))
      ((2 * n - 1) *
        (|Real.sin θ| ^ (2 * n - 2) * Real.cos θ ^ 2 +
          |Real.cos θ| ^ (2 * n - 2) * Real.sin θ ^ 2) - A) θ := by
    have hmul := hasDerivAt_deriv_lameAmp hn θ
    have hdiv := hmul.div_const (2 * n)
    have hfn : (fun t : ℝ ↦ Real.sin t * Real.cos t *
          (|Real.sin t| ^ (2 * n - 2) - |Real.cos t| ^ (2 * n - 2))) =
        fun t : ℝ ↦ (2 * n * (Real.sin t * Real.cos t *
          (|Real.sin t| ^ (2 * n - 2) - |Real.cos t| ^ (2 * n - 2)))) / (2 * n) := by
      ext t
      field_simp [h2n]
    rw [hfn]
    convert hdiv using 1
    dsimp [A]
    field_simp [h2n]
  have hu2_deriv : HasDerivAt
      (fun t : ℝ ↦ (lameInvRadius n t) ^ (1 - 2 * n) *
        (Real.sin t * Real.cos t *
          (|Real.sin t| ^ (2 * n - 2) - |Real.cos t| ^ (2 * n - 2))))
      ((1 - 2 * n) * (lameInvRadius n θ) ^ (1 - 2 * n - 1) *
        ((lameInvRadius n θ) ^ (1 - 2 * n) * (w * B)) * (w * B) +
        (lameInvRadius n θ) ^ (1 - 2 * n) *
          ((2 * n - 1) *
            (|Real.sin θ| ^ (2 * n - 2) * Real.cos θ ^ 2 +
              |Real.cos θ| ^ (2 * n - 2) * Real.sin θ ^ 2) - A)) θ :=
    hu1_deriv.mul hB_deriv
  rw [hderiv_fn]
  exact hu2_deriv

/-- Second derivative of `u(θ) = lameInvRadius n θ` and orbit curvature identity
`u(θ) + u''(θ) = (2n - 1) |sin θ cos θ|^(2n - 2) u(θ)^(1 - 4n)` (`\eqref{u+ddu}`). -/
theorem lame_orbit_curvature_eq {n : ℝ} (hn : 1 < n) (θ : ℝ) :
    lameInvRadius n θ + deriv (deriv (lameInvRadius n)) θ =
      (2 * n - 1) * |Real.sin θ * Real.cos θ| ^ (2 * n - 2) *
        (lameInvRadius n θ) ^ (1 - 4 * n) := by
  have hn0 : 0 < n := by linarith
  have h2n : 2 * n ≠ 0 := by positivity
  have hA_pos := cos_rpow_add_sin_rpow_pos hn0 θ
  set A : ℝ := |Real.cos θ| ^ (2 * n) + |Real.sin θ| ^ (2 * n)
  set B : ℝ := |Real.sin θ| ^ (2 * n - 2) - |Real.cos θ| ^ (2 * n - 2)
  set w : ℝ := Real.sin θ * Real.cos θ
  rw [(hasDerivAt_deriv_lameInvRadius hn θ).deriv]
  have hu_pos : 0 < lameInvRadius n θ := lameInvRadius_pos hn0 θ
  have hu_pow_alg : (lameInvRadius n θ) ^ (1 - 2 * n - 1) * (lameInvRadius n θ) ^ (1 - 2 * n) =
      (lameInvRadius n θ) ^ (1 - 4 * n) := by
    rw [← Real.rpow_add hu_pos]
    congr 1
    ring
  have hu_first_alg : lameInvRadius n θ =
      (lameInvRadius n θ) ^ (1 - 4 * n) * ((lameInvRadius n θ) ^ (2 * n)) ^ 2 := by
    calc lameInvRadius n θ = (lameInvRadius n θ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ = (lameInvRadius n θ) ^ ((1 - 4 * n) + (2 * n) * (2 : ℕ)) := by
            congr 1
            push_cast
            ring
      _ = (lameInvRadius n θ) ^ (1 - 4 * n) *
            (lameInvRadius n θ) ^ ((2 * n) * (2 : ℕ)) := Real.rpow_add hu_pos _ _
      _ = (lameInvRadius n θ) ^ (1 - 4 * n) * ((lameInvRadius n θ) ^ (2 * n)) ^ 2 := by
            rw [Real.rpow_mul hu_pos.le, Real.rpow_natCast]
  have hu_second_alg : (lameInvRadius n θ) ^ (1 - 2 * n) =
      (lameInvRadius n θ) ^ (1 - 4 * n) * (lameInvRadius n θ) ^ (2 * n) := by
    rw [← Real.rpow_add hu_pos]
    congr 1
    ring
  have hu_2n : (lameInvRadius n θ) ^ (2 * n) = A := lameInvRadius_rpow_two_mul hn0 θ
  have hw_abs : |w| ^ (2 * n - 2) = |Real.sin θ| ^ (2 * n - 2) * |Real.cos θ| ^ (2 * n - 2) := by
    dsimp [w]
    rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  have hsin_pow : |Real.sin θ| ^ (2 * n) = |Real.sin θ| ^ (2 * n - 2) * Real.sin θ ^ 2 := by
    calc |Real.sin θ| ^ (2 * n) = |Real.sin θ| ^ ((2 * n - 2) + 2) := by ring_nf
      _ = |Real.sin θ| ^ (2 * n - 2) * |Real.sin θ| ^ (2 : ℝ) :=
          Real.rpow_add_of_nonneg (abs_nonneg _) (by linarith) zero_le_two
      _ = |Real.sin θ| ^ (2 * n - 2) * Real.sin θ ^ 2 := by
          rw [Real.rpow_two, sq_abs]
  have hcos_pow : |Real.cos θ| ^ (2 * n) = |Real.cos θ| ^ (2 * n - 2) * Real.cos θ ^ 2 := by
    calc |Real.cos θ| ^ (2 * n) = |Real.cos θ| ^ ((2 * n - 2) + 2) := by ring_nf
      _ = |Real.cos θ| ^ (2 * n - 2) * |Real.cos θ| ^ (2 : ℝ) :=
          Real.rpow_add_of_nonneg (abs_nonneg _) (by linarith) zero_le_two
      _ = |Real.cos θ| ^ (2 * n - 2) * Real.cos θ ^ 2 := by
          rw [Real.rpow_two, sq_abs]
  have hsin_sq2 : (|Real.sin θ| ^ (2 * n - 2)) ^ 2 * Real.sin θ ^ 2 =
      |Real.sin θ| ^ (2 * n) * |Real.sin θ| ^ (2 * n - 2) := by
    rw [hsin_pow]
    ring
  have hcos_sq2 : (|Real.cos θ| ^ (2 * n - 2)) ^ 2 * Real.cos θ ^ 2 =
      |Real.cos θ| ^ (2 * n) * |Real.cos θ| ^ (2 * n - 2) := by
    rw [hcos_pow]
    ring
  have hpy : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have halg : A ^ 2 + (1 - 2 * n) * (w * B) ^ 2 +
      A * ((2 * n - 1) *
        (|Real.sin θ| ^ (2 * n - 2) * Real.cos θ ^ 2 +
          |Real.cos θ| ^ (2 * n - 2) * Real.sin θ ^ 2) - A) =
      (2 * n - 1) * (|Real.sin θ| ^ (2 * n - 2) * |Real.cos θ| ^ (2 * n - 2)) := by
    have h1 : (w * B) ^ 2 =
        Real.cos θ ^ 2 * ((|Real.sin θ| ^ (2 * n - 2)) ^ 2 * Real.sin θ ^ 2) +
        Real.sin θ ^ 2 * ((|Real.cos θ| ^ (2 * n - 2)) ^ 2 * Real.cos θ ^ 2) -
        2 * (Real.sin θ ^ 2 * Real.cos θ ^ 2) *
          (|Real.sin θ| ^ (2 * n - 2) * |Real.cos θ| ^ (2 * n - 2)) := by
      dsimp [w, B]
      ring
    rw [h1, hsin_sq2, hcos_sq2]
    dsimp [A]
    rw [hsin_pow, hcos_pow]
    have hpy2 : (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 = 1 := by rw [hpy, one_pow]
    calc (|Real.cos θ| ^ (2 * n - 2) * Real.cos θ ^ 2 +
            |Real.sin θ| ^ (2 * n - 2) * Real.sin θ ^ 2) ^ 2 +
          (1 - 2 * n) *
            (Real.cos θ ^ 2 *
                (|Real.sin θ| ^ (2 * n - 2) * Real.sin θ ^ 2 * |Real.sin θ| ^ (2 * n - 2)) +
              Real.sin θ ^ 2 *
                (|Real.cos θ| ^ (2 * n - 2) * Real.cos θ ^ 2 * |Real.cos θ| ^ (2 * n - 2)) -
              2 * (Real.sin θ ^ 2 * Real.cos θ ^ 2) *
                (|Real.sin θ| ^ (2 * n - 2) * |Real.cos θ| ^ (2 * n - 2))) +
          (|Real.cos θ| ^ (2 * n - 2) * Real.cos θ ^ 2 +
            |Real.sin θ| ^ (2 * n - 2) * Real.sin θ ^ 2) *
            ((2 * n - 1) *
              (|Real.sin θ| ^ (2 * n - 2) * Real.cos θ ^ 2 +
                |Real.cos θ| ^ (2 * n - 2) * Real.sin θ ^ 2) -
              (|Real.cos θ| ^ (2 * n - 2) * Real.cos θ ^ 2 +
                |Real.sin θ| ^ (2 * n - 2) * Real.sin θ ^ 2))
        = (2 * n - 1) * (|Real.sin θ| ^ (2 * n - 2) * |Real.cos θ| ^ (2 * n - 2)) *
            (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 := by ring
      _ = (2 * n - 1) * (|Real.sin θ| ^ (2 * n - 2) * |Real.cos θ| ^ (2 * n - 2)) * 1 := by
          rw [hpy2]
      _ = (2 * n - 1) * (|Real.sin θ| ^ (2 * n - 2) * |Real.cos θ| ^ (2 * n - 2)) := mul_one _
  calc lameInvRadius n θ +
        ((1 - 2 * n) * (lameInvRadius n θ) ^ (1 - 2 * n - 1) *
          ((lameInvRadius n θ) ^ (1 - 2 * n) * (w * B)) * (w * B) +
          (lameInvRadius n θ) ^ (1 - 2 * n) *
            ((2 * n - 1) *
              (|Real.sin θ| ^ (2 * n - 2) * Real.cos θ ^ 2 +
                |Real.cos θ| ^ (2 * n - 2) * Real.sin θ ^ 2) - A))
      = (lameInvRadius n θ) ^ (1 - 4 * n) *
          (((lameInvRadius n θ) ^ (2 * n)) ^ 2 + (1 - 2 * n) * (w * B) ^ 2 +
            (lameInvRadius n θ) ^ (2 * n) *
              ((2 * n - 1) *
                (|Real.sin θ| ^ (2 * n - 2) * Real.cos θ ^ 2 +
                  |Real.cos θ| ^ (2 * n - 2) * Real.sin θ ^ 2) - A)) := by
          conv_lhs =>
            arg 1
            rw [hu_first_alg]
          rw [show (1 - 2 * n) * (lameInvRadius n θ) ^ (1 - 2 * n - 1) *
                ((lameInvRadius n θ) ^ (1 - 2 * n) * (w * B)) * (w * B) =
              (1 - 2 * n) * ((lameInvRadius n θ) ^ (1 - 2 * n - 1) *
                (lameInvRadius n θ) ^ (1 - 2 * n)) * (w * B) ^ 2 by ring,
            hu_pow_alg, hu_second_alg]
          ring
    _ = (lameInvRadius n θ) ^ (1 - 4 * n) *
          ((2 * n - 1) * |w| ^ (2 * n - 2)) := by
          rw [hu_2n, halg, hw_abs]
    _ = (2 * n - 1) * |w| ^ (2 * n - 2) * (lameInvRadius n θ) ^ (1 - 4 * n) := by
          ring

/-- Theorem 3: for `n > 1`, a particle in Keplerian motion
around the Lamé curve `|x|^(2n) + |y|^(2n) = 1` experiences the central force
`F = -C r^(4n - 3) |w|^(2n - 2)` where `C = (2n - 1) m h^2` and
`w = sin θ cos θ = (1 / 2) sin(2 θ)`. -/
theorem central_force_formula {n m h : ℝ} (hn : 1 < n) (θ : ℝ) :
    binetCentralForce m h (lameInvRadius n θ) (deriv (deriv (lameInvRadius n)) θ) =
      -((2 * n - 1) * m * h ^ 2) * (lamePolarRadius n θ) ^ (4 * n - 3) *
        |Real.sin θ * Real.cos θ| ^ (2 * n - 2) := by
  have hn0 : 0 < n := by linarith
  have hu_pos : 0 < lameInvRadius n θ := lameInvRadius_pos hn0 θ
  have hr_pos : 0 < lamePolarRadius n θ := lamePolarRadius_pos hn0 θ
  have hr_inv : lamePolarRadius n θ = (lameInvRadius n θ)⁻¹ := by
    rw [lameInvRadius_eq_inv_lamePolarRadius hn0 θ, inv_inv]
  have hu_pow : (lameInvRadius n θ) ^ (2 : ℝ) * (lameInvRadius n θ) ^ (1 - 4 * n) =
      (lamePolarRadius n θ) ^ (4 * n - 3) := by
    rw [← Real.rpow_add hu_pos, hr_inv, Real.inv_rpow hu_pos.le, ← Real.rpow_neg hu_pos.le]
    congr 1
    ring
  rw [binetCentralForce_def, lame_orbit_curvature_eq hn θ, ← Real.rpow_two (lameInvRadius n θ)]
  calc -m * h ^ 2 * (lameInvRadius n θ) ^ (2 : ℝ) *
        ((2 * n - 1) * |Real.sin θ * Real.cos θ| ^ (2 * n - 2) *
          (lameInvRadius n θ) ^ (1 - 4 * n))
      = -((2 * n - 1) * m * h ^ 2) *
          ((lameInvRadius n θ) ^ (2 : ℝ) * (lameInvRadius n θ) ^ (1 - 4 * n)) *
          |Real.sin θ * Real.cos θ| ^ (2 * n - 2) := by ring
    _ = -((2 * n - 1) * m * h ^ 2) * (lamePolarRadius n θ) ^ (4 * n - 3) *
          |Real.sin θ * Real.cos θ| ^ (2 * n - 2) := by rw [hu_pow]

/-- Natural-number specialization of Theorem 3: for
`n ∈ ℕ` with `2 ≤ n`, `2 n - 2` is even so `|w|^(2n - 2) = w^(2n - 2)` and
`F = -C r^(4n - 3) w^(2n - 2)`. -/
theorem central_force_formula_nat {n : ℕ} (hn : 2 ≤ n) (m h θ : ℝ) :
    binetCentralForce m h (lameInvRadius n θ) (deriv (deriv (lameInvRadius n)) θ) =
      -((2 * (n : ℝ) - 1) * m * h ^ 2) * (lamePolarRadius n θ) ^ (4 * (n : ℝ) - 3) *
        (Real.sin θ * Real.cos θ) ^ (2 * n - 2) := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le one_lt_two hn)
  have hev : Even (2 * n - 2) := ⟨n - 1, by omega⟩
  have hexp : (2 * (n : ℝ) - 2) = ((2 * n - 2 : ℕ) : ℝ) := by
    have h2n : 2 ≤ 2 * n := by omega
    rw [Nat.cast_sub h2n]
    push_cast
    ring
  rw [central_force_formula hn1 θ, hexp, Real.rpow_natCast, hev.pow_abs]

/-- Section 6 Remark 1 (`n = 1` degenerate circular orbit): for `n = 1`, the Lamé curve
`x^2 + y^2 = 1` is the unit circle (`r(θ) = 1`, `u(θ) = 1`), compatible with constant
attractive central force `F = -m h^2`. -/
theorem central_force_n1_circular (m h θ : ℝ) :
    lamePolarRadius 1 θ = 1 ∧ lameInvRadius 1 θ = 1 ∧
      binetCentralForce m h (lameInvRadius 1 θ) (deriv (deriv (lameInvRadius 1)) θ) =
        -m * h ^ 2 := by
  have h1 : ∀ t : ℝ, |Real.cos t| ^ (2 * (1 : ℝ)) + |Real.sin t| ^ (2 * (1 : ℝ)) = 1 := fun t ↦ by
    have hexp : 2 * (1 : ℝ) = (2 : ℕ) := by norm_num
    rw [hexp, Real.rpow_natCast, Real.rpow_natCast, sq_abs, sq_abs, Real.cos_sq_add_sin_sq]
  have hr : ∀ t : ℝ, lamePolarRadius 1 t = 1 := fun t ↦ by
    rw [lamePolarRadius_def, h1 t, Real.one_rpow]
  have hu : ∀ t : ℝ, lameInvRadius 1 t = 1 := fun t ↦ by
    rw [lameInvRadius_def, h1 t, Real.one_rpow]
  have hu_eq : lameInvRadius 1 = fun _ : ℝ ↦ (1 : ℝ) := funext hu
  have hd1 : deriv (lameInvRadius 1) = fun _ : ℝ ↦ (0 : ℝ) := by
    rw [hu_eq]
    ext t
    simp
  have hd2 : deriv (deriv (lameInvRadius 1)) θ = 0 := by
    rw [hd1]
    simp
  refine ⟨hr θ, hu θ, ?_⟩
  rw [binetCentralForce_def, hu θ, hd2]
  ring

private noncomputable def basisE0 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 0]

private noncomputable def basisE1 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, 1]

private noncomputable def polarThetaVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  -Real.sin θ • basisE0 + Real.cos θ • basisE1

private lemma polarPoint_eq_smul (r θ : ℝ) :
    polarPoint r θ = r • (Real.cos θ • basisE0 + Real.sin θ • basisE1) := by
  ext i
  fin_cases i <;> simp [polarPoint_apply_zero, polarPoint_apply_one, basisE0, basisE1]

private lemma polarPoint_one_eq (θ : ℝ) :
    polarPoint 1 θ = Real.cos θ • basisE0 + Real.sin θ • basisE1 := by
  simpa using polarPoint_eq_smul 1 θ

private lemma hasDerivAt_polarUnit (θ : ℝ) :
    HasDerivAt (polarPoint 1) (polarThetaVec θ) θ := by
  have hfun : polarPoint 1 = fun t : ℝ ↦ Real.cos t • basisE0 + Real.sin t • basisE1 :=
    funext polarPoint_one_eq
  rw [hfun]
  exact ((Real.hasDerivAt_cos θ).smul_const basisE0).add
    ((Real.hasDerivAt_sin θ).smul_const basisE1)

private lemma hasDerivAt_polarThetaVec (θ : ℝ) :
    HasDerivAt polarThetaVec (-(polarPoint 1 θ)) θ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -Real.sin t • basisE0) ((-Real.cos θ) • basisE0) θ := by
    have hfun : (fun t : ℝ ↦ -Real.sin t • basisE0) = fun t : ℝ ↦ (-Real.sin t) • basisE0 :=
      funext fun t ↦ by simp
    rw [hfun]
    exact (Real.hasDerivAt_sin θ).neg.smul_const basisE0
  have hd := h1.add ((Real.hasDerivAt_cos θ).smul_const basisE1)
  refine hd.congr_deriv ?_
  ext i
  fin_cases i <;> simp [polarPoint_apply_zero, polarPoint_apply_one, basisE0, basisE1]

/-- Keplerian constant areal-velocity law on the Lamé curve `|x|^(2n) + |y|^(2n) = 1`:
if `θ` is differentiable at `t` and the swept polar sector area
`τ ↦ polarSectorArea (lamePolarRadius n) 0 (θ τ)` has derivative `h / 2` at `t`, then the polar
angle satisfies `θ'(t) = h * lameInvRadius n (θ t)^2`. -/
theorem hasDerivAt_angle_of_kepler_areal_rate {n h t : ℝ} (hn : 0 < n) {θ : ℝ → ℝ}
    (hθ_diff : DifferentiableAt ℝ θ t)
    (hkepler : HasDerivAt (fun τ : ℝ ↦ polarSectorArea (lamePolarRadius n) 0 (θ τ)) (h / 2) t) :
    HasDerivAt θ (h * lameInvRadius n (θ t) ^ 2) t := by
  have h2n_nonneg : 0 ≤ 2 * n := by positivity
  have hr_cont : Continuous (lamePolarRadius n) := by
    have hfun : lamePolarRadius n =
        fun s : ℝ ↦ (|Real.cos s| ^ (2 * n) + |Real.sin s| ^ (2 * n)) ^ (-(1 / (2 * n))) :=
      funext fun s ↦ lamePolarRadius_def n s
    rw [hfun]
    refine Continuous.rpow_const ?_ (fun s ↦ Or.inl (cos_rpow_add_sin_rpow_pos hn s).ne')
    exact (Real.continuous_cos.abs.rpow_const (fun _ ↦ Or.inr h2n_nonneg)).add
      (Real.continuous_sin.abs.rpow_const (fun _ ↦ Or.inr h2n_nonneg))
  have hf_cont : Continuous (fun φ : ℝ ↦ (1 / 2 : ℝ) * lamePolarRadius n φ ^ 2) :=
    continuous_const.mul (hr_cont.pow 2)
  have hA_eq : (fun φ : ℝ ↦ polarSectorArea (lamePolarRadius n) 0 φ) =
      fun φ : ℝ ↦ ∫ s in (0 : ℝ)..φ, (1 / 2 : ℝ) * lamePolarRadius n s ^ 2 :=
    funext fun φ ↦ polarSectorArea_def (lamePolarRadius n) 0 φ
  have hA : HasDerivAt (fun φ : ℝ ↦ polarSectorArea (lamePolarRadius n) 0 φ)
      ((1 / 2 : ℝ) * lamePolarRadius n (θ t) ^ 2) (θ t) := by
    rw [hA_eq]
    exact intervalIntegral.integral_hasDerivAt_right
      (hf_cont.intervalIntegrable 0 (θ t))
      (hf_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds (θ t)))
      hf_cont.continuousAt
  have hcomp : HasDerivAt (fun τ : ℝ ↦ polarSectorArea (lamePolarRadius n) 0 (θ τ))
      (((1 / 2 : ℝ) * lamePolarRadius n (θ t) ^ 2) * deriv θ t) t :=
    hA.comp t hθ_diff.hasDerivAt
  have heq : ((1 / 2 : ℝ) * lamePolarRadius n (θ t) ^ 2) * deriv θ t = h / 2 :=
    hcomp.unique hkepler
  have hr_ne : lamePolarRadius n (θ t) ≠ 0 := (lamePolarRadius_pos hn (θ t)).ne'
  have hderiv : deriv θ t = h * lameInvRadius n (θ t) ^ 2 := by
    rw [lameInvRadius_eq_inv_lamePolarRadius hn (θ t), inv_pow]
    have hmul : lamePolarRadius n (θ t) ^ 2 * deriv θ t = h := by linarith
    have hr2_ne : lamePolarRadius n (θ t) ^ 2 ≠ 0 := pow_ne_zero 2 hr_ne
    calc deriv θ t = (lamePolarRadius n (θ t) ^ 2 * deriv θ t) * (lamePolarRadius n (θ t) ^ 2)⁻¹ :=
          by field_simp [hr2_ne]
      _ = h * (lamePolarRadius n (θ t) ^ 2)⁻¹ := by rw [hmul]
  rw [← hderiv]
  exact hθ_diff.hasDerivAt

/-- Derivation of Binet's central force equation (`\eqref{binet}`) from Newton's second law and
Keplerian constant areal velocity in `EuclideanSpace ℝ (Fin 2)`: if
`x τ = polarPoint (u (θ τ))⁻¹ (θ τ)` satisfies the Keplerian angular-velocity law
`θ'(τ) = h * u(θ τ)^2` near `t`, then `x 0 * x' 1 - x 1 * x' 0 = h` at `t` and
`m • deriv (deriv x) t = binetCentralForce m h (u (θ t)) u'' • polarPoint 1 (θ t)`. -/
theorem binet_central_force_from_kepler {u θ : ℝ → ℝ} {t m h u'' : ℝ}
    (hθ : ∀ᶠ τ in nhds t, HasDerivAt θ (h * u (θ τ) ^ 2) τ)
    (hu_ne : u (θ t) ≠ 0)
    (hu_diff : ∀ᶠ s in nhds (θ t), DifferentiableAt ℝ u s)
    (hu'' : HasDerivAt (deriv u) u'' (θ t)) :
    let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ polarPoint (u (θ τ))⁻¹ (θ τ)
    (x t 0 * deriv x t 1 - x t 1 * deriv x t 0 = h) ∧
    (m • deriv (deriv x) t = binetCentralForce m h (u (θ t)) u'' • polarPoint 1 (θ t)) := by
  have hθ_t : HasDerivAt θ (h * u (θ t) ^ 2) t := hθ.self_of_nhds
  have hcont_θ : ContinuousAt θ t := hθ_t.continuousAt
  have hu_t_diff : DifferentiableAt ℝ u (θ t) := hu_diff.self_of_nhds
  have hcont_uθ : ContinuousAt (fun τ ↦ u (θ τ)) t := hu_t_diff.continuousAt.comp hcont_θ
  have hu_ne_ev : ∀ᶠ τ in nhds t, u (θ τ) ≠ 0 := hcont_uθ.eventually_ne hu_ne
  have hu_diff_ev : ∀ᶠ τ in nhds t, DifferentiableAt ℝ u (θ τ) := hcont_θ.eventually hu_diff
  have hx_eq : (fun τ : ℝ ↦ polarPoint (u (θ τ))⁻¹ (θ τ)) =
      fun τ ↦ (u (θ τ))⁻¹ • polarPoint 1 (θ τ) := by
    ext τ
    rw [polarPoint_eq_smul, polarPoint_one_eq]
  have hderiv_ev : ∀ᶠ τ in nhds t,
      HasDerivAt (fun τ : ℝ ↦ polarPoint (u (θ τ))⁻¹ (θ τ))
        ((-h * deriv u (θ τ)) • polarPoint 1 (θ τ) +
          (h * u (θ τ)) • polarThetaVec (θ τ)) τ := by
    filter_upwards [hθ, hu_ne_ev, hu_diff_ev] with τ hθτ hneτ hduτ
    have hcomp_u : HasDerivAt (fun s : ℝ ↦ u (θ s)) (deriv u (θ τ) * (h * u (θ τ) ^ 2)) τ :=
      hduτ.hasDerivAt.comp τ hθτ
    have hinv : HasDerivAt (fun s : ℝ ↦ (u (θ s))⁻¹)
        (-(deriv u (θ τ) * (h * u (θ τ) ^ 2)) / u (θ τ) ^ 2) τ :=
      hcomp_u.inv hneτ
    have hr' : -(deriv u (θ τ) * (h * u (θ τ) ^ 2)) / u (θ τ) ^ 2 = -h * deriv u (θ τ) := by
      field_simp [hneτ]
    have he_r : HasDerivAt (fun s : ℝ ↦ polarPoint 1 (θ s))
        ((h * u (θ τ) ^ 2) • polarThetaVec (θ τ)) τ :=
      (hasDerivAt_polarUnit (θ τ)).scomp τ hθτ
    have hsmul := (hinv.smul he_r).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ congrFun hx_eq s)
    refine hsmul.congr_deriv ?_
    rw [add_comm, hr', smul_smul]
    congr 2
    field_simp [hneτ]
  have hderiv_t := hderiv_ev.self_of_nhds
  have hkepler : polarPoint (u (θ t))⁻¹ (θ t) 0 *
        deriv (fun τ : ℝ ↦ polarPoint (u (θ τ))⁻¹ (θ τ)) t 1 -
      polarPoint (u (θ t))⁻¹ (θ t) 1 *
        deriv (fun τ : ℝ ↦ polarPoint (u (θ τ))⁻¹ (θ τ)) t 0 = h := by
    rw [hderiv_t.deriv]
    simp only [polarPoint_apply_zero, polarPoint_apply_one, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, polarThetaVec, basisE0, basisE1, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, one_mul, mul_zero, add_zero, zero_add]
    have hpy : Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ t)
    calc (u (θ t))⁻¹ * Real.cos (θ t) *
          ((-h * deriv u (θ t)) * Real.sin (θ t) + h * u (θ t) * Real.cos (θ t)) -
        (u (θ t))⁻¹ * Real.sin (θ t) *
          ((-h * deriv u (θ t)) * Real.cos (θ t) + h * u (θ t) * -Real.sin (θ t))
        = h * ((u (θ t))⁻¹ * u (θ t)) * (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) := by ring
      _ = h * 1 * 1 := by rw [inv_mul_cancel₀ hu_ne, hpy]
      _ = h := by ring
  have hev_fn : (deriv fun τ : ℝ ↦ polarPoint (u (θ τ))⁻¹ (θ τ)) =ᶠ[nhds t]
      fun τ : ℝ ↦ (-h * deriv u (θ τ)) • polarPoint 1 (θ τ) +
        (h * u (θ τ)) • polarThetaVec (θ τ) := by
    filter_upwards [hderiv_ev] with τ hτ
    exact hτ.deriv
  have hd_u' : HasDerivAt (fun τ : ℝ ↦ -h * deriv u (θ τ))
      (-h * (u'' * (h * u (θ t) ^ 2))) t :=
    (hu''.comp t hθ_t).const_mul (-h)
  have hd_er : HasDerivAt (fun τ : ℝ ↦ polarPoint 1 (θ τ))
      ((h * u (θ t) ^ 2) • polarThetaVec (θ t)) t :=
    (hasDerivAt_polarUnit (θ t)).scomp t hθ_t
  have hd_u : HasDerivAt (fun τ : ℝ ↦ h * u (θ τ))
      (h * (deriv u (θ t) * (h * u (θ t) ^ 2))) t :=
    (hu_t_diff.hasDerivAt.comp t hθ_t).const_mul h
  have hd_eth : HasDerivAt (fun τ : ℝ ↦ polarThetaVec (θ τ))
      ((h * u (θ t) ^ 2) • (-(polarPoint 1 (θ t)))) t :=
    (hasDerivAt_polarThetaVec (θ t)).scomp t hθ_t
  have hd2 := ((hd_u'.smul hd_er).add (hd_u.smul hd_eth)).congr_of_eventuallyEq hev_fn
  refine ⟨hkepler, ?_⟩
  rw [hd2.deriv, binetCentralForce_def]
  ext i
  fin_cases i <;>
    simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.neg_apply, smul_eq_mul] <;>
    ring

/-- Full Newtonian–Keplerian realization of Theorem 3:
for `n > 1`, a particle `x(τ) = lamePoint n (θ τ)` moving along the Lamé curve with Keplerian
angular-velocity law `θ'(τ) = h * lameInvRadius n (θ τ)^2` sweeps constant areal velocity `h`
and satisfies Newton's second law under the central force
`-C r^(4n - 3) |sin θ cos θ|^(2n - 2)` where `C = (2n - 1) m h^2`. -/
theorem lame_kepler_newtonian_force_law {n : ℝ} (hn : 1 < n) {θ : ℝ → ℝ} {t m h : ℝ}
    (hθ : ∀ᶠ τ in nhds t, HasDerivAt θ (h * lameInvRadius n (θ τ) ^ 2) τ) :
    let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ lamePoint n (θ τ)
    x t ∈ lameCurveSet n ∧
    (x t 0 * deriv x t 1 - x t 1 * deriv x t 0 = h) ∧
    (m • deriv (deriv x) t =
      (-((2 * n - 1) * m * h ^ 2) * (lamePolarRadius n (θ t)) ^ (4 * n - 3) *
        |Real.sin (θ t) * Real.cos (θ t)| ^ (2 * n - 2)) • polarPoint 1 (θ t)) := by
  have hn0 : 0 < n := by linarith
  have hx_eq : (fun τ : ℝ ↦ lamePoint n (θ τ)) =
      fun τ ↦ polarPoint (lameInvRadius n (θ τ))⁻¹ (θ τ) := by
    ext τ
    rw [lamePoint_def, lameInvRadius_eq_inv_lamePolarRadius hn0, inv_inv]
  have hu_diff : ∀ᶠ s in nhds (θ t), DifferentiableAt ℝ (lameInvRadius n) s :=
    Filter.Eventually.of_forall fun s ↦ (hasDerivAt_lameInvRadius hn s).differentiableAt
  have hd2_u := hasDerivAt_deriv_lameInvRadius hn (θ t)
  have hbinet := binet_central_force_from_kepler (m := m) hθ
    (lameInvRadius_pos hn0 (θ t)).ne' hu_diff hd2_u
  have hcurv := central_force_formula (m := m) (h := h) hn (θ t)
  rw [← hd2_u.deriv] at hbinet
  refine ⟨lamePoint_mem_lameCurveSet hn0 (θ t), ?_, ?_⟩
  · have h1 := hbinet.1
    rw [← hx_eq] at h1
    exact h1
  · have h2 := hbinet.2
    rw [← hx_eq] at h2
    rw [h2, hcurv]

/-- Natural-number specialization of `lame_kepler_newtonian_force_law` (Theorem 3): for `n ∈ ℕ`
with `2 ≤ n`, `2 n - 2` is even so
`|sin θ cos θ|^(2n - 2) = (sin θ cos θ)^(2n - 2)` in Newton's second law. -/
theorem lame_kepler_newtonian_force_law_nat {n : ℕ} (hn : 2 ≤ n) {θ : ℝ → ℝ} {t m h : ℝ}
    (hθ : ∀ᶠ τ in nhds t, HasDerivAt θ (h * lameInvRadius n (θ τ) ^ 2) τ) :
    let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ lamePoint n (θ τ)
    x t ∈ lameCurveSet n ∧
    (x t 0 * deriv x t 1 - x t 1 * deriv x t 0 = h) ∧
    (m • deriv (deriv x) t =
      (-((2 * (n : ℝ) - 1) * m * h ^ 2) * (lamePolarRadius n (θ t)) ^ (4 * (n : ℝ) - 3) *
        (Real.sin (θ t) * Real.cos (θ t)) ^ (2 * n - 2)) • polarPoint 1 (θ t)) := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le one_lt_two hn)
  have hlaw := lame_kepler_newtonian_force_law (m := m) (h := h) hn1 hθ
  have hev : Even (2 * n - 2) := ⟨n - 1, by omega⟩
  have hexp : (2 * (n : ℝ) - 2) = ((2 * n - 2 : ℕ) : ℝ) := by
    have h2n : 2 ≤ 2 * n := by omega
    rw [Nat.cast_sub h2n]
    push_cast
    ring
  refine ⟨hlaw.1, hlaw.2.1, ?_⟩
  have h2 := hlaw.2.2
  rw [hexp, Real.rpow_natCast, hev.pow_abs] at h2
  exact h2

/-- Section 6 Remark 1 (`n = 1` degenerate circular orbit): any attractive central force
magnitude `F₀ < 0` at any circle radius `R > 0` for a particle of mass `m > 0` is realized by
uniform circular Keplerian motion `x(t) = polarPoint R (ω * t)` with constant specific angular
momentum `h = R^2 * ω` (`ω = √(-F₀ / (m * R))`). -/
theorem circular_orbit_any_attractive_force {m R F₀ : ℝ} (hm : 0 < m) (hR : 0 < R)
    (hF₀ : F₀ < 0) :
    ∃ (ω h : ℝ), 0 < ω ∧ h = R ^ 2 * ω ∧
      let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ polarPoint R (ω * t)
      (∀ t, ‖x t‖ = R) ∧
      (∀ t, x t 0 * deriv x t 1 - x t 1 * deriv x t 0 = h) ∧
      (∀ t, m • deriv (deriv x) t = F₀ • polarPoint 1 (ω * t)) ∧
      binetCentralForce m h R⁻¹ 0 = F₀ := by
  set ω : ℝ := Real.sqrt (-F₀ / (m * R))
  set h : ℝ := R ^ 2 * ω
  have hω_sq : ω ^ 2 = -F₀ / (m * R) := Real.sq_sqrt (div_pos (neg_pos.mpr hF₀) (mul_pos hm hR)).le
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (div_pos (neg_pos.mpr hF₀) (mul_pos hm hR))
  have hx_eq : (fun t : ℝ ↦ polarPoint R (ω * t)) = fun t ↦ R • polarPoint 1 (ω * t) := by
    ext t
    rw [polarPoint_eq_smul, polarPoint_one_eq]
  have hd1 : ∀ t : ℝ, HasDerivAt (fun τ : ℝ ↦ polarPoint R (ω * τ))
      ((R * ω) • polarThetaVec (ω * t)) t := by
    intro t
    have hlin : HasDerivAt (fun τ : ℝ ↦ ω * τ) ω t := by simpa using (hasDerivAt_id t).const_mul ω
    have hcomp := (((hasDerivAt_polarUnit (ω * t)).scomp t hlin).const_smul R).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ congrFun hx_eq τ)
    refine hcomp.congr_deriv ?_
    rw [smul_smul, mul_comm]
  have hd1_fn : (deriv fun τ : ℝ ↦ polarPoint R (ω * τ)) =
      fun t ↦ (R * ω) • polarThetaVec (ω * t) := by
    funext t
    exact (hd1 t).deriv
  have hd2 : ∀ t : ℝ, HasDerivAt (deriv fun τ : ℝ ↦ polarPoint R (ω * τ))
      (-(R * ω ^ 2) • polarPoint 1 (ω * t)) t := by
    intro t
    have hlin : HasDerivAt (fun τ : ℝ ↦ ω * τ) ω t := by simpa using (hasDerivAt_id t).const_mul ω
    have hcomp := ((hasDerivAt_polarThetaVec (ω * t)).scomp t hlin).const_smul (R * ω)
    rw [hd1_fn]
    refine hcomp.congr_deriv ?_
    ext i
    fin_cases i <;>
      simp only [PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul] <;>
      ring
  refine ⟨ω, h, hω_pos, rfl, ?_, ?_, ?_, ?_⟩
  · intro t
    exact norm_polarPoint_of_nonneg hR.le (ω * t)
  · intro t
    rw [(hd1 t).deriv]
    simp only [polarPoint_apply_zero, polarPoint_apply_one, PiLp.smul_apply, smul_eq_mul,
      polarThetaVec, basisE0, basisE1, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, mul_zero, add_zero, zero_add]
    have hpy : Real.cos (ω * t) ^ 2 + Real.sin (ω * t) ^ 2 = 1 := Real.cos_sq_add_sin_sq (ω * t)
    calc R * Real.cos (ω * t) * (R * ω * Real.cos (ω * t)) -
          R * Real.sin (ω * t) * (R * ω * -Real.sin (ω * t))
        = R ^ 2 * ω * (Real.cos (ω * t) ^ 2 + Real.sin (ω * t) ^ 2) := by ring
      _ = h := by rw [hpy, mul_one]
  · intro t
    rw [(hd2 t).deriv, smul_smul]
    congr 1
    rw [mul_neg, hω_sq]
    field_simp [hm.ne', hR.ne']
  · rw [binetCentralForce_def, add_zero]
    dsimp [h]
    rw [mul_pow, ← pow_mul, inv_pow, hω_sq]
    norm_num
    field_simp [hm.ne', hR.ne']

/-- Local existence of a Keplerian angular trajectory `θ` on the Lamé curve
`|x|^(2n) + |y|^(2n) = 1` (`n > 1`) with arbitrary initial angle `θ₀` and constant specific
angular momentum `h`: `θ 0 = θ₀` and `θ'(τ) = h * lameInvRadius n (θ τ)^2` on a neighborhood
of `0`. -/
theorem exists_lame_kepler_orbit {n : ℝ} (hn : 1 < n) (h θ₀ : ℝ) :
    ∃ θ : ℝ → ℝ, θ 0 = θ₀ ∧
      ∀ᶠ τ in nhds (0 : ℝ), HasDerivAt θ (h * lameInvRadius n (θ τ) ^ 2) τ := by
  have hn0 : 0 < n := by linarith
  have hu_cont : Continuous (lameInvRadius n) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_lameInvRadius hn s).continuousAt
  have hr_eq : lamePolarRadius n = fun s ↦ (lameInvRadius n s)⁻¹ := by
    ext s
    rw [lameInvRadius_eq_inv_lamePolarRadius hn0 s, inv_inv]
  have hr_sq_cont : Continuous (fun s : ℝ ↦ lamePolarRadius n s ^ 2) := by
    rw [hr_eq]
    exact (hu_cont.inv₀ fun s ↦ (lameInvRadius_pos hn0 s).ne').pow 2
  let G : ℝ → ℝ := fun φ ↦ ∫ s in (0 : ℝ)..φ, lamePolarRadius n s ^ 2
  have hG : ∀ φ : ℝ, HasStrictDerivAt G (lamePolarRadius n φ ^ 2) φ := fun φ ↦
    intervalIntegral.integral_hasStrictDerivAt_right
      (hr_sq_cont.intervalIntegrable 0 φ)
      (hr_sq_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds φ))
      hr_sq_cont.continuousAt
  have hF := (hG θ₀).hasStrictFDerivAt_equiv (pow_pos (lamePolarRadius_pos hn0 θ₀) 2).ne'
  let e := hF.toOpenPartialHomeomorph G
  have he_coe : (e : ℝ → ℝ) = G := hF.toOpenPartialHomeomorph_coe
  have hθ₀_src : θ₀ ∈ e.source := hF.mem_toOpenPartialHomeomorph_source
  have hGθ₀_tgt : G θ₀ ∈ e.target := hF.image_mem_toOpenPartialHomeomorph_target
  let θ : ℝ → ℝ := fun τ ↦ e.symm (G θ₀ + h * τ)
  refine ⟨θ, ?_, ?_⟩
  · change e.symm (G θ₀ + h * 0) = θ₀
    rw [mul_zero, add_zero, ← congrFun he_coe θ₀]
    exact e.left_inv hθ₀_src
  · have hlin_cont : Continuous (fun τ : ℝ ↦ G θ₀ + h * τ) :=
      continuous_const.add (continuous_const.mul continuous_id)
    have hev_tgt : ∀ᶠ τ in nhds (0 : ℝ), G θ₀ + h * τ ∈ e.target := by
      have h0 : G θ₀ + h * 0 ∈ e.target := by simpa using hGθ₀_tgt
      exact hlin_cont.continuousAt.eventually (e.open_target.mem_nhds h0)
    filter_upwards [hev_tgt] with τ hτ
    have hcont_symm : ContinuousAt e.symm (G θ₀ + h * τ) := e.continuousAt_symm hτ
    have hleft : ∀ᶠ z in nhds (G θ₀ + h * τ), G (e.symm z) = z := by
      filter_upwards [e.open_target.mem_nhds hτ] with z hz
      rw [← congrFun he_coe (e.symm z)]
      exact e.right_inv hz
    have hsymm_deriv :
        HasStrictDerivAt e.symm ((lamePolarRadius n (θ τ) ^ 2)⁻¹) (G θ₀ + h * τ) :=
      HasStrictDerivAt.of_local_left_inverse hcont_symm (hG (θ τ))
        (pow_pos (lamePolarRadius_pos hn0 (θ τ)) 2).ne' hleft
    have hlin_deriv : HasDerivAt (fun s : ℝ ↦ G θ₀ + h * s) h τ := by
      simpa using ((hasDerivAt_id τ).const_mul h).const_add (G θ₀)
    have hcomp : HasDerivAt θ ((lamePolarRadius n (θ τ) ^ 2)⁻¹ * h) τ :=
      hsymm_deriv.hasDerivAt.comp τ hlin_deriv
    refine hcomp.congr_deriv ?_
    rw [← inv_pow, ← lameInvRadius_eq_inv_lamePolarRadius hn0 (θ τ), mul_comm]

/-- Non-degenerate squircle (`n = 2`, `m = 1`, `h = 1`) Keplerian orbit witness at `θ 0 = π / 4`,
confirming non-vacuity of the Keplerian ODE hypothesis, nonzero areal velocity, and nonzero
central acceleration. -/
theorem lame_kepler_newtonian_force_law_witness :
    ∃ θ : ℝ → ℝ, θ 0 = Real.pi / 4 ∧
      (∀ᶠ τ in nhds (0 : ℝ), HasDerivAt θ (1 * lameInvRadius 2 (θ τ) ^ 2) τ) ∧
      let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ lamePoint 2 (θ τ)
      x 0 ∈ lameCurveSet 2 ∧
      (x 0 0 * deriv x 0 1 - x 0 1 * deriv x 0 0 = 1) ∧
      ((1 : ℝ) • deriv (deriv x) 0 =
        (-((2 * (2 : ℝ) - 1) * 1 * 1 ^ 2) *
          (lamePolarRadius 2 (Real.pi / 4)) ^ (4 * (2 : ℝ) - 3) *
          |Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4)| ^ (2 * (2 : ℝ) - 2)) •
        polarPoint 1 (Real.pi / 4)) ∧
      deriv (deriv x) 0 ≠ 0 := by
  obtain ⟨θ, hθ0, hθ⟩ := exists_lame_kepler_orbit (n := 2) (by norm_num) 1 (Real.pi / 4)
  have hlaw := lame_kepler_newtonian_force_law (n := 2) (by norm_num) (t := 0) (m := 1) (h := 1) hθ
  refine ⟨θ, hθ0, hθ, hlaw.1, hlaw.2.1, ?_, ?_⟩
  · simpa [hθ0] using hlaw.2.2
  · have hacc : deriv (deriv (fun τ : ℝ ↦ lamePoint 2 (θ τ))) 0 =
        (-((2 * (2 : ℝ) - 1) * 1 * 1 ^ 2) *
          (lamePolarRadius 2 (Real.pi / 4)) ^ (4 * (2 : ℝ) - 3) *
          |Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4)| ^ (2 * (2 : ℝ) - 2)) •
        polarPoint 1 (Real.pi / 4) := by
      simpa [hθ0] using hlaw.2.2
    rw [hacc]
    have hcoeff_ne :
        -((2 * (2 : ℝ) - 1) * 1 * 1 ^ 2) *
          (lamePolarRadius 2 (Real.pi / 4)) ^ (4 * (2 : ℝ) - 3) *
          |Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4)| ^ (2 * (2 : ℝ) - 2) ≠ 0 := by
      have hr_pos : 0 < (lamePolarRadius 2 (Real.pi / 4)) ^ (4 * (2 : ℝ) - 3) :=
        Real.rpow_pos_of_pos (lamePolarRadius_pos (by norm_num) _) _
      have hw_pos : 0 < |Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4)| ^ (2 * (2 : ℝ) - 2) := by
        refine Real.rpow_pos_of_pos ?_ _
        rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
        positivity
      have hc_neg :
          -((2 * (2 : ℝ) - 1) * 1 * 1 ^ 2) *
            (lamePolarRadius 2 (Real.pi / 4)) ^ (4 * (2 : ℝ) - 3) *
            |Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4)| ^ (2 * (2 : ℝ) - 2) < 0 := by
        have h3 : (0 : ℝ) < (2 * (2 : ℝ) - 1) * 1 * 1 ^ 2 := by norm_num
        nlinarith [mul_pos hr_pos hw_pos]
      exact hc_neg.ne
    have hdir_ne : polarPoint 1 (Real.pi / 4) ≠ 0 := by
      intro h0
      have hnorm := norm_polarPoint_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) (Real.pi / 4)
      rw [h0, norm_zero] at hnorm
      norm_num at hnorm
    exact smul_ne_zero hcoeff_ne hdir_ne

end Papers.arxiv_2601_17358

