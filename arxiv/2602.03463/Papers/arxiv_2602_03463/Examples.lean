module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidia Gargyants, Anna Konovalova, Olga
   Rozanova, "Internal free boundary problem for cold plasma equations", arXiv:2602.03463 (v1),
   https://arxiv.org/abs/2602.03463. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2602_03463.ColdPlasmaCharacteristics
public import Papers.arxiv_2602_03463.RarefactionWaves
public import Papers.arxiv_2602_03463.RiemannShockODE
public import Papers.arxiv_2602_03463.SingularShockProfiles
public import Papers.arxiv_2602_03463.WaveConjugation

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 6 Examples and Joint Non-Degenerate Free-Boundary Witnesses

This module formalizes the three illustrative Riemann-problem regimes analyzed in Section 6 of
Lidia Gargyants, Anna Konovalova, and Olga Rozanova, *Internal free boundary problem for cold
plasma equations* (`arXiv:2602.03463v1`), under standard Lean axioms, together with joint
non-vacuity witnesses for Theorem 1 (`generalizedRankineHugoniot_of_isGeneralizedSingularSol`)
and the nonlinear second-order free-boundary ODE (`riemannShock_of_isGeneralizedSingularSol`).

## Main declarations

* `example1_charPosition_left`, `example1_charPosition_right`, `example1_charPosition_periodic`,
  `example1_first_intersection`, `example1_compression_zone`, `example1_rarefaction_zone`,
  `example1_no_smooth_conjugation`: Section 6, Example 1 (`n_- = n_+ = 1`, `V_+^0 = 0`,
  `V_-^0 = 1`, `E_+^0 = -1`, `E_-^0 = 0`), establishing `2π`-periodic alternation between the
  compression zone `(0, π/2)` and rarefaction zone `(π/2, 2π)`, first intersection at `T_* = π/2`,
  and failure of smooth entropy-admissible conjugation (`\eqref{Phin}`).
* `example2_charPosition_left`, `example2_charPosition_right`, `example2_initial_shock`,
  `example2_irrational_ratio`, `example2_incommensurate_periods`: Section 6, Example 2
  (`n_- = 1`, `n_+ = 3`, `V_+^0 = -1`, `V_-^0 = 1`, `E_+^0 = -1`, `E_-^0 = 1`), proving immediate
  small-time shock crossing `x_+(t) < x_-(t)`, irrationality of `r = 1 / √3`, and
  incommensurability of the left and right oscillation periods `2π` and `2π / √3`.
* `example3_rational_ratio`, `example3_charPosition_left`, `example3_charPosition_right`,
  `example3_periodic_and_node`, `example3_unique_Tstar_and_zones`,
  `example3_three_interior_switching_points`: Section 6, Example 3 (`n_- = 1`, `n_+ = 4`,
  `V_+^0 = 0`, `V_-^0 = 1`, `E_+^0 = -1`, `E_-^0 = 1`), proving `r = 1/2`, `2π`-periodicity with
  nodal intersections at `T_0 = 2 k π`, existence and uniqueness of the shock-to-rarefaction
  switching root `T_* ∈ (π/4, π/3)` separating the compression zone `(0, T_*)` from the
  rarefaction zone `(T_*, 2π)`, and existence of three strictly ordered interior switching points
  `T_* < t_1^* < t_2^* < t_3^* < 2π` where `Ψ_2^+(t) = x_+(t)`.
* `nondegenerateSingularShock_joint_witness`, `positiveInitialDelta_joint_witness`: joint
  non-vacuity witnesses on `coldPlasmaHarmonicShockProfile` (`Φ(t) = (2/3) sin t`,
  `Φ''(t) = -(2/3) sin t < 0`) and `entropyAdmissibleShockProfile` (`e₀ = 1/3 > 0`) simultaneously
  inhabiting every hypothesis and conclusion of Theorem 1 and `\eqref{Phidd}`.

## Source correspondence

* `Riemann_Lida31_12.tex` (`arXiv:2602.03463v1`):
  * Section 6, Example 1 (Fig. 1 left, lines 595, 620): `example1_charPosition_left`,
    `example1_charPosition_right`, `example1_charPosition_periodic`, `example1_first_intersection`,
    `example1_compression_zone`, `example1_rarefaction_zone`, `example1_no_smooth_conjugation`.
  * Section 6, Example 2 (Fig. 1 right, lines 596, 620): `example2_charPosition_left`,
    `example2_charPosition_right`, `example2_initial_shock`, `example2_irrational_ratio`,
    `example2_incommensurate_periods`.
  * Section 6, Example 3 (Figs. 2–4, lines 624–630, 657): `example3_rational_ratio`,
    `example3_charPosition_left`, `example3_charPosition_right`, `example3_periodic_and_node`,
    `example3_unique_Tstar_and_zones`, `example3_three_interior_switching_points`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_03463

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-! ### Equal Background Densities (`n_- = n_+ = 1`) -/

/-- For `n_- = 1`, `V_-^0 = 1`, `E_-^0 = 0`, the left characteristic issued from `x_0 = 0` is
`x_-(t) = sin t`. -/
theorem example1_charPosition_left (t : ℝ) :
    charPosition 1 1 0 0 t = Real.sin t := by
  simp [charPosition_def]

/-- For `n_+ = 1`, `V_+^0 = 0`, `E_+^0 = -1`, the right characteristic issued from `x_0 = 0` is
`x_+(t) = 1 - cos t`. -/
theorem example1_charPosition_right (t : ℝ) :
    charPosition 1 0 (-1) 0 t = 1 - Real.cos t := by
  simp [charPosition_def]

/-- With equal background densities `n_- = n_+ = 1`, both bounding characteristics `x_-(t)` and
`x_+(t)` are `2π`-periodic. -/
theorem example1_charPosition_periodic (t : ℝ) :
    charPosition 1 1 0 0 (t + 2 * Real.pi) = charPosition 1 1 0 0 t ∧
    charPosition 1 0 (-1) 0 (t + 2 * Real.pi) = charPosition 1 0 (-1) 0 t := by
  simp [example1_charPosition_left, example1_charPosition_right, Real.sin_add_two_pi,
    Real.cos_add_two_pi]

/-- The characteristics `x_-(t) = sin t` and `x_+(t) = 1 - cos t` first intersect after `t = 0` at
`T_* = π / 2`, where `x_-(π / 2) = x_+(π / 2) = 1`. -/
theorem example1_first_intersection :
    charPosition 1 1 0 0 (Real.pi / 2) = 1 ∧
    charPosition 1 0 (-1) 0 (Real.pi / 2) = 1 := by
  simp [example1_charPosition_left, example1_charPosition_right]

/-- On `(0, π / 2)`, the right characteristic `1 - cos t` lies strictly to the left of the left
characteristic `sin t`, forming a compression zone. -/
theorem example1_compression_zone {t : ℝ} (ht : t ∈ Set.Ioo 0 (Real.pi / 2)) :
    charPosition 1 0 (-1) 0 t < charPosition 1 1 0 0 t := by
  rw [example1_charPosition_right, example1_charPosition_left]
  have hsin : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [Real.pi_pos, ht.2])
  have hcos : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht.1], ht.2⟩
  have hsq : 1 < (Real.sin t + Real.cos t) ^ 2 := by
    have hid : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
    have h2 : 0 < 2 * Real.sin t * Real.cos t := mul_pos (mul_pos two_pos hsin) hcos
    nlinarith
  nlinarith [add_pos hsin hcos]

private lemma sin_neg_of_pi_lt_two_pi {t : ℝ} (h1 : Real.pi < t) (h2 : t < 2 * Real.pi) :
    Real.sin t < 0 := by
  rw [show t = (t - Real.pi) + Real.pi by ring, Real.sin_add_pi]
  exact neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

private lemma cos_neg_of_pi_div_two_lt_le_pi {t : ℝ} (h1 : Real.pi / 2 < t) (h2 : t ≤ Real.pi) :
    Real.cos t < 0 := by
  rw [show t = Real.pi - (Real.pi - t) by ring, Real.cos_pi_sub]
  exact neg_neg_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩)

/-- On `(π / 2, 2π)`, the bounding characteristics separate with `x_-(t) < x_+(t)`, forming a
rarefaction zone. -/
theorem example1_rarefaction_zone {t : ℝ} (ht : t ∈ Set.Ioo (Real.pi / 2) (2 * Real.pi)) :
    charPosition 1 1 0 0 t < charPosition 1 0 (-1) 0 t := by
  rw [example1_charPosition_left, example1_charPosition_right]
  by_cases hpi : t ≤ Real.pi
  · have hsin_le : Real.sin t ≤ 1 := Real.sin_le_one t
    have hcos_neg : Real.cos t < 0 := cos_neg_of_pi_div_two_lt_le_pi ht.1 hpi
    linarith
  · push Not at hpi
    have hsin_neg : Real.sin t < 0 := sin_neg_of_pi_lt_two_pi hpi ht.2
    have hcos_le : Real.cos t ≤ 1 := Real.cos_le_one t
    linarith

/-- At `T_* = π / 2` with equal background densities `n_- = n_+ = 1`, the half-angle tangent ratio
equals `1 > 0`, violating the non-positivity criterion for smooth entropy-admissible conjugation. -/
theorem example1_no_smooth_conjugation :
    0 < Real.tan (Real.sqrt 1 * (Real.pi / 2) / 2) /
      Real.tan (Real.sqrt 1 * (Real.pi / 2) / 2) := by
  have hpi4 : Real.sqrt 1 * (Real.pi / 2) / 2 = Real.pi / 4 := by
    rw [Real.sqrt_one, one_mul]
    ring
  rw [hpi4, Real.tan_pi_div_four, div_one]
  exact zero_lt_one

/-! ### Incommensurate Oscillation Periods (`n_- = 1, n_+ = 3`) -/

/-- For `n_- = 1`, `V_-^0 = 1`, `E_-^0 = 1`, the left characteristic is
`x_-(t) = sin t + cos t - 1`. -/
theorem example2_charPosition_left (t : ℝ) :
    charPosition 1 1 1 0 t = Real.sin t + Real.cos t - 1 := by
  simp [charPosition_def]
  ring

/-- For `n_+ = 3`, `V_+^0 = -1`, `E_+^0 = -1`, the right characteristic is
`x_+(t) = -sin(√3 t) / √3 - (cos(√3 t) - 1) / 3`. -/
theorem example2_charPosition_right (t : ℝ) :
    charPosition 3 (-1) (-1) 0 t =
      -Real.sin (Real.sqrt 3 * t) / Real.sqrt 3 - (Real.cos (Real.sqrt 3 * t) - 1) / 3 := by
  rw [charPosition_def]
  ring

/-- Since `V_+^0 = -1 < 1 = V_-^0`, there exists `δ > 0` such that `x_+(t) < x_-(t)` for all
`t ∈ (0, δ)`, so characteristic crossing begins immediately at `t = 0`. -/
theorem example2_initial_shock :
    ∃ δ > 0, ∀ t ∈ Set.Ioo 0 δ,
      charPosition 3 (-1) (-1) 0 t < charPosition 1 1 1 0 t :=
  exists_pos_forall_lt_charPosition_gt zero_lt_one (by norm_num) (by norm_num)

/-- For `n_- = 1` and `n_+ = 3`, the frequency ratio `r = √n_- / √n_+ = 1 / √3` is irrational. -/
theorem example2_irrational_ratio : Irrational (densitySqrtRatio 1 3) := by
  have h3 : Irrational (Real.sqrt 3) := by
    simpa using (Nat.Prime.irrational_sqrt (by decide : Nat.Prime 3))
  have heq : densitySqrtRatio 1 3 = (Real.sqrt 3)⁻¹ := by
    rw [densitySqrtRatio_def, Real.sqrt_one, one_div]
  rw [heq]
  exact h3.inv

/-- The left oscillation period `2π` and right oscillation period `2π / √3` have no common nonzero
integer multiple `k₁ (2π) = k₂ (2π / √3)`. -/
theorem example2_incommensurate_periods {k₁ k₂ : ℤ}
    (h : (k₁ : ℝ) * (2 * Real.pi) = (k₂ : ℝ) * (2 * Real.pi / Real.sqrt 3)) :
    k₁ = 0 ∧ k₂ = 0 := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hsqrt3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hrel : (k₁ : ℝ) * Real.sqrt 3 = (k₂ : ℝ) := by
    have hdiv : (k₁ : ℝ) = (k₂ : ℝ) / Real.sqrt 3 := by
      apply mul_right_cancel₀ h2pi
      calc
        (k₁ : ℝ) * (2 * Real.pi) = (k₂ : ℝ) * (2 * Real.pi / Real.sqrt 3) := h
        _ = ((k₂ : ℝ) / Real.sqrt 3) * (2 * Real.pi) := by ring
    exact (eq_div_iff hsqrt3).mp hdiv
  have hk₁ : k₁ = 0 := by
    by_contra hne
    have hk₁_real : (k₁ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hne
    have hrat : Real.sqrt 3 = ((k₂ / k₁ : ℚ) : ℝ) := by
      push_cast
      exact (eq_div_iff hk₁_real).mpr (by linarith)
    have h3 : Irrational (Real.sqrt 3) := by
      simpa using (Nat.Prime.irrational_sqrt (by decide : Nat.Prime 3))
    exact h3.ne_rat (k₂ / k₁) hrat
  have hk₂ : k₂ = 0 := by
    rw [hk₁, Int.cast_zero, zero_mul] at hrel
    exact Int.cast_eq_zero.mp hrel.symm
  exact ⟨hk₁, hk₂⟩

/-! ### Commensurate Periods (`n_- = 1, n_+ = 4`) -/

/-- For `n_- = 1` and `n_+ = 4`, the frequency ratio `r = √1 / √4` equals `1 / 2`. -/
theorem example3_rational_ratio : densitySqrtRatio 1 4 = 1 / 2 := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [densitySqrtRatio_def, Real.sqrt_one, h4]

/-- For `n_- = 1`, `V_-^0 = 1`, `E_-^0 = 1`, the left characteristic is
`x_-(t) = sin t + cos t - 1`. -/
theorem example3_charPosition_left (t : ℝ) :
    charPosition 1 1 1 0 t = Real.sin t + Real.cos t - 1 := by
  simp [charPosition_def]
  ring

/-- For `n_+ = 4`, `V_+^0 = 0`, `E_+^0 = -1`, the right characteristic is
`x_+(t) = (1 - cos(2t)) / 4 = sin^2(t) / 2`. -/
theorem example3_charPosition_right (t : ℝ) :
    charPosition 4 0 (-1) 0 t = (1 - Real.cos (2 * t)) / 4 ∧
    charPosition 4 0 (-1) 0 t = Real.sin t ^ 2 / 2 := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 : charPosition 4 0 (-1) 0 t = (1 - Real.cos (2 * t)) / 4 := by
    simp [charPosition_def, h4]
    ring
  refine ⟨h1, ?_⟩
  rw [h1, Real.cos_two_mul]
  linarith [Real.sin_sq_add_cos_sq t]

/-- Both characteristics `x_-(t)` and `x_+(t)` for `(n_-, n_+) = (1, 4)` are `2π`-periodic and
intersect at every nodal time `T_0 = 2 k π` (`k ∈ ℤ`), where `x_-(2 k π) = x_+(2 k π) = 0`. -/
theorem example3_periodic_and_node (t : ℝ) (k : ℤ) :
    charPosition 1 1 1 0 (t + 2 * Real.pi) = charPosition 1 1 1 0 t ∧
    charPosition 4 0 (-1) 0 (t + 2 * Real.pi) = charPosition 4 0 (-1) 0 t ∧
    charPosition 1 1 1 0 (2 * k * Real.pi) = 0 ∧
    charPosition 4 0 (-1) 0 (2 * k * Real.pi) = 0 := by
  have hcos : Real.cos (2 * k * Real.pi) = 1 := by
    rw [show (2 * (k : ℝ) * Real.pi) = (k : ℝ) * (2 * Real.pi) by ring]
    exact Real.cos_int_mul_two_pi k
  have hsin : Real.sin (2 * k * Real.pi) = 0 := by
    have hid := Real.sin_sq_add_cos_sq (2 * k * Real.pi)
    rw [hcos] at hid
    exact sq_eq_zero_iff.mp (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [example3_charPosition_left, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · simp [(example3_charPosition_right _).2, Real.sin_add_two_pi]
  · rw [example3_charPosition_left, hcos, hsin]; ring
  · rw [(example3_charPosition_right _).2, hsin]; norm_num

private lemma halfAngle_sin_cos {t : ℝ} (ht : t ∈ Set.Ioo 0 Real.pi) :
    let s := Real.tan (t / 2)
    0 < s ∧
    Real.sin t = 2 * s / (1 + s ^ 2) ∧
    Real.cos t = (1 - s ^ 2) / (1 + s ^ 2) := by
  intro s
  have hcos : 0 < Real.cos (t / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht.1], by linarith [ht.2]⟩
  have hsin : 0 < Real.sin (t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [Real.pi_pos, ht.2])
  have hs_pos : 0 < s := by
    dsimp [s]
    rw [Real.tan_eq_sin_div_cos]
    exact div_pos hsin hcos
  have hsin_eq : Real.sin (t / 2) = s * Real.cos (t / 2) := by
    dsimp [s]
    rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos.ne']
  have hcos_sq : Real.cos (t / 2) ^ 2 * (1 + s ^ 2) = 1 := by
    calc
      Real.cos (t / 2) ^ 2 * (1 + s ^ 2)
        = (s * Real.cos (t / 2)) ^ 2 + Real.cos (t / 2) ^ 2 := by ring
      _ = Real.sin (t / 2) ^ 2 + Real.cos (t / 2) ^ 2 := by rw [← hsin_eq]
      _ = 1 := Real.sin_sq_add_cos_sq (t / 2)
  have h1s : 1 + s ^ 2 ≠ 0 := by positivity
  have h2t : t = 2 * (t / 2) := by ring
  refine ⟨hs_pos, ?_, ?_⟩
  · conv_lhs => rw [h2t, Real.sin_two_mul, hsin_eq]
    rw [eq_div_iff h1s]
    linear_combination 2 * s * hcos_sq
  · conv_lhs => rw [h2t, Real.cos_two_mul', hsin_eq]
    rw [eq_div_iff h1s]
    linear_combination (1 - s ^ 2) * hcos_sq

private lemma example3_diff_halfAngle {t : ℝ} (ht : t ∈ Set.Ioo 0 Real.pi) :
    let s := Real.tan (t / 2)
    charPosition 1 1 1 0 t - charPosition 4 0 (-1) 0 t =
      2 * s / (1 + s ^ 2) ^ 2 * (-s ^ 3 + s ^ 2 - 2 * s + 1) := by
  intro s
  obtain ⟨_, hsin, hcos⟩ := halfAngle_sin_cos ht
  have h1s : 1 + s ^ 2 ≠ 0 := by positivity
  rw [example3_charPosition_left, (example3_charPosition_right t).2]
  change Real.sin t + Real.cos t - 1 - Real.sin t ^ 2 / 2 =
    2 * s / (1 + s ^ 2) ^ 2 * (-s ^ 3 + s ^ 2 - 2 * s + 1)
  rw [hsin, hcos]
  field_simp [h1s]
  ring

private lemma example3_cubic_strictAnti : StrictAnti fun s : ℝ ↦ -s ^ 3 + s ^ 2 - 2 * s + 1 := by
  intro s₁ s₂ hlt
  have hdiff :
      (-s₂ ^ 3 + s₂ ^ 2 - 2 * s₂ + 1) - (-s₁ ^ 3 + s₁ ^ 2 - 2 * s₁ + 1) =
        -(s₂ - s₁) * ((s₁ + s₂ / 2 - 1 / 2) ^ 2 + 3 / 4 * (s₂ - 1 / 3) ^ 2 + 5 / 3) := by
    ring
  have hpos : 0 < (s₁ + s₂ / 2 - 1 / 2) ^ 2 + 3 / 4 * (s₂ - 1 / 3) ^ 2 + 5 / 3 := by positivity
  have hneg : (-s₂ ^ 3 + s₂ ^ 2 - 2 * s₂ + 1) - (-s₁ ^ 3 + s₁ ^ 2 - 2 * s₁ + 1) < 0 := by
    rw [hdiff]
    nlinarith
  linarith

private lemma example3_rarefaction_on_Ici_pi {t : ℝ} (ht : t ∈ Set.Ico Real.pi (2 * Real.pi)) :
    charPosition 1 1 1 0 t < charPosition 4 0 (-1) 0 t := by
  rw [example3_charPosition_left, (example3_charPosition_right t).2]
  rcases eq_or_lt_of_le ht.1 with rfl | hgt
  · simp
  · have hsin_neg : Real.sin t < 0 := sin_neg_of_pi_lt_two_pi hgt ht.2
    have hcos_le : Real.cos t ≤ 1 := Real.cos_le_one t
    have hsq_nonneg : 0 ≤ Real.sin t ^ 2 / 2 := by positivity
    linarith

/-- Within one period `(0, 2π)` for `(n_-, V_-^0, E_-^0) = (1, 1, 1)` and
`(n_+, V_+^0, E_+^0) = (4, 0, -1)`, there exists a unique intersection point `T_*` of `x_-(t)` and
`x_+(t)`, satisfying `T_* ∈ (π/4, π/3)`, `B_- = rarefactionParamB 1 (T_* - 2π) ∈ (1/2, 3/5)`,
compression `x_+(t) < x_-(t)` throughout `(0, T_*)`, and rarefaction `x_-(t) < x_+(t)` throughout
`(T_*, 2π)`. -/
theorem example3_unique_Tstar_and_zones :
    ∃ T_star : ℝ,
      T_star ∈ Set.Ioo (Real.pi / 4) (Real.pi / 3) ∧
      charPosition 1 1 1 0 T_star = charPosition 4 0 (-1) 0 T_star ∧
      (∀ t ∈ Set.Ioo 0 (2 * Real.pi),
        charPosition 1 1 1 0 t = charPosition 4 0 (-1) 0 t → t = T_star) ∧
      rarefactionParamB 1 (T_star - 2 * Real.pi) ∈ Set.Ioo (1 / 2) (3 / 5) ∧
      (∀ t ∈ Set.Ioo 0 T_star, charPosition 4 0 (-1) 0 t < charPosition 1 1 1 0 t) ∧
      (∀ t ∈ Set.Ioo T_star (2 * Real.pi), charPosition 1 1 1 0 t < charPosition 4 0 (-1) 0 t) := by
  let f : ℝ → ℝ := fun t ↦ charPosition 1 1 1 0 t - charPosition 4 0 (-1) 0 t
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hpi4 : 0 < f (Real.pi / 4) := by
    dsimp [f]
    rw [example3_charPosition_left, (example3_charPosition_right _).2, Real.sin_pi_div_four,
      Real.cos_pi_div_four]
    have hsqrt2 : (5 / 4 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsq2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    linarith
  have hpi3 : f (Real.pi / 3) < 0 := by
    dsimp [f]
    rw [example3_charPosition_left, (example3_charPosition_right _).2, Real.sin_pi_div_three,
      Real.cos_pi_div_three]
    have hsqrt3 : Real.sqrt 3 < 7 / 4 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 4)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsq3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    linarith
  obtain ⟨T_star, hT_mem, hT_zero⟩ :=
    intermediate_value_Icc' (by linarith [Real.pi_pos] : Real.pi / 4 ≤ Real.pi / 3)
      hf_cont.continuousOn ⟨hpi3.le, hpi4.le⟩
  have hne_lo : T_star ≠ Real.pi / 4 := fun h ↦ by rw [h] at hT_zero; linarith
  have hne_hi : T_star ≠ Real.pi / 3 := fun h ↦ by rw [h] at hT_zero; linarith
  have hT_Ioo : T_star ∈ Set.Ioo (Real.pi / 4) (Real.pi / 3) :=
    ⟨lt_of_le_of_ne hT_mem.1 hne_lo.symm, lt_of_le_of_ne hT_mem.2 hne_hi⟩
  have hT_in_pi : T_star ∈ Set.Ioo 0 Real.pi :=
    ⟨by linarith [Real.pi_pos, hT_Ioo.1], by linarith [Real.pi_pos, hT_Ioo.2]⟩
  set s_star : ℝ := Real.tan (T_star / 2)
  have hP_star : -s_star ^ 3 + s_star ^ 2 - 2 * s_star + 1 = 0 := by
    have hdiff := example3_diff_halfAngle hT_in_pi
    change f T_star =
        2 * s_star / (1 + s_star ^ 2) ^ 2 * (-s_star ^ 3 + s_star ^ 2 - 2 * s_star + 1) at hdiff
    rw [hT_zero] at hdiff
    have hs_pos : 0 < s_star := (halfAngle_sin_cos hT_in_pi).1
    have hfac : 2 * s_star / (1 + s_star ^ 2) ^ 2 ≠ 0 := by positivity
    exact (mul_eq_zero.mp hdiff.symm).resolve_left hfac
  have htan_mono : ∀ {a b : ℝ}, a ∈ Set.Ioo 0 Real.pi → b ∈ Set.Ioo 0 Real.pi → a < b →
      Real.tan (a / 2) < Real.tan (b / 2) := fun ha hb hab ↦
    Real.strictMonoOn_tan
      ⟨by linarith [Real.pi_pos, ha.1], by linarith [ha.2]⟩
      ⟨by linarith [Real.pi_pos, hb.1], by linarith [hb.2]⟩
      (by linarith)
  have hcomp : ∀ t ∈ Set.Ioo 0 T_star, charPosition 4 0 (-1) 0 t < charPosition 1 1 1 0 t := by
    intro t ht
    have ht_pi : t ∈ Set.Ioo 0 Real.pi := ⟨ht.1, lt_trans ht.2 hT_in_pi.2⟩
    have hs_lt : Real.tan (t / 2) < s_star := htan_mono ht_pi hT_in_pi ht.2
    have hP_pos :
        0 < -(Real.tan (t / 2)) ^ 3 + (Real.tan (t / 2)) ^ 2 - 2 * Real.tan (t / 2) + 1 := by
      linarith [example3_cubic_strictAnti hs_lt]
    have hs_pos : 0 < Real.tan (t / 2) := (halfAngle_sin_cos ht_pi).1
    have hdiff := example3_diff_halfAngle ht_pi
    have hpos : 0 < charPosition 1 1 1 0 t - charPosition 4 0 (-1) 0 t := by
      rw [hdiff]
      exact mul_pos (by positivity) hP_pos
    linarith
  have hraref : ∀ t ∈ Set.Ioo T_star (2 * Real.pi),
      charPosition 1 1 1 0 t < charPosition 4 0 (-1) 0 t := by
    intro t ht
    by_cases ht_lt_pi : t < Real.pi
    · have ht_pi : t ∈ Set.Ioo 0 Real.pi := ⟨lt_trans hT_in_pi.1 ht.1, ht_lt_pi⟩
      have hs_gt : s_star < Real.tan (t / 2) := htan_mono hT_in_pi ht_pi ht.1
      have hP_neg :
          -(Real.tan (t / 2)) ^ 3 + (Real.tan (t / 2)) ^ 2 - 2 * Real.tan (t / 2) + 1 < 0 := by
        linarith [example3_cubic_strictAnti hs_gt]
      have hs_pos : 0 < Real.tan (t / 2) := (halfAngle_sin_cos ht_pi).1
      have hdiff := example3_diff_halfAngle ht_pi
      have hneg : charPosition 1 1 1 0 t - charPosition 4 0 (-1) 0 t < 0 := by
        rw [hdiff]
        exact mul_neg_of_pos_of_neg (by positivity) hP_neg
      linarith
    · exact example3_rarefaction_on_Ici_pi ⟨not_lt.mp ht_lt_pi, ht.2⟩
  have huniq : ∀ t ∈ Set.Ioo 0 (2 * Real.pi),
      charPosition 1 1 1 0 t = charPosition 4 0 (-1) 0 t → t = T_star := by
    intro t ht heq
    rcases lt_trichotomy t T_star with hlt | rfl | hgt
    · linarith [hcomp t ⟨ht.1, hlt⟩]
    · rfl
    · linarith [hraref t ⟨hgt, ht.2⟩]
  have hs_bounds : s_star ∈ Set.Ioo (1 / 2) (3 / 5) := by
    refine ⟨?_, ?_⟩
    · by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq] at hP_star; norm_num at hP_star
      · have h12 := example3_cubic_strictAnti hlt
        norm_num at h12
        linarith
    · by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · rw [← heq] at hP_star; norm_num at hP_star
      · have h35 := example3_cubic_strictAnti hgt
        norm_num at h35
        linarith
  have hBm_eq : rarefactionParamB 1 (T_star - 2 * Real.pi) = s_star := by
    have hcos_half : Real.cos (Real.sqrt 1 * T_star / 2) ≠ 0 := by
      rw [Real.sqrt_one, one_mul]
      exact (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [Real.pi_pos, hT_in_pi.1], by linarith [hT_in_pi.2]⟩).ne'
    have htan_eq := rarefactionParamB_eq_tan_half (n := 1) (T_star := T_star) hcos_half
    rw [Real.sqrt_one, one_mul] at htan_eq
    have hraw := rarefactionParamB_def 1 T_star
    rw [Real.sqrt_one, one_mul] at hraw
    rw [rarefactionParamB_def, Real.sqrt_one, one_mul, Real.sin_sub_two_pi, Real.cos_sub_two_pi,
      ← hraw, htan_eq]
  refine ⟨T_star, hT_Ioo, sub_eq_zero.mp hT_zero, huniq, ?_, hcomp, hraref⟩
  rwa [hBm_eq]

/-- Inside the rarefaction period `(T_*, 2π)` (parameterized backward from the nodal focus `2π` by
`τ = t - 2π`), `rarefactionDenom 1 B_- (t - 2π) < 0` holds everywhere, and there exist three
strictly ordered switching times `T_* < t₁ < π < t₂ < 3π/2 < t₃ < 2π` at each of which
`rarefactionC 1 B_- (t - 2π) ≠ 0` and `switchingCurvePsi2Plus` intersects `x_+(t)`. -/
theorem example3_three_interior_switching_points {T_star : ℝ}
    (hT_mem : T_star ∈ Set.Ioo (Real.pi / 4) (Real.pi / 3))
    (hT_eq : charPosition 1 1 1 0 T_star = charPosition 4 0 (-1) 0 T_star) :
    let Bₘ := rarefactionParamB 1 (T_star - 2 * Real.pi)
    (∀ t ∈ Set.Ioo T_star (2 * Real.pi), rarefactionDenom 1 Bₘ (t - 2 * Real.pi) < 0) ∧
    ∃ t₁ t₂ t₃ : ℝ,
      T_star < t₁ ∧ t₁ < Real.pi ∧
      Real.pi < t₂ ∧ t₂ < 3 * Real.pi / 2 ∧
      3 * Real.pi / 2 < t₃ ∧ t₃ < 2 * Real.pi ∧
      ∀ t ∈ ({t₁, t₂, t₃} : Set ℝ),
        rarefactionC 1 Bₘ (t - 2 * Real.pi) ≠ 0 ∧
        switchingCurvePsi2Plus (rarefactionC 1 Bₘ (t - 2 * Real.pi))
          (rarefactionD 1 Bₘ 1 1 (t - 2 * Real.pi)) (charField 4 0 (-1) t) =
          charPosition 4 0 (-1) 0 t := by
  intro Bₘ
  obtain ⟨T₀, _, _, hT₀_uniq, hB₀_mem, _, _⟩ := example3_unique_Tstar_and_zones
  have hT_eq_T₀ : T_star = T₀ :=
    hT₀_uniq T_star
      ⟨by linarith [Real.pi_pos, hT_mem.1], by linarith [Real.pi_pos, hT_mem.2]⟩ hT_eq
  have hB_mem : Bₘ ∈ Set.Ioo (1 / 2) (3 / 5) := by
    dsimp [Bₘ]; rwa [hT_eq_T₀]
  have hT_in_pi : T_star ∈ Set.Ioo 0 Real.pi :=
    ⟨by linarith [Real.pi_pos, hT_mem.1], by linarith [Real.pi_pos, hT_mem.2]⟩
  have hB_tan : Bₘ = Real.tan (T_star / 2) := by
    have hcos_half : Real.cos (Real.sqrt 1 * T_star / 2) ≠ 0 := by
      rw [Real.sqrt_one, one_mul]
      exact (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [Real.pi_pos, hT_in_pi.1], by linarith [hT_in_pi.2]⟩).ne'
    have htan_eq := rarefactionParamB_eq_tan_half (n := 1) (T_star := T_star) hcos_half
    rw [Real.sqrt_one, one_mul] at htan_eq
    dsimp [Bₘ]
    rw [rarefactionParamB_def, Real.sqrt_one, one_mul, Real.sin_sub_two_pi, Real.cos_sub_two_pi]
    have hraw := rarefactionParamB_def 1 T_star
    rw [Real.sqrt_one, one_mul] at hraw
    rw [← hraw, htan_eq]
  have hdenom_eq : ∀ t : ℝ,
      rarefactionDenom 1 Bₘ (t - 2 * Real.pi) = Bₘ * Real.sin t + Real.cos t - 1 := fun t ↦ by
    rw [rarefactionDenom_def, Real.sqrt_one, one_mul, Real.sin_sub_two_pi, Real.cos_sub_two_pi]
  have hdenom_neg : ∀ t ∈ Set.Ioo T_star (2 * Real.pi),
      rarefactionDenom 1 Bₘ (t - 2 * Real.pi) < 0 := by
    intro t ht
    rw [hdenom_eq]
    rcases lt_trichotomy t Real.pi with hlt_pi | rfl | hgt_pi
    · have ht_pi : t ∈ Set.Ioo 0 Real.pi := ⟨lt_trans hT_in_pi.1 ht.1, hlt_pi⟩
      obtain ⟨hs_pos, hsin, hcos⟩ := halfAngle_sin_cos ht_pi
      have hs_gt : Bₘ < Real.tan (t / 2) := by
        rw [hB_tan]
        exact Real.strictMonoOn_tan
          ⟨by linarith [Real.pi_pos, hT_in_pi.1], by linarith [hT_in_pi.2]⟩
          ⟨by linarith [Real.pi_pos, ht_pi.1], by linarith [ht_pi.2]⟩
          (by linarith [ht.1])
      have hrew : Bₘ * Real.sin t + Real.cos t - 1 =
          2 * Real.tan (t / 2) * (Bₘ - Real.tan (t / 2)) / (1 + Real.tan (t / 2) ^ 2) := by
        rw [hsin, hcos]
        have h1s : 1 + Real.tan (t / 2) ^ 2 ≠ 0 := by positivity
        field_simp [h1s]; ring
      rw [hrew]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith))
        (by positivity)
    · simp
    · have hsin_neg : Real.sin t < 0 := sin_neg_of_pi_lt_two_pi hgt_pi ht.2
      have hcos_le : Real.cos t ≤ 1 := Real.cos_le_one t
      nlinarith [hB_mem.1]
  have hc_eq : ∀ t : ℝ, rarefactionC 1 Bₘ (t - 2 * Real.pi) =
      (Bₘ * Real.sin t + Real.cos t) / (Bₘ * Real.sin t + Real.cos t - 1) := fun t ↦ by
    rw [rarefactionC_def, hdenom_eq, Real.sqrt_one, one_mul, one_mul, Real.sin_sub_two_pi,
      Real.cos_sub_two_pi]
  have hd_eq : ∀ t : ℝ, rarefactionD 1 Bₘ 1 1 (t - 2 * Real.pi) =
      (Bₘ - 1) * Real.sin t / (Bₘ * Real.sin t + Real.cos t - 1) := fun t ↦ by
    simp only [rarefactionD_def, hdenom_eq, Real.sqrt_one, one_mul, mul_one, Real.sin_sub_two_pi]
  have hEp_eq : ∀ t : ℝ, charField 4 0 (-1) t = -Real.cos (2 * t) := fun t ↦ by
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [charField_def, h4]; ring
  let g : ℝ → ℝ := fun t ↦
    rarefactionC 1 Bₘ (t - 2 * Real.pi) * charPosition 4 0 (-1) 0 t +
      rarefactionD 1 Bₘ 1 1 (t - 2 * Real.pi) - charField 4 0 (-1) t
  have hg_cont : ContinuousOn g (Set.Ioo T_star (2 * Real.pi)) := by
    have h_eq : EqOn g
        (fun t ↦
          ((Bₘ * Real.sin t + Real.cos t) / rarefactionDenom 1 Bₘ (t - 2 * Real.pi)) *
            charPosition 4 0 (-1) 0 t +
          ((Bₘ - 1) * Real.sin t / rarefactionDenom 1 Bₘ (t - 2 * Real.pi)) -
            (-Real.cos (2 * t)))
        (Set.Ioo T_star (2 * Real.pi)) := fun t _ ↦ by
      dsimp [g]; rw [hc_eq, hd_eq, hdenom_eq, hEp_eq]
    refine ContinuousOn.congr ?_ h_eq
    have hden_ne : ∀ t ∈ Set.Ioo T_star (2 * Real.pi),
        rarefactionDenom 1 Bₘ (t - 2 * Real.pi) ≠ 0 := fun t ht ↦ (hdenom_neg t ht).ne
    have hden_c : Continuous (fun t ↦ rarefactionDenom 1 Bₘ (t - 2 * Real.pi)) := by fun_prop
    have hcos2_c : Continuous (fun t : ℝ ↦ -Real.cos (2 * t)) := by fun_prop
    exact (((((continuous_const.mul Real.continuous_sin).add Real.continuous_cos).continuousOn.div
      hden_c.continuousOn hden_ne).mul (continuous_charPosition 4 0 (-1) 0).continuousOn).add
      (((continuous_const.mul Real.continuous_sin).continuousOn).div hden_c.continuousOn
        hden_ne)).sub hcos2_c.continuousOn
  have hc_ne_of_g_zero : ∀ t ∈ Set.Ioo T_star (2 * Real.pi), g t = 0 →
      rarefactionC 1 Bₘ (t - 2 * Real.pi) ≠ 0 := by
    intro t ht hg0 hc0
    have hden_ne : Bₘ * Real.sin t + Real.cos t - 1 ≠ 0 := by
      rw [← hdenom_eq]
      exact (hdenom_neg t ht).ne
    rw [hc_eq, div_eq_zero_iff] at hc0
    have hnum0 : Bₘ * Real.sin t + Real.cos t = 0 := hc0.resolve_right hden_ne
    have hcos_t : Real.cos t = -Bₘ * Real.sin t := by linarith
    have hsin_sq : (1 + Bₘ ^ 2) * Real.sin t ^ 2 = 1 := by
      have hid := Real.sin_sq_add_cos_sq t
      rw [hcos_t] at hid; nlinarith
    have hg_simp : (1 - Bₘ) * Real.sin t + Real.cos (2 * t) = 0 := by
      dsimp [g] at hg0
      rw [hc_eq, hd_eq, hEp_eq, hnum0, zero_div, zero_mul, zero_add] at hg0
      norm_num at hg0
      linarith
    have hcos2 : Real.cos (2 * t) = (Bₘ ^ 2 - 1) * Real.sin t ^ 2 := by
      rw [Real.cos_two_mul', hcos_t]; ring
    rw [hcos2] at hg_simp
    have h1B : 0 < 1 - Bₘ := by linarith [hB_mem.2]
    have hsin_ne : Real.sin t ≠ 0 := by
      intro hs0; rw [hs0] at hsin_sq; norm_num at hsin_sq
    have hlin : (1 + Bₘ) * Real.sin t = 1 := by
      have hfac : (1 - Bₘ) * Real.sin t * (1 - (1 + Bₘ) * Real.sin t) = 0 := by
        linear_combination hg_simp
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact False.elim ((mul_ne_zero h1B.ne' hsin_ne) h1)
      · linarith
    have hsq2 : (1 + Bₘ) ^ 2 * Real.sin t ^ 2 = 1 := by
      calc (1 + Bₘ) ^ 2 * Real.sin t ^ 2 = ((1 + Bₘ) * Real.sin t) ^ 2 := by ring
        _ = 1 := by rw [hlin]; norm_num
    nlinarith [hB_mem.1, sq_nonneg (Real.sin t)]
  have hcomb : ∀ (A B c E D : ℝ), D ≠ 0 →
      A / D * c + B / D - E = (A * c + B - E * D) / D := fun A B c E D hD ↦ by
    field_simp [hD]
  have hg_pi2 : g (Real.pi / 2) < 0 := by
    dsimp [g]
    rw [hc_eq, hd_eq, hEp_eq, (example3_charPosition_right _).2,
      show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi_div_two, Real.cos_pi_div_two,
      Real.cos_pi]
    have hden : Bₘ * 1 + 0 - 1 < 0 := by linarith [hB_mem.2]
    rw [hcomb _ _ _ _ _ hden.ne]
    exact div_neg_of_pos_of_neg (by linarith [hB_mem.1]) hden
  have hg_pi : 0 < g Real.pi := by
    dsimp [g]
    rw [hc_eq, hd_eq, hEp_eq, (example3_charPosition_right _).2, Real.sin_pi, Real.cos_pi,
      Real.cos_two_pi]
    norm_num
  have hg_3pi2 : g (3 * Real.pi / 2) < 0 := by
    have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
      rw [show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring, Real.sin_add_pi_div_two,
        Real.cos_pi]
    have hcos3 : Real.cos (3 * Real.pi / 2) = 0 := by
      rw [show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring, Real.cos_add_pi_div_two,
        Real.sin_pi, neg_zero]
    have hcos6 : Real.cos (2 * (3 * Real.pi / 2)) = -1 := by
      rw [show 2 * (3 * Real.pi / 2) = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi,
        Real.cos_pi]
    dsimp [g]
    rw [hc_eq, hd_eq, hEp_eq, (example3_charPosition_right _).2, hsin3, hcos3, hcos6]
    have hden : Bₘ * -1 + 0 - 1 < 0 := by linarith [hB_mem.1]
    rw [hcomb _ _ _ _ _ hden.ne]
    exact div_neg_of_pos_of_neg (by linarith [hB_mem.2]) hden
  set θ₄ : ℝ := Real.arccos (99 / 101)
  have hθ₄_pos : 0 < θ₄ := Real.arccos_pos.mpr (by norm_num)
  have hθ₄_lt : θ₄ < Real.pi / 2 := (Real.arccos_lt_pi_div_two).mpr (by norm_num)
  set t₄ : ℝ := 2 * Real.pi - θ₄
  have ht₄_gt : 3 * Real.pi / 2 < t₄ := by dsimp [t₄]; linarith
  have ht₄_lt : t₄ < 2 * Real.pi := by dsimp [t₄]; linarith
  have hg_t₄ : 0 < g t₄ := by
    have hcos_θ : Real.cos θ₄ = 99 / 101 := Real.cos_arccos (by norm_num) (by norm_num)
    have hsin_θ : Real.sin θ₄ = 20 / 101 := by
      rw [Real.sin_arccos, show (1 : ℝ) - (99 / 101) ^ 2 = (20 / 101) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hsin4 : Real.sin t₄ = -(20 / 101) := by
      dsimp [t₄]; rw [Real.sin_two_pi_sub, hsin_θ]
    have hcos4 : Real.cos t₄ = 99 / 101 := by
      dsimp [t₄]; rw [Real.cos_two_pi_sub, hcos_θ]
    have hcos8 : Real.cos (2 * t₄) = 9401 / 10201 := by
      rw [Real.cos_two_mul, hcos4]; norm_num
    have hB_gt : (14 / 25 : ℝ) < Bₘ := by
      rw [hB_tan]
      by_contra hle
      push Not at hle
      have hP_star :
          -(Real.tan (T_star / 2)) ^ 3 + (Real.tan (T_star / 2)) ^ 2 -
            2 * Real.tan (T_star / 2) + 1 = 0 := by
        have hdiff := example3_diff_halfAngle hT_in_pi
        rw [hT_eq, sub_self] at hdiff
        have hs_pos : 0 < Real.tan (T_star / 2) := (halfAngle_sin_cos hT_in_pi).1
        exact (mul_eq_zero.mp hdiff.symm).resolve_left (by positivity)
      rcases eq_or_lt_of_le hle with heq' | hlt'
      · rw [heq'] at hP_star; norm_num at hP_star
      · have hm := example3_cubic_strictAnti hlt'
        norm_num at hm; linarith
    dsimp [g]
    rw [hc_eq, hd_eq, hEp_eq, (example3_charPosition_right _).2, hsin4, hcos4, hcos8]
    have hden_neg : Bₘ * -(20 / 101) + 99 / 101 - 1 < 0 := by linarith [hB_mem.1]
    rw [hcomb _ _ _ _ _ hden_neg.ne]
    exact div_pos_of_neg_of_neg (by linarith [hB_gt]) hden_neg
  obtain ⟨t₁, ht₁_mem, ht₁_zero⟩ :=
    intermediate_value_Icc (by linarith [Real.pi_pos] : Real.pi / 2 ≤ Real.pi)
      (hg_cont.mono fun x hx ↦ ⟨by linarith [hT_mem.2, hx.1], by linarith [Real.pi_pos, hx.2]⟩)
      ⟨hg_pi2.le, hg_pi.le⟩
  obtain ⟨t₂, ht₂_mem, ht₂_zero⟩ :=
    intermediate_value_Icc' (by linarith [Real.pi_pos] : Real.pi ≤ 3 * Real.pi / 2)
      (hg_cont.mono fun x hx ↦ ⟨by linarith [hT_mem.2, hx.1], by linarith [Real.pi_pos, hx.2]⟩)
      ⟨hg_3pi2.le, hg_pi.le⟩
  obtain ⟨t₃, ht₃_mem, ht₃_zero⟩ :=
    intermediate_value_Icc ht₄_gt.le
      (hg_cont.mono fun x hx ↦
        ⟨by linarith [hT_mem.2, Real.pi_pos, hx.1], lt_of_le_of_lt hx.2 ht₄_lt⟩)
      ⟨hg_3pi2.le, hg_t₄.le⟩
  have ht₁_gt : Real.pi / 2 < t₁ :=
    lt_of_le_of_ne ht₁_mem.1 fun h ↦ by rw [← h] at ht₁_zero; linarith
  have ht₁_lt : t₁ < Real.pi :=
    lt_of_le_of_ne ht₁_mem.2 fun h ↦ by rw [h] at ht₁_zero; linarith
  have ht₂_gt : Real.pi < t₂ :=
    lt_of_le_of_ne ht₂_mem.1 fun h ↦ by rw [← h] at ht₂_zero; linarith
  have ht₂_lt : t₂ < 3 * Real.pi / 2 :=
    lt_of_le_of_ne ht₂_mem.2 fun h ↦ by rw [h] at ht₂_zero; linarith
  have ht₃_gt : 3 * Real.pi / 2 < t₃ :=
    lt_of_le_of_ne ht₃_mem.1 fun h ↦ by rw [← h] at ht₃_zero; linarith
  have ht₃_lt : t₃ < 2 * Real.pi := lt_of_le_of_lt ht₃_mem.2 ht₄_lt
  refine ⟨hdenom_neg, t₁, t₂, t₃, by linarith [hT_mem.2], ht₁_lt, ht₂_gt, ht₂_lt, ht₃_gt, ht₃_lt,
    ?_⟩
  intro t ht_set
  have ht_cases : (t ∈ Set.Ioo T_star (2 * Real.pi)) ∧ g t = 0 := by
    rcases ht_set with rfl | rfl | rfl
    · exact ⟨⟨by linarith [hT_mem.2], by linarith [Real.pi_pos]⟩, ht₁_zero⟩
    · exact ⟨⟨by linarith [hT_mem.2], by linarith [Real.pi_pos]⟩, ht₂_zero⟩
    · exact ⟨⟨by linarith [hT_mem.2, Real.pi_pos], ht₃_lt⟩, ht₃_zero⟩
  have hc_ne := hc_ne_of_g_zero t ht_cases.1 ht_cases.2
  refine ⟨hc_ne, ?_⟩
  rw [switchingCurvePsi2Plus_def, div_eq_iff hc_ne]
  dsimp [g] at ht_cases
  linarith [ht_cases.2]

/-! ### Joint Non-Degenerate Free-Boundary Witnesses -/

/-- Joint non-vacuity witness for the generalized Rankine–Hugoniot theorem and nonlinear
second-order free-boundary ODE: the exact harmonic full-cold-plasma Riemann shock
`coldPlasmaHarmonicShockProfile` (`n_- = 1`, `n_+ = 5/8`, `Φ(t) = (2/3) sin t`,
`e(t) = (3/4) sin t`) coincides with `riemannSingularShockProfile` and simultaneously satisfies:
1. the full three-equation cold plasma PDEs (`IsClassicalColdPlasmaSol`) on both sides,
2. `IsPiecewiseC1Sides`, `IsClassicalConservativeSolOnSides`, and `IsGeneralizedSingularSol`,
3. strict geometric entropy admissibility (`0 < Φ'(t) < V_-(t)`), positive singular mass
   `e(t) > 0`, positive leading ODE factor `2 e(t) Φ'(t) > 0`, and non-zero curvature
   `Φ''(t) = -(2/3) sin t < 0` throughout `(0, π/2)`, and
4. the closed-form mass amplitude formula, doubled energy ODE, and nonlinear second-order
   free-boundary ODE via `riemannShock_of_isGeneralizedSingularSol`. -/
theorem nondegenerateSingularShock_joint_witness :
    let P := coldPlasmaHarmonicShockProfile
    P = riemannSingularShockProfile 1 (5 / 8) 1 0 0 0 P.Φ P.e ∧
    IsClassicalColdPlasmaSol P.ρₘ P.Vₘ P.Eₘ Set.univ ∧
    IsClassicalColdPlasmaSol P.ρₚ P.Vₚ P.Eₚ Set.univ ∧
    IsPiecewiseC1Sides P ∧
    IsClassicalConservativeSolOnSides P ∧
    IsGeneralizedSingularSol P ∧
    ContDiff ℝ 2 P.Φ ∧
    ContDiff ℝ 1 P.e ∧
    (∀ t ≥ 0, P.e t = riemannShockAmplitude 1 (5 / 8) 1 0 0 0 0 (P.Φ t) t) ∧
    (∀ t ∈ Set.Ioo 0 (Real.pi / 2),
      0 < P.e t ∧
      IsGeometricEntropyAdmissible (charVelocity 1 1 0 t) (charVelocity (5 / 8) 0 0 t)
        (deriv P.Φ t) ∧
      0 < 2 * P.e t * deriv P.Φ t ∧
      deriv (deriv P.Φ) t < 0 ∧
      deriv P.Φ t *
        (2 * ((5 / 8 - 1) * P.Φ t + -(charField (5 / 8) 0 0 t - charField 1 1 0 t)) *
            deriv (deriv P.Φ) t +
          (5 / 8 - 1) * deriv P.Φ t ^ 2 +
          deriv (fun s ↦ -(charField (5 / 8) 0 0 s - charField 1 1 0 s)) t *
            deriv P.Φ t -
          ((5 / 8 * 0 ^ 2 + 0 ^ 2) - (1 * 1 ^ 2 + 0 ^ 2))) =
        -(5 / 8 * charVelocity (5 / 8) 0 0 t ^ 3 - 1 * charVelocity 1 1 0 t ^ 3)) := by
  intro P
  have hP_eq : P = riemannSingularShockProfile 1 (5 / 8) 1 0 0 0 P.Φ P.e := by
    dsimp only [P]
    ext <;> simp [charVelocity_def, charField_def]
  have hΦ2 : ContDiff ℝ 2 P.Φ := contDiff_const.mul Real.contDiff_sin
  have he1 : ContDiff ℝ 1 P.e := contDiff_const.mul Real.contDiff_sin
  have hsol_riem :
      IsGeneralizedSingularSol (riemannSingularShockProfile 1 (5 / 8) 1 0 0 0 P.Φ P.e) := by
    rw [← hP_eq]
    exact coldPlasmaHarmonicShockProfile_isGeneralizedSingularSol
  have hfull := riemannShock_of_isGeneralizedSingularSol
    zero_lt_one (by norm_num : (0 : ℝ) < 5 / 8) hΦ2 he1 hsol_riem
  dsimp only at hfull
  have hdΦ : deriv P.Φ = fun t ↦ 2 / 3 * Real.cos t := by
    ext t
    dsimp only [P]
    simp only [coldPlasmaHarmonicShockProfile_Φ]
    exact ((Real.hasDerivAt_sin t).const_mul (2 / 3 : ℝ)).deriv
  have hddΦ : deriv (deriv P.Φ) = fun t ↦ -(2 / 3 * Real.sin t) := by
    rw [hdΦ]
    ext t
    rw [((Real.hasDerivAt_cos t).const_mul (2 / 3 : ℝ)).deriv]
    ring
  refine ⟨hP_eq, coldPlasmaHarmonicShockProfile_isFullColdPlasmaSol.1,
    coldPlasmaHarmonicShockProfile_isFullColdPlasmaSol.2,
    coldPlasmaHarmonicShockProfile_isPiecewiseC1Sides,
    coldPlasmaHarmonicShockProfile_isClassical,
    coldPlasmaHarmonicShockProfile_isGeneralizedSingularSol,
    hΦ2, he1, hfull.1, fun t ht ↦ ?_⟩
  have hsin : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [Real.pi_pos, ht.2])
  have hcos : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht.1], ht.2⟩
  have hVm : charVelocity 1 1 0 t = Real.cos t := by simp [charVelocity_def]
  have hVp : charVelocity (5 / 8) 0 0 t = 0 := by simp [charVelocity_def]
  have hdΦ_t : deriv P.Φ t = 2 / 3 * Real.cos t := congr_fun hdΦ t
  have hddΦ_t : deriv (deriv P.Φ) t = -(2 / 3 * Real.sin t) := congr_fun hddΦ t
  have he_t : P.e t = 3 / 4 * Real.sin t := rfl
  refine ⟨by rw [he_t]; positivity, ?_, by rw [he_t, hdΦ_t]; positivity, by rw [hddΦ_t]; linarith,
    hfull.2.2 t ht.1⟩
  rw [hVm, hVp, hdΦ_t, isGeometricEntropyAdmissible_of_gt hcos]
  exact ⟨by positivity, by linarith⟩

/-- Positive-initial-amplitude joint witness: `entropyAdmissibleShockProfile` (`e₀ = 1/3 > 0`,
`e(t) = 1/3 + 3 t > 0`, `Φ(t) = t`) satisfies `IsPiecewiseC1Sides`,
`IsClassicalConservativeSolOnSides`, `IsGeneralizedSingularSol`, strict geometric entropy
admissibility `0 < 1 < 2`, and both generalized Rankine–Hugoniot ODEs for all `t > 0`. -/
theorem positiveInitialDelta_joint_witness :
    let P := entropyAdmissibleShockProfile
    0 < P.e₀ ∧
    IsGeometricEntropyAdmissible 2 0 1 ∧
    IsPiecewiseC1Sides P ∧
    IsClassicalConservativeSolOnSides P ∧
    IsGeneralizedSingularSol P ∧
    ∀ t > 0,
      HasDerivAt P.e 3 t ∧
      HasDerivAt (fun s ↦ P.e s * deriv P.Φ s ^ 2 / 2) (3 / 2) t := by
  intro P
  have hΦ2 : ContDiff ℝ 2 P.Φ := contDiff_id
  have he1 : ContDiff ℝ 1 P.e := contDiff_const.add (contDiff_const.mul contDiff_id)
  refine ⟨by dsimp only [P]; simp, ?_, entropyAdmissibleShockProfile_isPiecewiseC1Sides,
    entropyAdmissibleShockProfile_isClassical,
    entropyAdmissibleShockProfile_isGeneralizedSingularSol, fun t ht ↦ ?_⟩
  · rw [isGeometricEntropyAdmissible_of_gt (by norm_num)]
    norm_num
  · have hrh := generalizedRankineHugoniot_of_isGeneralizedSingularSol
      entropyAdmissibleShockProfile_isGeneralizedSingularSol hΦ2 he1
      entropyAdmissibleShockProfile_isPiecewiseC1Sides ht
    refine ⟨hrh.1.congr_deriv ?_, hrh.2.congr_deriv ?_⟩
    · simp; norm_num
    · simp; norm_num

end Papers.arxiv_2602_03463
