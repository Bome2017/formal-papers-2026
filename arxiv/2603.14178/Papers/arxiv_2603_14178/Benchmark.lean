module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hafida Abbas, Abdelhalim Azzouz, Gauhar
   Rahman, Khidir Shaib Mohamed, "A fractional variational problem on a continuous-discrete time
   scale: coercivity and weak solvability", arXiv:2603.14178v2, https://arxiv.org/abs/2603.14178.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.GagliardoHilbert.Lipschitz

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Affine Assembly Benchmark on $(0, 1)$ (Section 5.2)

This module formalizes the exact continuous--continuous Gagliardo energy benchmark for the affine
profile $v(x) = x$ on $(0, 1)$ from Section 5.2 (`\eqref{eq:affine-benchmark}`, lines 866–872) of
Hafida Abbas, Abdelhalim Azzouz, Gauhar Rahman, and Khidir Shaib Mohamed, *A fractional variational
problem on a continuous-discrete time scale: coercivity and weak solvability*
(`arXiv:2603.14178v2`).

## Main declarations

- `Papers.«arxiv-2603.14178».affine_energy_benchmark_integral`: exact double-integral evaluation
  $\int_0^1 \int_0^1 |x - y|^2 / |x - y|^{1 + 2\alpha}\,dy\,dx =
  \frac{2}{(2 - 2\alpha)(3 - 2\alpha)}$ for $\alpha < 1$.
- `Papers.«arxiv-2603.14178».gagliardoSeminormSq_id_Ioo_benchmark`: corresponding exact evaluation
  of `gagliardoSeminormSq α (Set.Ioo (0 : ℝ) 1)` on the canonical `GagliardoH` representative of
  `id`.

## Source correspondence

Formalizes Section 5.2, Eq. (5.6) (`\label{eq:affine-benchmark}`, lines 866–872 of
`A_non_local_transmission.tex`) of Hafida Abbas, Abdelhalim Azzouz, Gauhar Rahman, and Khidir
Shaib Mohamed, *A fractional variational problem on a continuous-discrete time scale: coercivity and
weak solvability* (`arXiv:2603.14178v2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2603_14178

open MeasureTheory

/-- Section 5.2 affine assembly benchmark (`\eqref{eq:affine-benchmark}`, lines 866–872):
for $\alpha < 1$, the continuous-continuous Gagliardo energy of $v(x) = x$ on $(0, 1)$ satisfies
$\int_0^1 \int_0^1 |x - y|^2 / |x - y|^{1 + 2\alpha}\,dy\,dx =
\frac{2}{(2 - 2\alpha)(3 - 2\alpha)}$. -/
theorem affine_energy_benchmark_integral {α : ℝ} (hα : α < 1) :
    (∫ x in Set.Ioo (0 : ℝ) 1, ∫ y in Set.Ioo (0 : ℝ) 1,
      |x - y| ^ 2 / |x - y| ^ (1 + 2 * α)) =
      2 / ((2 - 2 * α) * (3 - 2 * α)) := by
  have h1α : (-1 : ℝ) < 1 - 2 * α := by linarith
  have h2α : (-1 : ℝ) < 2 - 2 * α := by linarith
  have h2α_ne : (2 - 2 * α : ℝ) ≠ 0 := by linarith
  have h3α_ne : (3 - 2 * α : ℝ) ≠ 0 := by linarith
  have hpow_sub : ∀ {t : ℝ}, 0 < t → t ^ 2 / t ^ (1 + 2 * α) = t ^ (1 - 2 * α) := by
    intro t ht
    rw [← Real.rpow_two t, ← Real.rpow_sub ht]
    congr 1
    ring
  have hinner : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      (∫ y in Set.Ioo (0 : ℝ) 1, |x - y| ^ 2 / |x - y| ^ (1 + 2 * α)) =
        (x ^ (2 - 2 * α) + (1 - x) ^ (2 - 2 * α)) / (2 - 2 * α) := by
    intro x hx
    have hint_left_aux :
        IntervalIntegrable (fun y : ℝ ↦ (x - y) ^ (1 - 2 * α)) volume 0 x := by
      have h :=
        (intervalIntegral.intervalIntegrable_rpow' (a := x) (b := 0) h1α).comp_sub_left
          x eNorm_ne_top
      rw [sub_self, sub_zero] at h
      exact h
    have heq_left : Set.EqOn (fun y : ℝ ↦ (x - y) ^ (1 - 2 * α))
        (fun y : ℝ ↦ |x - y| ^ 2 / |x - y| ^ (1 + 2 * α)) (Set.uIoo 0 x) := by
      intro y hy
      rw [Set.uIoo_of_le hx.1.le] at hy
      have hxy : 0 < x - y := sub_pos.mpr hy.2
      dsimp only
      rw [abs_of_pos hxy]
      exact (hpow_sub hxy).symm
    have hint_left :
        IntervalIntegrable (fun y : ℝ ↦ |x - y| ^ 2 / |x - y| ^ (1 + 2 * α)) volume 0 x :=
      hint_left_aux.congr_uIoo heq_left
    have hint_right_aux :
        IntervalIntegrable (fun y : ℝ ↦ (y - x) ^ (1 - 2 * α)) volume x 1 := by
      have h :=
        (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1 - x) h1α).comp_sub_right
          x eNorm_ne_top
      rw [zero_add, sub_add_cancel] at h
      exact h
    have heq_right : Set.EqOn (fun y : ℝ ↦ (y - x) ^ (1 - 2 * α))
        (fun y : ℝ ↦ |x - y| ^ 2 / |x - y| ^ (1 + 2 * α)) (Set.uIoo x 1) := by
      intro y hy
      rw [Set.uIoo_of_le hx.2.le] at hy
      have hyx : 0 < y - x := sub_pos.mpr hy.1
      dsimp only
      rw [abs_sub_comm, abs_of_pos hyx]
      exact (hpow_sub hyx).symm
    have hint_right :
        IntervalIntegrable (fun y : ℝ ↦ |x - y| ^ 2 / |x - y| ^ (1 + 2 * α)) volume x 1 :=
      hint_right_aux.congr_uIoo heq_right
    have hval_left : (∫ y in (0 : ℝ)..x, |x - y| ^ 2 / |x - y| ^ (1 + 2 * α)) =
        x ^ (2 - 2 * α) / (2 - 2 * α) := by
      rw [intervalIntegral.integral_congr_uIoo heq_left.symm,
        intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ (1 - 2 * α)) x,
        sub_zero, sub_self, integral_rpow (Or.inl h1α),
        show (1 - 2 * α + 1 : ℝ) = 2 - 2 * α by ring, Real.zero_rpow h2α_ne, sub_zero]
    have hval_right : (∫ y in x..1, |x - y| ^ 2 / |x - y| ^ (1 + 2 * α)) =
        (1 - x) ^ (2 - 2 * α) / (2 - 2 * α) := by
      rw [intervalIntegral.integral_congr_uIoo heq_right.symm,
        intervalIntegral.integral_comp_sub_right (fun t : ℝ ↦ t ^ (1 - 2 * α)) x,
        sub_self, integral_rpow (Or.inl h1α),
        show (1 - 2 * α + 1 : ℝ) = 2 - 2 * α by ring, Real.zero_rpow h2α_ne, sub_zero]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right,
      hval_left, hval_right, ← add_div]
  have hint_x : IntervalIntegrable (fun x : ℝ ↦ x ^ (2 - 2 * α)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' h2α
  have hint_one_sub_x :
      IntervalIntegrable (fun x : ℝ ↦ (1 - x) ^ (2 - 2 * α)) volume 0 1 := by
    have h :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 1) (b := 0) h2α).comp_sub_left
        1 eNorm_ne_top
    rw [sub_self, sub_zero] at h
    exact h
  have hx_int : (∫ x in (0 : ℝ)..1, x ^ (2 - 2 * α)) = 1 / (3 - 2 * α) := by
    rw [integral_rpow (Or.inl h2α), Real.one_rpow,
      show (2 - 2 * α + 1 : ℝ) = 3 - 2 * α by ring, Real.zero_rpow h3α_ne, sub_zero]
  have h1x_int : (∫ x in (0 : ℝ)..1, (1 - x) ^ (2 - 2 * α)) = 1 / (3 - 2 * α) := by
    rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ (2 - 2 * α)) 1,
      sub_zero, sub_self, integral_rpow (Or.inl h2α), Real.one_rpow,
      show (2 - 2 * α + 1 : ℝ) = 3 - 2 * α by ring, Real.zero_rpow h3α_ne, sub_zero]
  rw [setIntegral_congr_fun measurableSet_Ioo hinner,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_div, intervalIntegral.integral_add hint_x hint_one_sub_x,
    hx_int, h1x_int, ← add_div, one_add_one_eq_two, div_div, mul_comm (3 - 2 * α)]

/-- Section 5.2 affine assembly benchmark (`\eqref{eq:affine-benchmark}`, lines 866–872):
the exact Gagliardo seminorm squared of `id` on $(0, 1)$ is
$\frac{2}{(2 - 2\alpha)(3 - 2\alpha)}$. -/
theorem gagliardoSeminormSq_id_Ioo_benchmark {α : ℝ} (hα : α < 1) :
    gagliardoSeminormSq α (Set.Ioo (0 : ℝ) 1)
        (GagliardoH.ofLipschitzWith hα (Metric.isBounded_Ioo 0 1) LipschitzWith.id) =
      2 / ((2 - 2 * α) * (3 - 2 * α)) := by
  let v : GagliardoH α (Set.Ioo (0 : ℝ) 1) :=
    GagliardoH.ofLipschitzWith hα (Metric.isBounded_Ioo 0 1) LipschitzWith.id
  change gagliardoSeminormSq α (Set.Ioo (0 : ℝ) 1) v = 2 / ((2 - 2 * α) * (3 - 2 * α))
  have hae : (v.toLp : ℝ → ℝ) =ᵐ[(volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)] id :=
    GagliardoH.coeFn_ofLipschitzWith (Ω := Set.Ioo (0 : ℝ) 1) hα
      (Metric.isBounded_Ioo 0 1) LipschitzWith.id
  rw [gagliardoSeminormSq_real_eq_integral]
  have houter : (fun x : ℝ ↦ ∫ y in Set.Ioo (0 : ℝ) 1,
        (v.toLp x - v.toLp y) ^ 2 / |x - y| ^ (1 + 2 * α)) =ᵐ[
      (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)]
      fun x : ℝ ↦ ∫ y in Set.Ioo (0 : ℝ) 1, |x - y| ^ 2 / |x - y| ^ (1 + 2 * α) := by
    filter_upwards [hae] with x hx
    refine integral_congr_ae ?_
    filter_upwards [hae] with y hy
    rw [hx, hy, id_eq, id_eq, ← sq_abs]
  rw [integral_congr_ae houter, affine_energy_benchmark_integral hα]

end Papers.arxiv_2603_14178
