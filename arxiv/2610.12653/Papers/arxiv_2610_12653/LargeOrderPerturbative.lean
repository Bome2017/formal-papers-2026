module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Borinsky, Jury Radkovski, Suriyah
   Rajalingam Kannagi, "Tropical QFT and the sine-Gordon model", arXiv:2610.12653 (v1),
   https://arxiv.org/abs/2610.12653. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.HeppBound
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lukyanov--Zamolodchikov Comparison and Quadratic-Subtracted Perturbative Expansion

Formalization of Sections 3.11 and 3.12 (Lukyanov--Zamolodchikov one-point integral convergence,
graph power counting, quadratic-subtracted loop-order PDE, classical `ħ → 0⁺` limit, and Borel
transform poles) of Borinsky, Radkovski, and Rajalingam Kannagi, "Tropical QFT and the sine-Gordon
model" (`arXiv:2610.12653v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff Graph

namespace Papers.arxiv_2610_12653

/-! ### Section 1 (3.11): Lukyanov--Zamolodchikov one-point integral convergence -/

/-- The Lukyanov--Zamolodchikov parameter `ξ_LZ = g^2 / (8π - g^2)`. -/
noncomputable def lzXi (g : ℝ) : ℝ := g ^ 2 / (8 * Real.pi - g ^ 2)

/-- Unfolding equality for `lzXi`. -/
theorem lzXi_def : lzXi = fun g : ℝ ↦ g ^ 2 / (8 * Real.pi - g ^ 2) := by funext g; rw [lzXi]

/-- Pointwise evaluation formula for `lzXi`. -/
@[simp, grind =] theorem lzXi_apply (g : ℝ) : lzXi g = g ^ 2 / (8 * Real.pi - g ^ 2) := by rw [lzXi]

/-- Positivity of `lzXi g` when `0 < g^2 < 8π`. -/
theorem lzXi_pos {g : ℝ} (hg0 : 0 < g ^ 2) (hg8 : g ^ 2 < 8 * Real.pi) : 0 < lzXi g :=
  div_pos hg0 (sub_pos.mpr hg8)

/-- Bound `lzXi g < 1` when `0 < g^2 < 4π`. -/
theorem lzXi_lt_one {g : ℝ} (hg4 : g ^ 2 < 4 * Real.pi) : lzXi g < 1 := by
  rw [lzXi_apply, div_lt_one (by linarith [Real.pi_pos])]; linarith [Real.pi_pos]

/-- Integrand of the exponent in the Lukyanov--Zamolodchikov one-point formula. -/
noncomputable def lzIntegrand (a g t : ℝ) : ℝ :=
  (Real.sinh (a * g * t / (4 * Real.pi)) ^ 2 /
    (2 * Real.sinh (g ^ 2 * t / (8 * Real.pi)) * Real.sinh t *
      Real.cosh ((1 - g ^ 2 / (8 * Real.pi)) * t)) -
    a ^ 2 / (4 * Real.pi) * Real.exp (-2 * t)) / t

/-- Unfolding equality for `lzIntegrand`. -/
theorem lzIntegrand_def (a g : ℝ) : lzIntegrand a g = fun t ↦
    (Real.sinh (a * g * t / (4 * Real.pi)) ^ 2 /
      (2 * Real.sinh (g ^ 2 * t / (8 * Real.pi)) * Real.sinh t *
        Real.cosh ((1 - g ^ 2 / (8 * Real.pi)) * t)) -
      a ^ 2 / (4 * Real.pi) * Real.exp (-2 * t)) / t := by funext t; rw [lzIntegrand]

/-- Pointwise evaluation formula for `lzIntegrand`. -/
@[simp, grind =] theorem lzIntegrand_apply (a g t : ℝ) : lzIntegrand a g t =
    (Real.sinh (a * g * t / (4 * Real.pi)) ^ 2 /
      (2 * Real.sinh (g ^ 2 * t / (8 * Real.pi)) * Real.sinh t *
        Real.cosh ((1 - g ^ 2 / (8 * Real.pi)) * t)) -
      a ^ 2 / (4 * Real.pi) * Real.exp (-2 * t)) / t := by rw [lzIntegrand]

/-- Gamma-function prefactor in the Lukyanov--Zamolodchikov one-point formula. -/
noncomputable def lzGammaPrefactor (a m g : ℝ) : ℝ :=
  (m * Real.Gamma ((1 + lzXi g) / 2) * Real.Gamma (1 - lzXi g / 2) /
    (4 * Real.sqrt Real.pi)) ^ (a ^ 2 / (4 * Real.pi))

/-- Unfolding equality for `lzGammaPrefactor`. -/
theorem lzGammaPrefactor_def : lzGammaPrefactor = fun a m g ↦
    (m * Real.Gamma ((1 + lzXi g) / 2) * Real.Gamma (1 - lzXi g / 2) /
      (4 * Real.sqrt Real.pi)) ^ (a ^ 2 / (4 * Real.pi)) := by
  funext a m g; rw [lzGammaPrefactor]

/-- Pointwise evaluation formula for `lzGammaPrefactor`. -/
@[simp, grind =] theorem lzGammaPrefactor_apply (a m g : ℝ) : lzGammaPrefactor a m g =
    (m * Real.Gamma ((1 + lzXi g) / 2) * Real.Gamma (1 - lzXi g / 2) /
      (4 * Real.sqrt Real.pi)) ^ (a ^ 2 / (4 * Real.pi)) := by rw [lzGammaPrefactor]

/-- Full Lukyanov--Zamolodchikov one-point right-hand side (`\eqref{eq:LZ_one_point}`). -/
noncomputable def lzFormula (a m g : ℝ) : ℝ :=
  lzGammaPrefactor a m g * Real.exp (∫ t in Ioi (0 : ℝ), lzIntegrand a g t)

/-- Unfolding equality for `lzFormula`. -/
theorem lzFormula_def : lzFormula = fun a m g ↦
    lzGammaPrefactor a m g * Real.exp (∫ t in Ioi (0 : ℝ), lzIntegrand a g t) := by
  funext a m g; rw [lzFormula]

/-- Pointwise evaluation formula for `lzFormula`. -/
@[simp, grind =] theorem lzFormula_apply (a m g : ℝ) : lzFormula a m g =
    lzGammaPrefactor a m g * Real.exp (∫ t in Ioi (0 : ℝ), lzIntegrand a g t) := by
  rw [lzFormula]

/-- Positivity of `lzGammaPrefactor a m g` for `0 < m` and `0 < g^2 < 4π`. -/
theorem lzGammaPrefactor_pos {a m g : ℝ} (hm : 0 < m) (hg0 : 0 < g ^ 2)
    (hg4 : g ^ 2 < 4 * Real.pi) : 0 < lzGammaPrefactor a m g := by
  have hxi0 : 0 < lzXi g := lzXi_pos hg0 (hg4.trans (by linarith [Real.pi_pos]))
  have hxi1 : lzXi g < 1 := lzXi_lt_one hg4
  have := Real.Gamma_pos_of_pos (by linarith : 0 < (1 + lzXi g) / 2)
  have := Real.Gamma_pos_of_pos (by linarith : 0 < 1 - lzXi g / 2)
  have := Real.sqrt_pos.mpr Real.pi_pos
  rw [lzGammaPrefactor_apply]; exact Real.rpow_pos_of_pos (by positivity) _

/-- Positivity of `lzFormula a m g` for `0 < m` and `0 < g^2 < 4π`. -/
theorem lzFormula_pos {a m g : ℝ} (hm : 0 < m) (hg0 : 0 < g ^ 2)
    (hg4 : g ^ 2 < 4 * Real.pi) : 0 < lzFormula a m g :=
  mul_pos (lzGammaPrefactor_pos hm hg0 hg4) (Real.exp_pos _)

private lemma cosh_sub_one_eq (x : ℝ) : Real.cosh x - 1 = 2 * Real.sinh (x / 2) ^ 2 := by
  have h1 : Real.exp (x / 2) ^ 2 = Real.exp x := by rw [sq, ← Real.exp_add]; ring_nf
  have h2 : Real.exp (-(x / 2)) ^ 2 = Real.exp (-x) := by rw [sq, ← Real.exp_add]; ring_nf
  have h3 : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by rw [← Real.exp_add]; simp
  rw [Real.cosh_eq, Real.sinh_eq]; linear_combination -h1 / 2 - h2 / 2 + h3

private lemma abs_sinh_le_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    |Real.sinh x| ≤ Real.cosh 1 * |x| := by
  rw [Real.abs_sinh]
  rcases eq_or_lt_of_le (abs_nonneg x) with ha | hpos
  · simp [← ha]
  · obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh hpos
      Real.continuous_sinh.continuousOn fun y _ ↦ Real.hasDerivAt_sinh y
    rw [Real.sinh_zero, sub_zero, sub_zero, eq_div_iff hpos.ne'] at hs
    have hle : Real.cosh ξ ≤ Real.cosh 1 :=
      Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg hξ.1.le, abs_one]; exact hξ.2.le.trans hx)
    rw [← hs]; exact mul_le_mul_of_nonneg_right hle (abs_nonneg x)

private lemma abs_sinh_sub_le_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    |Real.sinh x - x| ≤ Real.cosh 1 ^ 2 / 2 * |x| ^ 3 := by
  have hodd : |Real.sinh x - x| = Real.sinh |x| - |x| := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (sub_nonneg.mpr (Real.self_le_sinh_iff.mpr h))]
    · rw [abs_of_nonpos h, abs_of_nonpos
        (by linarith [Real.self_le_sinh_iff.mpr (neg_nonneg.mpr h), Real.sinh_neg x]),
        Real.sinh_neg]; ring
  rw [hodd]
  rcases eq_or_lt_of_le (abs_nonneg x) with ha | hpos
  · simp [← ha]
  · obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope (fun y ↦ Real.sinh y - y)
      (fun y ↦ Real.cosh y - 1) hpos (Real.continuous_sinh.sub continuous_id).continuousOn
      fun y _ ↦ (Real.hasDerivAt_sinh y).sub (hasDerivAt_id y)
    simp only [Real.sinh_zero, sub_zero, eq_div_iff hpos.ne'] at hs
    have hξ2 : |ξ / 2| ≤ 1 := abs_le.mpr ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    have h1 := abs_sinh_le_of_abs_le_one hξ2
    rw [Real.abs_sinh, abs_of_nonneg (by linarith [hξ.1] : 0 ≤ ξ / 2)] at h1
    have hsq : Real.sinh (ξ / 2) ^ 2 ≤ (Real.cosh 1 * (|x| / 2)) ^ 2 :=
      pow_le_pow_left₀ (Real.sinh_nonneg_iff.mpr (by linarith [hξ.1]))
        (h1.trans (mul_le_mul_of_nonneg_left (by linarith [hξ.2]) (Real.cosh_pos 1).le)) 2
    have hc : Real.cosh ξ - 1 ≤ Real.cosh 1 ^ 2 / 2 * |x| ^ 2 := by
      rw [cosh_sub_one_eq]; linarith [show 2 * (Real.cosh 1 * (|x| / 2)) ^ 2 =
        Real.cosh 1 ^ 2 / 2 * |x| ^ 2 by ring]
    rw [← hs]; exact (mul_le_mul_of_nonneg_right hc (abs_nonneg x)).trans_eq (by ring)

private lemma abs_sinh_le_exp_abs (x : ℝ) : |Real.sinh x| ≤ Real.exp |x| := by
  rw [Real.sinh_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 : Real.exp x ≤ Real.exp |x| := Real.exp_le_exp.mpr (le_abs_self x)
  have h2 : Real.exp (-x) ≤ Real.exp |x| := Real.exp_le_exp.mpr (neg_le_abs x)
  have hb : |Real.exp x - Real.exp (-x)| ≤ 2 * Real.exp |x| :=
    abs_sub_le_iff.mpr ⟨by linarith [Real.exp_pos (-x)], by linarith [Real.exp_pos x]⟩
  linarith

private lemma sinh_ge_mul_exp {c x : ℝ} (hx : c ≤ x) :
    ((1 - Real.exp (-2 * c)) / 2) * Real.exp x ≤ Real.sinh x := by
  have hexp : Real.exp (-2 * x) ≤ Real.exp (-2 * c) := Real.exp_le_exp.mpr (by linarith)
  have hprod : Real.exp (-2 * x) * Real.exp x = Real.exp (-x) := by rw [← Real.exp_add]; ring_nf
  rw [Real.sinh_eq]; linarith [mul_le_mul_of_nonneg_right (by linarith :
    (1 - Real.exp (-2 * c)) / 2 ≤ (1 - Real.exp (-2 * x)) / 2) (Real.exp_pos x).le]

private lemma lzIntegrand_aestronglyMeasurable (a g : ℝ) :
    AEStronglyMeasurable (lzIntegrand a g) (volume.restrict (Ioi 0)) := by
  rw [lzIntegrand_def]
  exact (((((Real.continuous_sinh.measurable.comp (by fun_prop)).pow_const 2).div
    (((measurable_const.mul (Real.continuous_sinh.measurable.comp (by fun_prop))).mul
      Real.continuous_sinh.measurable).mul
      (Real.continuous_cosh.measurable.comp (by fun_prop)))).sub
    (measurable_const.mul (Real.continuous_exp.measurable.comp (by fun_prop)))).div
    measurable_id).aestronglyMeasurable

private lemma lz_Ioc_bound {u v w t : ℝ} (hu : |u| ≤ 1) (hv0 : 0 < v) (hv1 : v ≤ 1)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    |Real.sinh (u * t) ^ 2 / (2 * Real.sinh (v * t) * Real.sinh t * Real.cosh (w * t)) -
        u ^ 2 / (2 * v)| / t ≤
      let K := Real.cosh 1
      (K ^ 2 / 2 * (K + 1) + u ^ 2 / v * (K ^ 2 / 2 * K ^ 2 + K ^ 2 / 2 * K + K ^ 2 / 2)) /
        (2 * v) := by
  let K := Real.cosh 1
  have hK1 : 1 ≤ K := Real.one_le_cosh 1
  have hut : |u * t| ≤ t := by rw [abs_mul, abs_of_pos ht0]; nlinarith
  have hvt : |v * t| ≤ t := by rw [abs_mul, abs_of_pos hv0, abs_of_pos ht0]; nlinarith
  have htt : |t| ≤ 1 := by rwa [abs_of_pos ht0]
  have hwt : |w * t| ≤ 1 := by rw [abs_mul, abs_of_nonneg hw0, abs_of_pos ht0]; nlinarith
  have hs_u : |Real.sinh (u * t) ^ 2 - (u * t) ^ 2| ≤ K ^ 2 / 2 * (K + 1) * t ^ 4 := by
    have h1 := abs_sinh_sub_le_of_abs_le_one (hut.trans ht1)
    have h2 := abs_sinh_le_of_abs_le_one (hut.trans ht1)
    have h3 : |Real.sinh (u * t) + u * t| ≤ (K + 1) * t := (abs_add_le _ _).trans (by nlinarith)
    rw [show Real.sinh (u * t) ^ 2 - (u * t) ^ 2 =
      (Real.sinh (u * t) - u * t) * (Real.sinh (u * t) + u * t) by ring, abs_mul]
    exact (mul_le_mul h1 h3 (abs_nonneg _) (by positivity)).trans (by
      calc (K ^ 2 / 2 * |u * t| ^ 3) * ((K + 1) * t)
          ≤ (K ^ 2 / 2 * t ^ 3) * ((K + 1) * t) := by gcongr
        _ = K ^ 2 / 2 * (K + 1) * t ^ 4 := by ring)
  have hs_v : |Real.sinh (v * t) - v * t| ≤ K ^ 2 / 2 * t ^ 3 :=
    (abs_sinh_sub_le_of_abs_le_one (hvt.trans ht1)).trans (by gcongr)
  have hs_t : |Real.sinh t - t| ≤ K ^ 2 / 2 * t ^ 3 := by
    simpa [abs_of_pos ht0] using abs_sinh_sub_le_of_abs_le_one htt
  have hs_st : |Real.sinh t| ≤ K * t := by
    simpa [abs_of_pos ht0] using abs_sinh_le_of_abs_le_one htt
  have hc_w : |Real.cosh (w * t)| ≤ K := by
    rw [abs_of_pos (Real.cosh_pos _), Real.cosh_le_cosh, abs_one]; exact hwt
  have hc_w1 : |Real.cosh (w * t) - 1| ≤ K ^ 2 / 2 * t ^ 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_cosh _)), cosh_sub_one_eq]
    have hwt2 : |w * t / 2| ≤ t / 2 := by
      rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_mul, abs_of_nonneg hw0,
        abs_of_pos ht0]; nlinarith
    have hsq : Real.sinh (w * t / 2) ^ 2 ≤ (K * (t / 2)) ^ 2 := by
      rw [← sq_abs (Real.sinh (w * t / 2))]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sinh_le_of_abs_le_one (by linarith [hwt2])).trans (by gcongr)) 2
    linarith [show 2 * (K * (t / 2)) ^ 2 = K ^ 2 / 2 * t ^ 2 by ring]
  have hprod_err : |Real.sinh (v * t) * Real.sinh t * Real.cosh (w * t) - v * t ^ 2| ≤
      (K ^ 2 / 2 * K ^ 2 + K ^ 2 / 2 * K + K ^ 2 / 2) * t ^ 4 := by
    rw [show Real.sinh (v * t) * Real.sinh t * Real.cosh (w * t) - v * t ^ 2 =
      ((Real.sinh (v * t) - v * t) * Real.sinh t * Real.cosh (w * t) +
        v * t * (Real.sinh t - t) * Real.cosh (w * t)) + v * t ^ 2 * (Real.cosh (w * t) - 1)
      by ring]
    have hvt2 : |v * t ^ 2| ≤ t ^ 2 := by
      rw [abs_mul, abs_of_pos hv0, abs_of_pos (sq_pos_of_pos ht0)]; nlinarith [sq_pos_of_pos ht0]
    have h1 := mul_le_mul (mul_le_mul hs_v hs_st (abs_nonneg _) (by positivity)) hc_w
      (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul (mul_le_mul hvt hs_t (abs_nonneg _) ht0.le) hc_w
      (abs_nonneg _) (by positivity)
    have h3 := mul_le_mul hvt2 hc_w1 (abs_nonneg _) (by positivity)
    have htri : |((Real.sinh (v * t) - v * t) * Real.sinh t * Real.cosh (w * t) +
        v * t * (Real.sinh t - t) * Real.cosh (w * t)) + v * t ^ 2 * (Real.cosh (w * t) - 1)| ≤
        (|(Real.sinh (v * t) - v * t) * Real.sinh t * Real.cosh (w * t)| +
          |v * t * (Real.sinh t - t) * Real.cosh (w * t)|) +
          |v * t ^ 2 * (Real.cosh (w * t) - 1)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    simp only [abs_mul] at htri h2 h3; linarith
  let D := 2 * Real.sinh (v * t) * Real.sinh t * Real.cosh (w * t)
  have hD_lb : 2 * v * t ^ 2 ≤ D := by
    dsimp [D]; rw [show 2 * v * t ^ 2 = 2 * (v * t) * t * 1 by ring]
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
      (Real.self_le_sinh_iff.mpr (mul_pos hv0 ht0).le) zero_le_two)
      (Real.self_le_sinh_iff.mpr ht0.le) ht0.le (by positivity))
      (Real.one_le_cosh _) zero_le_one (by positivity)
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD_lb
  have hnum : |Real.sinh (u * t) ^ 2 - u ^ 2 / (2 * v) * D| ≤
      (K ^ 2 / 2 * (K + 1) + u ^ 2 / v * (K ^ 2 / 2 * K ^ 2 + K ^ 2 / 2 * K + K ^ 2 / 2)) *
        t ^ 4 := by
    rw [show Real.sinh (u * t) ^ 2 - u ^ 2 / (2 * v) * D =
      (Real.sinh (u * t) ^ 2 - (u * t) ^ 2) -
        (u ^ 2 / v) * (Real.sinh (v * t) * Real.sinh t * Real.cosh (w * t) - v * t ^ 2) by
      dsimp [D]; field_simp; ring]
    have htri := abs_sub (Real.sinh (u * t) ^ 2 - (u * t) ^ 2)
      ((u ^ 2 / v) * (Real.sinh (v * t) * Real.sinh t * Real.cosh (w * t) - v * t ^ 2))
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ u ^ 2 / v)] at htri
    nlinarith [mul_le_mul_of_nonneg_left hprod_err (by positivity : 0 ≤ u ^ 2 / v)]
  rw [show Real.sinh (u * t) ^ 2 / D - u ^ 2 / (2 * v) =
    (Real.sinh (u * t) ^ 2 - u ^ 2 / (2 * v) * D) / D by field_simp, abs_div, abs_of_pos hD_pos,
    div_div]
  have hden : 2 * v * t ^ 3 ≤ D * t :=
    (mul_le_mul_of_nonneg_right hD_lb ht0.le).trans_eq' (by ring)
  refine (div_le_div₀ (by positivity) hnum (by positivity) hden).trans ?_
  rw [show ((K ^ 2 / 2 * (K + 1) + u ^ 2 / v * (K ^ 2 / 2 * K ^ 2 + K ^ 2 / 2 * K +
      K ^ 2 / 2)) * t ^ 4) / (2 * v * t ^ 3) =
      ((K ^ 2 / 2 * (K + 1) + u ^ 2 / v * (K ^ 2 / 2 * K ^ 2 + K ^ 2 / 2 * K +
        K ^ 2 / 2)) / (2 * v)) * t by field_simp]
  exact mul_le_of_le_one_right (by positivity) ht1

private lemma lzIntegrand_integrableOn_Ioc {a g : ℝ} (hg0 : 0 < g ^ 2)
    (hg8 : g ^ 2 < 8 * Real.pi) (hag : |a * g| < 4 * Real.pi) :
    IntegrableOn (lzIntegrand a g) (Ioc 0 1) := by
  let u := a * g / (4 * Real.pi); let v := g ^ 2 / (8 * Real.pi); let w := 1 - v
  have hv0 : 0 < v := div_pos hg0 (by positivity)
  have hv1 : v < 1 := (div_lt_one (by positivity)).mpr hg8
  have hu1 : |u| < 1 := by
    simpa [u, abs_div, abs_of_pos (by positivity : 0 < 4 * Real.pi)] using
      (div_lt_one (by positivity : 0 < 4 * Real.pi)).mpr hag
  have huv : u ^ 2 / (2 * v) = a ^ 2 / (4 * Real.pi) := by
    have hg : g ≠ 0 := fun h ↦ by simp [h] at hg0
    dsimp [u, v]; field_simp [Real.pi_ne_zero]; ring
  let K := Real.cosh 1
  let B0 : ℝ :=
    (K ^ 2 / 2 * (K + 1) + u ^ 2 / v * (K ^ 2 / 2 * K ^ 2 + K ^ 2 / 2 * K + K ^ 2 / 2)) /
      (2 * v) + 2 * (a ^ 2 / (4 * Real.pi))
  refine (integrableOn_const (C := B0) measure_Ioc_lt_top.ne).mono'
    ((lzIntegrand_aestronglyMeasurable a g).mono_measure
      (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ⟨ht0, ht1⟩
  have h1 := lz_Ioc_bound (w := w) hu1.le hv0 hv1.le (by linarith) (by linarith) ht0 ht1
  have h2 : |a ^ 2 / (4 * Real.pi) * (1 - Real.exp (-2 * t))| / t ≤
      2 * (a ^ 2 / (4 * Real.pi)) := by
    have hge := Real.add_one_le_exp (-2 * t)
    have hle := Real.exp_le_one_iff.mpr (by linarith : -2 * t ≤ 0)
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ a ^ 2 / (4 * Real.pi)),
      abs_of_nonneg (by linarith), div_le_iff₀ ht0]
    nlinarith [show 0 ≤ a ^ 2 / (4 * Real.pi) by positivity]
  rw [Real.norm_eq_abs, lzIntegrand_apply, abs_div, abs_of_pos ht0,
    show a * g * t / (4 * Real.pi) = u * t by dsimp [u]; ring,
    show g ^ 2 * t / (8 * Real.pi) = v * t by dsimp [v]; ring,
    show (1 - g ^ 2 / (8 * Real.pi)) * t = w * t from rfl,
    show Real.sinh (u * t) ^ 2 / (2 * Real.sinh (v * t) * Real.sinh t * Real.cosh (w * t)) -
      a ^ 2 / (4 * Real.pi) * Real.exp (-2 * t) =
      (Real.sinh (u * t) ^ 2 / (2 * Real.sinh (v * t) * Real.sinh t * Real.cosh (w * t)) -
        u ^ 2 / (2 * v)) + a ^ 2 / (4 * Real.pi) * (1 - Real.exp (-2 * t)) by rw [huv]; ring]
  have hdiv : |Real.sinh (u * t) ^ 2 / (2 * Real.sinh (v * t) * Real.sinh t * Real.cosh (w * t)) -
      u ^ 2 / (2 * v) + a ^ 2 / (4 * Real.pi) * (1 - Real.exp (-2 * t))| / t ≤
      (|Real.sinh (u * t) ^ 2 / (2 * Real.sinh (v * t) * Real.sinh t * Real.cosh (w * t)) -
        u ^ 2 / (2 * v)| + |a ^ 2 / (4 * Real.pi) * (1 - Real.exp (-2 * t))|) / t :=
    div_le_div_of_nonneg_right (abs_add_le _ _) ht0.le
  rw [add_div] at hdiv; dsimp [B0, K] at *; linarith

private lemma lzIntegrand_integrableOn_Ioi {a g : ℝ} (hg0 : 0 < g ^ 2)
    (hg8 : g ^ 2 < 8 * Real.pi) (hag : |a * g| < 4 * Real.pi) :
    IntegrableOn (lzIntegrand a g) (Ioi 1) := by
  let u := a * g / (4 * Real.pi); let v := g ^ 2 / (8 * Real.pi); let w := 1 - v
  have hv0 : 0 < v := div_pos hg0 (by positivity)
  have hv1 : v < 1 := (div_lt_one (by positivity)).mpr hg8
  have hu1 : |u| < 1 := by
    simpa [u, abs_div, abs_of_pos (by positivity : 0 < 4 * Real.pi)] using
      (div_lt_one (by positivity : 0 < 4 * Real.pi)).mpr hag
  let c1 := (1 - Real.exp (-2 * v)) / 2; let c2 := (1 - Real.exp (-2)) / 2
  have hc1 : 0 < c1 := by
    dsimp [c1]; linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * v < 0)]
  have hc2 : 0 < c2 := by
    dsimp [c2]; linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-2 : ℝ) < 0)]
  let Cden := c1 * c2; have hCden : 0 < Cden := mul_pos hc1 hc2
  let s1 := 2 * |u| - 2; have hs1 : s1 < 0 := by dsimp [s1]; linarith
  refine (((integrableOn_exp_mul_Ioi hs1 1).const_mul Cden⁻¹).add
    ((integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 1).const_mul
      (a ^ 2 / (4 * Real.pi)))).mono'
    ((lzIntegrand_aestronglyMeasurable a g).mono_measure
      (Measure.restrict_mono (Ioi_subset_Ioi zero_le_one) le_rfl)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht1 : 1 < t)
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hs_u : Real.sinh (u * t) ^ 2 ≤ Real.exp (2 * |u| * t) := by
    rw [← sq_abs (Real.sinh (u * t))]
    exact (pow_le_pow_left₀ (abs_nonneg _) (abs_sinh_le_exp_abs (u * t)) 2).trans_eq
      (by rw [sq, ← Real.exp_add, abs_mul, abs_of_pos ht0]; ring_nf)
  have hD_lb : Cden * Real.exp (2 * t) ≤
      2 * Real.sinh (v * t) * Real.sinh t * Real.cosh (w * t) := by
    have hv_lb := sinh_ge_mul_exp (by nlinarith : v ≤ v * t)
    have ht_lb : c2 * Real.exp t ≤ Real.sinh t := by
      simpa [mul_one] using sinh_ge_mul_exp (c := 1) ht1.le
    have hw_lb : (1 / 2 : ℝ) * Real.exp (w * t) ≤ Real.cosh (w * t) := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-(w * t))]
    have hexp2 : Real.exp (v * t) * Real.exp t * Real.exp (w * t) = Real.exp (2 * t) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [w]; ring
    calc Cden * Real.exp (2 * t) = 2 * (c1 * Real.exp (v * t)) * (c2 * Real.exp t) *
          ((1 / 2 : ℝ) * Real.exp (w * t)) := by dsimp [Cden]; rw [← hexp2]; ring
      _ ≤ _ := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hv_lb zero_le_two) ht_lb
          (mul_nonneg hc2.le (Real.exp_pos _).le) (by positivity)) hw_lb
          (mul_nonneg (by norm_num) (Real.exp_pos _).le) (by positivity)
  have hD_pos : 0 < 2 * Real.sinh (v * t) * Real.sinh t * Real.cosh (w * t) :=
    mul_pos (mul_pos (mul_pos two_pos (Real.sinh_pos_iff.mpr (mul_pos hv0 ht0)))
      (Real.sinh_pos_iff.mpr ht0)) (Real.cosh_pos _)
  have hterm1 : Real.sinh (u * t) ^ 2 /
      (2 * Real.sinh (v * t) * Real.sinh t * Real.cosh (w * t)) ≤ Cden⁻¹ * Real.exp (s1 * t) := by
    refine (div_le_div₀ (Real.exp_pos _).le hs_u (by positivity) hD_lb).trans_eq ?_
    rw [div_eq_mul_inv, mul_inv_rev, ← Real.exp_neg, mul_left_comm,
      ← mul_assoc (Real.exp (-(2 * t))), ← Real.exp_add, mul_comm _ Cden⁻¹]
    dsimp [s1]; ring_nf
  have hterm2 : |Real.sinh (u * t) ^ 2 /
      (2 * Real.sinh (v * t) * Real.sinh t * Real.cosh (w * t)) -
      a ^ 2 / (4 * Real.pi) * Real.exp (-2 * t)| ≤
      Cden⁻¹ * Real.exp (s1 * t) + a ^ 2 / (4 * Real.pi) * Real.exp (-2 * t) :=
    (abs_sub _ _).trans (add_le_add
      (by rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hD_pos.le)]; exact hterm1)
      (by rw [abs_of_nonneg (by positivity)]))
  rw [Real.norm_eq_abs, lzIntegrand_apply, abs_div, abs_of_pos ht0,
    show a * g * t / (4 * Real.pi) = u * t by dsimp [u]; ring,
    show g ^ 2 * t / (8 * Real.pi) = v * t by dsimp [v]; ring,
    show (1 - g ^ 2 / (8 * Real.pi)) * t = w * t from rfl]
  simpa using (div_le_self (by positivity) ht1.le).trans hterm2

/-- Convergence (`IntegrableOn` on `Ioi 0`) of the Lukyanov--Zamolodchikov integral
`\eqref{eq:LZ_one_point}` whenever `0 < g^2 < 8π` and `|a * g| < 4π`. -/
theorem lzIntegrand_integrableOn {a g : ℝ} (hg0 : 0 < g ^ 2) (hg8 : g ^ 2 < 8 * Real.pi)
    (hag : |a * g| < 4 * Real.pi) : IntegrableOn (lzIntegrand a g) (Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact (lzIntegrand_integrableOn_Ioc hg0 hg8 hag).union
    (lzIntegrand_integrableOn_Ioi hg0 hg8 hag)

/-! ### Section 2 (3.12): Power counting & quadratic-subtracted perturbative expansion -/

/-- Euler characteristic `|V(G)| - |E(G)| + L(G) = 1` for connected finite `G`
(`\eqref{eq:alphapowercounting}`). -/
theorem graph_euler_characteristic_int {α : Type*} {β : Type*} (G : Graph α β)
    [Finite V(G)] [Finite E(G)] (hconn : G.Connected) :
    (V(G).ncard : ℤ) - (E(G).ncard : ℤ) + (G.cyclomaticNumber : ℤ) = 1 := by
  have hadd := G.ncard_vertexSet_add_cyclomaticNumber
  have hc := Graph.componentCount_eq_one_iff.mpr hconn
  omega

/-- Dimension-`D` power-counting exponent `|V| - |E| + (D/2) L = 1 - (ε/2) L` with `ε = 2 - D`
(`\eqref{eq:alphapowercounting}`). -/
theorem graph_power_counting_exponent {α : Type*} {β : Type*} (G : Graph α β)
    [Finite V(G)] [Finite E(G)] (hconn : G.Connected) (D : ℝ) :
    (V(G).ncard : ℝ) - (E(G).ncard : ℝ) + (D / 2) * (G.cyclomaticNumber : ℝ) =
      1 - ((2 - D) / 2) * (G.cyclomaticNumber : ℝ) := by
  have heul : (V(G).ncard : ℝ) - (E(G).ncard : ℝ) + (G.cyclomaticNumber : ℝ) = 1 := by
    exact_mod_cast graph_euler_characteristic_int G hconn
  linarith

/-- Connection between power counting and the superficial degree `G.heppOmegaEval D`. -/
theorem graph_power_counting_heppOmega {α : Type*} {β : Type*} (G : Graph α β)
    [Finite V(G)] [Finite E(G)] (hconn : G.Connected) (D : ℝ) :
    (V(G).ncard : ℝ) - G.heppOmegaEval D = 1 - ((2 - D) / 2) * (G.cyclomaticNumber : ℝ) := by
  rw [Graph.heppOmegaEval_apply]; linarith [graph_power_counting_exponent G hconn D]

/-- Multiplicative `α`-weight identity `\eqref{eq:alphapowercounting}` on connected finite
graphs. -/
theorem graph_alpha_power_counting {α : Type*} {β : Type*} (G : Graph α β)
    [Finite V(G)] [Finite E(G)] (hconn : G.Connected) {a : ℝ} (ha : 0 < a) (D : ℝ) :
    a ^ (V(G).ncard : ℝ) * a ^ (-(E(G).ncard : ℝ)) *
        a ^ ((D / 2) * (G.cyclomaticNumber : ℝ)) =
      a ^ (1 - ((2 - D) / 2) * (G.cyclomaticNumber : ℝ)) := by
  rw [← Real.rpow_add ha, ← Real.rpow_add ha]
  congr 1; rw [← sub_eq_add_neg]; exact graph_power_counting_exponent G hconn D

/-- At `D = 2`, every amputated connected graph carries overall power `α^1 = α`. -/
theorem graph_alpha_power_counting_two {α : Type*} {β : Type*} (G : Graph α β)
    [Finite V(G)] [Finite E(G)] (hconn : G.Connected) {a : ℝ} (ha : 0 < a) :
    a ^ (V(G).ncard : ℝ) * a ^ (-(E(G).ncard : ℝ)) *
        a ^ ((2 / 2 : ℝ) * (G.cyclomaticNumber : ℝ)) = a := by
  rw [graph_alpha_power_counting G hconn ha 2]; simp

/-- Tree-level quadratic-subtracted coefficient `F_0(x, t) = -e^t (1 - cos x - x^2 / 2)`. -/
noncomputable def hatF0 (x t : ℝ) : ℝ := -Real.exp t * (1 - Real.cos x - x ^ 2 / 2)

/-- Unfolding equality for `hatF0`. -/
theorem hatF0_def : hatF0 = fun x t ↦ -Real.exp t * (1 - Real.cos x - x ^ 2 / 2) := by
  funext x t; rw [hatF0]

/-- Pointwise evaluation formula for `hatF0`. -/
@[simp, grind =] theorem hatF0_apply (x t : ℝ) :
    hatF0 x t = -Real.exp t * (1 - Real.cos x - x ^ 2 / 2) := by rw [hatF0]

/-- Tree-level quadratic-subtracted coefficient in `(x, α_ren)` coordinates. -/
noncomputable def hatF0Alpha (x α : ℝ) : ℝ := -α * (1 - Real.cos x - x ^ 2 / 2)

/-- Unfolding equality for `hatF0Alpha`. -/
theorem hatF0Alpha_def : hatF0Alpha = fun x α ↦ -α * (1 - Real.cos x - x ^ 2 / 2) := by
  funext x α; rw [hatF0Alpha]

/-- Pointwise evaluation formula for `hatF0Alpha`. -/
@[simp, grind =] theorem hatF0Alpha_apply (x α : ℝ) :
    hatF0Alpha x α = -α * (1 - Real.cos x - x ^ 2 / 2) := by rw [hatF0Alpha]

/-- Coordinate change `hatF0 x t = hatF0Alpha x (exp t)`. -/
theorem hatF0_eq_hatF0Alpha (x t : ℝ) : hatF0 x t = hatF0Alpha x (Real.exp t) := by
  rw [hatF0_apply, hatF0Alpha_apply]

/-- Position- and time-dependent effective mass `M(x, t) = 1 - e^t (1 - cos x)`
(`\eqref{eq:Mdef}`). -/
noncomputable def instantonMassM (x t : ℝ) : ℝ := 1 - Real.exp t * (1 - Real.cos x)

/-- Unfolding equality for `instantonMassM`. -/
theorem instantonMassM_def : instantonMassM = fun x t ↦ 1 - Real.exp t * (1 - Real.cos x) := by
  funext x t; rw [instantonMassM]

/-- Pointwise evaluation formula for `instantonMassM`. -/
@[simp, grind =] theorem instantonMassM_apply (x t : ℝ) :
    instantonMassM x t = 1 - Real.exp t * (1 - Real.cos x) := by rw [instantonMassM]

/-- Effective mass in `(x, α_ren)` coordinates: `1 - α_ren (1 - cos x)`. -/
noncomputable def instantonMassMAlpha (x α : ℝ) : ℝ := 1 - α * (1 - Real.cos x)

/-- Unfolding equality for `instantonMassMAlpha`. -/
theorem instantonMassMAlpha_def : instantonMassMAlpha = fun x α ↦ 1 - α * (1 - Real.cos x) := by
  funext x α; rw [instantonMassMAlpha]

/-- Pointwise evaluation formula for `instantonMassMAlpha`. -/
@[simp, grind =] theorem instantonMassMAlpha_apply (x α : ℝ) :
    instantonMassMAlpha x α = 1 - α * (1 - Real.cos x) := by rw [instantonMassMAlpha]

/-- Spatial derivative `∂_x M(x, t) = -e^t sin x`. -/
noncomputable def instantonMassMx (x t : ℝ) : ℝ := -Real.exp t * Real.sin x

/-- Unfolding equality for `instantonMassMx`. -/
theorem instantonMassMx_def : instantonMassMx = fun x t ↦ -Real.exp t * Real.sin x := by
  funext x t; rw [instantonMassMx]

/-- Pointwise evaluation formula for `instantonMassMx`. -/
@[simp, grind =] theorem instantonMassMx_apply (x t : ℝ) :
    instantonMassMx x t = -Real.exp t * Real.sin x := by rw [instantonMassMx]

/-- Time derivative `∂_t M(x, t) = -e^t (1 - cos x)`. -/
noncomputable def instantonMassMt (x t : ℝ) : ℝ := -Real.exp t * (1 - Real.cos x)

/-- Unfolding equality for `instantonMassMt`. -/
theorem instantonMassMt_def : instantonMassMt = fun x t ↦ -Real.exp t * (1 - Real.cos x) := by
  funext x t; rw [instantonMassMt]

/-- Pointwise evaluation formula for `instantonMassMt`. -/
@[simp, grind =] theorem instantonMassMt_apply (x t : ℝ) :
    instantonMassMt x t = -Real.exp t * (1 - Real.cos x) := by rw [instantonMassMt]

/-- Exact algebraic relation `M(x, t) - ∂_t M(x, t) = 1`. -/
theorem instantonMassM_sub_Mt_eq_one (x t : ℝ) :
    instantonMassM x t - instantonMassMt x t = 1 := by
  rw [instantonMassM_apply, instantonMassMt_apply]; ring

/-- Reflection symmetry `M(-x, t) = M(x, t)`. -/
theorem instantonMassM_neg_left (x t : ℝ) : instantonMassM (-x) t = instantonMassM x t := by
  simp [instantonMassM_apply]

/-- Smoothness of `instantonMassM` on `ℝ × ℝ`. -/
theorem contDiff_instantonMassM : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ instantonMassM p.1 p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ instantonMassM p.1 p.2) =
    fun p ↦ 1 - Real.exp p.2 * (1 - Real.cos p.1) from rfl]
  exact contDiff_const.sub ((Real.contDiff_exp.comp contDiff_snd).mul
    (contDiff_const.sub (Real.contDiff_cos.comp contDiff_fst)))

/-- Partial derivative of `instantonMassM` with respect to `x`. -/
theorem hasDerivAt_instantonMassM_x (x t : ℝ) :
    HasDerivAt (fun y ↦ instantonMassM y t) (instantonMassMx x t) x := by
  rw [show (fun y ↦ instantonMassM y t) = fun y ↦ 1 - Real.exp t * (1 - Real.cos y) from rfl,
    instantonMassMx_apply]
  have hd : HasDerivAt (fun y : ℝ ↦ 1 - Real.cos y) (Real.sin x) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x)).congr_deriv (by ring)
  exact ((hasDerivAt_const x (1 : ℝ)).sub (hd.const_mul (Real.exp t))).congr_deriv (by ring)

/-- Partial derivative of `instantonMassM` with respect to `t`. -/
theorem hasDerivAt_instantonMassM_t (x t : ℝ) :
    HasDerivAt (fun s ↦ instantonMassM x s) (instantonMassMt x t) t := by
  rw [show (fun s ↦ instantonMassM x s) = fun s ↦ 1 - Real.exp s * (1 - Real.cos x) from rfl,
    instantonMassMt_apply]
  exact ((hasDerivAt_const t (1 : ℝ)).sub ((Real.hasDerivAt_exp t).mul_const _)).congr_deriv
    (by ring)

/-- One-loop quadratic-subtracted coefficient `F_1(x, t)` (`\eqref{eq:F1}`). -/
noncomputable def hatF1 (x t : ℝ) : ℝ :=
  Real.exp t * ((x ^ 2 / 4) * t - ((1 - Real.cos x) / 2) * Real.log (instantonMassM x t))

/-- Unfolding equality for `hatF1`. -/
theorem hatF1_def : hatF1 = fun x t ↦
    Real.exp t * ((x ^ 2 / 4) * t - ((1 - Real.cos x) / 2) * Real.log (instantonMassM x t)) := by
  funext x t; rw [hatF1]

/-- Pointwise evaluation formula for `hatF1`. -/
@[simp, grind =] theorem hatF1_apply (x t : ℝ) : hatF1 x t =
    Real.exp t * ((x ^ 2 / 4) * t - ((1 - Real.cos x) / 2) * Real.log (instantonMassM x t)) := by
  rw [hatF1]

/-- One-loop quadratic-subtracted coefficient in `(x, α_ren)` coordinates
(`\eqref{eq:quadratic_subtracted_oneloop}`). -/
noncomputable def hatF1Alpha (x α : ℝ) : ℝ :=
  α * ((x ^ 2 / 4) * Real.log α - ((1 - Real.cos x) / 2) * Real.log (instantonMassMAlpha x α))

/-- Unfolding equality for `hatF1Alpha`. -/
theorem hatF1Alpha_def : hatF1Alpha = fun x α ↦ α * ((x ^ 2 / 4) * Real.log α -
    ((1 - Real.cos x) / 2) * Real.log (instantonMassMAlpha x α)) := by
  funext x α; rw [hatF1Alpha]

/-- Pointwise evaluation formula for `hatF1Alpha`. -/
@[simp, grind =] theorem hatF1Alpha_apply (x α : ℝ) : hatF1Alpha x α = α *
    ((x ^ 2 / 4) * Real.log α - ((1 - Real.cos x) / 2) * Real.log (instantonMassMAlpha x α)) := by
  rw [hatF1Alpha]

/-- Coordinate change `hatF1 x t = hatF1Alpha x (exp t)`. -/
theorem hatF1_eq_hatF1Alpha (x t : ℝ) : hatF1 x t = hatF1Alpha x (Real.exp t) := by
  simp [hatF1_apply, hatF1Alpha_apply, instantonMassMAlpha_apply, instantonMassM_apply]

/-- First `x`-derivative of `hatF0`. -/
theorem hasDerivAt_hatF0_x (x t : ℝ) :
    HasDerivAt (fun y ↦ hatF0 y t) (-Real.exp t * (Real.sin x - x)) x := by
  rw [show (fun y ↦ hatF0 y t) = fun y ↦ -Real.exp t * (1 - Real.cos y - y ^ 2 / 2) from rfl]
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
    simpa using (hasDerivAt_pow 2 x).div_const 2
  exact ((((hasDerivAt_const x 1).sub (Real.hasDerivAt_cos x)).sub hpow).congr_deriv
    (by ring)).const_mul (-Real.exp t)

/-- Second `x`-derivative of `hatF0` equals `e^t (1 - cos x)`. -/
theorem hasDerivAt_hatF0_dx (x t : ℝ) :
    HasDerivAt (fun y ↦ deriv (fun z ↦ hatF0 z t) y) (Real.exp t * (1 - Real.cos x)) x := by
  rw [show (fun y ↦ deriv (fun z ↦ hatF0 z t) y) = fun y ↦ -Real.exp t * (Real.sin y - y) from
    funext fun y ↦ (hasDerivAt_hatF0_x y t).deriv]
  exact (((Real.hasDerivAt_sin x).sub (hasDerivAt_id x)).const_mul (-Real.exp t)).congr_deriv
    (by ring)

/-- Exact identity `1 - ∂_x² F_0(x, t) = M(x, t)` (`\eqref{eq:Mdef}`). -/
theorem one_sub_hatF0_dxx_eq_M (x t : ℝ) :
    1 - deriv (fun y ↦ deriv (fun z ↦ hatF0 z t) y) x = instantonMassM x t := by
  rw [(hasDerivAt_hatF0_dx x t).deriv, instantonMassM_apply]

/-- `t`-derivative of `hatF0` and vanishing of `(-2 + 2 ∂_t) hatF0`. -/
theorem hatF0_op_zero (x t : ℝ) :
    HasDerivAt (hatF0 x) (hatF0 x t) t ∧ -2 * hatF0 x t + 2 * deriv (hatF0 x) t = 0 := by
  have hd : HasDerivAt (hatF0 x) (hatF0 x t) t := by
    simpa [hatF0_def] using (Real.hasDerivAt_exp t).neg.mul_const (1 - Real.cos x - x ^ 2 / 2)
  exact ⟨hd, by rw [hd.deriv]; ring⟩

/-- `t`-derivative of `hatF1` and `L = 1` tropical loop equation
(`\eqref{eq:trloopas}` at `L = 1`). -/
theorem hatF1_solves_loop1 {x t : ℝ} (hM : 0 < instantonMassM x t) :
    HasDerivAt (hatF1 x)
        (hatF1 x t + Real.exp t * (x ^ 2 / 4 -
          ((1 - Real.cos x) / 2) * (instantonMassMt x t / instantonMassM x t))) t ∧
      instantonMassM x t *
          (-2 * hatF1 x t + 2 * deriv (hatF1 x) t - deriv (hatF0 x) t) =
        deriv (fun y ↦ deriv (fun z ↦ hatF0 z t) y) x := by
  have hlog := (hasDerivAt_instantonMassM_t x t).log hM.ne'
  have hinner : HasDerivAt
      (fun s ↦ (x ^ 2 / 4) * s - ((1 - Real.cos x) / 2) * Real.log (instantonMassM x s))
      (x ^ 2 / 4 - ((1 - Real.cos x) / 2) * (instantonMassMt x t / instantonMassM x t)) t :=
    (((hasDerivAt_id t).const_mul (x ^ 2 / 4)).sub (hlog.const_mul ((1 - Real.cos x) / 2)))
      |>.congr_deriv (by ring)
  have hd : HasDerivAt (hatF1 x)
      (hatF1 x t + Real.exp t * (x ^ 2 / 4 -
        ((1 - Real.cos x) / 2) * (instantonMassMt x t / instantonMassM x t))) t :=
    ((Real.hasDerivAt_exp t).mul hinner).congr_deriv (by rw [hatF1_apply])
  refine ⟨hd, ?_⟩
  rw [hd.deriv, (hatF0_op_zero x t).1.deriv, (hasDerivAt_hatF0_dx x t).deriv, hatF0_apply]
  have hne : instantonMassM x t ≠ 0 := hM.ne'
  have hMdiff := instantonMassM_sub_Mt_eq_one x t
  have hstep : instantonMassM x t *
      (-2 * hatF1 x t + 2 * (hatF1 x t + Real.exp t * (x ^ 2 / 4 -
        (1 - Real.cos x) / 2 * (instantonMassMt x t / instantonMassM x t))) -
        -Real.exp t * (1 - Real.cos x - x ^ 2 / 2)) =
      Real.exp t * (1 - Real.cos x) * (instantonMassM x t - instantonMassMt x t) := by
    field_simp; ring
  rw [hstep, hMdiff, mul_one]

/-- `L`-loop recursive relation `\eqref{eq:trloopas}` at a point `(x, t)` with
`M = 1 - F_xx 0`. -/
def IsLoopOrderSolution (M : ℝ) (F F_t F_xx : ℕ → ℝ) : Prop :=
  ∀ L : ℕ, 1 ≤ L →
    M * (-2 * F L + 2 * F_t L - F_t (L - 1)) =
      F_xx (L - 1) +
        ∑ A ∈ Finset.Ico 1 L, F_xx A * (-2 * F (L - A) + 2 * F_t (L - A) - F_t (L - A - 1))

/-- Unfolding equality for `IsLoopOrderSolution`. -/
theorem IsLoopOrderSolution_def (M : ℝ) (F F_t F_xx : ℕ → ℝ) :
    IsLoopOrderSolution M F F_t F_xx ↔ ∀ L : ℕ, 1 ≤ L →
      M * (-2 * F L + 2 * F_t L - F_t (L - 1)) = F_xx (L - 1) +
        ∑ A ∈ Finset.Ico 1 L, F_xx A * (-2 * F (L - A) + 2 * F_t (L - A) - F_t (L - A - 1)) :=
  Iff.rfl

/-- `@[simp]` characterization of `IsLoopOrderSolution`. -/
@[simp, grind =] theorem IsLoopOrderSolution_iff (M : ℝ) (F F_t F_xx : ℕ → ℝ) :
    IsLoopOrderSolution M F F_t F_xx ↔ ∀ L : ℕ, 1 ≤ L →
      M * (-2 * F L + 2 * F_t L - F_t (L - 1)) = F_xx (L - 1) +
        ∑ A ∈ Finset.Ico 1 L, F_xx A * (-2 * F (L - A) + 2 * F_t (L - A) - F_t (L - A - 1)) :=
  Iff.rfl

/-- Exact equivalence in `PowerSeries ℝ` between `\eqref{eq:loopmult}` and
`\eqref{eq:trloopas}`. -/
theorem loopMultSeries_iff_isLoopOrderSolution {M : ℝ} {F F_t F_xx : ℕ → ℝ}
    (h0 : F_t 0 = F 0) (hM : M = 1 - F_xx 0) :
    (1 - PowerSeries.mk F_xx) *
        (PowerSeries.C (-2) * PowerSeries.mk F +
          (PowerSeries.C 2 - PowerSeries.X) * PowerSeries.mk F_t) =
      PowerSeries.X * PowerSeries.mk F_xx ↔ IsLoopOrderSolution M F F_t F_xx := by
  let P : PowerSeries ℝ := 1 - PowerSeries.mk F_xx
  let Q : PowerSeries ℝ :=
    PowerSeries.C (-2) * PowerSeries.mk F +
      (PowerSeries.C 2 - PowerSeries.X) * PowerSeries.mk F_t
  have hQ0 : PowerSeries.coeff 0 Q = 0 := by simp [Q, sub_mul, h0]
  have hQk : ∀ k : ℕ, 1 ≤ k → PowerSeries.coeff k Q = -2 * F k + 2 * F_t k - F_t (k - 1) := by
    intro k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
    simp [Q, sub_mul, PowerSeries.coeff_succ_X_mul]; ring
  have hP0 : PowerSeries.coeff 0 P = M := by simp [P, hM]
  have hPk : ∀ k : ℕ, 1 ≤ k → PowerSeries.coeff k P = -F_xx k := fun k hk ↦ by
    simp [P, Nat.pos_iff_ne_zero.mp hk]
  have hPQ0 : PowerSeries.coeff 0 (P * Q) = 0 := by simp [PowerSeries.coeff_mul, hQ0]
  have hR0 : PowerSeries.coeff 0 (PowerSeries.X * PowerSeries.mk F_xx) = 0 := by
    simp [PowerSeries.coeff_zero_X_mul]
  have hPQk : ∀ L : ℕ, 1 ≤ L → PowerSeries.coeff L (P * Q) =
      M * (-2 * F L + 2 * F_t L - F_t (L - 1)) -
        ∑ A ∈ Finset.Ico 1 L, F_xx A * (-2 * F (L - A) + 2 * F_t (L - A) - F_t (L - A - 1)) := by
    intro L hL
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a P * PowerSeries.coeff b Q) L,
      Finset.sum_range_succ, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hL]
    have hlast : PowerSeries.coeff L P * PowerSeries.coeff (L - L) Q = 0 := by simp [hQ0]
    have hfirst : PowerSeries.coeff 0 P * PowerSeries.coeff (L - 0) Q =
        M * (-2 * F L + 2 * F_t L - F_t (L - 1)) := by rw [Nat.sub_zero, hP0, hQk L hL]
    have hmid : ∑ k ∈ Finset.Ico 1 L, PowerSeries.coeff k P * PowerSeries.coeff (L - k) Q =
        -∑ A ∈ Finset.Ico 1 L,
          F_xx A * (-2 * F (L - A) + 2 * F_t (L - A) - F_t (L - A - 1)) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun A hA ↦ ?_
      have hLA : 1 ≤ L - A := Nat.sub_pos_of_lt (Finset.mem_Ico.mp hA).2
      rw [hPk A (Finset.mem_Ico.mp hA).1, hQk (L - A) hLA]; ring
    rw [hlast, hfirst, hmid]; ring
  have hRk : ∀ L : ℕ, 1 ≤ L → PowerSeries.coeff L (PowerSeries.X * PowerSeries.mk F_xx) =
      F_xx (L - 1) := fun L hL ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hL)
    simp [PowerSeries.coeff_succ_X_mul]
  rw [PowerSeries.ext_iff, IsLoopOrderSolution_iff]
  refine ⟨fun h L hL ↦ sub_eq_zero.mp ?_, fun h L ↦ ?_⟩
  · have hEq := h L; rw [hPQk L hL, hRk L hL] at hEq; linarith
  · rcases Nat.eq_zero_or_pos L with rfl | hL
    · exact hPQ0.trans hR0.symm
    · rw [hPQk L hL, hRk L hL]; linarith [h L hL]

/-- `N`-loop truncated quadratic-subtracted effective action
`\sum_{L=0}^N g^{2(L-1)} F_L`. -/
noncomputable def hatGammaTruncated (N : ℕ) (F : ℕ → ℝ → ℝ → ℝ) (φ α g : ℝ) : ℝ :=
  ∑ L ∈ Finset.range (N + 1), g ^ (2 * (L : ℤ) - 2) * F L (g * φ) (Real.log α)

/-- Unfolding equality for `hatGammaTruncated`. -/
theorem hatGammaTruncated_def (N : ℕ) (F : ℕ → ℝ → ℝ → ℝ) :
    hatGammaTruncated N F = fun φ α g ↦
      ∑ L ∈ Finset.range (N + 1), g ^ (2 * (L : ℤ) - 2) * F L (g * φ) (Real.log α) := by
  funext φ α g; rw [hatGammaTruncated]

/-- Pointwise evaluation formula for `hatGammaTruncated`. -/
@[simp, grind =] theorem hatGammaTruncated_apply (N : ℕ) (F : ℕ → ℝ → ℝ → ℝ) (φ α g : ℝ) :
    hatGammaTruncated N F φ α g =
      ∑ L ∈ Finset.range (N + 1), g ^ (2 * (L : ℤ) - 2) * F L (g * φ) (Real.log α) := by
  rw [hatGammaTruncated]

/-- Classical limit boundary condition `\eqref{eq:Boundary_Cond_ren_quadratic_subtracted}`:
`lim_{ħ→0⁺} ħ Γ̂_N(ħ^{-1/2} φ, α, ħ^{1/2} g) = -(α / g²) (1 - cos(g φ) - g² φ² / 2)`. -/
theorem tendsto_hbar_hatGammaTruncated (N : ℕ) (F : ℕ → ℝ → ℝ → ℝ)
    (hF0 : ∀ x t, F 0 x t = hatF0 x t) (φ : ℝ) {α g : ℝ} (hα : 0 < α) (hg : g ≠ 0) :
    Tendsto
      (fun hbar : ℝ ↦
        hbar * hatGammaTruncated N F (hbar ^ (-(1 / 2 : ℝ)) * φ) α (hbar ^ (1 / 2 : ℝ) * g))
      (𝓝[>] 0) (𝓝 (-(α / g ^ 2) * (1 - Real.cos (g * φ) - g ^ 2 * φ ^ 2 / 2))) := by
  have hev : (fun hbar : ℝ ↦
        hbar * hatGammaTruncated N F (hbar ^ (-(1 / 2 : ℝ)) * φ) α (hbar ^ (1 / 2 : ℝ) * g))
      =ᶠ[𝓝[>] 0] fun hbar : ℝ ↦
        -(α / g ^ 2) * (1 - Real.cos (g * φ) - g ^ 2 * φ ^ 2 / 2) +
          ∑ L ∈ Finset.Ico 1 (N + 1),
            hbar ^ L * (g ^ (2 * (L : ℤ) - 2) * F L (g * φ) (Real.log α)) := by
    filter_upwards [self_mem_nhdsWithin] with hbar (hh : 0 < hbar)
    have hprod : hbar ^ (1 / 2 : ℝ) * g * (hbar ^ (-(1 / 2 : ℝ)) * φ) = g * φ := by
      have hhpow : hbar ^ (1 / 2 : ℝ) * hbar ^ (-(1 / 2 : ℝ)) = 1 := by
        rw [← Real.rpow_add hh]; simp
      calc hbar ^ (1 / 2 : ℝ) * g * (hbar ^ (-(1 / 2 : ℝ)) * φ)
          = (hbar ^ (1 / 2 : ℝ) * hbar ^ (-(1 / 2 : ℝ))) * (g * φ) := by ring
        _ = g * φ := by rw [hhpow, one_mul]
    have hsq : (hbar ^ (1 / 2 : ℝ) * g) ^ (2 : ℤ) = hbar * g ^ 2 := by
      rw [zpow_two, ← sq, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hh.le]; norm_num
    have hpow_term : ∀ L : ℕ, hbar * (hbar ^ (1 / 2 : ℝ) * g) ^ (2 * (L : ℤ) - 2) =
        hbar ^ L * g ^ (2 * (L : ℤ) - 2) := by
      intro L
      have hz : (2 * (L : ℤ) - 2 : ℤ) = 2 * ((L : ℤ) - 1) := by ring
      have hL : hbar * hbar ^ ((L : ℤ) - 1) = (hbar ^ L : ℝ) := by
        rw [← zpow_natCast, ← zpow_one_add₀ hh.ne']; ring_nf
      have hg2 : (g ^ 2) ^ ((L : ℤ) - 1) = g ^ (2 * (L : ℤ) - 2) := by
        rw [← zpow_natCast g 2, ← zpow_mul]; congr 1; push_cast; ring
      have hpow1 : (hbar ^ (1 / 2 : ℝ) * g) ^ (2 * (L : ℤ) - 2) =
          hbar ^ ((L : ℤ) - 1) * g ^ (2 * (L : ℤ) - 2) :=
        calc (hbar ^ (1 / 2 : ℝ) * g) ^ (2 * (L : ℤ) - 2)
            = (hbar ^ (1 / 2 : ℝ) * g) ^ (2 * ((L : ℤ) - 1)) := by rw [hz]
          _ = hbar ^ ((L : ℤ) - 1) * (g ^ 2) ^ ((L : ℤ) - 1) := by rw [zpow_mul, hsq, mul_zpow]
          _ = hbar ^ ((L : ℤ) - 1) * g ^ (2 * (L : ℤ) - 2) := by rw [hg2]
      rw [hpow1, ← mul_assoc, hL]
    rw [hatGammaTruncated_apply, Finset.mul_sum, ← Nat.Ico_zero_eq_range,
      Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos N)]
    have h0 : hbar * ((hbar ^ (1 / 2 : ℝ) * g) ^ (2 * ((0 : ℕ) : ℤ) - 2) *
          F 0 (hbar ^ (1 / 2 : ℝ) * g * (hbar ^ (-(1 / 2 : ℝ)) * φ)) (Real.log α)) =
        -(α / g ^ 2) * (1 - Real.cos (g * φ) - g ^ 2 * φ ^ 2 / 2) := by
      rw [← mul_assoc, hpow_term 0, hprod, hF0, hatF0_apply, Real.exp_log hα, pow_zero, one_mul]
      have hg2 : g ^ 2 ≠ 0 := pow_ne_zero 2 hg
      have hpow2 : (g ^ (2 * ((0 : ℕ) : ℤ) - 2) : ℝ) = (g ^ 2)⁻¹ := by simp [zpow_neg]
      rw [hpow2]; field_simp [hg2]
    have hrest : ∑ L ∈ Finset.Ico 1 (N + 1), hbar * ((hbar ^ (1 / 2 : ℝ) * g) ^ (2 * (L : ℤ) - 2) *
          F L (hbar ^ (1 / 2 : ℝ) * g * (hbar ^ (-(1 / 2 : ℝ)) * φ)) (Real.log α)) =
        ∑ L ∈ Finset.Ico 1 (N + 1),
          hbar ^ L * (g ^ (2 * (L : ℤ) - 2) * F L (g * φ) (Real.log α)) :=
      Finset.sum_congr rfl fun L _ ↦ by rw [← mul_assoc, hpow_term L, hprod]; ring
    simpa [Nat.succ_eq_add_one] using congrArg₂ (· + ·) h0 hrest
  have hsum_gen : ∀ s : Finset ℕ, (∀ L ∈ s, L ≠ 0) →
      Tendsto
        (fun hbar : ℝ ↦ ∑ L ∈ s, hbar ^ L * (g ^ (2 * (L : ℤ) - 2) * F L (g * φ) (Real.log α)))
        (𝓝[>] 0) (𝓝 0) := by
    intro s hs; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have ha0 : a ≠ 0 := hs a (Finset.mem_insert_self a s)
      have hpa : Tendsto
          (fun hbar : ℝ ↦ hbar ^ a * (g ^ (2 * (a : ℤ) - 2) * F a (g * φ) (Real.log α)))
          (𝓝[>] 0) (𝓝 0) := by
        have hc0 : ContinuousAt (fun hbar : ℝ ↦ hbar ^ a) 0 := (continuous_pow a).continuousAt
        exact ((hc0.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).mul_const
          (g ^ (2 * (a : ℤ) - 2) * F a (g * φ) (Real.log α))).trans_eq (by simp [zero_pow ha0])
      simpa using hpa.add (ih fun L hL ↦ hs L (Finset.mem_insert_of_mem hL))
  have hsum := hsum_gen (Finset.Ico 1 (N + 1)) fun L hL ↦ by rw [Finset.mem_Ico] at hL; omega
  refine Tendsto.congr' hev.symm ?_
  simpa using tendsto_const_nhds.add hsum

/-- Formal Borel transform `\mathrm{B}` mapping `\sum_{L≥0} f_L g^{2L}` to
`\sum_{L≥0} (f_L / L!) z^L`. -/
noncomputable def borelTransform (f : ℕ → ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun L ↦ f L / (Nat.factorial L : ℝ)

/-- Unfolding equality for `borelTransform`. -/
theorem borelTransform_def :
    borelTransform = fun f ↦ PowerSeries.mk fun L ↦ f L / (Nat.factorial L : ℝ) := by
  funext f; rw [borelTransform]

/-- Coefficient formula for `borelTransform`. -/
@[simp, grind =] theorem borelTransform_coeff (f : ℕ → ℝ) (L : ℕ) :
    PowerSeries.coeff L (borelTransform f) = f L / (Nat.factorial L : ℝ) := by
  rw [borelTransform_def, PowerSeries.coeff_mk]

/-- Borel transform of a factorial-power sequence `c * L! * r^L` is the geometric series
`c / (1 - r z)`. -/
theorem borelTransform_factorial_series (c r : ℝ) :
    borelTransform (fun L ↦ c * (Nat.factorial L : ℝ) * r ^ L) =
      PowerSeries.C c * PowerSeries.mk (fun L ↦ r ^ L) := by
  ext L
  have hfac : (Nat.factorial L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero L)
  rw [borelTransform_coeff, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  field_simp

/-- Exact Borel-plane pole identity `(1 - r z) \mathrm{B}(c L! r^L) = c`. -/
theorem borelTransform_factorial_pole (c r : ℝ) :
    (1 - PowerSeries.C r * PowerSeries.X) *
        borelTransform (fun L ↦ c * (Nat.factorial L : ℝ) * r ^ L) = PowerSeries.C c := by
  rw [borelTransform_factorial_series]
  ext L
  cases L with
  | zero => simp [sub_mul]
  | succ m => simp [sub_mul, mul_assoc, PowerSeries.coeff_succ_X_mul]; ring

/-- Concrete non-zero witness for `IsLoopOrderSolution 1`: `F 0 = 1`, `F (L + 1) = 1 / 2`,
`F_t _ = 1`, and `F_xx _ = 0`. -/
theorem isLoopOrderSolution_nonempty_witness :
    let F : ℕ → ℝ := fun L ↦ if L = 0 then 1 else 1 / 2
    let F_t : ℕ → ℝ := fun _ ↦ 1
    let F_xx : ℕ → ℝ := fun _ ↦ 0
    IsLoopOrderSolution 1 F F_t F_xx ∧ (∀ L : ℕ, F L ≠ 0) ∧ F_t 0 = F 0 ∧ 1 = 1 - F_xx 0 := by
  intro F F_t F_xx
  refine ⟨fun L hL ↦ ?_, fun L ↦ ?_, rfl, by simp [F_xx]⟩
  · have hL0 : L ≠ 0 := by omega
    simp only [F, F_t, F_xx, hL0, ↓reduceIte, Finset.sum_const_zero, zero_mul, add_zero]
    ring
  · dsimp only [F]; split_ifs <;> norm_num

end Papers.arxiv_2610_12653
