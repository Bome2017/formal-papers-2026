module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Krauthgamer, Nir Petruschka, "Fast
   Nearest Neighbor Search for $\ell_p$ Metrics", arXiv:2603.21148 (v1),
   https://arxiv.org/abs/2603.21148. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21148.Defs
public import Mathlib.Basic.Real.Sign
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Mazur Map Distortion and Hölder Norm Reductions

This module formalizes the Mazur map, its two-sided distortion bounds on closed $\ell_p$ balls,
the boundary expansion counterexample outside the scaling ball, and the Hölder $\ell_p$ norm
equivalences from `arXiv:2603.21148v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_21148.mazurCoord`: coordinatewise signed power map
  $u \mapsto \mathrm{sign}(u) |u|^\alpha$.
* `Papers.arxiv_2603_21148.mazurMap`: unscaled Mazur map $M_{p, q} : \ell_p^d \to \ell_q^d$.
* `Papers.arxiv_2603_21148.scaledMazurMap` and `Papers.arxiv_2603_21148.scaledMazurInv`:
  the scaled Mazur map $M_{p, q} / ((p / q) C_0^{p / q - 1})$ and its exact inverse.
* `Papers.arxiv_2603_21148.shiftedScaledMazurMap` and
  `Papers.arxiv_2603_21148.shiftedScaledMazurInv`: shifted scaled Mazur map centered at a point
  $y \in \ell_p^d$ and its exact inverse.
* `Papers.arxiv_2603_21148.mazur_map_distortion`: two-sided distortion bounds on
  $B_{\ell_p}(0, C_0)$.
* `Papers.arxiv_2603_21148.mazur_map_dist_bounds`: distance-form two-sided bounds for the
  shifted scaled Mazur map.
* `Papers.arxiv_2603_21148.mazur_map_exceeds_radius_outside_ball`: one-dimensional witness
  showing that the scaled Mazur map strictly expands distances when one endpoint leaves
  $B_{\ell_p}(0, C_0)$.
* `Papers.arxiv_2603_21148.reindexLp`: coordinatewise identity reinterpretation
  $\ell_{p_1}^d \to \ell_{p_2}^d$.
* `Papers.arxiv_2603_21148.reindexLp_norm_le_of_le` and
  `Papers.arxiv_2603_21148.norm_le_card_rpow_mul_reindexLp`: monotonicity and Hölder
  comparisons between $\ell_{p_1}^d$ and $\ell_{p_2}^d$.
* `Papers.arxiv_2603_21148.lp_log_dim_two_equiv` and
  `Papers.arxiv_2603_21148.lp_small_dim_two_equiv`: factor-$2$ norm equivalences reducing
  large $p$ to $\log_2 d$ (for $d \ge 4$) or to $2$ (for $d \le 4$).

## Source correspondence

* Preliminaries (`preliminaries.tex:6-14`): `mazurCoord`, `mazurMap`, `mazurScale`,
  `scaledMazurMap`, `scaledMazurInv`, `shiftedScaledMazurMap`, `shiftedScaledMazurInv`
* Theorem `thm:mazur_map` (`preliminaries.tex:12-21`): `mazur_map_distortion`,
  `mazur_map_dist_bounds`
* Radius boundary check (`ANN.tex:101, 134`): `mazur_map_exceeds_radius_outside_ball`
* Hölder norm reductions (`intro.tex:77`, `ANN.tex:73`): `reindexLp`,
  `reindexLp_norm_le_of_le`, `norm_le_card_rpow_mul_reindexLp`, `lp_log_dim_two_equiv`,
  `lp_small_dim_two_equiv`

## Formalization Notes

`mazur_map_exceeds_radius_outside_ball` witnesses that the upper contraction bound of
`thm:mazur_map` fails as soon as one of the two points lies strictly outside the closed ball of
radius $C_0$, motivating the enlarged scaling radius when shifting by a cluster point.
-/

public section

namespace Papers.arxiv_2603_21148

open scoped ENNReal NNReal BigOperators Topology
open Metric Finset Filter Set

/-! ### 1. Coordinatewise Mazur Map and Scaled Mazur Map -/

/-- The coordinatewise signed power function $u \mapsto \mathrm{sign}(u) |u|^\alpha$. -/
noncomputable def mazurCoord (α u : ℝ) : ℝ :=
  Real.sign u * |u| ^ α

/-- Definitional unfolding of `mazurCoord`. -/
theorem mazurCoord_def (α u : ℝ) : mazurCoord α u = Real.sign u * |u| ^ α := by
  rfl

/-- `mazurCoord` vanishes at zero for every exponent. -/
@[simp]
theorem mazurCoord_zero (α : ℝ) : mazurCoord α 0 = 0 := by
  simp [mazurCoord_def]

/-- `mazurCoord` is an odd function of its scalar argument. -/
theorem mazurCoord_neg (α u : ℝ) : mazurCoord α (-u) = -mazurCoord α u := by
  simp [mazurCoord_def, Real.sign_neg]

/-- On non-negative inputs with positive exponent, `mazurCoord α u` equals $u^\alpha$. -/
theorem mazurCoord_of_nonneg {α u : ℝ} (hα : 0 < α) (hu : 0 ≤ u) :
    mazurCoord α u = u ^ α := by
  rcases hu.eq_or_lt with rfl | hpos
  · rw [mazurCoord_zero, Real.zero_rpow hα.ne']
  · rw [mazurCoord_def, Real.sign_of_pos hpos, one_mul, abs_of_pos hpos]

/-- On non-positive inputs with positive exponent, `mazurCoord α u` equals $-(-u)^\alpha$. -/
theorem mazurCoord_of_nonpos {α u : ℝ} (hα : 0 < α) (hu : u ≤ 0) :
    mazurCoord α u = -((-u) ^ α) := by
  have h := mazurCoord_of_nonneg hα (neg_nonneg.mpr hu)
  rw [mazurCoord_neg] at h
  linarith

/-- For a positive exponent $\alpha > 0$, $|\mathrm{mazurCoord}_\alpha(u)| = |u|^\alpha$. -/
theorem abs_mazurCoord {α u : ℝ} (hα : 0 < α) : |mazurCoord α u| = |u| ^ α := by
  rcases eq_or_ne u 0 with rfl | hne
  · simp [Real.zero_rpow hα.ne']
  · rw [mazurCoord_def, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg u) α)]
    rcases Real.sign_apply_eq_of_ne_zero u hne with h | h <;> simp [h]

/-- Composition of `mazurCoord` with reciprocal positive exponents recovers the input. -/
theorem mazurCoord_comp {α : ℝ} (hα : 0 < α) (u : ℝ) :
    mazurCoord (1 / α) (mazurCoord α u) = u := by
  have hα' : 0 < 1 / α := one_div_pos.mpr hα
  rcases lt_trichotomy u 0 with hneg | rfl | hpos
  · have hpos' : 0 < -u := neg_pos.mpr hneg
    rw [mazurCoord_of_nonpos hα hneg.le, mazurCoord_neg,
      mazurCoord_of_nonneg hα' (Real.rpow_nonneg hpos'.le α),
      ← Real.rpow_mul hpos'.le, mul_one_div_cancel hα.ne', Real.rpow_one, neg_neg]
  · simp
  · rw [mazurCoord_of_nonneg hα hpos.le,
      mazurCoord_of_nonneg hα' (Real.rpow_nonneg hpos.le α),
      ← Real.rpow_mul hpos.le, mul_one_div_cancel hα.ne', Real.rpow_one]

/-- The unscaled Mazur map $M_{p, q} : \ell_p^d \to \ell_q^d$ acting coordinatewise by
$u \mapsto \mathrm{sign}(u) |u|^{p/q}$. -/
noncomputable def mazurMap (p q : ℝ) {d : ℕ} (x : LpSpace p d) : LpSpace q d :=
  WithLp.toLp (ENNReal.ofReal q) (fun i ↦ mazurCoord (p / q) (x i))

/-- Definitional unfolding of `mazurMap`. -/
theorem mazurMap_def (p q : ℝ) {d : ℕ} (x : LpSpace p d) :
    mazurMap p q x = WithLp.toLp (ENNReal.ofReal q) (fun i ↦ mazurCoord (p / q) (x i)) := by
  rfl

/-- Coordinatewise evaluation of `mazurMap`. -/
@[simp]
theorem mazurMap_apply (p q : ℝ) {d : ℕ} (x : LpSpace p d) (i : Fin d) :
    mazurMap p q x i = mazurCoord (p / q) (x i) := by
  rfl

/-- The Lipschitz scaling factor $\frac{p}{q} C_0^{p/q - 1}$ for the Mazur map on
$B_{\ell_p}(0, C_0)$. -/
noncomputable def mazurScale (p q C₀ : ℝ) : ℝ :=
  (p / q) * C₀ ^ (p / q - 1)

/-- Definitional unfolding of `mazurScale`. -/
theorem mazurScale_def (p q C₀ : ℝ) : mazurScale p q C₀ = (p / q) * C₀ ^ (p / q - 1) := by
  rfl

/-- The scaling factor `mazurScale p q C₀` is strictly positive whenever $p, q, C_0 > 0$. -/
theorem mazurScale_pos {p q C₀ : ℝ} (hp : 0 < p) (hq : 0 < q) (hC₀ : 0 < C₀) :
    0 < mazurScale p q C₀ := by
  rw [mazurScale_def]
  exact mul_pos (div_pos hp hq) (Real.rpow_pos_of_pos hC₀ _)

/-- The scaled Mazur map $M_{p, q} / ((p / q) C_0^{p / q - 1}) : \ell_p^d \to \ell_q^d$. -/
noncomputable def scaledMazurMap (p q C₀ : ℝ) {d : ℕ} (x : LpSpace p d) : LpSpace q d :=
  WithLp.toLp (ENNReal.ofReal q) (fun i ↦ mazurCoord (p / q) (x i) / mazurScale p q C₀)

/-- Definitional unfolding of `scaledMazurMap`. -/
theorem scaledMazurMap_def (p q C₀ : ℝ) {d : ℕ} (x : LpSpace p d) :
    scaledMazurMap p q C₀ x =
      WithLp.toLp (ENNReal.ofReal q) (fun i ↦ mazurCoord (p / q) (x i) / mazurScale p q C₀) := by
  rfl

/-- Coordinatewise evaluation of `scaledMazurMap`. -/
@[simp]
theorem scaledMazurMap_apply (p q C₀ : ℝ) {d : ℕ} (x : LpSpace p d) (i : Fin d) :
    scaledMazurMap p q C₀ x i = mazurCoord (p / q) (x i) / mazurScale p q C₀ := by
  rfl

/-- Exact inverse of `scaledMazurMap`, mapping $\ell_q^d \to \ell_p^d$. -/
noncomputable def scaledMazurInv (p q C₀ : ℝ) {d : ℕ} (u : LpSpace q d) : LpSpace p d :=
  WithLp.toLp (ENNReal.ofReal p) (fun i ↦ mazurCoord (q / p) (mazurScale p q C₀ * u i))

/-- Definitional unfolding of `scaledMazurInv`. -/
theorem scaledMazurInv_def (p q C₀ : ℝ) {d : ℕ} (u : LpSpace q d) :
    scaledMazurInv p q C₀ u =
      WithLp.toLp (ENNReal.ofReal p) (fun i ↦ mazurCoord (q / p) (mazurScale p q C₀ * u i)) := by
  rfl

/-- Coordinatewise evaluation of `scaledMazurInv`. -/
@[simp]
theorem scaledMazurInv_apply (p q C₀ : ℝ) {d : ℕ} (u : LpSpace q d) (i : Fin d) :
    scaledMazurInv p q C₀ u i = mazurCoord (q / p) (mazurScale p q C₀ * u i) := by
  rfl

/-- Left-inverse identity `scaledMazurInv ∘ scaledMazurMap = id` for $p, q, C_0 > 0$. -/
theorem scaledMazurInv_scaledMazurMap {p q C₀ : ℝ} {d : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hC₀ : 0 < C₀) (x : LpSpace p d) :
    scaledMazurInv p q C₀ (scaledMazurMap p q C₀ x) = x := by
  have hsc : mazurScale p q C₀ ≠ 0 := (mazurScale_pos hp hq hC₀).ne'
  have hdiv : q / p = 1 / (p / q) := by rw [one_div_div]
  ext i
  simp only [scaledMazurInv_apply, scaledMazurMap_apply]
  rw [mul_div_cancel₀ _ hsc, hdiv, mazurCoord_comp (div_pos hp hq)]

/-- Right-inverse identity `scaledMazurMap ∘ scaledMazurInv = id` for $p, q, C_0 > 0$. -/
theorem scaledMazurMap_scaledMazurInv {p q C₀ : ℝ} {d : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hC₀ : 0 < C₀) (u : LpSpace q d) :
    scaledMazurMap p q C₀ (scaledMazurInv p q C₀ u) = u := by
  have hsc : mazurScale p q C₀ ≠ 0 := (mazurScale_pos hp hq hC₀).ne'
  have hdiv : p / q = 1 / (q / p) := by rw [one_div_div]
  ext i
  simp only [scaledMazurMap_apply, scaledMazurInv_apply]
  rw [hdiv, mazurCoord_comp (div_pos hq hp), mul_div_cancel_left₀ _ hsc]

/-- The shifted scaled Mazur map centered at $y \in \ell_p^d$, sending $x \mapsto M(x - y)$. -/
noncomputable def shiftedScaledMazurMap (p q C₀ : ℝ) {d : ℕ} (y x : LpSpace p d) :
    LpSpace q d :=
  scaledMazurMap p q C₀ (x - y)

/-- Definitional unfolding of `shiftedScaledMazurMap`. -/
theorem shiftedScaledMazurMap_def (p q C₀ : ℝ) {d : ℕ} (y x : LpSpace p d) :
    shiftedScaledMazurMap p q C₀ y x = scaledMazurMap p q C₀ (x - y) := by
  rfl

/-- Coordinatewise evaluation of `shiftedScaledMazurMap`. -/
@[simp]
theorem shiftedScaledMazurMap_apply (p q C₀ : ℝ) {d : ℕ} (y x : LpSpace p d) (i : Fin d) :
    shiftedScaledMazurMap p q C₀ y x i =
      mazurCoord (p / q) (x i - y i) / mazurScale p q C₀ := by
  rfl

/-- Exact inverse of `shiftedScaledMazurMap`, sending $u \mapsto M^{-1}(u) + y$. -/
noncomputable def shiftedScaledMazurInv (p q C₀ : ℝ) {d : ℕ} (y : LpSpace p d)
    (u : LpSpace q d) : LpSpace p d :=
  scaledMazurInv p q C₀ u + y

/-- Definitional unfolding of `shiftedScaledMazurInv`. -/
theorem shiftedScaledMazurInv_def (p q C₀ : ℝ) {d : ℕ} (y : LpSpace p d) (u : LpSpace q d) :
    shiftedScaledMazurInv p q C₀ y u = scaledMazurInv p q C₀ u + y := by
  rfl

/-- Coordinatewise evaluation of `shiftedScaledMazurInv`. -/
@[simp]
theorem shiftedScaledMazurInv_apply (p q C₀ : ℝ) {d : ℕ} (y : LpSpace p d) (u : LpSpace q d)
    (i : Fin d) :
    shiftedScaledMazurInv p q C₀ y u i =
      mazurCoord (q / p) (mazurScale p q C₀ * u i) + y i := by
  rfl

/-- Left-inverse identity for `shiftedScaledMazurMap` and `shiftedScaledMazurInv`. -/
theorem shiftedScaledMazurInv_shiftedScaledMazurMap {p q C₀ : ℝ} {d : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hC₀ : 0 < C₀) (y x : LpSpace p d) :
    shiftedScaledMazurInv p q C₀ y (shiftedScaledMazurMap p q C₀ y x) = x := by
  rw [shiftedScaledMazurInv_def, shiftedScaledMazurMap_def,
    scaledMazurInv_scaledMazurMap hp hq hC₀, sub_add_cancel]

/-- Right-inverse identity for `shiftedScaledMazurMap` and `shiftedScaledMazurInv`. -/
theorem shiftedScaledMazurMap_shiftedScaledMazurInv {p q C₀ : ℝ} {d : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hC₀ : 0 < C₀) (y : LpSpace p d) (u : LpSpace q d) :
    shiftedScaledMazurMap p q C₀ y (shiftedScaledMazurInv p q C₀ y u) = u := by
  rw [shiftedScaledMazurMap_def, shiftedScaledMazurInv_def, add_sub_cancel_right,
    scaledMazurMap_scaledMazurInv hp hq hC₀]

/-! ### 2. Two-Sided Distortion of the Scaled Mazur Map -/

private theorem lpSpace_norm_nonneg {p : ℝ} {d : ℕ} (hp : 0 < p) (x : LpSpace p d) :
    0 ≤ ‖x‖ := by
  rw [lpSpace_norm_eq hp]
  exact Real.rpow_nonneg (lpSpace_sum_rpow_nonneg x) _

private theorem two_rpow_one_sub_mul_rpow_le_add_rpow {α u v : ℝ}
    (hα : 1 ≤ α) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    2 ^ (1 - α) * (u + v) ^ α ≤ u ^ α + v ^ α := by
  have hconv := (convexOn_rpow hα).2 hu hv
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hhalf : (1 / 2 : ℝ) * u + (1 / 2 : ℝ) * v = (u + v) / 2 := by ring
  rw [hhalf, Real.div_rpow (add_nonneg hu hv) (by norm_num : (0 : ℝ) ≤ 2)] at hconv
  have h2α : (0 : ℝ) < 2 ^ α := Real.rpow_pos_of_pos (by norm_num) α
  have hmul : 2 * ((u + v) ^ α / 2 ^ α) ≤ u ^ α + v ^ α := by linarith
  have hpow : (2 : ℝ) ^ (1 - α) = 2 / 2 ^ α := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  rw [hpow, div_mul_eq_mul_div, mul_div_assoc]
  exact hmul

private theorem mazurCoord_lower_1d_nonneg {α a b : ℝ}
    (hα : 1 ≤ α) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 ^ (1 - α) * |a - b| ^ α ≤ |mazurCoord α a - mazurCoord α b| := by
  have hα0 : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have h2le : (2 : ℝ) ^ (1 - α) ≤ 1 := by
    calc
      (2 : ℝ) ^ (1 - α) ≤ (2 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 := Real.rpow_zero 2
  have hstep : ∀ x y : ℝ, 0 ≤ y → y ≤ x →
      (x - y) ^ α ≤ |mazurCoord α x - mazurCoord α y| := by
    intro x y hy hyx
    have hx : 0 ≤ x := hy.trans hyx
    have hxy : 0 ≤ x - y := sub_nonneg.mpr hyx
    have hadd := Real.add_rpow_le_rpow_add hxy hy hα
    rw [sub_add_cancel] at hadd
    rw [mazurCoord_of_nonneg hα0 hx, mazurCoord_of_nonneg hα0 hy,
      abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hy hyx hα0.le))]
    linarith
  rcases le_total b a with hba | hab
  · have h1 := hstep a b hb hba
    rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    exact (mul_le_of_le_one_left (Real.rpow_nonneg (sub_nonneg.mpr hba) α) h2le).trans h1
  · have h1 := hstep b a ha hab
    rw [abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab), abs_sub_comm]
    exact (mul_le_of_le_one_left (Real.rpow_nonneg (sub_nonneg.mpr hab) α) h2le).trans h1

private theorem mazurCoord_lower_1d {α a b : ℝ} (hα : 1 ≤ α) :
    2 ^ (1 - α) * |a - b| ^ α ≤ |mazurCoord α a - mazurCoord α b| := by
  have hα0 : 0 < α := lt_of_lt_of_le zero_lt_one hα
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · exact mazurCoord_lower_1d_nonneg hα ha hb
  · have hb' : 0 ≤ -b := neg_nonneg.mpr hb
    have hab : |a - b| = a + (-b) := by
      rw [sub_eq_add_neg, abs_of_nonneg (add_nonneg ha hb')]
    have hdiff : |mazurCoord α a - mazurCoord α b| = a ^ α + (-b) ^ α := by
      rw [mazurCoord_of_nonneg hα0 ha, mazurCoord_of_nonpos hα0 hb, sub_neg_eq_add,
        abs_of_nonneg (add_nonneg (Real.rpow_nonneg ha α) (Real.rpow_nonneg hb' α))]
    rw [hab, hdiff]
    exact two_rpow_one_sub_mul_rpow_le_add_rpow hα ha hb'
  · have ha' : 0 ≤ -a := neg_nonneg.mpr ha
    have hab : |a - b| = b + (-a) := by
      rw [abs_sub_comm, sub_eq_add_neg, abs_of_nonneg (add_nonneg hb ha')]
    have hdiff : |mazurCoord α a - mazurCoord α b| = b ^ α + (-a) ^ α := by
      rw [abs_sub_comm, mazurCoord_of_nonneg hα0 hb, mazurCoord_of_nonpos hα0 ha,
        sub_neg_eq_add,
        abs_of_nonneg (add_nonneg (Real.rpow_nonneg hb α) (Real.rpow_nonneg ha' α))]
    rw [hab, hdiff]
    exact two_rpow_one_sub_mul_rpow_le_add_rpow hα hb ha'
  · have h := mazurCoord_lower_1d_nonneg hα (neg_nonneg.mpr ha) (neg_nonneg.mpr hb)
    have h1 : |-a - -b| = |a - b| := by
      rw [neg_sub_neg, abs_sub_comm]
    have h2 : |mazurCoord α (-a) - mazurCoord α (-b)| = |mazurCoord α a - mazurCoord α b| := by
      rw [mazurCoord_neg, mazurCoord_neg, neg_sub_neg, abs_sub_comm]
    rwa [h1, h2] at h

private theorem hasDerivAt_mazurCoord {α : ℝ} (hα : 1 < α) (u : ℝ) :
    HasDerivAt (mazurCoord α) (α * |u| ^ (α - 1)) u := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  rcases lt_trichotomy u 0 with hneg | rfl | hpos
  · have hneg' : -u ≠ 0 := (neg_pos.mpr hneg).ne'
    have h1 : HasDerivAt (fun v : ℝ ↦ (-v) ^ α) (α * (-u) ^ (α - 1) * (-1)) u :=
      (Real.hasDerivAt_rpow_const (Or.inl hneg')).comp u (hasDerivAt_neg u)
    have h2 : HasDerivAt (fun v : ℝ ↦ -((-v) ^ α)) (α * |u| ^ (α - 1)) u := by
      have hnegd := h1.neg
      have heq : -(α * (-u) ^ (α - 1) * (-1)) = α * |u| ^ (α - 1) := by
        rw [abs_of_neg hneg]
        ring
      rwa [heq] at hnegd
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hneg] with v hv
    exact mazurCoord_of_nonpos hα0 (le_of_lt hv)
  · have hα1 : 0 < α - 1 := sub_pos.mpr hα
    rw [abs_zero, Real.zero_rpow hα1.ne', mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hcont : ContinuousAt (fun h : ℝ ↦ |h| ^ (α - 1)) 0 :=
      (continuous_abs.continuousAt).rpow_const (Or.inr hα1.le)
    have htend : Tendsto (fun h : ℝ ↦ |h| ^ (α - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have h0 : Tendsto (fun h : ℝ ↦ |h| ^ (α - 1)) (𝓝 0) (𝓝 0) := by
        simpa [Real.zero_rpow hα1.ne'] using hcont.tendsto
      exact h0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ htend
    filter_upwards [self_mem_nhdsWithin] with h hh
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hh
    simp only [zero_add, mazurCoord_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_inv, abs_mazurCoord hα0]
    have hpos : 0 < |h| := abs_pos.mpr hh
    rw [Real.rpow_sub hpos, Real.rpow_one, div_eq_inv_mul]
  · have h1 : HasDerivAt (fun v : ℝ ↦ v ^ α) (α * |u| ^ (α - 1)) u := by
      rw [abs_of_pos hpos]
      exact Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hpos] with v hv
    exact mazurCoord_of_nonneg hα0 (le_of_lt hv)

private theorem norm_scaledMazurMap_sub_eq {p q C₀ : ℝ} {d : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hC₀ : 0 < C₀) [Fact (1 ≤ ENNReal.ofReal q)]
    (x y : LpSpace p d) :
    ‖scaledMazurMap p q C₀ x - scaledMazurMap p q C₀ y‖ =
      ‖mazurMap p q x - mazurMap p q y‖ / mazurScale p q C₀ := by
  have hsc : 0 < mazurScale p q C₀ := mazurScale_pos hp hq hC₀
  have hsmul : scaledMazurMap p q C₀ x - scaledMazurMap p q C₀ y =
      (mazurScale p q C₀)⁻¹ • (mazurMap p q x - mazurMap p q y) := by
    ext i
    simp [div_eq_inv_mul, mul_sub]
  rw [hsmul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsc), inv_mul_eq_div]

private theorem mazurMap_lower_bound {p q : ℝ} {d : ℕ}
    (hq : 1 ≤ q) (hqp : q < p) (x y : LpSpace p d) :
    2 ^ (1 - p / q) * ‖x - y‖ ^ (p / q) ≤ ‖mazurMap p q x - mazurMap p q y‖ := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hp0 : 0 < p := hq0.trans hqp
  have hα : 1 ≤ p / q := (one_le_div hq0).mpr hqp.le
  have hxy_nn : 0 ≤ ‖x - y‖ := lpSpace_norm_nonneg hp0 (x - y)
  have hm_nn : 0 ≤ ‖mazurMap p q x - mazurMap p q y‖ := lpSpace_norm_nonneg hq0 _
  have hcoord : ∀ i : Fin d,
      (2 ^ (1 - p / q)) ^ q * |x i - y i| ^ p ≤
        |mazurMap p q x i - mazurMap p q y i| ^ q := by
    intro i
    have h1 := mazurCoord_lower_1d hα (a := x i) (b := y i)
    have hpow := Real.rpow_le_rpow
      (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (abs_nonneg _) _))
      h1 hq0.le
    rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg _), div_mul_cancel₀ _ hq0.ne'] at hpow
    simpa [mazurMap_apply] using hpow
  have hsum : (2 ^ (1 - p / q)) ^ q * ‖x - y‖ ^ p ≤ ‖mazurMap p q x - mazurMap p q y‖ ^ q := by
    rw [lpSpace_norm_rpow hp0, lpSpace_norm_rpow hq0, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa using hcoord i
  have hlhs_nonneg : 0 ≤ (2 ^ (1 - p / q)) ^ q * ‖x - y‖ ^ p :=
    mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg (by norm_num) _) _)
      (Real.rpow_nonneg hxy_nn _)
  have hroot := Real.rpow_le_rpow hlhs_nonneg hsum (one_div_nonneg.mpr hq0.le)
  rw [Real.mul_rpow (Real.rpow_nonneg (Real.rpow_nonneg (by norm_num) _) _)
      (Real.rpow_nonneg hxy_nn _),
    ← Real.rpow_mul (Real.rpow_nonneg (by norm_num) _),
    ← Real.rpow_mul hxy_nn,
    ← Real.rpow_mul hm_nn,
    mul_one_div_cancel hq0.ne', Real.rpow_one, Real.rpow_one, mul_one_div] at hroot
  exact hroot

private theorem mazurMap_deriv_norm_le {p q C₀ : ℝ} {d : ℕ}
    (hq : 1 ≤ q) (hqp : q < p) (hC₀ : 0 < C₀)
    {z v : LpSpace p d} (hz : ‖z‖ ≤ C₀) :
    ‖WithLp.toLp (ENNReal.ofReal q)
        (fun i ↦ ((p / q) * |z i| ^ (p / q - 1)) * v i)‖ ≤
      mazurScale p q C₀ * ‖v‖ := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hp0 : 0 < p := hq0.trans hqp
  have hpq0 : 0 < p - q := sub_pos.mpr hqp
  have hα0 : 0 < p / q := div_pos hp0 hq0
  have hz_nn : 0 ≤ ‖z‖ := lpSpace_norm_nonneg hp0 z
  have hv_nn : 0 ≤ ‖v‖ := lpSpace_norm_nonneg hp0 v
  let w : LpSpace q d :=
    WithLp.toLp (ENNReal.ofReal q) (fun i ↦ ((p / q) * |z i| ^ (p / q - 1)) * v i)
  have hw_nn : 0 ≤ ‖w‖ := lpSpace_norm_nonneg hq0 w
  have hconj : Real.HolderConjugate (p / (p - q)) (p / q) := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div hpq0).mpr (by linarith), ?_⟩
    field_simp
    ring
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
    (f := fun i : Fin d ↦ |z i| ^ (p - q))
    (g := fun i : Fin d ↦ |v i| ^ q) hconj
    (fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  have hf_sum : ∑ i : Fin d, (|z i| ^ (p - q)) ^ (p / (p - q)) = ‖z‖ ^ p := by
    rw [lpSpace_norm_rpow hp0]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hpq0.ne']
  have hg_sum : ∑ i : Fin d, (|v i| ^ q) ^ (p / q) = ‖v‖ ^ p := by
    rw [lpSpace_norm_rpow hp0]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hq0.ne']
  rw [hf_sum, hg_sum, ← Real.rpow_mul hz_nn, ← Real.rpow_mul hv_nn,
    one_div_div, one_div_div, mul_div_cancel₀ _ hp0.ne', mul_div_cancel₀ _ hp0.ne'] at hholder
  have hw_rpow : ‖w‖ ^ q = (p / q) ^ q * ∑ i : Fin d, |z i| ^ (p - q) * |v i| ^ q := by
    rw [lpSpace_norm_rpow hq0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcoeff : |(p / q) * |z i| ^ (p / q - 1) * v i| =
        (p / q) * |z i| ^ (p / q - 1) * |v i| := by
      rw [abs_mul, abs_mul, abs_of_pos hα0, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    have hwi : |w i| = (p / q) * |z i| ^ (p / q - 1) * |v i| := hcoeff
    rw [hwi, Real.mul_rpow (mul_nonneg hα0.le (Real.rpow_nonneg (abs_nonneg _) _)) (abs_nonneg _),
      Real.mul_rpow hα0.le (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg _)]
    have hexp : (p / q - 1) * q = p - q := by field_simp
    rw [hexp, mul_assoc]
  have hz_pow : ‖z‖ ^ (p - q) ≤ C₀ ^ (p - q) :=
    Real.rpow_le_rpow hz_nn hz hpq0.le
  have hle_q : ‖w‖ ^ q ≤ (mazurScale p q C₀ * ‖v‖) ^ q := by
    have hsc_pow : (mazurScale p q C₀ * ‖v‖) ^ q =
        (p / q) ^ q * (C₀ ^ (p - q) * ‖v‖ ^ q) := by
      rw [mazurScale_def, Real.mul_rpow (mul_nonneg hα0.le (Real.rpow_nonneg hC₀.le _)) hv_nn,
        Real.mul_rpow hα0.le (Real.rpow_nonneg hC₀.le _),
        ← Real.rpow_mul hC₀.le]
      have hexp : (p / q - 1) * q = p - q := by field_simp
      rw [hexp, mul_assoc]
    rw [hw_rpow, hsc_pow]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hα0.le _)
    exact hholder.trans (mul_le_mul_of_nonneg_right hz_pow (Real.rpow_nonneg hv_nn _))
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg hw_nn q) hle_q
    (one_div_nonneg.mpr hq0.le)
  rw [← Real.rpow_mul hw_nn,
    ← Real.rpow_mul (mul_nonneg (mazurScale_pos hp0 hq0 hC₀).le hv_nn),
    mul_one_div_cancel hq0.ne', Real.rpow_one, Real.rpow_one] at hroot
  exact hroot

private theorem mazurMap_upper_bound {p q C₀ : ℝ} {d : ℕ}
    (hq : 1 ≤ q) (hqp : q < p) (hC₀ : 0 < C₀)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    {x y : LpSpace p d}
    (hx : x ∈ Metric.closedBall (0 : LpSpace p d) C₀)
    (hy : y ∈ Metric.closedBall (0 : LpSpace p d) C₀) :
    ‖mazurMap p q x - mazurMap p q y‖ ≤ mazurScale p q C₀ * ‖x - y‖ := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hα : 1 < p / q := (one_lt_div hq0).mpr hqp
  have hx' : ‖x‖ ≤ C₀ := mem_closedBall_zero_iff.mp hx
  have hy' : ‖y‖ ≤ C₀ := mem_closedBall_zero_iff.mp hy
  let e : (Fin d → ℝ) →L[ℝ] LpSpace q d :=
    (PiLp.continuousLinearEquiv (ENNReal.ofReal q) ℝ
      (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap
  let f : ℝ → (Fin d → ℝ) := fun s i ↦ mazurCoord (p / q) ((1 - s) * y i + s * x i)
  let f' : ℝ → (Fin d → ℝ) :=
    fun s i ↦ ((p / q) * |(1 - s) * y i + s * x i| ^ (p / q - 1)) * (x i - y i)
  let g : ℝ → LpSpace q d := fun s ↦ e (f s)
  have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt g (e (f' s)) (Set.Icc 0 1) s := by
    intro s _
    have hf : HasDerivAt f (f' s) s := by
      rw [hasDerivAt_pi]
      intro i
      have hlin : HasDerivAt (fun t : ℝ ↦ (1 - t) * y i + t * x i) (x i - y i) s := by
        have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) * y i) (-y i) s := by
          simpa using ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul_const (y i)
        have h2 : HasDerivAt (fun t : ℝ ↦ t * x i) (x i) s := by
          simpa using (hasDerivAt_id s).mul_const (x i)
        have h12 := h1.add h2
        have hval : -y i + x i = x i - y i := by ring
        rwa [hval] at h12
      exact (hasDerivAt_mazurCoord hα ((1 - s) * y i + s * x i)).comp s hlin
    exact (e.hasFDerivAt.comp_hasDerivAt s hf).hasDerivWithinAt
  have hg_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖e (f' s)‖ ≤ mazurScale p q C₀ * ‖x - y‖ := by
    intro s hs
    let z : LpSpace p d := (1 - s) • y + s • x
    have hz : ‖z‖ ≤ C₀ := by
      have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
      calc
        ‖(1 - s) • y + s • x‖ ≤ ‖(1 - s) • y‖ + ‖s • x‖ := norm_add_le _ _
        _ = (1 - s) * ‖y‖ + s * ‖x‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg h1s, abs_of_nonneg hs.1]
        _ ≤ (1 - s) * C₀ + s * C₀ :=
          add_le_add (mul_le_mul_of_nonneg_left hy' h1s) (mul_le_mul_of_nonneg_left hx' hs.1)
        _ = C₀ := by ring
    have he_eq : e (f' s) = WithLp.toLp (ENNReal.ofReal q)
        (fun i ↦ ((p / q) * |z i| ^ (p / q - 1)) * (x - y) i) := by
      rfl
    rw [he_eq]
    exact mazurMap_deriv_norm_le hq hqp hC₀ hz
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv hg_bound
    (convex_Icc (0 : ℝ) 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have hg1 : g 1 = mazurMap p q x := by
    ext i
    simp [g, e, f]
  have hg0 : g 0 = mazurMap p q y := by
    ext i
    simp [g, e, f]
  rw [hg1, hg0] at hmvt
  simpa using hmvt

/-- Two-sided distortion theorem for the scaled Mazur map on $B_{\ell_p}(0, C_0)$
(Benyamini--Lindenstrauss 1998; Bartal--Gottlieb 2019): for $1 \le q < p$, $C_0 > 0$, and
$x, y \in B_{\ell_p}(0, C_0)$,
$$
  \frac{q}{p} (2 C_0)^{1 - p / q} \|x - y\|_p^{p / q}
  \le \|M(x) - M(y)\|_q
  \le \|x - y\|_p.
$$ -/
theorem mazur_map_distortion {p q C₀ : ℝ} {d : ℕ}
    (hq : 1 ≤ q) (hqp : q < p) (hC₀ : 0 < C₀)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    {x y : LpSpace p d}
    (hx : x ∈ Metric.closedBall (0 : LpSpace p d) C₀)
    (hy : y ∈ Metric.closedBall (0 : LpSpace p d) C₀) :
    (q / p) * (2 * C₀) ^ (1 - p / q) * ‖x - y‖ ^ (p / q) ≤
      ‖scaledMazurMap p q C₀ x - scaledMazurMap p q C₀ y‖ ∧
    ‖scaledMazurMap p q C₀ x - scaledMazurMap p q C₀ y‖ ≤ ‖x - y‖ := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hp0 : 0 < p := hq0.trans hqp
  have hsc : 0 < mazurScale p q C₀ := mazurScale_pos hp0 hq0 hC₀
  rw [norm_scaledMazurMap_sub_eq hp0 hq0 hC₀]
  constructor
  · have hlow := mazurMap_lower_bound hq hqp x y
    have hdiv := div_le_div_of_nonneg_right hlow hsc.le
    refine le_trans (le_of_eq ?_) hdiv
    rw [mazurScale_def, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hC₀.le]
    have hCpow : C₀ ^ (1 - p / q) = (C₀ ^ (p / q - 1))⁻¹ := by
      rw [← Real.rpow_neg hC₀.le]
      congr 1
      ring
    rw [hCpow]
    field_simp
  · rw [div_le_iff₀ hsc, mul_comm]
    exact mazurMap_upper_bound hq hqp hC₀ hx hy

/-- Distance-form two-sided distortion bounds for `shiftedScaledMazurMap` centered at $y_0$:
whenever $d_{\ell_p}(x, y_0) \le C_0$ and $d_{\ell_p}(z, y_0) \le C_0$, the shifted scaled Mazur
map satisfies the same two-sided bounds on $d_{\ell_p}(x, z)$. -/
theorem mazur_map_dist_bounds {p q C₀ : ℝ} {d : ℕ}
    (hq : 1 ≤ q) (hqp : q < p) (hC₀ : 0 < C₀)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    {y₀ x z : LpSpace p d}
    (hx : dist x y₀ ≤ C₀) (hz : dist z y₀ ≤ C₀) :
    (q / p) * (2 * C₀) ^ (1 - p / q) * dist x z ^ (p / q) ≤
      dist (shiftedScaledMazurMap p q C₀ y₀ x) (shiftedScaledMazurMap p q C₀ y₀ z) ∧
    dist (shiftedScaledMazurMap p q C₀ y₀ x) (shiftedScaledMazurMap p q C₀ y₀ z) ≤
      dist x z := by
  have hx' : x - y₀ ∈ Metric.closedBall (0 : LpSpace p d) C₀ := by
    rw [mem_closedBall_zero_iff, ← dist_eq_norm]
    exact hx
  have hz' : z - y₀ ∈ Metric.closedBall (0 : LpSpace p d) C₀ := by
    rw [mem_closedBall_zero_iff, ← dist_eq_norm]
    exact hz
  have h := mazur_map_distortion hq hqp hC₀ hx' hz'
  have hsub : (x - y₀) - (z - y₀) = x - z := by abel
  rw [hsub] at h
  simpa only [dist_eq_norm, shiftedScaledMazurMap_def] using h

/-! ### 3. Boundary Expansion Counterexample Outside the Scaling Ball -/

/-- One-dimensional boundary witness showing that `scaledMazurMap p t C₀` can strictly expand a
distance of $r > 0$ when one endpoint lies on the sphere of radius $C_0$ and the other lies at
distance $C_0 + r$ outside $B_{\ell_p}(0, C_0)$. -/
theorem mazur_map_exceeds_radius_outside_ball {p t C₀ r : ℝ}
    (ht : 1 ≤ t) (htp : t < p) (hC₀ : 0 < C₀) (hr : 0 < r)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal t)] :
    let x : LpSpace p 1 := WithLp.toLp (ENNReal.ofReal p) (fun _ ↦ C₀)
    let q : LpSpace p 1 := WithLp.toLp (ENNReal.ofReal p) (fun _ ↦ C₀ + r)
    x ∈ Metric.closedBall (0 : LpSpace p 1) C₀ ∧
      dist x q = r ∧
      r < dist (scaledMazurMap p t C₀ x) (scaledMazurMap p t C₀ q) := by
  intro x q
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hp0 : 0 < p := ht0.trans htp
  have hα : 1 < p / t := (one_lt_div ht0).mpr htp
  have hα0 : 0 < p / t := zero_lt_one.trans hα
  have hsc : 0 < mazurScale p t C₀ := mazurScale_pos hp0 ht0 hC₀
  have hnorm_fin1 : ∀ (s : ℝ) (v : LpSpace s 1), 0 < s → ‖v‖ = |v 0| := by
    intro s v hs
    rw [lpSpace_norm_eq hs, Fin.sum_univ_one, ← Real.rpow_mul (abs_nonneg _),
      mul_one_div_cancel hs.ne', Real.rpow_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, hnorm_fin1 p x hp0]
    simp [x, abs_of_pos hC₀]
  · rw [dist_eq_norm, hnorm_fin1 p (x - q) hp0]
    have hdiff : (x - q) 0 = -r := by
      change C₀ - (C₀ + r) = -r
      ring
    rw [hdiff, abs_neg, abs_of_pos hr]
  · rw [dist_eq_norm, hnorm_fin1 t _ ht0]
    have hdiff : (scaledMazurMap p t C₀ x - scaledMazurMap p t C₀ q) 0 =
        -((C₀ + r) ^ (p / t) - C₀ ^ (p / t)) / mazurScale p t C₀ := by
      simp only [PiLp.sub_apply, scaledMazurMap_apply]
      have hx0 : x 0 = C₀ := rfl
      have hq0 : q 0 = C₀ + r := rfl
      rw [hx0, hq0, mazurCoord_of_nonneg hα0 hC₀.le,
        mazurCoord_of_nonneg hα0 (add_pos hC₀ hr).le]
      ring
    have hmono : C₀ ^ (p / t) < (C₀ + r) ^ (p / t) :=
      Real.rpow_lt_rpow hC₀.le (lt_add_of_pos_right C₀ hr) hα0
    rw [hdiff, abs_div, abs_neg, abs_of_pos (sub_pos.mpr hmono), abs_of_pos hsc,
      lt_div_iff₀ hsc]
    have hcont : ContinuousOn (fun s : ℝ ↦ s ^ (p / t)) (Set.Icc C₀ (C₀ + r)) :=
      fun s hs ↦ (Real.continuousAt_rpow_const s (p / t)
        (Or.inl (lt_of_lt_of_le hC₀ hs.1).ne')).continuousWithinAt
    have hderiv : ∀ s ∈ Set.Ioo C₀ (C₀ + r),
        HasDerivAt (fun u : ℝ ↦ u ^ (p / t)) ((p / t) * s ^ (p / t - 1)) s :=
      fun s hs ↦ Real.hasDerivAt_rpow_const (Or.inl (hC₀.trans hs.1).ne')
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ s ^ (p / t))
      (fun s ↦ (p / t) * s ^ (p / t - 1)) (lt_add_of_pos_right C₀ hr) hcont hderiv
    rw [add_sub_cancel_left] at hslope
    have hclt : mazurScale p t C₀ < (p / t) * c ^ (p / t - 1) := by
      rw [mazurScale_def]
      exact mul_lt_mul_of_pos_left
        (Real.rpow_lt_rpow hC₀.le hc.1 (sub_pos.mpr hα)) hα0
    rw [hslope, lt_div_iff₀ hr, mul_comm] at hclt
    exact hclt

/-! ### 4. Hölder $\ell_p$ Norm Comparisons and Dimension Reductions -/

/-- Coordinatewise identity reinterpretation from $\ell_{p_1}^d$ to $\ell_{p_2}^d$. -/
def reindexLp (p₁ p₂ : ℝ) {d : ℕ} (x : LpSpace p₁ d) : LpSpace p₂ d :=
  WithLp.toLp (ENNReal.ofReal p₂) (WithLp.ofLp x)

/-- Definitional unfolding of `reindexLp`. -/
theorem reindexLp_def (p₁ p₂ : ℝ) {d : ℕ} (x : LpSpace p₁ d) :
    reindexLp p₁ p₂ x = WithLp.toLp (ENNReal.ofReal p₂) (WithLp.ofLp x) := by
  rfl

/-- Coordinatewise evaluation of `reindexLp`. -/
@[simp]
theorem reindexLp_apply (p₁ p₂ : ℝ) {d : ℕ} (x : LpSpace p₁ d) (i : Fin d) :
    reindexLp p₁ p₂ x i = x i := by
  rfl

/-- `reindexLp` commutes with subtraction. -/
@[simp]
theorem reindexLp_sub (p₁ p₂ : ℝ) {d : ℕ} (x y : LpSpace p₁ d) :
    reindexLp p₁ p₂ (x - y) = reindexLp p₁ p₂ x - reindexLp p₁ p₂ y := by
  ext i
  rfl

/-- Composing two `reindexLp` maps collapses to a single `reindexLp`. -/
@[simp]
theorem reindexLp_reindexLp (p₁ p₂ p₃ : ℝ) {d : ℕ} (x : LpSpace p₁ d) :
    reindexLp p₂ p₃ (reindexLp p₁ p₂ x) = reindexLp p₁ p₃ x := by
  ext i
  rfl

/-- Reindexing an $\ell_p^d$ vector to the same exponent $p$ is the identity. -/
@[simp]
theorem reindexLp_self (p : ℝ) {d : ℕ} (x : LpSpace p d) :
    reindexLp p p x = x := by
  ext i
  rfl

/-- Monotonicity of $\ell_p^d$ norms in the exponent: for $0 < p_1 \le p_2$,
$\|x\|_{p_2} \le \|x\|_{p_1}$. -/
theorem reindexLp_norm_le_of_le {p₁ p₂ : ℝ} {d : ℕ}
    (hp₁ : 0 < p₁) (h12 : p₁ ≤ p₂) (x : LpSpace p₁ d) :
    ‖reindexLp p₁ p₂ x‖ ≤ ‖x‖ := by
  have hp₂ : 0 < p₂ := hp₁.trans_le h12
  have hx_nn : 0 ≤ ‖x‖ := lpSpace_norm_nonneg hp₁ x
  have hre_nn : 0 ≤ ‖reindexLp p₁ p₂ x‖ := lpSpace_norm_nonneg hp₂ _
  rcases hx_nn.eq_or_lt with hzero | hpos
  · have hsum0 : ∑ i : Fin d, |x i| ^ p₁ = 0 := by
      rw [← lpSpace_norm_rpow hp₁, ← hzero, Real.zero_rpow hp₁.ne']
    have hcoord0 : ∀ i : Fin d, x i = 0 := by
      intro i
      have hi : |x i| ^ p₁ = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
          Real.rpow_nonneg (abs_nonneg (x j)) p₁).mp hsum0 i (Finset.mem_univ i)
      exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg (x i)) hp₁.ne').mp hi)
    have hnorm2 : ‖reindexLp p₁ p₂ x‖ = 0 := by
      rw [lpSpace_norm_eq hp₂]
      simp [hcoord0, Real.zero_rpow hp₂.ne', Real.zero_rpow (inv_ne_zero hp₂.ne')]
    rw [hnorm2, ← hzero]
  · have hterm : ∀ i : Fin d, (|x i| / ‖x‖) ^ p₂ ≤ (|x i| / ‖x‖) ^ p₁ := by
      intro i
      have hdiv_nonneg : 0 ≤ |x i| / ‖x‖ := div_nonneg (abs_nonneg _) hpos.le
      have hdiv_le : |x i| / ‖x‖ ≤ 1 := by
        rw [div_le_one hpos]
        have hle_sum : |x i| ^ p₁ ≤ ‖x‖ ^ p₁ := by
          rw [lpSpace_norm_rpow hp₁]
          exact Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
            (Finset.mem_univ i)
        have hroot := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hle_sum
          (one_div_nonneg.mpr hp₁.le)
        rw [← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul hpos.le,
          mul_one_div_cancel hp₁.ne', Real.rpow_one, Real.rpow_one] at hroot
        exact hroot
      rcases hdiv_nonneg.eq_or_lt with h0 | h0
      · rw [← h0, Real.zero_rpow hp₂.ne', Real.zero_rpow hp₁.ne']
      · exact Real.rpow_le_rpow_of_exponent_ge h0 hdiv_le h12
    have hsum_le : ∑ i : Fin d, (|x i| / ‖x‖) ^ p₂ ≤ 1 := by
      calc
        ∑ i : Fin d, (|x i| / ‖x‖) ^ p₂ ≤ ∑ i : Fin d, (|x i| / ‖x‖) ^ p₁ :=
          Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (∑ i : Fin d, |x i| ^ p₁) / ‖x‖ ^ p₁ := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Real.div_rpow (abs_nonneg _) hpos.le]
        _ = 1 := by
          rw [← lpSpace_norm_rpow hp₁, div_self (Real.rpow_pos_of_pos hpos p₁).ne']
    have hnorm_p2 : ‖reindexLp p₁ p₂ x‖ ^ p₂ ≤ ‖x‖ ^ p₂ := by
      rw [lpSpace_norm_rpow hp₂]
      have hpow_pos : 0 < ‖x‖ ^ p₂ := Real.rpow_pos_of_pos hpos p₂
      rw [← div_le_one hpow_pos, Finset.sum_div]
      refine le_trans (le_of_eq ?_) hsum_le
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [reindexLp_apply, Real.div_rpow (abs_nonneg _) hpos.le]
    have hroot := Real.rpow_le_rpow (Real.rpow_nonneg hre_nn _) hnorm_p2
      (one_div_nonneg.mpr hp₂.le)
    rw [← Real.rpow_mul hre_nn, ← Real.rpow_mul hpos.le,
      mul_one_div_cancel hp₂.ne', Real.rpow_one, Real.rpow_one] at hroot
    exact hroot

/-- Hölder norm comparison in dimension $d$: for $1 \le p_1 \le p_2$,
$\|x\|_{p_1} \le d^{1/p_1 - 1/p_2} \|x\|_{p_2}$. -/
theorem norm_le_card_rpow_mul_reindexLp {p₁ p₂ : ℝ} {d : ℕ}
    (hp₁ : 1 ≤ p₁) (h12 : p₁ ≤ p₂) (x : LpSpace p₁ d) :
    ‖x‖ ≤ (d : ℝ) ^ (1 / p₁ - 1 / p₂) * ‖reindexLp p₁ p₂ x‖ := by
  have hp₁0 : 0 < p₁ := lt_of_lt_of_le zero_lt_one hp₁
  rcases h12.eq_or_lt with rfl | hlt
  · simp
  · have hp₂0 : 0 < p₂ := hp₁0.trans hlt
    have hdiff0 : 0 < p₂ - p₁ := sub_pos.mpr hlt
    have hx_nn : 0 ≤ ‖x‖ := lpSpace_norm_nonneg hp₁0 x
    have hre_nn : 0 ≤ ‖reindexLp p₁ p₂ x‖ := lpSpace_norm_nonneg hp₂0 _
    have hconj : Real.HolderConjugate (p₂ / p₁) (p₂ / (p₂ - p₁)) := by
      rw [Real.holderConjugate_iff]
      refine ⟨(one_lt_div hp₁0).mpr hlt, ?_⟩
      field_simp
      ring
    have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
      (f := fun i : Fin d ↦ |x i| ^ p₁) (g := fun _ : Fin d ↦ (1 : ℝ)) hconj
      (fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (fun _ _ ↦ zero_le_one)
    have hsum_f : ∑ i : Fin d, (|x i| ^ p₁) ^ (p₂ / p₁) = ‖reindexLp p₁ p₂ x‖ ^ p₂ := by
      rw [lpSpace_norm_rpow hp₂0]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [reindexLp_apply, ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hp₁0.ne']
    have hsum_g : ∑ _ : Fin d, (1 : ℝ) ^ (p₂ / (p₂ - p₁)) = (d : ℝ) := by
      simp
    have hsum_lhs : ∑ i : Fin d, |x i| ^ p₁ * 1 = ‖x‖ ^ p₁ := by
      simp [lpSpace_norm_rpow hp₁0]
    rw [hsum_lhs, hsum_f, hsum_g, ← Real.rpow_mul hre_nn,
      one_div_div, one_div_div, mul_div_cancel₀ _ hp₂0.ne'] at hholder
    have hroot := Real.rpow_le_rpow (Real.rpow_nonneg hx_nn p₁) hholder
      (one_div_nonneg.mpr hp₁0.le)
    rw [← Real.rpow_mul hx_nn, mul_one_div_cancel hp₁0.ne', Real.rpow_one,
      Real.mul_rpow (Real.rpow_nonneg hre_nn _) (Real.rpow_nonneg (Nat.cast_nonneg d) _),
      ← Real.rpow_mul hre_nn, mul_one_div_cancel hp₁0.ne', Real.rpow_one,
      ← Real.rpow_mul (Nat.cast_nonneg d)] at hroot
    have hexp : (p₂ - p₁) / p₂ * (1 / p₁) = 1 / p₁ - 1 / p₂ := by field_simp
    rw [hexp, mul_comm] at hroot
    exact hroot

/-- Factor-$2$ Hölder equivalence for high exponents $p \ge \log_2 d$ in dimension $d \ge 4$:
$\|x\|_p \le \|x\|_{\log_2 d} \le 2 \|x\|_p$. -/
theorem lp_log_dim_two_equiv {p : ℝ} {d : ℕ} (hd : 4 ≤ d) (hp : Real.logb 2 d ≤ p)
    (x : LpSpace p d) :
    ‖x‖ ≤ ‖reindexLp p (Real.logb 2 d) x‖ ∧ ‖reindexLp p (Real.logb 2 d) x‖ ≤ 2 * ‖x‖ := by
  have hd_real : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hd_one : (1 : ℝ) ≤ (d : ℝ) := by linarith
  have hlog_ge_two : (2 : ℝ) ≤ Real.logb 2 d := by
    have h4 : Real.logb 2 4 = 2 := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [this, Real.logb_rpow (by norm_num) (by norm_num)]
    calc
      (2 : ℝ) = Real.logb 2 4 := h4.symm
      _ ≤ Real.logb 2 d :=
        (Real.logb_le_logb (b := 2) (by norm_num) (by norm_num) hd_pos).mpr hd_real
  have hlog_ge_one : 1 ≤ Real.logb 2 d := by linarith
  have hlog_pos : 0 < Real.logb 2 d := by linarith
  have hp_pos : 0 < p := hlog_pos.trans_le hp
  have hx_nn : 0 ≤ ‖x‖ := lpSpace_norm_nonneg hp_pos x
  constructor
  · have h := reindexLp_norm_le_of_le hlog_pos hp (reindexLp p (Real.logb 2 d) x)
    simpa only [reindexLp_reindexLp, reindexLp_self] using h
  · have h := norm_le_card_rpow_mul_reindexLp hlog_ge_one hp (reindexLp p (Real.logb 2 d) x)
    simp only [reindexLp_reindexLp, reindexLp_self] at h
    have hexp_le : 1 / Real.logb 2 d - 1 / p ≤ 1 / Real.logb 2 d :=
      sub_le_self _ (one_div_nonneg.mpr hp_pos.le)
    have hrpow_le : (d : ℝ) ^ (1 / Real.logb 2 d - 1 / p) ≤ (d : ℝ) ^ (1 / Real.logb 2 d) :=
      Real.rpow_le_rpow_of_exponent_le hd_one hexp_le
    have hrpow_eq : (d : ℝ) ^ (1 / Real.logb 2 d) = 2 := by
      have h2d : (2 : ℝ) ^ Real.logb 2 d = (d : ℝ) :=
        Real.rpow_logb (by norm_num) (by norm_num) hd_pos
      calc
        (d : ℝ) ^ (1 / Real.logb 2 d) = ((2 : ℝ) ^ Real.logb 2 d) ^ (1 / Real.logb 2 d) := by
          rw [h2d]
        _ = (2 : ℝ) ^ (Real.logb 2 d * (1 / Real.logb 2 d)) :=
          (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) _ _).symm
        _ = 2 := by rw [mul_one_div_cancel hlog_pos.ne', Real.rpow_one]
    rw [hrpow_eq] at hrpow_le
    exact h.trans (mul_le_mul_of_nonneg_right hrpow_le hx_nn)

/-- Factor-$2$ Hölder equivalence for small dimension $d \le 4$ and $p \ge 2$:
$\|x\|_p \le \|x\|_2 \le 2 \|x\|_p$. -/
theorem lp_small_dim_two_equiv {p : ℝ} {d : ℕ} (hd : d ≤ 4) (hp : 2 ≤ p) (x : LpSpace p d) :
    ‖x‖ ≤ ‖reindexLp p 2 x‖ ∧ ‖reindexLp p 2 x‖ ≤ 2 * ‖x‖ := by
  have hp_pos : 0 < p := by linarith
  have hx_nn : 0 ≤ ‖x‖ := lpSpace_norm_nonneg hp_pos x
  constructor
  · have h := reindexLp_norm_le_of_le (by norm_num : (0 : ℝ) < 2) hp (reindexLp p 2 x)
    simpa only [reindexLp_reindexLp, reindexLp_self] using h
  · rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · have h0 : ‖reindexLp p 2 x‖ = 0 := by
        rw [lpSpace_norm_eq (by norm_num : (0 : ℝ) < 2)]
        simp
      rw [h0]
      exact mul_nonneg (by norm_num) hx_nn
    · have h := norm_le_card_rpow_mul_reindexLp (by norm_num : (1 : ℝ) ≤ 2) hp (reindexLp p 2 x)
      simp only [reindexLp_reindexLp, reindexLp_self] at h
      have hd_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
      have hd_four : (d : ℝ) ≤ 4 := by exact_mod_cast hd
      have hrpow_le : (d : ℝ) ^ (1 / 2 - 1 / p) ≤ 2 := by
        calc
          (d : ℝ) ^ (1 / 2 - 1 / p) ≤ (d : ℝ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hd_one (sub_le_self _ (one_div_nonneg.mpr hp_pos.le))
          _ ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg d) hd_four (by norm_num)
          _ = 2 := by
            have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
            rw [h4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            norm_num
      exact h.trans (mul_le_mul_of_nonneg_right hrpow_le hx_nn)

end Papers.arxiv_2603_21148
