module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Drnovšek, Damjana Kokol Bukovšek,
   Nik Stopar, "On diagonal sections of Markov products of copulas", arXiv:2610.13846,
   https://arxiv.org/abs/2610.13846. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Auxiliary Functions for the Diagonal Upper Bound

This module formalizes Lemmas `function_f` (`\eqref{eq:f}`) and `function_g` (`\eqref{eq:g}`)
from Section 6 (`\label{sec:upper}`, `Diagonal_sections_of_Markov_products.tex:835-928`) of
`arXiv:2610.13846` (*On diagonal sections of Markov products of copulas* by Roman Drnovšek,
Damjana Kokol Bukovšek, and Nik Stopar).

## Main declarations

* `Papers.arxiv_2610_13846.upperStar`, `Papers.arxiv_2610_13846.upperStarStar`: transition
  points `u^* = (w - u^2) / (w + 1 - 2u)` and `u^{**} = u^2 / w`.
* `Papers.arxiv_2610_13846.upperF`, `Papers.arxiv_2610_13846.upperG`: upper-bound branch
  functions `f_{u,w}` on `[0, u]` and `g_{u,w}` on `[u, 1]`.
* `Papers.arxiv_2610_13846.upperFDeriv`, `Papers.arxiv_2610_13846.upperFDeriv2`: first and
  second derivatives of `upperF u w` when `u ^ 2 < w`.
* `Papers.arxiv_2610_13846.upperF_eq_form2`, `Papers.arxiv_2610_13846.upperF_eq_form3`,
  `Papers.arxiv_2610_13846.upperF_sq_eq`, `Papers.arxiv_2610_13846.contDiffOn_upperF`,
  `Papers.arxiv_2610_13846.strictMonoOn_upperF`, `Papers.arxiv_2610_13846.concaveOn_upperF`,
  `Papers.arxiv_2610_13846.derivWithin_upperF_mem_Ico`,
  `Papers.arxiv_2610_13846.upperF_le_self_of_mem`,
  `Papers.arxiv_2610_13846.sub_add_upperF_nonneg`: Lemma `function_f`.
* `Papers.arxiv_2610_13846.one_sub_upperStar_hat`,
  `Papers.arxiv_2610_13846.upperG_eq_survival_upperF`,
  `Papers.arxiv_2610_13846.contDiffOn_upperG`, `Papers.arxiv_2610_13846.strictMonoOn_upperG`,
  `Papers.arxiv_2610_13846.lipschitzOnWith_upperG`,
  `Papers.arxiv_2610_13846.concaveOn_upperG`,
  `Papers.arxiv_2610_13846.derivWithin_upperG_mem_Icc`,
  `Papers.arxiv_2610_13846.sub_add_upperG_nonneg`,
  `Papers.arxiv_2610_13846.upperG_le_self_of_mem`: Lemma `function_g`.

## Source correspondence

* Equation `\eqref{eq:f}` and Lemma `function_f`
  (`Diagonal_sections_of_Markov_products.tex:843-901`): `upperStar`, `upperF`, `upperFDeriv`,
  `upperFDeriv2`, and all `upperF_*` / `upperStar_*` results.
* Equations `\eqref{eq:g}`, `\eqref{eq:1-u*}`, and Lemma `function_g`
  (`Diagonal_sections_of_Markov_products.tex:905-928`): `upperStarStar`, `upperG`,
  `one_sub_upperStar_hat`, `upperG_eq_survival_upperF`, and all `upperG_*` / `upperStarStar_*`
  results.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2610_13846

/-! ### 1. Definitions of the Auxiliary Points and Functions -/

section Definitions

/-- The lower transition point `u^* = (w - u^2) / (w + 1 - 2u)` on `[0, u]`. -/
def upperStar (u w : ℝ) : ℝ :=
  (w - u ^ 2) / (w + 1 - 2 * u)

/-- Definitional unfolding of `upperStar`. -/
theorem upperStar_def : upperStar = fun u w ↦ (w - u ^ 2) / (w + 1 - 2 * u) := (rfl)

/-- Evaluation of `upperStar`. -/
theorem upperStar_apply (u w : ℝ) : upperStar u w = (w - u ^ 2) / (w + 1 - 2 * u) := (rfl)

/-- The upper transition point `u^{**} = u^2 / w` on `[u, 1]`. -/
def upperStarStar (u w : ℝ) : ℝ :=
  u ^ 2 / w

/-- Definitional unfolding of `upperStarStar`. -/
theorem upperStarStar_def : upperStarStar = fun u w ↦ u ^ 2 / w := (rfl)

/-- Evaluation of `upperStarStar`. -/
theorem upperStarStar_apply (u w : ℝ) : upperStarStar u w = u ^ 2 / w := (rfl)

/-- The lower upper-bound branch function `f_{u,w}` on `[0, u]`. -/
def upperF (u w a : ℝ) : ℝ :=
  a ^ 2 + (1 / 4 : ℝ) * (Real.sqrt (w - (u - 2 * a) ^ 2) + Real.sqrt (w - u ^ 2)) ^ 2

/-- Definitional unfolding of `upperF`. -/
theorem upperF_def :
    upperF = fun u w a ↦
      a ^ 2 + (1 / 4 : ℝ) * (Real.sqrt (w - (u - 2 * a) ^ 2) + Real.sqrt (w - u ^ 2)) ^ 2 :=
  (rfl)

/-- Evaluation of `upperF`. -/
theorem upperF_apply (u w a : ℝ) :
    upperF u w a =
      a ^ 2 + (1 / 4 : ℝ) * (Real.sqrt (w - (u - 2 * a) ^ 2) + Real.sqrt (w - u ^ 2)) ^ 2 :=
  (rfl)

/-- The upper upper-bound branch function `g_{u,w}` on `[u, 1]`. -/
def upperG (u w a : ℝ) : ℝ :=
  a * u + a - u + (1 / 2 : ℝ) * (w - u ^ 2) +
    Real.sqrt ((w - u ^ 2) * ((1 - a) * (a - u) + (1 / 4 : ℝ) * (w - u ^ 2)))

/-- Definitional unfolding of `upperG`. -/
theorem upperG_def :
    upperG = fun u w a ↦
      a * u + a - u + (1 / 2 : ℝ) * (w - u ^ 2) +
        Real.sqrt ((w - u ^ 2) * ((1 - a) * (a - u) + (1 / 4 : ℝ) * (w - u ^ 2))) :=
  (rfl)

/-- Evaluation of `upperG`. -/
theorem upperG_apply (u w a : ℝ) :
    upperG u w a =
      a * u + a - u + (1 / 2 : ℝ) * (w - u ^ 2) +
        Real.sqrt ((w - u ^ 2) * ((1 - a) * (a - u) + (1 / 4 : ℝ) * (w - u ^ 2))) :=
  (rfl)

/-- Explicit first derivative `f'_{u,w}` when `u ^ 2 < w`. -/
def upperFDeriv (u w a : ℝ) : ℝ :=
  u + Real.sqrt (w - u ^ 2) * ((u - 2 * a) / Real.sqrt (w - (u - 2 * a) ^ 2))

/-- Definitional unfolding of `upperFDeriv`. -/
theorem upperFDeriv_def :
    upperFDeriv = fun u w a ↦
      u + Real.sqrt (w - u ^ 2) * ((u - 2 * a) / Real.sqrt (w - (u - 2 * a) ^ 2)) :=
  (rfl)

/-- Evaluation of `upperFDeriv`. -/
theorem upperFDeriv_apply (u w a : ℝ) :
    upperFDeriv u w a =
      u + Real.sqrt (w - u ^ 2) * ((u - 2 * a) / Real.sqrt (w - (u - 2 * a) ^ 2)) :=
  (rfl)

/-- Explicit second derivative `f''_{u,w}` when `u ^ 2 < w`. -/
def upperFDeriv2 (u w a : ℝ) : ℝ :=
  -2 * w * Real.sqrt (w - u ^ 2) / Real.sqrt (w - (u - 2 * a) ^ 2) ^ 3

/-- Definitional unfolding of `upperFDeriv2`. -/
theorem upperFDeriv2_def :
    upperFDeriv2 = fun u w a ↦
      -2 * w * Real.sqrt (w - u ^ 2) / Real.sqrt (w - (u - 2 * a) ^ 2) ^ 3 :=
  (rfl)

/-- Evaluation of `upperFDeriv2`. -/
theorem upperFDeriv2_apply (u w a : ℝ) :
    upperFDeriv2 u w a =
      -2 * w * Real.sqrt (w - u ^ 2) / Real.sqrt (w - (u - 2 * a) ^ 2) ^ 3 :=
  (rfl)

end Definitions

/-! ### 2. Lemma `function_f`: Algebraic Identities and Special Values -/

section FunctionFAlgebra

private lemma radicand_eq {u w a : ℝ} :
    w - (u - 2 * a) ^ 2 = (w - u ^ 2) + 4 * a * (u - a) := by
  ring

private lemma radicand_nonneg_of_mem_Icc {u w a : ℝ} (hw1 : u ^ 2 ≤ w) (ha : a ∈ Icc 0 u) :
    0 ≤ w - (u - 2 * a) ^ 2 := by
  rw [radicand_eq]
  have h1 : 0 ≤ w - u ^ 2 := sub_nonneg.mpr hw1
  have h2 : 0 ≤ 4 * a * (u - a) := by
    nlinarith [ha.1, ha.2]
  linarith

private lemma radicand_pos_of_sq_lt {u w a : ℝ} (hw : u ^ 2 < w) (ha : a ∈ Icc 0 u) :
    0 < w - (u - 2 * a) ^ 2 := by
  rw [radicand_eq]
  have h1 : 0 < w - u ^ 2 := sub_pos.mpr hw
  have h2 : 0 ≤ 4 * a * (u - a) := by
    nlinarith [ha.1, ha.2]
  linarith

private lemma upperStar_denom_pos {u w : ℝ} (hu1 : u < 1) (hw1 : u ^ 2 ≤ w) :
    0 < w + 1 - 2 * u := by
  have h1 : 0 ≤ w - u ^ 2 := sub_nonneg.mpr hw1
  have h2 : 0 < (1 - u) ^ 2 := sq_pos_of_pos (sub_pos.mpr hu1)
  linarith [show w + 1 - 2 * u = (w - u ^ 2) + (1 - u) ^ 2 by ring]

private lemma upperF_eq_form3_of_nonneg {u w a : ℝ} (hw1 : u ^ 2 ≤ w)
    (ha : 0 ≤ w - (u - 2 * a) ^ 2) :
    upperF u w a =
      a * u + (1 / 2 : ℝ) * (w - u ^ 2) +
        (1 / 2 : ℝ) * Real.sqrt ((w - u ^ 2) * (w - (u - 2 * a) ^ 2)) := by
  have hb : 0 ≤ w - u ^ 2 := sub_nonneg.mpr hw1
  rw [upperF_apply]
  have hsq :
      (Real.sqrt (w - (u - 2 * a) ^ 2) + Real.sqrt (w - u ^ 2)) ^ 2 =
        (w - (u - 2 * a) ^ 2) + (w - u ^ 2) +
          2 * Real.sqrt ((w - u ^ 2) * (w - (u - 2 * a) ^ 2)) := by
    have hmul :
        Real.sqrt (w - (u - 2 * a) ^ 2) * Real.sqrt (w - u ^ 2) =
          Real.sqrt ((w - u ^ 2) * (w - (u - 2 * a) ^ 2)) := by
      rw [mul_comm, ← Real.sqrt_mul hb]
    calc
      (Real.sqrt (w - (u - 2 * a) ^ 2) + Real.sqrt (w - u ^ 2)) ^ 2
        = Real.sqrt (w - (u - 2 * a) ^ 2) ^ 2 +
            2 * (Real.sqrt (w - (u - 2 * a) ^ 2) * Real.sqrt (w - u ^ 2)) +
            Real.sqrt (w - u ^ 2) ^ 2 := by ring
      _ = (w - (u - 2 * a) ^ 2) + (w - u ^ 2) +
            2 * Real.sqrt ((w - u ^ 2) * (w - (u - 2 * a) ^ 2)) := by
          rw [Real.sq_sqrt ha, Real.sq_sqrt hb, hmul]; ring
  rw [hsq]
  ring

/-- Third algebraic form of `upperF u w a` on `[0, u]`. -/
theorem upperF_eq_form3 {u w a : ℝ} (hw1 : u ^ 2 ≤ w) (ha : a ∈ Icc 0 u) :
    upperF u w a =
      a * u + (1 / 2 : ℝ) * (w - u ^ 2) +
        (1 / 2 : ℝ) * Real.sqrt ((w - u ^ 2) * (w - (u - 2 * a) ^ 2)) :=
  upperF_eq_form3_of_nonneg hw1 (radicand_nonneg_of_mem_Icc hw1 ha)

/-- Second algebraic form of `upperF u w a` on `[0, u]`. -/
theorem upperF_eq_form2 {u w a : ℝ} (hw1 : u ^ 2 ≤ w) (ha : a ∈ Icc 0 u) :
    upperF u w a =
      a * u + (1 / 2 : ℝ) * (w - u ^ 2) +
        Real.sqrt ((w - u ^ 2) * (a * (u - a) + (1 / 4 : ℝ) * (w - u ^ 2))) := by
  rw [upperF_eq_form3 hw1 ha]
  have h1 : (1 / 2 : ℝ) = Real.sqrt (1 / 4 : ℝ) := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h2 :
      (1 / 2 : ℝ) * Real.sqrt ((w - u ^ 2) * (w - (u - 2 * a) ^ 2)) =
        Real.sqrt ((w - u ^ 2) * (a * (u - a) + (1 / 4 : ℝ) * (w - u ^ 2))) := by
    conv_lhs => rw [h1]
    rw [← Real.sqrt_mul (by norm_num)]
    congr 1
    ring
  rw [h2]

/-- Boundary value `upperF u w 0 = w - u ^ 2`. -/
theorem upperF_zero {u w : ℝ} (hw1 : u ^ 2 ≤ w) : upperF u w 0 = w - u ^ 2 := by
  rw [upperF_apply]
  have hb : 0 ≤ w - u ^ 2 := sub_nonneg.mpr hw1
  simp only [mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add]
  calc
    (1 / 4 : ℝ) * (Real.sqrt (w - u ^ 2) + Real.sqrt (w - u ^ 2)) ^ 2
      = Real.sqrt (w - u ^ 2) ^ 2 := by ring
    _ = w - u ^ 2 := Real.sq_sqrt hb

/-- Boundary value `upperF u w u = w`. -/
theorem upperF_self {u w : ℝ} (hw1 : u ^ 2 ≤ w) : upperF u w u = w := by
  rw [upperF_apply]
  have hb : 0 ≤ w - u ^ 2 := sub_nonneg.mpr hw1
  have hneg : u - 2 * u = -u := by ring
  rw [hneg, neg_sq]
  calc
    u ^ 2 + (1 / 4 : ℝ) * (Real.sqrt (w - u ^ 2) + Real.sqrt (w - u ^ 2)) ^ 2
      = u ^ 2 + Real.sqrt (w - u ^ 2) ^ 2 := by ring
    _ = u ^ 2 + (w - u ^ 2) := by rw [Real.sq_sqrt hb]
    _ = w := by ring

/-- Exact linear formula `upperF u (u ^ 2) a = u * a` on `[0, u]`. -/
theorem upperF_eq_mul_of_eq_sq {u w a : ℝ} (hw : w = u ^ 2) (ha : a ∈ Icc 0 u) :
    upperF u w a = u * a := by
  rw [upperF_eq_form3 (le_of_eq hw.symm) ha, hw, sub_self, mul_zero, zero_mul, Real.sqrt_zero]
  ring

/-- Quadratic identity satisfied by `upperF u w a` on `[0, u]`. -/
theorem upperF_sq_eq {u w a : ℝ} (hw1 : u ^ 2 ≤ w) (ha : a ∈ Icc 0 u) :
    upperF u w a ^ 2 - (2 * a * u + w - u ^ 2) * upperF u w a + a ^ 2 * w = 0 := by
  rw [upperF_eq_form2 hw1 ha]
  set m : ℝ := a * u + (1 / 2 : ℝ) * (w - u ^ 2)
  set r : ℝ := (w - u ^ 2) * (a * (u - a) + (1 / 4 : ℝ) * (w - u ^ 2))
  have hr : 0 ≤ r := by
    apply mul_nonneg (sub_nonneg.mpr hw1)
    nlinarith [ha.1, ha.2, sub_nonneg.mpr hw1]
  have hm : 2 * a * u + w - u ^ 2 = 2 * m := by dsimp [m]; ring
  rw [hm]
  calc
    (m + Real.sqrt r) ^ 2 - (2 * m) * (m + Real.sqrt r) + a ^ 2 * w
      = Real.sqrt r ^ 2 - m ^ 2 + a ^ 2 * w := by ring
    _ = r - m ^ 2 + a ^ 2 * w := by rw [Real.sq_sqrt hr]
    _ = 0 := by dsimp [r, m]; ring

/-- Lower bound `a ^ 2 ≤ upperF u w a`. -/
theorem sq_le_upperF (u w a : ℝ) : a ^ 2 ≤ upperF u w a := by
  rw [upperF_apply]
  linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (sq_nonneg (Real.sqrt (w - (u - 2 * a) ^ 2) + Real.sqrt (w - u ^ 2)))]

/-- Lower bound `a * u ≤ upperF u w a` on `[0, u]`. -/
theorem mul_le_upperF {u w a : ℝ} (hw1 : u ^ 2 ≤ w) (ha : a ∈ Icc 0 u) :
    a * u ≤ upperF u w a := by
  rw [upperF_eq_form3 hw1 ha]
  linarith [sub_nonneg.mpr hw1,
    Real.sqrt_nonneg ((w - u ^ 2) * (w - (u - 2 * a) ^ 2))]

/-- Location `u^* ∈ [0, u]`. -/
theorem upperStar_mem_Icc {u w : ℝ} (hu1 : u < 1) (hw1 : u ^ 2 ≤ w) (hw2 : w ≤ u) :
    upperStar u w ∈ Icc 0 u := by
  have hd : 0 < w + 1 - 2 * u := upperStar_denom_pos hu1 hw1
  rw [mem_Icc, upperStar_apply]
  refine ⟨div_nonneg (sub_nonneg.mpr hw1) hd.le, ?_⟩
  rw [div_le_iff₀ hd]
  nlinarith [sub_nonneg.mpr hw2, sub_pos.mpr hu1]

/-- Strict positivity `0 < u^*` when `u ^ 2 < w`. -/
theorem upperStar_pos_of_sq_lt {u w : ℝ} (hu1 : u < 1) (hw : u ^ 2 < w) :
    0 < upperStar u w := by
  rw [upperStar_apply]
  exact div_pos (sub_pos.mpr hw) (upperStar_denom_pos hu1 hw.le)

/-- Strict inequality `u^* < u` when `w < u`. -/
theorem upperStar_lt_of_lt {u w : ℝ} (hu1 : u < 1) (hw1 : u ^ 2 ≤ w) (hw2 : w < u) :
    upperStar u w < u := by
  have hd : 0 < w + 1 - 2 * u := upperStar_denom_pos hu1 hw1
  rw [upperStar_apply, div_lt_iff₀ hd]
  nlinarith [sub_pos.mpr hw2, sub_pos.mpr hu1]

/-- Value `upperStar u (u ^ 2) = 0`. -/
theorem upperStar_eq_zero (u : ℝ) : upperStar u (u ^ 2) = 0 := by
  rw [upperStar_apply, sub_self, zero_div]

/-- Fixed-point identity `f(u^*) = u^*`. -/
theorem upperF_upperStar {u w : ℝ} (hu1 : u < 1) (hw1 : u ^ 2 ≤ w) (hw2 : w ≤ u) :
    upperF u w (upperStar u w) = upperStar u w := by
  have hmem : upperStar u w ∈ Icc 0 u := upperStar_mem_Icc hu1 hw1 hw2
  rw [upperF_eq_form2 hw1 hmem]
  set d : ℝ := w + 1 - 2 * u
  have hd : 0 < d := upperStar_denom_pos hu1 hw1
  have hd_ne : d ≠ 0 := hd.ne'
  have ha : upperStar u w = (w - u ^ 2) / d := upperStar_apply u w
  have hdiff :
      upperStar u w - (upperStar u w * u + (1 / 2 : ℝ) * (w - u ^ 2)) =
        (w - u ^ 2) * (1 - w) / (2 * d) := by
    rw [ha]
    field_simp
    ring
  have hdiff_nonneg :
      0 ≤ upperStar u w - (upperStar u w * u + (1 / 2 : ℝ) * (w - u ^ 2)) := by
    rw [hdiff]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hw1) (sub_nonneg.mpr (hw2.trans hu1.le)))
      (by linarith)
  have hrad :
      (w - u ^ 2) * (upperStar u w * (u - upperStar u w) + (1 / 4 : ℝ) * (w - u ^ 2)) =
        (upperStar u w - (upperStar u w * u + (1 / 2 : ℝ) * (w - u ^ 2))) ^ 2 := by
    rw [hdiff, ha]
    field_simp
    ring
  rw [hrad, Real.sqrt_sq hdiff_nonneg]
  ring

end FunctionFAlgebra

/-! ### 3. Lemma `function_f`: Derivatives, Smoothness, Monotonicity, Concavity, and Bounds -/

section FunctionFCalculus

/-- First derivative of `upperF u w` across `[0, u]` when `u ^ 2 < w`. -/
theorem hasDerivAt_upperF_of_sq_lt {u w a : ℝ} (hw : u ^ 2 < w) (ha : a ∈ Icc 0 u) :
    HasDerivAt (upperF u w) (upperFDeriv u w a) a := by
  have hr : 0 < w - (u - 2 * a) ^ 2 := radicand_pos_of_sq_lt hw ha
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * a ^ (2 - 1)) a := hasDerivAt_pow 2 a
  have hlin : HasDerivAt (fun x : ℝ ↦ u - 2 * x) (0 - 2 * 1) a :=
    (hasDerivAt_const a u).fun_sub ((hasDerivAt_id a).const_mul 2)
  have hsq : HasDerivAt (fun x : ℝ ↦ (u - 2 * x) ^ 2)
      (2 * (u - 2 * a) ^ (2 - 1) * (0 - 2 * 1)) a := hlin.pow 2
  have hrad : HasDerivAt (fun x : ℝ ↦ w - (u - 2 * x) ^ 2)
      (0 - 2 * (u - 2 * a) ^ (2 - 1) * (0 - 2 * 1)) a :=
    (hasDerivAt_const a w).fun_sub hsq
  have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (w - (u - 2 * x) ^ 2))
      ((0 - 2 * (u - 2 * a) ^ (2 - 1) * (0 - 2 * 1)) /
        (2 * Real.sqrt (w - (u - 2 * a) ^ 2))) a :=
    hrad.sqrt hr.ne'
  have hsum := hsqrt.add_const (Real.sqrt (w - u ^ 2))
  have htot := h1.fun_add ((hsum.pow 2).const_mul (1 / 4 : ℝ))
  rw [upperF_def]
  refine htot.congr_deriv ?_
  have hs_ne : Real.sqrt (w - (u - 2 * a) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  rw [upperFDeriv_apply]
  field_simp
  ring

/-- Value of `deriv (upperF u w) a` on `[0, u]` when `u ^ 2 < w`. -/
theorem deriv_upperF_of_sq_lt {u w a : ℝ} (hw : u ^ 2 < w) (ha : a ∈ Icc 0 u) :
    deriv (upperF u w) a = upperFDeriv u w a :=
  (hasDerivAt_upperF_of_sq_lt hw ha).deriv

/-- Second derivative of `upperF u w` across `[0, u]` when `u ^ 2 < w`. -/
theorem hasDerivAt_upperFDeriv_of_sq_lt {u w a : ℝ} (hw : u ^ 2 < w) (ha : a ∈ Icc 0 u) :
    HasDerivAt (upperFDeriv u w) (upperFDeriv2 u w a) a := by
  have hr : 0 < w - (u - 2 * a) ^ 2 := radicand_pos_of_sq_lt hw ha
  have hs_pos : 0 < Real.sqrt (w - (u - 2 * a) ^ 2) := Real.sqrt_pos.mpr hr
  have hs_ne : Real.sqrt (w - (u - 2 * a) ^ 2) ≠ 0 := hs_pos.ne'
  have hnum : HasDerivAt (fun x : ℝ ↦ u - 2 * x) (0 - 2 * 1) a :=
    (hasDerivAt_const a u).fun_sub ((hasDerivAt_id a).const_mul 2)
  have hsq : HasDerivAt (fun x : ℝ ↦ (u - 2 * x) ^ 2)
      (2 * (u - 2 * a) ^ (2 - 1) * (0 - 2 * 1)) a := hnum.pow 2
  have hrad : HasDerivAt (fun x : ℝ ↦ w - (u - 2 * x) ^ 2)
      (0 - 2 * (u - 2 * a) ^ (2 - 1) * (0 - 2 * 1)) a :=
    (hasDerivAt_const a w).fun_sub hsq
  have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (w - (u - 2 * x) ^ 2))
      ((0 - 2 * (u - 2 * a) ^ (2 - 1) * (0 - 2 * 1)) /
        (2 * Real.sqrt (w - (u - 2 * a) ^ 2))) a :=
    hrad.sqrt hr.ne'
  have hdiv := hnum.fun_div hsqrt hs_ne
  have htot := (hasDerivAt_const a u).fun_add (hdiv.const_mul (Real.sqrt (w - u ^ 2)))
  rw [upperFDeriv_def]
  refine htot.congr_deriv ?_
  rw [upperFDeriv2_apply]
  have hsq_id : Real.sqrt (w - (u - 2 * a) ^ 2) ^ 2 = w - (u - 2 * a) ^ 2 :=
    Real.sq_sqrt hr.le
  field_simp
  rw [show (2 : ℕ) - 1 = 1 by rfl, pow_one, hsq_id]
  ring

/-- Strict negativity `upperFDeriv2 u w a < 0` on `[0, u]` when `u ^ 2 < w`. -/
theorem upperFDeriv2_neg {u w a : ℝ} (hw : u ^ 2 < w) (ha : a ∈ Icc 0 u) :
    upperFDeriv2 u w a < 0 := by
  rw [upperFDeriv2_apply]
  have hwpos : 0 < w := (sq_nonneg u).trans_lt hw
  have h1 : 0 < Real.sqrt (w - u ^ 2) := Real.sqrt_pos.mpr (sub_pos.mpr hw)
  have h2 : 0 < Real.sqrt (w - (u - 2 * a) ^ 2) ^ 3 :=
    pow_pos (Real.sqrt_pos.mpr (radicand_pos_of_sq_lt hw ha)) 3
  exact div_neg_of_neg_of_pos (by nlinarith) h2

/-- Strict antitone property of `upperFDeriv u w` on `[0, u]` when `u ^ 2 < w`. -/
theorem strictAntiOn_upperFDeriv_of_sq_lt {u w : ℝ} (hw : u ^ 2 < w) :
    StrictAntiOn (upperFDeriv u w) (Icc 0 u) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := upperFDeriv2 u w) (convex_Icc 0 u) ?_ ?_ ?_
  · exact fun a ha ↦ (hasDerivAt_upperFDeriv_of_sq_lt hw ha).continuousAt.continuousWithinAt
  · intro a ha
    exact (hasDerivAt_upperFDeriv_of_sq_lt hw (interior_subset ha)).hasDerivWithinAt
  · intro a ha
    exact upperFDeriv2_neg hw (interior_subset ha)

/-- Value `upperFDeriv u w 0 = 2 * u` when `u ^ 2 < w`. -/
theorem upperFDeriv_zero_of_sq_lt {u w : ℝ} (hw : u ^ 2 < w) :
    upperFDeriv u w 0 = 2 * u := by
  rw [upperFDeriv_apply, mul_zero, sub_zero]
  have hne : Real.sqrt (w - u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hw)).ne'
  field_simp
  ring

/-- Value `upperFDeriv u w u = 0` when `u ^ 2 < w`. -/
theorem upperFDeriv_self_of_sq_lt {u w : ℝ} (hw : u ^ 2 < w) :
    upperFDeriv u w u = 0 := by
  rw [upperFDeriv_apply, show u - 2 * u = -u by ring, neg_sq]
  have hne : Real.sqrt (w - u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hw)).ne'
  field_simp
  ring

/-- Uniform twice continuous differentiability `ContDiffOn ℝ 2 (upperF u w) (Icc 0 u)` for all
`w ≥ u ^ 2`. -/
theorem contDiffOn_upperF {u w : ℝ} (hw1 : u ^ 2 ≤ w) :
    ContDiffOn ℝ 2 (upperF u w) (Icc 0 u) := by
  rcases eq_or_lt_of_le hw1 with rfl | hw
  · refine ((contDiff_const (c := u)).mul contDiff_id).contDiffOn.congr ?_
    intro a ha
    exact upperF_eq_mul_of_eq_sq rfl ha
  · have hrad : ContDiffOn ℝ 2 (fun x : ℝ ↦ w - (u - 2 * x) ^ 2) (Icc 0 u) :=
      ((contDiff_const (c := w)).sub
        (((contDiff_const (c := u)).sub ((contDiff_const (c := (2 : ℝ))).mul contDiff_id)).pow
          2)).contDiffOn
    have hsqrt : ContDiffOn ℝ 2 (fun x : ℝ ↦ Real.sqrt (w - (u - 2 * x) ^ 2)) (Icc 0 u) :=
      hrad.sqrt fun x hx ↦ (radicand_pos_of_sq_lt hw hx).ne'
    have hsum : ContDiffOn ℝ 2 (fun x : ℝ ↦
        Real.sqrt (w - (u - 2 * x) ^ 2) + Real.sqrt (w - u ^ 2)) (Icc 0 u) :=
      hsqrt.add (contDiff_const (c := Real.sqrt (w - u ^ 2))).contDiffOn
    have htot : ContDiffOn ℝ 2 (fun x : ℝ ↦
        x ^ 2 + (1 / 4 : ℝ) * (Real.sqrt (w - (u - 2 * x) ^ 2) + Real.sqrt (w - u ^ 2)) ^ 2)
        (Icc 0 u) :=
      (contDiff_id.pow 2).contDiffOn.add
        ((contDiff_const (c := (1 / 4 : ℝ))).contDiffOn.mul (hsum.pow 2))
    rw [upperF_def]
    exact htot

/-- Continuity of `upperF u w` on `[0, u]` for all `w ≥ u ^ 2`. -/
theorem continuousOn_upperF {u w : ℝ} (hw1 : u ^ 2 ≤ w) :
    ContinuousOn (upperF u w) (Icc 0 u) :=
  (contDiffOn_upperF hw1).continuousOn

/-- Differentiability within `[0, u]` of `upperF u w` for all `w ≥ u ^ 2`. -/
theorem differentiableOn_upperF {u w : ℝ} (hw1 : u ^ 2 ≤ w) :
    DifferentiableOn ℝ (upperF u w) (Icc 0 u) :=
  (contDiffOn_upperF hw1).differentiableOn (by norm_num)

/-- Uniform `HasDerivAt` for `upperF u w` on the open interval `(0, u)` for all `w ≥ u ^ 2`. -/
theorem hasDerivAt_upperF_of_mem_Ioo {u w a : ℝ} (hw1 : u ^ 2 ≤ w) (ha : a ∈ Ioo 0 u) :
    HasDerivAt (upperF u w) (if w = u ^ 2 then u else upperFDeriv u w a) a := by
  rcases eq_or_lt_of_le hw1 with h | h
  · rw [ite_eq_left_iff.mpr (fun hne ↦ absurd h.symm hne)]
    have hlin : HasDerivAt (fun x : ℝ ↦ u * x) u a := by
      simpa using (hasDerivAt_id a).const_mul u
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ha] with x hx
    exact upperF_eq_mul_of_eq_sq h.symm (Ioo_subset_Icc_self hx)
  · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq h.ne')]
    exact hasDerivAt_upperF_of_sq_lt h (Ioo_subset_Icc_self ha)

/-- `HasDerivWithinAt` on `[0, u]` when `w = u ^ 2`. -/
theorem hasDerivWithinAt_upperF_of_eq_sq {u w a : ℝ} (hw : w = u ^ 2) (ha : a ∈ Icc 0 u) :
    HasDerivWithinAt (upperF u w) u (Icc 0 u) a := by
  have hlin : HasDerivWithinAt (fun x : ℝ ↦ u * x) u (Icc 0 u) a := by
    simpa using (hasDerivWithinAt_id a (Icc 0 u)).const_mul u
  exact hlin.congr (fun x hx ↦ upperF_eq_mul_of_eq_sq hw hx) (upperF_eq_mul_of_eq_sq hw ha)

/-- Value of `derivWithin (upperF u w) (Icc 0 u) a` when `w = u ^ 2`. -/
theorem derivWithin_upperF_of_eq_sq {u w a : ℝ} (hu0 : 0 < u) (hw : w = u ^ 2)
    (ha : a ∈ Icc 0 u) :
    derivWithin (upperF u w) (Icc 0 u) a = u :=
  (hasDerivWithinAt_upperF_of_eq_sq hw ha).derivWithin (uniqueDiffOn_Icc hu0 a ha)

/-- Value of `derivWithin (upperF u w) (Icc 0 u) a` when `u ^ 2 < w`. -/
theorem derivWithin_upperF_of_sq_lt {u w a : ℝ} (hu0 : 0 < u) (hw : u ^ 2 < w)
    (ha : a ∈ Icc 0 u) :
    derivWithin (upperF u w) (Icc 0 u) a = upperFDeriv u w a :=
  (hasDerivAt_upperF_of_sq_lt hw ha).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hu0 a ha)

/-- Differentiability within `[0, u]` of `derivWithin (upperF u w) (Icc 0 u)` for all
`0 < u` and `u ^ 2 ≤ w`. -/
theorem differentiableOn_derivWithin_upperF {u w : ℝ} (hu0 : 0 < u) (hw1 : u ^ 2 ≤ w) :
    DifferentiableOn ℝ (derivWithin (upperF u w) (Icc 0 u)) (Icc 0 u) := by
  rcases eq_or_lt_of_le hw1 with h | h
  · refine (differentiableOn_const u).congr ?_
    intro a ha
    exact derivWithin_upperF_of_eq_sq hu0 h.symm ha
  · refine DifferentiableOn.congr ?_ (fun a ha ↦ derivWithin_upperF_of_sq_lt hu0 h ha)
    intro a ha
    exact (hasDerivAt_upperFDeriv_of_sq_lt h ha).differentiableAt.differentiableWithinAt

/-- Strict monotonicity of `upperF u w` on `[0, u]` for all `0 < u` and `u ^ 2 ≤ w`. -/
theorem strictMonoOn_upperF {u w : ℝ} (hu0 : 0 < u) (hw1 : u ^ 2 ≤ w) :
    StrictMonoOn (upperF u w) (Icc 0 u) := by
  rcases eq_or_lt_of_le hw1 with h | h
  · intro x hx y hy hxy
    rw [upperF_eq_mul_of_eq_sq h.symm hx, upperF_eq_mul_of_eq_sq h.symm hy]
    exact mul_lt_mul_of_pos_left hxy hu0
  · refine strictMonoOn_of_hasDerivWithinAt_pos (f' := upperFDeriv u w) (convex_Icc 0 u)
      (continuousOn_upperF hw1) ?_ ?_
    · intro a ha
      exact (hasDerivAt_upperF_of_sq_lt h (interior_subset ha)).hasDerivWithinAt
    · intro a ha
      have ha' : a ∈ Ioo 0 u := by simpa only [interior_Icc] using ha
      have hgt : upperFDeriv u w u < upperFDeriv u w a :=
        strictAntiOn_upperFDeriv_of_sq_lt h (Ioo_subset_Icc_self ha')
          ⟨hu0.le, le_rfl⟩ ha'.2
      rwa [upperFDeriv_self_of_sq_lt h] at hgt

/-- Monotonicity of `upperF u w` on `[0, u]` for all `0 < u` and `u ^ 2 ≤ w`. -/
theorem monotoneOn_upperF {u w : ℝ} (hu0 : 0 < u) (hw1 : u ^ 2 ≤ w) :
    MonotoneOn (upperF u w) (Icc 0 u) :=
  (strictMonoOn_upperF hu0 hw1).monotoneOn

/-- Concavity of `upperF u w` on `[0, u]` for all `u ^ 2 ≤ w`. -/
theorem concaveOn_upperF {u w : ℝ} (hw1 : u ^ 2 ≤ w) :
    ConcaveOn ℝ (Icc 0 u) (upperF u w) := by
  rcases eq_or_lt_of_le hw1 with h | h
  · refine ⟨convex_Icc 0 u, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hxy : a • x + b • y ∈ Icc 0 u := (convex_Icc 0 u) hx hy ha hb hab
    simp only [smul_eq_mul] at hxy ⊢
    rw [upperF_eq_mul_of_eq_sq h.symm hx, upperF_eq_mul_of_eq_sq h.symm hy,
      upperF_eq_mul_of_eq_sq h.symm hxy]
    linarith
  · refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := upperFDeriv u w) (f'' := upperFDeriv2 u w)
      (convex_Icc 0 u) (continuousOn_upperF hw1) ?_ ?_ ?_
    · intro a ha
      exact (hasDerivAt_upperF_of_sq_lt h (interior_subset ha)).hasDerivWithinAt
    · intro a ha
      exact (hasDerivAt_upperFDeriv_of_sq_lt h (interior_subset ha)).hasDerivWithinAt
    · intro a ha
      exact (upperFDeriv2_neg h (interior_subset ha)).le

/-- Antitonicity of `derivWithin (upperF u w) (Icc 0 u)` across `[0, u]` for all `0 < u` and
`u ^ 2 ≤ w`. -/
theorem antitoneOn_derivWithin_upperF {u w : ℝ} (hu0 : 0 < u) (hw1 : u ^ 2 ≤ w) :
    AntitoneOn (derivWithin (upperF u w) (Icc 0 u)) (Icc 0 u) := by
  rcases eq_or_lt_of_le hw1 with h | h
  · intro x hx y hy _
    rw [derivWithin_upperF_of_eq_sq hu0 h.symm hx, derivWithin_upperF_of_eq_sq hu0 h.symm hy]
  · intro x hx y hy hxy
    rw [derivWithin_upperF_of_sq_lt hu0 h hx, derivWithin_upperF_of_sq_lt hu0 h hy]
    exact (strictAntiOn_upperFDeriv_of_sq_lt h).antitoneOn hx hy hxy

/-- Bounds `derivWithin (upperF u w) (Icc 0 u) a ∈ Icc 0 (2 * u)` across all `a ∈ [0, u]`. -/
theorem derivWithin_upperF_mem_Icc_two_mul {u w a : ℝ} (hu0 : 0 < u) (hw1 : u ^ 2 ≤ w)
    (ha : a ∈ Icc 0 u) :
    derivWithin (upperF u w) (Icc 0 u) a ∈ Icc 0 (2 * u) := by
  rcases eq_or_lt_of_le hw1 with h | h
  · rw [derivWithin_upperF_of_eq_sq hu0 h.symm ha]
    exact ⟨hu0.le, by linarith⟩
  · rw [derivWithin_upperF_of_sq_lt hu0 h ha]
    have hanti := strictAntiOn_upperFDeriv_of_sq_lt h
    have hlo : upperFDeriv u w u ≤ upperFDeriv u w a :=
      hanti.antitoneOn ha ⟨hu0.le, le_rfl⟩ ha.2
    have hhi : upperFDeriv u w a ≤ upperFDeriv u w 0 :=
      hanti.antitoneOn ⟨le_rfl, hu0.le⟩ ha ha.1
    rw [upperFDeriv_self_of_sq_lt h] at hlo
    rw [upperFDeriv_zero_of_sq_lt h] at hhi
    exact ⟨hlo, hhi⟩

/-- Strict derivative bound `upperFDeriv u w a < 1` on `[u^*, u]` when `u ^ 2 < w`. -/
private lemma upperFDeriv_lt_one_of_sq_lt {u w a : ℝ} (hu1 : u < 1)
    (hw : u ^ 2 < w) (hw2 : w ≤ u) (ha : a ∈ Icc (upperStar u w) u) :
    upperFDeriv u w a < 1 := by
  set us := upperStar u w
  have hus_pos : 0 < us := upperStar_pos_of_sq_lt hu1 hw
  have hus_le : us ≤ u := (upperStar_mem_Icc hu1 hw.le hw2).2
  have ha0 : a ∈ Icc 0 u := ⟨hus_pos.le.trans ha.1, ha.2⟩
  let f₀ : ℝ → ℝ := fun x ↦ upperF u w x - x
  have hf₀_cont : ContinuousOn f₀ (Icc 0 us) :=
    ((continuousOn_upperF hw.le).mono (Icc_subset_Icc_right hus_le)).sub continuousOn_id
  have hf₀_deriv : ∀ x ∈ Ioo 0 us, HasDerivAt f₀ (upperFDeriv u w x - 1) x := by
    intro x hx
    exact (hasDerivAt_upperF_of_sq_lt hw ⟨hx.1.le, hx.2.le.trans hus_le⟩).fun_sub
      (hasDerivAt_id x)
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope f₀ (fun x ↦ upperFDeriv u w x - 1)
    hus_pos hf₀_cont hf₀_deriv
  have hf₀_zero : f₀ 0 = w - u ^ 2 := by
    dsimp [f₀]; rw [upperF_zero hw.le, sub_zero]
  have hf₀_us : f₀ us = 0 := by
    dsimp [f₀]; rw [upperF_upperStar hu1 hw.le hw2, sub_self]
  have hξ_neg : upperFDeriv u w ξ - 1 < 0 := by
    rw [hξ_eq, hf₀_us, hf₀_zero, zero_sub, sub_zero]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr hw)) hus_pos
  have hξ_lt_a : ξ < a := hξ_mem.2.trans_le ha.1
  have hξ_mem0 : ξ ∈ Icc 0 u := ⟨hξ_mem.1.le, hξ_mem.2.le.trans hus_le⟩
  have hanti := strictAntiOn_upperFDeriv_of_sq_lt hw hξ_mem0 ha0 hξ_lt_a
  linarith

/-- Derivative bound `derivWithin (upperF u w) (Icc 0 u) a ∈ [0, 1)` for `a ∈ [u^*, u]` valid
uniformly across all `w ∈ [u^2, u]`. -/
theorem derivWithin_upperF_mem_Ico {u w a : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hw1 : u ^ 2 ≤ w) (hw2 : w ≤ u) (ha : a ∈ Icc (upperStar u w) u) :
    derivWithin (upperF u w) (Icc 0 u) a ∈ Ico 0 1 := by
  have hus : upperStar u w ∈ Icc 0 u := upperStar_mem_Icc hu1 hw1 hw2
  have ha0 : a ∈ Icc 0 u := ⟨hus.1.trans ha.1, ha.2⟩
  rcases eq_or_lt_of_le hw1 with h | h
  · rw [derivWithin_upperF_of_eq_sq hu0 h.symm ha0]
    exact ⟨hu0.le, hu1⟩
  · have hnonneg := (derivWithin_upperF_mem_Icc_two_mul hu0 hw1 ha0).1
    rw [derivWithin_upperF_of_sq_lt hu0 h ha0] at hnonneg ⊢
    exact ⟨hnonneg, upperFDeriv_lt_one_of_sq_lt hu1 h hw2 ha⟩

/-- Derivative bound `deriv (upperF u w) a ∈ [0, 1)` for `a ∈ [u^*, u]` when `u ^ 2 < w`. -/
theorem deriv_upperF_mem_Ico_of_sq_lt {u w a : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hw : u ^ 2 < w) (hw2 : w ≤ u) (ha : a ∈ Icc (upperStar u w) u) :
    deriv (upperF u w) a ∈ Ico 0 1 := by
  have hus : upperStar u w ∈ Icc 0 u := upperStar_mem_Icc hu1 hw.le hw2
  have ha0 : a ∈ Icc 0 u := ⟨hus.1.trans ha.1, ha.2⟩
  rw [deriv_upperF_of_sq_lt hw ha0]
  have hnonneg : 0 ≤ upperFDeriv u w a := by
    have h := (derivWithin_upperF_mem_Icc_two_mul hu0 hw.le ha0).1
    rwa [derivWithin_upperF_of_sq_lt hu0 hw ha0] at h
  exact ⟨hnonneg, upperFDeriv_lt_one_of_sq_lt hu1 hw hw2 ha⟩

/-- Derivative bound `deriv (upperF u w) a ∈ [0, 1)` on `(0, u) ∩ [u^*, u]` for all
`w ∈ [u^2, u]`. -/
theorem deriv_upperF_mem_Ico_of_mem_Ioo {u w a : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hw1 : u ^ 2 ≤ w) (hw2 : w ≤ u) (ha : a ∈ Icc (upperStar u w) u)
    (ha_open : a ∈ Ioo 0 u) :
    deriv (upperF u w) a ∈ Ico 0 1 := by
  have hmem := derivWithin_upperF_mem_Ico hu0 hu1 hw1 hw2 ha
  have hderiv : deriv (upperF u w) a = derivWithin (upperF u w) (Icc 0 u) a := by
    rw [(hasDerivAt_upperF_of_mem_Ioo hw1 ha_open).deriv,
      (hasDerivAt_upperF_of_mem_Ioo hw1 ha_open).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc hu0 a (Ioo_subset_Icc_self ha_open))]
  rwa [hderiv]

/-- Sub-identity bound `upperF u w a ≤ a` for `a ∈ [u^*, u]`. -/
theorem upperF_le_self_of_mem {u w a : ℝ} (hu1 : u < 1)
    (hw1 : u ^ 2 ≤ w) (hw2 : w ≤ u) (ha : a ∈ Icc (upperStar u w) u) :
    upperF u w a ≤ a := by
  have hus : upperStar u w ∈ Icc 0 u := upperStar_mem_Icc hu1 hw1 hw2
  rcases eq_or_lt_of_le hw1 with h | h
  · have ha0 : a ∈ Icc 0 u := ⟨hus.1.trans ha.1, ha.2⟩
    rw [upperF_eq_mul_of_eq_sq h.symm ha0]
    nlinarith [ha0.1, hu1]
  · let f₀ : ℝ → ℝ := fun x ↦ upperF u w x - x
    have hf₀_cont : ContinuousOn f₀ (Icc (upperStar u w) u) :=
      ((continuousOn_upperF hw1).mono (Icc_subset_Icc_left hus.1)).sub continuousOn_id
    have hf₀_anti : AntitoneOn f₀ (Icc (upperStar u w) u) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x ↦ upperFDeriv u w x - 1)
        (convex_Icc _ _) hf₀_cont ?_ ?_
      · intro x hx
        have hx' := interior_subset hx
        have hx0 : x ∈ Icc 0 u := ⟨hus.1.trans hx'.1, hx'.2⟩
        exact ((hasDerivAt_upperF_of_sq_lt h hx0).fun_sub (hasDerivAt_id x)).hasDerivWithinAt
      · intro x hx
        have hx' := interior_subset hx
        exact sub_nonpos.mpr (upperFDeriv_lt_one_of_sq_lt hu1 h hw2 hx').le
    have hle := hf₀_anti ⟨le_rfl, hus.2⟩ ha ha.1
    dsimp [f₀] at hle
    rw [upperF_upperStar hu1 hw1 hw2, sub_self] at hle
    linarith

/-- Nonnegativity `0 ≤ u - a - w + upperF u w a` for `a ∈ [u^*, u]`. -/
theorem sub_add_upperF_nonneg {u w a : ℝ} (hu1 : u < 1)
    (hw1 : u ^ 2 ≤ w) (hw2 : w ≤ u) (ha : a ∈ Icc (upperStar u w) u) :
    0 ≤ u - a - w + upperF u w a := by
  have hus : upperStar u w ∈ Icc 0 u := upperStar_mem_Icc hu1 hw1 hw2
  rcases eq_or_lt_of_le hw1 with h | h
  · have ha0 : a ∈ Icc 0 u := ⟨hus.1.trans ha.1, ha.2⟩
    rw [upperF_eq_mul_of_eq_sq h.symm ha0, ← h]
    nlinarith [ha0.2, sub_pos.mpr hu1]
  · let hfun : ℝ → ℝ := fun x ↦ u - x - w + upperF u w x
    have hh_cont : ContinuousOn hfun (Icc (upperStar u w) u) :=
      (((continuousOn_const.sub continuousOn_id).sub continuousOn_const).add
        ((continuousOn_upperF hw1).mono (Icc_subset_Icc_left hus.1)))
    have hh_anti : AntitoneOn hfun (Icc (upperStar u w) u) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x ↦ upperFDeriv u w x - 1)
        (convex_Icc _ _) hh_cont ?_ ?_
      · intro x hx
        have hx' := interior_subset hx
        have hx0 : x ∈ Icc 0 u := ⟨hus.1.trans hx'.1, hx'.2⟩
        have hd1 : HasDerivAt (fun t : ℝ ↦ u - t - w) (-1) x := by
          have hd0 : HasDerivAt (fun t : ℝ ↦ u - t - w) (0 - 1 - 0) x :=
            ((hasDerivAt_const x u).fun_sub (hasDerivAt_id x)).fun_sub (hasDerivAt_const x w)
          exact hd0.congr_deriv (by ring)
        have hd2 := hd1.fun_add (hasDerivAt_upperF_of_sq_lt h hx0)
        refine (hd2.congr_deriv ?_).hasDerivWithinAt
        ring
      · intro x hx
        have hx' := interior_subset hx
        linarith [upperFDeriv_lt_one_of_sq_lt hu1 h hw2 hx']
    have hle := hh_anti ha ⟨hus.2, le_rfl⟩ ha.2
    dsimp [hfun] at hle
    rw [upperF_self hw1] at hle
    linarith

end FunctionFCalculus

/-! ### 4. Lemma `function_g`: Survival Duality and Properties on `[u, 1]` -/

section FunctionG

private lemma survival_u_pos {u : ℝ} (hu1 : u < 1) : 0 < 1 - u := sub_pos.mpr hu1

private lemma survival_u_lt_one {u : ℝ} (hu0 : 0 < u) : 1 - u < 1 := sub_lt_self 1 hu0

private lemma survival_sq_le {u w : ℝ} (hw1 : u ^ 2 ≤ w) :
    (1 - u) ^ 2 ≤ w + 1 - 2 * u := by
  linarith [show w + 1 - 2 * u - (1 - u) ^ 2 = w - u ^ 2 by ring]

private lemma survival_le {u w : ℝ} (hw2 : w ≤ u) :
    w + 1 - 2 * u ≤ 1 - u := by
  linarith

private lemma w_pos {u w : ℝ} (hu0 : 0 < u) (hw1 : u ^ 2 ≤ w) : 0 < w :=
  (sq_pos_of_pos hu0).trans_le hw1

/-- Location `u^{**} ∈ [u, 1]`. -/
theorem upperStarStar_mem_Icc {u w : ℝ} (hu0 : 0 < u) (hw1 : u ^ 2 ≤ w) (hw2 : w ≤ u) :
    upperStarStar u w ∈ Icc u 1 := by
  have hwpos : 0 < w := w_pos hu0 hw1
  rw [mem_Icc, upperStarStar_apply]
  exact ⟨(le_div_iff₀ hwpos).mpr (by nlinarith), (div_le_one hwpos).mpr hw1⟩

/-- Strict inequality `u^{**} < 1` when `u ^ 2 < w`. -/
theorem upperStarStar_lt_one_of_sq_lt {u w : ℝ} (hu0 : 0 < u) (hw : u ^ 2 < w) :
    upperStarStar u w < 1 := by
  rw [upperStarStar_apply]
  exact (div_lt_one (w_pos hu0 hw.le)).mpr hw

/-- Strict inequality `u < u^{**}` when `w < u`. -/
theorem lt_upperStarStar_of_lt {u w : ℝ} (hu0 : 0 < u) (hw1 : u ^ 2 ≤ w) (hw2 : w < u) :
    u < upperStarStar u w := by
  rw [upperStarStar_apply, lt_div_iff₀ (w_pos hu0 hw1)]
  nlinarith

/-- Survival transformation identity `1 - \hat{u}^* = u^{**}`. -/
theorem one_sub_upperStar_hat {u w : ℝ} (hu0 : 0 < u) (hw1 : u ^ 2 ≤ w) :
    1 - upperStar (1 - u) (w + 1 - 2 * u) = upperStarStar u w := by
  have hwne : w ≠ 0 := (w_pos hu0 hw1).ne'
  rw [upperStar_apply, upperStarStar_apply]
  have hden : w + 1 - 2 * u + 1 - 2 * (1 - u) = w := by ring
  have hnum : w + 1 - 2 * u - (1 - u) ^ 2 = w - u ^ 2 := by ring
  rw [hden, hnum, one_sub_div hwne]
  ring

/-- Survival identity `g_{u,w}(a) = 2a - 1 + f_{1-u, w+1-2u}(1-a)` for `a ∈ [u, 1]`. -/
theorem upperG_eq_survival_upperF {u w a : ℝ} (hw1 : u ^ 2 ≤ w) (ha : a ∈ Icc u 1) :
    upperG u w a = 2 * a - 1 + upperF (1 - u) (w + 1 - 2 * u) (1 - a) := by
  have ha_hat : 1 - a ∈ Icc 0 (1 - u) := ⟨sub_nonneg.mpr ha.2, sub_le_sub_left ha.1 1⟩
  rw [upperF_eq_form2 (survival_sq_le hw1) ha_hat, upperG_apply]
  have h2 :
      (w + 1 - 2 * u - (1 - u) ^ 2) *
          ((1 - a) * (1 - u - (1 - a)) + (1 / 4 : ℝ) * (w + 1 - 2 * u - (1 - u) ^ 2)) =
        (w - u ^ 2) * ((1 - a) * (a - u) + (1 / 4 : ℝ) * (w - u ^ 2)) := by ring
  rw [h2]
  linarith

/-- Boundary value `upperG u w u = w`. -/
theorem upperG_self {u w : ℝ} (hw1 : u ^ 2 ≤ w) : upperG u w u = w := by
  rw [upperG_apply]
  have hb : 0 ≤ w - u ^ 2 := sub_nonneg.mpr hw1
  have hsqrt :
      Real.sqrt ((w - u ^ 2) * ((1 - u) * (u - u) + (1 / 4 : ℝ) * (w - u ^ 2))) =
        (1 / 2 : ℝ) * (w - u ^ 2) := by
    rw [sub_self, mul_zero, zero_add,
      show (w - u ^ 2) * ((1 / 4 : ℝ) * (w - u ^ 2)) = ((1 / 2 : ℝ) * (w - u ^ 2)) ^ 2 by ring,
      Real.sqrt_sq (by linarith)]
  rw [hsqrt]
  ring

/-- Boundary value `upperG u w 1 = 1 + w - u ^ 2`. -/
theorem upperG_one {u w : ℝ} (hw1 : u ^ 2 ≤ w) (hu1 : u ≤ 1) :
    upperG u w 1 = 1 + w - u ^ 2 := by
  rw [upperG_eq_survival_upperF hw1 ⟨hu1, le_rfl⟩, sub_self,
    upperF_zero (survival_sq_le hw1)]
  ring

/-- Fixed-point identity `g(u^{**}) = u^{**}`. -/
theorem upperG_upperStarStar {u w : ℝ} (hu0 : 0 < u) (hw1 : u ^ 2 ≤ w) (hw2 : w ≤ u) :
    upperG u w (upperStarStar u w) = upperStarStar u w := by
  have hmem : upperStarStar u w ∈ Icc u 1 := upperStarStar_mem_Icc hu0 hw1 hw2
  rw [upperG_eq_survival_upperF hw1 hmem, ← one_sub_upperStar_hat hu0 hw1]
  have hsub : 1 - (1 - upperStar (1 - u) (w + 1 - 2 * u)) =
      upperStar (1 - u) (w + 1 - 2 * u) := by ring
  rw [hsub, upperF_upperStar (survival_u_lt_one hu0) (survival_sq_le hw1) (survival_le hw2)]
  ring

/-- Twice continuous differentiability `ContDiffOn ℝ 2 (upperG u w) (Icc u 1)`. -/
theorem contDiffOn_upperG {u w : ℝ} (hw1 : u ^ 2 ≤ w) :
    ContDiffOn ℝ 2 (upperG u w) (Icc u 1) := by
  have hcomp : ContDiffOn ℝ 2 (fun a : ℝ ↦ upperF (1 - u) (w + 1 - 2 * u) (1 - a)) (Icc u 1) := by
    refine (contDiffOn_upperF (survival_sq_le hw1)).comp
      ((contDiff_const (c := (1 : ℝ))).sub contDiff_id).contDiffOn ?_
    intro a ha
    exact ⟨sub_nonneg.mpr ha.2, sub_le_sub_left ha.1 1⟩
  have hlin : ContDiffOn ℝ 2 (fun a : ℝ ↦ 2 * a - 1) (Icc u 1) :=
    (((contDiff_const (c := (2 : ℝ))).mul contDiff_id).sub
      (contDiff_const (c := (1 : ℝ)))).contDiffOn
  exact (hlin.add hcomp).congr fun a ha ↦ upperG_eq_survival_upperF hw1 ha

/-- Continuity of `upperG u w` on `[u, 1]`. -/
theorem continuousOn_upperG {u w : ℝ} (hw1 : u ^ 2 ≤ w) :
    ContinuousOn (upperG u w) (Icc u 1) :=
  (contDiffOn_upperG hw1).continuousOn

/-- Differentiability within `[u, 1]` of `upperG u w`. -/
theorem differentiableOn_upperG {u w : ℝ} (hw1 : u ^ 2 ≤ w) :
    DifferentiableOn ℝ (upperG u w) (Icc u 1) :=
  (contDiffOn_upperG hw1).differentiableOn (by norm_num)

/-- Concavity of `upperG u w` on `[u, 1]`. -/
theorem concaveOn_upperG {u w : ℝ} (hw1 : u ^ 2 ≤ w) :
    ConcaveOn ℝ (Icc u 1) (upperG u w) := by
  let A : ℝ →ᵃ[ℝ] ℝ :=
    { toFun := fun a ↦ 1 - a
      linear := -LinearMap.id
      map_vadd' := fun p v ↦ by simp [vadd_eq_add]; ring }
  have hpre : A ⁻¹' Icc 0 (1 - u) = Icc u 1 := by
    ext a
    simp only [mem_preimage, mem_Icc, A, AffineMap.coe_mk]
    constructor <;> intro h <;> constructor <;> linarith
  have hcomp : ConcaveOn ℝ (Icc u 1) (upperF (1 - u) (w + 1 - 2 * u) ∘ A) := by
    rw [← hpre]
    exact (concaveOn_upperF (survival_sq_le hw1)).comp_affineMap A
  have hlin : ConcaveOn ℝ (Icc u 1) (fun a : ℝ ↦ 2 * a - 1) := by
    refine ⟨convex_Icc u 1, fun x _ y _ a b _ _ hab ↦ ?_⟩
    change 2 * (a * x + b * y) - 1 ≥ a * (2 * x - 1) + b * (2 * y - 1)
    linarith [hab]
  have hsum := hlin.add hcomp
  refine ⟨convex_Icc u 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : a • x + b • y ∈ Icc u 1 := (convex_Icc u 1) hx hy ha hb hab
  have hval := hsum.2 hx hy ha hb hab
  change a * (2 * x - 1 + upperF (1 - u) (w + 1 - 2 * u) (1 - x)) +
      b * (2 * y - 1 + upperF (1 - u) (w + 1 - 2 * u) (1 - y)) ≤
    2 * (a * x + b * y) - 1 + upperF (1 - u) (w + 1 - 2 * u) (1 - (a * x + b * y)) at hval
  simp only [smul_eq_mul] at hxy ⊢
  rw [upperG_eq_survival_upperF hw1 hx, upperG_eq_survival_upperF hw1 hy,
    upperG_eq_survival_upperF hw1 hxy]
  exact hval

/-- Derivative survival formula on `[u, 1]`:
`derivWithin (upperG u w) (Icc u 1) a = 2 - derivWithin f_{1-u, w+1-2u} (Icc 0 (1-u)) (1-a)`. -/
theorem derivWithin_upperG_eq {u w a : ℝ} (hu1 : u < 1) (hw1 : u ^ 2 ≤ w)
    (ha : a ∈ Icc u 1) :
    derivWithin (upperG u w) (Icc u 1) a =
      2 - derivWithin (upperF (1 - u) (w + 1 - 2 * u)) (Icc 0 (1 - u)) (1 - a) := by
  have ha_hat : 1 - a ∈ Icc 0 (1 - u) := ⟨sub_nonneg.mpr ha.2, sub_le_sub_left ha.1 1⟩
  have hdiff_f : DifferentiableWithinAt ℝ (upperF (1 - u) (w + 1 - 2 * u))
      (Icc 0 (1 - u)) (1 - a) :=
    differentiableOn_upperF (survival_sq_le hw1) (1 - a) ha_hat
  have hd_f : HasDerivWithinAt (upperF (1 - u) (w + 1 - 2 * u))
      (derivWithin (upperF (1 - u) (w + 1 - 2 * u)) (Icc 0 (1 - u)) (1 - a))
      (Icc 0 (1 - u)) (1 - a) :=
    hdiff_f.hasDerivWithinAt
  have hd_sub : HasDerivWithinAt (fun x : ℝ ↦ 1 - x) (-1) (Icc u 1) a :=
    (((hasDerivAt_const a 1).fun_sub (hasDerivAt_id a)).congr_deriv (by ring)).hasDerivWithinAt
  have hmaps : MapsTo (fun x : ℝ ↦ 1 - x) (Icc u 1) (Icc 0 (1 - u)) :=
    fun x hx ↦ ⟨sub_nonneg.mpr hx.2, sub_le_sub_left hx.1 1⟩
  have hd_comp : HasDerivWithinAt (fun x : ℝ ↦ upperF (1 - u) (w + 1 - 2 * u) (1 - x))
      (derivWithin (upperF (1 - u) (w + 1 - 2 * u)) (Icc 0 (1 - u)) (1 - a) * (-1))
      (Icc u 1) a :=
    hd_f.comp a hd_sub hmaps
  have hd_lin : HasDerivWithinAt (fun x : ℝ ↦ 2 * x - 1) 2 (Icc u 1) a := by
    have h0 : HasDerivAt (fun x : ℝ ↦ 2 * x - 1) (2 * 1 - 0) a :=
      ((hasDerivAt_id a).const_mul 2).fun_sub (hasDerivAt_const a 1)
    exact (h0.congr_deriv (by ring)).hasDerivWithinAt
  have hd_sum := (hd_lin.fun_add hd_comp).congr
    (fun x hx ↦ upperG_eq_survival_upperF hw1 hx)
    (upperG_eq_survival_upperF hw1 ha)
  rw [hd_sum.derivWithin (uniqueDiffOn_Icc hu1 a ha)]
  ring

/-- Global derivative bounds `derivWithin (upperG u w) (Icc u 1) a ∈ [2 * u, 2]` on `[u, 1]`. -/
theorem derivWithin_upperG_mem_Icc_two_mul {u w a : ℝ} (hu1 : u < 1)
    (hw1 : u ^ 2 ≤ w) (ha : a ∈ Icc u 1) :
    derivWithin (upperG u w) (Icc u 1) a ∈ Icc (2 * u) 2 := by
  have ha_hat : 1 - a ∈ Icc 0 (1 - u) := ⟨sub_nonneg.mpr ha.2, sub_le_sub_left ha.1 1⟩
  have hmem := derivWithin_upperF_mem_Icc_two_mul (survival_u_pos hu1) (survival_sq_le hw1) ha_hat
  rw [derivWithin_upperG_eq hu1 hw1 ha]
  constructor <;> linarith [hmem.1, hmem.2]

/-- Strict monotonicity of `upperG u w` on `[u, 1]`. -/
theorem strictMonoOn_upperG {u w : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hw1 : u ^ 2 ≤ w) :
    StrictMonoOn (upperG u w) (Icc u 1) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := derivWithin (upperG u w) (Icc u 1))
    (convex_Icc u 1) (continuousOn_upperG hw1) ?_ ?_
  · intro a ha
    have ha' := interior_subset ha
    have hd := (differentiableOn_upperG hw1 a ha').hasDerivWithinAt
    exact hd.mono interior_subset
  · intro a ha
    have ha' := interior_subset ha
    have h1 := (derivWithin_upperG_mem_Icc_two_mul hu1 hw1 ha').1
    linarith

/-- Monotonicity of `upperG u w` on `[u, 1]`. -/
theorem monotoneOn_upperG {u w : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hw1 : u ^ 2 ≤ w) :
    MonotoneOn (upperG u w) (Icc u 1) :=
  (strictMonoOn_upperG hu0 hu1 hw1).monotoneOn

/-- `2`-Lipschitz bound for `upperG u w` on `[u, 1]`. -/
theorem lipschitzOnWith_upperG {u w : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hw1 : u ^ 2 ≤ w) :
    LipschitzOnWith 2 (upperG u w) (Icc u 1) := by
  refine (convex_Icc u 1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun a ha ↦ (differentiableOn_upperG hw1 a ha).hasDerivWithinAt) ?_
  intro a ha
  have hmem := derivWithin_upperG_mem_Icc_two_mul hu1 hw1 ha
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
    abs_of_nonneg (by linarith [hmem.1, hu0])]
  exact hmem.2

/-- Derivative bound `derivWithin (upperG u w) (Icc u 1) a ∈ [1, 2]` on `[u, u^{**}]`. -/
theorem derivWithin_upperG_mem_Icc {u w a : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hw1 : u ^ 2 ≤ w) (hw2 : w ≤ u) (ha : a ∈ Icc u (upperStarStar u w)) :
    derivWithin (upperG u w) (Icc u 1) a ∈ Icc 1 2 := by
  have hu2 : upperStarStar u w ∈ Icc u 1 := upperStarStar_mem_Icc hu0 hw1 hw2
  have ha1 : a ∈ Icc u 1 := ⟨ha.1, ha.2.trans hu2.2⟩
  have hhat : upperStar (1 - u) (w + 1 - 2 * u) = 1 - upperStarStar u w := by
    linarith [one_sub_upperStar_hat hu0 hw1]
  have ha_hat : 1 - a ∈ Icc (upperStar (1 - u) (w + 1 - 2 * u)) (1 - u) := by
    rw [mem_Icc, hhat]
    exact ⟨sub_le_sub_left ha.2 1, sub_le_sub_left ha.1 1⟩
  have hmem := derivWithin_upperF_mem_Ico (survival_u_pos hu1) (survival_u_lt_one hu0)
    (survival_sq_le hw1) (survival_le hw2) ha_hat
  rw [derivWithin_upperG_eq hu1 hw1 ha1]
  exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩

/-- Uniform `HasDerivAt` for `upperG u w` on `[u, 1]` across all `w ≥ u ^ 2`. -/
theorem hasDerivAt_upperG_of_mem_Icc {u w a : ℝ} (hu1 : u < 1) (hw1 : u ^ 2 ≤ w)
    (ha : a ∈ Icc u 1) :
    HasDerivAt (upperG u w) (derivWithin (upperG u w) (Icc u 1) a) a := by
  rcases eq_or_lt_of_le hw1 with h | h
  · have hlin : upperG u w = fun x ↦ (u + 1) * x - u := by
      ext x
      rw [upperG_apply, ← h, sub_self, zero_mul, Real.sqrt_zero]
      ring
    have hd_all : ∀ x : ℝ, HasDerivAt (upperG u w) (u + 1) x := by
      intro x
      rw [hlin]
      have h0 : HasDerivAt (fun t : ℝ ↦ (u + 1) * t - u) ((u + 1) * 1 - 0) x :=
        ((hasDerivAt_id x).const_mul (u + 1)).fun_sub (hasDerivAt_const x u)
      exact h0.congr_deriv (by ring)
    have hdw := (hd_all a).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hu1 a ha)
    rw [hdw]
    exact hd_all a
  · have hrad : 0 < (w - u ^ 2) * ((1 - a) * (a - u) + (1 / 4 : ℝ) * (w - u ^ 2)) := by
      apply mul_pos (sub_pos.mpr h)
      nlinarith [sub_nonneg.mpr ha.1, sub_nonneg.mpr ha.2, sub_pos.mpr h]
    have hd_poly : HasDerivAt (fun x : ℝ ↦ (w - u ^ 2) * ((1 - x) * (x - u) +
        (1 / 4 : ℝ) * (w - u ^ 2)))
        ((w - u ^ 2) * ((-1) * (a - u) + (1 - a) * 1)) a := by
      have h1a : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) a :=
        ((hasDerivAt_const a 1).fun_sub (hasDerivAt_id a)).congr_deriv (by ring)
      have h1b : HasDerivAt (fun x : ℝ ↦ x - u) 1 a :=
        ((hasDerivAt_id a).fun_sub (hasDerivAt_const a u)).congr_deriv (by ring)
      exact ((h1a.fun_mul h1b).add_const ((1 / 4 : ℝ) * (w - u ^ 2))).const_mul (w - u ^ 2)
    have hd_sqrt := hd_poly.sqrt hrad.ne'
    have hd_lin : HasDerivAt (fun x : ℝ ↦ x * u + x - u + (1 / 2 : ℝ) * (w - u ^ 2))
        (u + 1) a := by
      have h1 : HasDerivAt (fun x : ℝ ↦ x * u + x) (1 * u + 1) a :=
        ((hasDerivAt_id a).mul_const u).fun_add (hasDerivAt_id a)
      exact (((h1.fun_sub (hasDerivAt_const a u)).add_const
        ((1 / 2 : ℝ) * (w - u ^ 2))).congr_deriv (by ring))
    have hd_all : HasDerivAt (upperG u w)
        ((u + 1) + (w - u ^ 2) * ((-1) * (a - u) + (1 - a) * 1) /
          (2 * Real.sqrt ((w - u ^ 2) * ((1 - a) * (a - u) + (1 / 4 : ℝ) * (w - u ^ 2))))) a := by
      rw [upperG_def]
      exact hd_lin.fun_add hd_sqrt
    rw [hd_all.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hu1 a ha)]
    exact hd_all

/-- Derivative bound `deriv (upperG u w) a ∈ [1, 2]` on `[u, u^{**}]` for all `w ∈ [u^2, u]`. -/
theorem deriv_upperG_mem_Icc {u w a : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hw1 : u ^ 2 ≤ w) (hw2 : w ≤ u) (ha : a ∈ Icc u (upperStarStar u w)) :
    deriv (upperG u w) a ∈ Icc 1 2 := by
  have hu2 := upperStarStar_mem_Icc hu0 hw1 hw2
  have ha1 : a ∈ Icc u 1 := ⟨ha.1, ha.2.trans hu2.2⟩
  rw [(hasDerivAt_upperG_of_mem_Icc hu1 hw1 ha1).deriv]
  exact derivWithin_upperG_mem_Icc hu0 hu1 hw1 hw2 ha

/-- Nonnegativity `0 ≤ u - a - w + upperG u w a` for `a ∈ [u, u^{**}]`. -/
theorem sub_add_upperG_nonneg {u w a : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hw1 : u ^ 2 ≤ w) (hw2 : w ≤ u) (ha : a ∈ Icc u (upperStarStar u w)) :
    0 ≤ u - a - w + upperG u w a := by
  have hu2 := upperStarStar_mem_Icc hu0 hw1 hw2
  let hfun : ℝ → ℝ := fun x ↦ u - x - w + upperG u w x
  have hh_cont : ContinuousOn hfun (Icc u (upperStarStar u w)) :=
    (((continuousOn_const.sub continuousOn_id).sub continuousOn_const).add
      ((continuousOn_upperG hw1).mono (Icc_subset_Icc_right hu2.2)))
  have hh_mono : MonotoneOn hfun (Icc u (upperStarStar u w)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun x ↦ derivWithin (upperG u w) (Icc u 1) x - 1)
      (convex_Icc _ _) hh_cont ?_ ?_
    · intro x hx
      have hx' := interior_subset hx
      have hx1 : x ∈ Icc u 1 := ⟨hx'.1, hx'.2.trans hu2.2⟩
      have hd1 : HasDerivAt (fun t : ℝ ↦ u - t - w) (-1) x := by
        have hd0 : HasDerivAt (fun t : ℝ ↦ u - t - w) (0 - 1 - 0) x :=
          ((hasDerivAt_const x u).fun_sub (hasDerivAt_id x)).fun_sub (hasDerivAt_const x w)
        exact hd0.congr_deriv (by ring)
      refine ((hd1.fun_add (hasDerivAt_upperG_of_mem_Icc hu1 hw1 hx1)).congr_deriv
        ?_).hasDerivWithinAt
      ring
    · intro x hx
      have hx' := interior_subset hx
      linarith [(derivWithin_upperG_mem_Icc hu0 hu1 hw1 hw2 hx').1]
  have hle := hh_mono ⟨le_rfl, hu2.1⟩ ha ha.1
  dsimp [hfun] at hle
  rw [upperG_self hw1] at hle
  linarith

/-- Sub-identity bound `upperG u w a ≤ a` for `a ∈ [u, u^{**}]`. -/
theorem upperG_le_self_of_mem {u w a : ℝ} (hu0 : 0 < u)
    (hw1 : u ^ 2 ≤ w) (hw2 : w ≤ u) (ha : a ∈ Icc u (upperStarStar u w)) :
    upperG u w a ≤ a := by
  have hu2 := upperStarStar_mem_Icc hu0 hw1 hw2
  have ha1 : a ∈ Icc u 1 := ⟨ha.1, ha.2.trans hu2.2⟩
  rw [upperG_eq_survival_upperF hw1 ha1]
  have hhat : upperStar (1 - u) (w + 1 - 2 * u) = 1 - upperStarStar u w := by
    linarith [one_sub_upperStar_hat hu0 hw1]
  have ha_hat : 1 - a ∈ Icc (upperStar (1 - u) (w + 1 - 2 * u)) (1 - u) := by
    rw [mem_Icc, hhat]
    exact ⟨sub_le_sub_left ha.2 1, sub_le_sub_left ha.1 1⟩
  have hle := upperF_le_self_of_mem (survival_u_lt_one hu0)
    (survival_sq_le hw1) (survival_le hw2) ha_hat
  linarith

end FunctionG

end Papers.arxiv_2610_13846
