module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Regina S. Burachik, C. Yalçın Kaya,
   Xuemei Liu, "A Primal--Dual Penalty Algorithm and Optimal Control of the Double Integrator",
   arXiv:2606.06756, https://arxiv.org/abs/2606.06756. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06756.DualCharacterization

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Regional Dual Functions, Least Exact Penalty Parameter, and Envelope Derivative

Formalization of Table 3, Remark 3.3, Corollary 3.1, Remark 3.4, Corollary 3.2, and the envelope
differentiability of the dual function in Regina S. Burachik, C. Yalçın Kaya, and Xuemei Liu,
*A Primal--Dual Penalty Algorithm and Optimal Control of the Double Integrator*,
`arXiv:2606.06756`.

## Main declarations

* `diDualFun_eq_of_mem_I`--`diDualFun_eq_of_mem_XIII`: explicit piecewise dual functions across
  Regions `I`--`XIII` (Table 3 and Remark 3.3).
* `diMinimizer_one_one`, `diDualFun_one_one`, `optControl_solves_one_one`: Corollary 3.1
  (`\\label{cor:boundary01_p1}`) for $(s_0, s_f, v_0, v_f) = (0, 0, 1, 0)$.
* `forall_pos_diMinimizer_eq_zero_iff`, `forall_pos_diMinimizer_boundary_eq_zero_iff`: Remark 3.4
  (`\\label{rem:r1_r2_0}`).
* `diMinimizer_and_states_of_feasible`, `isExactPenaltyParam_cBar`,
  `isLeastExactPenaltyParam_cBar`, `isPosLeastExactPenaltyParam_cBar_iff`, `diDualFun_cBar`,
  `isMaxOn_diDualFun_of_cBar_le`: Corollary 3.2 (`\\label{cor:solution_exactParameter_p1}`).
* `norm_diMinimizer_sub_le`, `continuousOn_diMinimizer`, `continuousOn_diH_diMinimizer`,
  `continuousOn_sigma_diMinimizer`, `concaveOn_diDualFun`, `hasDerivAt_diDualFun`: global Lipschitz
  continuity on $[0, \\infty)$ and Danskin derivative $q'(c) = \\sigma(h(u_c))$ on $(0, \\infty)$.

## Source correspondence

* Remark 3.3 and Table 3 (`\\label{table:r1r2Dual}`): `diDualFun_eq_of_mem_I`--
  `diDualFun_eq_of_mem_XIII`.
* Corollary 3.1 (`\\label{cor:boundary01_p1}`) and Section 2.3 Figure 1: `diMinimizer_one_one`,
  `diDualFun_one_one`, `optControl_solves_one_one`.
* Remark 3.4 (`\\label{rem:r1_r2_0}`): `forall_pos_diMinimizer_eq_zero_iff`,
  `forall_pos_diMinimizer_boundary_eq_zero_iff`.
* Corollary 3.2 (`\\label{cor:solution_exactParameter_p1}`): `diMinimizer_and_states_of_feasible`,
  `isLeastExactPenaltyParam_cBar`, `isPosLeastExactPenaltyParam_cBar_iff`, `diDualFun_cBar`,
  `isMaxOn_diDualFun_of_cBar_le`.
* Remark 3.5 (`\\label{rem:Newton_PDP_P1}`): `hasDerivAt_diDualFun`.

## Formalization Notes

* Corollary 3.2(ii) (`PDP_DI.tex:925--940`): $\\bar{c} = 0$ when $(r_1, r_2) = (0, 0)$, so
  `isLeastExactPenaltyParam_cBar` holds unconditionally while `isPosLeastExactPenaltyParam_cBar_iff`
  characterizes strict positivity by $(r_1, r_2) \\ne (0, 0)$ (counterexample in `Errata.lean`).
-/

public section

open Set Filter MeasureTheory PaperLib
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2606_06756

/-! ### 3. Table 3 & Remark 3.3: Regional Dual Functions -/

/-- Table 3, Region I piecewise formula for `diDualFun`. -/
theorem diDualFun_eq_of_mem_I {r₁ r₂ c : ℝ} (h : (r₁, r₂) ∈ regionSet .I) (hc : 0 < c) :
    diDualFun r₁ r₂ c =
      if c < (2 / 3 : ℝ) * r₂ then caseDual 0 r₁ r₂ c
      else if c < 12 * r₁ - 6 * r₂ then caseDual 6 r₁ r₂ c
      else caseDual 8 r₁ r₂ c := by
  split_ifs with h1 h2
  · exact (diMinimizer_eq_of_mem_VSet ((mem_VSet_iff_of_mem_I h 0 c).mpr ⟨hc, h1⟩)).2.2.2
  · exact (diMinimizer_eq_of_mem_VSet
      ((mem_VSet_iff_of_mem_I h 6 c).mpr ⟨not_lt.mp h1, h2⟩)).2.2.2
  · exact (diMinimizer_eq_of_mem_VSet ((mem_VSet_iff_of_mem_I h 8 c).mpr (not_lt.mp h2))).2.2.2

/-- Table 3, Region II piecewise formula for `diDualFun`. -/
theorem diDualFun_eq_of_mem_II {r₁ r₂ c : ℝ} (h : (r₁, r₂) ∈ regionSet .II) (hc : 0 < c) :
    diDualFun r₁ r₂ c =
      if c < (6 / 5 : ℝ) * r₁ then caseDual 0 r₁ r₂ c
      else if c < -6 * r₁ + 4 * r₂ then caseDual 4 r₁ r₂ c
      else caseDual 8 r₁ r₂ c := by
  split_ifs with h1 h2
  · exact (diMinimizer_eq_of_mem_VSet ((mem_VSet_iff_of_mem_II h 0 c).mpr ⟨hc, h1⟩)).2.2.2
  · exact (diMinimizer_eq_of_mem_VSet
      ((mem_VSet_iff_of_mem_II h 4 c).mpr ⟨not_lt.mp h1, h2⟩)).2.2.2
  · exact (diMinimizer_eq_of_mem_VSet ((mem_VSet_iff_of_mem_II h 8 c).mpr (not_lt.mp h2))).2.2.2

/-- Table 3, Region III piecewise formula for `diDualFun`. -/
theorem diDualFun_eq_of_mem_III {r₁ r₂ c : ℝ} (h : (r₁, r₂) ∈ regionSet .III) (hc : 0 < c) :
    diDualFun r₁ r₂ c =
      if c < (6 / 5 : ℝ) * r₁ then caseDual 0 r₁ r₂ c
      else if c ≤ 6 * r₁ then caseDual 4 r₁ r₂ c
      else if c < 2 * r₂ then caseDual 2 r₁ r₂ c
      else if c < -12 * r₁ + 6 * r₂ then caseDual 7 r₁ r₂ c
      else caseDual 8 r₁ r₂ c := by
  split_ifs with h1 h2 h3 h4
  · exact (diMinimizer_eq_of_mem_VSet ((mem_VSet_iff_of_mem_III h 0 c).mpr ⟨hc, h1⟩)).2.2.2
  · exact (diMinimizer_eq_of_mem_VSet
      ((mem_VSet_iff_of_mem_III h 4 c).mpr ⟨not_lt.mp h1, h2⟩)).2.2.2
  · exact (diMinimizer_eq_of_mem_VSet
      ((mem_VSet_iff_of_mem_III h 2 c).mpr ⟨not_le.mp h2, h3⟩)).2.2.2
  · exact (diMinimizer_eq_of_mem_VSet
      ((mem_VSet_iff_of_mem_III h 7 c).mpr ⟨not_lt.mp h3, h4⟩)).2.2.2
  · exact (diMinimizer_eq_of_mem_VSet ((mem_VSet_iff_of_mem_III h 8 c).mpr (not_lt.mp h4))).2.2.2

/-- Table 3, Region IV piecewise formula for `diDualFun`. -/
theorem diDualFun_eq_of_mem_IV {r₁ r₂ c : ℝ} (h : (r₁, r₂) ∈ regionSet .IV) (hc : 0 < c) :
    diDualFun r₁ r₂ c =
      if c < 2 * r₂ then caseDual 2 r₁ r₂ c
      else if c < -12 * r₁ + 6 * r₂ then caseDual 7 r₁ r₂ c
      else caseDual 8 r₁ r₂ c := by
  split_ifs with h1 h2
  · exact (diMinimizer_eq_of_mem_VSet ((mem_VSet_iff_of_mem_IV h 2 c).mpr ⟨hc, h1⟩)).2.2.2
  · exact (diMinimizer_eq_of_mem_VSet
      ((mem_VSet_iff_of_mem_IV h 7 c).mpr ⟨not_lt.mp h1, h2⟩)).2.2.2
  · exact (diMinimizer_eq_of_mem_VSet ((mem_VSet_iff_of_mem_IV h 8 c).mpr (not_lt.mp h2))).2.2.2

/-- Table 3, Region V piecewise formula for `diDualFun`. -/
theorem diDualFun_eq_of_mem_V {r₁ r₂ c : ℝ} (h : (r₁, r₂) ∈ regionSet .V) (hc : 0 < c) :
    diDualFun r₁ r₂ c =
      if c < -(2 / 3 : ℝ) * r₂ then caseDual 3 r₁ r₂ c
      else if c < -12 * r₁ + 6 * r₂ then caseDual 7 r₁ r₂ c
      else caseDual 8 r₁ r₂ c := by
  split_ifs with h1 h2
  · exact (diMinimizer_eq_of_mem_VSet ((mem_VSet_iff_of_mem_V h 3 c).mpr ⟨hc, h1⟩)).2.2.2
  · exact (diMinimizer_eq_of_mem_VSet
      ((mem_VSet_iff_of_mem_V h 7 c).mpr ⟨not_lt.mp h1, h2⟩)).2.2.2
  · exact (diMinimizer_eq_of_mem_VSet ((mem_VSet_iff_of_mem_V h 8 c).mpr (not_lt.mp h2))).2.2.2

/-- Table 3, Region VI piecewise formula for `diDualFun`. -/
theorem diDualFun_eq_of_mem_VI {r₁ r₂ c : ℝ} (h : (r₁, r₂) ∈ regionSet .VI) (hc : 0 < c) :
    diDualFun r₁ r₂ c =
      if c < -(6 / 5 : ℝ) * r₁ then caseDual 3 r₁ r₂ c
      else if c < 6 * r₁ - 4 * r₂ then caseDual 5 r₁ r₂ c
      else caseDual 8 r₁ r₂ c := by
  split_ifs with h1 h2
  · exact (diMinimizer_eq_of_mem_VSet ((mem_VSet_iff_of_mem_VI h 3 c).mpr ⟨hc, h1⟩)).2.2.2
  · exact (diMinimizer_eq_of_mem_VSet
      ((mem_VSet_iff_of_mem_VI h 5 c).mpr ⟨not_lt.mp h1, h2⟩)).2.2.2
  · exact (diMinimizer_eq_of_mem_VSet ((mem_VSet_iff_of_mem_VI h 8 c).mpr (not_lt.mp h2))).2.2.2

/-- Table 3, Region VII piecewise formula for `diDualFun`. -/
theorem diDualFun_eq_of_mem_VII {r₁ r₂ c : ℝ} (h : (r₁, r₂) ∈ regionSet .VII) (hc : 0 < c) :
    diDualFun r₁ r₂ c =
      if c < -(6 / 5 : ℝ) * r₁ then caseDual 3 r₁ r₂ c
      else if c ≤ -6 * r₁ then caseDual 5 r₁ r₂ c
      else if c < -2 * r₂ then caseDual 1 r₁ r₂ c
      else if c < 12 * r₁ - 6 * r₂ then caseDual 6 r₁ r₂ c
      else caseDual 8 r₁ r₂ c := by
  split_ifs with h1 h2 h3 h4
  · exact (diMinimizer_eq_of_mem_VSet ((mem_VSet_iff_of_mem_VII h 3 c).mpr ⟨hc, h1⟩)).2.2.2
  · exact (diMinimizer_eq_of_mem_VSet
      ((mem_VSet_iff_of_mem_VII h 5 c).mpr ⟨not_lt.mp h1, h2⟩)).2.2.2
  · exact (diMinimizer_eq_of_mem_VSet
      ((mem_VSet_iff_of_mem_VII h 1 c).mpr ⟨not_le.mp h2, h3⟩)).2.2.2
  · exact (diMinimizer_eq_of_mem_VSet
      ((mem_VSet_iff_of_mem_VII h 6 c).mpr ⟨not_lt.mp h3, h4⟩)).2.2.2
  · exact (diMinimizer_eq_of_mem_VSet ((mem_VSet_iff_of_mem_VII h 8 c).mpr (not_lt.mp h4))).2.2.2

/-- Table 3, Region VIII piecewise formula for `diDualFun`. -/
theorem diDualFun_eq_of_mem_VIII {r₁ r₂ c : ℝ} (h : (r₁, r₂) ∈ regionSet .VIII) (hc : 0 < c) :
    diDualFun r₁ r₂ c =
      if c < -2 * r₂ then caseDual 1 r₁ r₂ c
      else if c < 12 * r₁ - 6 * r₂ then caseDual 6 r₁ r₂ c
      else caseDual 8 r₁ r₂ c := by
  split_ifs with h1 h2
  · exact (diMinimizer_eq_of_mem_VSet ((mem_VSet_iff_of_mem_VIII h 1 c).mpr ⟨hc, h1⟩)).2.2.2
  · exact (diMinimizer_eq_of_mem_VSet
      ((mem_VSet_iff_of_mem_VIII h 6 c).mpr ⟨not_lt.mp h1, h2⟩)).2.2.2
  · exact (diMinimizer_eq_of_mem_VSet ((mem_VSet_iff_of_mem_VIII h 8 c).mpr (not_lt.mp h2))).2.2.2

/-- Table 3, Region IX piecewise formula for `diDualFun`. -/
theorem diDualFun_eq_of_mem_IX {r₁ r₂ c : ℝ} (h : (r₁, r₂) ∈ regionSet .IX) (hc : 0 < c) :
    diDualFun r₁ r₂ c =
      if c < (6 / 5 : ℝ) * r₁ then caseDual 0 r₁ r₂ c else caseDual 8 r₁ r₂ c := by
  split_ifs with h1
  · exact (diMinimizer_eq_of_mem_VSet ((mem_VSet_iff_of_mem_IX h 0 c).mpr ⟨hc, h1⟩)).2.2.2
  · exact (diMinimizer_eq_of_mem_VSet ((mem_VSet_iff_of_mem_IX h 8 c).mpr (not_lt.mp h1))).2.2.2

/-- Table 3, Region X piecewise formula for `diDualFun`. -/
theorem diDualFun_eq_of_mem_X {r₁ r₂ c : ℝ} (h : (r₁, r₂) ∈ regionSet .X) (hc : 0 < c) :
    diDualFun r₁ r₂ c =
      if c < -(6 / 5 : ℝ) * r₁ then caseDual 3 r₁ r₂ c else caseDual 8 r₁ r₂ c := by
  split_ifs with h1
  · exact (diMinimizer_eq_of_mem_VSet ((mem_VSet_iff_of_mem_X h 3 c).mpr ⟨hc, h1⟩)).2.2.2
  · exact (diMinimizer_eq_of_mem_VSet ((mem_VSet_iff_of_mem_X h 8 c).mpr (not_lt.mp h1))).2.2.2

/-- Table 3, Region XI piecewise formula for `diDualFun`. -/
theorem diDualFun_eq_of_mem_XI {r₁ r₂ c : ℝ} (h : (r₁, r₂) ∈ regionSet .XI) (hc : 0 < c) :
    diDualFun r₁ r₂ c =
      if c < 12 * r₁ - 6 * r₂ then caseDual 6 r₁ r₂ c else caseDual 8 r₁ r₂ c := by
  split_ifs with h1
  · exact (diMinimizer_eq_of_mem_VSet ((mem_VSet_iff_of_mem_XI h 6 c).mpr ⟨hc, h1⟩)).2.2.2
  · exact (diMinimizer_eq_of_mem_VSet ((mem_VSet_iff_of_mem_XI h 8 c).mpr (not_lt.mp h1))).2.2.2

/-- Table 3, Region XII piecewise formula for `diDualFun`. -/
theorem diDualFun_eq_of_mem_XII {r₁ r₂ c : ℝ} (h : (r₁, r₂) ∈ regionSet .XII) (hc : 0 < c) :
    diDualFun r₁ r₂ c =
      if c < -12 * r₁ + 6 * r₂ then caseDual 7 r₁ r₂ c else caseDual 8 r₁ r₂ c := by
  split_ifs with h1
  · exact (diMinimizer_eq_of_mem_VSet ((mem_VSet_iff_of_mem_XII h 7 c).mpr ⟨hc, h1⟩)).2.2.2
  · exact (diMinimizer_eq_of_mem_VSet ((mem_VSet_iff_of_mem_XII h 8 c).mpr (not_lt.mp h1))).2.2.2

/-- Table 3, Region XIII constant zero formula for `diDualFun`. -/
theorem diDualFun_eq_of_mem_XIII {r₁ r₂ c : ℝ} (h : (r₁, r₂) ∈ regionSet .XIII) (hc : 0 < c) :
    diDualFun r₁ r₂ c = caseDual 8 r₁ r₂ c :=
  (diMinimizer_eq_of_mem_VSet ((mem_VSet_iff_of_mem_XIII h 8 c).mpr hc)).2.2.2

/-! ### 4. Corollary 3.1 & Remark 3.4 -/

private lemma one_one_mem_I : ((1 : ℝ), (1 : ℝ)) ∈ regionSet .I := by
  rw [mem_regionSet_iff]; norm_num

/-- **Corollary 3.1**, control part: for boundary values
`(s₀, s_f, v₀, v_f) = (0, 0, 1, 0)` (`(r₁, r₂) = (1, 1)`), `diMinimizer 1 1 c` is given by the
three-piece affine formula on `(0, 2/3)`, `[2/3, 6)`, and `[6, ∞)`. -/
theorem diMinimizer_one_one {c : ℝ} (hc : 0 < c) :
    diMinimizer (r1 0 0 1) (r2 1 0) c =
      if c < (2 / 3 : ℝ) then affineL2 c (-2 * c)
      else if c < 6 then affineL2 c (-(c + 2) / 2)
      else affineL2 6 (-4) := by
  have hr : r1 0 0 1 = 1 ∧ r2 1 0 = 1 := by rw [r1_def, r2_def]; norm_num
  rw [hr.1, hr.2]
  split_ifs with h1 h2
  · have hv : ((1 : ℝ), (1 : ℝ), c) ∈ VSet 0 := by
      rw [VSet_zero, mem_V1_iff_of_mem_I one_one_mem_I]
      exact ⟨hc, by linarith⟩
    rw [(diMinimizer_eq_of_mem_VSet hv).2.1, caseControl_def, caseSlope_zero, caseIntercept_zero]
  · have hv : ((1 : ℝ), (1 : ℝ), c) ∈ VSet 6 := by
      rw [VSet_six, mem_V7_iff_of_mem_I one_one_mem_I]
      exact ⟨by linarith [not_lt.mp h1], by linarith⟩
    rw [(diMinimizer_eq_of_mem_VSet hv).2.1, caseControl_def, affineL2_eq_iff]
    simp only [caseSlope_six, caseIntercept_six]; exact ⟨trivial, by ring⟩
  · have hv : ((1 : ℝ), (1 : ℝ), c) ∈ VSet 8 := by
      rw [VSet_eight, mem_V9_iff_of_mem_I one_one_mem_I]
      linarith [not_lt.mp h2]
    rw [(diMinimizer_eq_of_mem_VSet hv).2.1, caseControl_def, affineL2_eq_iff]
    simp only [caseSlope_eight, caseIntercept_eight]; constructor <;> norm_num

/-- **Corollary 3.1**, dual part: closed-form three-piece dual
function `q(c)` for `(s₀, s_f, v₀, v_f) = (0, 0, 1, 0)`. -/
theorem diDualFun_one_one {c : ℝ} (hc : 0 < c) :
    diDualFun (r1 0 0 1) (r2 1 0) c =
      if c < (2 / 3 : ℝ) then -(7 / 6 : ℝ) * c ^ 2 + 2 * c
      else if c < 6 then -c ^ 2 / 24 + c / 2 + 1 / 2
      else 2 := by
  have hr : r1 0 0 1 = 1 ∧ r2 1 0 = 1 := by rw [r1_def, r2_def]; norm_num
  rw [hr.1, hr.2, diDualFun_eq_of_mem_I one_one_mem_I hc,
    show (2 / 3 : ℝ) * 1 = 2 / 3 by norm_num, show (12 : ℝ) * 1 - 6 * 1 = 6 by norm_num]
  split_ifs <;> simp only [caseDual_zero, caseDual_six, caseDual_eight, diMinVal_def] <;> ring

/-- **Corollary 3.1** concluding claim and Section 2.3 (`PDP_DI.tex:371`): for `c ≥ 6`,
`diMinimizer 1 1 c = affineL2 6 (-4)` solves Problem (P) with `x₁(t) = t^3 - 2 t^2 + t` and
`x₂(t) = 3 t^2 - 4 t + 1`. -/
theorem optControl_solves_one_one {c : ℝ} (hc : 6 ≤ c) (t : ℝ) :
    diMinimizer (r1 0 0 1) (r2 1 0) c = affineL2 6 (-4) ∧
      affineL2 6 (-4) ∈ diSolSet (r1 0 0 1) (r2 1 0) ∧
      optState1 0 0 1 0 t = t ^ 3 - 2 * t ^ 2 + t ∧
      optState2 0 0 1 0 t = 3 * t ^ 2 - 4 * t + 1 := by
  have hctrl : diMinimizer (r1 0 0 1) (r2 1 0) c = affineL2 6 (-4) := by
    rw [diMinimizer_one_one (by linarith)]
    split_ifs with h1 h2 <;> first | linarith | rfl
  refine ⟨hctrl, ?_, ?_, ?_⟩
  · rw [mem_diSolSet_iff_eq_optControlL2, optControlL2_def, affineL2_eq_iff, r1_def, r2_def]
    constructor <;> norm_num
  · rw [optState1_def, optC1_def, optC2_def]; ring
  · rw [optState2_def, optC1_def, optC2_def]; ring

/-- **Remark 3.4**: `diMinimizer r₁ r₂ c = 0` for all `c > 0` if and only
if `(r₁, r₂) = (0, 0)`. -/
theorem forall_pos_diMinimizer_eq_zero_iff (r₁ r₂ : ℝ) :
    (∀ c > 0, diMinimizer r₁ r₂ c = 0) ↔ r₁ = 0 ∧ r₂ = 0 := by
  constructor
  · intro h
    let c₀ : ℝ := max 1 (cBar r₁ r₂)
    have hc₀_pos : 0 < c₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hv : (r₁, r₂, c₀) ∈ VSet 8 := by
      rw [VSet_eight, mem_V9_iff_cBar]
      exact ⟨hc₀_pos, le_max_right _ _⟩
    have hctrl : affineL2 (12 * r₁ - 6 * r₂) (-6 * r₁ + 2 * r₂) = affineL2 0 0 := by
      rw [affineL2_zero_zero, ← h c₀ hc₀_pos, (diMinimizer_eq_of_mem_VSet hv).2.1,
        caseControl_def, caseSlope_eight, caseIntercept_eight]
    rw [affineL2_eq_iff] at hctrl
    exact ⟨by linarith [hctrl.1, hctrl.2], by linarith [hctrl.1, hctrl.2]⟩
  · rintro ⟨rfl, rfl⟩ c hc
    exact diMinimizer_zero_zero hc.le

/-- Boundary-condition form of **Remark 3.4** (`PDP_DI.tex:651--667`): `u_c = 0` for all `c > 0`
iff `s_f - s₀ = v₀` and `v₀ = v_f` (constant-velocity motion). -/
theorem forall_pos_diMinimizer_boundary_eq_zero_iff (s₀ s_f v₀ v_f : ℝ) :
    (∀ c > 0, diMinimizer (r1 s₀ s_f v₀) (r2 v₀ v_f) c = 0) ↔ s_f - s₀ = v₀ ∧ v₀ = v_f := by
  rw [forall_pos_diMinimizer_eq_zero_iff, r1_def, r2_def]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-! ### 5. Corollary 3.2 -/

/-- At `c = 0`, the unique minimizer of `L(·, 0) = φ(·)` is `0` for any `(r₁, r₂)`. -/
@[simp]
theorem diMinimizer_zero (r₁ r₂ : ℝ) : diMinimizer r₁ r₂ 0 = 0 := by
  symm
  rw [eq_diMinimizer_iff_exists_isSubgradAlpha le_rfl]
  exact ⟨signFun (diH1 r₁ 0), signFun (diH2 r₂ 0),
    ⟨signFun_mem_Icc _, signFun_mem_Icc _, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    by simp [affineL2_zero_zero]⟩

/-- At `c = 0`, `diDualFun r₁ r₂ 0 = 0`. -/
@[simp]
theorem diDualFun_zero (r₁ r₂ : ℝ) : diDualFun r₁ r₂ 0 = 0 := by
  rw [diDualFun_eq_diLagrangian_diMinimizer r₁ r₂ le_rfl, diMinimizer_zero, diLagrangian_apply,
    diPhi_def, norm_zero]
  ring

/-- Explicit state trajectories `\eqref{eq:abxP1}` for `affineL2 a b` on `[0, 1]`. -/
theorem diState_affineL2_of_mem_Icc (s₀ v₀ a b : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    diState2 v₀ (affineL2 a b) t = (1 / 2 : ℝ) * a * t ^ 2 + b * t + v₀ ∧
      diState1 s₀ v₀ (affineL2 a b) t =
        (1 / 6 : ℝ) * a * t ^ 3 + (1 / 2 : ℝ) * b * t ^ 2 + v₀ * t + s₀ := by
  have hx2 : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      diState2 v₀ (affineL2 a b) s = (1 / 2 : ℝ) * a * s ^ 2 + b * s + v₀ := by
    intro s hs
    have hsub : Set.Ioc (0 : ℝ) s ⊆ Set.Icc (0 : ℝ) 1 :=
      Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl hs.2)
    have hae : (affineL2 a b : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) s)] affineFun a b :=
      ae_restrict_of_ae_restrict_of_subset hsub (affineL2_ae_eq a b)
    rw [diState2_def, intervalIntegral.integral_of_le hs.1, integral_congr_ae hae,
      ← intervalIntegral.integral_of_le hs.1]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) s,
        HasDerivAt (fun y : ℝ ↦ (a / 2) * y ^ 2 + b * y) (affineFun a b x) x := by
      intro x _
      convert ((hasDerivAt_pow 2 x).const_mul (a / 2)).add ((hasDerivAt_id' x).const_mul b) using 1
      simp only [affineFun_apply]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (((continuous_const.mul continuous_id).add continuous_const).intervalIntegrable 0 s)]
    ring
  refine ⟨hx2 t ht, ?_⟩
  rw [diState1_def]
  have hcongr : ∫ τ in (0 : ℝ)..t, diState2 v₀ (affineL2 a b) τ =
      ∫ τ in (0 : ℝ)..t, ((1 / 2 : ℝ) * a * τ ^ 2 + b * τ + v₀) := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ hx2 τ ?_
    rw [Set.uIcc_of_le ht.1] at hτ
    exact ⟨hτ.1, hτ.2.trans ht.2⟩
  rw [hcongr]
  have hderiv1 : ∀ x ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun y : ℝ ↦ (1 / 6 : ℝ) * a * y ^ 3 + (1 / 2 : ℝ) * b * y ^ 2 + v₀ * y)
        ((1 / 2 : ℝ) * a * x ^ 2 + b * x + v₀) x := by
    intro x _
    convert (((hasDerivAt_pow 3 x).const_mul ((1 / 6 : ℝ) * a)).add
      ((hasDerivAt_pow 2 x).const_mul ((1 / 2 : ℝ) * b))).add
      ((hasDerivAt_id' x).const_mul v₀) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv1
    ((((continuous_const.mul (continuous_pow 2)).add
      (continuous_const.mul continuous_id)).add continuous_const).intervalIntegrable 0 t)]
  ring

/-- **Corollary 3.2(i)**: when the PDP iterate `u_c =
diMinimizer (r1 s₀ s_f v₀) (r2 v₀ v_f) c` (`c > 0`) satisfies `h(u_c) = (0, 0)`, `u_c` and its
induced state trajectories on `[0, 1]` match the analytical formulas `\eqref{solnCarUnconstr}`--
`\eqref{cPenaltyCarUnconstr}`. -/
theorem diMinimizer_and_states_of_feasible {s₀ s_f v₀ v_f c : ℝ} (hc : 0 < c)
    (hfeas : diH (r1 s₀ s_f v₀) (r2 v₀ v_f) (diMinimizer (r1 s₀ s_f v₀) (r2 v₀ v_f) c) = (0, 0)) :
    diMinimizer (r1 s₀ s_f v₀) (r2 v₀ v_f) c =
      affineL2 (optC1 s₀ s_f v₀ v_f) (optC2 s₀ s_f v₀ v_f) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      diState1 s₀ v₀ (diMinimizer (r1 s₀ s_f v₀) (r2 v₀ v_f) c) t = optState1 s₀ s_f v₀ v_f t ∧
      diState2 v₀ (diMinimizer (r1 s₀ s_f v₀) (r2 v₀ v_f) c) t = optState2 s₀ s_f v₀ v_f t := by
  set r₁ := r1 s₀ s_f v₀
  set r₂ := r2 v₀ v_f
  have hs : (signFun (diH1 r₁ (diMinimizer r₁ r₂ c)), signFun (diH2 r₂ (diMinimizer r₁ r₂ c))) =
      caseSign 8 := by
    rw [diH_def, Prod.mk.injEq] at hfeas
    simp [caseSign_eight, hfeas.1, hfeas.2]
  have hctrl : diMinimizer r₁ r₂ c = affineL2 (optC1 s₀ s_f v₀ v_f) (optC2 s₀ s_f v₀ v_f) := by
    rw [(caseSign_eq_imp_control_vset_dual hc hs).1, caseControl_eight, optControlL2_def,
      optC1_eq, optC2_eq]
  refine ⟨hctrl, fun t ht ↦ ?_⟩
  rw [hctrl]
  obtain ⟨hx2, hx1⟩ := diState_affineL2_of_mem_Icc s₀ v₀ (optC1 s₀ s_f v₀ v_f)
    (optC2 s₀ s_f v₀ v_f) ht
  rw [optState1_def, optState2_def]
  exact ⟨hx1, hx2⟩

/-- `cBar r₁ r₂` is an exact penalty parameter (`≥ 0`) for Problem (P) for all `(r₁, r₂)`. -/
theorem isExactPenaltyParam_cBar (r₁ r₂ : ℝ) :
    Optimization.IsExactPenaltyParam diPhi (diH r₁ r₂) diPenaltySigma (cBar r₁ r₂) := by
  refine ⟨cBar_nonneg r₁ r₂, fun c hc u hu ↦ ?_⟩
  have hc0 : 0 ≤ c := (cBar_nonneg r₁ r₂).trans hc
  rw [Optimization.mem_penaltyMinSet_iff] at hu
  have hu_eq : u = diMinimizer r₁ r₂ c :=
    eq_diMinimizer_of_isMinOn hc0 (by simpa only [diLagrangian_def] using hu)
  rw [← diSolSet_def, mem_diSolSet_iff_eq_optControlL2, hu_eq]
  rcases eq_or_lt_of_le hc0 with rfl | hcpos
  · obtain ⟨rfl, rfl⟩ := (cBar_eq_zero_iff r₁ r₂).mp (le_antisymm hc (cBar_nonneg r₁ r₂))
    simp [optControlL2_def, affineL2_zero_zero]
  · have hv : (r₁, r₂, c) ∈ VSet 8 := by rw [VSet_eight, mem_V9_iff_cBar]; exact ⟨hcpos, hc⟩
    rw [(diMinimizer_eq_of_mem_VSet hv).2.1, caseControl_eight]

/-- **Corollary 3.2(ii)**, unconditional nonnegative
form: `cBar r₁ r₂` is the least exact penalty parameter (`Optimization.IsLeastExactPenaltyParam`)
for every `(r₁, r₂) ∈ ℝ²`. -/
theorem isLeastExactPenaltyParam_cBar (r₁ r₂ : ℝ) :
    Optimization.IsLeastExactPenaltyParam diPhi (diH r₁ r₂) diPenaltySigma (cBar r₁ r₂) := by
  refine ⟨isExactPenaltyParam_cBar r₁ r₂, fun c hc0 hlt ↦ ?_⟩
  rw [Set.disjoint_left]
  intro u hu hsol
  rw [Optimization.mem_penaltyMinSet_iff] at hu
  have hu_eq : u = diMinimizer r₁ r₂ c :=
    eq_diMinimizer_of_isMinOn hc0 (by simpa only [diLagrangian_def] using hu)
  have hfeas : diH r₁ r₂ (diMinimizer r₁ r₂ c) = (0, 0) := hu_eq ▸ hsol.1
  rcases eq_or_lt_of_le hc0 with rfl | hcpos
  · simp only [diMinimizer_zero, diH_def, diH1_def, diH2_def, diLambda1_eq_inner_gammaL2,
      diLambda2_eq_inner_oneL2, inner_zero_left, add_zero, Prod.mk.injEq] at hfeas
    rw [(cBar_eq_zero_iff r₁ r₂).mpr hfeas] at hlt
    exact lt_irrefl 0 hlt
  · have hs : (signFun (diH1 r₁ (diMinimizer r₁ r₂ c)), signFun (diH2 r₂ (diMinimizer r₁ r₂ c))) =
        caseSign 8 := by
      rw [diH_def, Prod.mk.injEq] at hfeas; simp [caseSign_eight, hfeas.1, hfeas.2]
    have hv := (caseSign_eq_imp_control_vset_dual hcpos hs).2.1
    rw [VSet_eight, mem_V9_iff_cBar] at hv
    exact not_le_of_gt hlt hv.2

/-- **Corollary 3.2(ii)**, strictly positive form:
`cBar r₁ r₂` is a strictly positive least exact penalty parameter iff `(r₁, r₂) ≠ (0, 0)`. -/
theorem isPosLeastExactPenaltyParam_cBar_iff (r₁ r₂ : ℝ) :
    Optimization.IsPosLeastExactPenaltyParam diPhi (diH r₁ r₂) diPenaltySigma (cBar r₁ r₂) ↔
      (r₁, r₂) ≠ (0, 0) := by
  constructor
  · intro hpos
    exact (cBar_pos_iff r₁ r₂).mp hpos.1.1
  · intro hne
    exact (Optimization.isPosLeastExactPenaltyParam_iff_isLeastExactPenaltyParam_of_pos
      diPenaltySigma_zero diPenaltySigma_nonneg ((cBar_pos_iff r₁ r₂).mpr hne)).mpr
      (isLeastExactPenaltyParam_cBar r₁ r₂)

/-- Above `cBar r₁ r₂`, the dual function attains the primal optimal value `diMinVal r₁ r₂`. -/
theorem diDualFun_eq_diMinVal_of_cBar_le (r₁ r₂ : ℝ) {c : ℝ} (hc : cBar r₁ r₂ ≤ c) :
    diDualFun r₁ r₂ c = diMinVal r₁ r₂ := by
  have hc0 : 0 ≤ c := (cBar_nonneg r₁ r₂).trans hc
  have hmin := diMinimizer_mem_penaltyMinSet r₁ r₂ hc0
  have hsol : diMinimizer r₁ r₂ c = optControlL2 r₁ r₂ := by
    rw [← mem_diSolSet_iff_eq_optControlL2, diSolSet_def]
    exact (isExactPenaltyParam_cBar r₁ r₂).2 c hc hmin
  rw [diDualFun_def, Optimization.penaltyDualFun_eq_of_isExactPenaltyParam diPenaltySigma_zero
    (isExactPenaltyParam_cBar r₁ r₂) hc hmin, hsol, diPhi_optControlL2]

/-- **Corollary 3.2(ii)** optimal dual value: `q(cBar r₁ r₂) = 6 r₁^2 - 6 r₁ r₂ + 2 r₂^2`. -/
theorem diDualFun_cBar (r₁ r₂ : ℝ) : diDualFun r₁ r₂ (cBar r₁ r₂) = diMinVal r₁ r₂ :=
  diDualFun_eq_diMinVal_of_cBar_le r₁ r₂ le_rfl

/-- Strong duality / dual optimality: every `c ≥ cBar r₁ r₂` maximizes `diDualFun r₁ r₂` on
`Set.Ici 0`. -/
theorem isMaxOn_diDualFun_of_cBar_le (r₁ r₂ : ℝ) {c : ℝ} (hc : cBar r₁ r₂ ≤ c) :
    IsMaxOn (diDualFun r₁ r₂) (Set.Ici 0) c := by
  have hc0 : 0 ≤ c := (cBar_nonneg r₁ r₂).trans hc
  have hmax := Optimization.isMaxOn_penaltyDualFun_of_isExactPenaltyParam diPenaltySigma_zero
    (isExactPenaltyParam_cBar r₁ r₂) hc (diMinimizer_mem_penaltyMinSet r₁ r₂ hc0)
  intro c' hc'
  exact hmax ⟨hc', Optimization.bddBelow_range_penaltyLagrangian_of_isMinOn
    (by simpa only [diLagrangian_def] using diMinimizer_isMinOn r₁ r₂ hc')⟩

/-! ### 6. Lipschitz regularity of `c ↦ diMinimizer` and envelope derivative of `diDualFun` -/

/-- Global Lipschitz estimate for `c ↦ diMinimizer r₁ r₂ c` on `[0, ∞)` derived from `1`-strong
convexity of `diLagrangian`. -/
theorem norm_diMinimizer_sub_le (r₁ r₂ : ℝ) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    ‖diMinimizer r₁ r₂ c₁ - diMinimizer r₁ r₂ c₂‖ ≤ (‖gammaL2‖ + ‖oneL2‖) * |c₁ - c₂| := by
  set u₁ := diMinimizer r₁ r₂ c₁
  set u₂ := diMinimizer r₁ r₂ c₂
  have hg1 := diLagrangian_quadratic_growth r₁ r₂ hc₁ u₂
  have hg2 := diLagrangian_quadratic_growth r₁ r₂ hc₂ u₁
  rw [norm_sub_rev u₂ u₁, diLagrangian_apply, diLagrangian_apply] at hg1
  rw [diLagrangian_apply, diLagrangian_apply] at hg2
  have hsum : ‖u₁ - u₂‖ ^ 2 ≤
      (c₂ - c₁) * ((|diH1 r₁ u₁| - |diH1 r₁ u₂|) + (|diH2 r₂ u₁| - |diH2 r₂ u₂|)) := by linarith
  have hdiff1 : |(|diH1 r₁ u₁| - |diH1 r₁ u₂|)| ≤ ‖u₁ - u₂‖ * ‖gammaL2‖ := by
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [diH1_def, diH1_def, diLambda1_eq_inner_gammaL2, diLambda1_eq_inner_gammaL2,
      show r₁ + ⟪u₁, gammaL2⟫_ℝ - (r₁ + ⟪u₂, gammaL2⟫_ℝ) = ⟪u₁ - u₂, gammaL2⟫_ℝ by
        rw [inner_sub_left]; ring]
    exact abs_real_inner_le_norm (u₁ - u₂) gammaL2
  have hdiff2 : |(|diH2 r₂ u₁| - |diH2 r₂ u₂|)| ≤ ‖u₁ - u₂‖ * ‖oneL2‖ := by
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [diH2_def, diH2_def, diLambda2_eq_inner_oneL2, diLambda2_eq_inner_oneL2,
      show r₂ + ⟪u₁, oneL2⟫_ℝ - (r₂ + ⟪u₂, oneL2⟫_ℝ) = ⟪u₁ - u₂, oneL2⟫_ℝ by
        rw [inner_sub_left]; ring]
    exact abs_real_inner_le_norm (u₁ - u₂) oneL2
  have hsq : ‖u₁ - u₂‖ * ‖u₁ - u₂‖ ≤ ((‖gammaL2‖ + ‖oneL2‖) * |c₁ - c₂|) * ‖u₁ - u₂‖ := by
    calc ‖u₁ - u₂‖ * ‖u₁ - u₂‖ = ‖u₁ - u₂‖ ^ 2 := (sq _).symm
      _ ≤ |((c₂ - c₁) * ((|diH1 r₁ u₁| - |diH1 r₁ u₂|) + (|diH2 r₂ u₁| - |diH2 r₂ u₂|)))| :=
          hsum.trans (le_abs_self _)
      _ = |c₁ - c₂| * |(|diH1 r₁ u₁| - |diH1 r₁ u₂|) + (|diH2 r₂ u₁| - |diH2 r₂ u₂|)| := by
          rw [abs_mul, abs_sub_comm]
      _ ≤ |c₁ - c₂| * (|(|diH1 r₁ u₁| - |diH1 r₁ u₂|)| + |(|diH2 r₂ u₁| - |diH2 r₂ u₂|)|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
      _ ≤ |c₁ - c₂| * (‖u₁ - u₂‖ * ‖gammaL2‖ + ‖u₁ - u₂‖ * ‖oneL2‖) :=
          mul_le_mul_of_nonneg_left (add_le_add hdiff1 hdiff2) (abs_nonneg _)
      _ = ((‖gammaL2‖ + ‖oneL2‖) * |c₁ - c₂|) * ‖u₁ - u₂‖ := by ring
  rcases eq_or_lt_of_le (norm_nonneg (u₁ - u₂)) with h0 | hpos
  · rw [← h0]; positivity
  · exact le_of_mul_le_mul_right hsq hpos

/-- `c ↦ diMinimizer r₁ r₂ c` is continuous on `Set.Ici 0`. -/
theorem continuousOn_diMinimizer (r₁ r₂ : ℝ) :
    ContinuousOn (diMinimizer r₁ r₂) (Set.Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro c₁ hc₁ ε hε
  let L : ℝ := ‖gammaL2‖ + ‖oneL2‖ + 1
  have hL : 0 < L := by positivity
  refine ⟨ε / L, div_pos hε hL, fun c₂ hc₂ hdist ↦ ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  rw [Real.dist_eq, abs_sub_comm] at hdist
  have hle := norm_diMinimizer_sub_le r₁ r₂ hc₁ hc₂
  have hmul : (‖gammaL2‖ + ‖oneL2‖) * |c₁ - c₂| < L * (ε / L) := by
    have h1 : (‖gammaL2‖ + ‖oneL2‖) * |c₁ - c₂| ≤ L * |c₁ - c₂| :=
      mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (abs_nonneg _)
    exact h1.trans_lt (mul_lt_mul_of_pos_left hdist hL)
  rw [mul_div_cancel₀ ε hL.ne'] at hmul
  exact hle.trans_lt hmul

/-- `c ↦ diH r₁ r₂ (diMinimizer r₁ r₂ c)` is continuous on `Set.Ici 0`. -/
theorem continuousOn_diH_diMinimizer (r₁ r₂ : ℝ) :
    ContinuousOn (fun c ↦ diH r₁ r₂ (diMinimizer r₁ r₂ c)) (Set.Ici 0) := by
  have hcontH : Continuous (diH r₁ r₂) := by
    have heq : diH r₁ r₂ = fun u : L2Unit ↦ (r₁ + ⟪u, gammaL2⟫_ℝ, r₂ + ⟪u, oneL2⟫_ℝ) := by
      ext u <;> simp [diH_def, diH1_def, diH2_def, diLambda1_eq_inner_gammaL2,
        diLambda2_eq_inner_oneL2]
    rw [heq]; fun_prop
  exact hcontH.comp_continuousOn (continuousOn_diMinimizer r₁ r₂)

/-- `c ↦ diPenaltySigma (diH r₁ r₂ (diMinimizer r₁ r₂ c))` is continuous on `Set.Ici 0`. -/
theorem continuousOn_sigma_diMinimizer (r₁ r₂ : ℝ) :
    ContinuousOn (fun c ↦ diPenaltySigma (diH r₁ r₂ (diMinimizer r₁ r₂ c))) (Set.Ici 0) := by
  have hcontS : Continuous diPenaltySigma := by
    have heq : diPenaltySigma = fun y : ℝ × ℝ ↦ |y.1| + |y.2| := rfl
    rw [heq]; fun_prop
  exact hcontS.comp_continuousOn (continuousOn_diH_diMinimizer r₁ r₂)

/-- `diDualFun r₁ r₂` is concave on `Set.Ici 0`. -/
theorem concaveOn_diDualFun (r₁ r₂ : ℝ) : ConcaveOn ℝ (Set.Ici 0) (diDualFun r₁ r₂) := by
  rw [show diDualFun r₁ r₂ = Optimization.penaltyDualFun diPhi (diH r₁ r₂) diPenaltySigma from rfl]
  exact Optimization.concaveOn_penaltyDualFun diPhi (diH r₁ r₂) diPenaltySigma (convex_Ici 0)
    fun c hc ↦ Optimization.bddBelow_range_penaltyLagrangian_of_isMinOn
      (by simpa only [diLagrangian_def] using diMinimizer_isMinOn r₁ r₂ hc)

/-- Danskin / envelope derivative of `diDualFun r₁ r₂` on `(0, ∞)`:
`q'(c) = |h₁(u_c)| + |h₂(u_c)|` (Remark 3.5, `PDP_DI.tex:1282`). -/
theorem hasDerivAt_diDualFun (r₁ r₂ : ℝ) {c : ℝ} (hc : 0 < c) :
    HasDerivAt (diDualFun r₁ r₂) (diPenaltySigma (diH r₁ r₂ (diMinimizer r₁ r₂ c))) c := by
  rw [show diDualFun r₁ r₂ = Optimization.penaltyDualFun diPhi (diH r₁ r₂) diPenaltySigma from rfl]
  refine Optimization.hasDerivAt_penaltyDualFun_of_isMinOn (u_c := diMinimizer r₁ r₂) ?_ ?_
  · filter_upwards [Ioi_mem_nhds hc] with c' hc'
    simpa only [diLagrangian_def] using diMinimizer_isMinOn r₁ r₂ hc'.le
  · exact (continuousOn_sigma_diMinimizer r₁ r₂).continuousAt (Ici_mem_nhds hc)

end Papers.arxiv_2606_06756
