module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zeng, Houde Liu, Kurunathan
   Ratnavelu, "A Counterexample to the Tang Zhang Schatten Norm Conjecture and Sharp Positive
   Results", arXiv:2608.15558, https://arxiv.org/abs/2608.15558. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15558.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Scalar Optimization for the m = 2, p = 4 Bound in arXiv:2608.15558

This module formalizes the scalar optimization underlying the general two-matrix `p = 4`
Schatten norm bound (`thm:p4`) of `arXiv:2608.15558`. Specifically, it analyzes the rational
objective `p4Phi z s`, establishes its upper bound on the two regimes `1 / 2 ≤ s` and
`0 ≤ s ≤ 1 / 2`, locates the unique interior maximizer `p4OptInner ∈ (0, 1 / 2)` of the
reduced rational function `p4Rational s = p4Phi 2 s`, and relates `(p4OptInner, p4Rational
p4OptInner)` to `tangZhangRoot 4 2`, `tangZhangInner 4 2`, and `tangZhangConst 4 2 ^ 4`.

## Main declarations

- **Scalar rational objectives**: `Papers.arxiv_2608_15558.p4Phi` (`_def`, `_apply`,
  `p4Phi_denom_pos`, `p4Phi_nonneg`, `p4Phi_two_eq_p4Rational`),
  `Papers.arxiv_2608_15558.p4Rational` (`_def`, `_apply`, `p4Rational_denom_pos`,
  `p4Rational_nonneg`, `p4Rational_eq_four_mul_div`).
- **Branch bounds and monotonicity**: `Papers.arxiv_2608_15558.p4Phi_le_two_of_half_le`,
  `Papers.arxiv_2608_15558.hasDerivAt_p4Phi_fst`,
  `Papers.arxiv_2608_15558.p4Phi_antitoneOn_Ici_two`,
  `Papers.arxiv_2608_15558.p4Phi_le_p4Rational_of_le_half`.
- **Unique maximizer `p4OptInner` and global scalar bound**:
  `Papers.arxiv_2608_15558.existsUnique_p4OptInner`,
  `Papers.arxiv_2608_15558.p4OptInner` (`_def`, `_apply`, `p4OptInner_pos`,
  `p4OptInner_lt_half`, `p4OptInner_eq_zero`, `eq_p4OptInner_of_eq_zero`),
  `Papers.arxiv_2608_15558.hasDerivAt_p4Rational`,
  `Papers.arxiv_2608_15558.p4Rational_strictMonoOn_Icc_zero_p4OptInner`,
  `Papers.arxiv_2608_15558.p4Rational_strictAntiOn_Icc_p4OptInner_half`,
  `Papers.arxiv_2608_15558.p4Rational_le_p4Rational_p4OptInner`,
  `Papers.arxiv_2608_15558.p4Rational_lt_p4Rational_p4OptInner`,
  `Papers.arxiv_2608_15558.two_lt_p4Rational_one_sixth`,
  `Papers.arxiv_2608_15558.two_lt_p4Rational_p4OptInner`,
  `Papers.arxiv_2608_15558.p4Phi_le_p4Rational_p4OptInner`.
- **Tang–Zhang root and constant identities**:
  `Papers.arxiv_2608_15558.one_add_div_one_sub_p4OptInner_eq_tangZhangRoot`,
  `Papers.arxiv_2608_15558.p4OptInner_eq_tangZhangInner`,
  `Papers.arxiv_2608_15558.p4Rational_p4OptInner_eq`,
  `Papers.arxiv_2608_15558.tangZhangConst_four_two_pow_four`,
  `Papers.arxiv_2608_15558.p4Rational_p4OptInner_eq_tangZhangConst_pow_four`,
  `Papers.arxiv_2608_15558.p4Phi_le_tangZhangConst_pow_four`.

## Source correspondence

Corresponds to Section 4 (`\label{sec:p4}`, equations `\label{eq:Phi}`, and
`\label{eq:f-constant}`) of `paper.tex`
(`arXiv:2608.15558`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_15558

open Set

/-! ### Rational Objectives `p4Phi` and `p4Rational` -/

section Objectives

/-- Two-variable scalar rational objective
`Φ(z, s) = (z + 2 s) ^ 2 / (z ^ 2 - 2 + 12 s ^ 2 + 2 s ^ 4)` in Section 4. -/
def p4Phi (z s : ℝ) : ℝ :=
  (z + 2 * s) ^ 2 / (z ^ 2 - 2 + 12 * s ^ 2 + 2 * s ^ 4)

/-- Definitional expansion of `p4Phi`. -/
theorem p4Phi_def :
    p4Phi = fun z s : ℝ ↦ (z + 2 * s) ^ 2 / (z ^ 2 - 2 + 12 * s ^ 2 + 2 * s ^ 4) := by
  delta p4Phi; rfl

/-- Evaluation formula for `p4Phi`. -/
@[simp, grind =]
theorem p4Phi_apply (z s : ℝ) :
    p4Phi z s = (z + 2 * s) ^ 2 / (z ^ 2 - 2 + 12 * s ^ 2 + 2 * s ^ 4) :=
  congrFun₂ p4Phi_def z s

/-- Reduced single-variable scalar rational objective
`f(s) = 2 (1 + s) ^ 2 / (1 + 6 s ^ 2 + s ^ 4)` in Section 4. -/
def p4Rational (s : ℝ) : ℝ :=
  2 * (1 + s) ^ 2 / (1 + 6 * s ^ 2 + s ^ 4)

/-- Definitional expansion of `p4Rational`. -/
theorem p4Rational_def :
    p4Rational = fun s : ℝ ↦ 2 * (1 + s) ^ 2 / (1 + 6 * s ^ 2 + s ^ 4) := by
  delta p4Rational; rfl

/-- Evaluation formula for `p4Rational`. -/
@[simp, grind =]
theorem p4Rational_apply (s : ℝ) :
    p4Rational s = 2 * (1 + s) ^ 2 / (1 + 6 * s ^ 2 + s ^ 4) :=
  congrFun p4Rational_def s

/-- Positivity of the denominator `z ^ 2 - 2 + 12 * s ^ 2 + 2 * s ^ 4` for `2 ≤ z`. -/
theorem p4Phi_denom_pos {z : ℝ} (hz : 2 ≤ z) (s : ℝ) :
    0 < z ^ 2 - 2 + 12 * s ^ 2 + 2 * s ^ 4 := by
  have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
  have hs4 : 0 ≤ s ^ 4 := by positivity
  nlinarith

/-- Positivity of the denominator `1 + 6 * s ^ 2 + s ^ 4` for every real `s`. -/
theorem p4Rational_denom_pos (s : ℝ) : 0 < 1 + 6 * s ^ 2 + s ^ 4 := by
  positivity

/-- Nonnegativity of `p4Phi z s` for `2 ≤ z`. -/
theorem p4Phi_nonneg {z : ℝ} (hz : 2 ≤ z) (s : ℝ) : 0 ≤ p4Phi z s := by
  rw [p4Phi_apply]
  exact div_nonneg (sq_nonneg _) (p4Phi_denom_pos hz s).le

/-- Nonnegativity of `p4Rational s` for every real `s`. -/
theorem p4Rational_nonneg (s : ℝ) : 0 ≤ p4Rational s := by
  rw [p4Rational_apply]
  positivity

/-- Boundary specialization `p4Phi 2 s = p4Rational s`. -/
theorem p4Phi_two_eq_p4Rational (s : ℝ) : p4Phi 2 s = p4Rational s := by
  rw [p4Phi_apply, p4Rational_apply]
  have hnum : (2 + 2 * s) ^ 2 = 2 * (2 * (1 + s) ^ 2) := by ring
  have hden : (2 : ℝ) ^ 2 - 2 + 12 * s ^ 2 + 2 * s ^ 4 = 2 * (1 + 6 * s ^ 2 + s ^ 4) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ two_ne_zero]

/-- Alternative form `p4Rational s = 4 * (1 + s) ^ 2 / ((1 + s) ^ 4 + (1 - s) ^ 4)`. -/
theorem p4Rational_eq_four_mul_div (s : ℝ) :
    p4Rational s = 4 * (1 + s) ^ 2 / ((1 + s) ^ 4 + (1 - s) ^ 4) := by
  rw [p4Rational_apply]
  have hnum : 4 * (1 + s) ^ 2 = 2 * (2 * (1 + s) ^ 2) := by ring
  have hden : (1 + s) ^ 4 + (1 - s) ^ 4 = 2 * (1 + 6 * s ^ 2 + s ^ 4) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ two_ne_zero]

end Objectives

/-! ### Branch `1 / 2 ≤ s` and Monotonicity on `0 ≤ s ≤ 1 / 2` -/

section BranchBounds

private lemma p4Phi_two_sub_identity (z s : ℝ) :
    2 * (z ^ 2 - 2 + 12 * s ^ 2 + 2 * s ^ 4) - (z + 2 * s) ^ 2 =
      (z - 2 * s) ^ 2 + 16 * s ^ 2 + 4 * s ^ 4 - 4 := by
  ring

/-- Upper bound `p4Phi z s ≤ 2` on the branch `2 ≤ z` and `1 / 2 ≤ s`. -/
theorem p4Phi_le_two_of_half_le {z s : ℝ} (hz : 2 ≤ z) (hs : 1 / 2 ≤ s) :
    p4Phi z s ≤ 2 := by
  rw [p4Phi_apply, div_le_iff₀ (p4Phi_denom_pos hz s)]
  have hs_sq : 1 / 4 ≤ s ^ 2 := by nlinarith
  have hs4 : 0 ≤ s ^ 4 := by positivity
  have hsq : 0 ≤ (z - 2 * s) ^ 2 := sq_nonneg (z - 2 * s)
  linarith [p4Phi_two_sub_identity z s]

/-- Derivative of `z ↦ p4Phi z s` whenever the denominator does not vanish. -/
theorem hasDerivAt_p4Phi_fst {z s : ℝ}
    (hden : z ^ 2 - 2 + 12 * s ^ 2 + 2 * s ^ 4 ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ p4Phi t s)
      (4 * (z + 2 * s) * (s ^ 4 + 6 * s ^ 2 - z * s - 1) /
        (z ^ 2 - 2 + 12 * s ^ 2 + 2 * s ^ 4) ^ 2) z := by
  have heq : (fun t : ℝ ↦ p4Phi t s) =
      fun t ↦ (t + 2 * s) ^ 2 / (t ^ 2 - 2 + 12 * s ^ 2 + 2 * s ^ 4) :=
    funext fun t ↦ p4Phi_apply t s
  rw [heq]
  have hd_num : HasDerivAt (fun t : ℝ ↦ (t + 2 * s) ^ 2)
      ((2 : ℕ) * (z + 2 * s) ^ (2 - 1) * (1 + 0)) z :=
    ((hasDerivAt_id z).add (hasDerivAt_const z (2 * s))).pow 2
  have hd_den :=
    ((((hasDerivAt_id z).pow 2).sub (hasDerivAt_const z 2)).add
      (hasDerivAt_const z (12 * s ^ 2))).add (hasDerivAt_const z (2 * s ^ 4))
  refine (hd_num.div hd_den hden).congr_deriv ?_
  simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id_eq]
  field_simp
  ring

private lemma p4Phi_deriv_poly_nonpos {z s : ℝ} (hz : 2 ≤ z) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    s ^ 4 + 6 * s ^ 2 - z * s - 1 ≤ 0 := by
  have h1 : 2 * s ≤ z * s := mul_le_mul_of_nonneg_right hz hs0
  have h2 : s ^ 4 + 6 * s ^ 2 - 2 * s - 1 = (2 * s - 1) + s * (s ^ 3 + 6 * s - 4) := by ring
  have h3 : s ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ hs0 hs1 3
  have h4 : s ^ 3 + 6 * s - 4 ≤ 0 := by linarith
  have h5 : s * (s ^ 3 + 6 * s - 4) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs0 h4
  linarith

/-- For fixed `s ∈ [0, 1 / 2]`, the map `z ↦ p4Phi z s` is antitone on `[2, ∞)`. -/
theorem p4Phi_antitoneOn_Ici_two {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    AntitoneOn (fun z : ℝ ↦ p4Phi z s) (Ici 2) := by
  let f' : ℝ → ℝ := fun z ↦
    4 * (z + 2 * s) * (s ^ 4 + 6 * s ^ 2 - z * s - 1) /
      (z ^ 2 - 2 + 12 * s ^ 2 + 2 * s ^ 4) ^ 2
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := f') (convex_Ici 2) ?_ ?_ ?_
  · intro z hz
    have heq : (fun t : ℝ ↦ p4Phi t s) =
        fun t ↦ (t + 2 * s) ^ 2 / (t ^ 2 - 2 + 12 * s ^ 2 + 2 * s ^ 4) :=
      funext fun t ↦ p4Phi_apply t s
    rw [heq]
    have hden : z ^ 2 - 2 + 12 * s ^ 2 + 2 * s ^ 4 ≠ 0 := (p4Phi_denom_pos hz s).ne'
    exact (ContinuousAt.div
      ((continuousAt_id.add continuousAt_const).pow 2)
      ((((continuousAt_id.pow 2).sub continuousAt_const).add continuousAt_const).add
        continuousAt_const) hden).continuousWithinAt
  · intro z hz
    rw [interior_Ici] at hz
    exact (hasDerivAt_p4Phi_fst (p4Phi_denom_pos hz.le s).ne').hasDerivWithinAt
  · intro z hz
    rw [interior_Ici] at hz
    have hpoly : s ^ 4 + 6 * s ^ 2 - z * s - 1 ≤ 0 :=
      p4Phi_deriv_poly_nonpos hz.le hs0 hs1
    have hzs : 0 ≤ 4 * (z + 2 * s) := by linarith [mem_Ioi.mp hz]
    have hnum : 4 * (z + 2 * s) * (s ^ 4 + 6 * s ^ 2 - z * s - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hzs hpoly
    exact div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg _)

/-- On `2 ≤ z` and `0 ≤ s ≤ 1 / 2`, `p4Phi z s ≤ p4Rational s`. -/
theorem p4Phi_le_p4Rational_of_le_half {z s : ℝ} (hz : 2 ≤ z) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1 / 2) : p4Phi z s ≤ p4Rational s := by
  rw [← p4Phi_two_eq_p4Rational s]
  exact (p4Phi_antitoneOn_Ici_two hs0 hs1) (mem_Ici.mpr le_rfl) (mem_Ici.mpr hz) hz

end BranchBounds

/-! ### Unique Maximizer `p4OptInner` and Optimization of `p4Rational` -/

section UniqueMaximizer

private lemma strictMonoOn_p4OptPoly :
    StrictMonoOn (fun s : ℝ ↦ s ^ 4 + 2 * s ^ 3 + 6 * s - 1) (Ici 0) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := mem_Ici.mp hx
  have h4 : x ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ hx0 hxy.le 4
  have h3 : x ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ hx0 hxy.le 3
  linarith

/-- The quartic equation `s ^ 4 + 2 * s ^ 3 + 6 * s - 1 = 0` has a unique solution in the open
interval `(0, 1 / 2)`. -/
theorem existsUnique_p4OptInner :
    ∃! s : ℝ, s ∈ Ioo (0 : ℝ) (1 / 2) ∧ s ^ 4 + 2 * s ^ 3 + 6 * s - 1 = 0 := by
  let q : ℝ → ℝ := fun s ↦ s ^ 4 + 2 * s ^ 3 + 6 * s - 1
  have hq0 : q 0 < 0 := by simp only [q]; norm_num
  have hq1 : 0 < q (1 / 2) := by simp only [q]; norm_num
  have hcont : ContinuousOn q (Icc 0 (1 / 2)) := by
    intro s _
    exact ((((continuousAt_id.pow 4).add (continuousAt_const.mul (continuousAt_id.pow 3))).add
      (continuousAt_const.mul continuousAt_id)).sub continuousAt_const).continuousWithinAt
  obtain ⟨s, hsIcc, hqs⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) hcont
    ⟨hq0.le, hq1.le⟩
  have hs0 : 0 < s := lt_of_le_of_ne hsIcc.1 fun h ↦ by
    rw [← h] at hqs; exact hq0.ne hqs
  have hs1 : s < 1 / 2 := lt_of_le_of_ne hsIcc.2 fun h ↦ by
    rw [h] at hqs; exact hq1.ne' hqs
  refine ⟨s, ⟨⟨hs0, hs1⟩, hqs⟩, ?_⟩
  rintro y ⟨hyIoo, hqy⟩
  exact strictMonoOn_p4OptPoly.injOn hyIoo.1.le hs0.le (hqy.trans hqs.symm)

/-- The unique interior maximizer `s₀ ∈ (0, 1 / 2)` solving `s₀ ^ 4 + 2 s₀ ^ 3 + 6 s₀ - 1 = 0`. -/
def p4OptInner : ℝ := (existsUnique_p4OptInner).choose

/-- Definitional expansion of `p4OptInner`. -/
theorem p4OptInner_def : p4OptInner = (existsUnique_p4OptInner).choose := by
  delta p4OptInner; rfl

/-- Evaluation formula for `p4OptInner`. -/
@[simp, grind =]
theorem p4OptInner_apply : p4OptInner = (existsUnique_p4OptInner).choose :=
  p4OptInner_def

/-- Strict positivity `0 < p4OptInner`. -/
theorem p4OptInner_pos : 0 < p4OptInner := by
  rw [p4OptInner_def]
  exact (existsUnique_p4OptInner).choose_spec.1.1.1

/-- Strict upper bound `p4OptInner < 1 / 2`. -/
theorem p4OptInner_lt_half : p4OptInner < 1 / 2 := by
  rw [p4OptInner_def]
  exact (existsUnique_p4OptInner).choose_spec.1.1.2

/-- Defining quartic equation `p4OptInner ^ 4 + 2 * p4OptInner ^ 3 + 6 * p4OptInner - 1 = 0`. -/
theorem p4OptInner_eq_zero :
    p4OptInner ^ 4 + 2 * p4OptInner ^ 3 + 6 * p4OptInner - 1 = 0 := by
  rw [p4OptInner_def]
  exact (existsUnique_p4OptInner).choose_spec.1.2

/-- Uniqueness characterization of `p4OptInner` on `(0, 1 / 2)`. -/
theorem eq_p4OptInner_of_eq_zero {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2)
    (h : s ^ 4 + 2 * s ^ 3 + 6 * s - 1 = 0) : s = p4OptInner := by
  rw [p4OptInner_def]
  exact (existsUnique_p4OptInner).choose_spec.2 s ⟨⟨hs0, hs1⟩, h⟩

/-- Derivative of `p4Rational` at every real `s`. -/
theorem hasDerivAt_p4Rational (s : ℝ) :
    HasDerivAt p4Rational
      (4 * (1 + s) * (1 - 6 * s - 2 * s ^ 3 - s ^ 4) / (1 + 6 * s ^ 2 + s ^ 4) ^ 2) s := by
  rw [p4Rational_def]
  have hd_num : HasDerivAt (fun t : ℝ ↦ 2 * (1 + t) ^ 2)
      (2 * ((2 : ℕ) * (1 + s) ^ (2 - 1) * (0 + 1))) s :=
    (((hasDerivAt_const s 1).add (hasDerivAt_id s)).pow 2).const_mul 2
  have hd_den :=
    ((hasDerivAt_const s 1).add (((hasDerivAt_id s).pow 2).const_mul 6)).add
      ((hasDerivAt_id s).pow 4)
  refine (hd_num.div hd_den (p4Rational_denom_pos s).ne').congr_deriv ?_
  simp only [Pi.add_apply, Pi.pow_apply, id_eq]
  have hden : 1 + 6 * s ^ 2 + s ^ 4 ≠ 0 := (p4Rational_denom_pos s).ne'
  field_simp
  ring

private lemma continuousOn_p4Rational (S : Set ℝ) : ContinuousOn p4Rational S := by
  rw [p4Rational_def]
  intro s _
  exact (ContinuousAt.div
    (continuousAt_const.mul ((continuousAt_const.add continuousAt_id).pow 2))
    ((continuousAt_const.add (continuousAt_const.mul (continuousAt_id.pow 2))).add
      (continuousAt_id.pow 4))
    (p4Rational_denom_pos s).ne').continuousWithinAt

/-- `p4Rational` is strictly increasing on `[0, p4OptInner]`. -/
theorem p4Rational_strictMonoOn_Icc_zero_p4OptInner :
    StrictMonoOn p4Rational (Icc 0 p4OptInner) := by
  let f' : ℝ → ℝ := fun s ↦
    4 * (1 + s) * (1 - 6 * s - 2 * s ^ 3 - s ^ 4) / (1 + 6 * s ^ 2 + s ^ 4) ^ 2
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := f') (convex_Icc 0 p4OptInner)
    (continuousOn_p4Rational _) ?_ ?_
  · intro s _
    exact (hasDerivAt_p4Rational s).hasDerivWithinAt
  · intro s hs
    rw [interior_Icc] at hs
    have hq : s ^ 4 + 2 * s ^ 3 + 6 * s - 1 <
        p4OptInner ^ 4 + 2 * p4OptInner ^ 3 + 6 * p4OptInner - 1 :=
      strictMonoOn_p4OptPoly hs.1.le p4OptInner_pos.le hs.2
    rw [p4OptInner_eq_zero] at hq
    have hnum : 0 < 4 * (1 + s) * (1 - 6 * s - 2 * s ^ 3 - s ^ 4) := by nlinarith [hs.1]
    exact div_pos hnum (pow_pos (p4Rational_denom_pos s) 2)

/-- `p4Rational` is strictly decreasing on `[p4OptInner, 1 / 2]`. -/
theorem p4Rational_strictAntiOn_Icc_p4OptInner_half :
    StrictAntiOn p4Rational (Icc p4OptInner (1 / 2)) := by
  let f' : ℝ → ℝ := fun s ↦
    4 * (1 + s) * (1 - 6 * s - 2 * s ^ 3 - s ^ 4) / (1 + 6 * s ^ 2 + s ^ 4) ^ 2
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := f') (convex_Icc p4OptInner (1 / 2))
    (continuousOn_p4Rational _) ?_ ?_
  · intro s _
    exact (hasDerivAt_p4Rational s).hasDerivWithinAt
  · intro s hs
    rw [interior_Icc] at hs
    have hq : p4OptInner ^ 4 + 2 * p4OptInner ^ 3 + 6 * p4OptInner - 1 <
        s ^ 4 + 2 * s ^ 3 + 6 * s - 1 :=
      strictMonoOn_p4OptPoly p4OptInner_pos.le (p4OptInner_pos.trans hs.1).le hs.1
    rw [p4OptInner_eq_zero] at hq
    have hs_pos : 0 < 1 + s := by linarith [p4OptInner_pos, hs.1]
    have hnum : 4 * (1 + s) * (1 - 6 * s - 2 * s ^ 3 - s ^ 4) < 0 := by nlinarith
    exact div_neg_of_neg_of_pos hnum (pow_pos (p4Rational_denom_pos s) 2)

/-- Maximum of `p4Rational` on `[0, 1 / 2]` is attained at `p4OptInner`. -/
theorem p4Rational_le_p4Rational_p4OptInner {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    p4Rational s ≤ p4Rational p4OptInner := by
  rcases le_total s p4OptInner with hle | hge
  · exact p4Rational_strictMonoOn_Icc_zero_p4OptInner.monotoneOn
      ⟨hs0, hle⟩ ⟨p4OptInner_pos.le, le_rfl⟩ hle
  · exact p4Rational_strictAntiOn_Icc_p4OptInner_half.antitoneOn
      ⟨le_rfl, p4OptInner_lt_half.le⟩ ⟨hge, hs1⟩ hge

/-- Strict uniqueness of the maximizer `p4OptInner` of `p4Rational` on `[0, 1 / 2]`. -/
theorem p4Rational_lt_p4Rational_p4OptInner {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2)
    (hne : s ≠ p4OptInner) : p4Rational s < p4Rational p4OptInner := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact p4Rational_strictMonoOn_Icc_zero_p4OptInner
      ⟨hs0, hlt.le⟩ ⟨p4OptInner_pos.le, le_rfl⟩ hlt
  · exact p4Rational_strictAntiOn_Icc_p4OptInner_half
      ⟨le_rfl, p4OptInner_lt_half.le⟩ ⟨hgt.le, hs1⟩ hgt

/-- Exact rational comparison `2 < p4Rational (1 / 6) = 3528 / 1513`. -/
theorem two_lt_p4Rational_one_sixth : 2 < p4Rational (1 / 6) := by
  rw [p4Rational_apply]
  norm_num

/-- Strict domination `2 < p4Rational p4OptInner` showing the `s ≤ 1 / 2` branch governs the
global maximum. -/
theorem two_lt_p4Rational_p4OptInner : 2 < p4Rational p4OptInner :=
  lt_of_lt_of_le two_lt_p4Rational_one_sixth
    (p4Rational_le_p4Rational_p4OptInner (by norm_num) (by norm_num))

/-- Global scalar bound `p4Phi z s ≤ p4Rational p4OptInner` for `2 ≤ z` and `0 ≤ s`
(and in particular for `s ∈ [0, 1]`). -/
theorem p4Phi_le_p4Rational_p4OptInner {z s : ℝ} (hz : 2 ≤ z) (hs0 : 0 ≤ s) :
    p4Phi z s ≤ p4Rational p4OptInner := by
  rcases le_total s (1 / 2) with hs_half | hs_half
  · exact (p4Phi_le_p4Rational_of_le_half hz hs0 hs_half).trans
      (p4Rational_le_p4Rational_p4OptInner hs0 hs_half)
  · exact (p4Phi_le_two_of_half_le hz hs_half).trans two_lt_p4Rational_p4OptInner.le

end UniqueMaximizer

/-! ### Relation to `tangZhangRoot 4 2` and `tangZhangConst 4 2` -/

section TangZhangBridge

/-- Algebraic relation `(1 + p4OptInner) / (1 - p4OptInner) = tangZhangRoot 4 2`. -/
theorem one_add_div_one_sub_p4OptInner_eq_tangZhangRoot :
    (1 + p4OptInner) / (1 - p4OptInner) = tangZhangRoot 4 2 := by
  set s := p4OptInner
  have hs0 : 0 < s := p4OptInner_pos
  have hs1 : s < 1 / 2 := p4OptInner_lt_half
  have hsub_pos : 0 < 1 - s := by linarith
  set x := (1 + s) / (1 - s)
  have hx1 : 1 < x := (one_lt_div hsub_pos).mpr (by linarith)
  have hid : (x ^ 4 - 2 * x - 1) * (1 - s) ^ 4 = 2 * (s ^ 4 + 2 * s ^ 3 + 6 * s - 1) := by
    dsimp only [x]
    field_simp
    ring
  have hpoly : x ^ 4 - 2 * x - 1 = 0 := by
    have hmul : (x ^ 4 - 2 * x - 1) * (1 - s) ^ 4 = 0 := by
      rw [hid, p4OptInner_eq_zero, mul_zero]
    exact (mul_eq_zero.mp hmul).resolve_right (pow_pos hsub_pos 4).ne'
  have hrpow : x ^ (4 : ℝ) - 2 * x - ((2 : ℕ) - 1 : ℝ) = 0 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num at hpoly ⊢
    exact hpoly
  exact eq_tangZhangRoot_of_sub_eq_zero (by norm_num) (by norm_num) hx1 hrpow

/-- The interior maximizer `p4OptInner` coincides with `tangZhangInner 4 2`. -/
theorem p4OptInner_eq_tangZhangInner : p4OptInner = tangZhangInner 4 2 := by
  rw [tangZhangInner_def, ← one_add_div_one_sub_p4OptInner_eq_tangZhangRoot]
  have hs1 : p4OptInner < 1 / 2 := p4OptInner_lt_half
  have h1s : 1 - p4OptInner ≠ 0 := by linarith
  field_simp
  ring

/-- Expression of the maximal value `p4Rational p4OptInner` in terms of `tangZhangRoot 4 2`. -/
theorem p4Rational_p4OptInner_eq :
    p4Rational p4OptInner = tangZhangRoot 4 2 ^ 2 * (tangZhangRoot 4 2 + 1) / 2 := by
  set s := p4OptInner
  set x := tangZhangRoot 4 2
  have hx_eq : x = (1 + s) / (1 - s) := one_add_div_one_sub_p4OptInner_eq_tangZhangRoot.symm
  have hs1 : s < 1 / 2 := p4OptInner_lt_half
  have h1s : 1 - s ≠ 0 := by linarith
  have hroot : x ^ 4 - 2 * x - 1 = 0 := by
    have h0 := tangZhangRoot_sub_eq_zero (p := 4) (m := 2) (by norm_num) (by norm_num)
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h0
    norm_num at h0
    exact h0
  have hx4 : x ^ 4 + 1 = 2 * (x + 1) := by linarith
  have hx_gt : 1 < x := one_lt_tangZhangRoot (p := 4) (m := 2) (by norm_num) (by norm_num)
  have hx1_pos : 0 < x + 1 := by linarith
  have hx4_pos : 0 < x ^ 4 + 1 := by positivity
  have hfrac : p4Rational s = x ^ 2 * (x + 1) ^ 2 / (x ^ 4 + 1) := by
    rw [p4Rational_apply, hx_eq]
    have hden_pos : 0 < 1 + 6 * s ^ 2 + s ^ 4 := p4Rational_denom_pos s
    field_simp
    ring
  rw [hfrac, hx4]
  field_simp

/-- Fourth-power identity `tangZhangConst 4 2 ^ 4 = x ^ 2 * (x + 1) / 2` where
`x = tangZhangRoot 4 2`. -/
theorem tangZhangConst_four_two_pow_four :
    tangZhangConst 4 2 ^ 4 = tangZhangRoot 4 2 ^ 2 * (tangZhangRoot 4 2 + 1) / 2 := by
  set x := tangZhangRoot 4 2
  have hx_gt : 1 < x := one_lt_tangZhangRoot (by norm_num) (by norm_num)
  have hx_pos : 0 < x := zero_lt_one.trans hx_gt
  have hx1_pos : 0 < x + 1 := by linarith
  have hx_mul_pos : 0 < x * (x + 1) := mul_pos hx_pos hx1_pos
  have hx4_eq : x ^ (4 : ℝ) = x ^ (4 : ℕ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hden_eq : x ^ (4 : ℝ) + ((2 : ℕ) : ℝ) - 1 = x ^ (4 : ℕ) + 1 := by
    rw [hx4_eq]; ring
  have hden_pos : 0 < x ^ (4 : ℕ) + 1 := by positivity
  have hnum_pow : (√(x * (x + ((2 : ℕ) : ℝ) - 1))) ^ 4 = x ^ 2 * (x + 1) ^ 2 := by
    have h1 : x + ((2 : ℕ) : ℝ) - 1 = x + 1 := by norm_num; ring
    rw [h1, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hx_mul_pos.le]
    ring
  have hden_pow : ((x ^ (4 : ℝ) + ((2 : ℕ) : ℝ) - 1) ^ (1 / (4 : ℝ))) ^ 4 = 2 * (x + 1) := by
    rw [hden_eq, ← Real.rpow_natCast, ← Real.rpow_mul hden_pos.le,
      show (1 / (4 : ℝ)) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    have h0 := tangZhangRoot_rpow_eq (p := 4) (m := 2) (by norm_num) (by norm_num)
    rw [hx4_eq] at h0
    norm_num at h0
    linarith
  rw [tangZhangConst_def, div_pow, hnum_pow, hden_pow]
  field_simp

/-- Identification `p4Rational p4OptInner = tangZhangConst 4 2 ^ 4`. -/
theorem p4Rational_p4OptInner_eq_tangZhangConst_pow_four :
    p4Rational p4OptInner = tangZhangConst 4 2 ^ 4 :=
  p4Rational_p4OptInner_eq.trans tangZhangConst_four_two_pow_four.symm

/-- Global scalar bound `p4Phi z s ≤ tangZhangConst 4 2 ^ 4` for `2 ≤ z` and `0 ≤ s`
(and in particular for `s ∈ [0, 1]`). -/
theorem p4Phi_le_tangZhangConst_pow_four {z s : ℝ} (hz : 2 ≤ z) (hs0 : 0 ≤ s) :
    p4Phi z s ≤ tangZhangConst 4 2 ^ 4 :=
  (p4Phi_le_p4Rational_p4OptInner hz hs0).trans
    p4Rational_p4OptInner_eq_tangZhangConst_pow_four.le

end TangZhangBridge

end Papers.arxiv_2608_15558
