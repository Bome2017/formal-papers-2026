module

/- Source paper attribution (adapted work): Samuel Korsky, "Affine Copies of Three-Point Patterns
in Sets of Integers", arXiv:2609.02308 (v1, 2026), https://arxiv.org/abs/2609.02308.
Copyright © 2026 Samuel Korsky. Licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/, legal code:
https://creativecommons.org/licenses/by/4.0/legalcode); distributed without warranties
(Section 5 of CC BY 4.0). Adapted into an AI-generated Lean 4 formalization; modified from
the original LaTeX source. No endorsement by the original author is implied. -/

public import PaperLib.Combinatorics.Additive.ThreeSetLinear
public import Papers.arxiv_2609_02308.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases

/-!
# Sharper Bound `47 / 122` for `{0, 1, 3}`

Formalization of Section 5 (`\label{sec:013-stronger}`) and Theorem 1.4 (`\label{thm:47-122}`,
`\label{eq:013-window}`) of Samuel Korsky, *Affine Copies of Three-Point Patterns in Sets of
Integers* (`arXiv:2609.02308v1`):

1. **Constants and auxiliary functions**: `constC013`, `constEta013`, `constRho013`,
   `threeClassJ`, `equalSplitF`, `threeSplitDefect`, `splitBeta`, `splitCorrectionV`, and
   `twoTargetK`.
2. **Uneven three-way split and two target sizes**: Lemma 5.1 (`equalSplitF_sub_threeClassJ_ge`)
   and Lemma 5.2 (`threeClassJ_add_sub_V_le_twoTargetK`).
3. **One three-way split inequality**: Lemma 5.3 (`splitCorrectionV_add_sum_sq_mul_K_le`) and the
   equality witness at `p = ![42 / 61, 12 / 61, 7 / 61]`
   (`one_three_way_split_equality_witness`).
4. **Main bound for `{0, 1, 3}`**: Theorem 1.4 (`copyCount_one_three_le`), asymptotic upper bound
   (`copyDensity_one_three_le`), and asymptotic window (`one_third_le_copyDensity_one_three_le`).

## Main declarations

* Constants and functions: `constC013`, `constC013_def`, `constEta013`, `constEta013_def`,
  `constRho013`, `constRho013_def`, `threeClassJ`, `threeClassJ_def`, `equalSplitF`,
  `equalSplitF_def`, `equalSplitF_eq`, `threeSplitDefect`, `threeSplitDefect_def`, `splitBeta`,
  `splitBeta_def`, `splitCorrectionV`, `splitCorrectionV_def`,
  `splitCorrectionV_eq_two_mul_max`, `twoTargetK`, `twoTargetK_def`.
* Section 5 lemmas: `equalSplitF_sub_threeClassJ_ge`, `threeClassJ_add_sub_V_le_twoTargetK`,
  `splitCorrectionV_add_sum_sq_mul_K_le`, `one_three_way_split_equality_witness`.
* Theorem 1.4 and density window: `copyCount_one_three_le`, `copyDensity_one_three_le`,
  `one_third_le_copyDensity_one_three_le`.

## Source correspondence

Anchored to `_0,1,3__Shifts.tex` (lines 244–297 and 1091–1541):
* `\label{eq:c-eta-rho}`: `constC013`, `constEta013`, `constRho013`.
* `\label{eq:def-three-class-J}`: `threeClassJ`.
* `\label{eq:def-F-delta-beta}`, `\label{eq:def-delta}`, `\label{eq:def-beta}`:
  `equalSplitF`, `equalSplitF_eq`, `threeSplitDefect`, `splitBeta`.
* `\label{lem:uneven-three-split}`: `equalSplitF_sub_threeClassJ_ge`.
* `\label{eq:def-V}`, `\label{eq:def-K}`: `splitCorrectionV`, `splitCorrectionV_eq_two_mul_max`,
  `twoTargetK`.
* `\label{lem:two-target-sizes}`: `threeClassJ_add_sub_V_le_twoTargetK`.
* `\label{lem:one-three-way-split}`, `\label{eq:equality-distribution}`:
  `splitCorrectionV_add_sum_sq_mul_K_le`, `one_three_way_split_equality_witness`.
* `\label{thm:47-122}`, `\label{eq:47-122-bound}`, `\label{eq:013-window}`:
  `copyCount_one_three_le`, `copyDensity_one_three_le`, `one_third_le_copyDensity_one_three_le`.
-/

@[expose] public section

namespace Papers.arxiv_2609_02308

/-! ### 1. Constants and auxiliary functions -/

section ConstantsAndFunctions

/-- Leading constant `c = 47 / 122` in the `{0, 1, 3}` bound. -/
noncomputable def constC013 : ℝ := 47 / 122

/-- Definitional unfolding of `constC013`. -/
theorem constC013_def : constC013 = 47 / 122 := rfl

/-- Auxiliary constant `η = 19 / 732 = (c - 1 / 3) / 2`. -/
noncomputable def constEta013 : ℝ := 19 / 732

/-- Definitional unfolding of `constEta013`. -/
theorem constEta013_def : constEta013 = 19 / 732 := rfl

/-- Auxiliary constant `ρ = 75 / 244 = (1 - c) / 2 = 1 / 3 - η`. -/
noncomputable def constRho013 : ℝ := 75 / 244

/-- Definitional unfolding of `constRho013`. -/
theorem constRho013_def : constRho013 = 75 / 244 := rfl

/-- Sum `J(x; w) = ∑_{0 ≤ i < j ≤ 2} Φ(x_i, x_j, w)` of three-set bounds across pairs of classes. -/
noncomputable def threeClassJ (x : Fin 3 → ℝ) (w : ℝ) : ℝ :=
  Real.threeSetPhi (x 0) (x 1) w + Real.threeSetPhi (x 0) (x 2) w +
    Real.threeSetPhi (x 1) (x 2) w

/-- Definitional unfolding of `threeClassJ`. -/
theorem threeClassJ_def (x : Fin 3 → ℝ) (w : ℝ) :
    threeClassJ x w =
      Real.threeSetPhi (x 0) (x 1) w + Real.threeSetPhi (x 0) (x 2) w +
        Real.threeSetPhi (x 1) (x 2) w := rfl

/-- Equal-split profile `F(w) = J((1 / 3, 1 / 3, 1 / 3); w)`. -/
noncomputable def equalSplitF (w : ℝ) : ℝ := threeClassJ (fun _ ↦ 1 / 3) w

/-- Definitional unfolding of `equalSplitF`. -/
theorem equalSplitF_def (w : ℝ) : equalSplitF w = threeClassJ (fun _ ↦ 1 / 3) w := rfl

/-- Piecewise formula for `equalSplitF w` when `0 ≤ w`. -/
theorem equalSplitF_eq {w : ℝ} (hw : 0 ≤ w) :
    equalSplitF w = if w ≤ 2 / 3 then w - 3 / 4 * w ^ 2 else 1 / 3 := by
  rw [equalSplitF_def, threeClassJ_def]
  have hphi : Real.threeSetPhi (1 / 3) (1 / 3) w = 1 / 9 - (max (2 / 3 - w) 0) ^ 2 / 4 := by
    rw [Real.threeSetPhi_eq_posPart (by norm_num) (by norm_num) hw,
      max_eq_right (by linarith : (1 / 3 : ℝ) - 1 / 3 - w ≤ 0),
      show (1 / 3 : ℝ) + 1 / 3 - w = 2 / 3 - w by ring]; ring
  rw [hphi]
  split_ifs with h
  · rw [max_eq_left (sub_nonneg.mpr h)]; ring
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]; ring

/-- Quadratic unevenness defect `δ(q) = (∑ i, q_i^2 - 1 / 3) / 2`. -/
noncomputable def threeSplitDefect (q : Fin 3 → ℝ) : ℝ := (∑ i : Fin 3, q i ^ 2 - 1 / 3) / 2

/-- Definitional unfolding of `threeSplitDefect`. -/
theorem threeSplitDefect_def (q : Fin 3 → ℝ) :
    threeSplitDefect q = (∑ i : Fin 3, q i ^ 2 - 1 / 3) / 2 := rfl

/-- Loss factor `β(w) = 9w - 14w^2` for `w ≤ 3 / 8` and `1` for `w > 3 / 8`. -/
noncomputable def splitBeta (w : ℝ) : ℝ := if w ≤ 3 / 8 then 9 * w - 14 * w ^ 2 else 1

/-- Definitional unfolding of `splitBeta`. -/
theorem splitBeta_def (w : ℝ) :
    splitBeta w = if w ≤ 3 / 8 then 9 * w - 14 * w ^ 2 else 1 := rfl

/-- Nonnegative correction term `V(q) = max (c - ∑ i, q_i^2) 0`. -/
noncomputable def splitCorrectionV (q : Fin 3 → ℝ) : ℝ := max (constC013 - ∑ i : Fin 3, q i ^ 2) 0

/-- Definitional unfolding of `splitCorrectionV`. -/
theorem splitCorrectionV_def (q : Fin 3 → ℝ) :
    splitCorrectionV q = max (constC013 - ∑ i : Fin 3, q i ^ 2) 0 := rfl

/-- Representation of `splitCorrectionV` in terms of `constEta013` and `threeSplitDefect`. -/
theorem splitCorrectionV_eq_two_mul_max (q : Fin 3 → ℝ) :
    splitCorrectionV q = 2 * max (constEta013 - threeSplitDefect q) 0 := by
  rw [splitCorrectionV_def, constC013_def, constEta013_def, threeSplitDefect_def,
    show (47 / 122 : ℝ) - ∑ i : Fin 3, q i ^ 2 =
      2 * (19 / 732 - (∑ i : Fin 3, q i ^ 2 - 1 / 3) / 2) by ring,
    mul_max_of_nonneg _ _ (by norm_num), mul_zero]

/-- Combined two-target upper bound `K(u, v) = F(u) + F(v) - η min(2, β(u) + β(v))`. -/
noncomputable def twoTargetK (u v : ℝ) : ℝ :=
  equalSplitF u + equalSplitF v - constEta013 * min 2 (splitBeta u + splitBeta v)

/-- Definitional unfolding of `twoTargetK`. -/
theorem twoTargetK_def (u v : ℝ) :
    twoTargetK u v =
      equalSplitF u + equalSplitF v - constEta013 * min 2 (splitBeta u + splitBeta v) := rfl

private lemma threeSetPhi_scale {t u v w : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : 0 ≤ w) :
    Real.threeSetPhi (t * u) (t * v) (t * w) = t ^ 2 * Real.threeSetPhi u v w := by
  rw [Real.threeSetPhi_eq_posPart (mul_nonneg ht hu) (mul_nonneg ht hv) (mul_nonneg ht hw),
    Real.threeSetPhi_eq_posPart hu hv hw]
  have hmax : ∀ a b c : ℝ, max (t * a - t * b - t * c) 0 = t * max (a - b - c) 0 := fun a b c ↦ by
    rw [show t * a - t * b - t * c = t * (a - b - c) by ring, mul_max_of_nonneg _ _ ht, mul_zero]
  rw [show max (t * u + t * v - t * w) 0 = t * max (u + v - w) 0 by
      rw [show t * u + t * v - t * w = t * (u + v - w) by ring, mul_max_of_nonneg _ _ ht, mul_zero],
    hmax u v w, hmax v u w]; ring

private lemma threeClassJ_scale {t : ℝ} {x : Fin 3 → ℝ} {w : ℝ} (ht : 0 ≤ t)
    (hx : ∀ i, 0 ≤ x i) (hw : 0 ≤ w) :
    threeClassJ (fun i ↦ t * x i) (t * w) = t ^ 2 * threeClassJ x w := by
  simp only [threeClassJ_def]
  rw [threeSetPhi_scale ht (hx 0) (hx 1) hw, threeSetPhi_scale ht (hx 0) (hx 2) hw,
    threeSetPhi_scale ht (hx 1) (hx 2) hw]; ring

private lemma threeClassJ_le_sum_mul {x : Fin 3 → ℝ} {w : ℝ} (hx : ∀ i, 0 ≤ x i) :
    threeClassJ x w ≤ x 0 * x 1 + x 0 * x 2 + x 1 * x 2 := by
  rw [threeClassJ_def]
  exact add_le_add (add_le_add (Real.threeSetPhi_le_mul_left (hx 0) (hx 1))
    (Real.threeSetPhi_le_mul_left (hx 0) (hx 2))) (Real.threeSetPhi_le_mul_left (hx 1) (hx 2))

private lemma equalSplitF_of_le {w : ℝ} (hw : 0 ≤ w) (hw23 : w ≤ 2 / 3) :
    equalSplitF w = w - 3 / 4 * w ^ 2 := by rw [equalSplitF_eq hw]; split_ifs; rfl

private lemma equalSplitF_of_gt {w : ℝ} (hw23 : 2 / 3 < w) : equalSplitF w = 1 / 3 := by
  rw [equalSplitF_eq (by linarith)]; split_ifs; · linarith
  · rfl

private lemma equalSplitF_le_one_third {w : ℝ} (hw : 0 ≤ w) : equalSplitF w ≤ 1 / 3 := by
  rw [equalSplitF_eq hw]; split_ifs; · linarith [sq_nonneg (w - 2 / 3)]
  · exact le_rfl

private lemma splitBeta_of_le {w : ℝ} (hw : w ≤ 3 / 8) : splitBeta w = 9 * w - 14 * w ^ 2 := by
  rw [splitBeta_def]; split_ifs; rfl

private lemma splitBeta_of_gt {w : ℝ} (hw : 3 / 8 < w) : splitBeta w = 1 := by
  rw [splitBeta_def]; split_ifs; · linarith
  · rfl

private lemma splitBeta_nonneg {w : ℝ} (hw : 0 ≤ w) : 0 ≤ splitBeta w := by
  rw [splitBeta_def]; split_ifs; · nlinarith
  · norm_num

private lemma threeSplitDefect_nonneg {q : Fin 3 → ℝ} (hq : ∑ i : Fin 3, q i = 1) :
    0 ≤ threeSplitDefect q := by
  rw [threeSplitDefect_def]; simp only [Fin.sum_univ_three] at hq ⊢
  have hid : 3 * (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2) - (q 0 + q 1 + q 2) ^ 2 =
      (q 0 - q 1) ^ 2 + (q 0 - q 2) ^ 2 + (q 1 - q 2) ^ 2 := by ring
  rw [hq, one_pow] at hid
  linarith [sq_nonneg (q 0 - q 1), sq_nonneg (q 0 - q 2), sq_nonneg (q 1 - q 2)]

end ConstantsAndFunctions

/-! ### 2. Uneven three-way split and two target sizes (Lemmas 5.1 and 5.2) -/

section UnevenSplitAndTwoTargets

private def swap01 (x : Fin 3 → ℝ) : Fin 3 → ℝ | 0 => x 1 | 1 => x 0 | 2 => x 2
private def swap12 (x : Fin 3 → ℝ) : Fin 3 → ℝ | 0 => x 0 | 1 => x 2 | 2 => x 1

private noncomputable def sumSqK (p : Fin 3 → ℝ) : ℝ :=
  p 0 ^ 2 * twoTargetK (p 1 / p 0) (p 2 / p 0) +
    p 1 ^ 2 * twoTargetK (p 0 / p 1) (p 2 / p 1) +
    p 2 ^ 2 * twoTargetK (p 0 / p 2) (p 1 / p 2)

private lemma twoTargetK_comm (u v : ℝ) : twoTargetK u v = twoTargetK v u := by
  simp only [twoTargetK_def, add_comm (equalSplitF u), add_comm (splitBeta u)]

private lemma swap01_inv (x : Fin 3 → ℝ) (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1) (w : ℝ) :
    (∀ i, 0 ≤ swap01 x i) ∧ ∑ i, swap01 x i = 1 ∧ threeClassJ (swap01 x) w = threeClassJ x w ∧
      threeSplitDefect (swap01 x) = threeSplitDefect x ∧
      splitCorrectionV (swap01 x) = splitCorrectionV x ∧ sumSqK (swap01 x) = sumSqK x := by
  refine ⟨fun i ↦ by fin_cases i <;> exact hx _, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Fin.sum_univ_three, swap01] at hs ⊢; linarith
  · simp only [threeClassJ_def, swap01]; rw [Real.threeSetPhi_comm₁₂ (x 1) (x 0) w]; ring
  · simp only [threeSplitDefect_def, Fin.sum_univ_three, swap01]; ring
  · simp only [splitCorrectionV_def, Fin.sum_univ_three, swap01,
      show x 1 ^ 2 + x 0 ^ 2 + x 2 ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 by ring]
  · simp only [sumSqK, swap01]; rw [twoTargetK_comm (x 1 / x 2) (x 0 / x 2)]; ring

private lemma swap12_inv (x : Fin 3 → ℝ) (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1) (w : ℝ) :
    (∀ i, 0 ≤ swap12 x i) ∧ ∑ i, swap12 x i = 1 ∧ threeClassJ (swap12 x) w = threeClassJ x w ∧
      threeSplitDefect (swap12 x) = threeSplitDefect x ∧
      splitCorrectionV (swap12 x) = splitCorrectionV x ∧ sumSqK (swap12 x) = sumSqK x := by
  refine ⟨fun i ↦ by fin_cases i <;> exact hx _, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Fin.sum_univ_three, swap12] at hs ⊢; linarith
  · simp only [threeClassJ_def, swap12]; rw [Real.threeSetPhi_comm₁₂ (x 2) (x 1) w]; ring
  · simp only [threeSplitDefect_def, Fin.sum_univ_three, swap12]; ring
  · simp only [splitCorrectionV_def, Fin.sum_univ_three, swap12,
      show x 0 ^ 2 + x 2 ^ 2 + x 1 ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 by ring]
  · simp only [sumSqK, swap12]; rw [twoTargetK_comm (x 2 / x 0) (x 1 / x 0)]; ring

private lemma exists_sorted_three (p : Fin 3 → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (w : ℝ) :
    ∃ q : Fin 3 → ℝ, (∀ i, 0 ≤ q i) ∧ q 2 ≤ q 1 ∧ q 1 ≤ q 0 ∧ ∑ i, q i = 1 ∧
      threeClassJ q w = threeClassJ p w ∧ threeSplitDefect q = threeSplitDefect p ∧
      splitCorrectionV q = splitCorrectionV p ∧ sumSqK q = sumSqK p := by
  obtain ⟨q₁, hq₁n, hq₁s, hq₁J, hq₁δ, hq₁V, hq₁K, hq₁_10⟩ :
      ∃ q₁, (∀ i, 0 ≤ q₁ i) ∧ ∑ i, q₁ i = 1 ∧ threeClassJ q₁ w = threeClassJ p w ∧
        threeSplitDefect q₁ = threeSplitDefect p ∧ splitCorrectionV q₁ = splitCorrectionV p ∧
        sumSqK q₁ = sumSqK p ∧ q₁ 1 ≤ q₁ 0 := by
    rcases le_total (p 1) (p 0) with h | h
    · exact ⟨p, hp, hsum, rfl, rfl, rfl, rfl, h⟩
    · obtain ⟨a, b, c, d, e, f⟩ := swap01_inv p hp hsum w; exact ⟨swap01 p, a, b, c, d, e, f, h⟩
  obtain ⟨q₂, hq₂n, hq₂s, hq₂J, hq₂δ, hq₂V, hq₂K, hq₂_21, hq₂_20⟩ :
      ∃ q₂, (∀ i, 0 ≤ q₂ i) ∧ ∑ i, q₂ i = 1 ∧ threeClassJ q₂ w = threeClassJ p w ∧
        threeSplitDefect q₂ = threeSplitDefect p ∧ splitCorrectionV q₂ = splitCorrectionV p ∧
        sumSqK q₂ = sumSqK p ∧ q₂ 2 ≤ q₂ 1 ∧ q₂ 2 ≤ q₂ 0 := by
    rcases le_total (q₁ 2) (q₁ 1) with h | h
    · exact ⟨q₁, hq₁n, hq₁s, hq₁J, hq₁δ, hq₁V, hq₁K, h, h.trans hq₁_10⟩
    · obtain ⟨a, b, c, d, e, f⟩ := swap12_inv q₁ hq₁n hq₁s w
      exact ⟨swap12 q₁, a, b, c.trans hq₁J, d.trans hq₁δ, e.trans hq₁V, f.trans hq₁K, h, hq₁_10⟩
  rcases le_total (q₂ 1) (q₂ 0) with h | h
  · exact ⟨q₂, hq₂n, hq₂_21, h, hq₂s, hq₂J, hq₂δ, hq₂V, hq₂K⟩
  · obtain ⟨a, b, c, d, e, f⟩ := swap01_inv q₂ hq₂n hq₂s w
    exact ⟨swap01 q₂, a, hq₂_20, h, b, c.trans hq₂J, d.trans hq₂δ, e.trans hq₂V, f.trans hq₂K⟩

private lemma max_sub_sq_le_mul_sq {a w s : ℝ} (ha : 0 ≤ a) (has : a ≤ s) (hw : 0 ≤ w)
    (hws : w < s) : (max (a - w) 0) ^ 2 ≤ (a * (1 - w / s)) ^ 2 := by
  have hs : 0 < s := hw.trans_lt hws
  have hle : max (a - w) 0 ≤ a * (1 - w / s) := by
    refine max_le ?_ (mul_nonneg ha (sub_nonneg.mpr ((div_le_one hs).mpr hws.le)))
    have hmul : a * (w / s) ≤ w := by
      rw [← mul_div_assoc, div_le_iff₀ hs, mul_comm w s]; exact mul_le_mul_of_nonneg_right has hw
    linarith [show a * (1 - w / s) = a - a * (w / s) by ring]
  nlinarith [le_max_right (a - w) 0]

private lemma equalSplitF_sub_threeClassJ_ge_of_le_eta {q : Fin 3 → ℝ}
    (hq2 : 0 ≤ q 2) (hq21 : q 2 ≤ q 1) (hq10 : q 1 ≤ q 0) (hqsum : ∑ i : Fin 3, q i = 1)
    (hδ : threeSplitDefect q ≤ constEta013) {w : ℝ} (hw : 0 ≤ w) :
    splitBeta w * threeSplitDefect q ≤ equalSplitF w - threeClassJ q w := by
  have hq1 : 0 ≤ q 1 := hq2.trans hq21; have hq0 : 0 ≤ q 0 := hq1.trans hq10
  have hqsum' : q 0 + q 1 + q 2 = 1 := by simpa only [Fin.sum_univ_three] using hqsum
  have hq0_sub : q 0 = 1 - q 1 - q 2 := by linarith
  have hδ0 : 0 ≤ threeSplitDefect q := threeSplitDefect_nonneg hqsum
  have hδ_eq : threeSplitDefect q =
      ((q 0 - q 1) ^ 2 + (q 0 - q 1) * (q 1 - q 2) + (q 1 - q 2) ^ 2) / 3 := by
    rw [threeSplitDefect_def, Fin.sum_univ_three, hq0_sub]; ring
  have hs_sq : (q 0 - q 2) ^ 2 ≤ 4 * threeSplitDefect q := by
    rw [hδ_eq]; linarith [sq_nonneg ((q 0 - q 1) - (q 1 - q 2))]
  have hs_lt : q 0 - q 2 < 1 / 3 := by
    have hη : constEta013 = 19 / 732 := constEta013_def; nlinarith
  have hq0_lt : q 0 < 5 / 9 := by linarith
  by_cases hw_s : w < q 0 - q 2
  · have hs_pos : 0 < q 0 - q 2 := hw.trans_lt hw_s
    rw [equalSplitF_of_le hw (by linarith), splitBeta_of_le (by linarith), threeClassJ_def,
      Real.threeSetPhi_eq_posPart hq0 hq1 hw, Real.threeSetPhi_eq_posPart hq0 hq2 hw,
      Real.threeSetPhi_eq_posPart hq1 hq2 hw,
      max_eq_left (by linarith : 0 ≤ q 0 + q 1 - w),
      max_eq_left (by linarith : 0 ≤ q 0 + q 2 - w),
      max_eq_left (by linarith : 0 ≤ q 1 + q 2 - w),
      max_eq_right (by linarith : q 1 - q 0 - w ≤ 0),
      max_eq_right (by linarith : q 2 - q 0 - w ≤ 0),
      max_eq_right (by linarith : q 2 - q 1 - w ≤ 0),
      max_eq_left (by linarith : 0 ≤ q 0 - q 2 - w)]
    have hdiff : (w - 3 / 4 * w ^ 2) -
          (q 0 * q 1 - (q 0 + q 1 - w) ^ 2 / 4 + (max (q 0 - q 1 - w) 0) ^ 2 / 4 + 0 ^ 2 / 4 +
            (q 0 * q 2 - (q 0 + q 2 - w) ^ 2 / 4 + (q 0 - q 2 - w) ^ 2 / 4 + 0 ^ 2 / 4) +
            (q 1 * q 2 - (q 1 + q 2 - w) ^ 2 / 4 + (max (q 1 - q 2 - w) 0) ^ 2 / 4 + 0 ^ 2 / 4)) =
          3 / 2 * threeSplitDefect q - ((max (q 0 - q 1 - w) 0) ^ 2 +
            (max (q 1 - q 2 - w) 0) ^ 2 + (q 0 - q 2 - w) ^ 2) / 4 := by
      rw [threeSplitDefect_def, Fin.sum_univ_three, hq0_sub]; ring
    rw [hdiff]
    set z := w / (q 0 - q 2)
    have hz1 : z < 1 := (div_lt_one hs_pos).mpr hw_s
    have hz3 : 3 * w ≤ z := by
      rw [le_div_iff₀ hs_pos]
      simpa [mul_assoc, mul_comm w] using
        mul_le_mul_of_nonneg_left (by linarith : 3 * (q 0 - q 2) ≤ 1) hw
    have hsqA := max_sub_sq_le_mul_sq (sub_nonneg.mpr hq10) (by linarith) hw hw_s
    have hsqB := max_sub_sq_le_mul_sq (sub_nonneg.mpr hq21) (by linarith) hw hw_s
    have hsw : q 0 - q 2 - w = (q 0 - q 2) * (1 - z) := by dsimp only [z]; field_simp [hs_pos.ne']
    have hsq_sum : (q 0 - q 1) ^ 2 + (q 1 - q 2) ^ 2 + (q 0 - q 2) ^ 2 =
        6 * threeSplitDefect q := by rw [hδ_eq]; ring
    have hrem : ((max (q 0 - q 1 - w) 0) ^ 2 + (max (q 1 - q 2 - w) 0) ^ 2 +
        (q 0 - q 2 - w) ^ 2) / 4 ≤ 3 / 2 * threeSplitDefect q * (1 - z) ^ 2 := by
      calc ((max (q 0 - q 1 - w) 0) ^ 2 + (max (q 1 - q 2 - w) 0) ^ 2 +
            (q 0 - q 2 - w) ^ 2) / 4
          ≤ (((q 0 - q 1) * (1 - z)) ^ 2 + ((q 1 - q 2) * (1 - z)) ^ 2 +
              ((q 0 - q 2) * (1 - z)) ^ 2) / 4 := by rw [hsw]; linarith [hsqA, hsqB]
        _ = ((q 0 - q 1) ^ 2 + (q 1 - q 2) ^ 2 + (q 0 - q 2) ^ 2) * (1 - z) ^ 2 / 4 := by ring
        _ = 3 / 2 * threeSplitDefect q * (1 - z) ^ 2 := by rw [hsq_sum]; ring
    have hmono : 9 * w - 14 * w ^ 2 ≤ 3 * z - 3 / 2 * z ^ 2 := by
      rw [← sub_nonneg, show 3 * z - 3 / 2 * z ^ 2 - (9 * w - 14 * w ^ 2) =
          3 / 2 * (z - 3 * w) * (2 - z - 3 * w) + 1 / 2 * w ^ 2 by ring]
      exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith))
        (by positivity)
    linarith [mul_le_mul_of_nonneg_right hmono hδ0,
      show threeSplitDefect q * (3 * z - 3 / 2 * z ^ 2) =
        3 / 2 * threeSplitDefect q - 3 / 2 * threeSplitDefect q * (1 - z) ^ 2 by ring]
  · push Not at hw_s
    by_cases hw_38 : w ≤ 3 / 8
    · rw [equalSplitF_of_le hw (by linarith), splitBeta_of_le hw_38, threeClassJ_def,
        Real.threeSetPhi_eq_posPart hq0 hq1 hw, Real.threeSetPhi_eq_posPart hq0 hq2 hw,
        Real.threeSetPhi_eq_posPart hq1 hq2 hw,
        max_eq_left (by linarith : 0 ≤ q 0 + q 1 - w),
        max_eq_left (by linarith : 0 ≤ q 0 + q 2 - w),
        max_eq_left (by linarith : 0 ≤ q 1 + q 2 - w),
        max_eq_right (by linarith : q 0 - q 1 - w ≤ 0),
        max_eq_right (by linarith : q 1 - q 0 - w ≤ 0),
        max_eq_right (by linarith : q 0 - q 2 - w ≤ 0),
        max_eq_right (by linarith : q 2 - q 0 - w ≤ 0),
        max_eq_right (by linarith : q 1 - q 2 - w ≤ 0),
        max_eq_right (by linarith : q 2 - q 1 - w ≤ 0)]
      rw [show (w - 3 / 4 * w ^ 2) -
            (q 0 * q 1 - (q 0 + q 1 - w) ^ 2 / 4 + 0 ^ 2 / 4 + 0 ^ 2 / 4 +
              (q 0 * q 2 - (q 0 + q 2 - w) ^ 2 / 4 + 0 ^ 2 / 4 + 0 ^ 2 / 4) +
              (q 1 * q 2 - (q 1 + q 2 - w) ^ 2 / 4 + 0 ^ 2 / 4 + 0 ^ 2 / 4)) =
            3 / 2 * threeSplitDefect q by
          rw [threeSplitDefect_def, Fin.sum_univ_three, hq0_sub]; ring]
      nlinarith [sq_nonneg (w - 9 / 28)]
    · push Not at hw_38; rw [splitBeta_of_gt hw_38, one_mul]
      by_cases hw_23 : w ≤ 2 / 3
      · rw [equalSplitF_of_le hw hw_23, threeClassJ_def,
          Real.threeSetPhi_eq_posPart hq0 hq1 hw, Real.threeSetPhi_eq_posPart hq0 hq2 hw,
          Real.threeSetPhi_eq_posPart hq1 hq2 hw,
          max_eq_right (by linarith : q 0 - q 1 - w ≤ 0),
          max_eq_right (by linarith : q 1 - q 0 - w ≤ 0),
          max_eq_right (by linarith : q 0 - q 2 - w ≤ 0),
          max_eq_right (by linarith : q 2 - q 0 - w ≤ 0),
          max_eq_right (by linarith : q 1 - q 2 - w ≤ 0),
          max_eq_right (by linarith : q 2 - q 1 - w ≤ 0)]
        set v := 2 / 3 - w
        set y₀ := max (v - (q 0 - 1 / 3)) 0
        set y₁ := max (v - (q 1 - 1 / 3)) 0
        set y₂ := max (v - (q 2 - 1 / 3)) 0
        have hy_sum : 3 * v ≤ y₀ + y₁ + y₂ := by
          linarith [le_max_left (v - (q 0 - 1 / 3)) 0, le_max_left (v - (q 1 - 1 / 3)) 0,
            le_max_left (v - (q 2 - 1 / 3)) 0]
        have hy_sq : 9 * v ^ 2 ≤ (y₀ + y₁ + y₂) ^ 2 := by
          have hv0 : 0 ≤ v := by dsimp only [v]; linarith
          nlinarith
        have hcs : 3 * v ^ 2 ≤ y₀ ^ 2 + y₁ ^ 2 + y₂ ^ 2 := by
          linarith [sq_nonneg (y₀ - y₁), sq_nonneg (y₀ - y₂), sq_nonneg (y₁ - y₂)]
        rw [show q 0 + q 1 - w = v - (q 2 - 1 / 3) by dsimp only [v]; linarith,
          show q 0 + q 2 - w = v - (q 1 - 1 / 3) by dsimp only [v]; linarith,
          show q 1 + q 2 - w = v - (q 0 - 1 / 3) by dsimp only [v]; linarith]
        have hdiff : (w - 3 / 4 * w ^ 2) -
              (q 0 * q 1 - y₂ ^ 2 / 4 + 0 ^ 2 / 4 + 0 ^ 2 / 4 +
                (q 0 * q 2 - y₁ ^ 2 / 4 + 0 ^ 2 / 4 + 0 ^ 2 / 4) +
                (q 1 * q 2 - y₀ ^ 2 / 4 + 0 ^ 2 / 4 + 0 ^ 2 / 4)) =
              threeSplitDefect q - 3 / 4 * v ^ 2 + (y₀ ^ 2 + y₁ ^ 2 + y₂ ^ 2) / 4 := by
          rw [threeSplitDefect_def, Fin.sum_univ_three]; dsimp only [v]; rw [hq0_sub]; ring
        change threeSplitDefect q ≤ (w - 3 / 4 * w ^ 2) -
            (q 0 * q 1 - y₂ ^ 2 / 4 + 0 ^ 2 / 4 + 0 ^ 2 / 4 +
              (q 0 * q 2 - y₁ ^ 2 / 4 + 0 ^ 2 / 4 + 0 ^ 2 / 4) +
              (q 1 * q 2 - y₀ ^ 2 / 4 + 0 ^ 2 / 4 + 0 ^ 2 / 4))
        linarith
      · push Not at hw_23
        have hpair : q 0 * q 1 + q 0 * q 2 + q 1 * q 2 = 1 / 3 - threeSplitDefect q := by
          rw [threeSplitDefect_def, Fin.sum_univ_three, hq0_sub]; ring
        have hJ := threeClassJ_le_sum_mul (x := q) (w := w) fun i ↦ by fin_cases i <;> assumption
        rw [equalSplitF_of_gt hw_23]; linarith

private lemma threeSetPhi_balance_first_two {a b a' b' w : ℝ} (ha : 0 ≤ a) (haa' : a ≤ a')
    (ha'b' : a' ≤ b') (hb'b : b' ≤ b) (hsum : a' + b' = a + b) (hw : 0 ≤ w) :
    Real.threeSetPhi a b w ≤ Real.threeSetPhi a' b' w := by
  set m := (a + b) / 2; set t := (b - a) / 2; set t' := (b' - a') / 2
  have hm0 : 0 ≤ m := by dsimp only [m]; linarith
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith
  have ht'0 : 0 ≤ t' := by dsimp only [t']; linarith
  have htt' : t' ≤ t := by dsimp only [t, t']; linarith
  have htm : |t| ≤ m := by rw [abs_of_nonneg ht0]; dsimp only [m, t]; linarith
  have ht'm : |t'| ≤ m := by rw [abs_of_nonneg ht'0]; dsimp only [m, t']; linarith
  rw [show a = m - t by dsimp only [m, t]; ring, show b = m + t by dsimp only [m, t]; ring,
    show a' = m - t' by dsimp only [m, t']; linarith,
    show b' = m + t' by dsimp only [m, t']; linarith,
    Real.threeSetPhi_comm₁₂ (m - t), Real.threeSetPhi_comm₁₂ (m - t')]
  have h1 := Real.threeSetPhi_mid_shift hm0 htm hw
  have h2 := Real.threeSetPhi_mid_shift hm0 ht'm hw
  rw [abs_of_nonneg ht0] at h1; rw [abs_of_nonneg ht'0] at h2
  have hquad : -t ^ 2 + (max (2 * t - w) 0) ^ 2 / 4 ≤ -t' ^ 2 + (max (2 * t' - w) 0) ^ 2 / 4 := by
    rcases le_total (2 * t) w with htw | hwt
    · rw [max_eq_right (by linarith), max_eq_right (by linarith : 2 * t' - w ≤ 0)]; nlinarith
    · rw [max_eq_left (by linarith)]
      rcases le_total (2 * t') w with ht'w | hwt'
      · rw [max_eq_right (by linarith : 2 * t' - w ≤ 0)]
        have h4 : 0 ≤ 4 * ((-t' ^ 2 + 0 ^ 2 / 4) - (-t ^ 2 + (2 * t - w) ^ 2 / 4)) := by
          rw [show 4 * ((-t' ^ 2 + 0 ^ 2 / 4) - (-t ^ 2 + (2 * t - w) ^ 2 / 4)) =
              2 * w * (2 * t - w) + (w - 2 * t') * (w + 2 * t') by ring]
          exact add_nonneg (mul_nonneg (mul_nonneg zero_le_two hw) (by linarith))
            (mul_nonneg (by linarith) (by linarith))
        linarith
      · rw [max_eq_left (by linarith : 0 ≤ 2 * t' - w)]; nlinarith
  linarith

private noncomputable def triJ (a b c w : ℝ) : ℝ :=
  Real.threeSetPhi a b w + Real.threeSetPhi a c w + Real.threeSetPhi b c w

private lemma triJ_balance_first_two {a b a' b' c w : ℝ} (ha : 0 ≤ a) (haa' : a ≤ a')
    (ha'b' : a' ≤ b') (hb'b : b' ≤ b) (hsum : a' + b' = a + b) (hc : 0 ≤ c) (hw : 0 ≤ w) :
    triJ a b c w ≤ triJ a' b' c w := by
  simp only [triJ]
  linarith [threeSetPhi_balance_first_two ha haa' ha'b' hb'b hsum hw,
    Real.threeSetPhi_balance_pair ha haa' ha'b' hb'b hsum hc hw]

private lemma threeClassJ_reduce_to_eta {p : Fin 3 → ℝ} (hp_nonneg : ∀ i, 0 ≤ p i)
    (hp21 : p 2 ≤ p 1) (hp10 : p 1 ≤ p 0) (hp_sum : ∑ i : Fin 3, p i = 1)
    (hδ : constEta013 < threeSplitDefect p) {w : ℝ} (hw : 0 ≤ w) :
    ∃ q' : Fin 3 → ℝ, (∀ i, 0 ≤ q' i) ∧ q' 2 ≤ q' 1 ∧ q' 1 ≤ q' 0 ∧ ∑ i, q' i = 1 ∧
      threeSplitDefect q' = constEta013 ∧ threeClassJ p w ≤ threeClassJ q' w := by
  have hη_pos : 0 < constEta013 := by rw [constEta013_def]; norm_num
  set θ := Real.sqrt (constEta013 / threeSplitDefect p)
  have hθ_pos : 0 < θ := Real.sqrt_pos.mpr (div_pos hη_pos (hη_pos.trans hδ))
  have hθ_lt : θ < 1 := (Real.sqrt_lt' one_pos).mpr
    (by simpa only [one_pow] using (div_lt_one (hη_pos.trans hδ)).mpr hδ)
  have hθ_sq : θ ^ 2 = constEta013 / threeSplitDefect p :=
    Real.sq_sqrt (div_nonneg hη_pos.le (hη_pos.trans hδ).le)
  let q' : Fin 3 → ℝ := fun i ↦ 1 / 3 + θ * (p i - 1 / 3)
  have hp_sum3 : p 0 + p 1 + p 2 = 1 := by simpa only [Fin.sum_univ_three] using hp_sum
  have hq'_nonneg : ∀ i, 0 ≤ q' i := fun i ↦ by
    rw [show q' i = (1 - θ) * (1 / 3) + θ * p i by dsimp only [q']; ring]
    exact add_nonneg (mul_nonneg (by linarith) (by norm_num)) (mul_nonneg hθ_pos.le (hp_nonneg i))
  have hq'_sum : ∑ i : Fin 3, q' i = 1 := by
    calc ∑ i : Fin 3, q' i = (1 - θ) * 1 + θ * (p 0 + p 1 + p 2) := by
          dsimp only [q']; rw [Fin.sum_univ_three]; ring
      _ = 1 := by rw [hp_sum3]; ring
  have hq'_sum3 : q' 0 + q' 1 + q' 2 = 1 := by simpa only [Fin.sum_univ_three] using hq'_sum
  have hq'_21 : q' 2 ≤ q' 1 := by
    linarith [show q' 1 - q' 2 = θ * (p 1 - p 2) by dsimp only [q']; ring,
      mul_nonneg hθ_pos.le (sub_nonneg.mpr hp21)]
  have hq'_10 : q' 1 ≤ q' 0 := by
    linarith [show q' 0 - q' 1 = θ * (p 0 - p 1) by dsimp only [q']; ring,
      mul_nonneg hθ_pos.le (sub_nonneg.mpr hp10)]
  have hq'_δ : threeSplitDefect q' = constEta013 := by
    have h1 : (q' 0 - 1 / 3) ^ 2 + (q' 1 - 1 / 3) ^ 2 + (q' 2 - 1 / 3) ^ 2 =
        θ ^ 2 * ((p 0 - 1 / 3) ^ 2 + (p 1 - 1 / 3) ^ 2 + (p 2 - 1 / 3) ^ 2) := by
      dsimp only [q']; ring
    have h2 : q' 0 ^ 2 + q' 1 ^ 2 + q' 2 ^ 2 - 1 / 3 =
        (q' 0 - 1 / 3) ^ 2 + (q' 1 - 1 / 3) ^ 2 + (q' 2 - 1 / 3) ^ 2 := by
      have hid : q' 0 ^ 2 + q' 1 ^ 2 + q' 2 ^ 2 - 1 / 3 -
          ((q' 0 - 1 / 3) ^ 2 + (q' 1 - 1 / 3) ^ 2 + (q' 2 - 1 / 3) ^ 2) =
          2 / 3 * (q' 0 + q' 1 + q' 2 - 1) := by ring
      rw [hq'_sum3] at hid; linarith
    have h3 : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - 1 / 3 =
        (p 0 - 1 / 3) ^ 2 + (p 1 - 1 / 3) ^ 2 + (p 2 - 1 / 3) ^ 2 := by
      have hid : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - 1 / 3 -
          ((p 0 - 1 / 3) ^ 2 + (p 1 - 1 / 3) ^ 2 + (p 2 - 1 / 3) ^ 2) =
          2 / 3 * (p 0 + p 1 + p 2 - 1) := by ring
      rw [hp_sum3] at hid; linarith
    have hq'_δ_eq : threeSplitDefect q' = θ ^ 2 * threeSplitDefect p := by
      rw [threeSplitDefect_def, threeSplitDefect_def, Fin.sum_univ_three, Fin.sum_univ_three,
        h2, h1, ← h3]; ring
    rw [hq'_δ_eq, hθ_sq, div_mul_cancel₀ _ (hη_pos.trans hδ).ne']
  have hord : ∀ i, (1 / 3 ≤ p i → 1 / 3 ≤ q' i ∧ q' i ≤ p i) ∧
      (p i ≤ 1 / 3 → p i ≤ q' i ∧ q' i ≤ 1 / 3) := fun i ↦ by
    have hdiff : q' i - 1 / 3 = θ * (p i - 1 / 3) := by dsimp only [q']; ring
    have hdiff2 : p i - q' i = (1 - θ) * (p i - 1 / 3) := by dsimp only [q']; ring
    constructor <;> intro h
    · have h1 := mul_nonneg hθ_pos.le (sub_nonneg.mpr h)
      have h2 := mul_nonneg (sub_nonneg.mpr hθ_lt.le) (sub_nonneg.mpr h)
      exact ⟨by linarith, by linarith⟩
    · have h1 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hθ_lt.le) (sub_nonpos.mpr h)
      have h2 := mul_nonpos_of_nonneg_of_nonpos hθ_pos.le (sub_nonpos.mpr h)
      exact ⟨by linarith, by linarith⟩
  have heq_start : threeClassJ p w = triJ (p 2) (p 0) (p 1) w := by
    simp only [threeClassJ_def, triJ]
    rw [Real.threeSetPhi_comm₁₂ (p 2) (p 0), Real.threeSetPhi_comm₁₂ (p 2) (p 1)]; ring
  refine ⟨q', hq'_nonneg, hq'_21, hq'_10, hq'_sum, hq'_δ, ?_⟩
  rcases le_total (1 / 3) (p 1) with hp1_hi | hp1_lo
  · obtain ⟨_, hq'0_le⟩ := (hord 0).1 (by linarith)
    obtain ⟨_, hq'1_le⟩ := (hord 1).1 hp1_hi
    set q2'' := p 2 + (p 0 - q' 0)
    have hq2''_ge : p 2 ≤ q2'' := by dsimp only [q2'']; linarith
    have hq2''_le : q2'' ≤ q' 2 := by
      have : q' 2 - q2'' = p 1 - q' 1 := by dsimp only [q2'']; linarith
      linarith
    have h1 := triJ_balance_first_two (hp_nonneg 2) hq2''_ge (hq2''_le.trans (hq'_21.trans hq'_10))
      hq'0_le (by dsimp only [q2'']; ring) (hp_nonneg 1) hw
    have h2 := triJ_balance_first_two ((hp_nonneg 2).trans hq2''_ge) hq2''_le hq'_21 hq'1_le
      (by dsimp only [q2'']; linarith) (hq'_nonneg 0) hw
    have hm : triJ q2'' (q' 0) (p 1) w = triJ q2'' (p 1) (q' 0) w := by
      simp only [triJ]; rw [Real.threeSetPhi_comm₁₂ (q' 0) (p 1)]; ring
    have he : triJ (q' 2) (q' 1) (q' 0) w = threeClassJ q' w := by
      simp only [threeClassJ_def, triJ]
      rw [Real.threeSetPhi_comm₁₂ (q' 2) (q' 1), Real.threeSetPhi_comm₁₂ (q' 2) (q' 0),
        Real.threeSetPhi_comm₁₂ (q' 1) (q' 0)]; ring
    linarith
  · obtain ⟨hq'2_ge, _⟩ := (hord 2).2 (by linarith)
    obtain ⟨hq'1_ge, _⟩ := (hord 1).2 hp1_lo
    set q0'' := p 0 - (q' 2 - p 2)
    have hq0''_le : q0'' ≤ p 0 := by dsimp only [q0'']; linarith
    have hq'0_le : q' 0 ≤ q0'' := by
      have : q0'' - q' 0 = q' 1 - p 1 := by dsimp only [q0'']; linarith
      linarith
    have h1 := triJ_balance_first_two (hp_nonneg 2) hq'2_ge ((hq'_21.trans hq'_10).trans hq'0_le)
      hq0''_le (by dsimp only [q0'']; ring) (hp_nonneg 1) hw
    have h2 := triJ_balance_first_two (hp_nonneg 1) hq'1_ge hq'_10 hq'0_le
      (by dsimp only [q0'']; linarith) (hq'_nonneg 2) hw
    have hm : triJ (q' 2) q0'' (p 1) w = triJ (p 1) q0'' (q' 2) w := by
      simp only [triJ]; rw [Real.threeSetPhi_comm₁₂ (q' 2) q0'',
        Real.threeSetPhi_comm₁₂ (q' 2) (p 1), Real.threeSetPhi_comm₁₂ q0'' (p 1)]; ring
    have he : triJ (q' 1) (q' 0) (q' 2) w = threeClassJ q' w := by
      simp only [threeClassJ_def, triJ]; rw [Real.threeSetPhi_comm₁₂ (q' 1) (q' 0)]; ring
    linarith

/-- Loss bound for an uneven three-way split: for every probability vector `q : Fin 3 → ℝ`
and every `w ≥ 0`, `splitBeta w * min (threeSplitDefect q) constEta013 ≤ equalSplitF w -
threeClassJ q w`. -/
theorem equalSplitF_sub_threeClassJ_ge {q : Fin 3 → ℝ} (hq_nonneg : ∀ i, 0 ≤ q i)
    (hq_sum : ∑ i : Fin 3, q i = 1) {w : ℝ} (hw : 0 ≤ w) :
    splitBeta w * min (threeSplitDefect q) constEta013 ≤ equalSplitF w - threeClassJ q w := by
  obtain ⟨p, hp_nonneg, hp21, hp10, hp_sum, hJ, hδ, _, _⟩ :=
    exists_sorted_three q hq_nonneg hq_sum w
  rw [← hJ, ← hδ]
  by_cases hle : threeSplitDefect p ≤ constEta013
  · rw [min_eq_left hle]
    exact equalSplitF_sub_threeClassJ_ge_of_le_eta (hp_nonneg 2) hp21 hp10 hp_sum hle hw
  · push Not at hle; rw [min_eq_right hle.le]
    obtain ⟨q', hq'n, hq'21, hq'10, hq's, hq'δ, hJ'⟩ :=
      threeClassJ_reduce_to_eta hp_nonneg hp21 hp10 hp_sum hle hw
    have hb := equalSplitF_sub_threeClassJ_ge_of_le_eta (hq'n 2) hq'21 hq'10 hq's hq'δ.le hw
    rw [hq'δ] at hb; linarith

/-- Combined bound for two target sizes: for every probability vector `q : Fin 3 → ℝ` and
all `u, v ≥ 0`, `threeClassJ q u + threeClassJ q v - splitCorrectionV q ≤ twoTargetK u v`. -/
theorem threeClassJ_add_sub_V_le_twoTargetK {q : Fin 3 → ℝ} (hq_nonneg : ∀ i, 0 ≤ q i)
    (hq_sum : ∑ i : Fin 3, q i = 1) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    threeClassJ q u + threeClassJ q v - splitCorrectionV q ≤ twoTargetK u v := by
  have h1 := equalSplitF_sub_threeClassJ_ge hq_nonneg hq_sum hu
  have h2 := equalSplitF_sub_threeClassJ_ge hq_nonneg hq_sum hv
  set B := splitBeta u + splitBeta v; set δ := threeSplitDefect q
  have hB0 : 0 ≤ B := add_nonneg (splitBeta_nonneg hu) (splitBeta_nonneg hv)
  have hδ0 : 0 ≤ δ := threeSplitDefect_nonneg hq_sum
  have hη0 : 0 ≤ constEta013 := by rw [constEta013_def]; norm_num
  have hcomb : constEta013 * min 2 B ≤ B * min δ constEta013 + splitCorrectionV q := by
    rw [splitCorrectionV_eq_two_mul_max]
    rcases le_total δ constEta013 with hδ_le | hη_le
    · rw [min_eq_left hδ_le, max_eq_left (sub_nonneg.mpr hδ_le)]
      rcases le_total B 2 with hB2 | h2B
      · rw [min_eq_right hB2]; nlinarith
      · rw [min_eq_left h2B]; nlinarith
    · have hmax0 : max (constEta013 - threeSplitDefect q) 0 = 0 :=
        max_eq_right (sub_nonpos.mpr hη_le)
      rw [min_eq_right hη_le, hmax0, mul_zero, add_zero, mul_comm B constEta013]
      exact mul_le_mul_of_nonneg_left (min_le_right 2 B) hη0
  rw [twoTargetK_def]; linarith

end UnevenSplitAndTwoTargets

/-! ### 3. The inequality at one three-way split (Lemma 5.3) -/

section OneThreeWaySplit

private noncomputable def splitH (t : ℝ) : ℝ := equalSplitF t - constEta013 * splitBeta t
private noncomputable def splitG (t : ℝ) : ℝ := splitBeta t - 1
private noncomputable def splitPolyA (t : ℝ) : ℝ := 3 * t + 58 * t ^ 2
private noncomputable def splitPolyB (t : ℝ) : ℝ := (6 * t - 1) * (54 * t - 19)
private noncomputable def splitPolyC (t : ℝ) : ℝ := -3 * (75 * t ^ 2 - 188 * t + 75)
private noncomputable def splitPolyR (t : ℝ) : ℝ :=
  732 * (2 * constC013 * t - constRho013 * t ^ 2 - splitH t)
private noncomputable def splitPolyS (t : ℝ) : ℝ := splitPolyR t - 19 * splitG t

private lemma twoTargetK_eq_splitH_splitG (u v : ℝ) :
    twoTargetK u v = splitH u + splitH v + constEta013 * max (splitG u + splitG v) 0 := by
  rw [twoTargetK_def, splitH, splitH, splitG, splitG]
  rcases le_total (splitBeta u + splitBeta v) 2 with h | h
  · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  · rw [min_eq_left h, max_eq_left (by linarith)]; ring

private lemma splitH_of_one_le {t : ℝ} (ht : 1 ≤ t) : splitH t = constRho013 := by
  rw [splitH, equalSplitF_of_gt (by linarith), splitBeta_of_gt (by linarith),
    constEta013_def, constRho013_def]; ring

private lemma splitG_of_one_le {t : ℝ} (ht : 1 ≤ t) : splitG t = 0 := by
  rw [splitG, splitBeta_of_gt (by linarith)]; ring

private lemma twoTargetK_le_two_mul_rho {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    twoTargetK u v ≤ 2 * constRho013 := by
  have hsingle : ∀ t : ℝ, 0 ≤ t → splitH t + constEta013 * max (splitG t) 0 ≤ constRho013 := by
    intro t ht
    have hEq : splitH t + constEta013 * max (splitG t) 0 =
        equalSplitF t - constEta013 * min (splitBeta t) 1 := by
      rw [splitH, splitG]
      rcases le_total (splitBeta t) 1 with h | h
      · rw [max_eq_right (by linarith), min_eq_left h]; ring
      · rw [max_eq_left (by linarith), min_eq_right h]; ring
    rw [hEq]
    rcases lt_or_ge (splitBeta t) 1 with h | h
    · rw [min_eq_left h.le]
      have hβ0 : 0 ≤ splitBeta t := splitBeta_nonneg ht
      have hη0 : 0 ≤ constEta013 := by rw [constEta013_def]; norm_num
      have ht_lt : t < 1 / 7 := by
        by_cases ht38 : t ≤ 3 / 8
        · rw [splitBeta_of_le ht38] at h
          have hfac : 0 < (1 - 7 * t) * (1 - 2 * t) := by linarith
          have h7t : 0 < 1 - 7 * t := by nlinarith [show 0 < 1 - 2 * t by linarith]
          linarith
        · rw [splitBeta_of_gt (lt_of_not_ge ht38)] at h; linarith
      rw [equalSplitF_of_le ht (by linarith)]
      have hF17 : t - 3 / 4 * t ^ 2 ≤ 25 / 196 := by
        have hid : 25 / 196 - (t - 3 / 4 * t ^ 2) = (1 / 7 - t) * (25 / 28 - 3 / 4 * t) := by ring
        linarith [mul_nonneg (by linarith : 0 ≤ 1 / 7 - t) (by linarith : 0 ≤ 25 / 28 - 3 / 4 * t)]
      have hρ : (25 / 196 : ℝ) ≤ constRho013 := by rw [constRho013_def]; norm_num
      nlinarith
    · rw [min_eq_right h]
      have hF := equalSplitF_le_one_third ht
      rw [constEta013_def, constRho013_def] at *; linarith
  rw [twoTargetK_eq_splitH_splitG]
  have hmax : max (splitG u + splitG v) 0 ≤ max (splitG u) 0 + max (splitG v) 0 :=
    max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
      (add_nonneg (le_max_right _ _) (le_max_right _ _))
  have hη0 : 0 ≤ constEta013 := by rw [constEta013_def]; norm_num
  nlinarith [hsingle u hu, hsingle v hv]

private lemma splitPolyR_eq_A {t : ℝ} (ht0 : 0 ≤ t) (ht38 : t ≤ 3 / 8) :
    splitPolyR t = splitPolyA t := by
  rw [splitPolyR, splitH, equalSplitF_of_le ht0 (by linarith), splitBeta_of_le ht38,
    constC013_def, constEta013_def, constRho013_def, splitPolyA]; ring

private lemma splitPolyR_eq_B {t : ℝ} (ht38 : 3 / 8 < t) (ht23 : t ≤ 2 / 3) :
    splitPolyR t = splitPolyB t := by
  rw [splitPolyR, splitH, equalSplitF_of_le (by linarith) ht23, splitBeta_of_gt ht38,
    constC013_def, constEta013_def, constRho013_def, splitPolyB]; ring

private lemma splitPolyR_eq_C {t : ℝ} (ht23 : 2 / 3 < t) : splitPolyR t = splitPolyC t := by
  rw [splitPolyR, splitH, equalSplitF_of_gt ht23, splitBeta_of_gt (by linarith),
    constC013_def, constEta013_def, constRho013_def, splitPolyC]; ring

private lemma splitPolyS_eq_B {t : ℝ} (ht0 : 0 ≤ t) (ht23 : t ≤ 2 / 3) :
    splitPolyS t = splitPolyB t := by
  by_cases ht38 : t ≤ 3 / 8
  · rw [splitPolyS, splitPolyR_eq_A ht0 ht38, splitG, splitBeta_of_le ht38, splitPolyA,
      splitPolyB]; ring
  · push Not at ht38; rw [splitPolyS, splitPolyR_eq_B ht38 ht23, splitG, splitBeta_of_gt ht38]; ring

private lemma splitPolyS_eq_C {t : ℝ} (ht23 : 2 / 3 < t) : splitPolyS t = splitPolyC t := by
  rw [splitPolyS, splitPolyR_eq_C ht23, splitG, splitBeta_of_gt (by linarith)]; ring

private lemma splitPolyC_ge_51 {t : ℝ} (ht23 : 2 / 3 ≤ t) (ht1 : t ≤ 1) : 51 ≤ splitPolyC t := by
  rw [splitPolyC, ← sub_nonneg,
    show -3 * (75 * t ^ 2 - 188 * t + 75) - 51 = 3 * (3 * t - 2) * (46 - 25 * t) by ring]
  exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)

private lemma splitPolyR_ge_sq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    25 / 9 * t ^ 2 ≤ splitPolyR t := by
  by_cases ht38 : t ≤ 3 / 8
  · rw [splitPolyR_eq_A ht0 ht38, splitPolyA]; nlinarith
  · push Not at ht38
    by_cases ht23 : t ≤ 2 / 3
    · rw [splitPolyR_eq_B ht38 ht23, splitPolyB]
      have hid : 9 * ((6 * t - 1) * (54 * t - 19) - 25 / 9 * t ^ 2) =
          2891 * (t - 3 / 8) ^ 2 + 2625 / 4 * (t - 3 / 8) + 675 / 64 := by ring
      linarith [sq_nonneg (t - 3 / 8)]
    · push Not at ht23; rw [splitPolyR_eq_C ht23]; nlinarith [splitPolyC_ge_51 ht23.le ht1]

private lemma splitPolyR_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ splitPolyR t := by
  nlinarith [splitPolyR_ge_sq ht0 ht1]

private lemma splitPolyS_ge_neg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    -(25 / 9 : ℝ) ≤ splitPolyS t := by
  by_cases ht23 : t ≤ 2 / 3
  · rw [splitPolyS_eq_B ht0 ht23, splitPolyB]
    linarith [show (6 * t - 1) * (54 * t - 19) + 25 / 9 = 324 * (t - 7 / 27) ^ 2 by ring,
      sq_nonneg (t - 7 / 27)]
  · push Not at ht23; rw [splitPolyS_eq_C ht23]; linarith [splitPolyC_ge_51 ht23.le ht1]

private lemma splitPolyS_sum_nonneg {x r : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) : 0 ≤ splitPolyS x + splitPolyS (x * r) + x ^ 2 * splitPolyS r := by
  have hxr0 : 0 ≤ x * r := mul_nonneg hx0 hr0
  have hxr1 : x * r ≤ 1 := (mul_le_of_le_one_left hr0 hx1).trans hr1
  by_cases hx23 : 2 / 3 < x
  · rw [splitPolyS_eq_C hx23]
    nlinarith [splitPolyC_ge_51 hx23.le hx1, splitPolyS_ge_neg hxr0 hxr1,
      splitPolyS_ge_neg hr0 hr1, sq_nonneg x]
  · push Not at hx23
    rw [splitPolyS_eq_B hx0 hx23, splitPolyS_eq_B hxr0 (by nlinarith)]
    by_cases hr23 : r ≤ 2 / 3
    · rw [splitPolyS_eq_B hr0 hr23, show splitPolyB x + splitPolyB (x * r) + x ^ 2 * splitPolyB r =
          648 * (x * r - 7 * (x + 1) / 54) ^ 2 + 61 / 9 * (7 * x - 2) ^ 2 by
        simp only [splitPolyB]; ring]
      positivity
    · push Not at hr23; rw [splitPolyS_eq_C hr23]
      set a := 99 * r ^ 2 + 564 * r + 99
      have ha_pos : 0 < a := by dsimp only [a]; nlinarith
      have hid : splitPolyB x + splitPolyB (x * r) + x ^ 2 * splitPolyC r =
          a * (x - 84 * (1 + r) / a) ^ 2 + 366 * (20 * r - 9 * r ^ 2 - 9) / a := by
        simp only [splitPolyB, splitPolyC, a]; field_simp [ha_pos.ne']; ring
      have hnum : 0 ≤ 20 * r - 9 * r ^ 2 - 9 := by
        rw [show 20 * r - 9 * r ^ 2 - 9 = 9 * (r - 2 / 3) * (1 - r) + (5 * r - 3) by ring]
        exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith))
          (by linarith)
      rw [hid]; exact add_nonneg (mul_nonneg ha_pos.le (sq_nonneg _))
        (div_nonneg (mul_nonneg (by norm_num) hnum) ha_pos.le)

private lemma splitPolyS_R_sum_nonneg {x r : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) : 0 ≤ splitPolyS x + splitPolyS (x * r) + x ^ 2 * splitPolyR r := by
  have hxr0 : 0 ≤ x * r := mul_nonneg hx0 hr0
  have hxr1 : x * r ≤ 1 := (mul_le_of_le_one_left hr0 hx1).trans hr1
  by_cases hr17 : 1 / 7 ≤ r
  · have hg0 : 0 ≤ splitG r := by
      rw [splitG, splitBeta_def]; split_ifs
      · rw [show 9 * r - 14 * r ^ 2 - 1 = (7 * r - 1) * (1 - 2 * r) by ring]
        exact mul_nonneg (by linarith) (by linarith)
      · norm_num
    have hSR : splitPolyS r ≤ splitPolyR r := by rw [splitPolyS]; linarith
    nlinarith [splitPolyS_sum_nonneg hx0 hx1 hr0 hr1, sq_nonneg x]
  · push Not at hr17
    by_cases hx23 : 2 / 3 < x
    · rw [splitPolyS_eq_C hx23]
      nlinarith [splitPolyC_ge_51 hx23.le hx1, splitPolyS_ge_neg hxr0 hxr1,
        splitPolyR_nonneg hr0 hr1, sq_nonneg x]
    · push Not at hx23
      rw [splitPolyS_eq_B hx0 hx23, splitPolyS_eq_B hxr0 (by nlinarith),
        splitPolyR_eq_A hr0 (by linarith)]
      set d := 382 * r ^ 2 + 3 * r + 324
      have hd_pos : 0 < d := by dsimp only [d]; nlinarith
      have hid : splitPolyB x + splitPolyB (x * r) + x ^ 2 * splitPolyA r =
          d * (x - 84 * (1 + r) / d) ^ 2 + 2 * (3730 * r ^ 2 - 6999 * r + 2628) / d := by
        simp only [splitPolyB, splitPolyA, d]; field_simp [hd_pos.ne']; ring
      have hnum : 0 ≤ 3730 * r ^ 2 - 6999 * r + 2628 := by
        rw [show 3730 * r ^ 2 - 6999 * r + 2628 =
            3730 * r ^ 2 + 6999 * (1 / 7 - r) + 11397 / 7 by ring]
        positivity [show 0 ≤ 1 / 7 - r by linarith]
      rw [hid]; exact add_nonneg (mul_nonneg hd_pos.le (sq_nonneg _))
        (div_nonneg (mul_nonneg zero_le_two hnum) hd_pos.le)

private lemma splitGamma_nonneg_of_le {x r : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) :
    0 ≤ 2 * constC013 * (x + x * r + x ^ 2 * r) -
        twoTargetK x (x * r) - x ^ 2 * twoTargetK (1 / x) r -
        2 * constRho013 * x ^ 2 * r ^ 2 := by
  have h1x_ge : 1 ≤ 1 / x := (one_le_div hx0).mpr hx1
  have hK_1x : twoTargetK (1 / x) r = constRho013 + splitH r + constEta013 * max (splitG r) 0 := by
    rw [twoTargetK_eq_splitH_splitG, splitH_of_one_le h1x_ge, splitG_of_one_le h1x_ge, zero_add]
  rw [twoTargetK_eq_splitH_splitG x (x * r), hK_1x]
  set Γ := 2 * constC013 * (x + x * r + x ^ 2 * r) -
    (splitH x + splitH (x * r) + constEta013 * max (splitG x + splitG (x * r)) 0) -
    x ^ 2 * (constRho013 + splitH r + constEta013 * max (splitG r) 0) -
    2 * constRho013 * x ^ 2 * r ^ 2
  have hmin : ∀ A B : ℝ, -(732 * (A + constEta013 * max B 0)) =
      min (-(732 * A)) (-(732 * A + 19 * B)) := fun A B ↦ by
    have hη732 : 732 * constEta013 = 19 := by rw [constEta013_def]; norm_num
    rcases le_total B 0 with h | h
    · rw [max_eq_right h, min_eq_left (by linarith)]; ring
    · rw [max_eq_left h, min_eq_right (by linarith), ← hη732]; ring
  have h732Γ : 732 * Γ =
      min (splitPolyR x + splitPolyR (x * r)) (splitPolyS x + splitPolyS (x * r)) +
        x ^ 2 * min (splitPolyR r) (splitPolyS r) := by
    have h1 : 732 * (2 * constC013 * x - constRho013 * x ^ 2) +
          732 * (2 * constC013 * (x * r) - constRho013 * (x * r) ^ 2) -
          732 * (splitH x + splitH (x * r) + constEta013 * max (splitG x + splitG (x * r)) 0) =
        min (splitPolyR x + splitPolyR (x * r)) (splitPolyS x + splitPolyS (x * r)) := by
      rw [show ∀ a b c : ℝ, a + b - c = (a + b) + -c by intros; ring, hmin, add_min]
      congr 1 <;> [simp only [splitPolyR]; simp only [splitPolyS, splitPolyR]] <;> ring
    have h2 : 732 * (2 * constC013 * r - constRho013 * r ^ 2) -
          732 * (splitH r + constEta013 * max (splitG r) 0) =
        min (splitPolyR r) (splitPolyS r) := by
      rw [show ∀ a b : ℝ, a - b = a + -b by intros; ring, hmin, add_min]
      congr 1 <;> [simp only [splitPolyR]; simp only [splitPolyS, splitPolyR]] <;> ring
    have hsplit : 732 * Γ =
        (732 * (2 * constC013 * x - constRho013 * x ^ 2) +
          732 * (2 * constC013 * (x * r) - constRho013 * (x * r) ^ 2) -
          732 * (splitH x + splitH (x * r) + constEta013 * max (splitG x + splitG (x * r)) 0)) +
        x ^ 2 * (732 * (2 * constC013 * r - constRho013 * r ^ 2) -
          732 * (splitH r + constEta013 * max (splitG r) 0)) := by dsimp only [Γ]; ring
    rw [hsplit, h1, h2]
  have hxr0 : 0 ≤ x * r := mul_nonneg hx0.le hr0
  have hxr1 : x * r ≤ 1 := (mul_le_of_le_one_left hr0 hx1).trans hr1
  have h_RS : 0 ≤ splitPolyR x + splitPolyR (x * r) + x ^ 2 * splitPolyS r := by
    have h1 := splitPolyR_ge_sq hx0.le hx1
    have h2 := splitPolyR_nonneg hxr0 hxr1
    have h3 : -(25 / 9 : ℝ) * x ^ 2 ≤ x ^ 2 * splitPolyS r := by
      rw [mul_comm (-(25 / 9 : ℝ))]
      exact mul_le_mul_of_nonneg_left (splitPolyS_ge_neg hr0 hr1) (sq_nonneg x)
    linarith
  have h732_nonneg : 0 ≤ 732 * Γ := by
    rw [h732Γ]
    rcases le_total (splitPolyR x + splitPolyR (x * r))
        (splitPolyS x + splitPolyS (x * r)) with h1 | h1 <;>
      rcases le_total (splitPolyR r) (splitPolyS r) with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2]
      exact add_nonneg (add_nonneg (splitPolyR_nonneg hx0.le hx1) (splitPolyR_nonneg hxr0 hxr1))
        (mul_nonneg (sq_nonneg x) (splitPolyR_nonneg hr0 hr1))
    · rw [min_eq_left h1, min_eq_right h2]; exact h_RS
    · rw [min_eq_right h1, min_eq_left h2]; exact splitPolyS_R_sum_nonneg hx0.le hx1 hr0 hr1
    · rw [min_eq_right h1, min_eq_right h2]; exact splitPolyS_sum_nonneg hx0.le hx1 hr0 hr1
  linarith

/-- Single-split inequality for a three-part probability vector `p : Fin 3 → ℝ`, with the
limiting convention `0 ^ 2 * _ = 0` at zero coordinates. -/
theorem splitCorrectionV_add_sum_sq_mul_K_le {p : Fin 3 → ℝ} (hp_nonneg : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i : Fin 3, p i = 1) :
    splitCorrectionV p +
        (p 0 ^ 2 * twoTargetK (p 1 / p 0) (p 2 / p 0) +
          p 1 ^ 2 * twoTargetK (p 0 / p 1) (p 2 / p 1) +
          p 2 ^ 2 * twoTargetK (p 0 / p 2) (p 1 / p 2)) ≤
      constC013 * (1 - ∑ i : Fin 3, p i ^ 2) := by
  obtain ⟨q, hq_nonneg, hq21, hq10, hq_sum, _, hδ_eq, hV_eq, hK_eq⟩ :=
    exists_sorted_three p hp_nonneg hp_sum 0
  have hsq_eq : ∑ i : Fin 3, q i ^ 2 = ∑ i : Fin 3, p i ^ 2 := by
    rw [threeSplitDefect_def, threeSplitDefect_def] at hδ_eq; linarith
  change splitCorrectionV p + sumSqK p ≤ _
  rw [← hV_eq, ← hsq_eq, ← hK_eq]; dsimp only [sumSqK]
  have hq_sum3 : q 0 + q 1 + q 2 = 1 := by simpa only [Fin.sum_univ_three] using hq_sum
  have hq0_pos : 0 < q 0 := by linarith
  by_cases hq1_zero : q 1 = 0
  · have hq2_zero : q 2 = 0 := by linarith [hq_nonneg 2]
    have hq0_one : q 0 = 1 := by linarith
    have hK00 : twoTargetK 0 0 = 0 := by
      rw [twoTargetK_def, equalSplitF_of_le le_rfl (by norm_num), splitBeta_of_le (by norm_num)]
      norm_num
    rw [splitCorrectionV_def, Fin.sum_univ_three, hq0_one, hq1_zero, hq2_zero]
    simp only [zero_div, zero_pow (by norm_num : 2 ≠ 0), zero_mul, one_pow, add_zero,
      sub_self, mul_zero, hK00, constC013_def]
    norm_num
  · have hq1_pos : 0 < q 1 := lt_of_le_of_ne (hq_nonneg 1) (Ne.symm hq1_zero)
    set x := q 1 / q 0; set r := q 2 / q 1
    have hx_pos : 0 < x := div_pos hq1_pos hq0_pos
    have hx_le : x ≤ 1 := (div_le_one hq0_pos).mpr hq10
    have hr0 : 0 ≤ r := div_nonneg (hq_nonneg 2) hq1_pos.le
    have hr1 : r ≤ 1 := (div_le_one hq1_pos).mpr hq21
    set d := 1 + x + x * r
    have hd_pos : 0 < d := by positivity
    have hq0_eq : q 0 = 1 / d := by
      have h1 : q 1 = x * q 0 := by dsimp only [x]; field_simp [hq0_pos.ne']
      have h2 : q 2 = x * r * q 0 := by dsimp only [x, r]; field_simp [hq0_pos.ne', hq1_pos.ne']
      exact eq_one_div_of_mul_eq_one_right (by dsimp only [d]; linarith)
    have hq1_eq : q 1 = x / d := by
      have h1 : q 1 = x * q 0 := by dsimp only [x]; field_simp [hq0_pos.ne']
      rw [h1, hq0_eq]; ring
    have hq2_eq : q 2 = x * r / d := by
      have h2 : q 2 = r * q 1 := by dsimp only [r]; field_simp [hq1_pos.ne']
      rw [h2, hq1_eq]; ring
    have hr_1x : q 0 / q 1 = 1 / x := by rw [hq0_eq, hq1_eq]; field_simp [hd_pos.ne', hx_pos.ne']
    have hr_xr : q 2 / q 0 = x * r := by rw [hq2_eq, hq0_eq]; field_simp [hd_pos.ne']
    have hlast_term : q 2 ^ 2 * twoTargetK (q 0 / q 2) (q 1 / q 2) =
        (x * r / d) ^ 2 * (2 * constRho013) := by
      by_cases hq2_zero : q 2 = 0
      · have hr_zero : r = 0 := by dsimp only [r]; rw [hq2_zero, zero_div]
        rw [hq2_zero, hr_zero]; ring
      · have hq2_pos : 0 < q 2 := lt_of_le_of_ne (hq_nonneg 2) (Ne.symm hq2_zero)
        have h1 : 1 ≤ q 0 / q 2 := (one_le_div hq2_pos).mpr (hq21.trans hq10)
        have h2 : 1 ≤ q 1 / q 2 := (one_le_div hq2_pos).mpr hq21
        have hK : twoTargetK (q 0 / q 2) (q 1 / q 2) = 2 * constRho013 := by
          rw [twoTargetK_eq_splitH_splitG, splitH_of_one_le h1, splitH_of_one_le h2,
            splitG_of_one_le h1, splitG_of_one_le h2]
          simp only [add_zero, max_self, mul_zero]; ring
        rw [hK, hq2_eq]
    set Q := x + x * r + x ^ 2 * r
    have h1_sub_sq : 1 - ∑ i : Fin 3, q i ^ 2 = 2 * Q / d ^ 2 := by
      rw [Fin.sum_univ_three, hq0_eq, hq1_eq, hq2_eq]; dsimp only [Q, d]
      field_simp [hd_pos.ne']; ring
    have hV_eq' : splitCorrectionV q = 2 * max (Q - constRho013 * d ^ 2) 0 / d ^ 2 := by
      rw [splitCorrectionV_def, Fin.sum_univ_three, hq0_eq, hq1_eq, hq2_eq]
      have hid : constC013 - ((1 / d) ^ 2 + (x / d) ^ 2 + (x * r / d) ^ 2) =
          2 * (Q - constRho013 * d ^ 2) / d ^ 2 := by
        have hc : constC013 = 1 - 2 * constRho013 := by
          rw [constC013_def, constRho013_def]; ring
        rw [hc]; dsimp only [Q, d]; field_simp [hd_pos.ne']; ring
      rw [hid]
      rcases le_total Q (constRho013 * d ^ 2) with hQ | hQ
      · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg d)),
          max_eq_right (sub_nonpos.mpr hQ), mul_zero, zero_div]
      · rw [max_eq_left (div_nonneg (by linarith) (sq_nonneg d)), max_eq_left (sub_nonneg.mpr hQ)]
    rw [hr_xr, hr_1x, hlast_term, h1_sub_sq, hV_eq', hq0_eq, hq1_eq, ← sub_nonneg]
    have hscale :
        constC013 * (2 * Q / d ^ 2) - (2 * max (Q - constRho013 * d ^ 2) 0 / d ^ 2 +
            ((1 / d) ^ 2 * twoTargetK x (x * r) + (x / d) ^ 2 * twoTargetK (1 / x) r +
              (x * r / d) ^ 2 * (2 * constRho013))) =
          (2 * constC013 * Q - 2 * max (Q - constRho013 * d ^ 2) 0 -
            twoTargetK x (x * r) - x ^ 2 * twoTargetK (1 / x) r -
            2 * constRho013 * x ^ 2 * r ^ 2) / d ^ 2 := by
      field_simp [hd_pos.ne']; ring
    rw [hscale]; refine div_nonneg ?_ (sq_nonneg d)
    rcases le_total (constRho013 * d ^ 2) Q with hQ_ge | hQ_le
    · rw [max_eq_left (sub_nonneg.mpr hQ_ge)]
      have hC_rho : 2 * constC013 * Q - 2 * (Q - constRho013 * d ^ 2) -
          2 * constRho013 * x ^ 2 * r ^ 2 = 2 * constRho013 * (1 + x ^ 2) := by
        have hc : constC013 = 1 - 2 * constRho013 := by
          rw [constC013_def, constRho013_def]; ring
        rw [hc]; dsimp only [d, Q]; ring
      have hK1 : 0 ≤ 2 * constRho013 - twoTargetK x (x * r) :=
        sub_nonneg.mpr (twoTargetK_le_two_mul_rho hx_pos.le (mul_nonneg hx_pos.le hr0))
      have hK2 : 0 ≤ x ^ 2 * (2 * constRho013 - twoTargetK (1 / x) r) :=
        mul_nonneg (sq_nonneg x)
          (sub_nonneg.mpr (twoTargetK_le_two_mul_rho (one_div_nonneg.mpr hx_pos.le) hr0))
      linarith
    · rw [max_eq_right (sub_nonpos.mpr hQ_le), mul_zero, sub_zero]
      exact splitGamma_nonneg_of_le hx_pos hx_le hr0 hr1

/-- Equality witness for `splitCorrectionV_add_sum_sq_mul_K_le` at
`p = ![42 / 61, 12 / 61, 7 / 61]`. -/
theorem one_three_way_split_equality_witness :
    let p : Fin 3 → ℝ := ![42 / 61, 12 / 61, 7 / 61]
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      splitCorrectionV p +
          (p 0 ^ 2 * twoTargetK (p 1 / p 0) (p 2 / p 0) +
            p 1 ^ 2 * twoTargetK (p 0 / p 1) (p 2 / p 1) +
            p 2 ^ 2 * twoTargetK (p 0 / p 2) (p 1 / p 2)) =
        constC013 * (1 - ∑ i, p i ^ 2) := by
  intro p
  have hp0 : p 0 = 42 / 61 := rfl; have hp1 : p 1 = 12 / 61 := rfl; have hp2 : p 2 = 7 / 61 := rfl
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [hp0, hp1, hp2],
    by rw [Fin.sum_univ_three, hp0, hp1, hp2]; norm_num, ?_⟩
  have hV : splitCorrectionV p = 0 := by
    rw [splitCorrectionV_def, Fin.sum_univ_three, hp0, hp1, hp2, constC013_def]; norm_num
  have hK0 : twoTargetK (p 1 / p 0) (p 2 / p 0) = 11 / 49 + 7 / 48 - 2 * constEta013 := by
    rw [show p 1 / p 0 = 2 / 7 by rw [hp1, hp0]; norm_num,
      show p 2 / p 0 = 1 / 6 by rw [hp2, hp0]; norm_num, twoTargetK_def,
      equalSplitF_of_le (by norm_num) (by norm_num), equalSplitF_of_le (by norm_num) (by norm_num),
      splitBeta_of_le (by norm_num), splitBeta_of_le (by norm_num)]
    norm_num; ring
  have hK1 : twoTargetK (p 0 / p 1) (p 2 / p 1) = 1 / 3 + 21 / 64 - 2 * constEta013 := by
    rw [show p 0 / p 1 = 7 / 2 by rw [hp0, hp1]; norm_num,
      show p 2 / p 1 = 7 / 12 by rw [hp2, hp1]; norm_num, twoTargetK_def,
      equalSplitF_of_gt (by norm_num), equalSplitF_of_le (by norm_num) (by norm_num),
      splitBeta_of_gt (by norm_num), splitBeta_of_gt (by norm_num)]
    norm_num; ring
  have hK2 : twoTargetK (p 0 / p 2) (p 1 / p 2) = 2 / 3 - 2 * constEta013 := by
    rw [show p 0 / p 2 = 6 by rw [hp0, hp2]; norm_num,
      show p 1 / p 2 = 12 / 7 by rw [hp1, hp2]; norm_num, twoTargetK_def,
      equalSplitF_of_gt (by norm_num), equalSplitF_of_gt (by norm_num),
      splitBeta_of_gt (by norm_num), splitBeta_of_gt (by norm_num)]
    norm_num; ring
  rw [hV, hK0, hK1, hK2, Fin.sum_univ_three, hp0, hp1, hp2, constC013_def, constEta013_def]
  norm_num

end OneThreeWaySplit

/-! ### 4. Main bound `47 / 122` for `{0, 1, 3}` (Theorem 1.4) -/

section Theorem14

private def modThreePart (A : Finset ℤ) (i : Fin 3) : Finset ℤ :=
  A.filter fun x ↦ x % 3 = (i : ℤ)

private def modThreeQuot (A : Finset ℤ) (i : Fin 3) : Finset ℤ :=
  (modThreePart A i).image fun x ↦ (x - (i : ℤ)) / 3

private noncomputable def resFreq (A : Finset ℤ) (i : Fin 3) : ℝ :=
  ((modThreePart A i).card : ℝ) / (A.card : ℝ)

private lemma fin3_bounds (i : Fin 3) : (0 : ℤ) ≤ (i : ℤ) ∧ (i : ℤ) < 3 :=
  ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr i.isLt⟩

private lemma eq_of_sub_div_three_eq {a b i : ℤ}
    (ha : a % 3 = i) (hb : b % 3 = i) (h : (a - i) / 3 = (b - i) / 3) : a = b := by
  have hi0 : 0 ≤ i := ha ▸ Int.emod_nonneg a (by decide)
  have hi3 : i < 3 := ha ▸ Int.emod_lt_of_pos a (by decide)
  omega

private lemma mem_modThreePart {A : Finset ℤ} {i : Fin 3} {x : ℤ} :
    x ∈ modThreePart A i ↔ x ∈ A ∧ x % 3 = (i : ℤ) := by
  simp only [modThreePart, Finset.mem_filter]

private lemma mem_modThreeQuot {A : Finset ℤ} {i : Fin 3} {u : ℤ} :
    u ∈ modThreeQuot A i ↔ 3 * u + (i : ℤ) ∈ A := by
  have hi := fin3_bounds i
  simp only [modThreeQuot, Finset.mem_image, mem_modThreePart]
  exact ⟨by rintro ⟨x, ⟨hxA, hxm⟩, rfl⟩; rwa [show 3 * ((x - (i : ℤ)) / 3) + (i : ℤ) = x by omega],
    fun hmem ↦ ⟨3 * u + (i : ℤ), ⟨hmem, by omega⟩, by omega⟩⟩

private lemma card_modThreeQuot (A : Finset ℤ) (i : Fin 3) :
    (modThreeQuot A i).card = (modThreePart A i).card := by
  rw [modThreeQuot, Finset.card_image_of_injOn]
  intro x hx y hy heq
  rw [Finset.mem_coe, mem_modThreePart] at hx hy
  exact eq_of_sub_div_three_eq hx.2 hy.2 heq

private lemma sum_card_modThreePart (A : Finset ℤ) :
    ∑ i : Fin 3, (modThreePart A i).card = A.card := by
  have h1 : ∀ i : Fin 3, (modThreePart A i).card = ∑ x ∈ A, if x % 3 = (i : ℤ) then 1 else 0 :=
    fun i ↦ by rw [modThreePart, Finset.card_filter]
  simp_rw [h1]; rw [Finset.sum_comm]
  have h2 : ∀ x ∈ A, (∑ i : Fin 3, if x % 3 = (i : ℤ) then (1 : ℕ) else 0) = 1 := fun x _ ↦ by
    rw [Fin.sum_univ_three]
    have hm : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases hm with h | h | h <;> simp [h]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_one]

private lemma resFreq_nonneg (A : Finset ℤ) (i : Fin 3) : 0 ≤ resFreq A i := by
  dsimp only [resFreq]; positivity

private lemma sum_resFreq {A : Finset ℤ} (hA : A.Nonempty) : ∑ i : Fin 3, resFreq A i = 1 := by
  simp_rw [resFreq, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, sum_card_modThreePart,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hA.card_pos.ne')]

private lemma dvd_transfer_modThreeQuot {A : Finset ℤ} {T : ℕ}
    (hT : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ (3 ^ (T + 1) : ℤ) ∣ (x - y)) (i : Fin 3) :
    ∀ u ∈ modThreeQuot A i, ∀ v ∈ modThreeQuot A i, u ≠ v → ¬ (3 ^ T : ℤ) ∣ (u - v) := by
  rintro u hu v hv huv ⟨k, hk⟩
  rw [mem_modThreeQuot] at hu hv
  exact hT (3 * u + (i : ℤ)) hu (3 * v + (i : ℤ)) hv (by omega) ⟨k, by rw [pow_succ']; linarith⟩

private lemma fin3_add_sub_val (r i j : Fin 3) :
    ((r + (j - i) : Fin 3) : ℤ) = ((r : ℤ) + (j : ℤ) - (i : ℤ)) % 3 := by
  fin_cases r <;> fin_cases i <;> fin_cases j <;> decide

private lemma sum_threeSetPhi_shift (x : Fin 3 → ℝ) (w : ℝ) {h : Fin 3} (hh : h ≠ 0) :
    ∑ r : Fin 3, Real.threeSetPhi (x r) (x (r + h)) w = threeClassJ x w := by
  fin_cases h
  · exact absurd rfl hh
  · rw [Fin.sum_univ_three, threeClassJ_def]
    change Real.threeSetPhi (x 0) (x 1) w + Real.threeSetPhi (x 1) (x 2) w +
        Real.threeSetPhi (x 2) (x 0) w = _
    rw [Real.threeSetPhi_comm₁₂ (x 2) (x 0) w]; ring
  · rw [Fin.sum_univ_three, threeClassJ_def]
    change Real.threeSetPhi (x 0) (x 2) w + Real.threeSetPhi (x 1) (x 0) w +
        Real.threeSetPhi (x 2) (x 1) w = _
    rw [Real.threeSetPhi_comm₁₂ (x 1) (x 0) w, Real.threeSetPhi_comm₁₂ (x 2) (x 1) w]; ring

private def linearSol013 (A : Finset ℤ) : Finset (ℤ × ℤ × ℤ) :=
  (A ×ˢ A ×ˢ A).filter fun t ↦ 2 * t.1 + t.2.2 = 3 * t.2.1 ∧ ¬(t.1 = t.2.1 ∧ t.2.1 = t.2.2)

private lemma card_same_modThree_eq (A : Finset ℤ) (i : Fin 3) :
    ((linearSol013 A).filter fun t ↦ t.1 % 3 = (i : ℤ) ∧ t.2.1 % 3 = (i : ℤ)).card =
      copyCount 1 3 (modThreeQuot A i) := by
  rw [copyCount_one_three_eq_card]
  have hi := fin3_bounds i
  refine Finset.card_bij
      (fun t _ ↦ ((t.1 - (i : ℤ)) / 3, (t.2.1 - (i : ℤ)) / 3, (t.2.2 - (i : ℤ)) / 3)) ?_ ?_ ?_
  · rintro ⟨x, y, z⟩ ht
    simp only [linearSol013, Finset.mem_filter, Finset.mem_product] at ht ⊢
    rcases ht with ⟨⟨⟨hxA, hyA, hzA⟩, heq, hne⟩, hxm, hym⟩
    have hzm : z % 3 = (i : ℤ) := by omega
    refine ⟨⟨mem_modThreeQuot.mpr (by rwa [show 3 * ((x - (i : ℤ)) / 3) + (i : ℤ) = x by omega]),
        mem_modThreeQuot.mpr (by rwa [show 3 * ((y - (i : ℤ)) / 3) + (i : ℤ) = y by omega]),
        mem_modThreeQuot.mpr (by rwa [show 3 * ((z - (i : ℤ)) / 3) + (i : ℤ) = z by omega])⟩,
      by omega, fun ⟨h1, h2⟩ ↦ hne ⟨by omega, by omega⟩⟩
  · rintro ⟨x₁, y₁, z₁⟩ ht₁ ⟨x₂, y₂, z₂⟩ ht₂ heq
    simp only [linearSol013, Finset.mem_filter, Finset.mem_product] at ht₁ ht₂
    rcases ht₁ with ⟨⟨_, heq1, _⟩, hxm1, hym1⟩; rcases ht₂ with ⟨⟨_, heq2, _⟩, hxm2, hym2⟩
    dsimp only at heq1 heq2 heq
    rcases Prod.mk.inj heq with ⟨hxq, hrest⟩; rcases Prod.mk.inj hrest with ⟨hyq, hzq⟩
    have hzm1 : z₁ % 3 = (i : ℤ) := by
      have : 2 * x₁ + z₁ = 3 * y₁ := heq1
      omega
    have hzm2 : z₂ % 3 = (i : ℤ) := by
      have : 2 * x₂ + z₂ = 3 * y₂ := heq2
      omega
    exact Prod.ext (eq_of_sub_div_three_eq hxm1 hxm2 hxq)
      (Prod.ext (eq_of_sub_div_three_eq hym1 hym2 hyq) (eq_of_sub_div_three_eq hzm1 hzm2 hzq))
  · rintro ⟨u, v, w⟩ hu
    simp only [linearSol013, Finset.mem_filter, Finset.mem_product, mem_modThreeQuot] at hu ⊢
    rcases hu with ⟨⟨huA, hvA, hwA⟩, heq, hne⟩
    refine ⟨(3 * u + (i : ℤ), 3 * v + (i : ℤ), 3 * w + (i : ℤ)), ?_, ?_⟩
    · dsimp only
      exact ⟨⟨⟨huA, hvA, hwA⟩, by omega, fun ⟨h1, h2⟩ ↦ hne ⟨by omega, by omega⟩⟩,
        by omega, by omega⟩
    · simp only [add_sub_cancel_right,
        Int.mul_ediv_cancel_left _ (by decide : (3 : ℤ) ≠ 0)]

private lemma card_diff_modThree_le (A : Finset ℤ) (i j r : Fin 3) :
    (((linearSol013 A).filter fun t ↦
        t.1 % 3 = (i : ℤ) ∧ t.2.1 % 3 = (j : ℤ) ∧ ((t.1 - (i : ℤ)) / 3) % 3 = (r : ℤ)).card : ℝ) ≤
      Real.threeSetPhi ((modThreePart (modThreeQuot A i) r).card : ℝ)
        ((modThreePart (modThreeQuot A i) (r + (j - i))).card : ℝ)
        ((modThreeQuot A j).card : ℝ) + 1 / 4 := by
  set s : Fin 3 := r + (j - i)
  have hi := fin3_bounds i; have hj := fin3_bounds j; have hr := fin3_bounds r
  have hs_mod : (s : ℤ) = ((r : ℤ) + (j : ℤ) - (i : ℤ)) % 3 := fin3_add_sub_val r i j
  have hcard_le :
      ((linearSol013 A).filter fun t ↦
        t.1 % 3 = (i : ℤ) ∧ t.2.1 % 3 = (j : ℤ) ∧ ((t.1 - (i : ℤ)) / 3) % 3 = (r : ℤ)).card ≤
      ((modThreePart (modThreeQuot A i) r ×ˢ modThreeQuot A j ×ˢ
          modThreePart (modThreeQuot A i) s).filter fun p ↦
        2 * p.1 + (-3) * p.2.1 + 1 * p.2.2 = (j : ℤ) - (i : ℤ)).card := by
    refine Finset.card_le_card_of_injOn
      (fun t ↦ ((t.1 - (i : ℤ)) / 3, (t.2.1 - (j : ℤ)) / 3, (t.2.2 - (i : ℤ)) / 3)) ?_ ?_
    · rintro ⟨x, y, z⟩ ht
      simp only [linearSol013, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at ht ⊢
      rcases ht with ⟨⟨⟨hxA, hyA, hzA⟩, heq, _⟩, hxm, hym, hrm⟩
      have hzm : z % 3 = (i : ℤ) := by omega
      have hzs : ((z - (i : ℤ)) / 3) % 3 = (s : ℤ) := by rw [hs_mod]; omega
      refine ⟨⟨mem_modThreePart.mpr ⟨mem_modThreeQuot.mpr (by
          rwa [show 3 * ((x - (i : ℤ)) / 3) + (i : ℤ) = x by omega]), hrm⟩,
        mem_modThreeQuot.mpr (by rwa [show 3 * ((y - (j : ℤ)) / 3) + (j : ℤ) = y by omega]),
        mem_modThreePart.mpr ⟨mem_modThreeQuot.mpr (by
          rwa [show 3 * ((z - (i : ℤ)) / 3) + (i : ℤ) = z by omega]), hzs⟩⟩, by omega⟩
    · rintro ⟨x₁, y₁, z₁⟩ ht₁ ⟨x₂, y₂, z₂⟩ ht₂ heq
      simp only [linearSol013, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at ht₁ ht₂
      rcases ht₁ with ⟨⟨_, heq1, _⟩, hxm1, hym1, _⟩
      rcases ht₂ with ⟨⟨_, heq2, _⟩, hxm2, hym2, _⟩
      dsimp only at heq1 heq2 heq
      rcases Prod.mk.inj heq with ⟨hxq, hrest⟩; rcases Prod.mk.inj hrest with ⟨hyq, hzq⟩
      have hzm1 : z₁ % 3 = (i : ℤ) := by
        have : 2 * x₁ + z₁ = 3 * y₁ := heq1
        omega
      have hzm2 : z₂ % 3 = (i : ℤ) := by
        have : 2 * x₂ + z₂ = 3 * y₂ := heq2
        omega
      exact Prod.ext (eq_of_sub_div_three_eq hxm1 hxm2 hxq)
        (Prod.ext (eq_of_sub_div_three_eq hym1 hym2 hyq) (eq_of_sub_div_three_eq hzm1 hzm2 hzq))
  have hlin_le := Finset.card_threeSetLinear_le (modThreePart (modThreeQuot A i) r)
    (modThreeQuot A j) (modThreePart (modThreeQuot A i) s)
    (by decide : (2 : ℤ) ≠ 0) (by decide : (-3 : ℤ) ≠ 0) (by decide : (1 : ℤ) ≠ 0)
    ((j : ℤ) - (i : ℤ))
  rw [Real.threeSetPhi_comm₂₃] at hlin_le
  exact (Nat.cast_le.mpr hcard_le).trans hlin_le

private lemma copyCount_one_three_split_le (A : Finset ℤ) :
    (copyCount 1 3 A : ℝ) ≤
      ∑ i : Fin 3, (copyCount 1 3 (modThreeQuot A i) : ℝ) +
        ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
          threeClassJ (fun r ↦ ((modThreePart (modThreeQuot A i) r).card : ℝ))
            ((modThreeQuot A j).card : ℝ) + 9 / 2 := by
  set S := linearSol013 A
  have hS_eq : copyCount 1 3 A = S.card := copyCount_one_three_eq_card A
  let S_diff : Fin 3 → Fin 3 → Fin 3 → Finset (ℤ × ℤ × ℤ) := fun i j r ↦
    S.filter fun t ↦ t.1 % 3 = (i : ℤ) ∧ t.2.1 % 3 = (j : ℤ) ∧ ((t.1 - (i : ℤ)) / 3) % 3 = (r : ℤ)
  have hS_part :
      S.card =
        ∑ i : Fin 3, (S.filter fun t ↦ t.1 % 3 = (i : ℤ) ∧ t.2.1 % 3 = (i : ℤ)).card +
          ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, ∑ r : Fin 3, (S_diff i j r).card := by
    simp only [S_diff, Finset.card_filter]
    have hpoint : ∀ t ∈ S,
        (1 : ℕ) =
          (∑ i : Fin 3, if t.1 % 3 = (i : ℤ) ∧ t.2.1 % 3 = (i : ℤ) then 1 else 0) +
            ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, ∑ r : Fin 3,
              if t.1 % 3 = (i : ℤ) ∧ t.2.1 % 3 = (j : ℤ) ∧
                  ((t.1 - (i : ℤ)) / 3) % 3 = (r : ℤ) then 1 else 0 := fun t _ ↦ by
      have h1 : ∀ i : Fin 3,
          (∑ j ∈ Finset.univ.erase i, ∑ r : Fin 3,
            if t.1 % 3 = (i : ℤ) ∧ t.2.1 % 3 = (j : ℤ) ∧
                ((t.1 - (i : ℤ)) / 3) % 3 = (r : ℤ) then (1 : ℕ) else 0) =
            ∑ j ∈ Finset.univ.erase i,
              if t.1 % 3 = (i : ℤ) ∧ t.2.1 % 3 = (j : ℤ) then 1 else 0 := fun i ↦ by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hij : t.1 % 3 = (i : ℤ) ∧ t.2.1 % 3 = (j : ℤ)
        · simp only [hij, true_and, Fin.sum_univ_three]
          have hm : ((t.1 - (i : ℤ)) / 3) % 3 = 0 ∨ ((t.1 - (i : ℤ)) / 3) % 3 = 1 ∨
              ((t.1 - (i : ℤ)) / 3) % 3 = 2 := by omega
          rcases hm with h | h | h <;> simp [h]
        · have hz1 : ∀ r : Fin 3, (if t.1 % 3 = (i : ℤ) ∧ t.2.1 % 3 = (j : ℤ) ∧
              ((t.1 - (i : ℤ)) / 3) % 3 = (r : ℤ) then (1 : ℕ) else 0) = 0 := fun r ↦
            ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ hij
          have hz2 : (if t.1 % 3 = (i : ℤ) ∧ t.2.1 % 3 = (j : ℤ) then (1 : ℕ) else 0) = 0 :=
            ite_eq_right_iff.mpr fun h ↦ absurd h hij
          simp [hz1, hz2]
      simp_rw [h1, ← Finset.sum_add_distrib]
      have h2 : ∀ i : Fin 3,
          ((if t.1 % 3 = (i : ℤ) ∧ t.2.1 % 3 = (i : ℤ) then 1 else 0) +
            ∑ j ∈ Finset.univ.erase i, if t.1 % 3 = (i : ℤ) ∧ t.2.1 % 3 = (j : ℤ) then 1 else 0) =
            ∑ j : Fin 3, if t.1 % 3 = (i : ℤ) ∧ t.2.1 % 3 = (j : ℤ) then 1 else 0 := fun i ↦
        Finset.add_sum_erase (s := (Finset.univ : Finset (Fin 3)))
          (fun j ↦ if t.1 % 3 = (i : ℤ) ∧ t.2.1 % 3 = (j : ℤ) then 1 else 0) (Finset.mem_univ i)
      simp_rw [h2, Fin.sum_univ_three]
      have hm1 : t.1 % 3 = 0 ∨ t.1 % 3 = 1 ∨ t.1 % 3 = 2 := by omega
      have hm2 : t.2.1 % 3 = 0 ∨ t.2.1 % 3 = 1 ∨ t.2.1 % 3 = 2 := by omega
      rcases hm1 with a | a | a <;> rcases hm2 with b | b | b <;> simp [a, b]
    calc S.card = ∑ _t ∈ S, (1 : ℕ) := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ t ∈ S, _ := Finset.sum_congr rfl hpoint
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]; congr 1
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
  rw [hS_eq, hS_part, Nat.cast_add, Nat.cast_sum]; dsimp only [S]; simp_rw [card_same_modThree_eq A]
  have hconst : (∑ i : Fin 3, ∑ _j ∈ Finset.univ.erase i, ∑ _r : Fin 3, (1 / 4 : ℝ)) = 9 / 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Finset.card_erase_of_mem (Finset.mem_univ _), nsmul_eq_mul]; norm_num
  have hsum_diff :
      ((∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, ∑ r : Fin 3, (S_diff i j r).card : ℕ) : ℝ) ≤
        ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
          threeClassJ (fun r ↦ ((modThreePart (modThreeQuot A i) r).card : ℝ))
            ((modThreeQuot A j).card : ℝ) + 9 / 2 := by
    rw [← hconst, ← Finset.sum_add_distrib]; push_cast
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [← sum_threeSetPhi_shift _ _ (sub_ne_zero.mpr (Finset.ne_of_mem_erase hj)),
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun r _ ↦ card_diff_modThree_le A i j r
  linarith

private lemma node_combine_K_le {A : Finset ℤ} (hA : A.Nonempty) (i j₁ j₂ : Fin 3) :
    threeClassJ (fun r ↦ ((modThreePart (modThreeQuot A i) r).card : ℝ))
        ((modThreeQuot A j₁).card : ℝ) +
      threeClassJ (fun r ↦ ((modThreePart (modThreeQuot A i) r).card : ℝ))
        ((modThreeQuot A j₂).card : ℝ) -
      ((modThreeQuot A i).card : ℝ) ^ 2 * splitCorrectionV (resFreq (modThreeQuot A i)) ≤
    (A.card : ℝ) ^ 2 *
      (resFreq A i ^ 2 * twoTargetK (resFreq A j₁ / resFreq A i) (resFreq A j₂ / resFreq A i)) := by
  by_cases hi_empty : (modThreeQuot A i).card = 0
  · have hpart_zero : ∀ r : Fin 3, (modThreePart (modThreeQuot A i) r).card = 0 := fun r ↦ by
      have hle := sum_card_modThreePart (modThreeQuot A i); rw [hi_empty] at hle
      exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ r)).trans hle.le)
    have hJ0 : ∀ {w : ℝ}, 0 ≤ w →
        threeClassJ (fun r ↦ ((modThreePart (modThreeQuot A i) r).card : ℝ)) w = 0 :=
      fun {w} hw ↦ by
        simp only [hpart_zero, Nat.cast_zero, threeClassJ_def]
        rw [Real.threeSetPhi_eq_mul_of_add_le le_rfl le_rfl (by linarith)]; ring
    have hres_i : resFreq A i = 0 := by
      rw [resFreq, ← card_modThreeQuot, hi_empty, Nat.cast_zero, zero_div]
    rw [hJ0 (Nat.cast_nonneg _), hJ0 (Nat.cast_nonneg _), hi_empty, hres_i]; norm_num
  · have hi_pos_nat : 0 < (modThreeQuot A i).card := Nat.pos_of_ne_zero hi_empty
    have hi_ne : (modThreeQuot A i).Nonempty := Finset.card_pos.mp hi_pos_nat
    set a : ℝ := ((modThreeQuot A i).card : ℝ)
    have ha_pos : 0 < a := Nat.cast_pos.mpr hi_pos_nat
    have hN_pos : 0 < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
    have hres_i : resFreq A i = a / (A.card : ℝ) := by rw [resFreq, ← card_modThreeQuot]
    have ha_eq_mul : a = (A.card : ℝ) * resFreq A i := by
      rw [hres_i, mul_div_cancel₀ _ hN_pos.ne']
    have hdiv_eq : ∀ j : Fin 3, resFreq A j / resFreq A i = ((modThreeQuot A j).card : ℝ) / a :=
      fun j ↦ by
        rw [resFreq, resFreq, ← card_modThreeQuot A j, ← card_modThreeQuot A i,
          div_div_div_cancel_right₀ hN_pos.ne']
    have hscale : ∀ j : Fin 3,
        threeClassJ (fun r ↦ ((modThreePart (modThreeQuot A i) r).card : ℝ))
            ((modThreeQuot A j).card : ℝ) =
          a ^ 2 * threeClassJ (resFreq (modThreeQuot A i)) (resFreq A j / resFreq A i) :=
      fun j ↦ by
        have h1 : (fun r ↦ ((modThreePart (modThreeQuot A i) r).card : ℝ)) =
            fun r ↦ a * resFreq (modThreeQuot A i) r := by
          ext r; rw [resFreq, mul_div_cancel₀ _ ha_pos.ne']
        have h2 : ((modThreeQuot A j).card : ℝ) = a * (resFreq A j / resFreq A i) := by
          rw [hdiv_eq j, mul_div_cancel₀ _ ha_pos.ne']
        rw [h1, h2]
        exact threeClassJ_scale ha_pos.le (resFreq_nonneg (modThreeQuot A i))
          (div_nonneg (resFreq_nonneg A j) (resFreq_nonneg A i))
    rw [hscale j₁, hscale j₂]
    have hK_le := threeClassJ_add_sub_V_le_twoTargetK (resFreq_nonneg (modThreeQuot A i))
      (sum_resFreq hi_ne) (div_nonneg (resFreq_nonneg A j₁) (resFreq_nonneg A i))
      (div_nonneg (resFreq_nonneg A j₂) (resFreq_nonneg A i))
    have hmul := mul_le_mul_of_nonneg_left hK_le (sq_nonneg a)
    have hrhs_eq : a ^ 2 * twoTargetK (resFreq A j₁ / resFreq A i) (resFreq A j₂ / resFreq A i) =
        (A.card : ℝ) ^ 2 * (resFreq A i ^ 2 *
          twoTargetK (resFreq A j₁ / resFreq A i) (resFreq A j₂ / resFreq A i)) := by
      rw [ha_eq_mul]; ring
    linarith

private lemma splitCorrectionV_singleton_resFreq (x₀ : ℤ) :
    splitCorrectionV (resFreq {x₀}) = 0 := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 3, x₀ % 3 = (i₀ : ℤ) :=
    ⟨⟨(x₀ % 3).toNat, by omega⟩, by dsimp; omega⟩
  have hpart : ∀ i : Fin 3, (modThreePart {x₀} i).card = if i = i₀ then 1 else 0 := fun i ↦ by
    rw [modThreePart]; split_ifs with heq
    · subst heq; rw [Finset.filter_true_of_mem (by simp [hi₀]), Finset.card_singleton]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y hy hmod; rw [Finset.mem_singleton] at hy; subst hy; exact heq (Fin.ext (by omega))
  have hsum1 : ∑ i : Fin 3, resFreq {x₀} i ^ 2 = 1 := by
    rw [Fin.sum_univ_three]
    simp only [resFreq, Finset.card_singleton, Nat.cast_one, div_one, hpart]
    fin_cases i₀ <;> norm_num
  rw [splitCorrectionV_def, hsum1, constC013_def]; norm_num

private lemma copyCount_one_three_unique_class {A : Finset ℤ} (hA : A.Nonempty) (i₀ : Fin 3)
    (hother : ∀ j : Fin 3, j ≠ i₀ → modThreeQuot A j = ∅) :
    (modThreeQuot A i₀).Nonempty ∧ copyCount 1 3 A = copyCount 1 3 (modThreeQuot A i₀) ∧
      (modThreeQuot A i₀).card = A.card ∧ splitCorrectionV (resFreq A) = 0 := by
  have hcard_eq : (modThreeQuot A i₀).card = A.card := by
    rw [card_modThreeQuot, ← sum_card_modThreePart A, Finset.sum_eq_single i₀]
    · intro j _ hj; rw [← card_modThreeQuot, hother j hj, Finset.card_empty]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have hne : (modThreeQuot A i₀).Nonempty := Finset.card_pos.mp (hcard_eq ▸ hA.card_pos)
  have hA_eq : A = ((modThreeQuot A i₀).image (3 * ·)).image (· + (i₀ : ℤ)) := by
    ext x; rw [Finset.mem_image]; constructor
    · intro hx
      let j : Fin 3 := ⟨(x % 3).toNat, by omega⟩
      have hu_mem : (x - (j : ℤ)) / 3 ∈ modThreeQuot A j := by
        rw [mem_modThreeQuot]
        rwa [show 3 * ((x - (j : ℤ)) / 3) + (j : ℤ) = x by dsimp only [j]; omega]
      have hj_eq : j = i₀ := by
        by_contra hj
        exact Finset.notMem_empty _ (hother j hj ▸ hu_mem)
      refine ⟨3 * ((x - (i₀ : ℤ)) / 3), Finset.mem_image_of_mem _ (hj_eq ▸ hu_mem), ?_⟩
      have hi₀_val : (i₀ : ℤ) = x % 3 := by rw [← hj_eq]; dsimp only [j]; omega
      omega
    · rintro ⟨y, hy, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩; exact mem_modThreeQuot.mp hu
  have hcc_eq : copyCount 1 3 A = copyCount 1 3 (modThreeQuot A i₀) := by
    nth_rw 1 [hA_eq]
    rw [copyCount_translate, copyCount_mul_ne_zero (by decide) (by decide) _ (by decide)]
  have hsum1 : ∑ i : Fin 3, resFreq A i ^ 2 = 1 := by
    have hpart : ∀ i : Fin 3, (modThreePart A i).card = if i = i₀ then A.card else 0 := fun i ↦ by
      split_ifs with heq
      · subst heq; rw [← card_modThreeQuot, hcard_eq]
      · rw [← card_modThreeQuot, hother i heq, Finset.card_empty]
    have hN_ne : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
    rw [Fin.sum_univ_three]; simp only [resFreq, hpart]; fin_cases i₀ <;> simp [hN_ne]
  exact ⟨hne, hcc_eq, hcard_eq, by rw [splitCorrectionV_def, hsum1, constC013_def]; norm_num⟩

private lemma copyCount_one_three_invariant_le :
    ∀ (T : ℕ) (A : Finset ℤ), A.Nonempty →
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ (3 ^ T : ℤ) ∣ (x - y)) →
      (copyCount 1 3 A : ℝ) + (A.card : ℝ) ^ 2 * splitCorrectionV (resFreq A) ≤
        constC013 * ((A.card : ℝ) ^ 2 - (A.card : ℝ)) + 9 / 2 * ((A.card : ℝ) - 1)
  | 0, A, hA, hT => by
    obtain ⟨x₀, hx₀⟩ := hA
    have hA_eq : A = {x₀} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hx₀, fun x hx ↦ by
      by_contra hne; exact hT x hx x₀ hx₀ hne (by simp)⟩
    subst hA_eq
    rw [copyCount_singleton (by decide) x₀, splitCorrectionV_singleton_resFreq,
      Finset.card_singleton]; norm_num
  | T + 1, A, hA, hT => by
    let active : Finset (Fin 3) := Finset.univ.filter fun i : Fin 3 ↦ (modThreeQuot A i).Nonempty
    have hactive_pos : 0 < active.card := by
      obtain ⟨x, hx⟩ := hA
      let i₀ : Fin 3 := ⟨(x % 3).toNat, by omega⟩
      have hu : (x - (i₀ : ℤ)) / 3 ∈ modThreeQuot A i₀ := by
        rw [mem_modThreeQuot]
        rwa [show 3 * ((x - (i₀ : ℤ)) / 3) + (i₀ : ℤ) = x by dsimp only [i₀]; omega]
      exact Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨_, hu⟩⟩⟩
    by_cases hactive_one : active.card = 1
    · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hactive_one
      have hother : ∀ j : Fin 3, j ≠ i₀ → modThreeQuot A j = ∅ := fun j hj ↦ by
        rw [← Finset.not_nonempty_iff_eq_empty]
        intro hne
        exact hj (Finset.mem_singleton.mp (hi₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
      obtain ⟨hne_i₀, hcc_eq, hcard_eq, hV0⟩ := copyCount_one_three_unique_class hA i₀ hother
      have hih := copyCount_one_three_invariant_le T (modThreeQuot A i₀) hne_i₀
        (dvd_transfer_modThreeQuot hT i₀)
      have hV_nonneg : 0 ≤ ((modThreeQuot A i₀).card : ℝ) ^ 2 *
          splitCorrectionV (resFreq (modThreeQuot A i₀)) := by
        rw [splitCorrectionV_def]; exact mul_nonneg (sq_nonneg _) (le_max_right _ _)
      rw [hcc_eq, hV0, mul_zero, add_zero, ← hcard_eq]; linarith
    · have hactive_two : 2 ≤ active.card := by omega
      have hsplit := copyCount_one_three_split_le A
      let c : Fin 3 → ℝ := fun i ↦ ((modThreeQuot A i).card : ℝ)
      let J : Fin 3 → Fin 3 → ℝ := fun i j ↦
        threeClassJ (fun r ↦ ((modThreePart (modThreeQuot A i) r).card : ℝ)) (c j)
      have hsum_erase : ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, J i j =
          (J 0 1 + J 0 2) + (J 1 0 + J 1 2) + (J 2 0 + J 2 1) := by
        rw [Fin.sum_univ_three, show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide,
          show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide,
          show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide]
        simp only [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
          Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2),
          Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
      have hn0 := node_combine_K_le hA 0 1 2; have hn1 := node_combine_K_le hA 1 0 2
      have hn2 := node_combine_K_le hA 2 0 1
      have hK_split := splitCorrectionV_add_sum_sq_mul_K_le (resFreq_nonneg A) (sum_resFreq hA)
      have hN2_K :
          (A.card : ℝ) ^ 2 * splitCorrectionV (resFreq A) +
              (∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, J i j) -
              ∑ i : Fin 3, c i ^ 2 * splitCorrectionV (resFreq (modThreeQuot A i)) ≤
            constC013 * ((A.card : ℝ) ^ 2 - ∑ i : Fin 3, c i ^ 2) := by
        rw [hsum_erase, Fin.sum_univ_three]
        have hmul := mul_le_mul_of_nonneg_left hK_split (sq_nonneg (A.card : ℝ))
        have hN_ne : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
        have hrhs_eq :
            (A.card : ℝ) ^ 2 * (constC013 * (1 - ∑ i : Fin 3, resFreq A i ^ 2)) =
              constC013 * ((A.card : ℝ) ^ 2 - ∑ i : Fin 3, c i ^ 2) := by
          simp_rw [resFreq, ← card_modThreeQuot, div_pow, div_eq_mul_inv]
          rw [← Finset.sum_mul, mul_left_comm ((A.card : ℝ) ^ 2), mul_sub, mul_one,
            mul_left_comm ((A.card : ℝ) ^ 2), mul_inv_cancel₀ (pow_ne_zero 2 hN_ne), mul_one]
        linarith
      have hchild_each : ∀ i : Fin 3,
          (copyCount 1 3 (modThreeQuot A i) : ℝ) +
              c i ^ 2 * splitCorrectionV (resFreq (modThreeQuot A i)) ≤
            constC013 * (c i ^ 2 - c i) + if i ∈ active then 9 / 2 * (c i - 1) else 0 :=
        fun i ↦ by
          split_ifs with hi
          · exact copyCount_one_three_invariant_le T (modThreeQuot A i)
              (Finset.mem_filter.mp hi).2 (dvd_transfer_modThreeQuot hT i)
          · have hi_empty : modThreeQuot A i = ∅ :=
              Finset.not_nonempty_iff_eq_empty.mp fun hne ↦
                hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
            simp only [c, hi_empty, copyCount_empty, Finset.card_empty, Nat.cast_zero]; norm_num
      have hchild_sum :
          ∑ i : Fin 3, (copyCount 1 3 (modThreeQuot A i) : ℝ) +
              ∑ i : Fin 3, c i ^ 2 * splitCorrectionV (resFreq (modThreeQuot A i)) ≤
            constC013 * (∑ i : Fin 3, c i ^ 2 - (A.card : ℝ)) +
              9 / 2 * ((A.card : ℝ) - (active.card : ℝ)) := by
        have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hchild_each i
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_ite_mem, Finset.univ_inter] at hsum_le
        have hsum_card : ∑ i : Fin 3, c i = (A.card : ℝ) := by
          simp_rw [c, card_modThreeQuot]; exact_mod_cast sum_card_modThreePart A
        have hsum_active : ∑ i ∈ active, c i = (A.card : ℝ) := by
          rw [← hsum_card]
          refine Finset.sum_subset (Finset.subset_univ active) fun i _ hi ↦ ?_
          have hi_empty : modThreeQuot A i = ∅ :=
            Finset.not_nonempty_iff_eq_empty.mp fun hne ↦
              hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          simp only [c, hi_empty, Finset.card_empty, Nat.cast_zero]
        rw [Finset.sum_sub_distrib, hsum_card, ← Finset.mul_sum, Finset.sum_sub_distrib,
          hsum_active, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum_le
        exact hsum_le
      have hactive_real : (2 : ℝ) ≤ (active.card : ℝ) := by exact_mod_cast hactive_two
      linarith

/-- Finite upper bound on `{0, 1, 3}` copies in any nonempty `A : Finset ℤ`:
`copyCount 1 3 A ≤ 47 / 122 * (A.card ^ 2 - A.card) + 9 / 2 * (A.card - 1)`. -/
theorem copyCount_one_three_le (A : Finset ℤ) (hA : A.Nonempty) :
    (copyCount 1 3 A : ℝ) ≤
      47 / 122 * ((A.card : ℝ) ^ 2 - A.card) + 9 / 2 * ((A.card : ℝ) - 1) := by
  set T : ℕ := (span A).toNat + 1
  have hT : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ (3 ^ T : ℤ) ∣ (x - y) := by
    rintro x hx y hy hne ⟨k, hk⟩
    have hdiff_ne : x - y ≠ 0 := sub_ne_zero.mpr hne
    have hk_ne : k ≠ 0 := fun h0 ↦ hdiff_ne (by rw [hk, h0, mul_zero])
    have hpow_le : 3 ^ T ≤ (x - y).natAbs := by
      have h1 : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk_ne
      have hmul : (x - y).natAbs = 3 ^ T * k.natAbs := by
        have h := congrArg Int.natAbs hk
        simpa only [Int.natAbs_mul, Int.natAbs_pow, show (3 : ℤ).natAbs = 3 from rfl] using h
      calc 3 ^ T = 3 ^ T * 1 := (mul_one _).symm
        _ ≤ 3 ^ T * k.natAbs := Nat.mul_le_mul_left _ h1
        _ = (x - y).natAbs := hmul.symm
    have hspan_le : (x - y).natAbs ≤ (span A).toNat := by
      have h1 := sub_le_span hy hx; have h2 := sub_le_span hx hy; have h0 := span_nonneg A; omega
    have hlt : (span A).toNat < 3 ^ T :=
      lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_self (by decide : 1 < 3))
    omega
  have hinv := copyCount_one_three_invariant_le T A hA hT
  have hV_nonneg : 0 ≤ (A.card : ℝ) ^ 2 * splitCorrectionV (resFreq A) := by
    rw [splitCorrectionV_def]; exact mul_nonneg (sq_nonneg _) (le_max_right _ _)
  rw [constC013_def] at hinv; linarith

/-- Asymptotic upper bound `copyDensity 1 3 ≤ 47 / 122`. -/
theorem copyDensity_one_three_le : copyDensity 1 3 ≤ 47 / 122 := by
  refine copyDensity_le_of_quad_bound (a := 1) (b := 3) (by decide) (by decide)
    (c := 47 / 122) (L := 9 / 2) fun A hA ↦ ?_
  have h := copyCount_one_three_le A hA
  have hcard : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
  linarith

/-- Asymptotic density window `1 / 3 ≤ copyDensity 1 3 ≤ 47 / 122`. -/
theorem one_third_le_copyDensity_one_three_le :
    1 / 3 ≤ copyDensity 1 3 ∧ copyDensity 1 3 ≤ 47 / 122 :=
  ⟨one_third_le_copyDensity_one_three, copyDensity_one_three_le⟩

end Theorem14

end Papers.arxiv_2609_02308
