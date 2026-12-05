module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tian Zhang, Ashwin Padaki, Jiaming Liang,
   Zack Ives, Erik Waingarten, "Prune, Don't Rebuild: Efficiently Tuning $α$-Reachable Graphs
   for Nearest Neighbor Search", arXiv:2602.08097, https://arxiv.org/abs/2602.08097. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2602_08097.SortedGeneral

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.2 (Euclidean) and Appendix A: SDP Duality and Sorted Euclidean Reachability

This module formalizes the Euclidean half of Section 3.2 and Appendix A of *Prune, Don't Rebuild:
Efficiently Tuning α-Reachable Graphs for Nearest Neighbor Search* (`arXiv:2602.08097`):

* `betaEuc`: the Euclidean optimum
  `(1 / α₁) * √(1 - 1 / (4 * α₂^2)) + (1 / α₂) * √(1 - 1 / (4 * α₁^2))`, together with its
  trigonometric form `2 * sin (arcsin (1 / (2 * α₁)) + arcsin (1 / (2 * α₂)))` and strict
  comparison with the general-metric bound (`main.tex:252`).
* Lemma 3.8 (`lem:sorted-euclid-opt`, `main.tex:538-556`, Appendix A `main.tex:679-830`):
  - Upper bound (`euclidOpt_le_betaEuc`) via the exact sum-of-squares Lagrangian duality identity
    in any real `InnerProductSpace ℝ E`.
  - Attainment and exactness (`euclidOpt_isGreatest`) in `EuclideanSpace ℝ (Fin d)` for `2 ≤ d`.
  - Sharpness witnesses: dimension `d = 1` strictly fails to attain `betaEuc 2 2`
    (`euclidOpt_dim1_lt_betaEuc`), and omitting `‖x‖ ≤ ‖y‖` (as in the typo at `main.tex:418`)
    allows `‖x - z‖ = 1 > betaEuc 2 2` (`euclidOpt_without_norm_x_le_norm_y`).
* Theorem 3.2, Part 2 (`thm:sorted`, `main.tex:269-282`, repaired): for a **sorted**
  `α₁`-reachable graph `G` in any real inner product space, sorted `RP-Tuning` yields a sorted
  `1 / betaEuc α₁ α₂`-reachable graph `G'`, and this bound is exact in `EuclideanSpace ℝ (Fin d)`
  for `2 ≤ d`.
* Counterexample to the literal unsorted-input hypothesis of Theorem 3.2 Part 2
  (`main.tex:271, 280`): an explicit four-point Euclidean graph in `EuclideanSpace ℝ (Fin 2)` for
  `α₁ = α₂ = 2` where **every** sorted `RP-Tuning` output fails to be `1 / betaEuc 2 2`-reachable.
-/

public section

namespace Papers.arxiv_2602_08097

section BetaEucAlgebra

/-- The optimal Euclidean objective value from Lemma 3.8 (`main.tex:552-555`, `693-695`):
`β(α₁, α₂) = (1 / α₁) * √(1 - 1 / (4 * α₂^2)) + (1 / α₂) * √(1 - 1 / (4 * α₁^2))`. -/
noncomputable def betaEuc (α₁ α₂ : ℝ) : ℝ :=
  (1 / α₁) * Real.sqrt (1 - 1 / (4 * α₂ ^ 2)) +
    (1 / α₂) * Real.sqrt (1 - 1 / (4 * α₁ ^ 2))

/-- Trigonometric representation
`β(α₁, α₂) = 2 * sin (arcsin (1 / (2 * α₁)) + arcsin (1 / (2 * α₂)))` from Appendix A
(`main.tex:720`). -/
theorem betaEuc_eq_two_mul_sin {α₁ α₂ : ℝ} (hα₁ : 1 < α₁) (hα₂ : 1 < α₂) :
    betaEuc α₁ α₂ =
      2 * Real.sin (Real.arcsin (1 / (2 * α₁)) + Real.arcsin (1 / (2 * α₂))) := by
  have hα₁_pos : 0 < α₁ := by linarith
  have hα₂_pos : 0 < α₂ := by linarith
  have h1_le : 1 / (2 * α₁) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have h2_le : 1 / (2 * α₂) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have h1_ge : -1 ≤ 1 / (2 * α₁) := by
    have : 0 < 1 / (2 * α₁) := by positivity
    linarith
  have h2_ge : -1 ≤ 1 / (2 * α₂) := by
    have : 0 < 1 / (2 * α₂) := by positivity
    linarith
  rw [Real.sin_add, Real.sin_arcsin h1_ge h1_le, Real.sin_arcsin h2_ge h2_le,
    Real.cos_arcsin, Real.cos_arcsin]
  have hsq1 : (1 / (2 * α₁)) ^ 2 = 1 / (4 * α₁ ^ 2) := by ring
  have hsq2 : (1 / (2 * α₂)) ^ 2 = 1 / (4 * α₂ ^ 2) := by ring
  rw [hsq1, hsq2, betaEuc]
  ring

/-- `betaEuc α₁ α₂ > 0` for `α₁ > 1, α₂ > 1`. -/
theorem betaEuc_pos {α₁ α₂ : ℝ} (hα₁ : 1 < α₁) (hα₂ : 1 < α₂) : 0 < betaEuc α₁ α₂ := by
  have hα₁_pos : 0 < α₁ := by linarith
  have hα₂_pos : 0 < α₂ := by linarith
  have hrad1 : 0 < 1 - 1 / (4 * α₁ ^ 2) := by
    have : 1 / (4 * α₁ ^ 2) < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
    linarith
  have hrad2 : 0 < 1 - 1 / (4 * α₂ ^ 2) := by
    have : 1 / (4 * α₂ ^ 2) < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
    linarith
  unfold betaEuc
  positivity

/-- Strict improvement of the Euclidean bound over the general-metric bound (`main.tex:252`):
`betaEuc α₁ α₂ < 1 / α₁ + 1 / α₂` for `α₁ > 1, α₂ > 1`. -/
theorem betaEuc_lt_sum_inv {α₁ α₂ : ℝ} (hα₁ : 1 < α₁) (hα₂ : 1 < α₂) :
    betaEuc α₁ α₂ < 1 / α₁ + 1 / α₂ := by
  have hα₁_pos : 0 < α₁ := by linarith
  have hα₂_pos : 0 < α₂ := by linarith
  have hs1 : Real.sqrt (1 - 1 / (4 * α₁ ^ 2)) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    have : 0 < 1 / (4 * α₁ ^ 2) := by positivity
    linarith
  have hs2 : Real.sqrt (1 - 1 / (4 * α₂ ^ 2)) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    have : 0 < 1 / (4 * α₂ ^ 2) := by positivity
    linarith
  unfold betaEuc
  have h1 : (1 / α₁) * Real.sqrt (1 - 1 / (4 * α₂ ^ 2)) < 1 / α₁ := by
    calc (1 / α₁) * Real.sqrt (1 - 1 / (4 * α₂ ^ 2)) < (1 / α₁) * 1 :=
          mul_lt_mul_of_pos_left hs2 (by positivity)
      _ = 1 / α₁ := mul_one _
  have h2 : (1 / α₂) * Real.sqrt (1 - 1 / (4 * α₁ ^ 2)) < 1 / α₂ := by
    calc (1 / α₂) * Real.sqrt (1 - 1 / (4 * α₁ ^ 2)) < (1 / α₂) * 1 :=
          mul_lt_mul_of_pos_left hs1 (by positivity)
      _ = 1 / α₂ := mul_one _
  linarith

/-- Strict reachability improvement (`main.tex:252`):
`1 / (1 / α₁ + 1 / α₂) < 1 / betaEuc α₁ α₂` for `α₁ > 1, α₂ > 1`. -/
theorem sortedGeneralBound_lt_sortedEuclidBound {α₁ α₂ : ℝ} (hα₁ : 1 < α₁) (hα₂ : 1 < α₂) :
    1 / (1 / α₁ + 1 / α₂) < 1 / betaEuc α₁ α₂ :=
  one_div_lt_one_div_of_lt (betaEuc_pos hα₁ hα₂) (betaEuc_lt_sum_inv hα₁ hα₂)

/-- `1 / α₂ < betaEuc α₁ α₂` for `α₁ > 1, α₂ > 1`, so `1 / betaEuc α₁ α₂ < α₂`. -/
theorem inv_lt_betaEuc {α₁ α₂ : ℝ} (hα₁ : 1 < α₁) (hα₂ : 1 < α₂) :
    1 / α₂ < betaEuc α₁ α₂ := by
  have hα₁_pos : 0 < α₁ := by linarith
  have hα₂_pos : 0 < α₂ := by linarith
  have h1_lt : 1 / (2 * α₁) < 1 / 2 := by
    rw [one_div_lt_one_div (by positivity) (by norm_num)]
    linarith
  have h2_lt : 1 / (2 * α₂) < 1 / 2 := by
    rw [one_div_lt_one_div (by positivity) (by norm_num)]
    linarith
  have hpi6 : Real.arcsin (1 / 2) = Real.pi / 6 := by
    rw [← Real.sin_pi_div_six,
      Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  have hθ₁_pos : 0 < Real.arcsin (1 / (2 * α₁)) := Real.arcsin_pos.mpr (by positivity)
  have hθ₂_pos : 0 < Real.arcsin (1 / (2 * α₂)) := Real.arcsin_pos.mpr (by positivity)
  have hθ₁_lt : Real.arcsin (1 / (2 * α₁)) < Real.pi / 6 := by
    rw [← hpi6]
    exact Real.arcsin_lt_arcsin (by linarith [show (0 : ℝ) < 1 / (2 * α₁) by positivity])
      h1_lt (by norm_num)
  have hθ₂_lt : Real.arcsin (1 / (2 * α₂)) < Real.pi / 6 := by
    rw [← hpi6]
    exact Real.arcsin_lt_arcsin (by linarith [show (0 : ℝ) < 1 / (2 * α₂) by positivity])
      h2_lt (by norm_num)
  rw [betaEuc_eq_two_mul_sin hα₁ hα₂]
  have hsin_lt : Real.sin (Real.arcsin (1 / (2 * α₂))) <
      Real.sin (Real.arcsin (1 / (2 * α₁)) + Real.arcsin (1 / (2 * α₂))) := by
    apply Real.sin_lt_sin_of_lt_of_le_pi_div_two
    · linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
    · linarith
  have hsin2 : Real.sin (Real.arcsin (1 / (2 * α₂))) = 1 / (2 * α₂) :=
    Real.sin_arcsin (by linarith [show (0 : ℝ) < 1 / (2 * α₂) by positivity]) (by linarith)
  rw [hsin2] at hsin_lt
  have htwo : 2 * (1 / (2 * α₂)) = 1 / α₂ := by field_simp
  linarith

/-- Concrete evaluation `betaEuc 2 2 = √15 / 4`. -/
theorem betaEuc_two_two : betaEuc 2 2 = Real.sqrt 15 / 4 := by
  unfold betaEuc
  have h1 : (1 : ℝ) - 1 / (4 * (2 : ℝ) ^ 2) = 15 / 16 := by norm_num
  rw [h1, Real.sqrt_div (by norm_num), show Real.sqrt 16 = 4 by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  ring

end BetaEucAlgebra

section AppendixADuality

/-- Auxiliary inner-product expansion for `‖a • x + b • y + c • z‖ ^ 2` in any real inner product
space. -/
private theorem norm_linear_comb_three_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a b c : ℝ) (x y z : E) :
    ‖a • x + b • y + c • z‖ ^ 2 =
      a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖y‖ ^ 2 + c ^ 2 * ‖z‖ ^ 2 +
        2 * a * b * inner ℝ x y + 2 * a * c * inner ℝ x z + 2 * b * c * inner ℝ y z := by
  rw [norm_add_sq_real, norm_add_sq_real, inner_add_left,
    norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, sq_abs,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right]
  simp only [conj_trivial]
  ring

/-- Existence of the nonnegative Lagrangian multipliers and SOS scalars satisfying the Appendix A
coefficient-matching equations (`main.tex:720-808`). -/
private theorem euclid_duality_coeffs {α₁ α₂ : ℝ} (hα₁ : 1 < α₁) (hα₂ : 1 < α₂) :
    ∃ (lam₁ lam₂ lam₃ lam₄ lam₅ a b c : ℝ),
      0 ≤ lam₁ ∧ 0 ≤ lam₂ ∧ 0 ≤ lam₃ ∧ 0 ≤ lam₄ ∧ 0 ≤ lam₅ ∧
      lam₅ = betaEuc α₁ α₂ ^ 2 ∧
      -2 * a * b = 2 * lam₄ ∧
      -2 * b * c = 2 * lam₃ ∧
      a * c = 1 ∧
      1 - lam₁ - lam₄ = -a ^ 2 ∧
      lam₁ - lam₂ - lam₃ - lam₄ + lam₄ / α₂ ^ 2 = -b ^ 2 ∧
      1 + lam₂ - lam₃ + lam₃ / α₁ ^ 2 - lam₅ = -c ^ 2 := by
  have hα₁_pos : 0 < α₁ := by linarith
  have hα₂_pos : 0 < α₂ := by linarith
  let θ₁ : ℝ := Real.arcsin (1 / (2 * α₁))
  let θ₂ : ℝ := Real.arcsin (1 / (2 * α₂))
  have h1_pos : 0 < 1 / (2 * α₁) := by positivity
  have h2_pos : 0 < 1 / (2 * α₂) := by positivity
  have h1_lt : 1 / (2 * α₁) < 1 / 2 := by
    rw [one_div_lt_one_div (by positivity) (by norm_num)]
    linarith
  have h2_lt : 1 / (2 * α₂) < 1 / 2 := by
    rw [one_div_lt_one_div (by positivity) (by norm_num)]
    linarith
  have hpi6 : Real.arcsin (1 / 2) = Real.pi / 6 := by
    rw [← Real.sin_pi_div_six,
      Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  have hθ₁_pos : 0 < θ₁ := Real.arcsin_pos.mpr h1_pos
  have hθ₂_pos : 0 < θ₂ := Real.arcsin_pos.mpr h2_pos
  have hθ₁_lt : θ₁ < Real.pi / 6 := by
    rw [← hpi6]
    exact Real.arcsin_lt_arcsin (by linarith) h1_lt (by norm_num)
  have hθ₂_lt : θ₂ < Real.pi / 6 := by
    rw [← hpi6]
    exact Real.arcsin_lt_arcsin (by linarith) h2_lt (by norm_num)
  have hsin₁ : Real.sin θ₁ = 1 / (2 * α₁) := Real.sin_arcsin (by linarith) (by linarith)
  have hsin₂ : Real.sin θ₂ = 1 / (2 * α₂) := Real.sin_arcsin (by linarith) (by linarith)
  let h₁ : ℝ := Real.sin (2 * θ₁)
  let h₂ : ℝ := Real.sin (2 * θ₂)
  let h₁₂ : ℝ := Real.sin (2 * (θ₁ + θ₂))
  have hh₁_pos : 0 < h₁ :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hh₂_pos : 0 < h₂ :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hh₁₂_pos : 0 < h₁₂ :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hh₁₂_add : h₁₂ = h₁ * Real.cos (2 * θ₂) + h₂ * Real.cos (2 * θ₁) := by
    simp only [h₁₂, h₁, h₂, mul_add, Real.sin_add]
    ring
  have hh₁₂_le : h₁₂ ≤ h₁ + h₂ := by
    rw [hh₁₂_add]
    have c1 : Real.cos (2 * θ₁) ≤ 1 := Real.cos_le_one _
    have c2 : Real.cos (2 * θ₂) ≤ 1 := Real.cos_le_one _
    nlinarith
  have hinv_sq₁ : 1 / α₁ ^ 2 = 2 * (1 - Real.cos (2 * θ₁)) := by
    rw [Real.cos_two_mul', Real.cos_sq', hsin₁]
    field_simp
    ring
  have hinv_sq₂ : 1 / α₂ ^ 2 = 2 * (1 - Real.cos (2 * θ₂)) := by
    rw [Real.cos_two_mul', Real.cos_sq', hsin₂]
    field_simp
    ring
  have hβ_eq : betaEuc α₁ α₂ = 2 * Real.sin (θ₁ + θ₂) := betaEuc_eq_two_mul_sin hα₁ hα₂
  have hβ_sq : betaEuc α₁ α₂ ^ 2 = 2 - 2 * Real.cos (2 * (θ₁ + θ₂)) := by
    rw [hβ_eq, Real.cos_two_mul', Real.cos_sq']
    ring
  let lam₁ : ℝ := (h₁ + h₂ - h₁₂) / h₂
  let lam₂ : ℝ := (h₁ + h₂ - h₁₂) / h₁
  let lam₃ : ℝ := h₁₂ / h₁
  let lam₄ : ℝ := h₁₂ / h₂
  let lam₅ : ℝ := betaEuc α₁ α₂ ^ 2
  let a : ℝ := Real.sqrt (h₁ / h₂)
  let c : ℝ := Real.sqrt (h₂ / h₁)
  let b : ℝ := -h₁₂ / Real.sqrt (h₁ * h₂)
  have ha_sq : a ^ 2 = h₁ / h₂ := Real.sq_sqrt (by positivity)
  have hc_sq : c ^ 2 = h₂ / h₁ := Real.sq_sqrt (by positivity)
  have hb_sq : b ^ 2 = h₁₂ ^ 2 / (h₁ * h₂) := by
    simp only [b, div_pow, neg_sq]
    rw [Real.sq_sqrt (by positivity)]
  refine ⟨lam₁, lam₂, lam₃, lam₄, lam₅, a, b, c,
    div_nonneg (by linarith) hh₂_pos.le,
    div_nonneg (by linarith) hh₁_pos.le,
    div_nonneg hh₁₂_pos.le hh₁_pos.le,
    div_nonneg hh₁₂_pos.le hh₂_pos.le,
    sq_nonneg _, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : Real.sqrt (h₁ / h₂) = Real.sqrt h₁ / Real.sqrt h₂ := Real.sqrt_div hh₁_pos.le h₂
    have h2 : Real.sqrt (h₁ * h₂) = Real.sqrt h₁ * Real.sqrt h₂ := Real.sqrt_mul hh₁_pos.le h₂
    have hsh₁ : Real.sqrt h₁ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hh₁_pos)
    have hsh₂ : Real.sqrt h₂ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hh₂_pos)
    simp only [a, b, lam₄, h1, h2]
    field_simp
    rw [Real.sq_sqrt hh₂_pos.le]
  · have h1 : Real.sqrt (h₂ / h₁) = Real.sqrt h₂ / Real.sqrt h₁ := Real.sqrt_div hh₂_pos.le h₁
    have h2 : Real.sqrt (h₁ * h₂) = Real.sqrt h₁ * Real.sqrt h₂ := Real.sqrt_mul hh₁_pos.le h₂
    have hsh₁ : Real.sqrt h₁ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hh₁_pos)
    have hsh₂ : Real.sqrt h₂ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hh₂_pos)
    simp only [b, c, lam₃, h1, h2]
    field_simp
    rw [Real.sq_sqrt hh₁_pos.le]
  · simp only [a, c]
    rw [← Real.sqrt_mul (by positivity)]
    have hmul : (h₁ / h₂) * (h₂ / h₁) = 1 := by field_simp
    rw [hmul, Real.sqrt_one]
  · rw [ha_sq]
    simp only [lam₁, lam₄]
    field_simp
    ring
  · rw [hb_sq]
    have htrig : h₁ ^ 2 + h₁₂ ^ 2 - 2 * h₁ * h₁₂ * Real.cos (2 * θ₂) = h₂ ^ 2 := by
      have hsc1 : h₁ ^ 2 + Real.cos (2 * θ₁) ^ 2 = 1 := Real.sin_sq_add_cos_sq (2 * θ₁)
      have hsc2 : h₂ ^ 2 + Real.cos (2 * θ₂) ^ 2 = 1 := Real.sin_sq_add_cos_sq (2 * θ₂)
      have hsq : (h₁₂ - h₁ * Real.cos (2 * θ₂)) ^ 2 = (h₂ * Real.cos (2 * θ₁)) ^ 2 := by
        rw [hh₁₂_add]
        ring
      linear_combination hsq - h₁ ^ 2 * hsc2 + h₂ ^ 2 * hsc1
    have hmul_inv : lam₄ / α₂ ^ 2 = lam₄ * (1 / α₂ ^ 2) := by ring
    rw [hmul_inv, hinv_sq₂]
    simp only [lam₁, lam₂, lam₃, lam₄]
    have hh₁_ne : h₁ ≠ 0 := ne_of_gt hh₁_pos
    have hh₂_ne : h₂ ≠ 0 := ne_of_gt hh₂_pos
    field_simp
    linear_combination htrig
  · rw [hc_sq]
    have hmul_inv : lam₃ / α₁ ^ 2 = lam₃ * (1 / α₁ ^ 2) := by ring
    rw [hmul_inv, hinv_sq₁]
    have hcos_add : Real.cos (2 * (θ₁ + θ₂)) =
        Real.cos (2 * θ₁) * Real.cos (2 * θ₂) - h₁ * h₂ := by
      rw [mul_add, Real.cos_add]
    have hsc1 : h₁ ^ 2 + Real.cos (2 * θ₁) ^ 2 = 1 := Real.sin_sq_add_cos_sq (2 * θ₁)
    have hlam₅_eq : lam₅ = 2 - 2 * Real.cos (2 * (θ₁ + θ₂)) := hβ_sq
    simp only [lam₂, lam₃]
    rw [hlam₅_eq, hcos_add]
    have hh₁_ne : h₁ ≠ 0 := ne_of_gt hh₁_pos
    field_simp
    linear_combination -2 * Real.cos (2 * θ₁) * hh₁₂_add - 2 * h₂ * hsc1

/-- Appendix A (`main.tex:701-810`), Upper Bound of Lemma 3.8 (`lem:sorted-euclid-opt`):
in any real inner product space `E`, for any `α₁ > 1, α₂ > 1` and `x, y, z : E` satisfying
`‖y - z‖ ≤ ‖z‖ / α₁`, `‖x - y‖ ≤ ‖y‖ / α₂`, `‖x‖ ≤ ‖y‖ ≤ ‖z‖ ≤ 1`, we have
`‖x - z‖ ≤ betaEuc α₁ α₂`. -/
theorem euclidOpt_le_betaEuc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α₁ α₂ : ℝ} (hα₁ : 1 < α₁) (hα₂ : 1 < α₂)
    {x y z : E}
    (hyz : ‖y - z‖ ≤ ‖z‖ / α₁)
    (hxy : ‖x - y‖ ≤ ‖y‖ / α₂)
    (hxy_norm : ‖x‖ ≤ ‖y‖)
    (hyz_norm : ‖y‖ ≤ ‖z‖)
    (hz_norm : ‖z‖ ≤ 1) :
    ‖x - z‖ ≤ betaEuc α₁ α₂ := by
  obtain ⟨lam₁, lam₂, lam₃, lam₄, lam₅, a, b, c,
    hlam₁_nn, hlam₂_nn, hlam₃_nn, hlam₄_nn, hlam₅_nn, hlam₅_eq,
    hab, hbc, hac, hcoeff_x, hcoeff_y, hcoeff_z⟩ := euclid_duality_coeffs hα₁ hα₂
  have hg₁ : ‖x‖ ^ 2 - ‖y‖ ^ 2 ≤ 0 :=
    sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg x) hxy_norm 2)
  have hg₂ : ‖y‖ ^ 2 - ‖z‖ ^ 2 ≤ 0 :=
    sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg y) hyz_norm 2)
  have hg₃ : ‖y - z‖ ^ 2 - ‖z‖ ^ 2 / α₁ ^ 2 ≤ 0 := by
    have hsq : ‖y - z‖ ^ 2 ≤ (‖z‖ / α₁) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hyz 2
    rw [div_pow] at hsq
    exact sub_nonpos.mpr hsq
  have hg₄ : ‖x - y‖ ^ 2 - ‖y‖ ^ 2 / α₂ ^ 2 ≤ 0 := by
    have hsq : ‖x - y‖ ^ 2 ≤ (‖y‖ / α₂) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxy 2
    rw [div_pow] at hsq
    exact sub_nonpos.mpr hsq
  have hg₅ : ‖z‖ ^ 2 - 1 ≤ 0 := by
    have hsq : ‖z‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz_norm 2
    linarith
  have hduality :
      ‖x - z‖ ^ 2 -
        (lam₁ * (‖x‖ ^ 2 - ‖y‖ ^ 2) +
         lam₂ * (‖y‖ ^ 2 - ‖z‖ ^ 2) +
         lam₃ * (‖y - z‖ ^ 2 - ‖z‖ ^ 2 / α₁ ^ 2) +
         lam₄ * (‖x - y‖ ^ 2 - ‖y‖ ^ 2 / α₂ ^ 2) +
         lam₅ * (‖z‖ ^ 2 - 1)) =
      betaEuc α₁ α₂ ^ 2 - ‖a • x + b • y + c • z‖ ^ 2 := by
    rw [norm_sub_sq_real x z, norm_sub_sq_real y z, norm_sub_sq_real x y,
      norm_linear_comb_three_sq a b c x y z]
    linear_combination
      ‖x‖ ^ 2 * hcoeff_x + ‖y‖ ^ 2 * hcoeff_y + ‖z‖ ^ 2 * hcoeff_z +
        inner ℝ x y * (-hab) + inner ℝ y z * (-hbc) + 2 * inner ℝ x z * hac + hlam₅_eq
  have hpen : lam₁ * (‖x‖ ^ 2 - ‖y‖ ^ 2) +
      lam₂ * (‖y‖ ^ 2 - ‖z‖ ^ 2) +
      lam₃ * (‖y - z‖ ^ 2 - ‖z‖ ^ 2 / α₁ ^ 2) +
      lam₄ * (‖x - y‖ ^ 2 - ‖y‖ ^ 2 / α₂ ^ 2) +
      lam₅ * (‖z‖ ^ 2 - 1) ≤ 0 := by
    have p1 := mul_nonpos_of_nonneg_of_nonpos hlam₁_nn hg₁
    have p2 := mul_nonpos_of_nonneg_of_nonpos hlam₂_nn hg₂
    have p3 := mul_nonpos_of_nonneg_of_nonpos hlam₃_nn hg₃
    have p4 := mul_nonpos_of_nonneg_of_nonpos hlam₄_nn hg₄
    have p5 := mul_nonpos_of_nonneg_of_nonpos hlam₅_nn hg₅
    linarith
  have hsos : 0 ≤ ‖a • x + b • y + c • z‖ ^ 2 := sq_nonneg _
  have hsq_le : ‖x - z‖ ^ 2 ≤ betaEuc α₁ α₂ ^ 2 := by linarith
  have hβ_nn : 0 ≤ betaEuc α₁ α₂ := (betaEuc_pos hα₁ hα₂).le
  nlinarith [norm_nonneg (x - z)]

/-- Scale-invariant version of Lemma 3.8 upper bound in any real inner product space `E`:
for `α₁ > 1, α₂ > 1` and `SortedRatioFeasible α₁ α₂ p x y z`,
`dist x z / dist p z ≤ betaEuc α₁ α₂`. -/
theorem sortedRatioFeasible_innerProduct_div_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {α₁ α₂ : ℝ} (hα₁ : 1 < α₁) (hα₂ : 1 < α₂)
    {p x y z : E} (h : SortedRatioFeasible α₁ α₂ p x y z) :
    dist x z / dist p z ≤ betaEuc α₁ α₂ := by
  rcases sortedRatioFeasible_iff.mp h with ⟨hpz, hyz, hxy, hpxy, hpyz⟩
  have hr_pos : 0 < dist p z := dist_pos.mpr hpz
  set r : ℝ := dist p z
  let x' : E := r⁻¹ • (x - p)
  let y' : E := r⁻¹ • (y - p)
  let z' : E := r⁻¹ • (z - p)
  have hnorm_scale : ∀ u : E, ‖r⁻¹ • (u - p)‖ = dist p u / r := by
    intro u
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), inv_mul_eq_div,
      dist_comm, dist_eq_norm]
  have hdiff_scale : ∀ u v : E, ‖r⁻¹ • (u - p) - r⁻¹ • (v - p)‖ = dist u v / r := by
    intro u v
    have hsub : r⁻¹ • (u - p) - r⁻¹ • (v - p) = r⁻¹ • (u - v) := by
      rw [← smul_sub, sub_sub_sub_cancel_right]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), inv_mul_eq_div,
      dist_eq_norm]
  have hx' : ‖x'‖ = dist p x / r := hnorm_scale x
  have hy' : ‖y'‖ = dist p y / r := hnorm_scale y
  have hz' : ‖z'‖ = 1 := by
    rw [hnorm_scale z]
    exact div_self (ne_of_gt hr_pos)
  have hle := euclidOpt_le_betaEuc hα₁ hα₂ (x := x') (y := y') (z := z')
    (by
      rw [hdiff_scale y z, hz']
      exact (div_le_div_iff₀ hr_pos (by linarith)).mpr (by
        have h1 := (le_div_iff₀ (show 0 < α₁ by linarith)).mp hyz
        linarith))
    (by
      rw [hdiff_scale x y, hy', div_div, mul_comm r α₂, ← div_div]
      exact div_le_div_of_nonneg_right hxy hr_pos.le)
    (by rw [hx', hy']; exact div_le_div_of_nonneg_right hpxy hr_pos.le)
    (by
      rw [hy', hz']
      exact (div_le_one hr_pos).mpr hpyz)
    (by rw [hz'])
  simpa [x', z', hdiff_scale x z] using hle

/-- Helper embedding a 2D vector `(u, v)` into the first two coordinates of
`EuclideanSpace ℝ (Fin d)` when `2 ≤ d`. -/
private noncomputable def embed2D {d : ℕ} (hd : 2 ≤ d) (u v : ℝ) : EuclideanSpace ℝ (Fin d) :=
  u • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
    v • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)

/-- Squared norm of `embed2D hd u v` equals `u ^ 2 + v ^ 2`. -/
private theorem norm_embed2D_sq {d : ℕ} (hd : 2 ≤ d) (u v : ℝ) :
    ‖embed2D hd u v‖ ^ 2 = u ^ 2 + v ^ 2 := by
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
  let e1 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨1, by omega⟩ 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have he1 : ‖e1‖ = 1 := by simp [e1]
  have horth : inner ℝ e0 e1 = 0 := by
    simp only [e0, e1, EuclideanSpace.inner_single_left]
    simp [Fin.ext_iff]
  change ‖u • e0 + v • e1‖ ^ 2 = u ^ 2 + v ^ 2
  rw [norm_add_sq_real, norm_smul, norm_smul, he0, he1, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    inner_smul_left, inner_smul_right, horth]
  ring

/-- Difference of two embedded 2D vectors. -/
private theorem embed2D_sub {d : ℕ} (hd : 2 ≤ d) (u₁ v₁ u₂ v₂ : ℝ) :
    embed2D hd u₁ v₁ - embed2D hd u₂ v₂ = embed2D hd (u₁ - u₂) (v₁ - v₂) := by
  unfold embed2D
  rw [sub_smul, sub_smul]
  abel

/-- Appendix A (`main.tex:813-830`), Lower Bound (attainment) of Lemma 3.8
(`lem:sorted-euclid-opt`): for any `d ≥ 2` and `α₁ > 1, α₂ > 1`, there exist unit vectors
`x, y, z : EuclideanSpace ℝ (Fin d)` achieving all constraints with equality and
`‖x - z‖ = betaEuc α₁ α₂`. -/
theorem euclidOpt_attained {d : ℕ} (hd : 2 ≤ d) {α₁ α₂ : ℝ} (hα₁ : 1 < α₁) (hα₂ : 1 < α₂) :
    ∃ x y z : EuclideanSpace ℝ (Fin d),
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ‖z‖ = 1 ∧
      ‖y - z‖ = 1 / α₁ ∧ ‖x - y‖ = 1 / α₂ ∧
      ‖x - z‖ = betaEuc α₁ α₂ := by
  have hα₁_pos : 0 < α₁ := by linarith
  have hα₂_pos : 0 < α₂ := by linarith
  let θ₁ : ℝ := Real.arcsin (1 / (2 * α₁))
  let θ₂ : ℝ := Real.arcsin (1 / (2 * α₂))
  have hsin₁ : Real.sin θ₁ = 1 / (2 * α₁) := by
    refine Real.sin_arcsin ?_ ?_
    · have : 0 < 1 / (2 * α₁) := by positivity
      linarith
    · rw [div_le_one (by positivity)]; linarith
  have hsin₂ : Real.sin θ₂ = 1 / (2 * α₂) := by
    refine Real.sin_arcsin ?_ ?_
    · have : 0 < 1 / (2 * α₂) := by positivity
      linarith
    · rw [div_le_one (by positivity)]; linarith
  let z : EuclideanSpace ℝ (Fin d) := embed2D hd 1 0
  let y : EuclideanSpace ℝ (Fin d) := embed2D hd (Real.cos (2 * θ₁)) (Real.sin (2 * θ₁))
  let x : EuclideanSpace ℝ (Fin d) :=
    embed2D hd (Real.cos (2 * (θ₁ + θ₂))) (Real.sin (2 * (θ₁ + θ₂)))
  have hunit : ∀ φ : ℝ, ‖embed2D hd (Real.cos φ) (Real.sin φ)‖ = 1 := by
    intro φ
    have hsq : ‖embed2D hd (Real.cos φ) (Real.sin φ)‖ ^ 2 = 1 := by
      rw [norm_embed2D_sq, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (embed2D hd (Real.cos φ) (Real.sin φ))]
  have hchord : ∀ φ ψ : ℝ,
      ‖embed2D hd (Real.cos φ) (Real.sin φ) - embed2D hd (Real.cos ψ) (Real.sin ψ)‖ ^ 2 =
        2 - 2 * Real.cos (φ - ψ) := by
    intro φ ψ
    rw [embed2D_sub, norm_embed2D_sq, Real.cos_sub]
    have h1 := Real.cos_sq_add_sin_sq φ
    have h2 := Real.cos_sq_add_sin_sq ψ
    linear_combination h1 + h2
  have hz1 : ‖z‖ = 1 := by
    have hsq : ‖z‖ ^ 2 = 1 := by rw [norm_embed2D_sq]; norm_num
    nlinarith [norm_nonneg z]
  have hy1 : ‖y‖ = 1 := hunit (2 * θ₁)
  have hx1 : ‖x‖ = 1 := hunit (2 * (θ₁ + θ₂))
  have hyz_eq : ‖y - z‖ = 1 / α₁ := by
    have hz_trig : z = embed2D hd (Real.cos 0) (Real.sin 0) := by
      simp [z]
    have hsq : ‖y - z‖ ^ 2 = (1 / α₁) ^ 2 := by
      rw [hz_trig, hchord (2 * θ₁) 0, sub_zero, Real.cos_two_mul', Real.cos_sq', hsin₁]
      field_simp
      ring
    nlinarith [norm_nonneg (y - z), show (0 : ℝ) < 1 / α₁ by positivity]
  have hxy_eq : ‖x - y‖ = 1 / α₂ := by
    have hsq : ‖x - y‖ ^ 2 = (1 / α₂) ^ 2 := by
      rw [hchord (2 * (θ₁ + θ₂)) (2 * θ₁),
        show 2 * (θ₁ + θ₂) - 2 * θ₁ = 2 * θ₂ by ring, Real.cos_two_mul', Real.cos_sq', hsin₂]
      field_simp
      ring
    nlinarith [norm_nonneg (x - y), show (0 : ℝ) < 1 / α₂ by positivity]
  have hxz_eq : ‖x - z‖ = betaEuc α₁ α₂ := by
    have hz_trig : z = embed2D hd (Real.cos 0) (Real.sin 0) := by
      simp [z]
    have hsq : ‖x - z‖ ^ 2 = betaEuc α₁ α₂ ^ 2 := by
      rw [hz_trig, hchord (2 * (θ₁ + θ₂)) 0, sub_zero, betaEuc_eq_two_mul_sin hα₁ hα₂,
        Real.cos_two_mul', Real.cos_sq']
      ring
    nlinarith [norm_nonneg (x - z), (betaEuc_pos hα₁ hα₂).le]
  exact ⟨x, y, z, hx1, hy1, hz1, hyz_eq, hxy_eq, hxz_eq⟩

/-- Lemma 3.8 (`lem:sorted-euclid-opt`, `main.tex:538-556`, repaired with `2 ≤ d` for attainment):
the exact optimal value of the Euclidean optimization problem over `EuclideanSpace ℝ (Fin d)`
(`2 ≤ d`) is `betaEuc α₁ α₂`. -/
theorem euclidOpt_isGreatest {d : ℕ} (hd : 2 ≤ d) {α₁ α₂ : ℝ} (hα₂ : 1 < α₂) (hα₁₂ : α₂ ≤ α₁) :
    IsGreatest
      {r : ℝ | ∃ x y z : EuclideanSpace ℝ (Fin d),
        ‖y - z‖ ≤ ‖z‖ / α₁ ∧ ‖x - y‖ ≤ ‖y‖ / α₂ ∧
        ‖x‖ ≤ ‖y‖ ∧ ‖y‖ ≤ ‖z‖ ∧ ‖z‖ = 1 ∧ r = ‖x - z‖}
      (betaEuc α₁ α₂) := by
  have hα₁ : 1 < α₁ := lt_of_lt_of_le hα₂ hα₁₂
  refine ⟨?_, ?_⟩
  · obtain ⟨x, y, z, hx, hy, hz, hyz, hxy, hxz⟩ := euclidOpt_attained hd hα₁ hα₂
    refine ⟨x, y, z, ?_, ?_, ?_, ?_, hz, hxz.symm⟩
    · rw [hz, hyz]
    · rw [hy, hxy]
    · rw [hx, hy]
    · rw [hy, hz]
  · rintro r ⟨x, y, z, hyz, hxy, hxy_n, hyz_n, hz1, rfl⟩
    exact euclidOpt_le_betaEuc hα₁ hα₂ hyz hxy hxy_n hyz_n hz1.le

/-- Dimension-1 sharpness witness for Lemma 3.8 (`main.tex:538-556`): in `EuclideanSpace ℝ (Fin 1)`
with `α₁ = α₂ = 2`, every feasible triple `(x, y, z)` satisfies `‖x - z‖ ≤ 3 / 4 < betaEuc 2 2`,
confirming that `2 ≤ d` is necessary for exact attainment. -/
theorem euclidOpt_dim1_lt_betaEuc {x y z : EuclideanSpace ℝ (Fin 1)}
    (hyz : ‖y - z‖ ≤ ‖z‖ / 2) (hxy : ‖x - y‖ ≤ ‖y‖ / 2)
    (hxy_n : ‖x‖ ≤ ‖y‖) (hyz_n : ‖y‖ ≤ ‖z‖) (hz1 : ‖z‖ = 1) :
    ‖x - z‖ ≤ 3 / 4 ∧ (3 / 4 : ℝ) < betaEuc 2 2 := by
  have hnorm1 : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ = |v 0| := by
    intro v
    have hsq : ‖v‖ ^ 2 = |v 0| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [sq_abs]
    nlinarith [norm_nonneg v, abs_nonneg (v 0)]
  have hz_abs : |z 0| = 1 := by rwa [← hnorm1 z]
  have hyz_abs : |y 0 - z 0| ≤ 1 / 2 := by
    have h1 := hnorm1 (y - z)
    simp only [PiLp.sub_apply] at h1
    linarith
  have hxy_abs : |x 0 - y 0| ≤ |y 0| / 2 := by
    have h1 := hnorm1 (x - y)
    simp only [PiLp.sub_apply] at h1
    rw [hnorm1 y] at hxy
    linarith
  have hy_abs : |y 0| ≤ 1 := by
    rw [hnorm1 y, hnorm1 z] at hyz_n
    linarith
  have hx_abs : |x 0| ≤ |y 0| := by
    rw [hnorm1 x, hnorm1 y] at hxy_n
    exact hxy_n
  have hxz_le : ‖x - z‖ ≤ 3 / 4 := by
    rw [hnorm1 (x - z)]
    simp only [PiLp.sub_apply]
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hz_abs with hz_eq | hz_eq
    · rw [hz_eq] at hyz_abs ⊢
      have hy_lo : 1 / 2 ≤ y 0 := by linarith [(abs_le.mp hyz_abs).1]
      have hy_hi : y 0 ≤ 1 := (abs_le.mp hy_abs).2
      have hy_abseq : |y 0| = y 0 := abs_of_nonneg (by linarith)
      rw [hy_abseq] at hxy_abs hx_abs
      have hx_lo : y 0 / 2 ≤ x 0 := by linarith [(abs_le.mp hxy_abs).1]
      have hx_hi : x 0 ≤ 1 := by linarith [(abs_le.mp hx_abs).2]
      rw [abs_le]
      constructor <;> linarith
    · rw [hz_eq] at hyz_abs ⊢
      have hy_hi : y 0 ≤ -(1 / 2) := by linarith [(abs_le.mp hyz_abs).2]
      have hy_lo : -1 ≤ y 0 := (abs_le.mp hy_abs).1
      have hy_abseq : |y 0| = -y 0 := abs_of_nonpos (by linarith)
      rw [hy_abseq] at hxy_abs hx_abs
      have hx_hi : x 0 ≤ y 0 / 2 := by linarith [(abs_le.mp hxy_abs).2]
      have hx_lo : -1 ≤ x 0 := by linarith [(abs_le.mp hx_abs).1]
      rw [abs_le]
      constructor <;> linarith
  refine ⟨hxz_le, ?_⟩
  rw [betaEuc_two_two]
  have hsq : (3 : ℝ) ^ 2 < Real.sqrt 15 ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hs15 : 3 < Real.sqrt 15 := by nlinarith [Real.sqrt_nonneg 15]
  linarith

/-- Sharpness witness for the `dist p x ≤ dist p y` constraint (typo'd as `dist x y ≤ dist p y`
in Lemma 3.6, `main.tex:418`): in `EuclideanSpace ℝ (Fin 2)` with `α₁ = α₂ = 2`, omitting
`‖x‖ ≤ ‖y‖` allows `‖x - z‖ = 1 > betaEuc 2 2`. -/
theorem euclidOpt_without_norm_x_le_norm_y :
    ∃ x y z : EuclideanSpace ℝ (Fin 2),
      ‖y - z‖ ≤ ‖z‖ / 2 ∧ ‖x - y‖ ≤ ‖y‖ / 2 ∧
      ‖x - y‖ ≤ ‖y‖ ∧ ‖y‖ ≤ ‖z‖ ∧ ‖z‖ = 1 ∧
      betaEuc 2 2 < ‖x - z‖ := by
  let z : EuclideanSpace ℝ (Fin 2) := embed2D (le_refl 2) 1 0
  let y : EuclideanSpace ℝ (Fin 2) := embed2D (le_refl 2) (7 / 8) (Real.sqrt 15 / 8)
  let x : EuclideanSpace ℝ (Fin 2) := embed2D (le_refl 2) (3 / 4) (Real.sqrt 15 / 4)
  have hz1 : ‖z‖ = 1 := by
    have hsq : ‖z‖ ^ 2 = 1 := by rw [norm_embed2D_sq]; norm_num
    nlinarith [norm_nonneg z]
  have hy1 : ‖y‖ = 1 := by
    have hsq : ‖y‖ ^ 2 = 1 := by
      rw [norm_embed2D_sq]
      simp only [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)]
      norm_num
    nlinarith [norm_nonneg y]
  have hyz : ‖y - z‖ = 1 / 2 := by
    have hsq : ‖y - z‖ ^ 2 = (1 / 2) ^ 2 := by
      rw [embed2D_sub, norm_embed2D_sq, sub_zero]
      simp only [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)]
      norm_num
    nlinarith [norm_nonneg (y - z)]
  have hxy : ‖x - y‖ = 1 / 2 := by
    have hsq : ‖x - y‖ ^ 2 = (1 / 2) ^ 2 := by
      rw [embed2D_sub, norm_embed2D_sq]
      have h1 : Real.sqrt 15 / 4 - Real.sqrt 15 / 8 = Real.sqrt 15 / 8 := by ring
      rw [h1]
      simp only [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)]
      norm_num
    nlinarith [norm_nonneg (x - y)]
  have hxz : ‖x - z‖ = 1 := by
    have hsq : ‖x - z‖ ^ 2 = 1 := by
      rw [embed2D_sub, norm_embed2D_sq, sub_zero]
      simp only [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)]
      norm_num
    nlinarith [norm_nonneg (x - z)]
  refine ⟨x, y, z, ?_, ?_, ?_, ?_, hz1, ?_⟩
  · rw [hyz, hz1]
  · rw [hxy, hy1]
  · rw [hxy, hy1]; norm_num
  · rw [hy1, hz1]
  · rw [hxz, betaEuc_two_two]
    have hsq : Real.sqrt 15 ^ 2 < 4 ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 15]

end AppendixADuality

section SortedEuclideanReachability

/-- Theorem 3.2, Part 2 (`thm:sorted`, `main.tex:269-281`, repaired with
`IsSortedAlphaReachable G α₁`): for any finite dataset `P` in any real inner product space `E`,
`α₁ ≥ α₂ > 1`, any **sorted** `α₁`-reachable graph `G`, and any sorted `RP-Tuning` output `G'`,
`G'` is sorted `1 / betaEuc α₁ α₂`-reachable (and hence `1 / betaEuc α₁ α₂`-reachable). -/
theorem sorted_rpTuning_euclidean_isSortedAlphaReachable {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P : Finset E} {α₁ α₂ : ℝ} (hα₂ : 1 < α₂) (hα₁₂ : α₂ ≤ α₁)
    {G G' : Digraph P} (hG : IsSortedAlphaReachable G α₁)
    (hRP : IsRPTuning true G G' α₂ ⊤) :
    IsSortedAlphaReachable G' (1 / betaEuc α₁ α₂) := by
  have hα₁ : 1 < α₁ := lt_of_lt_of_le hα₂ hα₁₂
  have hα₂_pos : 0 < α₂ := by linarith
  have hopt_pos : 0 < betaEuc α₁ α₂ := betaEuc_pos hα₁ hα₂
  have hbound : ∀ p x y z : P, SortedRatioFeasible α₁ α₂ p x y z →
      dist x z / dist p z ≤ betaEuc α₁ α₂ := by
    intro p x y z h
    have hE : SortedRatioFeasible α₁ α₂ (p : E) (x : E) (y : E) (z : E) := by
      rcases sortedRatioFeasible_iff.mp h with ⟨hpz, h1, h2, h3, h4⟩
      exact sortedRatioFeasible_iff.mpr ⟨fun heq ↦ hpz (Subtype.ext heq), h1, h2, h3, h4⟩
    exact sortedRatioFeasible_innerProduct_div_le hα₁ hα₂ hE
  have hmin_reach := sorted_rpTuning_isSortedAlphaReachable_of_opt hα₁ hα₂_pos hα₁₂ hopt_pos
    hbound hG hRP
  have hinv_lt : 1 / betaEuc α₁ α₂ < α₂ := by
    have hlt := inv_lt_betaEuc hα₁ hα₂
    rw [div_lt_iff₀ hopt_pos]
    have h1 := (div_lt_iff₀ hα₂_pos).mp hlt
    linarith
  have hmin_eq : min α₂ (1 / betaEuc α₁ α₂) = 1 / betaEuc α₁ α₂ := min_eq_right hinv_lt.le
  rwa [hmin_eq] at hmin_reach

/-- Theorem 3.2, Part 2 (`thm:sorted`, `main.tex:269-281`), tightness in Euclidean space:
for every `d ≥ 2` and `α₁ ≥ α₂ > 1`, there exists a four-point dataset `P` in
`EuclideanSpace ℝ (Fin d)`, a sorted `α₁`-reachable graph `G`, and a sorted `RP-Tuning` output
`G'` with exact reachability `1 / betaEuc α₁ α₂`. -/
theorem sorted_rpTuning_euclidean_tight {d : ℕ} (hd : 2 ≤ d)
    {α₁ α₂ : ℝ} (hα₂ : 1 < α₂) (hα₁₂ : α₂ ≤ α₁) :
    ∃ (P : Finset (EuclideanSpace ℝ (Fin d))) (G G' : Digraph P),
      IsSortedAlphaReachable G α₁ ∧
      IsRPTuning true G G' α₂ ⊤ ∧
      reachability G' = ((1 / betaEuc α₁ α₂ : ℝ) : EReal) := by
  classical
  have hα₁ : 1 < α₁ := lt_of_lt_of_le hα₂ hα₁₂
  have hα₁_pos : 0 < α₁ := by linarith
  have hα₂_pos : 0 < α₂ := by linarith
  obtain ⟨x, y, z, hx1, hy1, hz1, hyz, hxy, hxz⟩ := euclidOpt_attained hd hα₁ hα₂
  let p : EuclideanSpace ℝ (Fin d) := 0
  have hpx : p ≠ x := by
    intro h; rw [← h] at hx1; simp [p] at hx1
  have hpy : p ≠ y := by
    intro h; rw [← h] at hy1; simp [p] at hy1
  have hpz : p ≠ z := by
    intro h; rw [← h] at hz1; simp [p] at hz1
  have hxz_ne : x ≠ z := by
    intro h
    rw [h, sub_self, norm_zero] at hxz
    linarith [betaEuc_pos hα₁ hα₂]
  have hdp : ∀ u : EuclideanSpace ℝ (Fin d), dist p u = ‖u‖ := by
    intro u
    simp [p, dist_zero_left]
  let P : Finset (EuclideanSpace ℝ (Fin d)) := {p, x, y, z}
  let hpP : P := ⟨p, by simp [P]⟩
  let hxP : P := ⟨x, by simp [P]⟩
  let hyP : P := ⟨y, by simp [P]⟩
  let hzP : P := ⟨z, by simp [P]⟩
  let G : Digraph P :=
    ⟨fun u v ↦ (u = hpP ∧ (v = hxP ∨ v = hyP)) ∨ (u ≠ hpP ∧ u ≠ v)⟩
  have hG : IsSortedAlphaReachable G α₁ := by
    rw [isSortedAlphaReachable_iff]
    intro u v huv
    rw [isSortedAlphaReachableFrom_iff]
    by_cases hup : u = hpP
    · subst hup
      have hv_cases : v = hpP ∨ v = hxP ∨ v = hyP ∨ v = hzP := by
        have hmem : v.1 ∈ P := v.2
        simp only [P, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h1 | h2 | h3 | h4 <;>
          [left; (right; left); (right; right; left); (right; right; right)] <;>
          exact Subtype.ext ‹_›
      rcases hv_cases with rfl | rfl | rfl | rfl
      · exact absurd rfl huv
      · exact Or.inl (Or.inl ⟨rfl, Or.inl rfl⟩)
      · exact Or.inl (Or.inl ⟨rfl, Or.inr rfl⟩)
      · refine Or.inr ⟨hyP, Or.inl ⟨rfl, Or.inr rfl⟩, ?_, ?_⟩
        · change dist p y ≤ dist p z
          rw [hdp, hdp, hy1, hz1]
        · change α₁ * dist y z ≤ dist p z
          rw [hdp, hz1, dist_eq_norm, hyz, mul_one_div_cancel (ne_of_gt hα₁_pos)]
    · exact Or.inl (Or.inr ⟨hup, huv⟩)
  have hrow : ∀ u : P, ∃ out : Finset P,
      IsRobustPruneOut true G u (outNeighborFinset G u) α₂ ⊤ out ∧
      (u = hpP → out = {hxP}) := by
    intro u
    by_cases hup : u = hpP
    · subst hup
      let V₀ : Finset P := {hxP, hyP}
      have hV₀ : ∀ q : P, q ∈ V₀ ↔ (q ∈ outNeighborFinset G hpP ∨ G.Adj hpP q) ∧ q ≠ hpP := by
        intro q
        simp only [V₀, Finset.mem_insert, Finset.mem_singleton, mem_outNeighborFinset, or_self,
          G, true_and, ne_eq, not_true_eq_false, false_and, or_false]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, fun h ↦ hpx (congrArg Subtype.val h).symm⟩
          · exact ⟨Or.inr rfl, fun h ↦ hpy (congrArg Subtype.val h).symm⟩
        · exact fun h ↦ h.1
      have hrun : RobustPruneRun true hpP α₂ ⊤ V₀ ∅ {hxP} := by
        refine RobustPruneRun.step_cont V₀ ∅ hxP {hxP} ∅ {hxP}
          (by simp [V₀]) ?_ (fun q ↦ by simp) (ENat.natCast_ne_top _) ?_
          (RobustPruneRun.done {hxP})
        · intro _ q hq
          simp only [V₀, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl
          · exact le_rfl
          · change dist p x ≤ dist p y
            rw [hdp, hdp, hx1, hy1]
        · intro q
          simp only [V₀, Finset.notMem_empty, Finset.mem_insert, Finset.mem_singleton, false_iff,
            not_and, not_not]
          rintro (rfl | rfl)
          · simp [dist_self, dist_nonneg]
          · change α₂ * dist x y ≤ dist p y
            rw [hdp, hy1, dist_eq_norm, hxy, mul_one_div_cancel (ne_of_gt hα₂_pos)]
      exact ⟨{hxP}, isRobustPruneOut_iff.mpr ⟨V₀, hV₀, hrun⟩, fun _ ↦ rfl⟩
    · let V₀ : Finset P := Finset.univ.filter (fun q ↦ G.Adj u q ∧ q ≠ u)
      obtain ⟨out, hout⟩ := robustPruneRun_exists_top true u α₂ V₀ ∅
      refine ⟨out, isRobustPruneOut_iff.mpr ⟨V₀, ?_, hout⟩, fun h ↦ absurd h hup⟩
      intro q
      simp [V₀]
  choose f hf hfp using hrow
  let G' : Digraph P := ⟨fun u v ↦ v ∈ f u⟩
  have hG'out : ∀ u, outNeighborFinset G' u = f u := fun u ↦ by ext q; simp [G']
  have hRP : IsRPTuning true G G' α₂ ⊤ := by
    rw [isRPTuning_iff]
    intro u
    rw [hG'out u]
    exact hf u
  have hge : ((1 / betaEuc α₁ α₂ : ℝ) : EReal) ≤ reachability G' :=
    coe_le_reachability
      (sorted_rpTuning_euclidean_isSortedAlphaReachable hα₂ hα₁₂ hG hRP).toIsAlphaReachable
  have hle : reachability G' ≤ ((1 / betaEuc α₁ α₂ : ℝ) : EReal) := by
    refine reachability_le_coe fun β hβ ↦ ?_
    have hpzP : hpP ≠ hzP := fun h ↦ hpz (congrArg Subtype.val h)
    have hxzP : hxP ≠ hzP := fun h ↦ hxz_ne (congrArg Subtype.val h)
    have hnadj : ¬ G'.Adj hpP hzP := by
      change hzP ∉ f hpP
      rw [hfp hpP rfl]
      simp [hxzP.symm]
    have huniq : ∀ u, G'.Adj hpP u → u = hxP := by
      intro u hu
      change u ∈ f hpP at hu
      rw [hfp hpP rfl] at hu
      exact Finset.mem_singleton.mp hu
    have hbound := le_div_of_isAlphaReachable_of_unique_outNeighbor hpzP hnadj hxzP huniq hβ
    have hval : dist hpP hzP / dist hxP hzP = 1 / betaEuc α₁ α₂ := by
      change dist p z / dist x z = 1 / betaEuc α₁ α₂
      rw [hdp, hz1, dist_eq_norm, hxz]
    rwa [hval] at hbound
  exact ⟨P, G, G', hG, hRP, le_antisymm hle hge⟩

/-- Counterexample disproving the literal unsorted-input hypothesis of Theorem 3.2 Part 2
(`main.tex:271, 280`) in Euclidean space: in `EuclideanSpace ℝ (Fin 2)` with `α₁ = α₂ = 2`,
on the four points `p = (0, 0)`, `z = (1, 0)`, `y = (57/50, 12/25)`, `x = (3/4, 24/25)`, there is
an unsorted `2`-reachable graph `G` such that **every** sorted `RP-Tuning` output `G'` fails to
be `(1 / betaEuc 2 2)`-reachable. -/
theorem sorted_rpTuning_euclidean_counterexample_without_sorted_input :
    ∃ (P : Finset (EuclideanSpace ℝ (Fin 2))) (G : Digraph P),
      IsAlphaReachable G 2 ∧
      ∀ G' : Digraph P, IsRPTuning true G G' 2 ⊤ →
        ¬ IsAlphaReachable G' (1 / betaEuc 2 2) := by
  classical
  let p : EuclideanSpace ℝ (Fin 2) := embed2D (le_refl 2) 0 0
  let z : EuclideanSpace ℝ (Fin 2) := embed2D (le_refl 2) 1 0
  let y : EuclideanSpace ℝ (Fin 2) := embed2D (le_refl 2) (57 / 50) (12 / 25)
  let x : EuclideanSpace ℝ (Fin 2) := embed2D (le_refl 2) (3 / 4) (24 / 25)
  have hdpz : dist p z = 1 := by
    have hsq : dist p z ^ 2 = 1 := by
      rw [dist_eq_norm, embed2D_sub, norm_embed2D_sq]
      norm_num
    nlinarith [dist_nonneg (x := p) (y := z)]
  have hdyz : dist y z = 1 / 2 := by
    have hsq : dist y z ^ 2 = (1 / 2) ^ 2 := by
      rw [dist_eq_norm, embed2D_sub, norm_embed2D_sq]
      norm_num
    nlinarith [dist_nonneg (x := y) (y := z)]
  have hdpy_sq : dist p y ^ 2 = 153 / 100 := by
    rw [dist_eq_norm, embed2D_sub, norm_embed2D_sq]
    norm_num
  have hdpx_sq : dist p x ^ 2 = 14841 / 10000 := by
    rw [dist_eq_norm, embed2D_sub, norm_embed2D_sq]
    norm_num
  have hdxy_sq : dist x y ^ 2 = 153 / 400 := by
    rw [dist_eq_norm, embed2D_sub, norm_embed2D_sq]
    norm_num
  have hdxz_sq : dist x z ^ 2 = 9841 / 10000 := by
    rw [dist_eq_norm, embed2D_sub, norm_embed2D_sq]
    norm_num
  have hdpx_lt_dpy : dist p x < dist p y := by
    nlinarith [dist_nonneg (x := p) (y := x), dist_nonneg (x := p) (y := y)]
  have hprune_xy : 2 * dist x y ≤ dist p y := by
    nlinarith [dist_nonneg (x := x) (y := y), dist_nonneg (x := p) (y := y)]
  have hpx_ne : p ≠ x := by
    intro h; rw [h, dist_self] at hdpx_sq; norm_num at hdpx_sq
  have hpy_ne : p ≠ y := by
    intro h; rw [h, dist_self] at hdpy_sq; norm_num at hdpy_sq
  have hpz_ne : p ≠ z := by
    intro h; rw [h, dist_self] at hdpz; norm_num at hdpz
  have hxz_ne : x ≠ z := by
    intro h; rw [h, dist_self] at hdxz_sq; norm_num at hdxz_sq
  let P : Finset (EuclideanSpace ℝ (Fin 2)) := {p, x, y, z}
  let hpP : P := ⟨p, by simp [P]⟩
  let hxP : P := ⟨x, by simp [P]⟩
  let hyP : P := ⟨y, by simp [P]⟩
  let hzP : P := ⟨z, by simp [P]⟩
  let G : Digraph P :=
    ⟨fun u v ↦ (u = hpP ∧ (v = hxP ∨ v = hyP)) ∨ (u ≠ hpP ∧ u ≠ v)⟩
  have hG : IsAlphaReachable G 2 := by
    rw [isAlphaReachable_iff]
    intro u v huv
    rw [isAlphaReachableFrom_iff]
    by_cases hup : u = hpP
    · subst hup
      have hv_cases : v = hpP ∨ v = hxP ∨ v = hyP ∨ v = hzP := by
        have hmem : v.1 ∈ P := v.2
        simp only [P, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h1 | h2 | h3 | h4 <;>
          [left; (right; left); (right; right; left); (right; right; right)] <;>
          exact Subtype.ext ‹_›
      rcases hv_cases with rfl | rfl | rfl | rfl
      · exact absurd rfl huv
      · exact Or.inl (Or.inl ⟨rfl, Or.inl rfl⟩)
      · exact Or.inl (Or.inl ⟨rfl, Or.inr rfl⟩)
      · refine Or.inr ⟨hyP, Or.inl ⟨rfl, Or.inr rfl⟩, ?_⟩
        change 2 * dist y z ≤ dist p z
        linarith
    · exact Or.inl (Or.inr ⟨hup, huv⟩)
  refine ⟨P, G, hG, ?_⟩
  intro G' hRP hreach
  obtain ⟨V₀, hV₀, hrun⟩ := isRobustPruneOut_iff.mp ((isRPTuning_iff.mp hRP) hpP)
  have hV₀_eq : ∀ q : P, q ∈ V₀ ↔ q = hxP ∨ q = hyP := by
    intro q
    simp only [hV₀, mem_outNeighborFinset, or_self, G, true_and, ne_eq, not_true_eq_false,
      false_and, or_false]
    constructor
    · exact fun h ↦ h.1
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, fun h ↦ hpx_ne (congrArg Subtype.val h).symm⟩
      · exact ⟨Or.inr rfl, fun h ↦ hpy_ne (congrArg Subtype.val h).symm⟩
  have hout_eq : outNeighborFinset G' hpP = {hxP} := by
    generalize hN0 : (∅ : Finset P) = N0 at hrun
    cases hrun with
    | done =>
        have hmem : hxP ∈ (∅ : Finset P) := (hV₀_eq hxP).mpr (Or.inl rfl)
        exact absurd hmem (Finset.notMem_empty hxP)
    | step_break _ _ _ _ _ _ _ hR =>
        exact absurd hR (ENat.natCast_ne_top _)
    | step_cont V N pStar N' V' out hpStar hmin hN' _ hV' hnext =>
        have hpStar_x : pStar = hxP := by
          rcases (hV₀_eq pStar).mp hpStar with rfl | rfl
          · rfl
          · have hle := hmin rfl hxP ((hV₀_eq hxP).mpr (Or.inl rfl))
            change dist p y ≤ dist p x at hle
            linarith
        subst hpStar_x
        have hN'_eq : N' = {hxP} := by
          ext q
          simp [hN', ← hN0]
        have hV'_eq : V' = ∅ := by
          ext q
          simp only [hV', hV₀_eq, Finset.notMem_empty, iff_false, not_and, not_not]
          rintro (rfl | rfl)
          · simp [dist_self, dist_nonneg]
          · exact hprune_xy
        subst hV'_eq
        cases hnext with
        | done => exact hN'_eq
        | step_break _ _ q _ hq _ _ _ => exact absurd hq (Finset.notMem_empty q)
        | step_cont _ _ q _ _ _ hq _ _ _ _ _ => exact absurd hq (Finset.notMem_empty q)
  have hpzP : hpP ≠ hzP := fun h ↦ hpz_ne (congrArg Subtype.val h)
  have hxzP : hxP ≠ hzP := fun h ↦ hxz_ne (congrArg Subtype.val h)
  have hnadj : ¬ G'.Adj hpP hzP := by
    intro hadj
    have hmem : hzP ∈ outNeighborFinset G' hpP := mem_outNeighborFinset.mpr hadj
    rw [hout_eq] at hmem
    exact hxzP.symm (Finset.mem_singleton.mp hmem)
  have huniq : ∀ u, G'.Adj hpP u → u = hxP := by
    intro u hu
    have hmem : u ∈ outNeighborFinset G' hpP := mem_outNeighborFinset.mpr hu
    rw [hout_eq] at hmem
    exact Finset.mem_singleton.mp hmem
  have hle := le_div_of_isAlphaReachable_of_unique_outNeighbor hpzP hnadj hxzP huniq hreach
  change 1 / betaEuc 2 2 ≤ dist p z / dist x z at hle
  rw [hdpz, betaEuc_two_two] at hle
  have hdxz_pos : 0 < dist x z := dist_pos.mpr hxz_ne
  have hβ_pos : 0 < Real.sqrt 15 / 4 := by positivity
  have hle' : dist x z ≤ Real.sqrt 15 / 4 := by
    have hmul := (one_div_le_one_div hβ_pos hdxz_pos).mp hle
    exact hmul
  have hsq_le : dist x z ^ 2 ≤ (Real.sqrt 15 / 4) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hle' 2
  rw [hdxz_sq, div_pow, Real.sq_sqrt (by norm_num)] at hsq_le
  norm_num at hsq_le

end SortedEuclideanReachability

end Papers.arxiv_2602_08097
