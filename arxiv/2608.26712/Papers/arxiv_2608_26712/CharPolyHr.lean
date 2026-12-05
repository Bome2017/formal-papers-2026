/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiwei Guo, Nanxi Pan, Li Li, Yangyang
   Chen, "Signless Laplacian spectral conditions for rainbow matchings in a collection of
   bipartite graphs", arXiv:2608.26712, https://arxiv.org/abs/2608.26712. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26712.Defs
import Papers.arxiv_2608_26712.BudanFourierBounds
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Characteristic Polynomial Positivity and Root Bounds for $H_r$ (`arXiv:2608.26712`)

This module proves the expanded form, degree, derivative positivity at $x \ge b + k - 1$, and
root-exclusion bound for the characteristic polynomial `charPolyHr k a b r` from Section 4 of
Guo, Pan, Li, and Chen, *Signless Laplacian spectral conditions for rainbow matchings in a
collection of bipartite graphs* (`arXiv:2608.26712`, v2), under standard Lean axioms.
-/

namespace Papers.arxiv_2608_26712

open Polynomial

public section

private theorem charPolyHr_eq_expanded (k a b r : ℕ) :
    let m : ℝ := ((k - r : ℕ) : ℝ)
    let h : ℝ := ((r - 1 : ℕ) : ℝ)
    let t : ℝ := m + h
    charPolyHr k a b r =
      X ^ 4 - C ((a : ℝ) + (b : ℝ) + t) * X ^ 3 +
        C (2 * m * h + m * (b : ℝ) + (a : ℝ) * h + (a : ℝ) * (b : ℝ)) * X ^ 2 -
        C (m * h * ((a : ℝ) + (b : ℝ))) * X := by
  rw [charPolyHr_def, cubicFactorHr_def]
  ring

private theorem natDegree_charPolyHr (k a b r : ℕ) : (charPolyHr k a b r).natDegree = 4 := by
  have hlt : (-(C ((a : ℝ) + (b : ℝ) + (((k - r : ℕ) : ℝ) + ((r - 1 : ℕ) : ℝ))) * X ^ 3) +
      C (2 * ((k - r : ℕ) : ℝ) * ((r - 1 : ℕ) : ℝ) + ((k - r : ℕ) : ℝ) * (b : ℝ) +
        (a : ℝ) * ((r - 1 : ℕ) : ℝ) + (a : ℝ) * (b : ℝ)) * X ^ 2 -
      C (((k - r : ℕ) : ℝ) * ((r - 1 : ℕ) : ℝ) * ((a : ℝ) + (b : ℝ))) * X).natDegree <
      (X ^ 4 : ℝ[X]).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) ?_
    rw [max_lt_iff]
    refine ⟨lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt_iff.mpr ⟨?_, ?_⟩), ?_⟩
    · rw [Polynomial.natDegree_neg]
      exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (by simp)
    · exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (by simp)
    · exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (by simp)
  have heq : charPolyHr k a b r = X ^ 4 +
      (-(C ((a : ℝ) + (b : ℝ) + (((k - r : ℕ) : ℝ) + ((r - 1 : ℕ) : ℝ))) * X ^ 3) +
        C (2 * ((k - r : ℕ) : ℝ) * ((r - 1 : ℕ) : ℝ) + ((k - r : ℕ) : ℝ) * (b : ℝ) +
          (a : ℝ) * ((r - 1 : ℕ) : ℝ) + (a : ℝ) * (b : ℝ)) * X ^ 2 -
        C (((k - r : ℕ) : ℝ) * ((r - 1 : ℕ) : ℝ) * ((a : ℝ) + (b : ℝ))) * X) := by
    rw [charPolyHr_eq_expanded]
    ring
  rw [heq, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

/-- Every derivative `g^{(j)}(x)` (`0 ≤ j ≤ 4`) of `charPolyHr k a b r` is strictly positive
for all `x ≥ sharpThreshold k b = b + k - 1` when `2 ≤ r ≤ k - 1` and `k ≤ a ≤ b`. -/
theorem eval_iterate_deriv_charPolyHr_pos {k a b r : ℕ}
    (hab : a ≤ b) (hka : k ≤ a) (hr1 : 2 ≤ r) (hr2 : r ≤ k - 1)
    {x : ℝ} (hx : sharpThreshold k b ≤ x) :
    ∀ j ≤ (charPolyHr k a b r).natDegree,
      0 < (Polynomial.derivative^[j] (charPolyHr k a b r)).eval x := by
  rw [natDegree_charPolyHr]
  set m : ℝ := ((k - r : ℕ) : ℝ)
  set h : ℝ := ((r - 1 : ℕ) : ℝ)
  set t : ℝ := m + h
  set c₃ : ℝ := (a : ℝ) + (b : ℝ) + t
  set c₂ : ℝ := 2 * m * h + m * (b : ℝ) + (a : ℝ) * h + (a : ℝ) * (b : ℝ)
  set c₁ : ℝ := m * h * ((a : ℝ) + (b : ℝ))
  have hm : 1 ≤ m := by dsimp [m]; exact_mod_cast (show 1 ≤ k - r by omega)
  have hh : 1 ≤ h := by dsimp [h]; exact_mod_cast (show 1 ≤ r - 1 by omega)
  have ha : 3 ≤ (a : ℝ) := by exact_mod_cast (show 3 ≤ a by omega)
  have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have hm_pos : 0 < m := by linarith
  have hh_pos : 0 < h := by linarith
  have ht_pos : 0 < t := by linarith
  have ha_pos : 0 < (a : ℝ) := by linarith
  have hb_pos : 0 < (b : ℝ) := by linarith
  have hba : 0 ≤ (b : ℝ) - (a : ℝ) := by linarith
  have ht_eq : t = (k : ℝ) - 1 := by
    have hnat : (k - r) + (r - 1) = k - 1 := by omega
    have hcast : ((k - r : ℕ) : ℝ) + ((r - 1 : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [show t = m + h from rfl, hcast, Nat.cast_sub (by omega : 1 ≤ k)]
    norm_num
  have hsharp : sharpThreshold k b = (b : ℝ) + t := by
    rw [sharpThreshold_def, ht_eq]
    ring
  set d : ℝ := x - ((b : ℝ) + t)
  have hd : 0 ≤ d := by linarith [hsharp ▸ hx]
  have hx_eq : x = (b : ℝ) + t + d := by ring
  have hx_pos : 0 < x := by linarith
  have hf0 : 0 < ((b : ℝ) + t) ^ 3 - c₃ * ((b : ℝ) + t) ^ 2 + c₂ * ((b : ℝ) + t) - c₁ := by
    have hid : ((b : ℝ) + t) ^ 3 - c₃ * ((b : ℝ) + t) ^ 2 + c₂ * ((b : ℝ) + t) - c₁ =
        m * ((b : ℝ) - (a : ℝ)) * ((b : ℝ) + t + h) + 2 * m * h * t := by
      simp only [c₃, c₂, c₁, t]
      ring
    rw [hid]
    positivity
  have hf1 : 0 < 3 * ((b : ℝ) + t) ^ 2 - 2 * c₃ * ((b : ℝ) + t) + c₂ := by
    have hid : 3 * ((b : ℝ) + t) ^ 2 - 2 * c₃ * ((b : ℝ) + t) + c₂ =
        (b : ℝ) * ((b : ℝ) - (a : ℝ)) + 2 * t * ((b : ℝ) - (a : ℝ)) + t ^ 2 +
          2 * m * h + m * (b : ℝ) + (a : ℝ) * h := by
      simp only [c₃, c₂, t]
      ring
    rw [hid]
    positivity
  have hf2 : 0 < 6 * ((b : ℝ) + t) - 2 * c₃ := by
    have hid : 6 * ((b : ℝ) + t) - 2 * c₃ = 2 * ((b : ℝ) - (a : ℝ)) + 2 * (b : ℝ) + 4 * t := by
      simp only [c₃, t]
      ring
    rw [hid]
    linarith
  have hf_x : 0 < x ^ 3 - c₃ * x ^ 2 + c₂ * x - c₁ := by
    have hid : x ^ 3 - c₃ * x ^ 2 + c₂ * x - c₁ =
        (((b : ℝ) + t) ^ 3 - c₃ * ((b : ℝ) + t) ^ 2 + c₂ * ((b : ℝ) + t) - c₁) +
        (3 * ((b : ℝ) + t) ^ 2 - 2 * c₃ * ((b : ℝ) + t) + c₂) * d +
        (6 * ((b : ℝ) + t) - 2 * c₃) / 2 * d ^ 2 + d ^ 3 := by
      rw [hx_eq]
      ring
    rw [hid]
    positivity
  have hf1_x : 0 < 3 * x ^ 2 - 2 * c₃ * x + c₂ := by
    have hid : 3 * x ^ 2 - 2 * c₃ * x + c₂ =
        (3 * ((b : ℝ) + t) ^ 2 - 2 * c₃ * ((b : ℝ) + t) + c₂) +
        (6 * ((b : ℝ) + t) - 2 * c₃) * d + 3 * d ^ 2 := by
      rw [hx_eq]
      ring
    rw [hid]
    positivity
  have hf2_x : 0 < 6 * x - 2 * c₃ := by
    have hid : 6 * x - 2 * c₃ = (6 * ((b : ℝ) + t) - 2 * c₃) + 6 * d := by
      rw [hx_eq]
      ring
    rw [hid]
    linarith
  have hg_eq : charPolyHr k a b r = X ^ 4 - C c₃ * X ^ 3 + C c₂ * X ^ 2 - C c₁ * X :=
    charPolyHr_eq_expanded k a b r
  have hg1 : Polynomial.derivative (charPolyHr k a b r) =
      C 4 * X ^ 3 - C (3 * c₃) * X ^ 2 + C (2 * c₂) * X - C c₁ := by
    rw [hg_eq]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_mul,
      Polynomial.derivative_C, zero_mul, zero_add, Polynomial.derivative_X_pow,
      Polynomial.derivative_X, mul_one, Nat.cast_ofNat]
    simp only [map_mul, map_ofNat]
    ring
  have hg2 : Polynomial.derivative^[2] (charPolyHr k a b r) =
      C 12 * X ^ 2 - C (6 * c₃) * X + C (2 * c₂) := by
    change Polynomial.derivative (Polynomial.derivative (charPolyHr k a b r)) = _
    rw [hg1]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_mul,
      Polynomial.derivative_C, zero_mul, zero_add, Polynomial.derivative_X_pow,
      Polynomial.derivative_X, mul_one, sub_zero, Nat.cast_ofNat]
    simp only [map_mul, map_ofNat]
    ring
  have hg3 : Polynomial.derivative^[3] (charPolyHr k a b r) = C 24 * X - C (6 * c₃) := by
    change Polynomial.derivative (Polynomial.derivative^[2] (charPolyHr k a b r)) = _
    rw [hg2]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_mul,
      Polynomial.derivative_C, zero_mul, zero_add, Polynomial.derivative_X_pow,
      Polynomial.derivative_X, mul_one, add_zero, Nat.cast_ofNat]
    simp only [map_mul, map_ofNat]
    ring
  have hg4 : Polynomial.derivative^[4] (charPolyHr k a b r) = C 24 := by
    change Polynomial.derivative (Polynomial.derivative^[3] (charPolyHr k a b r)) = _
    rw [hg3]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.derivative_X, mul_one, sub_zero]
  intro j hj
  interval_cases j
  · simp only [Function.iterate_zero, id_eq]
    rw [hg_eq]
    simp only [eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    have hid : x ^ 4 - c₃ * x ^ 3 + c₂ * x ^ 2 - c₁ * x =
        x * (x ^ 3 - c₃ * x ^ 2 + c₂ * x - c₁) := by ring
    rw [hid]
    positivity
  · simp only [Function.iterate_one]
    rw [hg1]
    simp only [eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    have hid : 4 * x ^ 3 - 3 * c₃ * x ^ 2 + 2 * c₂ * x - c₁ =
        (x ^ 3 - c₃ * x ^ 2 + c₂ * x - c₁) + x * (3 * x ^ 2 - 2 * c₃ * x + c₂) := by ring
    rw [hid]
    positivity
  · rw [hg2]
    simp only [eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    have hid : 12 * x ^ 2 - 6 * c₃ * x + 2 * c₂ =
        2 * (3 * x ^ 2 - 2 * c₃ * x + c₂) + x * (6 * x - 2 * c₃) := by ring
    rw [hid]
    positivity
  · rw [hg3]
    simp only [eval_sub, eval_mul, eval_C, eval_X]
    have hid : 24 * x - 6 * c₃ = 3 * (6 * x - 2 * c₃) + 6 * x := by ring
    rw [hid]
    linarith
  · rw [hg4, eval_C]
    norm_num

/-- When `2 ≤ r ≤ k - 1` and `k ≤ a ≤ b`, `charPolyHr k a b r` has no real root `μ ≥ b + k - 1`.
-/
theorem charPolyHr_no_root_ge_sharpThreshold {k a b r : ℕ}
    (hab : a ≤ b) (hka : k ≤ a) (hr1 : 2 ≤ r) (hr2 : r ≤ k - 1) :
    ∀ μ : ℝ, sharpThreshold k b ≤ μ → ¬ (charPolyHr k a b r).IsRoot μ := by
  have hne_zero : charPolyHr k a b r ≠ 0 := by
    intro h0
    have hdeg := natDegree_charPolyHr k a b r
    rw [h0, Polynomial.natDegree_zero] at hdeg
    exact absurd hdeg (by decide)
  exact no_roots_ge_of_derivs_pos hne_zero
    (eval_iterate_deriv_charPolyHr_pos hab hka hr1 hr2 (le_refl (sharpThreshold k b)))

end

end Papers.arxiv_2608_26712
