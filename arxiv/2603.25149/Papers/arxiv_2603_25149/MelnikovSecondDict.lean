/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haihua Liang, Jianfeng Huang, "Bifurcation
   of limit cycles in a class of piecewise smooth generalized Abel equations with two asymmetric
   zones", arXiv:2603.25149, https://arxiv.org/abs/2603.25149. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25149.MelnikovSecondSplit

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Dictionaries from `prop5TupleEval` to `prop35TupleII` and `prop35TupleIII`

Exact basis change identities connecting the second-order split-zone Melnikov representation
`prop5TupleEval` (`arXiv:2603.25149`) to the Chebyshev tuples `prop35TupleII`
(for lower bounds `≥ 7m - 3`) and `prop35TupleIII` (for upper bounds `≤ 9m - 4`) inside
`namespace Papers.arxiv_2603_25149`.

## Main declarations

* `prop5TupleEval_eq_sum_tupleII`: exact bijection between `prop5TupleEval` at `(β₁ = 1, β₂ = 0)`
  and `Fin.cons 1 (prop35TupleII ϑ m (2 * m - 1) α)` of length `7 * m - 1`.
* `prop5TupleEval_eq_sum_tupleIII`: exact linear representation of any `prop5TupleEval` inside the
  span of `Fin.cons 1 (prop35TupleIII ϑ m (2 * m - 1) α)` of length `9 * m - 3`.
-/

public section

noncomputable section

open Real Set

namespace Papers.arxiv_2603_25149

section Prop5Dictionaries

private lemma prop35TupleII_eval (ϑ : ℝ) {m : ℕ} (hm : 1 ≤ m) (α ρ : ℝ)
    (i : Fin (m + 3 * (2 * m - 1) + 1)) :
    prop35TupleII ϑ m (2 * m - 1) α i ρ =
      if i.1 = 0 then integCos 0 0 ϑ ρ α
      else if i.1 < 3 * (m - 1) + 1 then
        let q := (i.1 - 1) / 3 + 1
        let r := (i.1 - 1) % 3
        if r = 0 then integCos q 0 ϑ ρ α
        else if r = 1 then integSin q 0 ϑ ρ α
        else integThetaSin q 0 ϑ ρ α
      else if i.1 < 4 * m - 2 then integCos (i.1 - 2 * (m - 1)) 0 ϑ ρ α
      else if i.1 < 5 * m - 2 then integSin (2 * m - 1 - (i.1 - (4 * m - 2))) 0 ϑ ρ α
      else integCos (i.1 - (5 * m - 2)) ϑ π ρ α := by
  let n := 2 * m - 1
  have hmn : m ≤ n := by dsimp [n]; omega
  rw [prop35TupleII_apply hm hmn]
  let L₁ := 2 * (m - 1) + n + (n - (m - 1)) + 1
  have hL₁ : L₁ = 5 * m - 2 := by dsimp [L₁, n]; omega
  by_cases hi : i.1 < L₁
  · have hca : Fin.cast (by omega : m + 3 * n + 1 = L₁ + (2 * 0 + n + (n - n) + 1)) i =
        Fin.castAdd _ ⟨i.1, hi⟩ := Fin.ext rfl
    rw [hca, prop35TupleSplit_apply_left, trigThetaSinIntegralTuple_apply]
    split_ifs with h0 h1 h2 h3
    · rw [integCos_apply]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      simp [Real.trigThetaSinTuple_apply, h0]
    · have hj : i.1 - 1 < 3 * (m - 1) := by omega
      dsimp only
      split_ifs with hr0 hr1
      · rw [integCos_apply]; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        simp [Real.trigThetaSinTuple_apply, h0, hj, hr0]
      · rw [integSin_apply]; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        simp [Real.trigThetaSinTuple_apply, h0, hj, hr1]
      · rw [integThetaSin_apply]; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        simp [Real.trigThetaSinTuple_apply, h0, hj, hr0, hr1]
    · rw [integCos_apply]; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [Real.trigThetaSinTuple_apply]
      have hj1 : ¬ i.1 - 1 < 3 * (m - 1) := by omega
      have hj2 : i.1 - 1 < 2 * (m - 1) + n := by dsimp [n]; omega
      simp only [h0, ↓reduceIte, hj1, hj2]
      rw [Real.trigCos_apply, show i.1 - 1 - 2 * (m - 1) + 1 = i.1 - 2 * (m - 1) by omega]
    · rw [integSin_apply]; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [Real.trigThetaSinTuple_apply]
      have hj1 : ¬ i.1 - 1 < 3 * (m - 1) := by omega
      have hj2 : ¬ i.1 - 1 < 2 * (m - 1) + n := by dsimp [n]; omega
      simp only [h0, ↓reduceIte, hj1, hj2]
      rw [Real.trigSin_apply,
        show n - (i.1 - 1 - (2 * (m - 1) + n)) = 2 * m - 1 - (i.1 - (4 * m - 2)) by
          dsimp [n]; omega]
    · exfalso; omega
  · have hge : 5 * m - 2 ≤ i.1 := by omega
    have h0 : i.1 ≠ 0 := by omega
    have h1 : ¬ i.1 < 3 * (m - 1) + 1 := by omega
    have h2 : ¬ i.1 < 4 * m - 2 := by omega
    have h3 : ¬ i.1 < 5 * m - 2 := by omega
    rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
    let k := i.1 - (5 * m - 2)
    have hna : Fin.cast (by omega : m + 3 * n + 1 = L₁ + (2 * 0 + n + (n - n) + 1)) i =
        Fin.natAdd L₁ ⟨k, by dsimp [k]; omega⟩ := Fin.ext (by dsimp [k]; omega)
    rw [hna, prop35TupleSplit_apply_right, trigThetaSinIntegralTuple_apply, integCos_apply]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [Real.trigThetaSinTuple_apply]
    change (if k = 0 then 1
      else have j := k - 1;
        if j < 3 * 0 then
          if j % 3 = 0 then Real.trigCos (j / 3 + 1) θ
          else if j % 3 = 1 then Real.trigSin (j / 3 + 1) θ
          else Real.trigThetaSin (j / 3 + 1) θ
        else if j < 2 * 0 + n then Real.trigCos (j - 2 * 0 + 1) θ
        else Real.trigSin (n - (j - (2 * 0 + n))) θ) * |1 + ρ - cos θ| ^ α =
      cos (↑k * θ) * |1 + ρ - cos θ| ^ α
    by_cases hk0 : k = 0
    · simp [hk0]
    · simp only [hk0, ↓reduceIte, Nat.mul_zero, Nat.sub_zero, Nat.zero_add,
        show ¬ k - 1 < 0 by omega, show k - 1 < n by dsimp [k, n]; omega, Real.trigCos_apply]
      rw [show k - 1 + 1 = k by omega]

/-- Exact linear dictionary between `prop5TupleEval` at `(β₁ = 1, β₂ = 0)` and
`Fin.cons 1 (prop35TupleII ϑ m (2 * m - 1) α)` (length `7 * m - 1` for `1 ≤ m`). -/
theorem prop5TupleEval_eq_sum_tupleII (ϑ : ℝ) {m : ℕ} (hm : 1 ≤ m) (α ρ : ℝ)
    (c : Fin (m + 3 * (2 * m - 1) + 2) → ℝ) :
    let p₂₀ := c 0
    let η : ℕ → ℝ := fun k ↦ if h : 1 ≤ k ∧ k ≤ m - 1 then c ⟨3 * k + 1, by omega⟩ else 0
    let lam : ℕ → ℝ := fun k ↦
      if h : 1 ≤ k ∧ k ≤ m - 1 then c ⟨3 * k, by omega⟩
      else if h2 : m ≤ k ∧ k ≤ 2 * m - 1 then c ⟨6 * m - 2 - k, by omega⟩
      else 0
    let μ₁ : ℕ → ℝ := fun k ↦
      if k = 0 then c 1
      else if h : 1 ≤ k ∧ k ≤ m - 1 then c ⟨3 * k - 1, by omega⟩
      else if h2 : m ≤ k ∧ k ≤ 2 * m - 1 then c ⟨2 * m - 1 + k, by omega⟩
      else 0
    let μ₂ : ℕ → ℝ := fun k ↦ if h : k ≤ 2 * m - 1 then c ⟨5 * m - 1 + k, by omega⟩ else 0
    prop5TupleEval ϑ m α p₂₀ 1 0 η lam μ₁ μ₂ ρ =
      ∑ i : Fin (m + 3 * (2 * m - 1) + 2),
        c i * Fin.cons (α := fun _ ↦ ℝ → ℝ) (fun _ : ℝ ↦ (1 : ℝ))
          (prop35TupleII ϑ m (2 * m - 1) α) i ρ := by
  intro p₂₀ η lam μ₁ μ₂
  let N := m + 3 * (2 * m - 1) + 1
  have hN : N = 7 * m - 2 := by dsimp [N]; omega
  rw [Fin.sum_univ_succ]
  have hF0 : Fin.cons (α := fun _ ↦ ℝ → ℝ) (fun _ : ℝ ↦ (1 : ℝ))
      (prop35TupleII ϑ m (2 * m - 1) α) 0 ρ = 1 := rfl
  rw [hF0, mul_one]
  let term : ℕ → ℝ := fun j ↦
    if hj : j < N then
      c ⟨j + 1, by omega⟩ * prop35TupleII ϑ m (2 * m - 1) α ⟨j, hj⟩ ρ
    else 0
  have hsum_rng : (∑ i : Fin N,
      c i.succ * Fin.cons (α := fun _ ↦ ℝ → ℝ) (fun _ : ℝ ↦ (1 : ℝ))
        (prop35TupleII ϑ m (2 * m - 1) α) i.succ ρ) =
      ∑ j ∈ Finset.range N, term j := by
    trans ∑ i : Fin N, term i.1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [term]
      rw [dite_eq_left i.isLt]
      rfl
    · exact Fin.sum_univ_eq_sum_range term N
  have hsplit : N = 1 + 3 * (m - 1) + m + m + 2 * m := by omega
  rw [hsum_rng, hsplit, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add,
    Finset.sum_range_add]
  have hb0 : (∑ j ∈ Finset.range 1, term j) = μ₁ 0 * integCos 0 0 ϑ ρ α := by
    rw [Finset.sum_range_one]
    dsimp only [term]
    rw [dite_eq_left (by omega : 0 < N), prop35TupleII_eval ϑ hm]
    simp [μ₁]
  have hb_tri : (∑ j ∈ Finset.range (3 * (m - 1)), term (1 + j)) =
      ∑ k ∈ Finset.Icc 1 (m - 1),
        (μ₁ k * integCos k 0 ϑ ρ α + lam k * integSin k 0 ϑ ρ α +
          η k * integThetaSin k 0 ϑ ρ α) := by
    have hrange : (∑ j ∈ Finset.range (3 * (m - 1)), term (1 + j)) =
        ∑ q ∈ Finset.range (m - 1),
          (term (1 + 3 * q) + term (1 + 3 * q + 1) + term (1 + 3 * q + 2)) := by
      induction (m - 1) with
      | zero => simp
      | succ d ih =>
        rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        ring
    rw [hrange]
    refine Finset.sum_bij (fun q _ ↦ q + 1)
      (fun q hq ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hq; omega⟩)
      (fun q₁ _ q₂ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
        by have := Finset.mem_Icc.mp hk; omega⟩)
      fun q hq ↦ ?_
    have hq' := Finset.mem_range.mp hq
    have hd0 : term (1 + 3 * q) = μ₁ (q + 1) * integCos (q + 1) 0 ϑ ρ α := by
      dsimp only [term]
      rw [dite_eq_left (by omega : 1 + 3 * q < N), prop35TupleII_eval ϑ hm]
      have h0 : 1 + 3 * q ≠ 0 := by omega
      have h1 : 1 + 3 * q < 3 * (m - 1) + 1 := by omega
      have hqdiv : (1 + 3 * q - 1) / 3 + 1 = q + 1 := by omega
      have hrm : (1 + 3 * q - 1) % 3 = 0 := by omega
      rw [ite_eq_right h0, ite_eq_left h1]; dsimp only
      rw [hqdiv, hrm, ite_eq_left rfl]
      congr 1
      dsimp only [μ₁]
      rw [ite_eq_right (by omega : q + 1 ≠ 0), dite_eq_left (by omega : 1 ≤ q + 1 ∧ q + 1 ≤ m - 1)]
      exact congrArg c (Fin.ext (by simp; omega))
    have hd1 : term (1 + 3 * q + 1) = lam (q + 1) * integSin (q + 1) 0 ϑ ρ α := by
      dsimp only [term]
      rw [dite_eq_left (by omega : 1 + 3 * q + 1 < N), prop35TupleII_eval ϑ hm]
      have h0 : 1 + 3 * q + 1 ≠ 0 := by omega
      have h1 : 1 + 3 * q + 1 < 3 * (m - 1) + 1 := by omega
      have hqdiv : (1 + 3 * q + 1 - 1) / 3 + 1 = q + 1 := by omega
      have hrm0 : (1 + 3 * q + 1 - 1) % 3 ≠ 0 := by omega
      have hrm1 : (1 + 3 * q + 1 - 1) % 3 = 1 := by omega
      rw [ite_eq_right h0, ite_eq_left h1]; dsimp only
      rw [hqdiv, ite_eq_right hrm0, ite_eq_left hrm1]
      congr 1
      dsimp only [lam]
      rw [dite_eq_left (by omega : 1 ≤ q + 1 ∧ q + 1 ≤ m - 1)]
      exact congrArg c (Fin.ext (by simp; omega))
    have hd2 : term (1 + 3 * q + 2) = η (q + 1) * integThetaSin (q + 1) 0 ϑ ρ α := by
      dsimp only [term]
      rw [dite_eq_left (by omega : 1 + 3 * q + 2 < N), prop35TupleII_eval ϑ hm]
      have h0 : 1 + 3 * q + 2 ≠ 0 := by omega
      have h1 : 1 + 3 * q + 2 < 3 * (m - 1) + 1 := by omega
      have hqdiv : (1 + 3 * q + 2 - 1) / 3 + 1 = q + 1 := by omega
      have hrm0 : (1 + 3 * q + 2 - 1) % 3 ≠ 0 := by omega
      have hrm1 : (1 + 3 * q + 2 - 1) % 3 ≠ 1 := by omega
      rw [ite_eq_right h0, ite_eq_left h1]; dsimp only
      rw [hqdiv, ite_eq_right hrm0, ite_eq_right hrm1]
      congr 1
      dsimp only [η]
      rw [dite_eq_left (by omega : 1 ≤ q + 1 ∧ q + 1 ≤ m - 1)]
      exact congrArg c (Fin.ext (by simp; omega))
    rw [hd0, hd1, hd2]
  have hb_cm : (∑ j ∈ Finset.range m, term (1 + 3 * (m - 1) + j)) =
      ∑ k ∈ Finset.Icc m (2 * m - 1), μ₁ k * integCos k 0 ϑ ρ α := by
    refine Finset.sum_bij (fun j _ ↦ m + j)
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
      (fun j₁ _ j₂ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - m, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
        by have := Finset.mem_Icc.mp hk; omega⟩)
      fun j hj ↦ ?_
    have hj' := Finset.mem_range.mp hj
    dsimp only [term]
    rw [dite_eq_left (by omega : 1 + 3 * (m - 1) + j < N), prop35TupleII_eval ϑ hm]
    have h0 : 1 + 3 * (m - 1) + j ≠ 0 := by omega
    have h1 : ¬ 1 + 3 * (m - 1) + j < 3 * (m - 1) + 1 := by omega
    have h2 : 1 + 3 * (m - 1) + j < 4 * m - 2 := by omega
    rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2,
      show 1 + 3 * (m - 1) + j - 2 * (m - 1) = m + j by omega]
    congr 1
    dsimp only [μ₁]
    rw [ite_eq_right (by omega : m + j ≠ 0),
      dite_eq_right (by omega : ¬ (1 ≤ m + j ∧ m + j ≤ m - 1)),
      dite_eq_left (by omega : m ≤ m + j ∧ m + j ≤ 2 * m - 1)]
    exact congrArg c (Fin.ext (by simp; omega))
  have hb_sm : (∑ j ∈ Finset.range m, term (1 + 3 * (m - 1) + m + j)) =
      ∑ k ∈ Finset.Icc m (2 * m - 1), lam k * integSin k 0 ϑ ρ α := by
    refine Finset.sum_bij (fun j _ ↦ 2 * m - 1 - j)
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hj; omega, by omega⟩)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by
        have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega)
      (fun k hk ↦ ⟨2 * m - 1 - k, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
        by have := Finset.mem_Icc.mp hk; omega⟩)
      fun j hj ↦ ?_
    have hj' := Finset.mem_range.mp hj
    dsimp only [term]
    rw [dite_eq_left (by omega : 1 + 3 * (m - 1) + m + j < N), prop35TupleII_eval ϑ hm]
    have h0 : 1 + 3 * (m - 1) + m + j ≠ 0 := by omega
    have h1 : ¬ 1 + 3 * (m - 1) + m + j < 3 * (m - 1) + 1 := by omega
    have h2 : ¬ 1 + 3 * (m - 1) + m + j < 4 * m - 2 := by omega
    have h3 : 1 + 3 * (m - 1) + m + j < 5 * m - 2 := by omega
    rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3,
      show 2 * m - 1 - (1 + 3 * (m - 1) + m + j - (4 * m - 2)) = 2 * m - 1 - j by omega]
    congr 1
    dsimp only [lam]
    rw [dite_eq_right (by omega : ¬ (1 ≤ 2 * m - 1 - j ∧ 2 * m - 1 - j ≤ m - 1)),
      dite_eq_left (by omega : m ≤ 2 * m - 1 - j ∧ 2 * m - 1 - j ≤ 2 * m - 1)]
    exact congrArg c (Fin.ext (by simp; omega))
  have hb_c2 : (∑ j ∈ Finset.range (2 * m), term (1 + 3 * (m - 1) + m + m + j)) =
      ∑ k ∈ Finset.range (2 * m), μ₂ k * integCos k ϑ π ρ α := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_range.mp hj
    dsimp only [term]
    rw [dite_eq_left (by omega : 1 + 3 * (m - 1) + m + m + j < N), prop35TupleII_eval ϑ hm]
    have h0 : 1 + 3 * (m - 1) + m + m + j ≠ 0 := by omega
    have h1 : ¬ 1 + 3 * (m - 1) + m + m + j < 3 * (m - 1) + 1 := by omega
    have h2 : ¬ 1 + 3 * (m - 1) + m + m + j < 4 * m - 2 := by omega
    have h3 : ¬ 1 + 3 * (m - 1) + m + m + j < 5 * m - 2 := by omega
    rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
      show 1 + 3 * (m - 1) + m + m + j - (5 * m - 2) = j by omega]
    congr 1
    dsimp only [μ₂]
    rw [dite_eq_left (by omega : j ≤ 2 * m - 1)]
    exact congrArg c (Fin.ext (by simp; omega))
  rw [hb0, hb_tri, hb_cm, hb_sm, hb_c2]
  have hcos_split : (∑ k ∈ Finset.range (2 * m), μ₁ k * integCos k 0 ϑ ρ α) =
      μ₁ 0 * integCos 0 0 ϑ ρ α +
      (∑ k ∈ Finset.Icc 1 (m - 1), μ₁ k * integCos k 0 ϑ ρ α) +
      (∑ k ∈ Finset.Icc m (2 * m - 1), μ₁ k * integCos k 0 ϑ ρ α) := by
    rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < 2 * m),
      show Finset.Ico 1 (2 * m) = Finset.Icc 1 (2 * m - 1) by ext k; simp; omega]
    have hpart : Finset.Icc 1 (2 * m - 1) = Finset.Icc 1 (m - 1) ∪ Finset.Icc m (2 * m - 1) := by
      ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 (m - 1)) (Finset.Icc m (2 * m - 1)) :=
      Finset.disjoint_left.mpr fun k h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega
    rw [hpart, Finset.sum_union hdisj]; ring
  have hsin_split : (∑ k ∈ Finset.Icc 1 (2 * m - 1), lam k * integSin k 0 ϑ ρ α) =
      (∑ k ∈ Finset.Icc 1 (m - 1), lam k * integSin k 0 ϑ ρ α) +
      (∑ k ∈ Finset.Icc m (2 * m - 1), lam k * integSin k 0 ϑ ρ α) := by
    have hpart : Finset.Icc 1 (2 * m - 1) = Finset.Icc 1 (m - 1) ∪ Finset.Icc m (2 * m - 1) := by
      ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 (m - 1)) (Finset.Icc m (2 * m - 1)) :=
      Finset.disjoint_left.mpr fun k h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega
    rw [hpart, Finset.sum_union hdisj]
  rw [prop5TupleEval_apply]
  simp only [one_mul, zero_mul, add_zero, mul_zero, sub_zero, Finset.sum_add_distrib]
  rw [hcos_split, hsin_split]
  ring

private lemma prop35TupleIII_eval (ϑ : ℝ) {m : ℕ} (hm : 1 ≤ m) (α ρ : ℝ)
    (i : Fin (3 * m + 3 * (2 * m - 1) - 1)) :
    prop35TupleIII ϑ m (2 * m - 1) α i ρ =
      if hi : i.1 < 5 * m - 2 then
        prop35TupleII ϑ m (2 * m - 1) α ⟨i.1, by omega⟩ ρ
      else
        let j := i.1 - (5 * m - 2)
        if j = 0 then integCos 0 ϑ π ρ α
        else if j - 1 < 3 * (m - 1) then
          let q := (j - 1) / 3 + 1
          let r := (j - 1) % 3
          if r = 0 then integCos q ϑ π ρ α
          else if r = 1 then integSin q ϑ π ρ α
          else integThetaSin q ϑ π ρ α
        else integCos (j - 2 * (m - 1)) ϑ π ρ α := by
  let n := 2 * m - 1
  have hmn : m ≤ n := by dsimp [n]; omega
  let L₁ := 2 * (m - 1) + n + (n - (m - 1)) + 1
  have hL₁ : L₁ = 5 * m - 2 := by dsimp [L₁, n]; omega
  by_cases hi : i.1 < 5 * m - 2
  · rw [dite_eq_left hi, prop35TupleIII_apply hm hmn, prop35TupleII_apply hm hmn]
    have h1 : Fin.cast (by omega : 3 * m + 3 * n - 1 = L₁ + (2 * (m - 1) + n + (n - n) + 1)) i =
        Fin.castAdd _ ⟨i.1, by omega⟩ := Fin.ext rfl
    have h2 : Fin.cast (by omega : m + 3 * n + 1 = L₁ + (2 * 0 + n + (n - n) + 1))
        ⟨i.1, by omega⟩ = Fin.castAdd _ ⟨i.1, by omega⟩ := Fin.ext rfl
    rw [h1, h2, prop35TupleSplit_apply_left, prop35TupleSplit_apply_left]
  · rw [dite_eq_right hi, prop35TupleIII_apply hm hmn]
    have h1 : Fin.cast (by omega : 3 * m + 3 * n - 1 = L₁ + (2 * (m - 1) + n + (n - n) + 1)) i =
        Fin.natAdd L₁ ⟨i.1 - (5 * m - 2), by omega⟩ := Fin.ext (by simp; omega)
    rw [h1, prop35TupleSplit_apply_right, trigThetaSinIntegralTuple_apply]
    dsimp only
    split_ifs with hj0 htri hr0 hr1
    · rw [integCos_apply]; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      simp [Real.trigThetaSinTuple_apply, hj0]
    · rw [integCos_apply]; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      simp [Real.trigThetaSinTuple_apply, hj0, htri, hr0]
    · rw [integSin_apply]; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      simp [Real.trigThetaSinTuple_apply, hj0, htri, hr1]
    · rw [integThetaSin_apply]; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      simp [Real.trigThetaSinTuple_apply, hj0, htri, hr0, hr1]
    · rw [integCos_apply]; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [Real.trigThetaSinTuple_apply]
      have hlt : i.1 - (5 * m - 2) - 1 < 2 * (m - 1) + n := by dsimp [n]; omega
      simp only [hj0, ↓reduceIte, htri, hlt]
      rw [Real.trigCos_apply, show i.1 - (5 * m - 2) - 1 - 2 * (m - 1) + 1 =
        i.1 - (5 * m - 2) - 2 * (m - 1) by omega]

/-- Any `prop5TupleEval` linear combination belongs to the span of
`Fin.cons 1 (prop35TupleIII ϑ m (2 * m - 1) α)` with constant-term coefficient `c 0 = p₂₀`. -/
theorem prop5TupleEval_eq_sum_tupleIII_p20 (ϑ : ℝ) {m : ℕ} (hm : 1 ≤ m) (α p₂₀ β₁ β₂ : ℝ)
    (η lam μ₁ μ₂ : ℕ → ℝ) :
    ∃ c : Fin ((3 * m + 3 * (2 * m - 1) - 1) + 1) → ℝ, c 0 = p₂₀ ∧ ∀ ρ : ℝ,
      prop5TupleEval ϑ m α p₂₀ β₁ β₂ η lam μ₁ μ₂ ρ =
        ∑ i : Fin ((3 * m + 3 * (2 * m - 1) - 1) + 1),
          c i * Fin.cons (α := fun _ ↦ ℝ → ℝ) (fun _ : ℝ ↦ (1 : ℝ))
            (prop35TupleIII ϑ m (2 * m - 1) α) i ρ := by
  let N₃ := 3 * m + 3 * (2 * m - 1) - 1
  have hN₃ : N₃ = 9 * m - 4 := by dsimp [N₃]; omega
  let c0 : Fin (m + 3 * (2 * m - 1) + 2) → ℝ := fun i ↦
    if i.1 = 0 then p₂₀
    else if i.1 = 1 then μ₁ 0
    else if i.1 < 3 * (m - 1) + 2 then
      let q := (i.1 - 2) / 3 + 1
      let r := (i.1 - 2) % 3
      if r = 0 then μ₁ q else if r = 1 then lam q else β₁ * η q
    else if i.1 < 4 * m - 1 then μ₁ (i.1 - 2 * (m - 1) - 1)
    else if i.1 < 5 * m - 1 then lam (2 * m - 1 - (i.1 - (4 * m - 1)))
    else 0
  let tail : Fin N₃ → ℝ := fun i ↦
    if hi : i.1 < 5 * m - 2 then c0 ⟨i.1 + 1, by omega⟩
    else
      let j := i.1 - (5 * m - 2)
      if j = 0 then μ₂ 0
      else if j - 1 < 3 * (m - 1) then
        let q := (j - 1) / 3 + 1
        let r := (j - 1) % 3
        if r = 0 then μ₂ q else if r = 1 then -(π * β₂ * η q) else β₂ * η q
      else μ₂ (j - 2 * (m - 1))
  let c : Fin (N₃ + 1) → ℝ := Fin.cons p₂₀ tail
  refine ⟨c, rfl, fun ρ ↦ ?_⟩
  rw [Fin.sum_univ_succ]
  have hF0 : Fin.cons (α := fun _ ↦ ℝ → ℝ) (fun _ : ℝ ↦ (1 : ℝ))
      (prop35TupleIII ϑ m (2 * m - 1) α) 0 ρ = 1 := rfl
  rw [hF0, show c 0 = p₂₀ from rfl, mul_one]
  let term₃ : ℕ → ℝ := fun i ↦
    if hi : i < N₃ then tail ⟨i, hi⟩ * prop35TupleIII ϑ m (2 * m - 1) α ⟨i, hi⟩ ρ else 0
  have hsum_rng : (∑ i : Fin N₃, c i.succ * Fin.cons (α := fun _ ↦ ℝ → ℝ)
        (fun _ : ℝ ↦ (1 : ℝ)) (prop35TupleIII ϑ m (2 * m - 1) α) i.succ ρ) =
      ∑ i ∈ Finset.range N₃, term₃ i := by
    trans ∑ i : Fin N₃, term₃ i.1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [term₃]
      rw [dite_eq_left i.isLt]; rfl
    · exact Fin.sum_univ_eq_sum_range term₃ N₃
  have hsp : N₃ = (5 * m - 2) + (1 + 3 * (m - 1) + m) := by omega
  rw [hsum_rng, hsp, Finset.sum_range_add]
  have hleft : (∑ i ∈ Finset.range (5 * m - 2), term₃ i) =
      μ₁ 0 * integCos 0 0 ϑ ρ α +
      (∑ k ∈ Finset.Icc 1 (m - 1),
        (μ₁ k * integCos k 0 ϑ ρ α + lam k * integSin k 0 ϑ ρ α +
          (β₁ * η k) * integThetaSin k 0 ϑ ρ α)) +
      (∑ k ∈ Finset.Icc m (2 * m - 1),
        (μ₁ k * integCos k 0 ϑ ρ α + lam k * integSin k 0 ϑ ρ α)) := by
    let term₂ := prop5TupleEval_eq_sum_tupleII ϑ hm α ρ c0
    let N₂ := m + 3 * (2 * m - 1) + 1
    let sumTerm₂ : ℕ → ℝ := fun i ↦
      if hi : i < N₂ then
        c0 ⟨i + 1, by omega⟩ * prop35TupleII ϑ m (2 * m - 1) α ⟨i, hi⟩ ρ
      else 0
    have hsub₂ : (∑ i ∈ Finset.range (5 * m - 2), term₃ i) =
        ∑ i ∈ Finset.range (5 * m - 2), sumTerm₂ i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' := Finset.mem_range.mp hi
      dsimp only [term₃, tail, sumTerm₂]
      rw [dite_eq_left (by omega : i < N₃), dite_eq_left hi',
        dite_eq_left (by dsimp [N₂]; omega : i < N₂),
        prop35TupleIII_eval ϑ hm, dite_eq_left hi']
    rw [hsub₂]
    have hc2_0 : ∀ k (hk' : k < 2 * m), c0 ⟨5 * m - 1 + k, by omega⟩ = 0 := fun k hk' ↦ by
      dsimp only [c0]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]
    have hc0_sum : p₂₀ + (∑ i ∈ Finset.range (5 * m - 2), sumTerm₂ i) =
        ∑ i : Fin (m + 3 * (2 * m - 1) + 2),
          c0 i * Fin.cons (α := fun _ ↦ ℝ → ℝ) (fun _ : ℝ ↦ (1 : ℝ))
            (prop35TupleII ϑ m (2 * m - 1) α) i ρ := by
      rw [Fin.sum_univ_succ]
      have h0 : c0 0 * Fin.cons (α := fun _ ↦ ℝ → ℝ) (fun _ : ℝ ↦ (1 : ℝ))
          (prop35TupleII ϑ m (2 * m - 1) α) 0 ρ = p₂₀ := by simp [c0]
      rw [h0]
      congr 1
      have heq₂ : (∑ i : Fin N₂, c0 i.succ * Fin.cons (α := fun _ ↦ ℝ → ℝ)
            (fun _ : ℝ ↦ (1 : ℝ)) (prop35TupleII ϑ m (2 * m - 1) α) i.succ ρ) =
          ∑ j ∈ Finset.range N₂, sumTerm₂ j := by
        trans ∑ i : Fin N₂, sumTerm₂ i.1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [sumTerm₂]
          rw [dite_eq_left i.isLt]; rfl
        · exact Fin.sum_univ_eq_sum_range sumTerm₂ N₂
      rw [heq₂, show N₂ = (5 * m - 2) + 2 * m by dsimp [N₂]; omega, Finset.sum_range_add]
      have hzero_tail : (∑ k ∈ Finset.range (2 * m), sumTerm₂ (5 * m - 2 + k)) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hk' := Finset.mem_range.mp hk
          dsimp only [sumTerm₂]
          rw [dite_eq_left (by dsimp [N₂]; omega : 5 * m - 2 + k < N₂),
            show (⟨5 * m - 2 + k + 1, by omega⟩ : Fin (m + 3 * (2 * m - 1) + 2)) =
              ⟨5 * m - 1 + k, by omega⟩ from Fin.ext (by simp; omega), hc2_0 k hk', zero_mul]
      rw [hzero_tail, add_zero]
    rw [← hc0_sum] at term₂
    have hsimp_eval : p₂₀ + (∑ i ∈ Finset.range (5 * m - 2), sumTerm₂ i) =
        p₂₀ + μ₁ 0 * integCos 0 0 ϑ ρ α +
        (∑ k ∈ Finset.Icc 1 (m - 1),
          (μ₁ k * integCos k 0 ϑ ρ α + lam k * integSin k 0 ϑ ρ α +
            (β₁ * η k) * integThetaSin k 0 ϑ ρ α)) +
        (∑ k ∈ Finset.Icc m (2 * m - 1),
          (μ₁ k * integCos k 0 ϑ ρ α + lam k * integSin k 0 ϑ ρ α)) := by
      rw [← term₂, prop5TupleEval_apply]
      simp only [one_mul, zero_mul, add_zero, mul_zero, sub_zero]
      have h0 : c0 0 = p₂₀ := rfl
      have hμ₂ : ∀ k ∈ Finset.range (2 * m),
          (if h : k ≤ 2 * m - 1 then c0 ⟨5 * m - 1 + k, by omega⟩ else 0) = 0 := fun k hk ↦ by
        have hk' := Finset.mem_range.mp hk
        rw [dite_eq_left (by omega : k ≤ 2 * m - 1), hc2_0 k hk']
      have hc0_μ₁ : ∀ k, (if k = 0 then c0 1
          else if h : 1 ≤ k ∧ k ≤ m - 1 then c0 ⟨3 * k - 1, by omega⟩
          else if h2 : m ≤ k ∧ k ≤ 2 * m - 1 then c0 ⟨2 * m - 1 + k, by omega⟩
          else 0) = if k ≤ 2 * m - 1 then μ₁ k else 0 := fun k ↦ by
        rcases eq_or_ne k 0 with rfl | hk0
        · simp [c0]
        · rw [ite_eq_right hk0]
          by_cases hkm1 : k ≤ m - 1
          · rw [dite_eq_left (⟨Nat.pos_of_ne_zero hk0, hkm1⟩ : 1 ≤ k ∧ k ≤ m - 1),
              ite_eq_left (by omega : k ≤ 2 * m - 1)]
            dsimp only [c0]
            have h1 : 3 * k - 1 ≠ 0 := by omega
            have h2 : 3 * k - 1 ≠ 1 := by omega
            have h3 : 3 * k - 1 < 3 * (m - 1) + 2 := by omega
            have hq : (3 * k - 1 - 2) / 3 + 1 = k := by omega
            have hr : (3 * k - 1 - 2) % 3 = 0 := by omega
            rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
            rw [hq, hr, ite_eq_left rfl]
          · by_cases hkm : k ≤ 2 * m - 1
            · rw [dite_eq_right (by omega : ¬ (1 ≤ k ∧ k ≤ m - 1)),
                dite_eq_left (by omega : m ≤ k ∧ k ≤ 2 * m - 1),
                ite_eq_left hkm]
              dsimp only [c0]
              have h1 : 2 * m - 1 + k ≠ 0 := by omega
              have h2 : 2 * m - 1 + k ≠ 1 := by omega
              have h3 : ¬ 2 * m - 1 + k < 3 * (m - 1) + 2 := by omega
              have h4 : 2 * m - 1 + k < 4 * m - 1 := by omega
              rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4,
                show 2 * m - 1 + k - 2 * (m - 1) - 1 = k by omega]
            · rw [dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_right hkm]
      have hc0_lam : ∀ k ∈ Finset.Icc 1 (2 * m - 1),
          (if h : 1 ≤ k ∧ k ≤ m - 1 then c0 ⟨3 * k, by omega⟩
          else if h2 : m ≤ k ∧ k ≤ 2 * m - 1 then c0 ⟨6 * m - 2 - k, by omega⟩ else 0) = lam k := by
        intro k hk
        have hk' := Finset.mem_Icc.mp hk
        by_cases hkm1 : k ≤ m - 1
        · rw [dite_eq_left ⟨hk'.1, hkm1⟩]
          dsimp only [c0]
          have h1 : 3 * k ≠ 0 := by omega
          have h2 : 3 * k ≠ 1 := by omega
          have h3 : 3 * k < 3 * (m - 1) + 2 := by omega
          have hq : (3 * k - 2) / 3 + 1 = k := by omega
          have hr : (3 * k - 2) % 3 = 1 := by omega
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
          rw [hq, hr, ite_eq_right (by decide : (1 : ℕ) ≠ 0), ite_eq_left rfl]
        · rw [dite_eq_right (by omega : ¬ (1 ≤ k ∧ k ≤ m - 1)),
            dite_eq_left (⟨by omega, hk'.2⟩ : m ≤ k ∧ k ≤ 2 * m - 1)]
          dsimp only [c0]
          have h1 : 6 * m - 2 - k ≠ 0 := by omega
          have h2 : 6 * m - 2 - k ≠ 1 := by omega
          have h3 : ¬ 6 * m - 2 - k < 3 * (m - 1) + 2 := by omega
          have h4 : ¬ 6 * m - 2 - k < 4 * m - 1 := by omega
          have h5 : 6 * m - 2 - k < 5 * m - 1 := by omega
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left h5,
            show 2 * m - 1 - (6 * m - 2 - k - (4 * m - 1)) = k by omega]
      have hc0_η : ∀ k ∈ Finset.Icc 1 (m - 1),
          (if h : 1 ≤ k ∧ k ≤ m - 1 then c0 ⟨3 * k + 1, by omega⟩ else 0) = β₁ * η k := by
        intro k hk
        have hk' := Finset.mem_Icc.mp hk
        rw [dite_eq_left hk']
        dsimp only [c0]
        have h1 : 3 * k + 1 ≠ 0 := by omega
        have h2 : 3 * k + 1 ≠ 1 := by omega
        have h3 : 3 * k + 1 < 3 * (m - 1) + 2 := by omega
        have hq : (3 * k + 1 - 2) / 3 + 1 = k := by omega
        have hr : (3 * k + 1 - 2) % 3 = 2 := by omega
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
        rw [hq, hr, ite_eq_right (by decide : (2 : ℕ) ≠ 0),
          ite_eq_right (by decide : (2 : ℕ) ≠ 1)]
      have hsec' : (∑ k ∈ Finset.Icc 1 (m - 1),
            (if h : 1 ≤ k ∧ k ≤ m - 1 then c0 ⟨3 * k + 1, by omega⟩ else 0) *
              integThetaSin k 0 ϑ ρ α) =
          ∑ k ∈ Finset.Icc 1 (m - 1), (β₁ * η k) * integThetaSin k 0 ϑ ρ α :=
        Finset.sum_congr rfl fun k hk ↦ by rw [hc0_η k hk]
      have hsin' : (∑ k ∈ Finset.Icc 1 (2 * m - 1),
            (if h : 1 ≤ k ∧ k ≤ m - 1 then c0 ⟨3 * k, by omega⟩
            else if h2 : m ≤ k ∧ k ≤ 2 * m - 1 then c0 ⟨6 * m - 2 - k, by omega⟩ else 0) *
              integSin k 0 ϑ ρ α) =
          (∑ k ∈ Finset.Icc 1 (m - 1), lam k * integSin k 0 ϑ ρ α) +
          ∑ k ∈ Finset.Icc m (2 * m - 1), lam k * integSin k 0 ϑ ρ α := by
        have hpart :
            Finset.Icc 1 (2 * m - 1) = Finset.Icc 1 (m - 1) ∪ Finset.Icc m (2 * m - 1) := by
          ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
        have hdisj : Disjoint (Finset.Icc 1 (m - 1)) (Finset.Icc m (2 * m - 1)) :=
          Finset.disjoint_left.mpr fun k h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega
        rw [Finset.sum_congr rfl (fun k hk ↦ by rw [hc0_lam k hk]), hpart, Finset.sum_union hdisj]
      have hcos' : (∑ k ∈ Finset.range (2 * m),
            ((if k = 0 then c0 1
              else if h : 1 ≤ k ∧ k ≤ m - 1 then c0 ⟨3 * k - 1, by omega⟩
              else if h2 : m ≤ k ∧ k ≤ 2 * m - 1 then c0 ⟨2 * m - 1 + k, by omega⟩ else 0) *
                integCos k 0 ϑ ρ α +
              (if h : k ≤ 2 * m - 1 then c0 ⟨5 * m - 1 + k, by omega⟩ else 0) *
                integCos k ϑ π ρ α)) =
          μ₁ 0 * integCos 0 0 ϑ ρ α +
          (∑ k ∈ Finset.Icc 1 (m - 1), μ₁ k * integCos k 0 ϑ ρ α) +
          ∑ k ∈ Finset.Icc m (2 * m - 1), μ₁ k * integCos k 0 ϑ ρ α := by
        have hzero : ∀ k ∈ Finset.range (2 * m),
            (if h : k ≤ 2 * m - 1 then c0 ⟨5 * m - 1 + k, by omega⟩ else 0) *
              integCos k ϑ π ρ α = 0 := fun k hk ↦ by rw [hμ₂ k hk, zero_mul]
        have hsum_c : (∑ k ∈ Finset.range (2 * m),
              ((if k = 0 then c0 1
                else if h : 1 ≤ k ∧ k ≤ m - 1 then c0 ⟨3 * k - 1, by omega⟩
                else if h2 : m ≤ k ∧ k ≤ 2 * m - 1 then c0 ⟨2 * m - 1 + k, by omega⟩ else 0) *
                  integCos k 0 ϑ ρ α +
                (if h : k ≤ 2 * m - 1 then c0 ⟨5 * m - 1 + k, by omega⟩ else 0) *
                  integCos k ϑ π ρ α)) =
            ∑ k ∈ Finset.range (2 * m), μ₁ k * integCos k 0 ϑ ρ α :=
          Finset.sum_congr rfl fun k hk ↦ by
            have hk' := Finset.mem_range.mp hk
            rw [hzero k hk, add_zero, hc0_μ₁ k, ite_eq_left (by omega : k ≤ 2 * m - 1)]
        rw [hsum_c, Finset.sum_range_eq_add_Ico _ (by omega : 0 < 2 * m),
          show Finset.Ico 1 (2 * m) = Finset.Icc 1 (2 * m - 1) by ext k; simp; omega]
        have hpart :
            Finset.Icc 1 (2 * m - 1) = Finset.Icc 1 (m - 1) ∪ Finset.Icc m (2 * m - 1) := by
          ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
        have hdisj : Disjoint (Finset.Icc 1 (m - 1)) (Finset.Icc m (2 * m - 1)) :=
          Finset.disjoint_left.mpr fun k h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega
        rw [hpart, Finset.sum_union hdisj]; ring
      rw [h0, hsec', hsin', hcos']
      simp_rw [Finset.sum_add_distrib]
      ring
    linarith
  have hright : (∑ j ∈ Finset.range (1 + 3 * (m - 1) + m), term₃ (5 * m - 2 + j)) =
      (∑ k ∈ Finset.Icc 1 (m - 1), (β₂ * η k) * integThetaSin k ϑ π ρ α) -
      π * β₂ * (∑ k ∈ Finset.Icc 1 (m - 1), η k * integSin k ϑ π ρ α) +
      ∑ k ∈ Finset.range (2 * m), μ₂ k * integCos k ϑ π ρ α := by
    rw [Finset.sum_range_add, Finset.sum_range_add]
    have hr0 : (∑ j ∈ Finset.range 1, term₃ (5 * m - 2 + j)) = μ₂ 0 * integCos 0 ϑ π ρ α := by
      rw [Finset.sum_range_one, add_zero]
      dsimp only [term₃, tail]
      rw [dite_eq_left (by omega : 5 * m - 2 < N₃),
        dite_eq_right (by omega : ¬ 5 * m - 2 < 5 * m - 2), prop35TupleIII_eval ϑ hm]
      simp
    have hr_tri : (∑ j ∈ Finset.range (3 * (m - 1)), term₃ (5 * m - 2 + (1 + j))) =
        ∑ k ∈ Finset.Icc 1 (m - 1),
          (μ₂ k * integCos k ϑ π ρ α - (π * β₂ * η k) * integSin k ϑ π ρ α +
            (β₂ * η k) * integThetaSin k ϑ π ρ α) := by
      have hrange : (∑ j ∈ Finset.range (3 * (m - 1)), term₃ (5 * m - 2 + (1 + j))) =
          ∑ q ∈ Finset.range (m - 1),
            (term₃ (5 * m - 2 + (1 + 3 * q)) + term₃ (5 * m - 2 + (1 + 3 * q + 1)) +
              term₃ (5 * m - 2 + (1 + 3 * q + 2))) := by
        induction (m - 1) with
        | zero => simp
        | succ d ih =>
          rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
          ring
      rw [hrange]
      refine Finset.sum_bij (fun q _ ↦ q + 1)
        (fun q hq ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hq; omega⟩)
        (fun q₁ _ q₂ _ h ↦ by omega)
        (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
          by have := Finset.mem_Icc.mp hk; omega⟩)
        fun q hq ↦ ?_
      have hq' := Finset.mem_range.mp hq
      have ht0 : term₃ (5 * m - 2 + (1 + 3 * q)) = μ₂ (q + 1) * integCos (q + 1) ϑ π ρ α := by
        dsimp only [term₃, tail]
        rw [dite_eq_left (by omega : 5 * m - 2 + (1 + 3 * q) < N₃),
          dite_eq_right (by omega : ¬ 5 * m - 2 + (1 + 3 * q) < 5 * m - 2),
          prop35TupleIII_eval ϑ hm,
          dite_eq_right (by omega : ¬ 5 * m - 2 + (1 + 3 * q) < 5 * m - 2)]
        dsimp only
        simp_rw [Nat.add_sub_cancel_left]
        simp [hq']
      have ht1 : term₃ (5 * m - 2 + (1 + 3 * q + 1)) =
          -(π * β₂ * η (q + 1)) * integSin (q + 1) ϑ π ρ α := by
        dsimp only [term₃, tail]
        rw [dite_eq_left (by omega : 5 * m - 2 + (1 + 3 * q + 1) < N₃),
          dite_eq_right (by omega : ¬ 5 * m - 2 + (1 + 3 * q + 1) < 5 * m - 2),
          prop35TupleIII_eval ϑ hm,
          dite_eq_right (by omega : ¬ 5 * m - 2 + (1 + 3 * q + 1) < 5 * m - 2)]
        dsimp only
        simp_rw [Nat.add_sub_cancel_left]
        have htri : 1 + 3 * q < 3 * (m - 1) := by omega
        have hdiv : (1 + 3 * q) / 3 = q := by omega
        have hmod : (1 + 3 * q) % 3 = 1 := by omega
        simp [htri, hdiv, hmod]
      have ht2 : term₃ (5 * m - 2 + (1 + 3 * q + 2)) =
          (β₂ * η (q + 1)) * integThetaSin (q + 1) ϑ π ρ α := by
        dsimp only [term₃, tail]
        rw [dite_eq_left (by omega : 5 * m - 2 + (1 + 3 * q + 2) < N₃),
          dite_eq_right (by omega : ¬ 5 * m - 2 + (1 + 3 * q + 2) < 5 * m - 2),
          prop35TupleIII_eval ϑ hm,
          dite_eq_right (by omega : ¬ 5 * m - 2 + (1 + 3 * q + 2) < 5 * m - 2)]
        dsimp only
        simp_rw [Nat.add_sub_cancel_left]
        have htri : 1 + 3 * q + 1 < 3 * (m - 1) := by omega
        have hdiv : (1 + 3 * q + 1) / 3 = q := by omega
        have hmod : (1 + 3 * q + 1) % 3 = 2 := by omega
        simp [htri, hdiv, hmod]
      rw [ht0, ht1, ht2]; ring
    have hr_hi : (∑ j ∈ Finset.range m, term₃ (5 * m - 2 + (1 + 3 * (m - 1) + j))) =
        ∑ k ∈ Finset.Icc m (2 * m - 1), μ₂ k * integCos k ϑ π ρ α := by
      refine Finset.sum_bij (fun j _ ↦ m + j)
        (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
        (fun j₁ _ j₂ _ h ↦ by omega)
        (fun k hk ↦ ⟨k - m, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
          by have := Finset.mem_Icc.mp hk; omega⟩)
        fun j hj ↦ ?_
      have hj' := Finset.mem_range.mp hj
      dsimp only [term₃, tail]
      rw [dite_eq_left (by omega : 5 * m - 2 + (1 + 3 * (m - 1) + j) < N₃),
        dite_eq_right (by omega : ¬ 5 * m - 2 + (1 + 3 * (m - 1) + j) < 5 * m - 2),
        prop35TupleIII_eval ϑ hm,
        dite_eq_right (by omega : ¬ 5 * m - 2 + (1 + 3 * (m - 1) + j) < 5 * m - 2)]
      have hj0 : 5 * m - 2 + (1 + 3 * (m - 1) + j) - (5 * m - 2) ≠ 0 := by omega
      have htri : ¬ 5 * m - 2 + (1 + 3 * (m - 1) + j) - (5 * m - 2) - 1 < 3 * (m - 1) := by omega
      have hidx : 5 * m - 2 + (1 + 3 * (m - 1) + j) - (5 * m - 2) - 2 * (m - 1) = m + j := by omega
      simp only [hj0, htri, hidx, ↓reduceIte]
    have hcos₂ : (∑ k ∈ Finset.range (2 * m), μ₂ k * integCos k ϑ π ρ α) =
        μ₂ 0 * integCos 0 ϑ π ρ α +
        (∑ k ∈ Finset.Icc 1 (m - 1), μ₂ k * integCos k ϑ π ρ α) +
        ∑ k ∈ Finset.Icc m (2 * m - 1), μ₂ k * integCos k ϑ π ρ α := by
      rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < 2 * m),
        show Finset.Ico 1 (2 * m) = Finset.Icc 1 (2 * m - 1) by ext k; simp; omega]
      have hpart : Finset.Icc 1 (2 * m - 1) = Finset.Icc 1 (m - 1) ∪ Finset.Icc m (2 * m - 1) := by
        ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.Icc 1 (m - 1)) (Finset.Icc m (2 * m - 1)) :=
        Finset.disjoint_left.mpr fun k h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega
      rw [hpart, Finset.sum_union hdisj]; ring
    rw [hr0, hr_tri, hr_hi, hcos₂, Finset.mul_sum]
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hsub_mul : (∑ k ∈ Finset.Icc 1 (m - 1), (π * β₂ * η k) * integSin k ϑ π ρ α) =
        ∑ k ∈ Finset.Icc 1 (m - 1), π * β₂ * (η k * integSin k ϑ π ρ α) :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsub_mul]; ring
  rw [hleft, hright, prop5TupleEval_apply]
  have hcos₁ : (∑ k ∈ Finset.range (2 * m), μ₁ k * integCos k 0 ϑ ρ α) =
      μ₁ 0 * integCos 0 0 ϑ ρ α +
      (∑ k ∈ Finset.Icc 1 (m - 1), μ₁ k * integCos k 0 ϑ ρ α) +
      ∑ k ∈ Finset.Icc m (2 * m - 1), μ₁ k * integCos k 0 ϑ ρ α := by
    rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < 2 * m),
      show Finset.Ico 1 (2 * m) = Finset.Icc 1 (2 * m - 1) by ext k; simp; omega]
    have hpart : Finset.Icc 1 (2 * m - 1) = Finset.Icc 1 (m - 1) ∪ Finset.Icc m (2 * m - 1) := by
      ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 (m - 1)) (Finset.Icc m (2 * m - 1)) :=
      Finset.disjoint_left.mpr fun k h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega
    rw [hpart, Finset.sum_union hdisj]; ring
  have hsin₁ : (∑ k ∈ Finset.Icc 1 (2 * m - 1), lam k * integSin k 0 ϑ ρ α) =
      (∑ k ∈ Finset.Icc 1 (m - 1), lam k * integSin k 0 ϑ ρ α) +
      ∑ k ∈ Finset.Icc m (2 * m - 1), lam k * integSin k 0 ϑ ρ α := by
    have hpart : Finset.Icc 1 (2 * m - 1) = Finset.Icc 1 (m - 1) ∪ Finset.Icc m (2 * m - 1) := by
      ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 (m - 1)) (Finset.Icc m (2 * m - 1)) :=
      Finset.disjoint_left.mpr fun k h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega
    rw [hpart, Finset.sum_union hdisj]
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hcos₁, hsin₁]
  have hm1 : (∑ k ∈ Finset.Icc 1 (m - 1), η k * (β₁ * integThetaSin k 0 ϑ ρ α)) =
      ∑ k ∈ Finset.Icc 1 (m - 1), (β₁ * η k) * integThetaSin k 0 ϑ ρ α :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  have hm2 : (∑ k ∈ Finset.Icc 1 (m - 1), η k * (β₂ * integThetaSin k ϑ π ρ α)) =
      ∑ k ∈ Finset.Icc 1 (m - 1), (β₂ * η k) * integThetaSin k ϑ π ρ α :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hm1, hm2]; ring

/-- Any `prop5TupleEval` linear combination belongs to the span of
`Fin.cons 1 (prop35TupleIII ϑ m (2 * m - 1) α)` (length `9 * m - 3`, so at most `9 * m - 4`
isolated zeros counting multiplicity). -/
theorem prop5TupleEval_eq_sum_tupleIII (ϑ : ℝ) {m : ℕ} (hm : 1 ≤ m) (α p₂₀ β₁ β₂ : ℝ)
    (η lam μ₁ μ₂ : ℕ → ℝ) :
    ∃ c : Fin ((3 * m + 3 * (2 * m - 1) - 1) + 1) → ℝ, ∀ ρ : ℝ,
      prop5TupleEval ϑ m α p₂₀ β₁ β₂ η lam μ₁ μ₂ ρ =
        ∑ i : Fin ((3 * m + 3 * (2 * m - 1) - 1) + 1),
          c i * Fin.cons (α := fun _ ↦ ℝ → ℝ) (fun _ : ℝ ↦ (1 : ℝ))
            (prop35TupleIII ϑ m (2 * m - 1) α) i ρ :=
  let ⟨c, _, hc⟩ := prop5TupleEval_eq_sum_tupleIII_p20 ϑ hm α p₂₀ β₁ β₂ η lam μ₁ μ₂
  ⟨c, hc⟩

end Prop5Dictionaries

end Papers.arxiv_2603_25149
