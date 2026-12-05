module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jongmin Lee, Sangyeop Woo, and Ernest K. Ryu,
"M-duality in fixed-point problems for general normed spaces", arXiv:2609.08151 (v1),
https://arxiv.org/abs/2609.08151v1. Original paper copyright (c) 2026 Jongmin Lee, Sangyeop Woo,
and Ernest K. Ryu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_08151.HalpernRecurrence
public import Papers.arxiv_2609_08151.MDuality

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Perturbed Dual-Halpern Iteration, Admissibility, Picard Tail, and Terminal Perturbation

This module formalizes the Perturbed Dual-Halpern triangular array (`\label{sec4}` of Lee, Woo,
and Ryu, *M-duality in fixed-point problems for general normed spaces*, `arXiv:2609.08151v1`),
its explicit iterate recurrences, verification of Assumptions 1 and 2 (`IsMonotoneMann` and
`IsSimpleOTMann`) in the unclipped regime, Picard-tail residual scaling $R_N = \ell^{N-K} R_K$,
and the terminal-row perturbation formula
$R_N(\delta_2, 0) = R_N^H - g_N \delta_2 + \ell \delta_2^2$.

## Main declarations

- `pdhMannCoeffs`, `pdhMannCoeffs_def`, `pdhMannCoeffs_zero_zero`, `pdhPicardMannCoeffs`,
  `pdhPicardMannCoeffs_def`.
- `mannIter_pdhMannCoeffs_one`, `mannIter_pdhMannCoeffs_mid`, `mannIter_pdhMannCoeffs_last`.
- `isStrictMannCoeffs_pdhMannCoeffs`, `isMannCoeffs_pdhMannCoeffs`,
  `isMonotoneMann_pdhMannCoeffs`, `isSimpleOTMann_pdhMannCoeffs`,
  `isMannCoeffs_halpernMannCoeffs_minimax`, `isMonotoneMann_halpernMannCoeffs_minimax`,
  `isSimpleOTMann_halpernMannCoeffs_minimax`, `isMannCoeffs_pdhPicardMannCoeffs`.
- `mannOTDist_pred_self_of_picard_row`, `mannResidualBound_picard_step`,
  `mannResidualBound_picard_tail`, `mannResidualBound_minimaxHalpern_eq_horizon`,
  `mannResidualBound_pdhPicardMannCoeffs_eq`.
- `mannOTDist_pdhMannCoeffs_eq_of_lt`, `mannOTDist_pdhMannCoeffs_right_last`,
  `mannResidualBound_pdhMannCoeffs_sub_delta2_zero`,
  `mannOTDist_pdhMannCoeffs_zero_zero_step`, `mannResidualBound_pdhMannCoeffs_delta1_zero`.

## Source correspondence

- `\label{sec4}` (Perturbed Dual-Halpern equations): `pdhMannCoeffs`,
  `mannIter_pdhMannCoeffs_one`, `mannIter_pdhMannCoeffs_mid`, `mannIter_pdhMannCoeffs_last`.
- `\label{thm:perturbed-dual-halpern}` (admissibility, terminal-row perturbation, and Picard tail):
  `isMonotoneMann_pdhMannCoeffs`, `isSimpleOTMann_pdhMannCoeffs`,
  `mannResidualBound_picard_tail`, `mannResidualBound_minimaxHalpern_eq_horizon`,
  `mannResidualBound_pdhMannCoeffs_sub_delta2_zero`,
  `mannResidualBound_pdhMannCoeffs_delta1_zero`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2609_08151

/-! ### 1. Perturbed Dual-Halpern Mann coefficients and explicit recurrences -/

/-- Perturbed Dual-Halpern Mann coefficient array at horizon `N ≥ 2` with anchoring factors
`{α n}` and boundary perturbations `δ₂` (on row `N`) and `δ₁` (on row `1`). -/
@[expose] def pdhMannCoeffs (N : ℕ) (α : ℕ → ℝ) (δ₂ δ₁ : ℝ) (n i : ℕ) : ℝ :=
  if n = 0 then if i = 0 then 1 else 0
  else if n = 1 then
    if i = 0 then 1 - α N + δ₁
    else if i = 1 then α N - δ₁
    else 0
  else if n < N then
    if i = 0 then 1 - α N
    else if i < n then α (N + 1 - i) - α (N - i)
    else if i = n then α (N + 1 - n)
    else 0
  else if n = N then
    if i = 0 then 1 - α N - δ₂
    else if i < N then α (N + 1 - i) - α (N - i)
    else if i = N then α 1 + δ₂
    else 0
  else 0

/-- Unfolding formula for `pdhMannCoeffs`. -/
theorem pdhMannCoeffs_def (N : ℕ) (α : ℕ → ℝ) (δ₂ δ₁ : ℝ) (n i : ℕ) :
    pdhMannCoeffs N α δ₂ δ₁ n i =
      if n = 0 then if i = 0 then 1 else 0
      else if n = 1 then
        if i = 0 then 1 - α N + δ₁
        else if i = 1 then α N - δ₁
        else 0
      else if n < N then
        if i = 0 then 1 - α N
        else if i < n then α (N + 1 - i) - α (N - i)
        else if i = n then α (N + 1 - n)
        else 0
      else if n = N then
        if i = 0 then 1 - α N - δ₂
        else if i < N then α (N + 1 - i) - α (N - i)
        else if i = N then α 1 + δ₂
        else 0
      else 0 := rfl

private lemma pdhMannCoeffs_zero_row (N : ℕ) (α : ℕ → ℝ) (δ₂ δ₁ : ℝ) (i : ℕ) :
    pdhMannCoeffs N α δ₂ δ₁ 0 i = if i = 0 then 1 else 0 := by
  rw [pdhMannCoeffs_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

private lemma pdhMannCoeffs_one_row (N : ℕ) (α : ℕ → ℝ) (δ₂ δ₁ : ℝ) (i : ℕ) :
    pdhMannCoeffs N α δ₂ δ₁ 1 i =
      if i = 0 then 1 - α N + δ₁ else if i = 1 then α N - δ₁ else 0 := by
  rw [pdhMannCoeffs_def, ite_eq_right_iff.mpr (fun _ : 1 = 0 ↦ by omega),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

private lemma pdhMannCoeffs_mid_row {N n : ℕ} (hn2 : 2 ≤ n) (hnN : n < N) (α : ℕ → ℝ)
    (δ₂ δ₁ : ℝ) (i : ℕ) :
    pdhMannCoeffs N α δ₂ δ₁ n i =
      if i = 0 then 1 - α N
      else if i < n then α (N + 1 - i) - α (N - i)
      else if i = n then α (N + 1 - n)
      else 0 := by
  rw [pdhMannCoeffs_def, ite_eq_right_iff.mpr (fun _ ↦ by omega),
    ite_eq_right_iff.mpr (fun _ ↦ by omega),
    ite_eq_left_iff.mpr (fun h ↦ absurd hnN h)]

private lemma pdhMannCoeffs_last_row {N : ℕ} (hN : 2 ≤ N) (α : ℕ → ℝ) (δ₂ δ₁ : ℝ) (i : ℕ) :
    pdhMannCoeffs N α δ₂ δ₁ N i =
      if i = 0 then 1 - α N - δ₂
      else if i < N then α (N + 1 - i) - α (N - i)
      else if i = N then α 1 + δ₂
      else 0 := by
  rw [pdhMannCoeffs_def, ite_eq_right_iff.mpr (fun _ ↦ by omega),
    ite_eq_right_iff.mpr (fun _ ↦ by omega),
    ite_eq_right_iff.mpr (fun _ ↦ by omega),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

/-- At `δ₂ = 0, δ₁ = 0`, `pdhMannCoeffs N α 0 0` coincides with `dualHalpernMannCoeffs N α` on
`0 ≤ i ≤ n ≤ N` for `N ≥ 2`. -/
theorem pdhMannCoeffs_zero_zero {N : ℕ} (hN : 2 ≤ N) (α : ℕ → ℝ) {n i : ℕ} (hn : n ≤ N)
    (hi : i ≤ n) :
    pdhMannCoeffs N α 0 0 n i = dualHalpernMannCoeffs N α n i := by
  rw [dualHalpernMannCoeffs_def]
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn1
  · obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
    simp [pdhMannCoeffs_zero_row]
  · rcases eq_or_lt_of_le (show 1 ≤ n from hn1) with rfl | hn2
    · rw [pdhMannCoeffs_one_row]
      rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi1
      · simp
      · obtain rfl : i = 1 := by omega
        simp [show N + 1 - 1 = N by omega]
    · rcases lt_or_eq_of_le hn with hnlt | hne
      · rw [pdhMannCoeffs_mid_row hn2 hnlt]
        split_ifs <;> first | exfalso; omega | rfl
      · subst n
        rw [pdhMannCoeffs_last_row hN]
        split_ifs <;> first
          | exfalso; omega
          | rfl
          | simp only [sub_zero]
          | (simp only [add_zero]; congr 1; omega)

/-- First step of Perturbed Dual-Halpern iteration:
`x^1 = (1 - α_N + δ₁) • x^0 + (α_N - δ₁) • T x^0` for `N ≥ 2`. -/
theorem mannIter_pdhMannCoeffs_one {X : Type*} [AddCommGroup X] [Module ℝ X]
    (T : X → X) (x₀ : X) {N : ℕ} (_hN : 2 ≤ N) (α : ℕ → ℝ) (δ₂ δ₁ : ℝ) :
    mannIter T (pdhMannCoeffs N α δ₂ δ₁) x₀ 1 =
      (1 - α N + δ₁) • x₀ + (α N - δ₁) • T x₀ := by
  have hm0 : pdhMannCoeffs N α δ₂ δ₁ 0 0 = 1 := by simp [pdhMannCoeffs_zero_row]
  rw [mannIter_eq_sum T hm0 x₀ 1, Finset.sum_range_succ, Finset.sum_range_one,
    mannStepEval_zero, mannStepEval_succ, mannIter_zero T (pdhMannCoeffs N α δ₂ δ₁) x₀]
  have h10 : pdhMannCoeffs N α δ₂ δ₁ 1 0 = 1 - α N + δ₁ := by
    simp [pdhMannCoeffs_one_row]
  have h11 : pdhMannCoeffs N α δ₂ δ₁ 1 1 = α N - δ₁ := by
    simp [pdhMannCoeffs_one_row]
  rw [h10, h11]

/-- Intermediate steps `2 ≤ n ≤ N - 1` of Perturbed Dual-Halpern iteration:
`x^n = (1 - α_N) • x^0 + ∑_{i=0}^{n-2} (α_{N-i} - α_{N-i-1}) • T x^i + α_{N+1-n} • T x^{n-1}`. -/
theorem mannIter_pdhMannCoeffs_mid {X : Type*} [AddCommGroup X] [Module ℝ X]
    (T : X → X) (x₀ : X) {N n : ℕ} (hn2 : 2 ≤ n) (hnN : n < N) (α : ℕ → ℝ) (δ₂ δ₁ : ℝ) :
    mannIter T (pdhMannCoeffs N α δ₂ δ₁) x₀ n =
      (1 - α N) • x₀ +
        (∑ i ∈ Finset.range (n - 1),
          (α (N - i) - α (N - i - 1)) •
            T (mannIter T (pdhMannCoeffs N α δ₂ δ₁) x₀ i)) +
        α (N + 1 - n) • T (mannIter T (pdhMannCoeffs N α δ₂ δ₁) x₀ (n - 1)) := by
  have hm0 : pdhMannCoeffs N α δ₂ δ₁ 0 0 = 1 := by simp [pdhMannCoeffs_zero_row]
  have hnsucc : n + 1 = ((n - 1) + 1) + 1 := by omega
  rw [mannIter_eq_sum T hm0 x₀ n, hnsucc, Finset.sum_range_succ', mannStepEval_zero,
    Finset.sum_range_succ]
  simp only [mannStepEval_succ]
  have hinit : pdhMannCoeffs N α δ₂ δ₁ n 0 = 1 - α N := by
    simp [pdhMannCoeffs_mid_row hn2 hnN]
  have htop : pdhMannCoeffs N α δ₂ δ₁ n ((n - 1) + 1) = α (N + 1 - n) := by
    rw [pdhMannCoeffs_mid_row hn2 hnN, show (n - 1) + 1 = n by omega,
      ite_eq_right_iff.mpr (fun _ ↦ by omega),
      ite_eq_right_iff.mpr (fun _ ↦ by omega),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  have hmid : ∑ i ∈ Finset.range (n - 1),
      pdhMannCoeffs N α δ₂ δ₁ n (i + 1) •
        T (mannIter T (pdhMannCoeffs N α δ₂ δ₁) x₀ i) =
      ∑ i ∈ Finset.range (n - 1),
        (α (N - i) - α (N - i - 1)) •
          T (mannIter T (pdhMannCoeffs N α δ₂ δ₁) x₀ i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin := Finset.mem_range.mp hi
    have hcoeff : pdhMannCoeffs N α δ₂ δ₁ n (i + 1) = α (N - i) - α (N - i - 1) := by
      rw [pdhMannCoeffs_mid_row hn2 hnN, ite_eq_right_iff.mpr (fun _ ↦ by omega),
        ite_eq_left_iff.mpr (fun _ ↦ by omega),
        show N + 1 - (i + 1) = N - i by omega, show N - (i + 1) = N - i - 1 by omega]
    rw [hcoeff]
  rw [hinit, htop, hmid]
  abel

/-- Terminal step `n = N` of Perturbed Dual-Halpern iteration (`\label{sec4}`, `N ≥ 2`):
`x^N = (1 - α_N - δ₂) • x^0 + ∑_{i=0}^{N-2} (α_{N-i} - α_{N-i-1}) • T x^i +`
`(α_1 + δ₂) • T x^{N-1}`. -/
theorem mannIter_pdhMannCoeffs_last {X : Type*} [AddCommGroup X] [Module ℝ X]
    (T : X → X) (x₀ : X) {N : ℕ} (hN : 2 ≤ N) (α : ℕ → ℝ) (δ₂ δ₁ : ℝ) :
    mannIter T (pdhMannCoeffs N α δ₂ δ₁) x₀ N =
      (1 - α N - δ₂) • x₀ +
        (∑ i ∈ Finset.range (N - 1),
          (α (N - i) - α (N - i - 1)) •
            T (mannIter T (pdhMannCoeffs N α δ₂ δ₁) x₀ i)) +
        (α 1 + δ₂) • T (mannIter T (pdhMannCoeffs N α δ₂ δ₁) x₀ (N - 1)) := by
  have hm0 : pdhMannCoeffs N α δ₂ δ₁ 0 0 = 1 := by simp [pdhMannCoeffs_zero_row]
  have hnsucc : N + 1 = ((N - 1) + 1) + 1 := by omega
  rw [mannIter_eq_sum T hm0 x₀ N, hnsucc, Finset.sum_range_succ', mannStepEval_zero,
    Finset.sum_range_succ]
  simp only [mannStepEval_succ]
  have hinit : pdhMannCoeffs N α δ₂ δ₁ N 0 = 1 - α N - δ₂ := by
    simp [pdhMannCoeffs_last_row hN]
  have htop : pdhMannCoeffs N α δ₂ δ₁ N ((N - 1) + 1) = α 1 + δ₂ := by
    rw [pdhMannCoeffs_last_row hN, show (N - 1) + 1 = N by omega,
      ite_eq_right_iff.mpr (fun _ ↦ by omega),
      ite_eq_right_iff.mpr (fun _ ↦ by omega),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  have hmid : ∑ i ∈ Finset.range (N - 1),
      pdhMannCoeffs N α δ₂ δ₁ N (i + 1) •
        T (mannIter T (pdhMannCoeffs N α δ₂ δ₁) x₀ i) =
      ∑ i ∈ Finset.range (N - 1),
        (α (N - i) - α (N - i - 1)) •
          T (mannIter T (pdhMannCoeffs N α δ₂ δ₁) x₀ i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin := Finset.mem_range.mp hi
    have hcoeff : pdhMannCoeffs N α δ₂ δ₁ N (i + 1) = α (N - i) - α (N - i - 1) := by
      rw [pdhMannCoeffs_last_row hN, ite_eq_right_iff.mpr (fun _ ↦ by omega),
        ite_eq_left_iff.mpr (fun _ ↦ by omega),
        show N + 1 - (i + 1) = N - i by omega, show N - (i + 1) = N - i - 1 by omega]
    rw [hcoeff]
  rw [hinit, htop, hmid]
  abel

/-- Perturbed Dual-Halpern iteration run for `K` steps (`0 ≤ n ≤ K`) followed by `N - K` Picard
steps (`m^n_n = 1` for `K < n ≤ N`). -/
@[expose] def pdhPicardMannCoeffs (N K : ℕ) (α : ℕ → ℝ) (δ₂ δ₁ : ℝ) (n i : ℕ) : ℝ :=
  if n ≤ K then pdhMannCoeffs K α δ₂ δ₁ n i
  else if n ≤ N ∧ i = n then 1
  else 0

/-- Unfolding formula for `pdhPicardMannCoeffs`. -/
theorem pdhPicardMannCoeffs_def (N K : ℕ) (α : ℕ → ℝ) (δ₂ δ₁ : ℝ) (n i : ℕ) :
    pdhPicardMannCoeffs N K α δ₂ δ₁ n i =
      if n ≤ K then pdhMannCoeffs K α δ₂ δ₁ n i
      else if n ≤ N ∧ i = n then 1
      else 0 := rfl

/-! ### 2. Admissibility under Assumptions 1 and 2 (`IsMonotoneMann` & `IsSimpleOTMann`) -/

private lemma sum_range_shift_eq_Ico_pdh (a n : ℕ) (g : ℕ → ℝ) :
    ∑ k ∈ Finset.range n, g (a + k) = ∑ t ∈ Finset.Ico a (a + n), g t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, ← add_assoc, Finset.sum_Ico_succ_top (by omega)]

private lemma sum_Icc_pdh_telescoping (α : ℕ → ℝ) {N a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hb : b ≤ N) :
    ∑ i ∈ Finset.Ico a b, (α (N + 1 - i) - α (N - i)) = α (N + 1 - a) - α (N + 1 - b) := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, b - a = d := ⟨b - a, rfl⟩
  induction d generalizing a with
  | zero =>
    obtain rfl : b = a := by omega
    simp
  | succ d ih =>
    have hab' : a < b := by omega
    have hsplit : Finset.Ico a b = insert a (Finset.Ico (a + 1) b) := by
      ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), ih (by omega) (by omega) (by omega),
      show N + 1 - (a + 1) = N - a by omega]
    ring

/-- Under `N ≥ 2`, nondecreasing `α` with `0 < α 1`, `α N < 1`, `0 ≤ δ₂ ≤ 1 - α N`, and
`0 ≤ δ₁ < α 1`, `pdhMannCoeffs N α δ₂ δ₁` defines strict Mann coefficients
(`IsStrictMannCoeffs`). -/
theorem isStrictMannCoeffs_pdhMannCoeffs {N : ℕ} (hN : 2 ≤ N) {α : ℕ → ℝ}
    (hmono : Monotone α) (hα1 : 0 < α 1) (hαN : α N < 1) {δ₂ δ₁ : ℝ}
    (hδ₂_0 : 0 ≤ δ₂) (hδ₂_1 : δ₂ ≤ 1 - α N) (hδ₁_0 : 0 ≤ δ₁) (hδ₁_1 : δ₁ < α 1) :
    IsStrictMannCoeffs N (pdhMannCoeffs N α δ₂ δ₁) := by
  have hα_le : ∀ k, 1 ≤ k → k ≤ N → α 1 ≤ α k := fun k hk _ ↦ hmono hk
  have hα_pos : ∀ k, 1 ≤ k → k ≤ N → 0 < α k := fun k hk hkN ↦ lt_of_lt_of_le hα1 (hα_le k hk hkN)
  refine isStrictMannCoeffs_iff.mpr
    ⟨isMannCoeffs_iff.mpr ⟨fun n hn i hi ↦ ?_, fun n hn ↦ ?_⟩, fun n hn ↦ ?_⟩
  · rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn1
    · obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
      simp [pdhMannCoeffs_zero_row]
    · rcases eq_or_lt_of_le (show 1 ≤ n from hn1) with rfl | hn2
      · rw [pdhMannCoeffs_one_row]
        rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi1
        · simp; linarith
        · obtain rfl : i = 1 := by omega
          have h1 := hα_le N (by omega) le_rfl
          simp; linarith
      · rcases lt_or_eq_of_le hn with hnlt | hne
        · rw [pdhMannCoeffs_mid_row hn2 hnlt]
          rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi1
          · simp; linarith
          · rcases lt_or_eq_of_le hi with hilt | hie
            · have hd := hmono (show N - i ≤ N + 1 - i by omega)
              split_ifs <;> first | exfalso; omega | linarith
            · subst i
              have hp := (hα_pos (N + 1 - n) (by omega) (by omega)).le
              split_ifs <;> first | exfalso; omega | exact hp
        · subst n
          rw [pdhMannCoeffs_last_row hN]
          rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi1
          · simp; linarith
          · rcases lt_or_eq_of_le hi with hilt | hie
            · have hd := hmono (show N - i ≤ N + 1 - i by omega)
              split_ifs <;> first | exfalso; omega | linarith
            · subst i
              split_ifs <;> first | exfalso; omega | linarith
  · rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn1
    · simp [pdhMannCoeffs_zero_row]
    · rcases eq_or_lt_of_le (show 1 ≤ n from hn1) with rfl | hn2
      · rw [Finset.sum_range_succ, Finset.sum_range_one]
        have h10 : pdhMannCoeffs N α δ₂ δ₁ 1 0 = 1 - α N + δ₁ := by
          simp [pdhMannCoeffs_one_row]
        have h11 : pdhMannCoeffs N α δ₂ δ₁ 1 1 = α N - δ₁ := by
          simp [pdhMannCoeffs_one_row]
        rw [h10, h11]; ring
      · rcases lt_or_eq_of_le hn with hnlt | hne
        · rw [Finset.sum_range_succ', show n = (n - 1) + 1 by omega, Finset.sum_range_succ]
          have hshift_mid : ∑ x ∈ Finset.range (n - 1),
              pdhMannCoeffs N α δ₂ δ₁ ((n - 1) + 1) (x + 1) =
              ∑ t ∈ Finset.Ico 1 ((n - 1) + 1), pdhMannCoeffs N α δ₂ δ₁ ((n - 1) + 1) t := by
            rw [show (n - 1) + 1 = 1 + (n - 1) by omega,
              ← sum_range_shift_eq_Ico_pdh 1 (n - 1) (pdhMannCoeffs N α δ₂ δ₁ (1 + (n - 1)))]
            refine Finset.sum_congr rfl fun x _ ↦ by rw [add_comm x 1]
          have h0 : pdhMannCoeffs N α δ₂ δ₁ ((n - 1) + 1) 0 = 1 - α N := by
            simp [pdhMannCoeffs_mid_row (by omega : 2 ≤ (n - 1) + 1) (by omega : (n - 1) + 1 < N)]
          have htop : pdhMannCoeffs N α δ₂ δ₁ ((n - 1) + 1) ((n - 1) + 1) =
              α (N + 1 - ((n - 1) + 1)) := by
            rw [pdhMannCoeffs_mid_row (by omega : 2 ≤ (n - 1) + 1) (by omega : (n - 1) + 1 < N),
              ite_eq_right_iff.mpr (fun _ ↦ by omega),
              ite_eq_right_iff.mpr (fun _ ↦ by omega),
              ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
          have hmid : ∑ i ∈ Finset.Ico 1 ((n - 1) + 1),
              pdhMannCoeffs N α δ₂ δ₁ ((n - 1) + 1) i =
              ∑ i ∈ Finset.Ico 1 ((n - 1) + 1), (α (N + 1 - i) - α (N - i)) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [Finset.mem_Ico] at hi
            rw [pdhMannCoeffs_mid_row (by omega : 2 ≤ (n - 1) + 1) (by omega : (n - 1) + 1 < N)]
            split_ifs <;> first | exfalso; omega | rfl
          rw [hshift_mid, h0, htop, hmid,
            sum_Icc_pdh_telescoping α (by omega) (by omega) (by omega),
            show N + 1 - 1 = N by omega]
          ring
        · subst n
          rw [Finset.sum_range_succ', show N = (N - 1) + 1 by omega, Finset.sum_range_succ]
          have hshift_last : ∑ x ∈ Finset.range (N - 1),
              pdhMannCoeffs ((N - 1) + 1) α δ₂ δ₁ ((N - 1) + 1) (x + 1) =
              ∑ t ∈ Finset.Ico 1 ((N - 1) + 1),
                pdhMannCoeffs ((N - 1) + 1) α δ₂ δ₁ ((N - 1) + 1) t := by
            rw [show (N - 1) + 1 = 1 + (N - 1) by omega,
              ← sum_range_shift_eq_Ico_pdh 1 (N - 1)
                (pdhMannCoeffs (1 + (N - 1)) α δ₂ δ₁ (1 + (N - 1)))]
            refine Finset.sum_congr rfl fun x _ ↦ by rw [add_comm x 1]
          have h0 : pdhMannCoeffs ((N - 1) + 1) α δ₂ δ₁ ((N - 1) + 1) 0 =
              1 - α ((N - 1) + 1) - δ₂ := by
            simp [pdhMannCoeffs_last_row (by omega : 2 ≤ (N - 1) + 1)]
          have htop : pdhMannCoeffs ((N - 1) + 1) α δ₂ δ₁ ((N - 1) + 1) ((N - 1) + 1) =
              α 1 + δ₂ := by
            rw [pdhMannCoeffs_last_row (by omega : 2 ≤ (N - 1) + 1),
              ite_eq_right_iff.mpr (fun _ ↦ by omega),
              ite_eq_right_iff.mpr (fun _ ↦ by omega),
              ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
          have hmid : ∑ i ∈ Finset.Ico 1 ((N - 1) + 1),
              pdhMannCoeffs ((N - 1) + 1) α δ₂ δ₁ ((N - 1) + 1) i =
              ∑ i ∈ Finset.Ico 1 ((N - 1) + 1),
                (α (((N - 1) + 1) + 1 - i) - α (((N - 1) + 1) - i)) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [Finset.mem_Ico] at hi
            rw [pdhMannCoeffs_last_row (by omega : 2 ≤ (N - 1) + 1)]
            split_ifs <;> first | exfalso; omega | rfl
          rw [hshift_last, h0, htop, hmid,
            sum_Icc_pdh_telescoping α (by omega) (by omega) le_rfl,
            show ((N - 1) + 1) + 1 - 1 = (N - 1) + 1 by omega,
            show ((N - 1) + 1) + 1 - ((N - 1) + 1) = 1 by omega]
          ring
  · rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn1
    · simp [pdhMannCoeffs_zero_row]
    · rcases eq_or_lt_of_le (show 1 ≤ n from hn1) with rfl | hn2
      · have h11 : pdhMannCoeffs N α δ₂ δ₁ 1 1 = α N - δ₁ := by
          simp [pdhMannCoeffs_one_row]
        have h1 := hα_le N (by omega) le_rfl
        rw [h11]; linarith
      · rcases lt_or_eq_of_le hn with hnlt | hne
        · have htop : pdhMannCoeffs N α δ₂ δ₁ n n = α (N + 1 - n) := by
            rw [pdhMannCoeffs_mid_row hn2 hnlt,
              ite_eq_right_iff.mpr (fun _ ↦ by omega),
              ite_eq_right_iff.mpr (fun _ ↦ by omega),
              ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
          rw [htop]
          exact hα_pos (N + 1 - n) (by omega) (by omega)
        · subst n
          have htop : pdhMannCoeffs N α δ₂ δ₁ N N = α 1 + δ₂ := by
            rw [pdhMannCoeffs_last_row hN,
              ite_eq_right_iff.mpr (fun _ ↦ by omega),
              ite_eq_right_iff.mpr (fun _ ↦ by omega),
              ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
          rw [htop]; linarith

/-- Under the same admissibility hypotheses, `pdhMannCoeffs N α δ₂ δ₁` satisfies `IsMannCoeffs`. -/
theorem isMannCoeffs_pdhMannCoeffs {N : ℕ} (hN : 2 ≤ N) {α : ℕ → ℝ}
    (hmono : Monotone α) (hα1 : 0 < α 1) (hαN : α N < 1) {δ₂ δ₁ : ℝ}
    (hδ₂_0 : 0 ≤ δ₂) (hδ₂_1 : δ₂ ≤ 1 - α N) (hδ₁_0 : 0 ≤ δ₁) (hδ₁_1 : δ₁ < α 1) :
    IsMannCoeffs N (pdhMannCoeffs N α δ₂ δ₁) :=
  (isStrictMannCoeffs_pdhMannCoeffs hN hmono hα1 hαN hδ₂_0 hδ₂_1 hδ₁_0 hδ₁_1).isMannCoeffs

/-- Assumption 1 holds for `pdhMannCoeffs N α δ₂ δ₁` in the unclipped
regime (`2 ≤ N`, `Monotone α`, `0 ≤ α 0`, `α N < 1`, `0 ≤ δ₂ ≤ 1 - α N`, `0 ≤ δ₁ < α 1`). -/
theorem isMonotoneMann_pdhMannCoeffs {N : ℕ} (hN : 2 ≤ N) {α : ℕ → ℝ}
    (hmono : Monotone α) (hα0 : 0 ≤ α 0) (_hα1 : 0 < α 1) {δ₂ δ₁ : ℝ}
    (hδ₂_0 : 0 ≤ δ₂) (hδ₁_0 : 0 ≤ δ₁) (hδ₁_1 : δ₁ < α 1) :
    IsMonotoneMann N (pdhMannCoeffs N α δ₂ δ₁) := by
  refine isMonotoneMann_iff.mpr fun i j hij hjN ↦ ?_
  have hα_le : ∀ k, 1 ≤ k → k ≤ N → α 1 ≤ α k := fun k hk _ ↦ hmono hk
  rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi1
  · rcases eq_or_lt_of_le (show 1 ≤ j from hij) with rfl | hj2
    · rw [pdhMannCoeffs_one_row, pdhMannCoeffs_zero_row]
      have h1 := hα_le N (by omega) le_rfl
      simp; linarith
    · rcases lt_or_eq_of_le hjN with hjlt | hje
      · rcases eq_or_lt_of_le (show 2 ≤ j from hj2) with rfl | hj3
        · rw [pdhMannCoeffs_mid_row le_rfl hjlt, pdhMannCoeffs_one_row]
          simp; linarith
        · rw [pdhMannCoeffs_mid_row (by omega) hjlt,
            pdhMannCoeffs_mid_row (by omega) (by omega)]
          simp
      · rw [hje]
        rcases eq_or_lt_of_le hN with hN2 | hN3
        · rw [← hN2, pdhMannCoeffs_last_row le_rfl, pdhMannCoeffs_one_row]
          simp; linarith
        · rw [pdhMannCoeffs_last_row hN, pdhMannCoeffs_mid_row (by omega) (by omega)]
          simp; linarith
  · rcases eq_or_lt_of_le (show i + 1 ≤ j from hij) with rfl | hjgt
    · rcases eq_or_lt_of_le (show 1 ≤ i from hi1) with rfl | hi2
      · rcases eq_or_lt_of_le hN with hN2 | hN3
        · rw [← hN2, pdhMannCoeffs_last_row le_rfl, pdhMannCoeffs_one_row]
          simp; linarith
        · rw [pdhMannCoeffs_mid_row le_rfl (by omega), pdhMannCoeffs_one_row]
          have h2 := hα_le (N - 1) (by omega) (by omega)
          simp; linarith
      · rcases lt_or_eq_of_le hjN with hjlt | hje
        · rw [show i + 1 - 1 = i by omega, pdhMannCoeffs_mid_row (by omega) hjlt,
            pdhMannCoeffs_mid_row hi2 (by omega)]
          have hnn := le_trans hα0 (hmono (Nat.zero_le (N - i)))
          split_ifs <;> first | exfalso; omega | linarith
        · rw [show i + 1 - 1 = i by omega, hje, pdhMannCoeffs_last_row hN,
            pdhMannCoeffs_mid_row hi2 (by omega)]
          have hnn := le_trans hα0 (hmono (Nat.zero_le (N - i)))
          split_ifs <;> first | exfalso; omega | linarith
    · rcases lt_or_eq_of_le hjN with hjlt | hje
      · rw [pdhMannCoeffs_mid_row (by omega) hjlt,
          pdhMannCoeffs_mid_row (by omega) (by omega)]
        split_ifs <;> first | exfalso; omega | rfl
      · rw [hje, pdhMannCoeffs_last_row hN, pdhMannCoeffs_mid_row (by omega) (by omega)]
        split_ifs <;> first | exfalso; omega | rfl

/-- Assumption 2 holds for `pdhMannCoeffs N α δ₂ δ₁` in the unclipped
regime (`2 ≤ N`, `Monotone α`, `0 ≤ α 0`, `α N < 1`, `0 ≤ δ₂ ≤ 1 - α N`, `0 ≤ δ₁ < α 1`). -/
theorem isSimpleOTMann_pdhMannCoeffs {N : ℕ} (hN : 2 ≤ N) {α : ℕ → ℝ}
    (hmono : Monotone α) (hα0 : 0 ≤ α 0) (hα1 : 0 < α 1) (hαN : α N < 1) {δ₂ δ₁ : ℝ}
    (hδ₂_0 : 0 ≤ δ₂) (hδ₂_1 : δ₂ ≤ 1 - α N) (hδ₁_0 : 0 ≤ δ₁) (hδ₁_1 : δ₁ < α 1) :
    IsSimpleOTMann N (pdhMannCoeffs N α δ₂ δ₁) := by
  have hm := isMannCoeffs_pdhMannCoeffs hN hmono hα1 hαN hδ₂_0 hδ₂_1 hδ₁_0 hδ₁_1
  refine isSimpleOTMann_iff.mpr fun i j hij hjN ↦ ?_
  rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi1
  · have hsum := hm.sum_eq_one hjN
    rw [Finset.sum_range_succ] at hsum
    have h00 : pdhMannCoeffs N α δ₂ δ₁ 0 0 = 1 := by simp [pdhMannCoeffs_zero_row]
    have hjj := hm.nonneg hjN le_rfl
    rw [h00, Nat.Ico_zero_eq_range]
    linarith
  · have hmid : ∑ l ∈ Finset.Ico i j, pdhMannCoeffs N α δ₂ δ₁ j l =
        ∑ l ∈ Finset.Ico i j, (α (N + 1 - l) - α (N - l)) := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.mem_Ico] at hl
      rcases lt_or_eq_of_le hjN with hjlt | rfl
      · rw [pdhMannCoeffs_mid_row (by omega) hjlt]
        split_ifs <;> first | exfalso; omega | rfl
      · rw [pdhMannCoeffs_last_row hN]
        split_ifs <;> first | exfalso; omega | rfl
    rw [hmid, sum_Icc_pdh_telescoping α hi1 hij.le hjN]
    have hnn : 0 ≤ α (N + 1 - j) := le_trans hα0 (hmono (Nat.zero_le _))
    rcases eq_or_lt_of_le (show 1 ≤ i from hi1) with rfl | hi2
    · have h11 : pdhMannCoeffs N α δ₂ δ₁ 1 1 = α N - δ₁ := by
        simp [pdhMannCoeffs_one_row]
      have h1 := hmono (show 1 ≤ N + 1 - j by omega)
      rw [h11, show N + 1 - 1 = N by omega]
      linarith
    · have hii : pdhMannCoeffs N α δ₂ δ₁ i i = α (N + 1 - i) := by
        rw [pdhMannCoeffs_mid_row hi2 (lt_of_lt_of_le hij hjN),
          ite_eq_right_iff.mpr (fun _ ↦ by omega),
          ite_eq_right_iff.mpr (fun _ ↦ by omega),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      rw [hii]; linarith

/-- Minimax Halpern coefficients `halpernMannCoeffs (minimaxHalpernSeq ℓ)` satisfy
`IsMannCoeffs N` for `0 < ℓ`. -/
theorem isMannCoeffs_halpernMannCoeffs_minimax {ℓ : ℝ} (hℓ : 0 < ℓ) (N : ℕ) :
    IsMannCoeffs N (halpernMannCoeffs (minimaxHalpernSeq ℓ)) := by
  refine isMannCoeffs_iff.mpr ⟨fun n _ i _ ↦ ?_, fun n _ ↦ ?_⟩
  · simp only [halpernMannCoeffs_def]
    have h0 := minimaxHalpernSeq_nonneg hℓ n
    have h1 := minimaxHalpernSeq_le_one ℓ n
    split_ifs <;> linarith
  · rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn1
    · simp [halpernMannCoeffs_def]
    · rw [Finset.sum_range_succ', show n = (n - 1) + 1 by omega, Finset.sum_range_succ]
      have h0 : halpernMannCoeffs (minimaxHalpernSeq ℓ) ((n - 1) + 1) 0 =
          1 - minimaxHalpernSeq ℓ ((n - 1) + 1) := by
        simp [halpernMannCoeffs_def]
      have htop : halpernMannCoeffs (minimaxHalpernSeq ℓ) ((n - 1) + 1) ((n - 1) + 1) =
          minimaxHalpernSeq ℓ ((n - 1) + 1) := by
        simp [halpernMannCoeffs_def]
      have hmid : ∑ k ∈ Finset.range (n - 1),
          halpernMannCoeffs (minimaxHalpernSeq ℓ) ((n - 1) + 1) (k + 1) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hk' := Finset.mem_range.mp hk
          simp only [halpernMannCoeffs_def]; split_ifs <;> first | exfalso; omega | rfl
      rw [h0, htop, hmid]
      ring

/-- Minimax Halpern coefficients `halpernMannCoeffs (minimaxHalpernSeq ℓ)` satisfy Assumption 1
(`IsMonotoneMann N`) for `0 < ℓ`. -/
theorem isMonotoneMann_halpernMannCoeffs_minimax {ℓ : ℝ} (hℓ : 0 < ℓ) (N : ℕ) :
    IsMonotoneMann N (halpernMannCoeffs (minimaxHalpernSeq ℓ)) := by
  refine isMonotoneMann_iff.mpr fun i j hij _ ↦ ?_
  rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi1
  · have hmono := monotone_minimaxHalpernSeq hℓ (show j - 1 ≤ j by omega)
    have h0' := minimaxHalpernSeq_zero ℓ
    have hnn := minimaxHalpernSeq_nonneg hℓ j
    simp only [halpernMannCoeffs_def]
    split_ifs <;> first | exfalso; omega | linarith
  · simp only [halpernMannCoeffs_def]
    have h0 := minimaxHalpernSeq_nonneg hℓ (j - 1)
    split_ifs <;> first | exfalso; omega | linarith

/-- Minimax Halpern coefficients `halpernMannCoeffs (minimaxHalpernSeq ℓ)` satisfy Assumption 2
(`IsSimpleOTMann N`) for `0 < ℓ`. -/
theorem isSimpleOTMann_halpernMannCoeffs_minimax {ℓ : ℝ} (hℓ : 0 < ℓ) (N : ℕ) :
    IsSimpleOTMann N (halpernMannCoeffs (minimaxHalpernSeq ℓ)) := by
  refine isSimpleOTMann_iff.mpr fun i j hij _ ↦ ?_
  rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi1
  · rw [Nat.Ico_zero_eq_range, show j = (j - 1) + 1 by omega, Finset.sum_range_succ']
    have h0 : halpernMannCoeffs (minimaxHalpernSeq ℓ) ((j - 1) + 1) 0 =
        1 - minimaxHalpernSeq ℓ ((j - 1) + 1) := by
      simp [halpernMannCoeffs_def]
    have h00 : halpernMannCoeffs (minimaxHalpernSeq ℓ) 0 0 = 1 := by simp [halpernMannCoeffs_def]
    have hrest : ∑ k ∈ Finset.range (j - 1),
        halpernMannCoeffs (minimaxHalpernSeq ℓ) ((j - 1) + 1) (k + 1) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hk' := Finset.mem_range.mp hk
        simp only [halpernMannCoeffs_def]; split_ifs <;> first | exfalso; omega | rfl
    rw [h0, h00, hrest]
    linarith [minimaxHalpernSeq_nonneg hℓ ((j - 1) + 1)]
  · have hsum : ∑ l ∈ Finset.Ico i j, halpernMannCoeffs (minimaxHalpernSeq ℓ) j l = 0 :=
      Finset.sum_eq_zero fun l hl ↦ by
        rw [Finset.mem_Ico] at hl
        simp only [halpernMannCoeffs_def]; split_ifs <;> first | exfalso; omega | rfl
    rw [hsum]
    simp only [halpernMannCoeffs_def, hi1.ne', ↓reduceIte]
    exact minimaxHalpernSeq_nonneg hℓ i

/-- Picard-extended Perturbed Dual-Halpern coefficients satisfy `IsMannCoeffs N` whenever the
prefix up to `K` satisfies `IsMannCoeffs K`. -/
theorem isMannCoeffs_pdhPicardMannCoeffs {N K : ℕ} (_hKN : K ≤ N) {α : ℕ → ℝ} {δ₂ δ₁ : ℝ}
    (hmK : IsMannCoeffs K (pdhMannCoeffs K α δ₂ δ₁)) :
    IsMannCoeffs N (pdhPicardMannCoeffs N K α δ₂ δ₁) := by
  refine isMannCoeffs_iff.mpr ⟨fun n hn i hi ↦ ?_, fun n hn ↦ ?_⟩
  · rw [pdhPicardMannCoeffs_def]
    split_ifs with hnk hin
    · exact hmK.nonneg hnk hi
    · exact zero_le_one
    · exact le_rfl
  · by_cases hnk : n ≤ K
    · rw [← hmK.sum_eq_one hnk]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pdhPicardMannCoeffs_def, ite_eq_left hnk]
    · rw [Finset.sum_range_succ, Finset.sum_eq_zero]
      · rw [pdhPicardMannCoeffs_def, ite_eq_right hnk, ite_eq_left ⟨hn, rfl⟩, zero_add]
      · intro i hi
        have hin := Finset.mem_range.mp hi
        rw [pdhPicardMannCoeffs_def, ite_eq_right hnk,
          ite_eq_right (fun h : n ≤ N ∧ i = n ↦ hin.ne h.2)]

/-! ### 3. Picard-tail scaling of `mannResidualBound` -/

/-- If row `n ≥ 1` is a pure Picard row (`m n n = 1` and `m n k = 0` for `k < n`), then
`d_{n - 1, n} = R_{n - 1}`. -/
theorem mannOTDist_pred_self_of_picard_row {n : ℕ} {m : ℕ → ℕ → ℝ} (hm : IsMannCoeffs n m)
    (ℓ : ℝ) (hn1 : 1 ≤ n) (_hdiag : m n n = 1) (hoff : ∀ k < n, m n k = 0) :
    mannOTDist m ℓ ((n : ℤ) - 1) (n : ℤ) = mannResidualBound (n - 1) m ℓ := by
  obtain ⟨z, hz, hdist⟩ := exists_isMannPlan_mannOTDist hm ℓ (by omega : n - 1 ≤ n) le_rfl
  have hnm : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by omega
  rw [hnm, hdist, mannResidualBound_def, show (n - 1) + 1 = n by omega]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn := Finset.mem_range.mp hk
  rw [Finset.sum_range_succ]
  have hzero : ∑ l ∈ Finset.range n,
      z k l * (ℓ * mannOTDist m ℓ ((k : ℤ) - 1) ((l : ℤ) - 1)) = 0 :=
    Finset.sum_eq_zero fun l hl ↦ by
      have hln := Finset.mem_range.mp hl
      have hz0 : z k l = 0 := le_antisymm
        ((hz.le_col (by omega) (by omega)).trans_eq (hoff l hln))
        (hz.nonneg (by omega) (by omega))
      rw [hz0, zero_mul]
  have hcol := hz.row_sum (k := k) (by omega)
  rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add] at hcol
  · rw [hzero, zero_add, hcol, show ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) by omega]
  · intro l hl
    have hln := Finset.mem_range.mp hl
    exact le_antisymm
      ((hz.le_col (by omega) (by omega)).trans_eq (hoff l hln))
      (hz.nonneg (by omega) (by omega))

/-- One pure Picard step multiplies `mannResidualBound` by `ℓ`: `R_n = ℓ * R_{n - 1}`. -/
theorem mannResidualBound_picard_step {n : ℕ} {m : ℕ → ℕ → ℝ} (hm : IsMannCoeffs n m)
    (ℓ : ℝ) (hn1 : 1 ≤ n) (hdiag : m n n = 1) (hoff : ∀ k < n, m n k = 0) :
    mannResidualBound n m ℓ = ℓ * mannResidualBound (n - 1) m ℓ := by
  rw [mannResidualBound_def, Finset.sum_range_succ, Finset.sum_eq_zero]
  · rw [zero_add, hdiag, one_mul, mannOTDist_pred_self_of_picard_row hm ℓ hn1 hdiag hoff]
  · intro k hk
    rw [hoff k (Finset.mem_range.mp hk), zero_mul]

/-- Running `N - K` pure Picard steps after horizon `K ≤ N` yields
`R_N = ℓ ^ (N - K) * R_K`. -/
theorem mannResidualBound_picard_tail {N K : ℕ} {m : ℕ → ℕ → ℝ} (hm : IsMannCoeffs N m)
    (ℓ : ℝ) (hKN : K ≤ N) (hpic : ∀ n, K < n → n ≤ N → m n n = 1 ∧ ∀ k < n, m n k = 0) :
    mannResidualBound N m ℓ = ℓ ^ (N - K) * mannResidualBound K m ℓ := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, N - K = d := ⟨N - K, rfl⟩
  induction d generalizing N with
  | zero =>
    obtain rfl : N = K := by omega
    simp
  | succ d ih =>
    have hKN' : K < N := by omega
    obtain ⟨hdiag, hoff⟩ := hpic N hKN' le_rfl
    rw [mannResidualBound_picard_step hm ℓ (by omega) hdiag hoff,
      ih (hm.mono (by omega)) (by omega) (fun n h1 h2 ↦ hpic n h1 (by omega)) (by omega),
      show N - 1 - K = d by omega, show N - K = d + 1 by omega, pow_succ', mul_assoc]

/-- For `5/8 < ℓ`, the minimax-optimal Halpern residual bound satisfies
`R_N^H = ℓ ^ (N - N_*) * R_{N_*}^H` (`main.tex:1288`). -/
theorem mannResidualBound_minimaxHalpern_eq_horizon {ℓ : ℝ} (hℓ : (5 : ℝ) / 8 < ℓ) (N : ℕ) :
    mannResidualBound N (halpernMannCoeffs (minimaxHalpernSeq ℓ)) ℓ =
      ℓ ^ (N - minimaxHalpernHorizon ℓ N) *
        mannResidualBound (minimaxHalpernHorizon ℓ N)
          (halpernMannCoeffs (minimaxHalpernSeq ℓ)) ℓ := by
  refine mannResidualBound_picard_tail (isMannCoeffs_halpernMannCoeffs_minimax (by linarith) N)
    ℓ (minimaxHalpernHorizon_le ℓ N) fun n hnK hnN ↦ ?_
  have hmn1 := minimaxHalpernSeq_eq_one_of_gt_horizon hℓ hnK hnN
  have hn0 : n ≠ 0 := by omega
  refine ⟨?_, fun k hk ↦ ?_⟩
  · rw [halpernMannCoeffs_def, ite_eq_right hn0, ite_eq_right hn0, ite_eq_left (rfl : n = n), hmn1]
  · by_cases hk0 : k = 0
    · rw [halpernMannCoeffs_def, ite_eq_right hn0, ite_eq_left hk0, hmn1, sub_self]
    · rw [halpernMannCoeffs_def, ite_eq_right hn0, ite_eq_right hk0, ite_eq_right hk.ne]

/-- For `K ≤ N`, the Picard-tailed Perturbed Dual-Halpern residual bound satisfies
`R_N = ℓ ^ (N - K) * R_K(PDH)`. -/
theorem mannResidualBound_pdhPicardMannCoeffs_eq {N K : ℕ} (hKN : K ≤ N) (α : ℕ → ℝ)
    (δ₂ δ₁ ℓ : ℝ) (hmK : IsMannCoeffs K (pdhMannCoeffs K α δ₂ δ₁)) :
    mannResidualBound N (pdhPicardMannCoeffs N K α δ₂ δ₁) ℓ =
      ℓ ^ (N - K) * mannResidualBound K (pdhMannCoeffs K α δ₂ δ₁) ℓ := by
  have hmN := isMannCoeffs_pdhPicardMannCoeffs hKN hmK
  rw [mannResidualBound_picard_tail hmN ℓ hKN fun n hnK hnN ↦ ⟨by
      rw [pdhPicardMannCoeffs_def, ite_eq_right (by omega : ¬(n ≤ K)),
        ite_eq_left ⟨hnN, rfl⟩],
    fun k hk ↦ by
      rw [pdhPicardMannCoeffs_def, ite_eq_right (by omega : ¬(n ≤ K)),
        ite_eq_right (fun h : n ≤ N ∧ k = n ↦ hk.ne h.2)]⟩]
  congr 1
  exact mannResidualBound_congr
    (fun n hn i _ ↦ by rw [pdhPicardMannCoeffs_def, ite_eq_left hn]) ℓ

/-! ### 4. Terminal-row perturbation identity `R_N(δ₂, δ₁)` and `R_N(δ₂, 0)` -/

/-- For `0 ≤ i ≤ j < N`, `mannOTDist` for `pdhMannCoeffs N α δ₂ δ₁` does not depend on `δ₂`. -/
theorem mannOTDist_pdhMannCoeffs_eq_of_lt {N : ℕ} (α : ℕ → ℝ) (δ₂ δ₁ ℓ : ℝ) {i j : ℕ}
    (hij : i ≤ j) (hjN : j < N) :
    mannOTDist (pdhMannCoeffs N α δ₂ δ₁) ℓ (i : ℤ) (j : ℤ) =
      mannOTDist (pdhMannCoeffs N α 0 δ₁) ℓ (i : ℤ) (j : ℤ) := by
  refine mannOTDist_congr ℓ fun n hn k _ ↦ ?_
  have hnN : n < N := by omega
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn1
  · simp [pdhMannCoeffs_zero_row]
  · rcases eq_or_lt_of_le (show 1 ≤ n from hn1) with rfl | hn2
    · rw [pdhMannCoeffs_one_row, pdhMannCoeffs_one_row]
    · rw [pdhMannCoeffs_mid_row hn2 hnN, pdhMannCoeffs_mid_row hn2 hnN]

/-- For every `0 ≤ i < N`, perturbing the terminal row by `δ₂` shifts `d_{i, N}` by `+ δ₂`:
`d_{i, N}(δ₂, δ₁) = d_{i, N}(0, δ₁) + δ₂`. -/
theorem mannOTDist_pdhMannCoeffs_right_last {N : ℕ} (hN : 2 ≤ N) {α : ℕ → ℝ} {δ₂ δ₁ ℓ : ℝ}
    (hℓ₀ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1)
    (hm : IsMannCoeffs N (pdhMannCoeffs N α δ₂ δ₁))
    (hmono : IsMonotoneMann N (pdhMannCoeffs N α δ₂ δ₁))
    (hsim : IsSimpleOTMann N (pdhMannCoeffs N α δ₂ δ₁))
    (hm0 : IsMannCoeffs N (pdhMannCoeffs N α 0 δ₁))
    (hmono0 : IsMonotoneMann N (pdhMannCoeffs N α 0 δ₁))
    (hsim0 : IsSimpleOTMann N (pdhMannCoeffs N α 0 δ₁)) :
    ∀ {i : ℕ}, i < N →
      mannOTDist (pdhMannCoeffs N α δ₂ δ₁) ℓ (i : ℤ) (N : ℤ) =
        mannOTDist (pdhMannCoeffs N α 0 δ₁) ℓ (i : ℤ) (N : ℤ) + δ₂ := by
  intro i hiN
  rw [mannOTDist_eq_sum_simple hm hmono hsim hℓ₀ hℓ₁ hiN le_rfl,
    mannOTDist_eq_sum_simple hm0 hmono0 hsim0 hℓ₀ hℓ₁ hiN le_rfl]
  have hsum1 :
      (∑ k ∈ Finset.Ico (i + 1) N,
        pdhMannCoeffs N α δ₂ δ₁ N k *
          (ℓ * mannOTDist (pdhMannCoeffs N α δ₂ δ₁) ℓ ((i : ℤ) - 1) ((k : ℤ) - 1))) =
      ∑ k ∈ Finset.Ico (i + 1) N,
        pdhMannCoeffs N α 0 δ₁ N k *
          (ℓ * mannOTDist (pdhMannCoeffs N α 0 δ₁) ℓ ((i : ℤ) - 1) ((k : ℤ) - 1)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    have hcoeff : pdhMannCoeffs N α δ₂ δ₁ N k = pdhMannCoeffs N α 0 δ₁ N k := by
      rw [pdhMannCoeffs_last_row hN, pdhMannCoeffs_last_row hN]
      split_ifs <;> first | exfalso; omega | rfl
    rw [hcoeff]
    congr 2
    rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi1
    · rw [show (((0 : ℕ) : ℤ) - 1) = -1 from rfl,
        mannOTDist_neg_one_right _ _ (by omega), mannOTDist_neg_one_right _ _ (by omega)]
    · rw [show ((i : ℤ) - 1) = ((i - 1 : ℕ) : ℤ) by omega,
        show ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) by omega,
        mannOTDist_pdhMannCoeffs_eq_of_lt α δ₂ δ₁ ℓ (by omega) (by omega)]
  rw [hsum1]
  rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi1
  · simp only [Finset.range_zero, Finset.sum_empty, add_zero]
    have hmid_diff :
        (pdhMannCoeffs N α δ₂ δ₁ 0 0 - ∑ k ∈ Finset.Ico 0 N, pdhMannCoeffs N α δ₂ δ₁ N k) -
          (pdhMannCoeffs N α 0 δ₁ 0 0 - ∑ k ∈ Finset.Ico 0 N, pdhMannCoeffs N α 0 δ₁ N k) =
        δ₂ := by
      have hs := hm.sum_eq_one le_rfl
      have hs0 := hm0.sum_eq_one le_rfl
      rw [Finset.sum_range_succ, ← Nat.Ico_zero_eq_range] at hs hs0
      have h00 : pdhMannCoeffs N α δ₂ δ₁ 0 0 = 1 := by simp [pdhMannCoeffs_zero_row]
      have h00' : pdhMannCoeffs N α 0 δ₁ 0 0 = 1 := by simp [pdhMannCoeffs_zero_row]
      have hNN : pdhMannCoeffs N α δ₂ δ₁ N N = α 1 + δ₂ := by
        rw [pdhMannCoeffs_last_row hN,
          ite_eq_right_iff.mpr (fun _ ↦ by omega),
          ite_eq_right_iff.mpr (fun _ ↦ by omega),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      have hNN' : pdhMannCoeffs N α 0 δ₁ N N = α 1 := by
        rw [pdhMannCoeffs_last_row hN,
          ite_eq_right_iff.mpr (fun _ ↦ by omega),
          ite_eq_right_iff.mpr (fun _ ↦ by omega),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        ring
      rw [hNN] at hs; rw [hNN'] at hs0
      rw [h00, h00']
      linarith
    have hd_neg1 :
        ℓ * mannOTDist (pdhMannCoeffs N α δ₂ δ₁) ℓ (((0 : ℕ) : ℤ) - 1) ((N : ℤ) - 1) = 1 ∧
        ℓ * mannOTDist (pdhMannCoeffs N α 0 δ₁) ℓ (((0 : ℕ) : ℤ) - 1) ((N : ℤ) - 1) = 1 := by
      rw [show (((0 : ℕ) : ℤ) - 1) = -1 from rfl,
        mannOTDist_neg_one_right _ _ (by omega), mannOTDist_neg_one_right _ _ (by omega),
        mul_one_div_cancel hℓ₀.ne']
      exact ⟨rfl, rfl⟩
    rw [hd_neg1.1, hd_neg1.2, mul_one, mul_one]
    linarith
  · have him : ((i : ℤ) - 1) = ((i - 1 : ℕ) : ℤ) := by omega
    have hNm : ((N : ℤ) - 1) = ((N - 1 : ℕ) : ℤ) := by omega
    have hmid_eq :
        (pdhMannCoeffs N α δ₂ δ₁ i i - ∑ k ∈ Finset.Ico i N, pdhMannCoeffs N α δ₂ δ₁ N k) *
          (ℓ * mannOTDist (pdhMannCoeffs N α δ₂ δ₁) ℓ ((i : ℤ) - 1) ((N : ℤ) - 1)) =
        (pdhMannCoeffs N α 0 δ₁ i i - ∑ k ∈ Finset.Ico i N, pdhMannCoeffs N α 0 δ₁ N k) *
          (ℓ * mannOTDist (pdhMannCoeffs N α 0 δ₁) ℓ ((i : ℤ) - 1) ((N : ℤ) - 1)) := by
      have hii : pdhMannCoeffs N α δ₂ δ₁ i i = pdhMannCoeffs N α 0 δ₁ i i := by
        rcases eq_or_lt_of_le (show 1 ≤ i from hi1) with rfl | hi2
        · simp [pdhMannCoeffs_one_row]
        · rw [pdhMannCoeffs_mid_row hi2 hiN, pdhMannCoeffs_mid_row hi2 hiN]
      have hico : ∑ k ∈ Finset.Ico i N, pdhMannCoeffs N α δ₂ δ₁ N k =
          ∑ k ∈ Finset.Ico i N, pdhMannCoeffs N α 0 δ₁ N k :=
        Finset.sum_congr rfl fun k hk ↦ by
          rw [Finset.mem_Ico] at hk
          rw [pdhMannCoeffs_last_row hN, pdhMannCoeffs_last_row hN]
          split_ifs <;> first | exfalso; omega | rfl
      rw [hii, hico, him, hNm,
        mannOTDist_pdhMannCoeffs_eq_of_lt α δ₂ δ₁ ℓ (by omega) (by omega)]
    rw [hmid_eq]
    have htail :
        (∑ k ∈ Finset.range i,
          (pdhMannCoeffs N α δ₂ δ₁ i k - pdhMannCoeffs N α δ₂ δ₁ N k) *
            (ℓ * mannOTDist (pdhMannCoeffs N α δ₂ δ₁) ℓ ((k : ℤ) - 1) ((N : ℤ) - 1))) =
        (∑ k ∈ Finset.range i,
          (pdhMannCoeffs N α 0 δ₁ i k - pdhMannCoeffs N α 0 δ₁ N k) *
            (ℓ * mannOTDist (pdhMannCoeffs N α 0 δ₁) ℓ ((k : ℤ) - 1) ((N : ℤ) - 1))) + δ₂ := by
      have hi_succ : i = (i - 1) + 1 := by omega
      conv_lhs => arg 1; rw [hi_succ]
      conv_rhs => arg 1; arg 1; rw [hi_succ]
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hk0_d1 :
          ℓ * mannOTDist (pdhMannCoeffs N α δ₂ δ₁) ℓ (((0 : ℕ) : ℤ) - 1) ((N : ℤ) - 1) = 1 := by
        rw [show (((0 : ℕ) : ℤ) - 1) = -1 from rfl,
          mannOTDist_neg_one_right _ _ (by omega), mul_one_div_cancel hℓ₀.ne']
      have hk0_d2 :
          ℓ * mannOTDist (pdhMannCoeffs N α 0 δ₁) ℓ (((0 : ℕ) : ℤ) - 1) ((N : ℤ) - 1) = 1 := by
        rw [show (((0 : ℕ) : ℤ) - 1) = -1 from rfl,
          mannOTDist_neg_one_right _ _ (by omega), mul_one_div_cancel hℓ₀.ne']
      have hk0_coeff :
          (pdhMannCoeffs N α δ₂ δ₁ i 0 - pdhMannCoeffs N α δ₂ δ₁ N 0) -
            (pdhMannCoeffs N α 0 δ₁ i 0 - pdhMannCoeffs N α 0 δ₁ N 0) = δ₂ := by
        have hi0 : pdhMannCoeffs N α δ₂ δ₁ i 0 = pdhMannCoeffs N α 0 δ₁ i 0 := by
          rcases eq_or_lt_of_le (show 1 ≤ i from hi1) with rfl | hi2
          · simp [pdhMannCoeffs_one_row]
          · simp [pdhMannCoeffs_mid_row hi2 hiN]
        have hN0 : pdhMannCoeffs N α δ₂ δ₁ N 0 = 1 - α N - δ₂ := by
          simp [pdhMannCoeffs_last_row hN]
        have hN0' : pdhMannCoeffs N α 0 δ₁ N 0 = 1 - α N := by
          simp [pdhMannCoeffs_last_row hN]
        rw [hi0, hN0, hN0']; ring
      have hrest : ∑ k ∈ Finset.range (i - 1),
          (pdhMannCoeffs N α δ₂ δ₁ i (k + 1) - pdhMannCoeffs N α δ₂ δ₁ N (k + 1)) *
            (ℓ * mannOTDist (pdhMannCoeffs N α δ₂ δ₁) ℓ
              (((k + 1 : ℕ) : ℤ) - 1) ((N : ℤ) - 1)) =
          ∑ k ∈ Finset.range (i - 1),
            (pdhMannCoeffs N α 0 δ₁ i (k + 1) - pdhMannCoeffs N α 0 δ₁ N (k + 1)) *
              (ℓ * mannOTDist (pdhMannCoeffs N α 0 δ₁) ℓ
                (((k + 1 : ℕ) : ℤ) - 1) ((N : ℤ) - 1)) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' := Finset.mem_range.mp hk
        have hc1 : pdhMannCoeffs N α δ₂ δ₁ i (k + 1) = pdhMannCoeffs N α 0 δ₁ i (k + 1) := by
          rcases eq_or_lt_of_le (show 1 ≤ i from hi1) with rfl | hi2
          · omega
          · rw [pdhMannCoeffs_mid_row hi2 hiN, pdhMannCoeffs_mid_row hi2 hiN]
        have hc2 : pdhMannCoeffs N α δ₂ δ₁ N (k + 1) = pdhMannCoeffs N α 0 δ₁ N (k + 1) := by
          rw [pdhMannCoeffs_last_row hN, pdhMannCoeffs_last_row hN,
            ite_eq_right (by omega : ¬(k + 1 = 0)), ite_eq_right (by omega : ¬(k + 1 = 0)),
            ite_eq_left (by omega : k + 1 < N), ite_eq_left (by omega : k + 1 < N)]
        rw [hc1, hc2, show (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) by omega, hNm,
          mannOTDist_pdhMannCoeffs_eq_of_lt α δ₂ δ₁ ℓ (by omega) (by omega)]
      rw [hk0_d1, hk0_d2, mul_one, mul_one, hrest]
      linarith
    linarith

/-- Master terminal-row perturbation identity:
`R_N(δ₂, δ₁) = R_N(0, δ₁) - (1 - ℓ α_N - ℓ d_{N - 1, N}(0, δ₁)) δ₂ + ℓ δ₂^2`. -/
theorem mannResidualBound_pdhMannCoeffs_sub_delta2_zero {N : ℕ} (hN : 2 ≤ N) {α : ℕ → ℝ}
    {δ₂ δ₁ ℓ : ℝ} (hℓ₀ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1)
    (hm : IsMannCoeffs N (pdhMannCoeffs N α δ₂ δ₁))
    (hmono : IsMonotoneMann N (pdhMannCoeffs N α δ₂ δ₁))
    (hsim : IsSimpleOTMann N (pdhMannCoeffs N α δ₂ δ₁))
    (hm0 : IsMannCoeffs N (pdhMannCoeffs N α 0 δ₁))
    (hmono0 : IsMonotoneMann N (pdhMannCoeffs N α 0 δ₁))
    (hsim0 : IsSimpleOTMann N (pdhMannCoeffs N α 0 δ₁)) :
    mannResidualBound N (pdhMannCoeffs N α δ₂ δ₁) ℓ =
      mannResidualBound N (pdhMannCoeffs N α 0 δ₁) ℓ -
        (1 - ℓ * α N -
          ℓ * mannOTDist (pdhMannCoeffs N α 0 δ₁) ℓ ((N : ℤ) - 1) (N : ℤ)) * δ₂ +
        ℓ * δ₂ ^ 2 := by
  have hshift := @mannOTDist_pdhMannCoeffs_right_last N hN α δ₂ δ₁ ℓ hℓ₀ hℓ₁ hm hmono hsim
    hm0 hmono0 hsim0
  have hN_eq : (N - 1) + 1 = N := by omega
  conv_lhs =>
    rw [mannResidualBound_def, Finset.sum_range_succ',
      show N = (N - 1) + 1 by omega, Finset.sum_range_succ]
    simp only [hN_eq]
  conv_rhs =>
    arg 1; arg 1
    rw [mannResidualBound_def, Finset.sum_range_succ',
      show N = (N - 1) + 1 by omega, Finset.sum_range_succ]
    simp only [hN_eq]
  have hd_neg1 :
      ℓ * mannOTDist (pdhMannCoeffs N α δ₂ δ₁) ℓ (((0 : ℕ) : ℤ) - 1) (N : ℤ) = 1 ∧
      ℓ * mannOTDist (pdhMannCoeffs N α 0 δ₁) ℓ (((0 : ℕ) : ℤ) - 1) (N : ℤ) = 1 := by
    rw [show (((0 : ℕ) : ℤ) - 1) = -1 from rfl,
      mannOTDist_neg_one_nat, mannOTDist_neg_one_nat, mul_one_div_cancel hℓ₀.ne']
    exact ⟨rfl, rfl⟩
  have hN0 : pdhMannCoeffs N α δ₂ δ₁ N 0 = 1 - α N - δ₂ := by
    simp [pdhMannCoeffs_last_row hN]
  have hN0' : pdhMannCoeffs N α 0 δ₁ N 0 = 1 - α N := by
    simp [pdhMannCoeffs_last_row hN]
  have hNN : pdhMannCoeffs N α δ₂ δ₁ N N = α 1 + δ₂ := by
    rw [pdhMannCoeffs_last_row hN,
      ite_eq_right_iff.mpr (fun _ ↦ by omega),
      ite_eq_right_iff.mpr (fun _ ↦ by omega),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  have hNN' : pdhMannCoeffs N α 0 δ₁ N N = α 1 := by
    rw [pdhMannCoeffs_last_row hN,
      ite_eq_right_iff.mpr (fun _ ↦ by omega),
      ite_eq_right_iff.mpr (fun _ ↦ by omega),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    ring
  have hlast_shift := hshift (by omega : N - 1 < N)
  have hmid :
      (∑ i ∈ Finset.range (N - 1),
        pdhMannCoeffs N α δ₂ δ₁ N (i + 1) *
          (ℓ * mannOTDist (pdhMannCoeffs N α δ₂ δ₁) ℓ (((i + 1 : ℕ) : ℤ) - 1) (N : ℤ))) =
      (∑ i ∈ Finset.range (N - 1),
        pdhMannCoeffs N α 0 δ₁ N (i + 1) *
          (ℓ * mannOTDist (pdhMannCoeffs N α 0 δ₁) ℓ (((i + 1 : ℕ) : ℤ) - 1) (N : ℤ))) +
        ℓ * (α N - α 1) * δ₂ := by
    have hrew :
        (∑ i ∈ Finset.range (N - 1),
          pdhMannCoeffs N α δ₂ δ₁ N (i + 1) *
            (ℓ * mannOTDist (pdhMannCoeffs N α δ₂ δ₁) ℓ (((i + 1 : ℕ) : ℤ) - 1) (N : ℤ))) =
        (∑ i ∈ Finset.range (N - 1),
          pdhMannCoeffs N α 0 δ₁ N (i + 1) *
            (ℓ * mannOTDist (pdhMannCoeffs N α 0 δ₁) ℓ (((i + 1 : ℕ) : ℤ) - 1) (N : ℤ))) +
          ℓ * δ₂ * ∑ i ∈ Finset.range (N - 1), (α (N - i) - α (N - i - 1)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hin := Finset.mem_range.mp hi
      have hc : pdhMannCoeffs N α δ₂ δ₁ N (i + 1) = α (N - i) - α (N - i - 1) := by
        rw [pdhMannCoeffs_last_row hN, ite_eq_right_iff.mpr (fun _ ↦ by omega),
          ite_eq_left_iff.mpr (fun _ ↦ by omega),
          show N + 1 - (i + 1) = N - i by omega, show N - (i + 1) = N - i - 1 by omega]
      have hc0 : pdhMannCoeffs N α 0 δ₁ N (i + 1) = α (N - i) - α (N - i - 1) := by
        rw [pdhMannCoeffs_last_row hN, ite_eq_right_iff.mpr (fun _ ↦ by omega),
          ite_eq_left_iff.mpr (fun _ ↦ by omega),
          show N + 1 - (i + 1) = N - i by omega, show N - (i + 1) = N - i - 1 by omega]
      have hs := hshift (by omega : i < N)
      rw [hc, hc0, show (((i + 1 : ℕ) : ℤ) - 1) = (i : ℤ) by omega, hs]
      ring
    have hcongr : ∑ i ∈ Finset.range (N - 1), (α (N - i) - α (N - i - 1)) =
        ∑ k ∈ Finset.range (N - 1), (α (N + 1 - (1 + k)) - α (N - (1 + k))) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [show N + 1 - (1 + k) = N - k by omega, show N - (1 + k) = N - k - 1 by omega]
    have hico : ∑ j ∈ Finset.Ico 1 (1 + (N - 1)), (α (N + 1 - j) - α (N - j)) =
        α N - α 1 := by
      rw [sum_Icc_pdh_telescoping α le_rfl (by omega) (by omega),
        show N + 1 - 1 = N by omega, show N + 1 - (1 + (N - 1)) = 1 by omega]
    rw [hrew, hcongr,
      sum_range_shift_eq_Ico_pdh 1 (N - 1) (fun j ↦ α (N + 1 - j) - α (N - j)), hico]
    ring
  rw [hd_neg1.1, hd_neg1.2, hN0, hN0', hNN, hNN',
    show ((N : ℤ) - 1) = ((N - 1 : ℕ) : ℤ) by omega, hlast_shift, hmid]
  ring

/-- Exact step distance `d_{i, i + 1}(0, 0) = ℓ ^ i * ∏_{r = N - i}^N m^r` (`0 ≤ i < N`)
for unperturbed Dual-Halpern iteration. -/
theorem mannOTDist_pdhMannCoeffs_zero_zero_step {N : ℕ} (hN : 2 ≤ N) {ℓ : ℝ}
    (hℓ : (5 : ℝ) / 8 < ℓ) (hℓ₁ : ℓ ≤ 1) (hNlt : minimaxHalpernSeq ℓ N < 1) :
    ∀ {i : ℕ}, i < N →
      mannOTDist (pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0) ℓ (i : ℤ) ((i + 1 : ℕ) : ℤ) =
        ℓ ^ i * ∏ r ∈ Finset.Icc (N - i) N, minimaxHalpernSeq ℓ r := by
  have hℓ₀ : 0 < ℓ := by linarith
  have hm := isMannCoeffs_pdhMannCoeffs hN (monotone_minimaxHalpernSeq hℓ₀)
    (minimaxHalpernSeq_pos hℓ₀ le_rfl) hNlt le_rfl (sub_nonneg.mpr hNlt.le)
    le_rfl (minimaxHalpernSeq_pos hℓ₀ le_rfl)
  have hmono := isMonotoneMann_pdhMannCoeffs hN (monotone_minimaxHalpernSeq hℓ₀)
    (minimaxHalpernSeq_nonneg hℓ₀ 0) (minimaxHalpernSeq_pos hℓ₀ le_rfl)
    le_rfl le_rfl (minimaxHalpernSeq_pos hℓ₀ le_rfl)
  have hsim := isSimpleOTMann_pdhMannCoeffs hN (monotone_minimaxHalpernSeq hℓ₀)
    (minimaxHalpernSeq_nonneg hℓ₀ 0) (minimaxHalpernSeq_pos hℓ₀ le_rfl)
    hNlt le_rfl (sub_nonneg.mpr hNlt.le) le_rfl (minimaxHalpernSeq_pos hℓ₀ le_rfl)
  intro i
  induction i with
  | zero =>
    intro _
    rw [Nat.cast_zero, mannOTDist_zero_left hm hℓ₀ (by omega),
      pdhMannCoeffs_zero_zero hN _ (by omega) (Nat.zero_le 1),
      dualHalpernMannCoeffs_def, ite_eq_right Nat.one_ne_zero, ite_eq_left rfl,
      pow_zero, one_mul, Nat.sub_zero, Finset.Icc_self, Finset.prod_singleton]
    ring
  | succ k ih =>
    intro hkN
    rw [mannOTDist_eq_sum_simple hm hmono hsim hℓ₀ hℓ₁ (Nat.lt_succ_self (k + 1)) hkN,
      Finset.Ico_self, Finset.sum_empty, zero_add,
      show (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) by omega,
      show (((k + 1 + 1 : ℕ) : ℤ) - 1) = ((k + 1 : ℕ) : ℤ) by omega]
    have htail :
        (∑ s ∈ Finset.range (k + 1),
          (pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0 (k + 1) s -
            pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0 (k + 1 + 1) s) *
            (ℓ * mannOTDist (pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0) ℓ
              ((s : ℤ) - 1) ((k + 1 : ℕ) : ℤ))) = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hsk := Finset.mem_range.mp hs
      rw [pdhMannCoeffs_zero_zero hN _ (by omega) (by omega),
        pdhMannCoeffs_zero_zero hN _ (by omega) (by omega)]
      have heq : dualHalpernMannCoeffs N (minimaxHalpernSeq ℓ) (k + 1) s =
          dualHalpernMannCoeffs N (minimaxHalpernSeq ℓ) (k + 1 + 1) s := by
        simp only [dualHalpernMannCoeffs_def]; split_ifs <;> first | exfalso; omega | rfl
      rw [heq, sub_self, zero_mul]
    have hmid :
        pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0 (k + 1) (k + 1) -
          ∑ s ∈ Finset.Ico (k + 1) (k + 1 + 1),
            pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0 (k + 1 + 1) s =
        minimaxHalpernSeq ℓ (N - (k + 1)) := by
      rw [Nat.Ico_succ_singleton, Finset.sum_singleton,
        pdhMannCoeffs_zero_zero hN _ (by omega) le_rfl,
        pdhMannCoeffs_zero_zero hN _ (by omega) (by omega),
        dualHalpernMannCoeffs_def, dualHalpernMannCoeffs_def]
      split_ifs <;> first | exfalso; omega |
        (rw [show N + 1 - (k + 1) = N - k by omega]; ring)
    have hprod : ∏ r ∈ Finset.Icc (N - (k + 1)) N, minimaxHalpernSeq ℓ r =
        minimaxHalpernSeq ℓ (N - (k + 1)) *
          ∏ r ∈ Finset.Icc (N - k) N, minimaxHalpernSeq ℓ r := by
      have hins : Finset.Icc (N - (k + 1)) N =
          insert (N - (k + 1)) (Finset.Icc (N - k) N) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
    rw [htail, add_zero, hmid, ih (by omega), hprod, pow_succ']
    ring

/-- Terminal-row perturbation identity at `δ₁ = 0` (`main.tex:1146`):
`R_N(δ₂, 0) = R_N^H - g_N δ₂ + ℓ δ₂^2`. -/
theorem mannResidualBound_pdhMannCoeffs_delta1_zero {N : ℕ} (hN : 2 ≤ N) {ℓ : ℝ}
    (hℓ : (5 : ℝ) / 8 < ℓ) (hℓ₁ : ℓ ≤ 1) (hNlt : minimaxHalpernSeq ℓ N < 1) {δ₂ : ℝ}
    (hδ₂_0 : 0 ≤ δ₂) (hδ₂_1 : δ₂ ≤ 1 - minimaxHalpernSeq ℓ N) :
    mannResidualBound N (pdhMannCoeffs N (minimaxHalpernSeq ℓ) δ₂ 0) ℓ =
      mannResidualBound N (halpernMannCoeffs (minimaxHalpernSeq ℓ)) ℓ -
        halpernGain ℓ N * δ₂ + ℓ * δ₂ ^ 2 := by
  have hℓ₀ : 0 < ℓ := by linarith
  have hm := isMannCoeffs_pdhMannCoeffs hN (monotone_minimaxHalpernSeq hℓ₀)
    (minimaxHalpernSeq_pos hℓ₀ le_rfl) hNlt hδ₂_0 hδ₂_1 le_rfl (minimaxHalpernSeq_pos hℓ₀ le_rfl)
  have hmono := isMonotoneMann_pdhMannCoeffs hN (monotone_minimaxHalpernSeq hℓ₀)
    (minimaxHalpernSeq_nonneg hℓ₀ 0) (minimaxHalpernSeq_pos hℓ₀ le_rfl)
    hδ₂_0 le_rfl (minimaxHalpernSeq_pos hℓ₀ le_rfl)
  have hsim := isSimpleOTMann_pdhMannCoeffs hN (monotone_minimaxHalpernSeq hℓ₀)
    (minimaxHalpernSeq_nonneg hℓ₀ 0) (minimaxHalpernSeq_pos hℓ₀ le_rfl)
    hNlt hδ₂_0 hδ₂_1 le_rfl (minimaxHalpernSeq_pos hℓ₀ le_rfl)
  have hm0 := isMannCoeffs_pdhMannCoeffs hN (monotone_minimaxHalpernSeq hℓ₀)
    (minimaxHalpernSeq_pos hℓ₀ le_rfl) hNlt le_rfl (sub_nonneg.mpr hNlt.le)
    le_rfl (minimaxHalpernSeq_pos hℓ₀ le_rfl)
  have hmono0 := isMonotoneMann_pdhMannCoeffs hN (monotone_minimaxHalpernSeq hℓ₀)
    (minimaxHalpernSeq_nonneg hℓ₀ 0) (minimaxHalpernSeq_pos hℓ₀ le_rfl)
    le_rfl le_rfl (minimaxHalpernSeq_pos hℓ₀ le_rfl)
  have hsim0 := isSimpleOTMann_pdhMannCoeffs hN (monotone_minimaxHalpernSeq hℓ₀)
    (minimaxHalpernSeq_nonneg hℓ₀ 0) (minimaxHalpernSeq_pos hℓ₀ le_rfl)
    hNlt le_rfl (sub_nonneg.mpr hNlt.le) le_rfl (minimaxHalpernSeq_pos hℓ₀ le_rfl)
  rw [mannResidualBound_pdhMannCoeffs_sub_delta2_zero hN hℓ₀ hℓ₁ hm hmono hsim hm0 hmono0 hsim0]
  have h00 : mannResidualBound N (pdhMannCoeffs N (minimaxHalpernSeq ℓ) 0 0) ℓ =
      mannResidualBound N (halpernMannCoeffs (minimaxHalpernSeq ℓ)) ℓ := by
    rw [mannResidualBound_congr (fun n hn i hi ↦ pdhMannCoeffs_zero_zero hN _ hn hi) ℓ,
      mannResidualBound_dualHalpernMannCoeffs
        (isMannCoeffs_halpernMannCoeffs_minimax hℓ₀ N)
        (isMonotoneMann_halpernMannCoeffs_minimax hℓ₀ N)
        (isSimpleOTMann_halpernMannCoeffs_minimax hℓ₀ N) hℓ₀ hℓ₁]
  have hstep := mannOTDist_pdhMannCoeffs_zero_zero_step hN hℓ hℓ₁ hNlt (by omega : N - 1 < N)
  rw [show N - (N - 1) = 1 by omega, show N - 1 + 1 = N by omega,
    show ((N - 1 : ℕ) : ℤ) = ((N : ℤ) - 1) by omega] at hstep
  rw [h00, hstep, halpernGain_def]
  have hpow : ℓ * (ℓ ^ (N - 1) * ∏ r ∈ Finset.Icc 1 N, minimaxHalpernSeq ℓ r) =
      ℓ ^ N * ∏ r ∈ Finset.Icc 1 N, minimaxHalpernSeq ℓ r := by
    rw [← mul_assoc, ← pow_succ', show N - 1 + 1 = N by omega]
  rw [hpow]

end Papers.arxiv_2609_08151
