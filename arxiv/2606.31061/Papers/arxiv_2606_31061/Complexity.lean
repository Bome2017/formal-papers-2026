module

/- Source paper attribution (adapted work):
Title: Online TT-ALS for Streaming Tensor Decomposition with Incremental Orthogonalization
Authors: Hiroki Takeda, Yuto Miyatake, Daisuke Furihata
Source: arXiv:2606.31061 (2026-06-30), https://arxiv.org/abs/2606.31061
Copyright: Copyright (c) 2026 Hiroki Takeda, Yuto Miyatake, Daisuke Furihata
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Computational Complexity Analysis of Online TT-ALS

Formalization of Section 4.2 (`\label{subsec:computational_complexity}`, lines 617--665) of
Hiroki Takeda, Yuto Miyatake, and Daisuke Furihata,
*"Online TT-ALS for Streaming Tensor Decomposition with Incremental Orthogonalization"*
(`main.tex`, `arXiv:2606.31061`).

For an order-`n` streaming tensor with uniform spatial mode size `I` and uniform TT-rank `r`
(boundary ranks `r₀ = rₙ = 1`), we define the exact per-phase algebraic operation counts across the
four phases of one Online TT-ALS step—right orthogonalization, interface contractions, local core
and final weight updates, and left orthogonalization—prove the sharp per-phase and combined upper
bounds via finite geometric series estimates, establish leading-term dominance `O(n I^(n-1) r)` in
the regime `r ≤ I` and `n * r ^ 2 ≤ I ^ (n - 2)`, prove strict improvement over the quadratic-in-`r`
TT-FOA baseline `I ^ (n - 1) * r ^ 2` once `n + 11 < r`, and verify concrete evaluation and
dominance witnesses at `n = 5, I = 30`.

## Main declarations

- **Per-phase operation counts**: `Papers.«arxiv-2606.31061».rightOrthoCost`,
  `Papers.«arxiv-2606.31061».contractionCost`, `Papers.«arxiv-2606.31061».coreUpdateCost`,
  `Papers.«arxiv-2606.31061».leftOrthoCost`, `Papers.«arxiv-2606.31061».onlineTTALSStepCost`,
  together with definitional unfolding lemmas (`rightOrthoCost_def`, `contractionCost_def`,
  `coreUpdateCost_def`, `leftOrthoCost_def`, `onlineTTALSStepCost_def`).
- **Per-phase bounds**: `Papers.«arxiv-2606.31061».rightOrthoCost_le`,
  `Papers.«arxiv-2606.31061».contractionCost_le`, `Papers.«arxiv-2606.31061».coreUpdateCost_le`,
  `Papers.«arxiv-2606.31061».leftOrthoCost_le`.
- **Combined bound, dominance, and TT-FOA comparison**:
  `Papers.«arxiv-2606.31061».onlineTTALSStepCost_le`,
  `Papers.«arxiv-2606.31061».onlineTTALSStepCost_le_dominant`,
  `Papers.«arxiv-2606.31061».onlineTTALSStepCost_lt_ttfoa`.
- **Concrete witnesses (`n = 5, I = 30`)**:
  `Papers.«arxiv-2606.31061».onlineTTALSStepCost_five_thirty_three`,
  `Papers.«arxiv-2606.31061».onlineTTALSStepCost_five_thirty_three_dominant`,
  `Papers.«arxiv-2606.31061».onlineTTALSStepCost_five_thirty_twenty`,
  `Papers.«arxiv-2606.31061».onlineTTALSStepCost_five_thirty_twenty_lt_ttfoa`.

## Source correspondence

`main.tex` (`arXiv:2606.31061`), Section 4.2
(`\label{subsec:computational_complexity}`, lines 617--665) and Algorithm 1
(`\label{alg:online-tt-als}`, lines 460--490):
- **Right orthogonalization (lines 460--465, 626--632)**:
  `Papers.«arxiv-2606.31061».rightOrthoCost`, `rightOrthoCost_def`, `rightOrthoCost_le`.
- **Left/right interface contractions (lines 468--471, 487, 634--640)**:
  `Papers.«arxiv-2606.31061».contractionCost`, `contractionCost_def`, `contractionCost_le`.
- **Core and final weight updates (lines 476, 490, 642--649)**:
  `Papers.«arxiv-2606.31061».coreUpdateCost`, `coreUpdateCost_def`, `coreUpdateCost_le`.
- **Left orthogonalization (lines 478--485, 651--657)**:
  `Papers.«arxiv-2606.31061».leftOrthoCost`, `leftOrthoCost_def`, `leftOrthoCost_le`.
- **Total per-step complexity and TT-FOA comparison (lines 659--664)**:
  `Papers.«arxiv-2606.31061».onlineTTALSStepCost`, `onlineTTALSStepCost_def`,
  `onlineTTALSStepCost_le`, `onlineTTALSStepCost_le_dominant`, `onlineTTALSStepCost_lt_ttfoa`.
- **Synthetic higher-order tensor parameters (`n = 5, I = 30`, Section 5.1, line 674)**:
  `Papers.«arxiv-2606.31061».onlineTTALSStepCost_five_thirty_three`,
  `onlineTTALSStepCost_five_thirty_three_dominant`,
  `onlineTTALSStepCost_five_thirty_twenty`,
  `onlineTTALSStepCost_five_thirty_twenty_lt_ttfoa`.
-/

@[expose] public section

namespace Papers.arxiv_2606_31061

/-! ### Finite Geometric-Series Helpers -/

private lemma sum_range_pow_le {I : ℕ} (hI : 2 ≤ I) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), I ^ j ≤ 2 * I ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hmul : 2 * I ^ m ≤ I * I ^ m := Nat.mul_le_mul_right _ hI
    calc (∑ j ∈ Finset.range (m + 1), I ^ j) + I ^ (m + 1)
        ≤ 2 * I ^ m + I ^ (m + 1) := Nat.add_le_add_right ih _
      _ ≤ I * I ^ m + I ^ (m + 1) := Nat.add_le_add_right hmul _
      _ = 2 * I ^ (m + 1) := by ring

private lemma sum_image_pow_le {s : Finset ℕ} {f : ℕ → ℕ} {I m : ℕ} (hI : 2 ≤ I)
    (hmap : ∀ k ∈ s, f k < m + 1)
    (hinj : ∀ k₁ ∈ s, ∀ k₂ ∈ s, f k₁ = f k₂ → k₁ = k₂) :
    ∑ k ∈ s, I ^ f k ≤ 2 * I ^ m := by
  have himg : s.image f ⊆ Finset.range (m + 1) :=
    Finset.image_subset_iff.mpr fun k hk ↦ Finset.mem_range.mpr (hmap k hk)
  calc ∑ k ∈ s, I ^ f k
      = ∑ j ∈ s.image f, I ^ j := (Finset.sum_image hinj).symm
    _ ≤ ∑ j ∈ Finset.range (m + 1), I ^ j :=
      Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ Nat.zero_le _
    _ ≤ 2 * I ^ m := sum_range_pow_le hI m

/-! ### Per-Phase Algebraic Operation Counts -/

/-- Algebraic operation count for the right-orthogonalization phase of one Online TT-ALS step on
an order-`n` tensor with mode size `I` and uniform TT-rank `r`: `(n - 2)` LQ decompositions on
`r × (I * r)` matrices (`I * r ^ 3` each), `(n - 2)` left-neighbor absorptions (`I * r ^ 3` each),
and `r` operations to normalize the final vector `g_n`. -/
def rightOrthoCost (n I r : ℕ) : ℕ :=
  (n - 2) * (I * r ^ 3) + (n - 2) * (I * r ^ 3) + r

/-- Definitional expansion of `rightOrthoCost`. -/
theorem rightOrthoCost_def (n I r : ℕ) :
    rightOrthoCost n I r = (n - 2) * (I * r ^ 3) + (n - 2) * (I * r ^ 3) + r := rfl

/-- Right orthogonalization costs at most `2 * n * I * r ^ 3 + r` operations (`O(n I r ^ 3)`). -/
theorem rightOrthoCost_le (n I r : ℕ) :
    rightOrthoCost n I r ≤ 2 * n * I * r ^ 3 + r := by
  rw [rightOrthoCost_def]
  have hmul : (n - 2) * (I * r ^ 3) ≤ n * (I * r ^ 3) := Nat.mul_le_mul_right _ (Nat.sub_le n 2)
  linarith

/-- Algebraic operation count for computing the left and right contraction interfaces `A_k`
(`k ∈ Finset.Icc 2 (n - 1)`, cost `I ^ (k - 1) * r ^ 2`) and `B_k` (`k ∈ Finset.Icc 1 (n - 2)`,
cost `I ^ (n - k - 1) * r ^ 2`) during one Online TT-ALS step. -/
def contractionCost (n I r : ℕ) : ℕ :=
  (∑ k ∈ Finset.Icc 2 (n - 1), I ^ (k - 1) * r ^ 2) +
    (∑ k ∈ Finset.Icc 1 (n - 2), I ^ (n - k - 1) * r ^ 2)

/-- Definitional expansion of `contractionCost`. -/
theorem contractionCost_def (n I r : ℕ) :
    contractionCost n I r =
      (∑ k ∈ Finset.Icc 2 (n - 1), I ^ (k - 1) * r ^ 2) +
        (∑ k ∈ Finset.Icc 1 (n - 2), I ^ (n - k - 1) * r ^ 2) := rfl

/-- Geometric-series upper bound on interface contraction costs: for `2 ≤ I` (and every order `n`,
in particular `3 ≤ n`), `contractionCost n I r ≤ 4 * I ^ (n - 2) * r ^ 2`. -/
theorem contractionCost_le {n I r : ℕ} (hI : 2 ≤ I) :
    contractionCost n I r ≤ 4 * I ^ (n - 2) * r ^ 2 := by
  rw [contractionCost_def, ← Finset.sum_mul, ← Finset.sum_mul]
  have hleft : ∑ k ∈ Finset.Icc 2 (n - 1), I ^ (k - 1) ≤ 2 * I ^ (n - 2) := by
    apply sum_image_pow_le hI
    · intro k hk
      rw [Finset.mem_Icc] at hk
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_Icc] at hk₁ hk₂
      omega
  have hright : ∑ k ∈ Finset.Icc 1 (n - 2), I ^ (n - k - 1) ≤ 2 * I ^ (n - 2) := by
    apply sum_image_pow_le hI
    · intro k hk
      rw [Finset.mem_Icc] at hk
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_Icc] at hk₁ hk₂
      omega
  have h1 := Nat.mul_le_mul_right (r ^ 2) hleft
  have h2 := Nat.mul_le_mul_right (r ^ 2) hright
  linarith

/-- Algebraic operation count for updating the TT cores and final weight vector:
`k = 1` costs `I ^ (n - 1) * r`, intermediate cores `k ∈ Finset.Icc 2 (n - 2)` cost
`I ^ (n - 1) * r + I ^ (n - k) * r ^ 2` each, `k = n - 1` costs `I ^ (n - 1) * r`, and the final
weight update `g_n ← A_n^T vec(X_t)` costs `I ^ (n - 1) * r`. -/
def coreUpdateCost (n I r : ℕ) : ℕ :=
  I ^ (n - 1) * r +
    (∑ k ∈ Finset.Icc 2 (n - 2), (I ^ (n - 1) * r + I ^ (n - k) * r ^ 2)) +
    I ^ (n - 1) * r + I ^ (n - 1) * r

/-- Definitional expansion of `coreUpdateCost`. -/
theorem coreUpdateCost_def (n I r : ℕ) :
    coreUpdateCost n I r =
      I ^ (n - 1) * r +
        (∑ k ∈ Finset.Icc 2 (n - 2), (I ^ (n - 1) * r + I ^ (n - k) * r ^ 2)) +
        I ^ (n - 1) * r + I ^ (n - 1) * r := rfl

/-- Core-update upper bound: for `3 ≤ n` and `2 ≤ I`,
`coreUpdateCost n I r ≤ n * I ^ (n - 1) * r + 2 * I ^ (n - 2) * r ^ 2`. -/
theorem coreUpdateCost_le {n I r : ℕ} (hn : 3 ≤ n) (hI : 2 ≤ I) :
    coreUpdateCost n I r ≤ n * I ^ (n - 1) * r + 2 * I ^ (n - 2) * r ^ 2 := by
  rw [coreUpdateCost_def, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
    ← Finset.sum_mul]
  have hpow : ∑ k ∈ Finset.Icc 2 (n - 2), I ^ (n - k) ≤ 2 * I ^ (n - 2) := by
    apply sum_image_pow_le hI
    · intro k hk
      rw [Finset.mem_Icc] at hk
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_Icc] at hk₁ hk₂
      omega
  have hmid : (n - 2 + 1 - 2) * (I ^ (n - 1) * r) + 3 * (I ^ (n - 1) * r) =
      n * I ^ (n - 1) * r := by
    have hcnt : n - 2 + 1 - 2 + 3 = n := by omega
    calc (n - 2 + 1 - 2) * (I ^ (n - 1) * r) + 3 * (I ^ (n - 1) * r)
        = (n - 2 + 1 - 2 + 3) * (I ^ (n - 1) * r) := by ring
      _ = n * I ^ (n - 1) * r := by rw [hcnt, mul_assoc]
  have hr2 := Nat.mul_le_mul_right (r ^ 2) hpow
  linarith

/-- Algebraic operation count for the left-orthogonalization phase: `(n - 1)` QR decompositions on
`(I * r) × r` matrices (`I * r ^ 3` each), `(n - 2)` right-neighbor `R`-absorptions (`I * r ^ 3`
each), and `r ^ 2` operations for `R * g_n`. -/
def leftOrthoCost (n I r : ℕ) : ℕ :=
  (n - 1) * (I * r ^ 3) + (n - 2) * (I * r ^ 3) + r ^ 2

/-- Definitional expansion of `leftOrthoCost`. -/
theorem leftOrthoCost_def (n I r : ℕ) :
    leftOrthoCost n I r = (n - 1) * (I * r ^ 3) + (n - 2) * (I * r ^ 3) + r ^ 2 := rfl

/-- Left orthogonalization costs at most `2 * n * I * r ^ 3 + r ^ 2` operations (`O(n I r ^ 3)`). -/
theorem leftOrthoCost_le (n I r : ℕ) :
    leftOrthoCost n I r ≤ 2 * n * I * r ^ 3 + r ^ 2 := by
  rw [leftOrthoCost_def]
  have h1 : (n - 1) * (I * r ^ 3) ≤ n * (I * r ^ 3) := Nat.mul_le_mul_right _ (Nat.sub_le n 1)
  have h2 : (n - 2) * (I * r ^ 3) ≤ n * (I * r ^ 3) := Nat.mul_le_mul_right _ (Nat.sub_le n 2)
  linarith

/-! ### Total Per-Step Cost, Dominance Bound, and Comparison with TT-FOA -/

/-- Total algebraic operation count of one Online TT-ALS step on an order-`n` streaming tensor
with uniform spatial mode size `I` and uniform TT-rank `r`. -/
def onlineTTALSStepCost (n I r : ℕ) : ℕ :=
  rightOrthoCost n I r + contractionCost n I r + coreUpdateCost n I r + leftOrthoCost n I r

/-- Definitional expansion of `onlineTTALSStepCost`. -/
theorem onlineTTALSStepCost_def (n I r : ℕ) :
    onlineTTALSStepCost n I r =
      rightOrthoCost n I r + contractionCost n I r + coreUpdateCost n I r +
        leftOrthoCost n I r := rfl

/-- Combined per-step complexity bound: for `3 ≤ n` and `2 ≤ I`,
`onlineTTALSStepCost n I r ≤ n * I ^ (n - 1) * r + 6 * I ^ (n - 2) * r ^ 2 + 5 * n * I * r ^ 3`.
(Holds for every `r : ℕ`, in particular for all positive TT-ranks `1 ≤ r`.) -/
theorem onlineTTALSStepCost_le {n I r : ℕ} (hn : 3 ≤ n) (hI : 2 ≤ I) :
    onlineTTALSStepCost n I r ≤
      n * I ^ (n - 1) * r + 6 * I ^ (n - 2) * r ^ 2 + 5 * n * I * r ^ 3 := by
  rw [onlineTTALSStepCost_def]
  have hro := rightOrthoCost_le n I r
  have hct := contractionCost_le (n := n) (r := r) hI
  have hcu := coreUpdateCost_le (r := r) hn hI
  have hlo := leftOrthoCost_le n I r
  have hrpow : r + r ^ 2 ≤ 2 * r ^ 3 := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · have h1 : r ≤ r ^ 2 := by
        calc r = r * 1 := (Nat.mul_one r).symm
          _ ≤ r * r := Nat.mul_le_mul_left r hr
          _ = r ^ 2 := (sq r).symm
      have h2 : r ^ 2 ≤ r ^ 3 := by
        calc r ^ 2 = r ^ 2 * 1 := (Nat.mul_one (r ^ 2)).symm
          _ ≤ r ^ 2 * r := Nat.mul_le_mul_left (r ^ 2) hr
          _ = r ^ 3 := (pow_succ r 2).symm
      omega
  have hni : 2 ≤ n * I := by nlinarith
  have hr3 : 2 * r ^ 3 ≤ n * I * r ^ 3 := by
    calc 2 * r ^ 3 ≤ (n * I) * r ^ 3 := Nat.mul_le_mul_right _ hni
      _ = n * I * r ^ 3 := rfl
  linarith

/-- Leading-term dominance bound: under `3 ≤ n`, `2 ≤ I`, `r ≤ I`, and `n * r ^ 2 ≤ I ^ (n - 2)`,
the spatial-slice linear-in-`r` term dominates, yielding
`onlineTTALSStepCost n I r ≤ (n + 11) * I ^ (n - 1) * r`. -/
theorem onlineTTALSStepCost_le_dominant {n I r : ℕ} (hn : 3 ≤ n) (hI : 2 ≤ I)
    (hrI : r ≤ I) (hnr : n * r ^ 2 ≤ I ^ (n - 2)) :
    onlineTTALSStepCost n I r ≤ (n + 11) * I ^ (n - 1) * r := by
  have hstep := onlineTTALSStepCost_le (r := r) hn hI
  have hpow : I ^ (n - 1) = I ^ (n - 2) * I := by
    have hsucc : n - 1 = (n - 2) + 1 := by omega
    rw [hsucc, pow_succ]
  have hterm2 : I ^ (n - 2) * r ^ 2 ≤ I ^ (n - 1) * r := by
    calc I ^ (n - 2) * r ^ 2 = I ^ (n - 2) * r * r := by ring
      _ ≤ I ^ (n - 2) * I * r := by
        exact Nat.mul_le_mul_right r (Nat.mul_le_mul_left (I ^ (n - 2)) hrI)
      _ = I ^ (n - 1) * r := by rw [← hpow]
  have hterm3 : n * I * r ^ 3 ≤ I ^ (n - 1) * r := by
    calc n * I * r ^ 3 = I * (n * r ^ 2) * r := by ring
      _ ≤ I * I ^ (n - 2) * r := by
        exact Nat.mul_le_mul_right r (Nat.mul_le_mul_left I hnr)
      _ = I ^ (n - 1) * r := by rw [mul_comm I (I ^ (n - 2)), ← hpow]
  calc onlineTTALSStepCost n I r
      ≤ n * I ^ (n - 1) * r + 6 * I ^ (n - 2) * r ^ 2 + 5 * n * I * r ^ 3 := hstep
    _ ≤ n * I ^ (n - 1) * r + 6 * (I ^ (n - 1) * r) + 5 * (I ^ (n - 1) * r) := by
      have h6 : 6 * I ^ (n - 2) * r ^ 2 ≤ 6 * (I ^ (n - 1) * r) := by
        simpa [mul_assoc] using Nat.mul_le_mul_left 6 hterm2
      have h5 : 5 * n * I * r ^ 3 ≤ 5 * (I ^ (n - 1) * r) := by
        simpa [mul_assoc] using Nat.mul_le_mul_left 5 hterm3
      linarith
    _ = (n + 11) * I ^ (n - 1) * r := by ring

/-- Strict improvement over the TT-FOA baseline `I ^ (n - 1) * r ^ 2`: when `3 ≤ n`, `2 ≤ I`,
`r ≤ I`, `n * r ^ 2 ≤ I ^ (n - 2)`, and `n + 11 < r`, Online TT-ALS requires strictly fewer
operations per step than `I ^ (n - 1) * r ^ 2`. -/
theorem onlineTTALSStepCost_lt_ttfoa {n I r : ℕ} (hn : 3 ≤ n) (hI : 2 ≤ I)
    (hrI : r ≤ I) (hnr : n * r ^ 2 ≤ I ^ (n - 2)) (hbig : n + 11 < r) :
    onlineTTALSStepCost n I r < I ^ (n - 1) * r ^ 2 := by
  have hdom := onlineTTALSStepCost_le_dominant hn hI hrI hnr
  have hrpos : 0 < r := by omega
  have hIpos : 0 < I := by omega
  have hprodpos : 0 < I ^ (n - 1) * r := Nat.mul_pos (pow_pos hIpos _) hrpos
  calc onlineTTALSStepCost n I r
      ≤ (n + 11) * (I ^ (n - 1) * r) := by simpa [mul_assoc] using hdom
    _ < r * (I ^ (n - 1) * r) := Nat.mul_lt_mul_of_pos_right hbig hprodpos
    _ = I ^ (n - 1) * r ^ 2 := by ring

/-! ### Concrete Evaluation and Dominance Witnesses (`n = 5, I = 30`) -/

/-- Exact operation count witness at `n = 5, I = 30, r = 3` (synthetic high-order tensor
dimensions from Section 5.1): `onlineTTALSStepCost 5 30 3 = 12914382`. -/
theorem onlineTTALSStepCost_five_thirty_three :
    onlineTTALSStepCost 5 30 3 = 12914382 := by
  rw [onlineTTALSStepCost_def, rightOrthoCost_def, contractionCost_def, coreUpdateCost_def,
    leftOrthoCost_def]
  simp only [Nat.Icc_eq_range', Finset.sum_mk, List.range']
  norm_num

/-- Dominance-regime witness at `n = 5, I = 30, r = 3`: satisfies `3 ≤ 30`, `5 * 3 ^ 2 ≤ 30 ^ 3`,
and the explicit dominance bound `onlineTTALSStepCost 5 30 3 ≤ (5 + 11) * 30 ^ 4 * 3`. -/
theorem onlineTTALSStepCost_five_thirty_three_dominant :
    3 ≤ 30 ∧ 5 * 3 ^ 2 ≤ 30 ^ (5 - 2) ∧
      onlineTTALSStepCost 5 30 3 ≤ (5 + 11) * 30 ^ (5 - 1) * 3 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  exact onlineTTALSStepCost_le_dominant (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Exact operation count witness at `n = 5, I = 30, r = 20`:
`onlineTTALSStepCost 5 30 20 = 117624420`. -/
theorem onlineTTALSStepCost_five_thirty_twenty :
    onlineTTALSStepCost 5 30 20 = 117624420 := by
  rw [onlineTTALSStepCost_def, rightOrthoCost_def, contractionCost_def, coreUpdateCost_def,
    leftOrthoCost_def]
  simp only [Nat.Icc_eq_range', Finset.sum_mk, List.range']
  norm_num

/-- Non-vacuity and strict TT-FOA improvement witness at `n = 5, I = 30, r = 20`: verifies all
hypotheses of `onlineTTALSStepCost_lt_ttfoa` (`5 + 11 < 20`, `20 ≤ 30`, `5 * 20 ^ 2 ≤ 30 ^ 3`)
and yields `onlineTTALSStepCost 5 30 20 < 30 ^ (5 - 1) * 20 ^ 2` (`117624420 < 324000000`). -/
theorem onlineTTALSStepCost_five_thirty_twenty_lt_ttfoa :
    5 + 11 < 20 ∧ 5 * 20 ^ 2 ≤ 30 ^ (5 - 2) ∧
      onlineTTALSStepCost 5 30 20 < 30 ^ (5 - 1) * 20 ^ 2 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  exact onlineTTALSStepCost_lt_ttfoa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

end Papers.arxiv_2606_31061
