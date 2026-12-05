module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bogdan Dumitru and Mihai Prunescu, "Straight-line programs for the solutions of Pell's equation",
arXiv:2609.28649, https://arxiv.org/abs/2609.28649. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2609_28649.ArithSLP
public import Papers.arxiv_2609_28649.Counting
public import Papers.arxiv_2609_28649.Reconstruction

import Mathlib.Tactic.Positivity

/-!
# Packed Integers and Hamming-Weight Counting for Pell Programs

This module defines the five named packed integers (`packedSC`, `packedSO`, `packedQC`,
`packedQO`, `packedQTY`) encoding signed and squared Pell residuals across the square box
`{0, …, K - 1}²` with coordinate multiplicities `x + 2 * K * y`, `x`, and `y`, and proves their
binary digit-length upper bounds, corner lower bounds, positivity bounds, exact binary
Hamming-weight and integer-division formulas, and smaller-`e` parameter admissibility bounds.

## Main declarations

- **Named packed integers**: `packedSC`, `packedSC_def`, `packedSO`, `packedSO_def`, `packedQC`,
  `packedQC_def`, `packedQO`, `packedQO_def`, `packedQTY`, `packedQTY_def`.
- **Arithmetic bridge and positivity bounds**: `three_le_K_of_pellX`, `d_lt_K_sq_of_pellX`,
  `K_pow_four_lt_two_pow`, `one_le_w_of_sq_hyp`, `one_le_packedSC`, `one_le_packedSO`,
  `one_le_packedQC`, `one_le_packedQO`, `one_le_packedQTY`.
- **Binary digit-length upper bounds**: `bitLen_packedSC_le`, `bitLen_packedSO_le`,
  `bitLen_packedQC_le`, `bitLen_packedQO_le`, `bitLen_packedQTY_le`.
- **Corner lower bounds**: `pow_le_packedSC`, `pow_le_packedSO`, `pow_le_packedQC`,
  `pow_le_packedQO`, `pow_le_packedQTY`.
- **Exact Hamming-weight and quotient formulas**: `popcount_packedSC_eq`, `popcount_packedSC_div`,
  `popcount_packedSC_div_thm`, `popcount_packedSC_div_pow_six`, `popcount_packedSO_eq`,
  `popcount_packedSO_div`, `popcount_packedSO_div_thm`, `popcount_packedQC`,
  `popcount_packedQC_div`, `popcount_packedQO`, `popcount_packedQO_div`, `popcount_packedQTY`,
  `popcount_packedQTY_div`.
- **Smaller-`e` parameter admissibility**: `packedSC_smallE_admissible`,
  `packedSO_smallE_admissible`, `packedQC_smallE_admissible`, `packedQO_smallE_admissible`,
  `packedQTY_smallE_admissible`.

## Source correspondence

`mainnew_3.tex` (`arXiv:2609.28649`):
- Section `\label{sec:counting}`: `packedSC`, `packedSO`, `packedQC`,
  `packedQO`, `packedQTY`, `popcount_packedSC_eq`, `popcount_packedSC_div`,
  `popcount_packedSC_div_pow_six`, `popcount_packedSO_eq`, `popcount_packedSO_div`,
  `popcount_packedQC`, `popcount_packedQC_div`, `popcount_packedQO`, `popcount_packedQO_div`,
  `popcount_packedQTY`, `popcount_packedQTY_div`.
- Sections `\label{sec:sc}`–`\label{sec:qt}`: `bitLen_packedSC_le`, `bitLen_packedSO_le`,
  `bitLen_packedQC_le`, `bitLen_packedQO_le`, `bitLen_packedQTY_le`,
  `popcount_packedSC_div_thm`, `popcount_packedSO_div_thm`.
- Section `\label{sec:expanded-size}`: `pow_le_packedSC`,
  `pow_le_packedSO`, `pow_le_packedQC`, `pow_le_packedQO`, `pow_le_packedQTY`,
  `packedSC_smallE_admissible`, `packedSO_smallE_admissible`, `packedQC_smallE_admissible`,
  `packedQO_smallE_admissible`, `packedQTY_smallE_admissible`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_28649.SLP

/-! ### Named packed integers -/

/-- Packed integer encoding signed Pell residuals `pellResidual d x y` on `{0, …, K - 1}²` with
combined repetition weight `x + 2 * K * y` in base `2 ^ (3 * w)`. -/
def packedSC (d K w : ℕ) : ℕ :=
  cellPacking K ((2 ^ (3 * w)) ^ (K + K ^ 2)) ((2 ^ (3 * w)) ^ (1 + 2 * K ^ 3))
    (fun x y ↦ signedDigit w (pellResidual d x y)) / ((2 ^ (3 * w)) ^ (K ^ 2) - 1)

/-- Definitional expansion of `packedSC`. -/
theorem packedSC_def (d K w : ℕ) :
    packedSC d K w =
      cellPacking K ((2 ^ (3 * w)) ^ (K + K ^ 2)) ((2 ^ (3 * w)) ^ (1 + 2 * K ^ 3))
        (fun x y ↦ signedDigit w (pellResidual d x y)) / ((2 ^ (3 * w)) ^ (K ^ 2) - 1) := rfl

/-- Packed integer encoding signed Pell residuals `pellResidual d x y` on `{0, …, K - 1}²` with
single-coordinate repetition weight `x` in base `2 ^ (3 * w)`. -/
def packedSO (d K w : ℕ) : ℕ :=
  cellPacking K ((2 ^ (3 * w)) ^ (K + K ^ 2)) (2 ^ (3 * w))
    (fun x y ↦ signedDigit w (pellResidual d x y)) / ((2 ^ (3 * w)) ^ (K ^ 2) - 1)

/-- Definitional expansion of `packedSO`. -/
theorem packedSO_def (d K w : ℕ) :
    packedSO d K w =
      cellPacking K ((2 ^ (3 * w)) ^ (K + K ^ 2)) (2 ^ (3 * w))
        (fun x y ↦ signedDigit w (pellResidual d x y)) / ((2 ^ (3 * w)) ^ (K ^ 2) - 1) := rfl

/-- Packed integer encoding squared Pell residuals `(pellResidual d x y) ^ 2` on `{0, …, K - 1}²`
with combined repetition weight `x + 2 * K * y` in base `2 ^ (2 * w)`. -/
def packedQC (d K w : ℕ) : ℕ :=
  cellPacking K ((2 ^ (2 * w)) ^ (K + K ^ 2)) ((2 ^ (2 * w)) ^ (1 + 2 * K ^ 3))
    (fun x y ↦ signedDigit w ((pellResidual d x y) ^ 2)) / ((2 ^ (2 * w)) ^ (K ^ 2) - 1)

/-- Definitional expansion of `packedQC`. -/
theorem packedQC_def (d K w : ℕ) :
    packedQC d K w =
      cellPacking K ((2 ^ (2 * w)) ^ (K + K ^ 2)) ((2 ^ (2 * w)) ^ (1 + 2 * K ^ 3))
        (fun x y ↦ signedDigit w ((pellResidual d x y) ^ 2)) / ((2 ^ (2 * w)) ^ (K ^ 2) - 1) := rfl

/-- Packed integer encoding squared Pell residuals `(pellResidual d x y) ^ 2` on `{0, …, K - 1}²`
with first-coordinate repetition weight `x` in base `2 ^ (2 * w)`. -/
def packedQO (d K w : ℕ) : ℕ :=
  cellPacking K ((2 ^ (2 * w)) ^ (K + K ^ 2)) (2 ^ (2 * w))
    (fun x y ↦ signedDigit w ((pellResidual d x y) ^ 2)) / ((2 ^ (2 * w)) ^ (K ^ 2) - 1)

/-- Definitional expansion of `packedQO`. -/
theorem packedQO_def (d K w : ℕ) :
    packedQO d K w =
      cellPacking K ((2 ^ (2 * w)) ^ (K + K ^ 2)) (2 ^ (2 * w))
        (fun x y ↦ signedDigit w ((pellResidual d x y) ^ 2)) / ((2 ^ (2 * w)) ^ (K ^ 2) - 1) := rfl

/-- Transposed packed integer encoding squared Pell residuals `(pellResidual d x y) ^ 2` on
`{0, …, K - 1}²` with second-coordinate repetition weight `y` in base `2 ^ (2 * w)`. -/
def packedQTY (d K w : ℕ) : ℕ :=
  cellPacking K (2 ^ (2 * w)) ((2 ^ (2 * w)) ^ (K + K ^ 2))
    (fun x y ↦ signedDigit w ((pellResidual d x y) ^ 2)) / ((2 ^ (2 * w)) ^ (K ^ 2) - 1)

/-- Definitional expansion of `packedQTY`. -/
theorem packedQTY_def (d K w : ℕ) :
    packedQTY d K w =
      cellPacking K (2 ^ (2 * w)) ((2 ^ (2 * w)) ^ (K + K ^ 2))
        (fun x y ↦ signedDigit w ((pellResidual d x y) ^ 2)) / ((2 ^ (2 * w)) ^ (K ^ 2) - 1) := rfl

/-! ### Arithmetic bridge lemmas and digit hypotheses -/

/-- For nonsquare `d ≥ 2`, any box bound `K > pellX d 1` satisfies `3 ≤ K`. -/
theorem three_le_K_of_pellX {d K : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) : 3 ≤ K := by
  have h2 := two_le_pellX_one hd hns
  omega

/-- For nonsquare `d ≥ 2`, any box bound `K > pellX d 1` satisfies `d < K ^ 2`. -/
theorem d_lt_K_sq_of_pellX {d K : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) : d < K ^ 2 := by
  have hd1 := d_lt_pellX_one_sq hd hns
  nlinarith

/-- Whenever `4 * K ≤ w`, the fourth power `K ^ 4` is strictly less than `2 ^ w`. -/
theorem K_pow_four_lt_two_pow {K w : ℕ} (hw : 4 * K ≤ w) : K ^ 4 < 2 ^ w := by
  have h2 : K ^ 4 < (2 ^ K) ^ 4 := Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide)
  rw [← pow_mul, mul_comm K 4] at h2
  exact lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) hw)

/-- Under `2 ≤ d`, `3 ≤ K`, and `d ^ 2 * K ^ 4 ≤ 2 ^ w`, the bit width `w` satisfies `1 ≤ w`. -/
theorem one_le_w_of_sq_hyp {d K w : ℕ} (hd : 2 ≤ d) (hK : 3 ≤ K)
    (hw : d ^ 2 * K ^ 4 ≤ 2 ^ w) : 1 ≤ w := by
  have hP_ge : 324 ≤ 2 ^ w :=
    le_trans (by decide : 324 ≤ 2 ^ 2 * 3 ^ 4)
      (le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left hd 2) (Nat.pow_le_pow_left hK 4)) hw)
  by_contra h0
  rw [show w = 0 by omega] at hP_ge
  omega

private lemma two_le_two_pow_mul {m w : ℕ} (hm : 1 ≤ m) (hw : 1 ≤ w) : 2 ≤ 2 ^ (m * w) :=
  le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (Nat.mul_pos hm hw))

private lemma pellResidual_sq_le {d K : ℕ} (hd : 2 ≤ d) (hK : 3 ≤ K) {x y : ℕ}
    (hx : x < K) (hy : y < K) : (pellResidual d x y) ^ 2 ≤ (d : ℤ) ^ 2 * (K : ℤ) ^ 4 := by
  rw [pellResidual_def]
  have hx2 : (x : ℤ) ^ 2 ≤ ((K : ℤ) - 1) ^ 2 := by nlinarith
  have hy2 : (y : ℤ) ^ 2 ≤ ((K : ℤ) - 1) ^ 2 := by nlinarith
  have hKZ : (3 : ℤ) ≤ K := by exact_mod_cast hK
  have hdZ : (2 : ℤ) ≤ d := by exact_mod_cast hd
  have hlo : -((d : ℤ) * (K : ℤ) ^ 2) ≤ (x : ℤ) ^ 2 - 1 - (d : ℤ) * (y : ℤ) ^ 2 := by nlinarith
  have hhi : (x : ℤ) ^ 2 - 1 - (d : ℤ) * (y : ℤ) ^ 2 ≤ (d : ℤ) * (K : ℤ) ^ 2 := by nlinarith
  nlinarith [sq_nonneg ((x : ℤ) ^ 2 - 1 - (d : ℤ) * (y : ℤ) ^ 2),
    show ((d : ℤ) * (K : ℤ) ^ 2) ^ 2 = (d : ℤ) ^ 2 * (K : ℤ) ^ 4 by ring]

private lemma signedDigit_sq_hyp {d K w : ℕ} (hd : 2 ≤ d) (hK : 3 ≤ K)
    (hw : d ^ 2 * K ^ 4 ≤ 2 ^ w) :
    1 ≤ w ∧ (∀ x < K, ∀ y < K, signedDigit w ((pellResidual d x y) ^ 2) < 2 ^ (2 * w)) ∧
      (∃ x < K, ∃ y < K, signedDigit w ((pellResidual d x y) ^ 2) < 2 ^ (2 * w) - 1) ∧
      1 ≤ signedDigit w ((pellResidual d (K - 1) (K - 1)) ^ 2) := by
  have hw1 := one_le_w_of_sq_hyp hd hK hw
  have hP : (2 : ℤ) ≤ (2 ^ w : ℤ) := by
    exact_mod_cast le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hw1)
  have hle : ∀ x < K, ∀ y < K, (pellResidual d x y) ^ 2 ≤ (2 : ℤ) ^ w := fun x hx y hy ↦
    (pellResidual_sq_le hd hK hx hy).trans (by exact_mod_cast hw)
  refine ⟨hw1, fun x hx y hy ↦ ?_, ⟨0, by omega, 0, by omega, ?_⟩, ?_⟩
  · have h := signedDigit_nonneg_lt hw1 (sq_nonneg _) (hle x hx y hy)
    rwa [← pow_mul, mul_comm w 2] at h
  · have h00 : (pellResidual d 0 0) ^ 2 = 1 := by simp [pellResidual_def]
    rw [h00]
    zify [Nat.one_le_pow (2 * w) 2 (by decide)]
    rw [signedDigit_cast (by linarith : (1 : ℤ) ≤ 2 ^ w),
      show (2 : ℤ) ^ (2 * w) = ((2 : ℤ) ^ w) ^ 2 by rw [mul_comm 2 w, pow_mul]]
    nlinarith
  · have hlast := hle (K - 1) (by omega) (K - 1) (by omega)
    zify
    rw [signedDigit_cast hlast]
    nlinarith

private lemma signedDigit_signed_hyp {d K w : ℕ} (hK : 1 ≤ K) (hw : 1 ≤ w)
    (hres : ∀ x < K, ∀ y < K, |pellResidual d x y| < 2 ^ w) :
    (∀ x < K, ∀ y < K, signedDigit w (pellResidual d x y) < 2 ^ (3 * w)) ∧
      (∃ x < K, ∃ y < K, signedDigit w (pellResidual d x y) < 2 ^ (3 * w) - 1) ∧
      1 ≤ signedDigit w (pellResidual d (K - 1) (K - 1)) := by
  have hP : (2 : ℤ) ≤ (2 ^ w : ℤ) := by
    exact_mod_cast le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hw)
  refine ⟨fun x hx y hy ↦ ?_, ⟨0, by omega, 0, by omega, ?_⟩,
    (signedDigit_pos_and_lt hw (hres (K - 1) (by omega) (K - 1) (by omega))).1⟩
  · have h := (signedDigit_pos_and_lt hw (hres x hx y hy)).2
    rwa [← pow_mul, mul_comm w 3] at h
  · have habs := abs_lt.mp (hres 0 (by omega) 0 (by omega))
    zify [Nat.one_le_pow (3 * w) 2 (by decide)]
    rw [signedDigit_cast (le_of_lt habs.2),
      show (2 : ℤ) ^ (3 * w) = ((2 : ℤ) ^ w) ^ 3 by rw [mul_comm 3 w, pow_mul]]
    nlinarith [sq_nonneg (2 ^ w : ℤ)]

private lemma pow_le_cellPacking_div {K q C : ℕ} {D : ℕ → ℕ → ℕ} (hK : 2 ≤ K) (hq : 2 ≤ q)
    (hD : ∀ x < K, ∀ y < K, D x y < q) (hnot : ∃ x < K, ∃ y < K, D x y < q - 1)
    (hpos : 1 ≤ D (K - 1) (K - 1)) :
    q ^ ((C + 1) * (K - 1) * K ^ 2 - 1) ≤
      cellPacking K (q ^ (K + K ^ 2)) (q ^ (1 + C * K ^ 2)) D / (q ^ (K ^ 2) - 1) := by
  rw [cellPacking_div_eq_repeated_sum hq hD hnot]
  have hK1 : K - 1 ∈ Finset.range K := Finset.mem_range.mpr (by omega)
  have hlast : (K - 1) + C * (K - 1) - 1 ∈ Finset.range ((K - 1) + C * (K - 1)) :=
    Finset.mem_range.mpr (by omega)
  have hexp : (K - 1) * K + (K - 1) + ((K - 1) + C * (K - 1) - 1) * K ^ 2 =
      (C + 1) * (K - 1) * K ^ 2 - 1 := by
    have h1 : (K - 1) * K + (K - 1) = K ^ 2 - 1 := by
      zify [show 1 ≤ K by omega, show 1 ≤ K ^ 2 by nlinarith]; ring
    have h2 : (K - 1) + C * (K - 1) = (C + 1) * (K - 1) := by ring
    rw [h1, h2]
    have h3 : 1 ≤ (C + 1) * (K - 1) := Nat.mul_pos (Nat.succ_pos C) (by omega)
    have h4 : 1 ≤ K ^ 2 := by nlinarith
    have h5 : 1 ≤ (C + 1) * (K - 1) * K ^ 2 := Nat.mul_pos h3 h4
    zify [h3, h4, h5]; ring
  calc q ^ ((C + 1) * (K - 1) * K ^ 2 - 1)
      ≤ q ^ ((K - 1) * K + (K - 1) + ((K - 1) + C * (K - 1) - 1) * K ^ 2) *
          D (K - 1) (K - 1) := by
        rw [hexp]; exact Nat.le_mul_of_pos_right _ hpos
    _ ≤ ∑ i ∈ Finset.range ((K - 1) + C * (K - 1)),
          q ^ ((K - 1) * K + (K - 1) + i * K ^ 2) * D (K - 1) (K - 1) :=
        Finset.single_le_sum
          (f := fun i ↦ q ^ ((K - 1) * K + (K - 1) + i * K ^ 2) * D (K - 1) (K - 1))
          (fun _ _ ↦ Nat.zero_le _) hlast
    _ ≤ ∑ y ∈ Finset.range K, ∑ i ∈ Finset.range ((K - 1) + C * y),
          q ^ ((K - 1) * K + y + i * K ^ 2) * D (K - 1) y :=
        Finset.single_le_sum
          (f := fun y ↦ ∑ i ∈ Finset.range ((K - 1) + C * y),
            q ^ ((K - 1) * K + y + i * K ^ 2) * D (K - 1) y) (fun _ _ ↦ Nat.zero_le _) hK1
    _ ≤ ∑ x ∈ Finset.range K, ∑ y ∈ Finset.range K, ∑ i ∈ Finset.range (x + C * y),
          q ^ (x * K + y + i * K ^ 2) * D x y :=
        Finset.single_le_sum
          (f := fun x ↦ ∑ y ∈ Finset.range K, ∑ i ∈ Finset.range (x + C * y),
            q ^ (x * K + y + i * K ^ 2) * D x y) (fun _ _ ↦ Nat.zero_le _) hK1

/-! ### Binary digit-length upper bounds, corner lower bounds, and positivity -/

/-- Binary digit-length upper bound for `packedSC`: when `1 ≤ K`, `1 ≤ w`, and all residuals on
`{0, …, K - 1}²` have absolute value below `2 ^ w`, `packedSC d K w` has at most
`3 * w * (2 * K + 1) * K ^ 3` binary digits. -/
theorem bitLen_packedSC_le {d K w : ℕ} (hK : 1 ≤ K) (hw : 1 ≤ w)
    (hres : ∀ x < K, ∀ y < K, |pellResidual d x y| < 2 ^ w) :
    bitLen (packedSC d K w) ≤ 3 * w * (2 * K + 1) * K ^ 3 := by
  obtain ⟨hD, hnot, _⟩ := signedDigit_signed_hyp hK hw hres
  rw [bitLen_le_iff, packedSC_def,
    show 2 ^ (3 * w * (2 * K + 1) * K ^ 3) = (2 ^ (3 * w)) ^ ((2 * K + 1) * K ^ 3) by
      rw [← pow_mul]; congr 1; ring,
    show 1 + 2 * K ^ 3 = 1 + 2 * K * K ^ 2 by ring]
  exact cellPacking_div_lt (C := 2 * K) (two_le_two_pow_mul (by decide) hw) hD hnot

/-- Binary digit-length upper bound for `packedSO`: when `1 ≤ K`, `1 ≤ w`, and all residuals on
`{0, …, K - 1}²` have absolute value below `2 ^ w`, `packedSO d K w` has at most `3 * w * K ^ 3`
binary digits. -/
theorem bitLen_packedSO_le {d K w : ℕ} (hK : 1 ≤ K) (hw : 1 ≤ w)
    (hres : ∀ x < K, ∀ y < K, |pellResidual d x y| < 2 ^ w) :
    bitLen (packedSO d K w) ≤ 3 * w * K ^ 3 := by
  obtain ⟨hD, hnot, _⟩ := signedDigit_signed_hyp hK hw hres
  rw [bitLen_le_iff, packedSO_def,
    show 2 ^ (3 * w * K ^ 3) = (2 ^ (3 * w)) ^ ((0 + 1) * K ^ 3) by rw [← pow_mul]; congr 1; ring]
  simpa using cellPacking_div_lt (C := 0) (two_le_two_pow_mul (by decide) hw) hD hnot

/-- Binary digit-length upper bound for `packedQC`: when `2 ≤ d`, `3 ≤ K`, and
`d ^ 2 * K ^ 4 ≤ 2 ^ w`, `packedQC d K w` has at most `2 * w * (2 * K + 1) * K ^ 3`
binary digits. -/
theorem bitLen_packedQC_le {d K w : ℕ} (hd : 2 ≤ d) (hK : 3 ≤ K) (hw : d ^ 2 * K ^ 4 ≤ 2 ^ w) :
    bitLen (packedQC d K w) ≤ 2 * w * (2 * K + 1) * K ^ 3 := by
  obtain ⟨hw1, hD, hnot, _⟩ := signedDigit_sq_hyp hd hK hw
  rw [bitLen_le_iff, packedQC_def,
    show 2 ^ (2 * w * (2 * K + 1) * K ^ 3) = (2 ^ (2 * w)) ^ ((2 * K + 1) * K ^ 3) by
      rw [← pow_mul]; congr 1; ring,
    show 1 + 2 * K ^ 3 = 1 + 2 * K * K ^ 2 by ring]
  exact cellPacking_div_lt (C := 2 * K) (two_le_two_pow_mul (by decide) hw1) hD hnot

/-- Binary digit-length upper bound for `packedQO`: when `2 ≤ d`, `3 ≤ K`, and
`d ^ 2 * K ^ 4 ≤ 2 ^ w`, `packedQO d K w` has at most `2 * w * K ^ 3` binary digits. -/
theorem bitLen_packedQO_le {d K w : ℕ} (hd : 2 ≤ d) (hK : 3 ≤ K) (hw : d ^ 2 * K ^ 4 ≤ 2 ^ w) :
    bitLen (packedQO d K w) ≤ 2 * w * K ^ 3 := by
  obtain ⟨hw1, hD, hnot, _⟩ := signedDigit_sq_hyp hd hK hw
  rw [bitLen_le_iff, packedQO_def,
    show 2 ^ (2 * w * K ^ 3) = (2 ^ (2 * w)) ^ ((0 + 1) * K ^ 3) by rw [← pow_mul]; congr 1; ring]
  simpa using cellPacking_div_lt (C := 0) (two_le_two_pow_mul (by decide) hw1) hD hnot

/-- Binary digit-length upper bound for `packedQTY`: when `2 ≤ d`, `3 ≤ K`, and
`d ^ 2 * K ^ 4 ≤ 2 ^ w`, `packedQTY d K w` has at most `2 * w * K ^ 3` binary digits. -/
theorem bitLen_packedQTY_le {d K w : ℕ} (hd : 2 ≤ d) (hK : 3 ≤ K) (hw : d ^ 2 * K ^ 4 ≤ 2 ^ w) :
    bitLen (packedQTY d K w) ≤ 2 * w * K ^ 3 := by
  obtain ⟨hw1, hD, hnot, _⟩ := signedDigit_sq_hyp hd hK hw
  rw [bitLen_le_iff, packedQTY_def,
    show 2 ^ (2 * w * K ^ 3) = (2 ^ (2 * w)) ^ (K ^ 3) by rw [← pow_mul]]
  exact cellPacking_transpose_div_lt (two_le_two_pow_mul (by decide) hw1) hD hnot

/-- Corner lower bound for `packedSC` coming from the highest-position copy of cell
`(K - 1, K - 1)`. -/
theorem pow_le_packedSC {d K w : ℕ} (hK : 2 ≤ K) (hw : 1 ≤ w)
    (hres : ∀ x < K, ∀ y < K, |pellResidual d x y| < 2 ^ w) :
    (2 ^ (3 * w)) ^ ((2 * K + 1) * (K - 1) * K ^ 2 - 1) ≤ packedSC d K w := by
  obtain ⟨hD, hnot, hpos⟩ := signedDigit_signed_hyp (by omega) hw hres
  rw [packedSC_def, show 1 + 2 * K ^ 3 = 1 + 2 * K * K ^ 2 by ring]
  exact pow_le_cellPacking_div (C := 2 * K) hK (two_le_two_pow_mul (by decide) hw) hD hnot hpos

/-- Corner lower bound for `packedSO` coming from the highest-position copy of cell
`(K - 1, K - 1)`. -/
theorem pow_le_packedSO {d K w : ℕ} (hK : 2 ≤ K) (hw : 1 ≤ w)
    (hres : ∀ x < K, ∀ y < K, |pellResidual d x y| < 2 ^ w) :
    (2 ^ (3 * w)) ^ ((K - 1) * K ^ 2 - 1) ≤ packedSO d K w := by
  obtain ⟨hD, hnot, hpos⟩ := signedDigit_signed_hyp (by omega) hw hres
  rw [packedSO_def]
  simpa using pow_le_cellPacking_div (C := 0) hK (two_le_two_pow_mul (by decide) hw) hD hnot hpos

/-- Corner lower bound for `packedQC` coming from the highest-position copy of cell
`(K - 1, K - 1)`. -/
theorem pow_le_packedQC {d K w : ℕ} (hd : 2 ≤ d) (hK : 3 ≤ K) (hw : d ^ 2 * K ^ 4 ≤ 2 ^ w) :
    (2 ^ (2 * w)) ^ ((2 * K + 1) * (K - 1) * K ^ 2 - 1) ≤ packedQC d K w := by
  obtain ⟨hw1, hD, hnot, hpos⟩ := signedDigit_sq_hyp hd hK hw
  rw [packedQC_def, show 1 + 2 * K ^ 3 = 1 + 2 * K * K ^ 2 by ring]
  exact pow_le_cellPacking_div (C := 2 * K) (by omega)
    (two_le_two_pow_mul (by decide) hw1) hD hnot hpos

/-- Corner lower bound for `packedQO` coming from the highest-position copy of cell
`(K - 1, K - 1)`. -/
theorem pow_le_packedQO {d K w : ℕ} (hd : 2 ≤ d) (hK : 3 ≤ K) (hw : d ^ 2 * K ^ 4 ≤ 2 ^ w) :
    (2 ^ (2 * w)) ^ ((K - 1) * K ^ 2 - 1) ≤ packedQO d K w := by
  obtain ⟨hw1, hD, hnot, hpos⟩ := signedDigit_sq_hyp hd hK hw
  rw [packedQO_def]
  simpa using pow_le_cellPacking_div (C := 0) (by omega)
    (two_le_two_pow_mul (by decide) hw1) hD hnot hpos

/-- Corner lower bound for `packedQTY` coming from the highest-position copy of cell
`(K - 1, K - 1)`. -/
theorem pow_le_packedQTY {d K w : ℕ} (hd : 2 ≤ d) (hK : 3 ≤ K) (hw : d ^ 2 * K ^ 4 ≤ 2 ^ w) :
    (2 ^ (2 * w)) ^ ((K - 1) * K ^ 2 - 1) ≤ packedQTY d K w := by
  obtain ⟨hw1, hD, hnot, hpos⟩ := signedDigit_sq_hyp hd hK hw
  let D' : ℕ → ℕ → ℕ := fun y x ↦ signedDigit w ((pellResidual d x y) ^ 2)
  have hpack : cellPacking K (2 ^ (2 * w)) ((2 ^ (2 * w)) ^ (K + K ^ 2))
      (fun x y ↦ signedDigit w ((pellResidual d x y) ^ 2)) =
      cellPacking K ((2 ^ (2 * w)) ^ (K + K ^ 2)) ((2 ^ (2 * w)) ^ (1 + 0 * K ^ 2)) D' := by
    rw [cellPacking_def, cellPacking_def, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    simp [D', mul_comm]
  rw [packedQTY_def, hpack]
  have h := pow_le_cellPacking_div (C := 0) (D := D') (by omega)
    (two_le_two_pow_mul (by decide) hw1) (fun y hy x hx ↦ hD x hx y hy)
    (by obtain ⟨x, hx, y, hy, hxy⟩ := hnot; exact ⟨y, hy, x, hx, hxy⟩) hpos
  simpa using h

/-- Positivity bound `1 ≤ packedSC d K w` when `2 ≤ K`, `1 ≤ w`, and all residuals on
`{0, …, K - 1}²` have absolute value below `2 ^ w`. -/
theorem one_le_packedSC {d K w : ℕ} (hK : 2 ≤ K) (hw : 1 ≤ w)
    (hres : ∀ x < K, ∀ y < K, |pellResidual d x y| < 2 ^ w) :
    1 ≤ packedSC d K w :=
  le_trans (Nat.one_le_pow _ _ (by positivity)) (pow_le_packedSC hK hw hres)

/-- Positivity bound `1 ≤ packedSO d K w` when `2 ≤ K`, `1 ≤ w`, and all residuals on
`{0, …, K - 1}²` have absolute value below `2 ^ w`. -/
theorem one_le_packedSO {d K w : ℕ} (hK : 2 ≤ K) (hw : 1 ≤ w)
    (hres : ∀ x < K, ∀ y < K, |pellResidual d x y| < 2 ^ w) :
    1 ≤ packedSO d K w :=
  le_trans (Nat.one_le_pow _ _ (by positivity)) (pow_le_packedSO hK hw hres)

/-- Positivity bound `1 ≤ packedQC d K w` when `2 ≤ d`, `3 ≤ K`, and `d ^ 2 * K ^ 4 ≤ 2 ^ w`. -/
theorem one_le_packedQC {d K w : ℕ} (hd : 2 ≤ d) (hK : 3 ≤ K) (hw : d ^ 2 * K ^ 4 ≤ 2 ^ w) :
    1 ≤ packedQC d K w :=
  le_trans (Nat.one_le_pow _ _ (by positivity)) (pow_le_packedQC hd hK hw)

/-- Positivity bound `1 ≤ packedQO d K w` when `2 ≤ d`, `3 ≤ K`, and `d ^ 2 * K ^ 4 ≤ 2 ^ w`. -/
theorem one_le_packedQO {d K w : ℕ} (hd : 2 ≤ d) (hK : 3 ≤ K) (hw : d ^ 2 * K ^ 4 ≤ 2 ^ w) :
    1 ≤ packedQO d K w :=
  le_trans (Nat.one_le_pow _ _ (by positivity)) (pow_le_packedQO hd hK hw)

/-- Positivity bound `1 ≤ packedQTY d K w` when `2 ≤ d`, `3 ≤ K`, and `d ^ 2 * K ^ 4 ≤ 2 ^ w`. -/
theorem one_le_packedQTY {d K w : ℕ} (hd : 2 ≤ d) (hK : 3 ≤ K) (hw : d ^ 2 * K ^ 4 ≤ 2 ^ w) :
    1 ≤ packedQTY d K w :=
  le_trans (Nat.one_le_pow _ _ (by positivity)) (pow_le_packedQTY hd hK hw)

/-! ### Exact Hamming-weight and integer-division formulas -/

private lemma sum_box_combined (K C : ℕ) :
    ∑ p ∈ Finset.range K ×ˢ Finset.range K, (p.1 + C * p.2) = (C + 1) * boxWeightSum K := by
  rw [Finset.sum_product]; simp_rw [Finset.sum_add_distrib]; rw [sum_box_fst]
  have h2 : ∑ _ ∈ Finset.range K, ∑ y ∈ Finset.range K, C * y = C * boxWeightSum K := by
    trans ∑ _ ∈ Finset.range K, (C * ∑ y ∈ Finset.range K, y)
    · exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    · rw [← Finset.mul_sum, sum_box_snd]
  rw [h2]; ring

private lemma repeated_sum_to_prod {K q C : ℕ} (D : ℕ → ℕ → ℕ) :
    ∑ x ∈ Finset.range K, ∑ y ∈ Finset.range K, ∑ i ∈ Finset.range (x + C * y),
        q ^ (x * K + y + i * K ^ 2) * D x y =
      ∑ p ∈ Finset.range K ×ˢ Finset.range K, ∑ i ∈ Finset.range (p.1 + C * p.2),
        D p.1 p.2 * q ^ (p.1 * K + p.2 + i * K ^ 2) := by
  rw [Finset.sum_product]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma filter_pellResidual_eq_zero (d K : ℕ) :
    (Finset.range K ×ˢ Finset.range K).filter (fun p ↦ pellResidual d p.1 p.2 = 0) =
      (Finset.range K ×ˢ Finset.range K).filter
        (fun p ↦ (p.1 : ℤ) ^ 2 - 1 - (d : ℤ) * (p.2 : ℤ) ^ 2 = 0) := by
  ext p; simp [pellResidual_def]

private lemma filter_pellResidual_sq_eq_zero (d K : ℕ) :
    (Finset.range K ×ˢ Finset.range K).filter (fun p ↦ (pellResidual d p.1 p.2) ^ 2 = 0) =
      (Finset.range K ×ˢ Finset.range K).filter
        (fun p ↦ (p.1 : ℤ) ^ 2 - 1 - (d : ℤ) * (p.2 : ℤ) ^ 2 = 0) := by
  ext p; simp [pellResidual_def]

private lemma prod_pos_inj {K : ℕ} {f : ℕ × ℕ → ℕ} :
    ∀ p₁ ∈ Finset.range K ×ˢ Finset.range K, ∀ k₁ < f p₁,
    ∀ p₂ ∈ Finset.range K ×ˢ Finset.range K, ∀ k₂ < f p₂,
      p₁.1 * K + p₁.2 + k₁ * K ^ 2 = p₂.1 * K + p₂.2 + k₂ * K ^ 2 → p₁ = p₂ ∧ k₁ = k₂ := by
  intro p₁ hp₁ _ _ p₂ hp₂ _ _ heq
  simp only [Finset.mem_product, Finset.mem_range] at hp₁ hp₂
  obtain ⟨hx, hy, hk⟩ := repeated_pos_inj hp₁.1 hp₁.2 hp₂.1 hp₂.2 heq
  exact ⟨Prod.ext hx hy, hk⟩

/-- Exact binary Hamming-weight formula for `packedSC`, decomposing `(packedSC d K w).popcount`
into `w * ((2 * K + 1) * boxWeightSum K + (pellSumX d K + 2 * K * pellSumY d K))` plus the
combined `2`-adic valuation error over cells with negative Pell residual. -/
theorem popcount_packedSC_eq {d K w : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hw : 1 ≤ w)
    (hres : ∀ x < K, ∀ y < K, |pellResidual d x y| < 2 ^ w) :
    (packedSC d K w).popcount =
      w * ((2 * K + 1) * boxWeightSum K + (pellSumX d K + 2 * K * pellSumY d K)) +
        ∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p ↦ pellResidual d p.1 p.2 < 0),
          (p.1 + 2 * K * p.2) * (-pellResidual d p.1 p.2).toNat.factorization 2 := by
  have hK3 := three_le_K_of_pellX hd hns hK
  obtain ⟨hD, hnot, _⟩ := signedDigit_signed_hyp (by omega) hw hres
  rw [packedSC_def, show 1 + 2 * K ^ 3 = 1 + 2 * K * K ^ 2 by ring,
    cellPacking_div_eq_repeated_sum (C := 2 * K) (two_le_two_pow_mul (by decide) hw) hD hnot,
    repeated_sum_to_prod,
    popcount_packed_signed (Finset.range K ×ˢ Finset.range K) w hw
      (fun p ↦ pellResidual d p.1 p.2) (fun p ↦ p.1 + 2 * K * p.2)
      (fun p k ↦ p.1 * K + p.2 + k * K ^ 2)
      (fun p hp ↦ by
        simp only [Finset.mem_product, Finset.mem_range] at hp
        exact hres _ hp.1 _ hp.2)
      prod_pos_inj,
    sum_box_combined, filter_pellResidual_eq_zero,
    ← pellSumX_add_mul_pellSumY_eq_box_sum hd hns hK (2 * K)]

/-- Integer division of `(packedSC d K w).popcount` by `w` eliminates the combined `2`-adic
valuation error whenever that error is strictly less than `w`. -/
theorem popcount_packedSC_div {d K w : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hw : 1 ≤ w)
    (hres : ∀ x < K, ∀ y < K, |pellResidual d x y| < 2 ^ w)
    (heta : (∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p ↦ pellResidual d p.1 p.2 < 0),
      (p.1 + 2 * K * p.2) * (-pellResidual d p.1 p.2).toNat.factorization 2) < w) :
    (packedSC d K w).popcount / w =
      (2 * K + 1) * boxWeightSum K + (pellSumX d K + 2 * K * pellSumY d K) := by
  rw [popcount_packedSC_eq hd hns hK hw hres, Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt heta, add_zero]

/-- Specialization of `popcount_packedSC_div` to `64 ≤ K` and width `w = (2 * K) ^ 4`. -/
theorem popcount_packedSC_div_thm {d K : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hK64 : 64 ≤ K) :
    (packedSC d K ((2 * K) ^ 4)).popcount / (2 * K) ^ 4 =
      (2 * K + 1) * boxWeightSum K + (pellSumX d K + 2 * K * pellSumY d K) := by
  have hdK := d_lt_K_sq_of_pellX hd hns hK
  have hK4 := K_pow_four_lt_two_pow (K := K) (w := (2 * K) ^ 4) (by nlinarith [sq_nonneg K])
  exact popcount_packedSC_div hd hns hK (Nat.one_le_pow 4 _ (by omega))
    (fun x hx y hy ↦ (abs_pellResidual_lt hd hdK hx hy).trans (by exact_mod_cast hK4))
    (eta_combined_lt_two_mul_pow_four hK64 hd hdK)

/-- Small-box specialization of `popcount_packedSC_div` to width `w = K ^ 6` for every
`K > pellX d 1`. -/
theorem popcount_packedSC_div_pow_six {d K : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) :
    (packedSC d K (K ^ 6)).popcount / K ^ 6 =
      (2 * K + 1) * boxWeightSum K + (pellSumX d K + 2 * K * pellSumY d K) := by
  have hK3 := three_le_K_of_pellX hd hns hK
  have hdK := d_lt_K_sq_of_pellX hd hns hK
  have h4K : 4 * K ≤ K ^ 6 := by
    have h45 : 4 ≤ K ^ 5 := le_trans (by decide : 4 ≤ 3 ^ 5) (Nat.pow_le_pow_left hK3 5)
    calc 4 * K ≤ K ^ 5 * K := Nat.mul_le_mul_right K h45
      _ = K ^ 6 := by ring
  have hK4 := K_pow_four_lt_two_pow h4K
  exact popcount_packedSC_div hd hns hK (Nat.one_le_pow 6 K (by omega))
    (fun x hx y hy ↦ (abs_pellResidual_lt hd hdK hx hy).trans (by exact_mod_cast hK4))
    (eta_combined_lt_pow_six hK3 hd hdK)

/-- Exact binary Hamming-weight formula for `packedSO`, decomposing `(packedSO d K w).popcount`
into `w * (boxWeightSum K + pellSumX d K)` plus the `x`-weighted `2`-adic valuation error over
cells with negative Pell residual. -/
theorem popcount_packedSO_eq {d K w : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hw : 1 ≤ w)
    (hres : ∀ x < K, ∀ y < K, |pellResidual d x y| < 2 ^ w) :
    (packedSO d K w).popcount =
      w * (boxWeightSum K + pellSumX d K) +
        ∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p ↦ pellResidual d p.1 p.2 < 0),
          p.1 * (-pellResidual d p.1 p.2).toNat.factorization 2 := by
  have hK3 := three_le_K_of_pellX hd hns hK
  obtain ⟨hD, hnot, _⟩ := signedDigit_signed_hyp (by omega) hw hres
  have hdiv : packedSO d K w =
      ∑ p ∈ Finset.range K ×ˢ Finset.range K, ∑ i ∈ Finset.range p.1,
        signedDigit w (pellResidual d p.1 p.2) * (2 ^ (3 * w)) ^ (p.1 * K + p.2 + i * K ^ 2) := by
    have h0 := cellPacking_div_eq_repeated_sum (C := 0) (two_le_two_pow_mul (by decide) hw) hD hnot
    rw [repeated_sum_to_prod] at h0; simpa [packedSO_def] using h0
  rw [hdiv, popcount_packed_signed (Finset.range K ×ˢ Finset.range K) w hw
      (fun p ↦ pellResidual d p.1 p.2) (fun p ↦ p.1) (fun p k ↦ p.1 * K + p.2 + k * K ^ 2)
      (fun p hp ↦ by
        simp only [Finset.mem_product, Finset.mem_range] at hp
        exact hres _ hp.1 _ hp.2)
      prod_pos_inj,
    show ∑ p ∈ Finset.range K ×ˢ Finset.range K, p.1 = boxWeightSum K by
      simpa using sum_box_combined K 0,
    filter_pellResidual_eq_zero, ← pellSumX_eq_box_sum hd hns hK]

/-- Integer division of `(packedSO d K w).popcount` by `w` eliminates the `x`-weighted `2`-adic
valuation error whenever that error is strictly less than `w`. -/
theorem popcount_packedSO_div {d K w : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hw : 1 ≤ w)
    (hres : ∀ x < K, ∀ y < K, |pellResidual d x y| < 2 ^ w)
    (heta : (∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p ↦ pellResidual d p.1 p.2 < 0),
      p.1 * (-pellResidual d p.1 p.2).toNat.factorization 2) < w) :
    (packedSO d K w).popcount / w = boxWeightSum K + pellSumX d K := by
  rw [popcount_packedSO_eq hd hns hK hw hres, Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt heta, add_zero]

/-- Specialization of `popcount_packedSO_div` to `64 ≤ K` and width `w = (2 * K) ^ 3`. -/
theorem popcount_packedSO_div_thm {d K : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hK64 : 64 ≤ K) :
    (packedSO d K ((2 * K) ^ 3)).popcount / (2 * K) ^ 3 = boxWeightSum K + pellSumX d K := by
  have hdK := d_lt_K_sq_of_pellX hd hns hK
  have hK4 := K_pow_four_lt_two_pow (K := K) (w := (2 * K) ^ 3) (by nlinarith)
  exact popcount_packedSO_div hd hns hK (Nat.one_le_pow 3 _ (by omega))
    (fun x hx y hy ↦ (abs_pellResidual_lt hd hdK hx hy).trans (by exact_mod_cast hK4))
    (eta_fst_lt_two_mul_pow_three hK64 hd hdK)

/-- Exact error-free binary Hamming weight of `packedQC` when `d ^ 2 * K ^ 4 ≤ 2 ^ w`. -/
theorem popcount_packedQC {d K w : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hw : d ^ 2 * K ^ 4 ≤ 2 ^ w) :
    (packedQC d K w).popcount =
      w * ((2 * K + 1) * boxWeightSum K + (pellSumX d K + 2 * K * pellSumY d K)) := by
  have hK3 := three_le_K_of_pellX hd hns hK
  obtain ⟨hw1, hD, hnot, _⟩ := signedDigit_sq_hyp hd hK3 hw
  rw [packedQC_def, show 1 + 2 * K ^ 3 = 1 + 2 * K * K ^ 2 by ring,
    cellPacking_div_eq_repeated_sum (C := 2 * K) (two_le_two_pow_mul (by decide) hw1) hD hnot,
    repeated_sum_to_prod,
    popcount_packed_nonneg (Finset.range K ×ˢ Finset.range K) w hw1
      (fun p ↦ (pellResidual d p.1 p.2) ^ 2) (fun p ↦ p.1 + 2 * K * p.2)
      (fun p k ↦ p.1 * K + p.2 + k * K ^ 2) (fun _ _ ↦ sq_nonneg _)
      (fun p hp ↦ by
        simp only [Finset.mem_product, Finset.mem_range] at hp
        exact (pellResidual_sq_le hd hK3 hp.1 hp.2).trans (by exact_mod_cast hw))
      prod_pos_inj,
    sum_box_combined, filter_pellResidual_sq_eq_zero,
    ← pellSumX_add_mul_pellSumY_eq_box_sum hd hns hK (2 * K)]

/-- Exact quotient of `(packedQC d K w).popcount` on division by `w` when
`d ^ 2 * K ^ 4 ≤ 2 ^ w`. -/
theorem popcount_packedQC_div {d K w : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hw : d ^ 2 * K ^ 4 ≤ 2 ^ w) :
    (packedQC d K w).popcount / w =
      (2 * K + 1) * boxWeightSum K + (pellSumX d K + 2 * K * pellSumY d K) := by
  have hw1 := one_le_w_of_sq_hyp hd (three_le_K_of_pellX hd hns hK) hw
  rw [popcount_packedQC hd hns hK hw, Nat.mul_div_cancel_left _ (by omega)]

/-- Exact error-free binary Hamming weight of `packedQO` when `d ^ 2 * K ^ 4 ≤ 2 ^ w`. -/
theorem popcount_packedQO {d K w : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hw : d ^ 2 * K ^ 4 ≤ 2 ^ w) :
    (packedQO d K w).popcount = w * (boxWeightSum K + pellSumX d K) := by
  have hK3 := three_le_K_of_pellX hd hns hK
  obtain ⟨hw1, hD, hnot, _⟩ := signedDigit_sq_hyp hd hK3 hw
  have hdiv : packedQO d K w =
      ∑ p ∈ Finset.range K ×ˢ Finset.range K, ∑ i ∈ Finset.range p.1,
        signedDigit w ((pellResidual d p.1 p.2) ^ 2) *
          (2 ^ (2 * w)) ^ (p.1 * K + p.2 + i * K ^ 2) := by
    have h0 := cellPacking_div_eq_repeated_sum (C := 0) (two_le_two_pow_mul (by decide) hw1) hD hnot
    rw [repeated_sum_to_prod] at h0; simpa [packedQO_def] using h0
  rw [hdiv, popcount_packed_nonneg (Finset.range K ×ˢ Finset.range K) w hw1
      (fun p ↦ (pellResidual d p.1 p.2) ^ 2) (fun p ↦ p.1)
      (fun p k ↦ p.1 * K + p.2 + k * K ^ 2) (fun _ _ ↦ sq_nonneg _)
      (fun p hp ↦ by
        simp only [Finset.mem_product, Finset.mem_range] at hp
        exact (pellResidual_sq_le hd hK3 hp.1 hp.2).trans (by exact_mod_cast hw))
      prod_pos_inj,
    show ∑ p ∈ Finset.range K ×ˢ Finset.range K, p.1 = boxWeightSum K by
      simpa using sum_box_combined K 0,
    filter_pellResidual_sq_eq_zero, ← pellSumX_eq_box_sum hd hns hK]

/-- Exact quotient of `(packedQO d K w).popcount` on division by `w` when
`d ^ 2 * K ^ 4 ≤ 2 ^ w`. -/
theorem popcount_packedQO_div {d K w : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hw : d ^ 2 * K ^ 4 ≤ 2 ^ w) :
    (packedQO d K w).popcount / w = boxWeightSum K + pellSumX d K := by
  have hw1 := one_le_w_of_sq_hyp hd (three_le_K_of_pellX hd hns hK) hw
  rw [popcount_packedQO hd hns hK hw, Nat.mul_div_cancel_left _ (by omega)]

/-- Exact error-free binary Hamming weight of `packedQTY` when `d ^ 2 * K ^ 4 ≤ 2 ^ w`. -/
theorem popcount_packedQTY {d K w : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hw : d ^ 2 * K ^ 4 ≤ 2 ^ w) :
    (packedQTY d K w).popcount = w * (boxWeightSum K + pellSumY d K) := by
  have hK3 := three_le_K_of_pellX hd hns hK
  obtain ⟨hw1, hD, hnot, _⟩ := signedDigit_sq_hyp hd hK3 hw
  have hdiv : packedQTY d K w =
      ∑ p ∈ Finset.range K ×ˢ Finset.range K, ∑ i ∈ Finset.range p.2,
        signedDigit w ((pellResidual d p.1 p.2) ^ 2) *
          (2 ^ (2 * w)) ^ (p.2 * K + p.1 + i * K ^ 2) := by
    rw [packedQTY_def,
      cellPacking_transpose_div_eq_repeated_sum (two_le_two_pow_mul (by decide) hw1) hD hnot,
      Finset.sum_product]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hdiv, popcount_packed_nonneg (Finset.range K ×ˢ Finset.range K) w hw1
      (fun p ↦ (pellResidual d p.1 p.2) ^ 2) (fun p ↦ p.2)
      (fun p k ↦ p.2 * K + p.1 + k * K ^ 2) (fun _ _ ↦ sq_nonneg _)
      (fun p hp ↦ by
        simp only [Finset.mem_product, Finset.mem_range] at hp
        exact (pellResidual_sq_le hd hK3 hp.1 hp.2).trans (by exact_mod_cast hw))
      (fun p₁ hp₁ _ _ p₂ hp₂ _ _ heq ↦ by
        simp only [Finset.mem_product, Finset.mem_range] at hp₁ hp₂
        obtain ⟨hy, hx, hk⟩ := repeated_pos_inj hp₁.2 hp₁.1 hp₂.2 hp₂.1 heq
        exact ⟨Prod.ext hx hy, hk⟩),
    Finset.sum_product, sum_box_snd, filter_pellResidual_sq_eq_zero,
    ← pellSumY_eq_box_sum hd hns hK]

/-- Exact quotient of `(packedQTY d K w).popcount` on division by `w` when
`d ^ 2 * K ^ 4 ≤ 2 ^ w`. -/
theorem popcount_packedQTY_div {d K w : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hw : d ^ 2 * K ^ 4 ≤ 2 ^ w) :
    (packedQTY d K w).popcount / w = boxWeightSum K + pellSumY d K := by
  have hw1 := one_le_w_of_sq_hyp hd (three_le_K_of_pellX hd hns hK) hw
  rw [popcount_packedQTY hd hns hK hw, Nat.mul_div_cancel_left _ (by omega)]

/-! ### Smaller-`e` Hamming-weight parameter admissibility -/

private lemma boxWeightSum_add_two_mul_lt {K : ℕ} (hK : 3 ≤ K) :
    boxWeightSum K + 2 * K < (K - 1) * K ^ 2 - 1 := by
  rw [boxWeightSum_def]
  have hdvd : 2 ∣ K ^ 2 * (K - 1) := by
    simpa [sq, mul_assoc] using dvd_mul_of_dvd_right (Nat.even_mul_pred_self K).two_dvd K
  have h2 := Nat.mul_div_cancel' hdvd
  have h1 : 4 * K + 3 ≤ K ^ 2 * (K - 1) := by
    zify [show 1 ≤ K by omega]; nlinarith [show (3 : ℤ) ≤ K by exact_mod_cast hK]
  have hmul : (K - 1) * K ^ 2 = K ^ 2 * (K - 1) := mul_comm _ _
  omega

private lemma combined_smallE_lt_pos {K : ℕ} (hK : 3 ≤ K) :
    (2 * K + 1) * (boxWeightSum K + 2 * K) < (2 * K + 1) * (K - 1) * K ^ 2 - 1 := by
  have h := boxWeightSum_add_two_mul_lt hK
  have hmul := Nat.mul_le_mul_left (2 * K + 1)
    (by omega : boxWeightSum K + 2 * K + 1 ≤ (K - 1) * K ^ 2 - 1)
  have hsub : (2 * K + 1) * ((K - 1) * K ^ 2 - 1) =
      (2 * K + 1) * (K - 1) * K ^ 2 - (2 * K + 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one, mul_assoc]
  rw [hsub, mul_add, mul_one] at hmul
  omega

private lemma smallE_admissible_of_pow_le {M m w p e : ℕ} (hm : 2 ≤ m)
    (hM : (2 ^ (m * w)) ^ p ≤ M) (he_pc : M.popcount < e) (he_lt : e < w * p) :
    1 ≤ M ∧ M.popcount < e ∧ e ≤ 2 * M ∧ 2 ^ (4 * e + 1) ≤ 4 * M ^ 2 := by
  have hpow : 2 ^ (2 * (w * p)) ≤ M := by
    calc 2 ^ (2 * (w * p)) = (2 ^ (2 * w)) ^ p := by rw [← pow_mul, mul_assoc]
      _ ≤ (2 ^ (m * w)) ^ p :=
          Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right w hm)) p
      _ ≤ M := hM
  have hlt := Nat.lt_two_pow_self (n := 2 * (w * p))
  have hsq : 2 ^ (4 * (w * p)) ≤ M ^ 2 := by
    calc 2 ^ (4 * (w * p)) = (2 ^ (2 * (w * p))) ^ 2 := by rw [← pow_mul]; congr 1; ring
      _ ≤ M ^ 2 := Nat.pow_le_pow_left hpow 2
  refine ⟨le_trans (Nat.one_le_pow _ _ (by positivity)) hM, he_pc, by omega,
    le_trans (Nat.pow_le_pow_right (by decide) (by omega : 4 * e + 1 ≤ 4 * (w * p)))
      (le_trans hsq (by omega))⟩

/-- Admissibility and domination bounds for `e = w * (2 * K + 1) * (boxWeightSum K + 2 * K)` on
`M = packedSC d K w`: `1 ≤ M`, `M.popcount < e`, `e ≤ 2 * M`, and `2 ^ (4 * e + 1) ≤ 4 * M ^ 2`. -/
theorem packedSC_smallE_admissible {d K w : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hw : 1 ≤ w)
    (hres : ∀ x < K, ∀ y < K, |pellResidual d x y| < 2 ^ w)
    (heta : (∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p ↦ pellResidual d p.1 p.2 < 0),
      (p.1 + 2 * K * p.2) * (-pellResidual d p.1 p.2).toNat.factorization 2) < w) :
    let M := packedSC d K w; let e := w * (2 * K + 1) * (boxWeightSum K + 2 * K)
    1 ≤ M ∧ M.popcount < e ∧ e ≤ 2 * M ∧ 2 ^ (4 * e + 1) ≤ 4 * M ^ 2 := by
  have hK3 := three_le_K_of_pellX hd hns hK
  have hA := pellSumX_lt_two_mul hd hns hK; have hB := pellSumY_lt_two_mul hd hns hK
  have hpc : (packedSC d K w).popcount < w * (2 * K + 1) * (boxWeightSum K + 2 * K) := by
    rw [popcount_packedSC_eq hd hns hK hw hres]
    have hmul := Nat.mul_le_mul_left w
      (by nlinarith : pellSumX d K + 2 * K * pellSumY d K + 1 ≤ (2 * K + 1) * (2 * K))
    have hsum : w * ((2 * K + 1) * boxWeightSum K + (pellSumX d K + 2 * K * pellSumY d K)) + w ≤
        w * (2 * K + 1) * (boxWeightSum K + 2 * K) := by linarith
    omega
  exact smallE_admissible_of_pow_le (m := 3) (by decide) (pow_le_packedSC (by omega) hw hres) hpc
    (by rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left (combined_smallE_lt_pos hK3) (by omega))

/-- Admissibility and domination bounds for `e = w * (boxWeightSum K + 2 * K)` on
`M = packedSO d K w`: `1 ≤ M`, `M.popcount < e`, `e ≤ 2 * M`, and `2 ^ (4 * e + 1) ≤ 4 * M ^ 2`. -/
theorem packedSO_smallE_admissible {d K w : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hw : 1 ≤ w)
    (hres : ∀ x < K, ∀ y < K, |pellResidual d x y| < 2 ^ w)
    (heta : (∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p ↦ pellResidual d p.1 p.2 < 0),
      p.1 * (-pellResidual d p.1 p.2).toNat.factorization 2) < w) :
    let M := packedSO d K w; let e := w * (boxWeightSum K + 2 * K)
    1 ≤ M ∧ M.popcount < e ∧ e ≤ 2 * M ∧ 2 ^ (4 * e + 1) ≤ 4 * M ^ 2 := by
  have hK3 := three_le_K_of_pellX hd hns hK; have hA := pellSumX_lt_two_mul hd hns hK
  have hpc : (packedSO d K w).popcount < w * (boxWeightSum K + 2 * K) := by
    rw [popcount_packedSO_eq hd hns hK hw hres]
    have h1 : w * (boxWeightSum K + pellSumX d K) + w ≤ w * (boxWeightSum K + 2 * K) := by
      rw [← mul_add_one]; exact Nat.mul_le_mul_left w (by omega)
    omega
  exact smallE_admissible_of_pow_le (m := 3) (by decide) (pow_le_packedSO (by omega) hw hres) hpc
    (Nat.mul_lt_mul_of_pos_left (boxWeightSum_add_two_mul_lt hK3) (by omega))

/-- Admissibility and domination bounds for `e = w * (2 * K + 1) * (boxWeightSum K + 2 * K)` on
`M = packedQC d K w`: `1 ≤ M`, `M.popcount < e`, `e ≤ 2 * M`, and `2 ^ (4 * e + 1) ≤ 4 * M ^ 2`. -/
theorem packedQC_smallE_admissible {d K w : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hw : d ^ 2 * K ^ 4 ≤ 2 ^ w) :
    let M := packedQC d K w; let e := w * (2 * K + 1) * (boxWeightSum K + 2 * K)
    1 ≤ M ∧ M.popcount < e ∧ e ≤ 2 * M ∧ 2 ^ (4 * e + 1) ≤ 4 * M ^ 2 := by
  have hK3 := three_le_K_of_pellX hd hns hK; have hw1 := one_le_w_of_sq_hyp hd hK3 hw
  have hA := pellSumX_lt_two_mul hd hns hK; have hB := pellSumY_lt_two_mul hd hns hK
  have hpc : (packedQC d K w).popcount < w * (2 * K + 1) * (boxWeightSum K + 2 * K) := by
    rw [popcount_packedQC hd hns hK hw, mul_assoc w (2 * K + 1)]
    exact Nat.mul_lt_mul_of_pos_left (by nlinarith) (by omega)
  exact smallE_admissible_of_pow_le (m := 2) le_rfl (pow_le_packedQC hd hK3 hw) hpc
    (by rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left (combined_smallE_lt_pos hK3) (by omega))

/-- Admissibility and domination bounds for `e = w * (boxWeightSum K + 2 * K)` on
`M = packedQO d K w`: `1 ≤ M`, `M.popcount < e`, `e ≤ 2 * M`, and `2 ^ (4 * e + 1) ≤ 4 * M ^ 2`. -/
theorem packedQO_smallE_admissible {d K w : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hw : d ^ 2 * K ^ 4 ≤ 2 ^ w) :
    let M := packedQO d K w; let e := w * (boxWeightSum K + 2 * K)
    1 ≤ M ∧ M.popcount < e ∧ e ≤ 2 * M ∧ 2 ^ (4 * e + 1) ≤ 4 * M ^ 2 := by
  have hK3 := three_le_K_of_pellX hd hns hK; have hw1 := one_le_w_of_sq_hyp hd hK3 hw
  have hA := pellSumX_lt_two_mul hd hns hK
  have hpc : (packedQO d K w).popcount < w * (boxWeightSum K + 2 * K) := by
    rw [popcount_packedQO hd hns hK hw]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  exact smallE_admissible_of_pow_le (m := 2) le_rfl (pow_le_packedQO hd hK3 hw) hpc
    (Nat.mul_lt_mul_of_pos_left (boxWeightSum_add_two_mul_lt hK3) (by omega))

/-- Admissibility and domination bounds for `e = w * (boxWeightSum K + 2 * K)` on
`M = packedQTY d K w`: `1 ≤ M`, `M.popcount < e`, `e ≤ 2 * M`, and `2 ^ (4 * e + 1) ≤ 4 * M ^ 2`. -/
theorem packedQTY_smallE_admissible {d K w : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hw : d ^ 2 * K ^ 4 ≤ 2 ^ w) :
    let M := packedQTY d K w; let e := w * (boxWeightSum K + 2 * K)
    1 ≤ M ∧ M.popcount < e ∧ e ≤ 2 * M ∧ 2 ^ (4 * e + 1) ≤ 4 * M ^ 2 := by
  have hK3 := three_le_K_of_pellX hd hns hK; have hw1 := one_le_w_of_sq_hyp hd hK3 hw
  have hB := pellSumY_lt_two_mul hd hns hK
  have hpc : (packedQTY d K w).popcount < w * (boxWeightSum K + 2 * K) := by
    rw [popcount_packedQTY hd hns hK hw]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  exact smallE_admissible_of_pow_le (m := 2) le_rfl (pow_le_packedQTY hd hK3 hw) hpc
    (Nat.mul_lt_mul_of_pos_left (boxWeightSum_add_two_mul_lt hK3) (by omega))

end Papers.arxiv_2609_28649.SLP
