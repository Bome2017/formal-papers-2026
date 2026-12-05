module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Berti, Francesco Ghisoni,
   "Efficient Complex-Valued State Preparation on Bucket Brigade QRAM", arXiv:2604.25644v1,
   https://arxiv.org/abs/2604.25644v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25644.ComplexPrep

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerical Example, Scaling Table, and Non-Degenerate Witnesses

This module formalizes Section 7 (the `2 × 4` complex numerical example), Table `tab:scaling`
resource counts (`t = 32`, `k ∈ {10, 20, 30}`), and concrete non-degenerate intended-domain
witnesses instantiating every headline theorem of *Efficient Complex-Valued State Preparation on
Bucket Brigade QRAM* (`arXiv:2604.25644v1`) by Alessandro Berti and Francesco Ghisoni.

## Main definitions

* `Papers.arxiv_2604_25644.exampleMatrix`: the Section 7 complex `2 × 4` matrix
  `[[2+i, -1+2i, 3, -i], [1-i, 2i, -2+i, 1+i]]`.
* `Papers.arxiv_2604_25644.realSignedExampleMatrix`: non-degenerate `2 × 2` real matrix
  `[[1, -2], [-3, 4]]` with both positive and negative entries.
* `Papers.arxiv_2604_25644.gridExactComplexMatrix`,
  `Papers.arxiv_2604_25644.gridExactRealMatrix`: non-degenerate `2 × 2` matrices whose
  precomputed angles (`θ_1 = 0, θ_2 = 2, θ_3 = 0`) and phases (`0, π/2` or signs `false, true`)
  lie strictly on the `t = 2` fixed-point grid.
* `Papers.arxiv_2604_25644.gridExactAngleEnc`,
  `Papers.arxiv_2604_25644.gridExactPhaseEnc`: exact `t = 2` fixed-point encoders for the
  grid-exact circuit witnesses.

## Main results

* `Papers.arxiv_2604_25644.exampleMatrix_segmentTree_levels`: exact segment-tree weights
  `[5, 5, 9, 1, 2, 4, 5, 2]`, `[10, 10, 6, 7]`, `[20, 13]`, `33`, and `‖A‖_F = √33`.
* `Papers.arxiv_2604_25644.exampleMatrix_exact_angles_and_phases`: exact equal-split angles
  `θ_2 = θ_4 = π / 2` and quadrant phases `φ̄_2 = 0`, `φ̄_3 = 3π/2`, `φ̄_5 = π/2`.
* `Papers.arxiv_2604_25644.scaling_table_values`: exact QPU qubit, query, and BBQRAM bit counts
  for Table `tab:scaling` (`t = 32`, `k ∈ {10, 20, 30}`).
* `Papers.arxiv_2604_25644.exampleMatrix_complex_prep`,
  `Papers.arxiv_2604_25644.realSignedExampleMatrix_prep`,
  `Papers.arxiv_2604_25644.gridExactComplexMatrix_circuit_prep`,
  `Papers.arxiv_2604_25644.gridExactRealMatrix_circuit_prep`: concrete non-degenerate
  instantiations of all exact unitary, fixed-point, and grid-exact circuit preparation theorems.
-/

public section

namespace Papers.arxiv_2604_25644

open Cslib Cslib.Quantum Matrix

private theorem rowMajorEntry_eq_of_val {m n : ℕ} (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ)
    (i : Fin (2 ^ m)) (j : Fin (2 ^ n)) (z : Fin (2 ^ (m + n)))
    (hz : z.val = i.val * 2 ^ n + j.val) :
    rowMajorEntry A z = A i j := by
  have heq : z = rowMajorIndex i j := Fin.ext (by rw [hz, val_rowMajorIndex])
  rw [heq, rowMajorEntry_rowMajorIndex]

private theorem norm_sq_of_re_im (a : ℂ) :
    ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-! ### Section 7 Numerical Example -/

/-- The `2 × 4` complex matrix of Section 7 (`m = 1`, `n = 2`, `K = 8`, `k = 3`, `‖A‖_F = √33`):
`[[2 + i, -1 + 2i, 3, -i], [1 - i, 2i, -2 + i, 1 + i]]`. -/
def exampleMatrix : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 2)) ℂ
  | ⟨0, _⟩, ⟨0, _⟩ => 2 + Complex.I
  | ⟨0, _⟩, ⟨1, _⟩ => -1 + 2 * Complex.I
  | ⟨0, _⟩, ⟨2, _⟩ => 3
  | ⟨0, _⟩, ⟨3, _⟩ => -Complex.I
  | ⟨1, _⟩, ⟨0, _⟩ => 1 - Complex.I
  | ⟨1, _⟩, ⟨1, _⟩ => 2 * Complex.I
  | ⟨1, _⟩, ⟨2, _⟩ => -2 + Complex.I
  | ⟨1, _⟩, ⟨3, _⟩ => 1 + Complex.I

/-- `exampleMatrix` is nonzero (`(0, 2)`-entry equals `3`). -/
theorem exampleMatrix_ne_zero : exampleMatrix ≠ 0 := by
  intro h
  have h2 : exampleMatrix ⟨0, by decide⟩ ⟨2, by decide⟩ = 0 := by rw [h]; rfl
  change (3 : ℂ) = 0 at h2
  norm_num at h2

private theorem exampleMatrix_entry_norm_sq :
    ‖rowMajorEntry exampleMatrix ⟨0, by decide⟩‖ ^ 2 = 5 ∧
    ‖rowMajorEntry exampleMatrix ⟨1, by decide⟩‖ ^ 2 = 5 ∧
    ‖rowMajorEntry exampleMatrix ⟨2, by decide⟩‖ ^ 2 = 9 ∧
    ‖rowMajorEntry exampleMatrix ⟨3, by decide⟩‖ ^ 2 = 1 ∧
    ‖rowMajorEntry exampleMatrix ⟨4, by decide⟩‖ ^ 2 = 2 ∧
    ‖rowMajorEntry exampleMatrix ⟨5, by decide⟩‖ ^ 2 = 4 ∧
    ‖rowMajorEntry exampleMatrix ⟨6, by decide⟩‖ ^ 2 = 5 ∧
    ‖rowMajorEntry exampleMatrix ⟨7, by decide⟩‖ ^ 2 = 2 := by
  have h0 : rowMajorEntry exampleMatrix ⟨0, by decide⟩ = 2 + Complex.I :=
    rowMajorEntry_eq_of_val exampleMatrix ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide)
  have h1 : rowMajorEntry exampleMatrix ⟨1, by decide⟩ = -1 + 2 * Complex.I :=
    rowMajorEntry_eq_of_val exampleMatrix ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide)
  have h2 : rowMajorEntry exampleMatrix ⟨2, by decide⟩ = 3 :=
    rowMajorEntry_eq_of_val exampleMatrix ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩ (by decide)
  have h3 : rowMajorEntry exampleMatrix ⟨3, by decide⟩ = -Complex.I :=
    rowMajorEntry_eq_of_val exampleMatrix ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨3, by decide⟩ (by decide)
  have h4 : rowMajorEntry exampleMatrix ⟨4, by decide⟩ = 1 - Complex.I :=
    rowMajorEntry_eq_of_val exampleMatrix ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨4, by decide⟩ (by decide)
  have h5 : rowMajorEntry exampleMatrix ⟨5, by decide⟩ = 2 * Complex.I :=
    rowMajorEntry_eq_of_val exampleMatrix ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨5, by decide⟩ (by decide)
  have h6 : rowMajorEntry exampleMatrix ⟨6, by decide⟩ = -2 + Complex.I :=
    rowMajorEntry_eq_of_val exampleMatrix ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨6, by decide⟩ (by decide)
  have h7 : rowMajorEntry exampleMatrix ⟨7, by decide⟩ = 1 + Complex.I :=
    rowMajorEntry_eq_of_val exampleMatrix ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨7, by decide⟩ (by decide)
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [norm_sq_of_re_im]; simp only [Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re,
      Complex.one_im]; norm_num)

/-- Exact segment-tree weights of Section 7 for `exampleMatrix`:
leaves `[5, 5, 9, 1, 2, 4, 5, 2]`, level 2 `[10, 10, 6, 7]`, level 1 `[20, 13]`, root `33`,
and `‖A‖_F = √33`. -/
theorem exampleMatrix_segmentTree_levels :
    (segmentTree exampleMatrix 2 0 = 10 ∧ segmentTree exampleMatrix 2 1 = 10 ∧
      segmentTree exampleMatrix 2 2 = 6 ∧ segmentTree exampleMatrix 2 3 = 7) ∧
    (segmentTree exampleMatrix 1 0 = 20 ∧ segmentTree exampleMatrix 1 1 = 13) ∧
    segmentTree exampleMatrix 0 0 = 33 ∧
    frobeniusNormSq exampleMatrix = 33 ∧
    frobeniusNorm exampleMatrix = Real.sqrt 33 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := exampleMatrix_entry_norm_sq
  have hl0 : segmentTree exampleMatrix 3 0 = 5 := by
    rw [segmentTree_leaf exampleMatrix ⟨0, by decide⟩]; exact h0
  have hl1 : segmentTree exampleMatrix 3 1 = 5 := by
    rw [segmentTree_leaf exampleMatrix ⟨1, by decide⟩]; exact h1
  have hl2 : segmentTree exampleMatrix 3 2 = 9 := by
    rw [segmentTree_leaf exampleMatrix ⟨2, by decide⟩]; exact h2
  have hl3 : segmentTree exampleMatrix 3 3 = 1 := by
    rw [segmentTree_leaf exampleMatrix ⟨3, by decide⟩]; exact h3
  have hl4 : segmentTree exampleMatrix 3 4 = 2 := by
    rw [segmentTree_leaf exampleMatrix ⟨4, by decide⟩]; exact h4
  have hl5 : segmentTree exampleMatrix 3 5 = 4 := by
    rw [segmentTree_leaf exampleMatrix ⟨5, by decide⟩]; exact h5
  have hl6 : segmentTree exampleMatrix 3 6 = 5 := by
    rw [segmentTree_leaf exampleMatrix ⟨6, by decide⟩]; exact h6
  have hl7 : segmentTree exampleMatrix 3 7 = 2 := by
    rw [segmentTree_leaf exampleMatrix ⟨7, by decide⟩]; exact h7
  have ht20 : segmentTree exampleMatrix 2 0 = 10 := by
    rw [segmentTree_parent_eq_add_children exampleMatrix (by decide) 0, hl0, hl1]; norm_num
  have ht21 : segmentTree exampleMatrix 2 1 = 10 := by
    rw [segmentTree_parent_eq_add_children exampleMatrix (by decide) 1, hl2, hl3]; norm_num
  have ht22 : segmentTree exampleMatrix 2 2 = 6 := by
    rw [segmentTree_parent_eq_add_children exampleMatrix (by decide) 2, hl4, hl5]; norm_num
  have ht23 : segmentTree exampleMatrix 2 3 = 7 := by
    rw [segmentTree_parent_eq_add_children exampleMatrix (by decide) 3, hl6, hl7]; norm_num
  have ht10 : segmentTree exampleMatrix 1 0 = 20 := by
    rw [segmentTree_parent_eq_add_children exampleMatrix (by decide) 0, ht20, ht21]; norm_num
  have ht11 : segmentTree exampleMatrix 1 1 = 13 := by
    rw [segmentTree_parent_eq_add_children exampleMatrix (by decide) 1, ht22, ht23]; norm_num
  have ht00 : segmentTree exampleMatrix 0 0 = 33 := by
    rw [segmentTree_parent_eq_add_children exampleMatrix (by decide) 0, ht10, ht11]; norm_num
  have hfsq : frobeniusNormSq exampleMatrix = 33 := by
    rw [← segmentTree_root, ht00]
  have hf : frobeniusNorm exampleMatrix = Real.sqrt 33 := by
    rw [frobeniusNorm_eq_sqrt, hfsq]
  exact ⟨⟨ht20, ht21, ht22, ht23⟩, ⟨ht10, ht11⟩, ht00, hfsq, hf⟩

private theorem precomputedAngle_eq_pi_div_two_of_eq {m n : ℕ}
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) {z : ℕ}
    (hpos : 0 < segmentTreeLeft A z) (heq : segmentTreeLeft A z = segmentTreeRight A z) :
    precomputedAngle A z = Real.pi / 2 := by
  have hsum_pos : 0 < segmentTreeLeft A z + segmentTreeRight A z := by linarith
  have hsin := sin_half_precomputedAngle A z hsum_pos
  have hfrac : segmentTreeRight A z / (segmentTreeLeft A z + segmentTreeRight A z) = 1 / 2 := by
    rw [← heq]
    field_simp [hpos.ne']
    ring
  rw [hfrac] at hsin
  have hsqrt : Real.sqrt (1 / 2 : ℝ) = Real.sin (Real.pi / 4) := by
    rw [Real.sin_pi_div_four, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
    have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    field_simp [h2.ne']
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hsqrt] at hsin
  have hmem := precomputedAngle_mem_Icc A z
  have hhalf : precomputedAngle A z / 2 = Real.pi / 4 := by
    have h1 := congrArg Real.arcsin hsin
    rw [Real.arcsin_sin (by linarith [hmem.1, Real.pi_pos]) (by linarith [hmem.2]),
      Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at h1
    exact h1
  linarith

/-- Exact equal-splitting angles (`θ_2 = π / 2` and `θ_4 = π / 2`) and exact quadrant phases
(`φ̄_2 = 0`, `φ̄_3 = 3π / 2`, `φ̄_5 = π / 2`) reported in Section 7 and Figure
`fig:bbqram_layout_example`. -/
theorem exampleMatrix_exact_angles_and_phases :
    precomputedAngle exampleMatrix 2 = Real.pi / 2 ∧
    precomputedAngle exampleMatrix 4 = Real.pi / 2 ∧
    (complexAngleTree exampleMatrix).phi ⟨2, by decide⟩ = 0 ∧
    (complexAngleTree exampleMatrix).phi ⟨3, by decide⟩ = 3 * Real.pi / 2 ∧
    (complexAngleTree exampleMatrix).phi ⟨5, by decide⟩ = Real.pi / 2 := by
  obtain ⟨⟨ht20, ht21, _, _⟩, _, _, _, _⟩ := exampleMatrix_segmentTree_levels
  obtain ⟨h0, h1, _, _, _, _, _, _⟩ := exampleMatrix_entry_norm_sq
  have hl0 : segmentTree exampleMatrix 3 0 = 5 := by
    rw [segmentTree_leaf exampleMatrix ⟨0, by decide⟩]; exact h0
  have hl1 : segmentTree exampleMatrix 3 1 = 5 := by
    rw [segmentTree_leaf exampleMatrix ⟨1, by decide⟩]; exact h1
  have hθ2 : precomputedAngle exampleMatrix 2 = Real.pi / 2 := by
    have hL : segmentTreeLeft exampleMatrix 2 = 10 := by
      simpa [ht20] using segmentTreeLeft_two_pow_add exampleMatrix (h := 1) (p := 0) (by decide)
    have hR : segmentTreeRight exampleMatrix 2 = 10 := by
      simpa [ht21] using segmentTreeRight_two_pow_add exampleMatrix (h := 1) (p := 0) (by decide)
    exact precomputedAngle_eq_pi_div_two_of_eq exampleMatrix (by linarith) (by linarith)
  have hθ4 : precomputedAngle exampleMatrix 4 = Real.pi / 2 := by
    have hL : segmentTreeLeft exampleMatrix 4 = 5 := by
      simpa [hl0] using segmentTreeLeft_two_pow_add exampleMatrix (h := 2) (p := 0) (by decide)
    have hR : segmentTreeRight exampleMatrix 4 = 5 := by
      simpa [hl1] using segmentTreeRight_two_pow_add exampleMatrix (h := 2) (p := 0) (by decide)
    exact precomputedAngle_eq_pi_div_two_of_eq exampleMatrix (by linarith) (by linarith)
  have he2 : rowMajorEntry exampleMatrix ⟨2, by decide⟩ = ((3 : ℝ) : ℂ) := by
    simpa [exampleMatrix] using
      rowMajorEntry_eq_of_val exampleMatrix ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩ (by decide)
  have he3 : rowMajorEntry exampleMatrix ⟨3, by decide⟩ = -Complex.I :=
    rowMajorEntry_eq_of_val exampleMatrix ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨3, by decide⟩ (by decide)
  have he5 : rowMajorEntry exampleMatrix ⟨5, by decide⟩ = ((2 : ℝ) : ℂ) * Complex.I := by
    simpa [exampleMatrix] using
      rowMajorEntry_eq_of_val exampleMatrix ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨5, by decide⟩ (by decide)
  refine ⟨hθ2, hθ4, ?_, ?_, ?_⟩
  · rw [complexAngleTree_phi, he2, entryPhaseModTwoPi_ofReal_nonneg (by norm_num)]
  · rw [complexAngleTree_phi, he3, entryPhaseModTwoPi_of_arg_neg
      (by rw [Complex.arg_neg_I]; linarith [Real.pi_pos]), Complex.arg_neg_I]
    ring
  · have harg5 : Complex.arg (((2 : ℝ) : ℂ) * Complex.I) = Real.pi / 2 := by
      rw [Complex.arg_real_mul _ (by norm_num : (0 : ℝ) < 2), Complex.arg_I]
    rw [complexAngleTree_phi, he5, entryPhaseModTwoPi_of_arg_nonneg
      (by rw [harg5]; linarith [Real.pi_pos]), harg5]

/-- Non-degenerate complex preparation witness on `exampleMatrix` (`t = 32` bits, `k = 3`,
`68` QPU qubits, `512` BBQRAM bits): instantiates exact complex state preparation, exact magnitude
preparation, and quantitative fixed-point error `≤ (3 + π) / 2^32`. -/
theorem exampleMatrix_complex_prep :
    unitaryEquiv (exactComplexPrepUnitary (t := 32) exampleMatrix)
        (initialPrepState (t := 32) (s := 32) (by decide)) =
      embedCleanAddr (t := 32) (s := 32) true (matrixAmplitudeEncoding exampleMatrix) ∧
    unitaryEquiv (exactMagnitudePrepUnitary (t := 32) exampleMatrix)
        (initialPrepState (t := 32) (s := 0) (by decide)) =
      embedCleanAddr (t := 32) (s := 0) true (magnitudeAmplitudeEncoding exampleMatrix) ∧
    ‖Circuit.eval (complexPrepCircuit (complexAngleTreeBBQRAM (t := 32) exampleMatrix))
          (initialPrepState (t := 32) (s := 32) (by decide)) -
        embedCleanAddr (t := 32) (s := 32) true (matrixAmplitudeEncoding exampleMatrix)‖ ≤
      ((3 : ℝ) + Real.pi) / (2 : ℝ) ^ 32 := by
  refine ⟨(complex_state_prep_exact (t := 32) (by decide) exampleMatrix_ne_zero).1,
    (magnitude_preparation_exact (t := 32) (by decide) exampleMatrix_ne_zero).1, ?_⟩
  simpa using complex_state_prep_circuit_fixed_point_bound (t := 32) (by decide) (by decide)
    exampleMatrix_ne_zero

/-! ### Table `tab:scaling` resource accounting (`t = 32`, `k ∈ {10, 20, 30}`) -/

/-- Exact QPU qubit counts (`k + 2t + 1`), BBQRAM query counts (`2k + 2`), and classical BBQRAM
bit counts (`2t · 2^k`) matching Table `tab:scaling` at `t = 32` for `k = 10, 20, 30`. -/
theorem scaling_table_values :
    (10 + 2 * 32 + 1 = 75 ∧ 2 * 10 + 2 = 22 ∧ (32 + 32) * 2 ^ 10 = 65536) ∧
    (20 + 2 * 32 + 1 = 85 ∧ 2 * 20 + 2 = 42 ∧ (32 + 32) * 2 ^ 20 = 67108864) ∧
    (30 + 2 * 32 + 1 = 95 ∧ 2 * 30 + 2 = 62 ∧ (32 + 32) * 2 ^ 30 = 68719476736) := by
  decide

/-! ### Non-degenerate witnesses for real signed and exact-grid circuit theorems -/

/-- Non-degenerate `2 × 2` real matrix with both positive and negative entries (`‖A‖_F^2 = 30`),
witnessing Corollary `cor:real_signed`. -/
def realSignedExampleMatrix : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℝ
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨1, _⟩ => -2
  | ⟨1, _⟩, ⟨0, _⟩ => -3
  | ⟨1, _⟩, ⟨1, _⟩ => 4

/-- `realSignedExampleMatrix` is nonzero and has both positive and negative entries. -/
theorem realSignedExampleMatrix_properties :
    realSignedExampleMatrix ≠ 0 ∧
    realSignBit (realSignedExampleMatrix ⟨0, by decide⟩ ⟨0, by decide⟩) = false ∧
    realSignBit (realSignedExampleMatrix ⟨0, by decide⟩ ⟨1, by decide⟩) = true ∧
    realSignBit (realSignedExampleMatrix ⟨1, by decide⟩ ⟨0, by decide⟩) = true ∧
    realSignBit (realSignedExampleMatrix ⟨1, by decide⟩ ⟨1, by decide⟩) = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h0 : realSignedExampleMatrix ⟨0, by decide⟩ ⟨0, by decide⟩ = 0 := by rw [h]; rfl
    change (1 : ℝ) = 0 at h0
    norm_num at h0
  · simp [realSignedExampleMatrix, Bool.eq_false_iff, realSignBit_eq_true_iff]
  · simp [realSignedExampleMatrix, realSignBit_eq_true_iff]
  · simp [realSignedExampleMatrix, realSignBit_eq_true_iff]
  · simp [realSignedExampleMatrix, Bool.eq_false_iff, realSignBit_eq_true_iff]

/-- Concrete non-degenerate instantiation of Corollary `cor:real_signed`
(`real_signed_preparation_exact`) on `realSignedExampleMatrix`. -/
theorem realSignedExampleMatrix_prep :
    unitaryEquiv (exactRealSignedPrepUnitary (t := 16) realSignedExampleMatrix)
        (initialPrepState (t := 16) (s := 1) (by decide)) =
      embedCleanAddr (t := 16) (s := 1) true
        (matrixAmplitudeEncoding (realSignedExampleMatrix.map Complex.ofReal)) :=
  (real_signed_preparation_exact (t := 16) (by decide) realSignedExampleMatrix_properties.1).1

/-- Non-degenerate `2 × 2` complex matrix `[[cos 1, i sin 1], [0, 0]]` whose precomputed angles
(`θ_1 = 0`, `θ_2 = 2`, `θ_3 = 0`) and phases (`0, π/2, 0, 0`) lie strictly on the `t = 2`
fixed-point grid, with two nonzero amplitudes of distinct moduli and distinct phases. -/
noncomputable def gridExactComplexMatrix : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ
  | ⟨0, _⟩, ⟨0, _⟩ => (Real.cos 1 : ℂ)
  | ⟨0, _⟩, ⟨1, _⟩ => ((Real.sin 1 : ℝ) : ℂ) * Complex.I
  | ⟨1, _⟩, ⟨0, _⟩ => 0
  | ⟨1, _⟩, ⟨1, _⟩ => 0

/-- Non-degenerate `2 × 2` real matrix `[[cos 1, -sin 1], [0, 0]]` with one strictly positive and
one strictly negative entry whose precomputed angles (`θ_1 = 0`, `θ_2 = 2`, `θ_3 = 0`) lie
strictly on the `t = 2` fixed-point grid. -/
noncomputable def gridExactRealMatrix : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℝ
  | ⟨0, _⟩, ⟨0, _⟩ => Real.cos 1
  | ⟨0, _⟩, ⟨1, _⟩ => -Real.sin 1
  | ⟨1, _⟩, ⟨0, _⟩ => 0
  | ⟨1, _⟩, ⟨1, _⟩ => 0

/-- Exact `t = 2` fixed-point angle encoder mapping `2 ↦ 10_2` and `0 ↦ 00_2`. -/
noncomputable def gridExactAngleEnc (θ : ℝ) : BitString 2 :=
  if θ = 2 then (BitString.equivFin 2).symm ⟨2, by decide⟩ else 0

/-- Exact `t = 2` fixed-point phase encoder mapping `π / 2 ↦ 01_2` and `0 ↦ 00_2`. -/
noncomputable def gridExactPhaseEnc (φ : ℝ) : BitString 2 :=
  if φ = Real.pi / 2 then (BitString.equivFin 2).symm ⟨1, by decide⟩ else 0

private theorem one_lt_pi_div_two : (1 : ℝ) < Real.pi / 2 := by
  linarith [Real.pi_gt_three]

private theorem cos_one_pos : 0 < Real.cos 1 :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], one_lt_pi_div_two⟩

private theorem sin_one_pos : 0 < Real.sin 1 :=
  Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])

private theorem two_by_two_angles_of_leaves (A : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ)
    (hl0 : segmentTree A 2 0 = Real.cos 1 ^ 2)
    (hl1 : segmentTree A 2 1 = Real.sin 1 ^ 2)
    (hl2 : segmentTree A 2 2 = 0)
    (hl3 : segmentTree A 2 3 = 0) :
    precomputedAngle A 1 = 0 ∧ precomputedAngle A 2 = 2 ∧ precomputedAngle A 3 = 0 := by
  have ht10 : segmentTree A 1 0 = 1 := by
    rw [segmentTree_parent_eq_add_children A (by decide) 0, hl0, hl1, Real.cos_sq_add_sin_sq]
  have ht11 : segmentTree A 1 1 = 0 := by
    rw [segmentTree_parent_eq_add_children A (by decide) 1, hl2, hl3]; norm_num
  have hθ1 : precomputedAngle A 1 = 0 := by
    have hL : segmentTreeLeft A 1 = 1 := by
      simpa [ht10] using segmentTreeLeft_two_pow_add A (h := 0) (p := 0) (by decide)
    have hR : segmentTreeRight A 1 = 0 := by
      simpa [ht11] using segmentTreeRight_two_pow_add A (h := 0) (p := 0) (by decide)
    have hsin := sin_half_precomputedAngle A 1 (by linarith)
    rw [hL, hR, zero_div, Real.sqrt_zero] at hsin
    have hmem := precomputedAngle_mem_Icc A 1
    have hhalf := congrArg Real.arcsin hsin
    rw [Real.arcsin_sin (by linarith [hmem.1, Real.pi_pos]) (by linarith [hmem.2]),
      Real.arcsin_zero] at hhalf
    linarith
  have hθ2 : precomputedAngle A 2 = 2 := by
    have hL : segmentTreeLeft A 2 = Real.cos 1 ^ 2 := by
      simpa [hl0] using segmentTreeLeft_two_pow_add A (h := 1) (p := 0) (by decide)
    have hR : segmentTreeRight A 2 = Real.sin 1 ^ 2 := by
      simpa [hl1] using segmentTreeRight_two_pow_add A (h := 1) (p := 0) (by decide)
    have hsum : segmentTreeLeft A 2 + segmentTreeRight A 2 = 1 := by
      rw [hL, hR, Real.cos_sq_add_sin_sq]
    have hsin := sin_half_precomputedAngle A 2 (by linarith)
    rw [hsum, div_one, hR, Real.sqrt_sq sin_one_pos.le] at hsin
    have hmem := precomputedAngle_mem_Icc A 2
    have hhalf := congrArg Real.arcsin hsin
    rw [Real.arcsin_sin (by linarith [hmem.1, Real.pi_pos]) (by linarith [hmem.2]),
      Real.arcsin_sin (by linarith [Real.pi_pos]) one_lt_pi_div_two.le] at hhalf
    linarith
  have hθ3 : precomputedAngle A 3 = 0 := by
    have hL : segmentTreeLeft A 3 = 0 := by
      simpa [hl2] using segmentTreeLeft_two_pow_add A (h := 1) (p := 1) (by decide)
    have hR : segmentTreeRight A 3 = 0 := by
      simpa [hl3] using segmentTreeRight_two_pow_add A (h := 1) (p := 1) (by decide)
    exact precomputedAngle_eq_zero_of_add_eq_zero A (by linarith)
  exact ⟨hθ1, hθ2, hθ3⟩

private theorem gridExactAngle_ok (A : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ)
    (hθ1 : precomputedAngle A 1 = 0)
    (hθ2 : precomputedAngle A 2 = 2)
    (hθ3 : precomputedAngle A 3 = 0) :
    ∀ z : Fin (2 ^ (1 + 1)), 1 ≤ z.val →
      magnitudeDecode 2 (angleMemoryCellWith gridExactAngleEnc A z) =
        precomputedAngle A z.val := by
  have hdec0 : magnitudeDecode 2 (0 : BitString 2) = 0 := magnitudeDecode_zero 2
  have hdec2 : magnitudeDecode 2 ((BitString.equivFin 2).symm ⟨2, by decide⟩) = 2 := by
    rw [magnitudeDecode_eq_mul, Equiv.apply_symm_apply]
    norm_num
  intro z hz
  rw [angleMemoryCellWith_of_ne_zero gridExactAngleEnc A (by omega)]
  fin_cases z
  · dsimp at hz; omega
  · change magnitudeDecode 2 (gridExactAngleEnc (precomputedAngle A 1)) = precomputedAngle A 1
    simp only [hθ1, gridExactAngleEnc, show (0 : ℝ) ≠ 2 by norm_num, ↓reduceIte, hdec0]
  · change magnitudeDecode 2 (gridExactAngleEnc (precomputedAngle A 2)) = precomputedAngle A 2
    simp only [hθ2, gridExactAngleEnc, ↓reduceIte, hdec2]
  · change magnitudeDecode 2 (gridExactAngleEnc (precomputedAngle A 3)) = precomputedAngle A 3
    simp only [hθ3, gridExactAngleEnc, show (0 : ℝ) ≠ 2 by norm_num, ↓reduceIte, hdec0]

/-- Concrete non-degenerate `t = 2` grid-exact circuit witness for both
`magnitude_preparation_circuit_exact_grid` (`thm:magnitude_prep`) and
`complex_state_prep_circuit_exact_grid` (`thm:state_prep_complex`), executing nontrivial `R_y(2)`
and `P(π / 2)` cascades with exact zero preparation error. -/
theorem gridExactComplexMatrix_circuit_prep :
    gridExactComplexMatrix ≠ 0 ∧
    Circuit.eval
        (magnitudeLoopCircuit (t := 2) (s := 0)
          (angleTreeBBQRAMWith gridExactAngleEnc gridExactComplexMatrix) 2)
        (initialPrepState (t := 2) (s := 0) (by decide)) =
      embedCleanAddr (t := 2) (s := 0) true
        (magnitudeAmplitudeEncoding gridExactComplexMatrix) ∧
    Circuit.eval
        (complexPrepCircuit ⟨complexMemoryCellWith gridExactAngleEnc gridExactPhaseEnc
          gridExactComplexMatrix⟩)
        (initialPrepState (t := 2) (s := 2) (by decide)) =
      embedCleanAddr (t := 2) (s := 2) true
        (matrixAmplitudeEncoding gridExactComplexMatrix) := by
  have hne : gridExactComplexMatrix ≠ 0 := by
    intro h
    have h0 : gridExactComplexMatrix ⟨0, by decide⟩ ⟨0, by decide⟩ = 0 := by rw [h]; rfl
    change (Real.cos 1 : ℂ) = 0 at h0
    exact cos_one_pos.ne' (Complex.ofReal_eq_zero.mp h0)
  have he0 : rowMajorEntry gridExactComplexMatrix ⟨0, by decide⟩ = (Real.cos 1 : ℂ) :=
    rowMajorEntry_eq_of_val gridExactComplexMatrix ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
      (by decide)
  have he1 : rowMajorEntry gridExactComplexMatrix ⟨1, by decide⟩ =
      ((Real.sin 1 : ℝ) : ℂ) * Complex.I :=
    rowMajorEntry_eq_of_val gridExactComplexMatrix ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩
      (by decide)
  have he2 : rowMajorEntry gridExactComplexMatrix ⟨2, by decide⟩ = 0 :=
    rowMajorEntry_eq_of_val gridExactComplexMatrix ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩
      (by decide)
  have he3 : rowMajorEntry gridExactComplexMatrix ⟨3, by decide⟩ = 0 :=
    rowMajorEntry_eq_of_val gridExactComplexMatrix ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩
      (by decide)
  have hl0 : segmentTree gridExactComplexMatrix 2 0 = Real.cos 1 ^ 2 := by
    rw [segmentTree_leaf gridExactComplexMatrix ⟨0, by decide⟩, he0, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  have hl1 : segmentTree gridExactComplexMatrix 2 1 = Real.sin 1 ^ 2 := by
    rw [segmentTree_leaf gridExactComplexMatrix ⟨1, by decide⟩, he1, norm_mul, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_eq_abs, sq_abs]
  have hl2 : segmentTree gridExactComplexMatrix 2 2 = 0 := by
    rw [segmentTree_leaf gridExactComplexMatrix ⟨2, by decide⟩, he2]; norm_num
  have hl3 : segmentTree gridExactComplexMatrix 2 3 = 0 := by
    rw [segmentTree_leaf gridExactComplexMatrix ⟨3, by decide⟩, he3]; norm_num
  obtain ⟨hθ1, hθ2, hθ3⟩ := two_by_two_angles_of_leaves gridExactComplexMatrix hl0 hl1 hl2 hl3
  have hθ_grid := gridExactAngle_ok gridExactComplexMatrix hθ1 hθ2 hθ3
  have hpdec0 : phaseDecode 2 (0 : BitString 2) = 0 := phaseDecode_zero 2
  have hpdec1 : phaseDecode 2 ((BitString.equivFin 2).symm ⟨1, by decide⟩) = Real.pi / 2 := by
    rw [phaseDecode_eq_mul, Equiv.apply_symm_apply]
    norm_num; ring
  have hφ_grid : ∀ z : Fin (2 ^ (1 + 1)),
      Complex.exp (Complex.I *
        (phaseDecode 2
          (gridExactPhaseEnc ((complexAngleTree gridExactComplexMatrix).phi z)) : ℂ)) =
      Complex.exp (Complex.I * ((complexAngleTree gridExactComplexMatrix).phi z : ℂ)) := by
    intro z
    congr 3
    rw [complexAngleTree_phi]
    fin_cases z
    · change phaseDecode 2 (gridExactPhaseEnc (entryPhaseModTwoPi
          (rowMajorEntry gridExactComplexMatrix ⟨0, by decide⟩))) =
        entryPhaseModTwoPi (rowMajorEntry gridExactComplexMatrix ⟨0, by decide⟩)
      rw [he0, entryPhaseModTwoPi_ofReal_nonneg cos_one_pos.le]
      simp only [gridExactPhaseEnc, show (0 : ℝ) ≠ Real.pi / 2 by linarith [Real.pi_pos],
        ↓reduceIte, hpdec0]
    · change phaseDecode 2 (gridExactPhaseEnc (entryPhaseModTwoPi
          (rowMajorEntry gridExactComplexMatrix ⟨1, by decide⟩))) =
        entryPhaseModTwoPi (rowMajorEntry gridExactComplexMatrix ⟨1, by decide⟩)
      have harg : Complex.arg (((Real.sin 1 : ℝ) : ℂ) * Complex.I) = Real.pi / 2 := by
        rw [Complex.arg_real_mul _ sin_one_pos, Complex.arg_I]
      rw [he1, entryPhaseModTwoPi_of_arg_nonneg (by rw [harg]; linarith [Real.pi_pos]), harg]
      simp only [gridExactPhaseEnc, ↓reduceIte, hpdec1]
    · change phaseDecode 2 (gridExactPhaseEnc (entryPhaseModTwoPi
          (rowMajorEntry gridExactComplexMatrix ⟨2, by decide⟩))) =
        entryPhaseModTwoPi (rowMajorEntry gridExactComplexMatrix ⟨2, by decide⟩)
      rw [he2, entryPhaseModTwoPi_zero]
      simp only [gridExactPhaseEnc, show (0 : ℝ) ≠ Real.pi / 2 by linarith [Real.pi_pos],
        ↓reduceIte, hpdec0]
    · change phaseDecode 2 (gridExactPhaseEnc (entryPhaseModTwoPi
          (rowMajorEntry gridExactComplexMatrix ⟨3, by decide⟩))) =
        entryPhaseModTwoPi (rowMajorEntry gridExactComplexMatrix ⟨3, by decide⟩)
      rw [he3, entryPhaseModTwoPi_zero]
      simp only [gridExactPhaseEnc, show (0 : ℝ) ≠ Real.pi / 2 by linarith [Real.pi_pos],
        ↓reduceIte, hpdec0]
  have hQmag : ∀ z : Fin (2 ^ (1 + 1)), 1 ≤ z.val →
      magnitudeDecode 2
        (BitString.fstBits (a := 2) (b := 0)
          ((angleTreeBBQRAMWith gridExactAngleEnc gridExactComplexMatrix).cell z)) =
        precomputedAngle gridExactComplexMatrix z.val := by
    intro z hz
    have hcell : BitString.fstBits (a := 2) (b := 0)
        ((angleTreeBBQRAMWith gridExactAngleEnc gridExactComplexMatrix).cell z) =
        angleMemoryCellWith gridExactAngleEnc gridExactComplexMatrix z := by
      funext i
      rw [← angleTreeBBQRAMWith_cell]
      rfl
    rw [hcell]
    exact hθ_grid z hz
  exact ⟨hne,
    (magnitude_preparation_circuit_exact_grid (by decide) hne
      (angleTreeBBQRAMWith gridExactAngleEnc gridExactComplexMatrix) hQmag).1,
    (complex_state_prep_circuit_exact_grid (by decide) hne gridExactAngleEnc gridExactPhaseEnc
      hθ_grid hφ_grid).1⟩

/-- Concrete non-degenerate `t = 2` grid-exact circuit witness for
`real_signed_preparation_circuit_exact_grid` (`cor:real_signed`), executing a nontrivial `R_y(2)`
cascade followed by a `CZ` sign flip on the negative entry `-sin 1`. -/
theorem gridExactRealMatrix_circuit_prep :
    gridExactRealMatrix ≠ 0 ∧
    Circuit.eval
        (realSignedPrepCircuit (realSignedBBQRAMWith gridExactAngleEnc gridExactRealMatrix))
        (initialPrepState (t := 2) (s := 1) (by decide)) =
      embedCleanAddr (t := 2) (s := 1) true
        (matrixAmplitudeEncoding (gridExactRealMatrix.map Complex.ofReal)) := by
  have hne : gridExactRealMatrix ≠ 0 := by
    intro h
    have h0 : gridExactRealMatrix ⟨0, by decide⟩ ⟨0, by decide⟩ = 0 := by rw [h]; rfl
    exact cos_one_pos.ne' h0
  set A := gridExactRealMatrix.map Complex.ofReal
  have he0 : rowMajorEntry A ⟨0, by decide⟩ = (Real.cos 1 : ℂ) :=
    rowMajorEntry_eq_of_val A ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide)
  have he1 : rowMajorEntry A ⟨1, by decide⟩ = ((-Real.sin 1 : ℝ) : ℂ) :=
    rowMajorEntry_eq_of_val A ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide)
  have he2 : rowMajorEntry A ⟨2, by decide⟩ = 0 := by
    simpa [A, gridExactRealMatrix] using
      rowMajorEntry_eq_of_val A ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
  have he3 : rowMajorEntry A ⟨3, by decide⟩ = 0 := by
    simpa [A, gridExactRealMatrix] using
      rowMajorEntry_eq_of_val A ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide)
  have hl0 : segmentTree A 2 0 = Real.cos 1 ^ 2 := by
    rw [segmentTree_leaf A ⟨0, by decide⟩, he0, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hl1 : segmentTree A 2 1 = Real.sin 1 ^ 2 := by
    rw [segmentTree_leaf A ⟨1, by decide⟩, he1, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      sq_abs]
  have hl2 : segmentTree A 2 2 = 0 := by
    rw [segmentTree_leaf A ⟨2, by decide⟩, he2]; norm_num
  have hl3 : segmentTree A 2 3 = 0 := by
    rw [segmentTree_leaf A ⟨3, by decide⟩, he3]; norm_num
  obtain ⟨hθ1, hθ2, hθ3⟩ := two_by_two_angles_of_leaves A hl0 hl1 hl2 hl3
  have hθ_grid := gridExactAngle_ok A hθ1 hθ2 hθ3
  exact ⟨hne,
    (real_signed_preparation_circuit_exact_grid (by decide) hne gridExactAngleEnc hθ_grid).1⟩

end Papers.arxiv_2604_25644
