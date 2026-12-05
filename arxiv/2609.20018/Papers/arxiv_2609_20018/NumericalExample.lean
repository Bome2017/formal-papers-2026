module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shida Cao, Bin Zhou, Guang-Ren Duan,
   "Determination of the output injection of invertible linear systems for guaranteeing a
   regular relative degree", arXiv:2609.20018, https://arxiv.org/abs/2609.20018. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.MimoRelativeDegree
public import Papers.arxiv_2609_20018.BlockSlice
public import Papers.arxiv_2609_20018.Operators
public import Papers.arxiv_2609_20018.NumericalExampleSetup

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Numerical Example: Luenberger Equations, Sign-Typo Repair, and Witness (Section 4, Steps 6–7)

This module formalizes Steps 6–7 of Section 4 of Cao, Zhou, and Duan (*Determination of the
output injection of invertible linear systems for guaranteeing a regular relative degree*,
`arXiv:2609.20018`), building on `Papers.arxiv_2609_20018.NumericalExampleSetup`:

1. Explicit equivalence of the linear Luenberger gain equations
   (`\label{eqn: example n=9 m=3 solve L}`, `LAA-submission.tex:1422`; `Φ_{3~5} S_2 Ψ_1 = 0`,
   `Φ_5 S_2 Ψ_3 = 0`, `Φ_5 S_3 Ψ_1 = 0`, `Φ_5 S_4 Ψ_1 = 0`) with `l_{41} = -1`, `l_{72} = -1`,
   `l_{81} = -1`, `l_{71} = 0`, and `l_{51} = l_{91}`.
2. Joint satisfiability witnesses `(A + exampleRepairedL a * C, B, R_1 C)` achieving regular
   relative degree `![1, 3, 5]` for every `a : ℚ` (and `exampleL = exampleRepairedL 0`).
3. Counterexample disproof (`examplePrintedL_not_satisfies_equations`,
   `examplePrintedL_not_hasRegularRelativeDegree`) for the display sign typo `l_{91} = -a`
   at `LAA-submission.tex:1476`.

## Source correspondence

- `\label{eqn: example n=9 m=3 solve L}` (`LAA-submission.tex:1422-1469`):
  `example_luenberger_equations_iff`, `example_slice_four_five_eq_zero_iff`.
- Step 7 general solution and witness (`LAA-submission.tex:1470-1481`):
  `exampleRepairedL`, `exampleL`, `exampleRepairedL_satisfies_equations`,
  `exampleRepairedL_hasRegularRelativeDegreeWith`, `exampleRepairedL_hasRegularRelativeDegree`.

## Formalization notes

- Section 4, Step 7 (`LAA-submission.tex:1476`, `arXiv:2609.20018`): the displayed general
  matrix `L` writes `l_{91} = -a`, contradicting `l_{51} - l_{91} = 0` derived at lines
  1468 and 1472. For any `a ≠ 0`, `examplePrintedL a` fails both the Luenberger equations
  and regular relative degree for every rational `Ty`, whereas `exampleRepairedL a` (`l_{91} = a`)
  satisfies all equations and achieves regular relative degree `![1, 3, 5]`.

All declarations live in `namespace Papers.arxiv_2609_20018` and rely only on standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2609_20018

open scoped Matrix BigOperators

@[expose] public section

private lemma sum_fin_nine {M : Type*} [AddCommMonoid M] (f : Fin 9 → M) :
    ∑ i : Fin 9, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  abel

/-! ### 6. Steps 6–7: Linear Equations for the Luenberger Gain `L` -/

private lemma sMatBlock_two_eq (L : Matrix (Fin 9) (Fin 3) ℚ) :
    sMatBlock exampleRBlocks exampleR1 exampleA exampleC L 2 =
      (exampleR2 - exampleR1 * exampleC * L) * exampleR1Inv := by
  rw [sMatBlock_def, exampleR1_inv]
  simp [pow_zero, Matrix.mul_one]

private lemma sMatBlock_three_eq (L : Matrix (Fin 9) (Fin 3) ℚ) :
    sMatBlock exampleRBlocks exampleR1 exampleA exampleC L 3 =
      (exampleR3 - exampleR2 * exampleC * L - exampleR1 * exampleC * exampleA * L) *
        exampleR1Inv := by
  rw [sMatBlock_def, exampleR1_inv]
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [show 3 - 1 = 2 by rfl, hIcc, Finset.sum_pair (by decide)]
  simp [sub_sub]

private lemma sMatBlock_four_eq (L : Matrix (Fin 9) (Fin 3) ℚ) :
    sMatBlock exampleRBlocks exampleR1 exampleA exampleC L 4 =
      (exampleR4 - exampleR3 * exampleC * L - exampleR2 * exampleC * exampleA * L -
        exampleR1 * exampleC * exampleA ^ 2 * L) * exampleR1Inv := by
  rw [sMatBlock_def, exampleR1_inv]
  have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  rw [show 4 - 1 = 3 by rfl, hIcc]
  have hsum :
      (∑ k ∈ ({1, 2, 3} : Finset ℕ),
        exampleRBlocks (4 - k) * exampleC * exampleA ^ (k - 1) * L) =
      exampleRBlocks 3 * exampleC * exampleA ^ 0 * L +
        (exampleRBlocks 2 * exampleC * exampleA ^ 1 * L +
          exampleRBlocks 1 * exampleC * exampleA ^ 2 * L) := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [hsum]
  simp only [exampleRBlocks_four, exampleRBlocks_three, exampleRBlocks_two, exampleRBlocks_one,
    pow_zero, Matrix.mul_one, pow_one]
  abel_nf

private lemma mul_exampleR1Inv_col0 {M : Matrix (Fin 3) (Fin 3) ℚ} (i : Fin 3) :
    (M * exampleR1Inv) i 0 = M i 0 := by
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  norm_num [exampleR1Inv_def]

private lemma mul_exampleR1Inv_col1 {M : Matrix (Fin 3) (Fin 3) ℚ} (i : Fin 3) :
    (M * exampleR1Inv) i 1 = M i 1 := by
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  norm_num [exampleR1Inv_def]

private lemma example_R1_C_row1 (j : Fin 9) :
    (exampleR1 * exampleC) 1 j = if j = 3 then 1 else if j = 6 then 1 else 0 := by
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases j <;> norm_num [exampleR1_def, exampleC_def]

private lemma example_R1_C_row2 (j : Fin 9) :
    (exampleR1 * exampleC) 2 j = if j = 6 then 1 else 0 := by
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases j <;> norm_num [exampleR1_def, exampleC_def]

private lemma example_R2_C_row2 (j : Fin 9) :
    (exampleR2 * exampleC) 2 j = if j = 3 then -1 else 0 := by
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases j <;> norm_num [exampleR2_def, exampleC_def]

private lemma example_R3_C_row2 (j : Fin 9) : (exampleR3 * exampleC) 2 j = 0 := by
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  norm_num [exampleR3_def]

private lemma example_R1_C_A_row2 (j : Fin 9) :
    (exampleR1 * exampleC * exampleA) 2 j = if j = 7 then 1 else 0 := by
  rw [Matrix.mul_apply, sum_fin_nine]
  simp_rw [example_R1_C_row2]
  fin_cases j <;> norm_num [exampleA_def]

private lemma example_R2_C_A_row2 (j : Fin 9) :
    (exampleR2 * exampleC * exampleA) 2 j = if j = 4 then -1 else 0 := by
  rw [Matrix.mul_apply, sum_fin_nine]
  simp_rw [example_R2_C_row2]
  fin_cases j <;> norm_num [exampleA_def]

private lemma example_R1_C_A2_row2 (j : Fin 9) :
    ((exampleR1 * exampleC * exampleA ^ 2 : Matrix (Fin 3) (Fin 9) ℚ) 2 j) =
      if j = 8 then 1 else 0 := by
  rw [pow_two, ← Matrix.mul_assoc, Matrix.mul_apply, sum_fin_nine]
  simp_rw [example_R1_C_A_row2]
  fin_cases j <;> norm_num [exampleA_def]

private lemma example_S2_entry_1_0 (L : Matrix (Fin 9) (Fin 3) ℚ) :
    sMatBlock exampleRBlocks exampleR1 exampleA exampleC L 2 1 0 = -1 - L 3 0 - L 6 0 := by
  have hterm : (exampleR1 * exampleC * L) 1 0 = L 3 0 + L 6 0 := by
    rw [Matrix.mul_apply, sum_fin_nine]
    simp_rw [example_R1_C_row1]
    norm_num
  have hR2 : exampleR2 1 0 = -1 := by norm_num [exampleR2_def]
  rw [sMatBlock_two_eq, mul_exampleR1Inv_col0, Matrix.sub_apply, hR2, hterm]
  ring

private lemma example_S2_entry_2_0 (L : Matrix (Fin 9) (Fin 3) ℚ) :
    sMatBlock exampleRBlocks exampleR1 exampleA exampleC L 2 2 0 = -L 6 0 := by
  have hterm : (exampleR1 * exampleC * L) 2 0 = L 6 0 := by
    rw [Matrix.mul_apply, sum_fin_nine]
    simp_rw [example_R1_C_row2]
    norm_num
  have hR2 : exampleR2 2 0 = 0 := by norm_num [exampleR2_def]
  rw [sMatBlock_two_eq, mul_exampleR1Inv_col0, Matrix.sub_apply, hR2, hterm]
  ring

private lemma example_S2_entry_2_1 (L : Matrix (Fin 9) (Fin 3) ℚ) :
    sMatBlock exampleRBlocks exampleR1 exampleA exampleC L 2 2 1 = -1 - L 6 1 := by
  have hterm : (exampleR1 * exampleC * L) 2 1 = L 6 1 := by
    rw [Matrix.mul_apply, sum_fin_nine]
    simp_rw [example_R1_C_row2]
    norm_num
  have hR2 : exampleR2 2 1 = -1 := by norm_num [exampleR2_def]
  rw [sMatBlock_two_eq, mul_exampleR1Inv_col1, Matrix.sub_apply, hR2, hterm]

private lemma example_S3_entry_2_0 (L : Matrix (Fin 9) (Fin 3) ℚ) :
    sMatBlock exampleRBlocks exampleR1 exampleA exampleC L 3 2 0 = L 3 0 - L 7 0 := by
  have h1 : (exampleR2 * exampleC * L) 2 0 = -L 3 0 := by
    rw [Matrix.mul_apply, sum_fin_nine]
    simp_rw [example_R2_C_row2]
    norm_num
  have h2 : (exampleR1 * exampleC * exampleA * L) 2 0 = L 7 0 := by
    rw [Matrix.mul_apply, sum_fin_nine]
    simp_rw [example_R1_C_A_row2]
    norm_num
  have hR3 : exampleR3 2 0 = 0 := by norm_num [exampleR3_def]
  rw [sMatBlock_three_eq, mul_exampleR1Inv_col0, Matrix.sub_apply, Matrix.sub_apply, hR3, h1, h2]
  ring

private lemma example_S4_entry_2_0 (L : Matrix (Fin 9) (Fin 3) ℚ) :
    sMatBlock exampleRBlocks exampleR1 exampleA exampleC L 4 2 0 = L 4 0 - L 8 0 := by
  have h1 : (exampleR3 * exampleC * L) 2 0 = 0 := by
    rw [Matrix.mul_apply, sum_fin_nine]
    simp_rw [example_R3_C_row2]
    norm_num
  have h2 : (exampleR2 * exampleC * exampleA * L) 2 0 = -L 4 0 := by
    rw [Matrix.mul_apply, sum_fin_nine]
    simp_rw [example_R2_C_A_row2]
    norm_num
  have h3 : ((exampleR1 * exampleC * exampleA ^ 2 * L : Matrix (Fin 3) (Fin 3) ℚ) 2 0) = L 8 0 := by
    rw [Matrix.mul_apply, sum_fin_nine]
    simp_rw [example_R1_C_A2_row2]
    norm_num
  have hR4 : exampleR4 2 0 = 0 := by norm_num [exampleR4_def]
  rw [sMatBlock_four_eq, mul_exampleR1Inv_col0, Matrix.sub_apply, Matrix.sub_apply,
    Matrix.sub_apply, hR4, h1, h2, h3]
  ring

private lemma fin_eq_zero_of_dim_one {n : ℕ} (hn : n = 1) (a : Fin n) :
    a = ⟨0, by omega⟩ :=
  Fin.ext (by have := a.2; omega)

private lemma one_by_one_blockSlice_eq_zero_iff {r c : Fin 5}
    (X : Matrix (Fin 3) (Fin 3) ℚ) (hr : psiRangeSum examplePsi r r = 1)
    (hc : psiRangeSum examplePsi c c = 1) (val : ℚ)
    (hidx : X ⟨psiPrefixSum examplePsi r.1 + 0, psiOffsetLt examplePsi_sum r r ⟨0, by omega⟩⟩
        ⟨psiPrefixSum examplePsi c.1 + 0, psiOffsetLt examplePsi_sum c c ⟨0, by omega⟩⟩ = val) :
    blockSlice examplePsi examplePsi_sum X r r c c = 0 ↔ val = 0 := by
  constructor
  · intro h
    have h00 := congr_fun (congr_fun h ⟨0, by omega⟩) ⟨0, by omega⟩
    simp only [blockSlice_apply, Matrix.zero_apply] at h00
    exact hidx ▸ h00
  · intro hv
    ext a b
    rw [fin_eq_zero_of_dim_one hr a, fin_eq_zero_of_dim_one hc b]
    simp only [blockSlice_apply, Matrix.zero_apply]
    exact hidx.trans hv

/-- Equivalence of the four nontrivial linear matrix equations (`Φ_{3~5} S_2 Ψ_1 = 0`,
`Φ_5 S_2 Ψ_3 = 0`, `Φ_5 S_3 Ψ_1 = 0`, `Φ_5 S_4 Ψ_1 = 0`) with the explicit entry constraints
`l_{41} = -1`, `l_{72} = -1`, `l_{81} = -1`, `l_{71} = 0`, and `l_{51} = l_{91}`. -/
theorem example_luenberger_equations_iff (L : Matrix (Fin 9) (Fin 3) ℚ) :
    (blockSlice examplePsi examplePsi_sum
        (sMatBlock exampleRBlocks exampleR1 exampleA exampleC L 2)
        ⟨2, by omega⟩ ⟨4, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 ∧
      blockSlice examplePsi examplePsi_sum
        (sMatBlock exampleRBlocks exampleR1 exampleA exampleC L 2)
        ⟨4, by omega⟩ ⟨4, by omega⟩ ⟨2, by omega⟩ ⟨2, by omega⟩ = 0 ∧
      blockSlice examplePsi examplePsi_sum
        (sMatBlock exampleRBlocks exampleR1 exampleA exampleC L 3)
        ⟨4, by omega⟩ ⟨4, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 ∧
      blockSlice examplePsi examplePsi_sum
        (sMatBlock exampleRBlocks exampleR1 exampleA exampleC L 4)
        ⟨4, by omega⟩ ⟨4, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ = 0) ↔
    L 3 0 = -1 ∧ L 6 1 = -1 ∧ L 7 0 = -1 ∧ L 6 0 = 0 ∧ L 4 0 = L 8 0 := by
  have h1 :
      blockSlice examplePsi examplePsi_sum
          (sMatBlock exampleRBlocks exampleR1 exampleA exampleC L 2)
          ⟨2, by omega⟩ ⟨4, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 ↔
        L 3 0 = -1 ∧ L 6 0 = 0 := by
    constructor
    · intro h
      have ha0 := congr_fun (congr_fun h ⟨0, by decide⟩) ⟨0, by decide⟩
      have ha1 := congr_fun (congr_fun h ⟨1, by decide⟩) ⟨0, by decide⟩
      simp only [blockSlice_apply, Matrix.zero_apply] at ha0 ha1
      change sMatBlock exampleRBlocks exampleR1 exampleA exampleC L 2 1 0 = 0 at ha0
      change sMatBlock exampleRBlocks exampleR1 exampleA exampleC L 2 2 0 = 0 at ha1
      rw [example_S2_entry_1_0] at ha0; rw [example_S2_entry_2_0] at ha1
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h30, h60⟩
      ext a c
      have ha : a.1 < 2 := a.2
      rw [fin_eq_zero_of_dim_one (by decide) c]
      interval_cases ha_val : a.1
      · rw [show a = ⟨0, by decide⟩ from Fin.ext ha_val]
        simp only [blockSlice_apply, Matrix.zero_apply]
        change sMatBlock exampleRBlocks exampleR1 exampleA exampleC L 2 1 0 = 0
        rw [example_S2_entry_1_0, h30, h60]; ring
      · rw [show a = ⟨1, by decide⟩ from Fin.ext ha_val]
        simp only [blockSlice_apply, Matrix.zero_apply]
        change sMatBlock exampleRBlocks exampleR1 exampleA exampleC L 2 2 0 = 0
        rw [example_S2_entry_2_0, h60]; ring
  have h2 := one_by_one_blockSlice_eq_zero_iff (r := ⟨4, by omega⟩) (c := ⟨2, by omega⟩)
    (sMatBlock exampleRBlocks exampleR1 exampleA exampleC L 2) (by decide) (by decide)
    (-1 - L 6 1) (example_S2_entry_2_1 L)
  have h3 := one_by_one_blockSlice_eq_zero_iff (r := ⟨4, by omega⟩) (c := ⟨0, by omega⟩)
    (sMatBlock exampleRBlocks exampleR1 exampleA exampleC L 3) (by decide) (by decide)
    (L 3 0 - L 7 0) (example_S3_entry_2_0 L)
  have h4 := one_by_one_blockSlice_eq_zero_iff (r := ⟨4, by omega⟩) (c := ⟨0, by omega⟩)
    (sMatBlock exampleRBlocks exampleR1 exampleA exampleC L 4) (by decide) (by decide)
    (L 4 0 - L 8 0) (example_S4_entry_2_0 L)
  rw [h1, h2, h3, h4]
  constructor
  · rintro ⟨⟨h30, h60⟩, h61, h37, h48⟩
    exact ⟨h30, by linarith, by linarith, h60, by linarith⟩
  · rintro ⟨h30, h61, h70, h60, h48⟩
    exact ⟨⟨h30, h60⟩, by linarith, by linarith, by linarith⟩

/-- Because `ψ_4 = 0`, the vanishing of `Φ_{4~5} X Ψ_1` is equivalent to `Φ_5 X Ψ_1 = 0`. -/
theorem example_slice_four_five_eq_zero_iff (X : Matrix (Fin 3) (Fin 3) ℚ) :
    blockSlice examplePsi examplePsi_sum X ⟨3, by omega⟩ ⟨4, by omega⟩ ⟨0, by omega⟩
        ⟨0, by omega⟩ = 0 ↔
      blockSlice examplePsi examplePsi_sum X ⟨4, by omega⟩ ⟨4, by omega⟩ ⟨0, by omega⟩
        ⟨0, by omega⟩ = 0 := by
  have hleft :
      blockSlice examplePsi examplePsi_sum X ⟨3, by omega⟩ ⟨4, by omega⟩ ⟨0, by omega⟩
        ⟨0, by omega⟩ = 0 ↔ X 2 0 = 0 := by
    constructor
    · intro h
      have h00 := congr_fun (congr_fun h ⟨0, by decide⟩) ⟨0, by decide⟩
      simp only [blockSlice_apply, Matrix.zero_apply] at h00
      exact h00
    · intro hx
      ext a c
      have ha1 : psiRangeSum examplePsi ⟨3, by omega⟩ ⟨4, by omega⟩ = 1 := by decide
      rw [fin_eq_zero_of_dim_one ha1 a, fin_eq_zero_of_dim_one (by decide) c]
      simp only [blockSlice_apply, Matrix.zero_apply]
      exact hx
  have hright := one_by_one_blockSlice_eq_zero_iff (r := ⟨4, by omega⟩) (c := ⟨0, by omega⟩)
    X (by decide) (by decide) (X 2 0) rfl
  rw [hleft, hright]

/-! ### 7. General Solution, Sign-Typo Disproof, and Joint Satisfiability Witnesses -/

/-- Parameterized general Luenberger gain `L_rep(a) ∈ ℚ^{9 × 3}` with the repaired
sign `l_{91} = a` (matching `l_{51} - l_{91} = 0`) and free entries `* = 0`. -/
def exampleRepairedL (a : ℚ) : Matrix (Fin 9) (Fin 3) ℚ :=
  !![0, 0, 0;
     0, 0, 0;
     0, 0, 0;
     -1, 0, 0;
     a, 0, 0;
     0, 0, 0;
     0, -1, 0;
     -1, 0, 0;
     a, 0, 0]

/-- Parameterized Luenberger gain `L_print(a) ∈ ℚ^{9 × 3}` with the opposite sign `l_{51} = a`,
`l_{91} = -a`, and free entries `* = 0`. -/
def examplePrintedL (a : ℚ) : Matrix (Fin 9) (Fin 3) ℚ :=
  !![0, 0, 0;
     0, 0, 0;
     0, 0, 0;
     -1, 0, 0;
     a, 0, 0;
     0, 0, 0;
     0, -1, 0;
     -1, 0, 0;
     -a, 0, 0]

/-- Concrete Luenberger gain `L ∈ ℚ^{9 × 3}` obtained by setting `a = 0` and all free entries
`* = 0` (`l_{41} = -1`, `l_{72} = -1`, `l_{81} = -1`). -/
def exampleL : Matrix (Fin 9) (Fin 3) ℚ :=
  exampleRepairedL 0

/-- `exampleL` equals `exampleRepairedL 0`. -/
theorem exampleL_eq_repaired_zero : exampleL = exampleRepairedL 0 := rfl

/-- `exampleL` equals `examplePrintedL 0`. -/
theorem exampleL_eq_printed_zero : exampleL = examplePrintedL 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [exampleL, exampleRepairedL, examplePrintedL]

/-- `exampleRepairedL a` satisfies all linear equations in `example_luenberger_equations_iff`
for every parameter `a : ℚ`. -/
theorem exampleRepairedL_satisfies_equations (a : ℚ) :
    blockSlice examplePsi examplePsi_sum
        (sMatBlock exampleRBlocks exampleR1 exampleA exampleC (exampleRepairedL a) 2)
        ⟨2, by omega⟩ ⟨4, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 ∧
      blockSlice examplePsi examplePsi_sum
        (sMatBlock exampleRBlocks exampleR1 exampleA exampleC (exampleRepairedL a) 2)
        ⟨4, by omega⟩ ⟨4, by omega⟩ ⟨2, by omega⟩ ⟨2, by omega⟩ = 0 ∧
      blockSlice examplePsi examplePsi_sum
        (sMatBlock exampleRBlocks exampleR1 exampleA exampleC (exampleRepairedL a) 3)
        ⟨4, by omega⟩ ⟨4, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 ∧
      blockSlice examplePsi examplePsi_sum
        (sMatBlock exampleRBlocks exampleR1 exampleA exampleC (exampleRepairedL a) 4)
        ⟨4, by omega⟩ ⟨4, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by
  rw [example_luenberger_equations_iff]
  simp [exampleRepairedL]

/-- `exampleL` satisfies all linear equations in `example_luenberger_equations_iff`. -/
theorem exampleL_satisfies_equations :
    blockSlice examplePsi examplePsi_sum
        (sMatBlock exampleRBlocks exampleR1 exampleA exampleC exampleL 2)
        ⟨2, by omega⟩ ⟨4, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 ∧
      blockSlice examplePsi examplePsi_sum
        (sMatBlock exampleRBlocks exampleR1 exampleA exampleC exampleL 2)
        ⟨4, by omega⟩ ⟨4, by omega⟩ ⟨2, by omega⟩ ⟨2, by omega⟩ = 0 ∧
      blockSlice examplePsi examplePsi_sum
        (sMatBlock exampleRBlocks exampleR1 exampleA exampleC exampleL 3)
        ⟨4, by omega⟩ ⟨4, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 ∧
      blockSlice examplePsi examplePsi_sum
        (sMatBlock exampleRBlocks exampleR1 exampleA exampleC exampleL 4)
        ⟨4, by omega⟩ ⟨4, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 :=
  exampleRepairedL_satisfies_equations 0

/-- Disproof of the sign-flipped matrix `examplePrintedL a`: for any `a ≠ 0`,
`examplePrintedL a` fails the Luenberger linear matrix equations. -/
theorem examplePrintedL_not_satisfies_equations {a : ℚ} (ha : a ≠ 0) :
    ¬ (blockSlice examplePsi examplePsi_sum
          (sMatBlock exampleRBlocks exampleR1 exampleA exampleC (examplePrintedL a) 2)
          ⟨2, by omega⟩ ⟨4, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 ∧
        blockSlice examplePsi examplePsi_sum
          (sMatBlock exampleRBlocks exampleR1 exampleA exampleC (examplePrintedL a) 2)
          ⟨4, by omega⟩ ⟨4, by omega⟩ ⟨2, by omega⟩ ⟨2, by omega⟩ = 0 ∧
        blockSlice examplePsi examplePsi_sum
          (sMatBlock exampleRBlocks exampleR1 exampleA exampleC (examplePrintedL a) 3)
          ⟨4, by omega⟩ ⟨4, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 ∧
        blockSlice examplePsi examplePsi_sum
          (sMatBlock exampleRBlocks exampleR1 exampleA exampleC (examplePrintedL a) 4)
          ⟨4, by omega⟩ ⟨4, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ = 0) := by
  rw [example_luenberger_equations_iff]
  rintro ⟨_, _, _, _, h48⟩
  have heq : a = -a := by simpa [examplePrintedL] using h48
  exact ha (by linarith)

private def exampleTildeAOf (a₅ a₉ : ℚ) : Matrix (Fin 9) (Fin 9) ℚ :=
  !![0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0;
     1, 0, 1, 0, 0, 0, 0, 1, 0;
     -1, 0, 0, 0, 1, 0, 0, 0, 0;
     a₅, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 1, 1, 1;
     0, 0, 0, -1, 0, 0, 0, 1, 0;
     -1, 0, 0, 0, 0, 0, 0, 0, 1;
     a₉, 1, 0, 0, 0, 1, 0, 0, 0]

private def exampleTildeC : Matrix (Fin 3) (Fin 9) ℚ :=
  !![1, 0, 0, 0, 0, 0, -1, 0, 0;
     0, 0, 0, 1, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0]

private lemma exampleA_add_repaired_mul_exampleC (a : ℚ) :
    exampleA + exampleRepairedL a * exampleC = exampleTildeAOf a a := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [exampleA_def, exampleRepairedL, exampleC_def, exampleTildeAOf,
      Matrix.mul_apply, Fin.sum_univ_three]

private lemma exampleA_add_printed_mul_exampleC (a : ℚ) :
    exampleA + examplePrintedL a * exampleC = exampleTildeAOf a (-a) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [exampleA_def, examplePrintedL, exampleC_def, exampleTildeAOf,
      Matrix.mul_apply, Fin.sum_univ_three]

private lemma exampleR1_mul_exampleC : exampleR1 * exampleC = exampleTildeC := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [exampleR1_def, exampleC_def, exampleTildeC, Matrix.mul_apply, Fin.sum_univ_three]

private def exampleTildeAB1Of (a₅ a₉ : ℚ) : Matrix (Fin 9) (Fin 3) ℚ :=
  !![0, 0, 0; 1, 0, 0; 1, 0, 1; 0, 0, 0; 0, 1, a₅; 0, 0, 2; 0, 0, 0; 0, 0, 0; 0, 1, a₉]

private def exampleTildeAB2Of (a₅ a₉ : ℚ) : Matrix (Fin 9) (Fin 3) ℚ :=
  !![1, 0, 0; 1, 0, 1; 1, 0, 1; 0, 1, a₅; 0, 0, 2; 0, 2, a₅ + a₉; 0, 0, 0; 0, 1, a₉; 1, 0, 2]

private def exampleTildeAB3Of (a₅ a₉ : ℚ) : Matrix (Fin 9) (Fin 3) ℚ :=
  !![1, 0, 1; 1, 0, 1; 2, 1, a₉ + 1; -1, 0, 2; a₅, 2, a₅ + a₉;
     1, 1, a₉ + 4; 0, 0, a₉ - a₅; 0, 0, 2; a₉ + 1, 2, a₅ + a₉ + 1]

private def exampleTildeAB4Of (a : ℚ) : Matrix (Fin 9) (Fin 3) ℚ :=
  !![1, 0, 1; 2, 1, a + 1; 3, 1, a + 4; a - 1, 2, 2 * a - 1; a + 1, 1, 2 * a + 4;
     2 * a + 1, 4, 4 * a + 3; 1, 0, 0; a, 2, 2 * a; a + 2, 1, 2 * a + 5]

private lemma exampleTildeAOf_mul_B (a₅ a₉ : ℚ) :
    exampleTildeAOf a₅ a₉ * exampleB = exampleTildeAB1Of a₅ a₉ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [exampleTildeAOf, exampleB_def, exampleTildeAB1Of, Matrix.mul_apply, sum_fin_nine]

private lemma exampleTildeAOf_mul_AB1 (a₅ a₉ : ℚ) :
    exampleTildeAOf a₅ a₉ * exampleTildeAB1Of a₅ a₉ = exampleTildeAB2Of a₅ a₉ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [exampleTildeAOf, exampleTildeAB1Of, exampleTildeAB2Of, Matrix.mul_apply,
      sum_fin_nine]

private lemma exampleTildeAOf_mul_AB2 (a₅ a₉ : ℚ) :
    exampleTildeAOf a₅ a₉ * exampleTildeAB2Of a₅ a₉ = exampleTildeAB3Of a₅ a₉ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [exampleTildeAOf, exampleTildeAB2Of, exampleTildeAB3Of, Matrix.mul_apply,
      sum_fin_nine] <;> ring

private lemma exampleTildeAOf_mul_AB3 (a : ℚ) :
    exampleTildeAOf a a * exampleTildeAB3Of a a = exampleTildeAB4Of a := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [exampleTildeAOf, exampleTildeAB3Of, exampleTildeAB4Of, Matrix.mul_apply,
      sum_fin_nine] <;> ring

private lemma exampleTildeOf_markov0 (a₅ a₉ : ℚ) :
    exampleTildeC * exampleTildeAOf a₅ a₉ ^ 0 * exampleB =
      !![0, 0, 1; 0, 0, 0; 0, 0, 0] := by
  rw [pow_zero, Matrix.mul_one]
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [exampleTildeC, exampleB_def, Matrix.mul_apply, sum_fin_nine]

private lemma exampleTildeOf_markov1 (a₅ a₉ : ℚ) :
    exampleTildeC * exampleTildeAOf a₅ a₉ ^ 1 * exampleB = 0 := by
  rw [pow_one, Matrix.mul_assoc, exampleTildeAOf_mul_B]
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [exampleTildeC, exampleTildeAB1Of, Matrix.mul_apply, sum_fin_nine]

private lemma exampleTildeOf_markov2 (a₅ a₉ : ℚ) :
    exampleTildeC * exampleTildeAOf a₅ a₉ ^ 2 * exampleB =
      !![1, 0, 0; 0, 1, a₅; 0, 0, 0] := by
  have hpow : exampleTildeAOf a₅ a₉ ^ 2 * exampleB = exampleTildeAB2Of a₅ a₉ := by
    rw [pow_two, Matrix.mul_assoc, exampleTildeAOf_mul_B, exampleTildeAOf_mul_AB1]
  rw [Matrix.mul_assoc, hpow]
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [exampleTildeC, exampleTildeAB2Of, Matrix.mul_apply, sum_fin_nine]

private lemma exampleTildeOf_markov3 (a₅ a₉ : ℚ) :
    exampleTildeC * exampleTildeAOf a₅ a₉ ^ 3 * exampleB =
      !![1, 0, 1 - (a₉ - a₅); -1, 0, 2 + (a₉ - a₅); 0, 0, a₉ - a₅] := by
  have hpow : exampleTildeAOf a₅ a₉ ^ 3 * exampleB = exampleTildeAB3Of a₅ a₉ := by
    rw [pow_succ' (exampleTildeAOf a₅ a₉) 2, Matrix.mul_assoc,
      show exampleTildeAOf a₅ a₉ ^ 2 * exampleB = exampleTildeAB2Of a₅ a₉ by
        rw [pow_two, Matrix.mul_assoc, exampleTildeAOf_mul_B, exampleTildeAOf_mul_AB1],
      exampleTildeAOf_mul_AB2]
  rw [Matrix.mul_assoc, hpow]
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [exampleTildeC, exampleTildeAB3Of, Matrix.mul_apply, sum_fin_nine]; ring

private lemma exampleTilde_markov4 (a : ℚ) :
    exampleTildeC * exampleTildeAOf a a ^ 4 * exampleB =
      !![0, 0, 1; a, 2, 2 * a - 1; 1, 0, 0] := by
  have hpow : exampleTildeAOf a a ^ 4 * exampleB = exampleTildeAB4Of a := by
    rw [pow_succ' (exampleTildeAOf a a) 3, Matrix.mul_assoc,
      show exampleTildeAOf a a ^ 3 * exampleB = exampleTildeAB3Of a a by
        rw [pow_succ' (exampleTildeAOf a a) 2, Matrix.mul_assoc,
          show exampleTildeAOf a a ^ 2 * exampleB = exampleTildeAB2Of a a by
            rw [pow_two, Matrix.mul_assoc, exampleTildeAOf_mul_B, exampleTildeAOf_mul_AB1],
          exampleTildeAOf_mul_AB2],
      exampleTildeAOf_mul_AB3]
  rw [Matrix.mul_assoc, hpow]
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [exampleTildeC, exampleTildeAB4Of, Matrix.mul_apply, sum_fin_nine]

/-- Joint satisfiability witness for all `a : ℚ`: `(A + exampleRepairedL a * C, B, R_1 C)` has
regular relative degree `![1, 3, 5]` with coupling matrix `![![0, 0, 1], ![0, 1, a], ![1, 0, 0]]`
(`det = -1`). -/
theorem exampleRepairedL_hasRegularRelativeDegreeWith (a : ℚ) :
    Matrix.HasRegularRelativeDegreeWith
      (exampleA + exampleRepairedL a * exampleC) exampleB (exampleR1 * exampleC) ![1, 3, 5] := by
  rw [exampleA_add_repaired_mul_exampleC, exampleR1_mul_exampleC,
    Matrix.hasRegularRelativeDegreeWith_iff, Matrix.hasMimoRelativeDegree_iff]
  have hpow0 :
      exampleTildeC * exampleTildeAOf a a ^ ((![1, 3, 5] : Fin 3 → ℕ) ⟨0, by decide⟩ - 1) *
        exampleB = !![0, 0, 1; 0, 0, 0; 0, 0, 0] := exampleTildeOf_markov0 a a
  have hpow2 :
      exampleTildeC * exampleTildeAOf a a ^ ((![1, 3, 5] : Fin 3 → ℕ) ⟨1, by decide⟩ - 1) *
        exampleB = !![1, 0, 0; 0, 1, a; 0, 0, 0] := exampleTildeOf_markov2 a a
  have hpow4 :
      exampleTildeC * exampleTildeAOf a a ^ ((![1, 3, 5] : Fin 3 → ℕ) ⟨2, by decide⟩ - 1) *
        exampleB = !![0, 0, 1; a, 2, 2 * a - 1; 1, 0, 0] := exampleTilde_markov4 a
  refine ⟨fun i => ?_, ?_⟩
  · rw [Matrix.hasMimoRowRelativeDegree_iff]
    fin_cases i
    · refine ⟨by decide, by decide, fun j hj => by dsimp at hj; omega, fun h0 => ?_⟩
      have h02 := congr_fun h0 2
      rw [congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ => M ⟨0, by decide⟩ 2) hpow0] at h02
      norm_num at h02
    · refine ⟨by decide, by decide, fun j hj => ?_, fun h0 => ?_⟩
      · dsimp at hj; interval_cases j
        · rw [exampleTildeOf_markov0]; ext c; fin_cases c <;> simp
        · rw [exampleTildeOf_markov1]; ext c; simp
      · have h11 := congr_fun h0 1
        rw [congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ => M ⟨1, by decide⟩ 1) hpow2] at h11
        norm_num at h11
    · refine ⟨by decide, by decide, fun j hj => ?_, fun h0 => ?_⟩
      · dsimp at hj; interval_cases j
        · rw [exampleTildeOf_markov0]; ext c; fin_cases c <;> simp
        · rw [exampleTildeOf_markov1]; ext c; simp
        · rw [exampleTildeOf_markov2]; ext c; fin_cases c <;> simp
        · rw [exampleTildeOf_markov3]; ext c; fin_cases c <;> simp
      · have h20 := congr_fun h0 0
        rw [congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ => M ⟨2, by decide⟩ 0) hpow4] at h20
        norm_num at h20
  · have hcoupl :
        Matrix.mimoCouplingMatrix (exampleTildeAOf a a) exampleB exampleTildeC ![1, 3, 5] =
          !![0, 0, 1; 0, 1, a; 1, 0, 0] := by
      ext i j
      rw [Matrix.mimoCouplingMatrix_apply]
      fin_cases i
      · rw [congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ => M ⟨0, by decide⟩ j) hpow0]
        fin_cases j <;> simp
      · rw [congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ => M ⟨1, by decide⟩ j) hpow2]
        fin_cases j <;> simp
      · rw [congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ => M ⟨2, by decide⟩ j) hpow4]
        fin_cases j <;> simp
    rw [hcoupl, Matrix.det_fin_three]
    norm_num

/-- `(A + exampleRepairedL a * C, B, R_1 C)` possesses a regular relative degree for every `a : ℚ`.
-/
theorem exampleRepairedL_hasRegularRelativeDegree (a : ℚ) :
    Matrix.HasRegularRelativeDegree
      (exampleA + exampleRepairedL a * exampleC) exampleB (exampleR1 * exampleC) := by
  rw [Matrix.hasRegularRelativeDegree_iff]
  exact ⟨![1, 3, 5], exampleRepairedL_hasRegularRelativeDegreeWith a⟩

/-- Joint satisfiability witness: `(A + L C, B, R_1 C)` has regular relative degree
`![1, 3, 5]` with coupling matrix `![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]]` (`det = -1`). -/
theorem example_hasRegularRelativeDegreeWith :
    Matrix.HasRegularRelativeDegreeWith
      (exampleA + exampleL * exampleC) exampleB (exampleR1 * exampleC) ![1, 3, 5] :=
  exampleRepairedL_hasRegularRelativeDegreeWith 0

/-- `(A + L C, B, R_1 C)` possesses a regular relative degree. -/
theorem example_hasRegularRelativeDegree :
    Matrix.HasRegularRelativeDegree
      (exampleA + exampleL * exampleC) exampleB (exampleR1 * exampleC) :=
  exampleRepairedL_hasRegularRelativeDegree 0

/-- Disproof of the sign-flipped matrix `examplePrintedL a`: whenever `a ≠ 0`, no output
transformation `Ty` enables `(A + examplePrintedL a * C, B, Ty * C)` to have a regular
relative degree. -/
theorem examplePrintedL_not_hasRegularRelativeDegree {a : ℚ} (ha : a ≠ 0)
    (Ty : Matrix (Fin 3) (Fin 3) ℚ) :
    ¬ Matrix.HasRegularRelativeDegree
        (exampleA + examplePrintedL a * exampleC) exampleB (Ty * exampleC) := by
  rw [exampleA_add_printed_mul_exampleC, Matrix.hasRegularRelativeDegree_iff]
  rintro ⟨r, hr⟩
  rw [Matrix.hasRegularRelativeDegreeWith_iff, Matrix.hasMimoRelativeDegree_iff] at hr
  rcases hr with ⟨hr, hunit⟩
  let M : Matrix (Fin 3) (Fin 3) ℚ := Ty * exampleR1Inv
  have hTyC : Ty * exampleC = M * exampleTildeC := by
    have hinv : exampleR1Inv * exampleR1 = 1 := by
      rw [← exampleR1_inv]
      exact Matrix.nonsing_inv_mul exampleR1 isUnit_exampleR1_det
    calc
      Ty * exampleC = Ty * ((1 : Matrix (Fin 3) (Fin 3) ℚ) * exampleC) := by
        rw [Matrix.one_mul]
      _ = Ty * ((exampleR1Inv * exampleR1) * exampleC) := by rw [hinv]
      _ = M * exampleTildeC := by simp [M, exampleR1_mul_exampleC, Matrix.mul_assoc]
  have hassoc : ∀ k : ℕ,
      (Ty * exampleC) * exampleTildeAOf a (-a) ^ k * exampleB =
        M * (exampleTildeC * exampleTildeAOf a (-a) ^ k * exampleB) := fun k => by
    rw [hTyC]; simp only [Matrix.mul_assoc]
  have hcol0 : ∀ i : Fin 3,
      Matrix.mimoCouplingMatrix (exampleTildeAOf a (-a)) exampleB (Ty * exampleC) r i 0 = 0 := by
    intro i
    have hri := (Matrix.hasMimoRowRelativeDegree_iff _ _ _ _ _).mp (hr i)
    rcases hri with ⟨h1, _, hzero, hnz⟩
    rw [Matrix.mimoCouplingMatrix_apply, hassoc]
    by_cases hM0 : M i 0 ≠ 0
    · have hr1 : r i = 1 := by
        by_contra hne1
        have h0_lt : 0 < r i - 1 := by omega
        have hz0 := congr_fun (hzero 0 h0_lt) 2
        rw [hassoc, exampleTildeOf_markov0, Matrix.mul_apply, Fin.sum_univ_three,
          Pi.zero_apply] at hz0
        norm_num at hz0
        exact hM0 hz0
      rw [hr1, Nat.sub_self, exampleTildeOf_markov0, Matrix.mul_apply, Fin.sum_univ_three]
      norm_num
    · push Not at hM0
      have hk0 :
          (M * ((exampleTildeC * exampleTildeAOf a (-a) ^ 0 * exampleB :
            Matrix (Fin 3) (Fin 3) ℚ))) i = 0 := by
        ext j; rw [exampleTildeOf_markov0, Matrix.mul_apply, Fin.sum_univ_three]
        fin_cases j <;> simp [hM0]
      have hk1 :
          (M * ((exampleTildeC * exampleTildeAOf a (-a) ^ 1 * exampleB :
            Matrix (Fin 3) (Fin 3) ℚ))) i = 0 := by
        rw [exampleTildeOf_markov1, Matrix.mul_zero]; rfl
      by_cases hM1 : M i 1 ≠ 0
      · have hr3 : r i = 3 := by
          have hge3 : 3 ≤ r i := by
            by_contra hlt3
            rcases Nat.eq_or_lt_of_le h1 with h | h
            · exact hnz (by rw [← h, Nat.sub_self, hassoc]; exact hk0)
            · have hr2 : r i = 2 := by omega
              exact hnz (by rw [hr2, show 2 - 1 = 1 by rfl, hassoc]; exact hk1)
          by_contra hne3
          have h2_lt : 2 < r i - 1 := by omega
          have hz2 := congr_fun (hzero 2 h2_lt) 1
          rw [hassoc, exampleTildeOf_markov2, Matrix.mul_apply, Fin.sum_univ_three,
            Pi.zero_apply] at hz2
          norm_num [hM0] at hz2
          exact hM1 hz2
        rw [hr3, show 3 - 1 = 2 by rfl, exampleTildeOf_markov2, Matrix.mul_apply,
          Fin.sum_univ_three]
        norm_num [hM0]
      · push Not at hM1
        have hk2 :
            (M * ((exampleTildeC * exampleTildeAOf a (-a) ^ 2 * exampleB :
              Matrix (Fin 3) (Fin 3) ℚ))) i = 0 := by
          ext j; rw [exampleTildeOf_markov2, Matrix.mul_apply, Fin.sum_univ_three]
          fin_cases j <;> simp [hM0, hM1]
        have hM2 : M i 2 ≠ 0 := by
          intro hM2
          have hi0 : (Ty * exampleC) i = 0 := by
            ext c; rw [hTyC, Matrix.mul_apply, Fin.sum_univ_three, hM0, hM1, hM2]
            simp
          apply hnz
          ext c
          simp only [Pi.zero_apply]
          rw [show (Ty * exampleC * exampleTildeAOf a (-a) ^ (r i - 1) * exampleB) i c =
              ((Ty * exampleC) * (exampleTildeAOf a (-a) ^ (r i - 1) * exampleB)) i c by
            simp only [Matrix.mul_assoc]]
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun t _ => ?_
          rw [congr_fun hi0 t, Pi.zero_apply, zero_mul]
        have hr4 : r i = 4 := by
          have hge4 : 4 ≤ r i := by
            by_contra hlt4
            have hle3 : r i ≤ 3 := by omega
            rcases Nat.lt_or_eq_of_le hle3 with h | h
            · rcases Nat.eq_or_lt_of_le h1 with h1' | h1'
              · exact hnz (by rw [← h1', Nat.sub_self, hassoc]; exact hk0)
              · have hr2 : r i = 2 := by omega
                exact hnz (by rw [hr2, show 2 - 1 = 1 by rfl, hassoc]; exact hk1)
            · exact hnz (by rw [h, show 3 - 1 = 2 by rfl, hassoc]; exact hk2)
          by_contra hne4
          have h3_lt : 3 < r i - 1 := by omega
          have hz3 := congr_fun (hzero 3 h3_lt) 2
          rw [hassoc, exampleTildeOf_markov3, Matrix.mul_apply, Fin.sum_univ_three,
            Pi.zero_apply, hM0, hM1] at hz3
          norm_num at hz3
          rcases hz3 with h | h
          · exact hM2 h
          · exact ha (by linarith)
        rw [hr4, show 4 - 1 = 3 by rfl, exampleTildeOf_markov3, Matrix.mul_apply,
          Fin.sum_univ_three, hM0, hM1]
        norm_num
  exact hunit.ne_zero (Matrix.det_eq_zero_of_column_eq_zero 0 hcol0)

end

end Papers.arxiv_2609_20018
