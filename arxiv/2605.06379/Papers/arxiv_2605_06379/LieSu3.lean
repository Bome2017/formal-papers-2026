module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yu-Xuan Zhang, Jing-Ling Chen, "Systematic Extraction of Exact Yang-Mills Solutions via Algebraic
Tensor Ring Decomposition", arXiv:2605.06379 (v1), https://arxiv.org/abs/2605.06379. Original
paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2605.06379/README.md. -/

public import PaperLib.Algebra.Lie.Unitary

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Canonical `su(3)` Gell-Mann Basis, Trace Orthogonality, and Structure Constants

Canonical anti-Hermitian Gell-Mann generators `T₁, …, T₈ = -i λ₁, …, λ₈ / 2` in
`LieAlgebra.Unitary.su (Fin 3)`, the Cartan combinations `su3YV` and `su3YU`, trace pairing and
linear independence, explicit `su(3)` Lie brackets across I-spin, V-spin, U-spin, and Cartan
sectors, and totally antisymmetric structure constants `su3StructureConst`.

## Main declarations

* `Papers.«arxiv-2605.06379».su3Gen`, `Papers.«arxiv-2605.06379».su3Gen_def`: canonical
  anti-Hermitian Gell-Mann basis `T_a` (`a : Fin 8`) in `LieAlgebra.Unitary.su (Fin 3)`.
* `Papers.«arxiv-2605.06379».su3YV`, `Papers.«arxiv-2605.06379».su3YU`: V-spin and U-spin Cartan
  combinations `(1 / 2) • T₃ + (√3 / 2) • T₈` and `-(1 / 2) • T₃ + (√3 / 2) • T₈`.
* `Papers.«arxiv-2605.06379».trace_mul_su3Gen_re`,
  `Papers.«arxiv-2605.06379».traceBilinForm_su3Gen`,
  `Papers.«arxiv-2605.06379».linearIndependent_su3Gen`,
  `Papers.«arxiv-2605.06379».su3_eq_sum_traceBilinForm`,
  `Papers.«arxiv-2605.06379».su3Gen_combo_eq_zero_iff`,
  `Papers.«arxiv-2605.06379».su3_combo8_eq_zero_iff`,
  `Papers.«arxiv-2605.06379».su3Cartan_combo_eq_zero_iff`: trace orthogonality, basis expansion,
  and coordinate-vanishing lemmas.
* `Papers.«arxiv-2605.06379».su3StructureConst`,
  `Papers.«arxiv-2605.06379».su3Gen_bracket_eq_sum`,
  `Papers.«arxiv-2605.06379».su3StructureConst_swap_left`,
  `Papers.«arxiv-2605.06379».su3StructureConst_swap_right`,
  `Papers.«arxiv-2605.06379».su3StructureConst_cyclic`: structure constants and total
  antisymmetry.

## Source correspondence

`Ring-Method-v4.tex` (`arXiv:2605.06379v1`) and
`R-M-SM-v2.tex`:

* Main text Section V.A (`\label{sec:su3_dynamics}`) and SM Section III
  (`\label{sec:sm_su3_dynamics}`): `su3Gen`, `su3YV`, `su3YU`, Cartan-V, Cartan-U, and `[T₄, T₅]`,
  `[T₆, T₇]` brackets.
* SM Section V.B (`\label{sec:sm_stability}`): `su3StructureConst`, `su3StructureConst_234`,
  `su3StructureConst_734`, `su3StructureConst_243`, `su3StructureConst_743`.
-/

public section

namespace Papers.arxiv_2605_06379

open Complex Matrix
open scoped Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Canonical anti-Hermitian `su(3)` Gell-Mann generators -/

private noncomputable def su3Mat : Fin 8 → Matrix (Fin 3) (Fin 3) ℂ
  | 0 => Matrix.of ![![0, -(I / 2), 0], ![-(I / 2), 0, 0], ![0, 0, 0]]
  | 1 => Matrix.of ![![0, -(1 / 2 : ℂ), 0], ![(1 / 2 : ℂ), 0, 0], ![0, 0, 0]]
  | 2 => Matrix.of ![![-(I / 2), 0, 0], ![0, I / 2, 0], ![0, 0, 0]]
  | 3 => Matrix.of ![![0, 0, -(I / 2)], ![0, 0, 0], ![-(I / 2), 0, 0]]
  | 4 => Matrix.of ![![0, 0, -(1 / 2 : ℂ)], ![0, 0, 0], ![(1 / 2 : ℂ), 0, 0]]
  | 5 => Matrix.of ![![0, 0, 0], ![0, 0, -(I / 2)], ![0, -(I / 2), 0]]
  | 6 => Matrix.of ![![0, 0, 0], ![0, 0, -(1 / 2 : ℂ)], ![0, (1 / 2 : ℂ), 0]]
  | 7 => Matrix.of
      ![![-(I / (2 * (Real.sqrt 3 : ℂ))), 0, 0],
        ![0, -(I / (2 * (Real.sqrt 3 : ℂ))), 0],
        ![0, 0, I / (Real.sqrt 3 : ℂ)]]

private lemma su3Mat_mem_su (a : Fin 8) : su3Mat a ∈ LieAlgebra.Unitary.su (Fin 3) := by
  rw [LieAlgebra.Unitary.mem_su]
  fin_cases a <;> refine ⟨by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [su3Mat, Matrix.conjTranspose_apply] <;> ring,
    ?_⟩
  all_goals simp [su3Mat, Matrix.trace, Fin.sum_univ_three]
  ring

/-- Canonical anti-Hermitian `su(3)` Gell-Mann generators `T_a = -i λ_a / 2` (`a = 0..7` for
`T₁..T₈`) inside `LieAlgebra.Unitary.su (Fin 3)`. -/
noncomputable def su3Gen (a : Fin 8) : LieAlgebra.Unitary.su (Fin 3) :=
  ⟨su3Mat a, su3Mat_mem_su a⟩

private lemma coe_su3Gen_eq (a : Fin 8) :
    (su3Gen a : Matrix (Fin 3) (Fin 3) ℂ) = su3Mat a := by
  unfold su3Gen; rfl

/-- Explicit entrywise matrix characterization of `su3Gen a`. -/
theorem su3Gen_def (a : Fin 8) :
    (su3Gen a : Matrix (Fin 3) (Fin 3) ℂ) =
      match a with
      | 0 => Matrix.of ![![0, -(I / 2), 0], ![-(I / 2), 0, 0], ![0, 0, 0]]
      | 1 => Matrix.of ![![0, -(1 / 2 : ℂ), 0], ![(1 / 2 : ℂ), 0, 0], ![0, 0, 0]]
      | 2 => Matrix.of ![![-(I / 2), 0, 0], ![0, I / 2, 0], ![0, 0, 0]]
      | 3 => Matrix.of ![![0, 0, -(I / 2)], ![0, 0, 0], ![-(I / 2), 0, 0]]
      | 4 => Matrix.of ![![0, 0, -(1 / 2 : ℂ)], ![0, 0, 0], ![(1 / 2 : ℂ), 0, 0]]
      | 5 => Matrix.of ![![0, 0, 0], ![0, 0, -(I / 2)], ![0, -(I / 2), 0]]
      | 6 => Matrix.of ![![0, 0, 0], ![0, 0, -(1 / 2 : ℂ)], ![0, (1 / 2 : ℂ), 0]]
      | 7 => Matrix.of
          ![![-(I / (2 * (Real.sqrt 3 : ℂ))), 0, 0],
            ![0, -(I / (2 * (Real.sqrt 3 : ℂ))), 0],
            ![0, 0, I / (Real.sqrt 3 : ℂ)]] := by
  fin_cases a <;> (rw [coe_su3Gen_eq]; rfl)

/-- V-spin Cartan combination `Y_V = (1 / 2) T₃ + (√3 / 2) T₈` in `su(3)`. -/
noncomputable def su3YV : LieAlgebra.Unitary.su (Fin 3) :=
  (1 / 2 : ℝ) • su3Gen 2 + (Real.sqrt 3 / 2) • su3Gen 7

/-- Definitional expansion of `su3YV`. -/
theorem su3YV_def : su3YV = (1 / 2 : ℝ) • su3Gen 2 + (Real.sqrt 3 / 2) • su3Gen 7 := by
  unfold su3YV; rfl

/-- U-spin Cartan combination `Y_U = -(1 / 2) T₃ + (√3 / 2) T₈` in `su(3)`. -/
noncomputable def su3YU : LieAlgebra.Unitary.su (Fin 3) :=
  -(1 / 2 : ℝ) • su3Gen 2 + (Real.sqrt 3 / 2) • su3Gen 7

/-- Definitional expansion of `su3YU`. -/
theorem su3YU_def : su3YU = -(1 / 2 : ℝ) • su3Gen 2 + (Real.sqrt 3 / 2) • su3Gen 7 := by
  unfold su3YU; rfl

/-! ### Trace orthogonality, completeness, and linear independence -/

private lemma sqrt3_real_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private lemma sqrt3_real_ne_zero : Real.sqrt 3 ≠ 0 :=
  (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'

private lemma sqrt3_complex_ne_zero : (Real.sqrt 3 : ℂ) ≠ 0 := by
  exact_mod_cast sqrt3_real_ne_zero

private lemma sqrt3_complex_sq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
  exact_mod_cast sqrt3_real_sq

private lemma inv_sqrt3_complex : (Real.sqrt 3 : ℂ)⁻¹ = (Real.sqrt 3 : ℂ) / 3 := by
  have hs := sqrt3_complex_ne_zero
  field_simp [hs]
  exact sqrt3_complex_sq.symm

private lemma coe_sum_su3 (f : Fin 8 → ℝ) :
    ((∑ i : Fin 8, f i • su3Gen i : LieAlgebra.Unitary.su (Fin 3)) :
      Matrix (Fin 3) (Fin 3) ℂ) =
      ∑ i : Fin 8, f i • (su3Gen i : Matrix (Fin 3) (Fin 3) ℂ) := by
  change (LieAlgebra.Unitary.su (Fin 3)).incl.toLinearMap (∑ i : Fin 8, f i • su3Gen i) = _
  rw [map_sum]; rfl

private lemma traceBilinForm_su3Gen_eq (a : Fin 8) (X : LieAlgebra.Unitary.su (Fin 3)) :
    2 * LieAlgebra.Unitary.traceBilinForm (Fin 3)
        (su3Gen a : Matrix (Fin 3) (Fin 3) ℂ) (X : Matrix (Fin 3) (Fin 3) ℂ) =
      match a with
      | 0 => -2 * ((X : Matrix (Fin 3) (Fin 3) ℂ) 0 1).im
      | 1 => -2 * ((X : Matrix (Fin 3) (Fin 3) ℂ) 0 1).re
      | 2 => ((X : Matrix (Fin 3) (Fin 3) ℂ) 1 1).im - ((X : Matrix (Fin 3) (Fin 3) ℂ) 0 0).im
      | 3 => -2 * ((X : Matrix (Fin 3) (Fin 3) ℂ) 0 2).im
      | 4 => -2 * ((X : Matrix (Fin 3) (Fin 3) ℂ) 0 2).re
      | 5 => -2 * ((X : Matrix (Fin 3) (Fin 3) ℂ) 1 2).im
      | 6 => -2 * ((X : Matrix (Fin 3) (Fin 3) ℂ) 1 2).re
      | 7 => (-((X : Matrix (Fin 3) (Fin 3) ℂ) 0 0).im -
          ((X : Matrix (Fin 3) (Fin 3) ℂ) 1 1).im +
          2 * ((X : Matrix (Fin 3) (Fin 3) ℂ) 2 2).im) / Real.sqrt 3 := by
  have hmem := LieAlgebra.Unitary.mem_u_iff_entry.mp (LieAlgebra.Unitary.su_le_u (Fin 3) X.2)
  have h10 : (X : Matrix (Fin 3) (Fin 3) ℂ) 1 0 = -star ((X : Matrix (Fin 3) (Fin 3) ℂ) 0 1) := by
    simpa using congrArg Neg.neg (hmem 1 0).symm
  have h20 : (X : Matrix (Fin 3) (Fin 3) ℂ) 2 0 = -star ((X : Matrix (Fin 3) (Fin 3) ℂ) 0 2) := by
    simpa using congrArg Neg.neg (hmem 2 0).symm
  have h21 : (X : Matrix (Fin 3) (Fin 3) ℂ) 2 1 = -star ((X : Matrix (Fin 3) (Fin 3) ℂ) 1 2) := by
    simpa using congrArg Neg.neg (hmem 2 1).symm
  rw [LieAlgebra.Unitary.traceBilinForm_apply]
  have hskew : (su3Gen a : Matrix (Fin 3) (Fin 3) ℂ)ᴴ = -(su3Gen a : Matrix (Fin 3) (Fin 3) ℂ) :=
    LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_su (su3Gen a).2
  rw [hskew, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re, coe_su3Gen_eq]
  fin_cases a
  · simp [su3Mat, Matrix.trace, Matrix.vecMul, dotProduct, Fin.sum_univ_three, h10]; ring
  · simp [su3Mat, Matrix.trace, Matrix.vecMul, dotProduct, Fin.sum_univ_three, h10]; ring
  · simp [su3Mat, Matrix.trace, Matrix.vecMul, dotProduct, Fin.sum_univ_three]; ring
  · simp [su3Mat, Matrix.trace, Matrix.vecMul, dotProduct, Fin.sum_univ_three, h20]; ring
  · simp [su3Mat, Matrix.trace, Matrix.vecMul, dotProduct, Fin.sum_univ_three, h20]; ring
  · simp [su3Mat, Matrix.trace, Matrix.vecMul, dotProduct, Fin.sum_univ_three, h21]; ring
  · simp [su3Mat, Matrix.trace, Matrix.vecMul, dotProduct, Fin.sum_univ_three, h21]; ring
  · simp only [su3Mat, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue, zero_mul, add_zero, zero_add]
    simp only [mul_neg, neg_mul, Complex.add_re, Complex.neg_re]
    have hdiv : ∀ (r : ℝ) (z : ℂ), (I / (r : ℂ) * z).re = -z.im / r := by
      intro r z
      rw [show I / (r : ℂ) * z = ((r⁻¹ : ℝ) : ℂ) * (I * z) by push_cast; ring]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        zero_mul, sub_zero, one_mul, zero_sub]
      rw [div_eq_mul_inv]; ring
    have h1 := hdiv (2 * Real.sqrt 3) ((X : Matrix (Fin 3) (Fin 3) ℂ) 0 0)
    have h2 := hdiv (2 * Real.sqrt 3) ((X : Matrix (Fin 3) (Fin 3) ℂ) 1 1)
    have h3 := hdiv (Real.sqrt 3) ((X : Matrix (Fin 3) (Fin 3) ℂ) 2 2)
    push_cast at h1 h2 h3
    rw [h1, h2, h3]; ring

/-- Hermitian trace pairing of `su(3)` generators: `tr(T_a† T_b) = (1 / 2) δ_{ab}`. -/
theorem traceBilinForm_su3Gen (a b : Fin 8) :
    LieAlgebra.Unitary.traceBilinForm (Fin 3)
        (su3Gen a : Matrix (Fin 3) (Fin 3) ℂ) (su3Gen b : Matrix (Fin 3) (Fin 3) ℂ) =
      if a = b then 1 / 2 else 0 := by
  have h := traceBilinForm_su3Gen_eq a (su3Gen b)
  have h2 : LieAlgebra.Unitary.traceBilinForm (Fin 3)
      (su3Gen a : Matrix (Fin 3) (Fin 3) ℂ) (su3Gen b : Matrix (Fin 3) (Fin 3) ℂ) =
      (1 / 2) * (2 * LieAlgebra.Unitary.traceBilinForm (Fin 3)
        (su3Gen a : Matrix (Fin 3) (Fin 3) ℂ) (su3Gen b : Matrix (Fin 3) (Fin 3) ℂ)) := by ring
  rw [h2, h, coe_su3Gen_eq]
  fin_cases a <;> fin_cases b <;> simp [su3Mat, div_eq_mul_inv]
  all_goals ring_nf
  exact mul_inv_cancel₀ sqrt3_real_ne_zero

/-- Direct product trace `Re tr(T_a T_b) = -(1 / 2) δ_{ab}` for anti-Hermitian `su(3)` bases. -/
@[simp]
theorem trace_mul_su3Gen_re (a b : Fin 8) :
    (Matrix.trace ((su3Gen a : Matrix (Fin 3) (Fin 3) ℂ) *
      (su3Gen b : Matrix (Fin 3) (Fin 3) ℂ))).re =
      if a = b then -(1 / 2) else 0 := by
  have h := traceBilinForm_su3Gen a b
  rw [LieAlgebra.Unitary.traceBilinForm_apply] at h
  have hskew : (su3Gen a : Matrix (Fin 3) (Fin 3) ℂ)ᴴ = -(su3Gen a : Matrix (Fin 3) (Fin 3) ℂ) :=
    LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_su (su3Gen a).2
  rw [hskew, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re] at h
  split_ifs at h ⊢ <;> linarith

/-- Real linear independence of `T₁, …, T₈` in `su(3)`. -/
theorem linearIndependent_su3Gen : LinearIndependent ℝ su3Gen := by
  rw [Fintype.linearIndependent_iff]
  intro c hc a
  have hpair : LieAlgebra.Unitary.traceBilinForm (Fin 3)
      (su3Gen a : Matrix (Fin 3) (Fin 3) ℂ)
      (((∑ i : Fin 8, c i • su3Gen i : LieAlgebra.Unitary.su (Fin 3)) :
        Matrix (Fin 3) (Fin 3) ℂ)) = 0 := by
    rw [hc]; simp
  rw [coe_sum_su3, map_sum] at hpair
  simp only [map_smul, traceBilinForm_su3Gen, smul_eq_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hpair
  linarith

/-- Orthonormal basis expansion `X = ∑ c, (2 tr(T_c† X)) T_c` in `su(3)`. -/
theorem su3_eq_sum_traceBilinForm (X : LieAlgebra.Unitary.su (Fin 3)) :
    X = ∑ c : Fin 8, (2 * LieAlgebra.Unitary.traceBilinForm (Fin 3)
      (su3Gen c : Matrix (Fin 3) (Fin 3) ℂ) (X : Matrix (Fin 3) (Fin 3) ℂ)) • su3Gen c := by
  have hu : (X : Matrix (Fin 3) (Fin 3) ℂ) ∈ LieAlgebra.Unitary.u (Fin 3) :=
    LieAlgebra.Unitary.su_le_u (Fin 3) X.2
  have hmem := LieAlgebra.Unitary.mem_u_iff_entry.mp hu
  have hd0 := LieAlgebra.Unitary.diag_re_eq_zero_of_mem_u hu 0
  have hd1 := LieAlgebra.Unitary.diag_re_eq_zero_of_mem_u hu 1
  have hd2 := LieAlgebra.Unitary.diag_re_eq_zero_of_mem_u hu 2
  have htr : ((X : Matrix (Fin 3) (Fin 3) ℂ) 0 0).im +
      ((X : Matrix (Fin 3) (Fin 3) ℂ) 1 1).im +
      ((X : Matrix (Fin 3) (Fin 3) ℂ) 2 2).im = 0 := by
    have ht := congrArg Complex.im (LieAlgebra.Unitary.trace_eq_zero_of_mem_su X.2)
    simpa [Matrix.trace, Fin.sum_univ_three] using ht
  have h10 : (X : Matrix (Fin 3) (Fin 3) ℂ) 1 0 = -star ((X : Matrix (Fin 3) (Fin 3) ℂ) 0 1) := by
    simpa using congrArg Neg.neg (hmem 1 0).symm
  have h20 : (X : Matrix (Fin 3) (Fin 3) ℂ) 2 0 = -star ((X : Matrix (Fin 3) (Fin 3) ℂ) 0 2) := by
    simpa using congrArg Neg.neg (hmem 2 0).symm
  have h21 : (X : Matrix (Fin 3) (Fin 3) ℂ) 2 1 = -star ((X : Matrix (Fin 3) (Fin 3) ℂ) 1 2) := by
    simpa using congrArg Neg.neg (hmem 2 1).symm
  have hc0 := traceBilinForm_su3Gen_eq 0 X
  have hc1 := traceBilinForm_su3Gen_eq 1 X
  have hc2 := traceBilinForm_su3Gen_eq 2 X
  have hc3 := traceBilinForm_su3Gen_eq 3 X
  have hc4 := traceBilinForm_su3Gen_eq 4 X
  have hc5 := traceBilinForm_su3Gen_eq 5 X
  have hc6 := traceBilinForm_su3Gen_eq 6 X
  have hc7 := traceBilinForm_su3Gen_eq 7 X
  apply Subtype.ext
  rw [coe_sum_su3, Fin.sum_univ_eight, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
  simp only [coe_su3Gen_eq]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [su3Mat, Complex.real_smul, hd0, hd1, hd2, h10, h20, h21, div_eq_mul_inv] <;>
    ring_nf <;> simp <;> linarith [htr]

/-- A real linear combination of the `su(3)` generators vanishes iff every coefficient vanishes. -/
theorem su3Gen_combo_eq_zero_iff (c : Fin 8 → ℝ) :
    (∑ a : Fin 8, c a • su3Gen a) = 0 ↔ ∀ a, c a = 0 :=
  ⟨fun hc a ↦ Fintype.linearIndependent_iff.mp linearIndependent_su3Gen c hc a,
   fun hc ↦ by simp [hc]⟩

/-- Explicit 8-coordinate vanishing equivalence for `su3Gen 0..7`. -/
theorem su3_combo8_eq_zero_iff (c0 c1 c2 c3 c4 c5 c6 c7 : ℝ) :
    c0 • su3Gen 0 + c1 • su3Gen 1 + c2 • su3Gen 2 + c3 • su3Gen 3 +
        c4 • su3Gen 4 + c5 • su3Gen 5 + c6 • su3Gen 6 + c7 • su3Gen 7 = 0 ↔
      c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0 ∧ c5 = 0 ∧ c6 = 0 ∧ c7 = 0 := by
  have hsum : (∑ a : Fin 8, ![c0, c1, c2, c3, c4, c5, c6, c7] a • su3Gen a) =
      c0 • su3Gen 0 + c1 • su3Gen 1 + c2 • su3Gen 2 + c3 • su3Gen 3 +
        c4 • su3Gen 4 + c5 • su3Gen 5 + c6 • su3Gen 6 + c7 • su3Gen 7 := by
    simp [Fin.sum_univ_eight]
  rw [← hsum, su3Gen_combo_eq_zero_iff]
  constructor
  · intro h; exact ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ a; fin_cases a <;> assumption

/-- Coordinate-vanishing equivalence for the Cartan subalgebra `{T₃, T₈}` in `su(3)`. -/
theorem su3Cartan_combo_eq_zero_iff (c3 c8 : ℝ) :
    c3 • su3Gen 2 + c8 • su3Gen 7 = 0 ↔ c3 = 0 ∧ c8 = 0 := by
  simpa using su3_combo8_eq_zero_iff 0 0 c3 0 0 0 0 c8

/-! ### Explicit `su(3)` Lie brackets -/

private lemma su3_comm_helper {a b : Fin 8} {X : LieAlgebra.Unitary.su (Fin 3)}
    (h : su3Mat a * su3Mat b - su3Mat b * su3Mat a = (X : Matrix (Fin 3) (Fin 3) ℂ)) :
    ⁅su3Gen a, su3Gen b⁆ = X := by
  ext i j
  change ((su3Gen a : Matrix (Fin 3) (Fin 3) ℂ) * (su3Gen b : Matrix (Fin 3) (Fin 3) ℂ) -
    (su3Gen b : Matrix (Fin 3) (Fin 3) ℂ) * (su3Gen a : Matrix (Fin 3) (Fin 3) ℂ)) i j =
    (X : Matrix (Fin 3) (Fin 3) ℂ) i j
  rw [coe_su3Gen_eq, coe_su3Gen_eq, h]

private lemma su3_comm_zero_helper {a b : Fin 8}
    (h : su3Mat a * su3Mat b - su3Mat b * su3Mat a = 0) :
    ⁅su3Gen a, su3Gen b⁆ = 0 :=
  su3_comm_helper (X := 0) (by simpa using h)

/-! #### Cartan commuting relations -/

@[simp] theorem su3Gen_bracket_2_7 : ⁅su3Gen 2, su3Gen 7⁆ = 0 := by
  refine su3_comm_zero_helper ?_; ext i j; fin_cases i <;> fin_cases j <;> simp [su3Mat] <;> ring
@[simp] theorem su3Gen_bracket_7_2 : ⁅su3Gen 7, su3Gen 2⁆ = 0 := by
  rw [← lie_skew, su3Gen_bracket_2_7, neg_zero]

/-! #### Cartan–V-spin brackets -/

@[simp] theorem su3Gen_bracket_2_3 : ⁅su3Gen 2, su3Gen 3⁆ = (1 / 2 : ℝ) • su3Gen 4 := by
  refine su3_comm_helper ?_; ext i j; fin_cases i <;> fin_cases j <;>
    simp [coe_su3Gen_eq, su3Mat] <;> ring_nf <;> simp [Complex.I_sq] <;> norm_num
@[simp] theorem su3Gen_bracket_3_2 : ⁅su3Gen 3, su3Gen 2⁆ = -(1 / 2 : ℝ) • su3Gen 4 := by
  rw [← lie_skew, su3Gen_bracket_2_3, neg_smul]

@[simp] theorem su3Gen_bracket_2_4 : ⁅su3Gen 2, su3Gen 4⁆ = -(1 / 2 : ℝ) • su3Gen 3 := by
  refine su3_comm_helper ?_; ext i j; fin_cases i <;> fin_cases j <;>
    simp [coe_su3Gen_eq, su3Mat, Complex.real_smul]; ring
@[simp] theorem su3Gen_bracket_4_2 : ⁅su3Gen 4, su3Gen 2⁆ = (1 / 2 : ℝ) • su3Gen 3 := by
  rw [← lie_skew, su3Gen_bracket_2_4, neg_smul, neg_neg]

@[simp] theorem su3Gen_bracket_7_3 : ⁅su3Gen 7, su3Gen 3⁆ = (Real.sqrt 3 / 2) • su3Gen 4 := by
  refine su3_comm_helper ?_; ext i j; fin_cases i <;> fin_cases j <;>
    simp [coe_su3Gen_eq, su3Mat, Complex.real_smul, div_eq_mul_inv] <;>
    ring_nf <;> simp [inv_sqrt3_complex, Complex.I_sq] <;> ring
@[simp] theorem su3Gen_bracket_3_7 : ⁅su3Gen 3, su3Gen 7⁆ = -(Real.sqrt 3 / 2) • su3Gen 4 := by
  rw [← lie_skew, su3Gen_bracket_7_3, neg_smul]

@[simp] theorem su3Gen_bracket_7_4 : ⁅su3Gen 7, su3Gen 4⁆ = -(Real.sqrt 3 / 2) • su3Gen 3 := by
  refine su3_comm_helper ?_; ext i j; fin_cases i <;> fin_cases j <;>
    simp [coe_su3Gen_eq, su3Mat, Complex.real_smul, div_eq_mul_inv] <;>
    ring_nf <;> simp [inv_sqrt3_complex] <;> ring
@[simp] theorem su3Gen_bracket_4_7 : ⁅su3Gen 4, su3Gen 7⁆ = (Real.sqrt 3 / 2) • su3Gen 3 := by
  rw [← lie_skew, su3Gen_bracket_7_4, neg_smul, neg_neg]

/-! #### Cartan–U-spin brackets -/

@[simp] theorem su3Gen_bracket_2_5 : ⁅su3Gen 2, su3Gen 5⁆ = -(1 / 2 : ℝ) • su3Gen 6 := by
  refine su3_comm_helper ?_; ext i j; fin_cases i <;> fin_cases j <;>
    simp [coe_su3Gen_eq, su3Mat] <;> ring_nf <;> simp [Complex.I_sq] <;> norm_num
@[simp] theorem su3Gen_bracket_5_2 : ⁅su3Gen 5, su3Gen 2⁆ = (1 / 2 : ℝ) • su3Gen 6 := by
  rw [← lie_skew, su3Gen_bracket_2_5, neg_smul, neg_neg]

@[simp] theorem su3Gen_bracket_2_6 : ⁅su3Gen 2, su3Gen 6⁆ = (1 / 2 : ℝ) • su3Gen 5 := by
  refine su3_comm_helper ?_; ext i j; fin_cases i <;> fin_cases j <;>
    simp [coe_su3Gen_eq, su3Mat, Complex.real_smul]; ring
@[simp] theorem su3Gen_bracket_6_2 : ⁅su3Gen 6, su3Gen 2⁆ = -(1 / 2 : ℝ) • su3Gen 5 := by
  rw [← lie_skew, su3Gen_bracket_2_6, neg_smul]

@[simp] theorem su3Gen_bracket_7_5 : ⁅su3Gen 7, su3Gen 5⁆ = (Real.sqrt 3 / 2) • su3Gen 6 := by
  refine su3_comm_helper ?_; ext i j; fin_cases i <;> fin_cases j <;>
    simp [coe_su3Gen_eq, su3Mat, Complex.real_smul, div_eq_mul_inv] <;>
    ring_nf <;> simp [inv_sqrt3_complex, Complex.I_sq] <;> ring
@[simp] theorem su3Gen_bracket_5_7 : ⁅su3Gen 5, su3Gen 7⁆ = -(Real.sqrt 3 / 2) • su3Gen 6 := by
  rw [← lie_skew, su3Gen_bracket_7_5, neg_smul]

@[simp] theorem su3Gen_bracket_7_6 : ⁅su3Gen 7, su3Gen 6⁆ = -(Real.sqrt 3 / 2) • su3Gen 5 := by
  refine su3_comm_helper ?_; ext i j; fin_cases i <;> fin_cases j <;>
    simp [coe_su3Gen_eq, su3Mat, Complex.real_smul, div_eq_mul_inv] <;>
    ring_nf <;> simp [inv_sqrt3_complex] <;> ring
@[simp] theorem su3Gen_bracket_6_7 : ⁅su3Gen 6, su3Gen 7⁆ = (Real.sqrt 3 / 2) • su3Gen 5 := by
  rw [← lie_skew, su3Gen_bracket_7_6, neg_smul, neg_neg]

/-! #### V-spin and U-spin self-brackets -/

@[simp] theorem su3Gen_bracket_3_4 : ⁅su3Gen 3, su3Gen 4⁆ = su3YV := by
  refine su3_comm_helper ?_; ext i j; fin_cases i <;> fin_cases j <;>
    simp [su3YV_def, coe_su3Gen_eq, su3Mat, Complex.real_smul, div_eq_mul_inv] <;>
    ring_nf <;> simp [inv_sqrt3_complex] <;> ring_nf <;> simp [sqrt3_complex_sq] <;> ring
@[simp] theorem su3Gen_bracket_4_3 : ⁅su3Gen 4, su3Gen 3⁆ = -su3YV := by
  rw [← lie_skew, su3Gen_bracket_3_4]

@[simp] theorem su3Gen_bracket_5_6 : ⁅su3Gen 5, su3Gen 6⁆ = su3YU := by
  refine su3_comm_helper ?_; ext i j; fin_cases i <;> fin_cases j <;>
    simp [su3YU_def, coe_su3Gen_eq, su3Mat, Complex.real_smul, div_eq_mul_inv] <;>
    ring_nf <;> simp [inv_sqrt3_complex] <;> ring_nf <;> simp [sqrt3_complex_sq] <;> ring
@[simp] theorem su3Gen_bracket_6_5 : ⁅su3Gen 6, su3Gen 5⁆ = -su3YU := by
  rw [← lie_skew, su3Gen_bracket_5_6]

/-! #### V-spin / U-spin cross brackets into I-spin -/

@[simp] theorem su3Gen_bracket_3_5 : ⁅su3Gen 3, su3Gen 5⁆ = (1 / 2 : ℝ) • su3Gen 1 := by
  refine su3_comm_helper ?_; ext i j; fin_cases i <;> fin_cases j <;>
    simp [coe_su3Gen_eq, su3Mat] <;> ring_nf <;> simp [Complex.I_sq] <;> norm_num
@[simp] theorem su3Gen_bracket_5_3 : ⁅su3Gen 5, su3Gen 3⁆ = -(1 / 2 : ℝ) • su3Gen 1 := by
  rw [← lie_skew, su3Gen_bracket_3_5, neg_smul]

@[simp] theorem su3Gen_bracket_3_6 : ⁅su3Gen 3, su3Gen 6⁆ = (1 / 2 : ℝ) • su3Gen 0 := by
  refine su3_comm_helper ?_; ext i j; fin_cases i <;> fin_cases j <;>
    simp [coe_su3Gen_eq, su3Mat]; ring
@[simp] theorem su3Gen_bracket_6_3 : ⁅su3Gen 6, su3Gen 3⁆ = -(1 / 2 : ℝ) • su3Gen 0 := by
  rw [← lie_skew, su3Gen_bracket_3_6, neg_smul]

@[simp] theorem su3Gen_bracket_4_5 : ⁅su3Gen 4, su3Gen 5⁆ = -(1 / 2 : ℝ) • su3Gen 0 := by
  refine su3_comm_helper ?_; ext i j; fin_cases i <;> fin_cases j <;>
    simp [coe_su3Gen_eq, su3Mat]; ring
@[simp] theorem su3Gen_bracket_5_4 : ⁅su3Gen 5, su3Gen 4⁆ = (1 / 2 : ℝ) • su3Gen 0 := by
  rw [← lie_skew, su3Gen_bracket_4_5, neg_smul, neg_neg]

@[simp] theorem su3Gen_bracket_4_6 : ⁅su3Gen 4, su3Gen 6⁆ = (1 / 2 : ℝ) • su3Gen 1 := by
  refine su3_comm_helper ?_; ext i j; fin_cases i <;> fin_cases j <;>
    simp [coe_su3Gen_eq, su3Mat]
@[simp] theorem su3Gen_bracket_6_4 : ⁅su3Gen 6, su3Gen 4⁆ = -(1 / 2 : ℝ) • su3Gen 1 := by
  rw [← lie_skew, su3Gen_bracket_4_6, neg_smul]

/-! #### I-spin, Cartan, and `{T₁, T₂}` brackets with `{T₄, T₅, T₆, T₇}` -/

@[simp] theorem su3Gen_bracket_0_1 : ⁅su3Gen 0, su3Gen 1⁆ = su3Gen 2 := by
  refine su3_comm_helper ?_; ext i j; fin_cases i <;> fin_cases j <;>
    simp [coe_su3Gen_eq, su3Mat] <;> ring
@[simp] theorem su3Gen_bracket_1_0 : ⁅su3Gen 1, su3Gen 0⁆ = -su3Gen 2 := by
  rw [← lie_skew, su3Gen_bracket_0_1]

@[simp] theorem su3Gen_bracket_0_2 : ⁅su3Gen 0, su3Gen 2⁆ = -su3Gen 1 := by
  refine su3_comm_helper ?_; ext i j; fin_cases i <;> fin_cases j <;>
    simp [coe_su3Gen_eq, su3Mat] <;> ring_nf <;> simp [Complex.I_sq] <;> norm_num
@[simp] theorem su3Gen_bracket_2_0 : ⁅su3Gen 2, su3Gen 0⁆ = su3Gen 1 := by
  rw [← lie_skew, su3Gen_bracket_0_2, neg_neg]

@[simp] theorem su3Gen_bracket_1_2 : ⁅su3Gen 1, su3Gen 2⁆ = su3Gen 0 := by
  refine su3_comm_helper ?_; ext i j; fin_cases i <;> fin_cases j <;>
    simp [coe_su3Gen_eq, su3Mat] <;> ring
@[simp] theorem su3Gen_bracket_2_1 : ⁅su3Gen 2, su3Gen 1⁆ = -su3Gen 0 := by
  rw [← lie_skew, su3Gen_bracket_1_2]

@[simp] theorem su3Gen_bracket_0_7 : ⁅su3Gen 0, su3Gen 7⁆ = 0 := by
  refine su3_comm_zero_helper ?_; ext i j; fin_cases i <;> fin_cases j <;> simp [su3Mat] <;> ring
@[simp] theorem su3Gen_bracket_7_0 : ⁅su3Gen 7, su3Gen 0⁆ = 0 := by
  rw [← lie_skew, su3Gen_bracket_0_7, neg_zero]

@[simp] theorem su3Gen_bracket_1_7 : ⁅su3Gen 1, su3Gen 7⁆ = 0 := by
  refine su3_comm_zero_helper ?_; ext i j; fin_cases i <;> fin_cases j <;> simp [su3Mat] <;> ring
@[simp] theorem su3Gen_bracket_7_1 : ⁅su3Gen 7, su3Gen 1⁆ = 0 := by
  rw [← lie_skew, su3Gen_bracket_1_7, neg_zero]

@[simp] theorem su3Gen_bracket_0_3 : ⁅su3Gen 0, su3Gen 3⁆ = (1 / 2 : ℝ) • su3Gen 6 := by
  refine su3_comm_helper ?_; ext i j; fin_cases i <;> fin_cases j <;>
    simp [coe_su3Gen_eq, su3Mat] <;> ring_nf <;> simp [Complex.I_sq] <;> norm_num
@[simp] theorem su3Gen_bracket_3_0 : ⁅su3Gen 3, su3Gen 0⁆ = -(1 / 2 : ℝ) • su3Gen 6 := by
  rw [← lie_skew, su3Gen_bracket_0_3, neg_smul]

@[simp] theorem su3Gen_bracket_0_4 : ⁅su3Gen 0, su3Gen 4⁆ = -(1 / 2 : ℝ) • su3Gen 5 := by
  refine su3_comm_helper ?_; ext i j; fin_cases i <;> fin_cases j <;>
    simp [coe_su3Gen_eq, su3Mat]; ring
@[simp] theorem su3Gen_bracket_4_0 : ⁅su3Gen 4, su3Gen 0⁆ = (1 / 2 : ℝ) • su3Gen 5 := by
  rw [← lie_skew, su3Gen_bracket_0_4, neg_smul, neg_neg]

@[simp] theorem su3Gen_bracket_0_5 : ⁅su3Gen 0, su3Gen 5⁆ = (1 / 2 : ℝ) • su3Gen 4 := by
  refine su3_comm_helper ?_; ext i j; fin_cases i <;> fin_cases j <;>
    simp [coe_su3Gen_eq, su3Mat] <;> ring_nf <;> simp [Complex.I_sq] <;> norm_num
@[simp] theorem su3Gen_bracket_5_0 : ⁅su3Gen 5, su3Gen 0⁆ = -(1 / 2 : ℝ) • su3Gen 4 := by
  rw [← lie_skew, su3Gen_bracket_0_5, neg_smul]

@[simp] theorem su3Gen_bracket_0_6 : ⁅su3Gen 0, su3Gen 6⁆ = -(1 / 2 : ℝ) • su3Gen 3 := by
  refine su3_comm_helper ?_; ext i j; fin_cases i <;> fin_cases j <;>
    simp [coe_su3Gen_eq, su3Mat]; ring
@[simp] theorem su3Gen_bracket_6_0 : ⁅su3Gen 6, su3Gen 0⁆ = (1 / 2 : ℝ) • su3Gen 3 := by
  rw [← lie_skew, su3Gen_bracket_0_6, neg_smul, neg_neg]

@[simp] theorem su3Gen_bracket_1_3 : ⁅su3Gen 1, su3Gen 3⁆ = (1 / 2 : ℝ) • su3Gen 5 := by
  refine su3_comm_helper ?_; ext i j; fin_cases i <;> fin_cases j <;>
    simp [coe_su3Gen_eq, su3Mat]; ring
@[simp] theorem su3Gen_bracket_3_1 : ⁅su3Gen 3, su3Gen 1⁆ = -(1 / 2 : ℝ) • su3Gen 5 := by
  rw [← lie_skew, su3Gen_bracket_1_3, neg_smul]

@[simp] theorem su3Gen_bracket_1_4 : ⁅su3Gen 1, su3Gen 4⁆ = (1 / 2 : ℝ) • su3Gen 6 := by
  refine su3_comm_helper ?_; ext i j; fin_cases i <;> fin_cases j <;>
    simp [coe_su3Gen_eq, su3Mat]
@[simp] theorem su3Gen_bracket_4_1 : ⁅su3Gen 4, su3Gen 1⁆ = -(1 / 2 : ℝ) • su3Gen 6 := by
  rw [← lie_skew, su3Gen_bracket_1_4, neg_smul]

@[simp] theorem su3Gen_bracket_1_5 : ⁅su3Gen 1, su3Gen 5⁆ = -(1 / 2 : ℝ) • su3Gen 3 := by
  refine su3_comm_helper ?_; ext i j; fin_cases i <;> fin_cases j <;>
    simp [coe_su3Gen_eq, su3Mat]; ring
@[simp] theorem su3Gen_bracket_5_1 : ⁅su3Gen 5, su3Gen 1⁆ = (1 / 2 : ℝ) • su3Gen 3 := by
  rw [← lie_skew, su3Gen_bracket_1_5, neg_smul, neg_neg]

@[simp] theorem su3Gen_bracket_1_6 : ⁅su3Gen 1, su3Gen 6⁆ = -(1 / 2 : ℝ) • su3Gen 4 := by
  refine su3_comm_helper ?_; ext i j; fin_cases i <;> fin_cases j <;>
    simp [coe_su3Gen_eq, su3Mat]
@[simp] theorem su3Gen_bracket_6_1 : ⁅su3Gen 6, su3Gen 1⁆ = (1 / 2 : ℝ) • su3Gen 4 := by
  rw [← lie_skew, su3Gen_bracket_1_6, neg_smul, neg_neg]

/-! ### Structure constants and total antisymmetry -/

/-- Structure constants `f^{abc}` of `su(3)` defined via `2 tr(T_c† [T_a, T_b])`. -/
noncomputable def su3StructureConst (a b c : Fin 8) : ℝ :=
  2 * LieAlgebra.Unitary.traceBilinForm (Fin 3)
    (su3Gen c : Matrix (Fin 3) (Fin 3) ℂ)
    ((⁅su3Gen a, su3Gen b⁆ : LieAlgebra.Unitary.su (Fin 3)) : Matrix (Fin 3) (Fin 3) ℂ)

/-- Definitional formula for `su3StructureConst`. -/
theorem su3StructureConst_def (a b c : Fin 8) :
    su3StructureConst a b c =
      2 * LieAlgebra.Unitary.traceBilinForm (Fin 3)
        (su3Gen c : Matrix (Fin 3) (Fin 3) ℂ)
        ((⁅su3Gen a, su3Gen b⁆ : LieAlgebra.Unitary.su (Fin 3)) : Matrix (Fin 3) (Fin 3) ℂ) := by
  unfold su3StructureConst; rfl

/-- Bracket expansion `[T_a, T_b] = ∑_c f^{abc} T_c` in `su(3)`. -/
theorem su3Gen_bracket_eq_sum (a b : Fin 8) :
    ⁅su3Gen a, su3Gen b⁆ = ∑ c : Fin 8, su3StructureConst a b c • su3Gen c := by
  simp only [su3StructureConst_def]
  exact su3_eq_sum_traceBilinForm ⁅su3Gen a, su3Gen b⁆

/-- Skew-symmetry in the first two indices: `f^{bac} = -f^{abc}`. -/
theorem su3StructureConst_swap_left (a b c : Fin 8) :
    su3StructureConst b a c = -su3StructureConst a b c := by
  rw [su3StructureConst_def, su3StructureConst_def, ← lie_skew, NegMemClass.coe_neg, map_neg]
  ring

/-- Skew-symmetry in the last two indices: `f^{acb} = -f^{abc}`. -/
theorem su3StructureConst_swap_right (a b c : Fin 8) :
    su3StructureConst a c b = -su3StructureConst a b c := by
  rw [su3StructureConst_def, su3StructureConst_def,
    LieAlgebra.Unitary.traceBilinForm_comm (su3Gen b : Matrix (Fin 3) (Fin 3) ℂ),
    LieSubalgebra.coe_bracket]
  rw [LieAlgebra.Unitary.traceBilinForm_lie_left_of_mem_u
    (LieAlgebra.Unitary.su_le_u (Fin 3) (su3Gen a).2),
    ← LieSubalgebra.coe_bracket]
  ring

/-- Cyclic invariance of `su(3)` structure constants: `f^{bca} = f^{abc}`. -/
theorem su3StructureConst_cyclic (a b c : Fin 8) :
    su3StructureConst b c a = su3StructureConst a b c := by
  rw [su3StructureConst_swap_right b a c, su3StructureConst_swap_left a b c, neg_neg]

/-- Diagonal vanishing `f^{aac} = 0`. -/
@[simp]
theorem su3StructureConst_self_left (a c : Fin 8) : su3StructureConst a a c = 0 := by
  rw [su3StructureConst_def, lie_self, ZeroMemClass.coe_zero, map_zero, mul_zero]

/-- Diagonal vanishing `f^{abb} = 0`. -/
@[simp]
theorem su3StructureConst_self_right (a b : Fin 8) : su3StructureConst a b b = 0 := by
  have h := su3StructureConst_swap_right a b b
  linarith

/-- Explicit structure constant `f^{345} = 1 / 2` (`0`-based `(2, 3, 4)`). -/
@[simp]
theorem su3StructureConst_234 : su3StructureConst 2 3 4 = 1 / 2 := by
  rw [su3StructureConst_def, su3Gen_bracket_2_3, SetLike.val_smul, map_smul,
    traceBilinForm_su3Gen]
  norm_num

/-- Explicit structure constant `f^{354} = -(1 / 2)` (`0`-based `(2, 4, 3)`). -/
@[simp]
theorem su3StructureConst_243 : su3StructureConst 2 4 3 = -(1 / 2) := by
  rw [su3StructureConst_swap_right, su3StructureConst_234]

/-- Explicit structure constant `f^{845} = √3 / 2` (`0`-based `(7, 3, 4)`). -/
@[simp]
theorem su3StructureConst_734 : su3StructureConst 7 3 4 = Real.sqrt 3 / 2 := by
  rw [su3StructureConst_def, su3Gen_bracket_7_3, SetLike.val_smul, map_smul,
    traceBilinForm_su3Gen]
  simp only [smul_eq_mul, ↓reduceIte]; ring

/-- Explicit structure constant `f^{854} = -(√3 / 2)` (`0`-based `(7, 4, 3)`). -/
@[simp]
theorem su3StructureConst_743 : su3StructureConst 7 4 3 = -(Real.sqrt 3 / 2) := by
  rw [su3StructureConst_swap_right, su3StructureConst_734]

/-- Explicit structure constant `f^{453} = 1 / 2` (`0`-based `(3, 4, 2)`). -/
@[simp]
theorem su3StructureConst_342 : su3StructureConst 3 4 2 = 1 / 2 := by
  rw [su3StructureConst_cyclic, su3StructureConst_234]

/-- Explicit structure constant `f^{458} = √3 / 2` (`0`-based `(3, 4, 7)`). -/
@[simp]
theorem su3StructureConst_347 : su3StructureConst 3 4 7 = Real.sqrt 3 / 2 := by
  rw [su3StructureConst_cyclic, su3StructureConst_734]

/-- Explicit structure constant `f^{367} = -(1 / 2)` (`0`-based `(2, 5, 6)`). -/
@[simp]
theorem su3StructureConst_256 : su3StructureConst 2 5 6 = -(1 / 2) := by
  rw [su3StructureConst_def, su3Gen_bracket_2_5, SetLike.val_smul, map_smul,
    traceBilinForm_su3Gen]
  norm_num

/-- Explicit structure constant `f^{376} = 1 / 2` (`0`-based `(2, 6, 5)`). -/
@[simp]
theorem su3StructureConst_265 : su3StructureConst 2 6 5 = 1 / 2 := by
  rw [su3StructureConst_swap_right, su3StructureConst_256]; norm_num

/-- Explicit structure constant `f^{867} = √3 / 2` (`0`-based `(7, 5, 6)`). -/
@[simp]
theorem su3StructureConst_756 : su3StructureConst 7 5 6 = Real.sqrt 3 / 2 := by
  rw [su3StructureConst_def, su3Gen_bracket_7_5, SetLike.val_smul, map_smul,
    traceBilinForm_su3Gen]
  simp only [smul_eq_mul, ↓reduceIte]; ring

/-- Explicit structure constant `f^{876} = -(√3 / 2)` (`0`-based `(7, 6, 5)`). -/
@[simp]
theorem su3StructureConst_765 : su3StructureConst 7 6 5 = -(Real.sqrt 3 / 2) := by
  rw [su3StructureConst_swap_right, su3StructureConst_756]

/-- Explicit structure constant `f^{673} = -(1 / 2)` (`0`-based `(5, 6, 2)`). -/
@[simp]
theorem su3StructureConst_562 : su3StructureConst 5 6 2 = -(1 / 2) := by
  rw [su3StructureConst_cyclic, su3StructureConst_256]

/-- Explicit structure constant `f^{678} = √3 / 2` (`0`-based `(5, 6, 7)`). -/
@[simp]
theorem su3StructureConst_567 : su3StructureConst 5 6 7 = Real.sqrt 3 / 2 := by
  rw [su3StructureConst_cyclic, su3StructureConst_756]

end Papers.arxiv_2605_06379
