module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aida Abiad and Nichola Castriota, "Spectral and Additive Combinatorial Methods for Cycles and
Absorbing Sets in Lifted-Product Quantum LDPC Codes", arXiv:2607.13666 (v1),
https://arxiv.org/abs/2607.13666. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2607_13666/README.md. -/

public import Papers.arxiv_2607_13666.SpectralTrace

import PaperLib.Combinatorics.SimpleGraph.OddGirth
import Mathlib.Analysis.Complex.Norm

/-!
# Spectral Cycle Counting and Girth `6` of the `[[882, 24, d]]` QC-GHP Code

This module formalizes §4.2.2 of
`main.tex` (`arXiv:2607.13666v1`), proved under standard Lean
axioms. It diagonalizes the `7 × 7` Fourier evaluations `A(ω^j)` of the `[[882, 24, d]]` QC-GHP
protograph matrix, derives the closed-form `441`-term scalar trace sum `eq:882-trace`, verifies the
`k = 1` trace (`2646`) and `k = 2` girth test (`21168`, `eq:882-girth-test`) purely from character
orthogonality, and establishes unconditionally `cycleCount 4 = 0`, `egirth = 6`, and `girth = 6`.

## Main declarations

- `ghp882Mu`, `ghp882Mu_def`: closed-form eigenvalues
  `μ_{j, m} = ω^{27j} + ω^{-9m} + ω^{54j - 18m}`.
- `ghp882_spectral_trace`: exact `k`-th moment trace formula.
- `ghp882_spectral_trace_one`: `k = 1` consistency check (`tr(H_X H_Xᵀ) = 2646`).
- `ghp882_spectral_trace_two`: `k = 2` closed-form identity (`= 21168`).
- `ghp882_cycleCount_four`, `ghp882_six_le_egirth`, `ghp882_egirth_eq_six`, `ghp882_girth_eq_six`:
  unconditional `4`-cycle-freeness and exact girth `6`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2607.13666v1`):
- §4.2.2: `ghp882Mu`,
  `ghp882_spectral_trace`, `ghp882_spectral_trace_one`.
- §4.2.2: `ghp882_spectral_trace_two`,
  `ghp882_cycleCount_four`, `ghp882_six_le_egirth`, `ghp882_egirth_eq_six`, `ghp882_girth_eq_six`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2607_13666

open Finset SimpleGraph
open scoped Matrix ComplexOrder

section GHP882Spectral

/-- Closed-form eigenvalue `μ_{j, m} = ω^{27 j} + ω^{-9 m} + ω^{54 j - 18 m}` of `A(ω^j)` for the
`[[882, 24, d]]` QC-GHP code. -/
noncomputable def ghp882Mu (j : ZMod 63) (m : Fin 7) : ℂ :=
  (primRoot 63) ^ (27 * j.val) + (primRoot 63) ^ (-9 * (m.val : ℤ)) +
    (primRoot 63) ^ (54 * (j.val : ℤ) - 18 * (m.val : ℤ))

theorem ghp882Mu_def (j : ZMod 63) (m : Fin 7) :
    ghp882Mu j m = (primRoot 63) ^ (27 * j.val) + (primRoot 63) ^ (-9 * (m.val : ℤ)) +
      (primRoot 63) ^ (54 * (j.val : ℤ) - 18 * (m.val : ℤ)) := by rfl

private lemma primRoot_63_pow_9_eq_primRoot_7 : (primRoot 63) ^ 9 = primRoot 7 := by
  rw [primRoot_def, primRoot_def, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

private lemma primRoot_63_ne_zero : primRoot 63 ≠ 0 :=
  (isPrimitiveRoot_primRoot 63).ne_zero (by decide)

private lemma ofReal_norm_sq_eq_mul_star (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma fourierEvalMat_ghp882H1_eq_poly (j : ZMod 63) :
    fourierEvalMat ghp882H1 j =
      (primRoot 63) ^ (27 * j.val) • (1 : Matrix (Fin 7) (Fin 7) ℂ) +
        cyclicShift7 ℂ +
        (primRoot 63) ^ (54 * j.val) • (cyclicShift7 ℂ) ^ 2 := by
  have hS2 : ∀ a b : Fin 7, ((cyclicShift7 ℂ) ^ 2) a b =
      if (a.val + 7 - b.val) % 7 = 2 then 1 else 0 := by
    intro a b
    rw [sq, Matrix.mul_apply]
    simp only [cyclicShift7_apply]
    have hidx : (a.val + 7 - b.val) % 7 = 2 ↔
        ∃ m : Fin 7, (a.val + 7 - m.val) % 7 = 1 ∧ (m.val + 7 - b.val) % 7 = 1 := by
      revert a b; decide
    by_cases h2 : (a.val + 7 - b.val) % 7 = 2
    · simp only [h2, ↓reduceIte]
      obtain ⟨m, hm1, hm2⟩ := hidx.mp h2
      rw [Finset.sum_eq_single m]
      · simp [hm1, hm2]
      · intro m' _ hm'
        have hnot : ¬ ((a.val + 7 - m'.val) % 7 = 1 ∧ (m'.val + 7 - b.val) % 7 = 1) := by
          revert a b m m' hm1 hm2 hm'; decide
        by_cases ha : (a.val + 7 - m'.val) % 7 = 1
        · have hb : (m'.val + 7 - b.val) % 7 ≠ 1 := fun hb ↦ hnot ⟨ha, hb⟩
          simp [ha, hb]
        · simp [ha]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ m))
    · simp only [h2, ↓reduceIte]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases ha : (a.val + 7 - m.val) % 7 = 1
      · have hb : (m.val + 7 - b.val) % 7 ≠ 1 := fun hb ↦ h2 (hidx.mpr ⟨m, ha, hb⟩)
        simp [ha, hb]
      · simp [ha]
  have hik_all : ∀ a b : Fin 7,
      (a = b ∧ (a.val + 7 - b.val) % 7 ≠ 1 ∧ (a.val + 7 - b.val) % 7 ≠ 2) ∨
      (a ≠ b ∧ (a.val + 7 - b.val) % 7 = 1 ∧ (a.val + 7 - b.val) % 7 ≠ 2) ∨
      (a ≠ b ∧ (a.val + 7 - b.val) % 7 ≠ 1 ∧ (a.val + 7 - b.val) % 7 = 2) ∨
      (a ≠ b ∧ (a.val + 7 - b.val) % 7 ≠ 1 ∧ (a.val + 7 - b.val) % 7 ≠ 2) := by
    decide
  ext a b
  rw [fourierEvalMat_apply, ghp882H1_def, Matrix.of_apply, Matrix.add_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.smul_apply, hS2 a b, cyclicShift7_apply]
  have hv27 : (27 : ZMod 63).val = 27 := by decide
  have hv0 : (0 : ZMod 63).val = 0 := by decide
  have hv54 : (54 : ZMod 63).val = 54 := by decide
  rcases hik_all a b with ⟨rfl, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · simp [fourierEvalPoly_single_one, hv27, mul_comm]
  · simp [h0, h1, fourierEvalPoly_single_one, hv0]
  · simp [h0, h2, fourierEvalPoly_single_one, hv54, mul_comm]
  · simp [h0, h1, h2, fourierEvalPoly_zero]

private def fin7EquivZMod7 : Fin 7 ≃ ZMod 7 where
  toFun m := (m.val : ZMod 7)
  invFun x := ⟨x.val, x.val_lt⟩
  left_inv m := Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt m.isLt])
  right_inv x := by simp

private lemma conj_cyclicShift7_diag :
    (unitaryFourierMatrix 7)ᴴ *
        (cyclicShift7 ℂ).submatrix fin7EquivZMod7.symm fin7EquivZMod7.symm *
        unitaryFourierMatrix 7 =
      Matrix.diagonal (fun m : ZMod 7 ↦ (primRoot 63) ^ (-9 * (m.val : ℤ))) := by
  have hcirc : (cyclicShift7 ℂ).submatrix fin7EquivZMod7.symm fin7EquivZMod7.symm =
      (Matrix.circulant (fun s : ZMod 7 ↦ if s = -1 then (1 : ℂ) else 0))ᵀ := by
    ext x y
    rw [Matrix.submatrix_apply, cyclicShift7_apply, Matrix.transpose_apply, Matrix.circulant_apply]
    have hiff : (x.val + 7 - y.val) % 7 = 1 ↔ y - x = -1 := by revert x y; decide
    simp [fin7EquivZMod7, hiff]
  have hFsym : (unitaryFourierMatrix 7)ᵀ = unitaryFourierMatrix 7 := by
    ext x y
    simp only [Matrix.transpose_apply, unitaryFourierMatrix_apply, mul_comm x.val y.val]
  have hFhsym : ((unitaryFourierMatrix 7)ᴴ)ᵀ = (unitaryFourierMatrix 7)ᴴ := by
    ext x y
    simp only [Matrix.transpose_apply, Matrix.conjTranspose_apply, unitaryFourierMatrix_apply,
      mul_comm x.val y.val]
  have hdiag := congrArg Matrix.transpose
    (unitaryFourierMatrix_conj_circulant (ℓ := 7)
      (fun s : ZMod 7 ↦ if s = -1 then (1 : ℂ) else 0))
  simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, hFsym, hFhsym,
    ← Matrix.mul_assoc] at hdiag
  rw [hcirc, hdiag]
  congr 1; funext j
  rw [Finset.sum_eq_single (-1 : ZMod 7)]
  · have h6 : (-1 : ZMod 7).val = 6 := by decide
    simp only [↓reduceIte, one_mul, h6]
    have hpow : (primRoot 7) ^ (j.val * 6) = (primRoot 63) ^ (54 * j.val) := by
      rw [← primRoot_63_pow_9_eq_primRoot_7, ← pow_mul]
      congr 1; ring
    have h63 : (primRoot 63) ^ (63 : ℕ) = 1 := (isPrimitiveRoot_primRoot 63).pow_eq_one
    rw [hpow, ← zpow_natCast]
    have hexp : ((54 * j.val : ℕ) : ℤ) = -9 * (j.val : ℤ) + 63 * (j.val : ℤ) := by
      push_cast; ring
    have h63z : (primRoot 63) ^ ((63 : ℤ) * (j.val : ℤ)) = 1 := by
      rw [zpow_mul, show (63 : ℤ) = ((63 : ℕ) : ℤ) from rfl, zpow_natCast, zpow_natCast,
        h63, one_pow]
    rw [hexp, zpow_add₀ primRoot_63_ne_zero, h63z, mul_one]
  · intro s _ hs; simp [hs]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ (-1)))

/-- Exact spectral trace formula for the `[[882, 24, d]]` QC-GHP code as a `441`-term scalar sum
`∑ j : ZMod 63, ∑ m : Fin 7, (|μ_{j, m}|² + |b(ω^j)|²)^k`. -/
theorem ghp882_spectral_trace (k : ℕ) :
    ((toRealMatrix (qcGhpHX ghp882H1 ghp882B) *
        (toRealMatrix (qcGhpHX ghp882H1 ghp882B))ᵀ) ^ k).trace =
      ∑ j : ZMod 63, ∑ m : Fin 7,
        (‖ghp882Mu j m‖ ^ 2 + ‖fourierEvalPoly ghp882B j‖ ^ 2) ^ k := by
  rw [qcGhp_spectral_trace ghp882H1 ghp882B k]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let U : Matrix (ZMod 7) (ZMod 7) ℂ := unitaryFourierMatrix 7
  let S7 : Matrix (ZMod 7) (ZMod 7) ℂ :=
    (cyclicShift7 ℂ).submatrix fin7EquivZMod7.symm fin7EquivZMod7.symm
  let A7 : Matrix (ZMod 7) (ZMod 7) ℂ :=
    (fourierEvalMat ghp882H1 j).submatrix fin7EquivZMod7.symm fin7EquivZMod7.symm
  let M7 : Matrix (ZMod 7) (ZMod 7) ℂ :=
    (qcGhpFourierGram ghp882H1 ghp882B j).submatrix fin7EquivZMod7.symm fin7EquivZMod7.symm
  have hS7_sq : ((cyclicShift7 ℂ) ^ 2).submatrix fin7EquivZMod7.symm fin7EquivZMod7.symm =
      S7 ^ 2 := by
    ext x y
    simp only [S7, sq, Matrix.submatrix_apply, Matrix.mul_apply]
    exact (Equiv.sum_comp fin7EquivZMod7.symm _).symm
  have hA7_poly : A7 = (primRoot 63) ^ (27 * j.val) • (1 : Matrix (ZMod 7) (ZMod 7) ℂ) +
      S7 + (primRoot 63) ^ (54 * j.val) • S7 ^ 2 := by
    ext x y
    simp only [A7, Matrix.submatrix_apply, fourierEvalMat_ghp882H1_eq_poly, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, ← hS7_sq, S7]
    simp [Matrix.one_apply, fin7EquivZMod7.symm.injective.eq_iff]
  have hU_mul : U * Uᴴ = 1 := unitaryFourierMatrix_mul_conjTranspose 7
  have hmul_U : Uᴴ * U = 1 := conjTranspose_mul_unitaryFourierMatrix 7
  have hS7_diag : Uᴴ * S7 * U =
      Matrix.diagonal (fun m : ZMod 7 ↦ (primRoot 63) ^ (-9 * (m.val : ℤ))) :=
    conj_cyclicShift7_diag
  have hS7_sq_diag : Uᴴ * S7 ^ 2 * U =
      Matrix.diagonal (fun m : ZMod 7 ↦ (primRoot 63) ^ (-18 * (m.val : ℤ))) := by
    have hpow : Uᴴ * S7 ^ 2 * U = (Uᴴ * S7 * U) * (Uᴴ * S7 * U) := by
      calc
        Uᴴ * S7 ^ 2 * U = Uᴴ * (S7 * (U * Uᴴ) * S7) * U := by
          rw [hU_mul, Matrix.mul_one, sq]
        _ = (Uᴴ * S7 * U) * (Uᴴ * S7 * U) := by simp only [Matrix.mul_assoc]
    rw [hpow, hS7_diag, Matrix.diagonal_mul_diagonal]
    congr 1; funext m
    rw [← zpow_add₀ primRoot_63_ne_zero]
    congr 1; ring
  have hA7_diag : Uᴴ * A7 * U =
      Matrix.diagonal (fun m : ZMod 7 ↦ ghp882Mu j (fin7EquivZMod7.symm m)) := by
    rw [hA7_poly, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hmul_U,
      Matrix.mul_smul, Matrix.smul_mul, hS7_diag, hS7_sq_diag]
    ext m₁ m₂
    by_cases hm : m₁ = m₂
    · subst hm
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq,
        smul_eq_mul, mul_one, ghp882Mu_def]
      have hval : (fin7EquivZMod7.symm m₁).val = m₁.val := rfl
      rw [hval]
      congr 1
      rw [← zpow_natCast, ← zpow_add₀ primRoot_63_ne_zero]
      push_cast; ring_nf
    · simp [hm]
  have hM7_eq : M7 = A7 * A7ᴴ +
      ((‖fourierEvalPoly ghp882B j‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (ZMod 7) (ZMod 7) ℂ) := by
    ext x y
    simp only [M7, qcGhpFourierGram_def, Matrix.submatrix_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply, A7]
    have hsum : (∑ k : Fin 7, fourierEvalMat ghp882H1 j (fin7EquivZMod7.symm x) k *
          star (fourierEvalMat ghp882H1 j (fin7EquivZMod7.symm y) k)) =
        ∑ k : ZMod 7, fourierEvalMat ghp882H1 j (fin7EquivZMod7.symm x) (fin7EquivZMod7.symm k) *
          star (fourierEvalMat ghp882H1 j (fin7EquivZMod7.symm y) (fin7EquivZMod7.symm k)) :=
      (Equiv.sum_comp fin7EquivZMod7.symm _).symm
    rw [hsum]
    simp [Matrix.one_apply, fin7EquivZMod7.symm.injective.eq_iff]
  have hM7_diag : Uᴴ * M7 * U = Matrix.diagonal (fun m : ZMod 7 ↦
      ((‖ghp882Mu j (fin7EquivZMod7.symm m)‖ ^ 2 +
        ‖fourierEvalPoly ghp882B j‖ ^ 2 : ℝ) : ℂ)) := by
    rw [hM7_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hmul_U]
    have hAA : Uᴴ * (A7 * A7ᴴ) * U = (Uᴴ * A7 * U) * (Uᴴ * A7 * U)ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc
        Uᴴ * (A7 * A7ᴴ) * U = Uᴴ * A7 * (U * Uᴴ) * A7ᴴ * U := by
          rw [hU_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (Uᴴ * A7 * U) * (Uᴴ * (A7ᴴ * U)) := by simp only [Matrix.mul_assoc]
    rw [hAA, hA7_diag, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext m₁ m₂
    by_cases hm : m₁ = m₂
    · subst hm
      simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one, Pi.star_apply]
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_add,
        Complex.ofReal_pow, Complex.ofReal_pow]
    · simp [hm]
  have hM7_pow : (qcGhpFourierGram ghp882H1 ghp882B j ^ k).trace = (M7 ^ k).trace := by
    have hsub_pow : ∀ n : ℕ,
        (qcGhpFourierGram ghp882H1 ghp882B j ^ n).submatrix fin7EquivZMod7.symm
          fin7EquivZMod7.symm = M7 ^ n := by
      intro n
      induction n with
      | zero => ext x y; simp [Matrix.one_apply, fin7EquivZMod7.symm.injective.eq_iff]
      | succ n ih =>
        rw [pow_succ, pow_succ, ← ih]
        ext x y
        simp only [M7, Matrix.submatrix_apply, Matrix.mul_apply]
        exact (Equiv.sum_comp fin7EquivZMod7.symm _).symm
    rw [← hsub_pow k, Matrix.trace, Matrix.trace]
    exact (Equiv.sum_comp fin7EquivZMod7.symm
      (fun a ↦ (qcGhpFourierGram ghp882H1 ghp882B j ^ k) a a)).symm
  have hM7_conj_pow : ∀ n : ℕ, Uᴴ * M7 ^ n * U =
      Matrix.diagonal (fun m : ZMod 7 ↦
        (((‖ghp882Mu j (fin7EquivZMod7.symm m)‖ ^ 2 +
          ‖fourierEvalPoly ghp882B j‖ ^ 2 : ℝ) ^ n : ℝ) : ℂ)) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, Matrix.mul_one, hmul_U]
      ext x y
      by_cases h : x = y
      · subst h; simp
      · simp [h]
    | succ n ih =>
      rw [pow_succ]
      have hmul' : Uᴴ * (M7 ^ n * M7) * U = (Uᴴ * M7 ^ n * U) * (Uᴴ * M7 * U) := by
        calc
          Uᴴ * (M7 ^ n * M7) * U = Uᴴ * M7 ^ n * (U * Uᴴ) * M7 * U := by
            rw [hU_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (Uᴴ * M7 ^ n * U) * (Uᴴ * M7 * U) := by simp only [Matrix.mul_assoc]
      rw [hmul', ih, hM7_diag, Matrix.diagonal_mul_diagonal]
      congr 1; funext m
      rw [← Complex.ofReal_mul, ← pow_succ]
  have htr_M7 : (M7 ^ k).trace =
      ((∑ m : Fin 7, (‖ghp882Mu j m‖ ^ 2 + ‖fourierEvalPoly ghp882B j‖ ^ 2) ^ k : ℝ) : ℂ) := by
    calc
      (M7 ^ k).trace = (U * (Uᴴ * M7 ^ k)).trace := by
        rw [← Matrix.mul_assoc, hU_mul, Matrix.one_mul]
      _ = (Uᴴ * M7 ^ k * U).trace := by rw [Matrix.trace_mul_comm]
      _ = ∑ m : ZMod 7, (((‖ghp882Mu j (fin7EquivZMod7.symm m)‖ ^ 2 +
            ‖fourierEvalPoly ghp882B j‖ ^ 2 : ℝ) ^ k : ℝ) : ℂ) := by
        rw [hM7_conj_pow k, Matrix.trace_diagonal]
      _ = ((∑ m : Fin 7, (‖ghp882Mu j m‖ ^ 2 + ‖fourierEvalPoly ghp882B j‖ ^ 2) ^ k : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        exact Equiv.sum_comp fin7EquivZMod7.symm
          (fun m : Fin 7 ↦ (((‖ghp882Mu j m‖ ^ 2 +
            ‖fourierEvalPoly ghp882B j‖ ^ 2 : ℝ) ^ k : ℝ) : ℂ))
  rw [hM7_pow, htr_M7]
  exact Complex.ofReal_re _

private def ghp882Exp (a : Fin 3) : ℤ :=
  match a with
  | ⟨0, _⟩ => 27
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 54

private lemma ghp882Mu_eq_sum_fin3 (j : ZMod 63) (m : Fin 7) :
    ghp882Mu j m =
      ∑ a : Fin 3,
        (primRoot 63) ^ (ghp882Exp a * (j.val : ℤ) - 9 * (a.val : ℤ) * (m.val : ℤ)) := by
  rw [ghp882Mu_def, Fin.sum_univ_three]
  have h0 : ghp882Exp 0 = 27 := rfl
  have h1 : ghp882Exp 1 = 0 := rfl
  have h2 : ghp882Exp 2 = 54 := rfl
  rw [h0, h1, h2]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    zero_mul, sub_zero, mul_zero, zero_sub]
  have hp1 : (primRoot 63) ^ (27 * j.val) = (primRoot 63) ^ ((27 : ℤ) * (j.val : ℤ)) := by
    rw [← zpow_natCast]; push_cast; rfl
  have hp2 : (primRoot 63) ^ (-9 * (m.val : ℤ)) = (primRoot 63) ^ (-(9 * 1 * (m.val : ℤ))) := by
    ring_nf
  have hp3 : (primRoot 63) ^ (54 * (j.val : ℤ) - 18 * (m.val : ℤ)) =
      (primRoot 63) ^ ((54 : ℤ) * (j.val : ℤ) - 9 * 2 * (m.val : ℤ)) := by
    ring_nf
  rw [hp1, hp2, hp3]

private lemma norm_sq_ghp882Mu_expand (j : ZMod 63) (m : Fin 7) :
    ((‖ghp882Mu j m‖ ^ 2 : ℝ) : ℂ) =
      ∑ a : Fin 3, ∑ b : Fin 3,
        (primRoot 63) ^ ((ghp882Exp a - ghp882Exp b) * (j.val : ℤ)) *
          (primRoot 7) ^ (((b.val : ℤ) - (a.val : ℤ)) * (m.val : ℤ)) := by
  rw [ofReal_norm_sq_eq_mul_star, ghp882Mu_eq_sum_fin3, star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hst : star ((primRoot 63) ^ (ghp882Exp b * (j.val : ℤ) - 9 * (b.val : ℤ) * (m.val : ℤ))) =
      (primRoot 63) ^ (-(ghp882Exp b * (j.val : ℤ) - 9 * (b.val : ℤ) * (m.val : ℤ))) := by
    rw [Complex.star_def,
      ← Complex.inv_eq_conj (by rw [norm_zpow, norm_primRoot 63, one_zpow]), zpow_neg]
  rw [hst, ← zpow_add₀ primRoot_63_ne_zero, ← primRoot_63_pow_9_eq_primRoot_7,
    ← zpow_natCast (primRoot 63) 9, ← zpow_mul, ← zpow_add₀ primRoot_63_ne_zero]
  congr 1; ring

private lemma sum_norm_sq_ghp882Mu_eq (j : ZMod 63) :
    ∑ m : Fin 7, ‖ghp882Mu j m‖ ^ 2 = 21 := by
  have hcomplex : ((∑ m : Fin 7, ‖ghp882Mu j m‖ ^ 2 : ℝ) : ℂ) = 21 := by
    rw [Complex.ofReal_sum]
    simp_rw [norm_sq_ghp882Mu_expand]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext a
      rw [Finset.sum_comm]
    have hinner : ∀ a b : Fin 3,
        ∑ m : Fin 7, (primRoot 63) ^ ((ghp882Exp a - ghp882Exp b) * (j.val : ℤ)) *
            (primRoot 7) ^ (((b.val : ℤ) - (a.val : ℤ)) * (m.val : ℤ)) =
          if a = b then 7 else 0 := fun a b ↦ by
      rw [← Finset.mul_sum]
      have hmsum : ∑ m : Fin 7, (primRoot 7) ^ (((b.val : ℤ) - (a.val : ℤ)) * (m.val : ℤ)) =
          if a = b then (7 : ℂ) else 0 := by
        have hre : (∑ m : Fin 7, (primRoot 7) ^ (((b.val : ℤ) - (a.val : ℤ)) * (m.val : ℤ))) =
            ∑ x : ZMod 7,
              (primRoot 7) ^ (x.val * (((b.val : ℤ) - (a.val : ℤ) : ℤ) : ZMod 7).val) := by
          refine (Equiv.sum_comp fin7EquivZMod7.symm _).symm.trans ?_
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [primRoot_zpow_eq_pow_intCast 7, ← primRoot_pow_mul_zmod 7]
          congr 2
          have hval : (fin7EquivZMod7.symm x).val = x.val := rfl
          rw [hval]
          push_cast
          simp [mul_comm]
        rw [hre, sum_primRoot_mul_eq_ite 7]
        have hiff : ((((b.val : ℤ) - (a.val : ℤ) : ℤ) : ZMod 7) = 0) ↔ a = b := by
          fin_cases a <;> fin_cases b <;> decide
        rw [if_congr hiff rfl rfl]
        norm_num
      rw [hmsum]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    simp_rw [hinner]
    norm_num [Fin.sum_univ_three]
  exact Complex.ofReal_injective hcomplex

private lemma norm_sq_ghp882B_expand (j : ZMod 63) :
    ((‖fourierEvalPoly ghp882B j‖ ^ 2 : ℝ) : ℂ) =
      ∑ s ∈ ({0, 1, 6} : Finset (ZMod 63)), ∑ t ∈ ({0, 1, 6} : Finset (ZMod 63)),
        (primRoot 63) ^ (j.val * (s - t).val) := by
  rw [ofReal_norm_sq_eq_mul_star, ghp882B_def, fourierEvalPoly_gbPoly, star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hF := isAbelianFourierMatrix_cyclicFourierMatrix_primRoot 63
  simpa [Matrix.cyclicFourierMatrix_apply] using (hF.map_sub_right j s t).symm

private lemma sum_norm_sq_ghp882B_eq :
    ∑ j : ZMod 63, ‖fourierEvalPoly ghp882B j‖ ^ 2 = 189 := by
  have hcomplex : ((∑ j : ZMod 63, ‖fourierEvalPoly ghp882B j‖ ^ 2 : ℝ) : ℂ) = 189 := by
    rw [Complex.ofReal_sum]
    simp_rw [norm_sq_ghp882B_expand]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext s
      rw [Finset.sum_comm]
    simp_rw [sum_primRoot_mul_eq_ite 63, sub_eq_zero]
    have hcnt : ∑ s ∈ ({0, 1, 6} : Finset (ZMod 63)),
        ∑ t ∈ ({0, 1, 6} : Finset (ZMod 63)), (if s = t then (63 : ℂ) else 0) = 189 := by
      have hinner : ∀ s ∈ ({0, 1, 6} : Finset (ZMod 63)),
          ∑ t ∈ ({0, 1, 6} : Finset (ZMod 63)), (if s = t then (63 : ℂ) else 0) = 63 :=
        fun s hs ↦ by rw [Finset.sum_ite_eq]; simp [hs]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
      have hcard : ({0, 1, 6} : Finset (ZMod 63)).card = 3 := by decide
      rw [hcard]; norm_num
    exact hcnt
  exact Complex.ofReal_injective hcomplex

/-- First-moment spectral trace identity (`k = 1`) for the `[[882, 24, d]]` QC-GHP code:
`tr(H_X H_Xᵀ) = ∑ j, ∑ m, (|μ_{j, m}|² + |b(ω^j)|²) = 2646`. -/
theorem ghp882_spectral_trace_one :
    ((toRealMatrix (qcGhpHX ghp882H1 ghp882B) *
        (toRealMatrix (qcGhpHX ghp882H1 ghp882B))ᵀ) ^ 1).trace = 2646 := by
  rw [ghp882_spectral_trace 1]
  simp only [pow_one, Finset.sum_add_distrib, sum_norm_sq_ghp882Mu_eq, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum,
    sum_norm_sq_ghp882B_eq]
  norm_num

private lemma sum_norm_pow_four_ghp882B_eq :
    ∑ j : ZMod 63, ‖fourierEvalPoly ghp882B j‖ ^ 4 = 945 := by
  have hcomplex : ((∑ j : ZMod 63, ‖fourierEvalPoly ghp882B j‖ ^ 4 : ℝ) : ℂ) = 945 := by
    rw [Complex.ofReal_sum]
    let S : Finset (ZMod 63) := {0, 1, 6}
    have hfour : ∀ j : ZMod 63, ((‖fourierEvalPoly ghp882B j‖ ^ 4 : ℝ) : ℂ) =
        ∑ s₁ ∈ S, ∑ t₁ ∈ S, ∑ s₂ ∈ S, ∑ t₂ ∈ S,
          (primRoot 63) ^ (j.val * (s₁ - t₁ + (s₂ - t₂)).val) := fun j ↦ by
      have h4 : ((‖fourierEvalPoly ghp882B j‖ ^ 4 : ℝ) : ℂ) =
          ((‖fourierEvalPoly ghp882B j‖ ^ 2 : ℝ) : ℂ) *
            ((‖fourierEvalPoly ghp882B j‖ ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]; congr 1; ring
      rw [h4, norm_sq_ghp882B_expand j]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr rfl fun t₁ _ ↦
        Finset.sum_congr rfl fun s₂ _ ↦ Finset.sum_congr rfl fun t₂ _ ↦ ?_
      have hF := isAbelianFourierMatrix_cyclicFourierMatrix_primRoot 63
      simpa [Matrix.cyclicFourierMatrix_apply] using
        (hF.map_add_right j (s₁ - t₁) (s₂ - t₂)).symm
    simp_rw [hfour]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext s₁
      rw [Finset.sum_comm]
      arg 2; ext t₁
      rw [Finset.sum_comm]
      arg 2; ext s₂
      rw [Finset.sum_comm]
    simp_rw [sum_primRoot_mul_eq_ite 63]
    have hnat : ∑ s₁ ∈ S, ∑ t₁ ∈ S, ∑ s₂ ∈ S, ∑ t₂ ∈ S,
        (if s₁ - t₁ + (s₂ - t₂) = 0 then (63 : ℕ) else 0) = 945 := by
      decide
    have hcast : ((∑ s₁ ∈ S, ∑ t₁ ∈ S, ∑ s₂ ∈ S, ∑ t₂ ∈ S,
        (if s₁ - t₁ + (s₂ - t₂) = 0 then (63 : ℕ) else 0) : ℕ) : ℂ) =
      ∑ s₁ ∈ S, ∑ t₁ ∈ S, ∑ s₂ ∈ S, ∑ t₂ ∈ S,
        (if s₁ - t₁ + (s₂ - t₂) = 0 then ((63 : ℕ) : ℂ) else 0) := by
      push_cast; simp
    rw [← hcast, hnat]; norm_num
  exact Complex.ofReal_injective hcomplex

private lemma sum_norm_pow_four_ghp882Mu_eq :
    ∑ j : ZMod 63, ∑ m : Fin 7, ‖ghp882Mu j m‖ ^ 4 = 6615 := by
  have hcomplex : ((∑ j : ZMod 63, ∑ m : Fin 7, ‖ghp882Mu j m‖ ^ 4 : ℝ) : ℂ) = 6615 := by
    rw [Complex.ofReal_sum]
    simp_rw [Complex.ofReal_sum]
    have hfour : ∀ (j : ZMod 63) (m : Fin 7), ((‖ghp882Mu j m‖ ^ 4 : ℝ) : ℂ) =
        ∑ a₁ : Fin 3, ∑ b₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₂ : Fin 3,
          (primRoot 63) ^
            (j.val * (((ghp882Exp a₁ - ghp882Exp b₁ + (ghp882Exp a₂ - ghp882Exp b₂) : ℤ) :
              ZMod 63)).val) *
          (primRoot 7) ^
            ((fin7EquivZMod7 m).val * (((((b₁.val : ℤ) - (a₁.val : ℤ)) +
              ((b₂.val : ℤ) - (a₂.val : ℤ)) : ℤ) : ZMod 7)).val) := fun j m ↦ by
      have h4 : ((‖ghp882Mu j m‖ ^ 4 : ℝ) : ℂ) =
          ((‖ghp882Mu j m‖ ^ 2 : ℝ) : ℂ) * ((‖ghp882Mu j m‖ ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]; congr 1; ring
      rw [h4, norm_sq_ghp882Mu_expand j m]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦
        Finset.sum_congr rfl fun a₂ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
      have h7ne : primRoot 7 ≠ 0 := (isPrimitiveRoot_primRoot 7).ne_zero (by decide)
      calc
        ((primRoot 63) ^ ((ghp882Exp a₁ - ghp882Exp b₁) * (j.val : ℤ)) *
            (primRoot 7) ^ (((b₁.val : ℤ) - (a₁.val : ℤ)) * (m.val : ℤ))) *
          ((primRoot 63) ^ ((ghp882Exp a₂ - ghp882Exp b₂) * (j.val : ℤ)) *
            (primRoot 7) ^ (((b₂.val : ℤ) - (a₂.val : ℤ)) * (m.val : ℤ)))
            = (primRoot 63) ^
                ((ghp882Exp a₁ - ghp882Exp b₁ + (ghp882Exp a₂ - ghp882Exp b₂)) * (j.val : ℤ)) *
              (primRoot 7) ^
                ((((b₁.val : ℤ) - (a₁.val : ℤ)) + ((b₂.val : ℤ) - (a₂.val : ℤ))) *
                  (m.val : ℤ)) := by
              rw [mul_mul_mul_comm, ← zpow_add₀ primRoot_63_ne_zero, ← zpow_add₀ h7ne]
              congr 2 <;> ring
        _ = (primRoot 63) ^
              (j.val * (((ghp882Exp a₁ - ghp882Exp b₁ + (ghp882Exp a₂ - ghp882Exp b₂) : ℤ) :
                ZMod 63)).val) *
            (primRoot 7) ^
              ((fin7EquivZMod7 m).val * (((((b₁.val : ℤ) - (a₁.val : ℤ)) +
                ((b₂.val : ℤ) - (a₂.val : ℤ)) : ℤ) : ZMod 7)).val) := by
          rw [primRoot_zpow_eq_pow_intCast 63, primRoot_zpow_eq_pow_intCast 7,
            ← primRoot_pow_mul_zmod 63, ← primRoot_pow_mul_zmod 7]
          congr 3
          · push_cast; simp [mul_comm]
          · push_cast
            have hm : (m.val : ZMod 7) = fin7EquivZMod7 m := rfl
            rw [hm, mul_comm]
    simp_rw [hfour]
    have hswap : (∑ j : ZMod 63, ∑ m : Fin 7,
        ∑ a₁ : Fin 3, ∑ b₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₂ : Fin 3,
          (primRoot 63) ^
            (j.val * (((ghp882Exp a₁ - ghp882Exp b₁ + (ghp882Exp a₂ - ghp882Exp b₂) : ℤ) :
              ZMod 63)).val) *
          (primRoot 7) ^
            ((fin7EquivZMod7 m).val * (((((b₁.val : ℤ) - (a₁.val : ℤ)) +
              ((b₂.val : ℤ) - (a₂.val : ℤ)) : ℤ) : ZMod 7)).val)) =
      ∑ a₁ : Fin 3, ∑ b₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₂ : Fin 3,
        (∑ j : ZMod 63, (primRoot 63) ^
          (j.val * (((ghp882Exp a₁ - ghp882Exp b₁ + (ghp882Exp a₂ - ghp882Exp b₂) : ℤ) :
            ZMod 63)).val)) *
        (∑ m : Fin 7, (primRoot 7) ^
          ((fin7EquivZMod7 m).val * (((((b₁.val : ℤ) - (a₁.val : ℤ)) +
            ((b₂.val : ℤ) - (a₂.val : ℤ)) : ℤ) : ZMod 7)).val)) := by
      have hcomm1 : ∀ f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ZMod 63 → Fin 7 → ℂ,
          (∑ j : ZMod 63, ∑ m : Fin 7,
            ∑ a₁ : Fin 3, ∑ b₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₂ : Fin 3, f a₁ b₁ a₂ b₂ j m) =
          ∑ a₁ : Fin 3, ∑ b₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₂ : Fin 3,
            ∑ j : ZMod 63, ∑ m : Fin 7, f a₁ b₁ a₂ b₂ j m := by
        intro f
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
        conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
        conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
        conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b₂ _ ↦ Finset.sum_comm
      rw [hcomm1]
      refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦
        Finset.sum_congr rfl fun a₂ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hswap]
    have hmsum : ∀ d : ZMod 7, ∑ m : Fin 7, (primRoot 7) ^ ((fin7EquivZMod7 m).val * d.val) =
        if d = 0 then ((7 : ℕ) : ℂ) else 0 := fun d ↦ by
      have heq : (∑ m : Fin 7, (primRoot 7) ^ ((fin7EquivZMod7 m).val * d.val)) =
          ∑ x : ZMod 7, (primRoot 7) ^ (x.val * d.val) :=
        Equiv.sum_comp fin7EquivZMod7 (fun x : ZMod 7 ↦ (primRoot 7) ^ (x.val * d.val))
      rw [heq, sum_primRoot_mul_eq_ite 7]
    simp_rw [sum_primRoot_mul_eq_ite 63, hmsum]
    have hnat : ∑ a₁ : Fin 3, ∑ b₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₂ : Fin 3,
        (if (((ghp882Exp a₁ - ghp882Exp b₁ + (ghp882Exp a₂ - ghp882Exp b₂) : ℤ) : ZMod 63)) = 0
          then (63 : ℕ) else 0) *
        (if (((((b₁.val : ℤ) - (a₁.val : ℤ)) +
            ((b₂.val : ℤ) - (a₂.val : ℤ)) : ℤ) : ZMod 7)) = 0
          then (7 : ℕ) else 0) = 6615 := by
      decide
    have hcast : ((∑ a₁ : Fin 3, ∑ b₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₂ : Fin 3,
        (if (((ghp882Exp a₁ - ghp882Exp b₁ + (ghp882Exp a₂ - ghp882Exp b₂) : ℤ) : ZMod 63)) = 0
          then (63 : ℕ) else 0) *
        (if (((((b₁.val : ℤ) - (a₁.val : ℤ)) +
            ((b₂.val : ℤ) - (a₂.val : ℤ)) : ℤ) : ZMod 7)) = 0
          then (7 : ℕ) else 0) : ℕ) : ℂ) =
      ∑ a₁ : Fin 3, ∑ b₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₂ : Fin 3,
        (if (((ghp882Exp a₁ - ghp882Exp b₁ + (ghp882Exp a₂ - ghp882Exp b₂) : ℤ) : ZMod 63)) = 0
          then ((63 : ℕ) : ℂ) else 0) *
        (if (((((b₁.val : ℤ) - (a₁.val : ℤ)) +
            ((b₂.val : ℤ) - (a₂.val : ℤ)) : ℤ) : ZMod 7)) = 0
          then ((7 : ℕ) : ℂ) else 0) := by
      push_cast; simp
    rw [← hcast, hnat]; norm_num
  exact Complex.ofReal_injective hcomplex

/-- Second-moment spectral sum `∑ j, ∑ m, (|μ_{j, m}|² + |b(ω^j)|²)² = 21168` for the
`[[882, 24, d]]` QC-GHP code, proved from character orthogonality. -/
theorem ghp882_spectral_trace_two :
    ∑ j : ZMod 63, ∑ m : Fin 7,
      (‖ghp882Mu j m‖ ^ 2 + ‖fourierEvalPoly ghp882B j‖ ^ 2) ^ 2 = 21168 := by
  have hexp : ∀ (j : ZMod 63) (m : Fin 7),
      (‖ghp882Mu j m‖ ^ 2 + ‖fourierEvalPoly ghp882B j‖ ^ 2) ^ 2 =
        ‖ghp882Mu j m‖ ^ 4 + 2 * ‖fourierEvalPoly ghp882B j‖ ^ 2 * ‖ghp882Mu j m‖ ^ 2 +
          ‖fourierEvalPoly ghp882B j‖ ^ 4 := fun j m ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, sum_norm_sq_ghp882Mu_eq]
  rw [sum_norm_pow_four_ghp882Mu_eq]
  have hmid : ∑ j : ZMod 63, 2 * ‖fourierEvalPoly ghp882B j‖ ^ 2 * (21 : ℝ) = 7938 := by
    have hre : ∑ j : ZMod 63, 2 * ‖fourierEvalPoly ghp882B j‖ ^ 2 * (21 : ℝ) =
        42 * ∑ j : ZMod 63, ‖fourierEvalPoly ghp882B j‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hre, sum_norm_sq_ghp882B_eq]; norm_num
  have hlast : ∑ j : ZMod 63, ∑ _m : Fin 7, ‖fourierEvalPoly ghp882B j‖ ^ 4 = 6615 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, sum_norm_pow_four_ghp882B_eq]
    norm_num
  rw [hmid, hlast]; norm_num

/-- Unconditional `4`-cycle count `cycleCount 4 = 0` for the `[[882, 24, d]]` QC-GHP Tanner
graph. -/
theorem ghp882_cycleCount_four :
    (tannerGraph (qcGhpHX ghp882H1 ghp882B)).cycleCount 4 = 0 := by
  have h4 := four_mul_cycleCount_four_tannerGraph (qcGhpHX ghp882H1 ghp882B)
  have htr : ((toRealMatrix (qcGhpHX ghp882H1 ghp882B) *
      (toRealMatrix (qcGhpHX ghp882H1 ghp882B))ᵀ) ^ 2).trace = 21168 := by
    rw [ghp882_spectral_trace 2, ghp882_spectral_trace_two]
  have hbireg := (isBiregular_iff _ 3 6).mp isBiregular_tannerGraph_ghp882HX
  have hdegV : ∀ v : (Fin 7 × ZMod 63) ⊕ (Fin 7 × ZMod 63),
      (tannerGraph (qcGhpHX ghp882H1 ghp882B)).degree (.inl v) = 3 := hbireg.2.1
  have hdegC : ∀ c : Fin 7 × ZMod 63,
      (tannerGraph (qcGhpHX ghp882H1 ghp882B)).degree (.inr c) = 6 := hbireg.2.2
  rw [htr] at h4
  simp_rw [hdegC, hdegV] at h4
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_sum,
    Fintype.card_fin, ZMod.card, nsmul_eq_mul] at h4
  norm_num at h4
  exact h4

/-- Extended girth lower bound `(6 : ℕ∞) ≤ egirth` for the `[[882, 24, d]]` QC-GHP Tanner graph. -/
theorem ghp882_six_le_egirth :
    (6 : ℕ∞) ≤ (tannerGraph (qcGhpHX ghp882H1 ghp882B)).egirth := by
  rw [SimpleGraph.le_egirth]
  intro a w hw
  have h3 : 3 ≤ w.length := hw.three_le_length
  have hb : (tannerGraph (qcGhpHX ghp882H1 ghp882B)).IsBipartite :=
    isBipartite_tannerGraph (qcGhpHX ghp882H1 ghp882B)
  have heven : Even w.length := SimpleGraph.isBipartite_iff_forall_walk_even.mp hb a w
  have hne4 : w.length ≠ 4 := by
    intro h4
    let γ : SimpleGraph.SimpleCycle (tannerGraph (qcGhpHX ghp882H1 ghp882B)) :=
      SimpleGraph.SimpleCycle.ofWalk w hw
    have hmem : γ ∈ (tannerGraph (qcGhpHX ghp882H1 ghp882B)).cyclesOfLength 4 := by
      rw [SimpleGraph.mem_cyclesOfLength]
      simpa [γ, SimpleGraph.SimpleCycle.length_ofWalk] using h4
    have hpos : 0 < (tannerGraph (qcGhpHX ghp882H1 ghp882B)).cycleCount 4 := by
      rw [SimpleGraph.cycleCount_def]
      exact Finset.card_pos.mpr ⟨γ, hmem⟩
    rw [ghp882_cycleCount_four] at hpos
    omega
  obtain ⟨m, hm⟩ := heven
  have h6 : 6 ≤ w.length := by omega
  exact_mod_cast h6

private lemma ghp882_has_six_cycle :
    ∃ (u : ((Fin 7 × ZMod 63) ⊕ (Fin 7 × ZMod 63)) ⊕ (Fin 7 × ZMod 63))
      (w : (tannerGraph (qcGhpHX ghp882H1 ghp882B)).Walk u u),
      w.IsCycle ∧ w.length = 6 := by
  let G := tannerGraph (qcGhpHX ghp882H1 ghp882B)
  let c0 : Fin 7 × ZMod 63 := (0, 0)
  let c1 : Fin 7 × ZMod 63 := (0, 1)
  let c2 : Fin 7 × ZMod 63 := (0, 6)
  let v1 : (Fin 7 × ZMod 63) ⊕ (Fin 7 × ZMod 63) := .inr (0, 1)
  let v2 : (Fin 7 × ZMod 63) ⊕ (Fin 7 × ZMod 63) := .inr (0, 7)
  let v3 : (Fin 7 × ZMod 63) ⊕ (Fin 7 × ZMod 63) := .inr (0, 6)
  have hadj : ∀ g h : ZMod 63, h - g ∈ ({0, 1, 6} : Finset (ZMod 63)) →
      G.Adj (.inr (0, g)) (.inl (.inr (0, h))) := fun g h hmem ↦ by
    rw [tannerGraph_adj_inr_inl, qcGhpHX_def]
    simp [Matrix.fromCols_apply_inr, Matrix.kroneckerMap_apply, circulantLift_apply,
      ghp882B_def, gbPoly_coeff, hmem]
  have e1 : G.Adj (.inr c0) (.inl v1) := hadj 0 1 (by decide)
  have e2 : G.Adj (.inl v1) (.inr c1) := (hadj 1 1 (by decide)).symm
  have e3 : G.Adj (.inr c1) (.inl v2) := hadj 1 7 (by decide)
  have e4 : G.Adj (.inl v2) (.inr c2) := (hadj 6 7 (by decide)).symm
  have e5 : G.Adj (.inr c2) (.inl v3) := hadj 6 6 (by decide)
  have e6 : G.Adj (.inl v3) (.inr c0) := (hadj 0 6 (by decide)).symm
  let w : G.Walk (.inr c0) (.inr c0) :=
    Walk.cons e1 (Walk.cons e2 (Walk.cons e3 (Walk.cons e4 (Walk.cons e5 (Walk.cons e6 .nil)))))
  refine ⟨.inr c0, w, ?_, rfl⟩
  rw [Walk.cons_isCycle_iff]
  refine ⟨Walk.IsPath.mk' ?_, ?_⟩
  · have hnodup : ([Sum.inl v1, Sum.inr c1, Sum.inl v2, Sum.inr c2, Sum.inl v3, Sum.inr c0] :
        List (((Fin 7 × ZMod 63) ⊕ (Fin 7 × ZMod 63)) ⊕ (Fin 7 × ZMod 63))).Nodup := by
      decide
    simpa [w] using hnodup
  · dsimp only [Walk.edges_cons, Walk.edges_nil, c0, c1, c2, v1, v2, v3]
    decide

/-- Exact extended girth `egirth = 6` of the `[[882, 24, d]]` QC-GHP Tanner graph. -/
theorem ghp882_egirth_eq_six :
    (tannerGraph (qcGhpHX ghp882H1 ghp882B)).egirth = 6 := by
  apply le_antisymm
  · obtain ⟨u, w, hw, hlen⟩ := ghp882_has_six_cycle
    simpa [hlen] using hw.egirth_le_length
  · exact ghp882_six_le_egirth

/-- Exact girth `girth = 6` of the `[[882, 24, d]]` QC-GHP Tanner graph. -/
theorem ghp882_girth_eq_six :
    (tannerGraph (qcGhpHX ghp882H1 ghp882B)).girth = 6 := by
  obtain ⟨u, w, hw, hlen⟩ := ghp882_has_six_cycle
  have hnot : ¬ (tannerGraph (qcGhpHX ghp882H1 ghp882B)).IsAcyclic := fun hac ↦ hac w hw
  have heg := ghp882_egirth_eq_six
  have hcoe : ((tannerGraph (qcGhpHX ghp882H1 ghp882B)).girth : ℕ∞) =
      (tannerGraph (qcGhpHX ghp882H1 ghp882B)).egirth := by
    obtain ⟨v, w', hw', hg'⟩ := SimpleGraph.exists_girth_eq_length.mpr hnot
    have hle1 : ((tannerGraph (qcGhpHX ghp882H1 ghp882B)).girth : ℕ∞) ≤
        (tannerGraph (qcGhpHX ghp882H1 ghp882B)).egirth := SimpleGraph.natCast_girth_le_egirth
    have hle2 : (tannerGraph (qcGhpHX ghp882H1 ghp882B)).egirth ≤
        ((tannerGraph (qcGhpHX ghp882H1 ghp882B)).girth : ℕ∞) := by
      rw [hg']; exact hw'.egirth_le_length
    exact le_antisymm hle1 hle2
  rw [heg] at hcoe
  exact_mod_cast hcoe

end GHP882Spectral

end Papers.arxiv_2607_13666
