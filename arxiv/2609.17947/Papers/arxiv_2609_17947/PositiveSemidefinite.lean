module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trevor Loe, Longxiu Huang, Deanna Needell,
   "A Geometric View of Adaptive Cross Approximation via Exterior Algebra", arXiv:2609.17947,
   https://arxiv.org/abs/2609.17947. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2609_17947.WeightedExterior

import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Symmetric
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Positive-Semidefinite Matrices, Diagonal Pivoting, and Trace Residual Bounds

This module formalizes the positive-semidefinite specialization of the exterior-algebraic
residual analysis for adaptive cross approximation (ACA):

- Basic spectral and Schur-complement properties for `A = U * diagonal σ * Uᵀ` with `σ ≥ 0`:
  entrywise representation via `weightedInner`, positive semidefiniteness, unit weighted cosine on
  diagonal pivots, and preservation of positive semidefiniteness under diagonal Schur updates.
- An explicit Hadamard positive-definite counterexample showing that diagonal rank-one pivoting is
  not always Frobenius-optimal over all row-column pivot pairs.
- A sufficient spectral-decay condition under which a diagonal pivot yields a Frobenius residual no
  larger than a given off-diagonal pivot.
- A trace error bound for `k`-step diagonal pivoting in terms of the conditioning of the leading
  `k × k` pivot-row projection block and the tail singular-value sum.

## Main declarations

- `frobeniusNormSq`: squared Frobenius norm `∑ i, ∑ j, M i j ^ 2`.
- `curResidual_single_apply`: closed form for a rank-one CUR residual entry.
- `curResidual_diag_posSemidef`, `curResidual_single_diag_posSemidef`: positive semidefiniteness of
  diagonal Schur-complement residuals.
- `psdExH`, `psdExA`, `psdExA_posDef`, `norm_curResidual_psdExA_offDiag_lt_diag`: explicit
  Hadamard positive-definite counterexample where an off-diagonal pivot beats every diagonal pivot
  in Frobenius norm.
- `frobeniusNormSq_curResidual_diag_le_offDiag`, `norm_curResidual_diag_le_offDiag`: sufficient
  condition ensuring a diagonal pivot beats an off-diagonal competitor in Frobenius norm.
- `trace_curResidual_diag_le`, `sum_tail_le_of_antitone`: trace error bound for `k`-step diagonal
  pivoting and tail-sum optimality under decreasing singular values.

## Source correspondence

Formalizes Section 2.5 (`sec:psd`, including `thm:diag_pivoting_spd`, the Hadamard PSD
counterexample, and `thm:sym_res_trace`) of `arXiv:2609.17947` under standard Lean axioms.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2609_17947

open scoped BigOperators ExteriorAlgebra Matrix RealInnerProductSpace

public section

section PsdPreliminaries

/-- Squared Frobenius norm `∑ i, ∑ j, M i j ^ 2` of a real matrix. -/
@[expose] noncomputable def frobeniusNormSq {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin m, M i j ^ 2

theorem frobeniusNormSq_def {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) :
    frobeniusNormSq M = ∑ i : Fin n, ∑ j : Fin m, M i j ^ 2 := rfl

theorem frobeniusNormSq_nonneg {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) :
    0 ≤ frobeniusNormSq M :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

open scoped Matrix.Norms.Frobenius in
theorem frobenius_norm_eq_sqrt_frobeniusNormSq {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) :
    ‖M‖ = Real.sqrt (frobeniusNormSq M) := by
  rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow, frobeniusNormSq_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

open scoped Matrix.Norms.Frobenius in
theorem frobenius_norm_sq_eq_frobeniusNormSq {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) :
    ‖M‖ ^ 2 = frobeniusNormSq M := by
  rw [frobenius_norm_eq_sqrt_frobeniusNormSq, Real.sq_sqrt (frobeniusNormSq_nonneg M)]

theorem curResidual_single_apply {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (i : Fin n) (j : Fin m) (ℓ : Fin n) (p : Fin m) :
    curResidual A ![i] ![j] ℓ p = A ℓ p - A ℓ j * (A i j)⁻¹ * A i p := by
  let S : Matrix (Fin 1) (Fin 1) ℝ := A.submatrix ![i] ![j]
  have hSdet : S.det = A i j := by
    rw [Matrix.det_unique]
    rfl
  have hSadj : S.adjugate 0 0 = 1 := by
    rw [Matrix.adjugate_apply, Matrix.det_unique]
    simp
  have hSinv : S⁻¹ 0 0 = (A i j)⁻¹ := by
    rw [Matrix.inv_def, Matrix.smul_apply, hSdet, hSadj, smul_eq_mul, mul_one,
      Ring.inverse_eq_inv]
  rw [curResidual_apply]
  change A ℓ p - (A.submatrix id ![j] * S⁻¹ * A.submatrix ![i] id) ℓ p =
    A ℓ p - A ℓ j * (A i j)⁻¹ * A i p
  have hmul : (A.submatrix id ![j] * S⁻¹ * A.submatrix ![i] id) ℓ p =
      A ℓ j * (A i j)⁻¹ * A i p := by
    simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, Matrix.submatrix_apply, id_eq, Matrix.cons_val_zero]
    rw [hSinv]
  rw [hmul]

theorem curResidual_apply_pivot_row {n m k : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (I : Fin k → Fin n) (J : Fin k → Fin m) (hS : IsUnit (A.submatrix I J).det)
    (a : Fin k) (p : Fin m) : curResidual A I J (I a) p = 0 := by
  have h := det_appendPivot_eq_det_mul_curResidual A I J hS (I a) p
  have hdet0 : (A.submatrix (Fin.snoc I (I a)) (Fin.snoc J p)).det = 0 := by
    refine Matrix.det_zero_of_row_eq (Fin.castSucc_ne_last a) ?_
    ext b
    simp only [Matrix.submatrix_apply, Fin.snoc_castSucc, Fin.snoc_last]
  rw [hdet0] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hS.ne_zero

theorem curResidual_apply_pivot_col {n m k : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (I : Fin k → Fin n) (J : Fin k → Fin m) (hS : IsUnit (A.submatrix I J).det)
    (ℓ : Fin n) (b : Fin k) : curResidual A I J ℓ (J b) = 0 := by
  have h := det_appendPivot_eq_det_mul_curResidual A I J hS ℓ (J b)
  have hdet0 : (A.submatrix (Fin.snoc I ℓ) (Fin.snoc J (J b))).det = 0 := by
    refine Matrix.det_zero_of_column_eq (Fin.castSucc_ne_last b) fun a ↦ ?_
    simp only [Matrix.submatrix_apply, Fin.snoc_castSucc, Fin.snoc_last]
  rw [hdet0] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hS.ne_zero

theorem mul_diagonal_mul_transpose_apply {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ)
    (σ : Fin r → ℝ) (i j : Fin n) :
    (U * Matrix.diagonal σ * Uᵀ) i j = weightedInner σ (U i) (U j) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, weightedInner_def]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  ring

theorem posSemidef_of_eq_mul_diagonal_mul_transpose {n r : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ}
    (hA : A = U * Matrix.diagonal σ * Uᵀ) (hσ : ∀ q, 0 ≤ σ q) : A.PosSemidef := by
  rw [hA, Matrix.mul_assoc]
  have hdiag : (Matrix.diagonal σ).PosSemidef := Matrix.posSemidef_diagonal_iff.mpr hσ
  simpa [Matrix.mul_assoc, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hdiag.mul_mul_conjTranspose_same U

theorem weightedCos_diag_pivot_eq_one {n r : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ}
    (hA : A = U * Matrix.diagonal σ * Uᵀ) (hσ : ∀ q, 0 ≤ σ q)
    {i : Fin n} (hAii : 0 < A i i) : weightedCos σ (U i) (U i) = 1 := by
  have hnormSq : weightedNormSq σ (U i) = A i i := by
    rw [weightedNormSq_def, ← mul_diagonal_mul_transpose_apply, ← hA]
  have hnorm_ne : weightedNorm σ (U i) ≠ 0 := by
    intro h0
    have hsq : weightedNorm σ (U i) ^ 2 = 0 := by rw [h0]; ring
    rw [weightedNorm_sq hσ, hnormSq] at hsq
    linarith
  exact weightedCos_self hσ hnorm_ne

/-- A diagonal Schur-complement update of a positive-semidefinite matrix remains positive
semidefinite whenever the pivot block is nonsingular. -/
theorem curResidual_diag_posSemidef {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (I : Fin k → Fin n) (hS : IsUnit (A.submatrix I I).det) :
    (curResidual A I I).PosSemidef := by
  have hS_psd : (A.submatrix I I).PosSemidef := hA.submatrix I
  have hS_pd : (A.submatrix I I).PosDef := hS_psd.posDef_iff_det_ne_zero.mpr hS.ne_zero
  let B : Matrix (Fin k) (Fin n) ℝ := A.submatrix I id
  have hA_sym : A.IsHermitian := hA.isHermitian
  have hB_conj : Bᴴ = A.submatrix id I := by
    ext ℓ a
    simp only [B, Matrix.conjTranspose_apply, star_trivial, Matrix.submatrix_apply, id_eq]
    exact (hA_sym.apply (I a) ℓ).symm
  let M : Matrix (Fin k ⊕ Fin n) (Fin k ⊕ Fin n) ℝ := Matrix.fromBlocks (A.submatrix I I) B Bᴴ A
  have hM_herm : M.IsHermitian := by
    ext x y
    rcases x with a | ℓ <;> rcases y with b | p
    · simp only [M, Matrix.conjTranspose_apply, star_trivial, Matrix.fromBlocks_apply₁₁,
        Matrix.submatrix_apply]
      exact (hA_sym.apply (I b) (I a)).symm
    · simp [M, B]
    · simp [M, B]
    · simp only [M, Matrix.conjTranspose_apply, star_trivial, Matrix.fromBlocks_apply₂₂]
      exact (hA_sym.apply p ℓ).symm
  have hM_psd : M.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM_herm fun v ↦ ?_
    let y : Fin k → ℝ := fun a ↦ v (Sum.inl a)
    let x : Fin n → ℝ := fun ℓ ↦ v (Sum.inr ℓ)
    let u : Fin n → ℝ := fun ℓ ↦ ∑ a : Fin k, if ℓ = I a then y a else 0
    let w : Fin n → ℝ := fun ℓ ↦ x ℓ + u ℓ
    have hu_sum_left : ∀ f : Fin n → ℝ,
        (∑ ℓ : Fin n, u ℓ * f ℓ) = ∑ a : Fin k, y a * f (I a) := by
      intro f
      simp only [u, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp [ite_mul]
    have hu_sum_right : ∀ f : Fin n → ℝ,
        (∑ ℓ : Fin n, f ℓ * u ℓ) = ∑ a : Fin k, f (I a) * y a := by
      intro f
      simp only [u, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp [mul_ite]
    have hM_quad : star v ⬝ᵥ (M *ᵥ v) =
        (∑ a : Fin k, ∑ b : Fin k, y a * A (I a) (I b) * y b) +
        (∑ a : Fin k, ∑ p : Fin n, y a * A (I a) p * x p) +
        (∑ ℓ : Fin n, ∑ b : Fin k, x ℓ * A ℓ (I b) * y b) +
        (∑ ℓ : Fin n, ∑ p : Fin n, x ℓ * A ℓ p * x p) := by
      rw [dotProduct, Fintype.sum_sum_type]
      have hinl : (∑ a : Fin k, star (v (Sum.inl a)) * (M *ᵥ v) (Sum.inl a)) =
          (∑ a : Fin k, ∑ b : Fin k, y a * A (I a) (I b) * y b) +
          (∑ a : Fin k, ∑ p : Fin n, y a * A (I a) p * x p) := by
        simp only [star_trivial, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, M, B,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.submatrix_apply, id_eq,
          mul_add, Finset.sum_add_distrib, Finset.mul_sum, y, x, mul_assoc]
      have hinr : (∑ ℓ : Fin n, star (v (Sum.inr ℓ)) * (M *ᵥ v) (Sum.inr ℓ)) =
          (∑ ℓ : Fin n, ∑ b : Fin k, x ℓ * A ℓ (I b) * y b) +
          (∑ ℓ : Fin n, ∑ p : Fin n, x ℓ * A ℓ p * x p) := by
        simp only [star_trivial, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, M, hB_conj,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.submatrix_apply, id_eq,
          mul_add, Finset.sum_add_distrib, Finset.mul_sum, y, x, mul_assoc]
      simp only [Pi.star_apply]
      rw [hinl, hinr]
      ring
    have hw_quad : star w ⬝ᵥ (A *ᵥ w) =
        (∑ a : Fin k, ∑ b : Fin k, y a * A (I a) (I b) * y b) +
        (∑ a : Fin k, ∑ p : Fin n, y a * A (I a) p * x p) +
        (∑ ℓ : Fin n, ∑ b : Fin k, x ℓ * A ℓ (I b) * y b) +
        (∑ ℓ : Fin n, ∑ p : Fin n, x ℓ * A ℓ p * x p) := by
      have hexp : star w ⬝ᵥ (A *ᵥ w) =
          (∑ ℓ : Fin n, ∑ p : Fin n, u ℓ * A ℓ p * u p) +
          (∑ ℓ : Fin n, ∑ p : Fin n, u ℓ * A ℓ p * x p) +
          (∑ ℓ : Fin n, ∑ p : Fin n, x ℓ * A ℓ p * u p) +
          (∑ ℓ : Fin n, ∑ p : Fin n, x ℓ * A ℓ p * x p) := by
        simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
        have hterm : ∀ ℓ p : Fin n, w ℓ * (A ℓ p * w p) =
            u ℓ * A ℓ p * u p + u ℓ * A ℓ p * x p + x ℓ * A ℓ p * u p + x ℓ * A ℓ p * x p := by
          intro ℓ p
          simp only [w]
          ring
        simp_rw [hterm, Finset.sum_add_distrib]
      have h1 : (∑ ℓ : Fin n, ∑ p : Fin n, u ℓ * A ℓ p * u p) =
          ∑ a : Fin k, ∑ b : Fin k, y a * A (I a) (I b) * y b := by
        have hinner : ∀ ℓ : Fin n, (∑ p : Fin n, u ℓ * A ℓ p * u p) =
            u ℓ * ∑ b : Fin k, A ℓ (I b) * y b := by
          intro ℓ
          simp_rw [mul_assoc, ← Finset.mul_sum]
          congr 1
          exact hu_sum_right (A ℓ)
        simp_rw [hinner]
        rw [hu_sum_left fun ℓ ↦ ∑ b : Fin k, A ℓ (I b) * y b]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        ring
      have h2 : (∑ ℓ : Fin n, ∑ p : Fin n, u ℓ * A ℓ p * x p) =
          ∑ a : Fin k, ∑ p : Fin n, y a * A (I a) p * x p := by
        have hinner : ∀ ℓ : Fin n, (∑ p : Fin n, u ℓ * A ℓ p * x p) =
            u ℓ * ∑ p : Fin n, A ℓ p * x p := by
          intro ℓ
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ by ring
        simp_rw [hinner]
        rw [hu_sum_left fun ℓ ↦ ∑ p : Fin n, A ℓ p * x p]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ by ring
      have h3 : (∑ ℓ : Fin n, ∑ p : Fin n, x ℓ * A ℓ p * u p) =
          ∑ ℓ : Fin n, ∑ b : Fin k, x ℓ * A ℓ (I b) * y b := by
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        simp_rw [mul_assoc, ← Finset.mul_sum]
        rw [hu_sum_right (A ℓ), Finset.mul_sum]
      rw [hexp, h1, h2, h3]
    rw [hM_quad, ← hw_quad]
    exact hA.dotProduct_mulVec_nonneg w
  let : Invertible (A.submatrix I I) := Matrix.invertibleOfIsUnitDet _ hS
  have hschur : (A - Bᴴ * (A.submatrix I I)⁻¹ * B).PosSemidef :=
    (Matrix.PosDef.fromBlocks₁₁ B A hS_pd).mp hM_psd
  have hcur : curResidual A I I = A - Bᴴ * (A.submatrix I I)⁻¹ * B := by
    rw [curResidual_def, hB_conj]
  rwa [hcur]

/-- A rank-one diagonal Schur-complement update of a positive-semidefinite matrix remains positive
semidefinite whenever the diagonal pivot is nonnegative (in particular whenever it is positive). -/
theorem curResidual_single_diag_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (i : Fin n) : (curResidual A ![i] ![i]).PosSemidef := by
  have hdiag : 0 ≤ A i i := hA.diag_nonneg
  rcases eq_or_lt_of_le hdiag with h0 | hpos
  · have hEq : curResidual A ![i] ![i] = A := by
      ext ℓ p
      rw [curResidual_single_apply, ← h0, inv_zero, mul_zero, zero_mul, sub_zero]
    rwa [hEq]
  · refine curResidual_diag_posSemidef hA ![i] ?_
    have hdet : (A.submatrix ![i] ![i]).det = A i i := by
      rw [Matrix.det_unique]
      rfl
    rw [hdet]
    exact hpos.ne'.isUnit

end PsdPreliminaries

section HadamardCounterexample

/-- Explicit `4 × 4` Hadamard-type matrix with entries `±1` used for the PSD counterexample. -/
@[expose] def psdExH : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 1, -1, -1; 1, -1, -1, 1; 1, 1, 1, 1; 1, -1, 1, -1]

/-- Symmetric matrix `Hᵀ * diag(1, ε, ε², ε⁴) * H` for the Hadamard PSD counterexample. -/
@[expose] noncomputable def psdExA (ε : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  psdExHᵀ * Matrix.diagonal ![1, ε, ε ^ 2, ε ^ 4] * psdExH

theorem psdExA_def (ε : ℝ) :
    psdExA ε = psdExHᵀ * Matrix.diagonal ![1, ε, ε ^ 2, ε ^ 4] * psdExH := rfl

theorem psdExH_transpose_mul_self :
    psdExHᵀ * psdExH = (4 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [psdExH, Matrix.mul_apply, Fin.sum_univ_four]

theorem psdExH_mulVec_injective : Function.Injective psdExH.mulVec := by
  intro x y hxy
  have h1 : (psdExHᵀ * psdExH) *ᵥ x = (psdExHᵀ * psdExH) *ᵥ y := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]
  rw [psdExH_transpose_mul_self, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.one_mulVec] at h1
  exact smul_right_injective (Fin 4 → ℝ) (by norm_num : (4 : ℝ) ≠ 0) h1

/-- For every `ε > 0`, `psdExA ε` is positive definite. -/
theorem psdExA_posDef {ε : ℝ} (hε : 0 < ε) : (psdExA ε).PosDef := by
  have hdiag : (Matrix.diagonal ![1, ε, ε ^ 2, ε ^ 4]).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i
    · exact one_pos
    · exact hε
    · exact pow_pos hε 2
    · exact pow_pos hε 4
  have hconj := hdiag.conjTranspose_mul_mul_same psdExH_mulVec_injective
  simpa [psdExA_def, Matrix.mul_assoc, Matrix.conjTranspose_eq_transpose_of_trivial] using hconj

theorem psdExA_apply (ε : ℝ) (i j : Fin 4) :
    psdExA ε i j =
      if i = j then 1 + ε + ε ^ 2 + ε ^ 4
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then
        1 - ε + ε ^ 2 - ε ^ 4
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then
        -1 - ε + ε ^ 2 + ε ^ 4
      else -1 + ε + ε ^ 2 - ε ^ 4 := by
  fin_cases i <;> fin_cases j <;>
    simp [psdExA_def, psdExH, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- By the symmetry of the Hadamard construction, every diagonal pivot of `psdExA ε` produces the
exact same Frobenius residual norm squared. -/
theorem frobeniusNormSq_curResidual_psdExA_diag_eq (ε : ℝ) (i : Fin 4) :
    frobeniusNormSq (curResidual (psdExA ε) ![i] ![i]) =
      frobeniusNormSq (curResidual (psdExA ε) ![0] ![0]) := by
  fin_cases i
  · rfl
  · simp_rw [frobeniusNormSq_def, Fin.sum_univ_four, curResidual_single_apply]
    simp [psdExA_apply]; ring
  · simp_rw [frobeniusNormSq_def, Fin.sum_univ_four, curResidual_single_apply]
    simp [psdExA_apply]; ring
  · simp_rw [frobeniusNormSq_def, Fin.sum_univ_four, curResidual_single_apply]
    simp [psdExA_apply]; ring

theorem frobeniusNormSq_curResidual_psdExA_diag_at_29_10 (i : Fin 4) :
    frobeniusNormSq (curResidual (psdExA (29 / 10)) ![i] ![i]) =
      2015827784184469344 / 430957878225625 := by
  rw [frobeniusNormSq_curResidual_psdExA_diag_eq]
  simp_rw [frobeniusNormSq_def, Fin.sum_univ_four, curResidual_single_apply]
  simp [psdExA_apply]; norm_num

theorem frobeniusNormSq_curResidual_psdExA_offDiag_at_29_10 :
    frobeniusNormSq (curResidual (psdExA (29 / 10)) ![0] ![2]) =
      1277905852170239784 / 353798230725625 := by
  simp_rw [frobeniusNormSq_def, Fin.sum_univ_four, curResidual_single_apply]
  simp [psdExA_apply]; norm_num

/-- At the Hadamard counterexample parameter, the off-diagonal pivot `(0, 2)` achieves a strictly
smaller squared Frobenius residual than every diagonal pivot `(i, i)`. -/
theorem frobeniusNormSq_curResidual_psdExA_offDiag_lt_diag (i : Fin 4) :
    frobeniusNormSq (curResidual (psdExA (29 / 10)) ![0] ![2]) <
      frobeniusNormSq (curResidual (psdExA (29 / 10)) ![i] ![i]) := by
  rw [frobeniusNormSq_curResidual_psdExA_offDiag_at_29_10,
    frobeniusNormSq_curResidual_psdExA_diag_at_29_10]
  norm_num

open scoped Matrix.Norms.Frobenius in
/-- Frobenius-norm form of the Hadamard positive-definite counterexample: an off-diagonal pivot
achieves a strictly smaller Frobenius residual norm than every diagonal pivot. -/
theorem norm_curResidual_psdExA_offDiag_lt_diag (i : Fin 4) :
    ‖curResidual (psdExA (29 / 10)) ![0] ![2]‖ <
      ‖curResidual (psdExA (29 / 10)) ![i] ![i]‖ := by
  rw [frobenius_norm_eq_sqrt_frobeniusNormSq, frobenius_norm_eq_sqrt_frobeniusNormSq]
  exact Real.sqrt_lt_sqrt (frobeniusNormSq_nonneg _)
    (frobeniusNormSq_curResidual_psdExA_offDiag_lt_diag i)

open scoped Matrix.Norms.Frobenius in
theorem norm_curResidual_psdExA_diag_bounds (i : Fin 4) :
    68.3925 < ‖curResidual (psdExA (29 / 10)) ![i] ![i]‖ ∧
      ‖curResidual (psdExA (29 / 10)) ![i] ![i]‖ < 68.3935 := by
  rw [frobenius_norm_eq_sqrt_frobeniusNormSq, frobeniusNormSq_curResidual_psdExA_diag_at_29_10]
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 68.3925)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 68.3935)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

open scoped Matrix.Norms.Frobenius in
theorem norm_curResidual_psdExA_offDiag_bounds :
    60.0995 < ‖curResidual (psdExA (29 / 10)) ![0] ![2]‖ ∧
      ‖curResidual (psdExA (29 / 10)) ![0] ![2]‖ < 60.1005 := by
  rw [frobenius_norm_eq_sqrt_frobeniusNormSq, frobeniusNormSq_curResidual_psdExA_offDiag_at_29_10]
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 60.0995)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 60.1005)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

end HadamardCounterexample

section DiagonalVsOffDiagonal

private lemma mul_self_of_eq_mul_diagonal_mul_transpose {n : ℕ}
    {A U : Matrix (Fin n) (Fin n) ℝ} {σ : Fin n → ℝ}
    (hA : A = U * Matrix.diagonal σ * Uᵀ) (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    A * A = U * Matrix.diagonal (fun q ↦ σ q ^ 2) * Uᵀ := by
  have hUtU : Uᵀ * U = 1 := by
    rw [← Matrix.mem_orthogonalGroup_iff']
    exact hU
  have hdiag : Matrix.diagonal σ * Matrix.diagonal σ = Matrix.diagonal (fun q ↦ σ q ^ 2) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext q
    ring
  calc
    A * A = (U * Matrix.diagonal σ * Uᵀ) * (U * Matrix.diagonal σ * Uᵀ) := by rw [hA]
    _ = U * Matrix.diagonal σ * (Uᵀ * U) * (Matrix.diagonal σ * Uᵀ) := by
        simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal σ * (Matrix.diagonal σ * Uᵀ) := by rw [hUtU, Matrix.mul_one]
    _ = U * (Matrix.diagonal σ * Matrix.diagonal σ) * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun q ↦ σ q ^ 2) * Uᵀ := by rw [hdiag]

private lemma mul_cube_of_eq_mul_diagonal_mul_transpose {n : ℕ}
    {A U : Matrix (Fin n) (Fin n) ℝ} {σ : Fin n → ℝ}
    (hA : A = U * Matrix.diagonal σ * Uᵀ) (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    A * A * A = U * Matrix.diagonal (fun q ↦ σ q ^ 3) * Uᵀ := by
  have hUtU : Uᵀ * U = 1 := by
    rw [← Matrix.mem_orthogonalGroup_iff']
    exact hU
  have hsq := mul_self_of_eq_mul_diagonal_mul_transpose hA hU
  have hdiag : Matrix.diagonal (fun q ↦ σ q ^ 2) * Matrix.diagonal σ =
      Matrix.diagonal (fun q ↦ σ q ^ 3) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
  calc
    A * A * A = (U * Matrix.diagonal (fun q ↦ σ q ^ 2) * Uᵀ) *
        (U * Matrix.diagonal σ * Uᵀ) := by rw [hsq, hA]
    _ = U * Matrix.diagonal (fun q ↦ σ q ^ 2) * (Uᵀ * U) * (Matrix.diagonal σ * Uᵀ) := by
        simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun q ↦ σ q ^ 2) * (Matrix.diagonal σ * Uᵀ) := by
        rw [hUtU, Matrix.mul_one]
    _ = U * (Matrix.diagonal (fun q ↦ σ q ^ 2) * Matrix.diagonal σ) * Uᵀ := by
        simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun q ↦ σ q ^ 3) * Uᵀ := by rw [hdiag]

private lemma frobeniusNormSq_curResidual_single_symm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hAsym : A.IsSymm) (i j : Fin n) :
    frobeniusNormSq (curResidual A ![i] ![j]) =
      frobeniusNormSq A - 2 * (A * A * A) i j / A i j +
        ((A * A) i i * (A * A) j j) / A i j ^ 2 := by
  by_cases hx0 : A i j = 0
  · have hcur : curResidual A ![i] ![j] = A := by
      ext ℓ p
      rw [curResidual_single_apply, hx0, inv_zero, mul_zero, zero_mul, sub_zero]
    rw [hcur, hx0]
    simp
  · have hA_sym : ∀ ℓ p : Fin n, A p ℓ = A ℓ p := fun ℓ p ↦ hAsym.apply ℓ p
    have hsum_i : (∑ p : Fin n, A i p ^ 2) = (A * A) i i := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [hA_sym p i]
      ring
    have hsum_j : (∑ ℓ : Fin n, A ℓ j ^ 2) = (A * A) j j := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [hA_sym j ℓ]
      ring
    have hsum_cube : (∑ ℓ : Fin n, ∑ p : Fin n, A ℓ p * A ℓ j * A i p) = (A * A * A) i j := by
      rw [Matrix.mul_apply]
      have hcomm : (∑ ℓ : Fin n, ∑ p : Fin n, A ℓ p * A ℓ j * A i p) =
          ∑ ℓ : Fin n, (∑ p : Fin n, A i p * A p ℓ) * A ℓ j := by
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [hA_sym ℓ p]
        ring
      rw [hcomm]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [Matrix.mul_apply]
    have hlast : (∑ ℓ : Fin n, ∑ p : Fin n, (A i j)⁻¹ ^ 2 * A ℓ j ^ 2 * A i p ^ 2) =
        (A i j)⁻¹ ^ 2 * (∑ ℓ : Fin n, A ℓ j ^ 2) * (∑ p : Fin n, A i p ^ 2) := by
      have h1 : ∀ ℓ : Fin n, (∑ p : Fin n, (A i j)⁻¹ ^ 2 * A ℓ j ^ 2 * A i p ^ 2) =
          ((A i j)⁻¹ ^ 2 * A ℓ j ^ 2) * ∑ p : Fin n, A i p ^ 2 := by
        intro ℓ
        rw [Finset.mul_sum]
      simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum]
    have hexpand : frobeniusNormSq (curResidual A ![i] ![j]) =
        frobeniusNormSq A -
          2 * (A i j)⁻¹ * (∑ ℓ : Fin n, ∑ p : Fin n, A ℓ p * A ℓ j * A i p) +
          (A i j)⁻¹ ^ 2 * (∑ ℓ : Fin n, A ℓ j ^ 2) * (∑ p : Fin n, A i p ^ 2) := by
      rw [frobeniusNormSq_def, frobeniusNormSq_def]
      have hsq : ∀ ℓ p : Fin n, curResidual A ![i] ![j] ℓ p ^ 2 =
          A ℓ p ^ 2 - 2 * (A i j)⁻¹ * (A ℓ p * A ℓ j * A i p) +
            (A i j)⁻¹ ^ 2 * A ℓ j ^ 2 * A i p ^ 2 := by
        intro ℓ p
        rw [curResidual_single_apply]
        ring
      simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hlast]
      simp_rw [← Finset.mul_sum]
    rw [hexpand, hsum_cube, hsum_j, hsum_i]
    field_simp

/-- Sufficient spectral-decay condition under which the squared Frobenius residual of a diagonal
rank-one pivot `(i, i)` is at most that of an off-diagonal pivot `(i, j)`. -/
theorem frobeniusNormSq_curResidual_diag_le_offDiag {n : ℕ}
    {A U : Matrix (Fin n) (Fin n) ℝ} {σ : Fin n → ℝ}
    (hA : A = U * Matrix.diagonal σ * Uᵀ)
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hσ0 : ∀ q, 0 ≤ σ q) (hσ1 : ∀ q, σ q ≤ 1)
    {i j : Fin n} (hAii : 0 < A i i) (hAij : A i j ≠ 0)
    {ε₃ ε₂ : ℝ}
    (hb : |weightedInner (fun q ↦ σ q ^ 3) (U i) (U j)| ≤ ε₃)
    (hε₂ : weightedInner (fun q ↦ σ q ^ 2) (U i) (U i) *
      weightedInner (fun q ↦ σ q ^ 2) (U j) (U j) = ε₂ ^ 2)
    (hx : |weightedInner σ (U i) (U j)| ≤ Real.sqrt (ε₃ ^ 2 + ε₂ ^ 2) - ε₃) :
    frobeniusNormSq (curResidual A ![i] ![i]) ≤ frobeniusNormSq (curResidual A ![i] ![j]) := by
  have hAsym : A.IsSymm := by
    rw [hA]
    ext ℓ p
    simp only [Matrix.transpose_apply, mul_diagonal_mul_transpose_apply, weightedInner_comm]
  have hAA := mul_self_of_eq_mul_diagonal_mul_transpose hA hU
  have hAAA := mul_cube_of_eq_mul_diagonal_mul_transpose hA hU
  set a : ℝ := A i i
  set e : ℝ := (A * A * A) i i
  set x : ℝ := weightedInner σ (U i) (U j)
  set b : ℝ := weightedInner (fun q ↦ σ q ^ 3) (U i) (U j)
  set d_i : ℝ := weightedInner (fun q ↦ σ q ^ 2) (U i) (U i)
  set d_j : ℝ := weightedInner (fun q ↦ σ q ^ 2) (U j) (U j)
  have hx_eq : A i j = x := by
    rw [hA, mul_diagonal_mul_transpose_apply]
  have hb_eq : (A * A * A) i j = b := by
    rw [hAAA, mul_diagonal_mul_transpose_apply]
  have hdi_eq : (A * A) i i = d_i := by
    rw [hAA, mul_diagonal_mul_transpose_apply]
  have hdj_eq : (A * A) j j = d_j := by
    rw [hAA, mul_diagonal_mul_transpose_apply]
  have ha_eq : a = weightedInner σ (U i) (U i) := by
    rw [show a = A i i from rfl, hA, mul_diagonal_mul_transpose_apply]
  have he_eq : e = weightedInner (fun q ↦ σ q ^ 3) (U i) (U i) := by
    rw [show e = (A * A * A) i i from rfl, hAAA, mul_diagonal_mul_transpose_apply]
  have hdiag_form : frobeniusNormSq (curResidual A ![i] ![i]) =
      frobeniusNormSq A - 2 * e / a + d_i ^ 2 / a ^ 2 := by
    rw [frobeniusNormSq_curResidual_single_symm hAsym i i, hdi_eq]
    ring
  have hoff_form : frobeniusNormSq (curResidual A ![i] ![j]) =
      frobeniusNormSq A - 2 * b / x + (d_i * d_j) / x ^ 2 := by
    rw [frobeniusNormSq_curResidual_single_symm hAsym i j, hx_eq, hb_eq, hdi_eq, hdj_eq]
  have he_nn : 0 ≤ e := by
    rw [he_eq, weightedInner_def]
    refine Finset.sum_nonneg fun q _ ↦ ?_
    have hq : σ q ^ 3 * U i q * U i q = σ q ^ 3 * U i q ^ 2 := by ring
    rw [hq]
    exact mul_nonneg (pow_nonneg (hσ0 q) 3) (sq_nonneg _)
  have hdi_nn : 0 ≤ d_i := by
    rw [show d_i = weightedInner (fun q ↦ σ q ^ 2) (U i) (U i) from rfl, weightedInner_def]
    refine Finset.sum_nonneg fun q _ ↦ ?_
    have hq : σ q ^ 2 * U i q * U i q = σ q ^ 2 * U i q ^ 2 := by ring
    rw [hq]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hdi_le_a : d_i ≤ a := by
    rw [show d_i = weightedInner (fun q ↦ σ q ^ 2) (U i) (U i) from rfl, ha_eq,
      weightedInner_def, weightedInner_def]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    have h1 : σ q ^ 2 * U i q * U i q = σ q ^ 2 * U i q ^ 2 := by ring
    have h2 : σ q * U i q * U i q = σ q * U i q ^ 2 := by ring
    rw [h1, h2]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith [hσ0 q, hσ1 q]
  have hdi_div_le : d_i ^ 2 / a ^ 2 ≤ 1 := by
    have hsq : d_i ^ 2 ≤ a ^ 2 := by nlinarith
    rw [div_le_one (sq_pos_of_pos hAii)]
    exact hsq
  have hdiag_ub : frobeniusNormSq (curResidual A ![i] ![i]) ≤ frobeniusNormSq A + 1 := by
    have hsub_nn : 0 ≤ 2 * e / a := div_nonneg (mul_nonneg (by norm_num) he_nn) hAii.le
    linarith [hdiag_form, hdi_div_le]
  have hε₃_nn : 0 ≤ ε₃ := (abs_nonneg b).trans hb
  have hx_sq_add : x ^ 2 + 2 * ε₃ * |x| ≤ ε₂ ^ 2 := by
    have h1 : |x| + ε₃ ≤ Real.sqrt (ε₃ ^ 2 + ε₂ ^ 2) := by linarith
    have hsq : (|x| + ε₃) ^ 2 ≤ Real.sqrt (ε₃ ^ 2 + ε₂ ^ 2) ^ 2 :=
      sq_le_sq' (by linarith [abs_nonneg x, hε₃_nn]) h1
    rw [Real.sq_sqrt (by positivity)] at hsq
    nlinarith [sq_abs x]
  have hbx : b * x ≤ ε₃ * |x| := by
    calc
      b * x ≤ |b * x| := le_abs_self _
      _ = |b| * |x| := abs_mul b x
      _ ≤ ε₃ * |x| := mul_le_mul_of_nonneg_right hb (abs_nonneg x)
  have hx_poly : x ^ 2 + 2 * b * x ≤ d_i * d_j := by
    rw [hε₂]
    linarith
  have hx_ne : x ≠ 0 := by rwa [← hx_eq]
  have hoff_lb : frobeniusNormSq A + 1 ≤ frobeniusNormSq (curResidual A ![i] ![j]) := by
    have hdiv : 1 ≤ -2 * b / x + (d_i * d_j) / x ^ 2 := by
      have hpos : 0 < x ^ 2 := sq_pos_of_ne_zero hx_ne
      have hrew : -2 * b / x + (d_i * d_j) / x ^ 2 = (d_i * d_j - 2 * b * x) / x ^ 2 := by
        field_simp
        ring
      rw [hrew]
      exact (one_le_div hpos).mpr (by linarith)
    calc
      frobeniusNormSq A + 1 ≤ frobeniusNormSq A + (-2 * b / x + (d_i * d_j) / x ^ 2) := by
          linarith
      _ = frobeniusNormSq (curResidual A ![i] ![j]) := by
          rw [hoff_form]
          ring
  exact hdiag_ub.trans hoff_lb

open scoped Matrix.Norms.Frobenius in
/-- Frobenius-norm form of the diagonal vs. off-diagonal pivot comparison theorem. -/
theorem norm_curResidual_diag_le_offDiag {n : ℕ}
    {A U : Matrix (Fin n) (Fin n) ℝ} {σ : Fin n → ℝ}
    (hA : A = U * Matrix.diagonal σ * Uᵀ)
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hσ0 : ∀ q, 0 ≤ σ q) (hσ1 : ∀ q, σ q ≤ 1)
    {i j : Fin n} (hAii : 0 < A i i) (hAij : A i j ≠ 0)
    {ε₃ ε₂ : ℝ}
    (hb : |weightedInner (fun q ↦ σ q ^ 3) (U i) (U j)| ≤ ε₃)
    (hε₂ : weightedInner (fun q ↦ σ q ^ 2) (U i) (U i) *
      weightedInner (fun q ↦ σ q ^ 2) (U j) (U j) = ε₂ ^ 2)
    (hx : |weightedInner σ (U i) (U j)| ≤ Real.sqrt (ε₃ ^ 2 + ε₂ ^ 2) - ε₃) :
    ‖curResidual A ![i] ![i]‖ ≤ ‖curResidual A ![i] ![j]‖ := by
  rw [frobenius_norm_eq_sqrt_frobeniusNormSq, frobenius_norm_eq_sqrt_frobeniusNormSq]
  exact Real.sqrt_le_sqrt
    (frobeniusNormSq_curResidual_diag_le_offDiag hA hU hσ0 hσ1 hAii hAij hb hε₂ hx)

end DiagonalVsOffDiagonal

section TraceResidualBound

private lemma ιMulti_snoc_sub_sum {r k : ℕ} (v : Fin k → Fin r → ℝ) (w : Fin r → ℝ)
    (α : Fin k → ℝ) :
    _root_.exteriorPower.ιMulti ℝ (k + 1) (Fin.snoc v (w - ∑ p : Fin k, α p • v p)) =
      _root_.exteriorPower.ιMulti ℝ (k + 1) (Fin.snoc v w) := by
  let f := _root_.exteriorPower.ιMulti ℝ (k + 1) (M := Fin r → ℝ)
  have hupd : Fin.snoc (α := fun _ ↦ Fin r → ℝ) v (w - ∑ p : Fin k, α p • v p) =
      Function.update (Fin.snoc v w) (Fin.last k) (w - ∑ p : Fin k, α p • v p) := by
    ext a
    refine Fin.lastCases ?_ (fun p ↦ ?_) a
    · simp
    · simp [Fin.castSucc_ne_last p]
  rw [show _root_.exteriorPower.ιMulti ℝ (k + 1) (Fin.snoc v (w - ∑ p : Fin k, α p • v p)) =
      f (Fin.snoc v (w - ∑ p : Fin k, α p • v p)) from rfl, hupd, sub_eq_add_neg,
    f.map_update_add, f.map_update_neg, f.map_update_sum]
  have hzero : (∑ p : Fin k, f (Function.update (Fin.snoc v w) (Fin.last k) (α p • v p))) =
      0 := by
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [f.map_update_smul]
    have hvanish : f (Function.update (Fin.snoc v w) (Fin.last k) (v p)) = 0 :=
      f.map_eq_zero_of_eq _ (i := p.castSucc) (j := Fin.last k)
        (by simp [Fin.castSucc_ne_last p]) (Fin.castSucc_ne_last p)
    rw [hvanish, smul_zero]
  rw [hzero, neg_zero, add_zero]
  have hback : Function.update (Fin.snoc (α := fun _ ↦ Fin r → ℝ) v w) (Fin.last k) w =
      Fin.snoc v w := by
    ext a
    refine Fin.lastCases (by simp) (fun p ↦ by simp [Fin.castSucc_ne_last p]) a
  rw [hback]

private lemma curResidual_diag_le_weightedNormSq_of_sub {n r k : ℕ}
    {σ : Fin r → ℝ} (hσ : ∀ q, 0 ≤ σ q) (u : Fin n → Fin r → ℝ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, A i j = weightedInner σ (u i) (u j))
    (I : Fin k → Fin n) (hS : IsUnit (A.submatrix I I).det)
    (ℓ : Fin n) (α : Fin k → ℝ) :
    curResidual A I I ℓ ℓ ≤ weightedNormSq σ (u ℓ - ∑ p : Fin k, α p • u (I p)) := by
  let z : Fin r → ℝ := u ℓ - ∑ p : Fin k, α p • u (I p)
  have hres := curResidual_eq_weightedBladeInner_div_det σ u u A hA I I hS ℓ ℓ
  have hinv : _root_.exteriorPower.ιMulti ℝ (k + 1) (Fin.snoc (u ∘ I) z) =
      _root_.exteriorPower.ιMulti ℝ (k + 1) (Fin.snoc (u ∘ I) (u ℓ)) :=
    ιMulti_snoc_sub_sum (u ∘ I) (u ℓ) α
  have hblade : curResidual A I I ℓ ℓ =
      weightedBladeNormSq σ (k + 1)
          (_root_.exteriorPower.ιMulti ℝ (k + 1) (Fin.snoc (u ∘ I) z)) /
        (A.submatrix I I).det := by
    rw [hres, hinv, weightedBladeNormSq_def]
  let w : Fin (k + 1) → Fin r → ℝ := Fin.snoc (α := fun _ ↦ Fin r → ℝ) (u ∘ I) z
  let G' : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    Matrix.of fun a b ↦ weightedInner σ (w a) (w b)
  let c : Matrix (Fin k) (Fin 1) ℝ := Matrix.of fun p _ ↦ weightedInner σ (u (I p)) z
  let e : Fin k ⊕ Fin 1 ≃ Fin (k + 1) := finSumFinEquiv
  have hG'_det : G'.det =
      (A.submatrix I I).det * (weightedNormSq σ z - (cᴴ * (A.submatrix I I)⁻¹ * c) 0 0) := by
    have hre : (G'.reindex e.symm e.symm).det = G'.det := Matrix.det_reindex_self e.symm _
    have hblock : G'.reindex e.symm e.symm =
        Matrix.fromBlocks (A.submatrix I I) c cᴴ
          (Matrix.of fun (_ _ : Fin 1) ↦ weightedNormSq σ z) := by
      ext x y
      rcases x with a | a <;> rcases y with b | b
      · change G' a.castSucc b.castSucc = A (I a) (I b)
        simp [G', w, hA]
      · obtain rfl : b = 0 := Subsingleton.elim b 0
        change G' a.castSucc (Fin.last k) = c a 0
        simp [G', w, c]
      · obtain rfl : a = 0 := Subsingleton.elim a 0
        change G' (Fin.last k) b.castSucc = cᴴ 0 b
        simp [G', w, c, weightedInner_comm]
      · obtain rfl : a = 0 := Subsingleton.elim a 0
        obtain rfl : b = 0 := Subsingleton.elim b 0
        change G' (Fin.last k) (Fin.last k) = weightedNormSq σ z
        simp [G', w, weightedNormSq_def]
    let : Invertible (A.submatrix I I) := Matrix.invertibleOfIsUnitDet _ hS
    have hschur := Matrix.det_fromBlocks₁₁ (A.submatrix I I) c cᴴ
      (Matrix.of fun (_ _ : Fin 1) ↦ weightedNormSq σ z)
    rw [← hre, hblock, hschur]
    congr 1
    rw [Matrix.det_unique]
    simp [Matrix.invOf_eq_nonsing_inv]
  have hS_psd : (A.submatrix I I).PosSemidef := by
    have hgram : A.submatrix I I =
        Matrix.of (u ∘ I) * Matrix.diagonal σ * (Matrix.of (u ∘ I))ᵀ := by
      ext a b
      change A (I a) (I b) =
        (Matrix.of (u ∘ I) * Matrix.diagonal σ * (Matrix.of (u ∘ I))ᵀ) a b
      rw [mul_diagonal_mul_transpose_apply, hA]
      rfl
    exact posSemidef_of_eq_mul_diagonal_mul_transpose hgram hσ
  have hS_pd : (A.submatrix I I).PosDef :=
    hS_psd.posDef_iff_det_ne_zero.mpr hS.ne_zero
  have hS_det_pos : 0 < (A.submatrix I I).det := hS_pd.det_pos
  have hquad_nn : 0 ≤ (cᴴ * (A.submatrix I I)⁻¹ * c) 0 0 := by
    have hinv_psd : (A.submatrix I I)⁻¹.PosSemidef := hS_pd.inv.posSemidef
    exact (hinv_psd.conjTranspose_mul_mul_same c).diag_nonneg
  rw [hblade, weightedBladeNormSq_ιMulti_eq_det]
  change G'.det / (A.submatrix I I).det ≤ weightedNormSq σ z
  rw [hG'_det, mul_div_cancel_left₀ _ hS_det_pos.ne']
  linarith

private lemma injective_of_isUnit_leadSubmatrix {n k : ℕ} (hk : k ≤ n)
    {U : Matrix (Fin n) (Fin n) ℝ} {I : Fin k → Fin n}
    (hU₀ : IsUnit (Matrix.of fun a p ↦ U (I p) (Fin.castLE hk a)).det) :
    Function.Injective I := by
  intro p₁ p₂ hp
  by_contra hne
  have hdet0 : (Matrix.of fun a p ↦ U (I p) (Fin.castLE hk a)).det = 0 :=
    Matrix.det_zero_of_column_eq hne fun a ↦ by simp [hp]
  exact hU₀.ne_zero hdet0

open scoped Matrix.Norms.L2Operator in
/-- Trace residual bound for `k`-step diagonal CUR pivoting of a positive-semidefinite matrix
`A = U * diagonal σ * Uᵀ`: when the leading `k × k` projection block `U₀` of the selected rows
is nonsingular, `(curResidual A I I).trace ≤ (n - k) * (1 + ‖U₀⁻¹‖)^2 * ∑_{q ≥ k} σ q`. -/
theorem trace_curResidual_diag_le {n k : ℕ} (hk : k ≤ n)
    {A U : Matrix (Fin n) (Fin n) ℝ} {σ : Fin n → ℝ}
    (hA : A = U * Matrix.diagonal σ * Uᵀ)
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hσ0 : ∀ q, 0 ≤ σ q)
    {I : Fin k → Fin n} (hS : IsUnit (A.submatrix I I).det)
    (hU₀ : IsUnit (Matrix.of fun a p ↦ U (I p) (Fin.castLE hk a)).det) :
    let U₀ : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun a p ↦ U (I p) (Fin.castLE hk a)
    (curResidual A I I).trace ≤
      ((n : ℝ) - k) * (1 + ‖U₀⁻¹‖) ^ 2 * ∑ q : {q : Fin n // k ≤ q.1}, σ q.1 := by
  intro U₀
  have hI_inj : Function.Injective I := injective_of_isUnit_leadSubmatrix hk hU₀
  have hUUt : U * Uᵀ = 1 := by
    rw [← Matrix.mem_orthogonalGroup_iff]
    exact hU
  have hA_entry : ∀ i j, A i j = weightedInner σ (U i) (U j) := fun i j ↦ by
    rw [hA, mul_diagonal_mul_transpose_apply]
  let X : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun q p ↦ U (I p) q
  have hXtX : Xᵀ * X = 1 := by
    ext p₁ p₂
    rw [Matrix.mul_apply]
    have hsum : (∑ q : Fin n, Xᵀ p₁ q * X q p₂) = (U * Uᵀ) (I p₁) (I p₂) := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp [X]
    rw [hsum, hUUt]
    simp only [Matrix.one_apply]
    exact if_congr hI_inj.eq_iff rfl rfl
  have hUrow_norm_sq : ∀ ℓ : Fin n, ∑ q : Fin n, U ℓ q ^ 2 = 1 := by
    intro ℓ
    have hdiag := congrFun (congrFun hUUt ℓ) ℓ
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hdiag
    simpa [sq] using hdiag
  have hpt_bound : ∀ ℓ : Fin n,
      curResidual A I I ℓ ℓ ≤ (1 + ‖U₀⁻¹‖) ^ 2 * ∑ q : {q : Fin n // k ≤ q.1}, σ q.1 := by
    intro ℓ
    let v : Fin k → ℝ := fun a ↦ U ℓ (Fin.castLE hk a)
    let α : Fin k → ℝ := U₀⁻¹ *ᵥ v
    let z : Fin n → ℝ := U ℓ - X *ᵥ α
    have hXα_sum : X *ᵥ α = ∑ p : Fin k, α p • U (I p) := by
      ext q
      simp only [Matrix.mulVec, dotProduct, X, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      refine Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
    have hz_eq : z = U ℓ - ∑ p : Fin k, α p • U (I p) := by rw [← hXα_sum]
    have hcur_le : curResidual A I I ℓ ℓ ≤ weightedNormSq σ z := by
      rw [hz_eq]
      exact curResidual_diag_le_weightedNormSq_of_sub hσ0 U hA_entry I hS ℓ α
    have hU₀_mul : U₀ *ᵥ α = v := by
      rw [show α = U₀⁻¹ *ᵥ v from rfl, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv U₀ hU₀,
        Matrix.one_mulVec]
    have hz_lead_zero : ∀ q : Fin n, q.1 < k → z q = 0 := by
      intro q hq
      let a : Fin k := ⟨q.1, hq⟩
      have hcast : Fin.castLE hk a = q := Fin.ext rfl
      have ha : (U₀ *ᵥ α) a = v a := congrFun hU₀_mul a
      have hX_a : (X *ᵥ α) q = (U₀ *ᵥ α) a := by
        simp only [Matrix.mulVec, dotProduct, X, U₀, Matrix.of_apply, hcast]
      simp only [z, Pi.sub_apply]
      rw [hX_a, ha]
      simp [v, hcast]
    let toEuc : ∀ m, (Fin m → ℝ) → EuclideanSpace ℝ (Fin m) :=
      fun m w ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm w
    have hv_norm_sq : ‖toEuc k v‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hmap_sub : Finset.univ.map (Fin.castLEEmb hk) ⊆ (Finset.univ : Finset (Fin n)) :=
        Finset.subset_univ _
      calc
        ∑ a : Fin k, ‖toEuc k v a‖ ^ 2 = ∑ a : Fin k, U ℓ (Fin.castLE hk a) ^ 2 := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            simp [toEuc, v, Real.norm_eq_abs, sq_abs]
        _ = ∑ q ∈ Finset.univ.map (Fin.castLEEmb hk), U ℓ q ^ 2 := by
            rw [Finset.sum_map]
            rfl
        _ ≤ ∑ q : Fin n, U ℓ q ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hmap_sub fun _ _ _ ↦ sq_nonneg _
        _ = 1 := hUrow_norm_sq ℓ
    have hv_norm : ‖toEuc k v‖ ≤ 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hv_norm_sq
    have hα_norm : ‖toEuc k α‖ ≤ ‖U₀⁻¹‖ := by
      have hmul := Matrix.l2_opNorm_mulVec U₀⁻¹ (toEuc k v)
      have h1 : ‖U₀⁻¹‖ * ‖toEuc k v‖ ≤ ‖U₀⁻¹‖ * 1 :=
        mul_le_mul_of_nonneg_left hv_norm (norm_nonneg _)
      simpa [toEuc, α] using hmul.trans h1
    have hXα_norm_sq : ‖toEuc n (X *ᵥ α)‖ ^ 2 = ‖toEuc k α‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hL : (∑ q : Fin n, ‖toEuc n (X *ᵥ α) q‖ ^ 2) = (X *ᵥ α) ⬝ᵥ (X *ᵥ α) := by
        simp only [toEuc, Real.norm_eq_abs, sq_abs]
        simp only [dotProduct, sq]
        rfl
      have hR : (∑ p : Fin k, ‖toEuc k α p‖ ^ 2) = α ⬝ᵥ α := by
        simp only [toEuc, Real.norm_eq_abs, sq_abs]
        simp only [dotProduct, sq]
        rfl
      rw [hL, hR]
      calc
        (X *ᵥ α) ⬝ᵥ (X *ᵥ α)
            = ∑ q : Fin n, (∑ p₁ : Fin k, X q p₁ * α p₁) * (∑ p₂ : Fin k, X q p₂ * α p₂) := rfl
        _ = ∑ p₁ : Fin k, ∑ p₂ : Fin k, α p₁ * (∑ q : Fin n, Xᵀ p₁ q * X q p₂) * α p₂ := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
            simp only [Matrix.transpose_apply, Finset.sum_mul]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            ring
        _ = ∑ p₁ : Fin k, ∑ p₂ : Fin k, α p₁ * (Xᵀ * X) p₁ p₂ * α p₂ := by
            simp only [Matrix.mul_apply]
        _ = α ⬝ᵥ α := by
            rw [hXtX]
            simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
              Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, dotProduct]
    have hXα_norm : ‖toEuc n (X *ᵥ α)‖ = ‖toEuc k α‖ := by
      have h1 : 0 ≤ ‖toEuc n (X *ᵥ α)‖ := norm_nonneg _
      have h2 : 0 ≤ ‖toEuc k α‖ := norm_nonneg _
      nlinarith
    have hUℓ_norm : ‖toEuc n (U ℓ)‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
      have hsum : (∑ q : Fin n, ‖toEuc n (U ℓ) q‖ ^ 2) = 1 := by
        simpa [toEuc, Real.norm_eq_abs, sq_abs] using hUrow_norm_sq ℓ
      rw [hsum, Real.sqrt_one]
    have hz_norm : ‖toEuc n z‖ ≤ 1 + ‖U₀⁻¹‖ := by
      have hz_euc : toEuc n z = toEuc n (U ℓ) - toEuc n (X *ᵥ α) := rfl
      rw [hz_euc]
      calc
        ‖toEuc n (U ℓ) - toEuc n (X *ᵥ α)‖
            ≤ ‖toEuc n (U ℓ)‖ + ‖toEuc n (X *ᵥ α)‖ := norm_sub_le _ _
        _ = 1 + ‖toEuc k α‖ := by rw [hUℓ_norm, hXα_norm]
        _ ≤ 1 + ‖U₀⁻¹‖ := by linarith
    have hz_entry_sq : ∀ q : Fin n, z q ^ 2 ≤ (1 + ‖U₀⁻¹‖) ^ 2 := by
      intro q
      have hsingle : z q ^ 2 ≤ ∑ q' : Fin n, z q' ^ 2 :=
        Finset.single_le_sum (fun q' _ ↦ sq_nonneg (z q')) (Finset.mem_univ q)
      have hnorm_sq : (∑ q' : Fin n, z q' ^ 2) = ‖toEuc n z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun q' _ ↦ ?_
        simp [toEuc, Real.norm_eq_abs, sq_abs]
      have hsq : ‖toEuc n z‖ ^ 2 ≤ (1 + ‖U₀⁻¹‖) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (toEuc n z), norm_nonneg U₀⁻¹]) hz_norm
      exact hsingle.trans (hnorm_sq ▸ hsq)
    have hwnorm_le : weightedNormSq σ z ≤
        (1 + ‖U₀⁻¹‖) ^ 2 * ∑ q : {q : Fin n // k ≤ q.1}, σ q.1 := by
      rw [weightedNormSq_eq_sum]
      have hsplit : (∑ q : Fin n, σ q * z q ^ 2) =
          ∑ q ∈ Finset.univ.filter (fun q : Fin n ↦ k ≤ q.1), σ q * z q ^ 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
          (fun q : Fin n ↦ k ≤ q.1)]
        have hzero : (∑ q ∈ Finset.univ.filter (fun q : Fin n ↦ ¬ k ≤ q.1), σ q * z q ^ 2) =
            0 := by
          refine Finset.sum_eq_zero fun q hq ↦ ?_
          have hlt : q.1 < k := Nat.lt_of_not_ge (Finset.mem_filter.mp hq).2
          rw [hz_lead_zero q hlt]
          ring
        rw [hzero, add_zero]
      have hsub_eq : (∑ q : {q : Fin n // k ≤ q.1}, σ q.1) =
          ∑ q ∈ Finset.univ.filter (fun q : Fin n ↦ k ≤ q.1), σ q := by
        symm
        exact Finset.sum_subtype (Finset.univ.filter (fun q : Fin n ↦ k ≤ q.1))
          (fun q ↦ by simp) σ
      rw [hsplit, hsub_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun q _ ↦ ?_
      rw [mul_comm ((1 + ‖U₀⁻¹‖) ^ 2) (σ q)]
      exact mul_le_mul_of_nonneg_left (hz_entry_sq q) (hσ0 q)
    exact hcur_le.trans hwnorm_le
  let S : Finset (Fin n) := Finset.univ.image I
  have hS_card : S.card = k := by
    rw [Finset.card_image_of_injective Finset.univ hI_inj, Finset.card_fin]
  have hrest_card : ((Finset.univ \ S).card : ℝ) = (n : ℝ) - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin,
      hS_card, Nat.cast_sub hk]
  have htrace_split : (curResidual A I I).trace =
      ∑ ℓ ∈ Finset.univ \ S, curResidual A I I ℓ ℓ := by
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [← Finset.sum_sdiff (Finset.subset_univ S)]
    have hS_zero : (∑ ℓ ∈ S, curResidual A I I ℓ ℓ) = 0 := by
      refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hℓ
      exact curResidual_apply_pivot_row A I I hS p (I p)
    rw [hS_zero, add_zero]
  rw [htrace_split]
  calc
    ∑ ℓ ∈ Finset.univ \ S, curResidual A I I ℓ ℓ
        ≤ ∑ _ℓ ∈ Finset.univ \ S,
            (1 + ‖U₀⁻¹‖) ^ 2 * ∑ q : {q : Fin n // k ≤ q.1}, σ q.1 :=
          Finset.sum_le_sum fun ℓ _ ↦ hpt_bound ℓ
    _ = ((Finset.univ \ S).card : ℝ) *
          ((1 + ‖U₀⁻¹‖) ^ 2 * ∑ q : {q : Fin n // k ≤ q.1}, σ q.1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((n : ℝ) - k) * (1 + ‖U₀⁻¹‖) ^ 2 * ∑ q : {q : Fin n // k ≤ q.1}, σ q.1 := by
          rw [hrest_card, mul_assoc]

/-- Under decreasing ordering of singular values, the tail sum `∑_{q ≥ k} σ q` is minimal among
all sums of `n - k` singular values (i.e. it equals the optimal rank-`k` trace error). -/
theorem sum_tail_le_of_antitone {n k : ℕ} (hk : k ≤ n) {σ : Fin n → ℝ} (hσ_anti : Antitone σ)
    (T : Finset (Fin n)) (hT : T.card = n - k) :
    (∑ q : {q : Fin n // k ≤ q.1}, σ q.1) ≤ ∑ q ∈ T, σ q := by
  let tail : Finset (Fin n) := Finset.univ.filter (fun q : Fin n ↦ k ≤ q.1)
  have htail_eq : (∑ q : {q : Fin n // k ≤ q.1}, σ q.1) = ∑ q ∈ tail, σ q := by
    symm
    exact Finset.sum_subtype tail (fun q ↦ by simp [tail]) σ
  let f : Fin (n - k) ↪ Fin n :=
    { toFun := fun q ↦ ⟨k + q.1, by omega⟩
      inj' := fun a b hab ↦ Fin.ext (by
        have hval := congrArg Fin.val hab
        dsimp at hval
        omega) }
  have htail_card : tail.card = n - k := by
    have heq : tail = Finset.univ.map f := by
      ext q
      simp only [tail, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro hq
        refine ⟨⟨q.1 - k, by omega⟩, Fin.ext (show k + (q.1 - k) = q.1 by omega)⟩
      · rintro ⟨a, rfl⟩
        exact Nat.le_add_right k a.1
    rw [heq, Finset.card_map, Finset.card_fin]
  have htail_split : ∑ q ∈ tail, σ q = (∑ q ∈ tail \ T, σ q) + ∑ q ∈ tail ∩ T, σ q := by
    have h := Finset.sum_sdiff (Finset.inter_subset_left : tail ∩ T ⊆ tail) (f := σ)
    have hdiff : tail \ (tail ∩ T) = tail \ T := by
      ext q
      simp
    rw [hdiff] at h
    exact h.symm
  have hT_split : ∑ q ∈ T, σ q = (∑ q ∈ T \ tail, σ q) + ∑ q ∈ tail ∩ T, σ q := by
    have h := Finset.sum_sdiff (Finset.inter_subset_right : tail ∩ T ⊆ T) (f := σ)
    have hdiff : T \ (tail ∩ T) = T \ tail := by
      ext q
      simp
    rw [hdiff] at h
    exact h.symm
  rw [htail_eq, htail_split, hT_split]
  suffices hdiff : ∑ q ∈ tail \ T, σ q ≤ ∑ q ∈ T \ tail, σ q by linarith
  have hcard_diff : (tail \ T).card = (T \ tail).card := by
    have h1 := Finset.card_sdiff_add_card_inter tail T
    have h2 := Finset.card_sdiff_add_card_inter T tail
    rw [Finset.inter_comm T tail] at h2
    omega
  by_cases hne : (tail \ T).Nonempty
  · obtain ⟨a₀, ha₀⟩ := hne
    have ha₀_mem : a₀ ∈ tail := (Finset.mem_sdiff.mp ha₀).1
    have hka₀ : k ≤ a₀.1 := (Finset.mem_filter.mp ha₀_mem).2
    have hkn : k < n := lt_of_le_of_lt hka₀ a₀.2
    let piv : Fin n := ⟨k, hkn⟩
    have hub : ∑ q ∈ tail \ T, σ q ≤ (tail \ T).card • σ piv := by
      refine Finset.sum_le_card_nsmul (tail \ T) σ (σ piv) fun q hq ↦ ?_
      have hq_tail : q ∈ tail := (Finset.mem_sdiff.mp hq).1
      have hkq : k ≤ q.1 := (Finset.mem_filter.mp hq_tail).2
      exact hσ_anti (Fin.mk_le_mk.mpr hkq)
    have hlb : (T \ tail).card • σ piv ≤ ∑ q ∈ T \ tail, σ q := by
      refine Finset.card_nsmul_le_sum (T \ tail) σ (σ piv) fun q hq ↦ ?_
      have hq_not : q ∉ tail := (Finset.mem_sdiff.mp hq).2
      have hqk : q.1 < k := Nat.lt_of_not_ge (by simpa [tail] using hq_not)
      exact hσ_anti (Fin.mk_le_mk.mpr hqk.le)
    rw [← hcard_diff] at hlb
    exact hub.trans hlb
  · have hempty1 : tail \ T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hcard0 : (T \ tail).card = 0 := by rw [← hcard_diff, hempty1, Finset.card_empty]
    have hempty2 : T \ tail = ∅ := Finset.card_eq_zero.mp hcard0
    rw [hempty1, hempty2, Finset.sum_empty]

end TraceResidualBound

end

end Papers.arxiv_2609_17947
