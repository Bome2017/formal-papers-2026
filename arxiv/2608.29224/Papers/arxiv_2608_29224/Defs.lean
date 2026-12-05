module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianxi Mao, "Eulerian triangle is totally
   positive of order 3", arXiv:2608.29224, https://arxiv.org/abs/2608.29224. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_29224/README.md.
-/

public import PaperLib.Analysis.Polynomial.PolyaFrequency.Basic
public import PaperLib.Analysis.TotalPositivity.LowerTriangularFekete
public import PaperLib.Combinatorics.Derangements.EulerianSeries
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.DualJacobiTrudi

/-!
# Foundations for Total Positivity of Order 3 of the Eulerian Triangle

This module provides the shared definitions and preliminary results for the formalization of
Jianxi Mao, *Eulerian triangle is totally positive of order 3* (`arXiv:2608.29224`), all
encapsulated in `namespace Papers.arxiv_2608_29224` and proved under standard Lean axioms.

## Main declarations

* Eulerian triangle and row generating polynomials: `eulerianEntry`, `eulerianTriangle`,
  `isLowerTriangular_eulerianTriangle`, `eulerianPoly`, `eulerianEntry_recurrence`,
  `eulerianPoly_recurrence`.
* Coefficient matrices and minors: `coeffMatrix`, `coeffMinor`, three-row multilinearity and
  elementary row-operation identities, and bounded-degree vanishing.
* Section 2.1 results wired to `PaperLib.Analysis.TotalPositivity.LowerTriangularFekete`:
  `lemma_2_1_structural_zero`, `lemma_2_2_zero_cut`, `lemma_2_3_delete`, `lemma_2_4_fekete`,
  `theorem_2_5_structural_fekete`, `theorem_2_5_structural_fekete_nat`.
* Section 3.2 Toeplitz multiplication and Cauchy–Binet formula: `lemma_3_3_toeplitz_mul`,
  `coeffMatrix_mul_fin`, `lemma_3_3_toeplitz_cauchy_binet`, `coeffMinor_mul_eq_sum_fin`.
* Dual Jacobi–Trudi strict positivity for rectangular `3 × 3` Toeplitz minors:
  `coeff_prod_one_add_C_mul_X_eq_esymm`, `det_toeplitz_rect_three_pos`.
-/

public section

open scoped BigOperators Matrix Polynomial
open PaperLib

namespace Papers.arxiv_2608_29224

/-! ### 1. Eulerian triangle and row generating polynomials -/

section Eulerian

/-- The `(n, k)`-entry `A(n, k)` of the `0`-indexed Eulerian triangle, equal to the number of
permutations of `{0, …, n}` with exactly `k` descents (`Nat.eulerianNumber (n + 1) k`). -/
def eulerianEntry (n k : ℕ) : ℝ :=
  ((n + 1).eulerianNumber k : ℝ)

/-- Definitional equation for `eulerianEntry`. -/
theorem eulerianEntry_def :
    eulerianEntry = fun n k ↦ ((n + 1).eulerianNumber k : ℝ) := by
  ext n k
  rw [eulerianEntry]

/-- Entrywise evaluation of `eulerianEntry`. -/
@[simp, grind =]
theorem eulerianEntry_apply (n k : ℕ) :
    eulerianEntry n k = ((n + 1).eulerianNumber k : ℝ) := by
  rw [eulerianEntry]

/-- Combinatorial interpretation: `eulerianEntry n k` counts permutations of `Fin (n + 1)` with
exactly `k` descents. -/
theorem eulerianEntry_eq_card_perm (n k : ℕ) :
    eulerianEntry n k =
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 1)) ↦ σ.descentCount = k).card : ℝ) := by
  rw [eulerianEntry_apply, Equiv.Perm.card_filter_descentCount_eq_eulerianNumber]

/-- Base value `A(0, 0) = 1`. -/
@[grind =]
theorem eulerianEntry_zero_zero : eulerianEntry 0 0 = 1 := by
  simp [eulerianEntry_apply]

/-- Left boundary `A(n, 0) = 1` for all `n`. -/
@[grind =]
theorem eulerianEntry_zero_right (n : ℕ) : eulerianEntry n 0 = 1 := by
  simp [eulerianEntry_apply]

/-- Diagonal boundary `A(n, n) = 1` for all `n`. -/
@[grind =]
theorem eulerianEntry_self (n : ℕ) : eulerianEntry n n = 1 := by
  have h := Nat.eulerianNumber_pred (m := n + 1) (Nat.succ_pos n)
  simpa [eulerianEntry_apply] using congrArg (Nat.cast (R := ℝ)) h

/-- Above-diagonal vanishing: `A(n, k) = 0` whenever `n < k`. -/
theorem eulerianEntry_eq_zero_of_lt {n k : ℕ} (h : n < k) : eulerianEntry n k = 0 := by
  rw [eulerianEntry_apply, Nat.eulerianNumber_eq_zero_of_le (Nat.succ_pos n) h, Nat.cast_zero]

/-- Strict positivity on and below the diagonal: `0 < A(n, k)` for `k ≤ n`. -/
theorem eulerianEntry_pos {n k : ℕ} (h : k ≤ n) : 0 < eulerianEntry n k := by
  rw [eulerianEntry_apply]
  exact Nat.cast_pos.mpr (Nat.eulerianNumber_pos (Nat.lt_succ_of_le h))

/-- Eulerian recurrence (eq. (3.1)):
`A(n + 1, k + 1) = (k + 2) * A(n, k + 1) + (n - k + 1) * A(n, k)`. -/
theorem eulerianEntry_recurrence (n k : ℕ) :
    eulerianEntry (n + 1) (k + 1) =
      ((k + 2 : ℕ) : ℝ) * eulerianEntry n (k + 1) +
        ((n - k + 1 : ℕ) : ℝ) * eulerianEntry n k := by
  rw [eulerianEntry_apply, eulerianEntry_apply, eulerianEntry_apply, Nat.eulerianNumber_succ_succ]
  by_cases hk : k ≤ n
  · have hsub : n + 1 - k = n - k + 1 := by omega
    rw [hsub]
    push_cast
    rfl
  · have hzero : (n + 1).eulerianNumber k = 0 :=
      Nat.eulerianNumber_eq_zero_of_le (Nat.succ_pos n) (by omega)
    simp [hzero]

/-- Eulerian recurrence in the `1 ≤ k` form (eq. (3.1)):
`A(n + 1, k) = (k + 1) * A(n, k) + (n + 2 - k) * A(n, k - 1)`. -/
theorem eulerianEntry_recurrence_of_pos (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    eulerianEntry (n + 1) k =
      ((k + 1 : ℕ) : ℝ) * eulerianEntry n k +
        ((n + 2 - k : ℕ) : ℝ) * eulerianEntry n (k - 1) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h := eulerianEntry_recurrence n k'
  simp only [Nat.add_sub_cancel]
  by_cases hle : k' ≤ n
  · have hsub : n + 2 - (k' + 1) = n - k' + 1 := by omega
    rw [hsub]
    exact h
  · have hzero : eulerianEntry n k' = 0 := eulerianEntry_eq_zero_of_lt (by omega)
    rw [h, hzero, mul_zero, mul_zero]

/-- The infinite lower-triangular Eulerian matrix `[A(n, k)]_{n, k ≥ 0}`. -/
def eulerianTriangle : Matrix ℕ ℕ ℝ :=
  Matrix.of eulerianEntry

/-- Definitional equation for `eulerianTriangle`. -/
theorem eulerianTriangle_def : eulerianTriangle = Matrix.of eulerianEntry := by
  rw [eulerianTriangle]

/-- Entrywise evaluation of `eulerianTriangle`. -/
@[simp, grind =]
theorem eulerianTriangle_apply (n k : ℕ) : eulerianTriangle n k = eulerianEntry n k := by
  rw [eulerianTriangle_def, Matrix.of_apply]

/-- The Eulerian triangle is lower triangular. -/
theorem isLowerTriangular_eulerianTriangle : eulerianTriangle.IsLowerTriangular :=
  fun _ _ h ↦ eulerianEntry_eq_zero_of_lt h

/-- The `n`-th Eulerian row generating polynomial `A_n(x) = ∑_{k=0}^{n} A(n, k) x^k`,
canonicalized as `Polynomial.hirzebruchEulerianPoly ℝ (n + 1)`. -/
noncomputable def eulerianPoly (n : ℕ) : ℝ[X] :=
  Polynomial.hirzebruchEulerianPoly ℝ (n + 1)

/-- Definitional equation for `eulerianPoly`. -/
theorem eulerianPoly_def (n : ℕ) :
    eulerianPoly n = Polynomial.hirzebruchEulerianPoly ℝ (n + 1) := by
  rw [eulerianPoly]

/-- Coefficient extraction for `eulerianPoly`. -/
@[simp, grind =]
theorem coeff_eulerianPoly (n k : ℕ) : (eulerianPoly n).coeff k = eulerianEntry n k := by
  rw [eulerianPoly_def, Polynomial.coeff_hirzebruchEulerianPoly_of_pos ℝ (Nat.succ_pos n),
    eulerianEntry_apply]

/-- Explicit finite-sum expansion of `eulerianPoly n`. -/
theorem eulerianPoly_eq_sum (n : ℕ) :
    eulerianPoly n =
      ∑ k ∈ Finset.range (n + 1), Polynomial.C (eulerianEntry n k) * Polynomial.X ^ k := by
  rw [eulerianPoly_def, Polynomial.hirzebruchEulerianPoly_def]
  simp [eulerianEntry_apply]

/-- Base polynomial `A_0(x) = 1`. -/
@[simp, grind =]
theorem eulerianPoly_zero : eulerianPoly 0 = 1 := by
  rw [eulerianPoly_def, Polynomial.hirzebruchEulerianPoly_one]

/-- The degree of `eulerianPoly n` equals `n`. -/
@[simp, grind =]
theorem natDegree_eulerianPoly (n : ℕ) : (eulerianPoly n).natDegree = n := by
  rw [eulerianPoly_def, Polynomial.natDegree_hirzebruchEulerianPoly ℝ (Nat.succ_pos n)]
  simp

/-- Constant term evaluation `A_n(0) = 1`. -/
@[simp, grind =]
theorem eval_zero_eulerianPoly (n : ℕ) : (eulerianPoly n).eval 0 = 1 := by
  rw [eulerianPoly_def, Polynomial.eval_zero_hirzebruchEulerianPoly ℝ (Nat.succ_pos n)]

/-- Differential recurrence for Eulerian polynomials (eq. (3.2)):
`A_{n+1}(x) = (1 + (n + 1) x) A_n(x) + x (1 - x) A_n'(x)`. -/
theorem eulerianPoly_recurrence (n : ℕ) :
    eulerianPoly (n + 1) =
      (1 + Polynomial.C ((n + 1 : ℕ) : ℝ) * Polynomial.X) * eulerianPoly n +
        Polynomial.X * (1 - Polynomial.X) * (eulerianPoly n).derivative := by
  rw [eulerianPoly_def, eulerianPoly_def]
  exact Polynomial.hirzebruchEulerianPoly_succ ℝ (Nat.succ_pos n)

end Eulerian

/-! ### 2. Coefficient matrices and coefficient minors $\mathcal{D}_K$ -/

section CoeffMinor

/-- The `s × ℕ` coefficient matrix of a finite sequence of real polynomials `F : Fin s → ℝ[X]`,
with `(i, j)`-entry `(F i).coeff j`. -/
noncomputable def coeffMatrix {s : ℕ} (F : Fin s → ℝ[X]) : Matrix (Fin s) ℕ ℝ :=
  Matrix.of fun i j ↦ (F i).coeff j

/-- Definitional equation for `coeffMatrix`. -/
theorem coeffMatrix_def {s : ℕ} (F : Fin s → ℝ[X]) :
    coeffMatrix F = Matrix.of fun i j ↦ (F i).coeff j := by
  rw [coeffMatrix]

/-- Entrywise evaluation of `coeffMatrix`. -/
@[simp, grind =]
theorem coeffMatrix_apply {s : ℕ} (F : Fin s → ℝ[X]) (i : Fin s) (j : ℕ) :
    coeffMatrix F i j = (F i).coeff j := by
  rw [coeffMatrix_def, Matrix.of_apply]

/-- The `s × s` coefficient minor `D_K(F)` extracted from `coeffMatrix F` on columns `K`. -/
noncomputable def coeffMinor {s : ℕ} (F : Fin s → ℝ[X]) (K : Fin s → ℕ) : ℝ :=
  ((coeffMatrix F).submatrix id K).det

/-- Definitional equation for `coeffMinor`. -/
theorem coeffMinor_def {s : ℕ} (F : Fin s → ℝ[X]) (K : Fin s → ℕ) :
    coeffMinor F K = ((coeffMatrix F).submatrix id K).det := by
  rw [coeffMinor]

/-- Explicit determinant formula for `coeffMinor`. -/
theorem coeffMinor_eq_det {s : ℕ} (F : Fin s → ℝ[X]) (K : Fin s → ℕ) :
    coeffMinor F K = (Matrix.of fun i j : Fin s ↦ (F i).coeff (K j)).det := by
  rw [coeffMinor_def]
  congr 1

/-- Vanishing of a `3 × 3` coefficient minor with a zero second row. -/
theorem coeffMinor_three_zero_snd (f h : ℝ[X]) (K : Fin 3 → ℕ) :
    coeffMinor ![f, 0, h] K = 0 := by
  rw [coeffMinor_eq_det, Matrix.det_fin_three]
  simp

/-- Vanishing of a `3 × 3` coefficient minor with a zero third row. -/
theorem coeffMinor_three_zero_thd (f g : ℝ[X]) (K : Fin 3 → ℕ) :
    coeffMinor ![f, g, 0] K = 0 := by
  rw [coeffMinor_eq_det, Matrix.det_fin_three]
  simp

/-- Additivity of `coeffMinor` in the second row of a `3`-tuple of polynomials. -/
theorem coeffMinor_three_add_snd (f g₁ g₂ h : ℝ[X]) (K : Fin 3 → ℕ) :
    coeffMinor ![f, g₁ + g₂, h] K = coeffMinor ![f, g₁, h] K + coeffMinor ![f, g₂, h] K := by
  simp [coeffMinor_eq_det, Matrix.det_fin_three]
  ring

/-- Additivity of `coeffMinor` in the third row of a `3`-tuple of polynomials. -/
theorem coeffMinor_three_add_thd (f g h₁ h₂ : ℝ[X]) (K : Fin 3 → ℕ) :
    coeffMinor ![f, g, h₁ + h₂] K = coeffMinor ![f, g, h₁] K + coeffMinor ![f, g, h₂] K := by
  simp [coeffMinor_eq_det, Matrix.det_fin_three]
  ring

/-- Scalar homogeneity of `coeffMinor` in the second row of a `3`-tuple of polynomials. -/
theorem coeffMinor_three_C_mul_snd (c : ℝ) (f g h : ℝ[X]) (K : Fin 3 → ℕ) :
    coeffMinor ![f, Polynomial.C c * g, h] K = c * coeffMinor ![f, g, h] K := by
  simp [coeffMinor_eq_det, Matrix.det_fin_three]
  ring

/-- Scalar homogeneity of `coeffMinor` in the third row of a `3`-tuple of polynomials. -/
theorem coeffMinor_three_C_mul_thd (c : ℝ) (f g h : ℝ[X]) (K : Fin 3 → ℕ) :
    coeffMinor ![f, g, Polynomial.C c * h] K = c * coeffMinor ![f, g, h] K := by
  simp [coeffMinor_eq_det, Matrix.det_fin_three]
  ring

/-- Finite-sum linearity of `coeffMinor` in the second row of a `3`-tuple of polynomials. -/
theorem coeffMinor_three_sum_snd {ι : Type*} (s : Finset ι)
    (f : ℝ[X]) (g : ι → ℝ[X]) (h : ℝ[X]) (K : Fin 3 → ℕ) :
    coeffMinor ![f, ∑ a ∈ s, g a, h] K = ∑ a ∈ s, coeffMinor ![f, g a, h] K := by
  classical
  induction s using Finset.induction with
  | empty => simp [coeffMinor_three_zero_snd]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, coeffMinor_three_add_snd, ih, Finset.sum_insert ha]

/-- Finite-sum linearity of `coeffMinor` in the third row of a `3`-tuple of polynomials. -/
theorem coeffMinor_three_sum_thd {ι : Type*} (s : Finset ι)
    (f g : ℝ[X]) (h : ι → ℝ[X]) (K : Fin 3 → ℕ) :
    coeffMinor ![f, g, ∑ a ∈ s, h a] K = ∑ a ∈ s, coeffMinor ![f, g, h a] K := by
  classical
  induction s using Finset.induction with
  | empty => simp [coeffMinor_three_zero_thd]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, coeffMinor_three_add_thd, ih, Finset.sum_insert ha]

/-- A `3 × 3` coefficient minor with equal first and second rows vanishes. -/
theorem coeffMinor_three_self_snd_eq_zero (f h : ℝ[X]) (K : Fin 3 → ℕ) :
    coeffMinor ![f, f, h] K = 0 := by
  simp [coeffMinor_eq_det, Matrix.det_fin_three]
  ring

/-- A `3 × 3` coefficient minor with equal first and third rows vanishes. -/
theorem coeffMinor_three_self_thd_eq_zero (f g : ℝ[X]) (K : Fin 3 → ℕ) :
    coeffMinor ![f, g, f] K = 0 := by
  simp [coeffMinor_eq_det, Matrix.det_fin_three]
  ring

/-- A `3 × 3` coefficient minor with equal second and third rows vanishes. -/
theorem coeffMinor_three_snd_eq_thd_eq_zero (f g : ℝ[X]) (K : Fin 3 → ℕ) :
    coeffMinor ![f, g, g] K = 0 := by
  simp [coeffMinor_eq_det, Matrix.det_fin_three]
  ring

/-- Adding a scalar multiple of the first row to the second row leaves a `3 × 3` minor unchanged. -/
theorem coeffMinor_three_add_smul_fst_to_snd (c : ℝ) (f g h : ℝ[X]) (K : Fin 3 → ℕ) :
    coeffMinor ![f, g + Polynomial.C c * f, h] K = coeffMinor ![f, g, h] K := by
  rw [coeffMinor_three_add_snd, coeffMinor_three_C_mul_snd, coeffMinor_three_self_snd_eq_zero,
    mul_zero, add_zero]

/-- Adding a scalar multiple of the first row to the third row leaves a `3 × 3` minor unchanged. -/
theorem coeffMinor_three_add_smul_fst_to_thd (c : ℝ) (f g h : ℝ[X]) (K : Fin 3 → ℕ) :
    coeffMinor ![f, g, h + Polynomial.C c * f] K = coeffMinor ![f, g, h] K := by
  rw [coeffMinor_three_add_thd, coeffMinor_three_C_mul_thd, coeffMinor_three_self_thd_eq_zero,
    mul_zero, add_zero]

/-- Adding a scalar multiple of the second row to the third row leaves a `3 × 3` minor unchanged. -/
theorem coeffMinor_three_add_smul_snd_to_thd (c : ℝ) (f g h : ℝ[X]) (K : Fin 3 → ℕ) :
    coeffMinor ![f, g, h + Polynomial.C c * g] K = coeffMinor ![f, g, h] K := by
  rw [coeffMinor_three_add_thd, coeffMinor_three_C_mul_thd, coeffMinor_three_snd_eq_thd_eq_zero,
    mul_zero, add_zero]

/-- If every polynomial in `F` has vanishing coefficients from degree `N` onward and some column
index `K j` satisfies `N ≤ K j`, then `coeffMinor F K = 0`. -/
theorem coeffMinor_eq_zero_of_degree_lt {s N : ℕ} {F : Fin s → ℝ[X]}
    (hdeg : ∀ i : Fin s, ∀ j : ℕ, N ≤ j → (F i).coeff j = 0)
    {K : Fin s → ℕ} {j : Fin s} (hj : N ≤ K j) :
    coeffMinor F K = 0 := by
  rw [coeffMinor_def]
  exact Matrix.det_eq_zero_of_column_eq_zero j fun i ↦ hdeg i (K j) hj

end CoeffMinor

/-! ### 3. Section 2.1 paper-labeled criteria (wired to `LowerTriangularFekete`) -/

section SectionTwoOne

/-- **Lemma 2.1** (structural zero for lower-triangular matrices): if `rows a < cols a` for some
index `a`, then the minor vanishes. -/
theorem lemma_2_1_structural_zero {ι R : Type*} [LinearOrder ι] [CommRing R]
    {M : Matrix ι ι R} (hM : M.IsLowerTriangular) {k : ℕ} {rows cols : Fin k → ι}
    (hrows : StrictMono rows) (hcols : StrictMono cols) {a : Fin k} (ha : rows a < cols a) :
    (M.submatrix rows cols).det = 0 :=
  hM.det_submatrix_eq_zero_of_lt hrows hcols ha

/-- **Lemma 2.2** (zero-cut block factorization): if `rows l < cols (l + 1)`, then the minor
factors into the product of its leading `(l + 1) × (l + 1)` and trailing `(m + 1) × (m + 1)`
block minors. -/
theorem lemma_2_2_zero_cut {ι R : Type*} [LinearOrder ι] [CommRing R]
    {M : Matrix ι ι R} (hM : M.IsLowerTriangular) {l m : ℕ}
    {rows cols : Fin ((l + 1) + (m + 1)) → ι} (hrows : StrictMono rows) (hcols : StrictMono cols)
    (hcut : rows ⟨l, by omega⟩ < cols ⟨l + 1, by omega⟩) :
    (M.submatrix rows cols).det =
      (M.submatrix (rows ∘ Fin.castAdd (m + 1)) (cols ∘ Fin.castAdd (m + 1))).det *
        (M.submatrix (rows ∘ Fin.natAdd (l + 1)) (cols ∘ Fin.natAdd (l + 1))).det :=
  hM.det_submatrix_eq_mul_of_lt_succ hrows hcols hcut

/-- **Lemma 2.3** (three-term column-deletion Plücker identity): determinantal identity deleting
row `k` and columns `0`, `q + 1`, `s + 2`. -/
theorem lemma_2_3_delete {ι κ R : Type*} [CommRing R] {s : ℕ}
    (M : Matrix ι κ R) (rows : Fin (s + 2) → ι) (cols : Fin (s + 3) → κ)
    (k : Fin (s + 2)) (q : Fin (s + 1)) :
    (M.submatrix rows (cols ∘ q.castSucc.succ.succAbove)).det *
        (M.submatrix (rows ∘ k.succAbove) (cols ∘ Fin.succ ∘ Fin.castSucc)).det =
      (M.submatrix rows (cols ∘ Fin.succ)).det *
          (M.submatrix (rows ∘ k.succAbove) (cols ∘ Fin.castSucc ∘ q.succ.succAbove)).det +
        (M.submatrix rows (cols ∘ Fin.castSucc)).det *
          (M.submatrix (rows ∘ k.succAbove) (cols ∘ Fin.succ ∘ q.castSucc.succAbove)).det :=
  Matrix.det_submatrix_delete_three_term M rows cols k q

/-- **Lemma 2.4** (Fekete's lemma for rectangular `n × k` real matrices): positivity of all
`(k - 1) × (k - 1)` minors on the first `k - 1` columns and all contiguous `k × k` minors implies
positivity of all `k × k` minors. -/
theorem lemma_2_4_fekete {n k : ℕ} {M : Matrix (Fin n) (Fin k) ℝ}
    (hprev : ∀ ⦃rows : Fin (k - 1) → Fin n⦄, StrictMono rows →
      0 < (M.submatrix rows (fun j : Fin (k - 1) ↦ ⟨j.1, by omega⟩)).det)
    (hcontig : ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + k ≤ n),
      0 < (M.submatrix (fun a : Fin k ↦ ⟨i₀ + a.1, by omega⟩) id).det) :
    ∀ ⦃rows : Fin k → Fin n⦄, StrictMono rows → 0 < (M.submatrix rows id).det :=
  Matrix.det_submatrix_pos_of_fekete hprev hcontig

/-- **Theorem 2.5** (lower-triangular Fekete criterion, finite form): positivity of all admissible
contiguous minors of orders `1 ≤ s ≤ r` implies strict positivity of all admissible minors of
order `≤ r` and total nonnegativity of order `r`. -/
theorem theorem_2_5_structural_fekete {N r : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsLowerTriangular)
    (hcontig : ∀ ⦃s : ℕ⦄, 1 ≤ s → s ≤ r → ∀ ⦃n₀ k₀ : ℕ⦄ (hn : n₀ + s ≤ N) (hk : k₀ ≤ n₀),
      0 < (M.submatrix (fun a : Fin s ↦ ⟨n₀ + a.1, by omega⟩)
        (fun b : Fin s ↦ ⟨k₀ + b.1, by omega⟩)).det) :
    (∀ ⦃s : ℕ⦄, s ≤ r → ∀ ⦃rows cols : Fin s → Fin N⦄,
      StrictMono rows → StrictMono cols → Matrix.IsAdmissibleMinor rows cols →
      0 < (M.submatrix rows cols).det) ∧
    M.IsTotallyNonnegOfOrder r :=
  ⟨hM.admissible_minor_pos_of_contiguous_pos hcontig,
    hM.isTotallyNonnegOfOrder_of_contiguous_pos hcontig⟩

/-- **Theorem 2.5** (lower-triangular Fekete criterion, infinite-matrix form via leading finite
principal truncations): positivity of all admissible contiguous minors of orders `1 ≤ s ≤ r` of
an infinite lower-triangular matrix `M : Matrix ℕ ℕ ℝ` implies strict positivity of all
admissible minors of order `≤ r` and total nonnegativity of order `r`. -/
theorem theorem_2_5_structural_fekete_nat {r : ℕ} {M : Matrix ℕ ℕ ℝ}
    (hM : M.IsLowerTriangular)
    (hcontig : ∀ ⦃s : ℕ⦄, 1 ≤ s → s ≤ r → ∀ ⦃n₀ k₀ : ℕ⦄, k₀ ≤ n₀ →
      0 < (M.submatrix (fun a : Fin s ↦ n₀ + a.1) (fun b : Fin s ↦ k₀ + b.1)).det) :
    (∀ ⦃s : ℕ⦄, s ≤ r → ∀ ⦃rows cols : Fin s → ℕ⦄,
      StrictMono rows → StrictMono cols → Matrix.IsAdmissibleMinor rows cols →
      0 < (M.submatrix rows cols).det) ∧
    M.IsTotallyNonnegOfOrder r :=
  ⟨hM.admissible_minor_pos_nat_of_contiguous_pos hcontig,
    hM.isTotallyNonnegOfOrder_nat_of_contiguous_pos hcontig⟩

end SectionTwoOne

/-! ### 4. Lemma 3.3: Toeplitz multiplication and Cauchy–Binet formula -/

section ToeplitzCauchyBinet

/-- **Lemma 3.3** (entrywise Toeplitz multiplication `F_g = F * T_g`): the `j`-th coefficient of
`F i * g` equals the dot product of row `i` of `coeffMatrix F` with column `j` of the upper
Toeplitz matrix `Matrix.seqToeplitz g.coeff`. -/
theorem lemma_3_3_toeplitz_mul {s : ℕ} (F : Fin s → ℝ[X]) (g : ℝ[X]) (i : Fin s) (j : ℕ) :
    coeffMatrix (fun a ↦ F a * g) i j =
      ∑ l ∈ Finset.range (j + 1), coeffMatrix F i l * Matrix.seqToeplitz g.coeff l j := by
  rw [coeffMatrix_apply, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦ (F i).coeff x * g.coeff y) j]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hle : l ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
  rw [coeffMatrix_apply, Matrix.seqToeplitz_apply_of_le g.coeff hle]

/-- Finite-truncation matrix product form of Lemma 3.3:
`F_g|_{[0, N)} = F|_{[0, N)} * finSeqToeplitz N g.coeff`. -/
theorem coeffMatrix_mul_fin {s N : ℕ} (F : Fin s → ℝ[X]) (g : ℝ[X]) :
    (coeffMatrix (fun a ↦ F a * g)).submatrix id (Fin.val : Fin N → ℕ) =
      (coeffMatrix F).submatrix id (Fin.val : Fin N → ℕ) *
        Matrix.finSeqToeplitz N g.coeff := by
  ext i j
  simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, Matrix.finSeqToeplitz_apply]
  rw [lemma_3_3_toeplitz_mul]
  symm
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun l : Fin N ↦ l ≤ j)]
  have hzero :
      ∑ l ∈ Finset.univ.filter (fun l : Fin N ↦ ¬ l ≤ j),
        coeffMatrix F i l.1 * (if l ≤ j then g.coeff (j.1 - l.1) else 0) = 0 :=
    Finset.sum_eq_zero fun l hl ↦ by
      have hnot : ¬ l ≤ j := (Finset.mem_filter.mp hl).2
      simp [hnot]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun l _ ↦ l.1) ?_ ?_ ?_ ?_
  · intro l hl
    have hle : l.1 ≤ j.1 := (Finset.mem_filter.mp hl).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
  · intro l₁ _ l₂ _ heq
    exact Fin.ext heq
  · intro l hl
    have hle : l ≤ j.1 := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
    refine ⟨⟨l, lt_of_le_of_lt hle j.2⟩, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
  · intro l hl
    have hle : l ≤ j := (Finset.mem_filter.mp hl).2
    have hle' : l.1 ≤ j.1 := hle
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hle).elim), Matrix.seqToeplitz_apply_of_le g.coeff hle']

/-- **Lemma 3.3** (Cauchy–Binet minor expansion): for any truncation threshold `M` exceeding all
column indices `K j`, multiplying every polynomial row by `g` expands `coeffMinor` over order
embeddings `L : Fin s ↪o Fin M`. -/
theorem lemma_3_3_toeplitz_cauchy_binet {s M : ℕ} (F : Fin s → ℝ[X]) (g : ℝ[X])
    (K : Fin s → ℕ) (hK : ∀ j : Fin s, K j < M) :
    coeffMinor (fun i ↦ F i * g) K =
      ∑ L : Fin s ↪o Fin M,
        coeffMinor F (fun a ↦ (L a).1) *
          ((Matrix.seqToeplitz g.coeff).submatrix (fun a ↦ (L a).1) K).det := by
  let K' : Fin s → Fin M := fun j ↦ ⟨K j, hK j⟩
  have hsub : (coeffMatrix (fun i ↦ F i * g)).submatrix id K =
      ((coeffMatrix (fun i ↦ F i * g)).submatrix id (Fin.val : Fin M → ℕ)).submatrix id K' := by
    ext i j; rfl
  rw [coeffMinor_def, hsub, coeffMatrix_mul_fin, Matrix.det_submatrix_mul_eq_sum]
  refine Finset.sum_congr rfl fun L _ ↦ ?_
  rw [coeffMinor_def]
  congr 1

/-- Bounded-degree specialization of Lemma 3.3: if every polynomial in `F` has vanishing
coefficients from degree `D` onward, then the Cauchy–Binet expansion restricts to order embeddings
`L : Fin s ↪o Fin D` for any column index tuple `K : Fin s → ℕ`. -/
theorem coeffMinor_mul_eq_sum_fin {s D : ℕ} {F : Fin s → ℝ[X]}
    (hdeg : ∀ i : Fin s, ∀ j : ℕ, D ≤ j → (F i).coeff j = 0)
    (g : ℝ[X]) (K : Fin s → ℕ) :
    coeffMinor (fun i ↦ F i * g) K =
      ∑ L : Fin s ↪o Fin D,
        coeffMinor F (fun a ↦ (L a).1) *
          ((Matrix.seqToeplitz g.coeff).submatrix (fun a ↦ (L a).1) K).det := by
  classical
  let M : ℕ := max D (Finset.univ.sup K + 1)
  have hDM : D ≤ M := le_max_left _ _
  have hK : ∀ j : Fin s, K j < M := fun j ↦
    lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := K) (Finset.mem_univ j)))
      (le_max_right _ _)
  rw [lemma_3_3_toeplitz_cauchy_binet F g K hK]
  let incl : Fin D ↪o Fin M := Fin.castLEOrderEmb hDM
  let emb : (Fin s ↪o Fin D) → (Fin s ↪o Fin M) := fun L ↦ L.trans incl
  have hemb_inj : Function.Injective emb := by
    intro L₁ L₂ h
    ext a
    have ha := congrArg (fun e : Fin s ↪o Fin M ↦ (e a).1) h
    simpa [emb, incl] using ha
  have hzero : ∀ L : Fin s ↪o Fin M, L ∉ Finset.univ.image emb →
      coeffMinor F (fun a ↦ (L a).1) *
        ((Matrix.seqToeplitz g.coeff).submatrix (fun a ↦ (L a).1) K).det = 0 := by
    intro L hL
    have hex : ∃ a : Fin s, D ≤ (L a).1 := by
      by_contra hno
      push Not at hno
      let L' : Fin s ↪o Fin D :=
        ⟨⟨fun a ↦ ⟨(L a).1, hno a⟩,
          fun a b hab ↦ L.injective (Fin.ext (congrArg (Fin.val (n := D)) hab))⟩,
          fun {a b} ↦ L.map_rel_iff⟩
      apply hL
      refine Finset.mem_image.mpr ⟨L', Finset.mem_univ L', ?_⟩
      ext a
      rfl
    obtain ⟨a, ha⟩ := hex
    rw [coeffMinor_eq_zero_of_degree_lt hdeg ha, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb)) (fun L _ hL ↦ hzero L hL),
    Finset.sum_image (fun L₁ _ L₂ _ h ↦ hemb_inj h)]
  refine Finset.sum_congr rfl fun L _ ↦ ?_
  rfl

end ToeplitzCauchyBinet

/-! ### 5. Dual Jacobi–Trudi strict positivity for rectangular `3 × 3` Toeplitz minors -/

section DualJacobiTrudiPositivity

/-- The `j`-th coefficient of `∏ i : Fin n, (1 + r i * X)` equals the `j`-th elementary
symmetric polynomial evaluated at `r`. -/
theorem coeff_prod_one_add_C_mul_X_eq_esymm {n : ℕ} (r : Fin n → ℝ) (j : ℕ) :
    (∏ i : Fin n, (1 + Polynomial.C (r i) * Polynomial.X)).coeff j =
      MvPolynomial.eval r (MvPolynomial.esymm (Fin n) ℝ j) := by
  have hmk := congrArg (PowerSeries.coeff j ∘ PowerSeries.map (MvPolynomial.eval r))
    (TauCeti.mk_esymm_eq_prod_one_add_X (σ := Fin n) (R := ℝ))
  simp only [Function.comp_apply, PowerSeries.coeff_map, PowerSeries.coeff_mk, map_prod, map_add,
    map_one, map_mul, PowerSeries.map_C, PowerSeries.map_X, MvPolynomial.eval_X] at hmk
  have hcoe :
      (Polynomial.coeToPowerSeries.ringHom
          (∏ i : Fin n, (1 + Polynomial.C (r i) * Polynomial.X))) =
        ∏ i : Fin n, (1 + PowerSeries.C (r i) * PowerSeries.X) := by
    simp only [map_prod, map_add, map_one, map_mul, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_C, Polynomial.coe_X]
  rw [← Polynomial.coeff_coe]
  change PowerSeries.coeff j
      (Polynomial.coeToPowerSeries.ringHom
        (∏ i : Fin n, (1 + Polynomial.C (r i) * Polynomial.X))) = _
  rw [hcoe, ← hmk]

/-- Strict positivity of the rectangular `3 × 3` Toeplitz minor
`det T_f({0, 1, 2}, {k, k + 1, k + 2})` for `f(x) = ∏ i : Fin n, (1 + r_i x)` with `r_i > 0`
and `k ≤ n`, proved via the dual Jacobi–Trudi identity and positivity of the rectangular Schur
polynomial `s_{(3^k)}(r_1, …, r_n)`. -/
theorem det_toeplitz_rect_three_pos {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    {k : ℕ} (hk : k ≤ n) :
    0 < ((Matrix.seqToeplitz
      (∏ i : Fin n, (1 + Polynomial.C (r i) * Polynomial.X)).coeff).submatrix
        ![0, 1, 2] ![k, k + 1, k + 2]).det := by
  let μ : YoungDiagram :=
    { cells := Finset.range k ×ˢ Finset.range 3
      isLowerSet := by
        rintro ⟨a, b⟩ ⟨a', b'⟩ hle hmem
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hmem ⊢
        exact ⟨lt_of_le_of_lt hle.1 hmem.1, lt_of_le_of_lt hle.2 hmem.2⟩ }
  have hmem_iff (a b : ℕ) : (a, b) ∈ μ ↔ a < k ∧ b < 3 := by
    change (a, b) ∈ Finset.range k ×ˢ Finset.range 3 ↔ a < k ∧ b < 3
    simp
  have hrow0 : μ.rowLen 0 ≤ 3 := by
    by_contra hlt
    push Not at hlt
    have hmem : (0, 3) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr hlt
    have := (hmem_iff 0 3).mp hmem
    omega
  have hcol (i : ℕ) (hi : i < 3) : μ.colLen i = k := by
    apply le_antisymm
    · by_contra hlt
      push Not at hlt
      have hmem : (k, i) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr hlt
      have := (hmem_iff k i).mp hmem
      omega
    · cases k with
      | zero => exact Nat.zero_le _
      | succ k' =>
        have hmem : (k', i) ∈ μ := (hmem_iff k' i).mpr ⟨Nat.lt_succ_self k', hi⟩
        exact Nat.succ_le_of_lt (YoungDiagram.mem_iff_lt_colLen.mp hmem)
  have hcol0 : μ.colLen 0 ≤ n := by
    rw [hcol 0 (by omega)]
    exact hk
  have hdjt := congrArg (MvPolynomial.eval r)
    (TauCeti.diagramSchurPoly_eq_det_esymmInt (R := ℝ) n μ (r := 3) hrow0)
  rw [RingHom.map_det] at hdjt
  have hmat :
      (MvPolynomial.eval r).mapMatrix
        (Matrix.of fun i j : Fin 3 ↦
          TauCeti.esymmInt (Fin n) ℝ ((μ.colLen i : ℤ) - (i : ℕ) + (j : ℕ))) =
      (Matrix.seqToeplitz
        (∏ i : Fin n, (1 + Polynomial.C (r i) * Polynomial.X)).coeff).submatrix
          ![0, 1, 2] ![k, k + 1, k + 2] := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      Matrix.submatrix_apply, Matrix.seqToeplitz_apply]
    have hri : (![0, 1, 2] : Fin 3 → ℕ) i = i.1 := by fin_cases i <;> rfl
    have hcj : (![k, k + 1, k + 2] : Fin 3 → ℕ) j = k + j.1 := by fin_cases j <;> simp
    rw [hri, hcj, hcol i.1 i.2]
    split_ifs with hle
    · have hidx : (k : ℤ) - (i.1 : ℤ) + (j.1 : ℤ) = ((k + j.1 - i.1 : ℕ) : ℤ) := by omega
      rw [hidx, TauCeti.esymmInt_natCast, coeff_prod_one_add_C_mul_X_eq_esymm]
    · have hneg : (k : ℤ) - (i.1 : ℤ) + (j.1 : ℤ) < 0 := by omega
      rw [TauCeti.esymmInt_of_neg hneg, map_zero]
  rw [← hmat, ← hdjt, TauCeti.eval_diagramSchurPoly]
  have hne : (Finset.univ : Finset (TauCeti.BoundedSSYT n μ)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hzero : TauCeti.diagramSchurPoly n ℝ μ = 0 := by
      rw [TauCeti.diagramSchurPoly_eq_sum, hempty, Finset.sum_empty]
    exact TauCeti.diagramSchurPoly_ne_zero (R := ℝ) hcol0 hzero
  exact Finset.sum_pos
    (fun T _ ↦ Finset.prod_pos fun i _ ↦ pow_pos (hr i) _) hne

end DualJacobiTrudiPositivity

end Papers.arxiv_2608_29224
